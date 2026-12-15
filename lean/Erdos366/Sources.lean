import Erdos366.System

/-! The two cited analytic inputs share one system. Neither comparison
nor local fibre shapes can be applied to a different set of measurements.
They are specialized mathematical interfaces, not formalizations of
the construction of a number field, of A_inf, or of the source papers. -/
namespace Erdos366
noncomputable section

/-- A nonempty finite distribution of local embeddings at p. -/
inductive Places (p : ℕ) where
  | leaf (r : Row p)
  | mix (w : ℝ) (hw : 0 ≤ w) (hu : w ≤ 1) (left right : Places p)

namespace Places
variable {p : ℕ}
def mean (f : Row p → ℝ) : Places p → ℝ
  | .leaf r => f r
  | .mix w _ _ l r => w*l.mean f + (1-w)*r.mean f

def all (P : Row p → Prop) : Places p → Prop
  | .leaf r => P r
  | .mix _ _ _ l r => l.all P ∧ r.all P

theorem average_of_all {P Q : Row p → Prop} {A : ℝ → Prop} {x : Places p}
    (h : x.all P) (k : x.all Q) (f : ∀ r, P r → Q r → A (total r)) :
    Average A (x.mean total) := by
  induction x with
  | leaf r => exact Average.point (f r h k)
  | mix w hw hu _ _ hl hr => exact Average.mix (hl h.1 k.1) (hr h.2 k.2) hw hu

theorem exchange (x : Places p) :
    (∑ i : Fin 24, (x.mean (fun r => (r i).pivot) + x.mean (fun r => (r i).content))) =
      x.mean total := by
  induction x with
  | leaf r => rfl
  | mix w hw hu l r hl hr =>
    simp only [mean]
    rw [← hl,← hr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
end Places

/-- A shared P2 instance. The root coordinates, line heights and local
measurements are indexed by the same 24 marks. Primes outside support
make zero contribution. -/
structure Measurements where
  support : Finset ℕ
  primes : ∀ p ∈ support, Nat.Prime p
  two : 2 ∈ support
  three : 3 ∈ support
  points : ∀ p : ℕ, Places p
  root : Fin 24 → ℂ
  height : Fin 24 → ℝ
  arch : ℝ
  scalar : ℝ

def Measurements.ledger (m : Measurements) : Ledger where
  primes := m.support
  prime := m.primes
  two := m.two
  three := m.three
  root := m.root
  height := m.height
  pivot i p := (m.points p).mean (fun r => (r i).pivot)
  content i p := (m.points p).mean (fun r => (r i).content)
  arch := m.arch
  scalar := m.scalar

theorem measured_gain (m : Measurements) (p : ℕ) :
    m.ledger.gain p = (m.points p).mean total := (m.points p).exchange

abbrev System := ℕ → Measurements
def records (F : System) : Family := fun n => (F n).ledger

/-- [O], specialized to constant marks, P2 orders and the indicated
target charges. The scalar subtraction is retained on the left.
The second field supplies pivot attainment in every allowed chart. -/
structure SpectralInput (F : System) : Prop where
  comparison : Spectral (records F)
  evaluation : ∀ n : ℕ, 2^98 < n+1 → ∀ p ∈ (F n).support, ((F n).points p).all tested

/-- [H], map P with gap one. The good-prime and simple-point data are
isolated estimates. The zero-weight points carry only raw local data.
The hypothesis includes the correspondence of P2 constants and rows to
the shared spectral system. See README for the exact scope. -/
structure MapInput (F : System) : Prop where
  analytic : MapData (records F)
  two : ∀ n : ℕ, 2^98 < n+1 → ((F n).points 2).all (FibreTwo n)
  three : ∀ n : ℕ, 2^98 < n+1 → ((F n).points 3).all (FibreThree n)
  good : ∀ n : ℕ, 2^98 < n+1 → ∀ p ∈ (F n).support, 5 ≤ p →
    ((F n).points p).all (fun r => Good n p (total r))

theorem realize {F : System} (sp : SpectralInput F) (mp : MapInput F) :
    Realization (records F) := by
  constructor
  · intro n hn
    rw [records, measured_gain]
    exact Places.average_of_all (mp.two n hn) (sp.evaluation n hn 2 (F n).two)
      (fun _ h k => assembleTwo h k)
  · intro n hn
    rw [records, measured_gain]
    exact Places.average_of_all (mp.three n hn) (sp.evaluation n hn 3 (F n).three)
      (fun _ h k => assembleThree h k)
  · intro n hn p hp h5
    rw [records, measured_gain]
    exact Places.average_of_all (mp.good n hn p hp h5) (sp.evaluation n hn p hp)
      (fun _ h _ => h)

theorem analytic_of_sources {F : System} (sp : SpectralInput F) (mp : MapInput F) :
    AnalyticInput := reduce_input sp.comparison mp.analytic (realize sp mp)

end
end Erdos366
