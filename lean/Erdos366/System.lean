import Erdos366.Reduction

/-! A common system of measured rows. Averaging and compatibility between
the sum over marks and the sum over places are definitions and theorems,
not an assumed relation between independently supplied gain totals. -/
namespace Erdos366
noncomputable section
open Real

/-- A zero-weight observation. The scores are in lower-slot units. -/
structure Site (p : ℕ) where
  W : Type
  K : Type
  [ringW : CommRing W]
  [fieldK : Field K]
  place : Place p W K
  U : K
  z : K
  score : Scores

attribute [instance] Site.ringW Site.fieldK

namespace Site
variable {p : ℕ}
def rule (s : Site p) : Prop :=
  ∀ t, Change s.place.toEvaluation (1-s.U) (s.z-s.z^2*s.U) t →
    s.place.lifted t s.score

def local2 (tau lower : ℝ) (s : Site 2) : Prop :=
  Place.RootsTwo s.place s.z ∧ s.place.V s.U 0 ∧
  s.place.V (s.U^6-1) tau ∧ s.place.V (s.place.coeff s.U) lower

def local3 (lower : ℝ) (s : Site 3) : Prop :=
  let P := s.place
  let U := s.U
  let z := s.z
  P.V (z-1) (1/2) ∧ P.V (z^2-1) (1/2) ∧ P.V U 0 ∧
    ¬ P.near 1 ∧ ¬ P.near 2 ∧ (P.near U ∨ P.near (U^6+1)) ∧
    P.V (P.coeff U) lower ∧
    (∀ r, P.V (P.coeff U) r → 1-U ≠ 0 → P.V (1-U)⁻¹ 0 →
      P.V (P.coeff (Evaluation.ratio z U)) (min (-(1/2)) (1/2+r)))
end Site

/-- Only the zero-weight terms at the exceptional places need their
actual columns. Other points use [H]'s isolated contributions. -/
inductive Cell (p : ℕ) where
  | raw (s : Site p)
  | isolated (net content : ℝ)

namespace Cell
variable {p : ℕ}
def pivot : Cell p → ℝ
  | .raw u => -charge p u.score
  | .isolated g _ => g
def content : Cell p → ℝ
  | .raw _ => 0
  | .isolated _ c => c
def value (x : Cell p) := x.pivot + x.content
def rule : Cell p → Prop
  | .raw u => u.rule
  | .isolated _ _ => True
def rawAt (test : Site p → Prop) : Cell p → Prop
  | .raw u => test u
  | .isolated _ _ => False
def weighted (c g δ : ℝ) : Cell p → Prop
  | .raw _ => False
  | .isolated v w => c*g - lam*max 0 (1-c/3) ≤ v ∧ δ = w
end Cell

abbrev Row (p : ℕ) := Fin 24 → Cell p
def total {p} (r : Row p) := ∑ i, (r i).value
def tested {p} (r : Row p) := ∀ i, (r i).rule

/-- An enumeration property of a fibre. It holds when the supplied
lists are the blocks of a permutation of the 24 roots. -/
def Split {p : ℕ} (r : Row p) (l m k : ℕ) (A B C : Cell p → Prop) : Prop :=
  ∃ (i : Fin l → Fin 24) (j : Fin m → Fin 24) (q : Fin k → Fin 24),
    (∀ f : Fin 24 → ℝ, ∑ x, f x = (∑ x, f (i x)) + (∑ x, f (j x)) + ∑ x, f (q x)) ∧
    (∀ x, A (r (i x))) ∧ (∀ x, B (r (j x))) ∧ (∀ x, C (r (q x)))

def simpleSplit {p : ℕ} (r : Row p) (T : Site p → Prop) (c d δ : ℝ) :=
  Split r 18 3 3 (Cell.rawAt T) (Cell.weighted c shortGain δ) (Cell.weighted d longGain 0)

/-- [H, §§9.4–9.5]. No pivot lower bounds at zero weight. -/
structure FibreTwo (n : ℕ) (r : Row 2) : Prop where
  odd : 2 ≤ n.factorization 2 → ∀ i, Cell.rawAt (Site.local2 (3/2) (-1)) (r i)
  small : ∀ m : ℕ, (n+1).factorization 2 = m → 3 ≤ m → m ≤ 6 →
    let t := (6+(m:ℝ))/4
    ∀ i, Cell.rawAt (Site.local2 t (min 0 (2*t-5))) (r i)
  large : ∀ m : ℕ, (n+1).factorization 2 = m → 7 ≤ m →
    simpleSplit r (Site.local2 3 0) (m-4) (m-4) 0

/-- [H, §§9.4 and 9.6]. At residue -1 the last two blocks together
constitute the 18 nonunit points. -/
structure FibreThree (n : ℕ) (r : Row 3) : Prop where
  one : 2 ≤ n.factorization 3 → ∀ i, Cell.rawAt (Site.local3 (-(3/2))) (r i)
  minus : (n+1)%3 = 2 → Split r 6 18 0 (Cell.rawAt (Site.local3 (-1)))
    (Cell.rawAt (Site.local3 (-(5/3)))) (fun _ => True)
  large : ∀ m : ℕ, (n+1).factorization 3 = m → 3 ≤ m →
    simpleSplit r (Site.local3 (-(5/3))) (m-3/2) (m-1/2) (1/2)

theorem bridge2 {tau lower} (x : Cell 2) (h : x.rule)
    (k : Cell.rawAt (Site.local2 tau lower) x) : Mark2 tau lower (-x.value) := by
  cases x with
  | isolated => exact False.elim k
  | raw u =>
    obtain ⟨z,a,b,c⟩ := k
    refine ⟨u.W,u.K,u.ringW,u.fieldK,u.place,u.U,u.z,z,a,b,c,u.score,?_,fun t ht => u.place.from_lift (h t ht)⟩
    simp [Cell.value,Cell.pivot,Cell.content]

theorem bridge3 {lower} (x : Cell 3) (h : x.rule)
    (k : Cell.rawAt (Site.local3 lower) x) : Mark3 lower (-x.value) := by
  cases x with
  | isolated => exact False.elim k
  | raw u =>
    obtain ⟨z,w,a,b,c,e,f,g⟩ := k
    refine ⟨u.W,u.K,u.ringW,u.fieldK,u.place,u.U,u.z,z,w,a,b,c,e,f,g,u.score,?_,fun t ht => u.place.from_lift (h t ht)⟩
    simp [Cell.value,Cell.pivot,Cell.content]

theorem weighted_three {p} {r : Row p} {c g δ : ℝ} {i : Fin 3 → Fin 24}
    (h : ∀ j, Cell.weighted c g δ (r (i j))) :
    3*simple c g δ ≤ ∑ j, (r (i j)).value := by
  have hh : ∀ j, simple c g δ ≤ (r (i j)).value := by
    intro j
    specialize h j
    cases e : r (i j) with
    | raw => rw [e] at h; exact False.elim h
    | isolated v w =>
      rw [e] at h
      exact add_le_add h.1 h.2.le
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)

theorem assembleTwo {n r} (h : FibreTwo n r) (k : tested r) : TwoData n (total r) := by
  constructor
  · intro hn
    exact ⟨_,⟨fun i => -(r i).value,fun i => bridge2 _ (k i) (h.odd hn i),rfl⟩,
      by simp [total]⟩
  · intro m he lo hi
    exact ⟨_,⟨fun i => -(r i).value,fun i => bridge2 _ (k i) (h.small m he lo hi i),rfl⟩,
      by simp [total]⟩
  · intro m he lo
    obtain ⟨i,j,q,split,hu,hv,hw⟩ := h.large m he lo
    refine ⟨_,⟨fun l => -(r (i l)).value, fun l => bridge2 _ (k _) (hu l),rfl⟩,?_⟩
    unfold total
    rw [split, Finset.sum_neg_distrib]
    linarith [weighted_three hv,weighted_three hw]

theorem assembleThree {n r} (h : FibreThree n r) (k : tested r) : ThreeData n (total r) := by
  constructor
  · intro hn
    exact ⟨_,⟨fun i => -(r i).value,fun i => bridge3 _ (k i) (h.one hn i),rfl⟩,
      by simp [total]⟩
  · intro hm
    obtain ⟨i,j,q,split,hu,hv,_⟩ := h.minus hm
    refine ⟨_,_,⟨fun l => -(r (i l)).value,fun l => bridge3 _ (k _) (hu l),rfl⟩,
      ⟨fun l => -(r (j l)).value,fun l => bridge3 _ (k _) (hv l),rfl⟩,?_⟩
    unfold total
    rw [split]
    simp [sub_eq_add_neg]
  · intro m he lo
    obtain ⟨i,j,q,split,hu,hv,hw⟩ := h.large m he lo
    refine ⟨_,⟨fun l => -(r (i l)).value, fun l => bridge3 _ (k _) (hu l),rfl⟩,?_⟩
    unfold total
    rw [split, Finset.sum_neg_distrib]
    linarith [weighted_three hv,weighted_three hw]
end
end Erdos366
