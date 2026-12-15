import Erdos366.Local

namespace Erdos366
inductive Orders where
  | oo | ot | twoOne | tt

open Orders
namespace Chart
variable {K Y : Type} [Field K] {p c D : ℝ} (M : Chart K Y p c D)

def both (i : Bool) (y : Y) := M.first i y = 0 ∧ M.second i y = 0
def start (i : Bool) (x : ℝ) := M.Reading (M.first i) (fun _ => True) x
def nextLayer (i : Bool) (x : ℝ) :=
  M.Reading (M.second i) (fun y => M.first i y = 0) x

/-- Weighted sum in upper-slot units relative to isolated 0,-D.
The constructors record which earlier layers vanish for each reading. -/
inductive Trace (M : Chart K Y p c D) : Orders → ℝ → Prop where
  | oo {x y} : M.start false x →
      M.Reading (M.first true) (fun z => M.first false z = 0) y →
      Trace M .oo (p*x+y)
  | ot {x y z} : M.start true x → M.nextLayer true y →
      M.Reading (M.first false) (M.both true) z →
      Trace M .ot (x+(y+D)+p*z)
  | twoOne {x y z} : M.start false x → M.nextLayer false y →
      M.Reading (M.first true) (M.both false) z →
      Trace M .twoOne (p*(x+(y+D))+z)
  | tt {x y z w} : M.start false x → M.nextLayer false y →
      M.Reading (M.first true) (M.both false) z →
      M.Reading (M.second true) (fun u => M.both false u ∧ M.first true u = 0) w →
      Trace M .tt (p*(x+(y+D))+z+(w+D))

theorem initial {i x} (hc : 0 ≤ c) (h : M.start i x) : 0 ≤ x := by
  apply M.read_le h
  intro y _
  exact M.down (M.firstBound (M.integralA i y) (M.integralB i y))
    (le_min le_rfl (by linarith))

theorem layer {i x} (h : M.nextLayer i x) : -M.d ≤ x := by
  apply M.read_le h
  intro y hy
  exact M.down (M.secondBound hy (M.integralB i y))
    (le_min (neg_nonpos.mpr M.nonneg) (by linarith))

theorem upper {z} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (h : M.Reading (M.first true) (M.both false) z) :
    min 1 (c+p*M.d) ≤ z := by
  apply M.read_le h
  intro y hy
  obtain ⟨ha,hb⟩ := M.kernel hy.1 hy.2
  apply M.down (M.firstBound (M.upA y _ ha) (M.upB y _ hb))
  apply le_min
  · exact min_le_min le_rfl (by nlinarith)
  · rw [← min_add_add_left]
    exact min_le_min (by linarith) le_rfl

theorem lower {z} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (h : M.Reading (M.first false) (M.both true) z) :
    min 1 (c+M.d) ≤ p*z := by
  have pos : 0 < p := by linarith
  rw [mul_comm, ← div_le_iff₀ pos]
  apply M.read_le h
  intro y hy
  obtain ⟨ha,hb⟩ := M.kernel hy.1 hy.2
  apply M.down (M.firstBound (M.downA y _ ha) (M.downB y _ hb))
  refine le_min le_rfl ?_
  rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne', ← min_add_add_left]
  exact le_min ((min_le_left _ _).trans (by nlinarith)) ((min_le_right _ _).trans (by nlinarith))
end Chart

/-- Universal validity quantifies over every chart and admissible trace. -/
def Valid (p c D : ℝ) (o : Orders) (q : ℝ) : Prop :=
  ∀ {K Y : Type} [Field K] (M : Chart K Y p c D) {g}, M.Trace o g → q ≤ g

variable {p c D : ℝ}
theorem pair11 (hp : 1 ≤ p) (hc : 0 ≤ c) :
    Valid p c D oo (min 1 c) := by
  intro K Y inst M g tr
  cases tr with
  | @oo x y h k =>
    have hy : min 1 c ≤ y := by
      apply M.read_le k
      intro z hz
      apply M.down (M.firstBound (M.upA z _ (M.firstKernel hz (M.integralB false z)))
        (M.integralB true z))
      simp only [add_zero]
      exact le_min (min_le_min le_rfl (by nlinarith)) (min_le_right _ _)
    exact le_add_of_nonneg_of_le (mul_nonneg (by linarith) (M.initial hc h)) hy

theorem pair12 (hp : 1 ≤ p) (hc : 0 ≤ c) :
    Valid p c D ot (min 1 (c+D)) := by
  intro K Y inst M g tr
  cases tr with
  | ot h k l =>
    have hu := M.lower hp hc l
    rcases le_total 1 (c+M.d) with h1 | h1
    · rw [min_eq_left h1] at hu
      linarith [M.initial hc h, M.layer k, M.cap, min_le_left (1:ℝ) (c+D)]
    · rw [min_eq_right h1] at hu
      linarith [M.initial hc h, M.layer k, min_le_right (1:ℝ) (c+D)]

theorem pair21 (hp : 1 ≤ p) (hc : 0 ≤ c) :
    Valid p c D twoOne (min 1 (c+p*D)) := by
  intro K Y inst M g tr
  cases tr with
  | twoOne h k l =>
    have hu := M.upper hp hc l
    have pp : 0 ≤ p := by linarith
    have h0 := mul_nonneg pp (M.initial hc h)
    have h1 := mul_le_mul_of_nonneg_left (M.layer k) pp
    rcases le_total 1 (c+p*M.d) with hs | hs
    · rw [min_eq_left hs] at hu
      linarith [mul_le_mul_of_nonneg_left M.cap pp, min_le_left (1:ℝ) (c+p*D)]
    · rw [min_eq_right hs] at hu
      linarith [min_le_right (1:ℝ) (c+p*D)]

theorem pair22 (hc : 0 ≤ c) (hd : D ≤ 1) :
    Valid 2 c D tt (min 1 (c+2*D)+D) := by
  intro K Y inst M g tr
  cases tr with
  | @tt x y z w h k l n =>
    have hw : 0 ≤ w := by
      apply M.read_le n
      intro u hu
      have b := (M.kernel hu.1.1 hu.1.2).2
      apply M.down (M.secondBound hu.2 (M.upB u _ b))
      have hh : M.d ≤ min 1 (2*M.d) := le_min (M.cap.trans hd) (by linarith [M.nonneg])
      exact le_min le_rfl (by linarith)
    have prior := pair21 (by norm_num : (1:ℝ) ≤ 2) hc M (Chart.Trace.twoOne h k l)
    linarith
end Erdos366
