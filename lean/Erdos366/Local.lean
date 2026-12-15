import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Sections 3–4. Work with valuation thresholds so that zero needs no
finite valuation. Slot one uses the higher frequency. -/
namespace Erdos366

/-- V x r means v(x) ≥ r. The two functions A and B are the evaluated
entries of the SAME input y. The transfer laws use the common reduction.
The integral term I models the quotient in (3) on the first kernel. -/
structure Chart (K Y : Type) [Field K] (p c D : ℝ) where
  V : K → ℝ → Prop
  down : ∀ {x r s}, V x r → s ≤ r → V x s
  add : ∀ {x y r}, V x r → V y r → V (x+y) r
  neg : ∀ {x r}, V x r → V (-x) r
  mul : ∀ {x y r s}, V x r → V y s → V (x*y) (r+s)
  A : Bool → Y → K
  B : Bool → Y → K
  I : Bool → Y → K
  t : K
  deriv : K
  d : ℝ
  contact : V t c
  loss : V deriv (-d)
  nonneg : 0 ≤ d
  cap : d ≤ D
  inverse : 0 < d → deriv ≠ 0 ∧ V deriv⁻¹ d
  integralA : ∀ i y, V (A i y) 0
  integralB : ∀ i y, V (B i y) 0
  quotient : ∀ i y, A i y + t * B i y = 0 → V (I i y) 0
  upA : ∀ y r, V (A false y) r → V (A true y) (min 1 (p*r))
  upB : ∀ y r, V (B false y) r → V (B true y) (min 1 (p*r))
  downA : ∀ y r, V (A true y) r → V (A false y) (min 1 r / p)
  downB : ∀ y r, V (B true y) r → V (B false y) (min 1 r / p)

namespace Chart
variable {K Y : Type} [Field K] {p c D : ℝ} (M : Chart K Y p c D)
def first (i : Bool) (y : Y) := M.A i y + M.t * M.B i y
def second (i : Bool) (y : Y) := M.I i y + M.deriv * M.B i y

theorem firstKernel {i y r} (h : M.first i y = 0) (b : M.V (M.B i y) r) :
    M.V (M.A i y) (c+r) := by
  unfold first at h
  rw [eq_neg_of_add_eq_zero_left h]
  exact M.neg (M.mul M.contact b)

/-- Equation (4), including the extra contact on the first entry. -/
theorem kernel {i y} (h : M.first i y = 0) (g : M.second i y = 0) :
    M.V (M.A i y) (c+M.d) ∧ M.V (M.B i y) M.d := by
  suffices b : M.V (M.B i y) M.d from ⟨M.firstKernel h b, b⟩
  rcases M.nonneg.eq_or_lt with hd | hd
  · rw [← hd]; exact M.integralB i y
  obtain ⟨hne, hi⟩ := M.inverse hd
  unfold second at g
  have hv := M.neg (M.quotient i y h)
  rw [← eq_neg_of_add_eq_zero_right g] at hv
  simpa [inv_mul_cancel_left₀ hne] using M.mul hi hv

theorem firstBound {i y r s} (a : M.V (M.A i y) r) (b : M.V (M.B i y) s) :
    M.V (M.first i y) (min r (c+s)) :=
  M.add (M.down a (min_le_left _ _)) (M.down (M.mul M.contact b) (min_le_right _ _))

theorem secondBound {i y r} (h : M.first i y = 0) (b : M.V (M.B i y) r) :
    M.V (M.second i y) (min 0 (-M.d+r)) :=
  M.add (M.down (M.quotient i y h) (min_le_left _ _))
    (M.down (M.mul M.loss b) (min_le_right _ _))

/-- A pivot is attained on the preceding kernel. For lower bounds we
only need a witness attaining it, not minimality. -/
def Reading (f : Y → K) (ker : Y → Prop) (v : ℝ) : Prop :=
  ∃ y, ker y ∧ ∀ r, M.V (f y) r → r ≤ v

theorem read_le {f ker v r} (h : M.Reading f ker v)
    (bound : ∀ y, ker y → M.V (f y) r) : r ≤ v := by
  obtain ⟨y,hy,hv⟩ := h
  exact hv _ (bound y hy)

end Chart
end Erdos366
