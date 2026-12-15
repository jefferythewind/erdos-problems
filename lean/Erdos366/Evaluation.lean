import Erdos366.Costs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Coordinates and the two evaluations. Threshold inequalities are meaningful
also at zero. We work relative to the evaluation, division and first coefficient
rules, without postulating a Chart, any pair gain, or any integrated loss. -/
namespace Erdos366
noncomputable section

structure Evaluation (p : ℝ) (W K : Type) [CommRing W] [Field K] where
  pos : 0 < p
  V : K → ℝ → Prop
  down : ∀ {x r s}, V x r → s ≤ r → V x s
  add : ∀ {x y r}, V x r → V y r → V (x+y) r
  neg : ∀ {x r}, V x r → V (-x) r
  mul : ∀ {x y r s}, V x r → V y s → V (x*y) (r+s)
  theta : W →+* K
  frob : W ≃+* W
  integral : ∀ w, V (theta w) 0
  -- Common reduction [O, §2.2], expressed below the truncation level.
  reduction : ∀ w r, r ≤ 1 → (V (theta (frob w)) r ↔ V (theta w) (r/p))
  xi : W
  bracket : K → W
  lift : ∀ x, V x 0 → theta (bracket x) = x
  divide : W → W
  division : ∀ w, theta w = 0 → xi * divide w = w
  coeff : K → K
  -- Valuation and inverse of a coefficient of negative valuation.
  depth : K → ℝ
  depth_nonneg : ∀ x, 0 ≤ depth x
  depth_spec : ∀ x r, 0 ≤ r → (V (coeff x) (-r) ↔ depth x ≤ r)
  depth_inv : ∀ x, 0 < depth x → coeff x ≠ 0 ∧ V (coeff x)⁻¹ (depth x)
  -- Integral-coordinate coefficient rules, used only for nonpositive bounds.
  shift : ∀ x {r}, V x 0 → r ≤ 0 → V (coeff x) r → V (coeff (x-1)) r
  sumRule : ∀ x y {r}, V x 0 → V y 0 → r ≤ 0 → V (coeff x) r → V (coeff y) r → V (coeff (x+y)) r
  difference : ∀ x y {r}, V x 0 → V y 0 → r ≤ 0 →
    V (coeff x) r → V (coeff y) r → V (coeff (x-y)) r
  product : ∀ x y {r}, V x 0 → V y 0 → r ≤ 0 →
    V (coeff x) r → V (coeff y) r → V (coeff (x*y)) r
  invUnit : ∀ x {r}, V x 0 → V x⁻¹ 0 → r ≤ 0 → V (coeff x) r → V (coeff x⁻¹) r

namespace Evaluation
variable {W K : Type} [CommRing W] [Field K] {p : ℝ} (E : Evaluation p W K)

def transport (i : Bool) (w : W) := if i then E.frob w else w
def ev (i : Bool) (w : W) := E.theta (E.transport i w)

theorem forward (w : W) {r} (h : E.V (E.theta w) r) :
    E.V (E.theta (E.frob w)) (min 1 (p*r)) := by
  apply (E.reduction _ _ (min_le_left _ _)).mpr
  apply E.down h
  rw [div_le_iff₀ E.pos, mul_comm r]
  exact min_le_right _ _

theorem backward (w : W) {r} (h : E.V (E.theta (E.frob w)) r) :
    E.V (E.theta w) (min 1 r / p) :=
  (E.reduction _ _ (min_le_left _ _)).mp (E.down h (min_le_right _ _))

def liftSum (t : K) (i : Bool) (y : W × W) :=
  E.transport i y.1 + E.bracket t * E.transport i y.2

def first (t : K) (i : Bool) (y : W × W) := E.ev i y.1 + t * E.ev i y.2
def second (t : K) (i : Bool) (y : W × W) :=
  E.theta (E.divide (E.liftSum t i y)) + E.coeff t * E.ev i y.2

theorem divisible {t i y} (ht : E.V t 0) (h : E.first t i y = 0) :
    E.xi * E.divide (E.liftSum t i y) = E.liftSum t i y := by
  apply E.division
  simpa only [liftSum, map_add, map_mul, E.lift t ht] using
    (show E.theta (E.transport i y.1) + t*E.theta (E.transport i y.2) = 0 from h)

structure Bounds (t : K) (c D : ℝ) : Prop where
  hc : 0 ≤ c
  hd : 0 ≤ D
  contact : E.V t c
  coeff : E.V (E.coeff t) (-D)

def chart {t c D} (h : E.Bounds t c D) : Chart K (W × W) p c D where
  V := E.V
  down := E.down
  add := E.add
  neg := E.neg
  mul := E.mul
  A i y := E.ev i y.1
  B i y := E.ev i y.2
  I i y := E.theta (E.divide (E.liftSum t i y))
  t := t
  deriv := E.coeff t
  d := E.depth t
  contact := h.contact
  loss := (E.depth_spec t _ (E.depth_nonneg t)).mpr le_rfl
  nonneg := E.depth_nonneg t
  cap := (E.depth_spec t D h.hd).mp h.coeff
  inverse := E.depth_inv t
  integralA _ _ := E.integral _
  integralB _ _ := E.integral _
  quotient _ _ _ := E.integral _
  upA y _ h := E.forward y.1 h
  upB y _ h := E.forward y.2 h
  downA y _ h := E.backward y.1 h
  downB y _ h := E.backward y.2 h

/-- The distance to the nearer sign, computed before choosing a chart.
If unequal, the smaller valuation equals v(2)=1. -/
theorem signs {x y c : ℝ} (sum : 2*c ≤ x+y) :
    c ≤ max x y := by
  linarith [le_max_left x y, le_max_right x y]

/-- A determinant chart at 2. The second coordinate is k*(U-ω)
and the first is a+b*U. The chosen target has unramified entries. -/
structure TwoRow (U t : K) (c : ℝ) : Prop where
  data : ∃ k w a₀ b₀ : K, ∃ x y : ℝ, 2*c ≤ x+y ∧
    E.V (U-w) (max x y) ∧ t = k*(U-w)*(a₀+b₀*U)⁻¹ ∧
    E.V U 0 ∧ E.V (a₀+b₀*U)⁻¹ 0 ∧
    (E.V k 0 ∧ E.V (E.coeff k) 0) ∧ (E.V w 0 ∧ E.V (E.coeff w) 0) ∧
    (E.V a₀ 0 ∧ E.V (E.coeff a₀) 0) ∧ (E.V b₀ 0 ∧ E.V (E.coeff b₀) 0)

theorem atTwo {U t c D} (h : E.TwoRow U t c) (hc : 0 ≤ c) (hd : 0 ≤ D)
    (hu : E.V (E.coeff U) (-D)) : E.Bounds t c D := by
  obtain ⟨k,w,A,B,x,y,hxy,dist,rfl,iU,inv,⟨ik,dk⟩,⟨iw,dw⟩,⟨ia,da⟩,ib,db⟩ := h.data
  have nd := neg_nonpos.mpr hd
  have dc := E.down dist (signs hxy)
  have di := E.down dc hc
  have bu : E.V (B*U) 0 := by simpa using E.mul ib iU
  have dbu := E.product _ _ ib iU nd (E.down db nd) hu
  have denom := E.add ia bu
  have dden := E.sumRule _ _ ia bu nd (E.down da nd) dbu
  have dinv := E.invUnit _ denom inv nd dden
  have dn := E.difference _ _ iU iw nd hu (E.down dw nd)
  have kn : E.V (k*(U-w)) c := by simpa using E.mul ik dc
  refine ⟨hc,hd,?_,?_⟩
  · simpa using E.mul kn inv
  · exact E.product _ _ (E.down kn hc) inv nd (E.product _ _ ik di nd (E.down dk nd) dn) dinv

/-- At 3 use the ratio before the integral shear. Only the unshifted
coefficient estimate is imported from [H, (3.2)]. -/
def ratio (z U : K) := (z-z^2*U)/(1-U)

theorem atThree {z U : K} {D : ℝ} (hd : 0 ≤ D)
    (hz : E.V (z-1) (1/2)) (hz' : E.V (z^2-1) (1/2)) (iu : E.V U 0)
    (nz : 1-U ≠ 0) (inv : E.V (1-U)⁻¹ 0) (one : E.V 1 0)
    (dr : E.V (E.coeff (ratio z U)) (-D)) : E.Bounds (ratio z U - 1) (1/2) D := by
  have ident : ratio z U - 1 = ((z-1) - (z^2-1)*U)*(1-U)⁻¹ := by
    unfold ratio
    rw [div_eq_mul_inv]
    field_simp
    ring
  have prod : E.V ((z^2-1)*U) (1/2) := by simpa using E.mul hz' iu
  have ct : E.V (ratio z U - 1) (1/2) := by
    rw [ident, sub_eq_add_neg (z-1)]
    simpa using E.mul (E.add hz (E.neg prod)) inv
  have ir := E.add (E.down ct (by norm_num : (0:ℝ) ≤ 1/2)) one
  rw [sub_add_cancel] at ir
  exact ⟨by norm_num, hd, ct, E.shift _ ir (neg_nonpos.mpr hd) dr⟩
end Evaluation
end
end Erdos366
