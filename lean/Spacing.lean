import Progressions
namespace Erdos366.Progressions
open Real
set_option maxHeartbeats 1600000

private theorem bands {x d : ℕ} (h : Consecutive x d) :
    0 < √(↑(x+d) : ℝ) - √(x:ℝ) ∧ √(↑(x+d) : ℝ) - √(x:ℝ) ≤ 1 ∧
    0 < √(↑(x+2*d) : ℝ) - √(↑(x+d) : ℝ) ∧
    √(↑(x+2*d) : ℝ) - √(↑(x+d) : ℝ) ≤ 1 := by
  have hx := h.1.1
  have hd := h.1.2.1
  have gap {l m : ℕ} (hl : x ≤ l) (hlt : l < m) (hm : m ≤ x+2*d)
      (adj : m ≤ x+d ∨ x+d ≤ l) : √(m:ℝ) - √(l:ℝ) ≤ 1 := by
    let r := Nat.sqrt l
    have le : m ≤ (r+1)^2 := by
      by_contra! bad
      have gt : l < (r+1)^2 := by simpa [pow_two,r] using Nat.lt_succ_sqrt l
      have e := h.2 _ (by omega : x < (r+1)^2) (by omega) (power _ 2 (by decide))
      omega
    have rr : (r:ℝ)^2 ≤ l := by exact_mod_cast (show r^2 ≤ l by simpa [pow_two,r] using Nat.sqrt_le l)
    have a := sqrt_le_sqrt rr
    rw [sqrt_sq (by positivity)] at a
    have b := sqrt_le_sqrt (show (m:ℝ) ≤ ((r:ℝ)+1)^2 by exact_mod_cast le)
    rw [sqrt_sq (by positivity)] at b
    linarith
  refine ⟨sub_pos.mpr (sqrt_lt_sqrt (by positivity) (by exact_mod_cast (show x < x+d by omega))),
    gap le_rfl (by omega) (by omega) (by omega), ?_, gap (by omega) (by omega) le_rfl (by omega)⟩
  exact sub_pos.mpr (sqrt_lt_sqrt (by positivity) (by exact_mod_cast (show x+d < x+2*d by omega)))

private theorem chord {u v a b : ℝ} (hu : 0 < u) (le : u ≤ v)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    (v*a-u*b)^2 < v^2 := by
  apply sq_lt_sq'
  · linarith [mul_pos (hu.trans_le le) ha, mul_le_mul_of_nonneg_left hb1 hu.le]
  · linarith [mul_pos hu hb, mul_le_mul_of_nonneg_left ha1 (hu.le.trans le)]

private theorem roots {x y p : ℕ} (e : p^2=x*y) :
    √(x:ℝ)*√(y:ℝ) = p := by
  rw [← sqrt_mul (by positivity), ← Nat.cast_mul, ← e, Nat.cast_pow, sqrt_sq (by positivity)]

private theorem parity {x y d e p r : ℕ} (hp : p^2=x*y)
    (hr : r^2=(x+2*d)*(y+2*e)) : Even (p+r) := by
  have a : Even x ↔ Even (x+2*d) := by simp [Nat.even_add]
  have b : Even y ↔ Even (y+2*e) := by simp [Nat.even_add]
  have ep : Even p ↔ Even (p^2) := by simp [Nat.even_pow]
  have er : Even r ↔ Even (r^2) := by simp [Nat.even_pow]
  rw [Nat.even_add, ep, er, hp, hr, Nat.even_mul, Nat.even_mul, a, b]

/-- Square products encode equal squarefree parts at the three corresponding
positions. A nonproportional pair has centres separated by a factor above four. -/
theorem spacing {x d y e p q r : ℕ} (h : Consecutive x d) (k : Consecutive y e)
    (ord : x+d ≤ y+e) (distinct : x*(y+e) ≠ y*(x+d))
    (hp : p^2=x*y) (hq : q^2=(x+d)*(y+e)) (hr : r^2=(x+2*d)*(y+2*e)) :
    4*(x+d) < y+e := by
  let u := √(↑(x+d) : ℝ)
  let v := √(↑(y+e) : ℝ)
  let a := √(x:ℝ)
  let b := √(y:ℝ)
  let c := √(↑(x+2*d) : ℝ)
  let f := √(↑(y+2*e) : ℝ)
  have hx := h.1.1
  have hu : 0 < u := by unfold u; positivity
  have le : u ≤ v := sqrt_le_sqrt (by exact_mod_cast ord)
  have hv := hu.trans_le le
  have uv : u*v=q := roots hq
  have ab : a*b=p := roots hp
  have cf : c*f=r := roots hr
  have u2 : u^2=↑(x+d) := sq_sqrt (by positivity)
  have v2 : v^2=↑(y+e) := sq_sqrt (by positivity)
  have a2 : a^2=(x:ℝ) := sq_sqrt (by positivity)
  have b2 : b^2=(y:ℝ) := sq_sqrt (by positivity)
  have ac : a^2+c^2=2*u^2 := by
    rw [a2,u2,show c^2=(↑(x+2*d):ℝ) from sq_sqrt (by positivity)]
    push_cast; ring
  have bf : b^2+f^2=2*v^2 := by
    rw [b2,v2,show f^2=(↑(y+2*e):ℝ) from sq_sqrt (by positivity)]
    push_cast; ring
  have nz : v*a-u*b ≠ 0 := by
    intro he
    have eq := congrArg (fun t : ℝ => t^2) (sub_eq_zero.mp he)
    rw [mul_pow,mul_pow,v2,u2,a2,b2,mul_comm _ (x:ℝ),mul_comm _ (y:ℝ)] at eq
    exact distinct (by exact_mod_cast eq)
  have id : (v*a-u*b)^2+(v*c-u*f)^2=2*(u*v)*(2*(u*v)-(p+r:ℝ)) := by
    rw [← ab, ← cf]
    linear_combination v^2*ac + u^2*bf
  have lt : (p:ℝ)+r < 2*q := by
    rw [← uv]
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*(u*v))
    rw [← id]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero nz) (sq_nonneg _)
  have pn : p+r < 2*q := by exact_mod_cast lt
  obtain ⟨t,ht⟩ := parity hp hr
  have strong : (p:ℝ)+r+2 ≤ 2*(u*v) := by
    rw [uv]
    exact_mod_cast (show p+r+2 ≤ 2*q by omega)
  obtain ⟨l1,l2,l3,l4⟩ := bands h
  obtain ⟨r1,r2,r3,r4⟩ := bands k
  have left : (v*a-u*b)^2 < v^2 := by
    rw [show (v*a-u*b)^2=(v*(u-a)-u*(v-b))^2 by ring]
    exact chord hu le l1 l2 r1 r2
  have right : (v*c-u*f)^2 < v^2 := by
    rw [show v*c-u*f=v*(c-u)-u*(f-v) by ring]
    exact chord hu le l3 l4 r3 r4
  have step : 2*u < v := by
    apply lt_of_mul_lt_mul_right _ hv.le
    linarith only [id,left,right,mul_le_mul_of_nonneg_left strong (by positivity : 0 ≤ 2*(u*v))]
  have sq := (sq_lt_sq₀ (by positivity) hv.le).mpr step
  rw [mul_pow,u2,v2] at sq
  norm_num at sq
  exact_mod_cast sq
#print axioms spacing
end Erdos366.Progressions
