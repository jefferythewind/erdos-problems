import Blocks17.Arithmetic
import Blocks17.Costs

namespace Erdos366.Blocks17
open Real
noncomputable section

def limit (q : ℕ) : ℕ := if q = 1 then 55 else if q = 5 then 69 else 73

/-- Paper §§2–7 and 10, before evaluating the joint traces. This is a
specialized hypothesis, including the new local case analysis. -/
def Comparison : Prop :=
  ∀ q m : ℕ, (q = 1 ∨ q = 5 ∨ q = 7) → Triple q m → 2^55 ≤ m →
    ∃ x y φ t : ℝ, Two q x ∧ Three y ∧ φ ≤ -3155/10000 ∧
      t^9 ≤ 2000/(64*(m:ℝ)^2) ∧
      2*(s-1)*log m ≤ log 64 + (2000/(64*(m:ℝ)^2)+12*t) +
        24*(log 3/4+φ) + x*log 2 + y*log 3 + 12*lam*log q

private theorem log5 : log 5 ≤ 2*log 3-log 2+1/9 := by
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5*2/3^2)
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow] at t
  norm_num at t
  linarith

private theorem log7 : log 7 ≤ 3*log 2-1/8 := by
  have t := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 7/2^3)
  rw [log_div (by norm_num) (by norm_num), log_pow] at t
  norm_num at t
  linarith

set_option maxHeartbeats 1800000
theorem small (H : Comparison) {q m : ℕ} (hq : q = 1 ∨ q = 5 ∨ q = 7)
    (tr : Triple q m) : m < 2^limit q := by
  by_contra! bad
  have le : 55 ≤ limit q := by unfold limit; split_ifs <;> decide
  have hm : 2^55 ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2) le).trans bad
  obtain ⟨x,y,φ,t,hx,hy,hφ,ht,h⟩ := H q m hq tr hm
  have big : (2:ℝ)^55 ≤ m := by exact_mod_cast hm
  have err := arch_error (X := (m:ℝ)^2) (by
    have w := pow_le_pow_left₀ (by norm_num) big 2
    linarith) ht
  have low := log_le_log (by positivity : (0:ℝ) < 2^limit q)
    (by exact_mod_cast bad : (2:ℝ)^limit q ≤ m)
  rw [log_pow] at low
  have a2 := mul_le_mul_of_nonneg_right (two_bound hx) (log_pos (by norm_num : (1:ℝ) < 2)).le
  have a3 := mul_le_mul_of_nonneg_right (three_bound hy) (log_pos (by norm_num : (1:ℝ) < 3)).le
  rw [show (64:ℝ) = 2^6 by norm_num, log_pow] at h
  rcases hq with rfl|rfl|rfl <;>
    norm_num [limit,s,lam,R,a,b,L] at h low a2 <;>
    linarith only [log_two_gt_d9,log_three_lt_d9,log5,log7,h,low,a2,a3,err,hφ]
end
end Erdos366.Blocks17
