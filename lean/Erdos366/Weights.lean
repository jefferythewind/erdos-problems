import Erdos366.Costs
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Erdos366
noncomputable section
open Real

/-- [H, §8.3] evaluated on the P2 intervals for the short and long
targets. Positive logarithm terms use reciprocal arguments where needed. -/
def shortGain : ℝ :=
  let w : ℝ := 423/1000
  let k := (2/3)/w
  let y := (4/3)/w
  (w/2*log a + w*(log (k/a)+log (y/b)) + (2/3)*(1/k-1/y) +
    2*(1/y-1/b) + w/2*log (b/L) + 1/b-1/L - w*(log 2/2-log 3/4))/R

def longGain : ℝ :=
  let w : ℝ := 278/1000
  let k := (2/3)/w
  let x := 1/w
  (w/2*log a + w*log (k/a) + (2/3)*(1/k-1/b) +
    w/2*(log (x/b)+log (x/L)) + 1/x-1/L - w*(log 2/2+log 3/4))/R

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x/y-1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

-- Generated rational tangent points. All inequalities are proved in Lean.
theorem short_upper : shortGain ≤ 274/1000 := by
  have h0 := tangent (by norm_num : (0:ℝ) < 69/50) (by norm_num : (0:ℝ) < 2^5*3^3/5^4)
  conv at h0 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h1 := tangent (by norm_num : (0:ℝ) < 100000/87561) (by norm_num : (0:ℝ) < 2^2*5^4/3^7)
  conv at h1 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h2 := tangent (by norm_num : (0:ℝ) < 80000/85023) (by norm_num : (0:ℝ) < 3*5/2^4)
  conv at h2 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h3 := tangent (by norm_num : (0:ℝ) < 335/464) (by norm_num : (0:ℝ) < 5^4/(2^5*3^3))
  conv at h3 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  norm_num [shortGain, R, a, b, L] at *
  linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.log_three_lt_d9,
    Real.log_three_gt_d9, Real.log_five_lt_d9, Real.log_five_gt_d9]

theorem long_upper : longGain ≤ 118/1000 := by
  have h0 := tangent (by norm_num : (0:ℝ) < 69/50) (by norm_num : (0:ℝ) < 2^5*3^3/5^4)
  conv at h0 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h1 := tangent (by norm_num : (0:ℝ) < 50000/28773) (by norm_num : (0:ℝ) < 5^3/(2^3*3^2))
  conv at h1 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h2 := tangent (by norm_num : (0:ℝ) < 10000/9313) (by norm_num : (0:ℝ) < 5^5/(2^2*3^6))
  conv at h2 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h3 := tangent (by norm_num : (0:ℝ) < 3125/4031) (by norm_num : (0:ℝ) < 2*3^5/5^4)
  conv at h3 => rhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  norm_num [longGain, R, a, b, L] at *
  linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.log_three_lt_d9,
    Real.log_three_gt_d9, Real.log_five_lt_d9, Real.log_five_gt_d9]

-- Lower estimates use the tangent inequality with reversed arguments.
private theorem lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - (y/x-1) ≤ log x := by
  linarith [tangent hy hx]

set_option maxHeartbeats 800000
theorem short_lower : 273586/1000000 ≤ shortGain := by
  have h0 := lower (by norm_num : (0:ℝ) < 69/50) (by norm_num : (0:ℝ) < 5^10/(2^18*3^3))
  conv at h0 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h1 := lower (by norm_num : (0:ℝ) < 100000/87561) (by norm_num : (0:ℝ) < 2^17*5^3/3^15)
  conv at h1 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h2 := lower (by norm_num : (0:ℝ) < 80000/85023) (by norm_num : (0:ℝ) < 2^5*5^6/3^12)
  conv at h2 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h3 := lower (by norm_num : (0:ℝ) < 335/464) (by norm_num : (0:ℝ) < 5^18/(2^28*3^9))
  conv at h3 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  norm_num [shortGain, R, a, b, L] at *
  linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.log_three_lt_d9,
    Real.log_three_gt_d9, Real.log_five_lt_d9, Real.log_five_gt_d9]

theorem long_lower : 1170245/10000000 ≤ longGain := by
  have h0 := lower (by norm_num : (0:ℝ) < 69/50) (by norm_num : (0:ℝ) < 5^10/(2^18*3^3))
  conv at h0 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h1 := lower (by norm_num : (0:ℝ) < 50000/28773) (by norm_num : (0:ℝ) < 2^35/(3^4*5^12))
  conv at h1 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h2 := lower (by norm_num : (0:ℝ) < 10000/9313) (by norm_num : (0:ℝ) < 2^21/5^9)
  conv at h2 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  have h3 := lower (by norm_num : (0:ℝ) < 3125/4031) (by norm_num : (0:ℝ) < 5^9/(2^7*3^9))
  conv at h3 => lhs; lhs; simp (disch := positivity) only [Real.log_div, Real.log_mul, Real.log_pow]
  norm_num [longGain, R, a, b, L] at *
  linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.log_three_lt_d9,
    Real.log_three_gt_d9, Real.log_five_lt_d9, Real.log_five_gt_d9]

theorem unit_gain : s ≤ 3*(shortGain+longGain) := by
  unfold s
  linarith [short_lower,long_lower]

end
end Erdos366
