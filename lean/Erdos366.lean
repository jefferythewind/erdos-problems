import Erdos366.Sources
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos366
open Real

/-- The one orientation of the external computation needed here. -/
def FiniteExclusion : Prop :=
  ∀ n : ℕ, n+1 ≤ 10^31 → ¬ Candidate n

theorem arch_error {X t : ℝ} (hX : 2^98 < X)
    (ht : t^9 ≤ 2000/(64*X)) : 2000/(64*X) + 12*t < 1/100 := by
  have pos : 0 < 64*X := by linarith
  have small : 2000/(64*X) < (1/1250 : ℝ)^9 := by
    rw [div_lt_iff₀ pos]
    linarith
  have tsmall : t < 1/1250 := by
    by_contra! h
    exact (ht.trans_lt small).not_ge (pow_le_pow_left₀ (by norm_num) h 9)
  linarith

/-- Logarithmic form of X < 2^98.65. -/
theorem cutoff {F : System} (spectral : SpectralInput F) (mapData : MapInput F)
    {n : ℕ} (h : Candidate n) :
    log ((n+1 : ℕ) : ℝ) < 9865/100 * log 2 := by
  have l2 := Real.log_two_gt_d9
  by_cases hx : 2^98 < n+1
  · obtain ⟨x,y,φ,r,t,hx2,hy3,hφ,rfl,ht,global⟩ :=
      analytic_of_sources spectral mapData n h hx
    have big : (2:ℝ)^98 < ((n+1 : ℕ) : ℝ) := by exact_mod_cast hx
    have err := arch_error big ht
    have b₂ := mul_le_mul_of_nonneg_right (two_bound hx2) (by linarith : 0 ≤ log 2)
    have b₃ := mul_le_mul_of_nonneg_right (three_bound hy3)
      (Real.log_pos (by norm_num : (1:ℝ) < 3)).le
    have h64 : log 64 = 6*log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
      norm_num
    unfold s at global
    linarith only [l2, Real.log_three_lt_d9, b₂, b₃, global, err, hφ, h64]
  · have small : ((n+1 : ℕ) : ℝ) ≤ (2:ℝ)^98 := by exact_mod_cast le_of_not_gt hx
    have hh := Real.log_le_log (by positivity) small
    rw [Real.log_pow] at hh
    norm_num at hh ⊢
    linarith

theorem below_search {F : System} (spectral : SpectralInput F) (mapData : MapInput F)
    {n : ℕ} (h : Candidate n) :
    n+1 ≤ 10^31 := by
  have hh := cutoff spectral mapData h
  have step : log ((n+1 : ℕ) : ℝ) < log ((2:ℝ)^99) := by
    rw [Real.log_pow]
    norm_num at hh ⊢
    linarith [Real.log_two_gt_d9]
  have hn : ((n+1 : ℕ) : ℝ) < (2:ℝ)^99 :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp step
  have lt : n+1 < 2^99 := by exact_mod_cast hn
  exact lt.le.trans (by norm_num)

/-- The conditional negative answer, relative to the shared family. -/
theorem erdos_366 {F : System} (spectral : SpectralInput F) (mapData : MapInput F)
    (finite : FiniteExclusion) :
    ¬ ∃ n : ℕ, 0 < n ∧ Full 2 n ∧ Full 3 (n+1) := by
  rintro ⟨n, h⟩
  exact finite n (below_search spectral mapData h) h

#print axioms Chart.kernel
#print axioms analytic_of_sources
#print axioms cutoff
#print axioms erdos_366
end Erdos366
