import Erdos366.Places
import Mathlib.Analysis.Complex.Basic

namespace Erdos366
noncomputable section
open Real

def Root (X : ℝ) (z : ℂ) : Prop :=
  (z-1)*(z-9)^3 + 64*(X:ℂ)*z^3 = 0

def poly (X : ℝ) (u : ℂ) :=
  (u^6-1)*(u^6-9)^3 + 64*(X:ℂ)*(u^6)^3

theorem circle_bound {X : ℝ} (hx : 0 < X) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖poly X u‖ ≤ 64*X + 2000 := by
  unfold poly
  apply (norm_add_le _ _).trans
  have a : ‖u^6-1‖ ≤ 2 := by
    have k := norm_sub_le (u^6) (1:ℂ)
    rw [norm_pow,hu,norm_one] at k
    norm_num at k
    exact k
  have b : ‖u^6-9‖ ≤ 10 := by
    have k := norm_sub_le (u^6) (9:ℂ)
    rw [norm_pow,hu] at k
    norm_num at k
    exact k
  rw [norm_mul,norm_pow,norm_mul,norm_mul,norm_pow,norm_pow,hu,
      Complex.norm_real, Real.norm_eq_abs,abs_of_pos hx]
  have t := mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) b 3)
    (pow_nonneg (norm_nonneg _) _) (by norm_num)
  norm_num at t ⊢
  linarith


def excess (z : ℂ) : ℝ := (min ‖z‖ ‖z‖⁻¹) ^ ((3:ℝ)⁻¹)

theorem root_size {X : ℝ} {z : ℂ} (hx : 0 < X) (h : Root X z) :
    64*X*‖z‖^3 ≤ (‖z‖+1)*(‖z‖+9)^3 := by
  have e := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at e
  have h64 : ‖(64:ℂ)‖ = 64 := by norm_num
  rw [h64] at e
  rw [e]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simpa using norm_sub_le z 1
  · exact pow_le_pow_left₀ (by positivity) (by simpa using norm_sub_le z 9) 3

theorem root_small {X : ℝ} {z : ℂ} (hx : 0 < X) (h : Root X z) :
    (min ‖z‖ ‖z‖⁻¹)^3 ≤ 2000/(64*X) := by
  have e := root_size hx h
  rw [le_div_iff₀ (by positivity : 0 < 64*X)]
  rcases le_total ‖z‖ 1 with hs | hs
  · have a : (‖z‖+1)*(‖z‖+9)^3 ≤ 2*10^3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        (by positivity) (by norm_num)
    have b := pow_le_pow_left₀ (le_min (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg z)))
      (min_le_left ‖z‖ ‖z‖⁻¹) 3
    linarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 64*X)]
  · have pos : 0 < ‖z‖ := by linarith
    have a : (‖z‖+1)*(‖z‖+9)^3 ≤ (2*‖z‖)*(10*‖z‖)^3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        (by positivity) (by positivity)
    have b : 64*X ≤ 2000*‖z‖ := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖z‖^3)
      linarith
    have c : 64*X ≤ 2000*‖z‖^3 :=
      b.trans (by gcongr; exact le_self_pow₀ hs (by decide))
    have d := pow_le_pow_left₀ (le_min (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg z)))
      (min_le_right ‖z‖ ‖z‖⁻¹) 3
    apply (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 64*X)).trans
    rw [inv_pow, inv_mul_le_iff₀ (by positivity : 0 < ‖z‖^3), mul_comm]
    linarith

theorem root_not_unit {X : ℝ} {z : ℂ} (hx : 2^98 < X) (h : Root X z) :
    ‖z‖ ≠ 1 := by
  intro hz
  have h1 := root_size (by linarith : 0 < X) h
  rw [hz] at h1
  linarith

theorem excess_bound {X : ℝ} {z : ℂ} (hx : 0 < X) (h : Root X z) :
    excess z ^ 9 ≤ 2000/(64*X) := by
  have h3 : excess z ^ 3 = min ‖z‖ ‖z‖⁻¹ := by
    unfold excess
    simpa using Real.rpow_inv_natCast_pow (le_min (norm_nonneg z)
      (inv_nonneg.mpr (norm_nonneg z))) (by decide : (3:ℕ) ≠ 0)
  rw [show (9:ℕ) = 3*3 by decide, pow_mul, h3]
  exact root_small hx h

theorem arch_sum {X : ℝ} {z : Fin 24 → ℂ} (hx : 0 < X)
    (h : ∀ i, Root X (z i)) :
    ∃ t : ℝ, t^9 ≤ 2000/(64*X) ∧
      log (64*X+2000) + (∑ i, log (1+excess (z i)))/2 ≤
        log X + log 64 + 2000/(64*X) + 12*t := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => excess (z j)) Finset.univ_nonempty
  refine ⟨_,excess_bound hx (h i),?_⟩
  have individual : ∀ j ∈ Finset.univ, log (1+excess (z j)) ≤ excess (z i) := by
    intro j hj
    have hn : 0 ≤ excess (z j) := Real.rpow_nonneg
      (le_min (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))) _
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+excess (z j))
    linarith [hi j hj]
  have total := Finset.univ.sum_le_card_nsmul _ _ individual
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at total
  have iden : 64*X+2000 = 64*X*(1+2000/(64*X)) := by field_simp
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+2000/(64*X))
  rw [iden, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne']
  linarith
end
end Erdos366
