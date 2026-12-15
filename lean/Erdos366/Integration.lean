import Erdos366.Targets
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Erdos366
noncomputable section
open MeasureTheory Set intervalIntegral

/-- The unscaled raw orbit score is constant when the orders are fixed,
since the weight is zero. -/
abbrev Scores := ℕ × ℕ × ℕ → ℝ
def density (p : ℝ) (F : Scores) (u : ℝ) :=
  F (orderAt u, orderAt (p*u), orderAt (p^2*u)) * u^(-2:ℤ)

def charge (p : ℝ) (F : Scores) : ℝ :=
  -(∫ u in 1..p, density p F u)/R

private def Piece (f : ℝ → ℝ) (l h v : ℝ) : Prop :=
  IntervalIntegrable f volume l h ∧ (∫ u in l..h, f u) = v

private theorem Piece.join {f l h k x y} (a : Piece f l h x) (b : Piece f h k y) :
    Piece f l k (x+y) :=
  ⟨a.1.trans b.1, by rw [← integral_add_adjacent_intervals a.1 b.1, a.2, b.2]⟩

private theorem piece {f : ℝ → ℝ} {l h v : ℝ} (hl : 0 < l) (hh : l ≤ h)
    (eq : ∀ u, l ≤ u → u < h → f u = v*u^(-2:ℤ)) :
    Piece f l h (v*(1/l-1/h)) := by
  have co : ContinuousOn (fun u : ℝ => v*u^(-2:ℤ)) (Icc l h) := by
    apply continuousOn_const.mul
    exact continuousOn_id.zpow₀ (-2) (fun u hu => Or.inl (hl.trans_le hu.1).ne')
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ico_of_le hh).mpr
    exact (co.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun u hu => (eq u hu.1 hu.2).symm) measurableSet_Ico
  · have he : EqOn f (fun u => v*u^(-2:ℤ)) (uIoo l h) := by
      rw [uIoo_of_le hh]
      exact fun u hu => eq u hu.1.le hu.2
    rw [integral_congr_uIoo he, intervalIntegral.integral_const_mul,
      integral_zpow (Or.inr ⟨by decide, by rw [uIcc_of_le hh]; exact fun k => hl.not_ge k.1⟩)]
    norm_num
    ring_nf
    simp

set_option maxHeartbeats 1200000
-- Step integrals with all endpoints assigned by the half-open profile.
theorem integrate2 (F : Scores) : charge 2 F =
    lossTwo (2*F (1,2,0)) (2*F (2,2,0)) (2*F (2,1,0)) (4*(F (1,2,1)-F (1,2,0))) := by
  have h0 := piece (f := density 2 F) (l := 1) (h := L/4) (v := F (1,2,1))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 2 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (2:ℝ)^2 = 4 by norm_num,profile2 lo hi]
      rw [ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < a),
          ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < L/4)])
  have h1 := piece (f := density 2 F) (l := L/4) (h := a) (v := F (1,2,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 2 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (2:ℝ)^2 = 4 by norm_num,profile2 lo hi]
      rw [ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < a),
          ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < L/4)])
  have h2 := piece (f := density 2 F) (l := a) (h := b/2) (v := F (2,2,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 2 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (2:ℝ)^2 = 4 by norm_num,profile2 lo hi]
      rw [ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < a),
          ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < b/2)])
  have h3 := piece (f := density 2 F) (l := b/2) (h := 2) (v := F (2,1,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 2 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (2:ℝ)^2 = 4 by norm_num,profile2 lo hi]
      rw [ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < a),
          ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < b/2)])
  unfold charge
  rw [(((h0.join h1).join h2).join h3).2]
  norm_num [lossTwo,lossThree,mass,R,a,b,L]
  ring

theorem integrate3 (F : Scores) : charge 3 F =
    lossThree (3*F (1,2,0)) (3*F (1,1,0)) (3*F (2,1,0)) (F (2,0,0)) := by
  have h0 := piece (f := density 3 F) (l := 1) (h := b/3) (v := F (1,2,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 3 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (3:ℝ)^2 = 9 by norm_num,profile3 lo hi]
      rw [ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < b/3)])
  have h1 := piece (f := density 3 F) (l := b/3) (h := a) (v := F (1,1,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 3 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (3:ℝ)^2 = 9 by norm_num,profile3 lo hi]
      rw [ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < b/3),
          ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < a)])
  have h2 := piece (f := density 3 F) (l := a) (h := L/3) (v := F (2,1,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 3 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (3:ℝ)^2 = 9 by norm_num,profile3 lo hi]
      rw [ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < b/3),
          ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < a),
          ite_eq_left (by norm_num [a,b,L] at hu hv ⊢; linarith : u < L/3)])
  have h3 := piece (f := density 3 F) (l := L/3) (h := 3) (v := F (2,0,0))
    (by norm_num [a,b,L]) (by norm_num [a,b,L]) (by
      intro u hu hv
      have lo : 1 ≤ u := by norm_num [a,b,L] at hu hv ⊢; linarith
      have hi : u < 3 := by norm_num [a,b,L] at hu hv ⊢; linarith
      unfold density
      rw [show (3:ℝ)^2 = 9 by norm_num,profile3 lo hi]
      rw [ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < b/3),
          ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < a),
          ite_eq_right (by norm_num [a,b,L] at hu hv ⊢; linarith : ¬ u < L/3)])
  unfold charge
  rw [(((h0.join h1).join h2).join h3).2]
  norm_num [lossTwo,lossThree,mass,R,a,b,L]
  ring

end
end Erdos366
