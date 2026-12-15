import Erdos366.Coordinates
import Mathlib.Tactic.LinearCombination
open scoped Classical
namespace Erdos366
noncomputable section
namespace Place
variable {W K : Type} [CommRing W] [Field K]

/-- The three primitive integer changes of rows at 2. -/
def admissible (P : Place 2 W K) (a b t : K) : Prop :=
  (b ≠ 0 ∧ P.V b⁻¹ 0 ∧ t = a/b) ∨ (a ≠ 0 ∧ P.V a⁻¹ 0 ∧ t = (a+b)/a) ∨ (a ≠ 0 ∧ P.V a⁻¹ 0 ∧ t = b/a)

structure RootsTwo (P : Place 2 W K) (z : K) : Prop where
  equation : z^2+z+1 = 0
  two : P.V 2 1
  zint : P.V z 0
  unramified : ∀ k ∈ ({1,-1,z,-z,z^2,-z^2} : Finset K), P.V (P.coeff k) 0
  sep1 : ¬ P.near (z-1)
  sep2 : ¬ P.near (z^2-1)
  sep3 : ¬ P.near (z^2-z)

def regular (P : Place 2 W K) (k : K) := P.V k 0 ∧ P.V (P.coeff k) 0

theorem selectTwo {P : Place 2 W K} {z U : K} {c : ℝ}
    (root : RootsTwo P z) (hc : c ≤ 1) (hp : 0 < c)
    (iu : P.V U 0) (ht : P.V (U^6-1) (2*c)) :
    ∃ t, P.admissible (1-U) (z-z^2*U) t ∧ P.TwoRow U t c := by
  have iz := root.zint
  have iz2 : P.V (z^2) 0 := by simpa [sq] using P.int_mul iz iz
  have za : P.regular z := ⟨iz,root.unramified z (by simp)⟩
  have zb : P.regular (z^2) := ⟨iz2,root.unramified _ (by simp)⟩
  have zc : P.regular (-z^2) := ⟨P.neg iz2,root.unramified _ (by simp)⟩
  have plus : P.regular 1 := ⟨P.one,root.unramified _ (by simp)⟩
  have minus : P.regular (-1) := ⟨P.neg P.one,root.unramified _ (by simp)⟩
  have eq := root.equation
  have cube : z^3 = 1 := by linear_combination (z-1)*eq
  have fact : U^3-1 = (U-1)*(U-z)*(U-z^2) := by
    linear_combination (U^2-U)*eq + (1-U)*cube
  have h := P.positiveSign root.two hc ht
  rw [fact] at h
  have dist := P.separate h (P.int_sub iu P.one) (P.int_sub iu iz) (P.int_sub iu iz2)
    (by rw [show U-1-(U-z) = z-1 by ring]; exact root.sep1)
    (by rw [show U-1-(U-z^2) = z^2-1 by ring]; exact root.sep2)
    (by rw [show U-z-(U-z^2) = z^2-z by ring]; exact root.sep3)
  have da := P.int_sub P.one iu
  have db := P.int_sub iz (P.int_mul iz2 iu)
  have prim : P.near (1-U) → ¬ P.near (z-z^2*U) := by
    intro ha hb
    apply root.sep3
    have hk := P.sub_near (P.mul_near iz2 ha) hb
    rwa [show z^2*(1-U)-(z-z^2*U) = z^2-z by ring] at hk
  rcases dist with h1 | hz | hzz
  · have ha : P.near (1-U) := by simpa using P.neg_near (show P.near (U-1) from ⟨c,hp,h1⟩)
    have nb := prim ha
    refine ⟨_,Or.inl ⟨P.nz nb,P.unit _ db nb,rfl⟩,?_⟩
    refine ⟨-1,1,z,-z^2,c,c,by linarith,by simpa using h1,?_,iu,?_,minus,plus,za,zc⟩
    · rw [div_eq_mul_inv]; ring
    · simpa [sub_eq_add_neg] using P.unit _ db nb
  · have na : ¬ P.near (1-U) := by
      intro hh
      apply root.sep1
      have hy := P.add_near hh (show P.near (U-z) from ⟨c,hp,hz⟩)
      simpa using P.neg_near hy
    refine ⟨_,Or.inr (Or.inl ⟨P.nz na,P.unit _ da na,rfl⟩),?_⟩
    refine ⟨z,z,1,-1,c,c,by linarith,by simpa using hz,?_,iu,?_,za,za,plus,minus⟩
    · have he : 1-U+(z-z^2*U) = z*(U-z) := by linear_combination (1-U)*eq
      rw [he,div_eq_mul_inv]; ring
    · simpa [sub_eq_add_neg] using P.unit _ da na
  · have na : ¬ P.near (1-U) := by
      intro hh
      apply root.sep2
      have hy := P.add_near hh (show P.near (U-z^2) from ⟨c,hp,hzz⟩)
      simpa using P.neg_near hy
    refine ⟨_,Or.inr (Or.inr ⟨P.nz na,P.unit _ da na,rfl⟩),?_⟩
    refine ⟨-z^2,z^2,1,-1,c,c,by linarith,by simpa using hzz,?_,iu,?_,zc,zb,plus,minus⟩
    · have he : z-z^2*U = -z^2*(U-z^2) := by linear_combination -z*cube
      rw [he,div_eq_mul_inv]; ring
    · simpa [sub_eq_add_neg] using P.unit _ da na
end Place
end
end Erdos366
