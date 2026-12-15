import Erdos366.Orbits
namespace Erdos366
noncomputable section

/-- Further elementary valuation laws at a place. The factor rule says
that the product of two elements strictly below their respective thresholds
is strictly below the sum threshold. -/
structure Place (p : ℝ) (W K : Type) [CommRing W] [Field K] extends Evaluation p W K where
  one : V 1 0
  zero : ∀ r, V 0 r
  factor : ∀ x y r s, V (x*y) (r+s) → V x r ∨ V y s
  unit : ∀ x, V x 0 → (¬ ∃ r : ℝ, 0 < r ∧ V x r) → V x⁻¹ 0

namespace Place
variable {W K : Type} [CommRing W] [Field K] {p : ℝ} (P : Place p W K)
def near (x : K) := ∃ r : ℝ, 0 < r ∧ P.V x r

theorem add_near {x y} (h : P.near x) (k : P.near y) : P.near (x+y) := by
  obtain ⟨r,hr,hx⟩ := h
  obtain ⟨s,hs,hy⟩ := k
  exact ⟨min r s,lt_min hr hs,P.add (P.down hx (min_le_left _ _)) (P.down hy (min_le_right _ _))⟩

theorem neg_near {x} (h : P.near x) : P.near (-x) := by
  obtain ⟨r,hr,hx⟩ := h
  exact ⟨r,hr,P.neg hx⟩

theorem sub_near {x y} (h : P.near x) (k : P.near y) : P.near (x-y) := by
  rw [sub_eq_add_neg]
  exact P.add_near h (P.neg_near k)

theorem mul_near {x y} (h : P.V x 0) (k : P.near y) : P.near (x*y) := by
  obtain ⟨r,hr,hy⟩ := k
  exact ⟨r,hr,by simpa using P.mul h hy⟩

theorem int_mul {x y} (h : P.V x 0) (k : P.V y 0) : P.V (x*y) 0 := by
  simpa using P.mul h k

theorem int_sub {x y} (h : P.V x 0) (k : P.V y 0) : P.V (x-y) 0 := by
  rw [sub_eq_add_neg]
  exact P.add h (P.neg k)

theorem nz {x} (h : ¬ P.near x) : x ≠ 0 := by
  rintro rfl
  exact h ⟨1,by norm_num,P.zero _⟩

theorem extract {x y z c} (prod : P.V (x*y*z) c) (hy : P.V y 0)
    (hz : P.V z 0) (ny : ¬ P.near y) (nz : ¬ P.near z) : P.V x c := by
  have h := P.mul (P.mul prod (P.unit z hz nz)) (P.unit y hy ny)
  rwa [mul_inv_cancel_right₀ (P.nz nz), mul_inv_cancel_right₀ (P.nz ny), add_zero,add_zero] at h

/-- One of three separated factors carries all the positive valuation. -/
theorem separate {x y z c} (h : P.V (x*y*z) c)
    (ix : P.V x 0) (iy : P.V y 0) (iz : P.V z 0)
    (xy : ¬ P.near (x-y)) (xz : ¬ P.near (x-z)) (yz : ¬ P.near (y-z)) :
    P.V x c ∨ P.V y c ∨ P.V z c := by
  by_cases nx : P.near x
  · exact Or.inl (P.extract h iy iz (fun ny => xy (P.sub_near nx ny))
      (fun nz => xz (P.sub_near nx nz)))
  by_cases ny : P.near y
  · rw [mul_comm x y] at h
    exact Or.inr (Or.inl (P.extract h ix iz nx (fun nz => yz (P.sub_near ny nz))))
  · rw [show x*y*z = z*x*y by ring] at h
    exact Or.inr (Or.inr (P.extract h ix iy nx ny))

/-- At 2 all the required contacts are at most one. The identity
(U³−1)(U³+1)=T−1 lets us use the positive sign in all cases. -/
theorem positiveSign {U : K} {c : ℝ} (h2 : P.V 2 1)
    (hc : c ≤ 1) (h : P.V (U^6-1) (2*c)) : P.V (U^3-1) c := by
  rw [show U^6-1 = (U^3-1)*(U^3+1) by ring, two_mul] at h
  rcases P.factor _ _ _ _ h with ht | ht
  · exact ht
  · have k := P.add ht (P.neg (P.down h2 hc))
    rwa [show U^3+1 + -(2:K) = U^3-1 by ring] at k

theorem sixth_near {U : K} (hu : P.V U 0) (h : P.near (U-1)) :
    P.near (U^6-1) := by
  have aux : ∀ n : ℕ, P.near (U^n-1) := by
    intro n
    induction n with
    | zero => simpa using (show P.near 0 from ⟨1,by norm_num,P.zero _⟩)
    | succ n ih =>
      rw [show U^(n+1)-1 = U*(U^n-1)+(U-1) by ring]
      exact P.add_near (P.mul_near hu ih) h
  exact aux 6

theorem denominator3 {U : K} (hu : P.V U 0) (oneUnit : ¬ P.near 1)
    (twoUnit : ¬ P.near 2) (residue : P.near U ∨ P.near (U^6+1)) :
    1-U ≠ 0 ∧ P.V (1-U)⁻¹ 0 := by
  have unit : ¬ P.near (1-U) := by
    intro h
    rcases residue with he | he
    · apply oneUnit
      simpa using P.add_near h he
    · have k := P.sub_near he (P.sixth_near hu (by simpa using P.neg_near h))
      rw [show U^6+1-(U^6-1) = 2 by ring] at k
      exact twoUnit k
  exact ⟨P.nz unit,P.unit _ (P.int_sub P.one hu) unit⟩
end Place
end
end Erdos366
