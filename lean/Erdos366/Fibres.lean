import Erdos366.Readings
import Mathlib.Data.Nat.Factorization.Basic

namespace Erdos366
noncomputable section

def Full (k n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p^k ∣ n
def Candidate (n : ℕ) : Prop := 0 < n ∧ Full 2 n ∧ Full 3 (n+1)

theorem full_order {k n p : ℕ} (hn : 0 < n) (h : Full k n) (hp : p.Prime)
    (hd : p ∣ n) : k ≤ n.factorization p :=
  (hp.pow_dvd_iff_le_factorization hn.ne').mp (h p hp hd)

/-- The grouping operation is an actual sum of N losses. -/
def Group (N : ℕ) (P : ℝ → Prop) (u : ℝ) :=
  ∃ f : Fin N → ℝ, (∀ i, P (f i)) ∧ u = ∑ i, f i

theorem worst {N : ℕ} {P : ℝ → Prop} {u : ℝ} (hn : 0 < N) (h : Group N P u) :
    ∃ v, P v ∧ u ≤ (N:ℝ)*v := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image f ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  exact ⟨f i,hf i,by simpa [nsmul_eq_mul] using Finset.univ.sum_le_card_nsmul f (f i) hi⟩

theorem chosen2 {W K : Type} [CommRing W] [Field K] {P : Place 2 W K}
    {x y t} (h : P.admissible x y t) : Change P.toEvaluation x y t := by
  rcases h with ⟨nz,hi,rfl⟩ | ⟨nz,hi,rfl⟩ | ⟨nz,hi,rfl⟩
  · refine ⟨0,1,1,0,?_⟩
    simpa using And.intro nz hi
  · refine ⟨1,0,1,1,?_⟩
    simpa using And.intro nz hi
  · refine ⟨1,0,0,1,?_⟩
    simpa using And.intro nz hi

theorem chosen3 {W K : Type} [CommRing W] [Field K] {P : Place 3 W K}
    {U : K} (z : K) (nz : 1-U ≠ 0) (inv : P.V (1-U)⁻¹ 0) :
    Change P.toEvaluation (1-U) (z-z^2*U) (Evaluation.ratio z U - 1) := by
  refine ⟨1,0,-1,1,?_⟩
  norm_num [Evaluation.ratio, nz, inv]
  field_simp
  ring

/-- P2 zero-weight data before choosing a target. At 2 the measurement
must be available for each integral change of coordinates. Its value
does not depend on the choice. -/
def Mark2 (tau lower loss : ℝ) : Prop :=
  ∃ (W K : Type) (_rw₀ : CommRing W) (_fk₀ : Field K) (P : Place 2 W K)
    (U z : K), Place.RootsTwo P z ∧ P.V U 0 ∧ P.V (U^6-1) tau ∧
    P.V (P.coeff U) lower ∧
    P.measured (1-U) (z-z^2*U) loss

/-- At 3 include the two possible residue types and [H, (3.2)].
The denominator condition must be discharged before using the shear. -/
def Mark3 (lower loss : ℝ) : Prop :=
  ∃ (W K : Type) (_rw₀ : CommRing W) (_fk₀ : Field K) (P : Place 3 W K)
    (U z : K), P.V (z-1) (1/2) ∧ P.V (z^2-1) (1/2) ∧ P.V U 0 ∧
    ¬ P.near 1 ∧ ¬ P.near 2 ∧ (P.near U ∨ P.near (U^6+1)) ∧
    P.V (P.coeff U) lower ∧
    (∀ r, P.V (P.coeff U) r → 1-U ≠ 0 → P.V (1-U)⁻¹ 0 →
      P.V (P.coeff (Evaluation.ratio z U)) (min (-(1/2)) (1/2+r))) ∧
    P.measured (1-U) (z-z^2*U) loss

theorem group2 {N : ℕ} {u tau lower c D : ℝ} (h : Group N (Mark2 tau lower) u)
    (hn : 0 < N) (hc : 0 < c ∧ c ≤ 1) (hd : 0 ≤ D) (ht : 2*c ≤ tau) (hl : -D ≤ lower) :
    Block2 N c D u := by
  obtain ⟨v,⟨W,K,r,f,P,U,z,root,iu,hT,d,read⟩,hw⟩ := worst hn h
  obtain ⟨t,ad,row⟩ := Place.selectTwo root hc.2 hc.1 iu (P.down hT ht)
  have orb := orbit_two read (chosen2 ad)
  have bounds := P.atTwo row hc.1.le hd (P.down d hl)
  obtain ⟨l,m,n,hl',hm,hn',hcost⟩ := single2 bounds orb
  rw [one_mul] at hcost
  exact ⟨l,m,n,hl',hm,hn',hw.trans (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))⟩

theorem group3 {N : ℕ} {u lower D : ℝ} (h : Group N (Mark3 lower) u)
    (hn : 0 < N) (hd : 0 ≤ D) (hl : -D ≤ min (-(1/2)) (1/2+lower)) :
    Block3 N (1/2) D u := by
  obtain ⟨v,⟨W,K,r,f,P,U,z,hz,hz',iu,one,two,res,du,dr,read⟩,hw⟩ := worst hn h
  obtain ⟨nz,inv⟩ := P.denominator3 iu one two res
  have orb := orbit_three read (chosen3 (P := P) z nz inv)
  have row := P.atThree hd hz hz' iu nz inv P.one (P.down (dr _ du nz inv) hl)
  obtain ⟨l,m,n,hl',hm,hn',hcost⟩ := single3 row orb
  rw [one_mul] at hcost
  exact ⟨l,m,n,hl',hm,hn',hw.trans (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _))⟩

end
end Erdos366
