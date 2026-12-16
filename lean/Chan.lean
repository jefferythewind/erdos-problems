import Progressions

namespace Erdos366.Progressions

/-- The scale in a reduced progression is itself powerful. -/
theorem full_scale {x d g : ℕ} (hc : x.Coprime d)
    (a : Full 2 (g*x)) (b : Full 2 (g*(x+d))) : Full 2 g := by
  intro p hp h
  by_cases u : p ∣ x
  · have v : ¬ p ∣ x+d := fun w =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,u,(Nat.dvd_add_iff_right u).mpr w⟩ hc
    exact ((hp.coprime_iff_not_dvd.mpr v).pow_left 2).dvd_of_dvd_mul_right
      (b p hp (dvd_mul_of_dvd_left h _))
  exact ((hp.coprime_iff_not_dvd.mpr u).pow_left 2).dvd_of_dvd_mul_right
    (a p hp (dvd_mul_of_dvd_left h _))

theorem radical_scale {k x d g : ℕ} (hk : 2 ≤ k) (hc : x.Coprime d)
    (h : ∀ i < k, Full 2 (g*(x+i*d))) :
    let P := ∏ i ∈ Finset.range k, (x+i*d)
    (∏ p ∈ P.primeFactors, p)^4 ∣ g*P^2 := by
  intro P
  have hg := full_scale (g := g) hc (by simpa using h 0 (by omega))
    (by simpa using h 1 (by omega))
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp
      ((((Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hq).1).mpr ne).pow_left 4).pow_right 4)
  intro p hmem
  obtain ⟨hp,hpP,_⟩ := Nat.mem_primeFactors.mp hmem
  by_cases u : p ∣ g
  · rw [show p^4 = p^2*p^2 by ring]
    exact Nat.mul_dvd_mul (hg p hp u) (pow_dvd_pow_of_dvd hpP 2)
  obtain ⟨i,hi,vi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => x+i*d)).mp hpP
  have v := ((hp.coprime_iff_not_dvd.mpr u).pow_left 2).dvd_of_dvd_mul_left
    (h i (Finset.mem_range.mp hi) p hp (dvd_mul_of_dvd_right vi _))
  have w : p^2 ∣ P := v.trans (Finset.dvd_prod_of_mem (fun i => x+i*d) hi)
  rw [show p^4 = (p^2)^2 by ring]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd w 2) _

theorem extend_pair {x : ℕ} (a : Full 2 x) (b : Full 2 (x+1)) (k i : ℕ) (hi : i < k) :
    let T := ∏ j ∈ Finset.Ico 2 k, (x+j)
    Full 2 (x*T^2+i*T^2) := by
  intro T
  rw [← add_mul]
  have t := power T 2 (by decide)
  by_cases u : i < 2
  · interval_cases i
    · simpa using joinFull a t
    · exact joinFull b t
  have v : x+i ∣ T := Finset.dvd_prod_of_mem (fun j => x+j)
    (Finset.mem_Ico.mpr ⟨by omega,hi⟩)
  obtain ⟨w,hw⟩ := v
  rw [hw, show (x+i)*((x+i)*w)^2 = (x+i)^3*w^2 by ring]
  exact joinFull (power _ _ (by decide)) (power _ _ (by decide))

/-- A direct abc identity for four terms. -/
theorem four_identity (x d : ℕ) :
    x*(x+2*d)^3+d^3*(2*x+3*d)=(x+d)^3*(x+3*d) := by ring

/-- The reduced abc triple in the length-three argument. -/
theorem three_identity (x d : ℕ) : x*(x+2*d)+d^2=(x+d)^2 := by ring

theorem three_primitive {x d : ℕ} (hc : x.Coprime d) :
    (x*(x+2*d)).Coprime (d^2) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.mul_left hc
  rw [Nat.coprime_add_mul_right_left]
  exact hc

#print axioms full_scale
#print axioms radical_scale
#print axioms extend_pair
#print axioms four_identity
#print axioms three_identity
#print axioms three_primitive
end Erdos366.Progressions
