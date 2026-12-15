import Reverse
/-! Conditional consequences for Erdős 137 (length three) and 364.
The finite inputs concern positive integers only. -/
namespace Erdos366
namespace Neighbours

def Forward := ∀ n : ℕ, 0 < n → Full 2 n → Full 3 (n+1) → False
def Backward := ∀ n : ℕ, 0 < n → Full 3 n → Full 2 (n+1) → n = 8 ∨ n = 12167

theorem forward {F : System} (s : SpectralInput F) (m : MapInput F)
    (j : FiniteExclusion) : Forward :=
  fun n hn h g => erdos_366 s m j ⟨n,hn,h,g⟩

theorem backward {F : System} (s : Reverse.SpectralInput F) (m : Reverse.MapInput F)
    (j : Reverse.FiniteList) : Backward :=
  fun _ hn h g => Reverse.only_two s m j ⟨hn,g,h⟩

theorem witnesses : Reverse.Candidate 8 ∧ Reverse.Candidate 12167 := by
  have test : ∀ p : ℕ, Nat.Prime p → p ∣ 12168 → p = 2 ∨ p = 3 ∨ p = 13 := by
    intro p hp h
    rw [show (12168:ℕ) = 2^3 * 3^2 * 13^2 by decide] at h
    rw [hp.dvd_mul, hp.dvd_mul] at h
    rcases h with (h|h)|h
    · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
    · exact Or.inr (Or.inl (((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one))
    · exact Or.inr (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 13)).mp
        (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one))
  refine ⟨⟨by decide,?_,?_⟩,⟨by decide,?_,?_⟩⟩
  · intro p hp h
    have : p = 3 := ((Nat.dvd_prime Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3^2 from h))).resolve_left hp.ne_one
    subst p; decide
  · intro p hp h
    have : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^3 from h))).resolve_left hp.ne_one
    subst p; decide
  · intro p hp h
    rcases test p hp h with rfl|rfl|rfl <;> decide
  · intro p hp h
    have : p = 23 := ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp
      (hp.dvd_of_dvd_pow (show p ∣ 23^3 from h))).resolve_left hp.ne_one
    subst p; decide

theorem consecutive (fw : Forward) (bw : Backward) (n : ℕ) (hn : 0 < n) :
    (Full 2 n ∧ Full 3 (n+1) ∨ Full 3 n ∧ Full 2 (n+1)) ↔ n = 8 ∨ n = 12167 := by
  constructor
  · rintro (⟨h,g⟩ | ⟨g,h⟩)
    · exact (fw n hn h g).elim
    · exact bw n hn g h
  · rintro (rfl|rfl)
    · exact Or.inr ⟨witnesses.1.2.2,witnesses.1.2.1⟩
    · exact Or.inr ⟨witnesses.2.2.2,witnesses.2.2.1⟩

private theorem apart {p n : ℕ} (hp : p.Prime) (h : p ∣ n) (g : p ∣ n+1) : False := by
  have h1 : p ∣ 1 := by simpa using Nat.dvd_sub g h
  exact hp.ne_one (Nat.dvd_one.mp h1)

private theorem apart2 {p n : ℕ} (hp : p.Prime) (h : p ∣ n) (g : p ∣ n+2) : p = 2 := by
  have h2 : p ∣ 2 := by simpa using Nat.dvd_sub g h
  exact ((Nat.dvd_prime Nat.prime_two).mp h2).resolve_left hp.ne_one

theorem middle {n : ℕ} (h : Full 2 (n*(n+1)*(n+2))) : Full 2 (n+1) := by
  intro p hp hd
  have t := h p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd n) (n+2))
  have l := hp.coprime_iff_not_dvd.mpr (fun hn => apart hp hn hd)
  have r := hp.coprime_iff_not_dvd.mpr (apart hp hd)
  exact (l.pow_left 2).dvd_of_dvd_mul_left ((r.pow_left 2).dvd_of_dvd_mul_right t)

theorem endpoint {n : ℕ} (h : Full 2 (n*(n+1)*(n+2))) :
    Full 2 n ∨ Full 2 (n+2) := by
  by_cases hn : 2 ∣ n → 4 ∣ n
  · left
    intro p hp hd
    by_cases e : p = 2
    · subst p; exact hn hd
    have t := h p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd (n+1)) (n+2))
    have l := hp.coprime_iff_not_dvd.mpr (apart hp hd)
    have r := hp.coprime_iff_not_dvd.mpr (fun g => e (apart2 hp hd g))
    exact (l.pow_left 2).dvd_of_dvd_mul_right ((r.pow_left 2).dvd_of_dvd_mul_right t)
  · right
    intro p hp hd
    by_cases e : p = 2
    · subst p; norm_num; omega
    have t := h p hp (dvd_mul_of_dvd_right hd (n*(n+1)))
    have l := hp.coprime_iff_not_dvd.mpr (fun g => e (apart2 hp g hd))
    have r := hp.coprime_iff_not_dvd.mpr (fun g => apart hp g hd)
    rw [mul_assoc] at t
    exact (r.pow_left 2).dvd_of_dvd_mul_left ((l.pow_left 2).dvd_of_dvd_mul_left t)

theorem restriction137 (fw : Forward) (bw : Backward) {n : ℕ} (hn : 0 < n)
    (prod : Full 2 (n*(n+1)*(n+2))) :
    ¬Full 3 n ∧ ¬Full 3 (n+1) ∧ ¬Full 3 (n+2) := by
  have mid := middle prod
  refine ⟨?_,?_,fw _ (Nat.succ_pos n) mid⟩
  · intro h
    rcases bw n hn h mid with rfl|rfl
    · exact (by decide : ¬ 5^2 ∣ 8*9*10) (prod 5 (by decide) (by decide))
    · exact (by decide : ¬ 43^2 ∣ 12167*12168*12169) (prod 43 (by decide) (by decide))
  · intro h
    rcases endpoint prod with l|r
    · exact fw n hn l h
    · rcases bw _ (Nat.succ_pos n) h r with e|e
      · have : n = 7 := by omega
        subst n
        exact (by decide : ¬ 7^2 ∣ 7*8*9) (prod 7 (by decide) (by decide))
      · have : n = 12166 := by omega
        subst n
        exact (by decide : ¬ 7^2 ∣ 12166*12167*12168) (prod 7 (by decide) (by decide))

theorem restriction364 (fw : Forward) (bw : Backward) {n : ℕ} (hn : 0 < n)
    (l : Full 2 n) (m : Full 2 (n+1)) (r : Full 2 (n+2)) :
    ¬Full 3 n ∧ ¬Full 3 (n+1) ∧ ¬Full 3 (n+2) := by
  apply restriction137 fw bw hn
  intro p hp hd
  rw [hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h|h)|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (l p hp h) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (m p hp h) _) _
  · exact dvd_mul_of_dvd_right (r p hp h) _

#print axioms witnesses
#print axioms consecutive
#print axioms restriction137
#print axioms restriction364
end Neighbours
end Erdos366

namespace Erdos366.Neighbours

def ExactTwo (n p : ℕ) := p.Prime ∧ p^2 ∣ n ∧ ¬p^3 ∣ n

theorem exact_of_not_full {n} (h : Full 2 n) (k : ¬ Full 3 n) :
    ∃ p, ExactTwo n p := by
  unfold Full at k
  push Not at k
  obtain ⟨p,hp,d,e⟩ := k
  exact ⟨p,hp,h p hp d,e⟩

theorem triple_primes (fw : Forward) (bw : Backward) {n : ℕ} (hn : 0 < n)
    (l : Full 2 n) (m : Full 2 (n+1)) (r : Full 2 (n+2)) :
    ∃ p q t, ExactTwo n p ∧ ExactTwo (n+1) q ∧ ExactTwo (n+2) t ∧
      p ≠ q ∧ q ≠ t ∧ p ≠ t := by
  obtain ⟨a,b,c⟩ := restriction364 fw bw hn l m r
  obtain ⟨p,hp⟩ := exact_of_not_full l a
  obtain ⟨q,hq⟩ := exact_of_not_full m b
  obtain ⟨t,ht⟩ := exact_of_not_full r c
  have dp := dvd_trans (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) hp.2.1
  have dq := dvd_trans (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)) hq.2.1
  have dt := dvd_trans (dvd_pow_self t (by decide : (2:ℕ) ≠ 0)) ht.2.1
  refine ⟨p,q,t,hp,hq,ht,?_,?_,?_⟩
  · rintro rfl; exact apart hp.1 dp dq
  · rintro rfl; exact apart hq.1 dq dt
  · rintro rfl
    have h2 := apart2 hp.1 dp dt
    subst p
    have hh : 4 ∣ 2 := by simpa using Nat.dvd_sub ht.2.1 hp.2.1
    exact (by decide : ¬4 ∣ (2:ℕ)) hh

theorem product_prime (fw : Forward) (bw : Backward) {n : ℕ} (hn : 0 < n)
    (h : Full 2 (n*(n+1)*(n+2))) :
    ∃ p, ExactTwo (n+1) p ∧ ExactTwo (n*(n+1)*(n+2)) p := by
  obtain ⟨p,hp,dp,k⟩ := exact_of_not_full (middle h) (restriction137 fw bw hn h).2.1
  have hd := dvd_trans (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) dp
  have l := hp.coprime_iff_not_dvd.mpr (fun hn => apart hp hn hd)
  have r := hp.coprime_iff_not_dvd.mpr (apart hp hd)
  refine ⟨p,⟨hp,dp,k⟩,hp,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dp _) _,?_⟩
  exact fun t => k ((l.pow_left 3).dvd_of_dvd_mul_left ((r.pow_left 3).dvd_of_dvd_mul_right t))

/-- Joint conclusion with all mathematical premises exposed. -/
theorem two_sided {F G : System}
    (o : SpectralInput F) (m : MapInput F) (j : FiniteExclusion)
    (o' : Reverse.SpectralInput G) (m' : Reverse.MapInput G) (j' : Reverse.FiniteList) :
    (∀ n : ℕ, 0 < n →
      ((Full 2 n ∧ Full 3 (n+1) ∨ Full 3 n ∧ Full 2 (n+1)) ↔ n = 8 ∨ n = 12167)) ∧
    (∀ n : ℕ, 0 < n → Full 2 (n*(n+1)*(n+2)) →
      ∃ p, ExactTwo (n+1) p ∧ ExactTwo (n*(n+1)*(n+2)) p) ∧
    (∀ n : ℕ, 0 < n → Full 2 n → Full 2 (n+1) → Full 2 (n+2) →
      ∃ p q t, ExactTwo n p ∧ ExactTwo (n+1) q ∧ ExactTwo (n+2) t ∧
      p ≠ q ∧ q ≠ t ∧ p ≠ t) := by
  have fw := forward o m j
  have bw := backward o' m' j'
  exact ⟨consecutive fw bw, fun _ => product_prime fw bw, fun _ => triple_primes fw bw⟩

#print axioms two_sided
end Erdos366.Neighbours

namespace Erdos366.Neighbours
theorem no_adjacent_cubefull {F : System} (s : SpectralInput F) (m : MapInput F)
    (j : FiniteExclusion) {n : ℕ} (hn : 0 < n) (h : Full 3 n) :
    ¬ Full 3 (n+1) := by
  apply forward s m j n hn
  intro p hp hd
  exact dvd_trans (pow_dvd_pow p (by decide : (2:ℕ) ≤ 3)) (h p hp hd)
#print axioms no_adjacent_cubefull
end Erdos366.Neighbours
