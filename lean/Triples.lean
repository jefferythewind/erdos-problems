import Erdos366
namespace Erdos366

private theorem sep {n p : ℕ} (hp : p.Prime) (h : p ∣ n) (g : p ∣ n+1) : False := by
  have h1 : p ∣ 1 := by simpa using Nat.dvd_sub g h
  exact hp.ne_one (Nat.dvd_one.mp h1)

/-- A length-three counterexample to #137 yields a counterexample to #366. -/
theorem to366 {n : ℕ} (hn : 0 < n) (h : Full 2 (n*(n+1)*(n+2))) :
    Candidate (n*(n+2)) := by
  have eq : n*(n+2)+1 = (n+1)^2 := by ring
  unfold Candidate
  rw [eq]
  refine ⟨by positivity,?_,?_⟩
  · intro p hp hd
    have mid : ¬p ∣ n+1 := by
      intro g
      rcases hp.dvd_mul.mp hd with l|r
      · exact sep hp l g
      · exact sep hp g r
    have t := h p hp (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left hd _)
    rw [mul_right_comm] at t
    exact ((hp.coprime_iff_not_dvd.mpr mid).pow_left 2).dvd_of_dvd_mul_right t
  · intro p hp hd
    have d := hp.dvd_of_dvd_pow hd
    have l := hp.coprime_iff_not_dvd.mpr (fun g => sep hp g d)
    have r := hp.coprime_iff_not_dvd.mpr (sep hp d)
    have t := h p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d n) (n+2))
    have u := (l.pow_left 2).dvd_of_dvd_mul_left ((r.pow_left 2).dvd_of_dvd_mul_right t)
    rw [pow_succ p 2, sq (n+1)]
    exact Nat.mul_dvd_mul u d

theorem length_three (no : ¬ ∃ x, Candidate x) {n : ℕ} (hn : 0 < n) :
    ¬ Full 2 (n*(n+1)*(n+2)) :=
  fun h => no ⟨_,to366 hn h⟩

theorem erdos364_of_366 (no : ¬ ∃ x, Candidate x) :
    ¬ ∃ n : ℕ, 0 < n ∧ Full 2 n ∧ Full 2 (n+1) ∧ Full 2 (n+2) := by
  rintro ⟨n,hn,a,b,c⟩
  apply length_three no hn
  intro p hp h
  rw [hp.dvd_mul,hp.dvd_mul] at h
  rcases h with (h|h)|h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (a p hp h) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (b p hp h) _) _
  · exact dvd_mul_of_dvd_right (c p hp h) _

theorem conditional_triples {F : System} (s : SpectralInput F) (m : MapInput F)
    (j : FiniteExclusion) :
    (¬ ∃ n : ℕ, 0 < n ∧ Full 2 n ∧ Full 2 (n+1) ∧ Full 2 (n+2)) ∧
    (∀ n : ℕ, 0 < n → ¬ Full 2 (n*(n+1)*(n+2))) :=
  ⟨erdos364_of_366 (erdos_366 s m j),fun _ => length_three (erdos_366 s m j)⟩

#print axioms to366
#print axioms conditional_triples
end Erdos366
