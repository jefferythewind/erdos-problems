import Erdos366
namespace Erdos366.Progressions

/-- Start and positive step. No requirement that the terms be neighbours. -/
def AP (x d : ℕ) : Prop :=
  0 < x ∧ 0 < d ∧ Full 2 x ∧ Full 2 (x+d) ∧ Full 2 (x+2*d)

def Consecutive (x d : ℕ) : Prop :=
  AP x d ∧ ∀ t, x < t → t < x+2*d → Full 2 t → t = x+d

theorem joinFull {x y : ℕ} (a : Full 2 x) (b : Full 2 y) : Full 2 (x*y) := by
  intro p hp h
  rcases hp.dvd_mul.mp h with l|r
  · exact dvd_mul_of_dvd_left (a p hp l) _
  · exact dvd_mul_of_dvd_right (b p hp r) _

theorem power (x n : ℕ) (hn : 2 ≤ n) : Full 2 (x^n) := by
  intro p hp h
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow x hn)

/-- All exponents at least two occur, without primitivity. -/
theorem seven (n : ℕ) (hn : 2 ≤ n) : AP (7^(n+1)) (7^n) := by
  refine ⟨by positivity, by positivity, power 7 _ (by omega), ?_, ?_⟩
  · rw [show 7^(n+1)+7^n = 7^n * 2^3 by ring]
    exact joinFull (power _ _ hn) (power _ _ (by decide))
  · rw [show 7^(n+1)+2*7^n = 7^n * 3^2 by ring]
    exact joinFull (power _ _ hn) (power _ _ (by decide))

set_option maxRecDepth 4000 in
theorem primitive_prime : AP 125 1031 ∧ Nat.Prime 1031 ∧ Nat.Coprime 125 1031 := by
  refine ⟨⟨by decide, by decide, ?_, ?_, ?_⟩, by decide +kernel, by decide⟩
  · exact power 5 3 (by decide)
  · exact power 34 2 (by decide)
  · exact power 3 7 (by decide)

/-- The midpoint of a powerful progression of odd step is divisible by four. -/
theorem middle {x d : ℕ} (h : AP x d) (odd : d % 2 = 1) : 4 ∣ x+d := by
  obtain ⟨_,_,a,b,c⟩ := h
  have l := a 2 Nat.prime_two
  have m := b 2 Nat.prime_two
  have r := c 2 Nat.prime_two
  norm_num at l m r
  omega

theorem seven_example_skips : ¬ Consecutive 343 49 := by
  intro h
  have h1 : Full 2 361 := power 19 2 (by decide)
  have := h.2 361 (by decide) (by decide) h1
  omega

/-- The last square strictly below the centre cannot lie in the first gap. -/
theorem square_barrier {x d : ℕ} (h : Consecutive x d) : d^2 < 4*(x+d) := by
  have hx := h.1.1
  have hd := h.1.2.1
  let r := Nat.sqrt (x+d-1)
  have low : r*r ≤ x+d-1 := Nat.sqrt_le _
  have high : x+d-1 < (r+1)*(r+1) := Nat.lt_succ_sqrt _
  have left : r*r ≤ x := by
    by_contra! hi
    have hit := h.2 (r*r) hi (by omega) (by simpa [pow_two] using power r 2 (by decide))
    omega
  have a : d ≤ 2*r+1 := by nlinarith [show x+d ≤ (r+1)*(r+1) by omega]
  have b : (d-1)^2 ≤ (2*r)^2 := Nat.pow_le_pow_left (by omega) _
  nlinarith [show d-1+1=d by omega, congrArg (fun t : ℕ => t^2) (show d-1+1=d by omega)]

/-- Any fixed progression gives only finitely many consecutive dilates. -/
theorem scale_barrier {x d g : ℕ} (h : Consecutive (g*x) (g*d)) :
    g*d^2 < 4*(x+d) := by
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  have t := square_barrier h
  convert t using 1 <;> ring

#print axioms seven
#print axioms primitive_prime
#print axioms middle
#print axioms scale_barrier
end Erdos366.Progressions
