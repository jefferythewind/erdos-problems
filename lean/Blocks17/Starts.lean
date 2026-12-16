import Blocks17.Arithmetic

namespace Erdos366.Blocks17
private def witnesses : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,53,71,107]
private theorem primes : ∀ p ∈ witnesses, Nat.Prime p := by decide +kernel

private def chunk (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => chunk n k * (n+k)

private theorem chunk_eq (n k : ℕ) : chunk n k = product n k := by
  unfold product
  induction k with
  | zero => simp [chunk]
  | succ k ih => rw [chunk, ih, Finset.prod_range_succ]

private def test (v : ℕ) := witnesses.any fun p => v % p == 0 && v % (p*p) != 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
private theorem table : ((List.range 144).all fun i =>
    (List.range 15).all fun j => test (chunk (i+1) (j+3))) = true := by decide +kernel

theorem small_starts (n k : ℕ) (hn : 0 < n) (hu : n ≤ 144)
    (lo : 3 ≤ k) (hi : k ≤ 17) : ¬ Full 2 (product n k) := by
  have row := List.all_eq_true.mp table (n-1) (List.mem_range.mpr (by omega))
  have cell := List.all_eq_true.mp row (k-3) (List.mem_range.mpr (by omega))
  change test (chunk (n-1+1) (k-3+3)) = true at cell
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel lo, chunk_eq] at cell
  unfold test at cell
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp cell
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  intro full
  exact h.2 (Nat.mod_eq_zero_of_dvd (by
    rw [← pow_two]
    exact full p (primes p hp) (Nat.dvd_of_mod_eq_zero h.1)))
end Erdos366.Blocks17
