import Blocks17.Cutoff
import Blocks17.Starts

namespace Erdos366.Blocks17

/-- A table row uses the first index i of a progression, step d,
and centre index i+d. The ordinary case is coded by q = 1. -/
structure RowOK (r k i d q : ℕ) : Prop where
  step : 1 ≤ d ∧ d ≤ 3
  fits : i+d+d < k
  divides : d ∣ r+i
  primeChoice : q = 1 ∨ q = 5 ∨ q = 7
  parity : q = 1 ∨ ¬ 2 ∣ r+(i+d)
  left : Clear r k i q
  centre : Clear r k (i+d) 1
  right : Clear r k (i+d+d) q

/-- Each exceptional row carries its own bounded exclusion. Here x is
the original centre before scaling, so the bound includes d. -/
def Checked (r k i d q : ℕ) : Prop :=
  q = 1 ∨ ∀ n : ℕ, 0 < n → n%30030 = r → n+(i+d) ≤ d*2^limit q →
    S 1 (n+(i+d)) → ¬ Full 2 (product n k)

structure Searches : Prop where
  centres : ∀ m : ℕ, m ≤ 2^55 → Triple 1 m → m = 2 ∨ m = 3 ∨ m = 49
  rows : ∀ r k : ℕ, r < 30030 → 3 ≤ k → k ≤ 17 →
    ∃ i d q : ℕ, RowOK r k i d q ∧ Checked r k i d q

theorem extract {n k i d q : ℕ} (hn : 0 < n) (hk : k ≤ 17)
    (row : RowOK (n%30030) k i d q) (h : Full 2 (product n k)) :
    ∃ m : ℕ, Triple q m ∧ n+(i+d) = d*m ∧ S 1 (n+(i+d)) := by
  obtain ⟨dp,ds⟩ := row.step
  have fit := row.fits
  have dsM : d ∣ 30030 := by interval_cases d <;> decide
  have hd := (((Nat.mod_modEq n 30030).add_right i).dvd_iff dsM).mp row.divides
  obtain ⟨a,ha⟩ := hd
  have ap : 0 < a := by
    by_contra! he
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  have mid : n+(i+d) = d*(a+1) := by rw [← add_assoc,ha,mul_add,mul_one]
  have last : n+(i+d+d) = d*(a+1+1) := by rw [← add_assoc,mid,mul_add d (a+1),mul_one]
  have l := factor hk (by omega : i < k) row.left h
  have m := factor hk (by omega : i+d < k) row.centre h
  have u := factor hk fit row.right h
  refine ⟨a+1, ?_, mid, m⟩
  rw [ha] at l
  rw [mid] at m
  rw [last] at u
  refine ⟨by omega, divide dp ds m, ?_, divide dp ds u, ?_⟩
  · simpa using divide dp ds l
  · rcases row.parity with ord|odd
    · exact Or.inl ord
    right
    intro even
    apply odd
    apply (((Nat.mod_modEq n 30030).add_right (i+d)).dvd_iff (by decide : 2 ∣ 30030)).mpr
    rw [mid]
    exact dvd_mul_of_dvd_right even d

private theorem reduction (tests : Searches) {n k : ℕ} (hn : 0 < n)
    (lo : 3 ≤ k) (hi : k ≤ 17)
    (bound : ∀ q m : ℕ, (q = 1 ∨ q = 5 ∨ q = 7) → Triple q m →
      m ≤ n+k-2 → m ≤ 2^limit q) : ¬ Full 2 (product n k) := by
  intro h
  obtain ⟨i,d,q,row,cert⟩ := tests.rows (n%30030) k (Nat.mod_lt _ (by decide)) lo hi
  obtain ⟨m,tr,eq,centre⟩ := extract hn hi row h
  obtain ⟨dp,ds⟩ := row.step
  have fit := row.fits
  have mle : m ≤ d*m := by simpa using Nat.mul_le_mul_right m dp
  have smallM := bound q m row.primeChoice tr (by omega)
  rcases cert with rfl|ex
  · have list := tests.centres m (by simpa [limit] using smallM) tr
    have dm := Nat.mul_le_mul_right m ds
    have dm1 := Nat.mul_le_mul_right (m-1) ds
    rw [Nat.mul_sub, Nat.mul_one] at dm1
    have mp := tr.1
    exact small_starts n k hn (by omega) lo hi h
  · exact ex n hn rfl (eq.le.trans (Nat.mul_le_mul_left d smallM)) centre h

/-- This version uses only the external finite calculations. -/
theorem finite_range (tests : Searches) {n k : ℕ} (hn : 0 < n)
    (lo : 3 ≤ k) (hi : k ≤ 17) (range : n+k-2 ≤ 2^55) :
    ¬ Full 2 (product n k) := by
  apply reduction tests hn lo hi
  intro q m _ _ le
  exact (le.trans range).trans (Nat.pow_le_pow_right (by decide) (by
    unfold limit; split_ifs <;> decide))

theorem short_blocks (analytic : Comparison) (tests : Searches) {n k : ℕ}
    (hn : 0 < n) (lo : 3 ≤ k) (hi : k ≤ 17) :
    ¬ Full 2 (∏ i ∈ Finset.range k, (n+i)) :=
  reduction tests hn lo hi (fun _ _ hq tr _ => (small analytic hq tr).le)

#print axioms small
#print axioms small_starts
#print axioms finite_range
#print axioms short_blocks
end Erdos366.Blocks17
