import Erdos366
namespace Erdos366.Blocks17

def product (n k : ℕ) := ∏ i ∈ Finset.range k, (n+i)

/-- q = 1 means no prime exception beyond 2 and 3. -/
def S (q x : ℕ) := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≠ q → p ∣ x → p^2 ∣ x

def Clear (r k i q : ℕ) := ∀ p : ℕ, p.Prime → 5 ≤ p → p < k → p ≠ q →
  p ∣ r+i → ∀ l : ℕ, l < k → l ≠ i → ¬ p ∣ r+l

theorem factor {n k i q : ℕ} (hk : k ≤ 17) (hi : i < k)
    (c : Clear (n%30030) k i q) (h : Full 2 (product n k)) : S q (n+i) := by
  intro p hp h5 hq hd
  have alone : ∀ l, l < k → l ≠ i → ¬ p ∣ n+l := by
    intro l hl hne hdiv
    have hpk : p < k := by
      rcases lt_or_gt_of_ne hne with a|a
      · have t := Nat.le_of_dvd (by omega : 0 < n+i-(n+l)) (Nat.dvd_sub hd hdiv)
        omega
      · have t := Nat.le_of_dvd (by omega : 0 < n+l-(n+i)) (Nat.dvd_sub hdiv hd)
        omega
    have pm : p ∣ 30030 := by
      have u : p ≤ 16 := by omega
      interval_cases p <;> first | decide | exact absurd hp (by decide)
    have eq (j : ℕ) := ((Nat.mod_modEq n 30030).add_right j).dvd_iff pm
    exact c p hp h5 hpk hq ((eq i).mpr hd) l hl hne ((eq l).mpr hdiv)
  let F := (Finset.range k).erase i
  have rest : ¬ p ∣ ∏ l ∈ F, (n+l) := by
    intro he
    obtain ⟨l,hl,dl⟩ := (hp.prime.dvd_finsetProd_iff (fun l => n+l)).mp he
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hl
    exact alone l (Finset.mem_range.mp mem) ne dl
  have eq := Finset.prod_erase_mul (Finset.range k) (fun l => n+l) (Finset.mem_range.mpr hi)
  unfold product at h
  rw [← eq] at h
  exact ((hp.coprime_iff_not_dvd.mpr rest).pow_left 2).dvd_of_dvd_mul_left
    (h p hp (dvd_mul_of_dvd_right hd _))

theorem divide {q d x : ℕ} (hd : 0 < d) (hs : d ≤ 3) (h : S q (d*x)) : S q x := by
  intro p hp h5 hq hx
  have no : ¬ p ∣ d := fun h => (show d < p by omega).not_ge (Nat.le_of_dvd hd h)
  exact ((hp.coprime_iff_not_dvd.mpr no).pow_left 2).dvd_of_dvd_mul_left
    (h p hp h5 hq (dvd_mul_of_dvd_right hx _))

def Triple (q m : ℕ) :=
  2 ≤ m ∧ S 1 m ∧ S q (m-1) ∧ S q (m+1) ∧ (q = 1 ∨ ¬ 2 ∣ m)

end Erdos366.Blocks17
