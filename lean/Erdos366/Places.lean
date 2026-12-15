import Erdos366.Fibres
import Erdos366.Weights

namespace Erdos366
noncomputable section

/-- The [H, §9.4] scaling estimate on one simple point. -/
def simple (c g content : ℝ) := c*g - lam * max 0 (1-c/3) + content

/-- Per-place descriptions, indexed by arithmetic conditions, before
the choice of an exceptional loss. G is gain including row content. -/
structure TwoData (n : ℕ) (G : ℝ) : Prop where
  odd : 2 ≤ n.factorization 2 → ∃ u, Group 24 (Mark2 (3/2) (-1)) u ∧ -u ≤ G
  small : ∀ m : ℕ, (n+1).factorization 2 = m → 3 ≤ m → m ≤ 6 →
    let t := (6+(m:ℝ))/4
    ∃ u, Group 24 (Mark2 t (min 0 (2*t-5))) u ∧ -u ≤ G
  large : ∀ m : ℕ, (n+1).factorization 2 = m → 7 ≤ m →
    let c := (m:ℝ)-4
    ∃ u, Group 18 (Mark2 3 0) u ∧
      3*(simple c shortGain 0 + simple c longGain 0)-u ≤ G

structure ThreeData (n : ℕ) (G : ℝ) : Prop where
  one : 2 ≤ n.factorization 3 → ∃ u, Group 24 (Mark3 (-(3/2))) u ∧ -u ≤ G
  minus : (n+1)%3 = 2 → ∃ u v, Group 6 (Mark3 (-1)) u ∧
    Group 18 (Mark3 (-(5/3))) v ∧ -u-v ≤ G
  large : ∀ m : ℕ, (n+1).factorization 3 = m → 3 ≤ m →
    ∃ u, Group 18 (Mark3 (-(5/3))) u ∧
      3*(simple (m-3/2) shortGain (1/2) + simple (m-1/2) longGain 0)-u ≤ G

theorem at_two {n : ℕ} {G : ℝ} (h : Candidate n) (H : TwoData n G)
    (unitGain : s ≤ 3*(shortGain+longGain)) :
    AtTwo (s*((n+1).factorization 2 : ℝ)-G) := by
  by_cases hd : 2 ∣ n+1
  · have hm := full_order (Nat.succ_pos n) h.2.2 Nat.prime_two hd
    let m := (n+1).factorization 2
    change 3 ≤ m at hm
    change AtTwo (s*(m:ℝ)-G)
    by_cases hi : m ≤ 6
    · obtain ⟨u,hu,hg⟩ := H.small m rfl hm hi
      have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
      by_cases he : m = 3
      · rw [he] at hu ⊢
        have hb := group2 (c := 1) (D := 1/2) hu (by decide) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        exact AtTwo.three (by norm_num at hb; exact hb) (by norm_num; linarith)
      · have h4 : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
        have hb := group2 (c := 1) (D := 0) hu (by decide) (by norm_num)
          (by norm_num) (by linarith) (le_min (by norm_num) (by linarith))
        norm_num at hb
        exact AtTwo.middle (m := (m:ℝ)) hb (by exact_mod_cast hi) (by linarith)
    · have h7 : 7 ≤ m := by omega
      have h7' : (7:ℝ) ≤ m := by exact_mod_cast h7
      obtain ⟨u,hu,hg⟩ := H.large m rfl h7
      have hb := group2 (c := 1) (D := 0) hu (by decide) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num at hb
      apply AtTwo.high hb
      unfold simple at hg
      rw [max_eq_left (by linarith : 1-((m:ℝ)-4)/3 ≤ 0)] at hg
      linarith [mul_le_mul_of_nonneg_left unitGain (by linarith : 0 ≤ (m:ℝ)-4)]
  · have hn := full_order h.1 h.2.1 Nat.prime_two (by omega)
    obtain ⟨u,hu,hg⟩ := H.odd hn
    have hb := group2 (c := 3/4) (D := 1) hu (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hb
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact AtTwo.odd hb (by norm_num; linarith)

theorem at_three {n : ℕ} {G : ℝ} (h : Candidate n) (H : ThreeData n G)
    (unitGain : s ≤ 3*(shortGain+longGain)) :
    AtThree (s*((n+1).factorization 3 : ℝ)-G) := by
  by_cases hd : 3 ∣ n+1
  · have hm := full_order (Nat.succ_pos n) h.2.2 Nat.prime_three hd
    obtain ⟨u,hu,hg⟩ := H.large _ rfl hm
    have hb := group3 (D := 7/6) hu (by decide) (by norm_num) (by norm_num [min_def])
    norm_num at hb
    apply AtThree.high (m := ((n+1).factorization 3 : ℝ)) hb short_upper long_upper
      (by exact_mod_cast hm) unitGain
    unfold simple at hg
    linarith
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    by_cases dn : 3 ∣ n
    · obtain ⟨u,hu,hg⟩ := H.one (full_order h.1 h.2.1 Nat.prime_three dn)
      have hb := group3 (D := 1) hu (by decide) (by norm_num) (by norm_num [min_def])
      norm_num at hb
      exact AtThree.one hb (by norm_num; linarith)
    · obtain ⟨u,v,hu,hv,hg⟩ := H.minus (by omega)
      have hb := group3 (D := 1/2) hu (by decide) (by norm_num) (by norm_num [min_def])
      have hb' := group3 (D := 7/6) hv (by decide) (by norm_num) (by norm_num [min_def])
      norm_num at hb hb'
      exact AtThree.minusOne hb hb' (by norm_num; linarith)
end
end Erdos366
