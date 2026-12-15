import Erdos366.Global

namespace Erdos366
noncomputable section
open Real

/-- Each input applies to the same family of P2 measurements. No
powerfulness or cube-fullness hypothesis occurs in these interfaces. -/
abbrev Family := ℕ → Ledger
def Spectral (F : Family) : Prop :=
  ∀ n : ℕ, 2^98 < n+1 → (F n).comparison

structure MapData (F : Family) : Prop where
  roots : ∀ n : ℕ, 2^98 < n+1 → ∀ i, Root ((n+1 : ℕ) : ℝ) ((F n).root i)
  height : ∀ n : ℕ, 2^98 < n+1 → (F n).identityP ((n+1 : ℕ) : ℝ)
  phi : ∀ n : ℕ, 2^98 < n+1 → (F n).arch + (F n).scalar ≤ -(3289/10000)
  cover : ∀ n : ℕ, 2^98 < n+1 → (n+1).primeFactors ⊆ (F n).primes

/-- Realization of the place data on the very same measured marks.
In particular the pivot witnesses are prior to any joint improvement.
This intermediate statement is derived by realize in Sources.lean. -/
structure Realization (F : Family) : Prop where
  two : ∀ n : ℕ, 2^98 < n+1 → Average (TwoData n) ((F n).gain 2)
  three : ∀ n : ℕ, 2^98 < n+1 → Average (ThreeData n) ((F n).gain 3)
  good : ∀ n : ℕ, 2^98 < n+1 → ∀ p ∈ (F n).primes, 5 ≤ p →
    Average (Good n p) ((F n).gain p)

theorem sum_lower {n : ℕ} (d : Ledger) (h : Candidate n)
    (cover : (n+1).primeFactors ⊆ d.primes)
    (unitGain : s ≤ 3*(shortGain+longGain))
    (good : ∀ p ∈ d.primes, 5 ≤ p → Average (Good n p) (d.gain p))
    {x y : ℝ} (hx : x ≤ d.gain 2) (hy : y ≤ d.gain 3) :
    s*log ((n+1 : ℕ) : ℝ) - (s*((n+1).factorization 2 : ℝ)-x)*log 2 -
      (s*((n+1).factorization 3 : ℝ)-y)*log 3 ≤
        ∑ p ∈ d.primes, d.gain p * log p := by
  let z := fun p : ℕ => s*((n+1).factorization p : ℝ)
  have step : ∀ p ∈ d.primes, z p * log p -
      (if p = 2 then (z 2-x)*log 2 else 0) -
      (if p = 3 then (z 3-y)*log 3 else 0) ≤ d.gain p * log p := by
    intro p hp
    have hn := Real.log_natCast_nonneg p
    by_cases h2 : p = 2
    · subst p
      have hh := mul_le_mul_of_nonneg_right hx hn
      norm_num at hh ⊢
      linarith
    by_cases h3 : p = 3
    · subst p
      have hh := mul_le_mul_of_nonneg_right hy hn
      norm_num at hh ⊢
      linarith
    have prime := d.prime _ hp
    have h5 : 5 ≤ p := by
      have n4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ prime)
      have := prime.two_le
      omega
    obtain ⟨v,hv,hg⟩ := take_low (good p hp h5)
    simp only [ite_eq_right h2, ite_eq_right h3, sub_zero]
    exact mul_le_mul_of_nonneg_right ((good_place h prime hv unitGain).trans hg) hn
  have total := Finset.sum_le_sum step
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', ite_eq_left d.two, ite_eq_left d.three] at total
  simp only [z, mul_assoc, ← Finset.mul_sum] at total
  rw [← factor_log (Nat.succ_pos n) d cover]
  simpa only [mul_assoc] using total

/-- The former interface is now an intermediate conclusion. -/
def AnalyticInput : Prop :=
  ∀ n : ℕ, Candidate n → 2^98 < n+1 →
    ∃ e₂ e₃ φ r t : ℝ, AtTwo e₂ ∧ AtThree e₃ ∧ φ ≤ -(3289/10000) ∧
      r = 2000 / (64 * ((n+1 : ℕ) : ℝ)) ∧ t^9 ≤ r ∧
      s * log ((n+1 : ℕ) : ℝ) - e₂ * log 2 - e₃ * log 3 ≤
        log ((n+1 : ℕ) : ℝ) + log 64 + r + 12*t + 6*log 3 + 24*φ

theorem reduce_input {F : Family} (sp : Spectral F) (mapData : MapData F)
    (localData : Realization F) : AnalyticInput := by
  intro n h hx
  have big : (2:ℝ)^98 < ((n+1 : ℕ) : ℝ) := by exact_mod_cast hx
  obtain ⟨t,ht,up⟩ := Ledger.assemble big (mapData.roots n hx) (sp n hx)
    (Ledger.heights_of_identity (by linarith) (mapData.height n hx))
  obtain ⟨x,hx2,le2⟩ := take_low (localData.two n hx)
  obtain ⟨y,hy3,le3⟩ := take_low (localData.three n hx)
  have lo := sum_lower (F n) h (mapData.cover n hx) unit_gain (localData.good n hx) le2 le3
  exact ⟨_,_,_,_,_,at_two h hx2 unit_gain, at_three h hy3 unit_gain,
    mapData.phi n hx,rfl,ht,lo.trans up⟩

end
end Erdos366
