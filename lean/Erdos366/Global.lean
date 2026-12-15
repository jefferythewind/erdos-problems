import Erdos366.Infinite

namespace Erdos366
noncomputable section
open Real

/-- Quantities in [O] after division by R. 'pivot' includes the target
charge, excludes row content and excludes the common scalar correction.
It is averaged over places above p. The latter correction 'scalar' is
already summed over p. Heights and scalar terms use natural logs. -/
structure Ledger where
  primes : Finset ℕ
  prime : ∀ p ∈ primes, Nat.Prime p
  two : 2 ∈ primes
  three : 3 ∈ primes
  root : Fin 24 → ℂ
  height : Fin 24 → ℝ
  pivot : Fin 24 → ℕ → ℝ
  content : Fin 24 → ℕ → ℝ
  scalar : ℝ
  arch : ℝ

namespace Ledger
def gain (d : Ledger) (p : ℕ) := ∑ i, (d.pivot i p + d.content i p)

def comparison (d : Ledger) : Prop :=
  ∀ i, ‖d.root i‖ ≠ 1 →
    (∑ p ∈ d.primes, d.pivot i p * log p) - d.scalar ≤ d.height i + d.arch

def heights (d : Ledger) (X : ℝ) : Prop :=
  (∑ i, d.height i) + (∑ p ∈ d.primes, (∑ i, d.content i p)*log p) ≤
    log (64*X+2000) + 6*log 3 + (∑ i, log (1+excess (d.root i)))/2

/-- [H, (8.2)] for a monic F, with the standard circle majorant
for its logarithmic Mahler measure. No particular numerical majorant
is an input. -/
def identityP (d : Ledger) (X : ℝ) : Prop :=
  ∃ M : ℝ, (∀ C : ℝ, 0 < C → (∀ u : ℂ, ‖u‖ = 1 → ‖poly X u‖ ≤ C) → M ≤ log C) ∧
    (∑ i, d.height i) + (∑ p ∈ d.primes, (∑ i, d.content i p)*log p) =
      M + 6*log 3 + (∑ i, log (1+excess (d.root i)))/2

theorem heights_of_identity {d : Ledger} {X : ℝ} (hx : 0 < X)
    (h : d.identityP X) : d.heights X := by
  obtain ⟨M,majorant,he⟩ := h
  unfold heights
  rw [he]
  linarith [majorant (64*X+2000) (by positivity) (circle_bound hx)]

theorem assemble {d : Ledger} {X : ℝ} (hx : 2^98 < X)
    (root : ∀ i, Root X (d.root i)) (cmp : d.comparison) (ht : d.heights X) :
    ∃ t : ℝ, t^9 ≤ 2000/(64*X) ∧
      (∑ p ∈ d.primes, d.gain p * log p) ≤
        log X + log 64 + 2000/(64*X) + 12*t + 6*log 3 + 24*(d.arch + d.scalar) := by
  obtain ⟨t,h9,ha⟩ := arch_sum (by linarith : 0 < X) root
  refine ⟨t,h9,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => cmp i (root_not_unit hx (root i)))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hh
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.sum_mul] at hh
  unfold heights at ht
  simp only [gain, Finset.sum_add_distrib, add_mul]
  linarith
end Ledger

/-- A finite convex average over the places over a prime. -/
inductive Average (P : ℝ → Prop) : ℝ → Prop where
  | point {x} : P x → Average P x
  | mix {x y w} : Average P x → Average P y → 0 ≤ w → w ≤ 1 →
      Average P (w*x + (1-w)*y)

theorem take_low {P : ℝ → Prop} {g} (h : Average P g) :
    ∃ x, P x ∧ x ≤ g := by
  induction h with
  | point h => exact ⟨_,h,le_rfl⟩
  | @mix x y w _ _ hw hw' a b =>
    obtain ⟨u,hu,ux⟩ := a
    obtain ⟨v,hv,vy⟩ := b
    rcases le_total x y with xy | yx
    · exact ⟨u,hu,ux.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr xy)])⟩
    · exact ⟨v,hv,vy.trans (by nlinarith)⟩

/-- [H, §8.2 and §9.3], keeping the unmeasured center shortfalls. -/
structure Good (n p : ℕ) (G : ℝ) : Prop where
  aboveZero : p ∣ n+1 → let m : ℝ := (n+1).factorization p;
                          3*(simple m shortGain 0 + simple m longGain 0) -
                            6*lam*max 0 (3-m) ≤ G
  aboveOne : p ∣ n → -(12*lam*max 0 (2-(n.factorization p : ℝ))) ≤ G
  ordinary : ¬p ∣ n+1 → ¬p ∣ n → 0 ≤ G

theorem good_place {n p : ℕ} {G} (h : Candidate n) (hp : Nat.Prime p)
    (d : Good n p G) (unitGain : s ≤ 3*(shortGain+longGain)) :
    s*((n+1).factorization p : ℝ) ≤ G := by
  by_cases hx : p ∣ n+1
  · have h3 : (3:ℝ) ≤ (n+1).factorization p := by
      exact_mod_cast full_order (Nat.succ_pos n) h.2.2 hp hx
    have h0 := d.aboveZero hx
    dsimp only [simple] at h0
    rw [max_eq_left (by linarith : 1-((n+1).factorization p : ℝ)/3 ≤ 0),
      max_eq_left (by linarith : 3-((n+1).factorization p : ℝ) ≤ 0)] at h0
    linarith [mul_le_mul_of_nonneg_right unitGain (Nat.cast_nonneg (α := ℝ) ((n+1).factorization p))]
  · rw [Nat.factorization_eq_zero_of_not_dvd hx, Nat.cast_zero, mul_zero]
    by_cases hn : p ∣ n
    · have h2 : (2:ℝ) ≤ n.factorization p := by exact_mod_cast full_order h.1 h.2.1 hp hn
      have h1 := d.aboveOne hn
      rw [max_eq_left (by linarith : 2-(n.factorization p : ℝ) ≤ 0)] at h1
      linarith
    · exact d.ordinary hx hn

theorem factor_log {X : ℕ} (hx : 0 < X) (d : Ledger)
    (cover : X.primeFactors ⊆ d.primes) :
    (∑ p ∈ d.primes, (X.factorization p : ℝ)*log p) = log X := by
  have h := Nat.prod_primeFactors_pow_factorization hx.ne'
  have hc : (X:ℝ) = ∏ p ∈ X.primeFactors, (p:ℝ)^X.factorization p := by exact_mod_cast h
  have hn : ∀ p ∈ X.primeFactors, (p:ℝ)^X.factorization p ≠ 0 := by
    intro p hp
    have pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  conv => rhs; rw [hc,Real.log_prod hn]
  simp only [Real.log_pow]
  symm
  apply Finset.sum_subset cover
  intro p hp hnot
  have hnd : ¬p ∣ X := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨d.prime _ hp,hd,hx.ne'⟩)
  simp [Nat.factorization_eq_zero_of_not_dvd hnd]

end
end Erdos366
