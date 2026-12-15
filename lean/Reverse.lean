import Erdos366

/-! Reverse orientation of the conditional argument for Erdős 366.
Based on jefferythewind/erdos-366 at f2fdcc52523584d1de57c11c62ab1dcbd22a973b.
Here n is cube-full and n+1 powerful. Map P uses y = -n. All source
interfaces still require a common concrete interpretation. -/
namespace Erdos366.Reverse
noncomputable section
open Real
def Candidate (n : ℕ) : Prop := 0 < n ∧ Full 2 (n+1) ∧ Full 3 n

theorem circle_bound {X : ℝ} (hx : 0 < X) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖poly (-X) u‖ ≤ 64*X + 2000 := by
  unfold poly
  apply (norm_add_le _ _).trans
  have a : ‖u^6-1‖ ≤ 2 := by
    have k := norm_sub_le (u^6) (1:ℂ)
    rw [norm_pow,hu,norm_one] at k
    norm_num at k
    exact k
  have b : ‖u^6-9‖ ≤ 10 := by
    have k := norm_sub_le (u^6) (9:ℂ)
    rw [norm_pow,hu] at k
    norm_num at k
    exact k
  rw [norm_mul,norm_pow,norm_mul,norm_mul,norm_pow,norm_pow,hu,
      Complex.norm_real, Real.norm_eq_abs,abs_neg, abs_of_pos hx]
  have t := mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) b 3)
    (pow_nonneg (norm_nonneg _) _) (by norm_num)
  norm_num at t ⊢
  linarith


theorem root_size {X : ℝ} {z : ℂ} (hx : 0 < X) (h : Root (-X) z) :
    64*X*‖z‖^3 ≤ (‖z‖+1)*(‖z‖+9)^3 := by
  have e := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hx] at e
  have h64 : ‖(64:ℂ)‖ = 64 := by norm_num
  rw [h64] at e
  rw [e]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simpa using norm_sub_le z 1
  · exact pow_le_pow_left₀ (by positivity) (by simpa using norm_sub_le z 9) 3

theorem root_small {X : ℝ} {z : ℂ} (hx : 0 < X) (h : Root (-X) z) :
    (min ‖z‖ ‖z‖⁻¹)^3 ≤ 2000/(64*X) := by
  have e := root_size hx h
  rw [le_div_iff₀ (by positivity : 0 < 64*X)]
  rcases le_total ‖z‖ 1 with hs | hs
  · have a : (‖z‖+1)*(‖z‖+9)^3 ≤ 2*10^3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        (by positivity) (by norm_num)
    have b := pow_le_pow_left₀ (le_min (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg z)))
      (min_le_left ‖z‖ ‖z‖⁻¹) 3
    linarith [mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 64*X)]
  · have pos : 0 < ‖z‖ := by linarith
    have a : (‖z‖+1)*(‖z‖+9)^3 ≤ (2*‖z‖)*(10*‖z‖)^3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        (by positivity) (by positivity)
    have b : 64*X ≤ 2000*‖z‖ := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ‖z‖^3)
      linarith
    have c : 64*X ≤ 2000*‖z‖^3 :=
      b.trans (by gcongr; exact le_self_pow₀ hs (by decide))
    have d := pow_le_pow_left₀ (le_min (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg z)))
      (min_le_right ‖z‖ ‖z‖⁻¹) 3
    apply (mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 64*X)).trans
    rw [inv_pow, inv_mul_le_iff₀ (by positivity : 0 < ‖z‖^3), mul_comm]
    linarith

theorem root_not_unit {X : ℝ} {z : ℂ} (hx : 2^98 < X) (h : Root (-X) z) :
    ‖z‖ ≠ 1 := by
  intro hz
  have h1 := root_size (by linarith : 0 < X) h
  rw [hz] at h1
  linarith

theorem excess_bound {X : ℝ} {z : ℂ} (hx : 0 < X) (h : Root (-X) z) :
    excess z ^ 9 ≤ 2000/(64*X) := by
  have h3 : excess z ^ 3 = min ‖z‖ ‖z‖⁻¹ := by
    unfold excess
    simpa using Real.rpow_inv_natCast_pow (le_min (norm_nonneg z)
      (inv_nonneg.mpr (norm_nonneg z))) (by decide : (3:ℕ) ≠ 0)
  rw [show (9:ℕ) = 3*3 by decide, pow_mul, h3]
  exact root_small hx h

theorem arch_sum {X : ℝ} {z : Fin 24 → ℂ} (hx : 0 < X)
    (h : ∀ i, Root (-X) (z i)) :
    ∃ t : ℝ, t^9 ≤ 2000/(64*X) ∧
      log (64*X+2000) + (∑ i, log (1+excess (z i)))/2 ≤
        log X + log 64 + 2000/(64*X) + 12*t := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => excess (z j)) Finset.univ_nonempty
  refine ⟨_,excess_bound hx (h i),?_⟩
  have individual : ∀ j ∈ Finset.univ, log (1+excess (z j)) ≤ excess (z i) := by
    intro j hj
    have hn : 0 ≤ excess (z j) := Real.rpow_nonneg
      (le_min (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))) _
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+excess (z j))
    linarith [hi j hj]
  have total := Finset.univ.sum_le_card_nsmul _ _ individual
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at total
  have iden : 64*X+2000 = 64*X*(1+2000/(64*X)) := by field_simp
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+2000/(64*X))
  rw [iden, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hx.ne']
  linarith

open Ledger
theorem heights_of_identity {d : Ledger} {X : ℝ} (hx : 0 < X)
    (h : d.identityP (-X)) : d.heights X := by
  obtain ⟨M,majorant,he⟩ := h
  unfold heights
  rw [he]
  linarith [majorant (64*X+2000) (by positivity) (circle_bound hx)]

theorem assemble {d : Ledger} {X : ℝ} (hx : 2^98 < X)
    (root : ∀ i, Root (-X) (d.root i)) (cmp : d.comparison) (ht : d.heights X) :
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
/-- Per-place descriptions, indexed by arithmetic conditions, before
the choice of an exceptional loss. G is gain including row content. -/
structure TwoData (n : ℕ) (G : ℝ) : Prop where
  odd : 2 ≤ (n+1).factorization 2 → ∃ u, Group 24 (Mark2 (3/2) (-1)) u ∧ -u ≤ G
  small : ∀ m : ℕ, n.factorization 2 = m → 3 ≤ m → m ≤ 6 →
    let t := (6+(m:ℝ))/4
    ∃ u, Group 24 (Mark2 t (min 0 (2*t-5))) u ∧ -u ≤ G
  large : ∀ m : ℕ, n.factorization 2 = m → 7 ≤ m →
    let c := (m:ℝ)-4
    ∃ u, Group 18 (Mark2 3 0) u ∧
      3*(simple c shortGain 0 + simple c longGain 0)-u ≤ G

structure ThreeData (n : ℕ) (G : ℝ) : Prop where
  one : 2 ≤ (n+1).factorization 3 → ∃ u, Group 24 (Mark3 (-(3/2))) u ∧ -u ≤ G
  minus : n%3 = 1 → ∃ u v, Group 6 (Mark3 (-1)) u ∧
    Group 18 (Mark3 (-(5/3))) v ∧ -u-v ≤ G
  large : ∀ m : ℕ, n.factorization 3 = m → 3 ≤ m →
    ∃ u, Group 18 (Mark3 (-(5/3))) u ∧
      3*(simple (m-3/2) shortGain (1/2) + simple (m-1/2) longGain 0)-u ≤ G

theorem at_two {n : ℕ} {G : ℝ} (h : Candidate n) (H : TwoData n G)
    (unitGain : s ≤ 3*(shortGain+longGain)) :
    AtTwo (s*(n.factorization 2 : ℝ)-G) := by
  by_cases hd : 2 ∣ n
  · have hm := full_order h.1 h.2.2 Nat.prime_two hd
    let m := n.factorization 2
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
  · have hn := full_order (Nat.succ_pos n) h.2.1 Nat.prime_two (by omega)
    obtain ⟨u,hu,hg⟩ := H.odd hn
    have hb := group2 (c := 3/4) (D := 1) hu (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hb
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact AtTwo.odd hb (by norm_num; linarith)

theorem at_three {n : ℕ} {G : ℝ} (h : Candidate n) (H : ThreeData n G)
    (unitGain : s ≤ 3*(shortGain+longGain)) :
    AtThree (s*(n.factorization 3 : ℝ)-G) := by
  by_cases hd : 3 ∣ n
  · have hm := full_order h.1 h.2.2 Nat.prime_three hd
    obtain ⟨u,hu,hg⟩ := H.large _ rfl hm
    have hb := group3 (D := 7/6) hu (by decide) (by norm_num) (by norm_num [min_def])
    norm_num at hb
    apply AtThree.high (m := (n.factorization 3 : ℝ)) hb short_upper long_upper
      (by exact_mod_cast hm) unitGain
    unfold simple at hg
    linarith
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    by_cases dn : 3 ∣ n+1
    · obtain ⟨u,hu,hg⟩ := H.one (full_order (Nat.succ_pos n) h.2.1 Nat.prime_three dn)
      have hb := group3 (D := 1) hu (by decide) (by norm_num) (by norm_num [min_def])
      norm_num at hb
      exact AtThree.one hb (by norm_num; linarith)
    · obtain ⟨u,v,hu,hv,hg⟩ := H.minus (by omega)
      have hb := group3 (D := 1/2) hu (by decide) (by norm_num) (by norm_num [min_def])
      have hb' := group3 (D := 7/6) hv (by decide) (by norm_num) (by norm_num [min_def])
      norm_num at hb hb'
      exact AtThree.minusOne hb hb' (by norm_num; linarith)
structure Good (n p : ℕ) (G : ℝ) : Prop where
  aboveZero : p ∣ n → let m : ℝ := n.factorization p;
                          3*(simple m shortGain 0 + simple m longGain 0) -
                            6*lam*max 0 (3-m) ≤ G
  aboveOne : p ∣ n+1 → -(12*lam*max 0 (2-((n+1).factorization p : ℝ))) ≤ G
  ordinary : ¬p ∣ n → ¬p ∣ n+1 → 0 ≤ G

theorem good_place {n p : ℕ} {G} (h : Candidate n) (hp : Nat.Prime p)
    (d : Good n p G) (unitGain : s ≤ 3*(shortGain+longGain)) :
    s*(n.factorization p : ℝ) ≤ G := by
  by_cases hx : p ∣ n
  · have h3 : (3:ℝ) ≤ n.factorization p := by
      exact_mod_cast full_order h.1 h.2.2 hp hx
    have h0 := d.aboveZero hx
    dsimp only [simple] at h0
    rw [max_eq_left (by linarith : 1-(n.factorization p : ℝ)/3 ≤ 0),
      max_eq_left (by linarith : 3-(n.factorization p : ℝ) ≤ 0)] at h0
    linarith [mul_le_mul_of_nonneg_right unitGain (Nat.cast_nonneg (α := ℝ) (n.factorization p))]
  · rw [Nat.factorization_eq_zero_of_not_dvd hx, Nat.cast_zero, mul_zero]
    by_cases hn : p ∣ n+1
    · have h2 : (2:ℝ) ≤ (n+1).factorization p := by exact_mod_cast full_order (Nat.succ_pos n) h.2.1 hp hn
      have h1 := d.aboveOne hn
      rw [max_eq_left (by linarith : 2-((n+1).factorization p : ℝ) ≤ 0)] at h1
      linarith
    · exact d.ordinary hx hn

def Spectral (F : Family) : Prop :=
  ∀ n : ℕ, 2^98 < n → (F n).comparison

structure MapData (F : Family) : Prop where
  roots : ∀ n : ℕ, 2^98 < n → ∀ i, Root (-(n:ℝ)) ((F n).root i)
  height : ∀ n : ℕ, 2^98 < n → (F n).identityP (-(n:ℝ))
  phi : ∀ n : ℕ, 2^98 < n → (F n).arch + (F n).scalar ≤ -(3289/10000)
  cover : ∀ n : ℕ, 2^98 < n → n.primeFactors ⊆ (F n).primes

/-- Realization of the place data on the very same measured marks.
In particular the pivot witnesses are prior to any joint improvement.
This intermediate statement is derived by realize in Sources.lean. -/
structure Realization (F : Family) : Prop where
  two : ∀ n : ℕ, 2^98 < n → Average (TwoData n) ((F n).gain 2)
  three : ∀ n : ℕ, 2^98 < n → Average (ThreeData n) ((F n).gain 3)
  good : ∀ n : ℕ, 2^98 < n → ∀ p ∈ (F n).primes, 5 ≤ p →
    Average (Good n p) ((F n).gain p)

theorem sum_lower {n : ℕ} (d : Ledger) (h : Candidate n)
    (cover : n.primeFactors ⊆ d.primes)
    (unitGain : s ≤ 3*(shortGain+longGain))
    (good : ∀ p ∈ d.primes, 5 ≤ p → Average (Good n p) (d.gain p))
    {x y : ℝ} (hx : x ≤ d.gain 2) (hy : y ≤ d.gain 3) :
    s*log (n:ℝ) - (s*(n.factorization 2 : ℝ)-x)*log 2 -
      (s*(n.factorization 3 : ℝ)-y)*log 3 ≤
        ∑ p ∈ d.primes, d.gain p * log p := by
  let z := fun p : ℕ => s*(n.factorization p : ℝ)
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
  rw [← factor_log h.1 d cover]
  simpa only [mul_assoc] using total

/-- The former interface is now an intermediate conclusion. -/
def AnalyticInput : Prop :=
  ∀ n : ℕ, Candidate n → 2^98 < n →
    ∃ e₂ e₃ φ r t : ℝ, AtTwo e₂ ∧ AtThree e₃ ∧ φ ≤ -(3289/10000) ∧
      r = 2000 / (64 * (n:ℝ)) ∧ t^9 ≤ r ∧
      s * log (n:ℝ) - e₂ * log 2 - e₃ * log 3 ≤
        log (n:ℝ) + log 64 + r + 12*t + 6*log 3 + 24*φ

theorem reduce_input {F : Family} (sp : Spectral F) (mapData : MapData F)
    (localData : Realization F) : AnalyticInput := by
  intro n h hx
  have big : (2:ℝ)^98 < (n:ℝ) := by exact_mod_cast hx
  obtain ⟨t,ht,up⟩ := Reverse.assemble big (mapData.roots n hx) (sp n hx)
    (Reverse.heights_of_identity (by linarith) (mapData.height n hx))
  obtain ⟨x,hx2,le2⟩ := take_low (localData.two n hx)
  obtain ⟨y,hy3,le3⟩ := take_low (localData.three n hx)
  have lo := sum_lower (F n) h (mapData.cover n hx) unit_gain (localData.good n hx) le2 le3
  exact ⟨_,_,_,_,_,at_two h hx2 unit_gain, at_three h hy3 unit_gain,
    mapData.phi n hx,rfl,ht,lo.trans up⟩

/-- [H, §§9.4–9.5]. No pivot lower bounds at zero weight. -/
structure FibreTwo (n : ℕ) (r : Row 2) : Prop where
  odd : 2 ≤ (n+1).factorization 2 → ∀ i, Cell.rawAt (Site.local2 (3/2) (-1)) (r i)
  small : ∀ m : ℕ, n.factorization 2 = m → 3 ≤ m → m ≤ 6 →
    let t := (6+(m:ℝ))/4
    ∀ i, Cell.rawAt (Site.local2 t (min 0 (2*t-5))) (r i)
  large : ∀ m : ℕ, n.factorization 2 = m → 7 ≤ m →
    simpleSplit r (Site.local2 3 0) (m-4) (m-4) 0

/-- [H, §§9.4 and 9.6]. At parameter residue -1 (n ≡ 1) the last two blocks together
constitute the 18 nonunit points. -/
structure FibreThree (n : ℕ) (r : Row 3) : Prop where
  one : 2 ≤ (n+1).factorization 3 → ∀ i, Cell.rawAt (Site.local3 (-(3/2))) (r i)
  minus : n%3 = 1 → Split r 6 18 0 (Cell.rawAt (Site.local3 (-1)))
    (Cell.rawAt (Site.local3 (-(5/3)))) (fun _ => True)
  large : ∀ m : ℕ, n.factorization 3 = m → 3 ≤ m →
    simpleSplit r (Site.local3 (-(5/3))) (m-3/2) (m-1/2) (1/2)

theorem assembleTwo {n r} (h : FibreTwo n r) (k : tested r) : TwoData n (total r) := by
  constructor
  · intro hn
    exact ⟨_,⟨fun i => -(r i).value,fun i => bridge2 _ (k i) (h.odd hn i),rfl⟩,
      by simp [total]⟩
  · intro m he lo hi
    exact ⟨_,⟨fun i => -(r i).value,fun i => bridge2 _ (k i) (h.small m he lo hi i),rfl⟩,
      by simp [total]⟩
  · intro m he lo
    obtain ⟨i,j,q,split,hu,hv,hw⟩ := h.large m he lo
    refine ⟨_,⟨fun l => -(r (i l)).value, fun l => bridge2 _ (k _) (hu l),rfl⟩,?_⟩
    unfold total
    rw [split, Finset.sum_neg_distrib]
    linarith [weighted_three hv,weighted_three hw]

theorem assembleThree {n r} (h : FibreThree n r) (k : tested r) : ThreeData n (total r) := by
  constructor
  · intro hn
    exact ⟨_,⟨fun i => -(r i).value,fun i => bridge3 _ (k i) (h.one hn i),rfl⟩,
      by simp [total]⟩
  · intro hm
    obtain ⟨i,j,q,split,hu,hv,_⟩ := h.minus hm
    refine ⟨_,_,⟨fun l => -(r (i l)).value,fun l => bridge3 _ (k _) (hu l),rfl⟩,
      ⟨fun l => -(r (j l)).value,fun l => bridge3 _ (k _) (hv l),rfl⟩,?_⟩
    unfold total
    rw [split]
    simp [sub_eq_add_neg]
  · intro m he lo
    obtain ⟨i,j,q,split,hu,hv,hw⟩ := h.large m he lo
    refine ⟨_,⟨fun l => -(r (i l)).value, fun l => bridge3 _ (k _) (hu l),rfl⟩,?_⟩
    unfold total
    rw [split, Finset.sum_neg_distrib]
    linarith [weighted_three hv,weighted_three hw]
/-- [O], specialized to constant marks, P2 orders and the indicated
target charges. The scalar subtraction is retained on the left.
The second field supplies pivot attainment in every allowed chart. -/
structure SpectralInput (F : System) : Prop where
  comparison : Spectral (records F)
  evaluation : ∀ n : ℕ, 2^98 < n → ∀ p ∈ (F n).support, ((F n).points p).all tested

/-- [H], map P with gap one. The good-prime and simple-point data are
isolated estimates. The zero-weight points carry only raw local data.
The hypothesis includes the correspondence of P2 constants and rows to
the shared spectral system. See README for the exact scope. -/
structure MapInput (F : System) : Prop where
  analytic : MapData (records F)
  two : ∀ n : ℕ, 2^98 < n → ((F n).points 2).all (FibreTwo n)
  three : ∀ n : ℕ, 2^98 < n → ((F n).points 3).all (FibreThree n)
  good : ∀ n : ℕ, 2^98 < n → ∀ p ∈ (F n).support, 5 ≤ p →
    ((F n).points p).all (fun r => Good n p (total r))

theorem realize {F : System} (sp : SpectralInput F) (mp : MapInput F) :
    Realization (records F) := by
  constructor
  · intro n hn
    rw [records, measured_gain]
    exact Places.average_of_all (mp.two n hn) (sp.evaluation n hn 2 (F n).two)
      (fun _ h k => assembleTwo h k)
  · intro n hn
    rw [records, measured_gain]
    exact Places.average_of_all (mp.three n hn) (sp.evaluation n hn 3 (F n).three)
      (fun _ h k => assembleThree h k)
  · intro n hn p hp h5
    rw [records, measured_gain]
    exact Places.average_of_all (mp.good n hn p hp h5) (sp.evaluation n hn p hp)
      (fun _ h _ => h)

theorem analytic_of_sources {F : System} (sp : SpectralInput F) (mp : MapInput F) :
    AnalyticInput := reduce_input sp.comparison mp.analytic (realize sp mp)

/-- Logarithmic form of X < 2^98.65. -/
theorem cutoff {F : System} (spectral : SpectralInput F) (mapData : MapInput F)
    {n : ℕ} (h : Candidate n) :
    log (n:ℝ) < 9865/100 * log 2 := by
  have pos := h.1
  have l2 := Real.log_two_gt_d9
  by_cases hx : 2^98 < n
  · obtain ⟨x,y,φ,r,t,hx2,hy3,hφ,rfl,ht,global⟩ :=
      analytic_of_sources spectral mapData n h hx
    have big : (2:ℝ)^98 < (n:ℝ) := by exact_mod_cast hx
    have err := arch_error big ht
    have b₂ := mul_le_mul_of_nonneg_right (two_bound hx2) (by linarith : 0 ≤ log 2)
    have b₃ := mul_le_mul_of_nonneg_right (three_bound hy3)
      (Real.log_pos (by norm_num : (1:ℝ) < 3)).le
    have h64 : log 64 = 6*log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
      norm_num
    unfold s at global
    linarith only [l2, Real.log_three_lt_d9, b₂, b₃, global, err, hφ, h64]
  · have small : (n:ℝ) ≤ (2:ℝ)^98 := by exact_mod_cast le_of_not_gt hx
    have hh := Real.log_le_log (by positivity) small
    rw [Real.log_pow] at hh
    norm_num at hh ⊢
    linarith

theorem below_search {F : System} (spectral : SpectralInput F) (mapData : MapInput F)
    {n : ℕ} (h : Candidate n) :
    n ≤ 10^31 := by
  have pos := h.1
  have hh := cutoff spectral mapData h
  have step : log (n:ℝ) < log ((2:ℝ)^99) := by
    rw [Real.log_pow]
    norm_num at hh ⊢
    linarith [Real.log_two_gt_d9]
  have hn : (n:ℝ) < (2:ℝ)^99 :=
    (Real.log_lt_log_iff (by positivity) (by positivity)).mp step
  have lt : n < 2^99 := by exact_mod_cast hn
  exact lt.le.trans (by norm_num)


/-- External reverse-direction finite search. -/
def FiniteList : Prop :=
  ∀ n : ℕ, n ≤ 10^31 → Candidate n → n = 8 ∨ n = 12167

theorem only_two {F : System} (sp : SpectralInput F) (mp : MapInput F)
    (fin : FiniteList) {n} (h : Candidate n) : n = 8 ∨ n = 12167 :=
  fin n (below_search sp mp h) h

#print axioms only_two
end
end Erdos366.Reverse
