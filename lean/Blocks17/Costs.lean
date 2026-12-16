import Erdos366
/-! New interval parameters. The joint trace inequalities are those of
Erdos366.Pairs. No precomputed numerical joint gains are inputs. -/
namespace Erdos366.Blocks17
noncomputable section
def a : ℝ := 150/100
def b : ℝ := 390/100
def L : ℝ := 452/100
def R : ℝ := 1-1/L+1/a-1/b
def lam : ℝ := (1/a-1/b)/R
def s : ℝ := 1248/1000

/-- Integral of du/(p u² R) between successive cuts. -/
def mass (p lo hi : ℝ) : ℝ := (1/lo-1/hi)/(p*R)

/-- Integrated unrefined costs minus the three actual pair contributions.
The unpaired part keeps its isolated estimate. -/
def Block2 (N c D loss : ℝ) : Prop :=
  ∃ x y z : ℝ, Observed 2 c D .ot x ∧ Observed 2 c D .tt y ∧
    Observed 2 c D .twoOne z ∧
    loss ≤ N * (D*lam - (mass 2 1 a*x + mass 2 a (b/2)*y + mass 2 (b/2) 2*z))

def Block3 (N c D loss : ℝ) : Prop :=
  ∃ x y z : ℝ, Observed 3 c D .ot x ∧ Observed 3 c D .oo y ∧
    Observed 3 c D .twoOne z ∧
    loss ≤ N * (D*lam - (mass 3 1 (b/3)*x + mass 3 (b/3) a*y + mass 3 a (L/3)*z))

set_option maxHeartbeats 1000000
theorem block2_bound {N c D u : ℝ} (h : Block2 N c D u)
    (hn : 0 ≤ N) (hc : 0 ≤ c) (hd : D ≤ 1) :
    u ≤ N * (D*lam - (mass 2 1 a*min 1 (c+D) +
      mass 2 a (b/2)*(min 1 (c+2*D)+D) + mass 2 (b/2) 2*min 1 (c+2*D))) := by
  obtain ⟨x,y,z,hx,hy,hz,hu⟩ := h
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ hn
  apply sub_le_sub_left
  have h1 := observed_bound hx (pair12 (by norm_num) hc)
  have h2 := observed_bound hy (pair22 hc hd)
  have h3 := observed_bound hz (pair21 (by norm_num) hc)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num [mass, R, a, b, L]))
    (mul_le_mul_of_nonneg_left h2 (by norm_num [mass, R, a, b, L])))
    (mul_le_mul_of_nonneg_left h3 (by norm_num [mass, R, a, b, L]))

theorem block3_bound {N c D u : ℝ} (h : Block3 N c D u)
    (hn : 0 ≤ N) (hc : 0 ≤ c) :
    u ≤ N * (D*lam - (mass 3 1 (b/3)*min 1 (c+D) +
      mass 3 (b/3) a*min 1 c + mass 3 a (L/3)*min 1 (c+3*D))) := by
  obtain ⟨x,y,z,hx,hy,hz,hu⟩ := h
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ hn
  apply sub_le_sub_left
  have h1 := observed_bound hx (pair12 (by norm_num) hc)
  have h2 := observed_bound hy (pair11 (by norm_num) hc)
  have h3 := observed_bound hz (pair21 (by norm_num) hc)
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1 (by norm_num [mass, R, a, b, L]))
    (mul_le_mul_of_nonneg_left h2 (by norm_num [mass, R, a, b, L])))
    (mul_le_mul_of_nonneg_left h3 (by norm_num [mass, R, a, b, L]))

/-- The odd case must be available when an endpoint exception is used. -/
inductive Two (q : ℕ) : ℝ → Prop where
  | odd {u e} : Block2 24 (3/4) 1 u → e ≤ u → Two q e
  | low {u e} : q = 1 → Block2 24 1 1 u → e ≤ 2*s+u → Two q e
  | mid {u e} : q = 1 → Block2 24 1 0 u → e ≤ 6*s+u → Two q e
  | high {u e} : q = 1 → Block2 18 1 0 u → e ≤ 4*s+u → Two q e

inductive Three : ℝ → Prop where
  | ordinary {u e} : Block3 24 (1/2) 1 u → e ≤ u → Three e
  | single {u v e} : Block3 6 (1/2) (4/3) u → Block3 18 (1/2) (14/9) v →
      e ≤ u+v → Three e
  | low {u e} : Block3 18 (1/2) (3/2) u → e ≤ 2*s+3*lam+u → Three e
  | high {u e g h m} : Block3 18 (1/2) (7/6) u →
      g ≤ 292/1000 → h ≤ 125/1000 → 4 ≤ m → s ≤ 3*(g+h) →
      e ≤ u + m*s - 3*((m-3/2)*g + (m-1/2)*h) +
        3*lam*(max 0 (1-(m-3/2)/4) + max 0 (1-(m-1/2)/4)) - 3/2 →
      Three e

theorem two_bound {q e} (data : Two q e) :
    e ≤ if q = 1 then (418:ℝ)/100 else 1683/1000 := by
  cases data with
  | odd h he =>
    have t := block2_bound h (by norm_num) (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    split <;> linarith
  | low hq h he | mid hq h he | high hq h he =>
    have t := block2_bound h (by norm_num) (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    simp only [hq, ↓reduceIte]
    unfold s at he
    linarith

theorem three_bound {e} (data : Three e) : e ≤ 1141/100 := by
  cases data with
  | ordinary h he =>
    have t := block3_bound h (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    linarith
  | single h k he =>
    have t := block3_bound h (by norm_num) (by norm_num)
    have r := block3_bound k (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t r
    linarith
  | low h he =>
    have t := block3_bound h (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    norm_num [s, lam, R, a, b, L] at he
    linarith
  | @high u e g h m k hg hh hm hs he =>
    have t := block3_bound k (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    have t0 : max 0 (1-(m-3/2)/4) ≤ 3/8 := max_le (by norm_num) (by linarith)
    have t1 : max 0 (1-(m-1/2)/4) ≤ 1/8 := max_le (by norm_num) (by linarith)
    have prod := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ m)
    norm_num [lam, R, a, b, L] at he
    linarith
end
end Erdos366.Blocks17
