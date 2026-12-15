import Erdos366.Pairs

/-! The inputs to the local calculation are unrefined P2 data.
A block uses three actual averages of admissible traces.
No numerical pair gain is assumed. -/
namespace Erdos366
noncomputable section

def a : ℝ := 138/100
def b : ℝ := 335/100
def L : ℝ := 464/100
def R : ℝ := 1-1/L+1/a-1/b
def lam : ℝ := (1/a-1/b)/R
def s : ℝ := 117183/100000

/-- Integral of du/(p u² R) between successive cuts. -/
def mass (p lo hi : ℝ) : ℝ := (1/lo-1/hi)/(p*R)

/-- Closed under finite weighted averages, to allow different local
marks and places. Each leaf is an actual pivot trace in a chart. -/
inductive Observed (p c D : ℝ) (o : Orders) : ℝ → Prop where
  | sample {K Y : Type} [Field K] (M : Chart K Y p c D) {x} :
      M.Trace o x → Observed p c D o x
  | blend {x y w} : Observed p c D o x → Observed p c D o y →
      0 ≤ w → w ≤ 1 → Observed p c D o (w*x + (1-w)*y)

theorem observed_bound {p c D x q : ℝ} {o : Orders}
    (h : Observed p c D o x) (v : Valid p c D o q) : q ≤ x := by
  induction h with
  | sample M tr => exact v M tr
  | @blend x y w _ _ hw h1 ihx ihy =>
    linarith [mul_le_mul_of_nonneg_left ihx hw,
      mul_le_mul_of_nonneg_left ihy (sub_nonneg.mpr h1)]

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

/-- A section 5 case supplies only its isolated background loss and
a block of marks to which joint bounds may be applied. -/
inductive AtTwo : ℝ → Prop where
  | odd {u e} : Block2 24 (3/4) 1 u → e ≤ u → AtTwo e
  | three {u e} : Block2 24 1 (1/2) u → e ≤ 3*s+u → AtTwo e
  | middle {u e m} : Block2 24 1 0 u → m ≤ 6 → e ≤ m*s+u → AtTwo e
  | high {u e} : Block2 18 1 0 u → e ≤ 4*s+u → AtTwo e

/-- At 3 the simple points in the last case contribute one content
credit of 3/2. The two unit gains are charged at their own offsets. -/
inductive AtThree : ℝ → Prop where
  | one {u e} : Block3 24 (1/2) 1 u → e ≤ u → AtThree e
  | minusOne {u v e} : Block3 6 (1/2) (1/2) u → Block3 18 (1/2) (7/6) v →
      e ≤ u+v → AtThree e
  | high {u e g h m} : Block3 18 (1/2) (7/6) u →
      g ≤ 274/1000 → h ≤ 118/1000 → 3 ≤ m → s ≤ 3*(g+h) →
      e ≤ u + m*s - 3*((m-3/2)*g + (m-1/2)*h) +
        3*lam*(max 0 (1-(m-3/2)/3) + max 0 (1-(m-1/2)/3)) - 3/2 →
      AtThree e

set_option maxHeartbeats 1000000
theorem two_bound {e} (data : AtTwo e) : e ≤ 223/100 := by
  cases data with
  | odd h he =>
    have t := block2_bound h (by norm_num) (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    linarith
  | three h he =>
    have t := block2_bound h (by norm_num) (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    unfold s at he
    linarith
  | middle h hm he =>
    have t := block2_bound h (by norm_num) (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    unfold s at he
    linarith
  | high h he =>
    have t := block2_bound h (by norm_num) (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    unfold s at he
    linarith

theorem three_bound {e} (data : AtThree e) : e ≤ 6678/1000 := by
  cases data with
  | one h he =>
    have t := block3_bound h (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    linarith
  | minusOne h k he =>
    have t := block3_bound h (by norm_num) (by norm_num)
    have r := block3_bound k (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t r
    linarith
  | @high u e g h m k hg hh hm hs he =>
    have t := block3_bound k (by norm_num) (by norm_num)
    norm_num [mass, lam, R, a, b, L, min_def] at t
    have t0 : max 0 (1-(m-3/2)/3) ≤ 1/2 := max_le (by norm_num) (by linarith)
    have t1 : max 0 (1-(m-1/2)/3) ≤ 1/6 := max_le (by norm_num) (by linarith)
    have prod := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ m)
    norm_num [lam, R, a, b, L] at he
    linarith
end
end Erdos366
