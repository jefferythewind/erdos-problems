import Erdos366.Evaluation

namespace Erdos366
noncomputable section
open Orders
namespace Evaluation
variable {p : ℝ} {W K : Type} [CommRing W] [Field K] (E : Evaluation p W K)

/-- Attainment in the kernel of earlier readings, in normalized units.
These are raw scores, with no isolated-layer credit built in. -/
def hit (f : W × W → K) (ker : W × W → Prop) (x : ℝ) :=
  ∃ y, ker y ∧ ∀ r, E.V (f y) r → r ≤ x

def pivot (t : K) (o : Orders) (score : ℝ) : Prop :=
  let f := E.first t
  let g := E.second t
  let firstAt := fun i => E.hit (f i) (fun _ => True)
  let secondAt := fun i => E.hit (g i) (fun y => f i y = 0)
  let both := fun i y => f i y = 0 ∧ g i y = 0
  match o with
  | .oo => ∃ x y, firstAt false x ∧ E.hit (f true) (fun z => f false z = 0) y ∧
      score = p*x+y
  | .ot => ∃ x y z, firstAt true x ∧ secondAt true y ∧
      E.hit (f false) (both true) z ∧ score = x+y+p*z
  | .twoOne => ∃ x y z, firstAt false x ∧ secondAt false y ∧
      E.hit (f true) (both false) z ∧ score = p*(x+y)+z
  | .tt => ∃ x y z w, firstAt false x ∧ secondAt false y ∧
      E.hit (f true) (both false) z ∧
      E.hit (g true) (fun u => both false u ∧ f true u = 0) w ∧ score = p*(x+y)+z+w

def debit (p D : ℝ) : Orders → ℝ
  | .oo => 0
  | .ot => D
  | .twoOne => p*D
  | .tt => (p+1)*D

theorem observe {t c D o x} (h : E.Bounds t c D) (v : E.pivot t o x) :
    Observed p c D o (x + debit p D o) := by
  apply Observed.sample (E.chart h)
  cases o with
  | oo =>
    obtain ⟨a,b,i,j,rfl⟩ := v
    rw [debit,add_zero]
    exact .oo i j
  | ot =>
    obtain ⟨a,b,z,i,j,k,rfl⟩ := v
    rw [debit, show a+b+p*z+D = a+(b+D)+p*z by ring]
    exact .ot i j k
  | twoOne =>
    obtain ⟨a,b,z,i,j,k,rfl⟩ := v
    rw [debit, show p*(a+b)+z+p*D = p*(a+(b+D))+z by ring]
    exact .twoOne i j k
  | tt =>
    obtain ⟨a,b,z,w,i,j,k,l,rfl⟩ := v
    rw [debit, show p*(a+b)+z+w+(p+1)*D = p*(a+(b+D))+z+(w+D) by ring]
    exact .tt i j k l

end Evaluation

/-- Exact step decomposition for the P2 profile. Store raw joint
scores in upper-slot units and losses in units of log p. -/
def orderAt (x : ℝ) : ℕ :=
  if 1 ≤ x ∧ x < L then (if a ≤ x ∧ x < b then 2 else 1) else 0

theorem profile2 {u : ℝ} (h : 1 ≤ u) (k : u < 2) :
    (orderAt u, orderAt (2*u), orderAt (4*u)) =
    (if u < a then (1,2,if u < L/4 then 1 else 0)
     else if u < b/2 then (2,2,0) else (2,1,0)) := by
  unfold orderAt a b L
  by_cases e0 : u < (464/100)/4
  · rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ u ∧ u < 335/100)),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 2*u ∧ 2*u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ 2*u ∧ 2*u < 335/100),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 4*u ∧ 4*u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ 4*u ∧ 4*u < 335/100))]
    split_ifs <;> first | rfl | linarith
  by_cases e1 : u < (138/100)
  · rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ u ∧ u < 335/100)),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 2*u ∧ 2*u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ 2*u ∧ 2*u < 335/100),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 4*u ∧ 4*u < 464/100))]
    split_ifs <;> rfl
  by_cases e2 : u < (335/100)/2
  · rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ u ∧ u < 335/100),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 2*u ∧ 2*u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ 2*u ∧ 2*u < 335/100),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 4*u ∧ 4*u < 464/100))]
    split_ifs <;> first | rfl | linarith
  rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ u ∧ u < 335/100),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 2*u ∧ 2*u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ 2*u ∧ 2*u < 335/100)),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 4*u ∧ 4*u < 464/100))]
  split_ifs <;> first | rfl | linarith

theorem profile3 {u : ℝ} (h : 1 ≤ u) (k : u < 3) :
    (orderAt u, orderAt (3*u), orderAt (9*u)) =
    (if u < b/3 then (1,2,0) else if u < a then (1,1,0)
     else if u < L/3 then (2,1,0) else (2,0,0)) := by
  unfold orderAt a b L
  by_cases e0 : u < (335/100)/3
  · rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ u ∧ u < 335/100)),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 3*u ∧ 3*u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ 3*u ∧ 3*u < 335/100),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 9*u ∧ 9*u < 464/100))]
    split_ifs <;> rfl
  by_cases e1 : u < (138/100)
  · rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ u ∧ u < 335/100)),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 3*u ∧ 3*u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ 3*u ∧ 3*u < 335/100)),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 9*u ∧ 9*u < 464/100))]
    split_ifs <;> first | rfl | linarith
  by_cases e2 : u < (464/100)/3
  · rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ u ∧ u < 335/100),
        ite_eq_left (by constructor <;> linarith : 1 ≤ 3*u ∧ 3*u < 464/100),
        ite_eq_right (by intro he; linarith [he.1,he.2] : ¬ (138/100 ≤ 3*u ∧ 3*u < 335/100)),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 9*u ∧ 9*u < 464/100))]
    split_ifs <;> first | rfl | linarith
  rw [ite_eq_left (by constructor <;> linarith : 1 ≤ u ∧ u < 464/100),
        ite_eq_left (by constructor <;> linarith : 138/100 ≤ u ∧ u < 335/100),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 3*u ∧ 3*u < 464/100)),
        ite_eq_right (by intro he; linarith [he.2] : ¬ (1 ≤ 9*u ∧ 9*u < 464/100))]
  split_ifs <;> first | rfl | linarith

/-- Raw loss per mark. The first interval at 2 has an optional
order-one reading last. The unpaired lower slot at 3 has order two. -/
def lossTwo (x y z extra : ℝ) :=
  -(mass 2 1 a*x + mass 2 a (b/2)*y + mass 2 (b/2) 2*z + mass 4 1 (L/4)*extra)
def lossThree (x y z tail : ℝ) :=
  -(mass 3 1 (b/3)*x + mass 3 (b/3) a*y + mass 3 a (L/3)*z + mass 1 (L/3) 3*tail)

def Orbit2 {W K : Type} [CommRing W] [Field K] (E : Evaluation 2 W K)
    (t : K) (loss : ℝ) : Prop :=
  ∃ x y z extra, E.pivot t .ot x ∧ E.pivot t .tt y ∧ E.pivot t .twoOne z ∧
    E.hit (E.first t false) (fun _ => True) extra ∧ loss = lossTwo x y z extra

def Orbit3 {W K : Type} [CommRing W] [Field K] (E : Evaluation 3 W K)
    (t : K) (loss : ℝ) : Prop :=
  ∃ x y z f g, E.pivot t .ot x ∧ E.pivot t .oo y ∧ E.pivot t .twoOne z ∧
    E.hit (E.first t false) (fun _ => True) f ∧
    E.hit (E.second t false) (fun u => E.first t false u = 0) g ∧
    loss = lossThree x y z (f+g)

variable {W K : Type} [CommRing W] [Field K] {c D : ℝ}

theorem single2 {E : Evaluation 2 W K} {t loss} (bounds : E.Bounds t c D)
    (h : Orbit2 E t loss) : Block2 1 c D loss := by
  obtain ⟨x,y,z,w,hx,hy,hz,hw,rfl⟩ := h
  have ext := (E.chart bounds).initial (i := false) (x := w) bounds.hc hw
  refine ⟨_,_,_,E.observe bounds hx,E.observe bounds hy,E.observe bounds hz,?_⟩
  norm_num [lossTwo, mass, Evaluation.debit, lam, R, a, b, L]
  linarith

theorem single3 {E : Evaluation 3 W K} {t loss} (bounds : E.Bounds t c D)
    (h : Orbit3 E t loss) : Block3 1 c D loss := by
  obtain ⟨x,y,z,f,g,hx,hy,hz,hf,hg,rfl⟩ := h
  have first := (E.chart bounds).initial (i := false) (x := f) bounds.hc hf
  have second := (E.chart bounds).layer (i := false) (x := g) hg
  have cap := (E.chart bounds).cap
  refine ⟨_,_,_,E.observe bounds hx,E.observe bounds hy,E.observe bounds hz,?_⟩
  norm_num [lossThree, mass, Evaluation.debit, lam, R, a, b, L]
  linarith
end
end Erdos366
