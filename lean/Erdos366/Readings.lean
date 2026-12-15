import Erdos366.Integration
namespace Erdos366
noncomputable section

/-- An integral unimodular chart, expressed using ordinary integer rows.
The inverse of its first entry must be integral, not just nonzero. -/
def Change {W K : Type} [CommRing W] [Field K] {p : ℝ}
    (E : Evaluation p W K) (x y t : K) :=
  ∃ a b c d : ℤ, (a*d-b*c = 1 ∨ a*d-b*c = -1) ∧
    (a:K)*x+b*y ≠ 0 ∧ E.V (((a:K)*x+b*y)⁻¹) 0 ∧
    t = ((c:K)*x+d*y)/((a:K)*x+b*y)

/-- A request reads one layer. First and second refer to z=u, pu.
The optional third slot of order one uses the transported input. -/
inductive Request where
  | first (i : Bool)
  | second (i : Bool)
  | extra
  deriving DecidableEq

namespace Evaluation
variable {W K : Type} [CommRing W] [Field K] {p : ℝ} (E : Evaluation p W K)
open Request
def read (t : K) : Request → W × W → K
  | .first i => E.first t i
  | .second i => E.second t i
  | .extra => fun y => E.first t false (E.frob (E.frob y.1), E.frob (E.frob y.2))

/-- Algebraic lift modulo the square of the parameter. The entries
x and correction represent the lifted algebraic t and its discrepancy
from the bracket. Only the action of division on multiples is needed. -/
structure Jet (E : Evaluation p W K) (t : K) (J : Type) [CommRing J] where
  includeW : W →+* J
  residue : J →+* K
  compat : ∀ w, residue (includeW w) = E.theta w
  parameter : residue (includeW E.xi) = 0
  sqZero : includeW E.xi ^ 2 = 0
  divideLayer : J → K
  onIdeal : ∀ x, divideLayer (includeW E.xi * x) = residue x
  x : J
  correction : J
  expansion : x = includeW (E.bracket t) + includeW E.xi * correction
  coeff : residue correction = E.coeff t

namespace Jet
variable {J : Type} [CommRing J] {E : Evaluation p W K} {t : K} (j : Jet E t J)

def row (i : Bool) (y : W × W) :=
  j.includeW (E.transport i y.1) + j.x * j.includeW (E.transport i y.2)

theorem reduce (ht : E.V t 0) (i y) : j.residue (j.row i y) = E.first t i y := by
  simp only [row, j.expansion, map_add, map_mul, j.parameter, j.compat,
    E.lift t ht, zero_mul, add_zero, first, ev]

/-- Derive equation (3) by factoring the lifted row on the first kernel. -/
theorem divide_row (ht : E.V t 0) {i y} (hy : E.first t i y = 0) :
    j.divideLayer (j.row i y) = E.second t i y := by
  have hf : j.row i y = j.includeW E.xi *
      (j.includeW (E.divide (E.liftSum t i y)) + j.correction*j.includeW (E.transport i y.2)) := by
    rw [mul_add, ← map_mul, E.divisible ht hy]
    unfold row liftSum
    rw [map_add, map_mul, j.expansion]
    ring
  rw [hf, j.onIdeal, map_add, map_mul, j.coeff, j.compat, j.compat]
  rfl

open scoped Classical in
def query : Request → W × W → K
  | .first i => fun y => j.residue (j.row i y)
  | .second i => fun y =>
      -- The layer is only queried in the first kernel. Extend it off
      -- that kernel by the same irrelevant value as the abstract model.
      if j.residue (j.row i y) = 0 then j.divideLayer (j.row i y) else E.second t i y
  | .extra => fun y => j.residue (j.row false (E.frob (E.frob y.1), E.frob (E.frob y.2)))

theorem query_eq (ht : E.V t 0) : j.query = E.read t := by
  funext r y
  cases r with
  | first i => exact j.reduce ht i y
  | extra => exact j.reduce ht false _
  | second i =>
    simp only [query, read, j.reduce ht]
    split
    · exact j.divide_row ht (by rwa [← j.reduce ht])
    · rfl
end Jet

/-- A list of attained pivots, recursively restricting the domain.
Only upper bounds on the threshold of a witnessing column are needed. -/
def run (E : Evaluation p W K) (q : Request → W × W → K) (ker : W × W → Prop) : List Request → List ℝ → Prop
  | [], [] => True
  | r::rs, v::vs => E.hit (q r) ker v ∧
      run E q (fun y => ker y ∧ q r y = 0) rs vs
  | _, _ => False

/-- Specialization of the order-independent joint pivot rule [O, §2.2].
Scores in base-frequency units. The two requests at a slot remain ordered.
The three-slot run uses the same initial segment as the two-slot run. -/
def schedule (q : Request → W × W → K) (F : Scores) : Prop :=
  let run := E.run q (fun _ => True)
  (∃ x y, run [.first false,.first true] [x,y] ∧ F (1,1,0) = x+y/p) ∧
  (∃ x y z, run [.first true,.second true,.first false] [x,y,z] ∧ F (1,2,0) = (x+y)/p+z) ∧
  (∃ x y z, run [.first false,.second false,.first true] [x,y,z] ∧ F (2,1,0) = x+y+z/p) ∧
  (∃ x y z w, run [.first false,.second false,.first true,.second true] [x,y,z,w] ∧
    F (2,2,0) = x+y+(z+w)/p) ∧
  (∃ x y z w, run [.first true,.second true,.first false,.extra] [x,y,z,w] ∧
    F (1,2,1) = (x+y)/p+z+w/p^2 ∧ F (1,2,0) = (x+y)/p+z) ∧
  (∃ x y, run [.first false,.second false] [x,y] ∧ F (2,0,0) = x+y)

def reads (t : K) (F : Scores) : Prop := E.schedule (E.read t) F

def lifted (t : K) (F : Scores) : Prop :=
  E.V t 0 ∧ ∃ (J : Type) (_ringJ : CommRing J) (j : Jet E t J), E.schedule j.query F

theorem from_lift {t F} (h : E.lifted t F) : E.reads t F := by
  obtain ⟨ht,J,r,j,hj⟩ := h
  rw [j.query_eq ht] at hj
  exact hj

def measured (x y : K) (loss : ℝ) :=
  ∃ F : Scores, loss = charge p F ∧ ∀ t, Change E x y t → E.reads t F

theorem raw {t : K} {F : Scores} (h : E.reads t F) :
    E.pivot t .oo (p*F (1,1,0)) ∧ E.pivot t .ot (p*F (1,2,0)) ∧
    E.pivot t .twoOne (p*F (2,1,0)) ∧ E.pivot t .tt (p*F (2,2,0)) := by
  have hp := E.pos.ne'
  simp only [reads, schedule, run, read, hit, true_and, and_true] at h
  obtain ⟨⟨x,y,⟨i,j⟩,e⟩,⟨a,b,c,⟨l,m,n⟩,f⟩,⟨r,s,u,⟨v,w,k⟩,g⟩,
    ⟨d,q,z,o,⟨d1,d2,d3,d4⟩,hh⟩,_⟩ := h
  refine ⟨⟨x,y,?_,j,?_⟩,⟨a,b,c,?_,m,n,?_⟩,⟨r,s,u,?_,w,k,?_⟩,⟨d,q,z,o,?_,d2,d3,d4,?_⟩⟩
  · simpa [hit] using i
  · rw [e]; field_simp
  · simpa [hit] using l
  · rw [f]; field_simp
  · simpa [hit] using v
  · rw [g]; field_simp
  · simpa [hit] using d1
  · rw [hh]; field_simp; ring

end Evaluation

variable {W K : Type} [CommRing W] [Field K] {x y t : K} {loss : ℝ}
theorem orbit_two {E : Evaluation 2 W K} (h : E.measured x y loss)
    (hc : Change E x y t) : Orbit2 E t loss := by
  obtain ⟨F,rfl,read⟩ := h
  have hh := read t hc
  obtain ⟨_,a,b,c⟩ := E.raw hh
  obtain ⟨i,j,k,l,run,eq,eq'⟩ := hh.2.2.2.2.1
  obtain ⟨u,_,hu⟩ := run.2.2.2.1
  refine ⟨_,_,_,4*(F (1,2,1)-F (1,2,0)),a,c,b,?_,integrate2 F⟩
  refine ⟨(E.frob (E.frob u.1), E.frob (E.frob u.2)),trivial,?_⟩
  rw [eq,eq', show 4*((i+j)/2+k+l/(2:ℝ)^2-((i+j)/2+k)) = l by ring]
  exact hu

theorem orbit_three {E : Evaluation 3 W K} (h : E.measured x y loss)
    (hc : Change E x y t) : Orbit3 E t loss := by
  obtain ⟨F,rfl,read⟩ := h
  have hh := read t hc
  obtain ⟨a,b,c,_⟩ := E.raw hh
  obtain ⟨i,j,run,eq⟩ := hh.2.2.2.2.2
  refine ⟨_,_,_,i,j,b,a,c,run.1,?_,?_⟩
  · simpa only [Evaluation.hit, Evaluation.read, true_and] using run.2.1
  · rw [integrate3,eq]
end
end Erdos366
