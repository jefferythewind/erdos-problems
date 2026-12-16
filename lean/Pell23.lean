import Progressions
namespace Erdos366.Progressions.Pell23

def step (p : ℕ × ℕ) : ℕ × ℕ := (24*p.1+115*p.2, 5*p.1+24*p.2)
def term : ℕ → ℕ × ℕ
  | 0 => (5,1)
  | n+1 => step (term n)

theorem norm_identity (n : ℕ) :
    (term n).1^2 = 23*(term n).2^2 + 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [term,step]
    nlinarith only [ih]

theorem residues (n : ℕ) :
    (term n).1 % 23 = 5 ∧ (term n).2 % 23 = (1+2*n)%23 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [term,step]
    constructor <;> omega

theorem subsequence (k : ℕ) :
    ∃ y : ℕ, (term (11+23*k)).1^2 = 23^3*y^2 + 2 := by
  have e := (residues (11+23*k)).2
  have hd : 23 ∣ (term (11+23*k)).2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨y,hy⟩ := hd
  refine ⟨y, ?_⟩
  rw [norm_identity,hy]
  ring

def x : ℕ := 15191131279719638885
def y : ℕ := 137720427724123513
def start := (x-2)^2
def gap := 2*x-3

theorem seed : term 11 = (x,23*y) ∧ x^2=23^3*y^2+2 := by decide +kernel
theorem triple : AP start gap := by
  refine ⟨by decide,by decide,power _ 2 (by decide),?_,?_⟩
  · rw [show start+gap=(x-1)^2 by decide]
    exact power _ 2 (by decide)
  · rw [show start+2*gap=23^3*y^2 by decide]
    exact joinFull (power _ 3 (by decide)) (power _ 2 (by decide))

theorem not_square : ¬ ∃ n : ℕ, start+2*gap=n^2 := by
  rintro ⟨n,hn⟩
  rcases lt_or_ge n x with h|h
  · have le := Nat.pow_le_pow_left (show n ≤ x-1 by omega) 2
    exact (show (x-1)^2 < start+2*gap by decide).not_ge (hn ▸ le)
  · have le := Nat.pow_le_pow_left h 2
    exact (show start+2*gap < x^2 by decide).not_ge (hn ▸ le)

#print axioms subsequence
#print axioms triple
#print axioms not_square
end Erdos366.Progressions.Pell23
