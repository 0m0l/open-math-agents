import OMAReductions.R_oeis_a331234_R1

/-! Double the half-index Pell coordinates before taking the
last step. The alternating Pell norm replaces their common
quadratic term by 4y²+1 or 4y²−1. This separates the two prime
index classes and leaves explicit quadratic primality tests. -/
namespace OMA.R_oeis_a331234_R1_H2_R1

private def Step (p : ℕ × ℕ) : ℕ × ℕ := (p.1+2*p.2,p.1+p.2)

private def Pell (n : ℕ) : ℕ × ℕ := Step^[n] (1,0)

private def PairMul (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*q.1+2*p.2*q.2,p.1*q.2+p.2*q.1)

private theorem next (n : ℕ) : Pell (n+1)=Step (Pell n) :=
  Function.iterate_succ_apply' Step n (1,0)

private theorem add_pair (m n : ℕ) : Pell (m+n)=PairMul (Pell m) (Pell n) := by
  induction n with
  | zero => simp [Pell,PairMul]
  | succ n ih =>
    rw [Nat.add_succ,next,next,ih]
    apply Prod.ext <;> simp only [Step,PairMul] <;> ring

private theorem norm_even_odd (m : ℕ) :
    (m%2=0 → (Pell m).1^2=2*(Pell m).2^2+1) ∧
    (m%2=1 → 2*(Pell m).2^2=(Pell m).1^2+1) := by
  induction m with
  | zero => simp [Pell]
  | succ m ih =>
    rw [next]
    constructor
    · intro even
      have h := ih.2 (by omega)
      simp only [Step]
      nlinarith
    · intro odd
      have h := ih.1 (by omega)
      simp only [Step]
      nlinarith

private theorem odd_pair (m : ℕ) :
    Pell (2*m+1) =
      let u := (Pell m).1
      let v := (Pell m).2
      (u^2+2*v^2+4*u*v,u^2+2*v^2+2*u*v) := by
  rw [next,show 2*m=m+m by omega,add_pair]
  apply Prod.ext <;> simp only [Step,PairMul] <;> ring

def H1 : Prop := ∀ m u v : ℕ, (2*m+1).Prime → 59<2*m+1 →
  m%2=0 → Pell m=(u,v) → u^2=2*v^2+1 →
    ¬((4*v^2+4*u*v+1).Prime ∧ (4*v^2+2*u*v+1).Prime)

def H2 : Prop := ∀ m u v : ℕ, (2*m+1).Prime → 59<2*m+1 →
  m%2=1 → Pell m=(u,v) → 2*v^2=u^2+1 →
    ¬((4*v^2+4*u*v-1).Prime ∧ (4*v^2+2*u*v-1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a331234_R1.H2 := by
  intro first second n prime large
  change ¬((Pell n).1.Prime ∧ (Pell n).2.Prime)
  have odd := (prime.eq_two_or_odd).resolve_left (by omega)
  let m := n/2
  have eq : n=2*m+1 := by dsimp [m]; omega
  rw [eq] at prime large ⊢
  rw [odd_pair]
  let u := (Pell m).1
  let v := (Pell m).2
  have huv : Pell m=(u,v) := by simp [u,v]
  change ¬((u^2+2*v^2+4*u*v).Prime ∧ (u^2+2*v^2+2*u*v).Prime)
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have norm : u^2=2*v^2+1 := (norm_even_odd m).1 h
    have e₁ : u^2+2*v^2+4*u*v=4*v^2+4*u*v+1 := by nlinarith
    have e₂ : u^2+2*v^2+2*u*v=4*v^2+2*u*v+1 := by nlinarith
    rw [e₁,e₂]
    exact first m u v prime large h huv norm
  · have norm : 2*v^2=u^2+1 := (norm_even_odd m).2 h
    have e₁ : u^2+2*v^2+4*u*v=4*v^2+4*u*v-1 := by omega
    have e₂ : u^2+2*v^2+2*u*v=4*v^2+2*u*v-1 := by omega
    rw [e₁,e₂]
    exact second m u v prime large h huv norm

end OMA.R_oeis_a331234_R1_H2_R1
