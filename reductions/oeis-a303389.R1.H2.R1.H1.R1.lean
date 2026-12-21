import OMAReductions.R_oeis_a303389_R1_H2_R1

/-!
The earlier reduction uses dilation by 25. Multiplication by 2+i in the
sum of two odd squares gives dilation by 5. This removes every index
congruent to 1 modulo 5. For the finite remainder we use powers starting
at 25 with one explicit exception. Modulo 25, H1 needs at most three
unordered pairs of triangular residues per row. For H2 one summand is
always of the form T(5b+2) = 25 T(b)+3.
-/ 

namespace OMA.R_oeis_a303389_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ r q : ℕ, r < 25 → (r % 5 = 0 ∨ r % 5 = 2) → 40000 ≤ q → q < 40000000 →
    ∃ a b c d : ℕ,
      let w := a*(a+1)/2 + b*(b+1)/2
      w % 25 = r ∧ w / 25 + 5^c + 5^d = q

def H2 : Prop :=
  ∀ r q : ℕ, r < 25 → (r % 5 = 3 ∨ r % 5 = 4) → 40000 ≤ q → q < 40000000 →
    25*q+r ≠ 539342699 → ∃ a b c d : ℕ,
      let w := a*(a+1)/2 + 3
      w % 25 = r ∧ w / 25 + b*(b+1)/2 + 5^c + 5^d = q

private theorem gaussian (a b : ℕ) (h : a ≤ b) :
    ∃ x y : ℕ, x*(x+1)/2 + y*(y+1)/2 = 5*(a*(a+1)/2 + b*(b+1)/2)+1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨3*a+t+1,a+2*t,?_⟩
  have e (z : ℕ) : z*(z+1)/2*2 = z*(z+1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  nlinarith only [e a,e (a+t),e (3*a+t+1),e (a+2*t)]

theorem lift5 (n : ℕ) (h : ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = n) :
    ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = 5*n+1 := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  have g : ∃ x y : ℕ, x*(x+1)/2 + y*(y+1)/2 = 5*(a*(a+1)/2 + b*(b+1)/2)+1 := by
    rcases le_total a b with u | v
    · exact gaussian a b u
    · rw [add_comm (a*(a+1)/2)]
      exact gaussian b a v
  obtain ⟨x,y,hg⟩ := g
  exact ⟨x,y,c+1,d+1,by rw [hg,pow_succ,pow_succ]; ring⟩

private theorem dilate (b : ℕ) :
    (5*b+2)*(5*b+2+1)/2 = 25*(b*(b+1)/2)+3 := by
  have e (z : ℕ) : z*(z+1)/2*2 = z*(z+1) :=
    Nat.div_mul_cancel (Nat.two_dvd_mul_add_one z)
  nlinarith only [e b,e (5*b+2)]

theorem main : H1 → H2 → OMA.R_oeis_a303389_R1_H2_R1.H1 := by
  intro h₁ h₂ n lo hi _
  suffices all : ∀ m : ℕ, 1 < m → m ≤ 1000000000 →
      ∃ a b c d : ℕ, a*(a+1)/2 + b*(b+1)/2 + 5^c + 5^d = m from all n (by omega) hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hl hu
    by_cases small : m ≤ 1000000
    · exact OMA.R_oeis_a303389_R1_H2_R1.throughMillion m hl small
    by_cases endp : m = 1000000000
    · exact ⟨6567,44236,0,1,by rw [endp]; decide⟩
    by_cases ex : m = 539342699
    · exact ⟨8241,31792,1,1,by rw [ex]; decide⟩
    by_cases hm : m % 5 = 1
    · have t := lift5 (m/5) (ih (m/5) (by omega) (by omega) (by omega))
      rwa [show 5*(m/5)+1 = m by omega] at t
    let r := m%25
    let q := m/25
    have he : 25*q+r=m := by dsimp [q,r]; omega
    have hr : r < 25 := by dsimp [r]; omega
    by_cases f : r%5=0 ∨ r%5=2
    · obtain ⟨a,b,c,d,h⟩ := h₁ r q hr f (by omega) (by omega)
      dsimp only at h
      refine ⟨a,b,c+2,d+2,?_⟩
      simp only [pow_add,show 5^2=25 by decide]
      omega
    · obtain ⟨a,b,c,d,h⟩ := h₂ r q hr (by omega) (by omega) (by omega) (by omega)
      dsimp only at h
      refine ⟨a,5*b+2,c+2,d+2,?_⟩
      simp only [dilate,pow_add,show 5^2=25 by decide]
      omega

end OMA.R_oeis_a303389_R1_H2_R1_H1_R1

