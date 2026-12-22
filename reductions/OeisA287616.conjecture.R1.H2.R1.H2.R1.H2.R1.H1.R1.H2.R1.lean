import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
A family of rational isometries of the first and third coordinates of
15*u^2 + 5*v^2 + 3*w^2. The parameters j,k have norm d = j^2 + 5*k^2.
One divisibility condition allows both new coordinates to be integral.
The strict inequality fixes the sign needed for the residue modulo ten.
This works without any bound on d or a bound on the number of moves in
the three-generator search of arXiv:2606.26035.
-/

open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- The reflection criterion, valid also inside the cone and for either odd
middle residue. Only the last bad coordinate needs to be repaired. -/
def H1 : Prop :=
  ∀ n u v w : ℕ, 15*u^2 + 5*v^2 + 3*w^2 = 120*n + 23 → u.gcd (v.gcd w) = 1 →
    u%2 = 1 → v%2 = 1 → w%10 = 9 →
    (∃ j k : ℕ, ¬ 5 ∣ j ∧ v.Coprime (j^2 + 5*k^2) ∧
      ((↑(j^2 + 5*k^2 : ℕ) : ℤ) ∣ 5*(k : ℤ)*u - j*w) ∧
      j^2*w < 5*k^2*w + 10*j*k*u) →
    ∃ a c : ℕ, 15*a^2 + 5*v^2 + 3*c^2 = 120*n + 23 ∧ a.gcd (v.gcd c) = 1 ∧
      a%2 = 1 ∧ c%10 = 1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a v c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

/-- Outside the cone, retain just the inputs without a permitted reflection. -/
def H2 : Prop :=
  ∀ n u v w : ℕ, 15*u^2+5*v^2+3*w^2=120*n+23 → u.gcd (v.gcd w)=1 →
    u%2=1 → w%2=1 → w%10=9 → v%6=1 → (u+w)%3≠0 →
    (u%3=w%3 → 2*w≤5*u ∧ w≤u ∧ (7*u-w)%9≠0) →
    (v%8=w%8 → w≤5*v ∧ w≤v ∧ (u+5*v-w)%3≠0) →
    (u%4=v%4 → v≤3*u → v≤u ∧ (u+v+2*w)%6≠0) →
    ¬ (u>v ∧ v>0 ∧ w>0 ∧ 2*w<5*u ∧ w>5*v ∧ v<3*u) →
    ¬ (∃ j k : ℕ, ¬ 5 ∣ j ∧ v.Coprime (j^2 + 5*k^2) ∧
      ((↑(j^2 + 5*k^2 : ℕ) : ℤ) ∣ 5*(k : ℤ)*u - j*w) ∧
      j^2*w < 5*k^2*w + 10*j*k*u) →
    ∃ a b c : ℕ, 15*a^2+5*b^2+3*c^2=120*n+23 ∧
      a.gcd (b.gcd c)=1 ∧ OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n a b c < OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank n u v w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro reflect rest n u v w hQ hg hu hwo hw hv hr r3 r8 r4 outside
  by_cases h : ∃ j k : ℕ, ¬ 5 ∣ j ∧ v.Coprime (j^2 + 5*k^2) ∧
      ((↑(j^2 + 5*k^2 : ℕ) : ℤ) ∣ 5*(k : ℤ)*u - j*w) ∧
      j^2*w < 5*k^2*w + 10*j*k*u
  · obtain ⟨a,c,hq,hg',_,_,hlt⟩ := reflect n u v w hQ hg hu (by omega) hw h
    exact ⟨a,v,c,hq,hg',hlt⟩
  · exact rest n u v w hQ hg hu hwo hw hv hr r3 r8 r4 outside h

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
