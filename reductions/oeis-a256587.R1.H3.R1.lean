import OMAReductions.R_oeis_a256587_R1

-- Reduction oeis-a256587.R1.H3.R1 of step oeis-a256587.R1.H3
-- Credit: @kumagi

namespace OMA.R_oeis_a256587_R1_H3_R1

private lemma odd_square (a : ℕ) : (2*a+1)^2=8*(a*(a+1)/2)+1 := by
  have hd : 2 ∣ a*(a+1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  have he := Nat.mul_div_cancel' hd
  nlinarith only [he]

private lemma seven_norm (b c : ℕ) :
    (2*(2*c+1))^2+3*(2*b+1)^2=4*(6*(b*(b+1)/2)+8*(c*(c+1)/2))+7 := by
  nlinarith only [odd_square b,odd_square c]

private lemma every_index (a : ℕ) :
    ∃ i : ℕ, 2*((i+1)*(i+2)/4)=2*((a*(a+1)/2)/2) := by
  cases a with
  | zero => exact ⟨0,by decide⟩
  | succ a => exact ⟨a,by rw [Nat.div_div_eq_div_mul]⟩

/-- Every integer in the finite interval is represented by (1,6,8). -/
def H1 : Prop :=
  let T (a : ℕ) := a*(a+1)/2
  ∀ n : ℕ, 107≤n → n≤65536 → ∃ a b c, n=T a+6*T b+8*T c

/-- Above the interval, hitting either member of an even-odd pair suffices. -/
def H2 : Prop :=
  let T (a : ℕ) := a*(a+1)/2
  ∀ k : ℕ, 65536<2*k → ∃ a b c,
    T a+6*T b+8*T c=2*k ∨ T a+6*T b+8*T c=2*k+1

theorem main : H1 → H2 → OMA.R_oeis_a256587_R1.H3 := by
  let T (a : ℕ) := a*(a+1)/2
  let F (a b c : ℕ) := T a+6*T b+8*T c
  intro hsmall hlarge n hn hmiss
  exfalso
  apply hmiss
  let k := n/2
  have hk : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
  obtain ⟨a,b,c,h⟩ : ∃ a b c, F a b c=2*k ∨ F a b c=2*k+1 := by
    by_cases hbound : 65536 < 2*k
    · exact hlarge k hbound
    · obtain ⟨a,b,c,he⟩ := hsmall (2*k) (by omega) (by omega)
      exact ⟨a,b,c,Or.inl he.symm⟩
  have he : 2*(F a b c/2)=2*k := by omega
  have he' : 2*(T a/2)+6*T b+8*T c=2*k := by dsimp [F] at he; omega
  obtain ⟨i,hi⟩ := every_index a
  change 2*((i+1)*(i+2)/4)=2*(T a/2) at hi
  let m0 := 6*T b+8*T c
  let M := 4*m0+7
  have hnorm : ∃ u v : ℤ, u^2+3*v^2=(M:ℤ) := by
    refine ⟨(2*(2*c+1):ℕ),(2*b+1:ℕ),?_⟩
    exact_mod_cast seven_norm b c
  rcases hk with hk|hk
  · exact ⟨i,m0,M,by dsimp [m0]; omega,Or.inl ⟨by dsimp [m0]; omega,rfl⟩,hnorm⟩
  · exact ⟨i,m0+1,M,by dsimp [m0]; omega,Or.inr ⟨by dsimp [m0]; omega,
      Or.inr (Or.inl (by dsimp [M]; omega))⟩,hnorm⟩

end OMA.R_oeis_a256587_R1_H3_R1
