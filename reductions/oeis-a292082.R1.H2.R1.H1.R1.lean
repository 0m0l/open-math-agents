import OMAReductions.R_oeis_a292082_R1_H2_R1

/-! A search for a Pell seed can run entirely modulo a candidate
prime. The order constraint puts candidates in a single
dyadic progression. A zero of the bounded modular recurrence
recovers the field witness without searching the field. -/
namespace OMA.R_oeis_a292082_R1_H2_R1_H1_R1

private def Trace : ℕ → ℕ := Nat.rec 3 (fun _ r => 2*r^2-1)

private def TraceMod (p : ℕ) : ℕ → ℤ :=
  Nat.rec (3%(p:ℤ)) (fun _ r => (2*r^2-1)%(p:ℤ))

private def Progression (n j : ℕ) : ℕ := 2^(n+5)*j+1

private theorem fromResidue {p n : ℕ} (prime : p.Prime) (h : TraceMod p (n+2)=0) :
    ∃ t : ZMod p, t^2=2 ∧ orderOf (1+t)=2^(n+5) := by
  have emod : ((Trace (n+2):ℕ):ℤ)%(p:ℤ)=0 :=
    (Pell292.x_mod_recurrence (n+2) p).trans h
  have div : p∣Trace (n+2) := by exact_mod_cast Int.dvd_of_emod_eq_zero emod
  exact Pell292.exact_order_of_prime_dvd (by omega) prime div

private theorem progression_size {n j : ℕ} (pos : 0<j) : 2<Progression n j := by
  have h : 1≤(2:ℕ)^(n+4) := Nat.one_le_pow _ _ (by decide)
  have hpow : 2≤(2:ℕ)^(n+5) := by
    rw [pow_succ]
    omega
  have mul := Nat.le_mul_of_pos_right (2^(n+5)) pos
  dsimp [Progression]
  omega

def H1 : Prop := ∀ B : ℕ, ∃ n j : ℕ, B≤n ∧ 0<j ∧
  (Progression n j).Prime ∧ (Progression n j)^2≤Trace (n+2) ∧
    TraceMod (Progression n j) (n+2)=0

def H2 : Prop := ∀ p n : ℕ, p.Prime → TraceMod p (n+2)=0 →
  ∃ t : ZMod p, t^2=2 ∧ orderOf (1+t)=2^(n+5)

theorem main : H1 → H2 → OMA.R_oeis_a292082_R1_H2_R1.H1 := by
  intro search lift B
  obtain ⟨n,j,large,pos,prime,bound,zero⟩ := search B
  exact ⟨n,Progression n j,large,prime,progression_size pos,bound,
    lift (Progression n j) n prime zero⟩

theorem lift_proved : H2 := fun _ _ => fromResidue

end OMA.R_oeis_a292082_R1_H2_R1_H1_R1
