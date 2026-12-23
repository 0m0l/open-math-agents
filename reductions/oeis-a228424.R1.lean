import OMAStatements.S_oeis_a228424

/-!
Use the positive definite case of the theorem of Iwaniec on prime
values of quadratic polynomials in two variables. Scaling by powers
of nine produces many distinct triangular indices for each prime.
-/

namespace OMA.R_oeis_a228424_R1

open OMA.S_oeis_a228424

private theorem scale (k : ℕ) :
    ∃ b : ℕ, 8*b+1 = 9^(k+1) ∧ (3*9^(k+1)).Coprime b := by
  have hb : ∃ b : ℕ, 8*b+1 = 9^(k+1) := by
    induction k with
    | zero => exact ⟨1,rfl⟩
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨9*b+1,by rw [pow_succ 9 (k+1), ← hb]; ring⟩
  obtain ⟨b,hb⟩ := hb
  refine ⟨b,hb,Nat.coprime_of_dvd ?_⟩
  intro p hp h d
  have h9 : p ∣ 9^(k+1) := by
    rcases hp.dvd_mul.mp h with u|u
    · exact dvd_pow (dvd_trans u (by decide : 3 ∣ 9)) (by omega)
    · exact u
  rw [← hb] at h9
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 8)).mpr h9)

/-- Representations obtained from a norm with an explicit power of nine. -/
def H1 : Prop :=
  ∀ (k p : ℕ) (u v : ℤ),
    8*(p : ℤ)+1 = 9^k * ((12*u+1)^2 + 8*(3*v)^2) →
    ∃ s : Finset ℕ, k+1 ≤ s.card ∧
      ∀ x ∈ s, ∃ y : ℕ, p = x*(x+1)/2 + y^2

/-- Diagonal positive definite case of the prime values theorem of Iwaniec.
The coefficient of x gives primitivity, and odd a permits both parities. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, 0 < a → Odd a → a.Coprime b → 0 < c → 0 < d → Odd d →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ u v : ℤ,
      (p : ℤ) = a * (c*u^2 + u + d*v^2) + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228424.main := by
  intro rep primeValues
  have many (k B : ℕ) : ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ s : Finset ℕ,
      k+2 ≤ s.card ∧ ∀ x ∈ s, ∃ y : ℕ, p = x*(x+1)/2 + y^2 := by
    obtain ⟨b,hb,hc⟩ := scale k
    obtain ⟨p,hp,pr,u,v,e⟩ := primeValues _ _ 6 3 (by positivity : 0 < 3*9^(k+1))
      ((by decide : Odd (3 : ℕ)).mul ((by decide : Odd (9 : ℕ)).pow)) hc
      (by decide) (by decide) (by decide) B
    refine ⟨p,hp,pr,rep (k+1) p u v ?_⟩
    have eq : 8*(b : ℤ)+1 = 9^(k+1) := by exact_mod_cast hb
    rw [e]
    push_cast
    linear_combination eq
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hp,pr,s,hs,hh⟩ := many 0 B
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact ⟨p,⟨pr,x,hh x hx⟩,hp⟩

end OMA.R_oeis_a228424_R1
