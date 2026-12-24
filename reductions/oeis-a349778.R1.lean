import OMAStatements.S_oeis_a349778

-- Credit: @kimihiro64
namespace OMA.R_oeis_a349778_R1

open OMA.S_oeis_a349778

private theorem le_power (v e : Nat) (he : e = 2 ∨ e = 3) : v ≤ v^e := by
  by_cases hv : v = 0
  · simp [hv]
  have hv1 : 1 ≤ v := by omega
  have h2 : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv1
  rcases he with rfl | rfl
  · simpa only [pow_two] using h2
  · calc
      v ≤ v*v := h2
      _ ≤ v*v*v := by simpa using Nat.mul_le_mul_left (v*v) hv1
      _ = v^3 := by ring

private theorem repr_finite (n : Nat) :
    {t : Nat × Nat × Nat × Nat × Nat |
      P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}.Finite := by
  have f : (Set.Iic n ×ˢ (Set.Iic n ×ˢ (Set.Iic n ×ˢ (Set.Iic (3 : Nat) ×ˢ
      Set.Iic (3 : Nat))))).Finite :=
    (Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic 3).prod (Set.finite_Iic 3))))
  apply f.subset
  rintro ⟨x,y,z,k,m⟩ ht
  change P n x y z k m at ht
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ k ≤ 3 ∧ m ≤ 3
  obtain ⟨hk,hm,hy,he⟩ := ht
  have hx0 := le_power x 2 (Or.inl rfl)
  have hy0 := le_power y k hk
  have hz0 := le_power z m hm
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem square_mod_two (x : Nat) : x^2 % 2 = x % 2 := by
  rw [Nat.pow_mod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

private theorem from_three (n p q r : Nat) (h : 2*(p^2+q^2+r^2) = n) :
    ∃ X Y : Nat, P n X Y r 2 2 := by
  have ordered (a b : Nat) (hab : b ≤ a) (he : 2*(a^2+b^2+r^2) = n) :
      ∃ X Y : Nat, P n X Y r 2 2 := by
    let d := a-b
    have ha : a = b+d := by dsimp [d]; omega
    refine ⟨a+b, d, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · dsimp [d]; omega
    calc
      (a+b)^2+d^2+2*r^2 = 2*(a^2+b^2+r^2) := by rw [ha]; ring
      _ = n := he
  rcases le_total q p with hqp | hpq
  · exact ordered p q hqp h
  · exact ordered q p hpq (by omega)

theorem even_square_pair (n x y z : Nat) (hn : 2 ∣ n) (h : P n x y z 2 2) :
    1 < a n := by
  have he := h.2.2.2
  have hm : x%2 = y%2 := by
    have hx := square_mod_two x
    have hy := square_mod_two y
    omega
  let u := (x+y)/2
  let v := (x-y)/2
  have hx : x = u+v := by have hl := h.2.2.1; dsimp [u,v]; omega
  have hu : u = y+v := by have hl := h.2.2.1; dsimp [u,v]; omega
  have hthree : 2*(u^2+v^2+z^2) = n := by
    calc
      2*(u^2+v^2+z^2) = x^2+y^2+2*z^2 := by rw [hx,hu]; ring
      _ = n := he
  unfold a
  apply (Set.one_lt_ncard (repr_finite n)).2
  refine ⟨(x,y,z,2,2), h, ?_⟩
  by_cases hzu : u = z
  · by_cases hzv : v = z
    · have hy : y = 0 := by omega
      have hflip : P n x y z 3 2 := by
        refine ⟨Or.inr rfl, Or.inl rfl, h.2.2.1, ?_⟩
        simpa [hy] using he
      refine ⟨(x,y,z,3,2), hflip, ?_⟩
      intro H
      have e := congrArg (fun t : Nat × Nat × Nat × Nat × Nat => t.2.2.2.1) H
      norm_num at e
    · obtain ⟨X,Y,hP⟩ := from_three n u z v (by omega)
      refine ⟨(X,Y,v,2,2), hP, ?_⟩
      intro H
      apply hzv
      exact (congrArg (fun t : Nat × Nat × Nat × Nat × Nat => t.2.2.1) H).symm
  · obtain ⟨X,Y,hP⟩ := from_three n v z u (by omega)
    refine ⟨(X,Y,u,2,2), hP, ?_⟩
    intro H
    apply hzu
    exact (congrArg (fun t : Nat × Nat × Nat × Nat × Nat => t.2.2.1) H).symm

/-- Inputs without an all-square witness require both original conclusions. -/
def H1 : Prop := ∀ n : Nat, (¬ ∃ x y z : Nat, P n x y z 2 2) →
  0 < a n ∧ (a n = 1 → n ∈ ({30, 120, 142} : Finset Nat))

/-- Only odd inputs with an all-square witness need a second witness. -/
def H2 : Prop := ∀ n : Nat, ¬ 2 ∣ n → (∃ x y z : Nat, P n x y z 2 2) → 1 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349778.main := by
  intro h1 h2 n
  by_cases hS : ∃ x y z : Nat, P n x y z 2 2
  · have h : 1 < a n := by
      by_cases hn : 2 ∣ n
      · obtain ⟨x,y,z,hP⟩ := hS
        exact even_square_pair n x y z hn hP
      · exact h2 n hn hS
    exact ⟨by omega, fun hv => by omega⟩
  · exact h1 n hS

end OMA.R_oeis_a349778_R1
