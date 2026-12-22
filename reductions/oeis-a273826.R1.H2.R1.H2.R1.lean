import OMAReductions.R_oeis_a273826_R1_H2_R1

/-!
For a norm y²+2x² the two signs in norm composition give different
representations whenever both factors have two nonzero coordinates.
The remaining squarefree parts are restricted to 1, 2, p and 2p.
The finiteness argument follows the parent reduction.
-/
namespace OMA.R_oeis_a273826_R1_H2_R1_H2_R1
open OMA.S_oeis_a273826

def H1 : Prop := ∀ u v : ℕ, (∃ g : ℕ, (u^2+2*v^2) = g^2 ∨ (u^2+2*v^2) = 2*g^2 ∨ ∃ p : ℕ, p.Prime ∧ ((u^2+2*v^2) = p*g^2 ∨ (u^2+2*v^2) = 2*p*g^2)) ∨
    ∃ b c d e : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      u^2+2*v^2 = (b^2+2*c^2)*(d^2+2*e^2)

def H2 : Prop := ∀ n : ℕ, 10000 < n → (∃ g : ℕ, n = g^2 ∨ n = 2*g^2 ∨ ∃ p : ℕ, p.Prime ∧ (n = p*g^2 ∨ n = 2*p*g^2)) →
    (∃ x y : ℕ, 0 < x ∧ (n = x^2 ∨ n = 2*x^2 + y^2)) →
    a n = 1 → ∃ k m : ℕ,
      m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧ n = 16^k*m

theorem int_le_sq (x : ℤ) : x ≤ x^2 ∧ -x ≤ x^2 := by
  rcases le_or_gt x (0 : ℤ) with h | h <;> constructor <;> nlinarith

private theorem finite (n : ℕ) :
    {t : ℕ × ℕ × ℤ × ℤ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)))).subset
  rintro ⟨x, y, z, w⟩ ⟨-, -, norm⟩
  have hx := int_le_sq (x : ℤ)
  have hy := int_le_sq (y : ℤ)
  have hz := int_le_sq z
  have hw := int_le_sq w
  have := sq_nonneg (x : ℤ)
  have := sq_nonneg (y : ℤ)
  have := sq_nonneg z
  have := sq_nonneg w
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : (x : ℤ) ≤ n := by linarith
    exact_mod_cast this
  · have : (y : ℤ) ≤ n := by linarith
    exact_mod_cast this
  all_goals linarith

private def witness (s t : ℤ) : ℕ × ℕ × ℤ × ℤ :=
  if t = 0 then (s.natAbs,0,0,0) else (t.natAbs,s.natAbs,-(t.natAbs:ℤ),0)

private lemma valid {n : ℕ} (hn : 0 < n) (s t : ℤ) (eq : s^2+2*t^2=n) :
    let q := witness s t
    P n q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  dsimp [witness]
  split
  · next h =>
      subst t
      have hs : s ≠ 0 := by intro e; subst s; norm_num at eq; omega
      exact ⟨Int.natAbs_pos.mpr hs,⟨0,by simp⟩,by simpa using eq⟩
  · next h =>
      refine ⟨Int.natAbs_pos.mpr h,⟨0,by simp only; ring⟩,?_⟩
      simp only [neg_sq,Int.natAbs_sq]
      linarith

private lemma recover (s t : ℤ) : (witness s t).2.2.1 = -(t.natAbs:ℤ) := by
  unfold witness; split
  · next h => simp [h]
  · rfl

theorem multiple (b c d e : ℕ) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    1 < a ((b^2+2*c^2)*(d^2+2*e^2)) := by
  have hn : 0 < (b^2+2*c^2)*(d^2+2*e^2) := by positivity
  apply (Set.one_lt_ncard_iff (finite _)).mpr
  let B := (b:ℤ)
  let C := (c:ℤ)
  let D := (d:ℤ)
  let E := (e:ℤ)
  refine ⟨witness (B*D-2*C*E) (B*E+C*D), witness (B*D+2*C*E) (B*E-C*D),
    valid hn _ _ (by dsimp [B,C,D,E]; ring),
    valid hn _ _ (by dsimp [B,C,D,E]; ring),?_⟩
  intro eq
  have h := congrArg (fun q : ℕ × ℕ × ℤ × ℤ => q.2.2.1) eq
  simp only [recover] at h
  have h1 : 0 < B*E := by dsimp [B,E]; positivity
  have h2 : 0 < C*D := by dsimp [C,D]; positivity
  omega

theorem main : H1 → H2 → OMA.R_oeis_a273826_R1_H2_R1.H2 := by
  intro classify residual n hn binary one
  apply residual n hn _ binary one
  obtain ⟨x,y,hx,rfl|rfl⟩ := binary
  · exact ⟨x,Or.inl rfl⟩
  rw [add_comm]
  rcases classify y x with h|⟨b,c,d,e,hb,hc,hd,he,h⟩
  · exact h
  rw [add_comm,h] at one
  exact False.elim ((multiple b c d e hb hc hd he).ne one.symm)

end OMA.R_oeis_a273826_R1_H2_R1_H2_R1
