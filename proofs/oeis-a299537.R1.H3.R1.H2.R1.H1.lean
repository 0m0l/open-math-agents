import OMAReductions.R_oeis_a299537_R1_H3_R1_H2_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
open Finset OMA.S_oeis_a299537 OMA.R_oeis_a299537_R1

-- Use the descent and power-of-four lemmas of PieLord757 from R1.
theorem OMA.solution : OMA.R_oeis_a299537_R1_H3_R1_H2_R1.H1 := by
  classical
  intro m
  rw [a,card_pos]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,hm⟩
    obtain ⟨_,he,_,hp,hq⟩ := mem_filter.mp hm
    change x^2+y^2+z^2+w^2 = m^2 at he
    refine ⟨2*x,2*y,2*z,2*w,by nlinarith,?_,?_⟩
    · rcases hp with h|h
      · left
        rw [← mul_assoc]
        exact pow4_mul h
      · right
        rw [← mul_assoc]
        exact pow4_mul h
    · rw [show 2*(2*x+3*(2*y)) = 4*(x+3*y) by ring]
      exact pow4_mul hq
  · rintro ⟨x,y,z,w,he,hp,hq⟩
    have hf := all_div4 m (2*x) (2*y) (2*z) (2*w) (by nlinarith) hp
      (by rw [show 2*x+3*(2*y) = 2*(x+3*y) by ring]; exact hq)
    obtain ⟨X,hX⟩ : 2 ∣ x := by omega
    obtain ⟨Y,hY⟩ : 2 ∣ y := by omega
    obtain ⟨Z,hZ⟩ : 2 ∣ z := by omega
    obtain ⟨W,hW⟩ : 2 ∣ w := by omega
    subst x y z w
    have hab : X^2+Y^2+Z^2+W^2 = m^2 := by nlinarith
    have hp' : IsPow4 X ∨ IsPow4 Y := by
      rcases hp with h|h
      · left
        have h₁ := (pow4_even h (by omega)).2
        convert h₁ using 1 <;> omega
      · right
        have h₁ := (pow4_even h (by omega)).2
        convert h₁ using 1 <;> omega
    have hq' : IsPow4 (X+3*Y) := by
      have h := (pow4_even hq (by omega)).2
      rwa [show 2*(2*X+3*(2*Y))/4 = X+3*Y by omega] at h
    have go (a b : ℕ) (h : X^2+Y^2+a^2+b^2 = m^2) (hle : a ≤ b) :
        ∃ t : ℕ × ℕ × ℕ × ℕ, t ∈ range (m+1) ×ˢ range (m+1) ×ˢ range (m+1) ×ˢ range (m+1) ∧
          t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = m^2 ∧ t.2.2.1 ≤ t.2.2.2 ∧
          (IsPow4 t.1 ∨ IsPow4 t.2.1) ∧ IsPow4 (t.1+3*t.2.1) := by
      refine ⟨(X,Y,a,b),?_,h,hle,hp',hq'⟩
      simp only [mem_product,mem_range]
      refine ⟨?_,?_,?_,?_⟩ <;> apply Nat.lt_succ_of_le <;> apply le_of_sq_le <;> omega
    simp only [Finset.Nonempty,mem_filter]
    rcases le_total Z W with h|h
    · exact go Z W hab h
    · exact go W Z (by omega) h
