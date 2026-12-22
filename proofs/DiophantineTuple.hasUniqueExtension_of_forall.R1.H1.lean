import OMAReductions.R_DiophantineTuple_hasUniqueExtension_of_forall_R1

-- The classical regular extension of a Diophantine triple (Dujella).
-- Its three new squares have roots a*t+r*s, b*s+r*t, and c*r+s*t.
-- Credit: @RGerhardt-Pressmind
open DiophantineTuple

theorem OMA.solution : OMA.R_DiophantineTuple_hasUniqueExtension_of_forall_R1.H1 := by
  intro a b c card h
  have ab : a ≠ b := by
    rintro rfl
    simp at card
    have := Finset.card_insert_le a ({c} : Finset ℕ)
    simp at this
    omega
  have ac : a ≠ c := by
    rintro rfl
    have t : ({a,b,a} : Finset ℕ) = {b,a} := by ext; simp [or_comm]
    rw [t] at card
    have := Finset.card_insert_le b ({a} : Finset ℕ)
    simp at this
    omega
  have bc : b ≠ c := by
    rintro rfl
    have t : ({a,b,b} : Finset ℕ) = {a,b} := by ext; simp
    rw [t] at card
    have := Finset.card_insert_le a ({b} : Finset ℕ)
    simp at this
    omega
  have am : a ∈ ({a,b,c} : Finset ℕ) := by simp
  have bm : b ∈ ({a,b,c} : Finset ℕ) := by simp
  have cm : c ∈ ({a,b,c} : Finset ℕ) := by simp
  have ap := h.1 a am
  have bp := h.1 b bm
  obtain ⟨r, hr⟩ := h.2 a am b bm ab
  obtain ⟨s, hs⟩ := h.2 a am c cm ac
  obtain ⟨t, ht⟩ := h.2 b bm c cm bc
  let d := regularExtension a b c
  have dval : d = a+b+c+2*a*b*c+2*(r*s*t) := by
    unfold d regularExtension
    rw [hr,hs,ht,show r*r*(s*s)*(t*t) = (r*s*t)*(r*s*t) by ring, Nat.sqrt_eq]
  have ltD : max a (max b c) < d := by rw [dval]; omega
  have ad : IsSquare (a*d+1) := by
    refine ⟨a*t+r*s, ?_⟩
    rw [dval]
    linear_combination a*a*ht + (s*s)*hr + (a*b+1)*hs
  have bd : IsSquare (b*d+1) := by
    refine ⟨b*s+r*t, ?_⟩
    rw [dval]
    linear_combination b*b*hs + (t*t)*hr + (a*b+1)*ht
  have cd : IsSquare (c*d+1) := by
    refine ⟨c*r+s*t, ?_⟩
    rw [dval]
    linear_combination c*c*hr + (t*t)*hs + (a*c+1)*ht
  have insertOK : IsIntegralDiophantineTuple (insert d {a,b,c}) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · exact h.1 x hx
    · have cross (x : ℕ) (hx : x ∈ ({a,b,c} : Finset ℕ)) : IsSquare (x*d+1) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ad
        · exact bd
        · exact cd
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx <;>
        rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · simpa [Nat.mul_comm] using cross y hy
      · exact cross x hx
      · exact h.2 x hx y hy hxy
  have sw : ({a,b,c,d} : Finset ℕ) = insert d {a,b,c} := by ext; simp; tauto
  exact ⟨sw ▸ insertOK, ltD⟩
