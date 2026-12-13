import OMAReductions.R_oeis_a254668_R1

-- Credit: @oneski
open Finset OMA.S_oeis_a254668

private def smallCount (n : ℕ) : ℕ :=
  ((range (min (n+1) 12) ×ˢ range (min (n+1) 9) ×ˢ range (min (n+1) 9)).filter
    fun t => t.1 ^ 2 + t.2.1 * (3*t.2.1+1)/2 + t.2.2*(2*t.2.2-1) = n).card

private theorem count_eq (n : ℕ) (hn : n ≤ 125) : a n = smallCount n := by
  unfold a smallCount
  congr 1
  ext ⟨x,y,z⟩
  simp only [mem_filter, mem_product, mem_range, lt_min_iff]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, he⟩
    have bx : x < 12 := by
      by_contra! h
      have := Nat.mul_le_mul h h
      rw [sq] at he
      omega
    have by' : y < 9 := by
      by_contra! h
      have := Nat.mul_le_mul h (show 28 ≤ 3*y+1 by omega)
      omega
    have bz : z < 9 := by
      by_contra! h
      have := Nat.mul_le_mul h (show 17 ≤ 2*z-1 by omega)
      omega
    exact ⟨⟨⟨hx,bx⟩, ⟨hy,by'⟩, hz,bz⟩, he⟩
  · rintro ⟨⟨⟨hx,_⟩, ⟨hy,_⟩, hz,_⟩, he⟩
    exact ⟨⟨hx,hy,hz⟩,he⟩

set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_oeis_a254668_R1.H2 := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with h|h|h|h|h|h|h <;> subst n <;> rw [count_eq _ (by decide)] <;> decide +kernel
