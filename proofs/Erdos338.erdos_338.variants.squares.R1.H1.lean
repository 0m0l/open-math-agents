import OMAReductions.R_Erdos338_erdos_338_variants_squares_R1

/-!
# The additive basis order of the squares

First solve by @luciusacarr. Shortened by @faddat from @happycamper's proof.
Lagrange gives the upper bound. For the converse, pad with zeros and
apply the square residue constraint directly to all three summands.
-/
open Multiset Erdos338 Filter

theorem OMA.solution : OMA.R_Erdos338_erdos_338_variants_squares_R1.H1 := by
  change basisOrder (Set.range fun k : ℕ => k ^ 2) = 4
  unfold basisOrder
  refine le_antisymm (iInf₂_le 4 ?_) (le_iInf₂ fun k hk => ?_)
  · refine Eventually.of_forall fun n => ?_
    obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
    refine ⟨{a^2,b^2,c^2,d^2}, ?_, by simp [insert_eq_cons], ?_⟩
    · intro x hx
      simp [insert_eq_cons] at hx
      rcases hx with rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    · simpa [insert_eq_cons, Nat.add_assoc] using h
  · suffices 4 ≤ k by exact_mod_cast this
    obtain ⟨N,h⟩ := eventually_atTop.mp hk
    obtain ⟨S,hs,hc,he⟩ := h (8*N+7) (by omega)
    by_contra! hl
    let T := S + replicate (3-S.card) 0
    have ht : T.card = 3 := by simp only [T, card_add, card_replicate]; omega
    have r (x : ℕ) (hx : x ∈ T) : x%8=0 ∨ x%8=1 ∨ x%8=4 := by
      rcases mem_add.mp hx with h|h
      · obtain ⟨a,rfl⟩ := hs x h
        have f : ∀ i : Fin 8, i.val^2%8=0 ∨ i.val^2%8=1 ∨ i.val^2%8=4 := by decide
        simpa only [← Nat.pow_mod] using f ⟨a%8, by omega⟩
      · simp [eq_of_mem_replicate h]
    have e : T.sum = 8*N+7 := by simpa [T] using he
    obtain ⟨x,y,z,ht⟩ := card_eq_three.mp ht
    simp [ht, insert_eq_cons] at r e
    omega
