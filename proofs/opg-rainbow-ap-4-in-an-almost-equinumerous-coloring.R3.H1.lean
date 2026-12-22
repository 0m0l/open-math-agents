import OMAReductions.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R3

-- Step H1 of reductions/opg-rainbow-ap-4-in-an-almost-equinumerous-coloring.R3.lean (reduction by @raineyjanella22-jpg).

/-! Proof of the class-size second-moment step `H1` of the rainbow AP(4) reduction `R3`
(reduction by its PR author). Own argument (proverW46): the four class sizes sum to `p` and each is
`p / 4` or `(p + 3) / 4`; writing `p = 4t + 5` or `p = 4t + 7` leaves 16 size patterns, of which the
sum constraint keeps exactly the admissible ones, where the identity is a polynomial identity in `t`. -/

namespace OMA.W46Rainbow

open OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

theorem w46_sum_ncard {p : ℕ} [NeZero p] (col : ZMod p → Fin 4) :
    ∑ c : Fin 4, Set.ncard {x : ZMod p | col x = c} = p := by
  have hset : ∀ c : Fin 4, Set.ncard {x : ZMod p | col x = c} =
      (Finset.univ.filter fun x : ZMod p => col x = c).card := by
    intro c
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  simp_rw [hset]
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (col x))]
  simp [ZMod.card]

theorem w46_arith (p a b c d : ℕ) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (hs : a + b + c + d = p)
    (ha : a = p / 4 ∨ a = (p + 3) / 4) (hb : b = p / 4 ∨ b = (p + 3) / 4)
    (hc : c = p / 4 ∨ c = (p + 3) / 4) (hd : d = p / 4 ∨ d = (p + 3) / 4) :
    4 * (a * (a - 1) + b * (b - 1) + c * (c - 1) + d * (d - 1)) = (p - 1) * (p - 3) := by
  obtain ⟨t, ht⟩ : ∃ t, p = 4 * t + 5 ∨ p = 4 * t + 7 := ⟨(p - 5) / 4, by omega⟩
  have k2 : t + 2 - 1 = t + 1 := by omega
  rcases ht with rfl | rfl
  · have h1 : (4 * t + 5) / 4 = t + 1 := by omega
    have h2 : (4 * t + 5 + 3) / 4 = t + 2 := by omega
    rw [h1, h2] at ha hb hc hd
    have e1 : 4 * t + 5 - 1 = 4 * t + 4 := by omega
    have e2 : 4 * t + 5 - 3 = 4 * t + 2 := by omega
    rw [e1, e2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;>
      first
        | (exfalso; omega)
        | (simp only [Nat.add_sub_cancel, k2]; ring)
  · have h1 : (4 * t + 7) / 4 = t + 1 := by omega
    have h2 : (4 * t + 7 + 3) / 4 = t + 2 := by omega
    rw [h1, h2] at ha hb hc hd
    have e1 : 4 * t + 7 - 1 = 4 * t + 6 := by omega
    have e2 : 4 * t + 7 - 3 = 4 * t + 4 := by omega
    rw [e1, e2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      rcases hd with rfl | rfl <;>
      first
        | (exfalso; omega)
        | (simp only [Nat.add_sub_cancel, k2]; ring)

end OMA.W46Rainbow

theorem OMA.solution : OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R3.H1 := by
  intro p hp5 hp col hcol
  have : NeZero p := ⟨hp.ne_zero⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hs := OMA.W46Rainbow.w46_sum_ncard (p := p) col
  rw [Fin.sum_univ_four] at hs ⊢
  exact OMA.W46Rainbow.w46_arith p _ _ _ _ hp5 hodd hs (hcol 0) (hcol 1) (hcol 2) (hcol 3)
