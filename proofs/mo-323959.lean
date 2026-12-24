import OMAStatements.S_mo_323959

-- Credit: @mjkang-estrella

namespace OMA.P_mo_323959

/-- Candidate cells: a cell `p` of a lower set of size `n` has a box `[0,p]` of size at most `n` below it. -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n) ×ˢ (Finset.range n)).filter
    fun p => (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) ≤ n

/-- Decidable form of being a lower set. -/
def Low (S : Finset (ℕ × ℕ × ℕ)) : Prop := ∀ p ∈ S, ∀ q ∈ Finset.Icc 0 p, q ∈ S

instance (S : Finset (ℕ × ℕ × ℕ)) : Decidable (Low S) := by unfold Low; infer_instance

lemma card_box (p : ℕ × ℕ × ℕ) : (Finset.Icc 0 p).card = (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) := by
  rw [Finset.card_Icc_prod, Finset.card_Icc_prod]
  simp only [Prod.fst_zero, Prod.snd_zero, Nat.card_Icc, Nat.sub_zero]
  ring

lemma key (n : ℕ) (S : Finset (ℕ × ℕ × ℕ)) :
    (IsLowerSet (S : Set (ℕ × ℕ × ℕ)) ∧ S.card = n) ↔ S ∈ ((T n).powersetCard n).filter Low := by
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hL, rfl⟩
    have hbox : ∀ p ∈ S, Finset.Icc 0 p ⊆ S := fun p hp q hq =>
      hL (Finset.mem_Icc.1 hq).2 hp
    refine ⟨⟨fun p hp => ?_, rfl⟩, fun p hp q hq => hbox p hp hq⟩
    have h := Finset.card_le_card (hbox p hp)
    rw [card_box] at h
    obtain ⟨a, b, c⟩ := p
    simp only at h
    have ha : a + 1 ≤ (a + 1) * (b + 1) * (c + 1) := by
      calc a + 1 = (a + 1) * 1 * 1 := by ring
        _ ≤ _ := by gcongr <;> omega
    have hb : b + 1 ≤ (a + 1) * (b + 1) * (c + 1) := by
      calc b + 1 = 1 * (b + 1) * 1 := by ring
        _ ≤ _ := by gcongr <;> omega
    have hc : c + 1 ≤ (a + 1) * (b + 1) * (c + 1) := by
      calc c + 1 = 1 * 1 * (c + 1) := by ring
        _ ≤ _ := by gcongr <;> omega
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩
  · rintro ⟨⟨-, hc⟩, hl⟩
    refine ⟨fun p q hqp hp => ?_, hc⟩
    exact hl p hp q (Finset.mem_Icc.2 ⟨zero_le, hqp⟩)

lemma count (n : ℕ) :
    Nat.card {S : Finset (ℕ × ℕ × ℕ) // IsLowerSet (S : Set (ℕ × ℕ × ℕ)) ∧ S.card = n} =
      (((T n).powersetCard n).filter Low).card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (key n)), Nat.card_eq_fintype_card, Fintype.card_coe]

end OMA.P_mo_323959

open OMA.P_mo_323959 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : type_of% @OMA.S_mo_323959.main := by
  intro n hn
  rw [count]
  interval_cases n <;> decide +revert
