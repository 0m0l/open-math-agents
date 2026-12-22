import OMAReductions.R_Erdos242_erdos_242_R1_H1_R3_H1_R2

-- Step Erdos242.erdos_242.R1.H1.R3.H1.R2.H1: hypothesis H1 of reduction Erdos242.erdos_242.R1.H1.R3.H1.R2
-- Credit: @survexman
-- H1 := ∀ (s : ℕ) [NeZero s] (M Y : ℕ) (L : List ℕ) (T : Set (ZMod s)),     0 < M → L.prod * Y ∣ M →     (∀ d : ℕ, d ∣ M → (d : ZMod s) ∉ T) →     (∀ a ∈ L, ∃ k : ℕ, (a : ZMod s) ^ k ∈ T) →     L.length + (Y.divisors.image (fun d : ℕ => (d : ZMod s))).card ≤       (M.divisors.image (fun d : ℕ => (d : ZMod s))).card

-- Induction on L generalizing Y: for a ∈ L the residue set S of divisors of Y
-- gains a new element a·x in the residues of divisors of a·Y, since otherwise
-- S would contain every power of a, one of which lies in T.

open Finset in
theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R3_H1_R2.H1 := by
  intro s _ M Y L T hM hdiv hT hL
  revert hL
  revert Y
  induction L with
  | nil =>
    intro Y hY _
    simp only [List.prod_nil, one_mul, List.length_nil, zero_add] at hY ⊢
    exact card_le_card (image_subset_image (Nat.divisors_subset_of_dvd hM.ne' hY))
  | cons a L ih =>
    intro Y hY hL
    simp only [List.prod_cons, List.length_cons] at hY ⊢
    have hY' : L.prod * (a * Y) ∣ M := by
      have : L.prod * (a * Y) = a * L.prod * Y := by ring
      rw [this]; exact hY
    have hrec := ih (a * Y) hY' (fun b hb => hL b (List.mem_cons_of_mem a hb))
    have hYM : Y ∣ M := Dvd.dvd.trans (Dvd.intro_left _ rfl) hY
    have hY0 : Y ≠ 0 := by rintro rfl; simp at hYM; omega
    have haY : a * Y ∣ M := Dvd.dvd.trans (Dvd.intro_left L.prod rfl) hY'
    have haY0 : a * Y ≠ 0 := by intro h; rw [h] at haY; simp at haY; omega
    set S := Y.divisors.image (fun d : ℕ => (d : ZMod s)) with hS
    set S' := (a * Y).divisors.image (fun d : ℕ => (d : ZMod s)) with hS'
    have hSM : S ⊆ M.divisors.image (fun d : ℕ => (d : ZMod s)) :=
      image_subset_image (Nat.divisors_subset_of_dvd hM.ne' hYM)
    have hSS' : S ⊆ S' :=
      image_subset_image (Nat.divisors_subset_of_dvd haY0 (Dvd.intro_left _ rfl))
    have hmul : ∀ x ∈ S, (a : ZMod s) * x ∈ S' := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨a * d, ?_, by push_cast; ring⟩
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.mul_dvd_mul_left a hd.1, haY0⟩
    have hnot : ∃ x ∈ S, (a : ZMod s) * x ∉ S := by
      by_contra hcon
      push Not at hcon
      have hpow : ∀ k : ℕ, (a : ZMod s) ^ k ∈ S := by
        intro k
        induction k with
        | zero =>
          refine mem_image.mpr ⟨1, ?_, by simp⟩
          rw [Nat.mem_divisors]; exact ⟨one_dvd _, hY0⟩
        | succ k ihk =>
          rw [pow_succ']
          exact hcon _ ihk
      obtain ⟨k, hk⟩ := hL a (List.mem_cons_self)
      obtain ⟨d, hd, hdk⟩ := mem_image.mp (hSM (hpow k))
      exact hT d (Nat.dvd_of_mem_divisors hd) (hdk ▸ hk)
    obtain ⟨x, hx, hax⟩ := hnot
    have hins : insert ((a : ZMod s) * x) S ⊆ S' := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hmul x hx
      · exact hSS' hz
    have := card_le_card hins
    rw [card_insert_of_notMem hax] at this
    omega
