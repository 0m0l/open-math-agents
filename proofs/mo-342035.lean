import OMAStatements.S_mo_342035
import Mathlib

private lemma grow {G : Type*} [Group G] [Finite G] (S : Finset G)
    (h : 2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set G))) :
    ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ ∧ 2 ^ T.card ≤ Nat.card G := by
  classical
  let A := Subgroup.closure (S : Set G)
  by_cases ha : A = ⊤
  · exact ⟨S, ha, h.trans A.card_le_card_group⟩
  obtain ⟨x, -, hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr ha)
  let T := insert x S
  let B := Subgroup.closure (T : Set G)
  have hxB : x ∈ B := Subgroup.subset_closure (Finset.mem_insert_self x S)
  have hab : A < B := lt_of_le_of_ne (Subgroup.closure_mono (by exact fun y hy => Finset.mem_insert_of_mem hy)) (by intro e; exact hx (e ▸ hxB))
  have hlt : Nat.card A < Nat.card B := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hab)
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hab.le
  have htwo : 2 ≤ k := by by_contra! hn; interval_cases k <;> simp_all
  apply grow T
  have hn : x ∉ S := fun hm => hx (Subgroup.subset_closure hm)
  rw [show T.card = S.card + 1 from Finset.card_insert_of_notMem hn, pow_succ]
  exact (Nat.mul_le_mul h htwo).trans_eq hk.symm
termination_by Nat.card G - Nat.card (Subgroup.closure (S : Set G))
decreasing_by have := B.card_le_card_group; change Nat.card G - Nat.card B < Nat.card G - Nat.card A; omega

theorem OMA.solution : type_of% @OMA.S_mo_342035.main := by
  intro G _ _ H _ _
  obtain ⟨S, hs, hc⟩ := grow (G := G) ∅ (by simp)
  refine ⟨S, Nat.le_log_of_pow_le (by decide) hc, fun f => ⟨fun h => ⟨?_, fun x s _ => h x s⟩, ?_⟩⟩
  · have he := h 1 1
    simpa using (mul_left_cancel (a := f 1) (show f 1 * 1 = f 1 * f 1 by simpa using he)).symm
  · rintro ⟨h1, hh⟩ x y
    have hy : y ∈ Subgroup.closure (S : Set G) := hs.symm ▸ Subgroup.mem_top y
    revert x
    induction hy using Subgroup.closure_induction with
    | mem z hz => exact fun x => hh x z hz
    | one => simp [h1]
    | mul a b _ _ ia ib => intro x; rw [← mul_assoc, ib, ia, ib, mul_assoc]
    | inv a _ ia =>
      intro x
      have hi := ia a⁻¹
      have hi' : f a⁻¹ = (f a)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        simpa [h1] using hi.symm
      rw [hi', eq_mul_inv_iff_mul_eq]
      simpa [mul_assoc] using (ia (x * a⁻¹)).symm
