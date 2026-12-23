import OMAReductions.R_mo_206188_R3

/-!
MO 206188. Translate a nonempty slice into the intersection M ∩ N, then
bound the size of the union. This is the coset count in @HamsaOmar-dev
desk note #2351566, using the index identity in the parent reduction.
-/

open Subgroup OMA.R_mo_206188_R3

theorem OMA.solution : OMA.R_mo_206188_R3.H1 := by
  classical
  intro G _ _ N _ S g hS hsum
  let _ := Fintype.ofFinite N
  let slice (M : Subgroup G) := Finset.univ.filter (fun x : N => g * (x : G) ∈ M)
  have size : ∀ M ∈ S, (slice M).card ≤ Nat.card N / M.index := by
    intro M hM
    rw [Nat.div_eq_of_eq_mul_left
      (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := M))) (supplement_size (hS M hM)).symm]
    rcases (slice M).eq_empty_or_nonempty with hem | ⟨y, hy⟩
    · simp [hem]
    have gt : g * (y : G) ∈ M := (Finset.mem_filter.mp hy).2
    have mem (x : ↥(slice M)) : ((y : G)⁻¹ * (x.val : G)) ∈ M ⊓ N := by
      refine ⟨?_, N.mul_mem (N.inv_mem y.property) x.val.property⟩
      have gx : g * (x.val : G) ∈ M := (Finset.mem_filter.mp x.property).2
      change (y : G)⁻¹ * (x.val : G) ∈ M
      simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using M.mul_mem (M.inv_mem gt) gx
    let f : ↥(slice M) → ↥(M ⊓ N : Subgroup G) :=
      fun x => ⟨(y : G)⁻¹ * (x.val : G), mem x⟩
    have hi : Function.Injective f := by
      intro x z he
      exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val he)))
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f hi
  by_contra! h
  have sub : Finset.univ ⊆ S.biUnion slice := by
    intro x _
    obtain ⟨M, hM, hm⟩ := h x
    exact Finset.mem_biUnion.mpr ⟨M, hM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  have count := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum size))
  exact hsum.not_ge (by simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using count)
