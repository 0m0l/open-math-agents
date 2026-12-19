import OMAReductions.R_mo_136188_R1

-- Credit: @zy32tang
/- The two free generators raised to a common positive power still
   generate a free subgroup, by expansion of reduced words. Choose
   the index of the normal core as that exponent. This would embed
   the free group into a solvable group, although it maps onto S₅. -/

open OMA.S_mo_136188

namespace FreeObstruction

open scoped commutatorElement IsMulCommutative in
theorem poly_solvable {H : Type} [Group H] (h : Polycyclic H) : Group.IsSolvable H := by
  obtain ⟨n, S, htop, hbot, step⟩ := h
  have bound (i : ℕ) (hi : i ≤ n) : derivedSeries H i ≤ S i := by
    induction i with
    | zero => rw [derivedSeries_zero, htop]
    | succ i ih =>
      obtain ⟨_, hn, hc⟩ := step i hi
      have sub := ih (Nat.le_of_succ_le hi)
      rw [derivedSeries_succ]
      refine Subgroup.commutator_le.mpr ?_
      intro x hx y hy
      let a : S i := ⟨x, sub hx⟩
      let b : S i := ⟨y, sub hy⟩
      let q := QuotientGroup.mk' ((S (i + 1)).subgroupOf (S i))
      change ⁅a, b⁆ ∈ (S (i + 1)).subgroupOf (S i)
      apply (QuotientGroup.eq_one_iff _).mp
      change q ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
  exact ⟨n, le_bot_iff.mp ((bound n le_rfl).trans hbot.le)⟩

theorem free_nonsolvable : ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  intro hs
  let gen : Fin 2 → Equiv.Perm (Fin 5) := ![finRotate 5, Equiv.swap 0 (finRotate 5 0)]
  have onto : Function.Surjective (FreeGroup.lift gen) := by
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top]
    unfold gen
    rw [Matrix.range_cons_cons_empty]
    exact Equiv.Perm.closure_cycle_adjacent_swap
      (isCycle_finRotate_of_le (by decide : 2 ≤ 5)) (support_finRotate_of_le (by decide)) 0
  exact Equiv.Perm.not_isSolvable_fin_5 (Group.isSolvable_of_surjective onto)

theorem power_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (FreeGroup.lift (fun i : Fin 2 => (FreeGroup.of i)^n)) := by
  let f := FreeGroup.lift (fun i : Fin 2 => (FreeGroup.of i)^n)
  have letter (a : Fin 2 × Bool) :
      f (FreeGroup.mk [a]) = FreeGroup.mk (List.replicate n a) := by
    have h : f (FreeGroup.mk [a]) = FreeGroup.mk [a] ^ n := by
      rcases a with ⟨i, _ | _⟩
      · change f ((FreeGroup.of i)⁻¹) = ((FreeGroup.of i)⁻¹)^n
        rw [map_inv, inv_pow]
        simp [f]
      · change f (FreeGroup.of i) = (FreeGroup.of i)^n
        exact FreeGroup.lift_apply_of
    rw [h, FreeGroup.pow_mk, List.flatten_replicate_singleton]
  have expand (L : List (Fin 2 × Bool)) :
      f (FreeGroup.mk L) = FreeGroup.mk (L.map (List.replicate n)).flatten := by
    induction L with
    | nil => exact map_one f
    | cons a L ih =>
      rw [show FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L by rfl,
        map_mul, letter, ih, FreeGroup.mul_mk]
      rfl
  have reduced (L : List (Fin 2 × Bool)) (h : FreeGroup.IsReduced L) :
      FreeGroup.IsReduced (L.map (List.replicate n)).flatten := by
    rw [FreeGroup.IsReduced, List.isChain_flatten (by simp [hn.ne'])]
    constructor
    · intro block hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      exact List.isChain_replicate_of_rel n (fun _ => rfl)
    · unfold FreeGroup.IsReduced at h
      refine List.isChain_map_of_isChain (List.replicate n) ?_ h
      intro a b hab x hx y hy
      simp only [List.getLast?_replicate, List.head?_replicate, if_neg hn.ne',
        Option.mem_def, Option.some.injEq] at hx hy
      subst x y
      exact hab
  refine (injective_iff_map_eq_one f).mpr ?_
  intro x hx
  have e := expand x.toWord
  rw [FreeGroup.mk_toWord, hx] at e
  have he := congrArg FreeGroup.toWord e.symm
  rw [FreeGroup.toWord_mk, (reduced x.toWord FreeGroup.isReduced_toWord).reduce_eq,
    FreeGroup.toWord_one] at he
  apply FreeGroup.toWord_eq_nil_iff.mp
  cases h : x.toWord with
  | nil => rfl
  | cons a L => simp [h, hn.ne'] at he

end FreeObstruction

open FreeObstruction

theorem OMA.solution : OMA.R_mo_136188_R1.H2 := by
  intro G _ H hf hp f inj
  let d := H.normalCore.index
  have hd : 0 < d := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore))
  let g : FreeGroup (Fin 2) →* H := FreeGroup.lift fun i =>
    ⟨f (FreeGroup.of i) ^ d, H.normalCore_le (H.normalCore.pow_index_mem _)⟩
  have eq : H.subtype.comp g =
      f.comp (FreeGroup.lift (fun i : Fin 2 => FreeGroup.of i ^ d)) := by
    ext i
    simp [g]
  have faithful : Function.Injective g := by
    have h : Function.Injective (H.subtype.comp g) := by
      rw [eq]
      exact inj.comp (power_injective d hd)
    exact fun a b e => h (congrArg H.subtype e)
  have := poly_solvable hp
  exact free_nonsolvable (Group.isSolvable_of_isSolvable_injective faithful)
