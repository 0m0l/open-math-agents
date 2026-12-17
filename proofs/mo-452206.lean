import OMAStatements.S_mo_452206
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-452206`: Partition sensitivity and two-index generating-polynomial recurrence

1. **Sensitivity of `generalCoeff`:** Increasing `f` by `1` solely at `⟨n, p⟩` leaves all other
   summands unchanged and strictly increases the `p`-summand because the product of factorials of
   the parts of `p` is positive.
2. **Boundary values of `bounded`:** For `L = 0` or `M = 0`, the filtered domain of antitone
   vectors is a singleton (the empty map or the zero vector), yielding `Polynomial.monomial 0 1 = 1`.
3. **Two-index recurrence:** Splitting antitone vectors `u : Fin (L + 1) → Fin (M + 2)` according
   to whether `(u 0).val < M + 1` or `(u 0).val = M + 1` establishes explicit bijections with
   antitone vectors `Fin (L + 1) → Fin (M + 1)` (via `Fin.castSucc`) and `Fin L → Fin (M + 2)`
   (via `Fin.cons (Fin.last (M + 1))`), yielding the recurrence directly via
   `Polynomial.monomial_mul_monomial`.
-/

open OMA.S_mo_452206

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  refine ⟨?_, ?_⟩
  · intro n _ p f
    let g : (Σ m : ℕ, Nat.Partition m) → ℕ :=
      Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1)
    refine ⟨g, fun q hq => Function.update_of_ne hq _ f, ?_⟩
    unfold generalCoeff
    refine Finset.sum_lt_sum ?_ ⟨p, Finset.mem_univ p, ?_⟩
    · intro q _
      by_cases hqp : q = p
      · subst hqp
        simp only [g, Function.update_self]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      · have hne : (⟨n, q⟩ : Σ m : ℕ, Nat.Partition m) ≠ ⟨n, p⟩ := by
          intro h
          apply hqp
          cases h
          rfl
        simp only [g, Function.update_of_ne hne]
        exact le_rfl
    · simp only [g, Function.update_self]
      have hpos : 0 < (p.parts.map Nat.factorial).prod :=
        Multiset.prod_pos fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨k, _, rfl⟩
          exact Nat.factorial_pos k
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
  · intro R _ a
    refine ⟨?_, ?_, ?_⟩
    · intro M
      unfold bounded
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin (M + 1))]
      · simp
      · intro u _ hu
        exact False.elim (hu (funext fun i => i.elim0))
      · intro h
        exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => i.elim0⟩))
    · intro L
      unfold bounded
      rw [Finset.sum_eq_single (fun _ : Fin L => (0 : Fin 1))]
      · simp [partWeight]
      · intro u _ hu
        exact False.elim (hu (funext fun i => Fin.eq_zero (u i)))
      · intro h
        exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ => le_rfl⟩))
    · intro L M
      let S : Finset (Fin (L + 1) → Fin (M + 2)) :=
        (Finset.univ : Finset (Fin (L + 1) → Fin (M + 2))).filter Antitone
      have hsplit : bounded a (L + 1) (M + 1) =
          (∑ u ∈ S.filter (fun u => (u 0).val < M + 1),
            Polynomial.monomial (∑ i, (u i).val) (∏ i, partWeight a i.val (u i).val)) +
          (∑ u ∈ S.filter (fun u => ¬ (u 0).val < M + 1),
            Polynomial.monomial (∑ i, (u i).val) (∏ i, partWeight a i.val (u i).val)) := by
        unfold bounded
        exact (Finset.sum_filter_add_sum_filter_not S (fun u => (u 0).val < M + 1)
          (fun u => Polynomial.monomial (∑ i, (u i).val) (∏ i, partWeight a i.val (u i).val))).symm
      rw [hsplit]
      congr 1
      · symm
        unfold bounded
        refine Finset.sum_nbij (fun v k => (v k).castSucc) ?_ ?_ ?_ ?_
        · intro v hv
          have hant : Antitone v := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i j hij
            exact Fin.castSucc_le_castSucc_iff.mpr (hant hij)
          · exact (v 0).isLt
        · intro v₁ _ v₂ _ heq
          funext k
          have hk := congr_arg Fin.val (congr_fun heq k)
          exact Fin.ext hk
        · intro u hu
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hlt⟩
          have hant : Antitone u := (Finset.mem_filter.mp huS).2
          let v : Fin (L + 1) → Fin (M + 1) :=
            fun k => ⟨(u k).val, lt_of_le_of_lt (hant (Fin.zero_le k)) hlt⟩
          refine ⟨v, ?_, ?_⟩
          · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => hant hij⟩)
          · funext k
            exact Fin.ext rfl
        · intro v _
          rfl
      · symm
        unfold bounded
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun v => Fin.cons (Fin.last (M + 1)) v) ?_ ?_ ?_ ?_
        · intro v hv
          have hant : Antitone v := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i j hij
            induction i using Fin.cases with
            | zero =>
              rw [Fin.cons_zero]
              exact Fin.le_last _
            | succ i' =>
              induction j using Fin.cases with
              | zero =>
                exfalso
                have := Fin.le_iff_val_le_val.mp hij
                simp at this
              | succ j' =>
                rw [Fin.cons_succ, Fin.cons_succ]
                exact hant (Fin.succ_le_succ_iff.mp hij)
          · simp
        · intro v₁ _ v₂ _ heq
          funext k
          have hk := congr_fun heq k.succ
          simpa only [Fin.cons_succ] using hk
        · intro u hu
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huS, hnotlt⟩
          have hant : Antitone u := (Finset.mem_filter.mp huS).2
          have hu0_val : (u 0).val = M + 1 := by
            have hlt2 := (u 0).isLt
            omega
          have hu0 : u 0 = Fin.last (M + 1) := Fin.ext hu0_val
          let v : Fin L → Fin (M + 2) := fun k => u k.succ
          refine ⟨v, ?_, ?_⟩
          · exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i j hij => hant (Fin.succ_le_succ_iff.mpr hij)⟩)
          · funext k
            refine Fin.cases ?_ (fun _ => rfl) k
            dsimp only
            rw [Fin.cons_zero, hu0]
        · intro v _
          rw [Polynomial.monomial_mul_monomial]
          congr 1
          · rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_last]
          · rw [Fin.prod_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Fin.val_last,
              partWeight]
