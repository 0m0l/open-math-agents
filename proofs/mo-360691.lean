import OMAStatements.S_mo_360691
import Mathlib

-- Problem: mo-360691
-- Upstream: https://mathoverflow.net/questions/360691
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_360691
namespace OMA.Aux_mo_360691
universe u v
variable {X : Type u} [TopologicalSpace X]

lemma splitClass : IsScissorAdditive (scissorClass (X := X)) := by
  intro A C h
  let B : LocallyClosed X := ⟨A.1 \ C, A.2.inter h.isOpen_compl.isLocallyClosed⟩
  let D : LocallyClosed X := ⟨A.1 ∩ C, A.2.inter h.isLocallyClosed⟩
  have e : QuotientAddGroup.mk' (scissorRel X)
      (FreeAbelianGroup.of A - FreeAbelianGroup.of B - FreeAbelianGroup.of D) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨A,C,h,rfl⟩)
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at e
  exact e

lemma universal {M : Type v} [AddCommGroup M] (μ : LocallyClosed X → M) :
    IsScissorAdditive μ ↔ ∃! φ : GrothendieckScissorGroup X →+ M,
      ∀ A, φ (scissorClass A) = μ A := by
  constructor
  · intro h
    let f := FreeAbelianGroup.lift μ
    have hk : scissorRel X ≤ f.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨A,C,hC,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub, map_sub]
      simp only [f, FreeAbelianGroup.lift_apply_of]
      rw [h A C hC, add_sub_cancel_left, sub_self]
    refine ⟨QuotientAddGroup.lift _ f hk, fun A => FreeAbelianGroup.lift_apply_of μ A, ?_⟩
    intro g hg
    have eg : g.comp (QuotientAddGroup.mk' (scissorRel X)) = f := by
      apply FreeAbelianGroup.lift.symm.injective
      rw [show f = FreeAbelianGroup.lift μ from rfl, Equiv.symm_apply_apply]
      funext A
      exact hg A
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (scissorRel X) x
    exact DFunLike.congr_fun eg y
  · rintro ⟨g,hg,_⟩ A C h
    rw [← hg, ← hg, ← hg, splitClass A C h, map_add]

lemma cancelEnds {n : ℕ} (a b : Fin (n+1) → ℤ) (ha : a 0 = 0)
    (hb : b (Fin.last n) = 0) (h : ∀ i : Fin n, a i.succ = b i.castSucc) :
    ∑ i, a i = ∑ i, b i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc b, ha, hb, zero_add, add_zero]
  exact Finset.sum_congr rfl fun i _ => h i

end OMA.Aux_mo_360691
open OMA.Aux_mo_360691

theorem OMA.solution : type_of% @OMA.S_mo_360691.main := by
  refine ⟨fun _ _ _ _ μ => universal μ, ?_, ?_, ?_, ?_⟩
  · intro X _
    have empty : scissorClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) = 0 := by
      have e := splitClass (⟨∅, isClosed_empty.isLocallyClosed⟩ : LocallyClosed X) ∅ isClosed_empty
      simpa using e.symm
    refine ⟨empty, ?_, ?_⟩
    · intro A B ha hb
      rw [splitClass ⟨A ∪ B, (ha.union hb).isLocallyClosed⟩ B hb,
          splitClass ⟨A, ha.isLocallyClosed⟩ B hb]
      have hd : (A ∪ B) \ B = A \ B := by grind
      have hi : (A ∪ B) ∩ B = B := by grind
      simp only [hd, hi]
      abel
    · intro n Z hz h0 h
      let f := fun i => scissorClass ⟨Z i, (hz i).isLocallyClosed⟩
      have e : f 0 = 0 := by
        exact (congrArg scissorClass (Subtype.ext h0)).trans empty
      have tel : (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) := by
        have t := Fin.sum_univ_succ f
        rw [Fin.sum_univ_castSucc f, e, zero_add] at t
        rw [Finset.sum_sub_distrib, ← t, add_sub_cancel_left]
      refine tel.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      unfold f
      rw [splitClass _ (Z i.castSucc) (hz _)]
      simp only [Set.inter_eq_self_of_subset_right (h i), add_sub_cancel_right]
  · intro X _ _
    apply (universal _).mp
    intro A C _
    rw [add_comm, ← Nat.cast_add]
    exact congrArg Nat.cast (Set.ncard_inter_add_ncard_sdiff_eq_ncard A.1 C).symm
  · intro X Y _ _ _ _ A B
    refine ⟨(A.2.preimage continuous_fst).inter (B.2.preimage continuous_snd), ?_⟩
    rw [← Nat.cast_mul]
    exact congrArg Nat.cast Set.ncard_prod
  · intro K _ n
    cases n with
    | zero =>
      intros
      simp [eulerChar]
    | succ n =>
      intro U X Z _ _ _ _ _ _ _ _ _ α β δ inj sur hab hbd hda
      let a := fun i : Fin (n+1) => (-1 : ℤ)^i.val * Module.finrank K (α i).ker
      let b := fun i : Fin (n+1) => (-1 : ℤ)^i.val *
        ((Module.finrank K (β i).range : ℤ) - Module.finrank K (Z i))
      have ha : a 0 = 0 := by
        have h : (α 0).ker = ⊥ := LinearMap.ker_eq_bot.mpr (inj (Nat.succ_pos n))
        simp [a, h]
      have hb : b (Fin.last n) = 0 := by
        have h : (β (Fin.last n)).range = ⊤ :=
          LinearMap.range_eq_top.mpr (sur (Nat.succ_pos n))
        unfold b
        rw [h, finrank_top, sub_self, mul_zero]
      have step (i : Fin n) : a i.succ = b i.castSucc := by
        have h : i.castSucc.val + 1 < n+1 := Nat.succ_lt_succ i.isLt
        have t := (δ i.castSucc h).finrank_range_add_finrank_ker
        rw [(hbd _ h).linearMap_ker_eq, ← (hda _ h).linearMap_ker_eq] at t
        have e : (Module.finrank K (α i.succ).ker : ℤ) +
            Module.finrank K (β i.castSucc).range = Module.finrank K (Z i.castSucc) := by
          exact_mod_cast t
        unfold a b
        rw [← e, Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
      have total := cancelEnds a b ha hb step
      unfold eulerChar
      apply sub_eq_zero.mp
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Eq.trans (b := ∑ i, (b i - a i)) (Finset.sum_congr rfl ?_) ?_
      · intro i _
        have t := (β i).finrank_range_add_finrank_ker
        rw [(hab i).linearMap_ker_eq] at t
        unfold b a
        rw [← t, ← (α i).finrank_range_add_finrank_ker]
        push_cast
        ring
      · rw [Finset.sum_sub_distrib, total, sub_self]
