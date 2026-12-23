import OMAStatements.S_mo_218458

open OMA.S_mo_218458
open FirstOrder
open scoped FirstOrder Cardinal

namespace OMA.P_mo_218458

lemma same_empty [Language.empty.Structure ℕ] {A : Set ℕ} (hA : A = ∅)
    (x y : ℕ) : SameTypeOver (L := Language.empty) A x y := by
  subst A
  intro ψ
  classical
  let g : ℕ ≃[Language.empty] ℕ :=
    { toEquiv := Equiv.swap x y
      map_fun' := fun f _ => Empty.elim f
      map_rel' := fun r _ => Empty.elim r }
  have h : (g ∘ (fun a : Option (∅ : Set ℕ) => a.elim x Subtype.val)) =
      (fun a : Option (∅ : Set ℕ) => a.elim y Subtype.val) := by
    funext a
    cases a with
    | none =>
      change Equiv.swap x y x = y
      exact Equiv.swap_apply_left x y
    | some a => exact (a.property : False).elim
  unfold evalAt
  rw [← h]
  exact (Language.StrongHomClass.realize_formula g ψ).symm

lemma empty_realized (M : Type) [Language.empty.Structure M] :
    realized (⊥ : Language.empty.Formula Unit) M = ∅ := by
  ext x
  simp [realized]

lemma condition [Language.empty.Structure ℕ] :
    ChainCondition (⊥ : Language.empty.Formula Unit) (∅ : Finset ℕ) := by
  classical
  intro n chain hdef hzero hlast
  have hcases (i : Fin (n + 1)) : chain i = ∅ ∨ chain i = Set.univ := by
    obtain ⟨ψ, hψ⟩ := hdef i
    by_cases hx : 0 ∈ chain i
    · right
      apply Set.eq_univ_of_forall
      intro y
      rw [hψ] at hx ⊢
      exact (same_empty (by simp) 0 y ψ).mp hx
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      apply hx
      rw [hψ] at hy ⊢
      exact (same_empty (by simp) y 0 ψ).mp hy
  have hstep : ∃ i : Fin n, chain i.castSucc = ∅ ∧ chain i.succ = Set.univ := by
    by_contra h
    have hAll (j : Fin (n + 1)) : chain j = ∅ := by
      induction j using Fin.induction with
      | zero => exact hzero.trans (empty_realized ℕ)
      | succ i ih =>
        rcases hcases i.succ with he | hu
        · exact he
        · exact (h ⟨i, ih, hu⟩).elim
    have hh : (Set.univ : Set ℕ) = ∅ := hlast.symm.trans (hAll (Fin.last n))
    have hm : (0 : ℕ) ∈ (Set.univ : Set ℕ) := Set.mem_univ _
    rw [hh] at hm
    exact hm
  obtain ⟨i, he, hu⟩ := hstep
  refine ⟨i, Set.univ, Set.infinite_univ, ?_, ?_⟩
  · rw [hu]
  · intro x _ y _
    apply same_empty
    simp [he]

end OMA.P_mo_218458

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218458.main) := by
  intro h
  letI : Language.empty.Structure ℕ := Language.emptyStructure
  have hm := h Language.empty ∅ ⊥
    ⟨ℕ, inferInstance, inferInstance, OMA.P_mo_218458.condition⟩
    ℵ₀ ℵ₀ le_rfl le_rfl
  obtain ⟨M, str, _, _, hc⟩ := hm
  letI := str
  rw [OMA.P_mo_218458.empty_realized M, Cardinal.mk_emptyCollection] at hc
  exact Cardinal.aleph0_ne_zero hc.symm
