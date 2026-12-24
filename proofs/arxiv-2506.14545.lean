import OMAStatements.S_arxiv_2506_14545
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2506_14545

theorem rep_eq {M G : Type} [CommMonoid M] [CommGroup G] (q : ℕ) (γ : M →* G)
    (p : repBar q γ) : repIsoMap q γ (p.1.1, fun i => p.1.2 i.succ) = p := by
  obtain ⟨⟨m, g⟩, h⟩ := p
  have h' : γ m = ∏ i, g i := h
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change γ m * (∏ i : Fin q, g i.succ)⁻¹ = g 0
    rw [h', Fin.prod_univ_succ, mul_inv_cancel_right]
  · rfl

theorem rot {A : Type} [CommMonoid A] (q : ℕ) (m : Fin (q + 1) → A) :
    ∏ i, cycRot q m i = ∏ i, m i :=
  Equiv.prod_comp (Equiv.addRight (1 : Fin (q + 1))) m

end OMA_Helpers

open OMA.S_arxiv_2506_14545 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_14545.main := by
  refine ⟨?_, ?_⟩
  · intro M G _ _ q γ
    refine ⟨⟨MulEquiv.symm
      { toFun := fun p => (p.1.1, fun i => p.1.2 i.succ)
        invFun := repIsoMap q γ
        left_inv := OMA_Helpers.rep_eq q γ
        right_inv := fun x => rfl
        map_mul' := fun a b => rfl }, fun x => rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro m
      exact ⟨rfl, map_prod γ m Finset.univ⟩
    · intro hγ
      refine ⟨fun a b h => ?_, fun a b h => ?_⟩
      · funext i
        exact hγ (congrFun (congrArg (fun p => p.1.2) h) i)
      · have h2 : a.1.2 = b.1.2 := h
        have ha : γ a.1.1 = ∏ i, a.1.2 i := a.2
        have hb : γ b.1.1 = ∏ i, b.1.2 i := b.2
        exact Subtype.ext (Prod.ext (hγ (by rw [ha, hb, h2])) h2)
    · intro m
      exact OMA_Helpers.rot q m
    · intro p
      rw [OMA_Helpers.rot]
      exact p.2
  · intro q γ
    refine ⟨⟨fun _ => 0, by simp, fun m hm => ?_⟩, ⟨?_⟩, fun j => ?_⟩
    · funext i
      exact (Finset.sum_eq_zero_iff.mp hm) i (Finset.mem_univ i)
    · exact
        { toFun := fun p i => Multiplicative.toAdd (p.1.1.2 i.succ)
          invFun := fun f => ⟨repIsoMap q γ (1, fun i => Multiplicative.ofAdd (f i)), rfl⟩
          left_inv := fun p => by
            apply Subtype.ext
            have h := OMA_Helpers.rep_eq q γ p.1
            rw [p.2] at h
            exact h
          right_inv := fun f => rfl }
    · rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin (q + 1)) j), Nat.card_eq_fintype_card,
        Sym.card_sym_eq_choose, Fintype.card_fin]
      have : q + 1 + j - 1 = j + q := by omega
      rw [this, Nat.choose_symm_add]
