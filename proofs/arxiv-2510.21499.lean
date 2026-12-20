import OMAStatements.S_arxiv_2510_21499
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projection

-- ==================== PART 1 ====================
section Part1Section

namespace OMA.S_arxiv_2510_21499.Part1

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have h01 : a.val = 0 ∨ a.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; exact (ZMod.val_eq_zero a).mp h0
  · right; rw [← ZMod.natCast_zmod_val a, h1]; rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp
  · exact zmod2_one_add_one

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · simp
  · simp
  · simp [zmod2_one_add_one]

private lemma signChar_zero : signChar 0 = 1 := rfl

private lemma signChar_one : signChar 1 = -1 := by
  simp [signChar]

private lemma signChar_add (a b : ZMod 2) :
    signChar (a + b) = signChar a * signChar b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [signChar]
  · simp [signChar]
  · simp [signChar]
  · simp [signChar, zmod2_one_add_one]

open scoped Classical

private lemma mem_subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) : A ∈ subFinset E := by
  simp [subFinset]

private lemma mem_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {A : Submodule (ZMod 2) E} (ε : (A : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    ε ∈ dualFinset A := by
  simp [dualFinset]

private lemma mem_memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {M : Submodule (ZMod 2) E} {e : E} : e ∈ memFinset M ↔ e ∈ M := by
  simp [memFinset]

private lemma card_memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : (memFinset M).card = Nat.card M := by
  rw [Nat.card_eq_fintype_card, memFinset, Fintype.card_subtype]

private lemma nat_card_sub_ne_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : (Nat.card M : ℂ) ≠ 0 := by
  have : Nonempty M := ⟨0⟩
  have hpos : 0 < Nat.card M := Nat.card_pos
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x : X) : stab E (e +ᵥ x) = stab E x := by
  ext a
  change a +ᵥ (e +ᵥ x) = e +ᵥ x ↔ a +ᵥ x = x
  rw [← add_vadd, add_comm a e, add_vadd]
  constructor
  · intro h
    have h' := congrArg (fun y => (-e) +ᵥ y) h
    simpa [← add_vadd] using h'
  · intro h
    rw [h]

private lemma exists_dual_apply_eq_one {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (M : Submodule (ZMod 2) E) {u : M} (hu : u ≠ 0) :
    ∃ δ : M →ₗ[ZMod 2] ZMod 2, δ u = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) M
  have hne : b.repr u ≠ 0 := by
    intro h
    apply hu
    apply b.repr.injective
    rw [map_zero]
    exact h
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  have hi1 : b.repr u i = 1 := by
    rcases zmod2_eq_zero_or_one (b.repr u i) with h0 | h1
    · exact False.elim (hi h0)
    · exact h1
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, hi1⟩

private lemma card_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : (dualFinset M).card = Nat.card M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) M
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) M) :=
    Finite.of_injective b b.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) M) := Fintype.ofFinite _
  have h1 : Nat.card (M →ₗ[ZMod 2] ZMod 2) =
      Nat.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) M → ZMod 2) :=
    Nat.card_congr (b.constr (ZMod 2)).symm.toEquiv
  have h2 : Nat.card M =
      Nat.card (Module.Basis.ofVectorSpaceIndex (ZMod 2) M → ZMod 2) :=
    Nat.card_congr b.equivFun.toEquiv
  have hcard : (dualFinset M).card = Nat.card (M →ₗ[ZMod 2] ZMod 2) := by
    have : Finite (M →ₗ[ZMod 2] ZMod 2) :=
      Finite.of_injective (fun f => (f : M → ZMod 2)) DFunLike.coe_injective
    let _ : Fintype (M →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    have heq : dualFinset M = Finset.univ := by
      ext ε
      simp [mem_dualFinset]
    rw [heq, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hcard, h1, ← h2]

private lemma sum_memFinset_signChar {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) (δ : M →ₗ[ZMod 2] ZMod 2) :
    (∑ e ∈ memFinset M, if h : e ∈ M then signChar (δ ⟨e, h⟩) else 0) =
      if δ = 0 then (Nat.card M : ℂ) else 0 := by
  by_cases hδ : δ = 0
  · subst hδ
    rw [if_pos rfl]
    have hcongr :
        (∑ e ∈ memFinset M, if h : e ∈ M then signChar ((0 : M →ₗ[ZMod 2] ZMod 2) ⟨e, h⟩) else 0) =
        ∑ _e ∈ memFinset M, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [mem_memFinset] at he
      rw [dif_pos he]
      simp [signChar_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, card_memFinset]
  · rw [if_neg hδ]
    have hex : ∃ u : M, δ u ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hδ (LinearMap.ext hall)
    obtain ⟨⟨e₀, he₀⟩, hne⟩ := hex
    have h1 : δ ⟨e₀, he₀⟩ = 1 := by
      rcases zmod2_eq_zero_or_one (δ ⟨e₀, he₀⟩) with h0 | h1
      · exact False.elim (hne h0)
      · exact h1
    set S := ∑ e ∈ memFinset M, if h : e ∈ M then signChar (δ ⟨e, h⟩) else 0
    have hneg : S = -S := by
      have hbij :
          S = ∑ e ∈ memFinset M,
            if h : e + e₀ ∈ M then signChar (δ ⟨e + e₀, h⟩) else 0 := by
        symm
        apply Finset.sum_equiv (Equiv.addRight e₀)
        · intro e
          simp only [Equiv.coe_addRight, mem_memFinset]
          exact ⟨fun h => M.add_mem h he₀, fun h => by
            have := M.sub_mem h he₀
            simpa using this⟩
        · intro e _
          rfl
      conv_lhs => rw [hbij]
      change (∑ e ∈ memFinset M, if h : e + e₀ ∈ M then signChar (δ ⟨e + e₀, h⟩) else 0) =
        -(∑ e ∈ memFinset M, if h : e ∈ M then signChar (δ ⟨e, h⟩) else 0)
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e he
      rw [mem_memFinset] at he
      have he' : e + e₀ ∈ M := M.add_mem he he₀
      rw [dif_pos he', dif_pos he]
      have hadd : (⟨e + e₀, he'⟩ : M) = ⟨e, he⟩ + ⟨e₀, he₀⟩ := rfl
      rw [hadd, map_add, h1, signChar_add, signChar_one, mul_neg_one]
    have h2S : S + S = 0 := by
      calc S + S = S + (-S) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel S
    have h2 : (2 : ℂ) * S = 0 := by
      rw [two_mul]
      exact h2S
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma sum_dualFinset_signChar {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) (u : M) :
    (∑ ε ∈ dualFinset M, signChar (ε u)) =
      if u = 0 then (Nat.card M : ℂ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    rw [if_pos rfl]
    have hcongr : (∑ ε ∈ dualFinset M, signChar (ε 0)) = ∑ _ε ∈ dualFinset M, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro ε _
      simp [signChar_zero]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, card_dualFinset]
  · rw [if_neg hu]
    obtain ⟨δ, hδ⟩ := exists_dual_apply_eq_one M hu
    set S := ∑ ε ∈ dualFinset M, signChar (ε u)
    have hneg : S = -S := by
      have hbij : S = ∑ ε ∈ dualFinset M, signChar ((ε + δ) u) := by
        symm
        apply Finset.sum_equiv (Equiv.addRight δ)
        · intro ε
          simp [mem_dualFinset]
        · intro ε _
          rfl
      conv_lhs => rw [hbij]
      change (∑ ε ∈ dualFinset M, signChar ((ε + δ) u)) = -(∑ ε ∈ dualFinset M, signChar (ε u))
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro ε _
      rw [LinearMap.add_apply, hδ, signChar_add, signChar_one, mul_neg_one]
    have h2S : S + S = 0 := by
      calc S + S = S + (-S) := by nth_rw 2 [hneg]
        _ = 0 := add_neg_cancel S
    have h2 : (2 : ℂ) * S = 0 := by
      rw [two_mul]
      exact h2S
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma isFElement_convMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    {f₁ f₂ : FFun E X} (hf₁ : IsFElement f₁) (hf₂ : IsFElement f₂) :
    IsFElement (convMul f₁ f₂) := by
  constructor
  · intro A C x z ε hxz
    unfold convMul
    apply Finset.sum_eq_zero
    intro B _
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro ε₁ _
    apply Finset.sum_eq_zero
    intro ε₂ _
    split_ifs
    · rcases hxz with hx | hz
      · rw [hf₁.1 A B x y ε₁ (Or.inl hx), zero_mul, zero_mul]
      · rw [hf₂.1 B C y z ε₂ (Or.inr hz), mul_zero, zero_mul]
    · rfl
  · intro A C e x z ε
    unfold convMul
    apply Finset.sum_congr rfl
    intro B _
    let σ : X ≃ X :=
      { toFun := fun y => e +ᵥ y
        invFun := fun y => (-e) +ᵥ y
        left_inv := fun y => by simp [← add_vadd]
        right_inv := fun y => by simp [← add_vadd] }
    symm
    apply Finset.sum_equiv σ
    · intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ, Equiv.coe_fn_mk, stab_vadd]
    · intro y _
      apply Finset.sum_congr rfl
      intro ε₁ _
      apply Finset.sum_congr rfl
      intro ε₂ _
      simp only [σ, Equiv.coe_fn_mk]
      rw [hf₁.2 A B e x y ε₁, hf₂.2 B C e y z ε₂]

private lemma isFElement_convOne (E X : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] : IsFElement (convOne E X) := by
  constructor
  · intro A B x y ε hxy
    simp only [convOne]
    rw [if_neg]
    intro ⟨hAB, hx, hxy', _⟩
    subst hAB
    subst hxy'
    rcases hxy with h | h <;> exact h hx
  · intro A B e x y ε
    simp only [convOne]
    have hv : e +ᵥ x = e +ᵥ y ↔ x = y := by
      constructor
      · intro h
        have h' := congrArg (fun z => (-e) +ᵥ z) h
        simpa [← add_vadd] using h'
      · intro h
        rw [h]
    simp only [stab_vadd, hv]

private lemma restAgree_left_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A C : Submodule (ZMod 2) E)
    (ε₂ ε : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    restAgree A A C 0 ε₂ ε ↔ ε₂ = ε := by
  constructor
  · intro h
    ext ⟨e, hA, hC⟩
    have he := h e hA hA hC
    simp only [LinearMap.zero_apply, zero_add] at he
    exact (zmod2_add_eq_zero_iff _ _).mp he
  · rintro rfl e hA _ hC
    simp only [LinearMap.zero_apply, zero_add, zmod2_add_self]

private lemma restAgree_right_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A C : Submodule (ZMod 2) E)
    (ε₁ ε : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    restAgree A C C ε₁ 0 ε ↔ ε₁ = ε := by
  constructor
  · intro h
    ext ⟨e, hA, hC⟩
    have he := h e hA hC hC
    simp only [LinearMap.zero_apply, add_zero] at he
    exact (zmod2_add_eq_zero_iff _ _).mp he
  · rintro rfl e hA hC _
    simp only [LinearMap.zero_apply, add_zero, zmod2_add_self]

private lemma convMul_one_left {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    {f : FFun E X} (hf : IsFElement f) :
    convMul (convOne E X) f = f := by
  funext A C ⟨x, z⟩ ε
  unfold convMul
  rw [Finset.sum_eq_single A]
  · by_cases hx : stab E x = A
    · rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single (0 : (A ⊓ A : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)]
        · rw [Finset.sum_eq_single ε]
          · rw [if_pos ((restAgree_left_zero A C ε ε).mpr rfl)]
            have h1 : convOne E X A A (x, x) 0 = 1 := by
              simp [convOne, hx]
            have hinf : (A ⊓ A ⊓ C : Submodule (ZMod 2) E) = A ⊓ C := by
              simp
            rw [h1, one_mul, hinf, div_self (nat_card_sub_ne_zero (A ⊓ C)), mul_one]
          · intro ε₂ _ hε₂
            rw [if_neg (fun h => hε₂ ((restAgree_left_zero A C ε₂ ε).mp h))]
          · intro habs
            exact False.elim (habs (mem_dualFinset ε))
        · intro ε₁ _ hε₁
          apply Finset.sum_eq_zero
          intro ε₂ _
          have h0 : convOne E X A A (x, x) ε₁ = 0 := by
            simp [convOne, hε₁]
          simp [h0]
        · intro habs
          exact False.elim (habs (mem_dualFinset 0))
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro ε₁ _
        apply Finset.sum_eq_zero
        intro ε₂ _
        have h0 : convOne E X A A (x, y) ε₁ = 0 := by
          unfold convOne
          rw [if_neg]
          intro ⟨_, _, hxy, _⟩
          exact hy hxy.symm
        simp [h0]
      · intro habs
        exact False.elim (habs (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    · rw [hf.1 A C x z ε (Or.inl hx)]
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro ε₁ _
      apply Finset.sum_eq_zero
      intro ε₂ _
      have h0 : convOne E X A A (x, y) ε₁ = 0 := by
        simp [convOne, hx]
      simp [h0]
  · intro B _ hBA
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro ε₁ _
    apply Finset.sum_eq_zero
    intro ε₂ _
    have h0 : convOne E X A B (x, y) ε₁ = 0 := by
      unfold convOne
      rw [if_neg]
      intro ⟨hAB, _, _, _⟩
      exact hBA hAB.symm
    simp [h0]
  · intro habs
    exact False.elim (habs (mem_subFinset A))

private lemma convMul_one_right {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    {f : FFun E X} (hf : IsFElement f) :
    convMul f (convOne E X) = f := by
  funext A C ⟨x, z⟩ ε
  unfold convMul
  rw [Finset.sum_eq_single C]
  · by_cases hz : stab E z = C
    · rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single ε]
        · rw [Finset.sum_eq_single (0 : (C ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)]
          · rw [if_pos ((restAgree_right_zero A C ε ε).mpr rfl)]
            have h1 : convOne E X C C (z, z) 0 = 1 := by
              simp [convOne, hz]
            have hinf : (A ⊓ C ⊓ C : Submodule (ZMod 2) E) = A ⊓ C := by
              rw [inf_assoc, inf_idem]
            rw [h1, mul_one, hinf, div_self (nat_card_sub_ne_zero (A ⊓ C)), mul_one]
          · intro ε₂ _ hε₂
            have h0 : convOne E X C C (z, z) ε₂ = 0 := by
              simp [convOne, hε₂]
            simp [h0]
          · intro habs
            exact False.elim (habs (mem_dualFinset 0))
        · intro ε₁ _ hε₁
          apply Finset.sum_eq_zero
          intro ε₂ _
          by_cases hε₂ : ε₂ = 0
          · subst hε₂
            rw [if_neg (fun h => hε₁ ((restAgree_right_zero A C ε₁ ε).mp h))]
          · have h0 : convOne E X C C (z, z) ε₂ = 0 := by
              simp [convOne, hε₂]
            simp [h0]
        · intro habs
          exact False.elim (habs (mem_dualFinset ε))
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro ε₁ _
        apply Finset.sum_eq_zero
        intro ε₂ _
        have h0 : convOne E X C C (y, z) ε₂ = 0 := by
          unfold convOne
          rw [if_neg]
          intro ⟨_, _, hyz, _⟩
          exact hy hyz
        simp [h0]
      · intro habs
        exact False.elim (habs (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩))
    · rw [hf.1 A C x z ε (Or.inr hz)]
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro ε₁ _
      apply Finset.sum_eq_zero
      intro ε₂ _
      have h0 : convOne E X C C (y, z) ε₂ = 0 := by
        unfold convOne
        rw [if_neg]
        intro ⟨_, hy, hyz, _⟩
        rw [hyz] at hy
        exact hz hy
      simp [h0]
  · intro B _ hBC
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro ε₁ _
    apply Finset.sum_eq_zero
    intro ε₂ _
    have h0 : convOne E X B C (y, z) ε₂ = 0 := by
      simp [convOne, hBC]
    simp [h0]
  · intro habs
    exact False.elim (habs (mem_subFinset C))

private noncomputable def convKernel {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A B C : Submodule (ZMod 2) E)
    (ε₁ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₂ : (B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₃ : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) : ℂ :=
  if restAgree A B C ε₁ ε₂ ε₃ then
    (Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
    (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)
  else 0

private lemma convKernel_eq_charSum {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A B C : Submodule (ZMod 2) E)
    (ε₁ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₂ : (B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₃ : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    convKernel A B C ε₁ ε₂ ε₃ =
      (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)⁻¹ *
        ∑ e ∈ memFinset (A ⊓ B ⊓ C),
          if h : e ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
            signChar (ε₁ ⟨e, h.1.1, h.1.2⟩) *
            signChar (ε₂ ⟨e, h.1.2, h.2⟩) *
            signChar (ε₃ ⟨e, h.1.1, h.2⟩)
          else 0 := by
  let δ : (A ⊓ B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u =>
        ε₁ ⟨u.1, u.2.1.1, u.2.1.2⟩ + ε₂ ⟨u.1, u.2.1.2, u.2.2⟩ + ε₃ ⟨u.1, u.2.1.1, u.2.2⟩
      map_add' := fun u v => by
        have h1 : (⟨(u + v).1, (u + v).2.1.1, (u + v).2.1.2⟩ : (A ⊓ B : Submodule (ZMod 2) E)) =
            ⟨u.1, u.2.1.1, u.2.1.2⟩ + ⟨v.1, v.2.1.1, v.2.1.2⟩ := rfl
        have h2 : (⟨(u + v).1, (u + v).2.1.2, (u + v).2.2⟩ : (B ⊓ C : Submodule (ZMod 2) E)) =
            ⟨u.1, u.2.1.2, u.2.2⟩ + ⟨v.1, v.2.1.2, v.2.2⟩ := rfl
        have h3 : (⟨(u + v).1, (u + v).2.1.1, (u + v).2.2⟩ : (A ⊓ C : Submodule (ZMod 2) E)) =
            ⟨u.1, u.2.1.1, u.2.2⟩ + ⟨v.1, v.2.1.1, v.2.2⟩ := rfl
        rw [h1, h2, h3, map_add, map_add, map_add]
        ring
      map_smul' := fun r u => by
        have h1 : (⟨(r • u).1, (r • u).2.1.1, (r • u).2.1.2⟩ : (A ⊓ B : Submodule (ZMod 2) E)) =
            r • ⟨u.1, u.2.1.1, u.2.1.2⟩ := rfl
        have h2 : (⟨(r • u).1, (r • u).2.1.2, (r • u).2.2⟩ : (B ⊓ C : Submodule (ZMod 2) E)) =
            r • ⟨u.1, u.2.1.2, u.2.2⟩ := rfl
        have h3 : (⟨(r • u).1, (r • u).2.1.1, (r • u).2.2⟩ : (A ⊓ C : Submodule (ZMod 2) E)) =
            r • ⟨u.1, u.2.1.1, u.2.2⟩ := rfl
        rw [h1, h2, h3, map_smul, map_smul, map_smul, RingHom.id_apply, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring }
  have hrest : restAgree A B C ε₁ ε₂ ε₃ ↔ δ = 0 := by
    constructor
    · intro h
      ext ⟨e, ⟨hA, hB⟩, hC⟩
      exact h e hA hB hC
    · intro h e hA hB hC
      exact congrArg (fun f => f ⟨e, ⟨hA, hB⟩, hC⟩) h
  have hsum := sum_memFinset_signChar (A ⊓ B ⊓ C) δ
  have hcongr :
      (∑ e ∈ memFinset (A ⊓ B ⊓ C),
        if h : e ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
          signChar (ε₁ ⟨e, h.1.1, h.1.2⟩) *
          signChar (ε₂ ⟨e, h.1.2, h.2⟩) *
          signChar (ε₃ ⟨e, h.1.1, h.2⟩)
        else 0) =
      ∑ e ∈ memFinset (A ⊓ B ⊓ C),
        if h : e ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then signChar (δ ⟨e, h⟩) else 0 := by
    apply Finset.sum_congr rfl
    intro e _
    split_ifs with h
    · change _ = signChar (ε₁ ⟨e, h.1.1, h.1.2⟩ + ε₂ ⟨e, h.1.2, h.2⟩ + ε₃ ⟨e, h.1.1, h.2⟩)
      rw [signChar_add, signChar_add]
    · rfl
  rw [hcongr, hsum, convKernel, hrest]
  split_ifs
  · rw [div_eq_inv_mul]
  · rw [mul_zero]

private lemma convKernel_assoc_lhs {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A B C D : Submodule (ZMod 2) E)
    (ε₁ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₂ : (B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₃ : (C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε : (A ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
      convKernel A B C ε₁ ε₂ ε₁₂ * convKernel A C D ε₁₂ ε₃ ε) =
    (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
      ∑ e ∈ memFinset (A ⊓ B ⊓ C ⊓ D),
        if h : e ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
          signChar (ε₁ ⟨e, h.1.1.1, h.1.1.2⟩) *
          signChar (ε₂ ⟨e, h.1.1.2, h.1.2⟩) *
          signChar (ε₃ ⟨e, h.1.2, h.2⟩) *
          signChar (ε ⟨e, h.1.1.1, h.2⟩)
        else 0 := by
  simp_rw [convKernel_eq_charSum]
  have h1 :
      (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
        ((Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          ∑ e₁ ∈ memFinset (A ⊓ B ⊓ C),
            if h₁ : e₁ ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
              signChar (ε₁ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
              signChar (ε₂ ⟨e₁, h₁.1.2, h₁.2⟩) *
              signChar (ε₁₂ ⟨e₁, h₁.1.1, h₁.2⟩)
            else 0) *
        ((Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          ∑ e₂ ∈ memFinset (A ⊓ C ⊓ D),
            if h₂ : e₂ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) then
              signChar (ε₁₂ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
              signChar (ε₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
              signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩)
            else 0)) =
      (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
      (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)⁻¹ *
        ∑ e₁ ∈ memFinset (A ⊓ B ⊓ C), ∑ e₂ ∈ memFinset (A ⊓ C ⊓ D),
          if h₁ : e₁ ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
            if h₂ : e₂ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) then
              signChar (ε₁ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
              signChar (ε₂ ⟨e₁, h₁.1.2, h₁.2⟩) *
              signChar (ε₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
              signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
              (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                signChar (ε₁₂ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.1, h₂.1.2⟩)))
            else 0
          else 0 := by
    have hfactor :
        ∀ ε₁₂ ∈ dualFinset (A ⊓ C),
          ((Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)⁻¹ *
            ∑ e₁ ∈ memFinset (A ⊓ B ⊓ C),
              if h₁ : e₁ ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
                signChar (ε₁ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
                signChar (ε₂ ⟨e₁, h₁.1.2, h₁.2⟩) *
                signChar (ε₁₂ ⟨e₁, h₁.1.1, h₁.2⟩)
              else 0) *
          ((Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
            ∑ e₂ ∈ memFinset (A ⊓ C ⊓ D),
              if h₂ : e₂ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) then
                signChar (ε₁₂ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
                signChar (ε₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
                signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩)
              else 0) =
          (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)⁻¹ *
            ∑ e₁ ∈ memFinset (A ⊓ B ⊓ C), ∑ e₂ ∈ memFinset (A ⊓ C ⊓ D),
              if h₁ : e₁ ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
                if h₂ : e₂ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) then
                  signChar (ε₁ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
                  signChar (ε₂ ⟨e₁, h₁.1.2, h₁.2⟩) *
                  signChar (ε₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
                  signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
                  signChar (ε₁₂ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.1, h₂.1.2⟩))
                else 0
              else 0 := by
      intro ε₁₂ _
      rw [show ∀ (a b c d : ℂ), (a * b) * (c * d) = (c * a) * (b * d) by intros; ring]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e₂ _
      split_ifs with h₁ h₂
      · rw [map_add, signChar_add]
        ring
      · ring
      · ring
      · ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e₂ _
    split_ifs with h₁ h₂
    · rw [← Finset.mul_sum]
    · simp
    · simp
  rw [h1, mul_assoc]
  congr 1
  have h2 :
      (∑ e₁ ∈ memFinset (A ⊓ B ⊓ C), ∑ e₂ ∈ memFinset (A ⊓ C ⊓ D),
        if h₁ : e₁ ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
          if h₂ : e₂ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) then
            signChar (ε₁ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
            signChar (ε₂ ⟨e₁, h₁.1.2, h₁.2⟩) *
            signChar (ε₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
            signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
            (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
              signChar (ε₁₂ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.1, h₂.1.2⟩)))
          else 0
        else 0) =
      (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ) *
        ∑ e ∈ memFinset (A ⊓ B ⊓ C ⊓ D),
          if h : e ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
            signChar (ε₁ ⟨e, h.1.1.1, h.1.1.2⟩) *
            signChar (ε₂ ⟨e, h.1.1.2, h.1.2⟩) *
            signChar (ε₃ ⟨e, h.1.2, h.2⟩) *
            signChar (ε ⟨e, h.1.1.1, h.2⟩)
          else 0 := by
    have hinner :
        ∀ e₁ ∈ memFinset (A ⊓ B ⊓ C),
          (∑ e₂ ∈ memFinset (A ⊓ C ⊓ D),
            if h₁ : e₁ ∈ (A ⊓ B ⊓ C : Submodule (ZMod 2) E) then
              if h₂ : e₂ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) then
                signChar (ε₁ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
                signChar (ε₂ ⟨e₁, h₁.1.2, h₁.2⟩) *
                signChar (ε₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
                signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
                (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                  signChar (ε₁₂ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.1, h₂.1.2⟩)))
              else 0
            else 0) =
          if h : e₁ ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
            (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ) *
              (signChar (ε₁ ⟨e₁, h.1.1.1, h.1.1.2⟩) *
               signChar (ε₂ ⟨e₁, h.1.1.2, h.1.2⟩) *
               signChar (ε₃ ⟨e₁, h.1.2, h.2⟩) *
               signChar (ε ⟨e₁, h.1.1.1, h.2⟩))
          else 0 := by
      intro e₁ he₁
      rw [mem_memFinset] at he₁
      have heq_zero :
          ∀ (u v : (A ⊓ C : Submodule (ZMod 2) E)), u + v = 0 ↔ u.1 = v.1 := by
        intro u v
        constructor
        · intro huv
          have hadd : u.1 + v.1 = 0 := congrArg Subtype.val huv
          have hv2 : v.1 + v.1 = 0 := by
            have h11 : ((1 : ZMod 2) + (1 : ZMod 2)) • v.1 = 0 := by
              rw [zmod2_add_self, zero_smul]
            rwa [add_smul, one_smul] at h11
          calc u.1 = u.1 + (v.1 + v.1) := by rw [hv2, add_zero]
            _ = (u.1 + v.1) + v.1 := by rw [add_assoc]
            _ = v.1 := by rw [hadd, zero_add]
        · intro huv
          apply Subtype.ext
          change u.1 + v.1 = 0
          rw [huv]
          have h11 : ((1 : ZMod 2) + (1 : ZMod 2)) • v.1 = 0 := by
            rw [zmod2_add_self, zero_smul]
          rwa [add_smul, one_smul] at h11
      by_cases hD : e₁ ∈ D
      · have hfull : e₁ ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) := ⟨he₁, hD⟩
        have hACD : e₁ ∈ (A ⊓ C ⊓ D : Submodule (ZMod 2) E) := ⟨⟨he₁.1.1, he₁.2⟩, hD⟩
        rw [dif_pos hfull, Finset.sum_eq_single e₁]
        · rw [dif_pos he₁, dif_pos hACD, sum_dualFinset_signChar]
          have hz : (⟨e₁, he₁.1.1, he₁.2⟩ + ⟨e₁, hACD.1.1, hACD.1.2⟩ :
              (A ⊓ C : Submodule (ZMod 2) E)) = 0 := (heq_zero _ _).mpr rfl
          rw [if_pos hz]
          ring
        · intro e₂ he₂ hne
          rw [mem_memFinset] at he₂
          rw [dif_pos he₁, dif_pos he₂, sum_dualFinset_signChar]
          have hnz : (⟨e₁, he₁.1.1, he₁.2⟩ + ⟨e₂, he₂.1.1, he₂.1.2⟩ :
              (A ⊓ C : Submodule (ZMod 2) E)) ≠ 0 := by
            intro hz
            exact hne ((heq_zero _ _).mp hz).symm
          rw [if_neg hnz, mul_zero]
        · intro habs
          exact False.elim (habs (mem_memFinset.mpr hACD))
      · have hnot : e₁ ∉ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) := fun h => hD h.2
        rw [dif_neg hnot]
        apply Finset.sum_eq_zero
        intro e₂ he₂
        rw [mem_memFinset] at he₂
        rw [dif_pos he₁, dif_pos he₂, sum_dualFinset_signChar]
        have hnz : (⟨e₁, he₁.1.1, he₁.2⟩ + ⟨e₂, he₂.1.1, he₂.1.2⟩ :
            (A ⊓ C : Submodule (ZMod 2) E)) ≠ 0 := by
          intro hz
          have heq : e₁ = e₂ := (heq_zero _ _).mp hz
          exact hD (heq ▸ he₂.2)
        rw [if_neg hnz, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    have hsub : memFinset (A ⊓ B ⊓ C ⊓ D) ⊆ memFinset (A ⊓ B ⊓ C) := by
      intro e he
      rw [mem_memFinset] at he ⊢
      exact he.1
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro e he
      rw [mem_memFinset] at he
      rw [dif_pos he, dif_pos he]
    · intro e _ hnot
      rw [mem_memFinset] at hnot
      rw [dif_neg hnot]
  rw [h2, ← mul_assoc, inv_mul_cancel₀ (nat_card_sub_ne_zero (A ⊓ C)), one_mul]

private lemma convKernel_assoc_rhs {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A B C D : Submodule (ZMod 2) E)
    (ε₁ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₂ : (B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₃ : (C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε : (A ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    (∑ ε₂₃ ∈ dualFinset (B ⊓ D),
      convKernel B C D ε₂ ε₃ ε₂₃ * convKernel A B D ε₁ ε₂₃ ε) =
    (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
      ∑ e ∈ memFinset (A ⊓ B ⊓ C ⊓ D),
        if h : e ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
          signChar (ε₁ ⟨e, h.1.1.1, h.1.1.2⟩) *
          signChar (ε₂ ⟨e, h.1.1.2, h.1.2⟩) *
          signChar (ε₃ ⟨e, h.1.2, h.2⟩) *
          signChar (ε ⟨e, h.1.1.1, h.2⟩)
        else 0 := by
  simp_rw [convKernel_eq_charSum]
  have h1 :
      (∑ ε₂₃ ∈ dualFinset (B ⊓ D),
        ((Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          ∑ e₁ ∈ memFinset (B ⊓ C ⊓ D),
            if h₁ : e₁ ∈ (B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
              signChar (ε₂ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
              signChar (ε₃ ⟨e₁, h₁.1.2, h₁.2⟩) *
              signChar (ε₂₃ ⟨e₁, h₁.1.1, h₁.2⟩)
            else 0) *
        ((Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          ∑ e₂ ∈ memFinset (A ⊓ B ⊓ D),
            if h₂ : e₂ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) then
              signChar (ε₁ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
              signChar (ε₂₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
              signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩)
            else 0)) =
      (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
      (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
        ∑ e₁ ∈ memFinset (B ⊓ C ⊓ D), ∑ e₂ ∈ memFinset (A ⊓ B ⊓ D),
          if h₁ : e₁ ∈ (B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
            if h₂ : e₂ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) then
              signChar (ε₁ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
              signChar (ε₂ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
              signChar (ε₃ ⟨e₁, h₁.1.2, h₁.2⟩) *
              signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
              (∑ ε₂₃ ∈ dualFinset (B ⊓ D),
                signChar (ε₂₃ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.2, h₂.2⟩)))
            else 0
          else 0 := by
    have hfactor :
        ∀ ε₂₃ ∈ dualFinset (B ⊓ D),
          ((Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
            ∑ e₁ ∈ memFinset (B ⊓ C ⊓ D),
              if h₁ : e₁ ∈ (B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
                signChar (ε₂ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
                signChar (ε₃ ⟨e₁, h₁.1.2, h₁.2⟩) *
                signChar (ε₂₃ ⟨e₁, h₁.1.1, h₁.2⟩)
              else 0) *
          ((Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
            ∑ e₂ ∈ memFinset (A ⊓ B ⊓ D),
              if h₂ : e₂ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) then
                signChar (ε₁ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
                signChar (ε₂₃ ⟨e₂, h₂.1.2, h₂.2⟩) *
                signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩)
              else 0) =
          (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ)⁻¹ *
            ∑ e₁ ∈ memFinset (B ⊓ C ⊓ D), ∑ e₂ ∈ memFinset (A ⊓ B ⊓ D),
              if h₁ : e₁ ∈ (B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
                if h₂ : e₂ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) then
                  signChar (ε₁ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
                  signChar (ε₂ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
                  signChar (ε₃ ⟨e₁, h₁.1.2, h₁.2⟩) *
                  signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
                  signChar (ε₂₃ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.2, h₂.2⟩))
                else 0
              else 0 := by
      intro ε₂₃ _
      rw [show ∀ (a b c d : ℂ), (a * b) * (c * d) = (c * a) * (b * d) by intros; ring]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e₂ _
      split_ifs with h₁ h₂
      · rw [map_add, signChar_add]
        ring
      · ring
      · ring
      · ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e₂ _
    split_ifs with h₁ h₂
    · rw [← Finset.mul_sum]
    · simp
    · simp
  rw [h1, mul_assoc]
  congr 1
  have h2 :
      (∑ e₁ ∈ memFinset (B ⊓ C ⊓ D), ∑ e₂ ∈ memFinset (A ⊓ B ⊓ D),
        if h₁ : e₁ ∈ (B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
          if h₂ : e₂ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) then
            signChar (ε₁ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
            signChar (ε₂ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
            signChar (ε₃ ⟨e₁, h₁.1.2, h₁.2⟩) *
            signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
            (∑ ε₂₃ ∈ dualFinset (B ⊓ D),
              signChar (ε₂₃ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.2, h₂.2⟩)))
          else 0
        else 0) =
      (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) *
        ∑ e ∈ memFinset (A ⊓ B ⊓ C ⊓ D),
          if h : e ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
            signChar (ε₁ ⟨e, h.1.1.1, h.1.1.2⟩) *
            signChar (ε₂ ⟨e, h.1.1.2, h.1.2⟩) *
            signChar (ε₃ ⟨e, h.1.2, h.2⟩) *
            signChar (ε ⟨e, h.1.1.1, h.2⟩)
          else 0 := by
    have hinner :
        ∀ e₁ ∈ memFinset (B ⊓ C ⊓ D),
          (∑ e₂ ∈ memFinset (A ⊓ B ⊓ D),
            if h₁ : e₁ ∈ (B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
              if h₂ : e₂ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) then
                signChar (ε₁ ⟨e₂, h₂.1.1, h₂.1.2⟩) *
                signChar (ε₂ ⟨e₁, h₁.1.1, h₁.1.2⟩) *
                signChar (ε₃ ⟨e₁, h₁.1.2, h₁.2⟩) *
                signChar (ε ⟨e₂, h₂.1.1, h₂.2⟩) *
                (∑ ε₂₃ ∈ dualFinset (B ⊓ D),
                  signChar (ε₂₃ (⟨e₁, h₁.1.1, h₁.2⟩ + ⟨e₂, h₂.1.2, h₂.2⟩)))
              else 0
            else 0) =
          if h : e₁ ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) then
            (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) *
              (signChar (ε₁ ⟨e₁, h.1.1.1, h.1.1.2⟩) *
               signChar (ε₂ ⟨e₁, h.1.1.2, h.1.2⟩) *
               signChar (ε₃ ⟨e₁, h.1.2, h.2⟩) *
               signChar (ε ⟨e₁, h.1.1.1, h.2⟩))
          else 0 := by
      intro e₁ he₁
      rw [mem_memFinset] at he₁
      have heq_zero :
          ∀ (u v : (B ⊓ D : Submodule (ZMod 2) E)), u + v = 0 ↔ u.1 = v.1 := by
        intro u v
        constructor
        · intro huv
          have hadd : u.1 + v.1 = 0 := congrArg Subtype.val huv
          have hv2 : v.1 + v.1 = 0 := by
            have h11 : ((1 : ZMod 2) + (1 : ZMod 2)) • v.1 = 0 := by
              rw [zmod2_add_self, zero_smul]
            rwa [add_smul, one_smul] at h11
          calc u.1 = u.1 + (v.1 + v.1) := by rw [hv2, add_zero]
            _ = (u.1 + v.1) + v.1 := by rw [add_assoc]
            _ = v.1 := by rw [hadd, zero_add]
        · intro huv
          apply Subtype.ext
          change u.1 + v.1 = 0
          rw [huv]
          have h11 : ((1 : ZMod 2) + (1 : ZMod 2)) • v.1 = 0 := by
            rw [zmod2_add_self, zero_smul]
          rwa [add_smul, one_smul] at h11
      by_cases hA : e₁ ∈ A
      · have hfull : e₁ ∈ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) :=
          ⟨⟨⟨hA, he₁.1.1⟩, he₁.1.2⟩, he₁.2⟩
        have hABD : e₁ ∈ (A ⊓ B ⊓ D : Submodule (ZMod 2) E) := ⟨⟨hA, he₁.1.1⟩, he₁.2⟩
        rw [dif_pos hfull, Finset.sum_eq_single e₁]
        · rw [dif_pos he₁, dif_pos hABD, sum_dualFinset_signChar]
          have hz : (⟨e₁, he₁.1.1, he₁.2⟩ + ⟨e₁, hABD.1.2, hABD.2⟩ :
              (B ⊓ D : Submodule (ZMod 2) E)) = 0 := (heq_zero _ _).mpr rfl
          rw [if_pos hz]
          ring
        · intro e₂ he₂ hne
          rw [mem_memFinset] at he₂
          rw [dif_pos he₁, dif_pos he₂, sum_dualFinset_signChar]
          have hnz : (⟨e₁, he₁.1.1, he₁.2⟩ + ⟨e₂, he₂.1.2, he₂.2⟩ :
              (B ⊓ D : Submodule (ZMod 2) E)) ≠ 0 := by
            intro hz
            exact hne ((heq_zero _ _).mp hz).symm
          rw [if_neg hnz, mul_zero]
        · intro habs
          exact False.elim (habs (mem_memFinset.mpr hABD))
      · have hnot : e₁ ∉ (A ⊓ B ⊓ C ⊓ D : Submodule (ZMod 2) E) := fun h => hA h.1.1.1
        rw [dif_neg hnot]
        apply Finset.sum_eq_zero
        intro e₂ he₂
        rw [mem_memFinset] at he₂
        rw [dif_pos he₁, dif_pos he₂, sum_dualFinset_signChar]
        have hnz : (⟨e₁, he₁.1.1, he₁.2⟩ + ⟨e₂, he₂.1.2, he₂.2⟩ :
            (B ⊓ D : Submodule (ZMod 2) E)) ≠ 0 := by
          intro hz
          have heq : e₁ = e₂ := (heq_zero _ _).mp hz
          exact hA (heq ▸ he₂.1.1)
        rw [if_neg hnz, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    have hsub : memFinset (A ⊓ B ⊓ C ⊓ D) ⊆ memFinset (B ⊓ C ⊓ D) := by
      intro e he
      rw [mem_memFinset] at he ⊢
      exact ⟨⟨he.1.1.2, he.1.2⟩, he.2⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro e he
      rw [mem_memFinset] at he
      rw [dif_pos he, dif_pos he]
    · intro e _ hnot
      rw [mem_memFinset] at hnot
      rw [dif_neg hnot]
  rw [h2, ← mul_assoc, inv_mul_cancel₀ (nat_card_sub_ne_zero (B ⊓ D)), one_mul]

private lemma convMul_eq_kernel_sum {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (f₁ f₂ : FFun E X) (A C : Submodule (ZMod 2) E) (p : X × X)
    (ε : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    convMul f₁ f₂ A C p ε =
      ∑ B ∈ subFinset E,
        ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
          ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
            f₁ A B (p.1, y) ε₁ * f₂ B C (y, p.2) ε₂ * convKernel A B C ε₁ ε₂ ε := by
  unfold convMul convKernel
  apply Finset.sum_congr rfl; intro B _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro ε₁ _
  apply Finset.sum_congr rfl; intro ε₂ _
  split_ifs <;> ring

private lemma convMul_assoc {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (f₁ f₂ f₃ : FFun E X) :
    convMul (convMul f₁ f₂) f₃ = convMul f₁ (convMul f₂ f₃) := by
  funext A D ⟨x, u⟩ ε
  have hL :
      convMul (convMul f₁ f₂) f₃ A D (x, u) ε =
      ∑ B ∈ subFinset E,
        ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
          ∑ C ∈ subFinset E,
            ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
              ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                    convKernel A B C ε₁ ε₂ ε₁₂ * convKernel A C D ε₁₂ ε₃ ε) := by
    rw [convMul_eq_kernel_sum]
    simp_rw [convMul_eq_kernel_sum, Finset.sum_mul]
    have hstep1 :
        ∀ (C : Submodule (ZMod 2) E) (z : X),
          (∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
            ∑ B ∈ subFinset E, ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
              ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
                f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                  f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε) =
          ∑ B ∈ subFinset E, ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
              f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                  convKernel A B C ε₁ ε₂ ε₁₂ * convKernel A C D ε₁₂ ε₃ ε) := by
      intro C z
      calc
        _ = ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ B ∈ subFinset E, ∑ ε₃ ∈ dualFinset (C ⊓ D),
              ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
                ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
                  f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                    f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := by
          apply Finset.sum_congr rfl; intro ε₁₂ _
          exact Finset.sum_comm
        _ = ∑ B ∈ subFinset E, ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
              ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
                ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
                  f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                    f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := Finset.sum_comm
        _ = ∑ B ∈ subFinset E, ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
              ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
                  f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                    f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := by
          apply Finset.sum_congr rfl; intro B _
          calc
            _ = ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
                  ∑ ε₃ ∈ dualFinset (C ⊓ D),
                    ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
                      f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                        f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := by
              apply Finset.sum_congr rfl; intro ε₁₂ _
              exact Finset.sum_comm
            _ = _ := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl; intro B _
          apply Finset.sum_congr rfl; intro y _
          calc
            _ = ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                  ∑ ε₂ ∈ dualFinset (B ⊓ C),
                    f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                      f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := by
              apply Finset.sum_congr rfl; intro ε₁₂ _
              exact Finset.sum_comm
            _ = ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                  ∑ ε₂ ∈ dualFinset (B ⊓ C),
                    f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                      f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := Finset.sum_comm
            _ = ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                  ∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                    f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                      f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := by
              apply Finset.sum_congr rfl; intro ε₁ _
              calc
                _ = ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                      f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                        f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := by
                  apply Finset.sum_congr rfl; intro ε₁₂ _
                  exact Finset.sum_comm
                _ = ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₁₂ ∈ dualFinset (A ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                      f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * convKernel A B C ε₁ ε₂ ε₁₂ *
                        f₃ C D (z, u) ε₃ * convKernel A C D ε₁₂ ε₃ ε := Finset.sum_comm
                _ = _ := by
                  apply Finset.sum_congr rfl; intro ε₂ _
                  exact Finset.sum_comm
            _ = _ := by
              apply Finset.sum_congr rfl; intro ε₁ _
              apply Finset.sum_congr rfl; intro ε₂ _
              apply Finset.sum_congr rfl; intro ε₃ _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro ε₁₂ _
              ring
    simp_rw [hstep1]
    calc
      _ = ∑ C ∈ subFinset E, ∑ B ∈ subFinset E,
            ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
              ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
                ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                  f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                    (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                      convKernel A B C ε₁ ε₂ ε₁₂ * convKernel A C D ε₁₂ ε₃ ε) := by
        apply Finset.sum_congr rfl; intro C _
        exact Finset.sum_comm
      _ = ∑ B ∈ subFinset E, ∑ C ∈ subFinset E,
            ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
              ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
                ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                  f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                    (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                      convKernel A B C ε₁ ε₂ ε₁₂ * convKernel A C D ε₁₂ ε₃ ε) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro B _
        calc
          _ = ∑ C ∈ subFinset E,
                ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
                  ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
                    ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                      f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                        (∑ ε₁₂ ∈ dualFinset (A ⊓ C),
                          convKernel A B C ε₁ ε₂ ε₁₂ * convKernel A C D ε₁₂ ε₃ ε) := by
            apply Finset.sum_congr rfl; intro C _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
  have hR :
      convMul f₁ (convMul f₂ f₃) A D (x, u) ε =
      ∑ B ∈ subFinset E,
        ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
          ∑ C ∈ subFinset E,
            ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
              ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  (∑ ε₂₃ ∈ dualFinset (B ⊓ D),
                    convKernel B C D ε₂ ε₃ ε₂₃ * convKernel A B D ε₁ ε₂₃ ε) := by
    rw [convMul_eq_kernel_sum]
    simp_rw [convMul_eq_kernel_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro B _
    apply Finset.sum_congr rfl; intro y _
    calc
      _ = ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ C ∈ subFinset E, ∑ ε₂₃ ∈ dualFinset (B ⊓ D),
            ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
              ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                f₁ A B (x, y) ε₁ * (f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  convKernel B C D ε₂ ε₃ ε₂₃) * convKernel A B D ε₁ ε₂₃ ε := by
        apply Finset.sum_congr rfl; intro ε₁ _
        exact Finset.sum_comm
      _ = ∑ C ∈ subFinset E, ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂₃ ∈ dualFinset (B ⊓ D),
            ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
              ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                f₁ A B (x, y) ε₁ * (f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  convKernel B C D ε₂ ε₃ ε₂₃) * convKernel A B D ε₁ ε₂₃ ε := Finset.sum_comm
      _ = ∑ C ∈ subFinset E, ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
            ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂₃ ∈ dualFinset (B ⊓ D),
              ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                f₁ A B (x, y) ε₁ * (f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  convKernel B C D ε₂ ε₃ ε₂₃) * convKernel A B D ε₁ ε₂₃ ε := by
        apply Finset.sum_congr rfl; intro C _
        calc
          _ = ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ z ∈ Finset.univ.filter (fun z : X => stab E z = C),
                ∑ ε₂₃ ∈ dualFinset (B ⊓ D),
                  ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                    f₁ A B (x, y) ε₁ * (f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                      convKernel B C D ε₂ ε₃ ε₂₃) * convKernel A B D ε₁ ε₂₃ ε := by
            apply Finset.sum_congr rfl; intro ε₁ _
            exact Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl; intro C _
        apply Finset.sum_congr rfl; intro z _
        apply Finset.sum_congr rfl; intro ε₁ _
        calc
          _ = ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₂₃ ∈ dualFinset (B ⊓ D), ∑ ε₃ ∈ dualFinset (C ⊓ D),
                f₁ A B (x, y) ε₁ * (f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  convKernel B C D ε₂ ε₃ ε₂₃) * convKernel A B D ε₁ ε₂₃ ε := Finset.sum_comm
          _ = ∑ ε₂ ∈ dualFinset (B ⊓ C), ∑ ε₃ ∈ dualFinset (C ⊓ D), ∑ ε₂₃ ∈ dualFinset (B ⊓ D),
                f₁ A B (x, y) ε₁ * (f₂ B C (y, z) ε₂ * f₃ C D (z, u) ε₃ *
                  convKernel B C D ε₂ ε₃ ε₂₃) * convKernel A B D ε₁ ε₂₃ ε := by
            apply Finset.sum_congr rfl; intro ε₂ _
            exact Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl; intro ε₂ _
            apply Finset.sum_congr rfl; intro ε₃ _
            apply Finset.sum_congr rfl; intro ε₂₃ _
            ring
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro B _
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro C _
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro ε₁ _
  apply Finset.sum_congr rfl; intro ε₂ _
  apply Finset.sum_congr rfl; intro ε₃ _
  rw [convKernel_assoc_lhs, convKernel_assoc_rhs]

open scoped Classical in
theorem part1_conv_algebra_assoc_unit :
    ∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (f₁ f₂ f₃ : FFun E X),
      IsFElement f₁ → IsFElement f₂ → IsFElement f₃ →
      IsFElement (convMul f₁ f₂) ∧
      IsFElement (convOne E X) ∧
      convMul (convMul f₁ f₂) f₃ = convMul f₁ (convMul f₂ f₃) ∧
      convMul (convOne E X) f₁ = f₁ ∧
      convMul f₁ (convOne E X) = f₁ := by
  intro E X _ _ _ _ _ _ _ f₁ f₂ f₃ hf₁ hf₂ _hf₃
  exact ⟨isFElement_convMul hf₁ hf₂,
    isFElement_convOne E X,
    convMul_assoc f₁ f₂ f₃,
    convMul_one_left hf₁,
    convMul_one_right hf₁⟩

end OMA.S_arxiv_2510_21499.Part1

end Part1Section

-- ==================== PART 2 ====================
section Part2Section

namespace OMA.S_arxiv_2510_21499.Part2

open scoped Classical

private lemma add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (e : E) :
    e + e = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    e + e = (1 : ZMod 2) • e + (1 : ZMod 2) • e := by simp
    _ = ((1 : ZMod 2) + 1) • e := (add_smul 1 1 e).symm
    _ = 0 := by rw [h2, zero_smul]

private lemma vadd_left_cancel_zmod2 {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) {x y : X} (h : e +ᵥ x = e +ᵥ y) : x = y := by
  have h' := congrArg (fun z : X => e +ᵥ z) h
  simpa [← add_vadd, add_self_zmod2] using h'

private lemma vadd_eq_iff_mem_stab {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e₁ e₂ : E) (x : X) :
    e₁ +ᵥ x = e₂ +ᵥ x ↔ e₁ + e₂ ∈ stab E x := by
  constructor
  · intro h
    change (e₁ + e₂) +ᵥ x = x
    rw [add_vadd, ← h, ← add_vadd, add_self_zmod2, zero_vadd]
  · intro h
    have h' : (e₁ + e₂) +ᵥ x = x := h
    have h'' := congrArg (fun z : X => e₁ +ᵥ z) h'
    simpa [← add_vadd, ← add_assoc, add_self_zmod2] using h''.symm

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) (x : X) : stab E (e +ᵥ x) = stab E x := by
  ext a
  change a +ᵥ (e +ᵥ x) = e +ᵥ x ↔ a +ᵥ x = x
  rw [← add_vadd, add_comm a e, add_vadd]
  constructor
  · exact vadd_left_cancel_zmod2 e
  · intro h; rw [h]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have hlt : c.val < 2 := ZMod.val_lt c
  have h01 : c.val = 0 ∨ c.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; exact (ZMod.val_eq_zero c).mp h0
  · right; rw [← ZMod.natCast_zmod_val c, h1]; rfl

private lemma natCard_mul_of_fiber_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (φ : α → β) (hf : ∀ b : β, Nonempty ({a : α // φ a = b} ≃ γ)) :
    Nat.card β * Nat.card γ = Nat.card α := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card α = ∑ b : β, Fintype.card {a : α // φ a = b} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm
  rw [h1]
  have h2 : ∀ b : β, Fintype.card {a : α // φ a = b} = Fintype.card γ := fun b =>
    Fintype.card_congr (Classical.choice (hf b))
  simp [h2]

private lemma natCard_submodule_pos {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (U : Submodule (ZMod 2) E) : 0 < Nat.card U := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.2 ⟨⟨0, U.zero_mem⟩⟩

private lemma natCard_sup_mul_inf {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (U V : Submodule (ZMod 2) E) :
    Nat.card (U ⊔ V : Submodule (ZMod 2) E) * Nat.card (U ⊓ V : Submodule (ZMod 2) E) =
      Nat.card U * Nat.card V := by
  let φ : U × V → (U ⊔ V : Submodule (ZMod 2) E) :=
    fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
  have h := natCard_mul_of_fiber_equiv (γ := (U ⊓ V : Submodule (ZMod 2) E)) φ (fun w => by
    rcases Submodule.mem_sup.1 w.2 with ⟨u₀, hu₀, v₀, hv₀, huv⟩
    refine ⟨{
      toFun := fun p => ⟨p.1.1.1 + u₀, by
        have hsum : p.1.1.1 + p.1.2.1 = u₀ + v₀ := by
          have hp := congrArg Subtype.val p.2
          exact hp.trans huv.symm
        have heq : p.1.1.1 + u₀ = p.1.2.1 + v₀ := by
          have h1 := congrArg (fun t => t + u₀ + p.1.2.1) hsum
          have hl : p.1.1.1 + p.1.2.1 + u₀ + p.1.2.1 = p.1.1.1 + u₀ := by
            have : p.1.1.1 + p.1.2.1 + u₀ + p.1.2.1 = p.1.1.1 + u₀ + (p.1.2.1 + p.1.2.1) := by ac_rfl
            rw [this, add_self_zmod2, add_zero]
          have hr : u₀ + v₀ + u₀ + p.1.2.1 = p.1.2.1 + v₀ := by
            have : u₀ + v₀ + u₀ + p.1.2.1 = p.1.2.1 + v₀ + (u₀ + u₀) := by ac_rfl
            rw [this, add_self_zmod2, add_zero]
          exact hl.symm.trans (h1.trans hr)
        exact ⟨U.add_mem p.1.1.2 hu₀, heq ▸ V.add_mem p.1.2.2 hv₀⟩⟩
      invFun := fun x => ⟨(⟨u₀ + x.1, U.add_mem hu₀ x.2.1⟩, ⟨v₀ + x.1, V.add_mem hv₀ x.2.2⟩), by
        apply Subtype.ext
        change (u₀ + x.1) + (v₀ + x.1) = w.1
        rw [← huv]
        have : (u₀ + x.1) + (v₀ + x.1) = (u₀ + v₀) + (x.1 + x.1) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          change u₀ + (p.1.1.1 + u₀) = p.1.1.1
          have : u₀ + (p.1.1.1 + u₀) = p.1.1.1 + (u₀ + u₀) := by ac_rfl
          rw [this, add_self_zmod2, add_zero]
        · apply Subtype.ext
          change v₀ + (p.1.1.1 + u₀) = p.1.2.1
          have hsum : p.1.1.1 + p.1.2.1 = u₀ + v₀ :=
            (congrArg Subtype.val p.2).trans huv.symm
          have h1 := congrArg (fun t => t + p.1.1.1 + v₀) hsum
          have hl : p.1.1.1 + p.1.2.1 + p.1.1.1 + v₀ = p.1.2.1 + v₀ := by
            have : p.1.1.1 + p.1.2.1 + p.1.1.1 + v₀ = p.1.2.1 + v₀ + (p.1.1.1 + p.1.1.1) := by ac_rfl
            rw [this, add_self_zmod2, add_zero]
          have hr : u₀ + v₀ + p.1.1.1 + v₀ = u₀ + p.1.1.1 := by
            have : u₀ + v₀ + p.1.1.1 + v₀ = u₀ + p.1.1.1 + (v₀ + v₀) := by ac_rfl
            rw [this, add_self_zmod2, add_zero]
          have h2 : p.1.2.1 + v₀ = u₀ + p.1.1.1 := hl.symm.trans (h1.trans hr)
          have h3 := congrArg (fun t => t + v₀) h2
          have hl3 : p.1.2.1 + v₀ + v₀ = p.1.2.1 := by
            rw [add_assoc, add_self_zmod2, add_zero]
          have hr3 : u₀ + p.1.1.1 + v₀ = v₀ + (p.1.1.1 + u₀) := by ac_rfl
          exact hr3.symm.trans (h3.symm.trans hl3)
      right_inv := fun x => by
        apply Subtype.ext
        change (u₀ + x.1) + u₀ = x.1
        have : (u₀ + x.1) + u₀ = x.1 + (u₀ + u₀) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]
    }⟩)
  simpa [Nat.card_prod] using h

private lemma natCard_dvd_of_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {U V : Submodule (ZMod 2) E} (hUV : U ≤ V) :
    ∃ q : ℕ, Nat.card V = q * Nat.card U := by
  let s : Setoid V :=
    { r := fun v₁ v₂ => v₁.1 + v₂.1 ∈ U
      iseqv :=
        { refl := fun v => by rw [add_self_zmod2]; exact U.zero_mem
          symm := fun {v₁ v₂} h => by rwa [add_comm]
          trans := fun {v₁ v₂ v₃} h₁₂ h₂₃ => by
            have h := U.add_mem h₁₂ h₂₃
            have heq : (v₁.1 + v₂.1) + (v₂.1 + v₃.1) = v₁.1 + v₃.1 := by
              have : (v₁.1 + v₂.1) + (v₂.1 + v₃.1) = (v₁.1 + v₃.1) + (v₂.1 + v₂.1) := by ac_rfl
              rw [this, add_self_zmod2, add_zero]
            rwa [heq] at h } }
  let φ : V → Quotient s := Quotient.mk s
  have h := natCard_mul_of_fiber_equiv (γ := U) φ (fun q => by
    let v₀ : V := Quotient.out q
    have hv₀ : Quotient.mk s v₀ = q := Quotient.out_eq q
    refine ⟨{
      toFun := fun p => ⟨p.1.1 + v₀.1, by
        have hq : Quotient.mk s p.1 = Quotient.mk s v₀ := p.2.trans hv₀.symm
        exact Quotient.exact hq⟩
      invFun := fun u => ⟨⟨v₀.1 + u.1, V.add_mem v₀.2 (hUV u.2)⟩, by
        rw [← hv₀]
        apply Quotient.sound
        change (v₀.1 + u.1) + v₀.1 ∈ U
        have : (v₀.1 + u.1) + v₀.1 = u.1 + (v₀.1 + v₀.1) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]
        exact u.2⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        change v₀.1 + (p.1.1 + v₀.1) = p.1.1
        have : v₀.1 + (p.1.1 + v₀.1) = p.1.1 + (v₀.1 + v₀.1) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]
      right_inv := fun u => by
        apply Subtype.ext
        change (v₀.1 + u.1) + v₀.1 = u.1
        have : (v₀.1 + u.1) + v₀.1 = u.1 + (v₀.1 + v₀.1) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]
    }⟩)
  exact ⟨Nat.card (Quotient s), h.symm⟩

private lemma exists_linearMap_extend {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (W : Submodule (ZMod 2) E) :
    ∀ (k : ℕ) (U : Submodule (ZMod 2) E) (hUW : U ≤ W),
      (Finset.univ.filter (fun w : W => w.1 ∉ U)).card = k →
      ∀ (f : U →ₗ[ZMod 2] ZMod 2),
        ∃ g : W →ₗ[ZMod 2] ZMod 2, ∀ (u : E) (hu : u ∈ U), g ⟨u, hUW hu⟩ = f ⟨u, hu⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U hUW hk f
    by_cases h0 : k = 0
    · subst h0
      have hall : ∀ w : W, w.1 ∈ U := by
        intro w
        by_contra hnot
        have hmem : w ∈ Finset.univ.filter (fun w : W => w.1 ∉ U) := by simp [hnot]
        have hpos : 0 < (Finset.univ.filter (fun w : W => w.1 ∉ U)).card :=
          Finset.card_pos.2 ⟨w, hmem⟩
        omega
      refine ⟨{
        toFun := fun w => f ⟨w.1, hall w⟩
        map_add' := fun w₁ w₂ => f.map_add ⟨w₁.1, hall w₁⟩ ⟨w₂.1, hall w₂⟩
        map_smul' := fun r w => f.map_smul r ⟨w.1, hall w⟩
      }, fun u hu => rfl⟩
    · have hpos : 0 < (Finset.univ.filter (fun w : W => w.1 ∉ U)).card := by omega
      rcases Finset.card_pos.1 hpos with ⟨w₀, hw₀_mem⟩
      have hw₀_not : w₀.1 ∉ U := (Finset.mem_filter.1 hw₀_mem).2
      let U' : Submodule (ZMod 2) E := U ⊔ Submodule.span (ZMod 2) {w₀.1}
      have hUU' : U ≤ U' := le_sup_left
      have hU'W : U' ≤ W := sup_le hUW (Submodule.span_le.2 (by
        intro x hx
        rw [Set.mem_singleton_iff.1 hx]
        exact w₀.2))
      have hdecomp : ∀ x : U', ∃ u : U, ∃ c : ZMod 2, x.1 = u.1 + c • w₀.1 := by
        intro x
        rcases Submodule.mem_sup.1 x.2 with ⟨u, hu, y, hy, hxy⟩
        rcases Submodule.mem_span_singleton.1 hy with ⟨c, rfl⟩
        exact ⟨⟨u, hu⟩, c, hxy.symm⟩
      have huniq : ∀ {u₁ u₂ : U} {c₁ c₂ : ZMod 2},
          u₁.1 + c₁ • w₀.1 = u₂.1 + c₂ • w₀.1 → u₁ = u₂ ∧ c₁ = c₂ := by
        intro u₁ u₂ c₁ c₂ heq
        have hc : c₁ = c₂ := by
          rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
          · rfl
          · exfalso
            simp only [zero_smul, one_smul, add_zero] at heq
            have hw : w₀.1 = u₁.1 + u₂.1 := by
              have h1 := congrArg (fun t => t + u₂.1) heq
              have hr : u₂.1 + w₀.1 + u₂.1 = w₀.1 := by
                have : u₂.1 + w₀.1 + u₂.1 = w₀.1 + (u₂.1 + u₂.1) := by ac_rfl
                rw [this, add_self_zmod2, add_zero]
              exact (h1.trans hr).symm
            exact hw₀_not (hw ▸ U.add_mem u₁.2 u₂.2)
          · exfalso
            simp only [zero_smul, one_smul, add_zero] at heq
            have hw : w₀.1 = u₁.1 + u₂.1 := by
              have h1 := congrArg (fun t => t + u₁.1) heq
              have hl : u₁.1 + w₀.1 + u₁.1 = w₀.1 := by
                have : u₁.1 + w₀.1 + u₁.1 = w₀.1 + (u₁.1 + u₁.1) := by ac_rfl
                rw [this, add_self_zmod2, add_zero]
              have hr : u₂.1 + u₁.1 = u₁.1 + u₂.1 := add_comm _ _
              exact hl.symm.trans (h1.trans hr)
            exact hw₀_not (hw ▸ U.add_mem u₁.2 u₂.2)
          · rfl
        subst hc
        refine ⟨Subtype.ext ?_, rfl⟩
        have h1 := congrArg (fun t => t + c₁ • w₀.1) heq
        simpa [add_assoc, add_self_zmod2] using h1
      let f' : U' →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => f (hdecomp x).choose
          map_add' := fun x y => by
            rcases (hdecomp x).choose_spec with ⟨cx, hcx⟩
            rcases (hdecomp y).choose_spec with ⟨cy, hcy⟩
            rcases (hdecomp (x + y)).choose_spec with ⟨cxy, hcxy⟩
            have hsum : (x + y).1 = ((hdecomp x).choose + (hdecomp y).choose).1 +
                (cx + cy) • w₀.1 := by
              calc
                x.1 + y.1 = ((hdecomp x).choose.1 + cx • w₀.1) + ((hdecomp y).choose.1 + cy • w₀.1) :=
                  congrArg₂ (· + ·) hcx hcy
                _ = ((hdecomp x).choose.1 + (hdecomp y).choose.1) + (cx + cy) • w₀.1 := by
                  rw [add_smul]; ac_rfl
            have hu := (huniq (hcxy.symm.trans hsum)).1
            rw [hu, map_add]
          map_smul' := fun r x => by
            rcases (hdecomp x).choose_spec with ⟨cx, hcx⟩
            rcases (hdecomp (r • x)).choose_spec with ⟨crx, hcrx⟩
            have hsm : (r • x).1 = (r • (hdecomp x).choose).1 + (r * cx) • w₀.1 := by
              calc
                r • x.1 = r • ((hdecomp x).choose.1 + cx • w₀.1) := congrArg (r • ·) hcx
                _ = r • (hdecomp x).choose.1 + (r * cx) • w₀.1 := by rw [smul_add, mul_smul]
            have hu := (huniq (hcrx.symm.trans hsm)).1
            rw [hu, map_smul]
            rfl }
      have hcard_lt : (Finset.univ.filter (fun w : W => w.1 ∉ U')).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w₀, hw₀_mem, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w₀.1))
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact fun hU => hw (hUU' hU)
      rcases ih _ hcard_lt U' hU'W rfl f' with ⟨g, hg⟩
      refine ⟨g, fun u hu => ?_⟩
      rw [hg u (hUU' hu)]
      change f (hdecomp ⟨u, hUU' hu⟩).choose = f ⟨u, hu⟩
      rcases (hdecomp ⟨u, hUU' hu⟩).choose_spec with ⟨c, hc⟩
      have h0eq : (hdecomp ⟨u, hUU' hu⟩).choose.1 + c • w₀.1 = (⟨u, hu⟩ : U).1 + (0 : ZMod 2) • w₀.1 := by
        simpa using hc.symm
      rw [(huniq h0eq).1]

private lemma exists_linearMap_extend_pair {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] {U₁ U₂ W : Submodule (ZMod 2) E} (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W)
    (f₁ : U₁ →ₗ[ZMod 2] ZMod 2) (f₂ : U₂ →ₗ[ZMod 2] ZMod 2)
    (hagree : ∀ (u : E) (hu₁ : u ∈ U₁) (hu₂ : u ∈ U₂), f₁ ⟨u, hu₁⟩ = f₂ ⟨u, hu₂⟩) :
    ∃ g : W →ₗ[ZMod 2] ZMod 2,
      (∀ (u : E) (hu₁ : u ∈ U₁), g ⟨u, h₁ hu₁⟩ = f₁ ⟨u, hu₁⟩) ∧
      (∀ (u : E) (hu₂ : u ∈ U₂), g ⟨u, h₂ hu₂⟩ = f₂ ⟨u, hu₂⟩) := by
  have hsupW : U₁ ⊔ U₂ ≤ W := sup_le h₁ h₂
  have hwell : ∀ {u₁ u₁' : U₁} {u₂ u₂' : U₂},
      u₁.1 + u₂.1 = u₁'.1 + u₂'.1 → f₁ u₁ + f₂ u₂ = f₁ u₁' + f₂ u₂' := by
    intro u₁ u₁' u₂ u₂' heq
    have hd : u₁.1 + u₁'.1 = u₂.1 + u₂'.1 := by
      have h1 := congrArg (fun t => t + u₁'.1 + u₂.1) heq
      have hl : u₁.1 + u₂.1 + u₁'.1 + u₂.1 = u₁.1 + u₁'.1 := by
        have : u₁.1 + u₂.1 + u₁'.1 + u₂.1 = u₁.1 + u₁'.1 + (u₂.1 + u₂.1) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]
      have hr : u₁'.1 + u₂'.1 + u₁'.1 + u₂.1 = u₂.1 + u₂'.1 := by
        have : u₁'.1 + u₂'.1 + u₁'.1 + u₂.1 = u₂.1 + u₂'.1 + (u₁'.1 + u₁'.1) := by ac_rfl
        rw [this, add_self_zmod2, add_zero]
      exact hl.symm.trans (h1.trans hr)
    have hmem₁ : u₁.1 + u₁'.1 ∈ U₁ := U₁.add_mem u₁.2 u₁'.2
    have hmem₂ : u₁.1 + u₁'.1 ∈ U₂ := hd ▸ U₂.add_mem u₂.2 u₂'.2
    have ha := hagree (u₁.1 + u₁'.1) hmem₁ hmem₂
    have ha1 : f₁ ⟨u₁.1 + u₁'.1, hmem₁⟩ = f₁ u₁ + f₁ u₁' := f₁.map_add u₁ u₁'
    have ha2 : f₂ ⟨u₁.1 + u₁'.1, hmem₂⟩ = f₂ u₂ + f₂ u₂' := by
      have heq_sub : (⟨u₁.1 + u₁'.1, hmem₂⟩ : U₂) = u₂ + u₂' := Subtype.ext hd
      rw [heq_sub, f₂.map_add]
    have hsum : f₁ u₁ + f₁ u₁' = f₂ u₂ + f₂ u₂' := ha1.symm.trans (ha.trans ha2)
    have hfin := congrArg (fun t : ZMod 2 => t + f₁ u₁' + f₂ u₂) hsum
    have hl : f₁ u₁ + f₁ u₁' + f₁ u₁' + f₂ u₂ = f₁ u₁ + f₂ u₂ := by
      have : f₁ u₁ + f₁ u₁' + f₁ u₁' + f₂ u₂ = f₁ u₁ + f₂ u₂ + (f₁ u₁' + f₁ u₁') := by ring
      rw [this, add_self_zmod2, add_zero]
    have hr : f₂ u₂ + f₂ u₂' + f₁ u₁' + f₂ u₂ = f₁ u₁' + f₂ u₂' := by
      have : f₂ u₂ + f₂ u₂' + f₁ u₁' + f₂ u₂ = f₁ u₁' + f₂ u₂' + (f₂ u₂ + f₂ u₂) := by ring
      rw [this, add_self_zmod2, add_zero]
    exact hl.symm.trans (hfin.trans hr)
  have hdec : ∀ w : (U₁ ⊔ U₂ : Submodule (ZMod 2) E), ∃ u₁ : U₁, ∃ u₂ : U₂, u₁.1 + u₂.1 = w.1 := by
    intro w
    rcases Submodule.mem_sup.1 w.2 with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
    exact ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩, hsum⟩
  let f : (U₁ ⊔ U₂ : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w => f₁ (hdec w).choose + f₂ (hdec w).choose_spec.choose
      map_add' := fun w₁ w₂ => by
        have h1eq : (hdec w₁).choose.1 + (hdec w₁).choose_spec.choose.1 = w₁.1 :=
          (hdec w₁).choose_spec.choose_spec
        have h2eq : (hdec w₂).choose.1 + (hdec w₂).choose_spec.choose.1 = w₂.1 :=
          (hdec w₂).choose_spec.choose_spec
        have h12eq : (hdec (w₁ + w₂)).choose.1 + (hdec (w₁ + w₂)).choose_spec.choose.1 =
            ((hdec w₁).choose + (hdec w₂).choose).1 +
            ((hdec w₁).choose_spec.choose + (hdec w₂).choose_spec.choose).1 := by
          rw [(hdec (w₁ + w₂)).choose_spec.choose_spec]
          calc
            w₁.1 + w₂.1 = ((hdec w₁).choose.1 + (hdec w₁).choose_spec.choose.1) +
                ((hdec w₂).choose.1 + (hdec w₂).choose_spec.choose.1) :=
              congrArg₂ (· + ·) h1eq.symm h2eq.symm
            _ = ((hdec w₁).choose.1 + (hdec w₂).choose.1) +
                ((hdec w₁).choose_spec.choose.1 + (hdec w₂).choose_spec.choose.1) := by ac_rfl
        rw [hwell h12eq, map_add, map_add]
        ring
      map_smul' := fun r w => by
        have hweq : (hdec w).choose.1 + (hdec w).choose_spec.choose.1 = w.1 :=
          (hdec w).choose_spec.choose_spec
        have hrweq : (hdec (r • w)).choose.1 + (hdec (r • w)).choose_spec.choose.1 =
            (r • (hdec w).choose).1 + (r • (hdec w).choose_spec.choose).1 := by
          rw [(hdec (r • w)).choose_spec.choose_spec]
          calc
            r • w.1 = r • ((hdec w).choose.1 + (hdec w).choose_spec.choose.1) :=
              congrArg (r • ·) hweq.symm
            _ = r • (hdec w).choose.1 + r • (hdec w).choose_spec.choose.1 := smul_add _ _ _
        rw [hwell hrweq, map_smul, map_smul]
        change r * f₁ (hdec w).choose + r * f₂ (hdec w).choose_spec.choose =
          r * (f₁ (hdec w).choose + f₂ (hdec w).choose_spec.choose)
        ring }
  rcases exists_linearMap_extend W _ (U₁ ⊔ U₂) hsupW rfl f with ⟨g, hg⟩
  refine ⟨g, fun u hu₁ => ?_, fun u hu₂ => ?_⟩
  · rw [hg u (Submodule.mem_sup_left hu₁)]
    have heq : (hdec ⟨u, Submodule.mem_sup_left hu₁⟩).choose.1 +
        (hdec ⟨u, Submodule.mem_sup_left hu₁⟩).choose_spec.choose.1 =
        (⟨u, hu₁⟩ : U₁).1 + (0 : U₂).1 := by
      simpa using (hdec ⟨u, Submodule.mem_sup_left hu₁⟩).choose_spec.choose_spec
    simpa [f] using hwell heq
  · rw [hg u (Submodule.mem_sup_right hu₂)]
    have heq : (hdec ⟨u, Submodule.mem_sup_right hu₂⟩).choose.1 +
        (hdec ⟨u, Submodule.mem_sup_right hu₂⟩).choose_spec.choose.1 =
        (0 : U₁).1 + (⟨u, hu₂⟩ : U₂).1 := by
      simpa using (hdec ⟨u, Submodule.mem_sup_right hu₂⟩).choose_spec.choose_spec
    simpa [f] using hwell heq

private lemma isFElement_basisF {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (A B : Submodule (ZMod 2) E) (x₁ y₁ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    IsFElement (basisF A B x₁ y₁ ε) := by
  constructor
  · intro A' B' x y ε' hne
    unfold basisF
    by_cases hAB : A' = A ∧ B' = B
    · rw [dif_pos hAB]
      apply if_neg
      intro hcond
      rcases hcond with ⟨hx₁, hy₁, ⟨e, heq⟩, _⟩
      have hx : x = e +ᵥ x₁ := congrArg Prod.fst heq
      have hy : y = e +ᵥ y₁ := congrArg Prod.snd heq
      rcases hne with hneA | hneB
      · exact hneA (by rw [hx, stab_vadd, hx₁, hAB.1])
      · exact hneB (by rw [hy, stab_vadd, hy₁, hAB.2])
    · exact dif_neg hAB
  · intro A' B' e x y ε'
    unfold basisF
    by_cases hAB : A' = A ∧ B' = B
    · rw [dif_pos hAB, dif_pos hAB]
      have horb : (∃ e' : E, (e +ᵥ x, e +ᵥ y) = (e' +ᵥ x₁, e' +ᵥ y₁)) ↔
          (∃ e' : E, (x, y) = (e' +ᵥ x₁, e' +ᵥ y₁)) := by
        constructor
        · rintro ⟨e', heq⟩
          refine ⟨e + e', ?_⟩
          have hx : e +ᵥ x = e' +ᵥ x₁ := congrArg Prod.fst heq
          have hy : e +ᵥ y = e' +ᵥ y₁ := congrArg Prod.snd heq
          apply Prod.ext
          · have h1 := congrArg (fun z : X => e +ᵥ z) hx
            simpa [← add_vadd, add_self_zmod2] using h1
          · have h2 := congrArg (fun z : X => e +ᵥ z) hy
            simpa [← add_vadd, add_self_zmod2] using h2
        · rintro ⟨e', heq⟩
          refine ⟨e + e', ?_⟩
          have hx : x = e' +ᵥ x₁ := congrArg Prod.fst heq
          have hy : y = e' +ᵥ y₁ := congrArg Prod.snd heq
          apply Prod.ext
          · simp [hx, add_vadd]
          · simp [hy, add_vadd]
      simp only [horb]
    · rw [dif_neg hAB, dif_neg hAB]

private lemma isFElement_basisMod {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (B C D : Submodule (ZMod 2) E) (x₀ z₀ : X)
    (α : (B ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :
    IsFElement (basisMod B C D x₀ z₀ α) := by
  constructor
  · intro B' D' x y ε' hne
    unfold basisMod
    by_cases hBD : B' = B ∧ D' = D
    · rw [dif_pos hBD]
      apply if_neg
      intro hcond
      rcases hcond with ⟨hx₀, hz₀, ⟨e, c, heq⟩, _⟩
      have hx : x = e +ᵥ x₀ := congrArg Prod.fst heq
      have hy : y = (e + c.1) +ᵥ z₀ := congrArg Prod.snd heq
      rcases hne with hneB | hneD
      · exact hneB (by rw [hx, stab_vadd, hx₀, hBD.1])
      · exact hneD (by rw [hy, stab_vadd, hz₀, hBD.2])
    · exact dif_neg hBD
  · intro B' D' e x y ε'
    unfold basisMod
    by_cases hBD : B' = B ∧ D' = D
    · rw [dif_pos hBD, dif_pos hBD]
      have horb : (∃ (e' : E) (c : C), (e +ᵥ x, e +ᵥ y) = (e' +ᵥ x₀, (e' + c.1) +ᵥ z₀)) ↔
          (∃ (e' : E) (c : C), (x, y) = (e' +ᵥ x₀, (e' + c.1) +ᵥ z₀)) := by
        constructor
        · rintro ⟨e', c, heq⟩
          refine ⟨e + e', c, ?_⟩
          have hx : e +ᵥ x = e' +ᵥ x₀ := congrArg Prod.fst heq
          have hy : e +ᵥ y = (e' + c.1) +ᵥ z₀ := congrArg Prod.snd heq
          apply Prod.ext
          · have h1 := congrArg (fun z : X => e +ᵥ z) hx
            simpa [← add_vadd, add_self_zmod2] using h1
          · have h2 := congrArg (fun z : X => e +ᵥ z) hy
            simpa [← add_vadd, ← add_assoc, add_self_zmod2] using h2
        · rintro ⟨e', c, heq⟩
          refine ⟨e + e', c, ?_⟩
          have hx : x = e' +ᵥ x₀ := congrArg Prod.fst heq
          have hy : y = (e' + c.1) +ᵥ z₀ := congrArg Prod.snd heq
          apply Prod.ext
          · simp [hx, add_vadd]
          · simp [hy, add_vadd, add_assoc]
      simp only [horb]
    · rw [dif_neg hBD, dif_neg hBD]

private lemma orbit_size_formula {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [AddAction E X]
    (B C D : Submodule (ZMod 2) E) (x₀ z₀ : X)
    (hx₀ : stab E x₀ = B) (hz₀ : stab E z₀ = D) :
    Nat.card {p : X × X | ∃ (e : E) (c : C), p = (e +ᵥ x₀, (e + c.1) +ᵥ z₀)} *
      Nat.card (tripleStab B C D) = Nat.card E * Nat.card C := by
  let M := {p : X × X | ∃ (e : E) (c : C), p = (e +ᵥ x₀, (e + c.1) +ᵥ z₀)}
  let φ : E × C → M := fun q => ⟨(q.1 +ᵥ x₀, (q.1 + q.2.1) +ᵥ z₀), ⟨q.1, q.2, rfl⟩⟩
  have h := natCard_mul_of_fiber_equiv (γ := tripleStab B C D) φ (fun p => by
    rcases p.2 with ⟨e₀, c₀, hp⟩
    refine ⟨{
      toFun := fun q => ⟨(q.1.1 + e₀, q.1.2.1 + c₀.1, (q.1.1 + e₀) + (q.1.2.1 + c₀.1)), by
        have hq : (q.1.1 +ᵥ x₀, (q.1.1 + q.1.2.1) +ᵥ z₀) = (e₀ +ᵥ x₀, (e₀ + c₀.1) +ᵥ z₀) :=
          (congrArg Subtype.val q.2).trans hp
        have hb : q.1.1 + e₀ ∈ B := by
          rw [← hx₀]
          exact (vadd_eq_iff_mem_stab q.1.1 e₀ x₀).1 (congrArg Prod.fst hq)
        have hd : (q.1.1 + e₀) + (q.1.2.1 + c₀.1) ∈ D := by
          rw [← hz₀]
          have hd' := (vadd_eq_iff_mem_stab (q.1.1 + q.1.2.1) (e₀ + c₀.1) z₀).1
            (congrArg Prod.snd hq)
          have heq : (q.1.1 + q.1.2.1) + (e₀ + c₀.1) = (q.1.1 + e₀) + (q.1.2.1 + c₀.1) := by ac_rfl
          rwa [← heq]
        refine ⟨hb, C.add_mem q.1.2.2 c₀.2, hd, ?_⟩
        exact add_self_zmod2 ((q.1.1 + e₀) + (q.1.2.1 + c₀.1))⟩
      invFun := fun t => ⟨(t.1.1 + e₀, ⟨t.1.2.1 + c₀.1, C.add_mem t.2.2.1 c₀.2⟩), by
        apply Subtype.ext
        rw [hp]
        apply Prod.ext
        · change (t.1.1 + e₀) +ᵥ x₀ = e₀ +ᵥ x₀
          rw [vadd_eq_iff_mem_stab, hx₀]
          have : t.1.1 + e₀ + e₀ = t.1.1 := by rw [add_assoc, add_self_zmod2, add_zero]
          rw [this]
          exact t.2.1
        · change ((t.1.1 + e₀) + (t.1.2.1 + c₀.1)) +ᵥ z₀ = (e₀ + c₀.1) +ᵥ z₀
          rw [vadd_eq_iff_mem_stab, hz₀]
          have h1 : (t.1.1 + e₀) + (t.1.2.1 + c₀.1) + (e₀ + c₀.1) = t.1.1 + t.1.2.1 := by
            have : (t.1.1 + e₀) + (t.1.2.1 + c₀.1) + (e₀ + c₀.1) =
                (t.1.1 + t.1.2.1) + (e₀ + e₀) + (c₀.1 + c₀.1) := by ac_rfl
            rw [this, add_self_zmod2, add_self_zmod2, add_zero, add_zero]
          have h2 : t.1.1 + t.1.2.1 = t.1.2.2 := by
            have ht := congrArg (fun s => s + t.1.2.2) t.2.2.2.2
            simpa [add_assoc, add_self_zmod2] using ht
          rw [h1, h2]
          exact t.2.2.2.1⟩
      left_inv := fun q => by
        apply Subtype.ext
        apply Prod.ext
        · change (q.1.1 + e₀) + e₀ = q.1.1
          rw [add_assoc, add_self_zmod2, add_zero]
        · apply Subtype.ext
          change (q.1.2.1 + c₀.1) + c₀.1 = q.1.2.1
          rw [add_assoc, add_self_zmod2, add_zero]
      right_inv := fun t => by
        apply Subtype.ext
        apply Prod.ext
        · change (t.1.1 + e₀) + e₀ = t.1.1
          rw [add_assoc, add_self_zmod2, add_zero]
        · apply Prod.ext
          · change (t.1.2.1 + c₀.1) + c₀.1 = t.1.2.1
            rw [add_assoc, add_self_zmod2, add_zero]
          · change ((t.1.1 + e₀) + e₀) + ((t.1.2.1 + c₀.1) + c₀.1) = t.1.2.2
            rw [add_assoc t.1.1 e₀ e₀, add_self_zmod2, add_zero,
              add_assoc t.1.2.1 c₀.1 c₀.1, add_self_zmod2, add_zero]
            have ht := congrArg (fun s => s + t.1.2.2) t.2.2.2.2
            simpa [add_assoc, add_self_zmod2] using ht
    }⟩)
  simpa [M, Nat.card_prod] using h

private lemma lusztig_thm16_positivity_aux {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (A B C D : Submodule (ZMod 2) E) (x₁ y₁ x₀ z₀ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (α : (B ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx₁ : stab E x₁ = A) (hy₁ : stab E y₁ = B)
    (hx₀ : stab E x₀ = B) (hz₀ : stab E z₀ = D) :
    ∃ (N : ℕ) (S : Finset (X × X))
        (Y' : Finset ((A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)),
      (∀ m ∈ S, stab E m.1 = A ∧ stab E m.2 = D ∧ ∃ e : E, m.2 = e +ᵥ z₀) ∧
      (∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ →
        ∀ (e : E) (c : C), m₂ ≠ (e +ᵥ m₁.1, (e + c.1) +ᵥ m₁.2)) ∧
      convMul (basisF A B x₁ y₁ ε) (basisMod B C D x₀ z₀ α) =
        fun A' D' p ε' =>
          ∑ m ∈ S, ∑ α' ∈ Y', (N : ℂ) * basisMod A C D m.1 m.2 α' A' D' p ε' := by
  -- Intermediate fiber Z(p)
  let Z : X × X → Finset X := fun p =>
    Finset.univ.filter (fun y : X =>
      (∃ e₁ : E, (p.1, y) = (e₁ +ᵥ x₁, e₁ +ᵥ y₁)) ∧
      (∃ (e₂ : E) (c : C), (y, p.2) = (e₂ +ᵥ x₀, (e₂ + c.1) +ᵥ z₀)))
  let OM : Finset (X × X) := Finset.univ.filter (fun p : X × X => (Z p).Nonempty)
  -- E × C equivalence relation on X × X
  let ecSetoid : Setoid (X × X) :=
    { r := fun p q => ∃ (e : E) (c : C), q = (e +ᵥ p.1, (e + c.1) +ᵥ p.2)
      iseqv :=
        { refl := fun p => ⟨0, 0, by simp⟩
          symm := fun {p q} h => by
            rcases h with ⟨e, c, rfl⟩
            refine ⟨e, c, ?_⟩
            apply Prod.ext
            · simp [← add_vadd, add_self_zmod2]
            · have : (e + c.1) + (e + c.1) = 0 := add_self_zmod2 (e + c.1)
              simp [← add_vadd, this]
          trans := fun {p q r} hpq hqr => by
            rcases hpq with ⟨e₁, c₁, rfl⟩
            rcases hqr with ⟨e₂, c₂, rfl⟩
            refine ⟨e₂ + e₁, c₂ + c₁, ?_⟩
            apply Prod.ext
            · simp [add_vadd]
            · dsimp only
              have : (e₂ + c₂.1) + (e₁ + c₁.1) = (e₂ + e₁) + (c₂.1 + c₁.1) := by ac_rfl
              rw [← add_vadd, this]
              rfl } }
  have hOM_sat : ∀ {p q : X × X}, p ∈ OM → ecSetoid.r p q → q ∈ OM := by
    intro p q hp hpq
    rcases (Finset.mem_filter.1 hp).2 with ⟨y, hy⟩
    rcases (Finset.mem_filter.1 hy).2 with ⟨⟨e₁, h1⟩, ⟨e₂, c₂, h2⟩⟩
    rcases hpq with ⟨e, c, rfl⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨e +ᵥ y, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩⟩
    · refine ⟨e + e₁, ?_⟩
      have h1a : p.1 = e₁ +ᵥ x₁ := congrArg Prod.fst h1
      have h1b : y = e₁ +ᵥ y₁ := congrArg Prod.snd h1
      apply Prod.ext <;> dsimp only
      · rw [h1a, add_vadd]
      · rw [h1b, add_vadd]
    · refine ⟨e + e₂, c + c₂, ?_⟩
      have h2a : y = e₂ +ᵥ x₀ := congrArg Prod.fst h2
      have h2b : p.2 = (e₂ + c₂.1) +ᵥ z₀ := congrArg Prod.snd h2
      apply Prod.ext <;> dsimp only
      · rw [h2a, add_vadd]
      · rw [h2b, ← add_vadd]
        have : (e + c.1) + (e₂ + c₂.1) = (e + e₂) + (c.1 + c₂.1) := by ac_rfl
        rw [this]
        rfl
  let S : Finset (X × X) := OM.image (fun p => Quotient.out (Quotient.mk ecSetoid p))
  have hS_sub : ∀ m ∈ S, m ∈ OM := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨p, hp, rfl⟩
    have hrel : ecSetoid.r p (Quotient.out (Quotient.mk ecSetoid p)) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk ecSetoid p)).symm
    exact hOM_sat hp hrel
  have hS_props : ∀ m ∈ S, stab E m.1 = A ∧ stab E m.2 = D ∧ ∃ e : E, m.2 = e +ᵥ z₀ := by
    intro m hm
    rcases (Finset.mem_filter.1 (hS_sub m hm)).2 with ⟨y, hy⟩
    rcases (Finset.mem_filter.1 hy).2 with ⟨⟨e₁, h1⟩, ⟨e₂, c₂, h2⟩⟩
    refine ⟨?_, ?_, e₂ + c₂.1, congrArg Prod.snd h2⟩
    · rw [congrArg Prod.fst h1, stab_vadd, hx₁]
    · rw [congrArg Prod.snd h2, stab_vadd, hz₀]
  have hS_disj : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ →
      ∀ (e : E) (c : C), m₂ ≠ (e +ᵥ m₁.1, (e + c.1) +ᵥ m₁.2) := by
    intro m₁ hm₁ m₂ hm₂ hne e c heq
    apply hne
    rcases Finset.mem_image.1 hm₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.1 hm₂ with ⟨p₂, _, rfl⟩
    have hrel : ecSetoid.r (Quotient.out (Quotient.mk ecSetoid p₁))
        (Quotient.out (Quotient.mk ecSetoid p₂)) := ⟨e, c, heq⟩
    have hq : Quotient.mk ecSetoid p₁ = Quotient.mk ecSetoid p₂ := by
      rw [← Quotient.out_eq (Quotient.mk ecSetoid p₁),
        ← Quotient.out_eq (Quotient.mk ecSetoid p₂)]
      exact Quotient.sound hrel
    rw [hq]
  -- Linear form set Y' and kernel count k_lin
  let Y' : Finset ((A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :=
    (dualFinset (A ⊓ C ⊓ D)).filter (fun α' =>
      ∀ (u : E) (hA : u ∈ A) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
        α' ⟨u, ⟨hA, hC⟩, hD⟩ = ε ⟨u, hA, hB⟩ + α ⟨u, ⟨hB, hC⟩, hD⟩)
  let Klin : Finset ((B ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :=
    (dualFinset (B ⊓ D)).filter (fun δ =>
      (∀ (u : E) (hA : u ∈ A) (hB : u ∈ B) (hD : u ∈ D), δ ⟨u, hB, hD⟩ = 0) ∧
      (∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D), δ ⟨u, hB, hD⟩ = 0))
  -- Subspace quotient factor N_Z: |A ⊓ (B ⊔ C ⊔ D)| = N_Z * |(A ⊓ B) ⊔ (A ⊓ D)|
  have hle_sub : (A ⊓ B) ⊔ (A ⊓ D) ≤ A ⊓ (B ⊔ C ⊔ D) := by
    apply sup_le
    · exact le_inf inf_le_left (le_trans inf_le_right (le_trans le_sup_left le_sup_left))
    · exact le_inf inf_le_left (le_trans inf_le_right le_sup_right)
  rcases natCard_dvd_of_le hle_sub with ⟨NZ, hNZ⟩
  let N : ℕ := NZ * Klin.card
  -- Fiber size of Z(p) for p ∈ OM
  have hZ_card : ∀ p ∈ OM,
      (Z p).card * Nat.card (A ⊓ B : Submodule (ZMod 2) E) =
        Nat.card (A ⊓ (B ⊔ C ⊔ D) : Submodule (ZMod 2) E) := by
    intro p hp
    rcases (Finset.mem_filter.1 hp).2 with ⟨y₀, hy₀⟩
    rcases (Finset.mem_filter.1 hy₀).2 with ⟨⟨e₁, h1⟩, ⟨e₂, c₂, h2⟩⟩
    have hxp : p.1 = e₁ +ᵥ x₁ := congrArg Prod.fst h1
    have hy₀1 : y₀ = e₁ +ᵥ y₁ := congrArg Prod.snd h1
    have hy₀2 : y₀ = e₂ +ᵥ x₀ := congrArg Prod.fst h2
    have hzp : p.2 = (e₂ + c₂.1) +ᵥ z₀ := congrArg Prod.snd h2
    have hstab_y₀ : stab E y₀ = B := by rw [hy₀1, stab_vadd, hy₁]
    have hmem_Z : ∀ y : X, y ∈ Z p ↔
        ∃ a : (A ⊓ (B ⊔ C ⊔ D) : Submodule (ZMod 2) E), y = a.1 +ᵥ y₀ := by
      intro y
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e₁', h1'⟩, ⟨e₂', c₂', h2'⟩⟩
        have haA : e₁' + e₁ ∈ A := by
          rw [← hx₁]
          exact (vadd_eq_iff_mem_stab e₁' e₁ x₁).1 ((congrArg Prod.fst h1').symm.trans hxp)
        have hy1' : y = e₁' +ᵥ y₁ := congrArg Prod.snd h1'
        have hy2' : y = e₂' +ᵥ x₀ := congrArg Prod.fst h2'
        have hy_a : y = (e₁' + e₁) +ᵥ y₀ := by
          rw [hy1', hy₀1, add_vadd]
          simp [← add_vadd, add_self_zmod2]
        have hcd : (e₂' + c₂'.1) + (e₂ + c₂.1) ∈ D := by
          rw [← hz₀]
          exact (vadd_eq_iff_mem_stab (e₂' + c₂'.1) (e₂ + c₂.1) z₀).1
            ((congrArg Prod.snd h2').symm.trans hzp)
        have hb_diff : (e₁' + e₁) + (e₂' + e₂) ∈ B := by
          rw [← hstab_y₀]
          apply (vadd_eq_iff_mem_stab (e₁' + e₁) (e₂' + e₂) y₀).1
          rw [← hy_a, hy2', hy₀2, add_vadd]
          simp [← add_vadd, add_self_zmod2]
        have ha_BCD : e₁' + e₁ ∈ B ⊔ C ⊔ D := by
          have heq : e₁' + e₁ = ((e₁' + e₁) + (e₂' + e₂)) + (c₂'.1 + c₂.1) +
              ((e₂' + c₂'.1) + (e₂ + c₂.1)) := by
            have : ((e₁' + e₁) + (e₂' + e₂)) + (c₂'.1 + c₂.1) + ((e₂' + c₂'.1) + (e₂ + c₂.1)) =
                (e₁' + e₁) + (e₂' + e₂') + (e₂ + e₂) + (c₂'.1 + c₂'.1) + (c₂.1 + c₂.1) := by ac_rfl
            rw [this, add_self_zmod2, add_self_zmod2, add_self_zmod2, add_self_zmod2,
              add_zero, add_zero, add_zero, add_zero]
          rw [heq]
          exact Submodule.add_mem_sup
            (Submodule.add_mem_sup hb_diff (C.add_mem c₂'.2 c₂.2)) hcd
        exact ⟨⟨e₁' + e₁, haA, ha_BCD⟩, hy_a⟩
      · rintro ⟨⟨a, haA, haBCD⟩, rfl⟩
        constructor
        · refine ⟨a + e₁, ?_⟩
          apply Prod.ext <;> dsimp only
          · have ha' : a +ᵥ x₁ = x₁ := by rw [← hx₁] at haA; exact haA
            rw [hxp, add_comm a e₁, add_vadd, ha']
          · rw [hy₀1, add_vadd]
        · rcases Submodule.mem_sup.1 haBCD with ⟨bc, hbc, d, hd, hbcd⟩
          rcases Submodule.mem_sup.1 hbc with ⟨b, hb, c, hc, rfl⟩
          refine ⟨(a + b) + e₂, ⟨c + c₂.1, C.add_mem hc c₂.2⟩, ?_⟩
          apply Prod.ext <;> dsimp only
          · have hb' : b +ᵥ y₀ = y₀ := by rw [← hstab_y₀] at hb; exact hb
            rw [add_vadd, add_vadd, ← hy₀2, hb']
          · have hd' : d +ᵥ z₀ = z₀ := by rw [← hz₀] at hd; exact hd
            have heq : (a + b) + e₂ + (c + c₂.1) = (e₂ + c₂.1) + d := by
              have h1 : a = b + c + d := hbcd.symm
              have h2 : (a + b) + e₂ + (c + c₂.1) =
                  ((e₂ + c₂.1) + d) + (b + b) + (c + c) := by rw [h1]; ac_rfl
              rw [h2, add_self_zmod2, add_self_zmod2, add_zero, add_zero]
            rw [hzp, heq]
            rw [add_vadd (e₂ + c₂.1) d z₀, hd']
    let W := (A ⊓ (B ⊔ C ⊔ D) : Submodule (ZMod 2) E)
    let φ : W → {y : X // y ∈ Z p} := fun a => ⟨a.1 +ᵥ y₀, (hmem_Z _).2 ⟨a, rfl⟩⟩
    have hcard := natCard_mul_of_fiber_equiv (γ := (A ⊓ B : Submodule (ZMod 2) E)) φ (fun y => by
      rcases (hmem_Z y.1).1 y.2 with ⟨a₀, ha₀⟩
      refine ⟨{
        toFun := fun q => ⟨q.1.1 + a₀.1, A.add_mem q.1.2.1 a₀.2.1, by
          have hB : q.1.1 + a₀.1 ∈ stab E y₀ :=
            (vadd_eq_iff_mem_stab q.1.1 a₀.1 y₀).1 ((congrArg Subtype.val q.2).trans ha₀)
          rwa [hstab_y₀] at hB⟩
        invFun := fun u => ⟨⟨u.1 + a₀.1, A.add_mem u.2.1 a₀.2.1,
          (B ⊔ C ⊔ D).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left u.2.2)) a₀.2.2⟩, by
          apply Subtype.ext
          rw [ha₀]
          change (u.1 + a₀.1) +ᵥ y₀ = a₀.1 +ᵥ y₀
          rw [vadd_eq_iff_mem_stab, hstab_y₀]
          have : u.1 + a₀.1 + a₀.1 = u.1 := by rw [add_assoc, add_self_zmod2, add_zero]
          rw [this]
          exact u.2.2⟩
        left_inv := fun q => by
          apply Subtype.ext
          apply Subtype.ext
          change (q.1.1 + a₀.1) + a₀.1 = q.1.1
          rw [add_assoc, add_self_zmod2, add_zero]
        right_inv := fun u => by
          apply Subtype.ext
          change (u.1 + a₀.1) + a₀.1 = u.1
          rw [add_assoc, add_self_zmod2, add_zero]
      }⟩)
    simpa [W, Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
  -- Connect |Z(p)| * (|A ⊓ B ⊓ D| / |A ⊓ D|) = NZ
  have hZ_ratio : ∀ p ∈ OM,
      ((Z p).card : ℂ) *
        ((Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
         (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)) = (NZ : ℂ) := by
    intro p hp
    have h1 : (Z p).card * Nat.card (A ⊓ B : Submodule (ZMod 2) E) =
        Nat.card (A ⊓ (B ⊔ C ⊔ D) : Submodule (ZMod 2) E) := hZ_card p hp
    have h2 : Nat.card ((A ⊓ B) ⊔ (A ⊓ D) : Submodule (ZMod 2) E) *
        Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) =
        Nat.card (A ⊓ B : Submodule (ZMod 2) E) * Nat.card (A ⊓ D : Submodule (ZMod 2) E) := by
      have hinf : (A ⊓ B) ⊓ (A ⊓ D) = A ⊓ B ⊓ D := by
        ext u; simp [and_assoc, and_left_comm]
      rw [← hinf]
      exact natCard_sup_mul_inf (A ⊓ B) (A ⊓ D)
    have hnat : (Z p).card * Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) =
        NZ * Nat.card (A ⊓ D : Submodule (ZMod 2) E) := by
      have hAB_pos : 0 < Nat.card (A ⊓ B : Submodule (ZMod 2) E) := natCard_submodule_pos (A ⊓ B)
      apply Nat.eq_of_mul_eq_mul_left hAB_pos
      calc
        Nat.card (A ⊓ B : Submodule (ZMod 2) E) *
            ((Z p).card * Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E))
          = ((Z p).card * Nat.card (A ⊓ B : Submodule (ZMod 2) E)) *
              Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) := by ring
        _ = Nat.card (A ⊓ (B ⊔ C ⊔ D) : Submodule (ZMod 2) E) *
              Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) := by rw [h1]
        _ = NZ * (Nat.card ((A ⊓ B) ⊔ (A ⊓ D) : Submodule (ZMod 2) E) *
              Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E)) := by rw [hNZ]; ring
        _ = NZ * (Nat.card (A ⊓ B : Submodule (ZMod 2) E) *
              Nat.card (A ⊓ D : Submodule (ZMod 2) E)) := by rw [h2]
        _ = Nat.card (A ⊓ B : Submodule (ZMod 2) E) *
              (NZ * Nat.card (A ⊓ D : Submodule (ZMod 2) E)) := by ring
    have hAD_ne : (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.ne_of_gt (natCard_submodule_pos (A ⊓ D)))
    have hC : ((Z p).card : ℂ) * (Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) =
        (NZ : ℂ) * (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) := by
      exact_mod_cast hnat
    rw [mul_div_assoc', hC, mul_div_cancel_right₀ _ hAD_ne]
  refine ⟨N, S, Y', hS_props, hS_disj, ?_⟩
  funext A' D' p ε'
  by_cases hAD : A' = A ∧ D' = D
  · rcases hAD with ⟨hAeq, hDeq⟩
    cases hAeq.symm
    cases hDeq.symm
    -- Collapse RHS
    have hrhs :
        (∑ m ∈ S, ∑ α' ∈ Y', (N : ℂ) * basisMod A C D m.1 m.2 α' A D p ε') =
        if p ∈ OM ∧
           (∀ (u : E) (hA : u ∈ A) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
             ε' ⟨u, hA, hD⟩ = ε ⟨u, hA, hB⟩ + α ⟨u, ⟨hB, hC⟩, hD⟩) then
          (N : ℂ)
        else 0 := by
      let α₀ : (A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun u => ε' ⟨u.1, u.2.1.1, u.2.2⟩
          map_add' := fun u v => ε'.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
          map_smul' := fun r u => ε'.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
      have hinner : ∀ m ∈ S,
          (∑ α' ∈ Y', (N : ℂ) * basisMod A C D m.1 m.2 α' A D p ε') =
          if (∃ (e : E) (c : C), p = (e +ᵥ m.1, (e + c.1) +ᵥ m.2)) ∧ α₀ ∈ Y' then
            (N : ℂ)
          else 0 := by
        intro m hm
        have hmp := hS_props m hm
        by_cases horb : ∃ (e : E) (c : C), p = (e +ᵥ m.1, (e + c.1) +ᵥ m.2)
        · by_cases hα₀ : α₀ ∈ Y'
          · rw [if_pos ⟨horb, hα₀⟩, Finset.sum_eq_single α₀]
            · unfold basisMod
              rw [dif_pos ⟨rfl, rfl⟩, if_pos ⟨hmp.1, hmp.2.1, horb, fun _ _ _ _ => rfl⟩, mul_one]
            · intro α' _ hne
              unfold basisMod
              rw [dif_pos ⟨rfl, rfl⟩, if_neg, mul_zero]
              intro hc
              apply hne
              ext ⟨u, ⟨hA, hC⟩, hD⟩
              exact (hc.2.2.2 u hA hC hD).symm
            · intro hnot; exact absurd hα₀ hnot
          · rw [if_neg (fun h => hα₀ h.2)]
            apply Finset.sum_eq_zero
            intro α' hα'
            unfold basisMod
            rw [dif_pos ⟨rfl, rfl⟩, if_neg, mul_zero]
            intro hc
            apply hα₀
            have heq : α' = α₀ := by
              ext ⟨u, ⟨hA, hC⟩, hD⟩
              exact (hc.2.2.2 u hA hC hD).symm
            exact heq ▸ hα'
        · rw [if_neg (fun h => horb h.1)]
          apply Finset.sum_eq_zero
          intro α' _
          unfold basisMod
          rw [dif_pos ⟨rfl, rfl⟩, if_neg (fun h => horb h.2.2.1), mul_zero]
      rw [Finset.sum_congr rfl hinner]
      have hα₀_iff : α₀ ∈ Y' ↔
          ∀ (u : E) (hA : u ∈ A) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
            ε' ⟨u, hA, hD⟩ = ε ⟨u, hA, hB⟩ + α ⟨u, ⟨hB, hC⟩, hD⟩ := by
        simp [Y', dualFinset, α₀]
      by_cases hp : p ∈ OM
      · let m₀ := Quotient.out (Quotient.mk ecSetoid p)
        have hm₀ : m₀ ∈ S := Finset.mem_image.2 ⟨p, hp, rfl⟩
        have horb₀ : ∃ (e : E) (c : C), p = (e +ᵥ m₀.1, (e + c.1) +ᵥ m₀.2) :=
          Quotient.exact (Quotient.out_eq (Quotient.mk ecSetoid p))
        rw [Finset.sum_eq_single m₀]
        · by_cases hα₀ : α₀ ∈ Y'
          · rw [if_pos ⟨horb₀, hα₀⟩, if_pos ⟨hp, hα₀_iff.1 hα₀⟩]
          · rw [if_neg (fun h => hα₀ h.2), if_neg (fun h => hα₀ (hα₀_iff.2 h.2))]
        · intro m hm hne
          apply if_neg
          intro hcond
          rcases hcond.1 with ⟨e, c, hp_m⟩
          have hrel : ecSetoid.r m m₀ := ecSetoid.iseqv.trans ⟨e, c, hp_m⟩
            (ecSetoid.iseqv.symm horb₀)
          rcases hrel with ⟨e', c', hm₀_m⟩
          exact hS_disj m hm m₀ hm₀ hne e' c' hm₀_m
        · intro hnot; exact absurd hm₀ hnot
      · rw [if_neg (fun h => hp h.1)]
        apply Finset.sum_eq_zero
        intro m hm
        apply if_neg
        intro hcond
        exact hp (hOM_sat (hS_sub m hm) hcond.1)
    rw [hrhs]
    -- Collapse LHS convMul
    unfold convMul
    rw [Finset.sum_eq_single B]
    · -- Collapse ε₁ sum to ε
      have hε₁_sum : ∀ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
          (∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ D),
            if restAgree A B D ε₁ ε₂ ε' then
              basisF A B x₁ y₁ ε A B (p.1, y) ε₁ * basisMod B C D x₀ z₀ α B D (y, p.2) ε₂ *
                ((Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                 (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ))
            else 0) =
          if y ∈ Z p then
            ∑ ε₂ ∈ dualFinset (B ⊓ D),
              if restAgree A B D ε ε₂ ε' ∧
                 (∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
                   ε₂ ⟨u, hB, hD⟩ = α ⟨u, ⟨hB, hC⟩, hD⟩) then
                ((Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                 (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ))
              else 0
          else 0 := by
        intro y _
        have hε_mem : ε ∈ dualFinset (A ⊓ B) := by
          simp [dualFinset]
        rw [Finset.sum_eq_single ε]
        · by_cases hyZ : y ∈ Z p
          · rw [if_pos hyZ]
            rcases (Finset.mem_filter.1 hyZ).2 with ⟨h1, h2⟩
            apply Finset.sum_congr rfl
            intro ε₂ _
            have hbf : basisF A B x₁ y₁ ε A B (p.1, y) ε = 1 := by
              unfold basisF
              rw [dif_pos ⟨rfl, rfl⟩, if_pos ⟨hx₁, hy₁, h1, fun _ _ _ => rfl⟩]
            by_cases hcond : restAgree A B D ε ε₂ ε' ∧
                (∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
                  ε₂ ⟨u, hB, hD⟩ = α ⟨u, ⟨hB, hC⟩, hD⟩)
            · have hbm : basisMod B C D x₀ z₀ α B D (y, p.2) ε₂ = 1 := by
                unfold basisMod
                rw [dif_pos ⟨rfl, rfl⟩, if_pos ⟨hx₀, hz₀, h2, hcond.2⟩]
              rw [if_pos hcond.1, if_pos hcond, hbf, hbm, one_mul, one_mul]
            · rw [if_neg hcond]
              by_cases hr : restAgree A B D ε ε₂ ε'
              · have hnotα : ¬ ∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
                    ε₂ ⟨u, hB, hD⟩ = α ⟨u, ⟨hB, hC⟩, hD⟩ := fun hα => hcond ⟨hr, hα⟩
                have hbm : basisMod B C D x₀ z₀ α B D (y, p.2) ε₂ = 0 := by
                  unfold basisMod
                  rw [dif_pos ⟨rfl, rfl⟩, if_neg (fun h => hnotα h.2.2.2)]
                rw [if_pos hr, hbm, mul_zero, zero_mul]
              · rw [if_neg hr]
          · rw [if_neg hyZ]
            apply Finset.sum_eq_zero
            intro ε₂ _
            by_cases hr : restAgree A B D ε ε₂ ε'
            · rw [if_pos hr]
              have hnot : ¬ (∃ e₁ : E, (p.1, y) = (e₁ +ᵥ x₁, e₁ +ᵥ y₁)) ∨
                  ¬ (∃ (e₂ : E) (c : C), (y, p.2) = (e₂ +ᵥ x₀, (e₂ + c.1) +ᵥ z₀)) := by
                by_contra hboth
                push Not at hboth
                exact hyZ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hboth⟩)
              rcases hnot with hnot1 | hnot2
              · have hbf : basisF A B x₁ y₁ ε A B (p.1, y) ε = 0 := by
                  unfold basisF
                  rw [dif_pos ⟨rfl, rfl⟩, if_neg (fun h => hnot1 h.2.2.1)]
                rw [hbf, zero_mul, zero_mul]
              · have hbm : basisMod B C D x₀ z₀ α B D (y, p.2) ε₂ = 0 := by
                  unfold basisMod
                  rw [dif_pos ⟨rfl, rfl⟩, if_neg (fun h => hnot2 h.2.2.1)]
                rw [hbm, mul_zero, zero_mul]
            · rw [if_neg hr]
        · intro ε₁ _ hne
          apply Finset.sum_eq_zero
          intro ε₂ _
          by_cases hr : restAgree A B D ε₁ ε₂ ε'
          · rw [if_pos hr]
            have hbf : basisF A B x₁ y₁ ε A B (p.1, y) ε₁ = 0 := by
              unfold basisF
              rw [dif_pos ⟨rfl, rfl⟩, if_neg]
              intro hc
              apply hne
              ext ⟨u, hA, hB⟩
              exact hc.2.2.2 u hA hB
            rw [hbf, zero_mul, zero_mul]
          · rw [if_neg hr]
        · intro hnot; exact absurd hε_mem hnot
      rw [Finset.sum_congr rfl hε₁_sum]
      -- Simplify the sum over y to (Z p).card * (inner sum)
      have hZ_sub : Z p ⊆ Finset.univ.filter (fun y : X => stab E y = B) := by
        intro y hy
        rcases (Finset.mem_filter.1 hy).2 with ⟨⟨e₁, h1⟩, _⟩
        have hy1 : y = e₁ +ᵥ y₁ := congrArg Prod.snd h1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hy1, stab_vadd, hy₁]⟩
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hZ_sub,
        Finset.sum_const, nsmul_eq_mul]
      -- Count the ε₂ fiber
      let Fε' := (dualFinset (B ⊓ D)).filter (fun ε₂ =>
        restAgree A B D ε ε₂ ε' ∧
        (∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
          ε₂ ⟨u, hB, hD⟩ = α ⟨u, ⟨hB, hC⟩, hD⟩))
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hcond : p ∈ OM ∧
          (∀ (u : E) (hA : u ∈ A) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
            ε' ⟨u, hA, hD⟩ = ε ⟨u, hA, hB⟩ + α ⟨u, ⟨hB, hC⟩, hD⟩)
      · rw [if_pos hcond]
        -- Show Fε'.card = Klin.card using exists_linearMap_extend_pair
        have hF_nonempty : Fε'.Nonempty := by
          let f₁ : (A ⊓ B ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun u => ε ⟨u.1, u.2.1.1, u.2.1.2⟩ + ε' ⟨u.1, u.2.1.1, u.2.2⟩
              map_add' := fun u v => by
                change ε (⟨u.1, u.2.1.1, u.2.1.2⟩ + ⟨v.1, v.2.1.1, v.2.1.2⟩) +
                    ε' (⟨u.1, u.2.1.1, u.2.2⟩ + ⟨v.1, v.2.1.1, v.2.2⟩) = _
                rw [map_add, map_add]; ring
              map_smul' := fun r u => by
                change ε (r • ⟨u.1, u.2.1.1, u.2.1.2⟩) + ε' (r • ⟨u.1, u.2.1.1, u.2.2⟩) =
                  r * (ε ⟨u.1, u.2.1.1, u.2.1.2⟩ + ε' ⟨u.1, u.2.1.1, u.2.2⟩)
                rw [map_smul, map_smul]; change r * _ + r * _ = _; ring }
          have hle1 : A ⊓ B ⊓ D ≤ B ⊓ D := le_inf (le_trans inf_le_left inf_le_right) inf_le_right
          have hle2 : B ⊓ C ⊓ D ≤ B ⊓ D := le_inf (le_trans inf_le_left inf_le_left) inf_le_right
          rcases exists_linearMap_extend_pair hle1 hle2 f₁ α (fun u hu₁ hu₂ => by
            have he := hcond.2 u hu₁.1.1 hu₁.1.2 hu₂.1.2 hu₁.2
            change ε ⟨u, hu₁.1.1, hu₁.1.2⟩ + ε' ⟨u, hu₁.1.1, hu₁.2⟩ = α ⟨u, ⟨hu₁.1.2, hu₂.1.2⟩, hu₁.2⟩
            rw [he, ← add_assoc, add_self_zmod2, zero_add]) with ⟨g, hg1, hg2⟩
          refine ⟨g, Finset.mem_filter.2 ⟨by simp [dualFinset], ?_, fun u hB hC hD => hg2 u ⟨⟨hB, hC⟩, hD⟩⟩⟩
          intro u hA hB hD
          have hgu := hg1 u ⟨⟨hA, hB⟩, hD⟩
          change ε ⟨u, hA, hB⟩ + g ⟨u, hB, hD⟩ + ε' ⟨u, hA, hD⟩ = 0
          rw [hgu]
          change ε ⟨u, hA, hB⟩ + (ε ⟨u, hA, hB⟩ + ε' ⟨u, hA, hD⟩) + ε' ⟨u, hA, hD⟩ = 0
          have : ε ⟨u, hA, hB⟩ + (ε ⟨u, hA, hB⟩ + ε' ⟨u, hA, hD⟩) + ε' ⟨u, hA, hD⟩ =
              (ε ⟨u, hA, hB⟩ + ε ⟨u, hA, hB⟩) + (ε' ⟨u, hA, hD⟩ + ε' ⟨u, hA, hD⟩) := by ring
          rw [this, add_self_zmod2, add_self_zmod2, add_zero]
        rcases hF_nonempty with ⟨ε₂₀, hε₂₀⟩
        have hε₂₀_cond := (Finset.mem_filter.1 hε₂₀).2
        have hcard_eq : Fε'.card = Klin.card := by
          apply Finset.card_bij (fun ε₂ _ => ε₂ + ε₂₀)
          · intro ε₂ hε₂
            have hε₂_cond := (Finset.mem_filter.1 hε₂).2
            refine Finset.mem_filter.2 ⟨by simp [dualFinset], ?_, ?_⟩
            · intro u hA hB hD
              have h1 := hε₂_cond.1 u hA hB hD
              have h2 := hε₂₀_cond.1 u hA hB hD
              change ε₂ ⟨u, hB, hD⟩ + ε₂₀ ⟨u, hB, hD⟩ = 0
              have hsum := congrArg (fun t => t + 0) (congrArg₂ (· + ·) h1 h2)
              have hl : ε ⟨u, hA, hB⟩ + ε₂ ⟨u, hB, hD⟩ + ε' ⟨u, hA, hD⟩ +
                  (ε ⟨u, hA, hB⟩ + ε₂₀ ⟨u, hB, hD⟩ + ε' ⟨u, hA, hD⟩) + 0 =
                  ε₂ ⟨u, hB, hD⟩ + ε₂₀ ⟨u, hB, hD⟩ := by
                have : ε ⟨u, hA, hB⟩ + ε₂ ⟨u, hB, hD⟩ + ε' ⟨u, hA, hD⟩ +
                    (ε ⟨u, hA, hB⟩ + ε₂₀ ⟨u, hB, hD⟩ + ε' ⟨u, hA, hD⟩) + 0 =
                    (ε₂ ⟨u, hB, hD⟩ + ε₂₀ ⟨u, hB, hD⟩) +
                    (ε ⟨u, hA, hB⟩ + ε ⟨u, hA, hB⟩) + (ε' ⟨u, hA, hD⟩ + ε' ⟨u, hA, hD⟩) := by ring
                rw [this, add_self_zmod2, add_self_zmod2, add_zero, add_zero]
              simpa [hl] using hsum
            · intro u hB hC hD
              change ε₂ ⟨u, hB, hD⟩ + ε₂₀ ⟨u, hB, hD⟩ = 0
              rw [hε₂_cond.2 u hB hC hD, hε₂₀_cond.2 u hB hC hD, add_self_zmod2]
          · intro a _ b _ hab
            have h1 := congrArg (fun f => f + ε₂₀) hab
            ext u
            have h2 := congrArg (fun f : (B ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 => f u) h1
            change a u + ε₂₀ u + ε₂₀ u = b u + ε₂₀ u + ε₂₀ u at h2
            simpa [add_assoc, add_self_zmod2] using h2
          · intro δ hδ
            have hδ_cond := (Finset.mem_filter.1 hδ).2
            refine ⟨δ + ε₂₀, Finset.mem_filter.2 ⟨by simp [dualFinset], ?_, ?_⟩, ?_⟩
            · intro u hA hB hD
              change ε ⟨u, hA, hB⟩ + (δ ⟨u, hB, hD⟩ + ε₂₀ ⟨u, hB, hD⟩) + ε' ⟨u, hA, hD⟩ = 0
              rw [hδ_cond.1 u hA hB hD, zero_add]
              exact hε₂₀_cond.1 u hA hB hD
            · intro u hB hC hD
              change δ ⟨u, hB, hD⟩ + ε₂₀ ⟨u, hB, hD⟩ = α ⟨u, ⟨hB, hC⟩, hD⟩
              rw [hδ_cond.2 u hB hC hD, zero_add]
              exact hε₂₀_cond.2 u hB hC hD
            · ext u
              change δ u + ε₂₀ u + ε₂₀ u = δ u
              rw [add_assoc, add_self_zmod2, add_zero]
        rw [hcard_eq]
        have hz := hZ_ratio p hcond.1
        calc
          ((Z p).card : ℂ) * ((Klin.card : ℂ) *
              ((Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
               (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)))
            = ((Z p).card : ℂ) *
                ((Nat.card (A ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                 (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ)) * (Klin.card : ℂ) := by ring
          _ = (NZ : ℂ) * (Klin.card : ℂ) := by rw [hz]
          _ = (N : ℂ) := by simp [N]
      · rw [if_neg hcond]
        by_cases hp : p ∈ OM
        · have hnot_agree : ¬ ∀ (u : E) (hA : u ∈ A) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
              ε' ⟨u, hA, hD⟩ = ε ⟨u, hA, hB⟩ + α ⟨u, ⟨hB, hC⟩, hD⟩ :=
            fun ha => hcond ⟨hp, ha⟩
          have hF_empty : Fε' = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ε₂ hε₂
            have hε₂_cond := (Finset.mem_filter.1 hε₂).2
            apply hnot_agree
            intro u hA hB hC hD
            have h1 := hε₂_cond.1 u hA hB hD
            have h2 := hε₂_cond.2 u hB hC hD
            rw [h2] at h1
            have h3 := congrArg (fun t => t + ε' ⟨u, hA, hD⟩) h1
            simpa [add_assoc, add_self_zmod2] using h3.symm
          change ((Z p).card : ℂ) * ((Fε'.card : ℂ) * _) = 0
          rw [hF_empty]
          simp
        · have hZ_empty : Z p = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨y, hy⟩⟩)
          rw [hZ_empty]
          simp
    · intro B' _ hne
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro ε₁ _
      apply Finset.sum_eq_zero
      intro ε₂ _
      by_cases hr : restAgree A B' D ε₁ ε₂ ε'
      · rw [if_pos hr]
        have hbf : basisF A B x₁ y₁ ε A B' (p.1, y) ε₁ = 0 := by
          unfold basisF
          exact dif_neg (fun h => hne h.2)
        rw [hbf, zero_mul, zero_mul]
      · rw [if_neg hr]
    · intro hnot
      exact absurd (by simp [subFinset]) hnot
  · -- A' ≠ A ∨ D' ≠ D: both sides vanish
    have hnotAD : A' ≠ A ∨ D' ≠ D := by
      by_contra hall
      push Not at hall
      exact hAD hall
    have hrhs0 : (∑ m ∈ S, ∑ α' ∈ Y', (N : ℂ) * basisMod A C D m.1 m.2 α' A' D' p ε') = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      apply Finset.sum_eq_zero
      intro α' _
      unfold basisMod
      rw [dif_neg hAD, mul_zero]
    rw [hrhs0]
    unfold convMul
    apply Finset.sum_eq_zero
    intro B' _
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro ε₁ _
    apply Finset.sum_eq_zero
    intro ε₂ _
    by_cases hr : restAgree A' B' D' ε₁ ε₂ ε'
    · rw [if_pos hr]
      rcases hnotAD with hneA | hneD
      · have hbf : basisF A B x₁ y₁ ε A' B' (p.1, y) ε₁ = 0 := by
          unfold basisF
          exact dif_neg (fun h => hneA h.1)
        rw [hbf, zero_mul, zero_mul]
      · have hbm : basisMod B C D x₀ z₀ α B' D' (y, p.2) ε₂ = 0 := by
          unfold basisMod
          exact dif_neg (fun h => hneD h.2)
        rw [hbm, mul_zero, zero_mul]
    · rw [if_neg hr]

theorem part2_lusztig_thm16_positivity :
    ∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (A B C D : Submodule (ZMod 2) E)
        (x₁ y₁ x₀ z₀ : X)
        (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
        (α : (B ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
      stab E x₁ = A → stab E y₁ = B → stab E x₀ = B → stab E z₀ = D →
      IsFElement (basisF A B x₁ y₁ ε) ∧
      IsFElement (basisMod B C D x₀ z₀ α) ∧
      (Nat.card {p : X × X | ∃ (e : E) (c : C), p = (e +ᵥ x₀, (e + c.1) +ᵥ z₀)} *
        Nat.card (tripleStab B C D) = Nat.card E * Nat.card C) ∧
      (∃ (N : ℕ) (S : Finset (X × X))
          (Y' : Finset ((A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)),
        (∀ m ∈ S, stab E m.1 = A ∧ stab E m.2 = D ∧ ∃ e : E, m.2 = e +ᵥ z₀) ∧
        (∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ →
          ∀ (e : E) (c : C), m₂ ≠ (e +ᵥ m₁.1, (e + c.1) +ᵥ m₁.2)) ∧
        convMul (basisF A B x₁ y₁ ε) (basisMod B C D x₀ z₀ α) =
          fun A' D' p ε' =>
            ∑ m ∈ S, ∑ α' ∈ Y', (N : ℂ) * basisMod A C D m.1 m.2 α' A' D' p ε') :=
  fun A B C D x₁ y₁ x₀ z₀ ε α hx₁ hy₁ hx₀ hz₀ =>
    ⟨isFElement_basisF A B x₁ y₁ ε,
     isFElement_basisMod B C D x₀ z₀ α,
     orbit_size_formula B C D x₀ z₀ hx₀ hz₀,
     lusztig_thm16_positivity_aux A B C D x₁ y₁ x₀ z₀ ε α hx₁ hy₁ hx₀ hz₀⟩

end OMA.S_arxiv_2510_21499.Part2

end Part2Section

-- ==================== PART 3 ====================
section Part3Section

namespace OMA.S_arxiv_2510_21499.Part3

open OMA.S_arxiv_2510_21499

private lemma add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (e : E) :
    e + e = 0 := by
  have h : ((1 : ZMod 2) + 1) • e = 0 := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, zero_smul]
  simpa [add_smul] using h

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + (b + b) := by rw [add_self_zmod2, add_zero]
      _ = (a + b) + b := by rw [add_assoc]
      _ = b := by rw [h, zero_add]
  · intro h
    subst h
    exact add_self_zmod2 a

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x : X) : stab E (e +ᵥ x) = stab E x := by
  ext u
  change u +ᵥ (e +ᵥ x) = e +ᵥ x ↔ u +ᵥ x = x
  rw [← add_vadd, add_comm u e, add_vadd]
  constructor
  · intro h
    have h' := congrArg (fun z => e +ᵥ z) h
    simpa only [← add_vadd, ← add_assoc, add_self_zmod2, zero_add, zero_vadd] using h'
  · intro h
    rw [h]

private lemma vadd_eq_vadd_iff_stab {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e₁ e₂ : E) (x : X) :
    e₁ +ᵥ x = e₂ +ᵥ x ↔ e₁ + e₂ ∈ stab E x := by
  change e₁ +ᵥ x = e₂ +ᵥ x ↔ (e₁ + e₂) +ᵥ x = x
  constructor
  · intro h
    rw [add_vadd, ← h, ← add_vadd, add_self_zmod2, zero_vadd]
  · intro h
    have h' := congrArg (fun z => e₂ +ᵥ z) h
    simpa only [← add_vadd, add_comm e₂ (e₁ + e₂), add_assoc, add_self_zmod2, add_zero] using h'

private lemma mem_subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) : A ∈ subFinset E := by
  simp [subFinset]

private lemma mem_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) (ε : A →ₗ[ZMod 2] ZMod 2) : ε ∈ dualFinset A := by
  simp [dualFinset]

private lemma card_sub_pos {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : 0 < Nat.card M := by
  have : Nonempty M := ⟨⟨0, M.zero_mem⟩⟩
  exact Nat.card_pos

private lemma card_sub_ne_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : (Nat.card M : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_sub_pos M))

private lemma card_E_ne_zero {E : Type*} [AddCommGroup E] [Fintype E] :
    (Nat.card E : ℂ) ≠ 0 := by
  have : Nonempty E := ⟨0⟩
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)

private lemma card_tripleStab_ne_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (B C D : Submodule (ZMod 2) E) : (Nat.card (tripleStab B C D) : ℂ) ≠ 0 := by
  have : Nonempty (tripleStab B C D) :=
    ⟨⟨(0, 0, 0), B.zero_mem, C.zero_mem, D.zero_mem, by simp⟩⟩
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)

private lemma card_dualFinset_eq_card {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : (dualFinset M).card = Nat.card M := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype (M →ₗ[ZMod 2] ZMod 2) := (dualFinset M).fintypeCoeSort.ofBijective
    (f := fun x => x.1) ⟨fun _ _ h => Subtype.ext h, fun f => ⟨⟨f, mem_dualFinset M f⟩, rfl⟩⟩
  have hcard : (dualFinset M).card = Nat.card (M →ₗ[ZMod 2] ZMod 2) := by
    rw [Nat.card_eq_fintype_card]
    have hset : dualFinset M = Finset.univ := by
      ext f
      simp [mem_dualFinset]
    rw [hset, Finset.card_univ]
  rw [hcard]
  let b := Module.Basis.ofVectorSpace (ZMod 2) M
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) M) :=
    Finite.of_injective b b.injective
  have e₁ : (M →ₗ[ZMod 2] ZMod 2) ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) M → ZMod 2) :=
    (b.constr (ZMod 2)).toEquiv.symm
  have e₂ : M ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) M → ZMod 2) :=
    b.equivFun.toEquiv
  exact Nat.card_congr (e₁.trans e₂.symm)

private lemma orbit_card_mul_stab {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (x₀ : X) (S : Submodule (ZMod 2) E) (hS : stab E x₀ = S) :
    ((Finset.univ.filter (fun x : X => ∃ e : E, x = e +ᵥ x₀)).card : ℕ) * Nat.card S =
      Nat.card E := by
  classical
  let orb : Finset X := Finset.univ.filter (fun x : X => ∃ e : E, x = e +ᵥ x₀)
  have hmaps : ∀ e ∈ (Finset.univ : Finset E), e +ᵥ x₀ ∈ orb := by
    intro e _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, rfl⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun e : E => e +ᵥ x₀)
    (s := (Finset.univ : Finset E)) (t := orb) hmaps
  have hfib_eq : ∀ x ∈ orb,
      (Finset.univ.filter (fun e : E => e +ᵥ x₀ = x)).card = Nat.card S := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨e₀, rfl⟩
    have hcard_S : Nat.card S = (Finset.univ.filter (fun u : E => u ∈ S)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_S]
    apply Finset.card_bij (fun e _ => e + e₀)
    · intro e he
      have he' : e +ᵥ x₀ = e₀ +ᵥ x₀ := (Finset.mem_filter.mp he).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hS]
      exact (vadd_eq_vadd_iff_stab e e₀ x₀).mp he'
    · intro e₁ _ e₂ _ h
      have h' := congrArg (fun u => u + e₀) h
      simpa only [add_assoc, add_self_zmod2, add_zero] using h'
    · intro u hu
      have huS : u ∈ S := (Finset.mem_filter.mp hu).2
      refine ⟨u + e₀, ?_, by rw [add_assoc, add_self_zmod2, add_zero]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [vadd_eq_vadd_iff_stab, add_assoc, add_self_zmod2, add_zero, hS]
      exact huS
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul] at hfib
  rw [← hfib, Finset.card_univ, Nat.card_eq_fintype_card]

private lemma card_tripleStab_mul_sup {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E]
    (B C D : Submodule (ZMod 2) E) :
    Nat.card (tripleStab B C D) * Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) =
      Nat.card B * Nat.card C * Nat.card D := by
  classical
  let sBCD : Finset (E × E × E) :=
    Finset.univ.filter (fun t : E × E × E => t.1 ∈ B ∧ t.2.1 ∈ C ∧ t.2.2 ∈ D)
  let sSup : Finset E := Finset.univ.filter (fun u : E => u ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E))
  have hmaps : ∀ t ∈ sBCD, t.1 + t.2.1 + t.2.2 ∈ sSup := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hB, hC, hD⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left
      (Submodule.add_mem _ (Submodule.mem_sup_left hB) (Submodule.mem_sup_right hC)))
      (Submodule.mem_sup_right hD)
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun t : E × E × E => t.1 + t.2.1 + t.2.2) (s := sBCD) (t := sSup) hmaps
  have hfib_eq : ∀ u ∈ sSup,
      (sBCD.filter (fun t : E × E × E => t.1 + t.2.1 + t.2.2 = u)).card =
        Nat.card (tripleStab B C D) := by
    intro u hu
    have huSup : u ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) := (Finset.mem_filter.mp hu).2
    rcases Submodule.mem_sup.mp huSup with ⟨bc, hbc, d₀, hd₀, hbcd⟩
    rcases Submodule.mem_sup.mp hbc with ⟨b₀, hb₀, c₀, hc₀, rfl⟩
    have hcard_U : Nat.card (tripleStab B C D) =
        (Finset.univ.filter (fun t : E × E × E => t ∈ tripleStab B C D)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_U]
    apply Finset.card_bij (fun t _ => (t.1 + b₀, t.2.1 + c₀, t.2.2 + d₀))
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htBCD, htu⟩
      rcases (Finset.mem_filter.mp htBCD).2 with ⟨htB, htC, htD⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, B.add_mem htB hb₀, C.add_mem htC hc₀, D.add_mem htD hd₀, ?_⟩
      calc
        t.1 + b₀ + (t.2.1 + c₀) + (t.2.2 + d₀)
          = (t.1 + t.2.1 + t.2.2) + (b₀ + c₀ + d₀) := by abel
        _ = u + u := by rw [htu, hbcd]
        _ = 0 := add_self_zmod2 u
    · intro t₁ _ t₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h23⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      have h1' : t₁.1 = t₂.1 := by
        have := congrArg (fun v => v + b₀) h1
        simpa only [add_assoc, add_self_zmod2, add_zero] using this
      have h2' : t₁.2.1 = t₂.2.1 := by
        have := congrArg (fun v => v + c₀) h2
        simpa only [add_assoc, add_self_zmod2, add_zero] using this
      have h3' : t₁.2.2 = t₂.2.2 := by
        have := congrArg (fun v => v + d₀) h3
        simpa only [add_assoc, add_self_zmod2, add_zero] using this
      exact Prod.ext h1' (Prod.ext h2' h3')
    · intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨htB, htC, htD, htsum⟩
      refine ⟨(t.1 + b₀, t.2.1 + c₀, t.2.2 + d₀), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          B.add_mem htB hb₀, C.add_mem htC hc₀, D.add_mem htD hd₀⟩, ?_⟩
        calc
          t.1 + b₀ + (t.2.1 + c₀) + (t.2.2 + d₀)
            = (t.1 + t.2.1 + t.2.2) + (b₀ + c₀ + d₀) := by abel
          _ = 0 + u := by rw [htsum, hbcd]
          _ = u := zero_add u
      · exact Prod.ext (by dsimp only; rw [add_assoc, add_self_zmod2, add_zero])
          (Prod.ext (by dsimp only; rw [add_assoc, add_self_zmod2, add_zero])
            (by dsimp only; rw [add_assoc, add_self_zmod2, add_zero]))
  rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul] at hfib
  have hsSup : sSup.card = Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsBCD : sBCD.card = Nat.card B * Nat.card C * Nat.card D := by
    have h1 : sBCD = (Finset.univ.filter (fun b : E => b ∈ B)) ×ˢ
        ((Finset.univ.filter (fun c : E => c ∈ C)) ×ˢ
         (Finset.univ.filter (fun d : E => d ∈ D))) := by
      ext ⟨b, c, d⟩
      simp [sBCD]
    rw [h1, Finset.card_product, Finset.card_product, ← mul_assoc]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsBCD, hsSup] at hfib
  rw [mul_comm, ← hfib]

private lemma mem_sup_three_iff {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (B C D : Submodule (ZMod 2) E) (x z : X) (hx : stab E x = B) (hz : stab E z = D) (e : E) :
    (∃ (e₂ : E) (c : C), e +ᵥ x = e₂ +ᵥ x ∧ z = (e₂ + c.1) +ᵥ z) ↔
      e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) := by
  constructor
  · rintro ⟨e₂, ⟨c, hc⟩, hx2, hz2⟩
    have hB : e + e₂ ∈ B := by
      rw [← hx]
      exact (vadd_eq_vadd_iff_stab e e₂ x).mp hx2
    have hD : e₂ + c ∈ D := by
      rw [← hz]
      exact hz2.symm
    have heq : e = ((e + e₂) + c) + (e₂ + c) := by
      symm
      calc
        ((e + e₂) + c) + (e₂ + c) = e + (e₂ + e₂) + (c + c) := by abel
        _ = e := by rw [add_self_zmod2, add_self_zmod2, add_zero, add_zero]
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left hB)
        (Submodule.mem_sup_right hc)))
      (Submodule.mem_sup_right hD)
  · intro he
    rcases Submodule.mem_sup.mp he with ⟨bc, hbc, d, hd, rfl⟩
    rcases Submodule.mem_sup.mp hbc with ⟨b, hb, c, hc, rfl⟩
    refine ⟨c + d, ⟨c, hc⟩, ?_, ?_⟩
    · rw [vadd_eq_vadd_iff_stab, hx]
      have h1 : (b + c + d) + (c + d) = b := by
        calc
          (b + c + d) + (c + d) = b + (c + c) + (d + d) := by abel
          _ = b := by rw [add_self_zmod2, add_self_zmod2, add_zero, add_zero]
      rw [h1]
      exact hb
    · have h2 : c + d + c = d := by
        calc
          c + d + c = (c + c) + d := by abel
          _ = d := by rw [add_self_zmod2, zero_add]
      rw [h2]
      rw [← hz] at hd
      exact hd.symm

private lemma modTrace_disjoint_orbits {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (A B C D : Submodule (ZMod 2) E) (x₁ y₁ z₀ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hdisj : ¬ ∃ e : E, y₁ = e +ᵥ x₁) :
    modTrace (basisF A B x₁ y₁ ε) C D z₀ = 0 := by
  classical
  unfold modTrace
  apply Finset.sum_eq_zero
  intro B' _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro z _
  apply Finset.sum_eq_zero
  intro ε₀ _
  dsimp only
  have hconv : convMul (basisF A B x₁ y₁ ε)
      (basisMod B' C D x z
        { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
          map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
          map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ })
      B' D (x, z) ε₀ = 0 := by
    unfold convMul
    apply Finset.sum_eq_zero
    intro B'' _
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro ε₁ _
    apply Finset.sum_eq_zero
    intro ε₂ _
    split_ifs with hrest
    · by_cases h1 : basisF A B x₁ y₁ ε B' B'' (x, y) ε₁ = 0
      · rw [h1, zero_mul, zero_mul]
      · by_cases h2 : basisMod B' C D x z
            { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
              map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
              map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
            B'' D (y, z) ε₂ = 0
        · rw [h2, mul_zero, zero_mul]
        · exfalso
          unfold basisF at h1
          unfold basisMod at h2
          split_ifs at h1 with hAB' hcond1
          · split_ifs at h2 with hBB'' hcond2
            · rcases hcond1.2.2.1 with ⟨e₁, he₁⟩
              rcases Prod.mk.inj he₁ with ⟨hx, hy⟩
              rcases hcond2.2.2.1 with ⟨e₂, c, he₂⟩
              rcases Prod.mk.inj he₂ with ⟨hy2, _⟩
              apply hdisj
              refine ⟨e₂, ?_⟩
              have hxy : e₁ +ᵥ y₁ = e₁ +ᵥ (e₂ +ᵥ x₁) := by
                rw [← hy, hy2, hx, ← add_vadd, add_comm e₂ e₁, add_vadd]
              have hcancel := congrArg (fun w => e₁ +ᵥ w) hxy
              simpa only [← add_vadd, ← add_assoc, add_self_zmod2, zero_add, zero_vadd] using hcancel
            · exact h2 rfl
            · exact h2 rfl
          · exact h1 rfl
          · exact h1 rfl
    · rfl
  rw [hconv, zero_div]

open scoped Classical in
private lemma convMul_basisF_basisMod_diag {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (B C D : Submodule (ZMod 2) E) (x₁ x z : X) (e : E)
    (ε : (B ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₀ : (B ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx₁ : stab E x₁ = B) (hx : stab E x = B) (hz : stab E z = D) :
    let α : (B ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
        map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
        map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
    convMul (basisF B B x₁ (e +ᵥ x₁) ε) (basisMod B C D x z α) B D (x, z) ε₀ =
      if (∃ e₁ : E, x = e₁ +ᵥ x₁) ∧
         e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) ∧
         (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0)
      then 1 else 0 := by
  classical
  intro α
  have hy₁ : stab E (e +ᵥ x₁) = B := by rw [stab_vadd, hx₁]
  unfold convMul
  rw [Finset.sum_eq_single B]
  · have hratio : ((Nat.card (B ⊓ B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
        (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ)) = 1 := by
      have hinf : (B ⊓ B ⊓ D : Submodule (ZMod 2) E) = B ⊓ D := by simp
      rw [hinf, div_self (card_sub_ne_zero (B ⊓ D))]
    simp_rw [hratio, mul_one]
    have hy_mem : e +ᵥ x ∈ Finset.univ.filter (fun y : X => stab E y = B) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [stab_vadd, hx]⟩
    rw [Finset.sum_eq_single (e +ᵥ x)]
    · rw [Finset.sum_eq_single ε]
      · let ε₂star : (B ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun u => ε ⟨u.1, u.2.1, u.2.1⟩ + ε₀ u
            map_add' := fun u v => by
              have h1 : (⟨(u + v).1, (u + v).2.1, (u + v).2.1⟩ : (B ⊓ B : Submodule (ZMod 2) E)) =
                  ⟨u.1, u.2.1, u.2.1⟩ + ⟨v.1, v.2.1, v.2.1⟩ := rfl
              rw [h1, map_add, map_add]
              abel
            map_smul' := fun r u => by
              have h1 : (⟨(r • u).1, (r • u).2.1, (r • u).2.1⟩ : (B ⊓ B : Submodule (ZMod 2) E)) =
                  r • ⟨u.1, u.2.1, u.2.1⟩ := rfl
              simp only [RingHom.id_apply]
              rw [h1, map_smul, map_smul, smul_add] }
        rw [Finset.sum_eq_single ε₂star]
        · have hrest : restAgree B B D ε ε₂star ε₀ := by
            intro u hB _ hD
            change ε ⟨u, hB, hB⟩ + (ε ⟨u, hB, hB⟩ + ε₀ ⟨u, hB, hD⟩) + ε₀ ⟨u, hB, hD⟩ = 0
            calc
              ε ⟨u, hB, hB⟩ + (ε ⟨u, hB, hB⟩ + ε₀ ⟨u, hB, hD⟩) + ε₀ ⟨u, hB, hD⟩
                = (ε ⟨u, hB, hB⟩ + ε ⟨u, hB, hB⟩) + (ε₀ ⟨u, hB, hD⟩ + ε₀ ⟨u, hB, hD⟩) := by abel
              _ = 0 := by rw [add_self_zmod2, add_self_zmod2, add_zero]
          rw [if_pos hrest]
          have horb1 : (∃ e₁ : E, (x, e +ᵥ x) = (e₁ +ᵥ x₁, e₁ +ᵥ (e +ᵥ x₁))) ↔
              ∃ e₁ : E, x = e₁ +ᵥ x₁ := by
            constructor
            · rintro ⟨e₁, he₁⟩
              exact ⟨e₁, (Prod.mk.inj he₁).1⟩
            · rintro ⟨e₁, rfl⟩
              refine ⟨e₁, Prod.ext rfl ?_⟩
              rw [← add_vadd, add_comm e e₁, add_vadd]
          have horb2 : (∃ (e₂ : E) (c : C), (e +ᵥ x, z) = (e₂ +ᵥ x, (e₂ + c.1) +ᵥ z)) ↔
              e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) := by
            rw [← mem_sup_three_iff B C D x z hx hz e]
            constructor
            · rintro ⟨e₂, c, h⟩
              exact ⟨e₂, c, Prod.mk.inj h⟩
            · rintro ⟨e₂, c, h1, h2⟩
              exact ⟨e₂, c, Prod.ext h1 h2⟩
          have hlin : (∀ (u : E) (hB : u ∈ B) (hC : u ∈ C) (hD : u ∈ D),
                ε₂star ⟨u, hB, hD⟩ = α ⟨u, ⟨hB, hC⟩, hD⟩) ↔
              (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0) := by
            constructor
            · intro h u hB hC hD
              have hu := h u hB hC hD
              change ε ⟨u, hB, hB⟩ + ε₀ ⟨u, hB, hD⟩ = ε₀ ⟨u, hB, hD⟩ at hu
              have hu' := congrArg (fun v => v + ε₀ ⟨u, hB, hD⟩) hu
              simpa only [add_assoc, add_self_zmod2, add_zero] using hu'
            · intro h u hB hC hD
              change ε ⟨u, hB, hB⟩ + ε₀ ⟨u, hB, hD⟩ = ε₀ ⟨u, hB, hD⟩
              rw [h u hB hC hD, zero_add]
          unfold basisF basisMod
          rw [dif_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩]
          simp only [hx₁, hy₁, hx, hz, true_and, horb1, horb2, hlin]
          by_cases h1 : ∃ e₁ : E, x = e₁ +ᵥ x₁
          · by_cases h2 : e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E)
            · simp [h1, h2]
            · simp [h1, h2]
          · simp [h1]
        · intro ε₂ _ hne
          rw [if_neg]
          intro hrest
          apply hne
          ext ⟨u, hB, hD⟩
          have hu := hrest u hB hB hD
          change ε ⟨u, hB, hB⟩ + ε₂ ⟨u, hB, hD⟩ + ε₀ ⟨u, hB, hD⟩ = 0 at hu
          have h1 : ε₂ ⟨u, hB, hD⟩ + (ε ⟨u, hB, hB⟩ + ε₀ ⟨u, hB, hD⟩) = 0 := by
            calc
              ε₂ ⟨u, hB, hD⟩ + (ε ⟨u, hB, hB⟩ + ε₀ ⟨u, hB, hD⟩)
                = ε ⟨u, hB, hB⟩ + ε₂ ⟨u, hB, hD⟩ + ε₀ ⟨u, hB, hD⟩ := by abel
              _ = 0 := hu
          exact (zmod2_add_eq_zero_iff _ _).mp h1
        · intro h; exact absurd (mem_dualFinset (B ⊓ D) ε₂star) h
      · intro ε₁ _ hne
        apply Finset.sum_eq_zero
        intro ε₂ _
        split_ifs
        · have h0 : basisF B B x₁ (e +ᵥ x₁) ε B B (x, e +ᵥ x) ε₁ = 0 := by
            unfold basisF
            rw [dif_pos ⟨rfl, rfl⟩, if_neg]
            intro hc
            apply hne
            ext ⟨u, hB₁, hB₂⟩
            exact hc.2.2.2 u hB₁ hB₂
          rw [h0, zero_mul]
        · rfl
      · intro h; exact absurd (mem_dualFinset (B ⊓ B) ε) h
    · intro y _ hne
      apply Finset.sum_eq_zero
      intro ε₁ _
      apply Finset.sum_eq_zero
      intro ε₂ _
      split_ifs
      · have h0 : basisF B B x₁ (e +ᵥ x₁) ε B B (x, y) ε₁ = 0 := by
          unfold basisF
          rw [dif_pos ⟨rfl, rfl⟩, if_neg]
          intro hc
          rcases hc.2.2.1 with ⟨e₁, he₁⟩
          rcases Prod.mk.inj he₁ with ⟨hx1, hy1⟩
          apply hne
          rw [hy1, hx1, ← add_vadd, add_comm e₁ e, add_vadd]
        rw [h0, zero_mul]
      · rfl
    · intro h; exact absurd hy_mem h
  · intro B'' _ hne
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro ε₁ _
    apply Finset.sum_eq_zero
    intro ε₂ _
    split_ifs
    · have h0 : basisF B B x₁ (e +ᵥ x₁) ε B B'' (x, y) ε₁ = 0 := by
        unfold basisF
        rw [dif_neg]
        intro h
        exact hne h.2
      rw [h0, zero_mul, zero_mul]
    · rfl
  · intro h; exact absurd (mem_subFinset B) h

open scoped Classical in
private lemma modTrace_same_orbit {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (B C D : Submodule (ZMod 2) E) (x₁ z₀ : X) (e : E)
    (ε : (B ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx₁ : stab E x₁ = B) (hz₀ : stab E z₀ = D) :
    modTrace (basisF B B x₁ (e +ᵥ x₁) ε) C D z₀ =
      if e ∈ B ⊔ C ⊔ D ∧
         (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0) then
        ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
          (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)
      else 0 := by
  classical
  unfold modTrace
  rw [Finset.sum_eq_single B]
  · set w : ℂ :=
      ((Nat.card E : ℂ) * (Nat.card C : ℂ) / (Nat.card (tripleStab B C D) : ℂ)) *
      ((Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) /
       (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ))
    have hinner : ∀ x ∈ Finset.univ.filter (fun x : X => stab E x = B),
        ∀ z ∈ Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀),
        ∀ ε₀ ∈ dualFinset (B ⊓ D),
        convMul (basisF B B x₁ (e +ᵥ x₁) ε)
          (basisMod B C D x z
            { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
              map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
              map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ })
          B D (x, z) ε₀ / w =
          if (∃ e₁ : E, x = e₁ +ᵥ x₁) ∧
             e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) ∧
             (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0)
          then 1 / w else 0 := by
      intro x hx z hz ε₀ _
      have hxB : stab E x = B := (Finset.mem_filter.mp hx).2
      have hzD : stab E z = D := by
        rcases (Finset.mem_filter.mp hz).2 with ⟨e', rfl⟩
        rw [stab_vadd, hz₀]
      rw [convMul_basisF_basisMod_diag B C D x₁ x z e ε ε₀ hx₁ hxB hzD]
      split_ifs <;> simp
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B),
          ∑ z ∈ Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀),
            ∑ ε₀ ∈ dualFinset (B ⊓ D),
              convMul (basisF B B x₁ (e +ᵥ x₁) ε)
                (basisMod B C D x z
                  { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
                    map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
                    map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ })
                B D (x, z) ε₀ / w =
        ∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B),
          ∑ z ∈ Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀),
            ∑ _ε₀ ∈ dualFinset (B ⊓ D),
              if (∃ e₁ : E, x = e₁ +ᵥ x₁) ∧
                 e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) ∧
                 (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0)
              then 1 / w else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro ε₀ hε₀
      exact hinner x hx z hz ε₀ hε₀
    rw [hsum_eq]
    by_cases hcond : e ∈ B ⊔ C ⊔ D ∧
        (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0)
    · rw [if_pos hcond]
      have hsimp_ite :
          (∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B),
            ∑ z ∈ Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀),
              ∑ _ε₀ ∈ dualFinset (B ⊓ D),
                if (∃ e₁ : E, x = e₁ +ᵥ x₁) ∧
                   e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) ∧
                   (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0)
                then 1 / w else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B),
            if ∃ e₁ : E, x = e₁ +ᵥ x₁ then
              ((Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀)).card : ℂ) *
                (((dualFinset (B ⊓ D)).card : ℂ) * (1 / w))
            else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx1 : ∃ e₁ : E, x = e₁ +ᵥ x₁
        · rw [if_pos hx1]
          have hite : ∀ z ∈ Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀),
              ∀ ε₀ ∈ dualFinset (B ⊓ D),
              (if (∃ e₁ : E, x = e₁ +ᵥ x₁) ∧
                  e ∈ (B ⊔ C ⊔ D : Submodule (ZMod 2) E) ∧
                  (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0)
               then 1 / w else 0) = 1 / w :=
            fun _ _ _ _ => if_pos ⟨hx1, hcond.1, hcond.2⟩
          rw [Finset.sum_congr rfl (fun z hz =>
            Finset.sum_congr rfl (fun ε₀ hε₀ => hite z hz ε₀ hε₀))]
          simp only [Finset.sum_const, nsmul_eq_mul]
        · rw [if_neg hx1]
          apply Finset.sum_eq_zero
          intro z _
          apply Finset.sum_eq_zero
          intro ε₀ _
          exact if_neg (fun h => hx1 h.1)
      rw [hsimp_ite]
      have hfilter_sub :
          (Finset.univ.filter (fun x : X => stab E x = B)).filter
            (fun x : X => ∃ e₁ : E, x = e₁ +ᵥ x₁) =
          Finset.univ.filter (fun x : X => ∃ e₁ : E, x = e₁ +ᵥ x₁) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro ⟨e₁, rfl⟩
        rw [stab_vadd, hx₁]
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilter_sub,
        Finset.sum_const, nsmul_eq_mul]
      rw [card_dualFinset_eq_card]
      have horb1 : ((Finset.univ.filter (fun x : X => ∃ e₁ : E, x = e₁ +ᵥ x₁)).card : ℂ) *
          (Nat.card B : ℂ) = (Nat.card E : ℂ) := by
        exact_mod_cast orbit_card_mul_stab x₁ B hx₁
      have horb2 : ((Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀)).card : ℂ) *
          (Nat.card D : ℂ) = (Nat.card E : ℂ) := by
        exact_mod_cast orbit_card_mul_stab z₀ D hz₀
      have htrip : (Nat.card (tripleStab B C D) : ℂ) *
          (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) =
          (Nat.card B : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) := by
        exact_mod_cast card_tripleStab_mul_sup B C D
      have hB0 : (Nat.card B : ℂ) ≠ 0 := card_sub_ne_zero B
      have hC0 : (Nat.card C : ℂ) ≠ 0 := card_sub_ne_zero C
      have hD0 : (Nat.card D : ℂ) ≠ 0 := card_sub_ne_zero D
      have hE0 : (Nat.card E : ℂ) ≠ 0 := card_E_ne_zero
      have hBD0 : (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) ≠ 0 := card_sub_ne_zero (B ⊓ D)
      have hBCD0 : (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) ≠ 0 :=
        card_sub_ne_zero (B ⊓ C ⊓ D)
      have hSup0 : (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) ≠ 0 :=
        card_sub_ne_zero (B ⊔ C ⊔ D)
      have hU0 : (Nat.card (tripleStab B C D) : ℂ) ≠ 0 := card_tripleStab_ne_zero B C D
      have hw0 : w ≠ 0 := by
        dsimp only [w]
        exact mul_ne_zero (div_ne_zero (mul_ne_zero hE0 hC0) hU0) (div_ne_zero hBD0 hBCD0)
      have hmul_BD : (Nat.card B : ℂ) * (Nat.card D : ℂ) ≠ 0 := mul_ne_zero hB0 hD0
      apply mul_right_cancel₀ hmul_BD
      apply mul_right_cancel₀ hw0
      apply mul_right_cancel₀ hSup0
      have hw_mul : w * (Nat.card (tripleStab B C D) : ℂ) *
          (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) =
          (Nat.card E : ℂ) * (Nat.card C : ℂ) * (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) := by
        dsimp only [w]
        field_simp [hU0, hBCD0]
      apply mul_right_cancel₀ hU0
      apply mul_right_cancel₀ hBCD0
      have hLHS : ((Finset.univ.filter (fun x : X => ∃ e₁ : E, x = e₁ +ᵥ x₁)).card : ℂ) *
          (((Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀)).card : ℂ) *
            ((Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) * (1 / w))) *
          ((Nat.card B : ℂ) * (Nat.card D : ℂ)) * w *
          (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
          (Nat.card (tripleStab B C D) : ℂ) *
          (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) =
          (Nat.card E : ℂ) * (Nat.card E : ℂ) * (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) *
          (Nat.card B : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) *
          (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) := by
        have hw1 : (1 / w) * w = 1 := div_mul_cancel₀ 1 hw0
        calc
          ((Finset.univ.filter (fun x : X => ∃ e₁ : E, x = e₁ +ᵥ x₁)).card : ℂ) *
              (((Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀)).card : ℂ) *
                ((Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) * (1 / w))) *
              ((Nat.card B : ℂ) * (Nat.card D : ℂ)) * w *
              (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
              (Nat.card (tripleStab B C D) : ℂ) *
              (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ)
            = (((Finset.univ.filter (fun x : X => ∃ e₁ : E, x = e₁ +ᵥ x₁)).card : ℂ) *
                (Nat.card B : ℂ)) *
              (((Finset.univ.filter (fun z : X => ∃ e' : E, z = e' +ᵥ z₀)).card : ℂ) *
                (Nat.card D : ℂ)) *
              (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) *
              ((1 / w) * w) *
              ((Nat.card (tripleStab B C D) : ℂ) *
                (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)) *
              (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) := by ring
          _ = (Nat.card E : ℂ) * (Nat.card E : ℂ) *
              (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) * 1 *
              ((Nat.card B : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ)) *
              (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) := by
                rw [horb1, horb2, hw1, htrip]
          _ = _ := by ring
      have hRHS : ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
          (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
          ((Nat.card B : ℂ) * (Nat.card D : ℂ)) * w *
          (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
          (Nat.card (tripleStab B C D) : ℂ) *
          (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) =
          (Nat.card E : ℂ) * (Nat.card E : ℂ) * (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ) *
          (Nat.card B : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) *
          (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) := by
        have hSup1 : ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
            (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
            (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) =
            (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) :=
          div_mul_cancel₀ _ hSup0
        calc
          ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
              (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
              ((Nat.card B : ℂ) * (Nat.card D : ℂ)) * w *
              (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
              (Nat.card (tripleStab B C D) : ℂ) *
              (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ)
            = (((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
                (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) *
                (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)) *
              ((Nat.card B : ℂ) * (Nat.card D : ℂ)) *
              (w * (Nat.card (tripleStab B C D) : ℂ) *
                (Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ)) := by ring
          _ = ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) *
              ((Nat.card B : ℂ) * (Nat.card D : ℂ)) *
              ((Nat.card E : ℂ) * (Nat.card C : ℂ) *
                (Nat.card (B ⊓ D : Submodule (ZMod 2) E) : ℂ)) := by rw [hSup1, hw_mul]
          _ = _ := by ring
      rw [hLHS, hRHS]
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro z _
      apply Finset.sum_eq_zero
      intro ε₀ _
      rw [if_neg]
      intro hc
      exact hcond ⟨hc.2.1, hc.2.2⟩
  · intro B' _ hne
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro z _
    apply Finset.sum_eq_zero
    intro ε₀ _
    dsimp only
    have hconv : convMul (basisF B B x₁ (e +ᵥ x₁) ε)
        (basisMod B' C D x z
          { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
            map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
            map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ })
        B' D (x, z) ε₀ = 0 := by
      unfold convMul
      apply Finset.sum_eq_zero
      intro B'' _
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro ε₁ _
      apply Finset.sum_eq_zero
      intro ε₂ _
      split_ifs
      · have h0 : basisF B B x₁ (e +ᵥ x₁) ε B' B'' (x, y) ε₁ = 0 := by
          unfold basisF
          rw [dif_neg]
          intro h
          exact hne h.1
        rw [h0, zero_mul, zero_mul]
      · rfl
    rw [hconv, zero_div]
  · intro h; exact absurd (mem_subFinset B) h

open scoped Classical in
theorem part3_trace_formula_and_independence :
    ∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (A B C D : Submodule (ZMod 2) E) (x₁ y₁ z₀ : X)
        (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
      stab E x₁ = A → stab E y₁ = B → stab E z₀ = D →
      ((¬ ∃ e : E, y₁ = e +ᵥ x₁) →
        modTrace (basisF A B x₁ y₁ ε) C D z₀ = 0) ∧
      (∀ (hAB : A = B) (e : E), y₁ = e +ᵥ x₁ →
        modTrace (basisF A B x₁ y₁ ε) C D z₀ =
          if e ∈ B ⊔ C ⊔ D ∧
             (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D →
               ε ⟨u, hAB.symm ▸ hB, hB⟩ = 0) then
            ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
              (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)
          else 0) ∧
      (∀ (C' D' : Submodule (ZMod 2) E) (z₀' : X),
        stab E z₀' = D' → C ⊓ D = C' ⊓ D' → C ⊔ D = C' ⊔ D' →
        modTrace (basisF A B x₁ y₁ ε) C D z₀ = modTrace (basisF A B x₁ y₁ ε) C' D' z₀') := by
  intro E X _ _ _ _ _ _ _ A B C D x₁ y₁ z₀ ε hx₁ hy₁ hz₀
  have hpart1 : (¬ ∃ e : E, y₁ = e +ᵥ x₁) → modTrace (basisF A B x₁ y₁ ε) C D z₀ = 0 :=
    modTrace_disjoint_orbits A B C D x₁ y₁ z₀ ε
  have hpart2 : ∀ (hAB : A = B) (e : E), y₁ = e +ᵥ x₁ →
      modTrace (basisF A B x₁ y₁ ε) C D z₀ =
        if e ∈ B ⊔ C ⊔ D ∧
           (∀ (u : E) (hB : u ∈ B), u ∈ C → u ∈ D →
             ε ⟨u, hAB.symm ▸ hB, hB⟩ = 0) then
          ((Nat.card (B ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ)) /
            (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)
        else 0 := by
    intro hAB e he
    subst hAB
    subst he
    exact modTrace_same_orbit A C D x₁ z₀ e ε hx₁ hz₀
  refine ⟨hpart1, hpart2, ?_⟩
  intro C' D' z₀' hz₀' hinf hsup
  by_cases horb : ∃ e : E, y₁ = e +ᵥ x₁
  · rcases horb with ⟨e, he⟩
    have hAB : A = B := by
      rw [← hx₁, ← hy₁, he, stab_vadd]
    rw [hpart2 hAB e he]
    subst hAB
    subst he
    rw [modTrace_same_orbit A C' D' x₁ z₀' e ε hx₁ hz₀']
    have hsup3 : (A ⊔ C ⊔ D : Submodule (ZMod 2) E) = A ⊔ C' ⊔ D' := by
      rw [sup_assoc, hsup, ← sup_assoc]
    have hinf3 : (A ⊓ C ⊓ D : Submodule (ZMod 2) E) = A ⊓ C' ⊓ D' := by
      rw [inf_assoc, hinf, ← inf_assoc]
    have hcond_iff :
        (∀ (u : E) (hB : u ∈ A), u ∈ C → u ∈ D → ε ⟨u, hB, hB⟩ = 0) ↔
        (∀ (u : E) (hB : u ∈ A), u ∈ C' → u ∈ D' → ε ⟨u, hB, hB⟩ = 0) := by
      constructor
      · intro h u hA hC' hD'
        have hCD : u ∈ (C ⊓ D : Submodule (ZMod 2) E) := by
          rw [hinf]; exact ⟨hC', hD'⟩
        exact h u hA hCD.1 hCD.2
      · intro h u hA hC hD
        have hCD' : u ∈ (C' ⊓ D' : Submodule (ZMod 2) E) := by
          rw [← hinf]; exact ⟨hC, hD⟩
        exact h u hA hCD'.1 hCD'.2
    rw [hsup3, hinf3]
    simp only [hcond_iff]
  · rw [hpart1 horb, modTrace_disjoint_orbits A B C' D' x₁ y₁ z₀' ε horb]

end OMA.S_arxiv_2510_21499.Part3

end Part3Section

-- ==================== PART 4 ====================
section Part4Section

namespace OMA.S_arxiv_2510_21499.Part4

open OMA.S_arxiv_2510_21499

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; exact (ZMod.val_eq_zero z).mp h0
  · right; rw [← ZMod.natCast_zmod_val z, h1]; rfl

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private lemma zmod2_eq_add_of_add_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) :
    c = a + b := by
  revert h
  rcases zmod2_cases a with rfl | rfl <;>
  rcases zmod2_cases b with rfl | rfl <;>
  rcases zmod2_cases c with rfl | rfl <;>
  decide

private lemma signChar_zero : signChar 0 = 1 := rfl

private lemma signChar_one : signChar 1 = -1 := by
  unfold signChar
  simp

private lemma signChar_add (a b : ZMod 2) :
    signChar (a + b) = signChar a * signChar b := by
  rcases zmod2_cases a with rfl | rfl <;>
  rcases zmod2_cases b with rfl | rfl
  · simp [signChar]
  · simp [signChar]
  · simp [signChar]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, signChar_zero, signChar_one]
    norm_num

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x : X) : stab E (e +ᵥ x) = stab E x := by
  ext a
  change a +ᵥ (e +ᵥ x) = e +ᵥ x ↔ a +ᵥ x = x
  rw [← add_vadd, add_comm a e, add_vadd]
  exact vadd_left_cancel_iff e

private lemma add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (e : E) :
    e + e = 0 := by
  calc e + e = (1 : ZMod 2) • e + (1 : ZMod 2) • e := by simp
    _ = ((1 : ZMod 2) + 1) • e := by rw [← add_smul]
    _ = (0 : ZMod 2) • e := by rw [zmod2_add_self]
    _ = 0 := zero_smul (ZMod 2) e

private lemma neg_eq_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (e : E) :
    -e = e := by
  exact neg_eq_of_add_eq_zero_right (add_self_zmod2 e)

private lemma dual_card_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card (V →ₗ[ZMod 2] ZMod 2) = Nat.card V := by
  classical
  let b := Module.Basis.ofVectorSpace (ZMod 2) V
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) V) :=
    Finite.of_injective b b.linearIndependent.injective
  let : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) V) := Fintype.ofFinite _
  let e₁ : (V →ₗ[ZMod 2] ZMod 2) ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) V → ZMod 2) :=
    (b.constr (ZMod 2)).symm.toEquiv
  let e₂ : V ≃ (Module.Basis.ofVectorSpaceIndex (ZMod 2) V → ZMod 2) :=
    b.repr.toEquiv.trans Finsupp.equivFunOnFinite
  exact Nat.card_congr (e₁.trans e₂.symm)

private lemma exists_dual_apply_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : V} (hv : v ≠ 0) :
    ∃ δ : V →ₗ[ZMod 2] ZMod 2, δ v = 1 := by
  let b := Module.Basis.ofVectorSpace (ZMod 2) V
  have hne : b.repr v ≠ 0 := fun h => hv (b.repr.injective (by rw [map_zero]; exact h))
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  rcases hex with ⟨i, hi⟩
  refine ⟨b.coord i, ?_⟩
  change b.repr v i = 1
  rcases zmod2_cases (b.repr v i) with h0 | h1
  · exact absurd h0 hi
  · exact h1

private lemma exists_dual_vanishing_on_subspace_apply_one
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (S : Submodule (ZMod 2) V) {v : V} (hv : v ∉ S) :
    ∃ δ : V →ₗ[ZMod 2] ZMod 2, (∀ s ∈ S, δ s = 0) ∧ δ v = 1 := by
  have hq : S.mkQ v ≠ 0 := by
    intro h
    exact hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  rcases exists_dual_apply_eq_one hq with ⟨δ₀, hδ₀⟩
  refine ⟨δ₀.comp S.mkQ, ?_, hδ₀⟩
  intro s hs
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero S).mpr hs, map_zero]

private lemma mem_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) (ε : A →ₗ[ZMod 2] ZMod 2) :
    ε ∈ dualFinset A := by
  simp [dualFinset]

private lemma card_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) :
    (dualFinset A).card = Nat.card A := by
  have : Finite (A →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : A →ₗ[ZMod 2] ZMod 2 => (f : A → ZMod 2)) DFunLike.coe_injective
  let : Fintype (A →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hset : dualFinset A = Finset.univ := by
    ext ε
    simp [mem_dualFinset]
  rw [hset, Finset.card_univ, ← Nat.card_eq_fintype_card, dual_card_eq]

open scoped Classical in
private lemma sum_signChar_dual {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) (m : A) :
    (∑ ε ∈ dualFinset A, signChar (ε m)) =
      if m = 0 then (Nat.card A : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [signChar_zero, card_dualFinset]
  · rcases exists_dual_apply_eq_one hm with ⟨δ, hδ⟩
    have hshift :
        (∑ ε ∈ dualFinset A, signChar (ε m)) =
        (∑ ε ∈ dualFinset A, signChar ((ε + δ) m)) := by
      refine Finset.sum_bij (fun ε _ => ε + δ) ?_ ?_ ?_ ?_
      · intro ε _; exact mem_dualFinset A (ε + δ)
      · intro ε₁ _ ε₂ _ heq
        ext u
        have hu := LinearMap.congr_fun heq u
        simp only [LinearMap.add_apply] at hu
        have h2 := congrArg (fun z : ZMod 2 => z + δ u) hu
        simpa [add_assoc, zmod2_add_self] using h2
      · intro ε _
        refine ⟨ε + δ, mem_dualFinset A (ε + δ), ?_⟩
        ext u
        simp [add_assoc, zmod2_add_self]
      · intro ε _
        have hdd : ε + δ + δ = ε := by
          ext u
          simp [add_assoc, zmod2_add_self]
        rw [hdd]
    have hneg :
        (∑ ε ∈ dualFinset A, signChar ((ε + δ) m)) =
        -(∑ ε ∈ dualFinset A, signChar (ε m)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro ε _
      rw [LinearMap.add_apply, hδ, signChar_add, signChar_one, mul_neg_one]
    have h2 : (∑ ε ∈ dualFinset A, signChar (ε m)) = -(∑ ε ∈ dualFinset A, signChar (ε m)) :=
      hshift.trans hneg
    have hsum0 : (∑ ε ∈ dualFinset A, signChar (ε m)) + (∑ ε ∈ dualFinset A, signChar (ε m)) = 0 := by
      conv_lhs => rhs; rw [h2]
      exact add_neg_cancel _
    have htwo : ((2 : ℂ) * ∑ ε ∈ dualFinset A, signChar (ε m)) = 0 := by
      rw [two_mul]; exact hsum0
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

open scoped Classical in
private lemma sum_signChar_mem {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) (ε : A →ₗ[ZMod 2] ZMod 2) :
    (∑ e : E, open scoped Classical in if h : e ∈ A then signChar (ε ⟨e, h⟩) else 0) =
      if ε = 0 then (Nat.card A : ℂ) else 0 := by
  classical
  have hsub :
      (∑ e : E, if h : e ∈ A then signChar (ε ⟨e, h⟩) else 0) =
      ∑ m : A, signChar (ε m) := by
    rw [← Finset.sum_filter_of_ne (p := fun e : E => e ∈ A)
      (fun e _ h => by by_contra hne; exact h (dif_neg hne))]
    refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
    · intro m _
      exact ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩
    · intro e he
      rw [dif_pos (Finset.mem_filter.mp he).2]
  rw [hsub]
  split_ifs with hε
  · subst hε
    simp [signChar_zero, Nat.card_eq_fintype_card]
  · have hex : ∃ m₀ : A, ε m₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hε (LinearMap.ext hall)
    rcases hex with ⟨m₀, hm₀⟩
    have hm₀1 : ε m₀ = 1 := by
      rcases zmod2_cases (ε m₀) with h0 | h1
      · exact absurd h0 hm₀
      · exact h1
    have hshift : (∑ m : A, signChar (ε m)) = ∑ m : A, signChar (ε (m + m₀)) := by
      refine Finset.sum_bij (fun m _ => m - m₀) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m₁ _ m₂ _ h; exact sub_left_inj.mp h
      · intro m _; exact ⟨m + m₀, Finset.mem_univ _, add_sub_cancel_right m m₀⟩
      · intro m _; rw [sub_add_cancel]
    have hneg : (∑ m : A, signChar (ε (m + m₀))) = -(∑ m : A, signChar (ε m)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro m _
      rw [map_add, hm₀1, signChar_add, signChar_one, mul_neg_one]
    have h2 : (∑ m : A, signChar (ε m)) = -(∑ m : A, signChar (ε m)) := hshift.trans hneg
    have hsum0 : (∑ m : A, signChar (ε m)) + (∑ m : A, signChar (ε m)) = 0 := by
      conv_lhs => rhs; rw [h2]
      exact add_neg_cancel _
    have htwo : ((2 : ℂ) * ∑ m : A, signChar (ε m)) = 0 := by
      rw [two_mul]; exact hsum0
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

private lemma natCard_submodule_ne_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) : (Nat.card A : ℂ) ≠ 0 := by
  classical
  have hpos : 0 < Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨0, A.zero_mem⟩⟩
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

private lemma isFBarElement_tau {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddAction E X]
    (e : E) {f : FFun E X} (hf : IsFElement f) :
    IsFBarElement e (tau e f) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y hxy
    unfold tau
    rw [dif_neg]
    intro hmem
    rcases hxy with hx | hy
    · exact hx hmem.1
    · exact hy hmem.2
  · intro e' x y
    unfold tau
    dsimp only
    generalize h1 : stab E (e' +ᵥ x) = A₁
    generalize h2 : stab E (e' +ᵥ y) = B₁
    rw [stab_vadd] at h1 h2
    subst h1 h2
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro ε _
      rw [hf.2]
    · rfl

private lemma isFBarElement_sharpOne {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [DecidableEq X] [AddAction E X] (e : E) :
    IsFBarElement e (sharpOne (X := X) e) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    unfold sharpOne
    dsimp only
    rw [if_neg]
    rintro ⟨hx, hEq⟩
    rcases hxy with hne | hne
    · exact hne hx
    · exact hne (hEq ▸ hx)
  · intro e' x y
    unfold sharpOne
    have h1 : (e +ᵥ (e' +ᵥ x) = e' +ᵥ x) ↔ (e +ᵥ x = x) := by
      rw [← add_vadd, add_comm e e', add_vadd]
      exact vadd_left_cancel_iff e'
    have h2 : (e' +ᵥ x = e' +ᵥ y) ↔ (x = y) := vadd_left_cancel_iff e'
    simp only [h1, h2]

private lemma isFBarElement_sharpMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) {g₁ g₂ : X × X → ℂ} (hg₁ : IsFBarElement e g₁) (hg₂ : IsFBarElement e g₂) :
    IsFBarElement e (sharpMul e g₁ g₂) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    unfold sharpMul
    apply Finset.sum_eq_zero
    intro z _
    rcases hxy with hx | hy
    · rw [hg₁.1 x z (Or.inl hx), zero_mul]
    · rw [hg₂.1 z y (Or.inr hy), mul_zero]
  · intro e' x y
    unfold sharpMul
    dsimp only
    symm
    refine Finset.sum_bij (fun z _ => e' +ᵥ z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← add_vadd, add_comm e e', add_vadd, hz.2]
    · intro z₁ _ z₂ _ h
      exact vadd_left_cancel e' h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨(-e') +ᵥ z, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← add_vadd, add_comm e (-e'), add_vadd, hz.2]
      · rw [← add_vadd, add_neg_cancel, zero_vadd]
    · intro z _
      rw [hg₁.2 e' x z, hg₂.2 e' z y]

private lemma sharpMul_sharpOne_left {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) {g : X × X → ℂ} (hg : IsFBarElement e g) :
    sharpMul e (sharpOne e) g = g := by
  funext ⟨x, y⟩
  unfold sharpMul sharpOne
  by_cases hx : e +ᵥ x = x
  · rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro z _ hzx
      simp [hx, Ne.symm hzx]
    · intro hnot
      simp [hx] at hnot
  · rw [hg.1 x y (Or.inl hx)]
    apply Finset.sum_eq_zero
    intro z _
    simp [hx]

private lemma sharpMul_sharpOne_right {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) {g : X × X → ℂ} (hg : IsFBarElement e g) :
    sharpMul e g (sharpOne e) = g := by
  funext ⟨x, y⟩
  unfold sharpMul sharpOne
  by_cases hy : e +ᵥ y = y
  · rw [Finset.sum_eq_single y]
    · simp [hy]
    · intro z _ hzy
      simp [hzy]
    · intro hnot
      simp [hy] at hnot
  · rw [hg.1 x y (Or.inr hy)]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hzy : z = y
    · subst hzy; simp [hy]
    · simp [hzy]

private lemma sum_signChar_restAgree {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E]
    (A B C : Submodule (ZMod 2) E)
    (ε₁ : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₂ : (B ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (e : E) (heA : e ∈ A) (heC : e ∈ C) :
    (∑ ε ∈ dualFinset (A ⊓ C),
        open scoped Classical in
        if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) *
      ((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
        (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)) =
      open scoped Classical in
      if heB : e ∈ B then
        signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩)
      else 0 := by
  classical
  let S : Submodule (ZMod 2) (A ⊓ C : Submodule (ZMod 2) E) :=
    (A ⊓ B ⊓ C : Submodule (ZMod 2) E).comap (A ⊓ C : Submodule (ZMod 2) E).subtype
  by_cases heB : e ∈ B
  · rw [dif_pos heB]
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    let eqv : (S × T) ≃ₗ[ZMod 2] (A ⊓ C : Submodule (ZMod 2) E) :=
      Submodule.prodEquivOfIsCompl S T hST
    let ε₀ : S →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => ε₁ ⟨u.1.1, u.2.1.1, u.2.1.2⟩ + ε₂ ⟨u.1.1, u.2.1.2, u.2.2⟩
        map_add' := fun u v => by
          have h1 : (⟨(u + v).1.1, (u + v).2.1.1, (u + v).2.1.2⟩ : (A ⊓ B : Submodule (ZMod 2) E)) =
              ⟨u.1.1, u.2.1.1, u.2.1.2⟩ + ⟨v.1.1, v.2.1.1, v.2.1.2⟩ := rfl
          have h2 : (⟨(u + v).1.1, (u + v).2.1.2, (u + v).2.2⟩ : (B ⊓ C : Submodule (ZMod 2) E)) =
              ⟨u.1.1, u.2.1.2, u.2.2⟩ + ⟨v.1.1, v.2.1.2, v.2.2⟩ := rfl
          rw [h1, h2, map_add, map_add]
          abel
        map_smul' := fun r u => by
          have h1 : (⟨(r • u).1.1, (r • u).2.1.1, (r • u).2.1.2⟩ : (A ⊓ B : Submodule (ZMod 2) E)) =
              r • ⟨u.1.1, u.2.1.1, u.2.1.2⟩ := rfl
          have h2 : (⟨(r • u).1.1, (r • u).2.1.2, (r • u).2.2⟩ : (B ⊓ C : Submodule (ZMod 2) E)) =
              r • ⟨u.1.1, u.2.1.2, u.2.2⟩ := rfl
          rw [h1, h2, map_smul, map_smul, RingHom.id_apply, smul_add] }
    let ε_ext : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
      (ε₀.comp (LinearMap.fst (ZMod 2) S T)).comp eqv.symm.toLinearMap
    have hε_ext_S : ∀ u : S, ε_ext u.1 = ε₀ u := by
      intro u
      have hsymm : eqv.symm u.1 = (u, 0) := by
        apply eqv.injective
        simp [eqv]
      simp [ε_ext, hsymm]
    have hε_ext_agree : restAgree A B C ε₁ ε₂ ε_ext := by
      intro x hxA hxB hxC
      have hS : (⟨x, hxA, hxC⟩ : (A ⊓ C : Submodule (ZMod 2) E)) ∈ S := ⟨⟨hxA, hxB⟩, hxC⟩
      have hval := hε_ext_S ⟨⟨x, hxA, hxC⟩, hS⟩
      change ε_ext ⟨x, hxA, hxC⟩ = ε₁ ⟨x, hxA, hxB⟩ + ε₂ ⟨x, hxB, hxC⟩ at hval
      rw [hval, zmod2_add_self]
    have hval_const : ∀ ε : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2,
        restAgree A B C ε₁ ε₂ ε →
        signChar (ε ⟨e, heA, heC⟩) = signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩) := by
      intro ε hε
      have h0 := hε e heA heB heC
      rw [zmod2_eq_add_of_add_eq_zero h0, signChar_add]
    have hsum_eq :
        (∑ ε ∈ dualFinset (A ⊓ C),
          if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) =
        (((dualFinset (A ⊓ C)).filter (restAgree A B C ε₁ ε₂)).card : ℂ) *
          (signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩)) := by
      rw [← Finset.sum_filter]
      have hcongr :
          (∑ ε ∈ (dualFinset (A ⊓ C)).filter (restAgree A B C ε₁ ε₂), signChar (ε ⟨e, heA, heC⟩)) =
          ∑ _ ∈ (dualFinset (A ⊓ C)).filter (restAgree A B C ε₁ ε₂),
            (signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩)) := by
        apply Finset.sum_congr rfl
        intro ε hε
        exact hval_const ε (Finset.mem_filter.mp hε).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have : Finite (T →ₗ[ZMod 2] ZMod 2) :=
      Finite.of_injective (fun f : T →ₗ[ZMod 2] ZMod 2 => (f : T → ZMod 2)) DFunLike.coe_injective
    let : Fintype (T →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    have hcard_fiber :
        ((dualFinset (A ⊓ C)).filter (restAgree A B C ε₁ ε₂)).card = Nat.card T := by
      rw [← dual_card_eq (V := T), Nat.card_eq_fintype_card, ← Finset.card_univ]
      refine Finset.card_bij (fun ε _ => (ε + ε_ext).comp T.subtype) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ε'₁ hε'₁ ε'₂ hε'₂ heq
        have h1 := (Finset.mem_filter.mp hε'₁).2
        have h2 := (Finset.mem_filter.mp hε'₂).2
        ext v
        obtain ⟨⟨s, t⟩, rfl⟩ := eqv.surjective v
        have hst : eqv (s, t) = s.1 + t.1 := rfl
        rw [hst, map_add, map_add]
        have hs : ε'₁ s.1 = ε'₂ s.1 := by
          have hs1 := h1 s.1.1 s.2.1.1 s.2.1.2 s.2.2
          have hs2 := h2 s.1.1 s.2.1.1 s.2.1.2 s.2.2
          rw [zmod2_eq_add_of_add_eq_zero hs1, zmod2_eq_add_of_add_eq_zero hs2]
        have ht : ε'₁ t.1 = ε'₂ t.1 := by
          have htu := LinearMap.congr_fun heq t
          simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.add_apply] at htu
          have htu' := congrArg (fun z : ZMod 2 => z + ε_ext t.1) htu
          simpa [add_assoc, zmod2_add_self] using htu'
        rw [hs, ht]
      · intro η _
        let ε : (A ⊓ C : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
          ε_ext + (η.comp (LinearMap.snd (ZMod 2) S T)).comp eqv.symm.toLinearMap
        refine ⟨ε, Finset.mem_filter.mpr ⟨mem_dualFinset _ ε, ?_⟩, ?_⟩
        · intro x hxA hxB hxC
          have hS : (⟨x, hxA, hxC⟩ : (A ⊓ C : Submodule (ZMod 2) E)) ∈ S := ⟨⟨hxA, hxB⟩, hxC⟩
          have hsymm : eqv.symm ⟨x, hxA, hxC⟩ = (⟨⟨x, hxA, hxC⟩, hS⟩, 0) := by
            apply eqv.injective
            rw [eqv.apply_symm_apply]
            change (⟨x, hxA, hxC⟩ : (A ⊓ C : Submodule (ZMod 2) E)) = ⟨x, hxA, hxC⟩ + 0
            rw [add_zero]
          have hεx : ε ⟨x, hxA, hxC⟩ = ε_ext ⟨x, hxA, hxC⟩ := by
            simp [ε, hsymm]
          rw [hεx]
          exact hε_ext_agree x hxA hxB hxC
        · ext t
          have hsymm : eqv.symm t.1 = (0, t) := by
            apply eqv.injective
            simp [eqv]
          simp only [ε, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.add_apply,
            LinearEquiv.coe_toLinearMap, hsymm, LinearMap.snd_apply]
          rw [add_comm (ε_ext t.1) (η t), add_assoc, zmod2_add_self, add_zero]
    have hcard_S : Nat.card S = Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) := by
      refine Nat.card_congr
        { toFun := fun u => ⟨u.1.1, u.2⟩
          invFun := fun u => ⟨⟨u.1, u.2.1.1, u.2.2⟩, u.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcard_AC : Nat.card (A ⊓ C : Submodule (ZMod 2) E) =
        Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) * Nat.card T := by
      rw [← hcard_S, ← Nat.card_prod]
      exact Nat.card_congr eqv.symm.toEquiv
    have hne_AC : (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ) ≠ 0 :=
      natCard_submodule_ne_zero (A ⊓ C)
    rw [hsum_eq, hcard_fiber]
    calc ((Nat.card T : ℂ) * (signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩))) *
            ((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
              (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ))
        = (((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) * (Nat.card T : ℂ)) /
            (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)) *
            (signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩)) := by ring
      _ = ((Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ) /
            (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)) *
            (signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩)) := by
          rw [hcard_AC, Nat.cast_mul]
      _ = signChar (ε₁ ⟨e, heA, heB⟩) * signChar (ε₂ ⟨e, heB, heC⟩) := by
          rw [div_self hne_AC, one_mul]
  · rw [dif_neg heB]
    have hnotS : (⟨e, heA, heC⟩ : (A ⊓ C : Submodule (ZMod 2) E)) ∉ S := fun h => heB h.1.2
    rcases exists_dual_vanishing_on_subspace_apply_one S hnotS with ⟨δ, hδS, hδe⟩
    have hshift :
        (∑ ε ∈ dualFinset (A ⊓ C),
          if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) =
        ∑ ε ∈ dualFinset (A ⊓ C),
          if restAgree A B C ε₁ ε₂ (ε + δ) then signChar ((ε + δ) ⟨e, heA, heC⟩) else 0 := by
      refine Finset.sum_bij (fun ε _ => ε + δ) ?_ ?_ ?_ ?_
      · intro ε _; exact mem_dualFinset _ (ε + δ)
      · intro ε'₁ _ ε'₂ _ heq
        ext u
        have hu := LinearMap.congr_fun heq u
        simp only [LinearMap.add_apply] at hu
        have h2 := congrArg (fun z : ZMod 2 => z + δ u) hu
        simpa [add_assoc, zmod2_add_self] using h2
      · intro ε _
        refine ⟨ε + δ, mem_dualFinset _ (ε + δ), ?_⟩
        ext u
        simp [add_assoc, zmod2_add_self]
      · intro ε _
        have hdd : ε + δ + δ = ε := by
          ext u
          simp [add_assoc, zmod2_add_self]
        rw [hdd]
    have hneg :
        (∑ ε ∈ dualFinset (A ⊓ C),
          if restAgree A B C ε₁ ε₂ (ε + δ) then signChar ((ε + δ) ⟨e, heA, heC⟩) else 0) =
        -(∑ ε ∈ dualFinset (A ⊓ C),
          if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro ε _
      have hagree : restAgree A B C ε₁ ε₂ (ε + δ) ↔ restAgree A B C ε₁ ε₂ ε := by
        constructor <;> intro h x hxA hxB hxC
        · have hx := h x hxA hxB hxC
          have hδx : δ ⟨x, hxA, hxC⟩ = 0 := hδS ⟨x, hxA, hxC⟩ ⟨⟨hxA, hxB⟩, hxC⟩
          simpa [LinearMap.add_apply, hδx] using hx
        · have hx := h x hxA hxB hxC
          have hδx : δ ⟨x, hxA, hxC⟩ = 0 := hδS ⟨x, hxA, hxC⟩ ⟨⟨hxA, hxB⟩, hxC⟩
          simpa [LinearMap.add_apply, hδx] using hx
      by_cases hr : restAgree A B C ε₁ ε₂ ε
      · rw [if_pos (hagree.mpr hr), if_pos hr, LinearMap.add_apply, hδe, signChar_add,
          signChar_one, mul_neg_one]
      · rw [if_neg (fun h => hr (hagree.mp h)), if_neg hr, neg_zero]
    have h2 := hshift.trans hneg
    have hsum0 :
        (∑ ε ∈ dualFinset (A ⊓ C),
          if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) = 0 := by
      have hadd : (∑ ε ∈ dualFinset (A ⊓ C),
            if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) +
          (∑ ε ∈ dualFinset (A ⊓ C),
            if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) = 0 := by
        conv_lhs => rhs; rw [h2]
        exact add_neg_cancel _
      have htwo : (2 : ℂ) * (∑ ε ∈ dualFinset (A ⊓ C),
            if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, heA, heC⟩) else 0) = 0 := by
        rw [two_mul]; exact hadd
      exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
    rw [hsum0, zero_mul]

private lemma tau_convMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) {f₁ f₂ : FFun E X} :
    tau e (convMul f₁ f₂) = sharpMul e (tau e f₁) (tau e f₂) := by
  classical
  funext ⟨x, z⟩
  unfold tau convMul sharpMul
  set A : Submodule (ZMod 2) E := stab E x
  set C : Submodule (ZMod 2) E := stab E z
  by_cases hAC : e ∈ (A ⊓ C : Submodule (ZMod 2) E)
  · rw [dif_pos hAC]
    have hswap :
        (∑ ε ∈ dualFinset (A ⊓ C),
          (∑ B ∈ subFinset E,
            ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
              ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
                if restAgree A B C ε₁ ε₂ ε then
                  f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂ *
                    ((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
                      (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ))
                else 0) * signChar (ε ⟨e, hAC⟩)) =
        ∑ B ∈ subFinset E,
          ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
              (f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂) *
                ((∑ ε ∈ dualFinset (A ⊓ C),
                  if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, hAC⟩) else 0) *
                  ((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
                    (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro B _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ε₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ε₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ε _
      split_ifs <;> ring
    rw [hswap]
    have hinner :
        (∑ B ∈ subFinset E,
          ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            ∑ ε₁ ∈ dualFinset (A ⊓ B), ∑ ε₂ ∈ dualFinset (B ⊓ C),
              (f₁ A B (x, y) ε₁ * f₂ B C (y, z) ε₂) *
                ((∑ ε ∈ dualFinset (A ⊓ C),
                  if restAgree A B C ε₁ ε₂ ε then signChar (ε ⟨e, hAC⟩) else 0) *
                  ((Nat.card (A ⊓ B ⊓ C : Submodule (ZMod 2) E) : ℂ) /
                    (Nat.card (A ⊓ C : Submodule (ZMod 2) E) : ℂ)))) =
        ∑ B ∈ subFinset E,
          ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            if hB : e ∈ B then
              (∑ ε₁ ∈ dualFinset (A ⊓ B), f₁ A B (x, y) ε₁ * signChar (ε₁ ⟨e, hAC.1, hB⟩)) *
              (∑ ε₂ ∈ dualFinset (B ⊓ C), f₂ B C (y, z) ε₂ * signChar (ε₂ ⟨e, hB, hAC.2⟩))
            else 0 := by
      apply Finset.sum_congr rfl; intro B _
      apply Finset.sum_congr rfl; intro y _
      simp_rw [sum_signChar_restAgree A B C _ _ e hAC.1 hAC.2]
      by_cases hB : e ∈ B
      · rw [dif_pos hB]
        simp_rw [dif_pos hB, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ε₁ _
        apply Finset.sum_congr rfl; intro ε₂ _
        ring
      · rw [dif_neg hB]
        simp_rw [dif_neg hB, mul_zero, Finset.sum_const_zero]
    rw [hinner]
    -- Collapse the `B ∈ subFinset E` and `y` fiber sum to `y ∈ Finset.univ.filter (e +ᵥ y = y)`
    have hpart :
        (∑ B ∈ subFinset E,
          ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            if hB : e ∈ B then
              (∑ ε₁ ∈ dualFinset (A ⊓ B), f₁ A B (x, y) ε₁ * signChar (ε₁ ⟨e, hAC.1, hB⟩)) *
              (∑ ε₂ ∈ dualFinset (B ⊓ C), f₂ B C (y, z) ε₂ * signChar (ε₂ ⟨e, hB, hAC.2⟩))
            else 0) =
        ∑ y : X,
          if hB : e ∈ stab E y then
            (∑ ε₁ ∈ dualFinset (A ⊓ stab E y),
              f₁ A (stab E y) (x, y) ε₁ * signChar (ε₁ ⟨e, hAC.1, hB⟩)) *
            (∑ ε₂ ∈ dualFinset (stab E y ⊓ C),
              f₂ (stab E y) C (y, z) ε₂ * signChar (ε₂ ⟨e, hB, hAC.2⟩))
          else 0 := by
      have hsub : ∀ B ∈ subFinset E,
          (∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            if hB : e ∈ B then
              (∑ ε₁ ∈ dualFinset (A ⊓ B), f₁ A B (x, y) ε₁ * signChar (ε₁ ⟨e, hAC.1, hB⟩)) *
              (∑ ε₂ ∈ dualFinset (B ⊓ C), f₂ B C (y, z) ε₂ * signChar (ε₂ ⟨e, hB, hAC.2⟩))
            else 0) =
          ∑ y ∈ Finset.univ.filter (fun y : X => stab E y = B),
            if hB : e ∈ stab E y then
              (∑ ε₁ ∈ dualFinset (A ⊓ stab E y),
                f₁ A (stab E y) (x, y) ε₁ * signChar (ε₁ ⟨e, hAC.1, hB⟩)) *
              (∑ ε₂ ∈ dualFinset (stab E y ⊓ C),
                f₂ (stab E y) C (y, z) ε₂ * signChar (ε₂ ⟨e, hB, hAC.2⟩))
            else 0 := by
        intro B _
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2]
      rw [Finset.sum_congr rfl hsub]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : X => stab E y) (t := subFinset E)]
      intro y _; simp [subFinset]
    rw [hpart, ← Finset.sum_filter_of_ne (p := fun y : X => e ∈ stab E y)
      (fun y _ h => by by_contra hne; exact h (dif_neg hne))]
    apply Finset.sum_congr
    · ext y; simp [stab]
    · intro y hy
      dsimp only
      have heY : e ∈ stab E y := (Finset.mem_filter.mp hy).2
      rw [dif_pos heY, dif_pos ⟨hAC.1, heY⟩, dif_pos ⟨heY, hAC.2⟩]
  · rw [dif_neg hAC]
    symm
    apply Finset.sum_eq_zero
    intro y _
    dsimp only
    by_cases hA : e ∈ A
    · have hC : e ∉ C := fun hc => hAC ⟨hA, hc⟩
      have h2 : e ∉ (stab E y ⊓ stab E z : Submodule (ZMod 2) E) := fun h => hC h.2
      rw [dif_neg h2, mul_zero]
    · have h1 : e ∉ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) := fun h => hA h.1
      rw [dif_neg h1, zero_mul]

private lemma tau_convOne {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq X] [AddAction E X] (e : E) :
    tau e (convOne E X) = sharpOne (X := X) e := by
  classical
  funext ⟨x, y⟩
  unfold tau convOne sharpOne
  by_cases hxy : e +ᵥ x = x ∧ x = y
  · rcases hxy with ⟨hx, rfl⟩
    have hmem : e ∈ (stab E x ⊓ stab E x : Submodule (ZMod 2) E) := ⟨hx, hx⟩
    rw [dif_pos hmem, if_pos ⟨hx, rfl⟩]
    rw [Finset.sum_eq_single (0 : (stab E x ⊓ stab E x : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)]
    · simp [signChar_zero]
    · intro ε _ hε
      simp [hε]
    · intro hnot
      exact absurd (mem_dualFinset _ 0) hnot
  · rw [if_neg hxy]
    split_ifs with hmem
    · apply Finset.sum_eq_zero
      intro ε _
      have hne : x ≠ y := fun heq => hxy ⟨hmem.1, heq⟩
      simp [hne]
    · rfl

private lemma isFElement_tauInv {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [AddAction E X]
    {g : E → X × X → ℂ} (hg : ∀ e', IsFBarElement e' (g e')) :
    IsFElement (tauInv g) := by
  classical
  refine ⟨?_, ?_⟩
  · intro A B x y ε hne
    unfold tauInv
    rw [if_neg]
    rintro ⟨hx, hy⟩
    rcases hne with h1 | h2
    · exact h1 hx
    · exact h2 hy
  · intro A B e' x y ε
    unfold tauInv
    simp only [stab_vadd]
    split_ifs with h
    · congr 1
      apply Finset.sum_congr rfl
      intro e _
      split_ifs with he
      · rw [(hg e).2 e' x y]
      · rfl
    · rfl

private lemma tauInv_tau {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [AddAction E X]
    {f : FFun E X} (hf : IsFElement f) :
    tauInv (fun e' => tau e' f) = f := by
  classical
  funext A B ⟨x, y⟩ ε
  unfold tauInv tau
  by_cases hAB : stab E x = A ∧ stab E y = B
  · rcases hAB with ⟨rfl, rfl⟩
    rw [if_pos ⟨rfl, rfl⟩]
    have hsum :
        (∑ e : E,
          if h : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) then
            (if h' : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) then
              ∑ ε' ∈ dualFinset (stab E x ⊓ stab E y),
                f (stab E x) (stab E y) (x, y) ε' * signChar (ε' ⟨e, h'⟩)
            else 0) * signChar (ε ⟨e, h⟩)
          else 0) =
        ∑ ε' ∈ dualFinset (stab E x ⊓ stab E y),
          f (stab E x) (stab E y) (x, y) ε' *
            (∑ e : E,
              if h : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) then
                signChar ((ε' + ε) ⟨e, h⟩)
              else 0) := by
      have h1 :
          (∑ e : E,
            if h : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) then
              (if h' : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) then
                ∑ ε' ∈ dualFinset (stab E x ⊓ stab E y),
                  f (stab E x) (stab E y) (x, y) ε' * signChar (ε' ⟨e, h'⟩)
              else 0) * signChar (ε ⟨e, h⟩)
            else 0) =
          ∑ e : E, ∑ ε' ∈ dualFinset (stab E x ⊓ stab E y),
            f (stab E x) (stab E y) (x, y) ε' *
              (if h : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E) then
                signChar ((ε' + ε) ⟨e, h⟩)
              else 0) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : e ∈ (stab E x ⊓ stab E y : Submodule (ZMod 2) E)
        · rw [dif_pos h, dif_pos h, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro ε' _
          rw [dif_pos h, LinearMap.add_apply, signChar_add, mul_assoc]
        · rw [dif_neg h]
          symm
          apply Finset.sum_eq_zero
          intro ε' _
          rw [dif_neg h, mul_zero]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ε' _
      rw [Finset.mul_sum]
    rw [hsum]
    simp_rw [sum_signChar_mem]
    rw [Finset.sum_eq_single ε]
    · have h0 : ε + ε = 0 := by ext u; exact zmod2_add_self (ε u)
      rw [if_pos h0, ← mul_assoc, mul_comm ((Nat.card _ : ℂ)⁻¹) _, mul_assoc,
        inv_mul_cancel₀ (natCard_submodule_ne_zero _), mul_one]
    · intro ε' _ hne
      have h0 : ε' + ε ≠ 0 := by
        intro heq
        apply hne
        ext u
        have hu := LinearMap.congr_fun heq u
        simp only [LinearMap.add_apply, LinearMap.zero_apply] at hu
        have h2 := congrArg (fun z : ZMod 2 => z + ε u) hu
        simpa [add_assoc, zmod2_add_self] using h2
      rw [if_neg h0, mul_zero]
    · intro hnot
      exact absurd (mem_dualFinset _ ε) hnot
  · rw [if_neg hAB]
    symm
    apply hf.1
    by_contra hboth
    push Not at hboth
    exact hAB hboth

private lemma tau_tauInv {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [AddAction E X]
    (e : E) {g : E → X × X → ℂ} (hg : ∀ e', IsFBarElement e' (g e')) :
    tau e (tauInv g) = g e := by
  classical
  funext ⟨x, y⟩
  unfold tau tauInv
  set M : Submodule (ZMod 2) E := stab E x ⊓ stab E y
  by_cases he : e ∈ M
  · rw [dif_pos he]
    simp only [true_and, ↓reduceIte]
    have hsum :
        (∑ ε ∈ dualFinset M,
          ((Nat.card M : ℂ)⁻¹ *
            ∑ e' : E, if h' : e' ∈ M then g e' (x, y) * signChar (ε ⟨e', h'⟩) else 0) *
            signChar (ε ⟨e, he⟩)) =
        (Nat.card M : ℂ)⁻¹ *
          ∑ e' : E,
            if h' : e' ∈ M then
              g e' (x, y) * ∑ ε ∈ dualFinset M, signChar (ε (⟨e', h'⟩ + ⟨e, he⟩))
            else 0 := by
      have h1 :
          (∑ ε ∈ dualFinset M,
            ((Nat.card M : ℂ)⁻¹ *
              ∑ e' : E, if h' : e' ∈ M then g e' (x, y) * signChar (ε ⟨e', h'⟩) else 0) *
              signChar (ε ⟨e, he⟩)) =
          (Nat.card M : ℂ)⁻¹ *
            ∑ ε ∈ dualFinset M, ∑ e' : E,
              if h' : e' ∈ M then
                g e' (x, y) * signChar (ε (⟨e', h'⟩ + ⟨e, he⟩))
              else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ε _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro e' _
        split_ifs with h'
        · rw [map_add, signChar_add, mul_assoc]
        · rw [zero_mul]
      rw [h1, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro e' _
      split_ifs with h'
      · rw [Finset.mul_sum]
      · simp
    rw [hsum]
    rw [Finset.sum_eq_single e]
    · rw [dif_pos he, sum_signChar_dual]
      have h0 : (⟨e, he⟩ : M) + ⟨e, he⟩ = 0 := by
        ext
        change e + e = 0
        exact add_self_zmod2 e
      rw [if_pos h0, ← mul_assoc, mul_comm ((Nat.card M : ℂ)⁻¹) _, mul_assoc,
        inv_mul_cancel₀ (natCard_submodule_ne_zero M), mul_one]
    · intro e' _ hne
      split_ifs with h'
      · rw [sum_signChar_dual]
        have hne0 : (⟨e', h'⟩ : M) + ⟨e, he⟩ ≠ 0 := by
          intro h0
          apply hne
          have hval : e' + e = 0 := congrArg Subtype.val h0
          have hneg : e' = -e := eq_neg_of_add_eq_zero_left hval
          rw [hneg, neg_eq_self_zmod2]
        rw [if_neg hne0, mul_zero]
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ e) hnot
  · rw [dif_neg he]
    symm
    apply (hg e).1
    by_contra hboth
    push Not at hboth
    exact he ⟨hboth.1, hboth.2⟩

open scoped Classical in
theorem part4_fbar_fourier_iso :
    ∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (e : E) (f₁ f₂ : FFun E X) (g : E → X × X → ℂ),
      IsFElement f₁ → IsFElement f₂ → (∀ e', IsFBarElement e' (g e')) →
      IsFBarElement e (tau e f₁) ∧
      IsFBarElement e (sharpOne (X := X) e) ∧
      IsFBarElement e (sharpMul e (g e) (tau e f₁)) ∧
      sharpMul e (sharpOne e) (g e) = g e ∧
      sharpMul e (g e) (sharpOne e) = g e ∧
      tau e (convMul f₁ f₂) = sharpMul e (tau e f₁) (tau e f₂) ∧
      tau e (convOne E X) = sharpOne e ∧
      IsFElement (tauInv g) ∧
      tauInv (fun e' => tau e' f₁) = f₁ ∧
      tau e (tauInv g) = g e := by
  intro E X _ _ _ _ _ _ _ e f₁ f₂ g hf₁ _ hg
  exact ⟨isFBarElement_tau e hf₁,
    isFBarElement_sharpOne e,
    isFBarElement_sharpMul e (hg e) (isFBarElement_tau e hf₁),
    sharpMul_sharpOne_left e (hg e),
    sharpMul_sharpOne_right e (hg e),
    tau_convMul e,
    tau_convOne e,
    isFElement_tauInv hg,
    tauInv_tau hf₁,
    tau_tauInv e hg⟩

end OMA.S_arxiv_2510_21499.Part4

end Part4Section

-- ==================== PART 5 ====================
section Part5Section

/-!
# Flagship #8 `arxiv-2510.21499` — Part 5: Ideal Decomposition `F̄^e = ⨁ F̄^{e,e*}`, Trace & Dimension

Self-contained proof of `part5_ideal_decomp_and_fbar_trace` inside
`namespace OMA.S_arxiv_2510_21499.Part5`.
-/

namespace OMA.S_arxiv_2510_21499.Part5

open OMA.S_arxiv_2510_21499
open scoped Classical

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; exact (ZMod.val_eq_zero z).mp h0
  · right; rw [← ZMod.natCast_zmod_val z, h1]; rfl

private lemma add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (a : E) :
    a + a = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    a + a = (1 : ZMod 2) • a + (1 : ZMod 2) • a := by simp
    _ = ((1 : ZMod 2) + 1) • a := (add_smul 1 1 a).symm
    _ = 0 := by rw [h11, zero_smul]

private lemma vadd_self_cancel {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (a : E) (x : X) : a +ᵥ (a +ᵥ x) = x := by
  rw [← add_vadd, add_self_zmod2, zero_vadd]

private lemma vadd_eq_iff_add_mem_stab {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (a b : E) (x : X) :
    a +ᵥ x = b +ᵥ x ↔ a + b ∈ stab E x := by
  change a +ᵥ x = b +ᵥ x ↔ (a + b) +ᵥ x = x
  constructor
  · intro h
    rw [add_vadd, ← h, vadd_self_cancel]
  · intro h
    calc
      a +ᵥ x = a +ᵥ ((a + b) +ᵥ x) := by rw [h]
      _ = (a + (a + b)) +ᵥ x := by rw [← add_vadd]
      _ = b +ᵥ x := by rw [← add_assoc, add_self_zmod2, zero_add]

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e' : E) (x : X) : stab E (e' +ᵥ x) = stab E x := by
  ext a
  change a +ᵥ (e' +ᵥ x) = e' +ᵥ x ↔ a +ᵥ x = x
  rw [← add_vadd, add_comm a e', add_vadd]
  constructor
  · intro h
    have := congrArg (fun y => e' +ᵥ y) h
    simpa [vadd_self_cancel] using this
  · intro h
    rw [h]

private lemma signChar_zero : signChar 0 = 1 := by
  simp [signChar]

private lemma signChar_one : signChar 1 = -1 := by
  simp [signChar]

private lemma signChar_add (a b : ZMod 2) : signChar (a + b) = signChar a * signChar b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [signChar, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma signChar_mul_self (a : ZMod 2) : signChar a * signChar a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signChar]

private lemma card_memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) :
    (memFinset M).card = Nat.card M := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma natCard_submodule_ne_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (M : Submodule (ZMod 2) E) :
    (Nat.card M : ℂ) ≠ 0 := by
  have : Nonempty M := ⟨⟨0, M.zero_mem⟩⟩
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma natCard_E_ne_zero (E : Type*) [AddCommGroup E] [Fintype E] :
    (Nat.card E : ℂ) ≠ 0 := by
  have : Nonempty E := ⟨0⟩
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma sum_signChar_submodule {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    (∑ a ∈ memFinset M, signChar (eStar a)) =
      if ∀ a ∈ M, eStar a = 0 then (Nat.card M : ℂ) else 0 := by
  split_ifs with h
  · have hsum : (∑ a ∈ memFinset M, signChar (eStar a)) = ∑ _a ∈ memFinset M, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [h a (Finset.mem_filter.mp ha).2, signChar_zero]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_memFinset]
  · push Not at h
    obtain ⟨a₀, ha₀, hne⟩ := h
    have ha₀_one : eStar a₀ = 1 := by
      rcases zmod2_eq_zero_or_one (eStar a₀) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    set S : ℂ := ∑ a ∈ memFinset M, signChar (eStar a)
    have hneg : S = -S := by
      have heq : S = ∑ a ∈ memFinset M, signChar (eStar (a₀ + a)) := by
        refine Finset.sum_equiv
          { toFun := fun a => a₀ + a
            invFun := fun a => a₀ + a
            left_inv := fun a => by dsimp only; rw [← add_assoc, add_self_zmod2, zero_add]
            right_inv := fun a => by dsimp only; rw [← add_assoc, add_self_zmod2, zero_add] }
          (fun a => by
            simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.coe_fn_mk]
            constructor
            · intro ha; exact M.add_mem ha₀ ha
            · intro ha
              have := M.add_mem ha₀ ha
              rwa [← add_assoc, add_self_zmod2, zero_add] at this)
          (fun a _ => by
            simp only [Equiv.coe_fn_mk, ← add_assoc, add_self_zmod2, zero_add])
      calc
        S = ∑ a ∈ memFinset M, signChar (eStar (a₀ + a)) := heq
        _ = ∑ a ∈ memFinset M, -(signChar (eStar a)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_add, signChar_add, ha₀_one, signChar_one, neg_one_mul]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * S = 0 := by
      calc
        (2 : ℂ) * S = S + S := two_mul S
        _ = S + (-S) := congrArg (S + ·) hneg
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma exists_dual_ne_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {e' : E} (he' : e' ≠ 0) :
    ∃ φ : E →ₗ[ZMod 2] ZMod 2, φ e' ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) E
  have hrepr : b.repr e' ≠ 0 := by
    intro h
    apply he'
    exact b.repr.injective (by rw [h, map_zero])
  have hex : ∃ i, b.repr e' i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨b.coord i, hi⟩

private lemma card_dualEFinset (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    (dualEFinset E).card = Nat.card E := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b := Module.Basis.ofVectorSpace (ZMod 2) E
  have : Finite (Module.Basis.ofVectorSpaceIndex (ZMod 2) E) :=
    Finite.of_injective b b.injective
  let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) E) := Fintype.ofFinite _
  let e1 : E ≃ₗ[ZMod 2] (Module.Basis.ofVectorSpaceIndex (ZMod 2) E → ZMod 2) := b.equivFun
  let e2 : (E →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2]
      (Module.Basis.ofVectorSpaceIndex (ZMod 2) E → ZMod 2) := (b.constr (ZMod 2)).symm
  have hcard : Nat.card (E →ₗ[ZMod 2] ZMod 2) = Nat.card E :=
    Nat.card_congr (e2.toEquiv.trans e1.toEquiv.symm)
  rw [← hcard]
  have : Finite (E →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f : E →ₗ[ZMod 2] ZMod 2 => (f : E → ZMod 2)) DFunLike.coe_injective
  let _ : Fintype (E →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hset : dualEFinset E = Finset.univ := by
    ext φ
    simp [dualEFinset]
  rw [hset, Finset.card_univ]

private lemma sum_signChar_dualE {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (e' : E) :
    (∑ eS ∈ dualEFinset E, signChar (eS e')) =
      if e' = 0 then (Nat.card E : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have hsum : (∑ eS ∈ dualEFinset E, signChar (eS 0)) = ∑ _eS ∈ dualEFinset E, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun eS _ => by rw [map_zero, signChar_zero]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_dualEFinset]
  · obtain ⟨φ, hφ⟩ := exists_dual_ne_zero h
    have hφ1 : φ e' = 1 := by
      rcases zmod2_eq_zero_or_one (φ e') with h0 | h1
      · exact absurd h0 hφ
      · exact h1
    set S : ℂ := ∑ eS ∈ dualEFinset E, signChar (eS e')
    have hneg : S = -S := by
      have heq : S = ∑ eS ∈ dualEFinset E, signChar ((φ + eS) e') := by
        refine Finset.sum_equiv
          { toFun := fun eS => φ + eS
            invFun := fun eS => φ + eS
            left_inv := fun eS => by
              ext v; simp [← add_assoc, add_self_zmod2]
            right_inv := fun eS => by
              ext v; simp [← add_assoc, add_self_zmod2] }
          (fun eS => by simp [dualEFinset])
          (fun eS _ => by
            simp only [Equiv.coe_fn_mk, ← add_assoc, add_self_zmod2, zero_add])
      calc
        S = ∑ eS ∈ dualEFinset E, signChar ((φ + eS) e') := heq
        _ = ∑ eS ∈ dualEFinset E, -(signChar (eS e')) := by
          refine Finset.sum_congr rfl fun eS _ => ?_
          rw [LinearMap.add_apply, signChar_add, hφ1, signChar_one, neg_one_mul]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * S = 0 := by
      calc
        (2 : ℂ) * S = S + S := two_mul S
        _ = S + (-S) := congrArg (S + ·) hneg
        _ = 0 := add_neg_cancel S
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma isFBarElement_sharpMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    {e : E} {f₁ f₂ : X × X → ℂ}
    (hf₁ : IsFBarElement e f₁) (hf₂ : IsFBarElement e f₂) :
    IsFBarElement e (sharpMul e f₁ f₂) := by
  constructor
  · intro x z hxz
    unfold sharpMul
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases hxz with hx | hz
    · rw [hf₁.1 x y (Or.inl hx), zero_mul]
    · rw [hf₂.1 y z (Or.inr hz), mul_zero]
  · intro e' x z
    unfold sharpMul
    refine Finset.sum_equiv
      { toFun := fun y => e' +ᵥ y
        invFun := fun y => e' +ᵥ y
        left_inv := fun y => vadd_self_cancel e' y
        right_inv := fun y => vadd_self_cancel e' y }
      (fun y => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
        rw [← add_vadd, add_comm e e', add_vadd]
        constructor
        · intro h; rw [h]
        · intro h
          have := congrArg (fun w => e' +ᵥ w) h
          simpa [vadd_self_cancel] using this)
      (fun y _ => by
        simp only [Equiv.coe_fn_mk]
        rw [← hf₁.2 e' x (e' +ᵥ y), ← hf₂.2 e' (e' +ᵥ y) z, vadd_self_cancel])

private lemma shiftOp_sharpMul_left {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e e' : E) (f₁ f₂ : X × X → ℂ) :
    shiftOp e' (sharpMul e f₁ f₂) = sharpMul e (shiftOp e' f₁) f₂ :=
  rfl

private lemma shiftOp_sharpMul_right {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    {e : E} {f₁ : X × X → ℂ} (hf₁ : IsFBarElement e f₁) (e' : E) (f₂ : X × X → ℂ) :
    shiftOp e' (sharpMul e f₁ f₂) = sharpMul e f₁ (shiftOp e' f₂) := by
  ext ⟨x, z⟩
  unfold shiftOp sharpMul
  refine Finset.sum_equiv
    { toFun := fun y => e' +ᵥ y
      invFun := fun y => e' +ᵥ y
      left_inv := fun y => vadd_self_cancel e' y
      right_inv := fun y => vadd_self_cancel e' y }
    (fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
      rw [← add_vadd, add_comm e e', add_vadd]
      constructor
      · intro h; rw [h]
      · intro h
        have := congrArg (fun w => e' +ᵥ w) h
        simpa [vadd_self_cancel] using this)
    (fun y _ => by
      simp only [Equiv.coe_fn_mk]
      rw [← hf₁.2 e' x (e' +ᵥ y), vadd_self_cancel])

private lemma sharpMul_smul_left {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (c : ℂ) (f₁ f₂ : X × X → ℂ) :
    sharpMul e (c • f₁) f₂ = c • sharpMul e f₁ f₂ := by
  ext ⟨x, z⟩
  simp only [sharpMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private lemma sharpMul_smul_right {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (c : ℂ) (f₁ f₂ : X × X → ℂ) :
    sharpMul e f₁ (c • f₂) = c • sharpMul e f₁ f₂ := by
  ext ⟨x, z⟩
  simp only [sharpMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

private lemma isFBarEigen_sharpMul_left {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    {e : E} {eStar : E →ₗ[ZMod 2] ZMod 2} {g₁ g₂ : X × X → ℂ}
    (hg₁ : IsFBarElement e g₁) (hg₂ : IsFBarEigen e eStar g₂) :
    IsFBarEigen e eStar (sharpMul e g₁ g₂) := by
  refine ⟨isFBarElement_sharpMul hg₁ hg₂.1, fun e' => ?_⟩
  rw [shiftOp_sharpMul_right hg₁ e' g₂, hg₂.2 e', sharpMul_smul_right]

private lemma isFBarEigen_sharpMul_right {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    {e : E} {eStar : E →ₗ[ZMod 2] ZMod 2} {g₁ g₂ : X × X → ℂ}
    (hg₁ : IsFBarElement e g₁) (hg₂ : IsFBarEigen e eStar g₂) :
    IsFBarEigen e eStar (sharpMul e g₂ g₁) := by
  refine ⟨isFBarElement_sharpMul hg₂.1 hg₁, fun e' => ?_⟩
  rw [shiftOp_sharpMul_left e e' g₂ g₁, hg₂.2 e', sharpMul_smul_left]

private lemma isFBarElement_shiftOp {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] {e : E} {g : X × X → ℂ} (hg : IsFBarElement e g) (e' : E) :
    IsFBarElement e (shiftOp e' g) := by
  constructor
  · intro x y hxy
    unfold shiftOp
    apply hg.1
    rcases hxy with hx | hy
    · left
      intro h
      apply hx
      rw [← add_vadd, add_comm e e', add_vadd] at h
      have := congrArg (fun w => e' +ᵥ w) h
      simpa [vadd_self_cancel] using this
    · exact Or.inr hy
  · intro a x y
    unfold shiftOp
    rw [← add_vadd, add_comm e' a, add_vadd]
    exact hg.2 a (e' +ᵥ x) y

private lemma isFBarEigen_projEigen {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddAction E X]
    {e : E} (eStar : E →ₗ[ZMod 2] ZMod 2) {g : X × X → ℂ} (hg : IsFBarElement e g) :
    IsFBarEigen e eStar (projEigen eStar g) := by
  constructor
  · constructor
    · intro x y hxy
      unfold projEigen
      rw [Finset.sum_eq_zero, mul_zero]
      intro e' _
      rw [(isFBarElement_shiftOp hg e').1 x y hxy, mul_zero]
    · intro a x y
      unfold projEigen
      congr 1
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [(isFBarElement_shiftOp hg e').2 a x y]
  · intro a
    ext ⟨x, y⟩
    simp only [shiftOp, projEigen, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun e' => ?_
    simp only [Equiv.coe_addLeft]
    rw [← add_vadd, add_comm e' a, map_add, signChar_add]
    have hmul : signChar (eStar a) * (signChar (eStar a) * signChar (eStar e')) =
        signChar (eStar e') := by
      rw [← mul_assoc, signChar_mul_self, one_mul]
    calc
      signChar (eStar e') * g ((a + e') +ᵥ x, y) =
          (signChar (eStar a) * (signChar (eStar a) * signChar (eStar e'))) *
            g ((a + e') +ᵥ x, y) := by rw [hmul]
      _ = signChar (eStar a) *
            (signChar (eStar a) * signChar (eStar e') * g ((a + e') +ᵥ x, y)) := by ring

private lemma projEigen_of_isFBarEigen {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddAction E X]
    {e : E} {eStar : E →ₗ[ZMod 2] ZMod 2} {g : X × X → ℂ} (hg : IsFBarEigen e eStar g) :
    projEigen eStar g = g := by
  ext p
  unfold projEigen
  have hsum : (∑ e' : E, signChar (eStar e') * shiftOp e' g p) = ∑ _e' : E, g p := by
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hg.2 e', Pi.smul_apply, smul_eq_mul, ← mul_assoc, signChar_mul_self, one_mul]
  rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← mul_assoc, inv_mul_cancel₀ (natCard_E_ne_zero E), one_mul]

private lemma projEigen_sharpMul {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    {e : E} {eStar : E →ₗ[ZMod 2] ZMod 2} {g₁ g₂ : X × X → ℂ}
    (hg₂ : IsFBarEigen e eStar g₂) :
    projEigen eStar (sharpMul e g₁ g₂) =
      sharpMul e (projEigen eStar g₁) (projEigen eStar g₂) := by
  rw [projEigen_of_isFBarEigen hg₂]
  ext ⟨x, z⟩
  unfold projEigen sharpMul shiftOp
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun e' _ => ?_
  ring

private lemma sum_projEigen_eq_self {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [AddAction E X]
    (g : X × X → ℂ) (p : X × X) :
    (∑ eS ∈ dualEFinset E, projEigen eS g p) = g p := by
  unfold projEigen
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      (∑ e' : E, ∑ eS ∈ dualEFinset E, signChar (eS e') * shiftOp e' g p) =
        (Nat.card E : ℂ) * shiftOp (0 : E) g p := by
    calc
      (∑ e' : E, ∑ eS ∈ dualEFinset E, signChar (eS e') * shiftOp e' g p) =
          ∑ e' : E, (∑ eS ∈ dualEFinset E, signChar (eS e')) * shiftOp e' g p := by
        refine Finset.sum_congr rfl fun e' _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ e' : E, (if e' = 0 then (Nat.card E : ℂ) else 0) * shiftOp e' g p := by
        refine Finset.sum_congr rfl fun e' _ => by rw [sum_signChar_dualE]
      _ = (Nat.card E : ℂ) * shiftOp (0 : E) g p := by
        simp
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (natCard_E_ne_zero E), one_mul]
  simp [shiftOp, zero_vadd]

private lemma eStar_eq_zero_of_ne_zero {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] {e : E} {eStar : E →ₗ[ZMod 2] ZMod 2} {g : X × X → ℂ}
    (hg : IsFBarEigen e eStar g) (hne : g ≠ 0) :
    eStar e = 0 := by
  have hex : ∃ p : X × X, g p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨⟨x, y⟩, hxy⟩ := hex
  have hex_fix : e +ᵥ x = x := by
    by_contra hne_fix
    exact hxy (hg.1.1 x y (Or.inl hne_fix))
  have h1 : shiftOp e g (x, y) = g (x, y) := by
    simp [shiftOp, hex_fix]
  have h2 : shiftOp e g (x, y) = signChar (eStar e) * g (x, y) := by
    rw [hg.2 e]; simp
  have hsc : signChar (eStar e) = 1 := by
    have : signChar (eStar e) * g (x, y) = 1 * g (x, y) := by rw [← h2, h1, one_mul]
    exact mul_right_cancel₀ hxy this
  rcases zmod2_eq_zero_or_one (eStar e) with h0 | h1'
  · exact h0
  · rw [h1', signChar_one] at hsc
    norm_num at hsc

private lemma card_fiber_vadd_sub {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq X] [AddAction E X]
    (M : Submodule (ZMod 2) E) (x : X) {a₀ : E} (ha₀ : a₀ ∈ M) :
    ((memFinset M).filter (fun a => a +ᵥ x = a₀ +ᵥ x)).card =
      Nat.card (stab E x ⊓ M : Submodule (ZMod 2) E) := by
  rw [← card_memFinset]
  refine Finset.card_bij (fun a _ => a + a₀) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha
    simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(vadd_eq_iff_add_mem_stab a a₀ x).mp ha.2,
      M.add_mem (Finset.mem_filter.mp ha.1).2 ha₀⟩
  · intro a₁ _ a₂ _ h
    have := congrArg (fun u => u + a₀) h
    simpa [add_assoc, add_self_zmod2] using this
  · intro c hc
    simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨c + a₀, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact M.add_mem hc.2 ha₀
      · rw [vadd_eq_iff_add_mem_stab, add_assoc, add_self_zmod2, add_zero]
        exact hc.1
    · rw [add_assoc, add_self_zmod2, add_zero]

private lemma card_orbit_mul_stab {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq X] [AddAction E X] (y₀ : X) :
    ((Finset.univ.image (fun c : E => c +ᵥ y₀)).card : ℂ) *
      (Nat.card (stab E y₀) : ℂ) = (Nat.card E : ℂ) := by
  have hnat :
      (Finset.univ.image (fun c : E => c +ᵥ y₀)).card * Nat.card (stab E y₀) = Nat.card E := by
    have hsum :
        (Finset.univ : Finset E).card =
          ∑ x ∈ Finset.univ.image (fun c : E => c +ᵥ y₀),
            ((Finset.univ : Finset E).filter (fun c => c +ᵥ y₀ = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have hconst :
        ∀ x ∈ Finset.univ.image (fun c : E => c +ᵥ y₀),
          ((Finset.univ : Finset E).filter (fun c => c +ᵥ y₀ = x)).card =
            Nat.card (stab E y₀) := by
      intro x hx
      obtain ⟨c₀, _, rfl⟩ := Finset.mem_image.mp hx
      have htop : (Finset.univ : Finset E) = memFinset (⊤ : Submodule (ZMod 2) E) := by
        ext c; simp [memFinset]
      rw [htop, card_fiber_vadd_sub (⊤ : Submodule (ZMod 2) E) y₀ Submodule.mem_top, inf_top_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
    rw [← hsum, Finset.card_univ, Nat.card_eq_fintype_card]
  exact_mod_cast hnat

private lemma sum_stab_div_eq_simpleDim {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    (∑ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x),
        if ∀ a ∈ stab E x, eStar a = 0 then
          (Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ)
        else 0) = simpleDim E X e eStar := by
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x), stab E x ∈ subFinset E := by
    intro x _; simp [subFinset]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold simpleDim
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : e ∈ A ∧ ∀ a ∈ A, eStar a = 0
  · rw [if_pos hA]
    have hfilt :
        (Finset.univ.filter (fun x : X => e +ᵥ x = x)).filter (fun x => stab E x = A) =
          Finset.univ.filter (fun x : X => stab E x = A) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hx
        refine ⟨?_, hx⟩
        have : e ∈ stab E x := hx.symm ▸ hA.1
        exact this
    rw [hfilt]
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun x : X => stab E x = A),
            if ∀ a ∈ stab E x, eStar a = 0 then
              (Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ)
            else 0) =
          ∑ _x ∈ Finset.univ.filter (fun x : X => stab E x = A),
            ((Nat.card A : ℂ) / (Nat.card E : ℂ)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hst : stab E x = A := (Finset.mem_filter.mp hx).2
      rw [hst, if_pos hA.2]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, div_div_eq_mul_div, mul_div_assoc]
  · rw [if_neg hA]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have heA : e ∈ A := hx.2 ▸ hx.1
    have hnot : ¬ ∀ a ∈ A, eStar a = 0 := fun h => hA ⟨heA, h⟩
    rw [hx.2, if_neg hnot]

private lemma sum_signChar_coset {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq X] [AddAction E X]
    (eStar : E →ₗ[ZMod 2] ZMod 2) (x : X) (d : E) :
    (∑ e' : E, signChar (eStar e') * (if e' +ᵥ x = d +ᵥ x then (1 : ℂ) else 0)) =
      signChar (eStar d) *
        (if ∀ s ∈ stab E x, eStar s = 0 then (Nat.card (stab E x) : ℂ) else 0) := by
  have hsum :
      (∑ e' : E, signChar (eStar e') * (if e' +ᵥ x = d +ᵥ x then (1 : ℂ) else 0)) =
        ∑ e' ∈ (Finset.univ : Finset E).filter (fun e' => e' + d ∈ stab E x),
          signChar (eStar e') := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [vadd_eq_iff_add_mem_stab]
    split_ifs <;> simp
  rw [hsum]
  have hbij :
      (∑ e' ∈ (Finset.univ : Finset E).filter (fun e' => e' + d ∈ stab E x),
          signChar (eStar e')) =
        ∑ s ∈ memFinset (stab E x), signChar (eStar (d + s)) := by
    refine Finset.sum_equiv
      { toFun := fun e' => d + e'
        invFun := fun s => d + s
        left_inv := fun e' => by dsimp only; rw [← add_assoc, add_self_zmod2, zero_add]
        right_inv := fun s => by dsimp only; rw [← add_assoc, add_self_zmod2, zero_add] }
      (fun e' => by
        simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
        rw [add_comm d e'])
      (fun e' _ => by
        simp only [Equiv.coe_fn_mk]
        rw [← add_assoc, add_self_zmod2, zero_add])
  rw [hbij]
  calc
    (∑ s ∈ memFinset (stab E x), signChar (eStar (d + s))) =
        ∑ s ∈ memFinset (stab E x), signChar (eStar d) * signChar (eStar s) := by
      refine Finset.sum_congr rfl fun s _ => by rw [map_add, signChar_add]
    _ = signChar (eStar d) * ∑ s ∈ memFinset (stab E x), signChar (eStar s) :=
      (Finset.mul_sum _ _ _).symm
    _ = signChar (eStar d) *
          (if ∀ s ∈ stab E x, eStar s = 0 then (Nat.card (stab E x) : ℂ) else 0) := by
      rw [sum_signChar_submodule]

private lemma sum_over_stab_orbit {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    {e : E} (eStar : E →ₗ[ZMod 2] ZMod 2) {x y : X}
    (hx : e +ᵥ x = x) (hy : e +ᵥ y = y)
    (hvan : ∀ s ∈ stab E x, eStar s = 0) :
    (∑ z ∈ Finset.univ.filter (fun z : X => e +ᵥ z = z),
        (if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0) *
          basisFBar e x y (z, y)) =
      (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)⁻¹ *
        (if ∀ a ∈ stab E y, eStar a = 0 then (Nat.card (stab E y) : ℂ) else 0) := by
  set S : Finset X := (memFinset (stab E y)).image (fun a => a +ᵥ x)
  have hS_sub : S ⊆ Finset.univ.filter (fun z : X => e +ᵥ z = z) := by
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← add_vadd, add_comm e a, add_vadd, hx]
  have hsum_eq :
      (∑ z ∈ Finset.univ.filter (fun z : X => e +ᵥ z = z),
          (if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0) *
            basisFBar e x y (z, y)) =
        ∑ z ∈ S, if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0 := by
    rw [← Finset.sum_subset hS_sub]
    · refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      have ha' : a ∈ stab E y := (Finset.mem_filter.mp ha).2
      have hb : basisFBar e x y (a +ᵥ x, y) = 1 := by
        unfold basisFBar
        rw [if_pos ⟨hx, hy, ⟨a, Prod.ext rfl ha'.symm⟩⟩]
      rw [hb, mul_one]
    · intro z _ hzS
      have hb : basisFBar e x y (z, y) = 0 := by
        unfold basisFBar
        rw [if_neg]
        rintro ⟨_, _, a, ha⟩
        have h1 : z = a +ᵥ x := congrArg Prod.fst ha
        have h2 : y = a +ᵥ y := congrArg Prod.snd ha
        apply hzS
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩, h1.symm⟩
      rw [hb, mul_zero]
  rw [hsum_eq]
  have hfiber :
      (∑ a ∈ memFinset (stab E y), signChar (eStar a)) =
        (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ) *
          ∑ z ∈ S,
            if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0 := by
    rw [Finset.mul_sum]
    have hmaps : ∀ a ∈ memFinset (stab E y), a +ᵥ x ∈ S :=
      fun a ha => Finset.mem_image_of_mem _ ha
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hz
    have ha₀' : a₀ ∈ stab E y := (Finset.mem_filter.mp ha₀).2
    have hex : ∃ a ∈ stab E y, a₀ +ᵥ x = a +ᵥ x := ⟨a₀, ha₀', rfl⟩
    rw [dif_pos hex]
    have hconst :
        ∀ a ∈ (memFinset (stab E y)).filter (fun a => a +ᵥ x = a₀ +ᵥ x),
          signChar (eStar a) = signChar (eStar hex.choose) := by
      intro a ha
      have hax : a +ᵥ x = hex.choose +ᵥ x :=
        (Finset.mem_filter.mp ha).2.trans hex.choose_spec.2
      have hdiff : a + hex.choose ∈ stab E x := (vadd_eq_iff_add_mem_stab a hex.choose x).mp hax
      have heq : eStar a = eStar hex.choose := by
        have h0 := hvan (a + hex.choose) hdiff
        rw [map_add] at h0
        calc
          eStar a = eStar a + (eStar hex.choose + eStar hex.choose) := by
            rw [add_self_zmod2, add_zero]
          _ = (eStar a + eStar hex.choose) + eStar hex.choose := by rw [add_assoc]
          _ = eStar hex.choose := by rw [h0, zero_add]
      rw [heq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_fiber_vadd_sub (stab E y) x ha₀']
  rw [sum_signChar_submodule] at hfiber
  have hne := natCard_submodule_ne_zero (stab E x ⊓ stab E y : Submodule (ZMod 2) E)
  calc
    (∑ z ∈ S, if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0) =
        (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          ((Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ) *
            ∑ z ∈ S, if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)⁻¹ *
          (if ∀ a ∈ stab E y, eStar a = 0 then (Nat.card (stab E y) : ℂ) else 0) := by
      rw [← hfiber]

private lemma fbarTrace_sharpOne {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    fbarTrace e eStar (sharpOne (X := X) e) = (simpleDim E X e eStar) ^ 2 := by
  have hterm :
      ∀ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x),
        ∀ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
          sharpMul e (projEigen eStar (sharpOne (X := X) e)) (basisFBar e x y) (x, y) /
              ((Nat.card E : ℂ) /
                (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)) =
            (if ∀ s ∈ stab E x, eStar s = 0 then
              (Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ) else 0) *
            (if ∀ a ∈ stab E y, eStar a = 0 then
              (Nat.card (stab E y) : ℂ) / (Nat.card E : ℂ) else 0) := by
    intro x hx y hy
    have hx' : e +ᵥ x = x := (Finset.mem_filter.mp hx).2
    have hy' : e +ᵥ y = y := (Finset.mem_filter.mp hy).2
    have hnum :
        sharpMul e (projEigen eStar (sharpOne (X := X) e)) (basisFBar e x y) (x, y) =
          (Nat.card E : ℂ)⁻¹ *
            ((if ∀ s ∈ stab E x, eStar s = 0 then (Nat.card (stab E x) : ℂ) else 0) *
              ((Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)⁻¹ *
                (if ∀ a ∈ stab E y, eStar a = 0 then (Nat.card (stab E y) : ℂ) else 0))) := by
      unfold sharpMul projEigen shiftOp
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 1
      by_cases hvan : ∀ s ∈ stab E x, eStar s = 0
      · rw [if_pos hvan]
        have hstep :
            (∑ z ∈ Finset.univ.filter (fun z : X => e +ᵥ z = z),
                (∑ e' : E, signChar (eStar e') * sharpOne (X := X) e (e' +ᵥ x, z)) *
                  basisFBar e x y (z, y)) =
              (Nat.card (stab E x) : ℂ) *
                ∑ z ∈ Finset.univ.filter (fun z : X => e +ᵥ z = z),
                  (if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0) *
                    basisFBar e x y (z, y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hex : ∃ a ∈ stab E y, z = a +ᵥ x
          · rw [dif_pos hex]
            set a := hex.choose
            have hz : z = a +ᵥ x := hex.choose_spec.2
            have hinner :
                (∑ e' : E, signChar (eStar e') * sharpOne (X := X) e (e' +ᵥ x, z)) =
                  signChar (eStar a) * (Nat.card (stab E x) : ℂ) := by
              have hsimp :
                  (∑ e' : E, signChar (eStar e') * sharpOne (X := X) e (e' +ᵥ x, z)) =
                    ∑ e' : E, signChar (eStar e') *
                      (if e' +ᵥ x = a +ᵥ x then (1 : ℂ) else 0) := by
                refine Finset.sum_congr rfl fun e' _ => ?_
                unfold sharpOne
                have hfix : e +ᵥ (e' +ᵥ x) = e' +ᵥ x := by
                  rw [← add_vadd, add_comm e e', add_vadd, hx']
                rw [hz]
                simp [hfix]
              rw [hsimp, sum_signChar_coset, if_pos hvan]
            rw [hinner]
            ring
          · rw [dif_neg hex]
            have hb : basisFBar e x y (z, y) = 0 := by
              unfold basisFBar
              rw [if_neg]
              rintro ⟨_, _, a, ha⟩
              exact hex ⟨a, (congrArg Prod.snd ha).symm, congrArg Prod.fst ha⟩
            rw [hb, mul_zero, mul_zero, mul_zero]
        rw [hstep, sum_over_stab_orbit eStar hx' hy' hvan]
      · rw [if_neg hvan, zero_mul]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hex : ∃ a ∈ stab E y, z = a +ᵥ x
        · set a := hex.choose
          have hz : z = a +ᵥ x := hex.choose_spec.2
          have hinner :
              (∑ e' : E, signChar (eStar e') * sharpOne (X := X) e (e' +ᵥ x, z)) = 0 := by
            have hsimp :
                (∑ e' : E, signChar (eStar e') * sharpOne (X := X) e (e' +ᵥ x, z)) =
                  ∑ e' : E, signChar (eStar e') *
                    (if e' +ᵥ x = a +ᵥ x then (1 : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun e' _ => ?_
              unfold sharpOne
              have hfix : e +ᵥ (e' +ᵥ x) = e' +ᵥ x := by
                rw [← add_vadd, add_comm e e', add_vadd, hx']
              rw [hz]
              simp [hfix]
            rw [hsimp, sum_signChar_coset, if_neg hvan, mul_zero]
          rw [hinner, zero_mul]
        · have hb : basisFBar e x y (z, y) = 0 := by
            unfold basisFBar
            rw [if_neg]
            rintro ⟨_, _, a, ha⟩
            exact hex ⟨a, (congrArg Prod.snd ha).symm, congrArg Prod.fst ha⟩
          rw [hb, mul_zero]
    rw [hnum]
    have hE := natCard_E_ne_zero E
    have hI := natCard_submodule_ne_zero (stab E x ⊓ stab E y : Submodule (ZMod 2) E)
    split_ifs <;> field_simp [hE, hI] <;> ring
  unfold fbarTrace
  calc
    (∑ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x),
        ∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
          sharpMul e (projEigen eStar (sharpOne (X := X) e)) (basisFBar e x y) (x, y) /
            ((Nat.card E : ℂ) /
              (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ))) =
        ∑ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x),
          ∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
            (if ∀ s ∈ stab E x, eStar s = 0 then
              (Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ) else 0) *
            (if ∀ a ∈ stab E y, eStar a = 0 then
              (Nat.card (stab E y) : ℂ) / (Nat.card E : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
    _ = (∑ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x),
          if ∀ s ∈ stab E x, eStar s = 0 then
            (Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ) else 0) *
        (∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
          if ∀ a ∈ stab E y, eStar a = 0 then
            (Nat.card (stab E y) : ℂ) / (Nat.card E : ℂ) else 0) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    _ = simpleDim E X e eStar * simpleDim E X e eStar := by
      rw [sum_stab_div_eq_simpleDim]
    _ = (simpleDim E X e eStar) ^ 2 := (sq _).symm

private lemma fbarTrace_basisFBar_eq_zero_of_not_orbit {E X : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) {x₀ y₀ : X}
    (hnot : ¬ ∃ e₀ : E, x₀ = e₀ +ᵥ y₀) :
    fbarTrace e eStar (basisFBar e x₀ y₀) = 0 := by
  unfold fbarTrace
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  have hnum : sharpMul e (projEigen eStar (basisFBar e x₀ y₀)) (basisFBar e x y) (x, y) = 0 := by
    unfold sharpMul projEigen shiftOp
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h2 : basisFBar e x y (z, y) = 0
    · rw [h2, mul_zero]
    · have ha : ∃ a : E, z = a +ᵥ x := by
        unfold basisFBar at h2
        split_ifs at h2 with h
        · obtain ⟨_, _, a, ha⟩ := h
          exact ⟨a, congrArg Prod.fst ha⟩
        · exact absurd rfl h2
      obtain ⟨a, rfl⟩ := ha
      have h1 : ∀ e' : E, basisFBar e x₀ y₀ (e' +ᵥ x, a +ᵥ x) = 0 := by
        intro e'
        unfold basisFBar
        rw [if_neg]
        rintro ⟨_, _, b, hb⟩
        have hb1 : e' +ᵥ x = b +ᵥ x₀ := congrArg Prod.fst hb
        have hb2 : a +ᵥ x = b +ᵥ y₀ := congrArg Prod.snd hb
        apply hnot
        refine ⟨b + e' + a + b, ?_⟩
        have hx : x = (a + b) +ᵥ y₀ := by
          calc
            x = a +ᵥ (a +ᵥ x) := (vadd_self_cancel a x).symm
            _ = a +ᵥ (b +ᵥ y₀) := by rw [hb2]
            _ = (a + b) +ᵥ y₀ := (add_vadd a b y₀).symm
        calc
          x₀ = b +ᵥ (b +ᵥ x₀) := (vadd_self_cancel b x₀).symm
          _ = b +ᵥ (e' +ᵥ x) := by rw [← hb1]
          _ = b +ᵥ (e' +ᵥ ((a + b) +ᵥ y₀)) := by rw [hx]
          _ = (b + e' + a + b) +ᵥ y₀ := by simp only [← add_vadd, add_assoc]
      have hsum : (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, a +ᵥ x)) = 0 :=
        Finset.sum_eq_zero fun e' _ => by rw [h1 e', mul_zero]
      rw [hsum, mul_zero, zero_mul]
  rw [hnum, zero_div]

private lemma fbarTrace_basisFBar_orbit {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) {x₀ y₀ : X}
    (hx₀ : e +ᵥ x₀ = x₀) (hy₀ : e +ᵥ y₀ = y₀) {e₀ : E} (hxo : x₀ = e₀ +ᵥ y₀) :
    fbarTrace e eStar (basisFBar e x₀ y₀) =
      if ∀ s ∈ stab E y₀, eStar s = 0 then
        signChar (eStar e₀) * simpleDim E X e eStar
      else 0 := by
  set O : Finset X := Finset.univ.image (fun c : E => c +ᵥ y₀)
  have hO_sub : O ⊆ Finset.univ.filter (fun x : X => e +ᵥ x = x) := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← add_vadd, add_comm e c, add_vadd, hy₀]
  have hbasis_equiv :
      ∀ (x : X) (a e' : E), x ∈ O →
        basisFBar e x₀ y₀ (e' +ᵥ x, a +ᵥ x) =
          if e' +ᵥ x = (e₀ + a) +ᵥ x then (1 : ℂ) else 0 := by
    intro x a e' hxO
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxO
    unfold basisFBar
    by_cases h1 : e +ᵥ x₀ = x₀ ∧ e +ᵥ y₀ = y₀ ∧
        ∃ b : E, (e' +ᵥ (c +ᵥ y₀), a +ᵥ (c +ᵥ y₀)) = (b +ᵥ x₀, b +ᵥ y₀)
    · rw [if_pos h1]
      have h2 : e' +ᵥ (c +ᵥ y₀) = (e₀ + a) +ᵥ (c +ᵥ y₀) := by
        obtain ⟨_, _, b, hb⟩ := h1
        have hb1 : e' +ᵥ (c +ᵥ y₀) = b +ᵥ x₀ := congrArg Prod.fst hb
        have hb2 : a +ᵥ (c +ᵥ y₀) = b +ᵥ y₀ := congrArg Prod.snd hb
        calc
          e' +ᵥ (c +ᵥ y₀) = b +ᵥ (e₀ +ᵥ y₀) := by rw [hb1, hxo]
          _ = e₀ +ᵥ (b +ᵥ y₀) := by rw [← add_vadd, add_comm b e₀, add_vadd]
          _ = e₀ +ᵥ (a +ᵥ (c +ᵥ y₀)) := by rw [← hb2]
          _ = (e₀ + a) +ᵥ (c +ᵥ y₀) := (add_vadd e₀ a (c +ᵥ y₀)).symm
      rw [if_pos h2]
    · rw [if_neg h1]
      by_cases h2 : e' +ᵥ (c +ᵥ y₀) = (e₀ + a) +ᵥ (c +ᵥ y₀)
      · exfalso
        apply h1
        refine ⟨hx₀, hy₀, a + c, Prod.ext ?_ ?_⟩
        · calc
            e' +ᵥ (c +ᵥ y₀) = (e₀ + a) +ᵥ (c +ᵥ y₀) := h2
            _ = (a + c) +ᵥ (e₀ +ᵥ y₀) := by
              simp only [← add_vadd]
              congr 1
              abel
            _ = (a + c) +ᵥ x₀ := by rw [hxo]
        · exact (add_vadd a c y₀).symm
      · rw [if_neg h2]
  have houter_zero :
      ∀ x ∈ Finset.univ.filter (fun x : X => e +ᵥ x = x), x ∉ O →
        ∀ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
          sharpMul e (projEigen eStar (basisFBar e x₀ y₀)) (basisFBar e x y) (x, y) = 0 := by
    intro x _ hxO y _
    unfold sharpMul projEigen shiftOp
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h2 : basisFBar e x y (z, y) = 0
    · rw [h2, mul_zero]
    · have ha : ∃ a : E, z = a +ᵥ x := by
        unfold basisFBar at h2
        split_ifs at h2 with h
        · obtain ⟨_, _, a, ha⟩ := h
          exact ⟨a, congrArg Prod.fst ha⟩
        · exact absurd rfl h2
      obtain ⟨a, rfl⟩ := ha
      have h1 : ∀ e' : E, basisFBar e x₀ y₀ (e' +ᵥ x, a +ᵥ x) = 0 := by
        intro e'
        unfold basisFBar
        rw [if_neg]
        rintro ⟨_, _, b, hb⟩
        have hb2 : a +ᵥ x = b +ᵥ y₀ := congrArg Prod.snd hb
        apply hxO
        refine Finset.mem_image.mpr ⟨a + b, Finset.mem_univ _, ?_⟩
        calc
          (a + b) +ᵥ y₀ = a +ᵥ (b +ᵥ y₀) := add_vadd a b y₀
          _ = a +ᵥ (a +ᵥ x) := by rw [hb2]
          _ = x := vadd_self_cancel a x
      have hsum : (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, a +ᵥ x)) = 0 :=
        Finset.sum_eq_zero fun e' _ => by rw [h1 e', mul_zero]
      rw [hsum, mul_zero, zero_mul]
  unfold fbarTrace
  rw [← Finset.sum_subset hO_sub (fun x hx hxO =>
    Finset.sum_eq_zero fun y hy => by rw [houter_zero x hx hxO y hy, zero_div])]
  by_cases hvan0 : ∀ s ∈ stab E y₀, eStar s = 0
  · rw [if_pos hvan0]
    have hterm :
        ∀ x ∈ O, ∀ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
          sharpMul e (projEigen eStar (basisFBar e x₀ y₀)) (basisFBar e x y) (x, y) /
              ((Nat.card E : ℂ) /
                (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)) =
            signChar (eStar e₀) *
              ((Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ)) *
              (if ∀ a ∈ stab E y, eStar a = 0 then
                (Nat.card (stab E y) : ℂ) / (Nat.card E : ℂ) else 0) := by
      intro x hxO y hy
      have hx' : e +ᵥ x = x := (Finset.mem_filter.mp (hO_sub hxO)).2
      have hy' : e +ᵥ y = y := (Finset.mem_filter.mp hy).2
      have hst : stab E x = stab E y₀ := by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxO
        exact stab_vadd c y₀
      have hvanx : ∀ s ∈ stab E x, eStar s = 0 := by rw [hst]; exact hvan0
      have hnum :
          sharpMul e (projEigen eStar (basisFBar e x₀ y₀)) (basisFBar e x y) (x, y) =
            (Nat.card E : ℂ)⁻¹ *
              (signChar (eStar e₀) * (Nat.card (stab E x) : ℂ) *
                ((Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)⁻¹ *
                  (if ∀ a ∈ stab E y, eStar a = 0 then (Nat.card (stab E y) : ℂ) else 0))) := by
        unfold sharpMul projEigen shiftOp
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        have hstep :
            (∑ z ∈ Finset.univ.filter (fun z : X => e +ᵥ z = z),
                (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, z)) *
                  basisFBar e x y (z, y)) =
              (signChar (eStar e₀) * (Nat.card (stab E x) : ℂ)) *
                ∑ z ∈ Finset.univ.filter (fun z : X => e +ᵥ z = z),
                  (if h : ∃ a ∈ stab E y, z = a +ᵥ x then signChar (eStar h.choose) else 0) *
                    basisFBar e x y (z, y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hex : ∃ a ∈ stab E y, z = a +ᵥ x
          · rw [dif_pos hex]
            set a := hex.choose
            have hz : z = a +ᵥ x := hex.choose_spec.2
            have hinner :
                (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, z)) =
                  signChar (eStar e₀) * signChar (eStar a) * (Nat.card (stab E x) : ℂ) := by
              have hsimp :
                  (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, z)) =
                    ∑ e' : E, signChar (eStar e') *
                      (if e' +ᵥ x = (e₀ + a) +ᵥ x then (1 : ℂ) else 0) := by
                refine Finset.sum_congr rfl fun e' _ => ?_
                rw [hz, hbasis_equiv x a e' hxO]
              rw [hsimp, sum_signChar_coset, if_pos hvanx, map_add, signChar_add]
            rw [hinner]
            ring
          · rw [dif_neg hex]
            have hb : basisFBar e x y (z, y) = 0 := by
              unfold basisFBar
              rw [if_neg]
              rintro ⟨_, _, a, ha⟩
              exact hex ⟨a, (congrArg Prod.snd ha).symm, congrArg Prod.fst ha⟩
            rw [hb, mul_zero, mul_zero, mul_zero]
        rw [hstep, sum_over_stab_orbit eStar hx' hy' hvanx]
        ring
      rw [hnum]
      have hE := natCard_E_ne_zero E
      have hI := natCard_submodule_ne_zero (stab E x ⊓ stab E y : Submodule (ZMod 2) E)
      split_ifs
      · field_simp [hE, hI]
      · simp
    calc
      (∑ x ∈ O, ∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
          sharpMul e (projEigen eStar (basisFBar e x₀ y₀)) (basisFBar e x y) (x, y) /
            ((Nat.card E : ℂ) /
              (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ))) =
          ∑ x ∈ O, ∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
            signChar (eStar e₀) *
              ((Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ)) *
              (if ∀ a ∈ stab E y, eStar a = 0 then
                (Nat.card (stab E y) : ℂ) / (Nat.card E : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x hxO => Finset.sum_congr rfl fun y hy => hterm x hxO y hy
      _ = (∑ x ∈ O, signChar (eStar e₀) * ((Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ))) *
          (∑ y ∈ Finset.univ.filter (fun y : X => e +ᵥ y = y),
            if ∀ a ∈ stab E y, eStar a = 0 then
              (Nat.card (stab E y) : ℂ) / (Nat.card E : ℂ) else 0) :=
        (Finset.sum_mul_sum _ _ _ _).symm
      _ = signChar (eStar e₀) * simpleDim E X e eStar := by
        rw [sum_stab_div_eq_simpleDim]
        congr 1
        have hconst :
            (∑ x ∈ O, signChar (eStar e₀) * ((Nat.card (stab E x) : ℂ) / (Nat.card E : ℂ))) =
              ∑ _x ∈ O, signChar (eStar e₀) * ((Nat.card (stab E y₀) : ℂ) / (Nat.card E : ℂ)) := by
          refine Finset.sum_congr rfl fun x hxO => ?_
          obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxO
          rw [stab_vadd]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        have horb : (O.card : ℂ) * (Nat.card (stab E y₀) : ℂ) = (Nat.card E : ℂ) :=
          card_orbit_mul_stab y₀
        have hE := natCard_E_ne_zero E
        calc
          (O.card : ℂ) * (signChar (eStar e₀) * ((Nat.card (stab E y₀) : ℂ) / (Nat.card E : ℂ))) =
              signChar (eStar e₀) *
                (((O.card : ℂ) * (Nat.card (stab E y₀) : ℂ)) / (Nat.card E : ℂ)) := by
            ring
          _ = signChar (eStar e₀) * ((Nat.card E : ℂ) / (Nat.card E : ℂ)) := by rw [horb]
          _ = signChar (eStar e₀) := by rw [div_self hE, mul_one]
  · rw [if_neg hvan0]
    refine Finset.sum_eq_zero fun x hxO => Finset.sum_eq_zero fun y _ => ?_
    have hst : stab E x = stab E y₀ := by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxO
      exact stab_vadd c y₀
    have hnotx : ¬ ∀ s ∈ stab E x, eStar s = 0 := by rw [hst]; exact hvan0
    have hnum : sharpMul e (projEigen eStar (basisFBar e x₀ y₀)) (basisFBar e x y) (x, y) = 0 := by
      unfold sharpMul projEigen shiftOp
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hex : ∃ a ∈ stab E y, z = a +ᵥ x
      · set a := hex.choose
        have hz : z = a +ᵥ x := hex.choose_spec.2
        have hinner :
            (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, z)) = 0 := by
          have hsimp :
              (∑ e' : E, signChar (eStar e') * basisFBar e x₀ y₀ (e' +ᵥ x, z)) =
                ∑ e' : E, signChar (eStar e') *
                  (if e' +ᵥ x = (e₀ + a) +ᵥ x then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [hz, hbasis_equiv x a e' hxO]
          rw [hsimp, sum_signChar_coset, if_neg hnotx, mul_zero]
        rw [hinner, mul_zero, zero_mul]
      · have hb : basisFBar e x y (z, y) = 0 := by
          unfold basisFBar
          rw [if_neg]
          rintro ⟨_, _, a, ha⟩
          exact hex ⟨a, (congrArg Prod.snd ha).symm, congrArg Prod.fst ha⟩
        rw [hb, mul_zero]
    rw [hnum, zero_div]

theorem part5_ideal_decomp_and_fbar_trace :
    ∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (g₁ g₂ : X × X → ℂ),
      IsFBarElement e g₁ → IsFBarEigen e eStar g₂ →
      IsFBarEigen e eStar (sharpMul e g₁ g₂) ∧
      IsFBarEigen e eStar (sharpMul e g₂ g₁) ∧
      IsFBarEigen e eStar (projEigen eStar g₁) ∧
      projEigen eStar (sharpMul e g₁ g₂) =
        sharpMul e (projEigen eStar g₁) (projEigen eStar g₂) ∧
      (∀ p, (∑ eS ∈ dualEFinset E, projEigen eS g₁ p) = g₁ p) ∧
      (g₂ ≠ 0 → eStar e = 0) ∧
      (eStar e = 0 →
        fbarTrace e eStar (sharpOne (X := X) e) = (simpleDim E X e eStar) ^ 2 ∧
        ∀ (x₀ y₀ : X), e +ᵥ x₀ = x₀ → e +ᵥ y₀ = y₀ →
          ((¬ ∃ e₀ : E, x₀ = e₀ +ᵥ y₀) ∨ (∃ a ∈ stab E y₀, eStar a ≠ 0) →
            fbarTrace e eStar (basisFBar e x₀ y₀) = 0) ∧
          (∀ e₀ : E, x₀ = e₀ +ᵥ y₀ → (∀ a ∈ stab E y₀, eStar a = 0) →
            fbarTrace e eStar (basisFBar e x₀ y₀) =
              signChar (eStar e₀) * simpleDim E X e eStar)) := by
  intro E X _ _ _ _ _ _ _ e eStar g₁ g₂ hg₁ hg₂
  refine ⟨isFBarEigen_sharpMul_left hg₁ hg₂,
    isFBarEigen_sharpMul_right hg₁ hg₂,
    isFBarEigen_projEigen eStar hg₁,
    projEigen_sharpMul hg₂,
    sum_projEigen_eq_self g₁,
    eStar_eq_zero_of_ne_zero hg₂,
    fun _ => ⟨fbarTrace_sharpOne e eStar, fun x₀ y₀ hx₀ hy₀ => ⟨?_, ?_⟩⟩⟩
  · intro hcase
    rcases hcase with hnot | ⟨a, ha, hne⟩
    · exact fbarTrace_basisFBar_eq_zero_of_not_orbit e eStar hnot
    · by_cases horb : ∃ e₀ : E, x₀ = e₀ +ᵥ y₀
      · obtain ⟨e₀, hxo⟩ := horb
        rw [fbarTrace_basisFBar_orbit e eStar hx₀ hy₀ hxo, if_neg]
        intro hall
        exact hne (hall a ha)
      · exact fbarTrace_basisFBar_eq_zero_of_not_orbit e eStar horb
  · intro e₀ hxo hvan
    rw [fbarTrace_basisFBar_orbit e eStar hx₀ hy₀ hxo, if_pos hvan]

end OMA.S_arxiv_2510_21499.Part5

end Part5Section

-- ==================== PART 6 ====================
section Part6Section

/-!
# Part 6 of `arxiv-2510.21499`: Center Characterization, Subspace Interpolation, Theorem 6.2 & §6.4(a)

This file proves the four conjuncts of `part6_center_simplicity_and_thm62` in Lusztig's paper
*Positivity for certain Weyl group representations*:
1. (§5.1–5.3, Prop. 5.2 & Thm. 5.3) `centerBasis e eStar` is a nonzero basis element of the
   1-dimensional center `z̄^e ∩ F̄^{e, e*}`.
2. (Subspace interpolation) For `M ≤ D ≤ P` in a finite `ZMod 2`-space `E`, there exists `C` with
   `C ⊓ D = M` and `C ⊔ D = P`.
3. (§6.2, Thm. 6.2) Character decomposition `∑_{e ∈ C ∩ D} ∑_{e* ∈ (C + D)^⊥} simpleChar = modTrace`.
4. (§6.4(a)) Dimension formula `∑_{e ∈ M} ∑_{e* ∈ P^⊥} simpleDim E X e e*`.
-/

namespace OMA.S_arxiv_2510_21499.Part6

open OMA.S_arxiv_2510_21499
open scoped Classical

section BasicHelpers

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; exact (ZMod.val_eq_zero z).mp h0
  · right; rw [← ZMod.natCast_zmod_val z, h1]; rfl

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

private lemma add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (e : E) :
    e + e = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  calc e + e = (1 : ZMod 2) • e + (1 : ZMod 2) • e := by simp
    _ = ((1 : ZMod 2) + 1) • e := by rw [← add_smul]
    _ = 0 := by rw [h, zero_smul]

private lemma vadd_self_zmod2 {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x : X) : e +ᵥ (e +ᵥ x) = x := by
  rw [← add_vadd, add_self_zmod2, zero_vadd]

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x : X) : stab E (e +ᵥ x) = stab E x := by
  ext a
  change a +ᵥ (e +ᵥ x) = e +ᵥ x ↔ a +ᵥ x = x
  constructor
  · intro h
    have h' : e +ᵥ (a +ᵥ (e +ᵥ x)) = e +ᵥ (e +ᵥ x) := congrArg (e +ᵥ ·) h
    rw [← add_vadd, ← add_vadd, add_comm e a, add_assoc, add_self_zmod2, add_zero,
      vadd_self_zmod2] at h'
    exact h'
  · intro h
    rw [← add_vadd, add_comm a e, add_vadd, h]

private lemma signChar_zero : signChar 0 = 1 := by
  simp [signChar]

private lemma signChar_one : signChar 1 = -1 := by
  simp [signChar]

private lemma signChar_add (a b : ZMod 2) : signChar (a + b) = signChar a * signChar b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp [signChar]
  · simp [signChar]
  · simp [signChar]
  · rw [zmod2_add_self, signChar_zero, signChar_one]; ring

private lemma mem_subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) : A ∈ subFinset E := by
  simp [subFinset]

private lemma mem_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) (ε : A →ₗ[ZMod 2] ZMod 2) : ε ∈ dualFinset A := by
  simp [dualFinset]

private lemma mem_dualEFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (eStar : E →ₗ[ZMod 2] ZMod 2) : eStar ∈ dualEFinset E := by
  simp [dualEFinset]

private lemma mem_memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) (e : E) : e ∈ memFinset M ↔ e ∈ M := by
  simp [memFinset]

private lemma mem_annFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    eStar ∈ annFinset P ↔ ∀ p ∈ P, eStar p = 0 := by
  simp [annFinset, mem_dualEFinset]

private lemma card_memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : (memFinset M).card = Nat.card M := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma natCard_submodule_pos {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) : 0 < Nat.card M := by
  have : Nonempty M := ⟨⟨0, M.zero_mem⟩⟩
  exact Nat.card_pos

private lemma natCard_submodule_ne_zero_C {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (M : Submodule (ZMod 2) E) : (Nat.card M : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (natCard_submodule_pos M))

private lemma natCard_E_ne_zero_C {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] : (Nat.card E : ℂ) ≠ 0 := by
  have : Nonempty E := ⟨0⟩
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)

private lemma mul_sum_C {ι : Type*} (s : Finset ι) (a : ℂ) (f : ι → ℂ) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, mul_add, ih, Finset.sum_insert hxs]

private lemma sum_mul_C {ι : Type*} (s : Finset ι) (f : ι → ℂ) (a : ℂ) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  rw [mul_comm, mul_sum_C]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm a (f i)

end BasicHelpers

section SubspaceDuality

private lemma exists_compl_in {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P D : Submodule (ZMod 2) E) (hDP : D ≤ P) :
    ∃ K : Submodule (ZMod 2) E, K ≤ P ∧ K ⊓ D = ⊥ ∧ K ⊔ D = P := by
  let S : Finset (Submodule (ZMod 2) E) :=
    (subFinset E).filter (fun K => K ≤ P ∧ K ⊓ D = ⊥)
  have hbot : (⊥ : Submodule (ZMod 2) E) ∈ S := by
    simp [S, mem_subFinset]
  obtain ⟨K, hKS, hKmax⟩ := Finset.exists_max_image S (fun K => (memFinset K).card) ⟨⊥, hbot⟩
  have hKP : K ≤ P := (Finset.mem_filter.mp hKS).2.1
  have hKD : K ⊓ D = ⊥ := (Finset.mem_filter.mp hKS).2.2
  refine ⟨K, hKP, hKD, ?_⟩
  apply le_antisymm (sup_le hKP hDP)
  by_contra hnotle
  have hex : ∃ v ∈ P, v ∉ K ⊔ D := by
    by_contra hall
    push Not at hall
    exact hnotle hall
  obtain ⟨v, hvP, hvnot⟩ := hex
  let K' : Submodule (ZMod 2) E := K ⊔ Submodule.span (ZMod 2) {v}
  have hK'P : K' ≤ P := sup_le hKP (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvP))
  have hK'D : K' ⊓ D = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxK', hxD⟩
    have hxK'' : x ∈ K ⊔ Submodule.span (ZMod 2) {v} := hxK'
    rw [Submodule.mem_sup] at hxK''
    obtain ⟨k, hkK, s, hsS, rfl⟩ := hxK''
    rw [Submodule.mem_span_singleton] at hsS
    obtain ⟨c, rfl⟩ := hsS
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, add_zero] at hxD ⊢
      have hk : k ∈ K ⊓ D := ⟨hkK, hxD⟩
      rw [hKD] at hk
      exact hk
    · simp only [one_smul] at hxD
      exfalso
      apply hvnot
      have hv_eq : v = k + (k + v) := by
        rw [← add_assoc, add_self_zmod2, zero_add]
      rw [hv_eq]
      exact Submodule.add_mem_sup hkK hxD
  have hK'S : K' ∈ S := Finset.mem_filter.mpr ⟨mem_subFinset K', hK'P, hK'D⟩
  have hss : memFinset K ⊂ memFinset K' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨v, (mem_memFinset K' v).mpr ?_, ?_⟩
      · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
      · intro hvK
        exact hvnot (Submodule.mem_sup_left ((mem_memFinset K v).mp hvK))
    · intro x hx
      rw [mem_memFinset] at hx ⊢
      exact Submodule.mem_sup_left hx
  have hlt := Finset.card_lt_card hss
  have hle := hKmax K' hK'S
  omega

private lemma subspace_interp {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M D P : Submodule (ZMod 2) E) (hMD : M ≤ D) (hDP : D ≤ P) :
    ∃ C : Submodule (ZMod 2) E, C ⊓ D = M ∧ C ⊔ D = P := by
  obtain ⟨K, hKP, hKD, hsup⟩ := exists_compl_in P D hDP
  refine ⟨M ⊔ K, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      rcases hx with ⟨hxMK, hxD⟩
      have hxMK' : x ∈ M ⊔ K := hxMK
      rw [Submodule.mem_sup] at hxMK'
      obtain ⟨m, hmM, k, hkK, rfl⟩ := hxMK'
      have hkD : k ∈ D := by
        have hmD : m ∈ D := hMD hmM
        have hk_eq : k = m + (m + k) := by rw [← add_assoc, add_self_zmod2, zero_add]
        rw [hk_eq]
        exact D.add_mem hmD hxD
      have hk0 : k = 0 := by
        have hk : k ∈ K ⊓ D := ⟨hkK, hkD⟩
        rw [hKD] at hk
        exact hk
      simpa [hk0] using hmM
    · exact le_inf le_sup_left hMD
  · rw [sup_assoc, hsup, sup_eq_right.mpr (le_trans hMD hDP)]

private noncomputable def decompEquiv {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {A B P : Submodule (ZMod 2) E} (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = P) :
    A × B ≃ P := by
  refine Equiv.ofBijective
    (fun p => ⟨p.1.1 + p.2.1, hsup ▸ Submodule.add_mem_sup p.1.2 p.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h
    have heq : a₁ + b₁ = a₂ + b₂ := congrArg Subtype.val h
    have hdiff : a₁ + a₂ = b₁ + b₂ := by
      have h1 : a₁ + b₁ + (a₂ + b₁) = a₂ + b₂ + (a₂ + b₁) := congrArg (· + (a₂ + b₁)) heq
      have lhs : a₁ + b₁ + (a₂ + b₁) = a₁ + a₂ := by
        calc a₁ + b₁ + (a₂ + b₁) = (a₁ + a₂) + (b₁ + b₁) := add_add_add_comm a₁ b₁ a₂ b₁
          _ = a₁ + a₂ := by rw [add_self_zmod2, add_zero]
      have rhs : a₂ + b₂ + (a₂ + b₁) = b₁ + b₂ := by
        calc a₂ + b₂ + (a₂ + b₁) = (a₂ + a₂) + (b₂ + b₁) := add_add_add_comm a₂ b₂ a₂ b₁
          _ = b₁ + b₂ := by rw [add_self_zmod2, zero_add, add_comm]
      rw [lhs, rhs] at h1
      exact h1
    have hmem : a₁ + a₂ ∈ A ⊓ B := ⟨A.add_mem ha₁ ha₂, hdiff ▸ B.add_mem hb₁ hb₂⟩
    rw [hinf, Submodule.mem_bot] at hmem
    have ha : a₁ = a₂ := by
      calc a₁ = a₁ + (a₂ + a₂) := by rw [add_self_zmod2, add_zero]
        _ = (a₁ + a₂) + a₂ := by rw [add_assoc]
        _ = a₂ := by rw [hmem, zero_add]
    have hb : b₁ = b₂ := by
      have hmem' : b₁ + b₂ = 0 := hdiff ▸ hmem
      calc b₁ = b₁ + (b₂ + b₂) := by rw [add_self_zmod2, add_zero]
        _ = (b₁ + b₂) + b₂ := by rw [add_assoc]
        _ = b₂ := by rw [hmem', zero_add]
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  · rintro ⟨x, hx⟩
    rw [← hsup, Submodule.mem_sup] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

private lemma decompEquiv_symm_add {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {A B P : Submodule (ZMod 2) E} (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = P) (x y : P) :
    (decompEquiv hinf hsup).symm (x + y) =
      (((decompEquiv hinf hsup).symm x).1 + ((decompEquiv hinf hsup).symm y).1,
       ((decompEquiv hinf hsup).symm x).2 + ((decompEquiv hinf hsup).symm y).2) := by
  apply (decompEquiv hinf hsup).injective
  rw [Equiv.apply_symm_apply]
  ext
  symm
  have hx : ((decompEquiv hinf hsup).symm x).1.1 + ((decompEquiv hinf hsup).symm x).2.1 = x.1 :=
    congrArg Subtype.val ((decompEquiv hinf hsup).apply_symm_apply x)
  have hy : ((decompEquiv hinf hsup).symm y).1.1 + ((decompEquiv hinf hsup).symm y).2.1 = y.1 :=
    congrArg Subtype.val ((decompEquiv hinf hsup).apply_symm_apply y)
  change ((decompEquiv hinf hsup).symm x).1.1 + ((decompEquiv hinf hsup).symm y).1.1 +
    (((decompEquiv hinf hsup).symm x).2.1 + ((decompEquiv hinf hsup).symm y).2.1) = x.1 + y.1
  rw [add_add_add_comm, hx, hy]

private lemma decompEquiv_symm_smul {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {A B P : Submodule (ZMod 2) E} (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = P) (r : ZMod 2) (x : P) :
    (decompEquiv hinf hsup).symm (r • x) =
      (r • ((decompEquiv hinf hsup).symm x).1, r • ((decompEquiv hinf hsup).symm x).2) := by
  apply (decompEquiv hinf hsup).injective
  rw [Equiv.apply_symm_apply]
  ext
  symm
  have hx : ((decompEquiv hinf hsup).symm x).1.1 + ((decompEquiv hinf hsup).symm x).2.1 = x.1 :=
    congrArg Subtype.val ((decompEquiv hinf hsup).apply_symm_apply x)
  change r • ((decompEquiv hinf hsup).symm x).1.1 + r • ((decompEquiv hinf hsup).symm x).2.1 =
    r • x.1
  rw [← smul_add, hx]

private lemma natCard_decomp {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {A B P : Submodule (ZMod 2) E} (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = P) :
    Nat.card P = Nat.card A * Nat.card B := by
  rw [Nat.card_congr (decompEquiv hinf hsup).symm, Nat.card_prod]

private noncomputable def dualDecompEquiv {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {A B P : Submodule (ZMod 2) E} (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = P) :
    (P →ₗ[ZMod 2] ZMod 2) ≃ (A →ₗ[ZMod 2] ZMod 2) × (B →ₗ[ZMod 2] ZMod 2) :=
  have hAP : A ≤ P := hsup ▸ le_sup_left
  have hBP : B ≤ P := hsup ▸ le_sup_right
  { toFun := fun f =>
      ({ toFun := fun a => f ⟨a.1, hAP a.2⟩
         map_add' := fun a₁ a₂ => f.map_add ⟨a₁.1, hAP a₁.2⟩ ⟨a₂.1, hAP a₂.2⟩
         map_smul' := fun r a => f.map_smul r ⟨a.1, hAP a.2⟩ },
       { toFun := fun b => f ⟨b.1, hBP b.2⟩
         map_add' := fun b₁ b₂ => f.map_add ⟨b₁.1, hBP b₁.2⟩ ⟨b₂.1, hBP b₂.2⟩
         map_smul' := fun r b => f.map_smul r ⟨b.1, hBP b.2⟩ })
    invFun := fun fg =>
      { toFun := fun x =>
          let ab := (decompEquiv hinf hsup).symm x
          fg.1 ab.1 + fg.2 ab.2
        map_add' := fun x y => by
          simp only [decompEquiv_symm_add, map_add]
          exact add_add_add_comm _ _ _ _
        map_smul' := fun r x => by
          simp only [decompEquiv_symm_smul, map_smul, RingHom.id_apply, smul_eq_mul, mul_add] }
    left_inv := fun f => by
      ext x
      have hx : x = ⟨((decompEquiv hinf hsup).symm x).1.1, hAP ((decompEquiv hinf hsup).symm x).1.2⟩ +
          ⟨((decompEquiv hinf hsup).symm x).2.1, hBP ((decompEquiv hinf hsup).symm x).2.2⟩ := by
        ext
        exact (congrArg Subtype.val ((decompEquiv hinf hsup).apply_symm_apply x)).symm
      conv_rhs => rw [hx]
      exact (f.map_add _ _).symm
    right_inv := fun ⟨f, g⟩ => by
      ext a
      · have h1 : (decompEquiv hinf hsup).symm ⟨a.1, hAP a.2⟩ = (a, 0) := by
          apply (decompEquiv hinf hsup).injective
          rw [Equiv.apply_symm_apply]
          ext
          change a.1 = a.1 + 0
          rw [add_zero]
        simp [h1]
      · have h2 : (decompEquiv hinf hsup).symm ⟨a.1, hBP a.2⟩ = (0, a) := by
          apply (decompEquiv hinf hsup).injective
          rw [Equiv.apply_symm_apply]
          ext
          change a.1 = 0 + a.1
          rw [zero_add]
        simp [h2] }

private lemma natCard_dual_eq_aux {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    ∀ n : ℕ, ∀ P : Submodule (ZMod 2) E, Nat.card P = n →
      Nat.card (P →ₗ[ZMod 2] ZMod 2) = Nat.card P := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hP
    by_cases hbot : P = ⊥
    · subst hbot
      have h1 : Nat.card (⊥ : Submodule (ZMod 2) E) = 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        exact ⟨⟨0, Submodule.zero_mem _⟩, fun x => Subtype.ext x.2⟩
      have h2 : Nat.card ((⊥ : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) = 1 := by
        have : Finite ((⊥ : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :=
          Finite.of_injective (fun f => (f : (⊥ : Submodule (ZMod 2) E) → ZMod 2))
            DFunLike.coe_injective
        let _ := Fintype.ofFinite ((⊥ : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
        rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
        refine ⟨0, fun f => ?_⟩
        ext x
        have hx : x = 0 := Subtype.ext x.2
        rw [hx, map_zero, LinearMap.zero_apply]
      rw [h1, h2]
    · have hex : ∃ v ∈ P, v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hbot
        rw [eq_bot_iff]
        exact hall
      obtain ⟨v, hvP, hv0⟩ := hex
      let S : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {v}
      have hSP : S ≤ P := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvP)
      let fS : S → ZMod 2 := fun s => if s.1 = 0 then 0 else 1
      let hS_equiv : S ≃ ZMod 2 :=
        { toFun := fS
          invFun := fun c => ⟨c • v, Submodule.smul_mem S c (Submodule.subset_span rfl)⟩
          left_inv := fun ⟨x, hx⟩ => by
            rw [Submodule.mem_span_singleton] at hx
            obtain ⟨c, rfl⟩ := hx
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · ext; simp [fS]
            · ext; simp [fS, hv0]
          right_inv := fun c => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp [fS]
            · simp [fS, hv0] }
      have hScard : Nat.card S = 2 := by
        rw [Nat.card_congr hS_equiv, Nat.card_eq_fintype_card, ZMod.card]
      have hfS_add : ∀ s₁ s₂ : S, fS (s₁ + s₂) = fS s₁ + fS s₂ := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        rw [Submodule.mem_span_singleton] at hx₁ hx₂
        obtain ⟨c₁, rfl⟩ := hx₁
        obtain ⟨c₂, rfl⟩ := hx₂
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
        · simp [fS]
        · simp [fS, hv0]
        · simp [fS, hv0]
        · change (if (1 : ZMod 2) • v + (1 : ZMod 2) • v = 0 then (0 : ZMod 2) else 1) =
            (if (1 : ZMod 2) • v = 0 then 0 else 1) + (if (1 : ZMod 2) • v = 0 then 0 else 1)
          simp [add_self_zmod2, hv0]
      have hfS_smul : ∀ (r : ZMod 2) (s : S), fS (r • s) = r * fS s := by
        intro r ⟨x, hx⟩
        rw [Submodule.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
          simp [fS, hv0]
      let hSdual_equiv : (S →ₗ[ZMod 2] ZMod 2) ≃ ZMod 2 :=
        { toFun := fun f => f ⟨v, Submodule.subset_span rfl⟩
          invFun := fun c =>
            { toFun := fun s => fS s * c
              map_add' := fun s₁ s₂ => by rw [hfS_add, add_mul]
              map_smul' := fun r s => by
                simp only [RingHom.id_apply, smul_eq_mul, hfS_smul, mul_assoc] }
          left_inv := fun f => by
            ext ⟨x, hx⟩
            rw [Submodule.mem_span_singleton] at hx
            obtain ⟨c, rfl⟩ := hx
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · have hz : (⟨(0 : ZMod 2) • v, hx⟩ : S) = 0 := by ext; simp
              change fS ⟨(0 : ZMod 2) • v, hx⟩ * f ⟨v, Submodule.subset_span rfl⟩ =
                f ⟨(0 : ZMod 2) • v, hx⟩
              rw [hz, map_zero]
              simp [fS]
            · have hv_eq : (⟨(1 : ZMod 2) • v, hx⟩ : S) = ⟨v, Submodule.subset_span rfl⟩ := by
                ext; simp
              change fS ⟨(1 : ZMod 2) • v, hx⟩ * f ⟨v, Submodule.subset_span rfl⟩ =
                f ⟨(1 : ZMod 2) • v, hx⟩
              rw [hv_eq]
              simp [fS, hv0]
          right_inv := fun c => by
            change fS ⟨v, Submodule.subset_span rfl⟩ * c = c
            simp [fS, hv0] }
      have hSdual_card : Nat.card (S →ₗ[ZMod 2] ZMod 2) = 2 := by
        rw [Nat.card_congr hSdual_equiv, Nat.card_eq_fintype_card, ZMod.card]
      obtain ⟨K, _, hKS, hsup⟩ := exists_compl_in P S hSP
      have hPcard : Nat.card P = Nat.card K * 2 := by
        rw [natCard_decomp hKS hsup, hScard]
      have hKpos : 0 < Nat.card K := natCard_submodule_pos K
      have hKlt : Nat.card K < n := by omega
      have hKdual : Nat.card (K →ₗ[ZMod 2] ZMod 2) = Nat.card K := ih (Nat.card K) hKlt K rfl
      rw [Nat.card_congr (dualDecompEquiv hKS hsup), Nat.card_prod, hKdual, hSdual_card, hPcard]

private lemma card_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) : (dualFinset P).card = Nat.card P := by
  have h1 : (dualFinset P).card = Nat.card (P →ₗ[ZMod 2] ZMod 2) := by
    have : Finite (P →ₗ[ZMod 2] ZMod 2) :=
      Finite.of_injective (fun f : P →ₗ[ZMod 2] ZMod 2 => (f : P → ZMod 2)) DFunLike.coe_injective
    let _ := Fintype.ofFinite (P →ₗ[ZMod 2] ZMod 2)
    rw [Nat.card_eq_fintype_card]
    have hEq : dualFinset P = Finset.univ := by
      ext f; simp [mem_dualFinset]
    rw [hEq, Finset.card_univ]
  rw [h1, natCard_dual_eq_aux (Nat.card P) P rfl]

private lemma natCard_top {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    Nat.card (⊤ : Submodule (ZMod 2) E) = Nat.card E := by
  exact Nat.card_congr
    { toFun := Subtype.val
      invFun := fun e => ⟨e, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma card_annFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) : (annFinset P).card * Nat.card P = Nat.card E := by
  obtain ⟨K, _, hKP, hsup⟩ := exists_compl_in (⊤ : Submodule (ZMod 2) E) P le_top
  have hEcard : Nat.card E = Nat.card K * Nat.card P := by
    rw [← natCard_top, natCard_decomp hKP hsup]
  let topEquiv : (E →ₗ[ZMod 2] ZMod 2) ≃ ((⊤ : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f =>
        { toFun := fun x => f x.1
          map_add' := fun x y => f.map_add x.1 y.1
          map_smul' := fun r x => f.map_smul r x.1 }
      invFun := fun g =>
        { toFun := fun e => g ⟨e, trivial⟩
          map_add' := fun x y => g.map_add ⟨x, trivial⟩ ⟨y, trivial⟩
          map_smul' := fun r x => g.map_smul r ⟨x, trivial⟩ }
      left_inv := fun f => by ext e; rfl
      right_inv := fun g => by ext x; rfl }
  let annEquiv : {f : E →ₗ[ZMod 2] ZMod 2 // f ∈ annFinset P} ≃ (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => (dualDecompEquiv hKP hsup (topEquiv f.1)).1
      invFun := fun g =>
        ⟨topEquiv.symm ((dualDecompEquiv hKP hsup).symm (g, 0)), by
          rw [mem_annFinset]
          intro p hp
          have h1 := (dualDecompEquiv hKP hsup).apply_symm_apply (g, 0)
          have h2 : ((dualDecompEquiv hKP hsup)
            ((dualDecompEquiv hKP hsup).symm (g, 0))).2 ⟨p, hp⟩ = 0 := by
            rw [h1]; rfl
          exact h2⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext e
        have hfP : (dualDecompEquiv hKP hsup (topEquiv f)).2 = 0 := by
          ext ⟨p, hp⟩
          exact (mem_annFinset P f).mp hf p hp
        have hpair : ((dualDecompEquiv hKP hsup (topEquiv f)).1, (0 : P →ₗ[ZMod 2] ZMod 2)) =
            dualDecompEquiv hKP hsup (topEquiv f) := Prod.ext rfl hfP.symm
        change (topEquiv.symm ((dualDecompEquiv hKP hsup).symm
          ((dualDecompEquiv hKP hsup (topEquiv f)).1, 0))) e = f e
        rw [hpair, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun g => by
        ext k
        change ((dualDecompEquiv hKP hsup) (topEquiv (topEquiv.symm
          ((dualDecompEquiv hKP hsup).symm (g, 0))))).1 k = g k
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hannCard : (annFinset P).card = Nat.card K := by
    have h1 : (annFinset P).card = Nat.card {f : E →ₗ[ZMod 2] ZMod 2 // f ∈ annFinset P} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [h1, Nat.card_congr annEquiv, natCard_dual_eq_aux (Nat.card K) K rfl]
  rw [hannCard, hEcard]

private lemma card_annFinset_C {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) :
    ((annFinset P).card : ℂ) = (Nat.card E : ℂ) / (Nat.card P : ℂ) := by
  have h := congrArg (Nat.cast (R := ℂ)) (card_annFinset P)
  push_cast at h
  have hne : (Nat.card P : ℂ) ≠ 0 := natCard_submodule_ne_zero_C P
  exact eq_div_of_mul_eq hne h

private lemma sum_signChar_memFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) (φ : M →ₗ[ZMod 2] ZMod 2) :
    (∑ e ∈ memFinset M, if h : e ∈ M then signChar (φ ⟨e, h⟩) else 0) =
      if φ = 0 then (Nat.card M : ℂ) else 0 := by
  by_cases hφ : φ = 0
  · subst hφ
    rw [if_pos rfl]
    have hsum : ∀ e ∈ memFinset M,
        (if h : e ∈ M then signChar ((0 : M →ₗ[ZMod 2] ZMod 2) ⟨e, h⟩) else 0) = 1 := by
      intro e he
      have hm : e ∈ M := (mem_memFinset M e).mp he
      rw [dif_pos hm, LinearMap.zero_apply, signChar_zero]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one, card_memFinset]
  · rw [if_neg hφ]
    have hex : ∃ m₀ : M, φ m₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ
      ext m
      exact hall m
    obtain ⟨m₀, hm₀⟩ := hex
    have hm₀1 : φ m₀ = 1 := (zmod2_eq_zero_or_one (φ m₀)).resolve_left hm₀
    set S : ℂ := ∑ e ∈ memFinset M, if h : e ∈ M then signChar (φ ⟨e, h⟩) else 0
    have hbij : S = ∑ e ∈ memFinset M,
        (if h : e + m₀.1 ∈ M then signChar (φ ⟨e + m₀.1, h⟩) else 0) := by
      apply Finset.sum_bij (fun e _ => e + m₀.1)
      · intro e he
        rw [mem_memFinset] at he ⊢
        exact M.add_mem he m₀.2
      · intro e₁ _ e₂ _ h
        have h' : e₁ + m₀.1 + m₀.1 = e₂ + m₀.1 + m₀.1 := congrArg (· + m₀.1) h
        simpa [add_assoc, add_self_zmod2] using h'
      · intro e he
        refine ⟨e + m₀.1, ?_, ?_⟩
        · rw [mem_memFinset] at he ⊢
          exact M.add_mem he m₀.2
        · simp [add_assoc, add_self_zmod2]
      · intro e _
        simp [add_assoc, add_self_zmod2]
    have hS : S = -S := by
      calc S = ∑ e ∈ memFinset M,
            (if h : e + m₀.1 ∈ M then signChar (φ ⟨e + m₀.1, h⟩) else 0) := hbij
        _ = ∑ e ∈ memFinset M,
            -(if h : e ∈ M then signChar (φ ⟨e, h⟩) else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          have hm : e ∈ M := (mem_memFinset M e).mp he
          have hm' : e + m₀.1 ∈ M := M.add_mem hm m₀.2
          rw [dif_pos hm', dif_pos hm]
          have hadd : (⟨e + m₀.1, hm'⟩ : M) = ⟨e, hm⟩ + m₀ := rfl
          rw [hadd, map_add, signChar_add, hm₀1, signChar_one, mul_neg_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := congrArg (S + ·) hS
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma exists_ann_eval_one {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) (e₀ : E) (he₀ : e₀ ∉ P) :
    ∃ ψ ∈ annFinset P, ψ e₀ = 1 := by
  let S : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {e₀}
  have hPS : P ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxP, hxS⟩
    have hxS' : x ∈ Submodule.span (ZMod 2) {e₀} := hxS
    rw [Submodule.mem_span_singleton] at hxS'
    obtain ⟨c, rfl⟩ := hxS'
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · simp only [one_smul] at hxP
      exact absurd hxP he₀
  obtain ⟨K, _, hKPS, hKsup⟩ := exists_compl_in (⊤ : Submodule (ZMod 2) E) (P ⊔ S) le_top
  have hPK : (P ⊔ K) ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxPK, hxS⟩
    have hxPK' : x ∈ P ⊔ K := hxPK
    rw [Submodule.mem_sup] at hxPK'
    obtain ⟨p, hpP, k, hkK, rfl⟩ := hxPK'
    have hkPS : k ∈ P ⊔ S := by
      have hk_eq : k = p + (p + k) := by rw [← add_assoc, add_self_zmod2, zero_add]
      rw [hk_eq]
      exact Submodule.add_mem_sup hpP hxS
    have hk0 : k = 0 := by
      have hk : k ∈ K ⊓ (P ⊔ S) := ⟨hkK, hkPS⟩
      rw [hKPS] at hk
      exact hk
    rw [hk0, add_zero] at hxS ⊢
    have hp : p ∈ P ⊓ S := ⟨hpP, hxS⟩
    rw [hPS] at hp
    exact hp
  have hPKsup : (P ⊔ K) ⊔ S = ⊤ := by
    calc (P ⊔ K) ⊔ S = K ⊔ (P ⊔ S) := by ac_rfl
      _ = ⊤ := hKsup
  have he₀_ne : e₀ ≠ 0 := fun h => he₀ (h ▸ P.zero_mem)
  let φS : S →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun s => if s.1 = 0 then 0 else 1
      map_add' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        rw [Submodule.mem_span_singleton] at hx hy
        obtain ⟨cx, rfl⟩ := hx
        obtain ⟨cy, rfl⟩ := hy
        rcases zmod2_eq_zero_or_one cx with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one cy with rfl | rfl
        · simp
        · simp [he₀_ne]
        · simp [he₀_ne]
        · change (if (1 : ZMod 2) • e₀ + (1 : ZMod 2) • e₀ = 0 then (0 : ZMod 2) else 1) =
            (if (1 : ZMod 2) • e₀ = 0 then 0 else 1) + (if (1 : ZMod 2) • e₀ = 0 then 0 else 1)
          simp [add_self_zmod2, he₀_ne]
      map_smul' := fun r ⟨x, hx⟩ => by
        rw [Submodule.mem_span_singleton] at hx
        obtain ⟨cx, rfl⟩ := hx
        rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one cx with rfl | rfl <;>
          simp [he₀_ne] }
  let gTop : (⊤ : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
    (dualDecompEquiv hPK hPKsup).symm (0, φS)
  let ψ : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun e => gTop ⟨e, trivial⟩
      map_add' := fun x y => gTop.map_add ⟨x, trivial⟩ ⟨y, trivial⟩
      map_smul' := fun r x => gTop.map_smul r ⟨x, trivial⟩ }
  refine ⟨ψ, ?_, ?_⟩
  · rw [mem_annFinset]
    intro p hp
    have h1 := (dualDecompEquiv hPK hPKsup).apply_symm_apply (0, φS)
    have h2 : (dualDecompEquiv hPK hPKsup gTop).1 ⟨p, Submodule.mem_sup_left hp⟩ = 0 := by
      rw [h1]; rfl
    exact h2
  · have h1 := (dualDecompEquiv hPK hPKsup).apply_symm_apply (0, φS)
    have h2 : (dualDecompEquiv hPK hPKsup gTop).2 ⟨e₀, Submodule.subset_span rfl⟩ =
        φS ⟨e₀, Submodule.subset_span rfl⟩ := by
      rw [h1]
    have h3 : φS ⟨e₀, Submodule.subset_span rfl⟩ = 1 := by simp [φS, he₀_ne]
    rw [← h3]
    exact h2

private lemma sum_signChar_annFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (P : Submodule (ZMod 2) E) (e₀ : E) :
    (∑ eStar ∈ annFinset P, signChar (eStar e₀)) =
      if e₀ ∈ P then ((annFinset P).card : ℂ) else 0 := by
  by_cases he₀ : e₀ ∈ P
  · rw [if_pos he₀]
    have h1 : ∀ eStar ∈ annFinset P, signChar (eStar e₀) = 1 := by
      intro eStar heStar
      rw [(mem_annFinset P eStar).mp heStar e₀ he₀, signChar_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [if_neg he₀]
    obtain ⟨ψ, hψ, hψ1⟩ := exists_ann_eval_one P e₀ he₀
    set S : ℂ := ∑ eStar ∈ annFinset P, signChar (eStar e₀)
    have hbij : S = ∑ eStar ∈ annFinset P, signChar ((eStar + ψ) e₀) := by
      apply Finset.sum_bij (fun f _ => f + ψ)
      · intro f hf
        rw [mem_annFinset] at hf ⊢
        intro p hp
        simp [hf p hp, (mem_annFinset P ψ).mp hψ p hp]
      · intro f₁ _ f₂ _ h
        ext x
        have hx := congrArg (fun g : E →ₗ[ZMod 2] ZMod 2 => g x + ψ x) h
        simpa [add_assoc, zmod2_add_self] using hx
      · intro f hf
        refine ⟨f + ψ, ?_, ?_⟩
        · rw [mem_annFinset] at hf ⊢
          intro p hp
          simp [hf p hp, (mem_annFinset P ψ).mp hψ p hp]
        · ext x
          simp [add_assoc, zmod2_add_self]
      · intro f _
        simp [add_assoc, zmod2_add_self]
    have hS : S = -S := by
      calc S = ∑ eStar ∈ annFinset P, signChar ((eStar + ψ) e₀) := hbij
        _ = ∑ eStar ∈ annFinset P, -signChar (eStar e₀) := by
          apply Finset.sum_congr rfl
          intro f _
          rw [LinearMap.add_apply, signChar_add, hψ1, signChar_one, mul_neg_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := congrArg (S + ·) hS
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma card_orbit {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [Fintype X] [DecidableEq X] [AddAction E X] (x : X) :
    ((Finset.univ.filter (fun y : X => ∃ e : E, y = e +ᵥ x)).card : ℂ) *
      (Nat.card (stab E x) : ℂ) = (Nat.card E : ℂ) := by
  have hnat : (Finset.univ.filter (fun y : X => ∃ e : E, y = e +ᵥ x)).card *
      Nat.card (stab E x) = Nat.card E := by
    rw [Nat.card_eq_fintype_card (α := E), ← Finset.card_univ (α := E), ← card_memFinset]
    have hpart : (Finset.univ : Finset E).card =
        ∑ y ∈ Finset.univ.filter (fun y : X => ∃ e : E, y = e +ᵥ x),
          ((Finset.univ : Finset E).filter (fun e => e +ᵥ x = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨e +ᵥ x, ⟨e, rfl⟩, rfl⟩
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rw [Finset.mem_filter] at he₁ he₂
        exact hne (he₁.2.symm.trans he₂.2)
    rw [hpart]
    have hfib : ∀ y ∈ Finset.univ.filter (fun y : X => ∃ e : E, y = e +ᵥ x),
        ((Finset.univ : Finset E).filter (fun e => e +ᵥ x = y)).card = (memFinset (stab E x)).card := by
      intro y hy
      obtain ⟨e₀, rfl⟩ := (Finset.mem_filter.mp hy).2
      apply Finset.card_bij (fun e _ => e + e₀)
      · intro e he
        rw [Finset.mem_filter] at he
        rw [mem_memFinset]
        change (e + e₀) +ᵥ x = x
        rw [add_vadd, ← he.2, vadd_self_zmod2]
      · intro e₁ _ e₂ _ h
        have h' := congrArg (· + e₀) h
        simpa [add_assoc, add_self_zmod2] using h'
      · intro a ha
        rw [mem_memFinset] at ha
        refine ⟨a + e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [add_comm a e₀, add_vadd]
          have ha' : a +ᵥ x = x := ha
          rw [ha']
        · simp [add_assoc, add_self_zmod2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hC := congrArg (Nat.cast (R := ℂ)) hnat
  push_cast at hC
  exact hC

private lemma card_tripleStab {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (B C D : Submodule (ZMod 2) E) :
    (Nat.card (tripleStab B C D) : ℂ) * (Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) =
      (Nat.card B : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) := by
  let T : Finset (B × C × D) := Finset.univ
  let S : Finset (B ⊔ C ⊔ D : Submodule (ZMod 2) E) := Finset.univ
  let φ : B × C × D → (B ⊔ C ⊔ D : Submodule (ZMod 2) E) :=
    fun t => ⟨t.1.1 + t.2.1.1 + t.2.2.1,
      Submodule.add_mem_sup (Submodule.add_mem_sup t.1.2 t.2.1.2) t.2.2.2⟩
  have hpart : T.card = ∑ y ∈ S, (T.filter (fun t => φ t = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp [T, S]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂
      exact hne (ht₁.2.symm.trans ht₂.2)
  have hfib : ∀ y ∈ S, (T.filter (fun t => φ t = y)).card = (T.filter (fun t => φ t = 0)).card := by
    intro y _
    have hsurj : ∃ t₀ : B × C × D, φ t₀ = y := by
      have hy := y.2
      rw [Submodule.mem_sup] at hy
      obtain ⟨bc, hbc, d, hd, hEq⟩ := hy
      rw [Submodule.mem_sup] at hbc
      obtain ⟨b, hb, c, hc, rfl⟩ := hbc
      exact ⟨(⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩), Subtype.ext hEq⟩
    obtain ⟨t₀, ht₀⟩ := hsurj
    apply Finset.card_bij (fun t _ => (t.1 + t₀.1, t.2.1 + t₀.2.1, t.2.2 + t₀.2.2))
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      ext
      have h1 : t.1.1 + t.2.1.1 + t.2.2.1 = y.1 := congrArg Subtype.val ht.2
      have h2 : t₀.1.1 + t₀.2.1.1 + t₀.2.2.1 = y.1 := congrArg Subtype.val ht₀
      change (t.1.1 + t₀.1.1) + (t.2.1.1 + t₀.2.1.1) + (t.2.2.1 + t₀.2.2.1) = 0
      calc (t.1.1 + t₀.1.1) + (t.2.1.1 + t₀.2.1.1) + (t.2.2.1 + t₀.2.2.1)
          = ((t.1.1 + t.2.1.1) + (t₀.1.1 + t₀.2.1.1)) + (t.2.2.1 + t₀.2.2.1) := by
            rw [add_add_add_comm t.1.1 t₀.1.1 t.2.1.1 t₀.2.1.1]
        _ = (t.1.1 + t.2.1.1 + t.2.2.1) + (t₀.1.1 + t₀.2.1.1 + t₀.2.2.1) :=
            add_add_add_comm (t.1.1 + t.2.1.1) (t₀.1.1 + t₀.2.1.1) t.2.2.1 t₀.2.2.1
        _ = y.1 + y.1 := by rw [h1, h2]
        _ = 0 := add_self_zmod2 y.1
    · intro t₁ _ t₂ _ h
      have h1 : t₁.1 + t₀.1 = t₂.1 + t₀.1 := congrArg Prod.fst h
      have h2 : t₁.2.1 + t₀.2.1 = t₂.2.1 + t₀.2.1 := congrArg (fun p => p.2.1) h
      have h3 : t₁.2.2 + t₀.2.2 = t₂.2.2 + t₀.2.2 := congrArg (fun p => p.2.2) h
      have e1 : t₁.1 = t₂.1 := by
        ext; have := congrArg (fun u : B => u.1 + t₀.1.1) h1
        simpa [add_assoc, add_self_zmod2] using this
      have e2 : t₁.2.1 = t₂.2.1 := by
        ext; have := congrArg (fun u : C => u.1 + t₀.2.1.1) h2
        simpa [add_assoc, add_self_zmod2] using this
      have e3 : t₁.2.2 = t₂.2.2 := by
        ext; have := congrArg (fun u : D => u.1 + t₀.2.2.1) h3
        simpa [add_assoc, add_self_zmod2] using this
      exact Prod.ext e1 (Prod.ext e2 e3)
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨(t.1 + t₀.1, t.2.1 + t₀.2.1, t.2.2 + t₀.2.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext
        have h1 : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := congrArg Subtype.val ht.2
        have h2 : t₀.1.1 + t₀.2.1.1 + t₀.2.2.1 = y.1 := congrArg Subtype.val ht₀
        change (t.1.1 + t₀.1.1) + (t.2.1.1 + t₀.2.1.1) + (t.2.2.1 + t₀.2.2.1) = y.1
        calc (t.1.1 + t₀.1.1) + (t.2.1.1 + t₀.2.1.1) + (t.2.2.1 + t₀.2.2.1)
            = ((t.1.1 + t.2.1.1) + (t₀.1.1 + t₀.2.1.1)) + (t.2.2.1 + t₀.2.2.1) := by
              rw [add_add_add_comm t.1.1 t₀.1.1 t.2.1.1 t₀.2.1.1]
          _ = (t.1.1 + t.2.1.1 + t.2.2.1) + (t₀.1.1 + t₀.2.1.1 + t₀.2.2.1) :=
              add_add_add_comm (t.1.1 + t.2.1.1) (t₀.1.1 + t₀.2.1.1) t.2.2.1 t₀.2.2.1
          _ = 0 + y.1 := by rw [h1, h2]
          _ = y.1 := zero_add y.1
      · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          (ext; simp [add_assoc, add_self_zmod2])
  have hker : (T.filter (fun t => φ t = 0)).card = Nat.card (tripleStab B C D) := by
    rw [Nat.card_eq_fintype_card]
    let e : {t : B × C × D // t ∈ T.filter (fun t => φ t = 0)} ≃ tripleStab B C D :=
      { toFun := fun ⟨t, ht⟩ =>
          ⟨(t.1.1, t.2.1.1, t.2.2.1),
            ⟨t.1.2, t.2.1.2, t.2.2.2, congrArg Subtype.val (Finset.mem_filter.mp ht).2⟩⟩
        invFun := fun ⟨⟨b, c, d⟩, hb, hc, hd, hsum⟩ =>
          ⟨(⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hsum⟩⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _⟩, _, _, _, _⟩ => rfl }
    rw [← Fintype.card_coe]
    exact Fintype.card_congr e
  have hnat : Nat.card (tripleStab B C D) * Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) =
      Nat.card B * Nat.card C * Nat.card D := by
    rw [← hker]
    have hS : Nat.card (B ⊔ C ⊔ D : Submodule (ZMod 2) E) = S.card := by
      rw [Nat.card_eq_fintype_card, Finset.card_univ]
    have hT : T.card = Nat.card B * Nat.card C * Nat.card D := by
      simp only [T, Finset.card_univ, Fintype.card_prod, Nat.card_eq_fintype_card, mul_assoc]
    rw [hS, ← hT, hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hC := congrArg (Nat.cast (R := ℂ)) hnat
  push_cast at hC
  exact hC

private lemma natCard_tripleStab_ne_zero_C {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (B C D : Submodule (ZMod 2) E) : (Nat.card (tripleStab B C D) : ℂ) ≠ 0 := by
  have h := card_tripleStab B C D
  intro h0
  rw [h0, zero_mul] at h
  have hne : (Nat.card B : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (natCard_submodule_ne_zero_C B) (natCard_submodule_ne_zero_C C))
      (natCard_submodule_ne_zero_C D)
  exact hne h.symm

end SubspaceDuality

section Conjunct1Center

private lemma eStar_eq_of_vadd_eq {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    {eStar : E →ₗ[ZMod 2] ZMod 2} {x : X} (hvan : ∀ a ∈ stab E x, eStar a = 0)
    {e₁ e₂ : E} (h : e₁ +ᵥ x = e₂ +ᵥ x) : eStar e₁ = eStar e₂ := by
  have hmem : e₁ + e₂ ∈ stab E x := by
    change (e₁ + e₂) +ᵥ x = x
    rw [add_vadd, ← h, vadd_self_zmod2]
  have h0 : eStar (e₁ + e₂) = 0 := hvan _ hmem
  rw [map_add] at h0
  calc eStar e₁ = eStar e₁ + (eStar e₂ + eStar e₂) := by rw [zmod2_add_self, add_zero]
    _ = (eStar e₁ + eStar e₂) + eStar e₂ := by rw [add_assoc]
    _ = eStar e₂ := by rw [h0, zero_add]

private lemma centerBasis_apply_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (x : X) (e₀ : E) :
    centerBasis (X := X) e eStar (x, e₀ +ᵥ x) =
      if e ∈ stab E x ∧ (∀ a ∈ stab E x, eStar a = 0) then
        signChar (eStar e₀) * (Nat.card (stab E x) : ℂ)
      else 0 := by
  unfold centerBasis
  by_cases hcond : e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0
  · rw [if_pos hcond, if_pos hcond]
    have hex : ∃ e₁ : E, e₀ +ᵥ x = e₁ +ᵥ x := ⟨e₀, rfl⟩
    rw [dif_pos hex]
    have heq : eStar hex.choose = eStar e₀ :=
      eStar_eq_of_vadd_eq hcond.2 hex.choose_spec.symm
    rw [heq]
  · rw [if_neg hcond, if_neg hcond]

private lemma centerBasis_symm {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (x y : X) :
    centerBasis (X := X) e eStar (x, y) = centerBasis (X := X) e eStar (y, x) := by
  by_cases h : ∃ e₀ : E, y = e₀ +ᵥ x
  · obtain ⟨e₀, rfl⟩ := h
    rw [centerBasis_apply_vadd]
    have h2 := centerBasis_apply_vadd (X := X) e eStar (e₀ +ᵥ x) e₀
    rw [vadd_self_zmod2, stab_vadd] at h2
    exact h2.symm
  · have h' : ¬ ∃ e₀ : E, x = e₀ +ᵥ y := by
      rintro ⟨e₀, rfl⟩
      exact h ⟨e₀, (vadd_self_zmod2 e₀ y).symm⟩
    unfold centerBasis
    simp [h, h']

private lemma isFBarElement_centerBasis {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    IsFBarElement e (centerBasis (X := X) e eStar) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rcases hxy with hx | hy
    · unfold centerBasis
      have hnot : ¬ (e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0) := fun h => hx h.1
      rw [if_neg hnot]
    · rw [centerBasis_symm]
      unfold centerBasis
      have hnot : ¬ (e ∈ stab E y ∧ ∀ a ∈ stab E y, eStar a = 0) := fun h => hy h.1
      rw [if_neg hnot]
  · intro e' x y
    by_cases h : ∃ e₀ : E, y = e₀ +ᵥ x
    · obtain ⟨e₀, rfl⟩ := h
      have hv : e' +ᵥ (e₀ +ᵥ x) = e₀ +ᵥ (e' +ᵥ x) := by
        rw [← add_vadd, add_comm e' e₀, add_vadd]
      rw [hv, centerBasis_apply_vadd, centerBasis_apply_vadd, stab_vadd]
    · have h' : ¬ ∃ e₀ : E, e' +ᵥ y = e₀ +ᵥ (e' +ᵥ x) := by
        rintro ⟨e₀, heq⟩
        apply h
        refine ⟨e₀, ?_⟩
        have h1 : e' +ᵥ (e' +ᵥ y) = e' +ᵥ (e₀ +ᵥ (e' +ᵥ x)) := congrArg (e' +ᵥ ·) heq
        rw [vadd_self_zmod2, ← add_vadd, ← add_vadd, add_comm e' e₀, add_assoc,
          add_self_zmod2, add_zero] at h1
        exact h1
      unfold centerBasis
      simp [h, h']

private lemma sum_orbit_mul_stab_eq_sum_E {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (x : X) (φ : X → ℂ) :
    (∑ y ∈ Finset.univ.filter (fun y : X => ∃ e₀ : E, y = e₀ +ᵥ x),
      φ y * (Nat.card (stab E x) : ℂ)) =
      ∑ e' : E, φ (e' +ᵥ x) := by
  have hpart : (∑ e' : E, φ (e' +ᵥ x)) =
      ∑ y ∈ Finset.univ.filter (fun y : X => ∃ e₀ : E, y = e₀ +ᵥ x),
        ∑ e' ∈ Finset.univ.filter (fun e' : E => e' +ᵥ x = y), φ (e' +ᵥ x) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext e'
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨e' +ᵥ x, ⟨e', rfl⟩, rfl⟩
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e' he₁ he₂
      rw [Finset.mem_filter] at he₁ he₂
      exact hne (he₁.2.symm.trans he₂.2)
  rw [hpart]
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨e₀, rfl⟩ := (Finset.mem_filter.mp hy).2
  have hconst : ∀ e' ∈ Finset.univ.filter (fun e' : E => e' +ᵥ x = e₀ +ᵥ x),
      φ (e' +ᵥ x) = φ (e₀ +ᵥ x) := fun e' he' => by rw [(Finset.mem_filter.mp he').2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  rw [← card_memFinset]
  apply Finset.card_bij (fun a _ => a + e₀)
  · intro a ha
    rw [mem_memFinset] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [add_comm a e₀, add_vadd]
    have ha' : a +ᵥ x = x := ha
    rw [ha']
  · intro a₁ _ a₂ _ h
    have h' := congrArg (· + e₀) h
    simpa [add_assoc, add_self_zmod2] using h'
  · intro e' he'
    rw [Finset.mem_filter] at he'
    refine ⟨e' + e₀, ?_, by simp [add_assoc, add_self_zmod2]⟩
    rw [mem_memFinset]
    change (e' + e₀) +ᵥ x = x
    rw [add_vadd, ← he'.2, vadd_self_zmod2]

private lemma sum_signChar_shift_eq_zero_of_not_ann {E X : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddAction E X]
    {eStar : E →ₗ[ZMod 2] ZMod 2} {g : X × X → ℂ} {x z : X}
    (hinv : ∀ (e' : E) (u v : X), g (e' +ᵥ u, e' +ᵥ v) = g (u, v))
    (hnot : (¬ ∀ a ∈ stab E x, eStar a = 0) ∨ (¬ ∀ a ∈ stab E z, eStar a = 0)) :
    (∑ e' : E, signChar (eStar e') * g (e' +ᵥ x, z)) = 0 := by
  set S : ℂ := ∑ e' : E, signChar (eStar e') * g (e' +ᵥ x, z)
  have hflip : ∀ a : E, eStar a = 1 → (∀ e' : E, g ((e' + a) +ᵥ x, z) = g (e' +ᵥ x, z)) →
      S = 0 := by
    intro a ha hg
    have hbij : S = ∑ e' : E, signChar (eStar (e' + a)) * g ((e' + a) +ᵥ x, z) := by
      apply Finset.sum_bij (fun e' _ => e' + a)
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ _ e₂ _ h
        have h' := congrArg (· + a) h
        simpa [add_assoc, add_self_zmod2] using h'
      · intro e' _
        exact ⟨e' + a, Finset.mem_univ _, by simp [add_assoc, add_self_zmod2]⟩
      · intro e' _
        simp [add_assoc, add_self_zmod2]
    have hS : S = -S := by
      calc S = ∑ e' : E, signChar (eStar (e' + a)) * g ((e' + a) +ᵥ x, z) := hbij
        _ = ∑ e' : E, -(signChar (eStar e') * g (e' +ᵥ x, z)) := by
          apply Finset.sum_congr rfl
          intro e' _
          rw [map_add, signChar_add, ha, signChar_one, hg e']
          ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℂ) * S = 0 := by
      calc (2 : ℂ) * S = S + S := by ring
        _ = S + (-S) := congrArg (S + ·) hS
        _ = 0 := by ring
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rcases hnot with hnx | hnz
  · push Not at hnx
    obtain ⟨a, ha, ha0⟩ := hnx
    have ha1 : eStar a = 1 := (zmod2_eq_zero_or_one (eStar a)).resolve_left ha0
    apply hflip a ha1
    intro e'
    have hax : a +ᵥ x = x := ha
    rw [add_vadd, hax]
  · push Not at hnz
    obtain ⟨a, ha, ha0⟩ := hnz
    have ha1 : eStar a = 1 := (zmod2_eq_zero_or_one (eStar a)).resolve_left ha0
    apply hflip a ha1
    intro e'
    have haz : a +ᵥ z = z := ha
    calc g ((e' + a) +ᵥ x, z) = g (a +ᵥ (e' +ᵥ x), a +ᵥ z) := by
          rw [add_comm e' a, add_vadd, haz]
      _ = g (e' +ᵥ x, z) := hinv a (e' +ᵥ x) z

private lemma isFBarCenter_centerBasis {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    IsFBarCenter e (centerBasis (X := X) e eStar) := by
  refine ⟨isFBarElement_centerBasis e eStar, ?_⟩
  intro g hg
  funext ⟨x, z⟩
  have hL : sharpMul e (centerBasis (X := X) e eStar) g (x, z) =
      if e ∈ stab E x ∧ (∀ a ∈ stab E x, eStar a = 0) then
        ∑ e' : E, signChar (eStar e') * g (e' +ᵥ x, z)
      else 0 := by
    unfold sharpMul
    by_cases hcond : e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0
    · rw [if_pos hcond]
      have hsub : Finset.univ.filter (fun y : X => ∃ e₀ : E, y = e₀ +ᵥ x) ⊆
          Finset.univ.filter (fun y : X => e +ᵥ y = y) := by
        intro y hy
        obtain ⟨e₀, rfl⟩ := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hx : e ∈ stab E (e₀ +ᵥ x) := by rw [stab_vadd]; exact hcond.1
        exact hx
      rw [← Finset.sum_subset hsub]
      · have hterm : ∀ y ∈ Finset.univ.filter (fun y : X => ∃ e₀ : E, y = e₀ +ᵥ x),
            centerBasis (X := X) e eStar (x, y) * g (y, z) =
              (if h : ∃ e₀ : E, y = e₀ +ᵥ x then signChar (eStar h.choose) * g (y, z) else 0) *
                (Nat.card (stab E x) : ℂ) := by
          intro y hy
          have hex : ∃ e₀ : E, y = e₀ +ᵥ x := (Finset.mem_filter.mp hy).2
          unfold centerBasis
          rw [if_pos hcond, dif_pos hex, dif_pos hex]
          ring
        rw [Finset.sum_congr rfl hterm, sum_orbit_mul_stab_eq_sum_E]
        apply Finset.sum_congr rfl
        intro e' _
        have hex : ∃ e₀ : E, e' +ᵥ x = e₀ +ᵥ x := ⟨e', rfl⟩
        rw [dif_pos hex, eStar_eq_of_vadd_eq hcond.2 hex.choose_spec.symm]
      · intro y _ hnot
        have hno : ¬ ∃ e₀ : E, y = e₀ +ᵥ x := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        unfold centerBasis
        simp [hno]
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro y _
      unfold centerBasis
      rw [if_neg hcond, zero_mul]
  have hR : sharpMul e g (centerBasis (X := X) e eStar) (x, z) =
      if e ∈ stab E z ∧ (∀ a ∈ stab E z, eStar a = 0) then
        ∑ e' : E, signChar (eStar e') * g (e' +ᵥ x, z)
      else 0 := by
    unfold sharpMul
    by_cases hcond : e ∈ stab E z ∧ ∀ a ∈ stab E z, eStar a = 0
    · rw [if_pos hcond]
      have hsub : Finset.univ.filter (fun y : X => ∃ e₀ : E, y = e₀ +ᵥ z) ⊆
          Finset.univ.filter (fun y : X => e +ᵥ y = y) := by
        intro y hy
        obtain ⟨e₀, rfl⟩ := (Finset.mem_filter.mp hy).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hz : e ∈ stab E (e₀ +ᵥ z) := by rw [stab_vadd]; exact hcond.1
        exact hz
      rw [← Finset.sum_subset hsub]
      · have hterm : ∀ y ∈ Finset.univ.filter (fun y : X => ∃ e₀ : E, y = e₀ +ᵥ z),
            g (x, y) * centerBasis (X := X) e eStar (y, z) =
              (if h : ∃ e₀ : E, y = e₀ +ᵥ z then signChar (eStar h.choose) * g (x, y) else 0) *
                (Nat.card (stab E z) : ℂ) := by
          intro y hy
          have hex : ∃ e₀ : E, y = e₀ +ᵥ z := (Finset.mem_filter.mp hy).2
          rw [centerBasis_symm]
          unfold centerBasis
          rw [if_pos hcond, dif_pos hex, dif_pos hex]
          ring
        rw [Finset.sum_congr rfl hterm, sum_orbit_mul_stab_eq_sum_E]
        apply Finset.sum_congr rfl
        intro e' _
        have hex : ∃ e₀ : E, e' +ᵥ z = e₀ +ᵥ z := ⟨e', rfl⟩
        rw [dif_pos hex, eStar_eq_of_vadd_eq hcond.2 hex.choose_spec.symm]
        have hg' : g (x, e' +ᵥ z) = g (e' +ᵥ x, z) := by
          calc g (x, e' +ᵥ z) = g (e' +ᵥ x, e' +ᵥ (e' +ᵥ z)) := (hg.2 e' x (e' +ᵥ z)).symm
            _ = g (e' +ᵥ x, z) := by rw [vadd_self_zmod2]
        rw [hg']
      · intro y _ hnot
        have hno : ¬ ∃ e₀ : E, y = e₀ +ᵥ z := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [centerBasis_symm]
        unfold centerBasis
        simp [hno]
    · rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro y _
      rw [centerBasis_symm]
      unfold centerBasis
      rw [if_neg hcond, mul_zero]
  rw [hL, hR]
  by_cases hx : e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0 <;>
    by_cases hz : e ∈ stab E z ∧ ∀ a ∈ stab E z, eStar a = 0
  · rw [if_pos hx, if_pos hz]
  · rw [if_pos hx, if_neg hz]
    by_cases hez : e ∈ stab E z
    · have hnot : ¬ ∀ a ∈ stab E z, eStar a = 0 := fun h => hz ⟨hez, h⟩
      exact sum_signChar_shift_eq_zero_of_not_ann hg.2 (Or.inr hnot)
    · apply Finset.sum_eq_zero
      intro e' _
      rw [hg.1 (e' +ᵥ x) z (Or.inr hez), mul_zero]
  · rw [if_neg hx, if_pos hz]
    symm
    by_cases hex : e ∈ stab E x
    · have hnot : ¬ ∀ a ∈ stab E x, eStar a = 0 := fun h => hx ⟨hex, h⟩
      exact sum_signChar_shift_eq_zero_of_not_ann hg.2 (Or.inl hnot)
    · apply Finset.sum_eq_zero
      intro e' _
      have hex' : e +ᵥ (e' +ᵥ x) ≠ e' +ᵥ x := by
        intro h
        have hmem : e ∈ stab E (e' +ᵥ x) := h
        rw [stab_vadd] at hmem
        exact hex hmem
      rw [hg.1 (e' +ᵥ x) z (Or.inl hex'), mul_zero]
  · rw [if_neg hx, if_neg hz]

private lemma isFBarEigen_centerBasis {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) :
    IsFBarEigen e eStar (centerBasis (X := X) e eStar) := by
  refine ⟨isFBarElement_centerBasis e eStar, ?_⟩
  intro e'
  funext ⟨x, y⟩
  change centerBasis (X := X) e eStar (e' +ᵥ x, y) =
    signChar (eStar e') * centerBasis (X := X) e eStar (x, y)
  by_cases h : ∃ e₀ : E, y = e₀ +ᵥ x
  · obtain ⟨e₀, rfl⟩ := h
    have hy : e₀ +ᵥ x = (e₀ + e') +ᵥ (e' +ᵥ x) := by
      rw [add_vadd, vadd_self_zmod2]
    have hL := centerBasis_apply_vadd (X := X) e eStar (e' +ᵥ x) (e₀ + e')
    rw [← hy, stab_vadd] at hL
    rw [hL, centerBasis_apply_vadd]
    split_ifs
    · rw [map_add, signChar_add]; ring
    · ring
  · have h' : ¬ ∃ e₀ : E, y = e₀ +ᵥ (e' +ᵥ x) := by
      rintro ⟨e₀, rfl⟩
      exact h ⟨e₀ + e', (add_vadd e₀ e' x).symm⟩
    unfold centerBasis
    simp [h, h']

private lemma isFBarElement_basisFBar {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddAction E X] (e : E) (x₀ y₀ : X) :
    IsFBarElement e (basisFBar e x₀ y₀) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    unfold basisFBar
    rw [if_neg]
    rintro ⟨hx₀, hy₀, e', heq⟩
    have hx : x = e' +ᵥ x₀ := congrArg Prod.fst heq
    have hy : y = e' +ᵥ y₀ := congrArg Prod.snd heq
    rcases hxy with h | h
    · apply h
      have : e ∈ stab E (e' +ᵥ x₀) := by rw [stab_vadd]; exact hx₀
      rw [hx]; exact this
    · apply h
      have : e ∈ stab E (e' +ᵥ y₀) := by rw [stab_vadd]; exact hy₀
      rw [hy]; exact this
  · intro e' x y
    unfold basisFBar
    have hiff : (∃ e₁ : E, (e' +ᵥ x, e' +ᵥ y) = (e₁ +ᵥ x₀, e₁ +ᵥ y₀)) ↔
        (∃ e₁ : E, (x, y) = (e₁ +ᵥ x₀, e₁ +ᵥ y₀)) := by
      constructor
      · rintro ⟨e₁, heq⟩
        refine ⟨e' + e₁, Prod.ext ?_ ?_⟩
        · have h1 := congrArg (fun p : X × X => e' +ᵥ p.1) heq
          simpa [vadd_self_zmod2, add_vadd] using h1
        · have h2 := congrArg (fun p : X × X => e' +ᵥ p.2) heq
          simpa [vadd_self_zmod2, add_vadd] using h2
      · rintro ⟨e₁, heq⟩
        refine ⟨e' + e₁, Prod.ext ?_ ?_⟩
        · have h1 := congrArg (fun p : X × X => e' +ᵥ p.1) heq
          simpa [add_vadd] using h1
        · have h2 := congrArg (fun p : X × X => e' +ᵥ p.2) heq
          simpa [add_vadd] using h2
    by_cases hcond : e +ᵥ x₀ = x₀ ∧ e +ᵥ y₀ = y₀ ∧ ∃ e₁ : E, (x, y) = (e₁ +ᵥ x₀, e₁ +ᵥ y₀)
    · rw [if_pos ⟨hcond.1, hcond.2.1, hiff.mpr hcond.2.2⟩, if_pos hcond]
    · rw [if_neg (fun h => hcond ⟨h.1, h.2.1, hiff.mp h.2.2⟩), if_neg hcond]

private lemma card_suborbit {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [Fintype X] [DecidableEq X] [AddAction E X] (x y : X) :
    ((Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x)).card : ℂ) *
      (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ) =
      (Nat.card (stab E y) : ℂ) := by
  have hnat : (Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x)).card *
      Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) = Nat.card (stab E y) := by
    rw [← card_memFinset (stab E y), ← card_memFinset (stab E x ⊓ stab E y)]
    have hpart : (memFinset (stab E y)).card =
        ∑ u ∈ Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x),
          ((memFinset (stab E y)).filter (fun e' => e' +ᵥ x = u)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext e'
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_memFinset]
        constructor
        · intro he'
          exact ⟨e' +ᵥ x, ⟨e', he', rfl⟩, he', rfl⟩
        · rintro ⟨_, _, he', _⟩
          exact he'
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e' h₁ h₂
        rw [Finset.mem_filter] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    rw [hpart]
    have hfib : ∀ u ∈ Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x),
        ((memFinset (stab E y)).filter (fun e' => e' +ᵥ x = u)).card =
          (memFinset (stab E x ⊓ stab E y)).card := by
      intro u hu
      obtain ⟨e₀, he₀, rfl⟩ := (Finset.mem_filter.mp hu).2
      apply Finset.card_bij (fun e' _ => e' + e₀)
      · intro e' he'
        rw [Finset.mem_filter, mem_memFinset] at he'
        rw [mem_memFinset]
        refine ⟨?_, (stab E y).add_mem he'.1 he₀⟩
        change (e' + e₀) +ᵥ x = x
        rw [add_vadd, ← he'.2, vadd_self_zmod2]
      · intro e₁ _ e₂ _ h
        have h' := congrArg (· + e₀) h
        simpa [add_assoc, add_self_zmod2] using h'
      · intro a ha
        rw [mem_memFinset] at ha
        refine ⟨a + e₀, Finset.mem_filter.mpr ⟨(mem_memFinset _ _).mpr ((stab E y).add_mem ha.2 he₀), ?_⟩,
          by simp [add_assoc, add_self_zmod2]⟩
        rw [add_comm a e₀, add_vadd]
        have hax : a +ᵥ x = x := ha.1
        rw [hax]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hC := congrArg (Nat.cast (R := ℂ)) hnat
  push_cast at hC
  exact hC

private lemma part6_conjunct1 {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (f : X × X → ℂ)
    (hx₀ : ∃ x : X, e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0) :
    IsFBarCenter e (centerBasis (X := X) e eStar) ∧
    IsFBarEigen e eStar (centerBasis (X := X) e eStar) ∧
    centerBasis (X := X) e eStar ≠ 0 ∧
    (IsFBarCenter e f → IsFBarEigen e eStar f →
      ∃ c : ℂ, f = c • centerBasis (X := X) e eStar) := by
  refine ⟨isFBarCenter_centerBasis e eStar, isFBarEigen_centerBasis e eStar, ?_, ?_⟩
  · obtain ⟨x₀, he₀, hvan₀⟩ := hx₀
    intro h0
    have hval := congrFun h0 (x₀, x₀)
    have hcb : centerBasis (X := X) e eStar (x₀, x₀) = (Nat.card (stab E x₀) : ℂ) := by
      have h1 := centerBasis_apply_vadd (X := X) e eStar x₀ 0
      rw [zero_vadd, if_pos ⟨he₀, hvan₀⟩, map_zero, signChar_zero, one_mul] at h1
      exact h1
    rw [hcb] at hval
    exact natCard_submodule_ne_zero_C (stab E x₀) hval
  · intro hfC hfE
    obtain ⟨x₀, he₀, hvan₀⟩ := hx₀
    have hf_off_orbit : ∀ x y : X, (¬ ∃ e₀ : E, y = e₀ +ᵥ x) → f (x, y) = 0 := by
      intro x y hno
      by_cases hex : e +ᵥ x = x
      · have hcomm := congrFun (hfC.2 (basisFBar e x x) (isFBarElement_basisFBar e x x)) (x, y)
        have hLHS : sharpMul e f (basisFBar e x x) (x, y) = 0 := by
          unfold sharpMul
          apply Finset.sum_eq_zero
          intro u _
          have hbf : basisFBar e x x (u, y) = 0 := by
            unfold basisFBar
            rw [if_neg]
            rintro ⟨_, _, e', heq⟩
            have hy : y = e' +ᵥ x := congrArg Prod.snd heq
            exact hno ⟨e', hy⟩
          rw [hbf, mul_zero]
        have hRHS : sharpMul e (basisFBar e x x) f (x, y) = f (x, y) := by
          unfold sharpMul
          rw [Finset.sum_eq_single x]
          · have hbf : basisFBar e x x (x, x) = 1 := by
              unfold basisFBar
              rw [if_pos ⟨hex, hex, 0, by simp [zero_vadd]⟩]
            rw [hbf, one_mul]
          · intro u _ hux
            have hbf : basisFBar e x x (x, u) = 0 := by
              unfold basisFBar
              rw [if_neg]
              rintro ⟨_, _, e', heq⟩
              have h1 : x = e' +ᵥ x := congrArg Prod.fst heq
              have h2 : u = e' +ᵥ x := congrArg Prod.snd heq
              exact hux (h2.trans h1.symm)
            rw [hbf, zero_mul]
          · intro hxnot
            exfalso
            exact hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩)
        rw [hLHS, hRHS] at hcomm
        exact hcomm.symm
      · exact hfC.1.1 x y (Or.inl hex)
    have hf_vadd : ∀ x : X, ∀ e₀ : E, f (x, e₀ +ᵥ x) = signChar (eStar e₀) * f (x, x) := by
      intro x e₀
      calc f (x, e₀ +ᵥ x) = f (e₀ +ᵥ x, e₀ +ᵥ (e₀ +ᵥ x)) := (hfC.1.2 e₀ x (e₀ +ᵥ x)).symm
        _ = f (e₀ +ᵥ x, x) := by rw [vadd_self_zmod2]
        _ = shiftOp e₀ f (x, x) := rfl
        _ = signChar (eStar e₀) * f (x, x) := by
          rw [hfE.2 e₀]; rfl
    have hf_van : ∀ x : X, (¬ ∀ a ∈ stab E x, eStar a = 0) → f (x, x) = 0 := by
      intro x hnot
      push Not at hnot
      obtain ⟨a, ha, ha0⟩ := hnot
      have ha1 : eStar a = 1 := (zmod2_eq_zero_or_one (eStar a)).resolve_left ha0
      have hax : a +ᵥ x = x := ha
      have h1 := hf_vadd x a
      rw [hax, ha1, signChar_one] at h1
      have h2 : (2 : ℂ) * f (x, x) = 0 := by
        calc (2 : ℂ) * f (x, x) = f (x, x) + f (x, x) := by ring
          _ = f (x, x) + (-1 * f (x, x)) := congrArg (f (x, x) + ·) h1
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hf_ratio : ∀ x y : X, e ∈ stab E x → e ∈ stab E y →
        (∀ a ∈ stab E x, eStar a = 0) → (∀ a ∈ stab E y, eStar a = 0) →
        f (x, x) * (Nat.card (stab E y) : ℂ) = f (y, y) * (Nat.card (stab E x) : ℂ) := by
      intro x y hex hey hvanx hvany
      have hcomm := congrFun (hfC.2 (basisFBar e x y) (isFBarElement_basisFBar e x y)) (x, y)
      have hL : sharpMul e f (basisFBar e x y) (x, y) =
          ((Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x)).card : ℂ) * f (x, x) := by
        unfold sharpMul
        have hsub : Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x) ⊆
            Finset.univ.filter (fun u : X => e +ᵥ u = u) := by
          intro u hu
          obtain ⟨e', _, rfl⟩ := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have : e ∈ stab E (e' +ᵥ x) := by rw [stab_vadd]; exact hex
          exact this
        rw [← Finset.sum_subset hsub]
        · have hterm : ∀ u ∈ Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x),
              f (x, u) * basisFBar e x y (u, y) = f (x, x) := by
            intro u hu
            obtain ⟨e', he', rfl⟩ := (Finset.mem_filter.mp hu).2
            have hbf : basisFBar e x y (e' +ᵥ x, y) = 1 := by
              unfold basisFBar
              have hy' : e' +ᵥ y = y := he'
              rw [if_pos ⟨hex, hey, e', Prod.ext rfl hy'.symm⟩]
            rw [hbf, mul_one, hf_vadd, hvany e' he', signChar_zero, one_mul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        · intro u _ hnot
          have hbf : basisFBar e x y (u, y) = 0 := by
            unfold basisFBar
            rw [if_neg]
            rintro ⟨_, _, e', heq⟩
            have h1 : u = e' +ᵥ x := congrArg Prod.fst heq
            have h2 : e' +ᵥ y = y := (congrArg Prod.snd heq).symm
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', h2, h1⟩)
          rw [hbf, mul_zero]
      have hR : sharpMul e (basisFBar e x y) f (x, y) =
          ((Finset.univ.filter (fun u : X => ∃ e' ∈ stab E x, u = e' +ᵥ y)).card : ℂ) * f (y, y) := by
        unfold sharpMul
        have hsub : Finset.univ.filter (fun u : X => ∃ e' ∈ stab E x, u = e' +ᵥ y) ⊆
            Finset.univ.filter (fun u : X => e +ᵥ u = u) := by
          intro u hu
          obtain ⟨e', _, rfl⟩ := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have : e ∈ stab E (e' +ᵥ y) := by rw [stab_vadd]; exact hey
          exact this
        rw [← Finset.sum_subset hsub]
        · have hterm : ∀ u ∈ Finset.univ.filter (fun u : X => ∃ e' ∈ stab E x, u = e' +ᵥ y),
              basisFBar e x y (x, u) * f (u, y) = f (y, y) := by
            intro u hu
            obtain ⟨e', he', rfl⟩ := (Finset.mem_filter.mp hu).2
            have hbf : basisFBar e x y (x, e' +ᵥ y) = 1 := by
              unfold basisFBar
              have hx' : e' +ᵥ x = x := he'
              rw [if_pos ⟨hex, hey, e', Prod.ext hx'.symm rfl⟩]
            have hfu : f (e' +ᵥ y, y) = f (y, y) := by
              calc f (e' +ᵥ y, y) = shiftOp e' f (y, y) := rfl
                _ = signChar (eStar e') * f (y, y) := by rw [hfE.2 e']; rfl
                _ = f (y, y) := by rw [hvanx e' he', signChar_zero, one_mul]
            rw [hbf, one_mul, hfu]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        · intro u _ hnot
          have hbf : basisFBar e x y (x, u) = 0 := by
            unfold basisFBar
            rw [if_neg]
            rintro ⟨_, _, e', heq⟩
            have h1 : e' +ᵥ x = x := (congrArg Prod.fst heq).symm
            have h2 : u = e' +ᵥ y := congrArg Prod.snd heq
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', h1, h2⟩)
          rw [hbf, zero_mul]
      rw [hL, hR] at hcomm
      have hmul := congrArg (· * (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ)) hcomm
      have hcy := card_suborbit (E := E) x y
      have hcx := card_suborbit (E := E) y x
      rw [inf_comm] at hcx
      calc f (x, x) * (Nat.card (stab E y) : ℂ)
          = ((Finset.univ.filter (fun u : X => ∃ e' ∈ stab E y, u = e' +ᵥ x)).card : ℂ) *
              f (x, x) * (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ) := by
            rw [← hcy]; ring
        _ = ((Finset.univ.filter (fun u : X => ∃ e' ∈ stab E x, u = e' +ᵥ y)).card : ℂ) *
              f (y, y) * (Nat.card (stab E x ⊓ stab E y : Submodule (ZMod 2) E) : ℂ) := hmul
        _ = f (y, y) * (Nat.card (stab E x) : ℂ) := by
            rw [← hcx]; ring
    refine ⟨f (x₀, x₀) / (Nat.card (stab E x₀) : ℂ), ?_⟩
    funext ⟨x, y⟩
    change f (x, y) = (f (x₀, x₀) / (Nat.card (stab E x₀) : ℂ)) * centerBasis (X := X) e eStar (x, y)
    by_cases horb : ∃ e₀ : E, y = e₀ +ᵥ x
    · obtain ⟨e₀, rfl⟩ := horb
      rw [hf_vadd, centerBasis_apply_vadd]
      by_cases hcond : e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0
      · rw [if_pos hcond]
        have hrat := hf_ratio x x₀ hcond.1 he₀ hcond.2 hvan₀
        have hne₀ : (Nat.card (stab E x₀) : ℂ) ≠ 0 := natCard_submodule_ne_zero_C (stab E x₀)
        have hfx : f (x, x) = (f (x₀, x₀) / (Nat.card (stab E x₀) : ℂ)) *
            (Nat.card (stab E x) : ℂ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hne₀]
          exact hrat
        rw [hfx]; ring
      · rw [if_neg hcond, mul_zero]
        by_cases hex : e ∈ stab E x
        · have hnot : ¬ ∀ a ∈ stab E x, eStar a = 0 := fun h => hcond ⟨hex, h⟩
          rw [hf_van x hnot, mul_zero]
        · rw [hfC.1.1 x x (Or.inl hex), mul_zero]
    · rw [hf_off_orbit x y horb]
      unfold centerBasis
      simp [horb]

end Conjunct1Center

section Conjunct3Thm62

private lemma part6_conjunct3_lhs {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq X] [AddAction E X]
    (A B C D : Submodule (ZMod 2) E) (x₀ y₀ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx₀ : stab E x₀ = A) (hy₀ : stab E y₀ = B) :
    (∑ e ∈ memFinset (C ⊓ D),
      ∑ eStar ∈ annFinset (C ⊔ D),
        simpleChar e eStar A B x₀ y₀ ε) =
      if A = B ∧ (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
         (∀ (e : E) (hA : e ∈ A) (hB : e ∈ B), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0) then
        (Nat.card (A ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
          (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)
      else 0 := by
  by_cases hAB : A = B
  · subst hAB
    by_cases horb : ∃ e₀ : E, x₀ = e₀ +ᵥ y₀
    · obtain ⟨e₀, he₀⟩ := horb
      have horb_iff : (∃ e₁ : E, x₀ = e₁ +ᵥ y₀ ∧ e₁ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ↔
          e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E) := by
        constructor
        · rintro ⟨e₁, he₁, hmem⟩
          have hdiff : e₀ + e₁ ∈ stab E y₀ := by
            change (e₀ + e₁) +ᵥ y₀ = y₀
            rw [add_vadd, ← he₁, he₀, vadd_self_zmod2]
          rw [hy₀] at hdiff
          have heq : e₀ = (e₀ + e₁) + e₁ := by rw [add_assoc, add_self_zmod2, add_zero]
          rw [heq]
          exact (A ⊔ C ⊔ D).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hdiff)) hmem
        · intro hmem
          exact ⟨e₀, he₀, hmem⟩
      let φ : (A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun u => ε ⟨u.1, u.2.1.1, u.2.1.1⟩
          map_add' := fun u v => ε.map_add ⟨u.1, u.2.1.1, u.2.1.1⟩ ⟨v.1, v.2.1.1, v.2.1.1⟩
          map_smul' := fun r u => ε.map_smul r ⟨u.1, u.2.1.1, u.2.1.1⟩ }
      have hφ_iff : (∀ (e : E) (hA : e ∈ A) (_ : e ∈ A), e ∈ C → e ∈ D → ε ⟨e, hA, hA⟩ = 0) ↔
          φ = 0 := by
        constructor
        · intro h
          ext ⟨e, ⟨hA, hC⟩, hD⟩
          exact h e hA hA hC hD
        · intro h e hA _ hC hD
          exact congrFun (congrArg DFunLike.coe h) ⟨e, ⟨hA, hC⟩, hD⟩
      have hsum_eq :
          (∑ e ∈ memFinset (C ⊓ D), ∑ eStar ∈ annFinset (C ⊔ D), simpleChar e eStar A A x₀ y₀ ε) =
            (∑ e ∈ memFinset (A ⊓ C ⊓ D), if h : e ∈ A ⊓ C ⊓ D then signChar (φ ⟨e, h⟩) else 0) *
              (∑ eStar ∈ annFinset (A ⊔ C ⊔ D), signChar (eStar e₀)) := by
        rw [sum_mul_C]
        have hsubE : memFinset (A ⊓ C ⊓ D) ⊆ memFinset (C ⊓ D) := by
          intro e he
          rw [mem_memFinset] at he ⊢
          exact ⟨he.1.2, he.2⟩
        rw [← Finset.sum_subset hsubE]
        · apply Finset.sum_congr rfl
          intro e he
          have hm : e ∈ A ⊓ C ⊓ D := (mem_memFinset _ _).mp he
          rw [dif_pos hm, mul_sum_C]
          have hsubA : annFinset (A ⊔ C ⊔ D) ⊆ annFinset (C ⊔ D) := by
            intro eStar heStar
            rw [mem_annFinset] at heStar ⊢
            intro p hp
            exact heStar p (by
              rw [sup_assoc]
              exact Submodule.mem_sup_right hp)
          rw [← Finset.sum_subset hsubA]
          · apply Finset.sum_congr rfl
            intro eStar heStar
            have hA0 : ∀ a ∈ A, eStar a = 0 := fun a ha =>
              (mem_annFinset _ _).mp heStar a
                (Submodule.mem_sup_left (Submodule.mem_sup_left ha))
            unfold simpleChar
            have hcond : A = A ∧ stab E x₀ = A ∧ stab E y₀ = A ∧ e ∈ A ⊓ A ∧
                ∀ a ∈ A, eStar a = 0 := ⟨rfl, hx₀, hy₀, ⟨hm.1.1, hm.1.1⟩, hA0⟩
            have hex : ∃ e₁ : E, x₀ = e₁ +ᵥ y₀ := ⟨e₀, he₀⟩
            rw [dif_pos hcond, dif_pos hex, signChar_add]
            have heStar_eq : eStar hex.choose = eStar e₀ := by
              have hvan : ∀ a ∈ stab E y₀, eStar a = 0 := by rw [hy₀]; exact hA0
              exact eStar_eq_of_vadd_eq hvan (hex.choose_spec.symm.trans he₀)
            rw [heStar_eq]
            rfl
          · intro eStar heStar hnot
            rw [mem_annFinset] at heStar
            have hnotA : ¬ ∀ a ∈ A, eStar a = 0 := by
              intro hA0
              apply hnot
              rw [mem_annFinset]
              intro p hp
              rw [Submodule.mem_sup] at hp
              obtain ⟨ac, hac, d, hd, rfl⟩ := hp
              rw [Submodule.mem_sup] at hac
              obtain ⟨a, ha, c, hc, rfl⟩ := hac
              rw [map_add, map_add, hA0 a ha,
                heStar c (Submodule.mem_sup_left hc),
                heStar d (Submodule.mem_sup_right hd)]
              simp
            unfold simpleChar
            rw [dif_neg]
            intro h; exact hnotA h.2.2.2.2
        · intro e he hnot
          rw [mem_memFinset] at he
          have hnotA : e ∉ A := fun hA => hnot ((mem_memFinset _ _).mpr ⟨⟨hA, he.1⟩, he.2⟩)
          apply Finset.sum_eq_zero
          intro eStar _
          unfold simpleChar
          rw [dif_neg]
          intro h; exact hnotA h.2.2.2.1.1
      rw [hsum_eq, sum_signChar_memFinset, sum_signChar_annFinset, card_annFinset_C]
      by_cases he₀mem : e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E) <;>
        by_cases hφ0 : φ = 0
      · have hcond : A = A ∧ (∃ e₁ : E, x₀ = e₁ +ᵥ y₀ ∧ e₁ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
            (∀ (e : E) (hA : e ∈ A) (hB : e ∈ A), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0) :=
          ⟨rfl, horb_iff.mpr he₀mem, hφ_iff.mpr hφ0⟩
        rw [if_pos hφ0, if_pos he₀mem, if_pos hcond, mul_div_assoc]
      · have hcond : ¬ (A = A ∧ (∃ e₁ : E, x₀ = e₁ +ᵥ y₀ ∧ e₁ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
            (∀ (e : E) (hA : e ∈ A) (hB : e ∈ A), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)) :=
          fun h => hφ0 (hφ_iff.mp h.2.2)
        rw [if_neg hφ0, zero_mul, if_neg hcond]
      · have hcond : ¬ (A = A ∧ (∃ e₁ : E, x₀ = e₁ +ᵥ y₀ ∧ e₁ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
            (∀ (e : E) (hA : e ∈ A) (hB : e ∈ A), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)) :=
          fun h => he₀mem (horb_iff.mp h.2.1)
        rw [if_neg he₀mem, mul_zero, if_neg hcond]
      · have hcond : ¬ (A = A ∧ (∃ e₁ : E, x₀ = e₁ +ᵥ y₀ ∧ e₁ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
            (∀ (e : E) (hA : e ∈ A) (hB : e ∈ A), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)) :=
          fun h => hφ0 (hφ_iff.mp h.2.2)
        rw [if_neg hφ0, zero_mul, if_neg hcond]
    · have hcond : ¬ (A = A ∧ (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
          (∀ (e : E) (hA : e ∈ A) (hB : e ∈ A), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)) := by
        rintro ⟨_, ⟨e₀, he₀, _⟩, _⟩
        exact horb ⟨e₀, he₀⟩
      rw [if_neg hcond]
      apply Finset.sum_eq_zero
      intro e _
      apply Finset.sum_eq_zero
      intro eStar _
      unfold simpleChar
      by_cases h1 : A = A ∧ stab E x₀ = A ∧ stab E y₀ = A ∧ e ∈ A ⊓ A ∧ ∀ a ∈ A, eStar a = 0
      · rw [dif_pos h1, dif_neg horb]
      · rw [dif_neg h1]
  · have hcond : ¬ (A = B ∧ (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
        (∀ (e : E) (hA : e ∈ A) (hB : e ∈ B), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)) :=
      fun h => hAB h.1
    rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro eStar _
    unfold simpleChar
    rw [dif_neg]
    intro h; exact hAB h.1

private lemma convMul_basisF_basisMod {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (A B C D B' : Submodule (ZMod 2) E) (x₀ y₀ x z : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (ε₀ : (B' ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx₀ : stab E x₀ = A) (hy₀ : stab E y₀ = B)
    (hx : stab E x = B') (hz : stab E z = D) :
    let α : (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
        map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
        map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
    convMul (basisF A B x₀ y₀ ε) (basisMod B' C D x z α) B' D (x, z) ε₀ =
      if B' = A ∧ A = B ∧ (∃ e : E, x = e +ᵥ x₀) ∧
         (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
         (∀ (e : E) (hA : e ∈ A) (hB : e ∈ B), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0) then 1 else 0 := by
  intro α
  unfold convMul
  by_cases hB'A : B' = A
  · subst hB'A
    by_cases hAB : B' = B
    · subst hAB
      rw [Finset.sum_eq_single B']
      · by_cases hx_orb : ∃ e : E, x = e +ᵥ x₀
        · obtain ⟨ex, hex⟩ := hx_orb
          let y₁ : X := ex +ᵥ y₀
          have hy₁_stab : stab E y₁ = B' := by rw [stab_vadd, hy₀]
          rw [Finset.sum_eq_single y₁]
          · rw [Finset.sum_eq_single ε]
            · let ε₂ : (B' ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
                { toFun := fun u => ε₀ u + ε ⟨u.1, u.2.1, u.2.1⟩
                  map_add' := fun u v => by
                    have h1 : ε₀ (u + v) = ε₀ u + ε₀ v := ε₀.map_add u v
                    have h2 : ε ⟨(u + v).1, (u + v).2.1, (u + v).2.1⟩ =
                        ε ⟨u.1, u.2.1, u.2.1⟩ + ε ⟨v.1, v.2.1, v.2.1⟩ :=
                      ε.map_add ⟨u.1, u.2.1, u.2.1⟩ ⟨v.1, v.2.1, v.2.1⟩
                    rw [h1, h2]
                    exact add_add_add_comm (ε₀ u) (ε₀ v) (ε ⟨u.1, u.2.1, u.2.1⟩) (ε ⟨v.1, v.2.1, v.2.1⟩)
                  map_smul' := fun r u => by
                    have h1 : ε₀ (r • u) = r * ε₀ u := ε₀.map_smul r u
                    have h2 : ε ⟨(r • u).1, (r • u).2.1, (r • u).2.1⟩ =
                        r * ε ⟨u.1, u.2.1, u.2.1⟩ :=
                      ε.map_smul r ⟨u.1, u.2.1, u.2.1⟩
                    simp only [RingHom.id_apply, smul_eq_mul, h1, h2, mul_add] }
              rw [Finset.sum_eq_single ε₂]
              · have hrest : restAgree B' B' D ε ε₂ ε₀ := by
                  intro u hA _ hD
                  change ε ⟨u, hA, hA⟩ + (ε₀ ⟨u, hA, hD⟩ + ε ⟨u, hA, hA⟩) + ε₀ ⟨u, hA, hD⟩ = 0
                  calc ε ⟨u, hA, hA⟩ + (ε₀ ⟨u, hA, hD⟩ + ε ⟨u, hA, hA⟩) + ε₀ ⟨u, hA, hD⟩
                      = (ε ⟨u, hA, hA⟩ + ε ⟨u, hA, hA⟩) + (ε₀ ⟨u, hA, hD⟩ + ε₀ ⟨u, hA, hD⟩) := by
                        rw [add_comm (ε₀ ⟨u, hA, hD⟩) (ε ⟨u, hA, hA⟩), ← add_assoc, add_assoc]
                    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
                rw [if_pos hrest]
                have hbf : basisF B' B' x₀ y₀ ε B' B' (x, y₁) ε = 1 := by
                  unfold basisF
                  rw [dif_pos ⟨rfl, rfl⟩, if_pos ⟨hx₀, hy₀, ⟨ex, Prod.ext hex rfl⟩, fun _ _ _ => rfl⟩]
                have hcard_eq : (Nat.card (B' ⊓ B' ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                    (Nat.card (B' ⊓ D : Submodule (ZMod 2) E) : ℂ) = 1 := by
                  rw [inf_idem, div_self (natCard_submodule_ne_zero_C (B' ⊓ D))]
                rw [hbf, one_mul, hcard_eq, mul_one]
                unfold basisMod
                rw [dif_pos ⟨rfl, rfl⟩]
                have hiff1 : (∃ (e : E) (c : C), (y₁, z) = (e +ᵥ x, (e + c.1) +ᵥ z)) ↔
                    (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (B' ⊔ C ⊔ D : Submodule (ZMod 2) E)) := by
                  constructor
                  · rintro ⟨e, ⟨c, hc⟩, heq⟩
                    have h1 : y₁ = e +ᵥ x := congrArg Prod.fst heq
                    have h2 : z = (e + c) +ᵥ z := congrArg Prod.snd heq
                    have hed : e + c ∈ D := by
                      rw [← hz]; exact h2.symm
                    have heCD : e ∈ C ⊔ D := by
                      have he_eq : e = c + (e + c) := by
                        calc e = (c + c) + e := by rw [add_self_zmod2, zero_add]
                          _ = c + (e + c) := by rw [add_assoc, add_comm c e]
                      rw [he_eq]
                      exact Submodule.add_mem_sup hc hed
                    refine ⟨e, ?_, by rw [sup_assoc]; exact Submodule.mem_sup_right heCD⟩
                    have h1' : ex +ᵥ y₀ = (e + ex) +ᵥ x₀ := by
                      rw [hex, ← add_vadd] at h1; exact h1
                    have h1'' := congrArg (ex +ᵥ ·) h1'
                    rw [vadd_self_zmod2, ← add_vadd, add_comm ex (e + ex), add_assoc,
                      add_self_zmod2, add_zero] at h1''
                    have h3 := congrArg (e +ᵥ ·) h1''
                    rw [vadd_self_zmod2] at h3
                    exact h3.symm
                  · rintro ⟨e₀, he₀, hmem⟩
                    rw [Submodule.mem_sup] at hmem
                    obtain ⟨ac, hac, d, hd, rfl⟩ := hmem
                    rw [Submodule.mem_sup] at hac
                    obtain ⟨a, ha, c, hc, rfl⟩ := hac
                    refine ⟨c + d, ⟨c, hc⟩, Prod.ext ?_ ?_⟩
                    · have hay₀ : a +ᵥ y₀ = y₀ := by rw [← hy₀] at ha; exact ha
                      have hx₀' : x₀ = (c + d) +ᵥ y₀ := by
                        rw [he₀, add_assoc, add_comm a (c + d), add_vadd, hay₀]
                      have hy₀' : y₀ = (c + d) +ᵥ x₀ := by
                        rw [hx₀', vadd_self_zmod2]
                      change ex +ᵥ y₀ = (c + d) +ᵥ x
                      rw [hex, hy₀', ← add_vadd, add_comm ex (c + d), add_vadd]
                    · have hdz : d +ᵥ z = z := by rw [← hz] at hd; exact hd
                      have hcd : (c + d) + c = d := by
                        calc (c + d) + c = d + (c + c) := by rw [add_comm c d, add_assoc]
                          _ = d := by rw [add_self_zmod2, add_zero]
                      rw [hcd, hdz]
                have hiff2 : (∀ (e : E) (hA : e ∈ B') (hC : e ∈ C) (hD : e ∈ D),
                    ε₂ ⟨e, hA, hD⟩ = α ⟨e, ⟨hA, hC⟩, hD⟩) ↔
                    (∀ (e : E) (hA : e ∈ B') (_ : e ∈ B'), e ∈ C → e ∈ D → ε ⟨e, hA, hA⟩ = 0) := by
                  constructor
                  · intro h e hA _ hC hD
                    have heq := h e hA hC hD
                    change ε₀ ⟨e, hA, hD⟩ + ε ⟨e, hA, hA⟩ = ε₀ ⟨e, hA, hD⟩ at heq
                    have heq' := congrArg (ε₀ ⟨e, hA, hD⟩ + ·) heq
                    simpa [← add_assoc, zmod2_add_self] using heq'
                  · intro h e hA hC hD
                    change ε₀ ⟨e, hA, hD⟩ + ε ⟨e, hA, hA⟩ = ε₀ ⟨e, hA, hD⟩
                    rw [h e hA hA hC hD, add_zero]
                by_cases hcond : (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (B' ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
                    (∀ (e : E) (hA : e ∈ B') (hB : e ∈ B'), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)
                · rw [if_pos ⟨hx, hz, hiff1.mpr hcond.1, hiff2.mpr hcond.2⟩,
                    if_pos ⟨rfl, rfl, ⟨ex, hex⟩, hcond.1, hcond.2⟩]
                · rw [if_neg, if_neg]
                  · rintro ⟨_, _, _, h1, h2⟩; exact hcond ⟨h1, h2⟩
                  · rintro ⟨_, _, h1, h2⟩; exact hcond ⟨hiff1.mp h1, hiff2.mp h2⟩
              · intro ε₂' _ hne
                rw [if_neg]
                intro hrest
                apply hne
                ext ⟨u, hA, hD⟩
                have h := hrest u hA hA hD
                set a : ZMod 2 := ε ⟨u, hA, hA⟩
                set b : ZMod 2 := ε₂' ⟨u, hA, hD⟩
                set c : ZMod 2 := ε₀ ⟨u, hA, hD⟩
                change b = c + a
                have h' : a + b + c = 0 := h
                calc b = 0 + b := (zero_add b).symm
                  _ = (a + b + c) + b := by rw [h']
                  _ = (b + b) + (c + a) := by
                    calc (a + b + c) + b = (a + c) + (b + b) := by
                          rw [add_assoc a b c, add_comm b c, ← add_assoc a c b, add_assoc]
                      _ = (b + b) + (c + a) := by rw [add_comm (a + c), add_comm a c]
                  _ = c + a := by rw [zmod2_add_self, zero_add]
              · intro hnot; exact absurd (mem_dualFinset (B' ⊓ D) ε₂) hnot
            · intro ε₁ _ hne
              apply Finset.sum_eq_zero
              intro ε₂ _
              split_ifs
              · have hbf : basisF B' B' x₀ y₀ ε B' B' (x, y₁) ε₁ = 0 := by
                  unfold basisF
                  rw [dif_pos ⟨rfl, rfl⟩, if_neg]
                  rintro ⟨_, _, _, heq⟩
                  apply hne
                  ext ⟨u, hA, hA'⟩
                  exact heq u hA hA'
                rw [hbf, zero_mul, zero_mul]
              · rfl
            · intro hnot; exact absurd (mem_dualFinset (B' ⊓ B') ε) hnot
          · intro y _ hne
            apply Finset.sum_eq_zero
            intro ε₁ _
            apply Finset.sum_eq_zero
            intro ε₂ _
            split_ifs
            · have hbf : basisF B' B' x₀ y₀ ε B' B' (x, y) ε₁ = 0 := by
                unfold basisF
                rw [dif_pos ⟨rfl, rfl⟩, if_neg]
                rintro ⟨_, _, ⟨e', heq⟩, _⟩
                have h1 : x = e' +ᵥ x₀ := congrArg Prod.fst heq
                have h2 : y = e' +ᵥ y₀ := congrArg Prod.snd heq
                have hdiff : e' + ex ∈ stab E x₀ := by
                  change (e' + ex) +ᵥ x₀ = x₀
                  rw [add_vadd, ← hex, h1, vadd_self_zmod2]
                rw [hx₀, ← hy₀] at hdiff
                have hy_eq : y = y₁ := by
                  change y = ex +ᵥ y₀
                  rw [h2]
                  have he' : e' = (e' + ex) + ex := by rw [add_assoc, add_self_zmod2, add_zero]
                  rw [he', add_vadd]
                  have hdiff' : (e' + ex) +ᵥ y₀ = y₀ := hdiff
                  rw [← add_vadd, add_comm (e' + ex) ex, add_vadd, hdiff']
                exact hne hy_eq
              rw [hbf, zero_mul, zero_mul]
            · rfl
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hy₁_stab⟩) hnot
        · rw [if_neg]
          · apply Finset.sum_eq_zero
            intro y _
            apply Finset.sum_eq_zero
            intro ε₁ _
            apply Finset.sum_eq_zero
            intro ε₂ _
            split_ifs
            · have hbf : basisF B' B' x₀ y₀ ε B' B' (x, y) ε₁ = 0 := by
                unfold basisF
                rw [dif_pos ⟨rfl, rfl⟩, if_neg]
                rintro ⟨_, _, ⟨e', heq⟩, _⟩
                exact hx_orb ⟨e', congrArg Prod.fst heq⟩
              rw [hbf, zero_mul, zero_mul]
            · rfl
          · rintro ⟨_, _, hx', _, _⟩; exact hx_orb hx'
      · intro B'' _ hne
        apply Finset.sum_eq_zero
        intro y _
        apply Finset.sum_eq_zero
        intro ε₁ _
        apply Finset.sum_eq_zero
        intro ε₂ _
        split_ifs
        · have hbm : basisMod B' C D x z α B'' D (y, z) ε₂ = 0 := by
            unfold basisMod
            rw [dif_neg]
            intro h; exact hne h.1
          rw [hbm, mul_zero, zero_mul]
        · rfl
      · intro hnot; exact absurd (mem_subFinset B') hnot
    · rw [if_neg]
      · apply Finset.sum_eq_zero
        intro B'' _
        apply Finset.sum_eq_zero
        intro y _
        apply Finset.sum_eq_zero
        intro ε₁ _
        apply Finset.sum_eq_zero
        intro ε₂ _
        split_ifs
        · by_cases hB'' : B'' = B'
          · have hbf : basisF B' B x₀ y₀ ε B' B'' (x, y) ε₁ = 0 := by
              unfold basisF
              rw [dif_neg]
              intro h; exact hAB (hB''.symm.trans h.2)
            rw [hbf, zero_mul, zero_mul]
          · have hbm : basisMod B' C D x z α B'' D (y, z) ε₂ = 0 := by
              unfold basisMod
              rw [dif_neg]
              intro h; exact hB'' h.1
            rw [hbm, mul_zero, zero_mul]
        · rfl
      · rintro ⟨_, h, _, _, _⟩; exact hAB h
  · rw [if_neg]
    · apply Finset.sum_eq_zero
      intro B'' _
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro ε₁ _
      apply Finset.sum_eq_zero
      intro ε₂ _
      split_ifs
      · have hbf : basisF A B x₀ y₀ ε B' B'' (x, y) ε₁ = 0 := by
          unfold basisF
          rw [dif_neg]
          intro h; exact hB'A h.1
        rw [hbf, zero_mul, zero_mul]
      · rfl
    · rintro ⟨h, _, _, _, _⟩; exact hB'A h

private lemma part6_conjunct3 {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X] [AddAction E X]
    (A B C D : Submodule (ZMod 2) E) (x₀ y₀ z₀ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx₀ : stab E x₀ = A) (hy₀ : stab E y₀ = B) (hz₀ : stab E z₀ = D) :
    (∑ e ∈ memFinset (C ⊓ D),
      ∑ eStar ∈ annFinset (C ⊔ D),
        simpleChar e eStar A B x₀ y₀ ε) =
      modTrace (basisF A B x₀ y₀ ε) C D z₀ := by
  rw [part6_conjunct3_lhs A B C D x₀ y₀ ε hx₀ hy₀]
  unfold modTrace
  have hRHS :
      (∑ B' ∈ subFinset E,
        ∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B'),
          ∑ z ∈ Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀),
            ∑ ε₀ ∈ dualFinset (B' ⊓ D),
              let α : (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
                { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
                  map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
                  map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
              let w : ℂ :=
                ((Nat.card E : ℂ) * (Nat.card C : ℂ) / (Nat.card (tripleStab B' C D) : ℂ)) *
                ((Nat.card (B' ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                 (Nat.card (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ))
              convMul (basisF A B x₀ y₀ ε) (basisMod B' C D x z α) B' D (x, z) ε₀ / w) =
      if A = B ∧ (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
         (∀ (e : E) (hA : e ∈ A) (hB : e ∈ B), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0) then
        (Nat.card (A ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
          (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)
      else 0 := by
    rw [Finset.sum_eq_single A]
    · by_cases hcond : A = B ∧
          (∃ e₀ : E, x₀ = e₀ +ᵥ y₀ ∧ e₀ ∈ (A ⊔ C ⊔ D : Submodule (ZMod 2) E)) ∧
          (∀ (e : E) (hA : e ∈ A) (hB : e ∈ B), e ∈ C → e ∈ D → ε ⟨e, hA, hB⟩ = 0)
      · rw [if_pos hcond]
        have hsub : Finset.univ.filter (fun x : X => ∃ e : E, x = e +ᵥ x₀) ⊆
            Finset.univ.filter (fun x : X => stab E x = A) := by
          intro x hx
          obtain ⟨e, rfl⟩ := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [stab_vadd, hx₀]⟩
        set wA : ℂ :=
          ((Nat.card E : ℂ) * (Nat.card C : ℂ) / (Nat.card (tripleStab A C D) : ℂ)) *
          ((Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) /
           (Nat.card (A ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ))
        rw [← Finset.sum_subset hsub]
        · have hterm_x : ∀ x ∈ Finset.univ.filter (fun x : X => ∃ e : E, x = e +ᵥ x₀),
              (∑ z ∈ Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀),
                ∑ ε₀ ∈ dualFinset (A ⊓ D),
                  let α : (A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
                    { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
                      map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
                      map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
                  convMul (basisF A B x₀ y₀ ε) (basisMod A C D x z α) A D (x, z) ε₀ / wA) =
              ((Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀)).card : ℂ) *
                ((dualFinset (A ⊓ D)).card : ℂ) * (1 / wA) := by
            intro x hx
            have hx_stab : stab E x = A := (Finset.mem_filter.mp (hsub hx)).2
            have hx_orb : ∃ e : E, x = e +ᵥ x₀ := (Finset.mem_filter.mp hx).2
            have hterm_z : ∀ z ∈ Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀),
                (∑ ε₀ ∈ dualFinset (A ⊓ D),
                  let α : (A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
                    { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
                      map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
                      map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
                  convMul (basisF A B x₀ y₀ ε) (basisMod A C D x z α) A D (x, z) ε₀ / wA) =
                ((dualFinset (A ⊓ D)).card : ℂ) * (1 / wA) := by
              intro z hz
              obtain ⟨ez, rfl⟩ := (Finset.mem_filter.mp hz).2
              have hz_stab : stab E (ez +ᵥ z₀) = D := by rw [stab_vadd, hz₀]
              have hterm_e : ∀ ε₀ ∈ dualFinset (A ⊓ D),
                  (let α : (A ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
                    { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
                      map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
                      map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
                  convMul (basisF A B x₀ y₀ ε) (basisMod A C D x (ez +ᵥ z₀) α) A D
                    (x, ez +ᵥ z₀) ε₀ / wA) = 1 / wA := by
                intro ε₀ _
                dsimp only
                have hcm := convMul_basisF_basisMod A B C D A x₀ y₀ x (ez +ᵥ z₀) ε ε₀ hx₀ hy₀ hx_stab hz_stab
                dsimp only at hcm
                rw [hcm, if_pos ⟨rfl, hcond.1, hx_orb, hcond.2.1, hcond.2.2⟩]
              rw [Finset.sum_congr rfl hterm_e, Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl hterm_z, Finset.sum_const, nsmul_eq_mul, mul_assoc]
          rw [Finset.sum_congr rfl hterm_x, Finset.sum_const, nsmul_eq_mul, card_dualFinset]
          have horb_x := card_orbit (E := E) x₀
          rw [hx₀] at horb_x
          have horb_z := card_orbit (E := E) z₀
          rw [hz₀] at horb_z
          have htrip := card_tripleStab A C D
          have hA0 := natCard_submodule_ne_zero_C A
          have hC0 := natCard_submodule_ne_zero_C C
          have hD0 := natCard_submodule_ne_zero_C D
          have hE0 := natCard_E_ne_zero_C (E := E)
          have hAD0 := natCard_submodule_ne_zero_C (A ⊓ D)
          have hACD0 := natCard_submodule_ne_zero_C (A ⊓ C ⊓ D)
          have hsup0 := natCard_submodule_ne_zero_C (A ⊔ C ⊔ D)
          have ht0 := natCard_tripleStab_ne_zero_C A C D
          have hox : ((Finset.univ.filter (fun x : X => ∃ e : E, x = e +ᵥ x₀)).card : ℂ) =
              (Nat.card E : ℂ) / (Nat.card A : ℂ) := eq_div_of_mul_eq hA0 horb_x
          have hoz : ((Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀)).card : ℂ) =
              (Nat.card E : ℂ) / (Nat.card D : ℂ) := eq_div_of_mul_eq hD0 horb_z
          have htr : (Nat.card (tripleStab A C D) : ℂ) =
              (Nat.card A : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) /
                (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) :=
            eq_div_of_mul_eq hsup0 htrip
          have hwA_ne : wA ≠ 0 := by
            dsimp only [wA]
            exact mul_ne_zero (div_ne_zero (mul_ne_zero hE0 hC0) ht0) (div_ne_zero hAD0 hACD0)
          rw [hox, hoz]
          have halg : ((Nat.card E : ℂ) / (Nat.card A : ℂ)) *
              (((Nat.card E : ℂ) / (Nat.card D : ℂ)) * (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) *
                (1 / wA)) * wA =
              ((Nat.card (A ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
                (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)) * wA := by
            have hL1 : ((Nat.card E : ℂ) / (Nat.card A : ℂ)) *
                (((Nat.card E : ℂ) / (Nat.card D : ℂ)) * (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) *
                  (1 / wA)) * wA =
                (Nat.card E : ℂ) * (Nat.card E : ℂ) * (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                  ((Nat.card A : ℂ) * (Nat.card D : ℂ)) := by
              rw [mul_assoc, mul_assoc, one_div, inv_mul_cancel₀ hwA_ne, mul_one]
              rw [← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div]
            have hR1 : ((Nat.card (A ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
                (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)) * wA =
                (Nat.card E : ℂ) * (Nat.card E : ℂ) * (Nat.card (A ⊓ D : Submodule (ZMod 2) E) : ℂ) /
                  ((Nat.card A : ℂ) * (Nat.card D : ℂ)) := by
              dsimp only [wA]
              rw [htr]
              have hdiv : ((Nat.card E : ℂ) * (Nat.card C : ℂ)) /
                  ((Nat.card A : ℂ) * (Nat.card C : ℂ) * (Nat.card D : ℂ) /
                    (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ)) =
                  (Nat.card E : ℂ) * (Nat.card (A ⊔ C ⊔ D : Submodule (ZMod 2) E) : ℂ) /
                    ((Nat.card A : ℂ) * (Nat.card D : ℂ)) := by
                rw [div_div_eq_mul_div]
                rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hA0 hC0) hD0) (mul_ne_zero hA0 hD0)]
                ring
              rw [hdiv]
              rw [div_mul_div_comm, div_mul_div_comm]
              rw [div_eq_div_iff
                (mul_ne_zero hsup0 (mul_ne_zero (mul_ne_zero hA0 hD0) hACD0))
                (mul_ne_zero hA0 hD0)]
              ring
            rw [hL1, hR1]
          exact mul_right_cancel₀ hwA_ne halg
        · intro x hx hnot
          have hx_stab : stab E x = A := (Finset.mem_filter.mp hx).2
          have hno : ¬ ∃ e : E, x = e +ᵥ x₀ := fun h =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨ez, rfl⟩ := (Finset.mem_filter.mp hz).2
          have hz_stab : stab E (ez +ᵥ z₀) = D := by rw [stab_vadd, hz₀]
          apply Finset.sum_eq_zero
          intro ε₀ _
          dsimp only
          have hcm := convMul_basisF_basisMod A B C D A x₀ y₀ x (ez +ᵥ z₀) ε ε₀ hx₀ hy₀ hx_stab hz_stab
          dsimp only at hcm
          rw [hcm, if_neg (fun h => hno h.2.2.1), zero_div]
      · rw [if_neg hcond]
        apply Finset.sum_eq_zero
        intro x hx
        have hx_stab : stab E x = A := (Finset.mem_filter.mp hx).2
        apply Finset.sum_eq_zero
        intro z hz
        obtain ⟨ez, rfl⟩ := (Finset.mem_filter.mp hz).2
        have hz_stab : stab E (ez +ᵥ z₀) = D := by rw [stab_vadd, hz₀]
        apply Finset.sum_eq_zero
        intro ε₀ _
        dsimp only
        have hcm := convMul_basisF_basisMod A B C D A x₀ y₀ x (ez +ᵥ z₀) ε ε₀ hx₀ hy₀ hx_stab hz_stab
        dsimp only at hcm
        rw [hcm, if_neg (fun h => hcond ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩), zero_div]
    · intro B' _ hne
      apply Finset.sum_eq_zero
      intro x hx
      have hx_stab : stab E x = B' := (Finset.mem_filter.mp hx).2
      apply Finset.sum_eq_zero
      intro z hz
      obtain ⟨ez, rfl⟩ := (Finset.mem_filter.mp hz).2
      have hz_stab : stab E (ez +ᵥ z₀) = D := by rw [stab_vadd, hz₀]
      apply Finset.sum_eq_zero
      intro ε₀ _
      dsimp only
      have hcm := convMul_basisF_basisMod A B C D B' x₀ y₀ x (ez +ᵥ z₀) ε ε₀ hx₀ hy₀ hx_stab hz_stab
      dsimp only at hcm
      rw [hcm, if_neg (fun h => hne h.1), zero_div]
    · intro hnot; exact absurd (mem_subFinset A) hnot
  exact hRHS.symm

end Conjunct3Thm62

section Conjunct4DimFormula

private lemma part6_conjunct4 {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [Fintype X] [AddAction E X]
    (M P : Submodule (ZMod 2) E) :
    (∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P, simpleDim E X e eStar) =
      ∑ A ∈ subFinset E,
        ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
          ((Nat.card E : ℂ) / (Nat.card A : ℂ)) *
        ((Nat.card (A ⊓ M : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
          (Nat.card (A ⊔ P : Submodule (ZMod 2) E) : ℂ)) := by
  unfold simpleDim
  have hswap :
      (∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P, ∑ A ∈ subFinset E,
        if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then
          ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
            ((Nat.card E : ℂ) / (Nat.card A : ℂ))
        else 0) =
      ∑ A ∈ subFinset E, ∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P,
        if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then
          ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
            ((Nat.card E : ℂ) / (Nat.card A : ℂ))
        else 0 := by
    calc (∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P, ∑ A ∈ subFinset E,
          if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then
            ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
              ((Nat.card E : ℂ) / (Nat.card A : ℂ))
          else 0)
        = ∑ e ∈ memFinset M, ∑ A ∈ subFinset E, ∑ eStar ∈ annFinset P,
          if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then
            ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
              ((Nat.card E : ℂ) / (Nat.card A : ℂ))
          else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          exact Finset.sum_comm
      _ = ∑ A ∈ subFinset E, ∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P,
          if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then
            ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
              ((Nat.card E : ℂ) / (Nat.card A : ℂ))
          else 0 := Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro A _
  set cA : ℂ := ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
    ((Nat.card E : ℂ) / (Nat.card A : ℂ))
  have hinner :
      (∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P,
        if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then cA else 0) =
      cA * ((memFinset (A ⊓ M)).card : ℂ) * ((annFinset (A ⊔ P)).card : ℂ) := by
    have h1 : ∀ e ∈ memFinset M,
        (∑ eStar ∈ annFinset P, if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then cA else 0) =
        if e ∈ A then cA * ((annFinset (A ⊔ P)).card : ℂ) else 0 := by
      intro e _
      by_cases heA : e ∈ A
      · rw [if_pos heA]
        have hfilt : (annFinset P).filter (fun eStar => ∀ a ∈ A, eStar a = 0) = annFinset (A ⊔ P) := by
          ext eStar
          simp only [Finset.mem_filter, mem_annFinset]
          constructor
          · rintro ⟨hP, hA⟩ x hx
            rw [Submodule.mem_sup] at hx
            obtain ⟨a, ha, p, hp, rfl⟩ := hx
            rw [map_add, hA a ha, hP p hp, add_zero]
          · intro hAP
            exact ⟨fun p hp => hAP p (Submodule.mem_sup_right hp),
              fun a ha => hAP a (Submodule.mem_sup_left ha)⟩
        have hstep : (∑ eStar ∈ annFinset P, if e ∈ A ∧ (∀ a ∈ A, eStar a = 0) then cA else 0) =
            ∑ eStar ∈ (annFinset P).filter (fun eStar => ∀ a ∈ A, eStar a = 0), cA := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro eStar _
          simp [heA]
        rw [hstep, hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [if_neg heA]
        apply Finset.sum_eq_zero
        intro eStar _
        simp [heA]
    rw [Finset.sum_congr rfl h1]
    have hfiltM : (memFinset M).filter (fun e => e ∈ A) = memFinset (A ⊓ M) := by
      ext e
      simp only [Finset.mem_filter, mem_memFinset, Submodule.mem_inf, and_comm]
    rw [← Finset.sum_filter, hfiltM, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hinner, card_memFinset, card_annFinset_C]
  ring

end Conjunct4DimFormula

theorem part6_center_simplicity_and_thm62 :
    ∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X],
      (∀ (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2) (f : X × X → ℂ),
        (∃ x : X, e ∈ stab E x ∧ ∀ a ∈ stab E x, eStar a = 0) →
        IsFBarCenter e (centerBasis (X := X) e eStar) ∧
        IsFBarEigen e eStar (centerBasis (X := X) e eStar) ∧
        centerBasis (X := X) e eStar ≠ 0 ∧
        (IsFBarCenter e f → IsFBarEigen e eStar f →
          ∃ c : ℂ, f = c • centerBasis (X := X) e eStar)) ∧
      (∀ (M D P : Submodule (ZMod 2) E), M ≤ D → D ≤ P →
        ∃ C : Submodule (ZMod 2) E, C ⊓ D = M ∧ C ⊔ D = P) ∧
      (∀ (A B C D : Submodule (ZMod 2) E) (x₀ y₀ z₀ : X)
          (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
        stab E x₀ = A → stab E y₀ = B → stab E z₀ = D →
        (∑ e ∈ memFinset (C ⊓ D),
          ∑ eStar ∈ annFinset (C ⊔ D),
            simpleChar e eStar A B x₀ y₀ ε) =
          modTrace (basisF A B x₀ y₀ ε) C D z₀) ∧
      (∀ (M P : Submodule (ZMod 2) E), M ≤ P →
        (∑ e ∈ memFinset M, ∑ eStar ∈ annFinset P, simpleDim E X e eStar) =
          ∑ A ∈ subFinset E,
            ((Finset.univ.filter (fun x : X => stab E x = A)).card : ℂ) /
              ((Nat.card E : ℂ) / (Nat.card A : ℂ)) *
            ((Nat.card (A ⊓ M : Submodule (ZMod 2) E) : ℂ) * (Nat.card E : ℂ) /
              (Nat.card (A ⊔ P : Submodule (ZMod 2) E) : ℂ))) := by
  intro E X _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact part6_conjunct1
  · exact subspace_interp
  · exact part6_conjunct3
  · intro M P _
    exact part6_conjunct4 M P

end OMA.S_arxiv_2510_21499.Part6

end Part6Section

-- ==================== PART 7 ====================
section Part7Section

open scoped BigOperators

namespace OMA.S_arxiv_2510_21499.Part7

open OMA.S_arxiv_2510_21499

/-! ### Section 1: Basic `ZMod 2` and Stabilizer Lemmas -/

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have h01 : z.val = 0 ∨ z.val = 1 := by omega
  rcases h01 with h0 | h1
  · left; exact (ZMod.val_eq_zero z).mp h0
  · right; rw [← ZMod.natCast_zmod_val z, h1]; rfl

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

private lemma stab_vadd {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [AddAction E X]
    (e : E) (x : X) : stab E (e +ᵥ x) = stab E x := by
  ext a
  change a +ᵥ (e +ᵥ x) = e +ᵥ x ↔ a +ᵥ x = x
  rw [← add_vadd, add_comm a e, add_vadd]
  constructor
  · intro h
    have := congrArg ((-e) +ᵥ ·) h
    simpa [← add_vadd] using this
  · intro h
    rw [h]

private lemma mem_subFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (A : Submodule (ZMod 2) E) : A ∈ subFinset E := by
  simp [subFinset]

private lemma mem_dualFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {A : Submodule (ZMod 2) E} (ε : A →ₗ[ZMod 2] ZMod 2) : ε ∈ dualFinset A := by
  simp [dualFinset]

private lemma mem_dualEFinset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (eStar : E →ₗ[ZMod 2] ZMod 2) : eStar ∈ dualEFinset E := by
  simp [dualEFinset]

private lemma dualFinset_card_congr {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    {A B : Submodule (ZMod 2) E} (h : A = B) : (dualFinset A).card = (dualFinset B).card := by
  subst h
  rfl

/-! ### Section 2: Quotient Realization (§6.7) -/

private lemma memFinset_span_singleton {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] (e : E) :
    memFinset (Submodule.span (ZMod 2) {e}) = ({e, 0} : Finset E) := by
  open scoped Classical in
  ext u
  simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_span_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · right; simp
    · left; simp
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨0, zero_smul _ _⟩

private lemma annFinset_ker_eq_pair {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (eStar : E →ₗ[ZMod 2] ZMod 2) (hne : eStar ≠ 0) :
    open scoped Classical in
    annFinset (LinearMap.ker eStar) = ({eStar, 0} : Finset (E →ₗ[ZMod 2] ZMod 2)) := by
  open scoped Classical in
  ext uS
  simp only [annFinset, Finset.mem_filter, mem_dualEFinset, true_and, LinearMap.mem_ker,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro huS
    have hex : ∃ v₀ : E, eStar v₀ ≠ 0 := by
      by_contra hall
      apply hne
      ext v
      by_contra hv
      exact hall ⟨v, hv⟩
    rcases hex with ⟨v₀, hv₀⟩
    have hv₀_one : eStar v₀ = 1 := by
      rcases zmod2_eq_zero_or_one (eStar v₀) with h0 | h1
      · exact absurd h0 hv₀
      · exact h1
    have hval : ∀ x : E, uS x = eStar x * uS v₀ := by
      intro x
      have hker : eStar (x - eStar x • v₀) = 0 := by
        simp [map_sub, map_smul, hv₀_one]
      have h0 : uS (x - eStar x • v₀) = 0 := huS _ hker
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      exact h0
    rcases zmod2_eq_zero_or_one (uS v₀) with h0 | h1
    · right
      ext x
      simp [hval x, h0]
    · left
      ext x
      simp [hval x, h1]
  · rintro (rfl | rfl) p hp
    · exact hp
    · simp

private lemma part7_quotient_realization
    {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2)
    (A B : Submodule (ZMod 2) E) (x₀ y₀ : X)
    (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (heStar : eStar e = 0) (he : e ≠ 0) (heStar_ne : eStar ≠ 0) :
    let M_e : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {e}
    let P_eS : Submodule (ZMod 2) E := LinearMap.ker eStar
    M_e ≤ P_eS ∧
    (∑ u ∈ memFinset M_e, ∑ uS ∈ annFinset P_eS, simpleChar u uS A B x₀ y₀ ε) =
      simpleChar e eStar A B x₀ y₀ ε +
      simpleChar 0 eStar A B x₀ y₀ ε +
      simpleChar e 0 A B x₀ y₀ ε +
      simpleChar 0 0 A B x₀ y₀ ε := by
  open scoped Classical in
  dsimp only
  constructor
  · rw [Submodule.span_le]
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact heStar
  · rw [memFinset_span_singleton e, annFinset_ker_eq_pair eStar heStar_ne,
      Finset.sum_pair he]
    simp_rw [Finset.sum_pair heStar_ne]
    ring

/-! ### Section 3: General Evaluation of `modTrace (convOne E X) C D z₀` -/

private lemma convMul_convOne_basisMod_diag
    {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (B' C D : Submodule (ZMod 2) E) (x z : X)
    (ε₀ : (B' ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)
    (hx : stab E x = B') (hz : stab E z = D) :
    let α : (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
        map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
        map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ }
    convMul (convOne E X) (basisMod B' C D x z α) B' D (x, z) ε₀ = 1 := by
  open scoped Classical in
  intro α
  unfold convMul
  rw [Finset.sum_eq_single B']
  · rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (0 : (B' ⊓ B' : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2)]
      · rw [Finset.sum_eq_single ε₀]
        · have hagree : restAgree B' B' D 0 ε₀ ε₀ := by
            intro e hB1 _ hD
            simp [zmod2_add_eq_zero_iff]
          have hone : convOne E X B' B' (x, x) 0 = 1 := by
            simp [convOne, hx]
          have hbm : basisMod B' C D x z α B' D (x, z) ε₀ = 1 := by
            unfold basisMod
            rw [dif_pos ⟨rfl, rfl⟩, if_pos]
            refine ⟨hx, hz, ⟨0, 0, by simp⟩, fun _ _ _ _ => rfl⟩
          have hcard_ne : (Nat.card (B' ⊓ D : Submodule (ZMod 2) E) : ℂ) ≠ 0 := by
            have hpos : 0 < Nat.card (B' ⊓ D : Submodule (ZMod 2) E) :=
              Nat.card_pos_iff.mpr ⟨⟨0, Submodule.zero_mem _⟩, inferInstance⟩
            exact Nat.cast_ne_zero.mpr hpos.ne'
          rw [if_pos hagree, hone, hbm, one_mul, one_mul, inf_idem, div_self hcard_ne]
        · intro ε₂ _ hne
          rw [if_neg]
          intro hagree
          apply hne
          ext ⟨e, hB, hD⟩
          have h := hagree e hB hB hD
          simpa [zmod2_add_eq_zero_iff] using h
        · intro h
          exact absurd (mem_dualFinset ε₀) h
      · intro ε₁ _ hne
        refine Finset.sum_eq_zero fun ε₂ _ => ?_
        split_ifs
        · have h0 : convOne E X B' B' (x, x) ε₁ = 0 := by simp [convOne, hne]
          simp [h0]
        · rfl
      · intro h
        exact absurd (mem_dualFinset 0) h
    · intro y _ hne
      refine Finset.sum_eq_zero fun ε₁ _ => Finset.sum_eq_zero fun ε₂ _ => ?_
      split_ifs
      · have h0 : convOne E X B' B' (x, y) ε₁ = 0 := by simp [convOne, Ne.symm hne]
        simp [h0]
      · rfl
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) h
  · intro B _ hne
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun ε₁ _ =>
      Finset.sum_eq_zero fun ε₂ _ => ?_
    split_ifs
    · have h0 : convOne E X B' B (x, y) ε₁ = 0 := by simp [convOne, Ne.symm hne]
      simp [h0]
    · rfl
  · intro h
    exact absurd (mem_subFinset B') h

private lemma modTrace_convOne_eq_sum
    {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    [Fintype X] [DecidableEq X] [AddAction E X]
    (C D : Submodule (ZMod 2) E) (z₀ : X) (hz₀ : stab E z₀ = D) :
    open scoped Classical in
    modTrace (convOne E X) C D z₀ =
      ∑ B' ∈ subFinset E,
        ((Finset.univ.filter (fun x : X => stab E x = B')).card : ℂ) *
        ((Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀)).card : ℂ) *
        ((dualFinset (B' ⊓ D)).card : ℂ) /
        (((Nat.card E : ℂ) * (Nat.card C : ℂ) / (Nat.card (tripleStab B' C D) : ℂ)) *
          ((Nat.card (B' ⊓ D : Submodule (ZMod 2) E) : ℂ) /
            (Nat.card (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ))) := by
  open scoped Classical in
  unfold modTrace
  refine Finset.sum_congr rfl fun B' _ => ?_
  set w : ℂ :=
    ((Nat.card E : ℂ) * (Nat.card C : ℂ) / (Nat.card (tripleStab B' C D) : ℂ)) *
    ((Nat.card (B' ⊓ D : Submodule (ZMod 2) E) : ℂ) /
     (Nat.card (B' ⊓ C ⊓ D : Submodule (ZMod 2) E) : ℂ))
  have hinner :
      ∑ x ∈ Finset.univ.filter (fun x : X => stab E x = B'),
        ∑ z ∈ Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀),
          ∑ ε₀ ∈ dualFinset (B' ⊓ D),
            convMul (convOne E X)
              (basisMod B' C D x z
                { toFun := fun u => ε₀ ⟨u.1, u.2.1.1, u.2.2⟩
                  map_add' := fun u v => ε₀.map_add ⟨u.1, u.2.1.1, u.2.2⟩ ⟨v.1, v.2.1.1, v.2.2⟩
                  map_smul' := fun r u => ε₀.map_smul r ⟨u.1, u.2.1.1, u.2.2⟩ })
              B' D (x, z) ε₀ / w =
      ∑ _x ∈ Finset.univ.filter (fun x : X => stab E x = B'),
        ∑ _z ∈ Finset.univ.filter (fun z : X => ∃ e : E, z = e +ᵥ z₀),
          ∑ _ε₀ ∈ dualFinset (B' ⊓ D), (1 : ℂ) / w := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun z hz =>
      Finset.sum_congr rfl fun ε₀ _ => ?_
    have hx' : stab E x = B' := (Finset.mem_filter.mp hx).2
    rcases (Finset.mem_filter.mp hz).2 with ⟨e, rfl⟩
    have hz' : stab E (e +ᵥ z₀) = D := by rw [stab_vadd, hz₀]
    rw [convMul_convOne_basisMod_diag B' C D x (e +ᵥ z₀) ε₀ hx' hz']
  rw [hinner]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-! ### Section 4: Helper Cardinality Lemmas -/

private lemma natCard_submodule_eq_memFinset_card
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (M : Submodule (ZMod 2) E) :
    Nat.card M = (memFinset M).card := by
  open scoped Classical in
  rw [Nat.card_eq_fintype_card, memFinset, Fintype.card_subtype]

private lemma dualFinset_bot_card {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    (dualFinset (⊥ : Submodule (ZMod 2) E)).card = 1 := by
  have heq : dualFinset (⊥ : Submodule (ZMod 2) E) = {0} := by
    ext f
    simp only [mem_dualFinset, Finset.mem_singleton, true_iff]
    ext ⟨x, hx⟩
    have hx0 : x = 0 := (Submodule.mem_bot (ZMod 2)).mp hx
    subst hx0
    exact map_zero f
  rw [heq, Finset.card_singleton]

private lemma natCard_bot {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    Nat.card (⊥ : Submodule (ZMod 2) E) = 1 := by
  open scoped Classical in
  rw [natCard_submodule_eq_memFinset_card]
  have heq : memFinset (⊥ : Submodule (ZMod 2) E) = {0} := by
    ext x
    simp [memFinset]
  rw [heq, Finset.card_singleton]

private lemma natCard_top {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] :
    Nat.card (⊤ : Submodule (ZMod 2) E) = Fintype.card E := by
  open scoped Classical in
  rw [natCard_submodule_eq_memFinset_card]
  have heq : memFinset (⊤ : Submodule (ZMod 2) E) = Finset.univ := by
    ext x
    simp [memFinset]
  rw [heq, Finset.card_univ]

/-! ### Section 5: Classical Weyl Group `W(B_2)` Middle Cell (§7.5) -/

private lemma b2_subFinset :
    subFinset (ZMod 2) = ({⊥, ⊤} : Finset (Submodule (ZMod 2) (ZMod 2))) := by
  open scoped Classical in
  ext A
  simp only [mem_subFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h1 : (1 : ZMod 2) ∈ A
  · right
    rw [eq_top_iff]
    intro x _
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact A.zero_mem
    · exact h1
  · left
    rw [eq_bot_iff]
    intro x hx
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · exact (Submodule.mem_bot (ZMod 2)).mpr rfl
    · exact absurd hx h1

private lemma b2_bot_ne_top : (⊥ : Submodule (ZMod 2) (ZMod 2)) ≠ ⊤ := by
  intro h
  have h1 : (1 : ZMod 2) ∈ (⊥ : Submodule (ZMod 2) (ZMod 2)) := by
    rw [h]
    trivial
  exact one_ne_zero ((Submodule.mem_bot (ZMod 2)).mp h1)

private lemma b2_stab_0 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    stab (ZMod 2) (0 : Fin 3) = ⊤ := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  rw [eq_top_iff]
  intro e _
  change b2AddAction.vadd e (0 : Fin 3) = 0
  rcases zmod2_eq_zero_or_one e with rfl | rfl <;> decide

private lemma b2_stab_1 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    stab (ZMod 2) (1 : Fin 3) = ⊥ := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  rw [eq_bot_iff]
  intro e he
  change b2AddAction.vadd e (1 : Fin 3) = 1 at he
  rcases zmod2_eq_zero_or_one e with rfl | rfl
  · exact (Submodule.mem_bot (ZMod 2)).mpr rfl
  · exact absurd he (by decide)

private lemma b2_stab_2 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    stab (ZMod 2) (2 : Fin 3) = ⊥ := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  rw [eq_bot_iff]
  intro e he
  change b2AddAction.vadd e (2 : Fin 3) = 2 at he
  rcases zmod2_eq_zero_or_one e with rfl | rfl
  · exact (Submodule.mem_bot (ZMod 2)).mpr rfl
  · exact absurd he (by decide)

private lemma b2_filter_bot_card :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    open scoped Classical in
    (Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2) x = ⊥)).card = 2 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  have heq : Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2) x = ⊥) = ({1, 2} : Finset (Fin 3)) := by
    ext x
    fin_cases x
    · simp [b2_stab_0, b2_bot_ne_top.symm]
    · simp [b2_stab_1]
    · simp [b2_stab_2]
  rw [heq]
  decide

private lemma b2_filter_top_card :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    open scoped Classical in
    (Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2) x = ⊤)).card = 1 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  have heq : Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2) x = ⊤) = ({0} : Finset (Fin 3)) := by
    ext x
    fin_cases x
    · simp [b2_stab_0]
    · simp [b2_stab_1]
    · simp [b2_stab_2]
  rw [heq]
  decide

private lemma b2_orbit_0_card :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    open scoped Classical in
    (Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2, z = e +ᵥ (0 : Fin 3))).card = 1 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  have heq : Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2, z = e +ᵥ (0 : Fin 3)) = ({0} : Finset (Fin 3)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨e, rfl⟩
      rcases zmod2_eq_zero_or_one e with rfl | rfl <;> decide
    · rintro rfl
      exact ⟨0, by decide⟩
  rw [heq]
  decide

private lemma b2_orbit_1_card :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    open scoped Classical in
    (Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2, z = e +ᵥ (1 : Fin 3))).card = 2 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  have heq : Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2, z = e +ᵥ (1 : Fin 3)) = ({1, 2} : Finset (Fin 3)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, rfl⟩
      rcases zmod2_eq_zero_or_one e with rfl | rfl
      · left; decide
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  rw [heq]
  decide

private lemma b2_dualFinset_top_card :
    (dualFinset (⊤ : Submodule (ZMod 2) (ZMod 2))).card = 2 := by
  open scoped Classical in
  let f1 : (⊤ : Submodule (ZMod 2) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hne : f1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun g : (⊤ : Submodule (ZMod 2) (ZMod 2)) →ₗ[ZMod 2] ZMod 2 => g ⟨1, trivial⟩) h
    exact one_ne_zero h1
  have heq : dualFinset (⊤ : Submodule (ZMod 2) (ZMod 2)) = {f1, 0} := by
    ext g
    simp only [mem_dualFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_eq_zero_or_one (g ⟨1, trivial⟩) with h0 | h1
    · right
      ext ⟨x, _⟩
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · exact map_zero g
      · exact h0
    · left
      ext ⟨x, _⟩
      rcases zmod2_eq_zero_or_one x with rfl | rfl
      · exact map_zero g
      · exact h1
  rw [heq, Finset.card_pair hne]

private lemma b2_natCard_E : Nat.card (ZMod 2) = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

private lemma b2_natCard_top : Nat.card (⊤ : Submodule (ZMod 2) (ZMod 2)) = 2 := by
  rw [natCard_top, ZMod.card]

private lemma b2_tripleStab_card (B C D : Submodule (ZMod 2) (ZMod 2))
    (pB pC pD : ZMod 2 → Prop) [DecidablePred pB] [DecidablePred pC] [DecidablePred pD]
    (hB : ∀ x, x ∈ B ↔ pB x) (hC : ∀ x, x ∈ C ↔ pC x) (hD : ∀ x, x ∈ D ↔ pD x) :
    Nat.card (tripleStab B C D) =
      (Finset.univ.filter (fun t : ZMod 2 × ZMod 2 × ZMod 2 =>
        pB t.1 ∧ pC t.2.1 ∧ pD t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 0)).card := by
  open scoped Classical in
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquivRight fun t => ?_
  simp only [tripleStab, Set.mem_ofPred_eq, hB, hC, hD]

private lemma b2_simpleDim_0_0 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    simpleDim (ZMod 2) (Fin 3) 0 0 = 2 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  unfold simpleDim
  rw [b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  simp only [Submodule.zero_mem, LinearMap.zero_apply, implies_true, and_self, ite_true,
    b2_filter_bot_card, b2_filter_top_card, b2_natCard_E, natCard_bot, b2_natCard_top]
  norm_num

private lemma b2_simpleDim_1_0 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    simpleDim (ZMod 2) (Fin 3) 1 0 = 1 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  unfold simpleDim
  rw [b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  have h1bot : (1 : ZMod 2) ∉ (⊥ : Submodule (ZMod 2) (ZMod 2)) := by
    simp [Submodule.mem_bot]
  rw [if_neg (fun h => h1bot h.1), if_pos ⟨Submodule.mem_top, fun _ _ => rfl⟩]
  simp only [b2_filter_top_card, b2_natCard_E, b2_natCard_top]
  norm_num

private lemma b2_simpleDim_0_id :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    simpleDim (ZMod 2) (Fin 3) 0 LinearMap.id = 1 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  unfold simpleDim
  rw [b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  have htop : ¬ ∀ a ∈ (⊤ : Submodule (ZMod 2) (ZMod 2)), (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) a = 0 := by
    intro h
    exact one_ne_zero (h 1 trivial)
  have hbot : ∀ a ∈ (⊥ : Submodule (ZMod 2) (ZMod 2)), (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) a = 0 := by
    intro a ha
    rw [(Submodule.mem_bot (ZMod 2)).mp ha]
    rfl
  rw [if_pos ⟨Submodule.zero_mem _, hbot⟩, if_neg (fun h => htop h.2)]
  simp only [b2_filter_bot_card, b2_natCard_E, natCard_bot]
  norm_num

private lemma b2_simpleDim_1_id :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    simpleDim (ZMod 2) (Fin 3) 1 LinearMap.id = 0 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  unfold simpleDim
  rw [b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  have h1bot : (1 : ZMod 2) ∉ (⊥ : Submodule (ZMod 2) (ZMod 2)) := by
    simp [Submodule.mem_bot]
  have htop : ¬ ∀ a ∈ (⊤ : Submodule (ZMod 2) (ZMod 2)), (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) a = 0 := by
    intro h
    exact one_ne_zero (h 1 trivial)
  simp only [h1bot, false_and, htop, and_false, ite_false, add_zero]

private lemma b2_modTrace_bot_top_0 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    modTrace (convOne (ZMod 2) (Fin 3)) ⊥ ⊤ 0 = 2 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  rw [modTrace_convOne_eq_sum ⊥ ⊤ 0 b2_stab_0, b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  have ht1 : Nat.card (tripleStab (⊥ : Submodule (ZMod 2) (ZMod 2)) ⊥ ⊤) = 1 := by
    rw [b2_tripleStab_card ⊥ ⊥ ⊤ (· = 0) (· = 0) (fun _ => True)
      (fun _ => Submodule.mem_bot (ZMod 2)) (fun _ => Submodule.mem_bot (ZMod 2))
      (fun _ => iff_true_intro trivial)]
    decide
  have ht2 : Nat.card (tripleStab (⊤ : Submodule (ZMod 2) (ZMod 2)) ⊥ ⊤) = 2 := by
    rw [b2_tripleStab_card ⊤ ⊥ ⊤ (fun _ => True) (· = 0) (fun _ => True)
      (fun _ => iff_true_intro trivial) (fun _ => Submodule.mem_bot (ZMod 2))
      (fun _ => iff_true_intro trivial)]
    decide
  have hd1 : (dualFinset ((⊥ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊤)).card = 1 := by
    rw [dualFinset_card_congr (bot_inf_eq ⊤), dualFinset_bot_card]
  have hd2 : (dualFinset ((⊤ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊤)).card = 2 := by
    rw [dualFinset_card_congr (top_inf_eq ⊤), b2_dualFinset_top_card]
  simp only [inf_bot_eq, inf_top_eq, b2_filter_bot_card, b2_filter_top_card, b2_orbit_0_card,
    hd1, hd2, b2_natCard_E, natCard_bot, b2_natCard_top, ht1, ht2]
  norm_num

private lemma b2_modTrace_bot_bot_1 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    modTrace (convOne (ZMod 2) (Fin 3)) ⊥ ⊥ 1 = 3 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  rw [modTrace_convOne_eq_sum ⊥ ⊥ 1 b2_stab_1, b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  have ht1 : Nat.card (tripleStab (⊥ : Submodule (ZMod 2) (ZMod 2)) ⊥ ⊥) = 1 := by
    rw [b2_tripleStab_card ⊥ ⊥ ⊥ (· = 0) (· = 0) (· = 0)
      (fun _ => Submodule.mem_bot (ZMod 2)) (fun _ => Submodule.mem_bot (ZMod 2))
      (fun _ => Submodule.mem_bot (ZMod 2))]
    decide
  have ht2 : Nat.card (tripleStab (⊤ : Submodule (ZMod 2) (ZMod 2)) ⊥ ⊥) = 1 := by
    rw [b2_tripleStab_card ⊤ ⊥ ⊥ (fun _ => True) (· = 0) (· = 0)
      (fun _ => iff_true_intro trivial) (fun _ => Submodule.mem_bot (ZMod 2))
      (fun _ => Submodule.mem_bot (ZMod 2))]
    decide
  have hd1 : (dualFinset ((⊥ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊥)).card = 1 := by
    rw [dualFinset_card_congr (bot_inf_eq ⊥), dualFinset_bot_card]
  have hd2 : (dualFinset ((⊤ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊥)).card = 1 := by
    rw [dualFinset_card_congr (top_inf_eq ⊥), dualFinset_bot_card]
  simp only [inf_bot_eq, b2_filter_bot_card, b2_filter_top_card, b2_orbit_1_card,
    hd1, hd2, b2_natCard_E, natCard_bot, ht1, ht2]
  norm_num

private lemma b2_modTrace_top_top_0 :
    letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
    modTrace (convOne (ZMod 2) (Fin 3)) ⊤ ⊤ 0 = 3 := by
  let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
  open scoped Classical in
  rw [modTrace_convOne_eq_sum ⊤ ⊤ 0 b2_stab_0, b2_subFinset, Finset.sum_pair b2_bot_ne_top]
  have ht1 : Nat.card (tripleStab (⊥ : Submodule (ZMod 2) (ZMod 2)) ⊤ ⊤) = 2 := by
    rw [b2_tripleStab_card ⊥ ⊤ ⊤ (· = 0) (fun _ => True) (fun _ => True)
      (fun _ => Submodule.mem_bot (ZMod 2)) (fun _ => iff_true_intro trivial)
      (fun _ => iff_true_intro trivial)]
    decide
  have ht2 : Nat.card (tripleStab (⊤ : Submodule (ZMod 2) (ZMod 2)) ⊤ ⊤) = 4 := by
    rw [b2_tripleStab_card ⊤ ⊤ ⊤ (fun _ => True) (fun _ => True) (fun _ => True)
      (fun _ => iff_true_intro trivial) (fun _ => iff_true_intro trivial)
      (fun _ => iff_true_intro trivial)]
    decide
  have hd1 : (dualFinset ((⊥ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊤)).card = 1 := by
    rw [dualFinset_card_congr (bot_inf_eq ⊤), dualFinset_bot_card]
  have hd2 : (dualFinset ((⊤ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊤)).card = 2 := by
    rw [dualFinset_card_congr (top_inf_eq ⊤), b2_dualFinset_top_card]
  simp only [inf_top_eq, b2_filter_bot_card, b2_filter_top_card, b2_orbit_0_card,
    hd1, hd2, b2_natCard_E, natCard_bot, b2_natCard_top, ht1, ht2]
  norm_num

/-! ### Section 6: Rank-2 Strictly Interpolating Module (§7.5) -/

private lemma rank2_mem_M_iff (e : ZMod 2 × ZMod 2) :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    e ∈ stab (ZMod 2 × ZMod 2) (1 : Fin 3) ↔ e.2 = 0 := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  change b2AddAction.vadd e.2 (1 : Fin 3) = 1 ↔ e.2 = 0
  rcases zmod2_eq_zero_or_one e.2 with h0 | h1
  · simp [h0]; decide
  · simp [h1]; decide

private lemma rank2_stab_0 :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    stab (ZMod 2 × ZMod 2) (0 : Fin 3) = ⊤ := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  rw [eq_top_iff]
  intro e _
  change b2AddAction.vadd e.2 (0 : Fin 3) = 0
  rcases zmod2_eq_zero_or_one e.2 with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

private lemma rank2_stab_2 :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    stab (ZMod 2 × ZMod 2) (2 : Fin 3) = stab (ZMod 2 × ZMod 2) (1 : Fin 3) := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  ext e
  rw [rank2_mem_M_iff]
  change b2AddAction.vadd e.2 (2 : Fin 3) = 2 ↔ e.2 = 0
  rcases zmod2_eq_zero_or_one e.2 with h0 | h1
  · simp [h0]; decide
  · simp [h1]; decide

private lemma rank2_M_ne_bot :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    stab (ZMod 2 × ZMod 2) (1 : Fin 3) ≠ ⊥ := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  intro h
  have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈ stab (ZMod 2 × ZMod 2) (1 : Fin 3) :=
    (rank2_mem_M_iff (1, 0)).mpr rfl
  rw [h, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

private lemma rank2_M_ne_top :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    stab (ZMod 2 × ZMod 2) (1 : Fin 3) ≠ ⊤ := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  intro h
  have hmem : ((0, 1) : ZMod 2 × ZMod 2) ∈ stab (ZMod 2 × ZMod 2) (1 : Fin 3) := by
    rw [h]
    trivial
  exact one_ne_zero ((rank2_mem_M_iff (0, 1)).mp hmem)

private lemma rank2_memFinset_M_card :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    (memFinset (stab (ZMod 2 × ZMod 2) (1 : Fin 3))).card = 2 := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  open scoped Classical in
  have heq : memFinset (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) =
      ({(0, 0), (1, 0)} : Finset (ZMod 2 × ZMod 2)) := by
    ext ⟨a, b⟩
    simp only [memFinset, Finset.mem_filter, Finset.mem_univ, true_and, rank2_mem_M_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
  rw [heq]
  decide

private lemma rank2_annFinset_top_card :
    (annFinset (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))).card = 1 := by
  open scoped Classical in
  have heq : annFinset (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) = {0} := by
    ext f
    simp only [annFinset, Finset.mem_filter, mem_dualEFinset, true_and, Submodule.mem_top,
      forall_true_left, Finset.mem_singleton]
    constructor
    · intro h
      exact LinearMap.ext h
    · rintro rfl x
      rfl
  rw [heq, Finset.card_singleton]

private lemma rank2_dualFinset_M_card :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    (dualFinset (stab (ZMod 2 × ZMod 2) (1 : Fin 3))).card = 2 := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  open scoped Classical in
  set M := stab (ZMod 2 × ZMod 2) (1 : Fin 3)
  let f1 : M →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ M := (rank2_mem_M_iff (1, 0)).mpr rfl
  have hne : f1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun g : M →ₗ[ZMod 2] ZMod 2 => g ⟨(1, 0), h10⟩) h
    exact one_ne_zero h1
  have heq : dualFinset M = {f1, 0} := by
    ext g
    simp only [mem_dualFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_eq_zero_or_one (g ⟨(1, 0), h10⟩) with h0 | h1
    · right
      ext ⟨⟨a, b⟩, hab⟩
      have hb : b = 0 := (rank2_mem_M_iff (a, b)).mp hab
      subst hb
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · exact map_zero g
      · exact h0
    · left
      ext ⟨⟨a, b⟩, hab⟩
      have hb : b = 0 := (rank2_mem_M_iff (a, b)).mp hab
      subst hb
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · exact map_zero g
      · exact h1
  rw [heq, Finset.card_pair hne]

private lemma rank2_dualFinset_top_card :
    (dualFinset (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))).card = 4 := by
  open scoped Classical in
  let e : ((⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) →ₗ[ZMod 2] ZMod 2) ≃ (ZMod 2 × ZMod 2) :=
    { toFun := fun g => (g ⟨(1, 0), trivial⟩, g ⟨(0, 1), trivial⟩)
      invFun := fun p =>
        { toFun := fun x => x.1.1 * p.1 + x.1.2 * p.2
          map_add' := fun x y => by
            change (x.1.1 + y.1.1) * p.1 + (x.1.2 + y.1.2) * p.2 =
              (x.1.1 * p.1 + x.1.2 * p.2) + (y.1.1 * p.1 + y.1.2 * p.2)
            ring
          map_smul' := fun r x => by
            change (r * x.1.1) * p.1 + (r * x.1.2) * p.2 = r * (x.1.1 * p.1 + x.1.2 * p.2)
            ring }
      left_inv := fun g => by
        ext ⟨⟨a, b⟩, _⟩
        change a * g ⟨(1, 0), trivial⟩ + b * g ⟨(0, 1), trivial⟩ = g ⟨(a, b), trivial⟩
        have hdecomp : (⟨(a, b), trivial⟩ : (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))) =
            a • ⟨(1, 0), trivial⟩ + b • ⟨(0, 1), trivial⟩ := by
          ext <;> simp
        conv_rhs => rw [hdecomp]
        simp [map_add, map_smul, smul_eq_mul]
      right_inv := fun ⟨p1, p2⟩ => by
        simp }
  let _ : Fintype ((⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (ZMod 2 × ZMod 2) e.symm
  have hcard : Fintype.card ((⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) →ₗ[ZMod 2] ZMod 2) = 4 := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  have hfin : (dualFinset (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))).card =
      Fintype.card ((⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) →ₗ[ZMod 2] ZMod 2) := by
    rw [← Finset.card_univ]
    congr 1
    ext g
    simp [mem_dualFinset]
  rw [hfin, hcard]

private lemma rank2_tripleStab_card
    (B C D : Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    (pB pC pD : ZMod 2 × ZMod 2 → Prop)
    [DecidablePred pB] [DecidablePred pC] [DecidablePred pD]
    (hB : ∀ x, x ∈ B ↔ pB x) (hC : ∀ x, x ∈ C ↔ pC x) (hD : ∀ x, x ∈ D ↔ pD x) :
    Nat.card (tripleStab B C D) =
      (Finset.univ.filter (fun t : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) =>
        pB t.1 ∧ pC t.2.1 ∧ pD t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 0)).card := by
  open scoped Classical in
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquivRight fun t => ?_
  simp only [tripleStab, Set.mem_ofPred_eq, hB, hC, hD]

private lemma rank2_modTrace_M_top_0 :
    letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    modTrace (convOne (ZMod 2 × ZMod 2) (Fin 3))
      (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) ⊤ 0 = 4 := by
  let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
  open scoped Classical in
  rw [modTrace_convOne_eq_sum (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) ⊤ 0 rank2_stab_0]
  have hsub :
      (∑ B' ∈ subFinset (ZMod 2 × ZMod 2),
        ((Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2 × ZMod 2) x = B')).card : ℂ) *
        ((Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2 × ZMod 2, z = e +ᵥ (0 : Fin 3))).card : ℂ) *
        ((dualFinset (B' ⊓ ⊤)).card : ℂ) /
        (((Nat.card (ZMod 2 × ZMod 2) : ℂ) * (Nat.card (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) : ℂ) /
          (Nat.card (tripleStab B' (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) ⊤) : ℂ)) *
          ((Nat.card (B' ⊓ ⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) : ℂ) /
            (Nat.card (B' ⊓ stab (ZMod 2 × ZMod 2) (1 : Fin 3) ⊓ ⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) : ℂ)))) =
      (∑ B' ∈ ({stab (ZMod 2 × ZMod 2) (1 : Fin 3), ⊤} : Finset (Submodule (ZMod 2) (ZMod 2 × ZMod 2))),
        ((Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2 × ZMod 2) x = B')).card : ℂ) *
        ((Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2 × ZMod 2, z = e +ᵥ (0 : Fin 3))).card : ℂ) *
        ((dualFinset (B' ⊓ ⊤)).card : ℂ) /
        (((Nat.card (ZMod 2 × ZMod 2) : ℂ) * (Nat.card (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) : ℂ) /
          (Nat.card (tripleStab B' (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) ⊤) : ℂ)) *
          ((Nat.card (B' ⊓ ⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) : ℂ) /
            (Nat.card (B' ⊓ stab (ZMod 2 × ZMod 2) (1 : Fin 3) ⊓ ⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) : ℂ)))) := by
    symm
    refine Finset.sum_subset (fun B' _ => mem_subFinset B') ?_
    intro B' _ hnot
    have hnotM : B' ≠ stab (ZMod 2 × ZMod 2) (1 : Fin 3) := fun h => hnot (by simp [h])
    have hnotT : B' ≠ ⊤ := fun h => hnot (by simp [h])
    have hempty : Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2 × ZMod 2) x = B') = ∅ := by
      ext x
      fin_cases x
      · simp [rank2_stab_0, hnotT.symm]
      · simp [hnotM.symm]
      · simp [rank2_stab_2, hnotM.symm]
    simp [hempty]
  rw [hsub, Finset.sum_pair rank2_M_ne_top]
  have hX_M : (Finset.univ.filter (fun x : Fin 3 =>
      stab (ZMod 2 × ZMod 2) x = stab (ZMod 2 × ZMod 2) (1 : Fin 3))).card = 2 := by
    have hTM : (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) ≠ stab (ZMod 2 × ZMod 2) (1 : Fin 3) :=
      rank2_M_ne_top.symm
    have heq : Finset.univ.filter (fun x : Fin 3 =>
        stab (ZMod 2 × ZMod 2) x = stab (ZMod 2 × ZMod 2) (1 : Fin 3)) = ({1, 2} : Finset (Fin 3)) := by
      ext x
      fin_cases x
      · simp [rank2_stab_0, hTM]
      · simp
      · simp [rank2_stab_2]
    rw [heq]; decide
  have hX_T : (Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2 × ZMod 2) x = ⊤)).card = 1 := by
    have heq : Finset.univ.filter (fun x : Fin 3 => stab (ZMod 2 × ZMod 2) x = ⊤) = ({0} : Finset (Fin 3)) := by
      ext x
      fin_cases x
      · simp [rank2_stab_0]
      · simp [rank2_M_ne_top]
      · simp [rank2_stab_2, rank2_M_ne_top]
    rw [heq]; decide
  have horb : (Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2 × ZMod 2, z = e +ᵥ (0 : Fin 3))).card = 1 := by
    have heq : Finset.univ.filter (fun z : Fin 3 => ∃ e : ZMod 2 × ZMod 2, z = e +ᵥ (0 : Fin 3)) = ({0} : Finset (Fin 3)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, b⟩, rfl⟩
        change b2AddAction.vadd b (0 : Fin 3) = 0
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
      · rintro rfl
        exact ⟨(0, 0), by decide⟩
    rw [heq]; decide
  have hE : Nat.card (ZMod 2 × ZMod 2) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  have hM : Nat.card (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) = 2 := by
    rw [natCard_submodule_eq_memFinset_card, rank2_memFinset_M_card]
  have hT : Nat.card (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) = 4 := by
    rw [natCard_top, Fintype.card_prod, ZMod.card]
  have hdM : (dualFinset (stab (ZMod 2 × ZMod 2) (1 : Fin 3) ⊓ ⊤)).card = 2 := by
    rw [dualFinset_card_congr (inf_top_eq _), rank2_dualFinset_M_card]
  have hdT : (dualFinset ((⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) ⊓ ⊤)).card = 4 := by
    rw [dualFinset_card_congr (top_inf_eq ⊤), rank2_dualFinset_top_card]
  have htM : Nat.card (tripleStab (stab (ZMod 2 × ZMod 2) (1 : Fin 3))
      (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) ⊤) = 4 := by
    rw [rank2_tripleStab_card _ _ ⊤ (fun e => e.2 = 0) (fun e => e.2 = 0) (fun _ => True)
      rank2_mem_M_iff rank2_mem_M_iff (fun _ => iff_true_intro trivial)]
    decide
  have htT : Nat.card (tripleStab (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))
      (stab (ZMod 2 × ZMod 2) (1 : Fin 3)) ⊤) = 8 := by
    rw [rank2_tripleStab_card ⊤ _ ⊤ (fun _ => True) (fun e => e.2 = 0) (fun _ => True)
      (fun _ => iff_true_intro trivial) rank2_mem_M_iff (fun _ => iff_true_intro trivial)]
    decide
  simp only [inf_top_eq, top_inf_eq, inf_idem, hX_M, hX_T, horb, hdM, hdT, hE, hM, hT, htM, htT]
  norm_num

/-! ### Section 7: Public Export -/

open scoped Classical in
theorem part7_quotient_and_classical_cells :
    (∀ {E X : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
        [Fintype X] [DecidableEq X] [AddAction E X]
        (e : E) (eStar : E →ₗ[ZMod 2] ZMod 2)
        (A B : Submodule (ZMod 2) E) (x₀ y₀ : X)
        (ε : (A ⊓ B : Submodule (ZMod 2) E) →ₗ[ZMod 2] ZMod 2),
        eStar e = 0 → e ≠ 0 → eStar ≠ 0 →
        let M_e : Submodule (ZMod 2) E := Submodule.span (ZMod 2) {e}
        let P_eS : Submodule (ZMod 2) E := LinearMap.ker eStar
        M_e ≤ P_eS ∧
        (∑ u ∈ memFinset M_e, ∑ uS ∈ annFinset P_eS, simpleChar u uS A B x₀ y₀ ε) =
          simpleChar e eStar A B x₀ y₀ ε +
          simpleChar 0 eStar A B x₀ y₀ ε +
          simpleChar e 0 A B x₀ y₀ ε +
          simpleChar 0 0 A B x₀ y₀ ε) ∧
      (letI : AddAction (ZMod 2) (Fin 3) := b2AddAction
       let eS1 : ZMod 2 →ₗ[ZMod 2] ZMod 2 := LinearMap.id
       simpleDim (ZMod 2) (Fin 3) 0 0 = 2 ∧
       simpleDim (ZMod 2) (Fin 3) 1 0 = 1 ∧
       simpleDim (ZMod 2) (Fin 3) 0 eS1 = 1 ∧
       simpleDim (ZMod 2) (Fin 3) 1 eS1 = 0 ∧
       (simpleDim (ZMod 2) (Fin 3) 0 0) ^ 2 +
         (simpleDim (ZMod 2) (Fin 3) 1 0) ^ 2 +
         (simpleDim (ZMod 2) (Fin 3) 0 eS1) ^ 2 = 6 ∧
       modTrace (convOne (ZMod 2) (Fin 3)) ⊥ ⊤ 0 = 2 ∧
       modTrace (convOne (ZMod 2) (Fin 3)) ⊥ ⊥ 1 = 3 ∧
       modTrace (convOne (ZMod 2) (Fin 3)) ⊤ ⊤ 0 = 3) ∧
      (letI : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
       let M : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := stab (ZMod 2 × ZMod 2) (1 : Fin 3)
       M ≠ ⊥ ∧ M ≠ ⊤ ∧
       (memFinset M).card * (annFinset (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2))).card = 2 ∧
       modTrace (convOne (ZMod 2 × ZMod 2) (Fin 3)) M ⊤ 0 = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E X _ _ _ _ _ _ _ e eStar A B x₀ y₀ ε heStar he heStar_ne
    exact part7_quotient_realization e eStar A B x₀ y₀ ε heStar he heStar_ne
  · let _ : AddAction (ZMod 2) (Fin 3) := b2AddAction
    refine ⟨b2_simpleDim_0_0, b2_simpleDim_1_0, b2_simpleDim_0_id, b2_simpleDim_1_id, ?_,
      b2_modTrace_bot_top_0, b2_modTrace_bot_bot_1, b2_modTrace_top_top_0⟩
    rw [b2_simpleDim_0_0, b2_simpleDim_1_0, b2_simpleDim_0_id]
    norm_num
  · let _ : AddAction (ZMod 2 × ZMod 2) (Fin 3) := rank2AddAction
    refine ⟨rank2_M_ne_bot, rank2_M_ne_top, ?_, rank2_modTrace_M_top_0⟩
    rw [rank2_memFinset_M_card, rank2_annFinset_top_card]

end OMA.S_arxiv_2510_21499.Part7

end Part7Section


theorem OMA.solution : type_of% @OMA.S_arxiv_2510_21499.main :=
  ⟨OMA.S_arxiv_2510_21499.Part1.part1_conv_algebra_assoc_unit,
   OMA.S_arxiv_2510_21499.Part2.part2_lusztig_thm16_positivity,
   OMA.S_arxiv_2510_21499.Part3.part3_trace_formula_and_independence,
   OMA.S_arxiv_2510_21499.Part4.part4_fbar_fourier_iso,
   OMA.S_arxiv_2510_21499.Part5.part5_ideal_decomp_and_fbar_trace,
   OMA.S_arxiv_2510_21499.Part6.part6_center_simplicity_and_thm62,
   OMA.S_arxiv_2510_21499.Part7.part7_quotient_and_classical_cells⟩
