/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Synthia Cipher (@scipher888), statement commit c101fe8c33083fe67cd993dca4d16fd9416bda52, based on the MathOverflow question by Mare (https://mathoverflow.net/questions/303069).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #182331.
Source: https://github.com/xor2k/open-math-agents/blob/e710846a124a984659ac6f02c0c1d89460cf2878/proofs/mo-303069.lean
Source commit: e710846a124a984659ac6f02c0c1d89460cf2878
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_303069
import Mathlib
open OMA.S_mo_303069 CategoryTheory CategoryTheory.Abelian

namespace TriangularCounterexample

private abbrev Mat := Matrix (Fin 2) (Fin 2) (ZMod 2)
private abbrev triangular : Subalgebra (ZMod 2) Mat :=
  Matrix.blockTriangularSubalgebra (ZMod 2) (ZMod 2)
    (OrderDual.toDual : Fin 2 → (Fin 2)ᵒᵈ)
private abbrev A := ↥triangular

private instance (m : Mat) : Decidable (m ∈ triangular) :=
  Matrix.decidableBlockTriangular
private instance : Fintype A := Subtype.fintype _
private instance : DecidableEq A := Subtype.instDecidableEq

private def p : A := ⟨!![1, 0; 0, 0], by decide⟩
private def q : A := ⟨!![0, 0; 0, 1], by decide⟩
private def n : A := ⟨!![0, 0; 1, 0], by decide⟩

private lemma pq_sum : p + q = 1 := by decide
private lemma pp : p * p = p := by decide
private lemma qq : q * q = q := by decide
private lemma np : n * p = n := by decide
private lemma qn : q * n = n := by decide
private lemma nq : n * q = 0 := by decide
private lemma pq : p * q = 0 := by decide
private lemma qp : q * p = 0 := by decide
private lemma qnq : q * (n + q) = n + q := by simp [mul_add, qn, qq]

private lemma p_mul (a : A) : p * a = 0 ∨ p * a = p :=
  (by decide : ∀ a : A, p * a = 0 ∨ p * a = p) a
private lemma q_mul (a : A) : q * a = 0 ∨ q * a = n ∨ q * a = q ∨ q * a = n + q :=
  (by decide : ∀ a : A, q * a = 0 ∨ q * a = n ∨ q * a = q ∨ q * a = n + q) a
private lemma q_mul_column (a : A) : q * (a * p) = 0 ∨ q * (a * p) = n :=
  (by decide : ∀ a : A, q * (a * p) = 0 ∨ q * (a * p) = n) a
private lemma n_mul (a : A) : n * a = 0 ∨ n * a = n :=
  (by decide : ∀ a : A, n * a = 0 ∨ n * a = n) a
private lemma mul_nq (a : A) :
    (a * n = 0 ∧ a * q = 0) ∨ (a * n = n ∧ a * q = q) :=
  (by decide : ∀ a : A, (a * n = 0 ∧ a * q = 0) ∨ (a * n = n ∧ a * q = q)) a
private lemma n_ne_zero : n ≠ 0 := by decide
private lemma mul_p_ne_q (a : A) : a * p ≠ q := (by decide : ∀ a : A, a * p ≠ q) a

private abbrev P : Submodule A A := (LinearMap.toSpanSingleton A A p).range
private abbrev Q : Submodule A A := (LinearMap.toSpanSingleton A A q).range

private lemma p_mem : p ∈ P := ⟨1, one_mul p⟩
private lemma n_mem : n ∈ P := ⟨n, np⟩
private lemma q_notMem : q ∉ P := fun ⟨a, ha⟩ => mul_p_ne_q a ha
private lemma n_mul_mem_column (a : A) : n * a ∈ P := by
  rcases n_mul a with h | h
  · rw [h]
    exact P.zero_mem
  · rw [h]
    exact n_mem

private def qQ : Q := ⟨q, ⟨1, one_mul q⟩⟩

private lemma eq_zero_or_q (x : Q) : x = 0 ∨ x = qQ := by
  obtain ⟨a, ha⟩ := x.property
  rcases mul_nq a with h | h
  · exact Or.inl (Subtype.ext (ha.symm.trans h.2))
  · exact Or.inr (Subtype.ext (ha.symm.trans h.2))

private def arrowInclusion : Q →ₗ[A] A :=
  (LinearMap.toSpanSingleton A A n).comp Q.subtype

private lemma arrowInclusion_at_q : arrowInclusion qQ = n := qn

variable {M : Type} [AddCommGroup M] [Module A M]

private lemma injective_from_Q (f : Q →ₗ[A] M) (hf : f qQ ≠ 0) : Function.Injective f := by
  intro x y he
  rcases eq_zero_or_q x with rfl | rfl <;> rcases eq_zero_or_q y with rfl | rfl
  · rfl
  · rw [map_zero] at he
    exact (hf he.symm).elim
  · rw [map_zero] at he
    exact (hf he).elim
  · rfl

private lemma arrowInclusion_injective : Function.Injective arrowInclusion :=
  injective_from_Q (M := A) arrowInclusion (by rw [arrowInclusion_at_q]; exact n_ne_zero)

private lemma exists_arrow_preimage [Module.Injective A M] (y : M) (hy : q • y = y) :
    ∃ x : M, n • x = y := by
  let g : Q →ₗ[A] M := (LinearMap.toSpanSingleton A M y).comp Q.subtype
  obtain ⟨h, hh⟩ := Module.Injective.out (R := A) (Q := M) (X := ↥Q) (Y := A)
    arrowInclusion arrowInclusion_injective g
  refine ⟨h 1, ?_⟩
  have he := hh qQ
  rw [arrowInclusion_at_q] at he
  change h n = q • y at he
  rw [← h.map_smul]
  change h (n * 1) = y
  rwa [mul_one, ← hy]

private lemma ideal_map_mul {L : Ideal A} (g : L →ₗ[A] M)
    (a b : A) (hb : b ∈ L) :
    g ⟨a * b, L.mul_mem_left a hb⟩ = a • g ⟨b, hb⟩ :=
  g.map_smul a ⟨b, hb⟩

private lemma injective_of_arrow
    (surj : ∀ y : M, q • y = y → ∃ x : M, n • x = y) :
    Module.Injective A M := by
  classical
  apply Module.Baer.iff_injective.mp
  intro L g
  -- Prescribe the value on the first diagonal idempotent and its arrow.
  obtain ⟨x, hx, hp, hn⟩ :
      ∃ x : M, p • x = x ∧ (∀ h : p ∈ L, g ⟨p, h⟩ = x) ∧
        (∀ h : n ∈ L, g ⟨n, h⟩ = n • x) := by
    by_cases h : p ∈ L
    · refine ⟨g ⟨p, h⟩, ?_, fun _ => rfl, fun hn => ?_⟩
      · simpa only [pp] using (ideal_map_mul g p p h).symm
      · simpa only [np] using ideal_map_mul g n p h
    · by_cases hn : n ∈ L
      · obtain ⟨x, hx⟩ := surj (g ⟨n, hn⟩)
          (by simpa only [qn] using (ideal_map_mul g q n hn).symm)
        refine ⟨p • x, by rw [← mul_smul, pp], fun hp => (h hp).elim, fun _ => ?_⟩
        rw [← mul_smul, np, hx]
      · exact ⟨0, smul_zero _, fun hp => (h hp).elim, fun hn' => (hn hn').elim⟩
  -- Prescribe the second diagonal value compatibly with the value on the arrow.
  obtain ⟨y, hy, hq, hnq⟩ :
      ∃ y : M, q • y = y ∧ (∀ h : q ∈ L, g ⟨q, h⟩ = y) ∧
        (∀ h : n + q ∈ L, g ⟨n + q, h⟩ = n • x + y) := by
    by_cases h : q ∈ L
    · refine ⟨g ⟨q, h⟩, ?_, fun _ => rfl, fun hsum => ?_⟩
      · simpa only [qq] using (ideal_map_mul g q q h).symm
      · have h' : n ∈ L := by simpa only [add_sub_cancel_right] using L.sub_mem hsum h
        rw [← hn h']
        exact g.map_add ⟨n, h'⟩ ⟨q, h⟩
    · by_cases hsum : n + q ∈ L
      · refine ⟨g ⟨n + q, hsum⟩ - n • x, ?_, fun hq => (h hq).elim, fun _ => ?_⟩
        · rw [smul_sub, ← mul_smul q n, qn]
          rw [← ideal_map_mul g q (n + q) hsum]
          simp only [qnq]
        · abel
      · exact ⟨0, smul_zero _, fun hq => (h hq).elim, fun hsum' => (hsum hsum').elim⟩
  have hpx : p • (x + y) = x := by rw [smul_add, hx, ← hy, ← mul_smul, pq, zero_smul, add_zero]
  have hqy : q • (x + y) = y := by rw [smul_add, ← hx, ← mul_smul, qp, zero_smul, zero_add, hy]
  have hnx : n • (x + y) = n • x := by
    rw [smul_add, ← hy, ← mul_smul, nq, zero_smul, add_zero]
  refine ⟨LinearMap.toSpanSingleton A M (x + y), fun a ha => ?_⟩
  have hp' : ∀ h : p * a ∈ L, (p * a) • (x + y) = g ⟨p * a, h⟩ := by
    rcases p_mul a with h | h <;> rw [h] <;> intro hm
    · exact (zero_smul _ _).trans g.map_zero.symm
    · exact hpx.trans (hp hm).symm
  have hq' : ∀ h : q * a ∈ L, (q * a) • (x + y) = g ⟨q * a, h⟩ := by
    rcases q_mul a with h | h | h | h <;> rw [h] <;> intro hm
    · exact (zero_smul _ _).trans g.map_zero.symm
    · exact hnx.trans (hn hm).symm
    · exact hqy.trans (hq hm).symm
    · rw [add_smul, hnx, hqy, hnq hm]
  have ha' : p * a + q * a = a := by rw [← add_mul, pq_sum, one_mul]
  have hs : (⟨p * a, L.mul_mem_left p ha⟩ : L) + ⟨q * a, L.mul_mem_left q ha⟩ = ⟨a, ha⟩ :=
    Subtype.ext ha'
  change a • (x + y) = g ⟨a, ha⟩
  rw [← hs, map_add, ← hp', ← hq', ← add_smul, ha']

private instance : Module.Projective A P := by
  refine Module.Projective.of_split P.subtype (LinearMap.toSpanSingleton A A p).rangeRestrict ?_
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (x : A) * p = x
  obtain ⟨a, ha⟩ := x.property
  change a * p = (x : A) at ha
  rw [← ha, mul_assoc, pp]

private instance : Module.Injective A P := by
  apply injective_of_arrow
  intro y hy
  obtain ⟨a, ha⟩ := y.property
  change a * p = (y : A) at ha
  have he := congrArg Subtype.val hy
  change q * (y : A) = (y : A) at he
  rw [← ha] at he
  rcases q_mul_column a with h | h
  · refine ⟨0, Subtype.ext ?_⟩
    change n * 0 = (y : A)
    exact (mul_zero n).trans (h.symm.trans (he.trans ha))
  · refine ⟨⟨p, p_mem⟩, Subtype.ext ?_⟩
    change n * p = (y : A)
    exact np.trans (h.symm.trans (he.trans ha))

private lemma trace_eq_column : traceProjInj A = P := by
  unfold traceProjInj
  apply le_antisymm
  · refine iSup_le fun I => iSup_le fun instG => iSup_le fun instM =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun inj => iSup_le fun f => ?_
    rintro a ⟨x, rfl⟩
    have hp : p * f x ∈ P := by
      rcases p_mul (f x) with h | h
      · rw [h]
        exact P.zero_mem
      · rw [h]
        exact p_mem
    have hq : q * f x ∈ P := by
      obtain ⟨y, hy⟩ := exists_arrow_preimage (q • x) (by rw [← mul_smul, qq])
      have he := congrArg f hy
      rw [f.map_smul, f.map_smul] at he
      change n * f y = q * f x at he
      rw [← he]
      exact n_mul_mem_column (f y)
    simpa only [← add_mul, pq_sum, one_mul] using P.add_mem hp hq
  · have h : P.subtype.range = P := Submodule.range_subtype _
    rw [← h]
    exact le_iSup_of_le (↥P) (le_iSup_of_le (inferInstance : AddCommGroup P)
      (le_iSup_of_le (inferInstance : Module A P)
        (le_iSup_of_le (inferInstance : Module.Finite A P)
          (le_iSup_of_le (inferInstance : Module.Projective A P)
            (le_iSup_of_le (inferInstance : Module.Injective A P) (le_iSup _ P.subtype))))))

private lemma quotient_not_injective : ¬ Module.Injective A (A ⧸ traceProjInj A) := by
  intro h
  let T := traceProjInj A
  have hq : q • T.mkQ q = T.mkQ q := by
    rw [← map_smul]
    change T.mkQ (q * q) = _
    rw [qq]
  obtain ⟨x, hx⟩ := exists_arrow_preimage (T.mkQ q) hq
  obtain ⟨a, rfl⟩ := T.mkQ_surjective x
  rw [← map_smul] at hx
  have hn : n * a ∈ T := by
    change n * a ∈ traceProjInj A
    rw [trace_eq_column]
    exact n_mul_mem_column a
  have hq0 : T.mkQ q = 0 := hx.symm.trans ((Submodule.Quotient.mk_eq_zero T).2 hn)
  have hmem : q ∈ traceProjInj A := (Submodule.Quotient.mk_eq_zero T).1 hq0
  rw [trace_eq_column] at hmem
  exact q_notMem hmem

private lemma injective_quotient_of_injective [Module.Injective A M] (B : Submodule A M) :
    Module.Injective A (M ⧸ B) := by
  apply injective_of_arrow
  intro y hy
  obtain ⟨x, rfl⟩ := B.mkQ_surjective y
  obtain ⟨z, hz⟩ := exists_arrow_preimage (q • x) (by rw [← mul_smul, qq])
  refine ⟨B.mkQ z, ?_⟩
  rwa [← map_smul, hz, map_smul]

private lemma exists_embedding_or_injective [IsSimpleModule A M] :
    Module.Injective A M ∨ ∃ f : M →ₗ[A] P, Function.Injective f := by
  classical
  by_cases h : ∀ s : M, q • s = 0
  · exact Or.inl (injective_of_arrow fun y hy => ⟨0, (smul_zero n).trans ((h y).symm.trans hy)⟩)
  · push Not at h
    obtain ⟨s, hs⟩ := h
    let g : Q →ₗ[A] M := (LinearMap.toSpanSingleton A M s).comp Q.subtype
    have hg : g qQ = q • s := rfl
    have hsurj : Function.Surjective g := by
      apply LinearMap.range_eq_top.mp
      rcases eq_bot_or_eq_top g.range with hbot | htop
      · exact (hs (by simpa [hg, hbot] using LinearMap.mem_range_self g qQ)).elim
      · exact htop
    have hinj : Function.Injective g := injective_from_Q g (by rwa [hg])
    let i : Q →ₗ[A] P := arrowInclusion.codRestrict P (fun x => by
      rcases eq_zero_or_q x with rfl | rfl
      · rw [map_zero]
        exact P.zero_mem
      · rw [arrowInclusion_at_q]
        exact n_mem)
    have hi : Function.Injective i := fun _ _ he =>
      arrowInclusion_injective (congrArg Subtype.val he)
    let e := LinearEquiv.ofBijective g ⟨hinj, hsurj⟩
    exact Or.inr ⟨i.comp e.symm.toLinearMap, hi.comp e.symm.injective⟩

private def twoTerms (X Y : Type) (i : Fin 2) : Type :=
  match i.val with
  | 0 => X
  | _ + 1 => Y

private abbrev twoGroups (X Y : Type) [AddCommGroup X] [AddCommGroup Y] :
    (i : Fin 2) → AddCommGroup (twoTerms X Y i)
  | ⟨0, _⟩ => ‹AddCommGroup X›
  | ⟨_ + 1, _⟩ => ‹AddCommGroup Y›

private abbrev twoModules (R X Y : Type) [Ring R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] :
    (i : Fin 2) → @Module R (twoTerms X Y i) _ (twoGroups X Y i).toAddCommMonoid
  | ⟨0, _⟩ => ‹Module R X›
  | ⟨_ + 1, _⟩ => ‹Module R Y›

private lemma domDim_ge_one {R M N : Type} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    [Module.Injective R N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    (1 : ℕ∞) ≤ domDim R M := by
  unfold domDim
  refine le_iSup_of_le 1 (le_iSup_of_le ?_ le_rfl)
  let C := N ⧸ f.range
  refine ⟨twoTerms M C, twoGroups M C, twoModules R M C, fun _ => N,
    fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance, ?_, ?_,
    ⟨LinearEquiv.refl R M⟩, ?_⟩
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact f
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact f.range.mkQ
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact ⟨hf, f.range.mkQ_surjective, Submodule.ker_mkQ _⟩

local instance : HasExt.{0} (ModuleCat.{0} A) :=
  hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)

-- The quotient of an injective module is injective, so each injective resolution
-- can be taken to have length at most one.
private lemma ext_vanish (X Y : ModuleCat.{0} A) (k : ℕ) (hk : 1 < k) :
    Subsingleton (Ext.{0} X Y k) := by
  obtain ⟨I, hI, f, hf⟩ := EnoughInjectives.presentation Y
  have : Module.Injective A I := Module.injective_module_of_injective_object A I
  have : Module.Injective A (I ⧸ f.hom.range) := injective_quotient_of_injective f.hom.range
  have : Injective (ModuleCat.of A (I ⧸ f.hom.range)) :=
    Module.injective_object_of_injective_module A (I ⧸ f.hom.range)
  let S : ShortComplex (ModuleCat.{0} A) :=
    ModuleCat.shortComplexOfCompEqZero _ _ f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S f.hom.exact_map_mkQ_range
    ((ModuleCat.mono_iff_injective f).mp hf) (Submodule.mkQ_surjective _)
  have h₃ : HasInjectiveDimensionLT S.X₃ 1 := by
    change HasInjectiveDimensionLT (ModuleCat.of A (I ⧸ f.hom.range)) 1
    infer_instance
  have h₂ : HasInjectiveDimensionLT S.X₂ 2 := by
    change HasInjectiveDimensionLT I 2
    infer_instance
  have hdim : HasInjectiveDimensionLT Y 2 := hS.hasInjectiveDimensionLT_X₁ 1 h₃ h₂
  exact HasInjectiveDimensionLT.subsingleton Y 2 k hk X

private lemma leftGlobalDim_le_one : leftGlobalDim A ≤ 1 := by
  unfold leftGlobalDim
  refine iSup_le fun X => iSup_le fun Y => iSup_le fun k => iSup_le fun h => ?_
  change (k : ℕ∞) ≤ ((1 : ℕ) : ℕ∞)
  apply ENat.natCast_le_natCast.mpr
  by_contra! hlt
  exact (not_nontrivial_iff_subsingleton.mpr (ext_vanish X Y k hlt)) h

private lemma injDim_le_of_vanishing (Y : ModuleCat.{0} A) (d : ℕ)
    (h : ∀ X k, d < k → Subsingleton (Ext.{0} X Y k)) : injDim A Y ≤ (d : ℕ∞) := by
  unfold injDim
  refine iSup_le fun X => iSup_le fun k => iSup_le fun hne => ENat.natCast_le_natCast.mpr ?_
  by_contra! hlt
  exact (not_nontrivial_iff_subsingleton.mpr (h X k hlt)) hne

private lemma simple_contribution [IsSimpleModule A M] :
    injDim A (ModuleCat.of A M) - domDim A M = 0 := by
  apply tsub_eq_zero_iff_le.mpr
  rcases exists_embedding_or_injective (M := M) with hi | ⟨f, hf⟩
  · have := Module.injective_object_of_injective_module A M
    have hz : injDim A (ModuleCat.of A M) ≤ (0 : ℕ∞) := by
      apply injDim_le_of_vanishing _ 0
      intro X k hk
      have hdim : HasInjectiveDimensionLT (ModuleCat.of A M) 1 := inferInstance
      exact HasInjectiveDimensionLT.subsingleton (ModuleCat.of A M) 1 k hk X
    exact hz.trans bot_le
  · exact (injDim_le_of_vanishing _ 1 (fun X k hk => ext_vanish X _ k hk)).trans
      (domDim_ge_one (R := A) (M := M) (N := ↥P) f hf)

private lemma quotient_injDim : injDim A (ModuleCat.of A (A ⧸ traceProjInj A)) = 1 := by
  refine le_antisymm (injDim_le_of_vanishing _ 1 (fun X k hk => ext_vanish X _ k hk)) ?_
  by_contra! h
  apply quotient_not_injective
  apply (Module.injective_iff_injective_object _ _).mpr
  apply injective_iff_subsingleton_ext_one.mpr
  intro X
  by_contra! hn
  have hle : (1 : ℕ∞) ≤ injDim A (ModuleCat.of A (A ⧸ traceProjInj A)) := by
    unfold injDim
    exact le_iSup_of_le X (le_iSup_of_le 1 (le_iSup_of_le hn le_rfl))
  exact (not_le_of_gt h) hle

end TriangularCounterexample

open TriangularCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303069.main) := by
  intro h
  have hg : leftGlobalDim A < ⊤ := leftGlobalDim_le_one.trans_lt (by simp)
  have he := h (ZMod 2) A hg
  rw [quotient_injDim] at he
  apply (one_ne_zero : (1 : ℕ∞) ≠ 0)
  rw [he]
  simp only [simple_contribution]
  exact bot_unique (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_const_le)
