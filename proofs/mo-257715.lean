import OMAStatements.S_mo_257715
import Mathlib

namespace OMA_H_S
open OMA.S_mo_257715 TrivSqZeroExt

lemma unit_iff {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] (a : TrivSqZeroExt k M) : IsUnit a ↔ a.fst ≠ 0 := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]

lemma loc {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] : IsLocalRing (TrivSqZeroExt k M) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [unit_iff, unit_iff]
  by_cases h : a.fst = 0
  · right; simp [h]
  · left; exact h

lemma art {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] [Module.Finite k M] : IsArtinianRing (TrivSqZeroExt k M) := by
  have : Module.Finite k (TrivSqZeroExt k M) :=
    inferInstanceAs (Module.Finite k (k × M))
  exact IsArtinianRing.of_finite k _

end OMA_H_S

open OMA.S_mo_257715 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_257715.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    have h : MulAction.stabilizer Rˣ (0 : R) = ⊤ := by
      ext u; simp [MulAction.mem_stabilizer_iff, Units.smul_def]
    exact ⟨(MulEquiv.subgroupCongr h).trans Subgroup.topEquiv, fun u => rfl⟩
  · intro k _
    refine ⟨OMA_H_S.loc, OMA_H_S.loc, OMA_H_S.art, OMA_H_S.art, ?_, ?_⟩
    · have hu : IsUnit (1 + inr 1 : DualNum k) := by
        rw [OMA_H_S.unit_iff]; simp
      refine ⟨hu.unit, ?_, mul_zero _⟩
      intro h
      have := congrArg (fun v : (DualNum k)ˣ => (v : DualNum k).snd) h
      simp at this
    · constructor
      · intro a b h
        have h' := Subtype.ext_iff.mp h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨h1, h2⟩ := h'
        have a1 := congrArg TrivSqZeroExt.fst h1
        have a2 := congrArg TrivSqZeroExt.snd h1
        have a3 := congrArg TrivSqZeroExt.snd h2
        simp [triProj1, triProj2] at a1 a2 a3
        exact TrivSqZeroExt.ext a1 (Prod.ext a2 a3)
      · rintro ⟨⟨p, q⟩, h⟩
        change p.fst = q.fst at h
        refine ⟨inl p.fst + inr (p.snd, q.snd), ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · apply TrivSqZeroExt.ext <;> simp [triProj1]
        · apply TrivSqZeroExt.ext <;> simp [triProj2, h]
  · intro k _ ⟨a, ha⟩ hL1 hL2 hH1 hH2
    have key : ∃ x y : OrbitQuot (TriDual k), x ≠ y ∧
        orbitMap (triProj1 k).toRingHom x = orbitMap (triProj1 k).toRingHom y ∧
        orbitMap (triProj2 k).toRingHom x = orbitMap (triProj2 k).toRingHom y := by
      have mem : ∀ v : k × k, (inr v : TriDual k) ∈ IsLocalRing.maximalIdeal (TriDual k) := by
        intro v
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, OMA_H_S.unit_iff]
        simp
      refine ⟨Quotient.mk _ ⟨inr (1, 1), mem _⟩, Quotient.mk _ ⟨inr (1, (a : k)), mem _⟩, ?_, ?_, ?_⟩
      · intro h
        obtain ⟨u, hu⟩ := Quotient.exact h
        have hs := congrArg TrivSqZeroExt.snd hu
        simp [TrivSqZeroExt.snd_mul] at hs
        apply ha
        apply Units.ext
        rw [Units.val_one, ← hs.2, hs.1]
      · apply Quotient.sound
        refine ⟨1, ?_⟩
        rw [Units.val_one, one_mul]
        apply TrivSqZeroExt.ext <;> simp [triProj1]
      · apply Quotient.sound
        have hu : IsUnit (inl (a : k) : DualNum k) := by
          rw [OMA_H_S.unit_iff]; simp
        refine ⟨hu.unit, ?_⟩
        change (inl (a : k) : DualNum k) * (triProj2 k) (inr (1, 1)) = (triProj2 k) (inr (1, (a : k)))
        apply TrivSqZeroExt.ext <;> simp [triProj2, TrivSqZeroExt.snd_mul]
    refine ⟨key, ?_⟩
    intro I _ _ A _ _ t _ ht ⟨φD, φT, hs, hc, hD, h1, h2⟩
    obtain ⟨x, y, hne, e1, e2⟩ := key
    obtain ⟨⟨i, f⟩, rfl⟩ := hs x
    obtain ⟨⟨j, g⟩, rfl⟩ := hs y
    obtain ⟨m, him, hjm⟩ := directed_of (· ≤ ·) i j
    rw [← hc him f] at hne e1 e2
    rw [← hc hjm g] at hne e1 e2
    generalize f.comp (t him) = f' at hne e1 e2
    generalize g.comp (t hjm) = g' at hne e1 e2
    have d1 := hD ⟨m, (triProj1 k).comp f'⟩ ⟨m, (triProj1 k).comp g'⟩
      (by rw [h1 ⟨m, f'⟩, h1 ⟨m, g'⟩]; exact e1)
    have d2 := hD ⟨m, (triProj2 k).comp f'⟩ ⟨m, (triProj2 k).comp g'⟩
      (by rw [h2 ⟨m, f'⟩, h2 ⟨m, g'⟩]; exact e2)
    obtain ⟨l1, a1, _, q1⟩ := d1
    obtain ⟨l2, a2, _, q2⟩ := d2
    obtain ⟨l, b1, b2⟩ := directed_of (· ≤ ·) l1 l2
    have hml : m ≤ l := le_trans a1 b1
    have key2 : f'.comp (t hml) = g'.comp (t hml) := by
      apply AlgHom.ext
      intro z
      have r1 : (triProj1 k) (f' (t hml z)) = (triProj1 k) (g' (t hml z)) := by
        have := DFunLike.congr_fun q1 (t b1 z)
        simp only [AlgHom.comp_apply] at this
        have c := DFunLike.congr_fun (ht a1 b1) z
        simp only [AlgHom.comp_apply] at c
        rwa [c] at this
      have r2 : (triProj2 k) (f' (t hml z)) = (triProj2 k) (g' (t hml z)) := by
        have := DFunLike.congr_fun q2 (t b2 z)
        simp only [AlgHom.comp_apply] at this
        have c := DFunLike.congr_fun (ht a2 b2) z
        simp only [AlgHom.comp_apply] at c
        rwa [c] at this
      have a1' := congrArg TrivSqZeroExt.fst r1
      have a2' := congrArg TrivSqZeroExt.snd r1
      have a3' := congrArg TrivSqZeroExt.snd r2
      simp [triProj1, triProj2] at a1' a2' a3'
      exact TrivSqZeroExt.ext a1' (Prod.ext a2' a3')
    apply hne
    rw [← hc hml f', ← hc hml g', key2]
