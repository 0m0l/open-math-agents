/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Synthia Cipher (@scipher888), statement commit 0df74cb05ac171e6db212f1b7f4f349d855224db, based on the MathOverflow question (https://mathoverflow.net/questions/369683).
Proof adapted from Michael Siebert (@xor2k), lefttosolve2/open-math-agents PR #182583.
Source: https://github.com/xor2k/open-math-agents/blob/7aa1f73c0d75169aaf796bb122c88ccfd88e4965/proofs/mo-369683.lean
Source commit: 7aa1f73c0d75169aaf796bb122c88ccfd88e4965
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_369683
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

open CategoryTheory CategoryTheory.Abelian DirectSum
open OMA.S_mo_369683

namespace OMA

noncomputable section

private local instance : VAdd ℕ ℤ := ⟨fun i j => (i : ℤ) + j⟩

private theorem nat_vadd (i : ℕ) (j : ℤ) : i +ᵥ j = (i : ℤ) + j := rfl

section Filtered

variable {A : Type} [Ring A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]

/-- An exhaustive nonnegative filtration compatible with the grading of the ring. -/
private structure Filtration (𝒜 : ℕ → AddSubgroup A) (M : Type)
    [AddCommGroup M] [Module A M] where
  group : ℤ → AddSubgroup M
  mono : Monotone group
  exhaust : ∀ x : M, ∃ n, x ∈ group n
  neg : ∀ {n}, n < 0 → group n = ⊥
  smul_mem : ∀ {i j} {a : A} {x : M}, a ∈ 𝒜 i → x ∈ group j →
    a • x ∈ group (i +ᵥ j)

namespace Filtration

variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
variable (F : Filtration 𝒜 M) (G : Filtration 𝒜 N)

private def lower (j : ℤ) : AddSubgroup (F.group j) :=
  (F.group (j - 1)).comap (F.group j).subtype

private abbrev Piece (j : ℤ) := (F.group j) ⧸ F.lower j

private abbrev Gr := ⨁ j, F.Piece j

private abbrev cls (j : ℤ) : F.group j →+ F.Piece j := QuotientAddGroup.mk' (F.lower j)

omit [GradedRing 𝒜] in
private theorem cls_surjective (j : ℤ) : Function.Surjective (F.cls j) :=
  QuotientAddGroup.mk'_surjective _

omit [GradedRing 𝒜] in
private theorem cls_eq_zero {j : ℤ} (x : F.group j) :
    F.cls j x = 0 ↔ (x : M) ∈ F.group (j - 1) :=
  QuotientAddGroup.eq_zero_iff _

omit [GradedRing 𝒜] in
private theorem piece_eq_zero {j : ℤ} (hj : j < 0) (x : F.Piece j) : x = 0 := by
  obtain ⟨x, rfl⟩ := F.cls_surjective j x
  have hx : (x : M) = 0 := by simpa [F.neg hj] using x.property
  exact (F.cls_eq_zero x).mpr (hx ▸ (F.group (j - 1)).zero_mem)

private def smulGroup {i : ℕ} (a : 𝒜 i) (j : ℤ) : F.group j →+ F.group (i +ᵥ j) where
  toFun x := ⟨(a : A) • (x : M), F.smul_mem a.2 x.2⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

private def smulPiece {i : ℕ} (a : 𝒜 i) (j : ℤ) : F.Piece j →+ F.Piece (i +ᵥ j) :=
  QuotientAddGroup.lift (F.lower j) ((F.cls (i +ᵥ j)).comp (F.smulGroup a j)) (by
    intro x hx
    apply (F.cls_eq_zero (F.smulGroup a j x)).mpr
    have h := F.smul_mem (j := j - 1) a.2 hx
    rwa [nat_vadd, ← add_sub_assoc, ← nat_vadd] at h)

omit [GradedRing 𝒜] in
private theorem smulPiece_cls {i : ℕ} (a : 𝒜 i) (j : ℤ) (x : F.group j) :
    F.smulPiece a j (F.cls j x) = F.cls (i +ᵥ j) (F.smulGroup a j x) := rfl

omit [GradedRing 𝒜] in
private theorem cls_heq {u v : ℤ} (z : F.group u) (w : F.group v)
    (h : u = v) (hw : (z : M) = w) : HEq (F.cls u z) (F.cls v w) := by
  subst v
  exact heq_of_eq (congrArg (F.cls u) (Subtype.ext hw))

private instance : DirectSum.Gmodule (fun i => 𝒜 i) F.Piece where
  smul {i j} a x := F.smulPiece a j x
  one_smul x := by
    obtain ⟨j, x⟩ := x
    obtain ⟨x, rfl⟩ := F.cls_surjective j x
    have h : (0 : ℕ) +ᵥ j = j := by simp [nat_vadd]
    refine Sigma.ext h ?_
    change HEq (F.cls _ (F.smulGroup (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0) j x))
      (F.cls j x)
    exact F.cls_heq _ _ h (one_smul A (x : M))
  mul_smul a b x := by
    obtain ⟨i, a⟩ := a
    obtain ⟨k, b⟩ := b
    obtain ⟨j, x⟩ := x
    obtain ⟨x, rfl⟩ := F.cls_surjective j x
    have h : (i + k) +ᵥ j = i +ᵥ (k +ᵥ j) := by simp [nat_vadd, add_assoc]
    refine Sigma.ext h ?_
    change HEq (F.cls _ (F.smulGroup (i := i + k)
      ⟨(a : A) * (b : A), SetLike.mul_mem_graded a.2 b.2⟩ j x))
      (F.cls _ (F.smulGroup a _ (F.smulGroup b j x)))
    exact F.cls_heq _ _ h (mul_smul (a : A) (b : A) (x : M))
  smul_add a := (F.smulPiece a _).map_add
  smul_zero a := (F.smulPiece a _).map_zero
  add_smul a b x := by
    obtain ⟨x, rfl⟩ := F.cls_surjective _ x
    change F.cls _ (F.smulGroup (a + b) _ x) =
      F.cls _ (F.smulGroup a _ x) + F.cls _ (F.smulGroup b _ x)
    rw [← map_add]
    exact congrArg (F.cls _) (Subtype.ext (add_smul (a : A) (b : A) (x : M)))
  zero_smul x := by
    obtain ⟨x, rfl⟩ := F.cls_surjective _ x
    change F.cls _ (F.smulGroup 0 _ x) = 0
    rw [← map_zero (F.cls (_ +ᵥ _))]
    exact congrArg (F.cls _) (Subtype.ext (zero_smul A (x : M)))

private instance grModule : Module A F.Gr :=
  Module.compHom F.Gr (DirectSum.decomposeRingEquiv 𝒜).toRingHom

private theorem smul_of {i : ℕ} (a : 𝒜 i) (j : ℤ) (x : F.Piece j) :
    (a : A) • DirectSum.of F.Piece j x =
      DirectSum.of F.Piece (i +ᵥ j) (F.smulPiece a j x) := by
  change DirectSum.decompose 𝒜 (a : A) • DirectSum.of F.Piece j x = _
  rw [DirectSum.decompose_coe, DirectSum.Gmodule.of_smul_of]
  rfl

private def linearOfAdd (f : F.Gr →+ N)
    (hf : ∀ (i : ℕ) (j : ℤ) (a : 𝒜 i) (x : F.Piece j),
      f ((a : A) • DirectSum.of F.Piece j x) = (a : A) • f (DirectSum.of F.Piece j x)) :
    F.Gr →ₗ[A] N where
  __ := f
  map_smul' a x := by
    change f (a • x) = a • f x
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb => simp [add_smul, ha, hb]
    | @homogeneous i a =>
      induction x using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => simp [smul_add, hx, hy]
      | of j x => exact hf i j a x

private theorem smul_apply {i : ℕ} (a : 𝒜 i) (j : ℤ) (x : F.Gr) :
    ((a : A) • x) (i +ᵥ j) = F.smulPiece a j (x j) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add]
    change ((a : A) • x) (i +ᵥ j) + ((a : A) • y) (i +ᵥ j) =
      F.smulPiece a j (x j + y j)
    rw [hx, hy, map_add]
  | of k x =>
    rw [F.smul_of]
    by_cases h : k = j
    · subst k
      simp
    · have h' : (i +ᵥ k) ≠ (i +ᵥ j) := by simpa [nat_vadd] using h
      simp [DirectSum.of_apply, h, h']

private def grade (j : ℤ) : AddSubgroup F.Gr := (DirectSum.of F.Piece j).range

private theorem isGraded : IsGradedModule A 𝒜 F.Gr F.grade := by
  constructor
  · let h := DirectSum.map (fun j => (DirectSum.of F.Piece j).codRestrict (F.grade j)
        (fun x => ⟨x, rfl⟩))
    refine ⟨DirectSum.Decomposition.ofAddHom F.grade h ?_ ?_⟩
    · apply DirectSum.addHom_ext
      intro j x
      simp [h]
      rfl
    · apply DirectSum.addHom_ext
      rintro j ⟨y, x, rfl⟩
      simp [h]
      rfl
  · rintro i j a _ ha ⟨x, rfl⟩
    exact ⟨F.smulPiece ⟨a, ha⟩ j x, (F.smul_of ⟨a, ha⟩ j x).symm⟩

private def Respects (f : M →ₗ[A] N) : Prop :=
  ∀ (j : ℤ) (x : M), x ∈ F.group j → f x ∈ G.group j

private def onGroup (f : M →ₗ[A] N) (hf : F.Respects G f) (j : ℤ) :
    F.group j →+ G.group j :=
  (f.toAddMonoidHom.comp (F.group j).subtype).codRestrict _ (fun x => hf j x x.2)

private def onPiece (f : M →ₗ[A] N) (hf : F.Respects G f) (j : ℤ) :
    F.Piece j →+ G.Piece j :=
  QuotientAddGroup.map (F.lower j) (G.lower j) (F.onGroup G f hf j)
    (fun x hx => hf (j - 1) x hx)

omit [GradedRing 𝒜] in
private theorem onPiece_cls (f : M →ₗ[A] N) (hf : F.Respects G f)
    (j : ℤ) (x : F.group j) :
    F.onPiece G f hf j (F.cls j x) = G.cls j (F.onGroup G f hf j x) := rfl

private def onGr (f : M →ₗ[A] N) (hf : F.Respects G f) : F.Gr →ₗ[A] G.Gr :=
  F.linearOfAdd (DirectSum.map (F.onPiece G f hf)) (by
    intro i j a x
    obtain ⟨x, rfl⟩ := F.cls_surjective j x
    simp only [F.smul_of, G.smul_of, DirectSum.map_of, F.smulPiece_cls, G.smulPiece_cls,
      onPiece_cls]
    congr 2
    exact Subtype.ext (f.map_smul (a : A) (x : M)))

private theorem onGr_apply (f : M →ₗ[A] N) (hf : F.Respects G f) (x : F.Gr) (j : ℤ) :
    F.onGr G f hf x j = F.onPiece G f hf j (x j) := DirectSum.map_apply _ _ _

private theorem onGr_of (f : M →ₗ[A] N) (hf : F.Respects G f) (j : ℤ) (x : F.Piece j) :
    F.onGr G f hf (DirectSum.of F.Piece j x) =
      DirectSum.of G.Piece j (F.onPiece G f hf j x) := DirectSum.map_of _ _ _

private def StrictSurj (f : M →ₗ[A] N) : Prop :=
  ∀ (j : ℤ) (y : G.group j), ∃ x : F.group j, f x = (y : N)

omit [GradedRing 𝒜] in
private theorem strict_surjective {f : M →ₗ[A] N} (h : F.StrictSurj G f) :
    Function.Surjective f := by
  intro y
  obtain ⟨j, hj⟩ := G.exhaust y
  obtain ⟨x, hx⟩ := h j ⟨y, hj⟩
  exact ⟨x, hx⟩

private theorem onGr_surjective {f : M →ₗ[A] N} (hf : F.Respects G f)
    (h : F.StrictSurj G f) : Function.Surjective (F.onGr G f hf) := by
  apply (DirectSum.map_surjective _).mpr
  intro j y
  obtain ⟨y, rfl⟩ := G.cls_surjective j y
  obtain ⟨x, hx⟩ := h j y
  exact ⟨F.cls j x, congrArg (G.cls j) (Subtype.ext hx)⟩

private def ker (f : M →ₗ[A] N) : Filtration 𝒜 (LinearMap.ker f) where
  group j := (F.group j).comap (LinearMap.ker f).subtype.toAddMonoidHom
  mono _ _ h := fun _ hx => F.mono h hx
  exhaust x := F.exhaust x
  neg hj := by
    rw [F.neg hj]
    ext x
    change ((x : M) = 0) ↔ x = 0
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  smul_mem ha hx := F.smul_mem ha hx

omit [GradedRing 𝒜] in
private theorem ker_respects (f : M →ₗ[A] N) :
    (F.ker f).Respects F (LinearMap.ker f).subtype := fun _ _ h => h

private theorem ker_onGr_injective (f : M →ₗ[A] N) :
    Function.Injective ((F.ker f).onGr F (LinearMap.ker f).subtype (F.ker_respects f)) := by
  apply (DirectSum.map_injective _).mpr
  intro j
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x, rfl⟩ := (F.ker f).cls_surjective j x
  exact ((F.ker f).cls_eq_zero x).mpr
    ((F.cls_eq_zero ((F.ker f).onGroup F (LinearMap.ker f).subtype
      (F.ker_respects f) j x)).mp hx)

private theorem ker_onGr_exact {f : M →ₗ[A] N} (hf : F.Respects G f)
    (h : F.StrictSurj G f) :
    Function.Exact ((F.ker f).onGr F (LinearMap.ker f).subtype (F.ker_respects f))
      (F.onGr G f hf) := by
  classical
  let k := (F.ker f).onGr F (LinearMap.ker f).subtype (F.ker_respects f)
  let q := F.onGr G f hf
  have hk (j : ℤ) (x : F.Piece j) (hx : F.onPiece G f hf j x = 0) :
      ∃ y : (F.ker f).Piece j,
        (F.ker f).onPiece F (LinearMap.ker f).subtype (F.ker_respects f) j y = x := by
    obtain ⟨x, rfl⟩ := F.cls_surjective j x
    have hx' : f (x : M) ∈ G.group (j - 1) :=
      (G.cls_eq_zero (F.onGroup G f hf j x)).mp hx
    obtain ⟨y, hy⟩ := h (j - 1) ⟨f x, hx'⟩
    let y' : F.group j := ⟨y, F.mono (by omega) y.2⟩
    have hxy : f ((x : M) - y) = 0 := by simp [hy]
    refine ⟨(F.ker f).cls j ⟨⟨(x : M) - y, hxy⟩, (F.group j).sub_mem x.2 y'.2⟩, ?_⟩
    change F.cls j (x - y') = F.cls j x
    rw [map_sub, (F.cls_eq_zero y').mpr y.2, sub_zero]
  have hcomp (j : ℤ) (x : (F.ker f).Piece j) :
      F.onPiece G f hf j
        ((F.ker f).onPiece F (LinearMap.ker f).subtype (F.ker_respects f) j x) = 0 := by
    obtain ⟨x, rfl⟩ := (F.ker f).cls_surjective j x
    apply (G.cls_eq_zero _).mpr
    change f (x : LinearMap.ker f) ∈ G.group (j - 1)
    rw [LinearMap.mem_ker.mp x.val.property]
    exact (G.group _).zero_mem
  intro x
  change q x = 0 ↔ x ∈ Set.range k
  constructor
  · intro hx
    have hzero (j : ℤ) : F.onPiece G f hf j (x j) = 0 := by
      simpa only [q, onGr_apply, DFinsupp.zero_apply] using
        congrArg (fun z : G.Gr => z j) hx
    choose y hy using fun j => hk j (x j) (hzero j)
    refine ⟨∑ j ∈ x.support, DirectSum.of (F.ker f).Piece j (y j), ?_⟩
    simp only [map_sum, k, onGr_of, hy]
    exact DirectSum.sum_support_of x
  · rintro ⟨y, rfl⟩
    ext j
    simpa only [q, k, onGr_apply, DFinsupp.zero_apply] using hcomp j (y j)

private def degreePart (s : F.Gr →ₗ[A] G.Gr) : F.Gr →ₗ[A] G.Gr :=
  F.linearOfAdd (DirectSum.toAddMonoid fun j =>
    (DirectSum.of G.Piece j).comp
      ((DFinsupp.evalAddMonoidHom j).comp (s.toAddMonoidHom.comp (DirectSum.of F.Piece j)))) (by
    intro i j a x
    simp only [F.smul_of, toAddMonoid_of, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, G.smul_of]
    congr 1
    change s (DirectSum.of F.Piece (i +ᵥ j) (F.smulPiece a j x)) (i +ᵥ j) =
      G.smulPiece a j (s (DirectSum.of F.Piece j x) j)
    rw [← F.smul_of, map_smul, G.smul_apply])

private theorem degreePart_of (s : F.Gr →ₗ[A] G.Gr) (j : ℤ) (x : F.Piece j) :
    F.degreePart G s (DirectSum.of F.Piece j x) =
      DirectSum.of G.Piece j (s (DirectSum.of F.Piece j x) j) :=
  DirectSum.toAddMonoid_of _ _ _


private def Lifts (v : F.Gr →ₗ[A] M) : Prop :=
  ∀ (j : ℤ) (x : F.Piece j), ∃ y : F.group j,
    v (DirectSum.of F.Piece j x) = (y : M) ∧ F.cls j y = x

private theorem lifts_mem {v : F.Gr →ₗ[A] M} (hv : F.Lifts v) {j : ℤ}
    (x : F.Gr) (hx : ∀ k > j, x k = 0) : v x ∈ F.group j := by
  classical
  rw [← DirectSum.sum_support_of x, map_sum]
  apply AddSubgroup.sum_mem
  intro k hk
  obtain ⟨y, hy, _⟩ := hv k (x k)
  rw [hy]
  apply F.mono _ y.2
  exact le_of_not_gt (fun h => DFinsupp.mem_support_iff.mp hk (hx k h))

private theorem lifts_bijective {v : F.Gr →ₗ[A] M} (hv : F.Lifts v) :
    Function.Bijective v := by
  classical
  have bound (x : F.Gr) : ∃ n : ℕ, ∀ k > (n : ℤ), x k = 0 := by
    refine ⟨x.support.sup Int.toNat, fun k hk => ?_⟩
    by_contra h
    have := Finset.le_sup (f := Int.toNat) (DFinsupp.mem_support_iff.mpr h)
    omega
  have lowerBound (j : ℤ) (x : F.Gr) (hx : ∀ k > j, x k = 0) :
      ∀ k > j - 1, (x - DirectSum.of F.Piece j (x j)) k = 0 := by
    intro k hk
    by_cases h : k = j
    · subst k
      simp
    · have hlt : j < k := by omega
      simp [DirectSum.of_apply, Ne.symm h, hx k hlt]
  constructor
  · have aux : ∀ n : ℕ, ∀ x : F.Gr, (∀ k > (n : ℤ), x k = 0) → v x = 0 → x = 0 := by
      intro n
      induction n with
      | zero =>
        intro x hx hz
        let z := x - DirectSum.of F.Piece 0 (x 0)
        have hzl := F.lifts_mem hv z (lowerBound 0 x hx)
        obtain ⟨y, hy, hy'⟩ := hv 0 (x 0)
        have htop : x 0 = 0 := by
          have hneg : -(y : M) ∈ F.group (0 - 1) := by
            simpa only [z, map_sub, hz, hy, zero_sub] using hzl
          rw [← hy']
          exact (F.cls_eq_zero y).mpr ((F.group _).neg_mem_iff.mp hneg)
        ext k
        change x k = 0
        rcases lt_trichotomy k 0 with h | rfl | h
        · exact F.piece_eq_zero h (x k)
        · exact htop
        · exact hx k h
      | succ n ih =>
        intro x hx hz
        let j : ℤ := (n + 1 : ℕ)
        let z := x - DirectSum.of F.Piece j (x j)
        have hzb := lowerBound j x hx
        have hzl := F.lifts_mem hv z hzb
        obtain ⟨y, hy, hy'⟩ := hv j (x j)
        have htop : x j = 0 := by
          have hneg : -(y : M) ∈ F.group (j - 1) := by
            simpa only [z, map_sub, hz, hy, zero_sub] using hzl
          rw [← hy']
          exact (F.cls_eq_zero y).mpr ((F.group _).neg_mem_iff.mp hneg)
        have hzx : z = x := by simp [z, htop]
        have hj : j - 1 = (n : ℤ) := by dsimp [j]; omega
        change ∀ k > j - 1, z k = 0 at hzb
        rw [hj, hzx] at hzb
        exact ih x hzb hz
    apply (injective_iff_map_eq_zero v).mpr
    intro x hx
    obtain ⟨n, hn⟩ := bound x
    exact aux n x hn hx
  · have aux : ∀ n : ℕ, ∀ x : F.group (n : ℤ), ∃ y : F.Gr, v y = (x : M) := by
      intro n
      induction n with
      | zero =>
        intro x
        change F.group 0 at x
        obtain ⟨y, hy, hy'⟩ := hv 0 (F.cls 0 x)
        have h : (x : M) - y ∈ F.group (0 - 1) := by
          apply (F.cls_eq_zero (x - y)).mp
          rw [map_sub, hy', sub_self]
        rw [F.neg (by omega)] at h
        exact ⟨DirectSum.of F.Piece 0 (F.cls 0 x), hy.trans (sub_eq_zero.mp h).symm⟩
      | succ n ih =>
        intro x
        let j : ℤ := (n + 1 : ℕ)
        obtain ⟨y, hy, hy'⟩ := hv j (F.cls j x)
        have h : (x : M) - y ∈ F.group (j - 1) := by
          apply (F.cls_eq_zero (x - y)).mp
          rw [map_sub, hy', sub_self]
        have hj : j - 1 = (n : ℤ) := by dsimp [j]; omega
        obtain ⟨z, hz⟩ := ih ⟨(x : M) - y, hj ▸ h⟩
        refine ⟨z + DirectSum.of F.Piece j (F.cls j x), ?_⟩
        rw [map_add, hy, hz]
        exact sub_add_cancel _ _
    intro x
    obtain ⟨j, hx⟩ := F.exhaust x
    have hj : j ≤ (j.toNat : ℤ) := by omega
    exact aux j.toNat ⟨x, F.mono hj hx⟩

end Filtration

section SplitFiltration

variable {M : Type} [AddCommGroup M] [Module A M]
variable (L : ℤ → AddSubgroup M) [DirectSum.Decomposition L]

private def projection (j : ℤ) : M →+ L j :=
  (DFinsupp.evalAddMonoidHom j).comp (DirectSum.decomposeAddEquiv L).toAddMonoidHom

private def partialSum (j : ℤ) : AddSubgroup M where
  carrier := {x | ∀ k > j, projection L k x = 0}
  zero_mem' := fun k _ => map_zero (projection L k)
  add_mem' hx hy := fun k hk => by
    change projection L k (_ + _) = 0
    rw [map_add, hx k hk, hy k hk, add_zero]
  neg_mem' hx := fun k hk => by
    change projection L k (-_) = 0
    rw [map_neg, hx k hk, neg_zero]

private theorem partialSum_mono : Monotone (partialSum L) :=
  fun _ _ h _ hx k hk => hx k (lt_of_le_of_lt h hk)

private theorem homogeneous_mem_partialSum {j k : ℤ} (h : k ≤ j) (x : L k) :
    (x : M) ∈ partialSum L j := by
  intro m hm
  apply Subtype.ext
  exact DirectSum.decompose_of_mem_ne L x.2 (by omega)

private theorem partialSum_induction (j : ℤ) {S : AddSubgroup M}
    (hS : ∀ k ≤ j, L k ≤ S) {x : M} (hx : x ∈ partialSum L j) : x ∈ S := by
  classical
  rw [← DirectSum.sum_support_decompose L x]
  apply AddSubgroup.sum_mem
  intro k hk
  have hkj : k ≤ j := le_of_not_gt (fun h => DFinsupp.mem_support_iff.mp hk (hx k h))
  exact hS k hkj (DirectSum.decompose L x k).property

variable (hneg : ∀ j < 0, L j = ⊥)
variable (hsmul : ∀ (i : ℕ) (j : ℤ) (a : 𝒜 i) (x : L j),
  (a : A) • (x : M) ∈ L (i +ᵥ j))

private def splitFiltration : Filtration 𝒜 M where
  group := partialSum L
  mono := partialSum_mono L
  exhaust x := by
    classical
    let s := (DirectSum.decompose L x).support
    refine ⟨((s.sup Int.toNat : ℕ) : ℤ), fun k hk => ?_⟩
    by_contra h
    have := Finset.le_sup (f := Int.toNat) (s := s) (DFinsupp.mem_support_iff.mpr h)
    omega
  neg hj := by
    apply le_antisymm _ bot_le
    exact fun x hx => partialSum_induction L _ (fun k hk => (hneg k (by omega)).le) hx
  smul_mem {i j a x} ha hx := by
    let f : M →+ M := DistribSMul.toAddMonoidHom M a
    change x ∈ (partialSum L (i +ᵥ j)).comap f
    apply partialSum_induction L j _ hx
    intro k hk y hy
    exact homogeneous_mem_partialSum L (by simp only [nat_vadd]; omega)
      ⟨a • y, hsmul i k ⟨a, ha⟩ ⟨y, hy⟩⟩

private abbrev splitIncl (j : ℤ) (x : L j) : (splitFiltration L hneg hsmul).group j :=
  ⟨x, homogeneous_mem_partialSum L le_rfl x⟩

omit [GradedRing 𝒜] in
private theorem split_lower {j : ℤ} (x : (splitFiltration L hneg hsmul).group j) :
    (x : M) - (projection L j x : M) ∈ (splitFiltration L hneg hsmul).group (j - 1) := by
  intro k hk
  rw [map_sub, sub_eq_zero]
  apply Subtype.ext
  by_cases h : k = j
  · subst k
    exact (decompose_of_mem_same L (projection L j x).2).symm
  · have hx : projection L k x = 0 := x.2 k (by omega)
    rw [hx]
    exact (decompose_of_mem_ne L (projection L j x).2 (Ne.symm h)).symm

omit [GradedRing 𝒜] in
private theorem split_cls_surjective (j : ℤ) :
    Function.Surjective (fun x : L j =>
      (splitFiltration L hneg hsmul).cls j (splitIncl L hneg hsmul j x)) := by
  let F' := splitFiltration L hneg hsmul
  intro y
  obtain ⟨x, rfl⟩ := F'.cls_surjective j y
  refine ⟨projection L j x, ?_⟩
  symm
  rw [← sub_eq_zero, ← map_sub]
  exact (F'.cls_eq_zero _).mpr (split_lower L hneg hsmul x)

private def splitLiftPiece (j : ℤ) : (splitFiltration L hneg hsmul).Piece j →+ M :=
  QuotientAddGroup.lift _
    ((L j).subtype.comp ((projection L j).comp ((splitFiltration L hneg hsmul).group j).subtype))
    (fun x hx => by
      have h : (x : M) ∈ partialSum L (j - 1) := hx
      change ((projection L j x : L j) : M) = 0
      rw [h j (by omega)]
      rfl)

omit [GradedRing 𝒜] in
private theorem splitLiftPiece_cls (j : ℤ) (x : L j) :
    splitLiftPiece L hneg hsmul j ((splitFiltration L hneg hsmul).cls j
      (splitIncl L hneg hsmul j x)) = (x : M) :=
  decompose_of_mem_same L x.2

private def splitLift : (splitFiltration L hneg hsmul).Gr →ₗ[A] M :=
  let F' := splitFiltration L hneg hsmul
  F'.linearOfAdd (DirectSum.toAddMonoid (splitLiftPiece L hneg hsmul)) (by
    intro i j a x
    obtain ⟨x, rfl⟩ := split_cls_surjective L hneg hsmul j x
    rw [F'.smul_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, splitLiftPiece_cls]
    exact splitLiftPiece_cls L hneg hsmul (i +ᵥ j) ⟨(a : A) • (x : M), hsmul i j a x⟩)

private theorem split_lifts : (splitFiltration L hneg hsmul).Lifts (splitLift L hneg hsmul) := by
  intro j x
  obtain ⟨x, rfl⟩ := split_cls_surjective L hneg hsmul j x
  exact ⟨splitIncl L hneg hsmul j x,
    (DirectSum.toAddMonoid_of _ _ _).trans (splitLiftPiece_cls L hneg hsmul j x), rfl⟩

end SplitFiltration

section FreeFiltration

variable {ι : Type} (d : ι → ℤ)

private abbrev FreeIndex (j : ℤ) := {u : ι × ℕ // (u.2 : ℤ) + d u.1 = j}

private def freeGrade (j : ℤ) : AddSubgroup (ι →₀ A) :=
  ⨆ u : FreeIndex d j, (𝒜 u.1.2).map (Finsupp.singleAddHom u.1.1)

omit [GradedRing 𝒜] in
private theorem freeGrade_le (j : ℤ) (S : AddSubgroup (ι →₀ A))
    (h : ∀ (t : ι) (k : ℕ), (k : ℤ) + d t = j → ∀ a ∈ 𝒜 k, Finsupp.single t a ∈ S) :
    freeGrade (𝒜 := 𝒜) d j ≤ S := by
  apply iSup_le
  rintro ⟨⟨t, k⟩, htk⟩ _ ⟨a, ha, rfl⟩
  exact h t k htk a ha

private def gradedSingle (t : ι) (i : ℕ) :
    𝒜 i →+ freeGrade (𝒜 := 𝒜) d ((i : ℤ) + d t) :=
  ((Finsupp.singleAddHom t).comp (𝒜 i).subtype).codRestrict _ (fun a =>
    AddSubgroup.mem_iSup_of_mem (⟨(t, i), rfl⟩ : FreeIndex d ((i : ℤ) + d t))
      ⟨a, a.2, rfl⟩)

private def freeDecompose : (ι →₀ A) →+ ⨁ j, freeGrade (𝒜 := 𝒜) d j :=
  Finsupp.liftAddHom fun t =>
    (DirectSum.toAddMonoid fun (i : ℕ) =>
      (DirectSum.of (fun j => freeGrade (𝒜 := 𝒜) d j) ((i : ℤ) + d t)).comp
        (gradedSingle (𝒜 := 𝒜) d t i)).comp
          (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

private theorem freeDecompose_single (t : ι) (i : ℕ) (a : 𝒜 i) :
    freeDecompose (𝒜 := 𝒜) d (Finsupp.single t (a : A)) =
    DirectSum.of (fun j => freeGrade (𝒜 := 𝒜) d j) ((i : ℤ) + d t)
      (gradedSingle d t i a) := by
  rw [freeDecompose, Finsupp.liftAddHom_apply_single, AddMonoidHom.comp_apply]
  change DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 (a : A)) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

private instance freeDecomposition : DirectSum.Decomposition (freeGrade (𝒜 := 𝒜) d) := by
  refine DirectSum.Decomposition.ofAddHom _ (freeDecompose d) ?_ ?_
  · apply Finsupp.addHom_ext
    intro t a
    change (DirectSum.coeAddMonoidHom _).comp (freeDecompose d)
      (Finsupp.single t a) = Finsupp.single t a
    let h := ((DirectSum.coeAddMonoidHom _).comp (freeDecompose (𝒜 := 𝒜) d)).comp
      (Finsupp.singleAddHom t)
    change h a = Finsupp.singleAddHom t a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | @homogeneous i a =>
      change DirectSum.coeAddMonoidHom _ (freeDecompose d (Finsupp.single t (a : A))) =
        Finsupp.single t (a : A)
      rw [freeDecompose_single, DirectSum.coeAddMonoidHom_of]
      rfl
  · apply DirectSum.addHom_ext
    rintro j ⟨x, hx⟩
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    have h' : x ∈ freeGrade (𝒜 := 𝒜) d j ∧
        ∀ hx : x ∈ freeGrade (𝒜 := 𝒜) d j,
          freeDecompose (𝒜 := 𝒜) d x = DirectSum.of _ j ⟨x, hx⟩ := by
      refine AddSubgroup.iSup_induction (C := fun z =>
        z ∈ freeGrade (𝒜 := 𝒜) d j ∧ ∀ hz : z ∈ freeGrade (𝒜 := 𝒜) d j,
          freeDecompose (𝒜 := 𝒜) d z = DirectSum.of _ j ⟨z, hz⟩) _ hx ?_ ?_ ?_
      · intro u y hy
        refine ⟨AddSubgroup.mem_iSup_of_mem u hy, ?_⟩
        rcases u with ⟨⟨t, i⟩, hi⟩
        obtain ⟨a, ha, rfl⟩ := hy
        change (i : ℤ) + d t = j at hi
        subst j
        intro _
        exact freeDecompose_single d t i ⟨a, ha⟩
      · refine ⟨(freeGrade d j).zero_mem, fun h => ?_⟩
        rw [map_zero, show (⟨0, h⟩ : freeGrade (𝒜 := 𝒜) d j) = 0 from rfl, map_zero]
      · intro x y hx hy
        refine ⟨(freeGrade d j).add_mem hx.1 hy.1, fun hxy => ?_⟩
        rw [map_add, hx.2 hx.1, hy.2 hy.1, ← map_add]
        rfl
    exact h'.2 hx

omit [GradedRing 𝒜] in
private theorem freeGrade_neg (hd : ∀ t, 0 ≤ d t) (j : ℤ) (hj : j < 0) :
    freeGrade (𝒜 := 𝒜) d j = ⊥ :=
  le_antisymm (freeGrade_le d j ⊥ (fun t k h _ _ => by have := hd t; omega)) bot_le

private theorem freeGrade_smul (i : ℕ) (j : ℤ) (a : 𝒜 i)
    (x : freeGrade (𝒜 := 𝒜) d j) :
    (a : A) • (x : ι →₀ A) ∈ freeGrade (𝒜 := 𝒜) d (i +ᵥ j) := by
  let f : (ι →₀ A) →+ (ι →₀ A) := DistribSMul.toAddMonoidHom _ (a : A)
  change (x : ι →₀ A) ∈ (freeGrade (𝒜 := 𝒜) d (i +ᵥ j)).comap f
  apply freeGrade_le d j _ _ x.2
  intro t k h b hb
  change (a : A) • Finsupp.single t b ∈ freeGrade (𝒜 := 𝒜) d (i +ᵥ j)
  rw [Finsupp.smul_single]
  have h' : (↑(i + k) : ℤ) + d t = i +ᵥ j := by simp [nat_vadd, ← h, add_assoc]
  rw [← h']
  exact (gradedSingle (𝒜 := 𝒜) d t (i + k) ⟨(a : A) * b, SetLike.mul_mem_graded a.2 hb⟩).2

private def freeFiltration (hd : ∀ t, 0 ≤ d t) : Filtration 𝒜 (ι →₀ A) :=
  splitFiltration (freeGrade d) (freeGrade_neg d hd) (freeGrade_smul d)

private theorem free_assoc_projective (hd : ∀ t, 0 ≤ d t) :
    Projective (ModuleCat.of A (freeFiltration (𝒜 := 𝒜) d hd).Gr) := by
  let L := freeGrade (𝒜 := 𝒜) d
  let ψ := splitLift L (freeGrade_neg d hd) (freeGrade_smul d)
  let e := LinearEquiv.ofBijective ψ ((freeFiltration d hd).lifts_bijective
    (split_lifts L (freeGrade_neg d hd) (freeGrade_smul d)))
  have : Module.Projective A (ι →₀ A) := Module.Projective.of_basis Finsupp.basisSingleOne
  exact (IsProjective.iff_projective _).mp (Module.Projective.of_equiv e.symm)

end FreeFiltration

section DimensionTransfer

variable {M : Type} [AddCommGroup M] [Module A M]
variable (F : Filtration 𝒜 M)

private abbrev CoverIndex := Σ n : ℕ, F.group (n : ℤ)

private def coverDegree (t : CoverIndex F) : ℤ := t.1

omit [GradedRing 𝒜] in
private theorem coverDegree_nonneg (t : CoverIndex F) : 0 ≤ coverDegree F t := by
  dsimp [coverDegree]
  omega

private def coverFiltration : Filtration 𝒜 (CoverIndex F →₀ A) :=
  freeFiltration (coverDegree F) (coverDegree_nonneg F)

private def cover : (CoverIndex F →₀ A) →ₗ[A] M :=
  Finsupp.linearCombination A (fun t => (t.2 : M))

private theorem cover_respects : (coverFiltration F).Respects F (cover F) := by
  intro j x hx
  let L : ℤ → AddSubgroup (CoverIndex F →₀ A) := freeGrade (𝒜 := 𝒜) (coverDegree F)
  let H : AddSubgroup (CoverIndex F →₀ A) := (F.group j).comap (cover F).toAddMonoidHom
  change x ∈ H
  refine partialSum_induction L j (S := H) ?_ hx
  intro k hk
  refine freeGrade_le (𝒜 := 𝒜) (coverDegree F) k H ?_
  intro t i hi a ha
  change cover F (Finsupp.single t a) ∈ F.group j
  rw [cover, Finsupp.linearCombination_single]
  have hi' : i +ᵥ (t.1 : ℤ) = k := hi
  exact F.mono (hi' ▸ hk) (F.smul_mem ha t.2.2)

private theorem cover_strict : (coverFiltration F).StrictSurj F (cover F) := by
  intro j y
  by_cases hj : 0 ≤ j
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨j.toNat, by omega⟩
    let t : CoverIndex F := ⟨n, y⟩
    let e := gradedSingle (𝒜 := 𝒜) (coverDegree F) t 0 ⟨1, SetLike.one_mem_graded 𝒜⟩
    have he : (Finsupp.single t (1 : A)) ∈ (coverFiltration F).group (n : ℤ) :=
      homogeneous_mem_partialSum _ (by simp [coverDegree, t]) e
    refine ⟨⟨Finsupp.single t 1, he⟩, ?_⟩
    change cover F (Finsupp.single t 1) = _
    rw [cover, Finsupp.linearCombination_single, one_smul]
  · have hy : (y : M) = 0 := by simpa [F.neg (lt_of_not_ge hj)] using y.2
    exact ⟨0, (map_zero (cover F)).trans hy.symm⟩

/-- A projective associated graded module lifts through a strict free cover. -/
private theorem projective_of_associatedGraded
    (h : Projective (ModuleCat.of A F.Gr)) : Projective (ModuleCat.of A M) := by
  let G := coverFiltration F
  let p := cover F
  let q := G.onGr F p (cover_respects F)
  have : Module.Projective A F.Gr := (IsProjective.iff_projective _).mpr h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (G.onGr_surjective F (cover_respects F) (cover_strict F))
  let L := freeGrade (𝒜 := 𝒜) (coverDegree F)
  let ψ : G.Gr →ₗ[A] (CoverIndex F →₀ A) :=
    splitLift L (freeGrade_neg (coverDegree F) (coverDegree_nonneg F))
      (freeGrade_smul (coverDegree F))
  have hψ : G.Lifts ψ :=
    split_lifts L (freeGrade_neg (coverDegree F) (coverDegree_nonneg F))
      (freeGrade_smul (coverDegree F))
  let v := p.comp (ψ.comp (F.degreePart G s))
  have hv : F.Lifts v := by
    intro j x
    let u := DirectSum.of F.Piece j x
    obtain ⟨y, hy, hy'⟩ := hψ j (s u j)
    let w := G.onGroup F p (cover_respects F) j y
    refine ⟨w, ?_, ?_⟩
    · change p (ψ _) = p (y : CoverIndex F →₀ A)
      rw [F.degreePart_of, hy]
    · have hq : q (s u) = u := DFunLike.congr_fun hs u
      have hh := congrArg (fun z : F.Gr => z j) hq
      change G.onGr F p (cover_respects F) (s u) j = u j at hh
      rw [G.onGr_apply, ← hy', G.onPiece_cls] at hh
      simpa [u] using hh
  let e := LinearEquiv.ofBijective v (F.lifts_bijective hv)
  exact (IsProjective.iff_projective _).mp (Module.Projective.of_equiv e)

/-- Projective dimension cannot increase upon lifting from the associated graded module. -/
private theorem dim_of_associatedGraded (n : ℕ) :
    ∀ {M : Type} [AddCommGroup M] [Module A M] (F : Filtration 𝒜 M),
    HasProjectiveDimensionLE (ModuleCat.of A F.Gr) n →
      HasProjectiveDimensionLE (ModuleCat.of A M) n := by
  induction n with
  | zero =>
    intro M _ _ F h
    apply (projective_iff_hasProjectiveDimensionLE_zero (X := ModuleCat.of A M)).mp
    exact projective_of_associatedGraded F
      ((projective_iff_hasProjectiveDimensionLE_zero (X := ModuleCat.of A F.Gr)).mpr h)
  | succ n ih =>
    intro M _ _ F h
    let G := coverFiltration F
    let p := cover F
    let K := G.ker p
    have hp := cover_respects F
    have hps := cover_strict F
    let k := K.onGr G (LinearMap.ker p).subtype (G.ker_respects p)
    let q := G.onGr F p hp
    have hex : Function.Exact k q := G.ker_onGr_exact F hp hps
    let S := ModuleCat.shortComplexOfCompEqZero k q hex.linearMap_comp_eq_zero
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex
      (G.ker_onGr_injective p) (G.onGr_surjective F hp hps)
    have hG : Projective (ModuleCat.of A G.Gr) :=
      free_assoc_projective (coverDegree F) (coverDegree_nonneg F)
    have hK : HasProjectiveDimensionLE (ModuleCat.of A K.Gr) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hG).mp h
    have hP : Projective (ModuleCat.of A (CoverIndex F →₀ A)) :=
      ModuleCat.projective_of_free Finsupp.basisSingleOne
    have hex' := LinearMap.shortExact_shortComplexKer (G.strict_surjective F hps)
    exact (hex'.hasProjectiveDimensionLT_X₃_iff n hP).mpr (ih K hK)

end DimensionTransfer

private def trivialFiltration (M : Type) [AddCommGroup M] [Module A M] : Filtration 𝒜 M where
  group j := if 0 ≤ j then ⊤ else ⊥
  mono i j hij := by
    by_cases h : 0 ≤ i
    · simp [h, le_trans h hij]
    · simp [h]
  exhaust x := ⟨0, by simp⟩
  neg hj := if_neg (by omega)
  smul_mem {i j a x} _ hx := by
    by_cases hj : 0 ≤ j
    · have : 0 ≤ i +ᵥ j := by simp only [nat_vadd]; omega
      simp [this]
    · have : x = 0 := by simpa [hj] using hx
      rw [this, smul_zero]
      exact AddSubgroup.zero_mem _

private theorem projDim_le_iff (M : ModuleCat.{0} A) (n : ℕ) :
    projDim A M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  change (⨆ (N : ModuleCat.{0} A) (i : ℕ) (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
    (n : ℕ∞) ↔ _
  constructor
  · intro h
    apply HasProjectiveDimensionLT.mk
    intro i hi N e
    by_contra he
    have hn : Nontrivial (Ext.{0} M N i) := ⟨⟨e, 0, he⟩⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) :=
      (le_iSup_of_le N (le_iSup_of_le i
        (le_iSup (fun _ : Nontrivial (Ext.{0} M N i) => (i : ℕ∞)) hn))).trans h
    have : i ≤ n := by exact_mod_cast hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun i => iSup_le fun hi => ?_
    have hle : i ≤ n := by
      by_contra hn
      have := HasProjectiveDimensionLT.subsingleton M (n + 1) i (by omega) N
      obtain ⟨x, y, hxy⟩ := hi
      exact hxy (Subsingleton.elim x y)
    exact_mod_cast hle

private theorem ungraded_bound (n : ℕ) (h : grGlobalDim A 𝒜 ≤ (n : ℕ∞)) :
    leftGlobalDim A ≤ (n : ℕ∞) := by
  apply iSup_le
  intro M
  let F : Filtration 𝒜 M := trivialFiltration M
  apply (projDim_le_iff M n).mpr
  apply dim_of_associatedGraded n F
  apply (projDim_le_iff _ n).mp
  have hb : projDim A (ModuleCat.of A F.Gr) ≤ grGlobalDim A 𝒜 := by
    unfold grGlobalDim
    exact le_iSup_of_le F.Gr (le_iSup_of_le inferInstance
      (le_iSup_of_le inferInstance (le_iSup_of_le F.grade (le_iSup_of_le F.isGraded le_rfl))))
  exact hb.trans h


end Filtered

end

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369683.main) := by
  rintro ⟨A, hA, 𝒜, h𝒜, hfinite, hgap⟩
  let n := (grGlobalDim A 𝒜).toNat
  have hn : (n : ℕ∞) = grGlobalDim A 𝒜 := ENat.natCast_toNat hfinite.ne
  have h := OMA.ungraded_bound (𝒜 := 𝒜) n hn.ge
  rw [hgap, ← hn] at h
  have hh : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by simpa using h
  have : n + 1 ≤ n := by exact_mod_cast hh
  omega

