import OMAStatements.S_mo_198948
import Mathlib

/-!
# MathOverflow 198948: proof

* `cofibrant_of_hasLLP`: an acyclic fibration is surjective on degree-0 cycles, and the degree-0
  cycles form a subalgebra; an algebra in degree `0` maps into the cycles, so lifting along
  surjective algebra maps gives a dg-lift.
* `hasLLP_of_cofibrant`: for a surjection `σ : B → C` build the dg-algebra `cone σ`
  (`B` in degree `0`, `ker σ` in degree `1`, `d` the inclusion) inside `B ⊕ B` with
  square-zero multiplication; `cone σ → C` is an acyclic fibration, and a dg-lift followed by
  the projection to `B` lifts `g` along `σ`.
* `not_hasLLP_mv`: the algebra `U` of upper-triangular `3 × 3` matrices with constant diagonal
  maps onto the commutative algebra `k ⊕ k²` (square-zero); `x ↦ ε₁`, `y ↦ ε₂` has no lift,
  since lifts `u₀ = E₀₁ + …`, `u₁ = E₁₂ + …` never commute (`(u₀u₁)₀₂ = 1`, `(u₁u₀)₀₂ = 0`).
-/

namespace OMA.P_mo_198948

open OMA.S_mo_198948
open scoped TensorProduct

universe u

section basics

variable {k : Type u} [CommRing k]

lemma mem_degZero {A : Type u} [Ring A] [Algebra k A] (n : ℤ) (a : A) :
    a ∈ (degZero k A).deg n ↔ (n = 0 ∨ a = 0) := by
  by_cases h : n = 0 <;> simp [degZero, h]

lemma degZero_d {A : Type u} [Ring A] [Algebra k A] (a : A) : (degZero k A).d a = 0 := rfl

lemma isDGHom_degZero {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (f : A →ₐ[k] B) : IsDGHom (degZero k A) (degZero k B) f := by
  refine ⟨fun n a ha => ?_, fun a => ?_⟩
  · rw [mem_degZero] at ha ⊢
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [h])
  · simp [degZero_d]

variable {R : Type u} [Ring R] [Algebra k R]

lemma d_one (dR : DGAlg k R) : dR.d 1 = 0 := by
  have h := dR.leibniz dR.one_mem (1 : R)
  simp only [mul_one, one_mul, Int.negOnePow_zero, one_smul] at h
  exact left_eq_add.mp h

/-- Degree-zero cycles. -/
def Z0 (dR : DGAlg k R) : Subalgebra k R where
  carrier := {a | a ∈ dR.deg 0 ∧ dR.d a = 0}
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    refine ⟨?_, ?_⟩
    · have := dR.mul_mem ha hb
      simpa using this
    · rw [dR.leibniz ha, hda, hdb]; simp
  add_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨Submodule.add_mem _ ha hb, by rw [map_add, hda, hdb, add_zero]⟩
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨Submodule.smul_mem _ c dR.one_mem, by rw [map_smul, d_one, smul_zero]⟩

lemma mem_Z0 (dR : DGAlg k R) (a : R) : a ∈ Z0 dR ↔ a ∈ dR.deg 0 ∧ dR.d a = 0 := Iff.rfl

lemma lift_cycle0 {S : Type u} [Ring S] [Algebra k S] {dR : DGAlg k R} {dS : DGAlg k S}
    {f : R →ₐ[k] S} (hf : IsAcyclicFibration dR dS f) {s : S} (hs : s ∈ dS.deg 0)
    (hds : dS.d s = 0) : ∃ r ∈ Z0 dR, f r = s := by
  obtain ⟨⟨_, hfd⟩, hsurj, hH, _⟩ := hf
  obtain ⟨r', hr', hdr', t, ht, hft⟩ := hH 0 s hs hds
  obtain ⟨u, hu, hfu⟩ := hsurj (0 + 1) t ht
  refine ⟨r' - dR.d u, ⟨Submodule.sub_mem _ hr' (dR.d_mem hu), ?_⟩, ?_⟩
  · rw [map_sub, hdr', dR.d_d, sub_zero]
  · rw [map_sub, hft, hfd, hfu, add_sub_cancel_right]

theorem cofibrant_of_hasLLP {A : Type u} [Ring A] [Algebra k A]
    (hA : HasLLPAgainstSurj k A) : IsCofibrant (degZero k A) := by
  intro R S _ _ _ _ dR dS f hf g hg
  have hgZ : ∀ a, g a ∈ Z0 dS := fun a =>
    ⟨hg.1 0 a (by rw [mem_degZero]; exact Or.inl rfl), by rw [← hg.2 a, degZero_d, map_zero]⟩
  have hfZ : ∀ r : Z0 dR, f r ∈ Z0 dS := fun r =>
    ⟨hf.1.1 0 r r.2.1, by rw [← hf.1.2, r.2.2, map_zero]⟩
  let gZ : A →ₐ[k] Z0 dS := g.codRestrict (Z0 dS) hgZ
  let fZ : Z0 dR →ₐ[k] Z0 dS := (f.comp (Z0 dR).val).codRestrict (Z0 dS) hfZ
  have hfZs : Function.Surjective fZ := by
    rintro ⟨s, hs, hds⟩
    obtain ⟨r, hr, hfr⟩ := lift_cycle0 hf hs hds
    exact ⟨⟨r, hr⟩, Subtype.ext hfr⟩
  obtain ⟨h', hh'⟩ := hA fZ hfZs gZ
  refine ⟨(Z0 dR).val.comp h', ⟨fun n a ha => ?_, fun a => ?_⟩, ?_⟩
  · rw [mem_degZero] at ha
    rcases ha with rfl | rfl
    · exact (h' a).2.1
    · simp
  · rw [degZero_d, map_zero]
    exact ((h' a).2.2).symm
  · ext a
    have := congrArg (fun φ => ((φ a : Z0 dS) : S)) hh'
    exact this

end basics

section twoPieces

variable {k : Type u} [CommRing k]

lemma isInternal_two {M : Type u} [AddCommGroup M] [Module k M] (p q : Submodule k M)
    (hpq : Disjoint p q) (hsup : p ⊔ q = ⊤) :
    DirectSum.IsInternal (fun n : ℤ => if n = 0 then p else if n = 1 then q else ⊥) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro i
    by_cases h0 : i = 0
    · subst h0
      have hle : (⨆ (j : ℤ) (_ : j ≠ 0), (if j = 0 then p else if j = 1 then q else ⊥)) ≤ q := by
        refine iSup₂_le fun j hj => ?_
        rw [if_neg hj]
        split_ifs
        · exact le_rfl
        · exact bot_le
      rw [if_pos rfl]
      exact hpq.mono_right hle
    · by_cases h1 : i = 1
      · subst h1
        have hle : (⨆ (j : ℤ) (_ : j ≠ 1), (if j = 0 then p else if j = 1 then q else ⊥)) ≤ p := by
          refine iSup₂_le fun j hj => ?_
          by_cases hj0 : j = 0
          · rw [if_pos hj0]
          · rw [if_neg hj0, if_neg hj]; exact bot_le
        rw [if_neg one_ne_zero, if_pos rfl]
        exact hpq.symm.mono_right hle
      · simp [h0, h1]
  · rw [eq_top_iff, ← hsup]
    refine sup_le ?_ ?_
    · exact le_trans (le_of_eq (by simp)) (le_iSup _ (0 : ℤ))
    · exact le_trans (le_of_eq (by simp)) (le_iSup _ (1 : ℤ))

end twoPieces

section cone

open TrivSqZeroExt

variable {k : Type u} [CommRing k] {B C : Type u} [Ring B] [Algebra k B] [Ring C] [Algebra k C]
variable (σ : B →ₐ[k] C)

/-- Total algebra of the cone: pairs `(b, m)` with `σ m = 0`, square-zero multiplication. -/
def coneAlg : Subalgebra k (TrivSqZeroExt B B) where
  carrier := {x | σ x.snd = 0}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp [snd_mul, smul_eq_mul, op_smul_eq_mul, hx, hy]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    simp [hx, hy]
  algebraMap_mem' := by
    intro c
    simp [algebraMap_eq_inl']

lemma mem_coneAlg (x : TrivSqZeroExt B B) : x ∈ coneAlg σ ↔ σ x.snd = 0 := Iff.rfl

/-- Degree-0 part: `snd = 0`. -/
def cdeg0 : Submodule k (coneAlg σ) where
  carrier := {x | (x : TrivSqZeroExt B B).snd = 0}
  add_mem' := by intro x y hx hy; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

/-- Degree-1 part: `fst = 0`. -/
def cdeg1 : Submodule k (coneAlg σ) where
  carrier := {x | (x : TrivSqZeroExt B B).fst = 0}
  add_mem' := by intro x y hx hy; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

def cdeg (n : ℤ) : Submodule k (coneAlg σ) :=
  if n = 0 then cdeg0 σ else if n = 1 then cdeg1 σ else ⊥

lemma mem_cdeg0 {x : coneAlg σ} (h : (x : TrivSqZeroExt B B).snd = 0) : x ∈ cdeg σ 0 := by
  simp only [cdeg, if_pos rfl]; exact h

lemma mem_cdeg1 {x : coneAlg σ} (h : (x : TrivSqZeroExt B B).fst = 0) : x ∈ cdeg σ 1 := by
  simp only [cdeg, if_neg one_ne_zero, if_pos rfl]; exact h

lemma cdeg_cases {n : ℤ} {x : coneAlg σ} (h : x ∈ cdeg σ n) :
    (n = 0 ∧ (x : TrivSqZeroExt B B).snd = 0) ∨ (n = 1 ∧ (x : TrivSqZeroExt B B).fst = 0) ∨
      x = 0 := by
  unfold cdeg at h
  split_ifs at h with h0 h1
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr (Or.inl ⟨h1, h⟩)
  · exact Or.inr (Or.inr ((Submodule.mem_bot k).mp h))

/-- The differential: `(b, m) ↦ (m, 0)`. -/
def cd : coneAlg σ →ₗ[k] coneAlg σ where
  toFun x := ⟨inl (x : TrivSqZeroExt B B).snd, by rw [mem_coneAlg]; simp⟩
  map_add' x y := by apply Subtype.ext; simp [inl_add]
  map_smul' c x := by apply Subtype.ext; simp [inl_smul]

lemma cd_coe (x : coneAlg σ) : ((cd σ x : coneAlg σ) : TrivSqZeroExt B B) =
    inl (x : TrivSqZeroExt B B).snd := rfl

lemma coe_ext {x y : coneAlg σ} (h1 : (x : TrivSqZeroExt B B).fst = (y : TrivSqZeroExt B B).fst)
    (h2 : (x : TrivSqZeroExt B B).snd = (y : TrivSqZeroExt B B).snd) : x = y :=
  Subtype.ext (TrivSqZeroExt.ext h1 h2)

/-- The cone as a dg-algebra. -/
def coneDG : DGAlg k (coneAlg σ) where
  deg := cdeg σ
  isInternal := by
    apply isInternal_two (cdeg0 σ) (cdeg1 σ)
    · rw [Submodule.disjoint_def]
      intro x h0 h1
      exact coe_ext σ h1 h0
    · refine eq_top_iff.mpr fun x _ => Submodule.mem_sup.mpr ?_
      refine ⟨⟨inl (x : TrivSqZeroExt B B).fst, by rw [mem_coneAlg]; simp⟩, by
        show (inl (x : TrivSqZeroExt B B).fst : TrivSqZeroExt B B).snd = 0; simp,
        ⟨inr (x : TrivSqZeroExt B B).snd, by rw [mem_coneAlg]; simpa using (mem_coneAlg σ _).mp x.2⟩, by
        show (inr (x : TrivSqZeroExt B B).snd : TrivSqZeroExt B B).fst = 0; simp, ?_⟩
      apply coe_ext <;> simp
  one_mem := mem_cdeg0 σ (by simp)
  mul_mem := by
    intro m n a b ha hb
    rcases cdeg_cases σ ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
    · rcases cdeg_cases σ hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
      · rw [add_zero]; exact mem_cdeg0 σ (by simp [snd_mul, ha', hb'])
      · rw [zero_add]; exact mem_cdeg1 σ (by simp [fst_mul, hb'])
      · rw [mul_zero]; exact Submodule.zero_mem _
    · rcases cdeg_cases σ hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
      · rw [add_zero]; exact mem_cdeg1 σ (by simp [fst_mul, ha'])
      · have : a * b = 0 := coe_ext σ (by simp [fst_mul, ha']) (by simp [snd_mul, ha', hb'])
        rw [this]; exact Submodule.zero_mem _
      · rw [mul_zero]; exact Submodule.zero_mem _
    · rw [zero_mul]; exact Submodule.zero_mem _
  d := cd σ
  d_mem := by
    intro n a ha
    rcases cdeg_cases σ ha with ⟨h, ha⟩ | ⟨h, ha⟩ | rfl
    · have : cd σ a = 0 := coe_ext σ (by simp [cd_coe, ha]) (by simp [cd_coe])
      rw [this]; exact Submodule.zero_mem _
    · have hn : n = 0 := by omega
      subst hn
      exact mem_cdeg0 σ (by simp [cd_coe])
    · rw [map_zero]; exact Submodule.zero_mem _
  d_d := by
    intro a
    exact coe_ext σ (by simp [cd_coe]) (by simp [cd_coe])
  leibniz := by
    intro n a ha b
    rcases cdeg_cases σ ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
    · rw [Int.negOnePow_zero, one_smul]
      apply coe_ext σ
      · simp [cd_coe, fst_mul, snd_mul, ha']
      · simp [cd_coe, snd_mul, ha']
    · rw [Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg]
      apply coe_ext σ
      · simp [cd_coe, fst_mul, snd_mul, ha']
      · simp [cd_coe, snd_mul, ha']
    · simp only [zero_mul, map_zero, mul_zero, zero_add]
      rw [Units.smul_def]
      apply Subtype.ext
      simp

/-- Projection of the cone onto `C`. -/
def coneProj : coneAlg σ →ₐ[k] C := σ.comp ((fstHom k B B).comp (coneAlg σ).val)

lemma coneProj_apply (x : coneAlg σ) : coneProj σ x = σ (x : TrivSqZeroExt B B).fst := rfl

theorem coneProj_acyclic (hσ : Function.Surjective σ) :
    IsAcyclicFibration (coneDG σ) (degZero k C) (coneProj σ) := by
  have lift0 : ∀ s : C, ∃ r : coneAlg σ, r ∈ (coneDG σ).deg 0 ∧ (coneDG σ).d r = 0 ∧
      coneProj σ r = s := by
    intro s
    obtain ⟨b, rfl⟩ := hσ s
    refine ⟨⟨inl b, by rw [mem_coneAlg]; simp⟩, mem_cdeg0 σ (by simp), ?_, by
      simp [coneProj_apply]⟩
    exact coe_ext σ (by simp [coneDG, cd_coe]) (by simp [coneDG, cd_coe])
  refine ⟨⟨fun n x hx => ?_, fun x => ?_⟩, fun n s hs => ?_, fun n s hs _ => ?_,
    fun n r hr hdr ht => ?_⟩
  · rw [mem_degZero]
    rcases cdeg_cases σ hx with ⟨rfl, _⟩ | ⟨rfl, hx'⟩ | rfl
    · exact Or.inl rfl
    · right; simp [coneProj_apply, hx']
    · right; simp
  · rw [degZero_d, coneProj_apply]
    show σ ((inl (x : TrivSqZeroExt B B).snd : TrivSqZeroExt B B).fst) = 0
    simpa using (mem_coneAlg σ _).mp x.2
  · rw [mem_degZero] at hs
    rcases hs with rfl | rfl
    · obtain ⟨r, hr, _, hfr⟩ := lift0 s
      exact ⟨r, hr, hfr⟩
    · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  · rw [mem_degZero] at hs
    rcases hs with rfl | rfl
    · obtain ⟨r, hr, hdr, hfr⟩ := lift0 s
      exact ⟨r, hr, hdr, 0, Submodule.zero_mem _, by simp [hfr]⟩
    · exact ⟨0, Submodule.zero_mem _, map_zero _, 0, Submodule.zero_mem _, by simp⟩
  · rcases cdeg_cases σ hr with ⟨rfl, hr0⟩ | ⟨rfl, hr1⟩ | rfl
    · obtain ⟨t, _, ht⟩ := ht
      rw [degZero_d, coneProj_apply] at ht
      refine ⟨⟨inr (r : TrivSqZeroExt B B).fst, by rw [mem_coneAlg]; simpa using ht⟩, ?_, ?_⟩
      · rw [zero_add]; exact mem_cdeg1 σ (by simp)
      · exact coe_ext σ (by simp [coneDG, cd_coe]) (by simp [coneDG, cd_coe, hr0])
    · have hs : (r : TrivSqZeroExt B B).snd = 0 := by
        have := congrArg (fun y : coneAlg σ => (y : TrivSqZeroExt B B).fst) hdr
        simpa [coneDG, cd_coe] using this
      have : r = 0 := coe_ext σ (by simp [hr1]) (by simp [hs])
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, this]⟩
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).symm⟩

theorem hasLLP_of_cofibrant {A : Type u} [Ring A] [Algebra k A]
    (hA : IsCofibrant (degZero k A)) : HasLLPAgainstSurj k A := by
  intro B C _ _ _ _ σ hσ g
  obtain ⟨h, _, hh⟩ := hA (coneDG σ) (degZero k C) (coneProj σ) (coneProj_acyclic σ hσ) g
    (isDGHom_degZero g)
  refine ⟨((fstHom k B B).comp (coneAlg σ).val).comp h, ?_⟩
  rw [← hh]
  rfl

end cone

section algebra

variable (k : Type u) [CommRing k]

theorem polynomial_hasLLP : HasLLPAgainstSurj k (Polynomial k) := by
  intro R S _ _ _ _ f hf g
  obtain ⟨r, hr⟩ := hf (g Polynomial.X)
  refine ⟨Polynomial.aeval r, ?_⟩
  apply Polynomial.algHom_ext
  simp [hr]

theorem freeAlgebra_hasLLP (α : Type u) : HasLLPAgainstSurj k (FreeAlgebra k α) := by
  intro R S _ _ _ _ f hf g
  choose r hr using fun i : α => hf (g (FreeAlgebra.ι k i))
  refine ⟨FreeAlgebra.lift k r, ?_⟩
  apply FreeAlgebra.hom_ext
  funext i
  simp [hr]

theorem mv_hasCommLLP : HasCommLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro R S _ _ _ _ f hf g
  choose r hr using fun i : Fin 2 => hf (g (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval r, ?_⟩
  apply MvPolynomial.algHom_ext
  intro i
  simp [hr]

/-- `k[x] ⊗ k[y] ≃ k[x, y]`. -/
noncomputable def tensorEquiv : Polynomial k ⊗[k] Polynomial k ≃ₐ[k] MvPolynomial (Fin 2) k :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Polynomial.aeval (MvPolynomial.X 0))
      (Polynomial.aeval (MvPolynomial.X 1)) (fun _ _ => Commute.all _ _))
    (MvPolynomial.aeval ![Algebra.TensorProduct.includeLeft (S := k) (Polynomial.X : Polynomial k),
      Algebra.TensorProduct.includeRight (Polynomial.X : Polynomial k)])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)
    (by
      apply Algebra.TensorProduct.ext
      · apply Polynomial.algHom_ext; simp
      · apply Polynomial.algHom_ext; simp)

lemma hasLLP_of_equiv {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (e : A ≃ₐ[k] A') (hA : HasLLPAgainstSurj k A) : HasLLPAgainstSurj k A' := by
  intro R S _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := hA f hf (g.comp e.toAlgHom)
  refine ⟨h.comp e.symm.toAlgHom, ?_⟩
  ext a
  have := congrArg (fun φ => φ (e.symm a)) hh
  simpa using this

end algebra

section heisenberg

open TrivSqZeroExt

variable (k : Type u) [CommRing k]

/-- Upper-triangular `3 × 3` matrices with constant diagonal. -/
def U : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {M | M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = M 0 0 ∧ M 2 2 = M 0 0}
  mul_mem' := by
    rintro M N ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    simp only [Set.mem_setOf_eq, Matrix.mul_apply, Fin.sum_univ_three]
    simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  add_mem' := by
    rintro M N ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩
    simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  algebraMap_mem' := by
    intro c
    simp [Matrix.algebraMap_matrix_apply]

/-- The commutative target `k ⊕ k²` with square-zero `k²`. -/
abbrev CT := TrivSqZeroExt k (k × k)

/-- `M ↦ (M₀₀, (M₀₁, M₁₂))`. -/
def qU : U k →ₐ[k] CT k where
  toFun M := inl (M.1 0 0) + inr (M.1 0 1, M.1 1 2)
  map_one' := by ext <;> simp
  map_mul' M N := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := M.2
    obtain ⟨b1, b2, b3, b4, b5⟩ := N.2
    ext
    · simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, b1, b2]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
    · simp [Matrix.mul_apply, Fin.sum_univ_three, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  map_zero' := by ext <;> simp
  map_add' M N := by ext <;> simp <;> ring
  commutes' c := by ext <;> simp [Matrix.algebraMap_matrix_apply, algebraMap_eq_inl]

lemma qU_surjective : Function.Surjective (qU k) := by
  intro x
  refine ⟨⟨!![x.fst, x.snd.1, 0; 0, x.fst, x.snd.2; 0, 0, x.fst], by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp⟩, ?_⟩
  ext <;> simp [qU]

/-- `x ↦ ε₁`, `y ↦ ε₂`. -/
noncomputable def gH : MvPolynomial (Fin 2) k →ₐ[k] CT k :=
  MvPolynomial.aeval ![inr ((1 : k), (0 : k)), inr ((0 : k), (1 : k))]

theorem not_hasLLP_mv [Nontrivial k] : ¬ HasLLPAgainstSurj k (MvPolynomial (Fin 2) k) := by
  intro hA
  obtain ⟨h, hh⟩ := hA (qU k) (qU_surjective k) (gH k)
  have e0 : qU k (h (MvPolynomial.X 0)) = inr ((1 : k), (0 : k)) := by
    rw [← AlgHom.comp_apply, hh]; simp [gH]
  have e1 : qU k (h (MvPolynomial.X 1)) = inr ((0 : k), (1 : k)) := by
    rw [← AlgHom.comp_apply, hh]; simp [gH]
  have hc : h (MvPolynomial.X 0) * h (MvPolynomial.X 1) =
      h (MvPolynomial.X 1) * h (MvPolynomial.X 0) := by
    rw [← map_mul, ← map_mul, mul_comm]
  set u0 := h (MvPolynomial.X 0)
  set u1 := h (MvPolynomial.X 1)
  obtain ⟨a1, a2, a3, a4, a5⟩ := u0.2
  obtain ⟨b1, b2, b3, b4, b5⟩ := u1.2
  have f0 := congrArg TrivSqZeroExt.fst e0
  have s0 := congrArg TrivSqZeroExt.snd e0
  have f1 := congrArg TrivSqZeroExt.fst e1
  have s1 := congrArg TrivSqZeroExt.snd e1
  simp only [qU, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add,
    fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, Prod.mk.injEq] at f0 s0 f1 s1
  have h02 := congrArg (fun M : U k => (M : Matrix (Fin 3) (Fin 3) k) 0 2) hc
  simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three] at h02
  rw [a5, b5, f0, f1, s0.1, s0.2, s1.1, s1.2] at h02
  simp at h02

lemma not_hasLLP_tensor [Nontrivial k] :
    ¬ HasLLPAgainstSurj k (Polynomial k ⊗[k] Polynomial k) := fun h =>
  not_hasLLP_mv k (hasLLP_of_equiv k (tensorEquiv k) h)

end heisenberg

end OMA.P_mo_198948

open OMA.P_mo_198948 in
theorem OMA.solution : type_of% @OMA.S_mo_198948.main := by
  intro k _ _
  have hiff : ∀ (A : Type _) [Ring A] [Algebra k A],
      OMA.S_mo_198948.IsCofibrant (OMA.S_mo_198948.degZero k A) ↔
        OMA.S_mo_198948.HasLLPAgainstSurj k A :=
    fun A _ _ => ⟨hasLLP_of_cofibrant, cofibrant_of_hasLLP⟩
  refine ⟨hiff, (hiff _).2 (polynomial_hasLLP k), fun α => (hiff _).2 (freeAlgebra_hasLLP k α),
    ⟨tensorEquiv k⟩, not_hasLLP_mv k, fun h => not_hasLLP_mv k ((hiff _).1 h),
    fun h => not_hasLLP_tensor k ((hiff _).1 h), mv_hasCommLLP k⟩
