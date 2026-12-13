import OMAStatements.S_mo_351520
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

open OMA.S_mo_351520
open scoped Matrix Matrix.Norms.Elementwise

namespace OMA.Mo351520

private def Generates {I R : Type*} [Fintype I] [Ring R] (x : I → R) : Prop :=
  ∃ z : I → R, ∑ i, z i * x i = 1

private lemma Generates.map {I R S : Type*} [Fintype I] [Ring R] [Ring S]
    {x : I → R} (h : Generates x) (f : R →+* S) : Generates (fun i => f (x i)) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨fun i => f (z i), by simp [← map_mul, ← map_sum, hz]⟩

private lemma Generates.congr_mul {I R : Type*} [Fintype I] [Ring R]
    {x : I → R} {l r : R} (h : Generates (fun i => l * x i * r))
    (hr : IsUnit r) : Generates x := by
  obtain ⟨z, hz⟩ := h
  lift r to Rˣ using hr
  refine ⟨fun i => (r : R) * z i * l, ?_⟩
  have he := congrArg (fun t : R => (r : R) * t * (↑r⁻¹ : R)) hz
  simpa only [Finset.mul_sum, Finset.sum_mul, mul_assoc, Units.mul_inv_cancel_right,
    mul_one, Units.mul_inv] using he

/-- A tuple generates the unit as a left ideal exactly when its sum of star squares is invertible. -/
private lemma generates_gram {I A : Type*} [Fintype I] [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (x : I → A) :
    Generates x ↔ IsUnit (∑ i, star (x i) * x i) := by
  constructor
  · rintro ⟨z, hz⟩
    let a : A := ∑ i, star (x i) * x i
    let b : A := ∑ i, z i * star (z i)
    let r : ℝ := ‖b‖ + 1
    let c : A := algebraMap ℝ A r
    have hr : 0 < r := by dsimp [r]; positivity
    have hc : IsUnit c := (isUnit_iff_ne_zero.mpr hr.ne').map (algebraMap ℝ A)
    have hb : 0 ≤ b := Finset.sum_nonneg fun i _ => mul_star_self_nonneg (z i)
    have hbc : b ≤ c :=
      (CStarAlgebra.norm_le_iff_le_algebraMap b hr.le hb).mp (by dsimp [r]; linarith)
    have hcs : star c = c := (IsSelfAdjoint.all r).algebraMap A |>.star_eq
    have hcomm (v : A) : v * c = c * v := (Algebra.commutes r v).symm
    have hz' : ∑ i, star (x i) * star (z i) = 1 := by
      simpa only [star_sum, star_mul, star_one] using congrArg star hz
    have he (i : I) : star (c * x i - star (z i)) * (c * x i - star (z i)) =
        c * c * (star (x i) * x i) - c * (star (x i) * star (z i)) -
          c * (z i * x i) + z i * star (z i) := by
      simp only [star_sub, star_mul, hcs, star_star, sub_mul, mul_sub]
      rw [hcomm (star (x i)), mul_assoc c, ← mul_assoc (star (x i)) c (x i),
        hcomm (star (x i)), ← mul_assoc (z i) c (x i), hcomm (z i)]
      noncomm_ring
    have hp : 0 ≤ c * c * a - c - c + b := by
      have h := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        star_mul_self_nonneg (c * x i - star (z i))
      simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hz, hz', mul_one] at h
      exact h
    have hp' : c ≤ c * c * a := by
      have h := hp.trans (add_le_add_right hbc (c * c * a - c - c))
      rw [sub_add_cancel, sub_nonneg] at h
      exact h
    have hcpos : IsStrictlyPositive c := ⟨hb.trans hbc, hc⟩
    have hua := CStarAlgebra.isUnit_of_le c hp' hcpos
    have hv : (↑hc.unit⁻¹ : A) * c = 1 := hc.val_inv_mul
    have hunit := (hc.unit⁻¹).isUnit.mul ((hc.unit⁻¹).isUnit.mul hua)
    rw [mul_assoc c c, ← mul_assoc _ c (c * a), hv, one_mul, ← mul_assoc, hv, one_mul] at hunit
    exact hunit
  · intro h
    exact ⟨fun i => (↑h.unit⁻¹ : A) * star (x i), by
      simp only [mul_assoc, ← Finset.mul_sum, h.val_inv_mul]⟩

open Matrix

private lemma sum_fromBlocks {I U V A : Type*} [Fintype I] [AddCommMonoid A]
    (a : I → Matrix U U A) (b : I → Matrix U V A) (c : I → Matrix V U A)
    (d : I → Matrix V V A) :
    ∑ i, fromBlocks (a i) (b i) (c i) (d i) =
      fromBlocks (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) := by
  ext j k
  cases j <;> cases k <;> simp [Matrix.sum_apply]

private lemma generates_fromBlocks {I U V A : Type*} [Fintype I] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [Ring A]
    (a : I → Matrix U U A) (b : I → Matrix U V A) (c : I → Matrix V U A)
    (d : I → Matrix V V A) {p : I → Matrix U U A} {q : I → Matrix V V A}
    (hp : ∑ i, p i * a i = 1) (hb : ∑ i, p i * b i = 0) (hd : ∑ i, q i * d i = 1) :
    Generates (fun i => fromBlocks (a i) (b i) (c i) (d i)) := by
  let L : Matrix V U A := ∑ i, q i * c i
  refine ⟨fun i => fromBlocks (p i) 0 (-L * p i) (q i), ?_⟩
  simp_rw [fromBlocks_multiply, Matrix.zero_mul, add_zero]
  rw [sum_fromBlocks, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [Matrix.mul_assoc (-L), ← Matrix.mul_sum, hp, hb, hd]
  simp [L, Matrix.mul_one, Matrix.mul_zero, fromBlocks_one]

private lemma upper_elimination {U V A : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [Ring A] [StarRing A]
    (a : Matrix U U A) (b : Matrix U V A) (t : Matrix U V A) (d : Matrix V V A) :
    let T := fromBlocks (1 : Matrix U U A) (-t) 0 (1 : Matrix V V A)
    IsUnit T ∧
      star T * fromBlocks a b bᴴ (d + (bᴴ * t + tᴴ * b - tᴴ * a * t)) * T =
        fromBlocks a (b - a * t) (bᴴ - tᴴ * a) d := by
  dsimp only
  constructor
  · let T' := fromBlocks (1 : Matrix U U A) t 0 (1 : Matrix V V A)
    refine ⟨⟨fromBlocks (1 : Matrix U U A) (-t) 0 (1 : Matrix V V A), T', ?_, ?_⟩, rfl⟩ <;>
      simp only [T', fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.one_mul, add_zero, zero_add, neg_add_cancel, add_neg_cancel, fromBlocks_one]
  · rw [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose]
    simp only [conjTranspose_one, conjTranspose_zero, conjTranspose_neg,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      add_zero]
    congr 1 <;> simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg] <;> abel

private def MatrixApprox {I K A R : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    [CStarAlgebra A] [Ring R] (q : A →+* R) (scalars : I → R) : Prop :=
  ∀ x : I → Matrix K K A, (∀ i, IsSelfAdjoint (x i)) →
    (∀ i, (x i).map q = diagonal (fun _ => scalars i)) → ∀ ε : ℝ, 0 < ε →
    ∃ y : I → Matrix K K A, (∀ i, IsSelfAdjoint (y i)) ∧
      (∀ i, (y i).map q = diagonal (fun _ => scalars i)) ∧
      (∀ i j k, ‖x i j k - y i j k‖ < ε) ∧ Generates y

private lemma matrixApprox_reindex {I J K A R : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] [CStarAlgebra A] [Ring R] {q : A →+* R} {scalars : I → R}
    (e : J ≃ K) (h : MatrixApprox (K := J) q scalars) : MatrixApprox (K := K) q scalars := by
  intro x hx hq ε hε
  let f := Matrix.reindexRingEquiv A e
  have hf (z : Matrix J J A) (j k : K) : f z j k = z (e.symm j) (e.symm k) := rfl
  have hfs (z : Matrix K K A) (j k : J) : f.symm z j k = z (e j) (e k) := rfl
  obtain ⟨y, hy, hyq, hyd, hyg⟩ := h (fun i => f.symm (x i)) (by
    intro i
    apply Matrix.ext
    intro j k
    simpa only [Matrix.star_apply, hfs] using congrArg (fun m : Matrix K K A => m (e j) (e k))
      (hx i).star_eq) (by
    intro i
    ext j k
    simpa only [Matrix.map_apply, hfs, diagonal_apply, e.injective.eq_iff] using
      congrArg (fun m : Matrix K K R => m (e j) (e k)) (hq i)) ε hε
  refine ⟨fun i => f (y i), ?_, ?_, ?_, hyg.map f.toRingHom⟩
  · intro i
    apply Matrix.ext
    intro j k
    simpa only [Matrix.star_apply, hf] using congrArg
      (fun m : Matrix J J A => m (e.symm j) (e.symm k)) (hy i).star_eq
  · intro i
    ext j k
    simpa only [Matrix.map_apply, hf, diagonal_apply, e.symm.injective.eq_iff] using
      congrArg (fun m : Matrix J J R => m (e.symm j) (e.symm k)) (hyq i)
  · intro i j k
    simpa only [hfs, hf, e.apply_symm_apply] using hyd i (e.symm j) (e.symm k)


private lemma matrixApprox_blocks {I U V A R : Type*} [Fintype I] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [CStarAlgebra A] [Ring R]
    {q : A →+* R} {scalars : I → R} (hU : MatrixApprox (K := U) q scalars)
    (hV : MatrixApprox (K := V) q scalars) : MatrixApprox (K := U ⊕ V) q scalars := by
  intro x hx hxq ε hε
  let b (i : I) := (x i).toBlocks₁₂
  let c (i : I) := (x i).toBlocks₂₂
  have h₁₁ (i : I) : IsSelfAdjoint (x i).toBlocks₁₁ := by
    ext j k
    exact congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) A => M (.inl j) (.inl k)) (hx i).star_eq
  have h₂₂ (i : I) : (c i)ᴴ = c i := by
    ext j k
    exact congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) A => M (.inr j) (.inr k)) (hx i).star_eq
  have h₂₁ (i : I) : (x i).toBlocks₂₁ = (b i)ᴴ := by
    ext j k
    exact (congrArg (fun M : Matrix (U ⊕ V) (U ⊕ V) A => M (.inr j) (.inl k)) (hx i).star_eq).symm
  have hq₁₁ (i : I) : (x i).toBlocks₁₁.map q = diagonal (fun _ => scalars i) := by
    change ((x i).map q).toBlocks₁₁ = _
    simpa only [toBlocks₁₁_diagonal] using congrArg toBlocks₁₁ (hxq i)
  have hq₁₂ (i : I) : (b i).map q = 0 := by
    change ((x i).map q).toBlocks₁₂ = _
    simpa only [toBlocks₁₂_diagonal] using congrArg toBlocks₁₂ (hxq i)
  have hq₂₁ (i : I) : (b i)ᴴ.map q = 0 := by
    rw [← h₂₁ i]
    change ((x i).map q).toBlocks₂₁ = _
    simpa only [toBlocks₂₁_diagonal] using congrArg toBlocks₂₁ (hxq i)
  have hq₂₂ (i : I) : (c i).map q = diagonal (fun _ => scalars i) := by
    change ((x i).map q).toBlocks₂₂ = _
    simpa only [toBlocks₂₂_diagonal] using congrArg toBlocks₂₂ (hxq i)
  obtain ⟨a, ha, haq, had, p, hp⟩ := hU (fun i => (x i).toBlocks₁₁) h₁₁ hq₁₁ ε hε
  have has (i : I) : (a i)ᴴ = a i := (ha i).star_eq
  -- The left coefficients for the upper-left blocks give a shear that kills the same
  -- linear combination of the upper-right blocks.
  let t : Matrix U V A := ∑ i, p i * b i
  have htq : t.map q = 0 := by
    change q.toAddMonoidHom.mapMatrix (∑ i, p i * b i) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change (p i * b i).map q = 0
    rw [Matrix.map_mul, hq₁₂ i, Matrix.mul_zero]
  let C (i : I) := (b i)ᴴ * t + tᴴ * b i - tᴴ * a i * t
  have hCs (i : I) : (C i)ᴴ = C i := by
    simp only [C, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, has, Matrix.mul_assoc]
    rw [add_comm ((tᴴ) * b i)]
  have hCq (i : I) : (C i).map q = 0 := by
    change q.toAddMonoidHom.mapMatrix (_ + _ - _) = 0
    rw [map_sub, map_add]
    change ((b i)ᴴ * t).map q + (tᴴ * b i).map q - (tᴴ * a i * t).map q = 0
    simp only [Matrix.map_mul, htq, hq₁₂ i, Matrix.mul_zero, add_zero, sub_zero]
  obtain ⟨d, hd, hdq, hdd, w, hw⟩ := hV (fun i => c i - C i) (by
    intro i
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_sub, h₂₂, hCs]) (by
    intro i
    change q.toAddMonoidHom.mapMatrix (c i - C i) = _
    rw [map_sub]
    change (c i).map q - (C i).map q = _
    rw [hq₂₂ i, hCq i, sub_zero]) ε hε
  let y (i : I) := fromBlocks (a i) (b i) (b i)ᴴ (d i + C i)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    simp only [y, fromBlocks_conjTranspose, has, conjTranspose_conjTranspose, conjTranspose_add,
      hCs, show (d i)ᴴ = d i from (hd i).star_eq]
  · intro i
    have H : (d i + C i).map q = diagonal (fun _ => scalars i) := by
      change q.toAddMonoidHom.mapMatrix (d i + C i) = _
      rw [map_add]
      change (d i).map q + (C i).map q = _
      rw [hdq i, hCq i, add_zero]
    simp only [y, fromBlocks_map, haq, hq₁₂, hq₂₁, H, fromBlocks_diagonal]
    congr 1
    funext j
    cases j <;> rfl
  · intro i j k
    rcases j with j | j <;> rcases k with k | k
    · exact had i j k
    · change ‖x i (.inl j) (.inr k) - x i (.inl j) (.inr k)‖ < ε
      simpa only [sub_self, norm_zero]
    · have he := congrArg (fun M : Matrix V U A => M j k) (h₂₁ i)
      change x i (.inr j) (.inl k) = (b i)ᴴ j k at he
      simpa only [y, fromBlocks_apply₂₁, ← he, sub_self, norm_zero]
    · change ‖c i j k - (d i + C i) j k‖ < ε
      convert hdd i j k using 2
      simp only [Matrix.add_apply, Matrix.sub_apply]
      abel
  · let T := fromBlocks (1 : Matrix U U A) (-t) 0 (1 : Matrix V V A)
    have hT : IsUnit T := (upper_elimination (0 : Matrix U U A) 0 t 0).1
    apply Generates.congr_mul (l := star T) (r := T) _ hT
    have he (i : I) : star T * y i * T =
        fromBlocks (a i) (b i - a i * t) ((b i)ᴴ - tᴴ * a i) (d i) :=
      (upper_elimination (a i) (b i) t (d i)).2
    simp only [he]
    refine generates_fromBlocks a (fun i => b i - a i * t) _ d hp ?_ hw
    simp only [Matrix.mul_sub, Finset.sum_sub_distrib, ← Matrix.mul_assoc, ← Matrix.sum_mul,
      hp, Matrix.one_mul]
    exact sub_self t

private lemma matrixApprox_unique {I K A R : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    [Unique K] [CStarAlgebra A] [Ring R] {q : A →+* R} {scalars : I → R}
    (h : ∀ x : I → A, (∀ i, IsSelfAdjoint (x i)) → (∀ i, q (x i) = scalars i) →
      ∀ ε : ℝ, 0 < ε → ∃ y : I → A, (∀ i, IsSelfAdjoint (y i)) ∧
        (∀ i, q (y i) = scalars i) ∧ (∀ i, ‖x i - y i‖ < ε) ∧ Generates y) :
    MatrixApprox (K := K) q scalars := by
  intro x hx hxq ε hε
  obtain ⟨y, hy, hyq, hyd, hyg⟩ := h (fun i => x i default default) (by
    intro i
    exact congrArg (fun M : Matrix K K A => M default default) (hx i).star_eq) (by
    intro i
    simpa only [Matrix.map_apply, diagonal_apply_eq] using
      congrArg (fun M : Matrix K K R => M default default) (hxq i)) ε hε
  let f : A →+* Matrix K K A := Matrix.scalar K
  have hf (a : A) (j k : K) : f a j k = a := by
    rw [Subsingleton.elim k j]
    exact diagonal_apply_eq _ _
  refine ⟨fun i => f (y i), ?_, ?_, ?_, hyg.map f⟩
  · intro i
    ext j k
    simpa only [Matrix.star_apply, hf] using (hy i).star_eq
  · intro i
    ext j k
    have e : j = k := Subsingleton.elim _ _
    simp only [Matrix.map_apply, hf, diagonal_apply, e, if_true, hyq]
  · intro i j k
    change ‖x i j k - f (y i) j k‖ < ε
    rw [hf, Unique.eq_default j, Unique.eq_default k]
    exact hyd i

private lemma matrixApprox_fin {I A R : Type*} [Fintype I] [CStarAlgebra A] [Ring R]
    {q : A →+* R} {scalars : I → R} (h : MatrixApprox (K := Fin 1) q scalars) (n : ℕ) :
    MatrixApprox (K := Fin n) q scalars := by
  induction n with
  | zero =>
    intro x hx hxq ε hε
    exact ⟨x, hx, hxq, fun _ j => j.elim0, ⟨fun _ => 0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    exact matrixApprox_reindex e (matrixApprox_blocks h ih)


private lemma entrywise_small {K A : Type*} [Fintype K] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ M : Matrix K K A, (∀ j k, ‖M j k‖ < δ) → ‖CStarMatrix.ofMatrix M‖ < ε := by
  let f := CStarMatrix.ofMatrixL (m := K) (n := K) (A := A)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun M hM => ?_⟩
  have hd : dist M 0 < δ := by
    rw [dist_zero_right]
    exact (Matrix.norm_lt_iff hδ).2 hM
  change ‖f M‖ < ε
  simpa only [map_zero, dist_zero_right] using h hd

private lemma hasRR_matrix {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {k : ℕ} (h : HasRR A k) (n : ℕ) : HasRR (CStarMatrix (Fin n) (Fin n) A) k := by
  let q : A →+* PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have h₁ : MatrixApprox (K := Fin 1) q (fun _ : Fin (k + 1) => PUnit.unit) := by
    apply matrixApprox_unique
    intro x hx _ ε hε
    obtain ⟨y, hy, hyd, hyg⟩ := h x hx ε hε
    exact ⟨y, hy, fun _ => rfl, hyd, (generates_gram y).2 hyg⟩
  intro x hx ε hε
  obtain ⟨δ, hδ, hsmall⟩ := entrywise_small (K := Fin n) (A := A) hε
  let f := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := A)
  obtain ⟨y, hy, _, hyd, hyg⟩ := matrixApprox_fin h₁ n (fun i => f.symm (x i))
    (fun i => (hx i).map f.symm) (fun _ => Subsingleton.elim _ _) δ hδ
  refine ⟨fun i => f (y i), fun i => (hy i).map f, fun i => ?_,
    (generates_gram _).1 (hyg.map f.toRingEquiv.toRingHom)⟩
  have hs := hsmall (f.symm (x i) - y i) (hyd i)
  change ‖f (f.symm (x i) - y i)‖ < ε at hs
  simpa only [map_sub, f.apply_symm_apply] using hs

private lemma unitization_fst_re {B : Type*} [NonUnitalCStarAlgebra B]
    {u : Unitization ℂ B} (hu : IsSelfAdjoint u) : (u.fst.re : ℂ) = u.fst := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (congrArg (fun u : Unitization ℂ B => u.fst) hu.star_eq)
  simp [hr]

open scoped Topology in
/-- An invertible real change of tuple coordinates restores a prescribed nonzero scalar part. -/
private lemma hasRR_fixed_scalar {B : Type*} [NonUnitalCStarAlgebra B]
    {k : ℕ} (h : HasRR (Unitization ℂ B) k)
    (x : Fin (k + 1) → Unitization ℂ B) (hx : ∀ i, IsSelfAdjoint (x i))
    (j : Fin (k + 1)) (hj : (x j).fst ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin (k + 1) → Unitization ℂ B, (∀ i, IsSelfAdjoint (y i)) ∧
      (∀ i, (y i).fst = (x i).fst) ∧ (∀ i, ‖x i - y i‖ < ε) ∧ Generates y := by
  classical
  let ρ (u : Unitization ℂ B) := u.fst.re
  let c (v : Fin (k + 1) → Unitization ℂ B) (i : Fin (k + 1)) :=
    (ρ (x i) - ρ (v i)) / ρ (v j)
  let F (v : Fin (k + 1) → Unitization ℂ B) (i : Fin (k + 1)) := v i + c v i • v j
  have hjρ : ρ (x j) ≠ 0 := by
    intro he
    apply hj
    rw [← unitization_fst_re (hx j)]
    change (ρ (x j) : ℂ) = 0
    rw [he, Complex.ofReal_zero]
  have hρ (i : Fin (k + 1)) : Continuous (fun v : Fin (k + 1) → Unitization ℂ B => ρ (v i)) :=
    Complex.continuous_re.comp (Unitization.continuous_fst.comp (continuous_apply i))
  have hF : ContinuousAt F x := by
    apply continuousAt_pi.2
    intro i
    exact (continuous_apply i).continuousAt.add
      (((continuousAt_const.sub (hρ i).continuousAt).div (hρ j).continuousAt hjρ).smul
        (continuous_apply j).continuousAt)
  have hFx : F x = x := funext fun i => by simp [F, c]
  have hne := (hρ j).continuousAt.eventually_ne hjρ
  have hclose : ∀ᶠ v in 𝓝 x, dist (F v) x < ε := by
    have H : Metric.ball x ε ∈ 𝓝 (F x) := by
      rw [hFx]
      exact Metric.ball_mem_nhds x hε
    exact hF.tendsto.eventually (p := fun v => v ∈ Metric.ball x ε) H
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hne.and hclose)
  obtain ⟨v, hv, hvd, hvg⟩ := h x hx δ hδ
  have hball : v ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact (pi_norm_lt_iff hδ).2 hvd
  obtain ⟨hvρ, hvclose⟩ := hnear v hball
  have hsa (i : Fin (k + 1)) : IsSelfAdjoint (F v i) :=
    (hv i).add ((IsSelfAdjoint.all (c v i)).smul (hv j))
  refine ⟨F v, hsa, ?_, ?_, ?_⟩
  · intro i
    have he : ρ (F v i) = ρ (x i) := by
      simp only [F, ρ, Unitization.fst_add, Unitization.fst_smul, Complex.add_re,
        Complex.smul_re, smul_eq_mul]
      change ρ (v i) + c v i * ρ (v j) = ρ (x i)
      dsimp only [c]
      rw [div_mul_cancel₀ _ hvρ]
      abel
    rw [← unitization_fst_re (hsa i), ← unitization_fst_re (hx i)]
    exact congrArg Complex.ofReal he
  · intro i
    rw [dist_eq_norm, norm_sub_rev] at hvclose
    exact (pi_norm_lt_iff hε).1 hvclose i
  · obtain ⟨z, hz⟩ := (generates_gram v).2 hvg
    let Z := ∑ i, z i * algebraMap ℝ (Unitization ℂ B) (c v i)
    let t := algebraMap ℝ (Unitization ℂ B) (ρ (v j) / ρ (x j))
    have he : F v j = (ρ (x j) / ρ (v j)) • v j := by
      have he' : (1 : ℝ) + c v j = ρ (x j) / ρ (v j) := by
        dsimp only [c]
        field_simp
        ring
      simp only [F, ← he', add_smul, one_smul]
    have ht : t * F v j = v j := by
      rw [← Algebra.smul_def, he, smul_smul]
      field_simp
      exact one_smul ℝ _
    have hsum : ∑ i, z i * F v i = 1 + Z * v j := by
      simp only [F, mul_add, Finset.sum_add_distrib, hz, Algebra.smul_def, ← mul_assoc,
        ← Finset.sum_mul, Z]
    refine ⟨fun i => z i - if i = j then Z * t else 0, ?_⟩
    simp only [sub_mul, Finset.sum_sub_distrib, hsum, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, mul_assoc, ht, add_sub_cancel_right]


/-- The unitization embeds as the matrices whose scalar part is a scalar matrix. -/
private noncomputable def unitMatrix {K B : Type*} [Fintype K] [DecidableEq K]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    Unitization ℂ (CStarMatrix K K B) →⋆ₐ[ℂ] CStarMatrix K K (Unitization ℂ B) :=
  Unitization.starLift (CStarMatrix.mapₙₐ (Unitization.inrNonUnitalStarAlgHom ℂ B))

private lemma unitMatrix_entry {K B : Type*} [Fintype K] [DecidableEq K]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (u : Unitization ℂ (CStarMatrix K K B)) (j l : K) :
    unitMatrix u j l = ⟨if j = l then u.fst else 0, u.snd j l⟩ := by
  change (algebraMap ℂ (CStarMatrix K K (Unitization ℂ B)) u.fst +
    u.snd.map (fun b => (b : Unitization ℂ B))) j l = _
  rw [CStarMatrix.add_apply, CStarMatrix.algebraMap_apply, CStarMatrix.map_apply,
    Unitization.algebraMap_eq_inl]
  split <;> apply Unitization.ext <;> simp

private lemma unitMatrix_injective {K B : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    Function.Injective (unitMatrix (K := K) (B := B)) := by
  intro u v huv
  obtain ⟨j⟩ := (inferInstance : Nonempty K)
  apply Unitization.ext
  · have he := congrArg (fun M : CStarMatrix K K (Unitization ℂ B) => (M j j).fst) huv
    simpa [unitMatrix_entry] using he
  · apply CStarMatrix.ext
    intro j l
    have he := congrArg (fun M : CStarMatrix K K (Unitization ℂ B) => (M j l).snd) huv
    simpa only [unitMatrix_entry] using he

private lemma unitMatrix_preimage {K B : Type*} [Fintype K] [DecidableEq K]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (y : Matrix K K (Unitization ℂ B)) (s : ℂ)
    (hy : y.map (Unitization.fstHom (R := ℂ) (A := B)).toRingHom = diagonal (fun _ => s)) :
    ∃ v : Unitization ℂ (CStarMatrix K K B), unitMatrix v = CStarMatrix.ofMatrix y := by
  refine ⟨⟨s, CStarMatrix.ofMatrix (fun j l => (y j l).snd)⟩, ?_⟩
  apply CStarMatrix.ext
  intro j l
  rw [unitMatrix_entry]
  apply Unitization.ext
  · exact (diagonal_apply _ _ _).symm.trans (congrArg (fun M : Matrix K K ℂ => M j l) hy).symm
  · rfl

private lemma hasRR_unitMatrix_at {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {n k : ℕ} [Nonempty (Fin n)]
    (h : HasRR (Unitization ℂ B) k)
    (x : Fin (k + 1) → Unitization ℂ (CStarMatrix (Fin n) (Fin n) B))
    (hx : ∀ i, IsSelfAdjoint (x i)) (hx0 : (x 0).fst ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Fin (k + 1) → Unitization ℂ (CStarMatrix (Fin n) (Fin n) B),
      (∀ i, IsSelfAdjoint (y i)) ∧ (∀ i, ‖x i - y i‖ < ε) ∧
      IsUnit (∑ i, star (y i) * y i) := by
  classical
  let q := (Unitization.fstHom (R := ℂ) (A := B)).toRingHom
  let scalars (i : Fin (k + 1)) := (x i).fst
  have h₁ : MatrixApprox (K := Fin 1) q scalars := by
    apply matrixApprox_unique
    intro u hu huq δ hδ
    have huq' : ∀ i, (u i).fst = (x i).fst := huq
    have hu0 : (u 0).fst ≠ 0 := by rw [huq']; exact hx0
    obtain ⟨v, hv, hvq, hvd, hvg⟩ := hasRR_fixed_scalar h u hu 0 hu0 hδ
    exact ⟨v, hv, fun i => (hvq i).trans (huq' i), hvd, hvg⟩
  let f := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := Unitization ℂ B)
  let e := unitMatrix (K := Fin n) (B := B)
  have he : Function.Injective e := unitMatrix_injective
  have hxq (i : Fin (k + 1)) : (f.symm (e (x i))).map q = diagonal (fun _ => scalars i) := by
    ext j l
    change (e (x i) j l).fst = _
    rw [diagonal_apply, unitMatrix_entry]
  obtain ⟨δ, hδ, hsmall⟩ := entrywise_small (K := Fin n) (A := Unitization ℂ B) hε
  obtain ⟨y, hy, hyq, hyd, hyg⟩ := matrixApprox_fin h₁ n (fun i => f.symm (e (x i)))
    (fun i => ((hx i).map e).map f.symm) hxq δ hδ
  choose v hv using fun i => unitMatrix_preimage (y i) (scalars i) (hyq i)
  have hv' (i : Fin (k + 1)) : e (v i) = f (y i) := hv i
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    apply he
    rw [map_star, hv' i]
    exact ((hy i).map f).star_eq
  · intro i
    have hs := hsmall (f.symm (e (x i)) - y i) (hyd i)
    change ‖f (f.symm (e (x i)) - y i)‖ < ε at hs
    rw [map_sub, f.apply_symm_apply, ← hv' i, ← map_sub,
      NonUnitalStarAlgHom.norm_map e he] at hs
    exact hs
  · let g := ∑ i, star (v i) * v i
    have hs : IsSelfAdjoint g := by
      change star (∑ i, star (v i) * v i) = ∑ i, star (v i) * v i
      simp only [star_sum, star_mul, star_star]
    have hg : IsUnit (e g) := by
      dsimp only [g]
      rw [map_sum]
      simp only [map_mul, map_star, hv']
      exact (generates_gram _).1 (hyg.map f.toRingEquiv.toRingHom)
    apply (spectrum.zero_notMem_iff ℝ).mp
    have hg' := (spectrum.zero_notMem_iff ℝ).mpr hg
    exact (hs.map_spectrum_real e he) ▸ hg'

private lemma hasRR_unitMatrix {B : Type*} [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {n k : ℕ} (hn : 1 ≤ n) (h : HasRR (Unitization ℂ B) k) :
    HasRR (Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) k := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro x hx ε hε
  by_cases hzero : (x 0).fst = 0
  · let t := ε / 2
    have ht : 0 < t := by dsimp [t]; positivity
    let s : Unitization ℂ (CStarMatrix (Fin n) (Fin n) B) := Unitization.inl (t : ℂ)
    have hsa : IsSelfAdjoint s := by
      change IsSelfAdjoint (algebraMap ℂ _ (t : ℂ))
      exact (show IsSelfAdjoint (t : ℂ) from by simp [IsSelfAdjoint]).algebraMap _
    let x' := Function.update x 0 (x 0 + s)
    have hx' (i : Fin (k + 1)) : IsSelfAdjoint (x' i) := by
      by_cases hi : i = 0
      · subst i
        simpa only [x', Function.update_self] using
          (hx 0).add hsa
      · simpa only [x', Function.update_of_ne hi] using hx i
    have hx'0 : (x' 0).fst ≠ 0 := by
      have he : (x' 0).fst = (t : ℂ) := by
        simp [x', hzero, s]
      rw [he]
      exact_mod_cast ht.ne'
    obtain ⟨y, hy, hyd, hyg⟩ := hasRR_unitMatrix_at h x' hx' hx'0 ht
    refine ⟨y, hy, ?_, hyg⟩
    intro i
    have hd : ‖x i - x' i‖ ≤ t := by
      by_cases hi : i = 0
      · subst i
        rw [show x' 0 = x 0 + s from Function.update_self ..,
          show x 0 - (x 0 + s) = -s by abel, norm_neg]
        change ‖algebraMap ℂ (Unitization ℂ (CStarMatrix (Fin n) (Fin n) B)) (t : ℂ)‖ ≤ t
        rw [norm_algebraMap', Complex.norm_real, Real.norm_of_nonneg ht.le]
      · simp [x', Function.update_of_ne hi, ht.le]
    calc
      ‖x i - y i‖ = ‖(x i - x' i) + (x' i - y i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x i - x' i‖ + ‖x' i - y i‖ := norm_add_le _ _
      _ < ε := by linarith [hyd i, show t = ε / 2 from rfl]
  · exact hasRR_unitMatrix_at h x hx hzero hε

private lemma realRank_le {A D : Type*} [CStarAlgebra A] [CStarAlgebra D]
    (h : ∀ k, HasRR A k → HasRR D k) : realRank D ≤ realRank A := by
  unfold realRank
  apply le_sInf
  rintro _ ⟨k, hk, rfl⟩
  exact sInf_le (Set.mem_image_of_mem _ (h k hk))

end OMA.Mo351520

open OMA.Mo351520 in
theorem OMA.solution : type_of% @OMA.S_mo_351520.main := by
  constructor
  · intro A _ _ _ n _
    exact realRank_le fun _ h => hasRR_matrix h n
  · intro B _ _ _ n hn
    exact realRank_le fun _ h => hasRR_unitMatrix hn h
