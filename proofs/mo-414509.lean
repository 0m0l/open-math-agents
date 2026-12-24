import OMAStatements.S_mo_414509
import Mathlib

open OMA.S_mo_414509 InnerProductSpace

namespace OMA_H_S

variable {n : ℕ}

noncomputable def W (p : SphereFrame n) : Fin (n+1) → Amb n := Fin.cons p.1.1 p.1.2

lemma li (p : SphereFrame n) : LinearIndependent ℝ (W p) := p.2.2.2

lemma contW (k : Fin (n+1)) : Continuous (fun p : SphereFrame n => W p k) := by
  have h : Continuous (fun p : SphereFrame n => p.1) := continuous_subtype_val
  refine Fin.cases ?_ (fun i => ?_) k
  · exact continuous_fst.comp h
  · exact (continuous_apply i).comp (continuous_snd.comp h)

lemma contG (k : Fin (n+1)) : Continuous (fun p : SphereFrame n => gramSchmidt ℝ (W p) k) := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have h : (fun p : SphereFrame n => gramSchmidt ℝ (W p) k) = fun p => W p k -
        ∑ i ∈ Finset.Iio k, (inner ℝ (gramSchmidt ℝ (W p) i) (W p k) /
          ‖gramSchmidt ℝ (W p) i‖ ^ 2) • gramSchmidt ℝ (W p) i := by
      funext p
      rw [gramSchmidt_def]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Submodule.starProjection_singleton]
      rfl
    rw [h]
    refine (contW k).sub (continuous_finset_sum _ (fun i hi => ?_))
    have hi' := ih i (Finset.mem_Iio.1 hi)
    refine Continuous.smul (M := ℝ) (X := Amb n) (Continuous.div (Continuous.inner (𝕜 := ℝ) hi' (contW k)) (hi'.norm.pow 2) (fun p => ?_)) hi'
    exact pow_ne_zero _ (norm_ne_zero_iff.2 (gramSchmidt_ne_zero i (li p)))

noncomputable def E' (p : SphereFrame n) : Fin (n+1) → Amb n := gramSchmidtNormed ℝ (W p)

lemma contE (k : Fin (n+1)) : Continuous (fun p : SphereFrame n => E' p k) := by
  unfold E' gramSchmidtNormed
  refine Continuous.smul (M := ℝ) (X := Amb n) ?_ (contG k)
  refine Continuous.inv₀ (contG k).norm (fun p => ?_)
  exact norm_ne_zero_iff.2 (gramSchmidt_ne_zero k (li p))

lemma on (p : SphereFrame n) : Orthonormal ℝ (E' p) := gramSchmidtNormed_orthonormal (li p)

lemma E0 (p : SphereFrame n) : E' p 0 = p.1.1 := by
  have h : gramSchmidt ℝ (W p) 0 = p.1.1 := by
    rw [gramSchmidt_def]
    have : Finset.Iio (0 : Fin (n+1)) = ∅ := by
      ext i; simp
    rw [this, Finset.sum_empty, sub_zero]
    rfl
  unfold E' gramSchmidtNormed
  rw [h, p.2.1]
  simp

noncomputable def R (p : SphereFrame n) : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  ⟨Matrix.of (fun j k => E' p k j), by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    have h := orthonormal_iff_ite.1 (on p) a b
    rw [PiLp.inner_apply] at h
    rw [Matrix.one_apply, ← h]
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, mul_comm]⟩

lemma contR : Continuous (R (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix (fun j k => ?_)
  exact (PiLp.continuous_apply 2 _ j).comp (contE k)

lemma contI : Continuous (inclFrame n) := by
  refine Continuous.subtype_mk ?_ _
  have h : ∀ k, Continuous (fun M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ => matCol M.1 k) := by
    intro k
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun j => ?_))
    exact continuous_subtype_val.matrix_elem j k
  exact (h 0).prodMk (continuous_pi (fun i => h i.succ))

lemma RI (M : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) : R (inclFrame n M) = M := by
  have hW : W (inclFrame n M) = matCol M.1 := by
    funext k; refine Fin.cases rfl (fun _ => rfl) k
  have hM : M.1.transpose * M.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp M.2
  have ho : Orthonormal ℝ (matCol M.1) := by
    rw [orthonormal_iff_ite]
    intro a b
    have h := congrFun (congrFun hM a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    change ∑ j : Fin (n + 1), M.1 j b * M.1 j a = if a = b then 1 else 0
    simpa only [mul_comm] using h
  have hE : E' (inclFrame n M) = matCol M.1 := by
    funext k
    unfold E' gramSchmidtNormed
    rw [hW, gramSchmidt_of_orthogonal ℝ (fun a b hab => ho.2 hab), ho.1 k]
    simp
  apply Subtype.ext
  ext j k
  show E' (inclFrame n M) k j = M.1 j k
  rw [hE]
  rfl

noncomputable def Z (t : ℝ) (p : SphereFrame n) (k : Fin (n+1)) : Amb n :=
  t • W p k + (1 - t) • E' p k

lemma Z0 (t : ℝ) (p : SphereFrame n) : Z t p 0 = p.1.1 := by
  unfold Z
  rw [E0]
  show t • p.1.1 + (1 - t) • p.1.1 = p.1.1
  rw [← add_smul]
  simp

lemma Zli (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (p : SphereFrame n) : LinearIndependent ℝ (Z t p) := by
  classical
  have hg : ∀ k, 0 < ‖gramSchmidt ℝ (W p) k‖ :=
    fun k => norm_pos_iff.2 (gramSchmidt_ne_zero k (li p))
  have hd : ∀ k, inner ℝ (E' p k) (W p k) = ‖gramSchmidt ℝ (W p) k‖ := by
    intro k
    have h : inner ℝ (gramSchmidt ℝ (W p) k) (W p k) = ‖gramSchmidt ℝ (W p) k‖ ^ 2 := by
      conv_lhs => arg 3; rw [gramSchmidt_def'' ℝ (W p) k]
      rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, real_inner_self_eq_norm_sq]
      intro i hi
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ (W p) (Finset.mem_Iio.1 hi).ne', mul_zero]
    unfold E' gramSchmidtNormed
    rw [real_inner_smul_left, h]
    have := (hg k).ne'
    simp only [RCLike.ofReal_real_eq_id, id]
    field_simp
  have hlt : ∀ j k, j < k → inner ℝ (E' p k) (Z t p j) = 0 := by
    intro j k hjk
    have a : inner ℝ (E' p k) (W p j) = 0 := by
      unfold E' gramSchmidtNormed
      rw [real_inner_smul_left, gramSchmidt_inv_triangular ℝ (W p) hjk, mul_zero]
    unfold Z
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, a, (on p).2 hjk.ne']
    ring
  have hkk : ∀ k, 0 < inner ℝ (E' p k) (Z t p k) := by
    intro k
    unfold Z
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hd,
      real_inner_self_eq_norm_sq, (on p).1 k]
    rcases h0.lt_or_eq with h | h
    · have := mul_pos h (hg k)
      nlinarith
    · subst h; norm_num
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  by_contra hc
  rw [not_forall] at hc
  have hne : (Finset.univ.filter (fun i => g i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, by simpa using hi⟩
  set k := (Finset.univ.filter (fun i => g i ≠ 0)).max' hne with hk
  have hgk : g k ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
  have h := congrArg (fun v => inner ℝ (E' p k) v) hsum
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at h
  rw [Finset.sum_eq_single k] at h
  · exact (mul_ne_zero hgk (hkk k).ne') h
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj' | hj'
    · rw [hlt j k hj', mul_zero]
    · have : g j = 0 := by
        by_contra hgj
        have := Finset.le_max' (Finset.univ.filter (fun i => g i ≠ 0)) j (by simpa using hgj)
        exact absurd hj' (not_lt.2 this)
      rw [this, zero_mul]
  · simp

noncomputable def H (q : unitInterval × SphereFrame n) : SphereFrame n :=
  ⟨(q.2.1.1, fun i => Z q.1.1 q.2 i.succ), by
    have hc : Fin.cons q.2.1.1 (fun i : Fin n => Z q.1.1 q.2 i.succ) = Z q.1.1 q.2 := by
      funext k
      refine Fin.cases ?_ (fun _ => rfl) k
      exact (Z0 _ _).symm
    refine ⟨q.2.2.1, fun i => ?_, ?_⟩
    · have a : inner ℝ q.2.1.1 (W q.2 i.succ) = 0 := q.2.2.2.1 i
      have b : inner ℝ q.2.1.1 (E' q.2 i.succ) = 0 := by
        rw [← E0]; exact (on q.2).2 (Fin.succ_ne_zero i).symm
      show inner ℝ q.2.1.1 (Z q.1.1 q.2 i.succ) = 0
      unfold Z
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, a, b]
      ring
    · show LinearIndependent ℝ (Fin.cons q.2.1.1 (fun i : Fin n => Z q.1.1 q.2 i.succ))
      rw [hc]
      exact Zli _ q.1.2.1 q.1.2.2 _⟩

lemma contH : Continuous (H (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous (fun q : unitInterval × SphereFrame n => q.2.1) :=
    continuous_subtype_val.comp continuous_snd
  refine (continuous_fst.comp h).prodMk (continuous_pi (fun i => ?_))
  have ht : Continuous (fun q : unitInterval × SphereFrame n => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (ht.smul ((contW i.succ).comp continuous_snd)).add
    ((continuous_const.sub ht).smul ((contE i.succ).comp continuous_snd))

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_414509.main := by
  intro n
  refine ⟨{ toFun := ⟨inclFrame n, contI⟩, invFun := ⟨R, contR⟩, left_inv := ?_, right_inv := ?_ },
    fun M => rfl⟩
  · have : (⟨R, contR⟩ : C(SphereFrame n, _)).comp ⟨inclFrame n, contI⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext (fun M => RI M)
    rw [this]
  · refine ⟨{ toFun := H, continuous_toFun := contH, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro p
      apply Subtype.ext
      refine Prod.ext ?_ (funext fun i => ?_)
      · exact (E0 p).symm
      · show Z 0 p i.succ = E' p i.succ
        simp [Z]
    · intro p
      apply Subtype.ext
      refine Prod.ext rfl (funext fun i => ?_)
      show Z 1 p i.succ = p.1.2 i
      simp [Z, W]
