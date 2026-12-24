import OMAStatements.S_mo_314916

open OMA.S_mo_314916
open TrivSqZeroExt

namespace OMA.P_mo_314916

def dn {R : Type} (a b : R) : DualNumber R := (a,b)

@[simp] lemma fst_dn {R : Type} (a b : R) : (dn a b).fst = a := rfl
@[simp] lemma snd_dn {R : Type} (a b : R) : (dn a b).snd = b := rfl

variable (k R : Type) [Field k] [CommRing R] [Algebra k R]

def grade (i : ℤ) : Submodule k (DualNumber R) :=
  if i = 0 then
    { carrier := {x | x.snd = 0}
      zero_mem' := rfl
      add_mem' := by simp_all
      smul_mem' := by simp_all }
  else if i = -1 then
    { carrier := {x | x.fst = 0}
      zero_mem' := rfl
      add_mem' := by simp_all
      smul_mem' := by simp_all }
  else ⊥

@[simp] lemma mem_grade_zero (x : DualNumber R) : x ∈ grade k R 0 ↔ x.snd = 0 := by
  rfl

@[simp] lemma mem_grade_neg (x : DualNumber R) : x ∈ grade k R (-1) ↔ x.fst = 0 := by
  rfl

lemma grade_other (i : ℤ) (h : i ≠ 0) (h' : i ≠ -1) : grade k R i = ⊥ := by
  simp [grade, h, h']

lemma grade_disjoint : Disjoint (grade k R 0) (grade k R (-1)) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  exact TrivSqZeroExt.ext (by simpa using hy) (by simpa using hx)

noncomputable def graded : GradedAlgebra (grade k R) where
  one_mem := by simp
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · subst i
      simpa using (show a * b ∈ grade k R j from by
        by_cases hj : j = 0
        · subst j; simp_all
        by_cases hj' : j = -1
        · subst j; simp_all
        rw [grade_other k R j hj hj', Submodule.mem_bot] at hb ⊢
        simp [hb])
    by_cases hi' : i = -1
    · subst i
      by_cases hj : j = 0
      · subst j; simp_all
      by_cases hj' : j = -1
      · subst j
        have hab : a * b = 0 := TrivSqZeroExt.ext (by simp_all) (by simp_all)
        rw [hab]
        exact Submodule.zero_mem _
      rw [grade_other k R j hj hj', Submodule.mem_bot] at hb
      simp [hb]
    rw [grade_other k R i hi hi', Submodule.mem_bot] at ha
    simp [ha]
  toDecomposition := DirectSum.IsInternal.chooseDecomposition (grade k R) (by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i = 0
      · subst i
        apply (grade_disjoint k R).mono_right
        refine iSup₂_le fun j hj => ?_
        by_cases h : j = -1
        · simp [h]
        · simp [grade_other k R j hj h]
      by_cases hi' : i = -1
      · subst i
        apply (grade_disjoint k R).symm.mono_right
        refine iSup₂_le fun j hj => ?_
        by_cases h : j = 0
        · simp [h]
        · simp [grade_other k R j h hj]
      simp [grade_other k R i hi hi']
    · rw [eq_top_iff]
      intro x _
      rw [← inl_fst_add_inr_snd_eq x]
      apply add_mem
      · exact (le_iSup (grade k R) 0) (by simp)
      · exact (le_iSup (grade k R) (-1)) (by simp))

def diff (e : R) : DualNumber R →ₗ[k] DualNumber R where
  toFun x := inl (e * x.snd)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [Algebra.mul_smul_comm]

@[simp] lemma diff_apply (e : R) (x : DualNumber R) :
    diff k R e x = inl (e * x.snd) := rfl

noncomputable abbrev D (e : R) : CDGA k where
  carrier := DualNumber R
  ring := inferInstance
  algebra := inferInstance
  deg := grade k R
  graded := graded k R
  d := diff k R e
  d_mem := by
    intro i a ha
    by_cases h : i = -1
    · subst i; simp [-DualNumber.inr_eq_smul_eps]
    by_cases h' : i = 0
    · subst i; simp at ha; simp [ha, -DualNumber.inr_eq_smul_eps]
    rw [grade_other k R i h' h, Submodule.mem_bot] at ha
    simp [ha]
  d_d := by intro a; simp [-DualNumber.inr_eq_smul_eps]
  leibniz := by
    intro i a b ha
    by_cases h : i = 0
    · subst i; simp at ha
      apply TrivSqZeroExt.ext <;> simp [ha, mul_left_comm, -DualNumber.inr_eq_smul_eps]
    by_cases h' : i = -1
    · subst i; simp at ha
      apply TrivSqZeroExt.ext <;> simp [ha, -DualNumber.inr_eq_smul_eps] <;> ring
    rw [grade_other k R i h h', Submodule.mem_bot] at ha
    simp [ha]
  comm := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · subst i; simp [mul_comm]
    by_cases hj : j = 0
    · subst j; simp [mul_comm]
    by_cases hi' : i = -1
    · subst i
      by_cases hj' : j = -1
      · subst j
        simp at ha hb
        have h : a * b = 0 := TrivSqZeroExt.ext (by simp [ha, hb]) (by simp [ha, hb])
        simp [h, mul_comm b a]
      rw [grade_other k R j hj hj', Submodule.mem_bot] at hb
      simp [hb]
    rw [grade_other k R i hi hi', Submodule.mem_bot] at ha
    simp [ha]
  sq_zero := by
    intro i a ha ho
    by_cases hi : i = 0
    · subst i; simp at ho
    by_cases hi' : i = -1
    · subst i; simp at ha
      exact TrivSqZeroExt.ext (by simp [ha]) (by simp [ha])
    rw [grade_other k R i hi hi', Submodule.mem_bot] at ha
    simp [ha]

lemma homogeneous (f : R →ₐ[k] k) :
    letI := graded k R
    Ideal.IsHomogeneous (grade k R) (RingHom.ker ((f.comp (fstHom k R R)).toRingHom)) := by
  letI := graded k R
  intro i x hx
  change f x.fst = 0 at hx
  change f (DirectSum.decompose (grade k R) x i : DualNumber R).fst = 0
  have ha : inl x.fst ∈ grade k R 0 := by simp
  have hb : inr x.snd ∈ grade k R (-1) := by simp
  rw [← inl_fst_add_inr_snd_eq x, DirectSum.decompose_add]
  change f (((DirectSum.decompose (grade k R) (inl x.fst) i : DualNumber R) +
    (DirectSum.decompose (grade k R) (inr x.snd) i : DualNumber R)).fst) = 0
  by_cases hi : i = 0
  · subst i
    rw [DirectSum.decompose_of_mem_same _ ha,
      DirectSum.decompose_of_mem_ne _ hb (by decide : (-1 : ℤ) ≠ 0)]
    simpa
  by_cases hi' : i = -1
  · subst i
    rw [DirectSum.decompose_of_mem_same _ hb,
      DirectSum.decompose_of_mem_ne _ ha (by decide : (0 : ℤ) ≠ -1)]
    simp
  rw [DirectSum.decompose_of_mem_ne _ ha (Ne.symm hi),
    DirectSum.decompose_of_mem_ne _ hb (Ne.symm hi')]
  simp

def phi : DualNumber k →ₐ[k] DualNumber (DualNumber k) where
  toFun x := dn (inl x.fst) (inr x.snd)
  map_one' := by apply TrivSqZeroExt.ext <;> simp [-DualNumber.inr_eq_smul_eps]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [-DualNumber.inr_eq_smul_eps]
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp [-DualNumber.inr_eq_smul_eps]
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [-DualNumber.inr_eq_smul_eps]
  commutes' c := by
    apply TrivSqZeroExt.ext <;> simp [algebraMap_eq_inl']

@[simp] lemma phi_apply (x : DualNumber k) :
    phi k x = dn (inl x.fst) (inr x.snd) := rfl

lemma pos (i : ℤ) (hi : 0 < i) : grade k R i = ⊥ :=
  grade_other k R i (by omega) (by omega)

lemma sq_m :
    sq (k := k) (RingHom.ker (fstHom k k k).toRingHom) = ⊥ := by
  rw [eq_bot_iff, OMA.S_mo_314916.sq, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  rw [SetLike.mem_coe, Submodule.mem_bot]
  exact TrivSqZeroExt.ext (by simp [ha, hb]) (by simp [ha, hb])


abbrev M (k : Type) [Field k] : Ideal (DualNumber k) := RingHom.ker (fstHom k k k).toRingHom

abbrev N (k : Type) [Field k] : Ideal (DualNumber (DualNumber k)) :=
  RingHom.ker ((fstHom k k k).comp (fstHom k (DualNumber k) (DualNumber k))).toRingHom

lemma left_closed (a : DualNumber k) (_ha : a ∈ M k) : diff k k 0 a ∈ M k := by
  change (diff k k 0 a).fst = 0
  simp [-DualNumber.inr_eq_smul_eps]

lemma right_closed (b : DualNumber (DualNumber k)) (_hb : b ∈ N k) :
    diff k (DualNumber k) DualNumber.eps b ∈ N k := by
  change (diff k (DualNumber k) DualNumber.eps b).fst.fst = 0
  simp [-DualNumber.inr_eq_smul_eps]

lemma preserves_grade (i : ℤ) (a : DualNumber k) (ha : a ∈ grade k k i) :
    phi k a ∈ grade k (DualNumber k) i := by
  by_cases hi : i = 0
  · subst i
    rw [mem_grade_zero] at ha ⊢
    change inr a.snd = 0
    simp [ha]
  by_cases hi' : i = -1
  · subst i
    rw [mem_grade_neg] at ha ⊢
    change inl a.fst = 0
    simp [ha]
  rw [grade_other k k i hi hi', Submodule.mem_bot] at ha
  rw [ha, map_zero]
  exact Submodule.zero_mem _

lemma diff_zero (a : DualNumber k) : diff k k 0 a = 0 := by
  rw [diff_apply, zero_mul, inl_zero]

lemma diff_eps (a : DualNumber (DualNumber k)) :
    diff k (DualNumber k) DualNumber.eps a = inl (inr a.snd.fst) := by
  rw [diff_apply]
  congr 1
  apply TrivSqZeroExt.ext <;> simp [-DualNumber.inr_eq_smul_eps]

lemma chain_map (a : DualNumber k) :
    phi k (diff k k 0 a) = diff k (DualNumber k) DualNumber.eps (phi k a) := by
  rw [diff_zero, map_zero, diff_eps]
  change (0 : DualNumber (DualNumber k)) = inl (inr 0)
  simp

lemma quasi : InducesQuasiIso (diff k k 0) (diff k (DualNumber k) DualNumber.eps)
    (phi k).toLinearMap ⊥ ⊥ := by
  constructor
  · intro y hy
    rw [Submodule.mem_bot, diff_eps] at hy
    have hy' : y.snd.fst = 0 := by
      have h := congrArg (fun x : DualNumber (DualNumber k) => x.fst.snd) hy
      simpa [-DualNumber.inr_eq_smul_eps] using h
    refine ⟨dn y.fst.fst y.snd.snd, ?_, dn 0 (inl (-y.fst.snd)), ?_⟩
    · rw [Submodule.mem_bot, diff_zero]
    · rw [Submodule.mem_bot]
      change phi k _ - y - diff k (DualNumber k) DualNumber.eps _ = 0
      rw [phi_apply, diff_eps]
      apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
        simp only [fst_sub, snd_sub, fst_dn, snd_dn, fst_inl, snd_inl, fst_inr, snd_inr,
          fst_zero, snd_zero, hy', sub_self, sub_zero, zero_sub]
  · intro x hx ⟨z, hz⟩
    rw [Submodule.mem_bot] at hz
    change phi k x - diff k (DualNumber k) DualNumber.eps z = 0 at hz
    rw [phi_apply, diff_eps] at hz
    have h1 : x.fst = 0 := by
      simpa only [fst_sub, snd_sub, fst_dn, snd_dn, fst_inl, snd_inl, fst_inr, snd_inr,
        fst_zero, snd_zero, sub_zero] using congrArg (fun x : DualNumber (DualNumber k) => x.fst.fst) hz
    have h2 : x.snd = 0 := by
      simpa only [fst_sub, snd_sub, fst_dn, snd_dn, fst_inl, snd_inl, fst_inr, snd_inr,
        fst_zero, snd_zero, sub_zero] using congrArg (fun x : DualNumber (DualNumber k) => x.snd.snd) hz
    refine ⟨0, ?_⟩
    rw [Submodule.mem_bot, diff_zero, sub_zero]
    exact TrivSqZeroExt.ext (by simpa using h1) (by simpa using h2)

lemma not_quasi : ¬ InducesQuasiIso (diff k k 0) (diff k (DualNumber k) DualNumber.eps)
    (phi k).toLinearMap (sq (k := k) (M k)) (sq (k := k) (N k)) := by
  intro hh
  have hm0 : sq (k := k) (M k) = ⊥ := sq_m k
  have hx : phi k (DualNumber.eps : DualNumber k) ∈ sq (k := k) (N k) := by
    apply Submodule.subset_span
    refine ⟨inl (DualNumber.eps : DualNumber k), ?_, inr 1, ?_, ?_⟩
    · rfl
    · rfl
    · apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [-DualNumber.inr_eq_smul_eps]
  obtain ⟨w, hw⟩ := hh.2 (DualNumber.eps : DualNumber k) (by rw [hm0, Submodule.mem_bot, diff_zero])
    ⟨0, by
      change phi k DualNumber.eps - diff k (DualNumber k) DualNumber.eps 0 ∈ sq (k := k) (N k)
      rw [diff_eps]; simpa only [snd_zero, fst_zero, inr_zero, inl_zero, sub_zero] using hx⟩
  rw [hm0, Submodule.mem_bot, diff_zero, sub_zero] at hw
  have := congrArg (fun x : DualNumber k => x.snd) hw
  simp [-DualNumber.inr_eq_smul_eps] at this

end OMA.P_mo_314916

open OMA.P_mo_314916

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ h
  have hm : (M k).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨inl x, rfl⟩)
  have hn : (N k).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨inl (inl x), rfl⟩)
  exact not_quasi k (h (D k k 0) (D k (DualNumber k) DualNumber.eps) (M k) (N k) (phi k)
    (pos k k) (pos k (DualNumber k)) hm
    (by exact inferInstanceAs (M k).IsTwoSided)
    (homogeneous k k (AlgHom.id k k)) (left_closed k) hn
    (by exact inferInstanceAs (N k).IsTwoSided)
    (homogeneous k (DualNumber k) (fstHom k k k)) (right_closed k)
    (preserves_grade k) (chain_map k) (quasi k) (by
      intro a ha
      exact ha))
