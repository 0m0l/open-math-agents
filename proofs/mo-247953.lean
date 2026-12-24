import OMAStatements.S_mo_247953

open OMA.S_mo_247953

namespace OMA.P_mo_247953

open scoped TensorProduct
open TrivSqZeroExt Polynomial

abbrev P := Polynomial ℚ
abbrev E := TrivSqZeroExt P P

def gr (i : ℤ) : Submodule ℚ E where
  carrier := {x | (i ≠ 0 → x.fst = 0) ∧ (i ≠ -1 → x.snd = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun h => by simp [hx.1 h, hy.1 h], fun h => by simp [hx.2 h, hy.2 h]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩

lemma gr_mem (i : ℤ) (x : E) :
    x ∈ gr i ↔ (i ≠ 0 → x.fst = 0) ∧ (i ≠ -1 → x.snd = 0) := Iff.rfl

instance : SetLike.GradedMonoid gr where
  one_mem := by simp [gr_mem]
  mul_mem {i j x y} hx hy := by
    rw [gr_mem] at *
    constructor
    · intro h
      by_cases hi : i = 0
      · have hj : j ≠ 0 := by omega
        simp [hy.1 hj]
      · simp [hx.1 hi]
    · intro h
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · have hi' : i ≠ -1 := by omega
        have hj' : j ≠ -1 := by omega
        simp [hx.2 hi', hy.2 hj']
      · have hj' : j ≠ -1 := by omega
        have hi' : i ≠ -1 := by omega
        simp [hx.2 hi', hy.2 hj']
      · have hi' : i ≠ -1 := by omega
        have hj' : j ≠ -1 := by omega
        simp [hx.2 hi', hy.2 hj']
      · simp [hx.1 hi, hy.1 hj]

lemma gr_internal : DirectSum.IsInternal gr := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    by_cases hi : i = 0
    · subst i
      apply Disjoint.mono_right (c := gr (-1))
      · refine iSup_le fun j => iSup_le fun hj x hx => ?_
        rw [gr_mem] at *
        exact ⟨fun _ => hx.1 hj, fun h => (h rfl).elim⟩
      · rw [Submodule.disjoint_def]
        intro x hx hy
        apply TrivSqZeroExt.ext <;> simp [((gr_mem _ _).mp hx).2, ((gr_mem _ _).mp hy).1]
    · by_cases hi' : i = -1
      · subst i
        apply Disjoint.mono_right (c := gr 0)
        · refine iSup_le fun j => iSup_le fun hj x hx => ?_
          rw [gr_mem] at *
          exact ⟨fun h => (h rfl).elim, fun _ => hx.2 hj⟩
        · rw [Submodule.disjoint_def]
          intro x hx hy
          apply TrivSqZeroExt.ext <;> simp [((gr_mem _ _).mp hx).1, ((gr_mem _ _).mp hy).2]
      · have hz : gr i = ⊥ := by
          ext x
          rw [gr_mem, Submodule.mem_bot]
          constructor
          · intro h
            apply TrivSqZeroExt.ext <;> simp [h.1 hi, h.2 hi']
          · rintro rfl
            simp
        simp [hz]
  · apply top_unique
    intro x _
    rw [← inl_fst_add_inr_snd_eq x]
    exact Submodule.add_mem _ (le_iSup gr 0 (by simp [gr_mem]))
      (le_iSup gr (-1) (by simp [gr_mem]))

noncomputable instance : GradedAlgebra gr := gr_internal.gradedAlgebra

noncomputable abbrev GA : GradedCommAlg ℚ where
  carrier := E
  grade := gr
  gradedComm := by
    intro i j x y hx hy
    by_cases hi : i = 0
    · simp [hi, mul_comm]
    by_cases hj : j = 0
    · simp [hj, mul_comm]
    have hz : x.fst = 0 := ((gr_mem _ _).mp hx).1 hi
    have hw : y.fst = 0 := ((gr_mem _ _).mp hy).1 hj
    apply TrivSqZeroExt.ext <;> simp [hz, hw]

noncomputable def diff (p : P) : E →ₗ[ℚ] E where
  toFun x := inl (p * x.snd)
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [Algebra.mul_smul_comm]

noncomputable abbrev D (p : P) : CDGA ℚ where
  graded := GA
  d := diff p
  d_mem := by
    intro i x hx
    change x ∈ gr i at hx
    change inl (p * x.snd) ∈ gr (i + 1)
    rw [gr_mem] at *
    exact ⟨fun h => by have hh : i ≠ -1 := by omega
                       simp [hx.2 hh], by simp⟩
  d_sq := by intro x; change inl (p * (inl (p * x.snd) : E).snd) = 0; simp
  leibniz := by
    intro i x y hx
    change x ∈ gr i at hx
    change inl (p * (x * y).snd) =
      (inl (p * x.snd) : E) * y + (-1 : ℚ) ^ i • (x * (inl (p * y.snd) : E))
    rw [gr_mem] at hx
    by_cases hi : i = 0
    · subst i
      have h := hx.2 (by norm_num)
      apply TrivSqZeroExt.ext <;> simp [h, smul_eq_mul] <;> ring
    · by_cases hi' : i = -1
      · subst i
        have h := hx.1 (by norm_num)
        apply TrivSqZeroExt.ext <;> simp [h, op_smul_eq_smul, smul_eq_mul] <;> ring
      · have hz : x = 0 := by
          apply TrivSqZeroExt.ext <;> simp [hx.1 hi, hx.2 hi']
        simp [hz]

def qgr (i : ℤ) : Submodule ℚ ℚ := if i = 0 then ⊤ else ⊥

instance : SetLike.GradedMonoid qgr where
  one_mem := by simp [qgr]
  mul_mem {i j x y} hx hy := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [qgr]

noncomputable instance : GradedAlgebra qgr := by
  apply DirectSum.IsInternal.gradedAlgebra
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [qgr, if_pos rfl]
      have h : (⨆ (j : ℤ) (_ : j ≠ 0), qgr j) = ⊥ := by
        apply bot_unique
        exact iSup_le fun j => iSup_le fun hj => by simp [qgr, hj]
      simp [h]
    · simp [qgr, hi]
  · exact top_unique (by simpa [qgr] using le_iSup qgr 0)

noncomputable abbrev Q : CDGA ℚ where
  graded :=
    { carrier := ℚ
      grade := qgr
      gradedComm := by
        intro i j x y hx hy
        by_cases hi : i = 0
        · simp [hi, mul_comm]
        · have : x = 0 := by simpa [qgr, hi] using hx
          simp [this] }
  d := 0
  d_mem := by simp
  d_sq := by simp
  leibniz := by simp

noncomputable def incl : Hom Q (D 1) :=
  ⟨{ toAlgHom := Algebra.ofId ℚ E
     map_mem := by
       intro i x hx
       change x ∈ qgr i at hx
       change algebraMap ℚ E x ∈ gr i
       by_cases hi : i = 0
       · subst i
         simp [gr_mem, TrivSqZeroExt.algebraMap_eq_inl']
       · have : x = 0 := by simpa [qgr, hi] using hx
         simp [this] }, by
      intro x
      change algebraMap ℚ E 0 = (inl (1 * (algebraMap ℚ E x).snd) : E)
      simp [TrivSqZeroExt.algebraMap_eq_inl']⟩

lemma acyc : Acyclic (D X) := by
  constructor
  · intro x hx _
    change x ∈ gr 0 at hx
    have hs := ((gr_mem _ _).mp hx).2 (by norm_num)
    obtain ⟨p, hp⟩ := X_dvd_sub_C (p := x.fst)
    refine ⟨x.fst.coeff 0, inr p, by simp [gr_mem], ?_⟩
    apply TrivSqZeroExt.ext
    · change x.fst = _ + X * p
      rw [← hp]
      change x.fst = C (x.fst.coeff 0) + (x.fst - C (x.fst.coeff 0))
      ring
    · change x.snd = (algebraMap ℚ E _).snd + (inl (X * p) : E).snd
      simp [hs, TrivSqZeroExt.algebraMap_eq_inl']
  constructor
  · intro r y hy h
    have hh := congrArg (fun x : E => x.fst.coeff 0) h
    change (algebraMap ℚ E r).fst.coeff 0 = (X * y.snd).coeff 0 at hh
    simpa [TrivSqZeroExt.algebraMap_eq_inl', Polynomial.algebraMap_eq, coeff_X_mul_zero] using hh
  · intro i hi x hx hd
    change x ∈ gr i at hx
    change inl (X * x.snd) = (0 : E) at hd
    have hs : x.snd = 0 := by
      have hh := congrArg TrivSqZeroExt.fst hd
      simpa [Polynomial.X_ne_zero] using hh
    have hf := ((gr_mem _ _).mp hx).1 hi
    have hz : x = 0 := by apply TrivSqZeroExt.ext <;> simp [hs, hf]
    exact ⟨0, Submodule.zero_mem _, by simp [hz]⟩


abbrev R.{u} := ULift.{u} ℚ
abbrev F.{v} := ULift.{v} ℚ
abbrev T.{v} := ULift.{v} E

instance liftAlg.{u,v} (A : Type) [Ring A] [Algebra ℚ A] : Algebra R.{u} (ULift.{v} A) :=
  ULift.algebra' ℚ _

instance liftCharZero.{u} : CharZero R.{u} where
  cast_injective _ _ h := CharZero.cast_injective (R := ℚ) (congrArg ULift.down h)

abbrev rk.{u} : R.{u} →+* ℚ := ULift.ringEquiv.toRingHom

instance liftSurj.{u} : RingHomSurjective rk.{u} := ⟨ULift.ringEquiv.surjective⟩

def downL.{u,v} (A : Type) [Ring A] [Algebra ℚ A] : ULift.{v} A →ₛₗ[rk.{u}] A where
  toFun := ULift.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lgr.{u,v} (G : GradedCommAlg ℚ) (i : ℤ) : Submodule R.{u} (ULift.{v} G.carrier) :=
  Submodule.comap (downL.{u,v} G.carrier) (G.grade i)

lemma lgr_mem.{u,v} (G : GradedCommAlg ℚ) (i : ℤ) (x : ULift.{v} G.carrier) :
    x ∈ lgr.{u,v} G i ↔ x.down ∈ G.grade i := Iff.rfl

instance liftMonoid.{u,v} (G : GradedCommAlg ℚ) : SetLike.GradedMonoid (lgr.{u,v} G) where
  one_mem := by
    change (1 : G) ∈ G.grade 0
    exact SetLike.one_mem_graded G.grade
  mul_mem {i j x y} hx hy := by
    exact SetLike.mul_mem_graded (A := G.grade) hx hy

noncomputable instance liftGrading.{u,v} (G : GradedCommAlg ℚ) : GradedAlgebra (lgr.{u,v} G) := by
  apply DirectSum.IsInternal.gradedAlgebra
  let e := Submodule.orderIsoMapComapOfBijective (downL.{u,v} G.carrier) ULift.down_bijective
  have h := DirectSum.Decomposition.isInternal G.grade
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨h.1.map_orderIso e.symm, ?_⟩
  change (⨆ i, e.symm (G.grade i)) = ⊤
  rw [← e.symm.map_iSup, h.2, e.symm.map_top]

lemma downsign.{u} (i : ℤ) : ((-1 : R.{u}) ^ i).down = (-1 : ℚ) ^ i :=
  map_zpow₀ (ULift.ringEquiv : R.{u} ≃+* ℚ) _ _

noncomputable abbrev lGA.{u,v} (G : GradedCommAlg ℚ) : GradedCommAlg.{u,v} R.{u} where
  carrier := ULift.{v} G.carrier
  grade := lgr.{u,v} G
  gradedComm := by
    intro i j x y hx hy
    apply ULift.down_injective
    change x.down * y.down = ((-1 : R.{u}) ^ (i*j)).down • (y.down * x.down)
    rw [downsign]
    exact G.gradedComm i j x.down y.down hx hy

noncomputable abbrev lD.{u,v} (S : CDGA ℚ) : CDGA.{u,v} R.{u} where
  graded := lGA.{u,v} S.graded
  d := {
    toFun x := ULift.up (S.d x.down)
    map_add' x y := by apply ULift.down_injective; exact map_add S.d x.down y.down
    map_smul' r x := by apply ULift.down_injective; exact map_smul S.d r.down x.down }
  d_mem i x hx := S.d_mem i x.down hx
  d_sq x := by apply ULift.down_injective; exact S.d_sq x.down
  leibniz i x y hx := by
    apply ULift.down_injective
    change S.d (x.down * y.down) = S.d x.down * y.down +
      ((-1 : R.{u}) ^ i).down • (x.down * S.d y.down)
    rw [downsign]
    exact S.leibniz i x.down y.down hx

lemma lacyc.{u,v} (S : CDGA ℚ) (h : Acyclic S) : Acyclic (lD.{u,v} S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hd
    obtain ⟨r, y, hy, he⟩ := h.1 x.down hx (congrArg ULift.down hd)
    exact ⟨ULift.up r, ULift.up y, hy, ULift.down_injective he⟩
  · intro r y hy he
    exact ULift.down_injective (h.2.1 r.down y.down hy (congrArg ULift.down he))
  · intro i hi x hx hd
    obtain ⟨y, hy, he⟩ := h.2.2 i hi x.down hx (congrArg ULift.down hd)
    exact ⟨ULift.up y, hy, ULift.down_injective he⟩

noncomputable abbrev LQ.{u,v} := lD.{u,v} Q
noncomputable abbrev LC.{u,v} := lD.{u,v} (D 1)
noncomputable abbrev LK.{u,v} := lD.{u,v} (D X)

noncomputable def lhom.{u,v} {A B : CDGA ℚ} (f : Hom A B) : Hom (lD.{u,v} A) (lD.{u,v} B) :=
  ⟨{ toFun x := ULift.up (f.val x.down)
     map_one' := ULift.down_injective (map_one f.val)
     map_zero' := ULift.down_injective (map_zero f.val)
     map_mul' x y := ULift.down_injective (map_mul f.val x.down y.down)
     map_add' x y := ULift.down_injective (map_add f.val x.down y.down)
     commutes' r := ULift.down_injective (f.val.commutes r.down)
     map_mem := fun h => f.val.map_mem h }, fun x => ULift.down_injective (f.property x.down)⟩

noncomputable abbrev lincl.{u,v} := lhom.{u,v} incl

noncomputable def fEquiv.{u,v} : F.{v} ≃ₗ[R.{u}] R.{u} where
  toFun x := ULift.up x.down
  invFun x := ULift.up x.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ltensor.{u,v} : IsGradedTensorInclusion lincl.{u,v} LK.{u,v} := by
  letI : GradedAlgebra LQ.{u,v}.graded.grade := LQ.{u,v}.graded.grading
  letI : GradedAlgebra LK.{u,v}.graded.grade := LK.{u,v}.graded.grading
  letI : GradedAlgebra LC.{u,v}.graded.grade := LC.{u,v}.graded.grading
  refine ⟨GradedAlgHom.id R.{u} (lgr.{u,v} GA), ?_⟩
  let e := (TensorProduct.congr fEquiv.{u,v} (LinearEquiv.refl R.{u} T.{v})).trans (TensorProduct.lid R.{u} T.{v})
  have h : ((TensorProduct.lift (LinearMap.mul R.{u} T.{v})).comp
      (TensorProduct.map lincl.{u,v}.val.toAlgHom.toLinearMap LinearMap.id)) = e.toLinearMap := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply, LinearMap.mul_apply', LinearEquiv.coe_coe, e,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul]
    change lincl.{u,v}.val x * y = (fEquiv.{u,v} x) • y
    rw [Algebra.smul_def]
    rfl
  change Function.Bijective ((TensorProduct.lift (LinearMap.mul R.{u} T.{v})).comp
      (TensorProduct.map lincl.{u,v}.val.toAlgHom.toLinearMap LinearMap.id))
  rw [h]
  exact e.bijective

noncomputable def idQ.{u,v} : Hom LQ.{u,v} LQ.{u,v} := by
  letI : GradedAlgebra LQ.{u,v}.graded.grade := LQ.{u,v}.graded.grading
  exact ⟨GradedAlgHom.id R.{u} LQ.{u,v}.graded.grade, fun _ => rfl⟩

noncomputable def point.{u,v} : SimplexForms LQ.{u,v} 0 where
  obj := LQ.{u,v}
  incl := idQ.{u,v}
  coord := fun _ => 1
  coord_mem := by
    intro i
    change (1 : ℚ) ∈ qgr 0
    simp [qgr]
  sum_coord := by simp
  universal := by
    intro S g t ht hs
    letI : GradedAlgebra LQ.{u,v}.graded.grade := LQ.{u,v}.graded.grading
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · apply Subtype.ext
      apply GradedAlgHom.ext
      intro x
      rfl
    · intro i
      have hi : i = 0 := by omega
      subst i
      simpa using hs.symm
    · intro f hf
      apply Subtype.ext
      apply GradedAlgHom.ext
      intro x
      have h := congrArg (fun h : Hom LQ.{u,v} S => h.val x) hf.1
      exact h

end OMA.P_mo_247953

open OMA.P_mo_247953 TrivSqZeroExt Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247953.main) := by
  intro h
  have hh := h (ULift ℚ) LQ LQ LC LK lincl (lacyc _ acyc) ltensor
  obtain ⟨a, ha, _⟩ := hh 0 (fun m hm => by
    have e : m = 0 := by omega
    subst m
    exact point) idQ (fun m hm => by omega) (by intro m hm; omega) (by intro l m hl; omega)
  have bad := a.property (ULift.up (inr (1 : P)))
  change a.val (ULift.up (inl (1 * 1))) = 0 at bad
  rw [one_mul, inl_one] at bad
  have hm : a.val (ULift.up (1 : E)) = 1 := map_one a.val
  rw [hm] at bad
  exact (one_ne_zero : (1 : F) ≠ 0) bad
