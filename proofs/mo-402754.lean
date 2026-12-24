import OMAStatements.S_mo_402754

open OMA.S_mo_402754
open scoped TensorProduct

namespace OMA.P_mo_402754

abbrev Word := List Bool

abbrev Sh := Word →₀ ℚ

noncomputable def consMap (a : Bool) : Sh →ₗ[ℚ] Sh :=
  Finsupp.lmapDomain ℚ ℚ (a :: ·)

noncomputable def snocMap (a : Bool) : Sh →ₗ[ℚ] Sh :=
  Finsupp.lmapDomain ℚ ℚ (· ++ [a])

@[simp]
lemma consMap_single (a : Bool) (w : Word) (c : ℚ) :
    consMap a (Finsupp.single w c) = Finsupp.single (a :: w) c := by
  simp [consMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

@[simp]
lemma snocMap_single (a : Bool) (w : Word) (c : ℚ) :
    snocMap a (Finsupp.single w c) = Finsupp.single (w ++ [a]) c := by
  simp [snocMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma consMap_snocMap_comm (a b : Bool) (x : Sh) :
    consMap a (snocMap b x) = snocMap b (consMap a x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w c => simp [List.cons_append]

noncomputable def shWord : Word → Word → Sh
  | [], v => Finsupp.single v 1
  | u, [] => Finsupp.single u 1
  | a :: u, b :: v => consMap a (shWord u (b :: v)) + consMap b (shWord (a :: u) v)

@[simp]
lemma shWord_nil_left (v : Word) : shWord [] v = Finsupp.single v 1 := by
  rw [shWord]

@[simp]
lemma shWord_nil_right (u : Word) : shWord u [] = Finsupp.single u 1 := by
  cases u <;> simp [shWord]

lemma shWord_cons_cons (a b : Bool) (u v : Word) :
    shWord (a :: u) (b :: v) = consMap a (shWord u (b :: v)) + consMap b (shWord (a :: u) v) := by
  rw [shWord]

lemma shWord_comm_aux : ∀ n : ℕ, ∀ u v : Word, u.length + v.length ≤ n →
    shWord u v = shWord v u
  | 0, [], [], _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | 0, [], _ :: _, h => by simp at h
  | n + 1, [], v, _ => by simp
  | n + 1, u, [], _ => by simp
  | n + 1, a :: u, b :: v, h => by
    rw [shWord_cons_cons, shWord_cons_cons, add_comm]
    congr 1
    · exact congrArg (consMap b) (shWord_comm_aux n (a :: u) v (by simp only [List.length_cons] at h ⊢; omega))
    · exact congrArg (consMap a) (shWord_comm_aux n u (b :: v) (by simp only [List.length_cons] at h ⊢; omega))

lemma shWord_comm (u v : Word) : shWord u v = shWord v u :=
  shWord_comm_aux (u.length + v.length) u v le_rfl

noncomputable def shMul : Sh →ₗ[ℚ] Sh →ₗ[ℚ] Sh :=
  Finsupp.linearCombination ℚ (fun u => Finsupp.linearCombination ℚ (shWord u))

@[simp]
lemma shMul_single_single (u v : Word) :
    shMul (Finsupp.single u 1) (Finsupp.single v 1) = shWord u v := by
  simp [shMul]

lemma shMul_comm (x y : Sh) : shMul x y = shMul y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
    | single v d =>
      have h1 : Finsupp.single u c = c • Finsupp.single u 1 := by simp
      have h2 : Finsupp.single v d = d • Finsupp.single v 1 := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, shMul_single_single]
      rw [shWord_comm, smul_comm]

lemma shMul_one_left (x : Sh) : shMul (Finsupp.single [] 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single v c =>
    have h2 : Finsupp.single v c = c • Finsupp.single v 1 := by simp
    rw [h2, map_smul, shMul_single_single, shWord_nil_left, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma shMul_one_right (x : Sh) : shMul x (Finsupp.single [] 1) = x := by
  rw [shMul_comm, shMul_one_left]

lemma shMul_cons_cons (a b : Bool) (x y : Sh) :
    shMul (consMap a x) (consMap b y) =
      consMap a (shMul x (consMap b y)) + consMap b (shMul (consMap a x) y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    abel
  | single u c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]
      abel
    | single v d =>
      have h1 : Finsupp.single u c = c • Finsupp.single u 1 := by simp
      have h2 : Finsupp.single v d = d • Finsupp.single v 1 := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply, consMap_single, shMul_single_single,
        shWord_cons_cons, smul_add]

lemma shMul_assoc_aux : ∀ n : ℕ, ∀ u v w : Word, u.length + v.length + w.length ≤ n →
    shMul (shWord u v) (Finsupp.single w 1) = shMul (Finsupp.single u 1) (shWord v w)
  | 0, [], [], [], _ => by simp
  | 0, _ :: _, _, _, h => by simp at h
  | 0, [], _ :: _, _, h => by simp at h
  | 0, [], [], _ :: _, h => by simp at h
  | n + 1, [], v, w, _ => by simp [shMul_one_left]
  | n + 1, u, [], w, _ => by simp [shMul_one_right, shMul_one_left]
  | n + 1, u, v, [], _ => by simp [shMul_one_right]
  | n + 1, a :: u, b :: v, c :: w, h => by
    have h1 : shMul (shWord u (b :: v)) (Finsupp.single (c :: w) 1) =
        shMul (Finsupp.single u 1) (shWord (b :: v) (c :: w)) :=
      shMul_assoc_aux n u (b :: v) (c :: w) (by simp only [List.length_cons] at h ⊢; omega)
    have h2 : shMul (shWord (a :: u) v) (Finsupp.single (c :: w) 1) =
        shMul (Finsupp.single (a :: u) 1) (shWord v (c :: w)) :=
      shMul_assoc_aux n (a :: u) v (c :: w) (by simp only [List.length_cons] at h ⊢; omega)
    have h3 : shMul (shWord (a :: u) (b :: v)) (Finsupp.single w 1) =
        shMul (Finsupp.single (a :: u) 1) (shWord (b :: v) w) :=
      shMul_assoc_aux n (a :: u) (b :: v) w (by simp only [List.length_cons] at h ⊢; omega)
    have hcw : Finsupp.single (c :: w) 1 = consMap c (Finsupp.single w 1) := by simp
    have hau : Finsupp.single (a :: u) 1 = consMap a (Finsupp.single u 1) := by simp
    calc shMul (shWord (a :: u) (b :: v)) (Finsupp.single (c :: w) 1)
        = shMul (consMap a (shWord u (b :: v))) (consMap c (Finsupp.single w 1)) +
          shMul (consMap b (shWord (a :: u) v)) (consMap c (Finsupp.single w 1)) := by
            rw [shWord_cons_cons, map_add, LinearMap.add_apply, hcw]
      _ = consMap a (shMul (shWord u (b :: v)) (Finsupp.single (c :: w) 1)) +
          consMap b (shMul (shWord (a :: u) v) (Finsupp.single (c :: w) 1)) +
          consMap c (shMul (shWord (a :: u) (b :: v)) (Finsupp.single w 1)) := by
            rw [shMul_cons_cons, shMul_cons_cons, ← hcw, shWord_cons_cons, map_add,
              LinearMap.add_apply, map_add]
            abel
      _ = consMap a (shMul (Finsupp.single u 1) (shWord (b :: v) (c :: w))) +
          consMap b (shMul (Finsupp.single (a :: u) 1) (shWord v (c :: w))) +
          consMap c (shMul (Finsupp.single (a :: u) 1) (shWord (b :: v) w)) := by
            rw [h1, h2, h3]
      _ = shMul (consMap a (Finsupp.single u 1)) (consMap b (shWord v (c :: w))) +
          shMul (consMap a (Finsupp.single u 1)) (consMap c (shWord (b :: v) w)) := by
            rw [shMul_cons_cons, shMul_cons_cons, ← hau, shWord_cons_cons, map_add, map_add]
            abel
      _ = shMul (Finsupp.single (a :: u) 1) (shWord (b :: v) (c :: w)) := by
            rw [← hau, ← map_add, shWord_cons_cons]

lemma shMul_assoc (x y z : Sh) : shMul (shMul x y) z = shMul x (shMul y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [hy₁, hy₂]
    | single v b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
      | single w c =>
        have h1 : Finsupp.single u a = a • Finsupp.single u 1 := by simp
        have h2 : Finsupp.single v b = b • Finsupp.single v 1 := by simp
        have h3 : Finsupp.single w c = c • Finsupp.single w 1 := by simp
        rw [h1, h2, h3]
        simp only [map_smul, LinearMap.smul_apply, shMul_single_single]
        rw [shMul_assoc_aux (u.length + v.length + w.length) u v w le_rfl]

noncomputable instance instCommRingSh : CommRing Sh where
  one := Finsupp.single [] 1
  mul x y := shMul x y
  one_mul := shMul_one_left
  mul_one := shMul_one_right
  mul_assoc := shMul_assoc
  mul_comm := shMul_comm
  left_distrib x y z := map_add (shMul x) y z
  right_distrib x y z := by
    change shMul (x + y) z = shMul x z + shMul y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change shMul 0 x = 0
    simp
  mul_zero x := by
    change shMul x 0 = 0
    simp

noncomputable instance instAlgebraSh : Algebra ℚ Sh :=
  Algebra.ofModule
    (fun r x y => by
      change shMul (r • x) y = r • shMul x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y => by
      change shMul x (r • y) = r • shMul x y
      rw [map_smul])

lemma one_def_Sh : (1 : Sh) = Finsupp.single [] 1 := rfl

lemma algebraMap_Sh (r : ℚ) : algebraMap ℚ Sh r = Finsupp.single [] r := by
  rw [Algebra.algebraMap_eq_smul_one, one_def_Sh, Finsupp.smul_single, smul_eq_mul, mul_one]

-- Coalgebra structure: deconcatenation

noncomputable def deconcat : Word → Sh ⊗[ℚ] Sh
  | [] => (1 : Sh) ⊗ₜ[ℚ] (1 : Sh)
  | a :: w => (1 : Sh) ⊗ₜ[ℚ] Finsupp.single (a :: w) 1 + (consMap a).rTensor Sh (deconcat w)

noncomputable def comulMap : Sh →ₗ[ℚ] Sh ⊗[ℚ] Sh :=
  Finsupp.linearCombination ℚ deconcat

noncomputable def counitMap : Sh →ₗ[ℚ] ℚ :=
  Finsupp.lapply []

@[simp]
lemma comulMap_single (w : Word) : comulMap (Finsupp.single w 1) = deconcat w := by
  simp [comulMap]

@[simp]
lemma counitMap_single (w : Word) (c : ℚ) :
    counitMap (Finsupp.single w c) = if w = [] then c else 0 := by
  simp [counitMap, Finsupp.single_apply, eq_comm]

@[simp]
lemma counitMap_consMap (a : Bool) (x : Sh) : counitMap (consMap a x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w c => simp

lemma comulMap_consMap (a : Bool) (x : Sh) :
    comulMap (consMap a x) = (1 : Sh) ⊗ₜ[ℚ] consMap a x + (consMap a).rTensor Sh (comulMap x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, TensorProduct.tmul_add]
    abel
  | single w c =>
    have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
    rw [h]
    simp only [map_smul, consMap_single, comulMap_single, deconcat, smul_add,
      TensorProduct.tmul_smul]

lemma coassoc_deconcat (w : Word) :
    TensorProduct.assoc ℚ Sh Sh Sh (comulMap.rTensor Sh (deconcat w)) =
      comulMap.lTensor Sh (deconcat w) := by
  induction w with
  | nil =>
    simp [deconcat, one_def_Sh]
  | cons a w ih =>
    have hcomp : ∀ z : Sh ⊗[ℚ] Sh,
        TensorProduct.assoc ℚ Sh Sh Sh (comulMap.rTensor Sh ((consMap a).rTensor Sh z)) =
        (1 : Sh) ⊗ₜ[ℚ] ((consMap a).rTensor Sh z) +
        (consMap a).rTensor (Sh ⊗[ℚ] Sh) (TensorProduct.assoc ℚ Sh Sh Sh (comulMap.rTensor Sh z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, hz₁, hz₂, TensorProduct.tmul_add]
        abel
      | tmul x y =>
        simp only [LinearMap.rTensor_tmul, comulMap_consMap, TensorProduct.add_tmul, map_add]
        congr 1
        generalize comulMap x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t₁ t₂ ht₁ ht₂ => simp [TensorProduct.add_tmul, ht₁, ht₂]
        | tmul p q => simp
    have hcomm : ∀ z : Sh ⊗[ℚ] Sh,
        comulMap.lTensor Sh ((consMap a).rTensor Sh z) =
        (consMap a).rTensor (Sh ⊗[ℚ] Sh) (comulMap.lTensor Sh z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
      | tmul x y => simp
    simp only [deconcat, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    rw [hcomp, hcomm, ih]
    simp only [one_def_Sh, comulMap_single, deconcat, TensorProduct.assoc_tmul,
      TensorProduct.tmul_add]
    abel

lemma counit_rTensor_deconcat (w : Word) :
    counitMap.rTensor Sh (deconcat w) = (1 : ℚ) ⊗ₜ[ℚ] Finsupp.single w 1 := by
  induction w with
  | nil => simp [deconcat, one_def_Sh]
  | cons a w ih =>
    have hzero : ∀ z : Sh ⊗[ℚ] Sh, counitMap.rTensor Sh ((consMap a).rTensor Sh z) = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
      | tmul x y => simp
    simp [deconcat, one_def_Sh, hzero]

lemma counit_lTensor_deconcat (w : Word) :
    counitMap.lTensor Sh (deconcat w) = Finsupp.single w 1 ⊗ₜ[ℚ] (1 : ℚ) := by
  induction w with
  | nil => simp [deconcat, one_def_Sh]
  | cons a w ih =>
    have hcomm : ∀ z : Sh ⊗[ℚ] Sh,
        counitMap.lTensor Sh ((consMap a).rTensor Sh z) =
        (consMap a).rTensor ℚ (counitMap.lTensor Sh z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ => simp [hz₁, hz₂]
      | tmul x y => simp
    simp [deconcat, hcomm, ih]

noncomputable instance instCoalgebraSh : Coalgebra ℚ Sh where
  comul := comulMap
  counit := counitMap
  coassoc := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy ⊢
      simp [hx, hy]
    | single w c =>
      have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
      rw [h]
      simp only [LinearMap.comp_apply, map_smul, comulMap_single]
      congr 1
      exact coassoc_deconcat w
  rTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply] at hx hy ⊢
      simp [hx, hy, TensorProduct.tmul_add]
    | single w c =>
      have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
      rw [h]
      simp only [LinearMap.comp_apply, map_smul, comulMap_single, TensorProduct.mk_apply]
      rw [counit_rTensor_deconcat]
  lTensor_counit_comp_comul := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply] at hx hy ⊢
      simp [hx, hy, TensorProduct.add_tmul]
    | single w c =>
      have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
      rw [h]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_smul, comulMap_single,
        TensorProduct.mk_apply]
      rw [counit_lTensor_deconcat]

-- Bialgebra structure

lemma sh_tmul_mul_tmul (a₁ a₂ b₁ b₂ : Sh) :
    (a₁ ⊗ₜ[ℚ] b₁) * (a₂ ⊗ₜ[ℚ] b₂) = (shMul a₁ a₂) ⊗ₜ[ℚ] (shMul b₁ b₂) :=
  @Algebra.TensorProduct.tmul_mul_tmul ℚ Sh Sh _
    instCommRingSh.toNonUnitalNonAssocSemiring _
    (@SMulCommClass.mk ℚ Sh Sh _ (@instSMulOfMul Sh instCommRingSh.toMul)
      (fun r x y => by change r • shMul x y = shMul x (r • y); rw [map_smul]))
    (@IsScalarTower.mk ℚ Sh Sh _ (@instSMulOfMul Sh instCommRingSh.toMul) _
      (fun r x y => by change shMul (r • x) y = r • shMul x y; rw [map_smul, LinearMap.smul_apply]))
    instCommRingSh.toNonUnitalNonAssocSemiring _
    (@SMulCommClass.mk ℚ Sh Sh _ (@instSMulOfMul Sh instCommRingSh.toMul)
      (fun r x y => by change r • shMul x y = shMul x (r • y); rw [map_smul]))
    (@IsScalarTower.mk ℚ Sh Sh _ (@instSMulOfMul Sh instCommRingSh.toMul) _
      (fun r x y => by change shMul (r • x) y = r • shMul x y; rw [map_smul, LinearMap.smul_apply]))
    a₁ a₂ b₁ b₂

lemma rTensor_cons_mul_one_tmul (a : Bool) (X : Sh ⊗[ℚ] Sh) (y : Sh) :
    ((consMap a).rTensor Sh X) * ((1 : Sh) ⊗ₜ[ℚ] y) =
      (consMap a).rTensor Sh (X * ((1 : Sh) ⊗ₜ[ℚ] y)) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X₁ X₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | tmul x₁ x₂ =>
    simp only [LinearMap.rTensor_tmul, sh_tmul_mul_tmul, one_def_Sh, shMul_one_right]

lemma one_tmul_mul_rTensor_cons (b : Bool) (x : Sh) (Y : Sh ⊗[ℚ] Sh) :
    ((1 : Sh) ⊗ₜ[ℚ] x) * ((consMap b).rTensor Sh Y) =
      (consMap b).rTensor Sh (((1 : Sh) ⊗ₜ[ℚ] x) * Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y₁ Y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | tmul y₁ y₂ =>
    simp only [LinearMap.rTensor_tmul, sh_tmul_mul_tmul, one_def_Sh, shMul_one_left]

lemma rTensor_cons_mul_rTensor_cons (a b : Bool) (X Y : Sh ⊗[ℚ] Sh) :
    ((consMap a).rTensor Sh X) * ((consMap b).rTensor Sh Y) =
      (consMap a).rTensor Sh (X * ((consMap b).rTensor Sh Y)) +
      (consMap b).rTensor Sh (((consMap a).rTensor Sh X) * Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X₁ X₂ h₁ h₂ =>
    simp only [map_add, add_mul, h₁, h₂]
    abel
  | tmul x₁ x₂ =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y₁ Y₂ h₁ h₂ =>
      simp only [map_add, mul_add, h₁, h₂]
      abel
    | tmul y₁ y₂ =>
      simp only [LinearMap.rTensor_tmul, sh_tmul_mul_tmul]
      rw [shMul_cons_cons, TensorProduct.add_tmul]

lemma comulMap_shWord_aux : ∀ n : ℕ, ∀ u v : Word, u.length + v.length ≤ n →
    comulMap (shWord u v) = deconcat u * deconcat v
  | 0, [], [], _ => by
    simp only [shWord_nil_left, comulMap_single, deconcat]
    rw [sh_tmul_mul_tmul, one_def_Sh, shMul_single_single, shWord_nil_left]
  | 0, _ :: _, _, h => by simp at h
  | 0, [], _ :: _, h => by simp at h
  | n + 1, [], v, _ => by
    simp only [shWord_nil_left, comulMap_single, deconcat]
    change deconcat v = (1 : Sh ⊗[ℚ] Sh) * deconcat v
    rw [one_mul]
  | n + 1, u, [], _ => by
    simp only [shWord_nil_right, comulMap_single, deconcat]
    change deconcat u = deconcat u * (1 : Sh ⊗[ℚ] Sh)
    rw [mul_one]
  | n + 1, a :: u, b :: v, h => by
    have ih1 : comulMap (shWord u (b :: v)) = deconcat u * deconcat (b :: v) :=
      comulMap_shWord_aux n u (b :: v) (by simp only [List.length_cons] at h ⊢; omega)
    have ih2 : comulMap (shWord (a :: u) v) = deconcat (a :: u) * deconcat v :=
      comulMap_shWord_aux n (a :: u) v (by simp only [List.length_cons] at h ⊢; omega)
    rw [shWord_cons_cons, map_add, comulMap_consMap, comulMap_consMap, ih1, ih2]
    set A₁ : Sh ⊗[ℚ] Sh := (1 : Sh) ⊗ₜ[ℚ] Finsupp.single (a :: u) 1
    set A₂ : Sh ⊗[ℚ] Sh := (consMap a).rTensor Sh (deconcat u)
    set B₁ : Sh ⊗[ℚ] Sh := (1 : Sh) ⊗ₜ[ℚ] Finsupp.single (b :: v) 1
    set B₂ : Sh ⊗[ℚ] Sh := (consMap b).rTensor Sh (deconcat v)
    have hAB : deconcat (a :: u) * deconcat (b :: v) = (A₁ + A₂) * (B₁ + B₂) := rfl
    rw [hAB, add_mul, mul_add, mul_add]
    have hA1B1 : A₁ * B₁ = (1 : Sh) ⊗ₜ[ℚ] shWord (a :: u) (b :: v) := by
      dsimp only [A₁, B₁]
      rw [sh_tmul_mul_tmul, one_def_Sh, shMul_single_single, shWord_nil_left, shMul_single_single]
    have hA1B2 : A₁ * B₂ = (consMap b).rTensor Sh (A₁ * deconcat v) :=
      one_tmul_mul_rTensor_cons b _ _
    have hA2B1 : A₂ * B₁ = (consMap a).rTensor Sh (deconcat u * B₁) :=
      rTensor_cons_mul_one_tmul a _ _
    have hA2B2 : A₂ * B₂ =
        (consMap a).rTensor Sh (deconcat u * B₂) + (consMap b).rTensor Sh (A₂ * deconcat v) :=
      rTensor_cons_mul_rTensor_cons a b _ _
    rw [hA1B1, hA1B2, hA2B1, hA2B2]
    have hda : deconcat (a :: u) = A₁ + A₂ := rfl
    have hdb : deconcat (b :: v) = B₁ + B₂ := rfl
    rw [hda, hdb, mul_add, add_mul, map_add, map_add, shWord_cons_cons, TensorProduct.tmul_add]
    abel

lemma counitMap_shWord (u v : Word) :
    counitMap (shWord u v) = counitMap (Finsupp.single u 1) * counitMap (Finsupp.single v 1) := by
  cases u with
  | nil => simp [shWord_nil_left]
  | cons a u =>
    cases v with
    | nil => simp [shWord_nil_right]
    | cons b v => simp [shWord_cons_cons]

lemma smul_mul_tmul (c : ℚ) (X Y : Sh ⊗[ℚ] Sh) : (c • X) * Y = c • (X * Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X₁ X₂ h₁ h₂ => simp [smul_add, add_mul, h₁, h₂]
  | tmul x₁ x₂ =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y₁ Y₂ h₁ h₂ => simp [mul_add, smul_add, h₁, h₂]
    | tmul y₁ y₂ =>
      rw [TensorProduct.smul_tmul', sh_tmul_mul_tmul, sh_tmul_mul_tmul, TensorProduct.smul_tmul']
      congr 1
      rw [map_smul, LinearMap.smul_apply]

lemma mul_smul_tmul (d : ℚ) (X Y : Sh ⊗[ℚ] Sh) : X * (d • Y) = d • (X * Y) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X₁ X₂ h₁ h₂ => simp [add_mul, smul_add, h₁, h₂]
  | tmul x₁ x₂ =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y₁ Y₂ h₁ h₂ => simp [smul_add, mul_add, h₁, h₂]
    | tmul y₁ y₂ =>
      rw [TensorProduct.smul_tmul', sh_tmul_mul_tmul, sh_tmul_mul_tmul, TensorProduct.smul_tmul']
      congr 1
      rw [map_smul]

noncomputable instance instBialgebraSh : Bialgebra ℚ Sh :=
  Bialgebra.mk' ℚ Sh
    (by simp [Coalgebra.counit, one_def_Sh])
    (fun {x y} => by
      change counitMap (shMul x y) = counitMap x * counitMap y
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, LinearMap.add_apply, hx₁, hx₂, add_mul]
      | single u c =>
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [map_add, hy₁, hy₂, mul_add]
        | single v d =>
          have h1 : Finsupp.single u c = c • Finsupp.single u 1 := by simp
          have h2 : Finsupp.single v d = d • Finsupp.single v 1 := by simp
          rw [h1, h2]
          simp only [map_smul, LinearMap.smul_apply, shMul_single_single, smul_eq_mul,
            counitMap_shWord]
          ring)
    (by
      change comulMap (1 : Sh) = (1 : Sh ⊗[ℚ] Sh)
      simp [one_def_Sh, deconcat, Algebra.TensorProduct.one_def])
    (fun {x y} => by
      change comulMap (shMul x y) = comulMap x * comulMap y
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add, LinearMap.add_apply, hx₁, hx₂, add_mul]
      | single u c =>
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [map_add, hy₁, hy₂, mul_add]
        | single v d =>
          have h1 : Finsupp.single u c = c • Finsupp.single u 1 := by simp
          have h2 : Finsupp.single v d = d • Finsupp.single v 1 := by simp
          rw [h1, h2]
          simp only [map_smul, LinearMap.smul_apply, shMul_single_single, comulMap_single]
          rw [comulMap_shWord_aux (u.length + v.length) u v le_rfl,
            smul_mul_tmul, mul_smul_tmul, smul_comm])

-- Antipode and Hopf algebra structure

lemma deconcat_eq_sum (w : Word) :
    deconcat w = ∑ k ∈ Finset.range (w.length + 1),
      Finsupp.single (w.take k) 1 ⊗ₜ[ℚ] Finsupp.single (w.drop k) 1 := by
  induction w with
  | nil => simp [deconcat, one_def_Sh]
  | cons a w ih =>
    rw [deconcat, ih, map_sum, List.length_cons]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons,
      LinearMap.rTensor_tmul, consMap_single, one_def_Sh]
    rw [add_comm]

noncomputable def antipodeWord (w : Word) : Sh :=
  (-1 : ℚ) ^ w.length • Finsupp.single w.reverse 1

noncomputable def antipodeMap : Sh →ₗ[ℚ] Sh :=
  Finsupp.linearCombination ℚ antipodeWord

@[simp]
lemma antipodeMap_single (w : Word) :
    antipodeMap (Finsupp.single w 1) = (-1 : ℚ) ^ w.length • Finsupp.single w.reverse 1 := by
  simp [antipodeMap, antipodeWord]

lemma shWord_snoc_aux : ∀ n : ℕ, ∀ u v : Word, ∀ a b : Bool, u.length + v.length ≤ n →
    shWord (u ++ [a]) (v ++ [b]) =
      snocMap a (shWord u (v ++ [b])) + snocMap b (shWord (u ++ [a]) v)
  | _, [], [], a, b, _ => by
    simp [shWord_cons_cons, add_comm]
  | 0, _ :: _, _, _, _, h => by simp at h
  | 0, [], _ :: _, _, _, h => by simp at h
  | n + 1, [], c :: v, a, b, h => by
    have ih : shWord [a] (v ++ [b]) = snocMap a (shWord [] (v ++ [b])) + snocMap b (shWord [a] v) :=
      shWord_snoc_aux n [] v a b (by simp only [List.length_nil, List.length_cons] at h ⊢; omega)
    simp only [List.nil_append, List.cons_append, shWord_cons_cons, shWord_nil_left]
    rw [ih, map_add, consMap_snocMap_comm, consMap_snocMap_comm]
    simp only [shWord_nil_left, consMap_single, snocMap_single, List.cons_append, map_add]
    abel
  | n + 1, d :: u, [], a, b, h => by
    rw [shWord_comm, shWord_snoc_aux (n + 1) [] (d :: u) b a (by simp only [List.length_nil, List.length_cons] at h ⊢; omega), add_comm]
    congr 1
    · rw [shWord_comm]
    · rw [shWord_comm]
  | n + 1, d :: u, c :: v, a, b, h => by
    have ih1 : shWord (u ++ [a]) ((c :: v) ++ [b]) =
        snocMap a (shWord u ((c :: v) ++ [b])) + snocMap b (shWord (u ++ [a]) (c :: v)) :=
      shWord_snoc_aux n u (c :: v) a b (by simp only [List.length_cons] at h ⊢; omega)
    have ih2 : shWord ((d :: u) ++ [a]) (v ++ [b]) =
        snocMap a (shWord (d :: u) (v ++ [b])) + snocMap b (shWord ((d :: u) ++ [a]) v) :=
      shWord_snoc_aux n (d :: u) v a b (by simp only [List.length_cons] at h ⊢; omega)
    simp only [List.cons_append, shWord_cons_cons] at ih1 ih2 ⊢
    rw [ih1, ih2, map_add, map_add, consMap_snocMap_comm, consMap_snocMap_comm,
      consMap_snocMap_comm, consMap_snocMap_comm, map_add, map_add]
    abel

lemma shWord_snoc (u v : Word) (a b : Bool) :
    shWord (u ++ [a]) (v ++ [b]) =
      snocMap a (shWord u (v ++ [b])) + snocMap b (shWord (u ++ [a]) v) :=
  shWord_snoc_aux (u.length + v.length) u v a b le_rfl

noncomputable def revMap : Sh →ₗ[ℚ] Sh :=
  Finsupp.lmapDomain ℚ ℚ List.reverse

@[simp]
lemma revMap_single (w : Word) (c : ℚ) :
    revMap (Finsupp.single w c) = Finsupp.single w.reverse c := by
  simp [revMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma revMap_consMap (a : Bool) (x : Sh) : revMap (consMap a x) = snocMap a (revMap x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w c => simp

lemma revMap_shWord_aux : ∀ n : ℕ, ∀ u v : Word, u.length + v.length ≤ n →
    revMap (shWord u v) = shWord u.reverse v.reverse
  | 0, [], [], _ => by simp
  | 0, _ :: _, _, h => by simp at h
  | 0, [], _ :: _, h => by simp at h
  | n + 1, [], v, _ => by simp
  | n + 1, u, [], _ => by simp
  | n + 1, a :: u, b :: v, h => by
    have ih1 : revMap (shWord u (b :: v)) = shWord u.reverse (b :: v).reverse :=
      revMap_shWord_aux n u (b :: v) (by simp only [List.length_cons] at h ⊢; omega)
    have ih2 : revMap (shWord (a :: u) v) = shWord (a :: u).reverse v.reverse :=
      revMap_shWord_aux n (a :: u) v (by simp only [List.length_cons] at h ⊢; omega)
    rw [shWord_cons_cons, map_add, revMap_consMap, revMap_consMap, ih1, ih2]
    simp only [List.reverse_cons]
    rw [shWord_snoc]

lemma revMap_shWord (u v : Word) : revMap (shWord u v) = shWord u.reverse v.reverse :=
  revMap_shWord_aux (u.length + v.length) u v le_rfl

lemma sum_antipode_rTensor_deconcat (w : Word) :
    ∑ k ∈ Finset.range (w.length + 1),
      (-1 : ℚ) ^ k • shWord (w.take k).reverse (w.drop k) =
      algebraMap ℚ Sh (counitMap (Finsupp.single w 1)) := by
  cases hw : w.length with
  | zero =>
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero hw
    subst hwnil
    simp [algebraMap_Sh]
  | succ m =>
    have hwne : w ≠ [] := by
      intro h
      rw [h] at hw
      simp at hw
    rw [counitMap_single, if_neg hwne, map_zero]
    let T : ℕ → Sh := fun k =>
      if h : k < w.length then
        (-1 : ℚ) ^ k • consMap (w[k]) (shWord (w.take k).reverse (w.drop (k + 1)))
      else 0
    have hsplit : ∀ k ∈ Finset.range (m + 2),
        (-1 : ℚ) ^ k • shWord (w.take k).reverse (w.drop k) =
          (if k < m + 1 then T k else 0) - (if 0 < k then T (k - 1) else 0) := by
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hk0 : k = 0
      · subst hk0
        have h0lt : 0 < w.length := by omega
        have hdrop0 : w.drop 0 = w[0] :: w.drop 1 := by
          simpa using List.cons_getElem_drop_succ (h := h0lt) |>.symm
        simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, sub_zero, pow_zero, one_smul,
          List.take_zero, List.reverse_nil, shWord_nil_left, T, h0lt, consMap_single, ↓reduceDIte]
        rw [hdrop0]
      · by_cases hkm : k = m + 1
        · subst hkm
          have hmlt : m < w.length := by omega
          have htake : (w.take (m + 1)).reverse = w[m] :: (w.take m).reverse := by
            rw [List.take_succ_eq_append_getElem hmlt, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
          have hdrop : w.drop (m + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [lt_self_iff_false, ↓reduceIte, Nat.zero_lt_succ, zero_sub,
            Nat.add_sub_cancel, T, hmlt, htake, hdrop, shWord_nil_right, consMap_single, ↓reduceDIte]
          rw [pow_succ, mul_neg_one, neg_smul]
        · have hklt : k < w.length := by omega
          have hkp : 0 < k := by omega
          have hk1lt : k - 1 < w.length := by omega
          have htake : (w.take k).reverse = w[k - 1] :: (w.take (k - 1)).reverse := by
            have hkeq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hkeq]
            rw [List.take_succ_eq_append_getElem hk1lt, List.reverse_append,
              List.reverse_singleton, List.singleton_append]
          have hdrop : w.drop k = w[k] :: w.drop (k + 1) := by
            exact (List.cons_getElem_drop_succ (h := hklt)).symm
          have hdrop1 : w.drop ((k - 1) + 1) = w.drop k := by
            congr 1; omega
          simp only [show k < m + 1 by omega, ↓reduceIte, hkp, T, hklt, hk1lt, hdrop1]
          rw [htake, hdrop, shWord_cons_cons, smul_add, ← hdrop, ← htake]
          rw [show (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k - 1)) by
            have hkeq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hkeq]
            rw [pow_succ, mul_neg_one]]
          rw [neg_smul, neg_smul, sub_eq_add_neg, add_comm]
          simp only [↓reduceDIte, neg_smul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hsum1 : ∑ k ∈ Finset.range (m + 2), (if k < m + 1 then T k else 0) =
        ∑ k ∈ Finset.range (m + 1), T k := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl (fun k hk => by rw [if_pos (Finset.mem_range.mp hk)])
    have hsum2 : ∑ k ∈ Finset.range (m + 2), (if 0 < k then T (k - 1) else 0) =
        ∑ k ∈ Finset.range (m + 1), T k := by
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.zero_lt_succ, Nat.add_sub_cancel]
    rw [hsum1, hsum2, sub_self]

lemma sum_antipode_lTensor_deconcat (w : Word) :
    ∑ k ∈ Finset.range (w.length + 1),
      (-1 : ℚ) ^ (w.length - k) • shWord (w.drop k).reverse (w.take k) =
      algebraMap ℚ Sh (counitMap (Finsupp.single w 1)) := by
  have hr := congrArg revMap (sum_antipode_rTensor_deconcat w.reverse)
  rw [map_sum, List.length_reverse] at hr
  have h1 : ∀ k ∈ Finset.range (w.length + 1),
      revMap ((-1 : ℚ) ^ k • shWord (w.reverse.take k).reverse (w.reverse.drop k)) =
      (-1 : ℚ) ^ k • shWord (w.drop (w.length - k)).reverse (w.take (w.length - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [map_smul, revMap_shWord, List.reverse_reverse, List.take_reverse, List.drop_reverse]
  rw [Finset.sum_congr rfl h1] at hr
  have hrefl : ∑ k ∈ Finset.range (w.length + 1),
      (-1 : ℚ) ^ (w.length - k) • shWord (w.drop k).reverse (w.take k) =
      ∑ k ∈ Finset.range (w.length + 1),
      (-1 : ℚ) ^ k • shWord (w.drop (w.length - k)).reverse (w.take (w.length - k)) := by
    rw [← Finset.sum_range_reflect (fun k =>
      (-1 : ℚ) ^ k • shWord (w.drop (w.length - k)).reverse (w.take (w.length - k))) (w.length + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hsub1 : w.length + 1 - 1 - k = w.length - k := by omega
    have hsub2 : w.length - (w.length - k) = k := by omega
    rw [hsub1, hsub2]
  rw [hrefl, hr]
  simp only [counitMap_single, List.reverse_eq_nil_iff, algebraMap_Sh]
  split_ifs <;> simp [one_def_Sh]

noncomputable instance instHopfAlgebraSh : HopfAlgebra ℚ Sh where
  antipode := antipodeMap
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy ⊢
      simp [hx, hy]
    | single w c =>
      have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
      rw [h]
      simp only [LinearMap.comp_apply, map_smul, Coalgebra.comul, Coalgebra.counit,
        comulMap_single]
      congr 1
      rw [deconcat_eq_sum, map_sum, map_sum]
      refine (Finset.sum_congr rfl (fun k hk => ?_)).trans (sum_antipode_rTensor_deconcat w)
      rw [Finset.mem_range] at hk
      simp only [LinearMap.rTensor_tmul, antipodeMap_single, TensorProduct.smul_tmul',
        map_smul, LinearMap.mul'_apply, List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp hk)]
      change shMul ((-1 : ℚ) ^ k • Finsupp.single (w.take k).reverse 1) (Finsupp.single (w.drop k) 1) = _
      rw [map_smul, LinearMap.smul_apply, shMul_single_single]
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx hy ⊢
      simp [hx, hy]
    | single w c =>
      have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
      rw [h]
      simp only [LinearMap.comp_apply, map_smul, Coalgebra.comul, Coalgebra.counit,
        comulMap_single]
      congr 1
      rw [deconcat_eq_sum, map_sum, map_sum]
      refine (Finset.sum_congr rfl (fun k _ => ?_)).trans (sum_antipode_lTensor_deconcat w)
      simp only [LinearMap.lTensor_tmul, antipodeMap_single, TensorProduct.tmul_smul,
        map_smul, LinearMap.mul'_apply, List.length_drop]
      congr 1
      change shMul (Finsupp.single (w.take k) 1) (Finsupp.single (w.drop k).reverse 1) = _
      rw [shMul_single_single, shWord_comm]

-- Connectedness

lemma isConnected_Sh : IsConnectedHopfAlgebra ℚ Sh := by
  intro C hC hCne
  have hex : ∃ x ∈ C, x ≠ 0 := by
    by_contra h
    push_neg at h
    apply hCne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ C.zero_mem⟩
  rcases hex with ⟨x, hxC, hx0⟩
  have hsupp : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx0
  rcases Finset.exists_max_image x.support List.length hsupp with ⟨w, hw_supp, hw_max⟩
  have hxw : x w ≠ 0 := Finsupp.mem_support_iff.mp hw_supp
  let φ : Sh →ₗ[ℚ] ℚ := Finsupp.lapply w
  let ψ : Sh ⊗[ℚ] Sh →ₗ[ℚ] Sh := (TensorProduct.rid ℚ Sh).toLinearMap ∘ₗ φ.lTensor Sh
  have hψ_tmul : ∀ a b : Sh, ψ (a ⊗ₜ[ℚ] b) = (b w) • a := by
    intro a b
    simp [ψ, φ]
  have hψ_mem : ψ (comulMap x) ∈ C := by
    rcases hC x hxC with ⟨z, hz⟩
    change TensorProduct.map C.subtype C.subtype z = comulMap x at hz
    rw [← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp [C.zero_mem]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add]
      exact C.add_mem h₁ h₂
    | tmul a b =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, hψ_tmul]
      exact C.smul_mem _ a.2
  have hψ_deconcat : ∀ v ∈ x.support,
      ψ (deconcat v) = if v = w then (1 : Sh) else 0 := by
    intro v hv
    have hvlen : v.length ≤ w.length := hw_max v hv
    rw [deconcat_eq_sum, map_sum]
    have hterm : ∀ k ∈ Finset.range (v.length + 1),
        ψ (Finsupp.single (v.take k) 1 ⊗ₜ[ℚ] Finsupp.single (v.drop k) 1) =
        if v.drop k = w then Finsupp.single (v.take k) 1 else 0 := by
      intro k _
      rw [hψ_tmul, Finsupp.single_apply]
      split_ifs with h
      · simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hvw : v = w
    · subst hvw
      rw [if_pos rfl, Finset.sum_eq_single 0]
      · simp [one_def_Sh]
      · intro k hk hk0
        rw [Finset.mem_range] at hk
        rw [if_neg]
        intro hdrop
        have hlen := congrArg List.length hdrop
        rw [List.length_drop] at hlen
        omega
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    · rw [if_neg hvw]
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg]
      intro hdrop
      have hlen := congrArg List.length hdrop
      rw [List.length_drop] at hlen
      have hwpos : 0 < w.length := by
        by_contra h0
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact hvw (hv0.trans hw0.symm)
      have hk0 : k = 0 := by omega
      rw [hk0, List.drop_zero] at hdrop
      exact hvw hdrop
  have hψ_eval : ψ (comulMap x) = (x w) • (1 : Sh) := by
    have hx_eq : x = ∑ v ∈ x.support, (x v) • Finsupp.single v 1 := by
      ext u
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    conv_lhs => rw [hx_eq]
    simp only [map_sum, map_smul, comulMap_single]
    rw [Finset.sum_eq_single w]
    · rw [hψ_deconcat w hw_supp, if_pos rfl]
    · intro v hv hvw
      rw [hψ_deconcat v hv, if_neg hvw, smul_zero]
    · intro hw'
      exact absurd hw_supp hw'
  rw [hψ_eval] at hψ_mem
  have h1 : (x w)⁻¹ • ((x w) • (1 : Sh)) ∈ C := C.smul_mem (x w)⁻¹ hψ_mem
  rwa [inv_smul_smul₀ hxw] at h1

-- Finite-dimensional primitive space

noncomputable def evalPair (u v : Word) : Sh ⊗[ℚ] Sh →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun a b => a u * b v)
    (fun a₁ a₂ b => by simp [add_mul])
    (fun r a b => by simp [mul_assoc])
    (fun a b₁ b₂ => by simp [mul_add])
    (fun r a b => by simp; ring))

@[simp]
lemma evalPair_tmul (u v : Word) (a b : Sh) :
    evalPair u v (a ⊗ₜ[ℚ] b) = a u * b v := rfl

lemma evalPair_deconcat (u v w : Word) :
    evalPair u v (deconcat w) = if w = u ++ v then 1 else 0 := by
  rw [deconcat_eq_sum, map_sum]
  have hterm : ∀ k ∈ Finset.range (w.length + 1),
      evalPair u v (Finsupp.single (w.take k) 1 ⊗ₜ[ℚ] Finsupp.single (w.drop k) 1) =
      if w.take k = u ∧ w.drop k = v then 1 else 0 := by
    intro k _
    rw [evalPair_tmul, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm]
  by_cases hw : w = u ++ v
  · subst hw
    rw [if_pos rfl, Finset.sum_eq_single u.length]
    · simp
    · intro k hk hku
      rw [if_neg]
      rintro ⟨htake, _⟩
      have hlen := congrArg List.length htake
      rw [List.length_take, List.length_append] at hlen
      rw [Finset.mem_range, List.length_append] at hk
      omega
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by rw [List.length_append]; omega)) hmem
  · rw [if_neg hw]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    rintro ⟨htake, hdrop⟩
    apply hw
    rw [← List.take_append_drop k w, htake, hdrop]

lemma evalPair_comulMap (u v : Word) (x : Sh) :
    evalPair u v (comulMap x) = x (u ++ v) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w c =>
    have h : Finsupp.single w c = c • Finsupp.single w 1 := by simp
    rw [h]
    simp only [map_smul, comulMap_single, evalPair_deconcat,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]

lemma finiteDimensional_primitiveSpace_Sh : FiniteDimensional ℚ (primitiveSpace ℚ Sh) := by
  let S : Set Sh := {Finsupp.single [false] 1, Finsupp.single [true] 1}
  have hle : primitiveSpace ℚ Sh ≤ Submodule.span ℚ S := by
    intro x hx
    change comulMap x = x ⊗ₜ[ℚ] (1 : Sh) + (1 : Sh) ⊗ₜ[ℚ] x at hx
    have heq : ∀ u v : Word,
        x (u ++ v) = x u * (1 : Sh) v + (1 : Sh) u * x v := by
      intro u v
      have h := congrArg (evalPair u v) hx
      rw [evalPair_comulMap, map_add, evalPair_tmul, evalPair_tmul] at h
      exact h
    have hx_nil : x [] = 0 := by
      have h := heq [] []
      simp [one_def_Sh] at h
      linarith
    have hx_ge2 : ∀ a b : Bool, ∀ rest : Word, x (a :: b :: rest) = 0 := by
      intro a b rest
      have h := heq [a] (b :: rest)
      simp [one_def_Sh] at h
      exact h
    have hx_decomp : x = x [false] • Finsupp.single [false] 1 + x [true] • Finsupp.single [true] 1 := by
      ext w
      cases w with
      | nil => simp [hx_nil]
      | cons a rest =>
        cases rest with
        | nil =>
          cases a <;> simp
        | cons b rest' =>
          simp [hx_ge2 a b rest']
    rw [hx_decomp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
  have hfin : FiniteDimensional ℚ (Submodule.span ℚ S) :=
    FiniteDimensional.span_of_finite ℚ (Set.toFinite S)
  exact Submodule.finiteDimensional_of_le hle

-- Infinite Gelfand-Kirillov dimension

def Nonneg (x : Sh) : Prop := ∀ w, 0 ≤ x w

lemma nonneg_single_one (w : Word) : Nonneg (Finsupp.single w 1) := by
  intro u
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

lemma nonneg_add {x y : Sh} (hx : Nonneg x) (hy : Nonneg y) : Nonneg (x + y) := by
  intro u
  exact add_nonneg (hx u) (hy u)

lemma nonneg_consMap {a : Bool} {x : Sh} (hx : Nonneg x) : Nonneg (consMap a x) := by
  intro u
  cases u with
  | nil =>
    change 0 ≤ (Finsupp.mapDomain (a :: ·) x) []
    rw [Finsupp.mapDomain_notin_range]
    rintro ⟨v, hv⟩
    cases hv
  | cons b v =>
    by_cases hba : b = a
    · subst hba
      change 0 ≤ (Finsupp.mapDomain (b :: ·) x) (b :: v)
      rw [Finsupp.mapDomain_apply (List.cons_injective)]
      exact hx v
    · change 0 ≤ (Finsupp.mapDomain (a :: ·) x) (b :: v)
      rw [Finsupp.mapDomain_notin_range]
      rintro ⟨v', hv'⟩
      cases hv'
      exact hba rfl

lemma nonneg_shWord_aux : ∀ n : ℕ, ∀ u v : Word, u.length + v.length ≤ n → Nonneg (shWord u v)
  | 0, [], [], _ => by rw [shWord_nil_left]; exact nonneg_single_one []
  | 0, _ :: _, _, h => by simp at h
  | 0, [], _ :: _, h => by simp at h
  | n + 1, [], v, _ => by rw [shWord_nil_left]; exact nonneg_single_one v
  | n + 1, u, [], _ => by rw [shWord_nil_right]; exact nonneg_single_one u
  | n + 1, a :: u, b :: v, h => by
    rw [shWord_cons_cons]
    exact nonneg_add
      (nonneg_consMap (nonneg_shWord_aux n u (b :: v) (by simp only [List.length_cons] at h ⊢; omega)))
      (nonneg_consMap (nonneg_shWord_aux n (a :: u) v (by simp only [List.length_cons] at h ⊢; omega)))

lemma nonneg_shWord (u v : Word) : Nonneg (shWord u v) :=
  nonneg_shWord_aux (u.length + v.length) u v le_rfl

lemma mul_apply_eq_sum (x y : Sh) (w : Word) :
    (shMul x y) w = ∑ u ∈ x.support, ∑ v ∈ y.support, x u * y v * shWord u v w := by
  have hx : x = ∑ u ∈ x.support, x u • Finsupp.single u 1 := by
    ext a; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hy : y = ∑ v ∈ y.support, y v • Finsupp.single v 1 := by
    ext a; simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  conv_lhs => rw [hx, hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    shMul_single_single, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma nonneg_mul {x y : Sh} (hx : Nonneg x) (hy : Nonneg y) : Nonneg (shMul x y) := by
  intro w
  rw [mul_apply_eq_sum]
  exact Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
    mul_nonneg (mul_nonneg (hx u) (hy v)) (nonneg_shWord u v w)))

lemma mem_support_consMap_iff (a : Bool) (x : Sh) (w : Word) :
    a :: w ∈ (consMap a x).support ↔ w ∈ x.support := by
  simp only [Finsupp.mem_support_iff]
  change (Finsupp.mapDomain (a :: ·) x) (a :: w) ≠ 0 ↔ x w ≠ 0
  rw [Finsupp.mapDomain_apply List.cons_injective]

lemma mem_support_consMap_imp {a : Bool} {x : Sh} {u : Word} (hu : u ∈ (consMap a x).support) :
    ∃ w ∈ x.support, u = a :: w := by
  cases u with
  | nil =>
    rw [Finsupp.mem_support_iff] at hu
    change (Finsupp.mapDomain (a :: ·) x) [] ≠ 0 at hu
    rw [Finsupp.mapDomain_notin_range] at hu
    · exact absurd rfl hu
    · rintro ⟨v, hv⟩; cases hv
  | cons b w =>
    by_cases hba : b = a
    · subst hba
      exact ⟨w, (mem_support_consMap_iff b x w).mp hu, rfl⟩
    · rw [Finsupp.mem_support_iff] at hu
      change (Finsupp.mapDomain (a :: ·) x) (b :: w) ≠ 0 at hu
      rw [Finsupp.mapDomain_notin_range] at hu
      · exact absurd rfl hu
      · rintro ⟨v, hv⟩; cases hv; exact hba rfl

lemma mem_support_mul_of_nonneg {x y : Sh} (hx : Nonneg x) (hy : Nonneg y)
    {u v w : Word} (hu : u ∈ x.support) (hv : v ∈ y.support) (hw : w ∈ (shWord u v).support) :
    w ∈ (shMul x y).support := by
  rw [Finsupp.mem_support_iff, mul_apply_eq_sum]
  have hpos : 0 < x u * y v * shWord u v w := by
    have h1 : 0 < x u := lt_of_le_of_ne (hx u) (Ne.symm (Finsupp.mem_support_iff.mp hu))
    have h2 : 0 < y v := lt_of_le_of_ne (hy v) (Ne.symm (Finsupp.mem_support_iff.mp hv))
    have h3 : 0 < shWord u v w := lt_of_le_of_ne (nonneg_shWord u v w) (Ne.symm (Finsupp.mem_support_iff.mp hw))
    exact mul_pos (mul_pos h1 h2) h3
  have hle : x u * y v * shWord u v w ≤ ∑ u' ∈ x.support, ∑ v' ∈ y.support, x u' * y v' * shWord u' v' w := by
    calc x u * y v * shWord u v w
        ≤ ∑ v' ∈ y.support, x u * y v' * shWord u v' w :=
          Finset.single_le_sum (fun v' _ => mul_nonneg (mul_nonneg (hx u) (hy v')) (nonneg_shWord u v' w)) hv
      _ ≤ ∑ u' ∈ x.support, ∑ v' ∈ y.support, x u' * y v' * shWord u' v' w :=
          Finset.single_le_sum (fun u' _ => Finset.sum_nonneg (fun v' _ =>
            mul_nonneg (mul_nonneg (hx u') (hy v')) (nonneg_shWord u' v' w))) hu
  exact ne_of_gt (lt_of_lt_of_le hpos hle)

lemma exists_mem_support_of_mem_support_mul {x y : Sh} {w : Word} (hw : w ∈ (shMul x y).support) :
    ∃ u ∈ x.support, ∃ v ∈ y.support, w ∈ (shWord u v).support := by
  rw [Finsupp.mem_support_iff, mul_apply_eq_sum] at hw
  by_contra h
  push_neg at h
  apply hw
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  have h0 : shWord u v w = 0 := by
    have := h u hu v hv
    rwa [Finsupp.mem_support_iff, not_not] at this
  simp [h0]

lemma append_mem_support_shWord (u v : Word) : u ++ v ∈ (shWord u v).support := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [shWord_cons_cons, Finsupp.mem_support_iff, Finsupp.add_apply]
      have h1 : 0 < consMap a (shWord u (b :: v)) (a :: (u ++ b :: v)) := by
        have hmem : a :: (u ++ b :: v) ∈ (consMap a (shWord u (b :: v))).support :=
          (mem_support_consMap_iff a _ _).mpr ih
        exact lt_of_le_of_ne (nonneg_consMap (nonneg_shWord u (b :: v)) _)
          (Ne.symm (Finsupp.mem_support_iff.mp hmem))
      have h2 : 0 ≤ consMap b (shWord (a :: u) v) (a :: (u ++ b :: v)) :=
        nonneg_consMap (nonneg_shWord (a :: u) v) _
      exact ne_of_gt (add_pos_of_pos_of_nonneg h1 h2)

def genWord (j : ℕ) : Word := false :: List.replicate j true

noncomputable def gen (j : ℕ) : Sh := Finsupp.single (genWord j) 1

def concatGen (L : List ℕ) : Word := (L.map genWord).flatten

lemma concatGen_nil : concatGen [] = [] := rfl

lemma concatGen_cons (j : ℕ) (L : List ℕ) :
    concatGen (j :: L) = genWord j ++ concatGen L := rfl

lemma concatGen_head_eq_false (L : List ℕ) :
    concatGen L = [] ∨ ∃ t, concatGen L = false :: t := by
  cases L with
  | nil => left; rfl
  | cons j L => right; exact ⟨List.replicate j true ++ concatGen L, rfl⟩

noncomputable def prodSh : List Sh → Sh
  | [] => Finsupp.single [] 1
  | a :: l => shMul a (prodSh l)

lemma list_prod_eq_prodSh (l : List Sh) :
    @List.prod Sh instCommRingSh.toMul instCommRingSh.toOne l = prodSh l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [@List.prod_cons Sh instCommRingSh.toMul instCommRingSh.toOne, ih]
    rfl

lemma nonneg_prod_gen (L : List ℕ) : Nonneg (prodSh (L.map gen)) := by
  induction L with
  | nil => simp [prodSh, nonneg_single_one]
  | cons j L ih =>
    simp only [List.map_cons, prodSh]
    exact nonneg_mul (nonneg_single_one _) ih

lemma concatGen_mem_support_prod (L : List ℕ) :
    concatGen L ∈ (prodSh (L.map gen)).support := by
  induction L with
  | nil => simp [concatGen, prodSh]
  | cons j L ih =>
    simp only [List.map_cons, prodSh, concatGen_cons]
    exact mem_support_mul_of_nonneg (nonneg_single_one _) (nonneg_prod_gen L)
      (by simp [gen]) ih (append_mem_support_shWord _ _)

lemma replicate_true_append_eq_imp {a b : ℕ} {u v : Word}
    (hu : u = [] ∨ ∃ t, u = false :: t) (hv : v = [] ∨ ∃ t, v = false :: t)
    (heq : List.replicate a true ++ u = List.replicate b true ++ v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using heq
    | succ b =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      rcases hu with rfl | ⟨t, rfl⟩ <;> cases heq
  | succ a ih =>
    cases b with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at heq
      rcases hv with rfl | ⟨t, rfl⟩ <;> cases heq
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
      rcases ih heq with ⟨hab, huv⟩
      exact ⟨congrArg Nat.succ hab, huv⟩

lemma concatGen_injective : Function.Injective concatGen := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ h
    cases L₂ with
    | nil => rfl
    | cons j L₂ =>
      simp [concatGen_nil, concatGen_cons, genWord] at h
  | cons j₁ L₁ ih =>
    intro L₂ h
    cases L₂ with
    | nil =>
      simp [concatGen_nil, concatGen_cons, genWord] at h
    | cons j₂ L₂ =>
      simp only [concatGen_cons, genWord, List.cons_append, List.cons.injEq, true_and] at h
      rcases replicate_true_append_eq_imp (concatGen_head_eq_false L₁) (concatGen_head_eq_false L₂) h with
        ⟨hj, hrest⟩
      rw [hj, ih hrest]

-- Lexicographic upper bound on shuffles

lemma list_append_le_append_left (p : Word) {u v : Word} (h : u ≤ v) : p ++ u ≤ p ++ v := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.cons_le_cons a ih

lemma list_le_append_right (u v : Word) : u ≤ u ++ v := by
  induction u with
  | nil =>
    cases v with
    | nil => exact le_rfl
    | cons a v => exact le_of_lt List.Lex.nil
  | cons a u ih => exact List.cons_le_cons a ih

lemma false_cons_lt_true_cons (u v : Word) : (false :: u : Word) < (true :: v : Word) :=
  List.Lex.rel (by decide : false < true)

lemma shWord_replicate_true_le (r : ℕ) (v' : Word) :
    ∀ w ∈ (shWord (List.replicate r true) (false :: v')).support,
      w ≤ List.replicate r true ++ false :: v' := by
  induction r with
  | zero =>
    intro w hw
    simp at hw
    rw [hw]
    simp
  | succ r ih =>
    intro w hw
    rw [List.replicate_succ, shWord_cons_cons] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
    · rcases mem_support_consMap_imp h1 with ⟨w', hw', rfl⟩
      exact List.cons_le_cons true (ih w' hw')
    · rcases mem_support_consMap_imp h2 with ⟨w', _, rfl⟩
      exact le_of_lt (false_cons_lt_true_cons w' _)

lemma shWord_lt_replicate_true :
    ∀ m k : ℕ, m < k → ∀ (x' u v' z : Word),
      (u = [] ∨ ∃ t, u = false :: t) →
      v' ≤ List.replicate m true ++ u →
      ∀ w ∈ (shWord (false :: x') v').support, w < List.replicate k true ++ z := by
  intro m
  induction m with
  | zero =>
    intro k hk x' u v' z hu hv w hw
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.replicate_zero, List.nil_append] at hv
      rw [List.replicate_succ, List.cons_append]
      cases v' with
      | nil =>
        simp at hw
        rw [hw]
        exact false_cons_lt_true_cons x' _
      | cons b v'' =>
        have hb : b = false := by
          rcases hu with rfl | ⟨t, rfl⟩
          · exact absurd hv (not_le_of_gt List.Lex.nil)
          · cases b
            · rfl
            · exact absurd hv (not_le_of_gt (false_cons_lt_true_cons t v''))
        subst hb
        rw [shWord_cons_cons] at hw
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
        · rcases mem_support_consMap_imp h1 with ⟨w', _, rfl⟩
          exact false_cons_lt_true_cons w' _
        · rcases mem_support_consMap_imp h2 with ⟨w', _, rfl⟩
          exact false_cons_lt_true_cons w' _
  | succ m ih =>
    intro k hk x' u v' z hu hv w hw
    cases k with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ, List.cons_append]
      cases v' with
      | nil =>
        simp at hw
        rw [hw]
        exact false_cons_lt_true_cons x' _
      | cons b v'' =>
        cases b with
        | false =>
          rw [shWord_cons_cons] at hw
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
          · rcases mem_support_consMap_imp h1 with ⟨w', _, rfl⟩
            exact false_cons_lt_true_cons w' _
          · rcases mem_support_consMap_imp h2 with ⟨w', _, rfl⟩
            exact false_cons_lt_true_cons w' _
        | true =>
          rw [shWord_cons_cons] at hw
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
          · rcases mem_support_consMap_imp h1 with ⟨w', _, rfl⟩
            exact false_cons_lt_true_cons w' _
          · rcases mem_support_consMap_imp h2 with ⟨w', hw', rfl⟩
            have hv'' : v'' ≤ List.replicate m true ++ u := by
              rw [List.replicate_succ, List.cons_append] at hv
              rcases lt_or_eq_of_le hv with hlt | heq
              · cases hlt with
                | cons hlt' => exact le_of_lt hlt'
                | rel hrel => exact absurd hrel (by decide)
              · cases heq; exact le_rfl
            exact List.Lex.cons (ih k (by omega) x' u v'' z hu hv'' w' hw')

lemma shWord_le_replicate_true :
    ∀ m : ℕ, ∀ (x' u v' z : Word),
      v' ≤ List.replicate m true ++ u →
      (∀ v'' : Word, v'' ≤ u → ∀ w'' ∈ (shWord (false :: x') v'').support, w'' ≤ z) →
      ∀ w ∈ (shWord (false :: x') v').support, w ≤ List.replicate m true ++ z := by
  intro m
  induction m with
  | zero =>
    intro x' u v' z hv hbase w hw
    simp only [List.replicate_zero, List.nil_append] at hv ⊢
    exact hbase v' hv w hw
  | succ m ih =>
    intro x' u v' z hv hbase w hw
    rw [List.replicate_succ, List.cons_append]
    cases v' with
    | nil =>
      simp at hw
      rw [hw]
      exact le_of_lt (false_cons_lt_true_cons x' _)
    | cons b v'' =>
      cases b with
      | false =>
        rw [shWord_cons_cons] at hw
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
        · rcases mem_support_consMap_imp h1 with ⟨w', _, rfl⟩
          exact le_of_lt (false_cons_lt_true_cons w' _)
        · rcases mem_support_consMap_imp h2 with ⟨w', _, rfl⟩
          exact le_of_lt (false_cons_lt_true_cons w' _)
      | true =>
        rw [shWord_cons_cons] at hw
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
        · rcases mem_support_consMap_imp h1 with ⟨w', _, rfl⟩
          exact le_of_lt (false_cons_lt_true_cons w' _)
        · rcases mem_support_consMap_imp h2 with ⟨w', hw', rfl⟩
          have hv'' : v'' ≤ List.replicate m true ++ u := by
            rw [List.replicate_succ, List.cons_append] at hv
            rcases lt_or_eq_of_le hv with hlt | heq
            · cases hlt with
              | cons hlt' => exact le_of_lt hlt'
              | rel hrel => exact absurd hrel (by decide)
            · cases heq; exact le_rfl
          exact List.cons_le_cons true (ih x' u v'' z hv'' hbase w' hw')

lemma shWord_genWord_le_concatGen (j : ℕ) (L' : List ℕ) (hL' : ∀ x ∈ L', x ≤ j) :
    ∀ v : Word, v ≤ concatGen L' →
      ∀ w ∈ (shWord (genWord j) v).support, w ≤ genWord j ++ concatGen L' := by
  induction L' with
  | nil =>
    intro v hv w hw
    simp only [concatGen_nil, List.append_nil] at hv ⊢
    have hv0 : v = [] := by
      cases v with
      | nil => rfl
      | cons a v => exact absurd hv (not_le_of_gt List.Lex.nil)
    subst hv0
    simp at hw
    rw [hw]
  | cons j' L'' ih =>
    intro v hv w hw
    have hj' : j' ≤ j := hL' j' (List.mem_cons_self ..)
    have hL'' : ∀ x ∈ L'', x ≤ j := fun x hx => hL' x (List.mem_cons_of_mem _ hx)
    cases v with
    | nil =>
      simp at hw
      rw [hw]
      exact list_le_append_right _ _
    | cons b v' =>
      cases b with
      | true =>
        simp only [concatGen_cons, genWord, List.cons_append] at hv
        exact absurd hv (not_le_of_gt (false_cons_lt_true_cons _ _))
      | false =>
        rw [genWord, shWord_cons_cons] at hw
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
        · rcases mem_support_consMap_imp h1 with ⟨w', hw', rfl⟩
          rw [genWord, List.cons_append]
          apply List.cons_le_cons false
          calc w' ≤ List.replicate j true ++ (false :: v') := shWord_replicate_true_le j v' w' hw'
            _ ≤ List.replicate j true ++ concatGen (j' :: L'') := list_append_le_append_left _ hv
        · rcases mem_support_consMap_imp h2 with ⟨w', hw', rfl⟩
          rw [genWord, List.cons_append]
          apply List.cons_le_cons false
          have hv' : v' ≤ List.replicate j' true ++ concatGen L'' := by
            simp only [concatGen_cons, genWord, List.cons_append] at hv
            rcases lt_or_eq_of_le hv with hlt | heq
            · cases hlt with
              | cons hlt' => exact le_of_lt hlt'
              | rel hrel => exact absurd hrel (by decide)
            · cases heq; exact le_rfl
          rcases lt_or_eq_of_le hj' with hlt | rfl
          · exact le_of_lt (shWord_lt_replicate_true j' j hlt (List.replicate j true)
              (concatGen L'') v' (concatGen (j' :: L'')) (concatGen_head_eq_false L'') hv' w' hw')
          · exact shWord_le_replicate_true j' (List.replicate j' true) (concatGen L'') v'
              (concatGen (j' :: L'')) hv' (fun v'' hv'' w'' hw'' => ih hL'' v'' hv'' w'' hw'') w' hw'

lemma prod_gen_support_le (L : List ℕ) (hL : L.Pairwise (· ≥ ·)) :
    ∀ w ∈ (prodSh (L.map gen)).support, w ≤ concatGen L := by
  induction L with
  | nil =>
    intro w hw
    simp [prodSh, one_def_Sh] at hw
    rw [hw, concatGen_nil]
  | cons j L' ih =>
    rw [List.pairwise_cons] at hL
    intro w hw
    simp only [List.map_cons, prodSh] at hw
    rcases exists_mem_support_of_mem_support_mul hw with ⟨u, hu, v, hv, hwuv⟩
    have hu' : u = genWord j := by simpa [gen] using hu
    subst hu'
    have hvle : v ≤ concatGen L' := ih hL.2 v hv
    exact shWord_genWord_le_concatGen j L' hL.1 v hvle w hwuv

lemma linearIndependent_prod_gen {ι : Type*} (f : ι → List ℕ)
    (hf_inj : Function.Injective f) (hf_pw : ∀ i, (f i).Pairwise (· ≥ ·)) :
    LinearIndependent ℚ (fun i => prodSh ((f i).map gen)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let t : Finset ι := s.filter (fun j => g j ≠ 0)
  have ht : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  rcases Finset.exists_max_image t (fun j => concatGen (f j)) ht with ⟨j₀, hj₀t, hj₀max⟩
  have hj₀s : j₀ ∈ s := (Finset.mem_filter.mp hj₀t).1
  have hgj₀ : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀t).2
  have h0 : (∑ j ∈ s, g j • prodSh ((f j).map gen)) (concatGen (f j₀)) = 0 := by
    rw [hsum]; rfl
  rw [Finsupp.finset_sum_apply] at h0
  rw [Finset.sum_eq_single j₀] at h0
  · rw [Finsupp.smul_apply, smul_eq_mul] at h0
    have hcoeff : (prodSh ((f j₀).map gen)) (concatGen (f j₀)) ≠ 0 :=
      Finsupp.mem_support_iff.mp (concatGen_mem_support_prod (f j₀))
    exact mul_ne_zero hgj₀ hcoeff h0
  · intro j hjs hjj₀
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hjt : j ∈ t := Finset.mem_filter.mpr ⟨hjs, hgj⟩
      have hle : concatGen (f j) ≤ concatGen (f j₀) := hj₀max j hjt
      have hne : concatGen (f j) ≠ concatGen (f j₀) := fun heq =>
        hjj₀ (hf_inj (concatGen_injective heq))
      have hlt : concatGen (f j) < concatGen (f j₀) := lt_of_le_of_ne hle hne
      have hnotmem : concatGen (f j₀) ∉ (prodSh ((f j).map gen)).support := by
        intro hmem
        exact not_lt_of_ge (prod_gen_support_le (f j) (hf_pw j) _ hmem) hlt
      rw [Finsupp.mem_support_iff, not_not] at hnotmem
      simp [hnotmem]
  · intro hj₀'
    exact absurd hj₀s hj₀'

def expToList {k m : ℕ} (e : Fin k → Fin (m + 1)) : List ℕ :=
  (List.finRange k).reverse.flatMap (fun i => List.replicate (e i).val i.val)

lemma expToList_count {k m : ℕ} (e : Fin k → Fin (m + 1)) (i : Fin k) :
    (expToList e).count i.val = (e i).val := by
  unfold expToList
  rw [List.count_flatMap]
  have h1 : ∀ j : Fin k, List.count i.val (List.replicate (e j).val j.val) =
      if j = i then (e i).val else 0 := by
    intro j
    have hrep : ∀ n : ℕ, List.count i.val (List.replicate n j.val) = if j = i then n else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ]
        by_cases hji : j = i
        · subst hji
          rw [List.count_cons_self, ih]
          simp
        · rw [List.count_cons_of_ne (fun h => hji (Fin.ext h)), ih]
          simp [hji]
    by_cases hji : j = i
    · subst hji; simpa using hrep (e j).val
    · simpa [hji] using hrep (e j).val
  have hmap : ((List.finRange k).reverse.map (List.count i.val ∘ fun j => List.replicate (e j).val j.val)) =
      (List.finRange k).reverse.map (fun j => if j = i then (e i).val else 0) :=
    List.map_congr_left (fun j _ => h1 j)
  rw [hmap]
  have hnodup : (List.finRange k).reverse.Nodup := List.nodup_reverse.mpr (List.nodup_finRange k)
  have hmem : i ∈ (List.finRange k).reverse := List.mem_reverse.mpr (List.mem_finRange i)
  have hsum : ∀ (l : List (Fin k)), l.Nodup →
      (l.map (fun j => if j = i then (e i).val else 0)).sum = if i ∈ l then (e i).val else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      rw [ih hl.2]
      by_cases hai : a = i
      · subst hai
        simp [hl.1]
      · have hia : i ≠ a := Ne.symm hai
        simp [hai, hia]
  rw [hsum _ hnodup, if_pos hmem]

lemma expToList_injective {k m : ℕ} : Function.Injective (@expToList k m) := by
  intro e₁ e₂ h
  funext i
  apply Fin.ext
  rw [← expToList_count e₁ i, ← expToList_count e₂ i, h]

lemma expToList_pairwise {k m : ℕ} (e : Fin k → Fin (m + 1)) :
    (expToList e).Pairwise (· ≥ ·) := by
  unfold expToList
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · have hpw : (List.finRange k).reverse.Pairwise (fun a b => a.val ≥ b.val) := by
      rw [List.pairwise_reverse]
      have h0 : (List.finRange k).Pairwise (· < ·) := List.pairwise_lt_finRange k
      exact h0.imp (fun h => le_of_lt h)
    exact hpw.imp (fun {a b} hab x hx y hy => by
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      exact hab)

lemma expToList_length {k m : ℕ} (e : Fin k → Fin (m + 1)) :
    (expToList e).length ≤ k * m := by
  unfold expToList
  rw [List.length_flatMap]
  have hle : ∀ l : List (Fin k),
      (l.map (fun i => (List.replicate (e i).val i.val).length)).sum ≤ l.length * m := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hlen : (List.replicate (e a).val a.val).length = (e a).val := List.length_replicate
      have ha : (e a).val ≤ m := Nat.lt_succ_iff.mp (e a).2
      omega
  simpa [List.length_reverse, List.length_finRange] using hle (List.finRange k).reverse

lemma finite_wordGenSet {H : Type*} [Ring H] (S : Finset H) (n : ℕ) :
    {x : H | ∃ l : List H, l.length ≤ n ∧ (∀ a ∈ l, a ∈ S) ∧ x = l.prod}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton (1 : H)).subset
    rintro x ⟨l, hl, _, rfl⟩
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    simp [hl0]
  | succ n ih =>
    have hsub : {x : H | ∃ l : List H, l.length ≤ n + 1 ∧ (∀ a ∈ l, a ∈ S) ∧ x = l.prod} ⊆
        {1} ∪ ⋃ a ∈ (S : Set H), (a * ·) ''
          {x : H | ∃ l : List H, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S) ∧ x = l.prod} := by
      rintro x ⟨l, hl, hlS, rfl⟩
      cases l with
      | nil => left; simp
      | cons a l =>
        right
        refine Set.mem_iUnion₂.mpr ⟨a, hlS a (List.mem_cons_self ..), l.prod,
          ⟨l, by simp at hl; omega, fun b hb => hlS b (List.mem_cons_of_mem _ hb), rfl⟩, ?_⟩
        simp
    exact ((Set.finite_singleton 1).union (S.finite_toSet.biUnion (fun a _ => ih.image (a * ·)))).subset hsub

lemma hasInfiniteGKDim_Sh : HasInfiniteGKDim ℚ Sh := by
  intro d
  let k : ℕ := d + 1
  let S : Finset Sh := (Finset.range k).image gen
  refine ⟨S, fun C => ?_⟩
  let N : ℕ := Nat.ceil (max 0 C * (k : ℝ) ^ k) + 1
  refine ⟨N, fun n hn => ?_⟩
  let m : ℕ := n / k
  have hfinW : FiniteDimensional ℚ (wordSpan ℚ S n) :=
    FiniteDimensional.span_of_finite ℚ (finite_wordGenSet S n)
  have hmem : ∀ e : Fin k → Fin (m + 1),
      prodSh ((expToList e).map gen) ∈ wordSpan ℚ S n := by
    intro e
    apply Submodule.subset_span
    refine ⟨(expToList e).map gen, ?_, ?_, (list_prod_eq_prodSh _).symm⟩
    · rw [List.length_map]
      exact le_trans (expToList_length e) (Nat.mul_div_le n k)
    · intro a ha
      rw [List.mem_map] at ha
      rcases ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      unfold expToList at hj
      rw [List.mem_flatMap] at hj
      rcases hj with ⟨i, _, hi⟩
      rw [List.mem_replicate] at hi
      rw [hi.2]
      exact i.2
  let f : (Fin k → Fin (m + 1)) → wordSpan ℚ S n :=
    fun e => ⟨prodSh ((expToList e).map gen), hmem e⟩
  have hli : LinearIndependent ℚ f := by
    have hli0 : LinearIndependent ℚ (fun e : Fin k → Fin (m + 1) => prodSh ((expToList e).map gen)) :=
      linearIndependent_prod_gen expToList expToList_injective expToList_pairwise
    exact LinearIndependent.of_comp (wordSpan ℚ S n).subtype hli0
  have hcard : (m + 1) ^ k ≤ Module.finrank ℚ (wordSpan ℚ S n) := by
    have h := hli.fintype_card_le_finrank
    simpa [Fintype.card_pi, Fintype.card_fin] using h
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_gt : (n : ℝ) / (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hkpos]
    have hnat : n < (m + 1) * k := by
      have hk0 : 0 < k := Nat.succ_pos d
      have hdiv := Nat.div_add_mod n k
      have hmod := Nat.mod_lt n hk0
      change n < (n / k + 1) * k
      linarith [Nat.mul_comm k (n / k)]
    exact_mod_cast le_of_lt hnat
  have hpow : ((n : ℝ) / (k : ℝ)) ^ k ≤ ((m + 1 : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hm_gt k
  have hfin_real : (((m + 1 : ℕ) : ℝ) ^ k) ≤ (Module.finrank ℚ (wordSpan ℚ S n) : ℝ) := by
    exact_mod_cast hcard
  have hn_gt : max 0 C * (k : ℝ) ^ k < (n : ℝ) := by
    have h1 : max 0 C * (k : ℝ) ^ k ≤ (Nat.ceil (max 0 C * (k : ℝ) ^ k) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max 0 C * (k : ℝ) ^ k) : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 ≤ max 0 C * (k : ℝ) ^ k := by positivity
    linarith
  have hC_lt : C * (n : ℝ) ^ d < ((n : ℝ) / (k : ℝ)) ^ k := by
    rw [div_pow, lt_div_iff₀ (pow_pos hkpos k)]
    have hC_le : C * (k : ℝ) ^ k ≤ max 0 C * (k : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)
    have h1 : C * (k : ℝ) ^ k < (n : ℝ) := lt_of_le_of_lt hC_le hn_gt
    have hnd : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
    calc C * (n : ℝ) ^ d * (k : ℝ) ^ k
        = (C * (k : ℝ) ^ k) * (n : ℝ) ^ d := by ring
      _ < (n : ℝ) * (n : ℝ) ^ d := mul_lt_mul_of_pos_right h1 hnd
      _ = (n : ℝ) ^ k := by rw [pow_succ']
  exact lt_of_lt_of_le hC_lt (le_trans hpow hfin_real)

end OMA.P_mo_402754

theorem OMA.solution : type_of% @OMA.S_mo_402754.main :=
  ⟨OMA.P_mo_402754.Sh, inferInstance, inferInstance,
    OMA.P_mo_402754.isConnected_Sh,
    OMA.P_mo_402754.finiteDimensional_primitiveSpace_Sh,
    OMA.P_mo_402754.hasInfiniteGKDim_Sh⟩
