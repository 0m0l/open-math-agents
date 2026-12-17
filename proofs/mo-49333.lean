import OMAStatements.S_mo_49333
import Mathlib
open TensorProduct


namespace OMA.P49333

instance (priority := high) instCSQ : CommSemiring ℚ :=
  @Semifield.toCommSemiring ℚ (@Field.toSemifield ℚ inferInstance)

def H : Type := ZMod 3 → ℚ

noncomputable instance instRingH : Ring H := inferInstanceAs (Ring (ZMod 3 → ℚ))

noncomputable instance instAlgebraH : Algebra ℚ H := inferInstanceAs (Algebra ℚ (ZMod 3 → ℚ))

@[simp] lemma mul_ap (f g : H) (x : ZMod 3) : (f * g) x = f x * g x := rfl
@[simp] lemma one_ap (x : ZMod 3) : (1 : H) x = 1 := rfl
@[simp] lemma zero_ap (x : ZMod 3) : (0 : H) x = 0 := rfl
@[simp] lemma add_ap (f g : H) (x : ZMod 3) : (f + g) x = f x + g x := rfl
@[simp] lemma smul_ap (r : ℚ) (f : H) (x : ZMod 3) : (r • f) x = r * f x := rfl
@[simp] lemma algebraMap_ap (r : ℚ) (x : ZMod 3) : (algebraMap ℚ H r) x = r := rfl
lemma sum_ap {ι : Type} (s : Finset ι) (f : ι → H) (x : ZMod 3) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  Finset.sum_apply x s f

noncomputable def ev (a : ZMod 3) : H →ₐ[ℚ] ℚ where
  toFun h := h a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma ev_apply (a : ZMod 3) (h : H) : ev a h = h a := rfl

noncomputable def c2 (a b : ZMod 3) : H ⊗[ℚ] H →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (ev a) (ev b) (fun _ _ => Commute.all _ _)

noncomputable def c3 (a b c : ZMod 3) : (H ⊗[ℚ] H) ⊗[ℚ] H →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (c2 a b) (ev c) (fun _ _ => Commute.all _ _)

noncomputable def c4 (a b c d : ZMod 3) : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (c3 a b c) (ev d) (fun _ _ => Commute.all _ _)

noncomputable def c3' (a b c : ZMod 3) : H ⊗[ℚ] (H ⊗[ℚ] H) →ₐ[ℚ] ℚ :=
  Algebra.TensorProduct.lift (ev a) (c2 b c) (fun _ _ => Commute.all _ _)

@[simp] lemma c2_tmul (a b : ZMod 3) (x y : H) : c2 a b (x ⊗ₜ y) = x a * y b := by
  simp [c2]

@[simp] lemma c3_tmul (a b c : ZMod 3) (X : H ⊗[ℚ] H) (y : H) :
    c3 a b c (X ⊗ₜ y) = c2 a b X * y c := by
  simp [c3]

@[simp] lemma c4_tmul (a b c d : ZMod 3) (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (y : H) :
    c4 a b c d (X ⊗ₜ y) = c3 a b c X * y d := by
  simp [c4]

@[simp] lemma c3'_tmul (a b c : ZMod 3) (x : H) (Y : H ⊗[ℚ] H) :
    c3' a b c (x ⊗ₜ Y) = x a * c2 b c Y := by
  simp [c3']

def e (a : ZMod 3) : H := fun x => if x = a then 1 else 0

@[simp] lemma e_ap (a x : ZMod 3) : e a x = if x = a then 1 else 0 := rfl

lemma recon1 (h : H) : h = ∑ a, h a • e a := by
  funext x
  rw [sum_ap, Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma recon2 (X : H ⊗[ℚ] H) : X = ∑ a, ∑ b, c2 a b X • (e a ⊗ₜ e b) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    conv_lhs => rw [recon1 x, recon1 y]
    simp only [sum_tmul]
    simp only [tmul_sum, smul_tmul_smul, c2_tmul]
  | add X Y hX hY =>
    conv_lhs => rw [hX, hY]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

lemma recon3 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) :
    X = ∑ a, ∑ b, ∑ c, c3 a b c X • ((e a ⊗ₜ e b) ⊗ₜ e c) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    conv_lhs => rw [recon2 x, recon1 y]
    simp only [sum_tmul]
    simp only [tmul_sum, smul_tmul_smul, c3_tmul]
  | add X Y hX hY =>
    conv_lhs => rw [hX, hY]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

lemma recon4 (X : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H) :
    X = ∑ a, ∑ b, ∑ c, ∑ d, c4 a b c d X • (((e a ⊗ₜ e b) ⊗ₜ e c) ⊗ₜ e d) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    conv_lhs => rw [recon3 x, recon1 y]
    simp only [sum_tmul]
    simp only [tmul_sum, smul_tmul_smul, c4_tmul]
  | add X Y hX hY =>
    conv_lhs => rw [hX, hY]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

lemma ext2 {X Y : H ⊗[ℚ] H} (h : ∀ a b, c2 a b X = c2 a b Y) : X = Y := by
  rw [recon2 X, recon2 Y]
  simp only [h]

lemma ext3 {X Y : (H ⊗[ℚ] H) ⊗[ℚ] H} (h : ∀ a b c, c3 a b c X = c3 a b c Y) : X = Y := by
  rw [recon3 X, recon3 Y]
  simp only [h]

lemma ext4 {X Y : ((H ⊗[ℚ] H) ⊗[ℚ] H) ⊗[ℚ] H}
    (h : ∀ a b c d, c4 a b c d X = c4 a b c d Y) : X = Y := by
  rw [recon4 X, recon4 Y]
  simp only [h]

noncomputable def psi2 (F : ZMod 3 → ZMod 3 → ℚ) : H ⊗[ℚ] H :=
  ∑ a, ∑ b, F a b • (e a ⊗ₜ e b)

noncomputable def psi3 (F : ZMod 3 → ZMod 3 → ZMod 3 → ℚ) : (H ⊗[ℚ] H) ⊗[ℚ] H :=
  ∑ a, ∑ b, ∑ c, F a b c • ((e a ⊗ₜ e b) ⊗ₜ e c)

@[simp] lemma c2_psi2 (F : ZMod 3 → ZMod 3 → ℚ) (x y : ZMod 3) : c2 x y (psi2 F) = F x y := by
  simp [psi2]

@[simp] lemma c3_psi3 (F : ZMod 3 → ZMod 3 → ZMod 3 → ℚ) (x y z : ZMod 3) :
    c3 x y z (psi3 F) = F x y z := by
  simp [psi3]


noncomputable def Del : H →ₐ[ℚ] H ⊗[ℚ] H where
  toFun h := psi2 (fun a b => h (a + b))
  map_one' := ext2 fun a b => by simp
  map_mul' f g := ext2 fun a b => by simp
  map_zero' := ext2 fun a b => by simp
  map_add' f g := ext2 fun a b => by simp
  commutes' r := ext2 fun a b => by simp

lemma Del_apply (h : H) : Del h = psi2 (fun a b => h (a + b)) := rfl

@[simp] lemma c2_Del (h : H) (a b : ZMod 3) : c2 a b (Del h) = h (a + b) := by
  rw [Del_apply, c2_psi2]

def negA : H →ₐ[ℚ] H where
  toFun h := fun x => h (-x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def Sop : H →ₐ[ℚ] Hᵐᵒᵖ :=
  negA.toOpposite (fun f g => by funext x; exact mul_comm (f (-x)) (g (-x)))

@[simp] lemma Sop_unop (h : H) (x : ZMod 3) : (MulOpposite.unop (Sop h)) x = h (-x) := rfl

def tw (a b : ZMod 3) : ℚ := if a = 1 ∧ b = 1 then 2 else 1

def phiF (a b c : ZMod 3) : ℚ := tw b c * tw a (b + c) / (tw (a + b) c * tw a b)

def phiI (a b c : ZMod 3) : ℚ := (phiF a b c)⁻¹

lemma phiF_ne : ∀ a b c : ZMod 3, phiF a b c ≠ 0 := by decide +kernel

lemma phiF_counit : ∀ a c : ZMod 3, phiF a 0 c = 1 := by decide +kernel

lemma phiF_pent : ∀ x y z w : ZMod 3,
    phiF y z w * phiF x (y + z) w * phiF x y z = phiF x y (z + w) * phiF (x + y) z w := by
  decide +kernel

lemma phiF_anti : ∀ x : ZMod 3, phiF x (-x) x = 1 := by decide +kernel

lemma phiI_anti : ∀ x : ZMod 3, phiI (-x) x (-x) = 1 := by decide +kernel

lemma phi_hexL : ∀ x y z : ZMod 3, phiF z x y * phiI x z y * phiF x y z = 1 := by decide +kernel

lemma phi_hexR : ∀ x y z : ZMod 3, phiI y z x * phiF y x z * phiI x y z = 1 := by decide +kernel

lemma phiF_112 : phiF 1 1 2 ≠ 1 := by decide +kernel

noncomputable def pval : (H ⊗[ℚ] H) ⊗[ℚ] H := psi3 phiF

noncomputable def pinv : (H ⊗[ℚ] H) ⊗[ℚ] H := psi3 phiI

noncomputable def Phi : ((H ⊗[ℚ] H) ⊗[ℚ] H)ˣ where
  val := pval
  inv := pinv
  val_inv := ext3 fun a b c => by simp [pval, pinv, phiI, phiF_ne]
  inv_val := ext3 fun a b c => by simp [pval, pinv, phiI, phiF_ne]

@[simp] lemma Phi_val : Phi.val = psi3 phiF := rfl
@[simp] lemma Phi_inv : Phi.inv = psi3 phiI := rfl

end OMA.P49333

namespace OMA.P49333
open OMA.S_mo_49333

lemma L_lid (X : H ⊗[ℚ] H) (x : ZMod 3) :
    (Algebra.TensorProduct.lid ℚ H (Algebra.TensorProduct.map (ev 0) (AlgHom.id ℚ H) X)) x =
      c2 0 x X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add X Y hX hY => simp only [map_add, add_ap, hX, hY]

lemma L_rid (X : H ⊗[ℚ] H) (x : ZMod 3) :
    (Algebra.TensorProduct.rid ℚ ℚ H (Algebra.TensorProduct.map (AlgHom.id ℚ H) (ev 0) X)) x =
      c2 x 0 X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add X Y hX hY => simp only [map_add, add_ap, hX, hY]

lemma L_comm (X : H ⊗[ℚ] H) (x y : ZMod 3) :
    c2 x y (Algebra.TensorProduct.comm ℚ H H X) = c2 y x X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_assocsymm (W : H ⊗[ℚ] (H ⊗[ℚ] H)) (x y z : ZMod 3) :
    c3 x y z ((Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm W) = c3' x y z W := by
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul a Y =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [mul_assoc]
    | add Y1 Y2 h1 h2 => simp only [tmul_add, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_mapIdDel (Y : H ⊗[ℚ] H) (x y z : ZMod 3) :
    c3' x y z (Algebra.TensorProduct.map (AlgHom.id ℚ H) Del Y) = c2 x (y + z) Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_mapDelId (Y : H ⊗[ℚ] H) (x y z : ZMod 3) :
    c3 x y z (Algebra.TensorProduct.map Del (AlgHom.id ℚ H) Y) = c2 (x + y) z Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_idEpsId (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y : ZMod 3) :
    c2 x y (idEpsId ℚ H (ev 0) X) = c3 x 0 y X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have hr : (Algebra.TensorProduct.rid ℚ ℚ H) (a ⊗ₜ (ev 0) b) = b 0 • a := rfl
      simp only [idEpsId, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        c3_tmul, c2_tmul]
      erw [hr]
      simp only [smul_ap]
      ring
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_perm312 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z : ZMod 3) :
    c3 x y z (perm312 ℚ H X) = c3 z x y X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [perm312, mul_comm, mul_left_comm, mul_assoc]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_perm132 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z : ZMod 3) :
    c3 x y z (perm132 ℚ H X) = c3 x z y X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [perm132, mul_comm, mul_left_comm, mul_assoc]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_perm231 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z : ZMod 3) :
    c3 x y z (perm231 ℚ H X) = c3 y z x X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [perm231, mul_comm, mul_left_comm, mul_assoc]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_perm213 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z : ZMod 3) :
    c3 x y z (perm213 ℚ H X) = c3 y x z X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [perm213, mul_comm, mul_left_comm, mul_assoc]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_oneTensor3 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z w : ZMod 3) :
    c4 x y z w (oneTensor3 ℚ H X) = c3 y z w X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [oneTensor3]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_tensorOne3 (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z w : ZMod 3) :
    c4 x y z w (tensorOne3 ℚ H X) = c3 x y z X := by
  simp [tensorOne3]

lemma L_idDeltaId (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z w : ZMod 3) :
    c4 x y z w (idDeltaId ℚ H Del X) = c3 x (y + z) w X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [idDeltaId, L_assocsymm]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_assoc4 (A : H ⊗[ℚ] H) (Y : H ⊗[ℚ] H) (x y z w : ZMod 3) :
    c4 x y z w ((Algebra.TensorProduct.assoc ℚ ℚ ℚ (H ⊗[ℚ] H) H H).symm (A ⊗ₜ Y)) =
      c2 x y A * c2 z w Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_assoc]
  | add Y1 Y2 h1 h2 => simp only [tmul_add, map_add, mul_add, h1, h2]

lemma L_idIdDelta (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z w : ZMod 3) :
    c4 x y z w (idIdDelta ℚ H Del X) = c3 x y (z + w) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c => simp [idIdDelta, L_assoc4]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_deltaIdId (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x y z w : ZMod 3) :
    c4 x y z w (deltaIdId ℚ H Del X) = c3 (x + y) z w X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c =>
    induction A using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [deltaIdId]
    | add Y1 Y2 h1 h2 => simp only [add_tmul, map_add, h1, h2]
  | add X Y hX hY => simp only [map_add, hX, hY]

lemma L_antiLeft (X : H ⊗[ℚ] H) (x : ZMod 3) :
    (antipodeLeftMap ℚ H Sop 1 X) x = c2 (-x) x X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipodeLeftMap]
  | add X Y hX hY => simp only [map_add, add_ap, hX, hY]

lemma L_antiRight (X : H ⊗[ℚ] H) (x : ZMod 3) :
    (antipodeRightMap ℚ H Sop 1 X) x = c2 x (-x) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipodeRightMap]
  | add X Y hX hY => simp only [map_add, add_ap, hX, hY]

lemma L_antiPhi (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x : ZMod 3) :
    (antipodePhiMap ℚ H Sop 1 1 X) x = c3 x (-x) x X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c => simp [antipodePhiMap, L_antiRight]
  | add X Y hX hY => simp only [map_add, add_ap, hX, hY]

lemma L_antiPhiInv (X : (H ⊗[ℚ] H) ⊗[ℚ] H) (x : ZMod 3) :
    (antipodePhiInvMap ℚ H Sop 1 1 X) x = c3 (-x) x (-x) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul A c => simp [antipodePhiInvMap, L_antiLeft]
  | add X Y hX hY => simp only [map_add, add_ap, hX, hY]

end OMA.P49333

namespace OMA.P49333
open OMA.S_mo_49333

lemma f_counit_left (h : H) :
    (Algebra.TensorProduct.lid ℚ H) (Algebra.TensorProduct.map (ev 0) (AlgHom.id ℚ H) (Del h)) = h := by
  funext x
  rw [L_lid]
  simp

lemma f_counit_right (h : H) :
    (Algebra.TensorProduct.rid ℚ ℚ H) (Algebra.TensorProduct.map (AlgHom.id ℚ H) (ev 0) (Del h)) = h := by
  funext x
  rw [L_rid]
  simp

lemma f_quasi_coassoc (h : H) :
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℚ H) Del (Del h)) * Phi.val =
      Phi.val * Algebra.TensorProduct.map Del (AlgHom.id ℚ H) (Del h) := ext3 fun x y z => by
  rw [map_mul, map_mul, L_assocsymm, L_mapIdDel, L_mapDelId, Phi_val, c3_psi3, c2_Del, c2_Del,
    add_assoc, mul_comm]

lemma f_phi_counit : idEpsId ℚ H (ev 0) Phi.val = 1 := ext2 fun x y => by
  rw [L_idEpsId, Phi_val, c3_psi3, phiF_counit, map_one]

lemma f_pentagon :
    oneTensor3 ℚ H Phi.val * idDeltaId ℚ H Del Phi.val * tensorOne3 ℚ H Phi.val =
      idIdDelta ℚ H Del Phi.val * deltaIdId ℚ H Del Phi.val := ext4 fun x y z w => by
  rw [map_mul, map_mul, map_mul, L_oneTensor3, L_idDeltaId, L_tensorOne3, L_idIdDelta,
    L_deltaIdId, Phi_val, c3_psi3, c3_psi3, c3_psi3, c3_psi3, c3_psi3, phiF_pent]

lemma f_antipode_left (h : H) : antipodeLeftMap ℚ H Sop 1 (Del h) = (ev 0 h) • (1 : H) := by
  funext x
  rw [L_antiLeft]
  simp

lemma f_antipode_right (h : H) : antipodeRightMap ℚ H Sop 1 (Del h) = (ev 0 h) • (1 : H) := by
  funext x
  rw [L_antiRight]
  simp

lemma f_antipode_phi : antipodePhiMap ℚ H Sop 1 1 Phi.val = 1 := by
  funext x
  rw [L_antiPhi, Phi_val, c3_psi3, phiF_anti]
  rfl

lemma f_antipode_phi_inv : antipodePhiInvMap ℚ H Sop 1 1 Phi.inv = 1 := by
  funext x
  rw [L_antiPhiInv, Phi_inv, c3_psi3, phiI_anti]
  rfl

lemma f_quasi_cocomm (h : H) :
    Algebra.TensorProduct.comm ℚ H H (Del h) * (1 : (H ⊗[ℚ] H)ˣ).val =
      (1 : (H ⊗[ℚ] H)ˣ).val * Del h := ext2 fun x y => by
  rw [Units.val_one, mul_one, one_mul, L_comm, c2_Del, c2_Del, add_comm]

lemma hexL_core : perm312 ℚ H Phi.val * perm132 ℚ H Phi.inv * Phi.val = 1 := ext3 fun x y z => by
  rw [map_mul, map_mul, map_one, L_perm312, L_perm132, Phi_val, Phi_inv, c3_psi3, c3_psi3, c3_psi3,
    phi_hexL]

lemma hexR_core : perm231 ℚ H Phi.inv * perm213 ℚ H Phi.val * Phi.inv = 1 := ext3 fun x y z => by
  rw [map_mul, map_mul, map_one, L_perm231, L_perm213, Phi_val, Phi_inv, c3_psi3, c3_psi3, c3_psi3,
    phi_hexR]

lemma e12_one : embed12 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val = 1 := by rw [Units.val_one]; exact map_one _
lemma e13_one : embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val = 1 := by rw [Units.val_one]; exact map_one _
lemma e23_one : embed23 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val = 1 := by rw [Units.val_one]; exact map_one _
lemma mDel_one : Algebra.TensorProduct.map Del (AlgHom.id ℚ H) (1 : (H ⊗[ℚ] H)ˣ).val = 1 := by
  rw [Units.val_one]; exact map_one _
lemma aDel_one : (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
    (Algebra.TensorProduct.map (AlgHom.id ℚ H) Del (1 : (H ⊗[ℚ] H)ˣ).val) = 1 := by
  rw [Units.val_one, map_one]; exact map_one _

lemma f_hexagon_left :
    Algebra.TensorProduct.map Del (AlgHom.id ℚ H) (1 : (H ⊗[ℚ] H)ˣ).val =
      perm312 ℚ H Phi.val * embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * perm132 ℚ H Phi.inv *
        embed23 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * Phi.val := by
  refine ext3 fun x y z => ?_
  rw [map_mul, map_mul, map_mul, map_mul, e13_one, e23_one, mDel_one]
  simp only [map_one, mul_one]
  rw [L_perm312, L_perm132, Phi_val, Phi_inv, c3_psi3, c3_psi3, c3_psi3, phi_hexL]

lemma f_hexagon_right :
    (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℚ H) Del (1 : (H ⊗[ℚ] H)ˣ).val) =
      perm231 ℚ H Phi.inv * embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * perm213 ℚ H Phi.val *
        embed12 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * Phi.inv := by
  refine ext3 fun x y z => ?_
  rw [map_mul, map_mul, map_mul, map_mul, e13_one, e12_one, aDel_one]
  simp only [map_one, mul_one]
  rw [L_perm231, L_perm213, Phi_val, Phi_inv, c3_psi3, c3_psi3, c3_psi3, phi_hexR]

lemma f_triangular :
    Algebra.TensorProduct.comm ℚ H H (1 : (H ⊗[ℚ] H)ˣ).val * (1 : (H ⊗[ℚ] H)ˣ).val = 1 := by
  rw [Units.val_one, mul_one]; exact map_one _

theorem exists_Q (Φ : ((H ⊗[ℚ] H) ⊗[ℚ] H)ˣ)
    (hqc : ∀ h : H, (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℚ H) Del (Del h)) * Φ.val =
      Φ.val * Algebra.TensorProduct.map Del (AlgHom.id ℚ H) (Del h))
    (hpc : idEpsId ℚ H (ev 0) Φ.val = 1)
    (hpent : oneTensor3 ℚ H Φ.val * idDeltaId ℚ H Del Φ.val * tensorOne3 ℚ H Φ.val =
      idIdDelta ℚ H Del Φ.val * deltaIdId ℚ H Del Φ.val)
    (hap : antipodePhiMap ℚ H Sop 1 1 Φ.val = 1)
    (hapi : antipodePhiInvMap ℚ H Sop 1 1 Φ.inv = 1)
    (hhl : Algebra.TensorProduct.map Del (AlgHom.id ℚ H) (1 : (H ⊗[ℚ] H)ˣ).val =
      perm312 ℚ H Φ.val * embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * perm132 ℚ H Φ.inv *
        embed23 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * Φ.val)
    (hhr : (Algebra.TensorProduct.assoc ℚ ℚ ℚ H H H).symm
        (Algebra.TensorProduct.map (AlgHom.id ℚ H) Del (1 : (H ⊗[ℚ] H)ˣ).val) =
      perm231 ℚ H Φ.inv * embed13 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * perm213 ℚ H Φ.val *
        embed12 ℚ H (1 : (H ⊗[ℚ] H)ˣ).val * Φ.inv)
    (hne : Φ.val ≠ 1) :
    ∃ (Q : TriangularQuasiHopfAlgebra ℚ H), Module.finrank ℚ H = 3 ∧ Q.Φ.val ≠ 1 ∧ Q.R.val = 1 :=
  ⟨{ Δ := Del
     ε := ev 0
     Φ := Φ
     S := Sop
     α := 1
     β := 1
     R := 1
     counit_left := f_counit_left
     counit_right := f_counit_right
     quasi_coassoc := hqc
     phi_counit := hpc
     pentagon := hpent
     antipode_left := f_antipode_left
     antipode_right := f_antipode_right
     antipode_phi := hap
     antipode_phi_inv := hapi
     quasi_cocomm := f_quasi_cocomm
     hexagon_left := hhl
     hexagon_right := hhr
     triangular := f_triangular },
    by
      have h1 := Module.finrank_fintype_fun_eq_card (R := ℚ) (η := ZMod 3)
      rw [ZMod.card] at h1
      exact h1,
    hne, rfl⟩

lemma Phi_ne : Phi.val ≠ 1 := by
  intro h
  have h2 := congrArg (c3 1 1 2) h
  rw [Phi_val, c3_psi3, map_one] at h2
  exact phiF_112 h2

end OMA.P49333

theorem OMA.solution : type_of% @OMA.S_mo_49333.main :=
  ⟨OMA.P49333.H, inferInstance, inferInstance,
    OMA.P49333.exists_Q OMA.P49333.Phi OMA.P49333.f_quasi_coassoc OMA.P49333.f_phi_counit
      OMA.P49333.f_pentagon OMA.P49333.f_antipode_phi OMA.P49333.f_antipode_phi_inv
      OMA.P49333.f_hexagon_left OMA.P49333.f_hexagon_right OMA.P49333.Phi_ne⟩
