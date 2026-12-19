import OMAStatements.S_mo_58864

open OMA.S_mo_58864

namespace OMA.P_mo_58864

abbrev MM : Type := Fin 2 → ℚ

abbrev BB : Type := TrivSqZeroExt ℚ MM

def NN : Type := Fin 3 → ℚ

instance : AddCommGroup NN := inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

instance : Module ℚ NN := inferInstanceAs (Module ℚ (Fin 3 → ℚ))

def mkN (a b c : ℚ) : NN := ![a, b, c]

lemma NN_ext (x y : NN) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma add_apply' (x y : NN) (i : Fin 3) : (x + y) i = x i + y i := rfl

lemma smul_apply' (q : ℚ) (x : NN) (i : Fin 3) : (q • x) i = q * x i := rfl

lemma zero_apply' (i : Fin 3) : (0 : NN) i = 0 := rfl

lemma mkN_apply0 (a b c : ℚ) : mkN a b c 0 = a := rfl
lemma mkN_apply1 (a b c : ℚ) : mkN a b c 1 = b := rfl
lemma mkN_apply2 (a b c : ℚ) : mkN a b c 2 = c := rfl

def gg : MM →ₗ[ℚ] Module.End ℚ NN :=
  LinearMap.mk₂ ℚ (fun (m : MM) (x : NN) => mkN 0 0 (m 0 * x 1 - m 1 * x 0))
    (by
      intro m1 m2 x
      apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, add_apply',
        Pi.add_apply] <;> ring)
    (by
      intro c m x
      apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, smul_apply',
        Pi.smul_apply, smul_eq_mul] <;> ring)
    (by
      intro m x y
      apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, add_apply'] <;> ring)
    (by
      intro c m x
      apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, smul_apply'] <;> ring)

lemma gg_apply (m : MM) (x : NN) : gg m x = mkN 0 0 (m 0 * x 1 - m 1 * x 0) := rfl

lemma gg_mul (x y : MM) : gg x * gg y = 0 := by
  apply LinearMap.ext
  intro z
  show gg x (gg y z) = 0
  rw [gg_apply, gg_apply]
  apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, zero_apply'] <;> ring

def rho : BB →ₐ[ℚ] Module.End ℚ NN :=
  TrivSqZeroExt.lift (Algebra.ofId ℚ (Module.End ℚ NN)) gg gg_mul
    (by
      intro r x
      rw [map_smul, Algebra.ofId_apply, Algebra.smul_def])
    (by
      intro r x
      rw [op_smul_eq_smul, map_smul, Algebra.ofId_apply, Algebra.smul_def, Algebra.commutes])

instance instModBN : Module BB NN := Module.compHom NN rho.toRingHom

lemma smul_def' (b : BB) (x : NN) : b • x = b.fst • x + gg b.snd x := by
  show rho b x = b.fst • x + gg b.snd x
  rw [rho, TrivSqZeroExt.lift_def, LinearMap.add_apply, Algebra.ofId_apply,
    Module.algebraMap_end_apply]

instance : IsScalarTower ℚ BB NN := by
  constructor
  intro q b x
  rw [smul_def', smul_def', TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, map_smul,
    LinearMap.smul_apply, smul_add, smul_assoc]

def DL : BB →ₗ[ℚ] NN where
  toFun b := mkN (b.snd 0) (b.snd 1) 0
  map_add' a b := by
    apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, add_apply',
      TrivSqZeroExt.snd_add, Pi.add_apply] <;> ring
  map_smul' c a := by
    apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, smul_apply',
      TrivSqZeroExt.snd_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

lemma DL_apply (b : BB) : DL b = mkN (b.snd 0) (b.snd 1) 0 := rfl

def DD : Derivation ℚ BB NN :=
  Derivation.mk' DL (by
    intro a b
    rw [smul_def', smul_def', DL_apply, DL_apply, DL_apply, gg_apply, gg_apply,
      TrivSqZeroExt.snd_mul]
    apply NN_ext <;> simp only [mkN_apply0, mkN_apply1, mkN_apply2, add_apply', smul_apply',
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul] <;> ring)

lemma DD_apply (b : BB) : DD b = mkN (b.snd 0) (b.snd 1) 0 := rfl

end OMA.P_mo_58864

open OMA.P_mo_58864 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58864.main) := by
  intro h
  obtain ⟨e⟩ := h MM
  let L : MM →ₗ[ℚ] NN :=
    (DD.liftKaehlerDifferential.restrictScalars ℚ) ∘ₗ e.symm.toLinearMap
  have hs : Function.Surjective L := by
    intro v
    let e0 : MM := Pi.single 0 1
    let e1 : MM := Pi.single 1 1
    refine ⟨e (v 0 • KaehlerDifferential.D ℚ BB (TrivSqZeroExt.inr e0) +
      v 1 • KaehlerDifferential.D ℚ BB (TrivSqZeroExt.inr e1) +
      v 2 • ((TrivSqZeroExt.inr e0 : BB) • KaehlerDifferential.D ℚ BB (TrivSqZeroExt.inr e1))),
      ?_⟩
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.restrictScalars_apply, map_add, LinearMap.map_smul_of_tower,
      Derivation.liftKaehlerDifferential_comp_D]
    rw [smul_def', DD_apply, DD_apply, gg_apply]
    apply NN_ext <;> simp [add_apply', smul_apply', mkN_apply0, mkN_apply1, mkN_apply2, e0, e1]
  have h1 := LinearMap.finrank_range_le L
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h1
  have h2 : Module.finrank ℚ NN = 3 := Module.finrank_fin_fun ℚ
  have h3 : Module.finrank ℚ MM = 2 := Module.finrank_fin_fun ℚ
  omega
