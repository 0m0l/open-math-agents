import OMAStatements.S_mo_308813
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fintype.Perm
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Notation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Module

namespace Mo308813Proof

open OMA.S_mo_308813 MeasureTheory Filter Set
open scoped ContDiff Manifold Matrix Topology

universe u v

-- Section 1: Standard basis, symplectic orientation, and determinant helpers

private noncomputable def eVec {m : ℕ} (i : Fin m) : Euc m :=
  EuclideanSpace.single i 1

private noncomputable def linToMat {m : ℕ} (L : Euc m →L[ℝ] Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (L (eVec j)).ofLp i

private lemma eVec_apply {m : ℕ} (i j : Fin m) :
    (eVec i).ofLp j = if j = i then 1 else 0 := by
  simp [eVec, eq_comm]

private lemma euc_expand {m : ℕ} (v : Euc m) :
    v = ∑ i : Fin m, v.ofLp i • eVec i := by
  ext j
  simp [eVec_apply]

private lemma lin_apply_coord {m : ℕ} (L : Euc m →L[ℝ] Euc m) (v : Euc m) (i : Fin m) :
    (L v).ofLp i = ∑ j : Fin m, linToMat L i j * v.ofLp j := by
  conv_lhs => rw [euc_expand v, map_sum]
  simp [linToMat, mul_comm]

private lemma linToMat_det {m : ℕ} (L : Euc m →L[ℝ] Euc m) :
    (linToMat L).det = LinearMap.det L.toLinearMap := by
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hb : LinearMap.toMatrix b b L.toLinearMap = linToMat L := by
    ext i j
    simp [b, linToMat, eVec, LinearMap.toMatrix_apply]
  rw [← hb, LinearMap.det_toMatrix]

private lemma linToMat_comp {m : ℕ} (L₁ L₂ : Euc m →L[ℝ] Euc m) :
    linToMat (L₁.comp L₂) = linToMat L₁ * linToMat L₂ := by
  ext i k
  simp only [linToMat, Matrix.of_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  exact lin_apply_coord L₁ (L₂ (eVec k)) i

private noncomputable def colsMat {m : ℕ} (v : Fin m → Euc m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (v j).ofLp i

private lemma colsMat_eVec (m : ℕ) : colsMat (eVec (m := m)) = 1 := by
  ext i j
  simp [colsMat, eVec_apply, Matrix.one_apply]

private lemma colsMat_comp {m : ℕ} (L : Euc m →L[ℝ] Euc m) (v : Fin m → Euc m) :
    colsMat (fun j => L (v j)) = linToMat L * colsMat v := by
  ext i j
  simp only [colsMat, Matrix.of_apply, Matrix.mul_apply]
  exact lin_apply_coord L (v j) i

private noncomputable def alt1Lin {m : ℕ} (A : Euc m [⋀^Fin 1]→L[ℝ] ℝ) : Euc m →ₗ[ℝ] ℝ where
  toFun z := A ![z]
  map_add' x y := by
    have h := A.toAlternatingMap.map_update_add ![x] 0 x y
    have u : ∀ z, Function.update ![x] (0 : Fin 1) z = ![z] := fun z => by funext r; fin_cases r; rfl
    rw [u, u, u] at h; exact h
  map_smul' c x := by
    have h := A.toAlternatingMap.map_update_smul ![x] 0 c x
    have u : ∀ z, Function.update ![x] (0 : Fin 1) z = ![z] := fun z => by funext r; fin_cases r; rfl
    rw [u, u] at h; exact h

private noncomputable def alt2Bilin {m : ℕ} (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ) :
    Euc m →ₗ[ℝ] Euc m →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => B ![x, y]
      map_add' := fun y₁ y₂ => by
        have h := B.toAlternatingMap.map_update_add ![x, y₁] 1 y₁ y₂
        have u : ∀ z, Function.update ![x, y₁] (1 : Fin 2) z = ![x, z] := fun z => by
          funext r; fin_cases r <;> rfl
        rw [u, u, u] at h; exact h
      map_smul' := fun c y => by
        have h := B.toAlternatingMap.map_update_smul ![x, y] 1 c y
        have u : ∀ z, Function.update ![x, y] (1 : Fin 2) z = ![x, z] := fun z => by
          funext r; fin_cases r <;> rfl
        rw [u, u] at h; exact h }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    have h := B.toAlternatingMap.map_update_add ![x₁, y] 0 x₁ x₂
    have u : ∀ z, Function.update ![x₁, y] (0 : Fin 2) z = ![z, y] := fun z => by
      funext r; fin_cases r <;> rfl
    rw [u, u, u] at h; exact h
  map_smul' c x := LinearMap.ext fun y => by
    have h := B.toAlternatingMap.map_update_smul ![x, y] 0 c x
    have u : ∀ z, Function.update ![x, y] (0 : Fin 2) z = ![z, y] := fun z => by
      funext r; fin_cases r <;> rfl
    rw [u, u] at h; exact h

private lemma alt2_skew {m : ℕ} (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ) (x y : Euc m) :
    B ![y, x] = -B ![x, y] := by
  have h := B.map_swap ![x, y] Fin.zero_ne_one
  have u : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by funext r; fin_cases r <;> rfl
  rw [u] at h; exact h

private lemma alt_map_det_eVec {m : ℕ} (f : AlternatingMap ℝ (Euc m) ℝ (Fin m))
    (v : Fin m → Euc m) :
    f v = (colsMat v).det * f eVec := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m) (w : Fin m → Euc m),
      f w = ∑ idx : {i : Fin m // i.1 < k} → Fin m,
        (∏ i : {i : Fin m // i.1 < k}, (w i.1).ofLp (idx i)) *
          f (fun j => if hj : j.1 < k then eVec (idx ⟨j, hj⟩) else w j) := by
    intro k; induction k with
    | zero =>
      intro _ w
      have : IsEmpty {i : Fin m // i.1 < 0} := ⟨fun i => Nat.not_lt_zero _ i.2⟩
      let _ : Unique ({i : Fin m // i.1 < 0} → Fin m) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique]; simp
    | succ k ih =>
      intro hk w
      let ik : Fin m := ⟨k, hk⟩
      rw [ih (by omega) w]
      have hsplit : ∀ idx : {i : Fin m // i.1 < k} → Fin m,
          (∏ i : {i : Fin m // i.1 < k}, (w i.1).ofLp (idx i)) *
            f (fun j => if hj : j.1 < k then eVec (idx ⟨j, hj⟩) else w j) =
          ∑ r : Fin m, ((∏ i : {i : Fin m // i.1 < k}, (w i.1).ofLp (idx i)) * (w ik).ofLp r) *
            f (fun j => if hj : j.1 < k + 1 then
              eVec (if hjk : j.1 < k then idx ⟨j, hjk⟩ else r) else w j) := fun idx => by
        let g : Fin m → Euc m := fun j => if hj : j.1 < k then eVec (idx ⟨j, hj⟩) else w j
        have hgik : g ik = w ik := dif_neg (lt_irrefl k)
        have h1 : f g = ∑ r : Fin m, (w ik).ofLp r * f (Function.update g ik (eVec r)) := by
          conv_lhs => rw [← Function.update_eq_self ik g, hgik, euc_expand (w ik), f.map_update_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [f.map_update_smul, smul_eq_mul]
        change _ * f g = _; rw [h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc]; congr 1; congr 1; funext j
        by_cases hjk : j = ik
        · subst hjk; simp [ik]
        · have hjv : j.1 ≠ k := Fin.val_ne_of_ne hjk
          rw [Function.update_of_ne hjk]; dsimp only [g]
          by_cases hlt : j.1 < k
          · simp [hlt, show j.1 < k + 1 by omega]
          · simp [hlt, show ¬j.1 < k + 1 by omega]
      simp_rw [hsplit]
      let eqv : (({i : Fin m // i.1 < k} → Fin m) × Fin m) ≃
          ({i : Fin m // i.1 < k + 1} → Fin m) :=
        { toFun := fun p i => if h : i.1.1 < k then p.1 ⟨i.1, h⟩ else p.2
          invFun := fun idx => (fun i => idx ⟨i.1, by omega⟩, idx ⟨ik, by simp [ik]⟩)
          left_inv := fun ⟨idx, r⟩ => by
            ext i; · simp [i.2]
            · simp [ik]
          right_inv := fun idx => by
            funext ⟨j, hj⟩; dsimp
            by_cases h : j.1 < k
            · simp [h]
            · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp [ik]; omega }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eqv _ _ fun ⟨idx, r⟩ => ?_
      congr 1
      let se : Option {i : Fin m // i.1 < k} ≃ {i : Fin m // i.1 < k + 1} :=
        { toFun := fun o => match o with
            | none => ⟨ik, by simp [ik]⟩
            | some i => ⟨i.1, by omega⟩
          invFun := fun j => if h : j.1.1 < k then some ⟨j.1, h⟩ else none
          left_inv := fun o => by cases o with | none => simp [ik] | some i => simp [i.2]
          right_inv := fun ⟨j, hj⟩ => by
            by_cases h : j.1 < k
            · simp [h]
            · simp only [h, ↓reduceDIte]; ext; dsimp [ik]; omega }
      rw [← Fintype.prod_equiv se
        (fun o => (w (se o).1).ofLp (eqv (idx, r) (se o)))
        (fun j => (w j.1).ofLp (eqv (idx, r) j)) (fun _ => rfl)]
      rw [Fintype.prod_option, mul_comm]
      congr 1
      · simp [se, eqv, ik]
      · refine Finset.prod_congr rfl fun i _ => by simp [se, eqv, i.2]
  have hfull := hgen m le_rfl v
  let fe : (Fin m → Fin m) ≃ ({i : Fin m // i.1 < m} → Fin m) :=
    { toFun := fun g i => g i.1
      invFun := fun g i => g ⟨i, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hfull, ← Fintype.sum_equiv fe (fun g => (∏ i : {i : Fin m // i.1 < m}, (v i.1).ofLp (g i.1)) * f (fun j => if hj : j.1 < m then eVec (g j) else v j)) _ (fun _ => rfl)]
  have hsimp : ∑ g : Fin m → Fin m,
      (∏ i : {i : Fin m // i.1 < m}, (v i.1).ofLp (g i.1)) *
        f (fun j => if _ : j.1 < m then eVec (g j) else v j) =
      ∑ g : Fin m → Fin m, (∏ j : Fin m, (v j).ofLp (g j)) * f (eVec ∘ g) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    · exact Fintype.prod_equiv ⟨Subtype.val, fun j => ⟨j, j.2⟩, fun _ => rfl, fun _ => rfl⟩
        _ _ fun _ => rfl
    · congr 1; funext j; simp [j.2]
  rw [hsimp, Matrix.det_apply', Finset.sum_mul]
  have hbij : ∑ π : Equiv.Perm (Fin m),
      ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ i : Fin m, colsMat v (π i) i) * f eVec =
      ∑ g ∈ Finset.univ.filter (fun g : Fin m → Fin m => Function.Injective g),
        (∏ j : Fin m, (v j).ofLp (g j)) * f (eVec ∘ g) := by
    refine Finset.sum_bij (fun (π : Equiv.Perm (Fin m)) _ => (π : Fin m → Fin m))
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective⟩)
      (fun _ _ _ _ h => Equiv.ext (congrFun h))
      (fun g hg => ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp
        (Finset.mem_filter.mp hg).2), Finset.mem_univ _, rfl⟩)
      fun π _ => ?_
    rw [f.map_perm, Units.smul_def, zsmul_eq_mul]; simp only [colsMat, Matrix.of_apply]; ring
  rw [hbij, ← Finset.sum_subset (Finset.filter_subset (fun g : Fin m → Fin m => Function.Injective g) Finset.univ)]
  intro g _ hg
  rw [Finset.mem_filter] at hg
  have hni : ¬ Function.Injective g := fun h => hg ⟨Finset.mem_univ _, h⟩
  simp only [Function.Injective, not_forall] at hni
  rcases hni with ⟨i, j, hij, hne⟩
  rw [f.map_eq_zero_of_eq (eVec ∘ g) (by simp [hij]) hne, mul_zero]

private lemma alt_apply_eq_det_mul {m : ℕ} (η : Euc m [⋀^Fin m]→L[ℝ] ℝ)
    (v : Fin m → Euc m) :
    η v = (colsMat v).det * η eVec :=
  alt_map_det_eVec η.toAlternatingMap v

private lemma alt_comp_eVec {m : ℕ} (η : Euc m [⋀^Fin m]→L[ℝ] ℝ)
    (L : Euc m →L[ℝ] Euc m) :
    (η.compContinuousLinearMap L) eVec = LinearMap.det L.toLinearMap * η eVec := by
  change η (fun j => L (eVec j)) = _
  rw [alt_apply_eq_det_mul, colsMat_comp, colsMat_eVec, Matrix.mul_one, linToMat_det]

private lemma even_of_nondeg_alt2 {m : ℕ} (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : ∀ v : Euc m, v ≠ 0 → ∃ w : Euc m, B ![v, w] ≠ 0) :
    Even m := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => B ![eVec i, eVec j]
  have hskew : Aᵀ = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    exact alt2_skew B (eVec i) (eVec j)
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let v : Euc m := WithLp.toLp 2 c
    have hv_ne : v ≠ 0 := fun hv => hc_ne (by funext i; exact congrArg (fun z : Euc m => z.ofLp i) hv)
    obtain ⟨w, hw⟩ := hB v hv_ne
    apply hw
    have hexp : ∀ j : Fin m, B ![v, eVec j] = 0 := by
      intro j
      have hj := congrFun hmul j
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply] at hj
      have hv_eq : v = ∑ i : Fin m, c i • eVec i := euc_expand v
      have hlin : B ![v, eVec j] = ∑ i : Fin m, c i * B ![eVec i, eVec j] := by
        change (alt2Bilin B).flip (eVec j) v = _
        rw [hv_eq, map_sum]; simp [alt2Bilin]
      rw [hlin]
      have hsum : ∑ i : Fin m, c i * B ![eVec i, eVec j] =
          -(∑ i : Fin m, B ![eVec j, eVec i] * c i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hij : B ![eVec j, eVec i] = -B ![eVec i, eVec j] :=
          congrFun (congrFun hskew i) j
        rw [hij]; ring
      rw [hsum, hj, neg_zero]
    change alt2Bilin B v w = 0
    rw [euc_expand w, map_sum]
    exact Finset.sum_eq_zero fun j _ => by simp [alt2Bilin, hexp j]
  have hdet_eq : A.det = (-1 : ℝ) ^ m * A.det := by
    calc A.det = Aᵀ.det := A.det_transpose.symm
      _ = (-A).det := by rw [hskew]
      _ = (-1 : ℝ) ^ m * A.det := by simp [Matrix.det_neg]
  by_contra hodd
  rw [Nat.not_even_iff_odd.mp hodd |>.neg_one_pow] at hdet_eq
  exact hdet_ne (by linarith)

/-- Symplectic top-power value `Pf_raw(B)(v)` on `2n` vectors. -/
private noncomputable def topWedge {m : ℕ} (n : ℕ) (hm : m = 2 * n)
    (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin m → Euc m) : ℝ :=
  ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) *
    ∏ a : Fin n, B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)]

private lemma topWedge_swap {m n : ℕ} (hm : m = 2 * n)
    (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin m → Euc m) {i j : Fin m} (hij : i ≠ j) :
    topWedge n hm B (v ∘ Equiv.swap i j) = -topWedge n hm B v := by
  unfold topWedge
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun π => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, Units.val_mul, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_mul, Int.cast_one]; ring

private lemma topWedge_comp_eVec {m n : ℕ} (hm : m = 2 * n)
    (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ) (L : Euc m →L[ℝ] Euc m) :
    topWedge n hm (B.compContinuousLinearMap L) eVec =
      LinearMap.det L.toLinearMap * topWedge n hm B eVec := by
  have halt : ∀ (k : Fin m), ∀ (u : Fin m → Euc m),
      (∀ r₁ r₂, r₁ ≠ r₂ → topWedge n hm B (u ∘ Equiv.swap r₁ r₂) = -topWedge n hm B u) →
      True := fun _ _ _ => trivial
  let _ := halt
  let f : AlternatingMap ℝ (Euc m) ℝ (Fin m) :=
    MultilinearMap.alternatization
      { toFun := fun v => (1 / (Nat.factorial m : ℝ)) * topWedge n hm B v
        map_update_add' := fun v i x y => by
          classical
          simp only [topWedge]
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun π _ => ?_
          rw [← mul_add]; congr 1
          by_cases h : ∃ a : Fin n, π ⟨2 * a.1, by omega⟩ = i ∨ π ⟨2 * a.1 + 1, by omega⟩ = i
          · rcases h with ⟨a₀, ha₀⟩
            have hrest : ∀ a : Fin n, a ≠ a₀ →
                B ![Function.update v i (x + y) (π ⟨2 * a.1, by omega⟩),
                    Function.update v i (x + y) (π ⟨2 * a.1 + 1, by omega⟩)] =
                B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] ∧
                B ![Function.update v i x (π ⟨2 * a.1, by omega⟩),
                    Function.update v i x (π ⟨2 * a.1 + 1, by omega⟩)] =
                B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] ∧
                B ![Function.update v i y (π ⟨2 * a.1, by omega⟩),
                    Function.update v i y (π ⟨2 * a.1 + 1, by omega⟩)] =
                B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] := by
              intro a ha
              have h1 : π ⟨2 * a.1, by omega⟩ ≠ i := by
                intro he; apply ha; ext
                rcases ha₀ with h0 | h0
                · have := π.injective (he.trans h0.symm); simp [Fin.ext_iff] at this; omega
                · have := π.injective (he.trans h0.symm); simp [Fin.ext_iff] at this; omega
              have h2 : π ⟨2 * a.1 + 1, by omega⟩ ≠ i := by
                intro he; apply ha; ext
                rcases ha₀ with h0 | h0
                · have := π.injective (he.trans h0.symm); simp [Fin.ext_iff] at this; omega
                · have := π.injective (he.trans h0.symm); simp [Fin.ext_iff] at this; omega
              simp [Function.update_of_ne h1, Function.update_of_ne h2]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
            have hpeq1 : ∏ a ∈ Finset.univ.erase a₀,
                B ![Function.update v i (x + y) (π ⟨2 * a.1, by omega⟩),
                    Function.update v i (x + y) (π ⟨2 * a.1 + 1, by omega⟩)] =
                ∏ a ∈ Finset.univ.erase a₀,
                B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] :=
              Finset.prod_congr rfl fun a ha => (hrest a (Finset.ne_of_mem_erase ha)).1
            have hpeq2 : ∏ a ∈ Finset.univ.erase a₀,
                B ![Function.update v i x (π ⟨2 * a.1, by omega⟩),
                    Function.update v i x (π ⟨2 * a.1 + 1, by omega⟩)] =
                ∏ a ∈ Finset.univ.erase a₀,
                B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] :=
              Finset.prod_congr rfl fun a ha => (hrest a (Finset.ne_of_mem_erase ha)).2.1
            have hpeq3 : ∏ a ∈ Finset.univ.erase a₀,
                B ![Function.update v i y (π ⟨2 * a.1, by omega⟩),
                    Function.update v i y (π ⟨2 * a.1 + 1, by omega⟩)] =
                ∏ a ∈ Finset.univ.erase a₀,
                B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] :=
              Finset.prod_congr rfl fun a ha => (hrest a (Finset.ne_of_mem_erase ha)).2.2
            rw [hpeq1, hpeq2, hpeq3, ← add_mul]; congr 1
            have hneq : π ⟨2 * a₀.1, by omega⟩ ≠ π ⟨2 * a₀.1 + 1, by omega⟩ :=
              fun he => by have := π.injective he; simp [Fin.ext_iff] at this
            rcases ha₀ with h0 | h0
            · have h2 : π ⟨2 * a₀.1 + 1, by omega⟩ ≠ i := fun e => hneq (h0.trans e.symm)
              simp only [h0, Function.update_self, Function.update_of_ne h2]
              exact LinearMap.congr_fun ((alt2Bilin B).map_add x y) _
            · have h1 : π ⟨2 * a₀.1, by omega⟩ ≠ i := fun e => hneq (e.trans h0.symm)
              simp only [h0, Function.update_self, Function.update_of_ne h1]
              exact (alt2Bilin B _).map_add x y
          · obtain ⟨a₀, ha₀⟩ : ∃ a : Fin n,
                π ⟨2 * a.1, by omega⟩ = i ∨ π ⟨2 * a.1 + 1, by omega⟩ = i := by
              obtain ⟨k, hk⟩ := π.surjective i
              refine ⟨⟨k.1 / 2, by omega⟩, ?_⟩
              rcases Nat.even_or_odd' k.1 with ⟨c, hc | hc⟩
              · left; rw [← hk]; congr 1; ext; dsimp; omega
              · right; rw [← hk]; congr 1; ext; dsimp; omega
            exact absurd ⟨a₀, ha₀⟩ h
        map_update_smul' := fun v i r x => by
          classical
          simp only [topWedge, smul_eq_mul]
          rw [← mul_assoc, mul_comm r (1 / _ : ℝ), mul_assoc]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => ?_
          obtain ⟨k, hk⟩ := π.surjective i
          have ha₀_ex : ∃ a : Fin n,
              π ⟨2 * a.1, by omega⟩ = i ∨ π ⟨2 * a.1 + 1, by omega⟩ = i := by
            refine ⟨⟨k.1 / 2, by omega⟩, ?_⟩
            rcases Nat.even_or_odd' k.1 with ⟨c, hc | hc⟩
            · left; rw [← hk]; congr 1; ext; dsimp; omega
            · right; rw [← hk]; congr 1; ext; dsimp; omega
          rcases ha₀_ex with ⟨a₀, ha₀⟩
          have hrest : ∀ a : Fin n, a ≠ a₀ →
              ∀ z, B ![Function.update v i z (π ⟨2 * a.1, by omega⟩),
                       Function.update v i z (π ⟨2 * a.1 + 1, by omega⟩)] =
                   B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] := by
            intro a ha z
            have h1 : π ⟨2 * a.1, by omega⟩ ≠ i := by
              intro he; apply ha; ext
              rcases ha₀ with h0 | h0 <;>
              · have := π.injective (he.trans h0.symm); simp [Fin.ext_iff] at this; omega
            have h2 : π ⟨2 * a.1 + 1, by omega⟩ ≠ i := by
              intro he; apply ha; ext
              rcases ha₀ with h0 | h0 <;>
              · have := π.injective (he.trans h0.symm); simp [Fin.ext_iff] at this; omega
            simp [Function.update_of_ne h1, Function.update_of_ne h2]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
          have hp1 : ∏ a ∈ Finset.univ.erase a₀,
              B ![Function.update v i (r • x) (π ⟨2 * a.1, by omega⟩),
                  Function.update v i (r • x) (π ⟨2 * a.1 + 1, by omega⟩)] =
              ∏ a ∈ Finset.univ.erase a₀,
              B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] :=
            Finset.prod_congr rfl fun a ha => hrest a (Finset.ne_of_mem_erase ha) _
          have hp2 : ∏ a ∈ Finset.univ.erase a₀,
              B ![Function.update v i x (π ⟨2 * a.1, by omega⟩),
                  Function.update v i x (π ⟨2 * a.1 + 1, by omega⟩)] =
              ∏ a ∈ Finset.univ.erase a₀,
              B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] :=
            Finset.prod_congr rfl fun a ha => hrest a (Finset.ne_of_mem_erase ha) _
          rw [hp1, hp2]
          have hfac : B ![Function.update v i (r • x) (π ⟨2 * a₀.1, by omega⟩),
                          Function.update v i (r • x) (π ⟨2 * a₀.1 + 1, by omega⟩)] =
              r * B ![Function.update v i x (π ⟨2 * a₀.1, by omega⟩),
                      Function.update v i x (π ⟨2 * a₀.1 + 1, by omega⟩)] := by
            have hneq : π ⟨2 * a₀.1, by omega⟩ ≠ π ⟨2 * a₀.1 + 1, by omega⟩ :=
              fun he => by have := π.injective he; simp [Fin.ext_iff] at this
            rcases ha₀ with h0 | h0
            · have h2 : π ⟨2 * a₀.1 + 1, by omega⟩ ≠ i := fun e => hneq (h0.trans e.symm)
              simp only [h0, Function.update_self, Function.update_of_ne h2]
              exact LinearMap.congr_fun ((alt2Bilin B).map_smul r x) _
            · have h1 : π ⟨2 * a₀.1, by omega⟩ ≠ i := fun e => hneq (e.trans h0.symm)
              simp only [h0, Function.update_self, Function.update_of_ne h1]
              exact (alt2Bilin B _).map_smul r x
          rw [hfac]; ring }
  have hfeq : ∀ v, f v = topWedge n hm B v := by
    intro v
    simp only [f, MultilinearMap.alternatization_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((1 / (Nat.factorial m : ℝ)) * topWedge n hm B (v ∘ σ)) =
          (1 / (Nat.factorial m : ℝ)) * topWedge n hm B v := by
      intro σ
      unfold topWedge
      let term : Equiv.Perm (Fin m) → ℝ := fun π => (1 / (Nat.factorial m : ℝ)) *
        (((Equiv.Perm.sign π : ℤ) : ℝ) *
          ∏ a : Fin n, B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)])
      have hsc : ∑ π : Equiv.Perm (Fin m), term (σ * π) = ∑ π : Equiv.Perm (Fin m), term π :=
        Equiv.sum_comp (Equiv.mulLeft σ) term
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) hsc
      dsimp only [term]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.sign_mul]
      push_cast; ring
    have hsum : ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℤ) • ((1 / (Nat.factorial m : ℝ)) * topWedge n hm B (v ∘ σ)) =
        ∑ _σ : Equiv.Perm (Fin m), (1 / (Nat.factorial m : ℝ)) * topWedge n hm B v :=
      Finset.sum_congr rfl fun σ _ => by rw [zsmul_eq_mul]; exact hperm σ
    change ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℤ) • ((1 / (Nat.factorial m : ℝ)) * topWedge n hm B (v ∘ σ)) = _
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
      one_mul]
  have hcomp : topWedge n hm (B.compContinuousLinearMap L) eVec = f (fun i => L (eVec i)) := by
    rw [hfeq]; unfold topWedge
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1; refine Finset.prod_congr rfl fun a _ => ?_
    change B (L ∘ ![_, _]) = B ![L _, L _]
    congr 1; funext r; fin_cases r <;> rfl
  rw [hcomp, ← hfeq eVec]
  rw [alt_map_det_eVec f (fun i => L (eVec i)), colsMat_comp, colsMat_eVec, Matrix.mul_one, linToMat_det]

private lemma exists_symplectic_tuple :
    ∀ (n : ℕ) {V : Type} [AddCommGroup V] [Module ℝ V]
      (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      (∀ x, B x x = 0) →
      (∀ x y, B x y = -B y x) →
      (Module.finrank ℝ V = 2 * n) →
      (∀ x : V, x ≠ 0 → ∃ y : V, B x y ≠ 0) →
      ∃ v : Fin (2 * n) → V,
        ∀ i j : Fin (2 * n),
          B (v i) (v j) =
            if i.1 / 2 = j.1 / 2 then
              (if i.1 < j.1 then 1 else if j.1 < i.1 then -1 else 0)
            else 0
  | 0, _, _, _, _, _, _, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | n + 1, V, _, _, B, hdiag, hskew, hdim, hnd => by
    have hfin : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
    have hpos : 0 < Module.finrank ℝ V := by omega
    obtain ⟨p, hp⟩ : ∃ p : V, p ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
      have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := V); omega
    obtain ⟨q₀, hq₀⟩ := hnd p hp
    let q : V := (B p q₀)⁻¹ • q₀
    have hpq : B p q = 1 := by simp [q, inv_mul_cancel₀ hq₀]
    have hqp : B q p = -1 := by rw [hskew, hpq]
    let W : Submodule ℝ V :=
      { carrier := {z | B p z = 0 ∧ B q z = 0}
        add_mem' := fun {a b} ha hb => by simp [ha.1, ha.2, hb.1, hb.2]
        zero_mem' := by simp
        smul_mem' := fun r {a} ha => by simp [ha.1, ha.2] }
    let proj : V →ₗ[ℝ] W :=
      { toFun := fun z => ⟨z - B p z • q + B q z • p, by
          simp [W, hpq, hqp, hdiag p, hdiag q]⟩
        map_add' := fun a b => by ext; simp; module
        map_smul' := fun r a => by ext; simp; module }
    let S : Submodule ℝ V := Submodule.span ℝ {p, q}
    have hSW_disj : Disjoint S W := by
      rw [Submodule.disjoint_def]
      intro z hzS hzW
      rw [Submodule.mem_span_pair] at hzS
      rcases hzS with ⟨a, b, rfl⟩
      have h1 : b = 0 := by have := hzW.1; simp [hdiag p, hpq] at this; exact this
      have h2 : a = 0 := by have := hzW.2; simp [hdiag q, hqp] at this; exact this
      simp [h1, h2]
    have hSW_sup : S ⊔ W = ⊤ := by
      rw [eq_top_iff]; intro z _
      have hw : (proj z : V) ∈ W := (proj z).2
      have hs : B p z • q - B q z • p ∈ S :=
        sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have heq : z = (B p z • q - B q z • p) + (proj z : V) := by simp [proj]
      rw [heq]; exact Submodule.add_mem_sup hs hw
    have hS_dim : Module.finrank ℝ S = 2 := by
      have hli : LinearIndependent ℝ ![p, q] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hsum : c 0 • p + c 1 • q = 0 := by simpa [Fin.sum_univ_two] using hc
        have h1 : c 1 = 0 := by
          have := congrArg (B p) hsum; simp [hdiag p, hpq] at this; exact this
        have h0 : c 0 = 0 := by
          have := congrArg (B q) hsum; simp [hdiag q, hqp] at this; exact this
        fin_cases i <;> assumption
      have hrng : ({p, q} : Set V) = Set.range ![p, q] := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      change Module.finrank ℝ (Submodule.span ℝ ({p, q} : Set V)) = 2
      rw [hrng, finrank_span_eq_card hli, Fintype.card_fin]
    have hW_dim : Module.finrank ℝ W = 2 * n := by
      have htot := Submodule.finrank_sup_add_finrank_inf_eq S W
      rw [hSW_sup, hSW_disj.eq_bot, finrank_top, finrank_bot, add_zero, hS_dim, hdim] at htot
      omega
    let BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (B.comp W.subtype).flip.comp W.subtype |>.flip
    have hBW_nd : ∀ x : W, x ≠ 0 → ∃ y : W, BW x y ≠ 0 := by
      intro x hx
      have hxV : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
      obtain ⟨y, hy⟩ := hnd x hxV
      refine ⟨proj y, ?_⟩
      have hxp : B x p = 0 := by rw [hskew, x.2.1, neg_zero]
      have hxq : B x q = 0 := by rw [hskew, x.2.2, neg_zero]
      simpa [BW, proj, hxp, hxq] using hy
    obtain ⟨u, hu⟩ := exists_symplectic_tuple n BW (fun x => hdiag x) (fun x y => hskew x y)
      hW_dim hBW_nd
    refine ⟨fun i =>
      if h0 : i.1 = 0 then p
      else if h1 : i.1 = 1 then q
      else (u ⟨i.1 - 2, by omega⟩ : V), ?_⟩
    intro i j
    by_cases hi0 : i.1 = 0 <;> by_cases hi1 : i.1 = 1 <;>
    by_cases hj0 : j.1 = 0 <;> by_cases hj1 : j.1 = 1
    all_goals try omega
    all_goals simp only [hi0, hi1, hj0, hj1, ↓reduceDIte]
    · simp [hdiag p]
    · simp [hpq]
    · rw [if_neg (by omega)]; exact (u ⟨j.1 - 2, by omega⟩).2.1
    · simp [hqp]
    · simp [hdiag q]
    · rw [if_neg (by omega)]; exact (u ⟨j.1 - 2, by omega⟩).2.2
    · rw [if_neg (by omega), hskew _ p, neg_eq_zero]; exact (u ⟨i.1 - 2, by omega⟩).2.1
    · rw [dif_neg (by omega), hskew _ q, if_neg (by omega), neg_eq_zero]
      exact (u ⟨i.1 - 2, by omega⟩).2.2
    · refine Eq.trans (hu ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩) ?_
      have hd : (i.1 - 2) / 2 = (j.1 - 2) / 2 ↔ i.1 / 2 = j.1 / 2 := by omega
      have hl1 : i.1 - 2 < j.1 - 2 ↔ i.1 < j.1 := by omega
      have hl2 : j.1 - 2 < i.1 - 2 ↔ j.1 < i.1 := by omega
      by_cases h : i.1 / 2 = j.1 / 2 <;> simp [hd, hl1, hl2, h]

private lemma topWedge_eVec_ne_zero {m n : ℕ} (hm : m = 2 * n)
    (B : Euc m [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : ∀ v : Euc m, v ≠ 0 → ∃ w : Euc m, B ![v, w] ≠ 0) :
    topWedge n hm B eVec ≠ 0 := by
  let BL : Euc m →ₗ[ℝ] Euc m →ₗ[ℝ] ℝ := alt2Bilin B
  have hdiag : ∀ x, BL x x = 0 := fun x =>
    B.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl Fin.zero_ne_one
  have hskew : ∀ x y, BL x y = -BL y x := fun x y => alt2_skew B y x
  have hdim : Module.finrank ℝ (Euc m) = 2 * n := by simp [Euc, hm]
  obtain ⟨v0, hv0⟩ := exists_symplectic_tuple n (V := Euc m) BL hdiag hskew hdim (fun x hx => hB x hx)
  let v : Fin m → Euc m := fun i => v0 (i.cast hm)
  let Llin : Euc m →ₗ[ℝ] Euc m := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ v
  let L : Euc m →L[ℝ] Euc m := Llin.toContinuousLinearMap
  have hLv : ∀ i : Fin m, L (eVec i) = v i := by
    intro i
    have hb : (EuclideanSpace.basisFun (Fin m) ℝ).toBasis i = eVec i := by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; rfl
    change Llin (eVec i) = v i; rw [← hb]
    exact Module.Basis.constr_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis ℝ v i
  suffices hpos : 0 < topWedge n hm (B.compContinuousLinearMap L) eVec by
    rw [topWedge_comp_eVec] at hpos
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hterm : ∀ π : Equiv.Perm (Fin m),
      0 ≤ ((Equiv.Perm.sign π : ℤ) : ℝ) *
        ∏ a : Fin n, B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] := by
    intro π
    by_cases hall : ∀ a : Fin n, (π ⟨2 * a.1, by omega⟩).1 / 2 = (π ⟨2 * a.1 + 1, by omega⟩).1 / 2
    · let τ : Fin n → Fin n := fun a => ⟨(π ⟨2 * a.1, by omega⟩).1 / 2, by omega⟩
      have hτ_inj : Function.Injective τ := by
        intro a₁ a₂ he
        have hev : (π ⟨2 * a₁.1, by omega⟩).1 / 2 = (π ⟨2 * a₂.1, by omega⟩).1 / 2 :=
          congrArg Fin.val he
        let p1 := π ⟨2 * a₁.1, by omega⟩
        let q1 := π ⟨2 * a₁.1 + 1, by omega⟩
        let p2 := π ⟨2 * a₂.1, by omega⟩
        have hpq1 : p1 ≠ q1 := fun e => by have := π.injective e; simp [Fin.ext_iff] at this
        have h12 : p1.1 / 2 = q1.1 / 2 := hall a₁
        have hor : p2 = p1 ∨ p2 = q1 := by
          have : p2.1 = p1.1 ∨ p2.1 = q1.1 := by have : p1.1 ≠ q1.1 := Fin.val_ne_of_ne hpq1; omega
          rcases this with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        rcases hor with h | h
        · have := π.injective h; simp [Fin.ext_iff] at this; exact Fin.ext this.symm
        · have := π.injective h; simp [Fin.ext_iff] at this; omega
      let τe : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
      let flip : Fin n → Bool := fun a => decide ((π ⟨2 * a.1 + 1, by omega⟩).1 < (π ⟨2 * a.1, by omega⟩).1)
      have hval : ∏ a : Fin n, B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] =
          ∏ a : Fin n, (if flip a then (-1 : ℝ) else 1) := by
        refine Finset.prod_congr rfl fun a _ => ?_
        have h := hv0 (π ⟨2 * a.1, by omega⟩ |>.cast hm) (π ⟨2 * a.1 + 1, by omega⟩ |>.cast hm)
        change B ![v _, v _] = _ at h
        rw [h]; simp only [Fin.val_cast]; rw [if_pos (hall a)]
        have hne : (π ⟨2 * a.1, by omega⟩).1 ≠ (π ⟨2 * a.1 + 1, by omega⟩).1 := fun e => by
          have := π.injective (Fin.ext e); simp [Fin.ext_iff] at this
        by_cases hlt : (π ⟨2 * a.1 + 1, by omega⟩).1 < (π ⟨2 * a.1, by omega⟩).1
        · have h1 : ¬(π ⟨2 * a.1, by omega⟩).1 < (π ⟨2 * a.1 + 1, by omega⟩).1 := by omega
          have hf1 : flip a = true := decide_eq_true hlt
          rw [if_neg h1, if_pos hlt, hf1]; rfl
        · have h1 : (π ⟨2 * a.1, by omega⟩).1 < (π ⟨2 * a.1 + 1, by omega⟩).1 := by omega
          have hf1 : flip a = false := decide_eq_false hlt
          rw [if_pos h1, hf1]; simp
      -- Factor π = blockPerm τe * flipPerm flip; sign(blockPerm τe) = 1, sign(flipPerm flip) = ∏ (-1)^flip
      let blockPerm : Equiv.Perm (Fin m) :=
        { toFun := fun i => ⟨2 * (τe ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
            have := (τe ⟨i.1 / 2, by omega⟩).2; omega⟩
          invFun := fun i => ⟨2 * (τe.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
            have := (τe.symm ⟨i.1 / 2, by omega⟩).2; omega⟩
          left_inv := fun i => by
            ext; dsimp
            have hd : (2 * (τe ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                (τe ⟨i.1 / 2, by omega⟩).1 := by omega
            have hr : (2 * (τe ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
            simp only [hd, Fin.eta, Equiv.symm_apply_apply, hr]; omega
          right_inv := fun i => by
            ext; dsimp
            have hd : (2 * (τe.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                (τe.symm ⟨i.1 / 2, by omega⟩).1 := by omega
            have hr : (2 * (τe.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
            simp only [hd, Fin.eta, Equiv.apply_symm_apply, hr]; omega }
      have hblock_sign : Equiv.Perm.sign blockPerm = 1 := by
        have hgen : ∀ σ : Equiv.Perm (Fin n),
            Equiv.Perm.sign
              ({ toFun := fun i : Fin m => ⟨2 * (σ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
                   have := (σ ⟨i.1 / 2, by omega⟩).2; omega⟩
                 invFun := fun i : Fin m => ⟨2 * (σ.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
                   have := (σ.symm ⟨i.1 / 2, by omega⟩).2; omega⟩
                 left_inv := fun i => by
                   ext; dsimp
                   have hd : (2 * (σ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                       (σ ⟨i.1 / 2, by omega⟩).1 := by omega
                   simp only [hd, Fin.eta, Equiv.symm_apply_apply]; omega
                 right_inv := fun i => by
                   ext; dsimp
                   have hd : (2 * (σ.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                       (σ.symm ⟨i.1 / 2, by omega⟩).1 := by omega
                   simp only [hd, Fin.eta, Equiv.apply_symm_apply]; omega } : Equiv.Perm (Fin m)) = 1 := by
          let liftHom : Equiv.Perm (Fin n) →* Equiv.Perm (Fin m) :=
            { toFun := fun σ =>
                { toFun := fun i => ⟨2 * (σ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
                    have := (σ ⟨i.1 / 2, by omega⟩).2; omega⟩
                  invFun := fun i => ⟨2 * (σ.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
                    have := (σ.symm ⟨i.1 / 2, by omega⟩).2; omega⟩
                  left_inv := fun i => by
                    ext; dsimp
                    have hd : (2 * (σ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                        (σ ⟨i.1 / 2, by omega⟩).1 := by omega
                    simp only [hd, Fin.eta, Equiv.symm_apply_apply]; omega
                  right_inv := fun i => by
                    ext; dsimp
                    have hd : (2 * (σ.symm ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                        (σ.symm ⟨i.1 / 2, by omega⟩).1 := by omega
                    simp only [hd, Fin.eta, Equiv.apply_symm_apply]; omega }
              map_one' := by
                ext i
                change 2 * (i.1 / 2) + i.1 % 2 = i.1; omega
              map_mul' := fun σ₁ σ₂ => by
                ext i
                have hd : (2 * (σ₂ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2 =
                    (σ₂ ⟨i.1 / 2, by omega⟩).1 := by omega
                have hr : (2 * (σ₂ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2 = i.1 % 2 := by omega
                change 2 * (σ₁ (σ₂ ⟨i.1 / 2, by omega⟩)).1 + i.1 % 2 =
                  2 * (σ₁ ⟨(2 * (σ₂ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) / 2, _⟩).1 +
                    (2 * (σ₂ ⟨i.1 / 2, by omega⟩).1 + i.1 % 2) % 2
                simp only [hd, Fin.eta, hr] }
          intro σ
          change Equiv.Perm.sign (liftHom σ) = 1
          refine Equiv.Perm.swap_induction_on σ ?_ fun ρ a b hab ih => ?_
          · simp
          · rw [map_mul, Equiv.Perm.sign_mul, ih, mul_one]
            have hsw : liftHom (Equiv.swap a b) =
                Equiv.swap ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩ *
                  Equiv.swap ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩ := by
              ext i
              have ha_bound := a.2; have hb_bound := b.2; have hi_bound := i.2
              let a0 : Fin m := ⟨2 * a.1, by omega⟩
              let b0 : Fin m := ⟨2 * b.1, by omega⟩
              let a1 : Fin m := ⟨2 * a.1 + 1, by omega⟩
              let b1 : Fin m := ⟨2 * b.1 + 1, by omega⟩
              change 2 * ((Equiv.swap a b) ⟨i.1 / 2, by omega⟩).1 + i.1 % 2 =
                (Equiv.swap a0 b0 (Equiv.swap a1 b1 i)).1
              have ha0a1 : a0 ≠ a1 := fun e => by have := congrArg Fin.val e; dsimp [a0, a1] at this; omega
              have ha0b1 : a0 ≠ b1 := fun e => by have := congrArg Fin.val e; dsimp [a0, b1] at this; omega
              have hb0a1 : b0 ≠ a1 := fun e => by have := congrArg Fin.val e; dsimp [b0, a1] at this; omega
              have hb0b1 : b0 ≠ b1 := fun e => by have := congrArg Fin.val e; dsimp [b0, b1] at this; omega
              by_cases hia : i.1 / 2 = a.1
              · rw [show (⟨i.1 / 2, by omega⟩ : Fin n) = a from Fin.ext hia, Equiv.swap_apply_left]
                rcases Nat.mod_two_eq_zero_or_one i.1 with hr | hr
                · rw [hr, show i = a0 from Fin.ext (by dsimp [a0]; omega),
                    Equiv.swap_apply_of_ne_of_ne ha0a1 ha0b1, Equiv.swap_apply_left]; simp [b0]
                · rw [hr, show i = a1 from Fin.ext (by dsimp [a1]; omega), Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne ha0b1.symm hb0b1.symm]
              · by_cases hib : i.1 / 2 = b.1
                · rw [show (⟨i.1 / 2, by omega⟩ : Fin n) = b from Fin.ext hib, Equiv.swap_apply_right]
                  rcases Nat.mod_two_eq_zero_or_one i.1 with hr | hr
                  · rw [hr, show i = b0 from Fin.ext (by dsimp [b0]; omega),
                      Equiv.swap_apply_of_ne_of_ne hb0a1 hb0b1, Equiv.swap_apply_right]; simp [a0]
                  · rw [hr, show i = b1 from Fin.ext (by dsimp [b1]; omega), Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne ha0a1.symm hb0a1.symm]
                · have hi1 : Equiv.swap a1 b1 i = i := Equiv.swap_apply_of_ne_of_ne
                    (fun e => hia (by have := congrArg Fin.val e; dsimp [a1] at this; omega))
                    (fun e => hib (by have := congrArg Fin.val e; dsimp [b1] at this; omega))
                  have hi0 : Equiv.swap a0 b0 i = i := Equiv.swap_apply_of_ne_of_ne
                    (fun e => hia (by have := congrArg Fin.val e; dsimp [a0] at this; omega))
                    (fun e => hib (by have := congrArg Fin.val e; dsimp [b0] at this; omega))
                  have hq : Equiv.swap a b ⟨i.1 / 2, by omega⟩ = ⟨i.1 / 2, by omega⟩ :=
                    Equiv.swap_apply_of_ne_of_ne (fun e => hia (congrArg Fin.val e))
                      (fun e => hib (congrArg Fin.val e))
                  rw [hq, hi1, hi0]; change 2 * (i.1 / 2) + i.1 % 2 = i.1; omega
            rw [hsw, Equiv.Perm.sign_mul,
              Equiv.Perm.sign_swap (fun e => hab (Fin.ext (by simp [Fin.ext_iff] at e; omega))),
              Equiv.Perm.sign_swap (fun e => hab (Fin.ext (by simp [Fin.ext_iff] at e; omega)))]
            exact Int.units_mul_self (-1)
        exact hgen τe
      let flipElem (a : Fin n) : Equiv.Perm (Fin m) :=
        if flip a then Equiv.swap ⟨2 * a.1, by omega⟩ ⟨2 * a.1 + 1, by omega⟩ else 1
      let flipPerm : Equiv.Perm (Fin m) := (List.finRange n).map flipElem |>.prod
      have hflip_apply : ∀ a : Fin n,
          flipPerm ⟨2 * a.1, by omega⟩ =
            (if flip a then ⟨2 * a.1 + 1, by omega⟩ else ⟨2 * a.1, by omega⟩) ∧
          flipPerm ⟨2 * a.1 + 1, by omega⟩ =
            (if flip a then ⟨2 * a.1, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩) := by
        intro a
        have hgo : ∀ (xs : List (Fin n)), a ∉ xs →
            ((xs.map flipElem).prod ⟨2 * a.1, by omega⟩ = ⟨2 * a.1, by omega⟩ ∧
             (xs.map flipElem).prod ⟨2 * a.1 + 1, by omega⟩ = ⟨2 * a.1 + 1, by omega⟩) := by
          intro xs; induction xs with
          | nil => simp
          | cons b bs ih =>
            intro hna
            have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne (List.ne_of_not_mem_cons hna)
            obtain ⟨i1, i2⟩ := ih (List.not_mem_of_not_mem_cons hna)
            simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply, i1, i2,
              flipElem]
            by_cases hb : flip b <;> simp [hb]
            constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;>
              (intro e; simp [Fin.ext_iff] at e; omega)
        have hall_go : ∀ (xs : List (Fin n)), xs.Nodup → a ∈ xs →
            ((xs.map flipElem).prod ⟨2 * a.1, by omega⟩ =
              (if flip a then ⟨2 * a.1 + 1, by omega⟩ else ⟨2 * a.1, by omega⟩) ∧
             (xs.map flipElem).prod ⟨2 * a.1 + 1, by omega⟩ =
              (if flip a then ⟨2 * a.1, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩)) := by
          intro xs; induction xs with
          | nil => simp
          | cons b bs ih =>
            intro hnd hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · obtain ⟨i1, i2⟩ := hgo bs (List.nodup_cons.mp hnd).1
              simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
                i1, i2, flipElem]
              by_cases ha : flip a <;> simp [ha]
            · have hne : a.1 ≠ b.1 :=
                Fin.val_ne_of_ne fun e => (List.nodup_cons.mp hnd).1 (e ▸ hmem')
              obtain ⟨i1, i2⟩ := ih (List.nodup_cons.mp hnd).2 hmem'
              simp only [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply,
                i1, i2, flipElem]
              by_cases hb : flip b <;> by_cases ha : flip a <;> simp [hb, ha]
              all_goals constructor <;> apply Equiv.swap_apply_of_ne_of_ne <;>
                (intro e; simp [Fin.ext_iff] at e; omega)
        exact hall_go (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a)
      have hpi_eq : π = blockPerm * flipPerm := by
        ext i
        let a : Fin n := ⟨i.1 / 2, by omega⟩
        have h0 := hall a
        have hne : (π ⟨2 * a.1, by omega⟩).1 ≠ (π ⟨2 * a.1 + 1, by omega⟩).1 := fun e => by
          have := π.injective (Fin.ext e); simp [Fin.ext_iff] at this
        have hτa : (τe a).1 = (π ⟨2 * a.1, by omega⟩).1 / 2 := rfl
        obtain ⟨f0, f1⟩ := hflip_apply a
        rcases Nat.mod_two_eq_zero_or_one i.1 with hr | hr
        · have hi : i = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          rw [hi, Equiv.Perm.coe_mul, Function.comp_apply, f0]
          by_cases hf : flip a
          · have hlt : (π ⟨2 * a.1 + 1, by omega⟩).1 < (π ⟨2 * a.1, by omega⟩).1 :=
              of_decide_eq_true hf
            simp only [hf, ↓reduceIte, blockPerm, Equiv.coe_fn_mk]
            have hd : (2 * a.1 + 1) / 2 = a.1 := by omega
            have hm2 : (2 * a.1 + 1) % 2 = 1 := by omega
            simp only [hd, show (⟨a.1, _⟩ : Fin n) = a from rfl, hτa, hm2]; omega
          · have hlt : ¬(π ⟨2 * a.1 + 1, by omega⟩).1 < (π ⟨2 * a.1, by omega⟩).1 :=
              of_decide_eq_false (Bool.eq_false_iff.mpr hf)
            simp only [hf, Bool.false_eq_true, ↓reduceIte, blockPerm, Equiv.coe_fn_mk]
            have hd : (2 * a.1) / 2 = a.1 := by omega
            have hm2 : (2 * a.1) % 2 = 0 := by omega
            simp only [hd, show (⟨a.1, _⟩ : Fin n) = a from rfl, hτa, hm2]; omega
        · have hi : i = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
          rw [hi, Equiv.Perm.coe_mul, Function.comp_apply, f1]
          by_cases hf : flip a
          · have hlt : (π ⟨2 * a.1 + 1, by omega⟩).1 < (π ⟨2 * a.1, by omega⟩).1 :=
              of_decide_eq_true hf
            simp only [hf, ↓reduceIte, blockPerm, Equiv.coe_fn_mk]
            have hd : (2 * a.1) / 2 = a.1 := by omega
            have hm2 : (2 * a.1) % 2 = 0 := by omega
            simp only [hd, show (⟨a.1, _⟩ : Fin n) = a from rfl, hτa, hm2]; omega
          · have hlt : ¬(π ⟨2 * a.1 + 1, by omega⟩).1 < (π ⟨2 * a.1, by omega⟩).1 :=
              of_decide_eq_false (Bool.eq_false_iff.mpr hf)
            simp only [hf, Bool.false_eq_true, ↓reduceIte, blockPerm, Equiv.coe_fn_mk]
            have hd : (2 * a.1 + 1) / 2 = a.1 := by omega
            have hm2 : (2 * a.1 + 1) % 2 = 1 := by omega
            simp only [hd, show (⟨a.1, _⟩ : Fin n) = a from rfl, hτa, hm2]; omega
      have hflip_sign : ((Equiv.Perm.sign flipPerm : ℤ) : ℝ) =
          ∏ a : Fin n, (if flip a then (-1 : ℝ) else 1) := by
        have hls : ∀ xs : List (Fin n),
            ((Equiv.Perm.sign (xs.map flipElem).prod : ℤ) : ℝ) =
              (xs.map fun a => if flip a then (-1 : ℝ) else 1).prod := by
          intro xs; induction xs with
          | nil => simp
          | cons b bs ih =>
            simp only [List.map_cons, List.prod_cons, Equiv.Perm.sign_mul, Units.val_mul,
              Int.cast_mul, ih, flipElem]
            congr 1
            by_cases hb : flip b
            · have hbne : (⟨2 * b.1, by omega⟩ : Fin m) ≠ ⟨2 * b.1 + 1, by omega⟩ := by
                intro e; simp [Fin.ext_iff] at e
              simp [hb, Equiv.Perm.sign_swap hbne]
            · simp [hb]
        rw [hls (List.finRange n), Fin.prod_univ_def]
      rw [hval, hpi_eq, Equiv.Perm.sign_mul, hblock_sign, one_mul, hflip_sign]
      exact mul_self_nonneg _
    · push Not at hall
      rcases hall with ⟨a, ha⟩
      have h0 : B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] = 0 := by
        have h := hv0 (π ⟨2 * a.1, by omega⟩ |>.cast hm) (π ⟨2 * a.1 + 1, by omega⟩ |>.cast hm)
        change B ![v _, v _] = _ at h
        rw [h]; simp only [Fin.val_cast]; rw [if_neg ha]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) h0, mul_zero]
  have hone : (0 : ℝ) < ((Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) : ℤ) : ℝ) *
      ∏ a : Fin n, B ![v ((1 : Equiv.Perm (Fin m)) ⟨2 * a.1, by omega⟩),
                       v ((1 : Equiv.Perm (Fin m)) ⟨2 * a.1 + 1, by omega⟩)] := by
    have hp : ∀ a : Fin n, B ![v ⟨2 * a.1, by omega⟩, v ⟨2 * a.1 + 1, by omega⟩] = 1 := by
      intro a
      have h := hv0 ⟨2 * a.1, by omega⟩ ⟨2 * a.1 + 1, by omega⟩
      change B ![v ⟨2 * a.1, by omega⟩, v ⟨2 * a.1 + 1, by omega⟩] = _ at h
      rw [h]; dsimp only; rw [if_pos (by omega), if_pos (Nat.lt_succ_self _)]
    simp [hp]
  unfold topWedge
  have hconv : ∀ π : Equiv.Perm (Fin m),
      ∏ a : Fin n, (B.compContinuousLinearMap L)
        ![eVec (π ⟨2 * a.1, by omega⟩), eVec (π ⟨2 * a.1 + 1, by omega⟩)] =
      ∏ a : Fin n, B ![v (π ⟨2 * a.1, by omega⟩), v (π ⟨2 * a.1 + 1, by omega⟩)] := by
    intro π; refine Finset.prod_congr rfl fun a _ => ?_
    change B (L ∘ ![_, _]) = _
    congr 1; funext r; fin_cases r <;> simp [hLv]
  simp_rw [hconv]
  exact Finset.sum_pos' (fun π _ => hterm π) ⟨1, Finset.mem_univ 1, hone⟩

-- Section 2: Divergence of a compactly supported `C^∞` form on `ℝ^{d+1}`

private lemma integral_extDeriv_compactSupport {d : ℕ}
    (η : Euc (d + 1) → Euc (d + 1) [⋀^Fin d]→L[ℝ] ℝ)
    (hη : ContDiff ℝ ∞ η) (hsupp : HasCompactSupport η) :
    ∫ u : Euc (d + 1), extDeriv η u eVec = 0 := by

  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ u : Euc (d + 1), R ≤ ‖u‖ → η u = 0 := by
    obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_ball (0 : Euc (d + 1))
    refine ⟨max R 1, by positivity, fun u hu => ?_⟩
    by_contra hne
    have hmem : u ∈ Metric.ball (0 : Euc (d + 1)) R :=
      hR (subset_tsupport η hne)
    simp only [Metric.mem_ball, dist_zero_right] at hmem
    linarith [le_max_left R 1]
  let φ : (Fin (d + 1) → ℝ) →L[ℝ] Euc (d + 1) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap
  let f : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x i =>
    (-1 : ℝ) ^ i.1 * η (φ x) (i.removeNth eVec)
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [contDiff_pi]; intro i
    refine contDiff_const.mul ?_
    have hev : ContDiff ℝ ∞ (fun A : Euc (d + 1) [⋀^Fin d]→L[ℝ] ℝ => A (i.removeNth eVec)) :=
      (ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ (i.removeNth eVec)).contDiff
    exact hev.comp (hη.comp φ.contDiff)
  let B : ℝ := R + 1
  have hB_pos : 0 < B := by positivity
  let a : Fin (d + 1) → ℝ := fun _ => -B
  let b : Fin (d + 1) → ℝ := fun _ => B
  have hf_zero : ∀ x : Fin (d + 1) → ℝ, R ≤ ‖φ x‖ → f x = 0 := by
    intro x hx; funext i; simp [f, hR (φ x) hx]
  have hnorm_ge : ∀ (x : Fin (d + 1) → ℝ) (i : Fin (d + 1)), |x i| ≤ ‖φ x‖ := by
    intro x i
    simpa [φ] using PiLp.norm_apply_le (φ x) i
  have hdiv_eq : ∀ x : Fin (d + 1) → ℝ,
      ∑ i : Fin (d + 1), fderiv ℝ f x (Pi.single i 1) i = extDeriv η (φ x) eVec := by
    intro x
    rw [extDeriv_apply (hη.differentiable (by simp) (φ x)) eVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfi : fderiv ℝ (fun z => f z i) x =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).comp (fderiv ℝ f x) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).hasFDerivAt.comp x
        (hf_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    have h1 : fderiv ℝ f x (Pi.single i 1) i = fderiv ℝ (fun z => f z i) x (Pi.single i 1) := by
      rw [hfi]; rfl
    rw [h1]
    have hg : DifferentiableAt ℝ (fun u => η u (i.removeNth eVec)) (φ x) := by
      have hev := (ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ
        (i.removeNth eVec)).differentiableAt (x := η (φ x))
      exact hev.comp (φ x) (hη.differentiable (by simp) (φ x))
    have h2 : fderiv ℝ (fun z => f z i) x (Pi.single i 1) =
        (-1 : ℝ) ^ i.1 * fderiv ℝ (fun u => η u (i.removeNth eVec)) (φ x) (φ (Pi.single i 1)) := by
      have hc : HasFDerivAt (fun z => (-1 : ℝ) ^ i.1 * η (φ z) (i.removeNth eVec))
          ((-1 : ℝ) ^ i.1 • (fderiv ℝ (fun u => η u (i.removeNth eVec)) (φ x)).comp φ) x :=
        (hg.hasFDerivAt.comp x φ.hasFDerivAt).const_mul ((-1 : ℝ) ^ i.1)
      simpa [f, smul_eq_mul] using congrArg (fun L => L (Pi.single i 1)) hc.fderiv
    have hφs : φ (Pi.single i 1) = eVec i := by
      ext j; simp [φ, eVec]
    rw [h2, hφs, zsmul_eq_mul]; simp
  have hmp2 : MeasurePreserving (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → Euc (d + 1)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (d + 1))
  have hint_eq : ∫ u : Euc (d + 1), extDeriv η u eVec =
      ∫ x : Fin (d + 1) → ℝ, ∑ i : Fin (d + 1), fderiv ℝ f x (Pi.single i 1) i := by
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → Euc (d + 1)) :=
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hmp2.integral_comp hemb (fun u => extDeriv η u eVec)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hdiv_eq x).symm)
  rw [hint_eq]
  have hsupp_box : ∀ x : Fin (d + 1) → ℝ, x ∉ Set.Icc a b →
      (∑ i : Fin (d + 1), fderiv ℝ f x (Pi.single i 1) i) = 0 := by
    intro x hx
    rw [hdiv_eq]
    have hbig : B < ‖φ x‖ ∨ B ≤ ‖φ x‖ := by
      simp only [Set.mem_Icc, Pi.le_def, not_and_or, not_forall, not_le, a, b] at hx
      right
      rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact le_trans (by linarith [abs_neg (x i), le_abs_self (-x i)]) (hnorm_ge x i)
      · exact le_trans (le_trans (le_of_lt hi) (le_abs_self (x i))) (hnorm_ge x i)
    have hB_le : R < ‖φ x‖ := by rcases hbig with h | h <;> linarith
    have hev : η =ᶠ[𝓝 (φ x)] 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hB_le] with u hu
      exact hR u (le_of_lt hu)
    rw [hev.extDeriv_eq]
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hrestr : (∫ x : Fin (d + 1) → ℝ, ∑ i : Fin (d + 1), fderiv ℝ f x (Pi.single i 1) i) =
      ∫ x in Set.Icc a b, ∑ i : Fin (d + 1), fderiv ℝ f x (Pi.single i 1) i := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_box
  rw [hrestr]
  have hcont_div : Continuous (fun x => ∑ i : Fin (d + 1), fderiv ℝ f x (Pi.single i 1) i) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hd : Continuous (fderiv ℝ f) := hf_smooth.continuous_fderiv (by simp)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ _ (Pi.single i 1)).continuous.comp hd)
  rw [integral_divergence_of_hasFDerivAt_off_countable a b (fun _ => by dsimp [a, b]; linarith)
    f (fderiv ℝ f) ∅ countable_empty hf_smooth.continuous.continuousOn
    (fun x _ => (hf_smooth.differentiable (by simp) x).hasFDerivAt)
    (hcont_div.continuousOn.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfront : ∀ y : Fin d → ℝ, f (i.insertNth (b i) y) i = 0 := fun y => by
    have : R ≤ ‖φ (i.insertNth (b i) y)‖ := by
      have := hnorm_ge (i.insertNth (b i) y) i
      simp only [Fin.insertNth_apply_same, b, abs_of_pos hB_pos] at this; linarith
    exact congrFun (hf_zero _ this) i
  have hback : ∀ y : Fin d → ℝ, f (i.insertNth (a i) y) i = 0 := fun y => by
    have : R ≤ ‖φ (i.insertNth (a i) y)‖ := by
      have := hnorm_ge (i.insertNth (a i) y) i
      simp only [Fin.insertNth_apply_same, a, abs_neg, abs_of_pos hB_pos] at this; linarith
    exact congrFun (hf_zero _ this) i
  simp [hfront, hback]

-- Section 3: Chart transitions, exterior derivative, pullback, and Riemannian volume

private lemma contMDiffOn_atlas_helper {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {x : M} (hx : x ∈ e.source) : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e x :=
  (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
    (e.open_source.mem_nhds hx)

private lemma contMDiffOn_atlas_symm_helper {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {u : Euc m} (hu : u ∈ e.target) : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e.symm u :=
  (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
    (e.open_target.mem_nhds hu)

private lemma chart_change_mfderiv {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)} (he₁ : e₁ ∈ atlas (Euc m) M)
    (he₂ : e₂ ∈ atlas (Euc m) M) {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    mfderiv (𝓡 m) (𝓡 m) e₂.symm (e₂ x) =
      (mfderiv (𝓡 m) (𝓡 m) e₁.symm (e₁ x)).comp
        (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) := by
  have heq : e₂.symm =ᶠ[𝓝 (e₂ x)] e₁.symm ∘ (e₁ ∘ e₂.symm) := by
    have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
    have hmem : e₂ x ∈ e₂.target ∩ e₂.symm ⁻¹' e₁.source :=
      ⟨e₂.map_source hx₂, by simpa [e₂.left_inv hx₂] using hx₁⟩
    filter_upwards [hopen.mem_nhds hmem] with w hw
    simp [Function.comp_apply, e₁.left_inv hw.2]
  have hd_tau : MDifferentiableAt (𝓡 m) (𝓡 m) (e₁ ∘ e₂.symm) (e₂ x) :=
    (mdifferentiableAt_atlas he₁ (by simpa [e₂.left_inv hx₂] using hx₁)).comp (e₂ x)
      (mdifferentiableAt_atlas_symm he₂ (e₂.map_source hx₂))
  have hd_e1 : MDifferentiableAt (𝓡 m) (𝓡 m) e₁.symm ((e₁ ∘ e₂.symm) (e₂ x)) := by
    simp only [Function.comp_apply, e₂.left_inv hx₂]
    exact mdifferentiableAt_atlas_symm he₁ (e₁.map_source hx₁)
  rw [heq.mfderiv_eq, mfderiv_comp (e₂ x) hd_e1 hd_tau]
  have h1 : (e₁ ∘ e₂.symm) (e₂ x) = e₁ x := by simp [e₂.left_inv hx₂]
  have h2 : mfderiv (𝓡 m) (𝓡 m) (e₁ ∘ e₂.symm) (e₂ x) = fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x) :=
    mfderiv_eq_fderiv
  rw [h1, h2]; rfl

private lemma chart_mfderiv_left_inv {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {x : M} (hx : x ∈ e.source) :
    (mfderiv (𝓡 m) (𝓡 m) e x).comp (mfderiv (𝓡 m) (𝓡 m) e.symm (e x)) =
      ContinuousLinearMap.id ℝ (Euc m) ∧
    (mfderiv (𝓡 m) (𝓡 m) e.symm (e x)).comp (mfderiv (𝓡 m) (𝓡 m) e x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 m) x) := by
  constructor
  · have heq : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu
      exact e.right_inv hu
    have hd1 : MDifferentiableAt (𝓡 m) (𝓡 m) e.symm (e x) :=
      mdifferentiableAt_atlas_symm he (e.map_source hx)
    have hd2 : MDifferentiableAt (𝓡 m) (𝓡 m) e (e.symm (e x)) := by
      rw [e.left_inv hx]; exact mdifferentiableAt_atlas he hx
    have h1 : mfderiv (𝓡 m) (𝓡 m) (e ∘ e.symm) (e x) =
        (mfderiv (𝓡 m) (𝓡 m) e (e.symm (e x))).comp (mfderiv (𝓡 m) (𝓡 m) e.symm (e x)) :=
      mfderiv_comp (e x) hd2 hd1
    rw [heq.mfderiv_eq, mfderiv_id] at h1
    have he1 : e.symm (e x) = x := e.left_inv hx
    rw [he1] at h1; exact h1.symm
  · have heq : e.symm ∘ e =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact e.left_inv hy
    have h1 := mfderiv_comp (I := 𝓡 m) (I' := 𝓡 m) (I'' := 𝓡 m) x
      (mdifferentiableAt_atlas_symm he (e.map_source hx))
      (mdifferentiableAt_atlas he hx)
    rw [← h1, heq.mfderiv_eq, mfderiv_id]

private lemma transition_contDiffOn {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)} (he₁ : e₁ ∈ atlas (Euc m) M)
    (he₂ : e₂ ∈ atlas (Euc m) M) :
    ContDiffOn ℝ ∞ (e₁ ∘ e₂.symm) (e₂.target ∩ e₂.symm ⁻¹' e₁.source) := by
  intro u hu
  have hc1 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e₂.symm u :=
    contMDiffOn_atlas_symm_helper he₂ hu.1
  have hc2 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ e₁ (e₂.symm u) :=
    contMDiffOn_atlas_helper he₁ hu.2
  exact (ContMDiffAt.contDiffAt (hc2.comp u hc1)).contDiffWithinAt

private lemma transition_det_ne_zero {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)} (he₁ : e₁ ∈ atlas (Euc m) M)
    (he₂ : e₂ ∈ atlas (Euc m) M) {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
      ContinuousLinearMap.id ℝ (Euc m) ∧
    LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap ≠ 0 := by
  have hcomp : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] id := by
    have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
      e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
      ⟨e₁.map_source hx₁, by simpa [e₁.left_inv hx₁] using hx₂⟩
    filter_upwards [hopen.mem_nhds hmem] with u hu
    simp [Function.comp_apply, e₂.left_inv hu.2, e₁.right_inv hu.1]
  have hd1 : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ x) := by
    have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
      e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target e₂.open_source
    exact ((transition_contDiffOn he₂ he₁).contDiffAt
      (hopen.mem_nhds ⟨e₁.map_source hx₁, by simpa [e₁.left_inv hx₁] using hx₂⟩)).differentiableAt
      (by simp)
  have hd2 : DifferentiableAt ℝ (e₁ ∘ e₂.symm) ((e₂ ∘ e₁.symm) (e₁ x)) := by
    simp only [Function.comp_apply, e₁.left_inv hx₁]
    have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
      e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
    exact ((transition_contDiffOn he₁ he₂).contDiffAt
      (hopen.mem_nhds ⟨e₂.map_source hx₂, by simpa [e₂.left_inv hx₂] using hx₁⟩)).differentiableAt
      (by simp)
  have hc : (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) =
      ContinuousLinearMap.id ℝ (Euc m) := by
    have := fderiv_comp (e₁ x) hd2 hd1
    simp only [Function.comp_apply, e₁.left_inv hx₁] at this
    rw [← this, hcomp.fderiv_eq, fderiv_id]
  refine ⟨hc, fun h0 => ?_⟩
  have hdet := congrArg (fun L : Euc m →L[ℝ] Euc m => LinearMap.det L.toLinearMap) hc
  change LinearMap.det ((fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap.comp
    (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)).toLinearMap) = LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at hdet
  exact zero_ne_one hdet

private lemma chartForm_transition {m k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    (η : DiffForm m k M) {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ atlas (Euc m) M) (he₂ : e₂ ∈ atlas (Euc m) M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    chartForm η e₂ (e₂ x) =
      (chartForm η e₁ (e₁ x)).compContinuousLinearMap (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) := by
  ext v
  have hch := chart_change_mfderiv he₁ he₂ hx₁ hx₂
  change η (e₂.symm (e₂ x)) (mfderiv (𝓡 m) (𝓡 m) e₂.symm (e₂ x) ∘ v) =
    η (e₁.symm (e₁ x)) (mfderiv (𝓡 m) (𝓡 m) e₁.symm (e₁ x) ∘ (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x) ∘ v))
  rw [hch, e₂.left_inv hx₂, e₁.left_inv hx₁]; rfl

private lemma chartForm_extDeriv {m k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {η : DiffForm m k M} (hη : IsSmoothForm η)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {u : Euc m} (hu : u ∈ e.target) :
    chartForm (manifoldExtDeriv η) e u = extDeriv (chartForm η e) u := by
  let x := e.symm u
  have hx : x ∈ e.source := e.map_target hu
  have hux : e x = u := e.right_inv hu
  let e₀ := chartAt (Euc m) x
  have he₀ : e₀ ∈ atlas (Euc m) M := chart_mem_atlas (Euc m) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc m) x
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
  have hmem : u ∈ e.target ∩ e.symm ⁻¹' e₀.source := ⟨hu, hx₀⟩
  have hev : chartForm η e =ᶠ[𝓝 u] fun w =>
      (chartForm η e₀ ((e₀ ∘ e.symm) w)).compContinuousLinearMap
        (fderiv ℝ (e₀ ∘ e.symm) w) := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have h := chartForm_transition η he₀ he hw.2 (e.map_target hw.1)
    simpa [Function.comp_apply, e.right_inv hw.1] using h
  have hdη : DifferentiableAt ℝ (chartForm η e₀) ((e₀ ∘ e.symm) u) :=
    ((hη e₀ he₀).contDiffAt (e₀.open_target.mem_nhds (e₀.map_source hx₀))).differentiableAt
      (by simp)
  have hdtau : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) u :=
    (transition_contDiffOn he₀ he).contDiffAt (hopen.mem_nhds hmem)
  rw [hev.extDeriv_eq, extDeriv_pullback hdη hdtau (by simp; exact WithTop.coe_le_coe.mpr le_top)]
  ext v
  have hfn : (mfderiv (𝓡 m) (𝓡 m) e₀ x ∘ (mfderiv (𝓡 m) (𝓡 m) e.symm u ∘ v)) =
      (fderiv ℝ (e₀ ∘ e.symm) u ∘ v) := by
    funext i
    change mfderiv (𝓡 m) (𝓡 m) e₀ x (mfderiv (𝓡 m) (𝓡 m) e.symm u (v i)) =
      fderiv ℝ (e₀ ∘ e.symm) u (v i)
    have hch := chart_change_mfderiv he₀ he hx₀ hx
    rw [hux] at hch
    rw [congrArg (fun L => L (v i)) hch]
    exact congrArg (fun L => L (fderiv ℝ (e₀ ∘ e.symm) u (v i)))
      (chart_mfderiv_left_inv (chart_mem_atlas _ x) (mem_chart_source _ x)).1
  exact congrArg (extDeriv (chartForm η e₀) (e₀ x)) hfn

private noncomputable def basisAlt {n k : ℕ} (idx : Fin k → Fin n) :
    Euc n [⋀^Fin k]→L[ℝ] ℝ :=
  let M0 : MultilinearMap ℝ (fun _ : Fin k => Euc n) ℝ :=
    (MultilinearMap.mkPiRing ℝ (Fin k) (1 : ℝ)).compLinearMap
      fun r => (EuclideanSpace.proj (idx r)).toLinearMap
  { toAlternatingMap := MultilinearMap.alternatization M0
    cont := by
      have heq : (fun v : Fin k → Euc n => (MultilinearMap.alternatization M0) v) =
          fun v => ∑ σ : Equiv.Perm (Fin k),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, (v (σ r)).ofLp (idx r) :=
        funext fun v => by
          simp [MultilinearMap.alternatization_apply, M0, Units.smul_def, zsmul_eq_mul]
      change Continuous fun v => (MultilinearMap.alternatization M0) v
      rw [heq]
      exact continuous_finsetSum _ fun σ _ => continuous_const.mul
        (continuous_finsetProd _ fun r _ =>
          (EuclideanSpace.proj (idx r)).continuous.comp (continuous_apply (σ r))) }

private lemma basisAlt_apply {n k : ℕ} (idx : Fin k → Fin n) (v : Fin k → Euc n) :
    basisAlt idx v = ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, (v (σ r)).ofLp (idx r) := by
  change (MultilinearMap.alternatization _) v = _
  simp [MultilinearMap.alternatization_apply, Units.smul_def, zsmul_eq_mul]

private lemma contDiffAt_finsetProd {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffOn_finsetProd {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {t : Set E}
    (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) t) :
    ContDiffOn ℝ ∞ (fun y => ∏ i ∈ s, f i y) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_compCLM_alt {n m k : ℕ}
    {f : Euc n → Euc m [⋀^Fin k]→L[ℝ] ℝ} {g : Euc n → Euc n →L[ℝ] Euc m} {u : Euc n}
    (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    ContDiffAt ℝ ∞ (fun w => (f w).compContinuousLinearMap (g w)) u := by
  have hexp : ∀ (A : Euc n [⋀^Fin k]→L[ℝ] ℝ),
      A = ((1 / (k.factorial : ℝ))) • ∑ idx : Fin k → Fin n, A (eVec ∘ idx) • basisAlt idx := by
    intro A; ext v
    have hml : ∀ (j : ℕ) (hj : j ≤ k) (z : Fin k → Euc n),
        A z = ∑ idx : {r : Fin k // r.1 < j} → Fin n,
          (∏ r : {r : Fin k // r.1 < j}, (z r.1).ofLp (idx r)) *
            A (fun r => if hr : r.1 < j then eVec (idx ⟨r, hr⟩) else z r) := by
      intro j; induction j with
      | zero =>
        intro _ z
        have : IsEmpty {r : Fin k // r.1 < 0} := ⟨fun r => Nat.not_lt_zero _ r.2⟩
        let _ : Unique ({r : Fin k // r.1 < 0} → Fin n) := Pi.uniqueOfIsEmpty _
        rw [Fintype.sum_unique]; simp
      | succ j ih =>
        intro hj z; let ij : Fin k := ⟨j, hj⟩; rw [ih (by omega) z]
        have hsp : ∀ idx : {r : Fin k // r.1 < j} → Fin n,
            (∏ r, (z r.1).ofLp (idx r)) * A (fun r => if hr : r.1 < j then eVec (idx ⟨r, hr⟩) else z r) =
            ∑ c : Fin n, ((∏ r, (z r.1).ofLp (idx r)) * (z ij).ofLp c) *
              A (fun r => if hr : r.1 < j + 1 then eVec (if h : r.1 < j then idx ⟨r, h⟩ else c) else z r) :=
          fun idx => by
            let gz : Fin k → Euc n := fun r => if hr : r.1 < j then eVec (idx ⟨r, hr⟩) else z r
            have h1 : A gz = ∑ c : Fin n, (z ij).ofLp c * A (Function.update gz ij (eVec c)) := by
              conv_lhs => rw [← Function.update_eq_self ij gz, show gz ij = z ij from dif_neg (lt_irrefl j),
                euc_expand (z ij)]
              change A.toAlternatingMap _ = _
              rw [A.toAlternatingMap.map_update_sum]
              exact Finset.sum_congr rfl fun c _ => by
                rw [A.toAlternatingMap.map_update_smul, smul_eq_mul]; rfl
            change _ * A gz = _; rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← mul_assoc]; congr 2; funext r
            by_cases hr : r = ij
            · subst hr; simp [ij]
            · have : r.1 ≠ j := Fin.val_ne_of_ne hr; rw [Function.update_of_ne hr]; dsimp only [gz]
              by_cases h : r.1 < j
              · simp [h, show r.1 < j + 1 by omega]
              · simp [h, show ¬r.1 < j + 1 by omega]
        simp_rw [hsp]; rw [← Fintype.sum_prod_type']
        let eqv : (({r : Fin k // r.1 < j} → Fin n) × Fin n) ≃ ({r : Fin k // r.1 < j + 1} → Fin n) :=
          { toFun := fun p r => if h : r.1.1 < j then p.1 ⟨r.1, h⟩ else p.2
            invFun := fun idx => (fun r => idx ⟨r.1, by omega⟩, idx ⟨ij, by simp [ij]⟩)
            left_inv := fun ⟨idx, c⟩ => Prod.ext (funext fun r => by simp [r.2]) (by simp [ij])
            right_inv := fun idx => funext fun ⟨r, hr⟩ => by
              dsimp; by_cases h : r.1 < j; · simp [h]
              · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp [ij]; omega }
        refine Fintype.sum_equiv eqv _ _ fun ⟨idx, c⟩ => ?_
        congr 1
        let se : Option {r : Fin k // r.1 < j} ≃ {r : Fin k // r.1 < j + 1} :=
          { toFun := fun o => match o with | none => ⟨ij, by simp [ij]⟩ | some r => ⟨r.1, by omega⟩
            invFun := fun r => if h : r.1.1 < j then some ⟨r.1, h⟩ else none
            left_inv := fun o => by cases o with | none => simp [ij] | some r => simp [r.2]
            right_inv := fun ⟨r, hr⟩ => by
              by_cases h : r.1 < j; · simp [h]
              · simp only [h, ↓reduceDIte]; ext; dsimp [ij]; omega }
        rw [← Fintype.prod_equiv se (fun o => (z (se o).1).ofLp (eqv (idx, c) (se o)))
          (fun r => (z r.1).ofLp (eqv (idx, c) r)) (fun _ => rfl), Fintype.prod_option, mul_comm]
        congr 1; · simp [se, eqv, ij]
        · exact Finset.prod_congr rfl fun r _ => by simp [se, eqv, r.2]
    have hA : ∀ z : Fin k → Euc n, A z = ∑ idx : Fin k → Fin n, (∏ r, (z r).ofLp (idx r)) * A (eVec ∘ idx) := by
      intro z; rw [hml k le_rfl z]
      refine (Fintype.sum_equiv ⟨fun g r => g r.1, fun g r => g ⟨r, r.2⟩, fun _ => rfl, fun _ => rfl⟩
        (fun idx : Fin k → Fin n => (∏ r : Fin k, (z r).ofLp (idx r)) * A (eVec ∘ idx)) _ fun g => ?_).symm
      congr 1
      · exact (Fintype.prod_equiv ⟨Subtype.val, fun r => ⟨r, r.2⟩, fun _ => rfl, fun _ => rfl⟩
          _ _ fun _ => rfl).symm
      · congr 1; funext r; simp [r.2]
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul, basisAlt_apply]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hσ_eq : ∀ σ : Equiv.Perm (Fin k),
        ∑ idx : Fin k → Fin n, A (eVec ∘ idx) * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ r : Fin k, (v (σ r)).ofLp (idx r)) = A v := fun σ => by
      have hs : ((Equiv.Perm.sign σ : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have h1 := hA (v ∘ σ)
      have hp := A.map_perm v σ
      rw [Units.smul_def, zsmul_eq_mul] at hp
      calc ∑ idx, A (eVec ∘ idx) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r, (v (σ r)).ofLp (idx r))
          = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ idx, (∏ r, ((v ∘ σ) r).ofLp (idx r)) * A (eVec ∘ idx) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => ?_
            dsimp only [Function.comp_apply]; ring
        _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * A v) := by
            rw [← h1]; exact congrArg _ hp
        _ = A v := by linear_combination A v * hs
    have hsum_eq : ∑ σ : Equiv.Perm (Fin k),
        ∑ idx : Fin k → Fin n, A (eVec ∘ idx) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin k, (v (σ r)).ofLp (idx r)) =
        (k.factorial : ℝ) * A v := by
      trans ∑ _σ : Equiv.Perm (Fin k), A v
      · exact Finset.sum_congr rfl fun σ _ => hσ_eq σ
      · simp [Fintype.card_perm]
    calc A v = (1 / (k.factorial : ℝ)) * ((k.factorial : ℝ) * A v) := by
          rw [← mul_assoc,
            one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
      _ = _ := by
          rw [← hsum_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]
  have hfn : (fun w => (f w).compContinuousLinearMap (g w)) = fun w =>
      (1 / (k.factorial : ℝ)) • ∑ idx : Fin k → Fin n,
        (∑ jdx : Fin k → Fin m, (∏ r : Fin k, (g w (eVec (idx r))).ofLp (jdx r)) *
          f w (eVec ∘ jdx)) • basisAlt idx := by
    funext w; conv_lhs => rw [hexp ((f w).compContinuousLinearMap (g w))]
    congr 1; refine Finset.sum_congr rfl fun idx _ => ?_; congr 1
    -- expand f w (g w ∘ eVec ∘ idx) in Euc m
    have hfm : ∀ z : Fin k → Euc m, f w z =
        ∑ jdx : Fin k → Fin m, (∏ r, (z r).ofLp (jdx r)) * f w (eVec ∘ jdx) := fun z => by
      have hgen : ∀ (j : ℕ) (hj : j ≤ k),
          f w z = ∑ jdx : {r : Fin k // r.1 < j} → Fin m,
            (∏ r, (z r.1).ofLp (jdx r)) * f w (fun r => if hr : r.1 < j then eVec (jdx ⟨r, hr⟩) else z r) := by
        intro j; induction j with
        | zero =>
          intro _
          have : IsEmpty {r : Fin k // r.1 < 0} := ⟨fun r => Nat.not_lt_zero _ r.2⟩
          let _ : Unique ({r : Fin k // r.1 < 0} → Fin m) := Pi.uniqueOfIsEmpty _
          rw [Fintype.sum_unique]; simp
        | succ j ih =>
          intro hj; let ij : Fin k := ⟨j, hj⟩; rw [ih (by omega)]
          have hsp : ∀ jdx : {r : Fin k // r.1 < j} → Fin m,
              (∏ r, (z r.1).ofLp (jdx r)) * f w (fun r => if hr : r.1 < j then eVec (jdx ⟨r, hr⟩) else z r) =
              ∑ c : Fin m, ((∏ r, (z r.1).ofLp (jdx r)) * (z ij).ofLp c) *
                f w (fun r => if hr : r.1 < j + 1 then eVec (if h : r.1 < j then jdx ⟨r, h⟩ else c) else z r) :=
            fun jdx => by
              let gz : Fin k → Euc m := fun r => if hr : r.1 < j then eVec (jdx ⟨r, hr⟩) else z r
              have h1 : f w gz = ∑ c : Fin m, (z ij).ofLp c * f w (Function.update gz ij (eVec c)) := by
                conv_lhs => rw [← Function.update_eq_self ij gz, show gz ij = z ij from dif_neg (lt_irrefl j),
                  euc_expand (z ij)]
                change (f w).toAlternatingMap _ = _
                rw [(f w).toAlternatingMap.map_update_sum]
                exact Finset.sum_congr rfl fun c _ => by
                  rw [(f w).toAlternatingMap.map_update_smul, smul_eq_mul]; rfl
              change _ * f w gz = _; rw [h1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← mul_assoc]; congr 2; funext r
              by_cases hr : r = ij
              · subst hr; simp [ij]
              · have : r.1 ≠ j := Fin.val_ne_of_ne hr; rw [Function.update_of_ne hr]; dsimp only [gz]
                by_cases h : r.1 < j
                · simp [h, show r.1 < j + 1 by omega]
                · simp [h, show ¬r.1 < j + 1 by omega]
          simp_rw [hsp]; rw [← Fintype.sum_prod_type']
          let eqv : (({r : Fin k // r.1 < j} → Fin m) × Fin m) ≃ ({r : Fin k // r.1 < j + 1} → Fin m) :=
            { toFun := fun p r => if h : r.1.1 < j then p.1 ⟨r.1, h⟩ else p.2
              invFun := fun idx => (fun r => idx ⟨r.1, by omega⟩, idx ⟨ij, by simp [ij]⟩)
              left_inv := fun ⟨idx, c⟩ => Prod.ext (funext fun r => by simp [r.2]) (by simp [ij])
              right_inv := fun idx => funext fun ⟨r, hr⟩ => by
                dsimp; by_cases h : r.1 < j; · simp [h]
                · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp [ij]; omega }
          refine Fintype.sum_equiv eqv _ _ fun ⟨jdx, c⟩ => ?_
          congr 1
          let se : Option {r : Fin k // r.1 < j} ≃ {r : Fin k // r.1 < j + 1} :=
            { toFun := fun o => match o with | none => ⟨ij, by simp [ij]⟩ | some r => ⟨r.1, by omega⟩
              invFun := fun r => if h : r.1.1 < j then some ⟨r.1, h⟩ else none
              left_inv := fun o => by cases o with | none => simp [ij] | some r => simp [r.2]
              right_inv := fun ⟨r, hr⟩ => by
                by_cases h : r.1 < j; · simp [h]
                · simp only [h, ↓reduceDIte]; ext; dsimp [ij]; omega }
          rw [← Fintype.prod_equiv se (fun o => (z (se o).1).ofLp (eqv (jdx, c) (se o)))
            (fun r => (z r.1).ofLp (eqv (jdx, c) r)) (fun _ => rfl), Fintype.prod_option, mul_comm]
          congr 1; · simp [se, eqv, ij]
          · exact Finset.prod_congr rfl fun r _ => by simp [se, eqv, r.2]
      rw [hgen k le_rfl]
      refine (Fintype.sum_equiv ⟨fun g r => g r.1, fun g r => g ⟨r, r.2⟩, fun _ => rfl, fun _ => rfl⟩
        (fun jdx : Fin k → Fin m => (∏ r, (z r).ofLp (jdx r)) * f w (eVec ∘ jdx)) _ fun g => ?_).symm
      congr 1
      · exact (Fintype.prod_equiv ⟨Subtype.val, fun r => ⟨r, r.2⟩, fun _ => rfl, fun _ => rfl⟩
          _ _ fun _ => rfl).symm
      · congr 1; funext r; simp [r.2]
    exact hfm (g w ∘ eVec ∘ idx)
  rw [hfn]
  have hcoeff : ∀ idx : Fin k → Fin n, ContDiffAt ℝ ∞
      (fun w => ∑ jdx : Fin k → Fin m, (∏ r : Fin k, (g w (eVec (idx r))).ofLp (jdx r)) *
        f w (eVec ∘ jdx)) u := fun idx =>
    ContDiffAt.sum fun jdx _ =>
      (contDiffAt_finsetProd Finset.univ fun r _ =>
        (EuclideanSpace.proj (jdx r)).contDiff.contDiffAt.comp u
          ((ContinuousLinearMap.apply ℝ (Euc m) (eVec (idx r))).contDiff.contDiffAt.comp u hg)).mul
      ((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ (eVec ∘ jdx)).contDiff.contDiffAt.comp u hf)
  have hsum_cd : ContDiffAt ℝ ∞ (fun w => ∑ idx : Fin k → Fin n,
      (∑ jdx : Fin k → Fin m, (∏ r : Fin k, (g w (eVec (idx r))).ofLp (jdx r)) *
        f w (eVec ∘ jdx)) • basisAlt idx) u :=
    ContDiffAt.sum fun idx _ => (hcoeff idx).smul contDiffAt_const
  exact (contDiffAt_const (c := (1 / (k.factorial : ℝ)))).smul hsum_cd

private lemma isSmoothForm_of_atlas {m k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {η : DiffForm m k M}
    (h : ∀ x : M, ContDiffAt ℝ ∞ (chartForm η (chartAt (Euc m) x)) (chartAt (Euc m) x x)) :
    IsSmoothForm η := by
  intro e he u hu
  let x := e.symm u
  let e₀ := chartAt (Euc m) x
  have he₀ : e₀ ∈ atlas (Euc m) M := chart_mem_atlas (Euc m) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc m) x
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' e₀.source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target e₀.open_source
  have hmem : u ∈ e.target ∩ e.symm ⁻¹' e₀.source := ⟨hu, hx₀⟩
  have hev : chartForm η e =ᶠ[𝓝 u] fun w =>
      (chartForm η e₀ ((e₀ ∘ e.symm) w)).compContinuousLinearMap
        (fderiv ℝ (e₀ ∘ e.symm) w) := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    simpa [Function.comp_apply, e.right_inv hw.1] using
      chartForm_transition η he₀ he hw.2 (e.map_target hw.1)
  have htau : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) u :=
    (transition_contDiffOn he₀ he).contDiffAt (hopen.mem_nhds hmem)
  have h1 : ContDiffAt ℝ ∞ (fun w => chartForm η e₀ ((e₀ ∘ e.symm) w)) u := by
    have hx' : chartForm η e₀ |> fun F => ContDiffAt ℝ ∞ F ((e₀ ∘ e.symm) u) := h x
    exact hx'.comp u htau
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (e₀ ∘ e.symm)) u :=
    htau.fderiv_right (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun w =>
      (chartForm η e₀ ((e₀ ∘ e.symm) w)).compContinuousLinearMap (fderiv ℝ (e₀ ∘ e.symm) w)) u :=
    contDiffAt_compCLM_alt h1 h2
  exact (h3.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma isSmoothForm_extDeriv {m k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {η : DiffForm m k M} (hη : IsSmoothForm η) :
    IsSmoothForm (manifoldExtDeriv η) := by
  intro e he u hu
  have hev : chartForm (manifoldExtDeriv η) e =ᶠ[𝓝 u] extDeriv (chartForm η e) := by
    filter_upwards [e.open_target.mem_nhds hu] with w hw
    exact chartForm_extDeriv hη he hw
  have hcd : ContDiffAt ℝ ∞ (chartForm η e) u :=
    (hη e he).contDiffAt (e.open_target.mem_nhds hu)
  have hed : ContDiffAt ℝ ∞ (extDeriv (chartForm η e)) u :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc m) ℝ).contDiff.contDiffAt.comp
      u (hcd.fderiv_right (by simp))
  exact (hed.congr_of_eventuallyEq hev).contDiffWithinAt

private noncomputable def pullbackForm {n m k : ℕ}
    {L : Type v} [TopologicalSpace L] [ChartedSpace (Euc n) L]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (ι : L → M) (η : DiffForm m k M) : DiffForm n k L :=
  fun y => (η (ι y)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 m) ι y)

private lemma pullbackForm_chart_eventually {n m k : ℕ}
    {L : Type v} [TopologicalSpace L] [ChartedSpace (Euc n) L] [IsManifold (𝓡 n) ∞ L]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {ι : L → M} (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) (η : DiffForm m k M)
    {eL : OpenPartialHomeomorph L (Euc n)} (heL : eL ∈ atlas (Euc n) L)
    {eM : OpenPartialHomeomorph M (Euc m)} (heM : eM ∈ atlas (Euc m) M)
    {y : L} (hy : y ∈ eL.source) (hιy : ι y ∈ eM.source) :
    (chartForm (pullbackForm ι η) eL =ᶠ[𝓝 (eL y)] fun w =>
      (chartForm η eM ((eM ∘ ι ∘ eL.symm) w)).compContinuousLinearMap
        (fderiv ℝ (eM ∘ ι ∘ eL.symm) w)) ∧
    ContDiffAt ℝ ∞ (eM ∘ ι ∘ eL.symm) (eL y) := by
  have hopen : IsOpen (eL.target ∩ eL.symm ⁻¹' (ι ⁻¹' eM.source)) :=
    eL.continuousOn_symm.isOpen_inter_preimage eL.open_target
      (eM.open_source.preimage hι.continuous)
  have hmem : eL y ∈ eL.target ∩ eL.symm ⁻¹' (ι ⁻¹' eM.source) :=
    ⟨eL.map_source hy, by simpa [eL.left_inv hy] using hιy⟩
  have hcd_loc : ContMDiffAt (𝓡 n) (𝓡 m) ∞ (eM ∘ ι ∘ eL.symm) (eL y) := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ eL.symm (eL y) :=
      contMDiffOn_atlas_symm_helper heL (eL.map_source hy)
    have h2 : ContMDiffAt (𝓡 n) (𝓡 m) ∞ ι (eL.symm (eL y)) := by
      rw [eL.left_inv hy]; exact hι.contMDiffAt
    have h3 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ eM (ι (eL.symm (eL y))) := by
      rw [eL.left_inv hy]
      exact contMDiffOn_atlas_helper heM hιy
    exact h3.comp (eL y) (h2.comp (eL y) h1)
  refine ⟨?_, hcd_loc.contDiffAt⟩
  filter_upwards [hopen.mem_nhds hmem] with w hw
  have hwy : eL.symm w ∈ eL.source := eL.map_target hw.1
  have hwM : ι (eL.symm w) ∈ eM.source := hw.2
  have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) eL.symm w := mdifferentiableAt_atlas_symm heL hw.1
  have hd2 : MDifferentiableAt (𝓡 n) (𝓡 m) ι (eL.symm w) := hι.contMDiffAt.mdifferentiableAt (by simp)
  have hd3 : MDifferentiableAt (𝓡 m) (𝓡 m) eM (ι (eL.symm w)) := mdifferentiableAt_atlas heM hwM
  have hf_eq : fderiv ℝ (eM ∘ ι ∘ eL.symm) w =
      (mfderiv (𝓡 m) (𝓡 m) eM (ι (eL.symm w))).comp
        ((mfderiv (𝓡 n) (𝓡 m) ι (eL.symm w)).comp (mfderiv (𝓡 n) (𝓡 n) eL.symm w)) := by
    rw [← mfderiv_eq_fderiv]
    rw [mfderiv_comp w hd3 (hd2.comp w hd1), mfderiv_comp w hd2 hd1]; rfl
  have hinv := (chart_mfderiv_left_inv heM hwM).2
  ext v
  change η (ι (eL.symm w)) (fun i => mfderiv (𝓡 n) (𝓡 m) ι (eL.symm w)
      (mfderiv (𝓡 n) (𝓡 n) eL.symm w (v i))) =
    η (eM.symm (eM (ι (eL.symm w)))) (fun i => mfderiv (𝓡 m) (𝓡 m) eM.symm (eM (ι (eL.symm w)))
      (fderiv ℝ (eM ∘ ι ∘ eL.symm) w (v i)))
  have harg : ∀ i, mfderiv (𝓡 m) (𝓡 m) eM.symm (eM (ι (eL.symm w)))
      (fderiv ℝ (eM ∘ ι ∘ eL.symm) w (v i)) =
      mfderiv (𝓡 n) (𝓡 m) ι (eL.symm w) (mfderiv (𝓡 n) (𝓡 n) eL.symm w (v i)) := fun i => by
    rw [hf_eq]
    exact congrArg (fun L => L (mfderiv (𝓡 n) (𝓡 m) ι (eL.symm w)
      (mfderiv (𝓡 n) (𝓡 n) eL.symm w (v i)))) hinv
  have hpt : eM.symm (eM (ι (eL.symm w))) = ι (eL.symm w) := eM.left_inv hwM
  simp_rw [harg]; rw [hpt]

private lemma pullbackForm_smooth_and_extDeriv {n m k : ℕ}
    {L : Type v} [TopologicalSpace L] [ChartedSpace (Euc n) L] [IsManifold (𝓡 n) ∞ L]
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {ι : L → M} (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) {η : DiffForm m k M} (hη : IsSmoothForm η) :
    IsSmoothForm (m := n) (pullbackForm ι η) ∧
    manifoldExtDeriv (m := n) (pullbackForm ι η) = pullbackForm ι (manifoldExtDeriv η) := by
  have hsm : IsSmoothForm (m := n) (pullbackForm ι η) := by
    refine isSmoothForm_of_atlas fun y => ?_
    let eL := chartAt (Euc n) y
    let eM := chartAt (Euc m) (ι y)
    obtain ⟨hev, hcd⟩ := pullbackForm_chart_eventually hι η
      (chart_mem_atlas (Euc n) y) (chart_mem_atlas (Euc m) (ι y))
      (mem_chart_source (Euc n) y) (mem_chart_source (Euc m) (ι y))
    have h1 : ContDiffAt ℝ ∞ (fun w => chartForm η eM ((eM ∘ ι ∘ eL.symm) w)) (eL y) :=
      ((hη eM (chart_mem_atlas (Euc m) (ι y))).contDiffAt
        (eM.open_target.mem_nhds (by simp [eL.left_inv (mem_chart_source (Euc n) y),
          eM.map_source (mem_chart_source (Euc m) (ι y))]))).comp (eL y) hcd
    exact (contDiffAt_compCLM_alt h1 (hcd.fderiv_right (by simp))).congr_of_eventuallyEq hev
  refine ⟨hsm, funext fun y => ?_⟩
  let eL := chartAt (Euc n) y
  let eM := chartAt (Euc m) (ι y)
  have hy : y ∈ eL.source := mem_chart_source (Euc n) y
  have hιy : ι y ∈ eM.source := mem_chart_source (Euc m) (ι y)
  obtain ⟨hev, hcd⟩ := pullbackForm_chart_eventually hι η
    (chart_mem_atlas (Euc n) y) (chart_mem_atlas (Euc m) (ι y)) hy hιy
  have hdη : DifferentiableAt ℝ (chartForm η eM) ((eM ∘ ι ∘ eL.symm) (eL y)) := by
    simp only [Function.comp_apply, eL.left_inv hy]
    exact ((hη eM (chart_mem_atlas (Euc m) (ι y))).contDiffAt
      (eM.open_target.mem_nhds (eM.map_source hιy))).differentiableAt (by simp)
  have hext : extDeriv (chartForm (pullbackForm ι η) eL) (eL y) =
      (extDeriv (chartForm η eM) (eM (ι y))).compContinuousLinearMap
        (fderiv ℝ (eM ∘ ι ∘ eL.symm) (eL y)) := by
    rw [hev.extDeriv_eq, extDeriv_pullback hdη hcd (by simp; exact WithTop.coe_le_coe.mpr le_top)]
    simp [Function.comp_apply, eL.left_inv hy]
  have hf_comp : ∀ z, fderiv ℝ (eM ∘ ι ∘ eL.symm) (eL y) (mfderiv (𝓡 n) (𝓡 n) eL y z) =
      mfderiv (𝓡 m) (𝓡 m) eM (ι y) (mfderiv (𝓡 n) (𝓡 m) ι y z) := fun z => by
    have hd1 : MDifferentiableAt (𝓡 n) (𝓡 n) eL.symm (eL y) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas (Euc n) y) (eL.map_source hy)
    have hd2 : MDifferentiableAt (𝓡 n) (𝓡 m) ι (eL.symm (eL y)) := by
      rw [eL.left_inv hy]; exact hι.contMDiffAt.mdifferentiableAt (by simp)
    have hd3 : MDifferentiableAt (𝓡 m) (𝓡 m) eM (ι (eL.symm (eL y))) := by
      rw [eL.left_inv hy]; exact mdifferentiableAt_atlas (chart_mem_atlas (Euc m) (ι y)) hιy
    have hch : fderiv ℝ (eM ∘ ι ∘ eL.symm) (eL y) =
        (mfderiv (𝓡 m) (𝓡 m) eM (ι (eL.symm (eL y)))).comp
          ((mfderiv (𝓡 n) (𝓡 m) ι (eL.symm (eL y))).comp (mfderiv (𝓡 n) (𝓡 n) eL.symm (eL y))) := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp (eL y) hd3 (hd2.comp (eL y) hd1),
        mfderiv_comp (eL y) hd2 hd1]; rfl
    have hz : mfderiv (𝓡 n) (𝓡 n) eL.symm (eL y) (mfderiv (𝓡 n) (𝓡 n) eL y z) = z :=
      congrArg (fun L => L z) (chart_mfderiv_left_inv (chart_mem_atlas (Euc n) y) hy).2
    rw [hch]; change mfderiv (𝓡 m) (𝓡 m) eM (ι (eL.symm (eL y)))
      (mfderiv (𝓡 n) (𝓡 m) ι (eL.symm (eL y))
        (mfderiv (𝓡 n) (𝓡 n) eL.symm (eL y) (mfderiv (𝓡 n) (𝓡 n) eL y z))) = _
    rw [hz]
    have heLy : eL.symm (eL y) = y := eL.left_inv hy
    exact (by rw [heLy] : mfderiv (𝓡 m) (𝓡 m) eM (ι (eL.symm (eL y)))
      (mfderiv (𝓡 n) (𝓡 m) ι (eL.symm (eL y)) z) =
      mfderiv (𝓡 m) (𝓡 m) eM (ι y) (mfderiv (𝓡 n) (𝓡 m) ι y z))
  ext v
  change (extDeriv (chartForm (pullbackForm ι η) eL) (eL y)) (fun i => mfderiv (𝓡 n) (𝓡 n) eL y (v i)) =
    (extDeriv (chartForm η eM) (eM (ι y)))
      (fun i => mfderiv (𝓡 m) (𝓡 m) eM (ι y) (mfderiv (𝓡 n) (𝓡 m) ι y (v i)))
  rw [hext]
  exact congrArg (extDeriv (chartForm η eM) (eM (ι y))) (funext fun i => hf_comp (v i))

-- Section 4: Gram matrix, inner products, and global Riemannian volume

private lemma chartGram_posDef {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {u : Euc m} (hu : u ∈ e.target) :
    (chartGram g e u).PosDef ∧ 0 < (chartGram g e u).det ∧
    IsUnit (chartGram g e u).det ∧
    (chartGram g e u) * (chartGram g e u)⁻¹ = 1 ∧
    (chartGram g e u)⁻¹ * (chartGram g e u) = 1 ∧
    ((chartGram g e u)⁻¹)ᵀ = (chartGram g e u)⁻¹ := by
  let G := chartGram g e u
  let d := mfderiv (𝓡 m) (𝓡 m) e.symm u
  have hsymm : G.IsHermitian := by
    ext i j
    simp only [G, chartGram, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact hg.2.1 _ _ _
  have hpd : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun c hc => ?_⟩
    let v : Euc m := ∑ i : Fin m, c i • eVec i
    have hv : v ≠ 0 := by
      intro h0; apply hc; funext i
      have := congrArg (fun z : Euc m => z.ofLp i) h0
      simpa [v, eVec_apply] using this
    have hd_inj : d v ≠ 0 := by
      intro h0; apply hv
      have hinv := (chart_mfderiv_left_inv he (e.map_target hu)).1
      rw [e.right_inv hu] at hinv
      have h1 : mfderiv (𝓡 m) (𝓡 m) e (e.symm u) (d v) = v := congrArg (fun L => L v) hinv
      rw [h0, map_zero] at h1; exact h1.symm
    have hpos := hg.2.2 (e.symm u) (d v) hd_inj
    have heq : star c ⬝ᵥ G.mulVec c = g (e.symm u) (d v) (d v) := by
      have hr : g (e.symm u) (d v) (d v) =
          ∑ i : Fin m, ∑ j : Fin m, c i * (G i j * c j) := by
        let dL : Euc m →L[ℝ] Euc m := d
        let gx : Euc m →L[ℝ] Euc m →L[ℝ] ℝ := g (e.symm u)
        have hdv : dL v = ∑ i : Fin m, c i • dL (eVec i) := by simp only [v, map_sum, map_smul]
        change gx (dL v) (dL v) = _
        rw [hdv, _root_.map_sum gx, sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.map_smul gx, smul_apply, smul_eq_mul, _root_.map_sum (gx _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        change c i * (c j * G i j) = c i * (G i j * c j); ring
      rw [hr]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rwa [heq]
  have hdet : 0 < G.det := hpd.det_pos
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr (ne_of_gt hdet)
  have hinv_sym : (G⁻¹)ᵀ = G⁻¹ := by
    have ht : Gᵀ = G := hsymm
    conv_rhs => rw [← ht]
    rw [Matrix.transpose_nonsing_inv]
  exact ⟨hpd, hdet, hunit, Matrix.mul_nonsing_inv G hunit, Matrix.nonsing_inv_mul G hunit, hinv_sym⟩

private lemma chartGram_transition {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    (g : MetricTensor m M) {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ atlas (Euc m) M) (he₂ : e₂ ∈ atlas (Euc m) M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    let J := linToMat (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x))
    chartGram g e₂ (e₂ x) = Jᵀ * chartGram g e₁ (e₁ x) * J := by
  intro J
  have hch := chart_change_mfderiv he₁ he₂ hx₁ hx₂
  ext i j
  let d₁ : Euc m →L[ℝ] Euc m := mfderiv (𝓡 m) (𝓡 m) e₁.symm (e₁ x)
  let d₂ : Euc m →L[ℝ] Euc m := mfderiv (𝓡 m) (𝓡 m) e₂.symm (e₂ x)
  let gx : Euc m →L[ℝ] Euc m →L[ℝ] ℝ := g x
  have hexp : ∀ a : Fin m, d₂ (eVec a) = ∑ r : Fin m, J r a • d₁ (eVec r) := fun a => by
    have ha : d₂ (eVec a) = d₁ (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x) (eVec a)) :=
      congrArg (fun L => L (eVec a)) hch
    rw [ha, euc_expand (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x) (eVec a)), map_sum]
    exact Finset.sum_congr rfl fun r _ => map_smul d₁ _ _
  have hlhs : chartGram g e₂ (e₂ x) i j = gx (d₂ (eVec i)) (d₂ (eVec j)) := by
    change g (e₂.symm (e₂ x)) (d₂ (eVec i)) (d₂ (eVec j)) = _
    rw [e₂.left_inv hx₂]; rfl
  have h1g : ∀ r s, gx (d₁ (eVec r)) (d₁ (eVec s)) = chartGram g e₁ (e₁ x) r s := fun r s => by
    symm; change g (e₁.symm (e₁ x)) (d₁ (eVec r)) (d₁ (eVec s)) = _
    rw [e₁.left_inv hx₁]; rfl
  rw [hlhs, hexp i, hexp j, _root_.map_sum gx, sum_apply]
  simp only [map_smul, smul_apply, _root_.map_sum, smul_eq_mul,
    Finset.sum_mul, Matrix.mul_apply, Matrix.transpose_apply, h1g]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma chartGram_inv_transition {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ atlas (Euc m) M) (he₂ : e₂ ∈ atlas (Euc m) M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    let J := linToMat (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x))
    J * (chartGram g e₂ (e₂ x))⁻¹ * Jᵀ = (chartGram g e₁ (e₁ x))⁻¹ := by
  intro J
  have hG := chartGram_transition g he₁ he₂ hx₁ hx₂
  have hJdet : IsUnit J.det := isUnit_iff_ne_zero.mpr
    (by rw [linToMat_det]; exact (transition_det_ne_zero he₁ he₂ hx₁ hx₂).2)
  have hG1 := (chartGram_posDef hg he₁ (e₁.map_source hx₁)).2.2
  have hG2 := (chartGram_posDef hg he₂ (e₂.map_source hx₂)).2.2
  have hmul : (J * (chartGram g e₂ (e₂ x))⁻¹ * Jᵀ) * chartGram g e₁ (e₁ x) = 1 := by
    have hJT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
    have h1 : Jᵀ * chartGram g e₁ (e₁ x) = chartGram g e₂ (e₂ x) * J⁻¹ := by
      rw [hG, Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJdet, Matrix.mul_one]
    calc J * (chartGram g e₂ (e₂ x))⁻¹ * Jᵀ * chartGram g e₁ (e₁ x)
        = J * ((chartGram g e₂ (e₂ x))⁻¹ * (Jᵀ * chartGram g e₁ (e₁ x))) := by
          simp only [Matrix.mul_assoc]
      _ = J * (((chartGram g e₂ (e₂ x))⁻¹ * chartGram g e₂ (e₂ x)) * J⁻¹) := by
          rw [h1, Matrix.mul_assoc]
      _ = 1 := by rw [hG2.2.2.1, Matrix.one_mul, Matrix.mul_nonsing_inv J hJdet]
  have := congrArg (· * (chartGram g e₁ (e₁ x))⁻¹) hmul
  simpa [Matrix.mul_assoc, hG1.2.1] using this

private lemma innerForm1_in_chart {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    (φ α : DiffForm m 1 M) {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {u : Euc m} (hu : u ∈ e.target) :
    innerForm1 g φ α (e.symm u) =
      ∑ i : Fin m, ∑ j : Fin m,
        (chartGram g e u)⁻¹ i j *
          (chartForm φ e u) ![eVec i] * (chartForm α e u) ![eVec j] := by
  let x := e.symm u
  have hx : x ∈ e.source := e.map_target hu
  have hux : e x = u := e.right_inv hu
  let e₀ := chartAt (Euc m) x
  have he₀ : e₀ ∈ atlas (Euc m) M := chart_mem_atlas (Euc m) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc m) x
  let J := linToMat (fderiv ℝ (e₀ ∘ e.symm) (e x))
  have hGinv : (chartGram g e₀ (e₀ x))⁻¹ = J * (chartGram g e (e x))⁻¹ * Jᵀ :=
    (chartGram_inv_transition hg he₀ he hx₀ hx).symm
  have hvec : ∀ (η : DiffForm m 1 M) (i : Fin m),
      (chartForm η e (e x)) ![eVec i] =
        ∑ r : Fin m, J r i * (chartForm η e₀ (e₀ x)) ![eVec r] := fun η i => by
    rw [chartForm_transition η he₀ he hx₀ hx,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hfc : (fderiv ℝ (e₀ ∘ e.symm) (e x) ∘ ![eVec i]) =
        ![fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i)] := by funext a; fin_cases a; rfl
    rw [hfc]
    rw [euc_expand (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i))]
    let l : Euc m →ₗ[ℝ] ℝ := alt1Lin (chartForm η e₀ (e₀ x))
    change l (∑ r, (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i)).ofLp r • eVec r) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun r _ => by simp [l, alt1Lin, J, linToMat]
  change innerForm1 g φ α x = _
  rw [← hux]
  have h1 : innerForm1 g φ α x = ∑ r : Fin m, ∑ s : Fin m,
      (J * (chartGram g e (e x))⁻¹ * Jᵀ) r s *
        (chartForm φ e₀ (e₀ x)) ![eVec r] * (chartForm α e₀ (e₀ x)) ![eVec s] := by
    dsimp only [innerForm1, eVec]; change ∑ r, ∑ s, (chartGram g e₀ (e₀ x))⁻¹ r s * _ * _ = _
    rw [hGinv]
  rw [h1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hvec φ, hvec α]
  let Ge := (chartGram g e (e x))⁻¹
  let P := fun r => (chartForm φ e₀ (e₀ x)) ![eVec r]
  let Q := fun s => (chartForm α e₀ (e₀ x)) ![eVec s]
  change ∑ r, ∑ s, (∑ j, (∑ i, J r i * Ge i j) * J s j) * P r * Q s =
    ∑ i, ∑ j, Ge i j * (∑ r, J r i * P r) * (∑ s, J s j * Q s)
  trans ∑ r, ∑ j, ∑ s, ∑ i, Ge i j * (J r i * P r) * (J s j * Q s)
  · refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_comm]; trans ∑ j, ∑ i, ∑ r, ∑ s, Ge i j * (J r i * P r) * (J s j * Q s)
    · refine Finset.sum_congr rfl fun j _ => ?_
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]

private lemma measurableSet_chart_image {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (e : OpenPartialHomeomorph M (Euc m))
    {s : Set M} (hs : @MeasurableSet M (borel M) s) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' s) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hmc : Measurable (e.target.domRestrict e.symm) :=
    e.continuousOn_symm.domRestrict.measurable
  convert e.open_target.measurableSet.subtype_image (hmc hs) using 1
  ext u; constructor
  · rintro ⟨hu, hus⟩; exact ⟨⟨u, hu⟩, hus, rfl⟩
  · rintro ⟨⟨u, hu⟩, hus, rfl⟩; exact ⟨hu, hus⟩

private lemma lintegral_inter_of_restrict {m : ℕ} {s t : Set (Euc m)}
    (hs : MeasurableSet s) (f : Euc m → ENNReal) :
    ∫⁻ u in t, f u ∂volume.restrict s = ∫⁻ u in s ∩ t, f u := by
  have h : (volume.restrict s).restrict t = volume.restrict (s ∩ t) := by
    ext a ha
    rw [Measure.restrict_apply ha, Measure.restrict_apply' hs, Measure.restrict_apply ha]
    congr 1; ext u; simp only [Set.mem_inter_iff]; tauto
  rw [h]

private lemma chartVolume_overlap {m : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc m)}
    (he₁ : e₁ ∈ atlas (Euc m) M) (he₂ : e₂ ∈ atlas (Euc m) M)
    {s : Set M} (hs : @MeasurableSet M (borel M) s)
    (hs₁ : s ⊆ e₁.source) (hs₂ : s ⊆ e₂.source) :
    letI : MeasurableSpace M := borel M
    chartVolume g e₁ s = chartVolume g e₂ s := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hmap : ∀ (e : OpenPartialHomeomorph M (Euc m)), e ∈ atlas (Euc m) M → s ⊆ e.source →
      chartVolume g e s =
        ∫⁻ u in e '' s, ENNReal.ofReal (Real.sqrt (chartGram g e u).det) := by
    intro e _ hse
    have hae : AEMeasurable e.symm
        ((volume.restrict e.target).withDensity
          (fun u => ENNReal.ofReal (Real.sqrt (chartGram g e u).det))) :=
      (e.continuousOn_symm.aemeasurable e.open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    unfold chartVolume
    rw [Measure.map_apply_of_aemeasurable hae hs]
    have hset : e.target ∩ e.symm ⁻¹' s = e '' s := by
      ext u; constructor
      · rintro ⟨hu, hus⟩; exact ⟨e.symm u, hus, e.right_inv hu⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e.map_source (hse hx), by simpa [e.left_inv (hse hx)] using hx⟩
    rw [withDensity_apply' _, lintegral_inter_of_restrict e.open_target.measurableSet, hset]
  rw [hmap e₁ he₁ hs₁, hmap e₂ he₂ hs₂]
  let S₂ := e₂ '' s
  have hS₂_sub : S₂ ⊆ e₂.target ∩ e₂.symm ⁻¹' e₁.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨e₂.map_source (hs₂ hx), by simpa [e₂.left_inv (hs₂ hx)] using hs₁ hx⟩
  have hS₂_meas : MeasurableSet S₂ := by
    convert measurableSet_chart_image e₂ hs using 1
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₂.map_source (hs₂ hx), by simpa [e₂.left_inv (hs₂ hx)] using hx⟩
    · rintro ⟨hu, hus⟩; exact ⟨e₂.symm u, hus, e₂.right_inv hu⟩
  have himg : (e₁ ∘ e₂.symm) '' S₂ = e₁ '' s := by
    ext u; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [e₂.left_inv (hs₂ hx)]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e₂ x, ⟨x, hx, rfl⟩, by simp [e₂.left_inv (hs₂ hx)]⟩
  have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
    e₂.continuousOn_symm.isOpen_inter_preimage e₂.open_target e₁.open_source
  have hfd : ∀ w ∈ S₂, HasFDerivWithinAt (e₁ ∘ e₂.symm) (fderiv ℝ (e₁ ∘ e₂.symm) w) S₂ w :=
    fun w hw => (((transition_contDiffOn he₁ he₂).contDiffAt
      (hopen.mem_nhds (hS₂_sub hw))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (e₁ ∘ e₂.symm) S₂ := by
    intro w₁ hw₁ w₂ hw₂ he
    have h1 := hS₂_sub hw₁; have h2 := hS₂_sub hw₂
    have hx : e₂.symm w₁ = e₂.symm w₂ := e₁.injOn h1.2 h2.2 he
    exact e₂.symm.injOn h1.1 h2.1 hx
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS₂_meas hfd hinj]
  refine setLIntegral_congr_fun hS₂_meas fun w hw => ?_
  rcases hw with ⟨x, hx, rfl⟩
  have hG := chartGram_transition g he₁ he₂ (hs₁ hx) (hs₂ hx)
  have hdet1 : 0 ≤ (chartGram g e₁ (e₁ x)).det :=
    le_of_lt (chartGram_posDef hg he₁ (e₁.map_source (hs₁ hx))).2.1
  have hsq : Real.sqrt (chartGram g e₂ (e₂ x)).det =
      |LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap| *
        Real.sqrt (chartGram g e₁ (e₁ x)).det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, linToMat_det]
    set d := LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap
    rw [mul_comm d, mul_assoc, ← sq, Real.sqrt_mul hdet1, Real.sqrt_sq_eq_abs, mul_comm]
  simp only [Function.comp_apply, e₂.left_inv (hs₂ hx), hsq,
    ENNReal.ofReal_mul (abs_nonneg _)]

private lemma innerForm2_in_chart {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    (β σ : DiffForm m 2 M) {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {u : Euc m} (hu : u ∈ e.target) :
    innerForm2 g β σ (e.symm u) =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
        (chartGram g e u)⁻¹ i k * (chartGram g e u)⁻¹ j l *
          (chartForm β e u) ![eVec i, eVec j] * (chartForm σ e u) ![eVec k, eVec l] := by
  let x := e.symm u
  have hx : x ∈ e.source := e.map_target hu
  have hux : e x = u := e.right_inv hu
  let e₀ := chartAt (Euc m) x
  have he₀ : e₀ ∈ atlas (Euc m) M := chart_mem_atlas (Euc m) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc m) x
  let J := linToMat (fderiv ℝ (e₀ ∘ e.symm) (e x))
  let matForm (η : DiffForm m 2 M) (c : OpenPartialHomeomorph M (Euc m)) :
      Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => (chartForm η c (c x)) ![eVec i, eVec j]
  have hmat : ∀ η : DiffForm m 2 M, matForm η e = Jᵀ * matForm η e₀ * J := fun η => by
    ext i j
    simp only [matForm, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      chartForm_transition η he₀ he hx₀ hx]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hfc : (fderiv ℝ (e₀ ∘ e.symm) (e x) ∘ ![eVec i, eVec j]) =
        ![fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i),
          fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec j)] := by funext a; fin_cases a <;> rfl
    rw [hfc]
    let B := chartForm η e₀ (e₀ x)
    let BL : Euc m →ₗ[ℝ] Euc m →ₗ[ℝ] ℝ := alt2Bilin B
    change BL (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i))
      (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec j)) = _
    rw [euc_expand (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i)),
        euc_expand (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec j))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, BL, J, linToMat, Matrix.of_apply]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by
      change (fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec j)).ofLp s *
          ((fderiv ℝ (e₀ ∘ e.symm) (e x) (eVec i)).ofLp r * B ![eVec r, eVec s]) = _
      dsimp only [B]; ring
  have htr : ∀ (Ginv B W : Matrix (Fin m) (Fin m) ℝ), Ginvᵀ = Ginv → Wᵀ = -W →
      ∑ i, ∑ j, ∑ k, ∑ l, Ginv i k * Ginv j l * B i j * W k l =
        -Matrix.trace (Ginv * B * Ginv * W) := by
    intro Ginv B W hGs hWs
    have hrhs : -Matrix.trace (Ginv * B * Ginv * W) =
        ∑ k, ∑ l, ∑ j, ∑ i, -(Ginv k i * B i j * Ginv j l * W l k) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
    rw [hrhs]
    trans ∑ i, ∑ k, ∑ j, ∑ l, Ginv i k * Ginv j l * B i j * W k l
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      trans ∑ j, ∑ i, ∑ l, Ginv i k * Ginv j l * B i j * W k l
      · exact Finset.sum_comm
      · trans ∑ j, ∑ l, ∑ i, Ginv i k * Ginv j l * B i j * W k l
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have h1 : Ginv k i = Ginv i k := congrFun (congrFun hGs i) k
          have h2 : W l k = -W k l := congrFun (congrFun hWs k) l
          rw [h1, h2]; ring
  have hskew : ∀ c : OpenPartialHomeomorph M (Euc m), (matForm σ c)ᵀ = -matForm σ c := fun c => by
    ext i j
    simp only [matForm, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    exact alt2_skew (chartForm σ c (c x)) (eVec i) (eVec j)
  have hGinv : (chartGram g e₀ (e₀ x))⁻¹ = J * (chartGram g e (e x))⁻¹ * Jᵀ :=
    (chartGram_inv_transition hg he₀ he hx₀ hx).symm
  change innerForm2 g β σ x = _; rw [← hux]
  change (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      (chartGram g e₀ (e₀ x))⁻¹ i k * (chartGram g e₀ (e₀ x))⁻¹ j l *
        matForm β e₀ i j * matForm σ e₀ k l =
    (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
      (chartGram g e (e x))⁻¹ i k * (chartGram g e (e x))⁻¹ j l *
        matForm β e i j * matForm σ e k l
  rw [htr _ _ _ (chartGram_posDef hg he₀ (e₀.map_source hx₀)).2.2.2.2.2 (hskew e₀),
      htr _ _ _ (chartGram_posDef hg he (e.map_source hx)).2.2.2.2.2 (hskew e)]
  congr 2
  set Ge := (chartGram g e (e x))⁻¹
  rw [hmat β, hmat σ, hGinv,
    show Ge * (Jᵀ * matForm β e₀ * J) * Ge * (Jᵀ * matForm σ e₀ * J) =
      (Ge * Jᵀ * matForm β e₀ * J * Ge * Jᵀ * matForm σ e₀) * J by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm _ J]
  simp only [Matrix.mul_assoc]

private lemma riemannianVolume_restrict {m : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M) :
    letI : MeasurableSpace M := borel M
    (riemannianVolume g).restrict e.source = chartVolume g e := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨S, hS_cnt, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : M => (chartAt (Euc m) x).source) (fun x => (chartAt (Euc m) x).open_source)
  have hS_univ : ⋃ x ∈ S, (chartAt (Euc m) x).source = Set.univ := by
    rw [hS_cov]; exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hempty : e.source = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ => by
      have : x ∈ ⋃ y ∈ (∅ : Set M), (chartAt (Euc m) y).source := hS_univ ▸ Set.mem_univ x
      simp at this
    have hte : e.target = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu => by
      have := e.map_target hu; rw [hempty] at this; exact this
    ext s hs; simp [hempty, chartVolume, hte]
  · obtain ⟨f, hf⟩ := hS_cnt.exists_eq_range hSne
    let U : ℕ → Set M := fun n => (chartAt (Euc m) (f n)).source
    let D : ℕ → Set M := disjointed U
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed U
    have hD_sub : ∀ n, D n ⊆ U n := disjointed_subset U
    have hD_meas : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed fun n => (chartAt (Euc m) (f n)).open_source.measurableSet
    have hD_univ : ⋃ n, D n = Set.univ := by
      rw [iUnion_disjointed]; ext x
      have : x ∈ ⋃ y ∈ S, (chartAt (Euc m) y).source := hS_univ ▸ Set.mem_univ x
      rw [hf] at this; simpa [U] using this
    let μ₀ : Measure M := Measure.sum fun n => (chartVolume g (chartAt (Euc m) (f n))).restrict (D n)
    have hchart_eq_inter : ∀ (c : OpenPartialHomeomorph M (Euc m)) (t : Set M),
        MeasurableSet t → chartVolume g c t = chartVolume g c (t ∩ c.source) := by
      intro c t ht
      have hae : AEMeasurable c.symm ((volume.restrict c.target).withDensity
          (fun u => ENNReal.ofReal (Real.sqrt (chartGram g c u).det))) :=
        (c.continuousOn_symm.aemeasurable c.open_target.measurableSet).mono_ac
          (withDensity_absolutelyContinuous _ _)
      have hz : chartVolume g c (t \ c.source) = 0 := by
        unfold chartVolume
        rw [Measure.map_apply_of_aemeasurable hae (ht.diff c.open_source.measurableSet),
          withDensity_apply' _, lintegral_inter_of_restrict c.open_target.measurableSet]
        have hem : c.target ∩ c.symm ⁻¹' (t \ c.source) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun u ⟨hu, h⟩ => h.2 (c.map_target hu)
        rw [hem, setLIntegral_empty]
      have hsplit : t = t ∩ c.source ∪ t \ c.source := (Set.inter_union_sdiff t c.source).symm
      conv_lhs => rw [hsplit]
      rw [measure_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
        (ht.diff c.open_source.measurableSet), hz,
        add_zero]
    have hsup_eq : riemannianVolume g = μ₀ := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨c, hc, rfl⟩
        rw [Measure.le_iff]; intro t ht
        have hpart : t = ⋃ n, t ∩ D n := by rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
        have hdisjt : Pairwise (Function.onFun Disjoint fun n => t ∩ D n) :=
          fun _ _ hij => (hD_disj hij).mono Set.inter_subset_right Set.inter_subset_right
        calc chartVolume g c t = ∑' n, chartVolume g c (t ∩ D n) := by
              conv_lhs => rw [hpart]; exact measure_iUnion hdisjt fun n => ht.inter (hD_meas n)
          _ = ∑' n, chartVolume g (chartAt (Euc m) (f n)) ((t ∩ D n) ∩ c.source) := by
              congr 1; ext n
              rw [hchart_eq_inter c (t ∩ D n) (ht.inter (hD_meas n))]
              exact chartVolume_overlap hg hc (chart_mem_atlas _ (f n))
                ((ht.inter (hD_meas n)).inter c.open_source.measurableSet)
                Set.inter_subset_right
                (Set.inter_subset_left.trans (Set.inter_subset_right.trans (hD_sub n)))
          _ ≤ ∑' n, chartVolume g (chartAt (Euc m) (f n)) (t ∩ D n) :=
              ENNReal.tsum_le_tsum fun _ => measure_mono Set.inter_subset_left
          _ = μ₀ t := by simp [μ₀, Measure.sum_apply _ ht, Measure.restrict_apply ht]
      · rw [Measure.le_iff]; intro t ht
        have hpart : t = ⋃ n, t ∩ D n := by rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
        have hdisjt : Pairwise (Function.onFun Disjoint fun n => t ∩ D n) :=
          fun _ _ hij => (hD_disj hij).mono Set.inter_subset_right Set.inter_subset_right
        calc μ₀ t = ∑' n, chartVolume g (chartAt (Euc m) (f n)) (t ∩ D n) := by
              simp [μ₀, Measure.sum_apply _ ht, Measure.restrict_apply ht]
          _ ≤ ∑' n, riemannianVolume g (t ∩ D n) :=
              ENNReal.tsum_le_tsum fun n =>
                (le_sSup (s := chartVolume g '' atlas (Euc m) M) ⟨chartAt (Euc m) (f n), chart_mem_atlas _ (f n), rfl⟩) (t ∩ D n)
          _ = riemannianVolume g t := by
              symm; conv_lhs => rw [hpart]; exact measure_iUnion hdisjt fun n => ht.inter (hD_meas n)
    rw [hsup_eq]; ext t ht
    rw [Measure.restrict_apply ht, Measure.sum_apply _ (ht.inter e.open_source.measurableSet),
      hchart_eq_inter e t ht]
    have hpart : t ∩ e.source = ⋃ n, (t ∩ e.source) ∩ D n := by
      rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
    have hdisjt : Pairwise (Function.onFun Disjoint fun n => (t ∩ e.source) ∩ D n) :=
      fun _ _ hij => (hD_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    conv_rhs => rw [hpart]
    rw [measure_iUnion hdisjt fun n => (ht.inter e.open_source.measurableSet).inter (hD_meas n)]
    congr 1; ext n
    rw [Measure.restrict_apply (ht.inter e.open_source.measurableSet)]
    exact chartVolume_overlap hg (chart_mem_atlas _ (f n)) he
      ((ht.inter e.open_source.measurableSet).inter (hD_meas n))
      (Set.inter_subset_right.trans (hD_sub n))
      (Set.inter_subset_left.trans Set.inter_subset_right)

private lemma integral_riemannianVolume_chart {m : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    (F : M → ℝ) (hFc : Continuous F) (hsupp : ∀ x, x ∉ e.source → F x = 0) :
    letI : MeasurableSpace M := borel M
    ∫ x, F x ∂riemannianVolume g =
      ∫ u in e.target, Real.sqrt (chartGram g e u).det * F (e.symm u) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm,
      riemannianVolume_restrict hg he]
  unfold chartVolume
  let ρ : Euc m → ENNReal := fun u => ENNReal.ofReal (Real.sqrt (chartGram g e u).det)
  have hρ_cont : ContinuousOn (fun u => Real.sqrt (chartGram g e u).det) e.target := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    simp only [Matrix.det_apply']
    exact continuousOn_finsetSum _ fun π _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => (hg.1 e he (π i) i).continuousOn)
  have hρ_meas : AEMeasurable ρ (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hρ_cont).aemeasurable e.open_target.measurableSet
  have hρ_lt : ∀ᵐ u ∂volume.restrict e.target, ρ u < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hae : AEMeasurable e.symm ((volume.restrict e.target).withDensity ρ) :=
    (e.continuousOn_symm.aemeasurable e.open_target.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [integral_map hae hFc.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hρ_meas hρ_lt]
  refine setIntegral_congr_fun e.open_target.measurableSet fun u _ => ?_
  simp [ρ, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul]


private noncomputable def chartW {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (g : MetricTensor m M) (σ : DiffForm m 2 M)
    (e : OpenPartialHomeomorph M (Euc m)) (u : Euc m) (p q : Fin m) : ℝ :=
  Real.sqrt (chartGram g e u).det *
    ∑ k : Fin m, ∑ l : Fin m,
      (chartGram g e u)⁻¹ p k * (chartGram g e u)⁻¹ q l *
        (chartForm σ e u) ![eVec k, eVec l]

private noncomputable def chartA {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (g : MetricTensor m M) (α : DiffForm m 1 M)
    (e : OpenPartialHomeomorph M (Euc m)) (u : Euc m) (q : Fin m) : ℝ :=
  Real.sqrt (chartGram g e u).det *
    ∑ j : Fin m, (chartGram g e u)⁻¹ q j * (chartForm α e u) ![eVec j]

private lemma chartGram_inv_contDiffOn {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M) :
    ContDiffOn ℝ ∞ (fun u => Real.sqrt (chartGram g e u).det) e.target ∧
    ∀ i j : Fin m, ContDiffOn ℝ ∞ (fun u => (chartGram g e u)⁻¹ i j) e.target := by
  have hdet_cd : ContDiffOn ℝ ∞ (fun u => (chartGram g e u).det) e.target := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun π _ => contDiffOn_const.mul
      (contDiffOn_finsetProd Finset.univ fun i _ => hg.1 e he (π i) i)
  have hdet_ne : ∀ u ∈ e.target, (chartGram g e u).det ≠ 0 :=
    fun u hu => ne_of_gt (chartGram_posDef hg he hu).2.1
  have hsq : ContDiffOn ℝ ∞ (fun u => Real.sqrt (chartGram g e u).det) e.target :=
    fun u hu => ((Real.contDiffAt_sqrt (hdet_ne u hu)).comp u
      (hdet_cd.contDiffAt (e.open_target.mem_nhds hu))).contDiffWithinAt
  refine ⟨hsq, fun i j => ?_⟩
  have hadj : ContDiffOn ℝ ∞ (fun u => (chartGram g e u).adjugate i j) e.target := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine ContDiffOn.sum fun π _ => contDiffOn_const.mul (contDiffOn_finsetProd Finset.univ fun r _ => ?_)
    simp only [Matrix.updateRow_apply]
    by_cases hr : π r = j
    · simp [hr]; exact contDiffOn_const
    · simp [hr]; exact hg.1 e he (π r) r
  have heq : Set.EqOn (fun u => (chartGram g e u)⁻¹ i j)
      (fun u => ((chartGram g e u).det)⁻¹ * (chartGram g e u).adjugate i j) e.target :=
    fun u _ => by dsimp only; rw [Matrix.inv_def, Ring.inverse_eq_inv]; rfl
  exact ((hdet_cd.inv hdet_ne).mul hadj).congr heq

private lemma chartW_smooth_skew {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {σ : DiffForm m 2 M} (hσ : IsSmoothForm σ)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M) :
    (∀ p q : Fin m, ContDiffOn ℝ ∞ (fun u => chartW g σ e u p q) e.target) ∧
    (∀ u p q, chartW g σ e u p q = -chartW g σ e u q p) := by
  obtain ⟨hsq, hinv⟩ := chartGram_inv_contDiffOn hg he
  refine ⟨fun p q => hsq.mul (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
    ((hinv p k).mul (hinv q l)).mul
      ((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ ![eVec k, eVec l]).contDiff.comp_contDiffOn
        (hσ e he))), fun u p q => ?_⟩
  simp only [chartW, ← mul_neg]; congr 1
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := alt2_skew (chartForm σ e u) (eVec k) (eVec l)
  linear_combination (chartGram g e u)⁻¹ p k * (chartGram g e u)⁻¹ q l * hs

private lemma chartA_smooth {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {α : DiffForm m 1 M} (hα : IsSmoothForm α)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M) (q : Fin m) :
    ContDiffOn ℝ ∞ (fun u => chartA g α e u q) e.target := by
  obtain ⟨hsq, hinv⟩ := chartGram_inv_contDiffOn hg he
  exact hsq.mul (ContDiffOn.sum fun j _ => (hinv q j).mul
    ((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ ![eVec j]).contDiff.comp_contDiffOn (hα e he)))

private lemma integral_partial_compactSupport {m : ℕ} (hm : 0 < m)
    {F : Euc m → ℝ} (hF : ContDiff ℝ ∞ F) {K : Set (Euc m)} (hK : IsCompact K)
    (hz : ∀ u, u ∉ K → F u = 0) (p : Fin m) :
    ∫ u : Euc m, fderiv ℝ F u (eVec p) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Euc (d + 1))
  let B : ℝ := max R 1 + 1
  have hB : 0 < B := by positivity
  let φL : (Fin (d + 1) → ℝ) →L[ℝ] Euc (d + 1) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap
  let Vf : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun x i => if i = p then F (φL x) else 0
  have hVf_cd : ContDiff ℝ ∞ Vf := by
    rw [contDiff_pi]; intro i
    by_cases hi : i = p
    · simp only [Vf, hi, ↓reduceIte]; exact hF.comp φL.contDiff
    · simp only [Vf, hi, ↓reduceIte]; exact contDiff_const
  have hF_far : ∀ u : Euc (d + 1), max R 1 ≤ ‖u‖ → F u = 0 := fun u hu =>
    hz u fun hm' => by
      have := hR hm'; simp [Metric.mem_ball] at this; linarith [le_max_left R 1]
  have hdiv : ∀ x : Fin (d + 1) → ℝ,
      ∑ i : Fin (d + 1), fderiv ℝ Vf x (Pi.single i 1) i = fderiv ℝ F (φL x) (eVec p) := by
    intro x
    have hterm : ∀ i : Fin (d + 1), fderiv ℝ Vf x (Pi.single i 1) i =
        if i = p then fderiv ℝ F (φL x) (eVec p) else 0 := fun i => by
      have hpr := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).hasFDerivAt.comp
        x (hVf_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have he : fderiv ℝ Vf x (Pi.single i 1) i =
          fderiv ℝ (fun z => Vf z i) x (Pi.single i 1) :=
        (congrArg (fun L => L (Pi.single i 1)) hpr).symm
      rw [he]
      by_cases hi : i = p
      · subst hi; simp only [Vf, ↓reduceIte]
        have hc := ((hF.differentiable (by simp) (φL x)).hasFDerivAt.comp x φL.hasFDerivAt).fderiv
        have hs : φL (Pi.single i 1) = eVec i := by ext j; simp [φL, eVec]
        have hc1 : fderiv ℝ (fun z => F (φL z)) x (Pi.single i 1) =
          fderiv ℝ F (φL x) (φL (Pi.single i 1)) := congrArg (fun L => L (Pi.single i 1)) hc
        rwa [hs] at hc1
      · simp [Vf, hi]
    simp [hterm]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → Euc (d + 1)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (d + 1))
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → Euc (d + 1)) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← hmp.integral_comp hemb (fun u => fderiv ℝ F u (eVec p))]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => (hdiv x).symm)) ?_
  let a : Fin (d + 1) → ℝ := fun _ => -B
  let b : Fin (d + 1) → ℝ := fun _ => B
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b) fun x hx => by
    rw [hdiv]
    simp only [Set.mem_Icc, Pi.le_def, not_and_or, not_forall, not_le, a, b] at hx
    have hbig : B ≤ ‖φL x‖ := by
      rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · have h1 : B ≤ |x i| := by rw [← abs_neg]; linarith [le_abs_self (-x i)]
        exact le_trans h1 (by simpa [φL] using PiLp.norm_apply_le (φL x) i)
      · have h1 : B ≤ |x i| := by linarith [le_abs_self (x i)]
        exact le_trans h1 (by simpa [φL] using PiLp.norm_apply_le (φL x) i)
    have hlt' : max R 1 < ‖φL x‖ := by dsimp [B] at hbig; linarith
    have hev : F =ᶠ[𝓝 (φL x)] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt'] with u hu
      exact hF_far u (le_of_lt hu)
    rw [hev.fderiv_eq]; simp]
  have hcont : Continuous (fun x => ∑ i : Fin (d + 1), fderiv ℝ Vf x (Pi.single i 1) i) :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℝ) i).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ (Pi.single i 1)).continuous.comp
          (hVf_cd.continuous_fderiv (by simp)))
  rw [integral_divergence_of_hasFDerivAt_off_countable a b
    (fun _ => by dsimp [a, b]; linarith) Vf (fderiv ℝ Vf) ∅ countable_empty
    hVf_cd.continuous.continuousOn
    (fun x _ => (hVf_cd.differentiable (by simp) x).hasFDerivAt)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hf1 : ∀ y : Fin d → ℝ, Vf (i.insertNth (b i) y) i = 0 := fun y => by
    have h1 : |(i.insertNth (b i) y : Fin (d + 1) → ℝ) i| ≤ ‖φL (i.insertNth (b i) y)‖ := by
      simpa [φL] using PiLp.norm_apply_le (φL (i.insertNth (b i) y)) i
    simp only [Fin.insertNth_apply_same, b, abs_of_pos hB] at h1
    have hz : F (φL (i.insertNth (b i) y)) = 0 := hF_far _ (by dsimp [B] at h1; linarith)
    simp [Vf, hz]
  have hf2 : ∀ y : Fin d → ℝ, Vf (i.insertNth (a i) y) i = 0 := fun y => by
    have h1 : |(i.insertNth (a i) y : Fin (d + 1) → ℝ) i| ≤ ‖φL (i.insertNth (a i) y)‖ := by
      simpa [φL] using PiLp.norm_apply_le (φL (i.insertNth (a i) y)) i
    simp only [Fin.insertNth_apply_same, a, abs_neg, abs_of_pos hB] at h1
    have hz : F (φL (i.insertNth (a i) y)) = 0 := hF_far _ (by dsimp [B] at h1; linarith)
    simp [Vf, hz]
  simp [hf1, hf2]

private lemma integrableOn_of_compact_in_open {m : ℕ} {U K : Set (Euc m)}
    (hUo : IsOpen U) (hKc : IsCompact K) (hKU : K ⊆ U)
    {f : Euc m → ℝ} (hf : ContinuousOn f U) (hz : ∀ u ∈ U, u ∉ K → f u = 0) :
    IntegrableOn f U := by
  rw [← integrable_indicator_iff hUo.measurableSet]
  have heq : U.indicator f = K.indicator f := by
    funext u
    by_cases huk : u ∈ K
    · simp [huk, hKU huk]
    · by_cases hu : u ∈ U
      · simp [huk, hu, hz u hu huk]
      · simp [huk, hu]
  rw [heq, integrable_indicator_iff hKc.isClosed.measurableSet]
  exact (hf.mono hKU).integrableOn_compact hKc

private lemma continuous_innerForm1 {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {φ α : DiffForm m 1 M} (hφ : IsSmoothForm φ) (hα : IsSmoothForm α) :
    Continuous (innerForm1 g φ α) := by
  rw [continuous_iff_continuousAt]; intro x
  let e₀ := chartAt (Euc m) x
  have he₀ : e₀ ∈ atlas (Euc m) M := chart_mem_atlas (Euc m) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc m) x
  have hev : innerForm1 g φ α =ᶠ[𝓝 x] fun y =>
      ∑ i, ∑ j, (chartGram g e₀ (e₀ y))⁻¹ i j *
        (chartForm φ e₀ (e₀ y)) ![eVec i] * (chartForm α e₀ (e₀ y)) ![eVec j] := by
    filter_upwards [e₀.open_source.mem_nhds hx₀] with y hy
    have h := innerForm1_in_chart hg φ α he₀ (e₀.map_source hy)
    change innerForm1 g φ α (e₀.symm (e₀ y)) = _ at h
    rwa [e₀.left_inv hy] at h
  have hce : ContinuousAt e₀ x := e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds hx₀)
  have hu' := e₀.open_target.mem_nhds (e₀.map_source hx₀)
  have hinv := (chartGram_inv_contDiffOn hg he₀).2
  exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((((hinv i j).continuousOn.continuousAt hu').comp hce).mul
      ((((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ ![eVec i]).continuous.comp_continuousOn
        (hφ e₀ he₀).continuousOn).continuousAt hu').comp hce)).mul
      ((((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ ![eVec j]).continuous.comp_continuousOn
        (hα e₀ he₀).continuousOn).continuousAt hu').comp hce)).congr' hev.symm

private lemma continuous_innerForm2 {m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {η σ : DiffForm m 2 M} (hη : IsSmoothForm η) (hσ : IsSmoothForm σ) :
    Continuous (innerForm2 g η σ) := by
  rw [continuous_iff_continuousAt]; intro x
  let e₀ := chartAt (Euc m) x
  have he₀ : e₀ ∈ atlas (Euc m) M := chart_mem_atlas (Euc m) x
  have hx₀ : x ∈ e₀.source := mem_chart_source (Euc m) x
  have hev : innerForm2 g η σ =ᶠ[𝓝 x] fun y =>
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ k, ∑ l,
        (chartGram g e₀ (e₀ y))⁻¹ i k * (chartGram g e₀ (e₀ y))⁻¹ j l *
          (chartForm η e₀ (e₀ y)) ![eVec i, eVec j] *
          (chartForm σ e₀ (e₀ y)) ![eVec k, eVec l] := by
    filter_upwards [e₀.open_source.mem_nhds hx₀] with y hy
    have h := innerForm2_in_chart hg η σ he₀ (e₀.map_source hy)
    change innerForm2 g η σ (e₀.symm (e₀ y)) = _ at h
    rwa [e₀.left_inv hy] at h
  have hce : ContinuousAt e₀ x := e₀.continuousOn.continuousAt (e₀.open_source.mem_nhds hx₀)
  have hu' := e₀.open_target.mem_nhds (e₀.map_source hx₀)
  have hinv := (chartGram_inv_contDiffOn hg he₀).2
  exact (continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun l _ =>
      (((((hinv i k).continuousOn.continuousAt hu').comp hce).mul
        (((hinv j l).continuousOn.continuousAt hu').comp hce)).mul
        ((((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ ![eVec i, eVec j]).continuous.comp_continuousOn
          (hη e₀ he₀).continuousOn).continuousAt hu').comp hce)).mul
        ((((ContinuousAlternatingMap.apply ℝ (Euc m) ℝ ![eVec k, eVec l]).continuous.comp_continuousOn
          (hσ e₀ he₀).continuousOn).continuousAt hu').comp hce))).congr' hev.symm

private lemma codifferential_local_pde {m : ℕ} (hm2 : 2 ≤ m)
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euc m) M] [IsManifold (𝓡 m) ∞ M]
    {g : MetricTensor m M} (hg : IsRiemannianMetric g)
    {σ : DiffForm m 2 M} (hσ : IsSmoothForm σ)
    {α : DiffForm m 1 M} (hcod : IsCodifferential g σ α)
    {e : OpenPartialHomeomorph M (Euc m)} (he : e ∈ atlas (Euc m) M)
    {u₀ : Euc m} (hu₀ : u₀ ∈ e.target) (q₀ : Fin m) :
    chartA g α e u₀ q₀ =
      -∑ p : Fin m, fderiv ℝ (fun u => chartW g σ e u p q₀) u₀ (eVec p) := by
  have hα := hcod.1
  obtain ⟨hW_cd, _⟩ := chartW_smooth_skew hg hσ he
  let H : Euc m → ℝ := fun u =>
    chartA g α e u q₀ + ∑ p : Fin m, fderiv ℝ (fun z => chartW g σ e z p q₀) u (eVec p)
  have hH_cont : ContinuousOn H e.target :=
    (chartA_smooth hg hα he q₀).continuousOn.add (continuousOn_finsetSum _ fun p _ u hu =>
      ((ContinuousLinearMap.apply ℝ ℝ (eVec p)).continuous.continuousAt.comp
        (((hW_cd p q₀).contDiffAt (e.open_target.mem_nhds hu)).continuousAt_fderiv
          (by simp))).continuousWithinAt)
  have hint0 : ∀ {δ : ℝ}, 0 < δ → Metric.closedBall u₀ δ ⊆ e.target →
      ∀ (ψ : Euc m → ℝ), ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Metric.closedBall u₀ δ →
        ∫ u in e.target, ψ u * H u = 0 := by
    intro δ _ hδ_sub ψ hψ hψ_sub
    let dq₀ : Euc m [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ (Euc m) ℝ 0 (EuclideanSpace.proj q₀)
    have hdq₀ : ∀ i : Fin m, dq₀ ![eVec i] = if i = q₀ then 1 else 0 := fun i => by
      simp [dq₀, eVec_apply, eq_comm]
    let φ : DiffForm m 1 M := fun x =>
      open Classical in if x ∈ e.source then ψ (e x) • dq₀.compContinuousLinearMap (mfderiv (𝓡 m) (𝓡 m) e x) else 0
    have hK_src : IsCompact (e.symm '' Metric.closedBall u₀ δ) :=
      (isCompact_closedBall u₀ δ).image_of_continuousOn (e.continuousOn_symm.mono hδ_sub)
    have hφ_zero_out : ∀ x, x ∉ e.symm '' Metric.closedBall u₀ δ → φ x = 0 := fun x hx => by
      by_cases hxs : x ∈ e.source
      · simp [φ, hxs, image_eq_zero_of_notMem_tsupport fun hm => hx ⟨e x, hψ_sub hm, e.left_inv hxs⟩]
      · simp [φ, hxs]
    have hφ_chart : ∀ u ∈ e.target, chartForm φ e u = ψ u • dq₀ := fun u hu => by
      have hx : e.symm u ∈ e.source := e.map_target hu
      ext v
      have hφu : φ (e.symm u) =
          ψ u • dq₀.compContinuousLinearMap (mfderiv (𝓡 m) (𝓡 m) e (e.symm u)) := by
        simp only [φ, if_pos hx, e.right_inv hu]
      change φ (e.symm u) (fun r => mfderiv (𝓡 m) (𝓡 m) e.symm u (v r)) = ψ u * dq₀ v
      rw [hφu]
      change ψ u * dq₀ (fun r => mfderiv (𝓡 m) (𝓡 m) e (e.symm u)
        (mfderiv (𝓡 m) (𝓡 m) e.symm u (v r))) = ψ u * dq₀ v
      congr 2; funext r
      have hinv := (chart_mfderiv_left_inv he hx).1
      rw [e.right_inv hu] at hinv
      exact congrArg (fun L => L (v r)) hinv
    have hφ_sm : IsSmoothForm φ := isSmoothForm_of_atlas fun x => by
      let e₀ := chartAt (Euc m) x
      have he₀ := chart_mem_atlas (Euc m) x
      have hx₀ := mem_chart_source (Euc m) x
      by_cases hxs : x ∈ e.source
      · have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' e.source) :=
          e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target e.open_source
        have hmem : e₀ x ∈ e₀.target ∩ e₀.symm ⁻¹' e.source :=
          ⟨e₀.map_source hx₀, by simpa [e₀.left_inv hx₀] using hxs⟩
        have hev : chartForm φ e₀ =ᶠ[𝓝 (e₀ x)] fun w =>
            (ψ ((e ∘ e₀.symm) w) • dq₀).compContinuousLinearMap (fderiv ℝ (e ∘ e₀.symm) w) := by
          filter_upwards [hopen.mem_nhds hmem] with w hw
          have ht := chartForm_transition φ he he₀ hw.2 (e₀.map_target hw.1)
          change chartForm φ e₀ (e₀ (e₀.symm w)) = _ at ht
          rw [e₀.right_inv hw.1, hφ_chart (e (e₀.symm w)) (e.map_source hw.2)] at ht
          exact ht
        have htau : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ x) :=
          (transition_contDiffOn he he₀).contDiffAt (hopen.mem_nhds hmem)
        exact (contDiffAt_compCLM_alt ((hψ.contDiffAt.comp (e₀ x) htau).smul contDiffAt_const)
          (htau.fderiv_right (by simp))).congr_of_eventuallyEq hev
      · have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' (e.symm '' Metric.closedBall u₀ δ)ᶜ) :=
          e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hK_src.isClosed.isOpen_compl
        have hev : chartForm φ e₀ =ᶠ[𝓝 (e₀ x)] 0 := by
          filter_upwards [hopen.mem_nhds ⟨e₀.map_source hx₀, fun hm => by
            rw [e₀.left_inv hx₀] at hm
            rcases hm with ⟨u, hu, rfl⟩; exact hxs (e.map_target (hδ_sub hu))⟩] with w hw
          ext v; change φ (e₀.symm w) _ = 0; rw [hφ_zero_out _ hw.2]; rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hφ_comp : IsCompact (closure {x : M | φ x ≠ 0}) :=
      hK_src.of_isClosed_subset isClosed_closure
        (closure_minimal (fun x hx => by_contra fun h => hx (hφ_zero_out x h)) hK_src.isClosed)
    have hadj := hcod.2 φ hφ_sm hφ_comp
    have hsupp1 : ∀ x, x ∉ e.source → innerForm1 g φ α x = 0 := fun x hx => by
      have hφx : φ x = 0 := by simp [φ, hx]
      have hcf : ∀ i, chartForm φ (chartAt (Euc m) x) (chartAt (Euc m) x x)
          ![EuclideanSpace.single i 1] = 0 := fun i => by
        change φ ((chartAt (Euc m) x).symm (chartAt (Euc m) x x)) _ = 0
        rw [(chartAt (Euc m) x).left_inv (mem_chart_source _ x), hφx]; rfl
      simp [innerForm1, hcf]
    have hsupp2 : ∀ x, x ∉ e.source → innerForm2 g (manifoldExtDeriv φ) σ x = 0 := fun x hx => by
      let e₀ := chartAt (Euc m) x
      have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' (e.symm '' Metric.closedBall u₀ δ)ᶜ) :=
        e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hK_src.isClosed.isOpen_compl
      have hev : chartForm φ e₀ =ᶠ[𝓝 (e₀ x)] 0 := by
        filter_upwards [hopen.mem_nhds ⟨e₀.map_source (mem_chart_source _ x), fun hm => by
          rw [e₀.left_inv (mem_chart_source _ x)] at hm
          rcases hm with ⟨u, hu, rfl⟩; exact hx (e.map_target (hδ_sub hu))⟩] with w hw
        ext v; change φ (e₀.symm w) _ = 0; rw [hφ_zero_out _ hw.2]; rfl
      have hd0 : manifoldExtDeriv φ x = 0 := by
        have hed : extDeriv (chartForm φ e₀) (e₀ x) = 0 := by
          rw [hev.extDeriv_eq]; ext w
          simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
        ext v; change (extDeriv (chartForm φ e₀) (e₀ x)) _ = 0; rw [hed]; rfl
      have hcf : ∀ i j, chartForm (manifoldExtDeriv φ) (chartAt (Euc m) x)
          (chartAt (Euc m) x x) ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] = 0 :=
        fun i j => by
          change manifoldExtDeriv φ (e₀.symm (e₀ x)) _ = 0
          rw [e₀.left_inv (mem_chart_source _ x), hd0]; rfl
      simp [innerForm2, hcf]
    have hcont_if1 : Continuous (innerForm1 g φ α) := continuous_innerForm1 hg hφ_sm hα
    have hcont_if2 : Continuous (innerForm2 g (manifoldExtDeriv φ) σ) :=
      continuous_innerForm2 hg (isSmoothForm_extDeriv hφ_sm) hσ
    let _ : MeasurableSpace M := borel M
    rw [integral_riemannianVolume_chart hg he _ hcont_if2 hsupp2,
        integral_riemannianVolume_chart hg he _ hcont_if1 hsupp1] at hadj
    have hrhs : ∫ u in e.target, Real.sqrt (chartGram g e u).det * innerForm1 g φ α (e.symm u) =
        ∫ u in e.target, ψ u * chartA g α e u q₀ :=
      setIntegral_congr_fun e.open_target.measurableSet fun u hu => by
        rw [innerForm1_in_chart hg φ α he hu, hφ_chart u hu]
        have hsum1 : ∑ i, ∑ j, (chartGram g e u)⁻¹ i j *
            (ψ u * if i = q₀ then 1 else 0) * (chartForm α e u) ![eVec j] =
            ψ u * ∑ j, (chartGram g e u)⁻¹ q₀ j * (chartForm α e u) ![eVec j] := by
          rw [Finset.sum_eq_single q₀
            (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi])
            (fun h => absurd (Finset.mem_univ q₀) h)]
          simp only [↓reduceIte, mul_one, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdq₀, chartA]
        rw [hsum1]; ring
    have hlhs : ∫ u in e.target,
          Real.sqrt (chartGram g e u).det * innerForm2 g (manifoldExtDeriv φ) σ (e.symm u) =
        ∫ u in e.target, ∑ p : Fin m, fderiv ℝ ψ u (eVec p) * chartW g σ e u p q₀ :=
      setIntegral_congr_fun e.open_target.measurableSet fun u hu => by
        rw [innerForm2_in_chart hg (manifoldExtDeriv φ) σ he hu, chartForm_extDeriv hφ_sm he hu]
        have hev : chartForm φ e =ᶠ[𝓝 u] fun z => ψ z • dq₀ := by
          filter_upwards [e.open_target.mem_nhds hu] with z hz; exact hφ_chart z hz
        have hdφ : ∀ i j : Fin m, extDeriv (chartForm φ e) u ![eVec i, eVec j] =
            fderiv ℝ ψ u (eVec i) * (if j = q₀ then 1 else 0) -
            fderiv ℝ ψ u (eVec j) * (if i = q₀ then 1 else 0) := fun i j => by
          rw [hev.extDeriv_eq,
            extDeriv_apply ((hψ.differentiable (by simp) u).smul (differentiableAt_const _))
              ![eVec i, eVec j], Fin.sum_univ_two]
          have hr0 : Fin.removeNth (0 : Fin 2) ![eVec i, eVec j] = ![eVec j] := by
            funext r; fin_cases r; rfl
          have hr1 : Fin.removeNth (1 : Fin 2) ![eVec i, eVec j] = ![eVec i] := by
            funext r; fin_cases r; rfl
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
            hr0, hr1, Matrix.cons_val_zero, Matrix.cons_val_one,
            ContinuousAlternatingMap.smul_apply, smul_eq_mul, hdq₀]
          have hm1 := ((hψ.differentiable (by simp) u).hasFDerivAt.mul_const
            (if j = q₀ then (1 : ℝ) else 0)).fderiv
          have hm2 := ((hψ.differentiable (by simp) u).hasFDerivAt.mul_const
            (if i = q₀ then (1 : ℝ) else 0)).fderiv
          rw [hm1, hm2]
          by_cases hj : j = q₀ <;> by_cases hi : i = q₀ <;> simp [hj, hi, sub_eq_add_neg]
        simp_rw [hdφ, chartW, mul_sub, sub_mul, Finset.sum_sub_distrib]
        have ha : ∑ i, ∑ j, ∑ k, ∑ l,
            (chartGram g e u)⁻¹ i k * (chartGram g e u)⁻¹ j l *
              (fderiv ℝ ψ u (eVec i) * (if j = q₀ then 1 else 0)) *
              (chartForm σ e u) ![eVec k, eVec l] =
            ∑ p, fderiv ℝ ψ u (eVec p) * ∑ k, ∑ l,
              (chartGram g e u)⁻¹ p k * (chartGram g e u)⁻¹ q₀ l *
                (chartForm σ e u) ![eVec k, eVec l] :=
          Finset.sum_congr rfl fun p _ => by
            rw [Finset.sum_eq_single q₀
              (fun j _ hj => by simp [hj])
              (fun h => absurd (Finset.mem_univ q₀) h)]
            simp only [↓reduceIte, mul_one, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        have hb : ∑ i, ∑ j, ∑ k, ∑ l,
            (chartGram g e u)⁻¹ i k * (chartGram g e u)⁻¹ j l *
              (fderiv ℝ ψ u (eVec j) * (if i = q₀ then 1 else 0)) *
              (chartForm σ e u) ![eVec k, eVec l] =
            -(∑ p, fderiv ℝ ψ u (eVec p) * ∑ k, ∑ l,
              (chartGram g e u)⁻¹ p k * (chartGram g e u)⁻¹ q₀ l *
                (chartForm σ e u) ![eVec k, eVec l]) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single q₀
            (fun i _ hi => by simp [hi])
            (fun h => absurd (Finset.mem_univ q₀) h)]
          simp only [↓reduceIte, mul_one]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hs := alt2_skew (chartForm σ e u) (eVec l) (eVec k)
          linear_combination fderiv ℝ ψ u (eVec p) *
            (chartGram g e u)⁻¹ p k * (chartGram g e u)⁻¹ q₀ l * hs
        rw [ha, hb, sub_neg_eq_add, ← two_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlhs, hrhs] at hadj
    have hibp : ∀ p : Fin m,
        ∫ u in e.target, (fderiv ℝ ψ u (eVec p) * chartW g σ e u p q₀ +
          ψ u * fderiv ℝ (fun z => chartW g σ e z p q₀) u (eVec p)) = 0 := fun p => by
      let Fp : Euc m → ℝ := fun u => open Classical in if u ∈ e.target then ψ u * chartW g σ e u p q₀ else 0
      have hFp_zero : ∀ u, u ∉ Metric.closedBall u₀ δ → Fp u = 0 := fun u hu => by
        by_cases hut : u ∈ e.target
        · simp [Fp, hut, image_eq_zero_of_notMem_tsupport fun hm => hu (hψ_sub hm)]
        · simp [Fp, hut]
      have hFp_cd : ContDiff ℝ ∞ Fp := by
        rw [contDiff_iff_contDiffAt]; intro u
        by_cases hu : u ∈ e.target
        · have hev : Fp =ᶠ[𝓝 u] fun z => ψ z * chartW g σ e z p q₀ := by
            filter_upwards [e.open_target.mem_nhds hu] with z hz; simp [Fp, hz]
          exact (hψ.contDiffAt.mul ((hW_cd p q₀).contDiffAt
            (e.open_target.mem_nhds hu))).congr_of_eventuallyEq hev
        · have hev : Fp =ᶠ[𝓝 u] 0 := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
              fun hm => hu (hδ_sub hm)] with z hz
            exact hFp_zero z hz
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hFp_d : ∀ u ∈ e.target, fderiv ℝ Fp u (eVec p) =
          fderiv ℝ ψ u (eVec p) * chartW g σ e u p q₀ +
            ψ u * fderiv ℝ (fun z => chartW g σ e z p q₀) u (eVec p) := fun u hu => by
        have hev : Fp =ᶠ[𝓝 u] fun z => ψ z * chartW g σ e z p q₀ := by
          filter_upwards [e.open_target.mem_nhds hu] with z hz; simp [Fp, hz]
        have hdW := ((hW_cd p q₀).contDiffAt (e.open_target.mem_nhds hu)).differentiableAt (by simp)
        rw [hev.fderiv_eq]
        have hmul := ((hψ.differentiable (by simp) u).hasFDerivAt.mul hdW.hasFDerivAt).fderiv
        change fderiv ℝ (ψ * fun z => chartW g σ e z p q₀) u (eVec p) = _
        rw [hmul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring
      have hFp_out : ∀ u, u ∉ e.target → fderiv ℝ Fp u (eVec p) = 0 := fun u hu => by
        have hev : Fp =ᶠ[𝓝 u] 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            fun hm => hu (hδ_sub hm)] with z hz
          exact hFp_zero z hz
        rw [hev.fderiv_eq]; simp
      rw [← setIntegral_congr_fun e.open_target.measurableSet hFp_d,
          setIntegral_eq_integral_of_forall_compl_eq_zero hFp_out]
      exact integral_partial_compactSupport (by omega) hFp_cd (isCompact_closedBall u₀ δ) hFp_zero p
    have hint_t : ∀ p : Fin m,
        IntegrableOn (fun u => fderiv ℝ ψ u (eVec p) * chartW g σ e u p q₀) e.target ∧
        IntegrableOn (fun u => ψ u * fderiv ℝ (fun z => chartW g σ e z p q₀) u (eVec p)) e.target :=
      fun p => ⟨integrableOn_of_compact_in_open e.open_target (isCompact_closedBall u₀ δ) hδ_sub
        (((ContinuousLinearMap.apply ℝ ℝ (eVec p)).continuous.comp
          (hψ.continuous_fderiv (by simp))).continuousOn.mul (hW_cd p q₀).continuousOn)
        (fun u _ hnot => by
          have hev : ψ =ᶠ[𝓝 u] 0 := by
            filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport fun hm => hz (hψ_sub hm)
          simp [hev.fderiv_eq]),
        integrableOn_of_compact_in_open e.open_target (isCompact_closedBall u₀ δ) hδ_sub
          (hψ.continuous.continuousOn.mul fun u hu =>
            ((ContinuousLinearMap.apply ℝ ℝ (eVec p)).continuous.continuousAt.comp
              (((hW_cd p q₀).contDiffAt (e.open_target.mem_nhds hu)).continuousAt_fderiv
                (by simp))).continuousWithinAt)
          (fun u _ hnot => by simp [image_eq_zero_of_notMem_tsupport fun hm => hnot (hψ_sub hm)])⟩
    have hiA : IntegrableOn (fun u => ψ u * chartA g α e u q₀) e.target :=
      integrableOn_of_compact_in_open e.open_target (isCompact_closedBall u₀ δ) hδ_sub
        (hψ.continuous.continuousOn.mul (chartA_smooth hg hα he q₀).continuousOn)
        (fun u _ hnot => by simp [image_eq_zero_of_notMem_tsupport fun hm => hnot (hψ_sub hm)])
    have hiS : IntegrableOn (fun u => ψ u * ∑ p : Fin m,
        fderiv ℝ (fun z => chartW g σ e z p q₀) u (eVec p)) e.target := by
      simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ fun p _ => (hint_t p).2
    have hsum0 : (∫ u in e.target, ∑ p, fderiv ℝ ψ u (eVec p) * chartW g σ e u p q₀) +
        (∫ u in e.target, ψ u * ∑ p, fderiv ℝ (fun z => chartW g σ e z p q₀) u (eVec p)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun p _ => (hint_t p).1,
          integral_finsetSum _ fun p _ => (hint_t p).2, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ => by
        rw [← integral_add (hint_t p).1 (hint_t p).2]; exact hibp p
    simp_rw [H, mul_add]; rw [integral_add hiA hiS]; linarith
  suffices h0 : H u₀ = 0 by dsimp only [H] at h0; linarith
  by_contra hne
  let s : ℝ := open Classical in if 0 < H u₀ then 1 else -1
  have hsH : 0 < s * H u₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [s, not_lt.mpr (le_of_lt hlt)]; linarith
    · simp [s, hgt]
  have hs_cont : ContinuousOn (fun u => s * H u) e.target := continuousOn_const.mul hH_cont
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds hu₀)
      ((hs_cont.continuousAt (e.open_target.mem_nhds hu₀)).eventually (lt_mem_nhds hsH)))
  let δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hδ_sub : Metric.closedBall u₀ δ ⊆ e.target :=
    fun u hu => (hr (Metric.closedBall_subset_ball (half_lt_self hr_pos) hu)).1
  have hδ_pos' : ∀ u ∈ Metric.closedBall u₀ δ, 0 < s * H u :=
    fun u hu => (hr (Metric.closedBall_subset_ball (half_lt_self hr_pos) hu)).2
  let bf : ContDiffBump u₀ := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hts : tsupport (bf : Euc m → ℝ) ⊆ Metric.closedBall u₀ δ := by rw [bf.tsupport_eq]
  have hz : ∫ u in e.target, (bf : Euc m → ℝ) u * (s * H u) = 0 := by
    have h1 := congrArg (s * ·) (hint0 hδ_pos hδ_sub bf bf.contDiff hts)
    simp only [mul_zero, ← integral_const_mul] at h1
    exact (setIntegral_congr_fun e.open_target.measurableSet fun u _ => by ring).trans h1
  have hnn : ∀ u ∈ e.target, 0 ≤ (bf : Euc m → ℝ) u * (s * H u) := fun u _ => by
    by_cases hub : u ∈ Metric.closedBall u₀ δ
    · exact mul_nonneg bf.nonneg (le_of_lt (hδ_pos' u hub))
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hub (hts hm)]
  have hbc : ContinuousOn (fun u => (bf : Euc m → ℝ) u * (s * H u)) e.target :=
    (bf.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn.mul hs_cont
  have hbi : IntegrableOn (fun u => (bf : Euc m → ℝ) u * (s * H u)) e.target :=
    integrableOn_of_compact_in_open e.open_target (isCompact_closedBall u₀ δ) hδ_sub hbc
      fun u _ hnot => by simp [image_eq_zero_of_notMem_tsupport fun hm => hnot (hts hm)]
  have hu0_p : 0 < (bf : Euc m → ℝ) u₀ * (s * H u₀) := by
    rw [bf.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt (half_pos hδ_pos))), one_mul]
    exact hsH
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds hu₀) ((hbc.continuousAt (e.open_target.mem_nhds hu₀)).eventually (lt_mem_nhds hu0_p)))
  have hpos_int : 0 < ∫ u in e.target, (bf : Euc m → ℝ) u * (s * H u) :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' e.open_target.measurableSet).mpr (Eventually.of_forall hnn)) hbi).mpr
      (lt_of_lt_of_le (Metric.measure_ball_pos volume u₀ hε_pos)
        (measure_mono fun u hu => ⟨ne_of_gt (hε hu).2, (hε hu).1⟩))
  linarith

private noncomputable def detAlt (m : ℕ) : Euc m [⋀^Fin m]→L[ℝ] ℝ :=
  let A0 : Euc m [⋀^Fin m]→ₗ[ℝ] ℝ :=
    (Matrix.detRowAlternating : (Fin m → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ).compLinearMap
      (EuclideanSpace.equiv (Fin m) ℝ).toLinearMap
  { toAlternatingMap := A0
    cont := by
      have hc : Continuous (fun v : Fin m → Euc m => (colsMat v).det) := by
        simp only [Matrix.det_apply', colsMat, Matrix.of_apply]
        exact continuous_finsetSum _ fun π _ => continuous_const.mul
          (continuous_finsetProd _ fun i _ =>
            (EuclideanSpace.proj (π i)).continuous.comp (continuous_apply i))
      have heq : (fun v : Fin m → Euc m => A0 v) = fun v => (colsMat v).det :=
        funext fun v => by
          have h1 : A0 v = (Matrix.of fun j i => (v j).ofLp i).det := by
            simp [A0, Matrix.detRowAlternating]; rfl
          rw [h1, ← Matrix.det_transpose]; rfl
      change Continuous fun v => A0 v
      rwa [heq] }

private lemma detAlt_apply {m : ℕ} (v : Fin m → Euc m) :
    detAlt m v = (colsMat v).det := by
  have h1 : detAlt m v = (Matrix.of fun j i => (v j).ofLp i).det := by
    change ((Matrix.detRowAlternating : (Fin m → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ).compLinearMap _) v = _
    simp [Matrix.detRowAlternating]; rfl
  rw [h1, ← Matrix.det_transpose]; rfl

private noncomputable def curry1 {d : ℕ} (a : Euc (d + 2)) :
    Euc (d + 2) [⋀^Fin (d + 1)]→L[ℝ] ℝ :=
  (detAlt (d + 2)).curryLeft a

private noncomputable def curry2 {d : ℕ} (a b : Euc (d + 2)) :
    Euc (d + 2) [⋀^Fin d]→L[ℝ] ℝ :=
  ((detAlt (d + 2)).curryLeft a).curryLeft b

private lemma curry1_comp {d : ℕ} (J : Euc (d + 2) →L[ℝ] Euc (d + 2))
    (a : Euc (d + 2)) (v : Fin (d + 1) → Euc (d + 2)) :
    curry1 (J a) (J ∘ v) = LinearMap.det J.toLinearMap * curry1 a v := by
  change detAlt (d + 2) (Matrix.vecCons (J a) (J ∘ v)) = _
  have hcons : Matrix.vecCons (J a) (J ∘ v) = fun i => J (Matrix.vecCons a v i) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [hcons, detAlt_apply, colsMat_comp, Matrix.det_mul, linToMat_det, ← detAlt_apply]; rfl

private lemma curry2_comp {d : ℕ} (J : Euc (d + 2) →L[ℝ] Euc (d + 2))
    (a b : Euc (d + 2)) (v : Fin d → Euc (d + 2)) :
    curry2 (J a) (J b) (J ∘ v) = LinearMap.det J.toLinearMap * curry2 a b v := by
  change detAlt (d + 2) (Matrix.vecCons (J a) (Matrix.vecCons (J b) (J ∘ v))) = _
  have hcons : Matrix.vecCons (J a) (Matrix.vecCons (J b) (J ∘ v)) =
      fun i => J (Matrix.vecCons a (Matrix.vecCons b v) i) :=
    funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  rw [hcons, detAlt_apply, colsMat_comp, Matrix.det_mul, linToMat_det, ← detAlt_apply]; rfl

private noncomputable def sgnChart {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    (σ : DiffForm (d + 2) 2 M) (e : OpenPartialHomeomorph M (Euc (d + 2)))
    (u : Euc (d + 2)) : ℝ :=
  open Classical in if 0 < topWedge n hm (chartForm σ e u) eVec then 1 else -1

private lemma sgnChart_locallyConst_and_trans {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    [IsManifold (𝓡 (d + 2)) ∞ M]
    {σ : DiffForm (d + 2) 2 M} (hσ : IsSymplecticForm σ) :
    (∀ e ∈ atlas (Euc (d + 2)) M, ∀ u ∈ e.target,
      sgnChart hm σ e =ᶠ[𝓝 u] fun _ => sgnChart hm σ e u) ∧
    (∀ {e₁ e₂}, e₁ ∈ atlas (Euc (d + 2)) M → e₂ ∈ atlas (Euc (d + 2)) M →
      ∀ {x}, x ∈ e₁.source → x ∈ e₂.source →
        sgnChart hm σ e₂ (e₂ x) *
          |LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap| =
        sgnChart hm σ e₁ (e₁ x) *
          LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap) := by
  have hne : ∀ e ∈ atlas (Euc (d + 2)) M, ∀ u ∈ e.target,
      topWedge n hm (chartForm σ e u) eVec ≠ 0 := fun e he u hu =>
    topWedge_eVec_ne_zero hm _ fun v hv => by
      have hdv : mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u v ≠ 0 := fun h0 => hv <| by
        have hinv := (chart_mfderiv_left_inv he (e.map_target hu)).1
        rw [e.right_inv hu] at hinv
        have h1 : mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e (e.symm u)
            (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u v) = v := congrArg (fun L => L v) hinv
        rw [h0, map_zero] at h1; exact h1.symm
      obtain ⟨w, hw⟩ := hσ.2.2 (e.symm u) _ hdv
      refine ⟨mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e (e.symm u) w, ?_⟩
      have hinv2 := (chart_mfderiv_left_inv he (e.map_target hu)).2
      rw [e.right_inv hu] at hinv2
      have hdw : mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u
          (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e (e.symm u) w) = w := by
        exact congrArg (fun L => L w) hinv2
      convert hw using 1
      change σ (e.symm u) (_ ∘ ![v, _]) = _
      congr 1; funext r; fin_cases r
      · rfl
      · exact hdw
  refine ⟨fun e he u hu => ?_, fun {e₁ e₂} he₁ he₂ {x} hx₁ hx₂ => ?_⟩
  · have hcont : ContinuousOn (fun z => topWedge n hm (chartForm σ e z) eVec) e.target := by
      unfold topWedge
      exact continuousOn_finsetSum _ fun π _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun a _ =>
          (ContinuousAlternatingMap.apply ℝ (Euc (d + 2)) ℝ _).continuous.comp_continuousOn
            (hσ.1 e he).continuousOn)
    rcases lt_or_gt_of_ne (hne e he u hu) with hlt | hgt
    · filter_upwards [((hcont u hu).continuousAt (e.open_target.mem_nhds hu)).eventually
        (gt_mem_nhds hlt)] with z hz
      simp [sgnChart, not_lt.mpr (le_of_lt hz), not_lt.mpr (le_of_lt hlt)]
    · filter_upwards [((hcont u hu).continuousAt (e.open_target.mem_nhds hu)).eventually
        (lt_mem_nhds hgt)] with z hz
      simp [sgnChart, hz, hgt]
  · have htr : topWedge n hm (chartForm σ e₂ (e₂ x)) eVec =
        LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap *
          topWedge n hm (chartForm σ e₁ (e₁ x)) eVec := by
      rw [chartForm_transition σ he₁ he₂ hx₁ hx₂, topWedge_comp_eVec]
    set D := LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).toLinearMap
    set T₁ := topWedge n hm (chartForm σ e₁ (e₁ x)) eVec
    have hD : D ≠ 0 := (transition_det_ne_zero he₁ he₂ hx₁ hx₂).2
    have hT₁ : T₁ ≠ 0 := hne e₁ he₁ (e₁ x) (e₁.map_source hx₁)
    change (open Classical in if 0 < topWedge n hm (chartForm σ e₂ (e₂ x)) eVec then (1 : ℝ) else -1) * |D| =
      (open Classical in if 0 < T₁ then (1 : ℝ) else -1) * D
    rw [htr]
    rcases lt_or_gt_of_ne hD with hDn | hDp <;> rcases lt_or_gt_of_ne hT₁ with hTn | hTp
    · simp [mul_pos_of_neg_of_neg hDn hTn, not_lt.mpr (le_of_lt hTn), abs_of_neg hDn]
    · simp [not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hDn hTp)), hTp, abs_of_neg hDn]
    · simp [not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hDp hTn)),
        not_lt.mpr (le_of_lt hTn), abs_of_pos hDp]
    · simp [mul_pos hDp hTp, hTp, abs_of_pos hDp]

private noncomputable def chartStarSigma {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    (g : MetricTensor (d + 2) M) (σ : DiffForm (d + 2) 2 M)
    (e : OpenPartialHomeomorph M (Euc (d + 2))) (u : Euc (d + 2)) :
    Euc (d + 2) [⋀^Fin d]→L[ℝ] ℝ :=
  ((1 / 2 : ℝ) * sgnChart hm σ e u) •
    ∑ p : Fin (d + 2), ∑ q : Fin (d + 2), chartW g σ e u p q • curry2 (eVec p) (eVec q)

private noncomputable def chartStarAlpha {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    (g : MetricTensor (d + 2) M) (σ : DiffForm (d + 2) 2 M) (α : DiffForm (d + 2) 1 M)
    (e : OpenPartialHomeomorph M (Euc (d + 2))) (u : Euc (d + 2)) :
    Euc (d + 2) [⋀^Fin (d + 1)]→L[ℝ] ℝ :=
  sgnChart hm σ e u • ∑ q : Fin (d + 2), chartA g α e u q • curry1 (eVec q)

private noncomputable def starSigma {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    (g : MetricTensor (d + 2) M) (σ : DiffForm (d + 2) 2 M) : DiffForm (d + 2) d M :=
  fun x => (chartStarSigma hm g σ (chartAt (Euc (d + 2)) x)
    (chartAt (Euc (d + 2)) x x)).compContinuousLinearMap
      (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) (chartAt (Euc (d + 2)) x) x)

private noncomputable def starAlpha {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    (g : MetricTensor (d + 2) M) (σ : DiffForm (d + 2) 2 M) (α : DiffForm (d + 2) 1 M) :
    DiffForm (d + 2) (d + 1) M :=
  fun x => (chartStarAlpha hm g σ α (chartAt (Euc (d + 2)) x)
    (chartAt (Euc (d + 2)) x x)).compContinuousLinearMap
      (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) (chartAt (Euc (d + 2)) x) x)

private lemma chartForm_starSigma_and_starAlpha {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    [IsManifold (𝓡 (d + 2)) ∞ M]
    {g : MetricTensor (d + 2) M} (hg : IsRiemannianMetric g)
    {σ : DiffForm (d + 2) 2 M} (hσ : IsSymplecticForm σ) (α : DiffForm (d + 2) 1 M)
    {e : OpenPartialHomeomorph M (Euc (d + 2))} (he : e ∈ atlas (Euc (d + 2)) M)
    {u : Euc (d + 2)} (hu : u ∈ e.target) :
    chartForm (starSigma hm g σ) e u = chartStarSigma hm g σ e u ∧
    chartForm (starAlpha hm g σ α) e u = chartStarAlpha hm g σ α e u := by
  let x := e.symm u
  have hx : x ∈ e.source := e.map_target hu
  have hux : e x = u := e.right_inv hu
  let e₁ := chartAt (Euc (d + 2)) x
  have he₁ := chart_mem_atlas (Euc (d + 2)) x
  have hx₁ := mem_chart_source (Euc (d + 2)) x
  let dτ := fderiv ℝ (e₁ ∘ e.symm) (e x)
  let J := linToMat dτ
  have hcomp_d : ∀ z, mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e₁ x
      (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u z) = dτ z := fun z => by
    have hch := chart_change_mfderiv he₁ he hx₁ hx
    let de₁ : Euc (d + 2) →L[ℝ] Euc (d + 2) := mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e₁ x
    let w1 : Euc (d + 2) := mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm (e x) z
    let w2 : Euc (d + 2) := mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e₁.symm (e₁ x) (dτ z)
    have h1 : w1 = w2 := congrArg (fun L => L z) hch
    have h0 : (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u z : Euc (d + 2)) = w1 := by
      dsimp only [w1]; rw [hux]
    have h2 : de₁ w2 = dτ z := congrArg (fun L => L (dτ z)) (chart_mfderiv_left_inv he₁ hx₁).1
    exact (congrArg de₁ (h0.trans h1)).trans h2
  have hGinv : J * (chartGram g e (e x))⁻¹ * Jᵀ = (chartGram g e₁ (e₁ x))⁻¹ :=
    chartGram_inv_transition hg he₁ he hx₁ hx
  have hdet_sq : Real.sqrt (chartGram g e (e x)).det =
      |LinearMap.det dτ.toLinearMap| * Real.sqrt (chartGram g e₁ (e₁ x)).det := by
    rw [chartGram_transition g he₁ he hx₁ hx, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, linToMat_det]
    have hd1 := le_of_lt (chartGram_posDef hg he₁ (e₁.map_source hx₁)).2.1
    set D := LinearMap.det dτ.toLinearMap
    rw [mul_comm D, mul_assoc, ← sq, Real.sqrt_mul hd1, Real.sqrt_sq_eq_abs, mul_comm]
  have hsgn := (sgnChart_locallyConst_and_trans hm hσ).2 he₁ he hx₁ hx
  have hD_ne : LinearMap.det dτ.toLinearMap ≠ 0 := (transition_det_ne_zero he₁ he hx₁ hx).2
  have hsum_J : ∀ r : Fin (d + 2), dτ (eVec r) = ∑ p : Fin (d + 2), J p r • eVec p := fun r => by
    rw [euc_expand (dτ (eVec r))]; rfl
  have hgk : ∀ i r : Fin (d + 2),
      ∑ a : Fin (d + 2), ∑ k : Fin (d + 2), J i a * (chartGram g e (e x))⁻¹ a k * J r k =
        (chartGram g e₁ (e₁ x))⁻¹ i r := fun i r => by
    rw [← hGinv]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hW_tr : ∀ p q : Fin (d + 2),
      ∑ a : Fin (d + 2), ∑ b : Fin (d + 2), J p a * J q b * chartW g σ e (e x) a b =
        |LinearMap.det dτ.toLinearMap| * chartW g σ e₁ (e₁ x) p q := fun p q => by
    have hform : ∀ a b : Fin (d + 2), (chartForm σ e (e x)) ![eVec a, eVec b] =
        ∑ r, ∑ s, J r a * J s b * (chartForm σ e₁ (e₁ x)) ![eVec r, eVec s] := fun a b => by
      rw [chartForm_transition σ he₁ he hx₁ hx,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hfc : (dτ ∘ ![eVec a, eVec b]) = ![dτ (eVec a), dτ (eVec b)] := by
        funext t; fin_cases t <;> rfl
      let B := chartForm σ e₁ (e₁ x)
      let BL : Euc (d + 2) →ₗ[ℝ] Euc (d + 2) →ₗ[ℝ] ℝ := alt2Bilin B
      change B (dτ ∘ ![eVec a, eVec b]) = _; rw [hfc]
      change BL (dτ (eVec a)) (dτ (eVec b)) = _
      rw [hsum_J a, hsum_J b]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum, BL]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
        change J s b * (J r a * B ![eVec r, eVec s]) =
          J r a * J s b * (chartForm σ e₁ (e₁ x)) ![eVec r, eVec s]; dsimp only [B]; ring
    let Ge := (chartGram g e (e x))⁻¹
    let S := fun r s => (chartForm σ e₁ (e₁ x)) ![eVec r, eVec s]
    have h1 : ∀ a b, ∑ k, ∑ l, Ge a k * Ge b l * (∑ r, ∑ s, J r k * J s l * S r s) =
        ∑ r, ∑ s, (∑ k, Ge a k * J r k) * (∑ l, Ge b l * J s l) * S r s := fun a b => by
      trans ∑ k, ∑ r, ∑ l, ∑ s, (Ge a k * J r k) * (Ge b l * J s l) * S r s
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        symm; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∑ a, ∑ b, J p a * J q b *
          ∑ r, ∑ s, (∑ k, Ge a k * J r k) * (∑ l, Ge b l * J s l) * S r s =
        ∑ r, ∑ s, (∑ a, ∑ k, J p a * Ge a k * J r k) *
          (∑ b, ∑ l, J q b * Ge b l * J s l) * S r s := by
      trans ∑ a, ∑ r, ∑ b, ∑ s,
        (J p a * ∑ k, Ge a k * J r k) * (J q b * ∑ l, Ge b l * J s l) * S r s
      · refine Finset.sum_congr rfl fun a _ => ?_
        trans ∑ b, ∑ r, ∑ s, J p a * J q b *
            ((∑ k, Ge a k * J r k) * (∑ l, Ge b l * J s l) * S r s)
        · exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.mul_sum]
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        have hmul : (∑ a, ∑ k, J p a * Ge a k * J r k) *
            (∑ b, ∑ l, J q b * Ge b l * J s l) * S r s =
            ∑ a, ∑ b, (J p a * ∑ k, Ge a k * J r k) *
              (J q b * ∑ l, Ge b l * J s l) * S r s := by
          have ha : ∑ a, ∑ k, J p a * Ge a k * J r k =
              ∑ a, J p a * ∑ k, Ge a k * J r k :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have hb : ∑ b, ∑ l, J q b * Ge b l * J s l =
              ∑ b, J q b * ∑ l, Ge b l * J s l :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [ha, hb, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        exact hmul.symm
    set C := |LinearMap.det dτ.toLinearMap| * Real.sqrt (chartGram g e₁ (e₁ x)).det
    calc ∑ a, ∑ b, J p a * J q b * chartW g σ e (e x) a b
        = C * ∑ a, ∑ b, J p a * J q b *
            ∑ r, ∑ s, (∑ k, Ge a k * J r k) * (∑ l, Ge b l * J s l) * S r s := by
          simp only [chartW, hdet_sq, ← mul_assoc]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
          simp_rw [hform]; rw [← h1 a b]; change _ = C * _; ring
      _ = |LinearMap.det dτ.toLinearMap| * chartW g σ e₁ (e₁ x) p q := by
          rw [h2]; simp only [chartW, C, mul_assoc]; congr 2
          have hgk' : ∀ i t, ∑ a, ∑ k, J i a * (Ge a k * J t k) =
              (chartGram g e₁ (e₁ x))⁻¹ i t := fun i t => by
            rw [← hgk i t]; exact Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
            rw [hgk' p r, hgk' q s, ← mul_assoc]
  have hA_tr : ∀ q : Fin (d + 2),
      ∑ b : Fin (d + 2), J q b * chartA g α e (e x) b =
        |LinearMap.det dτ.toLinearMap| * chartA g α e₁ (e₁ x) q := fun q => by
    have hform : ∀ j : Fin (d + 2), (chartForm α e (e x)) ![eVec j] =
        ∑ s, J s j * (chartForm α e₁ (e₁ x)) ![eVec s] := fun j => by
      rw [chartForm_transition α he₁ he hx₁ hx,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hfc : (dτ ∘ ![eVec j]) = ![dτ (eVec j)] := by funext t; fin_cases t; rfl
      change (chartForm α e₁ (e₁ x)) (dτ ∘ ![eVec j]) = _; rw [hfc]
      let l : Euc (d + 2) →ₗ[ℝ] ℝ := alt1Lin (chartForm α e₁ (e₁ x))
      change l (dτ (eVec j)) = _; rw [hsum_J j]; simp [l, alt1Lin]
    simp only [chartA, hdet_sq, hform]; simp_rw [← hgk]
    simp only [Finset.mul_sum, Finset.sum_mul]
    trans ∑ b, ∑ s, ∑ j, |LinearMap.det dτ.toLinearMap| *
      (Real.sqrt (chartGram g e₁ (e₁ x)).det *
        (J q b * (chartGram g e (e x))⁻¹ b j * J s j * (chartForm α e₁ (e₁ x)) ![eVec s]))
    · refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_comm
  constructor
  · ext v
    have hbase : chartForm (starSigma hm g σ) e u v = chartStarSigma hm g σ e₁ (e₁ x) (dτ ∘ v) := by
      change (chartStarSigma hm g σ e₁ (e₁ x))
        (fun i => mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e₁ x
          (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u (v i))) = _
      exact congrArg (chartStarSigma hm g σ e₁ (e₁ x)) (funext fun i => hcomp_d (v i))
    rw [hbase, ← hux]
    refine mul_left_cancel₀ hD_ne ?_
    have hrhs : LinearMap.det dτ.toLinearMap * chartStarSigma hm g σ e (e x) v =
        (1 / 2 : ℝ) * sgnChart hm σ e (e x) *
          ∑ p, ∑ q, (∑ a, ∑ b, J p a * J q b * chartW g σ e (e x) a b) *
            curry2 (eVec p) (eVec q) (dτ ∘ v) := by
      simp only [chartStarSigma, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm (LinearMap.det dτ.toLinearMap), mul_assoc]; congr 1
      rw [Finset.mul_sum]
      trans ∑ a, ∑ b, ∑ p, ∑ q, J p a * J q b * chartW g σ e (e x) a b *
          curry2 (eVec p) (eVec q) (dτ ∘ v)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        have hc2 : LinearMap.det dτ.toLinearMap * curry2 (eVec a) (eVec b) v =
            curry2 (dτ (eVec a)) (dτ (eVec b)) (dτ ∘ v) := (curry2_comp dτ _ _ v).symm
        rw [← mul_assoc, mul_comm _ (chartW _ _ _ _ _ _), mul_assoc, hc2, hsum_J a, hsum_J b]
        have hexp2 : curry2 (∑ p, J p a • eVec p) (∑ q, J q b • eVec q) (dτ ∘ v) =
            ∑ p, ∑ q, J p a * J q b * curry2 (eVec p) (eVec q) (dτ ∘ v) := by
          let dv : Fin d → Euc (d + 2) := dτ ∘ v
          have h1c : detAlt (d + 2)
              (Matrix.vecCons (∑ p, J p a • eVec p) (Matrix.vecCons (∑ q, J q b • eVec q) dv)) =
              ∑ p, J p a * detAlt (d + 2)
                (Matrix.vecCons (eVec p) (Matrix.vecCons (∑ q, J q b • eVec q) dv)) := by
            let w0 := Matrix.vecCons (0 : Euc (d + 2)) (Matrix.vecCons (∑ q, J q b • eVec q) dv)
            have hu0 : Function.update w0 0 (∑ p, J p a • eVec p) =
                Matrix.vecCons (∑ p, J p a • eVec p) (Matrix.vecCons (∑ q, J q b • eVec q) dv) :=
              funext fun t => Fin.cases rfl (fun _ => rfl) t
            rw [← hu0]; change (detAlt (d + 2)).toAlternatingMap _ = _
            rw [(detAlt (d + 2)).toAlternatingMap.map_update_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [(detAlt (d + 2)).toAlternatingMap.map_update_smul, smul_eq_mul]; congr 1
            exact congrArg (detAlt (d + 2)) (funext fun t => Fin.cases rfl (fun _ => rfl) t)
          change detAlt (d + 2)
            (Matrix.vecCons (∑ p, J p a • eVec p) (Matrix.vecCons (∑ q, J q b • eVec q) dv)) = _
          rw [h1c]; refine Finset.sum_congr rfl fun p _ => ?_
          have h2c : (detAlt (d + 2)).curryLeft (eVec p)
              (Matrix.vecCons (∑ q, J q b • eVec q) dv) =
              ∑ q, J q b * curry2 (eVec p) (eVec q) dv := by
            let A1 := ((detAlt (d + 2)).curryLeft (eVec p)).toAlternatingMap
            let w1 := Matrix.vecCons (0 : Euc (d + 2)) dv
            have hu1 : Function.update w1 0 (∑ q, J q b • eVec q) =
                Matrix.vecCons (∑ q, J q b • eVec q) dv :=
              funext fun t => Fin.cases rfl (fun _ => rfl) t
            change A1 _ = _; rw [← hu1, A1.map_update_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [A1.map_update_smul, smul_eq_mul]; congr 1
            exact congrArg ((detAlt (d + 2)).curryLeft (eVec p))
              (funext fun t => Fin.cases rfl (fun _ => rfl) t)
          change J p a * ((detAlt (d + 2)).curryLeft (eVec p)
            (Matrix.vecCons (∑ q, J q b • eVec q) dv)) = _
          rw [h2c, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hexp2, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      · simp_rw [Finset.sum_mul]
        trans ∑ a, ∑ p, ∑ b, ∑ q, J p a * J q b * chartW g σ e (e x) a b *
            curry2 (eVec p) (eVec q) (dτ ∘ v)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
          trans ∑ a, ∑ q, ∑ b, J p a * J q b * chartW g σ e (e x) a b *
              curry2 (eVec p) (eVec q) (dτ ∘ v)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
    rw [hrhs]; simp_rw [hW_tr]
    have hpullW : ∑ p, ∑ q, |LinearMap.det dτ.toLinearMap| * chartW g σ e₁ (e₁ x) p q *
          curry2 (eVec p) (eVec q) (dτ ∘ v) =
        |LinearMap.det dτ.toLinearMap| * ∑ p, ∑ q, chartW g σ e₁ (e₁ x) p q *
          curry2 (eVec p) (eVec q) (dτ ∘ v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpullW]
    simp only [chartStarSigma, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℝ) *
      (∑ p, ∑ q, chartW g σ e₁ (e₁ x) p q * curry2 (eVec p) (eVec q) (dτ ∘ v)) * hsgn.symm
  · ext v
    have hbase : chartForm (starAlpha hm g σ α) e u v =
        chartStarAlpha hm g σ α e₁ (e₁ x) (dτ ∘ v) := by
      change (chartStarAlpha hm g σ α e₁ (e₁ x))
        (fun i => mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e₁ x
          (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) e.symm u (v i))) = _
      exact congrArg (chartStarAlpha hm g σ α e₁ (e₁ x)) (funext fun i => hcomp_d (v i))
    rw [hbase, ← hux]
    refine mul_left_cancel₀ hD_ne ?_
    have hrhs : LinearMap.det dτ.toLinearMap * chartStarAlpha hm g σ α e (e x) v =
        sgnChart hm σ e (e x) *
          ∑ q, (∑ b, J q b * chartA g α e (e x) b) * curry1 (eVec q) (dτ ∘ v) := by
      simp only [chartStarAlpha, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm (LinearMap.det dτ.toLinearMap), mul_assoc]; congr 1
      rw [Finset.mul_sum]
      trans ∑ b, ∑ q, J q b * chartA g α e (e x) b * curry1 (eVec q) (dτ ∘ v)
      · refine Finset.sum_congr rfl fun b _ => ?_
        have h1 := (curry1_comp dτ (eVec b) v).symm
        rw [← mul_assoc, mul_comm _ (chartA _ _ _ _ _), mul_assoc, h1, hsum_J b]
        simp only [curry1, map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
    rw [hrhs]; simp_rw [hA_tr]
    have hpullA : ∑ q, |LinearMap.det dτ.toLinearMap| * chartA g α e₁ (e₁ x) q *
          curry1 (eVec q) (dτ ∘ v) =
        |LinearMap.det dτ.toLinearMap| *
          ∑ q, chartA g α e₁ (e₁ x) q * curry1 (eVec q) (dτ ∘ v) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpullA]
    simp only [chartStarAlpha, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    linear_combination (∑ q, chartA g α e₁ (e₁ x) q * curry1 (eVec q) (dτ ∘ v)) * hsgn.symm

private lemma det_curry1_basis {d : ℕ} (q r : Fin (d + 2)) :
    curry1 (eVec q) (eVec ∘ r.succAbove) = if q = r then (-1 : ℝ) ^ r.1 else 0 := by
  by_cases hqr : q = r
  · subst hqr; rw [if_pos rfl]
    change detAlt (d + 2) (Matrix.vecCons (eVec q) (eVec ∘ q.succAbove)) = (-1 : ℝ) ^ q.1
    have hfn : Matrix.vecCons (eVec q) (eVec ∘ q.succAbove) = eVec ∘ (Fin.cycleRange q).symm :=
      funext fun i => Fin.cases (by simp [Fin.cycleRange_symm_zero])
        (fun j => by simp [Fin.cycleRange_symm_succ]) i
    rw [hfn]; change (detAlt (d + 2)).toAlternatingMap _ = _
    rw [(detAlt (d + 2)).toAlternatingMap.map_perm]; change _ • detAlt (d + 2) eVec = _
    rw [detAlt_apply, colsMat_eVec, Matrix.det_one,
      Units.smul_def, zsmul_eq_mul, mul_one, show (Fin.cycleRange q).symm = (Fin.cycleRange q)⁻¹ from rfl, Equiv.Perm.sign_inv,
      Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  · rw [if_neg hqr]
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hqr
    exact (detAlt (d + 2)).map_eq_zero_of_eq (Matrix.vecCons (eVec q) (eVec ∘ r.succAbove))
      (by simp [hj]) (Fin.succ_ne_zero j).symm

private lemma det_curry2_basis {d : ℕ} (p q r : Fin (d + 2)) (s : Fin (d + 1)) :
    curry2 (eVec p) (eVec q) (s.removeNth (eVec ∘ r.succAbove)) =
      if p = r ∧ q = r.succAbove s then (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1
      else if p = r.succAbove s ∧ q = r then -((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1)
      else 0 := by
  let r' := r.succAbove s
  have hrem : Matrix.vecCons (eVec r') (s.removeNth (eVec ∘ r.succAbove)) =
      (eVec ∘ r.succAbove) ∘ (Fin.cycleRange s).symm :=
    funext fun i => Fin.cases (by simp [r', Fin.cycleRange_symm_zero])
      (fun j => by simp [Fin.cycleRange_symm_succ, Fin.removeNth]) i
  have hbase : curry2 (eVec r) (eVec r') (s.removeNth (eVec ∘ r.succAbove)) =
      (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1 := by
    change curry1 (eVec r) (Matrix.vecCons (eVec r') (s.removeNth (eVec ∘ r.succAbove))) = _
    rw [hrem]; change (curry1 (eVec r)).toAlternatingMap _ = _
    rw [(curry1 (eVec r)).toAlternatingMap.map_perm]; change _ • curry1 (eVec r) _ = _
    rw [det_curry1_basis r r, if_pos rfl, Units.smul_def,
      zsmul_eq_mul, show (Fin.cycleRange s).symm = (Fin.cycleRange s)⁻¹ from rfl, Equiv.Perm.sign_inv,
      Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one, mul_comm]
  by_cases h1 : p = r ∧ q = r'
  · rcases h1 with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩]; exact hbase
  · rw [if_neg h1]
    by_cases h2 : p = r' ∧ q = r
    · rcases h2 with ⟨hp_eq, hq_eq⟩; rw [hp_eq, hq_eq, if_pos ⟨rfl, rfl⟩]
      have hsw := (detAlt (d + 2)).map_swap
        (Matrix.vecCons (eVec r) (Matrix.vecCons (eVec r') (s.removeNth (eVec ∘ r.succAbove))))
        Fin.zero_ne_one
      have hfn : Matrix.vecCons (eVec r) (Matrix.vecCons (eVec r')
            (s.removeNth (eVec ∘ r.succAbove))) ∘ Equiv.swap 0 1 =
          Matrix.vecCons (eVec r') (Matrix.vecCons (eVec r)
            (s.removeNth (eVec ∘ r.succAbove))) :=
        funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun k => by
          have hk1 : k.succ.succ ≠ (1 : Fin (d + 2)) := fun e =>
            Fin.succ_ne_zero k (Fin.succ_inj.mp e)
          simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero k.succ) hk1]) j) i
      rw [hfn] at hsw
      exact hsw.trans (congrArg Neg.neg hbase)
    · rw [if_neg h2]
      let vec := Matrix.vecCons (eVec p) (Matrix.vecCons (eVec q)
        (s.removeNth (eVec ∘ r.succAbove)))
      by_cases hp : p ≠ r ∧ p ≠ r'
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hp.1
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (fun e : a = s => hp.2 (ha ▸ e ▸ rfl))
        exact (detAlt (d + 2)).map_eq_zero_of_eq vec (i := 0) (j := b.succ.succ)
          (by simp [vec, Fin.removeNth, hb, ha]) (Fin.succ_ne_zero b.succ).symm
      · by_cases hq : q ≠ r ∧ q ≠ r'
        · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hq.1
          obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (fun e : a = s => hq.2 (ha ▸ e ▸ rfl))
          have h1ne : (1 : Fin (d + 2)) ≠ b.succ.succ := fun e =>
            Fin.succ_ne_zero b (Fin.succ_inj.mp e.symm)
          exact (detAlt (d + 2)).map_eq_zero_of_eq vec (i := 1) (j := b.succ.succ)
            (by simp [vec, Fin.removeNth, hb, ha]) h1ne
        · have hpq : p = q := by
            by_cases hpr : p = r
            · exact if hqr : q = r then hpr.trans hqr.symm
                else absurd ⟨hpr, by_contra fun h' => hq ⟨hqr, h'⟩⟩ h1
            · have hpr' : p = r' := by_contra fun h' => hp ⟨hpr, h'⟩
              exact if hqr : q = r then absurd ⟨hpr', hqr⟩ h2
                else hpr'.trans (by_contra fun h' => hq ⟨hqr, h'⟩).symm
          subst hpq
          exact (detAlt (d + 2)).map_eq_zero_of_eq vec (i := 0) (j := 1) rfl Fin.zero_ne_one

private lemma starSigma_smooth_and_extDeriv {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euc (d + 2)) M] [IsManifold (𝓡 (d + 2)) ∞ M]
    {g : MetricTensor (d + 2) M} (hg : IsRiemannianMetric g)
    {σ : DiffForm (d + 2) 2 M} (hσ : IsSymplecticForm σ)
    {α : DiffForm (d + 2) 1 M} (hcod : IsCodifferential g σ α) :
    IsSmoothForm (starSigma hm g σ) ∧
    manifoldExtDeriv (starSigma hm g σ) = starAlpha hm g σ α := by
  have hsm : IsSmoothForm (starSigma hm g σ) := fun e he u hu => by
    obtain ⟨hW_cd, _⟩ := chartW_smooth_skew hg hσ.1 he
    have hev : chartForm (starSigma hm g σ) e =ᶠ[𝓝 u] fun z =>
        ((1 / 2 : ℝ) * sgnChart hm σ e u) •
          ∑ p, ∑ q, chartW g σ e z p q • curry2 (eVec p) (eVec q) := by
      filter_upwards [e.open_target.mem_nhds hu,
        (sgnChart_locallyConst_and_trans hm hσ).1 e he u hu] with z hz hs
      rw [(chartForm_starSigma_and_starAlpha hm hg hσ α he hz).1]
      simp [chartStarSigma, hs]
    have hcd0 : ContDiffAt ℝ ∞ (fun z => ((1 / 2 : ℝ) * sgnChart hm σ e u) •
        ∑ p, ∑ q, chartW g σ e z p q • curry2 (eVec p) (eVec q)) u :=
      (contDiffAt_const (c := (1 / 2 : ℝ) * sgnChart hm σ e u)).smul
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          ((hW_cd p q).contDiffAt (e.open_target.mem_nhds hu)).smul contDiffAt_const)
    exact (hcd0.congr_of_eventuallyEq hev).contDiffWithinAt
  refine ⟨hsm, funext fun x => ?_⟩
  let e := chartAt (Euc (d + 2)) x
  have he := chart_mem_atlas (Euc (d + 2)) x
  have hu : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  suffices hch : extDeriv (chartForm (starSigma hm g σ) e) (e x) =
      chartStarAlpha hm g σ α e (e x) by
    simp only [manifoldExtDeriv, starAlpha, e, hch]
  have hbasis_eq : ∀ r : Fin (d + 2),
      extDeriv (chartForm (starSigma hm g σ) e) (e x) (eVec ∘ r.succAbove) =
        chartStarAlpha hm g σ α e (e x) (eVec ∘ r.succAbove) := fun r => by
    obtain ⟨hW_cd, hW_skew⟩ := chartW_smooth_skew hg hσ.1 he
    let c₀ : ℝ := sgnChart hm σ e (e x)
    let F : Euc (d + 2) → Euc (d + 2) [⋀^Fin d]→L[ℝ] ℝ := fun z =>
      ((1 / 2 : ℝ) * c₀) • ∑ p, ∑ q, chartW g σ e z p q • curry2 (eVec p) (eVec q)
    have hev : chartForm (starSigma hm g σ) e =ᶠ[𝓝 (e x)] F := by
      filter_upwards [e.open_target.mem_nhds hu,
        (sgnChart_locallyConst_and_trans hm hσ).1 e he (e x) hu] with z hz hs
      rw [(chartForm_starSigma_and_starAlpha hm hg hσ α he hz).1]
      change ((1 / 2 : ℝ) * sgnChart hm σ e z) • _ = ((1 / 2 : ℝ) * c₀) • _
      rw [hs]
    have hFd : DifferentiableAt ℝ F (e x) :=
      ((contDiffAt_const (c := (1 / 2 : ℝ) * c₀)).smul
        (ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
          ((hW_cd p q).contDiffAt (e.open_target.mem_nhds hu)).smul
            contDiffAt_const)).differentiableAt (by simp)
    rw [hev.extDeriv_eq, extDeriv_apply hFd (eVec ∘ r.succAbove)]
    have hval : ∀ (s : Fin (d + 1)) (z : Euc (d + 2)),
        F z (s.removeNth (eVec ∘ r.succAbove)) =
          -(c₀ * (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1) * chartW g σ e z (r.succAbove s) r := by
      intro s z
      simp only [F, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
        smul_eq_mul, det_curry2_basis]
      have hne : r ≠ r.succAbove s := (Fin.succAbove_ne r s).symm
      have hsplit : ∀ p q : Fin (d + 2),
          (if p = r ∧ q = r.succAbove s then (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1
           else if p = r.succAbove s ∧ q = r then -((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1) else 0) =
          (if p = r ∧ q = r.succAbove s then (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1 else 0) +
          (if p = r.succAbove s ∧ q = r then -((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1) else 0) :=
        fun p q => by
          by_cases h1 : p = r ∧ q = r.succAbove s
          · rw [if_pos h1, if_pos h1, if_neg fun h2 => hne (h1.1.symm.trans h2.1), add_zero]
          · simp [h1]
      have hs1 : ∀ (a b : Fin (d + 2)) (K : ℝ),
          ∑ p, ∑ q, chartW g σ e z p q * (if p = a ∧ q = b then K else 0) =
            chartW g σ e z a b * K := fun a b K => by
        rw [Finset.sum_eq_single a
          (fun p _ hp => Finset.sum_eq_zero fun q _ => by rw [if_neg fun h => hp h.1, mul_zero])
          (fun h => absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single b
          (fun q _ hq => by rw [if_neg fun h => hq h.2, mul_zero])
          (fun h => absurd (Finset.mem_univ b) h), if_pos ⟨rfl, rfl⟩]
      have hsum2 : ∑ p, ∑ q, chartW g σ e z p q *
            (if p = r ∧ q = r.succAbove s then (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1
             else if p = r.succAbove s ∧ q = r then -((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1)
             else 0) =
          chartW g σ e z r (r.succAbove s) * ((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1) +
          chartW g σ e z (r.succAbove s) r * (-((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1)) := by
        rw [← hs1 r (r.succAbove s), ← hs1 (r.succAbove s) r, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
        rw [← mul_add, ← hsplit p q]
      rw [hsum2, hW_skew z r (r.succAbove s)]; ring
    simp_rw [hval]
    have hp_sum := Fin.sum_univ_succAbove
      (fun p : Fin (d + 2) => fderiv ℝ (fun z => chartW g σ e z p r) (e x) (eVec p)) r
    have hrr : fderiv ℝ (fun z => chartW g σ e z r r) (e x) (eVec r) = 0 := by
      have h0 : (fun z => chartW g σ e z r r) = fun _ => (0 : ℝ) :=
        funext fun z => by linarith [hW_skew z r r]
      rw [h0, fderiv_const_apply]; rfl
    have hsum_d : ∑ s : Fin (d + 1), (-1) ^ s.1 •
          fderiv ℝ (fun z => -(c₀ * (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ s.1) *
            chartW g σ e z (r.succAbove s) r) (e x) (eVec (r.succAbove s)) =
        c₀ * (-1 : ℝ) ^ r.1 *
          (-∑ p : Fin (d + 2), fderiv ℝ (fun z => chartW g σ e z p r) (e x) (eVec p)) := by
      rw [hp_sum, hrr, zero_add, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hdW := ((hW_cd (r.succAbove s) r).contDiffAt
        (e.open_target.mem_nhds hu)).differentiableAt (by simp)
      rw [(hdW.hasFDerivAt.const_mul _).fderiv, zsmul_eq_mul,
        smul_apply, smul_eq_mul]
      have hsq1 : (-1 : ℝ) ^ s.1 * (-1 : ℝ) ^ s.1 = 1 := by
        rw [← mul_pow]; norm_num
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      linear_combination -(c₀ * (-1 : ℝ) ^ r.1 *
        fderiv ℝ (fun z => chartW g σ e z (r.succAbove s) r) (e x) (eVec (r.succAbove s))) * hsq1
    refine Eq.trans hsum_d ?_
    rw [← codifferential_local_pde (by omega) hg hσ.1 hcod he hu r]
    simp only [chartStarAlpha, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, smul_eq_mul, det_curry1_basis, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c₀]; ring
  let Δ := extDeriv (chartForm (starSigma hm g σ) e) (e x) - chartStarAlpha hm g σ α e (e x)
  suffices hΔ : Δ = 0 from sub_eq_zero.mp hΔ
  have hΔ_idx : ∀ idx : Fin (d + 1) → Fin (d + 2), Δ (eVec ∘ idx) = 0 := fun idx => by
    by_cases hinj : Function.Injective idx
    · obtain ⟨r, hr⟩ : ∃ r : Fin (d + 2), r ∉ Set.range idx := by
        by_contra hall; push Not at hall
        have := Fintype.card_of_bijective ⟨hinj, hall⟩; simp at this
      choose τ hτ using fun s : Fin (d + 1) =>
        Fin.exists_succAbove_eq (fun he : idx s = r => hr ⟨s, he⟩)
      have hτ_inj : Function.Injective τ := fun s₁ s₂ he => hinj (by rw [← hτ s₁, ← hτ s₂, he])
      let τp : Equiv.Perm (Fin (d + 1)) :=
        Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
      have heq_idx : eVec ∘ idx = (eVec ∘ r.succAbove) ∘ τp :=
        funext fun s => by simp [Function.comp_apply, τp, hτ s]
      rw [heq_idx]; change Δ.toAlternatingMap _ = _; rw [Δ.toAlternatingMap.map_perm]
      change _ • Δ (eVec ∘ r.succAbove) = 0
      rw [show Δ (eVec ∘ r.succAbove) = 0 by simp [Δ, hbasis_eq r], smul_zero]
    · simp only [Function.Injective, not_forall] at hinj
      rcases hinj with ⟨s₁, s₂, he, hne⟩
      exact Δ.map_eq_zero_of_eq (eVec ∘ idx) (by simp [he]) hne
  ext v
  have hml : ∀ (k : ℕ) (_ : k ≤ d + 1) (w : Fin (d + 1) → Euc (d + 2)),
      (∀ i : Fin (d + 1), k ≤ i.1 → ∃ r : Fin (d + 2), w i = eVec r) → Δ w = 0 := by
    intro k; induction k with
    | zero =>
      intro _ w hw
      choose idx hidx using fun i : Fin (d + 1) => hw i (Nat.zero_le _)
      rw [show w = eVec ∘ idx from funext hidx]; exact hΔ_idx idx
    | succ k ih =>
      intro hk w hw
      let ik : Fin (d + 1) := ⟨k, hk⟩
      rw [← Function.update_eq_self ik w, euc_expand (w ik)]
      change Δ.toAlternatingMap _ = _; rw [Δ.toAlternatingMap.map_update_sum]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Δ.toAlternatingMap.map_update_smul, smul_eq_mul]
      change _ * Δ _ = 0
      rw [ih (by omega) _ fun i hi => ?_, mul_zero]
      by_cases hik : i = ik
      · subst hik; exact ⟨r, by simp⟩
      · rw [Function.update_of_ne hik]
        exact hw i (by have : i.1 ≠ k := Fin.val_ne_of_ne hik; omega)
  exact hml (d + 1) le_rfl v fun i hi => absurd hi (not_le.mpr i.2)

private lemma pullback_starAlpha_ne_zero {d n : ℕ} (hm : d + 2 = 2 * n)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc (d + 2)) M]
    [IsManifold (𝓡 (d + 2)) ∞ M]
    {g : MetricTensor (d + 2) M} (hg : IsRiemannianMetric g)
    (σ : DiffForm (d + 2) 2 M) (α : DiffForm (d + 2) 1 M)
    {L : Type v} [TopologicalSpace L] [ChartedSpace (Euc (d + 1)) L]
    [IsManifold (𝓡 (d + 1)) ∞ L] {ι : L → M}
    (himm : ∀ y : L, Function.Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y))
    (hns : ∀ y : L, ι y ∉ singularSet α)
    (hker : ∀ (y : L) (w : TangentSpace (𝓡 (d + 2)) (ι y)),
      (∃ v : TangentSpace (𝓡 (d + 1)) y, mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y v = w) ↔
        α (ι y) ![w] = 0)
    {eL : OpenPartialHomeomorph L (Euc (d + 1))} (heL : eL ∈ atlas (Euc (d + 1)) L)
    {u : Euc (d + 1)} (hu : u ∈ eL.target) :
    chartForm (pullbackForm ι (starAlpha hm g σ α)) eL u eVec ≠ 0 := by
  let y := eL.symm u
  have hy : y ∈ eL.source := eL.map_target hu
  let eM := chartAt (Euc (d + 2)) (ι y)
  have heM := chart_mem_atlas (Euc (d + 2)) (ι y)
  have hιy := mem_chart_source (Euc (d + 2)) (ι y)
  have huM : eM (ι y) ∈ eM.target := eM.map_source hιy
  let K : Euc (d + 1) →L[ℝ] Euc (d + 2) :=
    (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM (ι y)).comp
      ((mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y).comp (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u))
  have hinvM := (chart_mfderiv_left_inv heM hιy).2
  have hdK : ∀ z : Euc (d + 1), mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y)) (K z) =
      mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u z) :=
    fun z => by
      exact congrArg (fun T => T (mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u z))) hinvM
  have hK_inj : Function.Injective K := fun v₁ v₂ he => by
    have h12 : mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u v₁) =
        mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u v₂) :=
      (hdK v₁).symm.trans ((congrArg _ he).trans (hdK v₂))
    have hr := himm y h12
    have hinvL := (chart_mfderiv_left_inv heL hy).1
    rw [eL.right_inv hu] at hinvL
    have ha : mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL y
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u v₁) = v₁ := congrArg (fun T => T v₁) hinvL
    have hb : mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL y
        (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u v₂) = v₂ := congrArg (fun T => T v₂) hinvL
    rw [← ha, ← hb, hr]
  let αc : Euc (d + 2) →ₗ[ℝ] ℝ := alt1Lin (chartForm α eM (eM (ι y)))
  let a : Fin (d + 2) → ℝ := fun j => αc (eVec j)
  have ha_ne : a ≠ 0 := fun h0 => hns y <| by
    ext v
    have hveq : v = ![mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y))
        (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM (ι y) (v 0))] := by
      funext r; fin_cases r
      exact (congrArg (fun T => T (v 0)) hinvM).symm
    rw [hveq]
    let w0 : Euc (d + 2) := mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM (ι y) (v 0)
    have hca : α (ι y) ![mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y)) w0] = αc w0 := by
      symm; change α (eM.symm (eM (ι y)))
        (fun i => mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y)) (![w0] i)) = _
      rw [eM.left_inv hιy]; congr 1; funext i; fin_cases i; rfl
    change α (ι y) ![mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y)) w0] = 0
    rw [hca, euc_expand w0, map_sum]
    exact Finset.sum_eq_zero fun j _ => by simp [show αc (eVec j) = 0 from congrFun h0 j]
  let Ginv := (chartGram g eM (eM (ι y)))⁻¹
  let ν : Euc (d + 2) := ∑ q, (∑ j, Ginv q j * a j) • eVec q
  have heval : chartForm (pullbackForm ι (starAlpha hm g σ α)) eL u eVec =
      sgnChart hm σ eM (eM (ι y)) * Real.sqrt (chartGram g eM (eM (ι y))).det *
        (colsMat (Matrix.vecCons ν (K ∘ eVec))).det := by
    have h1 : chartForm (pullbackForm ι (starAlpha hm g σ α)) eL u eVec =
        chartStarAlpha hm g σ α eM (eM (ι y)) (K ∘ eVec) := by
      rfl
    rw [h1, ← detAlt_apply]
    change _ = _ * _ * curry1 ν (K ∘ eVec)
    have hcur1 : curry1 ν (K ∘ eVec) =
        ∑ q, (∑ j, Ginv q j * a j) * curry1 (eVec q) (K ∘ eVec) := by
      let w0 := Matrix.vecCons (0 : Euc (d + 2)) (K ∘ eVec)
      have hu0 : Function.update w0 0 ν = Matrix.vecCons ν (K ∘ eVec) :=
        funext fun t => Fin.cases rfl (fun _ => rfl) t
      change (detAlt (d + 2)).toAlternatingMap (Matrix.vecCons ν (K ∘ eVec)) = _
      rw [← hu0]; dsimp only [ν]; rw [(detAlt (d + 2)).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(detAlt (d + 2)).toAlternatingMap.map_update_smul, smul_eq_mul]; congr 1
      exact congrArg (detAlt (d + 2)) (funext fun t => Fin.cases rfl (fun _ => rfl) t)
    have hl1 : chartStarAlpha hm g σ α eM (eM (ι y)) (K ∘ eVec) =
        sgnChart hm σ eM (eM (ι y)) *
          ∑ q, chartA g α eM (eM (ι y)) q * curry1 (eVec q) (K ∘ eVec) := by
      unfold chartStarAlpha
      rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
      rfl
    have hsumA : ∑ q, chartA g α eM (eM (ι y)) q * curry1 (eVec q) (K ∘ eVec) =
        Real.sqrt (chartGram g eM (eM (ι y))).det *
          ∑ q, (∑ j, Ginv q j * a j) * curry1 (eVec q) (K ∘ eVec) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      unfold chartA; dsimp only [Ginv, a, αc, alt1Lin]; rw [mul_assoc]; rfl
    rw [hl1, hcur1, hsumA, mul_assoc]
  rw [heval]
  have hsgn_ne : sgnChart hm σ eM (eM (ι y)) ≠ 0 := by unfold sgnChart; split_ifs <;> norm_num
  have hsq_ne : Real.sqrt (chartGram g eM (eM (ι y))).det ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (chartGram_posDef hg heM huM).2.1)
  refine mul_ne_zero (mul_ne_zero hsgn_ne hsq_ne) fun hdet0 => ?_
  obtain ⟨c, hc_ne, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hvec0 : c 0 • ν + K (∑ s : Fin (d + 1), c s.succ • eVec s) = 0 := by
    ext i
    have hi := congrFun hcmul i
    have hhi : ν.ofLp i * c 0 + ∑ s : Fin (d + 1), (K (eVec s)).ofLp i * c s.succ = 0 := by
      have h1 : ∑ j : Fin (d + 2), (colsMat (Matrix.vecCons ν (K ∘ eVec))) i j * c j = 0 := hi
      rwa [Fin.sum_univ_succ] at h1
    have hKs : (K (∑ s : Fin (d + 1), c s.succ • eVec s)).ofLp i =
        ∑ s : Fin (d + 1), (K (eVec s)).ofLp i * c s.succ := by
      rw [map_sum]; change (∑ s, K (c s.succ • eVec s)).ofLp i = _
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        mul_comm]
    change c 0 * ν.ofLp i + (K (∑ s : Fin (d + 1), c s.succ • eVec s)).ofLp i = 0
    rw [hKs]; linarith
  have hαK : ∀ z : Euc (d + 1), αc (K z) = 0 := fun z => by
    change α (eM.symm (eM (ι y))) (mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y)) ∘ ![K z]) = 0
    have hfn : mfderiv (𝓡 (d + 2)) (𝓡 (d + 2)) eM.symm (eM (ι y)) ∘ ![K z] =
        ![mfderiv (𝓡 (d + 1)) (𝓡 (d + 2)) ι y
          (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u z)] := by
      funext r; fin_cases r; exact hdK z
    rw [hfn, eM.left_inv hιy]
    exact (hker y _).mp ⟨mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) eL.symm u z, rfl⟩
  have hαν : 0 < αc ν := by
    have hpos := (chartGram_posDef hg heM huM).1.inv.dotProduct_mulVec_pos ha_ne
    have heqα : αc ν = star a ⬝ᵥ Ginv.mulVec a := by
      simp only [ν, map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, star_trivial]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ (a q)
    rw [heqα]; exact hpos
  have hc0 : c 0 = 0 := by
    have := congrArg αc hvec0
    simp only [map_add, map_smul, smul_eq_mul, hαK, add_zero, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hαν)
  rw [hc0, zero_smul, zero_add] at hvec0
  have hsum0 := hK_inj (hvec0.trans (map_zero K).symm)
  exact hc_ne (funext fun i => Fin.cases hc0 (fun s => by
    simpa [eVec_apply] using congrArg (fun z : Euc (d + 1) => z.ofLp s) hsum0) i)

private lemma no_exact_nowhere_vanishing_top_form {d : ℕ}
    {L : Type v} [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [CompactSpace L] [Nonempty L] [ChartedSpace (Euc (d + 1)) L]
    [IsManifold (𝓡 (d + 1)) ∞ L]
    (β : DiffForm (d + 1) d L) (hβ : IsSmoothForm β)
    (hnz : ∀ e ∈ atlas (Euc (d + 1)) L, ∀ u ∈ e.target,
      chartForm (manifoldExtDeriv β) e u eVec ≠ 0) : False := by
  let μ := manifoldExtDeriv β
  have hμ : IsSmoothForm μ := isSmoothForm_extDeriv hβ
  let sgn (e : OpenPartialHomeomorph L (Euc (d + 1))) (u : Euc (d + 1)) : ℝ :=
    open Classical in if 0 < chartForm μ e u eVec then 1 else -1
  have hsgn_lc : ∀ e ∈ atlas (Euc (d + 1)) L, ∀ u ∈ e.target,
      sgn e =ᶠ[𝓝 u] fun _ => sgn e u := fun e he u hu => by
    have hc : ContinuousAt (fun z => chartForm μ e z eVec) u :=
      ((ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ eVec).continuous.comp_continuousOn
        (hμ e he).continuousOn).continuousAt (e.open_target.mem_nhds hu)
    have hnzu : chartForm μ e u eVec ≠ 0 := hnz e he u hu
    rcases lt_or_gt_of_ne hnzu with hlt | hgt
    · filter_upwards [hc.eventually (gt_mem_nhds hlt)] with z hz
      simp [sgn, not_lt.mpr (le_of_lt hz), not_lt.mpr (le_of_lt hlt)]
    · filter_upwards [hc.eventually (lt_mem_nhds hgt)] with z hz; simp [sgn, hz, hgt]
  have hsgn_abs : ∀ e ∈ atlas (Euc (d + 1)) L, ∀ u ∈ e.target,
      sgn e u * chartForm μ e u eVec = |chartForm μ e u eVec| := fun e he u hu => by
    have hnzu : chartForm μ e u eVec ≠ 0 := hnz e he u hu
    rcases lt_or_gt_of_ne hnzu with hlt | hgt
    · simp [sgn, not_lt.mpr (le_of_lt hlt), abs_of_neg hlt]
    · simp [sgn, hgt, abs_of_pos hgt]
  have hsgn_tr : ∀ {e₁ e₂}, e₁ ∈ atlas (Euc (d + 1)) L → e₂ ∈ atlas (Euc (d + 1)) L →
      ∀ {y}, y ∈ e₁.source → y ∈ e₂.source → ∀ (ν : DiffForm (d + 1) (d + 1) L),
        sgn e₂ (e₂ y) * chartForm ν e₂ (e₂ y) eVec =
          |LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ y)).toLinearMap| *
            (sgn e₁ (e₁ y) * chartForm ν e₁ (e₁ y) eVec) := by
    intro e₁ e₂ he₁ he₂ y hy₁ hy₂ ν
    have hμ_tr : chartForm μ e₂ (e₂ y) eVec =
        LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ y)).toLinearMap * chartForm μ e₁ (e₁ y) eVec := by
      rw [chartForm_transition μ he₁ he₂ hy₁ hy₂, alt_comp_eVec]
    have hν_tr : chartForm ν e₂ (e₂ y) eVec =
        LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ y)).toLinearMap * chartForm ν e₁ (e₁ y) eVec := by
      rw [chartForm_transition ν he₁ he₂ hy₁ hy₂, alt_comp_eVec]
    set D := LinearMap.det (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ y)).toLinearMap
    set m₁ := chartForm μ e₁ (e₁ y) eVec
    have hD : D ≠ 0 := (transition_det_ne_zero he₁ he₂ hy₁ hy₂).2
    have hm₁ : m₁ ≠ 0 := hnz e₁ he₁ (e₁ y) (e₁.map_source hy₁)
    have hsD : sgn e₂ (e₂ y) * D = |D| * sgn e₁ (e₁ y) := by
      change (open Classical in if 0 < chartForm μ e₂ (e₂ y) eVec then (1 : ℝ) else -1) * D =
        |D| * (open Classical in if 0 < m₁ then (1 : ℝ) else -1)
      rw [hμ_tr]
      rcases lt_or_gt_of_ne hD with hDn | hDp <;> rcases lt_or_gt_of_ne hm₁ with hmn | hmp
      · simp [mul_pos_of_neg_of_neg hDn hmn, not_lt.mpr (le_of_lt hmn), abs_of_neg hDn]
      · simp [not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos hDn hmp)), hmp, abs_of_neg hDn]
      · simp [not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hDp hmn)),
          not_lt.mpr (le_of_lt hmn), abs_of_pos hDp]
      · simp [mul_pos hDp hmp, hmp, abs_of_pos hDp]
    rw [hν_tr, ← mul_assoc, hsD, mul_assoc]
  obtain ⟨ρ, hρ_sub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (I := 𝓡 (d + 1)) L
  have hfin : {i : L | (ρ i : L → ℝ) ≠ 0}.Finite := by
    choose U hU_nhds hU_fin using fun y : L => ρ.locallyFinite y
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover U fun y _ => hU_nhds y
    refine (t.finite_toSet.biUnion fun y _ => hU_fin y).subset fun i hi => ?_
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hi
    obtain ⟨y, hyt, hzy⟩ := Set.mem_iUnion₂.mp (Set.subset_def.mp ht.2 z (Set.mem_univ z))
    exact Set.mem_biUnion hyt ⟨z, hz, hzy⟩
  let S : Finset L := hfin.toFinset
  have hsum_one : ∀ y : L, ∑ i ∈ S, ρ i y = 1 := fun y => by
    have h1 := ρ.sum_eq_one (Set.mem_univ y)
    rwa [finsum_eq_sum_of_support_subset _ fun i hi => by
      exact hfin.mem_toFinset.mpr fun h0 => hi (congrFun h0 y)] at h1
  let intTop (ν : DiffForm (d + 1) (d + 1) L) : ℝ :=
    ∑ i ∈ S, ∫ u in (chartAt (Euc (d + 1)) i).target,
      ρ i ((chartAt (Euc (d + 1)) i).symm u) *
        (sgn (chartAt (Euc (d + 1)) i) u * chartForm ν (chartAt (Euc (d + 1)) i) u eVec)
  have hint_cont : ∀ (i : L) {ν : DiffForm (d + 1) (d + 1) L}, IsSmoothForm ν →
      IntegrableOn (fun u => ρ i ((chartAt (Euc (d + 1)) i).symm u) *
        (sgn (chartAt (Euc (d + 1)) i) u * chartForm ν (chartAt (Euc (d + 1)) i) u eVec))
        (chartAt (Euc (d + 1)) i).target := fun i ν hν => by
    let ei := chartAt (Euc (d + 1)) i
    have hei := chart_mem_atlas (Euc (d + 1)) i
    exact integrableOn_of_compact_in_open ei.open_target
      ((IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _)
        (Set.subset_univ _)).image_of_continuousOn (ei.continuousOn.mono (hρ_sub i)))
      (by rintro _ ⟨y, hy, rfl⟩; exact ei.map_source (hρ_sub i hy))
      (((ρ i).contMDiff.continuous.comp_continuousOn ei.continuousOn_symm).mul
        (ContinuousOn.mul (fun u hu =>
          (continuousAt_const.congr (hsgn_lc ei hei u hu).symm).continuousWithinAt)
          ((ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ eVec).continuous.comp_continuousOn
            (hν ei hei).continuousOn)))
      (fun u hu hnot => by
        have hz : ρ i (ei.symm u) = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨ei.symm u, hm, ei.right_inv hu⟩
        rw [hz, zero_mul])
  have hpos_intTop : 0 < intTop μ := by
    obtain ⟨y₀⟩ := ‹Nonempty L›
    obtain ⟨i₀, hi₀S, hi₀_pos⟩ : ∃ i₀ ∈ S, 0 < ρ i₀ y₀ := by
      by_contra hall; push Not at hall
      linarith [hsum_one y₀, Finset.sum_nonpos fun i (hi : i ∈ S) => hall i hi]
    refine Finset.sum_pos' (fun i _ =>
      setIntegral_nonneg (chartAt (Euc (d + 1)) i).open_target.measurableSet fun u hu => by
        rw [hsgn_abs _ (chart_mem_atlas _ i) u hu]
        exact mul_nonneg (ρ.nonneg i _) (abs_nonneg _)) ⟨i₀, hi₀S, ?_⟩
    let e₀ := chartAt (Euc (d + 1)) i₀
    have he₀ := chart_mem_atlas (Euc (d + 1)) i₀
    have hy₀ : y₀ ∈ e₀.source := hρ_sub i₀ (subset_tsupport _ (ne_of_gt hi₀_pos))
    have hu₀ : e₀ y₀ ∈ e₀.target := e₀.map_source hy₀
    have hval : 0 < ρ i₀ (e₀.symm (e₀ y₀)) * (sgn e₀ (e₀ y₀) * chartForm μ e₀ (e₀ y₀) eVec) := by
      rw [hsgn_abs e₀ he₀ (e₀ y₀) hu₀, e₀.left_inv hy₀]
      exact mul_pos hi₀_pos (abs_pos.mpr (hnz e₀ he₀ (e₀ y₀) hu₀))
    have hc : ContinuousOn (fun u => ρ i₀ (e₀.symm u) * (sgn e₀ u * chartForm μ e₀ u eVec))
        e₀.target :=
      ((ρ i₀).contMDiff.continuous.comp_continuousOn e₀.continuousOn_symm).mul
        (ContinuousOn.mul (fun u hu =>
          (continuousAt_const.congr (hsgn_lc e₀ he₀ u hu).symm).continuousWithinAt)
          ((ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ eVec).continuous.comp_continuousOn
            (hμ e₀ he₀).continuousOn))
    obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (e₀.open_target.mem_nhds hu₀)
        ((hc.continuousAt (e₀.open_target.mem_nhds hu₀)).eventually (lt_mem_nhds hval)))
    exact (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' e₀.open_target.measurableSet).mpr (Eventually.of_forall fun u hu => by
        rw [hsgn_abs e₀ he₀ u hu]; exact mul_nonneg (ρ.nonneg i₀ _) (abs_nonneg _)))
      (hint_cont i₀ hμ)).mpr
      (lt_of_lt_of_le (Metric.measure_ball_pos volume (e₀ y₀) hε_pos)
        (measure_mono fun u hu => ⟨ne_of_gt (hε hu).2, (hε hu).1⟩))
  let βj (j : L) : DiffForm (d + 1) d L := fun y => ρ j y • β y
  have hβj_sm : ∀ j : L, IsSmoothForm (βj j) := fun j e he => by
    have hρ_cd : ContDiffOn ℝ ∞ (fun u => ρ j (e.symm u)) e.target := fun u hu =>
      (ContMDiffAt.contDiffAt ((ρ j).contMDiff.contMDiffAt.comp u
        (contMDiffOn_atlas_symm_helper he hu))).contDiffWithinAt
    exact (hρ_cd.smul (hβ e he)).congr fun u _ => by ext v; rfl
  have hμ_sum : ∀ y : L, μ y = ∑ j ∈ S, manifoldExtDeriv (βj j) y := fun y => by
    let e := chartAt (Euc (d + 1)) y
    have he := chart_mem_atlas (Euc (d + 1)) y
    have hy := mem_chart_source (Euc (d + 1)) y
    have hev : chartForm β e =ᶠ[𝓝 (e y)] ∑ j ∈ S, chartForm (βj j) e := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with u _
      ext v
      have h1 : (∑ j ∈ S, chartForm (βj j) e) u v =
          (∑ j ∈ S, ρ j (e.symm u)) * chartForm β e u v := by
        rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => rfl
      rw [h1, hsum_one, one_mul]
    have hsum_ed : ∀ T : Finset L, extDeriv (∑ j ∈ T, chartForm (βj j) e) (e y) =
        ∑ j ∈ T, extDeriv (chartForm (βj j) e) (e y) := fun T => by
      classical
      refine Finset.induction_on T
        (by ext w; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply])
        fun a T ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      have hda : DifferentiableAt ℝ (chartForm (βj a) e) (e y) :=
        ((hβj_sm a e he).contDiffAt (e.open_target.mem_nhds (e.map_source hy))).differentiableAt
          (by simp)
      have hdT : DifferentiableAt ℝ (fun z => ∑ j ∈ T, chartForm (βj j) e z) (e y) :=
        (ContDiffAt.sum fun j _ => (hβj_sm j e he).contDiffAt
          (e.open_target.mem_nhds (e.map_source hy))).differentiableAt (by simp)
      have hfnT : (∑ j ∈ T, chartForm (βj j) e) = fun z => ∑ j ∈ T, chartForm (βj j) e z :=
        funext fun z => Finset.sum_apply z T _
      change extDeriv (fun z => chartForm (βj a) e z + (∑ j ∈ T, chartForm (βj j) e) z) (e y) = _
      rw [hfnT]; exact extDeriv_fun_add hda hdT
    ext v
    change (extDeriv (chartForm β e) (e y)) (fun r => mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) e y (v r)) =
      (∑ j ∈ S, manifoldExtDeriv (βj j) y) v
    rw [hev.extDeriv_eq, hsum_ed S]
    have hL : (∑ j ∈ S, extDeriv (chartForm (βj j) e) (e y))
        (fun r => mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) e y (v r)) =
        ∑ j ∈ S, manifoldExtDeriv (βj j) y v :=
      ContinuousAlternatingMap.sum_apply _ _
    have hR : (∑ j ∈ S, manifoldExtDeriv (βj j) y) v =
        ∑ j ∈ S, manifoldExtDeriv (βj j) y v :=
      ContinuousAlternatingMap.sum_apply _ _
    exact hL.trans hR.symm
  have hintTop_sum : intTop μ = ∑ j ∈ S, intTop (manifoldExtDeriv (βj j)) := by
    dsimp only [intTop]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finsetSum S fun j _ => hint_cont i (isSmoothForm_extDeriv (hβj_sm j))]
    refine setIntegral_congr_fun (chartAt (Euc (d + 1)) i).open_target.measurableSet fun u _ => ?_
    let ei := chartAt (Euc (d + 1)) i
    have hcf : chartForm μ ei u eVec =
        ∑ j ∈ S, chartForm (manifoldExtDeriv (βj j)) ei u eVec := by
      change μ (ei.symm u) _ = _; rw [hμ_sum, ContinuousAlternatingMap.sum_apply]; rfl
    change ρ i (ei.symm u) * (sgn ei u * chartForm μ ei u eVec) = _
    rw [hcf, Finset.mul_sum, Finset.mul_sum]
  have hintTop_zero : ∀ j ∈ S, intTop (manifoldExtDeriv (βj j)) = 0 := fun j _ => by
    let ν := manifoldExtDeriv (βj j)
    let ej := chartAt (Euc (d + 1)) j
    have hej := chart_mem_atlas (Euc (d + 1)) j
    let Kj : Set (Euc (d + 1)) := ej '' tsupport (ρ j)
    have hKj_sub : Kj ⊆ ej.target := by rintro _ ⟨y, hy, rfl⟩; exact ej.map_source (hρ_sub j hy)
    have hKj_comp : IsCompact Kj :=
      (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _)
        (Set.subset_univ _)).image_of_continuousOn (ej.continuousOn.mono (hρ_sub j))
    have hν_zero : ∀ y, y ∉ ej.source → ν y = 0 := fun y hy => by
      let ey := chartAt (Euc (d + 1)) y
      have hev : chartForm (βj j) ey =ᶠ[𝓝 (ey y)] 0 := by
        filter_upwards [(ey.continuousOn_symm.isOpen_inter_preimage ey.open_target
          (isClosed_tsupport _).isOpen_compl).mem_nhds ⟨ey.map_source (mem_chart_source _ y),
            by simpa [ey.left_inv (mem_chart_source _ y)] using
              fun hm => hy (hρ_sub j hm)⟩] with w hw
        ext v; change ρ j (ey.symm w) * β (ey.symm w) _ = 0
        rw [image_eq_zero_of_notMem_tsupport hw.2, zero_mul]
      have hed : extDeriv (chartForm (βj j) ey) (ey y) = 0 := by
        rw [hev.extDeriv_eq]; ext w
        simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      ext v; change (extDeriv (chartForm (βj j) ey) (ey y)) _ = 0; rw [hed]; rfl
    have hcov : ∀ i ∈ S,
        ∫ u in (chartAt (Euc (d + 1)) i).target,
          ρ i ((chartAt (Euc (d + 1)) i).symm u) *
            (sgn (chartAt (Euc (d + 1)) i) u * chartForm ν (chartAt (Euc (d + 1)) i) u eVec) =
        ∫ w in ej.target, ρ i (ej.symm w) * (sgn ej w * chartForm ν ej w eVec) := fun i _ => by
      let ei := chartAt (Euc (d + 1)) i
      have hei := chart_mem_atlas (Euc (d + 1)) i
      let Ui := ei.target ∩ ei.symm ⁻¹' ej.source
      let Uj := ej.target ∩ ej.symm ⁻¹' ei.source
      have hUi : IsOpen Ui := ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
      have hUj : IsOpen Uj := ej.continuousOn_symm.isOpen_inter_preimage ej.open_target ei.open_source
      have hl : (∫ u in ei.target, ρ i (ei.symm u) * (sgn ei u * chartForm ν ei u eVec)) =
          ∫ u in Ui, ρ i (ei.symm u) * (sgn ei u * chartForm ν ei u eVec) := by
        rw [← integral_indicator ei.open_target.measurableSet,
            ← integral_indicator hUi.measurableSet]
        congr 1; funext u
        by_cases hut : u ∈ ei.target
        · by_cases hus : ei.symm u ∈ ej.source
          · simp [Ui, hut, hus]
          · have hcf0 : chartForm ν ei u eVec = 0 := by
              change ν (ei.symm u) _ = 0; rw [hν_zero _ hus]; rfl
            simp [Ui, hut, hus, hcf0]
        · simp [Ui, hut]
      have hr : (∫ w in ej.target, ρ i (ej.symm w) * (sgn ej w * chartForm ν ej w eVec)) =
          ∫ w in Uj, ρ i (ej.symm w) * (sgn ej w * chartForm ν ej w eVec) := by
        rw [← integral_indicator ej.open_target.measurableSet,
            ← integral_indicator hUj.measurableSet]
        congr 1; funext w
        by_cases hwt : w ∈ ej.target
        · by_cases hws : ej.symm w ∈ ei.source
          · simp [Uj, hwt, hws]
          · simp [Uj, hwt, hws, image_eq_zero_of_notMem_tsupport fun hm => hws (hρ_sub i hm)]
        · simp [Uj, hwt]
      have himg : (ej ∘ ei.symm) '' Ui = Uj := by
        ext w; constructor
        · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
          exact ⟨ej.map_source hu2, by simpa [ej.left_inv hu2] using ei.map_target hu1⟩
        · rintro ⟨hw1, hw2⟩
          exact ⟨ei (ej.symm w),
            ⟨ei.map_source hw2, by simpa [ei.left_inv hw2] using ej.map_target hw1⟩,
            by simp [ei.left_inv hw2, ej.right_inv hw1]⟩
      have hinj : Set.InjOn (ej ∘ ei.symm) Ui :=
        fun _ h₁ _ h₂ he => ei.symm.injOn h₁.1 h₂.1 (ej.injOn h₁.2 h₂.2 he)
      have hfd : ∀ u ∈ Ui, HasFDerivWithinAt (ej ∘ ei.symm) (fderiv ℝ (ej ∘ ei.symm) u) Ui u :=
        fun u hu => (((transition_contDiffOn hej hei).contDiffAt
          (hUi.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      rw [hl, hr, ← himg,
        integral_image_eq_integral_abs_det_fderiv_smul volume hUi.measurableSet hfd hinj]
      refine setIntegral_congr_fun hUi.measurableSet fun u hu => ?_
      have htr : sgn ei (ei (ei.symm u)) * chartForm ν ei (ei (ei.symm u)) eVec =
          |LinearMap.det (fderiv ℝ (ej ∘ ei.symm) (ei (ei.symm u))).toLinearMap| *
            (sgn ej (ej (ei.symm u)) * chartForm ν ej (ej (ei.symm u)) eVec) :=
        hsgn_tr hej hei hu.2 (ei.map_target hu.1) ν
      rw [ei.right_inv hu.1] at htr
      dsimp only [Function.comp_apply, smul_eq_mul]
      rw [ej.left_inv hu.2, htr]; ring
    dsimp only [intTop]; rw [Finset.sum_congr rfl hcov]
    have hν_sm := isSmoothForm_extDeriv (hβj_sm j)
    have hint_j : ∀ i ∈ S,
        IntegrableOn (fun w => ρ i (ej.symm w) * (sgn ej w * chartForm ν ej w eVec)) ej.target :=
      fun i _ => integrableOn_of_compact_in_open ej.open_target hKj_comp hKj_sub
        (((ρ i).contMDiff.continuous.comp_continuousOn ej.continuousOn_symm).mul
          (ContinuousOn.mul (fun w hw =>
            (continuousAt_const.congr (hsgn_lc ej hej w hw).symm).continuousWithinAt)
            ((ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ eVec).continuous.comp_continuousOn
              (hν_sm ej hej).continuousOn)))
        (fun w hw hnot => by
          have hev : chartForm (βj j) ej =ᶠ[𝓝 w] 0 := by
            filter_upwards [(ej.continuousOn_symm.isOpen_inter_preimage ej.open_target
              (isClosed_tsupport _).isOpen_compl).mem_nhds
                ⟨hw, fun hm => hnot ⟨ej.symm w, hm, ej.right_inv hw⟩⟩] with z hz
            ext v; change ρ j (ej.symm z) * β (ej.symm z) _ = 0
            rw [image_eq_zero_of_notMem_tsupport hz.2, zero_mul]
          rw [chartForm_extDeriv (hβj_sm j) hej hw, hev.extDeriv_eq]
          simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply])
    rw [← integral_finsetSum S hint_j,
      setIntegral_congr_fun ej.open_target.measurableSet fun w hw => by
        rw [← Finset.sum_mul, hsum_one, one_mul, chartForm_extDeriv (hβj_sm j) hej hw]]
    let η : Euc (d + 1) → Euc (d + 1) [⋀^Fin d]→L[ℝ] ℝ :=
      fun w => open Classical in if w ∈ ej.target then sgn ej w • chartForm (βj j) ej w else 0
    have hη_zero : ∀ w, w ∉ Kj → η w = 0 := fun w hw => by
      by_cases hwt : w ∈ ej.target
      · have h0 : chartForm (βj j) ej w = 0 := by
          ext v; change ρ j (ej.symm w) * β (ej.symm w) _ = 0
          rw [image_eq_zero_of_notMem_tsupport
            fun hm => hw ⟨ej.symm w, hm, ej.right_inv hwt⟩, zero_mul]
        simp [η, hwt, h0]
      · simp [η, hwt]
    have hη_cd : ContDiff ℝ ∞ η := by
      rw [contDiff_iff_contDiffAt]; intro w
      by_cases hwt : w ∈ ej.target
      · have hev : η =ᶠ[𝓝 w] fun z => sgn ej w • chartForm (βj j) ej z := by
          filter_upwards [ej.open_target.mem_nhds hwt, hsgn_lc ej hej w hwt] with z hz hs
          simp [η, hz, hs]
        exact ((contDiffAt_const (c := sgn ej w)).smul ((hβj_sm j ej hej).contDiffAt
          (ej.open_target.mem_nhds hwt))).congr_of_eventuallyEq hev
      · have hev : η =ᶠ[𝓝 w] 0 := by
          filter_upwards [hKj_comp.isClosed.isOpen_compl.mem_nhds
            fun hm => hwt (hKj_sub hm)] with z hz
          exact hη_zero z hz
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hη_supp : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact hKj_comp
        fun w hw => by_contra fun h => hw (hη_zero w h)
    have hη_in : ∀ w ∈ ej.target,
        sgn ej w * extDeriv (chartForm (βj j) ej) w eVec = extDeriv η w eVec := fun w hw => by
      have hev : η =ᶠ[𝓝 w] fun z => sgn ej w • chartForm (βj j) ej z := by
        filter_upwards [ej.open_target.mem_nhds hw, hsgn_lc ej hej w hw] with z hz hs
        simp [η, hz, hs]
      have hdβ : DifferentiableAt ℝ (chartForm (βj j) ej) w :=
        ((hβj_sm j ej hej).contDiffAt (ej.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hsm : extDeriv (fun z => sgn ej w • chartForm (βj j) ej z) w =
          sgn ej w • extDeriv (chartForm (βj j) ej) w := by
        have hd_sm : DifferentiableAt ℝ (fun z => sgn ej w • chartForm (βj j) ej z) w :=
          (differentiableAt_const (sgn ej w)).smul hdβ
        ext v; rw [extDeriv_apply hd_sm v, ContinuousAlternatingMap.smul_apply,
          extDeriv_apply hdβ v, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hdbs : DifferentiableAt ℝ (fun x => chartForm (βj j) ej x (s.removeNth v)) w :=
          (ContinuousAlternatingMap.apply ℝ (Euc (d + 1)) ℝ (s.removeNth v)).differentiableAt.comp
            w hdβ
        change (-1) ^ s.1 •
          fderiv ℝ (fun x => sgn ej w * chartForm (βj j) ej x (s.removeNth v)) w (v s) = _
        rw [(hdbs.hasFDerivAt.const_mul (sgn ej w)).fderiv, smul_apply, smul_eq_mul,
          zsmul_eq_mul, zsmul_eq_mul]; ring
      rw [hev.extDeriv_eq, hsm]; rfl
    have hη_out : ∀ w, w ∉ ej.target → extDeriv η w eVec = 0 := fun w hw => by
      have hev : η =ᶠ[𝓝 w] 0 := by
        filter_upwards [hKj_comp.isClosed.isOpen_compl.mem_nhds
          fun hm => hw (hKj_sub hm)] with z hz
        exact hη_zero z hz
      rw [hev.extDeriv_eq]; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [setIntegral_congr_fun ej.open_target.measurableSet hη_in,
        setIntegral_eq_integral_of_forall_compl_eq_zero hη_out]
    exact integral_extDeriv_compactSupport η hη_cd hη_supp
  rw [hintTop_sum, Finset.sum_eq_zero hintTop_zero] at hpos_intTop
  exact lt_irrefl 0 hpos_intTop

theorem disproof_main : ¬ (type_of% @OMA.S_mo_308813.main.{u, v}) := by
  rintro ⟨m, hm_pos, M, htopM, ht2M, hscM, _, hchM, hmanM, σ, g, α, hσ, hg, hcod, _, hleaf⟩
  rcases hleaf with ⟨L, htopL, ht2L, hscL, hcompL, hconnL, hchL, hmanL, ι, hι, _, himm, hns, hker⟩
  have : Nonempty L := hconnL.toNonempty
  obtain ⟨y₀⟩ := ‹Nonempty L›
  have heven : Even m := by
    let e₀ := chartAt (Euc m) (ι y₀)
    have he₀ := chart_mem_atlas (Euc m) (ι y₀)
    have hx₀ := mem_chart_source (Euc m) (ι y₀)
    refine even_of_nondeg_alt2 (chartForm σ e₀ (e₀ (ι y₀))) fun v hv => ?_
    have hdv : mfderiv (𝓡 m) (𝓡 m) e₀.symm (e₀ (ι y₀)) v ≠ 0 := fun h0 => hv <| by
      let de : Euc m →L[ℝ] Euc m := mfderiv (𝓡 m) (𝓡 m) e₀ (ι y₀)
      let vw : Euc m := mfderiv (𝓡 m) (𝓡 m) e₀.symm (e₀ (ι y₀)) v
      have h1 : de vw = v := congrArg (fun T => T v) (chart_mfderiv_left_inv he₀ hx₀).1
      have h0' : vw = 0 := h0
      rw [h0', map_zero] at h1; exact h1.symm
    obtain ⟨w, hw⟩ := hσ.2.2 (ι y₀) _ hdv
    refine ⟨mfderiv (𝓡 m) (𝓡 m) e₀ (ι y₀) w, ?_⟩
    have hdw : mfderiv (𝓡 m) (𝓡 m) e₀.symm (e₀ (ι y₀))
        (mfderiv (𝓡 m) (𝓡 m) e₀ (ι y₀) w) = w :=
      congrArg (fun T => T w) (chart_mfderiv_left_inv he₀ hx₀).2
    convert hw using 1
    change σ (e₀.symm (e₀ (ι y₀))) (fun r => mfderiv (𝓡 m) (𝓡 m) e₀.symm (e₀ (ι y₀))
      (![v, mfderiv (𝓡 m) (𝓡 m) e₀ (ι y₀) w] r)) = _
    rw [e₀.left_inv hx₀]; congr 1; funext r; fin_cases r
    · rfl
    · exact hdw
  rcases heven with ⟨n, hn⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  have hm : d + 2 = 2 * n := by omega
  let _ : ChartedSpace (Euc (d + 1)) L := hchL
  have : IsManifold (𝓡 (d + 1)) ∞ L := hmanL
  have hι1 : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 2)) ∞ ι := hι
  obtain ⟨hstar_sm, hstar_ed⟩ := starSigma_smooth_and_extDeriv hm hg hσ hcod
  obtain ⟨hβ_sm, hβ_ed⟩ := pullbackForm_smooth_and_extDeriv hι1 hstar_sm
  rw [hstar_ed] at hβ_ed
  exact no_exact_nowhere_vanishing_top_form (pullbackForm ι (starSigma hm g σ)) hβ_sm
    fun eL heL u hu => by
      rw [hβ_ed]; exact pullback_starAlpha_ne_zero hm hg σ α himm hns hker heL hu

end Mo308813Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308813.main) :=
  Mo308813Proof.disproof_main
