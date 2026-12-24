import OMAReductions.R_mo_337937_R1
import Mathlib

/-!
Proof of `mo-337937.R1.H3`: explicit tensor-square splitting of the 3-dimensional
tetrahedral representation into trace (dim 1), off-diagonal sums (dim 3, self-intertwining),
traceless diagonal (dim 2), and off-diagonal differences (dim 3, antisymmetric).
-/

open scoped TensorProduct
open OMA.S_mo_337937

private def basis3 (i : Fin 3) : Coordinates 3 := Pi.single i (1 : ℝ)

private def block2Cycle : Coordinates 2 ≃ₗ[ℝ] Coordinates 2 where
  toFun v := ![v 1, -v 0 - v 1]
  invFun v := ![-v 0 - v 1, v 0]
  left_inv v := by
    ext i; fin_cases i
    · dsimp; ring
    · rfl
  right_inv v := by
    ext i; fin_cases i
    · rfl
    · dsimp; ring
  map_add' x y := by
    ext i; fin_cases i
    · rfl
    · dsimp; ring
  map_smul' r x := by
    ext i; fin_cases i
    · rfl
    · dsimp; ring

private def splitBilinFun (x y : Coordinates 3) : Blocks tetraDims :=
  fun j =>
    match j with
    | ⟨0, _⟩ => ![x 0 * y 0 + x 1 * y 1 + x 2 * y 2]
    | ⟨1, _⟩ => ![x 1 * y 2 + x 2 * y 1, x 2 * y 0 + x 0 * y 2, x 0 * y 1 + x 1 * y 0]
    | ⟨2, _⟩ => ![x 0 * y 0 - x 1 * y 1, x 1 * y 1 - x 2 * y 2]
    | ⟨3, _⟩ => ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private lemma coord_add_apply {n : ℕ} (v w : Coordinates n) (k : Fin n) :
    (v + w) k = v k + w k := rfl

private lemma coord_smul_apply {n : ℕ} (r : ℝ) (v : Coordinates n) (k : Fin n) :
    (r • v) k = r * v k := rfl

private lemma coord_neg_apply {n : ℕ} (v : Coordinates n) (k : Fin n) :
    (-v) k = -(v k) := rfl

private lemma tetraCycle_apply (v : Coordinates 3) : tetraCycle v = ![v 1, v 2, v 0] := rfl
private lemma tetraFlip_apply (v : Coordinates 3) : tetraFlip v = ![v 0, -v 1, -v 2] := rfl
private lemma block2Cycle_apply (v : Coordinates 2) : block2Cycle v = ![v 1, -v 0 - v 1] := rfl
private lemma one_coord_apply {n : ℕ} (v : Coordinates n) :
    (1 : Coordinates n ≃ₗ[ℝ] Coordinates n) v = v := rfl

private lemma splitBilinFun_add_right (x y₁ y₂ : Coordinates 3) :
    splitBilinFun x (y₁ + y₂) = splitBilinFun x y₁ + splitBilinFun x y₂ := by
  ext j k
  change splitBilinFun x (y₁ + y₂) j k = splitBilinFun x y₁ j k + splitBilinFun x y₂ j k
  fin_cases j <;> fin_cases k <;> simp [splitBilinFun] <;> ring

private lemma splitBilinFun_smul_right (x : Coordinates 3) (r : ℝ) (y : Coordinates 3) :
    splitBilinFun x (r • y) = r • splitBilinFun x y := by
  ext j k
  change splitBilinFun x (r • y) j k = r * splitBilinFun x y j k
  fin_cases j <;> fin_cases k <;> simp [splitBilinFun] <;> ring

private lemma splitBilinFun_add_left (x₁ x₂ y : Coordinates 3) :
    splitBilinFun (x₁ + x₂) y = splitBilinFun x₁ y + splitBilinFun x₂ y := by
  ext j k
  change splitBilinFun (x₁ + x₂) y j k = splitBilinFun x₁ y j k + splitBilinFun x₂ y j k
  fin_cases j <;> fin_cases k <;> simp [splitBilinFun] <;> ring

private lemma splitBilinFun_smul_left (r : ℝ) (x y : Coordinates 3) :
    splitBilinFun (r • x) y = r • splitBilinFun x y := by
  ext j k
  change splitBilinFun (r • x) y j k = r * splitBilinFun x y j k
  fin_cases j <;> fin_cases k <;> simp [splitBilinFun] <;> ring

private def splitBilin : Coordinates 3 →ₗ[ℝ] Coordinates 3 →ₗ[ℝ] Blocks tetraDims where
  toFun x :=
    { toFun := fun y => splitBilinFun x y
      map_add' := splitBilinFun_add_right x
      map_smul' := splitBilinFun_smul_right x }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    exact splitBilinFun_add_left x₁ x₂ y
  map_smul' r x := by
    apply LinearMap.ext; intro y
    exact splitBilinFun_smul_left r x y

private noncomputable def splitFwd : TensorSquare 3 →ₗ[ℝ] Blocks tetraDims :=
  TensorProduct.lift splitBilin

private noncomputable def splitBwd : Blocks tetraDims →ₗ[ℝ] TensorSquare 3 where
  toFun v :=
    let v0 : Coordinates 1 := v 0
    let v1 : Coordinates 3 := v 1
    let v2 : Coordinates 2 := v 2
    let v3 : Coordinates 3 := v 3
    ((v0 0 + 2 * v2 0 + v2 1) / 3) • (basis3 0 ⊗ₜ[ℝ] basis3 0) +
    ((v0 0 - v2 0 + v2 1) / 3) • (basis3 1 ⊗ₜ[ℝ] basis3 1) +
    ((v0 0 - v2 0 - 2 * v2 1) / 3) • (basis3 2 ⊗ₜ[ℝ] basis3 2) +
    ((v1 0 + v3 0) / 2) • (basis3 1 ⊗ₜ[ℝ] basis3 2) +
    ((v1 0 - v3 0) / 2) • (basis3 2 ⊗ₜ[ℝ] basis3 1) +
    ((v1 1 + v3 1) / 2) • (basis3 2 ⊗ₜ[ℝ] basis3 0) +
    ((v1 1 - v3 1) / 2) • (basis3 0 ⊗ₜ[ℝ] basis3 2) +
    ((v1 2 + v3 2) / 2) • (basis3 0 ⊗ₜ[ℝ] basis3 1) +
    ((v1 2 - v3 2) / 2) • (basis3 1 ⊗ₜ[ℝ] basis3 0)
  map_add' v w := by
    have h0 : ∀ k : Fin 1, ((v + w) 0 : Coordinates 1) k = (v 0 : Coordinates 1) k + (w 0 : Coordinates 1) k := fun _ => rfl
    have h1 : ∀ k : Fin 3, ((v + w) 1 : Coordinates 3) k = (v 1 : Coordinates 3) k + (w 1 : Coordinates 3) k := fun _ => rfl
    have h2 : ∀ k : Fin 2, ((v + w) 2 : Coordinates 2) k = (v 2 : Coordinates 2) k + (w 2 : Coordinates 2) k := fun _ => rfl
    have h3 : ∀ k : Fin 3, ((v + w) 3 : Coordinates 3) k = (v 3 : Coordinates 3) k + (w 3 : Coordinates 3) k := fun _ => rfl
    dsimp only
    rw [h0 0, h1 0, h1 1, h1 2, h2 0, h2 1, h3 0, h3 1, h3 2]
    module
  map_smul' r v := by
    have h0 : ∀ k : Fin 1, ((r • v) 0 : Coordinates 1) k = r * (v 0 : Coordinates 1) k := fun _ => rfl
    have h1 : ∀ k : Fin 3, ((r • v) 1 : Coordinates 3) k = r * (v 1 : Coordinates 3) k := fun _ => rfl
    have h2 : ∀ k : Fin 2, ((r • v) 2 : Coordinates 2) k = r * (v 2 : Coordinates 2) k := fun _ => rfl
    have h3 : ∀ k : Fin 3, ((r • v) 3 : Coordinates 3) k = r * (v 3 : Coordinates 3) k := fun _ => rfl
    dsimp only [RingHom.id_apply]
    rw [h0 0, h1 0, h1 1, h1 2, h2 0, h2 1, h3 0, h3 1, h3 2]
    module

private lemma coord3_decomp (x : Coordinates 3) :
    x = x 0 • basis3 0 + x 1 • basis3 1 + x 2 • basis3 2 := by
  ext i
  fin_cases i <;> simp [basis3]

private lemma split_left_inv (t : TensorSquare 3) : splitBwd (splitFwd t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y =>
    have hxy : x ⊗ₜ[ℝ] y =
        (x 0 * y 0) • (basis3 0 ⊗ₜ[ℝ] basis3 0) +
        (x 1 * y 1) • (basis3 1 ⊗ₜ[ℝ] basis3 1) +
        (x 2 * y 2) • (basis3 2 ⊗ₜ[ℝ] basis3 2) +
        (x 1 * y 2) • (basis3 1 ⊗ₜ[ℝ] basis3 2) +
        (x 2 * y 1) • (basis3 2 ⊗ₜ[ℝ] basis3 1) +
        (x 2 * y 0) • (basis3 2 ⊗ₜ[ℝ] basis3 0) +
        (x 0 * y 2) • (basis3 0 ⊗ₜ[ℝ] basis3 2) +
        (x 0 * y 1) • (basis3 0 ⊗ₜ[ℝ] basis3 1) +
        (x 1 * y 0) • (basis3 1 ⊗ₜ[ℝ] basis3 0) := by
      conv_lhs => rw [coord3_decomp x, coord3_decomp y]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      module
    conv_rhs => rw [hxy]
    have hfw : splitFwd (x ⊗ₜ[ℝ] y) = splitBilinFun x y := rfl
    rw [hfw]
    dsimp only [splitBwd, LinearMap.coe_mk, AddHom.coe_mk, splitBilinFun]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    module

private lemma split_right_inv (v : Blocks tetraDims) : splitFwd (splitBwd v) = v := by
  ext j k
  simp only [splitBwd, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    splitFwd, TensorProduct.lift.tmul, splitBilin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> fin_cases k <;> simp [splitBilinFun, basis3] <;> ring

private noncomputable def tetraSplit : Splitting 3 tetraDims :=
  LinearEquiv.ofLinearMap splitFwd splitBwd
    (LinearMap.ext split_right_inv) (LinearMap.ext split_left_inv)

private def tetraActions : Bool → Actions 3 tetraDims
  | true => (tetraCycle, fun j => match j with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => tetraCycle
      | ⟨2, _⟩ => block2Cycle
      | ⟨3, _⟩ => tetraCycle)
  | false => (tetraFlip, fun j => match j with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => tetraFlip
      | ⟨2, _⟩ => 1
      | ⟨3, _⟩ => tetraFlip)

private lemma tetraSplit_tmul (a b : Coordinates 3) :
    tetraSplit (a ⊗ₜ[ℝ] b) = splitBilinFun a b := by
  simp [tetraSplit, splitFwd, splitBilin]

private lemma tetraSplit_parity : HasParity tetraSplit := by
  intro t j
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Pi.zero_apply, neg_zero, ite_self]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    split_ifs <;> abel
  | tmul x y =>
    ext k
    rw [TensorProduct.comm_tmul, tetraSplit_tmul, tetraSplit_tmul]
    fin_cases j
    · fin_cases k; change splitBilinFun y x 0 _ = splitBilinFun x y 0 _; dsimp [splitBilinFun]; ring
    · fin_cases k <;> (change splitBilinFun y x 1 _ = splitBilinFun x y 1 _; dsimp [splitBilinFun]; ring)
    · fin_cases k <;> (change splitBilinFun y x 2 _ = splitBilinFun x y 2 _; dsimp [splitBilinFun]; ring)
    · fin_cases k <;> (change splitBilinFun y x 3 _ = -(splitBilinFun x y 3 _); dsimp [splitBilinFun]; ring)

private lemma tetraActions_compat (i : Bool) : Compatible tetraSplit (tetraActions i) := by
  cases i
  · refine ⟨rfl, fun t j => ?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul x y =>
      ext k
      rw [TensorProduct.congr_tmul, tetraSplit_tmul, tetraSplit_tmul]
      fin_cases j
      · fin_cases k
        simp only [tetraActions, one_coord_apply]
        change splitBilinFun (tetraFlip x) (tetraFlip y) 0 _ = splitBilinFun x y 0 _
        simp [splitBilinFun, tetraFlip_apply]
      · fin_cases k <;>
        (change splitBilinFun (tetraFlip x) (tetraFlip y) 1 _ = tetraFlip (splitBilinFun x y 1) _;
         simp [splitBilinFun, tetraFlip_apply] <;> ring)
      · fin_cases k <;>
        (simp only [tetraActions, one_coord_apply];
         change splitBilinFun (tetraFlip x) (tetraFlip y) 2 _ = splitBilinFun x y 2 _;
         simp [splitBilinFun, tetraFlip_apply])
      · fin_cases k <;>
        (change splitBilinFun (tetraFlip x) (tetraFlip y) 3 _ = tetraFlip (splitBilinFun x y 3) _;
         simp [splitBilinFun, tetraFlip_apply] <;> ring)
  · refine ⟨rfl, fun t j => ?_⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul x y =>
      ext k
      rw [TensorProduct.congr_tmul, tetraSplit_tmul, tetraSplit_tmul]
      fin_cases j
      · fin_cases k
        simp only [tetraActions, one_coord_apply]
        change splitBilinFun (tetraCycle x) (tetraCycle y) 0 _ = splitBilinFun x y 0 _
        simp [splitBilinFun, tetraCycle_apply]; ring
      · fin_cases k <;>
        (change splitBilinFun (tetraCycle x) (tetraCycle y) 1 _ = tetraCycle (splitBilinFun x y 1) _;
         simp [splitBilinFun, tetraCycle_apply])
      · fin_cases k <;>
        (change splitBilinFun (tetraCycle x) (tetraCycle y) 2 _ = block2Cycle (splitBilinFun x y 2) _;
         simp [splitBilinFun, tetraCycle_apply, block2Cycle_apply])
      · fin_cases k <;>
        (change splitBilinFun (tetraCycle x) (tetraCycle y) 3 _ = tetraCycle (splitBilinFun x y 3) _;
         simp [splitBilinFun, tetraCycle_apply])

private lemma irred_dim1 (f : Bool → Coordinates 1 ≃ₗ[ℝ] Coordinates 1) :
    IrreducibleFamily f := by
  intro U _
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    rw [eq_top_iff]
    have hex : ∃ v ∈ U, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hU ((Submodule.eq_bot_iff U).mpr h)
    obtain ⟨v, hvU, hv0⟩ := hex
    have hv0' : v 0 ≠ 0 := by
      intro hz
      apply hv0
      ext i
      fin_cases i
      exact hz
    intro w _
    have hw : w = (w 0 / v 0) • v := by
      ext i
      fin_cases i
      simp [div_mul_cancel₀ _ hv0']
    rw [hw]
    exact U.smul_mem _ hvU

private lemma irred_dim2_aux :
    IrreducibleFamily (fun i : Bool => match i with | true => block2Cycle | false => 1) := by
  intro U hU
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hex : ∃ v ∈ U, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot ((Submodule.eq_bot_iff U).mpr h)
    obtain ⟨v, hvU, hv0⟩ := hex
    have hwU : block2Cycle v ∈ U := hU true v hvU
    set a := v 0
    set b := v 1
    have hdet : a ^ 2 + a * b + b ^ 2 ≠ 0 := by
      intro hz
      have hsq : (a + b / 2) ^ 2 + 3 / 4 * b ^ 2 = 0 := by linarith
      have hb : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
      have ha : a = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
      apply hv0
      ext i
      fin_cases i
      · exact ha
      · exact hb
    intro z _
    set Δ := a ^ 2 + a * b + b ^ 2
    have hz : z = (((a + b) * z 0 + b * z 1) / Δ) • v +
        ((b * z 0 - a * z 1) / Δ) • block2Cycle v := by
      ext i
      fin_cases i
      · change z 0 = (((a + b) * z 0 + b * z 1) / Δ) * a +
          ((b * z 0 - a * z 1) / Δ) * b
        rw [show (((a + b) * z 0 + b * z 1) / Δ) * a + ((b * z 0 - a * z 1) / Δ) * b =
            (z 0 * Δ) / Δ by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; dsimp only [Δ]; ring]
        exact (mul_div_cancel_right₀ (z 0) hdet).symm
      · change z 1 = (((a + b) * z 0 + b * z 1) / Δ) * b +
          ((b * z 0 - a * z 1) / Δ) * (-a - b)
        rw [show (((a + b) * z 0 + b * z 1) / Δ) * b + ((b * z 0 - a * z 1) / Δ) * (-a - b) =
            (z 1 * Δ) / Δ by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]; congr 1; dsimp only [Δ]; ring]
        exact (mul_div_cancel_right₀ (z 1) hdet).symm
    rw [hz]
    exact U.add_mem (U.smul_mem _ hvU) (U.smul_mem _ hwU)

private lemma irred_dim3 (f : Bool → Coordinates 3 ≃ₗ[ℝ] Coordinates 3)
    (ht : f true = tetraCycle) (hf : f false = tetraFlip) :
    IrreducibleFamily f := by
  intro U hU
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hcyc : ∀ x ∈ U, tetraCycle x ∈ U := fun x hx => ht ▸ hU true x hx
    have hflp : ∀ x ∈ U, tetraFlip x ∈ U := fun x hx => hf ▸ hU false x hx
    have hex : ∃ v ∈ U, v ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot ((Submodule.eq_bot_iff U).mpr h)
    obtain ⟨v, hvU, hv0⟩ := hex
    have hnz : ∃ u ∈ U, u 0 ≠ 0 := by
      by_cases h0 : v 0 ≠ 0
      · exact ⟨v, hvU, h0⟩
      by_cases h1 : v 1 ≠ 0
      · exact ⟨tetraCycle v, hcyc v hvU, by simpa [tetraCycle] using h1⟩
      have h2 : v 2 ≠ 0 := by
        intro h2
        apply hv0
        ext i
        fin_cases i
        · exact not_not.mp h0
        · exact not_not.mp h1
        · exact h2
      exact ⟨tetraCycle (tetraCycle v), hcyc _ (hcyc v hvU), by simpa [tetraCycle] using h2⟩
    obtain ⟨u, huU, hu0⟩ := hnz
    have hsum : u + tetraFlip u ∈ U := U.add_mem huU (hflp u huU)
    have hb0 : basis3 0 ∈ U := by
      have heq : basis3 0 = (1 / (2 * u 0)) • (u + tetraFlip u) := by
        ext i
        fin_cases i
        · change (1 : ℝ) = (1 / (2 * u 0)) * (u 0 + u 0)
          field_simp [hu0]; ring
        · change (0 : ℝ) = (1 / (2 * u 0)) * (u 1 + -u 1)
          ring
        · change (0 : ℝ) = (1 / (2 * u 0)) * (u 2 + -u 2)
          ring
      rw [heq]
      exact U.smul_mem _ hsum
    have hb2 : basis3 2 ∈ U := by
      have heq : basis3 2 = tetraCycle (basis3 0) := by
        ext i; fin_cases i <;> simp [basis3, tetraCycle]
      rw [heq]
      exact hcyc _ hb0
    have hb1 : basis3 1 ∈ U := by
      have heq : basis3 1 = tetraCycle (basis3 2) := by
        ext i; fin_cases i <;> simp [basis3, tetraCycle]
      rw [heq]
      exact hcyc _ hb2
    intro w _
    rw [coord3_decomp w]
    exact U.add_mem (U.add_mem (U.smul_mem _ hb0) (U.smul_mem _ hb1)) (U.smul_mem _ hb2)

theorem OMA.solution : OMA.R_mo_337937_R1.H3 := by
  refine ⟨tetraSplit, tetraActions, rfl, rfl, tetraSplit_parity, tetraActions_compat, ?_, ?_, ?_⟩
  · exact irred_dim3 (fun i => (tetraActions i).1) rfl rfl
  · intro j
    fin_cases j
    · exact irred_dim1 _
    · exact irred_dim3 (fun i => (tetraActions i).2 1) rfl rfl
    · have h2 : (fun i : Bool => (tetraActions i).2 2) =
          (fun i : Bool => match i with | true => block2Cycle | false => 1) := by
        funext i; cases i <;> rfl
      change IrreducibleFamily (fun i : Bool => (tetraActions i).2 2)
      rw [h2]
      exact irred_dim2_aux
    · exact irred_dim3 (fun i => (tetraActions i).2 3) rfl rfl
  · refine ⟨LinearEquiv.refl ℝ (Coordinates 3), fun i x => ?_⟩
    cases i <;> rfl
