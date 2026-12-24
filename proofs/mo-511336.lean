import OMAStatements.S_mo_511336
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace OMA.Mo511336

noncomputable section

open LinearMap

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Pair := ℂ × ℂ

private def det (x y : Pair) : ℂ := x.1 * y.2 - x.2 * y.1

private theorem det_surj {x : Pair} (hx : x ≠ 0) :
    Function.Surjective (det x) := by
  intro z
  by_cases h : x.1 = 0
  · have h' : x.2 ≠ 0 := fun h' => hx (Prod.ext h h')
    refine ⟨(-z / x.2, 0), ?_⟩
    change x.1 * 0 - x.2 * (-z / x.2) = z
    field_simp
    ring
  · refine ⟨(0, z / x.1), ?_⟩
    change x.1 * (z / x.1) - x.2 * 0 = z
    field_simp
    ring

private def detForm (g : ℂ →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ Pair :=
  LinearMap.mk₂ ℝ (fun x y => g (det x y))
    (by
      intro x x' y
      rw [← map_add]
      apply congrArg g
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring)
    (by
      intro r x y
      rw [← map_smul]
      apply congrArg g
      change (r • x.1) * y.2 - (r • x.2) * y.1 = r • (x.1 * y.2 - x.2 * y.1)
      simp only [Complex.real_smul]
      ring)
    (by
      intro x y y'
      rw [← map_add]
      apply congrArg g
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring)
    (by
      intro r x y
      rw [← map_smul]
      apply congrArg g
      change x.1 * (r • y.2) - x.2 * (r • y.1) = r • (x.1 * y.2 - x.2 * y.1)
      simp only [Complex.real_smul]
      ring)

private theorem det_vanish (f : Pair →ₗ[ℝ] ℝ) (g : ℂ →ₗ[ℝ] ℝ)
    (h : ∀ x y, f x = 0 → f y = 0 → g (det x y) = 0) : g = 0 := by
  by_contra hg
  let B := detForm g
  have hB : B.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hn
    apply hg
    ext z
    obtain ⟨y, rfl⟩ := det_surj hn z
    exact LinearMap.congr_fun hx y
  let S := f.ker
  have hle : S ≤ B.orthogonal S := by
    intro y hy
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => h x y hx hy
  have hdim : Module.finrank ℝ Pair = 4 := by
    simp [Pair, Module.finrank_prod, Complex.finrank_real_complex]
  have hr := f.finrank_range_add_finrank_ker
  have hrle : Module.finrank ℝ f.range ≤ 1 := by
    simpa only [finrank_top, Module.finrank_self] using
      Submodule.finrank_mono (show f.range ≤ ⊤ from le_top)
  have ho := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) S
  rw [hB, inf_bot_eq, finrank_bot, add_zero, hdim] at ho
  have hs := Submodule.finrank_mono hle
  change Module.finrank ℝ f.range + Module.finrank ℝ S = Module.finrank ℝ Pair at hr
  rw [hdim] at hr
  omega

private def line (A : Mat) : ℂ →ₗ[ℝ] Mat where
  toFun z := z • A
  map_add' _ _ := add_smul _ _ _
  map_smul' r z := by
    change (r • z) • A = r • (z • A)
    exact smul_assoc r z A

private def plane (A B : Mat) : Pair →ₗ[ℝ] Mat :=
  (line A).comp (LinearMap.fst ℝ ℂ ℂ) + (line B).comp (LinearMap.snd ℝ ℂ ℂ)

private def comm (A B : Mat) : Mat := A * B - B * A

private theorem comm_plane (A B : Mat) (x y : Pair) :
    comm (plane A B x) (plane A B y) = det x y • comm A B := by
  change (_ * _ - _ * _) = (x.1 * y.2 - x.2 * y.1) • (A * B - B * A)
  change (x.1 • A + x.2 • B) * (y.1 • A + y.2 • B) -
      (y.1 • A + y.2 • B) * (x.1 • A + x.2 • B) = _
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, sub_smul,
    smul_sub, mul_comm y.1 x.1, mul_comm y.1 x.2, mul_comm y.2 x.1, mul_comm y.2 x.2]
  abel

private def D : Mat := !![1, 0; 0, -1]
private def E : Mat := !![0, 1; 0, 0]
private def F : Mat := !![0, 0; 1, 0]
private def P : Mat := (1 / 2 : ℂ) • D

private theorem comm_EF : comm E F = D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, D, E, F, Matrix.mul_apply, Fin.sum_univ_two]

private theorem comm_PE : comm P E = E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, P, D, E, Matrix.mul_apply, Fin.sum_univ_two]

private theorem comm_FP : comm F P = F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [comm, P, D, F, Matrix.mul_apply, Fin.sum_univ_two]

private theorem trace_ker_dim :
    Module.finrank ℝ (Matrix.traceLinearMap (Fin 2) ℝ ℂ).ker = 6 := by
  let t := Matrix.traceLinearMap (Fin 2) ℝ ℂ
  have ht : t.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    refine ⟨!![z, 0; 0, 0], ?_⟩
    change Matrix.trace !![z, 0; 0, 0] = z
    simp [Matrix.trace_fin_two]
  have hd : Module.finrank ℝ Mat = 8 := by
    change Module.finrank ℝ (Fin 2 → Fin 2 → ℂ) = 8
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hr := t.finrank_range_add_finrank_ker
  change Module.finrank ℝ t.range + Module.finrank ℝ t.ker = Module.finrank ℝ Mat at hr
  rw [ht, finrank_top, Complex.finrank_real_complex, hd] at hr
  change Module.finrank ℝ t.ker = 6
  omega

private theorem impossible
    (H : Submodule ℝ Mat) (htrace : ∀ M ∈ H, Matrix.trace M = 0)
    (hcomm : ∀ A ∈ H, ∀ B ∈ H, A * B - B * A ∈ H)
    (hdim : Module.finrank ℝ H = 5) : False := by
  let T := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).ker
  have hT : Module.finrank ℝ T = 6 := trace_ker_dim
  have hHT : H ≤ T := fun M hM => htrace M hM
  have hne : ¬ T ≤ H := by
    intro h
    have hle := Submodule.finrank_mono h
    rw [hT, hdim] at hle
    omega
  obtain ⟨M, hMT, hMH⟩ : ∃ M, M ∈ T ∧ M ∉ H := by
    classical
    by_contra h
    apply hne
    intro m hm
    by_contra h'
    exact h ⟨m, hm, h'⟩
  obtain ⟨f, hf, hfM⟩ :=
    LinearMap.exists_extend_of_notMem (0 : H →ₗ[ℝ] ℝ) hMH 1
  have hzero (A : Mat) (hA : A ∈ H) : f A = 0 :=
    LinearMap.congr_fun hf ⟨A, hA⟩
  have hker : H = T ⊓ f.ker := by
    have h₁ : H ≤ T ⊓ f.ker := fun A hA => ⟨hHT hA, hzero A hA⟩
    have h₂ : T ⊓ f.ker < T := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      have hh : f M = 0 := (h hMT).2
      linarith
    by_contra he
    have h₃ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h₁ he)
    have h₄ := Submodule.finrank_lt_finrank_of_lt h₂
    rw [hdim] at h₃
    rw [hT] at h₄
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt h₃)) h₄
  have hp (A B : Mat) (hA : A.trace = 0) (hB : B.trace = 0) :
      f.comp (line (comm A B)) = 0 := by
    apply det_vanish (f.comp (plane A B))
    intro x y hx hy
    have hm (z : Pair) (hz : f (plane A B z) = 0) : plane A B z ∈ H := by
      rw [hker]
      refine ⟨?_, hz⟩
      change (z.1 • A + z.2 • B).trace = 0
      simp [Matrix.trace_add, Matrix.trace_smul, hA, hB]
    have hc := hzero _ (hcomm _ (hm x hx) _ (hm y hy))
    change f (comm (plane A B x) (plane A B y)) = 0 at hc
    rw [comm_plane] at hc
    exact hc
  have hd := hp E F (by simp [E, Matrix.trace_fin_two]) (by simp [F, Matrix.trace_fin_two])
  have he := hp P E (by simp [P, D, Matrix.trace_fin_two])
    (by simp [E, Matrix.trace_fin_two])
  have hh := hp F P (by simp [F, Matrix.trace_fin_two])
    (by simp [P, D, Matrix.trace_fin_two])
  rw [comm_EF] at hd
  rw [comm_PE] at he
  rw [comm_FP] at hh
  have htr : M 0 0 + M 1 1 = 0 := by
    change M.trace = 0 at hMT
    simpa only [Matrix.trace_fin_two] using hMT
  have hspan : M = M 0 0 • D + M 0 1 • E + M 1 0 • F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, E, F]
    linear_combination htr
  have hD : f (M 0 0 • D) = 0 := LinearMap.congr_fun hd _
  have hE : f (M 0 1 • E) = 0 := LinearMap.congr_fun he _
  have hF : f (M 1 0 • F) = 0 := LinearMap.congr_fun hh _
  have hf0 : f M = 0 := by
    conv_lhs => rw [hspan]
    rw [map_add, map_add, hD, hE, hF]
    simp
  linarith

end

end OMA.Mo511336

theorem OMA.solution : type_of% @OMA.S_mo_511336.main := by
  rintro ⟨H, htrace, hcomm, hdim⟩
  exact OMA.Mo511336.impossible H htrace hcomm hdim
