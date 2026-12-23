import OMAStatements.S_arxiv_2101_03538

namespace Fab4AO
open OMA.S_arxiv_2101_03538

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def T : Mat := !![1, 0; 0, -1]
def P : Mat := !![1, 1; 0, 0]

theorem TT : T * T = 1 := by
  simp [T, Matrix.mul_fin_two, Matrix.one_fin_two]

theorem TT' (M : Mat) : M * T * T = M := by
  rw [mul_assoc, TT, mul_one]

theorem TP : T * P = P := by
  simp [T, P, Matrix.mul_fin_two]

def φ₀ : Generator 2 → Mat
  | .loop _ => T
  | .crossing (.braid _ _) => 1
  | .crossing (.singular _) => P

noncomputable def Φf : Free 2 →ₐ[ℂ] Mat := FreeAlgebra.lift ℂ φ₀

theorem Φf_ι (x : Generator 2) : Φf (FreeAlgebra.ι ℂ x) = φ₀ x := by
  simp [Φf]

theorem rel_ok : ∀ x y : Free 2, Relations 1 2 x y → Φf x = Φf y := by
  intro x y h
  cases h with
  | tPFar i h => exact absurd h (by have := i.isLt; omega)
  | quadratic i => simp [g, Φf_ι, φ₀]
  | _ => simp [t, g, p, Φf_ι, φ₀, TT, TT']

noncomputable def Φ : Hecke 1 2 →ₐ[ℂ] Mat :=
  RingQuot.liftAlgHom ℂ ⟨Φf, rel_ok⟩

theorem Φ_word (w : List (Generator 2)) : Φ (word 1 w) = (w.map φ₀).prod := by
  unfold word
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Φ]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  exact Φf_ι x

theorem prod_loop : ∀ w : List (Generator 2), (∀ x ∈ w, degree x = 0) →
    (w.map φ₀).prod * P = P := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons x w ih =>
    intro h
    have hx := h x (List.mem_cons_self)
    have hw := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.prod_cons, mul_assoc, hw]
    match x, hx with
    | .loop _, _ => exact TP
    | .crossing (.braid _ _), _ => exact one_mul P
    | .crossing (.singular _), hx => exact absurd hx (by simp [degree, crossingDegree])

theorem prod_cross : ∀ w : List (Crossing 2), (w.map crossingDegree).sum = 1 →
    ((w.map Generator.crossing).map φ₀).prod = P := by
  have gen : ∀ w : List (Crossing 2),
      ((w.map Generator.crossing).map φ₀).prod = P ^ (w.map crossingDegree).sum := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons]
      cases x with
      | braid i b => simp [φ₀, crossingDegree]
      | singular i =>
        simp only [φ₀, crossingDegree]
        rw [add_comm, pow_succ']
  intro w hw
  rw [gen w, hw, pow_one]

theorem loop_deg (prime : Bool) (i : Fin 2) (k : ℤ) : ∀ x ∈ loopPower prime i k, degree x = 0 := by
  intro x hx
  simp only [loopPower, List.mem_flatten, List.mem_replicate] at hx
  obtain ⟨l, ⟨_, rfl⟩, hx⟩ := hx
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
  rcases hx with (⟨j, _, rfl⟩ | rfl) | ⟨j, _, rfl⟩ <;> rfl

def ℓ : Mat →ₗ[ℂ] ℂ where
  toFun := fun M => M 0 0 - M 0 1
  map_add' := by intro a b; simp only [Matrix.add_apply]; ring
  map_smul' := by intro c a; simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem typeA_im (L : Mat) (hL : L * P = P) : ∀ a ∈ typeA 1 2 1, ℓ (L * Φ a) = 0 := by
  intro a ha
  have hle : typeA 1 2 1 ≤ LinearMap.ker (ℓ.comp ((LinearMap.mulLeft ℂ L).comp Φ.toLinearMap)) := by
    unfold typeA
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.mulLeft_apply]
    rw [Φ_word, prod_cross w hw, hL]
    simp [ℓ, P]
  have := hle ha
  simpa only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply] using this

end Fab4AO

open Fab4AO OMA.S_arxiv_2101_03538 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_03538.main) := by
  intro h
  have h1 := h 1 2 1 (by norm_num) false
  have hmem : word 1 [Generator.crossing (.singular (0 : Fin (2 - 1))), Generator.loop false] ∈
      component 1 2 1 := Submodule.subset_span ⟨_, rfl, rfl⟩
  rw [← h1] at hmem
  have hle : Submodule.span ℂ (candidates 1 2 1 false) ≤ LinearMap.ker (ℓ.comp Φ.toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨ks, a, _, ha, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [map_mul, Φ_word]
    apply typeA_im _ _ a ha
    apply prod_loop
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨⟨i, k⟩, _, hx⟩ := hx
    exact loop_deg false i k x hx
  have h2 := hle hmem
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h2
  rw [Φ_word] at h2
  simp [ℓ, φ₀, P, T, Matrix.mul_fin_two] at h2
