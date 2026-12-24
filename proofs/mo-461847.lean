import OMAStatements.S_mo_461847
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

open OMA.S_mo_461847
open scoped TensorProduct
open Submodule LinearMap

namespace OMA.P_mo_461847

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
  [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]

noncomputable def pr (d : Module.End ℝ E) : Module.End ℝ E :=
  (⨆ k : ℕ, LinearMap.ker (d ^ k)).projection
    (⨅ k : ℕ, LinearMap.range (d ^ k)) d.isCompl_iSup_ker_pow_iInf_range_pow

lemma pow_intertwine (d : Module.End ℝ E) (e : Module.End ℝ F)
    (f : E →ₗ[ℝ] F) (h : f.comp d = e.comp f) (k : ℕ) (x : E) :
    f ((d ^ k) x) = (e ^ k) (f x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [show f (d ((d ^ k) x)) = e (f ((d ^ k) x)) from LinearMap.congr_fun h _ , ih]

lemma pr_natural (d : Module.End ℝ E) (e : Module.End ℝ F)
    (f : E →ₗ[ℝ] F) (h : f.comp d = e.comp f) :
    f.comp (pr d) = (pr e).comp f := by
  classical
  obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ :=
    (d.eventually_iSup_ker_pow_eq.and (d.eventually_iInf_range_pow_eq.and
      (e.eventually_iSup_ker_pow_eq.and e.eventually_iInf_range_pow_eq))).exists
  have hk (x : E) (hx : x ∈ ⨆ j : ℕ, LinearMap.ker (d ^ j)) :
      f x ∈ ⨆ j : ℕ, LinearMap.ker (e ^ j) := by
    rw [hk₁, LinearMap.mem_ker] at hx
    rw [hk₃, LinearMap.mem_ker, ← pow_intertwine d e f h, hx, map_zero]
  have hr (x : E) (hx : x ∈ ⨅ j : ℕ, LinearMap.range (d ^ j)) :
      f x ∈ ⨅ j : ℕ, LinearMap.range (e ^ j) := by
    rw [hk₂] at hx
    rw [hk₄]
    obtain ⟨y, rfl⟩ := hx
    exact ⟨f y, (pow_intertwine d e f h k y).symm⟩
  ext x
  change f (pr d x) = pr e (f x)
  have hx : x = pr d x + (x - pr d x) := by abel
  have ha := hk (pr d x) (Submodule.projection_apply_mem _ _)
  have hb := hr (x - pr d x) (Submodule.sub_projection_mem _ _)
  conv_rhs => rw [hx, map_add, map_add]
  have hleft : pr e (f (pr d x)) = f (pr d x) :=
    Submodule.projection_apply_of_mem_left _ ha
  have hright : pr e (f (x - pr d x)) = 0 :=
    Submodule.projection_apply_of_mem_right _ hb
  rw [hleft, hright, add_zero]

noncomputable def diff (V W : Object) : Module.End ℝ (V ⊗[ℝ] W) :=
  TensorProduct.map V.action LinearMap.id - TensorProduct.map LinearMap.id W.action

noncomputable def binary : Binary where
  atPair V W := pr (diff V W)
  natural V W X Y f g hf hg := by
    apply pr_natural
    unfold diff
    rw [LinearMap.comp_sub, LinearMap.sub_comp, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
    simp only [LinearMap.comp_id, LinearMap.id_comp]
    rw [Intertwines] at hf hg
    rw [hf, hg]

noncomputable abbrev scalar (a : ℝ) : Object where
  carrier := ℝ
  action := a • LinearMap.id

lemma diff_scalar (a b : ℝ) :
    diff (scalar a) (scalar b) = (a - b) • (1 : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) := by
  change TensorProduct.map (a • LinearMap.id) LinearMap.id -
    TensorProduct.map LinearMap.id (b • LinearMap.id) = _
  rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    TensorProduct.map_id]
  exact (sub_smul a b (1 : Module.End ℝ (ℝ ⊗[ℝ] ℝ))).symm

lemma scalar_eval (a b : ℝ) :
    TensorProduct.lid ℝ ℝ (binary.atPair (scalar a) (scalar b) (1 ⊗ₜ[ℝ] 1)) =
      if a = b then 1 else 0 := by
  classical
  change TensorProduct.lid ℝ ℝ (pr (diff (scalar a) (scalar b)) (1 ⊗ₜ[ℝ] 1)) = _
  rw [diff_scalar]
  split_ifs with h
  · subst b
    simp only [sub_self, zero_smul]
    unfold pr
    rw [Submodule.projection_apply_of_mem_left]
    · simp
    · apply (le_iSup (fun k : ℕ => LinearMap.ker ((0 : Module.End ℝ (ℝ ⊗[ℝ] ℝ)) ^ k)) 1)
      simp
  · unfold pr
    rw [Submodule.projection_apply_of_mem_right]
    · simp
    · rw [Submodule.mem_iInf]
      intro k
      refine ⟨((a - b)^k)⁻¹ • (1 ⊗ₜ[ℝ] 1), ?_⟩
      rw [smul_pow, one_pow]
      simp [smul_smul, pow_ne_zero k (sub_ne_zero.mpr h)]

end OMA.P_mo_461847

open OMA.P_mo_461847

theorem OMA.solution : type_of% @OMA.S_mo_461847.main := by
  classical
  refine ⟨binary, ?_⟩
  rintro ⟨n, L, R, h⟩
  let a (j : Fin (n+1)) : ℝ := (j.val : ℝ)
  let v (i : Fin n) (j : Fin (n+1)) : ℝ := (L i).atObject (scalar (a j)) (1 : ℝ)
  let w (i : Fin n) (j : Fin (n+1)) : ℝ := (R i).atObject (scalar (a j)) (1 : ℝ)
  have hd (j k : Fin (n+1)) : (if j = k then (1 : ℝ) else 0) = ∑ i, v i j * w i k := by
    have hh := congrArg (fun T : Module.End ℝ (scalar (a j) ⊗[ℝ] scalar (a k)) =>
      TensorProduct.lid ℝ ℝ (T (1 ⊗ₜ[ℝ] 1))) (h (scalar (a j)) (scalar (a k)))
    rw [scalar_eval] at hh
    have he : a j = a k ↔ j = k := by simp [a, Fin.ext_iff]
    simpa [he, v, w, LinearMap.sum_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul] using hh
  let S : Submodule ℝ (Fin (n+1) → ℝ) := Submodule.span ℝ (Set.range v)
  have hm (k : Fin (n+1)) : Pi.basisFun ℝ (Fin (n+1)) k ∈ S := by
    have he : Pi.basisFun ℝ (Fin (n+1)) k = ∑ i, w i k • v i := by
      ext j
      rw [Pi.basisFun_apply, Pi.single_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simpa only [mul_comm] using hd j k
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have ht : S = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin (n+1))).span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hm)
  have hl := finrank_range_le_card (R := ℝ) v
  change Module.finrank ℝ S ≤ Fintype.card (Fin n) at hl
  rw [ht] at hl
  simp at hl
