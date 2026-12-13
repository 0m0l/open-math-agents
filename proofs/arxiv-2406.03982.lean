import OMAStatements.S_arxiv_2406_03982
import Mathlib

open OMA.S_arxiv_2406_03982 ContinuousLinearMap
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hclosed : IsClosed (pullback Q T : Set (Y × W)) :=
    ContinuousLinearMap.isClosed_ker _
  refine ⟨hclosed.completeSpace_coe, ?_⟩
  have hmem_s : ∀ x : X, (d.prod (0 : X →L[ℝ] W)) x ∈ pullback Q T := by
    intro x
    change Q (d x) - T 0 = 0
    have hdx : d x ∈ Q.ker := by rw [hex]; exact ⟨x, rfl⟩
    have hQdx : Q (d x) = 0 := hdx
    rw [hQdx, map_zero, sub_self]
  let s : X →L[ℝ] pullback Q T := (d.prod 0).codRestrict (pullback Q T) hmem_s
  let p : pullback Q T →L[ℝ] W := (snd ℝ Y W).comp (pullback Q T).subtypeL
  refine ⟨s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ h
    have h1 : (s x₁).val.1 = (s x₂).val.1 := congrArg (fun z => z.val.1) h
    exact hd h1
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    have hmem : (y, w) ∈ pullback Q T := by
      change Q y - T w = 0
      rw [hy, sub_self]
    exact ⟨⟨(y, w), hmem⟩, rfl⟩
  · ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range, coe_coe]
    constructor
    · intro hz
      have hz2 : z.val.2 = 0 := hz
      have hQ1 : Q z.val.1 = 0 := by
        have hmem : Q z.val.1 - T z.val.2 = 0 := z.2
        rw [hz2, map_zero, sub_zero] at hmem
        exact hmem
      have hmem_ker : z.val.1 ∈ Q.ker := hQ1
      rw [hex] at hmem_ker
      obtain ⟨x, hx⟩ := hmem_ker
      refine ⟨x, ?_⟩
      ext
      · exact hx
      · exact hz2.symm
    · rintro ⟨x, rfl⟩
      rfl
  · intro x; rfl
  · intro z
    refine ⟨rfl, ?_⟩
    have hmem : Q z.val.1 - T z.val.2 = 0 := z.2
    exact sub_eq_zero.mp hmem
  · rintro ⟨K, f, hf, hfinv⟩
    let g : W → pullback Q T := fun w =>
      ⟨(f (T w), w), by
        change Q (f (T w)) - T w = 0
        rw [hfinv (T w), sub_self]⟩
    have hlip : LipschitzWith (max (K * ‖T‖₊) 1) g := by
      have h1 : LipschitzWith (K * ‖T‖₊) (fun w => f (T w)) := hf.comp T.lipschitz
      have h2 : LipschitzWith 1 (id : W → W) := LipschitzWith.id
      have hprod : LipschitzWith (max (K * ‖T‖₊) 1) (fun w => (f (T w), w)) := h1.prodMk h2
      intro w₁ w₂
      exact hprod w₁ w₂
    exact ⟨max (K * ‖T‖₊) 1, g, hlip, fun w => rfl⟩
  · rintro ⟨f, hfinv⟩
    have hmem_g : ∀ w : W, ((f.comp T).prod (ContinuousLinearMap.id ℝ W)) w ∈ pullback Q T := by
      intro w
      change Q (f (T w)) - T w = 0
      rw [hfinv (T w), sub_self]
    let g : W →L[ℝ] pullback Q T :=
      ((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict (pullback Q T) hmem_g
    exact ⟨g, fun w => rfl⟩
