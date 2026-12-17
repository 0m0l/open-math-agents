import OMAStatements.S_arxiv_2406_03982
import Mathlib

open ContinuousLinearMap OMA.S_arxiv_2406_03982 in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have mem : ∀ v : Y × W, v ∈ pullback Q T ↔ Q v.1 = T v.2 := by
    intro v; simp [pullback, sub_eq_zero]
  have hcl : IsClosed (pullback Q T : Set (Y × W)) :=
    ContinuousLinearMap.isClosed_ker _
  refine ⟨hcl.completeSpace_coe, ?_⟩
  let s : X →L[ℝ] pullback Q T :=
    ((ContinuousLinearMap.inl ℝ Y W).comp d).codRestrict (pullback Q T) (fun x => by
      rw [mem]
      have : d x ∈ Q.ker := by rw [hex]; exact ⟨x, rfl⟩
      simpa using this)
  let p : pullback Q T →L[ℝ] W := (ContinuousLinearMap.snd ℝ Y W).comp (Submodule.subtypeL _)
  have hp : ∀ z : pullback Q T, p z = z.val.2 := fun z => rfl
  refine ⟨s, p, ?_, ?_, ?_, fun x => rfl, fun z => ⟨rfl, (mem z.val).mp z.property⟩, ?_, ?_⟩
  · intro x y h
    apply hd
    have := congrArg (fun z : pullback Q T => z.val.1) h
    simpa [s] using this
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y, w), (mem _).mpr hy⟩, rfl⟩
  · ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      change p z = 0 at hz
      rw [hp] at hz
      have h1 : Q z.val.1 = 0 := by rw [(mem z.val).mp z.property, hz, map_zero]
      have : z.val.1 ∈ d.range := by
        rw [← hex]; exact h1
      obtain ⟨x, hx⟩ := this
      refine ⟨x, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · simpa [s] using hx
      · simp [s, hz]
    · rintro ⟨x, rfl⟩
      rfl
  · rintro ⟨K, f, hf, hrf⟩
    refine ⟨max (K * ‖T‖₊) 1, fun w => ⟨(f (T w), w), (mem _).mpr (hrf (T w))⟩, ?_, fun w => rfl⟩
    have h1 : LipschitzWith (K * ‖T‖₊) (fun w => f (T w)) := hf.comp T.lipschitz
    have h2 : LipschitzWith 1 (fun w : W => w) := LipschitzWith.id
    have h3 := h1.prodMk h2
    exact LipschitzWith.subtype_mk h3 _
  · rintro ⟨f, hrf⟩
    refine ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict (pullback Q T)
      (fun w => (mem _).mpr (by simpa using hrf (T w))), fun w => rfl⟩
