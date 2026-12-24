import OMAStatements.S_mo_261219
import Mathlib

open OMA.S_mo_261219

theorem OMA.solution : type_of% @OMA.S_mo_261219.main := by
  intro R B _ _ _ _ _ _
  let L : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨(t : ℝ) / 2, by
      constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  let U : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨((t : ℝ) + 1) / 2, by
      constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  have mid : L 1 = U 0 := by
    apply Subtype.ext
    norm_num [L, U]
  let cut : C(unitInterval, B) →ₐ[R] fiberProd R B :=
    { toFun := fun f => ⟨(f.comp L, f.comp U), congrArg f mid⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have inj : Function.Injective cut := by
    intro f g h
    ext t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · let s : unitInterval := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
      have hs : L s = t := by
        apply Subtype.ext
        change 2 * (t : ℝ) / 2 = _
        ring
      rw [← hs]
      exact congrArg (fun x : fiberProd R B => x.val.1 s) h
    · let s : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
      have hs : U s = t := by
        apply Subtype.ext
        change (2 * (t : ℝ) - 1 + 1) / 2 = _
        ring
      rw [← hs]
      exact congrArg (fun x : fiberProd R B => x.val.2 s) h
  have surj : Function.Surjective cut := by
    intro x
    let p : Path (x.val.1 0) (x.val.1 1) := ⟨x.val.1, rfl, rfl⟩
    let q : Path (x.val.1 1) (x.val.2 1) :=
      ⟨x.val.2, Eq.symm x.property, rfl⟩
    refine ⟨(p.trans q).toContinuousMap, Subtype.ext (Prod.ext ?_ ?_)⟩
    · apply ContinuousMap.ext
      intro t
      change (p.trans q) (L t) = p t
      rw [← Path.extend_apply, Path.extend_trans_of_le_half]
      · have ht : 2 * (L t : ℝ) = (t : ℝ) := by
          change 2 * ((t : ℝ) / 2) = _
          ring
        rw [ht, Path.extend_apply]
      · change (t : ℝ) / 2 ≤ 1 / 2
        linarith [t.2.2]
    · apply ContinuousMap.ext
      intro t
      change (p.trans q) (U t) = q t
      rw [← Path.extend_apply, Path.extend_trans_of_half_le]
      · have ht : 2 * (U t : ℝ) - 1 = (t : ℝ) := by
          change 2 * (((t : ℝ) + 1) / 2) - 1 = _
          ring
        rw [ht, Path.extend_apply]
      · change 1 / 2 ≤ ((t : ℝ) + 1) / 2
        linarith [t.2.1]
  let e := AlgEquiv.ofBijective cut ⟨inj, surj⟩
  refine ⟨e.symm, ?_, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    change f 0 = f (L 0)
    exact congrArg f (Subtype.ext (by norm_num [L]))
  · intro x
    obtain ⟨f, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    change f 1 = f (U 1)
    exact congrArg f (Subtype.ext (by norm_num [U]))
