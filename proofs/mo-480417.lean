import OMAStatements.S_mo_480417

noncomputable section

namespace OMA.S_mo_480417

open Module.DirectLimit

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem power_apply_add (R : X →L[𝕜] X) (i j : ℕ) (x : X) :
    (R ^ (i + j)) x = (R ^ i) ((R ^ j) x) := by
  rw [pow_add]
  rfl

private theorem power_injective (R : X →L[𝕜] X) (hR : Function.Injective R) (n : ℕ) :
    Function.Injective (R ^ n : X →L[𝕜] X) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hR

private theorem power_dense (R : X →L[𝕜] X) (hR : DenseRange R) (n : ℕ) :
    DenseRange (R ^ n : X →L[𝕜] X) := by
  induction n with
  | zero => exact Function.surjective_id.denseRange
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hR (R ^ n).continuous

private instance stepSystem (R : X →L[𝕜] X) :
    DirectedSystem (fun _ : ℕ => X) (fun i j h x => step R i j h x) where
  map_self := by
    intro i x
    simp [step]
  map_map := by
    intro k j i hij hjk x
    have h : k - i = (k - j) + (j - i) := by omega
    simpa only [step, ContinuousLinearMap.coe_coe, h] using
      (power_apply_add R (k - j) (j - i) x).symm

private theorem level_step (R : X →L[𝕜] X) (n : ℕ) (x : X) :
    level R (n + 1) (R x) = level R n x := by
  have h := of_f (f := step R) (hij := Nat.le_succ n) (x := x)
  simpa [level, step, show n + 1 - n = 1 by omega] using h

private theorem level_injective (R : X →L[𝕜] X) (hR : Function.Injective R) (n : ℕ) :
    Function.Injective (level R n) := by
  intro x y h
  obtain ⟨j, hj, hxy⟩ := exists_eq_of_of_eq (show
    of 𝕜 ℕ (fun _ : ℕ => X) (step R) n x =
      of 𝕜 ℕ (fun _ : ℕ => X) (step R) n y from h)
  exact power_injective R hR (j - n) hxy

private theorem completion_chart [CompleteSpace X] (R : X →L[𝕜] X)
    (hR : DenseRange R) (n : ℕ) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [CompleteSpace Y] (e : X →L[𝕜] Y)
    (he : DenseRange e) (hn : ∀ x, ‖e x‖ = ‖(R ^ n) x‖) :
    ∃! F : Y ≃ₗᵢ[𝕜] X, ∀ x, F (e x) = (R ^ n) x := by
  let f := LinearEquiv.refl 𝕜 X
  have hn' (x : X) : ‖(R ^ n) (f x)‖ = ‖e x‖ := (hn x).symm
  let F := f.extendOfIsometry e.toLinearMap (R ^ n).toLinearMap he (power_dense R hR n) hn'
  have hF (x : X) : F (e x) = (R ^ n) x :=
    LinearEquiv.extendOfIsometry_eq f e.toLinearMap (R ^ n).toLinearMap he
      (power_dense R hR n) hn' x
  refine ⟨F, hF, fun G hG => ?_⟩
  apply DFunLike.ext
  refine he.induction ?_ (isClosed_eq G.continuous F.continuous)
  rintro _ ⟨x, rfl⟩
  exact (hG x).trans (hF x).symm

private def shiftUp (R : X →L[𝕜] X) : Ambient R →ₗ[𝕜] Ambient R :=
  lift 𝕜 ℕ (fun _ : ℕ => X) (step R) (fun n => level R (n + 1)) fun i j h x => by
    have hh : j + 1 - (i + 1) = j - i := by omega
    have hf := of_f (f := step R) (hij := Nat.succ_le_succ h) (x := x)
    simpa only [level, step, hh] using hf

private theorem shiftUp_level (R : X →L[𝕜] X) (n : ℕ) (x : X) :
    shiftUp R (level R n x) = level R (n + 1) x := by
  unfold shiftUp
  exact lift_of (f := step R) (fun m => level R (m + 1)) _ (i := n) x

private def shiftDown (R : X →L[𝕜] X) : Ambient R →ₗ[𝕜] Ambient R :=
  lift 𝕜 ℕ (fun _ : ℕ => X) (step R) (fun n => (level R n).comp R.toLinearMap)
    fun i j h x => by
      change level R j (R ((R ^ (j - i)) x)) = level R i (R x)
      have hc : R ((R ^ (j - i)) x) = (R ^ (j - i)) (R x) := by
        change ((R * R ^ (j - i)) : X →L[𝕜] X) x = ((R ^ (j - i) * R) : X →L[𝕜] X) x
        rw [← pow_succ', pow_succ]
      rw [hc]
      exact of_f (f := step R) (hij := h) (x := R x)

private theorem shiftDown_level (R : X →L[𝕜] X) (n : ℕ) (x : X) :
    shiftDown R (level R n x) = level R n (R x) := by
  unfold shiftDown
  exact lift_of (f := step R) (fun m => (level R m).comp R.toLinearMap) _ (i := n) x

private theorem main_aux [CompleteSpace X] (R : X →L[𝕜] X)
    (hi : Function.Injective R) (hd : DenseRange R) :
    (∀ n : ℕ, DenseRange (R ^ n : X →L[𝕜] X)) ∧
    (∀ (n : ℕ) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
      (e : X →L[𝕜] Y), DenseRange e → (∀ x, ‖e x‖ = ‖(R ^ n) x‖) →
      ∃! F : Y ≃ₗᵢ[𝕜] X, ∀ x, F (e x) = (R ^ n) x) ∧
    (∃ A : Ambient R ≃ₗ[𝕜] Ambient R,
      (∀ n, Function.Injective (level R n)) ∧
      (∀ n x, level R (n + 1) (R x) = level R n x) ∧
      (∀ n x, A (level R n x) = level R (n + 1) x) ∧
      (∀ n x, A (level R (n + 1) x) ∈ Set.range (level R (n + 1)) ↔
        x ∈ Set.range R) ∧
      (⋃ n, Set.range (level R n)) = Set.univ) := by
  refine ⟨power_dense R hd, fun n Y _ _ _ e he hn => completion_chart R hd n Y e he hn, ?_⟩
  let A : Ambient R ≃ₗ[𝕜] Ambient R :=
    { __ := shiftUp R
      invFun := shiftDown R
      left_inv := fun z => by
        obtain ⟨n, x, rfl⟩ := exists_of z
        change shiftDown R (shiftUp R (level R n x)) = level R n x
        rw [shiftUp_level, shiftDown_level, level_step]
      right_inv := fun z => by
        obtain ⟨n, x, rfl⟩ := exists_of z
        change shiftUp R (shiftDown R (level R n x)) = level R n x
        rw [shiftDown_level, shiftUp_level, level_step] }
  refine ⟨A, level_injective R hi, level_step R, shiftUp_level R, ?_, ?_⟩
  · intro n x
    rw [show A (level R (n + 1) x) = level R ((n + 1) + 1) x from
      shiftUp_level R (n + 1) x]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, level_injective R hi ((n + 1) + 1) ?_⟩
      rwa [level_step]
    · rintro ⟨y, rfl⟩
      exact ⟨y, (level_step R (n + 1) y).symm⟩
  · apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, x, hx⟩ := exists_of z
    exact Set.mem_iUnion.mpr ⟨n, x, hx⟩

end OMA.S_mo_480417

open OMA.S_mo_480417 in
theorem OMA.solution : type_of% @OMA.S_mo_480417.main := by
  intro 𝕜 X _ _ _ _ R hi hd
  exact main_aux R hi hd
