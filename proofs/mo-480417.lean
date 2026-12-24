import OMAStatements.S_mo_480417

open OMA.S_mo_480417

namespace OMA.P_mo_480417

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

instance directed (R : X →L[𝕜] X) :
    DirectedSystem (fun _ : ℕ => X) (fun i j h => step R i j h) where
  map_self := by
    intro i x
    change (R ^ (i - i)) x = x
    simp
  map_map := by
    intro k j i hij hjk x
    change ((R ^ (k-j)) * (R ^ (j-i))) x = (R ^ (k-i)) x
    rw [← pow_add]
    congr 2
    omega

lemma injpow (R : X →L[𝕜] X) (h : Function.Injective R) (n : ℕ) :
    Function.Injective (R ^ n : X →L[𝕜] X) := by
  induction n with
  | zero => simpa using (Function.injective_id : Function.Injective (id : X → X))
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp h

lemma densepow (R : X →L[𝕜] X) (h : DenseRange R) (n : ℕ) :
    DenseRange (R ^ n : X →L[𝕜] X) := by
  induction n with
  | zero => simpa using (denseRange_id : DenseRange (id : X → X))
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp h (R ^ n).continuous

lemma levelinj (R : X →L[𝕜] X) (h : Function.Injective R) (n : ℕ) :
    Function.Injective (level R n) := by
  intro x y hxy
  obtain ⟨j, hj, he⟩ := Module.DirectLimit.exists_eq_of_of_eq (G := fun _ : ℕ => X)
    (f := step R) (i := n) hxy
  exact injpow R h (j-n) he

lemma adjacent (R : X →L[𝕜] X) (n : ℕ) (x : X) :
    level R (n+1) (R x) = level R n x := by
  have h := Module.DirectLimit.of_f (R := 𝕜) (G := fun _ : ℕ => X)
    (f := step R) (i := n) (j := n+1) (hij := Nat.le_succ n) (x := x)
  change level R (n+1) ((R ^ (n+1-n)) x) = level R n x at h
  simpa using h

lemma shift_compatible (R : X →L[𝕜] X) (i j : ℕ) (hij : i ≤ j) (x : X) :
    level R (j+1) (step R i j hij x) = level R (i+1) x := by
  have h := Module.DirectLimit.of_f (R := 𝕜) (G := fun _ : ℕ => X)
    (f := step R) (i := i+1) (j := j+1) (hij := Nat.succ_le_succ hij) (x := x)
  change level R (j+1) ((R ^ (j+1-(i+1))) x) = level R (i+1) x at h
  change level R (j+1) ((R ^ (j-i)) x) = level R (i+1) x
  simpa using h

end OMA.P_mo_480417

open OMA.P_mo_480417

theorem OMA.solution : type_of% @OMA.S_mo_480417.main := by
  classical
  intro 𝕜 X _ _ _ _ R hR hD
  refine ⟨densepow R hD, ?_, ?_⟩
  · intro n Y _ _ _ e he hn
    let f := LinearEquiv.refl 𝕜 X
    let F := f.extendOfIsometry e.toLinearMap (R^n).toLinearMap he (densepow R hD n)
      (fun x => (hn x).symm)
    have hF (x : X) : F (e x) = (R^n) x :=
      LinearEquiv.extendOfIsometry_eq f _ _ he (densepow R hD n) _ x
    refine ⟨F, hF, ?_⟩
    intro G hG
    exact DFunLike.ext' (he.equalizer G.continuous F.continuous (funext fun x =>
      (hG x).trans (hF x).symm))
  · let L : Ambient R →ₗ[𝕜] Ambient R :=
      Module.DirectLimit.lift 𝕜 ℕ (fun _ : ℕ => X) (step R)
        (fun i => level R (i+1)) (shift_compatible R)
    have hL (n : ℕ) (x : X) : L (level R n x) = level R (n+1) x :=
      Module.DirectLimit.lift_of _ _ _
    have hLi : Function.Injective L :=
      Module.DirectLimit.lift_injective _ _ (fun i => levelinj R hR (i+1))
    have hLs : Function.Surjective L := by
      intro z
      obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
      change ∃ w, L w = level R n x
      cases n with
      | zero => exact ⟨level R 0 (R x), (hL 0 (R x)).trans (adjacent R 0 x)⟩
      | succ n => exact ⟨level R n x, hL n x⟩
    let A := LinearEquiv.ofBijective L ⟨hLi, hLs⟩
    have hA : ∀ n x, A (level R n x) = level R (n+1) x := hL
    refine ⟨A, levelinj R hR, adjacent R, hA, ?_, ?_⟩
    · intro n x
      rw [hA]
      constructor
      · rintro ⟨y, hy⟩
        rw [← adjacent R (n+1) y] at hy
        exact ⟨y, levelinj R hR (n+2) hy⟩
      · rintro ⟨y, rfl⟩
        exact ⟨y, (adjacent R (n+1) y).symm⟩
    · apply Set.eq_univ_of_forall
      intro z
      obtain ⟨n, x, hx⟩ := Module.DirectLimit.exists_of z
      exact Set.mem_iUnion.mpr ⟨n, x, hx⟩
