import OMAStatements.S_mo_134578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  classical
  intro k _ G _ _ M _ _ ρ
  dsimp only
  let R : Submodule k M := Submodule.span k {x | ∃ g : G, ∃ m : M, x = ρ g m - m}
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN (m : M) : N m = ∑ g : G, ρ g m := by simp [N]
  have hinv (m : M) : N m ∈ ρ.invariants := by
    intro g
    rw [hN, map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
  have hrel : R ≤ N.ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨g, m, rfl⟩
    change N (ρ g m - m) = 0
    rw [map_sub, sub_eq_zero, hN, hN]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => rfl)
  let n : M →ₗ[k] ρ.invariants := N.codRestrict _ hinv
  have hn : R ≤ n.ker := by
    intro x hx
    apply Subtype.ext
    exact hrel hx
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := R.liftQ n hn
  have hD (m : M) : (D (R.mkQ m) : M) = N m := rfl
  refine ⟨N, D, hN, hrel, hD, ?_⟩
  let f : N.ker →ₗ[k] D.ker :=
    { toFun := fun x => ⟨R.mkQ x, by
        apply Subtype.ext
        exact x.property⟩
      map_add' := by intros; apply Subtype.ext; simp
      map_smul' := by intros; apply Subtype.ext; simp }
  have hfker : f.ker = R.comap N.ker.subtype := by
    ext x
    change (f x = 0) ↔ (x : M) ∈ R
    rw [Subtype.ext_iff]
    change R.mkQ (x : M) = 0 ↔ (x : M) ∈ R
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, hm⟩ := R.mkQ_surjective y.val
    have hmN : N m = 0 := by
      rw [← hD, hm]
      exact congrArg Subtype.val y.property
    refine ⟨⟨m, hmN⟩, ?_⟩
    exact Subtype.ext hm
  rw [← hfker]
  exact ⟨f.quotKerEquivOfSurjective hsurj⟩
