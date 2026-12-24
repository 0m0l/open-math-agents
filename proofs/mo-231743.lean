import OMAStatements.S_mo_231743
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Pi

theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ h1 hcent hfix m T hdiag hperm
  cases m with
  | zero =>
    refine ⟨0, ?_⟩
    ext x i
    exact Fin.elim0 i
  | succ n =>
    let e : Fin (n + 1) → V → (Fin (n + 1) → V) := fun j v =>
      Pi.single (M := fun _ => V) j v
    have he_same : ∀ (j : Fin (n + 1)) (v : V), e j v j = v := fun j v =>
      Pi.single_eq_same (M := fun _ => V) j v
    have he_ne : ∀ (j r : Fin (n + 1)) (v : V), r ≠ j → e j v r = 0 := fun j r v h =>
      Pi.single_eq_of_ne (M := fun _ => V) h v
    have hoff : ∀ (i j : Fin (n + 1)), i ≠ j → ∀ v : V, T (e j v) i = 0 := by
      intro i j hij v
      apply hfix
      intro g₀
      let g : Fin (n + 1) → G := fun r => if r = i then g₀ else 1
      have hvec : (fun r => ρ (g r) (e j v r)) = e j v := by
        funext r
        by_cases hr : r = j
        · subst hr
          have hri : r ≠ i := hij.symm
          simp [g, hri, he_same, h1]
        · simp [he_ne j r v hr]
      have hcomm := hdiag g (e j v) i
      rw [hvec] at hcomm
      simpa [g] using hcomm.symm
    let B00 : V →ₗ[k] V :=
      { toFun := fun v => T (e 0 v) 0
        map_add' := fun v w => by
          change T (Pi.single (M := fun _ => V) 0 (v + w)) 0 = _
          rw [Pi.single_add, map_add, Pi.add_apply]
        map_smul' := fun r v => by
          change T (Pi.single (M := fun _ => V) 0 (r • v)) 0 = _
          rw [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply] }
    have hB00_comm : ∀ g₀ : G, B00.comp (ρ g₀) = (ρ g₀).comp B00 := by
      intro g₀
      ext v
      have hvec : (fun r => ρ g₀ (e 0 v r)) = e 0 (ρ g₀ v) := by
        funext r
        by_cases hr : r = 0
        · subst hr; simp [he_same]
        · simp [he_ne 0 r _ hr]
      have hcomm := hdiag (fun _ => g₀) (e 0 v) 0
      rw [hvec] at hcomm
      exact hcomm
    obtain ⟨c, hc⟩ := hcent B00 hB00_comm
    have hdiag_c : ∀ (i : Fin (n + 1)) (v : V), T (e i v) i = c • v := by
      intro i v
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
      have hvec : (fun r => e 0 v (σ r)) = e i v := by
        funext r
        by_cases hr : r = i
        · subst hr
          simp [σ, he_same]
        · have hσ : σ r ≠ 0 := by
            intro h0
            apply hr
            have := congrArg σ h0
            simpa [σ] using this
          rw [he_ne 0 (σ r) v hσ, he_ne i r v hr]
      have hcomm := hperm σ (e 0 v) i
      rw [hvec] at hcomm
      have hσi : σ i = 0 := Equiv.swap_apply_right 0 i
      rw [hσi] at hcomm
      have hB : B00 v = c • v := by
        have := LinearMap.congr_fun hc v
        simpa using this
      exact hcomm.trans hB
    refine ⟨c, ?_⟩
    ext x i
    have hx : x = ∑ j : Fin (n + 1), e j (x j) := by
      ext r
      rw [Finset.sum_apply, Finset.sum_eq_single r]
      · exact (he_same r (x r)).symm
      · intro j _ hjr
        exact he_ne j r (x j) hjr.symm
      · intro hr
        exact absurd (Finset.mem_univ r) hr
    conv_lhs => rw [hx]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · exact hdiag_c i (x i)
    · intro j _ hji
      exact hoff i j hji.symm (x j)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
