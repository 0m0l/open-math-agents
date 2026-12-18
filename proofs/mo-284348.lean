import OMAStatements.S_mo_284348
import Mathlib
-- Credit: @pankajarm

namespace OMA.X242w1E

open OMA.S_mo_284348

theorem mem_fk {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
    (I : ι → Module.End ℂ V) (N : Module.End ℂ V) (F : V ≃ₗ[ℂ] V)
    (hI : ∀ i, ∃ j, ∀ x, I i (F x) = F (I j x)) (hN : ∃ c : ℂ, ∀ x, N (F x) = c • F (N x))
    (x : V) (hx : x ∈ fixedKernel I N) : F x ∈ fixedKernel I N := by
  obtain ⟨c, hc⟩ := hN
  refine ⟨?_, fun i => ?_⟩
  · show N (F x) = 0
    rw [hc, hx.1, map_zero, smul_zero]
  · show I i (F x) = F x
    obtain ⟨j, hj⟩ := hI i
    rw [hj, hx.2 j]

theorem top_iff {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
    (I : ι → Module.End ℂ V) (N : Module.End ℂ V) :
    fixedKernel I N = ⊤ ↔ N = 0 ∧ ∀ i, I i = LinearMap.id := by
  constructor
  · intro h
    have hm : ∀ x, x ∈ fixedKernel I N := fun x => h ▸ Submodule.mem_top
    refine ⟨LinearMap.ext fun x => (hm x).1, fun i => LinearMap.ext fun x => (hm x).2 i⟩
  · rintro ⟨h1, h2⟩
    rw [eq_top_iff]
    intro x _
    exact ⟨by rw [h1]; rfl, fun i => by rw [h2 i]; rfl⟩

theorem res :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    Module.finrank ℂ V = 2 →
    ∀ (ι : Type) (I : ι → Module.End ℂ V) (N : Module.End ℂ V) (F : V ≃ₗ[ℂ] V),
    (∀ i, ∃ j, ∀ x, I i (F x) = F (I j x)) →
    (∃ c : ℂ, ∀ x, N (F x) = c • F (N x)) →
    ∃ T : fixedKernel I N ≃ₗ[ℂ] fixedKernel I N,
    (∀ x : fixedKernel I N, (T x : V) = F x) ∧
    ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ (fixedKernel I N)),
      let A := LinearMap.toMatrix b b T.toLinearMap
      n ≤ 2 ∧ (n = 2 ↔ N = 0 ∧ ∀ i, I i = LinearMap.id) ∧
      A.det ≠ 0 ∧
      (∀ t : ℂ, (1 - t • A).det =
        1 - A.trace * t + (if n = 2 then A.det else 0) * t^2) ∧
      (n = 0 → A.trace = 0) ∧ (n = 1 → A.trace ≠ 0) := by
  intro V _ _ _ hV ι I N F hI hN
  let T0 : fixedKernel I N →ₗ[ℂ] fixedKernel I N :=
    F.toLinearMap.restrict (fun x hx => mem_fk I N F hI hN x hx)
  have hinj : Function.Injective T0 := by
    intro x y hxy
    have : F (x : V) = F y := congrArg Subtype.val hxy
    exact Subtype.ext (F.injective this)
  let T := LinearEquiv.ofInjectiveEndo T0 hinj
  refine ⟨T, fun x => rfl, ?_⟩
  intro n b A
  have hn : n = Module.finrank ℂ (fixedKernel I N) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hle : n ≤ 2 := hn ▸ hV ▸ Submodule.finrank_le _
  have hdet : A.det ≠ 0 := by
    simp only [A, LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' T).ne_zero
  refine ⟨hle, ?_, hdet, ?_, ?_, ?_⟩
  · rw [← top_iff]
    constructor
    · intro h2
      apply Submodule.eq_top_of_finrank_eq
      rw [← hn, h2, hV]
    · intro h
      rw [hn, h, finrank_top, hV]
  · intro t
    clear_value A
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · simp [Matrix.trace]
    · simp [Matrix.trace_fin_one]
      ring
    · simp [Matrix.det_fin_two, Matrix.trace_fin_two]
      ring
  · intro h0
    clear_value A
    subst h0
    simp [Matrix.trace]
  · intro h1
    clear_value A
    subst h1
    rw [Matrix.trace_fin_one]
    rwa [Matrix.det_fin_one] at hdet

end OMA.X242w1E

theorem OMA.solution : type_of% @OMA.S_mo_284348.main := OMA.X242w1E.res
