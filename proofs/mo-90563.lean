import OMAStatements.S_mo_90563
import Mathlib

open OMA.S_mo_90563

theorem OMA.Aux90563.fixed_iff {K : Type*} [Field K] (ζ : K) (h1 : ζ ^ 100 = 1) (h2 : ζ ≠ 1)
    (v : Fin 3 → K) (hc : OnCurve v) : Fixed ζ v ↔ v 1 = 0 := by
  refine ⟨fun ⟨c, _, e0, e1, e2⟩ => by_contra fun h => ?_, fun h => ⟨ζ, by rintro rfl; simp at h1, rfl, by simp [h], rfl⟩⟩
  obtain rfl := mul_right_cancel₀ h (e1.symm.trans (one_mul _).symm)
  have a : v 0 = 0 := by_contra fun a => h2 (mul_right_cancel₀ a e0)
  have b : v 2 = 0 := by_contra fun b => h2 (mul_right_cancel₀ b e2)
  simp [OnCurve, a, b] at hc
  exact h hc

open OMA.Aux90563 in
theorem OMA.solution : type_of% @OMA.S_mo_90563.main := by
  intro K _ _ h100 ζ h1 h2
  refine ⟨fun v _ => fixed_iff ζ h1 h2 v, fun v hv hc hf h2' => ?_, ?_⟩
  · have h1' := (fixed_iff ζ h1 h2 v hc).1 hf
    simp [OnCurve, h1', h2'] at hc
    exact hv (funext fun i => by fin_cases i <;> simp [hc, h1', h2'])
  · have : NeZero ((100 : ℕ) : K) := ⟨by exact_mod_cast h100⟩
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 100
    rw [show {v : Fin 3 → K | v 2 = 1 ∧ OnCurve v ∧ Fixed ζ v} = (fun x => ![x, 0, 1]) '' ↑(Polynomial.nthRootsFinset 100 (1 : K)) from ?_,
      Set.ncard_image_of_injective _ fun a b h => by simpa using congrFun h 0, Set.ncard_coe_finset, hξ.card_nthRootsFinset]
    ext v
    constructor
    · rintro ⟨e2, hc, hf⟩
      have h1' := (fixed_iff ζ h1 h2 v hc).1 hf
      simp [OnCurve, h1', e2] at hc
      exact ⟨v 0, by simpa using hc, funext fun i => by fin_cases i <;> simp [h1', e2]⟩
    · rintro ⟨x, hx, rfl⟩
      have hc : OnCurve ![x, 0, 1] := by simpa [OnCurve] using hx
      exact ⟨by simp, hc, (fixed_iff ζ h1 h2 _ hc).2 (by simp)⟩
