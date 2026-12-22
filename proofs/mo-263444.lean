import OMAStatements.S_mo_263444
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo263444_aux (p : ℕ) (hp : 2 < p) (K : Type) [Field K] [CharP K p]
    (q : K →+ (Fin (p - 1) → K))
    (hker : ∀ x : K, q x = 0 ↔ ∃ a : K, a ^ p = x)
    (hsurj : Function.Surjective q)
    (f : (Fin (p - 1) → K) →+ (Fin (p - 1) → K)) (hf : Function.Surjective f)
    (hlin : ∀ (a : K) (v : Fin (p - 1) → K), f (a • v) = (a ^ p) • f v) : False := by
  have hpos : 0 < p - 1 := by omega
  let i0 : Fin (p - 1) := ⟨0, hpos⟩
  -- K is imperfect
  obtain ⟨t, ht⟩ : ∃ t : K, ¬ ∃ a : K, a ^ p = t := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := hsurj (fun _ => 1)
    have : q x = 0 := (hker x).2 (h x)
    rw [this] at hx
    have := congrFun hx i0
    simp at this
  let g : (Fin (p - 1) → K) →ₗ[K] (Fin (p - 1) → K) :=
    ∑ i, (LinearMap.proj i : (Fin (p - 1) → K) →ₗ[K] K).smulRight (f (Pi.single i 1))
  have hg : ∀ v, g v = ∑ i, v i • f (Pi.single i 1) := by
    intro v; simp [g]
  have hfg : ∀ v : Fin (p - 1) → K, f v = g (fun i => v i ^ p) := by
    intro v
    rw [hg]
    conv_lhs => rw [show v = ∑ i, v i • (Pi.single i 1 : Fin (p - 1) → K) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [hlin]
  have gsurj : Function.Surjective g := by
    intro u
    obtain ⟨v, hv⟩ := hf u
    exact ⟨_, (hfg v).symm.trans hv⟩
  have ginj : Function.Injective g := LinearMap.injective_iff_surjective.mpr gsurj
  obtain ⟨v, hv⟩ := hf (g (Pi.single i0 t))
  rw [hfg] at hv
  have := congrFun (ginj hv) i0
  simp at this
  exact ht ⟨v i0, this⟩

theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K _ _ V q _ hker hsurj
  rintro ⟨f, hf, hlin⟩
  exact OMA.mo263444_aux p hp K q hker hsurj f hf hlin
