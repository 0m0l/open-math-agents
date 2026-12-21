import OMAStatements.S_mo_242374
import Mathlib
namespace SplitProof
 theorem splitting {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (d : V →ₗ[ℝ] W)
    (hd : Function.Surjective d) (P : Submodule ℝ V) :
    IsCompl d.ker P ↔ ∃! s : W →ₗ[ℝ] V, d.comp s = LinearMap.id ∧ s.range = P := by
  classical
  constructor
  · intro h
    have inj (x y : V) (hx : x ∈ P) (hy : y ∈ P) (he : d x = d y) : x = y := by
      have hz : x - y ∈ d.ker ⊓ P := ⟨by simp [LinearMap.mem_ker, he], P.sub_mem hx hy⟩
      have : x - y = 0 := by
        have := h.disjoint.le_bot hz
        simpa using this
      exact sub_eq_zero.mp this
    have ex (w : W) : ∃ x : V, x ∈ P ∧ d x = w := by
      obtain ⟨v, rfl⟩ := hd w
      have hv : v ∈ d.ker ⊔ P := by rw [h.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
      refine ⟨b, hb, ?_⟩
      rw [← hab, map_add, (LinearMap.mem_ker.mp ha), zero_add]
    choose f hf hd_f using ex
    let s : W →ₗ[ℝ] V :=
      { toFun := f
        map_add' := fun a b => inj _ _ (hf _) (P.add_mem (hf _) (hf _)) (by simp [hd_f])
        map_smul' := fun c a => inj _ _ (hf _) (P.smul_mem c (hf _)) (by simp [hd_f]) }
    have hs : d.comp s = LinearMap.id := by ext w; exact hd_f w
    have hr : s.range = P := by
      ext v
      constructor
      · rintro ⟨w, rfl⟩; exact hf w
      · intro hv
        exact ⟨d v, inj _ _ (hf _) hv (hd_f _)⟩
    refine ⟨s, ⟨hs, hr⟩, ?_⟩
    intro t ht
    ext w
    apply inj
    · rw [← ht.2]; exact ⟨w, rfl⟩
    · exact hf w
    · have ht' := LinearMap.congr_fun ht.1 w
      exact ht'.trans (hd_f w).symm
  · rintro ⟨s, ⟨hs, rfl⟩, _⟩
    have hs' (w : W) : d (s w) = w := LinearMap.congr_fun hs w
    constructor
    · apply disjoint_iff.mpr
      apply le_antisymm
      · intro v hv
        obtain ⟨w, rfl⟩ := hv.2
        have hw : w = 0 := (hs' w).symm.trans (LinearMap.mem_ker.mp hv.1)
        simp [hw]
      · exact bot_le
    · apply codisjoint_iff.mpr
      apply le_antisymm le_top
      intro v _
      apply Submodule.mem_sup.mpr
      exact ⟨v - s (d v), by simp [LinearMap.mem_ker, hs'],
        s (d v), ⟨d v, rfl⟩, sub_add_cancel _ _⟩
end SplitProof
 theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intros
  apply SplitProof.splitting
  assumption
