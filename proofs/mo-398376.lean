import OMAStatements.S_mo_398376
import Mathlib
-- Credit: @pankajarm

namespace X214F

noncomputable abbrev L2 (H : Type) := lp (fun _ : H ⊕ ℕ => ℂ) 2

lemma two_pos' : 0 < (2 : ENNReal).toReal := by norm_num

lemma memComp {H : Type} (σ : H ⊕ ℕ ≃ H ⊕ ℕ) (f : L2 H) :
    Memℓp (fun i => f (σ i)) 2 := by
  apply memℓp_gen
  exact (Equiv.summable_iff σ (f := fun i => ‖f i‖ ^ (2 : ENNReal).toReal)).mpr
    ((lp.memℓp f).summable two_pos')

noncomputable def piMap {H : Type} (σ : H ⊕ ℕ ≃ H ⊕ ℕ) : L2 H →ₗᵢ[ℂ] L2 H where
  toFun f := ⟨fun i => f (σ i), memComp σ f⟩
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos']
    congr 1
    exact Equiv.tsum_eq σ (fun i => ‖f i‖ ^ (2 : ENNReal).toReal)

lemma piMap_apply {H : Type} (σ : H ⊕ ℕ ≃ H ⊕ ℕ) (f : L2 H) (i : H ⊕ ℕ) :
    piMap σ f i = f (σ i) := rfl

def sig {H : Type} [Group H] (h : H) : H ⊕ ℕ ≃ H ⊕ ℕ :=
  Equiv.sumCongr (Equiv.mulLeft h⁻¹) (Equiv.refl ℕ)

def VH (H : Type) : Submodule ℂ (L2 H) where
  carrier := {f | ∀ n : ℕ, f (Sum.inr n) = 0}
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' n := by simp
  smul_mem' c f hf n := by simp [hf n]

def VN (H : Type) : Submodule ℂ (L2 H) where
  carrier := {f | ∀ x : H, f (Sum.inl x) = 0}
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' n := by simp
  smul_mem' c f hf n := by simp [hf n]

noncomputable def projH {H : Type} (f : L2 H) : L2 H :=
  ⟨fun i => Sum.elim (fun x => f (Sum.inl x)) (fun _ => (0 : ℂ)) i, by
    apply Memℓp.mono' (lp.memℓp f)
    rintro (x | n) <;> simp⟩

end X214F

open X214F

theorem OMA.solution : type_of% @OMA.S_mo_398376.main := by
  intro H _
  refine ⟨fun h => piMap (sig h), ?_, ?_, ?_, ?_, ?_⟩
  · intro h f x; rfl
  · intro h f n; rfl
  · intro f; ext i; rcases i with x | n <;> simp [piMap_apply, sig]
  · intro g h f; ext i
    rcases i with x | n
    · simp [piMap_apply, sig]
    · simp [piMap_apply, sig]
  · refine ⟨VH H, VN H, ?_, ?_, ?_⟩
    · intro f hf g hg
      rw [lp.inner_eq_tsum]
      have : ∀ i : H ⊕ ℕ, inner ℂ (f i) (g i) = 0 := by
        rintro (x | n)
        · have : g (Sum.inl x) = 0 := hg x
          simp [this]
        · have : f (Sum.inr n) = 0 := hf n
          simp [this]
      rw [tsum_congr this, tsum_zero]
    · intro h
      refine ⟨fun f hf n => hf n, fun g hg => ?_⟩
      ext i
      rcases i with x | n
      · show g (Sum.inl (h⁻¹ * x)) = g (Sum.inl x)
        rw [hg, hg]
      · rfl
    · intro f
      refine ⟨projH f, fun n => rfl, f - projH f, ?_, by abel⟩
      intro x
      show f (Sum.inl x) - f (Sum.inl x) = 0
      exact sub_self _
