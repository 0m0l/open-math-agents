import OMAStatements.S_mo_344078
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
-- Credit: @NotAnonymous33
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

namespace ParallelFamilies
open OMA.S_mo_344078 Set
noncomputable section

variable {X V E : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E]
    (A : TensorFamily X V E) (R : X × V → X × V → Prop)

def pool : Submodule ℝ E where
  carrier := {g | parallel A R g}
  zero_mem' := by
    intro u v _
    simp [valAt]
  add_mem' := by
    intro f g hf hg u v huv
    have ha := hf u v huv
    have hb := hg u v huv
    simpa [valAt] using congrArg₂ (· + ·) ha hb
  smul_mem' := by
    intro c g hg u v huv
    have ha := hg u v huv
    simpa [valAt] using congrArg (fun t => c * t) ha

def sample {m : ℕ} (p : Fin m → X) :
    pool A R →ₗ[ℝ] (Fin m → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :=
  LinearMap.pi fun i => (A (p i)).comp (pool A R).subtype

def coords : pool A R →ₗ[ℝ] (X × V → ℝ) where
  toFun g := fun w => valAt A w g.val
  map_add' := by
    intro f g
    funext w
    simp [valAt]
  map_smul' := by
    intro c f
    funext w
    simp [valAt]

variable [FiniteDimensional ℝ V]

lemma small (sep : ∀ g g', (∀ w, valAt A w g = valAt A w g') → g = g')
    {m : ℕ} (p : Fin m → X) (reach : ∀ w, ∃ i v, R w (p i,v)) :
    FiniteDimensional ℝ (pool A R) := by
  refine FiniteDimensional.of_injective (K := ℝ) (V₂ := Fin m → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (sample A R p) ?_
  intro f g h
  apply Subtype.ext
  apply sep
  intro w
  obtain ⟨i,v,hv⟩ := reach w
  rw [f.property w _ hv, g.property w _ hv]
  have hi : A (p i) f.val = A (p i) g.val := congrFun h i
  exact congrArg (fun L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => L v v) hi

variable [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma box (sep : ∀ g g', (∀ w, valAt A w g = valAt A w g') → g = g')
    {m : ℕ} (p : Fin m → X) (reach : ∀ w, ∃ i v, R w (p i,v))
    (l r : X × V → ℝ) :
    IsCompact {g | parallel A R g ∧ ∀ w, valAt A w g ∈ Icc (l w) (r w)} := by
  let _ : FiniteDimensional ℝ (pool A R) := small A R sep p reach
  have hi : Function.Injective (coords A R) := by
    intro f g he
    exact Subtype.ext (sep f.val g.val (fun w => congrFun he w))
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hc : IsCompact {z : X × V → ℝ | ∀ w, z w ∈ Icc (l w) (r w)} :=
    isCompact_pi_infinite (s := fun w => Icc (l w) (r w)) (fun _ => isCompact_Icc)
  have h := (he.isCompact_preimage hc).image
    (continuous_subtype_val : Continuous (Subtype.val : pool A R → E))
  convert h using 1
  ext g
  constructor
  · rintro ⟨hg,hw⟩
    exact ⟨⟨g,hg⟩,hw,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f.property,hf⟩

end
end ParallelFamilies

open ParallelFamilies OMA.S_mo_344078 Set in
theorem OMA.solution : type_of% @OMA.S_mo_344078.main := by
  intro X V E _ _ _ _ _ _ _ _ _ A R hcont sep m p reach
  refine ⟨?_,?_,?_⟩
  · intro S hS
    constructor
    · intro hs
      refine ⟨hs.isClosed,?_⟩
      intro w
      obtain ⟨C,hC⟩ := hs.bddAbove_image (hcont w).abs.continuousOn
      exact ⟨C,fun g hg => hC ⟨g,hg,rfl⟩⟩
    · rintro ⟨hcl,hb⟩
      choose C hC using hb
      apply (box A R sep p reach (fun w => - C w) C).of_isClosed_subset hcl
      exact fun g hg => ⟨hS g hg,fun w => abs_le.mp (hC w g hg)⟩
  · intro h a b hh hp ha _
    refine ⟨box A R sep p reach _ _,?_,?_⟩
    · intro g hg x v hv
      exact lt_of_lt_of_le (mul_pos ha (hp x v hv)) (hg.2 (x,v)).1
    · intro c hc
      constructor
      · intro u v huv
        have he := hh u v huv
        simpa [valAt] using congrArg (fun t => c * t) he
      · rintro ⟨x,v⟩
        have h0 : 0 ≤ A x h v v := by
          by_cases hv : v = 0
          · simp [hv]
          · exact (hp x v hv).le
        simpa [valAt,mem_Icc] using And.intro
          (mul_le_mul_of_nonneg_right hc.1 h0) (mul_le_mul_of_nonneg_right hc.2 h0)
  · intro S w hlarge hs
    obtain ⟨C,hC⟩ := hs.bddAbove_image (hcont w).continuousOn
    obtain ⟨g,hg,hv⟩ := hlarge (|C|+1) (by linarith [abs_nonneg C])
    have hle : valAt A w g ≤ C := hC ⟨g,hg,rfl⟩
    linarith [le_abs_self C]
