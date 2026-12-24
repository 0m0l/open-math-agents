import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Finite good-prime spectrum from compression

The norm and evaluation argument is reused from the semistable dimension proof.
A linear projection onto the Fourier image preserves all eigenvectors in that
image. This gives finitely many possible eigenvalues even without proving that
the full shift operator preserves the space of cusp expansions.
-/

open UpperHalfPlane
open scoped ModularForm MatrixGroups

namespace SemistableSpectrum
noncomputable section

/-- A finite set of point evaluations detects level-one forms of a fixed weight. -/
theorem detects (k : ℤ) : ∃ S : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k, (∀ z ∈ S, f z = 0) → f = 0 := by
  classical
  let K (S : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) := {
    carrier := { f | ∀ z ∈ S, f z = 0 }
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg z hz
      change f z + g z = 0
      rw [hf z hz, hg z hz, add_zero]
    smul_mem' := by
      intro c f hf z hz
      change c • f z = 0
      rw [hf z hz, smul_zero] }
  obtain ⟨_, ⟨S, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range K) ⟨_, ∅, rfl⟩
  refine ⟨S, fun f hf => ?_⟩
  ext z
  have le : K (insert z S) ≤ K S := fun _ h x hx => h x (Finset.mem_insert_of_mem hx)
  have eq : K (insert z S) = K S :=
    le.eq_or_lt.resolve_right (hmin _ ⟨_, rfl⟩)
  have hf' : f ∈ K (insert z S) := eq.symm ▸ (show f ∈ K S from hf)
  exact hf' z (Finset.mem_insert_self _ _)

/-- The norm takes a cusp form to a level-one modular form, detecting nonvanishing.
Its value at a point vanishes whenever the input does, by the identity coset. -/
theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm Γ k) := by
  classical
  obtain ⟨S, hs⟩ := detects (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  let ev : CuspForm Γ k →ₗ[ℂ] (↥S → ℂ) := {
    toFun := fun f z => f z.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  apply FiniteDimensional.of_injective ev
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  suffices h : ModularForm.norm 𝒮ℒ f = 0 by simpa [ModularForm.norm_eq_zero_iff] using h
  apply hs
  intro z hz
  have h : f z = 0 := congrFun hf ⟨z, hz⟩
  simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk] using ⟨1, by simpa using h⟩


/-- A compressed linear map has each eigenvalue represented in the subspace. -/
private lemma compressed (V : Submodule ℂ (ℕ → ℂ)) [FiniteDimensional ℂ V]
    (T : Module.End ℂ (ℕ → ℂ)) :
    Set.Finite { x : ℂ | ∃ a ∈ V, a ≠ 0 ∧ T a = x • a } := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let S : Module.End ℂ V := π.comp (T.comp V.subtype)
  apply S.finite_hasEigenvalue.subset
  rintro x ⟨a, ha, hn, he⟩
  let v : V := ⟨a, ha⟩
  have ret : π a = v := LinearMap.congr_fun hπ v
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h => hn (congrArg Subtype.val h)⟩
  change π (T a) = x • v
  rw [he, map_smul, ret]

/-- The operator on all sequences. Its value at zero is chosen to be zero. -/
private def shift (p : ℕ) : Module.End ℂ (ℕ → ℂ) where
  toFun a n := if n = 0 then 0 else
    a (p*n) + (if p ∣ n then (p : ℂ) * a (n/p) else 0)
  map_add' := by
    intro a b
    ext n
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro r a
    ext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem finiteEigenvalues : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro N hN p _ _
  let : NeZero N := ⟨hN.ne'⟩
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  have : Γ.IsArithmetic := by unfold Γ; infer_instance
  have : Γ.HasDetOne := by unfold Γ; infer_instance
  have := cuspFinite Γ 2
  have hp : (1 : ℝ) ∈ Γ.strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  let c : CuspForm Γ 2 →ₗ[ℂ] (ℕ → ℂ) := {
    toFun := fun f n => (qExpansion 1 f).coeff n
    map_add' := by
      intro f g
      ext n
      change (qExpansion 1 (⇑f + ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos hp f g]
      simp
    map_smul' := by
      intro a f
      ext n
      change (qExpansion 1 (a • ⇑f)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos hp a f]
      simp }

  apply (compressed (LinearMap.range c) (shift p)).subset
  rintro x ⟨g, h1, he⟩
  refine ⟨c g, ⟨g, rfl⟩, ?_, ?_⟩
  · intro h
    have hzero : (qExpansion 1 g).coeff 1 = 0 := congrFun h 1
    exact one_ne_zero (h1.symm.trans hzero)
  · ext n
    change (if n = 0 then 0 else (qExpansion 1 g).coeff (p*n) +
      (if p ∣ n then (p : ℂ) * (qExpansion 1 g).coeff (n/p) else 0)) =
      x * (qExpansion 1 g).coeff n
    by_cases hn : n = 0
    · subst n
      simp [CuspFormClass.qExpansion_coeff_zero g one_pos hp]
    · rw [if_neg hn]
      exact eq_sub_iff_add_eq.mp (he n (Nat.pos_of_ne_zero hn))

end
end SemistableSpectrum

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1.H2 :=
  SemistableSpectrum.finiteEigenvalues
