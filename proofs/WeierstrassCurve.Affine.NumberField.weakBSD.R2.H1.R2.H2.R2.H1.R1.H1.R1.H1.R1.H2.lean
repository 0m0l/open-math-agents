import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R1.H1.R1.H1.R1
-- Credit: @saphitv
-- H2 := ∀ (N : ℕ),     ¬ Even N →     let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)     0 < N → ∃ (d : ℕ) (f : Fin d → CuspForm Γ 2) (b : Fin d → ℕ → ℤ),       (∀ i n, (UpperHalfPlane.qExpansion 1 (f i)).coeff (n + 1) = (b i n : ℂ)) ∧       ∀ (g : CuspForm Γ 2) (c : ℕ → ℤ),         (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) →         ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n


-- Credit: David Loeffler, Mathlib.NumberTheory.ModularForms.NormTrace
-- (Apache 2.0, copyright 2025), for the identity-coset argument below.
open UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace IntegralCuspSequences

private theorem separates {V ι : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (e : ι → V →ₗ[ℂ] ℂ) :
    ∃ t : Finset ι, ∀ v : V, (∀ i ∈ t, e i v = 0) → ∀ i, e i v = 0 := by
  classical
  let K := fun t : Finset ι => ⨅ i ∈ t, LinearMap.ker (e i)
  obtain ⟨t, ht⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True)
    (fun t => Module.finrank ℂ (K t)) ⟨∅, trivial⟩
  refine ⟨t, fun v hv i => ?_⟩
  have h : K (insert i t) ≤ K t := by
    exact le_iInf fun j => le_iInf fun hj =>
      iInf₂_le j (Finset.mem_insert_of_mem hj)
  have eq := Submodule.eq_of_le_of_finrank_le h (ht.le trivial)
  have hm : v ∈ K (insert i t) := by
    rw [eq]
    simpa [K, Submodule.mem_iInf, LinearMap.mem_ker] using hv
  simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hm
  exact hm i (Finset.mem_insert_self ..)

-- The norm to level one vanishes wherever the original form does.
-- The level-one space is finite dimensional, so finitely many evaluations suffice.
private theorem cuspFinite (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] :
    FiniteDimensional ℂ (CuspForm Γ 2) := by
  classical
  let m : ℤ := 2 * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)
  let eval : ℍ → ModularForm 𝒮ℒ m →ₗ[ℂ] ℂ := fun z =>
    { toFun := fun f => f z, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  obtain ⟨t, ht⟩ := separates eval
  let E : CuspForm Γ 2 →ₗ[ℂ] (t → ℂ) :=
    { toFun := fun f z => f z, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  apply Module.Finite.of_injective E
  refine (injective_iff_map_eq_zero E).mpr fun f hf => ?_
  have hn : ModularForm.norm 𝒮ℒ f = 0 := by
    ext z
    refine ht (ModularForm.norm 𝒮ℒ f) ?_ z
    intro a ha
    have hz : f a = 0 := congrFun hf ⟨a,ha⟩
    change ModularForm.norm 𝒮ℒ f a = 0
    simpa [Finset.prod_eq_zero_iff, QuotientGroup.exists_mk]
      using ⟨1, by simp [hz]⟩
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hn)

private theorem integralGenerators {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (e : ℕ → V →ₗ[ℂ] ℂ) :
    ∃ (d : ℕ) (f : Fin d → V) (b : Fin d → ℕ → ℤ),
      (∀ i n, e n (f i) = (b i n : ℂ)) ∧
      ∀ (g : V) (c : ℕ → ℤ), (∀ n, e n g = (c n : ℂ)) →
        ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n := by
  classical
  let S : Submodule ℤ (ℕ → ℤ) :=
    { carrier := {c | ∃ g : V, ∀ n, e n g = (c n : ℂ)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨g,hg⟩ ⟨h,hh⟩
        exact ⟨g+h, by simp [hg,hh]⟩
      smul_mem' := by
        rintro a b ⟨g,hg⟩
        exact ⟨(a : ℂ) • g, by simp [hg]⟩ }
  obtain ⟨t,ht⟩ := separates e
  let R : S →ₗ[ℤ] (t → ℤ) :=
    { toFun := fun c i => c.val i, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have : Module.Finite ℤ S := by
    apply Module.Finite.of_injective R
    refine (injective_iff_map_eq_zero R).mpr fun c hc => ?_
    obtain ⟨g,hg⟩ := c.property
    have hz := ht g (fun i hi => by
      rw [hg, show c.val i = 0 from congrFun hc ⟨i,hi⟩, Int.cast_zero])
    ext i
    exact_mod_cast (hg i).symm.trans (hz i)
  obtain ⟨d,b,hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := S)
  choose f hf using fun i => (show ∃ g : V, ∀ n, e n g = ((b i).val n : ℂ) from (b i).property)
  refine ⟨d, f, fun i => (b i).val, hf, fun g c hc => ?_⟩
  have hm : (⟨c,g,hc⟩ : S) ∈ Submodule.span ℤ (Set.range b) := by simp [hb]
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  refine ⟨x, fun n => ?_⟩
  simpa [Submodule.coe_sum, Finset.sum_apply] using
    congrFun (congrArg Subtype.val hx.symm) n

private theorem result (N : ℕ) [NeZero N] :
    let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ∃ (d : ℕ) (f : Fin d → CuspForm Γ 2) (b : Fin d → ℕ → ℤ),
      (∀ i n, (UpperHalfPlane.qExpansion 1 (f i)).coeff (n + 1) = (b i n : ℂ)) ∧
      ∀ (g : CuspForm Γ 2) (c : ℕ → ℤ),
        (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) →
        ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n := by
  intro Γ
  have := cuspFinite Γ
  have hΓ : 1 ∈ Γ.strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  let e : ℕ → CuspForm Γ 2 →ₗ[ℂ] ℂ := fun n =>
    { toFun := fun f => (UpperHalfPlane.qExpansion 1 f).coeff (n + 1)
      map_add' := by
        intro f g
        simp only [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓ, map_add]
      map_smul' := by
        intro a f
        simp only [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ,
          PowerSeries.coeff_smul, RingHom.id_apply] }
  exact integralGenerators e
end IntegralCuspSequences

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro N _ Γ hN
  haveI : NeZero N := ⟨hN.ne'⟩
  exact IntegralCuspSequences.result N
