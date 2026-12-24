import OMAStatements.S_mo_372522

open OMA.S_mo_372522 MeasureTheory Module Matrix
open scoped Pointwise Kronecker
namespace OMA.P_mo_372522

variable {G : Type} [Group G]

def translates (G : Type) [Group G] : Subalgebra ℂ (G → ℂ) where
  carrier := {f | ∃ s : Set (G → ℂ), s.Finite ∧
    ∀ h : G, (fun g => f (g * h)) ∈ Submodule.span ℂ s}
  algebraMap_mem' c := ⟨{fun _ => c}, Set.finite_singleton _, fun _ =>
    Submodule.mem_span_singleton_self _⟩
  add_mem' := by
    rintro f q ⟨s, hs, hf⟩ ⟨t, ht, hq⟩
    refine ⟨s ∪ t, hs.union ht, fun h => Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono Set.subset_union_left (hf h)
    · exact Submodule.span_mono Set.subset_union_right (hq h)
  mul_mem' := by
    rintro f q ⟨s, hs, hf⟩ ⟨t, ht, hq⟩
    exact ⟨s * t, hs.mul ht, fun h => by
      rw [← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul (hf h) (hq h)⟩

lemma sums_mem {A : Subalgebra ℂ (G → ℂ)} {ι : Type} [Fintype ι] (f : ι → G → ℂ)
    (hf : ∀ i, f i ∈ A) : (fun g => ∑ i, f i g) ∈ A := by
  convert A.sum_mem (t := Finset.univ) (fun i _ => hf i) using 1
  exact funext fun g => (Finset.sum_apply _ _ _).symm

lemma coordinate_mem {d : ℕ} (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (σ : ℂ →+* ℂ) (a b : Fin d) : (fun g => σ (U g a b)) ∈ translates G := by
  let v : Fin d → G → ℂ := fun c g => σ (U g a c)
  refine ⟨Set.range v, Set.finite_range _, fun h => ?_⟩
  have eqn : (fun g => σ (U (g * h) a b)) = ∑ c, σ (U h c b) • v c := by
    ext g
    simp only [map_mul, Matrix.mul_apply, map_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  rw [eqn]
  exact Submodule.sum_mem _ fun c _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

lemma entry_mem {d n : ℕ} (A : Subalgebra ℂ (G → ℂ))
    (U : G → Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Idx d) (Idx d) ℂ)
    (i j : Fin n → Idx d)
    (hu : ∀ a b, (fun g => U g a b) ∈ A)
    (hs : ∀ a b, (fun g => star (U g a b)) ∈ A) :
    (fun g => entry X i j (U g)) ∈ A := by
  have h : ∀ a b : Idx d,
      (fun g => ((U g ⊗ₖ (U g).map star) * X * ((U g)ᴴ ⊗ₖ (U g)ᵀ)) a b) ∈ A := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply]
    apply sums_mem
    intro c
    apply A.mul_mem
    · apply sums_mem
      intro e
      exact A.mul_mem (A.mul_mem (hu _ _) (hs _ _)) (A.algebraMap_mem (X e c))
    · exact A.mul_mem (hs _ _) (hu _ _)
  convert A.prod_mem (t := Finset.univ) (fun k _ => h (i k) (j k)) using 1
  exact funext fun g => by simp only [entry, Finset.prod_apply]

lemma finite_sample {V : Type} [AddCommGroup V] [Module ℂ V] (v : G → V)
    [FiniteDimensional ℂ (Submodule.span ℂ (Set.range v))] :
    ∃ (I : Type) (_ : Fintype I) (x : I → G),
      Submodule.span ℂ (Set.range (v ∘ x)) = Submodule.span ℂ (Set.range v) := by
  classical
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (Submodule.span ℂ (Set.range v))))
  let x : s → G := fun a => (hs a.property).choose
  have hx (a : s) : v (x a) = a := (hs a.property).choose_spec
  refine ⟨s, inferInstance, x, ?_⟩
  rw [he]
  congr 1
  ext a
  exact ⟨fun ⟨b, hb⟩ => (show v (x b) = a from hb) ▸ (hx b).symm ▸ b.property,
    fun ha => ⟨⟨a, ha⟩, hx ⟨a, ha⟩⟩⟩

end OMA.P_mo_372522

open OMA.P_mo_372522

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_372522.main := by
  classical
  intro G _ _ _ _ _ _ _ μ _ _ d n U hU X i j
  let f : G → ℂ := fun g => entry X i j (U g)
  change (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (x : I → G) (h : J → G),
    grid f x h) ∧ _
  have hf : Continuous f :=
    entry_mem (continuousSubalgebra (R := ℂ)) U X i j
      (fun a b => by change Continuous (fun g => U g a b); fun_prop)
      (fun a b => by change Continuous (fun g => star (U g a b)); fun_prop)
  obtain ⟨s, hs, htrans⟩ := entry_mem (translates G) U X i j
    (fun a b => coordinate_mem U (RingHom.id ℂ) a b)
    (fun a b => coordinate_mem U (starRingEnd ℂ) a b)
  let D := Submodule.span ℂ (Set.range (diffRow f))
  have hD : D ≤ Submodule.span ℂ s := Submodule.span_le.mpr (by
    rintro _ ⟨h, rfl⟩
    exact Submodule.sub_mem _ (htrans h) (by simpa using htrans 1))
  letI := FiniteDimensional.span_of_finite (K := ℂ) hs
  letI : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le hD
  letI : FiniteDimensional ℂ (space f) := by
    letI := FiniteDimensional.span_of_finite (K := ℂ) (Set.finite_singleton (1 : G → ℂ))
    change FiniteDimensional ℂ ↥(D ⊔ Submodule.span ℂ {(1 : G → ℂ)})
    infer_instance
  refine ⟨?_, ?_⟩
  · obtain ⟨J, _, h, hh⟩ := finite_sample (diffRow f)
    have hp : Submodule.span ℂ (Set.range (point f)) = ⊤ := by
      apply top_unique
      intro L _
      apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
      intro a ha
      have hz := (Submodule.mem_iInf _).mp ha
      have : a = 0 := Subtype.ext (funext fun g => hz g)
      simp [this]
    obtain ⟨I, _, x, hx⟩ := finite_sample (point f)
    exact ⟨I, J, inferInstance, inferInstance, x, h, hh, hx.trans hp⟩
  · intro I J _ _ x h hg
    have hc : ∀ a : space f, Continuous a.val := by
      have hle : space f ≤ (continuousSubalgebra (R := ℂ)).toSubmodule := by
        apply sup_le <;> apply Submodule.span_le.mpr
        · rintro _ ⟨b, rfl⟩
          exact (hf.comp (continuous_id.mul continuous_const)).sub hf
        · rintro _ rfl
          exact continuous_const
      exact fun a => hle a.property
    let L : Dual ℂ (space f) :=
      { toFun := fun a => ∫ g, a.val g⁻¹ ∂μ
        map_add' := fun a b => integral_add
          ((hc a).comp continuous_inv |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hc b).comp continuous_inv |>.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c a => integral_smul c (fun g => a.val g⁻¹) }
    let one : space f := ⟨1, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
    let row (b : G) : space f := ⟨diffRow f b, Submodule.mem_sup_left (Submodule.subset_span ⟨b, rfl⟩)⟩
    constructor
    · obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        (show L ∈ Submodule.span ℂ (Set.range (point f ∘ x)) by rw [hg.2]; trivial)
      refine ⟨w, ?_, fun b => ?_⟩
      · simpa [one, L, point] using congrArg (fun M : Dual ℂ (space f) => M one) hw
      · have ht := integral_mul_left_eq_self (μ := μ) (fun g => f g⁻¹) (h b)⁻¹
        simp only [_root_.mul_inv_rev, inv_inv] at ht
        have hz : L (row (h b)) = 0 := by
          change (∫ g, f (g⁻¹ * h b) - f g⁻¹ ∂μ) = 0
          rw [integral_sub, ht, sub_self]
          · exact (by fun_prop : Continuous (fun g => f (g⁻¹ * h b))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact (hf.comp continuous_inv).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        change (∑ a, w a * (f (x a * h b) - f (x a))) = 0
        simpa [row, point, diffRow] using
          ((congrArg (fun M : Dual ℂ (space f) => M (row (h b))) hw).trans hz)
    · intro w hw
      let W : (G → ℂ) →ₗ[ℂ] ℂ := ∑ a, w a • LinearMap.proj (x a)
      have hker : D ≤ LinearMap.ker W := by
        change Submodule.span ℂ _ ≤ _
        rw [← hg.1, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        simpa [W, diffRow] using hw.2 b
      have he (b : G) : (∑ a, w a * f (x a * b)) = ∑ a, w a * f (x a) := by
        have hz : W (diffRow f b) = 0 := hker (Submodule.subset_span ⟨b, rfl⟩)
        simpa [W, diffRow, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz
      have eqn := congrArg (fun k : G → ℂ => ∫ b, k b ∂μ) (funext he)
      change (∫ b, ∑ a, w a * f (x a * b) ∂μ) =
        ∫ _ : G, (∑ a, w a * f (x a)) ∂μ at eqn
      rw [integral_finsetSum] at eqn
      · simp only [integral_const_mul, integral_mul_left_eq_self, integral_const,
          probReal_univ, one_smul, ← Finset.sum_mul, hw.1, one_mul] at eqn
        exact eqn
      · intro a _
        exact (by fun_prop : Continuous (fun b => w a * f (x a * b))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
