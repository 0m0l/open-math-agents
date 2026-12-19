import OMAStatements.S_mo_458050
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Basis.Basic

open OMA.S_mo_458050

namespace OMA.P_mo_458050

section Part1

variable {X V : Type}
  [SeminormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

noncomputable def pairDual (T : X →L[ℂ] (V →L[ℂ] V)) (u v : V) : StrongDual ℂ X :=
  LinearMap.mkContinuous
    { toFun := fun x => @inner ℂ V _ u (T x v)
      map_add' := fun x y => by simp [inner_add_right]
      map_smul' := fun c x => by simp [inner_smul_right] }
    (‖u‖ * ‖T‖ * ‖v‖)
    (fun x => by
      calc ‖@inner ℂ V _ u (T x v)‖
          ≤ ‖u‖ * ‖T x v‖ := norm_inner_le_norm u (T x v)
        _ ≤ ‖u‖ * (‖T x‖ * ‖v‖) := by gcongr; exact (T x).le_opNorm v
        _ ≤ ‖u‖ * (‖T‖ * ‖x‖ * ‖v‖) := by gcongr; exact T.le_opNorm x
        _ = ‖u‖ * ‖T‖ * ‖v‖ * ‖x‖ := by ring)

lemma pairDual_apply (T : X →L[ℂ] (V →L[ℂ] V)) (u v : V) (x : X) :
    pairDual T u v x = @inner ℂ V _ u (T x v) := rfl

lemma pairDual_norm_le (T : X →L[ℂ] (V →L[ℂ] V)) (u v : V) :
    ‖pairDual T u v‖ ≤ ‖u‖ * ‖T‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

lemma pairDual_add_left (T : X →L[ℂ] (V →L[ℂ] V)) (u₁ u₂ v : V) :
    pairDual T (u₁ + u₂) v = pairDual T u₁ v + pairDual T u₂ v := by
  ext x
  simp [pairDual_apply, inner_add_left]

lemma pairDual_smul_left (T : X →L[ℂ] (V →L[ℂ] V)) (c : ℂ) (u v : V) :
    pairDual T (c • u) v = star c • pairDual T u v := by
  ext x
  simp [pairDual_apply, inner_smul_left]

lemma pairDual_add_right (T : X →L[ℂ] (V →L[ℂ] V)) (u v₁ v₂ : V) :
    pairDual T u (v₁ + v₂) = pairDual T u v₁ + pairDual T u v₂ := by
  ext x
  simp [pairDual_apply, inner_add_right]

lemma pairDual_smul_right (T : X →L[ℂ] (V →L[ℂ] V)) (c : ℂ) (u v : V) :
    pairDual T u (c • v) = c • pairDual T u v := by
  ext x
  simp [pairDual_apply, inner_smul_right]

noncomputable def rieszDual (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) (v : V) : StrongDual ℂ V :=
  LinearMap.mkContinuous
    { toFun := fun u => star (Ψ (pairDual T u v))
      map_add' := fun u₁ u₂ => by simp [pairDual_add_left]
      map_smul' := fun c u => by simp [pairDual_smul_left] }
    (‖Ψ‖ * ‖T‖ * ‖v‖)
    (fun u => by
      calc ‖star (Ψ (pairDual T u v))‖
          = ‖Ψ (pairDual T u v)‖ := norm_star _
        _ ≤ ‖Ψ‖ * ‖pairDual T u v‖ := Ψ.le_opNorm _
        _ ≤ ‖Ψ‖ * (‖u‖ * ‖T‖ * ‖v‖) := by gcongr; exact pairDual_norm_le T u v
        _ = ‖Ψ‖ * ‖T‖ * ‖v‖ * ‖u‖ := by ring)

lemma rieszDual_apply (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) (v u : V) :
    rieszDual T Ψ v u = star (Ψ (pairDual T u v)) := rfl

lemma rieszDual_norm_le (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) (v : V) :
    ‖rieszDual T Ψ v‖ ≤ ‖Ψ‖ * ‖T‖ * ‖v‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

lemma inner_toDual_symm_rieszDual (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) (u v : V) :
    @inner ℂ V _ u ((InnerProductSpace.toDual ℂ V).symm (rieszDual T Ψ v)) =
      Ψ (pairDual T u v) := by
  rw [← inner_conj_symm]
  simp [rieszDual_apply]

noncomputable def extendApply (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => (InnerProductSpace.toDual ℂ V).symm (rieszDual T Ψ v)
      map_add' := fun v₁ v₂ => by
        apply ext_inner_left ℂ
        intro u
        simp [inner_add_right, inner_toDual_symm_rieszDual, pairDual_add_right]
      map_smul' := fun c v => by
        apply ext_inner_left ℂ
        intro u
        simp [inner_smul_right, inner_toDual_symm_rieszDual, pairDual_smul_right] }
    (‖Ψ‖ * ‖T‖)
    (fun v => by
      change ‖(InnerProductSpace.toDual ℂ V).symm (rieszDual T Ψ v)‖ ≤ ‖Ψ‖ * ‖T‖ * ‖v‖
      rw [LinearIsometryEquiv.norm_map]
      exact rieszDual_norm_le T Ψ v)

lemma inner_extendApply (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) (u v : V) :
    @inner ℂ V _ u (extendApply T Ψ v) = Ψ (pairDual T u v) :=
  inner_toDual_symm_rieszDual T Ψ u v

lemma extendApply_norm_le (T : X →L[ℂ] (V →L[ℂ] V))
    (Ψ : StrongDual ℂ (StrongDual ℂ X)) :
    ‖extendApply T Ψ‖ ≤ ‖Ψ‖ * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

noncomputable def extendToDoubleDual (T : X →L[ℂ] (V →L[ℂ] V)) :
    StrongDual ℂ (StrongDual ℂ X) →L[ℂ] (V →L[ℂ] V) :=
  LinearMap.mkContinuous
    { toFun := extendApply T
      map_add' := fun Ψ₁ Ψ₂ => by
        ext v
        apply ext_inner_left ℂ
        intro u
        simp [inner_add_right, inner_extendApply]
      map_smul' := fun c Ψ => by
        ext v
        apply ext_inner_left ℂ
        intro u
        simp [inner_smul_right, inner_extendApply] }
    ‖T‖
    (fun Ψ => by
      simpa [mul_comm] using extendApply_norm_le T Ψ)

lemma extendToDoubleDual_inclusion (T : X →L[ℂ] (V →L[ℂ] V)) (x : X) :
    extendToDoubleDual T (NormedSpace.inclusionInDoubleDual ℂ X x) = T x := by
  ext v
  apply ext_inner_left ℂ
  intro u
  change @inner ℂ V _ u (extendApply T (NormedSpace.inclusionInDoubleDual ℂ X x) v) =
    @inner ℂ V _ u (T x v)
  rw [inner_extendApply]
  rfl

lemma evenDualInclusion_norm_le (E : ComplexSeminormedSpace) (k : ℕ) (x : E.carrier) :
    letI := E.instGroup
    letI := E.instSpace
    letI := (iterDoubleDual E k).instGroup
    letI := (iterDoubleDual E k).instSpace
    ‖evenDualInclusion E k x‖ ≤ ‖x‖ := by
  induction k with
  | zero =>
    let := E.instGroup
    let := E.instSpace
    exact le_rfl
  | succ k ih =>
    let prev := iterDoubleDual E k
    let := E.instGroup
    let := E.instSpace
    let := prev.instGroup
    let := prev.instSpace
    let := (iterDoubleDual E (k + 1)).instGroup
    let := (iterDoubleDual E (k + 1)).instSpace
    calc ‖evenDualInclusion E (k + 1) x‖
        = ‖NormedSpace.inclusionInDoubleDual ℂ prev.carrier (evenDualInclusion E k x)‖ := rfl
      _ ≤ ‖evenDualInclusion E k x‖ := NormedSpace.double_dual_bound ℂ prev.carrier _
      _ ≤ ‖x‖ := ih

lemma exists_iterDoubleDual_extension (E : ComplexSeminormedSpace) (k : ℕ)
    (T : letI := E.instGroup; letI := E.instSpace; E.carrier →L[ℂ] (V →L[ℂ] V)) :
    letI := E.instGroup
    letI := E.instSpace
    letI := (iterDoubleDual E k).instGroup
    letI := (iterDoubleDual E k).instSpace
    ∃ Φ : (iterDoubleDual E k).carrier →L[ℂ] (V →L[ℂ] V),
      (∀ x : E.carrier, Φ (evenDualInclusion E k x) = T x) ∧ ‖Φ‖ ≤ ‖T‖ := by
  induction k with
  | zero =>
    let := E.instGroup
    let := E.instSpace
    exact ⟨T, fun _ => rfl, le_rfl⟩
  | succ k ih =>
    let prev := iterDoubleDual E k
    let := E.instGroup
    let := E.instSpace
    let := prev.instGroup
    let := prev.instSpace
    let := (iterDoubleDual E (k + 1)).instGroup
    let := (iterDoubleDual E (k + 1)).instSpace
    obtain ⟨Φ, hΦ_eq, hΦ_norm⟩ := ih
    let Φ' : (iterDoubleDual E (k + 1)).carrier →L[ℂ] (V →L[ℂ] V) := extendToDoubleDual Φ
    refine ⟨Φ', ?_, ?_⟩
    · intro x
      change extendToDoubleDual Φ
        (NormedSpace.inclusionInDoubleDual ℂ prev.carrier (evenDualInclusion E k x)) = T x
      rw [extendToDoubleDual_inclusion, hΦ_eq]
    · refine (ContinuousLinearMap.opNorm_le_bound Φ' (norm_nonneg Φ) ?_).trans hΦ_norm
      intro Ψ
      rw [mul_comm]
      exact extendApply_norm_le Φ Ψ

lemma part1 :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
       (A : V →L[ℂ] V) (hA : IsStarNormal A) (k : ℕ),
      let E : ComplexSeminormedSpace := ⟨C(spectrum ℂ A, ℂ), inferInstance, inferInstance⟩
      letI := (iterDoubleDual E k).instGroup
      letI := (iterDoubleDual E k).instSpace
      ∃ Φ : (iterDoubleDual E k).carrier →L[ℂ] (V →L[ℂ] V),
        (∀ f : C(spectrum ℂ A, ℂ), Φ (evenDualInclusion E k f) = cfcHom (R := ℂ) hA f) ∧
        ‖Φ‖ = 1 := by
  intro V _ _ _ _ A hA k
  let E : ComplexSeminormedSpace := ⟨C(spectrum ℂ A, ℂ), inferInstance, inferInstance⟩
  let := (iterDoubleDual E k).instGroup
  let := (iterDoubleDual E k).instSpace
  let T : C(spectrum ℂ A, ℂ) →L[ℂ] (V →L[ℂ] V) :=
    LinearMap.mkContinuous (cfcHom (R := ℂ) hA).toLinearMap 1 (fun f => by
      simpa [one_mul] using (norm_cfcHom (𝕜 := ℂ) A f hA).le)
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨Φ, hΦ_eq, hΦ_norm⟩ := exists_iterDoubleDual_extension E k T
  refine ⟨Φ, hΦ_eq, le_antisymm (hΦ_norm.trans hT_norm) ?_⟩
  have h1_norm : ‖(1 : C(spectrum ℂ A, ℂ))‖ = 1 := by
    rw [← norm_cfcHom (𝕜 := ℂ) A 1 hA, map_one]
    exact ContinuousLinearMap.norm_id
  have h_inc : ‖evenDualInclusion E k (1 : C(spectrum ℂ A, ℂ))‖ ≤ 1 := by
    calc ‖evenDualInclusion E k (1 : C(spectrum ℂ A, ℂ))‖
        ≤ ‖(1 : C(spectrum ℂ A, ℂ))‖ := evenDualInclusion_norm_le E k 1
      _ = 1 := h1_norm
  have h_le : (1 : ℝ) ≤ ‖Φ‖ * ‖evenDualInclusion E k (1 : C(spectrum ℂ A, ℂ))‖ := by
    calc (1 : ℝ) = ‖(1 : V →L[ℂ] V)‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖cfcHom (R := ℂ) hA 1‖ := by rw [map_one]
      _ = ‖Φ (evenDualInclusion E k (1 : C(spectrum ℂ A, ℂ)))‖ := by rw [hΦ_eq 1]; rfl
      _ ≤ ‖Φ‖ * ‖evenDualInclusion E k (1 : C(spectrum ℂ A, ℂ))‖ := Φ.le_opNorm _
  calc (1 : ℝ) ≤ ‖Φ‖ * ‖evenDualInclusion E k (1 : C(spectrum ℂ A, ℂ))‖ := h_le
    _ ≤ ‖Φ‖ * 1 := by gcongr
    _ = ‖Φ‖ := mul_one _

end Part1

section Part2

abbrev Q := Set.Icc (0 : ℝ) 1

lemma exists_sep_radius (s : Finset Q) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y := by
  by_cases hne : s.offDiag.Nonempty
  · let D := s.offDiag.image (fun p : Q × Q => dist p.1 p.2)
    have hD : D.Nonempty := hne.image _
    refine ⟨D.min' hD, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro d hd
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
      exact dist_pos.mpr (Finset.mem_offDiag.mp hxy).2.2
    · intro x hx y hy hxy
      exact Finset.min'_le D _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx y hy hxy
    exact absurd ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩ hne

lemma exists_continuous_interp (s : Finset Q) (u : Q → ℂ) (hu : ∀ x ∈ s, ‖u x‖ ≤ 1) :
    ∃ f : C(Q, ℂ), ‖f‖ ≤ 1 ∧ ∀ x ∈ s, f x = u x := by
  obtain ⟨r, hr_pos, hr⟩ := exists_sep_radius s
  let φ : Q → Q → ℝ := fun x t => max 0 (1 - dist t x / (r / 2))
  have hφ_cont : ∀ x : Q, Continuous (φ x) := fun x => by
    unfold φ
    fun_prop
  have hφ_nonneg : ∀ x t : Q, 0 ≤ φ x t := fun x t => le_max_left _ _
  have hφ_le_one : ∀ x t : Q, φ x t ≤ 1 := fun x t => by
    apply max_le zero_le_one
    have hdiv : 0 ≤ dist t x / (r / 2) := div_nonneg dist_nonneg (by linarith)
    linarith
  have hφ_self : ∀ x : Q, φ x x = 1 := fun x => by
    simp [φ]
  have hφ_zero : ∀ x t : Q, r / 2 ≤ dist t x → φ x t = 0 := fun x t h => by
    apply max_eq_left
    have h1 : 1 ≤ dist t x / (r / 2) := (one_le_div (by linarith)).mpr h
    linarith
  let f : C(Q, ℂ) :=
    ⟨fun t => ∑ x ∈ s, ((φ x t : ℝ) : ℂ) * u x, by
      apply continuous_finsetSum
      intro x _
      exact (Complex.continuous_ofReal.comp (hφ_cont x)).mul continuous_const⟩
  refine ⟨f, ?_, ?_⟩
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    by_cases h_ex : ∃ x ∈ s, φ x t ≠ 0
    · obtain ⟨x₀, hx₀, hx₀_ne⟩ := h_ex
      have h_lt : dist t x₀ < r / 2 := by
        by_contra h_ge
        push Not at h_ge
        exact hx₀_ne (hφ_zero x₀ t h_ge)
      have h_eq : f t = ((φ x₀ t : ℝ) : ℂ) * u x₀ := by
        change ∑ x ∈ s, ((φ x t : ℝ) : ℂ) * u x = ((φ x₀ t : ℝ) : ℂ) * u x₀
        apply Finset.sum_eq_single x₀
        · intro x hx hne
          have h_dist : r / 2 ≤ dist t x := by
            have h_tri : r ≤ dist x x₀ := hr x hx x₀ hx₀ hne
            have h_le : dist x x₀ ≤ dist t x + dist t x₀ := by
              rw [dist_comm t x]
              exact dist_triangle x t x₀
            linarith
          simp [hφ_zero x t h_dist]
        · intro hnot
          exact absurd hx₀ hnot
      rw [h_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg x₀ t)]
      calc φ x₀ t * ‖u x₀‖ ≤ 1 * 1 := by gcongr; exact hφ_le_one x₀ t; exact hu x₀ hx₀
        _ = 1 := one_mul 1
    · push Not at h_ex
      have h_eq : f t = 0 := by
        change ∑ x ∈ s, ((φ x t : ℝ) : ℂ) * u x = 0
        apply Finset.sum_eq_zero
        intro x hx
        simp [h_ex x hx]
      rw [h_eq, norm_zero]
      exact zero_le_one
  · intro y hy
    change ∑ x ∈ s, ((φ x y : ℝ) : ℂ) * u x = u y
    rw [Finset.sum_eq_single y]
    · simp [hφ_self y]
    · intro x hx hne
      have h_dist : r / 2 ≤ dist y x := by
        have := hr y hy x hx hne.symm
        linarith
      simp [hφ_zero x y h_dist]
    · intro hnot
      exact absurd hy hnot

lemma sum_norm_le_norm_sum_pointEval (s : Finset Q) (c : Q → ℂ) :
    ∑ x ∈ s, ‖c x‖ ≤ ‖∑ x ∈ s, c x • pointEval x‖ := by
  let u : Q → ℂ := fun x => if c x = 0 then 0 else ((‖c x‖ : ℝ) : ℂ) / c x
  have hu : ∀ x ∈ s, ‖u x‖ ≤ 1 := by
    intro x _
    dsimp [u]
    split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_continuous_interp s u hu
  have heval : (∑ x ∈ s, c x • pointEval x) f = ((∑ x ∈ s, ‖c x‖ : ℝ) : ℂ) := by
    rw [sum_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro x hx
    change c x * f x = ((‖c x‖ : ℝ) : ℂ)
    rw [hf_eq x hx]
    dsimp [u]
    split_ifs with h
    · simp [h]
    · exact mul_div_cancel₀ _ h
  have h_le : ‖(∑ x ∈ s, c x • pointEval x) f‖ ≤ ‖∑ x ∈ s, c x • pointEval x‖ * ‖f‖ :=
    (∑ x ∈ s, c x • pointEval x).le_opNorm f
  rw [heval, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg (fun x _ => norm_nonneg (c x)))] at h_le
  calc ∑ x ∈ s, ‖c x‖ ≤ ‖∑ x ∈ s, c x • pointEval x‖ * ‖f‖ := h_le
    _ ≤ ‖∑ x ∈ s, c x • pointEval x‖ * 1 := by gcongr
    _ = ‖∑ x ∈ s, c x • pointEval x‖ := mul_one _

lemma exists_dual_extension_of_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (v : ι → E) (h : ι → ℂ)
    (hbound : ∀ (s : Finset ι) (c : ι → ℂ), ∑ x ∈ s, ‖c x‖ ≤ ‖∑ x ∈ s, c x • v x‖)
    (hh : ∀ x : ι, ‖h x‖ ≤ 1) :
    ∃ Λ : StrongDual ℂ E, ∀ x : ι, Λ (v x) = h x := by
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff]
    intro l hl
    ext x
    have hle := hbound l.support l
    have hsum : ∑ y ∈ l.support, l y • v y = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
    rw [hsum, norm_zero] at hle
    by_cases hx : x ∈ l.support
    · have hzero : ‖l x‖ = 0 :=
        le_antisymm
          (le_trans (Finset.single_le_sum (fun y _ => norm_nonneg (l y)) hx) hle)
          (norm_nonneg _)
      exact norm_eq_zero.mp hzero
    · exact Finsupp.notMem_support_iff.mp hx
  let p : Subspace ℂ E := Submodule.span ℂ (Set.range v)
  let b : Module.Basis ι ℂ p := Module.Basis.span hli
  let L_lin : p →ₗ[ℂ] ℂ := b.constr ℂ h
  have hL_bound : ∀ u : p, ‖L_lin u‖ ≤ 1 * ‖u‖ := by
    intro u
    rw [one_mul]
    have hu_eq : u = ∑ x ∈ (b.repr u).support, b.repr u x • b x := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr u).symm
    have hL_val : L_lin u = ∑ x ∈ (b.repr u).support, b.repr u x * h x := by
      conv_lhs => rw [hu_eq]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [map_smul, smul_eq_mul]
      simp [L_lin]
    have hcoe_eq : (u : E) = ∑ x ∈ (b.repr u).support, b.repr u x • v x := by
      conv_lhs => rw [hu_eq]
      rw [Submodule.coe_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Submodule.coe_smul_of_tower, Module.Basis.coe_span_apply]
    calc ‖L_lin u‖
        = ‖∑ x ∈ (b.repr u).support, b.repr u x * h x‖ := by rw [hL_val]
      _ ≤ ∑ x ∈ (b.repr u).support, ‖b.repr u x * h x‖ := norm_sum_le _ _
      _ = ∑ x ∈ (b.repr u).support, ‖b.repr u x‖ * ‖h x‖ := by
          apply Finset.sum_congr rfl; intro x _; exact norm_mul _ _
      _ ≤ ∑ x ∈ (b.repr u).support, ‖b.repr u x‖ * 1 := by
          gcongr with x _; exact hh x
      _ = ∑ x ∈ (b.repr u).support, ‖b.repr u x‖ := by simp
      _ ≤ ‖∑ x ∈ (b.repr u).support, b.repr u x • v x‖ := hbound _ _
      _ = ‖(u : E)‖ := by rw [hcoe_eq]
      _ = ‖u‖ := rfl
  let L : StrongDual ℂ p := LinearMap.mkContinuous L_lin 1 hL_bound
  obtain ⟨Λ, hΛ, _⟩ := exists_extension_norm_eq p L
  refine ⟨Λ, fun x => ?_⟩
  have hbx : ((b x : p) : E) = v x := Module.Basis.coe_span_apply hli x
  rw [← hbx, hΛ (b x)]
  change L_lin (b x) = h x
  simp [L_lin]

lemma exists_bidual_with_pointEval (h : Q → ℂ) (hh : ∀ x : Q, ‖h x‖ ≤ 1) :
    ∃ Λ : StrongDual ℂ (StrongDual ℂ C(Q, ℂ)), ∀ x : Q, Λ (pointEval x) = h x :=
  exists_dual_extension_of_bound (pointEval (Q := Q)) h sum_norm_le_norm_sum_pointEval hh

def ratSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv :=
    { refl := fun x => ⟨0, by simp⟩
      symm := fun ⟨q, hq⟩ => ⟨-q, by push_cast; linarith⟩
      trans := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => ⟨q₁ + q₂, by push_cast; linarith⟩ }

lemma exists_rep_in_half (c : Quotient ratSetoid) :
    ∃ x : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ Quotient.mk ratSetoid x = c := by
  induction c using Quotient.inductionOn with
  | h y =>
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show y - 1 / 2 < y by linarith)
    refine ⟨y - q, ⟨by linarith, by linarith⟩, ?_⟩
    apply Quotient.sound
    exact ⟨-q, by push_cast; ring⟩

lemma exists_nonmeasurable_subset_Icc : ∃ S : Set Q, ¬ MeasurableSet S := by
  let rep : Quotient ratSetoid → ℝ := fun c => Classical.choose (exists_rep_in_half c)
  have hrep_mem : ∀ c, rep c ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    fun c => (Classical.choose_spec (exists_rep_in_half c)).1
  have hrep_mk : ∀ c, Quotient.mk ratSetoid (rep c) = c :=
    fun c => (Classical.choose_spec (exists_rep_in_half c)).2
  let V : Set ℝ := Set.range rep
  have hV_sub : V ⊆ Set.Icc (0 : ℝ) (1 / 2) := by
    rintro x ⟨c, rfl⟩
    exact hrep_mem c
  have hV_sub_Icc : V ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have h := hV_sub hx
    exact ⟨h.1, by linarith [h.2]⟩
  let Q₀ : Set ℚ := {q : ℚ | (-1 / 2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 / 2}
  have hQ₀_inf : Infinite Q₀ := by
    refine Infinite.of_injective
      (fun n : ℕ => (⟨(1 : ℚ) / (n + 2), ?_⟩ : Q₀)) ?_
    · constructor
      · have hnn : (0 : ℝ) ≤ (((1 : ℚ) / (n + 2) : ℚ) : ℝ) := by positivity
        linarith
      · have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        push_cast
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
        linarith
    · intro m n hmn
      have h1 : (1 : ℚ) / (m + 2) = (1 : ℚ) / (n + 2) := congrArg Subtype.val hmn
      have hm : (m : ℚ) + 2 ≠ 0 := by positivity
      have hn : (n : ℚ) + 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hm hn] at h1
      have h2 : (m : ℚ) = (n : ℚ) := by linarith
      exact Nat.cast_injective h2
  have h_disj : Pairwise (fun a b : Q₀ =>
      Disjoint ((fun x : ℝ => x + (a.1 : ℝ)) '' V) ((fun x : ℝ => x + (b.1 : ℝ)) '' V)) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro y ⟨v₁, ⟨c₁, rfl⟩, rfl⟩ ⟨v₂, ⟨c₂, rfl⟩, hEq⟩
    have hc : c₁ = c₂ := by
      rw [← hrep_mk c₁, ← hrep_mk c₂]
      apply Quotient.sound
      exact ⟨b.1 - a.1, by push_cast; linarith⟩
    rw [hc] at hEq
    have hq : (a.1 : ℝ) = (b.1 : ℝ) := by linarith
    exact hab (Subtype.ext (Rat.cast_injective hq))
  have h_cover : Set.Icc (0 : ℝ) (1 / 2) ⊆ ⋃ q : Q₀, (fun x : ℝ => x + (q.1 : ℝ)) '' V := by
    intro x hx
    let c := Quotient.mk ratSetoid x
    have hrel : ratSetoid.r x (rep c) := Quotient.exact (hrep_mk c).symm
    obtain ⟨q, hq⟩ := hrel
    have hv := hrep_mem c
    have hq_mem : q ∈ Q₀ := ⟨by linarith [hx.1, hv.2], by linarith [hx.2, hv.1]⟩
    exact Set.mem_iUnion.mpr ⟨⟨q, hq_mem⟩, rep c, ⟨c, rfl⟩, by linarith⟩
  have h_bound : (⋃ q : Q₀, (fun x : ℝ => x + (q.1 : ℝ)) '' V) ⊆ Set.Icc (-1 / 2 : ℝ) 1 := by
    intro y hy
    obtain ⟨⟨q, hq₁, hq₂⟩, v, hv, rfl⟩ := Set.mem_iUnion.mp hy
    have hv' := hV_sub hv
    exact ⟨by linarith [hv'.1, hq₁], by linarith [hv'.2, hq₂]⟩
  have hV_not_meas : ¬ MeasurableSet V := by
    intro hV_meas
    have h_shift_eq : ∀ q : Q₀,
        (fun x : ℝ => x + (q.1 : ℝ)) '' V = (fun x : ℝ => x + (-(q.1 : ℝ))) ⁻¹' V := by
      intro q
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨y + -(q.1 : ℝ), hy, by ring⟩
    have h_meas_i : ∀ q : Q₀, MeasurableSet ((fun x : ℝ => x + (q.1 : ℝ)) '' V) := by
      intro q
      rw [h_shift_eq q]
      exact hV_meas.preimage (measurable_add_const _)
    have h_vol_i : ∀ q : Q₀,
        MeasureTheory.volume ((fun x : ℝ => x + (q.1 : ℝ)) '' V) = MeasureTheory.volume V := by
      intro q
      rw [h_shift_eq q]
      exact MeasureTheory.measure_preimage_add_right MeasureTheory.volume (-(q.1 : ℝ)) V
    have h_union_vol :
        MeasureTheory.volume (⋃ q : Q₀, (fun x : ℝ => x + (q.1 : ℝ)) '' V) =
          ∑' _ : Q₀, MeasureTheory.volume V := by
      rw [MeasureTheory.measure_iUnion h_disj h_meas_i]
      simp only [h_vol_i]
    by_cases h0 : MeasureTheory.volume V = 0
    · have hle : MeasureTheory.volume (Set.Icc (0 : ℝ) (1 / 2)) ≤ 0 := by
        calc MeasureTheory.volume (Set.Icc (0 : ℝ) (1 / 2))
            ≤ MeasureTheory.volume (⋃ q : Q₀, (fun x : ℝ => x + (q.1 : ℝ)) '' V) :=
              MeasureTheory.measure_mono h_cover
          _ = ∑' _ : Q₀, MeasureTheory.volume V := h_union_vol
          _ = 0 := by simp [h0]
      rw [Real.volume_Icc] at hle
      have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2 - 0) :=
        ENNReal.ofReal_pos.mpr (by norm_num)
      exact not_lt_of_ge hle hpos
    · have htop : ∑' _ : Q₀, MeasureTheory.volume V = ⊤ :=
        ENNReal.tsum_const_eq_top_of_ne_zero h0
      have hle : (⊤ : ENNReal) ≤ MeasureTheory.volume (Set.Icc (-1 / 2 : ℝ) 1) := by
        calc (⊤ : ENNReal) = ∑' _ : Q₀, MeasureTheory.volume V := htop.symm
          _ = MeasureTheory.volume (⋃ q : Q₀, (fun x : ℝ => x + (q.1 : ℝ)) '' V) :=
              h_union_vol.symm
          _ ≤ MeasureTheory.volume (Set.Icc (-1 / 2 : ℝ) 1) :=
              MeasureTheory.measure_mono h_bound
      rw [Real.volume_Icc] at hle
      exact not_lt_of_ge hle ENNReal.ofReal_lt_top
  refine ⟨Subtype.val ⁻¹' V, fun hS => hV_not_meas ?_⟩
  have himg : (Subtype.val : Q → ℝ) '' (Subtype.val ⁻¹' V) = V := by
    ext x
    constructor
    · rintro ⟨⟨y, _⟩, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hV_sub_Icc hx⟩, hx, rfl⟩
  rw [← himg]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hS

lemma part2 :
    ∃ Λ : StrongDual ℂ (StrongDual ℂ C(Set.Icc (0 : ℝ) 1, ℂ)),
      ¬ ∃ g : Set.Icc (0 : ℝ) 1 → ℂ,
        Measurable g ∧ ∀ x : Set.Icc (0 : ℝ) 1, Λ (pointEval x) = g x := by
  classical
  obtain ⟨S, hS⟩ := exists_nonmeasurable_subset_Icc
  let h : Q → ℂ := fun x => if x ∈ S then 1 else 0
  have hh : ∀ x : Q, ‖h x‖ ≤ 1 := by
    intro x
    dsimp [h]
    split_ifs <;> simp
  obtain ⟨Λ, hΛ⟩ := exists_bidual_with_pointEval h hh
  refine ⟨Λ, ?_⟩
  rintro ⟨g, hg_meas, hg_eq⟩
  apply hS
  have hpre : g ⁻¹' {1} = S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← hg_eq x, hΛ x]
    dsimp [h]
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  rw [← hpre]
  exact hg_meas (measurableSet_singleton 1)

end Part2

end OMA.P_mo_458050

theorem OMA.solution : type_of% @OMA.S_mo_458050.main :=
  ⟨OMA.P_mo_458050.part1, OMA.P_mo_458050.part2⟩
