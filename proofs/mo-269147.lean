import OMAStatements.S_mo_269147
import Mathlib
-- Credit: @pankajarm
open scoped ContDiff
open Module Set MeasureTheory FourierTransform

namespace OMA.X302w2B

open OMA.S_mo_269147

section Lin

variable {X : Type} {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (b : Basis ι ℂ (X → ℂ))

lemma sup_compl (S : Submodule ℂ (X → ℂ)) : S ⊔ Submodule.span ℂ (b '' fresh b S) = ⊤ := by
  have key : ∀ i, b i ∈ S ⊔ Submodule.span ℂ (b '' fresh b S) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
    by_cases hi : i ∈ fresh b S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have h2 : b i ∈ S ⊔ Submodule.span ℂ (b '' Iio i) := by
        simpa [fresh] using hi
      have hle : S ⊔ Submodule.span ℂ (b '' Iio i) ≤ S ⊔ Submodule.span ℂ (b '' fresh b S) := by
        refine sup_le le_sup_left ?_
        rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        exact ih j hj
      exact hle h2
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact key i

lemma inf_compl (S : Submodule ℂ (X → ℂ)) : S ⊓ Submodule.span ℂ (b '' fresh b S) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx0
  rw [Submodule.mem_inf] at hx0
  obtain ⟨hxS, hxC⟩ := hx0
  rw [Submodule.mem_bot]
  by_contra hx
  rw [b.mem_span_image] at hxC
  have hne : (b.repr x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hx (b.repr.map_eq_zero_iff.1 h)
  set i := (b.repr x).support.max' hne with hidef
  have hi : i ∈ (b.repr x).support := Finset.max'_mem _ _
  set r := b.repr x i with hrdef
  have hr : r ≠ 0 := Finsupp.mem_support_iff.1 hi
  set y := x - r • b i with hydef
  have hy : y ∈ Submodule.span ℂ (b '' Iio i) := by
    rw [b.mem_span_image]
    intro j hj
    have hj' : b.repr y j ≠ 0 := Finsupp.mem_support_iff.1 hj
    have hcomp : b.repr y j = b.repr x j - r * (if i = j then 1 else 0) := by
      simp [hydef, Finsupp.single_apply]
    show j < i
    by_contra hji
    push Not at hji
    rcases hji.lt_or_eq with h | h
    · have hxj : b.repr x j ≠ 0 := by
        intro h0
        apply hj'
        rw [hcomp, h0, if_neg (ne_of_lt h)]
        simp
      have : j ≤ i := Finset.le_max' _ j (Finsupp.mem_support_iff.2 hxj)
      exact absurd h (not_lt.2 this)
    · subst h
      apply hj'
      rw [hcomp, if_pos rfl, ← hrdef]
      simp
  have hbi : b i ∈ S ⊔ Submodule.span ℂ (b '' Iio i) := by
    have h1 : r • b i = x - y := by simp [hydef]
    have : b i = r⁻¹ • (x - y) := by rw [← h1, smul_smul, inv_mul_cancel₀ hr, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.mem_sup_left hxS) (Submodule.mem_sup_right hy))
  exact (hxC hi) hbi

lemma isCompl_fresh (S : Submodule ℂ (X → ℂ)) : IsCompl S (Submodule.span ℂ (b '' fresh b S)) :=
  ⟨disjoint_iff.2 (inf_compl b S), codisjoint_iff.2 (sup_compl b S)⟩

lemma idem_of_param {A : Set (X → ℂ)} {P : Module.End ℂ (X → ℂ)} (hP : P ∈ parameters b A) :
    ∀ x ∈ LinearMap.range P, P x = x := by
  have h : P ∘ₗ P = P := b.ext (fun i => hP.2.1 i)
  rintro _ ⟨y, rfl⟩
  exact LinearMap.congr_fun h y

lemma mul_closed_of_param {A : Set (X → ℂ)} {P : Module.End ℂ (X → ℂ)} (hP : P ∈ parameters b A) :
    ∀ u w, P (P u * P w) = P u * P w := by
  have step1 : ∀ i w, P (P (b i) * P w) = P (b i) * P w := by
    intro i w
    have : P ∘ₗ (LinearMap.mulLeft ℂ (P (b i))) ∘ₗ P = (LinearMap.mulLeft ℂ (P (b i))) ∘ₗ P :=
      b.ext (fun j => by simpa using hP.2.2.2 i j)
    simpa using LinearMap.congr_fun this w
  intro u w
  have : P ∘ₗ (LinearMap.mulRight ℂ (P w)) ∘ₗ P = (LinearMap.mulRight ℂ (P w)) ∘ₗ P :=
    b.ext (fun i => by simpa using step1 i w)
  simpa using LinearMap.congr_fun this u

lemma eq_of_param {A : Set (X → ℂ)} {P Q : Module.End ℂ (X → ℂ)} (hP : P ∈ parameters b A)
    (hQ : Q ∈ parameters b A) (h : LinearMap.range P = LinearMap.range Q) : P = Q := by
  have key : ∀ i, P (b i) = Q (b i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
    by_cases hi : i ∈ fresh b (LinearMap.range P)
    · rw [hP.2.2.1 i hi, hQ.2.2.1 i (h ▸ hi)]
    · have h2 : b i ∈ LinearMap.range P ⊔ Submodule.span ℂ (b '' Iio i) := by
        simpa [fresh] using hi
      obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 h2
      have hagree : ∀ x ∈ Submodule.span ℂ (b '' Iio i), P x = Q x := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨j, hj, rfl⟩; exact ih j hj
        · simp
        · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
        · intro c x _ hx; rw [map_smul, map_smul, hx]
      rw [← hst, map_add, map_add, hagree t ht, idem_of_param b hP s hs,
        idem_of_param b hQ s (h ▸ hs)]
  exact b.ext key

lemma classified_all (A : Set (X → ℂ)) :
    Set.BijOn (fun P : Module.End ℂ (X → ℂ) => LinearMap.range P)
      (parameters b A) (algebras A) ∧
    ∀ P ∈ parameters b A, ∀ Q ∈ parameters b A,
      LinearMap.range P ≤ LinearMap.range Q ↔ Q.comp P = P := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro P hP
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩; exact hP.1 y
    · rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
      exact ⟨P u * P w, mul_closed_of_param b hP u w⟩
  · intro P hP Q hQ h
    exact eq_of_param b hP hQ h
  · intro S hS
    set C := Submodule.span ℂ (b '' fresh b S)
    have hc := isCompl_fresh b S
    set P : Module.End ℂ (X → ℂ) := S.subtype ∘ₗ Submodule.projectionOnto S C hc with hPdef
    have hPS : ∀ v, P v ∈ S := fun v => (Submodule.projectionOnto S C hc v).2
    have hPfix : ∀ s ∈ S, P s = s := by
      intro s hs
      have h := Submodule.projectionOnto_apply_left hc ⟨s, hs⟩
      show ((Submodule.projectionOnto S C hc s : S) : X → ℂ) = s
      exact congrArg Subtype.val h
    have hrange : LinearMap.range P = S := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩; exact hPS v
      · intro s hs; exact ⟨s, hPfix s hs⟩
    refine ⟨P, ⟨fun v => hS.1 _ (hPS v), fun i => hPfix _ (hPS _), ?_, ?_⟩, hrange⟩
    · intro i hi
      rw [hrange] at hi
      have : b i ∈ C := Submodule.subset_span ⟨i, hi, rfl⟩
      have h := Submodule.projectionOnto_apply_right hc ⟨b i, this⟩
      show ((Submodule.projectionOnto S C hc (b i) : S) : X → ℂ) = 0
      rw [show b i = ((⟨b i, this⟩ : C) : X → ℂ) from rfl, h]
      rfl
    · intro i j
      exact hPfix _ (hS.2 _ (hPS _) _ (hPS _))
  · intro P hP Q hQ
    constructor
    · intro hle
      apply LinearMap.ext
      intro x
      exact idem_of_param b hQ _ (hle ⟨x, rfl⟩)
    · intro hcomp
      rintro _ ⟨x, rfl⟩
      exact ⟨P x, LinearMap.congr_fun hcomp x⟩

end Lin

end OMA.X302w2B

namespace OMA.X302w2B

open OMA.S_mo_269147 Filter Topology
open scoped RealInnerProductSpace

section Analytic

lemma infinite_range_of_ne {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] (f : Y → ℂ)
    (hf : Continuous f) (x0 x1 : Y) (h : f x0 ≠ f x1) : (range f).Infinite := by
  set g : Y → ℝ := fun y => ‖f y - f x0‖ with hg
  have hgc : Continuous g := by fun_prop
  have hpc : IsPreconnected (range g) := isPreconnected_range hgc
  have hr : 0 < g x1 := by
    simp only [hg]
    exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
  have h0 : g x0 = 0 := by simp [hg]
  have hsub : Icc 0 (g x1) ⊆ range g :=
    hpc.Icc_subset ⟨x0, h0⟩ ⟨x1, rfl⟩
  have hinf : (range g).Infinite := (Set.Icc_infinite hr).mono hsub
  have heq : range g = (fun z : ℂ => ‖z - f x0‖) '' range f := by
    rw [← Set.range_comp]; rfl
  rw [heq] at hinf
  exact Set.Infinite.of_image _ hinf

lemma freePowers_of_infinite {Y : Type} (f : Y → ℂ) (hf : (range f).Infinite) :
    freePowers f := by
  unfold freePowers
  rw [linearIndependent_iff']
  intro s g hsum i hi
  set p : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ (j + 1) with hp
  have hroot : range f ⊆ {x | Polynomial.IsRoot p x} := by
    rintro _ ⟨y, rfl⟩
    have := congrFun hsum y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [mem_setOf_eq, Polynomial.IsRoot, hp, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact this
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p (hf.mono hroot)
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff (i + 1)) hp0
  simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq', hi] using hc

lemma not_fin_of_free {Y : Type} (S : Submodule ℂ (Y → ℂ)) (hS : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    [FiniteDimensional ℂ S] (f : Y → ℂ) (hfS : f ∈ S) (hfree : freePowers f) : False := by
  have hmem : ∀ m : ℕ, f ^ (m + 1) ∈ S := by
    intro m
    induction m with
    | zero => simpa using hfS
    | succ m ih =>
      rw [pow_succ]
      exact hS _ ih _ hfS
  let v : ℕ → S := fun m => ⟨f ^ (m + 1), hmem m⟩
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp S.subtype
    exact hfree
  have := hli.finite
  exact not_finite ℕ

lemma compactDist_mul (n : ℕ) (f g : Cn n → ℂ) (hf : f ∈ compactDist n) (hg : g ∈ compactDist n) :
    f * g ∈ compactDist n := by
  obtain ⟨hfd, C1, R1, k1, hC1, hR1, hb1⟩ := hf
  obtain ⟨hgd, C2, R2, k2, hC2, hR2, hb2⟩ := hg
  refine ⟨hfd.mul hgd, C1 * C2, R1 + R2, k1 + k2, mul_pos hC1 hC2, add_nonneg hR1 hR2, ?_⟩
  intro z
  rw [Pi.mul_apply, norm_mul]
  have e : C1 * C2 * (1 + ‖z‖) ^ (k1 + k2) * Real.exp ((R1 + R2) * ‖fun i => (z i).im‖) =
      (C1 * (1 + ‖z‖) ^ k1 * Real.exp (R1 * ‖fun i => (z i).im‖)) *
      (C2 * (1 + ‖z‖) ^ k2 * Real.exp (R2 * ‖fun i => (z i).im‖)) := by
    rw [pow_add, add_mul, Real.exp_add]; ring
  rw [e]
  exact mul_le_mul (hb1 z) (hb2 z) (norm_nonneg _) (le_trans (norm_nonneg _) (hb1 z))

lemma const_mem_compactDist (n : ℕ) (a : ℂ) : (fun _ : Cn n => a) ∈ compactDist n := by
  refine ⟨differentiable_const a, ‖a‖ + 1, 0, 0, by positivity, le_refl _, ?_⟩
  intro z
  simp

lemma zero_mem_lOne (n : ℕ) : (0 : Rn n → ℂ) ∈ lOne n := by
  refine ⟨0, integrable_zero _ _ _, ?_⟩
  funext w
  simp [Real.fourier_eq]

lemma lOne_cont (n : ℕ) (F : Rn n → ℂ) (hF : F ∈ lOne n) : Continuous F := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hf

lemma lOne_small (n : ℕ) (hn : 0 < n) (F : Rn n → ℂ) (hF : F ∈ lOne n) (ε : ℝ) (hε : 0 < ε) :
    ∃ x, ‖F x‖ < ε := by
  obtain ⟨f, hf, rfl⟩ := hF
  have ht : Tendsto (𝓕 f) (cocompact (Rn n)) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact f
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℂ) hε)
  obtain ⟨x, hx⟩ := hev.exists
  exact ⟨x, by simpa using hx⟩

lemma lOne_free (n : ℕ) (hn : 0 < n) (F : Rn n → ℂ) (hF : F ∈ lOne n) (h0 : F ≠ 0) :
    freePowers F := by
  obtain ⟨x0, hx0⟩ := Function.ne_iff.1 h0
  obtain ⟨x1, hx1⟩ := lOne_small n hn F hF ‖F x0‖ (norm_pos_iff.2 hx0)
  apply freePowers_of_infinite
  apply infinite_range_of_ne F (lOne_cont n F hF) x0 x1
  intro h
  rw [h] at hx1
  exact lt_irrefl _ hx1

lemma compactDist_free (n : ℕ) (F : Cn n → ℂ) (hF : F ∈ compactDist n) (h : ∃ x y, F x ≠ F y) :
    freePowers F := by
  obtain ⟨x, y, hxy⟩ := h
  exact freePowers_of_infinite F (infinite_range_of_ne F hF.1.continuous x y hxy)

end Analytic

end OMA.X302w2B

namespace OMA.X302w2B

open OMA.S_mo_269147 Filter Topology
open scoped RealInnerProductSpace

section Inj

variable {n : ℕ}

lemma fourier_ae_zero (f : Rn n → ℂ) (hf : Integrable f) (h0 : 𝓕 f = 0) :
    f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgs
  have hG1 : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left Complex.ofReal_zero
  have hG2 : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  set G : SchwartzMap (Rn n) ℂ := hG1.toSchwartzMap hG2 with hGdef
  set ψ : SchwartzMap (Rn n) ℂ := 𝓕⁻ G with hψ
  have hFψ : 𝓕 ψ = G := fourier_fourierInv_eq G
  have hpt : ∀ x, (g x : ℂ) = 𝓕 (ψ : Rn n → ℂ) x := by
    intro x
    rw [← SchwartzMap.fourier_coe, hFψ]
    rfl
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Rn n))
    (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner ψ.integrable hf
  have e1 : ∫ x, g x • f x = ∫ ξ, (VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Rn n)) (ψ : Rn n → ℂ) ξ) • f ξ := by
    congr 1
    funext x
    rw [Complex.real_smul, hpt x]
    rfl
  rw [e1, key]
  have e2 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Rn n)).flip f x
      = 𝓕 f x := by
    intro x
    rw [Real.fourier_eq]
    simp only [VectorFourier.fourierIntegral, LinearMap.flip_apply]
    congr 1
    funext v
    first | rfl | simp [real_inner_comm]
  simp only [e2, h0, Pi.zero_apply, smul_zero, integral_zero]

lemma fourier_sub (f g : Rn n → ℂ) (hf : Integrable f) (hg : Integrable g) :
    𝓕 (f - g) = 𝓕 f - 𝓕 g := by
  funext w
  simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff w).2 hf)
    ((Real.fourierIntegral_convergent_iff w).2 hg)

lemma fourier_inj (f g : Rn n → ℂ) (hf : Integrable f) (hg : Integrable g) :
    𝓕 f = 𝓕 g ↔ f =ᵐ[volume] g := by
  constructor
  · intro h
    have h0 : 𝓕 (f - g) = 0 := by rw [fourier_sub f g hf hg, h, sub_self]
    have := fourier_ae_zero (f - g) (hf.sub hg) h0
    filter_upwards [this] with x hx
    simpa [sub_eq_zero] using hx
  · intro h
    funext x
    exact Real.fourier_congr_ae h x

end Inj

end OMA.X302w2B

theorem OMA.solution : type_of% @OMA.S_mo_269147.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_⟩
    · intro ι _ _ b
      exact OMA.X302w2B.classified_all b _
    · intro ι _ _ b
      exact OMA.X302w2B.classified_all b _
  · intro n f g hf hg
    exact ⟨OMA.X302w2B.fourier_inj f g hf hg, hf.integrable_convolution _ hg,
      funext (fun ξ => Real.fourier_mul_convolution_eq hf hg ξ)⟩
  · intro n f hf g hg
    exact OMA.X302w2B.compactDist_mul n f g hf hg
  · intro n hn S
    constructor
    · rintro ⟨hS, hfin⟩
      by_contra hne
      obtain ⟨f, hfS, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact OMA.X302w2B.not_fin_of_free S hS.2 f hfS
        (OMA.X302w2B.lOne_free n hn f (hS.1 f hfS) hf0)
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, inferInstance⟩
      · intro f hf
        rw [Submodule.mem_bot] at hf
        subst hf
        exact OMA.X302w2B.zero_mem_lOne n
      · intro f hf g _
        rw [Submodule.mem_bot] at hf ⊢
        subst hf
        exact zero_mul g
  · intro n S
    constructor
    · rintro ⟨hS, hfin⟩
      have hconst : ∀ f ∈ S, ∀ x y, f x = f y := by
        intro f hf x y
        by_contra h
        exact OMA.X302w2B.not_fin_of_free S hS.2 f hf
          (OMA.X302w2B.compactDist_free n f (hS.1 f hf) ⟨x, y, h⟩)
      have hfeq : ∀ f ∈ S, f = f 0 • (1 : OMA.S_mo_269147.Cn n → ℂ) := by
        intro f hf
        funext x
        simp [hconst f hf x 0]
      by_cases hb : S = ⊥
      · left; exact hb
      · right
        apply le_antisymm
        · intro f hf
          rw [Submodule.mem_span_singleton]
          exact ⟨f 0, (hfeq f hf).symm⟩
        · rw [Submodule.span_le, Set.singleton_subset_iff]
          obtain ⟨f, hfS, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
          obtain ⟨c, hc'⟩ : ∃ c : ℂ, f = c • (1 : OMA.S_mo_269147.Cn n → ℂ) :=
            ⟨f 0, hfeq f hfS⟩
          have hc : c ≠ 0 := by
            intro h
            apply hf0
            rw [hc', h, zero_smul]
          have h1 : (1 : OMA.S_mo_269147.Cn n → ℂ) = c⁻¹ • f := by
            rw [hc', smul_smul, inv_mul_cancel₀ hc, one_smul]
          show (1 : OMA.S_mo_269147.Cn n → ℂ) ∈ S
          rw [h1]
          exact S.smul_mem _ hfS
    · rintro (rfl | rfl)
      · refine ⟨⟨?_, ?_⟩, inferInstance⟩
        · intro f hf
          rw [Submodule.mem_bot] at hf
          subst hf
          exact OMA.X302w2B.const_mem_compactDist n 0
        · intro f hf g _
          rw [Submodule.mem_bot] at hf ⊢
          subst hf
          exact zero_mul g
      · refine ⟨⟨?_, ?_⟩, inferInstance⟩
        · intro f hf
          rw [Submodule.mem_span_singleton] at hf
          obtain ⟨a, rfl⟩ := hf
          have : a • (1 : OMA.S_mo_269147.Cn n → ℂ) = fun _ => a := by
            funext x; simp
          rw [this]
          exact OMA.X302w2B.const_mem_compactDist n a
        · intro f hf g hg
          rw [Submodule.mem_span_singleton] at hf hg ⊢
          obtain ⟨a, rfl⟩ := hf
          obtain ⟨c, rfl⟩ := hg
          exact ⟨a * c, by rw [smul_mul_smul_comm, one_mul]⟩
  · intro n hn f hf h0
    exact OMA.X302w2B.lOne_free n hn f hf h0
  · intro n f hf h
    exact OMA.X302w2B.compactDist_free n f hf h
