import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H1_R1
import Mathlib

/-!
# Compact monothetic groups

The compact monothetic case of the no-small-subgroups reduction in #121741.
The related argument in adbrw/HS_proof, HSFormal/Inputs/Lemma7.lean (c51a2d5),
assumes second countability. We work here with arbitrary compact Hausdorff groups
generated topologically by a single element.

First separate points by circle characters, averaging a rank-one operator over
the group and extracting an eigenline for the generator. A minimal closed subgroup
mapping onto a cyclic group of prime order then provides an element of p-power
order under every character. Its powers extend along the p-adic integers.
-/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace CompactCyclic


section Average
variable {A E : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Haar-average the rank-one operators on the translates of a difference vector. -/
lemma invariant_operator (μ : Measure A) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (U : A → E →ₗᵢ[ℂ] E) (hone : ∀ v, U 1 v = v)
    (hmul : ∀ a b v, U (a * b) v = U a (U b v)) (hu : ∀ v, Continuous fun a => U a v)
    {b : A} {w : E} (hb : U b w ≠ w) :
    ∃ T : E →L[ℂ] E, IsCompactOperator T ∧ T.toLinearMap.IsSymmetric ∧ T ≠ 0 ∧
      (∀ a v, T (U a v) = U a (T v)) ∧ ∀ v, U b v = v → T v = 0 := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let u := U b w - w
  have hn : u ≠ 0 := sub_ne_zero.mpr hb
  let F (x : A) := rankOne ℂ (U x u) (U x u)
  have hf : Continuous F :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℂ E).continuous.comp (hu u)).clm_comp
      ((innerSL ℂ).continuous.comp (hu u))
  have hi := hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hv (v : E) : Integrable (fun x => F x v) μ :=
    (hf.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  let T := ∫ x, F x ∂μ
  have ht (v : E) : T v = ∫ x, F x v ∂μ := ContinuousLinearMap.integral_apply hi v
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · let K := (compactOperator (RingHom.id ℂ) E E).restrictScalars ℝ
    have hK : IsClosed (K : Set (E →L[ℂ] E)) :=
      isClosed_setOfPred_isCompactOperator (σ₁₂ := RingHom.id ℂ)
    refine K.convex.integral_mem hK (.of_forall fun x => ?_) hi
    change IsCompactOperator (rankOne ℂ (U x u) (U x u))
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (U x u))).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (U x u))
  · intro v w'
    change ⟪T v, w'⟫_ℂ = ⟪v, T w'⟫_ℂ
    rw [ht, ht, ← inner_conj_symm, ← integral_inner (hv v), ← integral_inner (hv w'),
      ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp [F, inner_smul_right, mul_comm]
  · intro h
    let f (x : A) := ‖⟪u, U x u⟫_ℂ‖ ^ 2
    have hf' : Continuous f := (continuous_const.inner (hu u)).norm.pow 2
    have h1 : f 1 ≠ 0 := by simp [f, hone, hn]
    have hpos : 0 < ∫ x, f x ∂μ :=
      hf'.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
        (fun x => sq_nonneg _) h1
    have he : ⟪u, T u⟫_ℂ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
      rw [ht, ← integral_inner (hv u), ← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F, rankOne_apply, inner_smul_right, f, Complex.sq_norm]
      rw [← Complex.mul_conj, inner_conj_symm, mul_comm]
    simp [h] at he
    exact hpos.ne (Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact he))
  · intro a v
    rw [ht, ht]
    refine Eq.trans ?_ ((U a).toContinuousLinearMap.integral_comp_comm (hv v))
    rw [← integral_mul_left_eq_self (fun x => F x (U a v)) a]
    apply integral_congr_ae
    filter_upwards with x
    simp [F, hmul, LinearIsometry.inner_map_map]
  · intro v hv'
    rw [ht]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have he : ⟪U x u, v⟫_ℂ = 0 := by
      rw [show U x u = U b (U x w) - U x w by
        simp only [u, map_sub, ← hmul, mul_comm x b], inner_sub_left,
        sub_eq_zero]
      calc
        _ = ⟪U b (U x w), U b v⟫_ℂ := by rw [hv']
        _ = _ := (U b).inner_map_map _ _
    simp [F, he]

end Average

section Line
variable {A E : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [IsTopologicalGroup A] [CompactSpace A] [CompleteSpace E] in
lemma char_of_line (g : A) (hg : Dense (Subgroup.zpowers g : Set A))
    (U : A → E →ₗᵢ[ℂ] E) (hone : ∀ v, U 1 v = v)
    (hmul : ∀ a b v, U (a * b) v = U a (U b v)) (hu : ∀ v, Continuous fun a => U a v)
    {b : A} {v : E} (hv : v ≠ 0) (hb : U b v ≠ v) (h : ∃ c : ℂ, U g v = c • v) :
    ∃ χ : A →ₜ* Circle, χ b ≠ 1 := by
  let K : Subgroup A := {
    carrier := {x | ∃ c : ℂ, U x v = c • v}
    one_mem' := ⟨1, (hone v).trans (one_smul ℂ v).symm⟩
    mul_mem' := by
      rintro x y ⟨c,hc⟩ ⟨d, hd⟩
      exact ⟨d*c, by rw [hmul, hd, map_smul, hc, smul_smul]⟩
    inv_mem' := by
      rintro x ⟨c,hc⟩
      have hc0 : c ≠ 0 := fun he => hv ((U x).injective (by rw [hc, he, zero_smul, map_zero]))
      have h' : c • U x⁻¹ v = v := by rw [← map_smul, ← hc, ← hmul, inv_mul_cancel, hone]
      exact ⟨c⁻¹, (eq_inv_smul_iff₀ hc0).mpr h'⟩ }
  let f (x : A) : ℂ := ⟪v, U x v⟫_ℂ / ⟪v, v⟫_ℂ
  have h0 : ⟪v, v⟫_ℂ ≠ 0 := by simpa using hv
  have hf : Continuous f := (continuous_const.inner (hu v)).div_const _
  have ef : (fun x => U x v) = (fun x => f x • v) := by
    refine Continuous.ext_on hg (hu v) (hf.smul continuous_const) ?_
    intro x hx
    obtain ⟨c,hc⟩ := (Subgroup.zpowers_le.mpr (show g ∈ K from h)) hx
    change U x v = f x • v
    unfold f
    rw [hc, inner_smul_right, mul_div_cancel_right₀ _ h0]
  have eq (x : A) : U x v = f x • v := congrFun ef x
  have hf1 (x : A) : ‖f x‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [one_mul, ← norm_smul, ← eq, LinearIsometry.norm_map]
  let χ : A →ₜ* Circle := {
    toFun := fun x => ⟨f x, by change f x ∈ Metric.sphere 0 1; simpa using hf1 x⟩
    map_one' := by
      apply Subtype.ext
      change f 1 = (1 : ℂ)
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← eq, hone, one_smul]
    map_mul' := by
      intro x y
      apply Subtype.ext
      change f (x * y) = f x * f y
      apply smul_left_injective ℂ hv
      dsimp only
      rw [← eq, hmul, eq y, map_smul, eq x, smul_smul, mul_comm]
    continuous_toFun := hf.subtype_mk (fun x => by change f x ∈ Metric.sphere 0 1; simpa using hf1 x) }
  refine ⟨χ, fun hc => hb ?_⟩
  have e : f b = 1 := congrArg (fun z : Circle => (z : ℂ)) hc
  rw [eq, e, one_smul]


lemma separates [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (g : A) (hg : Dense (Subgroup.zpowers g : Set A))
    (U : A → E →ₗᵢ[ℂ] E) (hone : ∀ v, U 1 v = v)
    (hmul : ∀ a b v, U (a * b) v = U a (U b v)) (hu : ∀ v, Continuous fun a => U a v)
    {b : A} {w : E} (hb : U b w ≠ w) :
    ∃ χ : A →ₜ* Circle, χ b ≠ 1 := by
  obtain ⟨T, hT, hs, hn, hcomm, hker⟩ := invariant_operator μ U hone hmul hu hb
  have ht := (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT hs).not.mpr hn
  push Not at ht
  obtain ⟨t, ht, ht0⟩ := ht
  let S := Module.End.eigenspace T.toLinearMap t
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr ht
  have : FiniteDimensional ℂ S := ContinuousLinearMap.finite_dimensional_eigenspace hT t ht0
  have hres (v : E) (hv : v ∈ S) : U g v ∈ S := by
    have he : T v = t • v := Module.End.mem_eigenspace_iff.mp hv
    apply Module.End.mem_eigenspace_iff.mpr
    change T (U g v) = _
    rw [hcomm, he, map_smul]
  let L : Module.End ℂ S := (U g).toLinearMap.restrict hres
  obtain ⟨c,hc⟩ := L.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv' : (v : E) ≠ 0 := by
    intro h
    exact hv.2 (Subtype.ext h)
  have hb' : U b v ≠ v := by
    intro h
    have he : T v = t • (v : E) := Module.End.mem_eigenspace_iff.mp v.property
    exact smul_ne_zero ht0 hv' (he.symm.trans (hker v h))
  exact char_of_line g hg U hone hmul hu hv' hb'
    ⟨c, congrArg (fun z : S => (z : E)) hv.apply_eq_smul⟩

end Line


section Character
variable {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [CompactSpace A]

lemma circle_separation (g : A) (hg : Dense (Subgroup.zpowers g : Set A))
    (b : A) (hb : b ≠ 1) : ∃ χ : A →ₜ* Circle, χ b ≠ 1 := by
  let _ := borel A
  have : BorelSpace A := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let U (x : A) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (x * ·)
    (measurePreserving_mul_left μ x)
  have hone (v : Lp ℂ 2 μ) : U 1 v = v := by
    change Lp.compMeasurePreserving (1 * ·) (measurePreserving_mul_left μ 1) v = v
    simpa only [one_mul] using! Lp.compMeasurePreserving_id_apply v
  have hmul (x y : A) (v : Lp ℂ 2 μ) : U (x*y) v = U x (U y v) := by
    change Lp.compMeasurePreserving (x * y * ·) (measurePreserving_mul_left μ (x*y)) v =
      Lp.compMeasurePreserving (x * ·) (measurePreserving_mul_left μ x)
        (Lp.compMeasurePreserving (y * ·) (measurePreserving_mul_left μ y) v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    congr 2
    funext z
    simp [mul_comm x y, ← mul_assoc]
  have hu (v : Lp ℂ 2 μ) : Continuous fun x => U x v := by
    let M : C(A × A, A) := ⟨fun z => z.1 * z.2, continuous_fst.mul continuous_snd⟩
    exact (continuous_const (y := v)).compMeasurePreservingLp M.curry.continuous
      (fun x => measurePreserving_mul_left μ x) (by norm_num)
  obtain ⟨f, hf, hf', _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := A) (x := b)) (isClosed_singleton (x := (1:A)))
    (Set.disjoint_singleton.mpr hb)
  let w : C(A, ℂ) := ⟨fun y => (f y : ℂ), by fun_prop⟩
  refine separates μ g hg U hone hmul hu (b := b) (w := ContinuousMap.toLp 2 μ ℂ w) ?_
  intro he
  let z : C(A, ℂ) := ⟨fun y => w (b*y), by fun_prop⟩
  have hz : z = w := by
    apply ContinuousMap.toLp_injective (𝕜 := ℂ) (p := 2) μ
    rw [← he]
    apply Lp.ext
    refine (ContinuousMap.coeFn_toLp μ z).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ (measurePreserving_mul_left μ b)).symm
    exact ((measurePreserving_mul_left μ b).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp μ w)).symm
  have h0 : f b = 0 := hf (Set.mem_singleton _)
  have h1 : f 1 = 1 := hf' (Set.mem_singleton _)
  have h := congrArg (fun y : C(A, ℂ) => y 1) hz
  simp [z, w, h0, h1] at h

end Character

variable {A : Type} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [CompactSpace A]


omit [IsTopologicalGroup A] [T2Space A] in
lemma lift_from_infinite_order (K : Subgroup A) (hk : IsClosed (K : Set A))
    (χ : A →ₜ* Circle) {x : A} (hx : x ∈ K) (hi : orderOf (χ x) = 0) (z : Circle) :
    ∃ y ∈ K, χ y = z := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨a, ha⟩ := e.surjective (χ x)
  have hpow (m : ℤ) : e (m • a) = χ (x ^ m) := by
    rw [map_zpow, ← ha]
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul]
  have had : addOrderOf a = 0 := by
    have hh : χ x ^ addOrderOf a = 1 := by
      rw [← ha]
      simp [e, AddCircle.homeomorphCircle_apply, ← AddCircle.toCircle_nsmul,
        addOrderOf_nsmul_eq_zero]
    simpa [hi] using orderOf_dvd_of_pow_eq_one hh
  have hd := AddCircle.denseRange_zsmul_iff.mpr had
  have hf : DenseRange (fun m : ℤ => e (m • a)) :=
    e.surjective.denseRange.comp hd e.continuous
  have hset : IsClosed (χ '' (K : Set A)) := (hk.isCompact.image χ.continuous).isClosed
  have sub : Set.range (fun m : ℤ => e (m • a)) ⊆ χ '' (K : Set A) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨x ^ m, K.zpow_mem hx m, (hpow m).symm⟩
  exact closure_minimal sub hset (hf z)

omit [IsTopologicalGroup A] [T2Space A] in
lemma prime_image (χ : A →ₜ* Circle) {b : A} (hb : χ b ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ∃ x : A, orderOf (χ x) = p := by
  by_cases hi : orderOf (χ b) = 0
  · obtain ⟨x,_,hx⟩ := lift_from_infinite_order ⊤ (by simp) χ
      (Subgroup.mem_top b) hi (-1)
    refine ⟨2, Nat.prime_two, x, ?_⟩
    rw [hx]
    exact orderOf_eq_prime (by simp [sq]) (by
      intro h
      have h' := congrArg (fun z : Circle => (z : ℂ)) h
      norm_num at h')
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hb)
    exact ⟨p, hp, b ^ (orderOf (χ b) / p), by rw [map_pow, orderOf_pow_orderOf_div hi hpd]⟩

lemma zorn_lower {α : Type} [Preorder α] (S : Set α)
    (h : ∀ c ⊆ S, IsChain (· ≥ ·) c → ∃ m ∈ S, ∀ t ∈ c, m ≤ t) :
    ∃ m, Minimal (· ∈ S) m :=
  @zorn_le₀ αᵒᵈ _ S h

omit [IsTopologicalGroup A] [T2Space A] in
lemma minimal_lift (χ : A →ₜ* Circle) (b : A) :
    ∃ K : Subgroup A, IsClosed (K : Set A) ∧ (∃ x ∈ K, χ x = χ b) ∧
      ∀ L : Subgroup A, IsClosed (L : Set A) → (∃ y ∈ L, χ y = χ b) → L ≤ K → K ≤ L := by
  let S : Set (Subgroup A) := {K | IsClosed (K : Set A) ∧ ∃ x ∈ K, χ x = χ b}
  suffices ∃ K, Minimal (· ∈ S) K by
    obtain ⟨K, ⟨hc,hb⟩, hmin⟩ := this
    exact ⟨K,hc,hb,fun L hL hy hle => hmin ⟨hL,hy⟩ hle⟩
  refine zorn_lower S ?_
  intro c hc hchain
  by_cases hne : c.Nonempty
  · have : Nonempty c := hne.to_subtype
    let U (K : c) : Set A := {x | x ∈ K.val ∧ χ x = χ b}
    have hcls (K : c) : IsClosed (U K) :=
      (hc K.property).1.inter (isClosed_eq χ.continuous continuous_const)
    have hdir : Directed (· ⊇ ·) U := by
      intro K L
      obtain ⟨M, hm, hk, hl⟩ := hchain.directedOn K.val K.property L.val L.property
      exact ⟨⟨M, hm⟩, fun x hx => ⟨hk hx.1,hx.2⟩, fun x hx => ⟨hl hx.1,hx.2⟩⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      U hdir (fun K => (hc K.property).2) (fun K => (hcls K).isCompact) hcls
    refine ⟨sInf (α := Subgroup A) c, ⟨?_, x, ?_, ?_⟩, ?_⟩
    · rw [Subgroup.coe_sInf]
      exact isClosed_iInter fun L => isClosed_iInter fun hl => (hc hl).1
    · exact Subgroup.mem_sInf.mpr (fun L hl => (mem_iInter.mp hx ⟨L,hl⟩).1)
    · exact (mem_iInter.mp hx (Classical.choice this)).2
    · exact fun L hl => sInf_le (α := Subgroup A) hl
  · exact ⟨⊤, ⟨by simp, b, Subgroup.mem_top _, rfl⟩,
      fun L hl => False.elim (hne ⟨L,hl⟩)⟩



omit [IsTopologicalGroup A] [T2Space A] in
lemma primary_generator (χ : A →ₜ* Circle) {b : A} {p : ℕ} (hp : p.Prime)
    (ho : orderOf (χ b) = p) :
    ∃ x : A, x ≠ 1 ∧ ∀ ψ : A →ₜ* Circle, ∃ k : ℕ, ψ x ^ (p ^ k) = 1 := by
  obtain ⟨K, hK, ⟨x, hx, hχ⟩, hmin⟩ := minimal_lift χ b
  have hχ' : orderOf (χ x) = p := by rw [hχ, ho]
  refine ⟨x, fun he => ?_, ?_⟩
  · rw [he, map_one, orderOf_one] at hχ'
    exact hp.ne_one hχ'.symm
  have force (ψ : A →ₜ* Circle) (y : A) (hy : y ∈ K)
      (hχy : χ y = χ b) (hψ : ψ y = 1) : ψ x = 1 := by
    have hle : K ≤ K ⊓ ψ.toMonoidHom.ker :=
      hmin _ (hK.inter (isClosed_eq ψ.continuous continuous_const))
        ⟨y, ⟨hy,hψ⟩, hχy⟩ inf_le_left
    exact (hle hx).2
  have fin (ψ : A →ₜ* Circle) : orderOf (ψ x) ≠ 0 := by
    intro hi
    let L := K ⊓ χ.toMonoidHom.ker
    have hl : IsClosed (L : Set A) := hK.inter (isClosed_eq χ.continuous continuous_const)
    have hx' : x^p ∈ L :=
      ⟨K.pow_mem hx _, show χ (x^p) = 1 by rw [map_pow, ← hχ', pow_orderOf_eq_one]⟩
    have hi' : orderOf (ψ (x^p)) = 0 := by rw [map_pow, orderOf_pow' (ψ x) hp.ne_zero, hi, Nat.zero_div]
    obtain ⟨y,hy,he⟩ := lift_from_infinite_order L hl ψ hx' hi' (ψ x)
    have hχy : χ y = 1 := hy.2
    have he' := force ψ (x / y) (K.div_mem hx hy.1)
      (by rw [map_div, hχy, div_one, hχ]) (by rw [map_div, he, div_self'])
    simp [he'] at hi
  have step (ψ : A →ₜ* Circle) (hψ : ψ x ≠ 1) : p ∣ orderOf (ψ x) := by
    by_contra h
    have hu := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr h).symm
    apply hψ
    apply force ψ (x ^ (orderOf (ψ x)) ^ p.totient) (K.pow_mem hx _)
    · rw [map_pow, ← hχ]
      exact (pow_eq_pow_iff_modEq.mpr (hχ'.symm ▸ hu)).trans (pow_one _)
    · rw [map_pow]
      apply orderOf_dvd_iff_pow_eq_one.mp
      exact dvd_pow_self _ (Nat.totient_pos.mpr hp.pos).ne'
  intro ψ
  suffices ∀ m : ℕ, ∀ ρ : A →ₜ* Circle, orderOf (ρ x) = m →
      ∃ k : ℕ, ρ x ^ (p ^ k) = 1 from this _ ψ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro ρ he
    by_cases hρ : ρ x = 1
    · exact ⟨0, by simp [hρ]⟩
    have ep (n : ℕ) : (ρ ^ n) x = ρ x ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, pow_succ]; change (ρ ^ n) x * ρ x = _; rw [ih]
    have hlt : orderOf ((ρ ^ p) x) < m := by
      rw [ep, orderOf_pow_of_dvd hp.ne_zero (step ρ hρ), he]
      exact Nat.div_lt_self (Nat.pos_of_ne_zero (he ▸ fin ρ)) hp.one_lt
    obtain ⟨k,hk⟩ := ih _ hlt _ rfl
    exact ⟨k+1, by rw [pow_succ', pow_mul, ← ep]; exact hk⟩


lemma padic_character {p : ℕ} [hp : Fact p.Prime] {x : Circle} {k : ℕ}
    (h : x ^ (p ^ k) = 1) :
    ∃ F : C(ℤ_[p], Circle), ∀ n : ℕ, F n = x ^ n := by
  let f (a : ℤ_[p]) := x ^ (a.toZModPow k).val
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro a
    have hp' : 0 < p := hp.out.pos
    have hev : ∀ᶠ b in 𝓝 a, f b = f a := by
      filter_upwards [Metric.ball_mem_nhds a (show 0 < (p : ℝ) ^ (-k : ℤ) by positivity)]
        with b hb
      have ht := (Metric.mem_ball.mp hb).le
      rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
        RingHom.mem_ker, map_sub, sub_eq_zero] at ht
      simp [f, ht]
    exact tendsto_const_nhds.congr' (hev.mono (fun _ h' => h'.symm))
  refine ⟨⟨f, hf⟩, fun n => ?_⟩
  change x ^ (PadicInt.toZModPow k (n : ℤ_[p])).val = x ^ n
  rw [map_natCast, ZMod.val_natCast]
  exact pow_eq_pow_iff_modEq.mpr
    ((Nat.mod_modEq n (p ^ k)).of_dvd (orderOf_dvd_of_pow_eq_one h))

omit [IsTopologicalGroup A] [T2Space A] in
lemma extend_powers {p : ℕ} [Fact p.Prime] (x : A)
    (hs : ∀ b : A, b ≠ 1 → ∃ χ : A →ₜ* Circle, χ b ≠ 1)
    (h : ∀ ψ : A →ₜ* Circle, ∃ k : ℕ, ψ x ^ (p ^ k) = 1) :
    ∃ f : ℤ_[p] → A, Continuous f ∧ ∀ n : ℕ, f n = x ^ n := by
  classical
  let e (y : A) (χ : A →ₜ* Circle) := χ y
  have he : Continuous e := continuous_pi fun χ => χ.continuous
  have hi : Function.Injective e := by
    intro y z hyz
    by_contra hne
    obtain ⟨χ, hc⟩ := hs (y/z) (div_ne_one.mpr hne)
    exact hc (by rw [map_div, div_eq_one]; exact congrFun hyz χ)
  have hh := he.isClosedEmbedding hi
  have hF (χ : A →ₜ* Circle) : ∃ F : C(ℤ_[p], Circle), ∀ n : ℕ, F n = χ x ^ n := by
    obtain ⟨k,hk⟩ := h χ
    exact padic_character hk
  choose F hF' using hF
  let G (a : ℤ_[p]) (χ : A →ₜ* Circle) := F χ a
  have hg : Continuous G := continuous_pi fun χ => (F χ).continuous
  have hgn (n : ℕ) : e (x^n) = G n := by
    funext χ
    exact (map_pow χ x n).trans (hF' χ n).symm
  have hr (a : ℤ_[p]) : G a ∈ Set.range e :=
    PadicInt.denseRange_natCast.induction_on (p := fun a => G a ∈ Set.range e) a
      (hh.isClosed_range.preimage hg) (fun n => ⟨x^n, hgn n⟩)
  choose f hf using hr
  refine ⟨f, hh.isInducing.continuous_iff.mpr ?_, fun n => hi ((hf n).trans (hgn n).symm)⟩
  exact (show e ∘ f = G from funext hf).symm ▸ hg


omit [CompactSpace A] in
lemma injective_extension {x : A}
    (hx : ∀ n : ℕ, 0 < n → x^n ≠ 1) {p : ℕ} [hp : Fact p.Prime] (f : ℤ_[p] → A)
    (hf : Continuous f) (hn : ∀ n : ℕ, f n = x^n) :
    (∀ a b, f (a+b) = f a * f b) ∧ Function.Injective f := by
  have hadd : ∀ a b, f (a+b) = f a * f b := by
    refine PadicInt.denseRange_natCast.induction_on₂
      (p := fun a b => f (a+b) = f a * f b) ?_ ?_
    · exact isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
        ((hf.comp continuous_fst).mul (hf.comp continuous_snd))
    · intro a b
      rw [← Nat.cast_add, hn, hn, hn, pow_add]
  refine ⟨hadd, fun a b hab => ?_⟩
  have h0 : f 0 = 1 := by simpa using hn 0
  have hd : f (a-b) = 1 := by
    refine mul_right_cancel (show f (a-b) * f b = 1 * f b from ?_)
    rw [← hadd, sub_add_cancel, hab, one_mul]
  by_contra hne
  have hw := sub_ne_zero.mpr hne
  have hz (z : ℤ_[p]) : f (z * (a-b)) = 1 := by
    refine PadicInt.denseRange_natCast.induction_on (p := fun z => f (z * (a-b)) = 1) z
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, hd, one_mul]
  have ht := hz (↑(PadicInt.unitCoeff hw)⁻¹)
  have he : (↑(PadicInt.unitCoeff hw)⁻¹ : ℤ_[p]) * (a-b) =
      ((p ^ (a-b).valuation : ℕ) : ℤ_[p]) := by
    calc
      _ = (↑(PadicInt.unitCoeff hw)⁻¹ : ℤ_[p]) *
          ((PadicInt.unitCoeff hw : ℤ_[p]) * (p : ℤ_[p]) ^ (a-b).valuation) :=
        congrArg ((↑(PadicInt.unitCoeff hw)⁻¹ : ℤ_[p]) * ·) (PadicInt.unitCoeff_spec hw)
      _ = _ := by rw [← mul_assoc]; simp
  rw [he, hn] at ht
  exact hx _ (pow_pos hp.out.pos _) ht



end CompactCyclic

theorem OMA.solution :
    OMA.R_Hilbert5_hilbert_smith_conjecture_variants_dimension_three_R1_H1_R1.H2 := by
  intro A _ _ _ _ _ g hg horder
  have hd : DenseRange (fun n : ℤ => g ^ n) := by
    simpa only [DenseRange, ← Subgroup.coe_zpowers] using hg
  have hc : ∀ a b : A, a * b = b * a :=
    hd.induction_on₂ (p := fun a b => a * b = b * a)
      (isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst))
      (fun i j => ((Commute.refl g).zpow_zpow i j).eq)
  let _ : CommGroup A := { ‹Group A› with mul_comm := hc }
  by_cases hfin : ∃ F : Subgroup A, F ≠ ⊥ ∧ Finite F
  · exact Or.inl hfin
  have hg' : g ≠ 1 := by intro h; simp [h] at horder
  have hs := CompactCyclic.circle_separation g hg
  obtain ⟨χ, hχ⟩ := hs g hg'
  obtain ⟨p, hp, b, hb⟩ := CompactCyclic.prime_image χ hχ
  obtain ⟨x, hx, h⟩ := CompactCyclic.primary_generator χ hp hb
  have hx' (n : ℕ) (hn : 0 < n) : x ^ n ≠ 1 := by
    intro he
    have ho : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, he⟩
    exact hfin ⟨Subgroup.zpowers x, Subgroup.zpowers_ne_bot.mpr hx, ho.finite_zpowers.to_subtype⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f, hf, hn⟩ := CompactCyclic.extend_powers x hs h
  obtain ⟨hadd, hi⟩ := CompactCyclic.injective_extension hx' f hf hn
  exact Or.inr ⟨p, this, f, hadd, hf, hi⟩

end
