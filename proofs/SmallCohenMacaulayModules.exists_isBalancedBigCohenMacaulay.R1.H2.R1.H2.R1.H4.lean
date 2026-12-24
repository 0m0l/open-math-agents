import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.BartijnStrooker)
-- Credit: @Oceanswave

/-!
# Bartijn-Strooker Balancing Theorem (Stage 3)

Given a commutative Noetherian local ring `(B, m)`, a `B`-algebra `C`, and a system of parameters
`x : List B` that is regular on `C`, we prove that the `m`-adic completion
`W := AdicCompletion (IsLocalRing.maximalIdeal B) C` is a balanced big Cohen-Macaulay `B`-module.
-/

namespace BartijnStrookerProof

universe u v

open IsLocalRing RingTheory.Sequence Module Submodule Pointwise

/- ### Auxiliary lemmas on ideals, span rank, regular sequences, and systems of parameters -/

section AuxHelpers

private lemma ofList_ofFn {R : Type*} [Semiring R] {n : ℕ} (f : Fin n → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) :=
  congrArg Ideal.span (Set.ext fun _ ↦ by simp [List.mem_ofFn])

private lemma spanFinrank_span_list_le_length {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (l : List M) :
    (Submodule.span R {x | x ∈ l}).spanFinrank ≤ l.length := by
  classical
  rw [← List.coe_toFinset]
  exact (Submodule.spanFinrank_span_le_ncard_of_finite l.toFinset.finite_toSet).trans
    ((Set.ncard_coe_finset _).trans_le l.toFinset_card_le)

private lemma isSMulRegular_quotSMulTop_iff {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {a b : R} :
    IsSMulRegular (QuotSMulTop a M) b ↔
      ∀ m c : M, a • c = b • m → m ∈ a • (⊤ : Submodule R M) :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ b).trans <| forall_congr' fun m ↦ by
    simp [Submodule.mem_smul_pointwise_iff_exists (b • m)]

private lemma isSMulRegular_quotSMulTop_pow {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n j : ℕ) :
    IsSMulRegular (QuotSMulTop (a ^ n) M) (b ^ j) := by
  obtain ⟨ha, hb⟩ := (isWeaklyRegular_cons_iff M a [b]).1 h
  rw [isWeaklyRegular_singleton_iff] at hb
  refine isSMulRegular_iff_right_eq_zero_of_smul.2 fun q hq ↦ ?_
  induction q using Submodule.Quotient.induction_on with | H x => ?_
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
  rw [Submodule.Quotient.mk_eq_zero]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hq
    have hxa : x ∈ a • (⊤ : Submodule R M) := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ((hb.pow j).right_eq_zero_of_smul ?_)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, ← hy, pow_succ',
        mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ a ⊤ trivial
    obtain ⟨x', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxa
    have hx' : b ^ j • x' = a ^ n • y := ha <| by
      simp only [smul_comm a (b ^ j), ← mul_smul, ← pow_succ', hy]
    obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
      (ih x' (hx' ▸ Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial))
    rw [smul_smul, ← pow_succ']
    exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial

private lemma isSMulRegular_quotSMulTop_pow_swap {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {a b : R}
    (h : IsWeaklyRegular M [a, b]) (n j : ℕ) :
    IsSMulRegular (QuotSMulTop (b ^ n) M) (a ^ j) := by
  have ha : IsSMulRegular M (a ^ j) := ((isWeaklyRegular_cons_iff M a [b]).1 h).1.pow j
  refine isSMulRegular_quotSMulTop_iff.2 fun m c hc ↦ ?_
  obtain ⟨d, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1
    (isSMulRegular_quotSMulTop_iff.1 (isSMulRegular_quotSMulTop_pow h j n) c m hc.symm)
  obtain rfl : b ^ n • d = m := ha <| by simp only [← hc, smul_comm (a ^ j)]
  exact Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial

private lemma isRegular_append_iff {R : Type u} [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (rs₁ rs₂ : List R) :
    IsRegular M (rs₁ ++ rs₂) ↔
      IsRegular M rs₁ ∧
        IsRegular (M ⧸ (Ideal.ofList rs₁ • ⊤ : Submodule R M)) rs₂ := by
  induction rs₁ generalizing M with
  | nil =>
    let e : (M ⧸ (Ideal.ofList ([] : List R) • ⊤ : Submodule R M)) ≃ₗ[R] M :=
      Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])
    rw [List.nil_append, e.isRegular_congr rs₂]
    exact ⟨fun h ↦ ⟨have := h.nontrivial; IsRegular.nil R M, h⟩, fun h ↦ h.2⟩
  | cons r rs₁ ih =>
    let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs₁
    rw [List.cons_append, isRegular_cons_iff,
      isRegular_cons_iff, ih, ← and_assoc, ← e.isRegular_congr rs₂]

private lemma ofList_le_maximalIdeal {R : Type u} [CommRing R] [IsLocalRing R] {rs : List R}
    (hrs : IsSystemOfParameters R rs) : Ideal.ofList rs ≤ maximalIdeal R :=
  Ideal.le_radical.trans_eq hrs.radical_eq

private lemma isSystemOfParameters_perm {R : Type u} [CommRing R] [IsLocalRing R]
    {rs₁ rs₂ : List R} (h : rs₁.Perm rs₂) :
    IsSystemOfParameters R rs₁ ↔ IsSystemOfParameters R rs₂ := by
  have hspan : Ideal.ofList rs₁ = Ideal.ofList rs₂ :=
    congrArg Ideal.span (Set.ext fun _ ↦ h.mem_iff)
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨h.length_eq ▸ hl, hspan ▸ hr⟩,
    fun ⟨hl, hr⟩ ↦ ⟨h.length_eq.symm ▸ hl, hspan.symm ▸ hr⟩⟩

private lemma maximalIdeal_mem_minimalPrimes_of_radical_eq {R : Type u} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hrad : I.radical = maximalIdeal R) :
    maximalIdeal R ∈ I.minimalPrimes :=
  ⟨⟨inferInstance, Ideal.le_radical.trans_eq hrad⟩,
    fun _ hq _ ↦ hrad ▸ hq.1.isRadical.radical_le_iff.mpr hq.2⟩

private lemma ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {rs : List R}
    (hrad : (Ideal.ofList rs).radical = maximalIdeal R) :
    ringKrullDim R ≤ rs.length := by
  have hmin := maximalIdeal_mem_minimalPrimes_of_radical_eq hrad
  have hht := (Ideal.ofList rs).height_le_spanRank_toENat_of_mem_minimalPrimes (maximalIdeal R) hmin
  have hfg : (Ideal.ofList rs).spanRank.toENat = (Ideal.ofList rs).spanFinrank := by
    rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr (IsNoetherian.noetherian _), map_natCast]
  have hbound : (maximalIdeal R).height ≤ rs.length :=
    (hht.trans_eq hfg).trans
      (Nat.cast_le.mpr (spanFinrank_span_list_le_length rs))
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hbound

private lemma isSystemOfParameters_iff_radical_and_length_le {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (rs : List R) :
    IsSystemOfParameters R rs ↔
      (Ideal.ofList rs).radical = maximalIdeal R ∧ (rs.length : WithBot ℕ∞) ≤ ringKrullDim R :=
  ⟨fun hrs ↦ ⟨hrs.radical_eq, hrs.length_eq.le⟩,
    fun ⟨hrad, hle⟩ ↦
      ⟨le_antisymm hle (ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hrad), hrad⟩⟩

private lemma exists_isSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ rs : List R, IsSystemOfParameters R rs := by
  obtain ⟨s, hmin, hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  refine ⟨s.toList, ?_, ?_⟩
  · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl
  · have hspan : Ideal.ofList s.toList = Ideal.span (s : Set R) :=
      congrArg Ideal.span (Set.ext fun _ ↦ Finset.mem_toList)
    rw [hspan]
    refine le_antisymm
      ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr hmin.1.2) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun J ⟨hIJ, hJp⟩ ↦ hmin.2 ⟨hJp, hIJ⟩ (le_maximalIdeal hJp.ne_top)

private lemma map_quotientMk_of_cons {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {r : R} {xs : List R} [IsLocalRing (R ⧸ Ideal.span {r})]
    (h : IsSystemOfParameters R (r :: xs)) :
    IsSystemOfParameters (R ⧸ Ideal.span {r})
      (xs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  let π := Ideal.Quotient.mk (Ideal.span {r})
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (R ⧸ Ideal.span {r}) := isNoetherianRing_of_surjective R _ π hsurj
  have hmap_cons : ∀ zs : List R, Ideal.map π (Ideal.ofList (r :: zs)) = Ideal.ofList (zs.map π) :=
    fun zs ↦ by
      have hspan_zero : Ideal.map π (Ideal.span {r}) = ⊥ := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self r), Ideal.span_singleton_zero]
      rw [Ideal.ofList_cons, Ideal.map_sup, hspan_zero, bot_sup_eq, Ideal.map_ofList]
  have hrad : (Ideal.ofList (xs.map π)).radical =
      IsLocalRing.maximalIdeal (R ⧸ Ideal.span {r}) := by
    have hker : RingHom.ker π ≤ Ideal.ofList (r :: xs) := by
      rw [Ideal.mk_ker, Ideal.ofList_cons]
      exact le_sup_left
    rw [← hmap_cons xs, ← Ideal.map_radical_of_surjective hsurj hker,
      h.radical_eq, IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
  rw [isSystemOfParameters_iff_radical_and_length_le]
  refine ⟨hrad, ?_⟩
  obtain ⟨ys, hys⟩ := exists_isSystemOfParameters (R ⧸ Ideal.span {r})
  let zs : List R := ys.map (Function.surjInv hsurj)
  have hzs_map : zs.map π = ys := by
    simp [zs, List.map_map, Function.comp_def, Function.surjInv_eq hsurj]
  have hzs_rad : (Ideal.ofList (r :: zs)).radical = IsLocalRing.maximalIdeal R := by
    have hloc : IsLocalHom π := IsLocalHom.of_surjective π hsurj
    refine le_antisymm ?_ ?_
    · rw [(IsLocalRing.maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff]
      intro a ha
      have hπa : π a ∈ IsLocalRing.maximalIdeal (R ⧸ Ideal.span {r}) := by
        rw [← hys.radical_eq, ← hzs_map, ← hmap_cons zs]
        exact Ideal.le_radical (Ideal.mem_map_of_mem π ha)
      rwa [← IsLocalRing.maximalIdeal_comap π]
    · intro m hm
      have hπm : π m ∈ (Ideal.map π (Ideal.ofList (r :: zs))).radical := by
        rw [hmap_cons zs, hzs_map, hys.radical_eq,
          ← IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
        exact Ideal.mem_map_of_mem π hm
      obtain ⟨k, hk⟩ := hπm
      rw [← _root_.map_pow] at hk
      obtain ⟨b, hb, hbm⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hk
      have hsub : m ^ k - b ∈ Ideal.ofList (r :: zs) := by
        rw [Ideal.ofList_cons]
        exact Ideal.mem_sup_left
          (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hbm, sub_self]))
      exact ⟨k, by simpa using add_mem hsub hb⟩
  have hlen := ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hzs_rad
  rw [← h.length_eq, List.length_cons, List.length_cons, Nat.cast_le,
    Nat.add_le_add_iff_right] at hlen
  rw [List.length_map, ← hys.length_eq, ← List.length_map (Function.surjInv hsurj)]
  exact Nat.cast_le.mpr hlen

end AuxHelpers

/- ### Cofinality of adic completions -/

section Cofinal

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private lemma smul_pow_le_smul_pow {I J : Ideal R} (hIJ : I ≤ J) (n : ℕ) :
    (I ^ n • (⊤ : Submodule R M)) ≤ J ^ n • ⊤ :=
  smul_mono (Ideal.pow_right_mono hIJ n) le_rfl

private lemma smul_pow_mul_le_smul_pow {I J : Ideal R} {k : ℕ} (hJI : J ^ k ≤ I) (n : ℕ) :
    (J ^ (k * n) • (⊤ : Submodule R M)) ≤ I ^ n • ⊤ := by
  rw [pow_mul]
  exact smul_mono (Ideal.pow_right_mono hJI n) le_rfl

private theorem isHausdorff_iff_of_le_of_pow_le {I J : Ideal R} {k : ℕ} (_hk : k ≠ 0)
    (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    IsHausdorff I M ↔ IsHausdorff J M := by
  refine ⟨fun hI ↦ ⟨fun m hm ↦ ?_⟩, fun hJ ↦ ⟨fun m hm ↦ ?_⟩⟩
  · refine hI.haus m fun n ↦ SModEq.mono (smul_pow_mul_le_smul_pow hJI n) (hm (k * n))
  · refine hJ.haus m fun n ↦ SModEq.mono (smul_pow_le_smul_pow hIJ n) (hm n)

private theorem isPrecomplete_iff_of_le_of_pow_le {I J : Ideal R} {k : ℕ} (hk : k ≠ 0)
    (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    IsPrecomplete I M ↔ IsPrecomplete J M := by
  refine ⟨fun hI ↦ ⟨fun f hf ↦ ?_⟩, fun hJ ↦ ⟨fun f hf ↦ ?_⟩⟩
  · have hg : ∀ {m n}, m ≤ n → f (k * m) ≡ f (k * n) [SMOD (I ^ m • ⊤ : Submodule R M)] :=
      fun {m n} hmn ↦ SModEq.mono (smul_pow_mul_le_smul_pow hJI m)
        (hf (Nat.mul_le_mul_left k hmn))
    obtain ⟨L, hL⟩ := hI.prec (f := fun n ↦ f (k * n)) hg
    refine ⟨L, fun n ↦ ?_⟩
    have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)
    exact (hf hkn).trans (SModEq.mono (smul_pow_le_smul_pow hIJ n) (hL n))
  · have hfJ : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (J ^ m • ⊤ : Submodule R M)] :=
      fun {m n} hmn ↦ SModEq.mono (smul_pow_le_smul_pow hIJ m) (hf hmn)
    obtain ⟨L, hL⟩ := hJ.prec (f := f) hfJ
    refine ⟨L, fun n ↦ ?_⟩
    have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk)
    exact (hf hkn).trans (SModEq.mono (smul_pow_mul_le_smul_pow hJI n) (hL (k * n)))

private theorem isAdicComplete_iff_of_le_of_pow_le {I J : Ideal R} {k : ℕ} (hk : k ≠ 0)
    (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    IsAdicComplete I M ↔ IsAdicComplete J M := by
  rw [isAdicComplete_iff, isAdicComplete_iff, isHausdorff_iff_of_le_of_pow_le hk hIJ hJI,
    isPrecomplete_iff_of_le_of_pow_le hk hIJ hJI]

private noncomputable def adicCompletionEquivOfLePowLe {I J : Ideal R} {k : ℕ} (hk : k ≠ 0)
    (hIJ : I ≤ J) (hJI : J ^ k ≤ I) :
    AdicCompletion I M ≃ₗ[R] AdicCompletion J M where
  toFun z :=
    { val := fun n ↦ Submodule.factor (smul_mono (Ideal.pow_right_mono hIJ n) le_rfl) (z.val n)
      property := fun {m n} hmn ↦ by
        change Submodule.factor _ (Submodule.factor _ (z.val n)) = Submodule.factor _ (z.val m)
        rw [Submodule.factor_comp_apply, ← z.property hmn]
        exact (Submodule.factor_comp_apply _ _ (z.val n)).symm }
  invFun w :=
    { val := fun n ↦ Submodule.factor
        (by rw [pow_mul]; exact smul_mono (Ideal.pow_right_mono hJI n) le_rfl) (w.val (k * n))
      property := fun {m n} hmn ↦ by
        change Submodule.factor _ (Submodule.factor _ (w.val (k * n))) =
          Submodule.factor _ (w.val (k * m))
        rw [Submodule.factor_comp_apply, ← w.property (Nat.mul_le_mul_left k hmn)]
        exact (Submodule.factor_comp_apply _ _ (w.val (k * n))).symm }
  map_add' _ _ := by ext n; exact map_add (Submodule.factor _) _ _
  map_smul' _ _ := by ext n; exact map_smul (Submodule.factor _) _ _
  left_inv z := by
    ext n; change Submodule.factor _ (Submodule.factor _ (z.val (k * n))) = z.val n
    rw [Submodule.factor_comp_apply]
    exact z.property (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk))
  right_inv w := by
    ext n; change Submodule.factor _ (Submodule.factor _ (w.val (k * n))) = w.val n
    rw [Submodule.factor_comp_apply]
    exact w.property (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hk))

end Cofinal

/- ### Valabrega-Valla / Rees lemma for weakly regular sequences -/

section HomogeneousRelations

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private def monoSet (d n : ℕ) : Finset (Fin d → Fin (n + 1)) :=
  Finset.univ.filter fun α ↦ ∑ i, (α i : ℕ) = n

private def monoEval {d n : ℕ} (x : Fin d → R) (α : Fin d → Fin (n + 1)) : R :=
  ∏ i : Fin d, x i ^ (α i : ℕ)

private lemma mem_pow_smul_sub_iff_sum_monoEval {d : ℕ} (x : Fin d → R) (K : Submodule R M) (n : ℕ)
    (m : M) :
    m ∈ Ideal.span (Set.range x) ^ n • K ↔
      ∃ c : (Fin d → Fin (n + 1)) → M,
        (∀ α ∈ monoSet d n, c α ∈ K) ∧ m = ∑ α ∈ monoSet d n, monoEval x α • c α := by
  constructor
  · intro hm
    induction n generalizing m with
    | zero =>
      rw [pow_zero, one_smul] at hm
      refine ⟨fun _ ↦ m, fun _ _ ↦ hm, ?_⟩
      have huniv : monoSet d 0 = {(fun _ ↦ 0)} := by
        ext α
        simp [monoSet, funext_iff]
      rw [huniv, Finset.sum_singleton]
      simp [monoEval]
    | succ n ih =>
      rw [pow_succ', mul_smul] at hm
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro r hr z hz
        rw [Ideal.mem_span_range_iff_exists_fun] at hr
        obtain ⟨a, rfl⟩ := hr
        obtain ⟨c, hcK, rfl⟩ := ih z hz
        rw [Finset.sum_smul]
        suffices hterm : ∀ i : Fin d, ∃ ci : (Fin d → Fin (n + 2)) → M,
            (∀ β ∈ monoSet d (n + 1), ci β ∈ K) ∧
            (a i * x i) • ∑ α ∈ monoSet d n, monoEval x α • c α =
              ∑ β ∈ monoSet d (n + 1), monoEval x β • ci β by
          choose ci hciK hci_eq using hterm
          refine ⟨fun β ↦ ∑ i : Fin d, ci i β,
            fun β hβ ↦ Submodule.sum_mem _ fun i _ ↦ hciK i β hβ, ?_⟩
          simp_rw [Finset.sum_congr rfl fun i _ ↦ hci_eq i, Finset.sum_comm (s := Finset.univ),
            ← Finset.smul_sum]
        intro i
        let step : (Fin d → Fin (n + 1)) → (Fin d → Fin (n + 2)) := fun α j ↦
          if j = i then ⟨(α i : ℕ) + 1, by omega⟩ else ⟨(α j : ℕ), by omega⟩
        have hstep_inj : Function.Injective step := by
          intro α₁ α₂ h
          funext j
          have hj := congr_fun h j
          dsimp only [step] at hj
          split_ifs at hj with hji
          · subst hji; rw [Fin.ext_iff] at hj ⊢; simp at hj; omega
          · rw [Fin.ext_iff] at hj ⊢; exact hj
        have hstep_mem : ∀ α ∈ monoSet d n, step α ∈ monoSet d (n + 1) := by
          intro α hα
          simp only [monoSet, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
          have hsum : ∑ j : Fin d, (step α j : ℕ) = (∑ j : Fin d, (α j : ℕ)) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            have hother : ∑ j ∈ Finset.univ.erase i, (step α j : ℕ) =
                ∑ j ∈ Finset.univ.erase i, (α j : ℕ) :=
              Finset.sum_congr rfl fun j hj ↦ by
                simp [step, (Finset.mem_erase.mp hj).1]
            rw [hother]
            simp [step]
            omega
          rw [hsum, hα]
        have hprod : ∀ α, x i * monoEval x α = monoEval x (step α) := by
          intro α
          simp only [monoEval]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
          congr 1
          · change x i * x i ^ (α i : ℕ) = x i ^ (step α i : ℕ)
            simp [step, pow_succ']
          · refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [step, (Finset.mem_erase.mp hj).1]
        classical
        let ci : (Fin d → Fin (n + 2)) → M := fun β ↦
          if h : ∃ α ∈ monoSet d n, step α = β then a i • c h.choose else 0
        refine ⟨ci, fun β _ ↦ ?_, ?_⟩
        · dsimp only [ci]
          split_ifs with h
          · exact K.smul_mem (a i) (hcK h.choose h.choose_spec.1)
          · exact K.zero_mem
        · rw [Finset.smul_sum]
          have hsum_step :
              ∑ α ∈ monoSet d n, monoEval x (step α) • (a i • c α) =
                ∑ β ∈ (monoSet d n).image step, monoEval x β • ci β := by
            rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ hstep_inj h)]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            have hex : ∃ α' ∈ monoSet d n, step α' = step α := ⟨α, hα, rfl⟩
            simp only [ci, hex, ↓reduceDIte, hstep_inj hex.choose_spec.2]
          have hleft :
              ∑ α ∈ monoSet d n, (a i * x i) • monoEval x α • c α =
                ∑ α ∈ monoSet d n, monoEval x (step α) • (a i • c α) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [smul_smul, mul_assoc (a i) (x i), hprod α, smul_comm, ← smul_smul]
          rw [hleft, hsum_step]
          refine Finset.sum_subset (Finset.image_subset_iff.mpr hstep_mem) fun β _ hβn ↦ ?_
          have hnot : ¬ ∃ α ∈ monoSet d n, step α = β := by
            rintro ⟨α, hα, rfl⟩
            exact hβn (Finset.mem_image_of_mem _ hα)
          simp only [ci, hnot, ↓reduceDIte, smul_zero]
      · rintro u v ⟨cu, hcu, rfl⟩ ⟨cv, hcv, rfl⟩
        refine ⟨fun α ↦ cu α + cv α, fun α hα ↦ K.add_mem (hcu α hα) (hcv α hα), ?_⟩
        simp_rw [smul_add, Finset.sum_add_distrib]
  · rintro ⟨c, hcK, rfl⟩
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hsum : ∑ i, (α i : ℕ) = n := by simpa [monoSet] using hα
    have hpow : monoEval x α ∈ Ideal.span (Set.range x) ^ n := by
      have hm : ∀ s : Finset (Fin d),
          ∏ i ∈ s, x i ^ (α i : ℕ) ∈ Ideal.span (Set.range x) ^ (∑ i ∈ s, (α i : ℕ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, pow_add]
          exact Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) _) ih
      simpa [monoEval, hsum] using hm Finset.univ
    exact smul_mem_smul hpow (hcK α hα)

private lemma mem_pow_smul_top_iff_sum_monoEval {d : ℕ} (x : Fin d → R) (n : ℕ) (m : M) :
    m ∈ Ideal.span (Set.range x) ^ n • (⊤ : Submodule R M) ↔
      ∃ c : (Fin d → Fin (n + 1)) → M,
        m = ∑ α ∈ monoSet d n, monoEval x α • c α := by
  simpa using mem_pow_smul_sub_iff_sum_monoEval x (⊤ : Submodule R M) n m

private lemma mem_pow_succ_smul_top_iff_sum_monoEval {d : ℕ} (x : Fin d → R) (n : ℕ) (m : M) :
    m ∈ Ideal.span (Set.range x) ^ (n + 1) • (⊤ : Submodule R M) ↔
      ∃ c : (Fin d → Fin (n + 1)) → M,
        (∀ α ∈ monoSet d n, c α ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M)) ∧
        m = ∑ α ∈ monoSet d n, monoEval x α • c α := by
  have h := mem_pow_smul_sub_iff_sum_monoEval x (Ideal.span (Set.range x) • (⊤ : Submodule R M)) n m
  rwa [← mul_smul, ← pow_succ] at h

private def RelProp (d n : ℕ) : Prop :=
  ∀ {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    (x : Fin d → R), IsWeaklyRegular M (List.ofFn x) →
    ∀ c : (Fin d → Fin (n + 1)) → M,
      ∑ α ∈ monoSet d n, monoEval x α • c α = 0 →
      ∀ α ∈ monoSet d n, c α ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M)

private lemma isSMulRegular_quot_pow_of_relProp {d : ℕ}
    (hRel : ∀ n, RelProp.{u, v} d n)
    (x : Fin d → R) (hreg : IsWeaklyRegular M (List.ofFn x)) {r : R}
    (hr : IsSMulRegular (M ⧸ (Ideal.span (Set.range x) • ⊤ : Submodule R M)) r) :
    ∀ k : ℕ, IsSMulRegular (M ⧸ (Ideal.span (Set.range x) ^ k • ⊤ : Submodule R M)) r := by
  intro k
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  induction k with
  | zero => intro m hm; simp
  | succ k ih =>
    intro m hm
    have hmk : m ∈ Ideal.span (Set.range x) ^ k • (⊤ : Submodule R M) :=
      ih m (smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ k)) hm)
    obtain ⟨c, rfl⟩ := (mem_pow_smul_top_iff_sum_monoEval x k m).mp hmk
    obtain ⟨w, hwI, hw_eq⟩ := (mem_pow_succ_smul_top_iff_sum_monoEval x k
      (r • ∑ α ∈ monoSet d k, monoEval x α • c α)).mp hm
    have hrel_zero : ∑ α ∈ monoSet d k, monoEval x α • (r • c α - w α) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← hw_eq, Finset.smul_sum, smul_comm r]
      exact sub_self _
    have hc_mem : ∀ α ∈ monoSet d k, c α ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M) := by
      intro α hα
      have hrcw := hRel k x hreg (fun α ↦ r • c α - w α) hrel_zero α hα
      have hrc : r • c α ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M) := by
        simpa using add_mem hrcw (hwI α hα)
      exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ r).mp hr (c α) hrc
    exact (mem_pow_succ_smul_top_iff_sum_monoEval x k _).mpr ⟨c, hc_mem, rfl⟩

private lemma relProp_all : ∀ d n : ℕ, RelProp.{u, v} d n := by
  intro d
  induction d with
  | zero =>
    intro n R _ M _ _ x _ c hc α hα
    have h0 : n = 0 := by
      simp only [monoSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.univ_eq_empty, Finset.sum_empty] at hα
      exact hα.symm
    subst h0
    have hsing : monoSet 0 0 = {α} := by
      ext β; simp only [monoSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim β α
    rw [hsing, Finset.sum_singleton] at hc
    have hprod : monoEval x α = 1 := by simp [monoEval]
    rw [hprod, one_smul] at hc
    rw [hc]
    exact zero_mem _
  | succ d ihd =>
    intro n
    induction n with
    | zero =>
      intro R _ M _ _ x _ c hc α hα
      have hsing : monoSet (d + 1) 0 = {α} := by
        ext β
        simp only [monoSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.sum_eq_zero_iff, Finset.mem_singleton] at hα ⊢
        constructor
        · intro hβ
          funext i
          have hb := hβ i trivial
          have ha := hα i trivial
          exact Fin.ext (hb.trans ha.symm)
        · rintro rfl i hi; exact hα i hi
      rw [hsing, Finset.sum_singleton] at hc
      have hprod : monoEval x α = 1 := by
        simp only [monoSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.sum_eq_zero_iff] at hα
        simp only [monoEval]
        exact Finset.prod_eq_one fun i _ ↦ by
          have ha : (α i : ℕ) = 0 := hα i trivial
          rw [ha, pow_zero]
      rw [hprod, one_smul] at hc
      rw [hc]
      exact zero_mem _
    | succ n ihn =>
      intro R _ M _ _ x hreg c hc α hα
      let xs : Fin d → R := x ∘ Fin.castSucc
      let xd : R := x (Fin.last d)
      have hsplit : IsWeaklyRegular M (List.ofFn xs) ∧
          IsSMulRegular (M ⧸ (Ideal.span (Set.range xs) • ⊤ : Submodule R M)) xd := by
        rw [List.ofFn_succ', List.concat_eq_append, isWeaklyRegular_append_iff,
          isWeaklyRegular_singleton_iff, ofList_ofFn] at hreg
        exact hreg
      have hI_le : Ideal.span (Set.range xs) ≤ Ideal.span (Set.range x) :=
        Ideal.span_mono (Set.range_comp_subset_range Fin.castSucc x)
      let s0 := (monoSet (d + 1) (n + 1)).filter fun β ↦ (β (Fin.last d) : ℕ) = 0
      let s1 := (monoSet (d + 1) (n + 1)).filter fun β ↦ (β (Fin.last d) : ℕ) ≠ 0
      have hpart : monoSet (d + 1) (n + 1) = s0 ∪ s1 := by
        ext β; simp [s0, s1]; tauto
      have hdisj : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h1 h0
      let castTail : (Fin d → Fin (n + 2)) → (Fin (d + 1) → Fin (n + 2)) :=
        fun γ ↦ Fin.snoc γ 0
      have hcast_inj : Function.Injective castTail := by
        intro γ₁ γ₂ h
        funext i
        simpa [castTail] using congr_fun h i.castSucc
      have hcast_img : (monoSet d (n + 1)).image castTail = s0 := by
        ext β
        simp only [Finset.mem_image, monoSet, Finset.mem_filter, Finset.mem_univ, true_and, s0]
        constructor
        · rintro ⟨γ, hγ, rfl⟩
          refine ⟨?_, by simp [castTail]⟩
          rw [Fin.sum_univ_castSucc]
          simpa [castTail] using hγ
        · intro ⟨hsum, hlast⟩
          refine ⟨fun i ↦ β i.castSucc, ?_, ?_⟩
          · rw [Fin.sum_univ_castSucc] at hsum
            simpa [hlast] using hsum
          · funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [castTail, Fin.ext_iff, hlast]
            · simp [castTail]
      have hcast_prod : ∀ γ, monoEval x (castTail γ) = monoEval xs γ := by
        intro γ
        simp only [monoEval, Fin.prod_univ_castSucc, castTail, Fin.snoc_last, Fin.coe_ofNat_eq_mod,
          Nat.zero_mod, pow_zero, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [xs]
      let incLast : (Fin (d + 1) → Fin (n + 1)) → (Fin (d + 1) → Fin (n + 2)) :=
        fun γ i ↦ if i = Fin.last d then ⟨(γ (Fin.last d) : ℕ) + 1, by omega⟩
          else ⟨(γ i : ℕ), by omega⟩
      have hinc_inj : Function.Injective incLast := by
        intro γ₁ γ₂ h
        funext i
        have hi := congr_fun h i
        dsimp only [incLast] at hi
        split_ifs at hi with hid
        · subst hid; rw [Fin.ext_iff] at hi ⊢; simp at hi; omega
        · rw [Fin.ext_iff] at hi ⊢; exact hi
      have hinc_img : (monoSet (d + 1) n).image incLast = s1 := by
        ext β
        simp only [Finset.mem_image, monoSet, Finset.mem_filter, Finset.mem_univ, true_and, s1]
        constructor
        · rintro ⟨γ, hγ, rfl⟩
          refine ⟨?_, by simp [incLast]⟩
          rw [Fin.sum_univ_castSucc] at hγ ⊢
          have hsum_cast : ∑ i : Fin d, (incLast γ i.castSucc : ℕ) =
              ∑ i : Fin d, (γ i.castSucc : ℕ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [incLast, (Fin.castSucc_lt_last i).ne]
          rw [hsum_cast]
          simp only [incLast, ↓reduceIte]
          omega
        · intro ⟨hsum, hlast⟩
          have hle_last : (β (Fin.last d) : ℕ) ≤ n + 1 := by
            have h1 : (β (Fin.last d) : ℕ) ≤ ∑ j : Fin (d + 1), (β j : ℕ) :=
              Finset.single_le_sum (f := fun j ↦ (β j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ (Fin.last d))
            omega
          have hlt_last : ∀ i : Fin (d + 1), i ≠ Fin.last d → (β i : ℕ) < n + 1 := by
            intro i hi
            have h2 : (β i : ℕ) + (β (Fin.last d) : ℕ) ≤ ∑ j : Fin (d + 1), (β j : ℕ) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
              have hmem : i ∈ Finset.univ.erase (Fin.last d) :=
                Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
              have hle' : (β i : ℕ) ≤ ∑ j ∈ Finset.univ.erase (Fin.last d), (β j : ℕ) :=
                Finset.single_le_sum (f := fun j ↦ (β j : ℕ)) (fun _ _ ↦ Nat.zero_le _) hmem
              omega
            omega
          let γ : Fin (d + 1) → Fin (n + 1) := fun i ↦
            if hni : i = Fin.last d then ⟨(β (Fin.last d) : ℕ) - 1, by omega⟩
            else ⟨(β i : ℕ), hlt_last i hni⟩
          refine ⟨γ, ?_, ?_⟩
          · rw [Fin.sum_univ_castSucc] at hsum ⊢
            have hsum_cast : ∑ i : Fin d, (γ i.castSucc : ℕ) =
                ∑ i : Fin d, (β i.castSucc : ℕ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [γ, (Fin.castSucc_lt_last i).ne]
            rw [hsum_cast]
            simp only [γ, ↓reduceDIte, Fin.val_mk]
            omega
          · funext i
            by_cases hid : i = Fin.last d
            · subst hid
              rw [Fin.ext_iff]
              simp only [incLast, γ, ↓reduceIte, ↓reduceDIte, Fin.val_mk]
              omega
            · simp [incLast, γ, hid]
      have hinc_prod : ∀ γ, monoEval x (incLast γ) = xd * monoEval x γ := by
        intro γ
        simp only [monoEval, Fin.prod_univ_castSucc, incLast, ↓reduceIte, xd]
        have hprod_cast :
            ∏ i : Fin d, x i.castSucc ^
                ((if i.castSucc = Fin.last d then ⟨(γ (Fin.last d) : ℕ) + 1, by omega⟩
                  else ⟨(γ i.castSucc : ℕ), by omega⟩ : Fin (n + 2)) : ℕ) =
              ∏ i : Fin d, x i.castSucc ^ (γ i.castSucc : ℕ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [(Fin.castSucc_lt_last i).ne]
        rw [hprod_cast]
        simp only [pow_succ]
        ring
      let u : M := ∑ γ ∈ monoSet (d + 1) n, monoEval x γ • c (incLast γ)
      have hc_split : xd • u + ∑ γ ∈ monoSet d (n + 1), monoEval xs γ • c (castTail γ) = 0 := by
        rw [← hc, hpart, Finset.sum_union hdisj, add_comm (∑ β ∈ s0, _)]
        congr 1
        · rw [← hinc_img, Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ hinc_inj h), Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [hinc_prod, mul_comm xd _, smul_comm xd _, smul_smul, mul_comm _ xd]
        · rw [← hcast_img, Finset.sum_image (fun γ₁ _ γ₂ _ h ↦ hcast_inj h)]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [hcast_prod]
      have hxdu_mem : xd • u ∈ Ideal.span (Set.range xs) ^ (n + 1) • (⊤ : Submodule R M) := by
        have hneg : xd • u = - ∑ γ ∈ monoSet d (n + 1), monoEval xs γ • c (castTail γ) :=
          eq_neg_of_add_eq_zero_left hc_split
        rw [hneg]
        exact neg_mem ((mem_pow_smul_top_iff_sum_monoEval xs (n + 1) _).mpr
          ⟨fun γ ↦ c (castTail γ), rfl⟩)
      have hu_mem : u ∈ Ideal.span (Set.range xs) ^ (n + 1) • (⊤ : Submodule R M) :=
        (isSMulRegular_quotient_iff_mem_of_smul_mem _ xd).mp
          (isSMulRegular_quot_pow_of_relProp ihd xs hsplit.1 hsplit.2 (n + 1)) u hxdu_mem
      obtain ⟨v, hv_eq⟩ := (mem_pow_smul_top_iff_sum_monoEval xs (n + 1) u).mp hu_mem
      have hs0_rel : ∑ γ ∈ monoSet d (n + 1),
          monoEval xs γ • (xd • v γ + c (castTail γ)) = 0 := by
        simp_rw [smul_add, Finset.sum_add_distrib, smul_comm _ xd, ← Finset.smul_sum, ← hv_eq]
        exact hc_split
      have hu_x : u ∈ Ideal.span (Set.range x) ^ (n + 1) • (⊤ : Submodule R M) :=
        smul_mono (Ideal.pow_right_mono hI_le (n + 1)) le_rfl hu_mem
      obtain ⟨w, hwI, hw_eq⟩ := (mem_pow_succ_smul_top_iff_sum_monoEval x n u).mp hu_x
      have hs1_rel : ∑ γ ∈ monoSet (d + 1) n, monoEval x γ • (c (incLast γ) - w γ) = 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        rw [← hw_eq, sub_self]
      have hα' : α ∈ s0 ∪ s1 := hpart ▸ hα
      rcases Finset.mem_union.mp hα' with hα0 | hα1
      · rw [← hcast_img, Finset.mem_image] at hα0
        obtain ⟨γ, hγ, rfl⟩ := hα0
        have hmem_xs := ihd (n + 1) xs hsplit.1 (fun δ ↦ xd • v δ + c (castTail δ)) hs0_rel γ hγ
        have hxdv : xd • v γ ∈ Ideal.span (Set.range x) • (⊤ : Submodule R M) :=
          smul_mem_smul (Ideal.subset_span ⟨Fin.last d, rfl⟩) mem_top
        have hsum_mem : xd • v γ + c (castTail γ) ∈
            Ideal.span (Set.range x) • (⊤ : Submodule R M) :=
          smul_mono_left hI_le hmem_xs
        simpa using sub_mem hsum_mem hxdv
      · rw [← hinc_img, Finset.mem_image] at hα1
        obtain ⟨γ, hγ, rfl⟩ := hα1
        have hmem_x := ihn x hreg (fun δ ↦ c (incLast δ) - w δ) hs1_rel γ hγ
        simpa using add_mem hmem_x (hwI γ hγ)

private theorem smul_mem_pow_smul_top_of_isWeaklyRegular {x : List R}
    (hreg : IsWeaklyRegular M x) {r : R} (hr : r ∈ x) {n : ℕ} {m : M}
    (hm : r • m ∈ Ideal.ofList x ^ (n + 1) • (⊤ : Submodule R M)) :
    m ∈ Ideal.ofList x ^ n • (⊤ : Submodule R M) := by
  rw [← List.ofFn_getElem (xs := x)] at hreg hm ⊢
  rw [ofList_ofFn] at hm ⊢
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hr
  let idx : Fin x.length := ⟨i₀, hi₀⟩
  change x[idx] • m ∈ Ideal.span (Set.range fun i : Fin x.length ↦ x[i]) ^ (n + 1) • ⊤ at hm
  have hind : ∀ k ≤ n, m ∈ Ideal.span (Set.range fun i : Fin x.length ↦ x[i]) ^ k •
      (⊤ : Submodule R M) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ihk =>
      have hmk := ihk (Nat.le_of_succ_le hk)
      have hm_pow : x[idx] • m ∈ Ideal.span (Set.range fun i : Fin x.length ↦ x[i]) ^ (k + 2) •
          (⊤ : Submodule R M) :=
        smul_mono_left (Ideal.pow_le_pow_right (Nat.add_le_add_right hk 1)) hm
      obtain ⟨c, rfl⟩ := (mem_pow_smul_top_iff_sum_monoEval (fun i : Fin x.length ↦ x[i]) k m).mp
        hmk
      obtain ⟨w, hwI, hw_eq⟩ := (mem_pow_succ_smul_top_iff_sum_monoEval
        (fun i : Fin x.length ↦ x[i]) (k + 1)
        (x[idx] • ∑ α ∈ monoSet x.length k,
          monoEval (fun i : Fin x.length ↦ x[i]) α • c α)).mp hm_pow
      let step : (Fin x.length → Fin (k + 1)) → (Fin x.length → Fin (k + 2)) := fun α j ↦
        if j = idx then ⟨(α idx : ℕ) + 1, by omega⟩ else ⟨(α j : ℕ), by omega⟩
      have hstep_inj : Function.Injective step := by
        intro α₁ α₂ h
        ext j
        have hj := congr_fun h j
        dsimp only [step] at hj
        split_ifs at hj with hji
        · subst hji
          simp at hj
          omega
        · simpa using hj
      have hstep_mem : ∀ α ∈ monoSet x.length k, step α ∈ monoSet x.length (k + 1) := by
        intro α hα
        simp only [monoSet, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        have hsum : ∑ j : Fin x.length, (step α j : ℕ) =
            (∑ j : Fin x.length, (α j : ℕ)) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
          have hother : ∑ j ∈ Finset.univ.erase idx, (step α j : ℕ) =
              ∑ j ∈ Finset.univ.erase idx, (α j : ℕ) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
              simp [step, hne]
          rw [hother]
          simp [step]
          omega
        rw [hsum, hα]
      have hprod : ∀ α, x[idx] * monoEval (fun i : Fin x.length ↦ x[i]) α =
          monoEval (fun i : Fin x.length ↦ x[i]) (step α) := by
        intro α
        simp only [monoEval]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx), ← mul_assoc]
        congr 1
        · change x[idx] * x[idx] ^ (α idx : ℕ) = x[idx] ^ (step α idx : ℕ)
          simp [step, pow_succ']
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ idx := (Finset.mem_erase.mp hj).1
          simp [step, hne]
      classical
      let d_coeff : (Fin x.length → Fin (k + 2)) → M := fun β ↦
        if h : ∃ α ∈ monoSet x.length k, step α = β then c h.choose else 0
      have hd_eq : x[idx] • ∑ α ∈ monoSet x.length k,
          monoEval (fun i : Fin x.length ↦ x[i]) α • c α =
            ∑ β ∈ monoSet x.length (k + 1),
              monoEval (fun i : Fin x.length ↦ x[i]) β • d_coeff β := by
        rw [Finset.smul_sum]
        have hleft : ∑ α ∈ monoSet x.length k,
            x[idx] • monoEval (fun i : Fin x.length ↦ x[i]) α • c α =
              ∑ α ∈ monoSet x.length k,
                monoEval (fun i : Fin x.length ↦ x[i]) (step α) • c α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← hprod α, smul_smul]
        rw [hleft]
        have himg : ∑ α ∈ monoSet x.length k,
            monoEval (fun i : Fin x.length ↦ x[i]) (step α) • c α =
              ∑ β ∈ (monoSet x.length k).image step,
                monoEval (fun i : Fin x.length ↦ x[i]) β • d_coeff β := by
          rw [Finset.sum_image (fun α₁ _ α₂ _ h ↦ hstep_inj h)]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hex : ∃ α' ∈ monoSet x.length k, step α' = step α := ⟨α, hα, rfl⟩
          simp only [d_coeff, hex, ↓reduceDIte, hstep_inj hex.choose_spec.2]
        rw [himg]
        refine Finset.sum_subset (Finset.image_subset_iff.mpr hstep_mem) fun β _ hβn ↦ ?_
        have hnot : ¬ ∃ α ∈ monoSet x.length k, step α = β := by
          rintro ⟨α, hα, rfl⟩
          exact hβn (Finset.mem_image_of_mem _ hα)
        simp only [d_coeff, hnot, ↓reduceDIte, smul_zero]
      have hrel_zero : ∑ β ∈ monoSet x.length (k + 1),
          monoEval (fun i : Fin x.length ↦ x[i]) β • (d_coeff β - w β) = 0 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        rw [← hd_eq, ← hw_eq, sub_self]
      refine (mem_pow_succ_smul_top_iff_sum_monoEval (fun i : Fin x.length ↦ x[i]) k _).mpr
        ⟨c, fun α hα ↦ ?_, rfl⟩
      have hmem := relProp_all x.length (k + 1) (fun i : Fin x.length ↦ x[i]) hreg
        (fun β ↦ d_coeff β - w β) hrel_zero (step α) (hstep_mem α hα)
      have hd_val : d_coeff (step α) = c α := by
        have hex : ∃ α' ∈ monoSet x.length k, step α' = step α := ⟨α, hα, rfl⟩
        simp only [d_coeff, hex, ↓reduceDIte, hstep_inj hex.choose_spec.2]
      rw [hd_val] at hmem
      simpa using add_mem hmem (hwI (step α) (hstep_mem α hα))
  exact hind n le_rfl

end HomogeneousRelations

/- ### Preservation of regularity under completion and completeness of quotients -/

section CompletionPreservation

private lemma quotSMulTop_smul_cons {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] (r : R) (xs : List R)
    (K : Submodule R (QuotSMulTop r M)) :
    Ideal.ofList (r :: xs) • K = Ideal.ofList xs • K := by
  have hsmul_r : Ideal.span ({r} : Set R) • K = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro a ha k _
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    induction k using Submodule.Quotient.induction_on with | H m =>
    rw [Submodule.mem_bot, mul_smul]
    change Submodule.Quotient.mk (r • (c • m)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul (c • m) r ⊤ trivial
  rw [Ideal.ofList_cons, sup_smul, hsmul_r, bot_sup_eq]

private noncomputable def adicCompletionQuotSMulTopEquiv {R : Type u} [CommRing R]
    (r : R) (xs : List R) (M : Type v) [AddCommGroup M] [Module R M] :
    AdicCompletion (Ideal.ofList (r :: xs)) (QuotSMulTop r M) ≃ₗ[R]
      AdicCompletion (Ideal.ofList xs) (QuotSMulTop r M) where
  toFun z :=
    { val := fun n ↦
        Submodule.quotEquivOfEq _ _ (by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, quotSMulTop_smul_cons]) (z.val n)
      property := fun {m n} hmn ↦ by
        have hz := z.property hmn
        change Submodule.factorPow (Ideal.ofList xs) _ hmn
            (Submodule.quotEquivOfEq _ _ _ (z.val n)) =
          Submodule.quotEquivOfEq _ _ _ (z.val m)
        rw [← hz]
        generalize z.val n = y
        induction y using Quotient.inductionOn' with | _ q => rfl }
  invFun w :=
    { val := fun n ↦
        Submodule.quotEquivOfEq _ _ (by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', pow_succ', mul_smul, mul_smul, ← ih, quotSMulTop_smul_cons]) (w.val n)
      property := fun {m n} hmn ↦ by
        have hw := w.property hmn
        change Submodule.factorPow (Ideal.ofList (r :: xs)) _ hmn
            (Submodule.quotEquivOfEq _ _ _ (w.val n)) =
          Submodule.quotEquivOfEq _ _ _ (w.val m)
        rw [← hw]
        generalize w.val n = y
        induction y using Quotient.inductionOn' with | _ q => rfl }
  map_add' _ _ := by ext n; exact map_add (Submodule.quotEquivOfEq _ _ _) _ _
  map_smul' r x := by
    ext n; exact (Submodule.quotEquivOfEq _ _ (by
      induction n with | zero => simp | succ n ih =>
        rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, quotSMulTop_smul_cons])).map_smul
      r (x.val n)
  left_inv z := by
    ext n; dsimp only; generalize z.val n = y
    induction y using Quotient.inductionOn' with | _ q => rfl
  right_inv w := by
    ext n; dsimp only; generalize w.val n = y
    induction y using Quotient.inductionOn' with | _ q => rfl

private noncomputable def quotSMulTopAdicCompletionEquiv {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {r : R} {xs : List R}
    (hreg : IsWeaklyRegular M (r :: xs)) :
    QuotSMulTop r (AdicCompletion (Ideal.ofList (r :: xs)) M) ≃ₗ[R]
      AdicCompletion (Ideal.ofList (r :: xs)) (QuotSMulTop r M) := by
  let I := Ideal.ofList (r :: xs)
  let π : M →ₗ[R] QuotSMulTop r M := Submodule.mkQ (r • (⊤ : Submodule R M))
  let φ : AdicCompletion I M →ₗ[R] AdicCompletion I (QuotSMulTop r M) :=
    (AdicCompletion.map I π).restrictScalars R
  have hsurj : Function.Surjective φ := AdicCompletion.map_surjective I (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker φ = r • (⊤ : Submodule R (AdicCompletion I M)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I M x
      have hmem : ∀ n : ℕ, ∃ (u : ↥(I ^ n • (⊤ : Submodule R M))) (v : M),
          a n = (u : M) + r • v := by
        intro n
        have hqn : (φ (AdicCompletion.mk I M a)).val n = 0 := by
          rw [hx, AdicCompletion.val_zero, Pi.zero_apply]
        change Submodule.Quotient.mk (π (a n)) = 0 at hqn
        rw [Submodule.Quotient.mk_eq_zero,
          ← LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _),
          ← Submodule.map_top π, ← Submodule.map_smul''] at hqn
        obtain ⟨u, hu, hu_eq⟩ := hqn
        have hdiff : a n - u ∈ r • (⊤ : Submodule R M) :=
          (Submodule.Quotient.mk_eq_zero _).mp (by
            change π (a n - u) = 0
            rw [map_sub, hu_eq, sub_self])
        obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hdiff
        refine ⟨⟨u, hu⟩, v, ?_⟩
        rw [hv, add_sub_cancel]
      choose u v huv using hmem
      have hcauchy : ∀ {m n : ℕ}, m ≤ n →
          v (n + 1) ≡ v (m + 1) [SMOD (I ^ m • (⊤ : Submodule R M))] := by
        have hstep : ∀ n : ℕ, v (n + 2) - v (n + 1) ∈ I ^ n • (⊤ : Submodule R M) := by
          intro n
          refine smul_mem_pow_smul_top_of_isWeaklyRegular hreg List.mem_cons_self ?_
          have hdiff_a : a (n + 2) - a (n + 1) ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
            rw [← SModEq.sub_mem]
            exact (a.property (Nat.le_succ (n + 1))).symm
          have hu2 : (u (n + 2) : M) ∈ I ^ (n + 1) • (⊤ : Submodule R M) :=
            Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) (u (n + 2)).prop
          have hr_eq : r • (v (n + 2) - v (n + 1)) =
              (a (n + 2) - a (n + 1)) - (u (n + 2) : M) + (u (n + 1) : M) := by
            rw [huv (n + 2), huv (n + 1), smul_sub]
            abel_nf
          rw [hr_eq]
          exact add_mem (sub_mem hdiff_a hu2) (u (n + 1)).prop
        intro m n hmn
        induction n, hmn using Nat.le_induction with
        | base => exact SModEq.refl _
        | succ k hmk ih =>
          refine SModEq.trans (SModEq.sub_mem.mpr (Submodule.smul_mono_left
            (Ideal.pow_le_pow_right hmk) (hstep k))) ih
      let b : AdicCompletion.AdicCauchySequence I M :=
        ⟨fun n ↦ v (n + 1), fun hmn ↦ (hcauchy hmn).symm⟩
      have hreq : AdicCompletion.mk I M a = r • AdicCompletion.mk I M b := by
        ext n
        change Submodule.Quotient.mk (a n) = Submodule.Quotient.mk (r • v (n + 1))
        rw [Submodule.Quotient.eq]
        have ha_step : a n - a (n + 1) ∈ I ^ n • (⊤ : Submodule R M) := by
          rw [← SModEq.sub_mem]
          exact a.property (Nat.le_succ n)
        have hu1 : (u (n + 1) : M) ∈ I ^ n • (⊤ : Submodule R M) :=
          Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)) (u (n + 1)).prop
        have hsub : a n - r • v (n + 1) = (a n - a (n + 1)) + (u (n + 1) : M) := by
          rw [huv (n + 1)]
          abel
        rw [hsub]
        exact add_mem ha_step hu1
      rw [hreq]
      exact Submodule.smul_mem_pointwise_smul _ r ⊤ trivial
    · rintro z hz
      obtain ⟨x, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
      rw [LinearMap.mem_ker, map_smul]
      ext n
      change r • (φ x).val n = 0
      induction h : (φ x).val n using Submodule.Quotient.induction_on with | H q =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      induction q using Submodule.Quotient.induction_on with | H m =>
      rw [← Submodule.Quotient.mk_smul,
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul m r ⊤ trivial)]
      exact zero_mem _
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)

private theorem isWeaklyRegular_adicCompletion {R : Type u} [CommRing R] :
    ∀ (x : List R) {M : Type v} [AddCommGroup M] [Module R M],
      IsWeaklyRegular M x →
      IsWeaklyRegular (AdicCompletion (Ideal.ofList x) M) x
  | [], _, _, _, _ => IsWeaklyRegular.nil _ _
  | r :: xs, M, _, _, hreg => by
    rw [isWeaklyRegular_cons_iff]
    refine ⟨?_, ?_⟩
    · refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun z hz ↦ ?_
      obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective (Ideal.ofList (r :: xs)) M z
      ext n
      have hrz : r • a (n + 1) ∈ Ideal.ofList (r :: xs) ^ (n + 1) • (⊤ : Submodule R M) := by
        have hvn : (r • AdicCompletion.mk (Ideal.ofList (r :: xs)) M a).val (n + 1) = 0 := by
          rw [hz, AdicCompletion.val_zero, Pi.zero_apply]
        exact (Submodule.Quotient.mk_eq_zero _).mp hvn
      have han1 : a (n + 1) ∈ Ideal.ofList (r :: xs) ^ n • (⊤ : Submodule R M) :=
        smul_mem_pow_smul_top_of_isWeaklyRegular hreg List.mem_cons_self hrz
      have hdiff : a n - a (n + 1) ∈ Ideal.ofList (r :: xs) ^ n • (⊤ : Submodule R M) := by
        rw [← SModEq.sub_mem]
        exact a.property (Nat.le_succ n)
      have han : a n ∈ Ideal.ofList (r :: xs) ^ n • (⊤ : Submodule R M) := by
        simpa using add_mem hdiff han1
      exact (Submodule.Quotient.mk_eq_zero _).mpr han
    · have e := (quotSMulTopAdicCompletionEquiv hreg).trans
        (adicCompletionQuotSMulTopEquiv r xs M)
      rw [e.isWeaklyRegular_congr xs]
      exact isWeaklyRegular_adicCompletion xs ((isWeaklyRegular_cons_iff M r xs).mp hreg).2

private theorem isRegular_adicCompletion {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] {x : List R} (hreg : IsRegular M x) :
    IsRegular (AdicCompletion (Ideal.ofList x) M) x := by
  refine (RingTheory.Sequence.isRegular_iff _ x).mpr
    ⟨isWeaklyRegular_adicCompletion x hreg.toIsWeaklyRegular, ?_⟩
  intro htop
  have hne := hreg.top_ne_smul
  have hex : ∃ m : M, m ∉ Ideal.ofList x • (⊤ : Submodule R M) := by
    by_contra! hall
    exact hne (eq_top_iff.mpr fun m _ ↦ hall m).symm
  obtain ⟨m, hm⟩ := hex
  have hmem : AdicCompletion.of (Ideal.ofList x) M m ∈
      Ideal.ofList x ^ 1 • (⊤ : Submodule R (AdicCompletion (Ideal.ofList x) M)) := by
    rw [pow_one, ← htop]
    exact Submodule.mem_top
  have hev := AdicCompletion.pow_smul_top_le_ker_eval (Ideal.ofList x) 1 hmem
  rw [LinearMap.mem_ker, AdicCompletion.eval_of, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, pow_one] at hev
  exact hm hev

private lemma quotSMulTop_smul_eq_of_ann {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] {prev : List R} (hprev : ∀ a ∈ prev, ∀ m : M, a • m = 0)
    (I : Ideal R) (n : ℕ) :
    (Ideal.ofList prev ⊔ I) ^ n • (⊤ : Submodule R M) = I ^ n • (⊤ : Submodule R M) := by
  have hann : Ideal.ofList prev ≤ Module.annihilator R M := by
    rw [Ideal.span_le]
    intro a ha
    exact Module.mem_annihilator.mpr (hprev a ha)
  have hstep : ∀ K : Submodule R M, (Ideal.ofList prev ⊔ I) • K = I • K := by
    intro K
    rw [sup_smul]
    have hbot : Ideal.ofList prev • K = ⊥ := by
      rw [eq_bot_iff, Submodule.smul_le]
      intro a ha k _
      exact Module.mem_annihilator.mp (hann ha) k
    rw [hbot, bot_sup_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, ih, hstep]

private theorem quotSMulTop_isAdicComplete_of_ann {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {N : Type v} [AddCommGroup N] [Module R N]
    (hcomp : IsAdicComplete (maximalIdeal R) N)
    {prev : List R} (hprev : ∀ a ∈ prev, ∀ n : N, a • n = 0)
    {r : R} {xs : List R}
    (hmem : ∀ a ∈ prev ++ r :: xs, a ∈ maximalIdeal R)
    (hrad : (Ideal.ofList (prev ++ r :: xs)).radical = maximalIdeal R)
    (hreg : IsWeaklyRegular N (r :: xs)) :
    IsAdicComplete (maximalIdeal R) (QuotSMulTop r N) := by
  let I := Ideal.ofList (prev ++ r :: xs)
  have hI_le : I ≤ maximalIdeal R := Ideal.span_le.mpr fun a ha ↦ hmem a ha
  obtain ⟨k, hk⟩ := Ideal.exists_radical_pow_le_of_fg I (IsNoetherian.noetherian _)
  rw [hrad] at hk
  have hpow_le : maximalIdeal R ^ max k 1 ≤ I :=
    (Ideal.pow_le_pow_right (le_max_left k 1)).trans hk
  have hne : max k 1 ≠ 0 := by omega
  have hNI : IsAdicComplete I N :=
    (isAdicComplete_iff_of_le_of_pow_le hne hI_le hpow_le).mpr hcomp
  rw [← isAdicComplete_iff_of_le_of_pow_le hne hI_le hpow_le, isAdicComplete_iff,
    isHausdorff_iff, isPrecomplete_iff, and_comm]
  have hI_pow_N : ∀ n : ℕ, I ^ n • (⊤ : Submodule R N) =
      Ideal.ofList (r :: xs) ^ n • (⊤ : Submodule R N) := by
    intro n
    dsimp only [I]
    rw [Ideal.ofList_append]
    exact quotSMulTop_smul_eq_of_ann hprev (Ideal.ofList (r :: xs)) n
  let π : N →ₗ[R] QuotSMulTop r N := Submodule.mkQ (r • (⊤ : Submodule R N))
  have himg : ∀ (n : ℕ) (q : QuotSMulTop r N),
      q ∈ I ^ n • (⊤ : Submodule R (QuotSMulTop r N)) →
      ∀ m : N, π m = q →
      ∃ (u : ↥(I ^ n • (⊤ : Submodule R N))) (v : N), m = (u : N) + r • v := by
    intro n q hq m hqm
    have hq' : π m ∈ Submodule.map π (I ^ n • (⊤ : Submodule R N)) := by
      rw [Submodule.map_smul'', Submodule.map_top,
        LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
      exact hqm.symm ▸ hq
    obtain ⟨u, hu, hu_eq⟩ := hq'
    have hdiff : m - u ∈ r • (⊤ : Submodule R N) :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change π (m - u) = 0
        rw [map_sub, hu_eq, sub_self])
    obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hdiff
    refine ⟨⟨u, hu⟩, v, ?_⟩
    rw [hv, add_sub_cancel]
  refine ⟨fun f hf ↦ ?_, fun q hq ↦ ?_⟩
  · have hstep_lift : ∀ (n : ℕ) (y : N), π y = f n →
        ∃ y' : N, π y' = f (n + 1) ∧ y ≡ y' [SMOD (I ^ n • (⊤ : Submodule R N))] := by
      intro n y hy
      obtain ⟨y₁, hy₁⟩ := Submodule.Quotient.mk_surjective _ (f (n + 1))
      change π y₁ = f (n + 1) at hy₁
      have hdiff_q : f n - f (n + 1) ∈ I ^ n • (⊤ : Submodule R (QuotSMulTop r N)) := by
        rw [← SModEq.sub_mem]
        exact hf (Nat.le_succ n)
      rw [← hy, ← hy₁, ← map_sub] at hdiff_q
      have hdiff_img : π (y - y₁) ∈ Submodule.map π (I ^ n • (⊤ : Submodule R N)) := by
        rw [Submodule.map_smul'', Submodule.map_top,
          LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
        exact hdiff_q
      obtain ⟨d, hd, hd_eq⟩ := hdiff_img
      refine ⟨y - d, ?_, ?_⟩
      · have heq : π (y - d) = π y₁ := by
          rw [map_sub, hd_eq, map_sub, sub_sub_cancel]
        exact heq.trans hy₁
      · rw [SModEq.sub_mem, sub_sub_cancel]
        exact hd
    let liftSeq : (n : ℕ) → { y : N // π y = f n } := fun n ↦
      Nat.recOn (motive := fun k ↦ { y : N // π y = f k }) n
        ⟨Classical.choose (Submodule.Quotient.mk_surjective _ (f 0)),
          Classical.choose_spec (Submodule.Quotient.mk_surjective _ (f 0))⟩
        (fun k yk ↦
          ⟨Classical.choose (hstep_lift k yk.1 yk.2),
            (Classical.choose_spec (hstep_lift k yk.1 yk.2)).1⟩)
    have hlift_prop : ∀ n : ℕ, π (liftSeq n).1 = f n := fun n ↦ (liftSeq n).2
    have hlift_step : ∀ n : ℕ,
        (liftSeq n).1 ≡ (liftSeq (n + 1)).1 [SMOD (I ^ n • (⊤ : Submodule R N))] :=
      fun n ↦ (Classical.choose_spec (hstep_lift n (liftSeq n).1 (liftSeq n).2)).2
    have hlift_cauchy : ∀ {m n : ℕ}, m ≤ n →
        (liftSeq m).1 ≡ (liftSeq n).1 [SMOD (I ^ m • (⊤ : Submodule R N))] := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact SModEq.refl _
      | succ k hmk ih =>
        exact ih.trans (SModEq.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hmk))
          (hlift_step k))
    obtain ⟨L, hL⟩ := hNI.prec hlift_cauchy
    refine ⟨π L, fun n ↦ ?_⟩
    rw [← hlift_prop n, SModEq.sub_mem, ← map_sub]
    have hmem_N : (liftSeq n).1 - L ∈ I ^ n • (⊤ : Submodule R N) := by
      rw [← SModEq.sub_mem]
      exact hL n
    have hsub : π ((liftSeq n).1 - L) ∈ Submodule.map π (I ^ n • (⊤ : Submodule R N)) :=
      Submodule.mem_map_of_mem hmem_N
    rwa [Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)] at hsub
  · obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq_mem : ∀ n : ℕ,
        ∃ (u : ↥(I ^ n • (⊤ : Submodule R N))) (v : N), m = (u : N) + r • v := by
      intro n
      have hn : π m ∈ I ^ n • (⊤ : Submodule R (QuotSMulTop r N)) :=
        SModEq.zero.mp (hq n)
      exact himg n (π m) hn m rfl
    choose u v huv using hq_mem
    have hstep_v : ∀ n : ℕ, v (n + 2) - v (n + 1) ∈ I ^ n • (⊤ : Submodule R N) := by
      intro n
      rw [hI_pow_N]
      refine smul_mem_pow_smul_top_of_isWeaklyRegular hreg List.mem_cons_self ?_
      rw [← hI_pow_N (n + 1)]
      have hr_eq : r • (v (n + 2) - v (n + 1)) = (u (n + 1) : N) - (u (n + 2) : N) := by
        have h1 := huv (n + 1)
        have h2 := huv (n + 2)
        have hm1 : (u (n + 1) : N) + r • v (n + 1) = (u (n + 2) : N) + r • v (n + 2) :=
          h1.symm.trans h2
        rw [smul_sub]
        calc
          r • v (n + 2) - r • v (n + 1) =
              ((u (n + 2) : N) + r • v (n + 2)) - (u (n + 2) : N) - r • v (n + 1) := by abel
          _ = ((u (n + 1) : N) + r • v (n + 1)) - (u (n + 2) : N) - r • v (n + 1) := by rw [hm1]
          _ = (u (n + 1) : N) - (u (n + 2) : N) := by abel
      rw [hr_eq]
      exact sub_mem (u (n + 1)).prop
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (n + 1))) (u (n + 2)).prop)
    have hcauchy_v : ∀ {a b : ℕ}, a ≤ b →
        v (a + 1) ≡ v (b + 1) [SMOD (I ^ a • (⊤ : Submodule R N))] := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact SModEq.refl _
      | succ k hak ih =>
        refine ih.trans (SModEq.symm ?_)
        rw [SModEq.sub_mem]
        exact Submodule.smul_mono_left (Ideal.pow_le_pow_right hak) (hstep_v k)
    obtain ⟨L, hL⟩ := hNI.prec hcauchy_v
    have hm_eq : m = r • L := by
      refine sub_eq_zero.mp (hNI.haus (m - r • L) fun n ↦ ?_)
      rw [SModEq.zero]
      have hLv : v (n + 1) - L ∈ I ^ n • (⊤ : Submodule R N) := by
        rw [← SModEq.sub_mem]
        exact hL n
      have h1 : m - r • L = (u (n + 1) : N) + r • (v (n + 1) - L) := by
        rw [huv (n + 1), smul_sub]
        abel
      rw [h1]
      exact add_mem
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)) (u (n + 1)).prop)
        (Submodule.smul_mem _ r hLv)
    rw [hm_eq]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul L r ⊤ trivial)

end CompletionPreservation

/- ### Permutation invariance of regular sequences on complete modules -/

section PermutationInvariance

private theorem isWeaklyRegular_swap_of_isHausdorff {R : Type u} [CommRing R] [IsLocalRing R]
    {N : Type v} [AddCommGroup N] [Module R N]
    (hhaus : IsHausdorff (maximalIdeal R) N)
    {a b : R} (ha : a ∈ maximalIdeal R) (h : IsWeaklyRegular N [a, b]) :
    IsWeaklyRegular N [b, a] := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
  refine ⟨isSMulRegular_iff_right_eq_zero_of_smul.mpr fun m hm ↦ ?_,
    by have h1 := isSMulRegular_quotSMulTop_pow_swap h 1 1; rw [pow_one, pow_one] at h1; exact h1⟩
  refine hhaus.haus m fun n ↦ ?_
  rw [SModEq.zero]
  have hmem : m ∈ Ideal.span ({a ^ n} : Set R) • (⊤ : Submodule R N) := by
    rw [Submodule.ideal_span_singleton_smul]
    refine (Submodule.Quotient.mk_eq_zero _).mp ?_
    refine (isSMulRegular_quotSMulTop_pow h n 1).right_eq_zero_of_smul ?_
    rw [← Submodule.Quotient.mk_smul, pow_one, hm, Submodule.Quotient.mk_zero]
  have hpow : Ideal.span ({a ^ n} : Set R) ≤ maximalIdeal R ^ n := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow ha n
  exact Submodule.smul_mono_left hpow hmem

private lemma isWeaklyRegular_swap_adj_aux {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ (p₁ : List R) {prev : List R} {N : Type v} [AddCommGroup N] [Module R N],
      IsAdicComplete (maximalIdeal R) N →
      (∀ r ∈ prev, ∀ n : N, r • n = 0) →
      ∀ (a b : R) (p₂ : List R),
        (∀ r ∈ prev ++ p₁ ++ [a, b] ++ p₂, r ∈ maximalIdeal R) →
        (Ideal.ofList (prev ++ p₁ ++ [a, b] ++ p₂)).radical = maximalIdeal R →
        IsWeaklyRegular N (p₁ ++ [a, b] ++ p₂) →
        IsWeaklyRegular N (p₁ ++ [b, a] ++ p₂)
  | [], prev, N, _, _, hcomp, _hprev, a, b, p₂, hmem, _hrad, hreg => by
    simp only [List.nil_append] at hreg ⊢
    rw [isWeaklyRegular_append_iff] at hreg ⊢
    have hperm : Ideal.ofList [b, a] = Ideal.ofList [a, b] :=
      congrArg Ideal.span (Set.ext fun z ↦ by simp [or_comm])
    have ha : a ∈ maximalIdeal R := hmem a (by simp)
    refine ⟨isWeaklyRegular_swap_of_isHausdorff hcomp.toIsHausdorff ha hreg.1, ?_⟩
    rw [hperm]
    exact hreg.2
  | r :: p₁, prev, N, _, _, hcomp, hprev, a, b, p₂, hmem, hrad, hreg => by
    have hreg0 : IsWeaklyRegular N (r :: (p₁ ++ [a, b] ++ p₂)) := by
      simpa [List.cons_append, List.append_assoc] using hreg
    rw [List.cons_append, List.cons_append, isWeaklyRegular_cons_iff] at hreg ⊢
    refine ⟨hreg.1, ?_⟩
    have hcomp_q : IsAdicComplete (maximalIdeal R) (QuotSMulTop r N) := by
      refine quotSMulTop_isAdicComplete_of_ann hcomp hprev (xs := p₁ ++ [a, b] ++ p₂) ?_ ?_ hreg0
      · simpa [List.append_assoc] using hmem
      · simpa [List.append_assoc] using hrad
    have hprev_q : ∀ u ∈ prev ++ [r], ∀ q : QuotSMulTop r N, u • q = 0 := by
      intro u hu q
      induction q using Submodule.Quotient.induction_on with | H m =>
      rcases List.mem_append.mp hu with hu_prev | hu_r
      · rw [← Submodule.Quotient.mk_smul, hprev u hu_prev m, Submodule.Quotient.mk_zero]
      · rw [List.mem_singleton] at hu_r
        subst hu_r
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul m u ⊤ trivial
    have hmem_q : ∀ u ∈ (prev ++ [r]) ++ p₁ ++ [a, b] ++ p₂, u ∈ maximalIdeal R := by
      simpa [List.append_assoc] using hmem
    have hrad_q : (Ideal.ofList ((prev ++ [r]) ++ p₁ ++ [a, b] ++ p₂)).radical =
        maximalIdeal R := by
      simpa [List.append_assoc] using hrad
    exact isWeaklyRegular_swap_adj_aux p₁ hcomp_q hprev_q a b p₂ hmem_q hrad_q hreg.2

private lemma isWeaklyRegular_perm_aux {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x y : List R} (hperm : x.Perm y) :
    ∀ {prev : List R} {N : Type v} [AddCommGroup N] [Module R N],
      IsAdicComplete (maximalIdeal R) N →
      (∀ r ∈ prev, ∀ n : N, r • n = 0) →
      (∀ r ∈ prev ++ x, r ∈ maximalIdeal R) →
      (Ideal.ofList (prev ++ x)).radical = maximalIdeal R →
      IsWeaklyRegular N x → IsWeaklyRegular N y := by
  induction hperm with
  | nil => exact fun _ _ _ _ h ↦ h
  | @cons r l₁ l₂ hl ih =>
    intro prev N _ _ hcomp hprev hmem hrad hreg
    have hreg0 := hreg
    rw [isWeaklyRegular_cons_iff] at hreg ⊢
    refine ⟨hreg.1, ?_⟩
    have hcomp_q : IsAdicComplete (maximalIdeal R) (QuotSMulTop r N) :=
      quotSMulTop_isAdicComplete_of_ann hcomp hprev hmem hrad hreg0
    have hprev_q : ∀ u ∈ prev ++ [r], ∀ q : QuotSMulTop r N, u • q = 0 := by
      intro u hu q
      induction q using Submodule.Quotient.induction_on with | H m =>
      rcases List.mem_append.mp hu with hu_prev | hu_r
      · rw [← Submodule.Quotient.mk_smul, hprev u hu_prev m, Submodule.Quotient.mk_zero]
      · rw [List.mem_singleton] at hu_r
        subst hu_r
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul m u ⊤ trivial
    have hmem_q : ∀ u ∈ (prev ++ [r]) ++ l₁, u ∈ maximalIdeal R := by
      simpa [List.append_assoc] using hmem
    have hrad_q : (Ideal.ofList ((prev ++ [r]) ++ l₁)).radical = maximalIdeal R := by
      simpa [List.append_assoc] using hrad
    exact ih hcomp_q hprev_q hmem_q hrad_q hreg.2
  | @swap a b l =>
    intro prev N _ _ hcomp hprev hmem hrad hreg
    have := isWeaklyRegular_swap_adj_aux [] hcomp hprev b a l
      (by simpa using hmem) (by simpa using hrad) (by simpa using hreg)
    simpa using this
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
    intro prev N _ _ hcomp hprev hmem hrad hreg
    have hmem₂ : ∀ r ∈ prev ++ l₂, r ∈ maximalIdeal R := by
      intro r hr
      exact hmem r (by simpa [h₁₂.mem_iff] using hr)
    have hof₂ : Ideal.ofList (prev ++ l₂) = Ideal.ofList (prev ++ l₁) :=
      congrArg Ideal.span (Set.ext fun r ↦ by simp [h₁₂.symm.mem_iff])
    have hrad₂ : (Ideal.ofList (prev ++ l₂)).radical = maximalIdeal R := by
      rw [hof₂, hrad]
    exact ih₂ hcomp hprev hmem₂ hrad₂ (ih₁ hcomp hprev hmem hrad hreg)

private theorem isRegular_perm_of_isAdicComplete {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {N : Type v} [AddCommGroup N] [Module R N]
    (hcomp : IsAdicComplete (maximalIdeal R) N)
    {x y : List R} (hxy : x.Perm y) (hx_mem : ∀ r ∈ x, r ∈ maximalIdeal R)
    (hx_rad : (Ideal.ofList x).radical = maximalIdeal R)
    (hx_reg : IsRegular N x) : IsRegular N y := by
  rw [RingTheory.Sequence.isRegular_iff] at hx_reg ⊢
  have hof : Ideal.ofList y = Ideal.ofList x :=
    congrArg Ideal.span (Set.ext fun r ↦ hxy.symm.mem_iff)
  refine ⟨isWeaklyRegular_perm_aux hxy hcomp (prev := []) (fun _ hr ↦ by simp at hr)
    (by simpa using hx_mem) (by simpa using hx_rad) hx_reg.1, ?_⟩
  rw [hof]
  exact hx_reg.2

end PermutationInvariance

/- ### Prime avoidance induction and Bartijn-Strooker balancing theorem -/

section PrimeAvoidanceAndBalancing

private lemma not_maximalIdeal_le_of_mem_minimalPrimes_lt {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {xs : List R} (hlt : (xs.length : WithBot ℕ∞) < ringKrullDim R)
    {P : Ideal R} (hP : P ∈ (Ideal.ofList xs).minimalPrimes) :
    ¬ maximalIdeal R ≤ P := by
  intro hle
  have hPmax : P = maximalIdeal R := le_antisymm (le_maximalIdeal hP.1.1.ne_top) hle
  subst hPmax
  have hht := (Ideal.ofList xs).height_le_spanRank_toENat_of_mem_minimalPrimes (maximalIdeal R) hP
  have hfg : (Ideal.ofList xs).spanRank.toENat = (Ideal.ofList xs).spanFinrank := by
    rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr (IsNoetherian.noetherian _), map_natCast]
  have hbound : (maximalIdeal R).height ≤ xs.length :=
    (hht.trans_eq hfg).trans
      (Nat.cast_le.mpr (spanFinrank_span_list_le_length xs))
  have hdim_le : ringKrullDim R ≤ xs.length := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr hbound
  exact not_lt_of_ge hdim_le hlt

private lemma isSystemOfParameters_append_singleton_of_avoid {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] {d : ℕ} {xs : List R} {x₁ z : R}
    (hx_sop : IsSystemOfParameters R (xs ++ [x₁])) (hxlen : xs.length = d)
    (hz_mem : z ∈ maximalIdeal R)
    (hz_avoid : ∀ P ∈ (Ideal.ofList xs).minimalPrimes, z ∉ P) :
    IsSystemOfParameters R (xs ++ [z]) := by
  rw [isSystemOfParameters_iff_radical_and_length_le]
  have hdim : ringKrullDim R = (d + 1 : ℕ) := by
    simpa [hxlen, List.length_append, List.length_singleton] using
      hx_sop.length_eq.symm
  refine ⟨le_antisymm ?_ ?_, by simp [hxlen, hdim]⟩
  · refine (maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr ?_
    rw [Ideal.ofList_append, Ideal.ofList_singleton, sup_le_iff, Ideal.span_singleton_le_iff_mem]
    refine ⟨?_, hz_mem⟩
    exact le_trans (by rw [Ideal.ofList_append]; exact le_sup_left)
      (ofList_le_maximalIdeal hx_sop)
  · rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q ⟨hQ_le, hQ_prime⟩ ↦ ?_
    by_contra hnot
    have hQ_lt : Q < maximalIdeal R :=
      lt_of_le_of_ne (le_maximalIdeal hQ_prime.ne_top) fun hEq ↦ hnot hEq.ge
    have hxs_le : Ideal.ofList xs ≤ Q :=
      le_trans (by rw [Ideal.ofList_append]; exact le_sup_left) hQ_le
    obtain ⟨P, hP_min, hPQ⟩ := Ideal.exists_minimalPrimes_le hxs_le
    have hz_in_Q : z ∈ Q := by
      refine hQ_le ?_
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self z)
    have hP_lt_Q : P < Q := lt_of_le_of_ne hPQ fun hEq ↦ hz_avoid P hP_min (hEq ▸ hz_in_Q)
    have : P.IsPrime := hP_min.1.1
    let π := Ideal.Quotient.mk P
    have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hloc : IsLocalRing (R ⧸ P) := IsLocalRing.of_surjective' π hsurj
    have hnoeth : IsNoetherianRing (R ⧸ P) := isNoetherianRing_of_surjective R _ π hsurj
    have hrad_q : (Ideal.ofList [π x₁]).radical = maximalIdeal (R ⧸ P) := by
      have hx₁m : x₁ ∈ maximalIdeal R := hx_sop.mem_maximalIdeal (by simp)
      refine le_antisymm ?_ ?_
      · rw [Ideal.ofList_singleton]
        refine (maximalIdeal.isMaximal (R ⧸ P)).isPrime.isRadical.radical_le_iff.mpr ?_
        rw [Ideal.span_singleton_le_iff_mem, ← IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
        exact Ideal.mem_map_of_mem π hx₁m
      · rw [← IsLocalRing.map_maximalIdeal_of_surjective π hsurj, Ideal.map_le_iff_le_comap]
        intro a ha
        have ha' : a ∈ (Ideal.ofList (xs ++ [x₁])).radical :=
          hx_sop.radical_eq ▸ ha
        obtain ⟨k, hk⟩ := ha'
        rw [Ideal.mem_comap, Ideal.mem_radical_iff]
        refine ⟨k, ?_⟩
        rw [← _root_.map_pow, Ideal.ofList_singleton]
        have hmap : Ideal.map π (Ideal.ofList (xs ++ [x₁])) = Ideal.span {π x₁} := by
          have hxs0 : Ideal.map π (Ideal.ofList xs) = ⊥ := by
            rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
            exact fun u hu ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hP_min.1.2 hu)
          rw [Ideal.ofList_append, Ideal.ofList_singleton, Ideal.map_sup, hxs0, bot_sup_eq,
            Ideal.map_span, Set.image_singleton]
        rw [← hmap]
        exact Ideal.mem_map_of_mem π hk
    have hdim_le : ringKrullDim (R ⧸ P) ≤ 1 := by
      simpa using ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hrad_q
    have hp0 : Ideal.map π P = ⊥ := by
      rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
      exact fun u hu ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hu
    have hP_le_Q : P ≤ Q := hPQ
    have hP_le_m : P ≤ maximalIdeal R := hPQ.trans hQ_lt.le
    have hQ_map_prime : (Ideal.map π Q).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hP_le_Q
    have hm_map_prime : (Ideal.map π (maximalIdeal R)).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hP_le_m
    have hbot_lt_Q : (⊥ : Ideal (R ⧸ P)) < Ideal.map π Q := by
      rw [← hp0]
      refine (Ideal.map_mono hP_le_Q).lt_of_ne fun heq ↦ hP_lt_Q.ne ?_
      have h1 := congrArg (Ideal.comap π) heq
      rwa [Ideal.comap_map_mk le_rfl, Ideal.comap_map_mk hP_le_Q] at h1
    have hQ_lt_m : Ideal.map π Q < Ideal.map π (maximalIdeal R) := by
      refine (Ideal.map_mono hQ_lt.le).lt_of_ne fun heq ↦ hQ_lt.ne ?_
      have h1 := congrArg (Ideal.comap π) heq
      rwa [Ideal.comap_map_mk hP_le_Q, Ideal.comap_map_mk hP_le_m] at h1
    let s : LTSeries (PrimeSpectrum (R ⧸ P)) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨Ideal.map π Q, hQ_map_prime⟩,
          ⟨Ideal.map π (maximalIdeal R), hm_map_prime⟩]
        step := fun i ↦ by
          fin_cases i
          · exact hbot_lt_Q
          · exact hQ_lt_m }
    have htwo_le : (2 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) :=
      Order.le_krullDim_iff.mpr ⟨s, rfl⟩
    exact not_lt_of_ge hdim_le (lt_of_lt_of_le (by decide) htwo_le)

private lemma isRegular_append_swap_last {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {N : Type v} [AddCommGroup N] [Module R N]
    {xs : List R} {x₁ z : R}
    (hx_sop : IsSystemOfParameters R (xs ++ [x₁]))
    (hx_reg : IsRegular N (xs ++ [x₁]))
    (hz_sop : IsSystemOfParameters R (xs ++ [z])) :
    IsRegular N (xs ++ [z]) := by
  have hm_ne : maximalIdeal R • (⊤ : Submodule R N) ≠ ⊤ :=
    Module.smul_top_ne_top_of_isRegular hx_sop hx_reg
  rw [isRegular_append_iff] at hx_reg
  have hx₁_reg : IsSMulRegular (N ⧸ (Ideal.ofList xs • (⊤ : Submodule R N))) x₁ :=
    ((RingTheory.Sequence.isRegular_cons_iff _ x₁ []).mp hx_reg.2).1
  have hx₁_rad : x₁ ∈ (Ideal.ofList (xs ++ [z])).radical := by
    rw [hz_sop.radical_eq]
    exact hx_sop.mem_maximalIdeal (by simp)
  obtain ⟨k, hk⟩ := hx₁_rad
  rw [Ideal.ofList_append, Ideal.ofList_singleton, Submodule.mem_sup] at hk
  obtain ⟨u, hu, w, hw, hsum⟩ := hk
  rw [Ideal.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  have hz_reg : IsSMulRegular (N ⧸ (Ideal.ofList xs • (⊤ : Submodule R N))) z := by
    refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun q hq ↦ ?_
    refine (hx₁_reg.pow k).right_eq_zero_of_smul ?_
    have huq : u • q = 0 := by
      induction q using Submodule.Quotient.induction_on with | H m =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hu Submodule.mem_top
    rw [← hsum, add_smul, huq, zero_add, mul_smul, smul_comm z c, hq, smul_zero]
  rw [RingTheory.Sequence.isRegular_iff]
  refine ⟨(isWeaklyRegular_append_iff N xs [z]).mpr
    ⟨hx_reg.1.toIsWeaklyRegular, (isWeaklyRegular_singleton_iff _ z).mpr hz_reg⟩, ?_⟩
  intro htop
  exact hm_ne (top_le_iff.mp
    (htop.le.trans (Submodule.smul_mono_left (ofList_le_maximalIdeal hz_sop))))

private theorem bartijnStrooker_aux :
    ∀ (d : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      {N : Type v} [AddCommGroup N] [Module R N],
      IsAdicComplete (maximalIdeal R) N →
      (x y : List R) → x.length = d → y.length = d →
      IsSystemOfParameters R x → IsSystemOfParameters R y →
      IsRegular N x → IsRegular N y
  | 0, R, _, _, _, N, _, _, _, x, y, hxlen, ylen, _, _, hx_reg => by
    have hxn : x = [] := List.length_eq_zero_iff.mp hxlen
    have hyn : y = [] := List.length_eq_zero_iff.mp ylen
    subst hxn hyn
    exact hx_reg
  | d + 1, R, _, _, _, N, _, _, hcomp, x, y, hxlen, hy_len, hx_sop, hy_sop, hx_reg => by
    have hx_ne : x ≠ [] := List.ne_nil_of_length_eq_add_one hxlen
    have hy_ne : y ≠ [] := List.ne_nil_of_length_eq_add_one hy_len
    let xs := x.dropLast
    let x₁ := x.getLast hx_ne
    have hx_eq : xs ++ [x₁] = x := List.dropLast_append_getLast hx_ne
    have hxs_len : xs.length = d := by
      have := congrArg List.length hx_eq
      rw [List.length_append, List.length_singleton, hxlen] at this
      omega
    let ys := y.dropLast
    let y₁ := y.getLast hy_ne
    have hy_eq : ys ++ [y₁] = y := List.dropLast_append_getLast hy_ne
    have hys_len : ys.length = d := by
      have := congrArg List.length hy_eq
      rw [List.length_append, List.length_singleton, hy_len] at this
      omega
    rw [← hx_eq] at hx_sop hx_reg
    rw [← hy_eq] at hy_sop ⊢
    have hfin : ((Ideal.ofList xs).minimalPrimes ∪ (Ideal.ofList ys).minimalPrimes).Finite :=
      Set.Finite.union (Ideal.finite_minimalPrimes_of_isNoetherianRing R _)
        (Ideal.finite_minimalPrimes_of_isNoetherianRing R _)
    let S : Finset (Ideal R) := hfin.toFinset
    have hdim : ringKrullDim R = (d + 1 : ℕ) := by
      simpa [hxs_len, List.length_append, List.length_singleton] using
        hx_sop.length_eq.symm
    have hxs_lt : (xs.length : WithBot ℕ∞) < ringKrullDim R := by
      rw [hxs_len, hdim]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
    have hys_lt : (ys.length : WithBot ℕ∞) < ringKrullDim R := by
      rw [hys_len, hdim]
      exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self d))
    have hno_le : ¬ ∃ P ∈ S, maximalIdeal R ≤ P := by
      rintro ⟨P, hPS, hle⟩
      rw [Set.Finite.mem_toFinset] at hPS
      rcases hPS with hPx | hPy
      · exact not_maximalIdeal_le_of_mem_minimalPrimes_lt hxs_lt hPx hle
      · exact not_maximalIdeal_le_of_mem_minimalPrimes_lt hys_lt hPy hle
    have hnot_sub : ¬ (maximalIdeal R : Set R) ⊆ ⋃ P ∈ S, (P : Set R) := by
      intro hsub
      apply hno_le
      refine (Ideal.subset_union_prime (⊥ : Ideal R) (⊥ : Ideal R) fun P hP _ _ ↦ ?_).mp hsub
      rw [Set.Finite.mem_toFinset] at hP
      exact hP.elim (fun h ↦ h.1.1) (fun h ↦ h.1.1)
    obtain ⟨z, hz_mem, hz_not⟩ := Set.not_subset.mp hnot_sub
    have hz_avoid : ∀ P ∈ S, z ∉ P := by
      intro P hP hzP
      exact hz_not (Set.mem_iUnion₂.mpr ⟨P, hP, hzP⟩)
    have hz_avoid_x : ∀ P ∈ (Ideal.ofList xs).minimalPrimes, z ∉ P :=
      fun P hP ↦ hz_avoid P (hfin.mem_toFinset.mpr (Or.inl hP))
    have hz_avoid_y : ∀ P ∈ (Ideal.ofList ys).minimalPrimes, z ∉ P :=
      fun P hP ↦ hz_avoid P (hfin.mem_toFinset.mpr (Or.inr hP))
    have hxz_sop : IsSystemOfParameters R (xs ++ [z]) :=
      isSystemOfParameters_append_singleton_of_avoid hx_sop hxs_len hz_mem hz_avoid_x
    have hyz_sop : IsSystemOfParameters R (ys ++ [z]) :=
      isSystemOfParameters_append_singleton_of_avoid hy_sop hys_len hz_mem hz_avoid_y
    have hxz_reg : IsRegular N (xs ++ [z]) :=
      isRegular_append_swap_last hx_sop hx_reg hxz_sop
    have hzx_perm : (xs ++ [z]).Perm (z :: xs) := List.perm_append_comm (l₁ := xs) (l₂ := [z])
    have hzx_reg : IsRegular N (z :: xs) :=
      isRegular_perm_of_isAdicComplete hcomp hzx_perm
        (fun r hr ↦ hxz_sop.mem_maximalIdeal hr) hxz_sop.radical_eq hxz_reg
    have hzx_sop : IsSystemOfParameters R (z :: xs) :=
      (isSystemOfParameters_perm hzx_perm).mp hxz_sop
    have hzy_perm : (ys ++ [z]).Perm (z :: ys) := List.perm_append_comm (l₁ := ys) (l₂ := [z])
    have hzy_sop : IsSystemOfParameters R (z :: ys) :=
      (isSystemOfParameters_perm hzy_perm).mp hyz_sop
    let π := Ideal.Quotient.mk (Ideal.span ({z} : Set R))
    have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hz_ne_top : Ideal.span ({z} : Set R) ≠ ⊤ := by
      intro h
      apply (maximalIdeal.isMaximal R).ne_top
      refine top_le_iff.mp (h ▸ ?_)
      rw [Ideal.span_singleton_le_iff_mem]
      exact hz_mem
    have : Nontrivial (R ⧸ Ideal.span ({z} : Set R)) :=
      Ideal.Quotient.nontrivial_iff.mpr hz_ne_top
    have : IsLocalRing (R ⧸ Ideal.span ({z} : Set R)) :=
      IsLocalRing.of_surjective' π hsurj
    have : IsNoetherianRing (R ⧸ Ideal.span ({z} : Set R)) :=
      isNoetherianRing_of_surjective R _ π hsurj
    have hcomp_q : IsAdicComplete (maximalIdeal (R ⧸ Ideal.span ({z} : Set R)))
        (QuotSMulTop z N) := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
      change IsAdicComplete
        ((maximalIdeal R).map (algebraMap R (R ⧸ Ideal.span ({z} : Set R)))) (QuotSMulTop z N)
      rw [IsAdicComplete.map_algebraMap_iff]
      refine quotSMulTop_isAdicComplete_of_ann hcomp (prev := []) (fun _ hr ↦ by simp at hr)
        (fun r hr ↦ hzx_sop.mem_maximalIdeal hr) hzx_sop.radical_eq
        hzx_reg.toIsWeaklyRegular
    have hxs_q_sop : IsSystemOfParameters (R ⧸ Ideal.span ({z} : Set R)) (xs.map π) :=
      map_quotientMk_of_cons hzx_sop
    have hxs_q_reg : IsRegular (QuotSMulTop z N) (xs.map π) :=
      ((isRegular_cons_iff' N z xs).mp hzx_reg).2
    have hys_q_sop : IsSystemOfParameters (R ⧸ Ideal.span ({z} : Set R)) (ys.map π) :=
      map_quotientMk_of_cons hzy_sop
    have hys_q_reg : IsRegular (QuotSMulTop z N) (ys.map π) :=
      bartijnStrooker_aux d hcomp_q (xs.map π) (ys.map π)
        (by rw [List.length_map, hxs_len]) (by rw [List.length_map, hys_len])
        hxs_q_sop hys_q_sop hxs_q_reg
    have hzy_reg : IsRegular N (z :: ys) := by
      rw [isRegular_cons_iff']
      exact ⟨((isRegular_cons_iff N z xs).mp hzx_reg).1, hys_q_reg⟩
    have hyz_reg : IsRegular N (ys ++ [z]) :=
      isRegular_perm_of_isAdicComplete hcomp hzy_perm.symm
        (fun r hr ↦ hzy_sop.mem_maximalIdeal hr) hzy_sop.radical_eq hzy_reg
    exact isRegular_append_swap_last hyz_sop hyz_reg hy_sop

private theorem isBalancedBigCohenMacaulay_of_isAdicComplete
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    (hcomp : IsAdicComplete (maximalIdeal R) M)
    {x : List R} (hx_sop : IsSystemOfParameters R x) (hx_reg : IsRegular M x) :
    Module.IsBalancedBigCohenMacaulay R M := by
  refine ⟨Module.smul_top_ne_top_of_isRegular hx_sop hx_reg, fun y hy ↦ ?_⟩
  have hlen : x.length = y.length := by
    exact Nat.cast_injective (WithBot.coe_injective (hx_sop.length_eq.trans hy.length_eq.symm))
  exact bartijnStrooker_aux y.length hcomp x y hlen rfl hx_sop hy hx_reg

theorem main :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H4 := by
  intro B _ _ _ C _ _ x hx_sop hreg
  refine ⟨AdicCompletion (maximalIdeal B) C, inferInstance, inferInstance, ?_⟩
  have hx_le : Ideal.ofList x ≤ maximalIdeal B := ofList_le_maximalIdeal hx_sop
  obtain ⟨k, hk⟩ := (Ideal.ofList x).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  rw [hx_sop.radical_eq] at hk
  have hpow_le : maximalIdeal B ^ max k 1 ≤ Ideal.ofList x :=
    (Ideal.pow_le_pow_right (le_max_left k 1)).trans hk
  have hne : max k 1 ≠ 0 := by omega
  have hxhat_reg : IsRegular (AdicCompletion (Ideal.ofList x) C) x :=
    isRegular_adicCompletion hreg
  let e : AdicCompletion (Ideal.ofList x) C ≃ₗ[B] AdicCompletion (maximalIdeal B) C :=
    adicCompletionEquivOfLePowLe hne hx_le hpow_le
  have hmhat_reg : IsRegular (AdicCompletion (maximalIdeal B) C) x :=
    (e.isRegular_congr x).mp hxhat_reg
  have hcomp : IsAdicComplete (maximalIdeal B) (AdicCompletion (maximalIdeal B) C) :=
    AdicCompletion.isAdicComplete (IsNoetherian.noetherian (maximalIdeal B))
  exact isBalancedBigCohenMacaulay_of_isAdicComplete hcomp hx_sop hmhat_reg

end PrimeAvoidanceAndBalancing

end BartijnStrookerProof

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H4 :=
  BartijnStrookerProof.main
