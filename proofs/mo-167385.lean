import OMAStatements.S_mo_167385

section CMBase

open scoped BigOperators Classical Pointwise
open Ideal RingTheory.Sequence OMA.S_mo_167385

namespace MO167385

/-! ## Section 1: Depth Bounds and Kaplansky's Equal-Length Theorem -/

lemma isSMulRegular_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a : R} (ha : IsSMulRegular M a) {x : M} (hx : a • x = 0) : x = 0 :=
  ha (by dsimp only; rw [hx, smul_zero])

lemma exists_annihilator_eq_of_mem_associatedPrimes {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    p.IsPrime ∧ ∃ x : M, x ≠ 0 ∧ ∀ r : R, r • x = 0 ↔ r ∈ p := by
  obtain ⟨hprime, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p M).mp hp
  refine ⟨hprime, f 1, ?_, fun r => ?_⟩
  · intro h0
    have h10 : (1 : R ⧸ p) = 0 := hf (by rw [h0, map_zero])
    exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem p (Ideal.Quotient.eq_zero_iff_mem.mp h10) isUnit_one)
  · have hrf : r • f 1 = f (Ideal.Quotient.mk p r) := by
      rw [← map_smul]; congr 1
      change r • (Ideal.Quotient.mk p 1) = Ideal.Quotient.mk p r
      rw [Algebra.smul_def, map_one, mul_one]; rfl
    rw [hrf, ← map_zero f, hf.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

lemma withBot_enat_iSup_add_one_le {ι : Type*} {f : ι → ℕ} {B : WithBot ℕ∞}
    (h : ∀ i : ι, ((f i : ℕ) : WithBot ℕ∞) + 1 ≤ B) :
    (⨆ i : ι, ((f i : ℕ) : WithBot ℕ∞)) + 1 ≤ B := by
  cases hS : (⨆ i : ι, ((f i : ℕ) : WithBot ℕ∞)) with
  | bot => exact bot_le
  | coe a =>
    cases a with
    | top =>
      cases hB : B with
      | bot =>
        exfalso
        have hne : Nonempty ι := by
          by_contra hempty; rw [not_nonempty_iff] at hempty
          rw [iSup_of_empty] at hS; cases hS
        obtain ⟨i⟩ := hne
        have hi := h i; rw [hB] at hi
        exact not_le_of_gt (WithBot.bot_lt_coe ((f i + 1 : ℕ) : ℕ∞)) (by simp at hi)
      | coe b =>
        cases b with
        | top => exact le_rfl
        | coe m =>
          exfalso
          have hle : (⨆ i : ι, ((f i : ℕ) : WithBot ℕ∞)) ≤ ((m : ℕ) : WithBot ℕ∞) := by
            refine iSup_le fun i => ?_
            have hi := h i; rw [hB] at hi
            have hnat : f i + 1 ≤ m := by exact_mod_cast hi
            exact_mod_cast (show f i ≤ m by omega)
          rw [hS] at hle
          exact not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top m)) hle
    | coe k =>
      have hne : Nonempty ι := by
        by_contra hempty; rw [not_nonempty_iff] at hempty
        rw [iSup_of_empty] at hS; cases hS
      obtain ⟨i, hi⟩ : ∃ i : ι, k ≤ f i := by
        by_contra hall; push Not at hall
        cases k with
        | zero =>
          obtain ⟨i⟩ := hne
          exact Nat.not_lt_zero (f i) (hall i)
        | succ k' =>
          have hle : (⨆ i : ι, ((f i : ℕ) : WithBot ℕ∞)) ≤ ((k' : ℕ) : WithBot ℕ∞) :=
            iSup_le fun i => by exact_mod_cast (show f i ≤ k' by have := hall i; omega)
          rw [hS] at hle
          have hnat : k' + 1 ≤ k' := by exact_mod_cast hle
          omega
      have h1 : (((k : ℕ) : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((f i : ℕ) : WithBot ℕ∞) + 1 :=
        add_le_add (by exact_mod_cast hi : (((k : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ((f i : ℕ) : WithBot ℕ∞)) le_rfl
      exact h1.trans (h i)

lemma ringKrullDim_quotient_add_one_le_of_lt {R : Type*} [CommRing R]
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (hpq : p < q) :
    ringKrullDim (R ⧸ q) + 1 ≤ ringKrullDim (R ⧸ p) := by
  rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
  refine withBot_enat_iSup_add_one_le fun s => ?_
  let f : Fin (s.length + 1 + 1) → PrimeSpectrum (R ⧸ p) := fun i =>
    Fin.cases
      ⟨⊥, Ideal.isPrime_bot⟩
      (fun j =>
        let P : Ideal R := Ideal.comap (Ideal.Quotient.mk q) (s j).asIdeal
        have hP_prime : P.IsPrime := Ideal.comap_isPrime _ _
        have hqP : q ≤ P := fun x hx => by
          show Ideal.Quotient.mk q x ∈ (s j).asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact (s j).asIdeal.zero_mem
        have hpP : p ≤ P := hpq.le.trans hqP
        ⟨Ideal.map (Ideal.Quotient.mk p) P,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
            (by rw [Ideal.mk_ker]; exact hpP)⟩)
      i
  have hf_strict : StrictMono f := by
    intro i₁ i₂ hlt
    refine Fin.cases (motive := fun i₁ => ∀ i₂, i₁ < i₂ → f i₁ < f i₂) ?_ ?_ i₁ i₂ hlt
    · intro i₂ hlt2
      cases i₂ using Fin.cases with
      | zero => exact absurd hlt2 (lt_irrefl _)
      | succ j =>
        change (⊥ : Ideal (R ⧸ p)) < (f j.succ).asIdeal
        rw [bot_lt_iff_ne_bot]
        obtain ⟨a, haq, hap⟩ := SetLike.exists_of_lt hpq
        intro hbot
        have hmem : Ideal.Quotient.mk p a ∈ (f j.succ).asIdeal := by
          dsimp [f]
          refine Ideal.mem_map_of_mem _ ?_
          show Ideal.Quotient.mk q a ∈ (s j).asIdeal
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr haq]; exact (s j).asIdeal.zero_mem
        rw [hbot] at hmem
        exact hap (Ideal.Quotient.eq_zero_iff_mem.mp hmem)
    · intro j₁ i₂ hlt2
      cases i₂ using Fin.cases with
      | zero => exact absurd hlt2 (Nat.not_lt_zero _)
      | succ j₂ =>
        have hj : j₁ < j₂ := Fin.succ_lt_succ_iff.mp hlt2
        have hs : (s j₁).asIdeal < (s j₂).asIdeal := s.strictMono hj
        change (f j₁.succ).asIdeal < (f j₂.succ).asIdeal
        dsimp only [f, Fin.cases_succ]
        rw [SetLike.lt_iff_le_and_exists]
        constructor
        · refine Ideal.map_mono (Ideal.comap_mono hs.le)
        · obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt hs
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          refine ⟨Ideal.Quotient.mk p x, Ideal.mem_map_of_mem _ hy2, ?_⟩
          intro hmem
          rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective] at hmem
          rcases hmem with ⟨z, hz, hzx⟩
          have hsub : x - z ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hzx, sub_self])
          have hsub_q : Ideal.Quotient.mk q (x - z) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hpq.le hsub)
          have hqx : Ideal.Quotient.mk q x = Ideal.Quotient.mk q z := sub_eq_zero.mp (by rwa [← map_sub])
          exact hy1 (by rw [hqx]; exact hz)
  let s' : LTSeries (PrimeSpectrum (R ⧸ p)) := ⟨s.length + 1, f, fun i => hf_strict i.castSucc_lt_succ⟩
  have hle : ((s.length : ℕ) : WithBot ℕ∞) + 1 ≤ ((s'.length : ℕ) : WithBot ℕ∞) := by
    show ((s.length : ℕ) : WithBot ℕ∞) + 1 ≤ ((s.length + 1 : ℕ) : WithBot ℕ∞)
    norm_cast
  exact hle.trans (le_iSup (fun t : LTSeries (PrimeSpectrum (R ⧸ p)) => (t.length : WithBot ℕ∞)) s')

lemma length_le_ringKrullDim_quotient_of_mem_associatedPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (l : List R) (hlm : ∀ r ∈ l, r ∈ IsLocalRing.maximalIdeal R) :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M],
      IsRegular M l →
      ∀ p ∈ associatedPrimes R M, (l.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  induction l with
  | nil =>
    intro M _ _ _ _ p hp
    have : p.IsPrime := hp.1
    have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.ne_top
    simpa using ringKrullDim_nonneg_of_nontrivial (R := R ⧸ p)
  | cons a l' ih =>
    intro M _ _ _ hreg p hp
    have ha_mem : a ∈ IsLocalRing.maximalIdeal R := hlm a (List.mem_cons_self ..)
    have hl'_mem : ∀ r ∈ l', r ∈ IsLocalRing.maximalIdeal R := fun r hr =>
      hlm r (List.mem_cons_of_mem a hr)
    rw [isRegular_cons_iff] at hreg
    obtain ⟨ha_reg, hl'_reg⟩ := hreg
    obtain ⟨hp_prime, x, hx_ne, hpx⟩ := exists_annihilator_eq_of_mem_associatedPrimes hp
    have ha_not_p : a ∉ p := fun hap => hx_ne (isSMulRegular_eq_zero ha_reg ((hpx a).mpr hap))
    let N : Submodule R M :=
      { carrier := { m : M | ∀ r ∈ p, r • m = 0 }
        add_mem' := fun hm₁ hm₂ r hr => by rw [smul_add, hm₁ r hr, hm₂ r hr, add_zero]
        zero_mem' := fun r _ => smul_zero r
        smul_mem' := fun c m hm r hr => by rw [smul_comm, hm r hr, smul_zero] }
    have hxN : x ∈ N := fun r hr => (hpx r).mpr hr
    have hN_ne : N ≠ ⊥ := fun hbot => hx_ne (show x ∈ (⊥ : Submodule R M) from hbot ▸ hxN)
    have hN_not_le : ¬ (N ≤ a • (⊤ : Submodule R M)) := by
      intro hle
      have hN_le_aN : N ≤ Ideal.span {a} • N := by
        intro m hm
        rcases hle hm with ⟨y, -, rfl⟩
        have hyN : y ∈ N := fun r hr =>
          isSMulRegular_eq_zero ha_reg (by rw [smul_comm]; exact hm r hr)
        rw [Submodule.ideal_span_singleton_smul]
        exact ⟨y, hyN, rfl⟩
      have hjac : Ideal.span {a} ≤ (⊥ : Ideal R).jacobson := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
        exact ha_mem
      exact hN_ne (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {a}) N
        (IsNoetherian.noetherian N) hN_le_aN hjac)
    let Q := QuotSMulTop a M
    let K : Submodule R Q := N.map (Submodule.mkQ (a • (⊤ : Submodule R M)))
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      apply hN_not_le
      intro m hm
      have : Submodule.mkQ (a • (⊤ : Submodule R M)) m ∈ (⊥ : Submodule R Q) :=
        hbot ▸ Submodule.mem_map_of_mem hm
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    have : Nontrivial K := by
      obtain ⟨k, hkK, hkne⟩ : ∃ k ∈ K, k ≠ 0 := by
        by_contra hall; push Not at hall
        exact hK_ne (eq_bot_iff.mpr hall)
      exact ⟨⟨⟨k, hkK⟩, 0, fun h => hkne (congrArg Subtype.val h)⟩⟩
    obtain ⟨q, hqK⟩ := associatedPrimes.nonempty R K
    have hqQ : q ∈ associatedPrimes R Q :=
      associatedPrimes.subset_of_injective K.injective_subtype hqK
    obtain ⟨hq_prime, ⟨k0, hk0K⟩, _, hqk0⟩ := exists_annihilator_eq_of_mem_associatedPrimes hqK
    have hp_le_q : p ≤ q := by
      intro r hr
      rw [← hqk0]
      apply Subtype.ext
      rcases hk0K with ⟨m, hmN, rfl⟩
      change Submodule.mkQ _ (r • m) = 0
      rw [hmN r hr, map_zero]
    have ha_mem_q : a ∈ q := by
      rw [← hqk0]
      apply Subtype.ext
      rcases hk0K with ⟨m, -, rfl⟩
      change Submodule.mkQ _ (a • m) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨m, Submodule.mem_top, rfl⟩
    have hpq : p < q := lt_of_le_of_ne hp_le_q fun heq => ha_not_p (heq ▸ ha_mem_q)
    have hdim_lt := ringKrullDim_quotient_add_one_le_of_lt hpq
    have : IsNoetherian R Q := isNoetherian_quotient _
    have hih := ih hl'_mem hl'_reg q hqQ
    calc ((a :: l').length : WithBot ℕ∞) = (l'.length : WithBot ℕ∞) + 1 := by
          simp only [List.length_cons]; norm_cast
      _ ≤ ringKrullDim (R ⧸ q) + 1 := add_le_add hih le_rfl
      _ ≤ ringKrullDim (R ⧸ p) := hdim_lt

lemma length_le_ringKrullDim_of_isRegular
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {l : List R} (hlm : ∀ r ∈ l, r ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsRegular R l) :
    (l.length : WithBot ℕ∞) ≤ ringKrullDim R := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R R
  exact (length_le_ringKrullDim_quotient_of_mem_associatedPrimes l hlm hreg p hp).trans
    (ringKrullDim_le_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective)

def IsMaximalRegularInMax {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] (l : List R) : Prop :=
  IsRegular M l ∧ (∀ r ∈ l, r ∈ IsLocalRing.maximalIdeal R) ∧
    ∀ r ∈ IsLocalRing.maximalIdeal R, ¬ IsSMulRegular (M ⧸ (Ideal.ofList l • (⊤ : Submodule R M))) r

lemma not_isRegular_two_of_maximal_one {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    {a b₁ b₂ : R}
    (ha_reg : IsSMulRegular M a)
    (ha_max : ∀ r ∈ IsLocalRing.maximalIdeal R, ¬ IsSMulRegular (QuotSMulTop a M) r)
    (hb₁ : b₁ ∈ IsLocalRing.maximalIdeal R) (hb₂ : b₂ ∈ IsLocalRing.maximalIdeal R)
    (hb_reg : IsRegular M [b₁, b₂]) : False := by
  have : IsNoetherian R (QuotSMulTop a M) := isNoetherian_quotient _
  have hsub : (IsLocalRing.maximalIdeal R : Set R) ⊆
      ⋃ p ∈ associatedPrimes R (QuotSMulTop a M), (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    intro r hr
    have hnot := ha_max r hr
    unfold IsSMulRegular Function.Injective at hnot
    push Not at hnot
    obtain ⟨x, y, hxy, hne⟩ := hnot
    exact ⟨x - y, sub_ne_zero.mpr hne, by rw [smul_sub, hxy, sub_self]⟩
  have hfin : (associatedPrimes R (QuotSMulTop a M)).Finite :=
    associatedPrimes.finite R (QuotSMulTop a M)
  let s : Finset (Ideal R) := hfin.toFinset
  have hsub' : (IsLocalRing.maximalIdeal R : Set R) ⊆ ⋃ p ∈ (s : Set (Ideal R)), (p : Set R) := by
    intro r hr
    rcases Set.mem_iUnion₂.mp (hsub hr) with ⟨p, hp, hrp⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hfin.mem_toFinset.mpr hp, hrp⟩
  obtain ⟨p, hps, hm_le_p⟩ := (Ideal.subset_union_prime (s := s) (f := id) ⊥ ⊥
    (fun q hq _ _ => (hfin.mem_toFinset.mp hq).1)).mp hsub'
  have hp_ass : p ∈ associatedPrimes R (QuotSMulTop a M) := hfin.mem_toFinset.mp hps
  obtain ⟨_, ybar, hybar_ne, hpy⟩ := exists_annihilator_eq_of_mem_associatedPrimes hp_ass
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
  have hy_not : y ∉ a • (⊤ : Submodule R M) := fun hy =>
    hybar_ne ((Submodule.Quotient.mk_eq_zero _).mpr hy)
  have hkill : ∀ r ∈ IsLocalRing.maximalIdeal R, r • y ∈ a • (⊤ : Submodule R M) := fun r hr =>
    (Submodule.Quotient.mk_eq_zero _).mp ((hpy r).mpr (hm_le_p hr))
  rcases hkill b₁ hb₁ with ⟨z, -, hz⟩
  rcases hkill b₂ hb₂ with ⟨w, -, hw⟩
  change a • z = b₁ • y at hz
  change a • w = b₂ • y at hw
  rw [isRegular_cons_iff, isRegular_cons_iff] at hb_reg
  obtain ⟨hb₁_reg, hb₂_reg, -⟩ := hb_reg
  have h1 : a • (b₂ • z) = a • (b₁ • w) := by
    calc a • (b₂ • z) = b₂ • (a • z) := smul_comm a b₂ z
      _ = b₂ • (b₁ • y) := by rw [hz]
      _ = b₁ • (b₂ • y) := smul_comm b₂ b₁ y
      _ = b₁ • (a • w) := by rw [hw]
      _ = a • (b₁ • w) := smul_comm b₁ a w
  have h2 : b₂ • z = b₁ • w := ha_reg h1
  have h3 : b₂ • (Submodule.Quotient.mk z : QuotSMulTop b₁ M) = 0 := by
    change Submodule.Quotient.mk (b₂ • z) = 0
    rw [h2, Submodule.Quotient.mk_eq_zero]
    exact ⟨w, Submodule.mem_top, rfl⟩
  have hz_in : z ∈ b₁ • (⊤ : Submodule R M) :=
    (Submodule.Quotient.mk_eq_zero _).mp (isSMulRegular_eq_zero hb₂_reg h3)
  rcases hz_in with ⟨u, -, hu⟩
  change b₁ • u = z at hu
  subst hu
  have h4 : b₁ • y = b₁ • (a • u) := by rw [← hz, smul_comm]
  have hy_eq : y = a • u := hb₁_reg h4
  exact hy_not ⟨u, Submodule.mem_top, hy_eq.symm⟩

lemma exists_common_regular_in_max {R M : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M]
    {ι : Type*} (s : Finset ι) (Q : ι → Submodule R M)
    (hQ_reg : ∀ i ∈ s, ∃ r ∈ IsLocalRing.maximalIdeal R, IsSMulRegular (M ⧸ Q i) r) :
    ∃ c ∈ IsLocalRing.maximalIdeal R, ∀ i ∈ s, IsSMulRegular (M ⧸ Q i) c := by
  have : ∀ i, IsNoetherian R (M ⧸ Q i) := fun _ => isNoetherian_quotient _
  let A : Finset (Ideal R) := s.biUnion fun i => (associatedPrimes.finite R (M ⧸ Q i)).toFinset
  have hA_prime : ∀ q ∈ A, q.IsPrime := fun q hq => by
    rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
    exact ((associatedPrimes.finite R (M ⧸ Q i)).mem_toFinset.mp hqi).1
  have hnot_le : ∀ q ∈ A, ¬ (IsLocalRing.maximalIdeal R ≤ q) := by
    intro q hq hle
    rcases Finset.mem_biUnion.mp hq with ⟨i, hi, hqi⟩
    have hq_ass : q ∈ associatedPrimes R (M ⧸ Q i) :=
      (associatedPrimes.finite R (M ⧸ Q i)).mem_toFinset.mp hqi
    obtain ⟨r, hrm, hr_reg⟩ := hQ_reg i hi
    obtain ⟨_, x, hx_ne, hqx⟩ := exists_annihilator_eq_of_mem_associatedPrimes hq_ass
    exact hx_ne (isSMulRegular_eq_zero hr_reg ((hqx r).mpr (hle hrm)))
  have hnot_sub : ¬ ((IsLocalRing.maximalIdeal R : Set R) ⊆ ⋃ q ∈ (A : Set (Ideal R)), (q : Set R)) := by
    intro hsub
    obtain ⟨q, hqA, hle⟩ := (Ideal.subset_union_prime (s := A) (f := id) ⊥ ⊥
      (fun q hq _ _ => hA_prime q hq)).mp hsub
    exact hnot_le q hqA hle
  rw [Set.not_subset] at hnot_sub
  obtain ⟨c, hcm, hc_not⟩ := hnot_sub
  refine ⟨c, hcm, fun i hi => ?_⟩
  by_contra hnot_reg
  unfold IsSMulRegular Function.Injective at hnot_reg
  push Not at hnot_reg
  obtain ⟨x, y, hxy, hne⟩ := hnot_reg
  have hc_zd : c ∈ ⋃ q ∈ associatedPrimes R (M ⧸ Q i), (q : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨x - y, sub_ne_zero.mpr hne, by rw [smul_sub, hxy, sub_self]⟩
  rcases Set.mem_iUnion₂.mp hc_zd with ⟨q, hq_ass, hcq⟩
  apply hc_not
  exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_biUnion.mpr ⟨i, hi,
    (associatedPrimes.finite R (M ⧸ Q i)).mem_toFinset.mpr hq_ass⟩, hcq⟩

lemma ideal_ofList_perm {R : Type*} [CommRing R] {l₁ l₂ : List R} (hp : l₁.Perm l₂) :
    Ideal.ofList l₁ = Ideal.ofList l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => rw [Ideal.ofList_cons, Ideal.ofList_cons, ih]
  | swap a b l =>
    rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_cons, sup_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma smul_top_ne_top_of_le_max {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] [Nontrivial M]
    {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) :
    I • (⊤ : Submodule R M) ≠ ⊤ := fun htop => by
  have hjac : I ≤ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hI
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I ⊤
    (IsNoetherian.noetherian ⊤) htop.symm.le hjac)

lemma isRegular_append_iff_max {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] [Nontrivial M]
    {l₁ l₂ : List R}
    (hl₁ : ∀ r ∈ l₁, r ∈ IsLocalRing.maximalIdeal R)
    (hl₂ : ∀ r ∈ l₂, r ∈ IsLocalRing.maximalIdeal R) :
    IsRegular M (l₁ ++ l₂) ↔
      IsRegular M l₁ ∧ IsRegular (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) l₂ := by
  have hsub₁ : Ideal.ofList l₁ ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]; intro r hr; exact hl₁ r hr
  have hsub₁₂ : Ideal.ofList (l₁ ++ l₂) ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]; intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact hl₁ r h
    · exact hl₂ r h
  have hsub₂ : Ideal.ofList l₂ ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]; intro r hr; exact hl₂ r hr
  have hne₁ : Ideal.ofList l₁ • (⊤ : Submodule R M) ≠ ⊤ := smul_top_ne_top_of_le_max hsub₁
  have hne₁₂ : Ideal.ofList (l₁ ++ l₂) • (⊤ : Submodule R M) ≠ ⊤ := smul_top_ne_top_of_le_max hsub₁₂
  have : Nontrivial (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) :=
    Submodule.Quotient.nontrivial_iff.mpr hne₁
  have : IsNoetherian R (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) := isNoetherian_quotient _
  have hne_q : Ideal.ofList l₂ • (⊤ : Submodule R (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M)))) ≠ ⊤ :=
    smul_top_ne_top_of_le_max hsub₂
  rw [isRegular_iff, isRegular_iff, isRegular_iff, isWeaklyRegular_append_iff]
  exact ⟨fun ⟨hw, _⟩ => ⟨⟨hw.1, hne₁.symm⟩, ⟨hw.2, hne_q.symm⟩⟩,
    fun ⟨⟨hw1, _⟩, ⟨hw2, _⟩⟩ => ⟨⟨hw1, hw2⟩, hne₁₂.symm⟩⟩

lemma isRegular_append_singleton_of_max {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] [Nontrivial M]
    {l₁ : List R} {c : R}
    (hl₁ : ∀ r ∈ l₁, r ∈ IsLocalRing.maximalIdeal R)
    (hc : c ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsRegular M l₁)
    (hc_reg : IsSMulRegular (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) c) :
    IsRegular M (l₁ ++ [c]) := by
  rw [isRegular_append_iff_max hl₁ (by simpa using hc)]
  refine ⟨hreg, ?_⟩
  rw [isRegular_cons_iff]
  have hsub : Ideal.ofList l₁ ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.ofList, Ideal.span_le]; intro r hr; exact hl₁ r hr
  have : Nontrivial (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) :=
    Submodule.Quotient.nontrivial_iff.mpr (smul_top_ne_top_of_le_max hsub)
  have : IsNoetherian R (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) := isNoetherian_quotient _
  have hc_ne : c • (⊤ : Submodule R (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M)))) ≠ ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact smul_top_ne_top_of_le_max (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc))
  have : Nontrivial (QuotSMulTop c (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M)))) :=
    Submodule.Quotient.nontrivial_iff.mpr hc_ne
  exact ⟨hc_reg, IsRegular.nil _ _⟩

lemma isMaximalRegularInMax_of_perm {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M]
    {l₁ l₂ : List R} (hmax : IsMaximalRegularInMax (M := M) l₁) (hp : l₁.Perm l₂) :
    IsMaximalRegularInMax (M := M) l₂ := by
  refine ⟨IsLocalRing.isRegular_of_perm hmax.1 hp,
    fun r hr => hmax.2.1 r (hp.mem_iff.mpr hr),
    fun r hr => ?_⟩
  rw [← ideal_ofList_perm hp]
  exact hmax.2.2 r hr

lemma kaplansky_regular_length_le {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ∀ n : ℕ, ∀ {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M] [Nontrivial M]
      (l₁ l₂ : List R),
      l₁.length = n →
      IsMaximalRegularInMax (M := M) l₁ →
      IsRegular M l₂ →
      (∀ r ∈ l₂, r ∈ IsLocalRing.maximalIdeal R) →
      l₂.length ≤ l₁.length := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ l₁ l₂ hlen hmax hreg₂ hm₂
    cases l₁ with
    | cons _ _ => simp at hlen
    | nil =>
      cases l₂ with
      | nil => exact le_rfl
      | cons b t₂ =>
        exfalso
        rw [isRegular_cons_iff] at hreg₂
        have hb_not := hmax.2.2 b (hm₂ b (List.mem_cons_self ..))
        have e0 : M ≃ₗ[R] (M ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R M))) := by
          have hbot : Ideal.ofList ([] : List R) • (⊤ : Submodule R M) = ⊥ := by
            rw [Ideal.ofList_nil, Submodule.bot_smul]
          rw [hbot]; exact (Submodule.quotEquivOfEqBot ⊥ rfl).symm
        exact hb_not ((e0.isSMulRegular_congr b).mp hreg₂.1)
  | succ k ih =>
    intro M _ _ _ _ l₁ l₂ hlen hmax hreg₂ hm₂
    by_cases hgt : l₁.length < l₂.length
    · exfalso
      cases k with
      | zero =>
        rcases l₁ with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hlen
        rcases l₂ with _ | ⟨b₁, _ | ⟨b₂, t₂⟩⟩ <;> simp at hgt
        have hreg12 : IsRegular M [b₁, b₂] := by
          have hsp : b₁ :: b₂ :: t₂ = [b₁, b₂] ++ t₂ := rfl
          rw [hsp] at hreg₂
          exact ((isRegular_append_iff_max
            (fun r hr => hm₂ r (by simp at hr ⊢; tauto))
            (fun r hr => hm₂ r (by simp [hr]))).mp hreg₂).1
        have ha_reg : IsSMulRegular M a := ((isRegular_cons_iff M a []).mp hmax.1).1
        have ha_max : ∀ r ∈ IsLocalRing.maximalIdeal R, ¬ IsSMulRegular (QuotSMulTop a M) r := by
          intro r hr hsm
          apply hmax.2.2 r hr
          have e1 : QuotSMulTop a M ≃ₗ[R] (M ⧸ (Ideal.ofList [a] • (⊤ : Submodule R M))) :=
            Submodule.quotEquivOfEq _ _ (by rw [Ideal.ofList_singleton, Submodule.ideal_span_singleton_smul])
          exact (e1.isSMulRegular_congr r).mp hsm
        exact not_isRegular_two_of_maximal_one ha_reg ha_max
          (hm₂ b₁ (by simp)) (hm₂ b₂ (by simp)) hreg12
      | succ k' =>
        have hne1 : l₁ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hne2 : l₂ ≠ [] := by intro h; rw [h] at hgt; simp at hgt
        let p₁ := l₁.dropLast
        let a_last := l₁.getLast hne1
        have hl₁_eq : l₁ = p₁ ++ [a_last] := (List.dropLast_append_getLast hne1).symm
        let p₂ := l₂.dropLast
        let b_last := l₂.getLast hne2
        have hl₂_eq : l₂ = p₂ ++ [b_last] := (List.dropLast_append_getLast hne2).symm
        have hp₁_mem : ∀ r ∈ p₁, r ∈ IsLocalRing.maximalIdeal R := fun r hr =>
          hmax.2.1 r (hl₁_eq ▸ List.mem_append_left _ hr)
        have ha_mem : a_last ∈ IsLocalRing.maximalIdeal R :=
          hmax.2.1 a_last (hl₁_eq ▸ List.mem_append_right _ (by simp))
        have hp₂_mem : ∀ r ∈ p₂, r ∈ IsLocalRing.maximalIdeal R := fun r hr =>
          hm₂ r (hl₂_eq ▸ List.mem_append_left _ hr)
        have hb_mem : b_last ∈ IsLocalRing.maximalIdeal R :=
          hm₂ b_last (hl₂_eq ▸ List.mem_append_right _ (by simp))
        have hsplit₁ := (isRegular_append_iff_max hp₁_mem (by simpa using ha_mem)).mp (hl₁_eq ▸ hmax.1)
        have hsplit₂ := (isRegular_append_iff_max hp₂_mem (by simpa using hb_mem)).mp (hl₂_eq ▸ hreg₂)
        let Qs : Bool → Submodule R M := fun b =>
          if b then Ideal.ofList p₁ • (⊤ : Submodule R M) else Ideal.ofList p₂ • (⊤ : Submodule R M)
        obtain ⟨c, hcm, hc_reg_both⟩ := exists_common_regular_in_max (Finset.univ : Finset Bool) Qs (by
          intro b _
          cases b
          · exact ⟨b_last, hb_mem, ((isRegular_cons_iff _ b_last []).mp hsplit₂.2).1⟩
          · exact ⟨a_last, ha_mem, ((isRegular_cons_iff _ a_last []).mp hsplit₁.2).1⟩)
        have hc_reg₁ : IsSMulRegular (M ⧸ (Ideal.ofList p₁ • (⊤ : Submodule R M))) c :=
          hc_reg_both true (Finset.mem_univ _)
        have hc_reg₂ : IsSMulRegular (M ⧸ (Ideal.ofList p₂ • (⊤ : Submodule R M))) c :=
          hc_reg_both false (Finset.mem_univ _)
        have hreg₁' : IsRegular M (p₁ ++ [c]) :=
          isRegular_append_singleton_of_max hp₁_mem hcm hsplit₁.1 hc_reg₁
        have hmax₁' : IsMaximalRegularInMax (M := M) (p₁ ++ [c]) := by
          refine ⟨hreg₁', fun r hr => ?_, fun d hdm hd_reg => ?_⟩
          · rcases List.mem_append.mp hr with h | h
            · exact hp₁_mem r h
            · simp at h; subst h; exact hcm
          · let M₁ := M ⧸ (Ideal.ofList p₁ • (⊤ : Submodule R M))
            have : IsNoetherian R M₁ := isNoetherian_quotient _
            have ha_reg₁ : IsSMulRegular M₁ a_last := ((isRegular_cons_iff M₁ a_last []).mp hsplit₁.2).1
            have ha_max₁ : ∀ r ∈ IsLocalRing.maximalIdeal R, ¬ IsSMulRegular (QuotSMulTop a_last M₁) r := by
              intro r hr hsm
              apply hmax.2.2 r hr
              have hperm_a : (a_last :: p₁).Perm l₁ := by
                rw [hl₁_eq]; exact (List.perm_append_singleton a_last p₁).symm
              have hI_eq : Ideal.ofList (a_last :: p₁) = Ideal.ofList l₁ := ideal_ofList_perm hperm_a
              have e_iso : QuotSMulTop a_last M₁ ≃ₗ[R] (M ⧸ (Ideal.ofList l₁ • (⊤ : Submodule R M))) :=
                (Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M a_last p₁).symm.trans
                  (Submodule.quotEquivOfEq _ _ (by rw [hI_eq]))
              exact (e_iso.isSMulRegular_congr r).mp hsm
            have hreg_cd : IsRegular M ((p₁ ++ [c]) ++ [d]) :=
              isRegular_append_singleton_of_max
                (fun r hr => by rcases List.mem_append.mp hr with h | h; exact hp₁_mem r h; simp at h; subst h; exact hcm)
                hdm hreg₁' hd_reg
            rw [List.append_assoc] at hreg_cd
            have hcd₁ : IsRegular M₁ [c, d] :=
              ((isRegular_append_iff_max hp₁_mem (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption)).mp hreg_cd).2
            exact not_isRegular_two_of_maximal_one ha_reg₁ ha_max₁ hcm hdm hcd₁
        have hperm₁ : (p₁ ++ [c]).Perm (c :: p₁) := List.perm_append_singleton c p₁
        have hperm₂ : (p₂ ++ [c]).Perm (c :: p₂) := List.perm_append_singleton c p₂
        have hmax_c₁ : IsMaximalRegularInMax (M := M) (c :: p₁) :=
          isMaximalRegularInMax_of_perm hmax₁' hperm₁
        have hreg₂' : IsRegular M (p₂ ++ [c]) :=
          isRegular_append_singleton_of_max hp₂_mem hcm hsplit₂.1 hc_reg₂
        have hreg_c₂ : IsRegular M (c :: p₂) := IsLocalRing.isRegular_of_perm hreg₂' hperm₂
        have : IsNoetherian R (QuotSMulTop c M) := isNoetherian_quotient _
        have hc_ne : c • (⊤ : Submodule R M) ≠ ⊤ := by
          rw [← Submodule.ideal_span_singleton_smul]
          exact smul_top_ne_top_of_le_max (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcm))
        have : Nontrivial (QuotSMulTop c M) := Submodule.Quotient.nontrivial_iff.mpr hc_ne
        have hmax_q : IsMaximalRegularInMax (M := QuotSMulTop c M) p₁ := by
          refine ⟨((isRegular_cons_iff M c p₁).mp hmax_c₁.1).2, hp₁_mem, fun r hr hsm => ?_⟩
          apply hmax_c₁.2.2 r hr
          have e_q : (QuotSMulTop c M ⧸ (Ideal.ofList p₁ • (⊤ : Submodule R (QuotSMulTop c M)))) ≃ₗ[R]
              (M ⧸ (Ideal.ofList (c :: p₁) • (⊤ : Submodule R M))) :=
            (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M c p₁).symm
          exact (e_q.isSMulRegular_congr r).mp hsm
        have hreg_q₂ : IsRegular (QuotSMulTop c M) p₂ := ((isRegular_cons_iff M c p₂).mp hreg_c₂).2
        have hlen_p₁ : p₁.length = k' + 1 := by
          change l₁.dropLast.length = k' + 1
          rw [List.length_dropLast]; omega
        have hle_p := ih p₁ p₂ hlen_p₁ hmax_q hreg_q₂ hp₂_mem
        have hlen_p₂ : p₂.length = l₂.length - 1 := List.length_dropLast
        omega
    · omega

lemma exists_maximal_regular_extension {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M] [Nontrivial M]
    {N : ℕ} (hdim : ringKrullDim R ≤ (N : WithBot ℕ∞)) :
    ∀ (d : ℕ) (l : List R),
      N - l.length ≤ d →
      IsRegular M l →
      (∀ r ∈ l, r ∈ IsLocalRing.maximalIdeal R) →
      ∃ l' : List R, IsMaximalRegularInMax (M := M) (l ++ l') := by
  intro d
  induction d with
  | zero =>
    intro l hd hreg hlm
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    refine ⟨hreg, hlm, fun r hrm hr_reg => ?_⟩
    have hreg' : IsRegular M (l ++ [r]) := isRegular_append_singleton_of_max hlm hrm hreg hr_reg
    obtain ⟨p, hp⟩ := associatedPrimes.nonempty R M
    have hle := length_le_ringKrullDim_quotient_of_mem_associatedPrimes (l ++ [r])
      (fun x hx => by rcases List.mem_append.mp hx with h | h; exact hlm x h; simp at h; subst h; exact hrm)
      hreg' p hp
    have hqp : ringKrullDim (R ⧸ p) ≤ ringKrullDim R :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
    have htot : ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ (N : WithBot ℕ∞) := by
      simpa [List.length_append] using hle.trans (hqp.trans hdim)
    have hnat : l.length + 1 ≤ N := by exact_mod_cast htot
    omega
  | succ d ih =>
    intro l hd hreg hlm
    by_cases hmax : ∀ r ∈ IsLocalRing.maximalIdeal R,
        ¬ IsSMulRegular (M ⧸ (Ideal.ofList l • (⊤ : Submodule R M))) r
    · exact ⟨[], by rw [List.append_nil]; exact ⟨hreg, hlm, hmax⟩⟩
    · push Not at hmax
      obtain ⟨r, hrm, hr_reg⟩ := hmax
      have hreg' := isRegular_append_singleton_of_max hlm hrm hreg hr_reg
      have hlm' : ∀ x ∈ l ++ [r], x ∈ IsLocalRing.maximalIdeal R := fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact hlm x h
        · simp at h; subst h; exact hrm
      have hd' : N - (l ++ [r]).length ≤ d := by simp only [List.length_append, List.length_singleton]; omega
      obtain ⟨l'', hl''⟩ := ih (l ++ [r]) hd' hreg' hlm'
      exact ⟨r :: l'', by simpa [List.append_assoc] using hl''⟩

/-! ## Section 2: Local Cohen-Macaulay Property and Transport -/

def IsCohenMacaulayLocal (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧
    ∃ rs : List R,
      (∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal R) ∧
        IsRegular R rs ∧
        ringKrullDim R = (rs.length : WithBot ℕ∞)

lemma isCohenMacaulay_iff_local {R : Type*} [CommRing R] :
    IsCohenMacaulay R ↔
      IsNoetherianRing R ∧ ∀ (p : Ideal R) [p.IsPrime],
        IsCohenMacaulayLocal (Localization.AtPrime p) := by
  constructor
  · rintro ⟨hnoeth, hloc⟩
    exact ⟨hnoeth, fun p _ => ⟨IsLocalization.isNoetherianRing p.primeCompl _ hnoeth, hloc p⟩⟩
  · rintro ⟨hnoeth, hloc⟩
    exact ⟨hnoeth, fun p _ => (hloc p).2⟩

/-- Transport `IsRegular` along a ring isomorphism and a semilinear additive equivalence. -/
lemma isRegular_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    ∀ {M : Type*} [AddCommGroup M] [Module R M]
      {N : Type*} [AddCommGroup N] [Module S N]
      (f : M ≃+ N) (_hf : ∀ (r : R) (m : M), f (r • m) = e r • f m) (rs : List R),
      IsRegular M rs → IsRegular N (rs.map e) := by
  intro M _ _ N _ _ f hf rs
  revert M N
  induction rs with
  | nil =>
    intro M _ _ N _ _ f _ hreg
    have _ : Nontrivial M := hreg.nontrivial
    have _ : Nontrivial N := f.symm.toEquiv.nontrivial
    exact IsRegular.nil S N
  | cons a l ih =>
    intro M _ _ N _ _ f hf hreg
    rw [List.map_cons, isRegular_cons_iff]
    rw [isRegular_cons_iff] at hreg
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ hy
      apply f.symm.injective
      apply hreg.1
      apply f.injective
      change f (a • f.symm y₁) = f (a • f.symm y₂)
      rw [hf, hf, f.apply_symm_apply, f.apply_symm_apply]
      exact hy
    · have hmem_fwd : ∀ m : M, m ∈ a • (⊤ : Submodule R M) → f m ∈ e a • (⊤ : Submodule S N) := by
        rintro m ⟨m', -, rfl⟩
        exact ⟨f m', Submodule.mem_top, (hf a m').symm⟩
      have hmem_bwd : ∀ n : N, n ∈ e a • (⊤ : Submodule S N) → f.symm n ∈ a • (⊤ : Submodule R M) := by
        rintro n ⟨n', -, rfl⟩
        refine ⟨f.symm n', Submodule.mem_top, ?_⟩
        apply f.injective
        change f (a • f.symm n') = f (f.symm (e a • n'))
        rw [hf, f.apply_symm_apply, f.apply_symm_apply]
      let qf : QuotSMulTop a M ≃+ QuotSMulTop (e a) N :=
        { toFun := QuotientAddGroup.lift (a • (⊤ : Submodule R M)).toAddSubgroup
            ((QuotientAddGroup.mk' (e a • (⊤ : Submodule S N)).toAddSubgroup).comp f.toAddMonoidHom)
            (fun m hm => (QuotientAddGroup.eq_zero_iff _).mpr (hmem_fwd m hm))
          invFun := QuotientAddGroup.lift (e a • (⊤ : Submodule S N)).toAddSubgroup
            ((QuotientAddGroup.mk' (a • (⊤ : Submodule R M)).toAddSubgroup).comp f.symm.toAddMonoidHom)
            (fun n hn => (QuotientAddGroup.eq_zero_iff _).mpr (hmem_bwd n hn))
          left_inv := fun x => by
            obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            change Submodule.Quotient.mk (f.symm (f m)) = Submodule.Quotient.mk m
            rw [f.symm_apply_apply]
          right_inv := fun y => by
            obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            change Submodule.Quotient.mk (f (f.symm n)) = Submodule.Quotient.mk n
            rw [f.apply_symm_apply]
          map_add' := fun x y => by
            obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
            change Submodule.Quotient.mk (f (m₁ + m₂)) = Submodule.Quotient.mk (f m₁) + Submodule.Quotient.mk (f m₂)
            rw [f.map_add]; rfl }
      have hqf : ∀ (r : R) (x : QuotSMulTop a M), qf (r • x) = e r • qf x := fun r x => by
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change Submodule.Quotient.mk (f (r • m)) = e r • Submodule.Quotient.mk (f m)
        rw [hf]; rfl
      exact ih qf hqf hreg.2

lemma isCohenMacaulayLocal_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (hR : IsCohenMacaulayLocal R) :
    IsCohenMacaulayLocal S := by
  rcases hR with ⟨hnoeth, rs, hmem, hreg, hdim⟩
  refine ⟨isNoetherianRing_of_ringEquiv R e, rs.map e, ?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hxnu : ¬ IsUnit x := (IsLocalRing.mem_maximalIdeal x).mp (hmem x hx)
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have hu' : IsUnit (e.symm (e x)) := hu.map e.symm
    rw [e.symm_apply_apply] at hu'
    exact hxnu hu'
  · exact isRegular_of_ringEquiv e e.toAddEquiv (fun r x => e.map_mul r x) rs hreg
  · rw [← ringKrullDim_eq_of_ringEquiv e, hdim, List.length_map]

lemma isCohenMacaulay_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (hR : IsCohenMacaulay R) : IsCohenMacaulay S := by
  rw [isCohenMacaulay_iff_local] at hR ⊢
  have : IsNoetherianRing R := hR.1
  refine ⟨isNoetherianRing_of_ringEquiv R e, fun q hq => ?_⟩
  let p : Ideal R := Ideal.comap e.toRingHom q
  have hp : p.IsPrime := Ideal.comap_isPrime e.toRingHom q
  let locEquiv : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (M := p.primeCompl) (T := q.primeCompl)
      (Localization.AtPrime p) (Localization.AtPrime q) e
      (by
        ext y
        simp only [Submonoid.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy; exact ⟨e.symm y, by
            change e (e.symm y) ∉ q
            rwa [e.apply_symm_apply], e.apply_symm_apply y⟩)
  exact isCohenMacaulayLocal_of_ringEquiv locEquiv (hR.2 p)

lemma isCohenMacaulay_of_field (K : Type*) [Field K] : IsCohenMacaulay K := by
  refine ⟨inferInstance, fun p hp => ?_⟩
  have hp_bot : p = ⊥ := Ideal.eq_bot_of_prime p
  subst hp_bot
  let e : K ≃+* Localization.AtPrime (⊥ : Ideal K) :=
    RingEquiv.ofBijective (algebraMap K (Localization.AtPrime (⊥ : Ideal K)))
      ⟨IsLocalization.injective (M := (⊥ : Ideal K).primeCompl) (Localization.AtPrime (⊥ : Ideal K))
        (fun x hx => by
          rw [Ideal.mem_primeCompl_iff, Ideal.mem_bot] at hx
          exact mem_nonZeroDivisors_of_ne_zero hx),
        fun z => by
          obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (⊥ : Ideal K).primeCompl z
          have hs : s.1 ≠ 0 := by
            have := s.2; rwa [Ideal.mem_primeCompl_iff, Ideal.mem_bot] at this
          refine ⟨a * s.1⁻¹, ?_⟩
          rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one]⟩
  refine ⟨[], by simp, IsRegular.nil _ _, ?_⟩
  rw [← ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
  rfl

/-- Localization of a Cohen-Macaulay ring at any submonoid is Cohen-Macaulay. -/
lemma isCohenMacaulay_of_isLocalization {R R' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] (S : Submonoid R) [IsLocalization S R'] (hR : IsCohenMacaulay R) :
    IsCohenMacaulay R' := by
  rw [isCohenMacaulay_iff_local] at hR ⊢
  refine ⟨IsLocalization.isNoetherianRing S R' hR.1, fun q hq => ?_⟩
  let p : Ideal R := Ideal.comap (algebraMap R R') q
  have hp : p.IsPrime := Ideal.comap_isPrime (algebraMap R R') q
  have hS_le : S ≤ p.primeCompl := fun s hs hsp => by
    have hu : IsUnit (algebraMap R R' s) := IsLocalization.map_units R' ⟨s, hs⟩
    exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hsp hu)
  let algR : Algebra R (Localization.AtPrime q) :=
    ((algebraMap R' (Localization.AtPrime q)).comp (algebraMap R R')).toAlgebra
  have hloc : @IsLocalization R _ p.primeCompl (Localization.AtPrime q) _ algR := by
    let _ := algR
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have hx' : algebraMap R R' x ∈ q.primeCompl := hx
      exact IsLocalization.map_units (M := q.primeCompl) (Localization.AtPrime q) ⟨algebraMap R R' x, hx'⟩
    · intro z
      obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
      obtain ⟨a, s₁, hy⟩ := IsLocalization.exists_mk'_eq S y
      obtain ⟨b, s₂, ht⟩ := IsLocalization.exists_mk'_eq S t.1
      have hb : b ∈ p.primeCompl := by
        intro hbp
        have h1 : algebraMap R R' b = algebraMap R R' s₂ * t.1 := by
          have := IsLocalization.mk'_spec' (M := S) R' b s₂
          rw [ht] at this; exact this.symm
        have h2 : algebraMap R R' s₂ * t.1 ∈ q := by
          have hb' : algebraMap R R' b ∈ q := hbp
          rwa [h1] at hb'
        rcases hq.mem_or_mem h2 with hs2q | htq
        · exact hS_le s₂.2 hs2q
        · exact t.2 htq
      have hprod : s₁.1 * b ∈ p.primeCompl := p.primeCompl.mul_mem (hS_le s₁.2) hb
      refine ⟨(a * s₂.1, ⟨s₁.1 * b, hprod⟩), ?_⟩
      change IsLocalization.mk' (Localization.AtPrime q) y t *
        algebraMap R' (Localization.AtPrime q) (algebraMap R R' (s₁.1 * b)) =
        algebraMap R' (Localization.AtPrime q) (algebraMap R R' (a * s₂.1))
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul]
      rw [← map_mul]
      congr 1
      rw [map_mul, map_mul]
      have hsy : algebraMap R R' s₁ * y = algebraMap R R' a := by
        have := IsLocalization.mk'_spec' (M := S) R' a s₁
        rw [hy] at this; exact this
      have hst : algebraMap R R' s₂ * t.1 = algebraMap R R' b := by
        have := IsLocalization.mk'_spec' (M := S) R' b s₂
        rw [ht] at this; exact this
      calc algebraMap R R' s₁ * algebraMap R R' b * y
          = algebraMap R R' b * (algebraMap R R' s₁ * y) := by ring
        _ = algebraMap R R' b * algebraMap R R' a := by rw [hsy]
        _ = (algebraMap R R' s₂ * t.1) * algebraMap R R' a := by rw [hst]
        _ = algebraMap R R' a * algebraMap R R' s₂ * t.1 := by ring
    · intro x y hxy
      have hxy' : algebraMap R' (Localization.AtPrime q) (algebraMap R R' x) =
          algebraMap R' (Localization.AtPrime q) (algebraMap R R' y) := hxy
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists q.primeCompl (Localization.AtPrime q)).mp hxy'
      obtain ⟨b, s, htb⟩ := IsLocalization.exists_mk'_eq S t.1
      have hb : b ∈ p.primeCompl := by
        intro hbp
        have h1 : algebraMap R R' b = algebraMap R R' s * t.1 := by
          have := IsLocalization.mk'_spec' (M := S) R' b s
          rw [htb] at this; exact this.symm
        have h2 : algebraMap R R' s * t.1 ∈ q := by
          have hb' : algebraMap R R' b ∈ q := hbp
          rwa [h1] at hb'
        rcases hq.mem_or_mem h2 with hsq | htq
        · exact hS_le s.2 hsq
        · exact t.2 htq
      have hmul : algebraMap R R' (b * x) = algebraMap R R' (b * y) := by
        have hst : algebraMap R R' s * t.1 = algebraMap R R' b := by
          have := IsLocalization.mk'_spec' (M := S) R' b s
          rw [htb] at this; exact this
        rw [map_mul, map_mul, ← hst, mul_assoc, mul_assoc, ht]
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists S R').mp hmul
      exact ⟨⟨u.1 * b, p.primeCompl.mul_mem (hS_le u.2) hb⟩, by
        change (u.1 * b) * x = (u.1 * b) * y
        rw [mul_assoc, mul_assoc]; exact hu⟩
  let e : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    (@IsLocalization.algEquiv R _ p.primeCompl (Localization.AtPrime p) _ _ _
      (Localization.AtPrime q) _ algR hloc).toRingEquiv
  exact isCohenMacaulayLocal_of_ringEquiv e (hR.2 p)

/-! ## Section 3: Regular-Element Lifting and Descent -/

/-- `IsRegular` on a quotient ring `R ⧸ I` over `R ⧸ I` matches `IsRegular` over `R`. -/
lemma isRegular_quotient_iff_map {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]
      (rs : List R),
      IsRegular (R := R ⧸ I) M (rs.map (Ideal.Quotient.mk I)) ↔ IsRegular (R := R) M rs := by
  intro M _ _ _ _ rs
  revert M
  induction rs with
  | nil =>
    intro M _ _ _ _
    simp only [List.map_nil]
    constructor
    · intro h; exact @IsRegular.nil R M _ _ _ h.nontrivial
    · intro h; exact @IsRegular.nil (R ⧸ I) M _ _ _ h.nontrivial
  | cons a l ih =>
    intro M _ _ _ _
    rw [List.map_cons, isRegular_cons_iff, isRegular_cons_iff]
    have hsmul : ∀ (r : R) (m : M), Ideal.Quotient.mk I r • m = r • m := fun r m => by
      rw [← algebraMap_smul (R ⧸ I) r m]; rfl
    have hreg_a : IsSMulRegular M (Ideal.Quotient.mk I a) ↔ IsSMulRegular M a := by
      constructor
      · intro h x y hxy; exact h (by simpa [hsmul] using hxy)
      · intro h x y hxy; exact h (by simpa [hsmul] using hxy)
    have hmem_iff : ∀ m : M, m ∈ Ideal.Quotient.mk I a • (⊤ : Submodule (R ⧸ I) M) ↔
        m ∈ a • (⊤ : Submodule R M) := fun m => by
      simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, hsmul]
    let eQ : QuotSMulTop (Ideal.Quotient.mk I a) M ≃+ QuotSMulTop a M :=
      { toFun := QuotientAddGroup.lift (Ideal.Quotient.mk I a • (⊤ : Submodule (R ⧸ I) M)).toAddSubgroup
          (QuotientAddGroup.mk' (a • (⊤ : Submodule R M)).toAddSubgroup)
          (fun m hm => (QuotientAddGroup.eq_zero_iff _).mpr ((hmem_iff m).mp hm))
        invFun := QuotientAddGroup.lift (a • (⊤ : Submodule R M)).toAddSubgroup
          (QuotientAddGroup.mk' (Ideal.Quotient.mk I a • (⊤ : Submodule (R ⧸ I) M)).toAddSubgroup)
          (fun m hm => (QuotientAddGroup.eq_zero_iff _).mpr ((hmem_iff m).mpr hm))
        left_inv := fun x => by
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
        right_inv := fun x => by
          obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x; rfl
        map_add' := fun x y => by
          obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl }
    have heQ_smul : ∀ (r : R) (x : QuotSMulTop (Ideal.Quotient.mk I a) M),
        eQ (r • x) = r • eQ x := fun r x => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (r • m) = r • Submodule.Quotient.mk m; rfl
    have heQ_symm_smul : ∀ (r : R) (x : QuotSMulTop a M),
        eQ.symm (r • x) = r • eQ.symm x := fun r x => by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (r • m) = r • Submodule.Quotient.mk m; rfl
    have hq_iff : IsRegular (R := R ⧸ I) (QuotSMulTop (Ideal.Quotient.mk I a) M)
        (l.map (Ideal.Quotient.mk I)) ↔ IsRegular (R := R) (QuotSMulTop a M) l := by
      rw [ih (M := QuotSMulTop (Ideal.Quotient.mk I a) M)]
      exact ⟨fun hr => by simpa using isRegular_of_ringEquiv (RingEquiv.refl R) eQ heQ_smul l hr,
        fun hr => by simpa using isRegular_of_ringEquiv (RingEquiv.refl R) eQ.symm heQ_symm_smul l hr⟩
    rw [hreg_a, hq_iff]

lemma isLocalRing_quotient_of_mem_max {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ IsLocalRing.maximalIdeal R) :
    IsLocalRing (R ⧸ Ideal.span {x}) := by
  have hne : Ideal.span {x} ≠ ⊤ := fun htop =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (eq_top_iff.mpr (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective

lemma list_exists_map_eq_of_surjective {α β : Type*} {f : α → β} (hf : Function.Surjective f) :
    ∀ l : List β, ∃ l' : List α, l'.map f = l := by
  intro l
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b t ih =>
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨t', rfl⟩ := ih
    exact ⟨a :: t', rfl⟩

/-- Lifting local Cohen-Macaulayness across a regular element in the maximal ideal. -/
lemma isCohenMacaulayLocal_of_quotient_regular {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hx_mem : x ∈ IsLocalRing.maximalIdeal R) (hx_reg : IsSMulRegular R x)
    (hQ : letI := isLocalRing_quotient_of_mem_max hx_mem
      IsCohenMacaulayLocal (R ⧸ Ideal.span {x})) :
    IsCohenMacaulayLocal R := by
  have : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_mem_max hx_mem
  rcases hQ with ⟨_, rs, hmem, hreg, hdim⟩
  obtain ⟨rs', rfl⟩ := list_exists_map_eq_of_surjective
    (f := Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective rs
  refine ⟨inferInstance, x :: rs', ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hx_mem
    · have hmq := hmem _ (List.mem_map_of_mem hr')
      rw [IsLocalRing.mem_maximalIdeal] at hmq ⊢
      intro hu
      exact hmq (hu.map (Ideal.Quotient.mk (Ideal.span {x})))
  · rw [isRegular_cons_iff]
    refine ⟨hx_reg, ?_⟩
    have hregR : IsRegular (R := R) (R ⧸ Ideal.span {x}) rs' :=
      (isRegular_quotient_iff_map (Ideal.span {x}) rs').mp hreg
    let eQ : (R ⧸ Ideal.span {x}) ≃ₗ[R] QuotSMulTop x R :=
      Submodule.quotEquivOfEq _ _ (by rw [← Submodule.ideal_span_singleton_smul]; simp)
    simpa using isRegular_of_ringEquiv (RingEquiv.refl R) eQ.toAddEquiv
      (fun r m => eQ.map_smul r m) rs' hregR
  · have hstep := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hx_reg hx_mem
    rw [← hstep, hdim, List.length_cons, List.length_map]
    norm_cast

/-- Descent of local Cohen-Macaulayness modulo a regular element in the maximal ideal. -/
lemma isCohenMacaulayLocal_quotient_of_regular {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {x : R}
    (hR : IsCohenMacaulayLocal R)
    (hx_mem : x ∈ IsLocalRing.maximalIdeal R) (hx_reg : IsSMulRegular R x) :
    letI := isLocalRing_quotient_of_mem_max hx_mem
    IsCohenMacaulayLocal (R ⧸ Ideal.span {x}) := by
  have : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_mem_max hx_mem
  rcases hR with ⟨_, r_cm, hcm_mem, hcm_reg, hcm_dim⟩
  have h1_reg : IsRegular R [x] := by
    rw [isRegular_cons_iff]
    refine ⟨hx_reg, ?_⟩
    have hx_ne : x • (⊤ : Submodule R R) ≠ ⊤ := by
      rw [← Submodule.ideal_span_singleton_smul]
      exact smul_top_ne_top_of_le_max (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
    have : Nontrivial (QuotSMulTop x R) := Submodule.Quotient.nontrivial_iff.mpr hx_ne
    exact IsRegular.nil R _
  obtain ⟨l, hl_max⟩ := exists_maximal_regular_extension (M := R) (N := r_cm.length)
    (le_of_eq hcm_dim) r_cm.length [x] (by omega) h1_reg (by simpa using hx_mem)
  have hlen_ge : r_cm.length ≤ ([x] ++ l).length :=
    kaplansky_regular_length_le ([x] ++ l).length ([x] ++ l) r_cm rfl hl_max hcm_reg hcm_mem
  have hlen_le_wb : (([x] ++ l).length : WithBot ℕ∞) ≤ (r_cm.length : WithBot ℕ∞) := by
    rw [← hcm_dim]
    exact length_le_ringKrullDim_of_isRegular hl_max.2.1 hl_max.1
  have hlen_le : ([x] ++ l).length ≤ r_cm.length := by exact_mod_cast hlen_le_wb
  have hl_len : l.length + 1 = r_cm.length := by
    simp only [List.length_append, List.length_singleton] at hlen_ge hlen_le; omega
  have hl_mem : ∀ r ∈ l, r ∈ IsLocalRing.maximalIdeal R := fun r hr =>
    hl_max.2.1 r (List.mem_append_right _ hr)
  have hl_reg_q : IsRegular (R := R) (QuotSMulTop x R) l :=
    ((isRegular_cons_iff R x l).mp hl_max.1).2
  let eQ : QuotSMulTop x R ≃ₗ[R] (R ⧸ Ideal.span {x}) :=
    Submodule.quotEquivOfEq _ _ (by rw [← Submodule.ideal_span_singleton_smul]; simp)
  have hl_reg_R : IsRegular (R := R) (R ⧸ Ideal.span {x}) l := by
    simpa using isRegular_of_ringEquiv (RingEquiv.refl R) eQ.toAddEquiv
      (fun r m => eQ.map_smul r m) l hl_reg_q
  have hl_reg_bar : IsRegular (R := R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})
      (l.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
    (isRegular_quotient_iff_map (Ideal.span {x}) l).mpr hl_reg_R
  refine ⟨inferInstance, l.map (Ideal.Quotient.mk (Ideal.span {x})), ?_, hl_reg_bar, ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
    have h1 : 1 - r * s ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_one, map_mul, hu_eq, sub_self])
    have h1m : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      have hrs : r * s ∈ IsLocalRing.maximalIdeal R :=
        (IsLocalRing.maximalIdeal R).mul_mem_right s (hl_mem r hr)
      have h1s : 1 - r * s ∈ IsLocalRing.maximalIdeal R :=
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)) h1
      simpa using (IsLocalRing.maximalIdeal R).add_mem h1s hrs
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  · have hstep := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hx_reg hx_mem
    have hstep' : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ((l.length + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hstep, hcm_dim, ← hl_len]
    cases hd : ringKrullDim (R ⧸ Ideal.span {x}) with
    | bot =>
      exfalso
      have : Nontrivial (R ⧸ Ideal.span {x}) := hl_reg_bar.nontrivial
      have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span {x}) :=
        ringKrullDim_nonneg_of_nontrivial
      rw [hd] at h0
      exact not_le_of_gt (WithBot.bot_lt_coe (0 : ℕ∞)) h0
    | coe a =>
      cases a with
      | top =>
        rw [hd] at hstep'
        have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
        rw [htop] at hstep'
        exact absurd (WithBot.coe_injective hstep') (ENat.top_ne_natCast _)
      | coe m =>
        rw [hd] at hstep'
        have hm : m + 1 = l.length + 1 := by exact_mod_cast hstep'
        have hml : m = l.length := by omega
        rw [List.length_map, ← hml]
        rfl

/-- Global quotient of a Cohen-Macaulay ring by a regular element is Cohen-Macaulay. -/
lemma isCohenMacaulay_quotient_of_regular {R : Type*} [CommRing R]
    (hR : IsCohenMacaulay R) {f : R} (hf : IsSMulRegular R f) :
    IsCohenMacaulay (R ⧸ Ideal.span {f}) := by
  rw [isCohenMacaulay_iff_local] at hR ⊢
  have : IsNoetherianRing R := hR.1
  refine ⟨inferInstance, fun q hq => ?_⟩
  let P : Ideal R := Ideal.comap (Ideal.Quotient.mk (Ideal.span {f})) q
  have hP : P.IsPrime := Ideal.comap_isPrime _ q
  have hfP : f ∈ P := by
    change Ideal.Quotient.mk (Ideal.span {f}) f ∈ q
    have h0 : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0]; exact q.zero_mem
  let fP : Localization.AtPrime P := algebraMap R (Localization.AtPrime P) f
  have hfP_mem : fP ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f).mpr hfP
  have hfP_reg : IsSMulRegular (Localization.AtPrime P) fP := by
    have hw : IsWeaklyRegular R [f] := (isWeaklyRegular_singleton_iff R f).mpr hf
    have hw' := IsWeaklyRegular.of_flat (S := Localization.AtPrime P) hw
    simpa [fP] using (isWeaklyRegular_singleton_iff (Localization.AtPrime P) fP).mp hw'
  have : IsLocalRing (Localization.AtPrime P ⧸ Ideal.span {fP}) :=
    isLocalRing_quotient_of_mem_max hfP_mem
  have hQ_cm : IsCohenMacaulayLocal (Localization.AtPrime P ⧸ Ideal.span {fP}) :=
    isCohenMacaulayLocal_quotient_of_regular (hR.2 P) hfP_mem hfP_reg
  let φ : R ⧸ Ideal.span {f} →+* Localization.AtPrime P ⧸ Ideal.span {fP} :=
    Ideal.Quotient.lift (Ideal.span {f})
      ((Ideal.Quotient.mk (Ideal.span {fP})).comp (algebraMap R (Localization.AtPrime P)))
      (fun r hr => by
        rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
        change Ideal.Quotient.mk (Ideal.span {fP}) (algebraMap R (Localization.AtPrime P) (f * c)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let algQ : Algebra (R ⧸ Ideal.span {f}) (Localization.AtPrime P ⧸ Ideal.span {fP}) := φ.toAlgebra
  have hφ_mk : ∀ r : R, @algebraMap (R ⧸ Ideal.span {f}) (Localization.AtPrime P ⧸ Ideal.span {fP})
      _ _ algQ (Ideal.Quotient.mk (Ideal.span {f}) r) =
      Ideal.Quotient.mk (Ideal.span {fP}) (algebraMap R (Localization.AtPrime P) r) := fun _ => rfl
  have hloc : @IsLocalization (R ⧸ Ideal.span {f}) _ q.primeCompl
      (Localization.AtPrime P ⧸ Ideal.span {fP}) _ algQ := by
    let _ := algQ
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hrP : r ∈ P.primeCompl := hy
      have hu : IsUnit (algebraMap R (Localization.AtPrime P) r) :=
        IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨r, hrP⟩
      rw [hφ_mk]
      exact hu.map (Ideal.Quotient.mk (Ideal.span {fP}))
    · intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
      have hs : Ideal.Quotient.mk (Ideal.span {f}) s.1 ∈ q.primeCompl := s.2
      refine ⟨(Ideal.Quotient.mk (Ideal.span {f}) r, ⟨Ideal.Quotient.mk (Ideal.span {f}) s.1, hs⟩), ?_⟩
      rw [hφ_mk, hφ_mk, ← map_mul]
      congr 1
      rw [mul_comm]
      exact IsLocalization.mk'_spec' (Localization.AtPrime P) r s
    · intro y₁ y₂ hyeq
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      rw [hφ_mk, hφ_mk, Ideal.Quotient.eq] at hyeq
      rcases Ideal.mem_span_singleton.mp hyeq with ⟨w, hw⟩
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
      have hw' : algebraMap R (Localization.AtPrime P) (s.1 * (r₁ - r₂)) =
          algebraMap R (Localization.AtPrime P) (f * a) := by
        rw [map_mul, map_sub, hw, mul_left_comm, IsLocalization.mk'_spec', map_mul]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).mp hw'
      have hts : t.1 * s.1 ∈ P.primeCompl := P.primeCompl.mul_mem t.2 s.2
      refine ⟨⟨Ideal.Quotient.mk (Ideal.span {f}) (t.1 * s.1), hts⟩, ?_⟩
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
      have hsub : (t.1 * s.1) * r₁ - (t.1 * s.1) * r₂ = f * (t.1 * a) := by
        calc (t.1 * s.1) * r₁ - (t.1 * s.1) * r₂
            = t.1 * (s.1 * (r₁ - r₂)) := by ring
          _ = t.1 * (f * a) := ht
          _ = f * (t.1 * a) := by ring
      rw [hsub]
      exact Ideal.mem_span_singleton.mpr ⟨t.1 * a, rfl⟩
  let e : (Localization.AtPrime P ⧸ Ideal.span {fP}) ≃+* Localization.AtPrime q :=
    (@IsLocalization.algEquiv (R ⧸ Ideal.span {f}) _ q.primeCompl
      (Localization.AtPrime P ⧸ Ideal.span {fP}) _ algQ hloc
      (Localization.AtPrime q) _ _ _).toRingEquiv
  exact isCohenMacaulayLocal_of_ringEquiv e hQ_cm

/-! ## Section 4: Polynomial Ring and Finite Free Transfer -/

/-- Local Krull dimension inequality under an integral extension. -/
lemma ringKrullDim_atPrime_le_comap_of_isIntegral {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] [Algebra.IsIntegral A R] (P : Ideal R) [P.IsPrime] :
    ringKrullDim (Localization.AtPrime P) ≤
      ringKrullDim (Localization.AtPrime (Ideal.comap (algebraMap A R) P)) := by
  let p : Ideal A := Ideal.comap (algebraMap A R) P
  have hp : p.IsPrime := Ideal.comap_isPrime (algebraMap A R) P
  rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
  refine iSup_le fun s => ?_
  let f : Fin (s.length + 1) → PrimeSpectrum (Localization.AtPrime p) := fun i =>
    let Qi : Ideal R := Ideal.comap (algebraMap R (Localization.AtPrime P)) (s i).asIdeal
    have hQi_prime : Qi.IsPrime := Ideal.comap_isPrime _ _
    have hQi_le_P : Qi ≤ P := fun r hr => by
      by_contra hrP
      have hu : IsUnit (algebraMap R (Localization.AtPrime P) r) :=
        IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨r, hrP⟩
      exact (s i).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr hu)
    let qi : Ideal A := Ideal.comap (algebraMap A R) Qi
    have hqi_prime : qi.IsPrime := Ideal.comap_isPrime _ _
    have hqi_disj : Disjoint (p.primeCompl : Set A) (qi : Set A) := by
      rw [Set.disjoint_left]
      intro a ha hqa
      exact ha (hQi_le_P hqa)
    ⟨Ideal.map (algebraMap A (Localization.AtPrime p)) qi,
      IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) qi hqi_prime hqi_disj⟩
  have hf_strict : StrictMono f := by
    intro i j hij
    have hs : (s i).asIdeal < (s j).asIdeal := s.strictMono hij
    let Qi : Ideal R := Ideal.comap (algebraMap R (Localization.AtPrime P)) (s i).asIdeal
    let Qj : Ideal R := Ideal.comap (algebraMap R (Localization.AtPrime P)) (s j).asIdeal
    have hQi_prime : Qi.IsPrime := Ideal.comap_isPrime _ _
    have hQij : Qi < Qj := by
      refine lt_of_le_of_ne (Ideal.comap_mono hs.le) fun heq => hs.ne ?_
      have hi := IsLocalization.map_under P.primeCompl (Localization.AtPrime P) (s i).asIdeal
      have hj := IsLocalization.map_under P.primeCompl (Localization.AtPrime P) (s j).asIdeal
      rw [← hi, ← hj]
      exact congrArg (Ideal.map (algebraMap R (Localization.AtPrime P))) heq
    have hqij : Ideal.comap (algebraMap A R) Qi < Ideal.comap (algebraMap A R) Qj :=
      Ideal.IsIntegral.comap_lt_comap hQij
    have hQi_le_P : Qi ≤ P := fun r hr => by
      by_contra hrP
      exact (s i).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr
        (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨r, hrP⟩))
    have hQj_le_P : Qj ≤ P := fun r hr => by
      by_contra hrP
      exact (s j).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr
        (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨r, hrP⟩))
    have hqi_disj : Disjoint (p.primeCompl : Set A) (Ideal.comap (algebraMap A R) Qi : Set A) := by
      rw [Set.disjoint_left]; intro a ha hqa; exact ha (hQi_le_P hqa)
    have hqj_disj : Disjoint (p.primeCompl : Set A) (Ideal.comap (algebraMap A R) Qj : Set A) := by
      rw [Set.disjoint_left]; intro a ha hqa; exact ha (hQj_le_P hqa)
    have hqi_prime : (Ideal.comap (algebraMap A R) Qi).IsPrime := Ideal.comap_isPrime _ _
    have hqj_prime : (Ideal.comap (algebraMap A R) Qj).IsPrime := Ideal.comap_isPrime _ _
    change Ideal.map (algebraMap A (Localization.AtPrime p)) (Ideal.comap (algebraMap A R) Qi) <
      Ideal.map (algebraMap A (Localization.AtPrime p)) (Ideal.comap (algebraMap A R) Qj)
    refine lt_of_le_of_ne (Ideal.map_mono hqij.le) fun heq => hqij.ne ?_
    have hi := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) hqi_prime hqi_disj
    have hj := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl (Localization.AtPrime p) hqj_prime hqj_disj
    rw [← hi, ← hj, heq]
  let s' : LTSeries (PrimeSpectrum (Localization.AtPrime p)) :=
    ⟨s.length, f, fun i => hf_strict i.castSucc_lt_succ⟩
  exact le_iSup_of_le s' le_rfl

/-- Membership in `Ideal.map Polynomial.C I` is equivalent to every coefficient lying in `I`. -/
lemma mem_ideal_map_C_iff {R : Type*} [CommRing R] (I : Ideal R) (g : Polynomial R) :
    g ∈ Ideal.map Polynomial.C I ↔ ∀ k : ℕ, g.coeff k ∈ I := by
  constructor
  · intro hg
    let J : Ideal (Polynomial R) :=
      { carrier := { f | ∀ k, f.coeff k ∈ I }
        add_mem' := fun hf₁ hf₂ k => by rw [Polynomial.coeff_add]; exact I.add_mem (hf₁ k) (hf₂ k)
        zero_mem' := fun k => by simp
        smul_mem' := fun p f hf k => by
          change (p * f).coeff k ∈ I
          rw [Polynomial.coeff_mul]
          exact I.sum_mem fun x _ => I.mul_mem_left _ (hf x.2) }
    have hle : Ideal.map Polynomial.C I ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr k
      rw [Polynomial.coeff_C]
      split_ifs
      · exact hr
      · exact I.zero_mem
    exact hle hg
  · intro hg
    rw [Polynomial.as_sum_support_C_mul_X_pow g]
    refine Ideal.sum_mem _ fun k _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem Polynomial.C (hg k))

/-- Helper: localizing `R[X]` at `Q` is isomorphic to localizing `R_p[X]` at `Q'`. -/
lemma loc_polynomial_ringEquiv {R : Type*} [CommRing R] (Q : Ideal (Polynomial R)) [hQ : Q.IsPrime] :
    let p : Ideal R := Ideal.comap Polynomial.C Q
    let _ : p.IsPrime := Ideal.comap_isPrime Polynomial.C Q
    let Q' : Ideal (Polynomial (Localization.AtPrime p)) :=
      Ideal.map (Polynomial.mapRingHom (algebraMap R (Localization.AtPrime p))) Q
    ∃ (_ : Q'.IsPrime), Nonempty (Localization.AtPrime Q' ≃+* Localization.AtPrime Q) := by
  intro p hp Q'
  let A := Localization.AtPrime p
  let mapC : Polynomial R →+* Polynomial A := Polynomial.mapRingHom (algebraMap R A)
  let _ : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
  have _ : IsLocalization (Submonoid.map Polynomial.C p.primeCompl) (Polynomial A) :=
    Polynomial.isLocalization p.primeCompl A
  have hdisj : Disjoint (Submonoid.map Polynomial.C p.primeCompl : Set (Polynomial R)) (Q : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrQ
    exact hr hrQ
  have hQ'_prime : Q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.map Polynomial.C p.primeCompl) (Polynomial A) Q hQ hdisj
  have hQ'_comap : Ideal.comap mapC Q' = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.map Polynomial.C p.primeCompl) (Polynomial A) hQ hdisj
  refine ⟨hQ'_prime, ?_⟩
  let algR : Algebra (Polynomial R) (Localization.AtPrime Q') :=
    ((algebraMap (Polynomial A) (Localization.AtPrime Q')).comp mapC).toAlgebra
  have hloc : @IsLocalization (Polynomial R) _ Q.primeCompl (Localization.AtPrime Q') _ algR := by
    let _ := algR
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      have hf' : mapC f ∈ Q'.primeCompl := fun h => hf (by rw [← hQ'_comap]; exact h)
      exact IsLocalization.map_units (M := Q'.primeCompl) (Localization.AtPrime Q') ⟨mapC f, hf'⟩
    · intro z
      obtain ⟨g, t, rfl⟩ := IsLocalization.exists_mk'_eq Q'.primeCompl z
      obtain ⟨a, ⟨_, ⟨s₁, hs₁, rfl⟩⟩, hg⟩ :=
        IsLocalization.exists_mk'_eq (Submonoid.map Polynomial.C p.primeCompl) g
      obtain ⟨b, ⟨_, ⟨s₂, hs₂, rfl⟩⟩, ht⟩ :=
        IsLocalization.exists_mk'_eq (Submonoid.map Polynomial.C p.primeCompl) t.1
      have hs₁Q : Polynomial.C s₁ ∈ Q.primeCompl := hs₁
      have hs₂Q : Polynomial.C s₂ ∈ Q.primeCompl := hs₂
      have hbQ : b ∈ Q.primeCompl := by
        intro hbQ
        have h1 : mapC b = mapC (Polynomial.C s₂) * t.1 := by
          have := IsLocalization.mk'_spec' (M := Submonoid.map Polynomial.C p.primeCompl)
            (Polynomial A) b ⟨Polynomial.C s₂, ⟨s₂, hs₂, rfl⟩⟩
          rw [ht] at this; exact this.symm
        have h2 : mapC b ∈ Q' := Ideal.mem_map_of_mem mapC hbQ
        rw [h1] at h2
        rcases hQ'_prime.mem_or_mem h2 with hcs | htq
        · exact hs₂ (by change Polynomial.C s₂ ∈ Q; rw [← hQ'_comap]; exact hcs)
        · exact t.2 htq
      refine ⟨(a * Polynomial.C s₂, ⟨Polynomial.C s₁ * b, Q.primeCompl.mul_mem hs₁Q hbQ⟩), ?_⟩
      change IsLocalization.mk' (Localization.AtPrime Q') g t *
        algebraMap (Polynomial A) (Localization.AtPrime Q') (mapC (Polynomial.C s₁ * b)) =
        algebraMap (Polynomial A) (Localization.AtPrime Q') (mapC (a * Polynomial.C s₂))
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul]
      rw [← map_mul]
      congr 1
      rw [map_mul, map_mul]
      have hsg : mapC (Polynomial.C s₁) * g = mapC a := by
        have := IsLocalization.mk'_spec' (M := Submonoid.map Polynomial.C p.primeCompl)
          (Polynomial A) a ⟨Polynomial.C s₁, ⟨s₁, hs₁, rfl⟩⟩
        rw [hg] at this; exact this
      have hst : mapC (Polynomial.C s₂) * t.1 = mapC b := by
        have := IsLocalization.mk'_spec' (M := Submonoid.map Polynomial.C p.primeCompl)
          (Polynomial A) b ⟨Polynomial.C s₂, ⟨s₂, hs₂, rfl⟩⟩
        rw [ht] at this; exact this
      calc mapC (Polynomial.C s₁) * mapC b * g
          = mapC b * (mapC (Polynomial.C s₁) * g) := by ring
        _ = mapC b * mapC a := by rw [hsg]
        _ = (mapC (Polynomial.C s₂) * t.1) * mapC a := by rw [hst]
        _ = mapC a * mapC (Polynomial.C s₂) * t.1 := by ring
    · intro x y hxy
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Q'.primeCompl (Localization.AtPrime Q')).mp hxy
      obtain ⟨b, ⟨_, ⟨s, hs, rfl⟩⟩, htb⟩ :=
        IsLocalization.exists_mk'_eq (Submonoid.map Polynomial.C p.primeCompl) t.1
      have hbQ : b ∈ Q.primeCompl := by
        intro hbQ
        have h1 : mapC b = mapC (Polynomial.C s) * t.1 := by
          have := IsLocalization.mk'_spec' (M := Submonoid.map Polynomial.C p.primeCompl)
            (Polynomial A) b ⟨Polynomial.C s, ⟨s, hs, rfl⟩⟩
          rw [htb] at this; exact this.symm
        have h2 : mapC b ∈ Q' := Ideal.mem_map_of_mem mapC hbQ
        rw [h1] at h2
        rcases hQ'_prime.mem_or_mem h2 with hcs | htq
        · exact hs (by change Polynomial.C s ∈ Q; rw [← hQ'_comap]; exact hcs)
        · exact t.2 htq
      have hmul : mapC (b * x) = mapC (b * y) := by
        have hst : mapC (Polynomial.C s) * t.1 = mapC b := by
          have := IsLocalization.mk'_spec' (M := Submonoid.map Polynomial.C p.primeCompl)
            (Polynomial A) b ⟨Polynomial.C s, ⟨s, hs, rfl⟩⟩
          rw [htb] at this; exact this
        rw [map_mul, map_mul, ← hst, mul_assoc, mul_assoc]
        exact congrArg (mapC (Polynomial.C s) * ·) ht
      obtain ⟨⟨_, ⟨u, hu, rfl⟩⟩, huxy⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.map Polynomial.C p.primeCompl) (Polynomial A)).mp hmul
      exact ⟨⟨Polynomial.C u * b, Q.primeCompl.mul_mem hu hbQ⟩, by
        change (Polynomial.C u * b) * x = (Polynomial.C u * b) * y
        rw [mul_assoc, mul_assoc]; exact huxy⟩
  exact ⟨(@IsLocalization.algEquiv (Polynomial R) _ Q.primeCompl
    (Localization.AtPrime Q') _ algR hloc (Localization.AtPrime Q) _ _ _).toRingEquiv⟩

/-- Helper: `A[X]_{Q'}` is local CM when `(A, m)` is local CM and `Q'` lies over `m`. -/
lemma isCohenMacaulayLocal_polynomial_over_max {A : Type*} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (hA : IsCohenMacaulayLocal A)
    (Q' : Ideal (Polynomial A)) [hQ'_prime : Q'.IsPrime]
    (hQ'_over : Ideal.comap (Polynomial.C : A →+* Polynomial A) Q' = IsLocalRing.maximalIdeal A) :
    IsCohenMacaulayLocal (Localization.AtPrime Q') := by
  have : Q'.LiesOver (IsLocalRing.maximalIdeal A) := ⟨hQ'_over.symm⟩
  rcases hA with ⟨_, rs, hrs_mem, hrs_reg, hA_dim⟩
  have : Module.Flat A (Polynomial A) := Module.Flat.of_free
  have : Module.Flat (Polynomial A) (Localization.AtPrime Q') :=
    IsLocalization.flat (Localization.AtPrime Q') Q'.primeCompl
  have : Module.Flat A (Localization.AtPrime Q') := Module.Flat.trans A (Polynomial A) (Localization.AtPrime Q')
  let rs' : List (Localization.AtPrime Q') := rs.map (algebraMap A (Localization.AtPrime Q'))
  have hrs'_mem : ∀ y ∈ rs', y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q') := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
    change algebraMap (Polynomial A) (Localization.AtPrime Q') (Polynomial.C r) ∈ _
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q') Q' (Polynomial.C r)]
    show r ∈ Ideal.comap Polynomial.C Q'
    rw [hQ'_over]
    exact hrs_mem r hr
  have hrs'_wreg : IsWeaklyRegular (Localization.AtPrime Q') rs' :=
    IsWeaklyRegular.of_flat hrs_reg.toIsWeaklyRegular
  have hrs'_reg : IsRegular (Localization.AtPrime Q') rs' :=
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (Localization.AtPrime Q') hrs'_mem hrs'_wreg
  have hmC_le : Ideal.map Polynomial.C (IsLocalRing.maximalIdeal A) ≤ Q' := by
    rw [Ideal.map_le_iff_le_comap, hQ'_over]
  by_cases hEq : Q' = Ideal.map Polynomial.C (IsLocalRing.maximalIdeal A)
  · refine ⟨IsLocalization.isNoetherianRing Q'.primeCompl _ inferInstance, rs', hrs'_mem, hrs'_reg, ?_⟩
    have hht : Q'.height = (IsLocalRing.maximalIdeal A).height := by
      rw [hEq]
      exact Polynomial.height_map_C (IsLocalRing.maximalIdeal A)
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q' (Localization.AtPrime Q'),
      hht, IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hA_dim, List.length_map]
  · have hlt : Ideal.map Polynomial.C (IsLocalRing.maximalIdeal A) < Q' := lt_of_le_of_ne hmC_le (Ne.symm hEq)
    let κ := IsLocalRing.ResidueField A
    let π : Polynomial A →+* Polynomial κ := Polynomial.mapRingHom (IsLocalRing.residue A)
    have hπ_surj : Function.Surjective π := Polynomial.map_surjective _ IsLocalRing.residue_surjective
    have hπ_ker : RingHom.ker π = Ideal.map Polynomial.C (IsLocalRing.maximalIdeal A) := by
      ext g
      rw [RingHom.mem_ker, Polynomial.ext_iff, mem_ideal_map_C_iff]
      constructor
      · intro hg n
        have h0 := hg n
        simp only [π, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h0
        exact (IsLocalRing.residue_eq_zero_iff _).mp h0
      · intro hg n
        simp only [π, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr (hg n)
    let Qbar : Ideal (Polynomial κ) := Ideal.map π Q'
    have hQbar_prime : Qbar.IsPrime :=
      Ideal.map_isPrime_of_surjective hπ_surj (by rw [hπ_ker]; exact hmC_le)
    have hQbar_ne_bot : Qbar ≠ ⊥ := by
      intro hbot
      obtain ⟨g, hgQ', hgn⟩ := SetLike.exists_of_lt hlt
      have h0 : π g = 0 := by
        have : π g ∈ Qbar := Ideal.mem_map_of_mem π hgQ'
        rw [hbot, Ideal.mem_bot] at this; exact this
      exact hgn (hπ_ker ▸ h0)
    have hQbar_max : Qbar.IsMaximal := hQbar_prime.isMaximal hQbar_ne_bot
    have hQ'_max : Q'.IsMaximal := by
      have hcomap : Ideal.comap π Qbar = Q' := by
        ext g
        rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective π hπ_surj]
        constructor
        · rintro ⟨h, hhQ', hhg⟩
          have hsub : g - h ∈ RingHom.ker π := by rw [RingHom.mem_ker, map_sub, hhg, sub_self]
          rw [hπ_ker] at hsub
          simpa using Q'.add_mem hhQ' (hmC_le hsub)
        · intro hg; exact ⟨g, hg, rfl⟩
      rw [← hcomap]
      exact Ideal.comap_isMaximal_of_surjective π hπ_surj
    obtain ⟨g0, hg0Q', hg0_ne⟩ : ∃ g0 ∈ Q', π g0 ≠ 0 := by
      obtain ⟨g, hgQ', hgn⟩ := SetLike.exists_of_lt hlt
      exact ⟨g, hgQ', fun h0 => hgn (hπ_ker ▸ h0)⟩
    have hlc_ne : (π g0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
    let gbar : Polynomial κ := Polynomial.C (π g0).leadingCoeff⁻¹ * π g0
    have hgbar_monic : gbar.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlc_ne]
    let n := gbar.natDegree
    let f : Polynomial A :=
      Polynomial.X ^ n + ∑ i ∈ Finset.range n,
        Polynomial.C (Classical.choose (IsLocalRing.residue_surjective (gbar.coeff i))) * Polynomial.X ^ i
    have hf_monic : f.Monic := by
      have hdeg_sum : (∑ i ∈ Finset.range n,
          Polynomial.C (Classical.choose (IsLocalRing.residue_surjective (gbar.coeff i))) *
            Polynomial.X ^ i).degree < (n : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi => ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i _) (WithBot.coe_lt_coe.mpr hi_lt)
      exact Polynomial.monic_X_pow_add hdeg_sum
    have hπf : π f = gbar := by
      ext k
      have hcoeff : (π f).coeff k =
          (Polynomial.X ^ n : Polynomial κ).coeff k +
            ∑ i ∈ Finset.range n,
              (Polynomial.C (IsLocalRing.residue A
                (Classical.choose (IsLocalRing.residue_surjective (gbar.coeff i)))) *
                  Polynomial.X ^ i).coeff k := by
        simp only [f, π, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.coeff_add, Polynomial.finsetSum_coeff]
      rw [hcoeff]
      simp only [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow]
      by_cases hkn : k = n
      · subst hkn
        have hsum0 : ∑ i ∈ Finset.range n,
            (if n = i then IsLocalRing.residue A
              (Classical.choose (IsLocalRing.residue_surjective (gbar.coeff i))) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => if_neg (ne_of_gt (Finset.mem_range.mp hi))
        rw [if_pos rfl, hsum0, add_zero]
        exact hgbar_monic.coeff_natDegree.symm
      · rw [if_neg hkn, zero_add]
        by_cases hklt : k < n
        · rw [Finset.sum_eq_single k]
          · rw [if_pos rfl]
            exact Classical.choose_spec (IsLocalRing.residue_surjective (gbar.coeff k))
          · intro i _ hik; exact if_neg (Ne.symm hik)
          · intro hknr; exact absurd (Finset.mem_range.mpr hklt) hknr
        · have hgt : n < k := by omega
          rw [Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega))]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt hgt).symm
    have hfQ' : f ∈ Q' := by
      obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (π g0).leadingCoeff⁻¹
      have hdiff : π (f - Polynomial.C c * g0) = 0 := by
        rw [map_sub, map_mul, hπf]
        have hπc : π (Polynomial.C c) = Polynomial.C (π g0).leadingCoeff⁻¹ := by
          simp only [π, Polynomial.coe_mapRingHom, Polynomial.map_C, hc]
        rw [hπc, sub_self]
      have hker : f - Polynomial.C c * g0 ∈ Ideal.map Polynomial.C (IsLocalRing.maximalIdeal A) :=
        hπ_ker ▸ hdiff
      have hcg : Polynomial.C c * g0 ∈ Q' := Q'.mul_mem_left _ hg0Q'
      simpa using Q'.add_mem (hmC_le hker) hcg
    let f' : Localization.AtPrime Q' := algebraMap (Polynomial A) (Localization.AtPrime Q') f
    have hf'_mem : f' ∈ IsLocalRing.maximalIdeal (Localization.AtPrime Q') :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q') Q' f).mpr hfQ'
    have hf'_reg_mod : IsSMulRegular
        (Localization.AtPrime Q' ⧸ (Ideal.ofList rs' • (⊤ : Submodule (Localization.AtPrime Q') (Localization.AtPrime Q'))))
        f' := by
      let I : Ideal A := Ideal.ofList rs
      let B := A ⧸ I
      let ψ : Polynomial A →+* Polynomial B := Polynomial.mapRingHom (Ideal.Quotient.mk I)
      have hfB_monic : (ψ f).Monic := hf_monic.map (Ideal.Quotient.mk I)
      have hfB_reg : IsSMulRegular (Polynomial B) (ψ f) := hfB_monic.isRegular.left
      have hker_ψ : RingHom.ker ψ = Ideal.map Polynomial.C I := by
        ext g
        rw [RingHom.mem_ker, Polynomial.ext_iff, mem_ideal_map_C_iff]
        constructor
        · intro h k
          have h0 := h k
          simp only [ψ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h0
          exact Ideal.Quotient.eq_zero_iff_mem.mp h0
        · intro h k
          simp only [ψ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (h k)
      let eB : (Polynomial A ⧸ Ideal.map Polynomial.C I) ≃+* Polynomial B :=
        (Ideal.quotEquivOfEq hker_ψ.symm).trans
          (RingHom.quotientKerEquivOfSurjective (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective))
      have hf_reg_quot : IsSMulRegular (Polynomial A ⧸ Ideal.map Polynomial.C I) f := by
        intro x y hxy
        apply eB.injective
        apply hfB_reg
        have heq : ∀ z : Polynomial A ⧸ Ideal.map Polynomial.C I,
            eB (f • z) = ψ f * eB z := fun z => by
          obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
          change ψ (f * g) = ψ f * ψ g
          exact map_mul ψ f g
        change ψ f * eB x = ψ f * eB y
        rw [← heq x, ← heq y]
        exact congrArg eB hxy
      have hI_eq : Ideal.ofList rs' • (⊤ : Submodule (Localization.AtPrime Q') (Localization.AtPrime Q')) =
          Ideal.map (algebraMap (Polynomial A) (Localization.AtPrime Q')) (Ideal.map Polynomial.C I) := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.map_map]
        have hcomp : (algebraMap (Polynomial A) (Localization.AtPrime Q')).comp Polynomial.C =
            algebraMap A (Localization.AtPrime Q') := rfl
        rw [hcomp]
        have hmap_ofList : ∀ l : List A,
            Ideal.ofList (l.map (algebraMap A (Localization.AtPrime Q'))) =
              Ideal.map (algebraMap A (Localization.AtPrime Q')) (Ideal.ofList l) := by
          intro l
          induction l with
          | nil => simp [Ideal.ofList_nil]
          | cons a t ih =>
            simp only [List.map_cons, Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span,
              Set.image_singleton, ih]
        exact hmap_ofList rs
      intro z₁ z₂ hz
      rw [← sub_eq_zero] at hz ⊢
      rw [← smul_sub] at hz
      obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (z₁ - z₂)
      rw [← hw] at hz ⊢
      change Submodule.Quotient.mk (f' * w) = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero, hI_eq] at hz ⊢
      obtain ⟨g, t, rfl⟩ := IsLocalization.exists_mk'_eq Q'.primeCompl w
      have hfg : IsLocalization.mk' (Localization.AtPrime Q') (f * g) t ∈
          Ideal.map (algebraMap (Polynomial A) (Localization.AtPrime Q')) (Ideal.map Polynomial.C I) := by
        have hmul : f' * IsLocalization.mk' (Localization.AtPrime Q') g t =
            IsLocalization.mk' (Localization.AtPrime Q') (f * g) t :=
          IsLocalization.mul_mk'_eq_mk'_of_mul (M := Q'.primeCompl) f g t
        rwa [hmul] at hz
      rw [IsLocalization.mem_map_algebraMap_iff Q'.primeCompl (Localization.AtPrime Q')] at hfg
      rcases hfg with ⟨⟨⟨a, haI⟩, s⟩, hsa⟩
      have heq_loc : algebraMap (Polynomial A) (Localization.AtPrime Q') (s.1 * (f * g)) =
          algebraMap (Polynomial A) (Localization.AtPrime Q') (t.1 * a) := by
        have h1 : algebraMap (Polynomial A) (Localization.AtPrime Q') s.1 *
            IsLocalization.mk' (Localization.AtPrime Q') (f * g) t =
            algebraMap (Polynomial A) (Localization.AtPrime Q') a := by
          simpa [mul_comm] using hsa
        calc algebraMap (Polynomial A) (Localization.AtPrime Q') (s.1 * (f * g))
            = algebraMap (Polynomial A) (Localization.AtPrime Q') t.1 *
                (algebraMap (Polynomial A) (Localization.AtPrime Q') s.1 *
                  IsLocalization.mk' (Localization.AtPrime Q') (f * g) t) := by
                rw [map_mul, mul_left_comm, IsLocalization.mk'_spec', map_mul]
          _ = algebraMap (Polynomial A) (Localization.AtPrime Q') t.1 *
                algebraMap (Polynomial A) (Localization.AtPrime Q') a := by rw [h1]
          _ = algebraMap (Polynomial A) (Localization.AtPrime Q') (t.1 * a) := by rw [map_mul]
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists Q'.primeCompl (Localization.AtPrime Q')).mp heq_loc
      have hmemI : f * (u.1 * s.1 * g) ∈ Ideal.map Polynomial.C I := by
        have h1 : f * (u.1 * s.1 * g) = u.1 * (t.1 * a) := by
          calc f * (u.1 * s.1 * g) = u.1 * (s.1 * (f * g)) := by ring
            _ = u.1 * (t.1 * a) := hu
        rw [h1]
        exact (Ideal.map Polynomial.C I).mul_mem_left _ ((Ideal.map Polynomial.C I).mul_mem_left _ haI)
      have hug_mem : u.1 * s.1 * g ∈ Ideal.map Polynomial.C I := by
        have hq0 : f • (Ideal.Quotient.mk (Ideal.map Polynomial.C I) (u.1 * s.1 * g)) = 0 := by
          change Ideal.Quotient.mk _ (f * (u.1 * s.1 * g)) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmemI
        exact Ideal.Quotient.eq_zero_iff_mem.mp (isSMulRegular_eq_zero hf_reg_quot hq0)
      rw [IsLocalization.mem_map_algebraMap_iff Q'.primeCompl (Localization.AtPrime Q')]
      refine ⟨(⟨u.1 * s.1 * g, hug_mem⟩, ⟨u.1 * s.1 * t.1, Q'.primeCompl.mul_mem
        (Q'.primeCompl.mul_mem u.2 s.2) t.2⟩), ?_⟩
      change IsLocalization.mk' (Localization.AtPrime Q') g t *
          algebraMap (Polynomial A) (Localization.AtPrime Q') (u.1 * s.1 * t.1) =
        algebraMap (Polynomial A) (Localization.AtPrime Q') (u.1 * s.1 * g)
      rw [mul_comm, map_mul, mul_assoc, IsLocalization.mk'_spec', ← map_mul]
    have : IsNoetherianRing (Localization.AtPrime Q') :=
      IsLocalization.isNoetherianRing Q'.primeCompl _ inferInstance
    have hreg_ext : IsRegular (Localization.AtPrime Q') (rs' ++ [f']) :=
      isRegular_append_singleton_of_max hrs'_mem hf'_mem hrs'_reg hf'_reg_mod
    refine ⟨inferInstance, rs' ++ [f'], ?_, hreg_ext, ?_⟩
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact hrs'_mem y h
      · simp at h; subst h; exact hf'_mem
    · rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q' (Localization.AtPrime Q'),
        Polynomial.height_eq_height_add_one (IsLocalRing.maximalIdeal A) Q',
        WithBot.coe_add, IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hA_dim,
        List.length_append, List.length_map, List.length_singleton]
      norm_cast

/-- Polynomial ring over a Cohen-Macaulay ring is Cohen-Macaulay. -/
lemma isCohenMacaulay_polynomial {R : Type*} [CommRing R] (hR : IsCohenMacaulay R) :
    IsCohenMacaulay (Polynomial R) := by
  rw [isCohenMacaulay_iff_local] at hR ⊢
  have : IsNoetherianRing R := hR.1
  refine ⟨inferInstance, fun Q hQ => ?_⟩
  let p : Ideal R := Ideal.comap Polynomial.C Q
  have hp : p.IsPrime := Ideal.comap_isPrime Polynomial.C Q
  let A := Localization.AtPrime p
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.primeCompl A hR.1
  obtain ⟨hQ'_prime, ⟨e⟩⟩ := loc_polynomial_ringEquiv Q
  let Q' : Ideal (Polynomial A) := Ideal.map (Polynomial.mapRingHom (algebraMap R A)) Q
  have hQ'_over : Ideal.comap (Polynomial.C : A →+* Polynomial A) Q' = IsLocalRing.maximalIdeal A := by
    apply le_antisymm
    · intro a ha
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      exact hQ'_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q' ha (hu.map Polynomial.C))
    · intro a ha
      obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl a
      have hrp : r ∈ p := by
        have h1 : algebraMap R A r = algebraMap R A s * IsLocalization.mk' A r s :=
          (IsLocalization.mk'_spec' A r s).symm
        have h2 : algebraMap R A r ∈ IsLocalRing.maximalIdeal A :=
          h1 ▸ (IsLocalRing.maximalIdeal A).mul_mem_left _ ha
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A p r).mp h2
      have hu : IsUnit (Polynomial.C (algebraMap R A s)) :=
        (IsLocalization.map_units A s).map Polynomial.C
      have hmul : Polynomial.C (algebraMap R A s) * Polynomial.C (IsLocalization.mk' A r s) ∈ Q' := by
        rw [← map_mul, IsLocalization.mk'_spec']
        have hC : Polynomial.C (algebraMap R A r) =
            (Polynomial.mapRingHom (algebraMap R A)) (Polynomial.C r) := by simp
        rw [hC]
        exact Ideal.mem_map_of_mem _ hrp
      exact (Ideal.unit_mul_mem_iff_mem Q' hu).mp hmul
  exact isCohenMacaulayLocal_of_ringEquiv e (isCohenMacaulayLocal_polynomial_over_max (hR.2 p) Q' hQ'_over)

/-- Multivariate polynomial ring `MvPolynomial (Fin d) K` over a field `K` is Cohen-Macaulay. -/
lemma isCohenMacaulay_mvPolynomial_fin (K : Type*) [Field K] :
    ∀ d : ℕ, IsCohenMacaulay (MvPolynomial (Fin d) K) := by
  intro d
  induction d with
  | zero =>
    exact isCohenMacaulay_of_ringEquiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm
      (isCohenMacaulay_of_field K)
  | succ d ih =>
    let e : Polynomial (MvPolynomial (Fin d) K) ≃+* MvPolynomial (Fin (d + 1)) K :=
      (MvPolynomial.finSuccEquiv K d).toRingEquiv.symm
    exact isCohenMacaulay_of_ringEquiv e (isCohenMacaulay_polynomial ih)

/-- If a `K`-algebra `R` is a finite free module over `MvPolynomial (Fin d) K`, then `R` is
Cohen-Macaulay at every prime ideal. -/
theorem isCohenMacaulay_of_finite_free_mvPolynomial {K R : Type*} [Field K] [CommRing R]
    {d : ℕ} [Algebra (MvPolynomial (Fin d) K) R]
    [Module.Finite (MvPolynomial (Fin d) K) R] [Module.Free (MvPolynomial (Fin d) K) R] :
    IsCohenMacaulay R := by
  let A := MvPolynomial (Fin d) K
  have hA_cm : IsCohenMacaulay A := isCohenMacaulay_mvPolynomial_fin K d
  have : IsNoetherianRing A := hA_cm.1
  have : IsNoetherian A R := isNoetherian_of_isNoetherianRing_of_finite A R
  have : IsNoetherianRing R := isNoetherian_of_tower A (S := R) (M := R) inferInstance
  have : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  refine ⟨inferInstance, fun P hP => ?_⟩
  let p : Ideal A := Ideal.comap (algebraMap A R) P
  have hp : p.IsPrime := Ideal.comap_isPrime (algebraMap A R) P
  rcases hA_cm.2 p with ⟨rs, hrs_mem, hrs_reg, hAp_dim⟩
  have hcomap_le : p.primeCompl ≤ Submonoid.comap (algebraMap A R) P.primeCompl := fun a ha => ha
  let φ : Localization.AtPrime p →+* Localization.AtPrime P :=
    IsLocalization.map (M := p.primeCompl) (T := P.primeCompl) (Localization.AtPrime P)
      (algebraMap A R) hcomap_le
  let algP : Algebra (Localization.AtPrime p) (Localization.AtPrime P) := φ.toAlgebra
  have hst : @IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime P)
      Algebra.toSMul algP.toSMul Algebra.toSMul := by
    let _ := algP
    exact IsScalarTower.of_algebraMap_eq (fun a => by
      change algebraMap R (Localization.AtPrime P) (algebraMap A R a) =
        φ (algebraMap A (Localization.AtPrime p) a)
      exact (IsLocalization.map_eq (M := p.primeCompl) (T := P.primeCompl) hcomap_le a).symm)
  have : Module.Flat A R := Module.Flat.of_free
  have : Module.Flat R (Localization.AtPrime P) := IsLocalization.flat (Localization.AtPrime P) P.primeCompl
  have : Module.Flat A (Localization.AtPrime P) := Module.Flat.trans A R (Localization.AtPrime P)
  have hlocMod : IsLocalizedModule p.primeCompl (LinearMap.id : Localization.AtPrime P →ₗ[A] Localization.AtPrime P) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      have hu : IsUnit (algebraMap R (Localization.AtPrime P) (algebraMap A R a)) :=
        IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) ⟨algebraMap A R a, ha⟩
      have heq : (Algebra.lmul A (Localization.AtPrime P))
          (algebraMap R (Localization.AtPrime P) (algebraMap A R a)) =
          algebraMap A (Module.End A (Localization.AtPrime P)) a := by
        ext x
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply A R (Localization.AtPrime P)]
      rw [← heq]
      exact hu.map (Algebra.lmul A (Localization.AtPrime P))
    · intro x; exact ⟨(x, 1), by simp⟩
    · intro x y hxy; exact ⟨1, by simpa using hxy⟩
  have hflat : @Module.Flat (Localization.AtPrime p) (Localization.AtPrime P) _ _ algP.toModule := by
    let _ := algP
    have _ := hst
    exact Module.Flat.of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
      (LinearMap.id : Localization.AtPrime P →ₗ[A] Localization.AtPrime P)
  let rs' : List (Localization.AtPrime P) := rs.map φ
  have hrs'_mem : ∀ y ∈ rs', y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    have hap : a ∈ p := by
      have h1 : algebraMap A (Localization.AtPrime p) a =
          algebraMap A (Localization.AtPrime p) s * IsLocalization.mk' (Localization.AtPrime p) a s :=
        (IsLocalization.mk'_spec' _ a s).symm
      have h2 : algebraMap A (Localization.AtPrime p) a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) :=
        h1 ▸ (IsLocalRing.maximalIdeal _).mul_mem_left _ (hrs_mem _ hx)
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p a).mp h2
    have hmk : φ (IsLocalization.mk' (Localization.AtPrime p) a s) =
        IsLocalization.mk' (Localization.AtPrime P) (algebraMap A R a) ⟨algebraMap A R s.1, s.2⟩ :=
      IsLocalization.map_mk' (M := p.primeCompl) (T := P.primeCompl) hcomap_le a s
    rw [hmk, IsLocalization.mk'_eq_mul_mk'_one]
    exact (IsLocalRing.maximalIdeal _).mul_mem_right _
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P (algebraMap A R a)).mpr hap)
  have hrs'_wreg : IsWeaklyRegular (Localization.AtPrime P) rs' := by
    let _ := algP
    have _ := hflat
    exact IsWeaklyRegular.of_flat hrs_reg.toIsWeaklyRegular
  have hrs'_reg : IsRegular (Localization.AtPrime P) rs' :=
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (Localization.AtPrime P) hrs'_mem hrs'_wreg
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have hge : (rs'.length : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) :=
    length_le_ringKrullDim_of_isRegular hrs'_mem hrs'_reg
  have hle : ringKrullDim (Localization.AtPrime P) ≤ (rs'.length : WithBot ℕ∞) := by
    rw [List.length_map, ← hAp_dim]
    exact ringKrullDim_atPrime_le_comap_of_isIntegral P
  exact ⟨rs', hrs'_mem, hrs'_reg, le_antisymm hle hge⟩

end MO167385

end CMBase

section ConeFarkas

open scoped BigOperators Classical

namespace MO167385

/-! ## Section 1: Dot Product and Rational Cones on `Fin d → ℚ` -/

def dot {d : ℕ} (u v : Fin d → ℚ) : ℚ := ∑ i, u i * v i

lemma dot_comm {d : ℕ} (u v : Fin d → ℚ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

lemma dot_zero_left {d : ℕ} (v : Fin d → ℚ) : dot 0 v = 0 := by
  simp [dot]

lemma dot_zero_right {d : ℕ} (u : Fin d → ℚ) : dot u 0 = 0 := by
  simp [dot]

lemma dot_add_left {d : ℕ} (u₁ u₂ v : Fin d → ℚ) : dot (u₁ + u₂) v = dot u₁ v + dot u₂ v := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {d : ℕ} (u v₁ v₂ : Fin d → ℚ) : dot u (v₁ + v₂) = dot u v₁ + dot u v₂ := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {d : ℕ} (u₁ u₂ v : Fin d → ℚ) : dot (u₁ - u₂) v = dot u₁ v - dot u₂ v := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {d : ℕ} (u v₁ v₂ : Fin d → ℚ) : dot u (v₁ - v₂) = dot u v₁ - dot u v₂ := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_neg_left {d : ℕ} (u v : Fin d → ℚ) : dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma dot_neg_right {d : ℕ} (u v : Fin d → ℚ) : dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_smul_left {d : ℕ} (c : ℚ) (u v : Fin d → ℚ) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {d : ℕ} (c : ℚ) (u v : Fin d → ℚ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℚ) (v : Fin d → ℚ) :
    dot (∑ i ∈ s, f i) v = ∑ i ∈ s, dot (f i) v := by
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, ih]

lemma dot_sum_right {d : ℕ} {ι : Type*} (u : Fin d → ℚ) (s : Finset ι) (f : ι → Fin d → ℚ) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl fun i _ => dot_comm _ _

lemma dot_eq_zero_of_forall_dot_eq_zero {d : ℕ} {u : Fin d → ℚ}
    (h : ∀ v : Fin d → ℚ, dot u v = 0) : u = 0 := by
  ext i
  have hi := h (Pi.single i (1 : ℚ))
  simpa [dot, Pi.single_apply] using hi

def dotLinearMap {d : ℕ} (u : Fin d → ℚ) : (Fin d → ℚ) →ₗ[ℚ] ℚ where
  toFun := dot u
  map_add' := dot_add_right u
  map_smul' c v := by simp [dot_smul_right]

/-- The rational polyhedral cone generated by a finite family `v : Fin s → (Fin d → ℚ)`. -/
def InCone {d s : ℕ} (v : Fin s → (Fin d → ℚ)) (x : Fin d → ℚ) : Prop :=
  ∃ c : Fin s → ℚ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i

lemma inCone_zero {d s : ℕ} (v : Fin s → (Fin d → ℚ)) : InCone v 0 :=
  ⟨0, fun _ => le_rfl, by simp⟩

lemma inCone_gen {d s : ℕ} (v : Fin s → (Fin d → ℚ)) (i : Fin s) : InCone v (v i) :=
  ⟨Pi.single i 1, fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h],
    by simp [Pi.single_apply]⟩

lemma inCone_add {d s : ℕ} {v : Fin s → (Fin d → ℚ)} {x y : Fin d → ℚ}
    (hx : InCone v x) (hy : InCone v y) : InCone v (x + y) := by
  rcases hx with ⟨c₁, hc₁, rfl⟩
  rcases hy with ⟨c₂, hc₂, rfl⟩
  refine ⟨c₁ + c₂, fun i => add_nonneg (hc₁ i) (hc₂ i), ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

lemma inCone_smul {d s : ℕ} {v : Fin s → (Fin d → ℚ)} {a : ℚ} {x : Fin d → ℚ}
    (ha : 0 ≤ a) (hx : InCone v x) : InCone v (a • x) := by
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]

lemma dot_nonneg_of_inCone {d s : ℕ} {v : Fin s → (Fin d → ℚ)} {f x : Fin d → ℚ}
    (hf : ∀ i, 0 ≤ dot f (v i)) (hx : InCone v x) : 0 ≤ dot f x := by
  rcases hx with ⟨c, hc, rfl⟩
  rw [dot_sum_right]
  exact Finset.sum_nonneg fun i _ => by rw [dot_smul_right]; exact mul_nonneg (hc i) (hf i)

/-! ## Section 2: Fourier-Motzkin Elimination, Weyl-Minkowski, and Farkas Lemma -/

/-- One-variable Fourier-Motzkin equivalence over `ℚ`. -/
lemma fourier_motzkin_1d (L : List (ℚ × ℚ)) :
    (∃ t : ℚ, ∀ p ∈ L, 0 ≤ p.1 * t + p.2) ↔
      (∀ p ∈ L, p.1 = 0 → 0 ≤ p.2) ∧
      (∀ p ∈ L, ∀ q ∈ L, 0 < p.1 → q.1 < 0 → 0 ≤ p.1 * q.2 + (-q.1) * p.2) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun p hp hp0 => ?_, fun p hp q hq hp1 hq1 => ?_⟩
    · have := ht p hp; rw [hp0, zero_mul, zero_add] at this; exact this
    · have h1 := ht p hp
      have h2 := ht q hq
      have h3 : 0 ≤ (-q.1) * (p.1 * t + p.2) := mul_nonneg (by linarith) h1
      have h4 : 0 ≤ p.1 * (q.1 * t + q.2) := mul_nonneg (le_of_lt hp1) h2
      linarith
  · rintro ⟨hzero, hpair⟩
    let posS : Finset ℚ := ((L.filter (fun p => decide (0 < p.1))).map (fun p => -p.2 / p.1)).toFinset
    let negS : Finset ℚ := ((L.filter (fun q => decide (q.1 < 0))).map (fun q => q.2 / (-q.1))).toFinset
    have hle_all : ∀ a ∈ posS, ∀ b ∈ negS, a ≤ b := by
      intro a ha b hb
      rw [List.mem_toFinset] at ha hb
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
      rcases List.mem_filter.mp hp with ⟨hpL, hp1⟩
      rcases List.mem_filter.mp hq with ⟨hqL, hq1⟩
      have hp_pos : 0 < p.1 := of_decide_eq_true hp1
      have hq_neg : q.1 < 0 := of_decide_eq_true hq1
      have hq_pos : 0 < -q.1 := by linarith
      have hcomb := hpair p hpL q hqL hp_pos hq_neg
      rw [div_le_div_iff₀ hp_pos hq_pos]
      linarith
    have hex : ∃ t : ℚ, (∀ a ∈ posS, a ≤ t) ∧ (∀ b ∈ negS, t ≤ b) := by
      by_cases hpos : posS.Nonempty
      · refine ⟨posS.max' hpos, fun a ha => Finset.le_max' posS a ha, fun b hb => ?_⟩
        exact (Finset.max'_le_iff posS hpos).mpr fun a ha => hle_all a ha b hb
      · rw [Finset.not_nonempty_iff_eq_empty] at hpos
        by_cases hneg : negS.Nonempty
        · refine ⟨negS.min' hneg, fun a ha => by rw [hpos] at ha; simp at ha,
            fun b hb => Finset.min'_le negS b hb⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hneg
          exact ⟨0, fun a ha => by rw [hpos] at ha; simp at ha,
            fun b hb => by rw [hneg] at hb; simp at hb⟩
    rcases hex with ⟨t, ht_lo, ht_hi⟩
    refine ⟨t, fun p hp => ?_⟩
    rcases lt_trichotomy p.1 0 with hneg | h0 | hpos
    · have hmem : p.2 / (-p.1) ∈ negS := by
        rw [List.mem_toFinset]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true hneg⟩)
      have htb : t ≤ p.2 / (-p.1) := ht_hi _ hmem
      have hpos' : 0 < -p.1 := by linarith
      have hmul := (le_div_iff₀ hpos').mp htb
      linarith
    · rw [h0, zero_mul, zero_add]; exact hzero p hp h0
    · have hmem : -p.2 / p.1 ∈ posS := by
        rw [List.mem_toFinset]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, decide_eq_true hpos⟩)
      have hta : -p.2 / p.1 ≤ t := ht_lo _ hmem
      have hmul := (div_le_iff₀ hpos).mp hta
      linarith

/-- Multi-variable Fourier-Motzkin elimination over `ℚ`. -/
lemma fourier_motzkin_elim {d : ℕ} :
    ∀ (k : ℕ) (L : List ((Fin k → ℚ) × (Fin d → ℚ))),
      ∃ L' : List (Fin d → ℚ), ∀ x : Fin d → ℚ,
        (∃ c : Fin k → ℚ, ∀ ab ∈ L, 0 ≤ dot ab.1 c + dot ab.2 x) ↔
          ∀ b ∈ L', 0 ≤ dot b x := by
  intro k
  induction k with
  | zero =>
    intro L
    refine ⟨L.map Prod.snd, fun x => ?_⟩
    constructor
    · rintro ⟨c, hc⟩ b hb
      rcases List.mem_map.mp hb with ⟨ab, hab, rfl⟩
      have := hc ab hab
      simpa [dot] using this
    · intro h
      refine ⟨Fin.elim0, fun ab hab => ?_⟩
      simpa [dot] using h ab.2 (List.mem_map_of_mem hab)
  | succ k ih =>
    intro L
    let tailVec : (Fin (k + 1) → ℚ) → (Fin k → ℚ) := fun a i => a i.succ
    let L0 : List ((Fin k → ℚ) × (Fin d → ℚ)) :=
      (L.filter (fun ab => decide (ab.1 0 = 0))).map (fun ab => (tailVec ab.1, ab.2))
    let Lpos := L.filter (fun ab => decide (0 < ab.1 0))
    let Lneg := L.filter (fun ab => decide (ab.1 0 < 0))
    let Lpn : List ((Fin k → ℚ) × (Fin d → ℚ)) :=
      Lpos.flatMap fun p => Lneg.map fun q =>
        (p.1 0 • tailVec q.1 + (-q.1 0) • tailVec p.1,
         p.1 0 • q.2 + (-q.1 0) • p.2)
    obtain ⟨L', hL'⟩ := ih (L0 ++ Lpn)
    refine ⟨L', fun x => ?_⟩
    rw [← hL' x]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun i => c i.succ, fun ab hab => ?_⟩
      have h1d : ∃ t : ℚ, ∀ p ∈ L.map (fun ab => (ab.1 0, dot (tailVec ab.1) (fun i => c i.succ) + dot ab.2 x)),
          0 ≤ p.1 * t + p.2 := by
        refine ⟨c 0, fun p hp => ?_⟩
        rcases List.mem_map.mp hp with ⟨ab', hab', rfl⟩
        have hdot : dot ab'.1 c = ab'.1 0 * c 0 + dot (tailVec ab'.1) (fun i => c i.succ) := by
          simp only [dot, tailVec, Fin.sum_univ_succ]
        have := hc ab' hab'
        linarith
      have hfm := (fourier_motzkin_1d _).mp h1d
      rcases List.mem_append.mp hab with h0 | hpn
      · rcases List.mem_map.mp h0 with ⟨ab', hab', rfl⟩
        rcases List.mem_filter.mp hab' with ⟨habL, hab0⟩
        exact hfm.1 _ (List.mem_map_of_mem habL) (of_decide_eq_true hab0)
      · rcases List.mem_flatMap.mp hpn with ⟨p, hp, hqmem⟩
        rcases List.mem_map.mp hqmem with ⟨q, hq, rfl⟩
        rcases List.mem_filter.mp hp with ⟨hpL, hppos⟩
        rcases List.mem_filter.mp hq with ⟨hqL, hqneg⟩
        have hcomb := hfm.2 _ (List.mem_map_of_mem hpL) _ (List.mem_map_of_mem hqL)
          (of_decide_eq_true hppos) (of_decide_eq_true hqneg)
        have heq : dot (p.1 0 • tailVec q.1 + (-q.1 0) • tailVec p.1) (fun i => c i.succ) +
            dot (p.1 0 • q.2 + (-q.1 0) • p.2) x =
            p.1 0 * (dot (tailVec q.1) (fun i => c i.succ) + dot q.2 x) +
            (-q.1 0) * (dot (tailVec p.1) (fun i => c i.succ) + dot p.2 x) := by
          rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left]
          ring
        linarith
    · rintro ⟨c', hc'⟩
      let f1 : ((Fin (k + 1) → ℚ) × (Fin d → ℚ)) → ℚ × ℚ :=
        fun ab => (ab.1 0, dot (tailVec ab.1) c' + dot ab.2 x)
      let L1 : List (ℚ × ℚ) := L.map f1
      have hfm : (∀ p ∈ L1, p.1 = 0 → 0 ≤ p.2) ∧
          (∀ p ∈ L1, ∀ q ∈ L1, 0 < p.1 → q.1 < 0 → 0 ≤ p.1 * q.2 + (-q.1) * p.2) := by
        refine ⟨fun p hp hp0 => ?_, fun p hp q hq hppos hqneg => ?_⟩
        · rcases List.mem_map.mp hp with ⟨ab, habL, rfl⟩
          have hmem0 : (tailVec ab.1, ab.2) ∈ L0 :=
            List.mem_map_of_mem (List.mem_filter.mpr ⟨habL, decide_eq_true hp0⟩)
          exact hc' (tailVec ab.1, ab.2) (List.mem_append_left Lpn hmem0)
        · rcases List.mem_map.mp hp with ⟨ab₁, hab₁L, rfl⟩
          rcases List.mem_map.mp hq with ⟨ab₂, hab₂L, rfl⟩
          have hmem_p : ab₁ ∈ Lpos := List.mem_filter.mpr ⟨hab₁L, decide_eq_true hppos⟩
          have hmem_q : ab₂ ∈ Lneg := List.mem_filter.mpr ⟨hab₂L, decide_eq_true hqneg⟩
          let pair : (Fin k → ℚ) × (Fin d → ℚ) :=
            (ab₁.1 0 • tailVec ab₂.1 + (-ab₂.1 0) • tailVec ab₁.1,
             ab₁.1 0 • ab₂.2 + (-ab₂.1 0) • ab₁.2)
          have hmem_pn : pair ∈ Lpn :=
            List.mem_flatMap.mpr ⟨ab₁, hmem_p, List.mem_map_of_mem hmem_q⟩
          have h := hc' pair (List.mem_append_right L0 hmem_pn)
          change 0 ≤ dot (ab₁.1 0 • tailVec ab₂.1 + (-ab₂.1 0) • tailVec ab₁.1) c' +
            dot (ab₁.1 0 • ab₂.2 + (-ab₂.1 0) • ab₁.2) x at h
          rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left, dot_smul_left, dot_smul_left] at h
          change 0 ≤ ab₁.1 0 * (dot (tailVec ab₂.1) c' + dot ab₂.2 x) +
            (-ab₂.1 0) * (dot (tailVec ab₁.1) c' + dot ab₁.2 x)
          linarith
      obtain ⟨t, ht⟩ := (fourier_motzkin_1d L1).mpr hfm
      refine ⟨Fin.cons t c', fun ab hab => ?_⟩
      have hdot : dot ab.1 (Fin.cons t c') = ab.1 0 * t + dot (tailVec ab.1) c' := by
        simp only [dot, tailVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have h1 := ht (f1 ab) (List.mem_map_of_mem hab)
      change 0 ≤ ab.1 0 * t + (dot (tailVec ab.1) c' + dot ab.2 x) at h1
      linarith

/-- Weyl-Minkowski theorem over `ℚ`: every finitely generated rational cone is an intersection of
finitely many closed rational half-spaces. -/
theorem exists_halfspaces_of_cone {d s : ℕ} (v : Fin s → (Fin d → ℚ)) :
    ∃ (r : ℕ) (σ : Fin r → (Fin d → ℚ)),
      ∀ x : Fin d → ℚ, InCone v x ↔ ∀ j : Fin r, 0 ≤ dot (σ j) x := by
  let L_nonneg : List ((Fin s → ℚ) × (Fin d → ℚ)) :=
    (List.finRange s).map fun i => (Pi.single i (1 : ℚ), 0)
  let L_pos : List ((Fin s → ℚ) × (Fin d → ℚ)) :=
    (List.finRange d).map fun k => (fun i => -v i k, Pi.single k (1 : ℚ))
  let L_neg : List ((Fin s → ℚ) × (Fin d → ℚ)) :=
    (List.finRange d).map fun k => (fun i => v i k, Pi.single k (-1 : ℚ))
  obtain ⟨L', hL'⟩ := fourier_motzkin_elim s (L_nonneg ++ L_pos ++ L_neg)
  refine ⟨L'.length, fun j => L'.get j, fun x => ?_⟩
  have hiff : InCone v x ↔ ∃ c : Fin s → ℚ, ∀ ab ∈ L_nonneg ++ L_pos ++ L_neg, 0 ≤ dot ab.1 c + dot ab.2 x := by
    constructor
    · rintro ⟨c, hc, hx⟩
      refine ⟨c, fun ab hab => ?_⟩
      rcases List.mem_append.mp hab with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨i, -, rfl⟩
          simpa [dot, Pi.single_apply] using hc i
        · rcases List.mem_map.mp h2 with ⟨k, -, rfl⟩
          have hxk : x k = ∑ i, c i * v i k := by
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx k
          have h1 : dot (fun i => -v i k) c = -(∑ i, c i * v i k) := by
            simp only [dot, neg_mul, Finset.sum_neg_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          have h2 : dot (Pi.single k (1 : ℚ)) x = x k := by simp [dot, Pi.single_apply]
          change 0 ≤ dot (fun i => -v i k) c + dot (Pi.single k (1 : ℚ)) x
          linarith
      · rcases List.mem_map.mp h3 with ⟨k, -, rfl⟩
        have hxk : x k = ∑ i, c i * v i k := by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx k
        have h1 : dot (fun i => v i k) c = ∑ i, c i * v i k := by
          simp only [dot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have h2 : dot (Pi.single k (-1 : ℚ)) x = -x k := by simp [dot, Pi.single_apply]
        change 0 ≤ dot (fun i => v i k) c + dot (Pi.single k (-1 : ℚ)) x
        linarith
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i => ?_, ?_⟩
      · have h1 := hc (Pi.single i 1, 0) (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_finRange i))))
        simpa [dot, Pi.single_apply] using h1
      · ext k
        have hpos := hc (fun i => -v i k, Pi.single k 1) (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))))
        have hneg := hc (fun i => v i k, Pi.single k (-1)) (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_finRange k)))
        have hd1 : dot (fun i => -v i k) c = -(∑ i, c i * v i k) := by
          simp only [dot, neg_mul, Finset.sum_neg_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hd2 : dot (fun i => v i k) c = ∑ i, c i * v i k := by
          simp only [dot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hx1 : dot (Pi.single k (1 : ℚ)) x = x k := by simp [dot, Pi.single_apply]
        have hx2 : dot (Pi.single k (-1 : ℚ)) x = -x k := by simp [dot, Pi.single_apply]
        change 0 ≤ dot (fun i => -v i k) c + dot (Pi.single k (1 : ℚ)) x at hpos
        change 0 ≤ dot (fun i => v i k) c + dot (Pi.single k (-1 : ℚ)) x at hneg
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        linarith
  rw [hiff, hL' x]
  constructor
  · intro h j; exact h (L'.get j) (List.get_mem L' j)
  · intro h b hb
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact h j

/-- Dual Farkas lemma over `ℚ`: any linear functional nonnegative on `{x | ∀ j, 0 ≤ dot (σ j) x}`
lies in `InCone σ`. -/
theorem dual_farkas_cone {d r : ℕ} (σ : Fin r → (Fin d → ℚ)) (τ : Fin d → ℚ)
    (h : ∀ x : Fin d → ℚ, (∀ j : Fin r, 0 ≤ dot (σ j) x) → 0 ≤ dot τ x) :
    InCone σ τ := by
  by_contra hnot
  obtain ⟨m, w, hw⟩ := exists_halfspaces_of_cone σ
  have hnot_all : ¬ ∀ k : Fin m, 0 ≤ dot (w k) τ := fun hall => hnot ((hw τ).mpr hall)
  push Not at hnot_all
  obtain ⟨k, hk⟩ := hnot_all
  have hwk_nonneg : ∀ j : Fin r, 0 ≤ dot (σ j) (w k) := fun j => by
    rw [dot_comm]
    exact (hw (σ j)).mp (inCone_gen σ j) k
  have hτwk : 0 ≤ dot τ (w k) := h (w k) hwk_nonneg
  rw [dot_comm] at hk
  linarith

/-! ## Section 3: Irredundant Facet Representation, Interior Points, and General Position -/

/-- Drop redundant inequalities from a list of linear forms. -/
lemma exists_irredundant_list {d : ℕ} (P : (Fin d → ℚ) → Prop) :
    ∀ (n : ℕ) (L : List (Fin d → ℚ)), L.length ≤ n →
      (∀ x, P x ↔ ∀ f ∈ L, 0 ≤ dot f x) →
      ∃ L' : List (Fin d → ℚ),
        (∀ x, P x ↔ ∀ f ∈ L', 0 ≤ dot f x) ∧
        ∀ j : Fin L'.length, ∃ x : Fin d → ℚ,
          dot (L'.get j) x < 0 ∧ ∀ k : Fin L'.length, k ≠ j → 0 ≤ dot (L'.get k) x := by
  intro n
  induction n with
  | zero =>
    intro L hlen hP
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hL
    exact ⟨[], hP, fun j => Fin.elim0 j⟩
  | succ n ih =>
    intro L hlen hP
    by_cases hirr : ∀ j : Fin L.length, ∃ x : Fin d → ℚ,
        dot (L.get j) x < 0 ∧ ∀ k : Fin L.length, k ≠ j → 0 ≤ dot (L.get k) x
    · exact ⟨L, hP, hirr⟩
    · push Not at hirr
      obtain ⟨j, hj⟩ := hirr
      let L_drop : List (Fin d → ℚ) := L.eraseIdx j.val
      have hlen' : L_drop.length ≤ n := by
        have h1 : L_drop.length = L.length - 1 := List.length_eraseIdx_of_lt j.isLt
        omega
      have hP' : ∀ x, P x ↔ ∀ f ∈ L_drop, 0 ≤ dot f x := by
        intro x
        rw [hP x]
        constructor
        · intro h f hf
          exact h f (List.mem_of_mem_eraseIdx hf)
        · intro h f hf
          obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hf
          have hmem_drop : ∀ m : Fin L.length, m ≠ j → L.get m ∈ L_drop := by
            intro m hmj
            have hne : m.val ≠ j.val := fun hval => hmj (Fin.ext hval)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget : L_drop[m.val]'(by
                  rw [List.length_eraseIdx_of_lt j.isLt]; omega) = L[m.val] :=
                List.getElem_eraseIdx_of_lt _ hlt
              change L[m.val] ∈ L_drop
              rw [← hget]
              exact List.getElem_mem _
            · have hget : L_drop[m.val - 1]'(by
                  rw [List.length_eraseIdx_of_lt j.isLt]; omega) = L[m.val] := by
                have h1 := List.getElem_eraseIdx_of_ge (l := L) (i := j.val) (j := m.val - 1)
                  (by rw [List.length_eraseIdx_of_lt j.isLt]; omega) (by omega)
                simpa [Nat.sub_add_cancel (show 1 ≤ m.val by omega)] using h1
              change L[m.val] ∈ L_drop
              rw [← hget]
              exact List.getElem_mem _
          by_cases hkj : k = j
          · subst hkj
            by_contra hneg
            push Not at hneg
            obtain ⟨m, hmne, hmlt⟩ := hj x hneg
            linarith [h (L.get m) (hmem_drop m hmne)]
          · exact h (L.get k) (hmem_drop k hkj)
      exact ih L_drop hlen' hP'

/-- Irredundant facet representation of a full-dimensional pointed rational cone. -/
structure FacetData {d s : ℕ} (gens : Fin s → (Fin d → ℚ)) where
  r : ℕ
  σ : Fin r → (Fin d → ℚ)
  mem_iff : ∀ x : Fin d → ℚ, InCone gens x ↔ ∀ j : Fin r, 0 ≤ dot (σ j) x
  irred : ∀ j : Fin r, ∃ x : Fin d → ℚ, dot (σ j) x < 0 ∧ ∀ k : Fin r, k ≠ j → 0 ≤ dot (σ k) x

lemma exists_facetData {d s : ℕ} (gens : Fin s → (Fin d → ℚ)) :
    Nonempty (FacetData gens) := by
  obtain ⟨r₀, σ₀, hσ₀⟩ := exists_halfspaces_of_cone gens
  let L₀ : List (Fin d → ℚ) := List.ofFn σ₀
  have hP : ∀ x, InCone gens x ↔ ∀ f ∈ L₀, 0 ≤ dot f x := by
    intro x
    rw [hσ₀ x]
    constructor
    · intro h f hf
      rcases List.mem_ofFn.mp hf with ⟨j, rfl⟩
      exact h j
    · intro h j
      exact h (σ₀ j) (List.mem_ofFn.mpr ⟨j, rfl⟩)
  obtain ⟨L', hL', hirr⟩ := exists_irredundant_list (InCone gens) L₀.length L₀ le_rfl hP
  refine ⟨⟨L'.length, fun j => L'.get j, fun x => ?_, hirr⟩⟩
  rw [hL' x]
  constructor
  · intro h j; exact h (L'.get j) (List.get_mem L' j)
  · intro h f hf
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hf
    exact h j

lemma FacetData.sigma_ne_zero {d s : ℕ} {gens : Fin s → (Fin d → ℚ)} (F : FacetData gens)
    (j : Fin F.r) : F.σ j ≠ 0 := by
  intro h0
  obtain ⟨x, hx, -⟩ := F.irred j
  rw [h0, dot_zero_left] at hx
  exact lt_irrefl 0 hx

lemma FacetData.dot_gen_nonneg {d s : ℕ} {gens : Fin s → (Fin d → ℚ)} (F : FacetData gens)
    (j : Fin F.r) (i : Fin s) : 0 ≤ dot (F.σ j) (gens i) :=
  (F.mem_iff (gens i)).mp (inCone_gen gens i) j

lemma FacetData.dot_sum_gens_pos {d s : ℕ} {gens : Fin s → (Fin d → ℚ)} (F : FacetData gens)
    (hfull : Submodule.span ℚ (Set.range gens) = ⊤) (j : Fin F.r) :
    0 < dot (F.σ j) (∑ i : Fin s, gens i) := by
  rw [dot_sum_right]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin s)), 0 ≤ dot (F.σ j) (gens i) :=
    fun i _ => F.dot_gen_nonneg j i
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) (fun h0 => ?_)
  have hall : ∀ i : Fin s, dot (F.σ j) (gens i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0.symm i (Finset.mem_univ i)
  have hker : ∀ v : Fin d → ℚ, dot (F.σ j) v = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℚ (Set.range gens) := hfull.symm ▸ Submodule.mem_top
    have hle : Submodule.span ℚ (Set.range gens) ≤ LinearMap.ker (dotLinearMap (F.σ j)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    exact hle hv
  exact F.sigma_ne_zero j (dot_eq_zero_of_forall_dot_eq_zero hker)

/-- Distinct irredundant facet normals of a full-dimensional cone are linearly independent. -/
lemma FacetData.sigma_linearIndependent_pair {d s : ℕ} {gens : Fin s → (Fin d → ℚ)}
    (F : FacetData gens) (hfull : Submodule.span ℚ (Set.range gens) = ⊤)
    {j k : Fin F.r} (hjk : j ≠ k) {a b : ℚ} (hab : a • F.σ j + b • F.σ k = 0) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, zero_add] at hab
    have hb : b = 0 := (smul_eq_zero.mp hab).resolve_right (F.sigma_ne_zero k)
    exact ⟨rfl, hb⟩
  · exfalso
    have hb : b ≠ 0 := by
      intro hb0; subst hb0
      rw [zero_smul, add_zero] at hab
      exact ha ((smul_eq_zero.mp hab).resolve_right (F.sigma_ne_zero j))
    have hsk : F.σ k = (-a / b) • F.σ j := by
      have h1 : b • F.σ k = (-a) • F.σ j := by
        have := eq_neg_of_add_eq_zero_right hab
        simpa [neg_smul] using this
      calc F.σ k = b⁻¹ • (b • F.σ k) := by rw [inv_smul_smul₀ hb]
        _ = b⁻¹ • ((-a) • F.σ j) := by rw [h1]
        _ = (-a / b) • F.σ j := by rw [smul_smul]; ring_nf
    let c : ℚ := -a / b
    have hc_ne : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hb
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · have h1 := F.dot_sum_gens_pos hfull j
      have h2 := F.dot_sum_gens_pos hfull k
      rw [hsk, dot_smul_left] at h2
      have hprod : c * dot (F.σ j) (∑ i : Fin s, gens i) < 0 := mul_neg_of_neg_of_pos hc_neg h1
      linarith
    · obtain ⟨x, hxj, hxk_all⟩ := F.irred j
      have hxk := hxk_all k hjk.symm
      rw [hsk, dot_smul_left] at hxk
      have hprod : c * dot (F.σ j) x < 0 := mul_neg_of_pos_of_neg hc_pos hxj
      linarith

/-- Facet generators cut out the facet cone `InCone gens x ∧ dot (F.σ j) x = 0`. -/
lemma FacetData.inCone_facet_iff {d s : ℕ} {gens : Fin s → (Fin d → ℚ)} (F : FacetData gens)
    (j : Fin F.r) (x : Fin d → ℚ) :
    (InCone gens x ∧ dot (F.σ j) x = 0) ↔
      ∃ c : Fin s → ℚ, (∀ i, 0 ≤ c i) ∧ (∀ i, dot (F.σ j) (gens i) ≠ 0 → c i = 0) ∧
        x = ∑ i, c i • gens i := by
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hx0⟩
    refine ⟨c, hc, fun i hi => ?_, rfl⟩
    rw [dot_sum_right] at hx0
    have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin s)), 0 ≤ dot (F.σ j) (c m • gens m) :=
      fun m _ => by rw [dot_smul_right]; exact mul_nonneg (hc m) (F.dot_gen_nonneg j m)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hx0 i (Finset.mem_univ i)
    rw [dot_smul_right] at hterm
    exact (mul_eq_zero.mp hterm).resolve_right hi
  · rintro ⟨c, hc, hzero, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rw [dot_sum_right]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dot_smul_right]
    by_cases hi : dot (F.σ j) (gens i) = 0
    · rw [hi, mul_zero]
    · rw [hzero i hi, zero_mul]

/-- Every facet of a full-dimensional cone spans the entire hyperplane `ker(dotLinearMap (F.σ j))`. -/
lemma FacetData.facet_span_eq_ker {d s : ℕ} {gens : Fin s → (Fin d → ℚ)} (F : FacetData gens)
    (hfull : Submodule.span ℚ (Set.range gens) = ⊤) (j : Fin F.r) :
    Submodule.span ℚ { v : Fin d → ℚ | ∃ i : Fin s, dot (F.σ j) (gens i) = 0 ∧ gens i = v } =
      LinearMap.ker (dotLinearMap (F.σ j)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨i, hi, rfl⟩
    exact hi
  · intro w hw
    have hw0 : dot (F.σ j) w = 0 := hw
    let x_int : Fin d → ℚ := ∑ i : Fin s, gens i
    have hint : ∀ k : Fin F.r, 0 < dot (F.σ k) x_int := F.dot_sum_gens_pos hfull
    obtain ⟨xj, hxj_neg, hxj_other⟩ := F.irred j
    let y : Fin d → ℚ := dot (F.σ j) x_int • xj + (-dot (F.σ j) xj) • x_int
    have hy_j : dot (F.σ j) y = 0 := by
      simp only [y, dot_add_right, dot_smul_right]; ring
    have hy_other : ∀ k : Fin F.r, k ≠ j → 0 < dot (F.σ k) y := fun k hkj => by
      simp only [y, dot_add_right, dot_smul_right]
      have h1 : 0 ≤ dot (F.σ j) x_int * dot (F.σ k) xj :=
        mul_nonneg (le_of_lt (hint j)) (hxj_other k hkj)
      have h2 : 0 < (-dot (F.σ j) xj) * dot (F.σ k) x_int :=
        mul_pos (by linarith) (hint k)
      linarith
    have hy_in : InCone gens y := (F.mem_iff y).mpr fun k => by
      by_cases hkj : k = j
      · subst hkj; exact le_of_eq hy_j.symm
      · exact le_of_lt (hy_other k hkj)
    let M : ℚ := 1 + ∑ k ∈ Finset.univ.erase j, |dot (F.σ k) w| / dot (F.σ k) y
    have hM_nonneg : ∀ k ∈ Finset.univ.erase j, 0 ≤ |dot (F.σ k) w| / dot (F.σ k) y := fun k hk =>
      div_nonneg (abs_nonneg _) (le_of_lt (hy_other k (Finset.ne_of_mem_erase hk)))
    have hM_ge : ∀ k : Fin F.r, k ≠ j → |dot (F.σ k) w| / dot (F.σ k) y ≤ M := fun k hkj => by
      have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
      have hle := Finset.single_le_sum hM_nonneg hmem
      linarith
    let z : Fin d → ℚ := M • y + w
    have hz_j : dot (F.σ j) z = 0 := by
      simp only [z, dot_add_right, dot_smul_right, hy_j, hw0, mul_zero, add_zero]
    have hz_in : InCone gens z := (F.mem_iff z).mpr fun k => by
      by_cases hkj : k = j
      · subst hkj; exact le_of_eq hz_j.symm
      · simp only [z, dot_add_right, dot_smul_right]
        have hyk_pos : 0 < dot (F.σ k) y := hy_other k hkj
        have h1 : |dot (F.σ k) w| ≤ M * dot (F.σ k) y := (div_le_iff₀ hyk_pos).mp (hM_ge k hkj)
        have h2 : -dot (F.σ k) w ≤ |dot (F.σ k) w| := neg_le_abs _
        linarith
    have hmem_span : ∀ u : Fin d → ℚ, InCone gens u → dot (F.σ j) u = 0 →
        u ∈ Submodule.span ℚ { v : Fin d → ℚ | ∃ i : Fin s, dot (F.σ j) (gens i) = 0 ∧ gens i = v } := by
      intro u hu hu0
      obtain ⟨c, -, hzero, rfl⟩ := (F.inCone_facet_iff j u).mp ⟨hu, hu0⟩
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : dot (F.σ j) (gens i) = 0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [hzero i hi, zero_smul]; exact Submodule.zero_mem _
    have hy_sp := hmem_span y hy_in hy_j
    have hz_sp := hmem_span z hz_in hz_j
    have hw_eq : w = z - M • y := by simp [z]
    rw [hw_eq]
    exact Submodule.sub_mem _ hz_sp (Submodule.smul_mem _ M hy_sp)

/-- General-position interior point avoiding finitely many nonzero hyperplanes. -/
lemma FacetData.exists_general_position_interior {d s : ℕ} {gens : Fin s → (Fin d → ℚ)}
    (F : FacetData gens) (hfull : Submodule.span ℚ (Set.range gens) = ⊤) :
    ∀ L : List (Fin d → ℚ), (∀ f ∈ L, f ≠ 0) →
      ∃ x : Fin d → ℚ, (∀ j : Fin F.r, 0 < dot (F.σ j) x) ∧ ∀ f ∈ L, dot f x ≠ 0 := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨∑ i : Fin s, gens i, F.dot_sum_gens_pos hfull, fun _ h => by simp at h⟩
  | cons f L' ih =>
    intro hne
    obtain ⟨x, hx_int, hx_L'⟩ := ih fun g hg => hne g (List.mem_cons_of_mem f hg)
    by_cases hfx : dot f x ≠ 0
    · refine ⟨x, hx_int, fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hfx
      · exact hx_L' g hg'
    · push Not at hfx
      have hf_ne : f ≠ 0 := hne f (List.mem_cons_self ..)
      obtain ⟨v, hv⟩ : ∃ v : Fin d → ℚ, dot f v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hf_ne (dot_eq_zero_of_forall_dot_eq_zero hall)
      -- Choose small positive `ε` so `x + ε • v` preserves all strict inequalities.
      let B : ℚ := 1 + (∑ j : Fin F.r, |dot (F.σ j) v| / dot (F.σ j) x) +
        (L'.map (fun g => |dot g v| / |dot g x|)).sum
      have hB_pos : 0 < B := by
        have h1 : 0 ≤ ∑ j : Fin F.r, |dot (F.σ j) v| / dot (F.σ j) x :=
          Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (le_of_lt (hx_int j))
        have h2 : 0 ≤ (L'.map (fun g => |dot g v| / |dot g x|)).sum :=
          List.sum_nonneg fun q hq => by
            rcases List.mem_map.mp hq with ⟨g, -, rfl⟩
            exact div_nonneg (abs_nonneg _) (abs_nonneg _)
        linarith
      let ε : ℚ := 1 / (2 * B)
      have hε_pos : 0 < ε := by positivity
      refine ⟨x + ε • v, fun j => ?_, fun g hg => ?_⟩
      · rw [dot_add_right, dot_smul_right]
        have hle_j : |dot (F.σ j) v| / dot (F.σ j) x ≤ B := by
          have h1 : |dot (F.σ j) v| / dot (F.σ j) x ≤
              ∑ k : Fin F.r, |dot (F.σ k) v| / dot (F.σ k) x :=
            Finset.single_le_sum (fun k _ => div_nonneg (abs_nonneg _) (le_of_lt (hx_int k)))
              (Finset.mem_univ j)
          have h2 : 0 ≤ (L'.map (fun g => |dot g v| / |dot g x|)).sum :=
            List.sum_nonneg fun q hq => by
              rcases List.mem_map.mp hq with ⟨g, -, rfl⟩
              exact div_nonneg (abs_nonneg _) (abs_nonneg _)
          linarith
        have hmul : |dot (F.σ j) v| ≤ B * dot (F.σ j) x := (div_le_iff₀ (hx_int j)).mp hle_j
        have hε_mul : ε * |dot (F.σ j) v| ≤ dot (F.σ j) x / 2 := by
          have hB_ne : B ≠ 0 := ne_of_gt hB_pos
          calc ε * |dot (F.σ j) v| ≤ ε * (B * dot (F.σ j) x) :=
                mul_le_mul_of_nonneg_left hmul (le_of_lt hε_pos)
            _ = dot (F.σ j) x / 2 := by simp only [ε]; field_simp
        have hneg : -(ε * |dot (F.σ j) v|) ≤ ε * dot (F.σ j) v := by
          have := neg_abs_le (dot (F.σ j) v)
          nlinarith
        linarith [hx_int j]
      · rcases List.mem_cons.mp hg with rfl | hg'
        · rw [dot_add_right, dot_smul_right, hfx, zero_add]
          exact mul_ne_zero (ne_of_gt hε_pos) hv
        · rw [dot_add_right, dot_smul_right]
          have hgx_pos : 0 < |dot g x| := abs_pos.mpr (hx_L' g hg')
          have hle_g : |dot g v| / |dot g x| ≤ B := by
            have h1 : 0 ≤ ∑ k : Fin F.r, |dot (F.σ k) v| / dot (F.σ k) x :=
              Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (le_of_lt (hx_int k))
            have h2 : |dot g v| / |dot g x| ≤ (L'.map (fun g => |dot g v| / |dot g x|)).sum :=
              List.single_le_sum (fun q hq => by
                rcases List.mem_map.mp hq with ⟨h, -, rfl⟩
                exact div_nonneg (abs_nonneg _) (abs_nonneg _))
                _ (List.mem_map_of_mem hg')
            linarith
          have hmul : |dot g v| ≤ B * |dot g x| := (div_le_iff₀ hgx_pos).mp hle_g
          have hε_mul : ε * |dot g v| ≤ |dot g x| / 2 := by
            have hB_ne : B ≠ 0 := ne_of_gt hB_pos
            calc ε * |dot g v| ≤ ε * (B * |dot g x|) :=
                  mul_le_mul_of_nonneg_left hmul (le_of_lt hε_pos)
              _ = |dot g x| / 2 := by simp only [ε]; field_simp
          intro hzero
          have h1 : |dot g x| = |ε * dot g v| := by
            have : dot g x = -(ε * dot g v) := eq_neg_of_add_eq_zero_left hzero
            rw [this, abs_neg]
          rw [abs_mul, abs_of_pos hε_pos] at h1
          linarith

/-- A pointed rational cone generated by nonzero vectors admits a strictly positive linear functional. -/
lemma exists_strict_pos_functional {d s : ℕ} (gens : Fin s → (Fin d → ℚ))
    (hpointed : ∀ x, InCone gens x → InCone gens (-x) → x = 0)
    (hne : ∀ i : Fin s, gens i ≠ 0) :
    ∃ ℓ : Fin d → ℚ, ∀ i : Fin s, 0 < dot ℓ (gens i) := by
  obtain ⟨r, σ, hσ⟩ := exists_halfspaces_of_cone gens
  refine ⟨∑ j : Fin r, σ j, fun i => ?_⟩
  rw [dot_sum_left]
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin r)), 0 ≤ dot (σ j) (gens i) :=
    fun j _ => (hσ (gens i)).mp (inCone_gen gens i) j
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun h0 => ?_)
  have hall : ∀ j : Fin r, dot (σ j) (gens i) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0.symm j (Finset.mem_univ j)
  have hneg_in : InCone gens (-gens i) := (hσ (-gens i)).mpr fun j => by
    rw [dot_neg_right, hall j, neg_zero]
  exact hne i (hpointed (gens i) (inCone_gen gens i) hneg_in)

end MO167385

end ConeFarkas

section CechShelling

open scoped BigOperators Classical

namespace MO167385

/-! ## Section 1: Global Simplicial Coboundary on `Finset (Fin s)` -/

def signPos (K : Type*) [CommRing K] {s : ℕ} (t : Fin s) (I : Finset (Fin s)) : K :=
  (-1 : K) ^ (I.filter (· < t)).card

def coboundary (K : Type*) [CommRing K] {s : ℕ} (f : Finset (Fin s) → K)
    (I : Finset (Fin s)) : K :=
  ∑ t ∈ I, signPos K t I * f (I.erase t)

lemma coboundary_zero (K : Type*) [CommRing K] {s : ℕ} (I : Finset (Fin s)) :
    coboundary K (0 : Finset (Fin s) → K) I = 0 := by
  simp [coboundary]

lemma coboundary_empty (K : Type*) [CommRing K] {s : ℕ} (f : Finset (Fin s) → K) :
    coboundary K f ∅ = 0 := by
  simp [coboundary]

lemma coboundary_add (K : Type*) [CommRing K] {s : ℕ} (f g : Finset (Fin s) → K)
    (I : Finset (Fin s)) :
    coboundary K (fun J => f J + g J) I = coboundary K f I + coboundary K g I := by
  simp only [coboundary, mul_add, Finset.sum_add_distrib]

lemma coboundary_sub (K : Type*) [CommRing K] {s : ℕ} (f g : Finset (Fin s) → K)
    (I : Finset (Fin s)) :
    coboundary K (fun J => f J - g J) I = coboundary K f I - coboundary K g I := by
  simp only [coboundary, mul_sub, Finset.sum_sub_distrib]

lemma signPos_mul_self (K : Type*) [CommRing K] {s : ℕ} (t : Fin s) (I : Finset (Fin s)) :
    signPos K t I * signPos K t I = 1 := by
  simp only [signPos, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

lemma signPos_singleton (K : Type*) [CommRing K] {s : ℕ} (t : Fin s) :
    signPos K t {t} = 1 := by
  have h : ({t} : Finset (Fin s)).filter (· < t) = ∅ := by
    ext x; simp; rintro rfl; exact le_rfl
  simp [signPos, h]

lemma card_filter_lt_erase_of_lt {s : ℕ} {I : Finset (Fin s)} {t u : Fin s}
    (ht : t ∈ I) (htu : t < u) :
    ((I.erase t).filter (· < u)).card + 1 = (I.filter (· < u)).card := by
  have hmem : t ∈ I.filter (· < u) := Finset.mem_filter.mpr ⟨ht, htu⟩
  have heq : (I.erase t).filter (· < u) = (I.filter (· < u)).erase t := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_add_one hmem]

lemma card_filter_lt_erase_of_gt {s : ℕ} {I : Finset (Fin s)} {t u : Fin s}
    (hut : u < t) :
    ((I.erase t).filter (· < u)).card = (I.filter (· < u)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxI⟩, hxu⟩; exact ⟨hxI, hxu⟩
  · rintro ⟨hxI, hxu⟩; exact ⟨⟨ne_of_lt (lt_trans hxu hut), hxI⟩, hxu⟩

lemma signPos_mul_signPos_erase (K : Type*) [CommRing K] {s : ℕ} {I : Finset (Fin s)}
    {t u : Fin s} (ht : t ∈ I) (hu : u ∈ I) (hne : t ≠ u) :
    signPos K t I * signPos K u (I.erase t) = -(signPos K u I * signPos K t (I.erase u)) := by
  rcases lt_or_gt_of_ne hne with htu | hut
  · have h1 := card_filter_lt_erase_of_lt ht htu
    have h2 := card_filter_lt_erase_of_gt (I := I) htu
    simp only [signPos]
    rw [h2, ← h1, pow_succ]
    ring
  · have h1 := card_filter_lt_erase_of_lt hu hut
    have h2 := card_filter_lt_erase_of_gt (I := I) hut
    simp only [signPos]
    rw [h2, ← h1, pow_succ]
    ring

/-- The coboundary operator squares to zero in every commutative ring `K` (including char 2). -/
lemma coboundary_coboundary (K : Type*) [CommRing K] {s : ℕ} (f : Finset (Fin s) → K)
    (I : Finset (Fin s)) :
    coboundary K (coboundary K f) I = 0 := by
  let F : Fin s → Fin s → K := fun t u =>
    signPos K t I * signPos K u (I.erase t) * f ((I.erase t).erase u)
  have h1 : coboundary K (coboundary K f) I = ∑ t ∈ I, ∑ u ∈ I.erase t, F t u := by
    simp only [coboundary, F, Finset.mul_sum, mul_assoc]
  have hoff : I.offDiag = (I ×ˢ I).filter (fun p => p.1 ≠ p.2) := by
    ext ⟨t, u⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto
  have h2 : ∑ t ∈ I, ∑ u ∈ I.erase t, F t u = ∑ p ∈ I.offDiag, F p.1 p.2 := by
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext u
    simp only [Finset.mem_erase, Finset.mem_filter, ne_comm]
    tauto
  rw [h1, h2]
  have hsplit : ∑ p ∈ I.offDiag, F p.1 p.2 =
      ∑ p ∈ I.offDiag.filter (fun p => p.1 < p.2), F p.1 p.2 +
      ∑ p ∈ I.offDiag.filter (fun p => ¬ p.1 < p.2), F p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not I.offDiag (fun p => p.1 < p.2) (fun p => F p.1 p.2)).symm
  rw [hsplit]
  have hswap : ∑ p ∈ I.offDiag.filter (fun p => ¬ p.1 < p.2), F p.1 p.2 =
      ∑ p ∈ I.offDiag.filter (fun p => p.1 < p.2), -F p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2, hne⟩, hnotlt⟩
      exact ⟨⟨hp2, hp1, hne.symm⟩, lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hq
      rcases hq with ⟨⟨hq1, hq2, hne⟩, hlt⟩
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq2, hq1, hne.symm⟩, not_lt.mpr (le_of_lt hlt)⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
      rcases hp with ⟨⟨hp1, hp2, hne⟩, _⟩
      simp only [F, Prod.fst_swap, Prod.snd_swap]
      rw [Finset.erase_right_comm, signPos_mul_signPos_erase K hp1 hp2 hne]
      ring
  rw [hswap, ← Finset.sum_add_distrib]
  simp [add_neg_cancel]

/-! ## Section 2: Exactness on Downward-Closed Complexes, Simplices, and Mayer-Vietoris -/

/-- Exactness of the augmented simplicial cochain complex on `Δ` at cardinality `p`. -/
def IsExactOn (K : Type*) [CommRing K] {s : ℕ} (Δ : Set (Finset (Fin s))) (p : ℕ) : Prop :=
  ∀ f : Finset (Fin s) → K,
    (∀ I ∈ Δ, I.card = p + 1 → coboundary K f I = 0) →
    ∃ g : Finset (Fin s) → K, ∀ I ∈ Δ, I.card = p → coboundary K g I = f I

def IsDownClosed {s : ℕ} (Δ : Set (Finset (Fin s))) : Prop :=
  ∀ {I J : Finset (Fin s)}, J ⊆ I → I ∈ Δ → J ∈ Δ

lemma isExactOn_empty (K : Type*) [CommRing K] {s : ℕ} (p : ℕ) :
    IsExactOn K (∅ : Set (Finset (Fin s))) p :=
  fun _ _ => ⟨0, fun _ h => False.elim h⟩

/-- A nonempty simplex `{I | I ⊆ V}` is exact in all degrees `p : ℕ`. -/
lemma simplex_isExactOn (K : Type*) [CommRing K] {s : ℕ} {V : Finset (Fin s)}
    (hV : V.Nonempty) (p : ℕ) :
    IsExactOn K { I : Finset (Fin s) | I ⊆ V } p := by
  obtain ⟨v₀, hv₀⟩ := hV
  intro f hf
  cases p with
  | zero =>
    refine ⟨0, fun I hI hcard => ?_⟩
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hcard
    subst hI0
    rw [coboundary_empty]
    have h1 : coboundary K f {v₀} = 0 :=
      hf {v₀} (Finset.singleton_subset_iff.mpr hv₀) (Finset.card_singleton v₀)
    have h2 : coboundary K f {v₀} = f ∅ := by
      simp [coboundary, signPos_singleton]
    rw [← h2, h1]
  | succ q =>
    let g : Finset (Fin s) → K := fun J =>
      if v₀ ∈ J then 0 else signPos K v₀ (insert v₀ J) * f (insert v₀ J)
    refine ⟨g, fun I hI hcard => ?_⟩
    by_cases hvI : v₀ ∈ I
    · rw [coboundary, Finset.sum_eq_single v₀]
      · have hv_not : v₀ ∉ I.erase v₀ := Finset.notMem_erase v₀ I
        have hins : insert v₀ (I.erase v₀) = I := Finset.insert_erase hvI
        simp only [g, if_neg hv_not, hins, ← mul_assoc, signPos_mul_self, one_mul]
      · intro t ht htne
        have hv_in : v₀ ∈ I.erase t := Finset.mem_erase.mpr ⟨htne.symm, hvI⟩
        simp [g, if_pos hv_in]
      · intro hnot; exact absurd hvI hnot
    · let I' : Finset (Fin s) := insert v₀ I
      have hI'_sub : I' ⊆ V := Finset.insert_subset_iff.mpr ⟨hv₀, hI⟩
      have hI'_card : I'.card = q + 1 + 1 := by
        rw [Finset.card_insert_of_notMem hvI, hcard]
      have hcocycle : coboundary K f I' = 0 := hf I' hI'_sub hI'_card
      have hsplit : coboundary K f I' =
          signPos K v₀ I' * f I +
            ∑ t ∈ I, signPos K t I' * f (insert v₀ (I.erase t)) := by
        rw [coboundary, Finset.sum_insert hvI, Finset.erase_insert hvI]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have htne : t ≠ v₀ := fun h => hvI (h ▸ ht)
        rw [Finset.erase_insert_of_ne htne.symm]
      have hrel : ∀ t ∈ I,
          signPos K t I * signPos K v₀ (insert v₀ (I.erase t)) =
            -(signPos K v₀ I' * signPos K t I') := by
        intro t ht
        have htne : t ≠ v₀ := fun h => hvI (h ▸ ht)
        have hv0I' : v₀ ∈ I' := Finset.mem_insert_self v₀ I
        have htI' : t ∈ I' := Finset.mem_insert_of_mem ht
        have h1 := signPos_mul_signPos_erase K hv0I' htI' htne.symm
        rw [Finset.erase_insert hvI, Finset.erase_insert_of_ne htne.symm] at h1
        have h2 : signPos K t I' * signPos K v₀ (insert v₀ (I.erase t)) = -(signPos K v₀ I' * signPos K t I) := by
          rw [h1, neg_neg]
        have hsq1 : signPos K t I * signPos K t I = 1 := signPos_mul_self K t I
        have hsq2 : signPos K t I' * signPos K t I' = 1 := signPos_mul_self K t I'
        -- Direct sign check via `signPos_mul_signPos_erase`:
        -- `signPos v0 I' * signPos t I = -(signPos t I' * signPos v0 (insert v0 (I.erase t)))`
        have h3 : signPos K t I * (signPos K t I' * signPos K v₀ (insert v₀ (I.erase t))) =
            signPos K t I * (-(signPos K v₀ I' * signPos K t I)) := by
          rw [h2]
        have h4 : signPos K t I' * (signPos K t I * signPos K v₀ (insert v₀ (I.erase t))) =
            -(signPos K v₀ I') := by
          calc signPos K t I' * (signPos K t I * signPos K v₀ (insert v₀ (I.erase t)))
              = signPos K t I * (signPos K t I' * signPos K v₀ (insert v₀ (I.erase t))) := by ring
            _ = signPos K t I * (-(signPos K v₀ I' * signPos K t I)) := h3
            _ = -(signPos K v₀ I' * (signPos K t I * signPos K t I)) := by ring
            _ = -(signPos K v₀ I') := by rw [hsq1, mul_one]
        calc signPos K t I * signPos K v₀ (insert v₀ (I.erase t))
            = (signPos K t I' * signPos K t I') * (signPos K t I * signPos K v₀ (insert v₀ (I.erase t))) := by
                rw [hsq2, one_mul]
          _ = signPos K t I' * (signPos K t I' * (signPos K t I * signPos K v₀ (insert v₀ (I.erase t)))) := by ring
          _ = signPos K t I' * (-(signPos K v₀ I')) := by rw [h4]
          _ = -(signPos K v₀ I' * signPos K t I') := by ring
      have hcb : coboundary K g I =
          ∑ t ∈ I, -(signPos K v₀ I' * signPos K t I') * f (insert v₀ (I.erase t)) := by
        rw [coboundary]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hv_not : v₀ ∉ I.erase t := fun h => hvI (Finset.mem_of_mem_erase h)
        simp only [g, if_neg hv_not, ← mul_assoc, hrel t ht]
      rw [hcb]
      have hmul0 : signPos K v₀ I' * coboundary K f I' = 0 := by rw [hcocycle, mul_zero]
      rw [hsplit, mul_add, ← mul_assoc, signPos_mul_self, one_mul, Finset.mul_sum] at hmul0
      have hsum : ∑ t ∈ I, -(signPos K v₀ I' * signPos K t I') * f (insert v₀ (I.erase t)) =
          -(∑ t ∈ I, signPos K v₀ I' * (signPos K t I' * f (insert v₀ (I.erase t)))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum]
      exact eq_neg_of_add_eq_zero_right (by rw [add_comm]; exact hmul0) |>.symm

/-- Mayer-Vietoris exactness for `Δ₁ ∪ Δ₂` at degree `0`. -/
lemma mayer_vietoris_isExactOn_zero (K : Type*) [CommRing K] {s : ℕ}
    {Δ₁ Δ₂ : Set (Finset (Fin s))} (h0 : ∅ ∈ Δ₁)
    (h1 : IsExactOn K Δ₁ 0) :
    IsExactOn K (Δ₁ ∪ Δ₂) 0 := by
  intro f hf
  obtain ⟨g, hg⟩ := h1 f (fun I hI hcard => hf I (Or.inl hI) hcard)
  refine ⟨0, fun I _ hcard => ?_⟩
  have hI0 : I = ∅ := Finset.card_eq_zero.mp hcard
  subst hI0
  have := hg ∅ h0 Finset.card_empty
  rw [coboundary_empty] at this ⊢
  exact this

/-- Mayer-Vietoris exactness for `Δ₁ ∪ Δ₂` at positive degree `q + 1`. -/
lemma mayer_vietoris_isExactOn_succ (K : Type*) [CommRing K] {s : ℕ}
    {Δ₁ Δ₂ : Set (Finset (Fin s))}
    (hd₁ : IsDownClosed Δ₁) (hd₂ : IsDownClosed Δ₂) (q : ℕ)
    (h1 : IsExactOn K Δ₁ (q + 1)) (h2 : IsExactOn K Δ₂ (q + 1))
    (h12 : IsExactOn K (Δ₁ ∩ Δ₂) q) :
    IsExactOn K (Δ₁ ∪ Δ₂) (q + 1) := by
  intro f hf
  obtain ⟨g₁, hg₁⟩ := h1 f (fun I hI hcard => hf I (Or.inl hI) hcard)
  obtain ⟨g₂, hg₂⟩ := h2 f (fun I hI hcard => hf I (Or.inr hI) hcard)
  obtain ⟨h, hh⟩ := h12 (fun J => g₁ J - g₂ J) (fun I hI hcard => by
    rw [coboundary_sub, hg₁ I hI.1 hcard, hg₂ I hI.2 hcard, sub_self])
  let g : Finset (Fin s) → K := fun J => if J ∈ Δ₁ then g₁ J - coboundary K h J else g₂ J
  refine ⟨g, fun I hI hcard => ?_⟩
  rcases hI with hI₁ | hI₂
  · have hcb : coboundary K g I = coboundary K (fun J => g₁ J - coboundary K h J) I := by
      rw [coboundary, coboundary]
      refine Finset.sum_congr rfl fun t ht => ?_
      have her : I.erase t ∈ Δ₁ := hd₁ (Finset.erase_subset t I) hI₁
      simp [g, if_pos her]
    rw [hcb, coboundary_sub, coboundary_coboundary, sub_zero]
    exact hg₁ I hI₁ hcard
  · have hcb : coboundary K g I = coboundary K g₂ I := by
      rw [coboundary, coboundary]
      refine Finset.sum_congr rfl fun t ht => ?_
      have her₂ : I.erase t ∈ Δ₂ := hd₂ (Finset.erase_subset t I) hI₂
      have her_card : (I.erase t).card = q := by
        rw [Finset.card_erase_of_mem ht, hcard]; omega
      by_cases her₁ : I.erase t ∈ Δ₁
      · simp only [g, if_pos her₁]
        rw [hh (I.erase t) ⟨her₁, her₂⟩ her_card]
        ring
      · simp [g, if_neg her₁]
    rw [hcb]
    exact hg₂ I hI₂ hcard

/-- Transport `IsExactOn` forward along an order embedding `emb : Fin s' ↪o Fin s`. -/
lemma isExactOn_of_orderEmb (K : Type*) [CommRing K] {s' s : ℕ} (emb : Fin s' ↪o Fin s)
    {Δ' : Set (Finset (Fin s'))} {Δ : Set (Finset (Fin s))} {p : ℕ}
    (hΔ : ∀ I : Finset (Fin s), I ∈ Δ ↔ ∃ J ∈ Δ', J.map emb.toEmbedding = I)
    (hex : IsExactOn K Δ' p) :
    IsExactOn K Δ p := by
  have hsign : ∀ (t : Fin s') (J : Finset (Fin s')),
      signPos K (emb t) (J.map emb.toEmbedding) = signPos K t J := fun t J => by
    simp only [signPos]
    congr 1
    have hfil : (J.map emb.toEmbedding).filter (· < emb t) = (J.filter (· < t)).map emb.toEmbedding := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
        exact ⟨x, ⟨hx, emb.lt_iff_lt.mp hlt⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, emb.lt_iff_lt.mpr hlt⟩
    rw [hfil, Finset.card_map]
  have hcb_pull : ∀ (f : Finset (Fin s) → K) (J : Finset (Fin s')),
      coboundary K (fun A => f (A.map emb.toEmbedding)) J = coboundary K f (J.map emb.toEmbedding) := by
    intro f J
    rw [coboundary, coboundary, Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [RelEmbedding.coe_toEmbedding]
    rw [hsign t J]
    congr 2
    ext y
    simp only [Finset.mem_map, Finset.mem_erase, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨hxne, hxJ⟩, rfl⟩
      exact ⟨fun h => hxne (emb.injective h), x, hxJ, rfl⟩
    · rintro ⟨hyne, x, hxJ, rfl⟩
      exact ⟨x, ⟨fun h => hyne (congrArg emb h), hxJ⟩, rfl⟩
  intro f hf
  obtain ⟨g', hg'⟩ := hex (fun J => f (J.map emb.toEmbedding)) fun J hJ hcard => by
    rw [hcb_pull]
    exact hf (J.map emb.toEmbedding) ((hΔ _).mpr ⟨J, hJ, rfl⟩) (by rw [Finset.card_map]; exact hcard)
  let g : Finset (Fin s) → K := fun A =>
    if h : ∃ J : Finset (Fin s'), J.map emb.toEmbedding = A then g' (Classical.choose h) else 0
  have hg_map : ∀ J : Finset (Fin s'), g (J.map emb.toEmbedding) = g' J := fun J => by
    have hexJ : ∃ J' : Finset (Fin s'), J'.map emb.toEmbedding = J.map emb.toEmbedding := ⟨J, rfl⟩
    simp only [g, dif_pos hexJ]
    have heq : Classical.choose hexJ = J := Finset.map_injective emb.toEmbedding (Classical.choose_spec hexJ)
    rw [heq]
  refine ⟨g, fun I hI hcard => ?_⟩
  obtain ⟨J, hJ, rfl⟩ := (hΔ I).mp hI
  have hJcard : J.card = p := by rwa [Finset.card_map] at hcard
  have hcb_eq : coboundary K g (J.map emb.toEmbedding) = coboundary K g' J := by
    rw [← hcb_pull]
    congr 1
    funext A
    exact hg_map A
  rw [hcb_eq]
  exact hg' J hJ hJcard

/-! ## Section 3: Line-Shelling Induction on Pointed Rational Cones -/

/-- Helper: `finrank` of the kernel of a nonzero linear functional on `Fin d → ℚ` is `d - 1`. -/
lemma exists_linearEquiv_ker_dot {d : ℕ} (hd : 1 ≤ d) {σ : Fin d → ℚ} (hσ : σ ≠ 0) :
    Nonempty ((Fin (d - 1) → ℚ) ≃ₗ[ℚ] LinearMap.ker (dotLinearMap σ)) := by
  have hsurj : Function.Surjective (dotLinearMap σ) := by
    obtain ⟨v, hv⟩ : ∃ v : Fin d → ℚ, dot σ v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hσ (dot_eq_zero_of_forall_dot_eq_zero hall)
    intro q
    refine ⟨(q / dot σ v) • v, ?_⟩
    change dot σ ((q / dot σ v) • v) = q
    rw [dot_smul_right, div_mul_cancel₀ q hv]
  have hrange : LinearMap.range (dotLinearMap σ) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLinearMap σ)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  have hker_dim : Module.finrank ℚ (LinearMap.ker (dotLinearMap σ)) = d - 1 := by omega
  have hfin_dim : Module.finrank ℚ (Fin (d - 1) → ℚ) = d - 1 := Module.finrank_fin_fun ℚ
  exact ⟨LinearEquiv.ofFinrankEq (Fin (d - 1) → ℚ) (LinearMap.ker (dotLinearMap σ))
    (hfin_dim.trans hker_dim.symm)⟩

/-- Helper: extend a linear functional on `ker(dotLinearMap σ)` to `Fin d → ℚ` by vanishing on `x₀`. -/
lemma exists_dot_extension_of_ker {d : ℕ} {σ x₀ : Fin d → ℚ} (hx₀ : dot σ x₀ ≠ 0)
    (φ : LinearMap.ker (dotLinearMap σ) →ₗ[ℚ] ℚ) :
    ∃ τ : Fin d → ℚ, ∀ v : LinearMap.ker (dotLinearMap σ), dot τ v.1 = φ v := by
  let proj : (Fin d → ℚ) →ₗ[ℚ] LinearMap.ker (dotLinearMap σ) :=
    { toFun := fun x => ⟨x - (dot σ x / dot σ x₀) • x₀, by
        change dot σ (x - (dot σ x / dot σ x₀) • x₀) = 0
        rw [dot_sub_right, dot_smul_right, div_mul_cancel₀ _ hx₀, sub_self]⟩
      map_add' := fun x y => Subtype.ext <| by
        change x + y - (dot σ (x + y) / dot σ x₀) • x₀ =
          (x - (dot σ x / dot σ x₀) • x₀) + (y - (dot σ y / dot σ x₀) • x₀)
        simp only [dot_add_right, add_div, add_smul]
        abel
      map_smul' := fun c x => Subtype.ext <| by
        change c • x - (dot σ (c • x) / dot σ x₀) • x₀ =
          c • (x - (dot σ x / dot σ x₀) • x₀)
        simp only [dot_smul_right, mul_div_assoc, smul_sub, smul_smul] }
  let L : (Fin d → ℚ) →ₗ[ℚ] ℚ := φ.comp proj
  let τ : Fin d → ℚ := fun i => L (Pi.single i 1)
  refine ⟨τ, fun v => ?_⟩
  have hv_proj : proj v.1 = v := Subtype.ext <| by
    have hv0 : dot σ v.1 = 0 := v.2
    simp [proj, hv0]
  have hL : dot τ v.1 = L v.1 := by
    have hv_sum : v.1 = ∑ i : Fin d, v.1 i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_sum, map_sum]
    simp only [dot, τ, map_smul, smul_eq_mul, mul_comm]
  rw [hL, LinearMap.comp_apply, hv_proj]

/-- Main line-shelling exactness theorem for pointed full-dimensional rational cones. -/
theorem line_shelling_exact (K : Type*) [CommRing K] :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ {s : ℕ} (gens : Fin s → (Fin d → ℚ)),
        (∀ i, gens i ≠ 0) →
        (∀ x, InCone gens x → InCone gens (-x) → x = 0) →
        Submodule.span ℚ (Set.range gens) = ⊤ →
        ∀ (F : FacetData gens) (u : Fin d → ℚ),
          let neg : Finset (Fin F.r) := Finset.univ.filter (fun j => dot (F.σ j) u < 0)
          let Δ : Set (Finset (Fin s)) :=
            { I | ∃ j ∈ neg, ∀ i ∈ I, dot (F.σ j) (gens i) = 0 }
          (neg.Nonempty → neg ≠ Finset.univ → ∀ p : ℕ, IsExactOn K Δ p) ∧
          (neg = Finset.univ → ∀ p : ℕ, p + 1 < d → IsExactOn K Δ p) := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d' ih =>
    intro _ s gens hne hpointed hfull F u
    cases d' with
    | zero =>
      -- Dimension `d = 1`: a full-dimensional pointed cone on `ℚ^1` has `r = 1`.
      have hne_all : ∀ j k : Fin F.r, j = k := by
        intro j k
        by_contra hjk
        have hj0 : F.σ j 0 ≠ 0 := fun h0 => F.sigma_ne_zero j (by ext i; fin_cases i; exact h0)
        have hk0 : F.σ k 0 ≠ 0 := fun h0 => F.sigma_ne_zero k (by ext i; fin_cases i; exact h0)
        have hlin : F.σ k 0 • F.σ j + (-F.σ j 0) • F.σ k = 0 := by
          ext i; fin_cases i; simp; ring
        have hab := F.sigma_linearIndependent_pair hfull hjk hlin
        exact hk0 hab.1
      refine ⟨fun hneg_ne hneg_prop => ?_, fun _ p hp => by omega⟩
      exfalso
      apply hneg_prop
      ext k
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := hneg_ne
      rwa [hne_all j k] at hj
    | succ d'' =>
      -- Dimension `d = d'' + 2 ≥ 2`.
      let d := d'' + 2
      let neg : Finset (Fin F.r) := Finset.univ.filter (fun j => dot (F.σ j) u < 0)
      let Δ_of : Finset (Fin F.r) → Set (Finset (Fin s)) := fun S =>
        { I | ∃ j ∈ S, ∀ i ∈ I, dot (F.σ j) (gens i) = 0 }
      have hdown : ∀ S : Finset (Fin F.r), IsDownClosed (Δ_of S) := by
        intro S I J hJI ⟨j, hj, hI⟩
        exact ⟨j, hj, fun i hi => hI i (hJI hi)⟩
      -- Build the general-position interior point `x₀` avoiding equal-ratio hyperplanes.
      let pairs : List (Fin F.r × Fin F.r) :=
        ((List.finRange F.r).flatMap fun j => (List.finRange F.r).map fun k => (j, k)).filter
          fun jk => decide (jk.1 ∈ neg ∧ jk.1 ≠ jk.2)
      let L_bad : List (Fin d → ℚ) :=
        pairs.map fun jk => dot (F.σ jk.1) u • F.σ jk.2 + (-dot (F.σ jk.2) u) • F.σ jk.1
      have hL_bad_ne : ∀ f ∈ L_bad, f ≠ 0 := by
        intro f hf
        rcases List.mem_map.mp hf with ⟨⟨j, k⟩, hjk, rfl⟩
        rcases List.mem_filter.mp hjk with ⟨-, hcond⟩
        obtain ⟨hjneg, hne_jk⟩ := of_decide_eq_true hcond
        have hju : dot (F.σ j) u < 0 := (Finset.mem_filter.mp hjneg).2
        intro h0
        have hab := F.sigma_linearIndependent_pair hfull hne_jk.symm h0
        linarith [hab.1]
      obtain ⟨x₀, hx₀_int, hx₀_gp⟩ := F.exists_general_position_interior hfull L_bad hL_bad_ne
      let ratio : Fin F.r → ℚ := fun j => -dot (F.σ j) u / dot (F.σ j) x₀
      have hratio_pos : ∀ j ∈ neg, 0 < ratio j := fun j hj => by
        have hju : dot (F.σ j) u < 0 := (Finset.mem_filter.mp hj).2
        exact div_pos (by linarith) (hx₀_int j)
      have hratio_nonpos : ∀ j : Fin F.r, j ∉ neg → ratio j ≤ 0 := fun j hj => by
        have hju : 0 ≤ dot (F.σ j) u := by
          by_contra hlt; push Not at hlt
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (hx₀_int j))
      have hratio_inj : ∀ j ∈ neg, ∀ k : Fin F.r, j ≠ k → ratio j ≠ ratio k := by
        intro j hj k hjk heq
        have hmem_pair : (j, k) ∈ pairs := by
          refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨hj, hjk⟩⟩
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩
        have hne0 := hx₀_gp _ (List.mem_map_of_mem hmem_pair)
        rw [dot_add_left, dot_smul_left, dot_smul_left] at hne0
        have hxj : dot (F.σ j) x₀ ≠ 0 := ne_of_gt (hx₀_int j)
        have hxk : dot (F.σ k) x₀ ≠ 0 := ne_of_gt (hx₀_int k)
        have hcross : (-dot (F.σ j) u) * dot (F.σ k) x₀ = (-dot (F.σ k) u) * dot (F.σ j) x₀ :=
          (div_eq_div_iff hxj hxk).mp heq
        apply hne0
        linarith
      -- Upper-set induction on `S ⊆ neg`!
      have hupper_ind : ∀ (n : ℕ) (S : Finset (Fin F.r)),
          S.card = n → S.Nonempty → S ⊆ neg →
          (∀ a ∈ S, ∀ b ∈ neg, ratio a ≤ ratio b → b ∈ S) →
          (S ≠ Finset.univ → ∀ p : ℕ, IsExactOn K (Δ_of S) p) ∧
          (S = Finset.univ → ∀ p : ℕ, p + 1 < d → IsExactOn K (Δ_of S) p) := by
        intro n
        induction n with
        | zero =>
          intro S hcard hneS; exfalso; exact hneS.ne_empty (Finset.card_eq_zero.mp hcard)
        | succ m ihm =>
          intro S hcard hneS hS_sub hS_up
          obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S ratio hneS
          let V₀ : Finset (Fin s) := Finset.univ.filter (fun i => dot (F.σ j₀) (gens i) = 0)
          have hV₀_ne : V₀.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hker_bot : LinearMap.ker (dotLinearMap (F.σ j₀)) = ⊥ := by
              rw [← F.facet_span_eq_ker hfull j₀, Submodule.span_eq_bot]
              rintro v ⟨i, hi, rfl⟩
              have : i ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              rw [hemp] at this; simp at this
            obtain ⟨e⟩ := exists_linearEquiv_ker_dot (d := d) (by omega) (F.sigma_ne_zero j₀)
            have hdim0 : Module.finrank ℚ (LinearMap.ker (dotLinearMap (F.σ j₀))) = 0 := by
              rw [hker_bot, finrank_bot]
            have hdim1 : Module.finrank ℚ (Fin (d - 1) → ℚ) = d - 1 := Module.finrank_fin_fun ℚ
            rw [e.finrank_eq, hdim0] at hdim1
            have hd2 : 2 ≤ d := by simp [d]
            omega
          have hsimplex : ∀ p : ℕ, IsExactOn K { I : Finset (Fin s) | I ⊆ V₀ } p :=
            fun p => simplex_isExactOn K hV₀_ne p
          let S' : Finset (Fin F.r) := S.erase j₀
          by_cases hS'_ne : S'.Nonempty
          · -- `S' ≠ ∅`: apply IH on `S'`, and IH on `d - 1` for the intersection `Δ_of S' ∩ 2^{V₀}`!
            have hS'_card : S'.card = m := by
              rw [Finset.card_erase_of_mem hj₀S, hcard]; omega
            have hS'_sub : S' ⊆ neg := (Finset.erase_subset j₀ S).trans hS_sub
            have hS'_up : ∀ a ∈ S', ∀ b ∈ neg, ratio a ≤ ratio b → b ∈ S' := by
              intro a ha b hb hle
              have haS : a ∈ S := Finset.mem_of_mem_erase ha
              have hbS : b ∈ S := hS_up a haS b hb hle
              refine Finset.mem_erase.mpr ⟨fun hbj₀ => ?_, hbS⟩
              subst hbj₀
              have hja : ratio b ≤ ratio a := hj₀_min a haS
              have heq : ratio a = ratio b := le_antisymm hle hja
              exact hratio_inj a (hS_sub haS) b (Finset.ne_of_mem_erase ha) heq
            have hS'_prop : S' ≠ Finset.univ := fun huniv => by
              have : j₀ ∈ S' := huniv ▸ Finset.mem_univ j₀
              exact Finset.notMem_erase j₀ S this
            have hS'_exact : ∀ p : ℕ, IsExactOn K (Δ_of S') p :=
              (ihm S' hS'_card hS'_ne hS'_sub hS'_up).1 hS'_prop
            -- Construct `u₀ := u + ratio j₀ • x₀ ∈ ker(dotLinearMap (F.σ j₀))`!
            let u₀ : Fin d → ℚ := u + ratio j₀ • x₀
            have hu₀_j₀ : dot (F.σ j₀) u₀ = 0 := by
              simp only [u₀, ratio, dot_add_right, dot_smul_right]
              rw [div_mul_cancel₀ _ (ne_of_gt (hx₀_int j₀))]
              ring
            have hu₀_formula : ∀ j : Fin F.r, dot (F.σ j) u₀ = dot (F.σ j) x₀ * (ratio j₀ - ratio j) := fun j => by
              simp only [u₀, ratio, dot_add_right, dot_smul_right]
              have hxj : dot (F.σ j) x₀ ≠ 0 := ne_of_gt (hx₀_int j)
              field_simp
              ring
            have hu₀_S' : ∀ j ∈ S', dot (F.σ j) u₀ < 0 := fun j hj => by
              rw [hu₀_formula j]
              have hle : ratio j₀ ≤ ratio j := hj₀_min j (Finset.mem_of_mem_erase hj)
              have hne : ratio j₀ ≠ ratio j :=
                hratio_inj j₀ (hS_sub hj₀S) j (Finset.ne_of_mem_erase hj).symm
              exact mul_neg_of_pos_of_neg (hx₀_int j) (by linarith [lt_of_le_of_ne hle hne])
            have hu₀_out : ∀ j : Fin F.r, j ∉ S → 0 < dot (F.σ j) u₀ := fun j hj => by
              rw [hu₀_formula j]
              have hlt : ratio j < ratio j₀ := by
                by_cases hjneg : j ∈ neg
                · by_contra hle; push Not at hle
                  exact hj (hS_up j₀ hj₀S j hjneg hle)
                · exact lt_of_le_of_lt (hratio_nonpos j hjneg) (hratio_pos j₀ (hS_sub hj₀S))
              exact mul_pos (hx₀_int j) (by linarith)
            -- Restrict the cone to the `(d - 1)`-dimensional facet `ker(dotLinearMap (F.σ j₀))`!
            obtain ⟨e⟩ := exists_linearEquiv_ker_dot (d := d) (by omega) (F.sigma_ne_zero j₀)
            let emb : Fin V₀.card ↪o Fin s := V₀.orderEmbOfFin rfl
            have hemb_mem : ∀ a : Fin V₀.card, dot (F.σ j₀) (gens (emb a)) = 0 := fun a =>
              (Finset.mem_filter.mp (V₀.orderEmbOfFin_mem rfl a)).2
            let gens' : Fin V₀.card → (Fin (d - 1) → ℚ) := fun a =>
              e.symm ⟨gens (emb a), hemb_mem a⟩
            let u' : Fin (d - 1) → ℚ := e.symm ⟨u₀, hu₀_j₀⟩
            have he_gens' : ∀ a : Fin V₀.card, (e (gens' a)).1 = gens (emb a) := fun a =>
              congrArg Subtype.val (e.apply_symm_apply ⟨gens (emb a), hemb_mem a⟩)
            have he_u' : (e u').1 = u₀ := congrArg Subtype.val (e.apply_symm_apply ⟨u₀, hu₀_j₀⟩)
            have hgens'_ne : ∀ a : Fin V₀.card, gens' a ≠ 0 := fun a h0 => by
              have := he_gens' a; rw [h0, map_zero] at this; exact hne (emb a) this.symm
            have hinCone_iff : ∀ x : Fin (d - 1) → ℚ, InCone gens' x ↔ InCone gens (e x).1 := by
              intro x
              constructor
              · rintro ⟨c, hc, rfl⟩
                have hx_eq : (e (∑ a, c a • gens' a)).1 = ∑ a, c a • gens (emb a) := by
                  rw [map_sum]; simp only [Submodule.coe_sum, map_smul, SetLike.val_smul, he_gens']
                rw [hx_eq]
                refine ⟨fun i => if h : ∃ a, emb a = i then c (Classical.choose h) else 0, fun i => ?_, ?_⟩
                · dsimp only; split_ifs; exact hc _; exact le_rfl
                · rw [← Finset.sum_subset (s₁ := Finset.univ.map emb.toEmbedding) (Finset.subset_univ _)]
                  · rw [Finset.sum_map]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    have hex : ∃ a', emb a' = emb a := ⟨a, rfl⟩
                    simp only [RelEmbedding.coe_toEmbedding, dif_pos hex]
                    rw [emb.injective (Classical.choose_spec hex)]
                  · intro i _ hi
                    have hnot : ¬ ∃ a, emb a = i := fun ⟨a, ha⟩ =>
                      hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, ha⟩)
                    simp [dif_neg hnot]
              · intro hx
                obtain ⟨c, hc, hzero, hx_eq⟩ := (F.inCone_facet_iff j₀ (e x).1).mp ⟨hx, (e x).2⟩
                refine ⟨fun a => c (emb a), fun a => hc (emb a), ?_⟩
                apply e.injective; apply Subtype.ext
                rw [map_sum]; simp only [Submodule.coe_sum, map_smul, SetLike.val_smul, he_gens']
                rw [hx_eq]
                symm
                rw [← Finset.sum_subset (s₁ := Finset.univ.map emb.toEmbedding) (Finset.subset_univ _)]
                · rw [Finset.sum_map]; rfl
                · intro i _ hi
                  have hnot0 : dot (F.σ j₀) (gens i) ≠ 0 := by
                    intro h0
                    have hiV₀ : i ∈ V₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
                    have hrange : Set.range emb = (V₀ : Set (Fin s)) := Finset.range_orderEmbOfFin V₀ rfl
                    have : i ∈ Set.range emb := hrange.symm ▸ hiV₀
                    rcases this with ⟨a, rfl⟩
                    exact hi (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)
                  rw [hzero i hnot0, zero_smul]
            have hpointed' : ∀ x, InCone gens' x → InCone gens' (-x) → x = 0 := by
              intro x hx hnx
              apply e.injective; apply Subtype.ext
              have hx1 : InCone gens (e x).1 := (hinCone_iff x).mp hx
              have hnx1 : InCone gens (-(e x).1) := by
                have := (hinCone_iff (-x)).mp hnx; simpa using this
              rw [map_zero]
              exact hpointed (e x).1 hx1 hnx1
            have hfull' : Submodule.span ℚ (Set.range gens') = ⊤ := by
              rw [eq_top_iff]
              intro x _
              have hx_ker : (e x).1 ∈ Submodule.span ℚ
                  { v : Fin d → ℚ | ∃ i : Fin s, dot (F.σ j₀) (gens i) = 0 ∧ gens i = v } := by
                rw [F.facet_span_eq_ker hfull j₀]
                exact (e x).2
              have hmap_span : Submodule.map e.symm.toLinearMap
                  (Submodule.span ℚ (Set.range (fun a : Fin V₀.card =>
                    (⟨gens (emb a), hemb_mem a⟩ : LinearMap.ker (dotLinearMap (F.σ j₀)))))) =
                  Submodule.span ℚ (Set.range gens') := by
                rw [Submodule.map_span, ← Set.range_comp]; rfl
              rw [← hmap_span, Submodule.mem_map]
              refine ⟨e x, ?_, e.symm_apply_apply x⟩
              have hset : { v : Fin d → ℚ | ∃ i : Fin s, dot (F.σ j₀) (gens i) = 0 ∧ gens i = v } =
                  Set.range (fun a : Fin V₀.card => gens (emb a)) := by
                ext v
                simp only [Set.mem_ofPred_eq, Set.mem_range]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  have hiV₀ : i ∈ (V₀ : Set (Fin s)) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
                  rw [← Finset.range_orderEmbOfFin V₀ rfl] at hiV₀
                  rcases hiV₀ with ⟨a, rfl⟩
                  exact ⟨a, rfl⟩
                · rintro ⟨a, rfl⟩
                  exact ⟨emb a, hemb_mem a, rfl⟩
              rw [hset] at hx_ker
              have hval_span : Submodule.map (LinearMap.ker (dotLinearMap (F.σ j₀))).subtype
                  (Submodule.span ℚ (Set.range (fun a : Fin V₀.card =>
                    (⟨gens (emb a), hemb_mem a⟩ : LinearMap.ker (dotLinearMap (F.σ j₀)))))) =
                  Submodule.span ℚ (Set.range (fun a : Fin V₀.card => gens (emb a))) := by
                rw [Submodule.map_span, ← Set.range_comp]; rfl
              rw [← hval_span, Submodule.mem_map] at hx_ker
              rcases hx_ker with ⟨y, hy, hyx⟩
              have : y = e x := Subtype.ext hyx
              rwa [← this]
            obtain ⟨F'⟩ := exists_facetData gens'
            let neg' : Finset (Fin F'.r) := Finset.univ.filter (fun k => dot (F'.σ k) u' < 0)
            let Δ' : Set (Finset (Fin V₀.card)) :=
              { J | ∃ k ∈ neg', ∀ a ∈ J, dot (F'.σ k) (gens' a) = 0 }
            -- Prove the exact Farkas bridge: `I ∈ Δ_of S' ∩ {I | I ⊆ V₀} ↔ ∃ J ∈ Δ', J.map emb = I`!
            have hbridge : ∀ I : Finset (Fin s),
                I ∈ (Δ_of S' ∩ { I | I ⊆ V₀ }) ↔ ∃ J ∈ Δ', J.map emb.toEmbedding = I := by
              intro I
              constructor
              · rintro ⟨⟨j, hjS', hIj⟩, hIV₀⟩
                have hrange : (V₀ : Set (Fin s)) = Set.range emb := (Finset.range_orderEmbOfFin V₀ rfl).symm
                let J : Finset (Fin V₀.card) := Finset.univ.filter (fun a => emb a ∈ I)
                have hJmap : J.map emb.toEmbedding = I := by
                  ext i
                  simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    RelEmbedding.coe_toEmbedding]
                  constructor
                  · rintro ⟨a, ha, rfl⟩; exact ha
                  · intro hi
                    have hiV : i ∈ (V₀ : Set (Fin s)) := hIV₀ hi
                    rw [hrange] at hiV
                    rcases hiV with ⟨a, rfl⟩
                    exact ⟨a, hi, rfl⟩
                -- Apply `dual_farkas_cone` to the linear form `v ↦ dot (F.σ j) (e v)` on `Fin (d - 1) → ℚ`!
                let τ : Fin (d - 1) → ℚ := fun b => dot (F.σ j) (e (Pi.single b 1)).1
                have hτ_eq : ∀ x : Fin (d - 1) → ℚ, dot τ x = dot (F.σ j) (e x).1 := fun x => by
                  have hx_sum : x = ∑ b : Fin (d - 1), x b • Pi.single b (1 : ℚ) := by
                    ext c; simp [Finset.sum_apply, Pi.single_apply]
                  conv_rhs => rw [hx_sum, map_sum, Submodule.coe_sum, dot_sum_right]
                  simp only [map_smul, SetLike.val_smul, dot_smul_right]
                  simp only [dot, τ, mul_comm]
                have hτ_nonneg : ∀ x : Fin (d - 1) → ℚ, (∀ k : Fin F'.r, 0 ≤ dot (F'.σ k) x) → 0 ≤ dot τ x := by
                  intro x hx
                  rw [hτ_eq]
                  exact (F.mem_iff (e x).1).mp ((hinCone_iff x).mp ((F'.mem_iff x).mpr hx)) j
                obtain ⟨c, hc, hτ_comb⟩ := dual_farkas_cone F'.σ τ hτ_nonneg
                have hτu' : dot τ u' < 0 := by rw [hτ_eq, he_u']; exact hu₀_S' j hjS'
                rw [hτ_comb, dot_sum_left] at hτu'
                have hex_k : ∃ k : Fin F'.r, 0 < c k ∧ dot (F'.σ k) u' < 0 := by
                  by_contra hall; push Not at hall
                  have hnn : 0 ≤ ∑ k : Fin F'.r, dot (c k • F'.σ k) u' :=
                    Finset.sum_nonneg fun k _ => by
                      rw [dot_smul_left]
                      rcases lt_or_eq_of_le (hc k) with hpos | h0
                      · exact mul_nonneg (hc k) (hall k hpos)
                      · rw [← h0, zero_mul]
                  linarith
                obtain ⟨k, hck_pos, hk_neg⟩ := hex_k
                refine ⟨J, ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg⟩, fun a haJ => ?_⟩, hJmap⟩
                have haI : emb a ∈ I := (Finset.mem_filter.mp haJ).2
                have h0 : dot τ (gens' a) = 0 := by
                  rw [hτ_eq, he_gens']; exact hIj (emb a) haI
                rw [hτ_comb, dot_sum_left] at h0
                have hnn : ∀ m ∈ (Finset.univ : Finset (Fin F'.r)), 0 ≤ dot (c m • F'.σ m) (gens' a) :=
                  fun m _ => by rw [dot_smul_left]; exact mul_nonneg (hc m) (F'.dot_gen_nonneg m a)
                have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 k (Finset.mem_univ k)
                rw [dot_smul_left] at hterm
                exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hck_pos)
              · rintro ⟨J, ⟨k, hkneg', hJk⟩, rfl⟩
                have hIV₀ : J.map emb.toEmbedding ⊆ V₀ := by
                  intro i hi
                  rcases Finset.mem_map.mp hi with ⟨a, -, rfl⟩
                  exact V₀.orderEmbOfFin_mem rfl a
                refine ⟨?_, hIV₀⟩
                -- Extend `v ↦ dot (F'.σ k) (e.symm v)` from `ker(F.σ j₀)` to `Fin d → ℚ`!
                let φ : LinearMap.ker (dotLinearMap (F.σ j₀)) →ₗ[ℚ] ℚ :=
                  (dotLinearMap (F'.σ k)).comp e.symm.toLinearMap
                obtain ⟨τ, hτ⟩ := exists_dot_extension_of_ker (ne_of_gt (hx₀_int j₀)) φ
                -- Apply `dual_farkas_cone` on `Fin (F.r + 1)` with `Fin.snoc F.σ (-F.σ j₀)`!
                let σ_ext : Fin (F.r + 1) → (Fin d → ℚ) := Fin.snoc F.σ (-F.σ j₀)
                have hτ_nn : ∀ x : Fin d → ℚ, (∀ m : Fin (F.r + 1), 0 ≤ dot (σ_ext m) x) → 0 ≤ dot τ x := by
                  intro x hx
                  have hx_in : InCone gens x := (F.mem_iff x).mpr fun m => by
                    simpa [σ_ext] using hx m.castSucc
                  have hx_le0 : dot (F.σ j₀) x ≤ 0 := by
                    have := hx (Fin.last F.r)
                    simp only [σ_ext, Fin.snoc_last, dot_neg_left] at this
                    linarith
                  have hx_ge0 : 0 ≤ dot (F.σ j₀) x := (F.mem_iff x).mp hx_in j₀
                  have hx0 : dot (F.σ j₀) x = 0 := le_antisymm hx_le0 hx_ge0
                  have hsub : x = (e (e.symm ⟨x, hx0⟩)).1 := (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx0⟩)).symm
                  rw [hτ ⟨x, hx0⟩]
                  change 0 ≤ dot (F'.σ k) (e.symm ⟨x, hx0⟩)
                  exact (F'.mem_iff _).mp ((hinCone_iff _).mpr (by rwa [← hsub])) k
                obtain ⟨c, hc, hτ_comb⟩ := dual_farkas_cone σ_ext τ hτ_nn
                have hτ_ker : ∀ v : Fin d → ℚ, dot (F.σ j₀) v = 0 →
                    dot τ v = ∑ j : Fin F.r, c j.castSucc * dot (F.σ j) v := fun v hv0 => by
                  rw [hτ_comb, dot_sum_left, Fin.sum_univ_castSucc]
                  simp only [σ_ext, Fin.snoc_castSucc, Fin.snoc_last, dot_smul_left, dot_neg_left,
                    hv0, neg_zero, mul_zero, add_zero]
                have hτu₀ : dot τ u₀ < 0 := by
                  have := hτ ⟨u₀, hu₀_j₀⟩
                  change dot τ u₀ = dot (F'.σ k) u' at this
                  rw [this]
                  exact (Finset.mem_filter.mp hkneg').2
                rw [hτ_ker u₀ hu₀_j₀] at hτu₀
                have hex_j : ∃ j ∈ S', 0 < c j.castSucc := by
                  by_contra hall; push Not at hall
                  have hnn : 0 ≤ ∑ j : Fin F.r, c j.castSucc * dot (F.σ j) u₀ :=
                    Finset.sum_nonneg fun j _ => by
                      by_cases hjS' : j ∈ S'
                      · have h0 : c j.castSucc = 0 := le_antisymm (hall j hjS') (hc j.castSucc)
                        rw [h0, zero_mul]
                      · by_cases hjj₀ : j = j₀
                        · subst hjj₀; rw [hu₀_j₀, mul_zero]
                        · have hjS : j ∉ S := fun h => hjS' (Finset.mem_erase.mpr ⟨hjj₀, h⟩)
                          exact mul_nonneg (hc j.castSucc) (le_of_lt (hu₀_out j hjS))
                  linarith
                obtain ⟨j, hjS', hcj_pos⟩ := hex_j
                refine ⟨j, hjS', fun i hi => ?_⟩
                rcases Finset.mem_map.mp hi with ⟨a, haJ, rfl⟩
                have h0 : dot τ (gens (emb a)) = 0 := by
                  have := hτ ⟨gens (emb a), hemb_mem a⟩
                  change dot τ (gens (emb a)) = dot (F'.σ k) (gens' a) at this
                  rw [this]
                  exact hJk a haJ
                rw [hτ_ker (gens (emb a)) (hemb_mem a)] at h0
                have hnn : ∀ m ∈ (Finset.univ : Finset (Fin F.r)),
                    0 ≤ c m.castSucc * dot (F.σ m) (gens (emb a)) :=
                  fun m _ => mul_nonneg (hc m.castSucc) (F.dot_gen_nonneg m (emb a))
                have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j (Finset.mem_univ j)
                exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hcj_pos)
            -- Check `neg'` is nonempty, and proper when `S ≠ Finset.univ`!
            have hneg'_ne : neg'.Nonempty := by
              obtain ⟨j₁, hj₁⟩ := hS'_ne
              have hu₀_not : ¬ InCone gens u₀ := fun h => by
                linarith [(F.mem_iff u₀).mp h j₁, hu₀_S' j₁ hj₁]
              have hu'_not : ¬ InCone gens' u' := fun h =>
                hu₀_not (by rw [← he_u']; exact (hinCone_iff u').mp h)
              have hnot_all : ¬ ∀ k : Fin F'.r, 0 ≤ dot (F'.σ k) u' :=
                fun hall => hu'_not ((F'.mem_iff u').mpr hall)
              push Not at hnot_all
              obtain ⟨k, hk⟩ := hnot_all
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
            have hih_d := ih (by omega : 1 ≤ d'' + 1) gens' hgens'_ne hpointed' hfull' F' u'
            have hunion : Δ_of S = Δ_of S' ∪ { I : Finset (Fin s) | I ⊆ V₀ } := by
              ext I
              simp only [Δ_of, Set.mem_union, Set.mem_ofPred_eq, S', Finset.mem_erase]
              constructor
              · rintro ⟨j, hjS, hIj⟩
                by_cases hjj₀ : j = j₀
                · subst hjj₀
                  right; intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hIj i hi⟩
                · left; exact ⟨j, ⟨hjj₀, hjS⟩, hIj⟩
              · rintro (⟨j, ⟨_, hjS⟩, hIj⟩ | hIV₀)
                · exact ⟨j, hjS, hIj⟩
                · exact ⟨j₀, hj₀S, fun i hi => (Finset.mem_filter.mp (hIV₀ hi)).2⟩
            have h0_in_S' : ∅ ∈ Δ_of S' := by
              obtain ⟨j₁, hj₁⟩ := hS'_ne
              exact ⟨j₁, hj₁, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
            have hdown_V₀ : IsDownClosed { I : Finset (Fin s) | I ⊆ V₀ } :=
              fun hJI hI => hJI.trans hI
            refine ⟨fun hS_prop p => ?_, fun _ p hp => ?_⟩
            · have hneg'_prop : neg' ≠ Finset.univ := by
                intro huniv
                have hneg_u'_in : InCone gens' (-u') := (F'.mem_iff (-u')).mpr fun k => by
                  have hk_mem : k ∈ neg' := by rw [huniv]; exact Finset.mem_univ k
                  have hk : dot (F'.σ k) u' < 0 := (Finset.mem_filter.mp hk_mem).2
                  rw [dot_neg_right]; linarith
                have hneg_u₀_in : InCone gens (-u₀) := by
                  have := (hinCone_iff (-u')).mp hneg_u'_in
                  simpa [he_u'] using this
                have hex_out : ∃ j : Fin F.r, j ∉ S := by
                  by_contra hall; push Not at hall
                  exact hS_prop (Finset.eq_univ_iff_forall.mpr hall)
                obtain ⟨j_out, hj_out⟩ := hex_out
                have hle0 : 0 ≤ dot (F.σ j_out) (-u₀) := (F.mem_iff (-u₀)).mp hneg_u₀_in j_out
                rw [dot_neg_right] at hle0
                linarith [hu₀_out j_out hj_out]
              have hinter_exact : ∀ q : ℕ, IsExactOn K (Δ_of S' ∩ { I | I ⊆ V₀ }) q := fun q =>
                isExactOn_of_orderEmb K emb hbridge (hih_d.1 hneg'_ne hneg'_prop q)
              rw [hunion]
              cases p with
              | zero => exact mayer_vietoris_isExactOn_zero K h0_in_S' (hS'_exact 0)
              | succ q =>
                exact mayer_vietoris_isExactOn_succ K (hdown S') hdown_V₀ q
                  (hS'_exact (q + 1)) (hsimplex (q + 1)) (hinter_exact q)
            · rw [hunion]
              cases p with
              | zero => exact mayer_vietoris_isExactOn_zero K h0_in_S' (hS'_exact 0)
              | succ q =>
                have hinter_q : IsExactOn K (Δ_of S' ∩ { I | I ⊆ V₀ }) q := by
                  by_cases hneg'_univ : neg' = Finset.univ
                  · exact isExactOn_of_orderEmb K emb hbridge (hih_d.2 hneg'_univ q (by omega))
                  · exact isExactOn_of_orderEmb K emb hbridge (hih_d.1 hneg'_ne hneg'_univ q)
                exact mayer_vietoris_isExactOn_succ K (hdown S') hdown_V₀ q
                  (hS'_exact (q + 1)) (hsimplex (q + 1)) hinter_q
          · -- `S' = ∅`, so `S = {j₀}` and `Δ_of S` is a single nonempty simplex!
            rw [Finset.not_nonempty_iff_eq_empty] at hS'_ne
            have hSeq : S = {j₀} := by
              ext j
              simp only [Finset.mem_singleton]
              constructor
              · intro hj
                by_contra hne
                have : j ∈ S' := Finset.mem_erase.mpr ⟨hne, hj⟩
                rw [hS'_ne] at this; simp at this
              · rintro rfl; exact hj₀S
            have hΔ_eq : Δ_of S = { I : Finset (Fin s) | I ⊆ V₀ } := by
              ext I
              simp only [Δ_of, hSeq, Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq,
                Finset.subset_iff, V₀, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hΔ_eq]
            exact ⟨fun _ p => hsimplex p, fun _ p _ => hsimplex p⟩
      refine ⟨fun hneg_ne hneg_prop => ?_, fun hneg_univ => ?_⟩
      · exact (hupper_ind neg.card neg rfl hneg_ne (Finset.Subset.refl neg) (fun _ _ _ hb _ => hb)).1 hneg_prop
      · have hneg_univ' : neg = Finset.univ := hneg_univ
        have hneg_ne : neg.Nonempty := by
          rw [hneg_univ']
          have hr_pos : 0 < F.r := by
            by_contra hr0; push Not at hr0
            have hr_eq : F.r = 0 := Nat.le_zero.mp hr0
            have hfull_cone : ∀ x : Fin d → ℚ, InCone gens x := fun x =>
              (F.mem_iff x).mpr fun j => Fin.elim0 (hr_eq ▸ j)
            have hx0 := hpointed (Pi.single 0 1) (hfull_cone _) (hfull_cone _)
            have := congrFun hx0 0
            simp at this
          exact ⟨⟨0, hr_pos⟩, Finset.mem_univ _⟩
        exact (hupper_ind neg.card neg rfl hneg_ne (Finset.Subset.refl neg) (fun _ _ _ hb _ => hb)).2 hneg_univ

/-! ## Section 4: Graded Čech Exactness Below Dimension `d` -/

/-- For every `u : Fin d → ℚ` and every degree `p < d`, the `u`-graded Čech complex on
`gens : Fin s → (Fin d → ℚ)` is exact at degree `p`. -/
theorem cech_graded_exact (K : Type*) [CommRing K] {d s : ℕ} (hd : 1 ≤ d)
    (gens : Fin s → (Fin d → ℚ))
    (hne : ∀ i, gens i ≠ 0)
    (hpointed : ∀ x, InCone gens x → InCone gens (-x) → x = 0)
    (hfull : Submodule.span ℚ (Set.range gens) = ⊤)
    (F : FacetData gens) (u : Fin d → ℚ) {p : ℕ} (hp : p < d)
    (f : Finset (Fin s) → K)
    (hsupp : ∀ I : Finset (Fin s), (∃ j : Fin F.r, dot (F.σ j) u < 0 ∧ ∀ i ∈ I, dot (F.σ j) (gens i) = 0) →
      I.card = p → f I = 0)
    (hcocycle : ∀ I : Finset (Fin s), I.card = p + 1 → coboundary K f I = 0) :
    ∃ g : Finset (Fin s) → K,
      (∀ J : Finset (Fin s), (∃ j : Fin F.r, dot (F.σ j) u < 0 ∧ ∀ i ∈ J, dot (F.σ j) (gens i) = 0) →
        g J = 0) ∧
      (∀ I : Finset (Fin s), I.card = p → coboundary K g I = f I) := by
  have hs_ne : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsp : Submodule.span ℚ (Set.range gens) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      have : i ∈ (Finset.univ : Finset (Fin s)) := Finset.mem_univ i
      rw [hemp] at this; simp at this
    rw [hfull] at hsp
    have h1 : (Pi.single ⟨0, by omega⟩ (1 : ℚ) : Fin d → ℚ) = 0 := by
      have : (Pi.single ⟨0, by omega⟩ (1 : ℚ) : Fin d → ℚ) ∈ (⊥ : Submodule ℚ (Fin d → ℚ)) :=
        hsp ▸ Submodule.mem_top
      exact this
    have := congrFun h1 ⟨0, by omega⟩
    simp at this
  let neg : Finset (Fin F.r) := Finset.univ.filter (fun j => dot (F.σ j) u < 0)
  let Δ : Set (Finset (Fin s)) := { I | ∃ j ∈ neg, ∀ i ∈ I, dot (F.σ j) (gens i) = 0 }
  have hΔ_iff : ∀ I, I ∈ Δ ↔ ∃ j : Fin F.r, dot (F.σ j) u < 0 ∧ ∀ i ∈ I, dot (F.σ j) (gens i) = 0 := by
    intro I
    simp only [Δ, neg, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  cases p with
  | zero =>
    refine ⟨0, fun _ _ => rfl, fun I hcard => ?_⟩
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hcard
    subst hI0
    rw [coboundary_empty]
    obtain ⟨v₀, -⟩ := hs_ne
    have h1 := hcocycle {v₀} (Finset.card_singleton v₀)
    have h2 : coboundary K f {v₀} = f ∅ := by simp [coboundary, signPos_singleton]
    rw [← h2, h1]
  | succ q =>
    obtain ⟨h, hh⟩ := simplex_isExactOn K hs_ne (q + 1) f (fun I _ hcard => hcocycle I hcard)
    have hΔ_exact : IsExactOn K Δ q := by
      by_cases hneg_ne : neg.Nonempty
      · have hls := line_shelling_exact K d hd gens hne hpointed hfull F u
        by_cases hneg_univ : neg = Finset.univ
        · exact hls.2 hneg_univ q hp
        · exact hls.1 hneg_ne hneg_univ q
      · rw [Finset.not_nonempty_iff_eq_empty] at hneg_ne
        have hΔ_emp : Δ = ∅ := by
          ext I; simp [Δ, hneg_ne]
        rw [hΔ_emp]; exact isExactOn_empty K q
    obtain ⟨k, hk⟩ := hΔ_exact h fun I hI hcard => by
      rw [hh I (Finset.subset_univ I) hcard]
      exact hsupp I ((hΔ_iff I).mp hI) hcard
    let g : Finset (Fin s) → K := fun J =>
      if J.card = q then h J - coboundary K k J else 0
    refine ⟨g, fun J hJ => ?_, fun I hcard => ?_⟩
    · by_cases hJc : J.card = q
      · simp only [g, if_pos hJc]
        rw [hk J ((hΔ_iff J).mpr hJ) hJc, sub_self]
      · simp [g, if_neg hJc]
    · have hcb : coboundary K g I = coboundary K (fun J => h J - coboundary K k J) I := by
        rw [coboundary, coboundary]
        refine Finset.sum_congr rfl fun t ht => ?_
        have her : (I.erase t).card = q := by rw [Finset.card_erase_of_mem ht, hcard]; omega
        simp [g, if_pos her]
      rw [hcb, coboundary_sub, coboundary_coboundary, sub_zero]
      exact hh I (Finset.subset_univ I) hcard

end MO167385

end CechShelling

section Reductions

open scoped BigOperators Classical
open Ideal OMA.S_mo_167385

namespace MO167385

/-! ## Section 1: Laurent Polynomials and Cyclic Group Algebras -/

/-- `AddMonoidAlgebra R ℤ` is Cohen-Macaulay whenever `R` is Cohen-Macaulay. -/
lemma isCohenMacaulay_addMonoidAlgebra_int {R : Type*} [CommRing R] (hR : IsCohenMacaulay R) :
    IsCohenMacaulay (AddMonoidAlgebra R ℤ) := by
  have hpoly : IsCohenMacaulay (Polynomial R) := isCohenMacaulay_polynomial hR
  have : IsLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) (LaurentPolynomial R) :=
    LaurentPolynomial.isLocalization
  exact isCohenMacaulay_of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R)) hpoly

/-- `AddMonoidAlgebra R (Fin u → ℤ)` is Cohen-Macaulay whenever `R` is Cohen-Macaulay. -/
lemma isCohenMacaulay_addMonoidAlgebra_fin_int {R : Type*} [CommRing R] (hR : IsCohenMacaulay R) :
    ∀ u : ℕ, IsCohenMacaulay (AddMonoidAlgebra R (Fin u → ℤ)) := by
  intro u
  induction u with
  | zero =>
    let e : R ≃+* AddMonoidAlgebra R (Fin 0 → ℤ) :=
      { toFun := fun r => AddMonoidAlgebra.single 0 r
        invFun := fun f => f.coeff 0
        left_inv := fun r => by simp [AddMonoidAlgebra.coeff_single]
        right_inv := fun f => AddMonoidAlgebra.ext (Finsupp.ext fun x => by
          have hx : x = 0 := Subsingleton.elim x 0
          subst hx; simp [AddMonoidAlgebra.coeff_single])
        map_mul' := fun r s => by simp [AddMonoidAlgebra.single_mul_single]
        map_add' := fun r s => by simp }
    exact isCohenMacaulay_of_ringEquiv e hR
  | succ u ih =>
    let e_add : (Fin (u + 1) → ℤ) ≃+ ℤ × (Fin u → ℤ) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, v⟩ => by ext <;> simp
        map_add' := fun v w => by ext <;> simp }
    let e₁ : AddMonoidAlgebra (AddMonoidAlgebra R (Fin u → ℤ)) ℤ ≃+*
        AddMonoidAlgebra R (ℤ × (Fin u → ℤ)) :=
      AddMonoidAlgebra.curryRingEquiv.symm
    let e₂ : AddMonoidAlgebra R (ℤ × (Fin u → ℤ)) ≃+* AddMonoidAlgebra R (Fin (u + 1) → ℤ) :=
      (AddMonoidAlgebra.domCongr ℕ R e_add.symm).toRingEquiv
    exact isCohenMacaulay_of_ringEquiv (e₁.trans e₂) (isCohenMacaulay_addMonoidAlgebra_int ih)

/-- `MonoidAlgebra R (Multiplicative (ZMod n))` for `n ≥ 1` is isomorphic to `R[X] ⧸ (X^n - 1)`,
hence Cohen-Macaulay whenever `R` is Cohen-Macaulay. -/
lemma isCohenMacaulay_monoidAlgebra_zmod {R : Type*} [CommRing R] (hR : IsCohenMacaulay R)
    {n : ℕ} (hn : 1 ≤ n) :
    IsCohenMacaulay (MonoidAlgebra R (Multiplicative (ZMod n))) := by
  by_cases hsub : Subsingleton R
  · have : Subsingleton (MonoidAlgebra R (Multiplicative (ZMod n))) := inferInstance
    refine ⟨inferInstance, fun P hP => False.elim (hP.ne_top (Subsingleton.elim P ⊤))⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
  have : NeZero n := ⟨by omega⟩
  have hpoly : IsCohenMacaulay (Polynomial R) := isCohenMacaulay_polynomial hR
  let f : Polynomial R := Polynomial.X ^ n - 1
  have hf_monic : f.Monic := by
    have hdeg : (-1 : Polynomial R).degree < (n : WithBot ℕ) := by
      calc (-1 : Polynomial R).degree ≤ (0 : WithBot ℕ) := by
            rw [Polynomial.degree_neg]; exact Polynomial.degree_one_le
        _ < (n : WithBot ℕ) := by exact_mod_cast (show 0 < n by omega)
    simpa [f, sub_eq_add_neg] using Polynomial.monic_X_pow_add hdeg
  have hquot_cm : IsCohenMacaulay (Polynomial R ⧸ Ideal.span {f}) :=
    isCohenMacaulay_quotient_of_regular hpoly hf_monic.isRegular.left
  -- Build the ring isomorphism `Polynomial R ⧸ Ideal.span {X^n - 1} ≃+* MonoidAlgebra R (Multiplicative (ZMod n))`.
  let t : MonoidAlgebra R (Multiplicative (ZMod n)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1
  let evalT : Polynomial R →+* MonoidAlgebra R (Multiplicative (ZMod n)) :=
    Polynomial.eval₂RingHom MonoidAlgebra.singleOneRingHom t
  have hevalT_X : evalT Polynomial.X = t := Polynomial.eval₂_X _ _
  have hevalT_C : ∀ r : R, evalT (Polynomial.C r) = MonoidAlgebra.single 1 r :=
    fun r => Polynomial.eval₂_C _ _
  have ht_pow : ∀ k : ℕ, t ^ k = MonoidAlgebra.single (Multiplicative.ofAdd (k : ZMod n)) 1 := by
    intro k
    induction k with
    | zero => simp [t]; rfl
    | succ k ih =>
      rw [pow_succ, ih, MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      change Multiplicative.ofAdd ((k : ZMod n) + 1) = Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)
      push_cast; rfl
  have heval_f : evalT f = 0 := by
    simp only [f, map_sub, map_pow, map_one, hevalT_X, ht_pow n]
    have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
    rw [hn0]
    change MonoidAlgebra.single (1 : Multiplicative (ZMod n)) (1 : R) - 1 = 0
    exact sub_self 1
  have hsurj : Function.Surjective evalT := by
    intro g
    refine MonoidAlgebra.induction_linear g ⟨0, map_zero _⟩
      (fun _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩) (fun a r => ?_)
    let k : ℕ := (Multiplicative.toAdd a).val
    refine ⟨Polynomial.C r * Polynomial.X ^ k, ?_⟩
    rw [map_mul, map_pow, hevalT_C, hevalT_X, ht_pow k, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 1
    change Multiplicative.ofAdd ((Multiplicative.toAdd a).val : ZMod n) = a
    rw [ZMod.natCast_zmod_val]
    rfl
  have hker : RingHom.ker evalT = Ideal.span {f} := by
    apply le_antisymm
    · intro p hp
      have hp0 : evalT p = 0 := hp
      -- Divide `p` by the monic polynomial `f = X^n - 1`!
      have hdiv := Polynomial.modByMonic_add_div p f
      let q := p /ₘ f
      let rem := p %ₘ f
      have hrem_deg : rem.degree < (n : WithBot ℕ) := by
        calc rem.degree < f.degree := Polynomial.degree_modByMonic_lt p hf_monic
          _ = (n : WithBot ℕ) := by
              have hdeg1 : (-1 : Polynomial R).degree < (Polynomial.X ^ n : Polynomial R).degree := by
                rw [Polynomial.degree_X_pow, Polynomial.degree_neg]
                exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast (show 0 < n by omega))
              change (Polynomial.X ^ n - 1 : Polynomial R).degree = (n : WithBot ℕ)
              rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt hdeg1,
                Polynomial.degree_X_pow]
      have hrem_eval : evalT rem = 0 := by
        have h1 : evalT p = evalT rem + evalT f * evalT q := by
          conv_lhs => rw [← hdiv]
          rw [map_add, map_mul]
        rw [hp0, heval_f, zero_mul, add_zero] at h1
        exact h1.symm
      have hrem_zero : rem = 0 := by
        ext k
        rw [Polynomial.coeff_zero]
        by_cases hkn : k < n
        · have hcoeff : (evalT rem).coeff (Multiplicative.ofAdd (k : ZMod n)) = rem.coeff k := by
            have hrem_sum : rem = ∑ i ∈ Finset.range n, Polynomial.C (rem.coeff i) * Polynomial.X ^ i := by
              ext j
              rw [Polynomial.finsetSum_coeff]
              simp only [Polynomial.coeff_C_mul_X_pow]
              by_cases hjn : j < n
              · rw [Finset.sum_eq_single j]
                · simp
                · intro i _ hij; exact if_neg (Ne.symm hij)
                · intro hnot; exact absurd (Finset.mem_range.mpr hjn) hnot
              · rw [Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)]
                exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrem_deg (by exact_mod_cast (show n ≤ j by omega)))
            conv_lhs => rw [hrem_sum, map_sum]
            rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
            · rw [map_mul, map_pow, hevalT_C, hevalT_X, ht_pow k, MonoidAlgebra.single_mul_single,
                one_mul, mul_one, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
            · intro i hi hik
              rw [map_mul, map_pow, hevalT_C, hevalT_X, ht_pow i, MonoidAlgebra.single_mul_single,
                one_mul, mul_one, MonoidAlgebra.coeff_single]
              refine Finsupp.single_eq_of_ne ?_
              intro heq
              have hmod : (i : ZMod n) = (k : ZMod n) := Multiplicative.ofAdd.injective heq.symm
              have hval := congrArg ZMod.val hmod
              rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi), ZMod.val_natCast_of_lt hkn] at hval
              exact hik hval
            · intro hnot; exact absurd (Finset.mem_range.mpr hkn) hnot
          rw [← hcoeff, hrem_eval]; rfl
        · exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hrem_deg (by exact_mod_cast (show n ≤ k by omega)))
      have hp_eq : p = f * q := by
        rw [← hdiv]; change rem + f * q = f * q; rw [hrem_zero, zero_add]
      rw [hp_eq]
      exact Ideal.mem_span_singleton.mpr ⟨q, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact heval_f
  let e : (Polynomial R ⧸ Ideal.span {f}) ≃+* MonoidAlgebra R (Multiplicative (ZMod n)) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact isCohenMacaulay_of_ringEquiv e hquot_cm

/-- Iterated cyclic group algebra over a Cohen-Macaulay ring is Cohen-Macaulay. -/
lemma isCohenMacaulay_monoidAlgebra_pi_zmod {R : Type*} [CommRing R] (hR : IsCohenMacaulay R) :
    ∀ (t : ℕ) (n : Fin t → ℕ), (∀ i, 1 ≤ n i) →
      IsCohenMacaulay (MonoidAlgebra R ((i : Fin t) → Multiplicative (ZMod (n i)))) := by
  intro t
  induction t with
  | zero =>
    intro n _
    let e : R ≃+* MonoidAlgebra R ((i : Fin 0) → Multiplicative (ZMod (n i))) :=
      { toFun := fun r => MonoidAlgebra.single 1 r
        invFun := fun f => f.coeff 1
        left_inv := fun r => by simp [MonoidAlgebra.coeff_single]
        right_inv := fun f => MonoidAlgebra.ext (Finsupp.ext fun x => by
          have hx : x = 1 := Subsingleton.elim x 1
          subst hx; simp [MonoidAlgebra.coeff_single])
        map_mul' := fun r s => by simp [MonoidAlgebra.single_mul_single]
        map_add' := fun r s => by simp }
    exact isCohenMacaulay_of_ringEquiv e hR
  | succ t ih =>
    intro n hn
    let e_mul : ((i : Fin (t + 1)) → Multiplicative (ZMod (n i))) ≃*
        Multiplicative (ZMod (n 0)) × ((i : Fin t) → Multiplicative (ZMod (n i.succ))) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, v⟩ => by ext <;> simp
        map_mul' := fun v w => by ext <;> simp }
    let S := MonoidAlgebra R ((i : Fin t) → Multiplicative (ZMod (n i.succ)))
    have hS : IsCohenMacaulay S := ih (fun i => n i.succ) (fun i => hn i.succ)
    let e₁ : MonoidAlgebra S (Multiplicative (ZMod (n 0))) ≃+*
        MonoidAlgebra R (Multiplicative (ZMod (n 0)) × ((i : Fin t) → Multiplicative (ZMod (n i.succ)))) :=
      MonoidAlgebra.curryRingEquiv.symm
    let e₂ : MonoidAlgebra R (Multiplicative (ZMod (n 0)) × ((i : Fin t) → Multiplicative (ZMod (n i.succ)))) ≃+*
        MonoidAlgebra R ((i : Fin (t + 1)) → Multiplicative (ZMod (n i))) :=
      (MonoidAlgebra.domCongr ℕ R e_mul.symm).toRingEquiv
    exact isCohenMacaulay_of_ringEquiv (e₁.trans e₂) (isCohenMacaulay_monoidAlgebra_zmod hS (hn 0))

/-! ## Section 2: Units Splitting for Saturated Monoids in `Fin r → ℤ` -/

/-- Split off the unit subgroup `U = M₀ ∩ (-M₀)` of a fine saturated submonoid `M₀ ⊆ Fin r → ℤ`,
reducing `AddMonoidAlgebra K M₀` to the sharp case over the same field `K`. -/
lemma isCohenMacaulay_addMonoidAlgebra_field_of_sharp.{u_k}
    (hsharp_field : ∀ (K : Type u_k) [Field K] {d : ℕ} (M : AddSubmonoid (Fin d → ℤ)),
      (∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M) →
      AddSubgroup.closure (M : Set (Fin d → ℤ)) = ⊤ →
      (∀ (x : Fin d → ℤ) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M) →
      (∀ x : Fin d → ℤ, x ∈ M → -x ∈ M → x = 0) →
      IsCohenMacaulay (AddMonoidAlgebra K M))
    (K : Type u_k) [Field K] {r : ℕ} (M₀ : AddSubmonoid (Fin r → ℤ))
    (hfg : ∃ gens : Finset (Fin r → ℤ), AddSubmonoid.closure (gens : Set (Fin r → ℤ)) = M₀)
    (hgen : AddSubgroup.closure (M₀ : Set (Fin r → ℤ)) = ⊤)
    (hsat : ∀ (x : Fin r → ℤ) (n : ℕ), 0 < n → n • x ∈ M₀ → x ∈ M₀) :
    IsCohenMacaulay (AddMonoidAlgebra K M₀) := by
  let U : Submodule ℤ (Fin r → ℤ) :=
    { carrier := { x | x ∈ M₀ ∧ -x ∈ M₀ }
      add_mem' := fun ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ =>
        ⟨M₀.add_mem hx₁ hy₁, by rw [neg_add]; exact M₀.add_mem hx₂ hy₂⟩
      zero_mem' := ⟨M₀.zero_mem, by simp [M₀.zero_mem]⟩
      smul_mem' := fun a x ⟨hx₁, hx₂⟩ => by
        cases a with
        | ofNat n =>
          exact ⟨by simpa using M₀.nsmul_mem hx₁ n, by simpa [smul_neg] using M₀.nsmul_mem hx₂ n⟩
        | negSucc n =>
          have h1 : Int.negSucc n • x = (n + 1) • (-x) := by
            rw [negSucc_zsmul, ← smul_neg]
          have h2 : -(Int.negSucc n • x) = (n + 1) • x := by
            rw [negSucc_zsmul, neg_neg]
          exact ⟨h1 ▸ M₀.nsmul_mem hx₂ (n + 1), h2 ▸ M₀.nsmul_mem hx₁ (n + 1)⟩ }
  let Q := (Fin r → ℤ) ⧸ U
  have : Module.Finite ℤ Q := Module.Finite.of_surjective U.mkQ (Submodule.mkQ_surjective U)
  have : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a q haq
    rcases eq_or_ne a 0 with rfl | ha0
    · left; rfl
    · right
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at haq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hn : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
      have hna : a.natAbs • x ∈ U := by
        rcases Int.natAbs_eq a with hpos | hneg
        · have : (a.natAbs : ℤ) • x = a • x := by conv_rhs => rw [hpos]
          simpa using (this ▸ haq : (a.natAbs : ℤ) • x ∈ U)
        · have : (a.natAbs : ℤ) • x = -(a • x) := by
            conv_rhs => rw [hneg]
            rw [neg_smul, neg_neg]
          simpa using (this ▸ U.neg_mem haq : (a.natAbs : ℤ) • x ∈ U)
      exact ⟨hsat x a.natAbs hn hna.1, hsat (-x) a.natAbs hn (by simpa [smul_neg] using hna.2)⟩
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  have : Module.Finite ℤ U := IsNoetherian.noetherian U |> Module.Finite.iff_fg.mpr
  have : Module.IsTorsionFree ℤ U := Submodule.instIsTorsionFree U
  have : Module.Free ℤ U := Module.free_of_finite_type_torsion_free'
  -- Build finite free bases `Fin d` for `Q` and `Fin u` for `U`.
  let bQ := Module.Free.chooseBasis ℤ Q
  let bU := Module.Free.chooseBasis ℤ U
  have : Fintype (Module.Free.ChooseBasisIndex ℤ Q) := Module.Free.ChooseBasisIndex.fintype ℤ Q
  have : Fintype (Module.Free.ChooseBasisIndex ℤ U) := Module.Free.ChooseBasisIndex.fintype ℤ U
  let d := Fintype.card (Module.Free.ChooseBasisIndex ℤ Q)
  let u := Fintype.card (Module.Free.ChooseBasisIndex ℤ U)
  let eQ : Q ≃ₗ[ℤ] (Fin d → ℤ) :=
    bQ.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm)
  let eU : U ≃ₗ[ℤ] (Fin u → ℤ) :=
    bU.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm)
  -- Split `U.mkQ : (Fin r → ℤ) →ₗ[ℤ] Q` via a basis section `sec : (Fin d → ℤ) →ₗ[ℤ] (Fin r → ℤ)`.
  let sec_vec : Fin d → (Fin r → ℤ) := fun i =>
    Classical.choose (Submodule.mkQ_surjective U (eQ.symm (Pi.single i 1)))
  have hsec_vec : ∀ i : Fin d, U.mkQ (sec_vec i) = eQ.symm (Pi.single i 1) := fun i =>
    Classical.choose_spec (Submodule.mkQ_surjective U (eQ.symm (Pi.single i 1)))
  let sec : (Fin d → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := fun w => ∑ i : Fin d, w i • sec_vec i
      map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum, mul_smul] }
  have hsec_inv : ∀ w : Fin d → ℤ, eQ (U.mkQ (sec w)) = w := by
    intro w
    change eQ (U.mkQ (∑ i : Fin d, w i • sec_vec i)) = w
    rw [map_sum, map_sum]
    ext j
    simp only [map_smul, hsec_vec, eQ.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    simp
  -- Construct `(Fin r → ℤ) ≃+ (Fin u → ℤ) × (Fin d → ℤ)`!
  let π : (Fin r → ℤ) →ₗ[ℤ] (Fin d → ℤ) := eQ.toLinearMap.comp U.mkQ
  have hπ_sec : ∀ w, π (sec w) = w := hsec_inv
  have hsub_mem_U : ∀ x : Fin r → ℤ, x - sec (π x) ∈ U := fun x => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    apply eQ.injective
    rw [map_sub, map_sub, map_zero]
    exact sub_eq_zero.mpr (hπ_sec (π x)).symm
  let splitEquiv : (Fin r → ℤ) ≃+ (Fin u → ℤ) × (Fin d → ℤ) :=
    { toFun := fun x => (eU ⟨x - sec (π x), hsub_mem_U x⟩, π x)
      invFun := fun p => (eU.symm p.1).1 + sec p.2
      left_inv := fun x => by
        simp only [eU.symm_apply_apply, sub_add_cancel]
      right_inv := fun ⟨a, w⟩ => by
        have hπ_u : π (eU.symm a).1 = 0 := by
          change eQ (U.mkQ (eU.symm a).1) = 0
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (eU.symm a).2, map_zero]
        have hπ_sum : π ((eU.symm a).1 + sec w) = w := by
          rw [map_add, hπ_u, zero_add, hπ_sec]
        ext
        · simp only [hπ_sum, add_sub_cancel_right]
          exact congrFun (eU.apply_symm_apply a) _
        · exact congrFun hπ_sum _
      map_add' := fun x y => by
        ext
        · have h1 : (x + y) - sec (π (x + y)) = (x - sec (π x)) + (y - sec (π y)) := by
            rw [map_add, map_add]; abel
          change (eU ⟨(x + y) - sec (π (x + y)), _⟩) _ = _
          have hsub : (⟨(x + y) - sec (π (x + y)), hsub_mem_U (x + y)⟩ : U) =
              ⟨x - sec (π x), hsub_mem_U x⟩ + ⟨y - sec (π y), hsub_mem_U y⟩ := Subtype.ext h1
          rw [hsub, map_add]; rfl
        · exact congrFun (map_add π x y) _ }
  -- Define the sharp image monoid `M₁ := M₀.map π.toAddMonoidHom`.
  let M₁ : AddSubmonoid (Fin d → ℤ) := M₀.map π.toAddMonoidHom
  have hmem_M₀_iff : ∀ x : Fin r → ℤ, x ∈ M₀ ↔ π x ∈ M₁ := by
    intro x
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hyM₀, hyx⟩
      have hdiff : x - y ∈ U := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
        apply eQ.injective
        rw [map_sub, map_sub, map_zero]
        exact sub_eq_zero.mpr hyx.symm
      have hx_eq : x = (x - y) + y := by abel
      rw [hx_eq]
      exact M₀.add_mem hdiff.1 hyM₀
  have hM₁_fg : ∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M₁ := by
    obtain ⟨gens, hgens⟩ := hfg
    refine ⟨gens.image π.toAddMonoidHom, ?_⟩
    rw [Finset.coe_image, ← AddMonoidHom.map_mclosure (f := π.toAddMonoidHom), hgens]
  have hM₁_gen : AddSubgroup.closure (M₁ : Set (Fin d → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hmem : sec w ∈ AddSubgroup.closure (M₀ : Set (Fin r → ℤ)) := hgen.symm ▸ trivial
    have hmap : π (sec w) ∈ AddSubgroup.map π.toAddMonoidHom (AddSubgroup.closure (M₀ : Set (Fin r → ℤ))) :=
      ⟨sec w, hmem, rfl⟩
    rw [hπ_sec, AddMonoidHom.map_closure] at hmap
    exact hmap
  have hM₁_sat : ∀ (w : Fin d → ℤ) (n : ℕ), 0 < n → n • w ∈ M₁ → w ∈ M₁ := by
    intro w n hn hnw
    have hsec_nw : n • sec w ∈ M₀ := by
      rw [hmem_M₀_iff, map_nsmul, hπ_sec]; exact hnw
    have hsec_w : sec w ∈ M₀ := hsat (sec w) n hn hsec_nw
    exact ⟨sec w, hsec_w, hπ_sec w⟩
  have hM₁_sharp : ∀ w : Fin d → ℤ, w ∈ M₁ → -w ∈ M₁ → w = 0 := by
    intro w hw hnw
    have h1 : sec w ∈ M₀ := (hmem_M₀_iff (sec w)).mpr (by rwa [hπ_sec])
    have h2 : -sec w ∈ M₀ := (hmem_M₀_iff (-sec w)).mpr (by rw [map_neg, hπ_sec]; exact hnw)
    have hU : sec w ∈ U := ⟨h1, h2⟩
    rw [← hπ_sec w]
    change eQ (U.mkQ (sec w)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hU, map_zero]
  have hM₁_cm : IsCohenMacaulay (AddMonoidAlgebra K M₁) :=
    hsharp_field K M₁ hM₁_fg hM₁_gen hM₁_sat hM₁_sharp
  -- Identify `M₀ ≃+ (Fin u → ℤ) × M₁`!
  let monEquiv : M₀ ≃+ (Fin u → ℤ) × M₁ :=
    { toFun := fun x => ((splitEquiv x.1).1, ⟨π x.1, (hmem_M₀_iff x.1).mp x.2⟩)
      invFun := fun p => ⟨splitEquiv.symm (p.1, p.2.1), (hmem_M₀_iff _).mpr (by
        have hπ_inv : π (splitEquiv.symm (p.1, p.2.1)) = p.2.1 :=
          congrArg Prod.snd (splitEquiv.apply_symm_apply (p.1, p.2.1))
        rw [hπ_inv]; exact p.2.2)⟩
      left_inv := fun x => Subtype.ext (splitEquiv.symm_apply_apply x.1)
      right_inv := fun ⟨a, ⟨w, hw⟩⟩ => by
        apply Prod.ext
        · dsimp only
          exact congrArg Prod.fst (splitEquiv.apply_symm_apply (a, w))
        · apply Subtype.ext
          dsimp only
          exact congrArg Prod.snd (splitEquiv.apply_symm_apply (a, w))
      map_add' := fun x y => by
        apply Prod.ext
        · dsimp only
          exact congrArg Prod.fst (splitEquiv.map_add x.1 y.1)
        · apply Subtype.ext; dsimp only; exact map_add π x.1 y.1 }
  let e_alg : AddMonoidAlgebra (AddMonoidAlgebra K M₁) (Fin u → ℤ) ≃+* AddMonoidAlgebra K M₀ :=
    AddMonoidAlgebra.curryRingEquiv.symm.trans
      (AddMonoidAlgebra.domCongr ℕ K monEquiv.symm).toRingEquiv
  exact isCohenMacaulay_of_ringEquiv e_alg (isCohenMacaulay_addMonoidAlgebra_fin_int hM₁_cm u)

/-! ## Section 3: Dedekind Domain to Field Reduction -/

/-- Coefficient of a finite sum in `AddMonoidAlgebra`. -/
lemma addMonoidAlgebra_coeff_sum {R M ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → AddMonoidAlgebra R M) :
    (∑ i ∈ s, f i).coeff = ∑ i ∈ s, (f i).coeff :=
  map_sum AddMonoidAlgebra.coeffAddEquiv f s

/-- Ring homomorphism induced on `AddMonoidAlgebra` by applying `f : k →+* S` to coefficients. -/
noncomputable def mapCoeffRingHom {k S : Type*} [CommRing k] [CommRing S] (f : k →+* S)
    (M : Type*) [AddCommMonoid M] : AddMonoidAlgebra k M →+* AddMonoidAlgebra S M :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp f)
    { toFun := fun m => AddMonoidAlgebra.single (Multiplicative.toAdd m) (1 : S)
      map_one' := rfl
      map_mul' := fun a b => by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl }
    (fun _ _ => mul_comm _ _)

lemma mapCoeffRingHom_single {k S : Type*} [CommRing k] [CommRing S] (f : k →+* S)
    (M : Type*) [AddCommMonoid M] (m : M) (r : k) :
    mapCoeffRingHom f M (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single m (f r) := by
  dsimp only [mapCoeffRingHom, AddMonoidAlgebra.liftNCRingHom]
  change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single m r) = _
  rw [AddMonoidAlgebra.liftNC_single]
  change AddMonoidAlgebra.single 0 (f r) * AddMonoidAlgebra.single m 1 = AddMonoidAlgebra.single m (f r)
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

lemma coeff_mapCoeffRingHom {k S : Type*} [CommRing k] [CommRing S] (f : k →+* S)
    (M : Type*) [AddCommMonoid M] (g : AddMonoidAlgebra k M) (m : M) :
    (mapCoeffRingHom f M g).coeff m = f (g.coeff m) := by
  refine AddMonoidAlgebra.induction_linear g (by simp)
    (fun x y hx hy => by simp [map_add, hx, hy]) (fun m' r => ?_)
  rw [mapCoeffRingHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases h : m' = m
  · subst h; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), map_zero]

/-- Changing coefficients of `AddMonoidAlgebra k M` along a localization `k → S` is a localization
at the image of the submonoid `T ≤ k`. -/
lemma isLocalization_addMonoidAlgebra {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (T : Submonoid k) [IsLocalization T S] {M : Type*} [AddCommMonoid M] :
    let mapC : AddMonoidAlgebra k M →+* AddMonoidAlgebra S M :=
      mapCoeffRingHom (algebraMap k S) M
    let alg : Algebra (AddMonoidAlgebra k M) (AddMonoidAlgebra S M) := mapC.toAlgebra
    @IsLocalization (AddMonoidAlgebra k M) _
      (Submonoid.map (@AddMonoidAlgebra.singleZeroRingHom k M _ _).toMonoidHom T)
      (AddMonoidAlgebra S M) _ alg := by
  intro mapC alg
  let _ := alg
  have hsingle : ∀ a : k, mapC (AddMonoidAlgebra.single 0 a) = AddMonoidAlgebra.single 0 (algebraMap k S a) :=
    fun a => mapCoeffRingHom_single (algebraMap k S) M 0 a
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩⟩
    change IsUnit (mapC (AddMonoidAlgebra.single 0 t))
    rw [hsingle]
    have hu : IsUnit (algebraMap k S t) := IsLocalization.map_units S ⟨t, ht⟩
    exact hu.map (@AddMonoidAlgebra.singleZeroRingHom S M _ _)
  · intro g
    -- Find a common denominator `s ∈ T` for all coefficients of `g` on `g.coeff.support`!
    have hden : ∀ F : Finset M, ∃ s : T, ∀ m ∈ F, ∃ a : k, algebraMap k S s.1 * g.coeff m = algebraMap k S a := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact ⟨1, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      | insert m₀ F' _ ih =>
        obtain ⟨s₁, hs₁⟩ := ih
        obtain ⟨⟨a₀, s₀⟩, h₀⟩ := IsLocalization.surj T (g.coeff m₀)
        refine ⟨s₀ * s₁, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · refine ⟨s₁.1 * a₀, ?_⟩
          have h0' : algebraMap k S s₀.1 * g.coeff m = algebraMap k S a₀ := by simpa [mul_comm] using h₀
          rw [Submonoid.coe_mul, map_mul, map_mul, mul_assoc, mul_left_comm, h0']
        · obtain ⟨a, ha⟩ := hs₁ m hm'
          refine ⟨s₀.1 * a, ?_⟩
          rw [Submonoid.coe_mul, map_mul, map_mul, mul_assoc, ha]
    obtain ⟨s, hs⟩ := hden g.coeff.support
    let num : AddMonoidAlgebra k M :=
      ∑ m ∈ g.coeff.support.attach, AddMonoidAlgebra.single m.1 (Classical.choose (hs m.1 m.2))
    refine ⟨(num, ⟨AddMonoidAlgebra.single 0 s.1, ⟨s.1, s.2, rfl⟩⟩), ?_⟩
    change g * mapC (AddMonoidAlgebra.single 0 s.1) = mapC num
    rw [hsingle]
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    have hmul_coeff : (g * AddMonoidAlgebra.single 0 (algebraMap k S s.1)).coeff m =
        algebraMap k S s.1 * g.coeff m := by
      rw [mul_comm, AddMonoidAlgebra.coeff_single_zero_mul]
    rw [hmul_coeff, coeff_mapCoeffRingHom]
    by_cases hm : m ∈ g.coeff.support
    · have hnum_m : num.coeff m = Classical.choose (hs m hm) := by
        simp only [num]
        rw [addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp [AddMonoidAlgebra.coeff_single]
        · intro m' _ hne
          rw [AddMonoidAlgebra.coeff_single]
          exact Finsupp.single_eq_of_ne (fun heq => hne (Subtype.ext heq.symm))
        · intro hnot; exact absurd (Finset.mem_attach _ ⟨m, hm⟩) hnot
      rw [hnum_m]
      exact Classical.choose_spec (hs m hm)
    · have hgm0 : g.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
      have hnum_m : num.coeff m = 0 := by
        simp only [num]
        rw [addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun m' _ => ?_
        rw [AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne (fun heq => hm (heq ▸ m'.2))
      rw [hgm0, hnum_m, mul_zero, map_zero]
  · intro x y hxy
    have hxy' : mapC x = mapC y := hxy
    have hcoeff : ∀ m ∈ x.coeff.support ∪ y.coeff.support, ∃ t : T, t.1 * x.coeff m = t.1 * y.coeff m := by
      intro m _
      have hm : algebraMap k S (x.coeff m) = algebraMap k S (y.coeff m) := by
        have := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff hxy')) m
        simpa only [mapC, coeff_mapCoeffRingHom] using this
      exact (IsLocalization.eq_iff_exists T S).mp hm
    have hall : ∀ F : Finset M, (∀ m ∈ F, ∃ t : T, t.1 * x.coeff m = t.1 * y.coeff m) →
        ∃ t : T, ∀ m ∈ F, t.1 * x.coeff m = t.1 * y.coeff m := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨1, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      | insert m₀ F' _ ih =>
        intro hF
        obtain ⟨t₁, ht₁⟩ := ih fun m hm => hF m (Finset.mem_insert_of_mem hm)
        obtain ⟨t₀, ht₀⟩ := hF m₀ (Finset.mem_insert_self m₀ F')
        refine ⟨t₀ * t₁, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm'
        · rw [Submonoid.coe_mul, mul_assoc, mul_left_comm, ht₀, mul_left_comm, mul_assoc]
        · rw [Submonoid.coe_mul, mul_assoc, mul_assoc, ht₁ m hm']
    obtain ⟨t, ht⟩ := hall (x.coeff.support ∪ y.coeff.support) hcoeff
    refine ⟨⟨AddMonoidAlgebra.single 0 t.1, ⟨t.1, t.2, rfl⟩⟩, ?_⟩
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    change (AddMonoidAlgebra.single 0 t.1 * x).coeff m = (AddMonoidAlgebra.single 0 t.1 * y).coeff m
    rw [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_single_zero_mul]
    by_cases hm : m ∈ x.coeff.support ∪ y.coeff.support
    · exact ht m hm
    · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hm
      rw [hm.1, hm.2]

/-- Localizing `AddMonoidAlgebra k M` at `P` is isomorphic to localizing `AddMonoidAlgebra S M` at
the extended prime `P'` when `S = T⁻¹ k` and `T ∩ (P ∩ k) = ∅`. -/
lemma loc_addMonoidAlgebra_ringEquiv {k S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    (T : Submonoid k) [IsLocalization T S] {M : Type*} [AddCommMonoid M]
    (P : Ideal (AddMonoidAlgebra k M)) [hP : P.IsPrime]
    (hT : ∀ t ∈ T, AddMonoidAlgebra.single (0 : M) t ∉ P) :
    let mapC : AddMonoidAlgebra k M →+* AddMonoidAlgebra S M :=
      mapCoeffRingHom (algebraMap k S) M
    let P' : Ideal (AddMonoidAlgebra S M) := Ideal.map mapC P
    ∃ (_ : P'.IsPrime), Nonempty (Localization.AtPrime P' ≃+* Localization.AtPrime P) := by
  intro mapC P'
  let subT : Submonoid (AddMonoidAlgebra k M) :=
    Submonoid.map (@AddMonoidAlgebra.singleZeroRingHom k M _ _).toMonoidHom T
  let alg : Algebra (AddMonoidAlgebra k M) (AddMonoidAlgebra S M) := mapC.toAlgebra
  have hlocS : @IsLocalization (AddMonoidAlgebra k M) _ subT (AddMonoidAlgebra S M) _ alg :=
    isLocalization_addMonoidAlgebra T
  have hdisj : Disjoint (subT : Set (AddMonoidAlgebra k M)) (P : Set (AddMonoidAlgebra k M)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htP
    exact hT t ht htP
  have hP'_prime : P'.IsPrime := by
    let _ := alg; have _ := hlocS
    exact IsLocalization.isPrime_of_isPrime_disjoint subT (AddMonoidAlgebra S M) P hP hdisj
  have hP'_comap : Ideal.comap mapC P' = P := by
    let _ := alg; have _ := hlocS
    exact IsLocalization.under_map_of_isPrime_disjoint subT (AddMonoidAlgebra S M) hP hdisj
  refine ⟨hP'_prime, ?_⟩
  let algR : Algebra (AddMonoidAlgebra k M) (Localization.AtPrime P') :=
    ((algebraMap (AddMonoidAlgebra S M) (Localization.AtPrime P')).comp mapC).toAlgebra
  have hlocP : @IsLocalization (AddMonoidAlgebra k M) _ P.primeCompl (Localization.AtPrime P') _ algR := by
    let _ := alg; have _ := hlocS
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      have hf' : mapC f ∈ P'.primeCompl := fun h => hf (by rw [← hP'_comap]; exact h)
      exact IsLocalization.map_units (M := P'.primeCompl) (Localization.AtPrime P') ⟨mapC f, hf'⟩
    · intro z
      obtain ⟨g, t, rfl⟩ := IsLocalization.exists_mk'_eq P'.primeCompl z
      obtain ⟨a, u₁, hg⟩ := IsLocalization.exists_mk'_eq subT g
      obtain ⟨b, u₂, ht⟩ := IsLocalization.exists_mk'_eq subT t.1
      have hu₁P : u₁.1 ∈ P.primeCompl := by
        rcases u₁.2 with ⟨s₁, hs₁, hs₁eq⟩
        rw [← hs₁eq]; exact hT s₁ hs₁
      have hu₂P : u₂.1 ∈ P.primeCompl := by
        rcases u₂.2 with ⟨s₂, hs₂, hs₂eq⟩
        rw [← hs₂eq]; exact hT s₂ hs₂
      have hsg : mapC u₁.1 * g = mapC a := by
        have := IsLocalization.mk'_spec' (M := subT) (AddMonoidAlgebra S M) a u₁
        rw [hg] at this; exact this
      have hst : mapC u₂.1 * t.1 = mapC b := by
        have := IsLocalization.mk'_spec' (M := subT) (AddMonoidAlgebra S M) b u₂
        rw [ht] at this; exact this
      have hbP : b ∈ P.primeCompl := by
        intro hbP
        have h2 : mapC b ∈ P' := Ideal.mem_map_of_mem mapC hbP
        rw [← hst] at h2
        rcases hP'_prime.mem_or_mem h2 with hcs | htp
        · exact hu₂P (by rw [← hP'_comap]; exact hcs)
        · exact t.2 htp
      refine ⟨(a * u₂.1, ⟨u₁.1 * b, P.primeCompl.mul_mem hu₁P hbP⟩), ?_⟩
      change IsLocalization.mk' (Localization.AtPrime P') g t *
        algebraMap (AddMonoidAlgebra S M) (Localization.AtPrime P') (mapC (u₁.1 * b)) =
        algebraMap (AddMonoidAlgebra S M) (Localization.AtPrime P') (mapC (a * u₂.1))
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
      refine congrArg (algebraMap (AddMonoidAlgebra S M) (Localization.AtPrime P')) ?_
      rw [map_mul, map_mul]
      calc mapC u₁.1 * mapC b * g
          = mapC b * (mapC u₁.1 * g) := by rw [mul_comm (mapC u₁.1) (mapC b), mul_assoc]
        _ = mapC b * mapC a := by rw [hsg]
        _ = (mapC u₂.1 * t.1) * mapC a := by rw [hst]
        _ = mapC a * mapC u₂.1 * t.1 := by rw [mul_comm (mapC u₂.1 * t.1) (mapC a), mul_assoc]
    · intro x y hxy
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P'.primeCompl (Localization.AtPrime P')).mp hxy
      obtain ⟨b, u, htb⟩ := IsLocalization.exists_mk'_eq subT t.1
      have huP : u.1 ∈ P.primeCompl := by
        rcases u.2 with ⟨s, hs, hseq⟩
        rw [← hseq]; exact hT s hs
      have hst : mapC u.1 * t.1 = mapC b := by
        have := IsLocalization.mk'_spec' (M := subT) (AddMonoidAlgebra S M) b u
        rw [htb] at this; exact this
      have hbP : b ∈ P.primeCompl := by
        intro hbP
        have h2 : mapC b ∈ P' := Ideal.mem_map_of_mem mapC hbP
        rw [← hst] at h2
        rcases hP'_prime.mem_or_mem h2 with hcs | htp
        · exact huP (by rw [← hP'_comap]; exact hcs)
        · exact t.2 htp
      have hmul : mapC (b * x) = mapC (b * y) := by
        rw [map_mul, map_mul, ← hst, mul_assoc, mul_assoc]
        exact congrArg (mapC u.1 * ·) ht
      obtain ⟨v, hvxy⟩ := (IsLocalization.eq_iff_exists subT (AddMonoidAlgebra S M)).mp hmul
      have hvP : v.1 ∈ P.primeCompl := by
        rcases v.2 with ⟨w, hw, hweq⟩
        rw [← hweq]; exact hT w hw
      exact ⟨⟨v.1 * b, P.primeCompl.mul_mem hvP hbP⟩, by
        change (v.1 * b) * x = (v.1 * b) * y
        rw [mul_assoc, mul_assoc]; exact hvxy⟩
  exact ⟨(@IsLocalization.algEquiv (AddMonoidAlgebra k M) _ P.primeCompl
    (Localization.AtPrime P') _ algR hlocP (Localization.AtPrime P) _ _ _).toRingEquiv⟩

/-- `AddMonoidAlgebra k M₀` is Noetherian when `k` is Noetherian and `M₀` is finitely generated. -/
lemma isNoetherianRing_addMonoidAlgebra_of_fg {k : Type*} [CommRing k] [IsNoetherianRing k]
    {G : Type*} [AddCommMonoid G] {M₀ : AddSubmonoid G}
    (hfg : ∃ gens : Finset G, AddSubmonoid.closure (gens : Set G) = M₀) :
    IsNoetherianRing (AddMonoidAlgebra k M₀) := by
  obtain ⟨gens, hgens⟩ := hfg
  let s := gens.card
  let eFin : Fin s ≃ gens := gens.equivFin.symm
  let genVal : Fin s → M₀ := fun i => ⟨(eFin i).1, hgens ▸ AddSubmonoid.subset_closure (eFin i).2⟩
  let φ : MvPolynomial (Fin s) k →+* AddMonoidAlgebra k M₀ :=
    (MvPolynomial.aeval (fun i : Fin s => AddMonoidAlgebra.single (genVal i) (1 : k))).toRingHom
  have hsurj : Function.Surjective φ := by
    intro f
    refine AddMonoidAlgebra.induction_linear f ⟨0, map_zero _⟩
      (fun _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩) (fun m r => ?_)
    have hm_cl : m.1 ∈ AddSubmonoid.closure (gens : Set G) := hgens.symm ▸ m.2
    have hex_mon : ∀ (x : G) (hx : x ∈ AddSubmonoid.closure (gens : Set G)),
        ∃ q : MvPolynomial (Fin s) k, φ q = AddMonoidAlgebra.single ⟨x, hgens ▸ hx⟩ (1 : k) := by
      intro x hx
      refine AddSubmonoid.closure_induction (motive := fun x hx =>
        ∃ q : MvPolynomial (Fin s) k, φ q = AddMonoidAlgebra.single ⟨x, hgens ▸ hx⟩ (1 : k))
        ?_ ?_ ?_ hx
      · intro g₀ hg₀
        refine ⟨MvPolynomial.X (eFin.symm ⟨g₀, hg₀⟩), ?_⟩
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, genVal]
        congr 1; apply Subtype.ext
        exact congrArg (fun x : gens => x.1) (eFin.apply_symm_apply ⟨g₀, hg₀⟩)
      · exact ⟨1, by simp [φ]; rfl⟩
      · rintro x₁ x₂ hx₁ hx₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        refine ⟨q₁ * q₂, ?_⟩
        rw [map_mul, hq₁, hq₂, AddMonoidAlgebra.single_mul_single, mul_one]; rfl
    obtain ⟨q, hq⟩ := hex_mon m.1 hm_cl
    refine ⟨MvPolynomial.C r * q, ?_⟩
    rw [map_mul, hq]
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
    change AddMonoidAlgebra.single 0 r * AddMonoidAlgebra.single m 1 = AddMonoidAlgebra.single m r
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  exact isNoetherianRing_of_surjective (MvPolynomial (Fin s) k) (AddMonoidAlgebra k M₀) φ hsurj

/-- Local DVR uniformizer lifting: if `V` is a DVR with uniformizer `ϖ`, and `P'` is a prime
of `AddMonoidAlgebra V M₀` containing `single 0 ϖ`, then `(AddMonoidAlgebra V M₀)_{P'}` is
Cohen-Macaulay once the residue-field algebra `AddMonoidAlgebra (V ⧸ (ϖ)) M₀` is Cohen-Macaulay. -/
lemma isCohenMacaulayLocal_addMonoidAlgebra_dvr.{u_k}
    (hsharp_field : ∀ (K : Type u_k) [Field K] {d : ℕ} (M : AddSubmonoid (Fin d → ℤ)),
      (∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M) →
      AddSubgroup.closure (M : Set (Fin d → ℤ)) = ⊤ →
      (∀ (x : Fin d → ℤ) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M) →
      (∀ x : Fin d → ℤ, x ∈ M → -x ∈ M → x = 0) →
      IsCohenMacaulay (AddMonoidAlgebra K M))
    (V : Type u_k) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {r : ℕ}
    (M₀ : AddSubmonoid (Fin r → ℤ))
    (hfg : ∃ gens : Finset (Fin r → ℤ), AddSubmonoid.closure (gens : Set (Fin r → ℤ)) = M₀)
    (hgen : AddSubgroup.closure (M₀ : Set (Fin r → ℤ)) = ⊤)
    (hsat : ∀ (x : Fin r → ℤ) (n : ℕ), 0 < n → n • x ∈ M₀ → x ∈ M₀)
    (P' : Ideal (AddMonoidAlgebra V M₀)) [hP'_prime : P'.IsPrime]
    {ϖ : V} (hmax_V : IsLocalRing.maximalIdeal V = Ideal.span {ϖ}) (hϖ_ne : ϖ ≠ 0)
    (hx_P' : AddMonoidAlgebra.single (0 : M₀) ϖ ∈ P') :
    IsCohenMacaulayLocal (Localization.AtPrime P') := by
  have hnoethV : IsNoetherianRing (AddMonoidAlgebra V M₀) :=
    isNoetherianRing_addMonoidAlgebra_of_fg hfg
  let κ := IsLocalRing.ResidueField V
  let res : V →+* κ := IsLocalRing.residue V
  have hres_ker : ∀ v : V, res v = 0 ↔ v ∈ Ideal.span {ϖ} := fun v => by
    rw [← hmax_V, ← RingHom.mem_ker, IsLocalRing.ker_residue]
  let x : AddMonoidAlgebra V M₀ := AddMonoidAlgebra.single 0 ϖ
  have hx_reg : IsSMulRegular (AddMonoidAlgebra V M₀) x := by
    intro f₁ f₂ hf
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    have hm := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff hf)) m
    change (x * f₁).coeff m = (x * f₂).coeff m at hm
    rw [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_single_zero_mul] at hm
    exact mul_left_cancel₀ hϖ_ne hm
  have : IsNoetherianRing (Localization.AtPrime P') :=
    IsLocalization.isNoetherianRing P'.primeCompl (Localization.AtPrime P') hnoethV
  let x' : Localization.AtPrime P' := algebraMap (AddMonoidAlgebra V M₀) (Localization.AtPrime P') x
  have hx'_mem : x' ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P') :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P') P' x).mpr hx_P'
  have hx'_reg : IsSMulRegular (Localization.AtPrime P') x' := by
    have hw : RingTheory.Sequence.IsWeaklyRegular (AddMonoidAlgebra V M₀) [x] :=
      (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ x).mpr hx_reg
    have hw' := RingTheory.Sequence.IsWeaklyRegular.of_flat (S := Localization.AtPrime P') hw
    simpa [x'] using (RingTheory.Sequence.isWeaklyRegular_singleton_iff (Localization.AtPrime P') x').mp hw'
  let proj : AddMonoidAlgebra V M₀ →+* AddMonoidAlgebra κ M₀ :=
    mapCoeffRingHom res M₀
  have hproj_surj : Function.Surjective proj := by
    intro g
    refine AddMonoidAlgebra.induction_linear g ⟨0, map_zero _⟩
      (fun _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂]⟩) (fun m c => ?_)
    obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨AddMonoidAlgebra.single m v, mapCoeffRingHom_single _ _ m v⟩
  have hproj_ker : RingHom.ker proj = Ideal.span {x} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf0
      have hdiv : ∀ m : M₀, ∃ v : V, f.coeff m = ϖ * v := fun m => by
        have hm0 : res (f.coeff m) = 0 := by
          have := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff hf0)) m
          simpa only [proj, coeff_mapCoeffRingHom, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using this
        exact Ideal.mem_span_singleton.mp ((hres_ker (f.coeff m)).mp hm0)
      refine ⟨∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (Classical.choose (hdiv m)), ?_⟩
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
      change f.coeff m = (x * ∑ m' ∈ f.coeff.support, AddMonoidAlgebra.single m' (Classical.choose (hdiv m'))).coeff m
      rw [AddMonoidAlgebra.coeff_single_zero_mul, addMonoidAlgebra_coeff_sum,
        Finsupp.finsetSum_apply]
      by_cases hm : m ∈ f.coeff.support
      · rw [Finset.sum_eq_single m]
        · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          exact Classical.choose_spec (hdiv m)
        · intro m' _ hne
          rw [AddMonoidAlgebra.coeff_single]
          exact Finsupp.single_eq_of_ne hne.symm
        · intro hnot; exact absurd hm hnot
      · have hfm0 : f.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
        rw [Finset.sum_eq_zero fun m' hm' => by
          rw [AddMonoidAlgebra.coeff_single]
          exact Finsupp.single_eq_of_ne (fun h => hm (h ▸ hm')), mul_zero, hfm0]
    · rintro ⟨g, rfl⟩
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
      rw [coeff_mapCoeffRingHom, AddMonoidAlgebra.coeff_single_zero_mul]
      exact (hres_ker (ϖ * g.coeff m)).mpr (Ideal.mem_span_singleton.mpr ⟨g.coeff m, rfl⟩)
  let P'' : Ideal (AddMonoidAlgebra κ M₀) := Ideal.map proj P'
  have hP''_prime : P''.IsPrime :=
    Ideal.map_isPrime_of_surjective hproj_surj (by rw [hproj_ker, Ideal.span_singleton_le_iff_mem]; exact hx_P')
  have hP''_comap : Ideal.comap proj P'' = P' := by
    ext f
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective proj hproj_surj]
    constructor
    · rintro ⟨g, hgP', hgf⟩
      have hsub : f - g ∈ RingHom.ker proj := by rw [RingHom.mem_ker, map_sub, hgf, sub_self]
      rw [hproj_ker, Ideal.mem_span_singleton] at hsub
      rcases hsub with ⟨c, hc⟩
      have hfx : f = g + x * c := by rw [← hc]; ring
      rw [hfx]; exact P'.add_mem hgP' (P'.mul_mem_right c hx_P')
    · intro hf; exact ⟨f, hf, rfl⟩
  let eQuot : (AddMonoidAlgebra V M₀ ⧸ Ideal.span {x}) ≃+* AddMonoidAlgebra κ M₀ :=
    (Ideal.quotEquivOfEq hproj_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hproj_surj)
  let φ : AddMonoidAlgebra κ M₀ →+* Localization.AtPrime P' ⧸ Ideal.span {x'} :=
    (Ideal.Quotient.lift (Ideal.span {x})
      ((Ideal.Quotient.mk (Ideal.span {x'})).comp (algebraMap (AddMonoidAlgebra V M₀) (Localization.AtPrime P')))
      (fun r hr => by
        rcases Ideal.mem_span_singleton.mp hr with ⟨c, rfl⟩
        change Ideal.Quotient.mk (Ideal.span {x'}) (algebraMap _ (Localization.AtPrime P') (x * c)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))).comp eQuot.symm.toRingHom
  have hφ_proj : ∀ f : AddMonoidAlgebra V M₀,
      φ (proj f) = Ideal.Quotient.mk (Ideal.span {x'})
        (algebraMap (AddMonoidAlgebra V M₀) (Localization.AtPrime P') f) := fun f => by
    have he : eQuot (Ideal.Quotient.mk (Ideal.span {x}) f) = proj f := rfl
    rw [← he]
    simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      eQuot.symm_apply_apply, Ideal.Quotient.lift_mk]
  let algQ : Algebra (AddMonoidAlgebra κ M₀) (Localization.AtPrime P' ⧸ Ideal.span {x'}) :=
    { algebraMap := φ
      smul := fun r q => φ r * q
      commutes' := fun r q => mul_comm (φ r) q
      smul_def' := fun _ _ => rfl }
  have hlocQ : @IsLocalization (AddMonoidAlgebra κ M₀) _ P''.primeCompl
      (Localization.AtPrime P' ⧸ Ideal.span {x'}) _ algQ := by
    let _ := algQ
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨f, rfl⟩ := hproj_surj y
      have hfP' : f ∈ P'.primeCompl := fun h => hy (Ideal.mem_map_of_mem proj h)
      change IsUnit (φ (proj f))
      rw [hφ_proj]
      exact (IsLocalization.map_units (M := P'.primeCompl) (Localization.AtPrime P') ⟨f, hfP'⟩).map _
    · intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq P'.primeCompl w
      have hsP'' : proj s.1 ∈ P''.primeCompl := fun h =>
        s.2 ((Ideal.ext_iff.mp hP''_comap s.1).mp h)
      refine ⟨(proj f, ⟨proj s.1, hsP''⟩), ?_⟩
      change Ideal.Quotient.mk (Ideal.span {x'}) (IsLocalization.mk' (Localization.AtPrime P') f s) *
        φ (proj s.1) = φ (proj f)
      rw [hφ_proj, hφ_proj, ← map_mul]
      refine congrArg (Ideal.Quotient.mk (Ideal.span {x'})) ?_
      rw [mul_comm]
      exact IsLocalization.mk'_spec' (Localization.AtPrime P') f s
    · intro y₁ y₂ hyeq
      obtain ⟨f₁, rfl⟩ := hproj_surj y₁
      obtain ⟨f₂, rfl⟩ := hproj_surj y₂
      change φ (proj f₁) = φ (proj f₂) at hyeq
      rw [hφ_proj, hφ_proj, Ideal.Quotient.eq] at hyeq
      rcases Ideal.mem_span_singleton.mp hyeq with ⟨w, hw⟩
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P'.primeCompl w
      have hw' : algebraMap (AddMonoidAlgebra V M₀) (Localization.AtPrime P') (s.1 * (f₁ - f₂)) =
          algebraMap (AddMonoidAlgebra V M₀) (Localization.AtPrime P') (x * a) := by
        rw [map_mul, map_sub, hw, mul_left_comm, IsLocalization.mk'_spec', map_mul]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P'.primeCompl (Localization.AtPrime P')).mp hw'
      have hts : proj (t.1 * s.1) ∈ P''.primeCompl := fun h =>
        P'.primeCompl.mul_mem t.2 s.2 ((Ideal.ext_iff.mp hP''_comap (t.1 * s.1)).mp h)
      refine ⟨⟨proj (t.1 * s.1), hts⟩, ?_⟩
      change proj (t.1 * s.1) * proj f₁ = proj (t.1 * s.1) * proj f₂
      rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      have hsub : (t.1 * s.1) * f₁ - (t.1 * s.1) * f₂ = x * (t.1 * a) := by
        calc (t.1 * s.1) * f₁ - (t.1 * s.1) * f₂
            = t.1 * (s.1 * (f₁ - f₂)) := by ring
          _ = t.1 * (x * a) := ht
          _ = x * (t.1 * a) := by ring
      rw [hsub]
      change x * (t.1 * a) ∈ RingHom.ker proj
      rw [hproj_ker]
      exact Ideal.mem_span_singleton.mpr ⟨t.1 * a, rfl⟩
  have : IsLocalRing (Localization.AtPrime P' ⧸ Ideal.span {x'}) := isLocalRing_quotient_of_mem_max hx'_mem
  let e_res : Localization.AtPrime P'' ≃+* (Localization.AtPrime P' ⧸ Ideal.span {x'}) :=
    (@IsLocalization.algEquiv (AddMonoidAlgebra κ M₀) _ P''.primeCompl
      (Localization.AtPrime P'') _ _ _ (Localization.AtPrime P' ⧸ Ideal.span {x'}) _ algQ hlocQ).toRingEquiv
  have hκ_cm : IsCohenMacaulay (AddMonoidAlgebra κ M₀) :=
    isCohenMacaulay_addMonoidAlgebra_field_of_sharp hsharp_field κ M₀ hfg hgen hsat
  rw [isCohenMacaulay_iff_local] at hκ_cm
  have hquot_cm : IsCohenMacaulayLocal (Localization.AtPrime P' ⧸ Ideal.span {x'}) :=
    isCohenMacaulayLocal_of_ringEquiv e_res (hκ_cm.2 P'')
  exact isCohenMacaulayLocal_of_quotient_regular hx'_mem hx'_reg hquot_cm

/-- Lifting Cohen-Macaulayness of `AddMonoidAlgebra K M₀` from fields `K` to any Dedekind domain `k`. -/
lemma isCohenMacaulay_addMonoidAlgebra_dedekind.{u_k}
    (hsharp_field : ∀ (K : Type u_k) [Field K] {d : ℕ} (M : AddSubmonoid (Fin d → ℤ)),
      (∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M) →
      AddSubgroup.closure (M : Set (Fin d → ℤ)) = ⊤ →
      (∀ (x : Fin d → ℤ) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M) →
      (∀ x : Fin d → ℤ, x ∈ M → -x ∈ M → x = 0) →
      IsCohenMacaulay (AddMonoidAlgebra K M))
    (k : Type u_k) [CommRing k] [IsDedekindDomain k] {r : ℕ} (M₀ : AddSubmonoid (Fin r → ℤ))
    (hfg : ∃ gens : Finset (Fin r → ℤ), AddSubmonoid.closure (gens : Set (Fin r → ℤ)) = M₀)
    (hgen : AddSubgroup.closure (M₀ : Set (Fin r → ℤ)) = ⊤)
    (hsat : ∀ (x : Fin r → ℤ) (n : ℕ), 0 < n → n • x ∈ M₀ → x ∈ M₀) :
    IsCohenMacaulay (AddMonoidAlgebra k M₀) := by
  have hnoeth : IsNoetherianRing (AddMonoidAlgebra k M₀) :=
    isNoetherianRing_addMonoidAlgebra_of_fg hfg
  rw [isCohenMacaulay_iff_local]
  refine ⟨hnoeth, fun P hP => ?_⟩
  let 𝔭 : Ideal k := Ideal.comap (@AddMonoidAlgebra.singleZeroRingHom k M₀ _ _) P
  have h𝔭_prime : 𝔭.IsPrime := Ideal.comap_isPrime _ P
  by_cases h𝔭_bot : 𝔭 = ⊥
  · -- Case 1: `P` contracts to `(0)` in `k` — localize `k` to `FractionRing k`.
    let K := FractionRing k
    have hT : ∀ t ∈ nonZeroDivisors k, AddMonoidAlgebra.single (0 : M₀) t ∉ P := by
      intro t ht htP
      have ht𝔭 : t ∈ 𝔭 := htP
      rw [h𝔭_bot, Ideal.mem_bot] at ht𝔭
      exact mem_nonZeroDivisors_iff_ne_zero.mp ht ht𝔭
    obtain ⟨hP'_prime, ⟨e⟩⟩ := loc_addMonoidAlgebra_ringEquiv (S := K) (nonZeroDivisors k) P hT
    have hK_cm : IsCohenMacaulay (AddMonoidAlgebra K M₀) :=
      isCohenMacaulay_addMonoidAlgebra_field_of_sharp hsharp_field K M₀ hfg hgen hsat
    rw [isCohenMacaulay_iff_local] at hK_cm
    exact isCohenMacaulayLocal_of_ringEquiv e (hK_cm.2 _)
  · -- Case 2: `𝔭 ≠ ⊥` — localize `k` at `𝔭` to get a DVR `V`, then mod out by uniformizer `ϖ`.
    let V := Localization.AtPrime 𝔭
    have hDVR : IsDiscreteValuationRing V :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k h𝔭_bot V
    have hT : ∀ t ∈ 𝔭.primeCompl, AddMonoidAlgebra.single (0 : M₀) t ∉ P := fun t ht htP => ht htP
    obtain ⟨hP'_prime, ⟨eloc⟩⟩ := loc_addMonoidAlgebra_ringEquiv (S := V) 𝔭.primeCompl P hT
    let mapC : AddMonoidAlgebra k M₀ →+* AddMonoidAlgebra V M₀ :=
      mapCoeffRingHom (algebraMap k V) M₀
    let P' : Ideal (AddMonoidAlgebra V M₀) := Ideal.map mapC P
    have : P'.IsPrime := hP'_prime
    obtain ⟨ϖ, hmax_V_sub⟩ := (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal V)).principal
    have hmax_V : IsLocalRing.maximalIdeal V = Ideal.span {ϖ} := hmax_V_sub
    have hϖ_ne : ϖ ≠ 0 := by
      intro h0
      have hbot : IsLocalRing.maximalIdeal V = ⊥ := by
        rw [hmax_V, h0, Ideal.span_singleton_eq_bot]
      exact IsDiscreteValuationRing.not_a_field V hbot
    have hx_P' : AddMonoidAlgebra.single (0 : M₀) ϖ ∈ P' := by
      have hϖ_m : ϖ ∈ IsLocalRing.maximalIdeal V := by rw [hmax_V]; exact Ideal.subset_span rfl
      obtain ⟨a, s, hϖ_eq⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl ϖ
      have ha𝔭 : a ∈ 𝔭 := by
        have h1 : algebraMap k V a = algebraMap k V s.1 * ϖ := by
          rw [← hϖ_eq]; exact (IsLocalization.mk'_spec' V a s).symm
        have h2 : algebraMap k V a ∈ IsLocalRing.maximalIdeal V :=
          h1 ▸ (IsLocalRing.maximalIdeal V).mul_mem_left _ hϖ_m
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff V 𝔭 a).mp h2
      have hmul : AddMonoidAlgebra.single (0 : M₀) (algebraMap k V s.1) *
          AddMonoidAlgebra.single (0 : M₀) ϖ = mapC (AddMonoidAlgebra.single 0 a) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add]
        have h1 : algebraMap k V s.1 * ϖ = algebraMap k V a := by
          rw [← hϖ_eq]; exact IsLocalization.mk'_spec' V a s
        rw [h1, mapCoeffRingHom_single]
      have hu : IsUnit (AddMonoidAlgebra.single (0 : M₀) (algebraMap k V s.1)) :=
        (IsLocalization.map_units V s).map (@AddMonoidAlgebra.singleZeroRingHom V M₀ _ _)
      have hmem : AddMonoidAlgebra.single (0 : M₀) (algebraMap k V s.1) *
          AddMonoidAlgebra.single (0 : M₀) ϖ ∈ P' := by
        rw [hmul]; exact Ideal.mem_map_of_mem mapC ha𝔭
      exact (Ideal.unit_mul_mem_iff_mem P' hu).mp hmem
    have hS_cm : IsCohenMacaulayLocal (Localization.AtPrime P') :=
      isCohenMacaulayLocal_addMonoidAlgebra_dvr hsharp_field V M₀ hfg hgen hsat P' hmax_V hϖ_ne hx_P'
    exact isCohenMacaulayLocal_of_ringEquiv eloc hS_cm

/-! ## Section 4: Torsion Splitting for Arbitrary Fine Saturated Monoids `M ⊆ G` -/

/-- Full reduction of Hochster's theorem to the sharp torsion-free field case. -/
theorem main_of_sharp_field.{u_k, u_g}
    (hsharp_field : ∀ (K : Type u_k) [Field K] {d : ℕ} (M : AddSubmonoid (Fin d → ℤ)),
      (∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M) →
      AddSubgroup.closure (M : Set (Fin d → ℤ)) = ⊤ →
      (∀ (x : Fin d → ℤ) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M) →
      (∀ x : Fin d → ℤ, x ∈ M → -x ∈ M → x = 0) →
      IsCohenMacaulay (AddMonoidAlgebra K M))
    (k : Type u_k) [CommRing k] [IsDedekindDomain k]
    (G : Type u_g) [CommGroup G] (M : Submonoid G)
    (hfg : ∃ generators : Finset G, Submonoid.closure (generators : Set G) = M)
    (hgen : Subgroup.closure (M : Set G) = ⊤)
    (hsat : ∀ (x : G) (n : ℕ), 0 < n → x ^ n ∈ M → x ∈ M) :
    IsCohenMacaulay (MonoidAlgebra k M) := by
  obtain ⟨gens, hgens⟩ := hfg
  have hG_fg : Group.FG G := by
    refine ⟨⟨gens, ?_⟩⟩
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    have hx' : x ∈ Submonoid.closure (gens : Set G) := hgens.symm ▸ hx
    exact Submonoid.closure_induction (fun g hg => Subgroup.subset_closure hg)
      (Subgroup.one_mem _) (fun _ _ _ _ ha hb => Subgroup.mul_mem _ ha hb) hx'
  obtain ⟨ι, j, _, _, p, hp_prime, e_exp, ⟨eG⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  let r := Fintype.card j
  let t := Fintype.card ι
  let e_j : j ≃ Fin r := Fintype.equivFin j
  let e_ι : ι ≃ Fin t := Fintype.equivFin ι
  let n : Fin t → ℕ := fun i => p (e_ι.symm i) ^ e_exp (e_ι.symm i)
  have hn_pos : ∀ i : Fin t, 1 ≤ n i := fun i =>
    Nat.one_le_pow _ _ (hp_prime (e_ι.symm i)).pos
  let eFree : (j → Multiplicative ℤ) ≃* Multiplicative (Fin r → ℤ) :=
    { toFun := fun f => Multiplicative.ofAdd (fun a => Multiplicative.toAdd (f (e_j.symm a)))
      invFun := fun v a => Multiplicative.ofAdd ((Multiplicative.toAdd v) (e_j a))
      left_inv := fun f => by ext a; simp
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective; ext a; simp
      map_mul' := fun f g => by
        apply Multiplicative.toAdd.injective; ext a; simp }
  let F_tor : ι → Type := fun i => Multiplicative (ZMod (p i ^ e_exp i))
  let eTor : ((i : ι) → F_tor i) ≃* ((i : Fin t) → Multiplicative (ZMod (n i))) :=
    { toFun := fun f a => f (e_ι.symm a)
      invFun := fun g i => (e_ι.symm_apply_apply i) ▸ (g (e_ι i))
      left_inv := fun f => by
        ext i
        have hrec : ∀ (j : ι) (h : j = i), h ▸ f j = f i := by rintro _ rfl; rfl
        exact hrec (e_ι.symm (e_ι i)) (e_ι.symm_apply_apply i)
      right_inv := fun g => by
        ext a
        have hrec : ∀ (b : Fin t) (hb : b = a) (h : e_ι.symm b = e_ι.symm a),
            (h ▸ g b : F_tor (e_ι.symm a)) = g a := by rintro _ rfl _; rfl
        exact hrec (e_ι (e_ι.symm a)) (e_ι.apply_symm_apply a) (e_ι.symm_apply_apply (e_ι.symm a))
      map_mul' := fun f g => by ext a; rfl }
  let eG' : G ≃* Multiplicative (Fin r → ℤ) × ((i : Fin t) → Multiplicative (ZMod (n i))) :=
    eG.trans (MulEquiv.prodCongr eFree eTor)
  let M' : Submonoid (Multiplicative (Fin r → ℤ) × ((i : Fin t) → Multiplicative (ZMod (n i)))) :=
    M.map eG'.toMonoidHom
  have hM'_sat : ∀ (x : Multiplicative (Fin r → ℤ) × ((i : Fin t) → Multiplicative (ZMod (n i))))
      (m : ℕ), 0 < m → x ^ m ∈ M' → x ∈ M' := by
    rintro x m hm ⟨y, hyM, hyx⟩
    have hpow : eG'.symm x ^ m ∈ M := by
      have : eG'.symm x ^ m = y := by
        rw [← map_pow, ← hyx, MulEquiv.coe_toMonoidHom, eG'.symm_apply_apply]
      rwa [this]
    exact ⟨eG'.symm x, hsat _ m hm hpow, eG'.apply_symm_apply x⟩
  -- Every torsion element `(1, z)` lies in `M'` by saturation!
  let N_tor : ℕ := ∏ i : Fin t, n i
  have hN_pos : 0 < N_tor := Finset.prod_pos fun i _ => hn_pos i
  have htor_mem : ∀ z : (i : Fin t) → Multiplicative (ZMod (n i)), (1, z) ∈ M' := by
    intro z
    refine hM'_sat (1, z) N_tor hN_pos ?_
    have hzN : z ^ N_tor = 1 := by
      ext i
      change (z i) ^ N_tor = 1
      have hdvd : n i ∣ N_tor := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, pow_mul]
      have hni : (z i) ^ (n i) = 1 := by
        apply Multiplicative.toAdd.injective
        change n i • Multiplicative.toAdd (z i) = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [hni, one_pow]
    have h1 : ((1 : Multiplicative (Fin r → ℤ)), z) ^ N_tor = 1 := by
      rw [Prod.pow_def, one_pow, hzN]; rfl
    rw [h1]; exact M'.one_mem
  -- Project `M'` onto `Fin r → ℤ`!
  let M₀ : AddSubmonoid (Fin r → ℤ) :=
    { carrier := { v | (Multiplicative.ofAdd v, 1) ∈ M' }
      add_mem' := fun {a b} ha hb => by
        have := M'.mul_mem ha hb
        simpa [Prod.mul_def] using this
      zero_mem' := M'.one_mem }
  have hM'_iff : ∀ (v : Multiplicative (Fin r → ℤ)) (z : (i : Fin t) → Multiplicative (ZMod (n i))),
      (v, z) ∈ M' ↔ Multiplicative.toAdd v ∈ M₀ := by
    intro v z
    constructor
    · intro hvz
      have h1 : (v, 1) = (v, z) * (1, z⁻¹) := by rw [Prod.mul_def, mul_one, mul_inv_cancel]
      change (v, 1) ∈ M'
      rw [h1]
      exact M'.mul_mem hvz (htor_mem z⁻¹)
    · intro hv
      have h1 : (v, z) = (v, 1) * (1, z) := by rw [Prod.mul_def, mul_one, one_mul]
      rw [h1]
      exact M'.mul_mem hv (htor_mem z)
  have hM₀_fg : ∃ gens₀ : Finset (Fin r → ℤ), AddSubmonoid.closure (gens₀ : Set (Fin r → ℤ)) = M₀ := by
    refine ⟨gens.image (fun g => Multiplicative.toAdd (eG' g).1), ?_⟩
    apply le_antisymm
    · rw [AddSubmonoid.closure_le]
      intro v hv
      rw [Finset.mem_coe, Finset.mem_image] at hv
      rcases hv with ⟨g, hg, rfl⟩
      have hgM' : eG' g ∈ M' := ⟨g, hgens ▸ Submonoid.subset_closure hg, rfl⟩
      exact (hM'_iff (eG' g).1 (eG' g).2).mp hgM'
    · intro v hv
      rcases hv with ⟨g, hgM, hge⟩
      have hgcl : g ∈ Submonoid.closure (gens : Set G) := hgens.symm ▸ hgM
      have hpr : ∀ x ∈ Submonoid.closure (gens : Set G),
          Multiplicative.toAdd (eG' x).1 ∈
            AddSubmonoid.closure ((gens.image fun g => Multiplicative.toAdd (eG' g).1 : Finset _) : Set _) := by
        intro x hx
        refine Submonoid.closure_induction ?_ ?_ ?_ hx
        · intro a ha
          exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
        · simp
        · intro a b _ _ ha hb
          simpa [map_mul] using AddSubmonoid.add_mem _ ha hb
      have hv_eq : v = Multiplicative.toAdd (eG' g).1 := by
        have := congrArg (fun p => Multiplicative.toAdd p.1) hge
        simpa using this.symm
      rw [hv_eq]
      exact hpr g hgcl
  have hM₀_gen : AddSubgroup.closure (M₀ : Set (Fin r → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hg : eG'.symm (Multiplicative.ofAdd v, 1) ∈ Subgroup.closure (M : Set G) := hgen.symm ▸ trivial
    have hpr : ∀ x ∈ Subgroup.closure (M : Set G),
        Multiplicative.toAdd (eG' x).1 ∈ AddSubgroup.closure (M₀ : Set (Fin r → ℤ)) := by
      intro x hx
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
      · intro a ha
        exact AddSubgroup.subset_closure ((hM'_iff (eG' a).1 (eG' a).2).mp ⟨a, ha, rfl⟩)
      · rw [map_one]; exact AddSubgroup.zero_mem _
      · intro a b _ _ ha hb; simpa [map_mul] using AddSubgroup.add_mem _ ha hb
      · intro a _ ha; simpa [map_inv] using AddSubgroup.neg_mem _ ha
    simpa [eG'.apply_symm_apply] using hpr _ hg
  have hM₀_sat : ∀ (v : Fin r → ℤ) (m : ℕ), 0 < m → m • v ∈ M₀ → v ∈ M₀ := by
    intro v m hm hmv
    have hpow : (Multiplicative.ofAdd v, (1 : (i : Fin t) → Multiplicative (ZMod (n i)))) ^ m ∈ M' := by
      rw [Prod.pow_def, one_pow]
      exact hmv
    exact hM'_sat _ m hm hpow
  -- Isomorphism `M ≃* ((i : Fin t) → Multiplicative (ZMod (n i))) × Multiplicative M₀`!
  let monEquiv : M ≃* ((i : Fin t) → Multiplicative (ZMod (n i))) × Multiplicative M₀ :=
    { toFun := fun x => ((eG' x.1).2, Multiplicative.ofAdd
        ⟨Multiplicative.toAdd (eG' x.1).1, (hM'_iff _ _).mp ⟨x.1, x.2, rfl⟩⟩)
      invFun := fun p => ⟨eG'.symm (Multiplicative.ofAdd (Multiplicative.toAdd p.2).1, p.1), by
        have hmem : (Multiplicative.ofAdd (Multiplicative.toAdd p.2).1, p.1) ∈ M' :=
          (hM'_iff _ _).mpr (Multiplicative.toAdd p.2).2
        rcases hmem with ⟨y, hyM, hy⟩
        have : eG'.symm (Multiplicative.ofAdd (Multiplicative.toAdd p.2).1, p.1) = y := by
          rw [← hy, MulEquiv.coe_toMonoidHom, eG'.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun ⟨z, v⟩ => by
        apply Prod.ext
        · simp [eG'.apply_symm_apply]
        · apply Multiplicative.toAdd.injective; apply Subtype.ext; simp [eG'.apply_symm_apply]
      map_mul' := fun x y => by
        apply Prod.ext
        · simp [map_mul]
        · apply Multiplicative.toAdd.injective; apply Subtype.ext; simp [map_mul] }
  have hM₀_cm : IsCohenMacaulay (AddMonoidAlgebra k M₀) :=
    isCohenMacaulay_addMonoidAlgebra_dedekind hsharp_field k M₀ hM₀_fg hM₀_gen hM₀_sat
  let e_add_mul : AddMonoidAlgebra k M₀ ≃+* MonoidAlgebra k (Multiplicative M₀) :=
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℕ k M₀).toRingEquiv
  have hM₀_mul_cm : IsCohenMacaulay (MonoidAlgebra k (Multiplicative M₀)) :=
    isCohenMacaulay_of_ringEquiv e_add_mul hM₀_cm
  let e_tot : MonoidAlgebra (MonoidAlgebra k (Multiplicative M₀))
      ((i : Fin t) → Multiplicative (ZMod (n i))) ≃+* MonoidAlgebra k M :=
    MonoidAlgebra.curryRingEquiv.symm.trans (MonoidAlgebra.domCongr ℕ k monEquiv.symm).toRingEquiv
  exact isCohenMacaulay_of_ringEquiv e_tot (isCohenMacaulay_monoidAlgebra_pi_zmod hM₀_mul_cm t n hn_pos)

end MO167385

end Reductions

section GradedCech

open scoped BigOperators Classical Pointwise
open Ideal RingTheory.Sequence

namespace MO167385

/-! ## Section 1: Elementary `ℕ`-Grading on `AddMonoidAlgebra K M` -/

section Grading

variable {K : Type*} [Field K] {M : Type*} [AddCommMonoid M]

/-- The degree-`n` homogeneous component of `f : AddMonoidAlgebra K M` under `mdeg : M →+ ℕ`. -/
noncomputable def homPart (mdeg : M →+ ℕ) (n : ℕ) (f : AddMonoidAlgebra K M) :
    AddMonoidAlgebra K M :=
  ∑ m ∈ f.coeff.support.filter (fun m => mdeg m = n), AddMonoidAlgebra.single m (f.coeff m)

lemma coeff_homPart (mdeg : M →+ ℕ) (n : ℕ) (f : AddMonoidAlgebra K M) (m : M) :
    (homPart mdeg n f).coeff m = if mdeg m = n then f.coeff m else 0 := by
  simp only [homPart, addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ f.coeff.support.filter (fun m => mdeg m = n)
  · rw [Finset.sum_eq_single m]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact (if_pos (Finset.mem_filter.mp hm).2).symm
    · intro m' _ hne
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hm hnot
  · rw [Finset.sum_eq_zero fun m' hm' => by
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (fun h => hm (h ▸ hm'))]
    split_ifs with hdeg
    · symm
      rw [Finset.mem_filter, not_and] at hm
      exact Finsupp.notMem_support_iff.mp (fun hsupp => hm hsupp hdeg)
    · rfl

lemma homPart_zero (mdeg : M →+ ℕ) (n : ℕ) :
    homPart mdeg n (0 : AddMonoidAlgebra K M) = 0 := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  simp [coeff_homPart]

lemma homPart_add (mdeg : M →+ ℕ) (n : ℕ) (f g : AddMonoidAlgebra K M) :
    homPart mdeg n (f + g) = homPart mdeg n f + homPart mdeg n g := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_homPart]
  split_ifs <;> simp

lemma homPart_sub (mdeg : M →+ ℕ) (n : ℕ) (f g : AddMonoidAlgebra K M) :
    homPart mdeg n (f - g) = homPart mdeg n f - homPart mdeg n g := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_homPart]
  split_ifs <;> simp

lemma homPart_neg (mdeg : M →+ ℕ) (n : ℕ) (f : AddMonoidAlgebra K M) :
    homPart mdeg n (-f) = -homPart mdeg n f := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_homPart]
  split_ifs <;> simp

lemma homPart_smul (mdeg : M →+ ℕ) (n : ℕ) (c : K) (f : AddMonoidAlgebra K M) :
    homPart mdeg n (c • f) = c • homPart mdeg n f := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_homPart]
  split_ifs <;> simp

lemma homPart_sum {ι : Type*} (mdeg : M →+ ℕ) (n : ℕ) (s : Finset ι)
    (f : ι → AddMonoidAlgebra K M) :
    homPart mdeg n (∑ i ∈ s, f i) = ∑ i ∈ s, homPart mdeg n (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [homPart_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, homPart_add, ih]

lemma homPart_single (mdeg : M →+ ℕ) (n : ℕ) (m : M) (r : K) :
    homPart mdeg n (AddMonoidAlgebra.single m r) =
      if mdeg m = n then AddMonoidAlgebra.single m r else 0 := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m'
  rw [coeff_homPart]
  by_cases h : m' = m
  · subst h
    split_ifs <;> simp [AddMonoidAlgebra.coeff_single]
  · split_ifs <;> simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h]

lemma sum_homPart_eq (mdeg : M →+ ℕ) (f : AddMonoidAlgebra K M) :
    ∑ n ∈ f.coeff.support.image mdeg, homPart mdeg n f = f := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  rw [addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
  by_cases hm : m ∈ f.coeff.support
  · rw [Finset.sum_eq_single (mdeg m)]
    · simp [coeff_homPart]
    · intro n _ hne; simp [coeff_homPart, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_image_of_mem mdeg hm) hnot
  · have hfm0 : f.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [Finset.sum_eq_zero fun n _ => by simp [coeff_homPart, hfm0], hfm0]

/-- `f : AddMonoidAlgebra K M` is homogeneous of degree `n` under `mdeg`. -/
def IsHomog (mdeg : M →+ ℕ) (n : ℕ) (f : AddMonoidAlgebra K M) : Prop :=
  ∀ m : M, f.coeff m ≠ 0 → mdeg m = n

lemma isHomog_iff_homPart_eq (mdeg : M →+ ℕ) (n : ℕ) (f : AddMonoidAlgebra K M) :
    IsHomog mdeg n f ↔ homPart mdeg n f = f := by
  constructor
  · intro hf
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    rw [coeff_homPart]
    split_ifs with hdeg
    · rfl
    · symm; by_contra hne; exact hdeg (hf m hne)
  · intro heq m hm
    rw [← heq, coeff_homPart] at hm
    by_contra hdeg
    exact hm (if_neg hdeg)

lemma isHomog_homPart (mdeg : M →+ ℕ) (n : ℕ) (f : AddMonoidAlgebra K M) :
    IsHomog mdeg n (homPart mdeg n f) := by
  intro m hm
  rw [coeff_homPart] at hm
  by_contra hdeg
  exact hm (if_neg hdeg)

lemma homPart_of_isHomog_ne (mdeg : M →+ ℕ) {n k : ℕ} {f : AddMonoidAlgebra K M}
    (hf : IsHomog mdeg n f) (hne : k ≠ n) :
    homPart mdeg k f = 0 := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  rw [coeff_homPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  split_ifs with hdeg
  · by_contra hm
    exact hne (hdeg.symm.trans (hf m hm))
  · rfl

lemma isHomog_zero (mdeg : M →+ ℕ) (n : ℕ) : IsHomog mdeg n (0 : AddMonoidAlgebra K M) :=
  fun _ h => absurd (by simp) h

lemma isHomog_add (mdeg : M →+ ℕ) {n : ℕ} {f g : AddMonoidAlgebra K M}
    (hf : IsHomog mdeg n f) (hg : IsHomog mdeg n g) : IsHomog mdeg n (f + g) := by
  rw [isHomog_iff_homPart_eq] at hf hg ⊢
  rw [homPart_add, hf, hg]

lemma isHomog_sub (mdeg : M →+ ℕ) {n : ℕ} {f g : AddMonoidAlgebra K M}
    (hf : IsHomog mdeg n f) (hg : IsHomog mdeg n g) : IsHomog mdeg n (f - g) := by
  rw [isHomog_iff_homPart_eq] at hf hg ⊢
  rw [homPart_sub, hf, hg]

lemma isHomog_smul (mdeg : M →+ ℕ) {n : ℕ} (c : K) {f : AddMonoidAlgebra K M}
    (hf : IsHomog mdeg n f) : IsHomog mdeg n (c • f) := by
  rw [isHomog_iff_homPart_eq] at hf ⊢
  rw [homPart_smul, hf]

lemma isHomog_single (mdeg : M →+ ℕ) (m : M) (r : K) :
    IsHomog mdeg (mdeg m) (AddMonoidAlgebra.single m r) := by
  rw [isHomog_iff_homPart_eq, homPart_single, if_pos rfl]

lemma isHomog_mul (mdeg : M →+ ℕ) {a b : ℕ} {f g : AddMonoidAlgebra K M}
    (hf : IsHomog mdeg a f) (hg : IsHomog mdeg b g) :
    IsHomog mdeg (a + b) (f * g) := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_mul] at hm
  by_contra hdeg
  apply hm
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ => ?_
  split_ifs with hadd
  · exfalso
    apply hdeg
    rw [← hadd, map_add, hf m₁ (Finsupp.mem_support_iff.mp hm₁), hg m₂ (Finsupp.mem_support_iff.mp hm₂)]
  · rfl

lemma isHomog_one (mdeg : M →+ ℕ) : IsHomog mdeg 0 (1 : AddMonoidAlgebra K M) := by
  change IsHomog mdeg 0 (AddMonoidAlgebra.single 0 1)
  simpa [map_zero] using isHomog_single (K := K) mdeg 0 1

lemma isHomog_pow (mdeg : M →+ ℕ) {a : ℕ} {f : AddMonoidAlgebra K M}
    (hf : IsHomog mdeg a f) : ∀ k : ℕ, IsHomog mdeg (k * a) (f ^ k) := by
  intro k
  induction k with
  | zero => simpa using isHomog_one (K := K) mdeg
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isHomog_mul mdeg ih hf

lemma isHomog_sum {ι : Type*} (mdeg : M →+ ℕ) {n : ℕ} (s : Finset ι)
    (f : ι → AddMonoidAlgebra K M) (hf : ∀ i ∈ s, IsHomog mdeg n (f i)) :
    IsHomog mdeg n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero (K := K) mdeg n
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomog_add mdeg (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma homPart_mul_homog (mdeg : M →+ ℕ) {d : ℕ} {g : AddMonoidAlgebra K M}
    (hg : IsHomog mdeg d g) (n : ℕ) (f : AddMonoidAlgebra K M) :
    homPart mdeg n (f * g) = if d ≤ n then homPart mdeg (n - d) f * g else 0 := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  rw [coeff_homPart]
  split_ifs with hdeg hle hle
  · rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    have hsub : (homPart mdeg (n - d) f).coeff.support ⊆ f.coeff.support := by
      intro m₁ hm₁
      rw [Finsupp.mem_support_iff, coeff_homPart] at hm₁
      rw [Finsupp.mem_support_iff]
      split_ifs at hm₁ with h
      · exact hm₁
      · exact absurd rfl hm₁
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      rw [coeff_homPart]
      by_cases h1 : mdeg m₁ = n - d
      · rw [if_pos h1]
      · exfalso
        rw [Finsupp.mem_support_iff, coeff_homPart, if_neg h1] at hm₁
        exact hm₁ rfl
    · intro m₁ hm₁ hnot
      rw [Finsupp.notMem_support_iff, coeff_homPart] at hnot
      have h1 : mdeg m₁ ≠ n - d := by
        intro h1; rw [if_pos h1] at hnot; exact Finsupp.mem_support_iff.mp hm₁ hnot
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      split_ifs with hadd
      · exfalso
        have h2 : mdeg m₂ = d := hg m₂ (Finsupp.mem_support_iff.mp hm₂)
        have hsum : mdeg m₁ + d = n := by rw [← h2, ← map_add, hadd, hdeg]
        omega
      · rfl
  · rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ hm₂ => ?_
    split_ifs with hadd
    · exfalso
      have h2 : mdeg m₂ = d := hg m₂ (Finsupp.mem_support_iff.mp hm₂)
      have hsum : mdeg m₁ + d = n := by rw [← h2, ← map_add, hadd, hdeg]
      omega
    · rfl
  · symm
    have hh : IsHomog mdeg n (homPart mdeg (n - d) f * g) := by
      have := isHomog_mul mdeg (isHomog_homPart mdeg (n - d) f) hg
      rwa [Nat.sub_add_cancel hle] at this
    by_contra hm0
    exact hdeg (hh m hm0)
  · simp

/-- Highest-degree component of a product is the product of the highest-degree components. -/
lemma homPart_top_mul (mdeg : M →+ ℕ) {f g : AddMonoidAlgebra K M} {df dg : ℕ}
    (hf : ∀ m, f.coeff m ≠ 0 → mdeg m ≤ df)
    (hg : ∀ m, g.coeff m ≠ 0 → mdeg m ≤ dg) :
    homPart mdeg (df + dg) (f * g) = homPart mdeg df f * homPart mdeg dg g := by
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
  rw [coeff_homPart]
  by_cases hdeg : mdeg m = df + dg
  · rw [if_pos hdeg, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    have hsub1 : (homPart mdeg df f).coeff.support ⊆ f.coeff.support := fun m₁ hm₁ => by
      rw [Finsupp.mem_support_iff, coeff_homPart] at hm₁
      rw [Finsupp.mem_support_iff]
      split_ifs at hm₁; exact hm₁; exact absurd rfl hm₁
    have hsub2 : (homPart mdeg dg g).coeff.support ⊆ g.coeff.support := fun m₂ hm₂ => by
      rw [Finsupp.mem_support_iff, coeff_homPart] at hm₂
      rw [Finsupp.mem_support_iff]
      split_ifs at hm₂; exact hm₂; exact absurd rfl hm₂
    rw [← Finset.sum_subset hsub1]
    · refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
      rw [← Finset.sum_subset hsub2]
      · refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
        split_ifs with hadd
        · have h1le : mdeg m₁ ≤ df := hf m₁ (Finsupp.mem_support_iff.mp (hsub1 hm₁))
          have h2le : mdeg m₂ ≤ dg := hg m₂ (Finsupp.mem_support_iff.mp (hsub2 hm₂))
          have hsum : mdeg m₁ + mdeg m₂ = df + dg := by rw [← map_add, hadd, hdeg]
          have h1 : mdeg m₁ = df := by omega
          have h2 : mdeg m₂ = dg := by omega
          rw [coeff_homPart, coeff_homPart, if_pos h1, if_pos h2]
        · rfl
      · intro m₂ hm₂ hnot2
        rw [Finsupp.notMem_support_iff, coeff_homPart] at hnot2
        split_ifs with hadd
        · have h1le : mdeg m₁ ≤ df := hf m₁ (Finsupp.mem_support_iff.mp (hsub1 hm₁))
          have h2le : mdeg m₂ ≤ dg := hg m₂ (Finsupp.mem_support_iff.mp hm₂)
          have hsum : mdeg m₁ + mdeg m₂ = df + dg := by rw [← map_add, hadd, hdeg]
          have h2 : mdeg m₂ = dg := by omega
          rw [if_pos h2] at hnot2
          exact absurd hnot2 (Finsupp.mem_support_iff.mp hm₂)
        · rfl
    · intro m₁ hm₁ hnot1
      rw [Finsupp.notMem_support_iff, coeff_homPart] at hnot1
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      split_ifs with hadd
      · have h1le : mdeg m₁ ≤ df := hf m₁ (Finsupp.mem_support_iff.mp hm₁)
        have h2le : mdeg m₂ ≤ dg := hg m₂ (Finsupp.mem_support_iff.mp hm₂)
        have hsum : mdeg m₁ + mdeg m₂ = df + dg := by rw [← map_add, hadd, hdeg]
        have h1 : mdeg m₁ = df := by omega
        rw [if_pos h1] at hnot1
        exact absurd hnot1 (Finsupp.mem_support_iff.mp hm₁)
      · rfl
  · rw [if_neg hdeg]
    symm
    have hh : IsHomog mdeg (df + dg) (homPart mdeg df f * homPart mdeg dg g) :=
      isHomog_mul mdeg (isHomog_homPart mdeg df f) (isHomog_homPart mdeg dg g)
    by_contra hm0
    exact hdeg (hh m hm0)

/-- An ideal is homogeneous under `mdeg` if it contains all homogeneous components of its elements. -/
def IsHomogIdeal (mdeg : M →+ ℕ) (I : Ideal (AddMonoidAlgebra K M)) : Prop :=
  ∀ f ∈ I, ∀ n : ℕ, homPart mdeg n f ∈ I

/-- An ideal generated by homogeneous elements is homogeneous. -/
lemma isHomogIdeal_span_homog (mdeg : M →+ ℕ) (S : Set (AddMonoidAlgebra K M))
    (hS : ∀ g ∈ S, ∃ d : ℕ, IsHomog mdeg d g) :
    IsHomogIdeal mdeg (Ideal.span S) := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => ∀ n : ℕ, homPart mdeg n f ∈ Ideal.span S)
    ?_ ?_ ?_ ?_ hf
  · intro g hg n
    obtain ⟨d, hgd⟩ := hS g hg
    by_cases hnd : n = d
    · subst hnd; rw [(isHomog_iff_homPart_eq mdeg n g).mp hgd]; exact Ideal.subset_span hg
    · rw [homPart_of_isHomog_ne mdeg hgd hnd]; exact Ideal.zero_mem _
  · intro n; rw [homPart_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy n; rw [homPart_add]; exact Ideal.add_mem _ (hx n) (hy n)
  · intro a x _ hx n
    have hmul : a * x = ∑ k ∈ x.coeff.support.image mdeg, a * homPart mdeg k x := by
      conv_lhs => rw [← sum_homPart_eq mdeg x]
      rw [Finset.mul_sum]
    change homPart mdeg n (a * x) ∈ Ideal.span S
    rw [hmul, homPart_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [homPart_mul_homog mdeg (isHomog_homPart mdeg k x)]
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx k)
    · exact Ideal.zero_mem _

/-- Every associated prime of `R ⧸ I` for a homogeneous ideal `I` is homogeneous. -/
lemma isHomogIdeal_of_mem_associatedPrimes_quot (mdeg : M →+ ℕ)
    [IsNoetherianRing (AddMonoidAlgebra K M)]
    {I : Ideal (AddMonoidAlgebra K M)} (hI : IsHomogIdeal mdeg I)
    {P : Ideal (AddMonoidAlgebra K M)}
    (hP : P ∈ associatedPrimes (AddMonoidAlgebra K M) (AddMonoidAlgebra K M ⧸ I)) :
    IsHomogIdeal mdeg P := by
  obtain ⟨hP_prime, y, hy_ne, hy_ann⟩ := exists_annihilator_eq_of_mem_associatedPrimes hP
  obtain ⟨z₀, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hz₀_not : z₀ ∉ I := fun h => hy_ne (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hz₀_ann : ∀ r : AddMonoidAlgebra K M, r * z₀ ∈ I ↔ r ∈ P := fun r => by
    have h1 := hy_ann r
    change Ideal.Quotient.mk I (r * z₀) = 0 ↔ r ∈ P at h1
    rwa [Ideal.Quotient.eq_zero_iff_mem] at h1
  -- Strong induction on the number of homogeneous degrees of the witness `z`!
  suffices hmain : ∀ (m : ℕ) (z : AddMonoidAlgebra K M),
      (z.coeff.support.image mdeg).card ≤ m →
      z ∉ I → (∀ r : AddMonoidAlgebra K M, r * z ∈ I ↔ r ∈ P) → IsHomogIdeal mdeg P by
    exact hmain (z₀.coeff.support.image mdeg).card z₀ le_rfl hz₀_not hz₀_ann
  intro m
  induction m with
  | zero =>
    intro z hcard hz_not _
    exfalso
    have hz0 : z = 0 := by
      have hemp : z.coeff.support = ∅ := by
        by_contra hne
        have hne' : (z.coeff.support.image mdeg).Nonempty :=
          (Finset.nonempty_iff_ne_empty.mpr hne).image mdeg
        have := Finset.Nonempty.card_pos hne'
        omega
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro x
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra h
      have : x ∈ z.coeff.support := Finsupp.mem_support_iff.mpr h
      rw [hemp] at this; exact Finset.notMem_empty x this
    exact hz_not (hz0 ▸ I.zero_mem)
  | succ m ihm =>
    intro z hcard hz_not hz_ann
    have hz_ne : z ≠ 0 := fun h => hz_not (h ▸ I.zero_mem)
    have hz_supp_ne : (z.coeff.support.image mdeg).Nonempty := by
      have hs : z.coeff.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hz_ne
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro x
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_contra h
        have : x ∈ z.coeff.support := Finsupp.mem_support_iff.mpr h
        rw [hemp] at this; exact Finset.notMem_empty x this
      exact hs.image mdeg
    let e_max : ℕ := (z.coeff.support.image mdeg).max' hz_supp_ne
    have he_max_le : ∀ x : M, z.coeff x ≠ 0 → mdeg x ≤ e_max := fun x hx =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem mdeg (Finsupp.mem_support_iff.mpr hx))
    let z_top := homPart mdeg e_max z
    -- Inner strong induction on the number of homogeneous degrees of `f ∈ P`!
    suffices hf_ind : ∀ (k : ℕ) (f : AddMonoidAlgebra K M),
        (f.coeff.support.image mdeg).card ≤ k → f ∈ P → ∀ n : ℕ, homPart mdeg n f ∈ P by
      intro f hfP n
      exact hf_ind (f.coeff.support.image mdeg).card f le_rfl hfP n
    intro k
    induction k with
    | zero =>
      intro f hfcard _ n
      have hf0 : f = 0 := by
        have hemp : f.coeff.support = ∅ := by
          by_contra hne
          have := Finset.Nonempty.card_pos ((Finset.nonempty_iff_ne_empty.mpr hne).image mdeg)
          omega
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro x
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_contra h
        have : x ∈ f.coeff.support := Finsupp.mem_support_iff.mpr h
        rw [hemp] at this; exact Finset.notMem_empty x this
      rw [hf0, homPart_zero]; exact P.zero_mem
    | succ k ihk =>
      intro f hfcard hfP n
      by_cases hf0 : f = 0
      · rw [hf0, homPart_zero]; exact P.zero_mem
      have hf_supp_ne : (f.coeff.support.image mdeg).Nonempty := by
        have hs : f.coeff.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hf0
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro x
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          by_contra h
          have : x ∈ f.coeff.support := Finsupp.mem_support_iff.mpr h
          rw [hemp] at this; exact Finset.notMem_empty x this
        exact hs.image mdeg
      let d_max : ℕ := (f.coeff.support.image mdeg).max' hf_supp_ne
      have hd_max_le : ∀ x : M, f.coeff x ≠ 0 → mdeg x ≤ d_max := fun x hx =>
        Finset.le_max' _ _ (Finset.mem_image_of_mem mdeg (Finsupp.mem_support_iff.mpr hx))
      let f_top := homPart mdeg d_max f
      have htop_prod : f_top * z_top ∈ I := by
        have hfz : f * z ∈ I := (hz_ann f).mpr hfP
        have hcomp : homPart mdeg (d_max + e_max) (f * z) ∈ I := hI (f * z) hfz (d_max + e_max)
        rwa [homPart_top_mul mdeg hd_max_le he_max_le] at hcomp
      by_cases hftopP : f_top ∈ P
      · have hrestP : f - f_top ∈ P := P.sub_mem hfP hftopP
        have hrest_sub : ((f - f_top).coeff.support.image mdeg) ⊆
            (f.coeff.support.image mdeg).erase d_max := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
            coeff_homPart] at hx
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hdx
            rw [if_pos hdx, sub_self] at hx
            exact hx rfl
          · refine Finset.mem_image_of_mem mdeg (Finsupp.mem_support_iff.mpr ?_)
            intro hfx0
            split_ifs at hx <;> simp [hfx0] at hx
        have hrest_card : ((f - f_top).coeff.support.image mdeg).card ≤ k := by
          have hmem : d_max ∈ f.coeff.support.image mdeg := Finset.max'_mem _ hf_supp_ne
          have hle := Finset.card_le_card hrest_sub
          rw [Finset.card_erase_of_mem hmem] at hle
          omega
        have hrest_n : homPart mdeg n (f - f_top) ∈ P := ihk (f - f_top) hrest_card hrestP n
        rw [homPart_sub] at hrest_n
        by_cases hnd : n = d_max
        · subst hnd; exact hftopP
        · rw [homPart_of_isHomog_ne mdeg (isHomog_homPart mdeg d_max f) hnd, sub_zero] at hrest_n
          exact hrest_n
      · -- `f_top ∉ P`, so `z' := f_top * (z - z_top)` is a witness with strictly fewer degrees!
        let z' : AddMonoidAlgebra K M := f_top * (z - z_top)
        have hz'_ann : ∀ r : AddMonoidAlgebra K M, r * z' ∈ I ↔ r ∈ P := by
          intro r
          have hdiff : r * (f_top * z) - r * z' = r * (f_top * z_top) := by ring
          have hiff : r * z' ∈ I ↔ r * (f_top * z) ∈ I := by
            constructor
            · intro h1
              have h2 : r * (f_top * z) = r * z' + r * (f_top * z_top) := by ring
              rw [h2]; exact I.add_mem h1 (I.mul_mem_left r htop_prod)
            · intro h1
              have h2 : r * z' = r * (f_top * z) - r * (f_top * z_top) := by ring
              rw [h2]; exact I.sub_mem h1 (I.mul_mem_left r htop_prod)
          rw [hiff, ← mul_assoc, hz_ann (r * f_top)]
          constructor
          · intro hrf
            exact (hP_prime.mem_or_mem hrf).resolve_right hftopP
          · intro hr; exact P.mul_mem_right f_top hr
        have hz'_not : z' ∉ I := fun h =>
          hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P ((hz'_ann 1).mp (by simpa using h)) isUnit_one)
        have hz'_sub : (z'.coeff.support.image mdeg) ⊆
            ((z.coeff.support.image mdeg).erase e_max).image (d_max + ·) := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hx
          have hex : ∃ m₁ ∈ f_top.coeff.support, ∃ m₂ ∈ (z - z_top).coeff.support, m₁ + m₂ = x := by
            by_contra hall; push Not at hall
            apply hx
            simp only [Finsupp.sum]
            refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ hm₂ => ?_
            exact if_neg (hall m₁ hm₁ m₂ hm₂)
          rcases hex with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
          have h1 : mdeg m₁ = d_max :=
            isHomog_homPart mdeg d_max f m₁ (Finsupp.mem_support_iff.mp hm₁)
          rw [map_add, h1]
          refine Finset.mem_image_of_mem (d_max + ·) ?_
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
            coeff_homPart] at hm₂
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro he2; rw [if_pos he2, sub_self] at hm₂; exact hm₂ rfl
          · refine Finset.mem_image_of_mem mdeg (Finsupp.mem_support_iff.mpr ?_)
            intro hz2; split_ifs at hm₂ <;> simp [hz2] at hm₂
        have hz'_card : (z'.coeff.support.image mdeg).card ≤ m := by
          have hmem : e_max ∈ z.coeff.support.image mdeg := Finset.max'_mem _ hz_supp_ne
          have h1 := Finset.card_le_card hz'_sub
          have h2 := Finset.card_image_le (f := (d_max + ·)) (s := (z.coeff.support.image mdeg).erase e_max)
          rw [Finset.card_erase_of_mem hmem] at h2
          omega
        exact ihm z' hz'_card hz'_not hz'_ann f hfP n

/-- Arbitrary-field graded prime avoidance: given finitely many homogeneous primes not containing
the irrelevant ideal `𝔪 = (X^{m_0}, …, X^{m_{s-1}})`, there is a positive-degree homogeneous element
in `𝔪` outside all of them. -/
lemma exists_homog_pos_not_mem_biUnion (mdeg : M →+ ℕ) {s : ℕ} (hs : 0 < s)
    (gens : Fin s → M) (hgens_pos : ∀ i, 0 < mdeg (gens i))
    (S : Finset (Ideal (AddMonoidAlgebra K M)))
    (hS_prime : ∀ P ∈ S, P.IsPrime)
    (hS_homog : ∀ P ∈ S, IsHomogIdeal mdeg P)
    (hS_not : ∀ P ∈ S, ¬ (Ideal.span (Set.range (fun i : Fin s => AddMonoidAlgebra.single (gens i) (1 : K))) ≤ P)) :
    ∃ (θ : AddMonoidAlgebra K M) (d : ℕ),
      θ ∈ Ideal.span (Set.range (fun i : Fin s => AddMonoidAlgebra.single (gens i) (1 : K))) ∧
      0 < d ∧ IsHomog mdeg d θ ∧ ∀ P ∈ S, θ ∉ P := by
  let 𝔪 : Ideal (AddMonoidAlgebra K M) :=
    Ideal.span (Set.range (fun i : Fin s => AddMonoidAlgebra.single (gens i) (1 : K)))
  -- Restrict to the maximal elements of `S` under inclusion!
  let S' : Finset (Ideal (AddMonoidAlgebra K M)) :=
    S.filter (fun P => ∀ Q ∈ S, P ≤ Q → P = Q)
  have hS_le_S' : ∀ P ∈ S, ∃ Q ∈ S', P ≤ Q := by
    intro P hP
    -- Pick a maximal element of `T := S.filter (P ≤ ·)` by maximizing `{Q ∈ S | Q ≤ R}`?
    -- Simpler: well-founded / card induction on `{Q ∈ S | R ≤ Q}`!
    suffices hmax : ∀ (n : ℕ) (R : Ideal (AddMonoidAlgebra K M)),
        R ∈ S → (S.filter (R ≤ ·)).card ≤ n → ∃ Q ∈ S', R ≤ Q by
      exact hmax S.card P hP (Finset.card_le_card (Finset.filter_subset _ S))
    intro n
    induction n with
    | zero =>
      intro R hRS hcard
      exfalso
      have : R ∈ S.filter (R ≤ ·) := Finset.mem_filter.mpr ⟨hRS, le_rfl⟩
      have := Finset.card_pos.mpr ⟨R, this⟩
      omega
    | succ n ihn =>
      intro R hRS hcard
      by_cases hRmax : ∀ Q ∈ S, R ≤ Q → R = Q
      · exact ⟨R, Finset.mem_filter.mpr ⟨hRS, hRmax⟩, le_rfl⟩
      · push Not at hRmax
        obtain ⟨R', hR'S, hRR', hne⟩ := hRmax
        have hsub : S.filter (R' ≤ ·) ⊆ (S.filter (R ≤ ·)).erase R := by
          intro Q hQ
          rcases Finset.mem_filter.mp hQ with ⟨hQS, hR'Q⟩
          refine Finset.mem_erase.mpr ⟨fun hQR => hne (le_antisymm hRR' (hQR ▸ hR'Q)), ?_⟩
          exact Finset.mem_filter.mpr ⟨hQS, hRR'.trans hR'Q⟩
        have hcard' : (S.filter (R' ≤ ·)).card ≤ n := by
          have hmem : R ∈ S.filter (R ≤ ·) := Finset.mem_filter.mpr ⟨hRS, le_rfl⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem] at hle
          omega
        obtain ⟨Q, hQS', hR'Q⟩ := ihn R' hR'S hcard'
        exact ⟨Q, hQS', hRR'.trans hR'Q⟩
  by_cases hS'_emp : S' = ∅
  · refine ⟨AddMonoidAlgebra.single (gens ⟨0, hs⟩) 1, mdeg (gens ⟨0, hs⟩),
      Ideal.subset_span ⟨⟨0, hs⟩, rfl⟩, hgens_pos ⟨0, hs⟩, isHomog_single mdeg _ _, fun P hP => ?_⟩
    obtain ⟨Q, hQ, _⟩ := hS_le_S' P hP
    rw [hS'_emp] at hQ; exact False.elim (Finset.notMem_empty Q hQ)
  -- For each `P ∈ S'`, construct a homogeneous element `a_P ∈ 𝔪` of positive degree `d_P > 0`
  -- with `a_P ∉ P` and `∀ Q ∈ S', Q ≠ P → a_P ∈ Q`!
  have hex_a : ∀ P ∈ S', ∃ (a : AddMonoidAlgebra K M) (d : ℕ),
      a ∈ 𝔪 ∧ 0 < d ∧ IsHomog mdeg d a ∧ a ∉ P ∧ ∀ Q ∈ S', Q ≠ P → a ∈ Q := by
    intro P hPS'
    have hPS : P ∈ S := (Finset.mem_filter.mp hPS').1
    have hPprime : P.IsPrime := hS_prime P hPS
    have hex_gen : ∃ i : Fin s, AddMonoidAlgebra.single (gens i) (1 : K) ∉ P := by
      by_contra hall; push Not at hall
      apply hS_not P hPS
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hall i
    obtain ⟨i₀, hi₀⟩ := hex_gen
    have hex_b : ∀ Q ∈ S'.erase P, ∃ (b : AddMonoidAlgebra K M) (db : ℕ),
        IsHomog mdeg db b ∧ b ∈ Q ∧ b ∉ P := by
      intro Q hQ
      rcases Finset.mem_erase.mp hQ with ⟨hQP, hQS'⟩
      have hQS : Q ∈ S := (Finset.mem_filter.mp hQS').1
      have hnotle : ¬ (Q ≤ P) := fun hle => hQP ((Finset.mem_filter.mp hQS').2 P hPS hle)
      have hex_f : ∃ f ∈ Q, f ∉ P := by
        by_contra hall; push Not at hall; exact hnotle hall
      obtain ⟨f, hfQ, hfP⟩ := hex_f
      have hex_n : ∃ n ∈ f.coeff.support.image mdeg, homPart mdeg n f ∉ P := by
        by_contra hall; push Not at hall
        apply hfP
        rw [← sum_homPart_eq mdeg f]
        exact P.sum_mem hall
      obtain ⟨n, _, hnP⟩ := hex_n
      exact ⟨homPart mdeg n f, n, isHomog_homPart mdeg n f, hS_homog Q hQS f hfQ n, hnP⟩
    let b : (Q : Ideal (AddMonoidAlgebra K M)) → Q ∈ S'.erase P → AddMonoidAlgebra K M :=
      fun Q hQ => Classical.choose (hex_b Q hQ)
    let db : (Q : Ideal (AddMonoidAlgebra K M)) → Q ∈ S'.erase P → ℕ :=
      fun Q hQ => Classical.choose (Classical.choose_spec (hex_b Q hQ))
    have hb_spec : ∀ (Q) (hQ : Q ∈ S'.erase P),
        IsHomog mdeg (db Q hQ) (b Q hQ) ∧ b Q hQ ∈ Q ∧ b Q hQ ∉ P :=
      fun Q hQ => Classical.choose_spec (Classical.choose_spec (hex_b Q hQ))
    -- Inductively build the product over `T ⊆ S'.erase P` to keep degree + homogeneity clean!
    have hprod_aux : ∀ T : Finset { Q : Ideal (AddMonoidAlgebra K M) // Q ∈ S'.erase P },
        ∃ (p : AddMonoidAlgebra K M) (dp : ℕ),
          IsHomog mdeg dp p ∧ p ∉ P ∧ ∀ q ∈ T, p ∈ q.1 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        exact ⟨1, 0, isHomog_one mdeg, fun h1 => hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one),
          fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      | insert q T' _ ih =>
        obtain ⟨p, dp, hphom, hpP, hpT'⟩ := ih
        obtain ⟨hqhom, hqmem, hqnotP⟩ := hb_spec q.1 q.2
        refine ⟨b q.1 q.2 * p, db q.1 q.2 + dp, isHomog_mul mdeg hqhom hphom,
          fun hmul => (hPprime.mem_or_mem hmul).elim hqnotP hpP, fun q' hq' => ?_⟩
        rcases Finset.mem_insert.mp hq' with rfl | hq'T'
        · exact q'.1.mul_mem_right p hqmem
        · exact q'.1.mul_mem_left _ (hpT' q' hq'T')
    obtain ⟨p, dp, hphom, hpP, hpall⟩ := hprod_aux (S'.erase P).attach
    refine ⟨AddMonoidAlgebra.single (gens i₀) 1 * p, mdeg (gens i₀) + dp,
      𝔪.mul_mem_right p (Ideal.subset_span ⟨i₀, rfl⟩),
      Nat.add_pos_left (hgens_pos i₀) dp,
      isHomog_mul mdeg (isHomog_single mdeg (gens i₀) 1) hphom,
      fun hmul => (hPprime.mem_or_mem hmul).elim hi₀ hpP,
      fun Q hQS' hQP => Q.mul_mem_left _ (hpall ⟨Q, Finset.mem_erase.mpr ⟨hQP, hQS'⟩⟩
        (Finset.mem_attach _ _))⟩
  let a : (P : Ideal (AddMonoidAlgebra K M)) → P ∈ S' → AddMonoidAlgebra K M :=
    fun P hP => Classical.choose (hex_a P hP)
  let da : (P : Ideal (AddMonoidAlgebra K M)) → P ∈ S' → ℕ :=
    fun P hP => Classical.choose (Classical.choose_spec (hex_a P hP))
  have ha_spec : ∀ (P) (hP : P ∈ S'),
      a P hP ∈ 𝔪 ∧ 0 < da P hP ∧ IsHomog mdeg (da P hP) (a P hP) ∧
      a P hP ∉ P ∧ ∀ Q ∈ S', Q ≠ P → a P hP ∈ Q :=
    fun P hP => Classical.choose_spec (Classical.choose_spec (hex_a P hP))
  let D : ℕ := ∏ P ∈ S'.attach, da P.1 P.2
  have hD_pos : 0 < D := Finset.prod_pos fun P _ => (ha_spec P.1 P.2).2.1
  let θ : AddMonoidAlgebra K M := ∑ P ∈ S'.attach, a P.1 P.2 ^ (D / da P.1 P.2)
  have hdiv_pos : ∀ P : { P // P ∈ S' }, 0 < D / da P.1 P.2 := fun P => by
    have hdvd : da P.1 P.2 ∣ D := Finset.dvd_prod_of_mem (fun Q : { Q // Q ∈ S' } => da Q.1 Q.2) (Finset.mem_attach _ P)
    have hd_pos : 0 < da P.1 P.2 := (ha_spec P.1 P.2).2.1
    exact Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) hd_pos
  have hdiv_mul : ∀ P : { P // P ∈ S' }, (D / da P.1 P.2) * da P.1 P.2 = D := fun P =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun Q : { Q // Q ∈ S' } => da Q.1 Q.2) (Finset.mem_attach _ P))
  refine ⟨θ, D, ?_, hD_pos, ?_, ?_⟩
  · refine 𝔪.sum_mem fun P _ => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (hdiv_pos P))
    rw [hk, pow_succ]
    exact 𝔪.mul_mem_left _ (ha_spec P.1 P.2).1
  · refine isHomog_sum mdeg S'.attach _ fun P _ => ?_
    have hpow := isHomog_pow mdeg (ha_spec P.1 P.2).2.2.1 (D / da P.1 P.2)
    rwa [hdiv_mul P] at hpow
  · intro P hPS hθP
    obtain ⟨Q, hQS', hPQ⟩ := hS_le_S' P hPS
    have hθQ : θ ∈ Q := hPQ hθP
    let Qsub : { R // R ∈ S' } := ⟨Q, hQS'⟩
    have hsplit : θ = a Q hQS' ^ (D / da Q hQS') +
        ∑ R ∈ S'.attach.erase Qsub, a R.1 R.2 ^ (D / da R.1 R.2) := by
      simp only [θ]
      rw [← Finset.add_sum_erase S'.attach _ (Finset.mem_attach _ Qsub)]
    have hrest : ∑ R ∈ S'.attach.erase Qsub, a R.1 R.2 ^ (D / da R.1 R.2) ∈ Q := by
      refine Q.sum_mem fun R hR => ?_
      have hne : Q ≠ R.1 := fun heq => (Finset.ne_of_mem_erase hR) (Subtype.ext heq.symm)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (hdiv_pos R))
      rw [hk, pow_succ]
      exact Q.mul_mem_left _ ((ha_spec R.1 R.2).2.2.2.2 Q hQS' hne)
    have hpowQ : a Q hQS' ^ (D / da Q hQS') ∈ Q := by
      have h1 : a Q hQS' ^ (D / da Q hQS') =
          θ - ∑ R ∈ S'.attach.erase Qsub, a R.1 R.2 ^ (D / da R.1 R.2) := by
        rw [hsplit]; abel
      rw [h1]; exact Q.sub_mem hθQ hrest
    have hQprime : Q.IsPrime := hS_prime Q (Finset.mem_filter.mp hQS').1
    exact (ha_spec Q hQS').2.2.2.1 (hQprime.mem_of_pow_mem _ hpowQ)

end Grading

/-! ## Section 2: `LocalizedModule`-Based Čech Complex and Snake Lemma -/

section CechModule

variable {R : Type*} [CommRing R]

/-- Multiplicative submonoid generated by `∏ i ∈ I, f i`. -/
def prodSubmonoid {s : ℕ} (f : Fin s → R) (I : Finset (Fin s)) : Submonoid R :=
  Submonoid.powers (∏ i ∈ I, f i)

lemma mem_prodSubmonoid_iff {s : ℕ} (f : Fin s → R) (I : Finset (Fin s)) {a : R} :
    a ∈ prodSubmonoid f I ↔ ∃ k : ℕ, (∏ i ∈ I, f i) ^ k = a := Iff.rfl

/-- Čech cochain module at index subset `I`. -/
abbrev CechCo {s : ℕ} (f : Fin s → R) (N : Type*) [AddCommGroup N] [Module R N]
    (I : Finset (Fin s)) :=
  LocalizedModule (prodSubmonoid f I) N

/-- Helper: every element of `prodSubmonoid f (I.erase t)` acts as a unit on `CechCo f N I`. -/
lemma locEraseMap_units {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (t : Fin s) (I : Finset (Fin s)) (ht : t ∈ I) :
    ∀ x : prodSubmonoid f (I.erase t),
      IsUnit (algebraMap R (Module.End R (CechCo f N I)) x.1) := by
  rintro ⟨a, ha⟩
  rcases (mem_prodSubmonoid_iff f (I.erase t)).mp ha with ⟨k, rfl⟩
  have hprod : f t * ∏ i ∈ I.erase t, f i = ∏ i ∈ I, f i := Finset.mul_prod_erase I f ht
  have hpow : (f t) ^ k * (∏ i ∈ I.erase t, f i) ^ k = (∏ i ∈ I, f i) ^ k := by
    rw [← mul_pow, hprod]
  have hu : IsUnit (algebraMap R (Module.End R (CechCo f N I)) ((∏ i ∈ I, f i) ^ k)) :=
    IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (prodSubmonoid f I) N)
      ⟨(∏ i ∈ I, f i) ^ k, (mem_prodSubmonoid_iff f I).mpr ⟨k, rfl⟩⟩
  rw [← hpow, map_mul] at hu
  have hcomm : Commute (algebraMap R (Module.End R (CechCo f N I)) ((f t) ^ k))
      (algebraMap R (Module.End R (CechCo f N I)) ((∏ i ∈ I.erase t, f i) ^ k)) :=
    Commute.map (mul_comm _ _) (algebraMap R _)
  exact (hcomm.isUnit_mul_iff.mp hu).2

/-- Canonical transition map `N_{f_{I \ {t}}} → N_{f_I}` for `t ∈ I`. -/
noncomputable def locEraseMap {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (t : Fin s) (I : Finset (Fin s)) (ht : t ∈ I) :
    CechCo f N (I.erase t) →ₗ[R] CechCo f N I :=
  IsLocalizedModule.lift (prodSubmonoid f (I.erase t))
    (LocalizedModule.mkLinearMap (prodSubmonoid f (I.erase t)) N)
    (LocalizedModule.mkLinearMap (prodSubmonoid f I) N)
    (locEraseMap_units f t I ht)

lemma locEraseMap_mk {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (t : Fin s) (I : Finset (Fin s)) (ht : t ∈ I)
    (m : N) (k : ℕ) :
    locEraseMap f t I ht
      (LocalizedModule.mk m ⟨(∏ i ∈ I.erase t, f i) ^ k, (mem_prodSubmonoid_iff f (I.erase t)).mpr ⟨k, rfl⟩⟩) =
      LocalizedModule.mk ((f t) ^ k • m) ⟨(∏ i ∈ I, f i) ^ k, (mem_prodSubmonoid_iff f I).mpr ⟨k, rfl⟩⟩ := by
  have hprod : f t * ∏ i ∈ I.erase t, f i = ∏ i ∈ I, f i := Finset.mul_prod_erase I f ht
  have hpow : (f t) ^ k * (∏ i ∈ I.erase t, f i) ^ k = (∏ i ∈ I, f i) ^ k := by
    rw [← mul_pow, hprod]
  let s_er : prodSubmonoid f (I.erase t) :=
    ⟨(∏ i ∈ I.erase t, f i) ^ k, (mem_prodSubmonoid_iff f (I.erase t)).mpr ⟨k, rfl⟩⟩
  let s_I : prodSubmonoid f I :=
    ⟨(∏ i ∈ I, f i) ^ k, (mem_prodSubmonoid_iff f I).mpr ⟨k, rfl⟩⟩
  have hunit : IsUnit (algebraMap R (Module.End R (CechCo f N I)) s_er.1) :=
    locEraseMap_units f t I ht s_er
  have hinj : Function.Injective (fun z : CechCo f N I => s_er.1 • z) := fun z₁ z₂ hz => by
    let u : (Module.End R (CechCo f N I))ˣ := hunit.unit
    have h1 : (u : Module.End R (CechCo f N I)) z₁ = (u : Module.End R (CechCo f N I)) z₂ := hz
    calc z₁ = ((u⁻¹ * u : (Module.End R (CechCo f N I))ˣ) : Module.End R _) z₁ := by simp
      _ = ((u⁻¹ : (Module.End R (CechCo f N I))ˣ) : Module.End R _) ((u : Module.End R _) z₁) := rfl
      _ = ((u⁻¹ : (Module.End R (CechCo f N I))ˣ) : Module.End R _) ((u : Module.End R _) z₂) := congrArg _ h1
      _ = ((u⁻¹ * u : (Module.End R (CechCo f N I))ˣ) : Module.End R _) z₂ := rfl
      _ = z₂ := by simp
  apply hinj
  dsimp only
  rw [← map_smul, LocalizedModule.smul'_mk]
  have hcancel : LocalizedModule.mk (s_er.1 • m) s_er = LocalizedModule.mk m 1 := by
    rw [LocalizedModule.mk_eq]; refine ⟨1, ?_⟩; simp [Submonoid.smul_def]
  rw [hcancel]
  have hmk1 : locEraseMap f t I ht (LocalizedModule.mk m 1) = LocalizedModule.mk m 1 := by
    have hcomp := IsLocalizedModule.lift_comp (prodSubmonoid f (I.erase t))
      (LocalizedModule.mkLinearMap (prodSubmonoid f (I.erase t)) N)
      (LocalizedModule.mkLinearMap (prodSubmonoid f I) N)
      (locEraseMap_units f t I ht)
    exact LinearMap.congr_fun hcomp m
  rw [hmk1, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [Submonoid.smul_def, smul_smul, OneMemClass.coe_one, one_mul]
  rw [← hpow, mul_comm ((f t) ^ k) s_er.1]

lemma cast_cechCo_mk {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) {I J : Finset (Fin s)} (h : I = J) (m : N) (k : ℕ) :
    (h ▸ LocalizedModule.mk m ⟨(∏ i ∈ I, f i) ^ k, (mem_prodSubmonoid_iff f I).mpr ⟨k, rfl⟩⟩ :
      CechCo f N J) =
      LocalizedModule.mk m ⟨(∏ i ∈ J, f i) ^ k, (mem_prodSubmonoid_iff f J).mpr ⟨k, rfl⟩⟩ := by
  subst h; rfl

lemma locEraseMap_comm {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) {I : Finset (Fin s)} {t u : Fin s}
    (ht : t ∈ I) (hu : u ∈ I) (hne : t ≠ u) (z : CechCo f N ((I.erase t).erase u)) :
    locEraseMap f t I ht (locEraseMap f u (I.erase t) (Finset.mem_erase.mpr ⟨hne.symm, hu⟩) z) =
      locEraseMap f u I hu (locEraseMap f t (I.erase u) (Finset.mem_erase.mpr ⟨hne, ht⟩)
        (Finset.erase_right_comm (s := I) (a := t) (b := u) ▸ z)) := by
  induction z using LocalizedModule.induction_on with
  | h m a =>
    rcases a with ⟨a_val, ha⟩
    rcases (mem_prodSubmonoid_iff f ((I.erase t).erase u)).mp ha with ⟨k, rfl⟩
    have hcast := cast_cechCo_mk f (Finset.erase_right_comm (s := I) (a := t) (b := u)) m k
    rw [hcast, locEraseMap_mk, locEraseMap_mk, locEraseMap_mk, locEraseMap_mk, smul_smul, smul_smul,
      mul_comm ((f t) ^ k) ((f u) ^ k)]

lemma localizedModule_map_smul {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (S : Submonoid R) (φ : N₁ →ₗ[R] N₂)
    (r : R) (z : LocalizedModule S N₁) :
    LocalizedModule.map S φ (r • z) = r • LocalizedModule.map S φ z := by
  induction z using LocalizedModule.induction_on with
  | h m a =>
    rw [LocalizedModule.smul'_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
      LocalizedModule.smul'_mk, map_smul]

lemma locEraseMap_natural {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ →ₗ[R] N₂)
    {s : ℕ} (f : Fin s → R) (t : Fin s) (I : Finset (Fin s)) (ht : t ∈ I)
    (z : CechCo f N₁ (I.erase t)) :
    LocalizedModule.map (prodSubmonoid f I) φ (locEraseMap f t I ht z) =
      locEraseMap f t I ht (LocalizedModule.map (prodSubmonoid f (I.erase t)) φ z) := by
  induction z using LocalizedModule.induction_on with
  | h m a =>
    rcases a with ⟨a_val, ha⟩
    rcases (mem_prodSubmonoid_iff f (I.erase t)).mp ha with ⟨k, rfl⟩
    rw [locEraseMap_mk, LocalizedModule.map_mk, LocalizedModule.map_mk, locEraseMap_mk, map_smul]

/-- The Čech coboundary operator on a module `N`. -/
noncomputable def cechCoboundary {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (α : ∀ I : Finset (Fin s), CechCo f N I) (I : Finset (Fin s)) :
    CechCo f N I :=
  ∑ t ∈ I.attach, signPos R t.1 I • locEraseMap f t.1 I t.2 (α (I.erase t.1))

lemma cechCoboundary_empty {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (α : ∀ I : Finset (Fin s), CechCo f N I) :
    cechCoboundary f α ∅ = 0 := by
  simp [cechCoboundary]

lemma cechCoboundary_sub {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (α β : ∀ I : Finset (Fin s), CechCo f N I) (I : Finset (Fin s)) :
    cechCoboundary f (fun J => α J - β J) I = cechCoboundary f α I - cechCoboundary f β I := by
  simp only [cechCoboundary, map_sub, smul_sub, Finset.sum_sub_distrib]

lemma cechCoboundary_smul {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (x : R) (α : ∀ I : Finset (Fin s), CechCo f N I) (I : Finset (Fin s)) :
    cechCoboundary f (fun J => x • α J) I = x • cechCoboundary f α I := by
  simp only [cechCoboundary, Finset.smul_sum, map_smul, smul_comm x]

lemma cechCoboundary_map {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ →ₗ[R] N₂)
    {s : ℕ} (f : Fin s → R) (α : ∀ I : Finset (Fin s), CechCo f N₁ I) (I : Finset (Fin s)) :
    LocalizedModule.map (prodSubmonoid f I) φ (cechCoboundary f α I) =
      cechCoboundary f (fun J => LocalizedModule.map (prodSubmonoid f J) φ (α J)) I := by
  simp only [cechCoboundary, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [localizedModule_map_smul, locEraseMap_natural]

/-- `d ∘ d = 0` for the module Čech complex (valid in every characteristic). -/
lemma cechCoboundary_cechCoboundary {N : Type*} [AddCommGroup N] [Module R N]
    {s : ℕ} (f : Fin s → R) (α : ∀ I : Finset (Fin s), CechCo f N I) (I : Finset (Fin s)) :
    cechCoboundary f (cechCoboundary f α) I = 0 := by
  let F : Fin s → Fin s → CechCo f N I := fun t u =>
    if h : t ∈ I ∧ u ∈ I ∧ t ≠ u then
      (signPos R t I * signPos R u (I.erase t)) •
        locEraseMap f t I h.1
          (locEraseMap f u (I.erase t) (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)
            (α ((I.erase t).erase u)))
    else 0
  have h1 : cechCoboundary f (cechCoboundary f α) I =
      ∑ p ∈ I.offDiag, F p.1 p.2 := by
    have hoff : I.offDiag = (I ×ˢ I).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨t, u⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto
    rw [hoff, Finset.sum_filter, Finset.sum_product]
    simp only [cechCoboundary, map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_attach (s := I)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hinner : ∑ x ∈ (I.erase t.1).attach,
        (signPos R t.1 I * signPos R x.1 (I.erase t.1)) •
          locEraseMap f t.1 I t.2 (locEraseMap f x.1 (I.erase t.1) x.2 (α ((I.erase t.1).erase x.1))) =
        ∑ x ∈ (I.erase t.1).attach, F t.1 x.1 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne : t.1 ≠ x.1 := (Finset.ne_of_mem_erase x.2).symm
      have hxI : x.1 ∈ I := Finset.mem_of_mem_erase x.2
      simp only [F, dif_pos (⟨t.2, hxI, hne⟩ : t.1 ∈ I ∧ x.1 ∈ I ∧ t.1 ≠ x.1)]
    rw [hinner, Finset.sum_attach (s := I.erase t.1) (f := fun u => F t.1 u)]
    rw [← Finset.sum_subset (Finset.erase_subset t.1 I)]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [if_pos (Finset.ne_of_mem_erase hu).symm]
    · intro u hu hnot
      have hut : u = t.1 := by
        by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hu⟩)
      subst hut
      simp
  rw [h1]
  have hsplit : ∑ p ∈ I.offDiag, F p.1 p.2 =
      ∑ p ∈ I.offDiag.filter (fun p => p.1 < p.2), F p.1 p.2 +
      ∑ p ∈ I.offDiag.filter (fun p => ¬ p.1 < p.2), F p.1 p.2 :=
    (Finset.sum_filter_add_sum_filter_not I.offDiag (fun p => p.1 < p.2) (fun p => F p.1 p.2)).symm
  rw [hsplit]
  have hswap : ∑ p ∈ I.offDiag.filter (fun p => ¬ p.1 < p.2), F p.1 p.2 =
      ∑ p ∈ I.offDiag.filter (fun p => p.1 < p.2), -F p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2, hne⟩, hnotlt⟩
      exact ⟨⟨hp2, hp1, hne.symm⟩, lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm⟩
    · intro p₁ _ p₂ _ h; exact Prod.swap_injective h
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hq
      rcases hq with ⟨⟨hq1, hq2, hne⟩, hlt⟩
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨hq2, hq1, hne.symm⟩, not_lt.mpr (le_of_lt hlt)⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
      rcases hp with ⟨⟨hp1, hp2, hne⟩, _⟩
      have hcond1 : p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 ≠ p.2 := ⟨hp1, hp2, hne⟩
      have hcond2 : p.2 ∈ I ∧ p.1 ∈ I ∧ p.2 ≠ p.1 := ⟨hp2, hp1, hne.symm⟩
      simp only [F, Prod.fst_swap, Prod.snd_swap, dif_pos hcond1, dif_pos hcond2]
      rw [signPos_mul_signPos_erase R hp1 hp2 hne, neg_smul, locEraseMap_comm f hp1 hp2 hne]
      have hα_cast : (Finset.erase_right_comm (s := I) (a := p.1) (b := p.2) ▸ α ((I.erase p.1).erase p.2) :
          CechCo f N ((I.erase p.2).erase p.1)) = α ((I.erase p.2).erase p.1) := by
        have hrec : ∀ {A B : Finset (Fin s)} (h : A = B),
            (h ▸ α A : CechCo f N B) = α B := by rintro _ _ rfl; rfl
        exact hrec (Finset.erase_right_comm (s := I) (a := p.1) (b := p.2))
      rw [hα_cast]
  rw [hswap, ← Finset.sum_add_distrib]
  simp [add_neg_cancel]

/-- Exactness of the Čech complex of `N` with respect to `f : Fin s → R` at degree `p`. -/
def CechExactAt {s : ℕ} (f : Fin s → R) (N : Type*) [AddCommGroup N] [Module R N] (p : ℕ) : Prop :=
  ∀ α : ∀ I : Finset (Fin s), CechCo f N I,
    (∀ I : Finset (Fin s), I.card = p + 1 → cechCoboundary f α I = 0) →
    ∃ β : ∀ I : Finset (Fin s), CechCo f N I,
      ∀ I : Finset (Fin s), I.card = p → cechCoboundary f β I = α I

/-- Snake-lemma descent of `CechExactAt` along `0 → N -·x→ N → Q → 0`. -/
lemma cechExactAt_quot_of_regular {N Q : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] {s : ℕ} (f : Fin s → R)
    {x : R} (hx : IsSMulRegular N x)
    (π : N →ₗ[R] Q) (hπ_surj : Function.Surjective π)
    (hπ_ker : ∀ m : N, π m = 0 ↔ ∃ n : N, x • n = m)
    {p : ℕ} (hp : CechExactAt f N p) (hp1 : CechExactAt f N (p + 1)) :
    CechExactAt f Q p := by
  have hx_loc_inj : ∀ (I : Finset (Fin s)) (z : CechCo f N I), x • z = 0 → z = 0 := by
    intro I z hz
    induction z using LocalizedModule.induction_on with
    | h m a =>
      rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk (1 : prodSubmonoid f I),
        LocalizedModule.mk_eq] at hz
      rw [← LocalizedModule.zero_mk (1 : prodSubmonoid f I), LocalizedModule.mk_eq]
      rcases hz with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def] at hu ⊢
      have : x • (u.1 • m) = 0 := by rwa [smul_comm]
      exact isSMulRegular_eq_zero hx this
  have hπ_loc_surj : ∀ I : Finset (Fin s),
      Function.Surjective (LocalizedModule.map (prodSubmonoid f I) π) := by
    intro I z
    induction z using LocalizedModule.induction_on with
    | h q a =>
      obtain ⟨m, rfl⟩ := hπ_surj q
      exact ⟨LocalizedModule.mk m a, LocalizedModule.map_mk (prodSubmonoid f I) π m a⟩
  have hπ_loc_ker : ∀ (I : Finset (Fin s)) (z : CechCo f N I),
      LocalizedModule.map (prodSubmonoid f I) π z = 0 ↔ ∃ w : CechCo f N I, x • w = z := by
    intro I z
    constructor
    · intro hz
      induction z using LocalizedModule.induction_on with
      | h m a =>
        rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : prodSubmonoid f I),
          LocalizedModule.mk_eq] at hz
        rcases hz with ⟨u, hu⟩
        simp only [one_smul, smul_zero, Submonoid.smul_def] at hu
        rw [← map_smul] at hu
        obtain ⟨n, hn⟩ := (hπ_ker (u.1 • m)).mp hu
        refine ⟨LocalizedModule.mk n (u * a), ?_⟩
        rw [LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, mul_smul]
        rw [hn, smul_comm]
    · rintro ⟨w, rfl⟩
      rw [localizedModule_map_smul]
      induction w using LocalizedModule.induction_on with
      | h n a =>
        rw [LocalizedModule.map_mk, LocalizedModule.smul'_mk, ← map_smul,
          (hπ_ker (x • n)).mpr ⟨n, rfl⟩, LocalizedModule.zero_mk]
  intro α hα
  let liftα : ∀ I : Finset (Fin s), CechCo f N I := fun I => Classical.choose (hπ_loc_surj I (α I))
  have hliftα : ∀ I : Finset (Fin s), LocalizedModule.map (prodSubmonoid f I) π (liftα I) = α I :=
    fun I => Classical.choose_spec (hπ_loc_surj I (α I))
  have hcob_ker : ∀ I : Finset (Fin s), I.card = p + 1 →
      ∃ w : CechCo f N I, x • w = cechCoboundary f liftα I := fun I hcard => by
    rw [← hπ_loc_ker I, cechCoboundary_map]
    have hfun : (fun J => LocalizedModule.map (prodSubmonoid f J) π (liftα J)) = α := funext hliftα
    rw [hfun]
    exact hα I hcard
  let γ : ∀ I : Finset (Fin s), CechCo f N I := fun I =>
    if h : I.card = p + 1 then Classical.choose (hcob_ker I h) else 0
  have hγ_spec : ∀ I : Finset (Fin s), I.card = p + 1 → x • γ I = cechCoboundary f liftα I :=
    fun I h => by simp only [γ, dif_pos h]; exact Classical.choose_spec (hcob_ker I h)
  have hγ_cocycle : ∀ I : Finset (Fin s), I.card = p + 1 + 1 → cechCoboundary f γ I = 0 := by
    intro I hcard
    apply hx_loc_inj I
    rw [← cechCoboundary_smul]
    have heq : cechCoboundary f (fun J => x • γ J) I = cechCoboundary f (cechCoboundary f liftα) I := by
      conv_lhs => rw [cechCoboundary]
      conv_rhs => rw [cechCoboundary]
      refine Finset.sum_congr rfl fun t _ => ?_
      have her : (I.erase t.1).card = p + 1 := by rw [Finset.card_erase_of_mem t.2, hcard]; omega
      rw [hγ_spec (I.erase t.1) her]
    rw [heq, cechCoboundary_cechCoboundary]
  obtain ⟨δ, hδ⟩ := hp1 γ hγ_cocycle
  let liftα' : ∀ I : Finset (Fin s), CechCo f N I := fun I => liftα I - x • δ I
  have hliftα'_cocycle : ∀ I : Finset (Fin s), I.card = p + 1 → cechCoboundary f liftα' I = 0 := by
    intro I hcard
    rw [cechCoboundary_sub, cechCoboundary_smul, hδ I hcard, hγ_spec I hcard, sub_self]
  obtain ⟨beta0, hbeta0⟩ := hp liftα' hliftα'_cocycle
  refine ⟨fun I => LocalizedModule.map (prodSubmonoid f I) π (beta0 I), fun I hcard => ?_⟩
  rw [← cechCoboundary_map, hbeta0 I hcard]
  simp only [liftα', map_sub, hliftα]
  rw [(hπ_loc_ker I (x • δ I)).mpr ⟨δ I, rfl⟩, sub_zero]

/-- If `CechExactAt f N 0`, then no associated prime of `N` contains `Ideal.span (Set.range f)`. -/
lemma not_le_of_cechExactAt_zero [IsNoetherianRing R]
    {N : Type*} [AddCommGroup N] [Module R N] {s : ℕ} (f : Fin s → R)
    (h0 : CechExactAt f N 0) {P : Ideal R} (hP : P ∈ associatedPrimes R N) :
    ¬ (Ideal.span (Set.range f) ≤ P) := by
  intro hle
  obtain ⟨_, y, hy_ne, hy_ann⟩ := exists_annihilator_eq_of_mem_associatedPrimes hP
  have hfy : ∀ i : Fin s, f i • y = 0 := fun i =>
    (hy_ann (f i)).mpr (hle (Ideal.subset_span ⟨i, rfl⟩))
  let α : ∀ I : Finset (Fin s), CechCo f N I := fun I =>
    if h : I = ∅ then h ▸ LocalizedModule.mk y 1 else 0
  have hα_empty : α ∅ = LocalizedModule.mk y 1 := by simp [α]
  have hα_cocycle : ∀ I : Finset (Fin s), I.card = 0 + 1 → cechCoboundary f α I = 0 := by
    intro I hcard
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    simp only [cechCoboundary]
    rw [Finset.sum_eq_single ⟨i, Finset.mem_singleton_self i⟩]
    · have her : ({i} : Finset (Fin s)).erase i = ∅ := Finset.erase_singleton i
      have hterm : locEraseMap f i {i} (Finset.mem_singleton_self i) (α (({i} : Finset (Fin s)).erase i)) =
          LocalizedModule.mk y 1 := by
        have h2 : α (({i} : Finset (Fin s)).erase i) =
            LocalizedModule.mk y ⟨(∏ j ∈ ({i} : Finset (Fin s)).erase i, f j) ^ 0,
              (mem_prodSubmonoid_iff f (({i} : Finset (Fin s)).erase i)).mpr ⟨0, rfl⟩⟩ := by
          have hα_eq : α (({i} : Finset (Fin s)).erase i) = her.symm ▸ LocalizedModule.mk y 1 := by
            simp only [α, dif_pos her]
          have h1_eq : (1 : prodSubmonoid f ∅) =
              ⟨(∏ j ∈ (∅ : Finset (Fin s)), f j) ^ 0, (mem_prodSubmonoid_iff f ∅).mpr ⟨0, rfl⟩⟩ :=
            Subtype.ext (by simp)
          rw [hα_eq, h1_eq]
          exact cast_cechCo_mk f her.symm y 0
        rw [h2, locEraseMap_mk]
        simp only [pow_zero, one_smul]
        rfl
      rw [hterm, signPos_singleton, one_smul]
      rw [← LocalizedModule.zero_mk (1 : prodSubmonoid f {i}), LocalizedModule.mk_eq]
      refine ⟨⟨∏ j ∈ ({i} : Finset (Fin s)), f j, (mem_prodSubmonoid_iff f {i}).mpr ⟨1, by simp⟩⟩, ?_⟩
      simp [hfy i]
    · intro t _ hne
      exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp t.2))
    · intro hnot; exact absurd (Finset.mem_attach _ ⟨i, Finset.mem_singleton_self i⟩) hnot
  obtain ⟨β, hβ⟩ := h0 α hα_cocycle
  have h0eq : (0 : CechCo f N ∅) = LocalizedModule.mk y 1 := by
    rw [← cechCoboundary_empty f β, hβ ∅ Finset.card_empty, hα_empty]
  rw [← LocalizedModule.zero_mk (1 : prodSubmonoid f ∅), LocalizedModule.mk_eq] at h0eq
  rcases h0eq with ⟨⟨u_val, hu⟩, hk⟩
  rcases (mem_prodSubmonoid_iff f ∅).mp hu with ⟨k, rfl⟩
  simp only [Finset.prod_empty, one_pow, Submonoid.smul_def, one_smul, smul_zero] at hk
  exact hy_ne hk.symm

end CechModule

/-! ## Section 3: Universal Linear Independence over Regular Sequences -/

section RegularFreeness

/-- Recursive predicate expressing that `(θ 0, …, θ (k-1))` is a weakly regular sequence via
iterated ring quotients `R ⧸ Ideal.span {θ 0}`. -/
def IsSeqRegular {R : Type*} [CommRing R] : ∀ {k : ℕ}, (Fin k → R) → Prop
  | 0, _ => True
  | _ + 1, θ =>
      IsSMulRegular R (θ 0) ∧
      IsSeqRegular (fun i => Ideal.Quotient.mk (Ideal.span {θ 0}) (θ i.succ))

/-- Transfer `IsSeqRegular` along a ring equivalence. -/
lemma isSeqRegular_of_ringEquiv :
    ∀ (k : ℕ) {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {θ : Fin k → R},
      IsSeqRegular θ → IsSeqRegular (fun i => e (θ i)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ k ih =>
    intro R S _ _ e θ ⟨h0, htail⟩
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply e.symm.injective
      apply h0
      change θ 0 * e.symm x = θ 0 * e.symm y
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    · let ebar : (R ⧸ Ideal.span {θ 0}) ≃+* (S ⧸ Ideal.span {e (θ 0)}) :=
        Ideal.quotientEquiv (Ideal.span {θ 0}) (Ideal.span {e (θ 0)}) e
          (by rw [Ideal.map_span, Set.image_singleton]; rfl)
      have hcomm : ∀ i : Fin k,
          Ideal.Quotient.mk (Ideal.span {e (θ 0)}) (e (θ i.succ)) =
            ebar (Ideal.Quotient.mk (Ideal.span {θ 0}) (θ i.succ)) := fun _ => rfl
      have h1 := ih ebar htail
      simpa only [← hcomm] using h1

/-- Transfer `IsWeaklyRegular` along an `R`-linear equivalence of modules. -/
lemma isWeaklyRegular_of_linearEquiv {R : Type*} [CommRing R] :
    ∀ (l : List R) {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
      (M ≃ₗ[R] N) → IsWeaklyRegular M l → IsWeaklyRegular N l := by
  intro l
  induction l with
  | nil => intro M N _ _ _ _ _ _; simp
  | cons a t ih =>
    intro M N _ _ _ _ e h
    rw [isWeaklyRegular_cons_iff] at h ⊢
    refine ⟨fun x y hxy => e.symm.injective (h.1 (by
      change a • e.symm x = a • e.symm y
      apply e.injective
      rw [map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy)), ?_⟩
    let eq_q : QuotSMulTop a M ≃ₗ[R] QuotSMulTop a N :=
      Submodule.Quotient.equiv (a • (⊤ : Submodule R M)) (a • (⊤ : Submodule R N)) e (by
        ext y
        simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists,
          Submodule.mem_top, true_and]
        constructor
        · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨e m, (map_smul e a m).symm⟩
        · rintro ⟨n, rfl⟩
          exact ⟨a • e.symm n, ⟨e.symm n, rfl⟩, by simp only [map_smul, LinearEquiv.coe_coe, e.apply_symm_apply]⟩)
    exact ih eq_q h.2

/-- If each `θ i` is regular on `R ⧸ Ideal.span {θ j | j < i}`, then `IsSeqRegular θ`. -/
lemma isSeqRegular_of_prefix_regular :
    ∀ (k : ℕ) {R : Type*} [CommRing R] (θ : Fin k → R),
      (∀ i : Fin k, IsSMulRegular (R ⧸ Ideal.span { x | ∃ j : Fin k, j < i ∧ θ j = x }) (θ i)) →
      IsSeqRegular θ := by
  intro k
  induction k with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
    intro R _ θ hpref
    refine ⟨?_, ?_⟩
    · have h0 := hpref 0
      have hbot : Ideal.span { x : R | ∃ j : Fin (k + 1), j < 0 ∧ θ j = x } = ⊥ := by
        rw [Ideal.span_eq_bot]
        rintro _ ⟨j, hj, _⟩
        exact absurd hj (Fin.not_lt_zero j)
      intro x y hxy
      have hmk : Ideal.Quotient.mk (Ideal.span { x : R | ∃ j : Fin (k + 1), j < 0 ∧ θ j = x }) x =
          Ideal.Quotient.mk _ y := by
        apply h0
        change Ideal.Quotient.mk _ (θ 0 * x) = Ideal.Quotient.mk _ (θ 0 * y)
        exact congrArg _ hxy
      rw [Ideal.Quotient.eq, hbot, Ideal.mem_bot] at hmk
      exact sub_eq_zero.mp hmk
    · let I0 : Ideal R := Ideal.span {θ 0}
      refine ih (R := R ⧸ I0) (fun i => Ideal.Quotient.mk I0 (θ i.succ)) fun i => ?_
      let J : Ideal R := Ideal.span { x | ∃ j : Fin (k + 1), j < i.succ ∧ θ j = x }
      let Jbar : Ideal (R ⧸ I0) :=
        Ideal.span { y | ∃ j : Fin k, j < i ∧ Ideal.Quotient.mk I0 (θ j.succ) = y }
      have hI0_le_J : I0 ≤ J := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨0, Fin.succ_pos i, rfl⟩
      have hmap_eq : Ideal.map (Ideal.Quotient.mk I0) J = Jbar := by
        apply le_antisymm
        · rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          cases j using Fin.cases with
          | zero =>
            have h0 : Ideal.Quotient.mk I0 (θ 0) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [h0]
            exact Jbar.zero_mem
          | succ j' =>
            exact Ideal.subset_span ⟨j', Fin.succ_lt_succ_iff.mp hj, rfl⟩
        · rw [Ideal.span_le]
          rintro _ ⟨j, hj, rfl⟩
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, rfl⟩)
      let eQ : ((R ⧸ I0) ⧸ Jbar) ≃+* (R ⧸ J) :=
        (Ideal.quotEquivOfEq hmap_eq.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hI0_le_J)
      intro x y hxy
      apply eQ.injective
      apply hpref i.succ
      have hcompat : ∀ z : (R ⧸ I0) ⧸ Jbar,
          eQ ((Ideal.Quotient.mk I0 (θ i.succ)) • z) = θ i.succ • eQ z := fun z => by
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
        change Ideal.Quotient.mk J (θ i.succ * r) = θ i.succ • Ideal.Quotient.mk J r
        rfl
      dsimp only at hxy ⊢
      rw [← hcompat x, ← hcompat y, hxy]

/-- Also derive Mathlib's `IsWeaklyRegular R (List.ofFn θ)` from the prefix regularity condition. -/
lemma isWeaklyRegular_of_prefix_regular.{u} :
    ∀ (k : ℕ) {R : Type u} [CommRing R] (θ : Fin k → R),
      (∀ i : Fin k, IsSMulRegular (R ⧸ Ideal.span { x | ∃ j : Fin k, j < i ∧ θ j = x }) (θ i)) →
      IsWeaklyRegular R (List.ofFn θ) := by
  intro k
  induction k with
  | zero =>
    intro R _ θ _
    rw [List.ofFn_zero]
    simp
  | succ k ih =>
    intro R _ θ hpref
    rw [List.ofFn_succ, isWeaklyRegular_cons_iff]
    have h0_reg : IsSMulRegular R (θ 0) := by
      have h0 := hpref 0
      have hbot : Ideal.span { x : R | ∃ j : Fin (k + 1), j < 0 ∧ θ j = x } = ⊥ := by
        rw [Ideal.span_eq_bot]; rintro _ ⟨j, hj, _⟩; exact absurd hj (Fin.not_lt_zero j)
      intro x y hxy
      have hmk : Ideal.Quotient.mk (Ideal.span { x : R | ∃ j : Fin (k + 1), j < 0 ∧ θ j = x }) x =
          Ideal.Quotient.mk _ y := by
        apply h0
        change Ideal.Quotient.mk _ (θ 0 * x) = Ideal.Quotient.mk _ (θ 0 * y)
        exact congrArg _ hxy
      rw [Ideal.Quotient.eq, hbot, Ideal.mem_bot] at hmk
      exact sub_eq_zero.mp hmk
    refine ⟨h0_reg, ?_⟩
    let I0 : Ideal R := Ideal.span {θ 0}
    let e0 : (R ⧸ I0) ≃ₗ[R] QuotSMulTop (θ 0) R :=
      Submodule.quotEquivOfEq _ _ (by
        ext x
        simp only [I0, Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists,
          Submodule.mem_top, true_and, smul_eq_mul]
        exact ⟨fun ⟨b, hb⟩ => ⟨b, hb.symm⟩, fun ⟨b, hb⟩ => ⟨b, hb.symm⟩⟩)
    refine isWeaklyRegular_of_linearEquiv _ e0 ?_
    have hbar : IsWeaklyRegular (R ⧸ I0) (List.ofFn (fun i : Fin k => Ideal.Quotient.mk I0 (θ i.succ))) := by
      refine ih (R := R ⧸ I0) (fun i => Ideal.Quotient.mk I0 (θ i.succ)) fun i => ?_
      let J : Ideal R := Ideal.span { x | ∃ j : Fin (k + 1), j < i.succ ∧ θ j = x }
      let Jbar : Ideal (R ⧸ I0) :=
        Ideal.span { y | ∃ j : Fin k, j < i ∧ Ideal.Quotient.mk I0 (θ j.succ) = y }
      have hI0_le_J : I0 ≤ J := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨0, Fin.succ_pos i, rfl⟩
      have hmap_eq : Ideal.map (Ideal.Quotient.mk I0) J = Jbar := by
        apply le_antisymm
        · rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          cases j using Fin.cases with
          | zero =>
            have h0 : Ideal.Quotient.mk I0 (θ 0) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            rw [h0]
            exact Jbar.zero_mem
          | succ j' =>
            exact Ideal.subset_span ⟨j', Fin.succ_lt_succ_iff.mp hj, rfl⟩
        · rw [Ideal.span_le]
          rintro _ ⟨j, hj, rfl⟩
          exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, rfl⟩)
      let eQ : ((R ⧸ I0) ⧸ Jbar) ≃+* (R ⧸ J) :=
        (Ideal.quotEquivOfEq hmap_eq.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hI0_le_J)
      intro x y hxy
      apply eQ.injective
      apply hpref i.succ
      have hcompat : ∀ z : (R ⧸ I0) ⧸ Jbar,
          eQ ((Ideal.Quotient.mk I0 (θ i.succ)) • z) = θ i.succ • eQ z := fun z => by
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective w
        change Ideal.Quotient.mk J (θ i.succ * r) = θ i.succ • Ideal.Quotient.mk J r
        rfl
      dsimp only at hxy ⊢
      rw [← hcompat x, ← hcompat y, hxy]
    have hmap_list : List.ofFn (fun i : Fin k => Ideal.Quotient.mk I0 (θ i.succ)) =
        (List.ofFn (fun i : Fin k => θ i.succ)).map (Ideal.Quotient.mk I0) := by
      rw [List.map_ofFn]; rfl
    rw [hmap_list] at hbar
    have hbase : ∀ (l : List R) (M : Type u) [AddCommGroup M] [Module (R ⧸ I0) M] [Module R M]
        [IsScalarTower R (R ⧸ I0) M],
        IsWeaklyRegular M (l.map (Ideal.Quotient.mk I0)) → IsWeaklyRegular M l := by
      intro l
      induction l with
      | nil => intro M _ _ _ _ _; simp
      | cons a t ihl =>
        intro M _ _ _ _ h
        rw [List.map_cons, isWeaklyRegular_cons_iff] at h
        rw [isWeaklyRegular_cons_iff]
        refine ⟨fun m₁ m₂ hm => h.1 (by
          dsimp only at hm ⊢
          rwa [← algebraMap_smul (R ⧸ I0) a m₁, ← algebraMap_smul (R ⧸ I0) a m₂] at hm), ?_⟩
        have hadd_eq : (Ideal.Quotient.mk I0 a • (⊤ : Submodule (R ⧸ I0) M)).toAddSubgroup =
            (a • (⊤ : Submodule R M)).toAddSubgroup := by
          ext m
          simp only [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
            Submodule.mem_top, true_and]
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨x, (algebraMap_smul (R ⧸ I0) a x).symm⟩
          · rintro ⟨x, rfl⟩; exact ⟨x, algebraMap_smul (R ⧸ I0) a x⟩
        let eM_add : QuotSMulTop (Ideal.Quotient.mk I0 a) M ≃+ QuotSMulTop a M :=
          QuotientAddGroup.quotientAddEquivOfEq hadd_eq
        let eM : QuotSMulTop (Ideal.Quotient.mk I0 a) M ≃ₗ[R] QuotSMulTop a M :=
          { eM_add with
            map_smul' := fun r z => by
              obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
              rfl }
        exact isWeaklyRegular_of_linearEquiv _ eM (ihl (QuotSMulTop (Ideal.Quotient.mk I0 a) M) h.2)
    exact hbase (List.ofFn (fun i : Fin k => θ i.succ)) (R ⧸ I0) hbar

/-- If `θ : Fin k → R` satisfies `IsSeqRegular θ` in a commutative `K`-algebra `R` and
`e : Fin r → R` is `K`-linearly independent modulo `Ideal.span (Set.range θ)`, then the
`MvPolynomial (Fin k) K`-linear map `p ↦ ∑ j, aeval θ (p j) * e j` is injective. -/
theorem aeval_linearIndependent_of_isSeqRegular {K : Type*} [Field K] :
    ∀ (k : ℕ) {R : Type*} [CommRing R] [Algebra K R] {r : ℕ}
      (θ : Fin k → R) (e : Fin r → R),
      IsSeqRegular θ →
      LinearIndependent K (fun j : Fin r => Ideal.Quotient.mk (Ideal.span (Set.range θ)) (e j)) →
      ∀ p : Fin r → MvPolynomial (Fin k) K,
        (∑ j : Fin r, MvPolynomial.aeval θ (p j) * e j) = 0 → p = 0 := by
  intro k
  induction k with
  | zero =>
    intro R _ _ r θ e _ hli p hp
    let c : Fin r → K := fun j => MvPolynomial.coeff 0 (p j)
    have hp_eq : ∀ j : Fin r, p j = MvPolynomial.C (c j) := fun j => by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      simp [c, MvPolynomial.coeff_C]
    have hsum : ∑ j : Fin r, c j • Ideal.Quotient.mk (Ideal.span (Set.range θ)) (e j) = 0 := by
      have h1 : Ideal.Quotient.mk (Ideal.span (Set.range θ))
          (∑ j : Fin r, MvPolynomial.aeval θ (p j) * e j) = 0 := by
        rw [hp, map_zero]
      rw [map_sum] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hp_eq j, MvPolynomial.aeval_C, Algebra.smul_def, map_mul]
      rfl
    have hc0 : ∀ j : Fin r, c j = 0 := Fintype.linearIndependent_iff.mp hli c hsum
    funext j
    change p j = 0
    rw [hp_eq j, hc0 j, map_zero]
  | succ k ih =>
    intro R _ _ r θ e ⟨hθ0_reg, htail_reg⟩ hli p hp
    let I0 : Ideal R := Ideal.span {θ 0}
    let Rbar := R ⧸ I0
    let mk0 : R →ₐ[K] Rbar := Ideal.Quotient.mkₐ K I0
    let θ_tail : Fin k → Rbar := fun i => mk0 (θ i.succ)
    let e_bar : Fin r → Rbar := fun j => mk0 (e j)
    -- Show `e_bar` is `K`-linearly independent mod `Ideal.span (Set.range θ_tail)`!
    have hI0_le : I0 ≤ Ideal.span (Set.range θ) := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hmap_span : Ideal.map (Ideal.Quotient.mk I0) (Ideal.span (Set.range θ)) =
        Ideal.span (Set.range θ_tail) := by
      apply le_antisymm
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        cases i using Fin.cases with
        | zero =>
          have h0 : Ideal.Quotient.mk I0 (θ 0) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [h0]
          exact Ideal.zero_mem _
        | succ i' => exact Ideal.subset_span ⟨i', rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i.succ, rfl⟩)
    let eQ : (Rbar ⧸ Ideal.span (Set.range θ_tail)) ≃+* (R ⧸ Ideal.span (Set.range θ)) :=
      (Ideal.quotEquivOfEq hmap_span.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hI0_le)
    have hli_bar : LinearIndependent K
        (fun j : Fin r => Ideal.Quotient.mk (Ideal.span (Set.range θ_tail)) (e_bar j)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ j : Fin r, c j • Ideal.Quotient.mk (Ideal.span (Set.range θ)) (e j) = 0 := by
        have h1 : eQ (∑ j : Fin r, c j • Ideal.Quotient.mk (Ideal.span (Set.range θ_tail)) (e_bar j)) = 0 := by
          rw [hc, map_zero]
        rw [map_sum] at h1
        convert h1 using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsmul_rhs : c j • Ideal.Quotient.mk (Ideal.span (Set.range θ_tail)) (e_bar j) =
            Ideal.Quotient.mk (Ideal.span (Set.range θ_tail)) (mk0 (algebraMap K R (c j))) *
              Ideal.Quotient.mk (Ideal.span (Set.range θ_tail)) (e_bar j) :=
          Algebra.smul_def (c j) (Ideal.Quotient.mk (Ideal.span (Set.range θ_tail)) (e_bar j))
        rw [Algebra.smul_def, hsmul_rhs, map_mul]
        rfl
      exact Fintype.linearIndependent_iff.mp hli c hc'
    let e_succ : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin k) K) :=
      MvPolynomial.finSuccEquiv K k
    let P : Fin r → Polynomial (MvPolynomial (Fin k) K) := fun j => e_succ (p j)
    have haeval_eval₂ : ∀ f : Polynomial (MvPolynomial (Fin k) K),
        MvPolynomial.aeval θ (e_succ.symm f) =
          Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin k => θ i.succ)).toRingHom (θ 0) f := by
      intro f
      refine Polynomial.induction_on' f (fun a b ha hb => by simp [map_add, ha, hb]) (fun n a => ?_)
      rw [Polynomial.eval₂_monomial]
      have hmon : e_succ.symm (Polynomial.monomial n a) =
          MvPolynomial.rename Fin.succ a * MvPolynomial.X 0 ^ n := by
        apply e_succ.injective
        rw [e_succ.apply_symm_apply, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
        have hren : e_succ (MvPolynomial.rename Fin.succ a) = Polynomial.C a := by
          refine MvPolynomial.induction_on (motive := fun a => e_succ (MvPolynomial.rename Fin.succ a) = Polynomial.C a)
            a ?_ ?_ ?_
          · intro c
            rw [MvPolynomial.rename_C, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
            rfl
          · intro u v hu hv
            rw [map_add, map_add, hu, hv, map_add]
          · intro u i hu
            rw [map_mul, MvPolynomial.rename_X, map_mul, hu, MvPolynomial.finSuccEquiv_X_succ, map_mul]
        rw [hren, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hmon, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
      rfl
    by_contra hp_ne
    have hP_ne : ∃ j : Fin r, P j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hp_ne; funext j
      exact e_succ.injective (by change P j = e_succ 0; rw [map_zero]; exact hall j)
    have hex_v : ∃ v : ℕ, ∃ j : Fin r, (P j).coeff v ≠ 0 := by
      obtain ⟨j, hj⟩ := hP_ne
      by_contra hall; push Not at hall
      exact hj (Polynomial.ext fun v => hall v j)
    let v : ℕ := Nat.find hex_v
    have hv_ex : ∃ j : Fin r, (P j).coeff v ≠ 0 := Nat.find_spec hex_v
    have hv_min : ∀ n < v, ∀ j : Fin r, (P j).coeff n = 0 := fun n hn j => by
      have hnot := Nat.find_min hex_v hn
      push Not at hnot
      exact hnot j
    let Q : Fin r → Polynomial (MvPolynomial (Fin k) K) := fun j =>
      ∑ m ∈ Finset.range ((P j).natDegree + 1),
        Polynomial.C ((P j).coeff (m + v)) * Polynomial.X ^ m
    have hQ_coeff : ∀ (j : Fin r) (m : ℕ), (Q j).coeff m = (P j).coeff (m + v) := fun j m => by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hm : m < (P j).natDegree + 1
      · rw [Finset.sum_eq_single m]
        · simp
        · intro i _ him; exact if_neg (Ne.symm him)
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      · rw [Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega)]
        symm
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP_eq : ∀ j : Fin r, P j = Polynomial.X ^ v * Q j := fun j => by
      apply Polynomial.ext
      intro n
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hvn : v ≤ n
      · rw [if_pos hvn, hQ_coeff, Nat.sub_add_cancel hvn]
      · rw [if_neg hvn]
        exact hv_min n (by omega) j
    have hsum_Q : ∑ j : Fin r,
        Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin k => θ i.succ)).toRingHom (θ 0) (Q j) * e j = 0 := by
      have hpow_reg : IsSMulRegular R ((θ 0) ^ v) := hθ0_reg.pow v
      apply isSMulRegular_eq_zero hpow_reg
      change (θ 0) ^ v * _ = 0
      rw [Finset.mul_sum]
      convert hp using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : p j = e_succ.symm (P j) := (e_succ.symm_apply_apply (p j)).symm
      rw [h1, haeval_eval₂, hP_eq j, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      ring
    have hmk_eval : ∀ f : Polynomial (MvPolynomial (Fin k) K),
        mk0 (Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin k => θ i.succ)).toRingHom (θ 0) f) =
          MvPolynomial.aeval θ_tail (f.coeff 0) := by
      intro f
      refine Polynomial.induction_on' f
        (fun a b ha hb => by rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.coeff_add, map_add])
        (fun n a => ?_)
      rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.coeff_monomial]
      cases n with
      | zero =>
        simp only [pow_zero, mul_one, ite_true]
        change mk0 (MvPolynomial.aeval (fun i : Fin k => θ i.succ) a) = MvPolynomial.aeval θ_tail a
        rw [← MvPolynomial.comp_aeval_apply]
      | succ n =>
        have h0 : mk0 (θ 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        simp [h0]
    have hsum_bar : ∑ j : Fin r, MvPolynomial.aeval θ_tail ((Q j).coeff 0) * e_bar j = 0 := by
      have h1 : mk0 (∑ j : Fin r,
          Polynomial.eval₂ (MvPolynomial.aeval (fun i : Fin k => θ i.succ)).toRingHom (θ 0) (Q j) * e j) = 0 := by
        rw [hsum_Q, map_zero]
      rw [map_sum] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hmk_eval]
    have hQ0 := ih (R := Rbar) θ_tail e_bar htail_reg hli_bar (fun j => (Q j).coeff 0) hsum_bar
    obtain ⟨j, hj⟩ := hv_ex
    have h0 := congrFun hQ0 j
    rw [hQ_coeff j 0, zero_add] at h0
    exact hj h0

end RegularFreeness

end MO167385

end GradedCech

section FieldCase

open scoped BigOperators Classical Pointwise
open Ideal RingTheory.Sequence OMA.S_mo_167385

namespace MO167385

/-! ## Section 1: Krull Dimension Upper Bound `ringKrullDim (AddMonoidAlgebra K M) ≤ d` -/

/-- The Krull dimension of `AddMonoidAlgebra K M` for a finitely generated submonoid
`M ≤ (Fin d → ℤ)` over a field `K` is at most `d`. -/
lemma ringKrullDim_addMonoidAlgebra_le.{u_k} (K : Type u_k) [Field K] {d : ℕ}
    (M : AddSubmonoid (Fin d → ℤ))
    (hfg : ∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M) :
    ringKrullDim (AddMonoidAlgebra K M) ≤ (d : WithBot ℕ∞) := by
  let R := AddMonoidAlgebra K M
  obtain ⟨gens, hgens⟩ := hfg
  -- `R` is a finitely generated `K`-algebra.
  have hft : Algebra.FiniteType K R := by
    let s := gens.card
    let eFin : Fin s ≃ gens := gens.equivFin.symm
    let genVal : Fin s → M := fun i => ⟨(eFin i).1, hgens ▸ AddSubmonoid.subset_closure (eFin i).2⟩
    let φ : MvPolynomial (Fin s) K →ₐ[K] R :=
      MvPolynomial.aeval (fun i : Fin s => AddMonoidAlgebra.single (genVal i) (1 : K))
    have hsurj : Function.Surjective φ := by
      intro f
      refine AddMonoidAlgebra.induction_linear f ⟨0, map_zero _⟩
        (fun _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂]⟩) (fun m c => ?_)
      have hm_cl : m.1 ∈ AddSubmonoid.closure (gens : Set (Fin d → ℤ)) := hgens.symm ▸ m.2
      have hex_mon : ∀ (x : Fin d → ℤ) (hx : x ∈ AddSubmonoid.closure (gens : Set (Fin d → ℤ))),
          ∃ q : MvPolynomial (Fin s) K, φ q = AddMonoidAlgebra.single ⟨x, hgens ▸ hx⟩ (1 : K) := by
        intro x hx
        refine AddSubmonoid.closure_induction (motive := fun x hx =>
          ∃ q : MvPolynomial (Fin s) K, φ q = AddMonoidAlgebra.single ⟨x, hgens ▸ hx⟩ (1 : K))
          ?_ ?_ ?_ hx
        · intro g₀ hg₀
          refine ⟨MvPolynomial.X (eFin.symm ⟨g₀, hg₀⟩), ?_⟩
          simp only [φ, MvPolynomial.aeval_X, genVal]
          congr 1; apply Subtype.ext
          exact congrArg (fun x : gens => x.1) (eFin.apply_symm_apply ⟨g₀, hg₀⟩)
        · exact ⟨1, by simp [φ]; rfl⟩
        · rintro x₁ x₂ hx₁ hx₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
          refine ⟨q₁ * q₂, ?_⟩
          rw [map_mul, hq₁, hq₂, AddMonoidAlgebra.single_mul_single, mul_one]; rfl
      obtain ⟨q, hq⟩ := hex_mon m.1 hm_cl
      refine ⟨MvPolynomial.C c * q, ?_⟩
      rw [map_mul, hq, MvPolynomial.aeval_C]
      change AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m 1 = AddMonoidAlgebra.single m c
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    exact Algebra.FiniteType.of_surjective φ hsurj
  have hnt : Nontrivial R := ⟨⟨AddMonoidAlgebra.single 0 1, 0, fun h => by
    have := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff h)) 0
    simp [AddMonoidAlgebra.coeff_single] at this⟩⟩
  -- Apply Noether Normalization to get an injective integral `g : MvPolynomial (Fin r) K →ₐ[K] R`!
  obtain ⟨r, g, hg_inj, hg_int⟩ := exists_integral_inj_algHom_of_fg K R
  -- Step 1: `ringKrullDim R ≤ ringKrullDim (MvPolynomial (Fin r) K) = r`.
  have hdim_le_r : ringKrullDim R ≤ (r : WithBot ℕ∞) := by
    have hle_mv : ringKrullDim R ≤ ringKrullDim (MvPolynomial (Fin r) K) := by
      let algG : Algebra (MvPolynomial (Fin r) K) R := g.toRingHom.toAlgebra
      have hintG : @Algebra.IsIntegral (MvPolynomial (Fin r) K) R _ _ algG := by
        let _ := algG
        exact ⟨fun x => hg_int x⟩
      rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
      refine iSup_le fun s => ?_
      let f : Fin (s.length + 1) → PrimeSpectrum (MvPolynomial (Fin r) K) :=
        fun i => ⟨Ideal.comap g.toRingHom (s i).asIdeal, Ideal.comap_isPrime _ _⟩
      have hf_strict : StrictMono f := fun i j hij => by
        let _ := algG
        have _ := hintG
        exact Ideal.IsIntegral.comap_lt_comap (s.strictMono hij)
      let s' : LTSeries (PrimeSpectrum (MvPolynomial (Fin r) K)) :=
        ⟨s.length, f, fun i => hf_strict i.castSucc_lt_succ⟩
      exact le_iSup (fun t : LTSeries (PrimeSpectrum (MvPolynomial (Fin r) K)) => (t.length : WithBot ℕ∞)) s'
    have hmv : ringKrullDim (MvPolynomial (Fin r) K) = (r : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_isField (Field.toIsField K),
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hle_mv.trans (le_of_eq hmv)
  -- Step 2: Embed `R` into `L := FractionRing (MvPolynomial (Fin d) K)` and compare `trdeg` to get `r ≤ d`!
  let A := MvPolynomial (Fin d) K
  let L := FractionRing A
  have hX_ne : ∀ j : Fin d, algebraMap A L (MvPolynomial.X j) ≠ 0 := fun j h0 => by
    have hX0 : (MvPolynomial.X j : A) = 0 :=
      (IsFractionRing.injective A L) (by rwa [map_zero])
    exact MvPolynomial.X_ne_zero j hX0
  let u : Fin d → Lˣ := fun j => Units.mk0 (algebraMap A L (MvPolynomial.X j)) (hX_ne j)
  let expHom : Multiplicative M →* L :=
    { toFun := fun m => ∏ j : Fin d, ((u j ^ ((Multiplicative.toAdd m).1 j) : Lˣ) : L)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        change ((u j ^ ((Multiplicative.toAdd a).1 j + (Multiplicative.toAdd b).1 j) : Lˣ) : L) = _
        rw [zpow_add, Units.val_mul] }
  let ψ_ring : R →+* L :=
    AddMonoidAlgebra.liftNCRingHom (algebraMap K L) expHom (fun _ _ => mul_comm _ _)
  let ψ : R →ₐ[K] L :=
    { ψ_ring with
      commutes' := fun c => by
        change AddMonoidAlgebra.liftNC (algebraMap K L).toAddMonoidHom expHom
          (AddMonoidAlgebra.single 0 c) = algebraMap K L c
        rw [AddMonoidAlgebra.liftNC_single]
        simp [expHom] }
  have hψ_single : ∀ (m : M) (c : K),
      ψ (AddMonoidAlgebra.single m c) = algebraMap K L c * ∏ j : Fin d, ((u j ^ (m.1 j) : Lˣ) : L) := by
    intro m c
    change AddMonoidAlgebra.liftNC (algebraMap K L).toAddMonoidHom expHom
      (AddMonoidAlgebra.single m c) = _
    rw [AddMonoidAlgebra.liftNC_single]; rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    let v : Fin d → ℕ := fun j => f.coeff.support.sup fun m => (m.1 j).natAbs
    let shift : L := ∏ j : Fin d, ((u j ^ (v j : ℤ) : Lˣ) : L)
    have hshift_ne : shift ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Units.ne_zero _
    let poly : A := ∑ m ∈ f.coeff.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (m.1 j + (v j : ℤ)).toNat) (f.coeff m)
    have hpoly_eq : algebraMap A L poly = shift * ψ f := by
      have hf_sum : f = ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
        rw [addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
        by_cases hm : m ∈ f.coeff.support
        · rw [Finset.sum_eq_single m]
          · simp [AddMonoidAlgebra.coeff_single]
          · intro m' _ hne; rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hne.symm
          · intro hnot; exact absurd hm hnot
        · rw [Finset.sum_eq_zero fun m' hm' => by
            rw [AddMonoidAlgebra.coeff_single]
            exact Finsupp.single_eq_of_ne (fun h => hm (h ▸ hm'))]
          exact Finsupp.notMem_support_iff.mp hm
      conv_rhs => rw [hf_sum, map_sum, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hψ_single, MvPolynomial.monomial_eq, map_mul,
        Finsupp.prod_fintype _ _ (fun _ => by simp), map_prod]
      have hC : algebraMap A L (MvPolynomial.C (f.coeff m)) = algebraMap K L (f.coeff m) :=
        IsScalarTower.algebraMap_apply K A L (f.coeff m)
      rw [hC, mul_left_comm]
      congr 1
      simp only [shift, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hnn : 0 ≤ m.1 j + (v j : ℤ) := by
        have hle : (m.1 j).natAbs ≤ v j := Finset.le_sup (f := fun m : M => (m.1 j).natAbs) hm
        have habs : -(m.1 j) ≤ ((m.1 j).natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact neg_le_abs _
        omega
      have hnat : ((m.1 j + (v j : ℤ)).toNat : ℤ) = (v j : ℤ) + m.1 j := by
        rw [Int.toNat_of_nonneg hnn, add_comm]
      change algebraMap A L (MvPolynomial.X j ^ (m.1 j + (v j : ℤ)).toNat) =
        ((u j ^ (v j : ℤ) : Lˣ) : L) * ((u j ^ (m.1 j) : Lˣ) : L)
      rw [map_pow, ← Units.val_mul, ← zpow_add, ← hnat, zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    have hpoly0 : poly = 0 := IsFractionRing.injective A L (by rw [hpoly_eq, hf, mul_zero, map_zero])
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hm : m ∈ f.coeff.support
    · have hcoeff0 : MvPolynomial.coeff
          (Finsupp.equivFunOnFinite.symm fun j => (m.1 j + (v j : ℤ)).toNat) poly = 0 := by
        rw [hpoly0, MvPolynomial.coeff_zero]
      have hcoeff_finset_sum : ∀ (t : Finset M) (F : M → A) (e : Fin d →₀ ℕ),
          MvPolynomial.coeff e (∑ x ∈ t, F x) = ∑ x ∈ t, MvPolynomial.coeff e (F x) := fun t F e => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MvPolynomial.coeff_add, ih]
      dsimp only [poly] at hcoeff0
      rw [hcoeff_finset_sum] at hcoeff0
      simp only [MvPolynomial.coeff_monomial] at hcoeff0
      rw [Finset.sum_eq_single m] at hcoeff0
      · simpa using hcoeff0
      · intro m' hm' hne
        refine if_neg fun heq => hne (Subtype.ext ?_)
        funext j
        have hj := congrFun (congrArg Finsupp.equivFunOnFinite heq) j
        simp only [Equiv.apply_symm_apply] at hj
        have h1 : 0 ≤ m'.1 j + (v j : ℤ) := by
          have hle : (m'.1 j).natAbs ≤ v j := Finset.le_sup (f := fun m : M => (m.1 j).natAbs) hm'
          have habs : -(m'.1 j) ≤ ((m'.1 j).natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact neg_le_abs _
          omega
        have h2 : 0 ≤ m.1 j + (v j : ℤ) := by
          have hle : (m.1 j).natAbs ≤ v j := Finset.le_sup (f := fun m : M => (m.1 j).natAbs) hm
          have habs : -(m.1 j) ≤ ((m.1 j).natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact neg_le_abs _
          omega
        have hz : ((m'.1 j + (v j : ℤ)).toNat : ℤ) = ((m.1 j + (v j : ℤ)).toNat : ℤ) := by
          exact_mod_cast hj
        rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at hz
        omega
      · intro hnot; exact absurd hm hnot
    · exact Finsupp.notMem_support_iff.mp hm
  -- Now compare `ULift (Fin r)` algebraic independence and `ULift (Fin d)` transcendence basis in `L`!
  let x_ind : ULift.{u_k} (Fin r) → L := fun i => (ψ.comp g) (MvPolynomial.X i.down)
  have hx_ind : AlgebraicIndependent K x_ind := by
    rw [algebraicIndependent_iff]
    intro p hp
    let e_ul : ULift.{u_k} (Fin r) ≃ Fin r := Equiv.ulift
    have hcomp : MvPolynomial.aeval x_ind p = (ψ.comp g) (MvPolynomial.rename e_ul p) := by
      refine MvPolynomial.induction_on
        (motive := fun q => MvPolynomial.aeval x_ind q = (ψ.comp g) (MvPolynomial.rename e_ul q))
        p (fun c => by simp)
        (fun p₁ p₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
        (fun p₁ i h₁ => by
          rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.aeval_X, MvPolynomial.rename_X]; rfl)
    rw [hcomp] at hp
    have hren0 : MvPolynomial.rename e_ul p = 0 :=
      (hψ_inj.comp hg_inj) (by change (ψ.comp g) _ = (ψ.comp g) 0; rw [hp, map_zero])
    exact MvPolynomial.rename_injective e_ul e_ul.injective (by rw [hren0, map_zero])
  let y_bas : ULift.{u_k} (Fin d) → L := fun j => algebraMap A L (MvPolynomial.X j.down)
  have hy_ind : AlgebraicIndependent K y_bas := by
    rw [algebraicIndependent_iff]
    intro p hp
    let e_ul : ULift.{u_k} (Fin d) ≃ Fin d := Equiv.ulift
    have hcomp : MvPolynomial.aeval y_bas p = algebraMap A L (MvPolynomial.rename e_ul p) := by
      refine MvPolynomial.induction_on
        (motive := fun q => MvPolynomial.aeval y_bas q = algebraMap A L (MvPolynomial.rename e_ul q))
        p (fun c => by
          rw [MvPolynomial.aeval_C, MvPolynomial.rename_C, IsScalarTower.algebraMap_apply K A L]; rfl)
        (fun p₁ p₂ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂])
        (fun p₁ i h₁ => by
          rw [map_mul, map_mul, map_mul, h₁, MvPolynomial.aeval_X, MvPolynomial.rename_X]; rfl)
    rw [hcomp] at hp
    have hren0 : MvPolynomial.rename e_ul p = 0 :=
      (IsFractionRing.injective A L) (by rw [hp, map_zero])
    exact MvPolynomial.rename_injective e_ul e_ul.injective (by rw [hren0, map_zero])
  have hy_tb : IsTranscendenceBasis K y_bas := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨hy_ind, ?_⟩
    -- Every `z ∈ L = FractionRing A` is algebraic over `Algebra.adjoin K (Set.range y_bas)`!
    let S := Algebra.adjoin K (Set.range y_bas)
    have hrange_le : ∀ a : A, algebraMap A L a ∈ S := fun a => by
      refine MvPolynomial.induction_on (motive := fun q => algebraMap A L q ∈ S) a
        (fun c => by
          change algebraMap A L (algebraMap K A c) ∈ S
          rw [← IsScalarTower.algebraMap_apply K A L]; exact S.algebraMap_mem c)
        (fun u v hu hv => by rw [map_add]; exact S.add_mem hu hv)
        (fun u j hu => by rw [map_mul]; exact S.mul_mem hu (Algebra.subset_adjoin ⟨ULift.up j, rfl⟩))
    refine ⟨fun z => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    let p : Polynomial S :=
      Polynomial.C ⟨algebraMap A L b, hrange_le b⟩ * Polynomial.X -
      Polynomial.C ⟨algebraMap A L a, hrange_le a⟩
    have hp_ne : p ≠ 0 := fun h0 => by
      have hc := congrArg (fun f => f.coeff 1) h0
      simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
        Polynomial.coeff_zero, if_pos trivial, if_neg Nat.one_ne_zero, sub_zero] at hc
      have hb0 : algebraMap A L b = 0 := congrArg Subtype.val hc
      exact hb_ne (IsFractionRing.injective A L (by rw [hb0, map_zero]))
    refine ⟨p, hp_ne, ?_⟩
    simp only [p, Polynomial.aeval_sub, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change algebraMap A L b * (algebraMap A L a / algebraMap A L b) - algebraMap A L a = 0
    have hbL : algebraMap A L b ≠ 0 := fun h => hb_ne (IsFractionRing.injective A L (by rw [h, map_zero]))
    rw [mul_div_cancel₀ _ hbL, sub_self]
  have hle_card : Cardinal.mk (ULift.{u_k} (Fin r)) ≤ Cardinal.mk (ULift.{u_k} (Fin d)) := by
    calc Cardinal.mk (ULift.{u_k} (Fin r)) ≤ Algebra.trdeg K L := hx_ind.cardinalMk_le_trdeg
      _ = Cardinal.mk (ULift.{u_k} (Fin d)) := hy_tb.cardinalMk_eq_trdeg.symm
  have hr_le_d : r ≤ d := by
    simp only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin] at hle_card
    exact_mod_cast hle_card
  exact hdim_le_r.trans (by exact_mod_cast hr_le_d)

/-! ## Section 2: Čech Exactness of `AddMonoidAlgebra K M` Below Dimension `d` -/

/-- Exactness of the Čech complex `C^•(X^{m_0}, …, X^{m_{s-1}}; AddMonoidAlgebra K M)`
in every degree `p < d`, bridged from `CechShelling.cech_graded_exact`. -/
lemma cechExactAt_monoidAlgebra {K : Type*} [Field K] {d s : ℕ} (hd : 1 ≤ d)
    (M : AddSubmonoid (Fin d → ℤ))
    (m_gen : Fin s → M)
    (gensQ : Fin s → (Fin d → ℚ))
    (hgensQ_eq : ∀ i j, gensQ i j = ((m_gen i).1 j : ℚ))
    (hne : ∀ i, gensQ i ≠ 0)
    (hpointed : ∀ x, InCone gensQ x → InCone gensQ (-x) → x = 0)
    (hfull : Submodule.span ℚ (Set.range gensQ) = ⊤)
    (hmem_cone : ∀ x : Fin d → ℤ, x ∈ M ↔ InCone gensQ (fun j => (x j : ℚ)))
    (F : FacetData gensQ) {p : ℕ} (hp : p < d) :
    CechExactAt (fun i : Fin s => AddMonoidAlgebra.single (m_gen i) (1 : K))
      (AddMonoidAlgebra K M) p := by
  let R := AddMonoidAlgebra K M
  let f : Fin s → R := fun i => AddMonoidAlgebra.single (m_gen i) (1 : K)
  let L := AddMonoidAlgebra K (Fin d → ℤ)
  let embM : R →+* L := AddMonoidAlgebra.mapDomainRingHom K M.subtype
  have hembM_single : ∀ (m : M) (c : K),
      embM (AddMonoidAlgebra.single m c) = AddMonoidAlgebra.single m.1 c := fun m c => by
    simp [embM, AddMonoidAlgebra.mapDomainRingHom]
  have hcoeff_embM : ∀ (g : R) (u : Fin d → ℤ),
      (embM g).coeff u = if h : u ∈ M then g.coeff ⟨u, h⟩ else 0 := fun g u => by
    refine AddMonoidAlgebra.induction_linear g
      (by rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; split_ifs <;> rfl)
      (fun x y hx hy => by
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
        split_ifs <;> simp)
      (fun m c => ?_)
    rw [hembM_single, AddMonoidAlgebra.coeff_single]
    by_cases hmu : m.1 = u
    · subst hmu
      rw [dif_pos m.2, Finsupp.single_eq_same, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hmu)]
      split_ifs with hu
      · rw [AddMonoidAlgebra.coeff_single]
        exact (Finsupp.single_eq_of_ne fun heq => hmu (congrArg Subtype.val heq).symm).symm
      · rfl
  have hembM_inj : Function.Injective embM := fun g₁ g₂ h => by
    apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
    have hm := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff h)) m.1
    simpa only [hcoeff_embM, dif_pos m.2] using hm
  -- Give `L` its `R`-module structure via `embM`.
  let algRL : Algebra R L := embM.toAlgebra
  have hprod_f : ∀ I : Finset (Fin s),
      ∏ i ∈ I, f i = AddMonoidAlgebra.single (∑ i ∈ I, m_gen i) (1 : K) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp; rfl
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      simp only [f]
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have hpow_prod_f : ∀ (I : Finset (Fin s)) (k : ℕ),
      (∏ i ∈ I, f i) ^ k = AddMonoidAlgebra.single (k • ∑ i ∈ I, m_gen i) (1 : K) := by
    intro I k
    rw [hprod_f I]
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
  -- Define `embedLoc I : CechCo f R I →ₗ[R] L` via `IsLocalizedModule.lift`!
  let _ := algRL
  let embM_lin : R →ₗ[R] L :=
    { toFun := embM
      map_add' := map_add embM
      map_smul' := fun r x => map_mul embM r x }
  have hembedLoc_units : ∀ (I : Finset (Fin s)) (x : prodSubmonoid f I),
      IsUnit (algebraMap R (Module.End R L) x.1) := by
    intro I
    rintro ⟨a, ha⟩
    rcases (mem_prodSubmonoid_iff f I).mp ha with ⟨k, rfl⟩
    have huL : IsUnit (embM ((∏ i ∈ I, f i) ^ k)) := by
      rw [hpow_prod_f I k, hembM_single]
      refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) 1, ?_⟩
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
    have hlmul : algebraMap R (Module.End R L) ((∏ i ∈ I, f i) ^ k) =
        Algebra.lmul R L (embM ((∏ i ∈ I, f i) ^ k)) := by
      ext x; rfl
    rw [hlmul]
    exact huL.map (Algebra.lmul R L)
  let embedLoc : ∀ I : Finset (Fin s), CechCo f R I →ₗ[R] L := fun I =>
    IsLocalizedModule.lift (prodSubmonoid f I)
      (LocalizedModule.mkLinearMap (prodSubmonoid f I) R)
      embM_lin
      (hembedLoc_units I)
  have hembedLoc_mk : ∀ (I : Finset (Fin s)) (g : R) (k : ℕ),
      embedLoc I (LocalizedModule.mk g ⟨(∏ i ∈ I, f i) ^ k, (mem_prodSubmonoid_iff f I).mpr ⟨k, rfl⟩⟩) =
        AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) (1 : K) * embM g := by
    intro I g k
    let sI : prodSubmonoid f I := ⟨(∏ i ∈ I, f i) ^ k, (mem_prodSubmonoid_iff f I).mpr ⟨k, rfl⟩⟩
    have hsI_emb : embM sI.1 = AddMonoidAlgebra.single ((k • ∑ i ∈ I, m_gen i).1) (1 : K) := by
      simp only [sI, hpow_prod_f, hembM_single]
    have hmul : embM sI.1 * embedLoc I (LocalizedModule.mk g sI) = embM g := by
      change sI.1 • embedLoc I (LocalizedModule.mk g sI) = embM g
      rw [← map_smul, LocalizedModule.smul'_mk]
      have hcancel : LocalizedModule.mk (sI.1 • g) sI = LocalizedModule.mk g 1 := by
        rw [LocalizedModule.mk_eq]; refine ⟨1, ?_⟩; simp [Submonoid.smul_def]
      rw [hcancel]
      have hcomp := IsLocalizedModule.lift_comp (prodSubmonoid f I)
        (LocalizedModule.mkLinearMap (prodSubmonoid f I) R) embM_lin (hembedLoc_units I)
      exact LinearMap.congr_fun hcomp g
    calc embedLoc I (LocalizedModule.mk g sI)
        = (AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) (1 : K) * embM sI.1) *
            embedLoc I (LocalizedModule.mk g sI) := by
            rw [hsI_emb, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
            change _ = (1 : L) * _; rw [one_mul]
      _ = AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) (1 : K) *
            (embM sI.1 * embedLoc I (LocalizedModule.mk g sI)) := by rw [mul_assoc]
      _ = AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) (1 : K) * embM g := by rw [hmul]
  have hembedLoc_inj : ∀ I : Finset (Fin s), Function.Injective (embedLoc I) := by
    intro I
    rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using LocalizedModule.induction_on with
    | h g a =>
      rcases a with ⟨a_val, ha⟩
      rcases (mem_prodSubmonoid_iff f I).mp ha with ⟨k, rfl⟩
      rw [hembedLoc_mk] at hz
      have hg0 : embM g = 0 := by
        have h1 := congrArg (AddMonoidAlgebra.single ((k • ∑ i ∈ I, m_gen i).1) (1 : K) * ·) hz
        rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, mul_zero] at h1
        simpa using h1
      have : g = 0 := hembM_inj (by rw [hg0, map_zero])
      rw [this, LocalizedModule.zero_mk]
  have hembedLoc_erase : ∀ (t : Fin s) (I : Finset (Fin s)) (ht : t ∈ I) (z : CechCo f R (I.erase t)),
      embedLoc I (locEraseMap f t I ht z) = embedLoc (I.erase t) z := by
    intro t I ht z
    have hpow_ft : ∀ n : ℕ, embM ((f t) ^ n) = AddMonoidAlgebra.single ((n • m_gen t).1) (1 : K) := by
      intro n
      induction n with
      | zero => simp; rfl
      | succ n ih =>
        rw [pow_succ, map_mul, ih, hembM_single, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]
        rfl
    induction z using LocalizedModule.induction_on with
    | h g a =>
      rcases a with ⟨a_val, ha⟩
      rcases (mem_prodSubmonoid_iff f (I.erase t)).mp ha with ⟨k, rfl⟩
      rw [locEraseMap_mk, hembedLoc_mk, hembedLoc_mk]
      have hsum_er : (k • ∑ i ∈ I, m_gen i).1 = (k • m_gen t).1 + (k • ∑ i ∈ I.erase t, m_gen i).1 := by
        have h1 : ∑ i ∈ I, m_gen i = m_gen t + ∑ i ∈ I.erase t, m_gen i := (Finset.add_sum_erase I m_gen ht).symm
        rw [h1, smul_add]; rfl
      change AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) 1 * embM ((f t) ^ k * g) = _
      rw [map_mul, hpow_ft k, ← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, hsum_er]
      congr 2; abel
  have hembedLoc_smul_K : ∀ (I : Finset (Fin s)) (c : K) (z : CechCo f R I),
      embedLoc I (AddMonoidAlgebra.single (0 : M) c • z) =
        AddMonoidAlgebra.single (0 : Fin d → ℤ) c * embedLoc I z := fun I c z => by
    rw [map_smul]
    change embM (AddMonoidAlgebra.single (0 : M) c) * embedLoc I z = _
    rw [hembM_single]; rfl
  have hsignPos_single : ∀ (t : Fin s) (I : Finset (Fin s)),
      signPos R t I = AddMonoidAlgebra.single (0 : M) (signPos K t I) := fun t I => by
    simp only [signPos]
    have hpow : ∀ n : ℕ, (-1 : R) ^ n = AddMonoidAlgebra.single (0 : M) ((-1 : K) ^ n) := fun n => by
      induction n with
      | zero => simp; rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, ih]
        have hneg1 : (-1 : R) = AddMonoidAlgebra.single (0 : M) (-1 : K) := by
          change -(AddMonoidAlgebra.single 0 1) = _; simp
        rw [hneg1, AddMonoidAlgebra.single_mul_single, add_zero]
    exact hpow _
  -- Coefficient of `embedLoc I (cechCoboundary f α I)` at `u` is `coboundary K ... I`!
  have hcoeff_cob : ∀ (α : ∀ I : Finset (Fin s), CechCo f R I) (I : Finset (Fin s)) (u : Fin d → ℤ),
      (embedLoc I (cechCoboundary f α I)).coeff u =
        coboundary K (fun J => (embedLoc J (α J)).coeff u) I := by
    intro α I u
    simp only [cechCoboundary, map_sum, coboundary]
    rw [addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply, ← Finset.sum_attach (s := I)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hsignPos_single, hembedLoc_smul_K, hembedLoc_erase, AddMonoidAlgebra.coeff_single_zero_mul]
  -- Support characterization: `(embedLoc I z).coeff u = 0` whenever `u` lies in the forbidden complex `Δ_u`!
  let toQ : (Fin d → ℤ) → (Fin d → ℚ) := fun u j => (u j : ℚ)
  have htoQ_add : ∀ x y : Fin d → ℤ, toQ (x + y) = toQ x + toQ y := fun x y => by
    funext j; simp [toQ]
  have htoQ_nsmul : ∀ (k : ℕ) (x : Fin d → ℤ), toQ (k • x) = (k : ℚ) • toQ x := fun k x => by
    funext j; simp [toQ]
  have htoQ_sum : ∀ (I : Finset (Fin s)), toQ (∑ i ∈ I, m_gen i).1 = ∑ i ∈ I, gensQ i := fun I => by
    funext j
    have hval : (∑ i ∈ I, m_gen i).1 = ∑ i ∈ I, (m_gen i).1 := map_sum M.subtype m_gen I
    rw [hval]
    simp only [toQ, Finset.sum_apply, Int.cast_sum, hgensQ_eq]
  have hsupp_zero : ∀ (I : Finset (Fin s)) (z : CechCo f R I) (u : Fin d → ℤ),
      (∃ j : Fin F.r, dot (F.σ j) (toQ u) < 0 ∧ ∀ i ∈ I, dot (F.σ j) (gensQ i) = 0) →
      (embedLoc I z).coeff u = 0 := by
    intro I z u ⟨j, hju, hIj⟩
    induction z using LocalizedModule.induction_on with
    | h g a =>
      rcases a with ⟨a_val, ha⟩
      rcases (mem_prodSubmonoid_iff f I).mp ha with ⟨k, rfl⟩
      rw [hembedLoc_mk]
      have hshift_coeff : (AddMonoidAlgebra.single (-(k • ∑ i ∈ I, m_gen i).1) (1 : K) * embM g).coeff u =
          (embM g).coeff (u + (k • ∑ i ∈ I, m_gen i).1) := by
        rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
        · simp only [one_mul, Finsupp.sum]
          by_cases hmem : u + (k • ∑ i ∈ I, m_gen i).1 ∈ (embM g).coeff.support
          · rw [Finset.sum_eq_single (u + (k • ∑ i ∈ I, m_gen i).1)]
            · rw [if_pos (by abel)]
            · intro m₂ _ hne; exact if_neg fun hadd => hne (by
                have := congrArg (· + (k • ∑ i ∈ I, m_gen i).1) hadd
                simpa [neg_add_cancel_left] using this)
            · intro hnot; exact absurd hmem hnot
          · rw [Finset.sum_eq_zero fun m₂ hm₂ => if_neg fun hadd => hmem (by
              have : m₂ = u + (k • ∑ i ∈ I, m_gen i).1 := by
                have := congrArg (· + (k • ∑ i ∈ I, m_gen i).1) hadd
                simpa [neg_add_cancel_left] using this
              rwa [← this])]
            exact (Finsupp.notMem_support_iff.mp hmem).symm
        · simp
      rw [hshift_coeff, hcoeff_embM]
      have hnotM : u + (k • ∑ i ∈ I, m_gen i).1 ∉ M := by
        intro hmem
        have hcone : InCone gensQ (toQ (u + (k • ∑ i ∈ I, m_gen i).1)) := (hmem_cone _).mp hmem
        have hge0 : 0 ≤ dot (F.σ j) (toQ (u + (k • ∑ i ∈ I, m_gen i).1)) := (F.mem_iff _).mp hcone j
        rw [htoQ_add, dot_add_right] at hge0
        have hks : toQ (k • ∑ i ∈ I, m_gen i).1 = (k : ℚ) • ∑ i ∈ I, gensQ i := by
          have : (k • ∑ i ∈ I, m_gen i).1 = k • (∑ i ∈ I, m_gen i).1 := rfl
          rw [this, htoQ_nsmul, htoQ_sum]
        rw [hks, dot_smul_right, dot_sum_right] at hge0
        have hsum0 : ∑ i ∈ I, dot (F.σ j) (gensQ i) = 0 := Finset.sum_eq_zero fun i hi => hIj i hi
        rw [hsum0, mul_zero, add_zero] at hge0
        linarith
      exact dif_neg hnotM
  -- Converse: if `u` is NOT in `Δ_u` for `J`, then `u + k • ∑ i ∈ J, m_gen i ∈ M` for some `k : ℕ`!
  have hex_shift_mem : ∀ (J : Finset (Fin s)) (u : Fin d → ℤ),
      ¬ (∃ j : Fin F.r, dot (F.σ j) (toQ u) < 0 ∧ ∀ i ∈ J, dot (F.σ j) (gensQ i) = 0) →
      ∃ k : ℕ, u + (k • ∑ i ∈ J, m_gen i).1 ∈ M := by
    intro J u hnot
    push Not at hnot
    -- For each `j : Fin F.r`, find `k_j : ℕ` making `dot (F.σ j) (toQ u) + k_j * ∑ i ∈ J, dot (F.σ j) (gensQ i) ≥ 0`!
    have hex_j : ∀ j : Fin F.r, ∃ k : ℕ, 0 ≤ dot (F.σ j) (toQ u) + (k : ℚ) * ∑ i ∈ J, dot (F.σ j) (gensQ i) := by
      intro j
      by_cases hju : dot (F.σ j) (toQ u) < 0
      · obtain ⟨i₀, hi₀J, hi₀_ne⟩ := hnot j hju
        have hi₀_pos : 0 < dot (F.σ j) (gensQ i₀) :=
          lt_of_le_of_ne (F.dot_gen_nonneg j i₀) hi₀_ne.symm
        have hsum_pos : 0 < ∑ i ∈ J, dot (F.σ j) (gensQ i) :=
          lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ => F.dot_gen_nonneg j i) hi₀J)
        obtain ⟨k, hk⟩ := exists_nat_gt ((-dot (F.σ j) (toQ u)) / ∑ i ∈ J, dot (F.σ j) (gensQ i))
        refine ⟨k, ?_⟩
        have hmul := (div_lt_iff₀ hsum_pos).mp hk
        linarith
      · exact ⟨0, by push Not at hju; simpa using hju⟩
    let k : ℕ := Finset.univ.sup fun j : Fin F.r => Classical.choose (hex_j j)
    refine ⟨k, (hmem_cone _).mpr ((F.mem_iff _).mpr fun j => ?_)⟩
    change 0 ≤ dot (F.σ j) (toQ (u + (k • ∑ i ∈ J, m_gen i).1))
    rw [htoQ_add, dot_add_right]
    have hks : toQ (k • ∑ i ∈ J, m_gen i).1 = (k : ℚ) • ∑ i ∈ J, gensQ i := by
      have : (k • ∑ i ∈ J, m_gen i).1 = k • (∑ i ∈ J, m_gen i).1 := rfl
      rw [this, htoQ_nsmul, htoQ_sum]
    rw [hks, dot_smul_right, dot_sum_right]
    have hk_ge : ((Classical.choose (hex_j j) : ℕ) : ℚ) ≤ (k : ℚ) := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin F.r => Classical.choose (hex_j j)) (Finset.mem_univ j))
    have hnn_sum : 0 ≤ ∑ i ∈ J, dot (F.σ j) (gensQ i) :=
      Finset.sum_nonneg fun i _ => F.dot_gen_nonneg j i
    have h1 := Classical.choose_spec (hex_j j)
    have h2 : ((Classical.choose (hex_j j) : ℕ) : ℚ) * ∑ i ∈ J, dot (F.σ j) (gensQ i) ≤
        (k : ℚ) * ∑ i ∈ J, dot (F.σ j) (gensQ i) := mul_le_mul_of_nonneg_right hk_ge hnn_sum
    linarith
  -- Now prove `CechExactAt f R p`!
  intro α hα
  let S_supp : Finset (Fin d → ℤ) :=
    Finset.univ.biUnion fun I : Finset (Fin s) => (embedLoc I (α I)).coeff.support
  have hgraded : ∀ u : Fin d → ℤ, ∃ g : Finset (Fin s) → K,
      (∀ J : Finset (Fin s), (∃ j : Fin F.r, dot (F.σ j) (toQ u) < 0 ∧ ∀ i ∈ J, dot (F.σ j) (gensQ i) = 0) →
        g J = 0) ∧
      (∀ I : Finset (Fin s), I.card = p → coboundary K g I = (embedLoc I (α I)).coeff u) := fun u =>
    cech_graded_exact K hd gensQ hne hpointed hfull F (toQ u) hp
      (fun I => (embedLoc I (α I)).coeff u)
      (fun I hI _ => hsupp_zero I (α I) u hI)
      (fun I hcard => by rw [← hcoeff_cob α I u, hα I hcard, map_zero]; simp)
  let g_u : (Fin d → ℤ) → Finset (Fin s) → K := fun u => Classical.choose (hgraded u)
  have hg_supp : ∀ (u : Fin d → ℤ) (J : Finset (Fin s)),
      (∃ j : Fin F.r, dot (F.σ j) (toQ u) < 0 ∧ ∀ i ∈ J, dot (F.σ j) (gensQ i) = 0) →
      g_u u J = 0 := fun u => (Classical.choose_spec (hgraded u)).1
  have hg_cob : ∀ (u : Fin d → ℤ) (I : Finset (Fin s)),
      I.card = p → coboundary K (g_u u) I = (embedLoc I (α I)).coeff u :=
    fun u => (Classical.choose_spec (hgraded u)).2
  -- For each `J`, lift `L_J := ∑ u ∈ S_supp, single u (g_u u J)` back through `embedLoc J`!
  have hlift_J : ∀ J : Finset (Fin s), ∃ z : CechCo f R J,
      embedLoc J z = ∑ u ∈ S_supp, AddMonoidAlgebra.single u (g_u u J) := by
    intro J
    let S_J : Finset (Fin d → ℤ) := S_supp.filter fun u => g_u u J ≠ 0
    have hex_k : ∀ u ∈ S_J, ∃ k : ℕ, u + (k • ∑ i ∈ J, m_gen i).1 ∈ M := fun u hu =>
      hex_shift_mem J u (fun hbad => (Finset.mem_filter.mp hu).2 (hg_supp u J hbad))
    let k_J : ℕ := S_J.attach.sup fun u => Classical.choose (hex_k u.1 u.2)
    have hmem_kJ : ∀ u ∈ S_J, u + (k_J • ∑ i ∈ J, m_gen i).1 ∈ M := by
      intro u hu
      let k₀ := Classical.choose (hex_k u hu)
      have hk₀ : u + (k₀ • ∑ i ∈ J, m_gen i).1 ∈ M := Classical.choose_spec (hex_k u hu)
      have hle : k₀ ≤ k_J := Finset.le_sup (f := fun v : { v // v ∈ S_J } => Classical.choose (hex_k v.1 v.2))
        (Finset.mem_attach _ ⟨u, hu⟩)
      have hsplit : u + (k_J • ∑ i ∈ J, m_gen i).1 =
          (u + (k₀ • ∑ i ∈ J, m_gen i).1) + ((k_J - k₀) • ∑ i ∈ J, m_gen i).1 := by
        have hk_eq : k_J = k₀ + (k_J - k₀) := (Nat.add_sub_of_le hle).symm
        conv_lhs => rw [hk_eq, add_nsmul]
        change u + ((k₀ • ∑ i ∈ J, m_gen i).1 + ((k_J - k₀) • ∑ i ∈ J, m_gen i).1) = _
        abel
      rw [hsplit]
      exact M.add_mem hk₀ ((k_J - k₀) • ∑ i ∈ J, m_gen i).2
    let num_J : R := ∑ u ∈ S_J.attach,
      AddMonoidAlgebra.single ⟨u.1 + (k_J • ∑ i ∈ J, m_gen i).1, hmem_kJ u.1 u.2⟩ (g_u u.1 J)
    refine ⟨LocalizedModule.mk num_J ⟨(∏ i ∈ J, f i) ^ k_J, (mem_prodSubmonoid_iff f J).mpr ⟨k_J, rfl⟩⟩, ?_⟩
    rw [hembedLoc_mk]
    simp only [num_J, map_sum, Finset.mul_sum]
    have hterm : ∀ u : { u // u ∈ S_J },
        AddMonoidAlgebra.single (-(k_J • ∑ i ∈ J, m_gen i).1) (1 : K) *
          embM (AddMonoidAlgebra.single ⟨u.1 + (k_J • ∑ i ∈ J, m_gen i).1, hmem_kJ u.1 u.2⟩ (g_u u.1 J)) =
        AddMonoidAlgebra.single u.1 (g_u u.1 J) := fun u => by
      rw [hembM_single, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      change -(k_J • ∑ i ∈ J, m_gen i).1 + (u.1 + (k_J • ∑ i ∈ J, m_gen i).1) = u.1
      abel
    rw [Finset.sum_congr rfl fun u _ => hterm u,
      Finset.sum_attach (s := S_J) (f := fun u => AddMonoidAlgebra.single u (g_u u J))]
    refine Finset.sum_subset (Finset.filter_subset _ S_supp) fun u hu hnot => ?_
    have h0 : g_u u J = 0 := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
    rw [h0]; simp
  let β : ∀ J : Finset (Fin s), CechCo f R J := fun J => Classical.choose (hlift_J J)
  have hβ_emb : ∀ J : Finset (Fin s),
      embedLoc J (β J) = ∑ u ∈ S_supp, AddMonoidAlgebra.single u (g_u u J) :=
    fun J => Classical.choose_spec (hlift_J J)
  have hβ_coeff : ∀ (J : Finset (Fin s)) (u : Fin d → ℤ),
      (embedLoc J (β J)).coeff u = if u ∈ S_supp then g_u u J else 0 := fun J u => by
    rw [hβ_emb J, addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ S_supp
    · rw [if_pos hu, Finset.sum_eq_single u]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro v _ hne; rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hne.symm
      · intro hnot; exact absurd hu hnot
    · rw [if_neg hu]
      refine Finset.sum_eq_zero fun v hv => ?_
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (fun h => hu (h ▸ hv))
  refine ⟨β, fun I hcard => ?_⟩
  apply hembedLoc_inj I
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro u
  rw [hcoeff_cob β I u]
  by_cases hu : u ∈ S_supp
  · have hfn : (fun J => (embedLoc J (β J)).coeff u) = g_u u := funext fun J => by
      rw [hβ_coeff J u, if_pos hu]
    rw [hfn, hg_cob u I hcard]
  · have hfn : (fun J => (embedLoc J (β J)).coeff u) = 0 := funext fun J => by
      rw [hβ_coeff J u, if_neg hu]; rfl
    rw [hfn, coboundary_zero]
    symm
    refine Finsupp.notMem_support_iff.mp fun hsupp => hu ?_
    exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_univ I, hsupp⟩

/-! ## Section 3: Krull Dimension Drop for a Local Regular Sequence -/

/-- Helper: drop of Krull dimension by `l.length` modulo a regular sequence in a local Noetherian ring. -/
lemma ringKrullDim_quotient_ofList_add_length_aux.{u} :
    ∀ (n : ℕ) {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (l : List A),
      l.length = n →
      (∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal A) →
      IsWeaklyRegular A l →
      ringKrullDim (A ⧸ Ideal.ofList l) + (l.length : WithBot ℕ∞) = ringKrullDim A := by
  intro n
  induction n with
  | zero =>
    intro A _ _ _ l hlen _ _
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl0
    rw [Ideal.ofList_nil]
    simp only [List.length_nil, Nat.cast_zero, add_zero]
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)
  | succ n ih =>
    intro A _ _ _ l hlen hmem hreg
    cases l with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.length_cons] at hlen ⊢
      have ha_mem : a ∈ IsLocalRing.maximalIdeal A := hmem a (List.mem_cons_self ..)
      have ht_mem : ∀ x ∈ t, x ∈ IsLocalRing.maximalIdeal A := fun x hx =>
        hmem x (List.mem_cons_of_mem a hx)
      rw [isWeaklyRegular_cons_iff] at hreg
      rcases hreg with ⟨ha_reg, ht_reg⟩
      have : IsLocalRing (A ⧸ Ideal.span {a}) := isLocalRing_quotient_of_mem_max ha_mem
      have : IsNoetherianRing (A ⧸ Ideal.span {a}) := inferInstance
      let mkA := Ideal.Quotient.mk (Ideal.span {a})
      have ht_bar_mem : ∀ y ∈ t.map mkA, y ∈ IsLocalRing.maximalIdeal (A ⧸ Ideal.span {a}) := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rw [IsLocalRing.mem_maximalIdeal]
        intro hu
        obtain ⟨u, hu_eq⟩ := hu.exists_right_inv
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective u
        have h1 : 1 - x * s ∈ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.mp (by
          rw [map_sub, map_one, map_mul, hu_eq, sub_self])
        have h1m : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
          have hxs : x * s ∈ IsLocalRing.maximalIdeal A :=
            (IsLocalRing.maximalIdeal A).mul_mem_right s (ht_mem x hx)
          have h1s : 1 - x * s ∈ IsLocalRing.maximalIdeal A :=
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)) h1
          simpa using (IsLocalRing.maximalIdeal A).add_mem h1s hxs
        exact IsLocalRing.maximalIdeal.isMaximal A |>.ne_top
          (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
      let e0 : QuotSMulTop a A ≃ₗ[A] (A ⧸ Ideal.span {a}) :=
        Submodule.quotEquivOfEq _ _ (by rw [← Submodule.ideal_span_singleton_smul]; simp)
      have ht_reg_A : IsWeaklyRegular (R := A) (A ⧸ Ideal.span {a}) t :=
        isWeaklyRegular_of_linearEquiv t e0 ht_reg
      -- Convert `IsWeaklyRegular` over `A` to `IsWeaklyRegular` over `A ⧸ Ideal.span {a}` with `t.map mkA`!
      have ht_reg_bar : IsWeaklyRegular (A ⧸ Ideal.span {a}) (t.map mkA) := by
        have hconv : ∀ (l' : List A) (M : Type u) [AddCommGroup M] [Module (A ⧸ Ideal.span {a}) M]
            [Module A M] [IsScalarTower A (A ⧸ Ideal.span {a}) M],
            IsWeaklyRegular M l' → IsWeaklyRegular M (l'.map mkA) := by
          intro l'
          induction l' with
          | nil => intro M _ _ _ _ _; simp
          | cons b t' ihl' =>
            intro M _ _ _ _ h
            rw [isWeaklyRegular_cons_iff] at h
            rw [List.map_cons, isWeaklyRegular_cons_iff]
            refine ⟨fun m₁ m₂ hm => h.1 (by
              dsimp only at hm ⊢
              rw [← algebraMap_smul (A ⧸ Ideal.span {a}) b m₁,
                ← algebraMap_smul (A ⧸ Ideal.span {a}) b m₂]
              exact hm), ?_⟩
            have hadd_eq : (b • (⊤ : Submodule A M)).toAddSubgroup =
                (mkA b • (⊤ : Submodule (A ⧸ Ideal.span {a}) M)).toAddSubgroup := by
              ext m
              simp only [Submodule.mem_toAddSubgroup, Submodule.mem_smul_pointwise_iff_exists,
                Submodule.mem_top, true_and]
              constructor
              · rintro ⟨x, rfl⟩; exact ⟨x, algebraMap_smul (A ⧸ Ideal.span {a}) b x⟩
              · rintro ⟨x, rfl⟩; exact ⟨x, (algebraMap_smul (A ⧸ Ideal.span {a}) b x).symm⟩
            let eM_add : QuotSMulTop b M ≃+ QuotSMulTop (mkA b) M :=
              QuotientAddGroup.quotientAddEquivOfEq hadd_eq
            let eM : QuotSMulTop b M ≃ₗ[A] QuotSMulTop (mkA b) M :=
              { eM_add with
                map_smul' := fun r z => by
                  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
                  rfl }
            exact ihl' (QuotSMulTop (mkA b) M) (isWeaklyRegular_of_linearEquiv t' eM h.2)
        exact hconv t (A ⧸ Ideal.span {a}) ht_reg_A
      have hih := ih (t.map mkA) (by rw [List.length_map]; omega) ht_bar_mem ht_reg_bar
      rw [List.length_map] at hih
      -- Identify `(A ⧸ Ideal.span {a}) ⧸ Ideal.ofList (t.map mkA) ≃+* A ⧸ Ideal.ofList (a :: t)`!
      have hmap_ofList : Ideal.map mkA (Ideal.ofList (a :: t)) = Ideal.ofList (t.map mkA) := by
        have hmap_t : ∀ u : List A, Ideal.map mkA (Ideal.ofList u) = Ideal.ofList (u.map mkA) := by
          intro u
          induction u with
          | nil => simp [Ideal.ofList_nil]
          | cons c rest ihu =>
            simp only [List.map_cons, Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span,
              Set.image_singleton, ihu]
        rw [Ideal.ofList_cons, Ideal.map_sup, Ideal.map_span, Set.image_singleton, hmap_t]
        have ha0 : mkA a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [ha0, Ideal.span_singleton_zero, bot_sup_eq]
      have ha_le : Ideal.span {a} ≤ Ideal.ofList (a :: t) := by
        rw [Ideal.ofList_cons]; exact le_sup_left
      let eQ : ((A ⧸ Ideal.span {a}) ⧸ Ideal.ofList (t.map mkA)) ≃+* (A ⧸ Ideal.ofList (a :: t)) :=
        (Ideal.quotEquivOfEq hmap_ofList.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE ha_le)
      have hdim_eq : ringKrullDim (A ⧸ Ideal.ofList (a :: t)) =
          ringKrullDim ((A ⧸ Ideal.span {a}) ⧸ Ideal.ofList (t.map mkA)) :=
        (ringKrullDim_eq_of_ringEquiv eQ).symm
      have hstep := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim ha_reg ha_mem
      rw [hdim_eq, ← hstep]
      have hcast : ((t.length + 1 : ℕ) : WithBot ℕ∞) = (t.length : WithBot ℕ∞) + 1 := by norm_cast
      rw [hcast, ← add_assoc, hih]

/-- In a local ring `A`, if `ringKrullDim (A ⧸ J) ≤ 0`, then every prime ideal `Q ≥ J`
equals `IsLocalRing.maximalIdeal A`. -/
lemma eq_maximalIdeal_of_ringKrullDim_quotient_le_zero.{u}
    {A : Type u} [CommRing A] [IsLocalRing A] {J : Ideal A}
    (hdim : ringKrullDim (A ⧸ J) ≤ 0)
    (Q : Ideal A) (hQ : Q.IsPrime) (hle : J ≤ Q) :
    Q = IsLocalRing.maximalIdeal A := by
  by_contra hne_max
  have hlt : Q < IsLocalRing.maximalIdeal A :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQ.ne_top) hne_max
  let mkJ := Ideal.Quotient.mk J
  let P1 : PrimeSpectrum (A ⧸ J) :=
    ⟨Ideal.map mkJ Q, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)⟩
  let P2 : PrimeSpectrum (A ⧸ J) :=
    ⟨Ideal.map mkJ (IsLocalRing.maximalIdeal A),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hle.trans hlt.le)⟩
  have hP12 : P1 < P2 := by
    change Ideal.map mkJ Q < Ideal.map mkJ (IsLocalRing.maximalIdeal A)
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨Ideal.map_mono hlt.le, ?_⟩
    obtain ⟨a, ham, haQ⟩ := SetLike.exists_of_lt hlt
    refine ⟨mkJ a, Ideal.mem_map_of_mem mkJ ham, fun hmem => ?_⟩
    rw [Ideal.mem_map_iff_of_surjective mkJ Ideal.Quotient.mk_surjective] at hmem
    rcases hmem with ⟨b, hbQ, hba⟩
    have hsub : a - b ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hba, sub_self])
    have ha_eq : a = (a - b) + b := by ring
    rw [ha_eq] at haQ
    exact haQ (Q.add_mem (hle hsub) hbQ)
  let chain : LTSeries (PrimeSpectrum (A ⧸ J)) :=
    ⟨1, fun i => Fin.cases P1 (fun _ => P2) i, fun i => by fin_cases i; exact hP12⟩
  have h1_le : (1 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ J) := by
    rw [ringKrullDim, Order.krullDim]
    exact le_iSup (fun t : LTSeries (PrimeSpectrum (A ⧸ J)) => (t.length : WithBot ℕ∞)) chain
  have h10 : (1 : WithBot ℕ∞) ≤ 0 := h1_le.trans hdim
  have : 1 ≤ 0 := by exact_mod_cast h10
  omega

/-- Given a positively graded `AddMonoidAlgebra K M` with a homogeneous regular sequence
`θ : Fin d → AddMonoidAlgebra K M` of positive degrees modulo which all monoid generators are
nilpotent, `AddMonoidAlgebra K M` is finite free over `MvPolynomial (Fin d) K` and hence
Cohen-Macaulay. -/
lemma isCohenMacaulay_of_homog_regular_seq_nilp.{u_k}
    (K : Type u_k) [Field K] {d s : ℕ}
    (M : AddSubmonoid (Fin d → ℤ))
    (mdeg : M →+ ℕ)
    (m_gen : Fin s → M)
    (hm_gen_cl : ∀ m : M, ∃ e : Fin s → ℕ,
      AddMonoidAlgebra.single m (1 : K) = ∏ i : Fin s, (AddMonoidAlgebra.single (m_gen i) (1 : K)) ^ (e i))
    (θ : Fin d → AddMonoidAlgebra K M) (deg : Fin d → ℕ)
    (hdeg_pos : ∀ i : Fin d, 0 < deg i)
    (hθ_hom : ∀ i : Fin d, IsHomog mdeg (deg i) (θ i))
    (hpref : ∀ i : Fin d,
      IsSMulRegular (AddMonoidAlgebra K M ⧸ Ideal.span { x | ∃ j : Fin d, j < i ∧ θ j = x }) (θ i))
    (hgen_nilp : ∀ i : Fin s, ∃ N : ℕ,
      (AddMonoidAlgebra.single (m_gen i) (1 : K)) ^ N ∈ Ideal.span (Set.range θ)) :
    IsCohenMacaulay (AddMonoidAlgebra K M) := by
  let R := AddMonoidAlgebra K M
  let f : Fin s → R := fun i => AddMonoidAlgebra.single (m_gen i) (1 : K)
  let Id : Ideal R := Ideal.span (Set.range θ)
  have hId_hom : IsHomogIdeal mdeg Id :=
    isHomogIdeal_span_homog mdeg (Set.range θ) (by rintro _ ⟨i, rfl⟩; exact ⟨deg i, hθ_hom i⟩)
  let N_exp : Fin s → ℕ := fun i => Classical.choose (hgen_nilp i)
  have hN_exp : ∀ i : Fin s, (f i) ^ (N_exp i) ∈ Id := fun i => Classical.choose_spec (hgen_nilp i)
  let box : Finset (Fin s → ℕ) := Fintype.piFinset fun i => Finset.range (N_exp i)
  let monProd : (Fin s → ℕ) → R := fun e => ∏ i : Fin s, (f i) ^ (e i)
  let monDeg : (Fin s → ℕ) → ℕ := fun e => ∑ i : Fin s, e i * mdeg (m_gen i)
  have hmonProd_hom : ∀ e : Fin s → ℕ, IsHomog mdeg (monDeg e) (monProd e) := fun e => by
    have haux : ∀ T : Finset (Fin s), IsHomog mdeg (∑ i ∈ T, e i * mdeg (m_gen i)) (∏ i ∈ T, (f i) ^ (e i)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using isHomog_one (K := K) mdeg
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        exact isHomog_mul mdeg (isHomog_pow mdeg (isHomog_single mdeg (m_gen a) 1) (e a)) ih
    exact haux Finset.univ
  let B_set : Finset (R ⧸ Id) := box.image (fun e => Ideal.Quotient.mk Id (monProd e))
  have hbox_span : Submodule.span K (B_set : Set (R ⧸ Id)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine AddMonoidAlgebra.induction_linear g (by simp)
      (fun x y hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy) (fun m c => ?_)
    have hsingle_c : Ideal.Quotient.mk Id (AddMonoidAlgebra.single m c) =
        c • Ideal.Quotient.mk Id (AddMonoidAlgebra.single m 1) := by
      have : AddMonoidAlgebra.single m c = c • AddMonoidAlgebra.single m (1 : K) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m'
        simp [AddMonoidAlgebra.coeff_single]
      rw [this]; exact map_smul (Ideal.Quotient.mkₐ K Id) c _
    rw [hsingle_c]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨e, he⟩ := hm_gen_cl m
    change Ideal.Quotient.mk Id (AddMonoidAlgebra.single m (1 : K)) ∈ Submodule.span K (B_set : Set (R ⧸ Id))
    rw [he]
    by_cases he_box : e ∈ box
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he_box))
    · have hex_big : ∃ i : Fin s, N_exp i ≤ e i := by
        by_contra hall; push Not at hall
        exact he_box (Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hall i))
      obtain ⟨i₀, hi₀⟩ := hex_big
      have hmem_Id : monProd e ∈ Id := by
        have hsplit : monProd e = (f i₀) ^ (e i₀) * ∏ i ∈ Finset.univ.erase i₀, (f i) ^ (e i) :=
          (Finset.mul_prod_erase Finset.univ (fun i => (f i) ^ (e i)) (Finset.mem_univ i₀)).symm
        rw [hsplit]
        have hpow_mem : (f i₀) ^ (e i₀) ∈ Id := by
          have hde : e i₀ = N_exp i₀ + (e i₀ - N_exp i₀) := (Nat.add_sub_of_le hi₀).symm
          rw [hde, pow_add]
          exact Id.mul_mem_right _ (hN_exp i₀)
        exact Id.mul_mem_right _ hpow_mem
      have hzero : Ideal.Quotient.mk Id (monProd e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem_Id
      change Ideal.Quotient.mk Id (monProd e) ∈ Submodule.span K (B_set : Set (R ⧸ Id))
      rw [hzero]
      exact Submodule.zero_mem _
  -- Extract a finite homogeneous `K`-basis `e_bas : Fin r → R` of `R ⧸ Id` from `B_set`!
  obtain ⟨I_bas, hI_sub, hbas_span, hbas_li⟩ :=
    exists_linearIndependent K (B_set : Set (R ⧸ Id))
  have hI_fin : I_bas.Finite := B_set.finite_toSet.subset hI_sub
  let r := hI_fin.toFinset.card
  let eI : Fin r ≃ hI_fin.toFinset := hI_fin.toFinset.equivFin.symm
  have hpick : ∀ j : Fin r, ∃ e ∈ box, Ideal.Quotient.mk Id (monProd e) = (eI j).1 := fun j =>
    Finset.mem_image.mp (Finset.mem_coe.mp (hI_sub (hI_fin.mem_toFinset.mp (eI j).2)))
  let e_idx : Fin r → (Fin s → ℕ) := fun j => Classical.choose (hpick j)
  let e_bas : Fin r → R := fun j => monProd (e_idx j)
  let e_deg : Fin r → ℕ := fun j => monDeg (e_idx j)
  have he_hom : ∀ j : Fin r, IsHomog mdeg (e_deg j) (e_bas j) := fun j => hmonProd_hom (e_idx j)
  have he_mk : ∀ j : Fin r, Ideal.Quotient.mk Id (e_bas j) = (eI j).1 := fun j =>
    (Classical.choose_spec (hpick j)).2
  have he_li : LinearIndependent K (fun j : Fin r => Ideal.Quotient.mk Id (e_bas j)) := by
    have hcomp : (fun j : Fin r => Ideal.Quotient.mk Id (e_bas j)) =
        (fun x : I_bas => x.1) ∘ (fun j : Fin r => ⟨(eI j).1, hI_fin.mem_toFinset.mp (eI j).2⟩) := by
      funext j; exact he_mk j
    rw [hcomp]
    refine hbas_li.comp _ fun j₁ j₂ h => eI.injective (Subtype.ext (congrArg (fun x : I_bas => x.1) h))
  have he_span : Submodule.span K (Set.range fun j : Fin r => Ideal.Quotient.mk Id (e_bas j)) = ⊤ := by
    have hrange : Set.range (fun j : Fin r => Ideal.Quotient.mk Id (e_bas j)) = I_bas := by
      ext z
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; rw [he_mk j]; exact hI_fin.mem_toFinset.mp (eI j).2
      · intro hz
        let j := eI.symm ⟨z, hI_fin.mem_toFinset.mpr hz⟩
        refine ⟨j, ?_⟩
        rw [he_mk j]
        exact congrArg (fun x : hI_fin.toFinset => x.1) (eI.apply_symm_apply ⟨z, hI_fin.mem_toFinset.mpr hz⟩)
    rw [hrange, hbas_span, hbox_span]
  -- Show `R` is a finite free module over `MvPolynomial (Fin d) K` via `MvPolynomial.aeval θ`!
  let P_ring := MvPolynomial (Fin d) K
  let algPR : Algebra P_ring R := (MvPolynomial.aeval θ).toRingHom.toAlgebra
  let _ := algPR
  let Φ : (Fin r → P_ring) →ₗ[P_ring] R :=
    { toFun := fun p => ∑ j : Fin r, MvPolynomial.aeval θ (p j) * e_bas j
      map_add' := fun p q => by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a p => by
        change ∑ j : Fin r, MvPolynomial.aeval θ (a * p j) * e_bas j =
          MvPolynomial.aeval θ a * ∑ j : Fin r, MvPolynomial.aeval θ (p j) * e_bas j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact aeval_linearIndependent_of_isSeqRegular d θ e_bas
      (isSeqRegular_of_prefix_regular d θ hpref) he_li p hp
  have hΦ_surj : Function.Surjective Φ := by
    have hhom_mem : ∀ (n : ℕ) (h : R), IsHomog mdeg n h → h ∈ LinearMap.range Φ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro h hh
        have hmem_span : Ideal.Quotient.mk Id h ∈
            Submodule.span K (Set.range fun j : Fin r => Ideal.Quotient.mk Id (e_bas j)) :=
          he_span.symm ▸ trivial
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
        rcases hmem_span with ⟨c, hc⟩
        have hdiff_Id : h - ∑ j : Fin r, c j • e_bas j ∈ Id := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, ← hc]
          have hsmul : ∀ j : Fin r, Ideal.Quotient.mk Id (c j • e_bas j) =
              c j • Ideal.Quotient.mk Id (e_bas j) := fun j =>
            map_smul (Ideal.Quotient.mkₐ K Id) (c j) (e_bas j)
          simp only [hsmul, sub_self]
        have hdiff_n : homPart mdeg n (h - ∑ j : Fin r, c j • e_bas j) ∈ Id :=
          hId_hom _ hdiff_Id n
        rw [homPart_sub, (isHomog_iff_homPart_eq mdeg n h).mp hh, homPart_sum] at hdiff_n
        let c_part : R := ∑ j : Fin r, homPart mdeg n (c j • e_bas j)
        have hc_part_mem : c_part ∈ LinearMap.range Φ := by
          refine Submodule.sum_mem _ fun j _ => ?_
          by_cases hdj : n = e_deg j
          · rw [homPart_smul, hdj, (isHomog_iff_homPart_eq mdeg (e_deg j) (e_bas j)).mp (he_hom j)]
            refine ⟨Pi.single j (MvPolynomial.C (c j)), ?_⟩
            simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
            rw [Finset.sum_eq_single j]
            · rw [Pi.single_eq_same, MvPolynomial.aeval_C, Algebra.smul_def]
            · intro j' _ hne; rw [Pi.single_eq_of_ne hne, map_zero, zero_mul]
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          · rw [homPart_smul, homPart_of_isHomog_ne mdeg (he_hom j) hdj, smul_zero]
            exact Submodule.zero_mem _
        have hmem_Id_sum : h - c_part ∈ Submodule.span R (Set.range θ) := hdiff_n
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem_Id_sum
        rcases hmem_Id_sum with ⟨a, ha⟩
        have hhc : h - c_part = homPart mdeg n (h - c_part) := by
          rw [homPart_sub, (isHomog_iff_homPart_eq mdeg n h).mp hh]
          congr 1
          symm
          rw [homPart_sum]
          refine Finset.sum_congr rfl fun j _ => (isHomog_iff_homPart_eq mdeg n _).mp (isHomog_homPart mdeg n _)
        have hdiff_range : h - c_part ∈ LinearMap.range Φ := by
          rw [hhc, ← ha, homPart_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          change homPart mdeg n (a i * θ i) ∈ LinearMap.range Φ
          rw [homPart_mul_homog mdeg (hθ_hom i)]
          split_ifs with hle
          · have hlt : n - deg i < n := by have := hdeg_pos i; omega
            obtain ⟨p_i, hp_i⟩ := ihn (n - deg i) hlt (homPart mdeg (n - deg i) (a i))
              (isHomog_homPart mdeg (n - deg i) (a i))
            refine ⟨(MvPolynomial.X i : P_ring) • p_i, ?_⟩
            rw [map_smul, hp_i]
            change MvPolynomial.aeval θ (MvPolynomial.X i) * homPart mdeg (n - deg i) (a i) =
              homPart mdeg (n - deg i) (a i) * θ i
            rw [MvPolynomial.aeval_X, mul_comm]
          · exact Submodule.zero_mem _
        have hh_eq : h = (h - c_part) + c_part := by abel
        rw [hh_eq]
        exact Submodule.add_mem _ hdiff_range hc_part_mem
    intro g
    rw [← sum_homPart_eq mdeg g]
    exact Submodule.sum_mem (LinearMap.range Φ) fun n _ => hhom_mem n (homPart mdeg n g) (isHomog_homPart mdeg n g)
  let eΦ : (Fin r → P_ring) ≃ₗ[P_ring] R := LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have : Module.Finite (MvPolynomial (Fin d) K) R := Module.Finite.equiv eΦ
  have : Module.Free (MvPolynomial (Fin d) K) R := Module.Free.of_equiv eΦ
  exact isCohenMacaulay_of_finite_free_mvPolynomial (K := K) (d := d)

/-- Main sharp field case of Hochster's theorem: if `M ≤ (Fin d → ℤ)` is finitely generated,
generates `Fin d → ℤ`, saturated, and sharp (`M ∩ (-M) = {0}`), then `AddMonoidAlgebra K M`
is Cohen-Macaulay for any field `K`. -/
theorem isCohenMacaulay_monoidAlgebra_sharp_field.{u_k}
    (K : Type u_k) [Field K] {d : ℕ} (M : AddSubmonoid (Fin d → ℤ))
    (hfg : ∃ gens : Finset (Fin d → ℤ), AddSubmonoid.closure (gens : Set (Fin d → ℤ)) = M)
    (hgen : AddSubgroup.closure (M : Set (Fin d → ℤ)) = ⊤)
    (hsat : ∀ (x : Fin d → ℤ) (n : ℕ), 0 < n → n • x ∈ M → x ∈ M)
    (hsharp : ∀ x : Fin d → ℤ, x ∈ M → -x ∈ M → x = 0) :
    IsCohenMacaulay (AddMonoidAlgebra K M) := by
  -- Base case `d = 0`: `M` is a subsingleton, so `AddMonoidAlgebra K M ≃+* K` is a field.
  cases d with
  | zero =>
    let e : K ≃+* AddMonoidAlgebra K M :=
      { toFun := fun c => AddMonoidAlgebra.single 0 c
        invFun := fun f => f.coeff 0
        left_inv := fun c => by simp [AddMonoidAlgebra.coeff_single]
        right_inv := fun f => AddMonoidAlgebra.ext (Finsupp.ext fun x => by
          have hx : x = 0 := Subtype.ext (Subsingleton.elim x.1 0)
          subst hx; simp [AddMonoidAlgebra.coeff_single])
        map_mul' := fun a b => by simp [AddMonoidAlgebra.single_mul_single]
        map_add' := fun a b => by simp }
    exact isCohenMacaulay_of_ringEquiv e (isCohenMacaulay_of_field K)
  | succ d' =>
    let d := d' + 1
    have hd : 1 ≤ d := by omega
    let R := AddMonoidAlgebra K M
    have hnoeth : IsNoetherianRing R := isNoetherianRing_addMonoidAlgebra_of_fg hfg
    obtain ⟨gens_raw, hgens_raw⟩ := hfg
    -- Remove `0` from the generating set so all generators are nonzero.
    let gens₀ : Finset (Fin d → ℤ) := gens_raw.erase 0
    have hgens₀ : AddSubmonoid.closure (gens₀ : Set (Fin d → ℤ)) = M := by
      apply le_antisymm
      · rw [← hgens_raw]; exact AddSubmonoid.closure_mono (Finset.erase_subset 0 gens_raw)
      · rw [← hgens_raw, AddSubmonoid.closure_le]
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact AddSubmonoid.zero_mem _
        · exact AddSubmonoid.subset_closure (Finset.mem_erase.mpr ⟨hx0, hx⟩)
    let s := gens₀.card
    let eFin : Fin s ≃ gens₀ := gens₀.equivFin.symm
    let m_gen : Fin s → M := fun i => ⟨(eFin i).1, hgens₀ ▸ AddSubmonoid.subset_closure (eFin i).2⟩
    have hm_gen_ne : ∀ i : Fin s, (m_gen i).1 ≠ 0 := fun i => (Finset.mem_erase.mp (eFin i).2).1
    let toQ : (Fin d → ℤ) → (Fin d → ℚ) := fun u j => (u j : ℚ)
    let gensQ : Fin s → (Fin d → ℚ) := fun i => toQ (m_gen i).1
    have hne : ∀ i : Fin s, gensQ i ≠ 0 := fun i h0 =>
      hm_gen_ne i (funext fun j => by
        have := congrFun h0 j
        change ((m_gen i).1 j : ℚ) = 0 at this
        exact_mod_cast this)
    -- Saturation bridge: `x ∈ M ↔ InCone gensQ (toQ x)`!
    have hmem_cone : ∀ x : Fin d → ℤ, x ∈ M ↔ InCone gensQ (toQ x) := by
      intro x
      constructor
      · intro hx
        have hx_cl : x ∈ AddSubmonoid.closure (gens₀ : Set (Fin d → ℤ)) := hgens₀.symm ▸ hx
        refine AddSubmonoid.closure_induction (motive := fun y _ => InCone gensQ (toQ y)) ?_ ?_ ?_ hx_cl
        · intro y hy
          have hy_eq : toQ y = gensQ (eFin.symm ⟨y, hy⟩) := by
            funext j
            simp only [gensQ, toQ, m_gen]
            exact congrArg (fun v : Fin d → ℤ => (v j : ℚ))
              (congrArg (fun z : gens₀ => z.1) (eFin.apply_symm_apply ⟨y, hy⟩)).symm
          rw [hy_eq]; exact inCone_gen gensQ _
        · have h0 : toQ 0 = 0 := funext fun _ => by simp [toQ]
          rw [h0]; exact inCone_zero gensQ
        · intro a b _ _ ha hb
          have hadd : toQ (a + b) = toQ a + toQ b := funext fun _ => by simp [toQ]
          rw [hadd]; exact inCone_add ha hb
      · rintro ⟨c, hc, hx_eq⟩
        let D : ℕ := ∏ i : Fin s, (c i).den
        have hD_pos : 0 < D := Finset.prod_pos fun i _ => (c i).pos
        have hcoeff_nat : ∀ i : Fin s, ∃ n : ℕ, (D : ℚ) * c i = (n : ℚ) := fun i => by
          have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem (fun k : Fin s => (c k).den) (Finset.mem_univ i)
          rcases hdvd with ⟨q, hq⟩
          have hnum_nn : 0 ≤ (c i).num := Rat.num_nonneg.mpr (hc i)
          refine ⟨(c i).num.toNat * q, ?_⟩
          have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
          calc (D : ℚ) * c i = ((c i).den : ℚ) * (q : ℚ) * ((c i).num / (c i).den) := by
                rw [hq, Nat.cast_mul, Rat.num_div_den]
            _ = (c i).num * (q : ℚ) := by field_simp
            _ = (((c i).num.toNat * q : ℕ) : ℚ) := by
                have hnum_eq : ((c i).num : ℚ) = ((c i).num.toNat : ℚ) := by
                  exact_mod_cast (Int.toNat_of_nonneg hnum_nn).symm
                rw [hnum_eq, ← Nat.cast_mul]
        have hDx_eq : D • x = ∑ i : Fin s, Classical.choose (hcoeff_nat i) • (m_gen i).1 := by
          funext j
          have hq : ((D • x) j : ℚ) = ((∑ i : Fin s, Classical.choose (hcoeff_nat i) • (m_gen i).1) j : ℚ) := by
            have h1 := congrFun hx_eq j
            simp only [toQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gensQ] at h1 ⊢
            rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, h1, Finset.mul_sum]
            rw [Int.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc]
            exact congrArg (· * ((m_gen i).1 j : ℚ)) (Classical.choose_spec (hcoeff_nat i))
          exact_mod_cast hq
        have hDx_mem : D • x ∈ M := by
          rw [hDx_eq]
          exact M.sum_mem fun i _ => M.nsmul_mem (m_gen i).2 _
        exact hsat x D hD_pos hDx_mem
    have hpointed : ∀ v : Fin d → ℚ, InCone gensQ v → InCone gensQ (-v) → v = 0 := by
      intro v hv hnv
      let D : ℕ := ∏ j : Fin d, (v j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (v j).pos
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
      have hint : ∀ j : Fin d, ∃ z : ℤ, (D : ℚ) * v j = (z : ℚ) := fun j => by
        have hdvd : (v j).den ∣ D := Finset.dvd_prod_of_mem (fun k : Fin d => (v k).den) (Finset.mem_univ j)
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(v j).num * (q : ℤ), ?_⟩
        have hden_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).den_nz
        calc (D : ℚ) * v j = ((v j).den : ℚ) * (q : ℚ) * ((v j).num / (v j).den) := by
              rw [hq, Nat.cast_mul, Rat.num_div_den]
          _ = (v j).num * (q : ℚ) := by field_simp
          _ = (((v j).num * (q : ℤ) : ℤ) : ℚ) := by push_cast; rfl
      let w : Fin d → ℤ := fun j => Classical.choose (hint j)
      have hw_eq : toQ w = (D : ℚ) • v := funext fun j => (Classical.choose_spec (hint j)).symm
      have hw_M : w ∈ M := (hmem_cone w).mpr (hw_eq.symm ▸ inCone_smul (Nat.cast_nonneg D) hv)
      have hnw_eq : toQ (-w) = (D : ℚ) • (-v) := funext fun j => by
        simp only [toQ, Pi.neg_apply, Int.cast_neg, Pi.smul_apply, smul_eq_mul, mul_neg]
        exact congrArg Neg.neg (Classical.choose_spec (hint j)).symm
      have hnw_M : -w ∈ M := (hmem_cone (-w)).mpr (hnw_eq.symm ▸ inCone_smul (Nat.cast_nonneg D) hnv)
      have hw0 : w = 0 := hsharp w hw_M hnw_M
      funext j
      have h0 : (D : ℚ) * v j = 0 := by
        have := congrFun hw_eq j
        rw [hw0] at this; simpa [toQ] using this.symm
      exact (mul_eq_zero.mp h0).resolve_left hD_ne
    have hfull : Submodule.span ℚ (Set.range gensQ) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv_sum : v = ∑ j : Fin d, v j • Pi.single j (1 : ℚ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_sum]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (v j) ?_
      have he_mem : (Pi.single j (1 : ℤ) : Fin d → ℤ) ∈ AddSubgroup.closure (M : Set (Fin d → ℤ)) :=
        hgen.symm ▸ trivial
      have hspan_Z : ∀ x ∈ AddSubgroup.closure (M : Set (Fin d → ℤ)),
          toQ x ∈ Submodule.span ℚ (Set.range gensQ) := by
        intro x hx
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
        · intro y hy
          obtain ⟨c, -, hy_eq⟩ := (hmem_cone y).mp hy
          rw [hy_eq]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
        · have h0 : toQ 0 = 0 := funext fun _ => by simp [toQ]
          rw [h0]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          have hadd : toQ (a + b) = toQ a + toQ b := funext fun _ => by simp [toQ]
          rw [hadd]; exact Submodule.add_mem _ ha hb
        · intro a _ ha
          have hneg : toQ (-a) = -toQ a := funext fun _ => by simp [toQ]
          rw [hneg]; exact Submodule.neg_mem _ ha
      have hsingle_eq : toQ (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℚ) := by
        funext k; by_cases hk : k = j <;> simp [toQ, hk]
      rw [← hsingle_eq]
      exact hspan_Z _ he_mem
    have hs_pos : 0 < s := by
      by_contra hs0; push Not at hs0
      have hs_eq : s = 0 := Nat.le_zero.mp hs0
      have hsp : Submodule.span ℚ (Set.range gensQ) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact Fin.elim0 (hs_eq ▸ i)
      rw [hfull] at hsp
      have h1 : (Pi.single ⟨0, by omega⟩ (1 : ℚ) : Fin d → ℚ) ∈ (⊥ : Submodule ℚ (Fin d → ℚ)) :=
        hsp ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at h1
      have := congrFun h1 ⟨0, by omega⟩; simp at this
    -- Build the strictly positive `ℕ`-grading `mdeg : M →+ ℕ` (`mdeg m = 0 ↔ m = 0`)!
    obtain ⟨ℓ, hℓ_pos⟩ := exists_strict_pos_functional gensQ hpointed hne
    let Dℓ : ℕ := ∏ j : Fin d, (ℓ j).den
    have hDℓ_pos : 0 < Dℓ := Finset.prod_pos fun j _ => (ℓ j).pos
    have hℓ_int : ∀ j : Fin d, ∃ z : ℤ, (Dℓ : ℚ) * ℓ j = (z : ℚ) := fun j => by
      have hdvd : (ℓ j).den ∣ Dℓ := Finset.dvd_prod_of_mem (fun k : Fin d => (ℓ k).den) (Finset.mem_univ j)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(ℓ j).num * (q : ℤ), ?_⟩
      have hden_ne : ((ℓ j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ℓ j).den_nz
      calc (Dℓ : ℚ) * ℓ j = ((ℓ j).den : ℚ) * (q : ℚ) * ((ℓ j).num / (ℓ j).den) := by
            rw [hq, Nat.cast_mul, Rat.num_div_den]
        _ = (ℓ j).num * (q : ℚ) := by field_simp
        _ = (((ℓ j).num * (q : ℤ) : ℤ) : ℚ) := by push_cast; rfl
    let w : Fin d → ℤ := fun j => Classical.choose (hℓ_int j)
    let wdot : (Fin d → ℤ) →+ ℤ :=
      { toFun := fun v => ∑ j : Fin d, w j * v j
        map_zero' := by simp
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] }
    have hwdot_pos_gen : ∀ i : Fin s, 0 < wdot (m_gen i).1 := fun i => by
      have hq : ((wdot (m_gen i).1 : ℤ) : ℚ) = (Dℓ : ℚ) * dot ℓ (gensQ i) := by
        simp only [wdot, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dot, gensQ, toQ, Int.cast_sum,
          Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← Classical.choose_spec (hℓ_int j)]
      have hposQ : (0 : ℚ) < ((wdot (m_gen i).1 : ℤ) : ℚ) := by
        rw [hq]; exact mul_pos (Nat.cast_pos.mpr hDℓ_pos) (hℓ_pos i)
      exact_mod_cast hposQ
    have hwdot_M : ∀ x ∈ M, 0 ≤ wdot x ∧ (wdot x = 0 → x = 0) := by
      intro x hx
      have hx_cl : x ∈ AddSubmonoid.closure (gens₀ : Set (Fin d → ℤ)) := hgens₀.symm ▸ hx
      refine AddSubmonoid.closure_induction
        (motive := fun y _ => 0 ≤ wdot y ∧ (wdot y = 0 → y = 0)) ?_ ?_ ?_ hx_cl
      · intro y hy
        have hy_eq : y = (m_gen (eFin.symm ⟨y, hy⟩)).1 :=
          (congrArg (fun z : gens₀ => z.1) (eFin.apply_symm_apply ⟨y, hy⟩)).symm
        have hp := hwdot_pos_gen (eFin.symm ⟨y, hy⟩)
        rw [← hy_eq] at hp
        exact ⟨le_of_lt hp, fun h0 => by omega⟩
      · exact ⟨by simp, fun _ => rfl⟩
      · rintro a b _ _ ⟨ha0, ha_eq⟩ ⟨hb0, hb_eq⟩
        rw [map_add]
        exact ⟨add_nonneg ha0 hb0, fun h0 => by
          have ha : wdot a = 0 := by omega
          have hb : wdot b = 0 := by omega
          rw [ha_eq ha, hb_eq hb, add_zero]⟩
    let mdeg : M →+ ℕ :=
      { toFun := fun m => (wdot m.1).toNat
        map_zero' := by simp
        map_add' := fun a b => by
          change (wdot (a.1 + b.1)).toNat = (wdot a.1).toNat + (wdot b.1).toNat
          rw [map_add, Int.toNat_add (hwdot_M a.1 a.2).1 (hwdot_M b.1 b.2).1] }
    have hmdeg_eq_zero : ∀ m : M, mdeg m = 0 ↔ m = 0 := fun m => by
      constructor
      · intro h0
        have hw0 : wdot m.1 = 0 := by
          have hnn := (hwdot_M m.1 m.2).1
          have h1 : ((wdot m.1).toNat : ℤ) = wdot m.1 := Int.toNat_of_nonneg hnn
          have h0' : (wdot m.1).toNat = 0 := h0
          rw [h0'] at h1; exact h1.symm
        exact Subtype.ext ((hwdot_M m.1 m.2).2 hw0)
      · rintro rfl; simp [mdeg]
    have hmdeg_gen_pos : ∀ i : Fin s, 0 < mdeg (m_gen i) := fun i => by
      by_contra h0; push Not at h0
      have := (hmdeg_eq_zero (m_gen i)).mp (Nat.le_zero.mp h0)
      exact hm_gen_ne i (congrArg Subtype.val this)
    -- Define generators `f : Fin s → R` and irrelevant maximal ideal `𝔪 := Ideal.span (Set.range f)`!
    let f : Fin s → R := fun i => AddMonoidAlgebra.single (m_gen i) (1 : K)
    let 𝔪 : Ideal R := Ideal.span (Set.range f)
    have hcoeff0_mul : ∀ a b : R, (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := fun a b => by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      by_cases ha0 : (0 : M) ∈ a.coeff.support
      · rw [Finset.sum_eq_single 0]
        · by_cases hb0 : (0 : M) ∈ b.coeff.support
          · rw [Finset.sum_eq_single 0]
            · simp
            · intro m₂ _ hne; exact if_neg (by simpa using hne)
            · intro hnot; exact absurd hb0 hnot
          · rw [Finset.sum_eq_zero fun m₂ hm₂ => if_neg (by
              intro h; have h1 : m₂ = 0 := (by simpa using h); exact hb0 (h1 ▸ hm₂))]
            rw [Finsupp.notMem_support_iff.mp hb0, mul_zero]
        · intro m₁ _ hne
          refine Finset.sum_eq_zero fun m₂ _ => if_neg fun hadd => hne ?_
          have hdeg0 : mdeg m₁ + mdeg m₂ = 0 := by rw [← map_add, hadd, map_zero]
          exact (hmdeg_eq_zero m₁).mp (by omega)
        · intro hnot; exact absurd ha0 hnot
      · rw [Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ _ => if_neg fun hadd => ha0 ?_]
        · rw [Finsupp.notMem_support_iff.mp ha0, zero_mul]
        · have hdeg0 : mdeg m₁ + mdeg m₂ = 0 := by rw [← map_add, hadd, map_zero]
          rwa [← (hmdeg_eq_zero m₁).mp (by omega)]
    let constHom : R →+* K :=
      { toFun := fun a => a.coeff 0
        map_one' := by change (AddMonoidAlgebra.single (0 : M) (1 : K)).coeff 0 = 1; simp [AddMonoidAlgebra.coeff_single]
        map_mul' := hcoeff0_mul
        map_zero' := by simp
        map_add' := fun a b => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] }
    have h𝔪_eq_ker : 𝔪 = RingHom.ker constHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change (AddMonoidAlgebra.single (m_gen i) (1 : K)).coeff 0 = 0
        rw [AddMonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne (fun h => hm_gen_ne i (congrArg Subtype.val h).symm)
      · intro a ha
        have ha0 : a.coeff 0 = 0 := ha
        have ha_sum : a = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := by
          apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
          rw [addMonoidAlgebra_coeff_sum, Finsupp.finsetSum_apply]
          by_cases hm : m ∈ a.coeff.support
          · rw [Finset.sum_eq_single m]
            · simp [AddMonoidAlgebra.coeff_single]
            · intro m' _ hne; rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hne.symm
            · intro hnot; exact absurd hm hnot
          · rw [Finset.sum_eq_zero fun m' hm' => by
              rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne (fun h => hm (h ▸ hm'))]
            exact Finsupp.notMem_support_iff.mp hm
        rw [ha_sum]
        refine 𝔪.sum_mem fun m hm => ?_
        have hm_ne : m ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hm (h0 ▸ ha0)
        have hmon_mem : ∀ (x : Fin d → ℤ) (hx : x ∈ AddSubmonoid.closure (gens₀ : Set (Fin d → ℤ))),
            x ≠ 0 → AddMonoidAlgebra.single ⟨x, hgens₀ ▸ hx⟩ (1 : K) ∈ 𝔪 := by
          intro x hx
          refine AddSubmonoid.closure_induction
            (motive := fun y hy => y ≠ 0 → AddMonoidAlgebra.single ⟨y, hgens₀ ▸ hy⟩ (1 : K) ∈ 𝔪)
            ?_ ?_ ?_ hx
          · intro y hy _
            have hy_eq : (⟨y, hgens₀ ▸ AddSubmonoid.subset_closure hy⟩ : M) = m_gen (eFin.symm ⟨y, hy⟩) :=
              Subtype.ext (congrArg (fun z : gens₀ => z.1) (eFin.apply_symm_apply ⟨y, hy⟩)).symm
            rw [hy_eq]; exact Ideal.subset_span ⟨eFin.symm ⟨y, hy⟩, rfl⟩
          · intro h0; exact absurd rfl h0
          · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂ hne12
            have hmul : AddMonoidAlgebra.single (⟨x₁ + x₂, hgens₀ ▸ AddSubmonoid.add_mem _ hx₁ hx₂⟩ : M) (1 : K) =
                AddMonoidAlgebra.single (⟨x₁, hgens₀ ▸ hx₁⟩ : M) (1 : K) *
                  AddMonoidAlgebra.single (⟨x₂, hgens₀ ▸ hx₂⟩ : M) (1 : K) := by
              rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
            rw [hmul]
            by_cases hx1 : x₁ = 0
            · subst hx1; rw [zero_add] at hne12
              exact 𝔪.mul_mem_left _ (ih₂ hne12)
            · exact 𝔪.mul_mem_right _ (ih₁ hx1)
        have hsingle : AddMonoidAlgebra.single m (a.coeff m) =
            AddMonoidAlgebra.single 0 (a.coeff m) * AddMonoidAlgebra.single m 1 := by
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hsingle]
        exact 𝔪.mul_mem_left _ (hmon_mem m.1 (hgens₀.symm ▸ m.2) (fun h => hm_ne (Subtype.ext h)))
    have h𝔪_max : 𝔪.IsMaximal := by
      rw [h𝔪_eq_ker]
      exact RingHom.ker_isMaximal_of_surjective constHom fun c =>
        ⟨AddMonoidAlgebra.single 0 c, by
          change (AddMonoidAlgebra.single (0 : M) c).coeff 0 = c
          simp [AddMonoidAlgebra.coeff_single]⟩
    have h𝔪_prime : 𝔪.IsPrime := h𝔪_max.isPrime
    -- Obtain facets `F` and Čech exactness of `R` for all `p < d`!
    obtain ⟨F⟩ := exists_facetData gensQ
    have hcech_R : ∀ p < d, CechExactAt f R p := fun p hp =>
      cechExactAt_monoidAlgebra hd M m_gen gensQ (fun _ _ => rfl) hne hpointed hfull hmem_cone F hp
    -- Step 1: Inductively build a homogeneous regular sequence `(θ₀, …, θ_{d-1})` in `𝔪` of positive degrees!
    have hex_seq : ∀ k ≤ d, ∃ (θ : Fin k → R) (deg : Fin k → ℕ),
        (∀ i, θ i ∈ 𝔪) ∧ (∀ i, 0 < deg i) ∧ (∀ i, IsHomog mdeg (deg i) (θ i)) ∧
        (∀ i : Fin k, IsSMulRegular (R ⧸ Ideal.span { x | ∃ j : Fin k, j < i ∧ θ j = x }) (θ i)) ∧
        (∀ p : ℕ, p + k < d → CechExactAt f (R ⧸ Ideal.span (Set.range θ)) p) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun p hp => ?_⟩
        have hbot : Ideal.span (Set.range (Fin.elim0 : Fin 0 → R)) = ⊥ := by
          rw [Set.range_eq_empty, Ideal.span_empty]
        rw [hbot]
        -- Transfer `CechExactAt f R p` across `R ≃ₗ[R] R ⧸ ⊥`!
        let ebot : R ≃ₗ[R] (R ⧸ (⊥ : Ideal R)) := Submodule.quotEquivOfEqBot ⊥ rfl |>.symm
        intro α hα
        have hα' : ∀ I, I.card = p + 1 →
            cechCoboundary f (fun J => LocalizedModule.map (prodSubmonoid f J) ebot.symm.toLinearMap (α J)) I = 0 := by
          intro I hcard
          rw [← cechCoboundary_map, hα I hcard, map_zero]
        obtain ⟨β', hβ'⟩ := hcech_R p (by omega) _ hα'
        refine ⟨fun J => LocalizedModule.map (prodSubmonoid f J) ebot.toLinearMap (β' J), fun I hcard => ?_⟩
        rw [← cechCoboundary_map, hβ' I hcard]
        have hid : LocalizedModule.map (prodSubmonoid f I) ebot.toLinearMap
            (LocalizedModule.map (prodSubmonoid f I) ebot.symm.toLinearMap (α I)) = α I := by
          induction α I using LocalizedModule.induction_on with
          | h m a =>
            rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
            change LocalizedModule.mk (ebot (ebot.symm m)) a = LocalizedModule.mk m a
            rw [ebot.apply_symm_apply]
        exact hid
      | succ k ih =>
        intro hk
        obtain ⟨θ, deg, hθm, hdeg_pos, hθ_hom, hpref, hcech⟩ := ih (by omega)
        let Ik : Ideal R := Ideal.span (Set.range θ)
        have hIk_hom : IsHomogIdeal mdeg Ik :=
          isHomogIdeal_span_homog mdeg (Set.range θ) (by rintro _ ⟨i, rfl⟩; exact ⟨deg i, hθ_hom i⟩)
        have hfin_ass : (associatedPrimes R (R ⧸ Ik)).Finite := associatedPrimes.finite R (R ⧸ Ik)
        let S_ass : Finset (Ideal R) := hfin_ass.toFinset
        have hS_prime : ∀ P ∈ S_ass, P.IsPrime := fun P hP => (hfin_ass.mem_toFinset.mp hP).1
        have hS_hom : ∀ P ∈ S_ass, IsHomogIdeal mdeg P := fun P hP =>
          isHomogIdeal_of_mem_associatedPrimes_quot mdeg hIk_hom (hfin_ass.mem_toFinset.mp hP)
        have hS_not : ∀ P ∈ S_ass, ¬ (𝔪 ≤ P) := fun P hP =>
          not_le_of_cechExactAt_zero f (hcech 0 (by omega)) (hfin_ass.mem_toFinset.mp hP)
        obtain ⟨θ_new, deg_new, hθ_new_m, hdeg_new_pos, hθ_new_hom, hθ_new_not⟩ :=
          exists_homog_pos_not_mem_biUnion mdeg hs_pos m_gen hmdeg_gen_pos S_ass hS_prime hS_hom hS_not
        have hθ_new_reg : IsSMulRegular (R ⧸ Ik) θ_new := by
          by_contra hnot
          unfold IsSMulRegular Function.Injective at hnot
          push Not at hnot
          obtain ⟨x, y, hxy, hne_xy⟩ := hnot
          have hzd : θ_new ∈ ⋃ P ∈ associatedPrimes R (R ⧸ Ik), (P : Set R) := by
            rw [biUnion_associatedPrimes_eq_zero_divisors]
            exact ⟨x - y, sub_ne_zero.mpr hne_xy, by rw [smul_sub, hxy, sub_self]⟩
          rcases Set.mem_iUnion₂.mp hzd with ⟨P, hPass, hmemP⟩
          exact hθ_new_not P (hfin_ass.mem_toFinset.mpr hPass) hmemP
        let θ' : Fin (k + 1) → R := Fin.snoc θ θ_new
        let deg' : Fin (k + 1) → ℕ := Fin.snoc deg deg_new
        refine ⟨θ', deg', ?_, ?_, ?_, ?_, ?_⟩
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simpa [θ'] using hθ_new_m
          · intro j; simpa [θ'] using hθm j
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simpa [deg'] using hdeg_new_pos
          · intro j; simpa [deg'] using hdeg_pos j
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simpa [θ', deg'] using hθ_new_hom
          · intro j; simpa [θ', deg'] using hθ_hom j
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · have hspan_eq : Ideal.span { x : R | ∃ j : Fin (k + 1), j < Fin.last k ∧ θ' j = x } = Ik := by
              congr 1; ext x
              simp only [Set.mem_ofPred_eq, Set.mem_range]
              constructor
              · rintro ⟨j, hj, rfl⟩
                have hlt : j.val < k := hj
                refine ⟨⟨j.val, hlt⟩, ?_⟩
                have h1 : Fin.snoc (α := fun _ => R) θ θ_new (⟨j.val, hlt⟩ : Fin k).castSucc = θ ⟨j.val, hlt⟩ := by
                  simp only [Fin.snoc_castSucc]
                exact h1.symm.trans (congrArg θ' (Fin.ext rfl))
              · rintro ⟨j, rfl⟩
                exact ⟨j.castSucc, Fin.castSucc_lt_last j, by simp [θ']⟩
            rw [hspan_eq]
            simpa [θ'] using hθ_new_reg
          · intro i₀
            have hspan_eq : Ideal.span { x : R | ∃ j : Fin (k + 1), j < i₀.castSucc ∧ θ' j = x } =
                Ideal.span { x : R | ∃ j : Fin k, j < i₀ ∧ θ j = x } := by
              congr 1; ext x
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨j, hj, rfl⟩
                have hlt : j.val < i₀.val := hj
                refine ⟨⟨j.val, lt_trans hlt i₀.isLt⟩, hlt, ?_⟩
                have h1 : Fin.snoc (α := fun _ => R) θ θ_new (⟨j.val, lt_trans hlt i₀.isLt⟩ : Fin k).castSucc =
                    θ ⟨j.val, lt_trans hlt i₀.isLt⟩ := by
                  simp only [Fin.snoc_castSucc]
                exact h1.symm.trans (congrArg θ' (Fin.ext rfl))
              · rintro ⟨j, hj, rfl⟩
                exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, by simp [θ']⟩
            rw [hspan_eq]
            simpa [θ'] using hpref i₀
        · intro p hp
          have hIk_le : Ik ≤ Ideal.span (Set.range θ') := Ideal.span_mono (by
            rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, by simp [θ']⟩)
          let π : (R ⧸ Ik) →ₗ[R] (R ⧸ Ideal.span (Set.range θ')) :=
            Submodule.factor hIk_le
          have hπ_surj : Function.Surjective π := Submodule.factor_surjective hIk_le
          have hπ_ker : ∀ m : R ⧸ Ik, π m = 0 ↔ ∃ n : R ⧸ Ik, θ_new • n = m := by
            intro m
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
            change Ideal.Quotient.mk (Ideal.span (Set.range θ')) r = 0 ↔ _
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have hspan_sup : Ideal.span (Set.range θ') = Ik ⊔ Ideal.span {θ_new} := by
              apply le_antisymm
              · rw [Ideal.span_le]
                rintro _ ⟨i, rfl⟩
                refine Fin.lastCases ?_ ?_ i
                · exact Ideal.mem_sup_right (Ideal.subset_span (by simp [θ']))
                · intro j; exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, by simp [θ']⟩)
              · refine sup_le hIk_le ?_
                rw [Ideal.span_singleton_le_iff_mem]
                exact Ideal.subset_span ⟨Fin.last k, by simp [θ']⟩
            rw [hspan_sup, Submodule.mem_sup]
            constructor
            · rintro ⟨a, haIk, b, hb, rfl⟩
              rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
              refine ⟨Ideal.Quotient.mk Ik c, ?_⟩
              change Ideal.Quotient.mk Ik (θ_new * c) = Ideal.Quotient.mk Ik (a + θ_new * c)
              rw [Ideal.Quotient.eq]
              have : θ_new * c - (a + θ_new * c) = -a := by ring
              rw [this]; exact Ik.neg_mem haIk
            · rintro ⟨n, hn⟩
              obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective n
              change Ideal.Quotient.mk Ik (θ_new * c) = Ideal.Quotient.mk Ik r at hn
              rw [Ideal.Quotient.eq] at hn
              refine ⟨r - θ_new * c, ?_, θ_new * c, Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, by ring⟩
              have : r - θ_new * c = -(θ_new * c - r) := by ring
              rw [this]; exact Ik.neg_mem hn
          exact cechExactAt_quot_of_regular f hθ_new_reg π hπ_surj hπ_ker
            (hcech p (by omega)) (hcech (p + 1) (by omega))
    obtain ⟨θ, deg, hθm, hdeg_pos, hθ_hom, hpref, _⟩ := hex_seq d le_rfl
    let Id : Ideal R := Ideal.span (Set.range θ)
    have hId_hom : IsHomogIdeal mdeg Id :=
      isHomogIdeal_span_homog mdeg (Set.range θ) (by rintro _ ⟨i, rfl⟩; exact ⟨deg i, hθ_hom i⟩)
    -- Step 2: Every generator `f i` is nilpotent modulo `Id` via `ringKrullDim (R_𝔪 ⧸ J_d) = 0`!
    let A := Localization.AtPrime 𝔪
    have : IsNoetherianRing A := IsLocalization.isNoetherianRing 𝔪.primeCompl A hnoeth
    have hdimA_le : ringKrullDim A ≤ (d : WithBot ℕ∞) := by
      have hloc_le : ringKrullDim A ≤ ringKrullDim R := by
        rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
        refine iSup_le fun s => ?_
        let f' : Fin (s.length + 1) → PrimeSpectrum R :=
          fun i => ⟨Ideal.comap (algebraMap R A) (s i).asIdeal, Ideal.comap_isPrime _ _⟩
        have hf'_strict : StrictMono f' := fun i j hij => by
          have hlt : (s i).asIdeal < (s j).asIdeal := s.strictMono hij
          change (f' i).asIdeal < (f' j).asIdeal
          rw [SetLike.lt_iff_le_and_exists]
          refine ⟨Ideal.comap_mono hlt.le, ?_⟩
          obtain ⟨z, hz2, hz1⟩ := SetLike.exists_of_lt hlt
          obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq 𝔪.primeCompl z
          have hr2 : algebraMap R A r ∈ (s j).asIdeal := by
            have := (s j).asIdeal.mul_mem_left (algebraMap R A t.1) hz2
            rwa [IsLocalization.mk'_spec'] at this
          have hr1 : algebraMap R A r ∉ (s i).asIdeal := fun h => by
            have hu : IsUnit (algebraMap R A t.1) := IsLocalization.map_units A t
            have hmul : algebraMap R A t.1 * IsLocalization.mk' A r t ∈ (s i).asIdeal := by
              rwa [IsLocalization.mk'_spec']
            exact hz1 ((Ideal.unit_mul_mem_iff_mem (s i).asIdeal hu).mp hmul)
          exact ⟨r, hr2, hr1⟩
        let s' : LTSeries (PrimeSpectrum R) := ⟨s.length, f', fun i => hf'_strict i.castSucc_lt_succ⟩
        exact le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : WithBot ℕ∞)) s'
      exact hloc_le.trans (ringKrullDim_addMonoidAlgebra_le K M ⟨gens_raw, hgens_raw⟩)
    let rs : List A := (List.ofFn θ).map (algebraMap R A)
    have hrs_mem : ∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal A := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      rcases List.mem_ofFn.mp hr with ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔪 (θ i)).mpr (hθm i)
    have hrs_wreg : IsWeaklyRegular A rs :=
      IsWeaklyRegular.of_flat (S := A) (isWeaklyRegular_of_prefix_regular d θ hpref)
    have hdim_drop := ringKrullDim_quotient_ofList_add_length_aux d rs
      (by simp [rs, d]) hrs_mem hrs_wreg
    have hdim_quot0 : ringKrullDim (A ⧸ Ideal.ofList rs) ≤ 0 := by
      have hlen : (rs.length : WithBot ℕ∞) = (d : WithBot ℕ∞) := by simp [rs, d]
      rw [hlen] at hdim_drop
      have hle : ringKrullDim (A ⧸ Ideal.ofList rs) + (d : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
        hdim_drop.le.trans hdimA_le
      cases hq : ringKrullDim (A ⧸ Ideal.ofList rs) with
      | bot => exact bot_le
      | coe a =>
        cases a with
        | top =>
          rw [hq] at hle
          have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + (d : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := rfl
          rw [htop] at hle
          exact False.elim (not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top d)) hle)
        | coe n =>
          rw [hq] at hle
          have hn : n + d ≤ d := by exact_mod_cast hle
          have hn0 : n = 0 := by omega
          subst hn0; exact le_rfl
    have hofList_eq : Ideal.ofList rs = Ideal.map (algebraMap R A) Id := by
      have hof : ∀ l : List R, Ideal.ofList (l.map (algebraMap R A)) =
          Ideal.map (algebraMap R A) (Ideal.span { x | x ∈ l }) := by
        intro l
        induction l with
        | nil => simp [Ideal.ofList_nil]
        | cons a t ihl =>
          rw [List.map_cons, Ideal.ofList_cons, ihl, ← Set.image_singleton, ← Ideal.map_span,
            ← Ideal.map_sup, ← Ideal.span_union]
          congr 2; ext x; simp
      rw [hof (List.ofFn θ)]
      congr 2; ext x; simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
    have hprime_eq_max : ∀ Q : Ideal A, Q.IsPrime → Ideal.ofList rs ≤ Q → Q = IsLocalRing.maximalIdeal A :=
      eq_maximalIdeal_of_ringKrullDim_quotient_le_zero hdim_quot0
    have hgen_nilp : ∀ i : Fin s, ∃ N : ℕ, (f i) ^ N ∈ Id := by
      intro i
      have hrad : algebraMap R A (f i) ∈ (Ideal.ofList rs).radical := by
        rw [Ideal.radical_eq_sInf]
        refine Ideal.mem_sInf.mpr fun Q ⟨hle, hQ⟩ => ?_
        rw [hprime_eq_max Q hQ hle]
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔪 (f i)).mpr (Ideal.subset_span ⟨i, rfl⟩)
      rcases hrad with ⟨N, hN⟩
      rw [← map_pow, hofList_eq, IsLocalization.mem_map_algebraMap_iff 𝔪.primeCompl A] at hN
      rcases hN with ⟨⟨⟨a, haId⟩, u⟩, hu⟩
      have hmul : algebraMap R A (u.1 * (f i) ^ N) = algebraMap R A a := by
        rw [map_mul, mul_comm]; exact hu
      obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists 𝔪.primeCompl A).mp hmul
      let w_unit : R := v.1 * u.1
      have hw_not : w_unit ∉ 𝔪 := 𝔪.primeCompl.mul_mem v.2 u.2
      have hw_c0 : w_unit.coeff 0 ≠ 0 := by
        intro h0; exact hw_not (h𝔪_eq_ker.symm ▸ h0)
      have hw_mem : w_unit * (f i) ^ N ∈ Id := by
        have h1 : w_unit * (f i) ^ N = v.1 * a := by
          simp only [w_unit, mul_assoc]; exact hv
        rw [h1]; exact Id.mul_mem_left v.1 haId
      -- Extract the homogeneous component of degree `N * mdeg (m_gen i)`!
      have hpow_hom : IsHomog mdeg (N * mdeg (m_gen i)) ((f i) ^ N) :=
        isHomog_pow mdeg (isHomog_single mdeg (m_gen i) 1) N
      have hcomp := hId_hom (w_unit * (f i) ^ N) hw_mem (N * mdeg (m_gen i))
      rw [homPart_mul_homog mdeg hpow_hom, if_pos le_rfl, Nat.sub_self] at hcomp
      have hpart0 : homPart mdeg 0 w_unit = AddMonoidAlgebra.single 0 (w_unit.coeff 0) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro m
        rw [coeff_homPart, AddMonoidAlgebra.coeff_single]
        by_cases hm : m = 0
        · subst hm; simp [map_zero]
        · rw [if_neg (fun h => hm ((hmdeg_eq_zero m).mp h))]
          exact (Finsupp.single_eq_of_ne hm).symm
      rw [hpart0] at hcomp
      have hcancel := Id.mul_mem_left (AddMonoidAlgebra.single (0 : M) (w_unit.coeff 0)⁻¹) hcomp
      rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_zero, inv_mul_cancel₀ hw_c0] at hcancel
      change (1 : R) * (f i) ^ N ∈ Id at hcancel
      rw [one_mul] at hcancel
      exact ⟨N, hcancel⟩
    -- Step 3 & 4: Conclude via `isCohenMacaulay_of_homog_regular_seq_nilp`!
    have hm_gen_cl : ∀ m : M, ∃ e : Fin s → ℕ,
        AddMonoidAlgebra.single m (1 : K) = ∏ i : Fin s, (f i) ^ (e i) := by
      have hex_e : ∀ (x : Fin d → ℤ) (hx : x ∈ AddSubmonoid.closure (gens₀ : Set (Fin d → ℤ))),
          ∃ e : Fin s → ℕ, AddMonoidAlgebra.single (⟨x, hgens₀ ▸ hx⟩ : M) (1 : K) = ∏ i : Fin s, (f i) ^ (e i) := by
        intro x hx
        refine AddSubmonoid.closure_induction (motive := fun y hy =>
          ∃ e : Fin s → ℕ, AddMonoidAlgebra.single (⟨y, hgens₀ ▸ hy⟩ : M) (1 : K) = ∏ i : Fin s, (f i) ^ (e i))
          ?_ ?_ ?_ hx
        · intro y hy
          let i₀ : Fin s := eFin.symm ⟨y, hy⟩
          refine ⟨Pi.single i₀ 1, ?_⟩
          have hy_eq : (⟨y, hgens₀ ▸ AddSubmonoid.subset_closure hy⟩ : M) = m_gen i₀ :=
            Subtype.ext (congrArg (fun z : gens₀ => z.1) (eFin.apply_symm_apply ⟨y, hy⟩)).symm
          rw [hy_eq, Finset.prod_eq_single i₀]
          · simp [f]
          · intro j _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        · refine ⟨0, ?_⟩
          simp; rfl
        · rintro x₁ x₂ hx₁ hx₂ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
          refine ⟨e₁ + e₂, ?_⟩
          have hmul : AddMonoidAlgebra.single (⟨x₁ + x₂, hgens₀ ▸ AddSubmonoid.add_mem _ hx₁ hx₂⟩ : M) (1 : K) =
              AddMonoidAlgebra.single (⟨x₁, hgens₀ ▸ hx₁⟩ : M) (1 : K) *
                AddMonoidAlgebra.single (⟨x₂, hgens₀ ▸ hx₂⟩ : M) (1 : K) := by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]; rfl
          rw [hmul, he₁, he₂]
          simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      intro m
      exact hex_e m.1 (hgens₀.symm ▸ m.2)
    exact isCohenMacaulay_of_homog_regular_seq_nilp K M mdeg m_gen hm_gen_cl θ deg hdeg_pos hθ_hom hpref hgen_nilp

end MO167385

end FieldCase

theorem OMA.solution : type_of% @OMA.S_mo_167385.main :=
  fun k _ _ G _ M hfg hgen hsat =>
    MO167385.main_of_sharp_field
      (fun K _ _ M' h1 h2 h3 h4 =>
        MO167385.isCohenMacaulay_monoidAlgebra_sharp_field K M' h1 h2 h3 h4)
      k G M hfg hgen hsat
