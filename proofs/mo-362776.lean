import OMAStatements.S_mo_362776

/-!
# Disproof of MathOverflow #362776

Source: https://mathoverflow.net/questions/362776
Credit: @Andyi955

We disprove the universal statement by constructing a locally compact Hausdorff second-countable
commutative unital topological ring `R` and a discrete cocompact subring `D ⊂ R` for which
`SL_2(D)` is not a lattice in `SL_2(R)` (every measurable fundamental domain has infinite Haar
measure).

## Construction

* Let `K = LaurentSeries (ZMod 2)` be the field of formal Laurent series over `ZMod 2` with its
  `X`-adic valuation topology, and let `O ⊂ K` be its compact open valuation subring of formal
  power series `ZMod 2⟦X⟧`.
* Let `R = Πʳ (_ : ℕ), [K, O]` be the restricted product of countably many copies of `K` with
  respect to `O`. Then `R` is a locally compact Hausdorff second-countable commutative unital
  topological ring with compact open subring `U = {x : R | ∀ n, x n ∈ O}`.
* Let `D ⊂ R` be the subring of elements `(x_n)` having no strictly positive powers of `X` in any
  coordinate and having the same constant coefficient `(x_n).coeff 0` across all `n`. Then `D` is
  discrete (as `D ∩ {x ∈ U | (x 0).coeff 0 = 0} = {0}`), cocompact (as `R = D + U`), and
  countable.
* In `G = SL_2(R)` with `Γ = SL_2(D)`, for each `n : ℕ` let `w n ∈ G` be `diag(X⁻¹, X)` at
  coordinate `n` and `I_2` at all `m ≠ n`, and let `Uset n ⊂ K_U = SL_2(U)` be the congruence
  neighborhood where coordinate `n` is `≡ I_2 (mod X^2)` and coordinate `n + 1` is `≡ I_2 (mod X)`.
  Then `K_U` is covered by at most `2 ^ 12` left translates of `Uset n`, so each open set
  `B n = w n • Uset n` has Haar measure at least `μ K_U / 2 ^ 12 > 0`.
* The `Γ`-saturations `Γ • B n` are pairwise disjoint across `n : ℕ`, and for each `n` the
  translates `γ • B n` (`γ ∈ Γ`) are pairwise disjoint. Hence any measurable fundamental domain
  `F` of `Γ` in `G` satisfies `μ F ≥ ∑' n : ℕ, μ (B n) = ∞`.
-/

namespace Mo362776Disproof

open scoped Pointwise RestrictedProduct Topology ENNReal
open MeasureTheory Filter Set

/-! ### Section 1: The local field `K = LaurentSeries (ZMod 2)` and its valuation ring `O` -/

abbrev K : Type := LaurentSeries (ZMod 2)

noncomputable abbrev O : Subring K := (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer

lemma mem_O_iff (x : K) : x ∈ O ↔ ∀ k : ℤ, k < 0 → x.coeff k = 0 := by
  change Valued.v x ≤ (1 : WithZero (Multiplicative ℤ)) ↔ _
  have h := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (K := ZMod 2) (D := 0) (f := x)
  simpa using h

lemma isOpen_O : IsOpen (O : Set K) := Valued.isOpen_integer K

/-- Discrete uniformity and topology on `ZMod 2` for continuity of coefficient extraction. -/
local instance instUnifZMod2 : UniformSpace (ZMod 2) := ⊥

local instance instDiscreteZMod2 : DiscreteTopology (ZMod 2) := ⟨rfl⟩

lemma continuous_coeff (d : ℤ) : Continuous (fun x : K => x.coeff d) :=
  (LaurentSeries.uniformContinuous_coeff (K := ZMod 2) (uK := ⊥) d).continuous

/-- Map a sequence `f : ℕ → ZMod 2` to the corresponding power series in `O`. -/
noncomputable def ofSeq (f : ℕ → ZMod 2) : O :=
  ⟨HahnSeries.ofSuppBddBelow
    (fun k : ℤ => match k with
      | Int.ofNat m => f m
      | Int.negSucc _ => 0)
    ⟨0, fun k hk => by
      cases k with
      | ofNat m => exact Int.natCast_nonneg m
      | negSucc m => exact (hk rfl).elim⟩,
   by
    rw [mem_O_iff]
    intro k hk
    cases k with
    | ofNat m => exact absurd hk (not_lt.mpr (Int.natCast_nonneg m))
    | negSucc m => rfl⟩

lemma coeff_ofSeq_nat (f : ℕ → ZMod 2) (m : ℕ) : (ofSeq f).1.coeff (m : ℤ) = f m := rfl

lemma coeff_ofSeq_neg (f : ℕ → ZMod 2) {k : ℤ} (hk : k < 0) : (ofSeq f).1.coeff k = 0 :=
  (mem_O_iff (ofSeq f).1).mp (ofSeq f).2 k hk

lemma ofSeq_bijective : Function.Bijective ofSeq := by
  constructor
  · intro f g hfg
    funext m
    have h := congrArg (fun x : O => x.1.coeff (m : ℤ)) hfg
    simpa [coeff_ofSeq_nat] using h
  · intro x
    refine ⟨fun m => x.1.coeff (m : ℤ), Subtype.ext ?_⟩
    ext k
    cases k with
    | ofNat m => exact coeff_ofSeq_nat _ m
    | negSucc m =>
      rw [coeff_ofSeq_neg _ (Int.negSucc_lt_zero m),
        (mem_O_iff x.1).mp x.2 (Int.negSucc m) (Int.negSucc_lt_zero m)]

lemma continuous_ofSeq : Continuous ofSeq := by
  rw [continuous_induced_rng, continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Filter.tendsto_def]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  set D : ℕ := Int.toNat (-(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)) + 1)
  have hD_lt : WithZero.exp (-(D : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    rw [← WithZero.lt_log_iff_exp_lt (by simp)]
    have : -(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)) + 1 ≤ (D : ℤ) :=
      Int.self_le_toNat _
    omega
  have hopen : IsOpen {g : ℕ → ZMod 2 | ∀ m < D, g m = f m} := by
    have heq : {g : ℕ → ZMod 2 | ∀ m < D, g m = f m} =
        ⋂ m ∈ Finset.range D, (fun g : ℕ → ZMod 2 => g m) ⁻¹' {f m} := by
      ext g
      simp
    rw [heq]
    exact isOpen_biInter_finset fun m _ =>
      (isOpen_discrete {f m}).preimage (continuous_apply m)
  refine Filter.mem_of_superset (hopen.mem_nhds fun m _ => rfl) ?_
  intro g hg
  apply hγ
  change Valued.v.restrict ((ofSeq g).1 - (ofSeq f).1) < ↑γ
  rw [Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt ?_ hD_lt
  rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro k hk
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  cases k with
  | ofNat m =>
    have hm : m < D := Int.ofNat_lt.mp hk
    exact hg m hm
  | negSucc m =>
    rw [coeff_ofSeq_neg _ (Int.negSucc_lt_zero m), coeff_ofSeq_neg _ (Int.negSucc_lt_zero m)]

/-- `O` is homeomorphic to `ℕ → ZMod 2`. -/
noncomputable def homeoO : (ℕ → ZMod 2) ≃ₜ O :=
  continuous_ofSeq.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ofSeq ofSeq_bijective)

instance instCompactO : CompactSpace O := homeoO.compactSpace

instance instCompactOSet : CompactSpace (O : Set K) := instCompactO

instance instSecondCountableO : SecondCountableTopology O :=
  homeoO.symm.isEmbedding.secondCountableTopology

instance instSecondCountableOSet : SecondCountableTopology (O : Set K) := instSecondCountableO

/-! ### Section 2: The restricted product ring `R` and discrete cocompact subring `D` -/

abbrev R : Type := Πʳ (_ : ℕ), [K, O]

instance instFactOpenO : Fact (∀ _ : ℕ, IsOpen (O : Set K)) := ⟨fun _ => isOpen_O⟩

/-- The compact open subring `U = Π n, O` inside `R`. -/
def U : Set R := {x : R | ∀ n : ℕ, x n ∈ O}

lemma range_structureMap_eq_U :
    Set.range (RestrictedProduct.structureMap (fun _ : ℕ => K) (fun _ : ℕ => (O : Set K))
      (𝓕 := cofinite)) = U :=
  RestrictedProduct.range_structureMap (fun _ : ℕ => K) (fun _ : ℕ => (O : Set K))

lemma isOpen_U : IsOpen U := by
  rw [← range_structureMap_eq_U]
  exact (RestrictedProduct.isOpenEmbedding_structureMap (fun _ : ℕ => isOpen_O)).isOpen_range

lemma isCompact_U : IsCompact U := by
  rw [← range_structureMap_eq_U]
  exact isCompact_range
    (RestrictedProduct.isOpenEmbedding_structureMap (fun _ : ℕ => isOpen_O)).continuous

lemma secondCountable_U : SecondCountableTopology U := by
  have hhomeo : (Π _ : ℕ, (O : Set K)) ≃ₜ U :=
    (RestrictedProduct.isOpenEmbedding_structureMap (fun _ : ℕ => isOpen_O)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr range_structureMap_eq_U)
  exact hhomeo.symm.isEmbedding.secondCountableTopology

/-- Helper: product of Laurent series with vanishing positive-degree coefficients. -/
lemma coeff_mul_eq_zero_of_pos {a b : K}
    (ha : ∀ k : ℤ, 0 < k → a.coeff k = 0)
    (hb : ∀ k : ℤ, 0 < k → b.coeff k = 0)
    {k : ℤ} (hk : 0 < k) : (a * b).coeff k = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_add : p.1 + p.2 = k := (Finset.mem_antidiagonal.mp hp).2.2
  by_cases h1 : 0 < p.1
  · rw [ha p.1 h1, zero_mul]
  · have h2 : 0 < p.2 := by omega
    rw [hb p.2 h2, mul_zero]

lemma coeff_mul_zero_of_no_pos {a b : K}
    (ha : ∀ k : ℤ, 0 < k → a.coeff k = 0)
    (hb : ∀ k : ℤ, 0 < k → b.coeff k = 0) :
    (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  rw [HahnSeries.coeff_mul]
  by_cases h0 : (0, 0) ∈ Finset.antidiagonal a.isPWO_support b.isPWO_support 0
  · rw [Finset.sum_eq_single (0, 0)]
    · intro p hp hne
      have hp_add : p.1 + p.2 = 0 := (Finset.mem_antidiagonal.mp hp).2.2
      have h1_ne : p.1 ≠ 0 := by
        intro h1
        apply hne
        ext
        · exact h1
        · omega
      rcases lt_or_gt_of_ne h1_ne with h1 | h1
      · have h2 : 0 < p.2 := by omega
        rw [hb p.2 h2, mul_zero]
      · rw [ha p.1 h1, zero_mul]
    · intro habs; exact (habs h0).elim
  · rw [Finset.sum_eq_zero]
    · by_cases ha0 : a.coeff 0 = 0
      · simp [ha0]
      · by_cases hb0 : b.coeff 0 = 0
        · simp [hb0]
        · exfalso
          apply h0
          rw [Finset.mem_antidiagonal]
          exact ⟨ha0, hb0, add_zero 0⟩
    · intro p hp
      have hp_add : p.1 + p.2 = 0 := (Finset.mem_antidiagonal.mp hp).2.2
      have h1_ne : p.1 ≠ 0 := by
        intro h1
        have h2 : p.2 = 0 := by omega
        apply h0
        have : p = (0, 0) := Prod.ext h1 h2
        rwa [← this]
      rcases lt_or_gt_of_ne h1_ne with h1 | h1
      · have h2 : 0 < p.2 := by omega
        rw [hb p.2 h2, mul_zero]
      · rw [ha p.1 h1, zero_mul]

/-- The discrete cocompact subring `D ⊂ R`. -/
noncomputable def D : Subring R where
  carrier := {x : R | (∀ n : ℕ, ∀ k : ℤ, 0 < k → (x n).coeff k = 0) ∧
                      (∀ n : ℕ, (x n).coeff 0 = (x 0).coeff 0)}
  one_mem' := by
    refine ⟨fun n k hk => ?_, fun n => rfl⟩
    change (1 : K).coeff k = 0
    rw [HahnSeries.coeff_one]
    simp [ne_of_gt hk]
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => rfl⟩
  add_mem' := fun {x y} hx hy => by
    refine ⟨fun n k hk => ?_, fun n => ?_⟩
    · change (x n + y n).coeff k = 0
      rw [HahnSeries.coeff_add, hx.1 n k hk, hy.1 n k hk, add_zero]
    · change (x n + y n).coeff 0 = (x 0 + y 0).coeff 0
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hx.2 n, hy.2 n]
  neg_mem' := fun {x} hx => by
    refine ⟨fun n k hk => ?_, fun n => ?_⟩
    · change (-x n).coeff k = 0
      rw [HahnSeries.coeff_neg, hx.1 n k hk, neg_zero]
    · change (-x n).coeff 0 = (-x 0).coeff 0
      rw [HahnSeries.coeff_neg, HahnSeries.coeff_neg, hx.2 n]
  mul_mem' := fun {x y} hx hy => by
    refine ⟨fun n k hk => ?_, fun n => ?_⟩
    · change (x n * y n).coeff k = 0
      exact coeff_mul_eq_zero_of_pos (hx.1 n) (hy.1 n) hk
    · change (x n * y n).coeff 0 = (x 0 * y 0).coeff 0
      rw [coeff_mul_zero_of_no_pos (hx.1 n) (hy.1 n),
        coeff_mul_zero_of_no_pos (hx.1 0) (hy.1 0), hx.2 n, hy.2 n]

lemma discreteTopology_D : DiscreteTopology D := by
  have hW_open : IsOpen (U ∩ {x : R | (x 0).coeff 0 = 0}) := by
    refine isOpen_U.inter ?_
    have hcont : Continuous (fun x : R => (x 0).coeff 0) :=
      (continuous_coeff 0).comp (RestrictedProduct.continuous_eval 0)
    exact (isOpen_discrete ({0} : Set (ZMod 2))).preimage hcont
  have hpre : ((↑) : D → R) ⁻¹' (U ∩ {x : R | (x 0).coeff 0 = 0}) = {0} := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · rintro ⟨hxU, hx0⟩
      apply DFunLike.ext
      intro n
      ext k
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · exact (mem_O_iff (x n)).mp (hxU n) k hk
      · rw [hx.2 n, hx0]; rfl
      · exact hx.1 n k hk
    · rintro rfl
      exact ⟨fun _ => zero_mem O, rfl⟩
  have hopen0 : IsOpen ({(0 : D)} : Set D) := by
    rw [← hpre]
    exact hW_open.preimage continuous_subtype_val
  rw [discreteTopology_iff_isOpen_singleton]
  intro d
  have htr : ((d + ·) : D → D) '' {(0 : D)} = {d} := by
    ext x; simp [eq_comm]
  rw [← htr]
  exact (Homeomorph.addLeft d).isOpenMap _ hopen0

/-- Principal part of a Laurent series: keeps strictly negative powers of `X`. -/
noncomputable def principalPart (a : K) : K :=
  HahnSeries.ofSuppBddBelow (fun k : ℤ => if k < 0 then a.coeff k else 0) <| by
    refine ⟨a.order, fun k hk => ?_⟩
    simp only [Function.mem_support, ne_eq] at hk
    split_ifs at hk with hlt
    · exact a.order_le_of_coeff_ne_zero hk
    · exact (hk rfl).elim

lemma coeff_principalPart (a : K) (k : ℤ) :
    (principalPart a).coeff k = if k < 0 then a.coeff k else 0 := rfl

lemma principalPart_eq_zero_of_mem_O {a : K} (ha : a ∈ O) : principalPart a = 0 := by
  ext k
  rw [coeff_principalPart]
  split_ifs with hk
  · exact (mem_O_iff a).mp ha k hk
  · rfl

lemma sub_principalPart_mem_O (a : K) : a - principalPart a ∈ O := by
  rw [mem_O_iff]
  intro k hk
  rw [HahnSeries.coeff_sub, coeff_principalPart, if_pos hk, sub_self]

/-- Every element of `R` splits as `d + u` with `d ∈ D` and `u ∈ U`. -/
lemma exists_add_mem_U (x : R) : ∃ d : D, ∃ u ∈ U, x = (d : R) + u := by
  let d0 : R := RestrictedProduct.mk (fun n => principalPart (x n)) <| by
    filter_upwards [x.2] with n hn
    have hn' : x n ∈ O := hn
    change principalPart (x n) ∈ O
    rw [principalPart_eq_zero_of_mem_O hn']
    exact zero_mem O
  have hd0 : d0 ∈ D := by
    refine ⟨fun n k hk => ?_, fun n => ?_⟩
    · change (principalPart (x n)).coeff k = 0
      rw [coeff_principalPart, if_neg (by omega)]
    · change (principalPart (x n)).coeff 0 = (principalPart (x 0)).coeff 0
      simp [coeff_principalPart]
  refine ⟨⟨d0, hd0⟩, x - d0, ?_, by abel⟩
  intro n
  exact sub_principalPart_mem_O (x n)

lemma compactSpace_quot : CompactSpace (R ⧸ D.toAddSubgroup) := by
  rw [← isCompact_univ_iff]
  have hsurj : (QuotientAddGroup.mk : R → R ⧸ D.toAddSubgroup) '' U = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨d, u, hu, hxu⟩ := exists_add_mem_U x
    refine ⟨u, hu, ?_⟩
    rw [QuotientAddGroup.eq]
    have hsub : -u + x = (d : R) := by rw [hxu]; abel
    rw [hsub]
    exact d.2
  rw [← hsurj]
  exact isCompact_U.image continuous_quot_mk

/-- `D` is countable. -/
lemma countable_D : Countable D := by
  let toFinsupp (a : K) : ℤ →₀ ZMod 2 :=
    let s : Set ℤ := {k : ℤ | k < 0 ∧ a.coeff k ≠ 0}
    have hs : s.Finite := (Set.finite_Ico a.order 0).subset fun k hk =>
      ⟨a.order_le_of_coeff_ne_zero hk.2, hk.1⟩
    Finsupp.onFinset hs.toFinset (fun k => if k < 0 then a.coeff k else 0) (fun k hk => by
      rw [Set.Finite.mem_toFinset]
      split_ifs at hk with hlt
      · exact ⟨hlt, hk⟩
      · exact (hk rfl).elim)
  let emb : D → ZMod 2 × (ℕ →₀ (ℤ →₀ ZMod 2)) := fun d =>
    ((d.1 0).coeff 0,
     Finsupp.onFinset
      ((Filter.eventually_cofinite.mp d.1.2).toFinset)
      (fun n => toFinsupp (d.1 n))
      (fun n hn => by
        rw [Set.Finite.mem_toFinset]
        intro hmem
        apply hn
        ext k
        simp only [toFinsupp, Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs with hlt
        · exact (mem_O_iff (d.1 n)).mp hmem k hlt
        · rfl))
  have hinj : Function.Injective emb := by
    intro d1 d2 h
    have h0 : (d1.1 0).coeff 0 = (d2.1 0).coeff 0 := congrArg Prod.fst h
    have h1 : ∀ n : ℕ, toFinsupp (d1.1 n) = toFinsupp (d2.1 n) := fun n => by
      have := congrArg (fun p => p.2 n) h
      simpa [emb] using this
    apply Subtype.ext
    apply DFunLike.ext
    intro n
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have := congrArg (fun f : ℤ →₀ ZMod 2 => f k) (h1 n)
      simpa [toFinsupp, hk] using this
    · rw [d1.2.2 n, d2.2.2 n, h0]
    · rw [d1.2.1 n k hk, d2.2.1 n k hk]
  exact Function.Injective.countable hinj

lemma secondCountable_R : SecondCountableTopology R := by
  have : Countable D := countable_D
  have : SecondCountableTopology U := secondCountable_U
  obtain ⟨B₀, hB₀_cnt, _, hB₀_basis⟩ := TopologicalSpace.exists_countable_basis U
  let B : Set (Set R) := ⋃ d : D, (fun s : Set U => ((d : R) + ·) '' (((↑) : U → R) '' s)) '' B₀
  have hB_cnt : B.Countable := Set.countable_iUnion fun _ => hB₀_cnt.image _
  refine ⟨⟨B, hB_cnt, ?_⟩⟩
  refine TopologicalSpace.ext_nhds fun x => ?_
  obtain ⟨d, u, hu, hxu⟩ := exists_add_mem_U x
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.nhds_generateFrom]
    refine le_iInf fun s => le_iInf fun ⟨hxs, hsB⟩ => ?_
    obtain ⟨d', s', hs'B₀, rfl⟩ := Set.mem_iUnion.mp hsB
    have hs'_open : IsOpen s' := hB₀_basis.isOpen hs'B₀
    have hopen_U_img : IsOpen (((↑) : U → R) '' s') :=
      isOpen_U.isOpenEmbedding_subtypeVal.isOpenMap s' hs'_open
    have hopen_tr : IsOpen (((d' : R) + ·) '' (((↑) : U → R) '' s')) :=
      (Homeomorph.addLeft (d' : R)).isOpenMap _ hopen_U_img
    exact Filter.le_principal_iff.mpr (hopen_tr.mem_nhds hxs)
  · intro V hV
    rw [TopologicalSpace.nhds_generateFrom]
    have hV_open : ∃ W ⊆ V, IsOpen W ∧ x ∈ W := mem_nhds_iff.mp hV
    obtain ⟨W, hWV, hW_open, hxW⟩ := hV_open
    let W' : Set U := ((↑) : U → R) ⁻¹' (((d : R) + ·) ⁻¹' W)
    have hW'_open : IsOpen W' :=
      (hW_open.preimage (continuous_const_add (d : R))).preimage continuous_subtype_val
    have huW' : (⟨u, hu⟩ : U) ∈ W' := by
      show (d : R) + u ∈ W
      rwa [← hxu]
    obtain ⟨s', hs'B₀, hus', hs'W'⟩ := hB₀_basis.mem_nhds_iff.mp (hW'_open.mem_nhds huW')
    let S : Set R := ((d : R) + ·) '' (((↑) : U → R) '' s')
    have hSB : S ∈ B := Set.mem_iUnion.mpr ⟨d, ⟨s', hs'B₀, rfl⟩⟩
    have hxS : x ∈ S := ⟨u, ⟨⟨u, hu⟩, hus', rfl⟩, hxu.symm⟩
    have hSV : S ⊆ V := by
      rintro y ⟨v, ⟨⟨v, hv⟩, hvs', rfl⟩, rfl⟩
      exact hWV (hs'W' hvs')
    exact Filter.mem_iInf_of_mem S (Filter.mem_iInf_of_mem ⟨hxS, hSB⟩
      (Filter.mem_principal.mpr hSV))

/-! ### Section 3: The group `G = SL_2(R)`, subgroup `Γ = SL_2(D)`, and disjoint translates -/

abbrev G : Type := Matrix.SpecialLinearGroup (Fin 2) R

noncomputable abbrev Γ : Subgroup G := (Matrix.SpecialLinearGroup.map (n := Fin 2) D.subtype).range

lemma countable_Γ : Countable Γ := by
  have : Countable D := countable_D
  have : Countable (Matrix (Fin 2) (Fin 2) D) :=
    Function.Injective.countable (f := fun M : Matrix (Fin 2) (Fin 2) D => fun i j => M i j)
      (fun _ _ h => Matrix.ext fun i j => congrFun (congrFun h i) j)
  have h1 : Countable (Matrix.SpecialLinearGroup (Fin 2) D) :=
    Function.Injective.countable Subtype.val_injective
  let f : Matrix.SpecialLinearGroup (Fin 2) D → Γ := fun g =>
    ⟨Matrix.SpecialLinearGroup.map D.subtype g, ⟨g, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨_, ⟨g, rfl⟩⟩
    exact ⟨g, rfl⟩
  exact hsurj.countable

/-- The open compact subgroup `K_U = SL_2(U) ⊂ SL_2(R)`. -/
def KU : Set G := {g : G | ∀ i j : Fin 2, g.1 i j ∈ U}

lemma one_mem_KU : (1 : G) ∈ KU := by
  intro i j m
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply_eq]
  · simp [Matrix.one_apply_ne h]

lemma isOpen_KU : IsOpen KU := by
  have heq : KU = ⋂ (p : Fin 2 × Fin 2), (fun g : G => g.1 p.1 p.2) ⁻¹' U := by
    ext g
    simp [KU]
  rw [heq]
  exact isOpen_iInter_of_finite fun p =>
    isOpen_U.preimage ((continuous_apply p.2).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id p.1))

/-- The congruence neighborhood `Uset n ⊂ K_U` around `1`. -/
def Uset (n : ℕ) : Set G :=
  {g : G | g ∈ KU ∧
    (∀ i j : Fin 2, ∀ k : Fin 2,
      ((g.1 i j) n - ((1 : G).1 i j) n).coeff (k : ℤ) = 0) ∧
    (∀ i j : Fin 2,
      ((g.1 i j) (n + 1) - ((1 : G).1 i j) (n + 1)).coeff 0 = 0)}

lemma isOpen_Uset (n : ℕ) : IsOpen (Uset n) := by
  have h1 : IsOpen {g : G | ∀ i j : Fin 2, ∀ k : Fin 2,
      ((g.1 i j) n - ((1 : G).1 i j) n).coeff (k : ℤ) = 0} := by
    have heq : {g : G | ∀ i j : Fin 2, ∀ k : Fin 2,
        ((g.1 i j) n - ((1 : G).1 i j) n).coeff (k : ℤ) = 0} =
        ⋂ (p : Fin 2 × Fin 2 × Fin 2),
          (fun g : G => ((g.1 p.1 p.2.1) n - ((1 : G).1 p.1 p.2.1) n).coeff (p.2.2 : ℤ)) ⁻¹' {0} := by
      ext g; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun p => (isOpen_discrete ({0} : Set (ZMod 2))).preimage ?_
    have hcont_entry : Continuous (fun g : G => (g.1 p.1 p.2.1) n) :=
      (RestrictedProduct.continuous_eval n).comp
        ((continuous_apply p.2.1).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id p.1))
    exact (continuous_coeff (p.2.2 : ℤ)).comp (hcont_entry.sub continuous_const)
  have h2 : IsOpen {g : G | ∀ i j : Fin 2,
      ((g.1 i j) (n + 1) - ((1 : G).1 i j) (n + 1)).coeff 0 = 0} := by
    have heq : {g : G | ∀ i j : Fin 2,
        ((g.1 i j) (n + 1) - ((1 : G).1 i j) (n + 1)).coeff 0 = 0} =
        ⋂ (p : Fin 2 × Fin 2),
          (fun g : G => ((g.1 p.1 p.2) (n + 1) - ((1 : G).1 p.1 p.2) (n + 1)).coeff 0) ⁻¹' {0} := by
      ext g; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun p => (isOpen_discrete ({0} : Set (ZMod 2))).preimage ?_
    have hcont_entry : Continuous (fun g : G => (g.1 p.1 p.2) (n + 1)) :=
      (RestrictedProduct.continuous_eval (n + 1)).comp
        ((continuous_apply p.2).comp (Matrix.SpecialLinearGroup.continuous_apply id continuous_id p.1))
    exact (continuous_coeff 0).comp (hcont_entry.sub continuous_const)
  exact isOpen_KU.inter (h1.inter h2)

lemma inv_mem_KU {g : G} (hg : g ∈ KU) : g⁻¹ ∈ KU := by
  intro i j m
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact hg 1 1 m
  · exact neg_mem (hg 0 1 m)
  · exact neg_mem (hg 1 0 m)
  · exact hg 0 0 m

lemma mul_mem_KU {g h : G} (hg : g ∈ KU) (hh : h ∈ KU) : g * h ∈ KU := by
  intro i j m
  change (∑ l : Fin 2, g.1 i l * h.1 l j) m ∈ O
  rw [Fin.sum_univ_two]
  exact add_mem (mul_mem (hg i 0 m) (hh 0 j m)) (mul_mem (hg i 1 m) (hh 1 j m))

/-- For power series in `O`, `(a * b).coeff k` for `k ≥ 0` depends only on `coeff j` for `0 ≤ j ≤ k`. -/
lemma coeff_mul_congr_of_mem_O {a b1 b2 : K} (ha : a ∈ O) (hb1 : b1 ∈ O) (hb2 : b2 ∈ O)
    {k : ℕ} (h : ∀ j : ℕ, j ≤ k → b1.coeff (j : ℤ) = b2.coeff (j : ℤ)) :
    (a * b1).coeff (k : ℤ) = (a * b2).coeff (k : ℤ) := by
  rw [← sub_eq_zero, ← HahnSeries.coeff_sub, ← mul_sub]
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_add : p.1 + p.2 = (k : ℤ) := (Finset.mem_antidiagonal.mp hp).2.2
  by_cases h1 : p.1 < 0
  · rw [(mem_O_iff a).mp ha p.1 h1, zero_mul]
  · by_cases h2 : p.2 < 0
    · rw [HahnSeries.coeff_sub, (mem_O_iff b1).mp hb1 p.2 h2, (mem_O_iff b2).mp hb2 p.2 h2,
        sub_self, mul_zero]
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h2)
      have hmk : m ≤ k := by omega
      rw [hm, HahnSeries.coeff_sub, h m hmk, sub_self, mul_zero]

lemma coeff_mul_congr_left_of_mem_O {a1 a2 b : K} (ha1 : a1 ∈ O) (ha2 : a2 ∈ O) (hb : b ∈ O)
    {k : ℕ} (h : ∀ j : ℕ, j ≤ k → a1.coeff (j : ℤ) = a2.coeff (j : ℤ)) :
    (a1 * b).coeff (k : ℤ) = (a2 * b).coeff (k : ℤ) := by
  rw [mul_comm a1 b, mul_comm a2 b]
  exact coeff_mul_congr_of_mem_O hb ha1 ha2 h

/-- Finite quotient signature for `K_U` at coordinates `n` and `n + 1`. -/
abbrev Sig : Type := (Fin 2 → Fin 2 → Fin 2 → ZMod 2) × (Fin 2 → Fin 2 → ZMod 2)

noncomputable def sig (n : ℕ) (g : G) : Sig :=
  (fun i j k => ((g.1 i j) n).coeff (k : ℤ),
   fun i j => ((g.1 i j) (n + 1)).coeff 0)

lemma inv_mul_mem_Uset_of_sig_eq {n : ℕ} {g h : G} (hg : g ∈ KU) (hh : h ∈ KU)
    (hsig : sig n g = sig n h) : g⁻¹ * h ∈ Uset n := by
  have h1 : ∀ i j : Fin 2, ∀ k : Fin 2, ((g.1 i j) n).coeff (k : ℤ) = ((h.1 i j) n).coeff (k : ℤ) :=
    fun i j k => congrArg (fun s : Sig => s.1 i j k) hsig
  have h2 : ∀ i j : Fin 2, ((g.1 i j) (n + 1)).coeff 0 = ((h.1 i j) (n + 1)).coeff 0 :=
    fun i j => congrArg (fun s : Sig => s.2 i j) hsig
  refine ⟨mul_mem_KU (inv_mem_KU hg) hh, ?_, ?_⟩
  · intro i j k
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    have hmul : ((g⁻¹ * h).1 i j) n =
        (g⁻¹.1 i 0) n * (h.1 0 j) n + (g⁻¹.1 i 1) n * (h.1 1 j) n := by
      change (∑ l : Fin 2, g⁻¹.1 i l * h.1 l j) n = _
      rw [Fin.sum_univ_two]; rfl
    have hone : ((1 : G).1 i j) n =
        (g⁻¹.1 i 0) n * (g.1 0 j) n + (g⁻¹.1 i 1) n * (g.1 1 j) n := by
      have hgg : (g⁻¹ * g : G) = 1 := inv_mul_cancel g
      rw [← hgg]
      change (∑ l : Fin 2, g⁻¹.1 i l * g.1 l j) n = _
      rw [Fin.sum_univ_two]; rfl
    rw [hmul, hone, HahnSeries.coeff_add, HahnSeries.coeff_add]
    congr 1
    · exact coeff_mul_congr_of_mem_O (inv_mem_KU hg i 0 n) (hh 0 j n) (hg 0 j n)
        (fun m hm => (h1 0 j ⟨m, by omega⟩).symm)
    · exact coeff_mul_congr_of_mem_O (inv_mem_KU hg i 1 n) (hh 1 j n) (hg 1 j n)
        (fun m hm => (h1 1 j ⟨m, by omega⟩).symm)
  · intro i j
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    have hmul : ((g⁻¹ * h).1 i j) (n + 1) =
        (g⁻¹.1 i 0) (n + 1) * (h.1 0 j) (n + 1) + (g⁻¹.1 i 1) (n + 1) * (h.1 1 j) (n + 1) := by
      change (∑ l : Fin 2, g⁻¹.1 i l * h.1 l j) (n + 1) = _
      rw [Fin.sum_univ_two]; rfl
    have hone : ((1 : G).1 i j) (n + 1) =
        (g⁻¹.1 i 0) (n + 1) * (g.1 0 j) (n + 1) + (g⁻¹.1 i 1) (n + 1) * (g.1 1 j) (n + 1) := by
      have hgg : (g⁻¹ * g : G) = 1 := inv_mul_cancel g
      rw [← hgg]
      change (∑ l : Fin 2, g⁻¹.1 i l * g.1 l j) (n + 1) = _
      rw [Fin.sum_univ_two]; rfl
    rw [hmul, hone, HahnSeries.coeff_add, HahnSeries.coeff_add]
    congr 1
    · exact coeff_mul_congr_of_mem_O (k := 0) (inv_mem_KU hg i 0 (n + 1)) (hh 0 j (n + 1))
        (hg 0 j (n + 1)) (fun m hm => by
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0; exact (h2 0 j).symm)
    · exact coeff_mul_congr_of_mem_O (k := 0) (inv_mem_KU hg i 1 (n + 1)) (hh 1 j (n + 1))
        (hg 1 j (n + 1)) (fun m hm => by
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0; exact (h2 1 j).symm)

lemma mul_inv_mem_Uset_of_mem_Uset {n : ℕ} {u1 u2 : G} (h1 : u1 ∈ Uset n) (h2 : u2 ∈ Uset n) :
    u2 * u1⁻¹ ∈ Uset n := by
  have heq1 : ∀ i j : Fin 2, ∀ k : Fin 2,
      ((u2.1 i j) n).coeff (k : ℤ) = ((u1.1 i j) n).coeff (k : ℤ) := fun i j k => by
    have a := sub_eq_zero.mp (by simpa [HahnSeries.coeff_sub] using h2.2.1 i j k)
    have b := sub_eq_zero.mp (by simpa [HahnSeries.coeff_sub] using h1.2.1 i j k)
    exact a.trans b.symm
  have heq2 : ∀ i j : Fin 2,
      ((u2.1 i j) (n + 1)).coeff 0 = ((u1.1 i j) (n + 1)).coeff 0 := fun i j => by
    have a := sub_eq_zero.mp (by simpa [HahnSeries.coeff_sub] using h2.2.2 i j)
    have b := sub_eq_zero.mp (by simpa [HahnSeries.coeff_sub] using h1.2.2 i j)
    exact a.trans b.symm
  refine ⟨mul_mem_KU h2.1 (inv_mem_KU h1.1), ?_, ?_⟩
  · intro i j k
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    have hmul : ((u2 * u1⁻¹).1 i j) n =
        (u2.1 i 0) n * (u1⁻¹.1 0 j) n + (u2.1 i 1) n * (u1⁻¹.1 1 j) n := by
      change (∑ l : Fin 2, u2.1 i l * u1⁻¹.1 l j) n = _
      rw [Fin.sum_univ_two]; rfl
    have hone : ((1 : G).1 i j) n =
        (u1.1 i 0) n * (u1⁻¹.1 0 j) n + (u1.1 i 1) n * (u1⁻¹.1 1 j) n := by
      have hgg : (u1 * u1⁻¹ : G) = 1 := mul_inv_cancel u1
      rw [← hgg]
      change (∑ l : Fin 2, u1.1 i l * u1⁻¹.1 l j) n = _
      rw [Fin.sum_univ_two]; rfl
    rw [hmul, hone, HahnSeries.coeff_add, HahnSeries.coeff_add]
    congr 1
    · exact coeff_mul_congr_left_of_mem_O (h2.1 i 0 n) (h1.1 i 0 n) (inv_mem_KU h1.1 0 j n)
        (fun m hm => heq1 i 0 ⟨m, by omega⟩)
    · exact coeff_mul_congr_left_of_mem_O (h2.1 i 1 n) (h1.1 i 1 n) (inv_mem_KU h1.1 1 j n)
        (fun m hm => heq1 i 1 ⟨m, by omega⟩)
  · intro i j
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    have hmul : ((u2 * u1⁻¹).1 i j) (n + 1) =
        (u2.1 i 0) (n + 1) * (u1⁻¹.1 0 j) (n + 1) + (u2.1 i 1) (n + 1) * (u1⁻¹.1 1 j) (n + 1) := by
      change (∑ l : Fin 2, u2.1 i l * u1⁻¹.1 l j) (n + 1) = _
      rw [Fin.sum_univ_two]; rfl
    have hone : ((1 : G).1 i j) (n + 1) =
        (u1.1 i 0) (n + 1) * (u1⁻¹.1 0 j) (n + 1) + (u1.1 i 1) (n + 1) * (u1⁻¹.1 1 j) (n + 1) := by
      have hgg : (u1 * u1⁻¹ : G) = 1 := mul_inv_cancel u1
      rw [← hgg]
      change (∑ l : Fin 2, u1.1 i l * u1⁻¹.1 l j) (n + 1) = _
      rw [Fin.sum_univ_two]; rfl
    rw [hmul, hone, HahnSeries.coeff_add, HahnSeries.coeff_add]
    congr 1
    · exact coeff_mul_congr_left_of_mem_O (k := 0) (h2.1 i 0 (n + 1)) (h1.1 i 0 (n + 1))
        (inv_mem_KU h1.1 0 j (n + 1)) (fun m hm => by
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0; exact heq2 i 0)
    · exact coeff_mul_congr_left_of_mem_O (k := 0) (h2.1 i 1 (n + 1)) (h1.1 i 1 (n + 1))
        (inv_mem_KU h1.1 1 j (n + 1)) (fun m hm => by
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0; exact heq2 i 1)

/-- The element `X = single 1 1` and its inverse `X⁻¹ = single (-1) 1` in `K`. -/
noncomputable def X : K := HahnSeries.single 1 1
noncomputable def Xinv : K := HahnSeries.single (-1) 1

lemma Xinv_mul_X : Xinv * X = 1 := by
  simp [Xinv, X, HahnSeries.single_mul_single]

lemma X_mul_Xinv : X * Xinv = 1 := by
  simp [Xinv, X, HahnSeries.single_mul_single]

lemma coeff_mul_Xinv (a : K) (k : ℤ) : (a * Xinv).coeff k = a.coeff (k + 1) := by
  have hk : k = (k + 1) + (-1) := by ring
  conv_lhs => rw [hk, Xinv]
  rw [HahnSeries.coeff_mul_single_add, mul_one]

lemma coeff_mul_Xinv_sq (a : K) (k : ℤ) : (a * Xinv * Xinv).coeff k = a.coeff (k + 2) := by
  rw [coeff_mul_Xinv, coeff_mul_Xinv]
  ring_nf

lemma X_mem_O : X ∈ O := by
  rw [mem_O_iff]
  intro k hk
  simp [X, ne_of_lt (lt_trans hk Int.zero_lt_one)]

/-- `w n ∈ SL_2(R)` is `diag(X⁻¹, X)` at coordinate `n` and `I_2` elsewhere. -/
noncomputable def wTopLeft (n : ℕ) : R :=
  RestrictedProduct.mk (fun m => if m = n then Xinv else 1) <| by
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton n).subset ?_
    intro m hm
    by_contra hne
    simp only [Set.mem_singleton_iff] at hne
    apply hm
    change (if m = n then Xinv else 1) ∈ O
    rw [if_neg hne]
    exact one_mem O

noncomputable def wBotRight (n : ℕ) : R :=
  RestrictedProduct.mk (fun m => if m = n then X else 1) <| by
    filter_upwards with m
    change (if m = n then X else 1) ∈ O
    split_ifs
    · exact X_mem_O
    · exact one_mem O

noncomputable def w (n : ℕ) : G :=
  ⟨!![wTopLeft n, 0; 0, wBotRight n], by
    rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    apply DFunLike.ext
    intro m
    change (if m = n then Xinv else 1) * (if m = n then X else 1) = 1
    split_ifs
    · exact Xinv_mul_X
    · exact one_mul 1⟩

lemma w_apply_diag00 (n m : ℕ) : ((w n).1 0 0) m = if m = n then Xinv else 1 := rfl
lemma w_apply_diag11 (n m : ℕ) : ((w n).1 1 1) m = if m = n then X else 1 := rfl
lemma w_apply_01 (n m : ℕ) : ((w n).1 0 1) m = 0 := rfl
lemma w_apply_10 (n m : ℕ) : ((w n).1 1 0) m = 0 := rfl

lemma w_inv_apply_diag00 (n m : ℕ) : (((w n)⁻¹).1 0 0) m = if m = n then X else 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  exact w_apply_diag11 n m

lemma w_inv_apply_diag11 (n m : ℕ) : (((w n)⁻¹).1 1 1) m = if m = n then Xinv else 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  exact w_apply_diag00 n m

lemma w_inv_apply_01 (n m : ℕ) : (((w n)⁻¹).1 0 1) m = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  change -((w n).1 0 1) m = 0
  simp [w_apply_01]

lemma w_inv_apply_10 (n m : ℕ) : (((w n)⁻¹).1 1 0) m = 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  change -((w n).1 1 0) m = 0
  simp [w_apply_10]

/-- The open sets `B n = w n • Uset n`. -/
def B (n : ℕ) : Set G := (w n) • Uset n

lemma isOpen_B (n : ℕ) : IsOpen (B n) :=
  (Homeomorph.mulLeft (w n)).isOpenMap _ (isOpen_Uset n)

/-- Lemma A: `Γ • B n` and `Γ • B m` are disjoint for `n ≠ m`. -/
lemma disjoint_orbits {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (⋃ γ : Γ, γ • B n) (⋃ γ : Γ, γ • B m) := by
  rw [Set.disjoint_left]
  rintro x hx1 hx2
  rcases Set.mem_iUnion.mp hx1 with ⟨γ1, y1, ⟨u1, hu1, rfl⟩, rfl⟩
  rcases Set.mem_iUnion.mp hx2 with ⟨γ2, y2, ⟨u2, hu2, rfl⟩, heq⟩
  let γ : Γ := γ2⁻¹ * γ1
  have hrel : (γ : G) * w n = w m * (u2 * u1⁻¹) := by
    have hmul : (γ1 : G) * (w n * u1) = (γ2 : G) * (w m * u2) := heq.symm
    have h1 : (γ : G) * (w n * u1) = w m * u2 := by
      change (γ2 : G)⁻¹ * (γ1 : G) * (w n * u1) = w m * u2
      rw [mul_assoc, hmul, ← mul_assoc, inv_mul_cancel, one_mul]
    calc (γ : G) * w n = (γ : G) * (w n * u1) * u1⁻¹ := by group
      _ = w m * u2 * u1⁻¹ := by rw [h1]
      _ = w m * (u2 * u1⁻¹) := by group
  have hu : u2 * u1⁻¹ ∈ KU := mul_mem_KU hu2.1 (inv_mem_KU hu1.1)
  have hγD : ∀ i j : Fin 2, (γ : G).1 i j ∈ D := by
    obtain ⟨γ0, hγ0⟩ := γ.2
    intro i j
    rw [← hγ0]
    exact (γ0.1 i j).2
  have hcol0 : ∀ i : Fin 2, ((γ : G).1 i 0) n * Xinv ∈ O := by
    intro i
    have hent := congrArg (fun M : G => (M.1 i 0) n) hrel
    have hlhs : (((γ : G) * w n).1 i 0) n = ((γ : G).1 i 0) n * Xinv := by
      change (∑ l : Fin 2, (γ : G).1 i l * (w n).1 l 0) n = _
      rw [Fin.sum_univ_two]
      change ((γ : G).1 i 0) n * ((w n).1 0 0) n + ((γ : G).1 i 1) n * ((w n).1 1 0) n = _
      rw [w_apply_diag00, if_pos rfl, w_apply_10, mul_zero, add_zero]
    have hrhs : ((w m * (u2 * u1⁻¹)).1 i 0) n = ((u2 * u1⁻¹).1 i 0) n := by
      change (∑ l : Fin 2, (w m).1 i l * (u2 * u1⁻¹).1 l 0) n = _
      rw [Fin.sum_univ_two]
      fin_cases i
      · dsimp
        change ((w m).1 0 0) n * ((u2 * u1⁻¹).1 0 0) n +
          ((w m).1 0 1) n * ((u2 * u1⁻¹).1 1 0) n = _
        rw [w_apply_diag00, if_neg hnm, w_apply_01, one_mul, zero_mul, add_zero]
        rfl
      · dsimp
        change ((w m).1 1 0) n * ((u2 * u1⁻¹).1 0 0) n +
          ((w m).1 1 1) n * ((u2 * u1⁻¹).1 1 0) n = _
        rw [w_apply_10, w_apply_diag11, if_neg hnm, zero_mul, one_mul, zero_add]
        rfl
    rw [hlhs, hrhs] at hent
    rw [hent]
    exact hu i 0 n
  have hzero : ∀ i : Fin 2, ((γ : G).1 i 0) n = 0 := by
    intro i
    ext k
    by_cases hk : 0 < k
    · exact (hγD i 0).1 n k hk
    · have hk' : k - 1 < 0 := by omega
      have h1 := (mem_O_iff _).mp (hcol0 i) (k - 1) hk'
      rw [coeff_mul_Xinv, sub_add_cancel] at h1
      exact h1
  have hdet1 : (((γ : G).1 0 0) n) * (((γ : G).1 1 1) n) -
      (((γ : G).1 0 1) n) * (((γ : G).1 1 0) n) = 1 := by
    have hd := congrArg (fun r : R => r n) (γ : G).2
    rw [Matrix.det_fin_two] at hd
    exact hd
  rw [hzero 0, hzero 1, zero_mul, mul_zero, sub_self] at hdet1
  exact zero_ne_one hdet1

/-- Lemma B: for each `n`, the translates `γ • B n` (`γ ∈ Γ`) are pairwise disjoint. -/
lemma pairwise_disjoint_B (n : ℕ) : Pairwise fun γ1 γ2 : Γ => Disjoint (γ1 • B n) (γ2 • B n) := by
  intro γ1 γ2 hne
  rw [Set.disjoint_left]
  rintro x hx1 hx2
  rcases hx1 with ⟨y1, ⟨u1, hu1, rfl⟩, rfl⟩
  rcases hx2 with ⟨y2, ⟨u2, hu2, rfl⟩, heq⟩
  let γ : Γ := γ2⁻¹ * γ1
  let u : G := u2 * u1⁻¹
  have hu : u ∈ Uset n := mul_inv_mem_Uset_of_mem_Uset hu1 hu2
  have hγ_eq : (γ : G) = w n * u * (w n)⁻¹ := by
    have hmul : (γ1 : G) * (w n * u1) = (γ2 : G) * (w n * u2) := heq.symm
    have h1 : (γ : G) * (w n * u1) = w n * u2 := by
      change (γ2 : G)⁻¹ * (γ1 : G) * (w n * u1) = w n * u2
      rw [mul_assoc, hmul, ← mul_assoc, inv_mul_cancel, one_mul]
    calc (γ : G) = (γ : G) * (w n * u1) * u1⁻¹ * (w n)⁻¹ := by group
      _ = w n * u2 * u1⁻¹ * (w n)⁻¹ := by rw [h1]
      _ = w n * u * (w n)⁻¹ := by simp [u, mul_assoc]
  have hγD : ∀ i j : Fin 2, (γ : G).1 i j ∈ D := by
    obtain ⟨γ0, hγ0⟩ := γ.2
    intro i j
    rw [← hγ0]
    exact (γ0.1 i j).2
  have hγ_ne : ∀ {m : ℕ}, m ≠ n → ∀ i j : Fin 2, ((γ : G).1 i j) m = (u.1 i j) m := by
    intro m hmn i j
    rw [hγ_eq]
    have hstep1 : ∀ a b : Fin 2, ((w n * u).1 a b) m = (u.1 a b) m := by
      intro a b
      change (∑ l : Fin 2, (w n).1 a l * u.1 l b) m = _
      rw [Fin.sum_univ_two]
      fin_cases a
      · dsimp
        change ((w n).1 0 0) m * (u.1 0 b) m + ((w n).1 0 1) m * (u.1 1 b) m = _
        rw [w_apply_diag00, if_neg hmn, w_apply_01, one_mul, zero_mul, add_zero]
      · dsimp
        change ((w n).1 1 0) m * (u.1 0 b) m + ((w n).1 1 1) m * (u.1 1 b) m = _
        rw [w_apply_10, w_apply_diag11, if_neg hmn, zero_mul, one_mul, zero_add]
    change (∑ l : Fin 2, (w n * u).1 i l * (w n)⁻¹.1 l j) m = _
    rw [Fin.sum_univ_two]
    fin_cases j
    · dsimp
      change ((w n * u).1 i 0) m * (((w n)⁻¹).1 0 0) m +
        ((w n * u).1 i 1) m * (((w n)⁻¹).1 1 0) m = _
      rw [hstep1, w_inv_apply_diag00, if_neg hmn, w_inv_apply_10, mul_one, mul_zero, add_zero]
    · dsimp
      change ((w n * u).1 i 0) m * (((w n)⁻¹).1 0 1) m +
        ((w n * u).1 i 1) m * (((w n)⁻¹).1 1 1) m = _
      rw [hstep1 i 1, w_inv_apply_01, w_inv_apply_diag11, if_neg hmn, mul_zero, mul_one, zero_add]
  have hconst : ∀ m : ℕ, ∀ i j : Fin 2,
      (((γ : G).1 i j) m).coeff 0 = (((1 : G).1 i j) m).coeff 0 := by
    intro m i j
    have hsucc : n + 1 ≠ n := Nat.succ_ne_self n
    have h0_n1 : (((γ : G).1 i j) (n + 1)).coeff 0 = (((1 : G).1 i j) (n + 1)).coeff 0 := by
      rw [hγ_ne hsucc i j]
      exact sub_eq_zero.mp (by simpa [HahnSeries.coeff_sub] using hu.2.2 i j)
    have h1_const : (((1 : G).1 i j) m).coeff 0 = (((1 : G).1 i j) (n + 1)).coeff 0 := by
      by_cases hij : i = j
      · subst hij; simp [Matrix.one_apply_eq]
      · simp [Matrix.one_apply_ne hij]
    rw [(hγD i j).2 m, ← (hγD i j).2 (n + 1), h0_n1, h1_const]
  have hneg_n : ∀ i j : Fin 2, ∀ k : ℤ, k < 0 → (((γ : G).1 i j) n).coeff k = 0 := by
    intro i j k hk
    have hstep1 : ∀ a b : Fin 2, ((w n * u).1 a b) n =
        (if a = 0 then Xinv else X) * (u.1 a b) n := by
      intro a b
      change (∑ l : Fin 2, (w n).1 a l * u.1 l b) n = _
      rw [Fin.sum_univ_two]
      fin_cases a
      · dsimp
        change ((w n).1 0 0) n * (u.1 0 b) n + ((w n).1 0 1) n * (u.1 1 b) n = _
        rw [w_apply_diag00, if_pos rfl, w_apply_01, zero_mul, add_zero]
      · dsimp
        change ((w n).1 1 0) n * (u.1 0 b) n + ((w n).1 1 1) n * (u.1 1 b) n = _
        rw [w_apply_10, w_apply_diag11, if_pos rfl, zero_mul, zero_add]
    have hent : ((γ : G).1 i j) n =
        (if i = 0 then Xinv else X) * (u.1 i j) n * (if j = 0 then X else Xinv) := by
      rw [hγ_eq]
      change (∑ l : Fin 2, (w n * u).1 i l * (w n)⁻¹.1 l j) n = _
      rw [Fin.sum_univ_two]
      fin_cases j
      · dsimp
        change ((w n * u).1 i 0) n * (((w n)⁻¹).1 0 0) n +
          ((w n * u).1 i 1) n * (((w n)⁻¹).1 1 0) n = _
        rw [hstep1, w_inv_apply_diag00, if_pos rfl, w_inv_apply_10, mul_zero, add_zero]
      · dsimp
        change ((w n * u).1 i 0) n * (((w n)⁻¹).1 0 1) n +
          ((w n * u).1 i 1) n * (((w n)⁻¹).1 1 1) n = _
        rw [hstep1 i 1, w_inv_apply_01, w_inv_apply_diag11, if_pos rfl, mul_zero, zero_add]
    rw [hent]
    fin_cases i <;> fin_cases j <;> dsimp
    · have hsimp : Xinv * (u.1 0 0) n * X = (u.1 0 0) n := by
        calc Xinv * (u.1 0 0) n * X = (Xinv * X) * (u.1 0 0) n := by ring
          _ = 1 * (u.1 0 0) n := by rw [Xinv_mul_X]
          _ = (u.1 0 0) n := one_mul _
      rw [hsimp]
      exact (mem_O_iff _).mp (hu.1 0 0 n) k hk
    · have hsimp : Xinv * (u.1 0 1) n * Xinv = (u.1 0 1) n * Xinv * Xinv := by ring
      rw [hsimp, coeff_mul_Xinv_sq]
      by_cases hk2 : k + 2 < 0
      · exact (mem_O_iff _).mp (hu.1 0 1 n) (k + 2) hk2
      · have h01 : k + 2 = 0 ∨ k + 2 = 1 := by omega
        rcases h01 with h0 | h1
        · rw [h0]
          simpa [HahnSeries.coeff_sub, Matrix.one_apply_ne] using hu.2.1 0 1 0
        · rw [h1]
          simpa [HahnSeries.coeff_sub, Matrix.one_apply_ne] using hu.2.1 0 1 1
    · have hmem : X * (u.1 1 0) n * X ∈ O := mul_mem (mul_mem X_mem_O (hu.1 1 0 n)) X_mem_O
      exact (mem_O_iff _).mp hmem k hk
    · have hsimp : X * (u.1 1 1) n * Xinv = (u.1 1 1) n := by
        calc X * (u.1 1 1) n * Xinv = (X * Xinv) * (u.1 1 1) n := by ring
          _ = 1 * (u.1 1 1) n := by rw [X_mul_Xinv]
          _ = (u.1 1 1) n := one_mul _
      rw [hsimp]
      exact (mem_O_iff _).mp (hu.1 1 1 n) k hk
  have hγ_one : (γ : G) = 1 := by
    ext i j m k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have h1_neg : (((1 : G).1 i j) m).coeff k = 0 :=
        (mem_O_iff _).mp (one_mem_KU i j m) k hk
      rw [h1_neg]
      by_cases hmn : m = n
      · subst hmn; exact hneg_n i j k hk
      · rw [hγ_ne hmn i j]
        exact (mem_O_iff _).mp (hu.1 i j m) k hk
    · exact hconst m i j
    · have h1_pos : (((1 : G).1 i j) m).coeff k = 0 := by
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
          change (1 : K).coeff k = 0
          rw [HahnSeries.coeff_one, if_neg (ne_of_gt hk)]
        · simp [Matrix.one_apply_ne hij]
      rw [h1_pos]
      exact (hγD i j).1 m k hk
  apply hne
  have hγ_sub : γ = 1 := Subtype.ext hγ_one
  exact (inv_mul_eq_one.mp hγ_sub).symm

/-- `KU` is covered by at most `Nat.card Sig` left translates of `Uset n`. -/
lemma measure_KU_le_card_mul_Uset (n : ℕ) [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] :
    μ KU ≤ (Nat.card Sig : ℝ≥0∞) * μ (Uset n) := by
  classical
  let instFin : Fintype Sig := Fintype.ofFinite Sig
  let S : Finset Sig := @Finset.univ Sig instFin
  have hcov : KU ⊆ ⋃ t ∈ S,
      if h : ∃ g ∈ KU, sig n g = t then h.choose • Uset n else ∅ := by
    intro g hg
    refine Set.mem_biUnion (@Finset.mem_univ Sig instFin (sig n g)) ?_
    have hex : ∃ g' ∈ KU, sig n g' = sig n g := ⟨g, hg, rfl⟩
    rw [dif_pos hex]
    refine ⟨hex.choose⁻¹ * g, inv_mul_mem_Uset_of_sig_eq hex.choose_spec.1 hg
      hex.choose_spec.2, ?_⟩
    simp [smul_eq_mul]
  calc μ KU
      ≤ μ (⋃ t ∈ S, if h : ∃ g ∈ KU, sig n g = t then h.choose • Uset n else ∅) :=
        measure_mono hcov
    _ ≤ ∑ t ∈ S, μ (if h : ∃ g ∈ KU, sig n g = t then h.choose • Uset n else ∅) :=
        measure_biUnion_finset_le S _
    _ ≤ ∑ _t ∈ S, μ (Uset n) := by
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs with h
        · rw [measure_smul]
        · simp
    _ = (S.card : ℝ≥0∞) * μ (Uset n) := by
        simp
    _ = (Nat.card Sig : ℝ≥0∞) * μ (Uset n) := by
        rw [show S.card = @Fintype.card Sig instFin from rfl, ← @Nat.card_eq_fintype_card Sig instFin]

/-! ### Section 4: Infinite covolume and final disproof -/

lemma no_finite_fundamentalDomain :
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure →
      ¬ ∃ F : Set G, IsFundamentalDomain Γ F μ ∧ μ F < ⊤ := by
  intro _ _ μ hμ ⟨F, hF, hfin⟩
  have : μ.IsHaarMeasure := hμ
  have : Countable Γ := countable_Γ
  have : SMulInvariantMeasure Γ G μ :=
    ⟨fun γ s _ => measure_preimage_mul μ (γ : G) s⟩
  have : MeasurableConstSMul Γ G :=
    ⟨fun γ => (continuous_const_mul (γ : G)).measurable⟩
  have hKU_pos : 0 < μ KU := isOpen_KU.measure_pos μ ⟨1, one_mem_KU⟩
  have hcard_pos : 0 < Nat.card Sig := Nat.card_pos
  let c : ℝ≥0∞ := μ KU / (Nat.card Sig : ℝ≥0∞)
  have hc_pos : 0 < c := by
    refine ENNReal.div_pos hKU_pos.ne' (ENNReal.natCast_ne_top _)
  have hc_le : ∀ n : ℕ, c ≤ μ ((⋃ γ : Γ, γ • B n) ∩ F) := by
    intro n
    have hdisj : Pairwise fun γ1 γ2 : Γ => Disjoint (γ1 • B n ∩ F) (γ2 • B n ∩ F) :=
      (pairwise_disjoint_B n).mono fun _ _ h => h.mono Set.inter_subset_left Set.inter_subset_left
    have hmeas : ∀ γ : Γ, NullMeasurableSet (γ • B n ∩ F) μ := fun γ =>
      (((Homeomorph.mulLeft (γ : G)).isOpenMap _ (isOpen_B n)).measurableSet.nullMeasurableSet).inter
        hF.nullMeasurableSet
    have heq : μ ((⋃ γ : Γ, γ • B n) ∩ F) = μ (B n) := by
      rw [Set.iUnion_inter, measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint) hmeas,
        ← hF.measure_eq_tsum (B n)]
    rw [heq]
    have hBn : μ (B n) = μ (Uset n) := by
      change μ ((w n) • Uset n) = μ (Uset n)
      exact measure_smul μ (w n) (Uset n)
    rw [hBn]
    rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hcard_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
    rw [mul_comm]
    exact measure_KU_le_card_mul_Uset n μ
  have hdisj_S : Pairwise fun n m : ℕ =>
      Disjoint ((⋃ γ : Γ, γ • B n) ∩ F) ((⋃ γ : Γ, γ • B m) ∩ F) :=
    fun _ _ hnm => (disjoint_orbits hnm).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_S : ∀ n : ℕ, NullMeasurableSet ((⋃ γ : Γ, γ • B n) ∩ F) μ := fun n =>
    ((isOpen_iUnion fun γ : Γ =>
      (Homeomorph.mulLeft (γ : G)).isOpenMap _ (isOpen_B n)).measurableSet.nullMeasurableSet).inter
      hF.nullMeasurableSet
  have hsum_le : ∑' n : ℕ, c ≤ μ F := by
    calc ∑' n : ℕ, c
        ≤ ∑' n : ℕ, μ ((⋃ γ : Γ, γ • B n) ∩ F) := ENNReal.tsum_le_tsum hc_le
      _ = μ (⋃ n : ℕ, (⋃ γ : Γ, γ • B n) ∩ F) :=
          (measure_iUnion₀ (hdisj_S.mono fun _ _ h => h.aedisjoint) hmeas_S).symm
      _ ≤ μ F := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
  have hsum_top : ∑' _n : ℕ, c = ⊤ :=
    ENNReal.tsum_const_eq_top_of_ne_zero hc_pos.ne'
  rw [hsum_top] at hsum_le
  exact not_lt_of_ge hsum_le hfin

end Mo362776Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362776.main) := by
  intro hmain
  have : SecondCountableTopology Mo362776Disproof.R := Mo362776Disproof.secondCountable_R
  let _ : MeasurableSpace Mo362776Disproof.G := borel Mo362776Disproof.G
  have : BorelSpace Mo362776Disproof.G := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) Mo362776Disproof.R) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → Mo362776Disproof.R))
  have : LocallyCompactSpace Mo362776Disproof.G :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
      (R := Mo362776Disproof.R)).locallyCompactSpace
  have hhaar : MeasureTheory.Measure.haar.IsHaarMeasure (G := Mo362776Disproof.G) := inferInstance
  have hres := hmain Mo362776Disproof.R Mo362776Disproof.D
    Mo362776Disproof.discreteTopology_D Mo362776Disproof.compactSpace_quot
    2 le_rfl MeasureTheory.Measure.haar hhaar
  exact Mo362776Disproof.no_finite_fundamentalDomain MeasureTheory.Measure.haar hhaar hres
