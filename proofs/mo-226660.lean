import OMAStatements.S_mo_226660
/- References:
Laurent Moret-Bailly, Is k((x,y)) a topological field? (2015), https://mathoverflow.net/questions/226660
Bernard Teissier, Valuations, deformations, and toric geometry (2003), Chevalley's lemma, https://webusers.imj-prg.fr/~bernard.teissier/documents/NewValfinal.pdf
M. F. Atiyah and I. G. Macdonald, Introduction to Commutative Algebra (1969), chapters 7, 10 and 11, https://doi.org/10.1201/9780429493638
The Stacks Project Authors, Existence of a dominating valuation ring, Tag 00IA, https://stacks.math.columbia.edu/tag/00IA
-/

universe u

namespace Mo226660

open Ideal IsLocalRing Module TensorProduct

section Helpers

private def quotMap {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (f : A →+* B) (h : I ≤ J.comap f) : A ⧸ I →+* B ⧸ J :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)

private lemma quotMap_mk {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (f : A →+* B) (h : I ≤ J.comap f) (a : A) :
    quotMap I J f h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a) :=
  rfl

end Helpers

section NoetherianCompletion

private lemma trunc_aeval_compat {A : Type*} [CommRing A] {s : Finset A}
    {m n : ℕ} (hle : m ≤ n)
    (hpow : ∀ k, MvPolynomial.idealOfVars (↥s) A ^ k ≤
      ((Ideal.span (s : Set A)) ^ k).comap
        (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom) :
    (Ideal.Quotient.factorPow (Ideal.span (s : Set A)) hle).comp
      ((quotMap (MvPolynomial.idealOfVars (↥s) A ^ n) ((Ideal.span (s : Set A)) ^ n)
        (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom (hpow n)).comp
        (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom) =
    (quotMap (MvPolynomial.idealOfVars (↥s) A ^ m) ((Ideal.span (s : Set A)) ^ m)
      (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom (hpow m)).comp
      (MvPowerSeries.truncTotalAlgHom (↥s) A m).toRingHom := by
  ext p
  change Ideal.Quotient.factorPow (Ideal.span (s : Set A)) hle
      (Ideal.Quotient.mk ((Ideal.span (s : Set A)) ^ n)
        ((MvPolynomial.aeval (Subtype.val : ↥s → A)) (MvPowerSeries.truncTotal n p))) =
    Ideal.Quotient.mk ((Ideal.span (s : Set A)) ^ m)
      ((MvPolynomial.aeval (Subtype.val : ↥s → A)) (MvPowerSeries.truncTotal m p))
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  exact hpow m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl p)

theorem adicCompletion_isNoetherianRing (A : Type*) [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) : IsNoetherianRing (AdicCompletion J A) := by
  classical
  have hJfg : J.FG := Ideal.fg_of_isNoetherianRing J
  obtain ⟨s, hs⟩ := hJfg
  subst hs
  let J0 : Ideal A := Ideal.span (s : Set A)
  let φ : MvPolynomial (↥s) A →ₐ[A] A := MvPolynomial.aeval (Subtype.val : ↥s → A)
  have hmapV : (MvPolynomial.idealOfVars (↥s) A).map φ.toRingHom = J0 := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span]
    congr 1
    ext x
    simp [φ]
  have hpow : ∀ k : ℕ, MvPolynomial.idealOfVars (↥s) A ^ k ≤ (J0 ^ k).comap φ.toRingHom := by
    intro k
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hmapV]
  let f : (n : ℕ) → MvPowerSeries (↥s) A →+* A ⧸ J0 ^ n := fun n =>
    (quotMap (MvPolynomial.idealOfVars (↥s) A ^ n) (J0 ^ n) φ.toRingHom (hpow n)).comp
      (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom
  let Ψ : MvPowerSeries (↥s) A →+* AdicCompletion J0 A :=
    AdicCompletion.liftRingHom J0 f (fun {m n} hle => trunc_aeval_compat hle hpow)
  have hΨ_C : ∀ a : A, Ψ (MvPowerSeries.C a) = algebraMap A (AdicCompletion J0 A) a := by
    intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hC : MvPowerSeries.C (σ := ↥s) a =
        ((MvPolynomial.C a : MvPolynomial (↥s) A) : MvPowerSeries (↥s) A) :=
      (MvPolynomial.coe_C a).symm
    have hcommC : MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.C a) =
        Ideal.Quotient.mk _ (MvPolynomial.C a) := by
      rw [hC]
      exact (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes (MvPolynomial.C a)
    change quotMap _ _ φ.toRingHom (hpow n)
      (MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.C a)) = _
    rw [hcommC, quotMap_mk]
    simp [φ]
  have hΨ_X : ∀ i : ↥s, Ψ (MvPowerSeries.X i) = algebraMap A (AdicCompletion J0 A) i.val := by
    intro i
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hX : MvPowerSeries.X i =
        ((MvPolynomial.X i : MvPolynomial (↥s) A) : MvPowerSeries (↥s) A) :=
      (MvPolynomial.coe_X i).symm
    have hcommX : MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.X i) =
        Ideal.Quotient.mk _ (MvPolynomial.X i) := by
      rw [hX]
      exact (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes (MvPolynomial.X i)
    change quotMap _ _ φ.toRingHom (hpow n)
      (MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.X i)) = _
    rw [hcommX, quotMap_mk]
    simp [φ]
  let K : Ideal (MvPowerSeries (↥s) A) := Ideal.span (Set.range (MvPowerSeries.X : ↥s → _))
  have hKmap : K.map Ψ = J0.map (algebraMap A (AdicCompletion J0 A)) := by
    dsimp only [K, J0]
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, i.property, (hΨ_X i).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨MvPowerSeries.X ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hΨ_X ⟨a, ha⟩⟩
  have hJ0_complete : IsAdicComplete (J0.map (algebraMap A (AdicCompletion J0 A)))
      (AdicCompletion J0 A) := AdicCompletion.isAdicComplete_self J0 ⟨s, rfl⟩
  have hHaus : IsHausdorff (K.map Ψ) (AdicCompletion J0 A) := by
    rw [hKmap]
    exact hJ0_complete.toIsHausdorff
  have hModSurj : Function.Surjective ((Ideal.Quotient.mk (K.map Ψ)).comp Ψ) := by
    intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ J0 y)
    refine ⟨MvPowerSeries.C a, ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, hΨ_C]
    rw [Ideal.Quotient.eq, hKmap, ← AdicCompletion.ker_evalOneₐ_eq_map J0 ⟨s, rfl⟩,
      RingHom.mem_ker, map_sub]
    change AdicCompletion.evalOneₐ J0 (algebraMap A (AdicCompletion J0 A) a) -
      AdicCompletion.evalOneₐ J0 y = 0
    simp [AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of, ha]
  have hSurj : Function.Surjective Ψ :=
    surjective_of_mk_map_comp_surjective Ψ hModSurj
  exact isNoetherianRing_of_surjective (MvPowerSeries (↥s) A) (AdicCompletion J0 A) Ψ hSurj

end NoetherianCompletion


end Mo226660

namespace Mo226660

open Set Filter Topology

section Basis
variable {K : Type*} [Field K] (G : ℕ → AddSubgroup K)

private def ball (x : K) (n : ℕ) : Set K := {y | y - x ∈ G n}

private def topo (hG : Antitone G) : TopologicalSpace K where
  IsOpen s := ∀ x ∈ s, ∃ n, ball G x n ⊆ s
  isOpen_univ := fun _ _ => ⟨0, subset_univ _⟩
  isOpen_inter := by
    intro s t hs ht x hx
    obtain ⟨n, hn⟩ := hs x hx.1
    obtain ⟨m, hm⟩ := ht x hx.2
    refine ⟨max n m, fun y hy => ⟨hn ?_, hm ?_⟩⟩
    · exact hG (le_max_left n m) hy
    · exact hG (le_max_right n m) hy
  isOpen_sUnion := by
    intro s hs x hx
    obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
    obtain ⟨n, hn⟩ := hs t ht x hxt
    exact ⟨n, hn.trans (subset_sUnion_of_mem ht)⟩

private lemma ball_open (hG : Antitone G) (x : K) (n : ℕ) :
    @IsOpen K (topo G hG) (ball G x n) := by
  intro y hy
  refine ⟨n, fun z hz => ?_⟩
  change z - x ∈ G n
  rw [show z - x = (z - y) + (y - x) by ring]
  exact (G n).add_mem hz hy

private lemma ball_basis (hG : Antitone G) (x : K) :
    (@nhds K (topo G hG) x).HasBasis (fun _ : ℕ => True) (ball G x) := by
  letI := topo G hG
  apply Filter.hasBasis_iff.mpr
  intro s
  constructor
  · intro hs
    obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := ht x hxt
    exact ⟨n, trivial, hn.trans hts⟩
  · rintro ⟨n, -, hn⟩
    apply mem_of_superset ((ball_open G hG x n).mem_nhds ?_) hn
    change x - x ∈ G n
    simpa only [sub_self] using (G n).zero_mem

private theorem field_topo (hG : Antitone G)
    (hmul : ∀ n x y, x ∈ G n → y ∈ G n → x * y ∈ G n)
    (hsmul : ∀ (x : K) n, ∃ m, ∀ y ∈ G m, x * y ∈ G n)
    (hinv : ∀ n, ∃ m, ∀ y ∈ G m, (1 + y)⁻¹ - 1 ∈ G n) :
    @IsTopologicalDivisionRing K _ (topo G hG) := by
  letI := topo G hG
  let nhb := ball_basis G hG
  have ha : Continuous (fun x : K × K => x.1 + x.2) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, nhds_prod_eq]
    apply ((nhb x.1).prod (nhb x.2)).tendsto_iff (nhb (x.1 + x.2)) |>.mpr
    intro n _
    refine ⟨(n, n), ⟨trivial, trivial⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a + b - (x.1 + x.2) ∈ G n
    rw [show a + b - (x.1 + x.2) = (a - x.1) + (b - x.2) by ring]
    exact (G n).add_mem ha hb
  have hn : Continuous (fun x : K => -x) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (nhb x).tendsto_iff (nhb (-x)) |>.mpr
    intro n _
    refine ⟨n, trivial, fun y hy => ?_⟩
    change -y - -x ∈ G n
    rw [show -y - -x = -(y - x) by ring]
    exact (G n).neg_mem hy
  have hm : Continuous (fun x : K × K => x.1 * x.2) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, nhds_prod_eq]
    apply ((nhb x.1).prod (nhb x.2)).tendsto_iff (nhb (x.1 * x.2)) |>.mpr
    intro n _
    obtain ⟨m₁, h₁⟩ := hsmul x.1 n
    obtain ⟨m₂, h₂⟩ := hsmul x.2 n
    refine ⟨(max n m₂, max n m₁), ⟨trivial, trivial⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    change a * b - x.1 * x.2 ∈ G n
    rw [show a * b - x.1 * x.2 =
      (a - x.1) * (b - x.2) + x.1 * (b - x.2) + x.2 * (a - x.1) by ring]
    exact (G n).add_mem ((G n).add_mem
      (hmul n _ _ (hG (le_max_left _ _) ha) (hG (le_max_left _ _) hb))
      (h₁ _ (hG (le_max_right _ _) hb))) (h₂ _ (hG (le_max_right _ _) ha))
  have h_inv : ∀ x : K, x ≠ 0 → ContinuousAt (fun y : K => y⁻¹) x := by
    intro x hx
    apply (nhb x).tendsto_iff (nhb x⁻¹) |>.mpr
    intro n _
    obtain ⟨m₁, h₁⟩ := hsmul x⁻¹ n
    obtain ⟨m₂, h₂⟩ := hinv m₁
    obtain ⟨m₃, h₃⟩ := hsmul x⁻¹ m₂
    refine ⟨m₃, trivial, fun y hy => ?_⟩
    change y⁻¹ - x⁻¹ ∈ G n
    convert h₁ _ (h₂ _ (h₃ _ hy)) using 1
    have h : 1 + x⁻¹ * (y - x) = x⁻¹ * y := by
      rw [mul_sub, inv_mul_cancel₀ hx]
      ring
    rw [h, mul_inv_rev, inv_inv]
    rw [mul_sub, mul_one, show x⁻¹ * (y⁻¹ * x) = y⁻¹ by
      rw [show x⁻¹ * (y⁻¹ * x) = y⁻¹ * (x⁻¹ * x) by ring, inv_mul_cancel₀ hx, mul_one]]
  exact
    { continuous_add := ha
      continuous_mul := hm
      continuous_neg := hn
      continuousAt_inv₀ := h_inv }

end Basis
end Mo226660

namespace Mo226660

open IsLocalRing Set

private lemma primary_spec {A : Type*} [CommRing A] (I : Ideal A) :
    I.IsPrimary ↔ I ≠ ⊤ ∧ ∀ x y : A, x * y ∈ I → x ∉ I → y ∈ I.radical := by
  simpa only [or_iff_not_imp_left] using (Ideal.isPrimary_iff (I := I))

section Chart
variable {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]

private lemma regular_iff_not_nilpotent [Nontrivial B]
    (hprim : (⊥ : Ideal B).IsPrimary) (x : B) :
    x ∈ nonZeroDivisors B ↔ ¬ IsNilpotent x := by
  constructor
  · intro hx hn
    obtain ⟨n, hn⟩ := hn
    have hh := (nonZeroDivisors B).pow_mem hx n
    rw [hn] at hh
    exact nonZeroDivisors.ne_zero hh rfl
  · intro hx
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    by_contra hy'
    have hrad := ((primary_spec _).mp hprim).2 y x
      (show y * x ∈ (⊥ : Ideal B) from Ideal.mem_bot.mpr hy)
      (fun h => hy' (Ideal.mem_bot.mp h))
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
    exact hx ⟨n, Ideal.mem_bot.mp hn⟩

-- Choose a generator whose image has maximal value in a dominating valuation ring.
-- The ratios of the other generators to it still belong to that valuation ring.
private lemma chart (hprim : (⊥ : Ideal B).IsPrimary)
    (hpositive : ¬ (maximalIdeal B ≤ (⊥ : Ideal B).radical)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsNoetherianRing C) (i : B →+* C) (a : C),
      Function.Injective i ∧ a ∈ nonZeroDivisors C ∧ ¬ IsUnit a ∧
      (∀ b ∈ maximalIdeal B, a ∣ i b) ∧
      (∀ c : C, ¬ IsNilpotent c → c ∈ nonZeroDivisors C) ∧
      (∀ b ∈ nonZeroDivisors B, i b ∈ nonZeroDivisors C) ∧
      ∃ P : Ideal C, P ∈ (Ideal.span {a}).minimalPrimes := by
  classical
  let P : Ideal B := (⊥ : Ideal B).radical
  haveI : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro h
      have h1 : (1 : B) ∈ P := h ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
      exact (one_ne_zero : (1 : B) ≠ 0) (by simpa using (Ideal.mem_bot.mp hn))
    · intro x y hxy
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hxy
      rw [mul_pow] at hn
      by_cases hx : x ^ n ∈ (⊥ : Ideal B)
      · exact Or.inl (Ideal.mem_radical_iff.mpr ⟨n, hx⟩)
      · have hy := ((primary_spec _).mp hprim).2 _ _ hn hx
        obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hy
        exact Or.inr (Ideal.mem_radical_iff.mpr ⟨n * m, by simpa only [pow_mul] using hm⟩)
  let D := B ⧸ P
  haveI : IsDomain D := Ideal.Quotient.isDomain P
  haveI : IsLocalRing D := IsLocalRing.of_surjective' (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk P) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  let F := FractionRing D
  let j : D →+* F := algebraMap D F
  have hj : Function.Injective j := IsFractionRing.injective D F
  obtain ⟨V, hV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing j
  let l : D →+* V := j.codRestrict V.toSubring hV
  let g : B →+* F := j.comp (Ideal.Quotient.mk P)
  let v := V.valuation
  have hgl (b : B) : ((l (Ideal.Quotient.mk P b) : V) : F) = g b := rfl
  have hg (b : B) : g b = 0 ↔ b ∈ P := by
    change j (Ideal.Quotient.mk P b) = 0 ↔ _
    rw [← j.map_zero, hj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hgunit (b : B) (hb : b ∈ nonZeroDivisors B) : IsUnit (g b) := by
    refine isUnit_iff_ne_zero.mpr fun h => (regular_iff_not_nilpotent hprim b).mp hb ?_
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((hg b).mp h)
    exact ⟨n, Ideal.mem_bot.mp hn⟩
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing (maximalIdeal B)
  have hspos : ∃ b ∈ s, b ∉ P := by
    by_contra! h
    apply hpositive
    rw [← hs, Ideal.span_le]
    exact h
  obtain ⟨b, hb, hbn⟩ := hspos
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun b => v (g b)) ⟨b, hb⟩
  have haF : g a ≠ 0 := by
    intro h
    have h' := hmax b hb
    rw [h, map_zero] at h'
    exact hbn ((hg b).mp ((Valuation.zero_iff v).mp (le_antisymm h' zero_le)))
  have haReg : a ∈ nonZeroDivisors B := by
    apply (regular_iff_not_nilpotent hprim a).mpr
    intro hnil
    obtain ⟨n, hn⟩ := hnil
    exact haF ((hg a).mpr (Ideal.mem_radical_iff.mpr ⟨n, Ideal.mem_bot.mpr hn⟩))
  have ham : a ∈ maximalIdeal B := by
    rw [← hs]
    exact Ideal.subset_span ha
  have hva : v (g a) < 1 := by
    rw [← hgl]
    apply (V.valuation_lt_one_iff (l (Ideal.Quotient.mk P a))).mp
    apply (IsLocalRing.mem_maximalIdeal _).mpr
    intro hu
    have huD : IsUnit (Ideal.Quotient.mk P a) :=
      isUnit_of_map_unit (j.codRestrict V.toSubring hV) _ hu
    exact ((IsLocalRing.mem_maximalIdeal a).mp ham)
      (isUnit_of_map_unit (Ideal.Quotient.mk P) a huD)
  let Q := FractionRing B
  let ib : B →+* Q := algebraMap B Q
  let q : Q →+* F := IsLocalization.lift (M := nonZeroDivisors B) (g := g)
    (fun b : nonZeroDivisors B => hgunit b b.2)
  have hq (b : B) : q (ib b) = g b := IsLocalization.lift_eq _ b
  let ai : Qˣ := (IsLocalization.map_units Q ⟨a, haReg⟩).unit
  have hai : (ai : Q) = ib a := (IsLocalization.map_units Q ⟨a, haReg⟩).unit_spec
  let f (b : B) := ib b * (↑ai⁻¹ : Q)
  have hf (b : B) : q (f b) = g b / g a := by
    change q (ib b * ↑ai⁻¹) = _
    rw [map_mul, hq, div_eq_mul_inv]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← hq, ← hai, ← map_mul]
    simp
  let C : Subalgebra B Q := Algebra.adjoin B (f '' (s : Set B))
  let i : B →+* C := algebraMap B C
  have hi : Function.Injective i :=
    fun _ _ h => IsLocalization.injective Q le_rfl (congrArg Subtype.val h)
  haveI : Algebra.FiniteType B C := Algebra.FiniteType.adjoin_of_finite
    (s.finite_toSet.image f)
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing B C
  have hcr (x : C) : q x ∈ V := by
    let W : Subalgebra B Q :=
      { carrier := {x | q x ∈ V}
        mul_mem' := fun hx hy => by
          change q (_ * _) ∈ V
          rw [map_mul]
          exact V.toSubring.mul_mem hx hy
        add_mem' := fun hx hy => by
          change q (_ + _) ∈ V
          rw [map_add]
          exact V.toSubring.add_mem hx hy
        algebraMap_mem' := fun b => by
          change q (ib b) ∈ V
          rw [hq, ← hgl]
          exact (l (Ideal.Quotient.mk P b)).property }
    have hCW : C ≤ W := by
      apply Algebra.adjoin_le_iff.mpr
      rintro _ ⟨b, hb, rfl⟩
      change q (f b) ∈ V
      rw [hf, ← V.valuationSubring_valuation]
      change v (g b / g a) ≤ 1
      rw [map_div₀]
      exact (div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.zero_iff v).not.mpr haF))).mpr
        (hmax b hb)
    exact hCW x.2
  let qc : C →+* V := (q.comp C.val.toRingHom).codRestrict V.toSubring hcr
  have han : ¬ IsUnit (i a) := by
    intro hu
    have h' := hu.map qc
    have hr : ((qc (i a) : V) : F) = g a := hq a
    rw [← hr] at hva
    exact ((IsLocalRing.mem_maximalIdeal _).mp
      ((V.valuation_lt_one_iff (qc (i a))).mpr hva)) h'
  have hreg (b : B) (hb : b ∈ nonZeroDivisors B) : i b ∈ nonZeroDivisors C := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply Subtype.ext
    apply (mem_nonZeroDivisors_iff_right.mp
      ((IsLocalization.map_units Q ⟨b, hb⟩).mem_nonZeroDivisors))
    exact congrArg Subtype.val hx
  have hdiv : ∀ b ∈ maximalIdeal B, i a ∣ i b := by
    have hle : maximalIdeal B ≤ (Ideal.span {i a}).comap i := by
      rw [← hs, Ideal.span_le]
      intro b hb
      apply Ideal.mem_span_singleton.mpr
      refine ⟨⟨f b, Algebra.subset_adjoin ⟨b, hb, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change ib b = ib a * (ib b * ↑ai⁻¹)
      rw [← hai]
      simp [mul_left_comm]
    exact fun b hb => Ideal.mem_span_singleton.mp (hle hb)
  have hQr (x : Q) (h : ¬ IsNilpotent x) : IsUnit x := by
    obtain ⟨⟨b, d⟩, he⟩ := IsLocalization.surj (nonZeroDivisors B) x
    change x * ib d = ib b at he
    have hb : ¬ IsNilpotent b := by
      rintro ⟨n, hn⟩
      apply h
      refine ⟨n, ?_⟩
      have hh := congrArg (fun z : Q => z ^ n) he
      change (x * ib d) ^ n = (ib b) ^ n at hh
      rw [mul_pow, ← map_pow ib b, hn, map_zero] at hh
      exact (mem_nonZeroDivisors_iff_right.mp
        (((IsLocalization.map_units Q d).pow n).mem_nonZeroDivisors)) _ hh
    have hb' : IsUnit (ib b) :=
      IsLocalization.map_units Q ⟨b, (regular_iff_not_nilpotent hprim b).mpr hb⟩
    rw [← he] at hb'
    exact isUnit_of_mul_isUnit_left hb' 
  have hCr (x : C) (hx : ¬ IsNilpotent x) : x ∈ nonZeroDivisors C := by
    have h : ¬ IsNilpotent (x : Q) := by
      rintro ⟨n, hn⟩
      exact hx ⟨n, Subtype.ext hn⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    exact Subtype.ext ((mem_nonZeroDivisors_iff_right.mp (hQr x h).mem_nonZeroDivisors)
      _ (congrArg Subtype.val hy))
  obtain ⟨p, hp⟩ := (Ideal.span {i a}).nonempty_minimalPrimes
    (fun h => han (Ideal.span_singleton_eq_top.mp h))
  exact ⟨C, inferInstance, inferInstance, i, i a, hi, hreg _ haReg, han, hdiv, hCr, hreg, p, hp⟩

end Chart
end Mo226660

namespace Mo226660

open IsLocalRing

private lemma power_dvd_of_regular {C : Type*} [CommRing C] [IsLocalRing C]
    [IsNoetherianRing C] (hheight : (maximalIdeal C).height ≤ 1)
    {a b : C} (ha : a ∈ maximalIdeal C) (hb : b ∈ nonZeroDivisors C) :
    ∃ n : ℕ, b ∣ a ^ n := by
  by_cases hunit : IsUnit b
  · exact ⟨0, hunit.dvd⟩
  have hrad : a ∈ (Ideal.span {b}).radical := by
    apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    intro p ⟨hbp, hpr⟩
    haveI := hpr
    have hpge : 1 ≤ p.height := by
      rw [← Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hb hunit]
      exact Ideal.height_mono hbp
    have hple : p ≤ maximalIdeal C := IsLocalRing.le_maximalIdeal hpr.ne_top
    have heq : p = maximalIdeal C := by
      by_contra hne
      have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hple hne)
      exact (not_lt_of_ge (hheight.trans hpge)) hlt
    exact (Ideal.span_singleton_le_iff_mem _).mpr (heq ▸ ha)
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hrad
  exact ⟨n, Ideal.mem_span_singleton.mp hn⟩

private structure LocalChart (B : Type u) [CommRing B] [IsLocalRing B] where
  carrier : Type u
  [comm : CommRing carrier]
  [localRing : IsLocalRing carrier]
  [noetherian : IsNoetherianRing carrier]
  embedding : B →+* carrier
  injective : Function.Injective embedding
  parameter : carrier
  parameter_mem : parameter ∈ maximalIdeal carrier
  parameter_reg : parameter ∈ nonZeroDivisors carrier
  divides : ∀ b ∈ maximalIdeal B, parameter ∣ embedding b
  preserves_regular : ∀ b ∈ nonZeroDivisors B, embedding b ∈ nonZeroDivisors carrier
  power_dvd : ∀ b ∈ nonZeroDivisors carrier, ∃ n : ℕ, b ∣ parameter ^ n

private theorem exists_local_chart {B : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (hprim : (⊥ : Ideal B).IsPrimary)
    (hpositive : ¬ (maximalIdeal B ≤ (⊥ : Ideal B).radical)) : Nonempty (LocalChart B) := by
  obtain ⟨C, _, _, i, a, hi, ha, -, hdiv, hCr, hBr, p, hp⟩ := chart hprim hpositive
  haveI : p.IsPrime := hp.isPrime
  let L := Localization.AtPrime p
  let j : C →+* L := algebraMap C L
  letI : IsNoetherianRing L := IsLocalization.isNoetherianRing p.primeCompl L inferInstance
  have hreg : p.primeCompl ≤ nonZeroDivisors C := by
    intro x hx
    apply hCr x
    rintro ⟨n, hn⟩
    exact hx (hp.isPrime.mem_of_pow_mem n (hn ▸ p.zero_mem))
  have hj : Function.Injective j := IsLocalization.injective L hreg
  have hmap (b : C) (hb : b ∈ nonZeroDivisors C) : j b ∈ nonZeroDivisors L := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    obtain ⟨⟨c, s⟩, hs⟩ := IsLocalization.surj p.primeCompl y
    have hc : c * b = 0 := by
      apply hj
      rw [map_mul, map_zero, ← hs]
      linear_combination j s * hy
    have hcz : c = 0 := (mem_nonZeroDivisors_iff_right.mp hb) c hc
    rw [hcz, map_zero] at hs
    exact (mem_nonZeroDivisors_iff_right.mp
      (IsLocalization.map_units L s).mem_nonZeroDivisors) y hs
  have haj : j a ∈ maximalIdeal L := by
    have hpa : a ∈ p := hp.1.2 (Ideal.mem_span_singleton_self a)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L p a).mpr hpa
  have hh : (maximalIdeal L).height ≤ 1 := by
    have h : p.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
    have hl : ringKrullDim L = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p L
    have hm := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := L)
    exact_mod_cast (show ((maximalIdeal L).height : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) from
      calc
        ((maximalIdeal L).height : WithBot ℕ∞) = ringKrullDim L := hm
        _ = p.height := hl
        _ ≤ 1 := by exact_mod_cast h)
  exact ⟨{
    carrier := L
    embedding := j.comp i
    injective := hj.comp hi
    parameter := j a
    parameter_mem := haj
    parameter_reg := hmap a ha
    divides := fun b hb => map_dvd j (hdiv b hb)
    preserves_regular := fun b hb => hmap _ (hBr b hb)
    power_dvd := fun b hb => power_dvd_of_regular hh haj hb
  }⟩

end Mo226660

namespace Mo226660

open IsLocalRing

section Chevalley
variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

private lemma prime_quotient_of_pow_is_maximal (k : ℕ)
    (p : Ideal (A ⧸ maximalIdeal A ^ k)) [p.IsPrime] : p.IsMaximal := by
  let q : A →+* A ⧸ maximalIdeal A ^ k := Ideal.Quotient.mk _
  have hq : (p.comap q).IsPrime := Ideal.IsPrime.comap q
  have hpow : maximalIdeal A ^ k ≤ p.comap q := by
    intro x hx
    change q x ∈ p
    rw [show q x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact p.zero_mem
  have hm : maximalIdeal A ≤ p.comap q := by
    intro x hx
    have hmem : x ^ k ∈ p.comap q := hpow (Ideal.pow_mem_pow hx k)
    exact hq.mem_of_pow_mem _ hmem
  have hmax : (p.comap q).IsMaximal := by
    rw [le_antisymm (le_maximalIdeal hq.ne_top) hm]
    exact maximalIdeal.isMaximal A
  have hmap : (p.comap q).map q = p :=
    Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective _
  rw [← hmap]
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (fun x hx => show q x ∈ p from (RingHom.mem_ker.mp hx).symm ▸ p.zero_mem)

private lemma stabilize_mod_pow (J : ℕ → Ideal A) (hJ : Antitone J) (k : ℕ) :
    ∃ N, ∀ n ≥ N, J n ⊔ maximalIdeal A ^ k = J N ⊔ maximalIdeal A ^ k := by
  let q : A →+* A ⧸ maximalIdeal A ^ k := Ideal.Quotient.mk _
  haveI : Ring.KrullDimLE 0 (A ⧸ maximalIdeal A ^ k) :=
    Ring.krullDimLE_zero_iff.mpr fun p hp => prime_quotient_of_pow_is_maximal k p
  haveI : IsArtinianRing (A ⧸ maximalIdeal A ^ k) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  let F (n : ℕ) := (J n).map q
  have hF : Antitone F := fun _ _ h => Ideal.map_mono (hJ h)
  have hw : WellFounded ((· < ·) : Ideal (A ⧸ maximalIdeal A ^ k) → _ → Prop) := by
    exact (isArtinian_iff (A ⧸ maximalIdeal A ^ k) (A ⧸ maximalIdeal A ^ k)).mp
      (inferInstance : IsArtinian (A ⧸ maximalIdeal A ^ k) (A ⧸ maximalIdeal A ^ k))
  let a := hw.min (Set.range F) (Set.range_nonempty _)
  obtain ⟨N, hN⟩ := hw.min_mem (Set.range F) (Set.range_nonempty _)
  refine ⟨N, fun n hn => ?_⟩
  have he : F n = F N := by
    apply le_antisymm (hF hn)
    by_contra! h
    apply hw.not_lt_min (Set.range F) ⟨n, rfl⟩
    rw [← hN]
    exact lt_of_le_of_ne (hF hn) (fun e => h (le_of_eq e.symm))
  have hh := congrArg (Ideal.comap q) he
  simpa only [F, Ideal.comap_map_of_surjective' q Ideal.Quotient.mk_surjective,
    q, Ideal.mk_ker, sup_comm] using hh

private lemma closed_ideal (J : Ideal A) (x : A)
    (hx : ∀ k : ℕ, x ∈ J ⊔ maximalIdeal A ^ k) : x ∈ J := by
  let q : A →+* A ⧸ J := Ideal.Quotient.mk _
  letI : Module.Finite A (A ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A J).toLinearMap
      Ideal.Quotient.mk_surjective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  have h : q x ∈ ⨅ k : ℕ, maximalIdeal A ^ k • (⊤ : Submodule A (A ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro k
    obtain ⟨a, ha, b, hb, hsum⟩ := Submodule.mem_sup.mp (hx k)
    rw [← hsum, map_add, show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    have hb' : b • (1 : A ⧸ J) = q b := by simp [Algebra.smul_def, q]
    rw [← hb']
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top] at h
  simpa using h

-- The images of a descending ideal sequence stabilize in each Artinian quotient.
-- Lift compatible representatives of the stabilized images and use completeness.
private theorem chevalley [IsAdicComplete (maximalIdeal A) A] (J : ℕ → Ideal A)
    (hJ : Antitone J) (hzero : (⨅ n, J n) = ⊥) (k : ℕ) :
    ∃ n, J n ≤ maximalIdeal A ^ k := by
  classical
  let I (j : ℕ) : Ideal A := ⨅ n : ℕ, J n ⊔ maximalIdeal A ^ j
  have hstat (j : ℕ) : ∃ N, ∀ n ≥ N, J n ⊔ maximalIdeal A ^ j = I j := by
    obtain ⟨N, hN⟩ := stabilize_mod_pow J hJ j
    have he : I j = J N ⊔ maximalIdeal A ^ j := by
      refine le_antisymm (iInf_le _ N) (le_iInf fun n => ?_)
      rw [← hN (max n N) (le_max_right _ _)]
      exact sup_le_sup_right (hJ (le_max_left _ _)) _
    exact ⟨N, fun n hn => (hN n hn).trans he.symm⟩
  have hstep (j : ℕ) (x : I j) : ∃ y : I (j + 1), x.val - y.val ∈ maximalIdeal A ^ j := by
    obtain ⟨N, hN⟩ := hstat j
    obtain ⟨M, hM⟩ := hstat (j + 1)
    have hx : x.val ∈ J (max N M) ⊔ maximalIdeal A ^ j :=
      (hN _ (le_max_left _ _)).symm ▸ x.property
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have ha' : a ∈ I (j + 1) :=
      hM _ (le_max_right _ _) ▸ Ideal.mem_sup_left ha
    refine ⟨⟨a, ha'⟩, ?_⟩
    rwa [← hab, add_sub_cancel_left]
  obtain ⟨N, hN⟩ := hstat k
  refine ⟨N, fun x hx => ?_⟩
  have hxI : x ∈ I k := (hN N le_rfl) ▸ Ideal.mem_sup_left hx
  let s : (n : ℕ) → I (k + n) :=
    Nat.rec (motive := fun n => I (k + n)) ⟨x, hxI⟩
      (fun n prev => (hstep (k + n) prev).choose)
  have hs (n : ℕ) : (s n).val - (s (n + 1)).val ∈ maximalIdeal A ^ (k + n) :=
    (hstep (k + n) (s n)).choose_spec
  have hdiff (m n : ℕ) (hmn : m ≤ n) :
      (s m).val - (s n).val ∈ maximalIdeal A ^ (k + m) := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [show (s m).val - (s (n + 1)).val =
        ((s m).val - (s n).val) + ((s n).val - (s (n + 1)).val) by ring]
      exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right (Nat.add_le_add_left hmn k) (hs n))
  have hcauchy {m n : ℕ} (hmn : m ≤ n) :
      (s m).val ≡ (s n).val [SMOD (maximalIdeal A ^ m • (⊤ : Submodule A A))] := by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right (Nat.le_add_left m k) (hdiff m n hmn)
  obtain ⟨r, hr⟩ := IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
    (fun n => (s n).val) hcauchy
  have hr' (n : ℕ) : (s n).val - r ∈ maximalIdeal A ^ n := by
    simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using hr n
  have hmem (t : ℕ) : r ∈ J t := by
    apply closed_ideal
    intro j
    have hsj : (s j).val ∈ J t ⊔ maximalIdeal A ^ j := by
      have hle : J t ⊔ maximalIdeal A ^ (k + j) ≤ J t ⊔ maximalIdeal A ^ j :=
        sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_add_left j k)) _
      exact hle (iInf_le (fun n => J n ⊔ maximalIdeal A ^ (k + j)) t (s j).property)
    rw [show r = (s j).val - ((s j).val - r) by ring]
    exact Ideal.sub_mem _ hsj (Ideal.mem_sup_right (hr' j))
  have hrz : r = 0 := by
    have : r ∈ ⨅ n, J n := Ideal.mem_iInf.mpr hmem
    rwa [hzero, Ideal.mem_bot] at this
  have h1 : (s k).val ∈ maximalIdeal A ^ k := by simpa [hrz] using hr' k
  have h2 : x - (s k).val ∈ maximalIdeal A ^ k := by
    have hs0 : (s 0).val = x := rfl
    simpa only [Nat.add_zero, hs0] using hdiff 0 k (Nat.zero_le k)
  rw [show x = x - (s k).val + (s k).val by ring]
  exact Ideal.add_mem _ h2 h1

end Chevalley
end Mo226660

namespace Mo226660

open IsLocalRing Set

private structure BasisWitness {R A : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [IsLocalRing A] (j : R →+* A) (Q : Ideal A) where
  G : ℕ → AddSubgroup (FractionRing R)
  J : ℕ → Ideal A
  antitone_G : Antitone G
  antitone_J : Antitone J
  mul : ∀ n x y, x ∈ G n → y ∈ G n → x * y ∈ G n
  scale : ∀ x n, ∃ m, ∀ y ∈ G m, x * y ∈ G n
  inv : ∀ n, ∃ m, ∀ y ∈ G m, (1 + y)⁻¹ - 1 ∈ G n
  le_J : ∀ n, maximalIdeal A ^ n ≤ J n
  inf_J : (⨅ n, J n) = Q
  preimage : ∀ n x, algebraMap R (FractionRing R) x ∈ G n ↔ j x ∈ J n

private lemma one_add_unit {L : Type*} [CommRing L] [IsLocalRing L]
    {x : L} (hx : x ∈ maximalIdeal L) : IsUnit (1 + x) := by
  by_contra h
  have hg := (IsLocalRing.mem_maximalIdeal _).mpr h
  have h1 := (maximalIdeal L).sub_mem hg hx
  exact (maximalIdeal.isMaximal L).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (by simpa using h1) isUnit_one)

private theorem witness_of_local_chart
    {R A B : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (j : R →+* A) (q : A →+* B)
    (hq : ∀ a ∈ maximalIdeal A, q a ∈ maximalIdeal B)
    (hqreg : ∀ r : R, r ≠ 0 → q (j r) ∈ nonZeroDivisors B)
    (C : LocalChart B) : Nonempty (BasisWitness j (RingHom.ker q)) := by
  let L := C.carrier
  letI : CommRing L := C.comm
  letI : IsLocalRing L := C.localRing
  letI : IsNoetherianRing L := C.noetherian
  let a : L := C.parameter
  let S := Localization.Away a
  let l : L →+* S := algebraMap L S
  let φ : A →+* L := C.embedding.comp q
  let I : Ideal L := Ideal.span {a}
  let ψ : R →+* S := l.comp (φ.comp j)
  have hai : ∀ n : ℕ, IsUnit (l (a ^ n)) :=
    fun n => IsLocalization.map_units S (⟨a ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers a)
  have hl : Function.Injective l := IsLocalization.injective (M := Submonoid.powers a) S (by
    rintro x ⟨n, rfl⟩
    exact (nonZeroDivisors L).pow_mem C.parameter_reg n)
  have hunit (r : nonZeroDivisors R) : IsUnit (ψ r) := by
    obtain ⟨n, hn⟩ := C.power_dvd _ (C.preserves_regular _ (hqreg r (nonZeroDivisors.ne_zero r.2)))
    exact isUnit_of_dvd_unit (map_dvd l hn) (hai n)
  let K := FractionRing R
  let f : K →+* S := IsLocalization.lift (M := nonZeroDivisors R) (g := ψ) hunit
  have hf (r : R) : f (algebraMap R K r) = l (φ (j r)) := IsLocalization.lift_eq hunit r
  let G (n : ℕ) : AddSubgroup K :=
    ((I ^ n).toAddSubgroup.map l.toAddMonoidHom).comap f.toAddMonoidHom
  let J (n : ℕ) : Ideal A := (I ^ n).comap φ
  have hG (n : ℕ) (x : K) : x ∈ G n ↔ ∃ t ∈ I ^ n, l t = f x := Iff.rfl
  have hp (n : ℕ) (x : L) : x ∈ I ^ n ↔ a ^ n ∣ x := by
    rw [show I = Ideal.span {a} from rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hantiG : Antitone G := by
    intro m n hmn x hx
    obtain ⟨y, hy, hxy⟩ := (hG n x).mp hx
    exact (hG m x).mpr ⟨y, Ideal.pow_le_pow_right hmn hy, hxy⟩
  have hantiJ : Antitone J :=
    fun _ _ h => Ideal.comap_mono (Ideal.pow_le_pow_right h)
  have hmul (n : ℕ) (x y : K) (hx : x ∈ G n) (hy : y ∈ G n) : x * y ∈ G n := by
    obtain ⟨u, hu, hux⟩ := (hG n x).mp hx
    obtain ⟨v, hv, hvy⟩ := (hG n y).mp hy
    exact (hG n _).mpr ⟨u * v, (I ^ n).mul_mem_left u hv, by rw [map_mul, hux, hvy, map_mul]⟩
  have hscale (x : K) (n : ℕ) : ∃ m, ∀ y ∈ G m, x * y ∈ G n := by
    obtain ⟨⟨b, _, ⟨d, hd⟩⟩, hbd⟩ := IsLocalization.surj (Submonoid.powers a) (f x)
    have hbd' : f x * l (a ^ d) = l b := by simpa only [hd] using hbd
    refine ⟨n + d, fun y hy => ?_⟩
    obtain ⟨v, hv, hvy⟩ := (hG _ _).mp hy
    obtain ⟨w, hw⟩ := (hp _ _).mp hv
    refine (hG n _).mpr ⟨a ^ n * (b * w), (hp _ _).mpr (dvd_mul_right _ _), ?_⟩
    apply (hai d).mul_right_cancel
    calc
      l (a ^ n * (b * w)) * l (a ^ d) = l b * l v := by
        rw [← map_mul, ← map_mul, hw, pow_add]
        congr 1
        ring
      _ = f (x * y) * l (a ^ d) := by rw [hvy, ← hbd', map_mul]; ring
  have hinv (n : ℕ) : ∃ m, ∀ y ∈ G m, (1 + y)⁻¹ - 1 ∈ G n := by
    refine ⟨n + 1, fun y hy => ?_⟩
    obtain ⟨v, hv, hvy⟩ := (hG _ _).mp hy
    have hvm : v ∈ maximalIdeal L := by
      apply ((Ideal.span_singleton_le_iff_mem _).mpr C.parameter_mem : I ≤ maximalIdeal L)
      simpa using (Ideal.pow_le_pow_right (show 1 ≤ n + 1 by omega) hv)
    have hu := one_add_unit hvm
    obtain ⟨u, hu1⟩ := hu.exists_right_inv
    have he : l (1 + v) = f (1 + y) := by simp only [map_add, map_one, hvy]
    have hyne : (1 + y : K) ≠ 0 := by
      intro hz
      have hvz : 1 + v = 0 := hl (by rw [he, hz, map_zero, map_zero])
      rw [hvz, zero_mul] at hu1
      exact zero_ne_one hu1
    have huf : l u = f (1 + y)⁻¹ := by
      apply (hu.map l).mul_right_cancel
      rw [← map_mul, mul_comm u, hu1, map_one, he, ← map_mul, inv_mul_cancel₀ hyne, map_one]
    refine (hG n _).mpr ⟨u - 1, ?_, by simp only [map_sub, map_one, huf]⟩
    have huv : u - 1 = -(u * v) := by linear_combination hu1
    rw [huv]
    exact (I ^ n).neg_mem ((I ^ n).mul_mem_left u (Ideal.pow_le_pow_right (by omega) hv))
  have hle : ∀ n, maximalIdeal A ^ n ≤ J n := by
    intro n
    have h : maximalIdeal A ≤ I.comap φ := fun x hx =>
      Ideal.mem_span_singleton.mpr (C.divides _ (hq x hx))
    have hh := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) n
    exact Ideal.map_le_iff_le_comap.mp (by simpa only [Ideal.map_pow] using hh)
  have hinf : (⨅ n, J n) = RingHom.ker q := by
    ext x
    rw [Ideal.mem_iInf, RingHom.mem_ker]
    constructor
    · intro hx
      have hh : φ x ∈ ⨅ n, I ^ n := Ideal.mem_iInf.mpr hx
      have hI : I ≠ ⊤ := fun h => ((IsLocalRing.mem_maximalIdeal _).mp C.parameter_mem)
        (Ideal.span_singleton_eq_top.mp h)
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing I hI, Ideal.mem_bot] at hh
      change C.embedding (q x) = 0 at hh
      exact C.injective (hh.trans (map_zero _).symm)
    · intro hx n
      change φ x ∈ I ^ n
      change C.embedding (q x) ∈ I ^ n
      rw [hx, map_zero]
      exact (I ^ n).zero_mem
  refine ⟨⟨G, J, hantiG, hantiJ, hmul, hscale, hinv, hle, hinf, ?_⟩⟩
  intro n r
  rw [hG, hf]
  constructor
  · rintro ⟨x, hx, he⟩
    change φ (j r) ∈ I ^ n
    exact hl he ▸ hx
  · intro hr
    exact ⟨φ (j r), hr, rfl⟩

end Mo226660

namespace Mo226660

private lemma irreducible_is_primary {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (hproper : I ≠ ⊤)
    (hirr : ∀ J K : Ideal A, J ⊓ K = I → J = I ∨ K = I) : I.IsPrimary := by
  have h : InfIrred I := ⟨not_isMax_iff.mpr ⟨⊤, lt_top_iff_ne_top.mpr hproper⟩, fun {J K} he => hirr J K he⟩
  exact h.isPrimary

end Mo226660

namespace Mo226660

open IsLocalRing Set Filter Topology

private lemma induced_topo {R K : Type*} [CommRing R] [Field K] (g : R →+* K)
    (I : Ideal R) (G : ℕ → AddSubgroup K) (hG : Antitone G)
    (h₁ : ∀ n, ∃ m, ∀ x ∈ I ^ m, g x ∈ G n)
    (h₂ : ∀ n, ∃ m, ∀ x, g x ∈ G m → x ∈ I ^ n) :
    TopologicalSpace.induced g (topo G hG) = I.adicTopology := by
  apply TopologicalSpace.ext_nhds
  intro r
  letI : TopologicalSpace K := topo G hG
  rw [nhds_induced]
  have hb₁ := (ball_basis G hG (g r)).comap g
  have hb₂ := Ideal.hasBasis_nhds_adic I r
  apply le_antisymm
  · intro U hU
    obtain ⟨n, -, hn⟩ := hb₂.mem_iff.mp hU
    obtain ⟨m, hm⟩ := h₂ n
    refine hb₁.mem_iff.mpr ⟨m, trivial, fun x hx => hn ?_⟩
    have hg : g (x - r) ∈ G m := by
      change g x - g r ∈ G m at hx
      simpa only [map_sub] using hx
    exact ⟨x - r, hm _ hg, by abel⟩
  · intro U hU
    obtain ⟨n, -, hn⟩ := hb₁.mem_iff.mp hU
    obtain ⟨m, hm⟩ := h₁ n
    refine hb₂.mem_iff.mpr ⟨m, trivial, fun x hx => hn ?_⟩
    rcases hx with ⟨z, hz, rfl⟩
    change g _ - g r ∈ G n
    rw [map_add]
    convert hm z hz using 1 <;> ring

private lemma finite_primary_intersection {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : ∃ s : Finset (Ideal A), (∀ q ∈ s, q.IsPrimary) ∧ s.inf id = I := by
  classical
  have hw : WellFounded ((· > ·) : Ideal A → Ideal A → Prop) := by
    letI : WellFoundedGT (Ideal A) := IsNoetherian.wellFoundedGT (inferInstance : IsNoetherian A A)
    exact wellFounded_gt
  refine hw.induction (C := fun I => ∃ s : Finset (Ideal A),
    (∀ q ∈ s, q.IsPrimary) ∧ s.inf id = I) I ?_
  intro I ih
  by_cases htop : I = ⊤
  · exact ⟨∅, by simp, by simp [htop]⟩
  by_cases hirr : ∀ J K : Ideal A, J ⊓ K = I → J = I ∨ K = I
  · have hp : I.IsPrimary := irreducible_is_primary I htop hirr
    exact ⟨{I}, by simpa using hp, by simp⟩
  · have hex : ∃ J K : Ideal A, J ⊓ K = I ∧ J ≠ I ∧ K ≠ I := by
      by_contra hn
      apply hirr
      intro J K h
      exact or_iff_not_imp_left.mpr fun hj => by
        by_contra hk
        exact hn ⟨J, K, h, hj, hk⟩
    obtain ⟨J, K, he, hJ, hK⟩ := hex
    have hIJ : I < J := lt_of_le_of_ne (he ▸ inf_le_left) (Ne.symm hJ)
    have hIK : I < K := lt_of_le_of_ne (he ▸ inf_le_right) (Ne.symm hK)
    obtain ⟨s, hs, hs'⟩ := ih J hIJ
    obtain ⟨t, ht, ht'⟩ := ih K hIK
    exact ⟨s ∪ t, fun q hq => (Finset.mem_union.mp hq).elim (hs q) (ht q),
      by rw [Finset.inf_union, hs', ht', he]⟩

-- Decompose zero after inverting the nonzero elements of R. The primary quotients
-- obtained by contraction preserve the regularity of those elements.
private theorem family_of_witnesses
    {R A : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (j : R →+* A)
    (hlocal : ∀ r ∈ maximalIdeal R, j r ∈ maximalIdeal A)
    (hreg : ∀ r : R, r ≠ 0 → j r ∈ nonZeroDivisors A)
    (hpos : ∃ r ∈ maximalIdeal R, r ≠ 0) :
    ∃ (s : Finset (Ideal A)) (_ : ∀ q : s, BasisWitness j q.val),
      (⨅ q : s, q.val) = ⊥ := by
  classical
  let M : Submonoid A := (nonZeroDivisors R).map j.toMonoidHom
  let T := Localization M
  let i : A →+* T := algebraMap A T
  have hM : M ≤ nonZeroDivisors A := by
    rintro _ ⟨r, hr, rfl⟩
    exact hreg _ (nonZeroDivisors.ne_zero hr)
  have hi : Function.Injective i := IsLocalization.injective T hM
  haveI : IsNoetherianRing T := IsLocalization.isNoetherianRing M T inferInstance
  obtain ⟨s, hs, he⟩ := finite_primary_intersection (⊥ : Ideal T)
  have hrunit (r : R) (hr : r ≠ 0) : IsUnit (i (j r)) :=
    IsLocalization.map_units T (⟨j r, ⟨r, mem_nonZeroDivisors_of_ne_zero hr, rfl⟩⟩ : M)
  have hp (P : Ideal T) (hP : P.IsPrimary) :
      Nonempty (BasisWitness j (P.comap i)) := by
    let Q := P.comap i
    let B := A ⧸ Q
    let q : A →+* B := Ideal.Quotient.mk Q
    have hQ : Q ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Q := h ▸ Submodule.mem_top
      change i 1 ∈ P at h1
      exact ((primary_spec P).mp hP).1 (Ideal.eq_top_of_isUnit_mem P
        (by simpa only [map_one] using h1) isUnit_one)
    letI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hQ
    letI : IsLocalRing B := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
    letI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
    have hq : ∀ a ∈ maximalIdeal A, q a ∈ maximalIdeal B := by
      intro a ha
      change a ∈ (maximalIdeal B).comap q
      rwa [IsLocalRing.maximalIdeal_comap q]
    have hprim : (⊥ : Ideal B).IsPrimary := by
      apply (primary_spec _).mpr
      refine ⟨bot_ne_top, ?_⟩
      intro x y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      intro hab ha
      have h₁ : i a * i b ∈ P := by
        rw [← map_mul]
        change a * b ∈ Q
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa only [map_mul, Ideal.mem_bot] using hab
      have h₂ : i a ∉ P := fun h => ha (Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr h))
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (((primary_spec P).mp hP).2 (i a) (i b) h₁ h₂)
      apply Ideal.mem_radical_iff.mpr
      refine ⟨n, ?_⟩
      rw [← map_pow, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      change i (b ^ n) ∈ P
      rwa [map_pow]
    have hqreg (r : R) (hr : r ≠ 0) : q (j r) ∈ nonZeroDivisors B := by
      rw [mem_nonZeroDivisors_iff_right]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hz : i a * i (j r) ∈ P := by
        rw [← map_mul]
        change a * j r ∈ Q
        exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using hx)
      obtain ⟨b, hb⟩ := (hrunit r hr).exists_right_inv
      have hz' := P.mul_mem_right b hz
      rwa [mul_assoc, hb, mul_one] at hz'
    obtain ⟨x, hxm, hx⟩ := hpos
    have hpositive : ¬ (maximalIdeal B ≤ (⊥ : Ideal B).radical) := by
      intro h
      have hh := h (hq _ (hlocal _ hxm))
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hh
      exact (regular_iff_not_nilpotent hprim _).mp (hqreg x hx) ⟨n, Ideal.mem_bot.mp hn⟩
    obtain ⟨C⟩ := exists_local_chart hprim hpositive
    have hker : RingHom.ker q = Q := Ideal.mk_ker
    change Nonempty (BasisWitness j Q)
    rw [← hker]
    exact witness_of_local_chart j q hq hqreg C
  let t : Finset (Ideal A) := s.image (Ideal.comap i)
  have hq (Q : t) : Nonempty (BasisWitness j Q.val) := by
    obtain ⟨P, hP, heq⟩ := Finset.mem_image.mp Q.property
    rw [← heq]
    exact hp P (hs P hP)
  refine ⟨t, fun Q => Classical.choice (hq Q), ?_⟩
  apply eq_bot_iff.mpr
  intro x hx
  rw [Ideal.mem_iInf] at hx
  have hi' : i x ∈ s.inf id := by
    apply (Finset.le_inf fun (P : Ideal T) hP =>
      ((Ideal.span_singleton_le_iff_mem _).mpr (hx ⟨P.comap i, Finset.mem_image.mpr ⟨P, hP, rfl⟩⟩) :
        Ideal.span {i x} ≤ P))
    exact Ideal.mem_span_singleton_self _
  rw [he, Ideal.mem_bot, ← map_zero i] at hi'
  exact Ideal.mem_bot.mpr (hi hi')

private theorem combine_witnesses
    {R A : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (j : R →+* A)
    (hmap : ∀ n : ℕ, (maximalIdeal A ^ n).comap j = maximalIdeal R ^ n)
    (s : Finset (Ideal A)) (W : ∀ q : s, BasisWitness j q.val)
    (hs : (⨅ q : s, q.val) = ⊥) :
    ∃ t : TopologicalSpace (FractionRing R),
      @IsTopologicalDivisionRing (FractionRing R) _ t ∧
        TopologicalSpace.induced (algebraMap R (FractionRing R)) t =
          (maximalIdeal R).adicTopology := by
  classical
  let K := FractionRing R
  let G (n : ℕ) : AddSubgroup K := ⨅ q : s, (W q).G n
  let J (n : ℕ) : Ideal A := ⨅ q : s, (W q).J n
  have hG (n : ℕ) (x : K) : x ∈ G n ↔ ∀ q : s, x ∈ (W q).G n := AddSubgroup.mem_iInf
  have hJ (n : ℕ) (x : A) : x ∈ J n ↔ ∀ q : s, x ∈ (W q).J n := Ideal.mem_iInf
  have ha : Antitone G := by
    intro a b hab x hx
    exact (hG a x).mpr fun q => (W q).antitone_G hab ((hG b x).mp hx q)
  have hJa : Antitone J := by
    intro a b hab x hx
    exact (hJ a x).mpr fun q => (W q).antitone_J hab ((hJ b x).mp hx q)
  have hj0 : (⨅ n, J n) = ⊥ := by
    change (⨅ n : ℕ, ⨅ q : s, (W q).J n) = ⊥
    rw [iInf_comm]
    simpa only [(W _).inf_J] using hs
  refine ⟨topo G ha, field_topo G ha ?_ ?_ ?_, induced_topo _ _ _ ha ?_ ?_⟩
  · intro n x y hx hy
    exact (hG n _).mpr fun q => (W q).mul n x y ((hG n x).mp hx q) ((hG n y).mp hy q)
  · intro x n
    choose m hm using fun q => (W q).scale x n
    refine ⟨Finset.univ.sup m, fun y hy => (hG n _).mpr fun q => hm q y ?_⟩
    exact (W q).antitone_G (Finset.le_sup (f := m) (Finset.mem_univ q))
      ((hG _ y).mp hy q)
  · intro n
    choose m hm using fun q => (W q).inv n
    refine ⟨Finset.univ.sup m, fun y hy => (hG n _).mpr fun q => hm q y ?_⟩
    exact (W q).antitone_G (Finset.le_sup (f := m) (Finset.mem_univ q))
      ((hG _ y).mp hy q)
  · intro n
    refine ⟨n, fun x hx => (hG n _).mpr fun q => ((W q).preimage n x).mpr ?_⟩
    apply (W q).le_J n
    change x ∈ (maximalIdeal A ^ n).comap j
    rwa [hmap n]
  · intro n
    obtain ⟨m, hm⟩ := chevalley J hJa hj0 n
    refine ⟨m, fun x hx => ?_⟩
    rw [← hmap n]
    apply hm
    exact (hJ m _).mpr fun q => ((W q).preimage m x).mp ((hG m _).mp hx q)

end Mo226660

namespace Mo226660

open IsLocalRing

private theorem solve (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsLocalRing R] :
    ∃ t : TopologicalSpace (FractionRing R),
      @IsTopologicalDivisionRing (FractionRing R) _ t ∧
        TopologicalSpace.induced (algebraMap R (FractionRing R)) t =
          (maximalIdeal R).adicTopology := by
  let K := FractionRing R
  by_cases hz : maximalIdeal R = ⊥
  · let G : ℕ → AddSubgroup K := fun _ => ⊥
    have ha : Antitone G := fun _ _ _ => le_rfl
    refine ⟨topo G ha, field_topo G ha ?_ ?_ ?_, induced_topo _ _ _ ha ?_ ?_⟩
    · intro n x y hx hy
      have hx0 : x = 0 := AddSubgroup.mem_bot.mp hx
      have hy0 : y = 0 := AddSubgroup.mem_bot.mp hy
      simp [G, hx0, hy0]
    · intro x n
      exact ⟨0, fun y hy => by simp [G, AddSubgroup.mem_bot.mp hy]⟩
    · intro n
      exact ⟨0, fun y hy => by simp [G, AddSubgroup.mem_bot.mp hy]⟩
    · intro n
      refine ⟨1, fun x hx => ?_⟩
      rw [pow_one, hz, Ideal.mem_bot] at hx
      simp [G, hx]
    · intro n
      refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := IsFractionRing.injective R K
        ((AddSubgroup.mem_bot.mp hx).trans (map_zero _).symm)
      rw [hx0]
      exact (maximalIdeal R ^ n).zero_mem
  · let m := maximalIdeal R
    let A := AdicCompletion m R
    let j := algebraMap R A
    haveI : IsNoetherianRing A := adicCompletion_isNoetherianRing R m
    have hm : maximalIdeal A = m.map j := AdicCompletion.maximalIdeal_eq_map (R := R)
    haveI : IsAdicComplete (maximalIdeal A) A := by
      rw [hm]
      exact AdicCompletion.isAdicComplete_self m (Ideal.fg_of_isNoetherianRing m)
    have hjreg (r : R) (hr : r ≠ 0) : j r ∈ nonZeroDivisors A := by
      letI : Module.Flat R A := AdicCompletion.flat_of_isNoetherian m
      have h : IsSMulRegular A r := IsSMulRegular.of_ne_zero hr
      rw [mem_nonZeroDivisors_iff_right]
      intro x hx
      apply h
      change r • x = r • (0 : A)
      rw [smul_zero, Algebra.smul_def, mul_comm]
      exact hx
    have hjlocal (r : R) (hr : r ∈ maximalIdeal R) : j r ∈ maximalIdeal A :=
      hm.symm ▸ Ideal.mem_map_of_mem j hr
    have hjmap (n : ℕ) : (maximalIdeal A ^ n).comap j = m ^ n := by
      let e : A →+* R ⧸ m ^ n := (AdicCompletion.evalₐ m n).toRingHom
      have he : e.comp j = Ideal.Quotient.mk (m ^ n) := by
        ext r
        exact (AdicCompletion.evalₐ m n).commutes r
      apply le_antisymm
      · intro r hr
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hzero : (maximalIdeal A ^ n).map e = ⊥ := by
          rw [hm, ← Ideal.map_pow, Ideal.map_map, he, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        have hh := Ideal.mem_map_of_mem e hr
        rw [hzero, Ideal.mem_bot] at hh
        have he' : e (j r) = Ideal.Quotient.mk (m ^ n) r := DFunLike.congr_fun he r
        exact he'.symm.trans hh
      · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hm]
    have hpos : ∃ r ∈ maximalIdeal R, r ≠ 0 := by
      by_contra! h
      apply hz
      exact eq_bot_iff.mpr fun r hr => Ideal.mem_bot.mpr (h r hr)
    obtain ⟨s, W, hs⟩ := family_of_witnesses j hjlocal hjreg hpos
    exact combine_witnesses j hjmap s W hs

end Mo226660

theorem OMA.solution : type_of% @OMA.S_mo_226660.main := by
  intro R _ _ _ _
  exact Mo226660.solve R
