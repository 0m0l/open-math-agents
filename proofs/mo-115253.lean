import OMAStatements.S_mo_115253
/- References:
Timothy Foo, Which integer polynomials represent fewer primes when shifted, 2012, https://mathoverflow.net/questions/115253/which-integer-polynomials-represent-fewer-primes-in-terms-of-order-of-magnitude
Jean Neukirch, Algebraic Number Theory, 1999, Dedekind zeta functions, https://doi.org/10.1007/978-3-662-03983-0
Viggo Brun and E. C. Titchmarsh, Brun–Titchmarsh theorem, https://encyclopediaofmath.org/wiki/Brun%E2%80%93Titchmarsh_theorem
Chris Birkbeck, Riccardo Brasca and contributors, Chebotarev Density, https://github.com/CBirkbeck/chebotarev-density/tree/a00054a0e6bbc394b0e81de750db0cd2efc8bd88
-/
import Mathlib

/-! Prime-ideal Dirichlet sums from the Dedekind zeta pole and Euler product.
Adapted from Chris Birkbeck, Riccardo Brasca and the contributors to
CBirkbeck/chebotarev-density, revision
a00054a0e6bbc394b0e81de750db0cd2efc8bd88, under Apache-2.0.
The Euler product originally comes from flt-regular-bernoulli.
The comparison of rational reduction counts is independent of that source. -/
noncomputable section

open Filter Topology

theorem tendsto_log_one_div_sub_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero

end
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

end NumberFieldEulerProduct

end Chebotarev
end
noncomputable section

open Filter NumberField Topology Set

namespace Chebotarev

variable {K : Type*} [Field K] [NumberField K] {S : Set (Ideal (𝓞 K))} {δ : ℝ}

def primeIdealZetaSum (S : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)

theorem primeIdealZetaSum_def (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum S s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := rfl

private theorem summable_nonzeroIdeal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_nonzeroIdeal_absNorm_cpow K (s := (s : ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by
      rw [Complex.neg_re, Complex.ofReal_re]

theorem summable_prime_absNorm_rpow (S : Set (Ideal (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) := by
  have hi : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K)) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  exact ((summable_nonzeroIdeal_absNorm_rpow hs).comp_injective hi).congr fun _ ↦ rfl

theorem primeIdealZetaSum_union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T) {s : ℝ}
    (hs : 1 < s) :
    primeIdealZetaSum (S ∪ T) s = primeIdealZetaSum S s + primeIdealZetaSum T s := by
  let eS : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← (summable_prime_absNorm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1 : Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

variable (K)

private theorem summable_prime2_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).injective).congr
    fun _ ↦ rfl

private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) :=
  have : (2 : ℕ) ≤ Ideal.absNorm 𝔭 := Nat.two_le_iff _ |>.2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩
  mod_cast this

private theorem absNorm_rpow_neg_lt_one {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) {s : ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by have := two_le_absNorm_of_prime K hp hne; linarith) (by linarith)

private theorem primeIdealHigherTail_term_le {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ)) := by
  set x : ℝ := (Ideal.absNorm 𝔭 : ℝ)
  have hx : (2 : ℝ) ≤ x := two_le_absNorm_of_prime K hp hne
  have hxs_half : x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0 : ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp : x ^ (-(2 : ℝ) * s) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv]
  calc x ^ (-(2 : ℝ) * s) * (1 - x ^ (-s))⁻¹
      ≤ x ^ (-(2 : ℝ)) * 2 := mul_le_mul hexp hinv_le (by positivity) (by positivity)
    _ = 2 * x ^ (-(2 : ℝ)) := by ring

theorem primeIdealZetaHigherTail_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := fun 𝔭 ↦
    primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime2_absNorm_rpow K one_lt_two).mul_left 2
  calc ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
      ≤ ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) :=
        (Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound hsummable_rhs
    _ = 2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := tsum_mul_left

private theorem primeIdealZetaSum_univ_eq_tsum_prime2 (s : ℝ) :
    primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).tsum_eq
    fun 𝔭 ↦ (Ideal.absNorm (𝔭.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)]
  rfl

private theorem one_sub_absNorm_rpow_pos {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) : (0 : ℝ) < 1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s) := by
  have := absNorm_rpow_neg_lt_one K hp hne hs
  linarith

private theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hden : 0 < 1 - x := by linarith
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos hden; linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add,
    div_one, abs_of_nonneg hx0, Nat.reduceAdd] at key
  linarith [(abs_le.mp key).1]

private theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  refine ((Real.summable_log_one_add_of_summable
    (summable_prime2_absNorm_rpow K hs).neg).neg).congr fun 𝔭 ↦ ?_
  rw [sub_eq_add_neg]

private theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s : ℂ)).re =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum : Summable (fun 𝔭 ↦ Real.log (g 𝔭)) := by
    refine (summable_neg_log_one_sub_absNorm_rpow K hs).congr (fun 𝔭 ↦ ?_)
    rw [hg, Real.log_inv]
  have hCprod : HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)) : ℝ) : ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s : ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dedekindZeta_eq_tprod_primeIdeal K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]

private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeIdealZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
  set h : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := fun 𝔭 ↦ absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh : Summable h := by
    have hnn : ∀ 𝔭, 0 ≤ h 𝔭 := fun 𝔭 ↦ by
      rw [hh]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le
    refine Summable.of_nonneg_of_le hnn (fun 𝔭 ↦ primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summable_prime2_absNorm_rpow K one_lt_two).mul_left 2)
  have hsummf : Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  calc ∑' 𝔭, f 𝔭 ≤ ∑' 𝔭, h 𝔭 := hsummf.tsum_le_tsum hfle hsummh
    _ ≤ C := hs_tail

theorem logDedekindZeta_sub_primeIdealZetaSum_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), |Real.log (dedekindZeta K (s : ℂ)).re
      - primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dedekindZeta_re_eq_tsum_neg_log_one_sub K hs1,
    primeIdealZetaSum_univ_eq_tsum_prime2 K s,
    ← (summable_neg_log_one_sub_absNorm_rpow K hs1).tsum_sub
      (summable_prime2_absNorm_rpow K hs1)]

theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K (s : ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s - 1) * (dedekindZeta K (s : ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0 : ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0 : ℝ) < (s - 1) * (dedekindZeta K (s : ℂ)).re := by linarith
  have hζpos : (0 : ℝ) < (dedekindZeta K (s : ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le

theorem log_minus_bounded_le_primeIdealZetaSum :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

theorem primeIdealZetaSum_le_log_plus_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

end Chebotarev
end

section
open NumberField Filter Set
open scoped Topology
namespace WeakDensity436
noncomputable section

abbrev Fibr (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {I : Ideal (𝓞 K) // I.absNorm=p}

lemma count_homs (K : Type*) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    Nat.card (𝓞 K →+* ZMod p)=Nat.card (Fibr K p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have sur (f : 𝓞 K →+* ZMod p) : Function.Surjective f := fun x => ⟨(x.val:ℕ),by simp⟩
  let g (f : 𝓞 K →+* ZMod p) : Fibr K p :=
    ⟨RingHom.ker f, (Nat.card_congr (f.quotientKerEquivOfSurjective (sur f)).toEquiv).trans (by simp [Nat.card_eq_fintype_card])⟩
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro f h eq
    have e : RingHom.ker f=RingHom.ker h := congrArg Subtype.val eq
    ext x
    have d : x-((f x).val:ℕ) ∈ RingHom.ker f := by change f _=0; simp
    rw [e] at d
    change h _=0 at d
    simpa using (sub_eq_zero.mp (by simpa only [map_sub,map_natCast,ZMod.natCast_zmod_val] using d)).symm
  · rintro ⟨I,hi⟩
    letI := (Ideal.absNorm_ne_zero_iff I).mp (hi ▸ hp.ne_zero)
    letI := Fintype.ofFinite (𝓞 K ⧸ I)
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (by rw [←Nat.card_eq_fintype_card]; exact hi)
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),Subtype.ext ?_⟩
    ext x
    change e.symm (Ideal.Quotient.mk I x)=0 ↔ x∈I
    rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

abbrev Targets (K : Type*) [Field K] [NumberField K] (B : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | B < I.absNorm ∧ I.absNorm.Prime}

lemma project {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (h : I.IsPrime) (nz : I ≠ ⊥) :
    (I.under ℤ).absNorm.Prime ∧ (I.under ℤ).absNorm ^ I.inertiaDeg ℤ = I.absNorm := by
  letI := h
  letI : NeZero I := ⟨nz⟩
  exact ⟨Nat.absNorm_under_prime I,Ideal.absNorm_pow_inertiaDeg (I.under ℤ) I⟩

lemma fiber_bound {K : Type*} [Field K] [NumberField K] (S : Set (Ideal (𝓞 K))) (q : Nat.Primes) :
    let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
    let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
    Finite (g ⁻¹' {q} : Set A) ∧ Nat.card (g ⁻¹' {q} : Set A) ≤ Module.finrank ℚ K := by
  classical
  dsimp only
  let T := Ideal.span ({(q.val:ℤ)} : Set ℤ)
  have tn : T≠⊥ := by simp [T,q.property.ne_zero]
  letI : T.IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast q.property.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp q.property)).isMaximal tn
  let U := IsDedekindDomain.primesOverFinset T (𝓞 K)
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let j (x : (g ⁻¹' {q} : Set A)) : U := ⟨x.1.1, by
    apply (IsDedekindDomain.mem_primesOverFinset_iff tn _).mpr
    refine ⟨x.1.2.2.1,?_⟩
    have eq : (x.1.1.under ℤ).absNorm = q.val := congrArg Subtype.val (show g x.1=q from x.2)
    rw [Ideal.liesOver_iff,← Int.ideal_span_absNorm_eq_self (x.1.1.under ℤ),eq]⟩
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v:U => (v:Ideal (𝓞 K))) eq))
  refine ⟨Finite.of_injective j ji,(Nat.card_le_card_of_injective j ji).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,U] using
    Ideal.card_primesOverFinset_le_finrank (S := 𝓞 K) (K := ℚ) (L := K) tn

end
end WeakDensity436
namespace Chebotarev
open Set
open scoped ENNReal
theorem tsum_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (f : γ → ℝ≥0∞) (d : ℕ)
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, f (g b) ≤ (d : ℝ≥0∞) * ∑' y, f y := by
  rw [← ENNReal.tsum_fiberwise (fun b ↦ f (g b)) g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun y ↦ ?_)
  rw [tsum_congr (fun b : (g ⁻¹' {y} : Set β) ↦ by rw [b.2])]
  haveI := hfin y
  letI := Fintype.ofFinite (g ⁻¹' {y} : Set β)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  gcongr
  exact_mod_cast hfib y

/-- **Fibre-counting bound for real-valued sums.** The `ℝ`-valued companion of
`tsum_comp_le_card_fibre_mul`: for nonnegative summable `FA, FK` with `FA b ≤ FK (g b)` and every
fibre `g ⁻¹' {y}` finite of size `≤ d`, the sum `Σ_b FA b` is at most `d · Σ_y FK y`. -/
theorem tsum_real_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (FA : β → ℝ)
    (FK : γ → ℝ) (d : ℕ) (hsummA : Summable FA) (hsummK : Summable FK) (hnonnegA : ∀ b, 0 ≤ FA b)
    (hnonnegK : ∀ y, 0 ≤ FK y) (hterm : ∀ b, FA b ≤ FK (g b))
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, FA b ≤ (d : ℝ) * ∑' y, FK y := by
  have hchain : ∑' b, ENNReal.ofReal (FA b)
      ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
    calc ∑' b, ENNReal.ofReal (FA b) ≤ ∑' b, ENNReal.ofReal (FK (g b)) :=
          ENNReal.tsum_le_tsum fun b ↦ ENNReal.ofReal_le_ofReal (hterm b)
      _ ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
          tsum_comp_le_card_fibre_mul g (ENNReal.ofReal <| FK ·) d hfin hfib
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonnegA hsummA,
    ← ENNReal.ofReal_tsum_of_nonneg hnonnegK hsummK] at hchain
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonnegA),
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg hnonnegK)),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hchain
end Chebotarev
open NumberField Filter Set Chebotarev
open scoped Topology
namespace WeakDensity436
noncomputable section

lemma high_tail (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 1<s → primeIdealZetaSum (Targets K B)ᶜ s ≤ C := by
  classical
  let S := (Targets K B)ᶜ
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I:A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let w (n:ℕ) : ℝ := (n:ℝ)^(-(2:ℝ))+(if n≤B then 1 else 0)
  have ws : Summable w := (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ)< -1)).add (by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_Iic B).subset
    intro n hn
    by_contra h; exact hn (if_neg h))
  have wn (n:ℕ) : 0≤w n := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by split_ifs <;> norm_num)
  refine ⟨Module.finrank ℚ K * ∑' q:Nat.Primes, w q.val,fun s hs => ?_⟩
  apply Chebotarev.tsum_real_comp_le_card_fibre_mul g _ _ _
    (summable_prime_absNorm_rpow S hs) (ws.comp_injective Subtype.val_injective)
    (fun _ => by positivity) (fun q => wn q.val)
    _ (fun q => (fiber_bound S q).1) (fun q => (fiber_bound S q).2)
  intro I
  let J := I.val
  have primes := (g I).property
  have eq : (g I).val ^ J.inertiaDeg ℤ=J.absNorm := (project J I.2.2.1 I.2.2.2).2
  letI : J.IsPrime := I.2.2.1
  letI : J.LiesOver (J.under ℤ) := Ideal.over_under J
  have fpos := Ideal.inertiaDeg_pos J ℤ
  have lo : (1:ℝ)≤(g I).val := by exact_mod_cast primes.one_le
  have pn : 0 < (g I).val := primes.pos
  have normlo : (g I).val ≤ J.absNorm := by rw [←eq]; exact Nat.le_self_pow (by omega) _
  change (J.absNorm:ℝ)^(-s) ≤ w (g I).val
  by_cases small : (g I).val ≤ B
  · have o : (J.absNorm:ℝ)^(-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primes.one_le.trans normlo) (by linarith)
    dsimp [w]; rw [if_pos small]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (g I).val) (-(2:ℝ))]
  · have deg : 2≤J.inertiaDeg ℤ := by
      by_contra hh
      have e : J.inertiaDeg ℤ=1 := by omega
      rw [e,pow_one] at eq
      exact I.2.1 (show B<J.absNorm ∧ J.absNorm.Prime by rw [←eq]; exact ⟨by omega,primes⟩)
    dsimp only [w]; rw [if_neg small,add_zero,←eq,Nat.cast_pow,
      ←Real.rpow_natCast ((g I).val:ℝ) (J.inertiaDeg ℤ),←Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le lo
    have hh : (2:ℝ)≤J.inertiaDeg ℤ := by exact_mod_cast deg
    nlinarith [mul_le_mul hh hs.le (by norm_num) (by positivity : (0:ℝ)≤J.inertiaDeg ℤ)]
end
end WeakDensity436
end

-- Step H2 of reduction Erdos694.erdos_694.variants.inf_unique.R1.H1.R1.
-- Proof: Brun-Titchmarsh in progressions plus Mertens II give an m-th falling-factorial moment bound
-- for the number of small prime factors of p - 1; a square-part sieve handles repeated factors.
-- Pasted (pruned to the dependency closure): HilbertDB.BrunTitchmarsh (own Selberg sieve, sieve core
-- adapted from the abstract Selberg sieve of Steven Enamakel), HilbertDB.MertensSecond (own).

-- tags: Brun–Titchmarsh, Selberg sieve, primes in short intervals, primes in arithmetic progressions, upper bound sieve, π(x+y)-π(x) ≪ y/log y, Chebyshev upper bound, Selberg G ≥ (φ(q)/q) log z
-- use-when: explicit upper bound for the number of primes in (x, x+y] (≤ 165 y/log y, y ≥ 2), in a progression p ≡ a mod q up to x (≤ 170 x/(φ(q) log(x/q)), q < x), in (X, 2X] (≤ 165 X/log X) or in (x, x+x^θ] (≤ 330 x^θ/(θ log x)); sieve forms with free level z
-- source: own (Selberg sieve + G lower bound); sieve core copied from lemmas/NumberTheory/CoprimeSelbergSieve.lean (abstract Selberg/Rankin from @senamakel's Erdos16 romanoff R1.H1)
section

open scoped Classical
open Finset

namespace HilbertDB.BrunTitchmarsh

variable {ι : Type*} [DecidableEq ι]
/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => hFun_pos hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract
/-! ## Counting residue conditions -/


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, 0 < q := fun q hq => hS q (mem_insert_of_mem hq)
    have hSc' : (S : Set ℕ).Pairwise Nat.Coprime := hSc.mono (by simp)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => hS' q hq
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      hSc (by simp) (by simp [hq]) (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp, ← ih hS' hSc']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => hS p hp
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS hSc
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 0 < p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast hQ p hp)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast hQ p hp
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp))
      (hQc.mono (by exact_mod_cast hSQ)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => hQ p (hS.1 hp)

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

/-- Distinct subsets of a pairwise coprime family of numbers `≥ 2` have distinct products. -/
theorem prod_injOn {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p) (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ Q) (h : ∏ p ∈ S, p = ∏ p ∈ T, p) : S = T := by
  have key : ∀ {S T : Finset ℕ}, S ⊆ Q → T ⊆ Q → ∏ p ∈ S, p = ∏ p ∈ T, p → S ⊆ T := by
    intro S T hS hT h p hp
    by_contra hpT
    have hdvd : p ∣ ∏ q ∈ T, q := h ▸ dvd_prod_of_mem (fun i : ℕ => i) hp
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq =>
      hQc (hS hp) (hT hq) (fun e => hpT (e ▸ hq))
    have := Nat.Coprime.eq_one_of_dvd hcop hdvd
    have := hQ2 p (hS hp)
    omega
  exact Subset.antisymm (key hS hT h) (key hT hS h.symm)

theorem card_levelFamily_le {Q : Finset ℕ} (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      exact prod_injOn hQ2 hQc hS.1 hT.1 h)
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ2 : ∀ p ∈ Q, 2 ≤ p)
    (hQc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ Q, 0 < p := fun p hp => by have := hQ2 p hp; omega
  have key := selberg_residue N Q hQ hQc C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => hQ p (h₁'.1 (mem_inter.mp hp).1))
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ2 hQc z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Selberg's G ≥ log z for the one-dimensional prime sieve -/

theorem hFun_inv_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hFun
  apply div_nonneg (by positivity)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

/-- Truncated geometric series: `Σ_{1 ≤ k < K} p^{-k} ≤ 1/(p-1) = h(p)`. -/
theorem geom_le_hFun {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 / (p : ℝ)) ^ k ≤ hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have := geom_sum_Ico_le_of_lt_one (m := 1) (n := K) (x := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  simpa [hFun] using this

/-- For a set `S` of primes, the `m < z` with prime support exactly `S` contribute at most
`Π_{p∈S} 1/(p-1)` to the harmonic sum. -/
theorem sum_fiber_le_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ m ∈ (Ico 1 z).filter (fun m => m.primeFactors = S), 1 / (m : ℝ)
      ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p := by
  set F := (Ico 1 z).filter (fun m => m.primeFactors = S)
  set φ : ℕ → ((a : ℕ) → a ∈ S → ℕ) := fun m => fun p _ => m.factorization p
  have hF : ∀ m ∈ F, m ≠ 0 ∧ m < z ∧ m.primeFactors = S := by
    intro m hm
    simp only [F, mem_filter, mem_Ico] at hm
    exact ⟨by omega, hm.1.2, hm.2⟩
  have hinj : Set.InjOn φ F := by
    intro m hm m' hm' h
    obtain ⟨h0, -, hpf⟩ := hF m hm
    obtain ⟨h0', -, hpf'⟩ := hF m' hm'
    refine Nat.eq_of_factorization_eq h0 h0' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun (congrFun h p) hp
    · have a : p ∉ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
      have b : p ∉ m'.factorization.support := by rw [Nat.support_factorization, hpf']; exact hp
      rw [Finsupp.notMem_support_iff.mp a, Finsupp.notMem_support_iff.mp b]
  have himg : F.image φ ⊆ S.pi (fun _ => Ico 1 z) := by
    intro f hf
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hf
    obtain ⟨h0, hz, hpf⟩ := hF m hm
    rw [mem_pi]
    intro p hp
    simp only [φ, mem_Ico]
    have hp' : p ∈ m.factorization.support := by rw [Nat.support_factorization, hpf]; exact hp
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp'),
      (Nat.factorization_lt p h0).trans hz⟩
  have hterm : ∀ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) = 1 / (m : ℝ) := by
    intro m hm
    obtain ⟨h0, -, hpf⟩ := hF m hm
    simp only [φ]
    rw [prod_attach S (fun p => (1 / (p : ℝ)) ^ m.factorization p)]
    have e : (m : ℝ) = ∏ p ∈ S, (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
      rw [hpf]; push_cast; rfl
    rw [e]; simp only [div_pow, one_pow]; rw [prod_div_distrib, prod_const_one]
  have hnn : ∀ f ∈ S.pi (fun _ => Ico 1 z),
      0 ≤ ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) := fun f _ =>
    prod_nonneg fun x _ => by positivity
  calc ∑ m ∈ F, 1 / (m : ℝ)
      = ∑ m ∈ F, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (φ m x.1 x.2) :=
        (sum_congr rfl hterm).symm
    _ = ∑ f ∈ F.image φ, ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        (sum_image (f := fun f => ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2)) hinj).symm
    _ ≤ ∑ f ∈ S.pi (fun _ => Ico 1 z), ∏ x ∈ S.attach, (1 / (x.1 : ℝ)) ^ (f x.1 x.2) :=
        sum_le_sum_of_subset_of_nonneg himg fun f hf _ => hnn f hf
    _ = ∏ p ∈ S, ∑ k ∈ Ico 1 z, (1 / (p : ℝ)) ^ k :=
        (prod_sum S (fun _ => Ico 1 z) (fun p k => (1 / (p : ℝ)) ^ k)).symm
    _ ≤ ∏ p ∈ S, hFun (fun p : ℕ => 1 / (p : ℝ)) p :=
        prod_le_prod (fun p _ => sum_nonneg fun k _ => by positivity)
          (fun p hp => geom_le_hFun (hS p hp).two_le z)

/-- **Selberg's `G` dominates the harmonic sum** (one-dimensional prime case). If `Q` is a set
of primes containing every prime `< z`, then with `g(p) = 1/p`,
`Σ_{1 ≤ m < z} 1/m ≤ G = Σ_{S ⊆ Q, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem harmonic_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    ∑ m ∈ Ico 1 z, 1 / (m : ℝ) ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) := by
  have hmaps : ∀ m ∈ Ico 1 z, m.primeFactors ∈ levelFamily Q z := by
    intro m hm
    rw [mem_Ico] at hm
    have h0 : m ≠ 0 := by omega
    simp only [levelFamily, mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, ?_⟩
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact hQz p hpp (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hm.2)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)) hm.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  have hSQ : S ⊆ Q := mem_powerset.mp (mem_filter.mp hS).1
  exact sum_fiber_le_prod S (fun p hp => hQ p (hSQ hp)) z

/-- `log z ≤ Σ_{1 ≤ m < z} 1/m` for `z ≥ 1`. -/
theorem log_le_sum_Ico_inv (z : ℕ) (hz : 1 ≤ z) :
    Real.log z ≤ ∑ m ∈ Ico 1 z, 1 / (m : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, z = n + 1 := ⟨z - 1, by omega⟩
  have h := log_add_one_le_harmonic n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Ico 1 (n + 1) = Icc 1 n := by ext; simp [mem_Ico, mem_Icc]
  rw [e]; simpa using h

/-- **`G ≥ log z`** for the one-dimensional prime sieve: `Q` a set of primes containing all
primes `< z`, `g(p) = 1/p`, support `levelFamily Q z`. -/
theorem log_le_selbergG (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (z : ℕ) (hz : 1 ≤ z) (hQz : ∀ p, p.Prime → p < z → p ∈ Q) :
    Real.log z ≤ selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
  (log_le_sum_Ico_inv z hz).trans (harmonic_le_selbergG Q hQ z hQz)

/-! ## Removing the primes dividing `q` from `G` -/

theorem selbergG_le_prod_mul (z q : ℕ) (hq : q ≠ 0) :
    selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily ((range z).filter Nat.Prime) z)
      ≤ (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  set g : ℕ → ℝ := fun p : ℕ => 1 / (p : ℝ)
  set P := q.primeFactors
  set LF := levelFamily ((range z).filter Nat.Prime) z
  set LFq := levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z
  set H : Finset ℕ → ℝ := fun S => ∏ p ∈ S, hFun g p
  have hH : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → 0 ≤ H S := fun S hS =>
    prod_nonneg fun p hp => hFun_inv_nonneg (hS p hp).two_le
  set ψ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S ∩ P, S \ P)
  have hinj : Set.InjOn ψ LF := by
    intro S _ T _ h
    simp only [ψ, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S P, ← sdiff_union_inter T P, h.1, h.2]
  have himg : LF.image ψ ⊆ P.powerset ×ˢ LFq := by
    intro x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    simp only [LF, levelFamily, mem_filter, mem_powerset] at hS
    simp only [ψ, mem_product, mem_powerset, LFq, levelFamily, mem_filter]
    refine ⟨inter_subset_right, ?_, ?_⟩
    · intro p hp
      rw [mem_sdiff] at hp
      have h1 := hS.1 hp.1
      rw [mem_filter] at h1 ⊢
      exact ⟨h1.1, h1.2, fun hd => hp.2 (Nat.mem_primeFactors.mpr ⟨h1.2, hd, hq⟩)⟩
    · refine lt_of_le_of_lt ?_ hS.2
      exact prod_le_prod_of_subset_of_one_le' sdiff_subset
        fun p hp _ => (mem_filter.mp (hS.1 hp)).2.one_lt.le
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hLFq : ∀ S ∈ LFq, ∀ p ∈ S, p.Prime := fun S hS p hp => by
    simp only [LFq, levelFamily, mem_filter, mem_powerset] at hS
    exact (mem_filter.mp (hS.1 hp)).2.1
  calc selbergG g LF = ∑ S ∈ LF, H (ψ S).1 * H (ψ S).2 := by
        unfold selbergG; refine sum_congr rfl fun S _ => ?_
        simp only [H, ψ]; rw [prod_inter_mul_prod_sdiff]
    _ = ∑ x ∈ LF.image ψ, H x.1 * H x.2 :=
        (sum_image (f := fun x => H x.1 * H x.2) hinj).symm
    _ ≤ ∑ x ∈ P.powerset ×ˢ LFq, H x.1 * H x.2 :=
        sum_le_sum_of_subset_of_nonneg himg fun x hx _ =>
          mul_nonneg (hH _ fun p hp => hPp p (mem_powerset.mp (mem_product.mp hx).1 hp))
            (hH _ (hLFq _ (mem_product.mp hx).2))
    _ = (∑ A ∈ P.powerset, H A) * ∑ B ∈ LFq, H B := by rw [sum_product, sum_mul_sum]
    _ = _ := by rw [prod_one_add]; rfl

/-- `φ(q)/q = Π_{p ∣ q} (1 - 1/p)` and `Π_{p∣q} (1 + h(p)) · φ(q)/q = 1` for `h(p) = 1/(p-1)`. -/
theorem prod_one_add_hFun_mul_totient (q : ℕ) (hq : q ≠ 0) :
    (∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) * ((Nat.totient q : ℝ) / q) = 1 := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [h, mul_div_cancel_left₀ _ hq0, ← prod_mul_distrib]
  refine prod_eq_one fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  unfold hFun
  field_simp
  ring

/-- **Selberg's `G` for primes not dividing `q`:** `(φ(q)/q) log z ≤ G_q`, where
`G_q = Σ_{S ⊆ {p < z prime, p ∤ q}, Π S < z} Π_{p∈S} 1/(p-1)`. -/
theorem totient_mul_log_le_selbergG (z q : ℕ) (hz : 1 ≤ z) (hq : q ≠ 0) :
    (Nat.totient q : ℝ) / q * Real.log z
      ≤ selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) := by
  have hG := log_le_selbergG ((range z).filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2) z hz
    (fun p hp hpz => mem_filter.mpr ⟨mem_range.mpr hpz, hp⟩)
  have hsplit := selbergG_le_prod_mul z q hq
  have hone := prod_one_add_hFun_mul_totient q hq
  have hr : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  calc (Nat.totient q : ℝ) / q * Real.log z
      ≤ (Nat.totient q : ℝ) / q * selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter Nat.Prime) z) := mul_le_mul_of_nonneg_left hG hr
    _ ≤ (Nat.totient q : ℝ) / q * ((∏ p ∈ q.primeFactors, (1 + hFun (fun p : ℕ => 1 / (p : ℝ)) p)) *
        selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)) :=
        mul_le_mul_of_nonneg_left hsplit hr
    _ = _ := by rw [← mul_assoc, mul_comm ((Nat.totient q : ℝ) / q), hone, one_mul]

/-- **Selberg sieve on `r + q j`.** The number of `j < N` with `r + q j` a prime `≥ z` is at most
`N / G_q + z^4` (no coprimality assumption on `r, q` needed). -/
theorem sifted_count (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ N / selbergG (fun p : ℕ => 1 / (p : ℝ))
          (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z) + (z : ℝ) ^ 4 := by
  set Q := (range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hQ2 : ∀ p ∈ Q, 2 ≤ p := fun p hp => (mem_filter.mp hp).2.1.two_le
  have hQc : (Q : Set ℕ).Pairwise Nat.Coprime := fun p hp p' hp' hne =>
    (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hp').2.1).mpr hne
  set C : ℕ → ℕ → Prop := fun ℓ j => ℓ ∣ r + q * j
  have hper : ∀ ℓ n, C ℓ n ↔ C ℓ (n % ℓ) := by
    intro ℓ n
    simp only [C]
    have e : r + q * n = (r + q * (n % ℓ)) + ℓ * (q * (n / ℓ)) := by
      conv_lhs => rw [← Nat.mod_add_div n ℓ]
      ring
    rw [e]
    exact Nat.dvd_add_left (dvd_mul_right _ _)
  have hω : ∀ ℓ ∈ Q, omega C ℓ = 1 := by
    intro ℓ hℓ
    have hℓp := (mem_filter.mp hℓ).2.1
    have hcop : Nat.Coprime q ℓ := ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr (mem_filter.mp hℓ).2.2).symm
    have hP : ∀ n, ℓ ∣ n ↔ ℓ ∣ n % ℓ := fun n => (Nat.dvd_mod_iff (dvd_refl ℓ)).symm
    have := card_filter_range_shift (fun t => ℓ ∣ t) hℓp.pos hcop hP r
    unfold omega
    simp only [C]
    rw [this]
    have e : (range ℓ).filter (fun t => ℓ ∣ t) = {0} := by
      ext t
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hℓp.pos, dvd_zero ℓ⟩
    rw [e, card_singleton]
  have hω0 : ∀ p ∈ Q, 0 < omega C p := fun p hp => by rw [hω p hp]; omega
  have hω1 : ∀ p ∈ Q, omega C p < p := fun p hp => by rw [hω p hp]; have := hQ2 p hp; omega
  have key := selberg_residue_level N z hz Q hQ2 hQc C hper hω0 hω1
  have hG : selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z)
      = selbergG (fun p : ℕ => 1 / (p : ℝ)) (levelFamily Q z) :=
    selbergG_congr levelFamily_subset fun p hp => by rw [hω p hp]; simp
  rw [hG] at key
  refine le_trans ?_ key
  have hsub : (range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)
      ⊆ (range N).filter (fun n => ∀ p ∈ Q, ¬ C p n) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, fun ℓ hℓ hd => ?_⟩
    have hℓp := (mem_filter.mp hℓ).2.1
    have hℓz := mem_range.mp (mem_filter.mp hℓ).1
    rcases hj.2.1.eq_one_or_self_of_dvd ℓ hd with h | h
    · exact hℓp.one_lt.ne' h
    · omega
  have hcR : (((range N).filter (fun j => (r + q * j).Prime ∧ z ≤ r + q * j)).card : ℝ)
      ≤ (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  refine le_of_le_of_eq hcR ?_
  congr 2
  ext n; simp only [mem_filter]

/-- **Sieve form of Brun–Titchmarsh in progressions.** For `q ≥ 1`, `z ≥ 2` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ z + (⌊x/q⌋ + 1) / ((φ(q)/q) log z) + z^4`. -/
theorem primes_AP_le_sieve (x q a z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ z + ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) + (z : ℝ) ^ 4 := by
  set A := (range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)
  set B := (range (x / q + 1)).filter
    (fun j => (a % q + q * j).Prime ∧ z ≤ a % q + q * j)
  have hsub : A ⊆ (range z).filter Nat.Prime ∪ B.image (fun j => a % q + q * j) := by
    intro p hp
    simp only [A, mem_filter, mem_range] at hp
    rw [mem_union]
    by_cases hpz : p < z
    · left; exact mem_filter.mpr ⟨mem_range.mpr hpz, hp.2.1⟩
    · right
      refine mem_image.mpr ⟨p / q, ?_, ?_⟩
      · have e : a % q + q * (p / q) = p := by rw [← hp.2.2]; exact Nat.mod_add_div p q
        simp only [B, mem_filter, mem_range, e]
        refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), hp.2.1, by omega⟩
      · rw [← hp.2.2]; exact Nat.mod_add_div p q
  have hcard : (A.card : ℝ) ≤ z + B.card := by
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : ((range z).filter Nat.Prime).card ≤ z := (card_filter_le _ _).trans (card_range z).le
    have h3 := card_image_le (s := B) (f := fun j => a % q + q * j)
    have : A.card ≤ z + B.card := by omega
    exact_mod_cast this
  have hB := sifted_count (a % q) q (x / q + 1) z hq hz
  have hGq := totient_mul_log_le_selbergG z q (by omega) (by omega)
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hpos : 0 < (Nat.totient q : ℝ) / q * Real.log z := by
    have : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hdiv : ((x / q + 1 : ℕ) : ℝ) / selbergG (fun p : ℕ => 1 / (p : ℝ))
        (levelFamily ((range z).filter (fun p => p.Prime ∧ ¬ p ∣ q)) z)
      ≤ ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z) := by
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) hpos hGq
  linarith

/-! ## Choosing the level `z = ⌈t^{1/5}⌉` -/

theorem level_choice (t : ℝ) (ht : 1 < t) :
    2 ≤ ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧ Real.log t / 5 ≤ Real.log ⌈t ^ (1 / 5 : ℝ)⌉₊ ∧
      (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) + (⌈t ^ (1 / 5 : ℝ)⌉₊ : ℝ) ^ 4 ≤ 160 * t / Real.log t := by
  set u := t ^ (1 / 5 : ℝ) with hu
  have hu1 : 1 < u := Real.one_lt_rpow ht (by norm_num)
  have hu5 : u ^ 5 = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlogt : Real.log t = 5 * Real.log u := by
    rw [← hu5, Real.log_pow]; norm_num
  have hz2 : 1 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hu1)
  have hzle : (⌈u⌉₊ : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one (show 0 ≤ u by linarith); linarith
  have hzge : u ≤ ⌈u⌉₊ := Nat.le_ceil u
  refine ⟨hz2, ?_, ?_⟩
  · rw [hlogt]
    have := Real.log_le_log (by linarith) hzge
    linarith
  · have hlpos : 0 < Real.log t := Real.log_pos ht
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hz4 : (⌈u⌉₊ : ℝ) ^ 4 ≤ (2 * u) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hzle 4
    rw [le_div_iff₀ hlpos]
    have hu4 : 1 ≤ u ^ 3 := one_le_pow₀ hu1.le
    have h1 : (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 ≤ 32 * u ^ 4 := by nlinarith
    have h2 : Real.log t ≤ 5 * u := by linarith
    have h3 : 0 ≤ (⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4 := by positivity
    calc ((⌈u⌉₊ : ℝ) + (⌈u⌉₊ : ℝ) ^ 4) * Real.log t ≤ (32 * u ^ 4) * (5 * u) :=
          mul_le_mul h1 h2 hlpos.le (by positivity)
      _ = 160 * u ^ 5 := by ring
      _ = 160 * t := by rw [hu5]

/-- **Brun–Titchmarsh in arithmetic progressions.** For `1 ≤ q < x` and any `a`,
`#{p ≤ x prime : p ≡ a (mod q)} ≤ 170 x / (φ(q) log(x/q))`. -/
theorem brun_titchmarsh_AP (x q a : ℕ) (hq : 1 ≤ q) (hqx : q < x) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
      ≤ 170 * x / (Nat.totient q * Real.log ((x : ℝ) / q)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqxR : (q : ℝ) < x := by exact_mod_cast hqx
  set t : ℝ := (x : ℝ) / q with ht
  have ht1 : 1 < t := by rw [ht, lt_div_iff₀ hq0]; linarith
  obtain ⟨hz2, hlz, herr⟩ := level_choice t ht1
  set z := ⌈t ^ (1 / 5 : ℝ)⌉₊
  have h := primes_AP_le_sieve x q a z hq hz2
  have hL : 0 < Real.log t := Real.log_pos ht1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hnum : ((x / q : ℕ) + 1 : ℝ) ≤ 2 * t := by
    have : ((x / q : ℕ) : ℝ) ≤ t := Nat.cast_div_le
    linarith
  have hden : (Nat.totient q : ℝ) / q * (Real.log t / 5)
      ≤ (Nat.totient q : ℝ) / q * Real.log z :=
    mul_le_mul_of_nonneg_left hlz (by positivity)
  have hmain : ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
      ≤ 10 * x / (Nat.totient q * Real.log t) := by
    calc ((x / q : ℕ) + 1 : ℝ) / ((Nat.totient q : ℝ) / q * Real.log z)
        ≤ (2 * t) / ((Nat.totient q : ℝ) / q * (Real.log t / 5)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 10 * x / (Nat.totient q * Real.log t) := by rw [ht]; field_simp; ring
  have herr' : 160 * t / Real.log t ≤ 160 * x / (Nat.totient q * Real.log t) := by
    have e : 160 * t / Real.log t = 160 * x / (q * Real.log t) := by rw [ht]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hφq hL.le)
  have e : 170 * (x : ℝ) / (Nat.totient q * Real.log t)
      = 10 * x / (Nat.totient q * Real.log t) + 160 * x / (Nat.totient q * Real.log t) := by ring
  linarith

end HilbertDB.BrunTitchmarsh

end

open NumberField UniqueFactorizationMonoid
open scoped NumberField

namespace ShiftedNorm

private abbrev Fibr (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {I : Ideal (𝓞 K) // I.absNorm = p}

private def badPrime (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  IsEmpty (Fibr K p.val)

private theorem norm_no_simple_factor (K : Type*) [Field K] [NumberField K] (q : Nat.Primes)
    (hq : badPrime K q) {n : ℕ} (hn : n ≠ 0)
    (x : 𝓞 K) (hx : Algebra.norm ℤ x = (n : ℤ)) :
    q.val ∣ n → q.val ^ 2 ∣ n := by
  classical
  let I : Ideal (𝓞 K) := Ideal.span {x}
  have hnI : I.absNorm = n := by
    change (Ideal.span ({x} : Set (𝓞 K))).absNorm = n
    rw [Ideal.absNorm_span_singleton, hx, Int.natAbs_natCast]
  have hI : I ≠ ⊥ := by
    intro h
    exact hn (by simpa [h, Ideal.absNorm_bot] using hnI.symm)
  have hideal (J : Ideal (𝓞 K)) (hJ : J ∈ normalizedFactors I) :
      q.val ∣ J.absNorm → q.val ^ 2 ∣ J.absNorm := by
    intro hdiv
    have pj := prime_of_normalized_factor J hJ
    letI := Ideal.isPrime_of_prime pj
    letI : NeZero J := ⟨pj.ne_zero⟩
    letI : J.LiesOver (J.under ℤ) := Ideal.over_under J
    have ep := Ideal.absNorm_pow_inertiaDeg (J.under ℤ) J
    have pr := Nat.absNorm_under_prime J
    have hqj : q.val = (J.under ℤ).absNorm :=
      (Nat.prime_dvd_prime_iff_eq q.property pr).mp
        (q.property.dvd_of_dvd_pow (ep ▸ hdiv))
    rw [← hqj] at ep
    have hge : 2 ≤ J.inertiaDeg ℤ := by
      have hpos := Ideal.inertiaDeg_pos J ℤ
      by_contra! hlt
      have he : J.inertiaDeg ℤ = 1 := by omega
      exact hq.false ⟨J, by simpa [he] using ep.symm⟩
    rw [← ep]
    exact pow_dvd_pow _ hge
  have lift (T : Multiset (Ideal (𝓞 K))) (hT : ∀ J ∈ T, J ∈ normalizedFactors I) :
      q.val ∣ T.prod.absNorm → q.val ^ 2 ∣ T.prod.absNorm := by
    induction T using Multiset.induction_on with
    | empty => simp [q.property.not_dvd_one]
    | cons J T ih =>
      rw [Multiset.prod_cons, map_mul]
      intro h
      rcases q.property.dvd_mul.mp h with h | h
      · exact dvd_mul_of_dvd_left (hideal J (hT J (by simp)) h) _
      · exact dvd_mul_of_dvd_right (ih (fun j hj => hT j (by simp [hj])) h) _
  simpa only [Ideal.prod_normalizedFactors_eq_self hI, hnI] using
    lift (normalizedFactors I) (fun _ h => h)

private def integerMap {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] (f : K →ₐ[ℚ] L) :
    𝓞 K →+* 𝓞 L where
  toFun x := ⟨f x.1, x.2.map (f.restrictScalars ℤ)⟩
  map_zero' := RingOfIntegers.ext (map_zero f)
  map_one' := RingOfIntegers.ext (map_one f)
  map_add' x y := RingOfIntegers.ext (map_add f (x : K) (y : K))
  map_mul' x y := RingOfIntegers.ext (map_mul f (x : K) (y : K))

private theorem two_integer_maps (K : Type*) [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (f g : 𝓞 K →+* 𝓞 L), f ≠ g := by
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  letI : NumberField L := NumberField.mk
  let k (f : K →ₐ[ℚ] AlgebraicClosure ℚ) : K →ₐ[ℚ] L :=
    f.codRestrict L.toSubalgebra (by
      intro x
      change f x ∈ ⨆ t : K →ₐ[ℚ] AlgebraicClosure ℚ, t.fieldRange
      exact (le_iSup (fun t : K →ₐ[ℚ] AlgebraicClosure ℚ => t.fieldRange) f) ⟨x, rfl⟩)
  have hc := AlgHom.card ℚ K (AlgebraicClosure ℚ)
  have ht : 1 < Fintype.card (K →ₐ[ℚ] AlgebraicClosure ℚ) := hc.symm ▸ hK
  obtain ⟨f, g, hfg⟩ := Fintype.one_lt_card_iff.mp ht
  refine ⟨L, inferInstance, inferInstance, integerMap (k f), integerMap (k g), ?_⟩
  intro h
  apply hfg
  have e : (k f).toRingHom = (k g).toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 K) (K := K) (L := L)
    intro x
    exact congrArg (fun z : 𝓞 L => (z : L)) (DFunLike.congr_fun h x)
  ext x
  exact congrArg (fun r : K →+* L => (r x : AlgebraicClosure ℚ)) e

end ShiftedNorm
noncomputable section
open NumberField Filter Set WeakDensity436
open Chebotarev hiding primeIdealZetaSum
open scoped NumberField Topology Classical

namespace ShiftedNorm

private def weight (s : ℝ) (q : Nat.Primes) : ℝ := (q.val : ℝ) ^ (-s)

private theorem weight_summable {s : ℝ} (hs : 1 < s) : Summable (weight s) :=
  (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective
    Nat.Primes.coe_nat_injective

private theorem ideal_count_summable (K : Type*) [Field K] [NumberField K] (B : ℕ)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun q : Nat.Primes => if B < q.val then
      (Nat.card (Fibr K q.val) : ℝ) * weight s q else 0) ∧
    (∑' q : Nat.Primes, if B < q.val then
      (Nat.card (Fibr K q.val) : ℝ) * weight s q else 0) =
      Chebotarev.primeIdealZetaSum (Targets K B) s := by
  classical
  let A := {I : Ideal (𝓞 K) // I ∈ Targets K B ∧ I.IsPrime ∧ I ≠ ⊥}
  let V (q : Nat.Primes) := {I : Fibr K q.val // B < q.val}
  let e : (Σ q : Nat.Primes, V q) ≃ A :=
    { toFun := fun ⟨q, ⟨I, h⟩⟩ =>
        ⟨I.val, ⟨by change B < I.val.absNorm ∧ I.val.absNorm.Prime; simp only [I.property]; exact ⟨h, q.property⟩,
          Ideal.isPrime_of_irreducible_absNorm (by rw [I.property]; exact q.property),
          fun hn => q.property.ne_zero (by rw [← I.property, hn, Ideal.absNorm_bot])⟩⟩
      invFun := fun ⟨I, h⟩ => ⟨⟨I.absNorm, h.1.2⟩, ⟨⟨I, rfl⟩, h.1.1⟩⟩
      left_inv := by
        rintro ⟨q, ⟨⟨I, hI⟩, h⟩⟩
        obtain ⟨p, hp⟩ := q
        dsimp at hI
        subst p
        rfl
      right_inv := fun _ => rfl }
  let w : (Σ q : Nat.Primes, V q) → ℝ := fun a => weight s a.1
  have he (a : Σ q : Nat.Primes, V q) : ((e a).val.absNorm : ℝ) ^ (-s) = w a := by
    rcases a with ⟨q, ⟨I, hI⟩⟩
    change (I.val.absNorm : ℝ) ^ (-s) = weight s q
    rw [I.property]
    rfl
  have hw : Summable w :=
    ((summable_prime_absNorm_rpow (Targets K B) hs).comp_injective e.injective).congr he
  have hfib (q : Nat.Primes) : (∑' a : V q, w ⟨q, a⟩) =
      if B < q.val then (Nat.card (Fibr K q.val) : ℝ) * weight s q else 0 := by
    by_cases h : B < q.val
    · letI : Fintype (Fibr K q.val) :=
        (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) q.val).fintype
      let v : V q ≃ Fibr K q.val := Equiv.subtypeUnivEquiv (fun _ => h)
      letI := Fintype.ofEquiv (Fibr K q.val) v.symm
      rw [if_pos h, tsum_fintype]
      simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_cast
      rw [Fintype.card_congr v, Nat.card_eq_fintype_card]
    · letI : IsEmpty (V q) := ⟨fun a => h a.property⟩
      simp [h]
  refine ⟨((summable_sigma_of_nonneg (fun a => by dsimp [w, weight]; positivity)).mp hw).2.congr
      hfib, ?_⟩
  simp_rw [← hfib]
  rw [← hw.tsum_sigma]
  have eq := e.tsum_eq (fun a : A => (a.val.absNorm : ℝ) ^ (-s))
  simpa only [he, Chebotarev.primeIdealZetaSum] using eq

private theorem rational_ideal_count (q : Nat.Primes) : Nat.card (Fibr ℚ q.val) = 1 := by
  rw [← count_homs ℚ q.val q.property]
  let f : 𝓞 ℚ →+* ZMod q.val :=
    (Int.castRingHom (ZMod q.val)).comp Rat.ringOfIntegersEquiv.toRingHom
  letI : Unique (𝓞 ℚ →+* ZMod q.val) :=
    { default := f
      uniq := fun g => by
        ext x
        obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
        simp [f] }
  exact Nat.card_unique

private theorem ideal_count_le (L : Type*) [Field L] [NumberField L] (q : Nat.Primes) :
    Nat.card (Fibr L q.val) ≤ Module.finrank ℚ L := by
  let A := {I : Ideal (𝓞 L) // I ∈ (univ : Set (Ideal (𝓞 L))) ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,
    (project I.val I.property.2.1 I.property.2.2).1⟩
  let j (I : Fibr L q.val) : (g ⁻¹' {q} : Set A) := by
    have hP : I.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by rw [I.property]; exact q.property)
    have hn : I.val ≠ ⊥ := fun h => q.property.ne_zero
      (by rw [← I.property, h, Ideal.absNorm_bot])
    letI : I.val.IsPrime := hP
    letI : I.val.LiesOver (I.val.under ℤ) := Ideal.over_under I.val
    refine ⟨⟨I.val, mem_univ _, hP, hn⟩, ?_⟩
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    change (I.val.under ℤ).absNorm = q.val
    have h := project I.val hP hn
    apply (Nat.prime_dvd_prime_iff_eq h.1 q.property).mp
    have he : (I.val.under ℤ).absNorm ^ I.val.inertiaDeg ℤ = q.val := h.2.trans I.property
    exact (dvd_pow_self _ (by have := Ideal.inertiaDeg_pos I.val ℤ; omega)).trans
      (dvd_of_eq he)
  have bound := fiber_bound (K := L) univ q
  haveI : Finite (g ⁻¹' {q} : Set A) := bound.1
  exact (Nat.card_le_card_of_injective j
    (fun x y h => by
      apply Subtype.ext
      have e := congrArg (fun a : (g ⁻¹' {q} : Set A) => a.val.val) h
      change x.val = y.val at e
      exact e)).trans bound.2

private theorem count_ge_two (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    {f g : 𝓞 K →+* 𝓞 L} (hfg : f ≠ g) :
    ∃ B : ℕ, ∀ q : Nat.Primes, B < q.val →
      0 < Nat.card (Fibr L q.val) → 2 ≤ Nat.card (Fibr K q.val) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! he
    exact hfg (RingHom.ext he)
  let I : Ideal (𝓞 L) := Ideal.span {f x - g x}
  have hn : I.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (by simpa [I, sub_eq_zero] using hx)
  refine ⟨I.absNorm, fun q hq hl => ?_⟩
  have hj : 0 < Nat.card (𝓞 L →+* ZMod q.val) := by
    rwa [count_homs L q.val q.property]
  let j := Classical.choice (Nat.card_pos_iff.mp hj).1
  have he : j.comp f ≠ j.comp g := by
    intro he
    have he' := DFunLike.congr_fun he x
    have le : I ≤ RingHom.ker j := by
      rw [show I = Ideal.span {f x - g x} from rfl, Ideal.span_le, Set.singleton_subset_iff]
      change j (f x - g x) = 0
      simp [show j (f x) = j (g x) from he']
    have h := le I.absNorm_mem
    change j (I.absNorm : 𝓞 L) = 0 at h
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).not_gt hq
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  haveI : Finite (𝓞 K →+* ZMod q.val) := by
    let b := Module.Free.chooseBasis ℤ (𝓞 K)
    let t (φ : 𝓞 K →+* ZMod q.val) := fun i => φ (b i)
    apply Finite.of_injective t
    intro u v h
    have hlin : u.toIntAlgHom.toLinearMap = v.toIntAlgHom.toLinearMap :=
      b.ext (fun i => congrFun h i)
    ext y
    exact LinearMap.congr_fun hlin y
  letI := Fintype.ofFinite (𝓞 K →+* ZMod q.val)
  rw [← count_homs K q.val q.property, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨_, _, he⟩

private theorem nonsummable_bad (K : Type*) [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) :
    ¬ Summable (fun q : Nat.Primes => if badPrime K q then (q.val : ℝ)⁻¹ else 0) := by
  classical
  intro hBad
  obtain ⟨L, hLField, hLNumberField, f, g, hfg⟩ := two_integer_maps K hK
  obtain ⟨B, hB⟩ := count_ge_two K L hfg
  let bad (q : Nat.Primes) := if badPrime K q then (q.val : ℝ)⁻¹ else 0
  let d : ℝ := Module.finrank ℚ L
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  have compare (s : ℝ) (hs : 1 < s) :
      Chebotarev.primeIdealZetaSum (Targets ℚ 0) s + Chebotarev.primeIdealZetaSum (Targets L B) s / d ≤
        Chebotarev.primeIdealZetaSum (Targets K 0) s + ∑' q : Nat.Primes, bad q := by
    obtain ⟨sr, er⟩ := ideal_count_summable ℚ 0 hs
    obtain ⟨sl, el⟩ := ideal_count_summable L B hs
    obtain ⟨sk, ek⟩ := ideal_count_summable K 0 hs
    rw [← er, ← el, ← ek, ← tsum_div_const, ← sr.tsum_add (sl.div_const d), ← sk.tsum_add hBad]
    refine (sr.add (sl.div_const d)).tsum_le_tsum (fun q => ?_) (sk.add hBad)
    simp only [if_pos q.property.pos, rational_ideal_count, Nat.cast_one, one_mul]
    have hw : 0 ≤ weight s q := by dsimp [weight]; positivity
    by_cases hl : B < q.val ∧ 0 < Nat.card (Fibr L q.val)
    · rw [if_pos hl.1]
      have hl' : (Nat.card (Fibr L q.val) : ℝ) ≤ d := by
        dsimp [d]
        exact_mod_cast ideal_count_le L q
      have hk' : (2 : ℝ) ≤ Nat.card (Fibr K q.val) := by exact_mod_cast hB q hl.1 hl.2
      have haux : (Nat.card (Fibr L q.val) : ℝ) * weight s q / d ≤ weight s q := by
        rw [div_le_iff₀ hd]
        nlinarith only [mul_le_mul_of_nonneg_right hl' hw]
      have hbn : 0 ≤ bad q := by dsimp [bad]; split_ifs <;> positivity
      linarith [mul_le_mul_of_nonneg_right hk' hw]
    · have hz : (if B < q.val then
          (Nat.card (Fibr L q.val) : ℝ) * weight s q else 0) = 0 := by
        split_ifs with hb
        · rw [show Nat.card (Fibr L q.val) = 0 by omega, Nat.cast_zero, zero_mul]
        · rfl
      rw [hz, zero_div, add_zero]
      by_cases hb : badPrime K q
      · have hle : weight s q ≤ (q.val : ℝ)⁻¹ := by
          rw [weight, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast q.property.one_le) (by linarith)
        exact hle.trans (by
          rw [if_pos hb]
          exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hw))
      · haveI : Nonempty (Fibr K q.val) := not_isEmpty_iff.mp hb
        letI : Fintype (Fibr K q.val) :=
          (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) q.val).fintype
        have hp : (1 : ℝ) ≤ Nat.card (Fibr K q.val) := by
          exact_mod_cast (Nat.card_pos : 0 < Nat.card (Fibr K q.val))
        rw [if_neg hb, add_zero]
        simpa using mul_le_mul_of_nonneg_right hp hw
  obtain ⟨cQ, hQ⟩ := log_minus_bounded_le_primeIdealZetaSum ℚ
  obtain ⟨tQ, htQ⟩ := high_tail ℚ 0
  obtain ⟨cL, hL⟩ := log_minus_bounded_le_primeIdealZetaSum L
  obtain ⟨tL, htL⟩ := high_tail L B
  obtain ⟨cK, hK'⟩ := primeIdealZetaSum_le_log_plus_bounded K
  have hpos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin
  obtain ⟨s, hs, hr, hl, hk, hb⟩ := (hpos.and
    (hQ.and (hL.and (hK'.and
      (tendsto_log_one_div_sub_one_atTop.eventually_gt_atTop
        (cL + tL + d * (cQ + tQ + cK + ∑' q : Nat.Primes, bad q))))))).exists
  have hs' : 1 < s := hs
  have eQ := primeIdealZetaSum_union_of_disjoint (S := Targets ℚ 0) (T := (Targets ℚ 0)ᶜ)
    disjoint_compl_right hs'
  have eL := primeIdealZetaSum_union_of_disjoint (S := Targets L B) (T := (Targets L B)ᶜ)
    disjoint_compl_right hs'
  rw [union_compl_self] at eQ eL
  have upperK : Chebotarev.primeIdealZetaSum (Targets K 0) s ≤ Chebotarev.primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
    have eK := primeIdealZetaSum_union_of_disjoint (S := Targets K 0) (T := (Targets K 0)ᶜ)
      disjoint_compl_right hs'
    rw [union_compl_self] at eK
    rw [eK]
    exact le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity)
  have hc := compare s hs'
  have hbound : Chebotarev.primeIdealZetaSum (Targets L B) s / d ≤
      cQ + tQ + cK + ∑' q : Nat.Primes, bad q := by
    linarith [htQ s hs']
  rw [div_le_iff₀ hd] at hbound
  linarith only [hbound, hb, hl, eL, htL s hs']

end ShiftedNorm
end
noncomputable section
open Filter Finset
open scoped Classical NumberField Topology

namespace ShiftedNorm

private def localResidues (q : ℕ) : Finset ℕ :=
  (range (q ^ 2)).filter fun a => a % q ≠ 0 ∧ (a % q = 1 → a = 1)

private theorem local_card (q : Nat.Primes) :
    (localResidues q.val).card = (q.val - 1) ^ 2 := by
  let p := q.val
  have hp : p.Prime := q.property
  have hp1 : 1 < p := hp.one_lt
  let U := (range (p ^ 2)).filter fun a => (p ^ 2).Coprime a
  let E := (range (p - 1)).image fun i => 1 + p * (i + 1)
  have unit (a : ℕ) : (p ^ 2).Coprime a ↔ a % p ≠ 0 := by
    rw [show a % p ≠ 0 ↔ ¬ p ∣ a from not_congr Nat.dvd_iff_mod_eq_zero.symm,
      ← hp.coprime_iff_not_dvd]
    exact ⟨fun h => h.coprime_dvd_left (dvd_pow_self p (by decide)),
      fun h => h.pow_left 2⟩
  have hE (a : ℕ) : a ∈ E ↔ a < p ^ 2 ∧ a % p = 1 ∧ a ≠ 1 := by
    simp only [E, mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, by simp [Nat.add_mod, Nat.mod_eq_of_lt hp1], ?_⟩
      · rw [pow_two]
        have := Nat.mul_le_mul_left p (show i + 1 ≤ p - 1 by omega)
        have id : p * (p - 1) + p = p * p := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        omega
      · have := Nat.mul_pos hp.pos (show 0 < i + 1 by omega)
        omega
    · rintro ⟨ha, hm, hne⟩
      have hd : 1 + p * (a / p) = a := hm ▸ Nat.mod_add_div a p
      have hpos : 0 < a / p := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, mul_zero, add_zero] at hd
        exact hne hd.symm
      have hl : a / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using ha)
      refine ⟨a / p - 1, by omega, ?_⟩
      simpa [Nat.sub_add_cancel (show 1 ≤ a / p by omega)] using hd
  have hsub : E ⊆ U := by
    intro a ha
    obtain ⟨hpa, hm, _⟩ := (hE a).mp ha
    exact mem_filter.mpr ⟨mem_range.mpr hpa, (unit a).mpr (by omega)⟩
  have heq : localResidues p = U \ E := by
    ext a
    simp only [localResidues, U, mem_filter, mem_range, unit, Finset.mem_sdiff, hE]
    tauto
  have hcardE : E.card = p - 1 := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      have he := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hij)
      omega), card_range]
  change (localResidues p).card = _
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcardE, ← Nat.totient_eq_card_coprime,
      Nat.totient_prime_pow hp (by decide : 0 < 2)]
  simp only [show 2 - 1 = 1 by decide, pow_one]
  have hbase : (p - 1) + 1 = p := Nat.sub_add_cancel hp.one_le
  have hidentity : p * (p - 1) = (p - 1) ^ 2 + (p - 1) := by nth_rw 1 [← hbase]; ring
  change p * (p - 1) - (p - 1) = (p - 1) ^ 2
  omega

private abbrev period (S : Finset Nat.Primes) : ℕ := ∏ q ∈ S, q.val ^ 2

private def residues (S : Finset Nat.Primes) : Finset ℕ :=
  (range (period S)).filter fun a => ∀ q ∈ S, a % q.val ^ 2 ∈ localResidues q.val

private theorem period_pos (S : Finset Nat.Primes) :
    0 < period S :=
  Finset.prod_pos (fun p _ => pow_pos p.property.pos _)

private theorem coprime_period {p : Nat.Primes} {S : Finset Nat.Primes} (hp : p ∉ S) :
    (p.val ^ 2).Coprime (period S) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes _ _ p.property q.property
    (fun he => hp (Subtype.ext he ▸ hq))

private theorem modEq_period (S : Finset Nat.Primes) {a b : ℕ}
    (h : ∀ p ∈ S, a ≡ b [MOD p.val ^ 2]) : a ≡ b [MOD period S] := by
  induction S using Finset.induction_on with
  | empty => simp [period, Nat.ModEq, Nat.mod_one]
  | @insert p S hp ih =>
    rw [period, prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_period hp)).mp
      ⟨h p (mem_insert_self ..), ih (fun q hq => h q (mem_insert_of_mem hq))⟩

private theorem residues_card_le (S : Finset Nat.Primes) :
    (residues S).card ≤ ∏ q ∈ S, (q.val - 1) ^ 2 := by
  let f (a : residues S) (q : S) : localResidues q.val.val :=
    ⟨a.val % q.val.val ^ 2, (mem_filter.mp a.property).2 q.val q.property⟩
  have inj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply (modEq_period S (a := a.val) (b := b.val) (fun q hq => ?_)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp a.property).1)
      (mem_range.mp (mem_filter.mp b.property).1)
    exact congrArg Subtype.val (congrFun he (⟨q, hq⟩ : S))
  have hc := Fintype.card_le_of_injective f inj
  rw [← Finset.prod_coe_sort (s := S) (f := fun q => (q.val - 1) ^ 2)]
  simpa only [Fintype.card_coe, Fintype.card_pi, local_card] using hc

private theorem period_totient (S : Finset Nat.Primes) :
    (period S).totient = ∏ q ∈ S, q.val * (q.val - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert p S hp ih =>
    rw [show period (insert p S) = p.val ^ 2 * period S from prod_insert hp,
      Nat.totient_mul (coprime_period hp), ih, prod_insert hp,
      Nat.totient_prime_pow p.property (by decide : 0 < 2)]
    simp

private theorem residue_ratio (S : Finset Nat.Primes) :
    ((residues S).card : ℝ) / (period S).totient ≤
      (1 + ∑ q ∈ S, (q.val : ℝ)⁻¹)⁻¹ := by
  have hφ : (0 : ℝ) < (period S).totient := by
    exact_mod_cast Nat.totient_pos.mpr (period_pos S)
  calc
    ((residues S).card : ℝ) / (period S).totient
      ≤ (↑(∏ q ∈ S, (q.val - 1) ^ 2 : ℕ) : ℝ) / (period S).totient :=
        div_le_div_of_nonneg_right (by exact_mod_cast residues_card_le S) hφ.le
    _ = ∏ q ∈ S, (1 - (q.val : ℝ)⁻¹) := by
      rw [period_totient, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro q _
      have hq : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
      simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub q.property.one_le, Nat.cast_one]
      field_simp
      <;> ring
    _ ≤ ∏ q ∈ S, (1 + (q.val : ℝ)⁻¹)⁻¹ := by
      have hq (q : Nat.Primes) : (1 : ℝ) ≤ q.val := by exact_mod_cast q.property.one_le
      have hle (q : Nat.Primes) : (q.val : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (hq q)
      refine Finset.prod_le_prod (fun q _ => sub_nonneg.mpr (hle q)) (fun q _ => ?_)
      have hnon : 0 ≤ (q.val : ℝ)⁻¹ := by positivity
      rw [show (1 + (q.val : ℝ)⁻¹)⁻¹ = 1 / (1 + (q.val : ℝ)⁻¹) from (one_div _).symm,
        le_div_iff₀ (by linarith : 0 < 1 + (q.val : ℝ)⁻¹)]
      nlinarith [sq_nonneg ((q.val : ℝ)⁻¹)]
    _ = (∏ q ∈ S, (1 + (q.val : ℝ)⁻¹))⁻¹ := by rw [Finset.prod_inv_distrib]
    _ ≤ (1 + ∑ q ∈ S, (q.val : ℝ)⁻¹)⁻¹ := by
      apply inv_anti₀ (by positivity)
      clear hφ
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hp ih =>
        rw [sum_insert hp, prod_insert hp]
        have hn : 0 ≤ ∑ q ∈ S, (q.val : ℝ)⁻¹ := by positivity
        have hm : 0 ≤ (p.val : ℝ)⁻¹ := by positivity
        have hi := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + (p.val : ℝ)⁻¹ by positivity)
        nlinarith [mul_nonneg hn hm]

private theorem good_residue {p : ℕ} (hp : p.Prime) {q : Nat.Primes}
    (hne : p ≠ q.val) (h : q.val ∣ p - 1 → q.val ^ 2 ∣ p - 1) :
    p % q.val ^ 2 ∈ localResidues q.val := by
  have hpos := pow_pos q.property.pos 2
  have hp1 := hp.one_le
  have modmod := Nat.mod_mod_of_dvd p (dvd_pow_self q.val (by decide : 2 ≠ 0))
  have hq1 := q.property.one_lt
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hpos), ?_, ?_⟩
  · rw [modmod]
    exact fun hn => hne ((Nat.prime_dvd_prime_iff_eq q.property hp).mp
      (Nat.dvd_of_mod_eq_zero hn)).symm
  · intro he
    rw [modmod] at he
    have hmod : (1 : ℕ) ≡ p [MOD q.val] := by
      change 1 % q.val = p % q.val
      rwa [Nat.mod_eq_of_lt hq1, eq_comm]
    have hdiv := h ((Nat.modEq_iff_dvd' hp1).mp hmod)
    have he2 := (Nat.modEq_iff_dvd' hp1).mpr hdiv
    change 1 % q.val ^ 2 = p % q.val ^ 2 at he2
    rw [Nat.mod_eq_of_lt (by nlinarith : 1 < q.val ^ 2)] at he2
    exact he2.symm

private theorem residue_cover {p : ℕ} (hp : p.Prime) (S : Finset Nat.Primes)
    (hne : ∀ q ∈ S, p ≠ q.val)
    (h : ∀ q ∈ S, q.val ∣ p - 1 → q.val ^ 2 ∣ p - 1) :
    p % period S ∈ residues S := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (period_pos S)), ?_⟩
  intro q hq
  rw [Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val ^ 2) hq)]
  exact good_residue hp (hne q hq) (h q hq)

private theorem finite_sieve (S : Finset Nat.Primes) (X : ℕ)
    (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime ∧ p ≤ X)
    (hv : ∀ p ∈ s, ∀ q ∈ S, q.val ∣ p - 1 → q.val ^ 2 ∣ p - 1)
    (hx : period S < X) :
    (s.card : ℝ) ≤ S.card + (residues S).card *
      (170 * (X : ℝ) / ((period S).totient * Real.log ((X : ℝ) / period S))) := by
  let primes (a : ℕ) :=
    (range (X + 1)).filter fun p => p.Prime ∧ p % period S = a % period S
  have hcover : s ⊆ (S.image Subtype.val) ∪ (residues S).biUnion primes := by
    intro p hp'
    obtain ⟨hprime, hle⟩ := hp p hp'
    by_cases h : p ∈ S.image Subtype.val
    · exact mem_union_left _ h
    · apply mem_union_right
      have hne (q : Nat.Primes) (hq : q ∈ S) : p ≠ q.val :=
        fun he => h (mem_image.mpr ⟨q, hq, he.symm⟩)
      refine mem_biUnion.mpr ⟨p % period S, residue_cover hprime S hne (hv p hp'), ?_⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        hprime, (Nat.mod_mod _ _).symm⟩
  have hc : s.card ≤ S.card + ∑ a ∈ residues S, (primes a).card := calc
    s.card ≤ ((S.image Subtype.val) ∪ (residues S).biUnion primes).card :=
      card_le_card hcover
    _ ≤ (S.image Subtype.val).card + ((residues S).biUnion primes).card := card_union_le ..
    _ ≤ _ := add_le_add card_image_le card_biUnion_le
  calc
    (s.card : ℝ) ≤ (S.card : ℝ) + ∑ a ∈ residues S, ((primes a).card : ℝ) := by
      exact_mod_cast hc
    _ ≤ _ := by
      gcongr
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a _ =>
        HilbertDB.BrunTitchmarsh.brun_titchmarsh_AP X (period S) a (period_pos S) hx

end ShiftedNorm
end
open Filter NumberField
open scoped Classical NumberField Topology

namespace ShiftedNorm

private theorem choose_primes (K : Type*) [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) (C : ℝ) :
    ∃ S : Finset Nat.Primes, (∀ q ∈ S, badPrime K q) ∧ C < ∑ q ∈ S, (q.val : ℝ)⁻¹ := by
  have key : ∃ T : Finset Nat.Primes,
      C < ∑ q ∈ T, if badPrime K q then (q.val : ℝ)⁻¹ else 0 := by
    by_contra! h
    exact nonsummable_bad K hK (summable_of_sum_le (fun q => by split_ifs <;> positivity) h)
  obtain ⟨T, hT⟩ := key
  refine ⟨T.filter (badPrime K), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
  simpa only [Finset.sum_filter] using hT

private theorem shiftedNorm_tendsto (K : Type*) [Field K] [NumberField K]
    (hK : 1 < Module.finrank ℚ K) :
    Tendsto (fun X : ℕ =>
      (OMA.S_mo_115253.shiftedNormPrimeCount K X : ℝ) /
        ((X : ℝ) / Real.log (X : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS, hlarge⟩ := choose_primes K hK (680 / ε)
  let P := period S
  let R := (residues S).card
  have hP : 0 < P := period_pos S
  have hφ : (0 : ℝ) < Nat.totient P := by exact_mod_cast Nat.totient_pos.mpr hP
  have hρ : (340 : ℝ) * ((R : ℝ) / P.totient) < ε / 2 := by
    have ht : 0 ≤ ∑ q ∈ S, (q.val : ℝ)⁻¹ := by positivity
    have hb : (0 : ℝ) < 1 + ∑ q ∈ S, (q.val : ℝ)⁻¹ := by positivity
    have hm := mul_le_mul_of_nonneg_left (residue_ratio S) (by norm_num : (0 : ℝ) ≤ 340)
    refine hm.trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_iff₀ hb]
    have hh : 680 < (∑ q ∈ S, (q.val : ℝ)⁻¹) * ε := (div_lt_iff₀ hε).mp hlarge
    nlinarith only [hh, hε]
  have hlog : Tendsto (fun X : ℕ => (S.card : ℝ) * (Real.log (X : ℝ) / X)) atTop (𝓝 0) := by
    have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (S.card : ℝ)
    simpa [Function.comp_def] using h
  have hsmall : ∀ᶠ X : ℕ in atTop, (S.card : ℝ) * (Real.log (X : ℝ) / X) < ε / 2 :=
    hlog.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall, eventually_gt_atTop (max 1 (max P (P ^ 2)))] with X hsmall hX
  have hX1 : 1 < X := lt_of_le_of_lt (le_max_left ..) hX
  have hPX : P < X := lt_of_le_of_lt ((le_max_left P (P ^ 2)).trans (le_max_right ..)) hX
  have hP2X : P ^ 2 ≤ X := (lt_of_le_of_lt
    ((le_max_right P (P ^ 2)).trans (le_max_right ..)) hX).le
  let D := (X : ℝ) / Real.log X
  have hxr : (1 : ℝ) < X := by exact_mod_cast hX1
  have hpr : (0 : ℝ) < P := by exact_mod_cast hP
  have hxl : 0 < Real.log (X : ℝ) := Real.log_pos hxr
  have hD : 0 < D := by dsimp [D]; positivity
  have hpp : (P : ℝ) ^ 2 ≤ X := by exact_mod_cast hP2X
  have hlogP2 := Real.log_le_log (pow_pos hpr 2) hpp
  rw [Real.log_pow] at hlogP2
  norm_num at hlogP2
  have hden : Real.log (X : ℝ) / 2 ≤ Real.log ((X : ℝ) / P) := by
    rw [Real.log_div (by positivity) hpr.ne']
    linarith
  let s : Finset ℕ := (Finset.range (X + 1)).filter fun p =>
    p.Prime ∧ ∃ x : 𝓞 K, Algebra.norm ℤ x = Int.ofNat p - 1
  have hp (p : ℕ) (hp' : p ∈ s) : p.Prime ∧ p ≤ X := by
    obtain ⟨hr, hh, _⟩ := Finset.mem_filter.mp hp'
    exact ⟨hh, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩
  have hv (p : ℕ) (hp' : p ∈ s) (q : Nat.Primes) (hq : q ∈ S) :
      q.val ∣ p - 1 → q.val ^ 2 ∣ p - 1 := by
    have hp2 := (hp p hp').1.two_le
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hp').2.2
    change Algebra.norm ℤ x = (p : ℤ) - 1 at hx
    have hx' : Algebra.norm ℤ x = ((p - 1 : ℕ) : ℤ) := by
      simpa only [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] using hx
    exact norm_no_simple_factor K q (hS q hq) (by omega) x hx'
  have hcount := finite_sieve S X s hp hv hPX
  have hAP :
      170 * (X : ℝ) / (P.totient * Real.log ((X : ℝ) / P)) ≤
        340 * D / P.totient := by
    calc
      _ ≤ 170 * (X : ℝ) / (P.totient * (Real.log (X : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hden hφ.le)
      _ = _ := by
        dsimp [D]
        field_simp
        <;> ring
  have hnormalized : (s.card : ℝ) / D ≤
      (S.card : ℝ) * (Real.log (X : ℝ) / X) + 340 * ((R : ℝ) / P.totient) := by
    have hsum : (s.card : ℝ) ≤ (S.card : ℝ) + (R : ℝ) * (340 * D / P.totient) :=
      hcount.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAP (by positivity : 0 ≤ (R : ℝ))))
    calc
      _ ≤ ((S.card : ℝ) + (R : ℝ) * (340 * D / P.totient)) / D :=
        div_le_div_of_nonneg_right hsum hD.le
      _ = _ := by
        dsimp [D]
        field_simp
        <;> ring
  change dist ((s.card : ℝ) / D) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) hD.le)]
  exact hnormalized.trans_lt (by linarith)

end ShiftedNorm

theorem OMA.solution : type_of% @OMA.S_mo_115253.main := by
  intro K _ _ hK
  exact ShiftedNorm.shiftedNorm_tendsto K hK
