import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3_H1_R1

-- Credit: @rautej1
/-!
# Exact primitive Dirichlet Euler factors of cyclotomic subfields

The proof at a divisor p of the ambient level n identifies the inertia field as
the intersection with the prime-to-p cyclotomic field. This comparison preserves
both the number of primes and the residue degree. The character product descends
to the same field because the primitive characters with p dividing their
conductors vanish at p. The remaining factors follow from the unramified
calculation in the earlier ERH proof.

The ERH portion below is from the registered proof
ERH.extended_riemann_hypothesis.R2.H3.R1.H1, credited to @deepqntm,
at https://github.com/lefttosolve2/open-math-agents/blob/d44e41b3fd4fc90b108c65a46aa7e090b1905fa2/proofs/ERH.extended_riemann_hypothesis.R2.H3.R1.H1.lean .
The original acknowledgments and Apache-2.0 notice are retained. Earlier
Sawin research by @snekkers identified the parity and primitive-character
issue, the comparison at primes dividing the common level, and the good-prime
ERH input (team note 987546). The residue-field descent, its combination with
the character comparison, and the resulting full primitive product were
formalized here.
-/

/-
# Zeros of Dedekind continuations in cyclotomic subfields

Credit: @deepqntm.

A rational cyclotomic embedding identifies the field with an intermediate field.
Away from the primes dividing the cyclotomic level, its local Euler polynomial is
the product over the characters trivial on the fixing subgroup. The exceptional
Euler factors and the change-of-level factors are nonzero in the positive half-plane.
The identity theorem therefore transfers each zero away from the pole to the
L-function of a primitive character.

The prime-ideal Euler product and the finite root-product identity are adapted from
the sources credited below. The quotient-character, splitting and subfield-factorization
arguments are taken from the ERH arithmetic follow-up. The Apache-2.0 license for
the adapted third-party material is reproduced at the end of the file.
-/

/- Prime-ideal Euler product, adapted from the merged proof of
`Erdos436.erdos_436.variants.ge_four.R1.H2` in this repository. The original authors
credit Chris Birkbeck, Riccardo Brasca and the contributors to chebotarev-density
(commit a00054a0e6bbc394b0e81de750db0cd2efc8bd88) and flt-regular-bernoulli,
under Apache-2.0. We retain the convergence statement before passing to the product. -/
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
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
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
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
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

theorem weighted_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      (∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) := by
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

theorem dedekindZeta_hasProd_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : {I : Ideal (𝓞 L) // I.IsPrime ∧ I ≠ ⊥} ↦
      (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
  simpa only [one_mul, (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq] using
    weighted_eulerProduct_hasProd L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)

end NumberFieldEulerProduct
end Chebotarev
end

namespace OMA.AbelianERH

open Complex Filter Set NumberField
open scoped Topology NumberField

/-- The extra Euler factors of an induced character have no zeros on the open right half-plane. -/
theorem changeLevelFactor_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    change ‖((p : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [norm_cpow_eq_rpow_re_of_pos hp']
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa)
  have hlt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one p)).trans_lt hpow
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact hlt.false

theorem lFunction_zero_iff_primitive_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hpos : 0 < s.re) (hs : s ≠ 1) :
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs)
  rw [χ.changeLevel_primitiveCharacter] at h
  rw [h, mul_eq_zero]
  exact or_iff_left (Finset.prod_ne_zero_iff.mpr fun p hp =>
    changeLevelFactor_ne_zero χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) hpos)

/-- Agreement on the half-plane of convergence determines both functions off the pole. -/
theorem eqOffOne_of_halfPlane {Z W : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ)) (hW : DifferentiableOn ℂ W ({1}ᶜ : Set ℂ))
    (heq : ∀ s : ℂ, 1 < s.re → Z s = W s) : EqOn Z W ({1}ᶜ : Set ℂ) := by
  apply (hZ.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (hW.analyticOnNhd isOpen_compl_singleton)
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
    (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num)
  have hneigh : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact hneigh.mono heq

end OMA.AbelianERH

/- The Euler product over rational primes, with one finite factor for the prime ideals above each. -/

namespace OMA.AbelianERH

open NumberField
open scoped NumberField

noncomputable abbrev primeIdealsAbove (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p.val : ℤ)}) (𝓞 K)

private theorem above_spec {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    {P : Ideal (𝓞 K)} : P ∈ primeIdealsAbove K p ↔
      P.IsPrime ∧ P.LiesOver (Ideal.span {(p.val : ℤ)}) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  exact IsDedekindDomain.mem_primesOverFinset_iff (by simp [p.property.ne_zero]) _

private def fromAbove (K : Type*) [Field K] [NumberField K]
    (x : Σ p : Nat.Primes, primeIdealsAbove K p) :
    {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} := by
  refine ⟨x.2.val, ?_⟩
  obtain ⟨hP, hLie⟩ := (above_spec x.1).mp x.2.property
  exact ⟨hP, Ideal.ne_bot_of_liesOver_of_ne_bot
    (p := Ideal.span {(x.1.val : ℤ)}) (by simp [x.1.property.ne_zero]) x.2.val⟩

private theorem under_absNorm {K : Type*} [Field K] [NumberField K] (p : Nat.Primes)
    (P : primeIdealsAbove K p) : (P.val.under ℤ).absNorm = p.val := by
  have := ((above_spec p).mp P.property).2
  rw [← P.val.over_def (Ideal.span {(p.val : ℤ)})]
  simp

private noncomputable def primesAboveEquiv (K : Type*) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, primeIdealsAbove K p) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
  Equiv.ofBijective (fromAbove K) <| by
    constructor
    · rintro ⟨p, P⟩ ⟨q, Q⟩ h
      have hPQ : P.val = Q.val := congrArg Subtype.val h
      have hpq : p = q := Subtype.ext <| (under_absNorm p P).symm.trans <|
        (congrArg (fun I : Ideal (𝓞 K) => (I.under ℤ).absNorm) hPQ).trans (under_absNorm q Q)
      subst q
      exact congrArg (Sigma.mk p) (Subtype.ext hPQ)
    · rintro ⟨P, hP, hne⟩
      let : P.IsPrime := hP
      let : NeZero P := ⟨hne⟩
      let p : Nat.Primes := ⟨(P.under ℤ).absNorm, Nat.absNorm_under_prime P⟩
      exact ⟨⟨p, ⟨P, (above_spec p).mpr ⟨hP, Int.liesOver_span_absNorm P⟩⟩⟩, rfl⟩

noncomputable def localPolynomial (K : Type*) [Field K] [NumberField K] (p : Nat.Primes)
    (s : ℂ) : ℂ := ∏ P ∈ primeIdealsAbove K p, (1 - (P.absNorm : ℂ) ^ (-s))

private theorem one_lt_ideal_norm {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    {P : Ideal (𝓞 K)} (hP : P ∈ primeIdealsAbove K p) : 1 < P.absNorm := by
  obtain ⟨hprime, hlies⟩ := (above_spec p).mp hP
  have hne := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p.val : ℤ)})
    (by simp [p.property.ne_zero]) P
  have hz := mt Ideal.absNorm_eq_zero_iff.mp hne
  have ho := mt Ideal.absNorm_eq_one_iff.mp hprime.ne_top
  omega

theorem localPolynomial_differentiable (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    Differentiable ℂ (localPolynomial K p) := by
  apply Differentiable.fun_finsetProd
  intro P hP
  have hn : 0 < P.absNorm := lt_trans zero_lt_one (one_lt_ideal_norm hP)
  let : NeZero (P.absNorm : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  fun_prop

theorem localPolynomial_ne_zero (K : Type*) [Field K] [NumberField K] (p : Nat.Primes)
    {s : ℂ} (hs : 0 < s.re) : localPolynomial K p s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro P hP hzero
  have hn : 1 < (P.absNorm : ℝ) := by exact_mod_cast one_lt_ideal_norm hP
  have hn' : ‖(P.absNorm : ℂ) ^ (-s)‖ < 1 := by
    change ‖((P.absNorm : ℝ) : ℂ) ^ (-s)‖ < 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hn (by simpa)
  rw [← sub_eq_zero.mp hzero, norm_one] at hn'
  exact hn'.false

theorem dedekindZeta_hasProd_rationalPrimes (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (localPolynomial K p s)⁻¹) (dedekindZeta K s) := by
  classical
  have h := (primesAboveEquiv K).hasProd_iff.mpr
    (Chebotarev.dedekindZeta_hasProd_primeIdeal K hs)
  refine h.sigma fun p => ?_
  change HasProd (fun P : primeIdealsAbove K p => (1 - (P.val.absNorm : ℂ) ^ (-s))⁻¹) _
  rw [localPolynomial, ← Finset.prod_inv_distrib, ← Finset.prod_attach,
    ← Finset.prod_coe_sort_eq_attach]
  exact hasProd_fintype _

/-- When all primes above a rational prime have degree `f`, their common norm is `p ^ f`. -/
theorem localPolynomial_of_uniform_inertia {K : Type*} [Field K] [NumberField K]
    (p : Nat.Primes) {f : ℕ}
    (hf : ∀ (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p.val : ℤ)})],
      P.inertiaDeg ℤ = f) (s : ℂ) :
    localPolynomial K p s = (1 - ((p.val : ℂ) ^ (-s)) ^ f) ^ (primeIdealsAbove K p).card := by
  classical
  unfold localPolynomial
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro P hP
  obtain ⟨hprime, hlies⟩ := (above_spec p).mp hP
  rw [← Ideal.pow_inertiaDeg p.val P, hf P, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem card_primeIdealsAbove (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    (primeIdealsAbove K p).card = (Ideal.primesOver (Ideal.span {(p.val : ℤ)}) (𝓞 K)).ncard := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let := Int.ideal_span_isMaximal_of_prime p.val
  rw [← IsDedekindDomain.coe_primesOverFinset (p := Ideal.span {(p.val : ℤ)})
    (by simp [p.property.ne_zero]) (𝓞 K), Set.ncard_coe_finset]

noncomputable def excludedPrimes (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

noncomputable def ramifiedFactors (n : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ p ∈ excludedPrimes n, localPolynomial K p s

theorem ramifiedFactors_ne_zero (n : ℕ) (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 0 < s.re) : ramifiedFactors n K s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => localPolynomial_ne_zero K p hs

theorem ramifiedFactors_differentiable (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (ramifiedFactors n K) :=
  Differentiable.fun_finsetProd fun p _ => localPolynomial_differentiable K p

end OMA.AbelianERH

/- Grouping the Euler factors of all Dirichlet characters according to their values
at one unit. The finite root-product identity is from the merged RegularPrimes
R3.H2.R1.H1 proof, adapted there from Riccardo Brasca et al., KummerCriterion, Apache-2.0. -/

/- The merged RegularPrimes proof credits Hanan Beer (@hananzlt) for its integration.
Its source history credits Riccardo Brasca and the KummerCriterion contributors,
the flt-regular contributors, Ruben Van de Velde, Chris Birkbeck, Andrew Yang and
Kim Morrison. The finite root-product proof below is adapted from KummerCriterion.
KummerCriterion revision: 470de714f3de5a1ec8c0f6209502c1c5272c2c43.
flt-regular revision credited in the merged proof: bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b. -/

namespace OMA.AbelianERH

lemma prod_nthRootsFinset_one_sub_mul (d : ℕ) (hd : 0 < d) (T : ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), (1 - ζ * T) = 1 - T ^ d := by
  by_cases hT : T = 0
  · subst hT
    simp [zero_pow hd.ne']
  · have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
      Complex.isPrimitiveRoot_exp d hd.ne'
    have hcard : (Polynomial.nthRootsFinset d (1 : ℂ)).card = d := hζ.card_nthRootsFinset
    have hpoly : Polynomial.X ^ d - 1 = ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ),
        (Polynomial.X - Polynomial.C ζ) := Polynomial.X_pow_sub_one_eq_prod hd hζ
    have heval := congrArg (Polynomial.eval T⁻¹) hpoly
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at heval
    have key : ∀ ζ : ℂ, (1 - ζ * T) = T * (T⁻¹ - ζ) := fun ζ => by field_simp
    rw [Finset.prod_congr rfl (fun ζ _ => key ζ), Finset.prod_mul_distrib,
      Finset.prod_const, hcard, ← heval]
    have hTT : T ^ d * T⁻¹ ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hT, one_pow]
    linear_combination hTT

end OMA.AbelianERH

/- Euler polynomials for the characters of a cyclotomic subfield. The relevant order
is the order of the prime's unit class in the quotient by the fixing subgroup. -/

namespace OMA.NormalERH

open OMA.AbelianERH

variable {n : ℕ} [NeZero n]

private noncomputable abbrev dual (H : Subgroup (ZMod n)ˣ) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ H).ofDual

private noncomputable def quotientEval (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) :
    dual H →* rootsOfUnity (orderOf (QuotientGroup.mk' H u)) ℂ where
  toFun χ := ⟨χ.val.toUnitHom u, by
    rw [mem_rootsOfUnity, ← map_pow]
    apply Units.ext
    apply (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.property)
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (u ^ orderOf (QuotientGroup.mk' H u)) = 1
    rw [map_pow, pow_orderOf_eq_one]⟩
  map_one' := Subtype.ext <| Units.ext (MulChar.one_apply u.isUnit)
  map_mul' χ ψ := Subtype.ext <| Units.ext (MulChar.mul_apply χ.val ψ.val u)

private theorem quotientEval_surjective (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) :
    Function.Surjective (quotientEval H u) := by
  classical
  let d := orderOf (QuotientGroup.mk' H u)
  let : NeZero d := ⟨(orderOf_pos (QuotientGroup.mk' H u)).ne'⟩
  let e := quotientEval H u
  apply MonoidHom.range_eq_top.mp
  apply e.range.eq_top_of_card_eq
  apply le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective)
  rw [Complex.card_rootsOfUnity]
  change d ≤ Nat.card e.range
  apply Nat.le_of_dvd Nat.card_pos
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  have he := MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff
    (X := dual H) (m := u ^ Nat.card e.range)
  have hmem := he.mpr fun χ hχ => by
    let c : dual H := ⟨χ, hχ⟩
    have h : (⟨e c, ⟨c, rfl⟩⟩ : e.range) ^ Nat.card e.range = 1 := pow_card_eq_one'
    change χ ((u : ZMod n) ^ Nat.card e.range) = 1
    rw [map_pow]
    exact congrArg (fun z : e.range => (((z.val.val : ℂˣ) : ℂ))) h
  simpa only [dual, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply] using hmem

private theorem root_factor_product (d : ℕ) [NeZero d] [Fintype (rootsOfUnity d ℂ)] (T : ℂ) :
    (∏ z : rootsOfUnity d ℂ, (1 - ((z.val : ℂˣ) : ℂ) * T)) = 1 - T ^ d := by
  classical
  let e : rootsOfUnity d ℂ ≃ ↥(Polynomial.nthRootsFinset d (1 : ℂ)) :=
    (rootsOfUnityEquivNthRoots ℂ d).trans (Equiv.subtypeEquivRight fun _ =>
      Multiset.mem_toFinset.symm)
  calc
    _ = ∏ z : ↥(Polynomial.nthRootsFinset d (1 : ℂ)), (1 - z.val * T) :=
      Fintype.prod_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Finset.prod_coe_sort_eq_attach, Finset.prod_attach _ (fun z : ℂ => 1 - z * T),
        prod_nthRootsFinset_one_sub_mul d (NeZero.pos d)]

open scoped Classical in
/-- Evaluation at a unit visits each root of unity of its quotient order equally often
as the character ranges over the annihilator of the subgroup. -/
theorem quotient_character_product (H : Subgroup (ZMod n)ˣ) (u : (ZMod n)ˣ) (T : ℂ) :
    let d := orderOf (QuotientGroup.mk' H u)
    (∏ χ : (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ H).ofDual,
      (1 - χ.val u * T)) = (1 - T ^ d) ^ (Nat.card ((ZMod n)ˣ ⧸ H) / d) := by
  intro d
  let : NeZero d := ⟨(orderOf_pos (QuotientGroup.mk' H u)).ne'⟩
  let e := quotientEval H u
  let := Fintype.ofFinite (rootsOfUnity d ℂ)
  have hsur := quotientEval_surjective H u
  have hc : Nat.card e.ker = Nat.card ((ZMod n)ˣ ⧸ H) / d := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup e.ker
    rw [MulChar.card_subgroupOrderIsoSubgroupMulChar,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective e hsur).toEquiv,
      Complex.card_rootsOfUnity] at h
    rw [h, Nat.mul_div_cancel_left _ (NeZero.pos d)]
  let a (z : rootsOfUnity d ℂ) := 1 - ((z.val : ℂˣ) : ℂ) * T
  change (∏ χ, a (e χ)) = _
  rw [← Fintype.prod_fiberwise' e a]
  have hf (z : rootsOfUnity d ℂ) : Fintype.card {χ // e χ = z} = Nat.card e.ker := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hsur z)
  simp only [Finset.prod_const, Finset.card_univ, hf, hc]
  rw [Finset.prod_pow, show ∏ z, a z = 1 - T ^ d from root_factor_product _ T]

end OMA.NormalERH

/- For an unramified rational prime of a cyclotomic extension, compute the residue
degree in every intermediate field from the quotient Galois group. -/

namespace OMA.NormalERH

open NumberField Ideal AlgEquiv MulAction
open scoped NumberField Pointwise

section tower

variable {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
variable (F : IntermediateField ℚ M) [IsGalois ℚ F]

omit [IsGalois ℚ M] in
private theorem under_smul_restrict (Q : Ideal (𝓞 M)) (σ : Gal(M/ℚ)) :
    (σ • Q : Ideal (𝓞 M)).under (𝓞 F) = σ.restrictNormal F • Q.under (𝓞 F) := by
  ext x
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under]
  have he : σ⁻¹ • algebraMap (𝓞 F) (𝓞 M) x =
      algebraMap (𝓞 F) (𝓞 M) ((σ.restrictNormal F)⁻¹ • x) := by
    apply Subtype.ext
    change σ⁻¹ (algebraMap F M (x : F)) =
      algebraMap F M ((σ.restrictNormal F)⁻¹ (x : F))
    have hi := map_inv (AlgEquiv.restrictNormalHom F) σ
    change (σ⁻¹).restrictNormal F = (σ.restrictNormal F)⁻¹ at hi
    rw [← hi, AlgEquiv.restrictNormal_commutes]
  rw [he]

/-- In a Galois tower, restriction maps the upper decomposition subgroup onto
the decomposition subgroup of its contracted prime. -/
theorem stabilizer_map_restrict (Q : Ideal (𝓞 M)) [Q.IsPrime] :
    (stabilizer Gal(M/ℚ) Q).map (restrictNormalHom F) =
      stabilizer Gal(F/ℚ) (Q.under (𝓞 F)) := by
  classical
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    change σ ∈ stabilizer Gal(M/ℚ) Q at hσ
    rw [mem_stabilizer_iff] at hσ ⊢
    change σ.restrictNormal F • Q.under (𝓞 F) = _
    rw [← under_smul_restrict F, hσ]
  · intro hτ
    obtain ⟨σ, rfl⟩ := restrictNormalHom_surjective M τ
    rw [mem_stabilizer_iff] at hτ
    change σ.restrictNormal F • Q.under (𝓞 F) = _ at hτ
    let Q' : Ideal (𝓞 M) := σ • Q
    let P := Q.under (𝓞 F)
    let : Q'.IsPrime := inferInstanceAs (σ • Q : Ideal (𝓞 M)).IsPrime
    let : Q'.LiesOver P := ⟨by simp only [Q', under_smul_restrict F, hτ, P]⟩
    obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_isGaloisGroup P Q' Q Gal(M/F)
    refine ⟨ρ.restrictScalars ℚ * σ, ?_, ?_⟩
    · change ρ.restrictScalars ℚ * σ ∈ stabilizer Gal(M/ℚ) Q
      rw [mem_stabilizer_iff, mul_smul]
      exact hρ
    · rw [map_mul, show restrictNormalHom F (ρ.restrictScalars ℚ) = 1 from ?_, one_mul]
      have hker : (restrictNormalHom F).ker = F.fixingSubgroup :=
        @IntermediateField.restrictNormalHom_ker ℚ M _ _ _ F (show Normal ℚ F from inferInstance)
      rw [← MonoidHom.mem_ker, hker]
      exact ((F.fixingSubgroupEquiv).symm ρ).property

end tower

section cyclotomic

open IsCyclotomicExtension.Rat OMA.AbelianERH

variable (n : ℕ) [NeZero n] (M : Type*) [Field M] [NumberField M]
variable [IsCyclotomicExtension {n} ℚ M]

private theorem quotient_unit_order_eq_restriction (F : IntermediateField ℚ M)
    [IsGalois ℚ F] (u : (ZMod n)ˣ) :
    orderOf (QuotientGroup.mk' ((galEquivZMod n M).mapSubgroup F.fixingSubgroup) u) =
      orderOf (restrictNormalHom F ((galEquivZMod n M).symm u)) := by
  rw [orderOf_eq_orderOf_iff]
  intro m
  have hker : (restrictNormalHom F).ker = F.fixingSubgroup :=
    @IntermediateField.restrictNormalHom_ker ℚ M _ _ _ F (show Normal ℚ F from inferInstance)
  have hpow : (restrictNormalHom F ((galEquivZMod n M).symm u)) ^ m = 1 ↔
      ((galEquivZMod n M).symm u) ^ m ∈ F.fixingSubgroup := by
    rw [← map_pow, ← MonoidHom.mem_ker, hker]
  rw [hpow, ← map_pow]
  change ((↑(u ^ m) : (ZMod n)ˣ ⧸ ((galEquivZMod n M).mapSubgroup F.fixingSubgroup)) = 1) ↔ _
  rw [QuotientGroup.eq_one_iff]
  rw [MulEquiv.coe_mapSubgroup, Subgroup.mem_map_equiv, map_pow]

/-- At `p ∤ n`, the residue degree in `F` is the order of `p` modulo the fixing subgroup. -/
theorem inertiaDeg_cyclotomic_subfield (F : IntermediateField ℚ M) [IsGalois ℚ F]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hp : ¬ p ∣ n) :
    P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ =
      orderOf (QuotientGroup.mk' ((galEquivZMod n M).mapSubgroup F.fixingSubgroup)
        (ZMod.unitOfCoprime p ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hp))) := by
  let : IsGalois ℚ M := IsCyclotomicExtension.isGalois {n} ℚ M
  let p₀ := Ideal.span {(p : ℤ)}
  let : p₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p₀
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
  have : Q.LiesOver p₀ := Ideal.LiesOver.trans Q P p₀
  have hP : P.ramificationIdx ℤ = 1 := by
    have hd := Ideal.ramificationIdx_below_dvd (R := ℤ) P Q
    rw [ramificationIdx_eq_of_not_dvd p M Q hp, Nat.dvd_one] at hd
    exact hd
  refine ⟨hP, ?_⟩
  let hcop := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr hp
  let u := ZMod.unitOfCoprime p hcop
  let σ := (galEquivZMod n M).symm u
  have hD : stabilizer Gal(M/ℚ) Q = Subgroup.zpowers σ := by
    apply (galEquivZMod n M).mapSubgroup.injective
    rw [galEquivZMod_stabilizer n M p Q hcop, MulEquiv.mapSubgroup_apply, MonoidHom.map_zpowers]
    change Subgroup.zpowers u = Subgroup.zpowers ((galEquivZMod n M) ((galEquivZMod n M).symm u))
    rw [MulEquiv.apply_symm_apply]
  have hs := stabilizer_map_restrict F Q
  rw [← Q.over_def P, hD, MonoidHom.map_zpowers] at hs
  have hc := congrArg (fun D : Subgroup Gal(F/ℚ) => Nat.card D) hs
  rw [Nat.card_zpowers, Ideal.card_stabilizer_eq p₀ P,
    ramificationIdxIn_eq_ramificationIdx p₀ P Gal(F/ℚ), hP, one_mul,
    inertiaDegIn_eq_inertiaDeg p₀ P Gal(F/ℚ)] at hc
  exact hc.symm.trans (quotient_unit_order_eq_restriction n M F u).symm

end cyclotomic

end OMA.NormalERH

/- Dirichlet character factorization of a Dedekind zeta function for an arbitrary
intermediate field of a cyclotomic extension. The factors at primes dividing the
ambient cyclotomic level are retained as a finite correction. -/

namespace OMA.NormalERH

open NumberField Ideal Complex IsCyclotomicExtension.Rat OMA.AbelianERH
open scoped NumberField Classical

variable (n : ℕ) [NeZero n] (M : Type*) [Field M] [NumberField M]
variable [hcycl : IsCyclotomicExtension {n} ℚ M]

/-- Level-`n` characters trivial on the group fixing the subfield. -/
noncomputable abbrev SubfieldCharacters (F : IntermediateField ℚ M) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod n) ℂ
    ((galEquivZMod n M).mapSubgroup F.fixingSubgroup)).ofDual

/-- Regard a member of the annihilator as its underlying Dirichlet character. -/
abbrev SubfieldCharacters.character {F : IntermediateField ℚ M}
    (χ : SubfieldCharacters n M F) : DirichletCharacter ℂ n := χ.val

/-- The denominator of the product of the level-`n` Euler factors in the subfield. -/
noncomputable def subfieldCharacterPolynomial (F : IntermediateField ℚ M)
    (p : Nat.Primes) (s : ℂ) : ℂ :=
  ∏ χ : SubfieldCharacters n M F, (1 - χ.val p.val * (p.val : ℂ) ^ (-s))

/-- The character polynomial equals the Dedekind denominator at every prime
away from the ambient cyclotomic level. -/
theorem subfield_good_localPolynomial (F : IntermediateField ℚ M) (p : Nat.Primes)
    (hp : ¬ p.val ∣ n) (s : ℂ) :
    localPolynomial F p s = subfieldCharacterPolynomial n M F p s := by
  let : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {n} ℚ M
  let : IsGalois ℚ F := (IsAbelianGalois.tower_bot ℚ F M).toIsGalois
  let : Fact p.val.Prime := ⟨p.property⟩
  let p₀ := Ideal.span {(p.val : ℤ)}
  let : p₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  let u := ZMod.unitOfCoprime p.val (p.property.coprime_iff_not_dvd.mpr hp)
  let H := (galEquivZMod n M).mapSubgroup F.fixingSubgroup
  let d := orderOf (QuotientGroup.mk' H u)
  have hf (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver p₀] :
      P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = d :=
    inertiaDeg_cyclotomic_subfield n M F p.val P hp
  obtain ⟨⟨P, hP, hOver⟩⟩ := p₀.nonempty_primesOver (S := 𝓞 F)
  have hcount := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p₀ (𝓞 F) Gal(F/ℚ)
  rw [← card_primeIdealsAbove F p, ramificationIdxIn_eq_ramificationIdx p₀ P Gal(F/ℚ), (hf P).1,
    one_mul, inertiaDegIn_eq_inertiaDeg p₀ P Gal(F/ℚ), (hf P).2,
    IsGaloisGroup.card_eq_finrank Gal(F/ℚ) ℚ F] at hcount
  have hcard : Nat.card ((ZMod n)ˣ ⧸ H) = Module.finrank ℚ F := by
    let e := QuotientGroup.congr F.fixingSubgroup H (galEquivZMod n M) rfl
    rw [← Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card,
      IntermediateField.finrank_eq_fixingSubgroup_index]
  rw [localPolynomial_of_uniform_inertia p (fun I _ _ => (hf I).2) s]
  change _ = ∏ χ : SubfieldCharacters n M F, (1 - χ.val u * (p.val : ℂ) ^ (-s))
  rw [quotient_character_product H u, hcard, ← hcount,
    Nat.mul_div_cancel _ (orderOf_pos (QuotientGroup.mk' H u))]


end OMA.NormalERH

/- Inertia and restriction in a Galois tower of number fields, with the
inertia field at a bad prime in a cyclotomic extension. -/

namespace OMA.SawinBadPrime
open NumberField Ideal AlgEquiv
open scoped NumberField Pointwise

variable {M : Type*} [Field M] [NumberField M]
variable (F : IntermediateField ℚ M) [IsGalois ℚ F]

theorem inertia_map_restrict_le (Q : Ideal (𝓞 M)) :
    (Q.inertia Gal(M/ℚ)).map (restrictNormalHom F) ≤ (Q.under (𝓞 F)).inertia Gal(F/ℚ) := by
  rintro _ ⟨σ, hσ, rfl⟩ x
  change algebraMap (𝓞 F) (𝓞 M) ((σ.restrictNormal F) • x - x) ∈ Q
  rw [map_sub]
  have align : algebraMap (𝓞 F) (𝓞 M) ((σ.restrictNormal F) • x) =
      σ • algebraMap (𝓞 F) (𝓞 M) x := by
    apply Subtype.ext
    exact AlgEquiv.restrictNormal_commutes σ F (x:F)
  rw [align]
  exact hσ _

variable [IsGalois ℚ M]

theorem inertia_eq_fixing_of_unramified (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 M))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(p:ℤ)})] (unram : (Q.under (𝓞 F)).ramificationIdx ℤ = 1)
    (degree : Q.ramificationIdx ℤ = Module.finrank F M) :
    Q.inertia Gal(M/ℚ) = F.fixingSubgroup := by
  let p₀ := Ideal.span {(p:ℤ)}
  let P := Q.under (𝓞 F)
  let : P.LiesOver p₀ := Ideal.LiesOver.tower_bot Q P p₀
  have sub : Q.inertia Gal(M/ℚ) ≤ F.fixingSubgroup := by
    have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(F/ℚ)) p₀ P
    rw [ramificationIdxIn_eq_ramificationIdx p₀ P Gal(F/ℚ), unram] at hcard
    have hs : Subsingleton (P.inertia Gal(F/ℚ)) := (Nat.card_eq_one_iff_unique.mp hcard).1
    intro σ hσ
    have hres := inertia_map_restrict_le F Q (show (restrictNormalHom F) σ ∈
        (Q.inertia Gal(M/ℚ)).map (restrictNormalHom F) from ⟨σ,hσ,rfl⟩)
    rw [← @IntermediateField.restrictNormalHom_ker ℚ M _ _ _ F (inferInstance : Normal ℚ F)]
    exact congrArg Subtype.val (hs.elim (⟨_,hres⟩ : P.inertia Gal(F/ℚ)) 1)
  apply SetLike.ext' (Set.eq_of_subset_of_ncard_le sub ?_)
  change Nat.card F.fixingSubgroup ≤ Nat.card (Q.inertia Gal(M/ℚ))
  rw [Nat.card_congr F.fixingSubgroupEquiv.toEquiv, IsGaloisGroup.card_eq_finrank Gal(M/F) F M,
    Ideal.card_inertia_eq_ramificationIdxIn p₀ Q, ramificationIdxIn_eq_ramificationIdx p₀ Q Gal(M/ℚ),
    degree]

end OMA.SawinBadPrime

/- The inertia subgroup in a cyclotomic field is the subgroup fixing the
prime-to-p cyclotomic part. Inertia groups descend surjectively to subfields. -/

namespace OMA.SawinBadPrime
open NumberField Ideal AlgEquiv IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise IntermediateField

variable {M : Type*} [Field M] [NumberField M]

theorem cyclotomic_inertia_group (n m p k : ℕ) [hp : Fact p.Prime] [NeZero n]
    [IsCyclotomicExtension {n} ℚ M] (hn : n = p^(k+1)*m) (hm : ¬ p ∣ m)
    (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p:ℤ)})] :
    Q.inertia Gal(M/ℚ) = (ℚ⟮IsCyclotomicExtension.zeta n ℚ M ^ (p^(k+1))⟯).fixingSubgroup := by
  have : NeZero m := ⟨fun h => by simp [h] at hm⟩
  let F := ℚ⟮IsCyclotomicExtension.zeta n ℚ M ^ (p^(k+1))⟯
  have hζ := (IsCyclotomicExtension.zeta_spec n ℚ M).pow (NeZero.pos _) hn
  let : IsCyclotomicExtension {m} ℚ F :=
    (isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ hζ).mpr rfl
  let : IsGalois ℚ F := IsCyclotomicExtension.isGalois {m} ℚ F
  let : IsGalois ℚ M := IsCyclotomicExtension.isGalois {n} ℚ M
  let P := Q.under (𝓞 F)
  let : P.LiesOver (Ideal.span {(p:ℤ)}) := Ideal.LiesOver.tower_bot Q P _
  apply inertia_eq_fixing_of_unramified F p Q (ramificationIdx_eq_of_not_dvd p F P hm)
  rw [IsCyclotomicExtension.Rat.ramificationIdx_eq n M Q hn hm]
  apply Nat.mul_left_cancel (n:=Module.finrank ℚ F) Module.finrank_pos
  rw [Module.finrank_mul_finrank, IsCyclotomicExtension.Rat.finrank m F,
    IsCyclotomicExtension.Rat.finrank n M, hn, Nat.totient_mul
      ((hp.out.coprime_iff_not_dvd.mpr hm).pow_left (k+1)), Nat.totient_prime_pow_succ hp.out,
    mul_comm]

variable [IsGalois ℚ M] (F : IntermediateField ℚ M) [IsGalois ℚ F]

theorem inertia_map_restrict (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 M))
    [Q.IsPrime] [Q.LiesOver (Ideal.span {(p:ℤ)})] :
    (Q.inertia Gal(M/ℚ)).map (restrictNormalHom F) = (Q.under (𝓞 F)).inertia Gal(F/ℚ) := by
  let p₀ := Ideal.span {(p:ℤ)}
  let P := Q.under (𝓞 F)
  let : P.LiesOver p₀ := Ideal.LiesOver.tower_bot Q P p₀
  let I := Q.inertia Gal(M/ℚ)
  let ρ := (restrictNormalHom F).comp I.subtype
  have kerRes := @IntermediateField.restrictNormalHom_ker ℚ M _ _ _ F (inferInstance : Normal ℚ F)
  let e : ρ.ker ≃ Q.inertia Gal(M/F) := {
    toFun := fun x => ⟨F.fixingSubgroupEquiv ⟨x.1.1, kerRes ▸ x.2⟩, x.1.2⟩
    invFun := fun y => ⟨⟨y.1.restrictScalars ℚ, y.2⟩,
      show y.1.restrictScalars ℚ ∈ (restrictNormalHom F).ker from
        kerRes ▸ (F.fixingSubgroupEquiv.symm y.1).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hrel : Nat.card ρ.ker = Q.ramificationIdx (𝓞 F) := (Nat.card_congr e).trans <|
    (Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(M/F)) P Q).trans
      (ramificationIdxIn_eq_ramificationIdx P Q Gal(M/F))
  have hcard := ρ.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ρ).toEquiv,
    hrel] at hcard
  have hi : Nat.card I = Q.ramificationIdx ℤ :=
    (Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(M/ℚ)) p₀ Q).trans
      (ramificationIdxIn_eq_ramificationIdx p₀ Q Gal(M/ℚ))
  rw [hi, Ideal.ramificationIdx_tower (R:=ℤ) P Q] at hcard
  have equal := Nat.mul_right_cancel (Q.ramificationIdx_pos (𝓞 F)) hcard
  have hr : ρ.range = I.map (restrictNormalHom F) := by
    simp [ρ,MonoidHom.range_comp]
  apply SetLike.ext' (Set.eq_of_subset_of_ncard_le (inertia_map_restrict_le F Q) ?_)
  change Nat.card (P.inertia Gal(F/ℚ)) ≤ Nat.card (I.map (restrictNormalHom F))
  rw [← hr, ← equal, Ideal.card_inertia_eq_ramificationIdxIn p₀ P,
    ramificationIdxIn_eq_ramificationIdx p₀ P Gal(F/ℚ)]

end OMA.SawinBadPrime

/- At a prime dividing the ambient cyclotomic level, a subfield and its
intersection with the prime-to-p part have the same residue degrees and the
same number of prime ideals over p. -/

namespace OMA.SawinBadPrime
open NumberField Ideal AlgEquiv IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise IntermediateField

variable {M : Type*} [Field M] [NumberField M]

theorem fixedField_image_restrict (F : IntermediateField ℚ M) [IsGalois ℚ F]
    (I : Subgroup Gal(M/ℚ)) :
    fixedField (I.map (restrictNormalHom F)) = (fixedField I).comap F.val := by
  ext x
  rw [IntermediateField.mem_fixedField_iff]
  change _ ↔ (x:M) ∈ fixedField I
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx σ hσ
    change σ (algebraMap F M x) = algebraMap F M x
    rw [← AlgEquiv.restrictNormal_commutes σ F x]
    exact congrArg (algebraMap F M) (hx ((restrictNormalHom F) σ) ⟨σ,hσ,rfl⟩)
  · rintro hx _ ⟨σ,hσ,rfl⟩
    apply (algebraMap F M).injective
    exact (AlgEquiv.restrictNormal_commutes σ F x).trans (hx σ hσ)

theorem inertia_field_subfield_primeFree (n m p k : ℕ) [hp : Fact p.Prime] [NeZero n]
    [IsCyclotomicExtension {n} ℚ M] (hn : n = p^(k+1)*m) (hm : ¬ p ∣ m)
    (F : IntermediateField ℚ M) (Q : Ideal (𝓞 M)) [Q.IsPrime] [Q.LiesOver (Ideal.span {(p:ℤ)})] :
    fixedField ((Q.under (𝓞 F)).inertia Gal(F/ℚ)) =
      (ℚ⟮IsCyclotomicExtension.zeta n ℚ M ^ (p^(k+1))⟯).comap F.val := by
  let : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {n} ℚ M
  let : IsGalois ℚ F := (IsAbelianGalois.tower_bot ℚ F M).toIsGalois
  rw [← inertia_map_restrict F p Q, fixedField_image_restrict, cyclotomic_inertia_group n m p k hn hm Q,
    IsGalois.fixedField_fixingSubgroup]

theorem local_data_of_inertia_field [IsGalois ℚ M] (p : ℕ) [Fact p.Prime]
    (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver (Ideal.span {(p:ℤ)})]
    (E : IntermediateField ℚ M) [IsGalois ℚ E] (hE : E = fixedField (P.inertia Gal(M/ℚ))) :
    (P.under (𝓞 E)).inertiaDeg ℤ = P.inertiaDeg ℤ ∧
      ((Ideal.span {(p:ℤ)}).primesOver (𝓞 E)).ncard =
        ((Ideal.span {(p:ℤ)}).primesOver (𝓞 M)).ncard := by
  let p₀ := Ideal.span {(p:ℤ)}
  let q := P.under (𝓞 E)
  let : q.LiesOver p₀ := Ideal.LiesOver.tower_bot P q p₀
  have hi : P.inertia Gal(M/ℚ) = E.fixingSubgroup := by rw [hE, fixingSubgroup_fixedField]
  have hbot : q.inertia Gal(E/ℚ) = ⊥ := by
    rw [← inertia_map_restrict E p P, hi]
    apply (Subgroup.map_eq_bot_iff _).mpr
    exact (@IntermediateField.restrictNormalHom_ker ℚ M _ _ _ E (inferInstance : Normal ℚ E)).ge
  have heq : q.ramificationIdx ℤ = 1 := by
    rw [← ramificationIdxIn_eq_ramificationIdx p₀ q Gal(E/ℚ),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G:=Gal(E/ℚ)) p₀ q, hbot, Subgroup.card_bot]
  have he : P.ramificationIdx ℤ = Module.finrank E M := by
    rw [← IsGaloisGroup.card_eq_finrank Gal(M/E) E M,
      ← Nat.card_congr E.fixingSubgroupEquiv.toEquiv, ← hi,
      Ideal.card_inertia_eq_ramificationIdxIn p₀ P, ramificationIdxIn_eq_ramificationIdx p₀ P Gal(M/ℚ)]
  have her : P.ramificationIdx (𝓞 E) = Module.finrank E M := by
    rw [← he, Ideal.ramificationIdx_tower (R:=ℤ) q P, heq, one_mul]
  have rel := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q (𝓞 M) Gal(M/E)
  rw [ramificationIdxIn_eq_ramificationIdx q P Gal(M/E), her, inertiaDegIn_eq_inertiaDeg q P Gal(M/E),
    IsGaloisGroup.card_eq_finrank Gal(M/E) E M, mul_left_comm, mul_eq_left₀ Module.finrank_pos.ne'] at rel
  have hf := Nat.eq_one_of_mul_eq_one_left rel
  have hg := Nat.eq_one_of_mul_eq_one_right rel
  constructor
  · rw [Ideal.inertiaDeg_tower (R:=ℤ) q P, hf, mul_one]
  · have count := Ideal.ncard_primesOver_mul_ncard_primesOver (p:=p₀) q Gal(E/ℚ) (𝓞 M) Gal(M/ℚ)
    simpa [hg] using count

end OMA.SawinBadPrime

/- Primitive character factors at an exceptional prime descend to the
prime-to-p cyclotomic subfield. -/

namespace OMA.SawinBadPrime
open NumberField IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise IntermediateField Classical

theorem conductor_coprime_badPrime_iff {n m p k : ℕ} [NeZero n] (hp : p.Prime)
    (hn : n = p^k*m) (hm : ¬ p ∣ m) (χ : DirichletCharacter ℂ n) :
    ¬ p ∣ χ.conductor ↔ χ.conductor ∣ m := by
  constructor
  · intro hc
    apply ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right k).dvd_of_dvd_mul_left
    exact hn ▸ χ.conductor_dvd_level
  · exact fun hd h => hm (h.trans hd)

theorem character_group_changeLevel (n m : ℕ) [NeZero n] [NeZero m]
    (M : Type*) [Field M] [NumberField M] [IsCyclotomicExtension {n} ℚ M] [IsAbelianGalois ℚ M]
    (E : IntermediateField ℚ M) [IsCyclotomicExtension {m} ℚ E] [IsAbelianGalois ℚ E]
    (hd : m ∣ n) (S : IntermediateField ℚ E) :
    (intermediateFieldEquivSubgroupChar m E ℂ S).map (DirichletCharacter.changeLevel hd) =
      intermediateFieldEquivSubgroupChar n M ℂ (S.map E.val) := by
  let Ys := intermediateFieldEquivSubgroupChar m E ℂ S
  let Y := intermediateFieldEquivSubgroupChar n M ℂ (S.map E.val)
  let f := (DirichletCharacter.changeLevel (R:=ℂ) hd)
  have sub : Ys.map f ≤ Y := by
    rintro _ ⟨χ,hχ,rfl⟩
    apply (mem_intermediateFieldEquivSubgroupChar_iff n M ℂ _ _).mpr
    intro σ hσ
    have hsmall : σ.restrictNormal E ∈ S.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      apply (algebraMap E M).injective
      rw [AlgEquiv.restrictNormal_commutes]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ ⟨x,hx,rfl⟩
    have hval := (mem_intermediateFieldEquivSubgroupChar_iff m E ℂ _ _).mp hχ _ hsmall
    rw [galEquivZMod_restrictNormal_apply n M E hd σ] at hval
    simpa [f,DirichletCharacter.changeLevel_eq_cast_of_dvd,ZMod.unitsMap_val] using hval
  apply SetLike.ext' (Set.eq_of_subset_of_ncard_le sub ?_)
  change Nat.card Y ≤ Nat.card (Ys.map f)
  let e := Ys.equivMapOfInjective f (DirichletCharacter.changeLevel_injective hd)
  rw [← Nat.card_congr e.toEquiv, show Nat.card Ys = Module.finrank ℚ S from
    card_intermediateFieldEquivSubgroupChar m E ℂ S,
    show Nat.card Y = Module.finrank ℚ (S.map E.val) from
    card_intermediateFieldEquivSubgroupChar n M ℂ (S.map E.val)]
  exact (S.equivMap E.val).toLinearEquiv.finrank_eq.symm.le

theorem primitive_character_product_descends (n m p k : ℕ) [NeZero n] [NeZero m]
    (hp : p.Prime) (hn : n = p^k*m) (hm : ¬ p ∣ m)
    (M : Type*) [Field M] [NumberField M] [IsCyclotomicExtension {n} ℚ M] [IsAbelianGalois ℚ M]
    (E : IntermediateField ℚ M) [IsCyclotomicExtension {m} ℚ E] [IsAbelianGalois ℚ E]
    (F : IntermediateField ℚ M) (S : IntermediateField ℚ E) (hS : S.map E.val = F ⊓ E) (T : ℂ) :
    (∏ χ : intermediateFieldEquivSubgroupChar n M ℂ F, (1 - χ.val.primitiveCharacter (p:ℤ)*T)) =
      ∏ χ : intermediateFieldEquivSubgroupChar m E ℂ S, (1 - χ.val (p:ℤ)*T) := by
  let hd : m ∣ n := hn ▸ dvd_mul_left _ _
  let f := DirichletCharacter.changeLevel (R:=ℂ) hd
  let Y := intermediateFieldEquivSubgroupChar n M ℂ F
  let Ys := intermediateFieldEquivSubgroupChar m E ℂ S
  have image : Ys.map f = Y ⊓ intermediateFieldEquivSubgroupChar n M ℂ E := by
    rw [character_group_changeLevel n m M E hd S, hS, InfHomClass.map_inf]
  let e : Ys → Y := fun χ => ⟨f χ.val, (show f χ.val ∈ Y ⊓ intermediateFieldEquivSubgroupChar n M ℂ E from
    image ▸ ⟨χ.val,χ.property,rfl⟩).1⟩
  symm
  apply Fintype.prod_of_injective e (fun x y h => Subtype.ext
    (DirichletCharacter.changeLevel_injective hd (congrArg Subtype.val h)))
  · intro χ hχ
    have hpcond : p ∣ χ.val.conductor := by
      by_contra hncond
      have hE := (mem_intermediateFieldEquivSubgroupChar_iff_conductor_dvd n M ℂ E hd χ.val).mpr
        ((conductor_coprime_badPrime_iff hp hn hm χ.val).mp hncond)
      have mem : χ.val ∈ Ys.map f := image ▸ ⟨χ.property,hE⟩
      obtain ⟨ψ,hψ,hval⟩ := mem
      exact hχ ⟨⟨ψ,hψ⟩,Subtype.ext hval⟩
    have vanish := (DirichletCharacter.apply_eq_zero_iff χ.val.primitiveCharacter (p:ℤ)).mpr
      (fun h => hp.coprime_iff_not_dvd.mp h.natCoprime hpcond)
    rw [vanish, zero_mul, sub_zero]
  · intro χ
    change 1-χ.val (p:ℤ)*T = 1-(DirichletCharacter.changeLevel hd χ.val).primitiveCharacter (p:ℤ)*T
    rw [DirichletCharacter.primitiveCharacter_changeLevel_apply,
      DirichletCharacter.primitiveCharacter_apply_of_isCoprime _ (hp.coprime_iff_not_dvd.mpr hm).isCoprime]

end OMA.SawinBadPrime

/- The local Dedekind polynomial of a cyclotomic subfield is unchanged on
intersecting with the prime-to-p field. Uses the public ERH definition
of the local polynomial, credited to @deepqntm. -/

namespace OMA.SawinBadPrime
open OMA.AbelianERH NumberField Ideal IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise IntermediateField Classical

theorem localPolynomial_equiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃ₐ[ℚ] L) (p : Nat.Primes) (s : ℂ) : localPolynomial K p s = localPolynomial L p s := by
  let r := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let φ := (Ideal.relIsoOfBijective (r : 𝓞 K →+* 𝓞 L) r.bijective).symm
  let p₀ := Ideal.span {(p.val:ℤ)}
  let : Fact p.val.Prime := ⟨p.property⟩
  let : p₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p.val
  have hp : p₀ ≠ ⊥ := by simp [p₀,p.property.ne_zero]
  unfold localPolynomial
  apply Finset.prod_equiv φ.toEquiv
  · intro I
    rw [IsDedekindDomain.mem_primesOverFinset_iff hp, IsDedekindDomain.mem_primesOverFinset_iff hp]
    have under : (I.map r).under ℤ = I.under ℤ := by
      ext z
      change (z : 𝓞 L) ∈ I.map r ↔ (z : 𝓞 K) ∈ I
      simpa only [map_intCast] using Ideal.apply_mem_of_equiv_iff (I:=I) (f:=r) (x:=(z:𝓞 K))
    change (I.IsPrime ∧ I.LiesOver p₀) ↔ ((I.map r).IsPrime ∧ (I.map r).LiesOver p₀)
    rw [liesOver_iff, liesOver_iff, under]
    have prime : I.IsPrime ↔ (I.map r).IsPrime := by
      constructor
      · intro hI; infer_instance
      · intro hJ
        have hprime := Ideal.comap_isPrime (r : 𝓞 K →+* 𝓞 L) (I.map r)
        change (φ.symm (φ I)).IsPrime at hprime
        simpa only [OrderIso.symm_apply_apply] using hprime
    rw [prime]
  · intro I _
    have hnorm : I.absNorm = (I.map r).absNorm :=
      Nat.card_congr (Ideal.quotientEquiv I (I.map r) r rfl).toEquiv
    change 1-(I.absNorm:ℂ)^(-s) = 1-((I.map r).absNorm:ℂ)^(-s)
    rw [hnorm]

theorem localPolynomial_inertiaField {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (p : Nat.Primes) (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p.val:ℤ)})]
    (E : IntermediateField ℚ K) [IsGalois ℚ E] (hE : E = fixedField (P.inertia Gal(K/ℚ))) (s : ℂ) :
    localPolynomial K p s = localPolynomial E p s := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let p₀ := Ideal.span {(p.val:ℤ)}
  let q := P.under (𝓞 E)
  let : q.LiesOver p₀ := Ideal.LiesOver.tower_bot P q p₀
  obtain ⟨hf,hg⟩ := local_data_of_inertia_field p.val P E hE
  have hK (U : Ideal (𝓞 K)) [U.IsPrime] [U.LiesOver p₀] : U.inertiaDeg ℤ = P.inertiaDeg ℤ :=
    (inertiaDegIn_eq_inertiaDeg p₀ U Gal(K/ℚ)).symm.trans (inertiaDegIn_eq_inertiaDeg p₀ P Gal(K/ℚ))
  have hL (U : Ideal (𝓞 E)) [U.IsPrime] [U.LiesOver p₀] : U.inertiaDeg ℤ = P.inertiaDeg ℤ :=
    (inertiaDegIn_eq_inertiaDeg p₀ U Gal(E/ℚ)).symm.trans
      ((inertiaDegIn_eq_inertiaDeg p₀ q Gal(E/ℚ)).trans hf)
  rw [localPolynomial_of_uniform_inertia p hK, localPolynomial_of_uniform_inertia p hL,
    card_primeIdealsAbove, card_primeIdealsAbove, hg]

def interchangeIntersection {M : Type*} [Field M] [NumberField M] (F E : IntermediateField ℚ M) :
    E.comap F.val ≃ₐ[ℚ] F.comap E.val where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem localPolynomial_primeFree {M : Type*} [Field M] [NumberField M]
    (n m p k : ℕ) [hp : Fact p.Prime] [NeZero n] [IsCyclotomicExtension {n} ℚ M]
    (hn : n = p^(k+1)*m) (hm : ¬ p ∣ m) (F : IntermediateField ℚ M) (s : ℂ) :
    let E := ℚ⟮IsCyclotomicExtension.zeta n ℚ M ^ (p^(k+1))⟯
    localPolynomial F ⟨p,hp.out⟩ s = localPolynomial (F.comap E.val) ⟨p,hp.out⟩ s := by
  let E := ℚ⟮IsCyclotomicExtension.zeta n ℚ M ^ (p^(k+1))⟯
  let D := E.comap F.val
  let : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {n} ℚ M
  let : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F M
  let : IsGalois ℚ D := (IsAbelianGalois.tower_bot ℚ D F).toIsGalois
  let p₀ := Ideal.span {(p:ℤ)}
  let : p₀.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨⟨Q,hQ,hOver⟩⟩ := p₀.nonempty_primesOver (S:=𝓞 M)
  let P := Q.under (𝓞 F)
  let : P.LiesOver p₀ := Ideal.LiesOver.tower_bot Q P p₀
  have hD : D = fixedField (P.inertia Gal(F/ℚ)) :=
    (inertia_field_subfield_primeFree n m p k hn hm F Q).symm
  exact (localPolynomial_inertiaField ⟨p,hp.out⟩ P D hD s).trans
    (localPolynomial_equiv (interchangeIntersection F E) _ s)

end OMA.SawinBadPrime

/- The exact primitive Dirichlet factorization of the Dedekind zeta function
of each subfield of a rational cyclotomic field on Re(s)>1. -/

namespace OMA.SawinBadPrime
open OMA.AbelianERH OMA.NormalERH NumberField Ideal IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise IntermediateField Classical

variable (n : ℕ) [NeZero n] (M : Type*) [Field M] [NumberField M]
variable [IsCyclotomicExtension {n} ℚ M] [IsAbelianGalois ℚ M]

theorem primitive_localPolynomial (F : IntermediateField ℚ M) (p : Nat.Primes) (s : ℂ) :
    localPolynomial F p s = ∏ χ : intermediateFieldEquivSubgroupChar n M ℂ F,
      (1-χ.val.primitiveCharacter (p.val:ℤ)*(p.val:ℂ)^(-s)) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_cases bad : p.val ∣ n
  · obtain ⟨j,m,hm,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p.val p.property.ne_one
    cases j with
    | zero => simp [hn] at bad; exact (hm bad).elim
    | succ k =>
      let : NeZero m := ⟨fun h => by simp [h] at hm⟩
      let E := ℚ⟮IsCyclotomicExtension.zeta n ℚ M ^ (p.val^(k+1))⟯
      have hζ := (IsCyclotomicExtension.zeta_spec n ℚ M).pow (NeZero.pos _) hn
      let : IsCyclotomicExtension {m} ℚ E :=
        (isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ _ hζ).mpr rfl
      let : IsAbelianGalois ℚ E := IsCyclotomicExtension.isAbelianGalois {m} ℚ E
      let S := F.comap E.val
      have hinter : S.map E.val = F ⊓ E := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨hy,y.property⟩
        · rintro ⟨hf,he⟩
          exact ⟨⟨x,he⟩,hf,rfl⟩
      rw [primitive_character_product_descends n m p.val (k+1) p.property hn hm M E F S hinter]
      exact (localPolynomial_primeFree n m p.val k hn hm F s).trans
        (by
          change localPolynomial S p s = _
          refine (subfield_good_localPolynomial m E S p hm s).trans ?_
          change (∏ χ : intermediateFieldEquivSubgroupChar m E ℂ S,
            (1 - χ.val p.val*(p.val:ℂ)^(-s))) = _
          simp only [Int.cast_natCast])
  · rw [subfield_good_localPolynomial n M F p bad]
    change (∏ χ : intermediateFieldEquivSubgroupChar n M ℂ F, (1-χ.val p.val*(p.val:ℂ)^(-s))) = _
    apply Finset.prod_congr rfl
    intro χ _
    rw [DirichletCharacter.primitiveCharacter_apply_of_isCoprime _
      (p.property.coprime_iff_not_dvd.mpr bad).isCoprime]
    simp

local instance (χ : DirichletCharacter ℂ n) : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

theorem dedekindZeta_primitive_character_product (F : IntermediateField ℚ M) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta F s = ∏ χ : intermediateFieldEquivSubgroupChar n M ℂ F,
      χ.val.primitiveCharacter.LFunction s := by
  let Y := intermediateFieldEquivSubgroupChar n M ℂ F
  have h : HasProd (fun p : Nat.Primes => (∏ χ : Y, (1-χ.val.primitiveCharacter p.val*(p.val:ℂ)^(-s)))⁻¹)
      (∏ χ : Y, χ.val.primitiveCharacter.LFunction s) := by
    simp only [DirichletCharacter.LFunction_eq_LSeries _ hs, ← Finset.prod_inv_distrib]
    exact hasProd_prod fun χ _ => χ.val.primitiveCharacter.LSeries_eulerProduct_hasProd hs
  apply (dedekindZeta_hasProd_rationalPrimes F hs).unique
  apply h.congr_fun
  intro p
  simp only [primitive_localPolynomial n M F p s,Int.cast_natCast,Y]

end OMA.SawinBadPrime

/- Identification of the even subfamily at an embedded totally real subfield. -/

namespace OMA.SawinBadPrime
open NumberField IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise ComplexConjugate Classical

theorem negOne_fixes_real (n : ℕ) (M : Type*) [Field M] [NumberField M]
    [IsCyclotomicExtension {n+1} ℚ M] (S : IntermediateField ℚ M) [IsTotallyReal S] :
    (galEquivZMod (n+1) M).symm (-1) ∈ S.fixingSubgroup := by
  let σ := (galEquivZMod (n+1) M).symm (-1)
  let φ : M →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  let ζ := IsCyclotomicExtension.zeta (n+1) ℚ M
  have hζ := IsCyclotomicExtension.zeta_spec (n+1) ℚ M
  have hσ : σ ζ = ζ^n := by
    refine (galEquivZMod_apply_of_pow_eq (n+1) M σ hζ.pow_eq_one).trans ?_
    dsimp only [σ]
    rw [MulEquiv.apply_symm_apply]
    exact congrArg (fun a : ℕ => ζ^a) (ZMod.val_neg_one n)
  have hm : ζ^n = ζ⁻¹ := by
    have h := hζ.pow_eq_one
    rw [pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  let c : ℂ →ₐ[ℚ] ℂ := Complex.conjAe.toRingEquiv.toRingHom.toRatAlgHom
  have he : φ.toRatAlgHom.comp σ.toAlgHom = c.comp φ.toRatAlgHom := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change φ (σ ζ) = conj (φ ζ)
    rw [hσ,hm,map_inv₀,Complex.inv_eq_conj]
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hζ.pow_eq_one,map_one]) (Nat.succ_ne_zero n)
  intro x
  apply φ.injective
  have hx := DFunLike.congr_fun he (x:M)
  have hr := ComplexEmbedding.isReal_iff.mp
    (IsTotallyReal.complexEmbedding_isReal (φ.comp S.val.toRingHom))
  exact hx.trans (RingHom.congr_fun hr x)

theorem character_of_real_field_even (n : ℕ) (M : Type*) [Field M] [NumberField M]
    [IsCyclotomicExtension {n+1} ℚ M] [IsAbelianGalois ℚ M]
    (S : IntermediateField ℚ M) [IsTotallyReal S]
    (χ : DirichletCharacter ℂ (n+1)) (hχ : χ ∈ intermediateFieldEquivSubgroupChar (n+1) M ℂ S) :
    χ.Even := by
  have h := (mem_intermediateFieldEquivSubgroupChar_iff (n+1) M ℂ S χ).mp hχ _
    (negOne_fixes_real n M S)
  rw [MulEquiv.apply_symm_apply] at h
  exact h

theorem root_action_iff (n : ℕ) (M : Type*) [Field M] [NumberField M]
    [IsCyclotomicExtension {n+1} ℚ M] {ζ : M} (hζ : IsPrimitiveRoot ζ (n+1))
    (σ : Gal(M/ℚ)) (a : (ZMod (n+1))ˣ) :
    σ ζ = ζ^(a : ZMod (n+1)).val ↔ galEquivZMod (n+1) M σ = a := by
  rw [galEquivZMod_apply_of_pow_eq (n+1) M σ hζ.pow_eq_one]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  apply Units.ext
  apply ZMod.val_injective
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h

theorem character_of_embedding_iff (n : ℕ) {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [IsCyclotomicExtension {n+1} ℚ M] [IsAbelianGalois ℚ M]
    (ι : K →ₐ[ℚ] M) {ζ : M} (hζ : IsPrimitiveRoot ζ (n+1)) (ψ : DirichletCharacter ℂ (n+1)) :
    ψ ∈ intermediateFieldEquivSubgroupChar (n+1) M ℂ ι.fieldRange ↔
      ∀ (σ : Gal(M/ℚ)) (a : (ZMod (n+1))ˣ), (∀ x : K, σ (ι x)=ι x) →
        σ ζ = ζ ^ (a : ZMod (n+1)).val → ψ (a : ZMod (n+1))=1 := by
  rw [mem_intermediateFieldEquivSubgroupChar_iff]
  constructor
  · intro h σ a hσ ha
    rw [← (root_action_iff n M hζ σ a).mp ha]
    apply h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x,rfl⟩
    exact hσ x
  · intro h σ hσ
    apply h σ _ (fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ ⟨x,rfl⟩)
    exact (root_action_iff n M hζ σ _).mpr rfl

end OMA.SawinBadPrime

/- Recover the relative primitive Euler product from the odd-character list
in the abelian CM formulation. -/

namespace OMA.SawinBadPrime
open NumberField IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField Pointwise ComplexConjugate Classical

local instance {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

theorem primitiveL_changeLevel {n m : ℕ} [NeZero m] [NeZero n] {χ : DirichletCharacter ℂ m}
    (hd : m ∣ n) (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    (DirichletCharacter.changeLevel hd χ).primitiveCharacter.LFunction s = χ.LFunction s := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs, DirichletCharacter.LFunction_eq_LSeries _ hs]
  apply congrArg (fun f : ℕ → ℂ => LSeries f s)
  funext a
  have hel := DirichletCharacter.primitiveCharacter_changeLevel_apply hd χ (a:ℤ)
  simp only [Int.cast_natCast] at hel
  rw [hel]
  have hc : χ.conductor=m := hχ
  by_cases cop : IsCoprime (a:ℤ) (m:ℤ)
  · simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime cop
  · have vχ := (DirichletCharacter.apply_eq_zero_iff χ (a:ℤ)).mpr cop
    have vψ := (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (a:ℤ)).mpr (by simpa only [hc] using cop)
    simpa only [Int.cast_natCast] using vψ.trans vχ.symm

theorem prod_sum_image {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (f : A → X) (g : B → X) (hf : Function.Injective f) (hg : Function.Injective g)
    (disj : ∀ a b, f a ≠ g b) (hcard : Nat.card X = Nat.card A + Nat.card B) (w : X → ℂ) :
    (∏ x, w x) = (∏ a, w (f a)) * ∏ b, w (g b) := by
  let e := Sum.elim f g
  have inj : Function.Injective e := by
    rintro (a|b) (c|d) h
    · exact congrArg Sum.inl (hf h)
    · exact (disj a d h).elim
    · exact (disj c b h.symm).elim
    · exact congrArg Sum.inr (hg h)
  let E := Equiv.ofBijective e ((Nat.bijective_iff_injective_and_card e).mpr
    ⟨inj,by rw [Nat.card_sum,hcard]⟩)
  rw [← E.prod_comp w, Fintype.prod_sum_type]
  rfl

theorem dedekindZeta_of_equiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃ₐ[ℚ] L) {s : ℂ} (hs : 1<s.re) : dedekindZeta K s = dedekindZeta L s := by
  apply (OMA.AbelianERH.dedekindZeta_hasProd_rationalPrimes K hs).unique
  apply (OMA.AbelianERH.dedekindZeta_hasProd_rationalPrimes L hs).congr_fun
  intro p
  rw [localPolynomial_equiv e p s]

theorem cm_relative_zeta_of_odd_list (n : ℕ) {K M : Type*}
    [Field K] [NumberField K] [IsCMField K] [Field M] [NumberField M]
    [IsCyclotomicExtension {n+1} ℚ M] [IsAbelianGalois ℚ M] (ι : K →ₐ[ℚ] M)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (n+1))
    (m : Fin (Module.finrank ℚ (maximalRealSubfield K)) → ℕ)
    (χ : (i : Fin (Module.finrank ℚ (maximalRealSubfield K))) → DirichletCharacter ℂ (m i + 2))
    (divides : ∀ i, m i + 2 ∣ n+1)
    (primitive : ∀ i, (χ i).IsPrimitive)
    (distinct : Function.Injective (fun i => DirichletCharacter.changeLevel (divides i) (χ i)))
    (mem : ∀ i, let ψ := DirichletCharacter.changeLevel (divides i) (χ i)
      ψ.Odd ∧ ∀ (σ : Gal(M/ℚ)) (a : (ZMod (n+1))ˣ), (∀ x : K, σ (ι x)=ι x) →
        σ ζ = ζ^(a : ZMod (n+1)).val → ψ (a:ZMod (n+1))=1)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = dedekindZeta (maximalRealSubfield K) s * ∏ i, (χ i).LFunction s := by
  let F := maximalRealSubfield K
  let j := ι.comp (IsScalarTower.toAlgHom ℚ F K)
  let A := j.fieldRange
  let B := ι.fieldRange
  let Y := intermediateFieldEquivSubgroupChar (n+1) M ℂ B
  let Z := intermediateFieldEquivSubgroupChar (n+1) M ℂ A
  let W (ψ : Y) := ψ.val.primitiveCharacter.LFunction s
  let : IsTotallyReal A := IsTotallyReal.ofRingEquiv j.equivFieldRange.toRingEquiv
  have hAB : A ≤ B := by rintro x ⟨y,rfl⟩; exact ⟨y.val,rfl⟩
  let inc := Subgroup.inclusion (show Z ≤ Y from (intermediateFieldEquivSubgroupChar (n+1) M ℂ).monotone hAB)
  let odd (i) : Y := ⟨DirichletCharacter.changeLevel (divides i) (χ i),
    (character_of_embedding_iff n ι hζ _).mpr (mem i).2⟩
  have hdis (x : Z) (i) : inc x ≠ odd i := by
    intro eq
    have heven := character_of_real_field_even n M A x.val x.property
    have ho := (mem i).1
    have val := congrArg Subtype.val eq
    change x.val = DirichletCharacter.changeLevel (divides i) (χ i) at val
    rw [← val] at ho
    exact DirichletCharacter.Even.not_odd x.val heven ho
  have hc : Nat.card Y = Nat.card Z + Nat.card (Fin (Module.finrank ℚ F)) := by
    change Nat.card (intermediateFieldEquivSubgroupChar (n+1) M ℂ B) =
      Nat.card (intermediateFieldEquivSubgroupChar (n+1) M ℂ A) + _
    rw [card_intermediateFieldEquivSubgroupChar,card_intermediateFieldEquivSubgroupChar,
        ← ι.equivFieldRange.toLinearEquiv.finrank_eq, ← j.equivFieldRange.toLinearEquiv.finrank_eq,
        Nat.card_fin, ← Module.finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
    omega
  have hsplit := prod_sum_image inc odd (Subgroup.inclusion_injective _)
    (fun x y h => distinct (congrArg Subtype.val h)) hdis hc W
  have hh (i) : W (odd i) = (χ i).LFunction s := primitiveL_changeLevel (divides i) (primitive i) hs
  calc
    dedekindZeta K s = dedekindZeta B s := dedekindZeta_of_equiv ι.equivFieldRange hs
    _ = ∏ ψ, W ψ := dedekindZeta_primitive_character_product (n+1) M B hs
    _ = (∏ ψ, W (inc ψ)) * ∏ i, (χ i).LFunction s := by rw [hsplit]; simp_rw [hh]
    _ = dedekindZeta F s * ∏ i, (χ i).LFunction s := by
      congr 1
      exact (dedekindZeta_primitive_character_product (n+1) M A hs).symm.trans
        (dedekindZeta_of_equiv j.equivFieldRange hs).symm

end OMA.SawinBadPrime

/- Equality of the exact norm coefficients follows from uniqueness of
absolutely convergent Dirichlet series. -/

open NumberField Filter
open scoped NumberField Pointwise Topology Classical

namespace OMA.SawinBadPrime

theorem coefficients_of_relative_zeta
    (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] {d : ℕ}
    (m : Fin d → ℕ) (χ : (i : Fin d) → DirichletCharacter ℂ (m i + 2))
    (identity : ∀ s : ℂ, 1 < s.re →
      dedekindZeta K s = dedekindZeta F s * ∏ i, (χ i).LFunction s)
    {N : ℕ} (hN : N ≠ 0) :
    toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ)) N =
      (toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 F) // I.absNorm=n} : ℂ)) *
        ∏ i, toArithmeticFunction (fun n : ℕ => χ i n)) N := by
  let a := toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm=n} : ℂ))
  let b := toArithmeticFunction (fun n => (Nat.card {I : Ideal (𝓞 F) // I.absNorm=n} : ℂ))
  let c (i : Fin d) := toArithmeticFunction (fun n : ℕ => χ i n)
  have summ {s : ℂ} (hs : 1<s.re) (S : Finset (Fin d)) : LSeriesHasSum
      ((b * ∏ i ∈ S, c i) : ArithmeticFunction ℂ) s (dedekindZeta F s * ∏ i ∈ S,(χ i).LFunction s) := by
    induction S using Finset.induction_on with
    | empty => simpa [b] using (SawinAbelian.dedekind_hasSum (K:=F) hs)
    | @insert i S hi ih =>
      have char : LSeriesHasSum (c i) s ((χ i).LFunction s) := by
        rw [(χ i).LFunction_eq_LSeries hs]
        apply (LSeriesHasSum_congr s _ (fun {n} hn => ?_)).mpr ((χ i).LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
        simp [c,toArithmeticFunction,hn]
      simp only [Finset.prod_insert hi]
      convert ArithmeticFunction.LSeriesHasSum_mul ih char using 1 <;> ac_rfl
  let w := b * ∏ i, c i
  have hk : LSeriesSummable a 2 := (SawinAbelian.dedekind_hasSum (K:=K) (s:=2) (by norm_num)).LSeriesSummable
  have hw : LSeriesSummable w 2 := (summ (s:=2) (by norm_num) Finset.univ).LSeriesSummable
  apply LSeries.eq_of_LSeries_eventually_eq
    (hk.abscissaOfAbsConv_le.trans_lt (by simp))
    (hw.abscissaOfAbsConv_le.trans_lt (by simp)) _ hN
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hs : 1 < (x:ℂ).re := hx
  exact (SawinAbelian.dedekind_hasSum (K:=K) hs).LSeries_eq.trans
    ((identity x hs).trans (summ hs Finset.univ).LSeries_eq.symm)

theorem registered_H3 : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3_H1_R1.H3 := by
  intro K _ _ _
  dsimp only
  intro _ n ι ζ hζ m χ divides prim distinct complete p v hp
  let M := CyclotomicField (n+1) ℚ
  let : IsCyclotomicExtension {n+1} ℚ (CyclotomicField (n+1) ℚ) := by
    convert! CyclotomicField.isCyclotomicExtension (n+1) ℚ using 1
  let : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {n+1} ℚ M
  apply coefficients_of_relative_zeta (maximalRealSubfield K) K m χ _ (pow_ne_zero v hp.ne_zero)
  intro s hs
  apply cm_relative_zeta_of_odd_list n ι hζ m χ divides prim distinct _ hs
  intro i
  exact (complete _).mp ⟨i,rfl⟩

end OMA.SawinBadPrime

theorem OMA.solution : OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R1_H2_R3_H1_R1.H3 := by
  exact OMA.SawinBadPrime.registered_H3

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
