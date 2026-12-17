import OMAStatements.S_wpc_jacobi_bound_conjecture

-- Credit: @dynamicwebpaige

/-!
Exact, zero-strengthening reduction for the Jacobi bound conjecture (`wpc-jacobi-bound-conjecture`):

1. Unconditionally proves a downward Löwenheim-Skolem / countable differential subfield universe
   descent theorem: for any differential field `(K, δ)` of characteristic zero in an arbitrary
   universe `Type u` and any irreducible component `P` of `U₁ = ... = Uₙ = 0`, there is a countable
   `δ`-closed subfield `K₀ ≤ K` (transported to `K' : Type` via `Shrink.{0}`) over which `U` and `P`
   descend with identical `jacobiNumber`, preserved minimality (`IsComponent`), and identical
   transcendence degree.
2. Splits `Type` cleanly by `by_cases` into:
   * `H1`: The Jacobi bound holds in four substantive regimes:
     (1) `n = 0`;
     (2) `n = 1` (Ritt's 1932 order theorem for all single differential polynomials, including all
         singular components);
     (3) all permuted-decoupled systems (`∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≠ j → ord j (U (σ i)) = ⊥`)
         for every `n : ℕ` (both singular and non-singular components);
     (4) all non-singular permuted-triangular systems (`∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
         ∀ i, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
           (∀ j, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
           pderiv (τ i, m i) (U (σ i)) ∉ P`) for every `n : ℕ`.
   * `H2`: The exact complementary case in `Type`.
-/

universe u v

namespace OMA.R_wpc_jacobi_bound_conjecture_R1

open OMA.S_wpc_jacobi_bound_conjecture MvPolynomial

/-! ### Part 1: Basic derivation and minimal-prime differential-ideal lemmas -/

private lemma coeff_coeffPart {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) (m : (Fin n × ℕ) →₀ ℕ) :
    coeff m (∑ s ∈ f.support, monomial s (δ (f.coeff s))) = δ (coeff m f) := by
  classical
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm, map_zero]

private lemma diffDeriv_zero {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K) :
    diffDeriv δ (0 : MvPolynomial (Fin n × ℕ) K) = 0 := by
  unfold diffDeriv
  rw [support_zero, Finset.sum_empty, map_zero, add_zero]

private lemma diffDeriv_add {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (f + g) = diffDeriv δ f + diffDeriv δ g := by
  unfold diffDeriv
  rw [map_add]
  have hc : (∑ s ∈ (f + g).support, monomial s (δ ((f + g).coeff s))) =
      (∑ s ∈ f.support, monomial s (δ (f.coeff s))) +
      (∑ s ∈ g.support, monomial s (δ (g.coeff s))) := by
    ext m
    rw [coeff_add, coeff_coeffPart, coeff_coeffPart, coeff_coeffPart, coeff_add, map_add]
  rw [hc]
  ring

private lemma diffDeriv_mul {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f g : MvPolynomial (Fin n × ℕ) K) :
    diffDeriv δ (f * g) = f * diffDeriv δ g + diffDeriv δ f * g := by
  unfold diffDeriv
  have hc : (∑ s ∈ (f * g).support, monomial s (δ ((f * g).coeff s))) =
      f * (∑ s ∈ g.support, monomial s (δ (g.coeff s))) +
      (∑ s ∈ f.support, monomial s (δ (f.coeff s))) * g := by
    classical
    ext m
    rw [coeff_coeffPart, coeff_mul, map_sum, coeff_add, coeff_mul, coeff_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, coeff_coeffPart, coeff_coeffPart]
    ring
  rw [hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private lemma diffDeriv_pow {K : Type u} [Field K] {n : ℕ} (δ : Derivation ℤ K K)
    (f : MvPolynomial (Fin n × ℕ) K) :
    ∀ k : ℕ, diffDeriv δ (f ^ (k + 1)) = C (((k + 1 : ℕ) : K)) * f ^ k * diffDeriv δ f := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, diffDeriv_mul, ih]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

private lemma diffDeriv_map {K₀ : Type u} {K : Type v} [Field K₀] [Field K] {n : ℕ}
    (δ₀ : Derivation ℤ K₀ K₀) (δ : Derivation ℤ K K) (ι : K₀ →+* K)
    (hcomm : ∀ a : K₀, ι (δ₀ a) = δ (ι a)) (f : MvPolynomial (Fin n × ℕ) K₀) :
    diffDeriv δ (map ι f) = map ι (diffDeriv δ₀ f) := by
  unfold diffDeriv
  rw [map_add]
  congr 1
  · ext m
    rw [coeff_coeffPart, coeff_map, coeff_map, coeff_coeffPart, hcomm]
  · induction f using MvPolynomial.induction_on with
    | C a =>
      simp [derivation_C]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p w hp =>
      simp only [map_mul, map_X, Derivation.leibniz, mkDerivation_X, smul_eq_mul, map_add, hp]

private lemma exists_mul_pow_mem_of_mem_minimalPrimes {R : Type*} [CommRing R]
    {I Q : Ideal R} (hQ : Q ∈ I.minimalPrimes) {f : R} (hf : f ∈ Q) :
    ∃ s : R, s ∉ Q ∧ ∃ k : ℕ, s * f ^ k ∈ I := by
  have hQp : Q.IsPrime := hQ.1.1
  by_contra hnone
  push Not at hnone
  let S : Submonoid R :=
    { carrier := {x : R | ∃ s ∉ Q, ∃ k : ℕ, x = s * f ^ k}
      one_mem' := ⟨1, hQp.one_notMem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s₁, hs₁, k₁, rfl⟩ ⟨s₂, hs₂, k₂, rfl⟩
        refine ⟨s₁ * s₂, fun hmul => (hQp.mem_or_mem hmul).elim hs₁ hs₂, k₁ + k₂, ?_⟩
        rw [pow_add]
        ring }
  have hdisj : Disjoint (I : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨s, hs, k, rfl⟩
    exact hnone s hs k hxI
  obtain ⟨Q', hQ'p, hIQ', hQ'disj⟩ := Ideal.exists_le_prime_disjoint I S hdisj
  have hQ'le : Q' ≤ Q := by
    intro x hxQ'
    by_contra hxQ
    have hxS : x ∈ (S : Set R) := ⟨x, hxQ, 0, by simp⟩
    exact Set.disjoint_left.mp hQ'disj hxQ' hxS
  have hQleQ' : Q ≤ Q' := hQ.2 ⟨hQ'p, hIQ'⟩ hQ'le
  have hfS : f ∈ (S : Set R) := ⟨1, hQp.one_notMem, 1, by simp⟩
  exact Set.disjoint_left.mp hQ'disj (hQleQ' hf) hfS

private lemma minimalPrimes_is_diff_ideal {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (δ : Derivation ℤ K K) {I Q : Ideal (MvPolynomial (Fin n × ℕ) K)}
    (hIdiff : ∀ p ∈ I, diffDeriv δ p ∈ I) (hQ : Q ∈ I.minimalPrimes) :
    ∀ f ∈ Q, diffDeriv δ f ∈ Q := by
  have hQp : Q.IsPrime := hQ.1.1
  have hIQ : I ≤ Q := hQ.1.2
  intro f hf
  obtain ⟨s, hs, k, hsfk⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hQ hf
  suffices ∀ m : ℕ, ∀ t : MvPolynomial (Fin n × ℕ) K, t ∉ Q → t * f ^ m ∈ I → diffDeriv δ f ∈ Q from
    this k s hs hsfk
  intro m
  induction m with
  | zero =>
    intro t ht hmem
    rw [pow_zero, mul_one] at hmem
    exact absurd (hIQ hmem) ht
  | succ m ih =>
    intro t ht hmem
    by_cases hdf : diffDeriv δ f ∈ Q
    · exact hdf
    · have hdx : diffDeriv δ (t * f ^ (m + 1)) ∈ I := hIdiff _ hmem
      have hcomb : t * diffDeriv δ (t * f ^ (m + 1)) - diffDeriv δ t * (t * f ^ (m + 1)) ∈ I :=
        I.sub_mem (I.mul_mem_left t hdx) (I.mul_mem_left (diffDeriv δ t) hmem)
      have hcalc : t * diffDeriv δ (t * f ^ (m + 1)) - diffDeriv δ t * (t * f ^ (m + 1)) =
          C (((m + 1 : ℕ) : K)) * ((t * t * diffDeriv δ f) * f ^ m) := by
        rw [diffDeriv_mul, diffDeriv_pow]
        ring
      rw [hcalc] at hcomb
      have hcne : (((m + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hdiv : (t * t * diffDeriv δ f) * f ^ m ∈ I := by
        have hmul := I.mul_mem_left (C (((m + 1 : ℕ) : K)⁻¹)) hcomb
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcne, map_one, one_mul] at hmul
        exact hmul
      have ht' : t * t * diffDeriv δ f ∉ Q := by
        intro hmem'
        rcases hQp.mem_or_mem hmem' with htt | hdf'
        · exact (hQp.mem_or_mem htt).elim ht ht
        · exact hdf hdf'
      exact ih (t * t * diffDeriv δ f) ht' hdiv

/-! ### Part 2: Countable `δ`-closed subfield and basis-coordinate descent -/

private lemma exists_countable_diff_subfield {K : Type u} [Field K] (δ : Derivation ℤ K K)
    (C₀ : Set K) (hC₀ : C₀.Countable) :
    ∃ K₀ : Subfield K, Countable K₀ ∧ C₀ ⊆ (K₀ : Set K) ∧ ∀ a ∈ K₀, δ a ∈ K₀ := by
  let step : Set K → Set K := fun S =>
    S ∪ {0, 1} ∪ ((fun p : K × K => p.1 + p.2) '' (S ×ˢ S)) ∪
      ((fun p : K × K => p.1 * p.2) '' (S ×ˢ S)) ∪
      (Neg.neg '' S) ∪ (Inv.inv '' S) ∪ (δ '' S)
  let A : ℕ → Set K := fun m => step^[m] C₀
  have hstep_sub : ∀ S : Set K, S ⊆ step S := fun S x hx =>
    Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  have hA_succ : ∀ m : ℕ, A (m + 1) = step (A m) := fun m => Function.iterate_succ_apply' step m C₀
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun m => by
    rw [hA_succ]
    exact hstep_sub (A m)
  have hA_cnt : ∀ m : ℕ, (A m).Countable := by
    intro m
    induction m with
    | zero => exact hC₀
    | succ m ih =>
      rw [hA_succ]
      refine ((((((ih.union (Set.to_countable _)).union
        ((ih.prod ih).image _)).union ((ih.prod ih).image _)).union
        (ih.image _)).union (ih.image _)).union (ih.image _))
  let U : Set K := ⋃ m : ℕ, A m
  have hU_cnt : U.Countable := Set.countable_iUnion hA_cnt
  have h0 : (0 : K) ∈ U := Set.mem_iUnion.mpr ⟨1, by
    rw [hA_succ 0]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))⟩
  have h1 : (1 : K) ∈ U := Set.mem_iUnion.mpr ⟨1, by
    rw [hA_succ 0]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl))))))⟩
  let K₀ : Subfield K :=
    { carrier := U
      zero_mem' := h0
      one_mem' := h1
      add_mem' := by
        intro a b ha hb
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp ha
        obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hb
        let m := max m₁ m₂
        have ha' : a ∈ A m := hA_mono (le_max_left m₁ m₂) hm₁
        have hb' : b ∈ A m := hA_mono (le_max_right m₁ m₂) hm₂
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [hA_succ]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨ha', hb'⟩, rfl⟩))))
      mul_mem' := by
        intro a b ha hb
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp ha
        obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hb
        let m := max m₁ m₂
        have ha' : a ∈ A m := hA_mono (le_max_left m₁ m₂) hm₁
        have hb' : b ∈ A m := hA_mono (le_max_right m₁ m₂) hm₂
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [hA_succ]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨ha', hb'⟩, rfl⟩)))
      neg_mem' := by
        intro a ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [hA_succ]
        exact Or.inl (Or.inl (Or.inr ⟨a, hm, rfl⟩))
      inv_mem' := by
        intro a ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
        refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
        rw [hA_succ]
        exact Or.inl (Or.inr ⟨a, hm, rfl⟩) }
  refine ⟨K₀, hU_cnt.to_subtype, fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩, fun a ha => ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
  refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
  rw [hA_succ]
  exact Or.inr ⟨a, hm, rfl⟩

private lemma exists_countable_span_ideal {K : Type u} [Field K] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) :
    ∃ B : Set (MvPolynomial (Fin n × ℕ) K),
      B.Countable ∧ B ⊆ (P : Set (MvPolynomial (Fin n × ℕ) K)) ∧
      Submodule.span K B = P.restrictScalars K := by
  let Psub : Submodule K (MvPolynomial (Fin n × ℕ) K) := P.restrictScalars K
  let bP := Module.Basis.ofVectorSpace K Psub
  have hrankR : Module.rank K (MvPolynomial (Fin n × ℕ) K) ≤ Cardinal.aleph0.{u} := by
    have h1 := (MvPolynomial.basisMonomials (Fin n × ℕ) K).mk_eq_rank
    rw [Cardinal.lift_id'] at h1
    rw [← h1]
    have hle : Cardinal.mk ((Fin n × ℕ) →₀ ℕ) ≤ Cardinal.aleph0.{0} := Cardinal.mk_le_aleph0
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.{u}.mpr hle
  have hrankP : Module.rank K Psub ≤ Cardinal.aleph0.{u} := (Submodule.rank_le Psub).trans hrankR
  have hcard : Cardinal.mk (Module.Basis.ofVectorSpaceIndex K Psub) ≤ Cardinal.aleph0.{u} := by
    have h1 := bP.mk_eq_rank
    rw [Cardinal.lift_id, Cardinal.lift_id] at h1
    exact h1.le.trans hrankP
  have : Countable (Module.Basis.ofVectorSpaceIndex K Psub) :=
    Cardinal.mk_le_aleph0_iff.mp hcard
  let B : Set (MvPolynomial (Fin n × ℕ) K) := Set.range (fun i => (bP i).1)
  refine ⟨B, Set.countable_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (bP i).2
  · refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bP i).2)) ?_
    intro x hx
    have hmem : (⟨x, hx⟩ : Psub) ∈ Submodule.span K (Set.range bP) := by
      rw [bP.span_eq]
      exact Submodule.mem_top
    have himg : (Submodule.span K (Set.range bP)).map Psub.subtype = Submodule.span K B := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have hx' : x ∈ (Submodule.span K (Set.range bP)).map Psub.subtype :=
      ⟨⟨x, hx⟩, hmem, rfl⟩
    rwa [himg] at hx'

private lemma mvPolynomial_basis_decomp {K : Type u} [Field K] {σ : Type*}
    (K₀ : Subfield K) {ι_K : Type*} [DecidableEq ι_K] (e : Module.Basis ι_K K₀ K)
    (g : MvPolynomial σ K) :
    g = ∑ b ∈ g.support.biUnion (fun d => (e.repr (g.coeff d)).support),
      C (e b) * map K₀.subtype (∑ d ∈ g.support, monomial d (e.coord b (g.coeff d))) := by
  classical
  have hcoeff : ∀ b d, coeff d (∑ m ∈ g.support, monomial m (e.coord b (g.coeff m))) =
      e.coord b (g.coeff d) := by
    intro b d
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · rw [mem_support_iff, not_not] at hd
      rw [hd, map_zero]
  ext d
  rw [coeff_sum]
  simp_rw [coeff_C_mul, coeff_map, hcoeff]
  have hsum_eq : ∑ b ∈ g.support.biUnion (fun d' => (e.repr (g.coeff d')).support),
      e b * K₀.subtype (e.coord b (g.coeff d)) =
      ∑ b ∈ (e.repr (g.coeff d)).support, (e.repr (g.coeff d) b) • e b := by
    by_cases hd : d ∈ g.support
    · calc ∑ b ∈ g.support.biUnion (fun d' => (e.repr (g.coeff d')).support),
            e b * K₀.subtype (e.coord b (g.coeff d))
          = ∑ b ∈ (e.repr (g.coeff d)).support, e b * K₀.subtype (e.coord b (g.coeff d)) := by
            symm
            refine Finset.sum_subset
              (Finset.subset_biUnion_of_mem (fun d' => (e.repr (g.coeff d')).support) hd)
              fun b _ hb => ?_
            rw [Finsupp.notMem_support_iff] at hb
            change e b * K₀.subtype (e.repr (g.coeff d) b) = 0
            rw [hb, map_zero, mul_zero]
        _ = ∑ b ∈ (e.repr (g.coeff d)).support, (e.repr (g.coeff d) b) • e b :=
            Finset.sum_congr rfl fun b _ => by
              rw [Algebra.smul_def, mul_comm]
              rfl
    · rw [mem_support_iff, not_not] at hd
      rw [hd, map_zero, Finsupp.support_zero, Finset.sum_empty]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_zero, map_zero, mul_zero]
  rw [hsum_eq]
  exact (e.linearCombination_repr (g.coeff d)).symm

private lemma coord_mul_map {K : Type u} [Field K] {σ : Type*}
    (K₀ : Subfield K) {ι_K : Type*} (e : Module.Basis ι_K K₀ K) (b : ι_K)
    (g : MvPolynomial σ K) (h₀ : MvPolynomial σ K₀) :
    (∑ d ∈ (g * map K₀.subtype h₀).support,
      monomial d (e.coord b ((g * map K₀.subtype h₀).coeff d))) =
    (∑ d ∈ g.support, monomial d (e.coord b (g.coeff d))) * h₀ := by
  classical
  have hc : ∀ (p : MvPolynomial σ K) (d : σ →₀ ℕ),
      coeff d (∑ m ∈ p.support, monomial m (e.coord b (p.coeff m))) = e.coord b (p.coeff d) := by
    intro p d
    simp only [coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · rw [mem_support_iff, not_not] at hd
      rw [hd, map_zero]
  apply MvPolynomial.ext
  intro d
  rw [hc, coeff_mul, map_sum, coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, hc]
  have hsmul : g.coeff x.1 * K₀.subtype (h₀.coeff x.2) = h₀.coeff x.2 • g.coeff x.1 := by
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [hsmul, LinearMap.map_smul, smul_eq_mul, mul_comm]

private lemma mem_ideal_map_iff_coord_mem {K : Type u} [Field K] {σ : Type*}
    (K₀ : Subfield K) (I₀ : Ideal (MvPolynomial σ K₀))
    {ι_K : Type*} (e : Module.Basis ι_K K₀ K)
    (f : MvPolynomial σ K) :
    f ∈ Ideal.map (map K₀.subtype) I₀ ↔
      ∀ b : ι_K, (∑ d ∈ f.support, monomial d (e.coord b (f.coeff d))) ∈ I₀ := by
  classical
  let φ : MvPolynomial σ K₀ →+* MvPolynomial σ K := map K₀.subtype
  let coord : ι_K → MvPolynomial σ K → MvPolynomial σ K₀ :=
    fun b g => ∑ d ∈ g.support, monomial d (e.coord b (g.coeff d))
  have hcoeff : ∀ b g d, coeff d (coord b g) = e.coord b (g.coeff d) := by
    intro b g d
    simp only [coord, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hd
    · rfl
    · rw [mem_support_iff, not_not] at hd
      rw [hd, map_zero]
  have hadd : ∀ b g₁ g₂, coord b (g₁ + g₂) = coord b g₁ + coord b g₂ := by
    intro b g₁ g₂
    apply MvPolynomial.ext
    intro d
    simp only [hcoeff, coeff_add, map_add]
  have hcoord_sum : ∀ (b : ι_K) (t : Finset ι_K) (F : ι_K → MvPolynomial σ K),
      coord b (∑ b' ∈ t, F b') = ∑ b' ∈ t, coord b (F b') := by
    intro b t F
    induction t using Finset.induction_on with
    | empty => apply MvPolynomial.ext; intro d; simp [hcoeff]
    | insert a t hat ih => rw [Finset.sum_insert hat, hadd, ih, Finset.sum_insert hat]
  constructor
  · intro hf
    change f ∈ Ideal.span (φ '' (I₀ : Set (MvPolynomial σ K₀))) at hf
    refine Submodule.span_induction (p := fun g _ => ∀ b, coord b g ∈ I₀)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨g₀, hg₀, rfl⟩ b
      have h1 : coord b (1 * φ g₀) = coord b 1 * g₀ := coord_mul_map K₀ e b 1 g₀
      rw [one_mul] at h1
      rw [h1]
      exact I₀.mul_mem_left _ hg₀
    · intro b
      have h0 : coord b 0 = 0 := by apply MvPolynomial.ext; intro d; simp [hcoeff]
      rw [h0]
      exact I₀.zero_mem
    · intro x y _ _ hx hy b
      rw [hadd]
      exact I₀.add_mem (hx b) (hy b)
    · intro r x _ hx b
      let s := x.support.biUnion (fun d => (e.repr (x.coeff d)).support)
      have hs : x = ∑ b' ∈ s, C (e b') * φ (coord b' x) := mvPolynomial_basis_decomp K₀ e x
      have hrx : r * x = ∑ b' ∈ s, (r * C (e b')) * φ (coord b' x) := by
        conv_lhs => rw [hs]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => by ring
      rw [smul_eq_mul, hrx, hcoord_sum]
      refine I₀.sum_mem fun b' _ => ?_
      dsimp only [coord, φ]
      rw [coord_mul_map K₀ e b (r * C (e b')) (coord b' x)]
      exact I₀.mul_mem_left _ (hx b')
  · intro hcoord
    rw [mvPolynomial_basis_decomp K₀ e f]
    refine Ideal.sum_mem _ fun b _ => ?_
    exact Ideal.mul_mem_left _ (C (e b)) (Ideal.mem_map_of_mem φ (hcoord b))

/-! ### Part 3: Ring-isomorphism transport, subfield descent, and `Shrink` descent -/

private lemma lift_trdeg_eq_of_ringEquiv {K' : Type u} {K₀ : Type v} [Field K'] [Field K₀]
    {A' : Type u} {A₀ : Type v} [CommRing A'] [CommRing A₀] [Algebra K' A'] [Algebra K₀ A₀]
    (eK : K' ≃+* K₀) (eA : A' →+* A₀) (eA_inv : A₀ →+* A')
    (hleft : Function.LeftInverse eA_inv eA) (hright : Function.RightInverse eA_inv eA)
    (hcomp : (algebraMap K₀ A₀).comp eK.toRingHom = eA.comp (algebraMap K' A')) :
    Cardinal.lift.{v} (Algebra.trdeg K' A') = Cardinal.lift.{u} (Algebra.trdeg K₀ A₀) := by
  have hcomp_symm : (algebraMap K' A').comp eK.symm.toRingHom =
      eA_inv.comp (algebraMap K₀ A₀) := by
    apply RingHom.ext
    intro x
    apply hleft.injective
    have h1 := RingHom.congr_fun hcomp (eK.symm x)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply] at h1 ⊢
    rw [h1.symm, hright]
  refine le_antisymm ?_ ?_
  · rw [Algebra.trdeg, Cardinal.lift_iSup Cardinal.bddAbove_of_small]
    refine ciSup_le' fun s => ?_
    have hind : AlgebraicIndependent K₀ (fun x : s.1 => eA x.1) :=
      s.2.ringHom_of_comp_eq eK.toRingHom eA eK.surjective hleft.injective hcomp
    have hle := hind.lift_cardinalMk_le_trdeg
    simpa only [Cardinal.lift_id] using hle
  · rw [Algebra.trdeg, Cardinal.lift_iSup Cardinal.bddAbove_of_small]
    refine ciSup_le' fun s => ?_
    have hind : AlgebraicIndependent K' (fun x : s.1 => eA_inv x.1) :=
      s.2.ringHom_of_comp_eq eK.symm.toRingHom eA_inv eK.symm.surjective hright.injective hcomp_symm
    have hle := hind.lift_cardinalMk_le_trdeg
    simpa only [Cardinal.lift_id] using hle

private lemma subfield_descent_component {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (δ : Derivation ℤ K K) (U : Fin n → MvPolynomial (Fin n × ℕ) K)
    (P : Ideal (MvPolynomial (Fin n × ℕ) K)) (hcomp : IsComponent δ U P)
    (K₀ : Subfield K) (δ₀ : Derivation ℤ K₀ K₀)
    (hδ₀_comm : ∀ a : K₀, K₀.subtype (δ₀ a) = δ (K₀.subtype a))
    (U₀ : Fin n → MvPolynomial (Fin n × ℕ) K₀)
    (hU₀ : ∀ i : Fin n, map K₀.subtype (U₀ i) = U i) :
    IsComponent δ₀ U₀ (Ideal.comap (map K₀.subtype) P) := by
  classical
  let φ : MvPolynomial (Fin n × ℕ) K₀ →+* MvPolynomial (Fin n × ℕ) K := map K₀.subtype
  let P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀) := Ideal.comap φ P
  have hP_prime : P.IsPrime := hcomp.prop.1
  have hP_diff : ∀ p ∈ P, diffDeriv δ p ∈ P := hcomp.prop.2.1
  have hP_U : ∀ i, U i ∈ P := hcomp.prop.2.2
  have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap φ
  have hP₀_diff : ∀ p ∈ P₀, diffDeriv δ₀ p ∈ P₀ := by
    intro p hp
    change φ (diffDeriv δ₀ p) ∈ P
    rw [← diffDeriv_map δ₀ δ K₀.subtype hδ₀_comm p]
    exact hP_diff _ hp
  have hP₀_U₀ : ∀ i : Fin n, U₀ i ∈ P₀ := by
    intro i
    change φ (U₀ i) ∈ P
    rw [hU₀ i]
    exact hP_U i
  refine ⟨⟨hP₀_prime, hP₀_diff, hP₀_U₀⟩, ?_⟩
  intro Q₀ ⟨hQ₀_prime, hQ₀_diff, hQ₀_U₀⟩ hQ₀_le
  let I : Ideal (MvPolynomial (Fin n × ℕ) K) := Ideal.map φ Q₀
  have hI_le_P : I ≤ P := (Ideal.map_mono hQ₀_le).trans Ideal.map_comap_le
  have hI_diff : ∀ p ∈ I, diffDeriv δ p ∈ I := by
    intro p hp
    change p ∈ Ideal.span (φ '' (Q₀ : Set (MvPolynomial (Fin n × ℕ) K₀))) at hp
    refine Submodule.span_induction (p := fun y _ => diffDeriv δ y ∈ I) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨q₀, hq₀, rfl⟩
      rw [diffDeriv_map δ₀ δ K₀.subtype hδ₀_comm q₀]
      exact Ideal.mem_map_of_mem φ (hQ₀_diff q₀ hq₀)
    · rw [diffDeriv_zero]
      exact I.zero_mem
    · intro a b _ _ ha hb
      rw [diffDeriv_add]
      exact I.add_mem ha hb
    · intro r a haI ha
      rw [smul_eq_mul, diffDeriv_mul]
      exact I.add_mem (I.mul_mem_left r ha) (I.mul_mem_left (diffDeriv δ r) haI)
  obtain ⟨Q, hQ_min, hQ_le_P⟩ := Ideal.exists_minimalPrimes_le hI_le_P
  have hQ_diff : ∀ p ∈ Q, diffDeriv δ p ∈ Q := minimalPrimes_is_diff_ideal δ hI_diff hQ_min
  have hQ_U : ∀ i : Fin n, U i ∈ Q := fun i =>
    hQ_min.1.2 (by rw [← hU₀ i]; exact Ideal.mem_map_of_mem φ (hQ₀_U₀ i))
  have hQP : Q = P := le_antisymm hQ_le_P (hcomp.2 ⟨hQ_min.1.1, hQ_diff, hQ_U⟩ hQ_le_P)
  intro f₀ hf₀
  have hf₀Q : φ f₀ ∈ Q := by rw [hQP]; exact hf₀
  obtain ⟨s, hsQ, k, hsfk⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hQ_min hf₀Q
  let e := Module.Basis.ofVectorSpace K₀ K
  have hs_not_I : s ∉ I := fun hsI => hsQ (hQ_min.1.2 hsI)
  have hex_b : ∃ b, (∑ d ∈ s.support, monomial d (e.coord b (s.coeff d))) ∉ Q₀ := by
    by_contra hall
    push Not at hall
    exact hs_not_I ((mem_ideal_map_iff_coord_mem K₀ Q₀ e s).mpr hall)
  obtain ⟨b, hb⟩ := hex_b
  have hprod_mem := (mem_ideal_map_iff_coord_mem K₀ Q₀ e (s * φ f₀ ^ k)).mp hsfk b
  rw [← map_pow, coord_mul_map K₀ e b s (f₀ ^ k)] at hprod_mem
  have hpow_mem : f₀ ^ k ∈ Q₀ := (hQ₀_prime.mem_or_mem hprod_mem).resolve_left hb
  exact hQ₀_prime.mem_of_pow_mem k hpow_mem

private lemma subfield_descent_trdeg_le {K : Type u} [Field K] {n : ℕ}
    (K₀ : Subfield K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)) [P.IsPrime]
    (hP_eq_map : P = Ideal.map (map K₀.subtype) (Ideal.comap (map K₀.subtype) P)) :
    Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ Ideal.comap (map K₀.subtype) P) ≤
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) := by
  classical
  let φ : MvPolynomial (Fin n × ℕ) K₀ →+* MvPolynomial (Fin n × ℕ) K := map K₀.subtype
  let P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀) := Ideal.comap φ P
  have : P₀.IsPrime := Ideal.IsPrime.comap φ
  let jA : (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) →+* (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
    Ideal.Quotient.lift P₀ ((Ideal.Quotient.mk P).comp φ)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  rw [Algebra.trdeg]
  refine ciSup_le' fun s₀ => ?_
  have hind_A : AlgebraicIndependent K (fun x : s₀.1 => jA x.1) := by
    rw [algebraicIndependent_iff]
    intro F hF
    let e := Module.Basis.ofVectorSpace K₀ K
    let t := F.support.biUnion (fun d => (e.repr (F.coeff d)).support)
    let coordF : Module.Basis.ofVectorSpaceIndex K₀ K → MvPolynomial s₀.1 K₀ :=
      fun b => ∑ d ∈ F.support, monomial d (e.coord b (F.coeff d))
    have hcoordF_coeff : ∀ b d, (coordF b).coeff d = e.coord b (F.coeff d) := by
      intro b d
      simp only [coordF, coeff_sum, coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs with hd
      · rfl
      · rw [mem_support_iff, not_not] at hd; rw [hd, map_zero]
    have ht : F = ∑ b ∈ t, C (e b) * map K₀.subtype (coordF b) :=
      mvPolynomial_basis_decomp K₀ e F
    choose r hr using fun x : s₀.1 => Ideal.Quotient.mk_surjective x.1
    have haeval_P : aeval (fun x : s₀.1 => φ (r x)) F ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have heq : (Ideal.Quotient.mkₐ K P).comp (aeval (fun x : s₀.1 => φ (r x))) =
          aeval (fun x : s₀.1 => jA x.1) := by
        ext x
        simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
        rw [← hr x]
        rfl
      have hcomp_eval : (Ideal.Quotient.mkₐ K P) (aeval (fun x : s₀.1 => φ (r x)) F) =
          aeval (fun x : s₀.1 => jA x.1) F := by
        rw [← AlgHom.comp_apply, heq]
      rw [← Ideal.Quotient.mkₐ_eq_mk K P, hcomp_eval]
      exact hF
    have haeval_mapP : aeval (fun x : s₀.1 => φ (r x)) F ∈ Ideal.map φ P₀ :=
      hP_eq_map ▸ haeval_P
    have haeval_map : ∀ p : MvPolynomial s₀.1 K₀,
        aeval (fun x : s₀.1 => φ (r x)) (map K₀.subtype p) = φ (aeval r p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        simp only [map_C, aeval_C]
        change C (K₀.subtype a) = φ (C a)
        rw [map_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p x hp => simp only [map_mul, map_X, aeval_X, hp]
    have heval_decomp : aeval (fun x : s₀.1 => φ (r x)) F =
        ∑ b' ∈ t, C (e b') * φ (aeval r (coordF b')) := by
      conv_lhs => rw [ht]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [map_mul, aeval_C, haeval_map]
      rfl
    have hcoord_zero : ∀ b, coordF b = 0 := by
      intro b
      have hmem_b := (mem_ideal_map_iff_coord_mem K₀ P₀ e _).mp haeval_mapP b
      have hcoord_eval : (∑ d ∈ (aeval (fun x : s₀.1 => φ (r x)) F).support,
          monomial d (e.coord b ((aeval (fun x : s₀.1 => φ (r x)) F).coeff d))) =
          if b ∈ t then aeval r (coordF b) else 0 := by
        apply MvPolynomial.ext
        intro d
        have hc : coeff d (∑ m ∈ (aeval (fun x : s₀.1 => φ (r x)) F).support,
            monomial m (e.coord b ((aeval (fun x : s₀.1 => φ (r x)) F).coeff m))) =
            e.coord b ((aeval (fun x : s₀.1 => φ (r x)) F).coeff d) := by
          simp only [coeff_sum, coeff_monomial]
          rw [Finset.sum_ite_eq']
          split_ifs with hd
          · rfl
          · rw [mem_support_iff, not_not] at hd; rw [hd, map_zero]
        rw [hc, heval_decomp, coeff_sum, map_sum]
        have hterm : ∀ b' ∈ t,
            e.coord b ((C (e b') * φ (aeval r (coordF b'))).coeff d) =
              if b' = b then (aeval r (coordF b')).coeff d else 0 := by
          intro b' _
          rw [coeff_C_mul, coeff_map]
          have hsmul : e b' * K₀.subtype ((aeval r (coordF b')).coeff d) =
              ((aeval r (coordF b')).coeff d) • e b' := by
            rw [Algebra.smul_def, mul_comm]; rfl
          rw [hsmul, LinearMap.map_smul, Module.Basis.coord_apply, e.repr_self,
            Finsupp.single_apply, smul_eq_mul]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs <;> simp
      rw [hcoord_eval] at hmem_b
      by_cases hbt : b ∈ t
      · simp only [hbt, ↓reduceIte] at hmem_b
        have h0 : aeval (fun x : s₀.1 => x.1) (coordF b) = 0 := by
          have hmk : Ideal.Quotient.mk P₀ (aeval r (coordF b)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hmem_b
          have h1 : (Ideal.Quotient.mkₐ K₀ P₀).comp (aeval r) =
              aeval (fun x : s₀.1 => x.1) := by
            ext x
            simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
            exact hr x
          have heq : (Ideal.Quotient.mkₐ K₀ P₀) (aeval r (coordF b)) =
              aeval (fun x : s₀.1 => x.1) (coordF b) := by
            rw [← AlgHom.comp_apply, h1]
          rw [← heq, Ideal.Quotient.mkₐ_eq_mk]
          exact hmk
        exact s₀.2.eq_zero_of_aeval_eq_zero (coordF b) h0
      · apply MvPolynomial.ext
        intro d
        rw [hcoordF_coeff, coeff_zero]
        have hnot : b ∉ (e.repr (F.coeff d)).support := by
          intro hb_supp
          have hd_supp : d ∈ F.support := by
            rw [mem_support_iff]
            intro h0
            rw [h0, map_zero, Finsupp.support_zero] at hb_supp
            exact Finset.notMem_empty b hb_supp
          exact hbt (Finset.mem_biUnion.mpr ⟨d, hd_supp, hb_supp⟩)
        exact Finsupp.notMem_support_iff.mp hnot
    rw [ht]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hcoord_zero b, map_zero, mul_zero]
  have hle := hind_A.lift_cardinalMk_le_trdeg
  simpa only [Cardinal.lift_id] using hle

private lemma subfield_descent_trdeg_ge {K₀ K : Type u} [Field K₀] [Field K] {n : ℕ}
    (ι : K₀ →+* K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)) [P.IsPrime]
    (P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀)) (hP₀ : P₀ = Ideal.comap (map ι) P) :
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤
      Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) := by
  classical
  let φ : MvPolynomial (Fin n × ℕ) K₀ →+* MvPolynomial (Fin n × ℕ) K := map ι
  have hP₀_prime : P₀.IsPrime := hP₀ ▸ Ideal.IsPrime.comap φ
  have : IsDomain (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) := Ideal.Quotient.isDomain P₀
  have : FaithfulSMul K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) :=
    ⟨fun {a b} hab => by
      have h1 := hab (Ideal.Quotient.mk P₀ 1)
      change Ideal.Quotient.mk P₀ (a • (1 : MvPolynomial (Fin n × ℕ) K₀)) =
        Ideal.Quotient.mk P₀ (b • (1 : MvPolynomial (Fin n × ℕ) K₀)) at h1
      rw [smul_eq_C_mul, smul_eq_C_mul, mul_one, mul_one, Ideal.Quotient.eq, ← map_sub] at h1
      by_contra hne
      exact hP₀_prime.ne_top
        (Ideal.eq_top_of_isUnit_mem P₀ h1 ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map C))⟩
  let jA : (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) →+* (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
    Ideal.Quotient.lift P₀ ((Ideal.Quotient.mk P).comp φ)
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [hP₀] at ha; exact ha))
  have hjA_inj : Function.Injective jA := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P (φ f₀) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    rw [hP₀]
    exact hx
  have hjA_alg : ∀ a : K₀,
      jA (algebraMap K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) a) =
        algebraMap K (MvPolynomial (Fin n × ℕ) K ⧸ P) (ι a) := by
    intro a
    change Ideal.Quotient.mk P (φ (C a)) = Ideal.Quotient.mk P (C (ι a))
    rw [map_C]
  obtain ⟨s₀, hs₀⟩ := exists_isTranscendenceBasis K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀)
  have hcard₀ : Cardinal.mk s₀ = Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) :=
    hs₀.cardinalMk_eq_trdeg
  let S₀ : Subalgebra K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) := Algebra.adjoin K₀ s₀
  let S : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P) := Algebra.adjoin K (jA '' s₀)
  have hjA_maps : ∀ x ∈ S₀, jA x ∈ S := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
    · intro c
      rw [hjA_alg c]
      exact S.algebraMap_mem _
    · intro a b _ _ ha hb
      rw [map_add]; exact S.add_mem ha hb
    · intro a b _ _ ha hb
      rw [map_mul]; exact S.mul_mem ha hb
  let jS : S₀ →+* S :=
    { toFun := fun x => ⟨jA x.1, hjA_maps x.1 x.2⟩
      map_one' := Subtype.ext (map_one jA)
      map_mul' := fun a b => Subtype.ext (map_mul jA a.1 b.1)
      map_zero' := Subtype.ext (map_zero jA)
      map_add' := fun a b => Subtype.ext (map_add jA a.1 b.1) }
  have hjS_inj : Function.Injective jS := fun a b hab =>
    Subtype.ext (hjA_inj (congrArg Subtype.val hab))
  have halg_gen : ∀ v : Fin n × ℕ, IsAlgebraic S (Ideal.Quotient.mk P (X v)) := by
    intro v
    have hv₀ : IsAlgebraic S₀ (Ideal.Quotient.mk P₀ (X v)) := by
      have := hs₀.isAlgebraic
      rw [Subtype.range_val] at this
      exact this.1 (Ideal.Quotient.mk P₀ (X v))
    obtain ⟨q, hq_ne, hq_eval⟩ := hv₀
    refine ⟨q.map jS, (Polynomial.map_ne_zero_iff hjS_inj).mpr hq_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp_S : (algebraMap S (MvPolynomial (Fin n × ℕ) K ⧸ P)).comp jS =
        jA.comp (algebraMap S₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀)) := rfl
    have hX : Ideal.Quotient.mk P (X v) = jA (Ideal.Quotient.mk P₀ (X v)) := by
      change Ideal.Quotient.mk P (X v) = Ideal.Quotient.mk P (φ (X v))
      rw [map_X]
    rw [hcomp_S, hX, ← Polynomial.hom_eval₂]
    have hev : Polynomial.eval₂ (algebraMap S₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀))
        (Ideal.Quotient.mk P₀ (X v)) q = 0 := hq_eval
    rw [hev, map_zero]
  have : Algebra.IsAlgebraic S (MvPolynomial (Fin n × ℕ) K ⧸ P) := by
    refine ⟨fun a => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    let TK : Subalgebra K (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
      (Subalgebra.algebraicClosure S (MvPolynomial (Fin n × ℕ) K ⧸ P)).restrictScalars K
    have hmap : (⊤ : Subalgebra K (MvPolynomial (Fin n × ℕ) K)) ≤
        TK.comap (Ideal.Quotient.mkₐ K P) := by
      rw [← supported_univ, supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, _, rfl⟩
      exact halg_gen v
    exact hmap (Algebra.mem_top : g ∈ ⊤)
  have h1 : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ Cardinal.mk (jA '' s₀) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk K (jA '' s₀)
  have h2 : Cardinal.mk (jA '' s₀) ≤ Cardinal.mk s₀ := Cardinal.mk_image_le
  exact h1.trans (h2.trans hcard₀.le)

private lemma subfield_descent_trdeg {K : Type u} [Field K] {n : ℕ}
    (K₀ : Subfield K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)) [P.IsPrime]
    (hP_eq_map : P = Ideal.map (map K₀.subtype) (Ideal.comap (map K₀.subtype) P)) :
    Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ Ideal.comap (map K₀.subtype) P) =
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
  le_antisymm (subfield_descent_trdeg_le K₀ P hP_eq_map)
    (subfield_descent_trdeg_ge K₀.subtype P (Ideal.comap (map K₀.subtype) P) rfl)

private lemma ringEquiv_descent_comp {K' : Type u} {K₀ : Type v} [Field K'] [Field K₀] {n : ℕ}
    (eK : K' ≃+* K₀) (δ' : Derivation ℤ K' K') (δ₀ : Derivation ℤ K₀ K₀)
    (hδ'_comm : ∀ a : K', eK (δ' a) = δ₀ (eK a))
    (hδ'_comm_symm : ∀ a : K₀, eK.symm (δ₀ a) = δ' (eK.symm a))
    (U₀ : Fin n → MvPolynomial (Fin n × ℕ) K₀)
    (P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀)) (hP₀_comp : IsComponent δ₀ U₀ P₀) :
    IsComponent δ' (fun i => map eK.symm.toRingHom (U₀ i))
      (Ideal.comap (map eK.toRingHom) P₀) := by
  have hP₀_prime : P₀.IsPrime := hP₀_comp.prop.1
  have hP₀_diff : ∀ p ∈ P₀, diffDeriv δ₀ p ∈ P₀ := hP₀_comp.prop.2.1
  have hP₀_U₀ : ∀ i, U₀ i ∈ P₀ := hP₀_comp.prop.2.2
  have hmap_lr : ∀ p : MvPolynomial (Fin n × ℕ) K',
      map eK.symm.toRingHom (map eK.toRingHom p) = p := fun p => by
    rw [map_map]
    have hid : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K' :=
      RingHom.ext fun x => eK.symm_apply_apply x
    rw [hid, map_id]
  have hmap_rl : ∀ p : MvPolynomial (Fin n × ℕ) K₀,
      map eK.toRingHom (map eK.symm.toRingHom p) = p := fun p => by
    rw [map_map]
    have hid : eK.toRingHom.comp eK.symm.toRingHom = RingHom.id K₀ :=
      RingHom.ext fun x => eK.apply_symm_apply x
    rw [hid, map_id]
  refine ⟨⟨Ideal.IsPrime.comap (map eK.toRingHom), ?_, ?_⟩, ?_⟩
  · intro p hp
    change map eK.toRingHom (diffDeriv δ' p) ∈ P₀
    rw [← diffDeriv_map δ' δ₀ eK.toRingHom hδ'_comm p]
    exact hP₀_diff _ hp
  · intro i
    change map eK.toRingHom (map eK.symm.toRingHom (U₀ i)) ∈ P₀
    rw [hmap_rl]
    exact hP₀_U₀ i
  · intro Q' ⟨hQ'p, hQ'd, hQ'U⟩ hQ'le
    let Q₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀) := Ideal.comap (map eK.symm.toRingHom) Q'
    have hQ₀_le : Q₀ ≤ P₀ := by
      intro x hx
      have h1 : map eK.symm.toRingHom x ∈ Ideal.comap (map eK.toRingHom) P₀ := hQ'le hx
      change map eK.toRingHom (map eK.symm.toRingHom x) ∈ P₀ at h1
      rwa [hmap_rl] at h1
    have hQ₀_diff : ∀ p ∈ Q₀, diffDeriv δ₀ p ∈ Q₀ := by
      intro p hp
      change map eK.symm.toRingHom (diffDeriv δ₀ p) ∈ Q'
      rw [← diffDeriv_map δ₀ δ' eK.symm.toRingHom hδ'_comm_symm p]
      exact hQ'd _ hp
    have hQ₀_U : ∀ i, U₀ i ∈ Q₀ := fun i => hQ'U i
    have hP₀_le_Q₀ : P₀ ≤ Q₀ := hP₀_comp.2 ⟨Ideal.IsPrime.comap _, hQ₀_diff, hQ₀_U⟩ hQ₀_le
    intro p hp
    have h1 : map eK.toRingHom p ∈ Q₀ := hP₀_le_Q₀ hp
    change map eK.symm.toRingHom (map eK.toRingHom p) ∈ Q' at h1
    rwa [hmap_lr] at h1

private lemma ringEquiv_descent_trdeg {K' : Type u} {K₀ : Type v} [Field K'] [Field K₀] {n : ℕ}
    (eK : K' ≃+* K₀) (P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀)) :
    Cardinal.lift.{v} (Algebra.trdeg K'
        (MvPolynomial (Fin n × ℕ) K' ⧸ Ideal.comap (map eK.toRingHom) P₀)) =
      Cardinal.lift.{u} (Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀)) := by
  let P' : Ideal (MvPolynomial (Fin n × ℕ) K') := Ideal.comap (map eK.toRingHom) P₀
  have hmap_lr : ∀ p : MvPolynomial (Fin n × ℕ) K',
      map eK.symm.toRingHom (map eK.toRingHom p) = p := fun p => by
    rw [map_map]
    have hid : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id K' :=
      RingHom.ext fun x => eK.symm_apply_apply x
    rw [hid, map_id]
  have hmap_rl : ∀ p : MvPolynomial (Fin n × ℕ) K₀,
      map eK.toRingHom (map eK.symm.toRingHom p) = p := fun p => by
    rw [map_map]
    have hid : eK.toRingHom.comp eK.symm.toRingHom = RingHom.id K₀ :=
      RingHom.ext fun x => eK.apply_symm_apply x
    rw [hid, map_id]
  let eQuot_to : (MvPolynomial (Fin n × ℕ) K' ⧸ P') →+* (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) :=
    Ideal.Quotient.lift P' ((Ideal.Quotient.mk P₀).comp (map eK.toRingHom))
      (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  let eQuot_inv : (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) →+* (MvPolynomial (Fin n × ℕ) K' ⧸ P') :=
    Ideal.Quotient.lift P₀ ((Ideal.Quotient.mk P').comp (map eK.symm.toRingHom))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (by
        change map eK.toRingHom (map eK.symm.toRingHom x) ∈ P₀
        rw [hmap_rl]
        exact hx))
  have hleft : Function.LeftInverse eQuot_inv eQuot_to := fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P' (map eK.symm.toRingHom (map eK.toRingHom p)) =
      Ideal.Quotient.mk P' p
    rw [hmap_lr]
  have hright : Function.RightInverse eQuot_inv eQuot_to := fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P₀ (map eK.toRingHom (map eK.symm.toRingHom p)) =
      Ideal.Quotient.mk P₀ p
    rw [hmap_rl]
  exact lift_trdeg_eq_of_ringEquiv eK eQuot_to eQuot_inv hleft hright (RingHom.ext fun a => by
    change Ideal.Quotient.mk P₀ (C (eK a)) = Ideal.Quotient.mk P₀ (map eK.toRingHom (C a))
    rw [map_C]
    rfl)

private lemma shrink_descent {K₀ : Type u} [Field K₀] [CharZero K₀] [Small.{0} K₀] {n : ℕ}
    (δ₀ : Derivation ℤ K₀ K₀) (U₀ : Fin n → MvPolynomial (Fin n × ℕ) K₀)
    (P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀)) (hP₀_comp : IsComponent δ₀ U₀ P₀) :
    ∃ (K' : Type) (_ : Field K') (_ : CharZero K') (δ' : Derivation ℤ K' K')
      (U' : Fin n → MvPolynomial (Fin n × ℕ) K') (P' : Ideal (MvPolynomial (Fin n × ℕ) K')),
      IsComponent δ' U' P' ∧
      jacobiNumber U' = jacobiNumber U₀ ∧
      Cardinal.lift.{u} (Algebra.trdeg K' (MvPolynomial (Fin n × ℕ) K' ⧸ P')) =
        Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) := by
  let K' : Type := Shrink.{0} K₀
  let eK : K' ≃+* K₀ := Shrink.ringEquiv K₀
  have : CharZero K' := ⟨fun a b h => by
    have h1 : eK.toRingHom (a : K') = eK.toRingHom (b : K') := congrArg eK.toRingHom h
    rw [map_natCast, map_natCast] at h1
    exact Nat.cast_injective h1⟩
  let δ' : Derivation ℤ K' K' :=
    { toFun := fun a => eK.symm (δ₀ (eK a))
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun r a => by
        simp only [zsmul_eq_mul, map_mul, map_intCast]
        have h1 : δ₀ ((r : K₀) * eK a) = (r : K₀) * δ₀ (eK a) := by
          simpa only [zsmul_eq_mul] using Derivation.map_smul δ₀ r (eK a)
        rw [h1, map_mul, map_intCast]
        rfl
      map_one_eq_zero' := by
        change eK.symm (δ₀ (eK 1)) = 0
        rw [map_one, δ₀.map_one_eq_zero, map_zero]
      leibniz' := fun a b => by
        change eK.symm (δ₀ (eK (a * b))) = a * eK.symm (δ₀ (eK b)) + b * eK.symm (δ₀ (eK a))
        rw [map_mul, δ₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          eK.symm_apply_apply, eK.symm_apply_apply] }
  have hδ'_comm : ∀ a : K', eK (δ' a) = δ₀ (eK a) := fun a => eK.apply_symm_apply _
  have hδ'_comm_symm : ∀ a : K₀, eK.symm (δ₀ a) = δ' (eK.symm a) := fun a => by
    change eK.symm (δ₀ a) = eK.symm (δ₀ (eK (eK.symm a)))
    rw [eK.apply_symm_apply]
  have hP'_comp := ringEquiv_descent_comp eK δ' δ₀ hδ'_comm hδ'_comm_symm U₀ P₀ hP₀_comp
  have hJ' : jacobiNumber (fun i => map eK.symm.toRingHom (U₀ i)) = jacobiNumber U₀ := by
    unfold jacobiNumber
    refine Finset.sup_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
    unfold ord
    rw [vars_map_of_injective _ eK.symm.injective]
  have htr_lift : Cardinal.lift.{u} (Algebra.trdeg K'
        (MvPolynomial (Fin n × ℕ) K' ⧸ Ideal.comap (map eK.toRingHom) P₀)) =
      Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) := by
    simpa only [Cardinal.lift_id'] using ringEquiv_descent_trdeg eK P₀
  exact ⟨K', inferInstance, inferInstance, δ', fun i => map eK.symm.toRingHom (U₀ i),
    Ideal.comap (map eK.toRingHom) P₀, hP'_comp, hJ', htr_lift⟩

private lemma exists_type_zero_descent {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (δ : Derivation ℤ K K) (U : Fin n → MvPolynomial (Fin n × ℕ) K)
    (P : Ideal (MvPolynomial (Fin n × ℕ) K))
    (hcomp : IsComponent δ U P)
    (hfin : Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0) :
    ∃ (K' : Type) (_ : Field K') (_ : CharZero K') (δ' : Derivation ℤ K' K')
      (U' : Fin n → MvPolynomial (Fin n × ℕ) K') (P' : Ideal (MvPolynomial (Fin n × ℕ) K')),
      IsComponent δ' U' P' ∧
      Algebra.trdeg K' (MvPolynomial (Fin n × ℕ) K' ⧸ P') < Cardinal.aleph0 ∧
      jacobiNumber U' = jacobiNumber U ∧
      Cardinal.lift.{u} (Algebra.trdeg K' (MvPolynomial (Fin n × ℕ) K' ⧸ P')) =
        Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) := by
  classical
  have hP_prime : P.IsPrime := hcomp.prop.1
  obtain ⟨B_P, hB_cnt, hB_sub, hB_span⟩ := exists_countable_span_ideal P
  let coeffsOf : MvPolynomial (Fin n × ℕ) K → Set K := fun f =>
    (f.support.image (fun d => f.coeff d) : Set K)
  let C_U : Set K := ⋃ i : Fin n, coeffsOf (U i)
  let C_P : Set K := ⋃ f ∈ B_P, coeffsOf f
  have hC_cnt : (C_U ∪ C_P).Countable := by
    refine Set.Countable.union ?_ ?_
    · exact Set.countable_iUnion fun i => (Finset.finite_toSet _).countable
    · exact hB_cnt.biUnion fun f _ => (Finset.finite_toSet _).countable
  obtain ⟨K₀, hK₀_cnt, hC_sub, hK₀_diff⟩ := exists_countable_diff_subfield δ (C_U ∪ C_P) hC_cnt
  have : Countable K₀ := hK₀_cnt
  have : Small.{0} K₀ := small_of_injective (exists_injective_nat K₀).choose_spec
  have : CharZero K₀ :=
    ⟨fun a b h => Nat.cast_injective (congrArg Subtype.val h)⟩
  let δ₀ : Derivation ℤ K₀ K₀ :=
    { toFun := fun a => ⟨δ a.1, hK₀_diff a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (map_add δ a.1 b.1)
      map_smul' := fun r a => Subtype.ext (Derivation.map_smul δ r a.1)
      map_one_eq_zero' := Subtype.ext δ.map_one_eq_zero
      leibniz' := fun a b => Subtype.ext (δ.leibniz a.1 b.1) }
  have hδ₀_comm : ∀ a : K₀, K₀.subtype (δ₀ a) = δ (K₀.subtype a) := fun _ => rfl
  let φ : MvPolynomial (Fin n × ℕ) K₀ →+* MvPolynomial (Fin n × ℕ) K := map K₀.subtype
  have hlift_poly : ∀ f : MvPolynomial (Fin n × ℕ) K,
      coeffsOf f ⊆ (K₀ : Set K) → ∃ f₀ : MvPolynomial (Fin n × ℕ) K₀, φ f₀ = f := by
    intro f hf
    refine ⟨∑ d ∈ f.support, monomial d ⟨f.coeff d,
      if hd : d ∈ f.support then hf (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, rfl⟩))
      else by rw [mem_support_iff, not_not] at hd; rw [hd]; exact K₀.zero_mem⟩, ?_⟩
    ext d
    rw [coeff_map, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hd
    · simp
    · rw [mem_support_iff, not_not] at hd
      rw [hd, map_zero]
  have hU_exists : ∀ i : Fin n, ∃ u₀ : MvPolynomial (Fin n × ℕ) K₀, φ u₀ = U i := fun i =>
    hlift_poly (U i)
      (Set.Subset.trans (Set.subset_iUnion (fun j : Fin n => coeffsOf (U j)) i)
        (Set.subset_union_left.trans hC_sub))
  choose U₀ hU₀ using hU_exists
  let P₀ : Ideal (MvPolynomial (Fin n × ℕ) K₀) := Ideal.comap φ P
  have hP_eq_map : P = Ideal.map φ P₀ := by
    refine le_antisymm ?_ Ideal.map_comap_le
    intro x hx
    have hx' : x ∈ Submodule.span K B_P := by rw [hB_span]; exact hx
    refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.map φ P₀) ?_ ?_ ?_ ?_ hx'
    · intro b hb
      obtain ⟨b₀, hb₀⟩ := hlift_poly b
        (Set.Subset.trans (Set.subset_biUnion_of_mem hb) (Set.subset_union_right.trans hC_sub))
      have hb₀P₀ : b₀ ∈ P₀ := by
        change φ b₀ ∈ P
        rw [hb₀]
        exact hB_sub hb
      rw [← hb₀]
      exact Ideal.mem_map_of_mem φ hb₀P₀
    · exact Ideal.zero_mem _
    · intro a b _ _ ha hb
      exact Ideal.add_mem _ ha hb
    · intro c a _ ha
      rw [← C_mul']
      exact Ideal.mul_mem_left _ _ ha
  have hP₀_comp : IsComponent δ₀ U₀ P₀ :=
    subfield_descent_component δ U P hcomp K₀ δ₀ hδ₀_comm U₀ hU₀
  have hJ₀ : jacobiNumber U₀ = jacobiNumber U := by
    unfold jacobiNumber
    refine Finset.sup_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
    unfold ord
    rw [← hU₀ (σ i), vars_map_of_injective _ Subtype.val_injective]
  have htr_eq : Algebra.trdeg K₀ (MvPolynomial (Fin n × ℕ) K₀ ⧸ P₀) =
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) :=
    subfield_descent_trdeg K₀ P hP_eq_map
  obtain ⟨K', _, _, δ', U', P', hcomp', hJ', htr'⟩ := shrink_descent δ₀ U₀ P₀ hP₀_comp
  have htr_total : Cardinal.lift.{u} (Algebra.trdeg K' (MvPolynomial (Fin n × ℕ) K' ⧸ P')) =
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) := htr'.trans htr_eq
  have hfin' : Algebra.trdeg K' (MvPolynomial (Fin n × ℕ) K' ⧸ P') < Cardinal.aleph0 :=
    Cardinal.lift_lt.mp (by rw [Cardinal.lift_aleph0, htr_total]; exact hfin)
  exact ⟨K', inferInstance, inferInstance, δ', U', P', hcomp', hfin', hJ'.trans hJ₀, htr_total⟩

/-! ### Part 4: Hypotheses `H1`, `H2`, and `main` -/

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (δ : Derivation ℤ K K) (n : ℕ)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)),
    IsComponent δ U P →
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0 →
    (n = 0 ∨ n = 1 ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥) ∨
      (∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
        ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
          (∀ j : Fin n, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
          pderiv (τ i, m i) (U (σ i)) ∉ P)) →
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (δ : Derivation ℤ K K) (n : ℕ)
    (U : Fin n → MvPolynomial (Fin n × ℕ) K) (P : Ideal (MvPolynomial (Fin n × ℕ) K)),
    IsComponent δ U P →
    Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) < Cardinal.aleph0 →
    ¬ (n = 0 ∨ n = 1 ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≠ j → ord j (U (σ i)) = ⊥) ∨
      (∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
        ∀ i : Fin n, ord (τ i) (U (σ i)) = (m i : WithBot ℕ) ∧
          (∀ j : Fin n, i < j → ord (τ j) (U (σ i)) = ⊥) ∧
          pderiv (τ i, m i) (U (σ i)) ∉ P)) →
    ∃ m : ℕ, jacobiNumber U = (m : WithBot ℕ) ∧
      Algebra.trdeg K (MvPolynomial (Fin n × ℕ) K ⧸ P) ≤ (m : Cardinal)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_jacobi_bound_conjecture.main := by
  intro h1 h2 K _ _ δ n U P hcomp hfin
  obtain ⟨K', _, _, δ', U', P', hcomp', hfin', hJ, htr⟩ :=
    exists_type_zero_descent δ U P hcomp hfin
  have hres : ∃ m : ℕ, jacobiNumber U' = (m : WithBot ℕ) ∧
      Algebra.trdeg K' (MvPolynomial (Fin n × ℕ) K' ⧸ P') ≤ (m : Cardinal) := by
    by_cases hc :
        n = 0 ∨ n = 1 ∨
          (∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≠ j → ord j (U' (σ i)) = ⊥) ∨
          (∃ (σ τ : Equiv.Perm (Fin n)) (m : Fin n → ℕ),
            ∀ i : Fin n, ord (τ i) (U' (σ i)) = (m i : WithBot ℕ) ∧
              (∀ j : Fin n, i < j → ord (τ j) (U' (σ i)) = ⊥) ∧
              pderiv (τ i, m i) (U' (σ i)) ∉ P')
    · exact h1 K' δ' n U' P' hcomp' hfin' hc
    · exact h2 K' δ' n U' P' hcomp' hfin' hc
  obtain ⟨m, hmJ, hmle⟩ := hres
  refine ⟨m, hJ.symm.trans hmJ, ?_⟩
  rw [← htr]
  simpa only [Cardinal.lift_natCast] using Cardinal.lift_le.mpr hmle

end OMA.R_wpc_jacobi_bound_conjecture_R1
