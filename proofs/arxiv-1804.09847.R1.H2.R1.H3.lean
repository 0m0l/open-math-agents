import OMAReductions.R_arxiv_1804_09847_R1_H2_R1

namespace PolyQuadRec

open OMA.S_arxiv_1804_09847 Polynomial

open scoped Classical

private lemma ringChar_ne_two {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : ringChar K ≠ 2 := by
  intro h2
  have hchar : CharP K 2 := h2 ▸ ringChar.charP K
  obtain ⟨n, _, hn⟩ := FiniteField.card K 2
  have hdvd : 2 ∣ 2 ^ (n : ℕ) := dvd_pow_self 2 n.ne_zero
  rw [← hn] at hdvd
  omega

private lemma quadraticChar_trichotomy {F : Type*} [Field F] [Fintype F] (a : F) :
    quadraticChar F a = 0 ∨ quadraticChar F a = 1 ∨ quadraticChar F a = -1 := by
  by_cases ha : a = 0
  · left; rw [ha, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy ha

private lemma geom_sum_mul_pred (q : ℕ) (hq : 1 ≤ q) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, q ^ i) * (q - 1) + 1 = q ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, add_right_comm, ih, pow_succ]
    have h1 : q ^ m + q ^ m * (q - 1) = q ^ m * (1 + (q - 1)) := by ring
    rw [h1, Nat.add_sub_of_le hq]

private lemma quadraticChar_neg_one_eq_one {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : quadraticChar K (-1) = 1 := by
  rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
    FiniteField.isSquare_neg_one_iff]
  omega

private lemma quadraticChar_norm {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (hK : ringChar K ≠ 2) (x : L) :
    quadraticChar K (Algebra.norm K x) = quadraticChar L x := by
  have hcharL : CharP L (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K L).injective (ringChar K)
  have hL : ringChar L ≠ 2 := by
    rw [ringChar.eq L (ringChar K)]
    exact hK
  have hq_odd : Fintype.card K % 2 = 1 := FiniteField.odd_card_of_char_ne_two hK
  have hq_gt : 1 < Fintype.card K := Fintype.one_lt_card
  have hexp :
      (∑ i ∈ Finset.range (Module.finrank K L), Nat.card K ^ i) * (Fintype.card K / 2) =
        Fintype.card L / 2 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K) (V := L)]
    set q := Fintype.card K
    set m := Module.finrank K L
    set S := ∑ i ∈ Finset.range m, q ^ i
    have hgeom : S * (q - 1) + 1 = q ^ m := geom_sum_mul_pred q (by omega) m
    have hq_sub : q - 1 = 2 * (q / 2) := by omega
    have hmul : 2 * (S * (q / 2)) + 1 = q ^ m := by
      calc 2 * (S * (q / 2)) + 1 = S * (2 * (q / 2)) + 1 := by ring
        _ = S * (q - 1) + 1 := by rw [← hq_sub]
        _ = q ^ m := hgeom
    omega
  have hcast : ((quadraticChar K (Algebra.norm K x) : ℤ) : L) = ((quadraticChar L x : ℤ) : L) := by
    rw [← map_intCast (algebraMap K L), quadraticChar_eq_pow_of_char_ne_two' hK,
      map_pow, FiniteField.algebraMap_norm_eq_pow_sum, ← pow_mul, hexp,
      quadraticChar_eq_pow_of_char_ne_two' hL]
  have hneg : (-1 : L) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hL
  have ha := quadraticChar_trichotomy (Algebra.norm K x)
  have hb := quadraticChar_trichotomy x
  generalize quadraticChar K (Algebra.norm K x) = a at ha hcast ⊢
  generalize quadraticChar L x = b at hb hcast ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rfl
  · exfalso; rw [Int.cast_zero, Int.cast_one] at hcast; exact zero_ne_one hcast
  · exfalso; rw [Int.cast_zero, Int.cast_neg, Int.cast_one] at hcast
    exact one_ne_zero (neg_eq_zero.mp hcast.symm)
  · exfalso; rw [Int.cast_one, Int.cast_zero] at hcast; exact one_ne_zero hcast
  · rfl
  · exfalso; rw [Int.cast_one, Int.cast_neg, Int.cast_one] at hcast; exact hneg hcast.symm
  · exfalso; rw [Int.cast_neg, Int.cast_one, Int.cast_zero] at hcast
    exact one_ne_zero (neg_eq_zero.mp hcast)
  · exfalso; rw [Int.cast_neg, Int.cast_one] at hcast; exact hneg hcast
  · rfl

private lemma residueSymbol_eq_quadraticChar {K : Type} [Field K] [Fintype K]
    (P : K[X]) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] (D : K[X]) :
    residueSymbol D P = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P D) := by
  unfold residueSymbol
  simp only [quadraticChar_apply, quadraticCharFun]
  have hzero : P ∣ D ↔ AdjoinRoot.mk P D = 0 := AdjoinRoot.mk_eq_zero.symm
  have hsq : (∃ g : K[X], P ∣ g ^ 2 - D) ↔ IsSquare (AdjoinRoot.mk P D) := by
    constructor
    · rintro ⟨g, hg⟩
      have h0 : AdjoinRoot.mk P (g ^ 2 - D) = 0 := AdjoinRoot.mk_eq_zero.mpr hg
      rw [map_sub, map_pow, sub_eq_zero, sq] at h0
      exact ⟨AdjoinRoot.mk P g, h0.symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
      refine ⟨g, AdjoinRoot.mk_eq_zero.mp ?_⟩
      rw [map_sub, map_pow, sq, ← map_mul, sub_eq_zero, hy, map_mul]
  by_cases h1 : P ∣ D
  · rw [if_pos h1, if_pos (hzero.mp h1)]
  · rw [if_neg h1, if_neg (mt hzero.mpr h1)]
    by_cases h2 : ∃ g : K[X], P ∣ g ^ 2 - D
    · rw [if_pos h2, if_pos (hsq.mp h2)]
    · rw [if_neg h2, if_neg (mt hsq.mpr h2)]

private lemma algebraMap_norm_adjoinRoot {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hP_mon : P.Monic) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] (Q : K[X]) :
    algebraMap K (AlgebraicClosure K) (Algebra.norm K (AdjoinRoot.mk P Q)) =
      ((P.aroots (AlgebraicClosure K)).map fun α => aeval α Q).prod := by
  let E := AlgebraicClosure K
  have hP_irr : Irreducible P := Fact.out
  have hP_sep : P.Separable := PerfectField.separable_of_irreducible hP_irr
  have hnodup : (P.aroots E).Nodup := nodup_roots hP_sep.map
  have : Module.Finite K (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hP_mon.ne_zero).basis
  rw [Algebra.norm_eq_prod_embeddings K E (AdjoinRoot.mk P Q)]
  let e : (AdjoinRoot P →ₐ[K] E) ≃ { x : E // x ∈ P.aroots E } :=
    AdjoinRoot.equiv E K P hP_mon.ne_zero
  have he : ∀ σ : AdjoinRoot P →ₐ[K] E, (e σ : E) = σ (AdjoinRoot.root P) := by
    intro σ
    rfl
  rw [Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk P Q)) (fun x => aeval (x : E) Q)]
  · rw [Finset.prod_mem_multiset (P.aroots E) (fun x => aeval (x : E) Q) (fun x => aeval x Q)
      (fun _ => rfl)]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  · intro σ
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply, he]

private lemma aeval_eq_prod_sub_aroots {K : Type} [Field K]
    {Q : K[X]} (hQ_mon : Q.Monic) (α : AlgebraicClosure K) :
    aeval α Q = ((Q.aroots (AlgebraicClosure K)).map fun β => α - β).prod := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  have hsplit : (Q.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
  have hprod := hsplit.eq_prod_roots_of_monic (hQ_mon.map (algebraMap K (AlgebraicClosure K)))
  conv_lhs => rw [hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  ext β
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]

private lemma multiset_map_sub_comm {E : Type*} [CommRing E] (a : E) (t : Multiset E) :
    (t.map fun β => a - β).prod = (-1 : E) ^ t.card * (t.map fun β => β - a).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih]
    rw [pow_succ]
    ring

private lemma multiset_prod_sub_swap {E : Type*} [CommRing E] (s t : Multiset E) :
    (s.map fun α => (t.map fun β => α - β).prod).prod =
      (-1 : E) ^ (s.card * t.card) * (t.map fun β => (s.map fun α => β - α).prod).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, zero_mul, pow_zero,
      one_mul]
    exact (Multiset.prod_eq_one fun x hx => by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
      rfl).symm
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih,
      multiset_map_sub_comm a t]
    have hsplit :
        (t.map fun β => (β - a) * (s.map fun α => β - α).prod).prod =
          (t.map fun β => β - a).prod *
            (t.map fun β => (s.map fun α => β - α).prod).prod := by
      clear ih
      induction t using Multiset.induction_on with
      | empty => simp
      | cons b t iht =>
        simp only [Multiset.map_cons, Multiset.prod_cons, iht]
        ring
    rw [hsplit, add_mul, one_mul, pow_add]
    ring

private lemma norm_adjoinRoot_swap {K : Type} [Field K] [Fintype K]
    {P Q : K[X]} (hP_mon : P.Monic) (hQ_mon : Q.Monic)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [Fact (Irreducible Q)] [Fintype (AdjoinRoot Q)] :
    Algebra.norm K (AdjoinRoot.mk P Q) =
      (-1 : K) ^ ((P.aroots (AlgebraicClosure K)).card * (Q.aroots (AlgebraicClosure K)).card) *
        Algebra.norm K (AdjoinRoot.mk Q P) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [map_mul, map_pow, map_neg, map_one,
    algebraMap_norm_adjoinRoot hP_mon Q, algebraMap_norm_adjoinRoot hQ_mon P]
  simp_rw [aeval_eq_prod_sub_aroots hQ_mon, aeval_eq_prod_sub_aroots hP_mon]
  exact multiset_prod_sub_swap (P.aroots (AlgebraicClosure K)) (Q.aroots (AlgebraicClosure K))

private lemma residueSymbol_comm {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {P Q : K[X]}
    (hP_mon : P.Monic) (hP_irr : Irreducible P)
    (hQ_mon : Q.Monic) (hQ_irr : Irreducible Q) :
    residueSymbol Q P = residueSymbol P Q := by
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  have : Fact (Irreducible Q) := ⟨hQ_irr⟩
  have : Module.Finite K (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hP_mon.ne_zero).basis
  have : Module.Finite K (AdjoinRoot Q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hQ_mon.ne_zero).basis
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  have : Finite (AdjoinRoot Q) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
  let : Fintype (AdjoinRoot Q) := Fintype.ofFinite (AdjoinRoot Q)
  have hK : ringChar K ≠ 2 := ringChar_ne_two hq
  rw [residueSymbol_eq_quadraticChar P Q, residueSymbol_eq_quadraticChar Q P,
    ← quadraticChar_norm hK (AdjoinRoot.mk P Q), ← quadraticChar_norm hK (AdjoinRoot.mk Q P),
    norm_adjoinRoot_swap hP_mon hQ_mon, map_mul, map_pow,
    quadraticChar_neg_one_eq_one hq, one_pow, one_mul]

private lemma residueSymbol_mul {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hP_irr : Irreducible P) (A B : K[X]) :
    residueSymbol (A * B) P = residueSymbol A P * residueSymbol B P := by
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  have : Module.Finite K (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hP_irr.ne_zero).basis
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
  rw [residueSymbol_eq_quadraticChar P (A * B), residueSymbol_eq_quadraticChar P A,
    residueSymbol_eq_quadraticChar P B, map_mul, map_mul]

private lemma residueSymbol_one {K : Type} [Field K] [Fintype K]
    {P : K[X]} (hP_irr : Irreducible P) :
    residueSymbol 1 P = 1 := by
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  have : Module.Finite K (AdjoinRoot P) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hP_irr.ne_zero).basis
  have : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
  rw [residueSymbol_eq_quadraticChar P 1, map_one, map_one]

private lemma chi_mul_left {K : Type} [Field K] [Fintype K] (A B C : K[X]) :
    chi (A * B) C = chi A C * chi B C := by
  unfold chi
  have hmem : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors C,
      residueSymbol (A * B) P = residueSymbol A P * residueSymbol B P := fun P hP =>
    residueSymbol_mul (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP) A B
  generalize UniqueFactorizationMonoid.normalizedFactors C = s at hmem ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [hmem P (Multiset.mem_cons_self P s),
      ih fun Q hQ => hmem Q (Multiset.mem_cons_of_mem hQ)]
    ring

private lemma chi_one_left {K : Type} [Field K] [Fintype K] (C : K[X]) :
    chi 1 C = 1 := by
  unfold chi
  apply Multiset.prod_eq_one
  intro z hz
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hz
  exact residueSymbol_one (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP)

private lemma chi_multiset_prod_left {K : Type} [Field K] [Fintype K]
    (s : Multiset K[X]) (B : K[X]) :
    chi s.prod B = (s.map fun P => chi P B).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.map_zero]
    exact chi_one_left B
  | cons P s ih =>
    simp only [Multiset.prod_cons, Multiset.map_cons, chi_mul_left, ih]

private lemma multiset_prod_comm {α β R : Type*} [CommMonoid R]
    (s : Multiset α) (t : Multiset β) (f : α → β → R) :
    (s.map fun a => (t.map fun b => f a b).prod).prod =
      (t.map fun b => (s.map fun a => f a b).prod).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    exact (Multiset.prod_eq_one fun x hx => by
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
      rfl).symm
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih]
    clear ih
    induction t using Multiset.induction_on with
    | empty => simp
    | cons b t iht =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [← iht]
      ac_rfl

private lemma monic_of_mem_normalizedFactors {K : Type} [Field K] {A P : K[X]}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors A) : P.Monic := by
  have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
  exact (Polynomial.normalize_eq_self_iff_monic hirr.ne_zero).mp hnorm

private lemma monic_multiset_prod {K : Type} [Field K] (s : Multiset K[X])
    (hs : ∀ P ∈ s, P.Monic) : s.prod.Monic := by
  induction s using Multiset.induction_on with
  | empty => exact Polynomial.monic_one
  | cons P s ih =>
    rw [Multiset.prod_cons]
    exact (hs P (Multiset.mem_cons_self P s)).mul
      (ih fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))

private lemma prod_normalizedFactors_of_monic {K : Type} [Field K] {A : K[X]} (hA : A.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors A).prod = A := by
  have h := UniqueFactorizationMonoid.prod_normalizedFactors hA.ne_zero
  have hprod_mon : (UniqueFactorizationMonoid.normalizedFactors A).prod.Monic :=
    monic_multiset_prod _ fun P hP => monic_of_mem_normalizedFactors hP
  exact Polynomial.eq_of_monic_of_associated hprod_mon hA h

private theorem chi_comm_of_monic {K : Type} [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) {A B : K[X]} (hA : A.Monic) (hB : B.Monic) :
    chi A B = chi B A := by
  set s := UniqueFactorizationMonoid.normalizedFactors A
  set t := UniqueFactorizationMonoid.normalizedFactors B
  have hs_prod : s.prod = A := prod_normalizedFactors_of_monic hA
  have ht_prod : t.prod = B := prod_normalizedFactors_of_monic hB
  calc chi A B
      = chi s.prod B := by rw [hs_prod]
    _ = (s.map fun P => chi P B).prod := chi_multiset_prod_left s B
    _ = (s.map fun P => (t.map fun Q => residueSymbol P Q).prod).prod := rfl
    _ = (t.map fun Q => (s.map fun P => residueSymbol P Q).prod).prod :=
        multiset_prod_comm s t residueSymbol
    _ = (t.map fun Q => (s.map fun P => residueSymbol Q P).prod).prod := by
        congr 1
        refine Multiset.map_congr rfl fun Q hQ => ?_
        congr 1
        refine Multiset.map_congr rfl fun P hP => ?_
        exact residueSymbol_comm hq (monic_of_mem_normalizedFactors hQ)
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ)
          (monic_of_mem_normalizedFactors hP)
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP)
    _ = (t.map fun Q => chi Q A).prod := rfl
    _ = chi t.prod A := (chi_multiset_prod_left t A).symm
    _ = chi B A := by rw [ht_prod]

end PolyQuadRec

theorem OMA.solution : OMA.R_arxiv_1804_09847_R1_H2_R1.H3 := by
  intro K _ _ hq A B hA hB
  exact PolyQuadRec.chi_comm_of_monic hq hA hB
