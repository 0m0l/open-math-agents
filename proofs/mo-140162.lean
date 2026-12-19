import OMAStatements.S_mo_140162

-- Problem: A refinement of Lehmer's conjecture?
-- Upstream: formal-conjectures statements/mo-140162.lean:0 (declaration OMA.S_mo_140162.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)

open Polynomial NumberField
open scoped BigOperators NumberField

universe u v

namespace OMA.Mo140162Counterexample

noncomputable section

-- For n = p - 1, the base polynomial takes the value p at 1.
-- Substituting X^n makes every nonzero residue modulo p a root.
private def base {R : Type*} [CommRing R] (n : ℕ) : R[X] :=
  (∑ i ∈ Finset.range n, X ^ i) + 1

private def candidate {R : Type*} [CommRing R] (n : ℕ) : R[X] :=
  (base n).comp (X ^ n)

private lemma base_identity {R : Type*} [CommRing R] (n : ℕ) :
    (base n : R[X]) * (X - 1) = X ^ n + X - 2 := by
  rw [base, add_mul, geom_sum_mul]
  ring

private lemma eval_base {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (base n : R[X]).eval x = (∑ i ∈ Finset.range n, x ^ i) + 1 := by
  simp [base, eval_finsetSum]

private lemma eval_base_one {R : Type*} [CommRing R] (n : ℕ) :
    (base n : R[X]).eval 1 = (n : R) + 1 := by
  simp [eval_base]

private lemma map_base {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (base n : R[X]).map f = base n := by
  simp [base, Polynomial.map_sum]

private lemma map_candidate {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (candidate n : R[X]).map f = candidate n := by
  simp [candidate, map_comp, map_base]

private lemma base_monic {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 < n) :
    (base n : R[X]).Monic := by
  have h : (X ^ n + (X - 2) : R[X]).Monic := by
    apply monic_X_pow_add
    refine (degree_sub_le _ _).trans_lt ?_
    apply max_lt
    · simpa using hn
    · exact degree_C_le.trans_lt (by simpa using (show 0 < n by omega))
  have hh := congrArg leadingCoeff (base_identity (R := R) n)
  rw [leadingCoeff_mul_monic (show (X - 1 : R[X]).Monic by simpa using monic_X_sub_C (1 : R))] at hh
  exact hh.trans (by convert h.leadingCoeff using 2; ring)

private lemma candidate_monic {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 < n) :
    (candidate n : R[X]).Monic :=
  (base_monic hn).comp (monic_X_pow n) (by simpa using (show n ≠ 0 by omega))

private lemma candidate_const {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) :
    (candidate n : R[X]).coeff 0 = 2 := by
  rw [coeff_zero_eq_eval_zero, candidate, eval_comp, eval_pow, eval_X, zero_pow hn.ne',
    eval_base]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ']
  simp [zero_pow]
  ring

private lemma norm_gt_one_of_root {n : ℕ} {z : ℂ} (hz : (base n : ℂ[X]).IsRoot z) :
    1 < ‖z‖ := by
  by_contra! h
  have hpow : ‖z ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  have he := congrArg (eval z : ℂ[X] → ℂ) (base_identity (R := ℂ) n)
  simp [IsRoot.def.mp hz] at he
  have hadd : z ^ n + z = 2 := sub_eq_zero.mp he.symm
  have hre := congrArg Complex.re hadd
  norm_num [Complex.add_re] at hre
  have hrez : z.re ≤ ‖z‖ := Complex.re_le_norm _
  have hrep : (z ^ n).re ≤ ‖z ^ n‖ := Complex.re_le_norm _
  have hzn : ‖z‖ = 1 := by linarith
  have hzr : ‖z‖ ≤ z.re := by linarith
  have hz1 : z = 1 := by
    have hEq := (RCLike.norm_le_re_iff_eq_norm (K := ℂ)).mp hzr
    simpa [hzn] using hEq
  rw [hz1, IsRoot.def, eval_base_one] at hz
  exact (show (n : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n) hz

private lemma candidate_norm_gt_one {n : ℕ} {z : ℂ}
    (hz : (candidate n : ℂ[X]).IsRoot z) : 1 < ‖z‖ := by
  have hh : (base n : ℂ[X]).IsRoot (z ^ n) := by
    simpa [IsRoot.def, candidate, eval_comp] using hz
  have hh' := norm_gt_one_of_root hh
  rw [norm_pow] at hh'
  contrapose! hh'
  exact pow_le_one₀ (norm_nonneg _) hh'

-- A nonconstant factor has constant term of absolute value greater than one.
-- The argument also appears in Ringeling, Example 2.1, for a different family.
private lemma abs_const_gt_one_of_dvd {n : ℕ} (_hnpos : 1 < n) {g : ℤ[X]} (hg : g.Monic)
    (hd : 0 < g.natDegree) (hdvd : g ∣ candidate n) : 1 < |g.coeff 0| := by
  let G := g.map (Int.castRingHom ℂ)
  have hG : G.Monic := hg.map _
  have hs : G.Splits := IsAlgClosed.splits _
  have hroots : G.roots ≠ 0 := by
    apply Multiset.card_pos.mp
    rw [← hs.natDegree_eq_card_roots, hg.natDegree_map]
    exact hd
  have he := hs.coeff_zero_eq_prod_roots_of_monic hG
  have hn := congrArg norm he
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hn
  have hprod : 1 < (G.roots.map (fun z : ℂ ↦ ‖z‖)).prod := by
    simpa using Multiset.prod_map_lt_prod_map hroots (fun _ ↦ (1 : ℝ)) (fun z ↦ ‖z‖)
      (fun _ _ ↦ zero_lt_one) (fun z hz ↦ by
        apply candidate_norm_gt_one (n := n)
        have hh : G ∣ (candidate n : ℂ[X]) := by
          simpa [G, map_candidate] using (Polynomial.map_dvd (Int.castRingHom ℂ) hdvd)
        exact ((mem_roots hG.ne_zero).mp hz).dvd hh)
  change 1 < (G.roots.map (normHom : ℂ →*₀ ℝ)).prod at hprod
  rw [← map_multiset_prod (normHom : ℂ →*₀ ℝ)] at hprod
  change 1 < ‖G.roots.prod‖ at hprod
  rw [← hn] at hprod
  have hc : ‖G.coeff 0‖ = (|g.coeff 0| : ℝ) := by simp [G, Complex.norm_intCast]
  rw [hc] at hprod
  exact_mod_cast hprod

private lemma candidate_irreducible {n : ℕ} (hn : 1 < n) :
    Irreducible (candidate n : ℤ[X]) := by
  rw [(candidate_monic hn).irreducible_iff_natDegree]
  refine ⟨?_, ?_⟩
  · intro h
    have hh := congrArg (fun f : ℤ[X] ↦ f.coeff 0) h
    simp [candidate_const (show 0 < n by omega)] at hh
  · intro f g hf hg hfg
    by_contra! h
    have h₁ := abs_const_gt_one_of_dvd hn hf (Nat.pos_of_ne_zero h.1) (hfg ▸ dvd_mul_right f g)
    have h₂ := abs_const_gt_one_of_dvd hn hg (Nat.pos_of_ne_zero h.2) (hfg ▸ dvd_mul_left g f)
    have hh := congrArg (fun r : ℤ[X] ↦ |r.coeff 0|) hfg
    simp only [mul_coeff_zero, abs_mul, candidate_const (show 0 < n by omega),
      abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide)] at hh
    nlinarith


private lemma zmod_pair {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ((p - 1 : ℕ) : ZMod p) = -1 ∧ (2 : ZMod p) ≠ 0 := by
  constructor
  · rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  · intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)

-- In characteristic p, X * base (p - 1) is Y^(p-1) + Y for Y = X - 1.
private lemma base_separable {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (base (p - 1) : (ZMod p)[X]).Separable := by
  obtain ⟨hcast, htwo⟩ := zmod_pair hp
  let Y : (ZMod p)[X] := X - 1
  let T := Y ^ (p - 2)
  let g := Y ^ (p - 1) + Y
  have hY : Y ≠ 0 := by
    change X - 1 ≠ (0 : (ZMod p)[X])
    simpa using (monic_X_sub_C (1 : ZMod p)).ne_zero
  have hg : X * (base (p - 1) : (ZMod p)[X]) = g := by
    apply mul_right_cancel₀ hY
    calc
      X * base (p - 1) * Y = X ^ p + X ^ 2 - 2 * X := by
        rw [mul_assoc, show Y = X - 1 from rfl, base_identity]
        have hh : X * (X : (ZMod p)[X]) ^ (p - 1) = X ^ p := by
          rw [← pow_succ', show p - 1 + 1 = p by omega]
        rw [mul_sub, mul_add, hh]
        ring
      _ = g * Y := by
        change X ^ p + X ^ 2 - 2 * X = ((X - 1) ^ (p - 1) + (X - 1)) * (X - 1)
        rw [add_mul, ← pow_succ, show p - 1 + 1 = p by omega, sub_pow_char (p := p) _ _, one_pow]
        ring
  have hder : derivative g = 1 - T := by
    simp [g, Y, T, derivative_pow, show p - 1 - 1 = p - 2 by omega, hcast]
    ring
  have hg' : g = Y * (T + 1) := by
    dsimp only [g, T]
    rw [mul_add, mul_one, ← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hgsep : g.Separable := by
    rw [separable_def, hder]
    let b : (ZMod p)[X] := C (2 : ZMod p)⁻¹
    refine ⟨b * Y ^ (p - 3), b * (T + 2), ?_⟩
    have ht : Y ^ (p - 3) * Y = T := by
      dsimp only [T]
      rw [← pow_succ, show p - 3 + 1 = p - 2 by omega]
    calc
      _ = b * (T * (T + 1) + (T + 2) * (1 - T)) := by
        rw [hg', mul_assoc b, ← mul_assoc (Y ^ (p - 3)), ht]
        ring
      _ = b * C 2 := by rw [show C (2 : ZMod p) = 2 by exact map_ofNat C 2]; ring
      _ = 1 := by simp [b, ← map_mul, htwo]
  rw [← hg] at hgsep
  exact hgsep.of_mul_right

private lemma candidate_separable {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (candidate (p - 1) : (ZMod p)[X]).Separable := by
  obtain ⟨hcast, htwo⟩ := zmod_pair hp
  have h₁ := (separable_def _ |>.mp (base_separable hp)).map (compRingHom (X ^ (p - 1)))
  have h₂ : IsCoprime (candidate (p - 1) : (ZMod p)[X]) X := by
    apply IsCoprime.symm
    apply (prime_X (R := ZMod p)).irreducible.coprime_iff_not_dvd.mpr
    rwa [X_dvd_iff, candidate_const (by omega)]
  rw [separable_def, candidate, derivative_comp, derivative_X_pow, hcast]
  apply IsCoprime.mul_right
  · simpa [candidate] using (h₂.pow_right (n := p - 1 - 1)).neg_right
  · exact h₁

private lemma candidate_root_mod {p : ℕ} [Fact p.Prime] (hp : 2 < p) {a : ZMod p}
    (ha : a ≠ 0) : (candidate (p - 1) : (ZMod p)[X]).IsRoot a := by
  have hf := ZMod.pow_card_sub_one_eq_one ha
  simp [IsRoot.def, candidate, eval_comp, hf, eval_base_one, (zmod_pair hp).1]


-- A prime containing the conductor above p would kill the derivative at the generator,
-- which contradicts separability of the reduced minimal polynomial.
private lemma prime_not_dvd_exponent {K : Type*} [Field K] [NumberField K]
    (x : RingOfIntegers K) (hx : Algebra.adjoin ℚ {algebraMap (RingOfIntegers K) K x} = ⊤)
    {p : ℕ} [Fact p.Prime]
    (hs : ((minpoly ℤ x).map (Int.castRingHom (ZMod p))).Separable) :
    ¬ p ∣ RingOfIntegers.exponent x := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : I.IsMaximal := hI
  rw [RingOfIntegers.not_dvd_exponent_iff, codisjoint_comm,
    ← (Ideal.isMaximal_def.mp hI).not_le_iff_codisjoint]
  intro hle
  obtain ⟨P, hP, hprime, hunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral I (conductor ℤ x) hle
  let : P.IsPrime := hprime
  let r := Ideal.Quotient.mk P
  let i : ℤ →+* RingOfIntegers K ⧸ P := r.comp (algebraMap ℤ (RingOfIntegers K))
  have hi : ∀ a ∈ I, i a = 0 := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change a ∈ P.comap (algebraMap ℤ (RingOfIntegers K))
    rwa [hunder]
  let e : ZMod p →+* RingOfIntegers K ⧸ P :=
    (Ideal.Quotient.lift I i hi).comp (Int.quotientSpanNatEquivZMod p).symm
  have he : e.comp (Int.castRingHom (ZMod p)) = i := Subsingleton.elim _ _
  have hder : aeval x (derivative (minpoly ℤ x)) ∈ conductor ℤ x := by
    apply Ideal.mul_le_right (I := differentIdeal ℤ (RingOfIntegers K))
    rw [mul_comm, conductor_mul_differentIdeal ℤ ℚ K x hx]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hred (f : ℤ[X]) :
      eval₂ e (r x) (f.map (Int.castRingHom (ZMod p))) = r (aeval x f) := by
    rw [eval₂_map, he, aeval_def, hom_eval₂]
  have hroot : eval₂ e (r x) ((minpoly ℤ x).map (Int.castRingHom (ZMod p))) = 0 := by
    rw [hred, minpoly.aeval, map_zero]
  have hn := hs.eval₂_derivative_ne_zero e hroot
  rw [derivative_map, hred] at hn
  exact hn (Ideal.Quotient.eq_zero_iff_mem.mpr (hP hder))

private lemma unramified_many_primes {K : Type*} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (hp : 2 < p) (x : RingOfIntegers K)
    (hx : Algebra.adjoin ℚ {algebraMap (RingOfIntegers K) K x} = ⊤)
    (hm : minpoly ℤ x = candidate (p - 1)) :
    (∀ P ∈ S_mo_140162.primesAbove K p, P.ramificationIdx ℤ = 1) ∧
    p - 1 ≤ ({P ∈ S_mo_140162.primesAbove K p | P.inertiaDeg ℤ = 1} :
      Set (Ideal (RingOfIntegers K))).ncard := by
  classical
  let F := (minpoly ℤ x).map (Int.castRingHom (ZMod p))
  have hF : F = candidate (p - 1) := by dsimp [F]; rw [hm, map_candidate]
  have hs : F.Separable := hF ▸ candidate_separable hp
  have hnd := prime_not_dvd_exponent x hx hs
  let e := Ideal.primesOverSpanEquivMonicFactorsMod hnd
  have hram (Q : RingOfIntegers.monicFactorsMod x p) :
      (e.symm Q : Ideal (RingOfIntegers K)).ramificationIdx ℤ = 1 := by
    rw [Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' hnd Q.prop]
    have hQ := (Polynomial.mem_normalizedFactors_iff hs.ne_zero).mp (Multiset.mem_toFinset.mp Q.prop)
    apply multiplicity_eq_of_dvd_of_not_dvd (by simpa using hQ.2.2)
    exact not_pow_dvd_of_emultiplicity_lt
      ((emultiplicity_le_one_of_separable hQ.1.not_isUnit hs).trans_lt (by decide : (1 : ℕ∞) < 2))
  refine ⟨?_, ?_⟩
  · intro P hP
    have h := hram (e ⟨P,hP⟩)
    rwa [Equiv.symm_apply_apply] at h
  · let Q (a : (ZMod p)ˣ) : RingOfIntegers.monicFactorsMod x p :=
      ⟨X - C (a : ZMod p), Multiset.mem_toFinset.mpr <|
        (Polynomial.mem_normalizedFactors_iff hs.ne_zero).mpr
          ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr
            (hF ▸ candidate_root_mod hp (Units.ne_zero a))⟩⟩
    let T : Set (Ideal (RingOfIntegers K)) :=
      {P ∈ S_mo_140162.primesAbove K p | P.inertiaDeg ℤ = 1}
    let j (a : (ZMod p)ˣ) : T := ⟨e.symm (Q a),
      (e.symm (Q a)).prop, by
        rw [Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hnd (Q a).prop]
        exact natDegree_X_sub_C _⟩
    have hinj : Function.Injective j := by
      intro a b hab
      have hj : e.symm (Q a) = e.symm (Q b) := Subtype.ext (congrArg (fun y : T ↦ (y : Ideal (RingOfIntegers K))) hab)
      apply Units.ext
      have hc := congrArg (fun q : RingOfIntegers.monicFactorsMod x p ↦ q.val.coeff 0)
        (e.symm.injective hj)
      simpa [Q] using hc
    have hT : T.Finite := by
      apply Set.Finite.subset _ (show T ⊆ S_mo_140162.primesAbove K p from fun _ h ↦ h.1)
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
    let : Finite T := hT
    have hh := Nat.card_le_card_of_injective j hinj
    rwa [Nat.card_eq_fintype_card, ZMod.card_units, Nat.card_coe_set_eq] at hh


private lemma root_of_minpoly {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} {x : K}
    (h : minpoly ℚ x = (candidate n : ℤ[X]).map (algebraMap ℤ ℚ)) :
    aeval x (candidate n : ℤ[X]) = 0 := by
  rw [← aeval_map_algebraMap ℚ, ← h, minpoly.aeval]

private lemma arch_norm_gt_one {K : Type*} [Field K] {n : ℕ} {x : K}
    (hx : aeval x (candidate n : ℤ[X]) = 0) (w : InfinitePlace K) :
    1 < w x := by
  rw [← InfinitePlace.norm_embedding_eq]
  apply candidate_norm_gt_one (n := n)
  rw [IsRoot.def, ← map_candidate (Int.castRingHom ℂ) n, eval_map]
  simpa [aeval_algHom_apply, aeval_def] using congrArg w.embedding hx

-- The finite places contribute one, and the product of the archimedean norms is two.
private lemma generator_height {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 1 < n) (b : PowerBasis ℚ K)
    (hm : minpoly ℚ b.gen = (candidate n : ℤ[X]).map (algebraMap ℤ ℚ))
    (hi : IsIntegral ℤ b.gen) :
    Height.logHeight₁ b.gen = Real.log 2 := by
  classical
  let x : RingOfIntegers K := ⟨b.gen, hi⟩
  have hxi : algebraMap (RingOfIntegers K) K x = b.gen := rfl
  have hfin (w : FinitePlace K) : w b.gen ≤ 1 := by
    rw [← hxi, ← NumberField.FinitePlace.norm_embedding_eq]
    exact NumberField.FinitePlace.norm_le_one K w.maximalIdeal x
  rw [Height.logHeight₁_eq_log_mulHeight₁, NumberField.mulHeight₁_eq]
  simp only [fun w : InfinitePlace K ↦ max_eq_left (arch_norm_gt_one (root_of_minpoly hm) w).le,
    fun w : FinitePlace K ↦ max_eq_right (hfin w), finprod_one, mul_one,
    InfinitePlace.prod_eq_abs_norm, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,
    coeff_map, candidate_const (show 0 < n by omega), abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  norm_num

private lemma integral_generator {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 1 < n) {x : K}
    (hm : minpoly ℚ x = (candidate n : ℤ[X]).map (algebraMap ℤ ℚ)) :
    IsIntegral ℤ x :=
  ⟨candidate n, candidate_monic hn, root_of_minpoly hm⟩

private lemma int_minpoly_generator {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (b : PowerBasis ℚ K)
    (hm : minpoly ℚ b.gen = (candidate n : ℤ[X]).map (algebraMap ℤ ℚ))
    (hi : IsIntegral ℤ b.gen) :
    minpoly ℤ (⟨b.gen, hi⟩ : RingOfIntegers K) = candidate n := by
  let x : RingOfIntegers K := ⟨b.gen, hi⟩
  change minpoly ℤ x = candidate n
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ K x.isIntegral]
  exact hm


open S_mo_140162

private lemma no_uniform_bound :
    ¬ (type_of% @OMA.S_mo_140162.main.{u,v}) := by
  classical
  rintro ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * Real.log 2 / c))
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have hp3 : 2 < p := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hn : 1 < p - 1 := by omega
  let F := (candidate (p - 1) : ℤ[X]).map (algebraMap ℤ ℚ)
  have hmono : F.Monic := (candidate_monic hn).map _
  let : Fact (Irreducible F) := ⟨((candidate_monic hn).irreducible_iff_irreducible_map_fraction_map).mp
    (candidate_irreducible hn)⟩
  let E := AdjoinRoot F
  let B : PowerBasis ℚ E := AdjoinRoot.powerBasis hmono.ne_zero
  let : NumberField E := ⟨⟩
  -- The statement allows two independent universes for its equal-degree fields.
  let K := ULift.{u} E
  let L := ULift.{v} E
  let ek : E ≃ₐ[ℚ] K := ULift.algEquiv.symm
  let el : E ≃ₐ[ℚ] L := ULift.algEquiv.symm
  let : NumberField K := {
    to_charZero := ⟨fun a b hab ↦ Nat.cast_injective (R := E) (by simpa using congrArg ek.symm hab)⟩
    to_finiteDimensional := Module.Finite.of_injective ek.symm.toLinearMap ek.symm.injective }
  let : NumberField L := {
    to_charZero := ⟨fun a b hab ↦ Nat.cast_injective (R := E) (by simpa using congrArg el.symm hab)⟩
    to_finiteDimensional := Module.Finite.of_injective el.symm.toLinearMap el.symm.injective }
  let bk := B.map ek
  let bl := B.map el
  have hm : minpoly ℚ B.gen = F := AdjoinRoot.minpoly_powerBasis_gen_of_monic hmono
  have hk : minpoly ℚ bk.gen = F := (minpoly.algEquiv_eq ek B.gen).trans hm
  have hl : minpoly ℚ bl.gen = F := (minpoly.algEquiv_eq el B.gen).trans hm
  let θ : RingOfIntegers K := ⟨bk.gen, integral_generator hn hk⟩
  have hθ : minpoly ℤ θ = candidate (p - 1) := int_minpoly_generator bk hk _
  obtain ⟨hunram, hcount⟩ := unramified_many_primes hp3 θ bk.adjoin_gen_eq_top hθ
  have hheight := generator_height hn bl hl (integral_generator hn hl)
  let w : InfinitePlace L := Classical.arbitrary _
  have hw := arch_norm_gt_one (root_of_minpoly hl) w
  have hne : bl.gen ≠ 0 := by
    intro hz
    exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 by norm_num)) (by simpa [hz] using hw)
  have ht (m : ℕ) (hm : 0 < m) : bl.gen ^ m ≠ 1 := by
    intro he
    have hh := congrArg w he
    rw [map_pow, map_one] at hh
    exact (one_lt_pow₀ hw hm.ne').ne' hh
  let e : K ≃+* L := (ek.symm.trans el).toRingEquiv
  let : Algebra K L := e.toRingHom.toAlgebra
  have hKL : Module.finrank K L = 1 := by
    rw [← Module.finrank_self K]
    exact (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl K) e (by ext a; rfl)).symm
  let S : Finset ℕ := {p}
  have hS : S.Nonempty := Finset.singleton_nonempty _
  have hdeg : Module.finrank K L ≤ S.card := by
    rw [hKL]
    simp [S]
  have hb := h K L S hS hdeg (by simpa [S] using And.intro hp hunram) bl.gen hne ht
  have hd : Module.finrank ℚ K = Module.finrank ℚ L :=
    (ek.symm.trans el).toLinearEquiv.finrank_eq
  have hdpos : (0 : ℝ) < Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ L)
  let j : ℝ := ({P ∈ primesAbove K p | P.inertiaDeg ℤ = 1} : Set (Ideal (RingOfIntegers K))).ncard
  have hj : ((p - 1 : ℕ) : ℝ) ≤ j := by
    dsimp [j]
    exact_mod_cast hcount
  change c * ({p} : Finset ℕ).inf' hS _ ≤ absoluteLogHeight bl.gen at hb
  rw [Finset.inf'_singleton, absoluteLogHeight, hheight, splittingProportion, hd] at hb
  have hdiv : c * j * (Real.log p / p) ≤ Real.log 2 := by
    convert (le_div_iff₀ hdpos).mp hb using 1
    · rfl
    · field_simp [hdpos.ne'] <;> ring
  have hpR : 0 < (p : ℝ) := by positivity
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hlarge : 2 * Real.log 2 / c < Real.log (p : ℝ) := by
    rw [← Real.log_exp (2 * Real.log 2 / c)]
    exact Real.log_lt_log (Real.exp_pos _) (hN.trans_le (by exact_mod_cast (le_max_left N 3).trans hNp))
  have hlarge' := (div_lt_iff₀ hc).mp hlarge
  have hhalf : (1 / 2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / p := by
    apply (le_div_iff₀ hpR).2
    rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hbound := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hc.le hlog)
  have hsmall := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj hc.le) (div_nonneg hlog hpR.le)
  simp only [div_eq_mul_inv] at hbound hsmall hdiv
  nlinarith only [hbound, hsmall, hdiv, hlarge']


end

end OMA.Mo140162Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140162.main) :=
  OMA.Mo140162Counterexample.no_uniform_bound
