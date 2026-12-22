import OMAReductions.R_wp_grothendieck_katz_p_curvature_conjecture_R1

/-!
# Rank-1 Grothendieck-Katz p-curvature theorem (Honda-Katz)

This file proves `OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1.H1`: every rank-1 linear
ordinary differential equation `y' = f y` with rational-function coefficient `f ∈ RatFunc K` over
a number field `K` whose reduction modulo almost all primes of `𝓞 K` has vanishing `p`-curvature
admits a nonzero algebraic solution in a finite differential extension `L / RatFunc K`.

## Proof outline
1. **Number-theoretic rationality criterion**: If an algebraic number `r ∈ E` reduces into the
   prime subfield `𝔽_p` modulo almost all primes `𝔓` of `𝓞 E`, then `r ∈ ℚ`. Otherwise, in
   `L = ℚ(r)` of degree `d ≥ 2`, every prime `p` outside a finite bad set admits at least two
   distinct maximal ideals of `𝓞 L` of absolute norm `p`, producing at least
   `#{(j, k) | (jM + 1)(kM + 1) ≤ N}` integral ideals of norm `≤ N`, whose ratio to `N` diverges
   by the harmonic series, contradicting `NumberField.Ideal.tendsto_norm_le_div_atTop`.
2. **Logarithmic derivative modulo good primes**: At every good prime `v` of `𝓞 K`, evaluating the
   iterated connection on `1` yields a nonzero `u ∈ RatFunc (𝓞 K ⧸ v.asIdeal)` with `f_v = u' / u`.
3. **Simple poles, vanishing at infinity, and rational residues**: Writing `f = P₀ / Q₀` in lowest
   terms in `K[X]` with `Q₀` monic, the identity `f_v = u' / u` for almost all `v` forces
   `deg P₀ < deg Q₀`, `Q₀` squarefree (hence separable), and for every monic irreducible factor `q`
   of `Q₀` with root `α ∈ AdjoinRoot q`, the residue `r = P₀(α) / Q₀'(α)` lies in `ℚ`.
4. **Algebraic solution**: Hence `f = ∑_i (m_i / N) (q_i' / q_i)` with `N ≥ 1` and `m_i ∈ ℤ`, so
   `g' = N f g` for `g = ∏_i q_i^{m_i} ∈ (RatFunc K)ˣ`. Adjoining a root `y` of an irreducible
   factor `M` of `T^N - g` over `RatFunc K` and extending `D₀` to `L = AdjoinRoot M` yields a
   finite algebraic differential extension with `y ≠ 0` and `D(y) = f y`.
-/

namespace OMA.P_wp_grothendieck_katz_p_curvature_conjecture_R1_H1

open Filter NumberField IsDedekindDomain Topology nonZeroDivisors
open NumberField.InfinitePlace NumberField.Units
open OMA.S_wp_grothendieck_katz_p_curvature_conjecture
open OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1
open scoped BigOperators Polynomial

/- ### Part 1: Basic rational-derivative and polynomial helpers -/

private lemma ratDeriv_div_algebraMap {F : Type*} [Field F] (p q : F[X]) (hq : q ≠ 0) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      algebraMap F[X] (RatFunc F) (p.derivative * q - p * q.derivative) /
        (algebraMap F[X] (RatFunc F) q) ^ 2 := by
  let f : RatFunc F := algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q
  change rationalDerivative f = _
  have hden0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hdiv_eq : algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q :=
    RatFunc.num_div_denom f
  have hpoly : f.num * q = p * f.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden0 hq0).mp hdiv_eq
  have hderiv : f.num.derivative * q + f.num * q.derivative =
      p.derivative * f.denom + p * f.denom.derivative := by
    have hd := congr_arg Polynomial.derivative hpoly
    simpa [Polynomial.derivative_mul] using hd
  have hcross : (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2 =
      (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
    have hsub1 : (f.num.derivative * q + f.num * q.derivative) -
        (p.derivative * f.denom + p * f.denom.derivative) = 0 := sub_eq_zero.mpr hderiv
    have hsub2 : f.num * q - p * f.denom = 0 := sub_eq_zero.mpr hpoly
    calc (f.num.derivative * f.denom - f.num * f.denom.derivative) * q ^ 2
        = (p.derivative * q - p * q.derivative) * f.denom ^ 2 +
            (f.denom * q) * ((f.num.derivative * q + f.num * q.derivative) -
              (p.derivative * f.denom + p * f.denom.derivative)) -
            (f.denom.derivative * q + q.derivative * f.denom) * (f.num * q - p * f.denom) := by
          ring
      _ = (p.derivative * q - p * q.derivative) * f.denom ^ 2 := by
          rw [hsub1, hsub2, mul_zero, mul_zero, add_zero, sub_zero]
  unfold rationalDerivative
  rw [div_eq_div_iff (pow_ne_zero 2 hden0) (pow_ne_zero 2 hq0)]
  have hmap := congr_arg (algebraMap F[X] (RatFunc F)) hcross
  simpa [map_mul, map_pow] using hmap

private lemma ratDeriv_algebraMap {F : Type*} [Field F] (p : F[X]) :
    rationalDerivative (algebraMap F[X] (RatFunc F) p) =
      algebraMap F[X] (RatFunc F) p.derivative := by
  have hp : algebraMap F[X] (RatFunc F) p =
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) 1 := by simp
  rw [hp, ratDeriv_div_algebraMap p 1 one_ne_zero]
  simp

private lemma ratDeriv_one {F : Type*} [Field F] : rationalDerivative (1 : RatFunc F) = 0 := by
  have h1 : (1 : RatFunc F) = algebraMap F[X] (RatFunc F) 1 := by simp
  rw [h1, ratDeriv_algebraMap]
  simp

private lemma ratDeriv_mul {F : Type*} [Field F] (f g : RatFunc F) :
    rationalDerivative (f * g) = f * rationalDerivative g + g * rationalDerivative f := by
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd0 : algebraMap F[X] (RatFunc F) f.denom ≠ 0 := RatFunc.algebraMap_ne_zero hfd
  have hgd0 : algebraMap F[X] (RatFunc F) g.denom ≠ 0 := RatFunc.algebraMap_ne_zero hgd
  have hprod : f * g = algebraMap F[X] (RatFunc F) (f.num * g.num) /
      algebraMap F[X] (RatFunc F) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [div_mul_div_comm, ← map_mul, ← map_mul]
  have hrhs : f * rationalDerivative g + g * rationalDerivative f =
      (algebraMap F[X] (RatFunc F) f.num / algebraMap F[X] (RatFunc F) f.denom) *
        rationalDerivative g +
      (algebraMap F[X] (RatFunc F) g.num / algebraMap F[X] (RatFunc F) g.denom) *
        rationalDerivative f := by
    rw [RatFunc.num_div_denom f, RatFunc.num_div_denom g]
  rw [hprod, ratDeriv_div_algebraMap _ _ (mul_ne_zero hfd hgd), hrhs]
  unfold rationalDerivative
  simp only [Polynomial.derivative_mul, map_sub, map_add, map_mul]
  field_simp [hfd0, hgd0]
  ring

private lemma ratDeriv_inv {F : Type*} [Field F] {f : RatFunc F} (hf : f ≠ 0) :
    rationalDerivative f⁻¹ = - rationalDerivative f / f ^ 2 := by
  have h := ratDeriv_mul f f⁻¹
  rw [mul_inv_cancel₀ hf, ratDeriv_one] at h
  have h2 : f * rationalDerivative f⁻¹ = - (f⁻¹ * rationalDerivative f) := eq_neg_of_add_eq_zero_left h.symm
  field_simp [hf] at h2 ⊢
  linear_combination h2

private lemma ratDeriv_zpow {F : Type*} [Field F] {f : RatFunc F} (hf : f ≠ 0) (m : ℤ) :
    rationalDerivative (f ^ m) / f ^ m = (m : RatFunc F) * (rationalDerivative f / f) := by
  have aux : ∀ n : ℕ, rationalDerivative (f ^ n) / f ^ n = (n : RatFunc F) * (rationalDerivative f / f) := by
    intro n
    induction n with
    | zero => simp [ratDeriv_one]
    | succ n ih =>
      rw [pow_succ, ratDeriv_mul]
      have hfn : f ^ n ≠ 0 := pow_ne_zero n hf
      have h1 : rationalDerivative (f ^ n) = (n : RatFunc F) * (rationalDerivative f / f) * f ^ n := by
        rw [← ih, div_mul_cancel₀ _ hfn]
      rw [h1, Nat.cast_succ]
      field_simp [hf, hfn]
      ring
  cases m with
  | ofNat n => simpa using aux n
  | negSucc n =>
    rw [zpow_negSucc, ratDeriv_inv (pow_ne_zero (n + 1) hf)]
    have hfn : f ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hf
    have h1 := aux (n + 1)
    have h2 : rationalDerivative (f ^ (n + 1)) =
        ((n + 1 : ℕ) : RatFunc F) * (rationalDerivative f / f) * f ^ (n + 1) := by
      rw [← h1, div_mul_cancel₀ _ hfn]
    rw [h2, Int.cast_negSucc]
    push_cast
    field_simp [hf, hfn]

private lemma natDegree_map_of_lc_ne_zero {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {p : R[X]} (hlc : f p.leadingCoeff ≠ 0) :
    (p.map f).natDegree = p.natDegree :=
  le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc))

private lemma coe_aeval_int {L : Type*} [Field L] [NumberField L]
    (α : 𝓞 L) (g : ℤ[X]) :
    ((Polynomial.aeval α g : 𝓞 L) : L) = Polynomial.aeval (α : L) g := by
  change algebraMap (𝓞 L) L (Polynomial.eval₂ (algebraMap ℤ (𝓞 L)) α g) =
    Polynomial.eval₂ (algebraMap ℤ L) (algebraMap (𝓞 L) L α) g
  rw [Polynomial.hom_eval₂]
  have hcomp : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ L :=
    RingHom.ext_int _ _
  rw [hcomp]

/- ### Part 2: Ideal norm counting contradiction (no number field has two norm-p primes for a.e. p) -/

private lemma not_dvd_prod_distinct_maximal {L : Type*} [Field L] [NumberField L]
    {Q : Ideal (𝓞 L)} (hQmax : Q.IsMaximal) (hQne : Q ≠ ⊥)
    {ι : Type*} (s : Finset ι) (P : ι → Ideal (𝓞 L)) (e : ι → ℕ)
    (hPmax : ∀ i ∈ s, (P i).IsMaximal) (hPne : ∀ i ∈ s, P i ≠ Q) :
    ¬ (Q ∣ ∏ i ∈ s, P i ^ e i) := by
  classical
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQne hQmax.isPrime
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    intro h
    rw [Ideal.dvd_iff_le] at h
    exact hQmax.ne_top (top_le_iff.mp h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hQprime.dvd_or_dvd hdvd with h1 | h2
    · have hQa : Q ∣ P a := hQprime.dvd_of_dvd_pow h1
      rw [Ideal.dvd_iff_le] at hQa
      have heq : P a = Q := (hPmax a (Finset.mem_insert_self a s)).eq_of_le hQmax.ne_top hQa
      exact hPne a (Finset.mem_insert_self a s) heq
    · exact ih (fun i hi => hPmax i (Finset.mem_insert_of_mem hi))
        (fun i hi => hPne i (Finset.mem_insert_of_mem hi)) h2

private lemma pow_dvd_mul_iff_le_of_not_dvd {L : Type*} [Field L] [NumberField L]
    {Q J : Ideal (𝓞 L)} (hQne : Q ≠ ⊥) (hJ : ¬ Q ∣ J) (e k : ℕ) :
    Q ^ k ∣ Q ^ e * J ↔ k ≤ e := by
  constructor
  · intro hdvd
    by_contra hlt
    push Not at hlt
    have hk : k = e + (k - e) := by omega
    rw [hk, pow_add] at hdvd
    have hQe0 : Q ^ e ≠ 0 := pow_ne_zero e (by simpa [Ideal.zero_eq_bot] using hQne)
    obtain ⟨C, hC⟩ := hdvd
    have hC' : Q ^ e * J = Q ^ e * (Q ^ (k - e) * C) := by rw [hC, mul_assoc]
    have hcancel : J = Q ^ (k - e) * C := mul_left_cancel₀ hQe0 hC'
    have hQdvdJ : Q ∣ J := by
      have h1 : Q ∣ Q ^ (k - e) := dvd_pow_self Q (by omega)
      exact dvd_trans h1 ⟨C, hcancel⟩
    exact hJ hQdvdJ
  · intro hle
    exact dvd_mul_of_dvd_left (pow_dvd_pow Q hle) J

private lemma exists_prime_not_two_ideals_of_absNorm (L : Type*) [Field L] [NumberField L]
    (M : ℕ) (hM : 0 < M)
    (hsplit : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ∃ P₀ P₁ : Ideal (𝓞 L), P₀.IsMaximal ∧ P₁.IsMaximal ∧ P₀ ≠ P₁ ∧
        Ideal.absNorm P₀ = p ∧ Ideal.absNorm P₁ = p) : False := by
  classical
  let P₀ : ℕ → Ideal (𝓞 L) := fun p =>
    if h : p.Prime ∧ ¬ p ∣ M then Classical.choose (hsplit p h.1 h.2) else ⊤
  let P₁ : ℕ → Ideal (𝓞 L) := fun p =>
    if h : p.Prime ∧ ¬ p ∣ M then Classical.choose (Classical.choose_spec (hsplit p h.1 h.2)) else ⊤
  have hPspec : ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      (P₀ p).IsMaximal ∧ (P₁ p).IsMaximal ∧ P₀ p ≠ P₁ p ∧
        Ideal.absNorm (P₀ p) = p ∧ Ideal.absNorm (P₁ p) = p := by
    intro p hp hnd
    have h : p.Prime ∧ ¬ p ∣ M := ⟨hp, hnd⟩
    simpa only [P₀, P₁, dif_pos h] using
      Classical.choose_spec (Classical.choose_spec (hsplit p hp hnd))
  have hP₀_ne_bot : ∀ p : ℕ, p.Prime → ¬ p ∣ M → P₀ p ≠ ⊥ := by
    intro p hp hnd hbot
    have hn := (hPspec p hp hnd).2.2.2.1
    rw [hbot, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  have hP₁_ne_bot : ∀ p : ℕ, p.Prime → ¬ p ∣ M → P₁ p ≠ ⊥ := by
    intro p hp hnd hbot
    have hn := (hPspec p hp hnd).2.2.2.2
    rw [hbot, Ideal.absNorm_bot] at hn
    exact hp.ne_zero hn.symm
  let Φ : ℕ × ℕ → Ideal (𝓞 L) := fun ab =>
    (∏ p ∈ ab.1.primeFactors, P₀ p ^ ab.1.factorization p) *
      (∏ q ∈ ab.2.primeFactors, P₁ q ^ ab.2.factorization q)
  have hΦ_norm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a M → Nat.Coprime b M →
      Ideal.absNorm (Φ (a, b)) = a * b := by
    intro a b ha hb hca hcb
    dsimp only [Φ]
    rw [map_mul, map_prod, map_prod]
    have h1 : ∏ p ∈ a.primeFactors, Ideal.absNorm (P₀ p ^ a.factorization p) = a := by
      calc ∏ p ∈ a.primeFactors, Ideal.absNorm (P₀ p ^ a.factorization p)
          = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpa := Nat.dvd_of_mem_primeFactors hp
            have hnd : ¬ p ∣ M := fun hd => hpp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd hpa hd)
            rw [map_pow, (hPspec p hpp hnd).2.2.2.1]
        _ = a := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt ha)
    have h2 : ∏ q ∈ b.primeFactors, Ideal.absNorm (P₁ q ^ b.factorization q) = b := by
      calc ∏ q ∈ b.primeFactors, Ideal.absNorm (P₁ q ^ b.factorization q)
          = ∏ q ∈ b.primeFactors, q ^ b.factorization q := by
            refine Finset.prod_congr rfl fun q hq => ?_
            have hqp := Nat.prime_of_mem_primeFactors hq
            have hqb := Nat.dvd_of_mem_primeFactors hq
            have hnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd hqb hd)
            rw [map_pow, (hPspec q hqp hnd).2.2.2.2]
        _ = b := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hb)
    rw [h1, h2]
  have hΦ_dvd₀ : ∀ (a b p k : ℕ), 0 < a → 0 < b → Nat.Coprime a M → Nat.Coprime b M →
      p.Prime → ¬ p ∣ M →
      (P₀ p ^ k ∣ Φ (a, b) ↔ k ≤ a.factorization p) := by
    intro a b p k ha hb hca hcb hp hnd
    have hspec := hPspec p hp hnd
    have hP₀ne := hP₀_ne_bot p hp hnd
    have hnd_b : ¬ (P₀ p ∣ ∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q) := by
      refine not_dvd_prod_distinct_maximal hspec.1 hP₀ne b.primeFactors P₁ (fun q => b.factorization q) ?_ ?_
      · intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
        exact (hPspec q hqp hqnd).2.1
      · intro q hq heq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
        have hqeq : q = p := by
          have := congrArg Ideal.absNorm heq
          rw [(hPspec q hqp hqnd).2.2.2.2, hspec.2.2.2.1] at this
          exact this
        subst hqeq
        exact hspec.2.2.1 heq.symm
    by_cases hpa : p ∈ a.primeFactors
    · have hsplit_a : ∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r =
          P₀ p ^ a.factorization p * ∏ r ∈ a.primeFactors.erase p, P₀ r ^ a.factorization r :=
        (Finset.mul_prod_erase a.primeFactors _ hpa).symm
      have hnd_rest : ¬ (P₀ p ∣ ∏ r ∈ a.primeFactors.erase p, P₀ r ^ a.factorization r) := by
        refine not_dvd_prod_distinct_maximal hspec.1 hP₀ne _ P₀ _ ?_ ?_
        · intro r hr
          have hr' := Finset.mem_of_mem_erase hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') hd)
          exact (hPspec r hrp hrnd).1
        · intro r hr heq
          have hr' := Finset.mem_of_mem_erase hr
          have hrne := Finset.ne_of_mem_erase hr
          have hrp := Nat.prime_of_mem_primeFactors hr'
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr') hd)
          have hreq : r = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec r hrp hrnd).2.2.2.1, hspec.2.2.2.1] at this
            exact this
          exact hrne hreq
      have hnd_J : ¬ (P₀ p ∣ (∏ r ∈ a.primeFactors.erase p, P₀ r ^ a.factorization r) *
          (∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q)) := by
        intro hd
        have hP₀prime : Prime (P₀ p) := Ideal.prime_of_isPrime hP₀ne hspec.1.isPrime
        rcases hP₀prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_rest h1
        · exact hnd_b h2
      dsimp only [Φ]
      rw [hsplit_a, mul_assoc]
      exact pow_dvd_mul_iff_le_of_not_dvd hP₀ne hnd_J (a.factorization p) k
    · have hfac0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hpa (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt ha⟩)
      have hnd_a : ¬ (P₀ p ∣ ∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) := by
        refine not_dvd_prod_distinct_maximal hspec.1 hP₀ne _ P₀ _ ?_ ?_
        · intro r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
          exact (hPspec r hrp hrnd).1
        · intro r hr heq
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
          have hreq : r = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec r hrp hrnd).2.2.2.1, hspec.2.2.2.1] at this
            exact this
          exact hpa (hreq ▸ hr)
      have hnd_J : ¬ (P₀ p ∣ Φ (a, b)) := by
        intro hd
        have hP₀prime : Prime (P₀ p) := Ideal.prime_of_isPrime hP₀ne hspec.1.isPrime
        rcases hP₀prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_a h1
        · exact hnd_b h2
      rw [hfac0]
      simpa using pow_dvd_mul_iff_le_of_not_dvd hP₀ne hnd_J 0 k
  have hΦ_dvd₁ : ∀ (a b p k : ℕ), 0 < a → 0 < b → Nat.Coprime a M → Nat.Coprime b M →
      p.Prime → ¬ p ∣ M →
      (P₁ p ^ k ∣ Φ (a, b) ↔ k ≤ b.factorization p) := by
    intro a b p k ha hb hca hcb hp hnd
    have hspec := hPspec p hp hnd
    have hP₁ne := hP₁_ne_bot p hp hnd
    have hnd_a : ¬ (P₁ p ∣ ∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) := by
      refine not_dvd_prod_distinct_maximal hspec.2.1 hP₁ne a.primeFactors P₀ (fun r => a.factorization r) ?_ ?_
      · intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
        exact (hPspec r hrp hrnd).1
      · intro r hr heq
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrnd : ¬ r ∣ M := fun hd => hrp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr) hd)
        have hreq : r = p := by
          have := congrArg Ideal.absNorm heq
          rw [(hPspec r hrp hrnd).2.2.2.1, hspec.2.2.2.2] at this
          exact this
        subst hreq
        exact hspec.2.2.1 heq
    by_cases hpb : p ∈ b.primeFactors
    · have hsplit_b : ∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q =
          P₁ p ^ b.factorization p * ∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q :=
        (Finset.mul_prod_erase b.primeFactors _ hpb).symm
      have hnd_rest : ¬ (P₁ p ∣ ∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q) := by
        refine not_dvd_prod_distinct_maximal hspec.2.1 hP₁ne _ P₁ _ ?_ ?_
        · intro q hq
          have hq' := Finset.mem_of_mem_erase hq
          have hqp := Nat.prime_of_mem_primeFactors hq'
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq') hd)
          exact (hPspec q hqp hqnd).2.1
        · intro q hq heq
          have hq' := Finset.mem_of_mem_erase hq
          have hqne := Finset.ne_of_mem_erase hq
          have hqp := Nat.prime_of_mem_primeFactors hq'
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq') hd)
          have hqeq : q = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec q hqp hqnd).2.2.2.2, hspec.2.2.2.2] at this
            exact this
          exact hqne hqeq
      have hnd_J : ¬ (P₁ p ∣ (∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) *
          (∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q)) := by
        intro hd
        have hP₁prime : Prime (P₁ p) := Ideal.prime_of_isPrime hP₁ne hspec.2.1.isPrime
        rcases hP₁prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_a h1
        · exact hnd_rest h2
      have hrearr : Φ (a, b) = P₁ p ^ b.factorization p *
          ((∏ r ∈ a.primeFactors, P₀ r ^ a.factorization r) *
            (∏ q ∈ b.primeFactors.erase p, P₁ q ^ b.factorization q)) := by
        dsimp only [Φ]
        rw [hsplit_b]
        ring
      rw [hrearr]
      exact pow_dvd_mul_iff_le_of_not_dvd hP₁ne hnd_J (b.factorization p) k
    · have hfac0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hpb (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.ne_of_gt hb⟩)
      have hnd_b : ¬ (P₁ p ∣ ∏ q ∈ b.primeFactors, P₁ q ^ b.factorization q) := by
        refine not_dvd_prod_distinct_maximal hspec.2.1 hP₁ne _ P₁ _ ?_ ?_
        · intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
          exact (hPspec q hqp hqnd).2.1
        · intro q hq heq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqnd : ¬ q ∣ M := fun hd => hqp.not_dvd_one (hcb.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hd)
          have hqeq : q = p := by
            have := congrArg Ideal.absNorm heq
            rw [(hPspec q hqp hqnd).2.2.2.2, hspec.2.2.2.2] at this
            exact this
          exact hpb (hqeq ▸ hq)
      have hnd_J : ¬ (P₁ p ∣ Φ (a, b)) := by
        intro hd
        have hP₁prime : Prime (P₁ p) := Ideal.prime_of_isPrime hP₁ne hspec.2.1.isPrime
        rcases hP₁prime.dvd_or_dvd hd with h1 | h2
        · exact hnd_a h1
        · exact hnd_b h2
      rw [hfac0]
      simpa using pow_dvd_mul_iff_le_of_not_dvd hP₁ne hnd_J 0 k
  have hΦ_inj : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      Nat.Coprime a₁ M → Nat.Coprime b₁ M → Nat.Coprime a₂ M → Nat.Coprime b₂ M →
      Φ (a₁, b₁) = Φ (a₂, b₂) → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hca₁ hcb₁ hca₂ hcb₂ heq
    have ha_fac : a₁.factorization = a₂.factorization := by
      ext p
      by_cases hp : p.Prime
      · by_cases hnd : p ∣ M
        · have h1 : ¬ p ∣ a₁ := fun hd => hp.not_dvd_one (hca₁.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          have h2 : ¬ p ∣ a₂ := fun hd => hp.not_dvd_one (hca₂.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
        · have hle1 : a₁.factorization p ≤ a₂.factorization p := by
            rw [← hΦ_dvd₀ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd, ← heq,
              hΦ_dvd₀ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd]
          have hle2 : a₂.factorization p ≤ a₁.factorization p := by
            rw [← hΦ_dvd₀ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd, heq,
              hΦ_dvd₀ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd]
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
    have hb_fac : b₁.factorization = b₂.factorization := by
      ext p
      by_cases hp : p.Prime
      · by_cases hnd : p ∣ M
        · have h1 : ¬ p ∣ b₁ := fun hd => hp.not_dvd_one (hcb₁.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          have h2 : ¬ p ∣ b₂ := fun hd => hp.not_dvd_one (hcb₂.gcd_eq_one ▸ Nat.dvd_gcd hd hnd)
          rw [Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_eq_zero_of_not_dvd h2]
        · have hle1 : b₁.factorization p ≤ b₂.factorization p := by
            rw [← hΦ_dvd₁ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd, ← heq,
              hΦ_dvd₁ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd]
          have hle2 : b₂.factorization p ≤ b₁.factorization p := by
            rw [← hΦ_dvd₁ a₁ b₁ p _ ha₁ hb₁ hca₁ hcb₁ hp hnd, heq,
              hΦ_dvd₁ a₂ b₂ p _ ha₂ hb₂ hca₂ hcb₂ hp hnd]
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
    exact ⟨Nat.eq_of_factorization_eq (Nat.ne_of_gt ha₁) (Nat.ne_of_gt ha₂)
        (fun p => congrFun (congrArg DFunLike.coe ha_fac) p),
      Nat.eq_of_factorization_eq (Nat.ne_of_gt hb₁) (Nat.ne_of_gt hb₂)
        (fun p => congrFun (congrArg DFunLike.coe hb_fac) p)⟩
  have hlim := NumberField.Ideal.tendsto_norm_le_div_atTop L
  set C : ℝ := (2 ^ nrRealPlaces L * (2 * Real.pi) ^ nrComplexPlaces L * regulator L * classNumber L) /
      (torsionOrder L * Real.sqrt |discr L|)
  have hev : ∀ᶠ s : ℝ in atTop,
      (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ s} : ℝ) / s < C + 1 :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hK_ex : ∃ K : ℕ, (M : ℝ) ^ 2 * (C + 2) < ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    have h1 := hharm.eventually (Filter.eventually_gt_atTop ((M : ℝ) ^ 2 * (C + 2)))
    rw [Filter.eventually_atTop] at h1
    obtain ⟨K, hK⟩ := h1
    refine ⟨K, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using hK K le_rfl
  obtain ⟨K, hK⟩ := hK_ex
  let N : ℕ := max (Nat.ceil (max N₀ 1)) (K + 1)
  have hN_ge_N₀ : N₀ ≤ (N : ℝ) := by
    calc N₀ ≤ max N₀ 1 := le_max_left _ _
      _ ≤ (Nat.ceil (max N₀ 1) : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ (N : ℝ) := by
      calc (1 : ℝ) ≤ max N₀ 1 := le_max_right _ _
        _ ≤ (Nat.ceil (max N₀ 1) : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  have hK_lt_N : (K : ℝ) < (N : ℝ) := by
    have : K + 1 ≤ N := le_max_right _ _
    exact_mod_cast (by omega : K < N)
  have hupper : (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} : ℝ) / (N : ℝ) < C + 1 :=
    hN₀ (N : ℝ) hN_ge_N₀
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range K).sigma (fun j => Finset.range (N / ((j * M + 1) * M)))
  have hS_card : S.card = ∑ j ∈ Finset.range K, (N / ((j * M + 1) * M)) := by
    simp [S, Finset.card_sigma]
  have hcop_step : ∀ t : ℕ, Nat.Coprime (t * M + 1) M := by
    intro t
    have h1 : Nat.Coprime 1 M := Nat.coprime_one_left M
    simpa [Nat.add_comm] using h1.add_mul_left_left t
  have hmem : ∀ p ∈ S, (Ideal.absNorm (Φ (p.1 * M + 1, p.2 * M + 1)) : ℝ) ≤ (N : ℝ) := by
    intro p hp
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
    rw [hΦ_norm (p.1 * M + 1) (p.2 * M + 1) (Nat.succ_pos _) (Nat.succ_pos _)
      (hcop_step p.1) (hcop_step p.2)]
    have h1 : (p.2 + 1) ≤ N / ((p.1 * M + 1) * M) := hp.2
    have h2 : (p.2 + 1) * ((p.1 * M + 1) * M) ≤ N :=
      (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos _) hM)).mp h1
    have h3 : p.2 * M + 1 ≤ (p.2 + 1) * M := by nlinarith
    have h4 : (p.1 * M + 1) * (p.2 * M + 1) ≤ N := by
      calc (p.1 * M + 1) * (p.2 * M + 1)
          ≤ (p.1 * M + 1) * ((p.2 + 1) * M) := Nat.mul_le_mul_left _ h3
        _ = (p.2 + 1) * ((p.1 * M + 1) * M) := by ring
        _ ≤ N := h2
    exact_mod_cast h4
  let f : {p // p ∈ S} → {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} :=
    fun p => ⟨Φ (p.1.1 * M + 1, p.1.2 * M + 1), hmem p.1 p.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨j₁, k₁⟩, h₁⟩ ⟨⟨j₂, k₂⟩, h₂⟩ heq
    have hΦeq : Φ (j₁ * M + 1, k₁ * M + 1) = Φ (j₂ * M + 1, k₂ * M + 1) :=
      congrArg Subtype.val heq
    obtain ⟨ha, hb⟩ := hΦ_inj (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)
      (hcop_step j₁) (hcop_step k₁) (hcop_step j₂) (hcop_step k₂) hΦeq
    have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hM (by omega)
    have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hM (by omega)
    exact Subtype.ext (Sigma.ext hj (heq_of_eq hk))
  have hfin_tgt : Finite {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    have hfinN : Finite {I : Ideal (𝓞 L) // Ideal.absNorm I ≤ N} :=
      Ideal.finite_setOfPred_absNorm_le (S := 𝓞 L) N
    have heqset : {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} ≃
        {I : Ideal (𝓞 L) // Ideal.absNorm I ≤ N} :=
      Equiv.subtypeEquivRight (fun I => by exact_mod_cast Iff.rfl)
    exact Finite.of_equiv _ heqset.symm
  have hcard_le : S.card ≤ Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} := by
    have h1 := @Nat.card_le_card_of_injective _ _ hfin_tgt f hf_inj
    simpa [Nat.card_coe_set_eq] using h1
  have hlower : C + 1 < (S.card : ℝ) / (N : ℝ) := by
    rw [hS_card, Nat.cast_sum]
    have hsum_ge : ∑ j ∈ Finset.range K, ((N : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) - 1) ≤
        ∑ j ∈ Finset.range K, ((N / ((j * M + 1) * M) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hdpos_nat : 0 < (j * M + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM
      have hdpos : (0 : ℝ) < (((j * M + 1) * M : ℕ) : ℝ) := Nat.cast_pos.mpr hdpos_nat
      have hdiv_nat : N < (N / ((j * M + 1) * M) + 1) * ((j * M + 1) * M) := by
        have := Nat.lt_div_mul_add (a := N) hdpos_nat
        linarith
      have hdiv : (N : ℝ) < (((N / ((j * M + 1) * M) : ℕ) : ℝ) + 1) * (((j * M + 1) * M : ℕ) : ℝ) := by
        exact_mod_cast hdiv_nat
      have hdiv2 : (N : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) <
          ((N / ((j * M + 1) * M) : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdpos).mpr hdiv
      linarith
    have hsum_eq : ∑ j ∈ Finset.range K, ((N : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) - 1) =
        (N : ℝ) * (∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ)) - (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm_ge : ∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) / (M : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : j * M + 1 ≤ (j + 1) * M := by nlinarith
      have h2 : (j * M + 1) * M ≤ (j + 1) * M * M := Nat.mul_le_mul_right M h1
      have hpos1 : (0 : ℝ) < (((j * M + 1) * M : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) hM)
      have hle_r : (((j * M + 1) * M : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (M : ℝ) ^ 2 := by
        have : (((j * M + 1) * M : ℕ) : ℝ) ≤ (((j + 1) * M * M : ℕ) : ℝ) := Nat.cast_le.mpr h2
        push_cast at this ⊢
        linarith
      rw [div_div]
      exact one_div_le_one_div_of_le hpos1 hle_r
    have hdiv_ge : C + 2 < ∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ) := by
      have h1 : C + 2 < (∑ j ∈ Finset.range K, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) / (M : ℝ) ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hMpos)]
        linarith
      rw [Finset.sum_div] at h1
      exact lt_of_lt_of_le h1 hterm_ge
    have hKN : (K : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hK_lt_N
    have hstep1 : (∑ j ∈ Finset.range K, (1 : ℝ) / (((j * M + 1) * M : ℕ) : ℝ)) - (K : ℝ) / (N : ℝ) ≤
        (∑ j ∈ Finset.range K, ((N / ((j * M + 1) * M) : ℕ) : ℝ)) / (N : ℝ) := by
      have h2 := div_le_div_of_nonneg_right hsum_ge (le_of_lt hN_pos)
      rw [hsum_eq, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hN_pos)] at h2
      exact h2
    linarith
  have hcard_r : (S.card : ℝ) / (N : ℝ) ≤
      (Nat.card {I : Ideal (𝓞 L) // (Ideal.absNorm I : ℝ) ≤ (N : ℝ)} : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (le_of_lt hN_pos)
  linarith

/- ### Part 3: Rationality criterion for an algebraic integer reducing to 𝔽_p at a.e. prime -/

private lemma finite_primes_containing {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hx : x ≠ 0) : {v : HeightOneSpectrum (𝓞 K) | x ∈ v.asIdeal}.Finite := by
  have hsp : Ideal.span ({x} : Set (𝓞 K)) ≠ 0 := by
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
  refine (Ideal.finite_factors hsp).subset fun v hv => ?_
  change v.asIdeal ∣ Ideal.span {x}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv

private lemma eventually_not_mem_prime {K : Type*} [Field K] [NumberField K] {x : 𝓞 K}
    (hx : x ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, x ∉ v.asIdeal := by
  rw [Filter.eventually_cofinite]
  simpa using finite_primes_containing hx

private lemma exists_nat_mul_isIntegral {E : Type*} [Field E] [NumberField E] (r : E) :
    ∃ m : ℕ, 0 < m ∧ IsIntegral ℤ ((m : E) * r) := by
  classical
  let p : ℚ[X] := minpoly ℚ r
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral r)
  have hp_aeval : Polynomial.aeval r p = 0 := minpoly.aeval ℚ r
  let d : ℕ := p.natDegree
  let m : ℕ := ∏ k ∈ p.support, (p.coeff k).den
  have hm : 0 < m := Finset.prod_pos fun k _ => (p.coeff k).pos
  refine ⟨m, hm, ?_⟩
  let g : ℤ[X] := Polynomial.X ^ d + ∑ k ∈ Finset.range d,
    Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))
  refine ⟨g, ?_, ?_⟩
  · -- g is monic of degree d
    rw [Polynomial.Monic]
    have hsum_deg : (∑ k ∈ Finset.range d,
        Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))).natDegree < d ∨
        (∑ k ∈ Finset.range d,
          Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))) = 0 := by
      have aux : ∀ s : Finset ℕ, (∀ k ∈ s, k < d) →
          (∑ k ∈ s, Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))).natDegree < d ∨
          (∑ k ∈ s, Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))) = 0 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => exact Or.inr (by simp)
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h1 : (Polynomial.monomial a ((p.coeff a).num * ((m ^ (d - a) / (p.coeff a).den : ℕ) : ℤ))).natDegree < d :=
            lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) (hs a (Finset.mem_insert_self a s))
          rcases ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) with h2 | h2
          · exact Or.inl (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2))
          · rw [h2, add_zero]; exact Or.inl h1
      exact aux (Finset.range d) (fun k hk => Finset.mem_range.mp hk)
    rcases hsum_deg with hlt | h0
    · have hlt_deg : (∑ k ∈ Finset.range d,
          Polynomial.monomial k ((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ))).degree <
          (Polynomial.X ^ d : ℤ[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
      rw [Polynomial.leadingCoeff_add_of_degree_lt' hlt_deg]
      simp
    · rw [show g = Polynomial.X ^ d + 0 from by dsimp only [g]; rw [h0], add_zero]
      simp
  · -- g(m * r) = m^d * p(r) = 0
    have hcoeff : ∀ k ∈ Finset.range d,
        (((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ) : ℤ) : E) =
          (m : E) ^ (d - k) * ((p.coeff k : ℚ) : E) := by
      intro k hk
      have hklt : k < d := Finset.mem_range.mp hk
      by_cases hmem : k ∈ p.support
      · have hdvd1 : (p.coeff k).den ∣ m := Finset.dvd_prod_of_mem _ hmem
        have hdvd : (p.coeff k).den ∣ m ^ (d - k) :=
          dvd_trans hdvd1 (dvd_pow_self m (by omega))
        have hq : ((p.coeff k).num : ℚ) * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) =
            (m : ℚ) ^ (d - k) * p.coeff k := by
          have hmul : ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) =
              (m : ℚ) ^ (d - k) := by
            have := Nat.div_mul_cancel hdvd
            exact_mod_cast this
          calc ((p.coeff k).num : ℚ) * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ)
              = (p.coeff k * ((p.coeff k).den : ℚ)) * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) := by
                rw [Rat.mul_den_eq_num]
            _ = p.coeff k * (((m ^ (d - k) / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) := by ring
            _ = (m : ℚ) ^ (d - k) * p.coeff k := by rw [hmul]; ring
        have hE := congrArg (algebraMap ℚ E) hq
        simp only [map_mul, map_pow, map_intCast, map_natCast, Rat.cast_natCast] at hE
        rw [Int.cast_mul, Int.cast_natCast]
        exact hE
      · have hk0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hmem
        simp [hk0]
    have hp_split : (Polynomial.aeval r p : E) =
        r ^ d + ∑ k ∈ Finset.range d, ((p.coeff k : ℚ) : E) * r ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range (f := algebraMap ℚ E) (x := r),
        Finset.sum_range_succ, add_comm]
      congr 1
      change algebraMap ℚ E (p.coeff d) * r ^ d = r ^ d
      rw [show p.coeff d = 1 from hp_monic.leadingCoeff, map_one, one_mul]
    have hg_eval : Polynomial.eval₂ (Int.castRingHom E) ((m : E) * r) g =
        (m : E) ^ d * Polynomial.aeval r p := by
      dsimp only [g]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetSum,
        hp_split, mul_add, mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < d := Finset.mem_range.mp hk
      rw [Polynomial.eval₂_monomial]
      change (((p.coeff k).num * ((m ^ (d - k) / (p.coeff k).den : ℕ) : ℤ) : ℤ) : E) * ((m : E) * r) ^ k = _
      rw [hcoeff k hk, mul_pow]
      have hpow : (m : E) ^ (d - k) * (m : E) ^ k = (m : E) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hklt)]
      calc (m : E) ^ (d - k) * ((p.coeff k : ℚ) : E) * ((m : E) ^ k * r ^ k)
          = ((m : E) ^ (d - k) * (m : E) ^ k) * (((p.coeff k : ℚ) : E) * r ^ k) := by ring
        _ = (m : E) ^ d * (((p.coeff k : ℚ) : E) * r ^ k) := by rw [hpow]
    simpa [Polynomial.aeval_def, hp_aeval] using hg_eval

private lemma exists_conductor_nat {L : Type*} [Field L] [NumberField L]
    (α : 𝓞 L) (hgen : ∀ z : L, ∃ p : ℚ[X], Polynomial.aeval (α : L) p = z) :
    ∃ N : ℕ, 0 < N ∧ ∀ y : 𝓞 L, ∃ g : ℤ[X], Polynomial.aeval α g = (N : 𝓞 L) * y := by
  classical
  let B := NumberField.RingOfIntegers.basis L
  have hbasis_ex : ∀ i, ∃ (n : ℕ) (g : ℤ[X]), 0 < n ∧ Polynomial.aeval α g = (n : 𝓞 L) * B i := by
    intro i
    obtain ⟨p, hp⟩ := hgen ((B i : 𝓞 L) : L)
    let n : ℕ := ∏ k ∈ p.support, (p.coeff k).den
    have hn : 0 < n := Finset.prod_pos fun k _ => (p.coeff k).pos
    let g : ℤ[X] := ∑ k ∈ p.support,
      Polynomial.monomial k ((p.coeff k).num * ((n / (p.coeff k).den : ℕ) : ℤ))
    refine ⟨n, g, hn, ?_⟩
    apply Subtype.ext
    have hcoeff : ∀ k ∈ p.support,
        (((p.coeff k).num * ((n / (p.coeff k).den : ℕ) : ℤ) : ℤ) : L) =
          (n : L) * ((p.coeff k : ℚ) : L) := by
      intro k hk
      have hdvd : (p.coeff k).den ∣ n := Finset.dvd_prod_of_mem _ hk
      have hq : ((p.coeff k).num : ℚ) * ((n / (p.coeff k).den : ℕ) : ℚ) =
          (n : ℚ) * p.coeff k := by
        have hmul : ((n / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (n : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        calc ((p.coeff k).num : ℚ) * ((n / (p.coeff k).den : ℕ) : ℚ)
            = (p.coeff k * ((p.coeff k).den : ℚ)) * ((n / (p.coeff k).den : ℕ) : ℚ) := by
              rw [Rat.mul_den_eq_num]
          _ = p.coeff k * (((n / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) := by ring
          _ = (n : ℚ) * p.coeff k := by rw [hmul]; ring
      have hL := congrArg (algebraMap ℚ L) hq
      simp only [map_mul, map_intCast, map_natCast, Rat.cast_natCast] at hL
      rw [Int.cast_mul, Int.cast_natCast]
      exact hL
    change ((Polynomial.aeval α g : 𝓞 L) : L) = (((n : 𝓞 L) * B i : 𝓞 L) : L)
    rw [coe_aeval_int α g]
    have hval_rhs : (((n : 𝓞 L) * B i : 𝓞 L) : L) = (n : L) * ((B i : 𝓞 L) : L) := by simp
    rw [hval_rhs, ← hp]
    calc (Polynomial.aeval (α : L)) g
        = ∑ k ∈ p.support, (((p.coeff k).num * ((n / (p.coeff k).den : ℕ) : ℤ) : ℤ) : L) * (α : L) ^ k := by
          simp [g, map_sum, Polynomial.aeval_monomial]
      _ = ∑ k ∈ p.support, (n : L) * ((p.coeff k : ℚ) : L) * (α : L) ^ k := by
          refine Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
      _ = (n : L) * ∑ k ∈ p.support, ((p.coeff k : ℚ) : L) * (α : L) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (n : L) * (Polynomial.aeval (α : L)) p := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]; rfl
  let n_i : _ → ℕ := fun i => Classical.choose (hbasis_ex i)
  let g_i : _ → ℤ[X] := fun i => Classical.choose (Classical.choose_spec (hbasis_ex i))
  have hspec_i : ∀ i, 0 < n_i i ∧ Polynomial.aeval α (g_i i) = (n_i i : 𝓞 L) * B i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hbasis_ex i))
  let N : ℕ := ∏ i, n_i i
  have hN : 0 < N := Finset.prod_pos fun i _ => (hspec_i i).1
  refine ⟨N, hN, fun y => ?_⟩
  let c := B.repr y
  let g : ℤ[X] := ∑ i, Polynomial.C (c i * ((N / n_i i : ℕ) : ℤ)) * g_i i
  refine ⟨g, ?_⟩
  have hy : y = ∑ i, c i • B i := (B.sum_repr y).symm
  have hterm : ∀ i, Polynomial.aeval α (Polynomial.C (c i * ((N / n_i i : ℕ) : ℤ)) * g_i i) =
      (N : 𝓞 L) * (c i • B i) := by
    intro i
    rw [map_mul, Polynomial.aeval_C, (hspec_i i).2]
    have hdvd : n_i i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hNmul : (N / n_i i : ℕ) * n_i i = N := Nat.div_mul_cancel hdvd
    have hNcast : ((N / n_i i : ℕ) : 𝓞 L) * (n_i i : 𝓞 L) = (N : 𝓞 L) := by exact_mod_cast hNmul
    rw [zsmul_eq_mul]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    calc (c i : 𝓞 L) * ((N / n_i i : ℕ) : 𝓞 L) * ((n_i i : 𝓞 L) * B i)
        = (((N / n_i i : ℕ) : 𝓞 L) * (n_i i : 𝓞 L)) * ((c i : 𝓞 L) * B i) := by ring
      _ = (N : 𝓞 L) * ((c i : 𝓞 L) * B i) := by rw [hNcast]
  simp only [g, map_sum]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← hy]

private lemma clear_rat_poly (P : ℚ[X]) (M : ℕ) (hM : ∀ k ∈ P.support, (P.coeff k).den ∣ M) :
    ∃ Q : ℤ[X], Q.map (algebraMap ℤ ℚ) = Polynomial.C (M : ℚ) * P := by
  refine ⟨∑ k ∈ P.support, Polynomial.monomial k ((P.coeff k).num * ((M / (P.coeff k).den : ℕ) : ℤ)), ?_⟩
  rw [Polynomial.map_sum]
  ext k
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial, ↓reduceIte,
        eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdvd := hM k hk
      have hmul : ((M / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ) = (M : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc ((P.coeff k).num : ℚ) * ((M / (P.coeff k).den : ℕ) : ℚ)
          = (P.coeff k * ((P.coeff k).den : ℚ)) * ((M / (P.coeff k).den : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]
        _ = (M : ℚ) * P.coeff k := by rw [mul_assoc, mul_comm ((P.coeff k).den : ℚ), hmul]; ring
    · intro j _ hjk
      simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]
    · intro hnk; exact absurd hk hnk
  · have hk0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hk0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]

private lemma extend_ringHom_from_conductor {L : Type} [Field L] [NumberField L]
    (α : 𝓞 L) (f : ℤ[X])
    (hf_min : ∀ g : ℤ[X], Polynomial.aeval (α : L) g = 0 → f ∣ g)
    (N_ind : ℕ) (hN_ind : ∀ y : 𝓞 L, ∃ g : ℤ[X], Polynomial.aeval α g = (N_ind : 𝓞 L) * y)
    {p : ℕ} [Fact p.Prime] (hndN : ¬ p ∣ N_ind)
    (F : Type) [Field F] [Algebra (ZMod p) F] (a : F)
    (ha : Polynomial.aeval a (f.map (Int.castRingHom (ZMod p))) = 0) :
    ∃ ψ : 𝓞 L →+* F, ψ α = a ∧ ∀ n : ℤ, ψ (n : 𝓞 L) = (n : F) := by
  classical
  have hN_ne : (N_ind : ZMod p) ≠ 0 := fun h0 => hndN ((ZMod.natCast_eq_zero_iff N_ind p).mp h0)
  have hN_F : (N_ind : F) ≠ 0 := by
    have : (N_ind : F) = algebraMap (ZMod p) F (N_ind : ZMod p) := by simp
    rw [this]
    exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hN_ne
  let evalF : ℤ[X] →+* F :=
    (Polynomial.aeval a).toRingHom.comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  have hevalF_well : ∀ g₁ g₂ : ℤ[X], Polynomial.aeval α g₁ = Polynomial.aeval α g₂ →
      evalF g₁ = evalF g₂ := by
    intro g₁ g₂ hg
    have hdiff0 : Polynomial.aeval (α : L) (g₁ - g₂) = 0 := by
      have hsub : Polynomial.aeval α (g₁ - g₂) = 0 := by rw [map_sub, hg, sub_self]
      rw [← coe_aeval_int α (g₁ - g₂), hsub]
      rfl
    obtain ⟨h, hh⟩ := hf_min (g₁ - g₂) hdiff0
    have hmap := congrArg evalF hh
    rw [map_sub, map_mul] at hmap
    have hf0 : evalF f = 0 := ha
    rw [hf0, zero_mul] at hmap
    exact sub_eq_zero.mp hmap
  let g_of : 𝓞 L → ℤ[X] := fun y => Classical.choose (hN_ind y)
  have hg_of : ∀ y : 𝓞 L, Polynomial.aeval α (g_of y) = (N_ind : 𝓞 L) * y :=
    fun y => Classical.choose_spec (hN_ind y)
  let ψfun : 𝓞 L → F := fun y => (N_ind : F)⁻¹ * evalF (g_of y)
  have hψ_eval : ∀ (y : 𝓞 L) (g : ℤ[X]), Polynomial.aeval α g = (N_ind : 𝓞 L) * y →
      ψfun y = (N_ind : F)⁻¹ * evalF g := by
    intro y g hg
    dsimp only [ψfun]
    rw [hevalF_well (g_of y) g ((hg_of y).trans hg.symm)]
  let ψ : 𝓞 L →+* F :=
    { toFun := ψfun
      map_one' := by
        rw [hψ_eval 1 (Polynomial.C (N_ind : ℤ)) (by simp)]
        simp [evalF, inv_mul_cancel₀ hN_F]
      map_zero' := by
        rw [hψ_eval 0 0 (by simp)]
        simp [evalF]
      map_add' := fun y₁ y₂ => by
        rw [hψ_eval (y₁ + y₂) (g_of y₁ + g_of y₂) (by rw [map_add, hg_of, hg_of, mul_add])]
        simp only [ψfun, map_add, mul_add]
      map_mul' := fun y₁ y₂ => by
        have hmul : Polynomial.aeval α (Polynomial.C (N_ind : ℤ) * g_of (y₁ * y₂)) =
            Polynomial.aeval α (g_of y₁ * g_of y₂) := by
          rw [map_mul, Polynomial.aeval_C, map_mul, hg_of, hg_of, hg_of]
          simp only [eq_intCast, Int.cast_natCast]
          ring
        have heq := hevalF_well _ _ hmul
        simp only [map_mul] at heq
        have hC : evalF (Polynomial.C (N_ind : ℤ)) = (N_ind : F) := by simp [evalF]
        rw [hC] at heq
        dsimp only [ψfun]
        field_simp [hN_F]
        linear_combination heq }
  refine ⟨ψ, ?_, fun n => map_intCast ψ n⟩
  change ψfun α = a
  rw [hψ_eval α (Polynomial.C (N_ind : ℤ) * Polynomial.X) (by simp)]
  simp [evalF, inv_mul_cancel_left₀ hN_F]

private lemma two_ideals_of_split_roots {L E : Type} [Field L] [NumberField L]
    [Field E] [NumberField E] (α : 𝓞 L) (x : 𝓞 E) (ι : L →ₐ[ℚ] E)
    (hι_α : ι (α : L) = (x : E)) (f U V : ℤ[X]) (hf_monic : f.Monic) (hf_deg2 : 2 ≤ f.natDegree)
    (hf_minL : ∀ g : ℤ[X], Polynomial.aeval (α : L) g = 0 → f ∣ g)
    (N_ind D : ℕ) (hUV : U * f + V * f.derivative = Polynomial.C (D : ℤ))
    (hN_ind : ∀ y : 𝓞 L, ∃ g : ℤ[X], Polynomial.aeval α g = (N_ind : 𝓞 L) * y)
    (S_bad : Finset (HeightOneSpectrum (𝓞 E)))
    (hS_bad : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S_bad →
      Ideal.Quotient.mk v.asIdeal x ∈ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal))
    (p : ℕ) (hp : p.Prime)
    (hndM : ¬ p ∣ N_ind * D * ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal) :
    ∃ P₀ P₁ : Ideal (𝓞 L), P₀.IsMaximal ∧ P₁.IsMaximal ∧ P₀ ≠ P₁ ∧
      Ideal.absNorm P₀ = p ∧ Ideal.absNorm P₁ = p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let ι_int : 𝓞 L →+* 𝓞 E :=
    { toFun := fun y => ⟨ι (y : L), IsIntegral.map (ι.restrictScalars ℤ) y.2⟩
      map_one' := Subtype.ext (map_one ι)
      map_mul' := fun a b => Subtype.ext (map_mul ι a.1 b.1)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun a b => Subtype.ext (map_add ι a.1 b.1) }
  have hι_int_α : ι_int α = x := Subtype.ext hι_α
  letI : Algebra (𝓞 L) (𝓞 E) := RingHom.toAlgebra ι_int
  have hIsInt : Algebra.IsIntegral (𝓞 L) (𝓞 E) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨q, hq, hqe⟩ := y.2
    refine ⟨q.map (algebraMap ℤ (𝓞 L)), hq.map _, ?_⟩
    apply Subtype.ext
    change ((Polynomial.aeval y (q.map (algebraMap ℤ (𝓞 L))) : 𝓞 E) : E) = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (𝓞 L) (𝓞 E)).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ (𝓞 E) :=
      RingHom.ext_int _ _
    rw [hcomp]
    change algebraMap (𝓞 E) E (Polynomial.eval₂ (algebraMap ℤ (𝓞 E)) y q) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp2 : (algebraMap (𝓞 E) E).comp (algebraMap ℤ (𝓞 E)) = algebraMap ℤ E :=
      RingHom.ext_int _ _
    rw [hcomp2]
    exact hqe
  have hndN : ¬ p ∣ N_ind := fun hd => hndM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd D) _)
  have hndD : ¬ p ∣ D := fun hd => hndM (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd N_ind) _)
  let fp : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hfp_monic : fp.Monic := hf_monic.map _
  have hfp_deg : fp.natDegree = f.natDegree := hf_monic.natDegree_map _
  have hfp_sep : IsCoprime fp fp.derivative := by
    have hD_ne : (D : ZMod p) ≠ 0 := fun h0 => hndD ((ZMod.natCast_eq_zero_iff D p).mp h0)
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hUV
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C] at hmap
    refine ⟨Polynomial.C (D : ZMod p)⁻¹ * U.map (Int.castRingHom (ZMod p)),
      Polynomial.C (D : ZMod p)⁻¹ * V.map (Int.castRingHom (ZMod p)), ?_⟩
    calc Polynomial.C (D : ZMod p)⁻¹ * U.map (Int.castRingHom (ZMod p)) * fp +
          Polynomial.C (D : ZMod p)⁻¹ * V.map (Int.castRingHom (ZMod p)) * fp.derivative
        = Polynomial.C (D : ZMod p)⁻¹ *
            (U.map (Int.castRingHom (ZMod p)) * fp +
              V.map (Int.castRingHom (ZMod p)) * fp.derivative) := by ring
      _ = Polynomial.C (D : ZMod p)⁻¹ * Polynomial.C (D : ZMod p) := by rw [hmap]; simp
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD_ne, map_one]
  have hfac_deg1 : ∀ g : (ZMod p)[X], Irreducible g → g ∣ fp → g.natDegree = 1 := by
    intro g hg hdvd
    letI : Fact (Irreducible g) := ⟨hg⟩
    let F : Type := AdjoinRoot g
    have hroot_fp : Polynomial.aeval (AdjoinRoot.root g) fp = 0 := by
      obtain ⟨h, hh⟩ := hdvd
      rw [hh, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    obtain ⟨ψ, hψα, hψZ⟩ := extend_ringHom_from_conductor α f hf_minL N_ind hN_ind hndN
      F (AdjoinRoot.root g) hroot_fp
    let P : Ideal (𝓞 L) := RingHom.ker ψ
    have hPprime : P.IsPrime := RingHom.ker_isPrime ψ
    have hpP : (p : 𝓞 L) ∈ P := by
      change ψ (p : 𝓞 L) = 0
      rw [show (p : 𝓞 L) = ((p : ℤ) : 𝓞 L) from (Int.cast_natCast p).symm, hψZ p, Int.cast_natCast,
        show (p : F) = algebraMap (ZMod p) F (p : ZMod p) from (map_natCast (algebraMap (ZMod p) F) p).symm,
        ZMod.natCast_self, map_zero]
    have hPne : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.mem_bot] at hpP
      have hp0 : (p : L) = 0 := congrArg Subtype.val hpP
      exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
    haveI : Algebra.IsIntegral (𝓞 L) (𝓞 E) := hIsInt
    haveI : P.IsPrime := hPprime
    obtain ⟨Q, hQprime, hQover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E) P (by
        intro a ha
        rw [RingHom.mem_ker] at ha
        have haE : ι (a : L) = 0 := congrArg Subtype.val ha
        have haL : (a : L) = 0 := ι.injective (haE.trans (map_zero ι).symm)
        have ha0 : a = 0 := Subtype.ext haL
        rw [ha0]
        exact P.zero_mem)
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have : (p : 𝓞 L) ∈ Q.comap (algebraMap (𝓞 L) (𝓞 E)) := hQover ▸ hpP
      rw [Ideal.mem_comap, hbot, Ideal.mem_bot] at this
      have hpE0 : (p : 𝓞 E) = 0 := by simpa using this
      have hp0 : (p : E) = 0 := congrArg Subtype.val hpE0
      exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
    let vE : HeightOneSpectrum (𝓞 E) := ⟨Q, hQprime, hQne⟩
    have hvE_not_bad : vE ∉ S_bad := by
      intro hmem
      have hpQ : (p : 𝓞 E) ∈ vE.asIdeal := by
        have h1 : (p : 𝓞 L) ∈ Q.comap (algebraMap (𝓞 L) (𝓞 E)) := hQover ▸ hpP
        simpa [vE] using h1
      have hp_dvd_norm : p ∣ Ideal.absNorm vE.asIdeal := by
        have hmaxE : vE.asIdeal.IsMaximal := vE.isMaximal
        letI : Field (𝓞 E ⧸ vE.asIdeal) := Ideal.Quotient.field vE.asIdeal
        have h0 : (p : 𝓞 E ⧸ vE.asIdeal) = 0 := by
          rw [← map_natCast (Ideal.Quotient.mk vE.asIdeal)]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hpQ
        have hchar : ringChar (𝓞 E ⧸ vE.asIdeal) = p :=
          ((Nat.dvd_prime hp).mp (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one
        have hnorm0 : (Ideal.absNorm vE.asIdeal : 𝓞 E ⧸ vE.asIdeal) = 0 := by
          have := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.absNorm_mem vE.asIdeal)
          simpa using this
        rw [← hchar]
        exact ringChar.dvd hnorm0
      exact hndM (dvd_mul_of_dvd_right (dvd_trans hp_dvd_norm
        (Finset.dvd_prod_of_mem (fun u : HeightOneSpectrum (𝓞 E) => Ideal.absNorm u.asIdeal) hmem)) _)
    obtain ⟨n, hn⟩ := hS_bad vE hvE_not_bad
    have hdiff_Q : algebraMap (𝓞 L) (𝓞 E) (α - (n : 𝓞 L)) ∈ Q := by
      change ι_int (α - (n : 𝓞 L)) ∈ Q
      rw [map_sub, hι_int_α, map_intCast]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (by rw [map_sub, map_intCast, hn, sub_self])
    have hdiff_P : α - (n : 𝓞 L) ∈ P := by
      rw [← hQover]
      exact hdiff_Q
    have hψdiff : ψ (α - (n : 𝓞 L)) = 0 := hdiff_P
    rw [map_sub, hψα, hψZ, sub_eq_zero] at hψdiff
    have hlin : Polynomial.aeval (AdjoinRoot.root g) (Polynomial.X - Polynomial.C (n : ZMod p)) = 0 := by
      simp [hψdiff]
    have hg_dvd : g ∣ Polynomial.X - Polynomial.C (n : ZMod p) := by
      rwa [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at hlin
    have hle1 : g.natDegree ≤ 1 := by
      have hne : Polynomial.X - Polynomial.C (n : ZMod p) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have hle := Polynomial.natDegree_le_of_dvd hg_dvd hne
      rw [Polynomial.natDegree_X_sub_C] at hle
      exact hle
    have hge1 : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      exact hg.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hg.ne_zero, h0]; rfl))
    omega
  have hfp_not_unit : ¬ IsUnit fp := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g₀, hg₀_irred, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hfp_not_unit hfp_monic.ne_zero
  have hg₀_deg : g₀.natDegree = 1 := hfac_deg1 g₀ hg₀_irred hg₀_dvd
  obtain ⟨a₀, ha₀_root⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hg₀_irred.ne_zero, hg₀_deg]; rfl)
  obtain ⟨h, hh⟩ := dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha₀_root) hg₀_dvd
  have hh_ne : h ≠ 0 := fun h0 => hfp_monic.ne_zero (by rw [hh, h0, mul_zero])
  have hh_deg : h.natDegree ≥ 1 := by
    have hdeg := congrArg Polynomial.natDegree hh
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a₀) hh_ne,
      Polynomial.natDegree_X_sub_C, hfp_deg] at hdeg
    omega
  have hh_not_unit : ¬ IsUnit h := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g₁, hg₁_irred, hg₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hh_not_unit hh_ne
  have hg₁_deg : g₁.natDegree = 1 :=
    hfac_deg1 g₁ hg₁_irred (dvd_trans hg₁_dvd ⟨Polynomial.X - Polynomial.C a₀, by rw [hh, mul_comm]⟩)
  obtain ⟨a₁, ha₁_root⟩ := Polynomial.exists_root_of_degree_eq_one
    (by rw [Polynomial.degree_eq_natDegree hg₁_irred.ne_zero, hg₁_deg]; rfl)
  have ha₁_h : h.IsRoot a₁ := (Polynomial.dvd_iff_isRoot).mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha₁_root) hg₁_dvd)
  have ha0_fp : Polynomial.aeval a₀ fp = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.dvd_iff_isRoot).mp ⟨h, hh⟩
  have ha1_fp : Polynomial.aeval a₁ fp = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
    exact (Polynomial.dvd_iff_isRoot).mp
      (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha₁_h)
        ⟨Polynomial.X - Polynomial.C a₀, by rw [hh, mul_comm]⟩)
  have ha01_ne : a₀ ≠ a₁ := by
    intro heq
    subst heq
    have hderiv : fp.derivative.eval a₀ = 0 := by
      have hd := congrArg Polynomial.derivative hh
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
      have hev := congrArg (Polynomial.eval a₀) hd
      simp [ha₁_h.eq_zero] at hev
      exact hev
    obtain ⟨u, v, huv⟩ := hfp_sep
    have hev := congrArg (Polynomial.eval a₀) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev
    have ha0_eval : fp.eval a₀ = 0 := by simpa using ha0_fp
    rw [ha0_eval, hderiv, mul_zero, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  obtain ⟨φ₀, hφ₀α, hφ₀Z⟩ := extend_ringHom_from_conductor α f hf_minL N_ind hN_ind hndN
    (ZMod p) a₀ ha0_fp
  obtain ⟨φ₁, hφ₁α, hφ₁Z⟩ := extend_ringHom_from_conductor α f hf_minL N_ind hN_ind hndN
    (ZMod p) a₁ ha1_fp
  have hφ₀_surj : Function.Surjective φ₀ := fun z => ⟨(z.val : 𝓞 L), by
    have := hφ₀Z z.val; simp at this ⊢⟩
  have hφ₁_surj : Function.Surjective φ₁ := fun z => ⟨(z.val : 𝓞 L), by
    have := hφ₁Z z.val; simp at this ⊢⟩
  let P₀ : Ideal (𝓞 L) := RingHom.ker φ₀
  let P₁ : Ideal (𝓞 L) := RingHom.ker φ₁
  have hP₀_max : P₀.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₀ hφ₀_surj
  have hP₁_max : P₁.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₁ hφ₁_surj
  have hP₀_norm : Ideal.absNorm P₀ = p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have e := RingHom.quotientKerEquivOfSurjective hφ₀_surj
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hP₁_norm : Ideal.absNorm P₁ = p := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have e := RingHom.quotientKerEquivOfSurjective hφ₁_surj
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hP01_ne : P₀ ≠ P₁ := by
    intro heq
    have hmem0 : α - (a₀.val : 𝓞 L) ∈ P₀ := by
      change φ₀ (α - (a₀.val : 𝓞 L)) = 0
      rw [map_sub, hφ₀α, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [heq] at hmem0
    have hmem1 : φ₁ (α - (a₀.val : 𝓞 L)) = 0 := hmem0
    rw [map_sub, hφ₁α, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at hmem1
    exact ha01_ne hmem1.symm
  exact ⟨P₀, P₁, hP₀_max, hP₁_max, hP01_ne, hP₀_norm, hP₁_norm⟩

private lemma minpoly_bezout_int {E : Type} [Field E] [NumberField E] (x : 𝓞 E) :
    ∃ (U V : ℤ[X]) (D : ℕ), 0 < D ∧
      U * minpoly ℤ (x : E) + V * (minpoly ℤ (x : E)).derivative = Polynomial.C (D : ℤ) := by
  classical
  obtain ⟨f, hf_eq⟩ : ∃ f, f = minpoly ℤ (x : E) := ⟨_, rfl⟩
  obtain ⟨fQ, hfQ_eq⟩ : ∃ fQ, fQ = minpoly ℚ (x : E) := ⟨_, rfl⟩
  have hf_map_eq : f.map (algebraMap ℤ ℚ) = fQ := by
    rw [hf_eq, hfQ_eq]
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ x.2).symm
  have hfQ_irred : Irreducible fQ := by
    rw [hfQ_eq]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (x : E))
  have hfQ_sep : fQ.Separable := PerfectField.separable_iff_squarefree.mpr hfQ_irred.squarefree
  obtain ⟨U₀, V₀, hUV₀⟩ := hfQ_sep
  let D : ℕ := (∏ k ∈ U₀.support, (U₀.coeff k).den) * (∏ k ∈ V₀.support, (V₀.coeff k).den)
  have hDpos : 0 < D :=
    Nat.mul_pos (Finset.prod_pos fun k _ => (U₀.coeff k).pos)
      (Finset.prod_pos fun k _ => (V₀.coeff k).pos)
  obtain ⟨U, hU⟩ := clear_rat_poly U₀ D (fun k hk => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hk) _)
  obtain ⟨V, hV⟩ := clear_rat_poly V₀ D (fun k hk => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hk) _)
  refine ⟨U, V, D, hDpos, ?_⟩
  rw [← hf_eq]
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU, hV,
    ← Polynomial.derivative_map, hf_map_eq, Polynomial.map_C]
  calc Polynomial.C (D : ℚ) * U₀ * fQ + Polynomial.C (D : ℚ) * V₀ * fQ.derivative
      = Polynomial.C (D : ℚ) * (U₀ * fQ + V₀ * fQ.derivative) := by ring
    _ = Polynomial.C (D : ℚ) := by rw [hUV₀, mul_one]
    _ = Polynomial.C ((algebraMap ℤ ℚ) (D : ℤ)) := by simp

private lemma rat_of_cofinite_prime_subfield {E : Type} [Field E] [NumberField E] (r : E)
    (hred : ∃ (b c : 𝓞 E), c ≠ 0 ∧ (c : E) * r = (b : E) ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 E) in cofinite,
        letI : v.asIdeal.IsMaximal := v.isMaximal
        letI : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
        Ideal.Quotient.mk v.asIdeal c ≠ 0 →
          Ideal.Quotient.mk v.asIdeal b / Ideal.Quotient.mk v.asIdeal c ∈
            Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal)) :
    ∃ q : ℚ, r = (q : E) := by
  classical
  by_contra hnotrat
  obtain ⟨m, hmpos, hmx_int⟩ := exists_nat_mul_isIntegral r
  let x : 𝓞 E := ⟨(m : E) * r, hmx_int⟩
  have hx_notrat : ¬ ∃ q : ℚ, (x : E) = (q : E) := by
    rintro ⟨q, hq⟩
    apply hnotrat
    refine ⟨q / m, ?_⟩
    have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos)
    push_cast
    rw [eq_div_iff hmE, mul_comm]
    exact hq
  obtain ⟨b, c, hc0, hcr, hred_ev⟩ := hred
  have hx_ev : ∀ᶠ v : HeightOneSpectrum (𝓞 E) in cofinite,
      Ideal.Quotient.mk v.asIdeal x ∈ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal) := by
    filter_upwards [hred_ev, eventually_not_mem_prime hc0] with v hv hvc
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hc_ne : Ideal.Quotient.mk v.asIdeal c ≠ 0 :=
      fun h0 => hvc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    obtain ⟨n, hn⟩ := hv hc_ne
    refine ⟨(m : ℤ) * n, ?_⟩
    have hxc : x * c = (m : 𝓞 E) * b := by
      apply Subtype.ext
      push_cast
      calc ((m : E) * r) * (c : E) = (m : E) * ((c : E) * r) := by ring
        _ = (m : E) * (b : E) := by rw [hcr]
    have hqeq := congrArg (Ideal.Quotient.mk v.asIdeal) hxc
    rw [map_mul, map_mul, map_natCast] at hqeq
    have h1 : Ideal.Quotient.mk v.asIdeal x =
        (m : 𝓞 E ⧸ v.asIdeal) * (Ideal.Quotient.mk v.asIdeal b / Ideal.Quotient.mk v.asIdeal c) := by
      rw [mul_div_assoc', eq_div_iff hc_ne]
      exact hqeq
    rw [h1, ← hn]
    push_cast
    rfl
  let f : ℤ[X] := minpoly ℤ (x : E)
  have hf_monic : f.Monic := minpoly.monic hmx_int
  have hf_map_eq : f.map (algebraMap ℤ ℚ) = minpoly ℚ (x : E) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hmx_int).symm
  have hf_deg2 : 2 ≤ f.natDegree := by
    have hpos : 0 < f.natDegree := minpoly.natDegree_pos hmx_int
    by_contra hlt
    have hdeg1 : f.natDegree = 1 := by omega
    have hlin : f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      ext k
      rcases k with _ | _ | k
      · simp
      · have hlc1 : f.coeff 1 = 1 := by rw [← hdeg1]; exact hf_monic.leadingCoeff
        rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C]
        simp [hlc1]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 2)]
        simp
    have h0 : Polynomial.aeval (x : E) f = 0 := minpoly.aeval ℤ (x : E)
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    apply hx_notrat
    refine ⟨-(f.coeff 0 : ℚ), ?_⟩
    push_cast
    exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨U, V, D, hDpos, hUV⟩ := minpoly_bezout_int x
  have hfQ_irred : Irreducible (minpoly ℚ (x : E)) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (x : E))
  letI : Fact (Irreducible (minpoly ℚ (x : E))) := ⟨hfQ_irred⟩
  let L : Type := AdjoinRoot (minpoly ℚ (x : E))
  haveI : FiniteDimensional ℚ L := (AdjoinRoot.powerBasis hfQ_irred.ne_zero).finite
  haveI : NumberField L := ⟨⟩
  let αL : L := AdjoinRoot.root (minpoly ℚ (x : E))
  have hcomp_ZL : (algebraMap ℚ L).comp (algebraMap ℤ ℚ) = algebraMap ℤ L := RingHom.ext_int _ _
  have hαL_int : IsIntegral ℤ αL := by
    refine ⟨f, hf_monic, ?_⟩
    have h1 : Polynomial.aeval αL (f.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hf_map_eq, Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root (minpoly ℚ (x : E))
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_ZL] at h1
    exact h1
  let α : 𝓞 L := ⟨αL, hαL_int⟩
  have hgenL : ∀ z : L, ∃ p : ℚ[X], Polynomial.aeval αL p = z := fun z => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    exact ⟨p, AdjoinRoot.aeval_eq p⟩
  obtain ⟨N_ind, hN_ind_pos, hN_ind⟩ := exists_conductor_nat α hgenL
  let ι : L →ₐ[ℚ] E :=
    AdjoinRoot.liftAlgHom (minpoly ℚ (x : E)) (Algebra.ofId ℚ E) (x : E) (minpoly.aeval ℚ (x : E))
  have hι_α : ι αL = (x : E) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hf_minL : ∀ g : ℤ[X], Polynomial.aeval (α : L) g = 0 → f ∣ g := by
    intro g hg
    have hQ0 : Polynomial.aeval αL (g.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_ZL]
      exact hg
    have hminL : minpoly ℚ αL = minpoly ℚ (x : E) := by
      have h1 := minpoly.algHom_eq ι ι.injective αL
      rw [hι_α] at h1
      exact h1.symm
    have hdvdQ : minpoly ℚ (x : E) ∣ g.map (algebraMap ℤ ℚ) := by
      rw [← hminL]
      exact minpoly.dvd ℚ αL hQ0
    rw [← hf_map_eq] at hdvdQ
    exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map ℚ
      hf_monic.isPrimitive).mpr hdvdQ
  have hbad_fin : {v : HeightOneSpectrum (𝓞 E) |
      Ideal.Quotient.mk v.asIdeal x ∉ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal)}.Finite :=
    Filter.eventually_cofinite.mp hx_ev
  let S_bad : Finset (HeightOneSpectrum (𝓞 E)) := hbad_fin.toFinset
  have hS_bad : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S_bad →
      Ideal.Quotient.mk v.asIdeal x ∈ Set.range (Int.cast : ℤ → 𝓞 E ⧸ v.asIdeal) := by
    intro v hv
    by_contra hnot
    exact hv (hbad_fin.mem_toFinset.mpr hnot)
  let M : ℕ := N_ind * D * ∏ v ∈ S_bad, Ideal.absNorm v.asIdeal
  have hMpos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos hN_ind_pos hDpos)
      (Finset.prod_pos fun v _ => Nat.pos_of_ne_zero
        (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  exact exists_prime_not_two_ideals_of_absNorm L M hMpos fun p hp hndM =>
    two_ideals_of_split_roots α x ι hι_α f U V hf_monic hf_deg2 hf_minL N_ind D hUV hN_ind
      S_bad hS_bad p hp hndM

/- ### Part 4: Logarithmic derivative from vanishing p-curvature in characteristic p -/

private lemma exists_logDeriv_of_goodAt {F : Type*} [Field F] (f : RatFunc F) (p : ℕ)
    (hzero : ∀ y : Fin 1 → RatFunc F,
      Nat.iterate (connection (Matrix.of fun (_ _ : Fin 1) => f)) p y = 0) :
    ∃ A B : F[X], A ≠ 0 ∧ B ≠ 0 ∧
      f = algebraMap F[X] (RatFunc F) (A.derivative * B - A * B.derivative) /
        algebraMap F[X] (RatFunc F) (A * B) := by
  classical
  let A_mat : Matrix (Fin 1) (Fin 1) (RatFunc F) := Matrix.of fun _ _ => f
  let y₀ : Fin 1 → RatFunc F := fun _ => 1
  have hz0 : (Nat.iterate (connection A_mat) 0 y₀) 0 ≠ 0 := by simp [y₀]
  have hzp : (Nat.iterate (connection A_mat) p y₀) 0 = 0 := by
    rw [hzero y₀]; rfl
  have hex : ∃ k : ℕ, (Nat.iterate (connection A_mat) k y₀) 0 = 0 := ⟨p, hzp⟩
  let k := Nat.find hex
  have hk0 : (Nat.iterate (connection A_mat) k y₀) 0 = 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk0
    exact hz0 hk0
  let u : RatFunc F := (Nat.iterate (connection A_mat) (k - 1) y₀) 0
  have hu0 : u ≠ 0 := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
  have hstep : rationalDerivative u - f * u = 0 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Function.iterate_succ_apply'] at hk0
    simpa [connection, A_mat, u] using hk0
  have hf_eq : f = rationalDerivative u / u := by
    rw [eq_div_iff hu0]
    exact (sub_eq_zero.mp hstep).symm
  have hnum0 : u.num ≠ 0 := by
    intro h0
    apply hu0
    rw [← RatFunc.num_div_denom u, h0, map_zero, zero_div]
  have hden0 : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  refine ⟨u.num, u.denom, hnum0, hden0, ?_⟩
  have h1 := ratDeriv_div_algebraMap u.num u.denom hden0
  rw [RatFunc.num_div_denom u] at h1
  have hu_inv : u⁻¹ = (algebraMap F[X] (RatFunc F) u.num / algebraMap F[X] (RatFunc F) u.denom)⁻¹ :=
    congrArg Inv.inv (RatFunc.num_div_denom u).symm
  have hn0 : algebraMap F[X] (RatFunc F) u.num ≠ 0 := RatFunc.algebraMap_ne_zero hnum0
  have hd0 : algebraMap F[X] (RatFunc F) u.denom ≠ 0 := RatFunc.algebraMap_ne_zero hden0
  rw [hf_eq, div_eq_mul_inv, h1, hu_inv, map_mul]
  field_simp [hn0, hd0]

/- ### Part 5: Polynomial clearing of denominators and algebraic properties from a.e. primes -/

private lemma exists_integral_clear_poly {K : Type*} [Field K] [NumberField K] (p : K[X]) :
    ∃ (c : ℕ) (p₁ : (𝓞 K)[X]), 0 < c ∧
      p₁.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * p := by
  classical
  have hcoeff : ∀ k ∈ p.support, ∃ (n : ℕ) (a : 𝓞 K), 0 < n ∧ (a : K) = (n : K) * p.coeff k := by
    intro k _
    obtain ⟨n, hn, hint⟩ := exists_nat_mul_isIntegral (p.coeff k)
    exact ⟨n, ⟨(n : K) * p.coeff k, hint⟩, hn, rfl⟩
  let n_k : ℕ → ℕ := fun k => if h : k ∈ p.support then Classical.choose (hcoeff k h) else 1
  let a_k : ℕ → 𝓞 K := fun k =>
    if h : k ∈ p.support then Classical.choose (Classical.choose_spec (hcoeff k h)) else 0
  have hspec : ∀ k ∈ p.support, 0 < n_k k ∧ (a_k k : K) = (n_k k : K) * p.coeff k := by
    intro k hk
    simpa only [n_k, a_k, dif_pos hk] using Classical.choose_spec (Classical.choose_spec (hcoeff k hk))
  let c : ℕ := ∏ k ∈ p.support, n_k k
  have hc : 0 < c := Finset.prod_pos fun k hk => (hspec k hk).1
  let p₁ : (𝓞 K)[X] := ∑ k ∈ p.support,
    Polynomial.monomial k (((c / n_k k : ℕ) : 𝓞 K) * a_k k)
  refine ⟨c, p₁, hc, ?_⟩
  rw [Polynomial.map_sum]
  ext k
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.map_monomial, Polynomial.coeff_monomial, ↓reduceIte,
        map_mul, map_natCast]
      have hdvd : n_k k ∣ c := Finset.dvd_prod_of_mem _ hk
      have hmul : ((c / n_k k : ℕ) : K) * (n_k k : K) = (c : K) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hak : algebraMap (𝓞 K) K (a_k k) = (n_k k : K) * p.coeff k := (hspec k hk).2
      rw [hak, ← mul_assoc, hmul]
    · intro j _ hjk
      simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]
    · intro hnk; exact absurd hk hnk
  · have hk0 : p.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [hk0, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    simp [Polynomial.map_monomial, Polynomial.coeff_monomial, hjk]

private lemma cofinite_neBot_heightOneSpectrum (K : Type*) [Field K] [NumberField K] :
    (cofinite : Filter (HeightOneSpectrum (𝓞 K))).NeBot := by
  classical
  rw [Filter.neBot_iff]
  intro hbot
  have hfin : (Set.univ : Set (HeightOneSpectrum (𝓞 K))).Finite := by
    have hmem : (∅ : Set (HeightOneSpectrum (𝓞 K))) ∈ (cofinite : Filter (HeightOneSpectrum (𝓞 K))) := by
      rw [hbot]; exact Filter.mem_bot
    simpa using Filter.mem_cofinite.mp hmem
  let M0 : ℕ := ∏ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (M0 + 1)
  have hspan_ne : Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) ≠ ⊤ := by
    intro htop
    have h1 : (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))).absNorm = p ^ Module.finrank ℤ (𝓞 K) :=
      Ideal.absNorm_span_natCast p
    rw [htop, Ideal.absNorm_top] at h1
    have hfr : 0 < Module.finrank ℤ (𝓞 K) := Module.finrank_pos
    have hgt1 : 1 < p ^ Module.finrank ℤ (𝓞 K) := one_lt_pow₀ hp_prime.one_lt (by omega)
    omega
  obtain ⟨Q, hQmax, hpQ⟩ := Ideal.exists_le_maximal _ hspan_ne
  have hQne : Q ≠ ⊥ := by
    intro hbotQ
    have hp_mem : (p : 𝓞 K) ∈ Q := hpQ (Ideal.subset_span (Set.mem_singleton _))
    rw [hbotQ, Ideal.mem_bot] at hp_mem
    have : (p : K) = 0 := congrArg Subtype.val hp_mem
    exact hp_prime.ne_zero (Nat.cast_eq_zero.mp this)
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQmax.isPrime, hQne⟩
  have hp_dvd : p ∣ Ideal.absNorm v.asIdeal := by
    haveI : v.asIdeal.IsMaximal := hQmax
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := hpQ (Ideal.subset_span (Set.mem_singleton _))
    have h0 : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal)]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp_mem
    have hchar : ringChar (𝓞 K ⧸ v.asIdeal) = p :=
      ((Nat.dvd_prime hp_prime).mp (ringChar.dvd h0)).resolve_left CharP.ringChar_ne_one
    have hnorm0 : (Ideal.absNorm v.asIdeal : 𝓞 K ⧸ v.asIdeal) = 0 := by
      have := (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.absNorm_mem v.asIdeal)
      simpa using this
    rw [← hchar]
    exact ringChar.dvd hnorm0
  have hv_mem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr trivial
  have hpdvdM : p ∣ M0 := dvd_trans hp_dvd (Finset.dvd_prod_of_mem _ hv_mem)
  have hM0_pos : 0 < M0 := Finset.prod_pos fun w _ =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  have := Nat.le_of_dvd hM0_pos hpdvdM
  omega

private lemma natDegree_lt_of_logDeriv {F : Type*} [Field F] {P Q A B : F[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (heq : P * (A * B) = Q * (A.derivative * B - A * B.derivative)) :
    P.natDegree < Q.natDegree := by
  have hAB : A * B ≠ 0 := mul_ne_zero hA hB
  have hPA : P * (A * B) ≠ 0 := mul_ne_zero hP hAB
  have hnum0 : A.derivative * B - A * B.derivative ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; exact hPA heq
  have hdeg_eq := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_mul hP hAB, Polynomial.natDegree_mul hQ hnum0] at hdeg_eq
  have hdeg_lt : (A.derivative * B - A * B.derivative).natDegree < (A * B).natDegree := by
    have h1 : (A.derivative * B).natDegree < (A * B).natDegree ∨ A.derivative * B = 0 := by
      by_cases hAd : A.derivative = 0
      · exact Or.inr (by simp [hAd])
      · left
        rw [Polynomial.natDegree_mul hAd hB, Polynomial.natDegree_mul hA hB]
        have hpos : 0 < A.natDegree := by
          by_contra h0
          have hd0 : A.natDegree = 0 := by omega
          have hA_eq : A = Polynomial.C (A.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hA_eq, Polynomial.derivative_C] at hAd
          exact hAd rfl
        have hlt := Polynomial.natDegree_derivative_lt (by omega : A.natDegree ≠ 0)
        omega
    have h2 : (A * B.derivative).natDegree < (A * B).natDegree ∨ A * B.derivative = 0 := by
      by_cases hBd : B.derivative = 0
      · exact Or.inr (by simp [hBd])
      · left
        rw [Polynomial.natDegree_mul hA hBd, Polynomial.natDegree_mul hA hB]
        have hpos : 0 < B.natDegree := by
          by_contra h0
          have hd0 : B.natDegree = 0 := by omega
          have hB_eq : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hB_eq, Polynomial.derivative_C] at hBd
          exact hBd rfl
        have hlt := Polynomial.natDegree_derivative_lt (by omega : B.natDegree ≠ 0)
        omega
    have hsub_le := Polynomial.natDegree_sub_le (A.derivative * B) (A * B.derivative)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact lt_of_le_of_lt hsub_le (max_lt h1 h2)
    · rw [h2, sub_zero]; exact h1
    · rw [h1, zero_sub, Polynomial.natDegree_neg]; exact h2
    · rw [h1, h2, sub_self] at hnum0; exact absurd rfl hnum0
  omega

private lemma factor_out_irred {F : Type*} [Field F] {q : F[X]} (hq : Irreducible q)
    (P : F[X]) (hP : P ≠ 0) :
    ∃ (a : ℕ) (P₀ : F[X]), P = q ^ a * P₀ ∧ ¬ q ∣ P₀ := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hdvd : q ∣ P
    · obtain ⟨R, rfl⟩ := hdvd
      have hR0 : R ≠ 0 := right_ne_zero_of_mul hP
      have hq_pos : 0 < q.natDegree := by
        by_contra h0
        have : q.natDegree = 0 := by omega
        exact hq.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hq.ne_zero, this]; rfl))
      have hR_lt : R.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul hq.ne_zero hR0]
        omega
      obtain ⟨a, P₀, hR_eq, hnd⟩ := ih R.natDegree hR_lt R hR0 rfl
      refine ⟨a + 1, P₀, ?_, hnd⟩
      rw [hR_eq, pow_succ']; ring
    · exact ⟨0, P, by simp, hdvd⟩

private lemma not_sq_dvd_of_logDeriv {F : Type*} [Field F] {P Q A B q : F[X]}
    (hcop : IsCoprime P Q) (hA : A ≠ 0) (hB : B ≠ 0) (hq : Irreducible q)
    (heq : P * (A * B) = Q * (A.derivative * B - A * B.derivative)) :
    ¬ (q ^ 2 ∣ Q) := by
  intro hq2
  have hqp : Prime q := hq.prime
  have hndP : ¬ q ∣ P := by
    intro hqP
    obtain ⟨U, V, hUV⟩ := hcop
    have hqQ : q ∣ Q := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hq2
    have hq1 : q ∣ 1 := by
      rw [← hUV]
      exact dvd_add (dvd_mul_of_dvd_right hqP U) (dvd_mul_of_dvd_right hqQ V)
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
  obtain ⟨a, A₀, rfl, hndA₀⟩ := factor_out_irred hq A hA
  obtain ⟨b, B₀, rfl, hndB₀⟩ := factor_out_irred hq B hB
  have hAB0 : ¬ q ∣ (A₀ * B₀) := fun hd => (hqp.dvd_or_dvd hd).elim hndA₀ hndB₀
  have hnum_dvd : q ^ (a + b - 1) ∣
      ((q ^ a * A₀).derivative * (q ^ b * B₀) - (q ^ a * A₀) * (q ^ b * B₀).derivative) := by
    by_cases hab : a + b = 0
    · rw [hab]; simp
    · rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_pow]
      have h1 : q ^ (a + b - 1) ∣ Polynomial.C (a : F) * q ^ (a - 1) * q.derivative * A₀ * (q ^ b * B₀) := by
        cases a with
        | zero => simp
        | succ a' =>
          have he : a' + b = a' + 1 + b - 1 := by omega
          refine ⟨Polynomial.C ((a' + 1 : ℕ) : F) * q.derivative * A₀ * B₀, ?_⟩
          rw [show a' + 1 - 1 = a' by omega, ← he, pow_add]; ring
      have h2 : q ^ (a + b - 1) ∣ q ^ a * A₀.derivative * (q ^ b * B₀) := by
        refine dvd_trans (pow_dvd_pow q (by omega : a + b - 1 ≤ a + b)) ?_
        refine ⟨A₀.derivative * B₀, ?_⟩; rw [pow_add]; ring
      have h3 : q ^ (a + b - 1) ∣ (q ^ a * A₀) * (Polynomial.C (b : F) * q ^ (b - 1) * q.derivative * B₀) := by
        cases b with
        | zero => simp
        | succ b' =>
          have he : a + b' = a + (b' + 1) - 1 := by omega
          refine ⟨Polynomial.C ((b' + 1 : ℕ) : F) * q.derivative * A₀ * B₀, ?_⟩
          rw [show b' + 1 - 1 = b' by omega, ← he, pow_add]; ring
      have h4 : q ^ (a + b - 1) ∣ (q ^ a * A₀) * (q ^ b * B₀.derivative) := by
        refine dvd_trans (pow_dvd_pow q (by omega : a + b - 1 ≤ a + b)) ?_
        refine ⟨A₀ * B₀.derivative, ?_⟩; rw [pow_add]; ring
      have hexp :
          (Polynomial.C (a : F) * q ^ (a - 1) * q.derivative * A₀ + q ^ a * A₀.derivative) * (q ^ b * B₀) -
            q ^ a * A₀ * (Polynomial.C (b : F) * q ^ (b - 1) * q.derivative * B₀ + q ^ b * B₀.derivative) =
          (Polynomial.C (a : F) * q ^ (a - 1) * q.derivative * A₀ * (q ^ b * B₀) + q ^ a * A₀.derivative * (q ^ b * B₀)) -
            (q ^ a * A₀ * (Polynomial.C (b : F) * q ^ (b - 1) * q.derivative * B₀) + q ^ a * A₀ * (q ^ b * B₀.derivative)) := by
        ring
      rw [hexp]
      exact dvd_sub (dvd_add h1 h2) (dvd_add h3 h4)
  have htotal : q ^ (a + b + 1) ∣ P * (q ^ a * A₀ * (q ^ b * B₀)) := by
    rw [heq]
    have hmul := mul_dvd_mul hq2 hnum_dvd
    rw [← pow_add] at hmul
    exact dvd_trans (pow_dvd_pow q (by omega : a + b + 1 ≤ 2 + (a + b - 1))) hmul
  have hrearr : P * (q ^ a * A₀ * (q ^ b * B₀)) = q ^ (a + b) * (P * (A₀ * B₀)) := by
    rw [pow_add]; ring
  rw [hrearr, pow_succ] at htotal
  obtain ⟨C, hC⟩ := htotal
  have hqab0 : q ^ (a + b) ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hcancel : P * (A₀ * B₀) = q * C := mul_left_cancel₀ hqab0 (by rw [hC, mul_assoc])
  have hqdvd : q ∣ P * (A₀ * B₀) := ⟨C, hcancel⟩
  exact (hqp.dvd_or_dvd hqdvd).elim hndP hAB0

private lemma residue_in_prime_subfield_of_logDeriv {F : Type*} [Field F] {P Q A B : F[X]}
    (hcop : IsCoprime P Q) (hA : A ≠ 0) (hB : B ≠ 0) (α : F)
    (hQα : Q.eval α = 0) (hQ'α : Q.derivative.eval α ≠ 0)
    (heq : P * (A * B) = Q * (A.derivative * B - A * B.derivative)) :
    P.eval α / Q.derivative.eval α ∈ Set.range (Int.cast : ℤ → F) := by
  have hlin_irred : Irreducible (Polynomial.X - Polynomial.C α) :=
    Polynomial.irreducible_X_sub_C α
  obtain ⟨S, hQS⟩ := (Polynomial.dvd_iff_isRoot).mpr hQα
  have hSα : S.eval α = Q.derivative.eval α := by
    have hd := congrArg Polynomial.derivative hQS
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
    have hev := congrArg (Polynomial.eval α) hd
    simp at hev
    exact hev.symm
  obtain ⟨a, A₀, rfl, hndA₀⟩ := factor_out_irred hlin_irred A hA
  obtain ⟨b, B₀, rfl, hndB₀⟩ := factor_out_irred hlin_irred B hB
  have hA₀α : A₀.eval α ≠ 0 := fun h0 => hndA₀ ((Polynomial.dvd_iff_isRoot).mpr h0)
  have hB₀α : B₀.eval α ≠ 0 := fun h0 => hndB₀ ((Polynomial.dvd_iff_isRoot).mpr h0)
  have hPα : P.eval α ≠ 0 := by
    intro h0
    obtain ⟨U, V, hUV⟩ := hcop
    have hev := congrArg (Polynomial.eval α) hUV
    simp [h0, hQα] at hev
  have hab_pos : 1 ≤ a + b := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    have hev := congrArg (Polynomial.eval α) heq
    simp [hQα] at hev
    rcases hev with h1 | h2 | h3
    · exact hPα h1
    · exact hA₀α h2
    · exact hB₀α h3
  let Lx := Polynomial.X - Polynomial.C α
  have hLx_ne : Lx ≠ 0 := Polynomial.X_sub_C_ne_zero α
  have hLx_deriv : Lx.derivative = 1 := Polynomial.derivative_X_sub_C α
  have hnum_eq :
      (Lx ^ a * A₀).derivative * (Lx ^ b * B₀) - (Lx ^ a * A₀) * (Lx ^ b * B₀).derivative =
      Lx ^ (a + b - 1) * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
        Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative)) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_pow, hLx_deriv]
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add,
          Nat.add_sub_cancel, zero_sub, mul_one]
        rw [pow_succ']
        ring
    | succ a' =>
      cases b with
      | zero =>
        simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, add_zero,
          Nat.add_sub_cancel, sub_zero, mul_one]
        rw [pow_succ']
        ring
      | succ b' =>
        have h1 : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
        have h2 : a' + 1 - 1 = a' := by omega
        have h3 : b' + 1 - 1 = b' := by omega
        rw [h1, h2, h3]
        simp only [pow_succ, pow_add, mul_one]
        ring
  rw [hnum_eq, hQS] at heq
  have hrearrL : P * (Lx ^ a * A₀ * (Lx ^ b * B₀)) = Lx ^ (a + b) * (P * A₀ * B₀) := by
    rw [pow_add]; ring
  have hrearrR : Lx * S * (Lx ^ (a + b - 1) * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
      Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative))) =
      Lx ^ (a + b) * (S * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
        Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative))) := by
    have hpow : Lx * Lx ^ (a + b - 1) = Lx ^ (a + b) := by
      rw [← pow_succ', Nat.sub_add_cancel hab_pos]
    calc Lx * S * (Lx ^ (a + b - 1) * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
            Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative)))
        = (Lx * Lx ^ (a + b - 1)) * (S * ((Polynomial.C (a : F) - Polynomial.C (b : F)) * A₀ * B₀ +
            Lx * (A₀.derivative * B₀ - A₀ * B₀.derivative))) := by ring
      _ = _ := by rw [hpow]
  rw [hrearrL, hrearrR] at heq
  have hcancel := mul_left_cancel₀ (pow_ne_zero (a + b) hLx_ne) heq
  have hev := congrArg (Polynomial.eval α) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C, Lx, Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
  rw [hSα] at hev
  refine ⟨(a : ℤ) - (b : ℤ), ?_⟩
  push_cast
  rw [eq_div_iff hQ'α]
  have hABne : A₀.eval α * B₀.eval α ≠ 0 := mul_ne_zero hA₀α hB₀α
  apply mul_right_cancel₀ hABne
  linear_combination -hev

/- ### Part 6: Extending a derivation to a simple separable algebraic extension -/

private noncomputable def polyMapDer {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D₀ : Derivation K F F) (p : F[X]) : F[X] :=
  ∑ i ∈ p.support, Polynomial.monomial i (D₀ (p.coeff i))

private lemma polyMapDer_coeff {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D₀ : Derivation K F F) (p : F[X]) (n : ℕ) :
    (polyMapDer D₀ p).coeff n = D₀ (p.coeff n) := by
  classical
  unfold polyMapDer
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hin; simp [Polynomial.coeff_monomial, hin]
    · intro h; exact absurd hn h
  · have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, map_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hin : i ≠ n := fun h => hn (h ▸ hi)
    simp [Polynomial.coeff_monomial, hin]

private lemma polyMapDer_add {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D₀ : Derivation K F F) (p q : F[X]) :
    polyMapDer D₀ (p + q) = polyMapDer D₀ p + polyMapDer D₀ q := by
  ext n
  simp [polyMapDer_coeff, map_add]

private lemma polyMapDer_smul {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D₀ : Derivation K F F) (c : K) (p : F[X]) :
    polyMapDer D₀ (c • p) = c • polyMapDer D₀ p := by
  ext n
  simp [polyMapDer_coeff, map_smul]

private lemma polyMapDer_mul {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D₀ : Derivation K F F) (p q : F[X]) :
    polyMapDer D₀ (p * q) = polyMapDer D₀ p * q + p * polyMapDer D₀ q := by
  ext n
  rw [polyMapDer_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [D₀.leibniz, smul_eq_mul, smul_eq_mul, polyMapDer_coeff, polyMapDer_coeff]
  ring

private lemma polyMapDer_C {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D₀ : Derivation K F F) (a : F) :
    polyMapDer D₀ (Polynomial.C a) = Polynomial.C (D₀ a) := by
  ext n
  cases n with
  | zero => simp [polyMapDer_coeff]
  | succ n => simp [polyMapDer_coeff]

private lemma exists_derivation_adjoinRoot {K : Type} [Field K] [CharZero K]
    (D₀ : Derivation K (RatFunc K) (RatFunc K))
    (M : (RatFunc K)[X]) (hM : Irreducible M) :
    letI : Fact (Irreducible M) := ⟨hM⟩
    let L : Type := AdjoinRoot M
    ∃ D : Derivation K L L,
      ∀ f : RatFunc K, D (algebraMap (RatFunc K) L f) = algebraMap (RatFunc K) L (D₀ f) := by
  letI : Fact (Irreducible M) := ⟨hM⟩
  let L : Type := AdjoinRoot M
  let y : L := AdjoinRoot.root M
  have hMdeg_pos : 0 < M.natDegree := by
    by_contra h0
    have hd0 : M.natDegree = 0 := by omega
    exact hM.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hM.ne_zero, hd0]; rfl))
  have hM'_ne : M.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : (RatFunc K)[X] => p.coeff (M.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hMdeg_pos] at hc
    have hlc : M.coeff M.natDegree ≠ 0 := M.leadingCoeff_ne_zero.mpr hM.ne_zero
    have hdeg_ne : ((M.natDegree : ℕ) : RatFunc K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : M.coeff M.natDegree * ((M.natDegree : ℕ) : RatFunc K) = 0 := by
      have hsub : ((M.natDegree - 1 : ℕ) : RatFunc K) + 1 = (M.natDegree : RatFunc K) := by
        exact_mod_cast Nat.sub_add_cancel hMdeg_pos
      rwa [hsub] at hc
    exact mul_ne_zero hlc hdeg_ne hmul
  have hM'_y_ne : Polynomial.aeval y M.derivative ≠ 0 := by
    intro h0
    have hdvd : M ∣ M.derivative := by rwa [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hM'_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : M.natDegree ≠ 0)
    omega
  let c : L := - Polynomial.aeval y (polyMapDer D₀ M) / Polynomial.aeval y M.derivative
  let δ : (RatFunc K)[X] → L := fun p =>
    Polynomial.aeval y (polyMapDer D₀ p) + Polynomial.aeval y p.derivative * c
  have hδ_add : ∀ p q, δ (p + q) = δ p + δ q := fun p q => by
    dsimp only [δ]
    rw [polyMapDer_add, Polynomial.derivative_add, map_add, map_add]
    ring
  have hδ_mul : ∀ p q, δ (p * q) = δ p * Polynomial.aeval y q + Polynomial.aeval y p * δ q := fun p q => by
    dsimp only [δ]
    rw [polyMapDer_mul, Polynomial.derivative_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    ring
  have hδ_M : δ M = 0 := by
    dsimp only [δ, c]
    rw [mul_div_cancel₀ _ hM'_y_ne]
    ring
  have hδ_ideal : ∀ p ∈ Ideal.span ({M} : Set (RatFunc K)[X]), δ p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [hδ_mul, hδ_M, zero_mul, zero_add, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hδ_eq : ∀ p q : (RatFunc K)[X], AdjoinRoot.mk M p = AdjoinRoot.mk M q → δ p = δ q := by
    intro p q hpq
    have hsub : AdjoinRoot.mk M (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hmem : p - q ∈ Ideal.span ({M} : Set (RatFunc K)[X]) :=
      (Ideal.Quotient.eq_zero_iff_mem).mp hsub
    have h0 := hδ_ideal (p - q) hmem
    have hadd : δ p = δ (p - q) + δ q := by rw [← hδ_add, sub_add_cancel]
    rw [hadd, h0, zero_add]
  have hsmul_L : ∀ (a : K) (z : L), a • z = algebraMap (RatFunc K) L (algebraMap K (RatFunc K) a) * z := by
    intro a z
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K (RatFunc K) L]
  have hsmul_poly : ∀ (a : K) (p : (RatFunc K)[X]),
      a • p = Polynomial.C (algebraMap K (RatFunc K) a) * p := by
    intro a p
    ext n
    simp [Algebra.smul_def]
  have hδ_smul : ∀ (a : K) (p : (RatFunc K)[X]), δ (a • p) = a • δ p := by
    intro a p
    dsimp only [δ]
    rw [polyMapDer_smul, hsmul_poly a (polyMapDer D₀ p), hsmul_poly a p,
      Polynomial.derivative_C_mul, map_mul, map_mul, Polynomial.aeval_C, hsmul_L]
    ring
  let Dfun : L → L := fun z => δ (Classical.choose (AdjoinRoot.mk_surjective z))
  have hDfun_mk : ∀ p : (RatFunc K)[X], Dfun (AdjoinRoot.mk M p) = δ p := fun p =>
    hδ_eq _ _ (Classical.choose_spec (AdjoinRoot.mk_surjective (AdjoinRoot.mk M p)))
  let D : Derivation K L L :=
    { toFun := Dfun
      map_add' := fun z₁ z₂ => by
        obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective z₁
        obtain ⟨p₂, rfl⟩ := AdjoinRoot.mk_surjective z₂
        rw [← map_add, hDfun_mk, hDfun_mk, hDfun_mk, hδ_add]
      map_smul' := fun a z => by
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
        have hmk_smul : a • AdjoinRoot.mk M p = AdjoinRoot.mk M (a • p) := by
          rw [hsmul_poly a p, map_mul, hsmul_L]
          rfl
        simp only [RingHom.id_apply]
        rw [hmk_smul, hDfun_mk, hDfun_mk, hδ_smul]
      map_one_eq_zero' := by
        change Dfun 1 = 0
        have h1 : (1 : L) = AdjoinRoot.mk M 1 := (map_one _).symm
        rw [h1, hDfun_mk]
        dsimp only [δ]
        rw [show (1 : (RatFunc K)[X]) = Polynomial.C 1 from (map_one _).symm, polyMapDer_C,
          D₀.map_one_eq_zero, map_zero, map_zero, Polynomial.derivative_C, map_zero, zero_mul, add_zero]
      leibniz' := fun z₁ z₂ => by
        obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective z₁
        obtain ⟨p₂, rfl⟩ := AdjoinRoot.mk_surjective z₂
        change Dfun (AdjoinRoot.mk M p₁ * AdjoinRoot.mk M p₂) =
          AdjoinRoot.mk M p₁ • Dfun (AdjoinRoot.mk M p₂) +
            AdjoinRoot.mk M p₂ • Dfun (AdjoinRoot.mk M p₁)
        rw [← map_mul, hDfun_mk, hDfun_mk, hDfun_mk, hδ_mul]
        have ha1 : Polynomial.aeval y p₁ = AdjoinRoot.mk M p₁ := AdjoinRoot.aeval_eq p₁
        have ha2 : Polynomial.aeval y p₂ = AdjoinRoot.mk M p₂ := AdjoinRoot.aeval_eq p₂
        rw [ha1, ha2]
        simp only [smul_eq_mul]
        ring }
  refine ⟨D, fun f => ?_⟩
  change Dfun (AdjoinRoot.mk M (Polynomial.C f)) = algebraMap (RatFunc K) L (D₀ f)
  rw [hDfun_mk]
  simp [δ, polyMapDer_C, Polynomial.derivative_C]

/- ### Part 7: Partial fractions and main theorem (Rank-1 Grothendieck-Katz) -/

private lemma exists_finset_monic_irred_prod {K : Type} [Field K] :
    ∀ (n : ℕ) (Q : K[X]), Q.natDegree ≤ n → Q.Monic → Squarefree Q →
      ∃ S : Finset K[X], (∀ q ∈ S, q.Monic ∧ Irreducible q) ∧ ∏ q ∈ S, q = Q := by
  classical
  intro n
  induction n with
  | zero =>
    intro Q hdeg hmon _
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (Nat.eq_zero_of_le_zero hdeg)
    exact ⟨∅, by simp, by simp [hQ1]⟩
  | succ n ih =>
    intro Q hdeg hmon hsq
    by_cases h0 : Q.natDegree = 0
    · exact ih Q (by omega) hmon hsq
    · have hQnotu : ¬ IsUnit Q := fun hu => by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
      obtain ⟨q₀, hq₀_irred, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hQnotu hmon.ne_zero
      let lc := q₀.leadingCoeff
      have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₀_irred.ne_zero
      let q : K[X] := Polynomial.C lc⁻¹ * q₀
      have hq_monic : q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc0]
      have hq_assoc : Associated q₀ q :=
        ⟨Units.mkOfMulEqOne (Polynomial.C lc⁻¹) (Polynomial.C lc)
          (by rw [← map_mul, inv_mul_cancel₀ hlc0, map_one]), by simp [q, mul_comm]⟩
      have hq_irred : Irreducible q := hq_assoc.irreducible hq₀_irred
      have hq_dvd : q ∣ Q := hq_assoc.dvd_iff_dvd_left.mp hq₀_dvd
      obtain ⟨R, hQR⟩ := hq_dvd
      have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hmon.ne_zero)
      have hR_monic : R.Monic := by
        have h1 := congrArg Polynomial.leadingCoeff hQR
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at h1
        exact h1.symm
      have hR_sq : Squarefree R := fun x hx => hsq x (dvd_trans hx ⟨q, by rw [hQR]; ring⟩)
      have hq_pos : 0 < q.natDegree := by
        by_contra hle
        have hd0 : q.natDegree = 0 := by omega
        exact hq_irred.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hq_irred.ne_zero, hd0]; rfl))
      have hR_deg : R.natDegree ≤ n := by
        have h1 := congrArg Polynomial.natDegree hQR
        rw [Polynomial.natDegree_mul hq_irred.ne_zero hR_ne] at h1
        omega
      obtain ⟨S', hS', hprod'⟩ := ih R hR_deg hR_monic hR_sq
      have hq_not_mem : q ∉ S' := by
        intro hmem
        have hqR : q ∣ R := hprod' ▸ Finset.dvd_prod_of_mem _ hmem
        obtain ⟨T, hRT⟩ := hqR
        have hq2 : q * q ∣ Q := ⟨T, by rw [hQR, hRT]; ring⟩
        exact hq_irred.not_isUnit (hsq q hq2)
      refine ⟨insert q S', ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact ⟨hq_monic, hq_irred⟩
        · exact hS' s hs'
      · rw [Finset.prod_insert hq_not_mem, hprod', ← hQR]

private lemma derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ S, f i).derivative = ∑ i ∈ S, (f i).derivative * ∏ j ∈ S.erase i, f j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

private lemma isCoprime_of_distinct_monic_irred {K : Type} [Field K] {q₁ q₂ : K[X]}
    (hm₁ : q₁.Monic) (hi₁ : Irreducible q₁) (hm₂ : q₂.Monic) (hi₂ : Irreducible q₂)
    (hne : q₁ ≠ q₂) : IsCoprime q₁ q₂ := by
  classical
  obtain ⟨g, hg_eq⟩ : ∃ g, g = EuclideanDomain.gcd q₁ q₂ := ⟨_, rfl⟩
  have hg1 : g ∣ q₁ := hg_eq ▸ EuclideanDomain.gcd_dvd_left q₁ q₂
  have hg2 : g ∣ q₂ := hg_eq ▸ EuclideanDomain.gcd_dvd_right q₁ q₂
  obtain ⟨c, hc⟩ := hg1
  have hgu : IsUnit g := by
    rcases hi₁.isUnit_or_isUnit hc with hu | hcu
    · exact hu
    · exfalso
      obtain ⟨uc, huc⟩ := hcu
      have hassoc1 : Associated g q₁ := ⟨uc, by rw [huc, hc]⟩
      have hq1_dvd_q2 : q₁ ∣ q₂ := hassoc1.dvd_iff_dvd_left.mp hg2
      have hassoc12 : Associated q₁ q₂ := hi₁.associated_of_dvd hi₂ hq1_dvd_q2
      exact hne (Polynomial.eq_of_monic_of_associated hm₁ hm₂ hassoc12)
  obtain ⟨u, hu⟩ := hgu
  refine ⟨((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA q₁ q₂,
    ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB q₁ q₂, ?_⟩
  calc ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA q₁ q₂ * q₁ +
        ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB q₁ q₂ * q₂
      = ((u⁻¹ : K[X]ˣ) : K[X]) * (q₁ * EuclideanDomain.gcdA q₁ q₂ + q₂ * EuclideanDomain.gcdB q₁ q₂) := by ring
    _ = ((u⁻¹ : K[X]ˣ) : K[X]) * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hg_eq]
    _ = ((u⁻¹ : K[X]ˣ) : K[X]) * (u : K[X]) := by rw [hu]
    _ = 1 := Units.inv_mul u

private lemma partial_fraction_logDeriv {K : Type} [Field K] [CharZero K]
    {P₀ Q₀ : K[X]} (hQ₀_monic : Q₀.Monic) (hQ₀_sqfree : Squarefree Q₀)
    (hdeg : P₀.natDegree < Q₀.natDegree)
    (hres : ∀ (q : K[X]), q.Monic → Irreducible q → q ∣ Q₀ →
      ∃ r : ℚ, q ∣ (P₀ - Polynomial.C (r : K) * Q₀.derivative)) :
    ∃ (N : ℕ) (g : RatFunc K), 0 < N ∧ g ≠ 0 ∧
      rationalDerivative g = (N : RatFunc K) *
        (algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀) * g := by
  classical
  obtain ⟨S, hS, hQ₀_prod⟩ := exists_finset_monic_irred_prod Q₀.natDegree Q₀ le_rfl hQ₀_monic hQ₀_sqfree
  have hS_monic : ∀ q ∈ S, q.Monic := fun q hq => (hS q hq).1
  have hS_irred : ∀ q ∈ S, Irreducible q := fun q hq => (hS q hq).2
  have hS_dvd : ∀ q ∈ S, q ∣ Q₀ := fun q hq => hQ₀_prod ▸ Finset.dvd_prod_of_mem _ hq
  let r_of : K[X] → ℚ := fun q =>
    if h : q ∈ S then Classical.choose (hres q (hS_monic q h) (hS_irred q h) (hS_dvd q h)) else 0
  have hr_spec : ∀ q ∈ S, q ∣ (P₀ - Polynomial.C (r_of q : K) * Q₀.derivative) := by
    intro q hq
    simpa only [r_of, dif_pos hq] using
      Classical.choose_spec (hres q (hS_monic q hq) (hS_irred q hq) (hS_dvd q hq))
  let R : K[X] := ∑ q ∈ S, Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s
  have hQ₀_deriv : Q₀.derivative = ∑ q ∈ S, q.derivative * ∏ s ∈ S.erase q, s := by
    rw [← hQ₀_prod]
    exact derivative_finset_prod S id
  have hdiff_dvd : ∀ q ∈ S, q ∣ (P₀ - R) := by
    intro q hq
    have hR_mod : q ∣ (R - Polynomial.C (r_of q : K) * Q₀.derivative) := by
      rw [hQ₀_deriv, Finset.mul_sum]
      have hsub : R - ∑ s ∈ S, Polynomial.C (r_of q : K) * (s.derivative * ∏ t ∈ S.erase s, t) =
          ∑ s ∈ S, (Polynomial.C (r_of s : K) - Polynomial.C (r_of q : K)) *
            s.derivative * ∏ t ∈ S.erase s, t := by
        dsimp only [R]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsub]
      refine Finset.dvd_sum fun s hs => ?_
      by_cases hsq : s = q
      · subst hsq; simp
      · have hq_in : q ∈ S.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsq, hq⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq_in) _
    have h1 := hr_spec q hq
    have heq : P₀ - R = (P₀ - Polynomial.C (r_of q : K) * Q₀.derivative) -
        (R - Polynomial.C (r_of q : K) * Q₀.derivative) := by ring
    rw [heq]
    exact dvd_sub h1 hR_mod
  have hQ₀_dvd_diff : Q₀ ∣ (P₀ - R) := by
    rw [← hQ₀_prod]
    refine Finset.prod_dvd_of_coprime ?_ hdiff_dvd
    intro q₁ hq₁ q₂ hq₂ hne
    exact isCoprime_of_distinct_monic_irred (hS_monic q₁ hq₁) (hS_irred q₁ hq₁)
      (hS_monic q₂ hq₂) (hS_irred q₂ hq₂) hne
  have hR_deg : R.natDegree < Q₀.natDegree ∨ R = 0 := by
    by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      have hterm_lt : ∀ q ∈ S, (Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s).natDegree <
          Q₀.natDegree ∨ Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s = 0 := by
        intro q hq
        by_cases hz : Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s = 0
        · exact Or.inr hz
        · left
          have hq'0 : q.derivative ≠ 0 := fun h0 => hz (by simp [h0])
          have hprod0 : ∏ s ∈ S.erase q, s ≠ 0 := fun h0 => hz (by simp [h0])
          have hr0 : Polynomial.C (r_of q : K) ≠ 0 := fun h0 => hz (by simp [h0])
          have hq_pos : 0 < q.natDegree := by
            by_contra h0
            have hd0 : q.natDegree = 0 := by omega
            exact (hS_irred q hq).not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
              (by rw [Polynomial.degree_eq_natDegree (hS_irred q hq).ne_zero, hd0]; rfl))
          have hQsplit : Q₀ = q * ∏ s ∈ S.erase q, s := by
            rw [← hQ₀_prod, ← Finset.mul_prod_erase S (fun x => x) hq]
          have hQdeg_split : Q₀.natDegree = q.natDegree + (∏ s ∈ S.erase q, s).natDegree := by
            rw [hQsplit, Polynomial.natDegree_mul (hS_irred q hq).ne_zero hprod0]
          rw [Polynomial.natDegree_mul (mul_ne_zero hr0 hq'0) hprod0,
            Polynomial.natDegree_mul hr0 hq'0, Polynomial.natDegree_C, zero_add, hQdeg_split]
          have hlt := Polynomial.natDegree_derivative_lt (by omega : q.natDegree ≠ 0)
          omega
      have hle_max : ∀ T : Finset K[X], (∀ q ∈ T, q ∈ S) →
          (∑ q ∈ T, Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s).natDegree < Q₀.natDegree ∨
          (∑ q ∈ T, Polynomial.C (r_of q : K) * q.derivative * ∏ s ∈ S.erase q, s) = 0 := by
        intro T hT
        induction T using Finset.induction_on with
        | empty => exact Or.inr (by simp)
        | @insert q T hqT ih =>
          rw [Finset.sum_insert hqT]
          have h1 := hterm_lt q (hT q (Finset.mem_insert_self q T))
          have h2 := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact Or.inl (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2))
          · rw [h2, add_zero]; exact Or.inl h1
          · rw [h1, zero_add]; exact Or.inl h2
          · rw [h1, h2, add_zero]; exact Or.inr rfl
      exact (hle_max S (fun _ h => h)).resolve_right hR0
  have hP₀_eq_R : P₀ = R := by
    by_contra hne
    have hdiff0 : P₀ - R ≠ 0 := sub_ne_zero.mpr hne
    have hle := Polynomial.natDegree_le_of_dvd hQ₀_dvd_diff hdiff0
    rcases hR_deg with hRlt | hR0
    · have hlt := lt_of_le_of_lt (Polynomial.natDegree_sub_le P₀ R) (max_lt hdeg hRlt)
      omega
    · rw [hR0, sub_zero] at hle; omega
  let N : ℕ := ∏ q ∈ S, (r_of q).den
  have hNpos : 0 < N := Finset.prod_pos fun q _ => (r_of q).pos
  let m_of : K[X] → ℤ := fun q => (r_of q).num * ((N / (r_of q).den : ℕ) : ℤ)
  have hm_eq : ∀ q ∈ S, (m_of q : K) = (N : K) * (r_of q : K) := by
    intro q hq
    have hdvd : (r_of q).den ∣ N := Finset.dvd_prod_of_mem _ hq
    have hq_rat : ((r_of q).num : ℚ) * ((N / (r_of q).den : ℕ) : ℚ) = (N : ℚ) * r_of q := by
      have hmul : ((N / (r_of q).den : ℕ) : ℚ) * ((r_of q).den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      calc ((r_of q).num : ℚ) * ((N / (r_of q).den : ℕ) : ℚ)
          = (r_of q * ((r_of q).den : ℚ)) * ((N / (r_of q).den : ℕ) : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (N : ℚ) * r_of q := by rw [mul_assoc, mul_comm ((r_of q).den : ℚ), hmul]; ring
    have hK := congrArg (algebraMap ℚ K) hq_rat
    simp only [map_mul, map_intCast, map_natCast, Rat.cast_natCast] at hK
    dsimp only [m_of]
    rw [Int.cast_mul, Int.cast_natCast]
    exact hK
  let g : RatFunc K := ∏ q ∈ S, (algebraMap K[X] (RatFunc K) q) ^ (m_of q)
  have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
    zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hS_irred q hq).ne_zero)
  have hlog_prod : ∀ T : Finset K[X], (∀ q ∈ T, q ∈ S) →
      rationalDerivative (∏ q ∈ T, (algebraMap K[X] (RatFunc K) q) ^ (m_of q)) /
        (∏ q ∈ T, (algebraMap K[X] (RatFunc K) q) ^ (m_of q)) =
      ∑ q ∈ T, (m_of q : RatFunc K) *
        (algebraMap K[X] (RatFunc K) q.derivative / algebraMap K[X] (RatFunc K) q) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [ratDeriv_one]
    | @insert q T hqT ih =>
      rw [Finset.prod_insert hqT, Finset.sum_insert hqT, ratDeriv_mul]
      have hq_ne : algebraMap K[X] (RatFunc K) q ≠ 0 :=
        RatFunc.algebraMap_ne_zero (hS_irred q (hT q (Finset.mem_insert_self q T))).ne_zero
      have hqm_ne : (algebraMap K[X] (RatFunc K) q) ^ (m_of q) ≠ 0 := zpow_ne_zero _ hq_ne
      have hprod_ne : ∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s hs =>
          zpow_ne_zero _ (RatFunc.algebraMap_ne_zero (hS_irred s (hT s (Finset.mem_insert_of_mem hs))).ne_zero)
      have h1 := ratDeriv_zpow hq_ne (m_of q)
      rw [ratDeriv_algebraMap] at h1
      have h2 := ih (fun s hs => hT s (Finset.mem_insert_of_mem hs))
      have hdiv_add :
          ((algebraMap K[X] (RatFunc K) q) ^ (m_of q) *
              rationalDerivative (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) +
            (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) *
              rationalDerivative ((algebraMap K[X] (RatFunc K) q) ^ (m_of q))) /
          ((algebraMap K[X] (RatFunc K) q) ^ (m_of q) *
            ∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) =
          rationalDerivative ((algebraMap K[X] (RatFunc K) q) ^ (m_of q)) /
            (algebraMap K[X] (RatFunc K) q) ^ (m_of q) +
          rationalDerivative (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) /
            (∏ s ∈ T, (algebraMap K[X] (RatFunc K) s) ^ (m_of s)) := by
        field_simp [hqm_ne, hprod_ne]
        ring
      rw [hdiv_add, h1, h2]
  have hlog_g : rationalDerivative g / g =
      (N : RatFunc K) * (algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀) := by
    rw [hlog_prod S (fun _ h => h), hP₀_eq_R]
    dsimp only [R]
    rw [map_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hQsplit : Q₀ = q * ∏ s ∈ S.erase q, s := by
      rw [← hQ₀_prod, ← Finset.mul_prod_erase S (fun x => x) hq]
    have hq_ne : algebraMap K[X] (RatFunc K) q ≠ 0 :=
      RatFunc.algebraMap_ne_zero (hS_irred q hq).ne_zero
    have hprod_ne : algebraMap K[X] (RatFunc K) (∏ s ∈ S.erase q, s) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Finset.prod_ne_zero_iff.mpr fun s hs =>
        (hS_irred s (Finset.mem_of_mem_erase hs)).ne_zero)
    have hC_eq : algebraMap K[X] (RatFunc K) (Polynomial.C (r_of q : K)) =
        algebraMap K (RatFunc K) (r_of q : K) := by
      rw [← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]
    have hm_rf : (m_of q : RatFunc K) =
        (N : RatFunc K) * algebraMap K (RatFunc K) (r_of q : K) := by
      have h1 := congrArg (algebraMap K (RatFunc K)) (hm_eq q hq)
      simpa using h1
    rw [hQsplit, map_mul, map_mul, map_mul, hC_eq, hm_rf]
    field_simp [hq_ne, hprod_ne]
  refine ⟨N, g, hNpos, hg_ne, ?_⟩
  rw [← hlog_g, div_mul_cancel₀ _ hg_ne]

private lemma algebraicSolutions_of_logDeriv {K : Type} [Field K] [CharZero K]
    (D₀ : Derivation K (RatFunc K) (RatFunc K))
    (hD₀ : ∀ f : RatFunc K, D₀ f = rationalDerivative f)
    (A : Matrix (Fin 1) (Fin 1) (RatFunc K))
    {N : ℕ} {g : RatFunc K} (hNpos : 0 < N) (hg_ne : g ≠ 0)
    (hg_deriv : rationalDerivative g = (N : RatFunc K) * A 0 0 * g) :
    algebraicSolutions A := by
  let TN : (RatFunc K)[X] := Polynomial.X ^ N - Polynomial.C g
  have hTN_monic : TN.Monic := Polynomial.monic_X_pow_sub_C g (Nat.ne_of_gt hNpos)
  have hTN_deg : TN.natDegree = N := Polynomial.natDegree_X_pow_sub_C
  have hTN_notu : ¬ IsUnit TN := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨M, hM_irred, hM_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hTN_notu hTN_monic.ne_zero
  letI : Fact (Irreducible M) := ⟨hM_irred⟩
  let L : Type := AdjoinRoot M
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap (RatFunc K) L).injective
  have hfin : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis hM_irred.ne_zero).finite
  obtain ⟨D, hD⟩ := exists_derivation_adjoinRoot D₀ M hM_irred
  let y : L := AdjoinRoot.root M
  have hyN : y ^ N = algebraMap (RatFunc K) L g := by
    obtain ⟨H, hH⟩ := hM_dvd
    have h0 : Polynomial.aeval y TN = 0 := by
      rw [hH, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simp only [TN, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
    exact h0
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hg0 : algebraMap (RatFunc K) L g = 0 := by rw [← hyN, hy0, zero_pow (Nat.ne_of_gt hNpos)]
    exact hg_ne ((map_eq_zero_iff _ (RingHom.injective _)).mp hg0)
  have hDy : D y = algebraMap (RatFunc K) L (A 0 0) * y := by
    have hDpow : D (y ^ N) = (N : L) * y ^ (N - 1) * D y := by
      have aux : ∀ n : ℕ, 1 ≤ n → D (y ^ n) = (n : L) * y ^ (n - 1) * D y := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          cases n with
          | zero => simp
          | succ n' =>
            rw [pow_succ, D.leibniz, ih (by omega), smul_eq_mul, smul_eq_mul]
            simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
            ring
      exact aux N hNpos
    have hDg : D (algebraMap (RatFunc K) L g) =
        algebraMap (RatFunc K) L ((N : RatFunc K) * A 0 0 * g) := by
      rw [hD g, hD₀ g, hg_deriv]
    rw [hyN] at hDpow
    rw [hDg, map_mul, map_mul, map_natCast, ← hyN] at hDpow
    have hN_L : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
    have hyN1 : y ^ (N - 1) ≠ 0 := pow_ne_zero _ hy_ne
    have hy_split : y ^ N = y ^ (N - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hNpos]
    rw [hy_split] at hDpow
    apply mul_left_cancel₀ (mul_ne_zero hN_L hyN1)
    linear_combination -hDpow
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hfin, D,
    fun f => by rw [hD f, hD₀ f], Matrix.of fun _ _ => y, ?_, ?_⟩
  · simp [Matrix.det_fin_one, hy_ne]
  · intro i j
    fin_cases i; fin_cases j
    simpa [Finset.univ_unique] using hDy

private def GoodLogAt {K : Type} [Field K] [NumberField K]
    (P₀ Q₀ : K[X]) (P_int Q_int : (𝓞 K)[X]) (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let red := Ideal.Quotient.mk v.asIdeal
  (P_int.map red).natDegree = P₀.natDegree ∧
  (Q_int.map red).natDegree = Q₀.natDegree ∧
  P_int.map red ≠ 0 ∧ Q_int.map red ≠ 0 ∧
  IsCoprime (P_int.map red) (Q_int.map red) ∧
  ∃ A B : (𝓞 K ⧸ v.asIdeal)[X], A ≠ 0 ∧ B ≠ 0 ∧
    P_int.map red * (A * B) = Q_int.map red * (A.derivative * B - A * B.derivative)

private lemma squarefree_of_goodLog {K : Type} [Field K] [NumberField K]
    {P₀ Q₀ : K[X]} {P_int Q_int : (𝓞 K)[X]} {c : ℕ} (hc : 0 < c)
    (hQ₀_ne : Q₀ ≠ 0)
    (hQ_int : Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀)
    (hgood_log : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, GoodLogAt P₀ Q₀ P_int Q_int v) :
    Squarefree Q₀ := by
  classical
  intro q hq2
  by_contra hnotu
  have hq_ne : q ≠ 0 := fun h0 => hQ₀_ne (by obtain ⟨R, hR⟩ := hq2; simp [h0] at hR; exact hR)
  have hq_deg : 0 < q.natDegree := by
    by_contra h0
    have hd0 : q.natDegree = 0 := by omega
    exact hnotu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hq_ne, hd0]; rfl))
  obtain ⟨R, hQR⟩ := hq2
  obtain ⟨cq, q₁, hcq, hq₁⟩ := exists_integral_clear_poly q
  obtain ⟨cR, R₁, hcR, hR₁⟩ := exists_integral_clear_poly R
  have hq₁_ne : q₁ ≠ 0 := fun h0 => by
    rw [h0, Polynomial.map_zero] at hq₁
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcq))) hq_ne hq₁.symm
  have hq₁_deg : q₁.natDegree = q.natDegree := by
    have h1 := congrArg Polynomial.natDegree hq₁
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K),
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcq))] at h1
    exact h1
  have hrel : Polynomial.C ((cq ^ 2 * cR : ℕ) : 𝓞 K) * Q_int =
      Polynomial.C (c : 𝓞 K) * (q₁ ^ 2 * R₁) := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_pow, map_natCast, map_natCast, hQ_int, hq₁, hR₁, hQR]
    simp only [Nat.cast_mul, Nat.cast_pow, Polynomial.C_eq_natCast, map_natCast]
    ring
  have hnebot := cofinite_neBot_heightOneSpectrum K
  have hev_bad : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, False := by
    filter_upwards [hgood_log,
      eventually_not_mem_prime (Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne),
      eventually_not_mem_prime (K := K) (x := ((cq ^ 2 * cR : ℕ) : 𝓞 K))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (pow_pos hcq 2) hcR)))]
      with v hv hqlc hc_not
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let red := Ideal.Quotient.mk v.asIdeal
    rcases hv with ⟨_, _, _, _, hcop_v, Av, Bv, hAv, hBv, hpoly_v⟩
    have hqlc_ne : red q₁.leadingCoeff ≠ 0 := fun h0 => hqlc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hc_ne : red ((cq ^ 2 * cR : ℕ) : 𝓞 K) ≠ 0 := fun h0 => hc_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hqv_deg : (q₁.map red).natDegree = q.natDegree := by
      rw [natDegree_map_of_lc_ne_zero red hqlc_ne, hq₁_deg]
    have hqv_ne : q₁.map red ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hqv_deg; omega
    have hqv_notu : ¬ IsUnit (q₁.map red) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨g_irred, hg_irred, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hqv_notu hqv_ne
    have hmap := congrArg (Polynomial.map red) hrel
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_pow] at hmap
    have hq2_dvd_Qv : (q₁.map red) ^ 2 ∣ Q_int.map red := by
      refine ⟨Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ *
        Polynomial.C (red (c : 𝓞 K)) * R₁.map red, ?_⟩
      have h1 := congrArg (fun p => Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ * p) hmap
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h1
      calc Q_int.map red
          = Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ * Polynomial.C (red (c : 𝓞 K)) *
              (q₁.map red) ^ 2 * R₁.map red := by simpa [mul_assoc] using h1
        _ = (q₁.map red) ^ 2 * (Polynomial.C (red ((cq ^ 2 * cR : ℕ) : 𝓞 K))⁻¹ *
              Polynomial.C (red (c : 𝓞 K)) * R₁.map red) := by ring
    have hg2_dvd_Qv : g_irred ^ 2 ∣ Q_int.map red := dvd_trans (pow_dvd_pow_of_dvd hg_dvd 2) hq2_dvd_Qv
    exact not_sq_dvd_of_logDeriv hcop_v hAv hBv hg_irred hpoly_v hg2_dvd_Qv
  obtain ⟨_, hF⟩ := @Filter.Eventually.exists _ _ _ hnebot hev_bad
  exact hF

private lemma residue_rat_of_goodLog {K : Type} [Field K] [NumberField K]
    {P₀ Q₀ : K[X]} {P_int Q_int : (𝓞 K)[X]} {c : ℕ} (hc : 0 < c)
    (hQ₀_sep : IsCoprime Q₀ Q₀.derivative)
    (hP_int : P_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * P₀)
    (hQ_int : Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀)
    (hgood_log : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, GoodLogAt P₀ Q₀ P_int Q_int v)
    (q : K[X]) (hq_irred : Irreducible q) (hq_dvd : q ∣ Q₀) :
    ∃ r : ℚ, q ∣ (P₀ - Polynomial.C (r : K) * Q₀.derivative) := by
  classical
  letI : Fact (Irreducible q) := ⟨hq_irred⟩
  let E : Type := AdjoinRoot q
  haveI : FiniteDimensional K E := (AdjoinRoot.powerBasis hq_irred.ne_zero).finite
  haveI : FiniteDimensional ℚ E := Module.Finite.trans K E
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  haveI : NumberField E := ⟨⟩
  let α : E := AdjoinRoot.root q
  have hQ₀_α : Polynomial.aeval α Q₀ = 0 := by
    obtain ⟨S, rfl⟩ := hq_dvd
    rw [map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hQ₀'_α : Polynomial.aeval α Q₀.derivative ≠ 0 := by
    intro h0
    obtain ⟨U, V, hUV⟩ := hQ₀_sep
    have := congrArg (Polynomial.aeval α) hUV
    simp [hQ₀_α, h0] at this
  let r : E := Polynomial.aeval α P₀ / Polynomial.aeval α Q₀.derivative
  obtain ⟨mα, hmα, hα_int⟩ := exists_nat_mul_isIntegral α
  let α_int : 𝓞 E := ⟨(mα : E) * α, hα_int⟩
  let d_max : ℕ := max P_int.natDegree Q_int.natDegree
  let ιE : 𝓞 K →+* 𝓞 E :=
    { toFun := fun a => ⟨algebraMap K E (a : K), IsIntegral.map (IsScalarTower.toAlgHom ℤ K E) a.2⟩
      map_one' := Subtype.ext (map_one (algebraMap K E))
      map_mul' := fun a b => Subtype.ext (map_mul (algebraMap K E) (a : K) (b : K))
      map_zero' := Subtype.ext (map_zero (algebraMap K E))
      map_add' := fun a b => Subtype.ext (map_add (algebraMap K E) (a : K) (b : K)) }
  let homEval : (𝓞 K)[X] → 𝓞 E := fun f =>
    ∑ i ∈ Finset.range (d_max + 1), ιE (f.coeff i) * α_int ^ i * ((mα : 𝓞 E) ^ (d_max - i))
  have hhomEval : ∀ f : (𝓞 K)[X], f.natDegree ≤ d_max →
      (homEval f : E) = (mα : E) ^ d_max * Polynomial.aeval α (f.map (algebraMap (𝓞 K) K)) := by
    intro f hfdeg
    dsimp only [homEval]
    push_cast
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      Polynomial.eval₂_eq_sum_range' (f := (algebraMap K E).comp (algebraMap (𝓞 K) K)) (x := α)
        (n := d_max + 1) (Nat.lt_succ_of_le hfdeg), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (mα : E) ^ i * (mα : E) ^ (d_max - i) = (mα : E) ^ d_max := by
      rw [← pow_add, Nat.add_sub_cancel' hi_le]
    change algebraMap K E (f.coeff i : K) * ((mα : E) * α) ^ i * (mα : E) ^ (d_max - i) =
      (mα : E) ^ d_max * (algebraMap K E (f.coeff i : K) * α ^ i)
    rw [mul_pow]
    calc algebraMap K E (f.coeff i : K) * ((mα : E) ^ i * α ^ i) * (mα : E) ^ (d_max - i)
        = ((mα : E) ^ i * (mα : E) ^ (d_max - i)) * (algebraMap K E (f.coeff i : K) * α ^ i) := by ring
      _ = (mα : E) ^ d_max * (algebraMap K E (f.coeff i : K) * α ^ i) := by rw [hpow]
  let b_E : 𝓞 E := homEval P_int
  let c_E : 𝓞 E := homEval Q_int.derivative
  have hQ'_deg_le : Q_int.derivative.natDegree ≤ d_max := by
    have h1 := Polynomial.natDegree_derivative_le Q_int
    have h2 : Q_int.natDegree ≤ d_max := le_max_right _ _
    omega
  have hb_E : (b_E : E) = (mα : E) ^ d_max * ((c : E) * Polynomial.aeval α P₀) := by
    rw [hhomEval P_int (le_max_left _ _), hP_int, map_mul, Polynomial.aeval_C]
    simp
  have hc_E : (c_E : E) = (mα : E) ^ d_max * ((c : E) * Polynomial.aeval α Q₀.derivative) := by
    rw [hhomEval Q_int.derivative hQ'_deg_le, ← Polynomial.derivative_map, hQ_int,
      Polynomial.derivative_C_mul, map_mul, Polynomial.aeval_C]
    simp
  have hc_E_ne : c_E ≠ 0 := by
    intro h0
    have hE0 : (c_E : E) = 0 := congrArg Subtype.val h0
    rw [hc_E] at hE0
    have hm0 : (mα : E) ^ d_max ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmα))
    have hc0 : (c : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
    exact mul_ne_zero hm0 (mul_ne_zero hc0 hQ₀'_α) hE0
  have hcr_E : (c_E : E) * r = (b_E : E) := by
    rw [hb_E, hc_E]
    dsimp only [r]
    rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ hQ₀'_α]
  have hred_E : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite,
      letI : w.asIdeal.IsMaximal := w.isMaximal
      letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
      Ideal.Quotient.mk w.asIdeal c_E ≠ 0 →
        Ideal.Quotient.mk w.asIdeal b_E / Ideal.Quotient.mk w.asIdeal c_E ∈
          Set.range (Int.cast : ℤ → 𝓞 E ⧸ w.asIdeal) := by
    have hbadK_fin : {v : HeightOneSpectrum (𝓞 K) | ¬ GoodLogAt P₀ Q₀ P_int Q_int v}.Finite :=
      Filter.eventually_cofinite.mp hgood_log
    let N_badK : ℕ := ∏ v ∈ hbadK_fin.toFinset, Ideal.absNorm v.asIdeal
    have hN_badK_pos : 0 < N_badK := Finset.prod_pos fun v _ =>
      Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
    filter_upwards [
      eventually_not_mem_prime (K := E) (x := (N_badK : 𝓞 E))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_badK_pos)),
      eventually_not_mem_prime (K := E) (x := (mα : 𝓞 E))
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmα))]
      with w hw_good hw_mα hc_E_w
    have hwmax : w.asIdeal.IsMaximal := w.isMaximal
    letI : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let redE := Ideal.Quotient.mk w.asIdeal
    let vI : Ideal (𝓞 K) := w.asIdeal.comap ιE
    have hvI_prime : vI.IsPrime := Ideal.IsPrime.comap ιE
    have hvI_ne : vI ≠ ⊥ := by
      intro hbot
      have hmem := Ideal.absNorm_mem w.asIdeal
      have hn0 : Ideal.absNorm w.asIdeal ≠ 0 := by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
      have hin : (Ideal.absNorm w.asIdeal : 𝓞 K) ∈ vI := by
        change ιE (Ideal.absNorm w.asIdeal : 𝓞 K) ∈ w.asIdeal
        simpa using hmem
      rw [hbot, Ideal.mem_bot] at hin
      have hK0 : (Ideal.absNorm w.asIdeal : K) = 0 := congrArg Subtype.val hin
      exact hn0 (Nat.cast_eq_zero.mp hK0)
    let v : HeightOneSpectrum (𝓞 K) := ⟨vI, hvI_prime, hvI_ne⟩
    have hv_good : v ∉ hbadK_fin.toFinset := by
      intro hv_bad
      have hmem_v : (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
      have hmem_w : (Ideal.absNorm v.asIdeal : 𝓞 E) ∈ w.asIdeal := by
        have : ιE (Ideal.absNorm v.asIdeal : 𝓞 K) ∈ w.asIdeal := hmem_v
        simpa using this
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem
        (fun u : HeightOneSpectrum (𝓞 K) => Ideal.absNorm u.asIdeal) hv_bad
      have hN_w : (N_badK : 𝓞 E) ∈ w.asIdeal := by
        dsimp only [N_badK]
        rw [ht, Nat.cast_mul]
        exact w.asIdeal.mul_mem_right _ hmem_w
      exact hw_good hN_w
    have hv_prop : GoodLogAt P₀ Q₀ P_int Q_int v := by
      by_contra hnot
      exact hv_good (hbadK_fin.mem_toFinset.mpr hnot)
    have hvmax : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    let redK := Ideal.Quotient.mk v.asIdeal
    rcases hv_prop with ⟨_, _, _, _, hcop_v, Av, Bv, hAv, hBv, hpoly_v⟩
    let j : (𝓞 K ⧸ v.asIdeal) →+* (𝓞 E ⧸ w.asIdeal) :=
      Ideal.Quotient.lift v.asIdeal (redE.comp ιE) (fun a ha => (Ideal.Quotient.eq_zero_iff_mem).mpr ha)
    have hj_comp : j.comp redK = redE.comp ιE := by ext a; rfl
    have hmap_j : ∀ f : (𝓞 K)[X], (f.map redK).map j = f.map (redE.comp ιE) := fun f => by
      rw [Polynomial.map_map, hj_comp]
    let AE := Av.map j
    let BE := Bv.map j
    have hAE : AE ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).mpr hAv
    have hBE : BE ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).mpr hBv
    have hcop_E : IsCoprime (P_int.map (redE.comp ιE)) (Q_int.map (redE.comp ιE)) := by
      rw [← hmap_j, ← hmap_j]
      exact hcop_v.map (Polynomial.mapRingHom j)
    have hpoly_E : P_int.map (redE.comp ιE) * (AE * BE) =
        Q_int.map (redE.comp ιE) * (AE.derivative * BE - AE * BE.derivative) := by
      have h1 := congrArg (Polynomial.map j) hpoly_v
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, ← Polynomial.derivative_map,
        hmap_j, hmap_j] at h1
      exact h1
    have hmα_w : redE (mα : 𝓞 E) ≠ 0 := fun h0 => hw_mα ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    let α_w : 𝓞 E ⧸ w.asIdeal := redE α_int / redE (mα : 𝓞 E)
    have hhom_eval_w : ∀ f : (𝓞 K)[X], f.natDegree ≤ d_max →
        redE (homEval f) = (redE (mα : 𝓞 E)) ^ d_max * (f.map (redE.comp ιE)).eval α_w := by
      intro f hfdeg
      dsimp only [homEval]
      rw [map_sum, Polynomial.eval_eq_sum_range' (n := d_max + 1)
        (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hfdeg)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ d_max := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [map_mul, map_pow, Polynomial.coeff_map, RingHom.comp_apply]
      have hpow : (redE (mα : 𝓞 E)) ^ i * (redE (mα : 𝓞 E)) ^ (d_max - i) =
          (redE (mα : 𝓞 E)) ^ d_max := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      dsimp only [α_w]
      rw [div_pow]
      field_simp [hmα_w]
      calc redE (ιE (f.coeff i)) * redE α_int ^ i * redE (mα : 𝓞 E) ^ (d_max - i) *
            redE (mα : 𝓞 E) ^ i
          = redE (ιE (f.coeff i)) * redE α_int ^ i *
              (redE (mα : 𝓞 E) ^ i * redE (mα : 𝓞 E) ^ (d_max - i)) := by ring
        _ = redE (ιE (f.coeff i)) * redE α_int ^ i * redE (mα : 𝓞 E) ^ d_max := by rw [hpow]
    have hQ_w_0 : (Q_int.map (redE.comp ιE)).eval α_w = 0 := by
      have hhom0 : homEval Q_int = 0 := by
        apply Subtype.ext
        change (homEval Q_int : E) = 0
        rw [hhomEval Q_int (le_max_right _ _), hQ_int, map_mul, Polynomial.aeval_C, hQ₀_α,
          mul_zero, mul_zero]
      have h1 := hhom_eval_w Q_int (le_max_right _ _)
      rw [hhom0, map_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d_max hmα_w)
    have hred_b : redE b_E = (redE (mα : 𝓞 E)) ^ d_max * (P_int.map (redE.comp ιE)).eval α_w :=
      hhom_eval_w P_int (le_max_left _ _)
    have hred_c : redE c_E =
        (redE (mα : 𝓞 E)) ^ d_max * (Q_int.map (redE.comp ιE)).derivative.eval α_w := by
      have h1 := hhom_eval_w Q_int.derivative hQ'_deg_le
      rwa [← Polynomial.derivative_map] at h1
    have hQ'_w_ne : (Q_int.map (redE.comp ιE)).derivative.eval α_w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hred_c
      exact hc_E_w hred_c
    have hdiv_eq : redE b_E / redE c_E =
        (P_int.map (redE.comp ιE)).eval α_w / (Q_int.map (redE.comp ιE)).derivative.eval α_w := by
      rw [hred_b, hred_c]
      exact mul_div_mul_left _ _ (pow_ne_zero d_max hmα_w)
    rw [hdiv_eq]
    exact residue_in_prime_subfield_of_logDeriv hcop_E hAE hBE α_w hQ_w_0 hQ'_w_ne hpoly_E
  obtain ⟨r_rat, hr_rat⟩ := rat_of_cofinite_prime_subfield r ⟨b_E, c_E, hc_E_ne, hcr_E, hred_E⟩
  refine ⟨r_rat, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  change Polynomial.aeval α (P₀ - Polynomial.C (r_rat : K) * Q₀.derivative) = 0
  rw [map_sub, map_mul, Polynomial.aeval_C]
  have hr_cast : (algebraMap K E) (r_rat : K) = (r_rat : E) := by simp
  rw [hr_cast, ← hr_rat]
  dsimp only [r]
  rw [div_mul_cancel₀ _ hQ₀'_α, sub_self]

private lemma eventually_goodLog {K : Type} [Field K] [NumberField K]
    (num : Matrix (Fin 1) (Fin 1) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K))
    (P₀ Q₀ : K[X]) (P_int Q_int U_int V_int : (𝓞 K)[X]) (d_bez : ℕ)
    (hd_bez : 0 < d_bez) (hP_int_ne : P_int ≠ 0) (hQ_int_ne : Q_int ≠ 0)
    (hP_int_deg : P_int.natDegree = P₀.natDegree) (hQ_int_deg : Q_int.natDegree = Q₀.natDegree)
    (hcross_int : P_int * den = Q_int * num 0 0)
    (hUV_int : U_int * P_int + V_int * Q_int = Polynomial.C (d_bez : 𝓞 K))
    (hgood : ∀ᶠ v in cofinite, goodAt num den v) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, GoodLogAt P₀ Q₀ P_int Q_int v := by
  classical
  filter_upwards [hgood,
    eventually_not_mem_prime (Polynomial.leadingCoeff_ne_zero.mpr hP_int_ne),
    eventually_not_mem_prime (Polynomial.leadingCoeff_ne_zero.mpr hQ_int_ne),
    eventually_not_mem_prime (K := K) (x := (d_bez : 𝓞 K))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_bez))]
    with v hv hPlc hQlc hd_not
  have hvmax : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let red := Ideal.Quotient.mk v.asIdeal
  have hPlc_ne : red P_int.leadingCoeff ≠ 0 := fun h0 => hPlc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hQlc_ne : red Q_int.leadingCoeff ≠ 0 := fun h0 => hQlc ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hd_ne : red (d_bez : 𝓞 K) ≠ 0 := fun h0 => hd_not ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  have hPdeg_v : (P_int.map red).natDegree = P₀.natDegree := by
    rw [natDegree_map_of_lc_ne_zero red hPlc_ne, hP_int_deg]
  have hQdeg_v : (Q_int.map red).natDegree = Q₀.natDegree := by
    rw [natDegree_map_of_lc_ne_zero red hQlc_ne, hQ_int_deg]
  have hPv_ne : P_int.map red ≠ 0 := by
    intro h0
    have := congrArg (fun p : (𝓞 K ⧸ v.asIdeal)[X] => p.coeff P_int.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hPlc_ne this
  have hQv_ne : Q_int.map red ≠ 0 := by
    intro h0
    have := congrArg (fun p : (𝓞 K ⧸ v.asIdeal)[X] => p.coeff Q_int.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hQlc_ne this
  have hcop_v : IsCoprime (P_int.map red) (Q_int.map red) := by
    have hmap := congrArg (Polynomial.map red) hUV_int
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C] at hmap
    refine ⟨Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * U_int.map red,
      Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * V_int.map red, ?_⟩
    calc Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * U_int.map red * P_int.map red +
          Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * V_int.map red * Q_int.map red
        = Polynomial.C (red (d_bez : 𝓞 K))⁻¹ *
            (U_int.map red * P_int.map red + V_int.map red * Q_int.map red) := by ring
      _ = Polynomial.C (red (d_bez : 𝓞 K))⁻¹ * Polynomial.C (red (d_bez : 𝓞 K)) := by rw [hmap]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hd_ne, map_one]
  have hsys_eq : systemMatrix red num den =
      Matrix.of fun (_ _ : Fin 1) =>
        algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (P_int.map red) /
          algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (Q_int.map red) := by
    ext i j
    fin_cases i; fin_cases j
    change algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) ((num 0 0).map red) /
        algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (den.map red) =
      algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (P_int.map red) /
        algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (Q_int.map red)
    have hcross_v := congrArg (Polynomial.map red) hcross_int
    rw [Polynomial.map_mul, Polynomial.map_mul] at hcross_v
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hv.1) (RatFunc.algebraMap_ne_zero hQv_ne),
      ← map_mul, ← map_mul]
    exact congrArg (algebraMap _ _) (by rw [mul_comm, ← hcross_v, mul_comm])
  have hzero_v : ∀ y : Fin 1 → RatFunc (𝓞 K ⧸ v.asIdeal),
      Nat.iterate (connection (Matrix.of fun (_ _ : Fin 1) =>
        algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (P_int.map red) /
          algebraMap _ (RatFunc (𝓞 K ⧸ v.asIdeal)) (Q_int.map red)))
        (ringChar (𝓞 K ⧸ v.asIdeal)) y = 0 := by
    rw [← hsys_eq]
    exact hv.2
  obtain ⟨Av, Bv, hAv, hBv, hlogv⟩ := exists_logDeriv_of_goodAt _ _ hzero_v
  have hpoly_v : P_int.map red * (Av * Bv) =
      Q_int.map red * (Av.derivative * Bv - Av * Bv.derivative) := by
    apply RatFunc.algebraMap_injective (𝓞 K ⧸ v.asIdeal)
    have h1 := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hQv_ne)
      (RatFunc.algebraMap_ne_zero (mul_ne_zero hAv hBv))).mp hlogv
    rw [map_mul, map_mul]
    rw [mul_comm] at h1
    simpa [mul_comm] using h1
  exact ⟨hPdeg_v, hQdeg_v, hPv_ne, hQv_ne, hcop_v, Av, Bv, hAv, hBv, hpoly_v⟩

private lemma exists_reduced_integral_pair {K : Type} [Field K] [NumberField K]
    (num : Matrix (Fin 1) (Fin 1) (Polynomial (𝓞 K))) (den : Polynomial (𝓞 K))
    (hden : den ≠ 0) (hsys : systemMatrix (algebraMap (𝓞 K) K) num den ≠ 0) :
    ∃ (P₀ Q₀ : K[X]) (c : ℕ) (P_int Q_int U_int V_int : (𝓞 K)[X]) (d_bez : ℕ),
      0 < c ∧ 0 < d_bez ∧ Q₀.Monic ∧ Q₀ ≠ 0 ∧ P₀ ≠ 0 ∧
      P_int ≠ 0 ∧ Q_int ≠ 0 ∧
      P_int.natDegree = P₀.natDegree ∧ Q_int.natDegree = Q₀.natDegree ∧
      P_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * P₀ ∧
      Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀ ∧
      P_int * den = Q_int * num 0 0 ∧
      U_int * P_int + V_int * Q_int = Polynomial.C (d_bez : 𝓞 K) ∧
      systemMatrix (algebraMap (𝓞 K) K) num den 0 0 =
        algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ := by
  classical
  obtain ⟨P_raw, hP_raw_eq⟩ : ∃ p, p = (num 0 0).map (algebraMap (𝓞 K) K) := ⟨_, rfl⟩
  obtain ⟨Q_raw, hQ_raw_eq⟩ : ∃ q, q = den.map (algebraMap (𝓞 K) K) := ⟨_, rfl⟩
  have hQ_raw0 : Q_raw ≠ 0 := by
    rw [hQ_raw_eq]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr hden
  have hP_raw0 : P_raw ≠ 0 := by
    intro h0
    apply hsys
    ext i j
    fin_cases i; fin_cases j
    change algebraMap K[X] (RatFunc K) ((num 0 0).map (algebraMap (𝓞 K) K)) /
      algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) = 0
    rw [← hP_raw_eq, h0, map_zero, zero_div]
  obtain ⟨g_gcd, hg_eq⟩ : ∃ g, g = EuclideanDomain.gcd P_raw Q_raw := ⟨_, rfl⟩
  have hg_ne : g_gcd ≠ 0 := fun h0 =>
    hQ_raw0 ((EuclideanDomain.gcd_eq_zero_iff.mp (hg_eq.symm.trans h0)).2)
  obtain ⟨P', hP'⟩ := hg_eq ▸ EuclideanDomain.gcd_dvd_left P_raw Q_raw
  obtain ⟨Q', hQ'⟩ := hg_eq ▸ EuclideanDomain.gcd_dvd_right P_raw Q_raw
  have hQ'0 : Q' ≠ 0 := right_ne_zero_of_mul (hQ' ▸ hQ_raw0)
  have hP'0 : P' ≠ 0 := right_ne_zero_of_mul (hP' ▸ hP_raw0)
  let lcQ : K := Q'.leadingCoeff
  have hlcQ0 : lcQ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ'0
  obtain ⟨P₀, hP₀_eq⟩ : ∃ p, p = Polynomial.C lcQ⁻¹ * P' := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀_eq⟩ : ∃ q, q = Polynomial.C lcQ⁻¹ * Q' := ⟨_, rfl⟩
  have hQ₀_monic : Q₀.Monic := by
    rw [hQ₀_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlcQ0]
  have hQ₀_ne : Q₀ ≠ 0 := hQ₀_monic.ne_zero
  have hP₀_ne : P₀ ≠ 0 := hP₀_eq ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hlcQ0)) hP'0
  have hcop₀ : IsCoprime P₀ Q₀ := by
    have hcop' : IsCoprime P' Q' := by
      refine ⟨EuclideanDomain.gcdA P_raw Q_raw, EuclideanDomain.gcdB P_raw Q_raw, ?_⟩
      apply mul_left_cancel₀ hg_ne
      calc g_gcd * (EuclideanDomain.gcdA P_raw Q_raw * P' + EuclideanDomain.gcdB P_raw Q_raw * Q')
          = EuclideanDomain.gcdA P_raw Q_raw * (g_gcd * P') +
              EuclideanDomain.gcdB P_raw Q_raw * (g_gcd * Q') := by ring
        _ = P_raw * EuclideanDomain.gcdA P_raw Q_raw + Q_raw * EuclideanDomain.gcdB P_raw Q_raw := by
            rw [← hP', ← hQ']; ring
        _ = g_gcd := by rw [← EuclideanDomain.gcd_eq_gcd_ab, ← hg_eq]
        _ = g_gcd * 1 := (mul_one _).symm
    obtain ⟨u, v, huv⟩ := hcop'
    refine ⟨Polynomial.C lcQ * u, Polynomial.C lcQ * v, ?_⟩
    rw [hP₀_eq, hQ₀_eq]
    calc Polynomial.C lcQ * u * (Polynomial.C lcQ⁻¹ * P') + Polynomial.C lcQ * v * (Polynomial.C lcQ⁻¹ * Q')
        = (Polynomial.C lcQ * Polynomial.C lcQ⁻¹) * (u * P' + v * Q') := by ring
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hlcQ0, map_one, huv, mul_one]
  have hf_eq_PQ : systemMatrix (algebraMap (𝓞 K) K) num den 0 0 =
      algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ := by
    change algebraMap K[X] (RatFunc K) ((num 0 0).map (algebraMap (𝓞 K) K)) /
      algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) = _
    rw [← hP_raw_eq, ← hQ_raw_eq, hP', hQ', hP₀_eq, hQ₀_eq, map_mul, map_mul, map_mul, map_mul]
    have hg0 : algebraMap K[X] (RatFunc K) g_gcd ≠ 0 := RatFunc.algebraMap_ne_zero hg_ne
    have hlc0 : algebraMap K[X] (RatFunc K) (Polynomial.C lcQ⁻¹) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hlcQ0))
    rw [mul_div_mul_left _ _ hg0, mul_div_mul_left _ _ hlc0]
  obtain ⟨cP, P₁, hcP, hP₁⟩ := exists_integral_clear_poly P₀
  obtain ⟨cQ, Q₁, hcQ, hQ₁⟩ := exists_integral_clear_poly Q₀
  obtain ⟨c, hc_eq⟩ : ∃ n, n = cP * cQ := ⟨_, rfl⟩
  have hc : 0 < c := hc_eq ▸ Nat.mul_pos hcP hcQ
  obtain ⟨P_int, hP_int_eq⟩ : ∃ p, p = Polynomial.C (cQ : 𝓞 K) * P₁ := ⟨_, rfl⟩
  obtain ⟨Q_int, hQ_int_eq⟩ : ∃ q, q = Polynomial.C (cP : 𝓞 K) * Q₁ := ⟨_, rfl⟩
  have hP_int : P_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * P₀ := by
    rw [hP_int_eq, hc_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hP₁, Nat.cast_mul, map_mul]
    ring
  have hQ_int : Q_int.map (algebraMap (𝓞 K) K) = Polynomial.C (c : K) * Q₀ := by
    rw [hQ_int_eq, hc_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hQ₁, Nat.cast_mul, map_mul]
    ring
  have hcross_int : P_int * den = Q_int * num 0 0 := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_mul, Polynomial.map_mul, hP_int, hQ_int, ← hP_raw_eq, ← hQ_raw_eq]
    have hPQ_raw : P₀ * Q_raw = Q₀ * P_raw := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, map_mul]
      have h1 := hf_eq_PQ
      change algebraMap K[X] (RatFunc K) ((num 0 0).map (algebraMap (𝓞 K) K)) /
        algebraMap K[X] (RatFunc K) (den.map (algebraMap (𝓞 K) K)) =
        algebraMap K[X] (RatFunc K) P₀ / algebraMap K[X] (RatFunc K) Q₀ at h1
      rw [← hP_raw_eq, ← hQ_raw_eq] at h1
      have h2 := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ_raw0)
        (RatFunc.algebraMap_ne_zero hQ₀_ne)).mp h1
      linear_combination -h2
    calc Polynomial.C (c : K) * P₀ * Q_raw = Polynomial.C (c : K) * (P₀ * Q_raw) := by ring
      _ = Polynomial.C (c : K) * (Q₀ * P_raw) := by rw [hPQ_raw]
      _ = Polynomial.C (c : K) * Q₀ * P_raw := by ring
  obtain ⟨U₀, V₀, hUV₀⟩ := hcop₀
  obtain ⟨cU, U₁, hcU, hU₁⟩ := exists_integral_clear_poly U₀
  obtain ⟨cV, V₁, hcV, hV₁⟩ := exists_integral_clear_poly V₀
  obtain ⟨d_bez, hd_eq⟩ : ∃ n, n = c * cU * cV := ⟨_, rfl⟩
  have hd_bez : 0 < d_bez := hd_eq ▸ Nat.mul_pos (Nat.mul_pos hc hcU) hcV
  obtain ⟨U_int, hU_int_eq⟩ : ∃ p, p = Polynomial.C (cV : 𝓞 K) * U₁ := ⟨_, rfl⟩
  obtain ⟨V_int, hV_int_eq⟩ : ∃ q, q = Polynomial.C (cU : 𝓞 K) * V₁ := ⟨_, rfl⟩
  have hU_map : U_int.map (algebraMap (𝓞 K) K) = Polynomial.C (cV : K) * (Polynomial.C (cU : K) * U₀) := by
    rw [hU_int_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hU₁]
  have hV_map : V_int.map (algebraMap (𝓞 K) K) = Polynomial.C (cU : K) * (Polynomial.C (cV : K) * V₀) := by
    rw [hV_int_eq, Polynomial.map_mul, Polynomial.map_C, map_natCast, hV₁]
  have hUV_int : U_int * P_int + V_int * Q_int = Polynomial.C (d_bez : 𝓞 K) := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hU_map, hV_map,
      hP_int, hQ_int, Polynomial.map_C, map_natCast, hd_eq]
    simp only [Nat.cast_mul, Polynomial.C_eq_natCast, map_mul, map_natCast]
    calc (cV : K[X]) * ((cU : K[X]) * U₀) * ((c : K[X]) * P₀) +
          (cU : K[X]) * ((cV : K[X]) * V₀) * ((c : K[X]) * Q₀)
        = (c : K[X]) * (cU : K[X]) * (cV : K[X]) * (U₀ * P₀ + V₀ * Q₀) := by ring
      _ = (c : K[X]) * (cU : K[X]) * (cV : K[X]) := by rw [hUV₀, mul_one]
  have hP_int_ne : P_int ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hP_int
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))) hP₀_ne hP_int.symm
  have hQ_int_ne : Q_int ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hQ_int
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))) hQ₀_ne hQ_int.symm
  have hP_int_deg : P_int.natDegree = P₀.natDegree := by
    have h1 := congrArg Polynomial.natDegree hP_int
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K),
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))] at h1
    exact h1
  have hQ_int_deg : Q_int.natDegree = Q₀.natDegree := by
    have h1 := congrArg Polynomial.natDegree hQ_int
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K),
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))] at h1
    exact h1
  exact ⟨P₀, Q₀, c, P_int, Q_int, U_int, V_int, d_bez, hc, hd_bez, hQ₀_monic, hQ₀_ne, hP₀_ne,
    hP_int_ne, hQ_int_ne, hP_int_deg, hQ_int_deg, hP_int, hQ_int, hcross_int, hUV_int, hf_eq_PQ⟩

theorem solution : OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1.H1 := by
  classical
  intro K _ _ D₀ hD₀ num den _ hden hsys hgood
  obtain ⟨P₀, Q₀, c, P_int, Q_int, U_int, V_int, d_bez, hc, hd_bez, hQ₀_monic, hQ₀_ne, _,
    hP_int_ne, hQ_int_ne, hP_int_deg, hQ_int_deg, hP_int, hQ_int, hcross_int, hUV_int, hf_eq_PQ⟩ :=
    exists_reduced_integral_pair num den hden hsys
  have hgood_log := eventually_goodLog num den P₀ Q₀ P_int Q_int U_int V_int d_bez hd_bez
    hP_int_ne hQ_int_ne hP_int_deg hQ_int_deg hcross_int hUV_int hgood
  have hnebot := cofinite_neBot_heightOneSpectrum K
  have hdeg_lt : P₀.natDegree < Q₀.natDegree := by
    obtain ⟨v, hv⟩ := @Filter.Eventually.exists _ _ _ hnebot hgood_log
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    rcases hv with ⟨hPdeg_v, hQdeg_v, hPv_ne, hQv_ne, _, Av, Bv, hAv, hBv, hpoly_v⟩
    rw [← hPdeg_v, ← hQdeg_v]
    exact natDegree_lt_of_logDeriv hPv_ne hQv_ne hAv hBv hpoly_v
  have hQ₀_sqfree : Squarefree Q₀ := squarefree_of_goodLog hc hQ₀_ne hQ_int hgood_log
  have hQ₀_sep : IsCoprime Q₀ Q₀.derivative := PerfectField.separable_iff_squarefree.mpr hQ₀_sqfree
  have hres : ∀ (q : K[X]), q.Monic → Irreducible q → q ∣ Q₀ →
      ∃ r : ℚ, q ∣ (P₀ - Polynomial.C (r : K) * Q₀.derivative) :=
    fun q _ hq_irred hq_dvd => residue_rat_of_goodLog hc hQ₀_sep hP_int hQ_int hgood_log q hq_irred hq_dvd
  obtain ⟨N, g, hNpos, hg_ne, hg_deriv⟩ :=
    partial_fraction_logDeriv hQ₀_monic hQ₀_sqfree hdeg_lt hres
  rw [← hf_eq_PQ] at hg_deriv
  exact algebraicSolutions_of_logDeriv D₀ hD₀ (systemMatrix (algebraMap (𝓞 K) K) num den) hNpos hg_ne hg_deriv

end OMA.P_wp_grothendieck_katz_p_curvature_conjecture_R1_H1

theorem OMA.solution : OMA.R_wp_grothendieck_katz_p_curvature_conjecture_R1.H1 :=
  OMA.P_wp_grothendieck_katz_p_curvature_conjecture_R1_H1.solution
