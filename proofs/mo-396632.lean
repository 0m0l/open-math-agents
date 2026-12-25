import OMAStatements.S_mo_396632
import Mathlib

open OMA.S_mo_396632

namespace OMA396632

lemma part1 (k R M : Type u) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (p : ℕ) [Fact p.Prime] [CharP R p] (D : Derivation k R M) (x y : R) :
    D (x ^ p) = 0 ∧ D (x ^ p * y) = x ^ p • D y ∧
    KaehlerDifferential.D k R (x ^ p) = 0 ∧
    KaehlerDifferential.D k R (x ^ p * y) = x ^ p • KaehlerDifferential.D k R y := by
  have hzero : ∀ {N : Type u} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      (E : Derivation k R N), E (x ^ p) = 0 := by
    intro N _ _ _ _ E
    rw [E.leibniz_pow x p, ← Nat.cast_smul_eq_nsmul R p, CharP.cast_eq_zero R p, zero_smul]
  have hfrob : ∀ {N : Type u} [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
      (E : Derivation k R N), E (x ^ p * y) = x ^ p • E y := by
    intro N _ _ _ _ E
    rw [E.leibniz, hzero E, smul_zero, add_zero]
  exact ⟨hzero D, hfrob D, hzero (KaehlerDifferential.D k R), hfrob (KaehlerDifferential.D k R)⟩

lemma coeff_cartier1 (k : Type u) [Field k] (p : ℕ) (hp : 0 < p)
    (f : Polynomial k) (n : ℕ) :
    (cartier1 k p f).coeff n = f.coeff (p * n + (p - 1)) := by
  classical
  change (if p = 0 then (0 : Polynomial k) else
    (f.support.image fun m => (m + 1) / p - 1).sum fun j =>
      Polynomial.C (f.coeff (p * j + (p - 1))) * Polynomial.X ^ j).coeff n =
    f.coeff (p * n + (p - 1))
  rw [if_neg (by omega : p ≠ 0), Polynomial.finsetSum_coeff]
  by_cases hmem : n ∈ f.support.image fun m => (m + 1) / p - 1
  · rw [Finset.sum_eq_single n]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro j _ hne
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hne]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      have hm : p * n + (p - 1) ∈ f.support := Polynomial.mem_support_iff.mpr hne
      apply hmem
      refine Finset.mem_image.mpr ⟨p * n + (p - 1), hm, ?_⟩
      have hdiv : (p * n + (p - 1) + 1) / p = n + 1 := by
        have : p * n + (p - 1) + 1 = p * (n + 1) := by nlinarith [Nat.sub_add_cancel hp]
        rw [this, Nat.mul_div_cancel_left _ hp]
      omega
    · intro j hj
      have hne : j ≠ n := fun h => hmem (h ▸ hj)
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hne]

lemma coeff_expand_eq (k : Type u) [Field k] (p : ℕ) (hp : 0 < p)
    (g : Polynomial k) (m : ℕ) :
    (Polynomial.expand k p g).coeff m = if p ∣ m then g.coeff (m / p) else 0 := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, Polynomial.coeff_add, ha, hb]
    split_ifs <;> simp [Polynomial.coeff_add]
  | monomial n c =>
    rw [Polynomial.expand_monomial, mul_comm n p, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hdvd : p ∣ m
    · rw [if_pos hdvd]
      obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ hp]
      by_cases hnq : n = q
      · subst hnq; simp
      · have hne : p * n ≠ p * q := fun h => hnq (Nat.eq_of_mul_eq_mul_left hp h)
        rw [if_neg hne, if_neg hnq]
    · rw [if_neg hdvd]
      have hne : p * n ≠ m := fun h => hdvd ⟨n, h.symm⟩
      rw [if_neg hne]

lemma expand_map_frobenius (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : Polynomial k) :
    Polynomial.expand k p (f.map (frobenius k p)) = f ^ p := by
  haveI : CharP (Polynomial k) p := Polynomial.charP
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add, map_add, ha, hb, add_pow_char]
  | monomial n c =>
    rw [Polynomial.map_monomial, Polynomial.expand_monomial, frobenius_def,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      mul_pow, ← map_pow, ← pow_mul, mul_comm n p]

lemma part2 (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    (∀ f g : Polynomial k, Polynomial.derivative (f ^ p * g) = f ^ p * Polynomial.derivative g) ∧
    (∀ f : Polynomial k, Polynomial.derivative f = 0 ↔ ∃ g : Polynomial k, Polynomial.expand k p g = f) ∧
    Function.Injective (Polynomial.expand k p : Polynomial k →ₐ[k] Polynomial k) ∧
    (∀ f : Polynomial k, cartier1 k p (Polynomial.derivative f) = 0) ∧
    (∀ f g : Polynomial k, cartier1 k p (Polynomial.expand k p f * g) = f * cartier1 k p g) ∧
    (∀ f g : Polynomial k, cartier1 k p (f ^ p * g) = f.map (frobenius k p) * cartier1 k p g) ∧
    LinearMap.ker (cartier1 k p) = LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) ∧
    Function.Surjective (cartier1 k p) ∧
    ∃ e : (Polynomial k ⧸ LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)) ≃ₗ[k] Polynomial k,
      (∀ f : Polynomial k, e (Submodule.Quotient.mk f) = cartier1 k p f) ∧
      (∀ f g : Polynomial k, e (Submodule.Quotient.mk (Polynomial.expand k p f * g)) =
        f * e (Submodule.Quotient.mk g)) := by
  have hp_prime : p.Prime := Fact.out
  have hp : 0 < p := hp_prime.pos
  haveI : CharP (Polynomial k) p := Polynomial.charP
  have hderiv_frob : ∀ f g : Polynomial k,
      Polynomial.derivative (f ^ p * g) = f ^ p * Polynomial.derivative g := by
    intro f g
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, map_natCast,
      show (p : Polynomial k) = 0 from CharP.cast_eq_zero (Polynomial k) p, zero_mul, zero_mul,
      zero_mul, zero_add]
  have hker_deriv : ∀ f : Polynomial k,
      Polynomial.derivative f = 0 ↔ ∃ g : Polynomial k, Polynomial.expand k p g = f := by
    intro f
    constructor
    · intro h
      have hcoeff0 : ∀ m : ℕ, ¬ p ∣ m → f.coeff m = 0 := by
        intro m hndvd
        cases m with
        | zero => exact absurd (dvd_zero p) hndvd
        | succ n =>
          have hc : (Polynomial.derivative f).coeff n = 0 := by rw [h, Polynomial.coeff_zero]
          rw [Polynomial.coeff_derivative] at hc
          have hne : ((n + 1 : ℕ) : k) ≠ 0 := by
            intro hz
            exact hndvd ((CharP.cast_eq_zero_iff k p (n + 1)).mp hz)
          exact (mul_eq_zero.mp hc).resolve_right (by simpa [Nat.cast_add, Nat.cast_one] using hne)
      classical
      let g : Polynomial k := (f.support.image fun m => m / p).sum fun n =>
        Polynomial.C (f.coeff (p * n)) * Polynomial.X ^ n
      refine ⟨g, ?_⟩
      ext m
      rw [coeff_expand_eq k p hp]
      by_cases hdvd : p ∣ m
      · rw [if_pos hdvd]
        obtain ⟨n, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left _ hp]
        have hgc : g.coeff n = f.coeff (p * n) := by
          change ((f.support.image fun m => m / p).sum fun j =>
            Polynomial.C (f.coeff (p * j)) * Polynomial.X ^ j).coeff n = f.coeff (p * n)
          rw [Polynomial.finsetSum_coeff]
          by_cases hm : n ∈ f.support.image fun m => m / p
          · rw [Finset.sum_eq_single n]
            · simp [Polynomial.coeff_C_mul_X_pow]
            · intro j _ hne; simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hne]
            · intro h'; exact absurd hm h'
          · rw [Finset.sum_eq_zero]
            · symm; by_contra hne
              exact hm (Finset.mem_image.mpr ⟨p * n, Polynomial.mem_support_iff.mpr hne,
                Nat.mul_div_cancel_left n hp⟩)
            · intro j hj; simp [Polynomial.coeff_C_mul_X_pow, show n ≠ j from fun h' => hm (h' ▸ hj)]
        exact hgc
      · rw [if_neg hdvd, hcoeff0 m hdvd]
    · rintro ⟨g, rfl⟩
      ext n
      rw [Polynomial.coeff_derivative, coeff_expand_eq k p hp]
      by_cases hdvd : p ∣ n + 1
      · have hz : ((n + 1 : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k p (n + 1)).mpr hdvd
        rw [show (n : k) + 1 = ((n + 1 : ℕ) : k) by push_cast; rfl, hz, mul_zero]; simp
      · rw [if_neg hdvd, zero_mul]; simp
  have hexp_inj : Function.Injective (Polynomial.expand k p : Polynomial k →ₐ[k] Polynomial k) := by
    intro a b h
    ext n
    have := congrArg (fun q : Polynomial k => q.coeff (p * n)) h
    rw [coeff_expand_eq k p hp, coeff_expand_eq k p hp, if_pos (dvd_mul_right p n),
      if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left _ hp] at this
    exact this
  have hcart_deriv : ∀ f : Polynomial k, cartier1 k p (Polynomial.derivative f) = 0 := by
    intro f; ext n
    rw [coeff_cartier1 k p hp, Polynomial.coeff_derivative, Polynomial.coeff_zero]
    have hdvd : p ∣ p * n + (p - 1) + 1 := ⟨n + 1, by nlinarith [Nat.sub_add_cancel hp]⟩
    rw [show ((p * n + (p - 1) : ℕ) : k) + 1 = ((p * n + (p - 1) + 1 : ℕ) : k) by push_cast; rfl,
      (CharP.cast_eq_zero_iff k p _).mpr hdvd, mul_zero]
  have hcart_lin : ∀ f g : Polynomial k,
      cartier1 k p (Polynomial.expand k p f * g) = f * cartier1 k p g := by
    intro f g
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, add_mul, map_add, ha, hb, add_mul]
    | monomial j c =>
      ext n
      rw [coeff_cartier1 k p hp, Polynomial.expand_monomial, mul_comm j p,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        mul_assoc, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
      by_cases hjn : j ≤ n
      · have hle : p * j ≤ p * n + (p - 1) := by nlinarith
        rw [if_pos hle, if_pos hjn, coeff_cartier1 k p hp]
        congr 2; have : p * n + (p - 1) - p * j = p * (n - j) + (p - 1) := by
          have : p * n = p * j + p * (n - j) := by rw [← mul_add, Nat.add_sub_of_le hjn]
          omega
        exact this
      · have hgt : p * n + (p - 1) < p * j := by
          have hj1 : n + 1 ≤ j := by omega
          have h1 : p * n + p ≤ p * j := by nlinarith
          omega
        rw [if_neg (by omega : ¬ p * j ≤ p * n + (p - 1)), if_neg hjn]
  have hcart_frob : ∀ f g : Polynomial k,
      cartier1 k p (f ^ p * g) = f.map (frobenius k p) * cartier1 k p g := by
    intro f g
    rw [← expand_map_frobenius k p f, hcart_lin]
  have hker_eq : LinearMap.ker (cartier1 k p) =
      LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      have hmiss : ∀ n : ℕ, f.coeff (p * n + (p - 1)) = 0 := fun n => by
        have := congrArg (fun q : Polynomial k => q.coeff n) hf
        rwa [coeff_cartier1 k p hp, Polynomial.coeff_zero] at this
      classical
      let F : Polynomial k := f.support.sum fun m =>
        Polynomial.C (f.coeff m * ((m + 1 : ℕ) : k)⁻¹) * Polynomial.X ^ (m + 1)
      refine ⟨F, ?_⟩
      ext m
      change (Polynomial.derivative F).coeff m = f.coeff m
      rw [Polynomial.coeff_derivative]
      have hFc : F.coeff (m + 1) =
          if m ∈ f.support then f.coeff m * ((m + 1 : ℕ) : k)⁻¹ else 0 := by
        change (f.support.sum fun j =>
          Polynomial.C (f.coeff j * ((j + 1 : ℕ) : k)⁻¹) * Polynomial.X ^ (j + 1)).coeff (m + 1) = _
        rw [Polynomial.finsetSum_coeff]
        by_cases hm : m ∈ f.support
        · rw [if_pos hm, Finset.sum_eq_single m]
          · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
          · intro j _ hne; rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
          · intro h'; exact absurd hm h'
        · rw [if_neg hm]
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h' => hm (by
            have hjm : j = m := by omega
            exact hjm ▸ hj))]
      rw [hFc]
      by_cases hm : m ∈ f.support
      · rw [if_pos hm]
        have hndvd : ¬ p ∣ m + 1 := by
          intro ⟨q, hq⟩
          have hqpos : 1 ≤ q := by
            by_contra h0; push Not at h0; interval_cases q; omega
          have hmeq : m = p * (q - 1) + (p - 1) := by
            have hqeq : q = (q - 1) + 1 := by omega
            have hmul : p * q = p * (q - 1) + p := by
              conv_lhs => rw [hqeq]
              rw [mul_add, mul_one]
            omega
          exact Polynomial.mem_support_iff.mp hm (hmeq ▸ hmiss (q - 1))
        have hne : ((m + 1 : ℕ) : k) ≠ 0 :=
          fun hz => hndvd ((CharP.cast_eq_zero_iff k p (m + 1)).mp hz)
        rw [mul_assoc, show (m : k) + 1 = ((m + 1 : ℕ) : k) by push_cast; rfl,
          inv_mul_cancel₀ hne, mul_one]
      · rw [if_neg hm, zero_mul]
        exact (Polynomial.notMem_support_iff.mp hm).symm
    · rintro _ ⟨f, rfl⟩
      exact LinearMap.mem_ker.mpr (hcart_deriv f)
  have hsurj : Function.Surjective (cartier1 k p) := by
    intro g
    refine ⟨Polynomial.expand k p g * Polynomial.X ^ (p - 1), ?_⟩
    rw [hcart_lin]
    suffices h1 : cartier1 k p (Polynomial.X ^ (p - 1)) = 1 by rw [h1, mul_one]
    ext n
    rw [coeff_cartier1 k p hp, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · have hpos_pn : 1 ≤ p * n := Nat.mul_pos hp (Nat.pos_of_ne_zero hn)
      have hne : p * n + (p - 1) ≠ p - 1 := by omega
      simp [hn, hne, hp_prime.ne_zero]
  let e : (Polynomial k ⧸ LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)) ≃ₗ[k] Polynomial k :=
    (Submodule.quotEquivOfEq _ _ hker_eq.symm).trans ((cartier1 k p).quotKerEquivOfSurjective hsurj)
  have he_mk : ∀ f : Polynomial k, e (Submodule.Quotient.mk f) = cartier1 k p f := fun _ => rfl
  refine ⟨hderiv_frob, hker_deriv, hexp_inj, hcart_deriv, hcart_lin, hcart_frob,
    hker_eq, hsurj, e, he_mk, fun f g => ?_⟩
  rw [he_mk, he_mk, hcart_lin]

lemma part3 (k σ : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (i : σ) (f g : MvPolynomial σ k) :
    MvPolynomial.pderiv i (f ^ p) = 0 ∧
    MvPolynomial.pderiv i (f ^ p * g) = f ^ p * MvPolynomial.pderiv i g ∧
    ((∀ j : σ, MvPolynomial.pderiv j f = 0) ↔
      ∀ e : σ →₀ ℕ, MvPolynomial.coeff e f ≠ 0 → ∀ j : σ, p ∣ e j) := by
  classical
  haveI : CharP (MvPolynomial σ k) p := by
    refine ⟨fun n => ?_⟩
    rw [← map_natCast (MvPolynomial.C : k →+* MvPolynomial σ k), MvPolynomial.C_eq_zero]
    exact CharP.cast_eq_zero_iff k p n
  have hp0 : MvPolynomial.pderiv i (f ^ p) = 0 := by
    rw [(MvPolynomial.pderiv i).leibniz_pow f p, ← Nat.cast_smul_eq_nsmul (MvPolynomial σ k) p,
      CharP.cast_eq_zero (MvPolynomial σ k) p, zero_smul]
  have hfrob : MvPolynomial.pderiv i (f ^ p * g) = f ^ p * MvPolynomial.pderiv i g := by
    rw [(MvPolynomial.pderiv i).leibniz, hp0, smul_zero, add_zero, smul_eq_mul]
  refine ⟨hp0, hfrob, ?_⟩
  constructor
  · intro h e he j
    have hc : MvPolynomial.coeff (e - Finsupp.single j 1) (MvPolynomial.pderiv j f) = 0 := by
      rw [h j, MvPolynomial.coeff_zero]
    by_cases hpos : 0 < e j
    · have hadd : e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
        ext t; by_cases htj : t = j
        · subst htj; simp; omega
        · simp [htj]
      rw [MvPolynomial.coeff_pderiv, hadd] at hc
      have hval : ((e - Finsupp.single j 1 : σ →₀ ℕ) j) + 1 = e j := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [show (((e - Finsupp.single j 1 : σ →₀ ℕ) j : ℕ) : k) + 1 = ((e j : ℕ) : k) by
        rw [← hval]; push_cast; rfl] at hc
      rcases mul_eq_zero.mp hc with hcf | hz
      · exact absurd hcf he
      · exact (CharP.cast_eq_zero_iff k p (e j)).mp hz
    · have h0 : e j = 0 := by omega
      rw [h0]; exact dvd_zero p
  · intro h j
    ext e
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hcf : MvPolynomial.coeff (e + Finsupp.single j 1) f = 0
    · rw [hcf, zero_mul]
    · have hdvd : p ∣ (e + Finsupp.single j 1 : σ →₀ ℕ) j := h (e + Finsupp.single j 1) hcf j
      have hval : (e + Finsupp.single j 1 : σ →₀ ℕ) j = e j + 1 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
      rw [hval] at hdvd
      rw [show ((e j : ℕ) : k) + 1 = ((e j + 1 : ℕ) : k) by push_cast; rfl,
        (CharP.cast_eq_zero_iff k p (e j + 1)).mpr hdvd, mul_zero]

end OMA396632

theorem OMA.solution : type_of% @OMA.S_mo_396632.main :=
  ⟨OMA396632.part1, OMA396632.part2, OMA396632.part3⟩
