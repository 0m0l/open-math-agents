import OMAStatements.S_timpanella_permutation_trinomial_ea_classes

/-!
# Extended affine equivalence classes of Timpanella’s permutation trinomials

Elementary proof of Conjecture 5.11 of M. Timpanella (arXiv:2606.08809v1).
-/

open OMA.S_timpanella_permutation_trinomial_ea_classes

namespace TimpProof

section Helpers

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev emb (a : ZMod p) : GaloisField p 2 :=
  algebraMap (ZMod p) (GaloisField p 2) a

private noncomputable local instance : Fintype (GaloisField p 2) := Fintype.ofFinite _

private lemma emb_inj : Function.Injective (emb (p := p)) :=
  (algebraMap (ZMod p) (GaloisField p 2)).injective

private lemma emb_eq_ofNat {n : ℕ} [n.AtLeastTwo] :
    emb (p := p) (OfNat.ofNat n) = OfNat.ofNat n := by
  change algebraMap (ZMod p) (GaloisField p 2) (OfNat.ofNat n) = OfNat.ofNat n
  exact map_ofNat _ n

private lemma card_GF : Fintype.card (GaloisField p 2) = p ^ 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p 2 (by norm_num)

private lemma charP_GF : CharP (GaloisField p 2) p := by
  exact (RingHom.charP_iff_charP (algebraMap (ZMod p) (GaloisField p 2)) p).mp inferInstance

private lemma pow_card_eq_self (x : GaloisField p 2) : x ^ (p ^ 2) = x := by
  have h := FiniteField.pow_card x
  rwa [card_GF] at h

private lemma frob_add (x y : GaloisField p 2) : (x + y) ^ p = x ^ p + y ^ p := by
  have : CharP (GaloisField p 2) p := charP_GF
  exact add_pow_char x y p

private lemma frob_sub (x y : GaloisField p 2) : (x - y) ^ p = x ^ p - y ^ p := by
  have : CharP (GaloisField p 2) p := charP_GF
  exact sub_pow_char x y

private lemma frob_neg (x : GaloisField p 2) : (-x) ^ p = -x ^ p := by
  have := frob_sub (0 : GaloisField p 2) x
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simpa [zero_pow hp0] using this

private lemma frob_emb (a : ZMod p) : (emb a) ^ p = emb a := by
  rw [← map_pow, ZMod.pow_card]

private lemma frob_invol (x : GaloisField p 2) : (x ^ p) ^ p = x := by
  rw [← pow_mul, ← sq, pow_card_eq_self]

private lemma frob_eq_self_iff (x : GaloisField p 2) :
    x ^ p = x ↔ ∃ s : ZMod p, emb s = x := by
  constructor
  · intro hx
    let S : Finset (GaloisField p 2) :=
      Finset.univ.image (emb (p := p))
    let T : Finset (GaloisField p 2) :=
      (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots.toFinset
    have hST : S ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots]
      · simp [Polynomial.IsRoot, frob_emb]
      · have hp : 1 < p := (Fact.out : p.Prime).one_lt
        intro h0
        have := congrArg (fun f : Polynomial (GaloisField p 2) => f.coeff p) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hp.ne] at this
    have hcardS : S.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) (GaloisField p 2)).injective,
        Finset.card_univ, ZMod.card]
    have hcardT : T.card ≤ p := by
      have hp : 1 < p := (Fact.out : p.Prime).one_lt
      calc T.card ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).roots.card :=
            Multiset.toFinset_card_le _
        _ ≤ (Polynomial.X ^ p - Polynomial.X : Polynomial (GaloisField p 2)).natDegree :=
            Polynomial.card_roots' _
        _ ≤ p := by
            refine (Polynomial.natDegree_sub_le _ _).trans ?_
            simp [hp.le]
    have hSTeq : S = T := Finset.eq_of_subset_of_card_le hST (hcardT.trans hcardS.symm.le)
    have hxT : x ∈ T := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots]
      · simp [Polynomial.IsRoot, hx]
      · have hp : 1 < p := (Fact.out : p.Prime).one_lt
        intro h0
        have := congrArg (fun f : Polynomial (GaloisField p 2) => f.coeff p) h0
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, hp.ne] at this
    rw [← hSTeq] at hxT
    rcases Finset.mem_image.mp hxT with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact frob_emb s

private lemma trinomial_zero (a b : ZMod p) : trinomial p a b 0 = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ^ 2 - p + 1 ≠ 0 := by nlinarith
  have h2 : p ^ 2 ≠ 0 := by nlinarith
  have h3 : 2 * p - 1 ≠ 0 := by omega
  simp [trinomial, zero_pow h1, zero_pow h2, zero_pow h3]

private lemma trinomial_eq_rat (a b : ZMod p) {x : GaloisField p 2} (hx : x ≠ 0) :
    trinomial p a b x =
      x ^ 2 * (x ^ p)⁻¹ + emb a * x + emb b * (x ^ p) ^ 2 * x⁻¹ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hxp : x ^ p ≠ 0 := pow_ne_zero p hx
  have h1 : x ^ (p ^ 2 - p + 1) = x ^ 2 * (x ^ p)⁻¹ := by
    apply mul_right_cancel₀ hxp
    rw [mul_assoc, inv_mul_cancel₀ hxp, mul_one, ← pow_add]
    have hp2 : p ≤ p ^ 2 := by nlinarith
    have hexp : p ^ 2 - p + 1 + p = p ^ 2 + 1 := by omega
    rw [hexp, pow_add, pow_one, pow_card_eq_self, sq]
  have h2 : x ^ (p ^ 2) = x := pow_card_eq_self x
  have h3 : x ^ (2 * p - 1) = (x ^ p) ^ 2 * x⁻¹ := by
    apply mul_right_cancel₀ hx
    rw [mul_assoc, inv_mul_cancel₀ hx, mul_one, ← pow_succ]
    have hexp : 2 * p - 1 + 1 = p * 2 := by omega
    rw [hexp, pow_mul]
  rw [trinomial, h1, h2, h3]
  change x ^ 2 * (x ^ p)⁻¹ + emb a * x + emb b * ((x ^ p) ^ 2 * x⁻¹) = _
  ring

private lemma trinomial_eq_div (a b : ZMod p) {x : GaloisField p 2} (hx : x ≠ 0) :
    trinomial p a b x =
      (x ^ 3 + emb b * (x ^ p) ^ 3) * (x * x ^ p)⁻¹ + emb a * x := by
  rw [trinomial_eq_rat a b hx]
  have hxp : x ^ p ≠ 0 := pow_ne_zero p hx
  field_simp [hx, hxp]
  ring

private lemma trinomial_frob_nonlin (b : ZMod p) (x : GaloisField p 2) :
    (trinomial p 0 b x) ^ p = trinomial p 0 1 x + emb (b - 1) * x ^ (p ^ 2 - p + 1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hx : x = 0
  · subst hx
    have h1 : p ^ 2 - p + 1 ≠ 0 := by nlinarith
    simp [trinomial_zero, zero_pow h1, zero_pow (Fact.out : p.Prime).ne_zero]
  · rw [trinomial_eq_rat 0 b hx, trinomial_eq_rat 0 1 hx]
    have h1 : x ^ (p ^ 2 - p + 1) = x ^ 2 * (x ^ p)⁻¹ := by
      have hxp : x ^ p ≠ 0 := pow_ne_zero p hx
      apply mul_right_cancel₀ hxp
      rw [mul_assoc, inv_mul_cancel₀ hxp, mul_one, ← pow_add]
      have hp2 : p ≤ p ^ 2 := by nlinarith
      have hexp : p ^ 2 - p + 1 + p = p ^ 2 + 1 := by omega
      rw [hexp, pow_add, pow_one, pow_card_eq_self, sq]
    rw [h1]
    change (x ^ 2 * (x ^ p)⁻¹ + emb 0 * x + emb b * (x ^ p) ^ 2 * x⁻¹) ^ p =
      (x ^ 2 * (x ^ p)⁻¹ + emb 0 * x + emb 1 * (x ^ p) ^ 2 * x⁻¹) + emb (b - 1) * (x ^ 2 * (x ^ p)⁻¹)
    simp only [map_zero, zero_mul, add_zero, map_one, one_mul, map_sub]
    rw [frob_add, mul_pow, mul_pow, mul_pow, frob_emb, inv_pow, frob_invol]
    rw [show (x ^ 2) ^ p = (x ^ p) ^ 2 from pow_right_comm x 2 p]
    rw [show ((x ^ p) ^ 2) ^ p = x ^ 2 by rw [pow_right_comm, frob_invol]]
    rw [inv_pow]
    ring

private lemma nat_cast_ne_zero_of_lt (n : ℕ) (hn1 : 0 < n) (hn2 : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  exact (Nat.le_of_dvd hn1 hd).not_gt hn2

private lemma exists_nonsquare (hp : 3 ≤ p) : ∃ δ : ZMod p, ¬ IsSquare δ := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fun x : ZMod p => x ^ 2) := by
    intro y
    rcases h y with ⟨x, rfl⟩
    exact ⟨x, by ring⟩
  have hinj : Function.Injective (fun x : ZMod p => x ^ 2) :=
    Finite.injective_iff_surjective.mpr hsurj
  have h1 : ((1 : ZMod p) ^ 2) = ((-1 : ZMod p) ^ 2) := by ring
  have heq : (1 : ZMod p) = -1 := hinj h1
  have h2 : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 - (-1) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  exact nat_cast_ne_zero_of_lt 2 (by omega) (by omega) h2

private lemma exists_sqrt_nonsquare (hp : 3 ≤ p) {δ : ZMod p} (hδ : ¬ IsSquare δ) :
    ∃ ω : GaloisField p 2, ω ^ 2 = emb δ ∧ ω ^ p = -ω ∧ ω ≠ 0 := by
  have hδ0 : δ ≠ 0 := fun h => hδ (h ▸ IsSquare.zero)
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hcard_ne_two : ringChar (GaloisField p 2) ≠ 2 := by
    have : CharP (GaloisField p 2) p := charP_GF
    rw [ringChar.eq (GaloisField p 2) p]
    omega
  have hsq : IsSquare (emb δ) := by
    rw [FiniteField.isSquare_iff hcard_ne_two (map_ne_zero_of_mem_nonZeroDivisors _
      (algebraMap (ZMod p) (GaloisField p 2)).injective (mem_nonZeroDivisors_of_ne_zero hδ0))]
    rw [card_GF]
    have hexp : (p ^ 2) / 2 = p / 2 * (p + 1) := by
      have hk : p = 2 * (p / 2) + 1 := by omega
      have h1 : p ^ 2 = 2 * (p / 2 * (p + 1)) + 1 := by nlinarith
      omega
    rw [hexp, pow_mul, ← map_pow]
    have hδp : δ ^ (p / 2) = -1 := by
      have hcard_ne_two' : ringChar (ZMod p) ≠ 2 := by
        rw [ringChar.eq (ZMod p) p]; omega
      have hne : δ ^ (p / 2) ≠ 1 := by
        intro h1
        apply hδ
        rw [FiniteField.isSquare_iff hcard_ne_two' hδ0, ZMod.card]
        exact h1
      have hsq1 : (δ ^ (p / 2)) ^ 2 = 1 := by
        rw [← pow_mul]
        have hk : p / 2 * 2 = p - 1 := by omega
        rw [hk]
        exact ZMod.pow_card_sub_one_eq_one hδ0
      exact (sq_eq_one_iff.mp hsq1).resolve_left hne
    rw [hδp, map_neg, map_one]
    have heven : Even (p + 1) := by exact ⟨p / 2 + 1, by omega⟩
    exact heven.neg_one_pow
  rcases hsq with ⟨ω, hω⟩
  have hω2 : ω ^ 2 = emb δ := by rw [sq, ← hω]
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hω2
    exact hδ0 ((algebraMap (ZMod p) (GaloisField p 2)).injective (by simpa using hω2.symm))
  have hωpsq : (ω ^ p) ^ 2 = ω ^ 2 := by
    rw [← pow_mul, mul_comm p 2, pow_mul, hω2, frob_emb]
  have hωp : ω ^ p = -ω := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hωpsq with heq | hneg
    · exfalso
      rcases (frob_eq_self_iff ω).mp heq with ⟨s, hs⟩
      rw [← hs, ← map_pow] at hω2
      have hds : s ^ 2 = δ := (algebraMap (ZMod p) (GaloisField p 2)).injective hω2
      exact hδ ⟨s, by rw [← sq, hds]⟩
    · exact hneg
  exact ⟨ω, hω2, hωp, hω0⟩

private lemma nonsquare_ne_zero {δ : ZMod p} (hδ : ¬ IsSquare δ) : δ ≠ 0 :=
  fun h => hδ (h ▸ IsSquare.zero)

private lemma nonsquare_ne_one {δ : ZMod p} (hδ : ¬ IsSquare δ) : δ ≠ 1 :=
  fun h => hδ (h ▸ IsSquare.one)

private lemma norm_eq_zero_iff {δ : ZMod p} (hδ : ¬ IsSquare δ) {s t : ZMod p} :
    s ^ 2 - δ * t ^ 2 = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    by_cases ht : t = 0
    · subst ht
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at h
      exact ⟨eq_zero_of_pow_eq_zero h, rfl⟩
    · exfalso
      apply hδ
      refine ⟨s * t⁻¹, ?_⟩
      have hst : s ^ 2 = δ * t ^ 2 := sub_eq_zero.mp h
      field_simp [ht]
      linear_combination -hst
  · rintro ⟨rfl, rfl⟩; ring

private lemma norm_ne_zero {δ : ZMod p} (hδ : ¬ IsSquare δ) {s t : ZMod p}
    (h : s ≠ 0 ∨ t ≠ 0) : s ^ 2 - δ * t ^ 2 ≠ 0 := by
  intro hz
  rcases (norm_eq_zero_iff hδ).mp hz with ⟨rfl, rfl⟩
  simp at h

private lemma basis_eq_iff (hp : 3 ≤ p) {ω : GaloisField p 2} (hωp : ω ^ p = -ω)
    (hω0 : ω ≠ 0) {s₁ t₁ s₂ t₂ : ZMod p} :
    emb s₁ + emb t₁ * ω = emb s₂ + emb t₂ * ω ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  constructor
  · intro h
    have h2 : (2 : GaloisField p 2) ≠ 0 := by
      rw [show (2 : GaloisField p 2) = emb (2 : ZMod p) from (emb_eq_ofNat (n := 2)).symm]
      exact (map_ne_zero_iff _ emb_inj).mpr
        (nat_cast_ne_zero_of_lt 2 (by omega) (by omega))
    have hf : emb s₁ - emb t₁ * ω = emb s₂ - emb t₂ * ω := by
      have := congrArg (fun x : GaloisField p 2 => x ^ p) h
      simpa only [frob_add, mul_pow, frob_emb, hωp, mul_neg, ← sub_eq_add_neg] using this
    have hs : emb s₁ = emb s₂ := by
      have hadd := congrArg₂ (· + ·) h hf
      have : (2 : GaloisField p 2) * emb s₁ = (2 : GaloisField p 2) * emb s₂ := by
        linear_combination hadd
      exact mul_left_cancel₀ h2 this
    have ht : emb t₁ = emb t₂ := by
      have hsub := congrArg₂ (· - ·) h hf
      have : (2 : GaloisField p 2) * ω * emb t₁ = (2 : GaloisField p 2) * ω * emb t₂ := by
        linear_combination hsub
      exact mul_left_cancel₀ (mul_ne_zero h2 hω0) this
    exact ⟨(algebraMap (ZMod p) (GaloisField p 2)).injective hs,
      (algebraMap (ZMod p) (GaloisField p 2)).injective ht⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma basis_exists (hp : 3 ≤ p) {ω : GaloisField p 2} (hωp : ω ^ p = -ω)
    (hω0 : ω ≠ 0) (x : GaloisField p 2) :
    ∃ s t : ZMod p, emb s + emb t * ω = x := by
  let f : ZMod p × ZMod p → GaloisField p 2 := fun q => emb q.1 + emb q.2 * ω
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    have := (basis_eq_iff hp hωp hω0).mp h
    exact Prod.ext this.1 this.2
  have hcard : Fintype.card (ZMod p × ZMod p) = Fintype.card (GaloisField p 2) := by
    rw [Fintype.card_prod, ZMod.card, card_GF, sq]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  rcases hsurj x with ⟨⟨s, t⟩, h⟩
  exact ⟨s, t, h⟩

private lemma trinomial_coord {δ : ZMod p} (hδ : ¬ IsSquare δ)
    {ω : GaloisField p 2} (hω2 : ω ^ 2 = emb δ) (hωp : ω ^ p = -ω)
    (a b s t : ZMod p) (h : s ≠ 0 ∨ t ≠ 0) :
    trinomial p a b (emb s + emb t * ω) =
      emb (((1 + b) * (s ^ 3 + 3 * δ * s * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) + a * s) +
      emb (((1 - b) * (3 * s ^ 2 * t + δ * t ^ 3) * (s ^ 2 - δ * t ^ 2)⁻¹) + a * t) * ω := by
  set x := emb s + emb t * ω
  have hn0 : s ^ 2 - δ * t ^ 2 ≠ 0 := norm_ne_zero hδ h
  have hne : emb (s ^ 2 - δ * t ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (ZMod p) (GaloisField p 2)).injective).mpr hn0
  have hxp : x ^ p = emb s - emb t * ω := by
    show (emb s + emb t * ω) ^ p = emb s - emb t * ω
    rw [frob_add, mul_pow, frob_emb, frob_emb, hωp]; ring
  have hprod : x * x ^ p = emb (s ^ 2 - δ * t ^ 2) := by
    rw [hxp]
    show (emb s + emb t * ω) * (emb s - emb t * ω) = emb (s ^ 2 - δ * t ^ 2)
    have hmul : (emb s + emb t * ω) * (emb s - emb t * ω) = (emb s) ^ 2 - (emb t) ^ 2 * ω ^ 2 := by
      ring
    rw [hmul, hω2]
    simp only [map_sub, map_mul, map_pow]
    ring
  have hx0 : x ≠ 0 := fun hx => hne (by rw [← hprod, hx, zero_mul])
  rw [trinomial_eq_div a b hx0, hprod]
  have hcube : x ^ 3 = emb (s ^ 3 + 3 * δ * s * t ^ 2) + emb (3 * s ^ 2 * t + δ * t ^ 3) * ω := by
    have : x ^ 3 = (emb s) ^ 3 + 3 * (emb s) ^ 2 * emb t * ω +
        3 * emb s * (emb t) ^ 2 * ω ^ 2 + (emb t) ^ 3 * (ω ^ 2 * ω) := by
      show (emb s + emb t * ω) ^ 3 = _
      ring
    rw [this, hω2]
    simp [map_add, map_mul, map_pow, map_ofNat]
    ring
  have hpcube : (x ^ p) ^ 3 =
      emb (s ^ 3 + 3 * δ * s * t ^ 2) - emb (3 * s ^ 2 * t + δ * t ^ 3) * ω := by
    have : (x ^ p) ^ 3 = (emb s) ^ 3 - 3 * (emb s) ^ 2 * emb t * ω +
        3 * emb s * (emb t) ^ 2 * ω ^ 2 - (emb t) ^ 3 * (ω ^ 2 * ω) := by
      rw [hxp]; ring
    rw [this, hω2]
    simp [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hcube, hpcube]
  simp only [map_add, map_sub, map_mul, map_one, map_inv₀]
  ring

private lemma rat_inj (hp : 5 ≤ p) {δ : ZMod p} (hδ : ¬ IsSquare δ) :
    Function.Injective (fun r : ZMod p => r * (r ^ 2 - 9 * δ) * (r ^ 2 - δ)⁻¹) := by
  have hδ0 : δ ≠ 0 := nonsquare_ne_zero hδ
  have h4 : (4 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 4 (by omega) (by omega)
  have hd : ∀ r : ZMod p, r ^ 2 - δ ≠ 0 := fun r h =>
    hδ ⟨r, by rw [← sq, sub_eq_zero.mp h]⟩
  intro r₁ r₂ heq
  by_contra hne
  have hnum :
      r₁ * (r₁ ^ 2 - 9 * δ) * (r₂ ^ 2 - δ) - r₂ * (r₂ ^ 2 - 9 * δ) * (r₁ ^ 2 - δ) = 0 := by
    have := heq
    field_simp [hd r₁, hd r₂] at this
    linear_combination this
  have hQ :
      r₁ ^ 2 * r₂ ^ 2 - δ * r₁ ^ 2 + 8 * δ * r₁ * r₂ - δ * r₂ ^ 2 + 9 * δ ^ 2 = 0 := by
    have hfac :
        (r₁ - r₂) * (r₁ ^ 2 * r₂ ^ 2 - δ * r₁ ^ 2 + 8 * δ * r₁ * r₂ - δ * r₂ ^ 2 + 9 * δ ^ 2) =
          0 := by
      linear_combination hnum
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hUV :
      (r₁ * (r₂ ^ 2 - δ) + 4 * δ * r₂) ^ 2 - δ * (r₂ ^ 2 + 3 * δ) ^ 2 = 0 := by
    linear_combination (r₂ ^ 2 - δ) * hQ
  rcases (norm_eq_zero_iff hδ).mp hUV with ⟨hU, hV⟩
  have hr2sq : r₂ ^ 2 = -3 * δ := by linear_combination hV
  have hdiff : 4 * δ * (r₂ - r₁) = 0 := by
    rw [hr2sq] at hU
    linear_combination hU
  have hr : r₂ - r₁ = 0 := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h4 hδ0)
  exact hne (sub_eq_zero.mp hr).symm

private lemma trinomial_omega_symm {ω : GaloisField p 2} (hωp : ω ^ p = -ω)
    (hω0 : ω ≠ 0) (a b : ZMod p) (x : GaloisField p 2) :
    trinomial p (-a) (-b) (ω * x) = -ω * trinomial p a b x := by
  by_cases hx : x = 0
  · subst hx; simp [trinomial_zero]
  · have hωx : ω * x ≠ 0 := mul_ne_zero hω0 hx
    have hxp : x ^ p ≠ 0 := pow_ne_zero p hx
    rw [trinomial_eq_rat (-a) (-b) hωx, trinomial_eq_rat a b hx]
    rw [show (ω * x) ^ p = ω ^ p * x ^ p from mul_pow ω x p, hωp]
    simp only [map_neg]
    field_simp [hω0, hx, hxp]
    ring

lemma ea_refl (F : GaloisField p 2 → GaloisField p 2) : EAEquivalent p F F :=
  ⟨AffineEquiv.refl (ZMod p) (GaloisField p 2),
   AffineEquiv.refl (ZMod p) (GaloisField p 2),
   0, fun x => by simp⟩

lemma ea_symm {F G : GaloisField p 2 → GaloisField p 2}
    (h : EAEquivalent p F G) : EAEquivalent p G F := by
  rcases h with ⟨A₁, A₂, A₃, hFG⟩
  let negL : GaloisField p 2 →ₗ[ZMod p] GaloisField p 2 := -A₁.symm.linear.toLinearMap
  let A₃' : GaloisField p 2 →ᵃ[ZMod p] GaloisField p 2 :=
    negL.toAffineMap.comp (A₃.comp A₂.symm.toAffineMap)
  refine ⟨A₁.symm, A₂.symm, A₃', fun y => ?_⟩
  have h1 : A₁ (F y) = G (A₂.symm y) + (-A₃ (A₂.symm y)) := by
    have := hFG (A₂.symm y)
    simp only [AffineEquiv.apply_symm_apply] at this
    linear_combination -this
  have h2 : A₁.symm (G (A₂.symm y) + (-A₃ (A₂.symm y))) =
      A₁.symm (G (A₂.symm y)) + A₁.symm.linear (-A₃ (A₂.symm y)) := by
    simpa [vadd_eq_add, add_comm] using A₁.symm.map_vadd (G (A₂.symm y)) (-A₃ (A₂.symm y))
  calc F y = A₁.symm (A₁ (F y)) := (A₁.symm_apply_apply _).symm
    _ = A₁.symm (G (A₂.symm y) + (-A₃ (A₂.symm y))) := by rw [h1]
    _ = A₁.symm (G (A₂.symm y)) + A₁.symm.linear (-A₃ (A₂.symm y)) := h2
    _ = A₁.symm (G (A₂.symm y)) + A₃' y := by
        simp [A₃', negL, map_neg]

private noncomputable def mulLinearEquiv {u : GaloisField p 2} (hu : u ≠ 0) :
    GaloisField p 2 ≃ₗ[ZMod p] GaloisField p 2 where
  toFun x := u * x
  invFun x := u⁻¹ * x
  map_add' x y := mul_add u x y
  map_smul' r x := by simp [Algebra.smul_def]; ring
  left_inv x := by field_simp [hu]
  right_inv x := by field_simp [hu]

lemma ea_special (hp : 3 ≤ p) :
    EAEquivalent p (trinomial p (-3) 1) (trinomial p 3 (-1)) := by
  rcases exists_nonsquare hp with ⟨δ, hδ⟩
  rcases exists_sqrt_nonsquare hp hδ with ⟨ω, _, hωp, hω0⟩
  let A₁ : GaloisField p 2 ≃ᵃ[ZMod p] GaloisField p 2 :=
    (mulLinearEquiv (inv_ne_zero (neg_ne_zero.mpr hω0))).toAffineEquiv
  let A₂ : GaloisField p 2 ≃ᵃ[ZMod p] GaloisField p 2 :=
    (mulLinearEquiv hω0).toAffineEquiv
  refine ⟨A₁, A₂, 0, fun x => ?_⟩
  have h := trinomial_omega_symm hωp hω0 3 (-1) x
  have h3 : -(3 : ZMod p) = -3 := rfl
  have h1 : -(-1 : ZMod p) = 1 := by ring
  rw [h3, h1] at h
  change trinomial p 3 (-1) x = (-ω)⁻¹ * trinomial p (-3) 1 (ω * x) + 0
  rw [h, add_zero]
  field_simp [hω0]

lemma admissible_special_one (hp : 5 ≤ p) : Admissible p (-3) 1 := by
  have h3 : (3 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 3 (by omega) (by omega)
  refine ⟨neg_ne_zero.mpr h3, one_ne_zero, ?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  rcases exists_nonsquare (by omega : 3 ≤ p) with ⟨δ, hδ⟩
  rcases exists_sqrt_nonsquare (by omega : 3 ≤ p) hδ with ⟨ω, hω2, hωp, hω0⟩
  have hcoord_f : ∀ s t : ZMod p,
      trinomial p (-3) 1 (emb s + emb t * ω) =
        emb (if s = 0 ∧ t = 0 then 0
             else -s * (s ^ 2 - 9 * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) +
        emb (-3 * t) * ω := by
    intro s t
    by_cases hst : s = 0 ∧ t = 0
    · rcases hst with ⟨rfl, rfl⟩
      simp [trinomial_zero]
    · have hor : s ≠ 0 ∨ t ≠ 0 := by tauto
      rw [if_neg hst, trinomial_coord hδ hω2 hωp (-3) 1 s t hor]
      have hn : s ^ 2 - δ * t ^ 2 ≠ 0 := norm_ne_zero hδ hor
      have hre :
          ((1 + 1) * (s ^ 3 + 3 * δ * s * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) + (-3) * s =
            -s * (s ^ 2 - 9 * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹ := by
        field_simp [hn]; ring
      have him :
          ((1 - 1) * (3 * s ^ 2 * t + δ * t ^ 3) * (s ^ 2 - δ * t ^ 2)⁻¹) + (-3) * t =
            -3 * t := by ring
      rw [hre, him]
  intro x₁ x₂ hx
  rcases basis_exists (by omega) hωp hω0 x₁ with ⟨s₁, t₁, rfl⟩
  rcases basis_exists (by omega) hωp hω0 x₂ with ⟨s₂, t₂, rfl⟩
  rw [hcoord_f s₁ t₁, hcoord_f s₂ t₂] at hx
  rcases (basis_eq_iff (by omega) hωp hω0).mp hx with ⟨hre, him⟩
  have ht : t₁ = t₂ := mul_left_cancel₀ (neg_ne_zero.mpr h3) him
  subst ht
  by_cases ht0 : t₁ = 0
  · subst ht0
    have hsimp : ∀ s : ZMod p,
        (if s = 0 ∧ (0 : ZMod p) = 0 then (0 : ZMod p)
         else -s * (s ^ 2 - 9 * δ * 0 ^ 2) * (s ^ 2 - δ * 0 ^ 2)⁻¹) = -s := by
      intro s
      by_cases hs : s = 0
      · simp [hs]
      · rw [if_neg (by simp [hs])]
        field_simp [hs]; ring
    rw [hsimp s₁, hsimp s₂] at hre
    rw [neg_inj.mp hre]
  · have hn1 : ¬ (s₁ = 0 ∧ t₁ = 0) := fun h => ht0 h.2
    have hn2 : ¬ (s₂ = 0 ∧ t₁ = 0) := fun h => ht0 h.2
    rw [if_neg hn1, if_neg hn2] at hre
    have hrat :
        (s₁ * t₁⁻¹) * ((s₁ * t₁⁻¹) ^ 2 - 9 * δ) * ((s₁ * t₁⁻¹) ^ 2 - δ)⁻¹ =
        (s₂ * t₁⁻¹) * ((s₂ * t₁⁻¹) ^ 2 - 9 * δ) * ((s₂ * t₁⁻¹) ^ 2 - δ)⁻¹ := by
      have hd1 : s₁ ^ 2 - δ * t₁ ^ 2 ≠ 0 := norm_ne_zero hδ (Or.inr ht0)
      have hd2 : s₂ ^ 2 - δ * t₁ ^ 2 ≠ 0 := norm_ne_zero hδ (Or.inr ht0)
      have hdr1 : (s₁ * t₁⁻¹) ^ 2 - δ ≠ 0 := by
        intro hz
        have : s₁ ^ 2 - δ * t₁ ^ 2 = 0 := by field_simp [ht0] at hz; linear_combination hz
        exact hd1 this
      have hdr2 : (s₂ * t₁⁻¹) ^ 2 - δ ≠ 0 := by
        intro hz
        have : s₂ ^ 2 - δ * t₁ ^ 2 = 0 := by field_simp [ht0] at hz; linear_combination hz
        exact hd2 this
      field_simp [ht0, hd1, hd2, hdr1, hdr2] at hre ⊢
      linear_combination -hre
    have hr := rat_inj hp hδ hrat
    have hs : s₁ = s₂ := mul_right_cancel₀ (inv_ne_zero ht0) hr
    rw [hs]

lemma admissible_neg_iff (hp : 3 ≤ p) (a b : ZMod p) :
    Admissible p a b ↔ Admissible p (-a) (-b) := by
  rcases exists_nonsquare hp with ⟨δ, hδ⟩
  rcases exists_sqrt_nonsquare hp hδ with ⟨ω, _, hωp, hω0⟩
  have hcomp :
      trinomial p (-a) (-b) ∘ (fun x => ω * x) = (fun y => -ω * y) ∘ trinomial p a b := by
    funext x
    exact trinomial_omega_symm hωp hω0 a b x
  have h1 : Function.Bijective (fun y : GaloisField p 2 => -ω * y) :=
    (mulLinearEquiv (neg_ne_zero.mpr hω0)).bijective
  have h2 : Function.Bijective (fun x : GaloisField p 2 => ω * x) :=
    (mulLinearEquiv hω0).bijective
  constructor
  · rintro ⟨ha, hb, hbij⟩
    refine ⟨neg_ne_zero.mpr ha, neg_ne_zero.mpr hb, ?_⟩
    have hcb : Function.Bijective (trinomial p (-a) (-b) ∘ fun x => ω * x) := by
      rw [hcomp]; exact h1.comp hbij
    exact (Function.Bijective.of_comp_iff _ h2).mp hcb
  · rintro ⟨ha, hb, hbij⟩
    refine ⟨neg_ne_zero.mp ha, neg_ne_zero.mp hb, ?_⟩
    have hcb : Function.Bijective ((fun y => -ω * y) ∘ trinomial p a b) := by
      rw [← hcomp]; exact hbij.comp h2
    exact (Function.Bijective.of_comp_iff' h1 _).mp hcb

private lemma admissible_f1 (hp : 5 ≤ p) {b c : ZMod p}
    (hb0 : b ≠ 0) (_hb1 : b ≠ 1) (_hbm1 : b ≠ -1) (hc0 : c ≠ 0)
    (hbc : 1 - 4 * b ^ 2 = -3 * c ^ 2) :
    Admissible p (-3 * b) b := by
  have h2 : (2 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 2 (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 3 (by omega) (by omega)
  set α : ZMod p := 1 - 2 * b
  set β : ZMod p := 1 + 2 * b
  have hαβ : α * β = -3 * c ^ 2 := by
    have : α * β = 1 - 4 * b ^ 2 := by dsimp [α, β]; ring
    rw [this, hbc]
  have hα0 : α ≠ 0 := fun h => by
    have : -3 * c ^ 2 = 0 := by rw [← hαβ, h, zero_mul]
    exact (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 hc0)) this
  have hβ0 : β ≠ 0 := fun h => by
    have : -3 * c ^ 2 = 0 := by rw [← hαβ, h, mul_zero]
    exact (mul_ne_zero (neg_ne_zero.mpr h3) (pow_ne_zero 2 hc0)) this
  refine ⟨mul_ne_zero (neg_ne_zero.mpr h3) hb0, hb0, ?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, rfl⟩
  rcases exists_nonsquare (by omega : 3 ≤ p) with ⟨δ, hδ⟩
  rcases exists_sqrt_nonsquare (by omega : 3 ≤ p) hδ with ⟨ω, hω2, hωp, hω0⟩
  have hcoord : ∀ s t : ZMod p, s ≠ 0 ∨ t ≠ 0 →
      trinomial p (-3 * b) b (emb s + emb t * ω) =
        emb (s * (α * s ^ 2 + 3 * β * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) +
        emb (t * (3 * α * s ^ 2 + β * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) * ω := by
    intro s t hor
    rw [trinomial_coord hδ hω2 hωp (-3 * b) b s t hor]
    have hn : s ^ 2 - δ * t ^ 2 ≠ 0 := norm_ne_zero hδ hor
    have hre :
        ((1 + b) * (s ^ 3 + 3 * δ * s * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) + (-3 * b) * s =
          s * (α * s ^ 2 + 3 * β * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹ := by
      apply mul_right_cancel₀ hn
      simp only [add_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
      dsimp [α, β]; ring
    have him :
        ((1 - b) * (3 * s ^ 2 * t + δ * t ^ 3) * (s ^ 2 - δ * t ^ 2)⁻¹) + (-3 * b) * t =
          t * (3 * α * s ^ 2 + β * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹ := by
      apply mul_right_cancel₀ hn
      simp only [add_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one]
      dsimp [α, β]; ring
    rw [hre, him]
  have hnum_s_ne : ∀ s t : ZMod p, s ≠ 0 → α * s ^ 2 + 3 * β * δ * t ^ 2 ≠ 0 := by
    intro s t hs hz
    apply hδ
    by_cases ht : t = 0
    · subst ht
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at hz
      exact False.elim (mul_ne_zero hα0 (pow_ne_zero 2 hs) hz)
    · have h3ct : 3 * c * t ≠ 0 := mul_ne_zero (mul_ne_zero h3 hc0) ht
      have hsq : (α * s) ^ 2 = δ * (3 * c * t) ^ 2 := by
        linear_combination α * hz - 3 * δ * t ^ 2 * hαβ
      refine ⟨(α * s) * (3 * c * t)⁻¹, ?_⟩
      rw [← sq]
      field_simp [h3ct]
      linear_combination -hsq
  have hnum_t_ne : ∀ s t : ZMod p, t ≠ 0 → 3 * α * s ^ 2 + β * δ * t ^ 2 ≠ 0 := by
    intro s t ht hz
    apply hδ
    refine ⟨(α * s) * (c * t)⁻¹, ?_⟩
    have hct : c * t ≠ 0 := mul_ne_zero hc0 ht
    have h3eq : 3 * ((α * s) ^ 2 - δ * (c * t) ^ 2) = 0 := by
      linear_combination α * hz - δ * t ^ 2 * hαβ
    have heq : (α * s) ^ 2 = δ * (c * t) ^ 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h3eq).resolve_left h3)
    field_simp [hct]
    linear_combination -heq
  have hzero_iff : ∀ s t : ZMod p,
      trinomial p (-3 * b) b (emb s + emb t * ω) = 0 ↔ s = 0 ∧ t = 0 := by
    intro s t
    constructor
    · intro hz
      by_contra hst
      have hor : s ≠ 0 ∨ t ≠ 0 := by tauto
      have hn : s ^ 2 - δ * t ^ 2 ≠ 0 := norm_ne_zero hδ hor
      rw [hcoord s t hor, show (0 : GaloisField p 2) = emb 0 + emb 0 * ω by simp] at hz
      rcases (basis_eq_iff (by omega) hωp hω0).mp hz with ⟨hre, him⟩
      have hs0 : s = 0 := by
        by_contra hs
        exact mul_ne_zero (mul_ne_zero hs (hnum_s_ne s t hs)) (inv_ne_zero hn) hre
      have ht0 : t = 0 := by
        by_contra ht
        exact mul_ne_zero (mul_ne_zero ht (hnum_t_ne s t ht)) (inv_ne_zero hn) him
      exact hst ⟨hs0, ht0⟩
    · rintro ⟨rfl, rfl⟩; simp [trinomial_zero]
  intro x₁ x₂ hx
  rcases basis_exists (by omega) hωp hω0 x₁ with ⟨s₁, t₁, rfl⟩
  rcases basis_exists (by omega) hωp hω0 x₂ with ⟨s₂, t₂, rfl⟩
  by_cases h1 : s₁ = 0 ∧ t₁ = 0
  · rcases h1 with ⟨rfl, rfl⟩
    have h2' : s₂ = 0 ∧ t₂ = 0 := (hzero_iff s₂ t₂).mp (by simpa [trinomial_zero] using hx.symm)
    rcases h2' with ⟨rfl, rfl⟩; rfl
  · by_cases h2' : s₂ = 0 ∧ t₂ = 0
    · rcases h2' with ⟨rfl, rfl⟩
      have h1' : s₁ = 0 ∧ t₁ = 0 := (hzero_iff s₁ t₁).mp (by simpa [trinomial_zero] using hx)
      exact False.elim (h1 h1')
    · have hor1 : s₁ ≠ 0 ∨ t₁ ≠ 0 := by tauto
      have hor2 : s₂ ≠ 0 ∨ t₂ ≠ 0 := by tauto
      have hn1 : s₁ ^ 2 - δ * t₁ ^ 2 ≠ 0 := norm_ne_zero hδ hor1
      have hn2 : s₂ ^ 2 - δ * t₂ ^ 2 ≠ 0 := norm_ne_zero hδ hor2
      rw [hcoord s₁ t₁ hor1, hcoord s₂ t₂ hor2] at hx
      rcases (basis_eq_iff (by omega) hωp hω0).mp hx with ⟨hre, him⟩
      have hseq : s₁ = 0 ↔ s₂ = 0 := by
        constructor
        · intro hs1; subst hs1
          simp only [zero_mul] at hre
          by_contra hs2
          exact mul_ne_zero (mul_ne_zero hs2 (hnum_s_ne s₂ t₂ hs2)) (inv_ne_zero hn2) hre.symm
        · intro hs2; subst hs2
          simp only [zero_mul] at hre
          by_contra hs1
          exact mul_ne_zero (mul_ne_zero hs1 (hnum_s_ne s₁ t₁ hs1)) (inv_ne_zero hn1) hre
      have hteq : t₁ = 0 ↔ t₂ = 0 := by
        constructor
        · intro ht1; subst ht1
          simp only [zero_mul] at him
          by_contra ht2
          exact mul_ne_zero (mul_ne_zero ht2 (hnum_t_ne s₂ t₂ ht2)) (inv_ne_zero hn2) him.symm
        · intro ht2; subst ht2
          simp only [zero_mul] at him
          by_contra ht1
          exact mul_ne_zero (mul_ne_zero ht1 (hnum_t_ne s₁ t₁ ht1)) (inv_ne_zero hn1) him
      by_cases hs1 : s₁ = 0
      · have hs2 : s₂ = 0 := hseq.mp hs1
        subst hs1; subst hs2
        have ht1 : t₁ ≠ 0 := fun h => h1 ⟨rfl, h⟩
        have ht2 : t₂ ≠ 0 := fun h => h2' ⟨rfl, h⟩
        have hδ0 : δ ≠ 0 := nonsquare_ne_zero hδ
        have htsimp : ∀ t : ZMod p, t ≠ 0 →
            t * (3 * α * 0 ^ 2 + β * δ * t ^ 2) * (0 ^ 2 - δ * t ^ 2)⁻¹ = -β * t := by
          intro t ht
          have hdn : 0 ^ 2 - δ * t ^ 2 ≠ 0 := norm_ne_zero hδ (Or.inr ht)
          apply mul_right_cancel₀ hdn
          rw [mul_assoc, inv_mul_cancel₀ hdn, mul_one]; ring
        rw [htsimp t₁ ht1, htsimp t₂ ht2] at him
        have ht := mul_left_cancel₀ (neg_ne_zero.mpr hβ0) him
        rw [ht]
      · have hs2 : s₂ ≠ 0 := fun h => hs1 (hseq.mpr h)
        by_cases ht1 : t₁ = 0
        · have ht2 : t₂ = 0 := hteq.mp ht1
          subst ht1; subst ht2
          have hrsimp : ∀ s : ZMod p, s ≠ 0 →
              s * (α * s ^ 2 + 3 * β * δ * 0 ^ 2) * (s ^ 2 - δ * 0 ^ 2)⁻¹ = α * s := by
            intro s hs
            have hdn : s ^ 2 - δ * 0 ^ 2 ≠ 0 := norm_ne_zero hδ (Or.inl hs)
            apply mul_right_cancel₀ hdn
            rw [mul_assoc, inv_mul_cancel₀ hdn, mul_one]; ring
          rw [hrsimp s₁ hs1, hrsimp s₂ hs2] at hre
          have hs := mul_left_cancel₀ hα0 hre
          rw [hs]
        · have ht2 : t₂ ≠ 0 := fun h => ht1 (hteq.mpr h)
          set lam : ZMod p := c * α⁻¹
          have hlam0 : lam ≠ 0 := mul_ne_zero hc0 (inv_ne_zero hα0)
          have hβeq : β = -3 * lam ^ 2 * α := by
            dsimp [lam]; field_simp [hα0]; linear_combination hαβ
          set r₁ : ZMod p := s₁ * t₁⁻¹ * lam⁻¹
          set r₂ : ZMod p := s₂ * t₂⁻¹ * lam⁻¹
          have hratio : ∀ s t : ZMod p, s ≠ 0 → t ≠ 0 →
              (s * (α * s ^ 2 + 3 * β * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹) *
              (t * (3 * α * s ^ 2 + β * δ * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹)⁻¹ =
              (lam * (3 : ZMod p)⁻¹) *
                ((s * t⁻¹ * lam⁻¹) * ((s * t⁻¹ * lam⁻¹) ^ 2 - 9 * δ) *
                 ((s * t⁻¹ * lam⁻¹) ^ 2 - δ)⁻¹) := by
            intro s t hs ht
            have hnt := hnum_t_ne s t ht
            have hnn : s ^ 2 - δ * t ^ 2 ≠ 0 := norm_ne_zero hδ (Or.inr ht)
            have hrden : (s * t⁻¹ * lam⁻¹) ^ 2 - δ ≠ 0 := fun hz =>
              hδ ⟨s * t⁻¹ * lam⁻¹, by rw [← sq, sub_eq_zero.mp hz]⟩
            rw [hβeq]
            field_simp [ht, hlam0, h3, hα0, hnt, hnn, hrden]
            ring
          have hreq :
              r₁ * (r₁ ^ 2 - 9 * δ) * (r₁ ^ 2 - δ)⁻¹ =
              r₂ * (r₂ ^ 2 - 9 * δ) * (r₂ ^ 2 - δ)⁻¹ := by
            have hquot :
                (s₁ * (α * s₁ ^ 2 + 3 * β * δ * t₁ ^ 2) * (s₁ ^ 2 - δ * t₁ ^ 2)⁻¹) *
                (t₁ * (3 * α * s₁ ^ 2 + β * δ * t₁ ^ 2) * (s₁ ^ 2 - δ * t₁ ^ 2)⁻¹)⁻¹ =
                (s₂ * (α * s₂ ^ 2 + 3 * β * δ * t₂ ^ 2) * (s₂ ^ 2 - δ * t₂ ^ 2)⁻¹) *
                (t₂ * (3 * α * s₂ ^ 2 + β * δ * t₂ ^ 2) * (s₂ ^ 2 - δ * t₂ ^ 2)⁻¹)⁻¹ := by
              rw [hre, him]
            rw [hratio s₁ t₁ hs1 ht1, hratio s₂ t₂ hs2 ht2] at hquot
            exact mul_left_cancel₀ (mul_ne_zero hlam0 (inv_ne_zero h3)) hquot
          have hr : r₁ = r₂ := rat_inj hp hδ hreq
          have hz : s₁ * t₁⁻¹ = s₂ * t₂⁻¹ := by
            have := congrArg (· * lam) hr
            simpa [r₁, r₂, hlam0] using this
          set z : ZMod p := s₁ * t₁⁻¹
          have hs1eq : s₁ = z * t₁ := by dsimp [z]; field_simp [ht1]
          have hs2eq : s₂ = z * t₂ := by
            have : s₂ * t₂⁻¹ = z := hz.symm
            field_simp [ht2] at this ⊢; exact this
          have htcoeff : (3 * α * z ^ 2 + β * δ) * (z ^ 2 - δ)⁻¹ ≠ 0 := by
            apply mul_ne_zero
            · have := hnum_t_ne z 1 one_ne_zero
              simpa using this
            · apply inv_ne_zero
              exact fun h => hδ ⟨z, by rw [← sq, sub_eq_zero.mp h]⟩
          have htsimp : ∀ t : ZMod p, t ≠ 0 →
              t * (3 * α * (z * t) ^ 2 + β * δ * t ^ 2) * ((z * t) ^ 2 - δ * t ^ 2)⁻¹ =
              t * ((3 * α * z ^ 2 + β * δ) * (z ^ 2 - δ)⁻¹) := by
            intro t ht
            have hzd : z ^ 2 - δ ≠ 0 := fun h => hδ ⟨z, by rw [← sq, sub_eq_zero.mp h]⟩
            field_simp [ht, hzd]
          rw [hs1eq, hs2eq, htsimp t₁ ht1, htsimp t₂ ht2] at him
          have ht := mul_right_cancel₀ htcoeff him
          rw [hs1eq, hs2eq, ht]

lemma exists_admissible_non_special (hp : 11 ≤ p) :
    ∃ a b : ZMod p, Admissible p a b ∧ ¬ Special p a b := by
  by_cases h11 : p = 11
  · subst h11
    refine ⟨-3 * 2, 2, admissible_f1 (by omega) (c := 4)
      (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert), ?_⟩
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact absurd h (by decide +revert)
    · exact absurd h (by decide +revert)
  · by_cases h13 : p = 13
    · subst h13
      refine ⟨-3 * 3, 3, admissible_f1 (by omega) (c := 4)
        (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert) (by decide +revert), ?_⟩
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact absurd h (by decide +revert)
      · exact absurd h (by decide +revert)
    · have hp17 : 17 ≤ p := by
        have hpr : p.Prime := Fact.out
        by_contra hlt
        interval_cases p
        · exact absurd rfl h11
        · exact (by decide : ¬ Nat.Prime 12) hpr
        · exact absurd rfl h13
        · exact (by decide : ¬ Nat.Prime 14) hpr
        · exact (by decide : ¬ Nat.Prime 15) hpr
        · exact (by decide : ¬ Nat.Prime 16) hpr
      have h11ne : (11 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 11 (by omega) (by omega)
      have h13ne : (13 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 13 (by omega) (by omega)
      have h22ne : (22 : ZMod p) ≠ 0 := by
        have : (22 : ZMod p) = 2 * 11 := by norm_num
        rw [this]
        exact mul_ne_zero (nat_cast_ne_zero_of_lt 2 (by omega) (by omega)) h11ne
      have h4ne : (4 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 4 (by omega) (by omega)
      have h9ne : (9 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 9 (by omega) (by omega)
      have h35ne : (35 : ZMod p) ≠ 0 := by
        have : (35 : ZMod p) = 5 * 7 := by norm_num
        rw [this]
        exact mul_ne_zero (nat_cast_ne_zero_of_lt 5 (by omega) (by omega))
          (nat_cast_ne_zero_of_lt 7 (by omega) (by omega))
      set b : ZMod p := -(13 : ZMod p) * (22 : ZMod p)⁻¹
      set c : ZMod p := (4 : ZMod p) * (11 : ZMod p)⁻¹
      have hb0 : b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h13ne) (inv_ne_zero h22ne)
      have hc0 : c ≠ 0 := mul_ne_zero h4ne (inv_ne_zero h11ne)
      have hb1 : b ≠ 1 := by
        intro h
        dsimp [b] at h
        field_simp [h22ne] at h
        exact h35ne (by linear_combination -h)
      have hbm1 : b ≠ -1 := by
        intro h
        dsimp [b] at h
        field_simp [h22ne] at h
        exact h9ne (by linear_combination h)
      have hbc : 1 - 4 * b ^ 2 = -3 * c ^ 2 := by
        dsimp [b, c]; field_simp [h11ne, h22ne]; ring
      refine ⟨-3 * b, b, admissible_f1 (by omega) hb0 hb1 hbm1 hc0 hbc, ?_⟩
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact hb1 h
      · exact hbm1 h

private lemma sum_sq_ZMod (hp : 5 ≤ p) : ∑ s : ZMod p, s ^ 2 = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 2 (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 3 (by omega) (by omega)
  have heq : (2 : ZMod p) ^ 2 * ∑ s : ZMod p, s ^ 2 = ∑ s : ZMod p, s ^ 2 := by
    rw [Finset.mul_sum]
    have hcomp : ∑ s : ZMod p, (2 * s) ^ 2 = ∑ s : ZMod p, s ^ 2 :=
      Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x : ZMod p => x ^ 2)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  have h0 : ((2 : ZMod p) ^ 2 - 1) * ∑ s : ZMod p, s ^ 2 = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num; exact h3)

private lemma sum_re_sq_eq (hp : 5 ≤ p) {δ : ZMod p} (hδ : ¬ IsSquare δ)
    {ω : GaloisField p 2} (hω2 : ω ^ 2 = emb δ) (hωp : ω ^ p = -ω) (hω0 : ω ≠ 0)
    (a : ZMod p) :
    ∑ s : ZMod p, (s * ((a + 2) * s ^ 2 + (6 - a) * δ) * (s ^ 2 - δ)⁻¹) ^ 2 =
      -8 * δ * (a + 3) := by
  have h2 : (2 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 2 (by omega) (by omega)
  have h2K : (2 : GaloisField p 2) ≠ 0 := by
    rw [show (2 : GaloisField p 2) = emb (2 : ZMod p) from (emb_eq_ofNat (n := 2)).symm]
    exact (map_ne_zero_iff _ emb_inj).mpr h2
  have hd : ∀ s : ZMod p, s ^ 2 - δ ≠ 0 := fun s h =>
    hδ ⟨s, by rw [← sq, sub_eq_zero.mp h]⟩
  have hsm : ∀ s : ZMod p, emb s - ω ≠ 0 := by
    intro s h
    have heq : emb s = ω := sub_eq_zero.mp h
    have hsq : emb (s ^ 2) = emb δ := by
      calc emb (s ^ 2) = (emb s) ^ 2 := map_pow _ _ _
        _ = ω ^ 2 := by rw [heq]
        _ = emb δ := hω2
    exact hδ ⟨s, by rw [← sq]; exact (emb_inj hsq).symm⟩
  have hsp : ∀ s : ZMod p, emb s + ω ≠ 0 := by
    intro s h
    have heq : emb s = -ω := eq_neg_of_add_eq_zero_left h
    have hsq : emb (s ^ 2) = emb δ := by
      calc emb (s ^ 2) = (emb s) ^ 2 := map_pow _ _ _
        _ = (-ω) ^ 2 := by rw [heq]
        _ = ω ^ 2 := neg_sq ω
        _ = emb δ := hω2
    exact hδ ⟨s, by rw [← sq]; exact (emb_inj hsq).symm⟩
  let S : Finset (GaloisField p 2) :=
    Finset.univ.filter (fun u : GaloisField p 2 => u ^ (p + 1) = 1)
  let T : Finset (GaloisField p 2) := S.erase 1
  let φ : ZMod p → GaloisField p 2 := fun s => (emb s + ω) * (emb s - ω)⁻¹
  have hφ_mem : ∀ s : ZMod p, φ s ∈ T := by
    intro s
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ _, ?_⟩
    · intro h1
      have : emb s + ω = emb s - ω := by
        dsimp [φ] at h1
        field_simp [hsm s] at h1; exact h1
      have : (2 : GaloisField p 2) * ω = 0 := by linear_combination this
      exact mul_ne_zero h2K hω0 this
    · dsimp [φ]
      rw [pow_succ, mul_pow, inv_pow, frob_add, frob_sub, frob_emb, hωp]
      have h1 : emb s + -ω = emb s - ω := by ring
      have h2' : emb s - -ω = emb s + ω := by ring
      rw [h1, h2']
      field_simp [hsm s, hsp s]
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    dsimp [φ] at h
    field_simp [hsm s₁, hsm s₂] at h
    have : (2 : GaloisField p 2) * ω * (emb s₁ - emb s₂) = 0 := by linear_combination -h
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h2K hω0))
    exact (algebraMap (ZMod p) (GaloisField p 2)).injective hs
  have hφ_surj : ∀ u ∈ T, ∃ s : ZMod p, φ s = u := by
    intro u hu
    rw [Finset.mem_erase, Finset.mem_filter] at hu
    rcases hu with ⟨hu1, _, hup1⟩
    have hu0 : u ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hup1; exact zero_ne_one hup1
    have hum1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hup : u ^ p = u⁻¹ := by
      apply mul_right_cancel₀ hu0
      rw [inv_mul_cancel₀ hu0, ← pow_succ]
      exact hup1
    set y : GaloisField p 2 := ω * (u + 1) * (u - 1)⁻¹
    have hyp : y ^ p = y := by
      dsimp [y]
      rw [mul_pow, mul_pow, inv_pow, hωp, frob_add, frob_sub, one_pow, hup]
      have huinv : u⁻¹ - 1 ≠ 0 := by
        intro h
        have : u⁻¹ = 1 := sub_eq_zero.mp h
        exact hu1 (by simpa using congrArg Inv.inv this)
      field_simp [hu0, hum1, huinv]
      ring
    rcases (frob_eq_self_iff y).mp hyp with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    dsimp [φ]
    rw [hs]; dsimp [y]
    have hden : ω * (u + 1) * (u - 1)⁻¹ - ω ≠ 0 := by
      have : ω * (u + 1) * (u - 1)⁻¹ - ω = emb s - ω := by rw [hs]
      rw [this]; exact hsm s
    have hnum : y + ω = 2 * ω * u * (u - 1)⁻¹ := by dsimp [y]; field_simp [hum1]; ring
    have hden_eq : y - ω = 2 * ω * (u - 1)⁻¹ := by dsimp [y]; field_simp [hum1]; ring
    calc (y + ω) * (y - ω)⁻¹
        = (2 * ω * u * (u - 1)⁻¹) * (2 * ω * (u - 1)⁻¹)⁻¹ := by rw [hnum, hden_eq]
      _ = u := by field_simp [h2K, hω0, hum1]
  have hsum_T_pow : ∀ k ∈ ({1, 2} : Finset ℕ), ∑ u ∈ T, u ^ k = -1 := by
    intro k hk
    have hcardT : T.card = p := by
      have : T = Finset.univ.image φ := by
        ext u
        constructor
        · intro hu; rcases hφ_surj u hu with ⟨s, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · intro hu; rcases Finset.mem_image.mp hu with ⟨s, _, rfl⟩; exact hφ_mem s
      rw [this, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ZMod.card]
    have h1S : (1 : GaloisField p 2) ∈ S := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, one_pow _⟩
    have hcardS : S.card = p + 1 := by
      have h := Finset.card_erase_add_one h1S
      change T.card + 1 = S.card at h
      rw [← h, hcardT]
    have hk_le : k ≤ 2 := by
      rcases Finset.mem_insert.mp hk with rfl | h
      · omega
      · rw [Finset.mem_singleton.mp h]
    have hk_pos : 0 < k := by
      rcases Finset.mem_insert.mp hk with rfl | h
      · omega
      · rw [Finset.mem_singleton.mp h]; omega
    have hex_g : ∃ g ∈ S, g ^ k ≠ 1 := by
      by_contra hall
      push Not at hall
      let R : Finset (GaloisField p 2) :=
        (Polynomial.X ^ k - 1 : Polynomial (GaloisField p 2)).roots.toFinset
      have hSR : S ⊆ R := by
        intro g hg
        rw [Multiset.mem_toFinset, Polynomial.mem_roots]
        · simp [Polynomial.IsRoot, hall g hg]
        · intro h0
          have := congrArg (fun f : Polynomial (GaloisField p 2) => f.coeff k) h0
          simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hk_pos.ne'] at this
      have hcardR : R.card ≤ k := by
        calc R.card ≤ (Polynomial.X ^ k - 1 : Polynomial (GaloisField p 2)).roots.card :=
              Multiset.toFinset_card_le _
          _ ≤ (Polynomial.X ^ k - 1 : Polynomial (GaloisField p 2)).natDegree :=
              Polynomial.card_roots' _
          _ ≤ k := by
              refine (Polynomial.natDegree_sub_le _ _).trans ?_
              simp
      have : p + 1 ≤ k := hcardS.symm.trans_le ((Finset.card_le_card hSR).trans hcardR)
      omega
    rcases hex_g with ⟨g, hgS, hgk⟩
    have hgp1 : g ^ (p + 1) = 1 := (Finset.mem_filter.mp hgS).2
    have hg0 : g ≠ 0 := by
      intro h; rw [h, zero_pow (by omega)] at hgp1; exact zero_ne_one hgp1
    have hsumS : ∑ u ∈ S, u ^ k = 0 := by
      have hmul : g ^ k * ∑ u ∈ S, u ^ k = ∑ u ∈ S, u ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (g * ·) ?_ ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [mul_pow, hgp1, hu.2, one_mul]⟩
        · intro u₁ _ u₂ _ heq; exact mul_left_cancel₀ hg0 heq
        · intro v hv
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          refine ⟨g⁻¹ * v, ?_, by simp [hg0]⟩
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [mul_pow, inv_pow, hgp1, inv_one, one_mul, hv.2]⟩
        · intro u _; rw [mul_pow]
      have h0 : (g ^ k - 1) * ∑ u ∈ S, u ^ k = 0 := by linear_combination hmul
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hgk)
    have hsplit : ∑ u ∈ T, u ^ k + 1 ^ k = ∑ u ∈ S, u ^ k := Finset.sum_erase_add S _ h1S
    rw [one_pow, hsumS] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hsum_phi : ∀ k ∈ ({1, 2} : Finset ℕ), ∑ s : ZMod p, (φ s) ^ k = -1 := by
    intro k hk
    rw [← hsum_T_pow k hk]
    refine Finset.sum_nbij φ (fun s _ => hφ_mem s) (fun s₁ _ s₂ _ h => hφ_inj h) ?_ (fun _ _ => rfl)
    intro u hu
    rcases hφ_surj u hu with ⟨s, hs⟩
    exact ⟨s, Finset.mem_univ _, hs⟩
  have hsum_phi_inv : ∀ k ∈ ({1, 2} : Finset ℕ), ∑ s : ZMod p, (φ s)⁻¹ ^ k = -1 := by
    intro k hk
    have hinv_eq : ∀ s : ZMod p, (φ s)⁻¹ = φ (-s) := by
      intro s
      dsimp [φ]
      rw [show emb (-s) = -emb s from map_neg _ s]
      rw [show -emb s + ω = -(emb s - ω) by ring, show -emb s - ω = -(emb s + ω) by ring]
      rw [inv_neg, neg_mul_neg, mul_inv_rev, inv_inv]
    conv_lhs =>
      arg 2; ext s; rw [hinv_eq s]
    rw [← hsum_phi k hk]
    exact Equiv.sum_comp (Equiv.neg (ZMod p)) (fun s => (φ s) ^ k)
  have hterm1 : ∀ s : ZMod p,
      emb (2 * δ * s ^ 2 * (s ^ 2 - δ)⁻¹) = (emb δ * (2 : GaloisField p 2)⁻¹) * (φ s + 2 + (φ s)⁻¹) := by
    intro s
    have hprod_sm_sp : emb (s ^ 2 - δ) = (emb s + ω) * (emb s - ω) := by
      calc emb (s ^ 2 - δ) = (emb s) ^ 2 - emb δ := by simp [map_sub, map_pow]
        _ = (emb s) ^ 2 - ω ^ 2 := by rw [hω2]
        _ = (emb s + ω) * (emb s - ω) := by ring
    dsimp [φ]
    rw [show emb (2 * δ * s ^ 2 * (s ^ 2 - δ)⁻¹) =
        2 * emb δ * (emb s) ^ 2 * (emb (s ^ 2 - δ))⁻¹ by simp [map_mul, map_pow, map_inv₀, map_ofNat]]
    rw [hprod_sm_sp]
    field_simp [h2K, hsm s, hsp s]
    ring
  have hterm2 : ∀ s : ZMod p,
      emb (δ * s ^ 2 * (s ^ 2 - δ)⁻¹ ^ 2) = (16 : GaloisField p 2)⁻¹ * ((φ s) ^ 2 - 2 + (φ s)⁻¹ ^ 2) := by
    intro s
    have h16K : (16 : GaloisField p 2) ≠ 0 := by
      rw [show (16 : GaloisField p 2) = (2 : GaloisField p 2) ^ 4 by norm_num]
      exact pow_ne_zero 4 h2K
    have hprod_sm_sp : emb (s ^ 2 - δ) = (emb s + ω) * (emb s - ω) := by
      calc emb (s ^ 2 - δ) = (emb s) ^ 2 - emb δ := by simp [map_sub, map_pow]
        _ = (emb s) ^ 2 - ω ^ 2 := by rw [hω2]
        _ = (emb s + ω) * (emb s - ω) := by ring
    dsimp [φ]
    rw [show emb (δ * s ^ 2 * (s ^ 2 - δ)⁻¹ ^ 2) =
        emb δ * (emb s) ^ 2 * (emb (s ^ 2 - δ))⁻¹ ^ 2 by simp [map_mul, map_pow, map_inv₀]]
    rw [hprod_sm_sp]
    field_simp [h16K, hsm s, hsp s]
    rw [← hω2]; ring
  apply (algebraMap (ZMod p) (GaloisField p 2)).injective
  rw [map_sum]
  have hexpand : ∀ s : ZMod p,
      emb ((s * ((a + 2) * s ^ 2 + (6 - a) * δ) * (s ^ 2 - δ)⁻¹) ^ 2) =
        emb (a + 2) ^ 2 * emb (s ^ 2) +
        8 * emb (a + 2) * emb (2 * δ * s ^ 2 * (s ^ 2 - δ)⁻¹) +
        64 * emb δ * emb (δ * s ^ 2 * (s ^ 2 - δ)⁻¹ ^ 2) := by
    intro s
    have hring :
        (s * ((a + 2) * s ^ 2 + (6 - a) * δ) * (s ^ 2 - δ)⁻¹) ^ 2 =
          (a + 2) ^ 2 * s ^ 2 +
          8 * (a + 2) * (2 * δ * s ^ 2 * (s ^ 2 - δ)⁻¹) +
          64 * δ * (δ * s ^ 2 * (s ^ 2 - δ)⁻¹ ^ 2) := by
      field_simp [hd s]; ring
    rw [hring]
    simp [map_add, map_mul, map_pow, map_ofNat]
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS0 : ∑ s : ZMod p, emb (s ^ 2) = 0 := by
    rw [← map_sum, sum_sq_ZMod hp, map_zero]
  have hcardp : (∑ _s : ZMod p, (2 : GaloisField p 2)) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have : CharP (GaloisField p 2) p := charP_GF
    simp [CharP.cast_eq_zero]
  have hS1 : ∑ s : ZMod p, emb (2 * δ * s ^ 2 * (s ^ 2 - δ)⁻¹) = -emb δ := by
    simp_rw [hterm1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 := hsum_phi 1 (by simp)
    have h1i := hsum_phi_inv 1 (by simp)
    simp only [pow_one] at h1 h1i
    rw [h1, h1i, hcardp]
    field_simp [h2K]
    ring
  have hS2 : ∑ s : ZMod p, emb (δ * s ^ 2 * (s ^ 2 - δ)⁻¹ ^ 2) = -(8 : GaloisField p 2)⁻¹ := by
    simp_rw [hterm2, ← Finset.mul_sum]
    have hadd : ∑ s : ZMod p, ((φ s) ^ 2 - 2 + (φ s)⁻¹ ^ 2) =
        ∑ s : ZMod p, (φ s) ^ 2 - ∑ _s : ZMod p, (2 : GaloisField p 2) +
        ∑ s : ZMod p, (φ s)⁻¹ ^ 2 := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hadd, hsum_phi 2 (by simp), hsum_phi_inv 2 (by simp), hcardp]
    have h8K : (8 : GaloisField p 2) ≠ 0 := by
      rw [show (8 : GaloisField p 2) = (2 : GaloisField p 2) ^ 3 by norm_num]; exact pow_ne_zero 3 h2K
    have h16K : (16 : GaloisField p 2) ≠ 0 := by
      rw [show (16 : GaloisField p 2) = (2 : GaloisField p 2) ^ 4 by norm_num]; exact pow_ne_zero 4 h2K
    field_simp [h8K, h16K]
    ring
  rw [hS0, hS1, hS2]
  have h8K : (8 : GaloisField p 2) ≠ 0 := by
    rw [show (8 : GaloisField p 2) = (2 : GaloisField p 2) ^ 3 by norm_num]; exact pow_ne_zero 3 h2K
  simp only [map_add, map_mul, map_neg, map_ofNat]
  field_simp [h8K]
  ring

private lemma admissible_b_one_eq (hp : 5 ≤ p) {a : ZMod p} (h : Admissible p a 1) :
    a = -3 := by
  rcases exists_nonsquare (by omega : 3 ≤ p) with ⟨δ, hδ⟩
  rcases exists_sqrt_nonsquare (by omega : 3 ≤ p) hδ with ⟨ω, hω2, hωp, hω0⟩
  let g : ZMod p → ZMod p := fun s =>
    s * ((a + 2) * s ^ 2 + (6 - a) * δ) * (s ^ 2 - δ)⁻¹
  have hg_inj : Function.Injective g := by
    intro s₁ s₂ heq
    have htr : trinomial p a 1 (emb s₁ + emb 1 * ω) = trinomial p a 1 (emb s₂ + emb 1 * ω) := by
      rw [trinomial_coord hδ hω2 hωp a 1 s₁ 1 (Or.inr one_ne_zero),
          trinomial_coord hδ hω2 hωp a 1 s₂ 1 (Or.inr one_ne_zero)]
      have hre1 :
          ((1 + 1) * (s₁ ^ 3 + 3 * δ * s₁ * 1 ^ 2) * (s₁ ^ 2 - δ * 1 ^ 2)⁻¹) + a * s₁ = g s₁ := by
        dsimp [g]
        have hd : s₁ ^ 2 - δ ≠ 0 := fun hz => hδ ⟨s₁, by rw [← sq, sub_eq_zero.mp hz]⟩
        field_simp [hd]; ring
      have hre2 :
          ((1 + 1) * (s₂ ^ 3 + 3 * δ * s₂ * 1 ^ 2) * (s₂ ^ 2 - δ * 1 ^ 2)⁻¹) + a * s₂ = g s₂ := by
        dsimp [g]
        have hd : s₂ ^ 2 - δ ≠ 0 := fun hz => hδ ⟨s₂, by rw [← sq, sub_eq_zero.mp hz]⟩
        field_simp [hd]; ring
      rw [hre1, hre2, heq]
      ring
    have hx := h.2.2.1 htr
    exact ((basis_eq_iff (by omega) hωp hω0).mp hx).1
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  have hsum0 : ∑ s : ZMod p, (g s) ^ 2 = 0 := by
    rw [hg_bij.sum_comp (fun x : ZMod p => x ^ 2), sum_sq_ZMod hp]
  rw [sum_re_sq_eq hp hδ hω2 hωp hω0 a] at hsum0
  have h8 : (8 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 2 (by omega) (by omega)
    rw [show (8 : ZMod p) = (2 : ZMod p) ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  have hδ0 : δ ≠ 0 := nonsquare_ne_zero hδ
  have ha3 : a + 3 = 0 := (mul_eq_zero.mp hsum0).resolve_left (mul_ne_zero (neg_ne_zero.mpr h8) hδ0)
  exact eq_neg_of_add_eq_zero_left ha3

lemma admissible_bsq_one_imp_special (hp : 5 ≤ p) {a b : ZMod p}
    (h : Admissible p a b) (hbsq : b ^ 2 = 1) : Special p a b := by
  rcases sq_eq_one_iff.mp hbsq with rfl | rfl
  · exact Or.inl ⟨admissible_b_one_eq hp h, rfl⟩
  · have hneg : Admissible p (-a) 1 := by
      have := (admissible_neg_iff (by omega) a (-1)).mp h
      simpa using this
    have ha : -a = -3 := admissible_b_one_eq hp hneg
    exact Or.inr ⟨neg_inj.mp ha, rfl⟩

lemma special_of_bsq_one {a b : ZMod p} (hs : Special p a b) : b ^ 2 = 1 := by
  rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> ring

private noncomputable def frob_linear (c d : ZMod p) :
    GaloisField p 2 →ₗ[ZMod p] GaloisField p 2 where
  toFun y := emb c * y + emb d * y ^ p
  map_add' x y := by rw [frob_add]; ring
  map_smul' r x := by
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, frob_emb]
    ring

lemma ea_non_special {a b a' b' : ZMod p} (hb : b ^ 2 ≠ 1) (hb' : b' ^ 2 ≠ 1) :
    EAEquivalent p (trinomial p a b) (trinomial p a' b') := by
  have hd : 1 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hb.symm
  have hd' : 1 - b' ^ 2 ≠ 0 := sub_ne_zero.mpr hb'.symm
  set c : ZMod p := (1 - b * b') * (1 - b ^ 2)⁻¹
  set d : ZMod p := (b' - b) * (1 - b ^ 2)⁻¹
  set c' : ZMod p := (1 - b * b') * (1 - b' ^ 2)⁻¹
  set d' : ZMod p := -(b' - b) * (1 - b' ^ 2)⁻¹
  have hcb : c + d * b = 1 := by dsimp [c, d]; field_simp [hd]; ring
  have hdb : c * b + d = b' := by dsimp [c, d]; field_simp [hd]; ring
  have hinv1 : c' * c + d' * d = 1 := by dsimp [c, d, c', d']; field_simp [hd, hd']; ring
  have hinv2 : c' * d + d' * c = 0 := by dsimp [c, d, c', d']; field_simp [hd, hd']; ring
  let L : GaloisField p 2 →ₗ[ZMod p] GaloisField p 2 := frob_linear c d
  let Linv : GaloisField p 2 →ₗ[ZMod p] GaloisField p 2 := frob_linear c' d'
  have hLinvL : ∀ y, Linv (L y) = y := by
    intro y
    change emb c' * (emb c * y + emb d * y ^ p) + emb d' * (emb c * y + emb d * y ^ p) ^ p = y
    rw [frob_add, mul_pow, mul_pow, frob_emb, frob_emb, frob_invol]
    have :
        emb c' * (emb c * y + emb d * y ^ p) + emb d' * (emb c * y ^ p + emb d * y) =
          emb (c' * c + d' * d) * y + emb (c' * d + d' * c) * y ^ p := by
      simp [map_add, map_mul]; ring
    rw [this, hinv1, hinv2]; simp
  have hLLinv : ∀ y, L (Linv y) = y := by
    intro y
    change emb c * (emb c' * y + emb d' * y ^ p) + emb d * (emb c' * y + emb d' * y ^ p) ^ p = y
    rw [frob_add, mul_pow, mul_pow, frob_emb, frob_emb, frob_invol]
    have :
        emb c * (emb c' * y + emb d' * y ^ p) + emb d * (emb c' * y ^ p + emb d' * y) =
          emb (c' * c + d' * d) * y + emb (c' * d + d' * c) * y ^ p := by
      simp [map_add, map_mul]; ring
    rw [this, hinv1, hinv2]; simp
  let A₁ : GaloisField p 2 ≃ᵃ[ZMod p] GaloisField p 2 :=
    (LinearEquiv.ofLinearMap L Linv (LinearMap.ext hLLinv) (LinearMap.ext hLinvL)).toAffineEquiv
  let A₂ : GaloisField p 2 ≃ᵃ[ZMod p] GaloisField p 2 :=
    AffineEquiv.refl (ZMod p) (GaloisField p 2)
  let A₃ : GaloisField p 2 →ᵃ[ZMod p] GaloisField p 2 :=
    (frob_linear (a' - c * a) (-d * a)).toAffineMap
  refine ⟨A₁, A₂, A₃, fun x => ?_⟩
  change trinomial p a' b' x = L (trinomial p a b x) + frob_linear (a' - c * a) (-d * a) x
  by_cases hx : x = 0
  · subst hx; simp [trinomial_zero, L]
  · rw [trinomial_eq_rat a' b' hx, trinomial_eq_rat a b hx]
    dsimp [L, frob_linear]
    rw [frob_add, frob_add, mul_pow, mul_pow, mul_pow, mul_pow, frob_emb, frob_emb,
      inv_pow, inv_pow, frob_invol]
    have hpow1 : (x ^ 2) ^ p = (x ^ p) ^ 2 := pow_right_comm x 2 p
    have hpow2 : ((x ^ p) ^ 2) ^ p = x ^ 2 := by
      have : ((x ^ p) ^ 2) ^ p = ((x ^ p) ^ p) ^ 2 := pow_right_comm (x ^ p) 2 p
      rw [this, frob_invol]
    rw [hpow1, hpow2]
    have hcb' : emb c + emb d * emb b = 1 := by rw [← map_mul, ← map_add, hcb, map_one]
    have hdb' : emb c * emb b + emb d = emb b' := by rw [← map_mul, ← map_add, hdb]
    simp only [map_sub, map_mul, map_neg]
    linear_combination
      -(x ^ 2 * (x ^ p)⁻¹) * hcb' - ((x ^ p) ^ 2 * x⁻¹) * hdb'

private noncomputable def secDiff (F : GaloisField p 2 → GaloisField p 2) (x y : GaloisField p 2) :
    GaloisField p 2 :=
  F (x + y) - F x - F y + F 0

lemma not_ea_special_non_special (hp : 5 ≤ p) {a b a' b' : ZMod p}
    (hb : b ^ 2 = 1) (hb' : b' ^ 2 ≠ 1) :
    ¬ EAEquivalent p (trinomial p a b) (trinomial p a' b') := by
  rintro ⟨A₁, A₂, A₃, hFG⟩
  rcases exists_nonsquare (by omega : 3 ≤ p) with ⟨δ, hδ⟩
  rcases exists_sqrt_nonsquare (by omega : 3 ≤ p) hδ with ⟨ω, hω2, hωp, hω0⟩
  have hsec_shift : ∀ x y : GaloisField p 2,
      secDiff (trinomial p a' b') x y =
        A₁.linear (trinomial p a b (A₂ 0 + (A₂.linear x + A₂.linear y)) -
          trinomial p a b (A₂ 0 + A₂.linear x) -
          trinomial p a b (A₂ 0 + A₂.linear y) +
          trinomial p a b (A₂ 0)) := by
    intro x y
    dsimp [secDiff]
    have hx : A₂ x = A₂ 0 + A₂.linear x := by
      simpa [vadd_eq_add, add_comm] using A₂.map_vadd (0 : GaloisField p 2) x
    have hy : A₂ y = A₂ 0 + A₂.linear y := by
      simpa [vadd_eq_add, add_comm] using A₂.map_vadd (0 : GaloisField p 2) y
    have hxy : A₂ (x + y) = A₂ 0 + (A₂.linear x + A₂.linear y) := by
      simpa [vadd_eq_add, add_comm, map_add] using A₂.map_vadd (0 : GaloisField p 2) (x + y)
    have hA1 : ∀ z₁ z₂ : GaloisField p 2, A₁ z₁ - A₁ z₂ = A₁.linear (z₁ - z₂) := by
      intro z₁ z₂
      have h := A₁.map_vadd z₂ (z₁ - z₂)
      simp only [vadd_eq_add, sub_add_cancel] at h
      linear_combination h
    have hA3 : A₃ (x + y) - A₃ x - A₃ y + A₃ 0 = 0 := by
      have h1 : A₃ x = A₃ 0 + A₃.linear x := by
        simpa [vadd_eq_add, add_comm] using A₃.map_vadd (0 : GaloisField p 2) x
      have h2 : A₃ y = A₃ 0 + A₃.linear y := by
        simpa [vadd_eq_add, add_comm] using A₃.map_vadd (0 : GaloisField p 2) y
      have h3 : A₃ (x + y) = A₃ 0 + (A₃.linear x + A₃.linear y) := by
        simpa [vadd_eq_add, add_comm, map_add] using A₃.map_vadd (0 : GaloisField p 2) (x + y)
      rw [h1, h2, h3]; ring
    rw [hFG (x + y), hFG x, hFG y, hFG 0, hxy, hx, hy]
    calc
      (A₁ (trinomial p a b (A₂ 0 + (A₂.linear x + A₂.linear y))) + A₃ (x + y)) -
      (A₁ (trinomial p a b (A₂ 0 + A₂.linear x)) + A₃ x) -
      (A₁ (trinomial p a b (A₂ 0 + A₂.linear y)) + A₃ y) +
      (A₁ (trinomial p a b (A₂ 0)) + A₃ 0)
        = (A₁ (trinomial p a b (A₂ 0 + (A₂.linear x + A₂.linear y))) -
           A₁ (trinomial p a b (A₂ 0 + A₂.linear x))) -
          (A₁ (trinomial p a b (A₂ 0 + A₂.linear y)) -
           A₁ (trinomial p a b (A₂ 0))) +
          (A₃ (x + y) - A₃ x - A₃ y + A₃ 0) := by ring
      _ = _ := by rw [hA1, hA1, hA3, add_zero, ← map_sub]; congr 1; ring
  have hF_in_1D : ∃ v₀ : GaloisField p 2, ∀ z : GaloisField p 2,
      ∃ t : ZMod p, trinomial p a b z - emb a * z = t • v₀ := by
    rcases sq_eq_one_iff.mp hb with rfl | rfl
    · refine ⟨1, fun z => ?_⟩
      rcases basis_exists (by omega) hωp hω0 z with ⟨s, t, rfl⟩
      by_cases hst : s = 0 ∧ t = 0
      · rcases hst with ⟨rfl, rfl⟩; exact ⟨0, by simp [trinomial_zero]⟩
      · refine ⟨((1 + 1) * (s ^ 3 + 3 * δ * s * t ^ 2) * (s ^ 2 - δ * t ^ 2)⁻¹), ?_⟩
        rw [trinomial_coord hδ hω2 hωp a 1 s t (by tauto)]
        simp [Algebra.smul_def, map_add, map_mul]
        ring
    · refine ⟨ω, fun z => ?_⟩
      rcases basis_exists (by omega) hωp hω0 z with ⟨s, t, rfl⟩
      by_cases hst : s = 0 ∧ t = 0
      · rcases hst with ⟨rfl, rfl⟩; exact ⟨0, by simp [trinomial_zero]⟩
      · refine ⟨((1 - (-1)) * (3 * s ^ 2 * t + δ * t ^ 3) * (s ^ 2 - δ * t ^ 2)⁻¹), ?_⟩
        rw [trinomial_coord hδ hω2 hωp a (-1) s t (by tauto)]
        simp [Algebra.smul_def, map_add, map_mul]
        ring
  rcases hF_in_1D with ⟨v₀, hv₀⟩
  have hG_in_1D : ∀ x y : GaloisField p 2,
      ∃ s : ZMod p, secDiff (trinomial p a' b') x y = s • A₁.linear v₀ := by
    intro x y
    rcases hv₀ (A₂ 0 + (A₂.linear x + A₂.linear y)) with ⟨t₁, ht₁⟩
    rcases hv₀ (A₂ 0 + A₂.linear x) with ⟨t₂, ht₂⟩
    rcases hv₀ (A₂ 0 + A₂.linear y) with ⟨t₃, ht₃⟩
    rcases hv₀ (A₂ 0) with ⟨t₄, ht₄⟩
    refine ⟨t₁ - t₂ - t₃ + t₄, ?_⟩
    rw [hsec_shift x y]
    have hlin_zero :
        emb a * (A₂ 0 + (A₂.linear x + A₂.linear y)) -
        emb a * (A₂ 0 + A₂.linear x) -
        emb a * (A₂ 0 + A₂.linear y) +
        emb a * A₂ 0 = 0 := by ring
    have hd :
        trinomial p a b (A₂ 0 + (A₂.linear x + A₂.linear y)) -
        trinomial p a b (A₂ 0 + A₂.linear x) -
        trinomial p a b (A₂ 0 + A₂.linear y) +
        trinomial p a b (A₂ 0) = (t₁ - t₂ - t₃ + t₄) • v₀ := by
      have : (t₁ - t₂ - t₃ + t₄) • v₀ = t₁ • v₀ - t₂ • v₀ - t₃ • v₀ + t₄ • v₀ := by
        simp [add_smul, sub_smul]
      rw [this, ← ht₁, ← ht₂, ← ht₃, ← ht₄]
      linear_combination hlin_zero
    rw [hd, map_smul]
  rcases hG_in_1D 1 ω with ⟨s₁, hs₁⟩
  rcases hG_in_1D 1 (-ω) with ⟨s₂, hs₂⟩
  have hdep : s₂ • secDiff (trinomial p a' b') 1 ω = s₁ • secDiff (trinomial p a' b') 1 (-ω) := by
    rw [hs₁, hs₂, smul_smul, smul_smul, mul_comm]
  -- Even simpler: compute (u₁, u₂) = L₀(v₁, v₂) where L₀(z) = z + b' z^p is injective!
  set L₀ : GaloisField p 2 →ₗ[ZMod p] GaloisField p 2 := frob_linear 1 b'
  have hL0_inj : Function.Injective L₀ := by
    intro x y hxy
    have hsub : L₀ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h1 : (x - y) + emb b' * (x - y) ^ p = 0 := by
      simpa [L₀, frob_linear] using hsub
    have h2 : (x - y) ^ p + emb b' * (x - y) = 0 := by
      have := congrArg (· ^ p) h1
      simpa [frob_add, mul_pow, frob_emb, frob_invol, zero_pow (Fact.out : p.Prime).ne_zero] using this
    have h3 : emb (1 - b' ^ 2) * (x - y) = 0 := by
      simp only [map_sub, map_one, map_pow]; linear_combination h1 - emb b' * h2
    have hne : emb (1 - b' ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod p) (GaloisField p 2)).injective).mpr
        (sub_ne_zero.mpr hb'.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hne)
  have hG_L0 : ∀ x y : GaloisField p 2,
      secDiff (trinomial p a' b') x y = L₀ (secDiff (trinomial p 0 0) x y) := by
    intro x y
    have hrel : ∀ z : GaloisField p 2, trinomial p a' b' z = L₀ (trinomial p 0 0 z) + emb a' * z := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp [trinomial_zero, L₀, frob_linear, zero_pow (Fact.out : p.Prime).ne_zero]
      · rw [trinomial_eq_rat a' b' hz, trinomial_eq_rat 0 0 hz]
        dsimp [L₀, frob_linear]
        simp only [map_zero, map_one, zero_mul, one_mul, add_zero]
        rw [mul_pow, inv_pow, frob_invol]
        have h1 : (z ^ 2) ^ p = (z ^ p) ^ 2 := by rw [← pow_mul, mul_comm 2 p, pow_mul]
        rw [h1]; ring
    dsimp [secDiff]
    rw [hrel (x + y), hrel x, hrel y, hrel 0]
    simp only [map_add, map_sub]
    ring
  rw [hG_L0 1 ω, hG_L0 1 (-ω), ← map_smul, ← map_smul] at hdep
  have hvdep := hL0_inj hdep
  have hv1 : secDiff (trinomial p 0 0) 1 ω =
      emb (4 * δ * (1 - δ)⁻¹) + emb (4 * (1 - δ)⁻¹) * ω := by
    dsimp [secDiff]
    have h1d : 1 - δ ≠ 0 := sub_ne_zero.mpr (nonsquare_ne_one hδ).symm
    have h1 : trinomial p 0 0 1 = 1 := by simp [trinomial]
    have hω : trinomial p 0 0 ω = -ω := by
      have := trinomial_coord hδ hω2 hωp 0 0 0 1 (Or.inr one_ne_zero)
      simp at this
      have hδ0 : δ ≠ 0 := nonsquare_ne_zero hδ
      have hre : (0 : ZMod p) = 0 := rfl
      simpa [hδ0] using this
    have h1ω : trinomial p 0 0 (1 + ω) =
        emb ((1 + 3 * δ) * (1 - δ)⁻¹) + emb ((3 + δ) * (1 - δ)⁻¹) * ω := by
      have := trinomial_coord hδ hω2 hωp 0 0 1 1 (Or.inl one_ne_zero)
      simp only [map_one, one_mul, add_zero, one_pow, mul_one] at this
      rw [this]; congr 2; ring
    rw [h1ω, h1, hω]
    have hre : (1 + 3 * δ) * (1 - δ)⁻¹ - 1 = 4 * δ * (1 - δ)⁻¹ := by field_simp [h1d]; ring
    have him : (3 + δ) * (1 - δ)⁻¹ + 1 = 4 * (1 - δ)⁻¹ := by field_simp [h1d]; ring
    have : trinomial p 0 0 0 = 0 := trinomial_zero 0 0
    rw [this, add_zero]
    rw [← hre, ← him]
    simp only [map_add, map_sub, map_one]
    ring
  have hv2 : secDiff (trinomial p 0 0) 1 (-ω) =
      emb (4 * δ * (1 - δ)⁻¹) - emb (4 * (1 - δ)⁻¹) * ω := by
    have := congrArg (· ^ p) hv1
    dsimp [secDiff] at this ⊢
    rw [frob_add, frob_sub, frob_sub, frob_add, mul_pow, frob_emb, frob_emb, hωp] at this
    -- even simpler: apply trinomial_coord directly!
    have h1d : 1 - δ ≠ 0 := sub_ne_zero.mpr (nonsquare_ne_one hδ).symm
    have h1 : trinomial p 0 0 1 = 1 := by simp [trinomial]
    have hω : trinomial p 0 0 (-ω) = ω := by
      have := trinomial_coord hδ hω2 hωp 0 0 0 (-1) (Or.inr (neg_ne_zero.mpr one_ne_zero))
      have hδ0 : δ ≠ 0 := nonsquare_ne_zero hδ
      simp only [map_zero, map_neg, map_one, zero_mul, zero_add, add_zero, neg_mul, one_mul,
        zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), zero_sub,
        even_two.neg_pow, one_pow, mul_one, inv_neg, mul_neg] at this
      have h0' : (3 * δ * 0 * δ⁻¹ : ZMod p) = 0 := by ring
      have h1' : -((1 - 0) * (-(3 * 0) + δ * (-1) ^ 3) * δ⁻¹) + -0 = (1 : ZMod p) := by
        field_simp [hδ0]; ring
      rw [this, h0', h1']
      simp
    have h1ω : trinomial p 0 0 (1 + -ω) =
        emb ((1 + 3 * δ) * (1 - δ)⁻¹) + emb (-(3 + δ) * (1 - δ)⁻¹) * ω := by
      have := trinomial_coord hδ hω2 hωp 0 0 1 (-1) (Or.inl one_ne_zero)
      simp only [map_one, map_neg, one_mul, neg_mul, add_zero, one_pow, mul_one,
        even_two.neg_pow] at this
      rw [this]
      congr 2; ring
    rw [h1ω, h1, hω, trinomial_zero, add_zero]
    have hre : (1 + 3 * δ) * (1 - δ)⁻¹ - 1 = 4 * δ * (1 - δ)⁻¹ := by field_simp [h1d]; ring
    have him : -(3 + δ) * (1 - δ)⁻¹ - 1 = -(4 * (1 - δ)⁻¹) := by field_simp [h1d]; ring
    have hreK : emb ((1 + 3 * δ) * (1 - δ)⁻¹) - 1 = emb (4 * δ * (1 - δ)⁻¹) := by
      rw [← hre]; simp [map_sub, map_one]
    have himK : emb (-(3 + δ) * (1 - δ)⁻¹) - 1 = -emb (4 * (1 - δ)⁻¹) := by
      rw [← map_neg, ← him]; simp [map_sub, map_one]
    linear_combination hreK + himK * ω
  rw [hv1, hv2] at hvdep
  have h1d : 1 - δ ≠ 0 := sub_ne_zero.mpr (nonsquare_ne_one hδ).symm
  have h4 : (4 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 4 (by omega) (by omega)
  have hδ0 : δ ≠ 0 := nonsquare_ne_zero hδ
  have hsmul_add : ∀ (s u v : ZMod p),
      s • (emb u + emb v * ω) = emb (s * u) + emb (s * v) * ω := by
    intro s u v
    simp only [Algebra.smul_def, mul_add, ← mul_assoc, ← map_mul]
  have hsmul_sub : ∀ (s u v : ZMod p),
      s • (emb u - emb v * ω) = emb (s * u) + emb (-(s * v)) * ω := by
    intro s u v
    rw [Algebra.smul_def]
    change emb s * (emb u - emb v * ω) = emb (s * u) + emb (-(s * v)) * ω
    simp only [map_mul, map_neg]
    ring
  rw [hsmul_add, hsmul_sub] at hvdep
  have hpair := (basis_eq_iff (by omega : 3 ≤ p) hωp hω0).mp hvdep
  have hc1 : s₂ * (4 * δ * (1 - δ)⁻¹) = s₁ * (4 * δ * (1 - δ)⁻¹) := hpair.1
  have hc2 : s₂ * (4 * (1 - δ)⁻¹) = -(s₁ * (4 * (1 - δ)⁻¹)) := hpair.2
  have hs12 : s₂ = s₁ :=
    mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h4 hδ0) (inv_ne_zero h1d)) hc1
  rw [hs12] at hc2
  have hs1_0 : s₁ = 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := nat_cast_ne_zero_of_lt 2 (by omega) (by omega)
    have : (2 : ZMod p) * (4 * (1 - δ)⁻¹) * s₁ = 0 := by linear_combination hc2
    exact (mul_eq_zero.mp this).resolve_left
      (mul_ne_zero h2 (mul_ne_zero h4 (inv_ne_zero h1d)))
  rw [hs1_0, zero_smul] at hs₁
  rw [hG_L0 1 ω] at hs₁
  have hv1_0 : secDiff (trinomial p 0 0) 1 ω = 0 := hL0_inj (by simpa using hs₁)
  rw [hv1] at hv1_0
  have hzeroK : (0 : GaloisField p 2) = emb 0 + emb 0 * ω := by simp
  rw [hzeroK] at hv1_0
  have hpair0 := (basis_eq_iff (by omega : 3 ≤ p) hωp hω0).mp hv1_0
  exact mul_ne_zero h4 (inv_ne_zero h1d) hpair0.2

end Helpers

end TimpProof

theorem OMA.solution : type_of% @OMA.S_timpanella_permutation_trinomial_ea_classes.main := by
  intro p _ hp
  have h5 : 5 ≤ p := by omega
  have h3 : 3 ≤ p := by omega
  have hadm1 : Admissible p (-3) 1 := TimpProof.admissible_special_one h5
  have hadm2 : Admissible p 3 (-1) := by
    have := (TimpProof.admissible_neg_iff h3 (-3) 1).mp hadm1
    simpa using this
  refine ⟨⟨hadm1, hadm2⟩, TimpProof.exists_admissible_non_special hp, ?_⟩
  intro a b a' b' hab hab'
  constructor
  · intro hea
    by_cases hs : Special p a b <;> by_cases hs' : Special p a' b'
    · exact ⟨fun _ => hs', fun _ => hs⟩
    · exfalso
      have hbsq : b ^ 2 = 1 := TimpProof.special_of_bsq_one hs
      have hb'sq : b' ^ 2 ≠ 1 := fun h => hs' (TimpProof.admissible_bsq_one_imp_special h5 hab' h)
      exact TimpProof.not_ea_special_non_special h5 hbsq hb'sq hea
    · exfalso
      have hb'sq : b' ^ 2 = 1 := TimpProof.special_of_bsq_one hs'
      have hbsq : b ^ 2 ≠ 1 := fun h => hs (TimpProof.admissible_bsq_one_imp_special h5 hab h)
      exact TimpProof.not_ea_special_non_special h5 hb'sq hbsq (TimpProof.ea_symm hea)
    · exact ⟨fun h => False.elim (hs h), fun h => False.elim (hs' h)⟩
  · intro hiff
    by_cases hs : Special p a b
    · have hs' : Special p a' b' := hiff.mp hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact TimpProof.ea_refl _
      · exact TimpProof.ea_special h3
      · exact TimpProof.ea_symm (TimpProof.ea_special h3)
      · exact TimpProof.ea_refl _
    · have hs' : ¬ Special p a' b' := fun h => hs (hiff.mpr h)
      have hbsq : b ^ 2 ≠ 1 := fun h => hs (TimpProof.admissible_bsq_one_imp_special h5 hab h)
      have hb'sq : b' ^ 2 ≠ 1 := fun h => hs' (TimpProof.admissible_bsq_one_imp_special h5 hab' h)
      exact TimpProof.ea_non_special hbsq hb'sq
