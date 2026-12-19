import OMAReductions.R_mo_491716_R1

/-!
# Repeated poles and centered digits for the Bell-period prime-support test

The signed packing lemma counts disjoint numerator and denominator multisets,
both allowing multiplicities. The degree-p endpoint uses cancellation of the
two monic leading terms as in @nixhound's merged H1.R1. For related signed
exponent bounds see Voloch, https://doi.org/10.5802/jtnb.445, and Brochero
Martínez and Reis, https://arxiv.org/abs/1509.07478.

The finite case p=17 is covered by Montgomery, Nahm and Wagstaff, "The
period of the Bell numbers modulo a prime". The aim here is a kernel-checkable
test. The nonconstant root has norm one, so subtracting a common value from
all p digit exponents preserves the power as a ratio of two short products.
The remaining estimate is a finite coefficient comparison for each cofactor.
-/

-- Credit: @William7743
open Finset Polynomial OMA.BellProjective OMA.S_mo_491716

namespace OMA.R_mo_491716_R1_H1_R2

/-- A digit-weighted exponent can be tested by comparing the two products
obtained by centering its exponents at any common value. -/
theorem centered_digit_product_dvd_iff {p : ℕ} [Fact p.Prime]
    (d : Fin p → ℕ) (m : ℕ) :
    (X^p-X-1 : (ZMod p)[X]) ∣ X^(∑ i, d i * p^i.val)-1 ↔
      (X^p-X-1 : (ZMod p)[X]) ∣
        (∏ i : Fin p, (X + C (i.val : ZMod p))^(d i-m)) -
        (∏ i : Fin p, (X + C (i.val : ZMod p))^(m-d i)) := by
  let A : (ZMod p)[X] := X^p-X-1
  let irr : Fact (Irreducible A) := ⟨artin_irreducible p⟩
  let K := AdjoinRoot A
  let θ : K := AdjoinRoot.root A
  let : CharP K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have root : aeval θ A = 0 := by
    change aeval (AdjoinRoot.root A) A = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have orbit : θ^p = θ+1 := by
    have h := root
    simp only [A, map_sub, map_pow, aeval_X, map_one] at h
    linear_combination h
  have θne : θ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero, zero_add] at orbit
    exact zero_ne_one orbit
  have geom : ∑ i : Fin p, p^i.val = Q p := by
    rw [Fin.sum_univ_eq_sum_range, Q_eq_geom]
  have norm : θ^(Q p) = 1 := orderOf_dvd_iff_pow_eq_one.mp (norm_order p orbit).1
  let e (f : Fin p → ℕ) := ∑ i, f i * p^i.val
  let P (f : Fin p → ℕ) : (ZMod p)[X] := ∏ i : Fin p, (X + C (i.val : ZMod p))^(f i)
  have evalP (f : Fin p → ℕ) : aeval θ (P f) = θ^(e f) := by
    simp only [P, map_prod, map_pow, map_add, aeval_X, map_natCast, e]
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm, pow_mul, frob_iter orbit]
  let pos (i : Fin p) := d i - m
  let neg (i : Fin p) := m - d i
  have balance : e d + e neg = m * Q p + e pos := by
    rw [← geom, Finset.mul_sum]
    simp only [e, ← Finset.sum_add_distrib, ← Nat.add_mul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    dsimp [pos, neg]
    omega
  have eval_balance : θ^(e d) * θ^(e neg) = θ^(e pos) := by
    rw [← pow_add, balance, pow_add, Nat.mul_comm m (Q p), pow_mul, norm, one_pow, one_mul]
  change A ∣ X^(e d)-1 ↔ A ∣ P pos - P neg
  rw [← irr.out.dvd_iff_aeval_eq_zero (q:=X^(e d)-1) root,
      ← irr.out.dvd_iff_aeval_eq_zero (q:=P pos-P neg) root]
  simp only [map_sub, map_pow, aeval_X, map_one, evalP, sub_eq_zero]
  constructor
  · intro h
    simpa only [h, one_mul] using eval_balance.symm
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero (e neg) θne)
    rw [eval_balance, h, one_mul]

private theorem monic_artin (p : ℕ) [Fact p.Prime] : (X^p-X-1 : (ZMod p)[X]).Monic := by
  have hp : p.Prime := Fact.out
  have h₁ : (X : (ZMod p)[X]).degree < (X^p : (ZMod p)[X]).degree := by
    rw [degree_X, degree_X_pow]
    exact_mod_cast hp.one_lt
  have h₂ : (1 : (ZMod p)[X]).degree < (X^p-X : (ZMod p)[X]).degree := by
    rw [degree_one, degree_sub_eq_left_of_degree_lt h₁, degree_X_pow]
    exact_mod_cast hp.pos
  exact ((monic_X.pow p).sub_of_left h₁).sub_of_left h₂



/-- Count normalized ratios with arbitrary pole multiplicities. The index s
records the number of distinct poles in a denominator of degree j. -/
def H1 : Prop :=
  ∀ p u : ℕ, p.Prime → 0 < u → (X^p-X-1 : (ZMod p)[X]) ∣ X^u-1 →
    ∀ j ≤ p, (∑ s : Fin (j+1), p.choose s.val *
      ((p-s.val).multichoose (p-j) * s.val.multichoose (j-s.val))) ≤ u

/-- The three prime cofactors of Q(17), including the Artin test at each one. -/
def H2 : Prop :=
  ∀ ℓ k u : ℕ, ℓ.Prime → Q 17 = ℓ^(k+1)*u →
    ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^u-1

/-- A finite certificate on the remaining cofactors. Digits are in base p;
the common center m cancels because the Artin root has norm one. Each raw
product has degree at most p(p-1), and both remainders have degree below p. -/
def H3 : Prop :=
  ∀ p ℓ k u : ℕ, p.Prime → 11 < p → p ≠ 17 → ¬(Q p).Prime → ℓ.Prime →
    p ∣ ℓ-1 → Q p = ℓ^(k+1)*u → ¬ℓ ∣ u → (p+p-1).choose p ≤ u →
    (∀ t v : ℕ, (p.digits (u*t+v)).sum < p → (p.digits v).sum < p →
      (p.digits (u*t+v)).sum = (p.digits v).sum) →
    (∀ j ≤ p, (∑ s : Fin (j+1), p.choose s.val *
      ((p-s.val).multichoose (p-j) * s.val.multichoose (j-s.val))) ≤ u) →
    ∃ (d : Fin p → ℕ) (m : ℕ), (∀ i, d i < p) ∧ m < p ∧
      u ∣ (∑ i, d i * p^i.val) ∧
      (∏ i : Fin p, (X+C (i.val : ZMod p))^(d i-m)) %ₘ (X^p-X-1) ≠
      (∏ i : Fin p, (X+C (i.val : ZMod p))^(m-d i)) %ₘ (X^p-X-1)

theorem main : H1 → H2 → H3 → OMA.R_mo_491716_R1.H1 := by
  intro packing check17 remaining p ℓ k u hp hlarge composite hℓ hcon hfactor hfree hchoose hdigit
  by_cases same : p = 17
  · subst p
    exact check17 ℓ k u hℓ hfactor
  have : Fact p.Prime := ⟨hp⟩
  have hu : 0 < u := by
    by_contra! hz
    have heq : u=0 := by omega
    rw [heq, mul_zero] at hfactor
    have := one_lt_Q p
    omega
  intro dv
  obtain ⟨d,m,_,_,⟨t,ht⟩,hne⟩ :=
    remaining p ℓ k u hp hlarge same composite hℓ hcon hfactor hfree hchoose hdigit
      (packing p u hp hu dv)
  apply hne
  apply modByMonic_eq_of_dvd_sub (monic_artin p)
  apply (centered_digit_product_dvd_iff d m).mp
  rw [ht,pow_mul]
  exact dv.trans (sub_one_dvd_pow_sub_one (X^u) t)


/-- A natural number below `p^n` has an `n`-digit base-`p` expansion,
indexed from the least significant digit. -/
theorem bounded_radix {p : ℕ} (n u : ℕ) (hp : 1 < p) (hu : u < p^n) :
    ∃ d : Fin n → ℕ, (∀ i, d i < p) ∧ (∑ i, d i * p^i.val) = u := by
  induction n generalizing u with
  | zero =>
    have hz : u = 0 := by simpa using hu
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hz]⟩
  | succ n ih =>
    have hp0 : 0 < p := by omega
    have hdiv : u / p < p^n := by
      apply (Nat.div_lt_iff_lt_mul hp0).2
      simpa only [pow_succ] using hu
    obtain ⟨d, hd, hsum⟩ := ih (u / p) hdiv
    refine ⟨Fin.cons (u % p) d, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.mod_lt u hp0
      · simpa using hd j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
        Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, hsum]
      simpa [Nat.mul_comm] using Nat.mod_add_div u p

/-- A nondividing cofactor always has a bounded certificate: use its own
digits and center zero. Other centers or multiples may shorten the products. -/
theorem certificate_of_target (h : OMA.R_mo_491716_R1.H1) : H3 := by
  intro p ℓ k u hp hlarge _ composite hℓ hcon hfactor hfree hchoose hdigit _
  have : Fact p.Prime := ⟨hp⟩
  have hQ : 0 < Q p := lt_trans Nat.zero_lt_one (one_lt_Q p)
  have hu : u ≤ Q p := Nat.le_of_dvd hQ (hfactor ▸ dvd_mul_left _ _)
  have hpow : u < p^p := by
    apply lt_of_le_of_lt hu
    unfold Q
    have := Nat.div_le_self (p^p-1) (p-1)
    have : 0 < p^p := pow_pos hp.pos _
    omega
  obtain ⟨d,hd,he⟩ := bounded_radix p u hp.one_lt hpow
  refine ⟨d,0,hd,hp.pos,by rw [he],?_⟩
  let A : (ZMod p)[X] := X^p-X-1
  let U : (ZMod p)[X] := ∏ i : Fin p, (X+C (i.val : ZMod p))^(d i-0)
  let V : (ZMod p)[X] := ∏ i : Fin p, (X+C (i.val : ZMod p))^(0-d i)
  intro same
  change U %ₘ A = V %ₘ A at same
  have diff := dvd_sub (dvd_modByMonic_sub V A) (dvd_modByMonic_sub U A)
  rw [same] at diff
  have dv : A ∣ U - V := by
    convert diff using 1
    ring
  have hn := (centered_digit_product_dvd_iff d 0).mpr dv
  rw [he] at hn
  exact h p ℓ k u hp hlarge composite hℓ hcon hfactor hfree hchoose hdigit hn


end OMA.R_mo_491716_R1_H1_R2
