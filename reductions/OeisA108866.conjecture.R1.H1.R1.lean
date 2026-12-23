import OMAReductions.R_OeisA108866_conjecture_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Intervals

/-! The prime-power branch of A108866, restricted to Wolstenholme primes.

For an odd prime p, p*R(pm)-R(m) has valuation at least two, with zero allowed.
The harmonic characterization of Wolstenholme primes is Theorem 1 of
Aebi and Cairns (https://ems.press/content/serial-article-files/45540).
The square residue is governed by the harmonic sum H_{p-1}. A valuation at
most one at the square or cube propagates a strict drop at every later power.
-/

namespace OMA.R_OeisA108866_conjecture_R1_H1_R1

open OeisA108866

-- Helper lemmas for the prime-scaling and harmonic congruences.

private theorem val_add {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : ((x + y) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · rw [add_zero]
    exact Or.inr hx
  by_cases h : x + y = 0
  · exact Or.inl h
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))

private theorem val_sum {p : ℕ} [Fact p.Prime] {v : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) (h : ∀ i ∈ s, ((f i) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) :
    ((∑ i ∈ s, f i) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact val_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem val_add_eq_lower {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : x ≠ 0) (hxy : padicValRat p x < v) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) :
    x + y ≠ 0 ∧ padicValRat p (x + y) = padicValRat p x := by
  rcases hy with rfl | hy
  · simpa using hx
  by_cases hy' : y = 0
  · simpa [hy'] using hx
  have hl : padicValRat p x < padicValRat p y := hxy.trans_le hy
  have hn : x + y ≠ 0 := by
    intro h
    have he : y = -x := eq_neg_of_add_eq_zero_right h
    simp [he] at hl
  exact ⟨hn, padicValRat.add_eq_of_lt hn hx hy' hl⟩

private theorem num_not_dvd_of_val_nonpos {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hq : q ≠ 0) (hval : padicValRat p q ≤ 0) : ¬ (p : ℤ) ∣ q.num := by
  intro hd
  have hnum : (p : ℤ) ^ 1 ∣ q.num := by simpa using hd
  rcases (padicValInt_dvd_iff (p := p) _ _).mp hnum with hz | hv
  · exact hq (Rat.num_eq_zero.mp hz)
  · have hcop := q.reduced
    have hdiv : p ∣ q.num.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hden := padicValNat.eq_zero_of_not_dvd (p := p)
      (fun h => hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd hdiv h))
    rw [padicValRat_def, hden] at hval
    omega

private theorem sum_two_pow_div (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 : ℚ) ^ (i + 1) / ((i + 1 : ℕ) : ℚ)) =
      ∑ i ∈ Finset.range n, (((n.choose (i + 1) + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hchoose (i : ℕ) : ((n.choose i : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ) =
        (((n + 1).choose (i + 1) : ℕ) : ℚ) / ((n + 1 : ℕ) : ℚ) := by
      have h := Nat.add_one_mul_choose_eq n i
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      exact_mod_cast (Nat.mul_comm (n.choose i) (n + 1)).trans h
    simp only [Nat.choose_self, Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ']
    have hbin :
        (∑ i ∈ Finset.range (n+1), ((((n+1).choose (i+1) : ℕ) : ℚ))) =
          (2 : ℚ) ^ (n+1) - 1 := by
      have hh : (∑ i ∈ Finset.range (n+2), (((n+1).choose i : ℕ) : ℚ)) =
          (2 : ℚ) ^ (n+1) := by exact_mod_cast Nat.sum_range_choose (n+1)
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one] at hh
      linarith
    have hsum :
        (∑ i ∈ Finset.range n, ((n.choose i : ℕ) : ℚ) / ((i : ℚ) + 1)) =
          ((2 : ℚ) ^ (n+1) - 2) / ((n : ℚ) + 1) := by
      have hbin' : (∑ i ∈ Finset.range n, (((n+1).choose (i+1) : ℕ) : ℚ)) =
          (2 : ℚ) ^ (n+1) - 2 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hbin
        linarith
      simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
      simp_rw [hchoose]
      rw [← Finset.sum_div, hbin']
    simp only [add_div, Finset.sum_add_distrib]
    rw [hsum]
    have hn' : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private theorem nat_val_zero {p k : ℕ} [_hp : Fact p.Prime] (hk : 0 < k) (hlt : k < p) :
    padicValRat p (k : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
    (fun h => (Nat.le_of_dvd hk h).not_gt hlt), Nat.cast_zero]

private theorem two_mul_val {p : ℕ} [Fact p.Prime] {v : ℤ} (hp : 2 < p) {x : ℚ}
    (h : ((2*x) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  by_cases hx : x = 0
  · exact Or.inl hx
  rcases h with h | h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left (by norm_num))
  · rw [padicValRat.mul (by norm_num) hx,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) by rfl, nat_val_zero (by decide) hp, zero_add] at h
    exact Or.inr h

private theorem sum_reflect (f : ℕ → ℚ) (p : ℕ) :
    2 * (∑ i ∈ Finset.range (p-1), f (i+1)) =
      ∑ i ∈ Finset.range (p-1), (f (i+1) + f (p-(i+1))) := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (j+1)) (p-1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  omega

private theorem binomial_val_two {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) :
    ((∑ i ∈ Finset.range (p-1), ((p.choose (i+1) : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  apply two_mul_val (show 2 < p by omega)
  rw [sum_reflect (fun k => ((p.choose k : ℕ) : ℚ) / (k : ℚ)) p]
  apply val_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  let k := i + 1
  have hk : 0 < k := by dsimp [k]; omega
  have hkp : k < p := by dsimp [k]; omega
  have hsub : 0 < p-k := by omega
  have hsublt : p-k < p := by omega
  change ((((p.choose k : ℕ) : ℚ) / (k : ℚ) +
    ((p.choose (p-k) : ℕ) : ℚ) / ((p-k : ℕ) : ℚ)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q})
  obtain ⟨a, ha⟩ := hp.out.dvd_choose_self (by omega : k ≠ 0) hkp
  rw [Nat.choose_symm hkp.le, ha, Nat.cast_mul]
  have hpair : (p : ℚ) * (a : ℚ) / (k : ℚ) +
      (p : ℚ) * (a : ℚ) / ((p-k : ℕ) : ℚ) =
      ((p : ℚ)^2 * (a : ℚ)) / ((k : ℚ) * ((p-k : ℕ) : ℚ)) := by
    have hc : ((p-k : ℕ) : ℚ) + (k : ℚ) = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hkp.le
    have hn₁ : (k : ℚ) ≠ 0 := by positivity
    have hn₂ : ((p-k : ℕ) : ℚ) ≠ 0 := by positivity
    apply (eq_div_iff (mul_ne_zero hn₁ hn₂)).2
    calc
      _ = ((p : ℚ) * (a : ℚ) / (k : ℚ) * (k : ℚ)) * ((p-k : ℕ) : ℚ) +
          ((p : ℚ) * (a : ℚ) / ((p-k : ℕ) : ℚ) * ((p-k : ℕ) : ℚ)) * (k : ℚ) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ hn₁, div_mul_cancel₀ _ hn₂]
        linear_combination (p : ℚ) * (a : ℚ) * hc
  rw [hpair]
  by_cases haze : a = 0
  · simp [haze]
  right
  rw [padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow, padicValRat.self hp.out.one_lt,
    padicValRat.mul (by positivity) (by positivity),
    nat_val_zero hk hkp, nat_val_zero hsub hsublt]
  have hnon := zero_le_padicValRat_of_nat (p := p) a
  omega

private theorem inverse_square_sum {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) :
    (∑ i ∈ Finset.range (p-1), (((i+1 : ℕ) : ZMod p)^2)⁻¹) = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsum : (∑ x : ZMod p, x^2) = 0 := by
    apply FiniteField.sum_pow_lt_card_sub_one
    rw [ZMod.card]
    omega
  have hs' : (∑ x : ZMod p, (x^2)⁻¹) = 0 := by
    simpa only [Equiv.inv_apply, inv_pow] using
      (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x^2)).trans hsum
  have hfull : (∑ i ∈ Finset.range p, ((i : ZMod p)^2)⁻¹) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e : Fin p ≃ ZMod p :=
      { toFun := fun i => (i.val : ZMod p)
        invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
        left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        right_inv := ZMod.natCast_zmod_val }
    exact (e.sum_comp (fun x : ZMod p => (x^2)⁻¹)).trans hs'
  have pp : p - 1 + 1 = p := by omega
  have hh := Finset.sum_range_succ' (fun i : ℕ => ((i : ZMod p)^2)⁻¹) (p-1)
  rw [pp, hfull] at hh
  simpa using hh.symm

private theorem harmonic_val_two {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) :
    ((∑ i ∈ Finset.range (p-1), (1 : ℚ) / ((i+1 : ℕ) : ℚ)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  classical
  apply two_mul_val (show 2 < p by omega)
  rw [sum_reflect (fun k => (1 : ℚ) / (k : ℚ)) p]
  let S := Finset.range (p-1)
  let w (i : ℕ) : ℚ := 1 / (((i+1 : ℕ) : ℚ) * ((p-(i+1) : ℕ) : ℚ))
  have hd (i : ℕ) (hi : i ∈ S) : ¬ p ∣ (i+1) * (p-(i+1)) := by
    have h := Finset.mem_range.mp hi
    intro hdiv
    rcases hp.out.dvd_mul.mp hdiv with h₁ | h₂
    · have := Nat.le_of_dvd (by omega) h₁
      omega
    · have := Nat.le_of_dvd (by omega) h₂
      omega
  let lifted (i : ℕ) : ℤ_[p] :=
    if hi : i ∈ S then
      ⟨(w i : ℚ_[p]), by
        unfold w
        simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast]
        rw [one_div, norm_inv, ← Nat.cast_mul,
          Padic.norm_natCast_eq_one_iff.mpr ((hp.out.coprime_iff_not_dvd).mpr (hd i hi)),
          inv_one]⟩
    else 0
  have hlift (i : ℕ) (hi : i ∈ S) : (lifted i : ℚ_[p]) = (w i : ℚ_[p]) := by
    simp [lifted, hi]
  have hprod (i : ℕ) (hi : i ∈ S) :
      lifted i * (((i+1) * (p-(i+1)) : ℕ) : ℤ_[p]) = 1 := by
    apply Subtype.ext
    change (lifted i : ℚ_[p]) * (((i+1) * (p-(i+1)) : ℕ) : ℚ_[p]) = 1
    rw [hlift i hi]
    unfold w
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Nat.cast_mul]
    have hn₁ : ((i+1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
    have hin := Finset.mem_range.mp hi
    have hn₂ : ((p-(i+1) : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (show p-(i+1) ≠ 0 by omega)
    rw [one_div, inv_mul_cancel₀ (mul_ne_zero hn₁ hn₂)]
  have hr (i : ℕ) (hi : i ∈ S) :
      PadicInt.toZMod (lifted i) = -((((i+1 : ℕ) : ZMod p)^2)⁻¹) := by
    have hin := Finset.mem_range.mp hi
    have hh := congrArg (PadicInt.toZMod (p := p)) (hprod i hi)
    rw [map_mul, map_one, map_natCast, Nat.cast_mul] at hh
    have hc : ((p-(i+1) : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
      have he : p-(i+1)+(i+1) = p := by omega
      have hh' : ((p-(i+1) : ℕ) : ZMod p) + ((i+1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, he, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hh'
    rw [hc, mul_neg, ← sq, mul_neg, neg_eq_iff_eq_neg] at hh
    have hn : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      exact (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (i+1) p).mp hz)).not_gt (by omega)
    have hh' := (eq_div_iff (pow_ne_zero 2 hn)).2 hh
    simpa only [neg_div, one_div] using hh'
  have hz : PadicInt.toZMod (∑ i ∈ S, lifted i) = 0 := by
    rw [map_sum]
    calc
      _ = ∑ i ∈ S, -((((i+1 : ℕ) : ZMod p)^2)⁻¹) := Finset.sum_congr rfl hr
      _ = 0 := by rw [Finset.sum_neg_distrib, inverse_square_sum hp3, neg_zero]
  have hm : (∑ i ∈ S, lifted i) ∈ Ideal.span {(p : ℤ_[p])} := by
    rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hz
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
  have hpair (i : ℕ) (hi : i ∈ S) :
      (1 : ℚ) / ((i+1 : ℕ) : ℚ) + 1 / ((p-(i+1) : ℕ) : ℚ) = (p : ℚ) * w i := by
    have hin := Finset.mem_range.mp hi
    have h₁ : ((i+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h₂ : ((p-(i+1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-(i+1) ≠ 0 by omega)
    have h := Nat.sub_add_cancel (show i+1 ≤ p by omega)
    have hcast : ((p-(i+1) : ℕ) : ℚ) + ((i+1 : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast h
    unfold w
    field_simp
    linarith
  let q : ℚ := ∑ i ∈ S, ((1 : ℚ) / ((i+1 : ℕ) : ℚ) + 1 / ((p-(i+1) : ℕ) : ℚ))
  change (q ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q})
  have he : (q : ℚ_[p]) = (p : ℚ_[p]) ^ 2 * (c : ℚ_[p]) := by
    have hq : q = (p : ℚ) * ∑ i ∈ S, w i := by
      unfold q
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hpair
    have hc' := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hc
    rw [hq, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum]
    simp only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_natCast] at hc'
    calc
      _ = (p : ℚ_[p]) * ∑ i ∈ S, (lifted i : ℚ_[p]) := by
        congr 1
        exact Finset.sum_congr rfl (fun i hi => (hlift i hi).symm)
      _ = _ := by rw [hc']; ring
  by_cases hq : q = 0
  · exact Or.inl hq
  right
  have hcne : (c : ℚ_[p]) ≠ 0 := by
    intro h
    rw [h, mul_zero, Rat.cast_eq_zero] at he
    exact hq he
  have hpn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [← Padic.valuation_ratCast, he, Padic.valuation_mul (pow_ne_zero _ hpn) hcne,
    Padic.valuation_pow, Padic.valuation_p]
  have hcn := PadicInt.valuation_coe_nonneg (x := c)
  omega

private theorem prime_congruence {p : ℕ} (hp3 : 3 < p) (hprime : p.Prime) :
    (ratExpression p).num ≡ 0 [ZMOD (p : ℤ)^2] := by
  let : Fact p.Prime := ⟨hprime⟩
  have hpair := val_add (harmonic_val_two hp3) (binomial_val_two hp3)
  have hv : ((ratExpression p) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
    have hcalc := Finset.sum_range_succ
      (fun i => (((p.choose (i + 1) + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ))) (p-1)
    have hpp : p - 1 + 1 = p := by omega
    rw [hpp, Nat.choose_self, Nat.cast_add, Nat.cast_one] at hcalc
    have hR : ratExpression p =
        (∑ i ∈ Finset.range (p-1), (1 : ℚ) / ((i+1 : ℕ) : ℚ)) +
          (∑ i ∈ Finset.range (p-1), ((p.choose (i+1) : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ)) := by
      rw [ratExpression, if_pos hprime.pos]
      simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
      rw [sum_two_pow_div, hcalc]
      simp only [Nat.cast_add, Nat.cast_one, add_div, Finset.sum_add_distrib]
      ring
    rwa [hR]
  apply (Int.modEq_zero_iff_dvd).2
  apply (padicValInt_dvd_iff (p := p) 2 _).2
  rcases hv with hv | hv
  · left
    simp [hv]
  right
  unfold padicValRat at hv
  omega

private theorem sum_filter_dvd_range (f : ℕ → ℚ) {P n : ℕ} (hP : 0 < P) :
    (∑ i ∈ (Finset.range n).filter (fun i => P ∣ i+1), f (i+1)) =
      ∑ j ∈ Finset.range (n/P), f (P*(j+1)) := by
  classical
  symm
  refine Finset.sum_bij (fun j _ => P*(j+1)-1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    have hm : P * (j+1) ≤ n := by
      calc
        _ ≤ P * (n/P) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := Nat.mul_div_le _ _
    have hp : 0 < P*(j+1) := by positivity
    simp only [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel (by omega : 1 ≤ P*(j+1))]
    exact ⟨by omega, dvd_mul_right _ _⟩
  · intro a ha d hd had
    have hpa : 0 < P*(a+1) := by positivity
    have hpd : 0 < P*(d+1) := by positivity
    have he : P*(a+1) = P*(d+1) := by omega
    exact Nat.succ.inj ((Nat.mul_left_cancel_iff hP).mp he)
  · intro i hi
    have ⟨hin, k, hk⟩ := Finset.mem_filter.mp hi
    have hinn := Finset.mem_range.mp hin
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    refine ⟨k-1, Finset.mem_range.mpr ?_, ?_⟩
    · have hm : k ≤ n/P :=
        (Nat.le_div_iff_mul_le hP).2 (by rw [mul_comm, ← hk]; omega)
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k), ← hk]
      omega
  · intro j _
    have hp : 0 < P*(j+1) := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ P*(j+1))]

private theorem choose_val_bound {p n i : ℕ} [hp : Fact p.Prime] (hi : i < n) :
    padicValNat p n ≤ padicValNat p (n.choose (i+1)) + padicValNat p (i+1) := by
  let m := n-1
  have hm : m+1 = n := by omega
  have hi' : i ≤ m := by omega
  have h := Nat.add_one_mul_choose_eq m i
  rw [hm] at h
  have h₁ : n.choose (i+1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h₂ : m.choose i ≠ 0 := (Nat.choose_pos hi').ne'
  have hh := congrArg (padicValNat p) h
  rw [padicValNat.mul (by omega) h₂, padicValNat.mul h₁ (by omega)] at hh
  omega

private theorem two_le_index_sub_val {p k : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) (hk : 2 ≤ k) :
    padicValNat p k + 2 ≤ k := by
  by_cases h : p < k
  · have hh := padicValNat_add_le_self h
    omega
  by_cases he : k = p
  · subst k
    rw [padicValNat_self]
    omega
  · have hh : ¬p ∣ k := fun hh => (Nat.le_of_dvd (by omega) hh).not_gt (by omega)
    rwa [padicValNat.eq_zero_of_not_dvd hh, zero_add]

/-- The linear binomial approximation modulo `p^2` remains valid after division
by the exponent, even when the exponent is divisible by `p`. -/
private theorem binomial_remainder_val_two {p n : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hn : 0 < n) (q : ℚ) (hq : 0 ≤ padicValRat p q) :
    (((((1 + (p : ℚ)*q)^n - 1) / (n : ℚ)) - (p : ℚ)*q) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  by_cases hq0 : q = 0
  · left
    simp [hq0]
  let x := (p : ℚ)*q
  have hpn : (p : ℚ) ≠ 0 := by positivity
  have hxn : x ≠ 0 := mul_ne_zero hpn hq0
  have hvalx : 1 ≤ padicValRat p x := by
    dsimp [x]
    rw [padicValRat.mul hpn hq0, padicValRat.self hp.out.one_lt]
    omega
  let m := n-1
  have hnm : m+1 = n := by omega
  have hsum : ((1+x)^n - 1) / (n : ℚ) - x =
      ∑ i ∈ Finset.range m, (x^(i+2) * ((n.choose (i+2) : ℕ) : ℚ) / (n : ℚ)) := by
    rw [add_comm 1 x, add_pow]
    simp only [one_pow, mul_one]
    have hpow := Finset.sum_range_succ'
      (fun i => x^i * ((n.choose i : ℕ) : ℚ)) n
    rw [hpow, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_sub_cancel_right]
    rw [← Finset.sum_div]
    have hsucc := Finset.sum_range_succ'
      (fun i => x^(i+1) * ((n.choose (i+1) : ℕ) : ℚ)) m
    rw [hnm] at hsucc
    rw [hsucc, pow_one, Nat.choose_one_right, add_div,
      mul_div_cancel_right₀ _ (by positivity : (n : ℚ) ≠ 0), add_sub_cancel_right]
  change ((((1+x)^n - 1) / (n : ℚ) - x) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q})
  rw [hsum]
  apply val_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hb := choose_val_bound (p := p) (n := n) (i := i+1) (by omega)
  change padicValNat p n ≤ padicValNat p (n.choose (i+2)) + padicValNat p (i+2) at hb
  have hk := two_le_index_sub_val hp2 (show 2 ≤ i+2 by omega)
  have hnchoose : (n.choose (i+2) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show i+2 ≤ n by omega)).ne'
  right
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hxn) hnchoose) (by positivity),
    padicValRat.mul (pow_ne_zero _ hxn) hnchoose, padicValRat.pow,
    padicValRat.of_nat, padicValRat.of_nat]
  have hl : ((i+2 : ℕ) : ℤ) ≤ (↑(i+2) : ℤ) * padicValRat p x := by
    simpa using mul_le_mul_of_nonneg_left hvalx (by positivity : 0 ≤ ((i+2 : ℕ) : ℤ))
  omega

private theorem val_mul {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ a ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ b ≤ padicValRat p q})) :
    ((x*y) ∈ {q : ℚ | q = 0 ∨ (a+b) ≤ padicValRat p q}) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero x)
  by_cases hz : x*y = 0
  · exact Or.inl hz
  exact Or.inr (by rw [padicValRat.mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]; omega)

private theorem nat_val_at_least_zero (p k : ℕ) : ((k : ℚ) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
  Or.inr (zero_le_padicValRat_of_nat k)

private theorem int_dvd_val {p : ℕ} [Fact p.Prime] {z : ℤ} (hz : (p : ℤ) ∣ z) :
    ((z : ℚ) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) := by
  have h := (padicValInt_dvd_iff (p := p) 1 z).mp (by simpa using hz)
  rcases h with rfl | h
  · simp
  right
  rw [padicValRat.of_int]
  exact_mod_cast h

private theorem inverse_nat_val {p k : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    (((k : ℚ)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
  right
  rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk, Nat.cast_zero, neg_zero]

private theorem sum_ranges (f : ℕ → ℚ) (p m : ℕ) :
    (∑ i ∈ Finset.range (p*m), f (i+1)) =
      ∑ j ∈ Finset.range m, ∑ b ∈ Finset.range p, f (p*j+(b+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1

private theorem multiply_shift_approx {p j b : ℕ} [hp : Fact p.Prime]
    (hb : 0 < b) (hbp : b < p) :
    ((((2 : ℚ)^(p*j+b) / ((p*j+b : ℕ) : ℚ)) -
      (2 : ℚ)^j * ((2 : ℚ)^b / (b : ℚ))) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) := by
  have hn₁ : (b : ℚ) ≠ 0 := by positivity
  have hn₂ : ((p*j+b : ℕ) : ℚ) ≠ 0 := by positivity
  have hbdiv : ¬ p ∣ b := fun h => (Nat.le_of_dvd hb h).not_gt hbp
  have hndiv : ¬ p ∣ p*j+b := fun h => hbdiv ((Nat.dvd_add_iff_right (dvd_mul_right p j)).2 h)
  let z : ℤ := (2 : ℤ)^(p*j+b) * (b : ℤ) - (2 : ℤ)^(j+b) * ((p*j+b : ℕ) : ℤ)
  have hz : (p : ℤ) ∣ z := by
    unfold z
    apply Int.ModEq.dvd
    have hpow : (2 : ℤ)^(p*j+b) ≡ 2^(j+b) [ZMOD p] := by
      rw [pow_add, pow_add, pow_mul]
      exact ((Int.ModEq.pow_prime_eq_self hp.out 2).pow j).mul (Int.ModEq.refl _)
    have hidx : ((p*j+b : ℕ) : ℤ) ≡ (b : ℤ) [ZMOD p] := by
      apply Int.ModEq.symm
      apply Int.modEq_of_dvd
      push_cast
      rw [add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact ((Int.ModEq.refl ((2 : ℤ)^(j+b))).mul hidx).trans
      (hpow.symm.mul (Int.ModEq.refl _))
  have he : ((2 : ℚ)^(p*j+b) / ((p*j+b : ℕ) : ℚ)) -
      (2 : ℚ)^j * ((2 : ℚ)^b / (b : ℚ)) =
      (z : ℚ) * ((b : ℚ)⁻¹ * ((p*j+b : ℕ) : ℚ)⁻¹) := by
    unfold z
    push_cast
    rw [pow_add (2 : ℚ) j b]
    field_simp
  rw [he]
  exact val_mul (int_dvd_val hz) (val_mul (inverse_nat_val hbdiv) (inverse_nat_val hndiv))

private theorem binomial_shift_approx {p j : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hj : 0 < j) (q : ℚ) (hq : 0 ≤ padicValRat p q)
    (hqp : (2 : ℚ)^p = 2 * (1 + (p : ℚ)*q)) :
    ((((2 : ℚ)^(p*j) - (2 : ℚ)^j) / (j : ℚ) - (2 : ℚ)^j * ((p : ℚ)*q)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  have he : ((2 : ℚ)^(p*j) - (2 : ℚ)^j) / (j : ℚ) - (2 : ℚ)^j * ((p : ℚ)*q) =
      (2 : ℚ)^j * ((((1 + (p : ℚ)*q)^j - 1) / (j : ℚ)) - (p : ℚ)*q) := by
    rw [pow_mul, hqp, mul_pow]
    ring
  rw [he]
  have ha := nat_val_at_least_zero p (2^j)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at ha
  exact val_mul ha (binomial_remainder_val_two hp2 hj q hq)

private theorem num_dvd_val_one {p : ℕ} [hp : Fact p.Prime] {q : ℚ}
    (hd : (p : ℤ) ∣ q.num) : (q ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) := by
  rcases (padicValInt_dvd_iff (p := p) 1 _).mp (by simpa using hd) with hn | hv
  · exact Or.inl (Rat.num_eq_zero.mp hn)
  have hd' : p ∣ q.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hden := padicValNat.eq_zero_of_not_dvd (p := p)
    (fun h => hp.out.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hd' h))
  right
  rw [padicValRat_def, hden, Nat.cast_zero, sub_zero]
  exact_mod_cast hv

private theorem base_val_one {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    ((ratExpression p) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) := by
  by_cases hp3 : 3 < p
  · have h := Int.modEq_zero_iff_dvd.mp (prime_congruence hp3 hp.out)
    exact num_dvd_val_one ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans h)
  have he : p = 3 := by omega
  subst p
  apply num_dvd_val_one
  norm_num [ratExpression, Finset.sum_range_succ]

private theorem prime_scale_recurrence_two {p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) (hm : 0 < m) :
    (((p : ℚ) * ratExpression (p*m) - ratExpression m) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  have hnd : ¬p ∣ (2 : ℕ) := fun h => (Nat.le_of_dvd (by decide) h).not_gt hp2
  have hcop : IsCoprime (2 : ℤ) (p : ℤ) := by
    change IsCoprime ((2 : ℕ) : ℤ) (p : ℤ)
    exact Nat.isCoprime_iff_coprime.mpr (hp.out.coprime_iff_not_dvd.mpr hnd).symm
  obtain ⟨t, ht⟩ := Int.prime_dvd_pow_sub_one hp.out hcop
  let q : ℚ := t
  have hq : 0 ≤ padicValRat p q := by dsimp [q]; rw [padicValRat.of_int]; positivity
  have ht' : (2 : ℚ)^(p-1) - 1 = (p : ℚ)*q := by
    dsimp [q]
    exact_mod_cast ht
  have hqp : (2 : ℚ)^p = 2 * (1 + (p : ℚ)*q) := by
    rw [← ht']
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ p by omega), pow_add]
    rw [pow_one]
    ring
  let f (k : ℕ) : ℚ := (2 : ℚ)^k / (k : ℚ)
  let s (j : ℕ) : ℚ :=
    ∑ b ∈ Finset.range (p-1), (f (p*j+(b+1)) - (2 : ℚ)^j * f (b+1))
  let u (j : ℕ) : ℚ :=
    ((2 : ℚ)^(p*(j+1)) - (2 : ℚ)^(j+1)) / ((j+1 : ℕ) : ℚ) -
      (2 : ℚ)^(j+1) * ((p : ℚ)*q)
  have hunit : (((p : ℚ)) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) :=
    Or.inr (by rw [padicValRat.self hp.out.one_lt])
  have hS (j : ℕ) : ((s j) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) := by
    apply val_sum
    intro b hb
    have hb' := Finset.mem_range.mp hb
    exact multiply_shift_approx (show 0 < b+1 by omega) (show b+1 < p by omega)
  have hU (j : ℕ) : ((u j) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) :=
    binomial_shift_approx hp2 (by omega) q hq hqp
  have htotal :
      (p : ℚ) * ratExpression (p*m) - ratExpression m =
        ∑ j ∈ Finset.range m, ((p : ℚ) * s j + u j +
          (p : ℚ) * ((2 : ℚ)^j * ratExpression p)) := by
    have hsplit (j : ℕ) :
        (∑ b ∈ Finset.range p, f (p*j+(b+1))) =
          (∑ b ∈ Finset.range (p-1), f (p*j+(b+1))) + f (p*(j+1)) := by
      have h := Finset.sum_range_succ (fun b => f (p*j+(b+1))) (p-1)
      rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h
      simpa only [Nat.mul_succ] using h
    have hf (j : ℕ) : (p : ℚ) * f (p*(j+1)) =
        (2 : ℚ)^(p*(j+1)) / ((j+1 : ℕ) : ℚ) := by
      have hpn : (p : ℚ) ≠ 0 := by positivity
      unfold f
      rw [Nat.cast_mul]
      field_simp
    have hoff : (p : ℚ) * (-2 / ((p*m : ℕ) : ℚ)) = -2 / (m : ℚ) := by
      have hpn : (p : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hBp : ratExpression p = (∑ i ∈ Finset.range (p-1), f (i+1)) + 2*q := by
      have h := Finset.sum_range_succ (fun i => f (i+1)) (p-1)
      rw [Nat.sub_add_cancel (show 1 ≤ p by omega)] at h
      unfold ratExpression
      rw [if_pos hp.out.pos]
      simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
      change -2 / (p : ℚ) + (∑ i ∈ Finset.range p, f (i+1)) = _
      rw [h]
      dsimp only [f]
      rw [hqp]
      have hpn : (p : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    conv_lhs =>
      unfold ratExpression
      rw [if_pos (Nat.mul_pos hp.out.pos hm), if_pos hm]
      simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
      change (p : ℚ) * (-2 / ((p*m : ℕ) : ℚ) +
        (∑ i ∈ Finset.range (p*m), f (i+1))) -
        (-2 / (m : ℚ) + ∑ i ∈ Finset.range m, f (i+1))
      rw [mul_add, hoff, add_sub_add_left_eq_sub, sum_ranges f p m,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsplit, mul_add, hf, hBp]
    unfold s u
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, pow_succ]
    dsimp only [f]
    ring
  rw [htotal]
  apply val_sum
  intro j _
  apply val_add (val_add (val_mul hunit (hS j)) (hU j))
  apply val_mul hunit
  have hpj := nat_val_at_least_zero p (2^j)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hpj
  exact val_mul hpj (base_val_one hp2)

private theorem ratExpression_pos {n : ℕ} (hn : 1 < n) : 0 < ratExpression n := by
  rw [ratExpression, if_pos (show 0 < n by omega)]
  have hterm : (-2 : ℚ) / (n : ℚ) + 2 > 0 := by
    have hnr : (1 : ℚ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℚ) < n := by positivity
    have h : (2 : ℚ) / (n : ℚ) < 2 := (div_lt_iff₀ hn0).2 (by linarith)
    rw [neg_div]
    linarith
  let f (i : ℕ) : ℚ := (2 : ℚ)^(i+1) / ((i : ℚ)+1)
  have h := Finset.sum_range_succ' f (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  change 0 < (-2 : ℚ) / (n : ℚ) + ∑ i ∈ Finset.range n, f i
  rw [h, show f 0 = 2 by norm_num [f]]
  have hsum : 0 ≤ ∑ i ∈ Finset.range (n-1), f (i+1) :=
    Finset.sum_nonneg (fun i _ => by unfold f; positivity)
  linarith

private theorem choose_pred_mod {p k : ℕ} [hp : Fact p.Prime] (hk : k < p) :
    (↑((p-1).choose k) : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [Nat.cast_mul] at h
    have hsub : (((p-1-k : ℕ)) : ZMod p) = -((k+1 : ℕ) : ZMod p) := by
      have hc : p-1-k+(k+1) = p := by omega
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hc, ZMod.natCast_self]
    rw [hsub, ih (by omega), mul_neg] at h
    have hn : ((k+1 : ℕ) : ZMod p) ≠ 0 := fun h =>
      (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (k+1) p).mp h)).not_gt (by omega)
    apply mul_right_cancel₀ hn
    rw [pow_succ]
    linear_combination h

private theorem multiply_sub_one_digits {p j : ℕ} (hp : 0 < p) (hj : 0 < j) :
    (p*j-1)%p = p-1 ∧ (p*j-1)/p = j-1 := by
  have h : p*j-1 = (p-1)+p*(j-1) := by
    have hm : j-1+1 = j := by omega
    nth_rewrite 1 [← hm]
    rw [Nat.mul_succ]
    omega
  rw [h, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp,
    Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  simp

private theorem choose_square_pred_mod {p j : ℕ} [hp : Fact p.Prime]
    (hj : 0 < j) (hjp : j < p) :
    (↑((p^2-1).choose (p*j-1)) : ZMod p) = (-1)^(j-1) := by
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := p^2-1) (k := p*j-1)
  rw [pow_two] at hh ⊢
  have d₁ := multiply_sub_one_digits hp.out.pos hp.out.pos
  have d₂ := multiply_sub_one_digits hp.out.pos hj
  rw [d₁.1, d₁.2, d₂.1, d₂.2, Nat.choose_self, Nat.cast_one, one_mul] at hh
  have he := (ZMod.intCast_eq_intCast_iff _ _ _).2 hh
  push_cast at he
  exact he.trans (choose_pred_mod (by omega))

private theorem square_sum_reflect (f : ℕ → ℚ) (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n-1), f (i+1)) =
      ∑ i ∈ Finset.range (n-1), (f (i+1) + f (n-(i+1))) := by
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  rw [← Finset.sum_range_reflect (fun j => f (j+1)) (n-1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  omega

private theorem exact_identity {n : ℕ} (hn : 0 < n) :
    ratExpression n =
      ∑ i ∈ Finset.range (n-1), (((n.choose (i+1) + 1 : ℕ) : ℚ) / ((i+1 : ℕ) : ℚ)) := by
  have hcalc := Finset.sum_range_succ
    (fun i => (((n.choose (i + 1) + 1 : ℕ) : ℚ) / ((i + 1 : ℕ) : ℚ))) (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.choose_self] at hcalc
  rw [ratExpression, if_pos hn]
  simp only [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
  rw [sum_two_pow_div, hcalc]
  norm_num
  ring

private theorem pair_value {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    (((n.choose k + 1 : ℕ) : ℚ) / (k : ℚ)) +
        (((n.choose (n-k) + 1 : ℕ) : ℚ) / ((n-k : ℕ) : ℚ)) =
      (n : ℚ) * ((n.choose k+1 : ℕ) : ℚ) / ((k : ℚ) * ((n-k : ℕ) : ℚ)) := by
  rw [Nat.choose_symm hkn.le]
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have hn' : ((n-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n-k ≠ 0 by omega)
  have hadd : ((n-k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by exact_mod_cast Nat.sub_add_cancel hkn.le
  apply (eq_div_iff (mul_ne_zero hk' hn')).2
  calc
    _ = (((n.choose k + 1 : ℕ) : ℚ) / (k : ℚ) * (k : ℚ)) * ((n-k : ℕ) : ℚ) +
        (((n.choose k + 1 : ℕ) : ℚ) / ((n-k : ℕ) : ℚ) * ((n-k : ℕ) : ℚ)) * (k : ℚ) := by ring
    _ = _ := by
      rw [div_mul_cancel₀ _ hk', div_mul_cancel₀ _ hn']
      linear_combination ((n.choose k + 1 : ℕ) : ℚ) * hadd

private theorem exact_square_pairing {p : ℕ} (hp : 0 < p) :
    2 * ratExpression (p^2) =
      ∑ i ∈ Finset.range (p^2-1),
        ((p : ℚ)^2 * (((p^2).choose (i+1)+1 : ℕ) : ℚ)) /
          (((i+1 : ℕ) : ℚ) * ((p^2-(i+1) : ℕ) : ℚ)) := by
  rw [exact_identity (by positivity),
    square_sum_reflect (fun k => ((((p^2).choose k + 1 : ℕ) : ℚ) / (k : ℚ))) (p^2)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [pair_value (by omega) (by omega), Nat.cast_pow]

private theorem inverse_nat_pow_val {p k j : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    ((((k : ℚ)^j)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
  right
  rw [padicValRat.inv, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hk,
    Nat.cast_zero, mul_zero, neg_zero]

private theorem prime_val_one {p : ℕ} [hp : Fact p.Prime] : ((p : ℚ) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) :=
  Or.inr (by rw [padicValRat.self hp.out.one_lt])

private theorem divide_two_val {p : ℕ} [hp : Fact p.Prime] {q : ℚ} {v : ℤ}
    (hp2 : 2 < p) (h : ((2*q) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : (q ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  have hd : ¬p ∣ (2 : ℕ) := fun h => (Nat.le_of_dvd (by decide) h).not_gt hp2
  have hv := val_mul h (inverse_nat_val hd)
  change (((2*q)*((2 : ℚ)⁻¹)) ∈ {q : ℚ | q = 0 ∨ (v+0) ≤ padicValRat p q}) at hv
  have he : (2*q)*((2 : ℚ)⁻¹) = q := by ring
  simpa [he] using hv

private theorem square_pairing_cut {p : ℕ} [hp : Fact p.Prime] :
    ((2 * ratExpression (p^2) -
      ∑ j ∈ Finset.range (p-1),
        ((((p^2).choose (p*(j+1))+1 : ℕ) : ℚ)) /
          (((j+1 : ℕ) : ℚ) * ((p-(j+1) : ℕ) : ℚ))) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  let f (k : ℕ) : ℚ := ((p : ℚ)^2 * (((p^2).choose k+1 : ℕ) : ℚ)) /
    ((k : ℚ) * ((p^2-k : ℕ) : ℚ))
  let S := Finset.range (p^2-1)
  rw [exact_square_pairing hp.out.pos]
  change (((∑ i ∈ S, f (i+1)) - _) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q})
  have hs := Finset.sum_filter_add_sum_filter_not S (fun i => p ∣ i+1) (fun i => f (i+1))
  rw [show S = Finset.range (p^2-1) by rfl, sum_filter_dvd_range f hp.out.pos] at hs
  have hd : (p^2-1)/p = p-1 := by
    simpa only [pow_two] using (multiply_sub_one_digits hp.out.pos hp.out.pos).2
  rw [hd] at hs
  rw [← hs]
  have he (j : ℕ) (hj : j ∈ Finset.range (p-1)) :
      f (p*(j+1)) = ((((p^2).choose (p*(j+1))+1 : ℕ) : ℚ)) /
        (((j+1 : ℕ) : ℚ) * ((p-(j+1) : ℕ) : ℚ)) := by
    have hj' := Finset.mem_range.mp hj
    have hpz : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hjz : ((j+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show j+1 ≠ 0 by omega)
    have hdiff : p^2-p*(j+1) = p*(p-(j+1)) := by rw [pow_two, Nat.mul_sub_left_distrib]
    have hkz : ((p-(j+1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-(j+1) ≠ 0 by omega)
    unfold f
    rw [hdiff]
    push_cast
    field_simp
  have herr : ((∑ i ∈ (Finset.range (p^2-1)).filter (fun i => ¬p ∣ i+1),
      f (i+1)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
    apply val_sum
    intro i hi
    have ⟨hi₁, hi₂⟩ := Finset.mem_filter.mp hi
    have hk := Finset.mem_range.mp hi₁
    let k := i+1
    have hkn : k ≤ p^2 := by dsimp [k]; omega
    have hsub : ¬p ∣ p^2-k := by
      intro hh
      have hdd := Nat.dvd_sub (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) hh
      rw [show p^2-(p^2-k) = k by omega] at hdd
      exact hi₂ hdd
    have hpv := val_mul (prime_val_one (p := p)) (prime_val_one (p := p))
    change (((p : ℚ)*(p : ℚ)) ∈ {q : ℚ | q = 0 ∨ (1+1) ≤ padicValRat p q}) at hpv
    have hmul := val_mul hpv (nat_val_at_least_zero p ((p^2).choose k+1))
    have hinv := val_mul (inverse_nat_val hi₂) (inverse_nat_val hsub)
    have hres := val_mul hmul hinv
    change ((f k) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q})
    unfold f
    rw [div_eq_mul_inv, mul_inv, pow_two]
    exact hres
  rw [Finset.sum_congr rfl he, add_sub_cancel_left]
  exact herr

private theorem pair_coeff_mod {p j : ℕ} [hp : Fact p.Prime] (hj : 0 < j) (hjp : j < p) :
    ((
      ((((p^2).choose (p*j) : ℕ) : ℚ)) / ((j : ℚ) * ((p-j : ℕ) : ℚ)) -
        (p : ℚ) * (-1 : ℚ)^j / ((j : ℚ)^3)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  let d := (p^2-1).choose (p*j-1)
  have hn₁ : (j : ℚ) ≠ 0 := by positivity
  have hn₂ : ((p-j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-j ≠ 0 by omega)
  have hjp' : 0 < p*j := Nat.mul_pos hp.out.pos hj
  have hp' : 0 < p^2 := pow_pos hp.out.pos 2
  have hN := Nat.add_one_mul_choose_eq (p^2-1) (p*j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p^2), Nat.sub_add_cancel (by omega : 1 ≤ p*j)] at hN
  change p^2*d = (p^2).choose (p*j) * (p*j) at hN
  have hN' : p*d = (p^2).choose (p*j) * j := by
    apply (Nat.mul_left_cancel_iff hp.out.pos).mp
    linear_combination hN
  have hchoose : (((p^2).choose (p*j) : ℕ) : ℚ) = (p : ℚ)*(d : ℚ)/(j : ℚ) :=
    (eq_div_iff hn₁).2 (by exact_mod_cast hN'.symm)
  let z : ℤ := (d : ℤ)*(j : ℤ) - ((p-j : ℕ) : ℤ)*(-1 : ℤ)^j
  have hz : (p : ℤ) ∣ z := by
    have hc : ((z : ℤ) : ZMod p) = 0 := by
      unfold z
      push_cast
      have hc : ((p-j : ℕ) : ZMod p) = -(j : ZMod p) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_add, Nat.sub_add_cancel hjp.le, ZMod.natCast_self]
      have hd := choose_square_pred_mod hj hjp
      change (d : ZMod p) = (-1)^(j-1) at hd
      rw [hc, hd]
      have hpw : (-1 : ZMod p)^j = (-1 : ZMod p)^(j-1) * (-1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ j by omega), pow_succ]
      rw [hpw]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hc
  have he :
      (p : ℚ)*(d : ℚ)/(j : ℚ) / ((j : ℚ) * ((p-j : ℕ) : ℚ)) -
        (p : ℚ) * (-1 : ℚ)^j / ((j : ℚ)^3) =
      (p : ℚ) * (z : ℚ) * ((((j : ℚ)^3)⁻¹) * (((p-j : ℕ) : ℚ)⁻¹)) := by
    unfold z
    push_cast
    field_simp
  rw [hchoose, he]
  have hnj : ¬p ∣ j := fun hh => (Nat.le_of_dvd hj hh).not_gt hjp
  have hnk : ¬p ∣ p-j := fun hh => (Nat.le_of_dvd (by omega) hh).not_gt (by omega)
  exact val_mul (val_mul prime_val_one (int_dvd_val hz))
    (val_mul (inverse_nat_pow_val hnj) (inverse_nat_val hnk))

private theorem exact_harmonic_pairing {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ Finset.range (p-1), 1 / (((i+1 : ℕ) : ℚ) * ((p-(i+1) : ℕ) : ℚ))) =
      (2 / (p : ℚ)) * (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) := by
  have hpn : (p : ℚ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpn, Finset.sum_mul,
    square_sum_reflect (fun k => (1 : ℚ) / (k : ℚ)) p]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hz₁ : ((i+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show i+1 ≠ 0 by omega)
  have hz₂ : ((p-(i+1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-(i+1) ≠ 0 by omega)
  have hh : ((p-(i+1) : ℕ) : ℚ) + ((i+1 : ℕ) : ℚ) = (p : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (show i+1 ≤ p by omega)
  field_simp
  linarith

private theorem square_moment_alternating {p : ℕ} [hp : Fact p.Prime] :
    ((
      2*ratExpression (p^2) -
        (2/(p : ℚ)) * (∑ j ∈ Finset.range (p-1), 1 / ((j+1 : ℕ) : ℚ)) -
        (p : ℚ) * (∑ j ∈ Finset.range (p-1), (-1 : ℚ)^(j+1) / (((j+1 : ℕ) : ℚ)^3))) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  have hr := square_pairing_cut (p := p)
  simp only [Nat.cast_add, Nat.cast_one, add_div, Finset.sum_add_distrib] at hr
  have hh := exact_harmonic_pairing hp.out.pos
  simp only [Nat.cast_add, Nat.cast_one] at hh
  rw [hh] at hr
  have hb := val_sum (p := p) (v := 2) (Finset.range (p-1))
    (fun i => (((p^2).choose (p*(i+1)) : ℕ) : ℚ) /
        (((i+1 : ℕ) : ℚ) * ((p-(i+1) : ℕ) : ℚ)) -
        (p : ℚ)*(-1 : ℚ)^(i+1)/(((i+1 : ℕ) : ℚ)^3))
    (fun i hi => pair_coeff_mod (show 0 < i+1 by omega)
      (show i+1 < p by have := Finset.mem_range.mp hi; omega))
  simp only [Finset.sum_sub_distrib, Nat.cast_add, Nat.cast_one, mul_div_assoc, ← Finset.mul_sum] at hb
  simp only [Nat.cast_add, Nat.cast_one]
  convert val_add hr hb using 1
  ring

private theorem full_cube_val_one {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    ((∑ i ∈ Finset.range (p-1), 1 / (((i+1 : ℕ) : ℚ)^3)) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) := by
  apply divide_two_val hp2
  rw [square_sum_reflect (fun i => 1 / ((i : ℚ)^3)) p]
  apply val_sum
  intro i hi
  have hic := Finset.mem_range.mp hi
  let j := i+1
  let k := p-j
  have hj : 0 < j := by dsimp [j]; omega
  have hjp : j < p := by dsimp [j]; omega
  have hk : 0 < k := by dsimp [k]; omega
  have hkp : k < p := by dsimp [k]; omega
  have hdj : ¬p ∣ j := fun hh => (Nat.le_of_dvd hj hh).not_gt hjp
  have hdk : ¬p ∣ k := fun hh => (Nat.le_of_dvd hk hh).not_gt hkp
  change (((1 : ℚ)/(j : ℚ)^3 + 1/(k : ℚ)^3) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q})
  have hzj : (j : ℚ) ≠ 0 := by positivity
  have hzk : (k : ℚ) ≠ 0 := by positivity
  let z : ℤ := (j : ℤ)^3 + (k : ℤ)^3
  have hz : (p : ℤ) ∣ z := by
    have hsum : j+k = p := Nat.add_sub_of_le hjp.le
    have hsum' : (j : ℤ)+(k : ℤ) = (p : ℤ) := by exact_mod_cast hsum
    use (j : ℤ)^2 - (j : ℤ)*(k : ℤ) + (k : ℤ)^2
    unfold z
    rw [← hsum']
    ring
  have he : (1 : ℚ)/(j : ℚ)^3 + 1/(k : ℚ)^3 =
      (z : ℚ) * (((j : ℚ)^3)⁻¹ * ((k : ℚ)^3)⁻¹) := by
    unfold z
    push_cast
    field_simp
    exact add_comm _ _
  rw [he]
  exact val_mul (int_dvd_val hz) (val_mul (inverse_nat_pow_val hdj) (inverse_nat_pow_val hdk))

private theorem sum_range_parity (f : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) =
      ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem alternating_eq_half {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    (∑ i ∈ Finset.range (p-1), (-1 : ℚ)^(i+1) / (((i+1 : ℕ) : ℚ)^3)) =
      (1/4 : ℚ) * (∑ i ∈ Finset.range ((p-1)/2), 1 / (((i+1 : ℕ) : ℚ)^3)) -
      (∑ i ∈ Finset.range (p-1), 1 / (((i+1 : ℕ) : ℚ)^3)) := by
  obtain ⟨n, hn⟩ := hp.out.odd_of_ne_two (by omega)
  have hn' : p-1 = 2*n := by omega
  rw [hn', Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ)),
    sum_range_parity (fun i => (-1 : ℚ)^(i+1) / (((i+1 : ℕ) : ℚ)^3)) n,
    sum_range_parity (fun i => 1 / (((i+1 : ℕ) : ℚ)^3)) n,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : 2*i+1+1 = 2*(i+1) := by omega
  rw [he, pow_succ, pow_mul, pow_mul]
  norm_num
  have hz : ((i : ℚ)+1) ≠ 0 := by positivity
  have hk : (2*(i : ℚ)+1) ≠ 0 := by positivity
  field_simp
  ring

private theorem square_moment_half_cubes {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p) :
    ((
      ratExpression (p^2) -
        (1/(p : ℚ)) * (∑ j ∈ Finset.range (p-1), 1 / ((j+1 : ℕ) : ℚ)) -
        ((p : ℚ)/8) * (∑ j ∈ Finset.range ((p-1)/2), 1 / (((j+1 : ℕ) : ℚ)^3))) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  apply divide_two_val hp2
  have h := square_moment_alternating (p := p)
  rw [alternating_eq_half hp2] at h
  have hneg := full_cube_val_one hp2
  rcases hneg with hzero | hv
  · rw [hzero] at h
    convert h using 1
    ring
  · have hneg' : ((-(∑ i ∈ Finset.range (p-1), 1 / (((i+1 : ℕ) : ℚ)^3))) ∈ {q : ℚ | q = 0 ∨ 1 ≤ padicValRat p q}) :=
      Or.inr (by simpa only [padicValRat.neg] using hv)
    have hh := val_mul (prime_val_one (p := p)) hneg'
    convert val_add h hh using 1
    ring

private theorem val_neg {p : ℕ} {j : ℤ} {x : ℚ} (h : (x ∈ {q : ℚ | q = 0 ∨ j ≤ padicValRat p q})) :
    ((-x) ∈ {q : ℚ | q = 0 ∨ j ≤ padicValRat p q}) := by
  rcases h with rfl | h
  · exact Or.inl (neg_zero)
  right
  simpa only [padicValRat.neg] using h

private theorem coefficient_val {p : ℕ} [hp : Fact p.Prime] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hap : a < p) (hbp : b < p) :
    padicValRat p ((a : ℚ) / ((b : ℚ) * (p : ℚ))) = -1 := by
  have han : ¬ p ∣ a := fun h => (Nat.le_of_dvd ha h).not_gt hap
  have hbn : ¬ p ∣ b := fun h => (Nat.le_of_dvd hb h).not_gt hbp
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [padicValRat.div (by positivity) (mul_ne_zero (by positivity) hpn),
    padicValRat.mul (by positivity) hpn,
    padicValRat.self hp.out.one_lt, padicValRat.of_nat, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd han, padicValNat.eq_zero_of_not_dvd hbn]
  rfl

private theorem square_valuation_risk_iff_harmonic {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p)
    (hH : ((
      (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) -
        ((p : ℚ)^2/6) * (∑ i ∈ Finset.range ((p-1)/2), 1 / (((i+1 : ℕ) : ℚ)^3))) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q})) :
    (2 ≤ padicValRat p (ratExpression (p^2))) ↔
      3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) := by
  let H : ℚ := ∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)
  let A : ℚ := ∑ i ∈ Finset.range ((p-1)/2), 1 / (((i+1 : ℕ) : ℚ)^3)
  change ((H - (p : ℚ)^2/6*A) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) at hH
  change (2 ≤ padicValRat p (ratExpression (p^2))) ↔ 3 ≤ padicValRat p H
  have hSquare := square_moment_half_cubes (p := p) (by omega)
  change ((ratExpression (p^2) - 1/(p : ℚ)*H - ((p : ℚ)/8)*A) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) at hSquare
  have hcase : ((ratExpression (p^2) - (7/(4*(p : ℚ)))*H) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
    have hv : padicValRat p (3/(4*(p : ℚ))) = -1 :=
      coefficient_val (a := 3) (b := 4) (by decide : 0 < (3 : ℕ)) (by decide : 0 < (4 : ℕ))
        (by omega) (by omega)
    have hh := val_mul (Or.inr hv.ge : ((3/(4*(p : ℚ))) ∈ {q : ℚ | q = 0 ∨ (-1) ≤ padicValRat p q})) (val_neg hH)
    convert val_add hSquare hh using 1
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    field_simp
    ring
  let B := (7/(4*(p : ℚ)))*H
  change ((ratExpression (p^2) - B) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) at hcase
  have hcoef : padicValRat p (7/(4*(p : ℚ))) = -1 :=
    coefficient_val (a := 7) (b := 4) (by decide : 0 < (7 : ℕ)) (by decide : 0 < (4 : ℕ))
      hp7 (by omega)
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hb_ne : (7 / (4 * (p : ℚ))) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hpn)
  have hH_ne : H ≠ 0 := by
    apply ne_of_gt
    apply Finset.sum_pos
    · intro i _
      positivity
    · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hR_ne : ratExpression (p^2) ≠ 0 :=
    (ratExpression_pos (one_lt_pow₀ hp.out.one_lt (by decide))).ne'
  have hB_ne : B ≠ 0 := mul_ne_zero hb_ne hH_ne
  have hB_val : padicValRat p B = padicValRat p H - 1 := by
    dsimp [B]
    rw [padicValRat.mul hb_ne hH_ne, hcoef]
    omega
  constructor
  · intro hR
    by_contra! hhh
    have hB_low : padicValRat p B < 2 := by omega
    have hh := (val_add_eq_lower hB_ne hB_low hcase).2
    rw [add_sub_cancel] at hh
    omega
  · intro hHi
    have hh := val_add (Or.inr (show 2 ≤ padicValRat p B by omega)) hcase
    rw [add_sub_cancel] at hh
    exact hh.resolve_left hR_ne

open Finset

private theorem vSub {p : ℕ} [Fact p.Prime] {v : ℤ} {x y : ℚ}
    (hx : (x ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) (hy : (y ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q})) : ((x-y) ∈ {q : ℚ | q = 0 ∨ v ≤ padicValRat p q}) := by
  simpa only [sub_eq_add_neg] using val_add hx (val_neg hy)

private theorem vInv {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (hkp : k < p) :
    padicValRat p (k : ℚ)⁻¹ = 0 := by
  rw [padicValRat.inv, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (fun h => (Nat.le_of_dvd hk h).not_gt hkp)]
  simp

private theorem vP {p n : ℕ} [Fact p.Prime] : (((p : ℚ)^n) ∈ {q : ℚ | q = 0 ∨ (n : ℤ) ≤ padicValRat p q}) := by
  right
  rw [padicValRat.pow, padicValRat.of_nat, padicValNat_self, Nat.cast_one, mul_one]

private theorem firstError {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (hkp : k < p) :
    ((1/(k : ℚ) + 1/((p-k : ℕ) : ℚ) +
      (p : ℚ)/(k : ℚ)^2 + (p : ℚ)^2/(k : ℚ)^3) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) := by
  have h1 : (k : ℚ) ≠ 0 := by positivity
  have h2 : ((p-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-k ≠ 0 by omega)
  have he : 1/(k : ℚ) + 1/((p-k : ℕ) : ℚ) +
      (p : ℚ)/(k : ℚ)^2 + (p : ℚ)^2/(k : ℚ)^3 =
      (p : ℚ)^3 * ((k : ℚ)⁻¹ ^ 3 * (((p-k : ℕ) : ℚ)⁻¹)) := by
    rw [Nat.cast_sub hkp.le] at h2 ⊢
    field_simp
    ring
  rw [he]
  have ha : (((k : ℚ)⁻¹ ^ 3) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
    Or.inr (by rw [padicValRat.pow, vInv hk hkp, mul_zero])
  have hb : ((((p-k : ℕ) : ℚ)⁻¹) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
    Or.inr (by rw [vInv (by omega) (by omega)])
  simpa using val_mul (vP (p := p) (n := 3)) (val_mul ha hb)

private theorem secondError {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (hkp : k < p) :
    ((1/(k : ℚ)^2 + 1/((p-k : ℕ) : ℚ)^2 -
      2/(k : ℚ)^2 - 2*(p : ℚ)/(k : ℚ)^3) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  have h1 : (k : ℚ) ≠ 0 := by positivity
  have h2 : ((p-k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p-k ≠ 0 by omega)
  let z : ℤ := 3*(k : ℤ)-2*(p : ℤ)
  have he : 1/(k : ℚ)^2 + 1/((p-k : ℕ) : ℚ)^2 -
      2/(k : ℚ)^2 - 2*(p : ℚ)/(k : ℚ)^3 =
      (p : ℚ)^2 * ((z : ℚ) * ((k : ℚ)⁻¹ ^ 3 * (((p-k : ℕ) : ℚ)⁻¹)^2)) := by
    rw [Nat.cast_sub hkp.le] at h2 ⊢
    dsimp [z]
    push_cast
    field_simp
    ring
  rw [he]
  have ha : (((k : ℚ)⁻¹ ^ 3) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
    Or.inr (by rw [padicValRat.pow, vInv hk hkp, mul_zero])
  have hb : ((((p-k : ℕ) : ℚ)⁻¹ ^ 2) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
    Or.inr (by rw [padicValRat.pow, vInv (by omega) (by omega), mul_zero])
  have hz : ((z : ℚ) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) :=
    Or.inr (by rw [padicValRat.of_int]; positivity)
  simpa using val_mul (vP (p := p) (n := 2)) (val_mul hz (val_mul ha hb))

private theorem sumFirstHalf (f : ℕ → ℚ) (h : ℕ) :
    (∑ i ∈ range (2*h), f (i+1)) =
      ∑ i ∈ range h, (f (i+1) + f (2*h+1-(i+1))) := by
  rw [two_mul, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => f (h+i+1)) h]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

private theorem sumAdjacent (f : ℕ → ℚ) (h : ℕ) :
    (∑ i ∈ range (2*h), f (i+1)) =
      ∑ i ∈ range h, (f (2*i+1) + f (2*(i+1))) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1) = (2*h+1)+1 by omega, sum_range_succ, sum_range_succ, ih]
    rw [sum_range_succ, show 2*(h+1) = 2*h+1+1 by omega]
    ring

private theorem sumEvenHalf (f : ℕ → ℚ) (h : ℕ) :
    (∑ i ∈ range (2*h), f (i+1)) =
      ∑ i ∈ range h, (f (2*(i+1)) + f (2*h+1-2*(i+1))) := by
  rw [sumAdjacent, sum_add_distrib, sum_add_distrib, add_comm]
  congr 1
  rw [← sum_range_reflect (fun i => f (2*i+1)) h]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

private theorem halfErrors (p h : ℕ) [Fact p.Prime] (hpp : p = 2*h+1) :
    let H := ∑ i ∈ range (p-1), 1/((i+1 : ℕ) : ℚ)
    let A₂ := ∑ i ∈ range h, 1/((i+1 : ℕ) : ℚ)^2
    let A₃ := ∑ i ∈ range h, 1/((i+1 : ℕ) : ℚ)^3
    ((H + (p : ℚ)*A₂ + (p : ℚ)^2*A₃) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) := by
  dsimp
  rw [show p-1 = 2*h by omega, (sumFirstHalf (fun k : ℕ => 1/(k : ℚ)) h), ← hpp, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply val_sum
  intro i hi
  have hi' := mem_range.mp hi
  simpa only [div_eq_mul_inv, one_mul] using
    (firstError (p := p) (k := i+1) (by omega) (by omega))

private theorem squareErrors (p h : ℕ) [Fact p.Prime] (hpp : p = 2*h+1) :
    let S := ∑ i ∈ range (p-1), 1/((i+1 : ℕ) : ℚ)^2
    let A₂ := ∑ i ∈ range h, 1/((i+1 : ℕ) : ℚ)^2
    let A₃ := ∑ i ∈ range h, 1/((i+1 : ℕ) : ℚ)^3
    ((S - (2*A₂+2*(p : ℚ)*A₃)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) ∧
      ((S - (A₂/2+(p : ℚ)*A₃/4)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
  dsimp
  constructor
  · rw [show p-1 = 2*h by omega, (sumFirstHalf (fun k : ℕ => 1/(k : ℚ)^2) h), ← hpp, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply val_sum
    intro i hi
    have hi' := mem_range.mp hi
    convert secondError (p := p) (k := i+1) (by omega) (by omega) using 1
    ring
  · rw [show p-1 = 2*h by omega, (sumEvenHalf (fun k : ℕ => 1/(k : ℚ)^2) h), ← hpp]
    simp only [div_eq_mul_inv]
    rw [mul_sum, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
    apply val_sum
    intro i hi
    have hi' := mem_range.mp hi
    convert secondError (p := p) (k := 2*(i+1)) (by omega) (by omega) using 1
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [mul_pow, mul_pow]
    field_simp
    ring

private theorem half_cubic_harmonic {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 < p) :
    (((∑ i ∈ range (p-1), 1/((i+1 : ℕ) : ℚ)) -
      (p : ℚ)^2/6 * (∑ i ∈ range ((p-1)/2), 1/((i+1 : ℕ) : ℚ)^3)) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) := by
  let h := (p-1)/2
  have hodd := hp.out.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hpp : p = 2*h+1 := by dsimp [h]; omega
  let S := ∑ i ∈ range (p-1), 1/((i+1 : ℕ) : ℚ)^2
  let H := ∑ i ∈ range (p-1), 1/((i+1 : ℕ) : ℚ)
  let A₂ := ∑ i ∈ range h, 1/((i+1 : ℕ) : ℚ)^2
  let A₃ := ∑ i ∈ range h, 1/((i+1 : ℕ) : ℚ)^3
  have hf : ((H + (p : ℚ)*A₂ + (p : ℚ)^2*A₃) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) :=
    halfErrors p h hpp
  have ⟨hu, hv⟩ : ((S - (2*A₂+2*(p : ℚ)*A₃)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) ∧
      ((S - (A₂/2+(p : ℚ)*A₃/4)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := squareErrors p h hpp
  change ((S - (2*A₂+2*(p : ℚ)*A₃)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) at hu
  change ((S - (A₂/2+(p : ℚ)*A₃/4)) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) at hv
  have hd := vSub hv hu
  have htwo : ((2 : ℚ) ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := by
    exact Or.inr (zero_le_padicValRat_of_nat 2)
  have hthree : ((3 : ℚ)⁻¹ ∈ {q : ℚ | q = 0 ∨ 0 ≤ padicValRat p q}) := Or.inr (by
    change 0 ≤ padicValRat p ((3 : ℕ) : ℚ)⁻¹
    rw [vInv (by decide) hp3])
  have hac := val_mul (val_mul htwo hthree) hd
  have hA : ((A₂ + 7/6*(p : ℚ)*A₃) ∈ {q : ℚ | q = 0 ∨ 2 ≤ padicValRat p q}) := by
    convert hac using 1
    norm_num
    ring
  have hscaled : (((p : ℚ)*(A₂ + 7/6*(p : ℚ)*A₃)) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q}) := by
    simpa using val_mul (vP (p := p) (n := 1)) hA
  change ((H - (p : ℚ)^2/6*A₃) ∈ {q : ℚ | q = 0 ∨ 3 ≤ padicValRat p q})
  convert vSub hf hscaled using 1
  ring

private theorem val_drop_from_low {p m : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hm : 1 < m) (hv : padicValRat p (ratExpression m) ≤ 1) :
    padicValRat p (ratExpression (p*m)) = padicValRat p (ratExpression m) - 1 := by
  have hpm : 1 < p*m := by
    have := Nat.mul_le_mul_right m hp.out.one_lt.le
    omega
  have h := (val_add_eq_lower (ratExpression_pos hm).ne' (show _ < 2 by omega)
    (prime_scale_recurrence_two hp2 (show 0 < m by omega))).2
  rw [add_sub_cancel, padicValRat.mul (by positivity) (ratExpression_pos hpm).ne',
    padicValRat.self hp.out.one_lt] at h
  omega

private theorem prime_power_val_of_low {p k e : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    (hk : 0 < k) (hke : k ≤ e)
    (hval : padicValRat p (ratExpression (p^k)) ≤ 1) :
    padicValRat p (ratExpression (p^e)) =
      padicValRat p (ratExpression (p^k)) - ((e : ℤ)-k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hke
  have aux (d : ℕ) : padicValRat p (ratExpression (p^(k+d))) =
      padicValRat p (ratExpression (p^k)) - (d : ℤ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hm : 1 < p^(k+d) := one_lt_pow₀ hp.out.one_lt (by omega)
      have hv : padicValRat p (ratExpression (p^(k+d))) ≤ 1 := by
        rw [ih]
        omega
      rw [show k+d.succ = (k+d)+1 by omega, pow_succ', val_drop_from_low hp2 hm hv, ih]
      push_cast
      ring
  rw [aux]
  push_cast
  ring

private theorem prime_power_congruence_fails_after_low {p k e : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 < p) (hk : 0 < k) (hke : k < e)
    (hval : padicValRat p (ratExpression (p^k)) ≤ 1) :
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD ((p^e : ℕ) : ℤ)^2] := by
  intro passes
  have h := prime_power_val_of_low hp2 hk hke.le hval
  have hq : ratExpression (p^e) ≠ 0 :=
    (ratExpression_pos (one_lt_pow₀ hp.out.one_lt (by omega))).ne'
  have hval : padicValRat p (ratExpression (p^e)) ≤ 0 := by omega
  apply num_not_dvd_of_val_nonpos hq hval
  have hpow : (p : ℤ) ∣ (((p^e : ℕ) : ℤ)^2) := by
    rw [Nat.cast_pow, ← pow_mul]
    exact dvd_pow_self _ (by omega)
  exact hpow.trans (Int.modEq_zero_iff_dvd.mp passes)

/-- Exclude the square at every Wolstenholme prime in the original range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (ratExpression (p^2)).num ≡ 0 [ZMOD (((p^2 : ℕ) : ℤ)^2)]

/-- Exclude the cube at every Wolstenholme prime in the original range. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 17 < p →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    ¬ (ratExpression (p^3)).num ≡ 0 [ZMOD (((p^3 : ℕ) : ℤ)^2)]

/-- Only Wolstenholme primes with cube valuation at least two can reach this branch. -/
def H3 : Prop :=
  ∀ p e : ℕ, p.Prime → 17 < p → 4 ≤ e →
    3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ)) →
    2 ≤ padicValRat p (ratExpression (p^3)) →
    ¬ (ratExpression (p^e)).num ≡ 0 [ZMOD (((p^e : ℕ) : ℤ)^2)]

theorem main : H1 → H2 → H3 → OMA.R_OeisA108866_conjecture_R1.H1 := by
  intro hs hc ht p e hp hp17 he
  let : Fact p.Prime := ⟨hp⟩
  have hiff := square_valuation_risk_iff_harmonic
    (p := p) (by omega) (half_cubic_harmonic (p := p) (by omega))
  by_cases hw : 3 ≤ padicValRat p (∑ i ∈ Finset.range (p-1), 1 / ((i+1 : ℕ) : ℚ))
  · rcases eq_or_lt_of_le he with rfl | he'
    · exact hs p hp hp17 hw
    rcases eq_or_lt_of_le (show 3 ≤ e by omega) with rfl | he''
    · exact hc p hp hp17 hw
    by_cases hv : 2 ≤ padicValRat p (ratExpression (p^3))
    · exact ht p e hp hp17 (by omega) hw hv
    exact prime_power_congruence_fails_after_low (k := 3) (by omega) (by decide) he'' (by omega)
  · have hv : padicValRat p (ratExpression (p^2)) ≤ 1 := by
      have := fun h => hw (hiff.mp h)
      omega
    rcases eq_or_lt_of_le he with rfl | he'
    · intro passes
      have hd := Int.modEq_zero_iff_dvd.mp passes
      have hd₂ : (p : ℤ)^2 ∣ (ratExpression (p^2)).num := by
        have hh : (p : ℤ)^2 ∣ (((p^2 : ℕ) : ℤ)^2) := by
          rw [Nat.cast_pow]
          exact dvd_pow_self _ (by decide)
        exact hh.trans hd
      have hd₁ : (p : ℤ) ∣ (ratExpression (p^2)).num :=
        (dvd_pow_self _ (by decide)).trans hd₂
      have hn := (ratExpression_pos (one_lt_pow₀ hp.one_lt (by decide : (2 : ℕ) ≠ 0))).ne'
      rcases (padicValInt_dvd_iff (p := p) 2 _).mp hd₂ with hz | htwo
      · exact hn (Rat.num_eq_zero.mp hz)
      have hnat : p ∣ (ratExpression (p^2)).num.natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd₁)
      rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd
        (fun h => hp.not_dvd_one ((ratExpression (p^2)).reduced ▸ Nat.dvd_gcd hnat h)),
        Nat.cast_zero, sub_zero] at hv
      omega
    · exact prime_power_congruence_fails_after_low (k := 2) (by omega) (by decide) he' hv

end OMA.R_OeisA108866_conjecture_R1_H1_R1
