import OMAReductions.R_Erdos1073_erdos_1073_R1_H1_R1

/-!
# Complementary factorial tests for sub-Wilson semiprimes

If `p > n+1` is prime and divides `n!+1`, put `d = p-1-n`.
Reflecting the factors after `n!` in Wilson's theorem gives
`d! = (-1)^d` modulo `p`. Since `d>0`, the divisor must satisfy
`p ≤ d!+1`. For `n ≥ 6` this forces `p > n+4`, since
`d ≤ 3` would give `p ≤ 7`.

When both prime factors are at most `2*n`, replace both original
congruences by the tests on the shorter complementary factorials.
The other branch keeps the original congruences and both necessary
factorial lower bounds. The union estimate uses the exponent-merging
argument of @ACabrejas in the parent reduction.
-/

open Finset Filter Asymptotics Set Nat
open scoped Topology

namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R1_H2_R1

private theorem cast_factorial_step (p a b : ℕ) (h : a = b + 1) :
    (a.factorial : ZMod p) = (a : ZMod p) * (b.factorial : ZMod p) := by
  rw [h, Nat.factorial_succ, Nat.cast_mul]

private theorem factorial_tail (p t : ℕ) (ht : t ≤ p - 1) :
    ((p-1)! : ZMod p) = (-1)^t * ((p-1-t)! : ZMod p) * (t.factorial : ZMod p) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hdown := cast_factorial_step p (p-1-t) (p-1-(t+1)) (by omega)
      have hup := cast_factorial_step p (t+1) t rfl
      have hsum : ((p-1-t : ℕ) : ZMod p) + ((t+1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p-1-t+(t+1) = p by omega, ZMod.natCast_self]
      have hneg : ((p-1-t : ℕ) : ZMod p) = -((t+1 : ℕ) : ZMod p) := by
        linear_combination hsum
      calc
        _ = (-1)^t * ((p-1-t)! : ZMod p) * (t.factorial : ZMod p) := ih (by omega)
        _ = _ := by
          rw [hdown, hneg, hup, pow_succ (-1 : ZMod p) t]
          ring

private theorem complement_factorial {n p : ℕ} (hp : p.Prime) (hn : n < p) :
    n.factorial + 1 ≡ 0 [MOD p] ↔ ((p-1-n)! : ZMod p) = (-1)^(p-1-n) := by
  letI : Fact p.Prime := ⟨hp⟩
  let d := p - 1 - n
  have hd : p-1-d = n := by dsimp [d]; omega
  have ht := factorial_tail p d (by dsimp [d]; omega)
  rw [hd, ZMod.wilsons_lemma p] at ht
  have hunit : (-1 : ZMod p)^d * (-1)^d = 1 := by
    rw [← mul_pow]
    simp
  change n.factorial + 1 ≡ 0 [MOD p] ↔ (d.factorial : ZMod p) = (-1)^d
  constructor
  · intro hmod
    have hcast : ((n.factorial : ℕ) : ZMod p) + 1 = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (n.factorial+1) p).mpr (Nat.modEq_zero_iff_dvd.mp hmod)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hfac : (n.factorial : ZMod p) = -1 := by linear_combination hcast
    rw [hfac] at ht
    have hs : (-1 : ZMod p)^d * (d.factorial : ZMod p) = 1 := by
      linear_combination ht
    calc
      (d.factorial : ZMod p) = ((-1)^d * (-1)^d) * (d.factorial : ZMod p) := by rw [hunit, one_mul]
      _ = (-1)^d * ((-1)^d * (d.factorial : ZMod p)) := by ring
      _ = _ := by rw [hs, mul_one]
  · intro he
    rw [he] at ht
    have hfac : (n.factorial : ZMod p) = -1 := by
      calc
        _ = ((-1)^d * (-1)^d) * (n.factorial : ZMod p) := by rw [hunit, one_mul]
        _ = (-1)^d * (n.factorial : ZMod p) * (-1)^d := by ring
        _ = _ := ht.symm
    apply Nat.modEq_zero_iff_dvd.mpr
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, hfac, neg_add_cancel]

private theorem complement_lower {p d : ℕ} (hd : 0 < d)
    (hf : (d.factorial : ZMod p) = (-1)^d) : p ≤ d.factorial + 1 := by
  rcases Nat.even_or_odd d with he | ho
  · have hd2 : 2 ≤ d := by obtain ⟨t, ht⟩ := he; omega
    have hf2 : 2 ≤ d.factorial := by
      calc
        2 = 2! := by decide
        _ ≤ d.factorial := Nat.factorial_le hd2
    have hf1 : 1 ≤ d.factorial := by omega
    have hfd : p ∣ d.factorial - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hf1, Nat.cast_one, hf, he.neg_one_pow, sub_self]
    have hle := Nat.le_of_dvd (show 0 < d.factorial - 1 by omega) hfd
    omega
  · have hfd : p ∣ d.factorial + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add, Nat.cast_one, hf, ho.neg_one_pow, neg_add_cancel]
    exact Nat.le_of_dvd (by omega) hfd

private theorem outside_small_tail {n p : ℕ} (hn : 6 ≤ n) (hp : n+1 < p)
    (hbound : p ≤ (p-1-n)! + 1) : n+4 < p := by
  by_contra! hclose
  have hd : p-1-n ≤ 3 := by omega
  have hfac : (p-1-n)! ≤ 6 :=
    (Nat.factorial_le hd).trans (by decide : Nat.factorial 3 ≤ 6)
  omega

private lemma max_log_isLittleO {o1 o2 : ℕ → ℝ}
    (ho1 : o1 =o[atTop] (1 : ℕ → ℝ)) (ho2 : o2 =o[atTop] (1 : ℕ → ℝ)) :
    (fun x : ℕ => max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) =o[atTop] (1 : ℕ → ℝ) := by
  have ht1 : Tendsto o1 atTop (nhds 0) := by
    have h := (Asymptotics.isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp ho1
    simpa using h
  have ht2 : Tendsto o2 atTop (nhds 0) := by
    have h := (Asymptotics.isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp ho2
    simpa using h
  have hmax : Tendsto (fun x : ℕ => max (o1 x) (o2 x)) atTop (nhds 0) := by
    simpa using ht1.max ht2
  have htlog : Tendsto (fun x : ℕ => Real.log 2 / Real.log (x : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun x : ℕ => (Real.log (x : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (hinv.const_mul (Real.log 2))
  have hsum : Tendsto (fun x : ℕ => max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) atTop (nhds 0) := by
    simpa using hmax.add htlog
  rw [Asymptotics.isLittleO_iff_tendsto]
  · simpa using hsum
  · intro x hx
    norm_num at hx

private def nearValues (x : ℕ) : Set ℕ :=
  {u | u < x ∧ ∃ p q n : ℕ, p.Prime ∧ q.Prime ∧ 6 ≤ n ∧ n+4 < p ∧ p < q ∧
    q ≤ 2*n ∧ u = p*q ∧ p ≤ (p-1-n)!+1 ∧ q ≤ (q-1-n)!+1 ∧
    ((p-1-n)! : ZMod p) = (-1)^(p-1-n) ∧ ((q-1-n)! : ZMod q) = (-1)^(q-1-n)}

private def farValues (x : ℕ) : Set ℕ :=
  {u | u < x ∧ ∃ p q n : ℕ, p.Prime ∧ q.Prime ∧ 6 ≤ n ∧ n+4 < p ∧ p < q ∧
    2*n < q ∧ u = p*q ∧ p ≤ (p-1-n)!+1 ∧ q ≤ (q-1-n)!+1 ∧
    n.factorial + 1 ≡ 0 [MOD p] ∧ n.factorial + 1 ≡ 0 [MOD q]}

/-- Count pairs within twice the index using both complementary factorials. -/
def H1 : Prop :=
  ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ, ((nearValues x).ncard : ℝ) ≤ (x : ℝ) ^ (o x)

/-- Count pairs with a larger second prime and the necessary factorial lower bounds. -/
def H2 : Prop :=
  ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ, ((farValues x).ncard : ℝ) ≤ (x : ℝ) ^ (o x)

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1_H1_R1.H2 := by
  rintro ⟨o1, ho1, hb1⟩ ⟨o2, ho2, hb2⟩
  refine ⟨fun x => max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ),
    max_log_isLittleO ho1 ho2, fun x => ?_⟩
  let before := {u : ℕ | u < x ∧ ∃ p q n : ℕ, p.Prime ∧ q.Prime ∧ 6 ≤ n ∧
    n+1 < p ∧ p < q ∧ u = p*q ∧ n.factorial+1 ≡ 0 [MOD p] ∧ n.factorial+1 ≡ 0 [MOD q]}
  change ((before.ncard : ℕ) : ℝ) ≤
    (x : ℝ) ^ (max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ))
  by_cases hx : x ≤ 1
  · have hempty : before = ∅ := by
      ext u
      change u ∈ before ↔ False
      constructor
      · rintro ⟨hux, p, q, n, hp, hq, hn, hnp, hpq, hprod, _, _⟩
        have hpos : 0 < u := by rw [hprod]; exact Nat.mul_pos hp.pos hq.pos
        omega
      · exact False.elim
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hcover : before ⊆ nearValues x ∪ farValues x := by
    intro u hu
    rcases hu with ⟨hux, p, q, n, hp, hq, hn, hnp, hpq, hprod, hpm, hqm⟩
    have hpRef := (complement_factorial hp (by omega : n < p)).mp hpm
    have hqRef := (complement_factorial hq (by omega : n < q)).mp hqm
    have hpBound := complement_lower (by omega : 0 < p-1-n) hpRef
    have hqBound := complement_lower (by omega : 0 < q-1-n) hqRef
    have hgap := outside_small_tail hn hnp hpBound
    by_cases hnear : q ≤ 2*n
    · exact Or.inl ⟨hux, p, q, n, hp, hq, hn, hgap, hpq, hnear, hprod,
        hpBound, hqBound, hpRef, hqRef⟩
    · exact Or.inr ⟨hux, p, q, n, hp, hq, hn, hgap, hpq, Nat.lt_of_not_ge hnear,
        hprod, hpBound, hqBound, hpm, hqm⟩
  have hfin : (nearValues x ∪ farValues x).Finite := by
    refine (Finset.range x).finite_toSet.subset ?_
    intro u hu
    rcases hu with hu | hu
    · exact Finset.mem_range.mpr hu.1
    · exact Finset.mem_range.mpr hu.1
  have hc : (before.ncard : ℝ) ≤ (nearValues x).ncard + (farValues x).ncard := by
    have hi := Set.ncard_le_ncard hcover hfin
    exact_mod_cast hi.trans (Set.ncard_union_le (nearValues x) (farValues x))
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hp1 : (x : ℝ) ^ (o1 x) ≤ (x : ℝ) ^ (max (o1 x) (o2 x)) :=
    Real.rpow_le_rpow_of_exponent_le hxone (le_max_left _ _)
  have hp2 : (x : ℝ) ^ (o2 x) ≤ (x : ℝ) ^ (max (o1 x) (o2 x)) :=
    Real.rpow_le_rpow_of_exponent_le hxone (le_max_right _ _)
  have hx2log : (x : ℝ) ^ (Real.log 2 / Real.log (x : ℝ)) = 2 := by
    rw [Real.rpow_def_of_pos hxpos]
    have hm : Real.log (x : ℝ) * (Real.log 2 / Real.log (x : ℝ)) = Real.log 2 := by
      field_simp [hlogpos.ne']
    rw [hm, Real.exp_log (by norm_num)]
  calc
    (before.ncard : ℝ) ≤ ((nearValues x).ncard : ℝ) + ((farValues x).ncard : ℝ) := hc
    _ ≤ (x : ℝ) ^ (o1 x) + (x : ℝ) ^ (o2 x) := add_le_add (hb1 x) (hb2 x)
    _ ≤ 2 * (x : ℝ) ^ (max (o1 x) (o2 x)) := by linarith
    _ = _ := by rw [Real.rpow_add hxpos, hx2log, mul_comm]

end OMA.R_Erdos1073_erdos_1073_R1_H1_R1_H2_R1
