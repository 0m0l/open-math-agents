import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R2

-- Credit: @para1lel

namespace WieferichCyc
/-- Absolute value of the index-`n` cyclotomic polynomial at two. -/
noncomputable def C (n : ℕ) : ℕ := ((Polynomial.cyclotomic n ℤ).eval 2).natAbs
end WieferichCyc

namespace WieferichCyc

open Polynomial

/-- Away from indices divisible by `p`, reduction modulo `p` detects primitive roots. -/
theorem dvd_C_iff_eq_orderOf {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    p ∣ C n ↔ n = orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (n : ZMod p) := ⟨mt (ZMod.natCast_eq_zero_iff n p).mp hpn⟩
  have heval : (cyclotomic n (ZMod p)).eval 2 =
      (↑((cyclotomic n ℤ).eval 2) : ZMod p) := by
    simpa only [Int.cast_ofNat, map_cyclotomic_int, Int.coe_castRingHom] using
      eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic n ℤ) 2
  rw [C, ← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← heval, ← IsRoot.def, isRoot_cyclotomic_iff, IsPrimitiveRoot.iff_orderOf, eq_comm]

private theorem C_mul_properDivisors {n : ℕ} (hn : 0 < n) :
    C n * (∏ d ∈ n.properDivisors, C d) = 2 ^ n - 1 := by
  have heval := congrArg (fun f : Polynomial ℤ => f.eval 2)
    (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.prod_cons, eval_mul, eval_prod,
    eval_sub, eval_pow, eval_X, eval_one] at heval
  have habs := congrArg Int.natAbsHom heval
  simp only [map_mul, map_prod, Int.natAbsHom_apply] at habs
  have hcast : ((2 ^ n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub (one_le_pow₀ (show 1 ≤ (2 : ℕ) by decide)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  rw [← hcast, Int.natAbs_natCast] at habs
  exact habs

/-- At the primitive index, the cyclotomic value and `2 ^ n - 1` have the same
prime-power divisibility at `p`. -/
theorem pow_dvd_C_iff_of_eq_orderOf {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpn : ¬ p ∣ n) (horder : n = orderOf (2 : ZMod p)) (k : ℕ) :
    p ^ k ∣ C n ↔ p ^ k ∣ 2 ^ n - 1 := by
  have hprod : ¬ p ∣ ∏ d ∈ n.properDivisors, C d := by
    apply hp.prime.not_dvd_finsetProd
    intro d hd hpd
    obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd
    have hdorder := (dvd_C_iff_eq_orderOf hp (fun h => hpn (h.trans hdn))).mp hpd
    exact hlt.ne (hdorder.trans horder.symm)
  rw [← C_mul_properDivisors hn]
  exact ⟨fun h => dvd_mul_of_dvd_left h _, hp.prime.pow_dvd_of_dvd_mul_right k hprod⟩

/-- When `p` does not divide the index, its square divides the cyclotomic value
exactly at the primitive index and when it divides `2 ^ n - 1`. -/
theorem sq_dvd_C_iff_of_not_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : ¬ p ∣ n) :
    p ^ 2 ∣ C n ↔ n = orderOf (2 : ZMod p) ∧ p ^ 2 ∣ 2 ^ n - 1 := by
  constructor
  · intro h
    have horder := (dvd_C_iff_eq_orderOf hp hpn).mp ((dvd_pow_self p (by decide)).trans h)
    exact ⟨horder, (pow_dvd_C_iff_of_eq_orderOf hp hn hpn horder 2).mp h⟩
  · rintro ⟨horder, h⟩
    exact (pow_dvd_C_iff_of_eq_orderOf hp hn hpn horder 2).mpr h

end WieferichCyc

namespace WieferichCyc

open Polynomial

theorem not_sq_dvd_of_dvd_index {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) : ¬ p ^ 2 ∣ C n := by
  intro hsq
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hproper : m ∈ (p * m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left m p, by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm⟩
  let x : ℤ := 2 ^ m
  let s : ℤ := ∑ i ∈ Finset.range p, x ^ i * (1 : ℤ) ^ (p - 1 - i)
  have hfactor : (x - 1) * s = x ^ p - 1 := by
    rw [mul_comm]
    simpa only [s, one_pow] using geom_sum₂_mul x (1 : ℤ) p
  have heval : (x - 1) * (cyclotomic (p * m) ℤ).eval 2 ∣ (x - 1) * s := by
    rw [hfactor]
    have h := Polynomial.eval_dvd (x := (2 : ℤ))
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hproper)
    simpa only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, x, ← pow_mul,
      Nat.mul_comm m p] using h
  have hxne : x - 1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by decide : (1 : ℤ) < 2) hm.ne'))
  have hs : (p : ℤ) ^ 2 ∣ s := by
    have hint : (p : ℤ) ^ 2 ∣ (cyclotomic (p * m) ℤ).eval 2 := by
      rw [← Int.natCast_pow, Int.natCast_dvd]
      exact hsq
    exact hint.trans ((mul_dvd_mul_iff_left hxne).mp heval)
  have hdiff : (p : ℤ) ∣ x - 1 := by
    have hpow : (p : ℤ) ∣ x ^ p - 1 := by
      rw [← hfactor]
      exact dvd_mul_of_dvd_right ((dvd_pow_self (p : ℤ) (by decide)).trans hs) _
    simpa using hpow.sub (Int.prime_dvd_pow_self_sub hp x)
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpx : ¬ (p : ℤ) ∣ x := by
    intro h
    have hone : (p : ℤ) ∣ 1 := by simpa using h.sub hdiff
    exact hprime.not_dvd_one hone
  have hpodd : Odd p := hp.odd_of_ne_two (by
    rintro rfl
    exact hpx (dvd_pow_self (2 : ℤ) hm.ne'))
  have hmult : emultiplicity (p : ℤ) s = 1 :=
    emultiplicity_geom_sum₂_eq_one hprime hpodd hdiff hpx
  exact ((emultiplicity_eq_coe (n := 1)).mp (by simpa using hmult)).2 hs

end WieferichCyc

namespace WieferichCyc

private theorem dvd_mersenne_iff_orderOf_dvd (p n : ℕ) :
    p ∣ 2 ^ n - 1 ↔ orderOf (2 : ZMod p) ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one]
  simp [← ZMod.natCast_eq_zero_iff, sub_eq_zero]

private theorem not_dvd_two {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : ¬ p ∣ 2 :=
  fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)

private theorem orderOf_two_dvd_pred {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ?_)
  change ¬ ((2 : ℕ) : ZMod p) = 0
  rw [ZMod.natCast_eq_zero_iff]
  exact not_dvd_two hp hodd

private theorem mersenne_ne_zero {n : ℕ} (hn : 0 < n) : 2 ^ n - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn.ne' (by decide))

private theorem not_dvd_pred {p : ℕ} (hp : p.Prime) : ¬ p ∣ p - 1 :=
  Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos (by decide))

/-- Lifting the exponent for the valuation of `2 ^ n - 1` at an odd prime. -/
theorem padicValNat_mersenne {p n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hn : 0 < n) :
    padicValNat p (2 ^ n - 1) =
      if orderOf (2 : ZMod p) ∣ n then
        padicValNat p (2 ^ (orderOf (2 : ZMod p)) - 1) + padicValNat p n
      else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : orderOf (2 : ZMod p) ∣ n
  · rw [if_pos hd]
    have hr := orderOf_two_dvd_pred hp hodd
    have hrpos : 0 < orderOf (2 : ZMod p) :=
      Nat.pos_of_dvd_of_pos hr (Nat.sub_pos_of_lt hp.one_lt)
    have hrnot : ¬ p ∣ orderOf (2 : ZMod p) := fun h => not_dvd_pred hp (h.trans hr)
    have hbase := (dvd_mersenne_iff_orderOf_dvd p (orderOf (2 : ZMod p))).2 dvd_rfl
    obtain ⟨k, rfl⟩ := hd
    have hk : k ≠ 0 := by
      intro hk
      simp [hk] at hn
    rw [pow_mul, padicValNat.mul hrpos.ne' hk, padicValNat.eq_zero_of_not_dvd hrnot, zero_add]
    simpa only [one_pow] using
      padicValNat.pow_sub_pow (hp.odd_of_ne_two hodd) (Nat.one_lt_pow hrpos.ne' (by decide))
        hbase (fun h => not_dvd_two hp hodd (hp.dvd_of_dvd_pow h)) hk
  · rw [if_neg hd]
    exact padicValNat.eq_zero_of_not_dvd (mt (dvd_mersenne_iff_orderOf_dvd p n).1 hd)

/-- The Wieferich condition is equivalent to square divisibility at the multiplicative order. -/
theorem primitive_iff {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    IsWieferichPrime p ↔ p ^ 2 ∣ 2 ^ (orderOf (2 : ZMod p)) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hr := orderOf_two_dvd_pred hp hodd
  have hpred := Nat.sub_pos_of_lt hp.one_lt
  have hrpos := Nat.pos_of_dvd_of_pos hr hpred
  have hv := padicValNat_mersenne hp hodd hpred
  rw [if_pos hr, padicValNat.eq_zero_of_not_dvd (not_dvd_pred hp), add_zero] at hv
  change IsWieferichPrimeBase 2 p ↔ _
  rw [isWieferichPrimeBase_iff, and_iff_right hp,
    padicValNat_dvd_iff_le (mersenne_ne_zero hpred),
    padicValNat_dvd_iff_le (mersenne_ne_zero hrpos), hv]

/-- A repeated prime divisor of `2 ^ n - 1` comes from the Wieferich condition or the exponent. -/
theorem sq_dvd_mersenne_iff {p n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hn : 0 < n) :
    p ^ 2 ∣ 2 ^ n - 1 ↔ orderOf (2 : ZMod p) ∣ n ∧ (IsWieferichPrime p ∨ p ∣ n) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : orderOf (2 : ZMod p) ∣ n
  · have hrpos := Nat.pos_of_dvd_of_pos hd hn
    have hbase := (dvd_mersenne_iff_orderOf_dvd p (orderOf (2 : ZMod p))).2 dvd_rfl
    have hval := one_le_padicValNat_of_dvd (mersenne_ne_zero hrpos) hbase
    have hnval : p ∣ n ↔ 1 ≤ padicValNat p n := by
      simpa only [pow_one] using (padicValNat_dvd_iff_le (p := p) (n := 1) hn.ne')
    simp only [hd, true_and]
    rw [padicValNat_dvd_iff_le (mersenne_ne_zero hn), padicValNat_mersenne hp hodd hn,
      if_pos hd, primitive_iff hp hodd,
      padicValNat_dvd_iff_le (mersenne_ne_zero hrpos), hnval]
    omega
  · have hnot : ¬ p ^ 2 ∣ 2 ^ n - 1 := fun h =>
      hd ((dvd_mersenne_iff_orderOf_dvd p n).1 ((dvd_pow_self p (by decide)).trans h))
    simp [hd, hnot]

end WieferichCyc

namespace WieferichCyc

private theorem nonwieferich_two : ¬ IsWieferichPrime 2 := by decide

private theorem order_pos_lt {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    0 < orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) < p := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact fun hd => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hd := ZMod.orderOf_dvd_card_sub_one h
  have hpos := Nat.sub_pos_of_lt hp.one_lt
  exact ⟨Nat.pos_of_dvd_of_pos hd hpos, (Nat.le_of_dvd hpos hd).trans_lt (by omega)⟩

/-- Each repeated prime divisor occurs at its unique primitive index. -/
theorem repeated_iff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ^ 2 ∣ C n ↔ IsWieferichPrime p ∧ n = orderOf (2 : ZMod p) := by
  constructor
  · intro hs
    have hnd : ¬ p ∣ n := fun h => not_sq_dvd_of_dvd_index hn hp h hs
    obtain ⟨ho, hpow⟩ := (sq_dvd_C_iff_of_not_dvd hp hn hnd).mp hs
    have hodd : p ≠ 2 := by
      rintro rfl
      have hz : (2 : ZMod 2) = 0 := by decide
      rw [hz, orderOf_zero] at ho
      omega
    exact ⟨(primitive_iff hp hodd).mpr (ho ▸ hpow), ho⟩
  · rintro ⟨hw, rfl⟩
    have hodd : p ≠ 2 := fun h => nonwieferich_two (h ▸ hw)
    have hr := order_pos_lt hp hodd
    exact (sq_dvd_C_iff_of_not_dvd hp hn (Nat.not_dvd_of_pos_of_lt hr.1 hr.2)).mpr
      ⟨rfl, (primitive_iff hp hodd).mp hw⟩

theorem has_repeated {p : ℕ} (hw : IsWieferichPrime p) :
    ∃ n : ℕ, 0 < n ∧ p ^ 2 ∣ C n := by
  have hodd : p ≠ 2 := fun h => nonwieferich_two (h ▸ hw)
  have hn := (order_pos_lt hw.prime hodd).1
  exact ⟨_, hn, (repeated_iff hw.prime hn).mpr ⟨hw, rfl⟩⟩

end WieferichCyc

theorem OMA.solution : OMA.R_WieferichPrime_isWieferichPrime_iff_R2.H3 := by
  intro p hp
  exact WieferichCyc.has_repeated hp
