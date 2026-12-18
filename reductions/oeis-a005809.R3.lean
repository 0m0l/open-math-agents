import OMAStatements.S_oeis_a005809

/-!
A005809 · ternary Lucas test and a paired unit sum for the prime-power obstruction.
Credit: @science-prince. Statement by @Nealanio for Gary Detlefs' OEIS conjecture.
Adapted from @teamwong111, reductions/oeis-a005809.R2.lean (#192530), Apache-2.0,
Copyright 2026 Guillaume Baud and the Left to Solve contributors. The product lifts,
cofactor arguments and bounds are reused below with changes to the reduction.
The suggestion to exclude multiples of three appeared in @PianothShaveck's notes.
-/

namespace OMA.R_oeis_a005809_R3

open Finset
open scoped Nat

private theorem prod_interval_choose (a n : ℕ) :
    ∏ i ∈ Icc 1 n, (a+i) = n.factorial * (a+n).choose n := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  refine prod_bij (fun i _ => i-1) (fun i hi => ?_) (fun i hi j hj hij => ?_)
    (fun j hj => ?_) (fun i hi => ?_)
  · simp only [mem_Icc, mem_range] at *; omega
  · simp only [mem_Icc] at *; omega
  · exact ⟨j+1, mem_Icc.mpr (by simp only [mem_range] at hj; omega), by omega⟩
  · simp only [mem_Icc] at hi; omega

private theorem prod_multiples_interval (p m a : ℕ) (hp : 0 < p) :
    ∏ i ∈ (Icc 1 (p*m)).filter (p ∣ ·), (p*a+i) =
      p^m * ∏ j ∈ Icc 1 m, (a+j) := by
  have h : ∏ i ∈ (Icc 1 (p*m)).filter (p ∣ ·), (p*a+i) =
      ∏ j ∈ Icc 1 m, (p*(a+j)) := by
    symm
    refine prod_bij (fun j _ => p*j) (fun j hj => ?_) (fun j hj k hk hjk => ?_)
      (fun i hi => ?_) (fun j hj => ?_)
    · rw [mem_Icc] at hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hj.1, Nat.mul_le_mul_left p hj.2⟩,
        dvd_mul_right _ _⟩
    · exact Nat.eq_of_mul_eq_mul_left hp hjk
    · obtain ⟨hi, j, rfl⟩ := mem_filter.mp hi
      rw [mem_Icc] at hi
      refine ⟨j, mem_Icc.mpr ⟨?_, Nat.le_of_mul_le_mul_left hi.2 hp⟩, rfl⟩
      by_contra! hj
      have : j = 0 := by omega
      simp [this] at hi
    · ring
  rw [h, Finset.prod_mul_distrib]
  simp

/-- Cancel the factors indexed by multiples of p before passing to modular arithmetic. -/
private theorem choose_lift_cross (p m : ℕ) (hp : 0 < p) :
    (3*(p*m)).choose (p*m) * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·), i =
    (3*m).choose m * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·), (2*(p*m)+i) := by
  let n := p*m
  have h (a : ℕ) := Finset.prod_filter_mul_prod_filter_not (Icc 1 n) (p ∣ ·) (fun i => p*a+i)
  have h0 := h 0
  have h2 := h (2*m)
  dsimp only [n] at h0 h2
  rw [prod_multiples_interval _ _ _ hp, prod_interval_choose, prod_interval_choose] at h0 h2
  simp only [Nat.mul_zero, zero_add, Nat.choose_self, mul_one] at h0
  rw [show p*(2*m)=2*(p*m) by ring, show 2*m+m=3*m by omega, show 2*(p*m)+p*m=3*(p*m) by omega] at h2
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^m * m.factorial from Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _))
  calc
    _ = (3*(p*m)).choose (p*m) * ((p^m*m.factorial) * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·), i) := by ring
    _ = (p*m).factorial * (3*(p*m)).choose (p*m) := by rw [h0, mul_comm]
    _ = _ := by rw [← h2]; ring

private theorem lift_zmod {p m k : ℕ} (hp : p.Prime) :
    ((3*(p*m)).choose (p*m) : ZMod (p^k)) =
    ((3*m).choose m : ZMod (p^k)) * ∏ i ∈ (Icc 1 (p*m)).filter (¬ p ∣ ·),
      (1 + 2*((p*m : ℕ) : ZMod (p^k))* Ring.inverse (i : ZMod (p^k))) := by
  let s := (Icc 1 (p*m)).filter (¬ p ∣ ·)
  let R := ZMod (p^k)
  have hu (i : ℕ) (hi : i ∈ s) : IsUnit (i : R) :=
    ⟨ZMod.unitOfCoprime i ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2).symm.pow_right k), rfl⟩
  have hD : IsUnit (∏ i ∈ s, (i : R)) := by
    exact IsUnit.prod_iff.mpr hu
  apply hD.mul_right_cancel
  have hc : ((3*(p*m)).choose (p*m) : R) * (∏ i ∈ s, (i : R)) = ((3*m).choose m : R) * (∏ i ∈ s, (2*((p:R)*m)+i)) := by
    have h := congrArg (Nat.castRingHom R) (choose_lift_cross p m hp.pos)
    simpa only [map_mul, map_prod, map_add, map_ofNat, Nat.coe_castRingHom, s] using h
  rw [hc, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h := Ring.inverse_mul_cancel _ (hu i hi)
  push_cast
  linear_combination -(2*(p:R)*(m:R)) * h




/-- Doubling permutes the units at an odd prime power. Their sum of squares S therefore satisfies 4S = S. -/
private theorem primePow_three_sum_inv_sq {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) :
    3 * (∑ i ∈ (Finset.range (p ^ e)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2) = 0 := by
  classical
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hu (u : (ZMod (p ^ e))ˣ) :
      ¬ p ∣ (u : ZMod (p ^ e)).val := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mp
    simp
  have heq : ∑ u : (ZMod (p ^ e))ˣ, (u : ZMod (p ^ e)) ^ 2 =
      ∑ i ∈ (Finset.range (p ^ e)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2 := by
    refine Finset.sum_bij (fun (u : (ZMod (p ^ e))ˣ) _ => ((↑u⁻¹ : ZMod (p ^ e))).val)
      (fun u _ => ?_) (fun u _ v _ huv => ?_) (fun i hi => ?_) (fun u _ => ?_)
    · exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hu _⟩
    · apply inv_injective
      apply Units.ext
      exact ZMod.val_injective _ huv
    · obtain ⟨hi, hpi⟩ := mem_filter.mp hi
      have hunit := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr hpi
      exact ⟨hunit.unit⁻¹, mem_univ _, by
        simp [ZMod.val_natCast_of_lt (mem_range.mp hi)]⟩
    · simp [ZMod.inv_coe_unit]
  rw [← heq]
  have nd (i : ℕ) (hi : 0 < i) (hlt : i < p) : ¬ p ∣ i := fun h => hlt.not_ge (Nat.le_of_dvd hi h)
  have twoU : IsUnit (2 : ZMod (p ^ e)) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp he (a := 2)).mpr (nd 2 (by decide) (by omega))
  have hs := (Group.mulLeft_bijective twoU.unit).sum_comp
    (fun u : (ZMod (p ^ e))ˣ => (u : ZMod (p ^ e)) ^ 2)
  simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, ← Finset.mul_sum] at hs
  linear_combination hs


private theorem primePow_three_sum_inv_sq_blocks {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) (m : ℕ) :
    3 * (∑ i ∈ (range (p ^ e * m)).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2) = 0 := by
  let q := p ^ e
  let f (i : ℕ) : ZMod q := if ¬p ∣ i then (i : ZMod q)⁻¹ ^ 2 else 0
  have block : 3 * (∑ i ∈ range q, f i) = 0 := by
    simpa only [Finset.sum_filter, f] using primePow_three_sum_inv_sq hp hp3 he
  have hq : p ∣ q := dvd_pow_self p (by omega)
  have periodic (a i : ℕ) : f (q*a+i) = f i := by
    have hx : p ∣ q*a := dvd_mul_of_dvd_left hq a
    simp [f, Nat.dvd_add_right hx, Nat.cast_add, Nat.cast_mul]
  rw [Finset.sum_filter]
  change 3 * (∑ i ∈ range (q*m), f i) = 0
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, mul_add, ih]
    simpa only [periodic, zero_add] using block

private theorem primePow_three_sum_inv_sq_Icc {p e n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e)
    (hd : p^e ∣ n) :
    3 * (∑ i ∈ (Icc 1 n).filter (fun i => ¬ p ∣ i), ((i : ZMod (p ^ e))⁻¹) ^ 2) = 0 := by
  obtain ⟨m, rfl⟩ := hd
  have hpn : p ∣ p^e*m := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : e ≠ 0)) m
  have hr : (Icc 1 (p^e*m)).filter (fun i => ¬ p ∣ i) = (range (p^e*m)).filter (fun i => ¬ p ∣ i) := by
    ext i
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_,hi⟩, hu⟩
      exact ⟨lt_of_le_of_ne hi (fun h => hu (h.symm ▸ hpn)), hu⟩
    · rintro ⟨hi, hu⟩
      have hn : i ≠ 0 := fun h => hu (h ▸ dvd_zero p)
      exact ⟨⟨by omega,hi.le⟩,hu⟩
  rw [hr]
  exact primePow_three_sum_inv_sq_blocks hp hp3 he m



private theorem prod_to_second_order {R α : Type*} [CommRing R] {n : R} (hn : n^3=0)
    (s : Finset α) (u : α → R) :
    (∏ i ∈ s, (1+2*n*u i)) =
      1+2*n*(∑ i ∈ s, u i) + 2*n^2*((∑ i ∈ s, u i)^2 - ∑ i ∈ s, (u i)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi, ih]
    linear_combination (4*u i*((∑ j ∈ s,u j)^2 - ∑ j ∈ s,(u j)^2))*hn

/-- Pair i with N-i and expand the product through degree two. The modulus kills every term of degree three. -/
private theorem prime_unit_product {p : ℕ} (hp : p.Prime) (e m c : ℕ) (he : 0 < e)
    (hsq : 3 * (∑ i ∈ (Icc 1 (p^e*m)).filter (¬ p ∣ ·),
       ((i : ZMod (p^e))⁻¹)^2) = (c : ZMod (p^e))) :
    (∏ i ∈ (Icc 1 (p^e*m)).filter (¬ p ∣ ·),
      (1+2*((p^e*m : ℕ) : ZMod ((p^e)^3)) *
        Ring.inverse (i : ZMod ((p^e)^3)))) =
      1 - ((p^e*m : ℕ) : ZMod ((p^e)^3))^2 * c := by
  classical
  let q := p^e
  let N := q*m
  let R := ZMod (q^3)
  let t : R := (q : R)
  let n : R := (N : R)
  let s := (Icc 1 N).filter (¬ p ∣ ·)
  let u (i : ℕ) : R := Ring.inverse (i : R)
  let red : R →+* ZMod q := ZMod.castHom (dvd_pow_self q (by decide : 3 ≠ 0)) _
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (q^3) := ⟨pow_ne_zero _ (NeZero.ne q)⟩
  have ht : t^3 = 0 := by
    change (q : ZMod (q^3)) ^ 3 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnt : n = t*(m:R) := by dsimp [n,N,t]; rw [Nat.cast_mul]
  have hn : n^3 = 0 := by rw [hnt,mul_pow,ht,zero_mul]
  have hredt : red t = 0 := by
    change red (q : R) = 0
    rw [map_natCast, ZMod.natCast_self]
  have hredn : red n = 0 := by rw [hnt,map_mul,hredt,zero_mul]
  have cast_zero (x : R) (hx : red x = 0) : ∃ c : R, x = t * c := by
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨c,hc⟩ := hx
    refine ⟨(c : R), ?_⟩
    have hc' := congrArg (Nat.cast : ℕ → ZMod (q^3)) hc
    rw [ZMod.natCast_zmod_val, Nat.cast_mul] at hc'
    exact hc'
  have hq : p ∣ q := dvd_pow_self p (by omega)
  have hN : p ∣ N := dvd_mul_of_dvd_left hq m
  have hmem {i : ℕ} (hi : i ∈ s) : 1 ≤ i ∧ i < N ∧ ¬ p ∣ i := by
    obtain ⟨h,hn⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    exact ⟨ha,lt_of_le_of_ne hb (fun h => hn (h ▸ hN)),hn⟩
  have reflmem {i : ℕ} (hi : i ∈ s) : N-i ∈ s := by
    obtain ⟨ha,hb,hpnd⟩ := hmem hi
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), fun hd => hpnd ?_⟩
    have := Nat.dvd_sub hN hd
    rwa [Nat.sub_sub_self hb.le] at this
  have hrefl {i : ℕ} (hi : i ∈ s) : N-(N-i) = i := Nat.sub_sub_self (hmem hi).2.1.le
  have hcop {i : ℕ} (hi : i ∈ s) : i.Coprime q :=
    (hp.coprime_iff_not_dvd.mpr (hmem hi).2.2).symm.pow_right e
  have hu {i : ℕ} (hi : i ∈ s) : (i : R)*u i = 1 := by
    apply Ring.mul_inverse_cancel
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((hcop hi).pow_right 3)
  have hpair {i : ℕ} (hi : i ∈ s) : u i + u (N-i) = n*u i*u (N-i) := by
    have hnat : i + (N-i) = N := by have := hmem hi; omega
    have hh : (i : R) + ((N-i : ℕ) : R) = n := by
      change (i : R) + ((N-i : ℕ) : R) = (N : R)
      rw [← Nat.cast_add, hnat]
    calc
      u i + u (N-i) = u i * (((N-i : ℕ) : R)*u (N-i)) + u (N-i)*((i:R)*u i) := by
        rw [hu (reflmem hi), hu hi]; ring
      _ = ((i : R) + ((N-i : ℕ) : R))*u i*u (N-i) := by ring
      _ = _ := by rw [hh]
  have hmap {i : ℕ} (hi : i ∈ s) : red (u i) = (i : ZMod q)⁻¹ := by
    apply ((ZMod.isUnit_iff_coprime _ _).mpr (hcop hi)).mul_left_cancel
    have hm := congrArg red (hu hi)
    rw [map_mul, map_natCast, map_one] at hm
    rw [ZMod.coe_mul_inv_eq_one _ (hcop hi)]
    exact hm
  let T := ∑ i ∈ s, u i*u (N-i)
  let S := ∑ i ∈ s, u i
  let V := ∑ i ∈ s, (u i)^2
  have hsPerm : (∑ i ∈ s, u (N-i)) = S :=
    sum_bij (fun i _ => N-i) (fun _ hi => reflmem hi)
      (fun a ha b hb h => by simpa only [hrefl ha, hrefl hb] using congrArg (N-·) h)
      (fun i hi => ⟨N-i,reflmem hi,hrefl hi⟩) (fun _ _ => rfl)
  have hS : 2*S = n*T := by
    calc 2*S = (∑ i ∈ s, u i) + ∑ i ∈ s, u (N-i) := by rw [hsPerm]; change 2*S=S+S; ring
         _ = ∑ i ∈ s, n*(u i*u (N-i)) := by
           rw [← sum_add_distrib]
           exact sum_congr rfl fun i hi => by rw [hpair hi]; ring
         _ = n*T := (mul_sum ..).symm
  have hSr : (2 : ZMod q)*red S = 0 := by
    have h := congrArg red hS
    simpa only [map_mul,map_ofNat,hredn,zero_mul] using h
  have hTr : red T = -red V := by
    dsimp only [T, V]
    rw [map_sum, map_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have h := congrArg red (hpair hi)
    simp only [map_add, map_mul, hredn, zero_mul] at h
    rw [map_mul, map_pow, show red (u (N-i)) = -red (u i) by linear_combination h]
    ring
  have hVr : 3 * red V = (c : ZMod q) := by
    dsimp only [V]
    rw [map_sum]
    convert hsq using 2
    exact sum_congr rfl fun i hi => by rw [map_pow,hmap hi]
  have hD : red ((T+2*(S^2-V))+(c:R)) = 0 := by
    simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_natCast,hTr]
    linear_combination (red S)*hSr - hVr
  obtain ⟨z,hz⟩ := cast_zero _ hD
  change (∏ i ∈ s, (1+2*n*u i)) = 1-n^2*(c : R)
  calc _ = 1+2*n*S+2*n^2*(S^2-V) := prod_to_second_order hn s u
       _ = 1+n^2*(T+2*(S^2-V)) := by linear_combination n*hS
       _ = 1-n^2*(c:R) := by
         rw [hnt]
         linear_combination (t*(m:R))^2*hz + ((m:R)^2*z)*ht

private theorem lift_odd {p m e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e)
    (hd : p^e ∣ p*m) :
    (3*(p*m)).choose (p*m) ≡ (3*m).choose m [MOD (p^e)^3] := by
  obtain ⟨a,ha⟩ := hd
  have h := lift_zmod (m := m) (k := e*3) hp
  have hs := primePow_three_sum_inv_sq_Icc hp hp3 he (dvd_mul_right (p^e) a)
  have hprod := prime_unit_product hp e a 0 he (by simpa only [Nat.cast_zero] using hs)
  rw [← ha, Nat.cast_zero, mul_zero, sub_zero] at hprod
  rw [pow_mul, hprod, mul_one] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

private theorem primePowerCube (p e : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (3 * p^(e+1)).choose (p^(e+1)) ≡
        (3 * p^e).choose (p^e) [MOD (p^(e+1))^3] := by
  have hd : p^(e+1) ∣ p*p^e := by rw [pow_succ']
  simpa only [← pow_succ' p e] using lift_odd (m := p^e) hp (by omega) (by omega : 0 < e+1) hd

private theorem primePowerSquare (p e : ℕ) (hp : p.Prime) :
    (3 * p^(e+1)).choose (p^(e+1)) ≡
        (3 * p^e).choose (p^e) [MOD (p^(e+1))^2] := by
  let n := p^(e+1)
  let V : ZMod n := 3 * (∑ i ∈ (Icc 1 n).filter (¬ p ∣ ·), ((i : ZMod n)⁻¹)^2)
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hprod := prime_unit_product hp (e+1) 1 V.val (Nat.zero_lt_succ _) (by simp [n,V])
  simp only [mul_one] at hprod
  have h := lift_zmod (m := p^e) (k := (e+1)*3) hp
  rw [pow_mul, ← pow_succ' p e, hprod] at h
  let red := ZMod.castHom (pow_dvd_pow n (by decide : 2 ≤ 3)) (ZMod (n^2))
  have hred := congrArg red h
  change ((red _ : ZMod (n^2)) = red _) at hred
  simp only [map_mul, map_sub, map_one, map_pow, map_natCast] at hred
  have hzero : (n : ZMod (n^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  change _ = _ * (1 - (n : ZMod (n^2))^2 * _) at hred
  rw [hzero, zero_mul, sub_zero, mul_one] at hred
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hred

private theorem sum_odd_positions {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ i ∈ (Icc 1 (2*m)).filter (¬ 2 ∣ ·), f i = ∑ j ∈ range m, f (2*j+1) := by
  symm
  refine sum_bij (fun j _ => 2*j+1) (fun j hj => ?_) (fun j hj k hk h => by omega)
    (fun i hi => ?_) (fun _ _ => rfl)
  · simp only [mem_range, mem_filter, mem_Icc] at *
    omega
  · obtain ⟨h,hi⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    exact ⟨i/2, mem_range.mpr (by omega), by omega⟩

private theorem dyadic_period {e a : ℕ} (f : ZMod (2^(e+1)) → ZMod (2^(e+1))) :
    ∑ i ∈ (Icc 1 (2^(e+1)*a)).filter (¬ 2 ∣ ·), f (i : ZMod (2^(e+1)))⁻¹ =
      (a : ZMod (2^(e+1))) * ∑ j ∈ range (2^e), f (2*(j : ZMod (2^(e+1)))+1) := by
  let q := 2^(e+1)
  let r := 2^e
  let g (j : ℕ) := f (2*(j : ZMod q)+1)⁻¹
  have hq : q = 2*r := pow_succ' 2 e
  have h2r : 2*(r : ZMod q) = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← hq, ZMod.natCast_self]
  have periodic (a j : ℕ) : g (r*a+j) = g j := by
    dsimp [g]
    push_cast
    congr 2
    linear_combination ((a : ZMod q))*h2r
  have blocks (a : ℕ) : ∑ j ∈ range (r*a), g j = (a : ZMod q) * ∑ j ∈ range r, g j := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp only [periodic, Nat.cast_succ]
      ring
  have hv (i : ℕ) (hi : i ∈ (range q).filter (¬ 2 ∣ ·)) : IsUnit (i : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.zero_lt_succ e)).mpr (mem_filter.mp hi).2
  have hpre (i : ℕ) (hi : i ∈ (range q).filter (¬ 2 ∣ ·)) :
      ((i : ZMod q)⁻¹).val ∈ (range q).filter (¬ 2 ∣ ·) := by
    have : NeZero q := ⟨pow_ne_zero _ (by decide)⟩
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.zero_lt_succ e)).mp
    rw [ZMod.natCast_zmod_val, ← (hv i hi).unit_spec, ZMod.inv_coe_unit]
    exact Units.isUnit _
  have inv_inv (i : ℕ) (hi : i ∈ (range q).filter (¬ 2 ∣ ·)) :
      (((i : ZMod q)⁻¹).val : ZMod q)⁻¹ = i := by
    rw [ZMod.natCast_zmod_val, ← (hv i hi).unit_spec, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv]
  have perm : ∑ i ∈ (range q).filter (¬ 2 ∣ ·), f (i : ZMod q)⁻¹ =
      ∑ i ∈ (range q).filter (¬ 2 ∣ ·), f (i : ZMod q) := by
    refine sum_bij (fun i _ => ((i : ZMod q)⁻¹).val) (fun i hi => hpre i hi)
      (fun i hi j hj hij => ?_) (fun j hj => ?_) (fun _ _ => by rw [ZMod.natCast_zmod_val])
    · have h := congrArg (fun k : ℕ => (k : ZMod q)⁻¹) hij
      change _ = _ at h
      rw [inv_inv _ hi, inv_inv _ hj] at h
      have h' := congrArg ZMod.val h
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1), ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] using h'
    · exact ⟨_, hpre j hj, by rw [inv_inv j hj, ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)]⟩
  have heq : (range q).filter (¬ 2 ∣ ·) = (Icc 1 (2*r)).filter (¬ 2 ∣ ·) := by
    ext i
    simp only [mem_filter, mem_range, mem_Icc, hq]
    omega
  rw [heq, sum_odd_positions, sum_odd_positions] at perm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at perm
  change ∑ i ∈ (Icc 1 (q*a)).filter (¬ 2 ∣ ·), f (i : ZMod q)⁻¹ = _
  rw [show q*a = 2*(r*a) by rw [hq]; ring, sum_odd_positions]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact (blocks a).trans (congrArg ((a : ZMod q)*·) perm)

private theorem dyadic_sum_squares {e a : ℕ} (ha : ¬ 2 ∣ a) :
    let q := 2^(e+1)
    let s := (Icc 1 (q*a)).filter (¬ 2 ∣ ·)
    (∑ i ∈ s, ((i : ZMod q)⁻¹)^2) = ((2^e : ℕ) : ZMod q) := by
  let q := 2^(e+1)
  let r := 2^e
  have hq : q = 2*r := pow_succ' 2 e
  have h2r : 2*(r : ZMod q) = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), ← Nat.cast_mul, ← hq, ZMod.natCast_self]
  have htwo (m : ℕ) : 3 * (∑ j ∈ range m, (2*(j : ZMod q)+1)^2) = 4*(m:ZMod q)^3-m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih, Nat.cast_succ]; ring
  have threeunit : IsUnit (3 : ZMod q) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.zero_lt_succ e) (a:=3)).mpr (by decide)
  have hsum : (∑ j ∈ range r, (2*(j : ZMod q)+1)^2) = (r : ZMod q) := by
    apply threeunit.mul_left_cancel
    linear_combination (htwo r) + (2*(r : ZMod q)^2-2)*h2r
  have haodd : a = 2*(a/2)+1 := by omega
  dsimp only
  rw [dyadic_period (f := fun x => x^2), hsum]
  change (a : ZMod q) * r = (r : ZMod q)
  conv_lhs => rw [haodd]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linear_combination ((a/2 : ℕ) : ZMod q)*h2r

/-- The sum of odd squares supplies the extra factor at the prime two. -/
private theorem dyadic_lift (n : ℕ) (hn : 0 < n) (hd : 2 ∣ n) :
    let e := n.factorization 2
    (3*n).choose n ≡ (3*(n/2)).choose (n/2) * (1+2^(3*e-1)) [MOD (2^e)^3] := by
  let a := n / 2^(n.factorization 2)
  obtain ⟨k,hk⟩ : ∃ k, n.factorization 2 = k+1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.prime_two.factorization_pos_of_dvd hn.ne' hd).ne'
  let q := 2^(k+1)
  let r := 2^k
  have hq : q = 2*r := pow_succ' 2 k
  have ha : ¬2 ∣ a := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hN : q*a = n := by
    change 2^(k+1)*a=n
    rw [← hk]
    exact Nat.ordProj_mul_ordCompl_eq_self n 2
  have hsq := dyadic_sum_squares (e:=k) ha
  have h3sq : 3 * ∑ i ∈ (Icc 1 (q*a)).filter (¬ 2 ∣ ·), ((i : ZMod q)⁻¹)^2 = ((3*r : ℕ) : ZMod q) := by
    rw [hsq, Nat.cast_mul, Nat.cast_ofNat]
  have hprod := prime_unit_product Nat.prime_two (k+1) a (3*r) (by omega) h3sq
  have hdiv : 2*(n/2) = n := Nat.mul_div_cancel' hd
  have hB := lift_zmod (k:=(k+1)*3) (m:=n/2) Nat.prime_two
  rw [pow_mul, hdiv] at hB
  rw [hN] at hprod
  rw [hprod] at hB
  let R := ZMod (q^3)
  have hnull : 2 * (q:R)^2 * r = 0 := by
    have h2r : (q:R) = 2*r := by
      simpa only [map_mul, map_ofNat, Nat.coe_castRingHom] using congrArg (Nat.castRingHom R) hq
    have hq3 : (q:R)^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    linear_combination -(q:R)^2*h2r + hq3
  have hc : ∃ b : ℕ, 3*a^2 + 1 = 2*b := by
    have hoa : a = 2*(a/2)+1 := by omega
    refine ⟨6*(a/2)^2+6*(a/2)+2, ?_⟩
    conv_lhs => rw [hoa]
    ring
  obtain ⟨b,hb⟩ := hc
  have hb' : 3*(a:R)^2 + 1 = 2*b := by
    simpa only [map_add, map_mul, map_one, map_ofNat, map_pow, Nat.coe_castRingHom] using congrArg (Nat.castRingHom R) hb
  have hpow : 2^(3*(k+1)-1) = q^2*r := by
    change 2^(3*(k+1)-1) = (2^(k+1))^2 * 2^k
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hcor : (1:R) - (n:R)^2 * ((3*r : ℕ) : R) = 1 + ((q^2*r : ℕ) : R) := by
    have hn' : (q:R)*a=n := by
      simpa only [map_mul, Nat.coe_castRingHom] using congrArg (Nat.castRingHom R) hN
    have hA : ((3*r : ℕ) : R) = 3 * (r:R) := by
      exact map_mul (Nat.castRingHom R) 3 r
    have hB : ((q^2*r : ℕ) : R) = (q:R)^2 * r := by
      exact (map_mul (Nat.castRingHom R) (q^2) r).trans (congrArg (·*(r:R)) (map_pow (Nat.castRingHom R) q 2))
    rw [← hn', hA, hB]
    linear_combination -((q:R)^2*r)*hb' - (b:R)*hnull
  dsimp only
  rw [hk, hpow, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact hB.trans (congrArg (((3*(n/2)).choose (n/2) : R)*·) hcor)

private theorem modEq_cube_iff {n x y : ℕ} (hn : 0 < n) :
    x ≡ y [MOD n^3] ↔
      ∀ p ∈ n.primeFactors, x ≡ y [MOD (p ^ n.factorization p)^3] := by
  constructor
  · intro h p _
    exact h.of_dvd (pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 3)
  · intro h
    rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast,
      Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    cases k with
    | zero => simp
    | succ k =>
      have hpn : p ∣ n := hp.dvd_of_dvd_pow <|
        (dvd_pow_self p (Nat.succ_ne_zero k)).trans hpk
      have hm := h p (hp.mem_primeFactors hpn hn.ne')
      rw [Nat.modEq_iff_dvd, ← Int.dvd_natAbs, Int.natCast_dvd_natCast] at hm
      apply dvd_trans _ hm
      rw [← pow_mul]
      apply pow_dvd_pow
      have he := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hn.ne')).mp hpk
      simpa [Nat.factorization_pow, mul_comm] using he

/-- Each prime-power component can be evaluated after removing one prime factor. -/
private theorem cofactor_criterion {n : ℕ} (hn : 0 < n) :
    (3*n).choose n ≡ 3 [MOD n^3] ↔ ∀ p ∈ n.primeFactors,
      (3*(n/p)).choose (n/p) * (if p=2 then 1+2^(3*n.factorization p-1) else 1)
        ≡ 3 [MOD (p^n.factorization p)^3] := by
  rw [modEq_cube_iff hn]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hpn
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hd := Nat.dvd_of_mem_primeFactors hpn
  have hlocal : (3*n).choose n ≡
        (3*(n/p)).choose (n/p) * (if p=2 then 1+2^(3*n.factorization p-1) else 1)
          [MOD (p^n.factorization p)^3] := by
    by_cases heq : p=2
    · subst p
      simpa using dyadic_lift n hn hd
    · rw [if_neg heq, mul_one]
      have hpm : p*(n/p) = n := Nat.mul_div_cancel' hd
      have hdiv : p^n.factorization p ∣ p*(n/p) := by rw [hpm]; exact Nat.ordProj_dvd n p
      have h := lift_odd hp (by have := hp.two_le; omega)
        (hp.factorization_pos_of_dvd hn.ne' hd) hdiv
      rwa [hpm] at h
  exact ⟨hlocal.symm.trans, hlocal.trans⟩

private theorem odd_cofactor_cube {n p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpn : p ∣ n) (hc : (3*n).choose n ≡ 3 [MOD n^3]) :
    (3*(n/p^n.factorization p)).choose (n/p^n.factorization p) ≡ 3 [MOD p^3] := by
  let m := n/p^n.factorization p
  have iter (k : ℕ) :
      (3*(p^k*m)).choose (p^k*m) ≡ (3*m).choose m [MOD p^3] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [pow_succ' p k, Nat.mul_assoc p]
      have h := lift_odd (p := p) (e := 1) (m := p^k*m) hp hp3 (by decide)
        (by rw [pow_one]; exact dvd_mul_right ..)
      exact (by simpa only [pow_one] using h : _ ≡ _ [MOD p^3]).trans ih
  have h := iter (n.factorization p)
  rw [show p^n.factorization p*m = n from Nat.ordProj_mul_ordCompl_eq_self n p] at h
  exact h.symm.trans (hc.of_dvd (pow_dvd_pow_of_dvd hpn 3))

private theorem small_cofactor {p m : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpm : ¬ p ∣ m) (hlo : 2 ≤ m) (hhi : m ≤ 11) :
    ¬ Nat.choose (3*m) m ≡ 3 [MOD p^3] := by
  let v (a : ℕ) := (3*a).factorial / (a.factorial * (2*a).factorial) - 3
  have heq : (3*m).choose m - 3 = v m := by
    rw [Nat.choose_eq_factorial_div_factorial (by omega)]
    change (3*m).factorial / (m.factorial * (3*m-m).factorial) - 3 =
      (3*m).factorial / (m.factorial * (2*m).factorial) - 3
    rw [show 3*m-m=2*m by omega]
  have cert : ∀ j : Fin 10, let a := 2+j.val; let w := v a
      0 < w ∧ w < 600^3 ∧ ∀ r : Fin 600, 2 < r.val → r.val % 2 = 1 → ¬ r.val ∣ a → ¬ r.val^3 ∣ w := by
    dsimp [v]
    decide +kernel
  let j : Fin 10 := ⟨m-2,by omega⟩
  have hj : 2+j.val = m := by dsimp [j]; omega
  have hc := cert j
  dsimp only at hc
  rw [hj] at hc
  intro hm
  have hd : p^3 ∣ v m := by rw [← heq]; exact hm.symm.dvd'
  have hlt : p < 600 := by
    by_contra! hn
    have hb := Nat.le_of_dvd hc.1 hd
    have := Nat.pow_le_pow_left hn 3
    omega
  exact hc.2.2 ⟨p,hlt⟩ hp2 (hp.eq_two_or_odd.resolve_left (by omega)) hpm hd

/-- Telescope the one-step congruences at a fixed modulus. -/
private theorem stabilize_scale {p d s j k : ℕ}
    (hstep : ∀ e : ℕ, Nat.choose (3 * p^(e+1)) (p^(e+1)) ≡
      Nat.choose (3 * p^e) (p^e) [MOD (p^(e+1))^d])
    (hjk : j ≤ k) (hs : s ≤ (j+1)*d) :
    Nat.choose (3 * p^k) (p^k) ≡ Nat.choose (3 * p^j) (p^j) [MOD p^s] := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ e he ih =>
    apply Nat.ModEq.trans _ ih
    apply (hstep e).of_dvd
    rw [← pow_mul]
    exact pow_dvd_pow p (hs.trans (Nat.mul_le_mul_right d (by omega)))

private theorem reject_proper_prime_powers
    (hnosix : ∀ p : ℕ, p.Prime → 5 ≤ p →
      ¬ Nat.choose (3*p) p ≡ 3 [MOD p^6])
    (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    ¬ Nat.choose (3 * p^k) (p^k) ≡ 3 [MOD (p^k)^3] := by
  intro h
  have h6 := h.of_dvd (show p ^ 6 ∣ (p^k)^3 by
    rw [← pow_mul]; exact pow_dvd_pow p (by omega))
  by_cases h5 : 5 ≤ p
  · have hc := stabilize_scale (p := p) (d := 3) (s := 6) (j := 1)
      (fun e => primePowerCube p e hp h5) (by omega : 1 ≤ k) (by decide)
    exact hnosix p hp h5 (by simpa using hc.symm.trans h6)
  have hcases : p = 2 ∨ p = 3 := by
    interval_cases p <;> norm_num at *
  rcases hcases with rfl | rfl
  · have hc := stabilize_scale (p := 2) (d := 2) (s := 3) (j := 1)
      (fun e => primePowerSquare 2 e hp) (by omega : 1 ≤ k) (by decide)
    have hbad := hc.symm.trans (h6.of_dvd (show 2^3 ∣ 2^6 by decide))
    exact (by decide : ¬ Nat.choose (3 * 2^1) (2^1) ≡ 3 [MOD 2^3]) hbad
  · have hc := stabilize_scale (p := 3) (d := 2) (s := 6) (j := 2)
      (fun e => primePowerSquare 3 e hp) hk (by decide)
    exact (by decide : ¬ Nat.choose (3 * 3^2) (3^2) ≡ 3 [MOD 3^6]) (hc.symm.trans h6)

private theorem choose_three_succ (t : ℕ) :
    (3*(t+1)).choose (t+1) = 3 * (3*t+2).choose t := by
  have he := Nat.add_one_mul_choose_eq (3*t+2) t
  rw [show 3*t+2+1=3*(t+1) by omega] at he
  exact Nat.eq_of_mul_eq_mul_right (show 0 < t+1 by omega) (by rw [← he]; ring)

private theorem choose_three_zero (t : ℕ) (ht : 0 < t) :
    (3*t).choose t ≡ 0 [MOD 3] := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [choose_three_succ, Nat.modEq_zero_iff_dvd]
  exact dvd_mul_right ..

/-- The exceptional digit 1 leads to a second Lucas state, with residues only 0 and 1. -/
private theorem lucas_aux (t : ℕ) :
    (3*t+1).choose t ≡ 0 [MOD 3] ∨ (3*t+1).choose t ≡ 1 [MOD 3] := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have ht : (3*t+1).choose t ≡ (1 : ℕ).choose (t%3) * t.choose (t/3) [MOD 3] := by
      have z := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=3) (n:=3*t+1) (k:=t)
      rwa [show (3*t+1)%3=1 by omega, show (3*t+1)/3=t by omega] at z
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h0 | h1 | h2
    · by_cases h : t = 0
      · subst t; right; decide
      rw [h0, Nat.choose_zero_right, one_mul] at ht
      left
      apply ht.trans
      have he : t = 3*(t/3) := by omega
      nth_rw 1 [he]
      exact choose_three_zero (t/3) (by omega)
    · rw [h1, Nat.choose_self, one_mul] at ht
      have hn : t = 3*(t/3)+1 := by omega
      have hv := ih (t/3) (by omega)
      rw [← hn] at hv
      exact hv.imp ht.trans ht.trans
    · left
      rw [h2, Nat.choose_eq_zero_of_lt (by decide : 1 < 2), zero_mul] at ht
      exact ht

/-- The Lucas state with trailing digit 2 accepts only strings consisting entirely of 2s. -/
private theorem all_twos (t : ℕ) (h : (3*t+2).choose t ≡ 1 [MOD 3]) :
    ∃ k : ℕ, t+1 = 3^k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have z := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=3) (n:=3*t+2) (k:=t)
    rw [show (3*t+2)%3=2 by omega, show (3*t+2)/3=t by omega] at z
    have hz := z.symm.trans h
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h0 | h1 | h2
    · by_cases ht : t=0
      · exact ⟨0, by simp [ht]⟩
      rw [h0, Nat.choose_zero_right, one_mul] at hz
      have he : t = 3*(t/3) := by omega
      have hv := choose_three_zero (t/3) (by omega)
      rw [← he] at hv
      exact ((by decide : ¬ 0 ≡ 1 [MOD 3]) (hv.symm.trans hz)).elim
    · rw [h1, Nat.choose_one_right] at hz
      have he : t = 3*(t/3)+1 := by omega
      have hv := lucas_aux (t/3)
      rw [← he] at hv
      rcases hv with hv | hv
      · exact ((by decide : ¬ 2 * 0 ≡ 1 [MOD 3]) ((hv.mul_left 2).symm.trans hz)).elim
      · exact ((by decide : ¬ 2 * 1 ≡ 1 [MOD 3]) ((hv.mul_left 2).symm.trans hz)).elim
    · rw [h2, Nat.choose_self, one_mul] at hz
      have he : t = 3*(t/3)+2 := by omega
      have hv : (3*(t/3)+2).choose (t/3) ≡ 1 [MOD 3] := by rwa [← he]
      obtain ⟨k,hk⟩ := ih (t/3) (by omega) hv
      exact ⟨k+1, by rw [pow_succ', ← hk]; omega⟩

private theorem three_shift (k : ℕ) :
    (3*3^(k+1)).choose (3^(k+1)) ≡ (3*3^k).choose (3^k) [MOD (3^(k+1))^3] := by
  have hd : 3^(k+1) ∣ 3*3^k := by rw [pow_succ']
  have h := lift_odd (m:=3^k) Nat.prime_three (by decide) (Nat.zero_lt_succ k) hd
  rw [pow_succ' 3 k]
  rw [pow_succ' 3 k] at h
  exact h

/-- A base-three test independent of any prime factorization hypothesis. -/
theorem mod_nine_iff {n : ℕ} (hn : 0 < n) :
    (3*n).choose n ≡ 3 [MOD 9] ↔ ∃ k : ℕ, n = 3^k := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [choose_three_succ] at h
    exact all_twos t (Nat.ModEq.mul_left_cancel' (c:=3) (m:=3) (by decide) h)
  · rintro ⟨k,rfl⟩
    exact (stabilize_scale (p:=3) (d:=3) (s:=2) (j:=0) three_shift (Nat.zero_le k) (by decide)).trans
      (by decide : (3*3^0).choose (3^0) ≡ 3 [MOD 3^2])

/-- The original cubic test accepts exactly one positive multiple of three. -/
theorem multiples_of_three {n : ℕ} (hn : 0 < n) (hd : 3 ∣ n) :
    (3*n).choose n ≡ 3 [MOD n^3] ↔ n=3 := by
  constructor
  · intro h
    have h9 := h.of_dvd ((by decide : 9 ∣ 3^3).trans (pow_dvd_pow_of_dvd hd 3))
    obtain ⟨k,rfl⟩ := (mod_nine_iff hn).mp h9
    by_cases hk : 2 ≤ k
    · have he : (3*3^k).choose (3^k) ≡ 84 [MOD 3^6] := by
        exact (stabilize_scale (p:=3) (d:=3) (s:=6) (j:=2) three_shift hk (by decide)).trans
          (by decide : (3*3^2).choose (3^2) ≡ 84 [MOD 3^6])
      have h6 := h.of_dvd (show 3^6 ∣ (3^k)^3 by rw [← pow_mul]; exact pow_dvd_pow 3 (by omega))
      exact ((by decide : ¬ 84 ≡ 3 [MOD 3^6]) (he.symm.trans h6)).elim
    interval_cases k <;> norm_num at *
  · rintro rfl; decide

/-- Multiplication by p² in Z/(p⁶) detects vanishing in Z/(p⁴). -/
private theorem shift_two {p : ℕ} (hp : p.Prime) (x : ZMod (p^6)) :
    (p : ZMod (p^6))^2*x = 0 ↔
      ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 6)) (ZMod (p^4)) x = 0 := by
  have : NeZero (p^6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have aux (y : ℕ) : p^6 ∣ p^2*y ↔ p^4 ∣ y := by
    rw [show p^6=p^2*p^4 from pow_add p 2 4]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _), mul_dvd_mul_left _⟩
  exact aux x.val

/-- Multiply each factor by its reflection. This formula contains no division by p. -/
private theorem paired_product {p : ℕ} (hp : p.Prime) :
    (((3*p).choose p : ℕ) : ZMod (p^6))^2 = 9 *
      ∏ i ∈ Ico 1 p, (1 + 2*(3*(p : ZMod (p^6))^2)*
        (Ring.inverse (i : ZMod (p^6)) * Ring.inverse ((p-i : ℕ) : ZMod (p^6)))) := by
  let R := ZMod (p^6)
  let u (i : ℕ) := Ring.inverse (i : R)
  let f (i : ℕ) := 1 + 2*(p:R)*u i
  let s := Ico 1 p
  have hs : (Icc 1 p).filter (¬ p ∣ ·) = s := by
    ext i
    simp only [s,mem_filter,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨a,lt_of_le_of_ne b (fun h => c (h ▸ dvd_refl p))⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a,b.le⟩,fun h => b.not_ge (Nat.le_of_dvd a h)⟩
  have hB : (((3*p).choose p : ℕ) : R) = 3 * ∏ i ∈ s, f i := by
    have h := lift_zmod (m:=1) (k:=6) hp
    simpa only [mul_one, Nat.choose_one_right, Nat.cast_ofNat, hs, f, u] using h
  have refl (i : ℕ) (hi : i ∈ s) : p-i ∈ s := by
    rw [mem_Ico] at hi ⊢; omega
  have inv (i : ℕ) (hi : i ∈ s) : p-(p-i)=i := Nat.sub_sub_self (mem_Ico.mp hi).2.le
  have perm : (∏ i ∈ s, f i) = ∏ i ∈ s, f (p-i) := by
    symm
    exact prod_bij' (fun i _ => p-i) (fun i _ => p-i) refl refl inv inv (fun _ _ => rfl)
  have unit (i : ℕ) (hi : i ∈ s) : (i:R)*u i = 1 := by
    apply Ring.mul_inverse_cancel
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (fun h => (mem_Ico.mp hi).2.not_ge (Nat.le_of_dvd (mem_Ico.mp hi).1 h))
  rw [hB,mul_pow, sq (∏ i ∈ s, f i)]
  conv_lhs => rhs; rhs; rw [perm]
  rw [← Finset.prod_mul_distrib, show (3:R)^2=9 by norm_num]
  congr 1
  apply prod_congr rfl
  intro i hi
  have ha : (i:R) + ((p-i : ℕ) : R) = (p:R) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le (mem_Ico.mp hi).2.le]
  have hu : u i + u (p-i) = (p:R)*u i*u (p-i) := by
    rw [← ha]
    linear_combination -(u (p-i)) * unit i hi - (u i)*unit (p-i) (refl i hi)
  change f i * f (p-i) = 1 + 2*(3*(p:R)^2)*(u i*u (p-i))
  dsimp only [f]
  linear_combination 2*(p:R)*hu

/-- A second order expansion after reflection. The last factor is a unit. -/
private theorem paired_expansion {R : Type*} [CommRing R] {t : R} (ht : t^3=0)
    (s : Finset ℕ) (u : ℕ → R) :
    9 * (∏ i ∈ s, (1 + 2*(3*t)*u i)) - 9 =
      54 * (t * ((∑ i ∈ s, u i) - 3*t*(∑ i ∈ s, (u i)^2))) * (1+3*t*(∑ i ∈ s, u i)) := by
  rw [prod_to_second_order (show (3*t)^3=0 by rw [mul_pow, ht, mul_zero])]
  linear_combination 486*(∑ i ∈ s, u i)*(∑ i ∈ s, (u i)^2)*ht

/-- The p⁶ binomial obstruction is equivalent to a single nontrivial p⁴ sum test. -/
theorem paired_criterion {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (3*p).choose p ≡ 3 [MOD p^6] ↔
      (∑ i ∈ Ico 1 p, let w := (i : ZMod (p^4))⁻¹ * ((p-i : ℕ) : ZMod (p^4))⁻¹; w - 3*(p : ZMod (p^4))^2*w^2) = 0 := by
  let R := ZMod (p^6)
  let B := (3*p).choose p
  let t := (p:R)^2
  let s := Ico 1 p
  let u (i : ℕ) := Ring.inverse (i:R) * Ring.inverse ((p-i : ℕ):R)
  let S := ∑ i ∈ s, u i
  let V := ∑ i ∈ s, u i ^ 2
  let D := S - 3*t*V
  let red := ZMod.castHom (pow_dvd_pow p (by decide : 4 ≤ 6)) (ZMod (p^4))
  have ht : t^3=0 := by
    dsimp only [t]
    rw [← pow_mul, show 2*3=6 by decide, ← Nat.cast_pow, ZMod.natCast_self]
  have hu : IsUnit (1+3*t*S) := by
    apply IsNilpotent.isUnit_one_add
    exact ⟨3, by rw [mul_pow, mul_pow, ht, mul_zero, zero_mul]⟩
  have h2 : ¬p ∣ 2 := fun h => (by omega : 2 < p).not_ge (Nat.le_of_dvd (by decide) h)
  have h3 : ¬p ∣ 3 := fun h => (by omega : 3 < p).not_ge (Nat.le_of_dvd (by decide) h)
  have h6 : ¬p ∣ 6 := by
    rw [show (6:ℕ)=2*3 by decide, hp.dvd_mul]; exact not_or.mpr ⟨h2,h3⟩
  have h54 : IsUnit (54 : R) := by
    have h54' : ¬p ∣ 54 := by
      rw [show (54:ℕ)=2*3^3 by decide, hp.dvd_mul]
      exact not_or.mpr ⟨h2,fun h => h3 (hp.dvd_of_dvd_pow h)⟩
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr h54'
  have hB3 : B ≡ 3 [MOD p^3] := by simpa [B] using primePowerCube p 0 hp h5
  have hB : IsUnit ((B : R)+3) := by
    have hnd : ¬p ∣ B + 3 := fun h => h6 (((hB3.add_right 3).dvd_iff (dvd_pow_self p (by decide : 3 ≠ 0))).mp h)
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr hnd
  have hx : ((B:R)-3)*((B:R)+3) = 54*(t*D)*(1+3*t*S) := by
    rw [show ((B:R)-3)*((B:R)+3) = (B:R)^2-9 by ring, paired_product hp]
    exact paired_expansion ht s u
  have hzero : (B:R) = 3 ↔ t*D=0 := by
    constructor
    · intro h
      apply h54.mul_left_cancel
      apply hu.mul_right_cancel
      rw [← hx, h, sub_self, zero_mul, mul_zero, zero_mul]
    · intro h
      apply sub_eq_zero.mp
      apply hB.mul_right_cancel
      rw [hx, h, mul_zero, zero_mul, zero_mul]
  have hinv (i : ℕ) (hi : i ∈ s) : red (Ring.inverse (i:R)) = (i : ZMod (p^4))⁻¹ := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    have hnd : ¬p ∣ i := fun h => b.not_ge (Nat.le_of_dvd a h)
    have e := congrArg red (Ring.mul_inverse_cancel _
      ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr hnd))
    rw [map_mul, map_natCast, map_one] at e
    have cop := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 4
    apply ((ZMod.isUnit_iff_coprime _ _).mpr cop).mul_left_cancel
    rw [e,ZMod.coe_mul_inv_eq_one _ cop]
  have hsum : red D = (∑ i ∈ Ico 1 p, let w := (i : ZMod (p^4))⁻¹ * ((p-i : ℕ) : ZMod (p^4))⁻¹; w - 3*(p : ZMod (p^4))^2*w^2) := by
    change red (S-3*t*V) = _
    dsimp only [S,V,t]
    rw [map_sub, map_mul, map_mul, map_ofNat, map_pow, map_natCast, map_sum, map_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : p-i ∈ s := by rw [mem_Ico] at hi ⊢; omega
    dsimp only [u]
    rw [map_pow, map_mul, hinv i hi, hinv (p-i) hi']
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_ofNat, hzero, shift_two hp, hsum]

/-- A cubic hit at a smaller index forces a strict upper bound on the possible prime. -/
theorem cofactor_bound {p m : ℕ} (hm : 3 ≤ m)
    (hit : (3*m).choose m ≡ 3 [MOD p^3]) : p < 2^m := by
  have hl := Nat.choose_le_choose m (show m+1 ≤ 3*m by omega)
  rw [Nat.choose_succ_self_right] at hl
  have hlt : 3 < (3*m).choose m := by omega
  have hmax := Nat.choose_lt_two_pow (3*m) m (by omega)
  rw [show (2:ℕ)^(3*m) = (2^m)^3 by rw [← pow_mul, mul_comm 3 m]] at hmax
  have hmin := hit.symm.add_le_of_lt hlt
  by_contra! hbad
  have := Nat.pow_le_pow_left hbad 3
  omega

/-- A mixed hit must have no carries at each prime divisor once 3 has been removed. -/
theorem no_carries {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (h3 : ¬3 ∣ n)
    (hc : (3*n).choose n ≡ 3 [MOD n^3]) :
    ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i =>
       p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0 := by
  have hnd : ¬p ∣ (3*n).choose n := by
    intro h
    have hdiv := (hc.dvd_iff (hd.trans (dvd_pow_self n (by decide : 3 ≠ 0)))).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
    exact h3 (he ▸ hd)
  have h := Nat.factorization_choose hp (show n ≤ 3*n by omega) (Nat.lt_succ_self _)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, show 3*n-n=2*n by omega] at h
  exact h.symm

/-- A finite certificate at the smaller index covers all powers of small primes. -/
theorem below_128 {p : ℕ} (h5 : 5 ≤ p) (h : p < 128) :
    ¬(3*p).choose p ≡ 3 [MOD p^6] := by
  have cert : ∀ i : Fin 123, let m := i.val + 5;
      ¬ (3*m).factorial / (m.factorial * (3*m-m).factorial) ≡ 3 [MOD m^6] := by
    decide +kernel
  have ht := cert ⟨p-5,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel h5] at ht
  rw [Nat.choose_eq_factorial_div_factorial (by omega : p ≤ 3*p)]
  exact ht

/-- The prime-power branch in terms of one sum with two fewer powers of p. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 128 ≤ p →
    (∑ i ∈ Ico 1 p, let w := (i : ZMod (p^4))⁻¹ * ((p-i : ℕ) : ZMod (p^4))⁻¹; w - 3*(p : ZMod (p^4))^2*w^2) ≠ 0

/-- The remaining simultaneous tests involve only smaller binomial indices. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → n.primeFactors.Nontrivial → ¬3 ∣ n →
    (∀ p ∈ n.primeFactors, ((Ico 1 (Nat.log p (3*n)+1)).filter (fun i =>
       p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0) →
    (∀ p ∈ n.primeFactors, 2 < p →
      let m := n / p^n.factorization p
      11 < m ∧ p < 2^m ∧ (3*m).choose m ≡ 3 [MOD p^3]) →
    ∃ p ∈ n.primeFactors,
      ¬ (3*(n/p)).choose (n/p) * (if p=2 then 1+2^(3*n.factorization p-1) else 1)
          ≡ 3 [MOD (p^n.factorization p)^3]

/-- The sum condition is both necessary and sufficient for all proper prime powers. -/
theorem primePower_criterion : H1 ↔ ∀ p k : ℕ, p.Prime → 2 ≤ k →
    ¬ (3*p^k).choose (p^k) ≡ 3 [MOD (p^k)^3] := by
  constructor
  · intro h
    apply reject_proper_prime_powers
    intro p hp hp5 ht
    by_cases hsmall : p < 128
    · exact below_128 hp5 hsmall ht
    exact h p hp (by omega) ((paired_criterion hp hp5).mp ht)
  · intro hexcl p hp hp128 hsum
    have hp5 : 5 ≤ p := by omega
    apply hexcl p 2 hp (by decide)
    have h : (3*p^2).choose (p^2) ≡ (3*p).choose p [MOD (p^2)^3] := by
      simpa only [pow_one] using primePowerCube p 1 hp hp5
    apply h.trans
    rw [← pow_mul]
    exact (paired_criterion hp hp5).mpr hsum

/-- A prime square is already a witness whenever the proposed sum vanishes. -/
theorem necessary (full : type_of% @OMA.S_oeis_a005809.main) : H1 ∧ H2 := by
  constructor
  · apply primePower_criterion.mpr
    intro p k hp hk h
    have ht : 1 < p^k := one_lt_pow₀ hp.one_lt (by omega)
    exact Nat.Prime.not_prime_pow hk ((full _ ht).mp h).1
  · intro n hn hm _ _ _
    by_contra! hall
    have h := (cofactor_criterion (by omega : 0 < n)).mpr hall
    have hp := ((full n hn).mp h).1
    exact (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mpr hm hp.prime.isPrimePow

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005809.main := by
  intro h1 h2 n hn
  constructor
  · intro hc
    by_cases hpow : IsPrimePow n
    · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
      by_cases hk2 : 2 ≤ k
      · exact (primePower_criterion.mp h1 p k hp hk2 hc).elim
      have hk1 : k = 1 := by omega
      subst k
      simp only [pow_one] at hc ⊢
      refine ⟨hp,hp.mod_two_eq_one_iff_ne_two.mpr ?_⟩
      rintro rfl
      exact (by decide : ¬ (3*2).choose 2 ≡ 3 [MOD 2^3]) hc
    · have hmix := (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hpow
      have h3 : ¬3 ∣ n := by
        intro hd
        have he := (multiples_of_three (by omega) hd).mp hc
        exact hpow (he.symm ▸ Nat.prime_three.prime.isPrimePow)
      have hcarry := fun p (hpn : p ∈ n.primeFactors) =>
        no_carries (Nat.prime_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpn) h3 hc
      have admissible (p : ℕ) (hpn : p ∈ n.primeFactors) (hp2 : 2 < p) :
          let m := n / p^n.factorization p
          11 < m ∧ p < 2^m ∧ (3*m).choose m ≡ 3 [MOD p^3] := by
        let m := n / p^n.factorization p
        have hp := Nat.prime_of_mem_primeFactors hpn
        have hd := Nat.dvd_of_mem_primeFactors hpn
        have hco := odd_cofactor_cube hp hp2 hd hc
        have hm : 1 < m := by
          have hmpos : 0 < m := Nat.ordCompl_pos p (by omega : n ≠ 0)
          by_contra! hsmall
          have hm1 : m = 1 := by omega
          apply hpow
          refine (isPrimePow_nat_iff n).mpr ⟨p, n.factorization p, hp,
            hp.factorization_pos_of_dvd (by omega) hd, ?_⟩
          have h : p^n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
          simpa only [hm1, mul_one] using h
        have hm11 : 11 < m := by
          by_contra! hsmall
          exact small_cofactor hp hp2 (Nat.not_dvd_ordCompl hp (by omega)) hm hsmall hco
        exact ⟨hm11, cofactor_bound (by omega) hco, hco⟩
      obtain ⟨p,hp,hfail⟩ := h2 n hn hmix h3 hcarry admissible
      exact (hfail ((cofactor_criterion (by omega)).mp hc p hp)).elim
  · rintro ⟨hp, ho⟩
    by_cases h5 : 5 ≤ n
    · simpa using primePowerCube n 0 hp h5
    have h3 : n = 3 := by interval_cases n <;> norm_num at *
    subst n
    decide

end OMA.R_oeis_a005809_R3
