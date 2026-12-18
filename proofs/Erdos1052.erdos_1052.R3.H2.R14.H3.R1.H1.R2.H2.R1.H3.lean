import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2_H2_R1
import Mathlib

/-!
# Smooth integers at distance two

Write `(x - 1) * (x + 1) = d * y^2` with squarefree `d` and set
`c = gcd y (primorial B)`. Then `(x, y/c)` is fundamental for the coefficient
`d * c^2`, by the square-divisibility case of Størmer's criterion. Both `d`
and `c` divide the primorial, so only finitely many coefficients occur.

Størmer's criterion is described in D. H. Lehmer, *On a problem of Størmer* (1964), §1.
-/

namespace OMA.SmoothGapTwo

open Pell

/-- The multiplier of the second coordinate when a Pell solution is raised to a power. -/
private def yMultiplier {d : ℤ} (u : Solution₁ d) : ℕ → ℤ
  | 0 => 0
  | n + 1 => (u ^ n).x + u.x * yMultiplier u n

private theorem y_pow_eq_mul {d : ℤ} (u : Solution₁ d) (n : ℕ) :
    (u ^ n).y = u.y * yMultiplier u n := by
  induction n with
  | zero => simp [yMultiplier]
  | succ n ih =>
    rw [pow_succ, Solution₁.y_mul, ih, yMultiplier]
    ring

private theorem x_pow_modEq {d m : ℤ} (u : Solution₁ d) (hm : m ∣ d) (n : ℕ) :
    (u ^ n).x ≡ u.x ^ n [ZMOD m] := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzero : d * ((u ^ n).y * u.y) ≡ 0 [ZMOD m] :=
      Int.modEq_zero_iff_dvd.mpr (hm.trans (dvd_mul_right _ _))
    simpa only [pow_succ u n, pow_succ u.x n, Solution₁.x_mul, add_zero] using
      (ih.mul_right u.x).add hzero

private theorem yMultiplier_modEq {d m : ℤ} (u : Solution₁ d) (hm : m ∣ d) (n : ℕ) :
    yMultiplier u (n + 1) ≡ ((n : ℤ) + 1) * u.x ^ n [ZMOD m] := by
  induction n with
  | zero => simp [yMultiplier]
  | succ n ih =>
    have h := (x_pow_modEq u hm (n + 1)).add (ih.mul_left u.x)
    rw [yMultiplier]
    convert h using 1
    push_cast
    rw [pow_succ]
    ring

private theorem lt_yMultiplier {d : ℤ} (u : Solution₁ d) (hx : 1 < u.x)
    {n : ℕ} (hn : 2 ≤ n) : (n : ℤ) < yMultiplier u n := by
  have hxpow (k : ℕ) : 1 ≤ (u ^ k).x := by
    have := Solution₁.x_pow_pos (zero_lt_one.trans hx) k
    omega
  have hle (k : ℕ) : (k : ℤ) ≤ yMultiplier u k := by
    induction k with
    | zero => simp [yMultiplier]
    | succ k ih =>
      have hnonneg : 0 ≤ yMultiplier u k := (Int.natCast_nonneg k).trans ih
      have hmul := le_mul_of_one_le_left hnonneg hx.le
      rw [yMultiplier, Nat.cast_succ]
      linarith [hxpow k]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hk : (0 : ℤ) < (k : ℤ) := by omega
  have hmul := lt_mul_of_one_lt_left (hk.trans_le (hle k)) hx
  rw [yMultiplier, Nat.cast_succ]
  linarith [hle k, hxpow k]

/-- A Pell solution is fundamental if each prime dividing its second coordinate
has its square dividing the coefficient. -/
private theorem isFundamental_of_sq_dvd {d : ℤ} (u : Solution₁ d)
    (hx : 1 < u.x) (hy : 0 < u.y)
    (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ^ 2 ∣ d) :
    IsFundamental u := by
  obtain ⟨v, hv⟩ := IsFundamental.exists_of_not_isSquare
    (u.d_pos_of_one_lt_x hx) (u.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n, hn⟩ := hv.eq_pow_of_nonneg (zero_lt_one.trans hx) hy.le
  by_contra hfund
  have hn1 : n ≠ 1 := by
    intro h
    apply hfund
    rwa [hn, h, pow_one]
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  let c := yMultiplier v p
  have hlt : (p : ℤ) < c := lt_yMultiplier v hv.1 hp.two_le
  have hcy : c ∣ u.y := by
    obtain ⟨k, hk⟩ := hpn
    calc
      c ∣ (v ^ p).y := by
        rw [y_pow_eq_mul]
        exact dvd_mul_left _ _
      _ ∣ u.y := by
        rw [hn, hk, pow_mul, y_pow_eq_mul (v ^ p) k]
        exact dvd_mul_right _ _
  have hmod (m : ℤ) (hm : m ∣ d) : c ≡ (p : ℤ) * v.x ^ j [ZMOD m] := by
    simpa only [c, hj, Nat.cast_succ] using yMultiplier_modEq v hm j
  have hnot_x (q : ℕ) (hq : q.Prime) (hqd : (q : ℤ) ∣ d) :
      ¬ (q : ℤ) ∣ v.x ^ j := by
    intro hqpow
    have hq' := Nat.prime_iff_prime_int.mp hq
    have hqx := hq'.dvd_of_dvd_pow hqpow
    have hone : (q : ℤ) ∣ 1 := by
      rw [← v.prop]
      exact dvd_sub (dvd_pow hqx (by decide : 2 ≠ 0)) (hqd.trans (dvd_mul_right _ _))
    exact hq'.not_dvd_one hone
  -- Each prime divisor of c equals p, and the congruence modulo p² bounds its exponent by one.
  have hsole {q : ℕ} (hq : q.Prime) (hqc : q ∣ c.natAbs) : q = p := by
    have hqc' := Int.natCast_dvd.mpr hqc
    have hqd := (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans (hs q hq (hqc'.trans hcy))
    have hqprod := (hmod _ hqd).dvd_iff.mp hqc'
    have hqp : (q : ℤ) ∣ (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hqprod).resolve_right (hnot_x q hq hqd)
    exact (Nat.dvd_prime_two_le hp hq.two_le).mp (by exact_mod_cast hqp)
  have hnotsq (h : p ^ 2 ∣ c.natAbs) : False := by
    have h' : (p : ℤ) ^ 2 ∣ c := by simpa only [Nat.cast_pow] using Int.natCast_dvd.mpr h
    have hpd := hs p hp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (h'.trans hcy))
    have hpprod := (hmod _ hpd).dvd_iff.mp h'
    rw [pow_two] at hpprod
    have hpnonzero : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact hnot_x p hp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hpd)
      ((mul_dvd_mul_iff_left hpnonzero).mp hpprod)
  have hcast : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (by omega)
  have hc_lt : p < c.natAbs := by
    rw [← hcast] at hlt
    exact_mod_cast hlt
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (show c.natAbs ≠ 0 by omega) hsole
  have he : 2 ≤ c.natAbs.primeFactorsList.length := by
    by_contra! h
    have hle := Nat.pow_le_pow_right hp.pos (show c.natAbs.primeFactorsList.length ≤ 1 by omega)
    rw [← hpow, pow_one] at hle
    omega
  apply hnotsq
  rw [hpow]
  exact pow_dvd_pow p he

private theorem pell_witness (B x : ℕ) (hx : 2 ≤ x)
    (hleft : ∀ q ∈ (x - 1).primeFactors, q ≤ B)
    (hright : ∀ q ∈ (x + 1).primeFactors, q ≤ B) :
    ∃ D ≤ primorial B ^ 3, ∃ u : Solution₁ (D : ℤ), IsFundamental u ∧ u.x = (x : ℤ) := by
  let a := (x - 1) * (x + 1)
  have ha : 0 < a := Nat.mul_pos (by omega) (by omega)
  have hs (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) : p ≤ B := by
    rcases hp.dvd_mul.mp hpa with h | h
    · exact hleft p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)
    · exact hright p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)
  obtain ⟨d, y, -, hy, hsplit, hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hda : d ∣ a := hsplit ▸ dvd_mul_left d (y ^ 2)
  have hya : y ∣ a := by
    rw [← hsplit]
    exact (dvd_pow_self y (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have hdp : d ∣ primorial B := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.prod_primeFactors_dvd_iff (primorial_ne_zero B),
      primeFactors_primorial]
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hs p hprime ((Nat.dvd_of_mem_primeFactors hp).trans hda), hprime⟩
  let c := y.gcd (primorial B)
  obtain ⟨z, hz⟩ : c ∣ y := Nat.gcd_dvd_left _ _
  have hzpos : 0 < z := by
    by_contra! h
    rw [show z = 0 by omega, mul_zero] at hz
    omega
  let D := d * c ^ 2
  have hD : D ≤ primorial B ^ 3 := by
    have hdle := Nat.le_of_dvd (primorial_pos B) hdp
    have hcle := Nat.le_of_dvd (primorial_pos B) (Nat.gcd_dvd_right y (primorial B))
    calc
      D ≤ primorial B * primorial B ^ 2 := Nat.mul_le_mul hdle (Nat.pow_le_pow_left hcle 2)
      _ = primorial B ^ 3 := by ring
  have hsplitZ : (y : ℤ) ^ 2 * (d : ℤ) = ((x : ℤ) - 1) * ((x : ℤ) + 1) := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hsplit
    simpa [a, Nat.cast_sub (show 1 ≤ x by omega)] using h
  have hzZ : (y : ℤ) = (c : ℤ) * (z : ℤ) := by exact_mod_cast hz
  have hPell : (x : ℤ) ^ 2 - (D : ℤ) * (z : ℤ) ^ 2 = 1 := by
    rw [hzZ] at hsplitZ
    simp only [D, Nat.cast_mul, Nat.cast_pow]
    linear_combination -hsplitZ
  let u := Solution₁.mk (x : ℤ) (z : ℤ) hPell
  refine ⟨D, hD, u, isFundamental_of_sq_dvd u ?_ ?_ ?_, rfl⟩
  · change 1 < (x : ℤ)
    exact_mod_cast (show 1 < x by omega)
  · change 0 < (z : ℤ)
    exact_mod_cast hzpos
  · intro p hp hpu
    change (p : ℤ) ∣ (z : ℤ) at hpu
    have hpz : p ∣ z := by exact_mod_cast hpu
    have hpy : p ∣ y := hz ▸ dvd_mul_of_dvd_right hpz c
    have hpc : p ∣ c := Nat.dvd_gcd hpy (hp.dvd_primorial_iff.mpr (hs p hp (hpy.trans hya)))
    have hpD : p ^ 2 ∣ D := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpc 2) d
    exact_mod_cast hpD

private theorem fundamental_x_bound (D : ℕ) :
    ∃ M : ℕ, ∀ u : Solution₁ (D : ℤ), IsFundamental u → u.x ≤ (M : ℤ) := by
  by_cases h : ∃ u : Solution₁ (D : ℤ), IsFundamental u
  · obtain ⟨u, hu⟩ := h
    refine ⟨u.x.natAbs, fun v hv => ?_⟩
    rw [hv.subsingleton hu]
    exact Int.le_natAbs
  · exact ⟨0, fun u hu => (h ⟨u, hu⟩).elim⟩

end OMA.SmoothGapTwo

open OMA.SmoothGapTwo in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2_H2_R1.H3 := by
  intro B
  classical
  choose M hM using fundamental_x_bound
  refine ⟨(Finset.range (primorial B ^ 3 + 1)).sup M, ?_⟩
  intro x hx hleft hright
  obtain ⟨D, hD, u, hu, hux⟩ := pell_witness B x hx hleft hright
  have hxM := hM D u hu
  rw [hux] at hxM
  exact (Int.ofNat_le.mp hxM).trans (Finset.le_sup (f := M) (Finset.mem_range_succ_iff.mpr hD))
