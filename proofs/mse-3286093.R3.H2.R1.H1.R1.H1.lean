import OMAReductions.R_mse_3286093_R3_H2_R1_H1_R1

-- Credit: @Zac0dev

/-!
2-adic valuation proof of the even case of the diagonal Leyland equation
`2 * a ^ a = m ^ n + n ^ m` with `2 ≤ m < a < n`, `Even m`, `Even n`.

Let `k = v_2(m)`, `l = v_2(n)`, `r = v_2(a)`. Since `m, n` are even, `4 ∣ m^n + n^m`,
forcing `a` to be even and `v_2(2 * a^a) = 1 + a * r` to be odd. If `n * k ≠ m * l`,
then `v_2(m^n + n^m) = min(n * k, m * l)` is even, impossible. Hence `n * k = m * l = e`,
and factoring out `2^e` leaves `u^n + v^m ≡ 2 (mod 4)` (for odd `u, v`), giving
`v_2(m^n + n^m) = e + 1` and therefore `a * r = n * k = m * l`. From `m < a < n` we get
`1 ≤ k < r < l`. Taking `v_2` of `a * r = n * k = m * l` yields
`r + v_2(r) = l + v_2(k) = k + v_2(l)`. Thus `v_2(r) < v_2(l)` and `l - r ≤ v_2(r)`,
so `2 ^ v_2(r)` divides both `r` and `l`, hence divides `l - r > 0`, giving the
contradiction `2 ^ v_2(r) ≤ l - r ≤ v_2(r)`.
-/

namespace OMA.P_mse_3286093_R3_H2_R1_H1_R1_H1

open OMA.S_mse_3286093 (L)

private lemma factorization_two_eq {x t : ℕ} (hx : x ≠ 0)
    (h1 : 2 ^ t ∣ x) (h2 : ¬ 2 ^ (t + 1) ∣ x) : x.factorization 2 = t := by
  have hle : t ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp h1
  have hlt : ¬ t + 1 ≤ x.factorization 2 := fun h =>
    h2 ((Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr h)
  omega

private lemma odd_pow_even_mod_four {u n : ℕ} (hu : u % 2 = 1) (hn : Even n) :
    u ^ n % 4 = 1 := by
  rcases hn with ⟨s, rfl⟩
  rw [show s + s = 2 * s by omega, pow_mul]
  have hsq : u ^ 2 % 4 = 1 := by
    have hq : u = 2 * (u / 2) + 1 := by omega
    rw [hq]
    ring_nf
    omega
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.mul_mod, ih, hsq]

private lemma factorization_two_add_of_lt {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : x.factorization 2 < y.factorization 2) :
    (x + y).factorization 2 = x.factorization 2 := by
  have hxy : x + y ≠ 0 := by omega
  set t := x.factorization 2
  have hdx : 2 ^ t ∣ x := Nat.ordProj_dvd x 2
  have hdy1 : 2 ^ (t + 1) ∣ y :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hy).mpr (by omega)
  have hdy : 2 ^ t ∣ y := dvd_trans (pow_dvd_pow 2 (Nat.le_succ t)) hdy1
  have hnd : ¬ 2 ^ (t + 1) ∣ x := fun h => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp h
    omega
  refine factorization_two_eq hxy (dvd_add hdx hdy) (fun h => hnd ?_)
  exact (Nat.dvd_add_left hdy1).mp h

private lemma factorization_two_even_pos {x : ℕ} (hx : x ≠ 0) (he : Even x) :
    1 ≤ x.factorization 2 := by
  have hd : 2 ∣ x := by rcases he with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  exact (Nat.prime_two.dvd_iff_one_le_factorization hx).mp hd

end OMA.P_mse_3286093_R3_H2_R1_H1_R1_H1

open OMA.S_mse_3286093 (L)
open OMA.P_mse_3286093_R3_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mse_3286093_R3_H2_R1_H1_R1.H1 := by
  intro a m n hm hme hne hma han hgap _hbig heq
  have hL : 2 * a ^ a = m ^ n + n ^ m := by
    unfold L at heq
    omega
  have hm0 : m ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have h2m : 2 ∣ m := by rcases hme with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  have h2n : 2 ∣ n := by rcases hne with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  -- Step 1: a is even.
  have h4mn : 4 ∣ m ^ n := by
    have h1 : 2 ^ n ∣ m ^ n := pow_dvd_pow_of_dvd h2m n
    have h2 : 2 ^ 2 ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
    exact dvd_trans h2 h1
  have h4nm : 4 ∣ n ^ m := by
    have h1 : 2 ^ m ∣ n ^ m := pow_dvd_pow_of_dvd h2n m
    have h2 : 2 ^ 2 ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
    exact dvd_trans h2 h1
  have h4a : 4 ∣ 2 * a ^ a := by rw [hL]; exact dvd_add h4mn h4nm
  have h2aa : 2 ∣ a ^ a := by rcases h4a with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow h2aa
  have hae : Even a := by rcases h2a with ⟨t, rfl⟩; exact ⟨t, by omega⟩
  -- Step 2: 2-adic valuations.
  set k := m.factorization 2 with hk_def
  set l := n.factorization 2 with hl_def
  set r := a.factorization 2 with hr_def
  have hk1 : 1 ≤ k := factorization_two_even_pos hm0 hme
  have hl1 : 1 ≤ l := factorization_two_even_pos hn0 hne
  have hr1 : 1 ≤ r := factorization_two_even_pos ha0 hae
  have hmn0 : m ^ n ≠ 0 := pow_ne_zero n hm0
  have hnm0 : n ^ m ≠ 0 := pow_ne_zero m hn0
  have haa0 : a ^ a ≠ 0 := pow_ne_zero a ha0
  have hv_lhs : (2 * a ^ a).factorization 2 = 1 + a * r := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) haa0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_pow, Finsupp.smul_apply,
      smul_eq_mul]
  have hv_mn : (m ^ n).factorization 2 = n * k := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hv_nm : (n ^ m).factorization 2 = m * l := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hv_eq : 1 + a * r = (m ^ n + n ^ m).factorization 2 := by
    rw [← hL, hv_lhs]
  -- Step 3: n * k = m * l by parity of v_2.
  have hnk_ml : n * k = m * l := by
    rcases lt_trichotomy (n * k) (m * l) with hlt | he | hgt
    · have h1 : (m ^ n + n ^ m).factorization 2 = n * k := by
        rw [← hv_mn]
        exact factorization_two_add_of_lt hmn0 hnm0 (by rw [hv_mn, hv_nm]; exact hlt)
      rw [h1] at hv_eq
      rcases hae with ⟨ta, hta⟩
      rcases hne with ⟨tn, htn⟩
      have hpar : 1 + 2 * (ta * r) = 2 * (tn * k) := by
        have h2 : 1 + (ta + ta) * r = (tn + tn) * k := by rw [← hta, ← htn]; exact hv_eq
        linarith
      omega
    · exact he
    · have h1 : (m ^ n + n ^ m).factorization 2 = m * l := by
        rw [add_comm, ← hv_nm]
        exact factorization_two_add_of_lt hnm0 hmn0 (by rw [hv_mn, hv_nm]; exact hgt)
      rw [h1] at hv_eq
      rcases hae with ⟨ta, hta⟩
      rcases hme with ⟨tm, htm⟩
      have hpar : 1 + 2 * (ta * r) = 2 * (tm * l) := by
        have h2 : 1 + (ta + ta) * r = (tm + tm) * l := by rw [← hta, ← htm]; exact hv_eq
        linarith
      omega
  -- Step 4: factor out 2 ^ (n * k) to obtain a * r = n * k = m * l.
  set e := n * k
  set u := m / 2 ^ k
  set v := n / 2 ^ l
  have hm_fac : 2 ^ k * u = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hn_fac : 2 ^ l * v = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hu_ndvd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hv_ndvd : ¬ 2 ∣ v := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hu_mod : u % 2 = 1 := by omega
  have hv_mod : v % 2 = 1 := by omega
  have hsum_fac : m ^ n + n ^ m = 2 ^ e * (u ^ n + v ^ m) := by
    have h1 : m ^ n = 2 ^ e * u ^ n := by
      conv_lhs => rw [← hm_fac]
      rw [mul_pow, ← pow_mul, mul_comm k n]
    have h2 : n ^ m = 2 ^ e * v ^ m := by
      conv_lhs => rw [← hn_fac]
      rw [mul_pow, ← pow_mul, mul_comm l m, ← hnk_ml]
    rw [h1, h2, ← mul_add]
  have huv_mod : (u ^ n + v ^ m) % 4 = 2 := by
    have hu4 := odd_pow_even_mod_four hu_mod hne
    have hv4 := odd_pow_even_mod_four hv_mod hme
    omega
  have huv0 : u ^ n + v ^ m ≠ 0 := by omega
  have huv_val : (u ^ n + v ^ m).factorization 2 = 1 := by
    refine factorization_two_eq huv0 ?_ ?_
    · exact ⟨(u ^ n + v ^ m) / 2, by omega⟩
    · intro ⟨q, hq⟩; omega
  have hpow0 : (2 : ℕ) ^ e ≠ 0 := pow_ne_zero e (by decide)
  have hv_rhs : (m ^ n + n ^ m).factorization 2 = e + 1 := by
    rw [hsum_fac, Nat.factorization_mul hpow0 huv0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one, huv_val]
  have har_eq : a * r = n * k := by omega
  have har_ml : a * r = m * l := by omega
  -- Step 5: 1 ≤ k < r < l.
  have hkr : k < r := by
    have h1 : a * k < a * r := by
      calc a * k < n * k := Nat.mul_lt_mul_of_pos_right han (by omega)
        _ = a * r := har_eq.symm
    exact Nat.lt_of_mul_lt_mul_left h1
  have hrl : r < l := by
    have h1 : a * r < a * l := by
      calc a * r = m * l := har_ml
        _ < a * l := Nat.mul_lt_mul_of_pos_right hma (by omega)
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Step 6: take v_2 of a * r = n * k = m * l.
  have hv_ar : (a * r).factorization 2 = r + r.factorization 2 := by
    rw [Nat.factorization_mul ha0 (by omega), Finsupp.add_apply]
  have hv_nk : (n * k).factorization 2 = l + k.factorization 2 := by
    rw [Nat.factorization_mul hn0 (by omega), Finsupp.add_apply]
  have hv_ml : (m * l).factorization 2 = k + l.factorization 2 := by
    rw [Nat.factorization_mul hm0 (by omega), Finsupp.add_apply]
  have hrel1 : r + r.factorization 2 = l + k.factorization 2 := by
    rw [← hv_ar, ← hv_nk, har_eq]
  have hrel2 : l + k.factorization 2 = k + l.factorization 2 := by
    rw [← hv_nk, ← hv_ml, show n * k = m * l from hnk_ml]
  -- Step 7: 2 ^ v_2(r) divides l - r > 0 while l - r ≤ v_2(r), contradicting v < 2 ^ v.
  set vr := r.factorization 2
  have hvr_lt_vl : vr < l.factorization 2 := by omega
  have hlr_le_vr : l - r ≤ vr := by omega
  have hdvd_r : 2 ^ vr ∣ r := Nat.ordProj_dvd r 2
  have hdvd_l : 2 ^ vr ∣ l :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hdvd_sub : 2 ^ vr ∣ l - r := Nat.dvd_sub hdvd_l hdvd_r
  have hpow_le : 2 ^ vr ≤ l - r := Nat.le_of_dvd (by omega) hdvd_sub
  have hlt_pow : vr < 2 ^ vr := Nat.lt_two_pow_self
  omega
