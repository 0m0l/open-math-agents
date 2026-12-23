import OMAReductions.R_Erdos7_erdos_7_R4
import Mathlib

-- Step Erdos7.erdos_7.R4.H2: hypothesis H2 of reduction Erdos7.erdos_7.R4
-- Credit: @chenyk2000

/-!
# 3-adic unrolling of odd coprime-to-3 congruence classes

Given any finite set `S` of odd moduli `> 1` not divisible by `3` and residues `b d`,
choose a prime `q > max 3 (S.sup id)`. Cover the union of `b d (mod d)` using three
disjoint families of distinct odd multiples of `3`:
1. `3^(e+1)` covering `3^e - 1 (mod 3^(e+1))` for `e < q`;
2. `3^(e+1) * d` covering `2 * 3^e - 1 (mod 3^(e+1))` and `b d (mod d)` for `e < q`, `d ∈ S`;
3. `3^(j+1) * q` covering `-1 (mod 3^(j+1))` and `j (mod q)` for `j < q`.
-/

namespace UnrollR4H2

private lemma crt_exists (a b : ℕ) (x y : ℤ) (hcop : a.Coprime b) :
    ∃ c : ℤ, (a : ℤ) ∣ c - x ∧ (b : ℤ) ∣ c - y := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  refine ⟨x * v * b + y * u * a, ⟨u * (y - x), ?_⟩, ⟨v * (x - y), ?_⟩⟩
  · linear_combination x * huv
  · linear_combination y * huv

private lemma crt_dvd {a b : ℕ} {z c x y : ℤ} (hcop : a.Coprime b)
    (hca : (a : ℤ) ∣ c - x) (hcb : (b : ℤ) ∣ c - y)
    (hza : (a : ℤ) ∣ z - x) (hzb : (b : ℤ) ∣ z - y) :
    ((a * b : ℕ) : ℤ) ∣ z - c := by
  have h1 : (a : ℤ) ∣ z - c := by
    have hsub := dvd_sub hza hca
    rwa [show (z - x) - (c - x) = z - c by ring] at hsub
  have h2 : (b : ℤ) ∣ z - c := by
    have hsub := dvd_sub hzb hcb
    rwa [show (z - y) - (c - y) = z - c by ring] at hsub
  rw [Nat.cast_mul]
  exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h1 h2

private lemma factorization_three_mul {k u : ℕ} (hu0 : u ≠ 0) (hu3 : ¬ 3 ∣ u) :
    (3 ^ k * u).factorization 3 = k := by
  have h3 : Nat.Prime 3 := by decide
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hu0, Finsupp.add_apply,
    h3.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hu3]
  simp

private lemma three_adic_walk (z : ℤ) (n : ℕ) :
    (∃ e < n, (3 : ℤ) ^ (e + 1) ∣ z - ((3 : ℤ) ^ e - 1) ∨
      (3 : ℤ) ^ (e + 1) ∣ z - (2 * (3 : ℤ) ^ e - 1)) ∨
    (3 : ℤ) ^ n ∣ z + 1 := by
  induction n with
  | zero => exact Or.inr (by simp)
  | succ n ih =>
    rcases ih with ⟨e, he, h⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨e, Nat.lt_succ_of_lt he, h⟩
    · have h0 : 0 ≤ t % 3 := Int.emod_nonneg t (by decide)
      have hlt : t % 3 < 3 := Int.emod_lt_of_pos t (by decide)
      have hdiv : t % 3 + 3 * (t / 3) = t := Int.emod_add_mul_ediv t 3
      have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
      rcases hcases with hmod | hmod | hmod
      · refine Or.inr ⟨t / 3, ?_⟩
        rw [pow_succ]
        linear_combination ht - (3 : ℤ) ^ n * hdiv + (3 : ℤ) ^ n * hmod
      · refine Or.inl ⟨n, Nat.lt_succ_self n, Or.inl ⟨t / 3, ?_⟩⟩
        rw [pow_succ]
        linear_combination ht - (3 : ℤ) ^ n * hdiv + (3 : ℤ) ^ n * hmod
      · refine Or.inl ⟨n, Nat.lt_succ_self n, Or.inr ⟨t / 3, ?_⟩⟩
        rw [pow_succ]
        linear_combination ht - (3 : ℤ) ^ n * hdiv + (3 : ℤ) ^ n * hmod

end UnrollR4H2

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R4.H2 := by
  intro S b hS
  classical
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 4 (S.sup id + 1))
  have hq3 : 3 < q := by omega
  have hq_not_mem : q ∉ S := by
    intro hmem
    have hle : q ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hq_not_dvd3 : ¬ 3 ∣ q := by
    intro hdvd
    rcases hq_prime.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have h3_prime : Nat.Prime 3 := by decide
  have h3_odd : Odd 3 := by decide
  let cr : ℕ → ℕ → ℤ → ℤ → ℤ := fun a d x y =>
    if h : a.Coprime d then Classical.choose (UnrollR4H2.crt_exists a d x y h) else 0
  have hcr : ∀ (a d : ℕ) (x y : ℤ) (h : a.Coprime d),
      (a : ℤ) ∣ cr a d x y - x ∧ (d : ℤ) ∣ cr a d x y - y := by
    intro a d x y h
    simp only [cr, dif_pos h]
    exact Classical.choose_spec (UnrollR4H2.crt_exists a d x y h)
  let T₁ : Finset ℕ := (Finset.range q).image (fun e => 3 ^ (e + 1))
  let T₂ : Finset ℕ := ((Finset.range q) ×ˢ S).image (fun p => 3 ^ (p.1 + 1) * p.2)
  let T₃ : Finset ℕ := (Finset.range q).image (fun j => 3 ^ (j + 1) * q)
  let T : Finset ℕ := (T₁ ∪ T₂) ∪ T₃
  let c : ℕ → ℤ := fun m =>
    let k := m.factorization 3
    let u := m / 3 ^ k
    if u = 1 then
      (3 : ℤ) ^ (k - 1) - 1
    else if u ∈ S then
      cr (3 ^ k) u (2 * (3 : ℤ) ^ (k - 1) - 1) (b u)
    else
      cr (3 ^ k) q (-1) (((k - 1 : ℕ) : ℤ))
  refine ⟨T, c, ?_, ?_⟩
  · intro m hm
    rcases Finset.mem_union.mp hm with hm12 | hm3
    · rcases Finset.mem_union.mp hm12 with hm1 | hm2
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm1
        have h3dvd : 3 ∣ 3 ^ (e + 1) := dvd_pow_self 3 (Nat.succ_ne_zero e)
        have hge : 3 ≤ 3 ^ (e + 1) := Nat.le_of_dvd (by positivity) h3dvd
        exact ⟨by omega, h3_odd.pow, h3dvd⟩
      · obtain ⟨⟨e, d⟩, hmem, rfl⟩ := Finset.mem_image.mp hm2
        have hdS : d ∈ S := (Finset.mem_product.mp hmem).2
        have h3dvd : 3 ∣ 3 ^ (e + 1) * d :=
          dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero e)) d
        have hd1 : 1 < d := (hS d hdS).1
        have hge : 3 ≤ 3 ^ (e + 1) * d := Nat.le_of_dvd (by positivity) h3dvd
        exact ⟨by dsimp only; omega, h3_odd.pow.mul (hS d hdS).2.1, h3dvd⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm3
      have h3dvd : 3 ∣ 3 ^ (j + 1) * q :=
        dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero j)) q
      have hge : 3 ≤ 3 ^ (j + 1) * q := Nat.le_of_dvd (by positivity) h3dvd
      exact ⟨by omega, h3_odd.pow.mul hq_odd, h3dvd⟩
  · intro z ⟨d, hdS, hdb⟩
    have hd1 : 1 < d := (hS d hdS).1
    have hd0 : d ≠ 0 := by omega
    have hd3 : ¬ 3 ∣ d := (hS d hdS).2.2
    rcases UnrollR4H2.three_adic_walk z q with ⟨e, heq, h1 | h2⟩ | hpow
    · refine ⟨3 ^ (e + 1), Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr heq, rfl⟩)), ?_⟩
      have hfac : (3 ^ (e + 1)).factorization 3 = e + 1 := by
        simpa using UnrollR4H2.factorization_three_mul (k := e + 1) (u := 1) (by decide) (by decide)
      have hc : c (3 ^ (e + 1)) = (3 : ℤ) ^ e - 1 := by
        simp only [c, hfac, Nat.div_self (show 0 < 3 ^ (e + 1) by positivity), ite_true,
          Nat.add_sub_cancel]
      rw [hc]
      exact h1
    · refine ⟨3 ^ (e + 1) * d, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(e, d), Finset.mem_product.mpr ⟨Finset.mem_range.mpr heq, hdS⟩, rfl⟩)), ?_⟩
      have hfac : (3 ^ (e + 1) * d).factorization 3 = e + 1 :=
        UnrollR4H2.factorization_three_mul hd0 hd3
      have hdiv : (3 ^ (e + 1) * d) / 3 ^ (e + 1) = d :=
        Nat.mul_div_cancel_left d (by positivity)
      have hc : c (3 ^ (e + 1) * d) = cr (3 ^ (e + 1)) d (2 * (3 : ℤ) ^ e - 1) (b d) := by
        simp only [c, hfac, hdiv, show d ≠ 1 by omega, ite_false, hdS, ite_true,
          Nat.add_sub_cancel]
      have hcop : (3 ^ (e + 1)).Coprime d := (h3_prime.coprime_iff_not_dvd.mpr hd3).pow_left (e + 1)
      obtain ⟨hc1, hc2⟩ := hcr (3 ^ (e + 1)) d (2 * (3 : ℤ) ^ e - 1) (b d) hcop
      rw [hc]
      exact UnrollR4H2.crt_dvd hcop hc1 hc2 (by push_cast; exact h2) hdb
    · have hqpos : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
      have hmod_nonneg : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqpos.ne'
      have hmod_lt : z % (q : ℤ) < q := Int.emod_lt_of_pos z hqpos
      let j : ℕ := (z % (q : ℤ)).toNat
      have hj_val : (j : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      have hj_lt : j < q := by omega
      refine ⟨3 ^ (j + 1) * q, Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩), ?_⟩
      have hfac : (3 ^ (j + 1) * q).factorization 3 = j + 1 :=
        UnrollR4H2.factorization_three_mul (by omega) hq_not_dvd3
      have hdiv : (3 ^ (j + 1) * q) / 3 ^ (j + 1) = q :=
        Nat.mul_div_cancel_left q (by positivity)
      have hc : c (3 ^ (j + 1) * q) = cr (3 ^ (j + 1)) q (-1) (j : ℤ) := by
        simp only [c, hfac, hdiv, show q ≠ 1 by omega, hq_not_mem, ite_false,
          Nat.add_sub_cancel]
      have hcop : (3 ^ (j + 1)).Coprime q :=
        (h3_prime.coprime_iff_not_dvd.mpr hq_not_dvd3).pow_left (j + 1)
      obtain ⟨hc1, hc2⟩ := hcr (3 ^ (j + 1)) q (-1) (j : ℤ) hcop
      have hz3 : ((3 ^ (j + 1) : ℕ) : ℤ) ∣ z - (-1) := by
        push_cast
        have hle : j + 1 ≤ q := by omega
        have hdvd_pow : (3 : ℤ) ^ (j + 1) ∣ (3 : ℤ) ^ q := pow_dvd_pow 3 hle
        rw [sub_neg_eq_add]
        exact dvd_trans hdvd_pow hpow
      have hzq : (q : ℤ) ∣ z - (j : ℤ) := by
        refine ⟨z / (q : ℤ), ?_⟩
        have hdecomp : z % (q : ℤ) + (q : ℤ) * (z / (q : ℤ)) = z := Int.emod_add_mul_ediv z q
        linarith
      rw [hc]
      exact UnrollR4H2.crt_dvd hcop hc1 hc2 hz3 hzq
