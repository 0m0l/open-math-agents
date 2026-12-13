import OMAReductions.R_Erdos7_erdos_7_R3
import Mathlib

/-
Copyright 2026 The OMA swarm authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

-- Step Erdos7.erdos_7.R3.H4: hypothesis H4 of reduction Erdos7.erdos_7.R3
-- Credit: @MBimrose
-- Source: Harrington--Sun--Wong, *Covering systems with odd moduli*, arXiv:2104.00602,
-- Theorem 3.2 (the power-branch construction in its proof).

/-!
# `R3.H4`: the power-branch construction of Harrington--Sun--Wong

Given `FiberData p` (a base family `B` and fibre families `L ξ` covering all of `ℤ` for
every `ξ ≥ 2`, with odd moduli prime to an odd prime `p`, distinct base moduli and globally
distinct lifted cores), build an odd covering by distinct moduli.

Choose an odd prime `q ∤ p · (∏ B) · (∏ ξ ∏ L ξ)`.  The final family is

* `p ^ i` mod `p ^ (i+1)`, for `0 ≤ i ≤ q-2`;
* `s i` mod `p ^ i * q`, for `0 ≤ i ≤ q-1`, where `s i ≡ 0 (mod p^i)` and `s i ≡ i (mod q)`;
* every class of `B`, unchanged;
* for every `ξ : Fin p`, `0 ≤ i ≤ q-2` and `c ∈ L ξ`, the CRT class `R ξ i c` mod
  `p ^ (i+1) * c.1`, where `R ξ i c ≡ ξ · p^i (mod p^(i+1))` and `R ξ i c ≡ c.2 (mod c.1)`.

Given `z`, let `p^i0` be the largest power of `p` dividing `z` (capped at `q-1`).  If
`p^(q-1) ∣ z`, the family `s i` covers `z`; otherwise `z / p^i0` is a unit mod `p`, say
`≡ ξ`, and the fibre covering `B ∪ L ξ` provides a class whose CRT lift covers `z` (the
case `ξ = 1` is the pure power family).  Distinctness follows from `p`-adic uniqueness,
`q ∤` every core, and the global distinctness in `FiberData`; `q ∤` every core also keeps
the `p^i q` family disjoint from the others.
-/

/-! ## Arithmetic helpers -/

namespace Erdos7R3H4W5

lemma crt_exists (a b : ℕ) (x y : ℤ) (hcop : a.Coprime b) :
    ∃ c : ℤ, (a : ℤ) ∣ c - x ∧ (b : ℤ) ∣ c - y := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  refine ⟨x * v * b + y * u * a, ⟨u * (y - x), ?_⟩, ⟨v * (x - y), ?_⟩⟩
  · linear_combination x * huv
  · linear_combination y * huv

lemma p_pow_mul_inj (p i j m1 m2 : ℕ) (hp : p.Prime)
    (h1 : ¬ p ∣ m1) (h2 : ¬ p ∣ m2)
    (hpow : p ^ (i + 1) * m1 = p ^ (j + 1) * m2) : i = j ∧ m1 = m2 := by
  have hm1 : m1 ≠ 0 := fun h => h1 (h ▸ dvd_zero p)
  have hm2 : m2 ≠ 0 := fun h => h2 (h ▸ dvd_zero p)
  have hp0 : p ≠ 0 := hp.ne_zero
  have hexp : i + 1 = j + 1 := by
    have hf := congrArg (fun n : ℕ => n.factorization p) hpow
    rw [Nat.factorization_mul (pow_ne_zero (i + 1) hp0) hm1,
        Nat.factorization_mul (pow_ne_zero (j + 1) hp0) hm2,
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_pow_self hp, Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd h1,
        Nat.factorization_eq_zero_of_not_dvd h2] at hf
    simpa using hf
  have hij : i = j := Nat.succ.inj hexp
  subst hij
  refine ⟨rfl, ?_⟩
  exact mul_left_cancel₀ (pow_ne_zero (i + 1) hp0) hpow

lemma exists_good_q (N : ℕ) (hN : 3 ≤ N) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ ¬ q ∣ N := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (N + 1)
  refine ⟨q, hq_prime, ?_, ?_⟩
  · exact hq_prime.odd_of_ne_two (by omega)
  · intro hdvd
    have hq_gt : N < q := by omega
    exact (Nat.lt_le_asymm hq_gt) (Nat.le_of_dvd (by omega) hdvd)

lemma prime_not_dvd_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (i : ℕ) : ¬ q ∣ p ^ i := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

end Erdos7R3H4W5

open Erdos7R3H4W5

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R3.H4 := by
  classical
  intro p hFD
  obtain ⟨B, L, hp, hp3, hB, hL, hcover, hBdist, hLdist⟩ := hFD
  -- the auxiliary odd prime q is chosen outside every modulus that occurs
  let A : ℕ := B.prod (fun c => c.1)
  let D : ℕ := (Finset.univ : Finset (Fin p)).prod (fun ξ => (L ξ).prod (fun c => c.1))
  let N : ℕ := p * A * D
  have hApos : 0 < A := by
    dsimp [A]
    exact Finset.prod_pos (fun c hc => by have := (hB c hc).1; omega)
  have hDpos : 0 < D := by
    dsimp [D]
    refine Finset.prod_pos (fun ξ _ => ?_)
    exact Finset.prod_pos (fun c hc => by have := (hL ξ c hc).1; omega)
  have hN3 : 3 ≤ N := by
    have hA1 : 1 ≤ A := hApos
    have hD1 : 1 ≤ D := hDpos
    dsimp [N]
    calc 3 ≤ p := hp3
      _ = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * A := Nat.mul_le_mul_left p hA1
      _ = p * A * 1 := (Nat.mul_one (p * A)).symm
      _ ≤ p * A * D := Nat.mul_le_mul_left (p * A) hD1
  obtain ⟨q, hqprime, hqodd, hqN⟩ := exists_good_q N hN3
  have hq3 : 3 ≤ q := by
    have h2 := hqprime.two_le
    rcases hqodd with ⟨k, hk⟩
    omega
  have hAN : A ∣ N := by dsimp [N]; exact ⟨p * D, by ring⟩
  have hDN : D ∣ N := by dsimp [N]; exact ⟨p * A, by ring⟩
  have hBdvdN : ∀ c ∈ B, c.1 ∣ N := by
    intro c hc
    exact dvd_trans (Finset.dvd_prod_of_mem (fun c => c.1) hc) hAN
  have hLdvdD : ∀ (ξ : Fin p) (c : ℕ × ℤ), c ∈ L ξ → c.1 ∣ D := by
    intro ξ c hc
    exact dvd_trans (Finset.dvd_prod_of_mem (fun c => c.1) hc)
      (Finset.dvd_prod_of_mem (fun ξ => (L ξ).prod (fun c => c.1)) (Finset.mem_univ ξ))
  have hLdvdN : ∀ (ξ : Fin p) (c : ℕ × ℤ), c ∈ L ξ → c.1 ∣ N := by
    intro ξ c hc
    exact dvd_trans (hLdvdD ξ c hc) hDN
  have hq_not_dvd_B : ∀ c ∈ B, ¬ q ∣ c.1 := by
    intro c hc hdiv
    exact hqN (dvd_trans hdiv (hBdvdN c hc))
  have hq_not_dvd_L : ∀ (ξ : Fin p) (c : ℕ × ℤ), c ∈ L ξ → ¬ q ∣ c.1 := by
    intro ξ c hc hdiv
    exact hqN (dvd_trans hdiv (hLdvdN ξ c hc))
  have hp_dvd_N : p ∣ N := by dsimp [N]; exact ⟨A * D, by ring⟩
  have hq_not_dvd_p : ¬ q ∣ p := by
    intro hdiv
    exact hqN (dvd_trans hdiv hp_dvd_N)
  have hq_ne_p : q ≠ p := by
    intro hqp
    exact hq_not_dvd_p (hqp ▸ dvd_refl p)
  have hcopQ : ∀ i : ℕ, Nat.Coprime (p ^ i) q := by
    intro i
    have hpq : Nat.Coprime p q := (Nat.coprime_primes hp hqprime).mpr (Ne.symm hq_ne_p)
    simpa using hpq.pow i 1
  have hcopF : ∀ (ξ : Fin p) (i : ℕ) (c : ℕ × ℤ), c ∈ L ξ →
      Nat.Coprime (p ^ (i + 1)) c.1 := by
    intro ξ i c hc
    have hpc : Nat.Coprime p c.1 := hp.coprime_iff_not_dvd.mpr (hL ξ c hc).2.2
    simpa using hpc.pow (i + 1) 1
  -- CRT residues for the extra powers-of-p family
  let s : ℕ → ℤ := fun i => Classical.choose (crt_exists (p ^ i) q 0 (i : ℤ) (hcopQ i))
  have hs : ∀ i : ℕ, ((p : ℤ) ^ i) ∣ s i ∧ (q : ℤ) ∣ s i - (i : ℤ) := by
    intro i
    have h := Classical.choose_spec (crt_exists (p ^ i) q 0 (i : ℤ) (hcopQ i))
    refine ⟨?_, ?_⟩
    · simpa [s, Nat.cast_pow] using h.1
    · simpa [s] using h.2
  -- CRT residue for a lifted fibre class
  let R : (ξ : Fin p) → ℕ → ℕ × ℤ → ℤ := fun ξ i c =>
    if h : Nat.Coprime (p ^ (i + 1)) c.1 then
      Classical.choose (crt_exists (p ^ (i + 1)) c.1 ((ξ.val : ℤ) * (p : ℤ) ^ i) c.2 h)
    else 0
  have hR : ∀ (ξ : Fin p) (i : ℕ) (c : ℕ × ℤ), Nat.Coprime (p ^ (i + 1)) c.1 →
      ((p : ℤ) ^ (i + 1)) ∣ R ξ i c - (ξ.val : ℤ) * (p : ℤ) ^ i ∧
        (c.1 : ℤ) ∣ R ξ i c - c.2 := by
    intro ξ i c hc
    have h := Classical.choose_spec
      (crt_exists (p ^ (i + 1)) c.1 ((ξ.val : ℤ) * (p : ℤ) ^ i) c.2 hc)
    dsimp [R]
    rw [dif_pos hc]
    refine ⟨?_, ?_⟩
    · simpa [Nat.cast_pow] using h.1
    · simpa [Nat.cast_pow] using h.2
  -- the four families of classes
  let Cp : Finset (ℕ × ℤ) :=
    (Finset.range (q - 1)).image (fun i => (p ^ (i + 1), (p : ℤ) ^ i))
  let Cq : Finset (ℕ × ℤ) :=
    (Finset.range q).image (fun i => (p ^ i * q, s i))
  let Cf : Finset (ℕ × ℤ) :=
    (Finset.univ : Finset (Fin p)).biUnion fun ξ =>
      (Finset.range (q - 1)).biUnion fun i =>
        (L ξ).image (fun c => (p ^ (i + 1) * c.1, R ξ i c))
  let C : Finset (ℕ × ℤ) := Cp ∪ Cq ∪ B ∪ Cf
  have hmemP : ∀ x : ℕ × ℤ, x ∈ Cp ↔ ∃ i, i < q - 1 ∧ (p ^ (i + 1), (p : ℤ) ^ i) = x := by
    intro x; simp [Cp]
  have hmemQ : ∀ x : ℕ × ℤ, x ∈ Cq ↔ ∃ i, i < q ∧ (p ^ i * q, s i) = x := by
    intro x; simp [Cq]
  have hmemF : ∀ x : ℕ × ℤ, x ∈ Cf ↔
      ∃ (ξ : Fin p) (i : ℕ), i < q - 1 ∧ ∃ c : ℕ × ℤ, c ∈ L ξ ∧
        (p ^ (i + 1) * c.1, R ξ i c) = x := by
    intro x; simp [Cf]
  have hmemC : ∀ x : ℕ × ℤ, x ∈ C ↔ x ∈ Cp ∨ x ∈ Cq ∨ x ∈ B ∨ x ∈ Cf := by
    intro x; simp [C]
  -- validity of every modulus in `C`
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hCvalid : ∀ c ∈ C, 1 < c.1 ∧ Odd c.1 := by
    intro c hc
    rw [hmemC] at hc
    rcases hc with hc | hc | hc | hc
    · obtain ⟨i, hi, rfl⟩ := (hmemP c).mp hc
      exact ⟨one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero i), hpodd.pow⟩
    · obtain ⟨i, hi, rfl⟩ := (hmemQ c).mp hc
      exact ⟨one_lt_mul_of_le_of_lt (by have := pow_pos hp.pos i; omega) hqprime.one_lt, hpodd.pow.mul hqodd⟩
    · exact ⟨(hB c hc).1, (hB c hc).2.1⟩
    · obtain ⟨ξ, i, hi, d, hd, rfl⟩ := (hmemF c).mp hc
      exact ⟨one_lt_mul_of_lt_of_le
          (one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero i))
          (le_of_lt (hL ξ d hd).1),
        (hpodd.pow).mul (hL ξ d hd).2.1⟩
  -- distinctness of moduli in `C`
  have hCdist : ∀ x ∈ C, ∀ y ∈ C, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    rw [hmemC] at hx hy
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy
    · -- P, P
      obtain ⟨i, hi, rfl⟩ := (hmemP x).mp hx
      obtain ⟨j, hj, rfl⟩ := (hmemP y).mp hy
      change p ^ (i + 1) = p ^ (j + 1) at hxy
      have hij : i = j := by
        have := Nat.pow_right_injective hp.two_le hxy
        omega
      rw [hij]
    · -- P, Q
      obtain ⟨i, hi, rfl⟩ := (hmemP x).mp hx
      obtain ⟨j, hj, rfl⟩ := (hmemQ y).mp hy
      change p ^ (i + 1) = p ^ j * q at hxy
      have hdvd : q ∣ p ^ (i + 1) := by rw [hxy]; exact dvd_mul_left q (p ^ j)
      exact absurd hdvd (prime_not_dvd_prime_pow hp hqprime hq_ne_p (i + 1))
    · -- P, B
      obtain ⟨i, hi, rfl⟩ := (hmemP x).mp hx
      change p ^ (i + 1) = y.1 at hxy
      exact absurd (hxy ▸ dvd_pow_self p (Nat.succ_ne_zero i)) (hB y hy).2.2
    · -- P, F
      obtain ⟨i, hi, rfl⟩ := (hmemP x).mp hx
      obtain ⟨ξ, j, hj, d, hd, rfl⟩ := (hmemF y).mp hy
      change p ^ (i + 1) = p ^ (j + 1) * d.1 at hxy
      have hpow : p ^ (i + 1) * 1 = p ^ (j + 1) * d.1 := by simpa using hxy
      obtain ⟨-, hone⟩ := p_pow_mul_inj p i j 1 d.1 hp hp.not_dvd_one
        (hL ξ d hd).2.2 hpow
      have := (hL ξ d hd).1
      omega
    · -- Q, P
      obtain ⟨i, hi, rfl⟩ := (hmemQ x).mp hx
      obtain ⟨j, hj, rfl⟩ := (hmemP y).mp hy
      change p ^ i * q = p ^ (j + 1) at hxy
      have hdvd : q ∣ p ^ (j + 1) := by rw [← hxy]; exact dvd_mul_left q (p ^ i)
      exact absurd hdvd (prime_not_dvd_prime_pow hp hqprime hq_ne_p (j + 1))
    · -- Q, Q
      obtain ⟨i, hi, rfl⟩ := (hmemQ x).mp hx
      obtain ⟨j, hj, rfl⟩ := (hmemQ y).mp hy
      change p ^ i * q = p ^ j * q at hxy
      have hij : i = j := by
        have hpij : p ^ i = p ^ j := Nat.mul_right_cancel hqprime.pos hxy
        exact Nat.pow_right_injective hp.two_le hpij
      rw [hij]
    · -- Q, B
      obtain ⟨i, hi, rfl⟩ := (hmemQ x).mp hx
      change p ^ i * q = y.1 at hxy
      exact absurd (hxy ▸ dvd_mul_left q (p ^ i)) (hq_not_dvd_B y hy)
    · -- Q, F
      obtain ⟨i, hi, rfl⟩ := (hmemQ x).mp hx
      obtain ⟨ξ, j, hj, d, hd, rfl⟩ := (hmemF y).mp hy
      change p ^ i * q = p ^ (j + 1) * d.1 at hxy
      have hdvd : q ∣ p ^ (j + 1) * d.1 := hxy ▸ dvd_mul_left q (p ^ i)
      exact absurd hdvd (hqprime.not_dvd_mul
        (prime_not_dvd_prime_pow hp hqprime hq_ne_p (j + 1))
        (hq_not_dvd_L ξ d hd))
    · -- B, P
      obtain ⟨j, hj, rfl⟩ := (hmemP y).mp hy
      change x.1 = p ^ (j + 1) at hxy
      exact absurd (hxy ▸ dvd_pow_self p (Nat.succ_ne_zero j)) (hB x hx).2.2
    · -- B, Q
      obtain ⟨j, hj, rfl⟩ := (hmemQ y).mp hy
      change x.1 = p ^ j * q at hxy
      exact absurd (hxy ▸ dvd_mul_left q (p ^ j)) (hq_not_dvd_B x hx)
    · -- B, B
      exact hBdist x hx y hy hxy
    · -- B, F
      obtain ⟨ξ, j, hj, d, hd, rfl⟩ := (hmemF y).mp hy
      change x.1 = p ^ (j + 1) * d.1 at hxy
      exact absurd (hxy ▸ dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) d.1)
        (hB x hx).2.2
    · -- F, P
      obtain ⟨ξ, i, hi, d, hd, rfl⟩ := (hmemF x).mp hx
      obtain ⟨j, hj, rfl⟩ := (hmemP y).mp hy
      change p ^ (i + 1) * d.1 = p ^ (j + 1) at hxy
      have hpow : p ^ (i + 1) * d.1 = p ^ (j + 1) * 1 := by simpa using hxy
      obtain ⟨-, hone⟩ := p_pow_mul_inj p i j d.1 1 hp (hL ξ d hd).2.2
        hp.not_dvd_one hpow
      have := (hL ξ d hd).1
      omega
    · -- F, Q
      obtain ⟨ξ, i, hi, d, hd, rfl⟩ := (hmemF x).mp hx
      obtain ⟨j, hj, rfl⟩ := (hmemQ y).mp hy
      change p ^ (i + 1) * d.1 = p ^ j * q at hxy
      have hdvd : q ∣ p ^ (i + 1) * d.1 := hxy ▸ dvd_mul_left q (p ^ j)
      exact absurd hdvd (hqprime.not_dvd_mul
        (prime_not_dvd_prime_pow hp hqprime hq_ne_p (i + 1))
        (hq_not_dvd_L ξ d hd))
    · -- F, B
      obtain ⟨ξ, i, hi, d, hd, rfl⟩ := (hmemF x).mp hx
      change p ^ (i + 1) * d.1 = y.1 at hxy
      exact absurd (hxy ▸ dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero i)) d.1)
        (hB y hy).2.2
    · -- F, F
      obtain ⟨ξ, i, hi, d, hd, rfl⟩ := (hmemF x).mp hx
      obtain ⟨η, j, hj, e, he, rfl⟩ := (hmemF y).mp hy
      change p ^ (i + 1) * d.1 = p ^ (j + 1) * e.1 at hxy
      obtain ⟨hij, hde⟩ := p_pow_mul_inj p i j d.1 e.1 hp
        (hL ξ d hd).2.2 (hL η e he).2.2 hxy
      have hξη : ξ = η := (hLdist ξ η d hd e he hde).1
      have hcdeq : d = e := (hLdist ξ η d hd e he hde).2
      rw [hξη, hij, hcdeq]
  -- coverage
  have cover : ∀ z : ℤ, ∃ c ∈ C, (c.1 : ℤ) ∣ z - c.2 := by
    intro z
    by_cases hhigh : ((p : ℤ) ^ (q - 1)) ∣ z
    · -- high p-adic valuation: use the p^i q family
      let i : Fin q := ⟨z.natMod (q : ℤ), by
        simpa using Int.natMod_lt (m := z) (n := q) hqprime.ne_zero⟩
      have hiZ : ((i.val : ℤ)) = z % (q : ℤ) := by
        dsimp [i, Int.natMod]
        exact Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hqprime.ne_zero))
      have hqz : (q : ℤ) ∣ z - (i.val : ℤ) := by
        rw [hiZ]
        refine ⟨z / (q : ℤ), ?_⟩
        have h := Int.emod_add_mul_ediv z (q : ℤ)
        linarith
      have hi_le : i.val ≤ q - 1 := by omega
      have hpi : ((p : ℤ) ^ i.val) ∣ z :=
        dvd_trans (pow_dvd_pow (p : ℤ) hi_le) hhigh
      have hps : ((p : ℤ) ^ i.val) ∣ s i.val := by
        simpa using (hs i.val).1
      have hqs : (q : ℤ) ∣ s i.val - (i.val : ℤ) := (hs i.val).2
      have hpzs : ((p : ℤ) ^ i.val) ∣ z - s i.val := Int.dvd_sub hpi hps
      have hqzs : (q : ℤ) ∣ z - s i.val := by
        have heq : z - s i.val = (z - (i.val : ℤ)) - (s i.val - (i.val : ℤ)) := by ring
        rw [heq]
        exact Int.dvd_sub hqz hqs
      have hmul : ((p : ℤ) ^ i.val * (q : ℤ)) ∣ z - s i.val :=
        (hcopQ i.val).isCoprime.mul_dvd hpzs hqzs
      refine ⟨(p ^ i.val * q, s i.val), ?_, ?_⟩
      · rw [hmemC]
        exact Or.inr (Or.inl ((hmemQ _).mpr ⟨i.val, i.isLt, rfl⟩))
      · have hcast : (((p ^ i.val * q : ℕ) : ℤ)) = (p : ℤ) ^ i.val * (q : ℤ) := by
          simp [Nat.cast_mul, Nat.cast_pow]
        rw [hcast]
        exact hmul
    · -- low p-adic valuation: find the maximal power of p dividing z
      let Ico : Finset ℕ := (Finset.range (q - 1)).filter (fun i => ((p : ℤ) ^ i) ∣ z)
      have hIne : Ico.Nonempty := by
        refine ⟨0, ?_⟩
        simp only [Ico, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by simp⟩
      let i0 : ℕ := Ico.max' hIne
      have hi0mem : i0 ∈ Ico := Finset.max'_mem Ico hIne
      have hi0range : i0 < q - 1 := by
        have := (Finset.mem_filter.mp hi0mem).1
        simpa using this
      have hi0dvd : ((p : ℤ) ^ i0) ∣ z := (Finset.mem_filter.mp hi0mem).2
      have hi0max : ∀ i, i < q - 1 → ((p : ℤ) ^ i) ∣ z → i ≤ i0 := by
        intro i hi hd
        exact Finset.le_max' Ico i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hd⟩)
      have hnotsucc : ¬ ((p : ℤ) ^ (i0 + 1)) ∣ z := by
        intro h
        have hlt : i0 + 1 < q - 1 := by
          by_contra hcon
          have heq : i0 + 1 = q - 1 := by omega
          exact hhigh (heq ▸ h)
        have := hi0max (i0 + 1) hlt h
        omega
      let u : ℤ := z / (p : ℤ) ^ i0
      have hzdecomp : z = (p : ℤ) ^ i0 * u := by
        have h := Int.ediv_mul_cancel (a := z) (b := (p : ℤ) ^ i0) hi0dvd
        dsimp [u]
        calc z = z / (p : ℤ) ^ i0 * (p : ℤ) ^ i0 := h.symm
          _ = (p : ℤ) ^ i0 * (z / (p : ℤ) ^ i0) := by ring
      have hu_notdvd : ¬ (p : ℤ) ∣ u := by
        intro hpu
        apply hnotsucc
        obtain ⟨k, hk⟩ := hpu
        refine ⟨k, ?_⟩
        rw [hzdecomp, hk, pow_succ]
        ring
      let ξ : Fin p := ⟨u.natMod (p : ℤ), by
        simpa using Int.natMod_lt (m := u) (n := p) hp.ne_zero⟩
      have hξZ : ((ξ.val : ℤ)) = u % (p : ℤ) := by
        dsimp [ξ, Int.natMod]
        exact Int.toNat_of_nonneg (Int.emod_nonneg u (by exact_mod_cast hp.ne_zero))
      have hpuξ : (p : ℤ) ∣ u - (ξ.val : ℤ) := by
        rw [hξZ]
        refine ⟨u / (p : ℤ), ?_⟩
        have h := Int.emod_add_mul_ediv u (p : ℤ)
        linarith
      have hξpos : ξ.val ≠ 0 := by
        intro h0
        apply hu_notdvd
        apply Int.dvd_of_emod_eq_zero
        rw [← hξZ, h0]
        simp
      by_cases hξ1 : ξ.val = 1
      · -- residue 1: the pure p-power family
        have hpu1 : (p : ℤ) ∣ u - 1 := by simpa [hξ1] using hpuξ
        refine ⟨(p ^ (i0 + 1), (p : ℤ) ^ i0), ?_, ?_⟩
        · rw [hmemC]
          exact Or.inl ((hmemP _).mpr ⟨i0, hi0range, rfl⟩)
        · have hdiv : ((p : ℤ) ^ (i0 + 1)) ∣ z - (p : ℤ) ^ i0 := by
            obtain ⟨k, hk⟩ := hpu1
            have hmul : ((p : ℤ) ^ (i0 + 1)) ∣ (p : ℤ) ^ i0 * (u - 1) := by
              refine ⟨k, ?_⟩
              rw [hk, pow_succ]
              ring
            have heq : z - (p : ℤ) ^ i0 = (p : ℤ) ^ i0 * (u - 1) := by
              rw [hzdecomp]; ring
            rwa [heq]
          have hcast : (((p ^ (i0 + 1) : ℕ) : ℤ)) = (p : ℤ) ^ (i0 + 1) := by
            simp [Nat.cast_pow]
          rw [hcast]
          exact hdiv
      · -- residue xi >= 2: use the covering of the fibre L xi
        have hξ2 : 2 ≤ ξ.val := by
          have hlt := ξ.isLt
          omega
        obtain hBcase | hLcase := hcover ξ hξ2 z
        · obtain ⟨c, hcB, hdiv⟩ := hBcase
          exact ⟨c, (hmemC _).mpr (Or.inr (Or.inr (Or.inl hcB))), hdiv⟩
        · obtain ⟨c, hcL, hdiv⟩ := hLcase
          have hspec := hR ξ i0 c (hcopF ξ i0 c hcL)
          have hzξ : ((p : ℤ) ^ (i0 + 1)) ∣ z - (ξ.val : ℤ) * (p : ℤ) ^ i0 := by
            obtain ⟨k, hk⟩ := hpuξ
            have heq : z - (ξ.val : ℤ) * (p : ℤ) ^ i0 =
                (p : ℤ) ^ i0 * (u - (ξ.val : ℤ)) := by
              rw [hzdecomp]; ring
            rw [heq]
            refine ⟨k, ?_⟩
            rw [hk, pow_succ]
            ring
          have hzr_p : ((p : ℤ) ^ (i0 + 1)) ∣ z - R ξ i0 c := by
            have heq : z - R ξ i0 c =
                (z - (ξ.val : ℤ) * (p : ℤ) ^ i0) -
                  (R ξ i0 c - (ξ.val : ℤ) * (p : ℤ) ^ i0) := by ring
            rw [heq]
            exact Int.dvd_sub hzξ hspec.1
          have hzr_c : (c.1 : ℤ) ∣ z - R ξ i0 c := by
            have heq : z - R ξ i0 c = (z - c.2) - (R ξ i0 c - c.2) := by ring
            rw [heq]
            exact Int.dvd_sub hdiv hspec.2
          have hmul : ((p : ℤ) ^ (i0 + 1) * (c.1 : ℤ)) ∣ z - R ξ i0 c :=
            (hcopF ξ i0 c hcL).isCoprime.mul_dvd hzr_p hzr_c
          refine ⟨(p ^ (i0 + 1) * c.1, R ξ i0 c), ?_, ?_⟩
          · rw [hmemC]
            exact Or.inr (Or.inr (Or.inr ((hmemF _).mpr
              ⟨ξ, i0, hi0range, c, hcL, rfl⟩)))
          · have hcast : (((p ^ (i0 + 1) * c.1 : ℕ) : ℤ)) =
                (p : ℤ) ^ (i0 + 1) * (c.1 : ℤ) := by
              simp [Nat.cast_mul, Nat.cast_pow]
            rw [hcast]
            exact hmul
  -- extract the covering system
  let S : Finset ℕ := C.image (fun c => c.1)
  let a : ℕ → ℤ := fun d => (C.filter (fun c => c.1 = d)).sum (fun c => c.2)
  refine ⟨S, a, ?_, ?_⟩
  · intro d hd
    have hd' : ∃ c ∈ C, c.1 = d := by
      simpa [S] using hd
    obtain ⟨c, hc, rfl⟩ := hd'
    exact hCvalid c hc
  · intro z
    obtain ⟨c, hc, hdiv⟩ := cover z
    refine ⟨c.1, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    · have haeq : a c.1 = c.2 := by
        dsimp [a]
        have hfilter : C.filter (fun d => d.1 = c.1) = {c} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hd, hdc⟩
            exact hCdist d hd c hc hdc
          · rintro rfl
            exact ⟨hc, rfl⟩
        rw [hfilter]
        simp
      rwa [haeq]
