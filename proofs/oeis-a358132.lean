import OMAStatements.S_oeis_a358132

open OMA.S_oeis_a358132 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a358132.main) := by
  rintro ⟨N, hN⟩
  let f (t : ℕ) := 9 * 2 ^ (18 + 60 * t)
  have fs (t : ℕ) : f (t + 1) = f t * 2 ^ 60 := by
    dsimp only [f]; rw [show 18 + 60 * (t + 1) = (18 + 60 * t) + 60 by omega, pow_add, mul_assoc]
  have fsum (t : ℕ) : sopfr (f t) = 42 + 120 * t := by
    unfold sopfr
    rw [(Nat.perm_primeFactorsList_mul (by decide : (9 : ℕ) ≠ 0) (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))).sum_eq,
      List.sum_append, show Nat.primeFactorsList 9 = [3, 3] from (by decide : Nat.Prime 3).primeFactorsList_pow 2,
      Nat.prime_two.primeFactorsList_pow, List.sum_replicate]; simp; omega
  have fb (t : ℕ) : 52 + 120 * t ≤ f t := by
    induction t with
    | zero => decide
    | succ t ih => rw [fs]; have := Nat.mul_le_mul_left (f t) (by decide : 4 ≤ 2 ^ 60); omega
  have fres {m : ℕ} (h : 2 ^ 60 % m = 1) (t : ℕ) : f t % m = f 0 % m := by
    induction t with
    | zero => rfl
    | succ t ih => rw [fs, Nat.mul_mod, h, mul_one, Nat.mod_mod, ih]
  have hmem : InSeq (f N) := hN (f N) (by have := fb N; omega)
    ⟨3 * 2 ^ (17 + 60 * N), by simp only [f, show 18 + 60 * N = 1 + (17 + 60 * N) by omega, pow_add]; ring⟩
    (by rw [fsum]; omega)
  rcases hmem with ⟨p, q, hp, hq, hsum, h1, h2, h3, h4⟩
  have hk5 : f N % 5 = 1 := (fres (by decide) N).trans (by decide)
  have hk11 : f N % 11 = 5 := (fres (by decide) N).trans (by decide)
  have hbn := fb N; have hsn := fsum N
  have hpq : 2 * (f N - 2) ≤ p * q := by
    have := hp.two_le; have := hq.two_le; zify [show 2 ≤ f N by omega] at hsum ⊢; nlinarith
  have nf {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hs : a + b = f N) : ¬ 5 ∣ a := fun hd => by
    have := (ha.eq_one_or_self_of_dvd 5 hd).resolve_left (by decide)
    have := (hb.eq_one_or_self_of_dvd 11 (by omega)).resolve_left (by decide); omega
  have hn : ¬ 5 ∣ p * q := (by decide : Nat.Prime 5).not_dvd_mul (nf hp hq hsum) (nf hq hp (by omega))
  have ex {n : ℕ} (hn : n.Prime) (hb : 5 < n) : ¬ 5 ∣ n := fun hd =>
    hb.ne ((hn.eq_one_or_self_of_dvd 5 hd).resolve_left (by decide))
  have := ex h1 (by omega); have := ex h2 (by omega); have := ex h3 (by omega); have := ex h4 (by omega)
  omega
