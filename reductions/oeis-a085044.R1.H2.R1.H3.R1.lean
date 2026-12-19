import OMAReductions.R_oeis_a085044_R1_H2_R1

/-!
Multiplicative witnesses for step H3 of OEIS A085044 (`n % 8 = 4`, `3 ∣ n`,
`7 ∣ n`, `13 ∣ n`, `29 ∣ n`).

Exact-power witnesses at `(3, 7, 13, 29)` eliminate the entire squarefree-odd-part
branch `3 ∥ n, 7 ∥ n, 13 ∥ n, 29 ∥ n` via `(31668, 84, 31752)`, single-prime
obstructions `{19, 23, 241, 509}` when `3 ∥ n`, `{73}` when `7 ∥ n`,
`{103, 499}` when `13 ∥ n`, `{211, 379}` when `7 ∥ n` and `13 ∥ n`,
`{421}` when `29 ^ 2 ∥ n`, and `5 ∤ n` across `(36, 324)`, `(196, 4)`,
`(84, 1176)`, and `(156, 1014)`.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H3_R1

private lemma card_of_factors (L : List (ℕ × ℕ))
    (primes : ∀ x ∈ L, x.1.Prime)
    (cop : L.Pairwise (fun x y => Nat.Coprime x.1 y.1)) :
    ((L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod).divisors.card =
      (L.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := primes a (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp cop
    have hcop : Nat.Coprime (a.1 ^ a.2) (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      exact ((head b hb).pow_left _).pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, OMA.R_oeis_a085044_R1_H2_R1.tpp a.1 a.2 hp,
      ih (fun b hb => primes b (by simp [hb])) tail]

private lemma p2 : Nat.Prime 2 := Nat.prime_two
private lemma p3 : Nat.Prime 3 := Nat.prime_three
private lemma p5 : Nat.Prime 5 := Nat.prime_five
private lemma p7 : Nat.Prime 7 := OMA.R_oeis_a085044_R1_H2_R1.p7
private lemma p13 : Nat.Prime 13 := OMA.R_oeis_a085044_R1_H2_R1.p13
private lemma p29 : Nat.Prime 29 := OMA.R_oeis_a085044_R1_H2_R1.p29
private lemma p19 : Nat.Prime 19 := by norm_num1
private lemma p23 : Nat.Prime 23 := by norm_num1
private lemma p73 : Nat.Prime 73 := by norm_num1
private lemma p103 : Nat.Prime 103 := by norm_num1
private lemma p211 : Nat.Prime 211 := by norm_num1
private lemma p241 : Nat.Prime 241 := by norm_num1
private lemma p379 : Nat.Prime 379 := by norm_num1
private lemma p421 : Nat.Prime 421 := by norm_num1
private lemma p499 : Nat.Prime 499 := by norm_num1
private lemma p509 : Nat.Prime 509 := by norm_num1

private lemma liftMul (d b m : ℕ) (hb : 0 < b) (hm : 0 < m)
    (hd : Nat.Coprime d m) (hc : Nat.Coprime b m) (hs : Nat.Coprime (d + b) m)
    (h : d.divisors.card + b.divisors.card = (d + b).divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ (d * m).divisors.card + k.divisors.card = (d * m + k).divisors.card :=
  ⟨b * m, Nat.mul_pos hb hm, OMA.R_oeis_a085044_R1.lift d b m hd hc hs h⟩

private lemma pos_of_mod8 {d m : ℕ} (h8 : (d * m) % 8 = 4) : 0 < m :=
  Nat.pos_of_ne_zero (by rintro rfl; simp at h8)

private lemma cop2_of_mod8 {d m : ℕ} (hd : 4 ∣ d) (h8 : (d * m) % 8 = 4) : Nat.Coprime 2 m :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun hm => by
    have h8d : 8 ∣ d * m := by
      rw [show (8 : ℕ) = 4 * 2 by norm_num]
      exact mul_dvd_mul hd hm
    obtain ⟨t, ht⟩ := h8d
    rw [ht] at h8
    omega

private lemma cop_of_not_pow_dvd {p e q d m : ℕ} (hp : p.Prime) (hq : p ^ (e + 1) = q)
    (hd : p ^ e ∣ d) (hnd : ¬ q ∣ d * m) : Nat.Coprime p m :=
  hp.coprime_iff_not_dvd.mpr fun hm => hnd (hq ▸ by rw [pow_succ]; exact mul_dvd_mul hd hm)

private lemma cop_of_not_dvd {q d m : ℕ} (hq : q.Prime) (hnd : ¬ q ∣ d * m) :
    Nat.Coprime q m :=
  hq.coprime_iff_not_dvd.mpr fun hm => hnd (hm.trans (dvd_mul_left m d))

private lemma dvd_cop_mul {a b n : ℕ} (hc : Nat.Coprime a b) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n :=
  hc.mul_dvd_of_dvd_of_dvd ha hb

private lemma witness31668 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c7 : Nat.Coprime 7 m) (c13 : Nat.Coprime 13 m)
    (c29 : Nat.Coprime 29 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (31668 * m).divisors.card + k.divisors.card = (31668 * m + k).divisors.card := by
  have hd : Nat.Coprime 31668 m := by
    rw [show (31668 : ℕ) = 2 ^ 2 * (3 * (7 * (13 * 29))) by norm_num]
    exact (c2.pow_left 2).mul_left (c3.mul_left (c7.mul_left (c13.mul_left c29)))
  have hb : Nat.Coprime 84 m := by
    rw [show (84 : ℕ) = 2 ^ 2 * (3 * 7) by norm_num]
    exact (c2.pow_left 2).mul_left (c3.mul_left c7)
  have hs : Nat.Coprime (31668 + 84) m := by
    rw [show (31668 + 84 : ℕ) = 2 ^ 3 * (3 ^ 4 * 7 ^ 2) by norm_num]
    exact (c2.pow_left 3).mul_left ((c3.pow_left 4).mul_left (c7.pow_left 2))
  refine liftMul 31668 84 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1),(7,1),(13,1),(29,1)] (by simp [p2,p3,p7,p13,p29]) (by decide)
  have h2 := card_of_factors [(2,2),(3,1),(7,1)] (by simp [p2,p3,p7]) (by decide)
  have h3 := card_of_factors [(2,3),(3,4),(7,2)] (by simp [p2,p3,p7]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (31668 + 84 : ℕ) = 31752 by norm_num, h3]

private lemma witness19 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c19 : Nat.Coprime 19 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hd : Nat.Coprime 12 m := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact (c2.pow_left 2).mul_left c3
  have hb : Nat.Coprime 6144 m := by
    rw [show (6144 : ℕ) = 2 ^ 11 * 3 by norm_num]
    exact (c2.pow_left 11).mul_left c3
  have hs : Nat.Coprime (12 + 6144) m := by
    rw [show (12 + 6144 : ℕ) = 2 ^ 2 * (3 ^ 4 * 19) by norm_num]
    exact (c2.pow_left 2).mul_left ((c3.pow_left 4).mul_left c19)
  refine liftMul 12 6144 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1)] (by simp [p2,p3]) (by decide)
  have h2 := card_of_factors [(2,11),(3,1)] (by simp [p2,p3]) (by decide)
  have h3 := card_of_factors [(2,2),(3,4),(19,1)] (by simp [p2,p3,p19]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (12 + 6144 : ℕ) = 6156 by norm_num, h3]

private lemma witness23 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c23 : Nat.Coprime 23 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hd : Nat.Coprime 12 m := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact (c2.pow_left 2).mul_left c3
  have hb : Nat.Coprime 276 m := by
    rw [show (276 : ℕ) = 2 ^ 2 * (3 * 23) by norm_num]
    exact (c2.pow_left 2).mul_left (c3.mul_left c23)
  have hs : Nat.Coprime (12 + 276) m := by
    rw [show (12 + 276 : ℕ) = 2 ^ 5 * 3 ^ 2 by norm_num]
    exact (c2.pow_left 5).mul_left (c3.pow_left 2)
  refine liftMul 12 276 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1)] (by simp [p2,p3]) (by decide)
  have h2 := card_of_factors [(2,2),(3,1),(23,1)] (by simp [p2,p3,p23]) (by decide)
  have h3 := card_of_factors [(2,5),(3,2)] (by simp [p2,p3]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (12 + 276 : ℕ) = 288 by norm_num, h3]

private lemma witness241 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c241 : Nat.Coprime 241 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hd : Nat.Coprime 12 m := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact (c2.pow_left 2).mul_left c3
  have hb : Nat.Coprime 1446 m := by
    rw [show (1446 : ℕ) = 2 * (3 * 241) by norm_num]
    exact c2.mul_left (c3.mul_left c241)
  have hs : Nat.Coprime (12 + 1446) m := by
    rw [show (12 + 1446 : ℕ) = 2 * 3 ^ 6 by norm_num]
    exact c2.mul_left (c3.pow_left 6)
  refine liftMul 12 1446 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1)] (by simp [p2,p3]) (by decide)
  have h2 := card_of_factors [(2,1),(3,1),(241,1)] (by simp [p2,p3,p241]) (by decide)
  have h3 := card_of_factors [(2,1),(3,6)] (by simp [p2,p3]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (12 + 1446 : ℕ) = 1458 by norm_num, h3]

private lemma witness509 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c509 : Nat.Coprime 509 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have hd : Nat.Coprime 12 m := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]
    exact (c2.pow_left 2).mul_left c3
  have hb : Nat.Coprime 2036 m := by
    rw [show (2036 : ℕ) = 2 ^ 2 * 509 by norm_num]
    exact (c2.pow_left 2).mul_left c509
  have hs : Nat.Coprime (12 + 2036) m := by
    rw [show (12 + 2036 : ℕ) = 2 ^ 11 by norm_num]
    exact c2.pow_left 11
  refine liftMul 12 2036 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1)] (by simp [p2,p3]) (by decide)
  have h2 := card_of_factors [(2,2),(509,1)] (by simp [p2,p509]) (by decide)
  have h3 := card_of_factors [(2,11)] (by simp [p2]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (12 + 2036 : ℕ) = 2048 by norm_num, h3]

private lemma witness73 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c7 : Nat.Coprime 7 m) (c73 : Nat.Coprime 73 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (28 * m).divisors.card + k.divisors.card = (28 * m + k).divisors.card := by
  have hd : Nat.Coprime 28 m := by
    rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num]
    exact (c2.pow_left 2).mul_left c7
  have hb : Nat.Coprime 14308 m := by
    rw [show (14308 : ℕ) = 2 ^ 2 * (7 ^ 2 * 73) by norm_num]
    exact (c2.pow_left 2).mul_left ((c7.pow_left 2).mul_left c73)
  have hs : Nat.Coprime (28 + 14308) m := by
    rw [show (28 + 14308 : ℕ) = 2 ^ 11 * 7 by norm_num]
    exact (c2.pow_left 11).mul_left c7
  refine liftMul 28 14308 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(7,1)] (by simp [p2,p7]) (by decide)
  have h2 := card_of_factors [(2,2),(7,2),(73,1)] (by simp [p2,p7,p73]) (by decide)
  have h3 := card_of_factors [(2,11),(7,1)] (by simp [p2,p7]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (28 + 14308 : ℕ) = 14336 by norm_num, h3]

private lemma witness103 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c13 : Nat.Coprime 13 m) (c103 : Nat.Coprime 103 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (52 * m).divisors.card + k.divisors.card = (52 * m + k).divisors.card := by
  have hd : Nat.Coprime 52 m := by
    rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num]
    exact (c2.pow_left 2).mul_left c13
  have hb : Nat.Coprime 5356 m := by
    rw [show (5356 : ℕ) = 2 ^ 2 * (13 * 103) by norm_num]
    exact (c2.pow_left 2).mul_left (c13.mul_left c103)
  have hs : Nat.Coprime (52 + 5356) m := by
    rw [show (52 + 5356 : ℕ) = 2 ^ 5 * 13 ^ 2 by norm_num]
    exact (c2.pow_left 5).mul_left (c13.pow_left 2)
  refine liftMul 52 5356 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(13,1)] (by simp [p2,p13]) (by decide)
  have h2 := card_of_factors [(2,2),(13,1),(103,1)] (by simp [p2,p13,p103]) (by decide)
  have h3 := card_of_factors [(2,5),(13,2)] (by simp [p2,p13]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (52 + 5356 : ℕ) = 5408 by norm_num, h3]

private lemma witness499 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c13 : Nat.Coprime 13 m) (c499 : Nat.Coprime 499 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (52 * m).divisors.card + k.divisors.card = (52 * m + k).divisors.card := by
  have hd : Nat.Coprime 52 m := by
    rw [show (52 : ℕ) = 2 ^ 2 * 13 by norm_num]
    exact (c2.pow_left 2).mul_left c13
  have hb : Nat.Coprime 1996 m := by
    rw [show (1996 : ℕ) = 2 ^ 2 * 499 by norm_num]
    exact (c2.pow_left 2).mul_left c499
  have hs : Nat.Coprime (52 + 1996) m := by
    rw [show (52 + 1996 : ℕ) = 2 ^ 11 by norm_num]
    exact c2.pow_left 11
  refine liftMul 52 1996 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(13,1)] (by simp [p2,p13]) (by decide)
  have h2 := card_of_factors [(2,2),(499,1)] (by simp [p2,p499]) (by decide)
  have h3 := card_of_factors [(2,11)] (by simp [p2]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (52 + 1996 : ℕ) = 2048 by norm_num, h3]

private lemma witness211 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c7 : Nat.Coprime 7 m) (c13 : Nat.Coprime 13 m) (c211 : Nat.Coprime 211 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (364 * m).divisors.card + k.divisors.card = (364 * m + k).divisors.card := by
  have hd : Nat.Coprime 364 m := by
    rw [show (364 : ℕ) = 2 ^ 2 * (7 * 13) by norm_num]
    exact (c2.pow_left 2).mul_left (c7.mul_left c13)
  have hb : Nat.Coprime 5908 m := by
    rw [show (5908 : ℕ) = 2 ^ 2 * (7 * 211) by norm_num]
    exact (c2.pow_left 2).mul_left (c7.mul_left c211)
  have hs : Nat.Coprime (364 + 5908) m := by
    rw [show (364 + 5908 : ℕ) = 2 ^ 7 * 7 ^ 2 by norm_num]
    exact (c2.pow_left 7).mul_left (c7.pow_left 2)
  refine liftMul 364 5908 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(7,1),(13,1)] (by simp [p2,p7,p13]) (by decide)
  have h2 := card_of_factors [(2,2),(7,1),(211,1)] (by simp [p2,p7,p211]) (by decide)
  have h3 := card_of_factors [(2,7),(7,2)] (by simp [p2,p7]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (364 + 5908 : ℕ) = 6272 by norm_num, h3]

private lemma witness379 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c7 : Nat.Coprime 7 m) (c13 : Nat.Coprime 13 m) (c379 : Nat.Coprime 379 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (364 * m).divisors.card + k.divisors.card = (364 * m + k).divisors.card := by
  have hd : Nat.Coprime 364 m := by
    rw [show (364 : ℕ) = 2 ^ 2 * (7 * 13) by norm_num]
    exact (c2.pow_left 2).mul_left (c7.mul_left c13)
  have hb : Nat.Coprime 10612 m := by
    rw [show (10612 : ℕ) = 2 ^ 2 * (7 * 379) by norm_num]
    exact (c2.pow_left 2).mul_left (c7.mul_left c379)
  have hs : Nat.Coprime (364 + 10612) m := by
    rw [show (364 + 10612 : ℕ) = 2 ^ 5 * 7 ^ 3 by norm_num]
    exact (c2.pow_left 5).mul_left (c7.pow_left 3)
  refine liftMul 364 10612 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(7,1),(13,1)] (by simp [p2,p7,p13]) (by decide)
  have h2 := card_of_factors [(2,2),(7,1),(379,1)] (by simp [p2,p7,p379]) (by decide)
  have h3 := card_of_factors [(2,5),(7,3)] (by simp [p2,p7]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (364 + 10612 : ℕ) = 10976 by norm_num, h3]

private lemma witness36 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c5 : Nat.Coprime 5 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (36 * m).divisors.card + k.divisors.card = (36 * m + k).divisors.card := by
  have hd : Nat.Coprime 36 m := by
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num]
    exact (c2.pow_left 2).mul_left (c3.pow_left 2)
  have hb : Nat.Coprime 324 m := by
    rw [show (324 : ℕ) = 2 ^ 2 * 3 ^ 4 by norm_num]
    exact (c2.pow_left 2).mul_left (c3.pow_left 4)
  have hs : Nat.Coprime (36 + 324) m := by
    rw [show (36 + 324 : ℕ) = 2 ^ 3 * (3 ^ 2 * 5) by norm_num]
    exact (c2.pow_left 3).mul_left ((c3.pow_left 2).mul_left c5)
  refine liftMul 36 324 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,2)] (by simp [p2,p3]) (by decide)
  have h2 := card_of_factors [(2,2),(3,4)] (by simp [p2,p3]) (by decide)
  have h3 := card_of_factors [(2,3),(3,2),(5,1)] (by simp [p2,p3,p5]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (36 + 324 : ℕ) = 360 by norm_num, h3]

private lemma witness196 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c7 : Nat.Coprime 7 m) (c5 : Nat.Coprime 5 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (196 * m).divisors.card + k.divisors.card = (196 * m + k).divisors.card := by
  have hd : Nat.Coprime 196 m := by
    rw [show (196 : ℕ) = 2 ^ 2 * 7 ^ 2 by norm_num]
    exact (c2.pow_left 2).mul_left (c7.pow_left 2)
  have hb : Nat.Coprime 4 m := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact c2.pow_left 2
  have hs : Nat.Coprime (196 + 4) m := by
    rw [show (196 + 4 : ℕ) = 2 ^ 3 * 5 ^ 2 by norm_num]
    exact (c2.pow_left 3).mul_left (c5.pow_left 2)
  refine liftMul 196 4 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(7,2)] (by simp [p2,p7]) (by decide)
  have h2 := card_of_factors [(2,2)] (by simp [p2]) (by decide)
  have h3 := card_of_factors [(2,3),(5,2)] (by simp [p2,p5]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (196 + 4 : ℕ) = 200 by norm_num, h3]

private lemma witness84 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c7 : Nat.Coprime 7 m) (c5 : Nat.Coprime 5 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (84 * m).divisors.card + k.divisors.card = (84 * m + k).divisors.card := by
  have hd : Nat.Coprime 84 m := by
    rw [show (84 : ℕ) = 2 ^ 2 * (3 * 7) by norm_num]
    exact (c2.pow_left 2).mul_left (c3.mul_left c7)
  have hb : Nat.Coprime 1176 m := by
    rw [show (1176 : ℕ) = 2 ^ 3 * (3 * 7 ^ 2) by norm_num]
    exact (c2.pow_left 3).mul_left (c3.mul_left (c7.pow_left 2))
  have hs : Nat.Coprime (84 + 1176) m := by
    rw [show (84 + 1176 : ℕ) = 2 ^ 2 * (3 ^ 2 * (5 * 7)) by norm_num]
    exact (c2.pow_left 2).mul_left ((c3.pow_left 2).mul_left (c5.mul_left c7))
  refine liftMul 84 1176 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1),(7,1)] (by simp [p2,p3,p7]) (by decide)
  have h2 := card_of_factors [(2,3),(3,1),(7,2)] (by simp [p2,p3,p7]) (by decide)
  have h3 := card_of_factors [(2,2),(3,2),(5,1),(7,1)] (by simp [p2,p3,p5,p7]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (84 + 1176 : ℕ) = 1260 by norm_num, h3]

private lemma witness156 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c3 : Nat.Coprime 3 m) (c13 : Nat.Coprime 13 m) (c5 : Nat.Coprime 5 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (156 * m).divisors.card + k.divisors.card = (156 * m + k).divisors.card := by
  have hd : Nat.Coprime 156 m := by
    rw [show (156 : ℕ) = 2 ^ 2 * (3 * 13) by norm_num]
    exact (c2.pow_left 2).mul_left (c3.mul_left c13)
  have hb : Nat.Coprime 1014 m := by
    rw [show (1014 : ℕ) = 2 * (3 * 13 ^ 2) by norm_num]
    exact c2.mul_left (c3.mul_left (c13.pow_left 2))
  have hs : Nat.Coprime (156 + 1014) m := by
    rw [show (156 + 1014 : ℕ) = 2 * (3 ^ 2 * (5 * 13)) by norm_num]
    exact c2.mul_left ((c3.pow_left 2).mul_left (c5.mul_left c13))
  refine liftMul 156 1014 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(3,1),(13,1)] (by simp [p2,p3,p13]) (by decide)
  have h2 := card_of_factors [(2,1),(3,1),(13,2)] (by simp [p2,p3,p13]) (by decide)
  have h3 := card_of_factors [(2,1),(3,2),(5,1),(13,1)] (by simp [p2,p3,p5,p13]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (156 + 1014 : ℕ) = 1170 by norm_num, h3]

private lemma witness421 (m : ℕ) (hm : 0 < m) (c2 : Nat.Coprime 2 m)
    (c29 : Nat.Coprime 29 m) (c421 : Nat.Coprime 421 m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (3364 * m).divisors.card + k.divisors.card = (3364 * m + k).divisors.card := by
  have hd : Nat.Coprime 3364 m := by
    rw [show (3364 : ℕ) = 2 ^ 2 * 29 ^ 2 by norm_num]
    exact (c2.pow_left 2).mul_left (c29.pow_left 2)
  have hb : Nat.Coprime 2829124 m := by
    rw [show (2829124 : ℕ) = 2 ^ 2 * 29 ^ 4 by norm_num]
    exact (c2.pow_left 2).mul_left (c29.pow_left 4)
  have hs : Nat.Coprime (3364 + 2829124) m := by
    rw [show (3364 + 2829124 : ℕ) = 2 ^ 3 * (29 ^ 2 * 421) by norm_num]
    exact (c2.pow_left 3).mul_left ((c29.pow_left 2).mul_left c421)
  refine liftMul 3364 2829124 m (by norm_num) hm hd hb hs ?_
  have h1 := card_of_factors [(2,2),(29,2)] (by simp [p2,p29]) (by decide)
  have h2 := card_of_factors [(2,2),(29,4)] (by simp [p2,p29]) (by decide)
  have h3 := card_of_factors [(2,3),(29,2),(421,1)] (by simp [p2,p29,p421]) (by decide)
  norm_num at h1 h2 h3
  rw [h1, h2, show (3364 + 2829124 : ℕ) = 2832488 by norm_num, h3]

/-- Squarefree `3 ∥ n` branch: `19, 23, 241, 509` all divide `n`, at least one of
`49, 169, 841` divides `n`, and exact-exponent `5, 73, 103, 499, 421` constraints hold. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → ¬ 9 ∣ n → 7 ∣ n → 13 ∣ n → 29 ∣ n →
    19 ∣ n → 23 ∣ n → 241 ∣ n → 509 ∣ n → (49 ∣ n ∨ 169 ∣ n ∨ 841 ∣ n) →
    (¬ 49 ∣ n → 5 ∣ n ∧ 73 ∣ n) → (¬ 169 ∣ n → 5 ∣ n ∧ 103 ∣ n ∧ 499 ∣ n) →
    (49 ∣ n → ¬ 343 ∣ n → 5 ∣ n) → (841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- Branch `9 ∣ n` and `13 ∥ n`: `103, 499` divide `n`, with conditional `5, 73, 211, 379, 421`. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 169 ∣ n → 29 ∣ n →
    103 ∣ n → 499 ∣ n → (¬ 27 ∣ n → 5 ∣ n) →
    (¬ 49 ∣ n → 73 ∣ n ∧ 211 ∣ n ∧ 379 ∣ n) →
    (49 ∣ n → ¬ 343 ∣ n → 5 ∣ n) → (841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- Branch `9 ∣ n`, `169 ∣ n`, and `7 ∥ n`: `73` divides `n`, with conditional `5, 421`. -/
def H3 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → 7 ∣ n → ¬ 49 ∣ n → 169 ∣ n → 29 ∣ n →
    73 ∣ n → (¬ 27 ∣ n → 5 ∣ n) → (841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- Deep branch `9 ∣ n`, `49 ∣ n`, `169 ∣ n`, and `29 ∣ n` with conditional `5, 421`. -/
def H4 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → 49 ∣ n → 169 ∣ n → 29 ∣ n →
    (¬ 27 ∣ n → 5 ∣ n) → (¬ 343 ∣ n → 5 ∣ n) → (841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hn8 h3n h7n h13n h29n
  have h4n : 4 ∣ n := by omega
  have solve12 : ¬ 9 ∣ n → (¬ 19 ∣ n ∨ ¬ 23 ∣ n ∨ ¬ 241 ∣ n ∨ ¬ 509 ∣ n) →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro hn9 hmiss
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 4 3) h4n h3n
    rw [hmEq] at hn8 hn9 hmiss ⊢
    have hm := pos_of_mod8 hn8
    have c2 := cop2_of_mod8 (by norm_num : 4 ∣ 12) hn8
    have c3 := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ 2 = 9) (by norm_num : 3 ^ 1 ∣ 12) hn9
    rcases hmiss with h19 | h23 | h241 | h509
    · exact witness19 m hm c2 c3 (cop_of_not_dvd p19 h19)
    · exact witness23 m hm c2 c3 (cop_of_not_dvd p23 h23)
    · exact witness241 m hm c2 c3 (cop_of_not_dvd p241 h241)
    · exact witness509 m hm c2 c3 (cop_of_not_dvd p509 h509)
  have solve73 : ¬ 49 ∣ n → ¬ 73 ∣ n →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro hn49 hn73
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 4 7) h4n h7n
    rw [hmEq] at hn8 hn49 hn73 ⊢
    exact witness73 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
      (cop_of_not_pow_dvd p7 (by norm_num : 7 ^ 2 = 49) (by norm_num : 7 ^ 1 ∣ 28) hn49)
      (cop_of_not_dvd p73 hn73)
  have solve52 : ¬ 169 ∣ n → (¬ 103 ∣ n ∨ ¬ 499 ∣ n) →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro hn169 hmiss
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 4 13) h4n h13n
    rw [hmEq] at hn8 hn169 hmiss ⊢
    have hm := pos_of_mod8 hn8
    have c2 := cop2_of_mod8 (by norm_num : 4 ∣ 52) hn8
    have c13 := cop_of_not_pow_dvd p13 (by norm_num : 13 ^ 2 = 169) (by norm_num : 13 ^ 1 ∣ 52) hn169
    rcases hmiss with h103 | h499
    · exact witness103 m hm c2 c13 (cop_of_not_dvd p103 h103)
    · exact witness499 m hm c2 c13 (cop_of_not_dvd p499 h499)
  have solve364 : ¬ 49 ∣ n → ¬ 169 ∣ n → (¬ 211 ∣ n ∨ ¬ 379 ∣ n) →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro hn49 hn169 hmiss
    have h28 : 28 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 7) h4n h7n
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 28 13) h28 h13n
    rw [hmEq] at hn8 hn49 hn169 hmiss ⊢
    have hm := pos_of_mod8 hn8
    have c2 := cop2_of_mod8 (by norm_num : 4 ∣ 364) hn8
    have c7 := cop_of_not_pow_dvd p7 (by norm_num : 7 ^ 2 = 49) (by norm_num : 7 ^ 1 ∣ 364) hn49
    have c13 := cop_of_not_pow_dvd p13 (by norm_num : 13 ^ 2 = 169) (by norm_num : 13 ^ 1 ∣ 364) hn169
    rcases hmiss with h211 | h379
    · exact witness211 m hm c2 c7 c13 (cop_of_not_dvd p211 h211)
    · exact witness379 m hm c2 c7 c13 (cop_of_not_dvd p379 h379)
  have solve36 : 9 ∣ n → ¬ 27 ∣ n → ¬ 5 ∣ n →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro h9n hn27 hn5
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n h9n
    rw [hmEq] at hn8 hn27 hn5 ⊢
    exact witness36 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
      (cop_of_not_pow_dvd p3 (by norm_num : 3 ^ 3 = 27) (by norm_num : 3 ^ 2 ∣ 36) hn27)
      (cop_of_not_dvd p5 hn5)
  have solve196 : 49 ∣ n → ¬ 343 ∣ n → ¬ 5 ∣ n →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro h49n hn343 hn5
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 4 49) h4n h49n
    rw [hmEq] at hn8 hn343 hn5 ⊢
    exact witness196 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
      (cop_of_not_pow_dvd p7 (by norm_num : 7 ^ 3 = 343) (by norm_num : 7 ^ 2 ∣ 196) hn343)
      (cop_of_not_dvd p5 hn5)
  have solve84 : ¬ 9 ∣ n → ¬ 49 ∣ n → ¬ 5 ∣ n →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro hn9 hn49 hn5
    have h12 : 12 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 3) h4n h3n
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 12 7) h12 h7n
    rw [hmEq] at hn8 hn9 hn49 hn5 ⊢
    exact witness84 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
      (cop_of_not_pow_dvd p3 (by norm_num : 3 ^ 2 = 9) (by norm_num : 3 ^ 1 ∣ 84) hn9)
      (cop_of_not_pow_dvd p7 (by norm_num : 7 ^ 2 = 49) (by norm_num : 7 ^ 1 ∣ 84) hn49)
      (cop_of_not_dvd p5 hn5)
  have solve156 : ¬ 9 ∣ n → ¬ 169 ∣ n → ¬ 5 ∣ n →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro hn9 hn169 hn5
    have h12 : 12 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 3) h4n h3n
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 12 13) h12 h13n
    rw [hmEq] at hn8 hn9 hn169 hn5 ⊢
    exact witness156 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
      (cop_of_not_pow_dvd p3 (by norm_num : 3 ^ 2 = 9) (by norm_num : 3 ^ 1 ∣ 156) hn9)
      (cop_of_not_pow_dvd p13 (by norm_num : 13 ^ 2 = 169) (by norm_num : 13 ^ 1 ∣ 156) hn169)
      (cop_of_not_dvd p5 hn5)
  have solve421 : 841 ∣ n → ¬ 24389 ∣ n → ¬ 421 ∣ n →
      ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
    intro h841n hn24389 hn421
    obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 4 841) h4n h841n
    rw [hmEq] at hn8 hn24389 hn421 ⊢
    exact witness421 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
      (cop_of_not_pow_dvd p29 (by norm_num : 29 ^ 3 = 24389) (by norm_num : 29 ^ 2 ∣ 3364) hn24389)
      (cop_of_not_dvd p421 hn421)
  by_cases h9n : 9 ∣ n
  · by_cases h169n : 169 ∣ n
    · by_cases h49n : 49 ∣ n
      · by_cases c27 : ¬ 27 ∣ n → 5 ∣ n
        · by_cases c343 : ¬ 343 ∣ n → 5 ∣ n
          · by_cases c421 : 841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n
            · exact h4 n hn8 h9n h49n h169n h29n c27 c343 c421
            · push Not at c421
              exact solve421 c421.1 c421.2.1 c421.2.2
          · push Not at c343
            exact solve196 h49n c343.1 c343.2
        · push Not at c27
          exact solve36 h9n c27.1 c27.2
      · by_cases d73 : 73 ∣ n
        · by_cases c27 : ¬ 27 ∣ n → 5 ∣ n
          · by_cases c421 : 841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n
            · exact h3 n hn8 h9n h7n h49n h169n h29n d73 c27 c421
            · push Not at c421
              exact solve421 c421.1 c421.2.1 c421.2.2
          · push Not at c27
            exact solve36 h9n c27.1 c27.2
        · exact solve73 h49n d73
    · by_cases d103 : 103 ∣ n
      · by_cases d499 : 499 ∣ n
        · by_cases c27 : ¬ 27 ∣ n → 5 ∣ n
          · by_cases c49 : ¬ 49 ∣ n → 73 ∣ n ∧ 211 ∣ n ∧ 379 ∣ n
            · by_cases c343 : 49 ∣ n → ¬ 343 ∣ n → 5 ∣ n
              · by_cases c421 : 841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n
                · exact h2 n hn8 h9n h7n h13n h169n h29n d103 d499 c27 c49 c343 c421
                · push Not at c421
                  exact solve421 c421.1 c421.2.1 c421.2.2
              · push Not at c343
                exact solve196 c343.1 c343.2.1 c343.2.2
            · push Not at c49
              by_cases d73 : 73 ∣ n
              · by_cases d211 : 211 ∣ n
                · exact solve364 c49.1 h169n (Or.inr (c49.2 d73 d211))
                · exact solve364 c49.1 h169n (Or.inl d211)
              · exact solve73 c49.1 d73
          · push Not at c27
            exact solve36 h9n c27.1 c27.2
        · exact solve52 h169n (Or.inr d499)
      · exact solve52 h169n (Or.inl d103)
  · by_cases d19 : 19 ∣ n
    · by_cases d23 : 23 ∣ n
      · by_cases d241 : 241 ∣ n
        · by_cases d509 : 509 ∣ n
          · by_cases dsq : 49 ∣ n ∨ 169 ∣ n ∨ 841 ∣ n
            · by_cases c49 : ¬ 49 ∣ n → 5 ∣ n ∧ 73 ∣ n
              · by_cases c169 : ¬ 169 ∣ n → 5 ∣ n ∧ 103 ∣ n ∧ 499 ∣ n
                · by_cases c343 : 49 ∣ n → ¬ 343 ∣ n → 5 ∣ n
                  · by_cases c421 : 841 ∣ n → ¬ 24389 ∣ n → 421 ∣ n
                    · exact h1 n hn8 h3n h9n h7n h13n h29n d19 d23 d241 d509 dsq c49 c169 c343 c421
                    · push Not at c421
                      exact solve421 c421.1 c421.2.1 c421.2.2
                  · push Not at c343
                    exact solve196 c343.1 c343.2.1 c343.2.2
                · push Not at c169
                  by_cases d5 : 5 ∣ n
                  · by_cases d103 : 103 ∣ n
                    · exact solve52 c169.1 (Or.inr (c169.2 d5 d103))
                    · exact solve52 c169.1 (Or.inl d103)
                  · exact solve156 h9n c169.1 d5
              · push Not at c49
                by_cases d5 : 5 ∣ n
                · exact solve73 c49.1 (c49.2 d5)
                · exact solve84 h9n c49.1 d5
            · rw [not_or, not_or] at dsq
              have h12 : 12 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 3) h4n h3n
              have h84 : 84 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 12 7) h12 h7n
              have h1092 : 1092 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 84 13) h84 h13n
              obtain ⟨m, hmEq⟩ := dvd_cop_mul (by decide : Nat.Coprime 1092 29) h1092 h29n
              rw [hmEq] at hn8 h9n dsq ⊢
              exact witness31668 m (pos_of_mod8 hn8) (cop2_of_mod8 (by norm_num) hn8)
                (cop_of_not_pow_dvd p3 (by norm_num : 3 ^ 2 = 9) (by norm_num : 3 ^ 1 ∣ 31668) h9n)
                (cop_of_not_pow_dvd p7 (by norm_num : 7 ^ 2 = 49) (by norm_num : 7 ^ 1 ∣ 31668) dsq.1)
                (cop_of_not_pow_dvd p13 (by norm_num : 13 ^ 2 = 169) (by norm_num : 13 ^ 1 ∣ 31668) dsq.2.1)
                (cop_of_not_pow_dvd p29 (by norm_num : 29 ^ 2 = 841) (by norm_num : 29 ^ 1 ∣ 31668) dsq.2.2)
          · exact solve12 h9n (Or.inr (Or.inr (Or.inr d509)))
        · exact solve12 h9n (Or.inr (Or.inr (Or.inl d241)))
      · exact solve12 h9n (Or.inr (Or.inl d23))
    · exact solve12 h9n (Or.inl d19)

end OMA.R_oeis_a085044_R1_H2_R1_H3_R1
