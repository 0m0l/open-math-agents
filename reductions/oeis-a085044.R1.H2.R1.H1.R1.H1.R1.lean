import OMAReductions.R_oeis_a085044_R1_H2_R1_H1_R1

/-!
Multiplicative exact-exponent witnesses for step H1 of `oeis-a085044.R1.H2.R1.H1.R1`
(`n % 8 = 4`, `9 | n`, `5 | n`, `29 | n`, `25 | n or 841 | n or 131 | n`).

Splits into four hypotheses `H1..H4` by `(27 | n)` and `(25 | n)`:
* `H1` (`9 || n`, `5 || n`): eliminated unless divisible by 9 primes `{13,17,23,37,43,73,211,631,991}`
  plus `{7,11,163,241}` when `29 || n` or `{157,421,431}` when `841 || n`.
* `H2` (`9 || n`, `25 | n`): `25 || n` needs `13 | n`, `125 || n` needs `{7,67,103,167,191,199,487}`,
  `625 || n` needs `13 | n`, `29 || n` needs `{7,11,17,163,673,1429}` (plus `431` if `25 || n`),
  and `841 || n` needs `421 | n`.
* `H3` (`27 | n`, `5 || n`): settles `27 || n`, `81 || n`, `243 || n` against prime obstructions.
* `H4` (`27 | n`, `25 | n`): completely eliminates `27 || n` and `25 || n` via `(2700, 112500, 115200)`,
  and settles higher exact-power branches against prime obstructions.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H1_R1_H1_R1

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

private lemma cop_of_list (L : List (ℕ × ℕ)) (m : ℕ)
    (hc : ∀ x ∈ L, Nat.Coprime x.1 m) :
    Nat.Coprime (L.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod m := by
  apply Nat.coprime_list_prod_left_iff.mpr
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  exact (hc x hx).pow_left _

private lemma liftList (d b s m : ℕ) (Ld Lb Ls : List (ℕ × ℕ))
    (hb : 0 < b) (hm : 0 < m)
    (ed : (Ld.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = d)
    (eb : (Lb.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = b)
    (es : (Ls.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = s)
    (hsum : d + b = s)
    (pd : ∀ x ∈ Ld, x.1.Prime) (cd : Ld.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (pb : ∀ x ∈ Lb, x.1.Prime) (cb : Lb.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (ps : ∀ x ∈ Ls, x.1.Prime) (cs : Ls.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (hd : ∀ x ∈ Ld, Nat.Coprime x.1 m)
    (hc : ∀ x ∈ Lb, Nat.Coprime x.1 m)
    (hs : ∀ x ∈ Ls, Nat.Coprime x.1 m)
    (hcnt : (Ld.map (fun x : ℕ × ℕ => x.2 + 1)).prod + (Lb.map (fun x : ℕ × ℕ => x.2 + 1)).prod =
            (Ls.map (fun x : ℕ × ℕ => x.2 + 1)).prod) :
    ∃ k : ℕ, 1 ≤ k ∧ (d * m).divisors.card + k.divisors.card = (d * m + k).divisors.card := by
  refine ⟨b * m, Nat.mul_pos hb hm, OMA.R_oeis_a085044_R1.lift d b m ?_ ?_ ?_ ?_⟩
  · rw [← ed]; exact cop_of_list Ld m hd
  · rw [← eb]; exact cop_of_list Lb m hc
  · rw [hsum, ← es]; exact cop_of_list Ls m hs
  · rw [hsum, ← es, ← ed, ← eb, card_of_factors Ld pd cd, card_of_factors Lb pb cb, card_of_factors Ls ps cs]
    exact hcnt

private lemma p2 : Nat.Prime 2 := Nat.prime_two
private lemma p3 : Nat.Prime 3 := Nat.prime_three
private lemma p5 : Nat.Prime 5 := Nat.prime_five
private lemma p7 : Nat.Prime 7 := OMA.R_oeis_a085044_R1_H2_R1.p7
private lemma p11 : Nat.Prime 11 := by norm_num1
private lemma p13 : Nat.Prime 13 := OMA.R_oeis_a085044_R1_H2_R1.p13
private lemma p17 : Nat.Prime 17 := by norm_num1
private lemma p19 : Nat.Prime 19 := by norm_num1
private lemma p23 : Nat.Prime 23 := by norm_num1
private lemma p29 : Nat.Prime 29 := OMA.R_oeis_a085044_R1_H2_R1.p29
private lemma p31 : Nat.Prime 31 := by norm_num1
private lemma p37 : Nat.Prime 37 := by norm_num1
private lemma p41 : Nat.Prime 41 := by norm_num1
private lemma p43 : Nat.Prime 43 := by norm_num1
private lemma p47 : Nat.Prime 47 := by norm_num1
private lemma p59 : Nat.Prime 59 := by norm_num1
private lemma p67 : Nat.Prime 67 := by norm_num1
private lemma p71 : Nat.Prime 71 := by norm_num1
private lemma p73 : Nat.Prime 73 := by norm_num1
private lemma p79 : Nat.Prime 79 := by norm_num1
private lemma p83 : Nat.Prime 83 := by norm_num1
private lemma p89 : Nat.Prime 89 := by norm_num1
private lemma p97 : Nat.Prime 97 := by norm_num1
private lemma p103 : Nat.Prime 103 := by norm_num1
private lemma p131 : Nat.Prime 131 := by norm_num1
private lemma p151 : Nat.Prime 151 := by norm_num1
private lemma p157 : Nat.Prime 157 := by norm_num1
private lemma p163 : Nat.Prime 163 := by norm_num1
private lemma p167 : Nat.Prime 167 := by norm_num1
private lemma p173 : Nat.Prime 173 := by norm_num1
private lemma p191 : Nat.Prime 191 := by norm_num1
private lemma p197 : Nat.Prime 197 := by norm_num1
private lemma p199 : Nat.Prime 199 := by norm_num1
private lemma p211 : Nat.Prime 211 := by norm_num1
private lemma p241 : Nat.Prime 241 := by norm_num1
private lemma p263 : Nat.Prime 263 := by norm_num1
private lemma p283 : Nat.Prime 283 := by norm_num1
private lemma p293 : Nat.Prime 293 := by norm_num1
private lemma p313 : Nat.Prime 313 := by norm_num1
private lemma p347 : Nat.Prime 347 := by norm_num1
private lemma p359 : Nat.Prime 359 := by norm_num1
private lemma p379 : Nat.Prime 379 := by norm_num1
private lemma p421 : Nat.Prime 421 := by norm_num1
private lemma p431 : Nat.Prime 431 := by norm_num1
private lemma p487 : Nat.Prime 487 := by norm_num1
private lemma p503 : Nat.Prime 503 := by norm_num1
private lemma p631 : Nat.Prime 631 := by norm_num1
private lemma p643 : Nat.Prime 643 := by norm_num1
private lemma p673 : Nat.Prime 673 := by norm_num1
private lemma p809 : Nat.Prime 809 := by norm_num1
private lemma p967 : Nat.Prime 967 := by norm_num1
private lemma p991 : Nat.Prime 991 := by norm_num1
private lemma p1429 : Nat.Prime 1429 := by norm_num1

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

private lemma w180_13 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd13 : ¬ 13 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c13 : Nat.Coprime 13 m := cop_of_not_dvd p13 hnd13
  exact liftList 180 121500 121680 m [(2,2),(3,2),(5,1)] [(2,2),(3,5),(5,3)] [(2,4),(3,2),(5,1),(13,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p13⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c13⟩) (by decide)

private lemma w180_17 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd17 : ¬ 17 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c17 : Nat.Coprime 17 m := cop_of_not_dvd p17 hnd17
  exact liftList 180 24300 24480 m [(2,2),(3,2),(5,1)] [(2,2),(3,5),(5,2)] [(2,5),(3,2),(5,1),(17,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p17⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c17⟩) (by decide)

private lemma w180_23 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd23 : ¬ 23 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c23 : Nat.Coprime 23 m := cop_of_not_dvd p23 hnd23
  exact liftList 180 103500 103680 m [(2,2),(3,2),(5,1)] [(2,2),(3,2),(5,3),(23,1)] [(2,8),(3,4),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p23⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c23⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w180_37 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd37 : ¬ 37 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c37 : Nat.Coprime 37 m := cop_of_not_dvd p37 hnd37
  exact liftList 180 179820 180000 m [(2,2),(3,2),(5,1)] [(2,2),(3,5),(5,1),(37,1)] [(2,5),(3,2),(5,4)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p37⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c37⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w180_43 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd43 : ¬ 43 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c43 : Nat.Coprime 43 m := cop_of_not_dvd p43 hnd43
  exact liftList 180 38700 38880 m [(2,2),(3,2),(5,1)] [(2,2),(3,2),(5,2),(43,1)] [(2,5),(3,5),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p43⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c43⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w180_73 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd73 : ¬ 73 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c73 : Nat.Coprime 73 m := cop_of_not_dvd p73 hnd73
  exact liftList 180 131220 131400 m [(2,2),(3,2),(5,1)] [(2,2),(3,8),(5,1)] [(2,3),(3,2),(5,2),(73,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p73⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c73⟩) (by decide)

private lemma w180_211 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd211 : ¬ 211 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c211 : Nat.Coprime 211 m := cop_of_not_dvd p211 hnd211
  exact liftList 180 7596 7776 m [(2,2),(3,2),(5,1)] [(2,2),(3,2),(211,1)] [(2,5),(3,5)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p211⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c211⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w180_631 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd631 : ¬ 631 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c631 : Nat.Coprime 631 m := cop_of_not_dvd p631 hnd631
  exact liftList 180 12620 12800 m [(2,2),(3,2),(5,1)] [(2,2),(5,1),(631,1)] [(2,9),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5, p631⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5, c631⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by decide)

private lemma w180_991 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd991 : ¬ 991 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 180) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 180) hnd5
  have c991 : Nat.Coprime 991 m := cop_of_not_dvd p991 hnd991
  exact liftList 180 19820 20000 m [(2,2),(3,2),(5,1)] [(2,2),(5,1),(991,1)] [(2,5),(5,4)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5, p991⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5, c991⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by decide)

private lemma w5220_7 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd7 : ¬ 7 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  have hdv2 : 5220 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 180 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 5220) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 5220) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 5220) hnd29
  have c7 : Nat.Coprime 7 m := cop_of_not_dvd p7 hnd7
  exact liftList 5220 4860 10080 m [(2,2),(3,2),(5,1),(29,1)] [(2,2),(3,5),(5,1)] [(2,5),(3,2),(5,1),(7,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p7⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c7⟩) (by decide)

private lemma w5220_11 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd11 : ¬ 11 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  have hdv2 : 5220 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 180 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 5220) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 5220) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 5220) hnd29
  have c11 : Nat.Coprime 11 m := cop_of_not_dvd p11 hnd11
  exact liftList 5220 60 5280 m [(2,2),(3,2),(5,1),(29,1)] [(2,2),(3,1),(5,1)] [(2,5),(3,1),(5,1),(11,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p11⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c11⟩) (by decide)

private lemma w5220_163 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd163 : ¬ 163 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  have hdv2 : 5220 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 180 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 5220) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 5220) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 5220) hnd29
  have c163 : Nat.Coprime 163 m := cop_of_not_dvd p163 hnd163
  exact liftList 5220 29340 34560 m [(2,2),(3,2),(5,1),(29,1)] [(2,2),(3,2),(5,1),(163,1)] [(2,8),(3,3),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p163⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c163⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w5220_241 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd241 : ¬ 241 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  have hdv2 : 5220 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 180 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 5220) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 5220) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 5220) hnd29
  have c241 : Nat.Coprime 241 m := cop_of_not_dvd p241 hnd241
  exact liftList 5220 43380 48600 m [(2,2),(3,2),(5,1),(29,1)] [(2,2),(3,2),(5,1),(241,1)] [(2,3),(3,5),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p241⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c241⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w151380_157 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 841 ∣ n) (hnd29 : ¬ 24389 ∣ n) (hnd157 : ¬ 157 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  have hdv2 : 151380 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 180 841) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 151380) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 151380) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (2 + 1) = 24389) (by norm_num : 29 ^ 2 ∣ 151380) hnd29
  have c157 : Nat.Coprime 157 m := cop_of_not_dvd p157 hnd157
  exact liftList 151380 2458620 2610000 m [(2,2),(3,2),(5,1),(29,2)] [(2,2),(3,3),(5,1),(29,1),(157,1)] [(2,4),(3,2),(5,4),(29,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29, p157⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29, c157⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by decide)

private lemma w151380_431 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 841 ∣ n) (hnd29 : ¬ 24389 ∣ n) (hnd431 : ¬ 431 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 180 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 5) hdv0 hd5
  have hdv2 : 151380 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 180 841) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 151380) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 151380) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (2 + 1) = 24389) (by norm_num : 29 ^ 2 ∣ 151380) hnd29
  have c431 : Nat.Coprime 431 m := cop_of_not_dvd p431 hnd431
  exact liftList 151380 449964 601344 m [(2,2),(3,2),(5,1),(29,2)] [(2,2),(3,2),(29,1),(431,1)] [(2,8),(3,4),(29,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29, p431⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29, c431⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by decide)

private lemma w3364_421 {n : ℕ} (hn8 : n % 8 = 4) (hd29 : 841 ∣ n) (hnd29 : ¬ 24389 ∣ n) (hnd421 : ¬ 421 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 3364 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 841) h4n hd29
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (2 + 1) = 24389) (by norm_num : 29 ^ 2 ∣ 3364) hnd29
  have c421 : Nat.Coprime 421 m := cop_of_not_dvd p421 hnd421
  exact liftList 3364 2829124 2832488 m [(2,2),(29,2)] [(2,2),(29,4)] [(2,3),(29,2),(421,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p29, p421⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c29, c421⟩) (by decide)

private lemma w100_13 {n : ℕ} (hn8 : n % 8 = 4) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd13 : ¬ 13 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 100 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 25) h4n hd5
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 100) hnd5
  have c13 : Nat.Coprime 13 m := cop_of_not_dvd p13 hnd13
  exact liftList 100 2500 2600 m [(2,2),(5,2)] [(2,2),(5,4)] [(2,3),(5,2),(13,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5, p13⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5, c13⟩) (by decide)

private lemma w500_199 {n : ℕ} (hn8 : n % 8 = 4) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd199 : ¬ 199 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 125) h4n hd5
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 500) hnd5
  have c199 : Nat.Coprime 199 m := cop_of_not_dvd p199 hnd199
  exact liftList 500 99500 100000 m [(2,2),(5,3)] [(2,2),(5,3),(199,1)] [(2,5),(5,5)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5, p199⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5, c199⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by decide)

private lemma w500_487 {n : ℕ} (hn8 : n % 8 = 4) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd487 : ¬ 487 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 125) h4n hd5
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 500) hnd5
  have c487 : Nat.Coprime 487 m := cop_of_not_dvd p487 hnd487
  exact liftList 500 9740 10240 m [(2,2),(5,3)] [(2,2),(5,1),(487,1)] [(2,11),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5, p487⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5, c487⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by decide)

private lemma w2500_13 {n : ℕ} (hn8 : n % 8 = 4) (hd5 : 625 ∣ n) (hnd5 : ¬ 3125 ∣ n) (hnd13 : ¬ 13 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 2500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 625) h4n hd5
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (4 + 1) = 3125) (by norm_num : 5 ^ 4 ∣ 2500) hnd5
  have c13 : Nat.Coprime 13 m := cop_of_not_dvd p13 hnd13
  exact liftList 2500 100 2600 m [(2,2),(5,4)] [(2,2),(5,2)] [(2,3),(5,2),(13,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p5, p13⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c5, c13⟩) (by decide)

private lemma w4500_7 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd7 : ¬ 7 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 4500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 4500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 4500) hnd5
  have c7 : Nat.Coprime 7 m := cop_of_not_dvd p7 hnd7
  exact liftList 4500 540 5040 m [(2,2),(3,2),(5,3)] [(2,2),(3,3),(5,1)] [(2,4),(3,2),(5,1),(7,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p7⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c7⟩) (by decide)

private lemma w4500_67 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd67 : ¬ 67 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 4500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 4500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 4500) hnd5
  have c67 : Nat.Coprime 67 m := cop_of_not_dvd p67 hnd67
  exact liftList 4500 60300 64800 m [(2,2),(3,2),(5,3)] [(2,2),(3,2),(5,2),(67,1)] [(2,5),(3,4),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p67⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c67⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w4500_103 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd103 : ¬ 103 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 4500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 4500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 4500) hnd5
  have c103 : Nat.Coprime 103 m := cop_of_not_dvd p103 hnd103
  exact liftList 4500 92700 97200 m [(2,2),(3,2),(5,3)] [(2,2),(3,2),(5,2),(103,1)] [(2,4),(3,5),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p103⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c103⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w4500_167 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd167 : ¬ 167 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 4500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 4500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 4500) hnd5
  have c167 : Nat.Coprime 167 m := cop_of_not_dvd p167 hnd167
  exact liftList 4500 30060 34560 m [(2,2),(3,2),(5,3)] [(2,2),(3,2),(5,1),(167,1)] [(2,8),(3,3),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p167⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c167⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w4500_191 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd191 : ¬ 191 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 4500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 4500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 4500) hnd5
  have c191 : Nat.Coprime 191 m := cop_of_not_dvd p191 hnd191
  exact liftList 4500 34380 38880 m [(2,2),(3,2),(5,3)] [(2,2),(3,2),(5,1),(191,1)] [(2,5),(3,5),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p191⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c191⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w1044_7 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd7 : ¬ 7 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 1044 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 1044) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 1044) hnd29
  have c7 : Nat.Coprime 7 m := cop_of_not_dvd p7 hnd7
  exact liftList 1044 972 2016 m [(2,2),(3,2),(29,1)] [(2,2),(3,5)] [(2,5),(3,2),(7,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p7⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c7⟩) (by decide)

private lemma w1044_11 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd11 : ¬ 11 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 1044 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 1044) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 1044) hnd29
  have c11 : Nat.Coprime 11 m := cop_of_not_dvd p11 hnd11
  exact liftList 1044 12 1056 m [(2,2),(3,2),(29,1)] [(2,2),(3,1)] [(2,5),(3,1),(11,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p11⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c11⟩) (by decide)

private lemma w1044_17 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd17 : ¬ 17 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 1044 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 1044) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 1044) hnd29
  have c17 : Nat.Coprime 17 m := cop_of_not_dvd p17 hnd17
  exact liftList 1044 8748 9792 m [(2,2),(3,2),(29,1)] [(2,2),(3,7)] [(2,6),(3,2),(17,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p17⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c17⟩) (by decide)

private lemma w1044_163 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd163 : ¬ 163 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 1044 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 1044) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 1044) hnd29
  have c163 : Nat.Coprime 163 m := cop_of_not_dvd p163 hnd163
  exact liftList 1044 5868 6912 m [(2,2),(3,2),(29,1)] [(2,2),(3,2),(163,1)] [(2,8),(3,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p163⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c163⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w1044_673 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd673 : ¬ 673 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 1044 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 1044) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 1044) hnd29
  have c673 : Nat.Coprime 673 m := cop_of_not_dvd p673 hnd673
  exact liftList 1044 72684 73728 m [(2,2),(3,2),(29,1)] [(2,2),(3,3),(673,1)] [(2,13),(3,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p673⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c673⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w1044_1429 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd1429 : ¬ 1429 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 1044 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 1044) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 1044) hnd29
  have c1429 : Nat.Coprime 1429 m := cop_of_not_dvd p1429 hnd1429
  exact liftList 1044 51444 52488 m [(2,2),(3,2),(29,1)] [(2,2),(3,2),(1429,1)] [(2,3),(3,8)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p1429⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c1429⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w26100_431 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 9 ∣ n) (hnd3 : ¬ 27 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd431 : ¬ 431 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 36 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 9) h4n hd3
  have hdv1 : 900 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 36 25) hdv0 hd5
  have hdv2 : 26100 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 900 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (2 + 1) = 27) (by norm_num : 3 ^ 2 ∣ 26100) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 26100) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 26100) hnd29
  have c431 : Nat.Coprime 431 m := cop_of_not_dvd p431 hnd431
  exact liftList 26100 77580 103680 m [(2,2),(3,2),(5,2),(29,1)] [(2,2),(3,2),(5,1),(431,1)] [(2,8),(3,4),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p431⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c431⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w108_71 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hnd71 : ¬ 71 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 108) hnd3
  have c71 : Nat.Coprime 71 m := cop_of_not_dvd p71 hnd71
  exact liftList 108 7668 7776 m [(2,2),(3,3)] [(2,2),(3,3),(71,1)] [(2,5),(3,5)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p71⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c71⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w108_503 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hnd503 : ¬ 503 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 108) hnd3
  have c503 : Nat.Coprime 503 m := cop_of_not_dvd p503 hnd503
  exact liftList 108 6036 6144 m [(2,2),(3,3)] [(2,2),(3,1),(503,1)] [(2,11),(3,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p503⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c503⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w540_7 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd7 : ¬ 7 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c7 : Nat.Coprime 7 m := cop_of_not_dvd p7 hnd7
  exact liftList 540 4500 5040 m [(2,2),(3,3),(5,1)] [(2,2),(3,2),(5,3)] [(2,4),(3,2),(5,1),(7,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p7⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c7⟩) (by decide)

private lemma w540_89 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd89 : ¬ 89 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c89 : Nat.Coprime 89 m := cop_of_not_dvd p89 hnd89
  exact liftList 540 48060 48600 m [(2,2),(3,3),(5,1)] [(2,2),(3,3),(5,1),(89,1)] [(2,3),(3,5),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p89⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c89⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w540_97 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd97 : ¬ 97 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c97 : Nat.Coprime 97 m := cop_of_not_dvd p97 hnd97
  exact liftList 540 17460 18000 m [(2,2),(3,3),(5,1)] [(2,2),(3,2),(5,1),(97,1)] [(2,4),(3,2),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p97⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c97⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w540_151 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd151 : ¬ 151 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c151 : Nat.Coprime 151 m := cop_of_not_dvd p151 hnd151
  exact liftList 540 9060 9600 m [(2,2),(3,3),(5,1)] [(2,2),(3,1),(5,1),(151,1)] [(2,7),(3,1),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p151⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c151⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w540_191 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd191 : ¬ 191 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c191 : Nat.Coprime 191 m := cop_of_not_dvd p191 hnd191
  exact liftList 540 11460 12000 m [(2,2),(3,3),(5,1)] [(2,2),(3,1),(5,1),(191,1)] [(2,5),(3,1),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p191⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c191⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w540_283 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd283 : ¬ 283 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c283 : Nat.Coprime 283 m := cop_of_not_dvd p283 hnd283
  exact liftList 540 30564 31104 m [(2,2),(3,3),(5,1)] [(2,2),(3,3),(283,1)] [(2,7),(3,5)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p283⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c283⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w540_643 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd643 : ¬ 643 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c643 : Nat.Coprime 643 m := cop_of_not_dvd p643 hnd643
  exact liftList 540 69444 69984 m [(2,2),(3,3),(5,1)] [(2,2),(3,3),(643,1)] [(2,5),(3,7)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p643⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c643⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w540_673 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd673 : ¬ 673 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 540) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 540) hnd5
  have c673 : Nat.Coprime 673 m := cop_of_not_dvd p673 hnd673
  exact liftList 540 181710 182250 m [(2,2),(3,3),(5,1)] [(2,1),(3,3),(5,1),(673,1)] [(2,1),(3,6),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p673⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c673⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w15660_11 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd11 : ¬ 11 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  have hdv2 : 15660 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 540 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 15660) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 15660) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 15660) hnd29
  have c11 : Nat.Coprime 11 m := cop_of_not_dvd p11 hnd11
  exact liftList 15660 43740 59400 m [(2,2),(3,3),(5,1),(29,1)] [(2,2),(3,7),(5,1)] [(2,3),(3,3),(5,2),(11,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p11⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c11⟩) (by decide)

private lemma w15660_313 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd313 : ¬ 313 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 540 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 5) hdv0 hd5
  have hdv2 : 15660 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 540 29) hdv1 hd29
  obtain ⟨m, rfl⟩ := hdv2
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 15660) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 15660) hnd5
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 15660) hnd29
  have c313 : Nat.Coprime 313 m := cop_of_not_dvd p313 hnd313
  exact liftList 15660 56340 72000 m [(2,2),(3,3),(5,1),(29,1)] [(2,2),(3,2),(5,1),(313,1)] [(2,6),(3,2),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p313⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c313⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w1620_13 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd13 : ¬ 13 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c13 : Nat.Coprime 13 m := cop_of_not_dvd p13 hnd13
  exact liftList 1620 524880 526500 m [(2,2),(3,4),(5,1)] [(2,4),(3,8),(5,1)] [(2,2),(3,4),(5,3),(13,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p13⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c13⟩) (by decide)

private lemma w1620_31 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd31 : ¬ 31 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c31 : Nat.Coprime 31 m := cop_of_not_dvd p31 hnd31
  exact liftList 1620 78732 80352 m [(2,2),(3,4),(5,1)] [(2,2),(3,9)] [(2,5),(3,4),(31,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p31⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c31⟩) (by decide)

private lemma w1620_47 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd47 : ¬ 47 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c47 : Nat.Coprime 47 m := cop_of_not_dvd p47 hnd47
  exact liftList 1620 607500 609120 m [(2,2),(3,4),(5,1)] [(2,2),(3,5),(5,4)] [(2,5),(3,4),(5,1),(47,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p47⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c47⟩) (by decide)

private lemma w1620_59 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd59 : ¬ 59 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c59 : Nat.Coprime 59 m := cop_of_not_dvd p59 hnd59
  exact liftList 1620 95580 97200 m [(2,2),(3,4),(5,1)] [(2,2),(3,4),(5,1),(59,1)] [(2,4),(3,5),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p59⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c59⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w1620_79 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd79 : ¬ 79 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c79 : Nat.Coprime 79 m := cop_of_not_dvd p79 hnd79
  exact liftList 1620 1123380 1125000 m [(2,2),(3,4),(5,1)] [(2,2),(3,2),(5,1),(79,2)] [(2,3),(3,2),(5,6)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p79⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c79⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w1620_293 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd293 : ¬ 293 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c293 : Nat.Coprime 293 m := cop_of_not_dvd p293 hnd293
  exact liftList 1620 17580 19200 m [(2,2),(3,4),(5,1)] [(2,2),(3,1),(5,1),(293,1)] [(2,8),(3,1),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p293⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c293⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w1620_379 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd379 : ¬ 379 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 1620 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 1620) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 1620) hnd5
  have c379 : Nat.Coprime 379 m := cop_of_not_dvd p379 hnd379
  exact liftList 1620 122796 124416 m [(2,2),(3,4),(5,1)] [(2,2),(3,4),(379,1)] [(2,9),(3,5)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p379⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c379⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by decide)

private lemma w9396_7 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd7 : ¬ 7 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 9396 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 9396) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 9396) hnd29
  have c7 : Nat.Coprime 7 m := cop_of_not_dvd p7 hnd7
  exact liftList 9396 10092 19488 m [(2,2),(3,4),(29,1)] [(2,2),(3,1),(29,2)] [(2,5),(3,1),(7,1),(29,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p7, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c7, c29⟩) (by decide)

private lemma w9396_67 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd67 : ¬ 67 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 9396 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 9396) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 9396) hnd29
  have c67 : Nat.Coprime 67 m := cop_of_not_dvd p67 hnd67
  exact liftList 9396 18256428 18265824 m [(2,2),(3,4),(29,1)] [(2,2),(3,4),(29,2),(67,1)] [(2,5),(3,9),(29,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29, p67⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29, c67⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by decide)

private lemma w9396_347 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd29 : 29 ∣ n) (hnd29 : ¬ 841 ∣ n) (hnd347 : ¬ 347 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 9396 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 29) hdv0 hd29
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 9396) hnd3
  have c29 : Nat.Coprime 29 m := cop_of_not_pow_dvd p29 (by norm_num : 29 ^ (1 + 1) = 841) (by norm_num : 29 ^ 1 ∣ 9396) hnd29
  have c347 : Nat.Coprime 347 m := cop_of_not_dvd p347 hnd347
  exact liftList 9396 3260412 3269808 m [(2,2),(3,4),(29,1)] [(2,2),(3,4),(29,1),(347,1)] [(2,4),(3,5),(29,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29, p347⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p29⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29, c347⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c29⟩) (by decide)

private lemma w972_41 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hnd41 : ¬ 41 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  obtain ⟨m, rfl⟩ := hdv0
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 972) hnd3
  have c41 : Nat.Coprime 41 m := cop_of_not_dvd p41 hnd41
  exact liftList 972 78732 79704 m [(2,2),(3,5)] [(2,2),(3,9)] [(2,3),(3,5),(41,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p41⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c41⟩) (by decide)

private lemma w4860_11 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd11 : ¬ 11 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 4860 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 4860) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 4860) hnd5
  have c11 : Nat.Coprime 11 m := cop_of_not_dvd p11 hnd11
  exact liftList 4860 262440 267300 m [(2,2),(3,5),(5,1)] [(2,3),(3,8),(5,1)] [(2,2),(3,5),(5,2),(11,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p11⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c11⟩) (by decide)

private lemma w4860_19 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd19 : ¬ 19 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 4860 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 4860) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 4860) hnd5
  have c19 : Nat.Coprime 19 m := cop_of_not_dvd p19 hnd19
  exact liftList 4860 364500 369360 m [(2,2),(3,5),(5,1)] [(2,2),(3,6),(5,3)] [(2,4),(3,5),(5,1),(19,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p19⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c19⟩) (by decide)

private lemma w4860_71 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd71 : ¬ 71 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 4860 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 4860) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 4860) hnd5
  have c71 : Nat.Coprime 71 m := cop_of_not_dvd p71 hnd71
  exact liftList 4860 38340 43200 m [(2,2),(3,5),(5,1)] [(2,2),(3,3),(5,1),(71,1)] [(2,6),(3,3),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p71⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c71⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w4860_83 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd83 : ¬ 83 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 4860 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 4860) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 4860) hnd5
  have c83 : Nat.Coprime 83 m := cop_of_not_dvd p83 hnd83
  exact liftList 4860 1210140 1215000 m [(2,2),(3,5),(5,1)] [(2,2),(3,6),(5,1),(83,1)] [(2,3),(3,5),(5,4)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p83⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c83⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w4860_173 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 5 ∣ n) (hnd5 : ¬ 25 ∣ n) (hnd173 : ¬ 173 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 4860 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 5) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 4860) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (1 + 1) = 25) (by norm_num : 5 ^ 1 ∣ 4860) hnd5
  have c173 : Nat.Coprime 173 m := cop_of_not_dvd p173 hnd173
  exact liftList 4860 31140 36000 m [(2,2),(3,5),(5,1)] [(2,2),(3,2),(5,1),(173,1)] [(2,5),(3,2),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p173⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c173⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w2700_0 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 2700 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 2700) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 2700) hnd5
  exact liftList 2700 112500 115200 m [(2,2),(3,3),(5,2)] [(2,2),(3,2),(5,5)] [(2,9),(3,2),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w13500_7 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd7 : ¬ 7 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 13500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 13500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 13500) hnd5
  have c7 : Nat.Coprime 7 m := cop_of_not_dvd p7 hnd7
  exact liftList 13500 1640250 1653750 m [(2,2),(3,3),(5,3)] [(2,1),(3,8),(5,3)] [(2,1),(3,3),(5,4),(7,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p7⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c7⟩) (by decide)

private lemma w13500_43 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd43 : ¬ 43 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 13500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 13500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 13500) hnd5
  have c43 : Nat.Coprime 43 m := cop_of_not_dvd p43 hnd43
  exact liftList 13500 2902500 2916000 m [(2,2),(3,3),(5,3)] [(2,2),(3,3),(5,4),(43,1)] [(2,5),(3,6),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p43⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c43⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w13500_157 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd157 : ¬ 157 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 13500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 13500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 13500) hnd5
  have c157 : Nat.Coprime 157 m := cop_of_not_dvd p157 hnd157
  exact liftList 13500 706500 720000 m [(2,2),(3,3),(5,3)] [(2,2),(3,2),(5,3),(157,1)] [(2,7),(3,2),(5,4)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p157⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c157⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w13500_263 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 27 ∣ n) (hnd3 : ¬ 81 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd263 : ¬ 263 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 108 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 27) h4n hd3
  have hdv1 : 13500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 108 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (3 + 1) = 81) (by norm_num : 3 ^ 3 ∣ 13500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 13500) hnd5
  have c263 : Nat.Coprime 263 m := cop_of_not_dvd p263 hnd263
  exact liftList 13500 142020 155520 m [(2,2),(3,3),(5,3)] [(2,2),(3,3),(5,1),(263,1)] [(2,7),(3,5),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p263⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c263⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w8100_131 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd131 : ¬ 131 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 8100 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 8100) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 8100) hnd5
  have c131 : Nat.Coprime 131 m := cop_of_not_dvd p131 hnd131
  exact liftList 8100 14737500 14745600 m [(2,2),(3,4),(5,2)] [(2,2),(3,2),(5,5),(131,1)] [(2,16),(3,2),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p131⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c131⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w40500_241 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd241 : ¬ 241 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 40500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 40500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 40500) hnd5
  have c241 : Nat.Coprime 241 m := cop_of_not_dvd p241 hnd241
  exact liftList 40500 650700 691200 m [(2,2),(3,4),(5,3)] [(2,2),(3,3),(5,2),(241,1)] [(2,10),(3,3),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p241⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c241⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w40500_359 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd359 : ¬ 359 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 40500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 40500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 40500) hnd5
  have c359 : Nat.Coprime 359 m := cop_of_not_dvd p359 hnd359
  exact liftList 40500 581580 622080 m [(2,2),(3,4),(5,3)] [(2,2),(3,4),(5,1),(359,1)] [(2,9),(3,5),(5,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p359⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c359⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w40500_809 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd809 : ¬ 809 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 40500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 40500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 40500) hnd5
  have c809 : Nat.Coprime 809 m := cop_of_not_dvd p809 hnd809
  exact liftList 40500 32764500 32805000 m [(2,2),(3,4),(5,3)] [(2,2),(3,4),(5,3),(809,1)] [(2,3),(3,8),(5,4)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p809⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c809⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w40500_967 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 81 ∣ n) (hnd3 : ¬ 243 ∣ n) (hd5 : 125 ∣ n) (hnd5 : ¬ 625 ∣ n) (hnd967 : ¬ 967 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 324 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 81) h4n hd3
  have hdv1 : 40500 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 324 125) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (4 + 1) = 243) (by norm_num : 3 ^ 4 ∣ 40500) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (3 + 1) = 625) (by norm_num : 5 ^ 3 ∣ 40500) hnd5
  have c967 : Nat.Coprime 967 m := cop_of_not_dvd p967 hnd967
  exact liftList 40500 7832700 7873200 m [(2,2),(3,4),(5,3)] [(2,2),(3,4),(5,2),(967,1)] [(2,4),(3,9),(5,2)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p967⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c967⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w24300_17 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd17 : ¬ 17 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 24300 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 24300) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 24300) hnd5
  have c17 : Nat.Coprime 17 m := cop_of_not_dvd p17 hnd17
  exact liftList 24300 180 24480 m [(2,2),(3,5),(5,2)] [(2,2),(3,2),(5,1)] [(2,5),(3,2),(5,1),(17,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p17⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c17⟩) (by decide)

private lemma w24300_19 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd19 : ¬ 19 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 24300 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 24300) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 24300) hnd5
  have c19 : Nat.Coprime 19 m := cop_of_not_dvd p19 hnd19
  exact liftList 24300 112500 136800 m [(2,2),(3,5),(5,2)] [(2,2),(3,2),(5,5)] [(2,5),(3,2),(5,2),(19,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p19⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c19⟩) (by decide)

private lemma w24300_37 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd37 : ¬ 37 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 24300 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 24300) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 24300) hnd5
  have c37 : Nat.Coprime 37 m := cop_of_not_dvd p37 hnd37
  exact liftList 24300 24275700 24300000 m [(2,2),(3,5),(5,2)] [(2,2),(3,8),(5,2),(37,1)] [(2,5),(3,5),(5,5)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p37⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c37⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

private lemma w24300_197 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd197 : ¬ 197 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 24300 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 24300) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 24300) hnd5
  have c197 : Nat.Coprime 197 m := cop_of_not_dvd p197 hnd197
  exact liftList 24300 2812500 2836800 m [(2,2),(3,5),(5,2)] [(2,2),(3,2),(5,7)] [(2,6),(3,2),(5,2),(197,1)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p197⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c197⟩) (by decide)

private lemma w24300_293 {n : ℕ} (hn8 : n % 8 = 4) (hd3 : 243 ∣ n) (hnd3 : ¬ 729 ∣ n) (hd5 : 25 ∣ n) (hnd5 : ¬ 125 ∣ n) (hnd293 : ¬ 293 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have h4n : 4 ∣ n := by omega
  have hdv0 : 972 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 4 243) h4n hd3
  have hdv1 : 24300 ∣ n := dvd_cop_mul (by decide : Nat.Coprime 972 25) hdv0 hd5
  obtain ⟨m, rfl⟩ := hdv1
  have hm : 0 < m := pos_of_mod8 hn8
  have c2 : Nat.Coprime 2 m := cop2_of_mod8 (by norm_num) hn8
  have c3 : Nat.Coprime 3 m := cop_of_not_pow_dvd p3 (by norm_num : 3 ^ (5 + 1) = 729) (by norm_num : 3 ^ 5 ∣ 24300) hnd3
  have c5 : Nat.Coprime 5 m := cop_of_not_pow_dvd p5 (by norm_num : 5 ^ (2 + 1) = 125) (by norm_num : 5 ^ 2 ∣ 24300) hnd5
  have c293 : Nat.Coprime 293 m := cop_of_not_dvd p293 hnd293
  exact liftList 24300 263700 288000 m [(2,2),(3,5),(5,2)] [(2,2),(3,2),(5,2),(293,1)] [(2,8),(3,2),(5,3)]
    (by norm_num) hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5, p293⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨p2, p3, p5⟩) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5, c293⟩) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨c2, c3, c5⟩) (by decide)

def H1 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → ¬27 ∣ n → 5 ∣ n → ¬25 ∣ n → 29 ∣ n → (841 ∣ n ∨ 131 ∣ n) → 13 ∣ n → 17 ∣ n → 23 ∣ n → 37 ∣ n → 43 ∣ n → 73 ∣ n → 211 ∣ n → 631 ∣ n → 991 ∣ n → (¬841 ∣ n → 7 ∣ n ∧ 11 ∣ n ∧ 163 ∣ n ∧ 241 ∣ n) → (841 ∣ n → ¬24389 ∣ n → 157 ∣ n ∧ 421 ∣ n ∧ 431 ∣ n) → ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → ¬27 ∣ n → 25 ∣ n → 29 ∣ n → (¬125 ∣ n → 13 ∣ n) → (125 ∣ n → ¬625 ∣ n → 7 ∣ n ∧ 67 ∣ n ∧ 103 ∣ n ∧ 167 ∣ n ∧ 191 ∣ n ∧ 199 ∣ n ∧ 487 ∣ n) → (625 ∣ n → ¬3125 ∣ n → 13 ∣ n) → (¬841 ∣ n → 7 ∣ n ∧ 11 ∣ n ∧ 17 ∣ n ∧ 163 ∣ n ∧ 673 ∣ n ∧ 1429 ∣ n) → (¬125 ∣ n → ¬841 ∣ n → 431 ∣ n) → (841 ∣ n → ¬24389 ∣ n → 421 ∣ n) → ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H3 : Prop := ∀ n : ℕ, n % 8 = 4 → 27 ∣ n → 5 ∣ n → ¬25 ∣ n → 29 ∣ n → (841 ∣ n ∨ 131 ∣ n) → (¬81 ∣ n → 7 ∣ n ∧ 71 ∣ n ∧ 89 ∣ n ∧ 97 ∣ n ∧ 151 ∣ n ∧ 191 ∣ n ∧ 283 ∣ n ∧ 643 ∣ n ∧ 673 ∣ n) → (¬81 ∣ n → ¬841 ∣ n → 11 ∣ n ∧ 313 ∣ n) → (81 ∣ n → ¬243 ∣ n → 13 ∣ n ∧ 31 ∣ n ∧ 47 ∣ n ∧ 59 ∣ n ∧ 79 ∣ n ∧ 293 ∣ n ∧ 379 ∣ n) → (81 ∣ n → ¬243 ∣ n → ¬841 ∣ n → 7 ∣ n ∧ 67 ∣ n ∧ 347 ∣ n) → (243 ∣ n → ¬729 ∣ n → 11 ∣ n ∧ 19 ∣ n ∧ 41 ∣ n ∧ 71 ∣ n ∧ 83 ∣ n ∧ 173 ∣ n) → (841 ∣ n → ¬24389 ∣ n → 421 ∣ n) → ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

def H4 : Prop := ∀ n : ℕ, n % 8 = 4 → 27 ∣ n → 25 ∣ n → 29 ∣ n → (81 ∣ n ∨ 125 ∣ n) → (¬81 ∣ n → 71 ∣ n ∧ 503 ∣ n) → (¬125 ∣ n → 13 ∣ n) → (¬81 ∣ n → ¬625 ∣ n → 7 ∣ n ∧ 43 ∣ n ∧ 157 ∣ n ∧ 263 ∣ n) → (125 ∣ n → ¬625 ∣ n → 199 ∣ n ∧ 487 ∣ n) → (625 ∣ n → ¬3125 ∣ n → 13 ∣ n) → (81 ∣ n → ¬243 ∣ n → ¬125 ∣ n → 131 ∣ n) → (81 ∣ n → ¬243 ∣ n → 125 ∣ n → ¬625 ∣ n → 241 ∣ n ∧ 359 ∣ n ∧ 809 ∣ n ∧ 967 ∣ n) → (243 ∣ n → ¬729 ∣ n → 41 ∣ n) → (243 ∣ n → ¬729 ∣ n → ¬125 ∣ n → 17 ∣ n ∧ 19 ∣ n ∧ 37 ∣ n ∧ 197 ∣ n ∧ 293 ∣ n) → (841 ∣ n → ¬24389 ∣ n → 421 ∣ n) → ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn8 h9 h5 h29 hex
  by_cases h27 : 27 ∣ n
  · by_cases h25 : 25 ∣ n
    · by_cases c81125 : 81 ∣ n ∨ 125 ∣ n
      · by_cases c1 : ¬81 ∣ n → 71 ∣ n ∧ 503 ∣ n
        · by_cases c2 : ¬125 ∣ n → 13 ∣ n
          · by_cases c3 : ¬81 ∣ n → ¬625 ∣ n → 7 ∣ n ∧ 43 ∣ n ∧ 157 ∣ n ∧ 263 ∣ n
            · by_cases c4 : 125 ∣ n → ¬625 ∣ n → 199 ∣ n ∧ 487 ∣ n
              · by_cases c5 : 625 ∣ n → ¬3125 ∣ n → 13 ∣ n
                · by_cases c6 : 81 ∣ n → ¬243 ∣ n → ¬125 ∣ n → 131 ∣ n
                  · by_cases c7 : 81 ∣ n → ¬243 ∣ n → 125 ∣ n → ¬625 ∣ n → 241 ∣ n ∧ 359 ∣ n ∧ 809 ∣ n ∧ 967 ∣ n
                    · by_cases c8 : 243 ∣ n → ¬729 ∣ n → 41 ∣ n
                      · by_cases c9 : 243 ∣ n → ¬729 ∣ n → ¬125 ∣ n → 17 ∣ n ∧ 19 ∣ n ∧ 37 ∣ n ∧ 197 ∣ n ∧ 293 ∣ n
                        · by_cases c10 : 841 ∣ n → ¬24389 ∣ n → 421 ∣ n
                          · exact h4 n hn8 h27 h25 h29 c81125 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
                          · simp only [Classical.not_imp] at c10
                            exact w3364_421 hn8 c10.1 c10.2.1 c10.2.2
                        · simp only [Classical.not_imp, not_and_or] at c9
                          rcases c9.2.2.2 with hnd | hnd | hnd | hnd | hnd
                          · exact w24300_17 hn8 c9.1 c9.2.1 h25 c9.2.2.1 hnd
                          · exact w24300_19 hn8 c9.1 c9.2.1 h25 c9.2.2.1 hnd
                          · exact w24300_37 hn8 c9.1 c9.2.1 h25 c9.2.2.1 hnd
                          · exact w24300_197 hn8 c9.1 c9.2.1 h25 c9.2.2.1 hnd
                          · exact w24300_293 hn8 c9.1 c9.2.1 h25 c9.2.2.1 hnd
                      · simp only [Classical.not_imp] at c8
                        exact w972_41 hn8 c8.1 c8.2.1 c8.2.2
                    · simp only [Classical.not_imp, not_and_or] at c7
                      rcases c7.2.2.2.2 with hnd | hnd | hnd | hnd
                      · exact w40500_241 hn8 c7.1 c7.2.1 c7.2.2.1 c7.2.2.2.1 hnd
                      · exact w40500_359 hn8 c7.1 c7.2.1 c7.2.2.1 c7.2.2.2.1 hnd
                      · exact w40500_809 hn8 c7.1 c7.2.1 c7.2.2.1 c7.2.2.2.1 hnd
                      · exact w40500_967 hn8 c7.1 c7.2.1 c7.2.2.1 c7.2.2.2.1 hnd
                  · simp only [Classical.not_imp] at c6
                    exact w8100_131 hn8 c6.1 c6.2.1 h25 c6.2.2.1 c6.2.2.2
                · simp only [Classical.not_imp] at c5
                  exact w2500_13 hn8 c5.1 c5.2.1 c5.2.2
              · simp only [Classical.not_imp, not_and_or] at c4
                rcases c4.2.2 with hnd | hnd
                · exact w500_199 hn8 c4.1 c4.2.1 hnd
                · exact w500_487 hn8 c4.1 c4.2.1 hnd
            · simp only [Classical.not_imp, not_and_or] at c3
              have h125 : 125 ∣ n := by
                rcases c81125 with h81 | h125
                · exact absurd h81 c3.1
                · exact h125
              rcases c3.2.2 with hnd | hnd | hnd | hnd
              · exact w13500_7 hn8 h27 c3.1 h125 c3.2.1 hnd
              · exact w13500_43 hn8 h27 c3.1 h125 c3.2.1 hnd
              · exact w13500_157 hn8 h27 c3.1 h125 c3.2.1 hnd
              · exact w13500_263 hn8 h27 c3.1 h125 c3.2.1 hnd
          · simp only [Classical.not_imp] at c2
            exact w100_13 hn8 h25 c2.1 c2.2
        · simp only [Classical.not_imp, not_and_or] at c1
          rcases c1.2 with hnd | hnd
          · exact w108_71 hn8 h27 c1.1 hnd
          · exact w108_503 hn8 h27 c1.1 hnd
      · rw [not_or] at c81125
        exact w2700_0 hn8 h27 c81125.1 h25 c81125.2
    · have hex' : 841 ∣ n ∨ 131 ∣ n := by
        rcases hex with h25' | h841 | h131
        · exact absurd h25' h25
        · exact Or.inl h841
        · exact Or.inr h131
      by_cases c1 : ¬81 ∣ n → 7 ∣ n ∧ 71 ∣ n ∧ 89 ∣ n ∧ 97 ∣ n ∧ 151 ∣ n ∧ 191 ∣ n ∧ 283 ∣ n ∧ 643 ∣ n ∧ 673 ∣ n
      · by_cases c2 : ¬81 ∣ n → ¬841 ∣ n → 11 ∣ n ∧ 313 ∣ n
        · by_cases c3 : 81 ∣ n → ¬243 ∣ n → 13 ∣ n ∧ 31 ∣ n ∧ 47 ∣ n ∧ 59 ∣ n ∧ 79 ∣ n ∧ 293 ∣ n ∧ 379 ∣ n
          · by_cases c4 : 81 ∣ n → ¬243 ∣ n → ¬841 ∣ n → 7 ∣ n ∧ 67 ∣ n ∧ 347 ∣ n
            · by_cases c5 : 243 ∣ n → ¬729 ∣ n → 11 ∣ n ∧ 19 ∣ n ∧ 41 ∣ n ∧ 71 ∣ n ∧ 83 ∣ n ∧ 173 ∣ n
              · by_cases c6 : 841 ∣ n → ¬24389 ∣ n → 421 ∣ n
                · exact h3 n hn8 h27 h5 h25 h29 hex' c1 c2 c3 c4 c5 c6
                · simp only [Classical.not_imp] at c6
                  exact w3364_421 hn8 c6.1 c6.2.1 c6.2.2
              · simp only [Classical.not_imp, not_and_or] at c5
                rcases c5.2.2 with hnd | hnd | hnd | hnd | hnd | hnd
                · exact w4860_11 hn8 c5.1 c5.2.1 h5 h25 hnd
                · exact w4860_19 hn8 c5.1 c5.2.1 h5 h25 hnd
                · exact w972_41 hn8 c5.1 c5.2.1 hnd
                · exact w4860_71 hn8 c5.1 c5.2.1 h5 h25 hnd
                · exact w4860_83 hn8 c5.1 c5.2.1 h5 h25 hnd
                · exact w4860_173 hn8 c5.1 c5.2.1 h5 h25 hnd
            · simp only [Classical.not_imp, not_and_or] at c4
              rcases c4.2.2.2 with hnd | hnd | hnd
              · exact w9396_7 hn8 c4.1 c4.2.1 h29 c4.2.2.1 hnd
              · exact w9396_67 hn8 c4.1 c4.2.1 h29 c4.2.2.1 hnd
              · exact w9396_347 hn8 c4.1 c4.2.1 h29 c4.2.2.1 hnd
          · simp only [Classical.not_imp, not_and_or] at c3
            rcases c3.2.2 with hnd | hnd | hnd | hnd | hnd | hnd | hnd
            · exact w1620_13 hn8 c3.1 c3.2.1 h5 h25 hnd
            · exact w1620_31 hn8 c3.1 c3.2.1 h5 h25 hnd
            · exact w1620_47 hn8 c3.1 c3.2.1 h5 h25 hnd
            · exact w1620_59 hn8 c3.1 c3.2.1 h5 h25 hnd
            · exact w1620_79 hn8 c3.1 c3.2.1 h5 h25 hnd
            · exact w1620_293 hn8 c3.1 c3.2.1 h5 h25 hnd
            · exact w1620_379 hn8 c3.1 c3.2.1 h5 h25 hnd
        · simp only [Classical.not_imp, not_and_or] at c2
          rcases c2.2.2 with hnd | hnd
          · exact w15660_11 hn8 h27 c2.1 h5 h25 h29 c2.2.1 hnd
          · exact w15660_313 hn8 h27 c2.1 h5 h25 h29 c2.2.1 hnd
      · simp only [Classical.not_imp, not_and_or] at c1
        rcases c1.2 with hnd | hnd | hnd | hnd | hnd | hnd | hnd | hnd | hnd
        · exact w540_7 hn8 h27 c1.1 h5 h25 hnd
        · exact w108_71 hn8 h27 c1.1 hnd
        · exact w540_89 hn8 h27 c1.1 h5 h25 hnd
        · exact w540_97 hn8 h27 c1.1 h5 h25 hnd
        · exact w540_151 hn8 h27 c1.1 h5 h25 hnd
        · exact w540_191 hn8 h27 c1.1 h5 h25 hnd
        · exact w540_283 hn8 h27 c1.1 h5 h25 hnd
        · exact w540_643 hn8 h27 c1.1 h5 h25 hnd
        · exact w540_673 hn8 h27 c1.1 h5 h25 hnd
  · by_cases h25 : 25 ∣ n
    · by_cases c1 : ¬125 ∣ n → 13 ∣ n
      · by_cases c2 : 125 ∣ n → ¬625 ∣ n → 7 ∣ n ∧ 67 ∣ n ∧ 103 ∣ n ∧ 167 ∣ n ∧ 191 ∣ n ∧ 199 ∣ n ∧ 487 ∣ n
        · by_cases c3 : 625 ∣ n → ¬3125 ∣ n → 13 ∣ n
          · by_cases c4 : ¬841 ∣ n → 7 ∣ n ∧ 11 ∣ n ∧ 17 ∣ n ∧ 163 ∣ n ∧ 673 ∣ n ∧ 1429 ∣ n
            · by_cases c5 : ¬125 ∣ n → ¬841 ∣ n → 431 ∣ n
              · by_cases c6 : 841 ∣ n → ¬24389 ∣ n → 421 ∣ n
                · exact h2 n hn8 h9 h27 h25 h29 c1 c2 c3 c4 c5 c6
                · simp only [Classical.not_imp] at c6
                  exact w3364_421 hn8 c6.1 c6.2.1 c6.2.2
              · simp only [Classical.not_imp] at c5
                exact w26100_431 hn8 h9 h27 h25 c5.1 h29 c5.2.1 c5.2.2
            · simp only [Classical.not_imp, not_and_or] at c4
              rcases c4.2 with hnd | hnd | hnd | hnd | hnd | hnd
              · exact w1044_7 hn8 h9 h27 h29 c4.1 hnd
              · exact w1044_11 hn8 h9 h27 h29 c4.1 hnd
              · exact w1044_17 hn8 h9 h27 h29 c4.1 hnd
              · exact w1044_163 hn8 h9 h27 h29 c4.1 hnd
              · exact w1044_673 hn8 h9 h27 h29 c4.1 hnd
              · exact w1044_1429 hn8 h9 h27 h29 c4.1 hnd
          · simp only [Classical.not_imp] at c3
            exact w2500_13 hn8 c3.1 c3.2.1 c3.2.2
        · simp only [Classical.not_imp, not_and_or] at c2
          rcases c2.2.2 with hnd | hnd | hnd | hnd | hnd | hnd | hnd
          · exact w4500_7 hn8 h9 h27 c2.1 c2.2.1 hnd
          · exact w4500_67 hn8 h9 h27 c2.1 c2.2.1 hnd
          · exact w4500_103 hn8 h9 h27 c2.1 c2.2.1 hnd
          · exact w4500_167 hn8 h9 h27 c2.1 c2.2.1 hnd
          · exact w4500_191 hn8 h9 h27 c2.1 c2.2.1 hnd
          · exact w500_199 hn8 c2.1 c2.2.1 hnd
          · exact w500_487 hn8 c2.1 c2.2.1 hnd
      · simp only [Classical.not_imp] at c1
        exact w100_13 hn8 h25 c1.1 c1.2
    · have hex' : 841 ∣ n ∨ 131 ∣ n := by
        rcases hex with h25' | h841 | h131
        · exact absurd h25' h25
        · exact Or.inl h841
        · exact Or.inr h131
      by_cases d13 : 13 ∣ n; swap; exact w180_13 hn8 h9 h27 h5 h25 d13
      by_cases d17 : 17 ∣ n; swap; exact w180_17 hn8 h9 h27 h5 h25 d17
      by_cases d23 : 23 ∣ n; swap; exact w180_23 hn8 h9 h27 h5 h25 d23
      by_cases d37 : 37 ∣ n; swap; exact w180_37 hn8 h9 h27 h5 h25 d37
      by_cases d43 : 43 ∣ n; swap; exact w180_43 hn8 h9 h27 h5 h25 d43
      by_cases d73 : 73 ∣ n; swap; exact w180_73 hn8 h9 h27 h5 h25 d73
      by_cases d211 : 211 ∣ n; swap; exact w180_211 hn8 h9 h27 h5 h25 d211
      by_cases d631 : 631 ∣ n; swap; exact w180_631 hn8 h9 h27 h5 h25 d631
      by_cases d991 : 991 ∣ n; swap; exact w180_991 hn8 h9 h27 h5 h25 d991
      by_cases c1 : ¬841 ∣ n → 7 ∣ n ∧ 11 ∣ n ∧ 163 ∣ n ∧ 241 ∣ n
      · by_cases c2 : 841 ∣ n → ¬24389 ∣ n → 157 ∣ n ∧ 421 ∣ n ∧ 431 ∣ n
        · exact h1 n hn8 h9 h27 h5 h25 h29 hex' d13 d17 d23 d37 d43 d73 d211 d631 d991 c1 c2
        · simp only [Classical.not_imp, not_and_or] at c2
          rcases c2.2.2 with hnd | hnd | hnd
          · exact w151380_157 hn8 h9 h27 h5 h25 c2.1 c2.2.1 hnd
          · exact w3364_421 hn8 c2.1 c2.2.1 hnd
          · exact w151380_431 hn8 h9 h27 h5 h25 c2.1 c2.2.1 hnd
      · simp only [Classical.not_imp, not_and_or] at c1
        rcases c1.2 with hnd | hnd | hnd | hnd
        · exact w5220_7 hn8 h9 h27 h5 h25 h29 c1.1 hnd
        · exact w5220_11 hn8 h9 h27 h5 h25 h29 c1.1 hnd
        · exact w5220_163 hn8 h9 h27 h5 h25 h29 c1.1 hnd
        · exact w5220_241 hn8 h9 h27 h5 h25 h29 c1.1 hnd

end OMA.R_oeis_a085044_R1_H2_R1_H1_R1_H1_R1
