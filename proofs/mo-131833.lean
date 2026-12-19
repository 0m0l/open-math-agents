import OMAStatements.S_mo_131833

open Polynomial

private noncomputable def toPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => C c + X * toPoly cs

private def listAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

private def listScale (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (k * x) :: listScale k xs

private def listMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, b => listAdd (listScale x b) (0 :: listMul xs b)

private def listTrim : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    match listTrim xs with
    | [] => if x = 0 then [] else [x]
    | ys => x :: ys

private lemma toPoly_listAdd (a b : List ℤ) :
    toPoly (listAdd a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp [listAdd, toPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [listAdd, toPoly]
    | cons y ys =>
      simp only [listAdd, toPoly, ih ys, map_add]
      ring

private lemma toPoly_listScale (k : ℤ) (a : List ℤ) :
    toPoly (listScale k a) = C k * toPoly a := by
  induction a with
  | nil => simp [listScale, toPoly]
  | cons x xs ih =>
    simp only [listScale, toPoly, ih, map_mul]
    ring

private lemma toPoly_listMul (a b : List ℤ) :
    toPoly (listMul a b) = toPoly a * toPoly b := by
  induction a with
  | nil => simp [listMul, toPoly]
  | cons x xs ih =>
    simp only [listMul, toPoly_listAdd, toPoly_listScale, toPoly, ih, map_zero, zero_add]
    ring

private lemma toPoly_listTrim (a : List ℤ) :
    toPoly (listTrim a) = toPoly a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [listTrim]
    cases h : listTrim xs with
    | nil =>
      rw [h] at ih
      by_cases hx : x = 0
      · subst hx; simp [toPoly, ← ih]
      · simp [hx, toPoly, ← ih]
    | cons y ys =>
      rw [h] at ih
      simp [toPoly, ← ih]

private lemma toPoly_replicate_one (n : ℕ) :
    toPoly (List.replicate n 1) = ∑ i ∈ Finset.range n, X ^ i := by
  induction n with
  | zero => simp [toPoly]
  | succ n ih =>
    rw [List.replicate_succ, toPoly, ih, Finset.sum_range_succ', pow_zero, map_one,
      Finset.mul_sum]
    simp only [pow_succ']
    ring

private lemma toPoly_xPowSubOne (n : ℕ) (hn : 1 ≤ n) :
    toPoly ((-1) :: (List.replicate (n - 1) 0 ++ [1])) = X ^ n - 1 := by
  have aux : ∀ k : ℕ, toPoly (List.replicate k 0 ++ [1]) = X ^ k := by
    intro k
    induction k with
    | zero => simp [toPoly]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, toPoly, ih, map_zero, zero_add, pow_succ']
  rw [toPoly, aux (n - 1), map_neg, map_one, ← pow_succ', Nat.sub_add_cancel hn]
  ring

private lemma eq_of_trim_eq {a b : List ℤ} (h : listTrim a = listTrim b) :
    toPoly a = toPoly b := by
  rw [← toPoly_listTrim a, ← toPoly_listTrim b, h]

private lemma prove_prime (p : ℕ) (hp : p.Prime) (A B : List ℤ)
    (hcheck : listTrim (listScale 4 (List.replicate p 1)) =
      listTrim (listAdd (listMul A A)
        (listScale (-((-1 : ℤ) ^ ((p - 1) / 2) * (p : ℤ))) (listMul B B)))) :
    4 * cyclotomic p ℤ =
      (toPoly A) ^ 2 - (-1) ^ ((p - 1) / 2) * (p : Polynomial ℤ) * (toPoly B) ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcyc : cyclotomic p ℤ = toPoly (List.replicate p 1) := by
    rw [cyclotomic_prime ℤ p, toPoly_replicate_one]
  have heq := eq_of_trim_eq hcheck
  rw [toPoly_listScale, toPoly_listAdd, toPoly_listMul, toPoly_listScale, toPoly_listMul] at heq
  simp only [map_ofNat, map_neg, map_mul, map_pow, map_one, map_natCast] at heq
  rw [hcyc]
  linear_combination heq

private lemma prove_semiprime (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hdiv : (p * q).divisors = {1, p, q, p * q})
    (phi A B : List ℤ)
    (hphi : listTrim (listMul (listMul [-1, 1]
        (listMul (List.replicate p 1) (List.replicate q 1))) phi) =
      listTrim ((-1) :: (List.replicate (p * q - 1) 0 ++ [1])))
    (hcheck : listTrim (listScale 4 phi) =
      listTrim (listAdd (listMul A A)
        (listScale (-((-1 : ℤ) ^ ((p * q - 1) / 2) * ((p * q : ℕ) : ℤ))) (listMul B B)))) :
    4 * cyclotomic (p * q) ℤ =
      (toPoly A) ^ 2 - (-1) ^ ((p * q - 1) / 2) * ((p * q : ℕ) : Polynomial ℤ) * (toPoly B) ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hpq_pos : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have hprod : cyclotomic 1 ℤ * cyclotomic p ℤ * cyclotomic q ℤ * cyclotomic (p * q) ℤ =
      X ^ (p * q) - 1 := by
    have h := prod_cyclotomic_eq_X_pow_sub_one hpq_pos ℤ
    rw [hdiv] at h
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have h1p : (1 : ℕ) ≠ p := by omega
    have h1q : (1 : ℕ) ≠ q := by omega
    have h1pq : (1 : ℕ) ≠ p * q := Nat.ne_of_lt (by nlinarith)
    have hppq : p ≠ p * q := Nat.ne_of_lt (by nlinarith)
    have hqpq : q ≠ p * q := Nat.ne_of_lt (by nlinarith)
    rw [Finset.prod_insert (by simp [h1p, h1q, h1pq]),
        Finset.prod_insert (by simp [hpq, hppq]),
        Finset.prod_insert (by simp [hqpq]),
        Finset.prod_singleton] at h
    linear_combination h
  have h1 : cyclotomic 1 ℤ = toPoly [-1, 1] := by
    rw [cyclotomic_one ℤ]
    simp [toPoly]
    ring
  have hp_eq : cyclotomic p ℤ = toPoly (List.replicate p 1) := by
    rw [cyclotomic_prime ℤ p, toPoly_replicate_one]
  have hq_eq : cyclotomic q ℤ = toPoly (List.replicate q 1) := by
    rw [cyclotomic_prime ℤ q, toPoly_replicate_one]
  have hphi_eq := eq_of_trim_eq hphi
  rw [toPoly_listMul, toPoly_listMul, toPoly_listMul, toPoly_xPowSubOne (p * q) hpq_pos] at hphi_eq
  rw [← h1, ← hp_eq, ← hq_eq] at hphi_eq
  have hne : cyclotomic 1 ℤ * cyclotomic p ℤ * cyclotomic q ℤ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact cyclotomic_ne_zero _ ℤ
  have hcyc : cyclotomic (p * q) ℤ = toPoly phi := by
    apply mul_left_cancel₀ hne
    linear_combination hprod - hphi_eq
  have heq := eq_of_trim_eq hcheck
  rw [toPoly_listScale, toPoly_listAdd, toPoly_listMul, toPoly_listScale, toPoly_listMul] at heq
  simp only [map_ofNat, map_neg, map_mul, map_pow, map_one, map_natCast] at heq
  rw [hcyc]
  linear_combination heq

private lemma mem_valid_list {n : ℕ} (hn : n ∈ Finset.Icc 3 35)
    (hodd : Odd n) (hsq : Squarefree n) :
    n ∈ ([3, 5, 7, 11, 13, 15, 17, 19, 21, 23, 29, 31, 33, 35] : List ℕ) := by
  have hle : 3 ≤ n ∧ n ≤ 35 := Finset.mem_Icc.mp hn
  have h9 : n ≠ 9 := by rintro rfl; exact absurd (hsq 3 (by norm_num)) (by decide)
  have h25 : n ≠ 25 := by rintro rfl; exact absurd (hsq 5 (by norm_num)) (by decide)
  have h27 : n ≠ 27 := by rintro rfl; exact absurd (hsq 3 (by norm_num)) (by decide)
  rcases hodd with ⟨k, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_131833.main := by
  intro n hn hodd hsq
  have hm := mem_valid_list hn hodd hsq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨toPoly [1, 2], toPoly [-1], prove_prime 3 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [2, 1, 2], toPoly [0, -1], prove_prime 5 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [-2, -1, 1, 2], toPoly [0, -1, -1], prove_prime 7 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [-2, -1, 2, -2, 1, 2], toPoly [0, -1, 0, 0, -1],
      prove_prime 11 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [2, 1, 4, -1, 4, 1, 2], toPoly [0, -1, 0, -1, 0, -1],
      prove_prime 13 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [2, -1, -4, -1, 2], toPoly [0, 1, 0, -1],
      prove_semiprime 3 5 (by decide) (by decide) (by decide) (by decide)
        [1, -1, 0, 1, -1, 1, 0, -1, 1] _ _ (by decide) (by decide)⟩
  · exact ⟨toPoly [2, 1, 5, 7, 4, 7, 5, 1, 2], toPoly [0, -1, -1, -1, -2, -1, -1, -1],
      prove_prime 17 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [-2, -1, 4, -3, -5, 5, 3, -4, 1, 2], toPoly [0, -1, 0, 1, -1, -1, 1, 0, -1],
      prove_prime 19 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [2, -1, 5, -7, 5, -1, 2], toPoly [0, -1, 1, -1, 1, -1],
      prove_semiprime 3 7 (by decide) (by decide) (by decide) (by decide)
        [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1] _ _ (by decide) (by decide)⟩
  · exact ⟨toPoly [-2, -1, 5, 8, 7, 4, -4, -7, -8, -5, 1, 2],
      toPoly [0, -1, -1, 0, 1, 2, 2, 1, 0, -1, -1],
      prove_prime 23 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [2, 1, 8, -3, 1, -2, 3, 9, 3, -2, 1, -3, 8, 1, 2],
      toPoly [0, -1, 0, -1, 1, 0, -1, -1, -1, 0, 1, -1, 0, -1],
      prove_prime 29 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [-2, -1, 7, 11, -2, -8, 3, 5, -5, -3, 8, 2, -11, -7, 1, 2],
      toPoly [0, -1, -1, 1, 2, 0, -1, 1, 1, -1, 0, 2, 1, -1, -1],
      prove_prime 31 (by decide) _ _ (by decide)⟩
  · exact ⟨toPoly [2, -1, 8, 5, 2, 14, 2, 5, 8, -1, 2],
      toPoly [0, -1, 0, -1, -2, 0, -2, -1, 0, -1],
      prove_semiprime 3 11 (by decide) (by decide) (by decide) (by decide)
        [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1] _ _
        (by decide) (by decide)⟩
  · exact ⟨toPoly [2, -1, -9, 13, -5, -13, 24, -13, -5, 13, -9, -1, 2],
      toPoly [0, 1, -1, -1, 3, -3, 0, 3, -3, 1, 1, -1],
      prove_semiprime 5 7 (by decide) (by decide) (by decide) (by decide)
        [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1] _ _
        (by decide) (by decide)⟩
