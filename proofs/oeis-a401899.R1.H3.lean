import OMAReductions.R_oeis_a401899_R1

-- Step oeis-a401899.R1.H3: hypothesis H3 of reduction oeis-a401899.R1
-- Credit: @ardadogan05

namespace OMA.P_oeis_a401899_R1_H3

open OMA.S_oeis_a401899

private noncomputable def M (r : ℝ) (b : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s : ℝ := if b = 0 then 1 else 1 / 2
  !![1 - s * r, s; -r, 1]

private noncomputable def Dlist (r : ℝ) (l : List ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (l.map (M r)).reverse.prod

private lemma Dlist_nil (r : ℝ) : Dlist r [] = 1 := by
  simp [Dlist]

private lemma Dlist_singleton (r : ℝ) (b : ℕ) : Dlist r [b] = M r b := by
  simp [Dlist]

private lemma Dlist_append (r : ℝ) (l₁ l₂ : List ℕ) :
    Dlist r (l₁ ++ l₂) = Dlist r l₂ * Dlist r l₁ := by
  simp [Dlist, List.map_append, List.reverse_append, List.prod_append]

private lemma D_eq_Dlist (n : ℕ) (r : ℝ) :
    ((List.range n).map fun j =>
      let s : ℝ := if fibWord j = 0 then 1 else 1 / 2
      (!![1 - s * r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod =
      Dlist r ((List.range n).map fibWord) := by
  simp [Dlist, M, List.map_map, Function.comp_def]

private lemma det_M (r : ℝ) (b : ℕ) : (M r b).det = 1 := by
  unfold M
  by_cases hb : b = 0 <;> simp [hb, Matrix.det_fin_two]

private lemma det_Dlist (r : ℝ) (l : List ℕ) : (Dlist r l).det = 1 := by
  induction l with
  | nil => simp [Dlist_nil]
  | cons b t ih =>
    rw [show b :: t = [b] ++ t from rfl, Dlist_append, Matrix.det_mul, ih, Dlist_singleton, det_M]
    ring

private lemma Dlist_zero_entries (l : List ℕ) :
    (Dlist 0 l) 0 0 = 1 ∧ (Dlist 0 l) 1 0 = 0 ∧ (Dlist 0 l) 1 1 = 1 ∧
      (l.length : ℝ) / 2 ≤ (Dlist 0 l) 0 1 := by
  induction l with
  | nil =>
    simp [Dlist_nil]
  | cons b t ih =>
    rcases ih with ⟨h00, h10, h11, h01⟩
    have hmul_eq : Dlist 0 (b :: t) = Dlist 0 t * M 0 b := by
      rw [show b :: t = [b] ++ t from rfl, Dlist_append, Dlist_singleton]
    have hM00 : M 0 b 0 0 = 1 := by by_cases hb : b = 0 <;> simp [M, hb]
    have hM10 : M 0 b 1 0 = 0 := by by_cases hb : b = 0 <;> simp [M, hb]
    have hM11 : M 0 b 1 1 = 1 := by by_cases hb : b = 0 <;> simp [M, hb]
    have hM01 : (1 : ℝ) / 2 ≤ M 0 b 0 1 := by
      by_cases hb : b = 0 <;> simp [M, hb] <;> norm_num
    rw [hmul_eq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h00, hM00, hM10]; ring
    · rw [h10, h11, hM00, hM10]; ring
    · rw [h10, h11, hM11]; ring
    · have hlen : ((b :: t).length : ℝ) = (t.length : ℝ) + 1 := by simp
      rw [h00, hM11, hlen]
      linarith

private lemma Dlist_zero_ne_one {l : List ℕ} (hl : 0 < l.length) : Dlist 0 l ≠ 1 := by
  intro h
  have h01 := (Dlist_zero_entries l).2.2.2
  have h1 : (Dlist 0 l) 0 1 = 0 := by rw [h]; simp
  have hpos : (0 : ℝ) < (l.length : ℝ) / 2 := by
    have : (0 : ℝ) < l.length := by exact_mod_cast hl
    linarith
  linarith

-- 2x2 SL_2(R) algebra helpers

private lemma sq_eq_trace_mul_sub_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [Matrix.det_fin_two] at hA
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;>
    nlinarith

private lemma mul_inv_of_det_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1) :
    A * (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) = 1 ∧
      (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) * A = 1 := by
  rw [Matrix.det_fin_two] at hA
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace] <;>
    nlinarith

private lemma trace_mul_add_trace_mul_inv (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    (U * V).trace + (U * (V.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - V)).trace =
      U.trace * V.trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma sq_mul_sq_eq_one_imp {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.det = 1) (hB : B.det = 1) (htr : B.trace = A.trace)
    (hBA : B * B * (A * A) = 1) (ht : A.trace ≠ 0) :
    B * A = 1 ∧ (A - B).det = 4 - A.trace ^ 2 := by
  set t := A.trace
  let B' : Matrix (Fin 2) (Fin 2) ℝ := t • (1 : Matrix (Fin 2) (Fin 2) ℝ) - B
  have hBB' : B' * B = 1 := by
    have := (mul_inv_of_det_one hB).2
    simpa [B', t, htr] using this
  have hsq : A * A = B' * B' := by
    calc
      A * A = 1 * (A * A) := (one_mul _).symm
      _ = (B' * B) * (A * A) := by rw [hBB']
      _ = (B' * (1 * B)) * (A * A) := by rw [one_mul]
      _ = (B' * ((B' * B) * B)) * (A * A) := by rw [hBB']
      _ = (B' * B') * (B * B * (A * A)) := by simp only [mul_assoc]
      _ = B' * B' := by rw [hBA, mul_one]
  have hbtr : B 0 0 + B 1 1 = t := by
    simpa [t, Matrix.trace, Fin.sum_univ_two] using htr
  have hB'det : B'.det = 1 := by
    rw [Matrix.det_fin_two] at hB ⊢
    simp [B']
    have h1 : t - B 0 0 = B 1 1 := by linarith
    have h2 : t - B 1 1 = B 0 0 := by linarith
    rw [h1, h2]
    linarith
  have hB'tr : B'.trace = t := by
    simp [B', Matrix.trace, Fin.sum_univ_two]
    linarith
  have hA2 := sq_eq_trace_mul_sub_one hA
  have hB'2 := sq_eq_trace_mul_sub_one hB'det
  rw [hA2, hB'2, hB'tr] at hsq
  change t • A - (1 : Matrix (Fin 2) (Fin 2) ℝ) = t • B' - (1 : Matrix (Fin 2) (Fin 2) ℝ) at hsq
  have hAB : A = B' := by
    ext i j
    have h0 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) hsq
    change t * A i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
      t * B' i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j at h0
    have hmul : t * A i j = t * B' i j := by linarith
    exact mul_left_cancel₀ ht hmul
  refine ⟨?_, ?_⟩
  · rw [hAB]
    have := (mul_inv_of_det_one hB).1
    simpa [B', t, htr] using this
  · rw [hAB, Matrix.det_fin_two]
    rw [Matrix.det_fin_two] at hB
    simp [B']
    have h1 : t - B 0 0 = B 1 1 := by linarith
    have h2 : t - B 1 1 = B 0 0 := by linarith
    rw [h1, h2, ← hbtr]
    linear_combination 4 * hB

private lemma sq_eq_inv_sq_imp {P Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.det = 1) (hQ : Q.det = 1) (hPQ : Q * Q * (P * P) = 1) :
    (P.trace = 0 ∧ Q.trace = 0) ∨ ((Q * P).trace = 2 ∨ (Q * P).trace = -2) := by
  set p := P.trace
  set q := Q.trace
  let P' : Matrix (Fin 2) (Fin 2) ℝ := p • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P
  have hPP' : P * P' = 1 := (mul_inv_of_det_one hP).1
  have hsq : Q * Q = P' * P' := by
    calc
      Q * Q = Q * Q * 1 := (mul_one _).symm
      _ = Q * Q * (P * P') := by rw [hPP']
      _ = Q * Q * (P * 1 * P') := by rw [mul_one]
      _ = Q * Q * (P * (P * P') * P') := by rw [hPP']
      _ = (Q * Q * (P * P)) * (P' * P') := by simp only [mul_assoc]
      _ = P' * P' := by rw [hPQ, one_mul]
  have hp_def : P 0 0 + P 1 1 = p := by simp [p, Matrix.trace, Fin.sum_univ_two]
  have hP'det : P'.det = 1 := by
    rw [Matrix.det_fin_two] at hP ⊢
    simp [P']
    have h1 : p - P 0 0 = P 1 1 := by linarith
    have h2 : p - P 1 1 = P 0 0 := by linarith
    rw [h1, h2]
    linarith
  have hP'tr : P'.trace = p := by
    simp [P', Matrix.trace, Fin.sum_univ_two]
    linarith
  have hQ2 := sq_eq_trace_mul_sub_one hQ
  have hP'2 := sq_eq_trace_mul_sub_one hP'det
  rw [hQ2, hP'2, hP'tr] at hsq
  change q • Q - (1 : Matrix (Fin 2) (Fin 2) ℝ) = p • P' - (1 : Matrix (Fin 2) (Fin 2) ℝ) at hsq
  have htr_sq : (q • Q - (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace =
      (p • P' - (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace := by
    rw [hsq]
  have hqp : q = p ∨ q = -p := by
    simp [Matrix.trace, Fin.sum_univ_two] at htr_sq
    have hq_def : Q 0 0 + Q 1 1 = q := by simp [q, Matrix.trace, Fin.sum_univ_two]
    have hp'_def : P' 0 0 + P' 1 1 = p := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hP'tr
    have hL : q * Q 0 0 + q * Q 1 1 = q ^ 2 := by
      calc
        q * Q 0 0 + q * Q 1 1 = q * (Q 0 0 + Q 1 1) := by ring
        _ = q * q := by rw [hq_def]
        _ = q ^ 2 := by ring
    have hR : p * P' 0 0 + p * P' 1 1 = p ^ 2 := by
      calc
        p * P' 0 0 + p * P' 1 1 = p * (P' 0 0 + P' 1 1) := by ring
        _ = p * p := by rw [hp'_def]
        _ = p ^ 2 := by ring
    have : q ^ 2 = p ^ 2 := by linarith
    rcases mul_eq_zero.mp (show (q - p) * (q + p) = 0 by nlinarith) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  by_cases hp0 : p = 0
  · refine Or.inl ⟨hp0, ?_⟩
    rcases hqp with h | h <;> linarith
  · refine Or.inr ?_
    rcases hqp with hqeq | hqneg
    · left
      have hQeq : Q = P' := by
        ext i j
        have h0 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) hsq
        rw [hqeq] at h0
        change p * Q i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
          p * P' i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j at h0
        have hmul : p * Q i j = p * P' i j := by linarith
        exact mul_left_cancel₀ hp0 hmul
      rw [hQeq, (mul_inv_of_det_one hP).2]
      simp [Matrix.trace]
    · right
      have hQeq : Q = -P' := by
        ext i j
        have h0 := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X i j) hsq
        rw [hqneg] at h0
        change -p * Q i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j =
          p * P' i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j at h0
        have hmul : p * (-Q i j) = p * P' i j := by linarith
        have h1 := mul_left_cancel₀ hp0 hmul
        change Q i j = -P' i j
        linarith
      rw [hQeq, neg_mul, (mul_inv_of_det_one hP).2]
      simp [Matrix.trace]

-- Fibonacci word combinatorics

private lemma fibStr_length (m : ℕ) : (fibStr m).length = Nat.fib (m + 2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | k
    · rfl
    · rfl
    · rw [fibStr, List.length_append, ih (k + 1) (by omega), ih k (by omega)]
      have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 2 + 1) := Nat.fib_add_two
      rw [hfib, show k + 1 + 2 = k + 2 + 1 by ring]
      ring

private lemma fibStr_prefix_succ (m : ℕ) : fibStr m <+: fibStr (m + 1) := by
  rcases m with _ | k
  · exact ⟨[1], rfl⟩
  · exact ⟨fibStr k, rfl⟩

private lemma fibStr_prefix {m n : ℕ} (h : m ≤ n) : fibStr m <+: fibStr n := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (fibStr_prefix_succ _)

private lemma lt_fib_add_two (m : ℕ) : m < Nat.fib (m + 2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m with _ | _ | k
    · decide
    · decide
    · have h1 := ih (k + 1) (by omega)
      have h2 : 0 < Nat.fib (k + 2) := by
        have := ih k (by omega)
        omega
      have h3 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      rw [show k + 1 + 1 + 2 = k + 4 by ring]
      rw [show k + 1 + 2 = k + 3 by ring] at h1
      omega

private lemma fibWord_eq_getElem {m j : ℕ} (hj : j < (fibStr m).length) :
    fibWord j = (fibStr m)[j] := by
  unfold fibWord
  have hj2 : j < (fibStr (j + 2)).length := by
    rw [fibStr_length]
    exact lt_trans (by omega) (lt_fib_add_two (j + 2))
  rw [List.getD_eq_getElem _ _ hj2]
  have h1 : fibStr (j + 2) <+: fibStr (max (j + 2) m) := fibStr_prefix (le_max_left _ _)
  have h2 : fibStr m <+: fibStr (max (j + 2) m) := fibStr_prefix (le_max_right _ _)
  rw [h1.getElem hj2, h2.getElem hj]

private lemma map_fibWord_range_eq_take {m n : ℕ} (hn : n ≤ (fibStr m).length) :
    (List.range n).map fibWord = (fibStr m).take n := by
  apply List.ext_getElem
  · simp [List.length_take, Nat.min_eq_left hn]
  · intro j hj1 hj2
    have hjn : j < n := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    exact fibWord_eq_getElem (lt_of_lt_of_le hjn hn)

private def fibR : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => fibStr n

private lemma fibStr_succ_eq_append_fibR (n : ℕ) : fibStr (n + 1) = fibStr n ++ fibR n := by
  rcases n with _ | k <;> rfl

private lemma fibStr_add_two_eq (n : ℕ) :
    fibStr (n + 2) = fibStr n ++ fibR n ++ fibStr n := by
  rw [fibStr, fibStr_succ_eq_append_fibR]

private lemma fibStr_add_five_eq (n : ℕ) :
    let U := fibStr n ++ fibR n ++ fibStr n
    let V := fibR n ++ fibStr n ++ fibStr n
    fibStr (n + 5) = (U ++ U ++ V ++ V) ++ fibR n := by
  dsimp only
  have h3 : fibStr (n + 3) = (fibStr n ++ fibR n ++ fibStr n) ++ (fibStr n ++ fibR n) := by
    rw [fibStr, fibStr_add_two_eq, fibStr_succ_eq_append_fibR]
  have h4 : fibStr (n + 4) =
      (fibStr n ++ fibR n ++ fibStr n) ++ (fibStr n ++ fibR n) ++
        (fibStr n ++ fibR n ++ fibStr n) := by
    rw [fibStr, h3, fibStr_add_two_eq]
  rw [fibStr, h4, h3]
  simp only [List.append_assoc]

private lemma map_fibWord_fib (n : ℕ) :
    (List.range (Nat.fib (n + 4))).map fibWord = fibStr n ++ fibR n ++ fibStr n := by
  have hlen : Nat.fib (n + 4) = (fibStr (n + 2)).length := (fibStr_length (n + 2)).symm
  rw [hlen, map_fibWord_range_eq_take le_rfl, List.take_length, fibStr_add_two_eq]

private lemma map_fibWord_four_fib (n : ℕ) :
    (List.range (4 * Nat.fib (n + 4))).map fibWord =
      let U := fibStr n ++ fibR n ++ fibStr n
      let V := fibR n ++ fibStr n ++ fibStr n
      U ++ U ++ V ++ V := by
  dsimp only
  set U := fibStr n ++ fibR n ++ fibStr n
  set V := fibR n ++ fibStr n ++ fibStr n
  have hUlen : U.length = Nat.fib (n + 4) := by
    dsimp [U]
    rw [← fibStr_add_two_eq, fibStr_length]
  have hRlen : (fibR n).length + (fibStr n).length = Nat.fib (n + 3) := by
    rcases n with _ | k
    · decide
    · simp only [fibR, fibStr_length]
      have hfib : Nat.fib (k + 1 + 3) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := by
        rw [show k + 1 + 3 = (k + 2) + 2 by ring, show k + 1 + 2 = k + 2 + 1 by ring, Nat.fib_add_two]
      omega
  have hVlen : V.length = Nat.fib (n + 4) := by
    dsimp [V]
    rw [List.length_append, List.length_append, hRlen, fibStr_length]
    have hfib : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
    omega
  have hlen : (U ++ U ++ V ++ V).length = 4 * Nat.fib (n + 4) := by
    simp only [List.length_append, hUlen, hVlen]
    ring
  have htake_le : 4 * Nat.fib (n + 4) ≤ (fibStr (n + 5)).length := by
    rw [fibStr_add_five_eq, List.length_append, hlen]
    exact Nat.le_add_right _ _
  rw [map_fibWord_range_eq_take htake_le, fibStr_add_five_eq, ← hlen, List.take_left]

-- Fibonacci matrix sequence T

private noncomputable def T (r : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => M r 1
  | 1 => M r 0
  | j + 2 => T r j * T r (j + 1)

private lemma T_eq_Dlist_fibStr (r : ℝ) (j : ℕ) : T r (j + 1) = Dlist r (fibStr j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | k
    · simp [T, fibStr, Dlist_singleton]
    · simp [T, fibStr, Dlist]
    · rw [T, fibStr, Dlist_append, ih k (by omega), ih (k + 1) (by omega)]

private lemma T_eq_Dlist_fibR (r : ℝ) (n : ℕ) : T r n = Dlist r (fibR n) := by
  rcases n with _ | k
  · simp [T, fibR, Dlist_singleton]
  · exact T_eq_Dlist_fibStr r k

private lemma det_T (r : ℝ) (j : ℕ) : (T r j).det = 1 := by
  rw [T_eq_Dlist_fibR]
  exact det_Dlist r (fibR j)

private lemma det_comm_T (r : ℝ) (j : ℕ) :
    (T r j * T r (j + 1) - T r (j + 1) * T r j).det = -(r ^ 2 / 4) := by
  induction j with
  | zero =>
    change (M r 1 * M r 0 - M r 0 * M r 1).det = -(r ^ 2 / 4)
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  | succ j ih =>
    have hfac : T r (j + 1) * T r (j + 2) - T r (j + 2) * T r (j + 1) =
        (-(T r j * T r (j + 1) - T r (j + 1) * T r j)) * T r (j + 1) := by
      rw [T]
      noncomm_ring
    rw [hfac, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, det_T]
    norm_num
    exact ih

private lemma trace_T_rec (r : ℝ) (j : ℕ) :
    (T r (j + 3)).trace + (T r j).trace = (T r (j + 2)).trace * (T r (j + 1)).trace := by
  set U := T r (j + 2)
  set V := T r (j + 1)
  set W := T r j
  have hU : U = W * V := rfl
  have h3 : T r (j + 3) = V * U := rfl
  have hVinv : V * (V.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - V) = 1 :=
    (mul_inv_of_det_one (det_T r (j + 1))).1
  have hUW : U * (V.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - V) = W := by
    rw [hU, mul_assoc, hVinv, mul_one]
  have htr3 : (T r (j + 3)).trace = (U * V).trace := by
    rw [h3, Matrix.trace_mul_comm]
  rw [htr3, ← hUW]
  exact trace_mul_add_trace_mul_inv U V

private lemma not_both_trace_T_zero (r : ℝ) :
    ∀ j : ℕ, ¬ ((T r j).trace = 0 ∧ (T r (j + 1)).trace = 0) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | k
    · rintro ⟨h0, h1⟩
      have ht0 : (T r 0).trace = 2 - r / 2 := by
        simp [T, M, Matrix.trace, Fin.sum_univ_two]; ring
      have ht1 : (T r 1).trace = 2 - r := by
        simp [T, M, Matrix.trace, Fin.sum_univ_two]; ring
      linarith
    · rintro ⟨h1, h2⟩
      have ht1 : (T r 1).trace = 2 - r := by
        simp [T, M, Matrix.trace, Fin.sum_univ_two]; ring
      have ht2 : (T r 2).trace = 2 - 3 * r + r ^ 2 / 2 := by
        change (M r 1 * M r 0).trace = _
        simp [M, Matrix.trace, Fin.sum_univ_two]
        ring
      nlinarith
    · rintro ⟨h2, h3⟩
      have hrec := trace_T_rec r 0
      rw [h3, h2, zero_mul, zero_add] at hrec
      have ht0 : (T r 0).trace = 2 - r / 2 := by
        simp [T, M, Matrix.trace, Fin.sum_univ_two]; ring
      have ht2 : (T r 2).trace = 2 - 3 * r + r ^ 2 / 2 := by
        change (M r 1 * M r 0).trace = _
        simp [M, Matrix.trace, Fin.sum_univ_two]
        ring
      nlinarith
    · rintro ⟨h3, h4⟩
      have hrec1 := trace_T_rec r (k + 1)
      have hrec0 := trace_T_rec r k
      have hk1 : (T r (k + 1)).trace = 0 := by
        rw [show k + 1 + 3 = k + 4 by ring, show k + 1 + 2 = k + 3 by ring] at hrec1
        rw [h4, h3, zero_mul, zero_add] at hrec1
        exact hrec1
      have hk0 : (T r k).trace = 0 := by
        rw [h3, hk1, mul_zero, zero_add] at hrec0
        exact hrec0
      exact ih k (by omega) ⟨hk0, hk1⟩

private lemma solution_aux (k : ℕ) (hk : 4 ≤ k) (r : ℝ) :
    ((List.range (4 * Nat.fib k)).map fun j =>
      let s : ℝ := if fibWord j = 0 then 1 else 1 / 2
      (!![1 - s * r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod = 1 ↔
    (((List.range (Nat.fib k)).map fun j =>
      let s : ℝ := if fibWord j = 0 then 1 else 1 / 2
      (!![1 - s * r, s; -r, 1] : Matrix (Fin 2) (Fin 2) ℝ)).reverse.prod).trace = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  rw [D_eq_Dlist, D_eq_Dlist, map_fibWord_four_fib, map_fibWord_fib]
  dsimp only
  set u := T r n
  set v := T r (n + 1)
  have hu : Dlist r (fibR n) = u := (T_eq_Dlist_fibR r n).symm
  have hv : Dlist r (fibStr n) = v := (T_eq_Dlist_fibStr r n).symm
  set A := v * (u * v)
  set B := v * (v * u)
  have hA_eq : Dlist r (fibStr n ++ fibR n ++ fibStr n) = A := by
    rw [Dlist_append, Dlist_append, hv, hu]
  have hB_eq : Dlist r (fibR n ++ fibStr n ++ fibStr n) = B := by
    rw [Dlist_append, Dlist_append, hv, hu]
  have hD4_eq :
      Dlist r ((fibStr n ++ fibR n ++ fibStr n) ++ (fibStr n ++ fibR n ++ fibStr n) ++
        (fibR n ++ fibStr n ++ fibStr n) ++ (fibR n ++ fibStr n ++ fibStr n)) =
      B * B * (A * A) := by
    rw [Dlist_append, hB_eq, Dlist_append, hB_eq, Dlist_append, hA_eq, ← mul_assoc B B (A * A)]
  rw [hD4_eq, hA_eq]
  have hu_det : u.det = 1 := det_T r n
  have hv_det : v.det = 1 := det_T r (n + 1)
  have hA_det : A.det = 1 := by simp [A, Matrix.det_mul, hv_det, hu_det]
  have hB_det : B.det = 1 := by simp [B, Matrix.det_mul, hv_det, hu_det]
  have htr : B.trace = A.trace := by
    simp only [A, B]
    rw [Matrix.trace_mul_comm v (u * v), mul_assoc, Matrix.trace_mul_comm u (v * v), ← mul_assoc]
  constructor
  · intro h1
    by_contra ht
    have hr : r ≠ 0 := by
      rintro rfl
      have hfib_pos : 0 < Nat.fib (n + 4) := by
        rw [← fibStr_length (n + 2), fibStr_add_two_eq]
        simp only [List.length_append]
        have : 0 < (fibR n).length := by rcases n with _ | m <;> simp [fibR, fibStr_length]
        omega
      have hlen : 0 < ((List.range (4 * Nat.fib (n + 4))).map fibWord).length := by
        simp [hfib_pos]
      have hzero : Dlist 0 ((List.range (4 * Nat.fib (n + 4))).map fibWord) = 1 := by
        rw [map_fibWord_four_fib]
        exact hD4_eq.trans h1
      exact Dlist_zero_ne_one hlen hzero
    obtain ⟨hBA, hdet1⟩ := sq_mul_sq_eq_one_imp hA_det hB_det htr h1 ht
    have hAmB : A - B = v * (u * v - v * u) := by
      simp only [A, B]
      noncomm_ring
    have hdet2 : (A - B).det = -(r ^ 2 / 4) := by
      rw [hAmB, Matrix.det_mul, hv_det, one_mul]
      exact det_comm_T r n
    have htr_ne : A.trace ≠ 2 ∧ A.trace ≠ -2 := by
      have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      have hsq_eq : A.trace ^ 2 = 4 + r ^ 2 / 4 := by linarith
      constructor <;> intro he <;> rw [he] at hsq_eq <;> linarith
    set P := v
    set Q := P * u
    have hP_det : P.det = 1 := hv_det
    have hQ_det : Q.det = 1 := by
      dsimp [Q]
      rw [Matrix.det_mul, hP_det, hu_det, one_mul]
    have hQP_A : Q * P = A := by simp [Q, P, A, mul_assoc]
    have hPQ_B : P * Q = B := by simp [Q, P, B]
    have hPQ_id : P * Q * (Q * P) = 1 := by rw [hPQ_B, hQP_A, hBA]
    let P' : Matrix (Fin 2) (Fin 2) ℝ := P.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - P
    have hP'P : P' * P = 1 := (mul_inv_of_det_one hP_det).2
    have hQ2P2 : Q * Q * (P * P) = 1 := by
      calc
        Q * Q * (P * P) = P' * (P * Q * (Q * P)) * P := by
          rw [mul_assoc P' (P * Q * (Q * P)) P, mul_assoc (P * Q) (Q * P) P]
          rw [← mul_assoc P' (P * Q) (Q * P * P), ← mul_assoc P' P Q, hP'P, one_mul]
          noncomm_ring
        _ = P' * 1 * P := by rw [hPQ_id]
        _ = P' * P := by rw [mul_one]
        _ = 1 := hP'P
    rcases sq_eq_inv_sq_imp hP_det hQ_det hQ2P2 with ⟨hP0, hQ0⟩ | htr2
    · have hT1 : (T r (n + 1)).trace = 0 := hP0
      have hT2 : (T r (n + 2)).trace = 0 := by
        rw [T, Matrix.trace_mul_comm]
        exact hQ0
      exact not_both_trace_T_zero r (n + 1) ⟨hT1, hT2⟩
    · rw [hQP_A] at htr2
      rcases htr2 with h2 | h2
      · exact htr_ne.1 h2
      · exact htr_ne.2 h2
  · intro ht
    have hA2 : A * A = -1 := by
      have h := sq_eq_trace_mul_sub_one hA_det
      rw [ht, zero_smul, zero_sub] at h
      exact h
    have hB2 : B * B = -1 := by
      have h := sq_eq_trace_mul_sub_one hB_det
      rw [htr, ht, zero_smul, zero_sub] at h
      exact h
    rw [hB2, hA2]
    noncomm_ring

end OMA.P_oeis_a401899_R1_H3

theorem OMA.solution : OMA.R_oeis_a401899_R1.H3 :=
  OMA.P_oeis_a401899_R1_H3.solution_aux
