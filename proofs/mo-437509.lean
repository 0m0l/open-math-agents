import OMAStatements.S_mo_437509
import Mathlib

namespace OMA.P437509
open OMA.S_mo_437509 Polynomial

def a (z : List Bool) : ℕ := aBits z.length z

lemma length_clearFirst (z : List Bool) : (clearFirst z).length = z.length := by
  induction z with
  | nil => rfl
  | cons b t ih => cases b <;> simp [clearFirst, ih]

lemma aBits_fuel : ∀ (d : ℕ) (z : List Bool), z.length ≤ d → aBits d z = aBits z.length z := by
  intro d
  induction d with
  | zero =>
    intro z hz
    have : z = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hz)
    subst this; rfl
  | succ d ih =>
    intro z hz
    match z, hz with
    | [], _ => rfl
    | true :: t, hz =>
      have ht : t.length ≤ d := by simpa using hz
      simp only [aBits, List.length_cons]
      exact ih t ht
    | false :: t, hz =>
      have ht : t.length ≤ d := by simpa using hz
      simp only [aBits, List.length_cons]
      rw [ih t ht, ih (clearFirst t) (by rw [length_clearFirst]; exact ht), length_clearFirst]

lemma a_true (z : List Bool) : a (true :: z) = a z := by simp [a, aBits]

lemma a_false (z : List Bool) :
    a (false :: z) = a z + (if true ∈ z then a (clearFirst z) else 0) := by
  simp only [a, aBits, List.length_cons, length_clearFirst]

lemma a_false' (z : List Bool) (h : true ∈ z) : a (false :: z) = a z + a (clearFirst z) := by
  rw [a_false, if_pos h]

lemma clearFirst_rep (g : ℕ) (t : List Bool) :
    clearFirst (List.replicate g false ++ true :: t) = List.replicate (g + 1) false ++ t := by
  induction g with
  | zero => rfl
  | succ g ih =>
    simp only [List.replicate_succ, List.cons_append, clearFirst]
    rw [ih]
    simp [List.replicate_succ]

lemma a_ones (k : ℕ) (t : List Bool) : a (List.replicate k true ++ t) = a t := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ, List.cons_append, a_true, ih]

lemma a_zeros (g : ℕ) : a (List.replicate g false) = 1 := by
  induction g with
  | zero => rfl
  | succ g ih =>
    rw [List.replicate_succ, a_false, ih, if_neg (by simp)]

lemma a_rep : ∀ (g k : ℕ),
    a (List.replicate g false ++ List.replicate k true) = (g + k).choose g := by
  intro g
  induction g with
  | zero =>
    intro k
    have h0 := a_ones k []
    have h1 : a [] = 1 := rfl
    rw [h1] at h0
    simpa using h0
  | succ g ihg =>
    intro k
    induction k with
    | zero => simpa using a_zeros (g + 1)
    | succ k ihk =>
      have h1 : List.replicate (g + 1) false ++ List.replicate (k + 1) true
          = false :: (List.replicate g false ++ true :: List.replicate k true) := by
        simp [List.replicate_succ]
      rw [h1, a_false' _ (by simp), clearFirst_rep, ihk]
      have h2 : List.replicate g false ++ true :: List.replicate k true
          = List.replicate g false ++ List.replicate (k + 1) true := by
        simp [List.replicate_succ]
      rw [h2, ihg (k + 1)]
      have e1 : g + (k + 1) = g + k + 1 := by ring
      have e2 : g + 1 + (k + 1) = (g + k + 1) + 1 := by ring
      have e3 : g + 1 + k = g + k + 1 := by ring
      rw [e1, e2, e3, Nat.choose_succ_succ (g + k + 1) g]

def tl (m : ℕ) : List Bool := false :: List.replicate (m + 1) true

def b (w : List Bool) (m : ℕ) : ℕ := a (w.map (fun x => !x) ++ tl m)

def S (w : List Bool) (m : ℕ) : ℕ := a (clearFirst (w.map (fun x => !x) ++ tl m))

lemma mem_tl (w : List Bool) (m : ℕ) : true ∈ w.map (fun x => !x) ++ tl m := by
  simp [tl]

lemma b_false (w : List Bool) (m : ℕ) : b (false :: w) m = b w m := by
  simp [b, a_true]

lemma b_true (w : List Bool) (m : ℕ) : b (true :: w) m = b w m + S w m := by
  simp only [b, S, List.map_cons, Bool.not_true, List.cons_append]
  exact a_false' _ (mem_tl w m)

lemma S_false (w : List Bool) (m : ℕ) : S (false :: w) m = b w m + S w m := by
  simp only [b, S, List.map_cons, Bool.not_false, List.cons_append, clearFirst]
  exact a_false' _ (mem_tl w m)

lemma rep_snoc (i : ℕ) (t : List Bool) :
    List.replicate i false ++ false :: t = List.replicate (i + 1) false ++ t := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [List.replicate_succ, List.cons_append, ih]

lemma b_rep (i m : ℕ) : b (List.replicate i true) m = (i + m + 2).choose (i + 1) := by
  simp only [b, tl, List.map_replicate, Bool.not_true]
  rw [rep_snoc, a_rep]
  congr 1
  ring

lemma S_rep (i m : ℕ) : S (List.replicate i true) m = (i + m + 2).choose (i + 2) := by
  simp only [S, tl, List.map_replicate, Bool.not_true]
  rw [rep_snoc, List.replicate_succ (n := m), clearFirst_rep, a_rep]
  congr 1
  ring

lemma key_rep (i m : ℕ) :
    (i + 2) * S (List.replicate i true) m = (m + 1) * b (List.replicate i true) m := by
  rw [S_rep, b_rep]
  have := Nat.choose_succ_right_eq (i + m + 2) (i + 1)
  have e : i + m + 2 - (i + 1) = m + 1 := by omega
  rw [e] at this
  linarith

lemma fillRun_rep (j : ℕ) : fillRun (List.replicate j true) = List.replicate j true := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, fillRun, ih]

lemma fillRun_cases (w : List Bool) : (∃ j, w = List.replicate j true) ∨
    (List.count true (fillRun w) = List.count true w + 1 ∧
      ∀ t, clearFirst (w.map (fun x => !x) ++ t) = (fillRun w).map (fun x => !x) ++ t) := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons x u ih =>
    cases x with
    | true =>
      rcases ih with ⟨j, rfl⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨j + 1, rfl⟩
      · right
        refine ⟨by simp [fillRun, h1], fun t => ?_⟩
        simp [fillRun, clearFirst, h2]
    | false =>
      right
      refine ⟨by simp [fillRun], fun t => ?_⟩
      simp [fillRun, clearFirst]

lemma S_claim (w : List Bool) (m : ℕ) :
    (fill w = w ∧ (List.count true w + 2) * S w m
        = ((List.count true w + 2) * (w.takeWhile (fun x => !x)).length + (m + 1)) * b w m) ∨
    (List.count true (fill w) = List.count true w + 1 ∧
      S w m = (w.takeWhile (fun x => !x)).length * b w m + b (fill w) m) := by
  induction w with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    have := key_rep 0 m
    simpa using this
  | cons x u ih =>
    cases x with
    | false =>
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨by simp [fill, h1], ?_⟩
        simp only [List.count_cons_of_ne (by decide : false ≠ true), S_false, b_false,
          List.takeWhile_cons, Bool.not_false, if_true, List.length_cons]
        rw [mul_add, h2]; ring
      · right
        refine ⟨by simp [fill, h1], ?_⟩
        simp only [S_false, b_false, fill, List.takeWhile_cons, Bool.not_false, if_true,
          List.length_cons]
        rw [h2]; ring
    | true =>
      rcases fillRun_cases u with ⟨j, rfl⟩ | ⟨h1, h2⟩
      · left
        refine ⟨by simp [fill, fillRun_rep], ?_⟩
        have := key_rep (j + 1) m
        simp only [List.replicate_succ] at this
        simp only [List.count_cons_self, List.count_replicate_self, List.takeWhile_cons,
          Bool.not_true]
        simp
        linarith
      · right
        refine ⟨by simp [fill, h1], ?_⟩
        simp only [List.takeWhile_cons, Bool.not_true]
        simp [S, b, fill, clearFirst, h2]

lemma fill_cases (w : List Bool) :
    fill w = w ∨ List.count true (fill w) = List.count true w + 1 := by
  rcases S_claim w 0 with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

lemma length_fillRun (w : List Bool) : (fillRun w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x t ih => cases x <;> simp [fillRun, ih]

lemma length_fill (w : List Bool) : (fill w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x t ih => cases x <;> simp [fill, ih, length_fillRun]

lemma row_fuel : ∀ (d : ℕ) (w : List Bool), w.length ≤ d → row d w = row w.length w := by
  intro d
  induction d with
  | zero =>
    intro z hz
    have : z = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hz)
    subst this; rfl
  | succ d ih =>
    intro z hz
    match z, hz with
    | [], _ => rfl
    | false :: t, hz =>
      have ht : t.length ≤ d := by simpa using hz
      simp only [row, List.length_cons]
      exact ih t ht
    | true :: t, hz =>
      have ht : t.length ≤ d := by simpa using hz
      simp only [row, List.length_cons]
      rw [ih t ht, ih (fill t) (by rw [length_fill]; exact ht), length_fill]

noncomputable def rw' (w : List Bool) : Polynomial ℕ := row w.length w

lemma rw'_nil : rw' [] = 1 + X := by simp [rw', row]

lemma rw'_false (w : List Bool) : rw' (false :: w) = rw' w := by simp [rw', row]

lemma rw'_true (w : List Bool) : rw' (true :: w)
    = C ((w.count true + 2) * ((w.takeWhile (fun x => !x)).length + 1)) * X * rw' w
      + rw' (fill w) := by
  simp only [rw', row, List.length_cons, length_fill]

noncomputable def Rv (p : Polynomial ℕ) (N : ℕ) (M : ℚ) : ℚ :=
  ∑ i ∈ Finset.range (N + 1), M ^ i * ((p.coeff (N - i) : ℕ) : ℚ)

lemma Rv_add (p q : Polynomial ℕ) (N : ℕ) (M : ℚ) : Rv (p + q) N M = Rv p N M + Rv q N M := by
  simp [Rv, mul_add, Finset.sum_add_distrib]

lemma Rv_CX (c : ℕ) (p : Polynomial ℕ) (N : ℕ) (M : ℚ) :
    Rv (C c * X * p) (N + 1) M = c * Rv p N M := by
  unfold Rv
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hlast : (C c * X * p).coeff (N + 1 - (N + 1)) = 0 := by simp [mul_assoc]
  rw [hlast]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < N + 1 := Finset.mem_range.mp hi
  have e : N + 1 - i = (N - i) + 1 := by omega
  rw [e, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  push_cast; ring

lemma Rv_shift (p : Polynomial ℕ) (N : ℕ) (M : ℚ) (h : p.coeff (N + 1) = 0) :
    Rv p (N + 1) M = M * Rv p N M := by
  unfold Rv
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.sub_zero, h, Nat.cast_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.add_sub_add_right]
  ring

lemma main_ind : ∀ (d : ℕ) (w : List Bool), w.length = d →
    (∀ j, List.count true w + 2 ≤ j → (rw' w).coeff j = 0) ∧
    (∀ m : ℕ, ((List.count true w + 1).factorial : ℚ) * (b w m : ℚ)
      = Rv (rw' w) (List.count true w + 1) ((m + 1 : ℕ) : ℚ)) := by
  intro d
  induction d with
  | zero =>
    intro w hw
    have : w = [] := List.length_eq_zero_iff.mp hw
    subst this
    refine ⟨fun j hj => ?_, fun m => ?_⟩
    · have hj' : 2 ≤ j := by simpa using hj
      rw [rw'_nil, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
        if_neg (by omega), if_neg (by omega)]
      norm_num
    · have hb : b [] m = m + 2 := by
        have := b_rep 0 m
        simpa using this
      rw [rw'_nil, hb]
      simp [Rv, Finset.sum_range_succ, Polynomial.coeff_one, Polynomial.coeff_X]
      ring
  | succ d ih =>
    intro w hw
    match w, hw with
    | false :: u, hw =>
      have hu : u.length = d := by simpa using hw
      obtain ⟨hQ, hP⟩ := ih u hu
      simp only [List.count_cons_of_ne (by decide : false ≠ true), rw'_false, b_false]
      exact ⟨hQ, hP⟩
    | true :: u, hw =>
      have hu : u.length = d := by simpa using hw
      obtain ⟨hQ, hP⟩ := ih u hu
      obtain ⟨hQf, hPf⟩ := ih (fill u) (by rw [length_fill]; exact hu)
      simp only [List.count_cons_self]
      refine ⟨fun j hj => ?_, fun m => ?_⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [rw'_true, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul, hQ j' (by omega), mul_zero, zero_add]
        rcases fill_cases u with h | h
        · rw [h]; exact hQ _ (by omega)
        · exact hQf _ (by rw [h]; omega)
      · rw [rw'_true, Rv_add, Rv_CX, ← hP m, b_true]
        rcases S_claim u m with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, Rv_shift _ _ _ (hQ _ le_rfl), ← hP m]
          have h2' := congrArg (Nat.cast : ℕ → ℚ) h2
          push_cast at h2'
          rw [Nat.factorial_succ (List.count true u + 1)]
          push_cast
          linear_combination ((List.count true u + 1).factorial : ℚ) * h2'
        · have hf := hPf m
          rw [h1] at hf
          rw [← hf, h2, Nat.factorial_succ (List.count true u + 1)]
          push_cast
          ring

end OMA.P437509

theorem OMA.solution : type_of% @OMA.S_mo_437509.main := by
  intro n m hn w z r
  obtain ⟨_, hP⟩ := OMA.P437509.main_ind w.length w rfl
  have h := hP m
  have hz : (OMA.S_mo_437509.aBits z.length z : ℚ) = (OMA.P437509.b w m : ℚ) := by
    have : z = w.map (fun x => !x) ++ OMA.P437509.tl m := by
      simp [z, OMA.P437509.tl]
    rw [this]; rfl
  have hsum : (∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) *
          (((OMA.S_mo_437509.row w.length w).coeff (r + 2 - k) : ℕ) : ℚ))
      = OMA.P437509.Rv (OMA.P437509.rw' w) (r + 1) ((m + 1 : ℕ) : ℚ) := by
    unfold OMA.P437509.Rv OMA.P437509.rw'
    symm
    apply Finset.sum_bij (fun i _ => i + 1)
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
      omega
    · intro i _ j _ hij
      omega
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      exact ⟨k - 1, by omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      have e1 : i + 1 - 1 = i := by omega
      have e2 : r + 2 - (i + 1) = r + 1 - i := by omega
      rw [e1, e2]
  rw [hz, hsum, ← h]
  have hne : ((r + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (r + 1).factorial_ne_zero
  show (OMA.P437509.b w m : ℚ) = 1 / ((r + 1).factorial : ℚ) *
    (((r + 1).factorial : ℚ) * (OMA.P437509.b w m : ℚ))
  field_simp
