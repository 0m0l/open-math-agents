import OMAStatements.S_mo_437509
import Mathlib

/-!
# MO 437509: proof of the closed form for A347205

Write a(l) for aBits on a bit list l. Unfolding the recursion, a(1 s) = a(s) and
a(0^(j+1) 1 s) = a(0^j 1 s) + a(0^(j+1) s), so a(0^k 1^M) is a binomial coefficient.
For F(w) = a(not w ++ 0 ++ 1^M) this gives F(0 t) = F(t), F(1 0^j u) = F(1 u) + j F(u),
F(1^(a+1) 0 s) = F(1^a 0 s) + F(1^(a+1) s) and F(1^a) = C(a+1+M, a+1).
The right side P(w) = E(row w)/(r+1)!, with E the reversed evaluation at M, satisfies
P(1 t) = (j+1) P(t) + P(fill t) when fill moves (t = 0^j 1^(a+1) 0 s), and
P(1 t) = (j+1 + M/(a+2)) P(t) when t = 0^j 1^a (fill t = t, degree bound on row).
Both sides therefore obey the same recursion and agree, by induction on the length of w.
-/

namespace MO437509

open OMA.S_mo_437509 Polynomial

/-! ## The counting side -/

def Ab (l : List Bool) : ℕ := aBits l.length l

theorem length_clearFirst : ∀ l : List Bool, (clearFirst l).length = l.length
  | [] => rfl
  | true :: w => by simp [clearFirst]
  | false :: w => by simp [clearFirst, length_clearFirst w]

theorem Ab_true (l : List Bool) : Ab (true :: l) = Ab l := by
  simp [Ab, aBits]

theorem Ab_false (l : List Bool) :
    Ab (false :: l) = Ab l + (if true ∈ l then Ab (clearFirst l) else 0) := by
  simp only [Ab, List.length_cons, aBits, length_clearFirst]

theorem clearFirst_rep (j : ℕ) (s : List Bool) :
    clearFirst (List.replicate j false ++ true :: s) = List.replicate (j + 1) false ++ s := by
  induction j with
  | zero => simp [clearFirst]
  | succ j ih => simp [List.replicate_succ, clearFirst, ih]

theorem Ab_rec (j : ℕ) (s : List Bool) :
    Ab (List.replicate (j + 1) false ++ true :: s) =
      Ab (List.replicate j false ++ true :: s) + Ab (List.replicate (j + 1) false ++ s) := by
  rw [List.replicate_succ, List.cons_append, Ab_false, if_pos (by simp), clearFirst_rep]
  rfl

theorem Ab_allfalse (k : ℕ) : Ab (List.replicate k false) = 1 := by
  induction k with
  | zero => simp [Ab, aBits]
  | succ k ih => rw [List.replicate_succ, Ab_false, if_neg (by simp), ih]

theorem Ab_block (M : ℕ) : ∀ k : ℕ,
    Ab (List.replicate k false ++ List.replicate M true) = (k + M).choose k := by
  induction M with
  | zero => intro k; simp [Ab_allfalse]
  | succ M ih =>
    intro k
    induction k with
    | zero =>
      have h := ih 0
      simp only [List.replicate_zero, List.nil_append, Nat.choose_zero_right] at h ⊢
      show Ab (true :: List.replicate M true) = 1
      rw [Ab_true, h]
    | succ k ihk =>
      have h1 : Ab (List.replicate k false ++ true :: List.replicate M true) =
          (k + (M + 1)).choose k := ihk
      show Ab (List.replicate (k + 1) false ++ true :: List.replicate M true) = _
      rw [Ab_rec, h1, ih (k + 1), show k + 1 + (M + 1) = (k + (M + 1)) + 1 by omega,
        Nat.choose_succ_succ, show k + 1 + M = k + (M + 1) by omega]

def Tl (M : ℕ) : List Bool := false :: List.replicate M true

def Fw (M : ℕ) (w : List Bool) : ℕ := Ab (w.map (fun b => !b) ++ Tl M)

theorem Fw_false (M : ℕ) (w : List Bool) : Fw M (false :: w) = Fw M w := by
  simp only [Fw, List.map_cons, Bool.not_false, List.cons_append, Ab_true]

theorem Fw_zeros (M j : ℕ) (w : List Bool) : Fw M (List.replicate j false ++ w) = Fw M w := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.replicate_succ, List.cons_append, Fw_false, ih]

theorem Fw_trues (M k : ℕ) (x : List Bool) :
    Fw M (List.replicate k true ++ x) =
      Ab (List.replicate k false ++ (x.map (fun b => !b) ++ Tl M)) := by
  simp [Fw, List.map_append, List.map_replicate, List.append_assoc]

theorem Fw_one (M : ℕ) (x : List Bool) :
    Fw M (true :: false :: x) = Fw M x + Fw M (true :: x) := by
  have h := Ab_rec 0 (x.map (fun b => !b) ++ Tl M)
  simp only [List.replicate_zero, List.nil_append, zero_add, List.replicate_one,
    List.singleton_append] at h
  simp only [Fw, List.map_cons, Bool.not_true, Bool.not_false, List.cons_append, h, Ab_true]

theorem Fw_zrun (M j : ℕ) (u : List Bool) :
    Fw M (true :: (List.replicate j false ++ u)) = Fw M (true :: u) + j * Fw M u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, Fw_one, Fw_zeros, ih]
    ring

theorem Fw_run (M a : ℕ) (s : List Bool) :
    Fw M (List.replicate (a + 1) true ++ false :: s) =
      Fw M (List.replicate a true ++ false :: s) + Fw M (List.replicate (a + 1) true ++ s) := by
  rw [Fw_trues, Fw_trues, Fw_trues]
  simp only [List.map_cons, Bool.not_false, List.cons_append]
  exact Ab_rec a _

theorem Fw_ones (M a : ℕ) : Fw M (List.replicate a true) = (a + 1 + M).choose (a + 1) := by
  have h := Fw_trues M a []
  simp only [List.append_nil, List.map_nil, List.nil_append, Tl] at h
  rw [h, ← Ab_block M (a + 1), List.replicate_succ', List.append_assoc]
  rfl

/-! ## The polynomial side -/

theorem length_fillRun : ∀ l : List Bool, (fillRun l).length = l.length
  | [] => rfl
  | true :: w => by simp [fillRun, length_fillRun w]
  | false :: w => by simp [fillRun]

theorem length_fill : ∀ l : List Bool, (fill l).length = l.length
  | [] => rfl
  | false :: w => by simp [fill, length_fill w]
  | true :: w => by simp [fill, length_fillRun w]

theorem count_fillRun : ∀ l : List Bool, (fillRun l).count true ≤ l.count true + 1
  | [] => by simp [fillRun]
  | true :: w => by simp [fillRun]; have := count_fillRun w; omega
  | false :: w => by simp [fillRun]

theorem count_fill : ∀ l : List Bool, (fill l).count true ≤ l.count true + 1
  | [] => by simp [fill]
  | false :: w => by simp [fill]; exact count_fill w
  | true :: w => by simp [fill]; have := count_fillRun w; omega

noncomputable def Rw (w : List Bool) : Polynomial ℕ := row w.length w

theorem Rw_nil : Rw [] = 1 + X := by simp [Rw, row]

theorem Rw_false (t : List Bool) : Rw (false :: t) = Rw t := by simp [Rw, row]

theorem Rw_true (t : List Bool) :
    Rw (true :: t) = C ((t.count true + 2) * ((t.takeWhile (fun b => !b)).length + 1)) * X * Rw t
      + Rw (fill t) := by
  show row (t.length + 1) (true :: t) = _
  rw [row, Rw, Rw, length_fill]

theorem cx_succ (c : ℕ) (p : Polynomial ℕ) (i : ℕ) : (C c * X * p).coeff (i + 1) = c * p.coeff i := by
  rw [mul_assoc, coeff_C_mul, coeff_X_mul]

theorem cx_zero (c : ℕ) (p : Polynomial ℕ) : (C c * X * p).coeff 0 = 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]

theorem Rw_deg : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
    ∀ i, w.count true + 1 < i → (Rw w).coeff i = 0 := by
  intro n
  induction n with
  | zero =>
    intro w hw i hi
    rw [List.length_eq_zero_iff] at hw
    subst hw
    rw [Rw_nil, coeff_add, coeff_one, coeff_X]
    simp at hi
    rw [if_neg (by omega), if_neg (by omega)]
    rfl
  | succ n ih =>
    intro w hw i hi
    match w, hw with
    | false :: t, hw =>
      rw [Rw_false]
      exact ih t (by simpa using hw) i (by simpa using hi)
    | true :: t, hw =>
      have ht : t.length = n := by simpa using hw
      have hc : (true :: t).count true = t.count true + 1 := by simp
      rw [hc] at hi
      rw [Rw_true, coeff_add]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [cx_succ, ih t ht i' (by omega), mul_zero, zero_add]
      exact ih (fill t) (by rw [length_fill, ht]) _ (by have := count_fill t; omega)

noncomputable def Ev (M : ℚ) (p : Polynomial ℕ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (N + 1), M ^ k * (p.coeff (N - k) : ℚ)

theorem Ev_add (M : ℚ) (p q : Polynomial ℕ) (N : ℕ) : Ev M (p + q) N = Ev M p N + Ev M q N := by
  simp [Ev, Finset.sum_add_distrib, mul_add]

theorem Ev_succ (M : ℚ) (p : Polynomial ℕ) (N : ℕ) :
    Ev M p (N + 1) = (p.coeff (N + 1) : ℚ) + M * Ev M p N := by
  rw [Ev, Ev, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_sub_add_right, pow_succ]
    ring

theorem Ev_cx (M : ℚ) (c : ℕ) (p : Polynomial ℕ) (N : ℕ) :
    Ev M (C c * X * p) (N + 1) = c * Ev M p N := by
  rw [Ev, Ev, Finset.sum_range_succ, Nat.sub_self, cx_zero, Nat.cast_zero, mul_zero, add_zero,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show N + 1 - k = (N - k) + 1 by omega, cx_succ]
  push_cast
  ring

/-! ## Decomposition of a list after its first letter -/

theorem decomp : ∀ t : List Bool,
    (∃ j a : ℕ, t = List.replicate j false ++ List.replicate a true) ∨
    (∃ j a : ℕ, ∃ s : List Bool,
      t = List.replicate j false ++ (List.replicate (a + 1) true ++ false :: s))
  | [] => Or.inl ⟨0, 0, rfl⟩
  | false :: t => by
    rcases decomp t with ⟨j, a, h⟩ | ⟨j, a, s, h⟩
    · exact Or.inl ⟨j + 1, a, by rw [h]; rfl⟩
    · exact Or.inr ⟨j + 1, a, s, by rw [h]; rfl⟩
  | true :: t => by
    rcases decomp t with ⟨j, a, h⟩ | ⟨j, a, s, h⟩
    · cases j with
      | zero => exact Or.inl ⟨0, a + 1, by rw [h]; rfl⟩
      | succ j =>
        exact Or.inr ⟨0, 0, List.replicate j false ++ List.replicate a true, by rw [h]; rfl⟩
    · cases j with
      | zero => exact Or.inr ⟨0, a + 1, s, by rw [h]; rfl⟩
      | succ j =>
        exact Or.inr ⟨0, 0, List.replicate j false ++ (List.replicate (a + 1) true ++ false :: s),
          by rw [h]; rfl⟩

theorem fillRun_ones (a : ℕ) : fillRun (List.replicate a true) = List.replicate a true := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ, fillRun, ih]

theorem fill_B (j a : ℕ) :
    fill (List.replicate j false ++ List.replicate a true) =
      List.replicate j false ++ List.replicate a true := by
  induction j with
  | zero =>
    cases a with
    | zero => rfl
    | succ a => simp [List.replicate_succ, fill, fillRun_ones]
  | succ j ih => simp [List.replicate_succ, fill, ih]

theorem fillRun_A (a : ℕ) (s : List Bool) :
    fillRun (List.replicate a true ++ false :: s) = List.replicate (a + 1) true ++ s := by
  induction a with
  | zero => simp [fillRun]
  | succ a ih => simp [List.replicate_succ, fillRun, ih]

theorem fill_A (j a : ℕ) (s : List Bool) :
    fill (List.replicate j false ++ (List.replicate (a + 1) true ++ false :: s)) =
      List.replicate j false ++ (List.replicate (a + 2) true ++ s) := by
  induction j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append, fill]
    rw [fillRun_A]
    rfl
  | succ j ih =>
    show fill (false :: (List.replicate j false ++ _)) = false :: (List.replicate j false ++ _)
    simp only [fill, ih]

theorem tw_len (j : ℕ) (x : List Bool) (hx : ∀ y x', x = y :: x' → y = true) :
    ((List.replicate j false ++ x).takeWhile (fun b => !b)).length = j := by
  induction j with
  | zero =>
    cases x with
    | nil => rfl
    | cons y x' =>
      have := hx y x' rfl
      subst this
      simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, List.takeWhile_cons]
    simp
    intro hl
    cases x with
    | nil => simp at hl
    | cons y x' => simpa using hx y x' rfl

/-! ## The main identity, multiplied out -/

theorem key (M : ℕ) : ∀ n : ℕ, ∀ w : List Bool, w.length = n →
    (Fw M w : ℚ) * ((w.count true + 1).factorial : ℚ) = Ev M (Rw w) (w.count true + 1) := by
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [List.length_eq_zero_iff] at hw
    subst hw
    have h1 : Fw M [] = (0 + 1 + M).choose (0 + 1) := Fw_ones M 0
    rw [h1, Rw_nil]
    simp [Ev, Finset.sum_range_succ, coeff_one, coeff_X]
  | succ n ih =>
    intro w hw
    match w, hw with
    | false :: t, hw =>
      have ht : t.length = n := by simpa using hw
      rw [Fw_false, Rw_false, show (false :: t).count true = t.count true by simp]
      exact ih t ht
    | true :: t, hw =>
      have ht : t.length = n := by simpa using hw
      have hc : (true :: t).count true = t.count true + 1 := by simp
      rw [hc, Rw_true, Ev_add, Ev_cx]
      rcases decomp t with ⟨j, a, rfl⟩ | ⟨j, a, s, rfl⟩
      · -- the first run of ones reaches the end: `fill` does nothing
        rw [fill_B, tw_len j _ (fun y x' h => List.eq_of_mem_replicate (h ▸ List.mem_cons_self))]
        have hcnt : (List.replicate j false ++ List.replicate a true).count true = a := by
          simp [List.count_replicate]
        have iht := ih _ ht
        rw [hcnt, Fw_zeros, Fw_ones] at iht
        rw [hcnt]
        rw [Ev_succ _ _ (a + 1), Rw_deg n _ ht (a + 2) (by rw [hcnt]; omega), Fw_zrun,
          show true :: List.replicate a true = List.replicate (a + 1) true from rfl, Fw_ones,
          Fw_ones, ← iht]
        have hb := Nat.add_one_mul_choose_eq (a + 1 + M) (a + 1)
        rw [show a + 1 + M + 1 = a + 1 + 1 + M by omega] at hb
        rw [Nat.factorial_succ (a + 1)]
        have hb' : ((a + 1 + 1 + M : ℕ) : ℚ) * ((a + 1 + M).choose (a + 1) : ℚ) =
            ((a + 1 + 1 + M).choose (a + 1 + 1) : ℚ) * ((a + 1 + 1 : ℕ) : ℚ) := by
          exact_mod_cast hb
        push_cast at hb' ⊢
        linear_combination (-((a + 1).factorial : ℚ)) * hb'
      · -- the general case: `fill` lengthens the first run of ones
        rw [tw_len j _ (fun y x' h => by
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
          exact h.1.symm)]
        have hft := fill_A j a s
        set t := List.replicate j false ++ (List.replicate (a + 1) true ++ false :: s) with htdef
        have hlf : (fill t).length = n := by rw [length_fill, ht]
        have hcf : (fill t).count true = t.count true + 1 := by
          rw [hft, htdef]
          simp [List.count_replicate]
          omega
        have ih1 := ih t ht
        have ih2 := ih (fill t) hlf
        rw [hcf] at ih2
        rw [← ih1, ← ih2, Fw_zrun, hft, Fw_zeros,
          show true :: (List.replicate (a + 1) true ++ false :: s) =
            List.replicate (a + 1 + 1) true ++ false :: s from rfl, Fw_run, htdef, Fw_zeros]
        rw [Nat.factorial_succ (t.count true + 1)]
        push_cast
        ring

theorem reindex (M : ℚ) (p : Polynomial ℕ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (N + 1), M ^ (k - 1) * (p.coeff (N + 1 - k) : ℚ) = Ev M p N := by
  rw [Ev]
  apply Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1)
  · intro k hk
    simp at hk ⊢
    omega
  · intro k hk
    simp at hk ⊢
    omega
  · intro k hk
    simp at hk ⊢
    omega
  · intro k _
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [show N + 1 - k = N - (k - 1) by omega]

end MO437509

namespace MO437509

open OMA.S_mo_437509

theorem final (m : ℕ) (w : List Bool) :
    let z := w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true
    let r := w.count true
    (aBits z.length z : ℚ) = (1 / (Nat.factorial (r + 1) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) * ((row w.length w).coeff (r + 2 - k) : ℚ)) := by
  intro z r
  have h1 : aBits z.length z = Fw (m + 1) w := by
    show Ab (w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true) =
      Ab (w.map (fun b => !b) ++ Tl (m + 1))
    rw [List.append_assoc]
    rfl
  have h2 := key (m + 1) w.length w rfl
  rw [h1]
  show (Fw (m + 1) w : ℚ) = 1 / ((w.count true + 1).factorial : ℚ) *
    ∑ k ∈ Finset.Icc 1 (w.count true + 1 + 1),
      ((m + 1 : ℕ) : ℚ) ^ (k - 1) * ((Rw w).coeff (w.count true + 1 + 1 - k) : ℚ)
  rw [reindex, ← h2]
  have : ((w.count true + 1).factorial : ℚ) ≠ 0 := by positivity
  field_simp

end MO437509

theorem OMA.solution : type_of% @OMA.S_mo_437509.main := by
  intro n m _
  exact MO437509.final m _
