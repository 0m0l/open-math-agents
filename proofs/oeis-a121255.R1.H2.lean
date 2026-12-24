import OMAReductions.R_oeis_a121255_R1

open OMA.S_oeis_a121255

namespace A121255H3

lemma count_shift (L : List (Pair × ℕ)) (t : Pair) (c d : ℕ) :
    (L.map (fun v => (v.1, c + v.2))).count (t, d) =
      if c ≤ d then L.count (t, d - c) else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : c ≤ d
    · simp only [h, if_true, beq_iff_eq, Prod.mk.injEq]
      by_cases h1 : a1 = t <;> by_cases h2 : a2 = d - c <;> simp [h1, h2] <;> omega
    · simp only [h, if_false, beq_iff_eq, Prod.mk.injEq]
      simp; omega

lemma count_succ (n : ℕ) (s t : Pair) (d : ℕ) :
    (walks (n+1) s).count (t, d) =
      ((unitSteps s).map fun u =>
        if u.2 ≤ d then (walks n u.1).count (t, d - u.2) else 0).sum := by
  simp only [walks, List.count_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  simp [count_shift]

abbrev inB (s : Pair) : Prop := s = 0 ∨ s = 3 ∨ s = 12 ∨ s = 15

def coef (s t : Pair) (d : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match s.val, t.val, d with
  | 0, 0, 0 => (0, 0, 5, 0)
  | 0, 0, 6 => (-2, -4, 0, 8)
  | 0, 0, 10 => (-4, 12, 0, -4)
  | 0, 3, 5 => (5, 0, 0, 0)
  | 0, 3, 9 => (-5, 0, 5, 0)
  | 0, 12, 5 => (5, 0, 0, 0)
  | 0, 12, 9 => (-5, 0, 5, 0)
  | 0, 15, 0 => (5, 0, 0, 0)
  | 0, 15, 6 => (-4, 12, 0, -4)
  | 0, 15, 10 => (12, -16, -10, 12)
  | 3, 0, 1 => (5, 0, 0, 0)
  | 3, 0, 5 => (-5, 0, 5, 0)
  | 3, 0, 7 => (-4, 12, 0, -4)
  | 3, 0, 9 => (10, 0, -5, 0)
  | 3, 3, 6 => (-5, 0, 5, 0)
  | 3, 3, 10 => (20, 0, -10, 0)
  | 3, 12, 6 => (-5, 0, 5, 0)
  | 3, 12, 10 => (20, 0, -10, 0)
  | 3, 15, 1 => (-5, 0, 5, 0)
  | 3, 15, 5 => (10, 0, -5, 0)
  | 3, 15, 7 => (12, -16, -10, 12)
  | 3, 15, 9 => (-15, 0, 10, 0)
  | 12, 0, 1 => (5, 0, 0, 0)
  | 12, 0, 5 => (-5, 0, 5, 0)
  | 12, 0, 7 => (-4, 12, 0, -4)
  | 12, 0, 9 => (10, 0, -5, 0)
  | 12, 3, 6 => (-5, 0, 5, 0)
  | 12, 3, 10 => (20, 0, -10, 0)
  | 12, 12, 6 => (-5, 0, 5, 0)
  | 12, 12, 10 => (20, 0, -10, 0)
  | 12, 15, 1 => (-5, 0, 5, 0)
  | 12, 15, 5 => (10, 0, -5, 0)
  | 12, 15, 7 => (12, -16, -10, 12)
  | 12, 15, 9 => (-15, 0, 10, 0)
  | 15, 0, 0 => (5, 0, 0, 0)
  | 15, 0, 6 => (-4, 12, 0, -4)
  | 15, 0, 10 => (12, -16, -10, 12)
  | 15, 3, 5 => (-5, 0, 5, 0)
  | 15, 3, 9 => (10, 0, -5, 0)
  | 15, 12, 5 => (-5, 0, 5, 0)
  | 15, 12, 9 => (10, 0, -5, 0)
  | 15, 15, 0 => (-5, 0, 5, 0)
  | 15, 15, 6 => (12, -16, -10, 12)
  | 15, 15, 10 => (-36, 28, 20, -16)
  | _, _, _ => (0, 0, 0, 0)

def ev (c : ℤ × ℤ × ℤ × ℤ) (n x y : ℤ) : ℤ :=
  c.1 * x + c.2.1 * (n * x) + c.2.2.1 * y + c.2.2.2 * (n * y)

def tr (c : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (c.1 + c.2.1 + c.2.2.1 + c.2.2.2, c.2.1 + c.2.2.2,
    c.1 + c.2.1 + 2 * c.2.2.1 + 2 * c.2.2.2, c.2.1 + 2 * c.2.2.2)

lemma ev_tr (c : ℤ × ℤ × ℤ × ℤ) (n x y : ℤ) :
    ev c (n + 1) (x + y) (x + 2 * y) = ev (tr c) n x y := by
  obtain ⟨a, b, c, e⟩ := c
  simp only [ev, tr]; ring

lemma ev_zero (n x y : ℤ) : ev 0 n x y = 0 := by simp [ev]

lemma ev_sum (L : List (ℤ × ℤ × ℤ × ℤ)) (n x y : ℤ) :
    ev L.sum n x y = (L.map fun c => ev c n x y).sum := by
  induction L with
  | nil => simp [ev_zero]
  | cons a L ih =>
    simp only [List.sum_cons, List.map_cons, ← ih]
    obtain ⟨a1, a2, a3, a4⟩ := a
    simp only [ev, Prod.fst_add, Prod.snd_add]; ring

lemma closure : ∀ s : Pair, inB s → ∀ u ∈ unitSteps s, inB u.1 := by decide +kernel

lemma stepfact : ∀ s : Pair, inB s → ∀ t : Pair, inB t → ∀ d : Fin 11,
    ((unitSteps s).map fun u =>
      if u.2 ≤ d.val then coef u.1 t (d.val - u.2) else 0).sum = tr (coef s t d.val) := by
  decide +kernel

lemma base : ∀ s : Pair, inB s → ∀ t : Pair, inB t → ∀ d : Fin 11,
    5 * ((walks 2 s).count (t, d.val) : ℤ) =
      ev (coef s t d.val) ((2 : ℕ) : ℤ) (Nat.fib (2 * 2)) (Nat.fib (2 * 2 + 1)) := by
  decide +kernel


lemma cast_sum5 (L : List (Pair × ℕ)) (g : Pair × ℕ → ℕ) :
    5 * (((L.map g).sum : ℕ) : ℤ) = (L.map fun u => 5 * (g u : ℤ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rw [← ih]; ring

lemma main_ind (n : ℕ) (hn : 2 ≤ n) : ∀ s : Pair, inB s → ∀ t : Pair, inB t → ∀ d : Fin 11,
    5 * ((walks n s).count (t, d.val) : ℤ) =
      ev (coef s t d.val) n (Nat.fib (2 * n)) (Nat.fib (2 * n + 1)) := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    intro s hs t ht d
    rw [count_succ, cast_sum5]
    have hfib1 : (Nat.fib (2 * (n + 1)) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.fib_add_two]; push_cast; ring
    have hfib2 : (Nat.fib (2 * (n + 1) + 1) : ℤ) = Nat.fib (2 * n) + 2 * Nat.fib (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, Nat.fib_add_two, Nat.fib_add_two]
      push_cast; ring
    rw [hfib1, hfib2, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, ev_tr,
      ← stepfact s hs t ht d, ev_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    simp only [Function.comp]
    split_ifs with h
    · have hd : d.val - u.2 < 11 := by omega
      exact ih u.1 (closure s hs u hu) t ht ⟨d.val - u.2, hd⟩
    · simp [ev_zero]

abbrev inZ (s : Pair) : Prop := s = 5 ∨ s = 10

abbrev inL (s : Pair) : Prop := ¬ inB s ∧ ¬ inZ s

lemma closureZ : ∀ s : Pair, inZ s → ∀ u ∈ unitSteps s, inZ u.1 ∧ u.2 = 0 := by decide +kernel

lemma closureL : ∀ s : Pair, inL s → ∀ u ∈ unitSteps s, inL u.1 ∧ 3 ≤ u.2 := by decide +kernel

lemma walks_succ_mem (n : ℕ) (s : Pair) (v : Pair × ℕ) (hv : v ∈ walks (n + 1) s) :
    ∃ u ∈ unitSteps s, ∃ w ∈ walks n u.1, v = (w.1, u.2 + w.2) := by
  simp only [walks, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := hv
  exact ⟨u, hu, w, hw, rfl⟩

lemma weightZ (n : ℕ) : ∀ s : Pair, inZ s → ∀ v ∈ walks n s, v.2 = 0 := by
  induction n with
  | zero => intro s _ v hv; simp [walks] at hv; simp [hv]
  | succ n ih =>
    intro s hs v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := walks_succ_mem n s v hv
    have := closureZ s hs u hu
    simp [this.2, ih u.1 this.1 w hw]

lemma weightL (n : ℕ) : ∀ s : Pair, inL s → ∀ v ∈ walks n s, 3 * n ≤ v.2 := by
  induction n with
  | zero => intro s _ v _; simp
  | succ n ih =>
    intro s hs v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := walks_succ_mem n s v hv
    have := closureL s hs u hu
    have := ih u.1 this.1 w hw
    simp only; omega

lemma outside_zero (n : ℕ) (hn : 4 ≤ n) (s : Pair) (hs : ¬ inB s) :
    (walks n s).count (s, 10) = 0 := by
  rw [List.count_eq_zero]
  intro h
  by_cases hz : inZ s
  · have := weightZ n s hz _ h; simp at this
  · have := weightL n s ⟨hs, hz⟩ _ h; simp at this; omega

lemma small : ∀ n : Fin 4, circuits n.val 10 = formula 0 n.val := by decide +kernel

theorem H3 : (fun n => circuits n 10) = formula 0 := by
  funext n
  by_cases hn : n < 4
  · exact small ⟨n, hn⟩
  · have hn : 4 ≤ n := by omega
    have key : circuits n 10 = ∑ s ∈ ({0, 3, 12, 15} : Finset Pair),
        ((walks n s).count (s, 10) : ℤ) := by
      unfold circuits
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have : ¬ inB s := by simpa [inB] using hs
      simp [outside_zero n hn s this]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h5 : ∀ s : Pair, inB s → 5 * ((walks (m + 1) s).count (s, 10) : ℤ) =
        ev (coef s s 10) (m + 1 : ℕ) (Nat.fib (2 * (m + 1))) (Nat.fib (2 * (m + 1) + 1)) :=
      fun s hs => main_ind (m + 1) (by omega) s hs s hs ⟨10, by norm_num⟩
    have e0 := h5 0 (by decide)
    have e3 := h5 3 (by decide)
    have e12 := h5 12 (by decide)
    have e15 := h5 15 (by decide)
    rw [key]
    simp only [formula, stride]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have c0 : coef 0 0 10 = (-4, 12, 0, -4) := rfl
    have c3 : coef 3 3 10 = (20, 0, -10, 0) := rfl
    have c12 : coef 12 12 10 = (20, 0, -10, 0) := rfl
    have c15 : coef 15 15 10 = (-36, 28, 20, -16) := rfl
    rw [c0] at e0; rw [c3] at e3; rw [c12] at e12; rw [c15] at e15
    simp only [ev] at e0 e3 e12 e15
    have f1 : (Nat.fib (2 * (m + 1)) : ℤ) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.fib_add_two]; push_cast; ring
    have f2 : (Nat.fib (2 * (m + 1) + 1) : ℤ) = Nat.fib (2 * m) + 2 * Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, Nat.fib_add_two, Nat.fib_add_two]
      push_cast; ring
    rw [f1, f2] at e0 e3 e12 e15
    push_cast at e0 e3 e12 e15 ⊢
    rw [show 2 * m + 0 = 2 * m by ring]
    linarith

end A121255H3

namespace A121255H2
open A121255H3 PowerSeries

lemma fsucc (k : ℕ) : formula 0 (k + 1) = 4 * ((k + 1 : ℕ) : ℤ) * Nat.fib (2 * k) := by
  simp [formula, stride]

lemma diff_zero (n : ℕ) : difference (fun m => circuits m 10) n = 0 := by
  have hc : ∀ k, circuits k 10 = formula 0 k := fun k => congrFun H3 k
  simp only [difference, hc]
  cases n with
  | zero => decide +kernel
  | succ m =>
    rw [show m + 1 + 4 = (m + 4) + 1 by ring, show m + 1 + 3 = (m + 3) + 1 by ring,
      show m + 1 + 2 = (m + 2) + 1 by ring, fsucc, fsucc, fsucc, fsucc, fsucc]
    have h : ∀ k, (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      intro k; rw [Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (2 * m + 2) : ℤ) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := h _
    have h3 : (Nat.fib (2 * m + 3) : ℤ) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := h _
    have h4 : (Nat.fib (2 * m + 4) : ℤ) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := h _
    have h5 : (Nat.fib (2 * m + 5) : ℤ) = Nat.fib (2 * m + 3) + Nat.fib (2 * m + 4) := h _
    have h6 : (Nat.fib (2 * m + 6) : ℤ) = Nat.fib (2 * m + 4) + Nat.fib (2 * m + 5) := h _
    have h7 : (Nat.fib (2 * m + 7) : ℤ) = Nat.fib (2 * m + 5) + Nat.fib (2 * m + 6) := h _
    have h8 : (Nat.fib (2 * m + 8) : ℤ) = Nat.fib (2 * m + 6) + Nat.fib (2 * m + 7) := h _
    rw [show 2 * (m + 4) = 2 * m + 8 by ring, show 2 * (m + 3) = 2 * m + 6 by ring,
      show 2 * (m + 2) = 2 * m + 4 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
    rw [h8, h7, h6, h5, h4, h3, h2]
    push_cast
    ring

theorem H1 : ∀ n : ℕ, difference (fun m => circuits m 10) n = 0 := diff_zero

end A121255H2

namespace A121255H2
open A121255H3 PowerSeries

lemma coeff_series (n : ℕ) : coeff n (series 10) = circuits n 10 := by
  simp [series, coeff_mk]

theorem H2 : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X) := by
  have hP : series 10 * (1 - 3 * X + X ^ 2) ^ 2 =
      series 10 - C (6 : ℤ) * (series 10 * X ^ 1) + C (11 : ℤ) * (series 10 * X ^ 2)
        - C (6 : ℤ) * (series 10 * X ^ 3) + series 10 * X ^ 4 := by
    simp only [map_ofNat]; ring
  have hR : (4 * X ^ 2 * (2 - 3 * X) : S) = C (8 : ℤ) * X ^ 2 - C (12 : ℤ) * X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [hP, hR]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_series]
  have c0 : circuits 0 10 = 0 := by decide +kernel
  have c1 : circuits 1 10 = 0 := by decide +kernel
  have c2 : circuits 2 10 = 8 := by decide +kernel
  have c3 : circuits 3 10 = 36 := by decide +kernel
  rcases n with _ | _ | _ | _ | m
  · simp [c0]
  · simp [c0, c1]
  · simp [c0, c1, c2]
  · simp [c0, c1, c2, c3]
  · have h := diff_zero m
    simp only [difference] at h
    have e1 : m + 1 + 1 + 1 + 1 = m + 4 := by ring
    simp only [e1, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega,
      show 4 ≤ m + 4 by omega, if_true, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega, show m + 2 ≠ 0 by omega, show m + 1 ≠ 0 by omega, if_false]
    linarith

end A121255H2

theorem OMA.solution : OMA.R_oeis_a121255_R1.H2 := A121255H2.H2
