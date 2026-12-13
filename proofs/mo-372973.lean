import OMAStatements.S_mo_372973

-- Upper bounds: for every word an explicit `(n, k)` from a table, checked by `decide`.
-- Lower bounds: for the extremal word, two consecutive `1`s force `(k+a)(k+a+1) ∣ n`, which
-- handles large `k`; for small `k` the lcm of the `1` positions divides `n`, and `decide`
-- checks that this lcm is either divisible by a `0` position or at least the bound.

namespace OMA.P_mo_372973

/-- Binary code of a word, least significant letter first. -/
def code : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * code l

/-- `p = (n, k)` witnesses that the word `l` occurs in `d_n`, with `1 ≤ n ≤ M`. -/
def good (M : ℕ) (l : List Bool) (p : ℕ × ℕ) : Bool :=
  decide (1 ≤ p.1) && decide (p.1 ≤ M) && decide (1 ≤ p.2) &&
    (List.range l.length).all fun i => decide (p.2 + i ∣ p.1) == l.getD i false

/-- Witnesses `(n, k)` for the words of length 1, indexed by `code`. -/
def T1 : List (ℕ × ℕ) :=
    [(1, 2), (1, 1)]

/-- Witnesses `(n, k)` for the words of length 2, indexed by `code`. -/
def T2 : List (ℕ × ℕ) :=
    [(1, 2), (1, 1), (3, 2), (2, 1)]

/-- Witnesses `(n, k)` for the words of length 3, indexed by `code`. -/
def T3 : List (ℕ × ℕ) :=
    [(1, 2), (1, 1), (3, 2), (2, 1), (5, 3), (3, 1), (20, 3), (6, 1)]

/-- Witnesses `(n, k)` for the words of length 4, indexed by `code`. -/
def T4 : List (ℕ × ℕ) :=
    [(1, 2), (1, 1), (3, 2), (2, 1), (5, 3), (3, 1), (20, 3), (6, 1), (5, 2), (6, 3), (15, 2),
     (4, 1), (42, 4), (20, 2), (168, 5), (12, 1)]

/-- Witnesses `(n, k)` for the words of length 5, indexed by `code`. -/
def T5 : List (ℕ × ℕ) :=
    [(1, 2), (1, 1), (3, 2), (2, 1), (5, 3), (3, 1), (20, 3), (6, 1), (5, 2), (6, 3), (15, 2),
     (4, 1), (42, 4), (20, 2), (168, 5), (12, 1), (7, 3), (5, 1), (18, 5), (6, 2), (35, 3),
     (15, 1), (126, 5), (12, 2), (110, 7), (42, 3), (72, 5), (20, 1), (660, 8), (168, 4),
     (504, 5), (60, 1)]

/-- Witnesses `(n, k)` for the words of length 6, indexed by `code`. -/
def T6 : List (ℕ × ℕ) :=
    [(1, 2), (1, 1), (3, 2), (2, 1), (5, 3), (3, 1), (20, 3), (60, 4), (5, 2), (6, 3), (15, 2),
     (4, 1), (42, 4), (20, 2), (168, 5), (60, 3), (7, 3), (5, 1), (18, 5), (6, 2), (35, 3),
     (15, 1), (126, 5), (12, 2), (110, 7), (42, 3), (72, 5), (20, 1), (660, 8), (168, 4),
     (504, 5), (60, 2), (7, 2), (10, 5), (8, 3), (30, 5), (18, 4), (28, 2), (40, 3), (6, 1),
     (35, 2), (40, 5), (105, 2), (24, 3), (126, 4), (140, 2), (360, 7), (12, 1), (110, 6),
     (210, 10), (56, 3), (42, 2), (396, 7), (72, 4), (280, 3), (30, 1), (660, 7), (990, 6),
     (1320, 7), (168, 3), (1980, 7), (504, 4), (3960, 7), (60, 1)]

theorem of_good {m M : ℕ} (w : Fin m → Bool) (p : ℕ × ℕ) (h : good M (List.ofFn w) p = true) :
    ∃ n, 1 ≤ n ∧ n ≤ M ∧ ∃ k, 1 ≤ k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w i = true) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.length_ofFn, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨p.1, h1, h2, p.2, h3, fun i => ?_⟩
  have := h4 i i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at this
  simp only [i.isLt, dite_true, Option.getD_some, Fin.eta] at this
  rw [← this, decide_eq_true_iff]

theorem key {m M : ℕ}
    (hup : ∀ w : Fin m → Bool,
      ∃ n, 1 ≤ n ∧ n ≤ M ∧ ∃ k, 1 ≤ k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w i = true))
    (w0 : Fin m → Bool)
    (hlow : ∀ n, 1 ≤ n → (∃ k, 1 ≤ k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w0 i = true)) → M ≤ n) :
    (Finset.univ.sup fun w : Fin m → Bool =>
      sInf {n : ℕ | 1 ≤ n ∧ ∃ k, 1 ≤ k ∧ ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w i = true)}) = M := by
  apply le_antisymm
  · apply Finset.sup_le
    intro w _
    obtain ⟨n, h1, h2, h3⟩ := hup w
    exact (Nat.sInf_le (show n ∈ {n : ℕ | 1 ≤ n ∧ ∃ k, 1 ≤ k ∧
      ∀ i : Fin m, (k + (i : ℕ) ∣ n ↔ w i = true)} from ⟨h1, h3⟩)).trans h2
  · apply Finset.le_sup_of_le (Finset.mem_univ w0)
    obtain ⟨n, h1, _, h3⟩ := hup w0
    exact le_csInf ⟨n, h1, h3⟩ (fun n hn => hlow n hn.1 hn.2)

theorem cop (a : ℕ) : Nat.Coprime a (a + 1) :=
  Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)

theorem up1 : ∀ w : Fin 1 → Bool, good 1 (List.ofFn w) (T1.getD (code (List.ofFn w)) (0, 0)) =
    true := by decide +kernel
theorem up2 : ∀ w : Fin 2 → Bool, good 3 (List.ofFn w) (T2.getD (code (List.ofFn w)) (0, 0)) =
    true := by decide +kernel
theorem up3 : ∀ w : Fin 3 → Bool, good 20 (List.ofFn w) (T3.getD (code (List.ofFn w)) (0, 0)) =
    true := by decide +kernel
theorem up4 : ∀ w : Fin 4 → Bool, good 168 (List.ofFn w) (T4.getD (code (List.ofFn w)) (0, 0)) =
    true := by decide +kernel
theorem up5 : ∀ w : Fin 5 → Bool, good 660 (List.ofFn w) (T5.getD (code (List.ofFn w)) (0, 0)) =
    true := by decide +kernel
theorem up6 : ∀ w : Fin 6 → Bool,
    good 3960 (List.ofFn w) (T6.getD (code (List.ofFn w)) (0, 0)) = true := by decide +kernel

theorem low1 (n : ℕ) (hn : 1 ≤ n)
    (_ : ∃ k, 1 ≤ k ∧ ∀ i : Fin 1, (k + (i : ℕ) ∣ n ↔ ![false] i = true)) : 1 ≤ n := hn

theorem low2 (n : ℕ) (hn : 1 ≤ n)
    (h : ∃ k, 1 ≤ k ∧ ∀ i : Fin 2, (k + (i : ℕ) ∣ n ↔ ![false, true] i = true)) : 3 ≤ n := by
  obtain ⟨k, hk, h⟩ := h
  have h0 := h 0
  have h1 := h 1
  simp at h0 h1
  have := Nat.le_of_dvd hn h1
  by_contra hc
  obtain ⟨rfl, rfl⟩ : k = 1 ∧ n = 2 := by omega
  simp at h0

theorem low3 (n : ℕ) (hn : 1 ≤ n)
    (h : ∃ k, 1 ≤ k ∧ ∀ i : Fin 3, (k + (i : ℕ) ∣ n ↔ ![false, true, true] i = true)) :
    20 ≤ n := by
  obtain ⟨k, hk, h⟩ := h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  have hL : Nat.lcm (k + 1) (k + 2) ∣ n := Nat.lcm_dvd h1 h2
  have hc : (k + 1) * (k + 2) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop _) h1 h2
  by_cases hK : 3 ≤ k
  · have := Nat.le_of_dvd hn hc
    nlinarith
  · have hd : ∀ k < 3, 1 ≤ k → k ∣ Nat.lcm (k + 1) (k + 2) ∨ 20 ≤ Nat.lcm (k + 1) (k + 2) := by
      decide
    rcases hd k (by omega) hk with h' | h'
    · exact absurd (h'.trans hL) h0
    · exact h'.trans (Nat.le_of_dvd hn hL)

theorem low4 (n : ℕ) (hn : 1 ≤ n)
    (h : ∃ k, 1 ≤ k ∧ ∀ i : Fin 4, (k + (i : ℕ) ∣ n ↔ ![false, true, true, true] i = true)) :
    168 ≤ n := by
  obtain ⟨k, hk, h⟩ := h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp at h0 h1 h2 h3
  have hL : Nat.lcm (k + 1) (Nat.lcm (k + 2) (k + 3)) ∣ n :=
    Nat.lcm_dvd h1 (Nat.lcm_dvd h2 h3)
  have hc : (k + 1) * (k + 2) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop _) h1 h2
  by_cases hK : 12 ≤ k
  · have := Nat.le_of_dvd hn hc
    nlinarith
  · have hd : ∀ k < 12, 1 ≤ k → k ∣ Nat.lcm (k + 1) (Nat.lcm (k + 2) (k + 3)) ∨
        168 ≤ Nat.lcm (k + 1) (Nat.lcm (k + 2) (k + 3)) := by
      decide
    rcases hd k (by omega) hk with h' | h'
    · exact absurd (h'.trans hL) h0
    · exact h'.trans (Nat.le_of_dvd hn hL)

theorem low5 (n : ℕ) (hn : 1 ≤ n)
    (h : ∃ k, 1 ≤ k ∧
      ∀ i : Fin 5, (k + (i : ℕ) ∣ n ↔ ![false, false, true, true, true] i = true)) :
    660 ≤ n := by
  obtain ⟨k, hk, h⟩ := h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp at h0 h1 h2 h3 h4
  have hL : Nat.lcm (k + 2) (Nat.lcm (k + 3) (k + 4)) ∣ n :=
    Nat.lcm_dvd h2 (Nat.lcm_dvd h3 h4)
  have hc : (k + 2) * (k + 2 + 1) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop _) h2 h3
  by_cases hK : 24 ≤ k
  · have := Nat.le_of_dvd hn hc
    nlinarith
  · have hd : ∀ k < 24, 1 ≤ k → k ∣ Nat.lcm (k + 2) (Nat.lcm (k + 3) (k + 4)) ∨
        k + 1 ∣ Nat.lcm (k + 2) (Nat.lcm (k + 3) (k + 4)) ∨
        660 ≤ Nat.lcm (k + 2) (Nat.lcm (k + 3) (k + 4)) := by
      decide
    rcases hd k (by omega) hk with h' | h' | h'
    · exact absurd (h'.trans hL) h0
    · exact absurd (h'.trans hL) h1
    · exact h'.trans (Nat.le_of_dvd hn hL)

theorem low6 (n : ℕ) (hn : 1 ≤ n)
    (h : ∃ k, 1 ≤ k ∧
      ∀ i : Fin 6, (k + (i : ℕ) ∣ n ↔ ![false, true, true, true, true, true] i = true)) :
    3960 ≤ n := by
  obtain ⟨k, hk, h⟩ := h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp at h0 h1 h2 h3 h4 h5
  have hL : Nat.lcm (k + 1) (Nat.lcm (k + 2) (Nat.lcm (k + 3) (Nat.lcm (k + 4) (k + 5)))) ∣ n :=
    Nat.lcm_dvd h1 (Nat.lcm_dvd h2 (Nat.lcm_dvd h3 (Nat.lcm_dvd h4 h5)))
  have hc : (k + 1) * (k + 2) ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (cop _) h1 h2
  by_cases hK : 62 ≤ k
  · have := Nat.le_of_dvd hn hc
    nlinarith
  · have hd : ∀ k < 62, 1 ≤ k →
        k ∣ Nat.lcm (k + 1) (Nat.lcm (k + 2) (Nat.lcm (k + 3) (Nat.lcm (k + 4) (k + 5)))) ∨
        3960 ≤ Nat.lcm (k + 1) (Nat.lcm (k + 2) (Nat.lcm (k + 3) (Nat.lcm (k + 4) (k + 5)))) := by
      decide +kernel
    rcases hd k (by omega) hk with h' | h'
    · exact absurd (h'.trans hL) h0
    · exact h'.trans (Nat.le_of_dvd hn hL)

end OMA.P_mo_372973

open OMA.P_mo_372973 in
theorem OMA.solution : type_of% @OMA.S_mo_372973.main :=
  ⟨key (fun w => of_good w _ (up1 w)) _ low1, key (fun w => of_good w _ (up2 w)) _ low2,
    key (fun w => of_good w _ (up3 w)) _ low3, key (fun w => of_good w _ (up4 w)) _ low4,
    key (fun w => of_good w _ (up5 w)) _ low5, key (fun w => of_good w _ (up6 w)) _ low6⟩
