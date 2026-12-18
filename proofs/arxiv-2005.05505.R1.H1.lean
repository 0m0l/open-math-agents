import OMAReductions.R_arxiv_2005_05505_R1

namespace ThueMorseSquareFree

/-- The Thue–Morse binary sequence `t(2n) = t(n)`, `t(2n + 1) = !t(n)`. -/
def tm : ℕ → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !(tm ((n + 1) / 2))

lemma tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, tm]
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    rw [if_pos hmod, hdiv]

lemma tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !(tm n) := by
  rw [tm]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [if_neg hmod, hdiv]

/-- No three consecutive entries of Thue–Morse are equal. -/
lemma tm_no_triple (a : ℕ) : ¬ (tm a = tm (a + 1) ∧ tm (a + 1) = tm (a + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · rw [tm_two_mul, tm_two_mul_add_one] at h1
    cases h : tm m <;> simp [h] at h1
  · have ha1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have ha2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    rw [ha1, ha2, tm_two_mul, tm_two_mul_add_one] at h2
    cases h : tm (m + 1) <;> simp [h] at h2

/-- Helper for odd `k ≥ 5`: an even start `2s` matching odd `2t + 1` on two consecutive
positions forces `tm t = tm (t + 1)`. -/
lemma tm_eq_succ_of_shift {s t : ℕ}
    (h0 : tm (2 * s) = tm (2 * t + 1))
    (h1 : tm (2 * s + 1) = tm (2 * t + 2)) :
    tm t = tm (t + 1) := by
  have h2 : 2 * t + 2 = 2 * (t + 1) := by omega
  rw [tm_two_mul, tm_two_mul_add_one] at h0
  rw [h2, tm_two_mul_add_one, tm_two_mul] at h1
  cases ht : tm t <;> cases hs : tm s <;> simp_all

/-- The Thue–Morse sequence is overlap-free. -/
theorem tm_overlap_free :
    ∀ (k : ℕ), 1 ≤ k → ∀ (i : ℕ), ¬ (∀ j ≤ k, tm (i + j) = tm (i + k + j)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk i hov
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · -- Even period `k = 2 * m`
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
      · apply ih m hmlt hm1 r
        intro s hs
        have h := hov (2 * s) (by omega)
        have h1 : 2 * r + 2 * s = 2 * (r + s) := by omega
        have h2 : 2 * r + 2 * m + 2 * s = 2 * (r + m + s) := by omega
        rw [h1, h2, tm_two_mul, tm_two_mul] at h
        exact h
      · apply ih m hmlt hm1 r
        intro s hs
        have h := hov (2 * s) (by omega)
        have h1 : 2 * r + 1 + 2 * s = 2 * (r + s) + 1 := by omega
        have h2 : 2 * r + 1 + 2 * m + 2 * s = 2 * (r + m + s) + 1 := by omega
        rw [h1, h2, tm_two_mul_add_one, tm_two_mul_add_one] at h
        exact Bool.not_inj h
    · -- Odd period `k = 2 * m + 1`
      by_cases hm0 : m = 0
      · subst hm0
        have h0 := hov 0 (by omega)
        have h1 := hov 1 (by omega)
        exact tm_no_triple i ⟨by simpa using h0, by simpa [Nat.add_assoc] using h1⟩
      · by_cases hm1 : m = 1
        · -- `k = 3`
          subst hm1
          have h0 := hov 0 (by omega)
          have h1 := hov 1 (by omega)
          have h2 := hov 2 (by omega)
          have h3 := hov 3 (by omega)
          rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
          · -- `i = 2 * r`
            have e0 : tm (2 * r) = tm (2 * (r + 1) + 1) := by simpa [show 2 * r + 3 = 2 * (r + 1) + 1 by omega] using h0
            have e1 : tm (2 * r + 1) = tm (2 * (r + 2)) := by simpa [show 2 * r + 3 + 1 = 2 * (r + 2) by omega] using h1
            have e2 : tm (2 * (r + 1)) = tm (2 * (r + 2) + 1) := by
              simpa [show 2 * r + 2 = 2 * (r + 1) by omega, show 2 * r + 3 + 2 = 2 * (r + 2) + 1 by omega] using h2
            rw [tm_two_mul, tm_two_mul_add_one] at e0 e2
            rw [tm_two_mul_add_one, tm_two_mul] at e1
            cases hr : tm r <;> cases hr1 : tm (r + 1) <;> cases hr2 : tm (r + 2) <;>
              simp [hr, hr1, hr2] at e0 e1 e2
          · -- `i = 2 * r + 1`
            have e0 : tm (2 * r + 1) = tm (2 * (r + 2)) := by
              simpa [show 2 * r + 1 + 3 = 2 * (r + 2) by omega] using h0
            have e1 : tm (2 * (r + 1)) = tm (2 * (r + 2) + 1) := by
              simpa [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, show 2 * r + 1 + 3 + 1 = 2 * (r + 2) + 1 by omega] using h1
            have e2 : tm (2 * (r + 1) + 1) = tm (2 * (r + 3)) := by
              simpa [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega, show 2 * r + 1 + 3 + 2 = 2 * (r + 3) by omega] using h2
            have e3 : tm (2 * (r + 2)) = tm (2 * (r + 3) + 1) := by
              rw [show 2 * (r + 2) = 2 * r + 1 + 3 by omega,
                  show 2 * (r + 3) + 1 = 2 * r + 1 + 3 + 3 by omega]
              exact h3
            rw [tm_two_mul_add_one, tm_two_mul] at e0 e2
            rw [tm_two_mul, tm_two_mul_add_one] at e1 e3
            cases hr : tm r <;> cases hr1 : tm (r + 1) <;> cases hr2 : tm (r + 2) <;> cases hr3 : tm (r + 3) <;>
              simp [hr, hr1, hr2, hr3] at e0 e1 e2 e3
        · -- `m ≥ 2`, so `k = 2 * m + 1 ≥ 5`
          have hm2 : 2 ≤ m := by omega
          rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
          · -- `i = 2 * r`, take `j = 0, 1, 2, 3`
            have ha := tm_eq_succ_of_shift (s := r) (t := r + m)
              (by simpa [show 2 * r + (2 * m + 1) = 2 * (r + m) + 1 by omega] using hov 0 (by omega))
              (by simpa [show 2 * r + (2 * m + 1) + 1 = 2 * (r + m) + 2 by omega] using hov 1 (by omega))
            have hb := tm_eq_succ_of_shift (s := r + 1) (t := r + m + 1)
              (by simpa [show 2 * r + 2 = 2 * (r + 1) by omega,
                show 2 * r + (2 * m + 1) + 2 = 2 * (r + m + 1) + 1 by omega] using hov 2 (by omega))
              (by simpa [show 2 * r + 3 = 2 * (r + 1) + 1 by omega,
                show 2 * r + (2 * m + 1) + 3 = 2 * (r + m + 1) + 2 by omega] using hov 3 (by omega))
            exact tm_no_triple (r + m) ⟨ha, hb⟩
          · -- `i = 2 * r + 1`, take `j = 1, 2, 3, 4`
            have ha := tm_eq_succ_of_shift (s := r + 1) (t := r + m + 1)
              (by simpa [show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
                show 2 * r + 1 + (2 * m + 1) + 1 = 2 * (r + m + 1) + 1 by omega] using hov 1 (by omega))
              (by simpa [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
                show 2 * r + 1 + (2 * m + 1) + 2 = 2 * (r + m + 1) + 2 by omega] using hov 2 (by omega))
            have hb := tm_eq_succ_of_shift (s := r + 2) (t := r + m + 2)
              (by simpa [show 2 * r + 1 + 3 = 2 * (r + 2) by omega,
                show 2 * r + 1 + (2 * m + 1) + 3 = 2 * (r + m + 2) + 1 by omega] using hov 3 (by omega))
              (by simpa [show 2 * r + 1 + 4 = 2 * (r + 2) + 1 by omega,
                show 2 * r + 1 + (2 * m + 1) + 4 = 2 * (r + m + 2) + 2 by omega] using hov 4 (by omega))
            exact tm_no_triple (r + m + 1) ⟨ha, hb⟩

/-- 4-letter sliding-window encoding of Thue–Morse: `w(n) = (tm n, tm (n + 1))`. -/
def w4 (n : ℕ) : Fin 4 :=
  ⟨(if tm n then 2 else 0) + (if tm (n + 1) then 1 else 0), by split_ifs <;> omega⟩

lemma w4_eq_iff {a b : ℕ} : w4 a = w4 b ↔ tm a = tm b ∧ tm (a + 1) = tm (b + 1) := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [w4] at hv
    cases ha0 : tm a <;> cases ha1 : tm (a + 1) <;> cases hb0 : tm b <;> cases hb1 : tm (b + 1) <;>
      simp [ha0, ha1, hb0, hb1] at hv ⊢
  · rintro ⟨h0, h1⟩
    apply Fin.ext
    simp [w4, h0, h1]

/-- The 4-letter word `w4` is square-free. -/
theorem w4_square_free {i k : ℕ} (hk : 1 ≤ k) :
    ¬ (∀ j < k, w4 (i + j) = w4 (i + k + j)) := by
  intro hsq
  apply tm_overlap_free k hk i
  intro j hj
  by_cases hlt : j < k
  · exact (w4_eq_iff.mp (hsq j hlt)).1
  · have hjeq : j = k := by omega
    rw [hjeq]
    have hlast := (w4_eq_iff.mp (hsq (k - 1) (by omega))).2
    have h1 : i + (k - 1) + 1 = i + k := by omega
    have h2 : i + k + (k - 1) + 1 = i + k + k := by omega
    rw [h1, h2] at hlast
    exact hlast

end ThueMorseSquareFree

theorem OMA.solution : OMA.R_arxiv_2005_05505_R1.H1 := by
  intro p hsq
  rcases hsq with ⟨a, b, c, hb_ne, rfl⟩
  refine ⟨ThueMorseSquareFree.w4, ?_⟩
  rintro ⟨h, hne, i, hocc⟩
  let A := a.flatMap h
  let B := b.flatMap h
  let C := c.flatMap h
  have hB_pos : 1 ≤ B.length := by
    cases b with
    | nil => exact (hb_ne rfl).elim
    | cons x bs =>
      have hx_mem : x ∈ a ++ (x :: bs) ++ (x :: bs) ++ c := by simp
      have hx_ne : h x ≠ [] := hne x hx_mem
      have hlen : 0 < (h x).length := List.length_pos_of_ne_nil hx_ne
      simp only [B, List.flatMap_cons, List.length_append]
      omega
  have hflat : (a ++ b ++ b ++ c).flatMap h = A ++ B ++ B ++ C := by
    simp [A, B, C, List.flatMap_append]
  apply ThueMorseSquareFree.w4_square_free (i := i + A.length) (k := B.length) hB_pos
  intro j hj
  have hlen_eq : ((a ++ b ++ b ++ c).flatMap h).length = A.length + B.length + B.length + C.length := by
    rw [hflat]
    simp [Nat.add_assoc]
  have hidx1 : A.length + j < ((a ++ b ++ b ++ c).flatMap h).length := by omega
  have hidx2 : A.length + B.length + j < ((a ++ b ++ b ++ c).flatMap h).length := by omega
  have hget1 : ThueMorseSquareFree.w4 (i + (A.length + j)) =
      ((a ++ b ++ b ++ c).flatMap h)[A.length + j] := by
    have := congrArg (fun l : List (Fin 4) => l[A.length + j]?) hocc
    simp only [List.getElem?_ofFn, hidx1, ↓reduceDIte, List.getElem?_eq_getElem] at this
    exact Option.some.inj this
  have hget2 : ThueMorseSquareFree.w4 (i + (A.length + B.length + j)) =
      ((a ++ b ++ b ++ c).flatMap h)[A.length + B.length + j] := by
    have := congrArg (fun l : List (Fin 4) => l[A.length + B.length + j]?) hocc
    simp only [List.getElem?_ofFn, hidx2, ↓reduceDIte, List.getElem?_eq_getElem] at this
    exact Option.some.inj this
  have hB1 : ((a ++ b ++ b ++ c).flatMap h)[A.length + j] = B[j] := by
    have : ((a ++ b ++ b ++ c).flatMap h)[A.length + j]? = some B[j] := by
      rw [hflat, List.append_assoc, List.append_assoc]
      rw [List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    rw [List.getElem?_eq_getElem hidx1] at this
    exact Option.some.inj this
  have hB2 : ((a ++ b ++ b ++ c).flatMap h)[A.length + B.length + j] = B[j] := by
    have : ((a ++ b ++ b ++ c).flatMap h)[A.length + B.length + j]? = some B[j] := by
      rw [hflat, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      have hsub : A.length + B.length + j - (A ++ B).length = j := by simp
      rw [hsub, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    rw [List.getElem?_eq_getElem hidx2] at this
    exact Option.some.inj this
  calc ThueMorseSquareFree.w4 (i + A.length + j)
      = ThueMorseSquareFree.w4 (i + (A.length + j)) := by ring_nf
    _ = ((a ++ b ++ b ++ c).flatMap h)[A.length + j] := hget1
    _ = B[j] := hB1
    _ = ((a ++ b ++ b ++ c).flatMap h)[A.length + B.length + j] := hB2.symm
    _ = ThueMorseSquareFree.w4 (i + (A.length + B.length + j)) := hget2.symm
    _ = ThueMorseSquareFree.w4 (i + A.length + B.length + j) := by ring_nf
