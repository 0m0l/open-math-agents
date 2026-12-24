import OMAReductions.R_oeis_a353075_R1

-- Step oeis-a353075.R1.H1: hypothesis H1 of reduction oeis-a353075.R1
-- Credit: @58trgrgy2s-oss
-- Every m in 1..30 occurs among the first 96 terms: pin terms k to an explicit table; each next value is certified by a Bool minimality scan, or (for large values) by being the prime g itself.

namespace OMA.P_oeis_a353075_R1_H1

open OMA.S_oeis_a353075

/-- The quantity whose common factor is required in `next`. -/
def gq (l : List ℕ) : ℕ :=
  l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)

/-- Boolean admissibility test (same conjuncts as the set in `next`, reordered). -/
def goodB (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ 1 < Nat.gcd m (gq l) ∧ m ∉ l)

theorem good_iff (l : List ℕ) (m : ℕ) :
    goodB l m = true ↔ (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 0 0 * l.getD 1 0 +
      Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0))) := by
  unfold goodB gq
  rw [decide_eq_true_iff]
  tauto

theorem next_eq_small (l : List ℕ) (v : ℕ) (hv : goodB l v = true)
    (hlt : ∀ m < v, goodB l m = false) : next l = v := by
  unfold next
  have hv' := (good_iff l v).1 hv
  apply le_antisymm
  · exact Nat.sInf_le hv'
  · apply le_csInf ⟨v, hv'⟩
    intro m hm
    by_contra hc
    have h1 := hlt m (by omega)
    have h2 := (good_iff l m).2 hm
    rw [h1] at h2
    exact Bool.false_ne_true h2

theorem next_eq_prime (l : List ℕ) (v : ℕ) (hv : goodB l v = true) (hg : v = gq l)
    (hp : v.Prime) : next l = v := by
  apply next_eq_small l v hv
  intro m hm
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have h := (good_iff l m).1 hc
  obtain ⟨hm0, -, hgcd⟩ := h
  have hd : Nat.gcd m v ∣ v := Nat.gcd_dvd_right m v
  rw [hg] at hp hd
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · simp only [gq] at h1; omega
  · have : gq l ∣ m := h1 ▸ Nat.gcd_dvd_left m (gq l)
    have := Nat.le_of_dvd hm0 this
    omega

def T : List ℕ := [1, 2, 3, 7, 5, 37, 14, 541, 8101, 223, 23, 73, 13, 1009, 11, 12097, 46, 22, 4, 6, 8, 10, 12, 16, 18, 15, 9, 21, 24, 26, 20, 28, 30, 32, 34, 25, 859, 35, 17, 613, 69, 42841, 39, 1713601, 19, 92, 27, 2549, 38, 43, 33, 1429, 115, 44, 42, 36, 40, 48, 50, 52, 54, 45, 51, 57, 60, 49, 65, 55, 63, 138, 66, 56, 58, 62, 64, 68, 70, 72, 74, 41, 3067, 131, 404713, 75, 107, 77, 8269, 80, 59, 88, 161, 47, 7681, 78, 606721, 29, 76, 2251]

def PL : List ℕ := [541, 8101, 1009, 12097, 859, 613, 42841, 1713601, 2549, 1429, 3067, 404713,
  8269, 7681, 606721, 2251]

theorem PL_prime : ∀ p ∈ PL, p.Prime := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> norm_num

theorem T_len : T.length = 98 := by decide

def stepB (k : ℕ) : Bool :=
  let l := (T.take (k + 2)).reverse
  let v := T.getD (k + 2) 0
  goodB l v && (if 300 < v then (v == gq l && PL.contains v) else
    (List.range v).all fun m => !goodB l m)

theorem checkB_true : ((List.range 96).all stepB) = true := by decide +kernel

theorem step_next (k : ℕ) (hk : k < 96) :
    next ((T.take (k + 2)).reverse) = T.getD (k + 2) 0 := by
  have h := checkB_true
  simp only [List.all_eq_true, List.mem_range] at h
  have hs := h k hk
  simp only [stepB, Bool.and_eq_true] at hs
  obtain ⟨hv, hrest⟩ := hs
  split_ifs at hrest with hbig
  · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hrest
    exact next_eq_prime _ _ hv hrest.1 (PL_prime _ hrest.2)
  · apply next_eq_small _ _ hv
    intro m hm
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hrest
    exact hrest m hm

theorem take_succ' (n : ℕ) (hn : n < 98) : T.take (n + 1) = T.take n ++ [T.getD n 0] := by
  rw [List.take_add_one]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [T_len]; exact hn)]

theorem terms_eq (k : ℕ) (hk : k ≤ 96) : terms k = (T.take (k + 2)).reverse := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [terms, ih (by omega), step_next j (by omega)]
    rw [show j + 1 + 2 = (j + 2) + 1 from rfl, take_succ' (j + 2) (by omega)]
    simp

theorem a_eq (n : ℕ) (h1 : 1 ≤ n) (hn : n ≤ 96) : a n = T.getD (n - 1) 0 := by
  unfold a
  rw [if_neg (by omega), terms_eq n hn, List.reverse_reverse]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

theorem witness (m : ℕ) (h1 : 1 ≤ m) (h30 : m ≤ 30) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  have key : ∀ n, 1 ≤ n → n ≤ 96 → T.getD (n - 1) 0 = m → ∃ n : ℕ, 1 ≤ n ∧ a n = m :=
    fun n h1 h2 h3 => ⟨n, h1, (a_eq n h1 h2).trans h3⟩
  interval_cases m
  · exact key 1 (by norm_num) (by norm_num) (by decide)
  · exact key 2 (by norm_num) (by norm_num) (by decide)
  · exact key 3 (by norm_num) (by norm_num) (by decide)
  · exact key 19 (by norm_num) (by norm_num) (by decide)
  · exact key 5 (by norm_num) (by norm_num) (by decide)
  · exact key 20 (by norm_num) (by norm_num) (by decide)
  · exact key 4 (by norm_num) (by norm_num) (by decide)
  · exact key 21 (by norm_num) (by norm_num) (by decide)
  · exact key 27 (by norm_num) (by norm_num) (by decide)
  · exact key 22 (by norm_num) (by norm_num) (by decide)
  · exact key 15 (by norm_num) (by norm_num) (by decide)
  · exact key 23 (by norm_num) (by norm_num) (by decide)
  · exact key 13 (by norm_num) (by norm_num) (by decide)
  · exact key 7 (by norm_num) (by norm_num) (by decide)
  · exact key 26 (by norm_num) (by norm_num) (by decide)
  · exact key 24 (by norm_num) (by norm_num) (by decide)
  · exact key 39 (by norm_num) (by norm_num) (by decide)
  · exact key 25 (by norm_num) (by norm_num) (by decide)
  · exact key 45 (by norm_num) (by norm_num) (by decide)
  · exact key 31 (by norm_num) (by norm_num) (by decide)
  · exact key 28 (by norm_num) (by norm_num) (by decide)
  · exact key 18 (by norm_num) (by norm_num) (by decide)
  · exact key 11 (by norm_num) (by norm_num) (by decide)
  · exact key 29 (by norm_num) (by norm_num) (by decide)
  · exact key 36 (by norm_num) (by norm_num) (by decide)
  · exact key 30 (by norm_num) (by norm_num) (by decide)
  · exact key 47 (by norm_num) (by norm_num) (by decide)
  · exact key 32 (by norm_num) (by norm_num) (by decide)
  · exact key 96 (by norm_num) (by norm_num) (by decide)
  · exact key 33 (by norm_num) (by norm_num) (by decide)

end OMA.P_oeis_a353075_R1_H1

theorem OMA.solution : OMA.R_oeis_a353075_R1.H1 := by
  intro m h1 h30
  exact OMA.P_oeis_a353075_R1_H1.witness m h1 h30
