import OMAReductions.R_oeis_a033286_R1
import Mathlib

namespace PtestCore

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


end PtestCore

namespace OMAFaddatA033286

open PtestCore

def cnt : ℕ → ℕ
  | 0 => 0
  | n + 1 => cnt n + (if ptest n then 1 else 0)

theorem cnt_eq : ∀ n, cnt n = Nat.count Nat.Prime n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cnt, Nat.count_succ, ih]
    by_cases h : ptest n = true
    · rw [if_pos h, if_pos ((ptest_iff n).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((ptest_iff n).mpr h'))]

theorem pc_eq (p : ℕ) : Nat.primeCounting p = cnt (p + 1) := by
  rw [cnt_eq]; rfl

def good (n : ℕ) : List ℕ → Bool
  | [p, q, r, s] => ptest p && ptest q && ptest r && ptest s &&
      (n == cnt (p + 1) * p + cnt (q + 1) * q + cnt (r + 1) * r + cnt (s + 1) * s)
  | _ => false

theorem good_sound (n : ℕ) (w : List ℕ) (h : good n w = true) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      n = Nat.primeCounting p * p + Nat.primeCounting q * q +
        Nat.primeCounting r * r + Nat.primeCounting s * s := by
  match w, h with
  | [p, q, r, s], h =>
    simp only [good, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, he⟩ := h
    refine ⟨p, q, r, s, (ptest_iff p).mp hp, (ptest_iff q).mp hq, (ptest_iff r).mp hr,
      (ptest_iff s).mp hs, ?_⟩
    rw [pc_eq, pc_eq, pc_eq, pc_eq]
    exact he

set_option maxRecDepth 100000 in
def W : List (List ℕ) :=
  [[2,2,73,73], [2,41,59,73], [3,5,11,107], [5,37,47,83], [2,2,37,101], [2,2,29,103], [7,23,47,89], [2,37,61,73], [2,2,13,107], [2,3,29,103], [7,7,7,107], [2,7,11,107], [2,3,13,107], [2,5,73,73], [2,11,43,97], [3,7,11,107], [3,3,13,107], [2,5,37,101], [2,5,29,103], [11,31,67,71], [5,37,61,73], [2,5,13,107], [3,5,29,103], [23,37,41,83], [5,7,11,107], [3,5,13,107], [2,7,73,73], [5,11,43,97], [2,29,67,73], [11,41,43,83], [2,7,37,101], [2,7,29,103], [3,29,67,73], [7,37,61,73], [2,7,13,107], [2,17,53,89], [2,59,59,61], [2,13,43,97], [2,11,11,107], [2,17,23,103], [3,59,59,61], [3,13,43,97], [2,19,41,97], [3,17,23,103], [5,7,29,103], [2,37,41,89], [3,19,41,97], [5,7,13,107], [2,53,53,71], [2,2,17,107], [5,13,43,97], [2,19,31,101], [2,43,61,71], [2,3,17,107], [7,29,67,73], [2,23,29,101], [2,2,31,103], [2,11,37,101], [2,11,29,103], [3,23,29,101], [2,3,31,103], [2,11,13,107], [2,5,17,107], [2,29,47,89], [2,2,47,97], [3,11,13,107], [3,5,17,107], [3,29,47,89], [2,3,47,97], [2,5,31,103], [2,43,59,73], [5,11,29,103], [2,19,23,103], [2,2,59,89], [3,43,59,73], [2,7,17,107], [2,13,73,73], [2,3,59,89], [2,17,43,97], [2,31,67,73], [2,13,37,101], [2,13,29,103], [2,2,19,107], [3,31,67,73], [2,13,13,107], [3,13,29,103], [2,3,19,107], [7,11,13,107], [3,13,13,107], [5,13,73,73], [2,7,47,97], [2,19,61,83], [2,2,71,79], [2,2,41,101], [3,7,47,97], [2,5,19,107], [2,3,71,79], [2,2,2,109], [7,19,23,103], [2,7,59,89], [3,3,71,79], [2,2,3,109], [2,11,17,107], [3,7,59,89], [5,19,61,83], [2,3,3,109], [2,5,41,101], [7,13,29,103], [2,7,19,107], [2,11,31,103], [2,2,5,109], [2,19,43,97], [3,7,19,107], [2,31,71,71], [2,3,5,109], [3,19,43,97], [2,2,67,83], [2,11,47,97], [2,7,71,79], [2,7,41,101], [2,3,67,83], [2,17,37,101], [2,17,29,103], [2,2,7,109], [3,3,67,83], [2,13,17,107], [2,11,59,89], [2,3,7,109], [7,11,17,107], [2,5,67,83], [3,11,59,89], [2,59,61,61], [2,13,31,103], [2,37,53,83], [2,29,59,83], [2,11,19,107], [2,5,7,109], [2,2,23,107], [2,29,29,101], [3,11,19,107], [2,13,47,97], [2,3,23,107], [2,7,67,83], [7,11,47,97], [3,13,47,97], [2,11,71,79], [2,11,41,101], [5,29,59,83], [2,43,47,83], [2,7,7,109], [2,2,11,109], [2,53,61,67], [3,43,47,83], [3,7,7,109], [2,3,11,109], [2,19,29,103], [13,13,37,101], [7,59,61,61], [2,13,19,107], [2,2,37,103], [7,29,59,83], [2,53,53,73], [2,2,43,101], [2,3,37,103], [5,53,61,67], [2,43,61,73], [2,3,43,101], [3,3,37,103], [2,2,61,89], [2,11,67,83], [3,3,43,101], [5,13,19,107], [2,3,61,89], [2,2,13,109], [5,53,53,73], [2,5,43,101], [2,7,11,109], [2,3,13,109], [5,43,61,73], [3,5,43,101], [2,29,41,97], [2,5,61,89], [2,37,67,73], [2,47,67,67], [3,29,41,97], [2,7,37,103], [2,5,13,109], [3,47,67,67], [2,7,43,101], [2,29,31,101], [2,11,23,107], [7,43,61,73], [2,13,67,83], [3,29,31,101], [2,7,61,89], [5,37,67,73], [3,13,67,83], [13,17,37,101], [3,7,61,89], [2,7,13,109], [29,37,59,73], [5,7,43,101], [5,29,31,101], [2,11,11,109], [11,53,61,67], [2,2,73,79], [2,19,31,103], [2,2,53,97], [7,37,67,73], [2,3,73,79], [2,17,41,101], [2,3,53,97], [2,11,37,103], [2,13,23,107], [2,2,17,109], [2,11,43,101], [2,37,71,71], [2,37,47,89], [2,3,17,109], [3,11,43,101], [2,2,29,107], [2,11,61,89], [2,41,53,83], [2,19,59,89], [2,3,29,107], [3,11,61,89], [2,11,13,109], [2,5,17,109], [3,3,29,107], [2,29,61,83], [3,11,13,109]]

def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

set_option maxRecDepth 100000 in
theorem W_len : W.length = 231 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem W_ok : checkList 3070 W = true := by decide +kernel

end OMAFaddatA033286

open OMAFaddatA033286 in
theorem OMA.solution : OMA.R_oeis_a033286_R1.H1 := by
  intro n h1 h2
  obtain ⟨w, hw⟩ := checkList_sound W 3070 W_ok (n - 3070) (by rw [W_len]; omega)
  rw [show 3070 + (n - 3070) = n by omega] at hw
  exact good_sound n w hw
