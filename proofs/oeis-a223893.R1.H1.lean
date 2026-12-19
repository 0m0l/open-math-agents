import OMAReductions.R_oeis_a223893_R1
import Mathlib

namespace A223893W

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


def T : List (List ℕ) := [[7], [3, 5], [2, 7], [3, 7], [11], [5, 7], [13], [3, 11], [2, 13], [3, 13], [17], [5, 13], [19], [3, 17], [2, 19], [3, 19], [23], [5, 19], [2, 23], [3, 23], [3, 5, 19], [5, 23], [29], [7, 23], [31], [3, 29], [2, 31], [3, 31], [3, 13, 19], [5, 31], [37], [7, 31], [2, 37], [3, 37], [41], [5, 37], [43], [3, 41], [2, 43], [3, 43], [47], [5, 43], [2, 47], [3, 47], [3, 5, 43], [5, 47], [53], [7, 47], [2, 53], [3, 53], [3, 7, 47], [5, 53], [59], [7, 53], [61], [3, 59], [2, 61], [3, 61], [3, 19, 43], [5, 61], [67], [7, 61], [2, 67], [3, 67], [71], [5, 67], [73], [3, 71], [2, 73], [3, 73], [3, 7, 67], [5, 73], [79], [7, 73], [2, 79], [3, 79], [83], [5, 79], [2, 83], [3, 83], [3, 5, 79], [5, 83], [89], [7, 83], [2, 89], [3, 89], [3, 7, 83], [5, 89], [3, 13, 79], [7, 89], [97], [19, 79], [2, 97], [3, 97], [101], [5, 97], [103], [3, 101], [2, 103], [3, 103], [107], [5, 103], [109], [3, 107], [2, 109], [3, 109], [113], [5, 109], [2, 113], [3, 113], [3, 5, 109], [5, 113], [3, 7, 109], [7, 113], [3, 5, 113], [13, 109], [3, 7, 113], [11, 113], [3, 13, 109], [13, 113], [127], [19, 109], [2, 127], [3, 127], [131], [5, 127], [2, 131], [3, 131], [3, 5, 127], [5, 131], [137], [7, 131], [139], [3, 137], [2, 139], [3, 139], [3, 13, 127], [5, 139], [3, 5, 137], [7, 139], [3, 5, 139], [11, 137], [149], [11, 139], [151], [3, 149], [2, 151], [3, 151], [3, 13, 139], [5, 151], [157], [7, 151], [2, 157], [3, 157], [3, 7, 151], [5, 157], [163], [7, 157], [2, 163], [3, 163], [167], [5, 163], [2, 167], [3, 167], [3, 5, 163], [5, 167], [173], [7, 167], [2, 173], [3, 173], [3, 7, 167], [5, 173], [179], [7, 173], [181], [3, 179], [2, 181], [3, 181], [3, 19, 163], [5, 181], [3, 5, 179], [7, 181], [3, 5, 181], [11, 179], [191], [11, 181], [193], [3, 191], [2, 193], [3, 193], [197], [5, 193], [199], [3, 197]]

def ok (n : ℕ) (l : List ℕ) : Bool :=
  decide l.Nodup && l.all ptest && l.sum == n && decide (l.length ≤ 3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range' 7 194).all (fun n => ok n (T.getD (n - 7) [])) = true := by
  decide +kernel

lemma ok_spec (n : ℕ) (l : List ℕ) (h : ok n l = true) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hnd, hp⟩, hs⟩, hl⟩ := h
  refine ⟨l.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnd]; exact hl
  · intro p hpm
    exact (ptest_iff p).mp (hp p (List.mem_toFinset.mp hpm))
  · rw [List.sum_toFinset _ hnd, List.map_id']; exact hs

end A223893W

theorem OMA.solution : OMA.R_oeis_a223893_R1.H1 := by
  intro n hn h6
  apply A223893W.ok_spec n (A223893W.T.getD (n - 7) [])
  have := A223893W.all_ok
  rw [List.all_eq_true] at this
  exact this n (by rw [List.mem_range'_1]; omega)
