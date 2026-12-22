import OMAReductions.R_oeis_a218867_R1
import Mathlib

/-! Finite half: for each `50000 < n ≤ 50150` a counted pair `(p, q)` is listed; primality of
`p, q, p - 4, q + 4` and the linear relation are checked by `decide +kernel` with a trial-division
test proved equal to `Nat.Prime`. -/

namespace A218867R1H1

open OMA.S_oeis_a218867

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


def T : List (ℕ × ℕ) := [(48413, 397), (50231, 229), (48341, 277), (49811, 193), (49811, 97), (46727, 1093), (48491, 379), (50051, 43), (49787, 37), (49943, 67), (49037, 487), (49811, 67), (49121, 223), (50051, 37), (49433, 97), (49787, 229), (49943, 37), (47297, 907), (49943, 19), (50123, 103), (49943, 13), (49943, 79), (48677, 673), (49787, 79), (48197, 457), (50123, 97), (43973, 1009), (49121, 907), (49943, 43), (46751, 1093), (44843, 1297), (50051, 19), (49811, 37), (49811, 223), (49481, 277), (49367, 223), (49121, 229), (50051, 13), (48197, 307), (49943, 97), (49787, 127), (49463, 193), (48527, 379), (50051, 7), (49787, 43), (49943, 103), (49433, 307), (49811, 79), (48821, 307), (50363, 313), (49433, 103), (49943, 109), (49667, 193), (49943, 37), (49787, 67), (50123, 67), (49943, 19), (50051, 7), (49433, 313), (50051, 3), (44273, 1447), (50291, 229), (49481, 97), (50051, 13), (50051, 7), (48677, 463), (37991, 3019), (50231, 163), (50051, 3), (50051, 19), (48593, 739), (50051, 7), (48821, 313), (50387, 313), (48413, 277), (49463, 613), (50051, 13), (49787, 97), (50051, 7), (50123, 43), (49463, 103), (48593, 1489), (47657, 1213), (49037, 349), (49433, 163), (50123, 37), (49433, 109), (50051, 37), (50051, 19), (50051, 13), (49943, 37), (50591, 499), (50051, 7), (50051, 43), (49481, 307), (49787, 103), (48341, 439), (50291, 193), (49481, 103), (49787, 313), (49943, 79), (49811, 97), (50051, 13), (50123, 19), (44987, 853), (49943, 163), (49481, 313), (50051, 19), (48593, 379), (50123, 13), (45677, 739), (48623, 1489), (49787, 163), (49787, 109), (49943, 43), (50123, 7), (49463, 109), (50051, 67), (49121, 499), (49811, 103), (22133, 6997), (50231, 109), (47741, 397), (49811, 313), (50051, 37), (48197, 643), (50051, 19), (50231, 103), (50051, 13), (50123, 7), (49433, 349), (50123, 3), (49481, 163), (50231, 97), (49481, 109), (50123, 13), (50123, 7), (49811, 109), (49367, 193), (50333, 193), (50123, 3), (50123, 19), (47717, 1213), (50123, 7), (49037, 277), (50543, 397), (40853, 1549), (50051, 97), (50123, 13), (49481, 223)]

def okp (n p q : ℕ) : Bool :=
  ptest p && ptest q && decide (q < p) && ptest (p - 4) && ptest (q + 4) &&
    (if n % 6 = 4 then decide (p - q = n ∧ 2 * q < n) else decide (p + (1 + n % 6) * q = n))

def ok (i : ℕ) : Bool := okp (50001 + i) (T.getD i (0, 0)).1 (T.getD i (0, 0)).2

set_option maxHeartbeats 0 in
theorem hall : (List.range 150).all ok = true := by decide +kernel

theorem okp_sound (n p q : ℕ) (h : okp n p q = true) : Counted n p q := by
  simp only [okp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨(ptest_iff _).mp h1, (ptest_iff _).mp h2, h3, (ptest_iff _).mp h4, (ptest_iff _).mp h5, ?_⟩
  split_ifs at h6 with hn
  · simpa [hn] using h6
  · simpa [hn] using h6

end A218867R1H1

open A218867R1H1 in
theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n h1 h2 _
  have h := List.all_eq_true.mp hall (n - 50001) (List.mem_range.mpr (by omega))
  simp only [ok] at h
  rw [show 50001 + (n - 50001) = n by omega] at h
  exact ⟨_, _, okp_sound _ _ _ h⟩
