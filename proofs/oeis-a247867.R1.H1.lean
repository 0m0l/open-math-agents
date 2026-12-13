import OMAReductions.R_oeis_a247867_R1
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

namespace OMAFaddatA247867

open PtestCore

def L : List (ℕ × ℕ) := [(5, 13), (11, 37), (17, 71), (29, 157), (41, 263), (59, 457), (71, 599), (101, 1019), (107, 1109), (137, 1607), (149, 1823), (179, 2399), (191, 2647), (197, 2767), (227, 3433), (239, 3697), (269, 4421), (281, 4721), (311, 5501), (347, 6469), (419, 8581), (431, 8951), (461, 9901), (521, 11897), (569, 13577), (599, 14669), (617, 15329), (641, 16229), (659, 16921), (809, 23011), (821, 23531), (827, 23789), (857, 25097), (881, 26153)]

def rowB (k : ℕ) : Bool :=
  !(ptest k && ptest (k + 2) && decide (5 ≤ k)) ||
    match L.lookup k with
    | some p => ptest p && decide (k ^ 3 ≤ p ^ 2) && decide (p ^ 2 ≤ k ^ 2 * (k + 2))
    | none => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : (List.range 1001).all rowB = true := by decide +kernel

end OMAFaddatA247867

open OMAFaddatA247867 PtestCore in
theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  intro k hk hp hp2 h5
  have h := List.all_eq_true.mp table k (List.mem_range.mpr (by omega))
  have e1 := (ptest_iff k).mpr hp
  have e2 := (ptest_iff (k + 2)).mpr hp2
  simp only [rowB, e1, e2, decide_eq_true h5, Bool.and_true, Bool.true_and, Bool.not_true,
    Bool.false_or] at h
  split at h
  · next p _ =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨p, (ptest_iff p).mp h.1.1, h.1.2, h.2⟩
  · exact absurd h Bool.false_ne_true
