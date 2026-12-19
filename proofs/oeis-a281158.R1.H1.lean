import OMAReductions.R_oeis_a281158_R1
import Mathlib

namespace A281158W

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


open OMA.S_oeis_a281158

def S (n p : ℕ) : Bool := ptest p && ptest (n ^ 2 + (n - p) ^ 2)

def ok (n : ℕ) : Bool := (List.range n).any (fun p => S n p && (List.range p).all (fun q => !S n q))

lemma all_ok : (List.range 201).all (fun n => decide (n ≤ 3) || ok n) = true := by decide +kernel

lemma natAbs_eq {n q : ℕ} (h : q < n) : Int.natAbs ((n : ℤ) - (q : ℤ)) = n - q := by
  rw [show (n : ℤ) - (q : ℤ) = ((n - q : ℕ) : ℤ) by push_cast [Nat.cast_sub h.le]; ring]
  exact Int.natAbs_natCast _

lemma S_iff {n q : ℕ} (h : q < n) : S n q = true ↔ IsPrimeSumSq n q := by
  simp only [S, Bool.and_eq_true, IsPrimeSumSq, natAbs_eq h, ptest_iff]

end A281158W

open A281158W OMA.S_oeis_a281158 in
theorem OMA.solution : OMA.R_oeis_a281158_R1.H1 := by
  intro n hn h3
  have h := List.all_eq_true.mp all_ok n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hp
  simp only [Bool.and_eq_true] at hb
  obtain ⟨hS, hall⟩ := hb
  refine ⟨p, ⟨(S_iff hp).mp hS, fun q hq => ?_⟩, hp⟩
  by_contra hlt
  push_neg at hlt
  have := List.all_eq_true.mp hall q (List.mem_range.mpr hlt)
  rw [(S_iff (by omega)).mpr hq] at this
  simp at this
