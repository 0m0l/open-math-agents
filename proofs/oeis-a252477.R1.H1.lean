import OMAReductions.R_oeis_a252477_R1
import Mathlib

/-!
# oeis-a252477.R1.H1: Andrica's inequality for n ≤ 50

The first 52 primes are listed and identified with `Nat.nth Nat.Prime` (each is prime and has the
right number of primes below it, by a trial-division test proved equal to Nat.Prime). For
consecutive p < q among them, (q - p - 1)^2 < 4p, hence q < (√p + 1)^2 and √q - √p < 1.
-/

namespace A252477F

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

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]

set_option maxRecDepth 100000 in
lemma tab : ∀ k, k < 52 → ptest (P.getD k 0) = true ∧ cr 0 (P.getD k 0) = k := by decide +kernel

lemma nthP (k : ℕ) (hk : k < 52) : Nat.nth Nat.Prime k = P.getD k 0 := by
  obtain ⟨h1, h2⟩ := tab k hk
  have hp := (ptest_iff _).mp h1
  have hc : Nat.count Nat.Prime (P.getD k 0) = k := by
    have := count_eq 0 (P.getD k 0)
    rw [zero_add, Nat.count_zero, zero_add, h2] at this
    exact this
  have h3 := Nat.nth_count hp
  rwa [hc] at h3

set_option maxRecDepth 100000 in
lemma gap : ∀ k, k < 51 → P.getD k 0 < P.getD (k + 1) 0 ∧
    (P.getD (k + 1) 0 - P.getD k 0 - 1) ^ 2 < 4 * P.getD k 0 := by decide +kernel

end A252477F

theorem OMA.solution : OMA.R_oeis_a252477_R1.H1 := by
  intro n h1 h50
  show Real.sqrt (Nat.nth Nat.Prime (n + 1 - 1) : ℝ) - Real.sqrt (Nat.nth Nat.Prime (n - 1) : ℝ) < 1
  have hb := A252477F.gap (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hb
  rw [show n + 1 - 1 = n by omega, A252477F.nthP n (by omega), A252477F.nthP (n - 1) (by omega)]
  obtain ⟨hpq, hb⟩ := hb
  generalize A252477F.P.getD (n - 1) 0 = p at hpq hb ⊢
  generalize A252477F.P.getD n 0 = q at hpq hb ⊢
  have hR : (((q - p - 1 : ℕ) : ℝ)) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast hb
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hR
  push_cast at hR
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hp0
  have hsp : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
  have hlt : (q : ℝ) - p - 1 < 2 * Real.sqrt p := by
    by_contra hc
    push_neg at hc
    have h2 : (2 * Real.sqrt p) ^ 2 ≤ ((q : ℝ) - p - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc 2
    nlinarith
  have hq' : Real.sqrt q < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  linarith
