import OMAStatements.S_oeis_a087595
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a087595.R1 of A087595: for every n >= 2 there exists an n-digit prime p
-- such that dd(p) is also prime, where dd(p) concatenates the absolute differences of
-- successive decimal digits of p.
-- Credit: @vmancier
-- Proves exact digit-reconstruction lemma digits_eq_of_ofDigits and the general algebraic
-- repdigit-suffix identity dd_repdigit_eq, closes n = 2..8 with verified prime witnesses
-- (up to p = 10000141, dd = 1000133), and splits remaining cases into H1 (9 <= n <= 100)
-- and H2 (100 < n).

namespace OMA.R_oeis_a087595_R1

open OMA.S_oeis_a087595

/-- Remaining cases 9 <= n <= 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime

/-- Remaining cases n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime

section Helpers

private theorem digits_eq_of_ofDigits {ds : List ℕ} (hne : ds ≠ [])
    (hlt : ∀ d ∈ ds, d < 10) (hlast : ds.getLast hne ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 ds) = ds :=
  Nat.digits_ofDigits 10 (by norm_num) ds hlt (fun _ => hlast)

private theorem dd_eq_of_digits {p : ℕ} {ds : List ℕ} (hne : ds ≠ [])
    (hlt : ∀ d ∈ ds, d < 10) (hlast : ds.getLast hne ≠ 0) (hp : Nat.ofDigits 10 ds = p) :
    (Nat.digits 10 p).length = ds.length ∧
      dd p = Nat.ofDigits 10
        (List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ))) ds ds.tail) := by
  have hd : Nat.digits 10 p = ds := by
    rw [← hp]
    exact digits_eq_of_ofDigits hne hlt hlast
  exact ⟨by rw [hd], by unfold dd; rw [hd]⟩

private theorem zipWith_diff_replicate (d : ℕ) : ∀ k : ℕ,
    List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ)))
      (List.replicate (k + 1) d) (List.replicate k d) = List.replicate k 0
  | 0 => rfl
  | k + 1 => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, sub_self, Int.natAbs_zero,
      List.replicate_succ]
    congr 1
    exact zipWith_diff_replicate d k

private theorem ofDigits_replicate_zero (b : ℕ) : ∀ k : ℕ,
    Nat.ofDigits b (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by
    simp [List.replicate_succ, Nat.ofDigits, ofDigits_replicate_zero b k]

private theorem dd_repdigit_eq {n c d : ℕ} (hn : 2 ≤ n) (hc : c < 10) (hd1 : 1 ≤ d) (hd2 : d < 10) :
    let ds := c :: List.replicate (n - 1) d
    let p := Nat.ofDigits 10 ds
    (Nat.digits 10 p).length = n ∧ dd p = Int.natAbs ((c : ℤ) - (d : ℤ)) := by
  intro ds p
  have hne : ds ≠ [] := List.cons_ne_nil _ _
  have hlt : ∀ x ∈ ds, x < 10 := by
    intro x hx
    simp only [ds, List.mem_cons, List.mem_replicate] at hx
    rcases hx with rfl | ⟨_, rfl⟩
    · exact hc
    · exact hd2
  have hlast : ds.getLast hne ≠ 0 := by
    have : n - 1 ≠ 0 := by omega
    cases hk : n - 1 with
    | zero => omega
    | succ k =>
      have : ds.getLast hne = d := by
        simp [ds, hk, List.getLast_cons, List.getLast_replicate]
      omega
  obtain ⟨hlen, hdd⟩ := dd_eq_of_digits hne hlt hlast rfl
  constructor
  · rw [hlen]; simp [ds]; omega
  · rw [hdd]
    cases hk : n - 1 with
    | zero => omega
    | succ k =>
      simp only [ds, hk, List.tail_cons, List.replicate_succ, List.zipWith_cons_cons,
        Nat.ofDigits]
      rw [← List.replicate_succ, zipWith_diff_replicate d k, ofDigits_replicate_zero 10 k]
      simp

private theorem witness_check (n p dp : ℕ) (ds : List ℕ)
    (hne : ds ≠ []) (hlt : ∀ d ∈ ds, d < 10) (hlast : ds.getLast hne ≠ 0)
    (hlen : ds.length = n) (hp_eq : Nat.ofDigits 10 ds = p)
    (hdd_eq : Nat.ofDigits 10
      (List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ))) ds ds.tail) = dp)
    (hp : p.Prime) (hdp : dp.Prime) :
    ∃ q : ℕ, q.Prime ∧ (Nat.digits 10 q).length = n ∧ (dd q).Prime := by
  obtain ⟨hl, hd⟩ := dd_eq_of_digits hne hlt hlast hp_eq
  exact ⟨p, hp, by rw [hl, hlen], by rw [hd, hdd_eq]; exact hdp⟩

private theorem small_cases (n : ℕ) (h2 : 2 ≤ n) (h8 : n ≤ 8) :
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime := by
  interval_cases n
  · exact witness_check 2 13 2 [3, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_check 3 101 11 [1, 0, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_check 4 1009 109 [9, 0, 0, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_check 5 10009 1009 [9, 0, 0, 0, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_check 6 100363 10333 [3, 6, 3, 0, 0, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_check 7 1000003 100003 [3, 0, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_check 8 10000141 1000133 [1, 4, 1, 0, 0, 0, 0, 1] (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087595.main := by
  intro h1 h2 n hn
  by_cases h8 : n ≤ 8
  · exact small_cases n hn h8
  by_cases h100 : n ≤ 100
  · exact h1 n (by omega) h100
  · exact h2 n (by omega)

end OMA.R_oeis_a087595_R1
