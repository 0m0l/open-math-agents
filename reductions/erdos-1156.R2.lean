import OMAStatements.S_erdos_1156

/- Reduction R2 of erdos-1156. Packaging only: each hypothesis restates, with the definitions unfolded, a
   lemma of the compiled proof. Let T n be the tower bound (fun m => 2 ^ m)^[5] 10000 <= n, and let
   g n = 2 L - 2 log2 L - 2 with L = log2 n.
   H1: for n past T, some A, x is in the sparse regime or some b, y is in the dense regime.
   H2: the sparse regime: P(|chi - a| < n^(1/100)/3) <= 4 min(1/100, 1/log n).
   H3: the dense regime: the same bound. -/

namespace OMA.R_erdos_1156_R2

open Filter

def H1 : Prop :=
  ∀ n : ℕ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
    (∃ A : ℕ, ∃ x : ℝ,
      |(A : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 ∧
      (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x ∧
      504/1000 ≤ x ∧ x ≤ 996/1000) ∨
    (∃ b : ℕ, ∃ y : ℝ,
      |(b : ℝ) - (2 * (Real.log n / Real.log 2) -
        2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 ∧
      (Nat.choose n b : ℝ) * (2 : ℝ) ^ (-((Nat.choose b 2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 + y) ∧
      -1/100 ≤ y ∧ y ≤ 51/100)

def H2 : Prop :=
  ∀ n A : ℕ, ∀ x : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
    |(A : ℝ) - (2 * (Real.log n / Real.log 2) -
      2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 →
    (Nat.choose n A : ℝ) * (2 : ℝ) ^ (-((Nat.choose A 2 : ℕ) : ℝ)) = (n : ℝ) ^ x →
    504/1000 ≤ x → x ≤ 996/1000 →
    ∀ a : ℝ, OMA.S_erdos_1156.probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3) ≤
      4 * min (1/100) (1 / Real.log n)

def H3 : Prop :=
  ∀ n b : ℕ, ∀ y : ℝ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n →
    |(b : ℝ) - (2 * (Real.log n / Real.log 2) -
      2 * Real.log (Real.log n / Real.log 2) / Real.log 2 - 2)| ≤ 5 →
    (Nat.choose n b : ℝ) * (2 : ℝ) ^ (-((Nat.choose b 2 : ℕ) : ℝ)) = (n : ℝ) ^ (1 + y) →
    -1/100 ≤ y → y ≤ 51/100 →
    ∀ a : ℝ, OMA.S_erdos_1156.probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3) ≤
      4 * min (1/100) (1 / Real.log n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1156.main := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  have key : ∀ n : ℕ, (fun m : ℕ => 2 ^ m)^[5] 10000 ≤ n → ∀ a : ℝ,
      OMA.S_erdos_1156.probNear n a ((n : ℝ) ^ (1/100 : ℝ) / 3) ≤
        4 * min (1/100) (1 / Real.log n) := by
    intro n hn a
    rcases h1 n hn with ⟨A, x, s1, s2, s3, s4⟩ | ⟨b, y, d1, d2, d3, d4⟩
    · exact h2 n A x hn s1 s2 s3 s4 a
    · exact h3 n b y hn d1 d2 d3 d4 a
  have hw : Tendsto (fun n : ℕ => (n : ℝ) ^ (1/100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun n : ℕ => (n : ℝ) ^ (1/100 : ℝ) / 3, hw.atTop_div_const (by norm_num : (0 : ℝ) < 3), ?_⟩
  intro f
  filter_upwards [eventually_ge_atTop ((fun m : ℕ => 2 ^ m)^[5] 10000)] with n hn
  show OMA.S_erdos_1156.probNear n (f n) ((n : ℝ) ^ (1/100 : ℝ) / 3) < 1 / 2
  have h := key n hn (f n)
  have he : min (1/100 : ℝ) (1 / Real.log n) ≤ 1/100 := min_le_left _ _
  linarith

end OMA.R_erdos_1156_R2
