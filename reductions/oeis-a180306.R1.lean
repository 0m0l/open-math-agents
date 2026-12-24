import OMAStatements.S_oeis_a180306

namespace OMA.R_oeis_a180306_R1

open Filter OMA.S_oeis_a180306
open scoped Topology

/-- Two eligible primes suffice for the even numbers in one block of length p. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ m : ℕ,
    (3 + δ) * (prime n : ℝ) < m → (m : ℝ) ≤ (3 + δ) * (prime n : ℝ) + prime n →
    Even m → ∃ q r : ℕ, q.Prime ∧ prime n ≤ q ∧ r.Prime ∧ prime n ≤ r ∧ m = q + r

/-- Three eligible primes suffice for the odd numbers in the same block. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ n in atTop, ∀ m : ℕ,
    (3 + δ) * (prime n : ℝ) < m → (m : ℝ) ≤ (3 + δ) * (prime n : ℝ) + prime n →
    Odd m → ∃ q r s : ℕ, q.Prime ∧ prime n ≤ q ∧ r.Prime ∧ prime n ≤ r ∧
      s.Prime ∧ prime n ≤ s ∧ m = q + r + s

/-- Adding p propagates a full block to every larger integer. -/
lemma tail_of_block (S : AddSubmonoid ℕ) (p : ℕ) (hp : 0 < p) (hpS : p ∈ S)
    (b : ℝ) (hb : 0 ≤ b)
    (block : ∀ m : ℕ, b < m → (m : ℝ) ≤ b + p → m ∈ S) :
    ∀ m : ℕ, b < m → m ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases htop : (m : ℝ) ≤ b + p
    · exact block m hm htop
    · have hpm : p ≤ m := by exact_mod_cast (show (p : ℝ) ≤ m by linarith)
      have hrem : b < ((m - p : ℕ) : ℝ) := by rw [Nat.cast_sub hpm]; linarith
      simpa only [Nat.sub_add_cancel hpm] using
        S.add_mem (ih (m - p) (by omega) hrem) hpS

/-- The odd composite 3(p-2) cannot be represented using primes at least p. -/
lemma missing (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    3 * (p - 2) ∉ AddSubmonoid.closure {q : ℕ | q.Prime ∧ p ≤ q} := by
  intro h
  obtain ⟨l, hl, hs⟩ := AddSubmonoid.exists_list_of_mem_closure h
  cases l with
  | nil => simp only [List.sum_nil] at hs; omega
  | cons x l =>
    have hx : x.Prime ∧ p ≤ x := hl x (by simp)
    cases l with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      exact (Nat.not_prime_mul (by decide : 3 ≠ 1) (by omega : p - 2 ≠ 1)) (hs ▸ hx.1)
    | cons y l =>
      have hy : y.Prime ∧ p ≤ y := hl y (by simp)
      cases l with
      | nil =>
        have hpo := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
        have hxo := hx.1.mod_two_eq_one_iff_ne_two.mpr (by omega)
        have hyo := hy.1.mod_two_eq_one_iff_ne_two.mpr (by omega)
        simp only [List.sum_cons, List.sum_nil, add_zero] at hs
        omega
      | cons z t =>
        have hz : z.Prime ∧ p ≤ z := hl z (by simp)
        simp only [List.sum_cons] at hs
        omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180306.main := by
  intro h₁ h₂
  have hp' (n : ℕ) : (prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => (a n : ℝ) / (3 * (prime n : ℝ))) atTop (𝓝 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (6 / δ)
  filter_upwards [h₁ δ hδ hδ1, h₂ δ hδ hδ1, eventually_ge_atTop (max 8 (K + 2))]
    with n heven hodd hn
  let p := prime n
  let S := AddSubmonoid.closure {q : ℕ | q.Prime ∧ p ≤ q}
  let b : ℝ := (3 + δ) * p
  have hp : p.Prime := hp' n
  have hn' : n - 1 ≤ p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  have h7 : 7 ≤ p := by omega
  have hKp : (K : ℝ) ≤ p := by exact_mod_cast (show K ≤ p by omega)
  have hlarge : (6 : ℝ) < (p : ℝ) * δ := (div_lt_iff₀ hδ).mp (hK.trans_le hKp)
  have gen (q : ℕ) (hq : q.Prime) (hle : p ≤ q) : q ∈ S :=
    AddSubmonoid.subset_closure ⟨hq, hle⟩
  have block (m : ℕ) (hm : b < m) (hm' : (m : ℝ) ≤ b + p) : m ∈ S := by
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨q, r, hq, hqp, hr, hrp, rfl⟩ := heven m hm hm' he
      exact S.add_mem (gen q hq hqp) (gen r hr hrp)
    · obtain ⟨q, r, s, hq, hqp, hr, hrp, hs, hsp, rfl⟩ := hodd m hm hm' ho
      exact S.add_mem (S.add_mem (gen q hq hqp) (gen r hr hrp)) (gen s hs hsp)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have tail := tail_of_block S p hp.pos (gen p hp le_rfl) b hb block
  obtain ⟨B, hB⟩ := exists_nat_gt b
  have bounded : BddAbove {k : ℕ | k ∉ S} := by
    refine ⟨B, ?_⟩
    intro k hk
    by_contra! hkB
    exact hk (tail k (hB.trans (by exact_mod_cast hkB)))
  have gap : 3 * (p - 2) ∈ {k : ℕ | k ∉ S} := missing p hp h7
  have lower : 3 * (p - 2) ≤ a n := le_csSup bounded gap
  have upper : (a n : ℝ) ≤ b := by
    have hmax : a n ∉ S := Nat.sSup_mem ⟨_, gap⟩ bounded
    exact le_of_not_gt fun h => hmax (tail _ h)
  have hlo : (3 : ℝ) * p ≤ a n + 6 := by
    exact_mod_cast (show 3 * p ≤ a n + 6 by omega)
  have hpos : (0 : ℝ) < 3 * (p : ℝ) := by exact_mod_cast (show 0 < 3 * p by omega)
  rw [Real.dist_eq, abs_lt]
  change -ε < (a n : ℝ) / (3 * (p : ℝ)) - 1 ∧ (a n : ℝ) / (3 * (p : ℝ)) - 1 < ε
  dsimp only [b] at upper
  have hscale : δ * (p : ℝ) ≤ ε * p := mul_le_mul_of_nonneg_right hδε (by positivity)
  constructor
  · have L : 1 - ε < (a n : ℝ) / (3 * p) := (lt_div_iff₀ hpos).mpr (by nlinarith)
    linarith
  · have U : (a n : ℝ) / (3 * p) < 1 + ε := (div_lt_iff₀ hpos).mpr (by nlinarith)
    linarith

end OMA.R_oeis_a180306_R1
