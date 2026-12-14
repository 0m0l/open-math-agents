import OMAReductions.R_oeis_a236102_R1

-- Credit: @pRizz

/-!
# Partition products via fixed-gap ratio crossings

Log-concavity makes the quotient of two partition numbers at a fixed positive
gap strictly decreasing. A collision can then occur only at the unique
crossing index for that gap and multiplier.
-/

namespace OMA.R_oeis_a236102_R1_H1_R1

private theorem partition_mono : Monotone (fun n : ℕ => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  let f (p : Nat.Partition n) : Nat.Partition (n + 1) :=
    ⟨1 ::ₘ p.parts, by grind, by simp [p.parts_sum, add_comm]⟩
  apply Fintype.card_le_of_injective f
  intro p q h
  have hp : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
  exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hp)

/-- Strict log-concavity propagates from the adjacent ratios to every fixed gap. -/
private theorem ratios {P : ℕ → ℝ} {J : ℕ} (hpos : ∀ n, 0 < P n)
    (hconc : ∀ n, J ≤ n → P n * P (n + 2) < P (n + 1) ^ 2)
    {d : ℕ} (hd : 0 < d) :
    StrictAnti (fun i : ℕ => P (J + i + d) / P (J + i)) := by
  have adj : ∀ m, J ≤ m → P (m + 2) / P (m + 1) < P (m + 1) / P m := by
    intro m hm
    exact (div_lt_div_iff₀ (hpos _) (hpos _)).mpr (by simpa [pow_two, mul_comm] using hconc m hm)
  have chain : StrictAnti (fun i : ℕ => P (J + i + 1) / P (J + i)) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    simpa [Nat.add_assoc] using adj (J + i) (by omega)
  apply strictAnti_nat_of_succ_lt
  intro i
  have hr := chain (show i < i + d by omega)
  have hc := (div_lt_div_iff₀ (hpos _) (hpos _)).mp hr
  apply (div_lt_div_iff₀ (hpos _) (hpos _)).mpr
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, mul_comm] using hc

/-- The starting value or a checked crossing rules out a qualifying equality. -/
private theorem crossing_excludes {R : ℕ → ℝ} (hanti : StrictAnti R) {q : ℝ}
    (qualifies : ℕ → Prop)
    (h : R 0 < q ∨ ∃ t, q ≤ R t ∧ R (t + 1) < q ∧ (¬ qualifies t ∨ q < R t))
    {i : ℕ} (hi : qualifies i) : R i ≠ q := by
  intro equal
  rcases h with hstart | ⟨t, hbefore, hafter, hstrict⟩
  · exact (hstart.not_ge) (equal ▸ hanti.antitone (Nat.zero_le i))
  · rcases lt_trichotomy i t with hit | rfl | hti
    · exact (not_lt_of_ge hbefore) (equal ▸ hanti hit)
    · rcases hstrict with hn | hs
      · exact hn hi
      · exact hs.ne equal.symm
    · have hi_after := hanti.antitone (Nat.succ_le_of_lt hti)
      exact (ne_of_lt (hi_after.trans_lt hafter)) equal

private theorem assemble (P : ℕ → ℕ) (cut : ℕ) (mono : Monotone P)
    (at_one : P 1 = 1) (positive : ∀ n, 0 < P n)
    (finite : P 25 ^ 2 < P cut ∧
      ∀ i j k : ℕ, 2 ≤ i → 2 ≤ j → i < k → j < k → k ≤ cut →
        ((P i).Prime ∨ (P j).Prime) → P k = P i * P j →
        P k ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ))
    (logconc : ∀ n : ℕ, 25 ≤ n → P n * P (n + 2) < P (n + 1) ^ 2)
    (crosses : ∀ a d : ℕ, 2 ≤ a → 0 < d →
      let J := max 25 (max a (cut + 1 - d))
      P (J + d) < P a * P J ∨
        ∃ t : ℕ, J ≤ t ∧ P a * P t ≤ P (t + d) ∧
          P (t + 1 + d) < P a * P (t + 1) ∧
          (¬ ((P a).Prime ∨ (P t).Prime) ∨ P a * P t < P (t + d)))
    {i j k : ℕ} (hi1 : 1 < P i) (hj1 : 1 < P j)
    (hprime : (P i).Prime ∨ (P j).Prime) (hprod : P k = P i * P j) :
    P k ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ) := by
  have hpos (n : ℕ) : 0 < (P n : ℝ) := by exact_mod_cast positive n
  have hconc (n : ℕ) (hn : 25 ≤ n) :
      (P n : ℝ) * (P (n + 2) : ℝ) < (P (n + 1) : ℝ) ^ 2 := by
    exact_mod_cast logconc n hn
  have index_ge_two (t : ℕ) (h : 1 < P t) : 2 ≤ t := by
    by_contra! ht
    have hh := mono (show t ≤ 1 by omega)
    rw [at_one] at hh
    omega
  have hi2 := index_ge_two i hi1
  have hj2 := index_ge_two j hj1
  have ik : i < k := by
    by_contra! hki
    have hcompare := mono hki
    change P k ≤ P i at hcompare
    rw [hprod] at hcompare
    nlinarith
  have jk : j < k := by
    by_contra! hkj
    have hcompare := mono hkj
    change P k ≤ P j at hcompare
    rw [hprod] at hcompare
    nlinarith
  by_cases hsmall : k ≤ cut
  · exact finite.2 i j k hi2 hj2 ik jk hsmall hprime hprod
  have hlarge : 25 ≤ max i j := by
    by_contra! hh
    have hi' : P i ≤ P 25 := mono (by omega)
    have hj' : P j ≤ P 25 := mono (by omega)
    have hend : P cut ≤ P k := mono (by omega)
    exact (not_le_of_gt finite.1) <|
      hend.trans (hprod.trans_le (by simpa [pow_two] using Nat.mul_le_mul hi' hj'))
  have impossible (a m : ℕ) (ha : 2 ≤ a) (ham : a ≤ m) (hm : 25 ≤ m)
      (hmk : m < k) (hpr : (P a).Prime ∨ (P m).Prime)
      (hpm : P k = P a * P m) : False := by
    let d := k - m
    have hd : 0 < d := by omega
    let J := max 25 (max a ((cut + 1) - d))
    have hJm : J ≤ m := by dsimp [J, d]; omega
    have hJ : 25 ≤ J := le_max_left _ _
    let R := fun t : ℕ => (P (J + t + d) : ℝ) / P (J + t)
    let good := fun t : ℕ => (P a).Prime ∨ (P (J + t)).Prime
    have hr := ratios hpos (fun n hn => hconc n (hJ.trans hn)) hd
    have hcross := crosses a d ha hd
    have hu : R 0 < (P a : ℝ) ∨ ∃ t, (P a : ℝ) ≤ R t ∧ R (t + 1) < (P a : ℝ) ∧
        (¬ good t ∨ (P a : ℝ) < R t) := by
      rcases hcross with hs | ⟨t, ht, hlo, hhi, hexclude⟩
      · left
        apply (div_lt_iff₀ (hpos _)).mpr
        simpa [R, J] using (show (P (J + d) : ℝ) < (P a : ℝ) * P J by exact_mod_cast hs)
      · have htJ : J ≤ t := ht
        have heq : J + (t - J) = t := Nat.add_sub_of_le htJ
        refine Or.inr ⟨t - J, ?_, ?_, ?_⟩
        · apply (le_div_iff₀ (hpos _)).mpr
          simpa [R, heq] using (show (P a : ℝ) * P t ≤ P (t + d) by exact_mod_cast hlo)
        · apply (div_lt_iff₀ (hpos _)).mpr
          simpa [R, ← Nat.add_assoc, heq] using
            (show (P (t + 1 + d) : ℝ) < (P a : ℝ) * P (t + 1) by exact_mod_cast hhi)
        · rcases hexclude with hnot | hlt
          · exact Or.inl (by simpa [good, heq] using hnot)
          · right
            apply (lt_div_iff₀ (hpos _)).mpr
            simpa [R, heq] using (show (P a : ℝ) * P t < P (t + d) by exact_mod_cast hlt)
    have heq : J + (m - J) = m := Nat.add_sub_of_le hJm
    have hkm : m + d = k := Nat.add_sub_of_le hmk.le
    have hqualifies : good (m - J) := by simpa [good, heq] using hpr
    apply (crossing_excludes hr good hu hqualifies)
    apply (div_eq_iff (hpos _).ne').mpr
    simpa [R, heq, hkm] using (show (P k : ℝ) = (P a : ℝ) * P m by exact_mod_cast hpm)
  rcases le_total i j with h | h
  · exact (impossible i j hi2 h (by simpa [max_eq_right h] using hlarge) jk hprime hprod).elim
  · exact (impossible j i hj2 h (by simpa [max_eq_left h] using hlarge) ik hprime.symm
      (by simpa only [Nat.mul_comm] using hprod)).elim

/-- Exact search through product index 100,000, plus a bound for both small factors. -/
def H1 : Prop :=
  let P := fun n : ℕ => Fintype.card (Nat.Partition n)
  P 25 ^ 2 < P 100000 ∧
    ∀ i j k : ℕ, 2 ≤ i → 2 ≤ j → i < k → j < k → k ≤ 100000 →
      ((P i).Prime ∨ (P j).Prime) → P k = P i * P j →
      P k ∈ ({15, 22, 30, 77, 231, 385} : Finset ℕ)

/-- The strict log-concavity proved by DeSalvo and Pak at centers greater than 25. -/
def H2 : Prop :=
  let P := fun n : ℕ => Fintype.card (Nat.Partition n)
  ∀ n : ℕ, 25 ≤ n → P n * P (n + 2) < P (n + 1) ^ 2

/-- Each unbounded parameter pair needs only a first-below comparison or one crossing. -/
def H3 : Prop :=
  let P := fun n : ℕ => Fintype.card (Nat.Partition n)
  ∀ a d : ℕ, 2 ≤ a → 0 < d →
    let J := max 25 (max a (100001 - d))
    P (J + d) < P a * P J ∨
      ∃ t : ℕ, J ≤ t ∧ P a * P t ≤ P (t + d) ∧
        P (t + 1 + d) < P a * P (t + 1) ∧
        (¬ ((P a).Prime ∨ (P t).Prime) ∨ P a * P t < P (t + d))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a236102_R1.H1 := by
  intro finite logconc crosses q b hq hb ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  let P := fun n : ℕ => Fintype.card (Nat.Partition n)
  have positive (n : ℕ) : 0 < P n :=
    Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩
  have hi1 : 1 < P i := by simpa only [P, hi] using hq.one_lt
  have hj1 : 1 < P j := by simpa only [P, hj] using hb
  have hprime : (P i).Prime ∨ (P j).Prime := Or.inl (by simpa only [P, hi] using hq)
  have hprod : P k = P i * P j := by simpa only [P, hi, hj] using hk
  have h := assemble P 100000 partition_mono Fintype.card_unique positive
    finite logconc crosses hi1 hj1 hprime hprod
  simpa only [P, hk] using h

end OMA.R_oeis_a236102_R1_H1_R1
