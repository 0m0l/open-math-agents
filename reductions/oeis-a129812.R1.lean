import OMAStatements.S_oeis_a129812

-- Reduction oeis-a129812.R1 of A129812: Lesser of consecutive prime pairs whose last digits differ by 6.
-- Credit: @gawydion
-- Splits the conjecture into:
--   H1: an elementary CRT / composite-forcing admissible window construction for residue classes 1 and 7 mod 10,
--   H2: a two-bin admissible-tuple prime-production principle (Maynard-Tao in two bins).
-- Proving H1 and H2 closes the problem.

namespace OMA.R_oeis_a129812_R1

private lemma exists_consecutive_diff6_of_lt {A B p₁ p₂ a b : ℕ}
    (hA₁ : A ≤ p₁) (h₁₂ : p₁ < p₂) (h₂B : p₂ ≤ B)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hd₁ : p₁ % 10 = a) (hd₂ : p₂ % 10 = b)
    (hab : a ≠ b) (hdiff : Int.natAbs ((a : ℤ) - (b : ℤ)) = 6)
    (hwin : ∀ r : ℕ, A ≤ r → r ≤ B → r.Prime → r % 10 = a ∨ r % 10 = b) :
    ∃ p q : ℕ, A ≤ p ∧
      OMA.S_oeis_a129812.ConsecutivePrimes p q ∧
      OMA.S_oeis_a129812.LastDigitsDifferBy 6 p q := by
  classical
  let S : Finset ℕ := (Finset.Icc p₁ p₂).filter (fun r => r.Prime ∧ r % 10 = a)
  have hS : S.Nonempty := ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h₁₂.le⟩, hp₁, hd₁⟩⟩
  let p : ℕ := S.max' hS
  have hpS : p ∈ S := Finset.max'_mem S hS
  have hp_mem := Finset.mem_filter.mp hpS
  have hp_icc := Finset.mem_Icc.mp hp_mem.1
  have hp_prime : p.Prime := hp_mem.2.1
  have hp_dig : p % 10 = a := hp_mem.2.2
  have hp_lt_p₂ : p < p₂ := by
    refine lt_of_le_of_ne hp_icc.2 ?_
    intro hEq
    exact hab (by rw [← hp_dig, hEq, hd₂])
  let T : Finset ℕ := (Finset.Ioc p p₂).filter (fun r => r.Prime)
  have hT : T.Nonempty := ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_lt_p₂, le_rfl⟩, hp₂⟩⟩
  let q : ℕ := T.min' hT
  have hqT : q ∈ T := Finset.min'_mem T hT
  have hq_mem := Finset.mem_filter.mp hqT
  have hq_ioc := Finset.mem_Ioc.mp hq_mem.1
  have hq_prime : q.Prime := hq_mem.2
  have hcons : OMA.S_oeis_a129812.ConsecutivePrimes p q := by
    refine ⟨hp_prime, hq_prime, hq_ioc.1, ?_⟩
    intro r hpr hrq hr_prime
    have hrT : r ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hpr, le_trans hrq.le hq_ioc.2⟩, hr_prime⟩
    exact absurd (Finset.min'_le T r hrT) (not_le_of_gt hrq)
  have hq_dig : q % 10 = b := by
    have hq_ab := hwin q (le_trans hA₁ (le_trans hp_icc.1 hq_ioc.1.le))
      (le_trans hq_ioc.2 h₂B) hq_prime
    rcases hq_ab with hqa | hqb
    · exfalso
      have hqS : q ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_trans hp_icc.1 hq_ioc.1.le, hq_ioc.2⟩, hq_prime, hqa⟩
      exact absurd (Finset.le_max' S q hqS) (not_le_of_gt hq_ioc.1)
    · exact hqb
  have hlast : OMA.S_oeis_a129812.LastDigitsDifferBy 6 p q := by
    unfold OMA.S_oeis_a129812.LastDigitsDifferBy
    have hpz : (p : ℤ) % 10 = (a : ℤ) := by omega
    have hqz : (q : ℤ) % 10 = (b : ℤ) := by omega
    rw [hpz, hqz]
    exact hdiff
  exact ⟨p, q, le_trans hA₁ hp_icc.1, hcons, hlast⟩

/-- Elementary CRT and composite-forcing window construction: for every bin size `k`,
there exist a modulus `M > 0` divisible by `10`, a shift `b` with `b % 10 = 1`, a window
length `L`, and two finite bins `H₁, H₇ ⊆ [0, L]` of cardinality at least `k` whose elements
are `0 (mod 10)` and `6 (mod 10)` respectively, such that `H₁ ∪ H₇` is admissible for
`M * x + b + h` and every `t ≤ L` outside `H₁ ∪ H₇` makes `M * x + b + t` composite for `x ≥ 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M b L : ℕ, ∃ H₁ H₇ : Finset ℕ,
    0 < M ∧ 10 ∣ M ∧ b % 10 = 1 ∧
    k ≤ H₁.card ∧ k ≤ H₇.card ∧
    (∀ h ∈ H₁, h ≤ L ∧ h % 10 = 0) ∧
    (∀ h ∈ H₇, h ≤ L ∧ h % 10 = 6) ∧
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ h ∈ H₁ ∪ H₇, ¬ p ∣ M * x + b + h) ∧
    (∀ t ≤ L, t ∉ H₁ ∪ H₇ → ∀ x : ℕ, 1 ≤ x → ¬ (M * x + b + t).Prime)

/-- Two-bin admissible-tuple prime production: there exists a threshold `k` such that
whenever `M > 0`, `H₁` and `H₇` each have size at least `k`, and `H₁ ∪ H₇` is admissible
for `M * x + b + h`, there are arbitrarily large `x` for which both `H₁` and `H₇` yield
a prime value `M * x + b + h`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ M b : ℕ, ∀ H₁ H₇ : Finset ℕ,
    0 < M → k ≤ H₁.card → k ≤ H₇.card →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ h ∈ H₁ ∪ H₇, ¬ p ∣ M * x + b + h) →
    ∀ N : ℕ, ∃ x : ℕ, N < x ∧
      (∃ h₁ ∈ H₁, (M * x + b + h₁).Prime) ∧
      (∃ h₇ ∈ H₇, (M * x + b + h₇).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a129812.main := by
  intro h1 h2
  obtain ⟨k, hk⟩ := h2
  obtain ⟨M, b, L, H₁, H₇, hMpos, hM10, hb10, hk1, hk7, hH₁, hH₇, hadm, hcomp⟩ := h1 k
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨x, hx, ⟨h₁, hh₁, hp₁⟩, ⟨h₇, hh₇, hp₇⟩⟩ :=
    hk M b H₁ H₇ hMpos hk1 hk7 hadm (max N 1)
  have hx1 : 1 ≤ x := by omega
  have hNx : N < x := by omega
  let A : ℕ := M * x + b
  let B : ℕ := M * x + b + L
  have hNA : N < A := by
    have hMx : x ≤ M * x := Nat.le_mul_of_pos_left x hMpos
    omega
  have hMx10 : (M * x) % 10 = 0 := by
    rw [Nat.mul_mod, Nat.mod_eq_zero_of_dvd hM10, zero_mul, Nat.zero_mod]
  have hwin : ∀ r : ℕ, A ≤ r → r ≤ B → r.Prime → r % 10 = 1 ∨ r % 10 = 7 := by
    intro r hAr hrB hrp
    let t : ℕ := r - A
    have htL : t ≤ L := by omega
    have hr_eq : M * x + b + t = r := by omega
    have ht_mem : t ∈ H₁ ∪ H₇ := by
      by_contra ht_not
      exact hcomp t htL ht_not x hx1 (by simpa [hr_eq] using hrp)
    rcases Finset.mem_union.mp ht_mem with ht1 | ht7
    · left
      have h10 := (hH₁ t ht1).2
      omega
    · right
      have h10 := (hH₇ t ht7).2
      omega
  have hp₁_dig : (M * x + b + h₁) % 10 = 1 := by
    have h10 := (hH₁ h₁ hh₁).2
    omega
  have hp₇_dig : (M * x + b + h₇) % 10 = 7 := by
    have h10 := (hH₇ h₇ hh₇).2
    omega
  have hp₁_le : A ≤ M * x + b + h₁ := by omega
  have hp₁_B : M * x + b + h₁ ≤ B := by
    have := (hH₁ h₁ hh₁).1
    omega
  have hp₇_le : A ≤ M * x + b + h₇ := by omega
  have hp₇_B : M * x + b + h₇ ≤ B := by
    have := (hH₇ h₇ hh₇).1
    omega
  have hne : M * x + b + h₁ ≠ M * x + b + h₇ := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨p, q, hAp, hcons, hlast⟩ :=
      exists_consecutive_diff6_of_lt hp₁_le hlt hp₇_B hp₁ hp₇ hp₁_dig hp₇_dig
        (by decide) (by decide) hwin
    exact ⟨p, ⟨q, hcons, hlast⟩, lt_of_lt_of_le hNA hAp⟩
  · obtain ⟨p, q, hAp, hcons, hlast⟩ :=
      exists_consecutive_diff6_of_lt hp₇_le hgt hp₁_B hp₇ hp₁ hp₇_dig hp₁_dig
        (by decide) (by decide) (fun r h1 h2 h3 => (hwin r h1 h2 h3).symm)
    exact ⟨p, ⟨q, hcons, hlast⟩, lt_of_lt_of_le hNA hAp⟩

end OMA.R_oeis_a129812_R1
