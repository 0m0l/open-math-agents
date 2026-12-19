import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

/-! Isolate the exceptional shared supplier 75391 of both 19 and 31 in the linear-source branch. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1

def H1 : Prop := ∀ {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hb : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h1783 : 1783 ∣ n)
    (low : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783)
    {x : ℕ} (xm : x ∈ n.primeFactors) (xl : 24737 ≤ x)
    (odd : Odd (n.factorization x)) (mod3 : x % 3 = 1)
    (d19 : 19 ∣ x+1),
    x = 75391 ∨ (79799 ≤ x ∧ (31 ∣ x+1 → 2100373 ≤ x))

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ 16 ∣ n.factorization 65537) →
    (75391 ∈ n.primeFactors ∧ Odd (n.factorization 75391) ∧ ¬ 19 ∣ n.factorization 75391 ∧
      ∀ y ∈ n.primeFactors,
        (19 ∣ y^n.factorization y+1 ∨ 31 ∣ y^n.factorization y+1) → y=75391) → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 31 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p+1 ∧ 3967 ≤ p) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ 16 ∣ n.factorization 65537) →
    (∃ x ∈ n.primeFactors, 19 ∣ x^n.factorization x+1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ 19 ∣ x+1 ∧ 79799 ≤ x ∧ (31 ∣ x+1 → 2100373 ≤ x)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro hgap small large
  obtain ⟨A,hA⟩ := small
  obtain ⟨B,hB⟩ := large
  refine ⟨max A B, ?_⟩
  intro n hn hns S hs ha hb h4 h3 h5 h7 h19 ext h16 h64 h31 h152 h223 h1783 src31 h2100 h65537 src19
  obtain ⟨x,xm,xd,xo,xe,xmod,xlin,xl⟩ := src19
  rcases hgap hn hs ha hb h5 h19 h223 (Nat.dvd_of_mem_primeFactors h1783.1) h2100
    xm xl xo xmod xlin with ex | lg
  · subst x
    have fac : 75391+1 ∣ 75391^n.factorization 75391+1 := by
      simpa using xo.nat_add_dvd_pow_add_pow 75391 1
    have big := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hs z).mp hz).1, ha z hz⟩) hb
    have simple {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 2100) : ¬ r^2 ∣ n := fun h =>
      (Nat.not_le_of_gt rl) (big r ((hs r).mpr ⟨rp,r2,h⟩))
    have unq : ∀ y ∈ n.primeFactors,
        (19 ∣ y^n.factorization y+1 ∨ 31 ∣ y^n.factorization y+1) → y=75391 := by
      intro y ym yd
      by_contra yn
      rcases yd with d | d
      · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1.collision2
          hn ym xm yn (by norm_num : Nat.Prime 19) (by decide) (simple (by norm_num) (by decide) (by decide)) d xd
      · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1.collision2
          hn ym xm yn (by norm_num : Nat.Prime 31) (by decide) (simple (by norm_num) (by decide) (by decide)) d
          ((show 31 ∣ 75391+1 by decide).trans fac)
    exact (hA n hn hns S hs ha hb h4 h3 h5 h7 h19 ext h16 h64 h31 h152 h223 h1783 h2100 h65537
      ⟨xm,xo,xe,unq⟩).trans (Nat.le_max_left _ _)
  · exact (hB n hn hns S hs ha hb h4 h3 h5 h7 h19 ext h16 h64 h31 h152 h223 h1783 src31 h2100 h65537
      ⟨x,xm,xd,xo,xe,xmod,xlin,lg⟩).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1
