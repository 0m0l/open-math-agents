import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2

/-! A lower bound on the mass remaining after any seven odd repeated primes
gives eight small primes in every remaining support. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1

/-- A uniform reciprocal contribution remains after removing any seven repeated primes. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    20 ≤ padicValNat 2 n →
    ∀ U : Finset ℕ, U ⊆ S → U.card = 7 → 1/12500 < ∑ p ∈ S \ U, 1/(p:ℚ)

/-- Bound the exponent on the surviving supports with eight small repeated primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    20 ≤ padicValNat 2 n →
    8 ≤ S.card →
    8 ≤ (S.filter (fun p => p < 12500 * (S.card - 7))).card →
    (∀ U : Finset ℕ, U ⊆ S → U.card = 7 → 1/12500 < ∑ p ∈ S \ U, 1/(p:ℚ)) →
    7 / 6 < ∏ z ∈ S, ((z:ℚ) / (z-1)) →
    (7 ∣ n → ¬ 7^2 ∣ n → (31 ∣ n → 31^2 ∣ n) → 6/5 < ∏ z ∈ S, ((z:ℚ)/(z-1))) →
    ((7 ∣ n → 7^2 ∣ n) → 13/10 < ∏ z ∈ S, ((z:ℚ)/(z-1))) →
    padicValNat 2 n ≤ A

theorem eight_small (S : Finset ℕ) (many : 8 ≤ S.card)
    (tail : ∀ U : Finset ℕ, U ⊆ S → U.card = 7 → 1/12500 < ∑ p ∈ S \ U, 1/(p:ℚ)) :
    8 ≤ (S.filter (fun p => p < 12500 * (S.card - 7))).card := by
  classical
  let m := S.card - 7
  have hm : 0 < m := by dsimp [m]; omega
  have hq : 0 < (m:ℚ) := by exact_mod_cast hm
  let V := S.filter (fun p => p < 12500 * m)
  by_contra! few
  have hv : V.card ≤ 7 := by dsimp [V, m]; omega
  obtain ⟨U, inside, sub, size⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ S) hv (by omega : 7 ≤ S.card)
  have large (p : ℕ) (hp : p ∈ S \ U) : 12500 * m ≤ p := by
    by_contra! h
    exact (Finset.mem_sdiff.mp hp).2 (inside (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩))
  have bound : (∑ p ∈ S \ U, 1/(p:ℚ)) ≤ 1/12500 := calc
    _ ≤ ∑ _p ∈ S \ U, (1:ℚ)/(12500*m) := by
      apply Finset.sum_le_sum
      intro p hp
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast large p hp
    _ = 1/12500 := by
      rw [Finset.sum_const, Finset.card_sdiff_of_subset sub, size, nsmul_eq_mul]
      change (m:ℚ) * (1/(12500*m)) = 1/12500
      field_simp
  exact (not_lt_of_ge bound) (tail U sub size)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2.H4 := by
  intro mass rest
  obtain ⟨A, bound⟩ := rest
  refine ⟨max 19 A, ?_⟩
  intro n hn h3 S hs seven euler euler₇ euler₁₃
  by_cases low : padicValNat 2 n ≤ 19
  · exact low.trans (le_max_left _ _)
  have high : 20 ≤ padicValNat 2 n := by omega
  have tail := mass n hn h3 S hs high
  have eight : 8 ≤ S.card := by
    by_contra! h
    have impossible := tail S (Finset.Subset.refl S) (by omega)
    norm_num at impossible
  exact (bound n hn h3 S hs high eight (eight_small S eight tail) tail euler euler₇ euler₁₃).trans
    (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2_H1_R2_H4_R1
