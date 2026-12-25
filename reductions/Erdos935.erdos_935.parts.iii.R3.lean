import FormalConjectures.ErdosProblems.«935»
import Mathlib

/-!
# Erdős 935 (iii): blocks with a squarefree member

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R3

open Filter
open scoped BigOperators

/-- The normalized ratio tends to zero on the tail of blocks with a squarefree member. -/
def H1 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∃ m ∈ Finset.Icc n (n + ℓ), Squarefree m) →
    (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ) / (n : ℝ) ^ (ℓ + 1) < ε

/-- The complementary tail bound, still open, for blocks without a squarefree member. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ m ∈ Finset.Icc n (n + ℓ), ¬ Squarefree m) →
    (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℝ) / (n : ℝ) ^ (ℓ + 1) < ε

lemma unique_dvd {n ℓ a b p : ℕ} (ha : a ∈ Finset.Icc n (n + ℓ))
    (hb : b ∈ Finset.Icc n (n + ℓ)) (hp : ℓ < p) (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have := Nat.le_of_dvd (show 0 < b - a by omega) (Nat.dvd_sub hpb hpa)
    omega
  · have := Nat.le_of_dvd (show 0 < a - b by omega) (Nat.dvd_sub hpa hpb)
    omega

private lemma squarefree_estimate {n ℓ m : ℕ} (hn : 0 < n)
    (hm : m ∈ Finset.Icc n (n + ℓ)) (hsq : Squarefree m) :
    m * Erdos367.B 2 (∏ a ∈ Finset.Icc n (n + ℓ), a) ≤
      ℓ.factorial * (∏ a ∈ Finset.Icc n (n + ℓ), a) := by
  classical
  let s := Finset.Icc n (n + ℓ)
  let P := ∏ a ∈ s, a
  change m * Erdos367.B 2 P ≤ ℓ.factorial * P
  have hne : ∀ a ∈ s, (a : ℕ) ≠ 0 := fun a ha ↦
    Nat.ne_of_gt (hn.trans_le (Finset.mem_Icc.mp ha).1)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  let small := m.primeFactors.filter (fun p ↦ p ≤ ℓ)
  let large := m.primeFactors.filter (fun p ↦ ¬ p ≤ ℓ)
  let rest := P.factorization.support.filter (fun p ↦ ¬ 2 ≤ P.factorization p)
  have hm_split : (∏ p ∈ small, p) * (∏ p ∈ large, p) = m := by
    dsimp only [small, large]
    rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hsq]
  have hP_split : Erdos367.B 2 P * (∏ p ∈ rest, p ^ P.factorization p) = P := by
    unfold Erdos367.B
    dsimp only [rest]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self hP
  have hsmall : (∏ p ∈ small, p) ∣ ℓ.factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    have hprime := (Nat.mem_primeFactors.mp hp₁).1
    exact Finset.mem_Ico.mpr ⟨hprime.pos, Nat.lt_succ_of_le hp₂⟩
  have hval : ∀ p ∈ large, P.factorization p = 1 := by
    intro p hp
    obtain ⟨hpm, hlarge⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hpm
    change (∏ a ∈ s, a).factorization p = 1
    rw [Nat.factorization_prod_apply hne, Finset.sum_eq_single m]
    · exact Nat.factorization_eq_one_of_squarefree hsq hprime hdvd
    · intro b hb hbm
      exact Nat.factorization_eq_zero_of_not_dvd (fun hpb ↦
        hbm (unique_dvd hb hm (Nat.lt_of_not_ge hlarge) hpb hdvd))
    · exact fun h ↦ (h hm).elim
  have hlarge : (∏ p ∈ large, p) ∣ ∏ p ∈ rest, p ^ P.factorization p := by
    have hsub : large ⊆ rest := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by rw [hval p hp]; decide),
        by rw [hval p hp]; decide⟩
    calc
      (∏ p ∈ large, p) = ∏ p ∈ large, p ^ P.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hval p hp, pow_one]
      _ ∣ ∏ p ∈ rest, p ^ P.factorization p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero hP))
  have hd : ((∏ p ∈ small, p) * (∏ p ∈ large, p)) * Erdos367.B 2 P ∣
      ℓ.factorial * (Erdos367.B 2 P * (∏ p ∈ rest, p ^ P.factorization p)) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_dvd_mul (mul_dvd_mul hsmall hlarge) (dvd_refl (Erdos367.B 2 P))
  rwa [hm_split, hP_split] at hd

private lemma ratio_bound {ℓ n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Finset.Icc n (n + ℓ)) (hsq : Squarefree m) :
    (Erdos367.B 2 (∏ a ∈ Finset.Icc n (n + ℓ), a) : ℝ) / (n : ℝ) ^ (ℓ + 1) ≤
      ((ℓ.factorial : ℝ) * ((ℓ : ℝ) + 1) ^ (ℓ + 1)) / (n : ℝ) := by
  let s := Finset.Icc n (n + ℓ)
  let P := ∏ a ∈ s, a
  let Q := Erdos367.B 2 P
  change (Q : ℝ) / (n : ℝ) ^ (ℓ + 1) ≤ _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hmul : (m : ℝ) * Q ≤ (ℓ.factorial : ℝ) * P := by
    exact_mod_cast squarefree_estimate hn hm hsq
  have hcard : s.card = ℓ + 1 := by dsimp [s]; rw [Nat.card_Icc]; omega
  have hP : (P : ℝ) ≤ (((ℓ : ℝ) + 1) * (n : ℝ)) ^ (ℓ + 1) := by
    dsimp only [P]
    rw [Nat.cast_prod, ← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ ↦ by positivity) ?_
    intro a ha
    have haR : (a : ℝ) ≤ (n : ℝ) + (ℓ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp ha).2
    have hℓ : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith [mul_nonneg hℓ (sub_nonneg.mpr h1R)]
  rw [div_le_div_iff₀ (pow_pos hnR _) hnR]
  calc
    (Q : ℝ) * n ≤ (m : ℝ) * Q := by
      rw [mul_comm (Q : ℝ)]
      exact mul_le_mul_of_nonneg_right hnm (by positivity)
    _ ≤ (ℓ.factorial : ℝ) * P := hmul
    _ ≤ (ℓ.factorial : ℝ) * ((((ℓ : ℝ) + 1) * (n : ℝ)) ^ (ℓ + 1)) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by rw [mul_pow, mul_assoc]

theorem squarefree_case : H1 := by
  intro ℓ _ ε hε
  have hlim : Tendsto (fun n : ℕ ↦
      ((ℓ.factorial : ℝ) * ((ℓ : ℝ) + 1) ^ (ℓ + 1)) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_order.mp hlim).2 ε hε] with n hn hb
  rintro ⟨m, hm, hsq⟩
  exact (ratio_bound hn hm hsq).trans_lt hb

theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.iii := by
  intro h₁ h₂ ℓ hℓ
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n ↦ ha.trans_le (by positivity)
  · intro ε hε
    filter_upwards [h₁ ℓ hℓ ε hε, h₂ ℓ hℓ ε hε] with n hn₁ hn₂
    by_cases hs : ∃ m ∈ Finset.Icc n (n + ℓ), Squarefree m
    · exact hn₁ hs
    · exact hn₂ (fun m hm hsq ↦ hs ⟨m, hm, hsq⟩)

end OMA.R_Erdos935_erdos_935_parts_iii_R3
