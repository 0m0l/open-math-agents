import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @Pampasgras
/- Draft reduction of OeisA236511.conjecture.R2.H3.R1.H2.R1.H1.
   (Replace `TargetH1` with `OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1.H1` and add
    `import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1` once PR #325235 merges.) -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1

open scoped Classical

private theorem log_two_lt_seven_tenths : Real.log 2 ≤ (7 / 10 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.exp (7 / 10 : ℝ) ^ 10 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2 : ℝ) ^ 10 < Real.exp 1 ^ 7 := by
    have hpow : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
      pow_lt_pow_left₀ hexp (by norm_num) (by norm_num)
    linarith [show (2 : ℝ) ^ 10 < (2.7182818283 : ℝ) ^ 7 by norm_num]
  by_contra hlt
  push Not at hlt
  have h4 : Real.exp (7 / 10 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 10 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hlt.le 10
  linarith

private theorem totient_five_mul {r : ℕ} (hr : r.Prime) (hr30 : r % 30 = 1) :
    (5 * r).totient = 4 * (r - 1) := by
  have hr2 := hr.two_le
  have hcop : Nat.Coprime 5 r := (Nat.coprime_of_lt_prime (by decide) (by omega) hr).symm
  rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime hr]

private theorem isUnit_c {r c : ℕ} (hr : r.Prime) (hc5 : c % 5 = 3) (hcr : 0 < c % r) :
    IsUnit (c : ZMod (5 * r)) := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  rw [ZMod.isUnit_iff_coprime]
  have h5 : Nat.Coprime c 5 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
  have hr' : Nat.Coprime c r := by
    rw [Nat.coprime_comm]
    exact hr.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
  exact h5.mul_right hr'

private theorem sum_log_prime_powers_le (p N : ℕ) (hp : p.Prime) (hN : 1 ≤ N) :
    ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Real.log_pow]
  have hle : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N := pow_pos hp_pos _
  exact Real.log_le_log hpos (by exact_mod_cast hle)

private theorem sum_union_le_add {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s₁ ∪ s₂, f a ≤ (∑ a ∈ s₁, f a) + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg (fun a _ => hf a)
  linarith

private theorem principal_term_re_ge {r N : ℕ} (hr : r.Prime) (hN : 1 ≤ N)
    (c : ZMod (5 * r)) (hc : IsUnit c) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) - 2 * Real.log (N : ℝ) ≤
      (((1 : DirichletCharacter ℂ (5 * r)) c⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ (5 * r)) n *
          (ArithmeticFunction.vonMangoldt n : ℂ))).re := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hcinv : IsUnit c⁻¹ := isUnit_iff_exists_inv.mpr ⟨c, (mul_comm c⁻¹ c).trans (ZMod.mul_inv_of_unit c hc)⟩
  rw [MulChar.one_apply hcinv, one_mul, Complex.re_sum]
  have hdiff : (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) -
      ∑ n ∈ Finset.Icc 1 N, ((1 : DirichletCharacter ℂ (5 * r)) n *
        (ArithmeticFunction.vonMangoldt n : ℂ)).re =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod (5 * r))),
        ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hu : IsUnit (n : ZMod (5 * r))
    · rw [MulChar.one_apply hu, Complex.one_re, one_mul, sub_self, if_neg (not_not.mpr hu)]
    · rw [MulChar.map_nonunit _ hu, Complex.zero_re, zero_mul, sub_zero, if_pos hu]
  suffices hbound : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod (5 * r))),
      ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (N : ℝ) by linarith
  set S5 := (Finset.Icc 1 (Nat.log 5 N)).image (fun k => 5 ^ k)
  set Sr := (Finset.Icc 1 (Nat.log r N)).image (fun k => r ^ k)
  have hsub : ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod (5 * r)))).filter
      (fun n => IsPrimePow n) ⊆ S5 ∪ Sr := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hnu⟩, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hncop : ¬ Nat.Coprime (p ^ k) (5 * r) := by
      rwa [← ZMod.isUnit_iff_coprime]
    have hdvd5r : p ∣ 5 * r := by
      by_contra hnd
      exact hncop ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k)
    have hlog : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    rcases hp.dvd_mul.mp hdvd5r with h5 | hr'
    · have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      subst hp5
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hlog⟩, rfl⟩)
    · have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hr'
      subst hpr
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hlog⟩, rfl⟩)
  have hsum_eq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod (5 * r))),
      ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod (5 * r)))).filter
        (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    have hnp : ¬ IsPrimePow n := fun hp => hnot (Finset.mem_filter.mpr ⟨hn, hp⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  rw [hsum_eq]
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n) hsub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hle2 := sum_union_le_add S5 Sr (fun n => ArithmeticFunction.vonMangoldt n)
    (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h5_le : ∑ n ∈ S5, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    have hinj : Set.InjOn (fun k => 5 ^ k) (Finset.Icc 1 (Nat.log 5 N)) :=
      fun a _ b _ h => Nat.pow_right_injective (by decide : 2 ≤ 5) h
    rw [Finset.sum_image hinj]
    calc ∑ k ∈ Finset.Icc 1 (Nat.log 5 N), ArithmeticFunction.vonMangoldt (5 ^ k)
        = ∑ k ∈ Finset.Icc 1 (Nat.log 5 N), Real.log (5 : ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
          norm_num
      _ ≤ Real.log (N : ℝ) := sum_log_prime_powers_le 5 N (by decide) hN
  have hr_le : ∑ n ∈ Sr, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    have hinj : Set.InjOn (fun k => r ^ k) (Finset.Icc 1 (Nat.log r N)) :=
      fun a _ b _ h => Nat.pow_right_injective hr.two_le h
    rw [Finset.sum_image hinj]
    calc ∑ k ∈ Finset.Icc 1 (Nat.log r N), ArithmeticFunction.vonMangoldt (r ^ k)
        = ∑ k ∈ Finset.Icc 1 (Nat.log r N), Real.log (r : ℝ) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hr]
      _ ≤ Real.log (N : ℝ) := sum_log_prime_powers_le r N hr hN
  linarith

private theorem card_mod5_two_three_le (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun p => p % 5 = 2 ∨ p % 5 = 3)).card ≤ 2 * (M / 5 + 1) := by
  let f : ℕ → ℕ × ℕ := fun p => (p / 5, p % 5)
  let T : Finset (ℕ × ℕ) := Finset.range (M / 5 + 1) ×ˢ ({2, 3} : Finset ℕ)
  have hmaps : Set.MapsTo f ((Finset.Icc 1 M).filter (fun p => p % 5 = 2 ∨ p % 5 = 3)) (T : Set (ℕ × ℕ)) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, T, Finset.mem_product,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, f] at hp ⊢
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hp.1.2), hp.2⟩
  have hinj : Set.InjOn f ((Finset.Icc 1 M).filter (fun p => p % 5 = 2 ∨ p % 5 = 3)) := by
    intro a _ b _ hab
    simp only [f, Prod.mk.injEq] at hab
    omega
  calc ((Finset.Icc 1 M).filter (fun p => p % 5 = 2 ∨ p % 5 = 3)).card
      ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = (M / 5 + 1) * 2 := by simp [T]
    _ = 2 * (M / 5 + 1) := mul_comm _ _

private theorem sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_add _ _ f hf).trans (add_le_add le_rfl ih)

private theorem psi_sub_theta_mod_le {r c N M : ℕ} (hc5 : c % 5 = 3) (hN : 1 ≤ N)
    (hM : N < (M + 1) ^ 3) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c),
        Real.log (p : ℝ)) ≤
      ((2 * (M / 5 + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := by
  have htheta : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c), Real.log (p : ℝ) =
      ∑ p ∈ ((Finset.Icc 1 N).filter (fun n => n % (5 * r) = c)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt p := by
    have hset : (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c) =
        ((Finset.Icc 1 N).filter (fun n => n % (5 * r) = c)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hset]
    apply Finset.sum_congr rfl
    intro p hp
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  rw [htheta]
  set A := (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c)
  have hdiff : (∑ n ∈ A, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ A.filter Nat.Prime, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ A.filter (fun n => ¬ n.Prime ∧ IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
    have hpart := Finset.sum_filter_add_sum_filter_not A Nat.Prime (fun n => ArithmeticFunction.vonMangoldt n)
    have hnp : ∑ n ∈ A.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ A.filter (fun n => ¬ n.Prime ∧ IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
      · intro n hn hnot
        simp only [Finset.mem_filter] at hn hnot
        have : ¬ IsPrimePow n := fun hpp => hnot ⟨hn.1, hn.2, hpp⟩
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr this
    linarith
  rw [hdiff]
  set Pset := (Finset.Icc 1 M).filter (fun p => p.Prime ∧ (p % 5 = 2 ∨ p % 5 = 3))
  set B := Pset.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
  have hsub : A.filter (fun n => ¬ n.Prime ∧ IsPrimePow n) ⊆ B := by
    intro n hn
    simp only [Finset.mem_filter, A, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hnc⟩, hnp, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 1 := by omega
      subst this; rw [pow_one] at hnp; exact hnp hp
    have hmod5 : p ^ k % 5 = 3 := by
      have h1 : p ^ k % 5 = (p ^ k % (5 * r)) % 5 := (Nat.mod_mul_right_mod (p ^ k) 5 r).symm
      rw [h1, hnc, hc5]
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2' : k = 2 := by omega
      subst hk2'
      have hsq : (p % 5) ^ 2 % 5 = 3 := by
        rw [← Nat.pow_mod, hmod5]
      have hlt5 : p % 5 < 5 := Nat.mod_lt p (by decide)
      interval_cases p % 5 <;> norm_num at hsq
    have hpM : p ≤ M := by
      by_contra hgt
      have h1 : M + 1 ≤ p := by omega
      have h2 : (M + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left h1 3
      have h3 : p ^ 3 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
      omega
    have hp5 : p % 5 = 2 ∨ p % 5 = 3 := by
      have hlt5 : p % 5 < 5 := Nat.mod_lt p (by decide)
      have hpow5 : (p % 5) ^ k % 5 = 3 := by rw [← Nat.pow_mod, hmod5]
      interval_cases hm : p % 5
      · rw [zero_pow (by omega)] at hpow5; norm_num at hpow5
      · rw [one_pow] at hpow5; norm_num at hpow5
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have h4 : 4 ^ k % 5 = 1 ∨ 4 ^ k % 5 = 4 := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · left
            rw [show t + t = 2 * t by omega, pow_mul, Nat.pow_mod]
            norm_num
          · right
            rw [pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod]
            norm_num
        omega
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpM⟩, hp, hp5⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnN⟩, rfl⟩
  have hcard : Pset.card ≤ 2 * (M / 5 + 1) := by
    calc Pset.card
        ≤ ((Finset.Icc 1 M).filter (fun p => p % 5 = 2 ∨ p % 5 = 3)).card := by
          apply Finset.card_le_card
          intro p hp; simp only [Finset.mem_filter, Pset] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
      _ ≤ 2 * (M / 5 + 1) := card_mod5_two_three_le M
  calc ∑ n ∈ A.filter (fun n => ¬ n.Prime ∧ IsPrimePow n), ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ B, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ Pset, ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_sum Pset _ _ (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ Pset, Real.log (N : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hinj : Set.InjOn (fun k => p ^ k) (Finset.Icc 1 (Nat.log p N)) :=
          fun a _ b _ h => Nat.pow_right_injective hprime.two_le h
        rw [Finset.sum_image hinj]
        calc ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k)
            = ∑ k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
              apply Finset.sum_congr rfl
              intro k hk
              have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
              rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
                  ArithmeticFunction.vonMangoldt_apply_prime hprime]
          _ ≤ Real.log (N : ℝ) := sum_log_prime_powers_le p N hprime hN
    _ = (Pset.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (M / 5 + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := by
        have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        have hcast : (Pset.card : ℝ) ≤ ((2 * (M / 5 + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcast hlog0

private theorem exists_cbrt (N : ℕ) : ∃ M : ℕ, M ^ 3 ≤ N ∧ N < (M + 1) ^ 3 := by
  induction N with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨M, h1, h2⟩ := ih
    by_cases h : n + 1 < (M + 1) ^ 3
    · exact ⟨M, by omega, h⟩
    · refine ⟨M + 1, by omega, ?_⟩
      have : (M + 1) ^ 3 < (M + 1 + 1) ^ 3 := by nlinarith
      omega

private theorem exp_margin_nat (k : ℕ) (hk : 27 ≤ k) :
    100 * (119 * k * (k + 5)) ^ 3 ≤ 9 * 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 100 * (119 * (m + 1) * (m + 6)) ^ 3 ≤ 4 * (100 * (119 * m * (m + 5)) ^ 3) := by
      have hlin : 4 * ((m + 1) * (m + 6)) ≤ 5 * (m * (m + 5)) := by nlinarith
      have hcub := Nat.pow_le_pow_left hlin 3
      have h1 : ((m + 1) * (m + 6)) ^ 3 ≤ 4 * (m * (m + 5)) ^ 3 := by
        have ha : (4 * ((m + 1) * (m + 6))) ^ 3 = 64 * ((m + 1) * (m + 6)) ^ 3 := by ring
        have hb : (5 * (m * (m + 5))) ^ 3 = 125 * (m * (m + 5)) ^ 3 := by ring
        omega
      have h2 : 100 * (119 * (m + 1) * (m + 6)) ^ 3 = (100 * 119 ^ 3) * ((m + 1) * (m + 6)) ^ 3 := by ring
      have h3 : 4 * (100 * (119 * m * (m + 5)) ^ 3) = (100 * 119 ^ 3) * (4 * (m * (m + 5)) ^ 3) := by ring
      rw [h2, h3]
      exact Nat.mul_le_mul_left (100 * 119 ^ 3) h1
    calc 100 * (119 * (m + 1) * (m + 6)) ^ 3
        ≤ 4 * (100 * (119 * m * (m + 5)) ^ 3) := hstep
      _ ≤ 4 * (9 * 4 ^ m) := Nat.mul_le_mul_left 4 ih
      _ = 9 * 4 ^ (m + 1) := by ring

/-- Elementary Chebyshev lower bound on ψ(N) for N ≥ 2^25. -/
def H1 : Prop := ∀ N : ℕ, 2 ^ 25 ≤ N →
  (9 / 10 : ℝ) * N ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

/-- Non-principal Dirichlet character sum lower bound mod 5*r for r ≥ 271. -/
def H2 : Prop := ∀ r : ℕ, 271 ≤ r → r.Prime → r % 30 = 1 →
  ∀ c : ℕ, c < 5 * r → c % 5 = 3 → 0 < c % r →
  ∀ N : ℕ, 2 ^ ((r + 8) / 10) / 3 ≤ N → N < 27 * 2 ^ ((r + 8) / 10) →
    -(1 / 10 : ℝ) * N ≤
      (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 r hr271 hr hr30 c hclt hc5 hcr N hNlo hNhi
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hphi : (5 * r).totient = 4 * (r - 1) := totient_five_mul hr hr30
  have hc_unit : IsUnit (c : ZMod (5 * r)) := isUnit_c hr hc5 hcr
  set k := (r + 8) / 10
  have hk27 : 27 ≤ k := by omega
  have h2k27 : 2 ^ 27 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk27
  have hN25 : 2 ^ 25 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  set S := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c)
  set P := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hlogP : Real.log (P : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
  -- Character orthogonality identity
  have horth : ((5 * r).totient : ℝ) *
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n =
      (∑ χ : DirichletCharacter ℂ (5 * r),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
    have hC : ((5 * r).totient : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
          (ArithmeticFunction.vonMangoldt n : ℂ) =
        ∑ χ : DirichletCharacter ℂ (5 * r),
          χ (c : ZMod (5 * r))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      calc ((5 * r).totient : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              (ArithmeticFunction.vonMangoldt n : ℂ)
          = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              ((5 * r).totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
            rw [Finset.mul_sum]
        _ = ∑ n ∈ Finset.Icc 1 N,
              (if (c : ZMod (5 * r)) = (n : ZMod (5 * r)) then ((5 * r).totient : ℂ) else 0) *
                (ArithmeticFunction.vonMangoldt n : ℂ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro n _
            have hiff : n % (5 * r) = c ↔ (c : ZMod (5 * r)) = (n : ZMod (5 * r)) := by
              rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hclt, eq_comm]
            by_cases h1' : n % (5 * r) = c
            · rw [if_pos h1', if_pos (hiff.mp h1')]
            · rw [if_neg h1', if_neg (mt hiff.mpr h1'), zero_mul]
        _ = ∑ n ∈ Finset.Icc 1 N,
              (∑ χ : DirichletCharacter ℂ (5 * r), χ (c : ZMod (5 * r))⁻¹ * χ n) *
                (ArithmeticFunction.vonMangoldt n : ℂ) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc_unit (n : ZMod (5 * r))]
        _ = ∑ n ∈ Finset.Icc 1 N,
              ∑ χ : DirichletCharacter ℂ (5 * r),
                χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro χ _
            ring
        _ = ∑ χ : DirichletCharacter ℂ (5 * r),
              ∑ n ∈ Finset.Icc 1 N,
                χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
            Finset.sum_comm
        _ = ∑ χ : DirichletCharacter ℂ (5 * r),
              χ (c : ZMod (5 * r))⁻¹ *
                ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [← hre]
    simp [Complex.mul_re, Complex.re_sum]
  -- Lower bound on character sum
  have hchar_ge : (8 / 10 : ℝ) * N - 2 * Real.log (N : ℝ) ≤
      (∑ χ : DirichletCharacter ℂ (5 * r),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
    rw [Fintype.sum_eq_add_sum_compl 1, Complex.add_re]
    have hp1 := principal_term_re_ge hr hN1 (c : ZMod (5 * r)) hc_unit
    have hpsi := h1 N hN25
    have hnonp := h2 r hr271 hr hr30 c hclt hc5 hcr N hNlo hNhi
    have hnonp' : -(1 / 10 : ℝ) * N ≤
        (∑ i ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          i (c : ZMod (5 * r))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, i n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
      convert hnonp
    linarith
  -- Bound the error terms: 2 * log N + 4*(r-1) * 2*(M/5 + 1) * log N ≤ (1/10) * N
  obtain ⟨M, hM3, hMN⟩ := exists_cbrt N
  have hlogN_le : Real.log (N : ℝ) ≤ (7 / 10 : ℝ) * ((k + 5 : ℕ) : ℝ) := by
    have hNlt : N < 2 ^ (k + 5) := by
      have : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; ring
      omega
    calc Real.log (N : ℝ) ≤ Real.log ((2 ^ (k + 5) : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hNlt.le)
      _ = ((k + 5 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ ((k + 5 : ℕ) : ℝ) * (7 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left log_two_lt_seven_tenths (Nat.cast_nonneg _)
      _ = (7 / 10 : ℝ) * ((k + 5 : ℕ) : ℝ) := mul_comm _ _
  have herr : 2 * Real.log (N : ℝ) +
      ((4 * (r - 1) : ℕ) : ℝ) * ((2 * (M / 5 + 1) : ℕ) : ℝ) * Real.log (N : ℝ) ≤
      (1 / 10 : ℝ) * N := by
    have hM_ge : 300 ≤ M := by
      by_contra hlt
      have : (M + 1) ^ 3 ≤ 300 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have h2 : 2 + 4 * (r - 1) * (2 * (M / 5 + 1)) ≤ 17 * k * M := by
      have hrk : r - 1 ≤ 10 * k := by omega
      have h5m : 5 * (M / 5) ≤ M := Nat.mul_div_le M 5
      have h1 : 4 * (r - 1) * (2 * (M / 5 + 1)) ≤ 40 * k * (2 * (M / 5) + 2) := by
        have ha : 4 * (r - 1) ≤ 40 * k := by omega
        have hb : 2 * (M / 5 + 1) = 2 * (M / 5) + 2 := by ring
        rw [hb]
        exact Nat.mul_le_mul_right _ ha
      have h3 : 40 * k * (2 * (M / 5) + 2) = 16 * k * (5 * (M / 5)) + 80 * k := by ring
      have h4 : 16 * k * (5 * (M / 5)) ≤ 16 * k * M := Nat.mul_le_mul_left _ h5m
      nlinarith
    have hcoef : (2 + 4 * (r - 1) * (2 * (M / 5 + 1))) * (7 * (k + 5)) ≤ 119 * k * (k + 5) * M := by
      calc (2 + 4 * (r - 1) * (2 * (M / 5 + 1))) * (7 * (k + 5))
          ≤ (17 * k * M) * (7 * (k + 5)) := Nat.mul_le_mul_right _ h2
        _ = 119 * k * (k + 5) * M := by ring
    have h3N : 3 * 2 ^ k ≤ 10 * N := by omega
    have hcube : (119 * k * (k + 5)) ^ 3 ≤ N ^ 2 := by
      have hm := exp_margin_nat k hk27
      have hsq : 9 * 4 ^ k ≤ 100 * N ^ 2 := by
        calc 9 * 4 ^ k = (3 * 2 ^ k) ^ 2 := by
              rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 k, pow_mul]; ring
          _ ≤ (10 * N) ^ 2 := Nat.pow_le_pow_left h3N 2
          _ = 100 * N ^ 2 := by ring
      omega
    have hlin : 119 * k * (k + 5) * M ≤ N := by
      by_contra hgt
      have hlt : N < 119 * k * (k + 5) * M := by omega
      have hlt3 : N ^ 3 < (119 * k * (k + 5) * M) ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
      have hle3 : (119 * k * (k + 5) * M) ^ 3 ≤ N ^ 3 := by
        calc (119 * k * (k + 5) * M) ^ 3 = (119 * k * (k + 5)) ^ 3 * M ^ 3 := by ring
          _ ≤ N ^ 2 * N := Nat.mul_le_mul hcube hM3
          _ = N ^ 3 := by ring
      omega
    have htot_nat : (2 + 4 * (r - 1) * (2 * (M / 5 + 1))) * (7 * (k + 5)) ≤ N := hcoef.trans hlin
    have htot_real : ((2 + 4 * (r - 1) * (2 * (M / 5 + 1)) : ℕ) : ℝ) *
        ((7 * (k + 5) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast htot_nat
    have hpos_c : (0 : ℝ) ≤ (2 : ℝ) + ((4 * (r - 1) : ℕ) : ℝ) * ((2 * (M / 5 + 1) : ℕ) : ℝ) := by
      positivity
    calc 2 * Real.log (N : ℝ) +
          ((4 * (r - 1) : ℕ) : ℝ) * ((2 * (M / 5 + 1) : ℕ) : ℝ) * Real.log (N : ℝ)
        = (2 + ((4 * (r - 1) : ℕ) : ℝ) * ((2 * (M / 5 + 1) : ℕ) : ℝ)) * Real.log (N : ℝ) := by ring
      _ ≤ (2 + ((4 * (r - 1) : ℕ) : ℝ) * ((2 * (M / 5 + 1) : ℕ) : ℝ)) *
            ((7 / 10 : ℝ) * ((k + 5 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hlogN_le hpos_c
      _ = (1 / 10 : ℝ) * (((2 + 4 * (r - 1) * (2 * (M / 5 + 1)) : ℕ) : ℝ) *
            ((7 * (k + 5) : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (1 / 10 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left htot_real (by norm_num)
  -- Combine into log inequality
  have hphi_cast : ((5 * r).totient : ℝ) = ((4 * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hphi
  have hdiff_le := psi_sub_theta_mod_le (r := r) (c := c) (N := N) (M := M) hc5 hN1 hMN
  have hmul_diff : ((4 * (r - 1) : ℕ) : ℝ) *
      ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
          ArithmeticFunction.vonMangoldt n) - Real.log (P : ℝ)) ≤
      ((4 * (r - 1) : ℕ) : ℝ) * ((2 * (M / 5 + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := by
    rw [hlogP, mul_assoc]
    exact mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
  have htheta_ge : (7 / 10 : ℝ) * N ≤ ((4 * (r - 1) : ℕ) : ℝ) * Real.log (P : ℝ) := by
    rw [hphi_cast] at horth
    linarith
  have hlog_ineq : Real.log ((2 ^ N : ℕ) : ℝ) ≤ Real.log ((P ^ (4 * (r - 1)) : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have hmul_log : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * (7 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left log_two_lt_seven_tenths (Nat.cast_nonneg N)
    linarith
  have hreal : ((2 ^ N : ℕ) : ℝ) ≤ ((P ^ (4 * (r - 1)) : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
  exact_mod_cast hreal

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H1_R1
