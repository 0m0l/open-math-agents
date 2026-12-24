import OMAReductions.R_oeis_a077766_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Complex.ExponentialBounds

namespace A077766MangoldtSquares

open ArithmeticFunction Finset


private theorem above_next_square {n p q k : ℕ} (hp : 0 < p) (hpq : p < q)
    (hk : 2 ≤ k) (hn : n ^ 2 < p ^ k) : (n + 1) ^ 2 ≤ q ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : p ^ (2 + d) ≤ (p ^ (d + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  have hsmall : n < p ^ (d + 1) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) (hn.trans_le hpow)
  have hd : 0 < p ^ d := by positivity
  calc
    (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    _ ≤ p ^ (2 + d) + 2 * p ^ (d + 1) + p ^ d := by omega
    _ = (p + 1) ^ 2 * p ^ d := by
      rw [pow_add p 2 d, pow_succ p d]
      ring
    _ ≤ q ^ (2 + d) := by
      rw [pow_add q 2 d]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hpq 2) (Nat.pow_le_pow_left hpq.le d)

theorem primePow_interval_unique {n p q k : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hk : 2 ≤ k) (hpn : n ^ 2 < p ^ k) (hpn' : p ^ k < (n + 1) ^ 2)
    (hqn : n ^ 2 < q ^ k) (hqn' : q ^ k < (n + 1) ^ 2) : p = q := by
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (above_next_square hq h hk hqn)) hpn'
  · by_contra! h
    exact (not_lt_of_ge (above_next_square hp h hk hpn)) hqn'


private theorem no_square_between {n a : ℕ}
    (ha : n ^ 2 < a ^ 2) (hb : a ^ 2 < (n + 1) ^ 2) : False := by
  have h₁ : n < a := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp ha
  have h₂ : a < n + 1 := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hb
  omega

theorem nonprime_mangoldt_bound
    (spacing : ∀ {n p q k : ℕ}, 0 < p → 0 < q → 2 ≤ k →
      n^2 < p^k → p^k < (n+1)^2 → n^2 < q^k → q^k < (n+1)^2 → p = q)
    (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ (Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime),
      vonMangoldt m) < 2 * (Real.log ((n : ℝ) + 1)) ^ 2 := by
  classical
  let T := (Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime)
  let S := T.filter IsPrimePow
  let L := Real.log ((n : ℝ) + 1)
  let K := ⌊2 * L / Real.log 2⌋₊
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (Nat.lt_add_of_pos_left hn))
  have hlog₂ : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 ≤ 2 * L / Real.log 2 := by positivity
  have hsum : (∑ m ∈ S, vonMangoldt m) = ∑ m ∈ T, vonMangoldt m := by
    apply Finset.sum_subset (filter_subset _ _)
    intro m hm hms
    have hnpp : ¬ IsPrimePow m := fun hp ↦ hms (Finset.mem_filter.mpr ⟨hm, hp⟩)
    simp [vonMangoldt_apply, hnpp]
  have hmembers (m : S) : (n^2 < (m : ℕ) ∧ (m : ℕ) < (n+1)^2) ∧
      ¬ (m : ℕ).Prime ∧ IsPrimePow (m : ℕ) := by
    have hm := Finset.mem_filter.mp m.property
    have ht := Finset.mem_filter.mp hm.1
    exact ⟨Finset.mem_Ioo.mp ht.1, ht.2, hm.2⟩
  choose p e hp he hpow using fun m : S ↦ (isPrimePow_nat_iff (m : ℕ)).mp (hmembers m).2.2
  have hlow (m : S) : n^2 < (p m)^e m := (hpow m).symm ▸ (hmembers m).1.1
  have hhigh (m : S) : (p m)^e m < (n+1)^2 := (hpow m).symm ▸ (hmembers m).1.2
  have he₃ (m : S) : 3 ≤ e m := by
    by_contra! hex
    have hsplit : e m = 1 ∨ e m = 2 := by have := he m; omega
    rcases hsplit with h₁ | h₂
    · have hpm : p m = (m : ℕ) := by simpa [h₁] using hpow m
      exact (hmembers m).2.1 (hpm ▸ hp m)
    · exact no_square_between (by simpa [h₂] using hlow m) (by simpa [h₂] using hhigh m)
  have hlogpow (m : S) : (e m : ℝ) * Real.log (p m : ℝ) ≤ 2 * L := by
    have hpowpos : (0 : ℝ) < (p m : ℝ)^e m := by
      exact pow_pos (by exact_mod_cast (hp m).pos) _
    have hlt : (p m : ℝ)^e m < ((n : ℝ)+1)^2 := by exact_mod_cast hhigh m
    have hlog := Real.log_le_log hpowpos hlt.le
    rw [Real.log_pow, Real.log_pow] at hlog
    simpa [L] using hlog
  have hek (m : S) : e m ≤ K := by
    apply (Nat.le_floor_iff hratio).2
    apply (le_div_iff₀ hlog₂).2
    have hplog : Real.log 2 ≤ Real.log (p m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (hp m).two_le)
    exact (mul_le_mul_of_nonneg_left hplog (by positivity)).trans (hlogpow m)
  have hwt (m : S) : vonMangoldt (m : ℕ) ≤ (2 / 3) * L := by
    rw [← hpow m, vonMangoldt_apply_pow (he m).ne', vonMangoldt_apply_prime (hp m)]
    have hereal : (3 : ℝ) ≤ e m := by exact_mod_cast he₃ m
    have hplog : 0 ≤ Real.log (p m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (hp m).one_lt.le)
    have hc := (mul_le_mul_of_nonneg_right hereal hplog).trans (hlogpow m)
    linarith
  have hcard : S.card ≤ K := by
    let f : S → ↥(Icc 1 K) := fun m ↦ ⟨e m, Finset.mem_Icc.mpr ⟨he m, hek m⟩⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have heq : e a = e b := congrArg Subtype.val hab
      have hq₁ : n^2 < (p b)^e a := by simpa [heq] using hlow b
      have hq₂ : (p b)^e a < (n+1)^2 := by simpa [heq] using hhigh b
      have hpq := spacing (hp a).pos (hp b).pos (by have := he₃ a; omega)
        (hlow a) (hhigh a) hq₁ hq₂
      apply Subtype.ext
      rw [← hpow a, ← hpow b, heq, hpq]
    simpa using Fintype.card_le_of_injective f hfinj
  have hcardReal : (S.card : ℝ) ≤ 2 * L / Real.log 2 :=
    (show (S.card : ℝ) ≤ K by exact_mod_cast hcard).trans (Nat.floor_le hratio)
  change (∑ m ∈ T, vonMangoldt m) < 2 * L^2
  rw [← hsum]
  calc
    (∑ m ∈ S, vonMangoldt m) ≤ ∑ m ∈ S, (2 / 3) * L :=
      Finset.sum_le_sum fun m hm ↦ hwt ⟨m, hm⟩
    _ = (S.card : ℝ) * ((2 / 3) * L) := by simp [nsmul_eq_mul]
    _ ≤ (2 * L / Real.log 2) * ((2 / 3) * L) :=
      mul_le_mul_of_nonneg_right hcardReal (by positivity)
    _ < 2 * L^2 := by
      have h₂ : (2/3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc
        (2 * L / Real.log 2) * ((2 / 3) * L) =
            (2 / 3 : ℝ) / Real.log 2 * (2 * L^2) := by ring
        _ < 1 * (2 * L^2) := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact (div_lt_one hlog₂).2 h₂
        _ = 2 * L^2 := one_mul _

theorem h2 (n : ℕ) (hn : 500 < n) :
    (∑ m ∈ (Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => ¬ m.Prime),
      vonMangoldt m) < 2 * (Real.log ((n : ℝ) + 1)) ^ 2 :=
  nonprime_mangoldt_bound primePow_interval_unique n (by omega)

end A077766MangoldtSquares


theorem OMA.solution : OMA.R_oeis_a077766_R1_H2_R1.H2 := A077766MangoldtSquares.h2
