import OMAReductions.R_OeisA196698_conjecture_2_R1

-- Step OeisA196698.conjecture_2.R1.H1: hypothesis H1 of reduction OeisA196698.conjecture_2.R1
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/108560 (factorial shift by @astrobiopunk)

namespace OMA.A196698Edges

private def period (m : ℕ) : ℕ := (2 * (3 : ℕ) ^ m + 2).factorial

/-- Every positive seed exponent has the required period modulo a seed prime divisor. -/
private theorem shifted_pow {m t p e : ℕ} (hp : p.Prime)
    (hbound : p ≤ 2 * (3 : ℕ) ^ m + 2) (he : 0 < e) :
    (3 : ℕ) ^ (e + t * period m) ≡ 3 ^ e [MOD p] := by
  by_cases hthree : p = 3
  · subst p
    have hleft : (3 : ℕ) ^ (e + t * period m) ≡ 0 [MOD 3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
    have hright : (3 : ℕ) ^ e ≡ 0 [MOD 3] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ (by omega))
    exact hleft.trans hright.symm
  · have hcop : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr fun h =>
        hthree ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)).symm
    have htot : p.totient ∣ period m :=
      Nat.dvd_factorial (Nat.totient_pos.mpr hp.pos) ((Nat.totient_le p).trans hbound)
    obtain ⟨j, hj⟩ := dvd_mul_of_dvd_right htot t
    rw [hj, pow_add, pow_mul]
    simpa using ((Nat.ModEq.pow_totient hcop).pow j).mul_left ((3 : ℕ) ^ e)

private theorem transfer {m n k e : ℕ} (hm : 2 ≤ m) (hmn : m < n) (hk : k < n)
    (he : e < m)
    (cong : ∀ p : ℕ, p.Prime → p ≤ 2 * (3 : ℕ) ^ m + 2 →
      ((3 : ℕ) ^ n ≡ 3 ^ m [MOD p]) ∧ ((3 : ℕ) ^ k ≡ 3 ^ e [MOD p])) :
    (¬ ((3 : ℕ) ^ n + 3 ^ k + 1).Prime ∧ ¬ ((3 : ℕ) ^ n + 3 ^ k - 1).Prime) ∧
    (¬ ((3 : ℕ) ^ n - 3 ^ k + 1).Prime ∧ ¬ ((3 : ℕ) ^ n - 3 ^ k - 1).Prime) := by
  have hmstep : (3 : ℕ) ^ m = 3 ^ (m - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hnstep : (3 : ℕ) ^ n = 3 ^ (n - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hmpos : 3 ≤ (3 : ℕ) ^ (m - 1) := by
    calc
      3 = (3 : ℕ) ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hepow : (3 : ℕ) ^ e ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hkpow : (3 : ℕ) ^ k ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmnpow : (3 : ℕ) ^ m ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hepos : 0 < (3 : ℕ) ^ e := by positivity
  have hkpos : 0 < (3 : ℕ) ^ k := by positivity
  have hseedDiff : 1 ≤ (3 : ℕ) ^ m - 3 ^ e :=
    Nat.sub_pos_of_lt (by omega)
  have hrowDiff : 1 ≤ (3 : ℕ) ^ n - 3 ^ k :=
    Nat.sub_pos_of_lt (by omega)
  have proper {small large : ℕ} (hsmall : (3 : ℕ) ^ m - 3 ^ e - 1 ≤ small)
      (hupper : small ≤ (3 : ℕ) ^ m + 3 ^ e + 1)
      (hlarge : (3 : ℕ) ^ n - 3 ^ k - 1 ≤ large)
      (hcong : ∀ p : ℕ, p.Prime → p ≤ 2 * (3 : ℕ) ^ m + 2 → large ≡ small [MOD p]) :
      ¬ large.Prime := by
    have hs : 1 < small := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : small ≠ 1)
    have hps : p ≤ small := Nat.le_of_dvd (by omega) hpd
    have hpl : p < large := by omega
    have hpd' : p ∣ large := Nat.modEq_zero_iff_dvd.mp
      ((hcong p hp (by omega)).trans (Nat.modEq_zero_iff_dvd.mpr hpd))
    exact fun hl => Nat.prime_def_lt'.mp hl |>.2 p hp.two_le hpl hpd'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine proper (small := (3 : ℕ) ^ m + 3 ^ e + 1) (by omega) (by omega) (by omega) ?_
    intro p hp hpbound
    obtain ⟨hn, hk⟩ := cong p hp hpbound
    exact (hn.add hk).add_right 1
  · refine proper (small := (3 : ℕ) ^ m + 3 ^ e - 1) (by omega) (by omega) (by omega) ?_
    intro p hp hpbound
    obtain ⟨hn, hk⟩ := cong p hp hpbound
    exact (hn.add hk).sub_right (by omega) (by omega)
  · refine proper (small := (3 : ℕ) ^ m - 3 ^ e + 1) (by omega) (by omega) (by omega) ?_
    intro p hp hpbound
    obtain ⟨hn, hk⟩ := cong p hp hpbound
    exact (hn.sub (by omega) (by omega) hk).add_right 1
  · refine proper (small := (3 : ℕ) ^ m - 3 ^ e - 1) (by omega) (by omega) (by omega) ?_
    intro p hp hpbound
    obtain ⟨hn, hk⟩ := cong p hp hpbound
    exact (hn.sub (by omega) (by omega) hk).sub_right hrowDiff hseedDiff

end OMA.A196698Edges

open OMA.A196698Edges in
theorem OMA.solution : OMA.R_OeisA196698_conjecture_2_R1.H1 := by
  intro m t hm ht
  let shift := t * period m
  let n := m + shift
  change ∀ k < n, (k < m ∨ n < k + m) → _
  intro k hk hedge
  have hshift : 0 < shift := Nat.mul_pos ht (Nat.factorial_pos _)
  have hmn : m < n := by dsimp only [n]; omega
  rcases hedge with hlow | hhigh
  · apply transfer hm hmn hk hlow
    intro p hp hpbound
    exact ⟨shifted_pow hp hpbound (by omega), Nat.ModEq.rfl⟩
  · let e := k - shift
    have hepos : 0 < e := by dsimp only [e, n] at *; omega
    have helow : e < m := by dsimp only [e, n] at *; omega
    have heq : k = e + shift := by dsimp only [e]; omega
    apply transfer hm hmn hk helow
    intro p hp hpbound
    refine ⟨shifted_pow hp hpbound (by omega), ?_⟩
    rw [heq]
    exact shifted_pow hp hpbound hepos
