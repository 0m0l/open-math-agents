import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.Bertrand

-- Credit: @zy32tang
/- A coarse elementary bound suffices in place of a Mertens asymptotic.
   Group the primes above five by blocks of six. Only two residues are
   possible, and the fifth powers of their factors telescope against the
   corresponding positions in the preceding block. A Bertrand prime
   above the window then meets the cutoff. -/
open Finset

namespace Cutoff

noncomputable def mass (n : ℕ) : ℝ :=
  (∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1 - 1 / (p : ℝ)))⁻¹

theorem single (p : ℕ) (hp : 6 < p) :
    ((1 - 1 / (p : ℝ))⁻¹) ^ 5 ≤ (p : ℝ) / ((p : ℝ) - 6) := by
  have h6 : (6 : ℝ) < p := by exact_mod_cast hp
  have hp' : (0 : ℝ) < p := by linarith
  have hlt : 1 / (p : ℝ) < 1 := (div_lt_one hp').mpr (by linarith)
  have hb := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by linarith) 5
  rw [← sub_eq_add_neg, Nat.cast_ofNat] at hb
  rw [inv_pow]
  calc
    _ ≤ (((p : ℝ) - 6) / p)⁻¹ := by
      apply inv_anti₀ (div_pos (sub_pos.mpr h6) hp')
      rw [sub_div, div_self hp'.ne', div_eq_mul_one_div (6 : ℝ)]
      linarith only [hb, show 0 ≤ 1 / (p : ℝ) by positivity]
    _ = _ := inv_div _ _

private theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans h)).mpr h)

theorem mono {n m : ℕ} (h : n ≤ m) : mass n ≤ mass m := by
  unfold mass
  apply inv_anti₀ (prod_pos fun _ hp => factor_pos (mem_filter.mp hp).2)
  apply prod_le_prod_of_subset_of_le_one
  · exact filter_subset_filter _ (Icc_subset_Icc le_rfl h)
  · exact fun _ hp => (factor_pos (mem_filter.mp hp).2).le
  · exact fun _ _ _ => sub_le_self _ (by positivity)

theorem positive (n : ℕ) : 0 < mass n :=
  inv_pos.mpr (prod_pos fun _ hp => factor_pos (mem_filter.mp hp).2)

private noncomputable def blockTerm (p : ℕ) : ℝ := (1 - 1/(p:ℝ))⁻¹

private lemma blockTerm_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ blockTerm p := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have lt : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith : 0 < (p : ℝ))).mpr hp'
  exact (one_le_inv₀ (sub_pos.mpr lt)).mpr (sub_le_self _ (by positivity))

/-- Beyond five every prime is in one of the two residue classes ±1 modulo six. -/
private lemma block_step (n : ℕ) :
    mass (6*(n+1)+5) ≤ blockTerm (6*n+11) * (blockTerm (6*n+7) * mass (6*n+5)) := by
  let P (k : ℕ) := (Icc 2 k).filter Nat.Prime
  let R := insert (6*n+11) (insert (6*n+7) (P (6*n+5)))
  have cover : P (6*(n+1)+5) ⊆ R := by
    intro p hp
    obtain ⟨h, prime⟩ := mem_filter.mp hp
    obtain ⟨lo, hi⟩ := mem_Icc.mp h
    simp only [R, mem_insert]
    by_cases old : p ≤ 6*n+5
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo, old⟩, prime⟩))
    have h₂ : ¬2 ∣ p := by rw [Nat.dvd_prime_two_le prime le_rfl]; omega
    have h₃ : ¬3 ∣ p := by rw [Nat.dvd_prime_two_le prime (by decide)]; omega
    omega
  have lo : 6*n+7 ∉ P (6*n+5) := by
    simp only [P, mem_filter, mem_Icc]
    omega
  have hi : 6*n+11 ∉ insert (6*n+7) (P (6*n+5)) := by
    simp only [P, mem_insert, mem_filter, mem_Icc]
    omega
  have grow : (∏ p ∈ P (6*(n+1)+5), blockTerm p) ≤ ∏ p ∈ R, blockTerm p := by
    apply prod_le_prod_of_subset_of_one_le cover
    · intro p hp
      exact zero_le_one.trans (blockTerm_one (mem_Icc.mp (mem_filter.mp hp).1).1)
    · intro p hp _
      simp only [R, P, mem_insert, mem_filter, mem_Icc] at hp
      exact blockTerm_one (by omega)
  unfold R at grow
  rw [prod_insert hi, prod_insert lo] at grow
  simpa only [blockTerm, P, prod_inv_distrib, mass] using grow

theorem blocks (n : ℕ) : mass (6*n+5) ^ 5 ≤ (mass 5) ^ 5 * (6*(n:ℝ)+1) * (6*(n:ℝ)+5) := by
  induction n with
  | zero =>
    norm_num
    linarith only [pow_pos (positive 5) 5]
  | succ n ih =>
    have next (p : ℕ) (hp : 6 < p) : blockTerm p ^ 5 ≤ (p:ℝ) / ((p:ℝ)-6) := single p hp
    have h₇ : 0 < blockTerm (6*n+7) := zero_lt_one.trans_le (blockTerm_one (by omega))
    have h₁₁ : 0 < blockTerm (6*n+11) := zero_lt_one.trans_le (blockTerm_one (by omega))
    have hm := positive (6*n+5)
    have h₅ := positive 5
    calc
      _ ≤ (blockTerm (6*n+11) * (blockTerm (6*n+7) * mass (6*n+5))) ^ 5 :=
        pow_le_pow_left₀ (positive _).le (block_step n) 5
      _ = blockTerm (6*n+11) ^ 5 * (blockTerm (6*n+7) ^ 5 * mass (6*n+5) ^ 5) := by
        rw [mul_pow, mul_pow]
      _ ≤ ((↑(6*n+11) : ℝ) / ((↑(6*n+11) : ℝ)-6)) *
          (((↑(6*n+7) : ℝ) / ((↑(6*n+7) : ℝ)-6)) * ((mass 5)^5 * (6*n+1) * (6*n+5))) := by
        have h₁ := next (6*n+11) (by omega)
        have h₂ := next (6*n+7) (by omega)
        exact mul_le_mul h₁ (mul_le_mul h₂ ih (by positivity) ((pow_pos h₇ _).le.trans h₂))
          (by positivity) ((pow_pos h₁₁ _).le.trans h₁)
      _ = _ := by
        push_cast
        rw [show 6*(n:ℝ)+11-6 = 6*n+5 by ring, show 6*(n:ℝ)+7-6 = 6*n+1 by ring]
        field_simp
        ring

/-- A prime in a Bertrand interval above the length of the window still
    lies below x. Its Mertens product is bounded by log x. -/
private theorem cutoff_prime (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∃ q : ℕ, q.Prime ∧
      ⌈c * (Real.log (2*(x:ℝ)))^2⌉₊ ≤ q ∧ q ≤ x ∧ mass q ≤ Real.log x := by
  let K := 8*c + 2
  let D := 6*K + 5
  let L := max 1 (max (6*K) ((mass 5)^5 * D^2))
  refine ⟨⌈Real.exp L⌉₊ + 2, ?_⟩
  intro x hx
  have h2 : (2:ℝ) ≤ x := by exact_mod_cast (by omega : 2 ≤ x)
  have xp : (0:ℝ) < x := by linarith
  let X := Real.log x
  have hL : L ≤ X := by
    have h : Real.exp L ≤ (x:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast
      (show ⌈Real.exp L⌉₊ ≤ x by omega))
    exact (Real.le_log_iff_exp_le xp).mpr h
  have h1 : 1 ≤ X := (le_max_left _ _).trans hL
  have hK : 6*K ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hD : (mass 5)^5 * D^2 ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have Xp : 0 < X := by linarith
  have X2 : 1 ≤ X^2 := by nlinarith
  let Y := Real.log (2*(x:ℝ))
  have Yp : 0 < Y := Real.log_pos (by linarith)
  have Yle : Y ≤ 2*X := by
    unfold Y X
    rw [Real.log_mul (by norm_num) xp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) h2]
  let m := ⌈c * Y^2⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨q,hq,large,small⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  have qle : (q:ℝ) ≤ K*X^2 := by
    have small' : (q:ℝ) ≤ 2*m := by exact_mod_cast small
    have ceiling : (m:ℝ) < c*Y^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have sq := pow_le_pow_left₀ Yp.le Yle 2
    unfold K
    linarith only [small', ceiling, mul_le_mul_of_nonneg_left sq hc.le, X2]
  have qx : (q:ℝ) ≤ x := by
    have t : X^3 / 6 ≤ (x:ℝ) := by
      simpa [Nat.factorial, X, Real.exp_log xp] using Real.pow_div_factorial_le_exp X Xp.le 3
    exact qle.trans (by linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg X),t])
  refine ⟨q,hq,large.le,by exact_mod_cast qx,?_⟩
  have h6 : 6*(q:ℝ)+5 ≤ D*X^2 := by
    unfold D
    linarith only [qle,X2]
  have f : mass q ^ 5 ≤ X ^ 5 := by
    calc
      _ ≤ mass (6*q+5) ^ 5 := pow_le_pow_left₀ (positive q).le (mono (by omega)) _
      _ ≤ (mass 5)^5 * (6*(q:ℝ)+1) * (6*(q:ℝ)+5) := blocks q
      _ ≤ (mass 5)^5 * (D*X^2) * (D*X^2) := by
        have := positive 5
        have : 0 < D := by unfold D K; positivity
        gcongr
        linarith only [h6]
      _ = ((mass 5)^5 * D^2) * X^4 := by ring
      _ ≤ X * X^4 := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = X^5 := by ring
  by_contra! bad
  exact (pow_lt_pow_left₀ bad Xp.le (by decide : 5 ≠ 0)).not_ge f

end Cutoff

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1_H1_R1.H2
  intro P z c hc
  obtain ⟨N,hN⟩ := Cutoff.cutoff_prime c hc
  refine ⟨N,?_⟩
  intro x hx
  obtain ⟨q,hq,large,small,bound⟩ := hN x hx
  exact large.trans (Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using small), hq,bound⟩))
