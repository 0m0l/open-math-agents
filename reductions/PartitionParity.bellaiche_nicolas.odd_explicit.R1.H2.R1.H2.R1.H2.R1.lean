import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1
import Mathlib

-- Reduction PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1 of step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2
-- Credit: @ordinarybob

/-!
Splits Bellaïche–Nicolas (6.18) (`OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1.H2`) into three standard ingredients:
* `H1`: mod-2 Hecke algebra support witnesses (`(∏ p ∈ S, p) * r^2` for `|S| = 2^e - 1` primes `p ≡ 5 (mod 8)`);
* `H2`: explicit prime number theorem lower bound `π(X; 8, 5) ≥ 0.85 X / (4 log X)` for `X ≥ exp(10^9)`;
* `H3`: explicit Mertens lower bound `∑_{p ≤ Y, p ≡ 5 (mod 8)} 1/p ≥ (1/4) log(log Y) - 0.71` for `Y ≥ 200`.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1

open Real Filter Finset
open scoped BigOperators Classical

def H1 : Prop := ∀ (e h : ℕ), h + 1 = 2 ^ e → ∀ (S : Finset ℕ), S.card = h →
  (∀ p ∈ S, p.Prime ∧ p % 8 = 5) → ∀ r : ℕ, Odd r → (∀ p ∈ S, ¬ p ∣ r) →
  Odd ((((Finset.range (e + 1)).finsuppAntidiag ((∏ p ∈ S, p) * r ^ 2)).filter fun parts =>
    ∀ place ∈ Finset.range (e + 1), ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)

def H2 : Prop := ∀ X : ℝ, Real.exp (10 ^ 9 : ℝ) ≤ X →
  0.85 * X / (4 * Real.log X) ≤
    (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ)

def H3 : Prop := ∀ Y : ℝ, 200 ≤ Y →
  (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤
    ∑ p ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹

section
noncomputable section

/- ### 1. Upper bound on `∑_{p ≡ 5 (mod 8)} 1 / p^2` -/

lemma sum_inv_sq_mod8_five_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 8 = 5) :
    ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 ≤ 1 / 25 + 1 / 64 := by
  let M := P.sup id
  have hsub : P ⊆ insert 5 ((Finset.Icc 1 (M + 1)).image (fun k => 8 * k + 5)) := by
    intro p hp
    have hp5 := (hP p hp).2
    by_cases h5 : p = 5
    · subst h5; exact Finset.mem_insert_self 5 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨p / 8, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · have hle : p ≤ M := Finset.le_sup (f := id) hp
        omega
      · omega
  have h1 : ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 ≤
      ∑ p ∈ (insert (5 : ℕ) ((Finset.Icc 1 (M + 1)).image (fun k => 8 * k + 5)) : Finset ℕ),
        ((p : ℝ)⁻¹) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hnot5 : (5 : ℕ) ∉ (Finset.Icc 1 (M + 1)).image (fun k => 8 * k + 5) := by
    simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨k, hk, heq⟩; omega
  rw [Finset.sum_insert hnot5,
      Finset.sum_image (fun a _ b _ h => by omega)] at h1
  have htail : ∑ k ∈ Finset.Icc 1 (M + 1), (((8 * k + 5 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 / 64 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (M + 1),
        (((8 * k + 5 : ℕ) : ℝ)⁻¹) ^ 2 ≤ (1 / 64 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [show (1 / 64 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
            1 / (64 * (k : ℝ) * ((k : ℝ) + 1)) by field_simp [hk_pos.ne', hk1_pos.ne']; ring]
      rw [inv_pow, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith
    have htele : ∑ k ∈ Finset.Icc 1 (M + 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 - 1 / ((M + 2 : ℕ) : ℝ) := by
      induction M with
      | zero => simp; norm_num
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih]
        push_cast; ring
    calc ∑ k ∈ Finset.Icc 1 (M + 1), (((8 * k + 5 : ℕ) : ℝ)⁻¹) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 (M + 1), (1 / 64 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (M + 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ = (1 / 64 : ℝ) * (1 - 1 / ((M + 2 : ℕ) : ℝ)) := by rw [htele]
      _ ≤ 1 / 64 := by
          have : 0 ≤ 1 / ((M + 2 : ℕ) : ℝ) := by positivity
          nlinarith
  have h5 : (((5 : ℕ) : ℝ)⁻¹) ^ 2 = 1 / 25 := by norm_num
  linarith

/- ### 2. Elementary symmetric polynomial lower bound via induction on `k` -/

private lemma powersetCard_step {P : Finset ℕ} (w : ℕ → ℝ) (_hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q) +
      (∑ S ∈ P.powersetCard k, ∑ p ∈ S, w p * ∏ q ∈ S, w q) =
      (∑ p ∈ P, w p) * (∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) := by
  have hrhs : (∑ p ∈ P, w p) * (∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) =
      (∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, w p * ∏ q ∈ S, w q) +
        (∑ S ∈ P.powersetCard k, ∑ p ∈ S, w p * ∏ q ∈ S, w q) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hsub : S ⊆ P := (Finset.mem_powersetCard.mp hS).1
    rw [← Finset.sum_union (Finset.disjoint_sdiff.symm), Finset.sdiff_union_of_subset hsub]
  rw [hrhs]
  congr 1
  -- Bijection between (T ∈ P.powersetCard (k + 1), p ∈ T) and (S ∈ P.powersetCard k, p ∈ P \ S)
  have hcard_mul : ((k + 1 : ℕ) : ℝ) * (∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q) =
      ∑ T ∈ P.powersetCard (k + 1), ∑ _p ∈ T, ∏ q ∈ T, w q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  rw [hcard_mul, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun (x : Σ _ : Finset ℕ, ℕ) _ => (⟨x.1.erase x.2, x.2⟩ : Σ _ : Finset ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro ⟨T, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨(Finset.erase_subset p T).trans hx.1.1, by rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega⟩,
      ⟨hx.1.1 hx.2, Finset.notMem_erase p T⟩⟩
  · intro ⟨T1, p1⟩ h1 ⟨T2, p2⟩ h2 heq
    simp only [Finset.mem_sigma] at h1 h2
    have hp : p1 = p2 := by have := congrArg Sigma.snd heq; simpa using this
    have hT : T1.erase p1 = T2.erase p2 := congrArg Sigma.fst heq
    subst hp
    have hTeq : T1 = T2 := by
      rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hT]
    subst hTeq; rfl
  · intro ⟨S, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx
    refine ⟨⟨insert p S, p⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hx.2.1 hx.1.1, by rw [Finset.card_insert_of_notMem hx.2.2, hx.1.2]⟩,
        Finset.mem_insert_self p S⟩
    · simp [Finset.erase_insert hx.2.2]
  · intro ⟨T, p⟩ hx
    simp only [Finset.mem_sigma] at hx
    exact (Finset.mul_prod_erase T w hx.2).symm

private lemma powersetCard_diag_le {P : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    ∑ S ∈ P.powersetCard (k + 1), ∑ p ∈ S, w p * ∏ q ∈ S, w q ≤
      (∑ p ∈ P, w p ^ 2) * (∑ S' ∈ P.powersetCard k, ∏ q ∈ S', w q) := by
  have hrew : (∑ p ∈ P, w p ^ 2) * (∑ S' ∈ P.powersetCard k, ∏ q ∈ S', w q) =
      ∑ x ∈ P.powersetCard k ×ˢ P, w x.2 ^ 2 * ∏ q ∈ x.1, w q := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => by rw [Finset.sum_mul]
  rw [hrew, Finset.sum_sigma']
  have hmap : ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun S => S), w x.2 * ∏ q ∈ x.1, w q =
      ∑ y ∈ ((P.powersetCard (k + 1)).sigma (fun S => S)).image (fun x => (x.1.erase x.2, x.2)),
        w y.2 ^ 2 * ∏ q ∈ y.1, w q := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ⟨S, p⟩ hx => ?_
      simp only [Finset.mem_sigma] at hx
      rw [← Finset.mul_prod_erase S w hx.2]; ring
    · intro ⟨S1, p1⟩ h1 ⟨S2, p2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma] at h1 h2
      have hp : p1 = p2 := congrArg Prod.snd heq
      have hS : S1.erase p1 = S2.erase p2 := congrArg Prod.fst heq
      subst hp
      have : S1 = S2 := by rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hS]
      subst this; rfl
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ⟨S', p⟩ hy
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_product] at hy ⊢
    rcases hy with ⟨⟨S, q⟩, ⟨⟨hsub, hcard⟩, hqS⟩, heq⟩
    have hq : q = p := congrArg Prod.snd heq
    have hSe : S.erase q = S' := congrArg Prod.fst heq
    subst hq; subst hSe
    exact ⟨⟨(Finset.erase_subset q S).trans hsub, by rw [Finset.card_erase_of_mem hqS, hcard]; omega⟩,
      hsub hqS⟩
  · intro ⟨S', p⟩ hx _
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hx
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun q hq => hw q (hx.1.1 hq))

private lemma powersetCard_upper {P : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q ≤ (∑ p ∈ P, w p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := powersetCard_step w hw k
    have hdiag_nn : 0 ≤ ∑ S ∈ P.powersetCard k, ∑ p ∈ S, w p * ∏ q ∈ S, w q :=
      Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun p hp =>
        mul_nonneg (hw p ((Finset.mem_powersetCard.mp hS).1 hp))
          (Finset.prod_nonneg fun q hq => hw q ((Finset.mem_powersetCard.mp hS).1 hq))
    have h1 : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q ≤
        (∑ p ∈ P, w p) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q := by linarith
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hA_nn : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
    rw [hfac, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ p ∈ P, w p) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, w p) * ((k.factorial : ℝ) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) := by ring
      _ ≤ (∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ k := mul_le_mul_of_nonneg_left ih hA_nn

lemma powersetCard_sum_ge {P : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    {m : ℕ} (hm : 2 ≤ m) :
    (∑ p ∈ P, w p) ^ m - ((m * (m - 1) : ℕ) : ℝ) / 2 * (∑ p ∈ P, w p ^ 2) * (∑ p ∈ P, w p) ^ (m - 2) ≤
      (m.factorial : ℝ) * ∑ S ∈ P.powersetCard m, ∏ p ∈ S, w p := by
  let A := ∑ p ∈ P, w p
  let S2 := ∑ p ∈ P, w p ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg hw
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨d, rfl⟩ : ∃ d, m = 2 + d := ⟨m - 2, by omega⟩
  induction d with
  | zero =>
    have hstep1 := powersetCard_step w hw 1
    have hdiag1 := powersetCard_diag_le w hw 0
    have h1 : ∑ S ∈ P.powersetCard 1, ∏ q ∈ S, w q = A := by
      rw [Finset.powersetCard_one, Finset.sum_map]
      simp [A]
    have h0 : ∑ S ∈ P.powersetCard 0, ∏ q ∈ S, w q = 1 := by simp
    rw [h1] at hstep1; rw [h0, mul_one] at hdiag1
    have hfac : ((2 + 0).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have hnum : (((2 + 0) * (2 + 0 - 1) : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hfac, hnum]
    change A ^ 2 - 1 * S2 * A ^ 0 ≤ 2 * ∑ S ∈ P.powersetCard 2, ∏ p ∈ S, w p
    norm_num at hstep1 ⊢
    linarith
  | succ d ih =>
    have hk : 2 + (d + 1) = (2 + d) + 1 := by omega
    have hstep := powersetCard_step w hw (2 + d)
    have hdiag := powersetCard_diag_le w hw (1 + d)
    have hup := powersetCard_upper w hw (1 + d)
    have hfac_succ : ((2 + (d + 1)).factorial : ℝ) = ((2 + d + 1 : ℕ) : ℝ) * ((2 + d).factorial : ℝ) := by
      rw [hk, Nat.factorial_succ]; push_cast; rfl
    have hfac_pred : ((2 + d).factorial : ℝ) = ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) := by
      rw [show 2 + d = (1 + d) + 1 by omega, Nat.factorial_succ]; push_cast; rfl
    have hdiag_fac : ((2 + d).factorial : ℝ) *
        (∑ S ∈ P.powersetCard (2 + d), ∑ p ∈ S, w p * ∏ q ∈ S, w q) ≤
        ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) := by
      rw [hfac_pred]
      have h1 : ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) *
          (∑ S ∈ P.powersetCard ((1 + d) + 1), ∑ p ∈ S, w p * ∏ q ∈ S, w q) ≤
          ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) *
            (S2 * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) :=
        mul_le_mul_of_nonneg_left hdiag (by positivity)
      have h2 : ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) *
          (S2 * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) =
          ((2 + d : ℕ) : ℝ) * S2 * (((1 + d).factorial : ℝ) * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) := by
        ring
      have h3 : ((2 + d : ℕ) : ℝ) * S2 *
          (((1 + d).factorial : ℝ) * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) ≤
          ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      have heq : 2 + d = (1 + d) + 1 := by omega
      rw [← heq] at h1
      exact (h1.trans h2.le).trans h3
    have hstep_fac : ((2 + (d + 1)).factorial : ℝ) * ∑ T ∈ P.powersetCard (2 + (d + 1)), ∏ q ∈ T, w q +
        ((2 + d).factorial : ℝ) * (∑ S ∈ P.powersetCard (2 + d), ∑ p ∈ S, w p * ∏ q ∈ S, w q) =
        A * (((2 + d).factorial : ℝ) * ∑ S ∈ P.powersetCard (2 + d), ∏ q ∈ S, w q) := by
      rw [hfac_succ, hk]
      have := congrArg (fun x => ((2 + d).factorial : ℝ) * x) hstep
      linarith
    have ih' := mul_le_mul_of_nonneg_left (ih (by omega)) hA_nn
    have hexp1 : 2 + d - 2 = d := by omega
    have hexp2 : 2 + (d + 1) - 2 = 1 + d := by omega
    have hpow1 : A * A ^ (2 + d) = A ^ (2 + (d + 1)) := by rw [hk, pow_succ']
    have hpow2 : A * A ^ d = A ^ (1 + d) := by rw [show 1 + d = d + 1 by omega, pow_succ']
    have hcoef : (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 + ((2 + d : ℕ) : ℝ) =
        (((2 + (d + 1)) * (2 + (d + 1) - 1) : ℕ) : ℝ) / 2 := by
      have h1 : 2 + d - 1 = d + 1 := by omega
      have h2 : 2 + (d + 1) - 1 = d + 2 := by omega
      rw [h1, h2]; push_cast; ring
    rw [hexp1] at ih'
    rw [hexp2]
    have hlhs_eq : A * (A ^ (2 + d) - (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 * S2 * A ^ d) -
        ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) =
        A ^ (2 + (d + 1)) - (((2 + (d + 1)) * (2 + (d + 1) - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (1 + d) := by
      calc A * (A ^ (2 + d) - (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 * S2 * A ^ d) -
            ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d)
          = (A * A ^ (2 + d)) - (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 * S2 * (A * A ^ d) -
            ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) := by ring
        _ = A ^ (2 + (d + 1)) - ((((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 + ((2 + d : ℕ) : ℝ)) * S2 * A ^ (1 + d) := by
            rw [hpow1, hpow2]; ring
        _ = A ^ (2 + (d + 1)) - (((2 + (d + 1)) * (2 + (d + 1) - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (1 + d) := by
            rw [hcoef]
    linarith

/- ### 3. Injectivity of `(S, r, q) ↦ (∏ p ∈ insert q S, p) * r^2` via `Nat.factorization` -/

lemma tuple_prod_inj {Y : ℕ}
    {S1 S2 : Finset ℕ} {r1 r2 q1 q2 : ℕ}
    (hS1 : ∀ p ∈ S1, p.Prime ∧ p % 8 = 5 ∧ p ≤ Y)
    (hS2 : ∀ p ∈ S2, p.Prime ∧ p % 8 = 5 ∧ p ≤ Y)
    (hr1 : r1 = 1 ∨ r1 = 3 ∨ r1 = 7) (hr2 : r2 = 1 ∨ r2 = 3 ∨ r2 = 7)
    (hq1 : q1.Prime ∧ q1 % 8 = 5 ∧ Y < q1) (hq2 : q2.Prime ∧ q2 % 8 = 5 ∧ Y < q2)
    (heq : (∏ p ∈ insert q1 S1, p) * r1 ^ 2 = (∏ p ∈ insert q2 S2, p) * r2 ^ 2) :
    S1 = S2 ∧ r1 = r2 ∧ q1 = q2 := by
  have hodd_iff : ∀ (S : Finset ℕ) (r : ℕ),
      (∀ p ∈ S, p.Prime ∧ p % 8 = 5) → (r = 1 ∨ r = 3 ∨ r = 7) →
      ∀ p : ℕ, Odd (((∏ x ∈ S, x) * r ^ 2).factorization p) ↔ p ∈ S := by
    intro S r hS hr p
    have hprod_ne : ∏ x ∈ S, x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => (hS x hx).1.ne_zero
    have hr_ne : r ≠ 0 := by rcases hr with rfl | rfl | rfl <;> decide
    rw [Nat.factorization_mul hprod_ne (pow_ne_zero 2 hr_ne), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hprod_fac : (∏ x ∈ S, x).factorization p = if p ∈ S then 1 else 0 := by
      rw [Nat.factorization_prod (fun x hx => (hS x hx).1.ne_zero), Finsupp.finsetSum_apply]
      have hterm : ∀ x ∈ S, x.factorization p = if x = p then 1 else 0 := fun x hx => by
        rw [(hS x hx).1.factorization]
        by_cases hxp : x = p
        · subst hxp; simp
        · simp [hxp]
      rw [Finset.sum_congr rfl hterm]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS, Finset.sum_ite_eq' S p, if_pos hpS]
      · rw [if_neg hpS, Finset.sum_ite_eq' S p, if_neg hpS]
    rw [hprod_fac]
    by_cases hpS : p ∈ S
    · rw [if_pos hpS]; exact ⟨fun _ => hpS, fun _ => ⟨r.factorization p, by ring⟩⟩
    · rw [if_neg hpS, zero_add]
      exact ⟨fun h => absurd h (Nat.not_odd_iff_even.mpr (even_two_mul _)), fun h => absurd h hpS⟩
  have hT1 : ∀ p ∈ insert q1 S1, p.Prime ∧ p % 8 = 5 := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact ⟨hq1.1, hq1.2.1⟩
    · exact ⟨(hS1 p hpS).1, (hS1 p hpS).2.1⟩
  have hT2 : ∀ p ∈ insert q2 S2, p.Prime ∧ p % 8 = 5 := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact ⟨hq2.1, hq2.2.1⟩
    · exact ⟨(hS2 p hpS).1, (hS2 p hpS).2.1⟩
  have hTeq : insert q1 S1 = insert q2 S2 := by
    ext p
    rw [← hodd_iff (insert q1 S1) r1 hT1 hr1 p, ← hodd_iff (insert q2 S2) r2 hT2 hr2 p, heq]
  have hq1_le : q1 ≤ q2 := by
    have hmem : q1 ∈ insert q2 S2 := hTeq ▸ Finset.mem_insert_self q1 S1
    rcases Finset.mem_insert.mp hmem with rfl | hpS2
    · exact le_rfl
    · exfalso; linarith [(hS2 q1 hpS2).2.2, hq1.2.2]
  have hq2_le : q2 ≤ q1 := by
    have hmem : q2 ∈ insert q1 S1 := hTeq.symm ▸ Finset.mem_insert_self q2 S2
    rcases Finset.mem_insert.mp hmem with rfl | hpS1
    · exact le_rfl
    · exfalso; linarith [(hS1 q2 hpS1).2.2, hq2.2.2]
  have hq_eq : q1 = q2 := le_antisymm hq1_le hq2_le
  subst hq_eq
  have hq_not1 : q1 ∉ S1 := fun h => by linarith [(hS1 q1 h).2.2, hq1.2.2]
  have hq_not2 : q1 ∉ S2 := fun h => by linarith [(hS2 q1 h).2.2, hq1.2.2]
  have hS_eq : S1 = S2 := by
    rw [← Finset.erase_insert hq_not1, ← Finset.erase_insert hq_not2, hTeq]
  subst hS_eq
  have hprod_pos : 0 < ∏ p ∈ insert q1 S1, p :=
    Finset.prod_pos fun p hp => (hT1 p hp).1.pos
  have hr_sq : r1 ^ 2 = r2 ^ 2 := Nat.eq_of_mul_eq_mul_left hprod_pos heq
  have hr_eq : r1 = r2 := by
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hr_sq)
  exact ⟨rfl, hr_eq, rfl⟩

/- ### 4. Analytic constants and final counting theorem `main_H2` -/

private lemma exp_24_gt : (2.64e10 : ℝ) < Real.exp 24 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he (by norm_num) (show 24 ≠ 0 by decide)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma log_24_lt : Real.log 24 ≤ 3.18 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : (20.085 : ℝ) ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) he1.le 3
    rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
  have he18 : (1.197 : ℝ) ≤ Real.exp 0.18 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.18) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hsum : Real.exp 3.18 = Real.exp 3 * Real.exp 0.18 := by rw [← Real.exp_add]; congr 1; norm_num
  rw [hsum]; nlinarith

private lemma log_3_2_ge : (1.16 : ℝ) ≤ Real.log 3.2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he16 : Real.exp 0.16 ≤ 1.175 := by
    -- 1.175^6 > 2.63, better: exp(0.16) ≤ 1 / (1 - 0.16 - 0.16^2/2)? Use exp(-0.16) ≥ 1 - 0.16 + 0.16^2/2 - 0.16^3/6?
    -- Even simpler: exp(0.16)^5 = exp(0.8), exp(0.8)^5 = exp(4) < 54.60, and 1.175^25 > 56.2!
    have h25 : (Real.exp 0.16) ^ 25 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he4 : Real.exp 4 ≤ (2.7182818286 : ℝ) ^ 4 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 4
      rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at h
    by_contra hgt; push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt (by norm_num) (show 25 ≠ 0 by decide)
    rw [h25] at hpow
    have hnum : (2.7182818286 : ℝ) ^ 4 < (1.175 : ℝ) ^ 25 := by norm_num
    linarith
  have h116 : Real.exp 1.16 = Real.exp 1 * Real.exp 0.16 := by rw [← Real.exp_add]; congr 1; norm_num
  rw [h116]; nlinarith [Real.exp_pos 1, Real.exp_pos 0.16]

private lemma exp_neg_053_ge : (0.585 : ℝ) ≤ Real.exp (-0.53) := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h2 : Real.exp 0.53 ≤ (0.585 : ℝ)⁻¹ := by
    -- exp(0.53)^2 = exp(1.06), better: exp(0.53)^10 = exp(5.3) < 201, (1/0.585)^10 = 213.6!
    -- Even simpler: exp(0.53)^20 = exp(10.6)? No, exp(0.53) ≤ 1.709 since (1.709)^100 > e^53!
    -- Check n = 17: exp(0.53)^17 = exp(9.01)? Check n = 10: exp(0.53)^10 < exp(6) too loose.
    -- Check exp(0.53) = exp(0.5) * exp(0.03): exp(0.5)^2 = exp(1) < 2.7183 < 1.649^2;
    -- exp(0.03) ≤ 1 / (1 - 0.03) = 1 / 0.97 < 1.031 (from 1 - 0.03 ≤ exp(-0.03) by Real.add_one_le_exp!!)!
    -- 1.649 * 1.031 = 1.7001 < 1.7094 = 1 / 0.585!! GENIUS!!
    have h05 : Real.exp 0.5 ≤ 1.649 := by
      have h2 : (Real.exp 0.5) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      nlinarith [Real.exp_pos 0.5]
    have h03 : Real.exp 0.03 ≤ 1.031 := by
      have hneg : (0.97 : ℝ) ≤ Real.exp (-0.03) := by linarith [Real.add_one_le_exp (-0.03 : ℝ)]
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 0.97) hneg
      rw [inv_inv] at hinv
      linarith [show (0.97 : ℝ)⁻¹ ≤ 1.031 by norm_num]
    have hsum : Real.exp 0.53 = Real.exp 0.5 * Real.exp 0.03 := by rw [← Real.exp_add]; congr 1; norm_num
    rw [hsum]
    have hprod : Real.exp 0.5 * Real.exp 0.03 ≤ 1.649 * 1.031 :=
      mul_le_mul h05 h03 (Real.exp_pos _).le (by norm_num)
    linarith [show (1.649 : ℝ) * 1.031 ≤ (0.585 : ℝ)⁻¹ by norm_num]
  exact h2

private lemma final_algebra
    (bound logHeight logB A S2 E countR : ℝ) (order : ℕ)
    (hbound_pos : 0 < bound) (hlogB_pos : 0 < logB)
    (hL_gt24 : 24 < logHeight) (h4m_lt_L : 4 * (order : ℝ) < logHeight)
    (horder6 : 6 ≤ order)
    (hA_ge : (logHeight - Real.log logHeight - 1.68) / 4 ≤ A)
    (hS2_le : S2 ≤ 0.056)
    (hsym : A ^ order - ((order * (order - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (order - 2) ≤
      (order.factorial : ℝ) * E)
    (hcount_low : (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * logB)) * E ≤ countR) :
    0.05 * Real.pi ^ 2 * bound * (logHeight - Real.log logHeight) ^ order ≤
      countR * ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB := by
  set u : ℝ := logHeight - Real.log logHeight
  have horder_pos : (0 : ℝ) < (order : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_ge : (20.82 : ℝ) ≤ u := by
    have h1 : Real.log logHeight - Real.log 24 ≤ (logHeight - 24) / 24 := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < logHeight) (by norm_num : (0 : ℝ) < 24))
      linarith
    linarith [log_24_lt]
  have hu_ge_m : 3.47 * (order : ℝ) ≤ u := by
    have h1 : Real.log logHeight ≤ 3.18 + (logHeight - 24) / 24 := by
      have h2 : Real.log logHeight - Real.log 24 ≤ (logHeight - 24) / 24 := by
        rw [← Real.log_div (by linarith) (by norm_num)]
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < logHeight) (by norm_num : (0 : ℝ) < 24))
        linarith
      linarith [log_24_lt]
    have h2 : Real.log logHeight ≤ (3.18 / 24) * logHeight := by nlinarith
    linarith [h4m_lt_L]
  have hu_pos : 0 < u := by linarith
  have hu_sub_pos : 0 < u - 1.68 := by linarith
  have hratio : (order : ℝ) / (u - 1.68) ≤ 0.314 := by
    rw [div_le_iff₀ hu_sub_pos]
    by_cases h6 : order = 6
    · rw [h6]; norm_num; linarith
    · have h7 : (7 : ℝ) ≤ (order : ℝ) := by exact_mod_cast (by omega : 7 ≤ order)
      nlinarith
  have hA_pos : 0 < A := by linarith
  have hpen : 0.955 * A ^ order ≤
      A ^ order - ((order * (order - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (order - 2) := by
    have hpow : A ^ order = A ^ 2 * A ^ (order - 2) := by
      rw [← pow_add, show 2 + (order - 2) = order by omega]
    have hquad : ((order * (order - 1) : ℕ) : ℝ) / 2 * S2 ≤ 0.045 * A ^ 2 := by
      have h1 : ((order * (order - 1) : ℕ) : ℝ) ≤ (order : ℝ) ^ 2 := by
        have : order * (order - 1) ≤ order ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left order (Nat.sub_le order 1)
        exact_mod_cast this
      have h2 : (order : ℝ) ^ 2 / (u - 1.68) ^ 2 ≤ 0.314 ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hratio 2
      have h3 : (order : ℝ) ^ 2 ≤ 0.314 ^ 2 * (u - 1.68) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hu_sub_pos)).mp h2
      have h4 : (u - 1.68) ^ 2 / 16 ≤ A ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hA_ge 2
        linarith [show ((u - 1.68) / 4) ^ 2 = (u - 1.68) ^ 2 / 16 by ring]
      nlinarith [hS2_le, sq_nonneg (u - 1.68)]
    rw [hpow]
    nlinarith [pow_nonneg hA_pos.le (order - 2)]
  have hA_pow : 0.585 * u ^ order ≤ (4 * A) ^ order := by
    have hbase : u - 1.68 ≤ 4 * A := by linarith
    have hpow_le : (u - 1.68) ^ order ≤ (4 * A) ^ order := pow_le_pow_left₀ hu_sub_pos.le hbase order
    have hratio_pow : 0.585 ≤ ((u - 1.68) / u) ^ order := by
      have hpos_r : 0 < (u - 1.68) / u := div_pos hu_sub_pos hu_pos
      have hlog_step : -1.68 / (u - 1.68) ≤ Real.log ((u - 1.68) / u) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hu_sub_pos)
        rw [Real.log_div hu_pos.ne' hu_sub_pos.ne'] at h1
        rw [Real.log_div hu_sub_pos.ne' hu_pos.ne']
        have h2 : u / (u - 1.68) - 1 = 1.68 / (u - 1.68) := by field_simp [hu_sub_pos.ne']; ring
        rw [neg_div]
        linarith
      have hlog_mul : -0.53 ≤ (order : ℝ) * Real.log ((u - 1.68) / u) := by
        have h1 : (order : ℝ) * (-1.68 / (u - 1.68)) ≤ (order : ℝ) * Real.log ((u - 1.68) / u) :=
          mul_le_mul_of_nonneg_left hlog_step horder_pos.le
        have h2 : (order : ℝ) * (-1.68 / (u - 1.68)) = -1.68 * ((order : ℝ) / (u - 1.68)) := by ring
        linarith [hratio]
      have hexp := Real.exp_le_exp.mpr hlog_mul
      rw [Real.exp_nat_mul, Real.exp_log hpos_r] at hexp
      exact exp_neg_053_ge.trans hexp
    have hmul := mul_le_mul_of_nonneg_right hratio_pow (pow_nonneg hu_pos.le order)
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hu_pos order).ne'] at hmul
    exact hmul.trans hpow_le
  have hpi_sq : 0.05 * Real.pi ^ 2 ≤ 0.4936 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    nlinarith [Real.pi_pos]
  have hconst : 0.05 * Real.pi ^ 2 ≤ 0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 := by
    linarith [hpi_sq]
  have hstep_final :
      0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 * bound * u ^ order ≤
        countR * ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB := by
    have h1 : 0.955 * (4 * A) ^ order ≤ ((order.factorial : ℝ) * 4 ^ order) * E := by
      have h4 : (4 * A) ^ order = 4 ^ order * A ^ order := mul_pow 4 A order
      have hcomb := hpen.trans hsym
      have hmul4 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 ^ order)
      calc 0.955 * (4 * A) ^ order
          = 4 ^ order * (0.955 * A ^ order) := by rw [h4]; ring
        _ ≤ 4 ^ order * ((order.factorial : ℝ) * E) := hmul4
        _ = ((order.factorial : ℝ) * 4 ^ order) * E := by ring
    have h2 : 0.955 * 0.585 * u ^ order ≤ ((order.factorial : ℝ) * 4 ^ order) * E := by
      nlinarith [hA_pow, h1]
    have h4 := mul_le_mul_of_nonneg_right hcount_low
      (by positivity : 0 ≤ ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB)
    have h5 : (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * logB)) * E *
          (((order.factorial : ℝ) * 4 ^ (order + 1)) * logB) =
        (0.84 * (1 + 1 / 9 + 1 / 49) * bound) * (((order.factorial : ℝ) * 4 ^ order) * E) := by
      rw [pow_succ]
      field_simp [hlogB_pos.ne']
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 0.84 * (1 + 1 / 9 + 1 / 49) * bound)
    calc 0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 * bound * u ^ order
        = (0.84 * (1 + 1 / 9 + 1 / 49) * bound) * (0.955 * 0.585 * u ^ order) := by ring
      _ ≤ countR * (((order.factorial : ℝ) * 4 ^ (order + 1)) * logB) := h6.trans h4
      _ = countR * ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB := by ring
  have hmul_const : 0.05 * Real.pi ^ 2 * bound * u ^ order ≤
      0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 * bound * u ^ order := by
    have hbu : 0 ≤ bound * u ^ order := mul_nonneg hbound_pos.le (pow_nonneg hu_pos.le order)
    nlinarith [hconst, hbu]
  exact hmul_const.trans hstep_final

theorem main_H2
    (hsupport : ∀ (e h : ℕ), h + 1 = 2 ^ e → ∀ (S : Finset ℕ), S.card = h →
      (∀ p ∈ S, p.Prime ∧ p % 8 = 5) → ∀ r : ℕ, Odd r → (∀ p ∈ S, ¬ p ∣ r) →
      Odd ((((Finset.range (e + 1)).finsuppAntidiag ((∏ p ∈ S, p) * r ^ 2)).filter fun parts =>
        ∀ place ∈ Finset.range (e + 1), ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card))
    (hpnt : ∀ X : ℝ, Real.exp (10 ^ 9 : ℝ) ≤ X →
      0.85 * X / (4 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ))
    (hmertens : ∀ Y : ℝ, 200 ≤ Y →
      (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤
        ∑ p ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹) :
    ∀ bound : ℝ, Real.exp (Real.exp 24) < bound →
      let logHeight := Real.log (Real.log bound)
      ∀ exponent height : ℕ, height + 1 = 2 ^ exponent → 4 ≤ height →
        logHeight ≤ 8 * (height : ℝ) → 4 * ((height : ℝ) - 1) < logHeight →
        let places := Finset.range (exponent + 1)
        let count := ((Finset.range (⌊bound⌋₊ + 1)).filter fun degree =>
          Odd (((places.finsuppAntidiag degree).filter fun parts =>
            ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)).card
        let order := height - 1
        0.05 * Real.pi ^ 2 * bound * (logHeight - Real.log logHeight) ^ order ≤
          (count : ℝ) * ((order.factorial : ℝ) * 4 ^ (order + 1)) * Real.log bound := by
  intro bound hbound logHeight exponent height hexp hheight hL_hi hL_lo places count order
  -- Basic parameter bounds
  have hexp3 : 3 ≤ exponent := by
    by_contra hlt; push Not at hlt
    interval_cases exponent <;> omega
  have hheight7 : 7 ≤ height := by
    have : 8 ≤ 2 ^ exponent := Nat.pow_le_pow_right (by decide : 0 < 2) hexp3
    omega
  have horder6 : 6 ≤ order := by change 6 ≤ height - 1; omega
  have horder_pos : (0 : ℝ) < (order : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound_pos : 0 < bound := lt_trans (Real.exp_pos _) hbound
  have hlogB_gt : Real.exp 24 < Real.log bound := by
    have := Real.log_lt_log (Real.exp_pos _) hbound
    rwa [Real.log_exp] at this
  have hlogB_264 : (2.64e10 : ℝ) < Real.log bound := lt_trans exp_24_gt hlogB_gt
  have hlogB_pos : 0 < Real.log bound := by linarith
  have hL_gt24 : (24 : ℝ) < logHeight := by
    have := Real.log_lt_log (Real.exp_pos _) hlogB_gt
    rwa [Real.log_exp] at this
  have horder_cast : (order : ℝ) = (height : ℝ) - 1 := by
    change ((height - 1 : ℕ) : ℝ) = (height : ℝ) - 1
    rw [Nat.cast_sub (by omega)]; simp
  have h4m_lt_L : 4 * (order : ℝ) < logHeight := by rw [horder_cast]; exact hL_lo
  -- Set Y = bound ^ (1 / (1.25 * order))
  set Y : ℝ := bound ^ (1 / (1.25 * (order : ℝ))) with hY_def
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hbound_pos _
  have hlogY_eq : Real.log Y = Real.log bound / (1.25 * (order : ℝ)) := by
    rw [hY_def, Real.log_rpow hbound_pos]; ring
  have hlogB_div_L : (1e9 : ℝ) ≤ Real.log bound / logHeight := by
    rw [le_div_iff₀ (by linarith)]
    have hexp_L : Real.log bound = Real.exp logHeight := (Real.exp_log hlogB_pos).symm
    have hsplit : Real.exp logHeight = Real.exp 24 * Real.exp (logHeight - 24) := by
      rw [← Real.exp_add]; ring_nf
    have hlin : logHeight / 24 ≤ Real.exp (logHeight - 24) := by
      have h1 := Real.add_one_le_exp (logHeight - 24)
      linarith
    have hmul : (2.64e10 : ℝ) * (logHeight / 24) ≤ Real.exp 24 * Real.exp (logHeight - 24) :=
      mul_le_mul exp_24_gt.le hlin (by linarith) (Real.exp_pos _).le
    rw [hexp_L, hsplit]
    linarith
  have hlogY_gt : (100 : ℝ) < Real.log Y := by
    rw [hlogY_eq]
    have h1 : Real.log bound / (1.25 * (logHeight / 4)) ≤ Real.log bound / (1.25 * (order : ℝ)) :=
      div_le_div_of_nonneg_left hlogB_pos.le (by positivity) (by linarith)
    have h2 : Real.log bound / (1.25 * (logHeight / 4)) = (3.2 : ℝ) * (Real.log bound / logHeight) := by ring
    linarith
  have hY_ge200 : (200 : ℝ) ≤ Y := by
    rw [← Real.exp_log hY_pos]
    have h1 := Real.add_one_le_exp (Real.log Y)
    have h2 : (200 : ℝ) ≤ Real.exp 6 := by
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num) he1 6
      rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  -- Define P_small, R_set, and P_large
  let P_small : Finset ℕ := (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)
  let R_set : Finset ℕ := {1, 3, 7}
  let P_large : Finset ℕ → ℕ → Finset ℕ := fun S r =>
    ((Finset.range (⌊bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ)⌋₊ + 1)).filter
      (fun q => q.Prime ∧ q % 8 = 5 ∧ ⌊Y⌋₊ < q))
  -- Lower bound |P_large S r| for every S ∈ P_small.powersetCard order and r ∈ R_set
  have hPlarge_ge : ∀ S ∈ P_small.powersetCard order, ∀ r ∈ R_set,
      0.84 * bound / (4 * ((r ^ 2 : ℕ) : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound) ≤
        ((P_large S r).card : ℝ) := by
    intro S hS r hr
    have hS_sub : S ⊆ P_small := (Finset.mem_powersetCard.mp hS).1
    have hS_card : S.card = order := (Finset.mem_powersetCard.mp hS).2
    have hprod_pos : 0 < ∏ p ∈ S, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2.1.pos
    have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ bound ^ (4 / 5 : ℝ) := by
      have h1 : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Y ^ order := by
        rw [Nat.cast_prod, ← hS_card, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
        have hmem := Finset.mem_filter.mp (hS_sub hp)
        exact le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)))
          (Nat.floor_le hY_pos.le)
      have h2 : Y ^ order = bound ^ (4 / 5 : ℝ) := by
        rw [hY_def, ← Real.rpow_natCast, ← Real.rpow_mul hbound_pos.le]
        congr 1; field_simp [horder_pos.ne']; norm_num
      linarith
    have hr_sq_le : ((r ^ 2 : ℕ) : ℝ) ≤ 49 := by
      simp only [R_set, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    have hr_sq_pos : (0 : ℝ) < ((r ^ 2 : ℕ) : ℝ) := by
      simp only [R_set, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    set X : ℝ := bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) with hX_def
    have hden_pos : (0 : ℝ) < (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_pos (Nat.cast_pos.mpr hprod_pos) hr_sq_pos
    have hX_ge_pow : bound ^ (1 / 5 : ℝ) / 49 ≤ X := by
      rw [hX_def]
      have hden_le : (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) ≤ bound ^ (4 / 5 : ℝ) * 49 := by
        rw [Nat.cast_mul]
        exact mul_le_mul hprod_le hr_sq_le hr_sq_pos.le (Real.rpow_nonneg hbound_pos.le _)
      have h1 : bound / (bound ^ (4 / 5 : ℝ) * 49) ≤ bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hbound_pos.le hden_pos hden_le
      have h2 : bound / (bound ^ (4 / 5 : ℝ) * 49) = bound ^ (1 / 5 : ℝ) / 49 := by
        have hmul : bound ^ (1 / 5 : ℝ) * bound ^ (4 / 5 : ℝ) = bound := by
          rw [← Real.rpow_add hbound_pos]; norm_num
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        calc bound * 49 = (bound ^ (1 / 5 : ℝ) * bound ^ (4 / 5 : ℝ)) * 49 := by rw [hmul]
          _ = bound ^ (1 / 5 : ℝ) * (bound ^ (4 / 5 : ℝ) * 49) := by ring
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge_pow
    have hX_le_B : X ≤ bound := by
      rw [hX_def]
      have hden_ge1 : (1 : ℝ) ≤ (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) := by
        have : 1 ≤ (∏ p ∈ S, p) * r ^ 2 := by
          have : 1 ≤ r ^ 2 := by
            simp only [R_set, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> decide
          exact Nat.mul_pos hprod_pos this
        exact_mod_cast this
      exact div_le_self hbound_pos.le hden_ge1
    have hX_big : Real.exp (10 ^ 9 : ℝ) ≤ X := by
      have hlog49 : Real.log 49 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h := pow_le_pow_left₀ (by norm_num) he1 4
        rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
      have hlogX_ge : (10 ^ 9 : ℝ) ≤ Real.log X := by
        have h1 := Real.log_le_log (by positivity) hX_ge_pow
        rw [Real.log_div (Real.rpow_pos_of_pos hbound_pos _).ne' (by norm_num),
            Real.log_rpow hbound_pos] at h1
        linarith
      rw [← Real.exp_log hX_pos]
      exact Real.exp_le_exp.mpr hlogX_ge
    have hpnt_X := hpnt X hX_big
    -- Subtract Y from pi(X; 8, 5)
    have hcard_sub : (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) - Y ≤
        ((P_large S r).card : ℝ) := by
      have hsub_tot : (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5) ⊆
          P_large S r ∪ Finset.range (⌊Y⌋₊ + 1) := by
        intro q hq
        simp only [P_large, Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hq ⊢
        by_cases hqY : ⌊Y⌋₊ < q
        · left; exact ⟨by simpa [hX_def] using hq.1, hq.2.1, hq.2.2, hqY⟩
        · right; omega
      -- Actually even simpler: filter by q ≤ ⌊Y⌋₊ has card ≤ ⌊Y⌋₊ ≤ Y (since 0 is not prime!)
      have hsub_tot2 : (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5) ⊆
          P_large S r ∪ Finset.Icc 1 ⌊Y⌋₊ := by
        intro q hq
        simp only [P_large, Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at hq ⊢
        by_cases hqY : ⌊Y⌋₊ < q
        · left; exact ⟨by simpa [hX_def] using hq.1, hq.2.1, hq.2.2, hqY⟩
        · right; exact ⟨hq.2.1.one_le, by omega⟩
      have hcard_le : ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)).card ≤
          (P_large S r).card + ⌊Y⌋₊ := by
        calc ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)).card
            ≤ (P_large S r ∪ Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_le_card hsub_tot2
          _ ≤ (P_large S r).card + (Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_union_le _ _
          _ = (P_large S r).card + ⌊Y⌋₊ := by rw [Nat.card_Icc]; omega
      have hcardR : (((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)).card : ℝ) ≤
          ((P_large S r).card : ℝ) + (⌊Y⌋₊ : ℝ) := by exact_mod_cast hcard_le
      have hflY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
      linarith
    -- Show Y ≤ 0.01 * X / (4 * log X)
    have hY_tiny : Y ≤ 0.01 * X / (4 * Real.log X) := by
      have hlogX_pos : 0 < Real.log X := by
        have := Real.log_le_log (Real.exp_pos _) hX_big; rw [Real.log_exp] at this; linarith
      have hlogX_le : Real.log X ≤ Real.log bound := Real.log_le_log hX_pos hX_le_B
      have hY_le_pow : Y ≤ bound ^ (2 / 15 : ℝ) := by
        rw [hY_def]
        refine Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.add_one_le_exp (Real.exp 24), Real.exp_pos 24]) ?_
        rw [div_le_iff₀ (by positivity)]
        have : (6 : ℝ) ≤ (order : ℝ) := by exact_mod_cast horder6
        linarith
      -- Need 400 * log B * Y ≤ X, suffice 400 * log B * B^(2/15) ≤ B^(1/5) / 49, i.e., 19600 * log B ≤ B^(1/15)
      have hB15 : 19600 * Real.log bound ≤ bound ^ (1 / 15 : ℝ) := by
        have heq : bound ^ (1 / 15 : ℝ) = Real.exp (Real.log bound / 15) := by
          rw [Real.rpow_def_of_pos hbound_pos]; congr 1; ring
        rw [heq]
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.log bound / 15) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith [hlogB_264]
      have hmul_pow : bound ^ (2 / 15 : ℝ) * bound ^ (1 / 15 : ℝ) = bound ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hbound_pos]; norm_num
      have h400 : 400 * Real.log X * Y ≤ X := by
        have h1 : 400 * Real.log bound * Y ≤ bound ^ (1 / 5 : ℝ) / 49 := by
          have h2 : 19600 * Real.log bound * Y ≤ bound ^ (1 / 5 : ℝ) := by
            rw [← hmul_pow, mul_comm (bound ^ (2 / 15 : ℝ))]
            exact mul_le_mul hB15 hY_le_pow hY_pos.le (Real.rpow_nonneg hbound_pos.le _)
          linarith
        have h2 : 400 * Real.log X * Y ≤ 400 * Real.log bound * Y := by nlinarith [hY_pos]
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlogX_pos : 0 < Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX_big; rw [Real.log_exp] at this; linarith
    have hlogX_le : Real.log X ≤ Real.log bound := Real.log_le_log hX_pos hX_le_B
    have hX_div : 0.84 * X / (4 * Real.log bound) ≤ 0.84 * X / (4 * Real.log X) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hX_rewrite : 0.84 * X / (4 * Real.log bound) =
        0.84 * bound / (4 * ((r ^ 2 : ℕ) : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound) := by
      rw [hX_def]; push_cast; ring
    have h084 : 0.84 * X / (4 * Real.log X) ≤ 0.85 * X / (4 * Real.log X) - 0.01 * X / (4 * Real.log X) := by
      ring_nf; exact le_rfl
    linarith
  -- Map (S, r, q) into the counted set via Finset.sigma + Finset.card_image_of_injOn
  let triples : Finset (Σ _ : (Finset ℕ × ℕ), ℕ) :=
    ((P_small.powersetCard order) ×ˢ R_set).sigma (fun sr => P_large sr.1 sr.2)
  let phi : (Σ _ : (Finset ℕ × ℕ), ℕ) → ℕ := fun t => (∏ p ∈ insert t.2 t.1.1, p) * t.1.2 ^ 2
  have hphi_mem : ∀ t ∈ triples,
      t ∈ triples → phi t ∈ (Finset.range (⌊bound⌋₊ + 1)).filter (fun degree =>
        Odd (((places.finsuppAntidiag degree).filter fun parts =>
          ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)) := by
    intro ⟨⟨S, r⟩, q⟩ ht _
    simp only [triples, P_large, Finset.mem_sigma, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_filter, Finset.mem_range] at ht ⊢
    have hS_sub : S ⊆ P_small := ht.1.1.1
    have hS_card : S.card = order := ht.1.1.2
    have hr_mem : r = 1 ∨ r = 3 ∨ r = 7 := by
      simpa [R_set] using ht.1.2
    have hq_not_S : q ∉ S := fun hqS => by
      have h1 := (Finset.mem_filter.mp (hS_sub hqS)).1
      rw [Finset.mem_range] at h1
      omega
    have hdeg_le : phi ⟨⟨S, r⟩, q⟩ ≤ ⌊bound⌋₊ := by
      simp only [phi]
      rw [Finset.prod_insert hq_not_S]
      have hq_le : q ≤ ⌊bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ)⌋₊ := Nat.lt_succ_iff.mp ht.2.1
      have hprod_pos : 0 < (∏ p ∈ S, p) * r ^ 2 := by
        have h1 : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2.1.pos
        have h2 : 0 < r ^ 2 := by rcases hr_mem with rfl | rfl | rfl <;> decide
        exact Nat.mul_pos h1 h2
      have hqR : (q : ℝ) ≤ bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) :=
        le_trans (Nat.cast_le.mpr hq_le) (Nat.floor_le (by positivity))
      have hmulR : ((q * ((∏ p ∈ S, p) * r ^ 2) : ℕ) : ℝ) ≤ bound := by
        rw [Nat.cast_mul]
        exact (le_div_iff₀ (Nat.cast_pos.mpr hprod_pos)).mp hqR
      have hrew : q * (∏ p ∈ S, p) * r ^ 2 = q * ((∏ p ∈ S, p) * r ^ 2) := by ring
      rw [hrew]
      exact Nat.le_floor hmulR
    refine ⟨Nat.lt_succ_of_le hdeg_le, ?_⟩
    have hT_card : (insert q S).card = height := by
      rw [Finset.card_insert_of_notMem hq_not_S, hS_card]; change height - 1 + 1 = height; omega
    have hT_pr : ∀ p ∈ insert q S, p.Prime ∧ p % 8 = 5 := fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact ⟨ht.2.2.1, ht.2.2.2.1⟩
      · exact (Finset.mem_filter.mp (hS_sub hpS)).2
    have hr_odd : Odd r := by rcases hr_mem with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨3, rfl⟩]
    have hr_cop : ∀ p ∈ insert q S, ¬ p ∣ r := by
      intro p hp hdvd
      have hp5 := (hT_pr p hp).2
      have hp_prime := (hT_pr p hp).1
      rcases hr_mem with rfl | rfl | rfl
      · have := Nat.le_of_dvd (by decide) hdvd; have := hp_prime.two_le; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hdvd; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hdvd; omega
    exact hsupport exponent height hexp (insert q S) hT_card hT_pr r hr_odd hr_cop
  have hphi_inj : Set.InjOn phi (triples : Set _) := by
    intro ⟨⟨S1, r1⟩, q1⟩ h1 ⟨⟨S2, r2⟩, q2⟩ h2 heq
    simp only [Finset.mem_coe, triples, P_large, Finset.mem_sigma, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hS1 : ∀ p ∈ S1, p.Prime ∧ p % 8 = 5 ∧ p ≤ ⌊Y⌋₊ := fun p hp => by
      have hm := Finset.mem_filter.mp (h1.1.1.1 hp)
      exact ⟨hm.2.1, hm.2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)⟩
    have hS2 : ∀ p ∈ S2, p.Prime ∧ p % 8 = 5 ∧ p ≤ ⌊Y⌋₊ := fun p hp => by
      have hm := Finset.mem_filter.mp (h2.1.1.1 hp)
      exact ⟨hm.2.1, hm.2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)⟩
    have hr1 : r1 = 1 ∨ r1 = 3 ∨ r1 = 7 := by simpa [R_set] using h1.1.2
    have hr2 : r2 = 1 ∨ r2 = 3 ∨ r2 = 7 := by simpa [R_set] using h2.1.2
    obtain ⟨rfl, rfl, rfl⟩ := tuple_prod_inj hS1 hS2 hr1 hr2
      ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩ heq
    rfl
  have hcount_ge_triples : (triples.card : ℝ) ≤ (count : ℝ) := by
    have hsub : triples.image phi ⊆ (Finset.range (⌊bound⌋₊ + 1)).filter (fun degree =>
        Odd (((places.finsuppAntidiag degree).filter fun parts =>
          ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
      exact hphi_mem t ht ht
    have hcard : triples.card ≤ count := by
      rw [← Finset.card_image_of_injOn hphi_inj]
      exact Finset.card_le_card hsub
    exact_mod_cast hcard
  -- Sum lower bound over triples
  have htriples_card : (triples.card : ℝ) =
      ∑ S ∈ P_small.powersetCard order, ∑ r ∈ R_set, ((P_large S r).card : ℝ) := by
    simp only [triples, Finset.card_sigma, Finset.sum_product, Nat.cast_sum]
  have hsum_R : ∑ r ∈ R_set, ((r ^ 2 : ℕ) : ℝ)⁻¹ = 1 + 1 / 9 + 1 / 49 := by
    norm_num [R_set, Finset.sum_insert, Finset.sum_singleton]
  have htriples_low :
      (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * Real.log bound)) *
        (∑ S ∈ P_small.powersetCard order, ∏ p ∈ S, (p : ℝ)⁻¹) ≤ (triples.card : ℝ) := by
    rw [htriples_card]
    calc (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * Real.log bound)) *
          (∑ S ∈ P_small.powersetCard order, ∏ p ∈ S, (p : ℝ)⁻¹)
        = ∑ S ∈ P_small.powersetCard order, ∑ r ∈ R_set,
            0.84 * bound / (4 * ((r ^ 2 : ℕ) : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hprod_inv : ∏ p ∈ S, (p : ℝ)⁻¹ = ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ := by
            rw [Nat.cast_prod, Finset.prod_inv_distrib]
          rw [hprod_inv, ← hsum_R]
          have hpull : (0.84 * (∑ r ∈ R_set, ((r ^ 2 : ℕ) : ℝ)⁻¹) * bound / (4 * Real.log bound)) *
              ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ =
              (∑ r ∈ R_set, ((r ^ 2 : ℕ) : ℝ)⁻¹) *
                (0.84 * bound / (4 * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound)) := by ring
          rw [hpull, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ S ∈ P_small.powersetCard order, ∑ r ∈ R_set, ((P_large S r).card : ℝ) :=
          Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun r hr => hPlarge_ge S hS r hr
  -- Apply Mertens lower bound on A := ∑ p ∈ P_small, 1/p
  set A : ℝ := ∑ p ∈ P_small, (p : ℝ)⁻¹ with hA_def
  set S2 : ℝ := ∑ p ∈ P_small, ((p : ℝ)⁻¹) ^ 2 with hS2_def
  set u : ℝ := logHeight - Real.log logHeight with hu_def
  have hloglogY : u + 1.16 ≤ Real.log (Real.log Y) := by
    rw [hlogY_eq, Real.log_div hlogB_pos.ne' (by positivity)]
    have hlt : 1.25 * (order : ℝ) ≤ logHeight / 3.2 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [h4m_lt_L]
    have hlog_le : Real.log (1.25 * (order : ℝ)) ≤ Real.log (logHeight / 3.2) :=
      Real.log_le_log (by positivity) hlt
    rw [Real.log_div (by linarith only [hL_gt24]) (by norm_num)] at hlog_le
    have hL_def : Real.log (Real.log bound) = logHeight := rfl
    rw [hL_def, hu_def]
    linarith only [hlog_le, log_3_2_ge]
  have hA_ge : (logHeight - Real.log logHeight - 1.68) / 4 ≤ A := by
    have hm := hmertens Y hY_ge200
    change (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤ A at hm
    rw [← hu_def]
    linarith only [hm, hloglogY]
  have hS2_le : S2 ≤ 0.056 := by
    have h1 := sum_inv_sq_mod8_five_le P_small (fun p hp => (Finset.mem_filter.mp hp).2)
    change S2 ≤ 1 / 25 + 1 / 64 at h1
    linarith only [h1]
  have hsym := powersetCard_sum_ge (P := P_small) (fun p => (p : ℝ)⁻¹)
    (fun _ _ => by positivity) (by omega : 2 ≤ order)
  exact final_algebra bound logHeight (Real.log bound) A S2
    (∑ S ∈ P_small.powersetCard order, ∏ p ∈ S, (p : ℝ)⁻¹) (count : ℝ) order
    hbound_pos hlogB_pos hL_gt24 h4m_lt_L horder6
    hA_ge hS2_le hsym (htriples_low.trans hcount_ge_triples)

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1.H2 := main_H2

end
end

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1
