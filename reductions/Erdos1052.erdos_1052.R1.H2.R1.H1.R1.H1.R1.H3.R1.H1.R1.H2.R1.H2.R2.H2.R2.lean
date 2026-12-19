import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Defs

/-!
Split the middle binary-exponent branch with repeated odd prime 3 in two.
If neither 5 nor 11 divides the number, remove the forced separate prime
components 17 and 41 feeding 7. Graham's successor-chain inequality bounds
the remaining product by its Mersenne leaves and its leaves with successor
of the form 2^i 3^j. Seven missing pairs in the geometric rectangle reduce
the latter product bound to 100/71. The combined bound contradicts the
unitary balance for a binary exponent at least eight.

The successor-chain calculation follows Graham and uses the Lean formulation
in Left to Solve PR 75374. Prime memberships and supplier uniqueness use the
merged ancestor's product facts, and the donor primes use the exponent-764
ancestor's divisibility lemmas.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H2_R2

open Finset
open scoped BigOperators Classical

/-- The middle branch when 5 occurs as a simple odd prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) →
    5 ∣ n → padicValNat 2 n ≤ A

/-- The middle branch when 11 occurs and 5 is absent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^padicValNat 2 n+1 ∧
      ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3) → Q.card ≤ 8) →
    ¬ 5 ∣ n → 11 ∣ n → padicValNat 2 n ≤ A

section

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_three_pow one_add_pow_dvd_of_odd_mul)

private theorem dvd_two_pow_of_odd_mul {a d : ℕ} (hmod : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  simpa only [Nat.add_comm 1] using (one_add_pow_dvd_of_odd_mul (z := 2) hmod)

private theorem dvd_41_3_764 : 41 ∣ 1 + 3 ^ 764 := by
  have h : 41 ∣ 1 + 3 ^ 4 := by norm_num
  exact h.trans (one_add_pow_dvd_of_odd_mul (by norm_num : 764 % (2 * 4) = 4))

private theorem A_pos {p : ℕ} (hp : 2 ≤ p) : 0 < ((p : ℚ) + 1) / p := by
  have hp' : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)

  exact div_pos (by linarith) hp'

private theorem A_le_G {p : ℕ} (h : 2 ≤ p) : ((p : ℚ) + 1) / p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h

  apply div_le_div_of_nonneg_left <;> linarith

private theorem steps_down {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p+1) : r < p := by
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two hr2
  by_contra! hge
  have heq : r = p := by omega
  rw [heq] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd)

private theorem G_step {p r : ℕ} (hr : 2 ≤ r) (hlt : r < p) (hd : r ∣ p+1) :
    ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (((r : ℚ) + 1) / ((r : ℚ) - 1)) / (((r : ℚ) + 1) / r) := by
  obtain ⟨k,hk⟩ := hd
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
    omega
  have hb : 2*r ≤ p+1 := by nlinarith
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hp' : (r : ℚ) < p := by exact_mod_cast hlt
  have hb' : 2*(r : ℚ) ≤ p+1 := by exact_mod_cast hb
  rw [le_div_iff₀ (A_pos hr)]

  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem path_cap
    (S L : Finset ℕ) (A F : ℕ → ℚ) (f : ℕ → ℕ)
    (hL : L ⊆ S)
    (hA : ∀ p ∈ S, 0 < A p)
    (hAF : ∀ p ∈ S, A p ≤ F p)
    (hmem : ∀ p ∈ S \ L, f p ∈ S)
    (hinj : Set.InjOn f (↑(S \ L) : Set ℕ))
    (hstep : ∀ p ∈ S \ L, F p ≤ F (f p) / A (f p)) :
    (∏ p ∈ S, A p) ≤ ∏ p ∈ L, F p := by
  have hF (p : ℕ) (hp : p ∈ S) : 0 < F p := (hA p hp).trans_le (hAF p hp)
  have hD : ∀ p ∈ S \ L, 0 < F p :=
    fun p hp => hF p (Finset.mem_sdiff.mp hp).1
  have hI : (S \ L).image f ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hmem p hp
  have hratio (p : ℕ) (hp : p ∈ S) : 1 ≤ F p / A p := by
    apply (le_div_iff₀ (hA p hp)).2
    simpa using hAF p hp
  have hprod : (∏ p ∈ S \ L, F p) ≤ (∏ p ∈ S, F p) / ∏ p ∈ S, A p := calc
    (∏ p ∈ S \ L, F p) ≤ ∏ p ∈ S \ L, F (f p) / A (f p) :=
      Finset.prod_le_prod (fun p hp => (hD p hp).le) hstep
    _ = ∏ q ∈ (S \ L).image f, F q / A q :=
      (Finset.prod_image (f := fun p => F p / A p) hinj).symm
    _ ≤ ∏ p ∈ S, F p / A p :=
      Finset.prod_le_prod_of_subset_of_one_le hI
        (fun p hp => zero_le_one.trans (hratio p (hI hp))) (fun p hp _ => hratio p hp)
    _ = _ := Finset.prod_div_distrib ..
  have hcancel := (le_div_iff₀ (Finset.prod_pos hA)).mp hprod
  rw [← Finset.prod_sdiff hL (f := F)] at hcancel
  exact le_of_mul_le_mul_left hcancel (Finset.prod_pos hD)


namespace OrdinaryMersenne

private theorem F_pos {p : ℕ} (hp : 3 ≤ p) : 0 < ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have h : (3 : ℚ) ≤ p := by exact_mod_cast hp

  exact div_pos (by positivity) (by linarith)


private theorem tail_range (k : ℕ) :
    (∏ j ∈ Finset.range k, (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) j) ≤
      (32/31) * ((128 * (2 : ℚ)^k - 4) / (128 * 2^k)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ht : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have hd : 0 < 128 * (2 : ℚ)^k - 2 := by linarith
    rw [Finset.prod_range_succ, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) k by

      exact div_nonneg (by positivity) hd.le)).trans


    field_simp
    nlinarith

theorem tail_cap (T : Finset ℕ)
    (hT : ∀ p ∈ T, ∃ j, p+1 = 2^(j+7)) : (∏ p ∈ T, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ 32/31 := by
  classical
  let idx (p : ℕ) := if hp : p ∈ T then (hT p hp).choose else 0
  have hidx (p) (hp : p ∈ T) : p+1 = 2^(idx p+7) := by
    simpa [idx, hp] using (hT p hp).choose_spec
  have hf (p) (hp : p ∈ T) : ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) (idx p) := by
    have h : (p : ℚ)+1 = 128 * (2 : ℚ)^(idx p) := by
      have hh : p+1 = 2^(idx p) * 2^7 := by rw [← pow_add]; exact hidx p hp
      exact_mod_cast (by simpa [mul_comm] using hh : p+1 = 128 * 2^(idx p))


    dsimp only
    rw [← h]
    ring_nf
    exact le_rfl
  have htpos (i : ℕ) : 1 ≤ (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) i := by
    have h : (1 : ℚ) ≤ 2^i := one_le_pow₀ (by norm_num)

    apply (le_div_iff₀ (by linarith)).2
    linarith
  let k := T.sup idx + 1
  have hsub : T.image idx ⊆ Finset.range k := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
  calc
    (∏ p ∈ T, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ∏ p ∈ T, (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) (idx p) := by
      apply Finset.prod_le_prod _ hf
      intro p hp
      have he := hidx p hp
      have hh : 128 ≤ 2^(idx p+7) := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ idx p+7 by omega))
      exact (F_pos (by omega)).le
    _ = ∏ j ∈ T.image idx, (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) j := by
      symm
      apply Finset.prod_image
      intro p hp q hq he
      have h1 := hidx p hp
      have h2 := hidx q hq
      rw [he] at h1
      omega
    _ ≤ ∏ j ∈ Finset.range k, (fun j : ℕ => (128 * (2 : ℚ)^j) / (128 * 2^j - 2)) j := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun j _ => zero_le_one.trans (htpos j)) (fun j _ _ => htpos j)
    _ ≤ _ := (tail_range k).trans (by
      have h : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have h' : (128 * (2 : ℚ)^k - 4) / (128 * 2^k) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        linarith
      linarith)

theorem single_cap (S : Finset ℕ) (c : ℚ) (hc : 1 ≤ c)
    (hu : ∀ p ∈ S, ∀ q ∈ S, p = q) (hb : ∀ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ c) :
    (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ c := by
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simpa [h] using hc
  · have he : S = {p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => hu q hq p hp⟩
    simpa [he] using hb p hp




private theorem split_cap (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (u v : ℚ) (hu : 0 ≤ u) (hn : ∀ p ∈ S, 0 ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h1 : (∏ p ∈ S.filter P, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ u)
    (h2 : (∏ p ∈ S.filter (fun p => ¬ P p), ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ v) :
    (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ u*v := by
  rw [← Finset.prod_filter_mul_prod_filter_not S P (fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1))]
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg (fun p hp => hn p (Finset.mem_filter.mp hp).1)) hu

private theorem mersenne_cap (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ p ≠ 7 ∧ ∃ j : ℕ, p+1=2^j) :
    (∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (16/15)*(32/31) := by
  classical
  have pos (p) (hp : p ∈ S) := (F_pos (show 3 ≤ p from (hs p hp).2.1.le)).le
  apply split_cap S (· = 31) _ _ (by norm_num) pos
  · apply single_cap _ _ (by norm_num)
    · intro p hp q hq
      exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    · intro p hp
      have he : p = 31 := (Finset.mem_filter.mp hp).2
      subst p
      norm_num
  · apply tail_cap
    intro p hp
    obtain ⟨hS,hne31⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr,hgt,hne7,j,hj⟩ := hs p hS
    have hj7 : 7 ≤ j := by
      by_contra! hj'
      have h15 : p ≠ 15 := fun h => (by norm_num : ¬ Nat.Prime 15) (h ▸ hpr)
      have h63 : p ≠ 63 := fun h => (by norm_num : ¬ Nat.Prime 63) (h ▸ hpr)
      interval_cases j <;> norm_num at hj <;> omega
    exact ⟨j-7, by simpa [Nat.sub_add_cancel hj7] using hj⟩



end OrdinaryMersenne

private theorem first_order (T : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ T, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ T, f p ≤ ∏ p ∈ T, (1 - f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hfT (i) (hi : i ∈ T) := hf i (Finset.mem_insert_of_mem hi)
    have hfp := hf p (Finset.mem_insert_self p T)
    have hsum : 0 ≤ ∑ i ∈ T, f i := Finset.sum_nonneg (fun i hi => (hfT i hi).1)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    exact (show 1 - (f p + ∑ i ∈ T, f i) ≤
      (1 - f p) * (1 - ∑ i ∈ T, f i) by nlinarith [mul_nonneg hfp.1 hsum]).trans
      (mul_le_mul_of_nonneg_left (ih hfT) (sub_nonneg.mpr hfp.2))

private theorem rectangle (m n : ℕ) :
    ∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3) u ≤ 1 := by
  have h (x : ℚ) (k : ℕ) (hx : 0 ≤ x) (hx' : x < 1) :
      (∑ i ∈ Finset.range k, x^i) ≤ 1/(1-x) := by
    apply (le_div_iff₀ (sub_pos.mpr hx')).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hx k]
  have hm := h (1/2) m (by norm_num) (by norm_num)
  have hn := h (1/3) n (by norm_num) (by norm_num)
  have hp := mul_le_mul hm hn
    (Finset.sum_nonneg (fun i hi => pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) i))
    (by norm_num)
  have eq : (∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3) u) =
      ((∑ i ∈ Finset.range m, (1/2:ℚ)^i) * ∑ j ∈ Finset.range n, (1/3:ℚ)^j) / 3 := by
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [eq]
  norm_num at hp ⊢
  linarith

private theorem excluded_mass : (∑ u ∈ ({(0,0), (1,0), (0,1), (1,1), (4,0), (3,1), (2,2)} : Finset (ℕ × ℕ)), (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3) u) = 307/432 := by
  decide +kernel

theorem charged_cap (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 17 ∧
      ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p+1 = 2^i*3^j) :
    (∏ p ∈ T, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ 100/71 := by
  classical
  have hex (p) (hp : p ∈ T) : ∃ u : ℕ × ℕ, p+1 = 2^(u.1+1)*3^(u.2+1) := by
    obtain ⟨i,j,hi,hj,h⟩ := (hT p hp).2.2.2.2
    exact ⟨(i-1,j-1), by simpa [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using h⟩
  let idx (p : ℕ) := if hp : p ∈ T then (hex p hp).choose else (0,0)
  have hi (p) (hp : p ∈ T) : p+1 = 2^((idx p).1+1)*3^((idx p).2+1) := by
    simpa [idx,hp] using (hex p hp).choose_spec
  have hbig (p) (hp : p ∈ T) : 2 ≤ p := (hT p hp).1.two_le
  let f (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have hweight (p) (hp : p ∈ T) : f p = (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3) (idx p) := by
    have he : (p:ℚ)+1 = 2^((idx p).1+1)*(3:ℚ)^((idx p).2+1) := by exact_mod_cast hi p hp
    unfold f
    rw [he]

    simp only [pow_succ,one_div,inv_pow]
    field_simp
  let m := max 5 (T.sup (fun p => (idx p).1) + 1)
  let n := max 3 (T.sup (fun p => (idx p).2) + 1)
  have subset : T.image idx ⊆ (Finset.range m) ×ˢ (Finset.range n) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f:=fun p => (idx p).1) hp)).trans_le
          (le_max_right 5 _)),
       Finset.mem_range.mpr ((Nat.lt_succ_of_le (Finset.le_sup (f:=fun p => (idx p).2) hp)).trans_le
          (le_max_right 3 _))⟩
  have hbadsub : ({(0,0), (1,0), (0,1), (1,1), (4,0), (3,1), (2,2)} : Finset (ℕ × ℕ)) ⊆ (Finset.range m) ×ˢ (Finset.range n) := by
    intro u hu
    have hm : 5 ≤ m := le_max_left _ _
    have hn : 3 ≤ n := le_max_left _ _
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  have hdisj : Disjoint (T.image idx) ({(0,0), (1,0), (0,1), (1,1), (4,0), (3,1), (2,2)} : Finset (ℕ × ℕ)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hbad
    obtain ⟨p,hp,he⟩ := mem_image.mp hu
    have hp' := hi p hp
    rw [he] at hp'
    obtain ⟨hpr,h5,h11,h17,_⟩ := hT p hp
    simp only [mem_insert, mem_singleton] at hbad
    rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp'
    · exact h5 (by omega)
    · exact h11 (by omega)
    · exact h17 (by omega)
    · exact (by norm_num : ¬ Nat.Prime 35) ((show p = 35 by omega) ▸ hpr)
    · exact (by norm_num : ¬ Nat.Prime 95) ((show p = 95 by omega) ▸ hpr)
    · exact (by norm_num : ¬ Nat.Prime 143) ((show p = 143 by omega) ▸ hpr)
    · exact (by norm_num : ¬ Nat.Prime 215) ((show p = 215 by omega) ▸ hpr)
  have hbound := (Finset.sum_le_sum_of_subset_of_nonneg (f := (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3))
    (union_subset subset hbadsub) (fun u _ _ => div_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)) (by norm_num))).trans (rectangle m n)
  rw [Finset.sum_union hdisj, excluded_mass] at hbound
  have hs : (∑ p ∈ T, f p) ≤ 29/100 := by
    calc
      _ = ∑ p ∈ T, (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3) (idx p) := Finset.sum_congr rfl hweight
      _ = ∑ u ∈ T.image idx, (fun u : ℕ × ℕ => ((1/2 : ℚ)^u.1) * ((1/3 : ℚ)^u.2) / 3) u := by
        symm
        apply Finset.sum_image
        intro p hp r hr heq
        have h1 := hi p hp
        have h2 := hi r hr
        rw [heq] at h1
        omega
      _ ≤ _ := by linarith
  have hlower := first_order T f (by
    intro p hp
    have h : (2:ℚ) ≤ p := by exact_mod_cast hbig p hp
    unfold f
    exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one₀ (by linarith)).2 (by linarith)⟩)
  have hprod : 71/100 ≤ ∏ p ∈ T, (1-f p) := by linarith
  have hpos : 0 < ∏ p ∈ T, (1-f p) := (by norm_num : (0:ℚ) < 71/100).trans_le hprod
  calc
    _ = ∏ p ∈ T, (1-f p)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have h : (2:ℚ) ≤ p := by exact_mod_cast hbig p hp
      unfold f
      field_simp
      ring
    _ = _ := Finset.prod_inv_distrib ..
    _ ≤ _ := by
      rw [← one_div,div_le_iff₀ hpos]
      linarith

private theorem charged_rep {p q : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣p+1)
    (hl : ∀ v : ℕ, v.Prime → v∣p+1 → v=2 ∨ v=q) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p + 1 = 2 ^ i * q ^ j := by
  have hd2 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have hp0 : p+1≠0 := by omega
  have hs : (p+1).primeFactors = {2,q} := by
    ext v
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv,hvd,_⟩
      exact hl v hv hvd
    · rintro (rfl|rfl)
      · exact ⟨Nat.prime_two,hd2,hp0⟩
      · exact ⟨hq,hd,hp0⟩
  refine ⟨(p+1).factorization 2,(p+1).factorization q,
    Nat.prime_two.factorization_pos_of_dvd hp0 hd2,hq.factorization_pos_of_dvd hp0 hd,?_⟩
  have ht := Nat.prod_primeFactors_pow_factorization hp0
  simpa [hs,Ne.symm hq2] using ht



private theorem after_removal
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hsmall : ({7,17,41} : Finset ℕ) ⊆ P) (h5 : 5 ∉ P) (h11 : 11 ∉ P)
    (hclosed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p + 1 → r = 2 ∨ r = 3 ∨ r ∈ P)
    (hsupplier : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p + 1 → t ∣ q + 1 → p = q)
    (h17 : ∀ p ∈ P, ¬ 17 ∣ p + 1) (h41 : ∀ p ∈ P, ¬ 41 ∣ p + 1) :
    (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ (18/17) * (42/41) * (8/7) * (16/15) * (32/31) * (100/71) := by
  classical
  let B := P \ ({7,17,41} : Finset ℕ)
  let L := B.filter (fun p => ∀ t ∈ B, ¬ t ∣ p+1)
  let T := L.filter (fun p => ¬ 3 ∣ p+1)
  let U := L.filter (fun p => 3 ∣ p+1)
  have hBP {p : ℕ} (hp : p ∈ B) : p ∈ P := (mem_sdiff.mp hp).1
  have hBgt {p : ℕ} (hp : p ∈ B) : 3 < p := by
    obtain ⟨hpp,h2,h3⟩ := hP p (hBP hp)
    have := hpp.two_le
    omega
  have hBnot {p : ℕ} (hp : p ∈ B) : p ≠ 7 ∧ p ≠ 17 ∧ p ≠ 41 := by
    have h := (mem_sdiff.mp hp).2
    simpa [not_or] using h
  have h41P : 41 ∈ P := hsmall (by simp)
  have h7P : 7 ∈ P := hsmall (by simp)
  have hno7 {p : ℕ} (hp : p ∈ B) : ¬ 7 ∣ p+1 := fun h =>
    (hBnot hp).2.2 (hsupplier 7 h7P p (hBP hp) 41 h41P h (by decide))
  have hclosedB {p r : ℕ} (hp : p ∈ B) (hr : r.Prime) (hdiv : r ∣ p+1) :
      r = 2 ∨ r = 3 ∨ r ∈ B := by
    rcases hclosed p (hBP hp) r hr hdiv with h | h | hrp
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (mem_sdiff.mpr ⟨hrp,?_⟩))
      intro hout
      simp only [mem_insert,mem_singleton] at hout
      rcases hout with rfl | rfl | rfl
      · exact hno7 hp hdiv
      · exact h17 p (hBP hp) hdiv
      · exact h41 p (hBP hp) hdiv
  have hex (p : ℕ) (hp : p ∈ B \ L) : ∃ t∈B,t∣p+1 := by
    obtain ⟨hp',h⟩ := Finset.mem_sdiff.mp hp
    by_contra! hh
    exact h (Finset.mem_filter.mpr ⟨hp',hh⟩)
  let f (p : ℕ) := if hp : p ∈ B \ L then (hex p hp).choose else 0
  have hf (p : ℕ) (hp : p ∈ B \ L) : f p ∈ B ∧ f p ∣ p+1 := by
    simpa only [f,dif_pos hp] using (hex p hp).choose_spec
  have hcap : (∏ p∈B, ((p : ℚ) + 1) / p) ≤ ∏ p∈L,((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    apply path_cap B L (fun p : ℕ => ((p : ℚ)+1)/p) (fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)) f (Finset.filter_subset _ _) (fun p hp => A_pos (by have := hBgt hp; omega))
      (fun p hp => A_le_G (by have := hBgt hp; omega)) (fun p hp => (hf p hp).1)
    · intro p hp r hr heq
      obtain ⟨ht,hd⟩ := hf p hp
      exact hsupplier (f p) (hBP ht) p (hBP (Finset.mem_sdiff.mp hp).1)
        r (hBP (Finset.mem_sdiff.mp hr).1) hd (heq ▸ (hf r hr).2)
    · intro p hp
      obtain ⟨ht,hd⟩ := hf p hp
      have hpp := hP p (hBP (Finset.mem_sdiff.mp hp).1)
      have htp := hP (f p) (hBP ht)
      exact G_step htp.1.two_le (steps_down hpp.1 hpp.2.1 htp.1 htp.2.1 hd) hd
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 3 < p ∧ p ≠ 7 ∧ ∃ j : ℕ, p + 1 = 2 ^ j := by
    obtain ⟨hl,h3'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb,hno⟩ := Finset.mem_filter.mp hl
    refine ⟨(hP p (hBP hb)).1,hBgt hb,(hBnot hb).1,_,Nat.eq_prime_pow_of_unique_prime_dvd
      (Nat.succ_ne_zero p) ?_⟩
    intro t ht hd
    rcases hclosedB hb ht hd with h | h | h
    · exact h
    · exact (h3' (h ▸ hd)).elim
    · exact (hno t h hd).elim
  have hU (p : ℕ) (hp : p ∈ U) : p.Prime ∧ p ≠ 5 ∧ p ≠ 11 ∧ p ≠ 17 ∧
      ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p + 1 = 2 ^ i * 3 ^ j := by
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb,hno⟩ := Finset.mem_filter.mp hl
    have hh := hP p (hBP hb)
    refine ⟨hh.1, fun e => h5 (e ▸ hBP hb), fun e => h11 (e ▸ hBP hb), (hBnot hb).2.1, ?_⟩
    apply charged_rep hh.1 hh.2.1 Nat.prime_three (by decide) hd
    intro r hr hdr
    rcases hclosedB hb hr hdr with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno r h hdr).elim
  have hl : (∏ x∈T,(fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)) x) * (∏ x∈U,(fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)) x) = ∏ x∈L,(fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)) x := by
    simpa [T,U,mul_comm] using (Finset.prod_filter_mul_prod_filter_not L (fun p => 3∣p+1) (fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)))
  have htcap : (∏ p∈T,((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (16/15)*(32/31) := OrdinaryMersenne.mersenne_cap T hT
  have hucap : (∏ p∈U,((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ 100/71 := charged_cap U hU
  have u_nonneg : 0 ≤ ∏ p∈U,((p : ℚ) + 1) / ((p : ℚ) - 1) := Finset.prod_nonneg fun p hp => by
    obtain ⟨hl,_⟩ := mem_filter.mp hp
    obtain ⟨hb,_⟩ := mem_filter.mp hl
    have hpg : (3 : ℚ) < p := by exact_mod_cast hBgt hb

    exact div_nonneg (by linarith) (by linarith)
  have hbcap := hcap.trans (hl ▸ mul_le_mul htcap hucap u_nonneg (by norm_num))
  have hsplit : (∏ p∈B,((p : ℚ) + 1) / p) * (∏ p ∈ ({7,17,41} : Finset ℕ), ((p : ℚ) + 1) / p) = ∏ p∈P,((p : ℚ) + 1) / p :=
    Finset.prod_sdiff hsmall
  have hd : (∏ p ∈ ({7,17,41} : Finset ℕ), ((p : ℚ) + 1) / p) = (18/17) * (42/41) * (8/7) := by
    decide +kernel
  rw [← hsplit, hd]
  calc
    _ ≤ ((16/15)*(32/31)*(100/71)) * ((18/17)*(42/41)*(8/7)) :=
      mul_le_mul_of_nonneg_right hbcap (by norm_num)
    _ = _ := by ring
private theorem balance_contradiction {S : Finset ℕ} {a c : ℕ}
    (ha : 8 ≤ a) (hc : 257 ≤ c) (hS : ∀ p ∈ S, p.Prime)
    (hbal : (2^a+1)*(1+c)*(∏ p ∈ S, (p+1)) = 2^(a+1)*c*(∏ p ∈ S, p))
    (hprod : (∏ p ∈ S, (((p:ℚ)+1)/p)) ≤
      (18/17) * (42/41) * (8/7) * (16/15) * (32/31) * (100/71)) : False := by
  have hx : (256 : ℚ) ≤ 2^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have hy : (257 : ℚ) ≤ c := by exact_mod_cast hc
  have hxpos : 0 < (2:ℚ)^a := by positivity
  have hypos : 0 < (c:ℚ) := by linarith
  have hps : 0 < ∏ p ∈ S, (p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hS p hp).pos
  have h1 : ((2:ℚ)^a + 1) / 2^a ≤ 257/256 := by
    apply (div_le_iff₀ hxpos).2
    linarith
  have h2 : (1 + (c:ℚ)) / (c:ℚ) ≤ 258/257 := by
    apply (div_le_iff₀ hypos).2
    linarith
  have hnum : ((2:ℚ)^a+1)*(1+(c:ℚ))*(∏ p ∈ S, ((p:ℚ)+1)) =
      (2:ℚ)^a * 2 * (c:ℚ) * (∏ p ∈ S, (p:ℚ)) := by
    have hh := congrArg (fun v : ℕ => (v:ℚ)) hbal
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_prod, Nat.cast_one, Nat.cast_ofNat] at hh
    simpa only [add_comm (1 : ℚ), pow_succ] using hh
  have hnorm : ((2:ℚ)^a+1)/2^a * ((1+(c:ℚ))/(c:ℚ)) *
        (∏ p ∈ S, (((p:ℚ)+1)/p)) = 2 := by
    rw [Finset.prod_div_distrib]
    field_simp [hxpos.ne', hypos.ne', hps.ne']
    nlinarith only [hnum]
  have hnonneg : 0 ≤ ∏ p ∈ S, (((p:ℚ)+1)/p) :=
    Finset.prod_nonneg fun p hp => by
      have h : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hS p hp).pos
      exact div_nonneg (by linarith) h.le
  have hmax : ((2:ℚ)^a+1)/2^a * ((1+(c:ℚ))/(c:ℚ)) *
        (∏ p ∈ S, (((p:ℚ)+1)/p)) ≤
        (257/256) * (258/257) * ((18/17) * (42/41) * (8/7) * (16/15) * (32/31) * (100/71)) := by
    have h : 0 ≤ (1+(c:ℚ))/(c:ℚ) := div_nonneg (by positivity) hypos.le
    exact mul_le_mul (mul_le_mul h1 h2 h (by norm_num)) hprod hnonneg (by norm_num)
  rw [hnorm] at hmax
  norm_num at hmax

private theorem middle_contradiction {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 764) (hmid : padicValNat 2 n % 8 = 4)
    (ha : 8 ≤ padicValNat 2 n) (h5 : ¬ 5 ∣ n) (h11 : ¬ 11 ∣ n) : False := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    mem_of_mem_erase (mem_filter.mp hp).1
  have hnot3 {p : ℕ} (hp : p ∈ P) : p ≠ 3 := by
    intro h
    exact (mem_filter.mp hp).2 (mem_singleton.mpr h)
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro p hp h2 h3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have : ¬ 2 ≤ n.factorization p := fun hp' =>
      h3 ((hrep p).mp ⟨hpr, h2, (hpr.pow_dvd_iff_le_factorization hn0).mpr hp'⟩)
    omega
  have h3sq := (hrep 3).mpr rfl
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide)).trans h3sq.2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    ⟨(hP p hp).1, (hP p hp).2, hnot3 hp⟩
  obtain ⟨succ, bin, unique, hbin, _, _, fixed, hfixed⟩ :=
    facts hP (prime_dvd_three_pow (e:=764)) E
  have h17d : 17 ∣ 2 ^ padicValNat 2 n + 1 :=
    (by norm_num : 17 ∣ 2^4+1).trans (dvd_two_pow_of_odd_mul hmid)
  have h17P : 17 ∈ P := bin 17 (by norm_num) (by decide) (by decide) h17d
  have h41P : 41 ∈ P := fixed 41 (by norm_num) (by decide) (by decide) dvd_41_3_764
  have h7P : 7 ∈ P := succ 7 (by norm_num) (by decide) (by decide) 41 h41P (by decide)
  have hsmall : ({7,17,41} : Finset ℕ) ⊆ P := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact h7P
    · exact h17P
    · exact h41P
  have hclosed (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r.Prime) (hd : r ∣ p+1) :
      r = 2 ∨ r = 3 ∨ r ∈ P := by
    by_cases h2 : r = 2
    · exact Or.inl h2
    by_cases h3 : r = 3
    · exact Or.inr (Or.inl h3)
    exact Or.inr (Or.inr (succ r hr h2 (by simpa using h3) p hp hd))
  have hsup (t : ℕ) (ht : t ∈ P) : ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p = q :=
    unique t (hP t ht).1 (hP t ht).2 (by simpa using hnot3 ht)
  have cap := after_removal P hP' hsmall
    (fun hp => h5 (Nat.dvd_of_mem_primeFactors (hpf hp)))
    (fun hp => h11 (Nat.dvd_of_mem_primeFactors (hpf hp)))
    hclosed hsup
    (hbin 17 (by norm_num) (by decide) (by decide) h17d)
    (hfixed 41 (by norm_num) (by decide) (by decide) dvd_41_3_764)
  have h6 : 6 ≤ (764 : ℕ) := by omega
  have hc : 257 ≤ (3 : ℕ)^764 :=
    (by norm_num : 257 ≤ (3:ℕ)^6).trans (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) h6)
  exact balance_contradiction ha hc (fun p hp => (hP' p hp).1) E cap

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 4 (max A B), fun n hn hrep he hc hmid hseed => ?_⟩
  by_cases h5 : 5 ∣ n
  · exact (hA n hn hrep he hc hmid hseed h5).trans
      ((le_max_left A B).trans (le_max_right 4 (max A B)))
  by_cases h11 : 11 ∣ n
  · exact (hB n hn hrep he hc hmid hseed h5 h11).trans
      ((le_max_right A B).trans (le_max_right 4 (max A B)))
  by_contra! hlt
  have h4 : 4 < padicValNat 2 n := (le_max_left 4 (max A B)).trans_lt hlt
  exact middle_contradiction hn hrep he hmid (by omega) h5 h11

end
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H2_R2
