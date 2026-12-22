import OMAReductions.R_arxiv_2106_03174_R3
import Mathlib

namespace OMA.P_arxiv_2106_03174_R3_H2

open OMA.S_arxiv_2106_03174 OMA.R_arxiv_2106_03174_R3 Filter Topology Classical

/-! ### Part 1: Pure combinatorics on tree walks, Catalan/Dyck paths, and central binomials -/

def treeWalk (d : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, n + 1 => d * treeWalk d 1 n
  | h + 1, n + 1 => treeWalk d h n + (d - 1) * treeWalk d (h + 2) n

def cWalk (d : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, n + 1 => (d - 1) * cWalk d 1 n
  | h + 1, n + 1 => cWalk d h n + (d - 1) * cWalk d (h + 2) n

def dyck : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, n + 1 => dyck 1 n
  | h + 1, n + 1 => dyck h n + dyck (h + 2) n

private lemma cWalk_le_treeWalk (d : ℕ) : ∀ n h, cWalk d h n ≤ treeWalk d h n
  | 0, 0 => le_rfl
  | 0, _ + 1 => le_rfl
  | n + 1, 0 => Nat.mul_le_mul (Nat.sub_le d 1) (cWalk_le_treeWalk d n 1)
  | n + 1, h + 1 =>
      Nat.add_le_add (cWalk_le_treeWalk d n h)
        (Nat.mul_le_mul_left _ (cWalk_le_treeWalk d n (h + 2)))

private lemma dyck_eq_zero_of_lt : ∀ n h, n < h → dyck h n = 0
  | 0, 0, hlt => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, hlt => by omega
  | n + 1, h + 1, hlt => by
      simp [dyck, dyck_eq_zero_of_lt n h (by omega), dyck_eq_zero_of_lt n (h + 2) (by omega)]

private lemma dyck_eq_zero_of_odd : ∀ n h, (n + h) % 2 = 1 → dyck h n = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by
      simp [dyck, dyck_eq_zero_of_odd n 1 (by omega)]
  | n + 1, h + 1, hodd => by
      simp [dyck, dyck_eq_zero_of_odd n h (by omega), dyck_eq_zero_of_odd n (h + 2) (by omega)]

private lemma cWalk_eq_pow_mul_dyck (d : ℕ) :
    ∀ n h, cWalk d h n = (d - 1) ^ ((n - h) / 2) * dyck h n
  | 0, 0 => by simp [cWalk, dyck]
  | 0, _ + 1 => by simp [cWalk, dyck]
  | n + 1, 0 => by
      by_cases hpar : n % 2 = 0
      · have h0 : dyck 1 n = 0 := dyck_eq_zero_of_odd n 1 (by omega)
        simp [cWalk, dyck, cWalk_eq_pow_mul_dyck d n 1, h0]
      · have hn1 : 1 ≤ n := by omega
        have hexp : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
        simp only [cWalk, dyck, cWalk_eq_pow_mul_dyck d n 1, Nat.sub_zero, hexp, pow_succ]
        ring
  | n + 1, h + 1 => by
      rw [cWalk, dyck, cWalk_eq_pow_mul_dyck d n h, cWalk_eq_pow_mul_dyck d n (h + 2)]
      have hsub1 : (n + 1 - (h + 1)) / 2 = (n - h) / 2 := by omega
      by_cases hlt : n < h + 2
      · rw [dyck_eq_zero_of_lt n (h + 2) hlt, hsub1]
        ring
      · by_cases hpar : (n + h) % 2 = 1
        · rw [dyck_eq_zero_of_odd n h hpar, dyck_eq_zero_of_odd n (h + 2) (by omega)]
          ring
        · have hexp : (n - (h + 2)) / 2 + 1 = (n - h) / 2 := by omega
          rw [hsub1, ← hexp, pow_succ]
          ring

private lemma treeWalk_decompose (d : ℕ) :
    ∀ n h, treeWalk d (h + 1) (n + 1) =
      ∑ m ∈ Finset.range (n + 1), cWalk d h m * treeWalk d 0 (n - m)
  | 0, 0 => by simp [treeWalk, cWalk]
  | 0, h + 1 => by simp [treeWalk, cWalk]
  | n + 1, 0 => by
      rw [treeWalk, treeWalk_decompose d n 1]
      rw [Finset.sum_range_succ']
      have hc0 : cWalk d 0 0 = 1 := rfl
      have hstep : ∀ k, cWalk d 0 (k + 1) = (d - 1) * cWalk d 1 k := fun k => rfl
      conv_rhs =>
        rw [Finset.sum_range_succ']
        rw [hc0]
        simp only [hstep]
      have ht0 : treeWalk d 0 (n + 1) = d * treeWalk d 1 n := rfl
      rw [ht0]
      simp only [Nat.sub_zero, one_mul]
      have hdist : (d - 1) *
          (∑ k ∈ Finset.range n, cWalk d 1 (k + 1) * treeWalk d 0 (n - (k + 1)) +
            cWalk d 1 0 * treeWalk d 0 n) =
          ∑ k ∈ Finset.range n, (d - 1) * (cWalk d 1 (k + 1) * treeWalk d 0 (n - (k + 1))) +
            (d - 1) * (cWalk d 1 0 * treeWalk d 0 n) := by
        rw [mul_add]
        congr 1
        exact Finset.mul_sum _ _ _
      rw [hdist]
      conv_rhs => rw [Finset.sum_range_succ']
      have e1 : treeWalk d 0 (n + 1) = d * treeWalk d 1 n := rfl
      rw [e1]
      have e2 : n + 1 - (0 + 1) = n := by omega
      rw [e2]
      have hs : ∑ k ∈ Finset.range n, (d - 1) * cWalk d 1 (k + 1) * treeWalk d 0 (n + 1 - (k + 1 + 1)) =
          ∑ k ∈ Finset.range n, (d - 1) * (cWalk d 1 (k + 1) * treeWalk d 0 (n - (k + 1))) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have h1 : n + 1 - (m + 1 + 1) = n - (m + 1) := by omega
        rw [h1]
        ring
      rw [hs]
      ac_rfl

  | n + 1, h + 1 => by
      rw [treeWalk, treeWalk_decompose d n h, treeWalk_decompose d n (h + 2)]
      rw [Finset.sum_range_succ']
      have hc0 : cWalk d (h + 1) 0 = 0 := rfl
      have hstep : ∀ k, cWalk d (h + 1) (k + 1) = cWalk d h k + (d - 1) * cWalk d (h + 2) k :=
        fun k => rfl
      conv_rhs =>
        rw [Finset.sum_range_succ']
        rw [hc0]
        simp only [hstep]
      simp only [zero_mul, add_zero]
      conv_rhs =>
        simp only [add_mul]
        rw [Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1
      · conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        have hsub : n - (m + 1) = n + 1 - (m + 1 + 1) := by omega
        rw [hsub]
      · refine Finset.sum_congr rfl fun m _ => ?_
        have hsub : n - m = n + 1 - (m + 1) := by omega
        rw [hsub]
        ring
private lemma treeWalk_renewal (d : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    treeWalk d 0 (2 * k) =
      ∑ j ∈ Finset.range k,
        d * (d - 1) ^ j * dyck 0 (2 * j) * treeWalk d 0 (2 * (k - 1 - j)) := by
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have h2k1 : 2 * k - 1 = (2 * (k - 1)) + 1 := by omega
  rw [h2k, treeWalk, h2k1, treeWalk_decompose d (2 * (k - 1)) 0, Finset.mul_sum]
  have hodd : ∀ m ∈ Finset.range (2 * (k - 1) + 1), m % 2 = 1 →
      d * (cWalk d 0 m * treeWalk d 0 (2 * (k - 1) - m)) = 0 := by
    intro m _ hm
    rw [cWalk_eq_pow_mul_dyck d m 0, dyck_eq_zero_of_odd m 0 (by omega)]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * (k - 1) + 1)) (fun m => m % 2 = 0)]
  have hzero : ∑ m ∈ (Finset.range (2 * (k - 1) + 1)).filter (fun m => ¬ m % 2 = 0),
      d * (cWalk d 0 m * treeWalk d 0 (2 * (k - 1) - m)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    exact hodd m (Finset.mem_filter.mp hm).1 (by have := (Finset.mem_filter.mp hm).2; omega)
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    omega
  · intro j hj
    refine ⟨2 * j, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    have hm2 : m = 2 * (m / 2) := by omega
    have hsub : 2 * (k - 1) - 2 * (m / 2) = 2 * (k - 1 - m / 2) := by omega
    conv_lhs => rw [hm2, hsub, cWalk_eq_pow_mul_dyck d (2 * (m / 2)) 0]
    have hdiv : (2 * (m / 2) - 0) / 2 = m / 2 := by omega
    rw [hdiv]
    ring

/-! ### Part 2: Ballot/Catalan formula and central binomial bounds -/

private lemma dyck_eq_choose_sub :
    ∀ n h, h ≤ n → (n + h) % 2 = 0 →
      dyck h n + (if (n - h) / 2 = 0 then 0 else Nat.choose n ((n - h) / 2 - 1)) =
        Nat.choose n ((n - h) / 2)
  | 0, 0, _, _ => by simp [dyck]
  | 0, _ + 1, hle, _ => by omega
  | n + 1, 0, _, hpar => by
      have hn1 : 1 ≤ n := by omega
      have ih := dyck_eq_choose_sub n 1 (by omega) (by omega)
      have h1 : (n + 1 - 0) / 2 = (n - 1) / 2 + 1 := by omega
      rw [dyck, h1]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hz : (n - 1) / 2 = 0
      · rw [hz] at ih ⊢
        simp only [↓reduceIte, add_zero, zero_add] at ih ⊢
        have hn_eq : n = 1 := by omega
        subst hn_eq
        decide
      · rw [if_neg hz] at ih
        have hsym : Nat.choose n ((n - 1) / 2 + 1) = Nat.choose n ((n - 1) / 2) := by
          rw [← Nat.choose_symm (by omega : (n - 1) / 2 ≤ n)]
          congr 1
          omega
        have hpasc := Nat.choose_succ_succ' n ((n - 1) / 2)
        have hidx : (n - 1) / 2 - 1 + 1 = (n - 1) / 2 := by omega
        have hpasc2 := Nat.choose_succ_succ' n ((n - 1) / 2 - 1)
        rw [hidx] at hpasc2
        omega
  | n + 1, h + 1, hle, hpar => by
      rw [dyck]
      have hsub : (n + 1 - (h + 1)) / 2 = (n - h) / 2 := by omega
      rw [hsub]
      by_cases hz : (n - h) / 2 = 0
      · have hne : n = h := by omega
        subst hne
        have ih1 := dyck_eq_choose_sub n n le_rfl (by omega)
        rw [Nat.sub_self] at ih1
        simp only [Nat.zero_div, ↓reduceIte, add_zero, Nat.choose_zero_right] at ih1 ⊢
        rw [dyck_eq_zero_of_lt n (n + 2) (by omega), ih1]
        simp
      · have hle2 : h + 2 ≤ n := by omega
        have ih1 := dyck_eq_choose_sub n h (by omega) (by omega)
        have ih2 := dyck_eq_choose_sub n (h + 2) hle2 (by omega)
        have hsub2 : (n - (h + 2)) / 2 = (n - h) / 2 - 1 := by omega
        rw [if_neg hz] at ih1 ⊢
        rw [hsub2] at ih2
        have hidx : (n - h) / 2 - 1 + 1 = (n - h) / 2 := by omega
        have hpasc1 := Nat.choose_succ_succ' n ((n - h) / 2 - 1)
        rw [hidx] at hpasc1
        by_cases hz2 : (n - h) / 2 - 1 = 0
        · rw [hz2] at ih1 ih2 hpasc1 ⊢
          simp only [↓reduceIte, add_zero, Nat.choose_zero_right] at ih1 ih2
          
          simp only [Nat.choose_zero_right] at hpasc1 ⊢
          omega
        · rw [if_neg hz2] at ih2
          have hidx2 : (n - h) / 2 - 1 - 1 + 1 = (n - h) / 2 - 1 := by omega
          have hpasc2 := Nat.choose_succ_succ' n ((n - h) / 2 - 1 - 1)
          rw [hidx2] at hpasc2
          omega

private lemma dyck_zero_mul_succ (m : ℕ) :
    (m + 1) * dyck 0 (2 * m) = Nat.choose (2 * m) m := by
  cases m with
  | zero => decide
  | succ k =>
      have h := dyck_eq_choose_sub (2 * (k + 1)) 0 (by omega) (by omega)
      have hdiv : (2 * (k + 1) - 0) / 2 = k + 1 := by omega
      rw [hdiv] at h
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at h
      have hrel : (k + 2) * Nat.choose (2 * (k + 1)) k = (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
        have h1 := Nat.choose_succ_right_eq (2 * (k + 1)) k
        have h2 : 2 * (k + 1) - k = k + 2 := by omega
        rw [h2] at h1
        linarith
      nlinarith

private lemma central_binom_succ_mul (m : ℕ) :
    (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m :=
  Nat.succ_mul_centralBinom_succ m

private lemma central_binom_sq_upper (m : ℕ) :
    ((Nat.choose (2 * m) m : ℝ)) ^ 2 * (2 * (m : ℝ) + 1) ≤ ((4 : ℝ) ^ m) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hrec : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast central_binom_succ_mul m
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hcb : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
          (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * (Nat.choose (2 * m) m : ℝ) := by
        field_simp
        linarith
      rw [hcb]
      push_cast
      have h1 :
          ((2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * (Nat.choose (2 * m) m : ℝ)) ^ 2 *
            (2 * ((m : ℝ) + 1) + 1) =
          ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (4 * ((m : ℝ) + 1) ^ 2)) *
            (16 * (((Nat.choose (2 * m) m : ℝ)) ^ 2 * (2 * (m : ℝ) + 1))) := by
        field_simp
        ring
      rw [h1]
      have hrat : (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (4 * ((m : ℝ) + 1) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have hnonneg : (0 : ℝ) ≤ 16 * (((Nat.choose (2 * m) m : ℝ)) ^ 2 * (2 * (m : ℝ) + 1)) := by
        positivity
      calc
        ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) / (4 * ((m : ℝ) + 1) ^ 2)) *
            (16 * (((Nat.choose (2 * m) m : ℝ)) ^ 2 * (2 * (m : ℝ) + 1)))
          ≤ 1 * (16 * (((Nat.choose (2 * m) m : ℝ)) ^ 2 * (2 * (m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hrat hnonneg
        _ ≤ 16 * ((4 : ℝ) ^ m) ^ 2 := by nlinarith
        _ = ((4 : ℝ) ^ (m + 1)) ^ 2 := by rw [pow_succ]; ring

private lemma central_binom_lower (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : ∑ i ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) i = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hle : ∑ i ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) i ≤
      ∑ _i ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
    apply Finset.sum_le_sum
    intro i _
    have hmid := Nat.choose_le_middle i (2 * m)
    simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using hmid
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hpow : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  omega

private lemma dyck_div_four_pow_telescope (m : ℕ) :
    (dyck 0 (2 * m) : ℝ) / (4 : ℝ) ^ m =
      2 * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m -
        (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) := by
  have hd : ((m : ℝ) + 1) * (dyck 0 (2 * m) : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast dyck_zero_mul_succ m
  have hc : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast central_binom_succ_mul m
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  have h4s : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ]; ring
  rw [h4s]
  have hd' : (dyck 0 (2 * m) : ℝ) = (Nat.choose (2 * m) m : ℝ) / ((m : ℝ) + 1) := by
    field_simp; linarith
  have hc' : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) / ((m : ℝ) + 1) := by
    field_simp; linarith
  rw [hd', hc']
  field_simp
  ring

private lemma sum_dyck_div_four_pow_le_two (M : ℕ) :
    ∑ m ∈ Finset.range M, (dyck 0 (2 * m) : ℝ) / (4 : ℝ) ^ m ≤ 2 := by
  have htele :
      ∑ m ∈ Finset.range M, (dyck 0 (2 * m) : ℝ) / (4 : ℝ) ^ m =
        2 * (1 - (Nat.choose (2 * M) M : ℝ) / (4 : ℝ) ^ M) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ, ih, dyck_div_four_pow_telescope M]
        ring
  rw [htele]
  have hnonneg : (0 : ℝ) ≤ (Nat.choose (2 * M) M : ℝ) / (4 : ℝ) ^ M := by positivity
  linarith

/-! ### Part 3: Sub-critical renewal bound for normalized tree walk counts -/

lemma treeWalk_normalized_bound (d : ℕ) (hd : 3 ≤ d) :
    ∀ k : ℕ, (treeWalk d 0 (2 * k) : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) ^ k ≤
      1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  let a : ℕ → ℝ := fun k => (treeWalk d 0 (2 * k) : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) ^ k
  let f : ℕ → ℝ := fun j =>
    ((d : ℝ) / (4 * ((d - 1 : ℕ) : ℝ))) * ((dyck 0 (2 * j) : ℝ) / (4 : ℝ) ^ j)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
    have : 1 ≤ d - 1 := by omega
    exact_mod_cast this
  have hratio : (d : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) ≤ 3 / 4 := by
    have hd_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hd_cast, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ha0 : a 0 = 1 := by simp [a, treeWalk]
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by unfold a; positivity
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j => by unfold f; positivity
  have hf_sum : ∀ M, ∑ j ∈ Finset.range M, f j ≤ 3 / 4 := by
    intro M
    calc
      ∑ j ∈ Finset.range M, f j
        = ((d : ℝ) / (4 * ((d - 1 : ℕ) : ℝ))) *
            ∑ j ∈ Finset.range M, (dyck 0 (2 * j) : ℝ) / (4 : ℝ) ^ j := by
          unfold f; rw [← Finset.mul_sum]
      _ ≤ ((d : ℝ) / (4 * ((d - 1 : ℕ) : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left (sum_dyck_div_four_pow_le_two M) (by positivity)
      _ = (d : ℝ) / (2 * ((d - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 3 / 4 := hratio
  have ha_rec : ∀ k, 1 ≤ k → a k = ∑ j ∈ Finset.range k, f j * a (k - 1 - j) := by
    intro k hk
    unfold a f
    rw [treeWalk_renewal d k hk]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hpow : k = (j + 1) + (k - 1 - j) := by omega
    have h4 : (4 * ((d - 1 : ℕ) : ℝ)) ^ k =
        (4 * ((d - 1 : ℕ) : ℝ)) * (4 : ℝ) ^ j * ((d - 1 : ℕ) : ℝ) ^ j *
          (4 * ((d - 1 : ℕ) : ℝ)) ^ (k - 1 - j) := by
      conv_lhs => rw [hpow, pow_add, pow_succ, mul_pow]
      ring
    rw [h4]
    have h1 : (4 * ((d - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h2 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have h3 : ((d - 1 : ℕ) : ℝ) ^ j ≠ 0 := by positivity
    have h5 : (4 * ((d - 1 : ℕ) : ℝ)) ^ (k - 1 - j) ≠ 0 := by positivity
    field_simp
  -- Partial sum bound: ∑_{m=0}^N a m ≤ 4
  have ha_psum : ∀ N, ∑ m ∈ Finset.range (N + 1), a m ≤ 4 := by
    intro N
    let S := ∑ m ∈ Finset.range (N + 1), a m
    have hS : S ≤ 1 + (3 / 4 : ℝ) * S := by
      have hsplit : S = a 0 + ∑ m ∈ Finset.range N, a (m + 1) := by
        unfold S
        rw [Finset.sum_range_succ']
        ring
      rw [hsplit, ha0]
      have hdouble :
          ∑ m ∈ Finset.range N, a (m + 1) ≤
            (∑ j ∈ Finset.range N, f j) * S := by
        have hstep1 :
            ∑ m ∈ Finset.range N, a (m + 1) =
              ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), f j * a (m - j) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simpa using ha_rec (m + 1) (by omega)
        rw [hstep1]
        have hstep2 :
            ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range (m + 1), f j * a (m - j) ≤
              ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N,
                if j ≤ m then f j * a (m - j) else 0 := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmN : m < N := Finset.mem_range.mp hm
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range N).filter (fun j => j ≤ m) = Finset.range (m + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt]
        refine le_trans hstep2 ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hf_nonneg j)
        calc
          ∑ m ∈ (Finset.range N).filter (fun m => j ≤ m), a (m - j)
            = ∑ t ∈ ((Finset.range N).filter (fun m => j ≤ m)).image (fun m => m - j), a t := by
              rw [Finset.sum_image]
              intro m₁ hm₁ m₂ hm₂ heq
              have hm₁' := Finset.mem_filter.mp hm₁
              have hm₂' := Finset.mem_filter.mp hm₂
              have hm₁'' := Finset.mem_range.mp hm₁'.1
              have hm₂'' := Finset.mem_range.mp hm₂'.1
              have e1 := hm₁'.2
              have e2 := hm₂'.2
              have heq' : m₁ - j = m₂ - j := heq
              omega
          _ ≤ ∑ t ∈ Finset.range (N + 1), a t := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => ha_nonneg t)
              intro t ht
              rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              omega
          _ = S := rfl
      have hfN := hf_sum N
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun m _ => ha_nonneg m
      nlinarith
    linarith
  -- Pointwise bound on f j
  have hf_bound : ∀ j : ℕ, f j ≤ (3 / 8 : ℝ) / (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) := by
    intro j
    unfold f
    have hd_half : (d : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) ≤ 3 / 8 := by rw [show (d : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) = ((d : ℝ) / (2 * ((d - 1 : ℕ) : ℝ))) / 2 by ring]; linarith
    have hdyck : (dyck 0 (2 * j) : ℝ) / (4 : ℝ) ^ j ≤
        1 / (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) := by
      have h1 : ((j : ℝ) + 1) * (dyck 0 (2 * j) : ℝ) = (Nat.choose (2 * j) j : ℝ) := by
        exact_mod_cast dyck_zero_mul_succ j
      have hsq := central_binom_sq_upper j
      have hcb : (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j ≤ 1 / Real.sqrt (2 * (j : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hpos1 : (0 : ℝ) ≤ (Nat.choose (2 * j) j : ℝ) * Real.sqrt (2 * (j : ℝ) + 1) := by positivity
        have hpos2 : (0 : ℝ) ≤ (4 : ℝ) ^ j := by positivity
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 1),
          sq_nonneg ((Nat.choose (2 * j) j : ℝ) * Real.sqrt (2 * (j : ℝ) + 1) - (4 : ℝ) ^ j)]
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have h4 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
      have hrew : (dyck 0 (2 * j) : ℝ) / (4 : ℝ) ^ j =
          ((Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j) / ((j : ℝ) + 1) := by
        field_simp; linarith
      rw [hrew, div_le_iff₀ hj1]
      calc
        (Nat.choose (2 * j) j : ℝ) / (4 : ℝ) ^ j
          ≤ 1 / Real.sqrt (2 * (j : ℝ) + 1) := hcb
        _ = 1 / (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) * ((j : ℝ) + 1) := by
          field_simp
    calc
      (d : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) * ((dyck 0 (2 * j) : ℝ) / (4 : ℝ) ^ j)
        ≤ (3 / 8 : ℝ) * (1 / (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1))) :=
          mul_le_mul hd_half hdyck (by positivity) (by positivity)
      _ = (3 / 8 : ℝ) / (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) := by ring
  -- Strong induction for a k ≤ 1000 / (k + 1)^(3/2)
  change ∀ k : ℕ, a k ≤ 1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rw [ha0]; norm_num
    have hk1 : 1 ≤ k := by omega
    rw [ha_rec k hk1]
    -- Split range k at j < k / 8 vs k / 8 ≤ j
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun j => j < k / 8)]
    have hKpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    -- Part 1: j < k / 8
    have hpart1 :
        ∑ j ∈ (Finset.range k).filter (fun j => j < k / 8), f j * a (k - 1 - j) ≤
          (93 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
      have hratio_pow : ∀ j ∈ (Finset.range k).filter (fun j => j < k / 8),
          a (k - 1 - j) ≤ (124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have hlt : k - 1 - j < k := by omega
        have hih := ih (k - 1 - j) hlt
        refine le_trans hih ?_
        have hbase : (7 / 8 : ℝ) * ((k : ℝ) + 1) ≤ ((k - 1 - j : ℕ) : ℝ) + 1 := by
          have hnat : 7 * (k + 1) ≤ 8 * ((k - 1 - j) + 1) := by omega
          have hreal : (7 : ℝ) * ((k : ℝ) + 1) ≤ 8 * (((k - 1 - j : ℕ) : ℝ) + 1) := by
            exact_mod_cast hnat
          linarith
        have hpow_le : ((7 / 8 : ℝ) * ((k : ℝ) + 1)) ^ ((3 : ℝ) / 2) ≤
            (((k - 1 - j : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hbase (by norm_num)
        rw [Real.mul_rpow (by positivity) (by positivity)] at hpow_le
        have h78 : (100 / 124 : ℝ) ≤ (7 / 8 : ℝ) ^ ((3 : ℝ) / 2) := by
          have hsq : ((100 / 124 : ℝ)) ^ 2 ≤ ((7 / 8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
            have e1 : ((100 / 124 : ℝ)) ^ 2 = (100 / 124 : ℝ) ^ ((2 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            have e2 : ((7 / 8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 =
                ((7 / 8 : ℝ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            rw [e1, e2, ← Real.rpow_mul (by positivity)]
            norm_num
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 7 / 8) ((3 : ℝ) / 2)]
        have hmul_le : (100 / 124 : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
            (((k - 1 - j : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
          le_trans (mul_le_mul_of_nonneg_right h78 (by positivity)) hpow_le
        rw [div_le_iff₀ (by positivity)]
        have h1 : (124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
            (((k - 1 - j : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) ≥
            (124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
            ((100 / 124 : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hmul_le (by positivity)
        have h2 : (124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
            ((100 / 124 : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) = 1000 := by
          have hne : ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
          field_simp
        linarith
      calc
        ∑ j ∈ (Finset.range k).filter (fun j => j < k / 8), f j * a (k - 1 - j)
          ≤ ∑ j ∈ (Finset.range k).filter (fun j => j < k / 8),
              f j * ((124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hratio_pow j hj) (hf_nonneg j)
        _ = (∑ j ∈ (Finset.range k).filter (fun j => j < k / 8), f j) *
              ((124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
            rw [← Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.range k, f j) *
              ((124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => hf_nonneg j
        _ ≤ (3 / 4 : ℝ) * ((124 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right (hf_sum k) (by positivity)
        _ = (93 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by ring
    -- Part 2: k / 8 ≤ j < k
    have hpart2 :
        ∑ j ∈ (Finset.range k).filter (fun j => ¬ j < k / 8), f j * a (k - 1 - j) ≤
          70 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      have hf_tail : ∀ j ∈ (Finset.range k).filter (fun j => ¬ j < k / 8),
          f j ≤ (17 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine le_trans (hf_bound j) ?_
        have hnat : k + 1 ≤ 8 * (j + 1) := by omega
        have hreal : (k : ℝ) + 1 ≤ 8 * ((j : ℝ) + 1) := by exact_mod_cast hnat
        have hsq : ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
            (8 : ℝ) ^ ((3 : ℝ) / 2) * (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) := by
          have h1 : ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ (8 * ((j : ℝ) + 1)) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hreal (by norm_num)
          rw [Real.mul_rpow (by positivity) (by positivity)] at h1
          have h2 : ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ ((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1) := by
            have h32 : ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) := by
              rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
                Real.rpow_one, Real.sqrt_eq_rpow]
            rw [h32]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.sqrt_le_sqrt (by linarith)
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        have h8 : (3 / 8 : ℝ) * (8 : ℝ) ^ ((3 : ℝ) / 2) ≤ 17 := by
          have hsq8 : ((8 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 512 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          have h8le : (8 : ℝ) ^ ((3 : ℝ) / 2) ≤ 23 := by
            nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 8) ((3 : ℝ) / 2)]
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          (3 / 8 : ℝ) * ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)
            ≤ (3 / 8 : ℝ) * ((8 : ℝ) ^ ((3 : ℝ) / 2) * (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((3 / 8 : ℝ) * (8 : ℝ) ^ ((3 : ℝ) / 2)) * (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) := by ring
          _ ≤ 17 * (((j : ℝ) + 1) * Real.sqrt (2 * (j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
      calc
        ∑ j ∈ (Finset.range k).filter (fun j => ¬ j < k / 8), f j * a (k - 1 - j)
          ≤ ∑ j ∈ (Finset.range k).filter (fun j => ¬ j < k / 8),
              ((17 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * a (k - 1 - j) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hf_tail j hj) (ha_nonneg _)
        _ = ((17 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
              ∑ j ∈ (Finset.range k).filter (fun j => ¬ j < k / 8), a (k - 1 - j) := by
            rw [← Finset.mul_sum]
        _ ≤ ((17 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) *
              ∑ j ∈ Finset.range k, a (k - 1 - j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j _ _ => ha_nonneg _
        _ = ((17 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * ∑ m ∈ Finset.range k, a m := by
            congr 1
            exact Finset.sum_range_reflect a k
        _ ≤ ((17 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hle : ∑ m ∈ Finset.range k, a m ≤ ∑ m ∈ Finset.range (k + 1), a m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                fun m _ _ => ha_nonneg m
            exact le_trans hle (ha_psum k)
        _ = 68 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by ring
        _ ≤ 70 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hsum_eq : (93 / 100 : ℝ) * (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) +
        70 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) = 1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      field_simp
      try ring
    linarith

/-! ### Part 4: Tree distance and walk counting on G -/

private lemma tree_dist_eq_path_length {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic) (v x : V)
    (P : G.Path v x) : G.dist v x = P.1.length := by
  have hle : G.dist v x ≤ P.1.length := G.dist_le P.1
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist v x
  have huniq : (⟨w.bypass, w.bypass_isPath⟩ : G.Path v x) = P :=
    (hacyc.subsingleton_path _ _).elim _ P
  have hge : P.1.length ≤ G.dist v x := by
    rw [← hw, ← huniq]
    exact SimpleGraph.Walk.length_bypass_le_length w
  omega

private lemma tree_adj_dist_cases {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic) (v x y : V) (hxy : G.Adj x y) :
    G.dist v y = G.dist v x + 1 ∨ G.dist v x = G.dist v y + 1 := by
  obtain ⟨px, hpx⟩ := hconn.exists_isPath v x
  obtain ⟨py, hpy⟩ := hconn.exists_isPath v y
  let Px : G.Path v x := ⟨px, hpx⟩
  let Py : G.Path v y := ⟨py, hpy⟩
  have hdx := tree_dist_eq_path_length G hconn hacyc v x Px
  have hdy := tree_dist_eq_path_length G hconn hacyc v y Py
  by_cases hy : y ∈ Px.1.support
  · -- y lies on Px, so Py = Px.takeUntil y hy and Px = Py.concat hxy.symm
    have htake : (⟨Px.1.takeUntil y hy, Px.2.takeUntil hy⟩ : G.Path v y) = Py :=
      (hacyc.subsingleton_path _ _).elim _ Py
    have hx_not_mem : x ∉ Py.1.support := by
      rw [← htake]
      intro hx
      have hne : y ≠ x := hxy.ne.symm
      have hnd := Px.2.support_nodup
      have hspec := SimpleGraph.Walk.take_spec Px.1 hy
      have hlen_lt : (Px.1.takeUntil y hy).length < Px.1.length := by
        have hdrop_pos : 0 < (Px.1.dropUntil y hy).length := by
          cases hd : Px.1.dropUntil y hy with
          | nil => exact absurd rfl hne
          | cons _ _ => simp
        have hsum := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hsum
        omega
      -- x is the last vertex of Px, so x ∈ takeUntil would give a shorter path v → x
      have hsub : (Px.1.takeUntil y hy).takeUntil x hx = (⟨(Px.1.takeUntil y hy).takeUntil x hx, (Px.2.takeUntil hy).takeUntil hx⟩ : G.Path v x).1 := rfl
      have heqP : (⟨(Px.1.takeUntil y hy).takeUntil x hx, (Px.2.takeUntil hy).takeUntil hx⟩ : G.Path v x) = Px :=
        (hacyc.subsingleton_path _ _).elim _ Px
      have hlen2 : ((Px.1.takeUntil y hy).takeUntil x hx).length ≤ (Px.1.takeUntil y hy).length :=
        SimpleGraph.Walk.length_takeUntil_le_length _ hx
      have hlen3 : ((Px.1.takeUntil y hy).takeUntil x hx).length = Px.1.length :=
        congrArg (fun p : G.Path v x => p.1.length) heqP
      omega
    have hcat_path : (Py.1.concat hxy.symm).IsPath := Py.2.concat hx_not_mem _
    have heqPx : (⟨Py.1.concat hxy.symm, hcat_path⟩ : G.Path v x) = Px :=
      (hacyc.subsingleton_path _ _).elim _ Px
    right
    rw [hdx, hdy, ← heqPx, SimpleGraph.Walk.length_concat]
  · have hcat_path : (Px.1.concat hxy).IsPath := Px.2.concat hy _
    have heqPy : (⟨Px.1.concat hxy, hcat_path⟩ : G.Path v y) = Py :=
      (hacyc.subsingleton_path _ _).elim _ Py
    left
    rw [hdx, hdy, ← heqPy, SimpleGraph.Walk.length_concat]

private lemma tree_exists_unique_parent {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic) (v x : V) (hx : 0 < G.dist v x) :
    ∃! y : V, G.Adj x y ∧ G.dist v y + 1 = G.dist v x := by
  obtain ⟨px, hpx⟩ := hconn.exists_isPath v x
  let Px : G.Path v x := ⟨px, hpx⟩
  have hdx := tree_dist_eq_path_length G hconn hacyc v x Px
  have hne : v ≠ x := by
    intro h; subst h; simp at hx
  cases hrev : Px.1.reverse with
  | nil => exact absurd rfl hne.symm
  | @cons _ y _ hxy q =>
      have hq_path : q.reverse.IsPath := by
        have hp : (SimpleGraph.Walk.cons hxy q).IsPath := by
          rw [← hrev]; exact Px.2.reverse
        exact hp.of_cons.reverse
      have hdy := tree_dist_eq_path_length G hconn hacyc v y ⟨q.reverse, hq_path⟩
      have hlen_rev : Px.1.reverse.length = Px.1.length := SimpleGraph.Walk.length_reverse _
      rw [hrev, SimpleGraph.Walk.length_cons] at hlen_rev
      have hq_len : q.reverse.length = q.length := SimpleGraph.Walk.length_reverse _
      dsimp only at hdy
      refine ⟨y, ⟨hxy, by omega⟩, ?_⟩
      intro y' ⟨hxy', hdy'⟩
      obtain ⟨py', hpy'⟩ := hconn.exists_isPath v y'
      let Py' : G.Path v y' := ⟨py', hpy'⟩
      have hdy'_eq := tree_dist_eq_path_length G hconn hacyc v y' Py'
      have hx_not : x ∉ Py'.1.support := by
        intro hxmem
        have hsub : (⟨Py'.1.takeUntil x hxmem, Py'.2.takeUntil hxmem⟩ : G.Path v x) = Px :=
          (hacyc.subsingleton_path _ _).elim _ Px
        have h1 : (Py'.1.takeUntil x hxmem).length = Px.1.length :=
          congrArg (fun p : G.Path v x => p.1.length) hsub
        have h2 : (Py'.1.takeUntil x hxmem).length ≤ Py'.1.length :=
          SimpleGraph.Walk.length_takeUntil_le_length _ hxmem
        omega
      have hcat : (⟨Py'.1.concat hxy'.symm, Py'.2.concat hx_not _⟩ : G.Path v x) = Px :=
        (hacyc.subsingleton_path _ _).elim _ Px
      have hrev' : (Py'.1.concat hxy'.symm).reverse = Px.1.reverse :=
        congrArg (fun p : G.Path v x => p.1.reverse) hcat
      rw [SimpleGraph.Walk.reverse_concat, hrev] at hrev'
      cases hrev'
      rfl

lemma walk_ncard_eq_treeWalk {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (v : V) :
    ∀ (n : ℕ) (x : V),
      {p : G.Walk x v | p.length = n}.ncard = treeWalk (G.neighborSet v).ncard (G.dist v x) n := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [walk_ncard_zero]
      by_cases hxv : x = v
      · subst hxv
        simp [treeWalk]
      · have hpos : 0 < G.dist v x := by
          by_contra h0
          push Not at h0
          have hzero : G.dist v x = 0 := Nat.eq_zero_of_le_zero h0
          exact hxv ((hconn.dist_eq_zero_iff).mp hzero).symm
        cases hd : G.dist v x with
        | zero => omega
        | succ h => simp [hxv, treeWalk]
  | succ n ih =>
      intro x
      rw [walk_ncard_succ G hfin n x v]
      have hdeg_x : (hfin x).toFinset.card = (G.neighborSet v).ncard := by
        rw [← Set.ncard_eq_toFinset_card _ (hfin x)]
        exact deg_eq_const G htrans v x
      cases hdx : G.dist v x with
      | zero =>
          have hxv : x = v := ((hconn.dist_eq_zero_iff).mp hdx).symm
          subst hxv
          simp only [treeWalk]
          have hall : ∀ y ∈ (hfin x).toFinset, G.dist x y = 1 := by
            intro y hy
            have hadj : G.Adj x y := (hfin x).mem_toFinset.mp hy
            rcases tree_adj_dist_cases G hconn hacyc x x y hadj with h1 | h2
            · rw [SimpleGraph.dist_self, zero_add] at h1; exact h1
            · rw [SimpleGraph.dist_self] at h2; omega
          calc
            ∑ y ∈ (hfin x).toFinset, {q : G.Walk y x | q.length = n}.ncard
              = ∑ y ∈ (hfin x).toFinset, treeWalk (G.neighborSet x).ncard 1 n := by
                refine Finset.sum_congr rfl fun y hy => ?_
                rw [ih y, hall y hy]
            _ = (G.neighborSet x).ncard * treeWalk (G.neighborSet x).ncard 1 n := by
                rw [Finset.sum_const, smul_eq_mul, hdeg_x]
      | succ h =>
          simp only [treeWalk]
          obtain ⟨y₀, ⟨hxy₀, hdy₀⟩, huniq⟩ := tree_exists_unique_parent G hconn hacyc v x (by omega)
          have hy₀_mem : y₀ ∈ (hfin x).toFinset := (hfin x).mem_toFinset.mpr hxy₀
          rw [← Finset.add_sum_erase _ _ hy₀_mem]
          have hdy₀_eq : G.dist v y₀ = h := by omega
          have hfirst : {q : G.Walk y₀ v | q.length = n}.ncard =
              treeWalk (G.neighborSet v).ncard h n := by
            rw [ih y₀, hdy₀_eq]
          have hrest : ∀ y ∈ (hfin x).toFinset.erase y₀, G.dist v y = h + 2 := by
            intro y hy
            have hy_ne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
            have hadj : G.Adj x y := (hfin x).mem_toFinset.mp (Finset.mem_erase.mp hy).2
            rcases tree_adj_dist_cases G hconn hacyc v x y hadj with h1 | h2
            · omega
            · exfalso
              exact hy_ne (huniq y ⟨hadj, by omega⟩)
          have hcard_erase : ((hfin x).toFinset.erase y₀).card = (G.neighborSet v).ncard - 1 := by
            rw [Finset.card_erase_of_mem hy₀_mem, hdeg_x]
          rw [hfirst]
          congr 1
          calc
            ∑ y ∈ (hfin x).toFinset.erase y₀, {q : G.Walk y v | q.length = n}.ncard
              = ∑ _y ∈ (hfin x).toFinset.erase y₀, treeWalk (G.neighborSet v).ncard (h + 2) n := by
                refine Finset.sum_congr rfl fun y hy => ?_
                rw [ih y, hrest y hy]
            _ = ((G.neighborSet v).ncard - 1) * treeWalk (G.neighborSet v).ncard (h + 2) n := by
                rw [Finset.sum_const, smul_eq_mul, hcard_erase]

/-! ### Part 5: Kesten lower bound on specRad and final IsBigO -/

lemma kesten_lower_bound {V : Type} (G : SimpleGraph V)
    (hconn : G.Connected) (hacyc : G.IsAcyclic)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    (v : V) (hd : 3 ≤ (G.neighborSet v).ncard) :
    2 * Real.sqrt (((G.neighborSet v).ncard - 1 : ℕ) : ℝ) / ((G.neighborSet v).ncard : ℝ) ≤
      specRad G v := by
  let d := (G.neighborSet v).ncard
  let c : ℝ := 2 * Real.sqrt (((d - 1 : ℕ) : ℝ)) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hc_sq : c ^ 2 = 4 * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) ^ 2) := by
    unfold c
    rw [div_pow, mul_pow, Real.sq_sqrt hd1_pos.le]
    ring
  have hret_ge : ∀ k : ℕ, 1 ≤ k →
      c ^ (2 * k) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ≤ retProb G v (2 * k) := by
    intro k hk
    unfold retProb
    have hcnt : {p : G.Walk v v | p.length = 2 * k}.ncard = treeWalk d 0 (2 * k) := by
      have h := walk_ncard_eq_treeWalk G hconn hacyc hfin htrans v (2 * k) v
      simpa using h
    rw [hcnt]
    have hlow1 : (d - 1) ^ k * dyck 0 (2 * k) ≤ treeWalk d 0 (2 * k) := by
      have h1 := cWalk_le_treeWalk d (2 * k) 0
      rw [cWalk_eq_pow_mul_dyck d (2 * k) 0] at h1
      simpa [Nat.sub_zero, Nat.mul_div_right _ (by decide : 0 < 2)] using h1
    have hlow2 : (4 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (dyck 0 (2 * k) : ℝ) := by
      have hcb : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast central_binom_lower k
      have hdy : ((k : ℝ) + 1) * (dyck 0 (2 * k) : ℝ) = (Nat.choose (2 * k) k : ℝ) := by
        exact_mod_cast dyck_zero_mul_succ k
      nlinarith
    have hpow : c ^ (2 * k) = ((4 : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ k / ((d : ℝ) ^ (2 * k)) := by
      rw [pow_mul, hc_sq, div_pow, ← pow_mul]
    rw [hpow]
    have hden1 : (0 : ℝ) < (d : ℝ) ^ (2 * k) := by positivity
    have hden2 : (0 : ℝ) < ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by positivity
    rw [div_div, div_le_div_iff₀ (mul_pos hden1 hden2) hden1]
    have h1 : (4 * ((d - 1 : ℕ) : ℝ)) ^ k ≤
        ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (((d - 1 : ℕ) : ℝ) ^ k * (dyck 0 (2 * k) : ℝ)) := by
      rw [mul_pow]
      nlinarith [pow_nonneg hd1_pos.le k]
    have h2 : (((d - 1 : ℕ) : ℝ) ^ k * (dyck 0 (2 * k) : ℝ)) ≤ (treeWalk d 0 (2 * k) : ℝ) := by
      exact_mod_cast hlow1
    have h3 : (4 * ((d - 1 : ℕ) : ℝ)) ^ k ≤
        ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (treeWalk d 0 (2 * k) : ℝ) :=
      le_trans h1 (mul_le_mul_of_nonneg_left h2 hden2.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hden1.le
    linarith
  -- Take 2k-th root and limsup
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => retProb G v n ^ ((1 : ℝ) / n)) := by
    refine Filter.isBoundedUnder_of ⟨1, fun n => ?_⟩
    by_cases hn : n = 0
    · subst hn; simp
    · exact Real.rpow_le_one (retProb_nonneg G v n) (retProb_le_one G hfin htrans v n) (by positivity)
  -- Show ((k + 1) * (2k + 1))^(-1/(2k)) → 1
  have hroot_tend :
      Tendsto (fun k : ℕ => c * ((((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (k : ℝ)))))
        atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ => (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
        atTop (𝓝 1) := by
      -- Squeeze between ((2k+2)^2)^(-1/(2k)) = (2k+2)^(-1/k) and 1
      have hlog : Tendsto (fun k : ℕ => (-(1 : ℝ) / (2 * (k : ℝ))) *
          Real.log (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) atTop (𝓝 0) := by
        have hsq : ∀ᶠ k : ℕ in atTop,
            |(-(1 : ℝ) / (2 * (k : ℝ))) * Real.log (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))| ≤
              2 * Real.log (2 * (k : ℝ) + 2) / (2 * (k : ℝ)) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with k hk
          have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
          have hpos : (1 : ℝ) ≤ ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by nlinarith
          have hlog_nn : 0 ≤ Real.log (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := Real.log_nonneg hpos
          have hle_sq : ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) + 2) ^ 2 := by nlinarith
          have hlog_le : Real.log (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ≤
              2 * Real.log (2 * (k : ℝ) + 2) := by
            have := Real.log_le_log (by positivity) hle_sq
            rw [Real.log_pow] at this
            simpa using this
          rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * k),
            abs_of_nonneg hlog_nn, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right hlog_le (by positivity)
        have hlim0 : Tendsto (fun k : ℕ => 2 * Real.log (2 * (k : ℝ) + 2) / (2 * (k : ℝ))) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun k : ℕ => 4 / Real.sqrt (k : ℝ)) ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
            have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
            have hlog_nn : 0 ≤ Real.log (2 * (k : ℝ) + 2) := Real.log_nonneg (by linarith)
            have hlog_sqrt : Real.log (2 * (k : ℝ) + 2) ≤ 4 * Real.sqrt (k : ℝ) := by
              have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Real.sqrt (2 * (k : ℝ) + 2))
              have h2 : Real.log (2 * (k : ℝ) + 2) = 2 * Real.log (Real.sqrt (2 * (k : ℝ) + 2)) := by
                rw [Real.log_sqrt (by positivity)]; ring
              have h3 : Real.sqrt (2 * (k : ℝ) + 2) ≤ 2 * Real.sqrt (k : ℝ) := by
                rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt k)]
                apply Real.sqrt_le_sqrt
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                linarith
              linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hlog_nn) (by positivity))]
            have hrew : 2 * Real.log (2 * (k : ℝ) + 2) / (2 * (k : ℝ)) =
                Real.log (2 * (k : ℝ) + 2) / (k : ℝ) := by ring
            rw [hrew]
            calc
              Real.log (2 * (k : ℝ) + 2) / (k : ℝ)
                ≤ (4 * Real.sqrt (k : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right hlog_sqrt (by positivity)
              _ = (4 * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
                rw [Real.mul_self_sqrt (by positivity)]
              _ = 4 / Real.sqrt (k : ℝ) := by
                have hs : Real.sqrt (k : ℝ) ≠ 0 := by positivity
                field_simp
          · have hsqrt : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
              Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
            exact tendsto_const_nhds.div_atTop hsqrt
        exact squeeze_zero_norm' hsq hlim0
      have hexp := (Real.continuous_exp.tendsto 0).comp hlog
      rw [Real.exp_zero] at hexp
      refine hexp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k _
      dsimp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos (by positivity)]
      congr 1
      ring
    simpa using h1.const_mul c
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ᶠ k : ℕ in atTop,
      c - ε < c * ((((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) :=
    hroot_tend.eventually (Ioi_mem_nhds (by linarith))
  have hev : ∀ᶠ k : ℕ in atTop,
      c - ε ≤ retProb G v (2 * k) ^ ((1 : ℝ) / (2 * k : ℕ)) := by
    filter_upwards [hlt, Filter.eventually_ge_atTop 1] with k h1 hk
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr := Real.rpow_le_rpow (by positivity) (hret_ge k hk) (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 * k : ℕ))
    have hlhs : (c ^ (2 * k) / (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) ^ ((1 : ℝ) / (2 * k : ℕ)) =
        c * ((((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast c (2 * k),
        ← Real.rpow_mul (by positivity)]
      have h1_eq : ((2 * k : ℕ) : ℝ) * ((1 : ℝ) / ((2 * k : ℕ) : ℝ)) = 1 := by
        have hne : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h1_eq, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      congr 2
      push_cast
      ring
    rw [hlhs] at hr
    exact le_trans h1.le hr
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hfreq : ∃ᶠ n : ℕ in atTop, c - ε ≤ retProb G v n ^ ((1 : ℝ) / n) := by
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 * max M N, by omega, hM (max M N) (le_max_left M N)⟩
  have hlim : c - ε ≤ specRad G v := Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

end OMA.P_arxiv_2106_03174_R3_H2

theorem OMA.solution : OMA.R_arxiv_2106_03174_R3.H2 := by
  intro V G hconn hacyc hfin htrans v hd _hsumm hrho_pos _hrho_lt _hanti
  let d := (G.neighborSet v).ncard
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hkesten := OMA.P_arxiv_2106_03174_R3_H2.kesten_lower_bound G hconn hacyc hfin htrans v hd
  have hsq : 4 * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) ^ 2) ≤ OMA.S_arxiv_2106_03174.specRad G v ^ 2 := by
    have h1 : (2 * Real.sqrt (((d - 1 : ℕ) : ℝ)) / (d : ℝ)) ^ 2 ≤
        OMA.S_arxiv_2106_03174.specRad G v ^ 2 :=
      pow_le_pow_left₀ (by positivity) hkesten 2
    have h2 : (2 * Real.sqrt (((d - 1 : ℕ) : ℝ)) / (d : ℝ)) ^ 2 =
        4 * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hd1_pos.le]
      ring
    linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨1000, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Real.norm_of_nonneg (OMA.R_arxiv_2106_03174_R3.retProb_nonneg G v (2 * k)),
    Real.norm_of_nonneg (by positivity)]
  unfold OMA.S_arxiv_2106_03174.retProb
  have hcnt : {p : G.Walk v v | p.length = 2 * k}.ncard =
      OMA.P_arxiv_2106_03174_R3_H2.treeWalk d 0 (2 * k) := by
    have h := OMA.P_arxiv_2106_03174_R3_H2.walk_ncard_eq_treeWalk G hconn hacyc hfin htrans v (2 * k) v
    simpa using h
  rw [hcnt]
  have hnorm := OMA.P_arxiv_2106_03174_R3_H2.treeWalk_normalized_bound d hd k
  have hpow_le : (4 * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) ^ 2)) ^ k ≤
      OMA.S_arxiv_2106_03174.specRad G v ^ (2 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hsq k
  have hrew : (OMA.P_arxiv_2106_03174_R3_H2.treeWalk d 0 (2 * k) : ℝ) / (d : ℝ) ^ (2 * k) =
      ((OMA.P_arxiv_2106_03174_R3_H2.treeWalk d 0 (2 * k) : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) ^ k) *
        (4 * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) ^ 2)) ^ k := by
    rw [div_pow, ← pow_mul]
    have h1 : (4 * ((d - 1 : ℕ) : ℝ)) ^ k ≠ 0 := by positivity
    have h2 : (d : ℝ) ^ (2 * k) ≠ 0 := by positivity
    field_simp
  rw [hrew]
  have hk_pow : (1 : ℝ) / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ (k : ℝ) ^ ((-3 : ℝ) / 2) := by
    have h1 : (k : ℝ) ^ ((3 : ℝ) / 2) ≤ ((k : ℝ) + 1) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [show (-3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  calc
    ((OMA.P_arxiv_2106_03174_R3_H2.treeWalk d 0 (2 * k) : ℝ) / (4 * ((d - 1 : ℕ) : ℝ)) ^ k) *
        (4 * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) ^ 2)) ^ k
      ≤ (1000 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2)) * OMA.S_arxiv_2106_03174.specRad G v ^ (2 * k) :=
        mul_le_mul hnorm hpow_le (by positivity) (by positivity)
    _ = 1000 * (OMA.S_arxiv_2106_03174.specRad G v ^ (2 * k) * (1 / ((k : ℝ) + 1) ^ ((3 : ℝ) / 2))) := by ring
    _ ≤ 1000 * (OMA.S_arxiv_2106_03174.specRad G v ^ (2 * k) * (k : ℝ) ^ ((-3 : ℝ) / 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_pow (by positivity)) (by norm_num)
