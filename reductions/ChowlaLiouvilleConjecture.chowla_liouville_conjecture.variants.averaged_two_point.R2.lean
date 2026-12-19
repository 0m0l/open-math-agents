import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib

open Finset Filter
open scoped BigOperators

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2

/-- Sparse-scale cancellation. For each accuracy, arbitrarily large fixed
block lengths work, with a threshold in N depending on that length. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ M : ℕ, ∃ K : ℕ, M ≤ K ∧ ∀ᶠ N : ℕ in atTop,
    (∑ j ∈ range K, |∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n *
      ArithmeticFunction.liouville (n + (j + 1)) : ℝ)|) ≤ η * (K : ℝ) * N

/-- A finite inequality for any bounded sequence. In a block of K translates,
the inner product of two length-N vectors at distance d is a correlation
cut short by d terms. Summing the K-d pairs at distance d and bounding
the omitted endpoints gives the last term. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, |a n| ≤ 1) → ∀ K N q : ℕ, 0 < K → q+K ≤ N →
    let C (h : ℕ) := |∑ n ∈ Icc 1 N, a n * a (n+h)|
    (∑ j ∈ range K, C (q+j+1))^2 ≤
      2*(K : ℝ)*(N : ℝ)^2 + 4*(K : ℝ)*N*(∑ j ∈ range K, C (j+1)) + (K : ℝ)^3*N

/-- A fixed-shift estimate may use a different N threshold for every shift. -/
lemma sparse_of_fixed (fixed : ∀ h : ℕ, 0 < h → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    |∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n *
      ArithmeticFunction.liouville (n+h) : ℝ)| ≤ η*N) : H1 := by
  intro η hη M
  refine ⟨M,le_rfl,?_⟩
  have simultaneous : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range M,
      |∑ n ∈ Icc 1 N, (ArithmeticFunction.liouville n *
        ArithmeticFunction.liouville (n+(j+1)) : ℝ)| ≤ η*N :=
    (eventually_all_finset _).2 (fun j _ => fixed (j+1) (Nat.succ_pos _) η hη)
  filter_upwards [simultaneous] with N hN
  refine (sum_le_sum hN).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul]
  ring

lemma translated_of_gram (gram : H2) (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (u : ℝ) (hu : 0 < u) (K N : ℕ) (hk : 0 < K)
    (largeK : (2 : ℝ) ≤ u^2*K) (fit : (K : ℝ) ≤ u^2*N)
    (initial : (∑ j ∈ range K, |∑ n ∈ Icc 1 N, a n * a (n+(j+1))|) ≤ u^2*K*N)
    (q : ℕ) (room : q+K ≤ N) :
    (∑ j ∈ range K, |∑ n ∈ Icc 1 N, a n * a (n+(q+j+1))|) ≤ 3*u*K*N := by
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (gram a ha K N q hk room).trans ?_
  nlinarith only [
    mul_le_mul_of_nonneg_right largeK (show 0 ≤ (K : ℝ)*(N : ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_left initial (show 0 ≤ 4*(K : ℝ)*N by positivity),
    mul_le_mul_of_nonneg_right fit (show 0 ≤ (K : ℝ)^2*N by positivity),
    sq_nonneg (u*(K : ℝ)*N)]

lemma icc_shift (f : ℕ → ℝ) (H : ℕ) :
    (∑ h ∈ Icc 1 H, f h) = ∑ j ∈ range H, f (j+1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have eqset : Icc 1 (H+1) = insert (H+1) (Icc 1 H) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have absent : H+1 ∉ Icc 1 H := by simp
    rw [eqset,sum_insert absent,sum_range_succ,ih]
    ac_rfl

lemma sum_blocks (f : ℕ → ℝ) (K : ℕ) (c : ℝ) (b : ℕ) :
    (∀ j < b, (∑ i ∈ range K, f (j*K+i)) ≤ c) →
    (∑ i ∈ range (b*K), f i) ≤ (b : ℝ)*c := by
  induction b with
  | zero => simp
  | succ b ih =>
    intro h
    rw [Nat.succ_mul,sum_range_add]
    calc
      _ ≤ (b : ℝ)*c + c :=
        add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h b (Nat.lt_succ_self _))
      _ = _ := by push_cast; ring

lemma padded_size (H K : ℕ) (hk : 0 < K) (hle : K ≤ H) :
    H ≤ (H/K+1)*K ∧ (H/K+1)*K ≤ 2*H := by
  have hmod := Nat.mod_lt H hk
  have hdiv := Nat.mod_add_div H K
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (H/K) K]
  omega

theorem main : H1 → H2 → type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point := by
  intro sparse translated ε hε
  let u : ℝ := ε/12
  have hu : 0 < u := by dsimp [u]; positivity
  have hu2 : 0 < u^2 := sq_pos_of_pos hu
  obtain ⟨M,hM⟩ := exists_nat_gt (2/u^2)
  obtain ⟨K,hMK,good⟩ := sparse (u^2) hu2 M
  have hkR : 2/u^2 < (K : ℝ) := hM.trans_le (by exact_mod_cast hMK)
  have hkpos : (0 : ℝ) < K := lt_trans (by positivity : 0 < 2/u^2) hkR
  have hk : 0 < K := by exact_mod_cast hkpos
  have largeK : (2 : ℝ) ≤ u^2 * K := by
    have h := (div_lt_iff₀ hu2).mp hkR
    linarith [mul_comm (K : ℝ) (u^2)]
  let a : ℕ → ℝ := fun n => ArithmeticFunction.liouville n
  have bounded (n : ℕ) : |a n| ≤ 1 := by
    by_cases hn : n = 0
    · subst n; simp [a]
    · simp [a,ArithmeticFunction.liouville_apply hn,abs_pow]
  filter_upwards [eventually_ge_atTop K] with H hH
  obtain ⟨P,hP⟩ := exists_nat_gt ((K : ℝ)/u^2)
  filter_upwards [good,eventually_ge_atTop (2*H),eventually_ge_atTop P] with N small room bigN
  have hHr : (0 : ℝ) < H := by exact_mod_cast (lt_of_lt_of_le hk hH)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have fit : (K : ℝ) ≤ u^2*N := by
    have q : (K : ℝ)/u^2 < N := hP.trans_le (by exact_mod_cast bigN)
    have h := (div_lt_iff₀ hu2).mp q
    linarith [mul_comm (N : ℝ) (u^2)]
  let f (j : ℕ) := |∑ n ∈ Icc 1 N, a n * a (n+(j+1))|
  have initial : (∑ j ∈ range K, f j) ≤ u^2*K*N := by
    simpa only [f,a,Int.cast_mul] using small
  let b := H/K+1
  obtain ⟨cover,size⟩ := padded_size H K hk hH
  have blocks : ∀ j < b, (∑ i ∈ range K, f (j*K+i)) ≤ 3*u*K*N := by
    intro j hj
    have hroom : (j+1)*K ≤ b*K := Nat.mul_le_mul_right K (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hroom
    exact translated_of_gram translated a bounded u hu K N hk largeK fit initial (j*K) (hroom.trans (size.trans room))
  have left : (∑ i ∈ range H, f i) ≤ ∑ i ∈ range (b*K), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono cover) (fun i _ _ => abs_nonneg _)
  have sizeR : (b : ℝ)*(K : ℝ) ≤ 2*(H : ℝ) := by
    change b*K ≤ 2*H at size
    exact_mod_cast size
  have total : (∑ i ∈ range H, f i) ≤ (H : ℝ)*(6*u*N) := by
    refine (left.trans (sum_blocks f K _ b blocks)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right sizeR (show 0 ≤ 3*u*(N : ℝ) by positivity)]
  rw [icc_shift,← Finset.sum_div]
  apply (div_lt_iff₀ hHr).2
  apply (div_lt_iff₀ hNr).2
  have strict : (H : ℝ)*(6*u*N) < ε*H*N := by
    dsimp [u]
    nlinarith only [mul_pos (mul_pos hε hHr) hNr]
  simpa only [f,a,Int.cast_mul] using total.trans_lt strict

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R2
