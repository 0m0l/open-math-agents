import OMAReductions.R_mo_514705_R2
import Mathlib

-- Reduction mo-514705.R2.H2.R2 of step mo-514705.R2.H2
-- Credit: @MacChan1203

/-!
In degree one the remaining task is a finite linear feasibility problem for
each family. A single nonzero nonnegative multiplier vector must balance
the columns indexed by singleton monomials. It need not select a single
coordinate that works for all inputs.

In higher degree it suffices to check positive integral weights without ties.
Round down on a common grid and use the coordinate index as a distinct
offset inside each cell. Homogeneity clears the denominator. The finite
union of the closed winning regions also contains all boundary inputs.
-/

namespace OMA.R_mo_514705_R2_H2_R2

open Finset

variable {n : ℕ}

private lemma linear_rows (S : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ A ∈ S, ∑ B ∈ (T A).powersetCard 1, ∏ j ∈ B, x j) =
    ∑ i : Fin n, x i * (∑ A ∈ S, ∑ B ∈ (T A).powersetCard 1,
      ∏ j ∈ B, if j = i then (1 : ℝ) else 0) := by
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (mem_powersetCard.mp hB).2
  simp

private lemma mix (c x : Fin n → ℝ) (M : Fin n → Fin n → ℝ) :
    (∑ k, c k * ∑ i, x i * M k i) = ∑ i, x i * ∑ k, c k * M k i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

private lemma scale_rows (S : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Finset (Fin n)) (m : ℕ) (x : Fin n → ℝ) (d : ℝ) :
    (∑ A ∈ S, ∑ B ∈ (T A).powersetCard m, ∏ i ∈ B, (x i / d)) =
    (∑ A ∈ S, ∑ B ∈ (T A).powersetCard m, ∏ i ∈ B, x i) / d ^ m := by
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => rw [Finset.sum_mul]
  refine sum_congr rfl fun B hB => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, (mem_powersetCard.mp hB).2, div_eq_mul_inv]

private lemma grid (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (w : Fin n → ℕ) (d : ℝ), (∀ i, 0 < w i) ∧ Function.Injective w ∧
      0 < d ∧ dist (fun i => (w i : ℝ) / d) x < ε := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
  let D : ℝ := (N : ℝ) + 1
  have hD : 0 < D := by unfold D; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let b (i : Fin n) := ⌊D * x i⌋₊
  let w (i : Fin n) := b i * n + i.val + 1
  refine ⟨w, D * n, fun i => Nat.succ_pos _, ?_, mul_pos hD hn', ?_⟩
  · intro i j hij
    have step (u v : Fin n) (h : b u < b v) : w u < w v := by
      have hh := Nat.mul_le_mul_right n (show b u + 1 ≤ b v from h)
      rw [Nat.add_mul, one_mul] at hh
      unfold w
      omega
    rcases lt_trichotomy (b i) (b j) with h | h | h
    · exact ((step i j h).ne hij).elim
    · unfold w at hij
      rw [h] at hij
      exact Fin.ext (by omega)
    · exact ((step j i h).ne hij.symm).elim
  · apply (dist_pi_lt_iff he).2
    intro i
    have lo : (b i : ℝ) ≤ D * x i := Nat.floor_le (mul_nonneg hD.le (hx i))
    have hi : D * x i < (b i : ℝ) + 1 := Nat.lt_floor_add_one _
    have off : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast (show i.val + 1 ≤ n from i.isLt)
    have off0 : (0 : ℝ) ≤ i.val := by positivity
    have hε : 1 < ε * D := (div_lt_iff₀ hD).mp hN
    have hd := mul_pos hD hn'
    rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
    change -ε + x i < (w i : ℝ) / (D * n) ∧ (w i : ℝ) / (D * n) < ε + x i
    rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
    unfold w
    push_cast
    constructor
    · nlinarith only [mul_lt_mul_of_pos_right hi hn', mul_lt_mul_of_pos_right hε hn', off0]
    · nlinarith only [mul_le_mul_of_nonneg_right lo hn'.le, mul_lt_mul_of_pos_right hε hn', off]

private lemma average (c x : Fin n → ℝ)
    (S : Fin n → Finset (Finset (Fin n))) (T : Fin n → Finset (Fin n) → Finset (Fin n)) :
    (∑ k, c k * (∑ A ∈ S k, ∑ B ∈ (T k A).powersetCard 1, ∏ j ∈ B, x j)) =
    ∑ i, x i * ∑ k, c k * (∑ A ∈ S k, ∑ B ∈ (T k A).powersetCard 1,
      ∏ j ∈ B, if j = i then (1 : ℝ) else 0) := by
  rw [← mix c x (fun k i => ∑ A ∈ S k, ∑ B ∈ (T k A).powersetCard 1,
    ∏ j ∈ B, if j = i then (1 : ℝ) else 0)]
  exact sum_congr rfl fun k _ => congrArg (c k * ·) (linear_rows (S k) (T k) x)

def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 1 < n →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
    (∀ G : Fin 5 → Finset (Fin n), (∀ i, G i ∈ F) →
      ∃ A ∈ F, ∀ I : Finset (Fin 5), A ≠ I.biUnion G) →
    ∃ c : Fin n → ℝ, (∀ k, 0 ≤ c k) ∧ (∃ k, 0 < c k) ∧ ∀ i : Fin n,
      (∑ k, c k * (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard 1,
        ∏ j ∈ B, if j = i then (1 : ℝ) else 0)) ≤
      ∑ k, c k * (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard 1,
        ∏ j ∈ B, if j = i then (1 : ℝ) else 0)

def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (w : Fin n → ℕ),
    2 ≤ m → m < n → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
    (∀ G : Fin 5 → Finset (Fin n), (∀ i, G i ∈ F) →
      ∃ A ∈ F, ∀ I : Finset (Fin 5), A ≠ I.biUnion G) →
    (∀ i, 0 < w i) → Function.Injective w → ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, (w i : ℝ)) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, (w i : ℝ)

theorem main : H1 → H2 → OMA.R_mo_514705_R2.H2 := by
  intro h1 h2 n m F x hm hmn hc hf hg hx
  by_cases he : m = 1
  · subst m
    obtain ⟨c, hcn, ⟨k, hk⟩, hcol⟩ := h1 n F hmn hc hf hg
    by_contra! hbad
    have hlt := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun j => c j * (∑ A ∈ F.filter (j ∈ ·), ∑ B ∈ (A.erase j).powersetCard 1, ∏ i ∈ B, x i))
      (g := fun j => c j * (∑ A ∈ F.filter (j ∉ ·), ∑ B ∈ A.powersetCard 1, ∏ i ∈ B, x i))
      (fun j _ => mul_le_mul_of_nonneg_left (hbad j).le (hcn j))
      ⟨k, mem_univ _, mul_lt_mul_of_pos_left (hbad k) hk⟩
    rw [average c x (fun j => F.filter (j ∈ ·)) (fun j A => A.erase j),
        average c x (fun j => F.filter (j ∉ ·)) (fun _ A => A)] at hlt
    exact hlt.not_ge (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol i) (hx i))
  · let L (k : Fin n) (y : Fin n → ℝ) :=
      ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, y i
    let R (k : Fin n) (y : Fin n → ℝ) :=
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, y i
    let W := ⋃ k : Fin n, {y : Fin n → ℝ | L k y ≤ R k y}
    have closed : IsClosed W := by
      apply isClosed_iUnion_of_finite
      intro k
      exact isClosed_le (show Continuous (L k) by unfold L; fun_prop)
        (show Continuous (R k) by unfold R; fun_prop)
    suffices hw : x ∈ W by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
      exact ⟨k, hk⟩
    rw [← closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, d, hw, hinj, hd, hdist⟩ := grid (by omega) x hx ε hε
    obtain ⟨k, hk⟩ := h2 n m F w (by omega) hmn hc hf hg hw hinj
    refine ⟨fun i => (w i : ℝ) / d, Set.mem_iUnion.mpr ⟨k, ?_⟩, ?_⟩
    · change L k (fun i => (w i : ℝ) / d) ≤ R k (fun i => (w i : ℝ) / d)
      unfold L R
      rw [scale_rows (F.filter (k ∉ ·)) (fun A => A) m (fun i => (w i : ℝ)) d,
          scale_rows (F.filter (k ∈ ·)) (fun A => A.erase k) m (fun i => (w i : ℝ)) d]
      exact div_le_div_of_nonneg_right hk (pow_nonneg hd.le m)
    · rwa [dist_comm]

end OMA.R_mo_514705_R2_H2_R2
