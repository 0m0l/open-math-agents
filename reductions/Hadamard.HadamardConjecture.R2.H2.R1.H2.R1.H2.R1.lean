import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1

-- Credit: @KOTATOYADA
-- Integer packing formulation. The row sums force every shift inequality
-- to be tight. The four rows need not split into two constant-correlation pairs.
namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∃ a b c d : ZMod 23 → ℤ,
    (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
    (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
    ∀ k, (∑ t, (a t * a (t+k) + b t * b (t+k) + c t * c (t+k) + d t * d (t+k))) =
      if k = 0 then 92 else 0

def H2 : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 23 < p → p % 4 = 3 →
    ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ p = q ^ 2 + q + 1) →
    p % 8 = 7 →
    ∃ a b c d : ZMod p → ℤ,
      (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
      4 * (p:ℤ) ≤ (∑ x, a x)^2 + (∑ x, b x)^2 + (∑ x, c x)^2 + (∑ x, d x)^2 ∧
      ∀ k, k ≠ 0 →
        (∑ t, (a t * a (t+k) + b t * b (t+k) + c t * c (t+k) + d t * d (t+k))) ≤ 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem base23 : H1 := by
  let f (l : List ℕ) (x : ZMod 23) : ℤ := if x.val ∈ l then -1 else 1
  have hf (l : List ℕ) (x : ZMod 23) : f l x = 1 ∨ f l x = -1 := by
    unfold f
    split <;> simp
  refine ⟨f [0,1,2,3,4,5,9,12,15,19], f [0,6,9,11,15,16,21],
    f [1,2,3,4,6,8,9,12,13,16,18], f [1,2,3,4,6,8,9,12,13,16,18],
    hf _, hf _, hf _, hf _, ?_⟩
  unfold f
  decide +kernel

theorem mass {p : ℕ} [NeZero p] (f : ZMod p → ℤ) :
    (∑ k, ∑ t, f t * f (t+k)) = (∑ t, f t)^2 := by
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum]
  exact congrArg (fun z => f t * z) (Equiv.sum_comp (Equiv.addLeft t) f)

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1.H2 := by
  intro base pack p inst hp lo mod4 h4 h2 hq mod8
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ :
      ∃ a b c d : ZMod p → ℤ,
      (∀ x, a x = 1 ∨ a x = -1) ∧ (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ x, c x = 1 ∨ c x = -1) ∧ (∀ x, d x = 1 ∨ d x = -1) ∧
      ∀ k, (∑ t, (a t * a (t+k) + b t * b (t+k) + c t * c (t+k) + d t * d (t+k))) =
        if k = 0 then 4 * (p:ℤ) else 0 := by
    rcases lo.eq_or_lt with e|lt
    · subst p
      exact base
    obtain ⟨a,b,c,d,ha,hb,hc,hd,energy,neg⟩ := pack p hp lt mod4 h4 h2 hq mod8
    refine ⟨a,b,c,d,ha,hb,hc,hd,?_⟩
    let C (k : ZMod p) := ∑ t, (a t * a (t+k) + b t * b (t+k) + c t * c (t+k) + d t * d (t+k))
    let T (k : ZMod p) := if k = 0 then 4 * (p:ℤ) else 0
    have upper (k) : C k ≤ T k := by
      by_cases h : k = 0
      · subst k
        have unit (z : ℤ) (hz : z = 1 ∨ z = -1) : z*z = 1 := by rcases hz with rfl|rfl <;> decide
        simp only [C,T,add_zero,unit _ (ha _),unit _ (hb _),unit _ (hc _),unit _ (hd _),
          if_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
        linarith
      · simpa [T,h] using (show C k ≤ 0 from neg k h)
    have lower : (∑ k, T k) ≤ ∑ k, C k := by
      simp only [T,C,sum_ite_eq',mem_univ,if_true,sum_add_distrib,mass]
      exact energy
    intro k
    change C k = T k
    exact (upper k).eq_of_not_lt fun h => (not_lt_of_ge lower)
      (sum_lt_sum (fun i _ => upper i) ⟨k,mem_univ _,h⟩)
  have castSign (z : ℤ) (hz : z = 1 ∨ z = -1) : (z:ℝ) ∈ ({1,-1} : Finset ℝ) := by
    rcases hz with rfl|rfl <;> simp
  refine ⟨fun x => a x, fun x => b x, fun x => c x, fun x => d x,
    fun x => castSign _ (ha x),fun x => castSign _ (hb x),
    fun x => castSign _ (hc x),fun x => castSign _ (hd x),?_⟩
  intro k
  simpa [Int.cast_sum,apply_ite] using congrArg (fun z : ℤ => (z:ℝ)) (he k)

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1_H2_R1
