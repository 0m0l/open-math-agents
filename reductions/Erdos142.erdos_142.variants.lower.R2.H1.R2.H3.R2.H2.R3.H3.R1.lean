import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3

/-!
# Reduction by the finite cube inequality

The six-term progression implication supplies the five-term implication.
Integer representatives transfer the interval bound to prime cyclic groups.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1

open Filter Real Finset
open scoped BigOperators

private theorem sum_shift_mul {G : Type*} [Fintype G] [AddGroup G]
    (v : G → ℝ) :
    (∑ h : G, ∑ x : G, v x * v (x + h)) = (∑ x : G, v x) ^ 2 := by
  classical
  rw [Finset.sum_comm]
  calc
    (∑ x : G, ∑ h : G, v x * v (x + h)) =
        ∑ x : G, v x * (∑ y : G, v y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      let e : G ≃ G :=
        { toFun := fun h => x + h
          invFun := fun y => -x + y
          left_inv := fun h => by simp [← add_assoc]
          right_inv := fun y => by simp [← add_assoc] }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = (∑ x : G, v x) ^ 2 := by rw [pow_two, Finset.sum_mul]

private theorem sq_sum_le {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i : ι, v i) ^ 2 ≤ (Fintype.card ι : ℝ) * (∑ i : ι, v i ^ 2) := by
  classical
  let T : ℝ := ∑ i : ι, v i
  let U : ℝ := ∑ i : ι, v i ^ 2
  let n : ℝ := Fintype.card ι
  have hrow (i : ι) : 2 * v i * T ≤ n * v i ^ 2 + U := by
    have hterm (j : ι) : 2 * v i * v j ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith only [sq_nonneg (v i - v j)]
    have hs : (∑ j : ι, 2 * v i * v j) ≤
        (∑ j : ι, (v i ^ 2 + v j ^ 2)) :=
      Finset.sum_le_sum fun j _ => hterm j
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    simpa only [T, U, n, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  have hs : (∑ i : ι, 2 * v i * T) ≤ (∑ i : ι, (n * v i ^ 2 + U)) :=
    Finset.sum_le_sum fun i _ => hrow i
  have hleft : (∑ i : ι, 2 * v i * T) = 2 * T * T := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hright : (∑ i : ι, (n * v i ^ 2 + U)) = n * U + n * U := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, U, n]
  rw [hleft, hright] at hs
  change T ^ 2 ≤ n * U
  nlinarith only [hs]

private theorem cube_face_bound {G : Type*} [Fintype G] [AddGroup G]
    (v : G → G → G → G → G → ℝ) :
    (∑ a : G, ∑ b : G, ∑ c : G, ∑ d : G, ∑ x : G, v a b c d x) ^ 2 ≤
      (Fintype.card G : ℝ) ^ 4 *
        (∑ a : G, ∑ b : G, ∑ c : G, ∑ d : G, ∑ h : G, ∑ x : G,
          v a b c d x * v a b c d (x + h)) := by
  classical
  let V : G × G × G × G → ℝ :=
    fun t => ∑ x : G, v t.1 t.2.1 t.2.2.1 t.2.2.2 x
  have hcard : (Fintype.card (G × G × G × G) : ℝ) = (Fintype.card G : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, Nat.cast_mul]
    ring
  have hshift (a b c d : G) :
      (∑ h : G, ∑ x : G, v a b c d x * v a b c d (x + h)) =
        (∑ x : G, v a b c d x) ^ 2 :=
    sum_shift_mul (v a b c d)
  simp only [hshift]
  simpa only [V, Fintype.sum_prod_type, hcard] using (sq_sum_le V)

private theorem sixth_threshold {Q u v s t : ℝ} (hQ : 0 < Q)
    (hv : 0 ≤ v) (hvu : v ≤ u)
    (h : Q ^ 5 * u ^ 16 ≤ s) (hc : s ^ 2 ≤ Q ^ 4 * t) :
    Q ^ 6 * v ^ 32 ≤ t := by
  have hl : Q ^ 5 * v ^ 16 ≤ s :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hvu 16)
      (pow_nonneg hQ.le 5)).trans h
  have hs : (Q ^ 5 * v ^ 16) ^ 2 ≤ Q ^ 4 * t :=
    (pow_le_pow_left₀
      (mul_nonneg (pow_nonneg hQ.le 5) (pow_nonneg hv 16)) hl 2).trans hc
  apply le_of_not_gt
  intro hlt
  have hm := mul_lt_mul_of_pos_left hlt (pow_pos hQ 4)
  have heq : Q ^ 4 * (Q ^ 6 * v ^ 32) = (Q ^ 5 * v ^ 16) ^ 2 := by ring
  rw [heq] at hm
  exact (not_lt_of_ge hs) hm

def H1 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 := fun (h₁ x : ZMod q) => f x * f (x + h₁)
      let g2 := fun (h₁ h₂ x : ZMod q) => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 := fun (h₁ h₂ h₃ x : ZMod q) => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 := fun (h₁ h₂ h₃ h₄ x : ZMod q) => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
          ∑ h₅ : ZMod q, ∑ x : ZMod q,
            g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E

def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ x ∈ S, x < N) →
      (¬ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ S) →
      (S.card : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 5

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3.H3 := by
  intro h6 hinterval
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3.H3
  refine ⟨?_, h6, ?_⟩
  · obtain ⟨A, c, hA, hc, hev⟩ := h6
    refine ⟨A, c, hA, hc, ?_⟩
    filter_upwards [hev] with q hq
    intro hprime E
    letI : Fact q.Prime := hprime
    have hqPrime : q.Prime := hprime.out
    letI : NeZero q := ⟨hqPrime.ne_zero⟩
    try dsimp only
    intro hsize hsmall
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 := fun (h₁ x : ZMod q) => f x * f (x + h₁)
    let g2 := fun (h₁ h₂ x : ZMod q) => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 := fun (h₁ h₂ h₃ x : ZMod q) => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 := fun (h₁ h₂ h₃ h₄ x : ZMod q) => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.pos
    have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hqPos.le
    have hα1 : α ≤ 1 := by
      change (E.card : ℝ) / (q : ℝ) ≤ 1
      rw [div_le_one hqPos]
      exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card q)
    have hpow : α ^ 6 ≤ α ^ 5 := by
      calc
        α ^ 6 = α ^ 5 * α := by rw [pow_succ]
        _ ≤ α ^ 5 * 1 := mul_le_mul_of_nonneg_left hα1 (pow_nonneg hα0 5)
        _ = α ^ 5 := mul_one _
    have hbase : α ^ 6 / 12 ≤ α ^ 5 / 10 := by
      linarith only [hpow, pow_nonneg hα0 5]
    have hbase0 : 0 ≤ α ^ 6 / 12 :=
      div_nonneg (pow_nonneg hα0 6) (by norm_num)
    have h4 : (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
          ∑ x : ZMod q, g4 h₁ h₂ h₃ h₄ x := by
      simpa only [g4, g3, g2, g1, f, α, add_assoc, add_left_comm, add_comm, mul_assoc]
        using hsmall
    have hcube := cube_face_bound g4
    rw [ZMod.card q] at hcube
    have hlarge := sixth_threshold hqPos hbase0 hbase h4 hcube
    obtain ⟨a, d, hd, hmem⟩ := @hq hprime E hsize hlarge
    exact ⟨a, d, hd, fun i hi => hmem i (by omega)⟩
  · intro k hk
    obtain ⟨C, hC, hev⟩ := hinterval k hk
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev] with p hp
    intro hpPrime E hE
    letI : NeZero p := ⟨hpPrime.ne_zero⟩
    let S : Finset ℕ := E.image ZMod.val
    have hSlt : ∀ n ∈ S, n < p := by
      intro n hn
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (show n ∈ E.image ZMod.val from hn)
      exact ZMod.val_lt x
    have hcard : S.card = E.card := by
      have hinj : Function.Injective (ZMod.val : ZMod p → ℕ) := by
        intro x y hxy
        simpa only [ZMod.natCast_zmod_val] using
          congrArg (fun n : ℕ => (n : ZMod p)) hxy
      exact Finset.card_image_of_injective E hinj
    have hfree : ¬ ∃ a d : ℕ, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + i * d ∈ S := by
      rintro ⟨a, d, hd, hmem⟩
      have hdp : d < p := by
        have hsecond := hSlt _ (hmem 1 (by omega))
        omega
      have hdmod : (d : ZMod p) ≠ 0 := by
        intro hz
        apply hd
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hdp] using
          congrArg (ZMod.val : ZMod p → ℕ) hz
      apply hE
      refine ⟨(a : ZMod p), (d : ZMod p), hdmod, ?_⟩
      intro i hi
      obtain ⟨x, hx, hval⟩ := Finset.mem_image.mp
        (show a + i * d ∈ E.image ZMod.val from hmem i hi)
      have hcast : x = (a : ZMod p) + (i : ZMod p) * (d : ZMod p) := by
        simpa only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] using
          congrArg (fun n : ℕ => (n : ZMod p)) hval
      exact hcast ▸ hx
    simpa only [hcard] using hp S hSlt hfree

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3_H3_R1
