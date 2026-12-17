import OMAReductions.R_mo_281138_R1

/-!
# Proof of mo-281138.R1.H3

We prove that the mean arithmetic value of a uniformly random legal ordered arithmetic formula
with `n` leaves satisfies
`mean (fiber leaves n) value / ((Real.sqrt 2 - 1) / (3 / Real.sqrt 5 - 1)) ^ n → K`
for an explicit positive constant `K > 0`.

## Proof outline
1. Structural induction shows that every legal formula `t` satisfies `1 ≤ leaves t`,
   `t ∈ bounded (leaves t)`, and `1 < value t ↔ 1 < leaves t`. Thus `fiber leaves n` decomposes
   disjointly into `add` pairs (`1 ≤ k ≤ n - 1`) and `mul` pairs (`2 ≤ k ≤ n - 2`), yielding
   exact quadratic identities in `PowerSeries ℝ` for `A = ∑ a_n X^n` and `B = ∑ b_n X^n`:
   `A = X + A^2 + (A - X)^2` and `B = X + 2 A B + (B - X)^2`.
2. Using the formal derivative `PowerSeries.derivative ℝ`, we prove purely algebraically that the
   binomial series `cS` for `(1 - X)^{1/2}` and `dS` for `(1 - X)^{-1/2}` satisfy
   `cS^2 = 1 - X` and `(1 - X) * dS^2 = 1`, and that `|c n| * n^2` is monotone increasing for
   `n ≥ 1` (giving `|c (n - k) / c n| ≤ 4` for `k ≤ n / 2` and `|c n| ≥ 1 / (2 n^2)` without
   Stirling's formula).
3. Factoring `1 - 4 X - 4 X^2 = (1 - α X)(1 - β X)` and
   `1 - 5 X - 5 X^2 = (1 - γ X)(1 - δ X)` with `α = 2 (√2 + 1)` and `γ = (5 + 3 √5) / 2`, we
   express `A` and `B` explicitly in `PowerSeries ℝ` as
   `A = (1 + 2 X - cS(α X) cS(β X)) / 4` and
   `B = (1 + 2 X - 2 A - cS(γ X) cS(δ X) cS(-X) G) / 2`,
   where `G = ∑ d_m U^m` is the formal series for `H^{-1/2} = (1 - U)^{-1/2}` and
   `∑' k, |U_k| (9/50)^k < 1/2`.
4. A single dominated-convergence transfer lemma for `cS(λ X) * g` (when `g` is `ℓ¹_r`-summable
   with `λ * r > 1`) yields `a_n / ((-c_n) α^n) → L_A > 0` and `b_n / ((-c_n) γ^n) → L_B > 0`.
   Dividing cancels `-c_n` and yields `mean (fiber leaves n) value / (γ / α)^n → L_B / L_A > 0`,
   with `γ / α = (√2 - 1) / (3 / √5 - 1)`.
-/

namespace MO281138H3

noncomputable section

open OMA.S_mo_281138 Filter PowerSeries
open scoped Topology BigOperators

/- ### Section 1: Combinatorial recurrences for `fiber leaves n` -/

lemma leaves_pos (t : Formula) : 1 ≤ leaves t := by
  induction t with
  | one => decide
  | add x y ihx ihy => simp [leaves]; omega
  | mul x y ihx ihy => simp [leaves]; omega

lemma one_mem_bounded (n : ℕ) : Formula.one ∈ bounded n := by
  cases n with
  | zero => simp [bounded]
  | succ n => simp [bounded]

lemma mem_bounded_of_leaves_le (t : Formula) : ∀ n : ℕ, leaves t ≤ n → t ∈ bounded n := by
  induction t with
  | one =>
    intro n _
    exact one_mem_bounded n
  | add x y ihx ihy =>
    intro n hn
    have hx1 := leaves_pos x
    have hy1 := leaves_pos y
    cases n with
    | zero => simp [leaves] at hn; omega
    | succ m =>
      have hxm : leaves x ≤ m := by simp [leaves] at hn; omega
      have hym : leaves y ≤ m := by simp [leaves] at hn; omega
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      exact Or.inr (Or.inl ⟨⟨x, y⟩, ⟨ihx m hxm, ihy m hym⟩, rfl⟩)
  | mul x y ihx ihy =>
    intro n hn
    have hx1 := leaves_pos x
    have hy1 := leaves_pos y
    cases n with
    | zero => simp [leaves] at hn; omega
    | succ m =>
      have hxm : leaves x ≤ m := by simp [leaves] at hn; omega
      have hym : leaves y ≤ m := by simp [leaves] at hn; omega
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      exact Or.inr (Or.inr ⟨⟨x, y⟩, ⟨ihx m hxm, ihy m hym⟩, rfl⟩)

lemma value_pos_of_legal (t : Formula) : 1 ≤ value t := by
  induction t with
  | one => decide
  | add x y ihx ihy => simp [value]; omega
  | mul x y ihx ihy => simp [value]; exact Nat.mul_pos ihx ihy

lemma one_lt_value_iff_of_legal {t : Formula} (ht : legal t = true) :
    1 < value t ↔ 1 < leaves t := by
  induction t with
  | one => simp [value, leaves]
  | add x y _ _ =>
    have hx := value_pos_of_legal x
    have hy := value_pos_of_legal y
    have hxl := leaves_pos x
    have hyl := leaves_pos y
    simp only [value, leaves]
    constructor <;> intro _ <;> omega
  | mul x y _ _ =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ht
    have hxl := leaves_pos x
    have hyl := leaves_pos y
    simp only [value, leaves]
    constructor
    · intro _; omega
    · intro _; nlinarith [ht.1.2, ht.2]

lemma mem_fiber_leaves_iff (n : ℕ) (t : Formula) :
    t ∈ fiber leaves n ↔ legal t = true ∧ leaves t = n := by
  simp only [fiber, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨mem_bounded_of_leaves_le t n h2.le, h1, h2⟩

def aSeq (n : ℕ) : ℝ := ((fiber leaves n).card : ℝ)

def bSeq (n : ℕ) : ℝ := ∑ t ∈ fiber leaves n, (value t : ℝ)

lemma aSeq_zero : aSeq 0 = 0 := by
  unfold aSeq
  have hem : fiber leaves 0 = ∅ := by
    ext t
    simp only [mem_fiber_leaves_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ h0
    have := leaves_pos t
    omega
  rw [hem]; simp

lemma bSeq_zero : bSeq 0 = 0 := by
  unfold bSeq
  have hem : fiber leaves 0 = ∅ := by
    ext t
    simp only [mem_fiber_leaves_iff, Finset.notMem_empty, iff_false, not_and]
    intro _ h0
    have := leaves_pos t
    omega
  rw [hem]; simp

lemma fiber_leaves_one : fiber leaves 1 = {Formula.one} := by
  ext t
  simp only [mem_fiber_leaves_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hl⟩
    cases t with
    | one => rfl
    | add x y =>
      have := leaves_pos x; have := leaves_pos y; simp [leaves] at hl; omega
    | mul x y =>
      have := leaves_pos x; have := leaves_pos y; simp [leaves] at hl; omega
  · rintro rfl; simp [legal, leaves]

lemma aSeq_one : aSeq 1 = 1 := by simp [aSeq, fiber_leaves_one]

lemma bSeq_one : bSeq 1 = 1 := by simp [bSeq, fiber_leaves_one, value]

lemma fiber_leaves_decomp {n : ℕ} (hn : 2 ≤ n) :
    fiber leaves n =
      ((Finset.range (n + 1)).biUnion fun k =>
        (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2) ∪
      ((Finset.Icc 2 (n - 2)).biUnion fun k =>
        (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2) := by
  ext t
  simp only [mem_fiber_leaves_iff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_Icc, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hleg, hlen⟩
    cases t with
    | one => simp [leaves] at hlen; omega
    | add x y =>
      simp only [legal, Bool.and_eq_true] at hleg
      simp only [leaves] at hlen
      left
      refine ⟨leaves x, by omega, (x, y), ⟨⟨hleg.1, rfl⟩, ⟨hleg.2, by dsimp; omega⟩⟩, rfl⟩
    | mul x y =>
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hleg
      simp only [leaves] at hlen
      have hx2 : 2 ≤ leaves x := by
        have := (one_lt_value_iff_of_legal hleg.1.1.1).mp hleg.1.2; omega
      have hy2 : 2 ≤ leaves y := by
        have := (one_lt_value_iff_of_legal hleg.1.1.2).mp hleg.2; omega
      right
      refine ⟨leaves x, ⟨hx2, by omega⟩, (x, y),
        ⟨⟨hleg.1.1.1, rfl⟩, ⟨hleg.1.1.2, by dsimp; omega⟩⟩, rfl⟩
  · rintro (⟨k, hk, ⟨x, y⟩, ⟨⟨hxleg, hxl⟩, ⟨hyleg, hyl⟩⟩, rfl⟩ |
            ⟨k, hk, ⟨x, y⟩, ⟨⟨hxleg, hxl⟩, ⟨hyleg, hyl⟩⟩, rfl⟩)
    · dsimp at hxl hyl
      refine ⟨by simp [legal, hxleg, hyleg], ?_⟩
      have := leaves_pos x; have := leaves_pos y
      simp only [leaves]; omega
    · have hxl' : leaves x = k := hxl
      have hyl' : leaves y = n - k := hyl
      have hxv : 1 < value x := (one_lt_value_iff_of_legal hxleg).mpr (by omega)
      have hyv : 1 < value y := (one_lt_value_iff_of_legal hyleg).mpr (by omega)
      refine ⟨by simp [legal, hxleg, hyleg, hxv, hyv], ?_⟩
      simp only [leaves]; omega

lemma aSeq_rec {n : ℕ} (hn : 2 ≤ n) :
    aSeq n =
      (∑ k ∈ Finset.range (n + 1), aSeq k * aSeq (n - k)) +
      (∑ k ∈ Finset.range (n + 1),
        (if k = 1 then 0 else aSeq k) * (if n - k = 1 then 0 else aSeq (n - k))) := by
  let addPart : Finset Formula :=
    (Finset.range (n + 1)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2
  let mulPart : Finset Formula :=
    (Finset.Icc 2 (n - 2)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2
  have hdj : Disjoint addPart mulPart := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [addPart, mulPart, Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
    obtain ⟨_, _, _, _, rfl⟩ := ht1
    obtain ⟨_, _, _, _, h⟩ := ht2
    exact Formula.noConfusion h
  have hadd_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hmul_disj : Set.PairwiseDisjoint (↑(Finset.Icc 2 (n - 2)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hadd_inj : Function.Injective (fun p : Formula × Formula => Formula.add p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hmul_inj : Function.Injective (fun p : Formula × Formula => Formula.mul p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hcard_add : addPart.card = ∑ k ∈ Finset.range (n + 1), (fiber leaves k).card * (fiber leaves (n - k)).card := by
    rw [Finset.card_biUnion hadd_disj]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_image_of_injective _ hadd_inj, Finset.card_product]
  have hcard_mul : mulPart.card = ∑ k ∈ Finset.Icc 2 (n - 2), (fiber leaves k).card * (fiber leaves (n - k)).card := by
    rw [Finset.card_biUnion hmul_disj]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_image_of_injective _ hmul_inj, Finset.card_product]
  have htot : (fiber leaves n).card = addPart.card + mulPart.card := by
    rw [fiber_leaves_decomp hn, Finset.card_union_of_disjoint hdj]
  have hmul_eq :
      (∑ k ∈ Finset.Icc 2 (n - 2), aSeq k * aSeq (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        (if k = 1 then 0 else aSeq k) * (if n - k = 1 then 0 else aSeq (n - k)) := by
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 (n - 2)) (s₂ := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have h1 : k ≠ 1 := by omega
      have h2 : n - k ≠ 1 := by omega
      simp [h1, h2]
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      have hk' := Finset.mem_range.mp hk
      have hcases : k = 0 ∨ k = 1 ∨ n - k = 1 ∨ n - k = 0 := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rcases hcases with rfl | rfl | h1 | h0
      · simp [aSeq_zero]
      · simp
      · simp [h1]
      · simp [h0, aSeq_zero]
  change ((fiber leaves n).card : ℝ) = _
  rw [htot, Nat.cast_add, hcard_add, hcard_mul, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_mul]
  change (∑ k ∈ Finset.range (n + 1), aSeq k * aSeq (n - k)) +
      (∑ k ∈ Finset.Icc 2 (n - 2), aSeq k * aSeq (n - k)) = _
  rw [hmul_eq]

lemma bSeq_rec {n : ℕ} (hn : 2 ≤ n) :
    bSeq n =
      2 * (∑ k ∈ Finset.range (n + 1), aSeq k * bSeq (n - k)) +
      (∑ k ∈ Finset.range (n + 1),
        (if k = 1 then 0 else bSeq k) * (if n - k = 1 then 0 else bSeq (n - k))) := by
  let addPart : Finset Formula :=
    (Finset.range (n + 1)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2
  let mulPart : Finset Formula :=
    (Finset.Icc 2 (n - 2)).biUnion fun k =>
      (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2
  have hdj : Disjoint addPart mulPart := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [addPart, mulPart, Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
    obtain ⟨_, _, _, _, rfl⟩ := ht1
    obtain ⟨_, _, _, _, h⟩ := ht2
    exact Formula.noConfusion h
  have hadd_disj : Set.PairwiseDisjoint (↑(Finset.range (n + 1)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.add p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hmul_disj : Set.PairwiseDisjoint (↑(Finset.Icc 2 (n - 2)) : Set ℕ)
      (fun k => (fiber leaves k ×ˢ fiber leaves (n - k)).image fun p => Formula.mul p.1 p.2) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨x₁, y₁⟩, h1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨⟨x₂, y₂⟩, h2, heq⟩ := Finset.mem_image.mp ht2
    cases heq
    have hk1 := ((mem_fiber_leaves_iff k₁ x₁).mp (Finset.mem_product.mp h1).1).2
    have hk2 := ((mem_fiber_leaves_iff k₂ x₁).mp (Finset.mem_product.mp h2).1).2
    exact hne (hk1.symm.trans hk2)
  have hadd_inj : Function.Injective (fun p : Formula × Formula => Formula.add p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hmul_inj : Function.Injective (fun p : Formula × Formula => Formula.mul p.1 p.2) := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h; cases h; rfl
  have hsum_add :
      (∑ t ∈ addPart, (value t : ℝ)) =
        2 * ∑ k ∈ Finset.range (n + 1), aSeq k * bSeq (n - k) := by
    rw [Finset.sum_biUnion hadd_disj]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        (∑ t ∈ (fiber leaves k ×ˢ fiber leaves (n - k)).image (fun p => Formula.add p.1 p.2),
          (value t : ℝ)) =
          bSeq k * aSeq (n - k) + aSeq k * bSeq (n - k) := by
      intro k _
      rw [Finset.sum_image (fun _ _ _ _ h => hadd_inj h)]
      simp only [value, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_product]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, aSeq, bSeq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hrev : (∑ k ∈ Finset.range (n + 1), bSeq k * aSeq (n - k)) =
        ∑ k ∈ Finset.range (n + 1), aSeq k * bSeq (n - k) := by
      rw [← Finset.sum_range_reflect (fun k => bSeq k * aSeq (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := by omega
      rw [h1, h2, mul_comm]
    rw [hrev, two_mul]
  have hsum_mul :
      (∑ t ∈ mulPart, (value t : ℝ)) =
        ∑ k ∈ Finset.range (n + 1),
          (if k = 1 then 0 else bSeq k) * (if n - k = 1 then 0 else bSeq (n - k)) := by
    rw [Finset.sum_biUnion hmul_disj]
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 2),
        (∑ t ∈ (fiber leaves k ×ˢ fiber leaves (n - k)).image (fun p => Formula.mul p.1 p.2),
          (value t : ℝ)) = bSeq k * bSeq (n - k) := by
      intro k _
      rw [Finset.sum_image (fun _ _ _ _ h => hmul_inj h)]
      simp only [value, Nat.cast_mul, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, bSeq]
    rw [Finset.sum_congr rfl hterm]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Icc 2 (n - 2)) (s₂ := Finset.range (n + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have h1 : k ≠ 1 := by omega
      have h2 : n - k ≠ 1 := by omega
      simp [h1, h2]
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      have hk' := Finset.mem_range.mp hk
      have hcases : k = 0 ∨ k = 1 ∨ n - k = 1 ∨ n - k = 0 := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
        omega
      rcases hcases with rfl | rfl | h1 | h0
      · simp [bSeq_zero]
      · simp
      · simp [h1]
      · simp [h0, bSeq_zero]
  change (∑ t ∈ fiber leaves n, (value t : ℝ)) = _
  rw [fiber_leaves_decomp hn, Finset.sum_union hdj, hsum_add, hsum_mul]

/- ### Section 2: Binomial power series `cS` for `(1 - X)^{1/2}` and `dS` for `(1 - X)^{-1/2}` -/

/-- Taylor coefficients of `(1 - X)^{1/2}`. -/
def cCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) * cCoeff n

/-- Taylor coefficients of `(1 - X)^{-1/2}`. -/
def dCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * dCoeff n

def cSeries : PowerSeries ℝ := PowerSeries.mk cCoeff

def dSeries : PowerSeries ℝ := PowerSeries.mk dCoeff

lemma cCoeff_neg {n : ℕ} (hn : 1 ≤ n) : cCoeff n < 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [cCoeff]
      norm_num
    | succ m =>
      have hm : cCoeff (m + 1) < 0 := ih (by omega)
      simp only [cCoeff]
      have hpos : 0 < (2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
        apply div_pos <;> push_cast <;> linarith
      exact mul_neg_of_pos_of_neg hpos hm

lemma abs_cCoeff_le_one (n : ℕ) : |cCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [cCoeff]
  | succ k ih =>
    rw [cCoeff, abs_mul]
    have hfac : |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| ≤ 1 := by
      rw [abs_le]
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      constructor
      · rw [le_div_iff₀ hd]; linarith
      · rw [div_le_iff₀ hd]; linarith
    calc
      |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| * |cCoeff k| ≤ 1 * 1 :=
        mul_le_mul hfac ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma dCoeff_nonneg (n : ℕ) : 0 ≤ dCoeff n := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih =>
    rw [dCoeff]
    exact mul_nonneg (by positivity) ih

lemma dCoeff_le_one (n : ℕ) : dCoeff n ≤ 1 := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih =>
    rw [dCoeff]
    have hfac : (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) * dCoeff k ≤ 1 * 1 :=
        mul_le_mul hfac ih (dCoeff_nonneg k) zero_le_one
      _ = 1 := one_mul 1

/-- Key elementary monotonicity: `(-cCoeff n) * n^2` is increasing for `n ≥ 1`. -/
lemma neg_cCoeff_mul_sq_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (-cCoeff m) * (m : ℝ) ^ 2 ≤ (-cCoeff n) * (n : ℝ) ^ 2 := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk : 1 ≤ k := le_trans hm hmk
    have hc : 0 < -cCoeff k := neg_pos.mpr (cCoeff_neg hk)
    have hstep : (-cCoeff k) * (k : ℝ) ^ 2 ≤ (-cCoeff (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [cCoeff, neg_mul_eq_mul_neg]
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      have hratio : (k : ℝ) ^ 2 ≤
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast
        rw [div_mul_eq_mul_div, le_div_iff₀ hd]
        nlinarith
      nlinarith
    exact ih.trans hstep

lemma neg_cCoeff_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ) ^ 2) ≤ -cCoeff n := by
  have h := neg_cCoeff_mul_sq_mono (le_refl 1) hn
  have hc1 : -cCoeff 1 = 1 / 2 := by simp [cCoeff]; norm_num
  rw [hc1] at h
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma abs_cCoeff_ratio_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    |cCoeff (n - k) / cCoeff n| ≤ 4 := by
  have hnk : 1 ≤ n - k := by omega
  have h1 := neg_cCoeff_mul_sq_mono hnk (Nat.sub_le n k)
  have hcn : 0 < -cCoeff n := neg_pos.mpr (cCoeff_neg (by omega))
  have hcnk : 0 < -cCoeff (n - k) := neg_pos.mpr (cCoeff_neg hnk)
  have h2 : |cCoeff (n - k) / cCoeff n| = (-cCoeff (n - k)) / (-cCoeff n) := by
    rw [← neg_div_neg_eq, abs_of_pos (div_pos hcnk hcn)]
  rw [h2, div_le_iff₀ hcn]
  have hhalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k) := by omega
    exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - k : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpos_nk : 0 < ((n - k : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

lemma tendsto_cCoeff_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => cCoeff (n - k) / cCoeff n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : cCoeff n ≠ 0 := (cCoeff_neg hn).ne
    simp [div_self hne]
  | succ k ih =>
    have hstep : Tendsto (fun n : ℕ => cCoeff (n - (k + 1)) / cCoeff (n - k)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1)) / (2 * (m : ℝ) - 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => (2 + 2 / (m : ℝ)) / (2 - 1 / (m : ℝ))) atTop
            (𝓝 ((2 + 2 * 0) / (2 - 1 * 0))) := by
          refine Tendsto.div ?_ ?_ (by norm_num)
          · exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
          · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        have h2 : (2 + 2 * (0 : ℝ)) / (2 - 1 * 0) = 1 := by norm_num
        rw [h2] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden : 2 * (m : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        field_simp
      have hcomp := hlim.comp (tendsto_sub_atTop_nat (k + 1))
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hcnk : cCoeff (n - (k + 1)) ≠ 0 := (cCoeff_neg (by omega)).ne
      have hnum : (2 * ((n - (k + 1) : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ ((n - (k + 1) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - (k + 1) by omega)
        linarith
      have hden : (2 * (((n - (k + 1) : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      rw [hnk, cCoeff]
      field_simp
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have hne : cCoeff (n - k) ≠ 0 := (cCoeff_neg (by omega)).ne
    field_simp

lemma coeff_mul_range (f g : PowerSeries ℝ) (n : ℕ) :
    coeff n (f * g) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

lemma coeff_X_mul (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  cases n with
  | zero => simp [coeff_mul_range, PowerSeries.coeff_X]
  | succ m =>
    rw [coeff_mul_range]
    have h1 : 1 ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h; exact absurd h1 h

lemma cSeries_sq : cSeries * cSeries = 1 - X := by
  have hdiff : C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ cSeries = -cSeries := by
    apply PowerSeries.ext
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub, map_neg]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, cSeries, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, cCoeff]
      ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, cCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp
      ring
  have hP : (1 - X) * PowerSeries.derivative ℝ (cSeries * cSeries) = -(cSeries * cSeries) := by
    have hleib := (PowerSeries.derivative ℝ).leibniz cSeries cSeries
    have h2 : PowerSeries.derivative ℝ (cSeries * cSeries) =
        C (2 : ℝ) * PowerSeries.derivative ℝ cSeries * cSeries := by
      rw [hleib, smul_eq_mul]
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      rw [hC2]
      ring
    rw [h2]
    calc
      (1 - X) * (C (2 : ℝ) * PowerSeries.derivative ℝ cSeries * cSeries)
        = (C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ cSeries) * cSeries := by ring
      _ = (-cSeries) * cSeries := by rw [hdiff]
      _ = -(cSeries * cSeries) := by ring
  set P : PowerSeries ℝ := cSeries * cSeries
  have hP_rec (n : ℕ) : (n + 1 : ℝ) * coeff (n + 1) P = ((n : ℝ) - 1) * coeff n P := by
    have h := congrArg (coeff n) hP
    rw [sub_mul, one_mul, map_sub, map_neg, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases n with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h ⊢
      linarith
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, PowerSeries.coeff_derivative] at h ⊢
      push_cast at h ⊢
      linarith
  have hP0 : coeff 0 P = 1 := by
    simp [P, coeff_mul_range, cSeries, cCoeff]
  have hP1 : coeff 1 P = -1 := by
    have h := hP_rec 0
    simp only [Nat.cast_zero, zero_add, zero_sub, hP0] at h
    linarith
  have hP2 : coeff 2 P = 0 := by
    have h := hP_rec 1
    simp only [Nat.cast_one, sub_self, zero_mul] at h
    linarith
  have hP_ge2 : ∀ m : ℕ, coeff (m + 2) P = 0 := by
    intro m
    induction m with
    | zero => exact hP2
    | succ m ih =>
      have h := hP_rec (m + 2)
      rw [ih, mul_zero] at h
      have hpos : ((m + 2 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h).resolve_left hpos
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [hP0]
  | succ m =>
    cases m with
    | zero => simp [hP1, PowerSeries.coeff_X]
    | succ k => simp [hP_ge2 k, PowerSeries.coeff_X]

lemma dSeries_sq_coeff (n : ℕ) : coeff n (dSeries * dSeries) = 1 := by
  have hdiff : C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ dSeries = dSeries := by
    apply PowerSeries.ext
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, dSeries, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, dCoeff]
      ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, dCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp
      ring
  have hQ : (1 - X) * PowerSeries.derivative ℝ (dSeries * dSeries) = dSeries * dSeries := by
    have hleib := (PowerSeries.derivative ℝ).leibniz dSeries dSeries
    have h2 : PowerSeries.derivative ℝ (dSeries * dSeries) =
        C (2 : ℝ) * PowerSeries.derivative ℝ dSeries * dSeries := by
      rw [hleib, smul_eq_mul]
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      rw [hC2]
      ring
    rw [h2]
    calc
      (1 - X) * (C (2 : ℝ) * PowerSeries.derivative ℝ dSeries * dSeries)
        = (C (2 : ℝ) * (1 - X) * PowerSeries.derivative ℝ dSeries) * dSeries := by ring
      _ = dSeries * dSeries := by rw [hdiff]
  set Q : PowerSeries ℝ := dSeries * dSeries
  induction n with
  | zero => simp [Q, coeff_mul_range, dSeries, dCoeff]
  | succ m ih =>
    have h := congrArg (coeff m) hQ
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases m with
    | zero =>
      simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h
      rw [ih] at h
      linarith
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, PowerSeries.coeff_derivative] at h
      rw [ih] at h
      push_cast at h
      have hpos : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
      nlinarith

/- ### Section 3: Exact Power Series Identities for `A` and `B` -/

def ASeries : PowerSeries ℝ := PowerSeries.mk aSeq

def BSeries : PowerSeries ℝ := PowerSeries.mk bSeq

lemma ASeries_eq : ASeries = X + ASeries * ASeries + (ASeries - X) * (ASeries - X) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [ASeries, aSeq_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [ASeries, coeff_mul_range, Finset.sum_range_succ, aSeq_zero, aSeq_one,
        PowerSeries.coeff_X]
    | succ k =>
      have hrec := aSeq_rec (n := k + 2) (by omega)
      simp only [map_add, coeff_mul_range, ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_X,
        map_sub]
      have hX0 : (if k + 2 = 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [hX0, zero_add]
      rw [hrec]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : j = 1 <;> by_cases h2 : k + 2 - j = 1 <;> simp [h1, h2, aSeq_one]

lemma BSeries_eq : BSeries = X + C (2 : ℝ) * (ASeries * BSeries) + (BSeries - X) * (BSeries - X) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [ASeries, BSeries, aSeq_zero, bSeq_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [ASeries, BSeries, coeff_mul_range, Finset.sum_range_succ, aSeq_zero,
        bSeq_zero, bSeq_one, PowerSeries.coeff_X]
    | succ k =>
      have hrec := bSeq_rec (n := k + 2) (by omega)
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_mul_range, ASeries, BSeries,
        PowerSeries.coeff_mk, PowerSeries.coeff_X]
      have hX0 : (if k + 2 = 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [hX0, zero_add]
      rw [hrec]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h1 : j = 1 <;> by_cases h2 : k + 2 - j = 1 <;> simp [h1, h2, bSeq_one]

lemma coeff_rescale_eq (μ : ℝ) (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (PowerSeries.rescale μ f) = coeff n f * μ ^ n := by
  rw [PowerSeries.coeff_rescale, mul_comm]

lemma rescale_X_eq (μ : ℝ) : PowerSeries.rescale μ (X : PowerSeries ℝ) = C μ * X := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

lemma rescale_cSeries_sq (μ : ℝ) :
    PowerSeries.rescale μ cSeries * PowerSeries.rescale μ cSeries = 1 - C μ * X := by
  rw [← map_mul, cSeries_sq, map_sub, map_one, rescale_X_eq]

/-- Uniqueness for the quadratic equation of `ASeries`. -/
lemma eq_ASeries_of_quad {F : PowerSeries ℝ} (h0 : coeff 0 F = 0)
    (hquad : F = X + F * F + (F - X) * (F - X)) : F = ASeries := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0]; simp [ASeries, aSeq_zero]
    | succ m =>
      have hF := congrArg (coeff (m + 1)) hquad
      have hA := congrArg (coeff (m + 1)) ASeries_eq
      rw [hF, hA]
      simp only [map_add, map_sub, coeff_mul_range]
      congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [h0, ASeries, aSeq_zero]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, ASeries, aSeq_zero]
          · rw [ih k (by omega), ih (m + 1 - k) (by omega)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [h0, ASeries, aSeq_zero, PowerSeries.coeff_X]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, ASeries, aSeq_zero, PowerSeries.coeff_X]
          · rw [ih k (by omega), ih (m + 1 - k) (by omega)]

/-- Uniqueness for the quadratic equation of `BSeries`. -/
lemma eq_BSeries_of_quad {F : PowerSeries ℝ} (h0 : coeff 0 F = 0)
    (hquad : F = X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X)) : F = BSeries := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0]; simp [BSeries, bSeq_zero]
    | succ m =>
      have hF := congrArg (coeff (m + 1)) hquad
      have hB := congrArg (coeff (m + 1)) BSeries_eq
      rw [hF, hB]
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, coeff_mul_range]
      congr 1
      · congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [ASeries, aSeq_zero]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, BSeries, bSeq_zero]
          · rw [ih (m + 1 - k) (by omega)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        by_cases hk0 : k = 0
        · subst hk0; simp [h0, BSeries, bSeq_zero, PowerSeries.coeff_X]
        · by_cases hkm : k = m + 1
          · subst hkm; simp [h0, BSeries, bSeq_zero, PowerSeries.coeff_X]
          · rw [ih k (by omega), ih (m + 1 - k) (by omega)]

/-- Explicit algebraic constants `α, β, γ, δ`. -/
noncomputable def αVal : ℝ := 2 * (Real.sqrt 2 + 1)
noncomputable def βVal : ℝ := 2 * (1 - Real.sqrt 2)
noncomputable def γVal : ℝ := (5 + 3 * Real.sqrt 5) / 2
noncomputable def δVal : ℝ := (5 - 3 * Real.sqrt 5) / 2

lemma αVal_add_βVal : αVal + βVal = 4 := by unfold αVal βVal; ring
lemma αVal_mul_βVal : αVal * βVal = -4 := by
  unfold αVal βVal
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith
lemma γVal_add_δVal : γVal + δVal = 5 := by unfold γVal δVal; ring
lemma γVal_mul_δVal : γVal * δVal = -5 := by
  unfold γVal δVal
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma γVal_div_αVal : γVal / αVal = (Real.sqrt 2 - 1) / (3 / Real.sqrt 5 - 1) := by
  unfold γVal αVal
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hs5 : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden1 : 2 * (Real.sqrt 2 + 1) ≠ 0 := by linarith
  have hden2 : 3 / Real.sqrt 5 - 1 ≠ 0 := by
    have : 1 < 3 / Real.sqrt 5 := (one_lt_div (by linarith)).mpr hs5_lt
    linarith
  have hs50 : Real.sqrt 5 ≠ 0 := by linarith
  have h3s5 : 3 - Real.sqrt 5 ≠ 0 := by linarith
  field_simp
  nlinarith

noncomputable def SSeries : PowerSeries ℝ :=
  PowerSeries.rescale αVal cSeries * PowerSeries.rescale βVal cSeries

lemma SSeries_sq : SSeries * SSeries = 1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2 := by
  have h1 : SSeries * SSeries =
      (PowerSeries.rescale αVal cSeries * PowerSeries.rescale αVal cSeries) *
      (PowerSeries.rescale βVal cSeries * PowerSeries.rescale βVal cSeries) := by
    unfold SSeries; ring
  rw [h1, rescale_cSeries_sq, rescale_cSeries_sq]
  have hsum : C αVal + C βVal = C (4 : ℝ) := by rw [← map_add, αVal_add_βVal]
  have hprod : C αVal * C βVal = C (-4 : ℝ) := by rw [← map_mul, αVal_mul_βVal]
  calc
    (1 - C αVal * X) * (1 - C βVal * X)
      = 1 - (C αVal + C βVal) * X + (C αVal * C βVal) * X ^ 2 := by ring
    _ = 1 - C (4 : ℝ) * X + C (-4 : ℝ) * X ^ 2 := by rw [hsum, hprod]
    _ = 1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2 := by rw [map_neg]; ring

lemma constantCoeff_rescale_cSeries (μ : ℝ) :
    PowerSeries.constantCoeff (PowerSeries.rescale μ cSeries) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rescale_eq, cSeries, PowerSeries.coeff_mk,
    pow_zero, mul_one]
  rfl

lemma ASeries_closed : ASeries = C (1 / 4 : ℝ) * (1 + C (2 : ℝ) * X - SSeries) := by
  symm
  apply eq_ASeries_of_quad
  · simp [SSeries, constantCoeff_rescale_cSeries]
  · suffices ∀ F : PowerSeries ℝ, C (4 : ℝ) * F = 1 + C (2 : ℝ) * X - SSeries →
        F = X + F * F + (F - X) * (F - X) by
      apply this
      rw [← mul_assoc, ← map_mul]
      norm_num
    intro F h4F
    have hS : SSeries = 1 + C (2 : ℝ) * X - C (4 : ℝ) * F := by
      rw [h4F]; ring
    have hquad : C (8 : ℝ) * (F - (X + F * F + (F - X) * (F - X))) = 0 := by
      have hsq := SSeries_sq
      rw [hS] at hsq
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
      have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
      rw [hC2, hC4] at hsq
      rw [hC8]
      linear_combination -hsq
    have hzero : F - (X + F * F + (F - X) * (F - X)) = 0 := by
      have h := congrArg (fun g => C (1 / 8 : ℝ) * g) hquad
      rw [← mul_assoc, ← map_mul, mul_zero] at h
      norm_num at h
      exact h
    exact sub_eq_zero.mp hzero

/-- Non-negative power series `U` with `H = 1 - U` and `Q - P = 8 X H`. -/
def uCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => (aSeq (k + 3) + 2 * aSeq (k + 2)) / 2

def USeries : PowerSeries ℝ := PowerSeries.mk uCoeff
def HSeries : PowerSeries ℝ := 1 - USeries

lemma uCoeff_nonneg (k : ℕ) : 0 ≤ uCoeff k := by
  cases k with
  | zero => simp [uCoeff]
  | succ k =>
    cases k with
    | zero => simp [uCoeff]
    | succ k =>
      simp only [uCoeff, aSeq]
      positivity

lemma aSeq_two : aSeq 2 = 1 := by
  have h := aSeq_rec (n := 2) le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp [aSeq_zero, aSeq_one] at h
  linarith

lemma QP_diff :
    (1 + C (2 : ℝ) * X) * SSeries - (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) =
      C (8 : ℝ) * X * HSeries := by
  have hS : SSeries = 1 + C (2 : ℝ) * X - C (4 : ℝ) * ASeries := by
    have h := congrArg (fun g => C (4 : ℝ) * g) ASeries_closed
    rw [← mul_assoc, ← map_mul] at h
    norm_num at h
    linear_combination h
  rw [hS]
  apply PowerSeries.ext
  intro n
  have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
  have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
  have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
  have hsimp :
      (1 + C (2 : ℝ) * X) * (1 + C (2 : ℝ) * X - C (4 : ℝ) * ASeries) -
        (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) =
      C (12 : ℝ) * X + C (12 : ℝ) * X ^ 2 - C (4 : ℝ) * ASeries - C (8 : ℝ) * (X * ASeries) := by
    have hC12 : C (12 : ℝ) = (12 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 12
    rw [hC2, hC4, hC8, hC12]; ring
  rw [hsimp, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, coeff_X_mul, ASeries, HSeries, USeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_X, pow_two]
  cases n with
  | zero =>
    simp [aSeq_zero]
  | succ m =>
    cases m with
    | zero =>
      simp [aSeq_zero, aSeq_one, uCoeff]
      norm_num
    | succ k =>
      cases k with
      | zero =>
        simp [aSeq_one, aSeq_two, uCoeff]
        ring
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel, PowerSeries.coeff_one, uCoeff]
        have h31 : ¬ j + 1 + 1 + 1 = 1 := by omega
        have h21 : ¬ j + 1 + 1 = 1 := by omega
        simp only [h31, h21, ite_false]
        ring

lemma coeff_X_cancel {f g : PowerSeries ℝ} (h : X * f = X * g) : f = g := by
  apply PowerSeries.ext
  intro n
  have h1 := congrArg (coeff (n + 1)) h
  simpa [coeff_X_mul] using h1

lemma ΔB_mul_H :
    C (1 / 2 : ℝ) * ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) *
        HSeries =
      (1 + X) * (1 - C (5 : ℝ) * X - C (5 : ℝ) * X ^ 2) := by
  apply coeff_X_cancel
  have h1 :
      C (16 : ℝ) * (X * (C (1 / 2 : ℝ) *
        ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) * HSeries)) =
      ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) *
        (C (8 : ℝ) * X * HSeries) := by
    have hC16 : C (16 : ℝ) = (16 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 16
    have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
    have hChalf : C (1 / 2 : ℝ) * (16 : PowerSeries ℝ) = (8 : PowerSeries ℝ) := by
      rw [← map_ofNat (C (R := ℝ)) 16, ← map_mul, show (1 / 2 : ℝ) * 16 = 8 by norm_num, map_ofNat]
    rw [hC16, hC8]
    linear_combination
      ((1 + C (2 : ℝ) * X) * SSeries + (1 - 8 * X - 8 * X ^ 2)) * HSeries * X * hChalf
  rw [← QP_diff] at h1
  have hdiffsq :
      ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) *
        ((1 + C (2 : ℝ) * X) * SSeries - (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) =
      C (16 : ℝ) * (X * ((1 + X) * (1 - C (5 : ℝ) * X - C (5 : ℝ) * X ^ 2))) := by
    have hSsq := SSeries_sq
    have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
    have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
    have hC5 : C (5 : ℝ) = (5 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 5
    have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
    have hC16 : C (16 : ℝ) = (16 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 16
    rw [hC4] at hSsq
    rw [hC2, hC5, hC8, hC16]
    linear_combination (1 + 2 * X) ^ 2 * hSsq
  rw [hdiffsq] at h1
  have h2 := congrArg (fun g => C (1 / 16 : ℝ) * g) h1
  have h16 : C (1 / 16 : ℝ) * C (16 : ℝ) = 1 := by rw [← map_mul]; norm_num
  simp only [← mul_assoc, h16, one_mul] at h2
  linear_combination h2

lemma coeff_USeries_pow_eq_zero {m n : ℕ} (hmn : n < m) : coeff n (USeries ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkn : k = n
    · subst hkn; simp [USeries, uCoeff]
    · rw [ih (by omega), zero_mul]

/-- Formal power series `G = ∑ d_m U^m` representing `H^{-1/2} = (1 - U)^{-1/2}`. -/
def GSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), dCoeff m * coeff n (USeries ^ m)

/-- Formal geometric series `∑ U^m` representing `H^{-1} = (1 - U)^{-1}`. -/
def geomUSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), coeff n (USeries ^ m)

lemma GSeries_sq : GSeries * GSeries = geomUSeries := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mul_range]
  simp only [GSeries, geomUSeries, PowerSeries.coeff_mk]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range (k + 1), dCoeff i * coeff k (USeries ^ i)) =
        ∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_USeries_pow_eq_zero (by omega), mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n - k + 1), dCoeff j * coeff (n - k) (USeries ^ j))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n + 1), dCoeff j * coeff (n - k) (USeries ^ j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hext k (by omega), hext (n - k) (by omega)]
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n + 1), dCoeff j * coeff (n - k) (USeries ^ j))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        dCoeff i * dCoeff j * coeff n (USeries ^ (i + j)) := by
    have hmul_sum (k : ℕ) :
        (∑ i ∈ Finset.range (n + 1), dCoeff i * coeff k (USeries ^ i)) *
        (∑ j ∈ Finset.range (n + 1), dCoeff j * coeff (n - k) (USeries ^ j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          dCoeff i * dCoeff j * (coeff k (USeries ^ i) * coeff (n - k) (USeries ^ j)) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, ← coeff_mul_range, ← pow_add]
  rw [h2]
  have h3 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        dCoeff i * dCoeff j * coeff n (USeries ^ (i + j))) =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (m + 1), dCoeff i * dCoeff (m - i)) * coeff n (USeries ^ m) := by
    have hdiag :
        (∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (m + 1), dCoeff i * dCoeff (m - i)) * coeff n (USeries ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            dCoeff p.1 * dCoeff p.2 * coeff n (USeries ^ (p.1 + p.2)) := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => dCoeff i * dCoeff j * coeff n (USeries ^ (i + j))) m]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_sub_cancel' (by omega)]
    rw [hdiag, ← Finset.sum_biUnion]
    · symm
      rw [← Finset.sum_product']
      apply Finset.sum_subset
      · intro ⟨i, j⟩ hij
        obtain ⟨m, hm, hijm⟩ := Finset.mem_biUnion.mp hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hijm
        rw [Finset.mem_range] at hm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro ⟨i, j⟩ hij hnot
        have hgt : n < i + j := by
          by_contra hle
          push Not at hle
          apply hnot
          exact Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [coeff_USeries_pow_eq_zero hgt, mul_zero]
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  rw [h3]
  apply Finset.sum_congr rfl
  intro m _
  have hd : ∑ i ∈ Finset.range (m + 1), dCoeff i * dCoeff (m - i) = 1 := by
    simpa [coeff_mul_range, dSeries] using dSeries_sq_coeff m
  rw [hd, one_mul]

lemma HSeries_mul_geomU : HSeries * geomUSeries = 1 := by
  apply PowerSeries.ext
  intro n
  rw [HSeries, sub_mul, one_mul, map_sub, coeff_mul_range]
  simp only [geomUSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ m ∈ Finset.range (n - k + 1), coeff (n - k) (USeries ^ m)) =
        ∑ m ∈ Finset.range (n + 1), coeff (n - k) (USeries ^ m) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm
    rw [Finset.mem_range] at hm
    exact coeff_USeries_pow_eq_zero (by omega)
  have h1 :
      (∑ k ∈ Finset.range (n + 1), coeff k USeries *
        ∑ m ∈ Finset.range (n - k + 1), coeff (n - k) (USeries ^ m)) =
      ∑ m ∈ Finset.range (n + 1), coeff n (USeries ^ (m + 1)) := by
    have h1a :
        (∑ k ∈ Finset.range (n + 1), coeff k USeries *
          ∑ m ∈ Finset.range (n - k + 1), coeff (n - k) (USeries ^ m)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n + 1), coeff k USeries * coeff (n - k) (USeries ^ m) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hext k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    rw [h1a, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    rw [← coeff_mul_range, ← pow_succ']
  rw [h1]
  rw [Finset.sum_range_succ (fun m => coeff n (USeries ^ (m + 1))) n,
    coeff_USeries_pow_eq_zero (Nat.lt_succ_self n), add_zero]
  rw [Finset.sum_range_succ' (fun m => coeff n (USeries ^ m)) n]
  simp only [pow_zero, PowerSeries.coeff_one]
  ring

lemma HSeries_mul_cancel {f g : PowerSeries ℝ} (h : HSeries * f = HSeries * g) : f = g := by
  have h1 := congrArg (fun p => geomUSeries * p) h
  rw [← mul_assoc, ← mul_assoc, mul_comm geomUSeries HSeries, HSeries_mul_geomU, one_mul, one_mul] at h1
  exact h1

noncomputable def WSeries : PowerSeries ℝ :=
  PowerSeries.rescale δVal cSeries * (PowerSeries.rescale (-1) cSeries * GSeries)

noncomputable def RBSeries : PowerSeries ℝ :=
  PowerSeries.rescale γVal cSeries * WSeries

lemma RBSeries_sq :
    RBSeries * RBSeries =
      C (1 / 2 : ℝ) * ((1 + C (2 : ℝ) * X) * SSeries + (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)) := by
  apply HSeries_mul_cancel
  rw [mul_comm HSeries (C (1 / 2 : ℝ) * _), ΔB_mul_H]
  have h1 : HSeries * (RBSeries * RBSeries) =
      (PowerSeries.rescale γVal cSeries * PowerSeries.rescale γVal cSeries) *
      (PowerSeries.rescale δVal cSeries * PowerSeries.rescale δVal cSeries) *
      (PowerSeries.rescale (-1) cSeries * PowerSeries.rescale (-1) cSeries) *
      (HSeries * (GSeries * GSeries)) := by
    unfold RBSeries WSeries; ring
  rw [h1, rescale_cSeries_sq, rescale_cSeries_sq, rescale_cSeries_sq, GSeries_sq, HSeries_mul_geomU,
    mul_one]
  have hsum : C γVal + C δVal = C (5 : ℝ) := by rw [← map_add, γVal_add_δVal]
  have hprod : C γVal * C δVal = C (-5 : ℝ) := by rw [← map_mul, γVal_mul_δVal]
  have hm1 : 1 - C (-1 : ℝ) * X = 1 + X := by rw [map_neg, map_one]; ring
  rw [hm1]
  calc
    (1 - C γVal * X) * (1 - C δVal * X) * (1 + X)
      = (1 + X) * (1 - (C γVal + C δVal) * X + (C γVal * C δVal) * X ^ 2) := by ring
    _ = (1 + X) * (1 - C (5 : ℝ) * X + C (-5 : ℝ) * X ^ 2) := by rw [hsum, hprod]
    _ = (1 + X) * (1 - C (5 : ℝ) * X - C (5 : ℝ) * X ^ 2) := by rw [map_neg]; ring

lemma BSeries_closed : BSeries = C (1 / 2 : ℝ) * (1 + C (2 : ℝ) * X - C (2 : ℝ) * ASeries - RBSeries) := by
  symm
  apply eq_BSeries_of_quad
  · simp [ASeries, RBSeries, WSeries, GSeries, constantCoeff_rescale_cSeries, dCoeff, aSeq_zero]
  · suffices ∀ F : PowerSeries ℝ,
        C (2 : ℝ) * F = 1 + C (2 : ℝ) * X - C (2 : ℝ) * ASeries - RBSeries →
        F = X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X) by
      apply this
      rw [← mul_assoc, ← map_mul]
      norm_num
    intro F h2F
    have hRB : RBSeries = 1 + C (2 : ℝ) * X - C (2 : ℝ) * ASeries - C (2 : ℝ) * F := by
      rw [h2F]; ring
    have hS : SSeries = 1 + C (2 : ℝ) * X - C (4 : ℝ) * ASeries := by
      have h := congrArg (fun g => C (4 : ℝ) * g) ASeries_closed
      rw [← mul_assoc, ← map_mul] at h
      norm_num at h
      linear_combination h
    have hAquad : C (2 : ℝ) * (ASeries * ASeries) - (1 + C (2 : ℝ) * X) * ASeries + (X + X ^ 2) = 0 := by
      have h := ASeries_eq
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      rw [hC2]
      linear_combination -h
    have hquad : C (8 : ℝ) * (F - (X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X))) = 0 := by
      have hsq := RBSeries_sq
      rw [hRB, hS] at hsq
      have hC2 : C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 2
      have hC4 : C (4 : ℝ) = (4 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 4
      have hC8 : C (8 : ℝ) = (8 : PowerSeries ℝ) := map_ofNat (C (R := ℝ)) 8
      have hChalf : (2 : PowerSeries ℝ) * C (1 / 2 : ℝ) = 1 := by
        rw [← map_ofNat (C (R := ℝ)) 2, ← map_mul]; norm_num
      have hsq2 := congrArg (fun p => (2 : PowerSeries ℝ) * p) hsq
      rw [← mul_assoc (2 : PowerSeries ℝ) (C (1 / 2 : ℝ)), hChalf, one_mul, hC2, hC4, hC8] at hsq2
      rw [hC2] at hAquad
      rw [hC2, hC8]
      linear_combination -hsq2 + (4 : PowerSeries ℝ) * hAquad
    have hzero : F - (X + C (2 : ℝ) * (ASeries * F) + (F - X) * (F - X)) = 0 := by
      have h := congrArg (fun g => C (1 / 8 : ℝ) * g) hquad
      rw [← mul_assoc, ← map_mul, mul_zero] at h
      norm_num at h
      exact h
    exact sub_eq_zero.mp hzero

/- ### Section 4: `ℓ¹_r` summability, Cauchy products, and the universal transfer lemma -/

def L1Summable (r : ℝ) (f : PowerSeries ℝ) : Prop :=
  Summable fun n : ℕ => |coeff n f| * r ^ n

lemma l1_eval_summable {r x : ℝ} {f : PowerSeries ℝ} (_hr : 0 ≤ r) (hx : |x| ≤ r)
    (hf : L1Summable r f) : Summable fun n : ℕ => ‖coeff n f * x ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)

lemma l1_mul {r : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r)
    (hf : L1Summable r f) (hg : L1Summable r g) :
    L1Summable r (f * g) ∧
      (∑' n : ℕ, |coeff n (f * g)| * r ^ n) ≤
        (∑' n : ℕ, |coeff n f| * r ^ n) * (∑' n : ℕ, |coeff n g| * r ^ n) := by
  have hprod_sum : Summable fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
    apply summable_of_sum_range_le (c := (∑' n, |coeff n f| * r ^ n) * (∑' n, |coeff n g| * r ^ n))
    · intro n
      exact Finset.sum_nonneg fun k _ => by positivity
    · intro N
      have hle :
          (∑ n ∈ Finset.range N,
            ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k))) ≤
          (∑ k ∈ Finset.range N, |coeff k f| * r ^ k) *
          (∑ j ∈ Finset.range N, |coeff j g| * r ^ j) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hdiag :
            (∑ n ∈ Finset.range N,
              ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k))) =
            ∑ n ∈ Finset.range N,
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (|coeff p.1 f| * r ^ p.1) * (|coeff p.2 g| * r ^ p.2) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => (|coeff i f| * r ^ i) * (|coeff j g| * r ^ j)) n]
        rw [hdiag, ← Finset.sum_biUnion]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
            rw [Finset.mem_range] at hn
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpn
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
          · intro _ _ _; positivity
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
          exact hne (hp1.symm.trans hp2)
      exact hle.trans (mul_le_mul (hf.sum_le_tsum _ (fun _ _ => by positivity))
        (hg.sum_le_tsum _ (fun _ _ => by positivity))
        (Finset.sum_nonneg fun _ _ => by positivity)
        (tsum_nonneg fun _ => by positivity))
  have hpoint (n : ℕ) :
      |coeff n (f * g)| * r ^ n ≤
        ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
    rw [coeff_mul_range]
    calc
      |∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) g| * r ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), |coeff k f * coeff (n - k) g|) * r ^ n :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr n)
      _ = ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [abs_mul, show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
          ring
  have hsum_fg : L1Summable r (f * g) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hpoint hprod_sum
  refine ⟨hsum_fg, ?_⟩
  have heq :
      (∑' n : ℕ, |coeff n f| * r ^ n) * (∑' n : ℕ, |coeff n g| * r ^ n) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), (|coeff k f| * r ^ k) * (|coeff (n - k) g| * r ^ (n - k)) := by
    apply tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    · simpa [L1Summable, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using hf
    · simpa [L1Summable, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using hg
  rw [heq]
  exact hsum_fg.tsum_le_tsum hpoint hprod_sum

lemma l1_eval_mul {r x : ℝ} {f g : PowerSeries ℝ} (hr : 0 ≤ r) (hx : |x| ≤ r)
    (hf : L1Summable r f) (hg : L1Summable r g) :
    (∑' n : ℕ, coeff n (f * g) * x ^ n) =
      (∑' n : ℕ, coeff n f * x ^ n) * (∑' n : ℕ, coeff n g * x ^ n) := by
  symm
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (l1_eval_summable hr hx hf) (l1_eval_summable hr hx hg)]
  apply tsum_congr
  intro n
  rw [coeff_mul_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [show x ^ n = x ^ k * x ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
  ring

lemma l1_rescale_cSeries {r μ : ℝ} (hr : 0 ≤ r) (hμr : |μ| * r < 1) :
    L1Summable r (PowerSeries.rescale μ cSeries) := by
  unfold L1Summable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hμr)
  rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, abs_mul, abs_pow, mul_assoc, ← mul_pow]
  calc
    |cCoeff n| * (|μ| * r) ^ n ≤ 1 * (|μ| * r) ^ n :=
      mul_le_mul_of_nonneg_right (abs_cCoeff_le_one n) (by positivity)
    _ = (|μ| * r) ^ n := one_mul _

lemma eval_cSeries_pos_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    0 < ∑' n : ℕ, cCoeff n * x ^ n := by
  have hsum : Summable fun n : ℕ => cCoeff n * x ^ n := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num))
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |cCoeff n| * |x| ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
        mul_le_mul (abs_cCoeff_le_one n) (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity) zero_le_one
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  rw [hsum.tsum_eq_zero_add]
  have htail : Summable fun n : ℕ => cCoeff (n + 1) * x ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have htail_abs : Summable fun n : ℕ => |cCoeff (n + 1) * x ^ (n + 1)| := by
    have hnorm : Summable fun n : ℕ => |cCoeff n * x ^ n| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
        (summable_geometric_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num))
      rw [abs_mul, abs_pow]
      calc
        |cCoeff n| * |x| ^ n ≤ 1 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul (abs_cCoeff_le_one n) (pow_le_pow_left₀ (abs_nonneg x) hx n) (by positivity) zero_le_one
        _ = (1 / 2 : ℝ) ^ n := one_mul _
    exact (summable_nat_add_iff 1).mpr hnorm
  have hbound : ∑' n : ℕ, |cCoeff (n + 1) * x ^ (n + 1)| ≤ 1 / 2 := by
    have hdom : Summable fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
      ((summable_geometric_of_lt_one (by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)).comp_injective
        Nat.succ_injective).mul_left (1 / 2)
    have hle : ∀ n : ℕ, |cCoeff (n + 1) * x ^ (n + 1)| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      have hc_half : |cCoeff (n + 1)| ≤ 1 / 2 := by
        induction n with
        | zero => simp [cCoeff]; norm_num
        | succ k ih =>
          rw [cCoeff, abs_mul]
          have hfac : |(2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * (((k + 1 : ℕ) : ℝ) + 1))| ≤ 1 := by
            rw [abs_le]; constructor
            · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
            · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
          calc
            _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul hfac ih (abs_nonneg _) zero_le_one
            _ = 1 / 2 := one_mul _
      rw [abs_mul, abs_pow]
      exact mul_le_mul hc_half (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by norm_num)
    have hsum_dom : (∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 1 / 2 := by
      have h1 : ∀ n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
        intro n; rw [pow_succ]; ring
      simp_rw [h1, tsum_mul_left,
        tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
      norm_num
    exact (htail_abs.tsum_le_tsum hle hdom).trans_eq hsum_dom
  have hneg : -(1 / 2 : ℝ) ≤ ∑' n : ℕ, cCoeff (n + 1) * x ^ (n + 1) := by
    have htail_norm : Summable fun n : ℕ => ‖cCoeff (n + 1) * x ^ (n + 1)‖ := by
      simpa only [Real.norm_eq_abs] using htail_abs
    have h1 := norm_tsum_le_tsum_norm htail_norm
    rw [Real.norm_eq_abs] at h1
    simp only [Real.norm_eq_abs] at h1
    linarith [(abs_le.mp (h1.trans hbound)).1]
  have hc0 : cCoeff 0 = 1 := rfl
  rw [hc0, pow_zero, mul_one]
  linarith

/-- Universal transfer lemma: if `g` is `ℓ¹_r`-summable with `μ * r > 1`, then
`coeff n (rescale μ cSeries * g) / (cCoeff n * μ ^ n) → ∑' k, coeff k g * μ⁻¹ ^ k`. -/
lemma tendsto_mul_rescale_cSeries {μ r : ℝ} {g : PowerSeries ℝ}
    (hμ : 0 < μ) (hr : 0 < r) (hμr : 1 < μ * r) (hg : L1Summable r g) :
    Tendsto (fun n : ℕ => coeff n (PowerSeries.rescale μ cSeries * g) / (cCoeff n * μ ^ n))
      atTop (𝓝 (∑' k : ℕ, coeff k g * μ⁻¹ ^ k)) := by
  have hμinv_le : |μ⁻¹| ≤ r := by
    rw [abs_of_pos (inv_pos.mpr hμ)]
    exact (inv_le_iff_one_le_mul₀' hμ).mpr hμr.le
  have hg_inv_abs : Summable fun k : ℕ => |coeff k g| * μ⁻¹ ^ k := by
    simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hμ] using
      l1_eval_summable hr.le hμinv_le hg
  -- Split the Cauchy sum at `n / 2`: head converges by dominated convergence, tail decays exponentially.
  let head (n k : ℕ) : ℝ :=
    if k ≤ n / 2 then (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k) else 0
  let tail (n : ℕ) : ℝ :=
    ∑ k ∈ Finset.Ioc (n / 2) n, (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)
  have hhead_tendsto :
      Tendsto (fun n : ℕ => ∑' k : ℕ, head n k) atTop (𝓝 (∑' k : ℕ, coeff k g * μ⁻¹ ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => 4 * (|coeff k g| * μ⁻¹ ^ k))
      (hg_inv_abs.mul_left 4) ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ => (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k))
          atTop (𝓝 (1 * (coeff k g * μ⁻¹ ^ k))) :=
        (tendsto_cCoeff_ratio k).mul tendsto_const_nhds
      rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      dsimp only [head]
      rw [if_pos (by omega)]
    · filter_upwards [eventually_ge_atTop 2] with n hn k
      dsimp only [head]
      split_ifs with hk
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hμ)]
        exact mul_le_mul_of_nonneg_right (abs_cCoeff_ratio_le_four hn hk) (by positivity)
      · rw [norm_zero]
        positivity
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    set q : ℝ := 1 / (μ * r)
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have hq_lt : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).mpr hμr
    have hM : 0 ≤ ∑' k : ℕ, |coeff k g| * r ^ k := tsum_nonneg fun _ => by positivity
    have hpow_lim : Tendsto (fun n : ℕ => (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) *
        (∑' k : ℕ, |coeff k g| * r ^ k)) atTop (𝓝 0) := by
      have hq_sqrt_lt : Real.sqrt q < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; simpa using hq_lt
      have hq_sqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
      have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (Real.sqrt q) ^ n) atTop (𝓝 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 2 hq_sqrt_nonneg hq_sqrt_lt
      have hbound_lim : Tendsto (fun n : ℕ => (2 / q) * ((n : ℝ) ^ 2 * (Real.sqrt q) ^ n) *
          (∑' k : ℕ, |coeff k g| * r ^ k)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := 2 / q)).mul hbase).mul tendsto_const_nhds
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hbound_lim
      have hq_half : q ^ (n / 2) ≤ (1 / q) * (Real.sqrt q) ^ n := by
        have h1 : (Real.sqrt q) ^ (2 * (n / 2)) = q ^ (n / 2) := by
          rw [pow_mul, Real.sq_sqrt hq_pos.le]
        have h2 : n ≤ 2 * (n / 2) + 1 := by omega
        have h3 : (Real.sqrt q) ^ (2 * (n / 2) + 2) ≤ (Real.sqrt q) ^ n :=
          pow_le_pow_of_le_one hq_sqrt_nonneg hq_sqrt_lt.le (by omega)
        have h4 : (Real.sqrt q) ^ (2 * (n / 2) + 2) = q ^ (n / 2) * q := by
          rw [pow_add, h1, Real.sq_sqrt hq_pos.le]
        rw [h4] at h3
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hq_pos]
        exact h3
      have hmul := mul_le_mul_of_nonneg_left hq_half (show 0 ≤ 2 * (n : ℝ) ^ 2 by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hM
      calc
        2 * (n : ℝ) ^ 2 * q ^ (n / 2) * (∑' k, |coeff k g| * r ^ k)
          ≤ 2 * (n : ℝ) ^ 2 * ((1 / q) * (Real.sqrt q) ^ n) * (∑' k, |coeff k g| * r ^ k) := hmul2
        _ = 2 / q * ((n : ℝ) ^ 2 * (Real.sqrt q) ^ n) * (∑' k, |coeff k g| * r ^ k) := by ring
    refine squeeze_zero_norm' ?_ hpow_lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs]
    have hcn : 1 / (2 * (n : ℝ) ^ 2) ≤ |cCoeff n| := by
      have h := neg_cCoeff_lower hn
      rw [abs_of_neg (cCoeff_neg hn)]
      exact h
    have hinv_cn : |cCoeff n|⁻¹ ≤ 2 * (n : ℝ) ^ 2 := by
      have hpos : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
      have := inv_anti₀ hpos hcn
      simpa using this
    calc
      |tail n| ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
          |(cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
          (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * (|coeff k g| * r ^ k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := Finset.mem_Ioc.mp hk
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hμ)]
        have hratio : |cCoeff (n - k)| / |cCoeff n| ≤ 2 * (n : ℝ) ^ 2 := by
          rw [div_eq_mul_inv]
          calc
            |cCoeff (n - k)| * |cCoeff n|⁻¹ ≤ 1 * (2 * (n : ℝ) ^ 2) :=
              mul_le_mul (abs_cCoeff_le_one _) hinv_cn (by positivity) zero_le_one
            _ = 2 * (n : ℝ) ^ 2 := one_mul _
        have hqk : μ⁻¹ ^ k = q ^ k * r ^ k := by
          dsimp [q]
          rw [← mul_pow]
          congr 1
          field_simp
        have hqle : q ^ k ≤ q ^ (n / 2) := pow_le_pow_of_le_one hq_pos.le hq_lt.le (by omega)
        rw [hqk]
        calc
          |cCoeff (n - k)| / |cCoeff n| * (|coeff k g| * (q ^ k * r ^ k))
            = (|cCoeff (n - k)| / |cCoeff n| * q ^ k) * (|coeff k g| * r ^ k) := by ring
          _ ≤ (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * (|coeff k g| * r ^ k) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hratio hqle (by positivity) (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * ∑ k ∈ Finset.Ioc (n / 2) n, |coeff k g| * r ^ k := by
        rw [← Finset.mul_sum]
      _ ≤ (2 * (n : ℝ) ^ 2 * q ^ (n / 2)) * ∑' k : ℕ, |coeff k g| * r ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hg.sum_le_tsum _ (fun _ _ => by positivity)
  have hsum_lim := hhead_tendsto.add htail_tendsto
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hhead_fin : (∑' k : ℕ, head n k) =
      ∑ k ∈ Finset.range (n / 2 + 1), (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      dsimp only [head]
      rw [if_pos (by omega)]
    · intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [head]
      rw [if_neg (by omega)]
  rw [hhead_fin]
  have hsplit :
      (∑ k ∈ Finset.range (n + 1), (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)) =
      (∑ k ∈ Finset.range (n / 2 + 1), (cCoeff (n - k) / cCoeff n) * (coeff k g * μ⁻¹ ^ k)) +
      tail n := by
    dsimp only [tail]
    have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ioc (n / 2) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ioc] at hk2
      omega
    have hunion : Finset.range (n / 2 + 1) ∪ Finset.Ioc (n / 2) n = Finset.range (n + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  rw [← hsplit, mul_comm (PowerSeries.rescale μ cSeries) g, coeff_mul_range, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk]
  have hμn : μ ^ (n - k) / μ ^ n = μ⁻¹ ^ k := by
    rw [inv_pow, div_eq_mul_inv, show μ ^ n = μ ^ (n - k) * μ ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    have h1 : μ ^ (n - k) ≠ 0 := pow_ne_zero _ hμ.ne'
    have h2 : μ ^ k ≠ 0 := pow_ne_zero _ hμ.ne'
    field_simp
  have hcn : cCoeff n ≠ 0 := (cCoeff_neg hn).ne
  have hμne : μ ^ n ≠ 0 := pow_ne_zero _ hμ.ne'
  calc
    cCoeff (n - k) / cCoeff n * (coeff k g * μ⁻¹ ^ k)
      = (cCoeff (n - k) / cCoeff n) * coeff k g * (μ ^ (n - k) / μ ^ n) := by rw [hμn]; ring
    _ = coeff k g * (cCoeff (n - k) * μ ^ (n - k)) / (cCoeff n * μ ^ n) := by field_simp

/- ### Section 5: Concrete bounds at `r = 9 / 50`, summability of `GSeries`, and main theorem -/

lemma l1_GSeries_at_r : L1Summable (9 / 50 : ℝ) GSeries := by
  set r : ℝ := 9 / 50
  have hr : 0 < r := by dsimp [r]; norm_num
  have hs2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hαr_lt : |αVal| * r < 1 := by
    have hα_pos : 0 < αVal := by unfold αVal; linarith
    rw [abs_of_pos hα_pos]
    unfold αVal; dsimp [r]; linarith
  have hβr_lt : |βVal| * r < 1 := by
    have hβ_neg : βVal < 0 := by unfold βVal; linarith
    rw [abs_of_neg hβ_neg]
    unfold βVal; dsimp [r]; linarith
  have hS_l1 : L1Summable r SSeries :=
    (l1_mul hr.le (l1_rescale_cSeries hr.le hαr_lt) (l1_rescale_cSeries hr.le hβr_lt)).1
  -- Evaluate `SSeries` at `r = 9/50` and verify `S(r) > 0`.
  have hS_sq_eval : (∑' n : ℕ, coeff n SSeries * r ^ n) ^ 2 = 376 / 2500 := by
    rw [sq, ← l1_eval_mul hr.le (by rw [abs_of_pos hr]) hS_l1 hS_l1, SSeries_sq]
    have hfin : (∑' n : ℕ, coeff n (1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2) * r ^ n) =
        ∑ n ∈ Finset.range 3, coeff n (1 - C (4 : ℝ) * X - C (4 : ℝ) * X ^ 2) * r ^ n := by
      apply tsum_eq_sum
      intro n hn
      rw [Finset.mem_range] at hn
      have h3 : 3 ≤ n := by omega
      simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        pow_two, coeff_X_mul]
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n - 1 ≠ 1 := by omega
      simp [h0, h1, h2]
    rw [hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      pow_two, coeff_X_mul]
    dsimp [r]
    norm_num
  have hS_pos : 0 < ∑' n : ℕ, coeff n SSeries * r ^ n := by
    rw [SSeries, l1_eval_mul hr.le (by rw [abs_of_pos hr])
      (l1_rescale_cSeries hr.le hαr_lt) (l1_rescale_cSeries hr.le hβr_lt)]
    have hβ_pos : 0 < ∑' n : ℕ, coeff n (PowerSeries.rescale βVal cSeries) * r ^ n := by
      have heq : ∀ n : ℕ, coeff n (PowerSeries.rescale βVal cSeries) * r ^ n =
          cCoeff n * (βVal * r) ^ n := fun n => by
        rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
      simp_rw [heq]
      apply eval_cSeries_pos_of_abs_le_half
      rw [abs_mul, abs_of_pos hr]
      have hβ_neg : βVal < 0 := by unfold βVal; linarith
      rw [abs_of_neg hβ_neg]
      unfold βVal; dsimp [r]; linarith
    have hα_pos : 0 < ∑' n : ℕ, coeff n (PowerSeries.rescale αVal cSeries) * r ^ n := by
      have heq : ∀ n : ℕ, coeff n (PowerSeries.rescale αVal cSeries) * r ^ n =
          cCoeff n * (αVal * r) ^ n := fun n => by
        rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
      simp_rw [heq]
      set x : ℝ := αVal * r
      have hx_pos : 0 < x := by dsimp [x]; unfold αVal; dsimp [r]; linarith
      have hx_le : x ≤ 88 / 100 := by dsimp [x]; unfold αVal; dsimp [r]; linarith
      have hsum : Summable fun n : ℕ => cCoeff n * x ^ n := by
        refine Summable.of_norm ?_
        have h := l1_rescale_cSeries hr.le hαr_lt
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h
        rw [Real.norm_eq_abs, coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, abs_mul, abs_mul,
          abs_pow, abs_pow]
        dsimp [x]; rw [abs_mul, abs_of_pos hr, mul_pow]; ring_nf; exact le_rfl
      -- Split off `n = 0, 1, 2` and bound the tail `n ≥ 3` by `(1/16) * (88/100)^n`.
      rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add,
        ((summable_nat_add_iff 2).mpr hsum).tsum_eq_zero_add]
      have hc0 : cCoeff 0 = 1 := rfl
      have hc1 : cCoeff 1 = -1 / 2 := by norm_num [cCoeff]
      have hc2 : cCoeff 2 = -1 / 8 := by norm_num [cCoeff]
      have hc3_bound : ∀ k : ℕ, |cCoeff (k + 3)| ≤ 1 / 16 := by
        intro k
        induction k with
        | zero => simp [cCoeff]; norm_num
        | succ m ih =>
          rw [show m + 1 + 3 = (m + 3) + 1 by omega, cCoeff, abs_mul]
          have hfac : |(2 * ((m + 3 : ℕ) : ℝ) - 1) / (2 * (((m + 3 : ℕ) : ℝ) + 1))| ≤ 1 := by
            rw [abs_le]; constructor
            · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
            · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
          calc
            _ ≤ 1 * (1 / 16 : ℝ) := mul_le_mul hfac ih (abs_nonneg _) zero_le_one
            _ = 1 / 16 := one_mul _
      have hdom : Summable fun k : ℕ => (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ (k + 3) :=
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun a b h => by omega)).mul_left (1 / 16)
      have htail_abs : Summable fun k : ℕ => |cCoeff (k + 3) * x ^ (k + 3)| := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hdom
        rw [abs_mul, abs_pow, abs_of_pos hx_pos]
        exact mul_le_mul (hc3_bound k) (pow_le_pow_left₀ hx_pos.le hx_le _) (by positivity) (by norm_num)
      have htail_le : ∑' k : ℕ, |cCoeff (k + 3) * x ^ (k + 3)| ≤
          (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3 / (1 - 88 / 100) := by
        have hdom_val : (∑' k : ℕ, (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ (k + 3)) =
            (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3 / (1 - 88 / 100) := by
          have h1 : ∀ k : ℕ, (1 / 16 : ℝ) * (88 / 100 : ℝ) ^ (k + 3) =
              ((1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3) * (88 / 100 : ℝ) ^ k := fun k => by
            rw [pow_add]; ring
          rw [tsum_congr h1, tsum_mul_left,
            tsum_geometric_of_lt_one (r := (88 / 100 : ℝ)) (by norm_num) (by norm_num)]
          ring
        rw [← hdom_val]
        refine htail_abs.tsum_le_tsum (fun k => ?_) hdom
        rw [abs_mul, abs_pow, abs_of_pos hx_pos]
        exact mul_le_mul (hc3_bound k) (pow_le_pow_left₀ hx_pos.le hx_le _) (by positivity) (by norm_num)
      have htail_ge : -((1 / 16 : ℝ) * (88 / 100 : ℝ) ^ 3 / (1 - 88 / 100)) ≤
          ∑' k : ℕ, cCoeff (k + 3) * x ^ (k + 3) := by
        have htail_norm : Summable fun k : ℕ => ‖cCoeff (k + 3) * x ^ (k + 3)‖ := by
          simpa only [Real.norm_eq_abs] using htail_abs
        have h1 := norm_tsum_le_tsum_norm htail_norm
        rw [Real.norm_eq_abs] at h1
        simp only [Real.norm_eq_abs] at h1
        linarith [(abs_le.mp (h1.trans htail_le)).1]
      have hx2 : x ^ 2 ≤ (88 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
      simp only [hc0, hc1, hc2, pow_zero, mul_one]
      have h3_shift : (∑' k : ℕ, cCoeff (k + 1 + 1 + 1) * x ^ (k + 1 + 1 + 1)) =
          ∑' k : ℕ, cCoeff (k + 3) * x ^ (k + 3) := rfl
      rw [h3_shift]
      linarith
    exact mul_pos hα_pos hβ_pos
  have hS_ge : (19 / 50 : ℝ) ≤ ∑' n : ℕ, coeff n SSeries * r ^ n := by
    have h1 : (19 / 50 : ℝ) ^ 2 ≤ (∑' n : ℕ, coeff n SSeries * r ^ n) ^ 2 := by
      rw [hS_sq_eval]; norm_num
    nlinarith
  -- Deduce `L1Summable r ASeries`, `L1Summable r USeries`, and `∑' k, |uCoeff k| * r^k < 1/2`.
  have hA_l1 : L1Summable r ASeries := by
    have h1 : ∀ n : ℕ, 2 ≤ n → |aSeq n| * r ^ n = (1 / 4 : ℝ) * (|coeff n SSeries| * r ^ n) := by
      intro n hn
      have hA := congrArg (coeff n) ASeries_closed
      simp only [ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_add,
        PowerSeries.coeff_one, PowerSeries.coeff_X] at hA
      have h0 : n ≠ 0 := by omega
      have h1' : n ≠ 1 := by omega
      simp only [h0, h1', ite_false, mul_zero, add_zero, zero_sub] at hA
      rw [hA, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      ring
    rw [L1Summable, ← summable_nat_add_iff 2]
    have hS2 : Summable fun n : ℕ => (1 / 4 : ℝ) * (|coeff (n + 2) SSeries| * r ^ (n + 2)) :=
      ((summable_nat_add_iff 2).mpr hS_l1).mul_left (1 / 4)
    refine hS2.congr fun n => ?_
    simpa [ASeries] using (h1 (n + 2) (by omega)).symm
  have hU_l1 : L1Summable r USeries := by
    rw [L1Summable, ← summable_nat_add_iff 2]
    have hA3 : Summable fun k : ℕ => (1 / (2 * r)) * (|coeff (k + 3) ASeries| * r ^ (k + 3)) :=
      ((summable_nat_add_iff 3).mpr hA_l1).mul_left (1 / (2 * r))
    have hA2 : Summable fun k : ℕ => |coeff (k + 2) ASeries| * r ^ (k + 2) :=
      (summable_nat_add_iff 2).mpr hA_l1
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hA3.add hA2)
    simp only [USeries, ASeries, PowerSeries.coeff_mk, uCoeff]
    have ha3 : 0 ≤ aSeq (k + 3) := by unfold aSeq; positivity
    have ha2 : 0 ≤ aSeq (k + 2) := by unfold aSeq; positivity
    rw [abs_of_nonneg (by positivity), abs_of_nonneg ha3, abs_of_nonneg ha2, pow_succ]
    have hrne : r ≠ 0 := hr.ne'
    exact le_of_eq (by field_simp; ring)
  have hH_l1 : L1Summable r HSeries := by
    rw [HSeries, L1Summable, ← summable_nat_add_iff 1]
    have hU1 := (summable_nat_add_iff 1).mpr hU_l1
    refine hU1.congr fun n => ?_
    simp [PowerSeries.coeff_one]
  -- Evaluate `QP_diff` at `r = 9 / 50` to obtain `∑' k, uCoeff k * r^k < 1 / 2`.
  have hU_norm_le : ∑' k : ℕ, |coeff k USeries| * r ^ k ≤ 1 / 2 := by
    have h1X_l1 : L1Summable r (1 + C (2 : ℝ) * X) := by
      rw [L1Summable, ← summable_nat_add_iff 2]
      have hzero : ∀ n : ℕ, |coeff (n + 2) (1 + C (2 : ℝ) * X)| * r ^ (n + 2) = 0 := fun n => by
        simp [PowerSeries.coeff_one]
      simp_rw [hzero]
      exact summable_zero
    have h8X_l1 : L1Summable r (C (8 : ℝ) * X) := by
      rw [L1Summable, ← summable_nat_add_iff 2]
      have hzero : ∀ n : ℕ, |coeff (n + 2) (C (8 : ℝ) * X)| * r ^ (n + 2) = 0 := fun n => by
        simp
      simp_rw [hzero]
      exact summable_zero
    have hP_eval : (∑' n : ℕ, coeff n (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) * r ^ n) =
        -1748 / 2500 := by
      rw [tsum_eq_sum (s := Finset.range 3)]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          pow_two, coeff_X_mul]
        dsimp [r]; norm_num
      · intro n hn
        rw [Finset.mem_range] at hn
        have h3 : 3 ≤ n := by omega
        simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          pow_two, coeff_X_mul]
        have h0 : n ≠ 0 := by omega
        have h1 : n ≠ 1 := by omega
        have h2 : n - 1 ≠ 1 := by omega
        simp [h0, h1, h2]
    have h1X_eval : (∑' n : ℕ, coeff n (1 + C (2 : ℝ) * X) * r ^ n) = 34 / 25 := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        dsimp [r]; norm_num
      · intro n hn
        rw [Finset.mem_range] at hn
        have h2 : 2 ≤ n := by omega
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        have h0 : n ≠ 0 := by omega
        have h1 : n ≠ 1 := by omega
        simp [h0, h1]
    have h8X_eval : (∑' n : ℕ, coeff n (C (8 : ℝ) * X) * r ^ n) = 36 / 25 := by
      rw [tsum_eq_sum (s := Finset.range 2)]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        dsimp [r]; norm_num
      · intro n hn
        rw [Finset.mem_range] at hn
        have h2 : 2 ≤ n := by omega
        simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
        have h1 : n ≠ 1 := by omega
        simp [h1]
    have hP_l1 : L1Summable r (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) := by
      rw [L1Summable, ← summable_nat_add_iff 3]
      have hzero : ∀ n : ℕ,
          |coeff (n + 3) (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2)| * r ^ (n + 3) = 0 := fun n => by
        simp [PowerSeries.coeff_one, PowerSeries.coeff_X, pow_two]
      simp_rw [hzero]
      exact summable_zero
    have hQP_eval :
        (∑' n : ℕ, coeff n ((1 + C (2 : ℝ) * X) * SSeries) * r ^ n) -
          (∑' n : ℕ, coeff n (1 - C (8 : ℝ) * X - C (8 : ℝ) * X ^ 2) * r ^ n) =
        (∑' n : ℕ, coeff n (C (8 : ℝ) * X * HSeries) * r ^ n) := by
      rw [← QP_diff]
      have hs1 := (l1_eval_summable hr.le (by rw [abs_of_pos hr]) (l1_mul hr.le h1X_l1 hS_l1).1).of_norm
      have hs2 := (l1_eval_summable hr.le (by rw [abs_of_pos hr]) hP_l1).of_norm
      rw [← hs1.tsum_sub hs2]
      apply tsum_congr
      intro n
      simp [sub_mul]
    rw [l1_eval_mul hr.le (by rw [abs_of_pos hr]) h1X_l1 hS_l1,
        l1_eval_mul hr.le (by rw [abs_of_pos hr]) h8X_l1 hH_l1,
        h1X_eval, hP_eval, h8X_eval] at hQP_eval
    have hH_eval : (∑' n : ℕ, coeff n HSeries * r ^ n) = 1 - ∑' n : ℕ, coeff n USeries * r ^ n := by
      have h1_eval : (∑' n : ℕ, coeff n (1 : PowerSeries ℝ) * r ^ n) = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [PowerSeries.coeff_one, hn]
      have hs1 : Summable fun n : ℕ => coeff n (1 : PowerSeries ℝ) * r ^ n := by
        rw [← summable_nat_add_iff 1]
        simp [PowerSeries.coeff_one]
      have hs2 := (l1_eval_summable hr.le (by rw [abs_of_pos hr]) hU_l1).of_norm
      rw [← h1_eval, ← hs1.tsum_sub hs2]
      apply tsum_congr
      intro n
      simp [HSeries, sub_mul]
    have hU_abs_eq : (∑' k : ℕ, |coeff k USeries| * r ^ k) = ∑' k : ℕ, coeff k USeries * r ^ k := by
      apply tsum_congr
      intro k
      simp [USeries, abs_of_nonneg (uCoeff_nonneg k)]
    rw [hU_abs_eq]
    linarith
  -- By submultiplicativity of the `ℓ¹_r` norm, `‖U^m‖_r ≤ (1/2)^m`, so `GSeries` is `ℓ¹_r`-summable.
  have hUm_l1 : ∀ m : ℕ, L1Summable r (USeries ^ m) ∧
      (∑' n : ℕ, |coeff n (USeries ^ m)| * r ^ n) ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      have h1 : L1Summable r (1 : PowerSeries ℝ) := by
        rw [L1Summable, ← summable_nat_add_iff 1]
        simp [PowerSeries.coeff_one]
      refine ⟨by simpa using h1, ?_⟩
      simp only [pow_zero]
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [PowerSeries.coeff_one, hn]
    | succ m ih =>
      rw [pow_succ]
      have hmul := l1_mul hr.le ih.1 hU_l1
      refine ⟨hmul.1, hmul.2.trans ?_⟩
      rw [pow_succ]
      exact mul_le_mul ih.2 hU_norm_le (tsum_nonneg fun _ => by positivity) (by positivity)
  have hUm_nonneg : ∀ m n : ℕ, 0 ≤ coeff n (USeries ^ m) := by
    intro m
    induction m with
    | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro n
      rw [pow_succ, coeff_mul_range]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (by simpa [USeries] using uCoeff_nonneg _)
  apply summable_of_sum_range_le (c := 2)
  · intro n; positivity
  · intro N
    have h1 :
        (∑ n ∈ Finset.range N, |coeff n GSeries| * r ^ n) ≤
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, |coeff n (USeries ^ m)| * r ^ n := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_range.mp hn
      simp only [GSeries, PowerSeries.coeff_mk]
      have hnonneg : 0 ≤ ∑ m ∈ Finset.range (n + 1), dCoeff m * coeff n (USeries ^ m) :=
        Finset.sum_nonneg fun m _ => mul_nonneg (dCoeff_nonneg m) (hUm_nonneg m n)
      rw [abs_of_nonneg hnonneg, Finset.sum_mul]
      calc
        ∑ m ∈ Finset.range (n + 1), dCoeff m * coeff n (USeries ^ m) * r ^ n
          ≤ ∑ m ∈ Finset.range (n + 1), |coeff n (USeries ^ m)| * r ^ n := by
            apply Finset.sum_le_sum
            intro m _
            rw [abs_of_nonneg (hUm_nonneg m n)]
            have hle : dCoeff m * coeff n (USeries ^ m) ≤ 1 * coeff n (USeries ^ m) :=
              mul_le_mul_of_nonneg_right (dCoeff_le_one m) (hUm_nonneg m n)
            rw [one_mul] at hle
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ ∑ m ∈ Finset.range N, |coeff n (USeries ^ m)| * r ^ n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    calc
      ∑ n ∈ Finset.range N, |coeff n GSeries| * r ^ n
        ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, |coeff n (USeries ^ m)| * r ^ n := by
          rw [Finset.sum_comm]; exact h1
      _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
          apply Finset.sum_le_sum
          intro m _
          exact ((hUm_l1 m).1.sum_le_tsum _ (fun _ _ => by positivity)).trans (hUm_l1 m).2
      _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun _ _ => by positivity)
      _ = 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma GSeries_eval_pos {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9 / 50) :
    0 < ∑' n : ℕ, coeff n GSeries * x ^ n := by
  have hsum : Summable fun n : ℕ => coeff n GSeries * x ^ n :=
    (l1_eval_summable (by norm_num) (by rw [abs_of_nonneg hx0]; exact hx) l1_GSeries_at_r).of_norm
  have hUm_nonneg : ∀ m n : ℕ, 0 ≤ coeff n (USeries ^ m) := by
    intro m
    induction m with
    | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
    | succ m ih =>
      intro n
      rw [pow_succ, coeff_mul_range]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (by simpa [USeries] using uCoeff_nonneg _)
  have hG_nonneg : ∀ n : ℕ, 0 ≤ coeff n GSeries := by
    intro n
    simp only [GSeries, PowerSeries.coeff_mk]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (dCoeff_nonneg m) (hUm_nonneg m n)
  have h0 : (1 : ℝ) ≤ ∑' n : ℕ, coeff n GSeries * x ^ n := by
    have hle := hsum.le_tsum 0 (fun n _ => mul_nonneg (hG_nonneg n) (pow_nonneg hx0 n))
    simpa [GSeries, dCoeff] using hle
  linarith

/-- Main theorem proving `OMA.R_mo_281138_R1.H3`. -/
theorem proof_H3 : OMA.R_mo_281138_R1.H3 := by
  have hs2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_lo : (223 / 100 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < (224 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hα_pos : 0 < αVal := by unfold αVal; linarith
  have hγ_pos : 0 < γVal := by unfold γVal; linarith
  have hα_lt_γ : αVal < γVal := by unfold αVal γVal; linarith
  -- Asymptotic for `aSeq`: `aSeq n / ((-cCoeff n) * αVal ^ n) → L_A > 0`.
  let L_A : ℝ := (1 / 4 : ℝ) * ∑' k : ℕ, coeff k (PowerSeries.rescale βVal cSeries) * αVal⁻¹ ^ k
  have hLA_pos : 0 < L_A := by
    dsimp [L_A]
    apply mul_pos (by norm_num)
    have heq : ∀ k : ℕ, coeff k (PowerSeries.rescale βVal cSeries) * αVal⁻¹ ^ k =
        cCoeff k * (βVal * αVal⁻¹) ^ k := fun k => by
      rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
    simp_rw [heq]
    apply eval_cSeries_pos_of_abs_le_half
    rw [abs_mul, abs_inv, abs_of_pos hα_pos]
    have hβ_neg : βVal < 0 := by unfold βVal; linarith
    rw [abs_of_neg hβ_neg, mul_inv_le_iff₀ hα_pos]
    unfold αVal βVal; linarith
  have ha_lim : Tendsto (fun n : ℕ => aSeq n / ((-cCoeff n) * αVal ^ n)) atTop (𝓝 L_A) := by
    have h1 := tendsto_mul_rescale_cSeries (μ := αVal) (r := 1 / 4) (g := PowerSeries.rescale βVal cSeries)
      hα_pos (by norm_num) (by unfold αVal; linarith)
      (l1_rescale_cSeries (by norm_num) (by
        have hβ_neg : βVal < 0 := by unfold βVal; linarith
        rw [abs_of_neg hβ_neg]; unfold βVal; linarith))
    have h2 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) *
        (coeff n SSeries / (cCoeff n * αVal ^ n))) atTop (𝓝 L_A) :=
      tendsto_const_nhds.mul h1
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hA := congrArg (coeff n) ASeries_closed
    simp only [ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X] at hA
    have h0 : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    simp only [h0, h1', ite_false, mul_zero, add_zero, zero_sub] at hA
    rw [hA]
    ring
  -- Asymptotic for `bSeq`: `bSeq n / ((-cCoeff n) * γVal ^ n) → L_B > 0`.
  set r : ℝ := 9 / 50
  have hr : 0 < r := by dsimp [r]; norm_num
  have hγr : 1 < γVal * r := by unfold γVal; dsimp [r]; linarith
  have hδr : |δVal| * r < 1 := by
    have hδ_neg : δVal < 0 := by unfold δVal; linarith
    rw [abs_of_neg hδ_neg]; unfold δVal; dsimp [r]; linarith
  have hm1r : |(-1 : ℝ)| * r < 1 := by dsimp [r]; norm_num
  have hW_l1 : L1Summable r WSeries :=
    (l1_mul hr.le (l1_rescale_cSeries hr.le hδr)
      (l1_mul hr.le (l1_rescale_cSeries hr.le hm1r) l1_GSeries_at_r).1).1
  let L_B : ℝ := (1 / 2 : ℝ) * ∑' k : ℕ, coeff k WSeries * γVal⁻¹ ^ k
  have hLB_pos : 0 < L_B := by
    dsimp [L_B]
    apply mul_pos (by norm_num)
    have hγinv_le : |γVal⁻¹| ≤ r := by
      rw [abs_of_pos (inv_pos.mpr hγ_pos)]
      exact (inv_le_iff_one_le_mul₀' hγ_pos).mpr hγr.le
    rw [WSeries,
      l1_eval_mul hr.le hγinv_le (l1_rescale_cSeries hr.le hδr)
        (l1_mul hr.le (l1_rescale_cSeries hr.le hm1r) l1_GSeries_at_r).1,
      l1_eval_mul hr.le hγinv_le (l1_rescale_cSeries hr.le hm1r) l1_GSeries_at_r]
    apply mul_pos
    · have heq : ∀ k : ℕ, coeff k (PowerSeries.rescale δVal cSeries) * γVal⁻¹ ^ k =
          cCoeff k * (δVal * γVal⁻¹) ^ k := fun k => by
        rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
      simp_rw [heq]
      apply eval_cSeries_pos_of_abs_le_half
      rw [abs_mul, abs_inv, abs_of_pos hγ_pos]
      have hδ_neg : δVal < 0 := by unfold δVal; linarith
      rw [abs_of_neg hδ_neg, mul_inv_le_iff₀ hγ_pos]
      unfold γVal δVal; linarith
    · apply mul_pos
      · have heq : ∀ k : ℕ, coeff k (PowerSeries.rescale (-1) cSeries) * γVal⁻¹ ^ k =
            cCoeff k * ((-1) * γVal⁻¹) ^ k := fun k => by
          rw [coeff_rescale_eq, cSeries, PowerSeries.coeff_mk, mul_pow]; ring
        simp_rw [heq]
        apply eval_cSeries_pos_of_abs_le_half
        rw [abs_mul, abs_neg, abs_one, one_mul, abs_inv, abs_of_pos hγ_pos, inv_le_iff_one_le_mul₀' hγ_pos]
        unfold γVal; linarith
      · apply GSeries_eval_pos (inv_nonneg.mpr hγ_pos.le)
        exact (inv_le_iff_one_le_mul₀' hγ_pos).mpr hγr.le
  have hb_lim : Tendsto (fun n : ℕ => bSeq n / ((-cCoeff n) * γVal ^ n)) atTop (𝓝 L_B) := by
    have hRB_lim := tendsto_mul_rescale_cSeries (μ := γVal) (r := r) (g := WSeries)
      hγ_pos hr hγr hW_l1
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) *
        (coeff n RBSeries / (cCoeff n * γVal ^ n))) atTop (𝓝 L_B) :=
      tendsto_const_nhds.mul hRB_lim
    have hratio_pow : Tendsto (fun n : ℕ => (αVal / γVal) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα_pos.le hγ_pos.le)
        ((div_lt_one hγ_pos).mpr hα_lt_γ)
    have hA_negl : Tendsto (fun n : ℕ => aSeq n / ((-cCoeff n) * γVal ^ n)) atTop (𝓝 0) := by
      have hmul := ha_lim.mul hratio_pow
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hαne : αVal ^ n ≠ 0 := pow_ne_zero n hα_pos.ne'
      have hγne : γVal ^ n ≠ 0 := pow_ne_zero n hγ_pos.ne'
      have hcne : (-cCoeff n) ≠ 0 := (neg_pos.mpr (cCoeff_neg hn)).ne'
      rw [div_pow]
      field_simp
    have hcomb := h1.sub hA_negl
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hB := congrArg (coeff n) BSeries_closed
    simp only [BSeries, ASeries, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X] at hB
    have h0 : n ≠ 0 := by omega
    have h1' : n ≠ 1 := by omega
    simp only [h0, h1', ite_false, mul_zero, add_zero, zero_sub] at hB
    rw [hB]
    ring
  -- Divide the two asymptotics: `-cCoeff n` cancels and `γVal / αVal = (√2 - 1) / (3 / √5 - 1)`.
  refine ⟨L_B / L_A, div_pos hLB_pos hLA_pos, ?_⟩
  have hdiv := hb_lim.div ha_lim hLA_pos.ne'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hcn : cCoeff n ≠ 0 := (cCoeff_neg (by omega)).ne
  have hαn : αVal ^ n ≠ 0 := pow_ne_zero n hα_pos.ne'
  have hγn : γVal ^ n ≠ 0 := pow_ne_zero n hγ_pos.ne'
  rw [← γVal_div_αVal, mean, div_pow]
  change bSeq n / ((-cCoeff n) * γVal ^ n) / (aSeq n / ((-cCoeff n) * αVal ^ n)) =
    bSeq n / aSeq n / (γVal ^ n / αVal ^ n)
  field_simp

end
end MO281138H3

theorem OMA.solution : OMA.R_mo_281138_R1.H3 := MO281138H3.proof_H3
