import OMAStatements.S_mo_451132

open Finset Filter
open scoped Topology FinsetFamily

namespace OMA.P_mo_451132

open OMA.S_mo_451132

noncomputable section

variable {I J : Type} [DecidableEq I] [DecidableEq J]

theorem weight_nonneg {p : ℝ} {A X : Finset I} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ weight p A X :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem average_nonneg {p : ℝ} {A : Finset I} {f : Finset I → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hf : ∀ X ⊆ A, 0 ≤ f X) : 0 ≤ average p A f :=
  sum_nonneg fun X hX => mul_nonneg (weight_nonneg hp hp') (hf X (mem_powerset.mp hX))

theorem average_mono {p : ℝ} {A : Finset I} {f g : Finset I → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hfg : ∀ X ⊆ A, f X ≤ g X) :
    average p A f ≤ average p A g :=
  sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (hfg X (mem_powerset.mp hX)) (weight_nonneg hp hp')

theorem average_congr {p : ℝ} {A : Finset I} {f g : Finset I → ℝ}
    (hfg : ∀ X ⊆ A, f X = g X) : average p A f = average p A g :=
  sum_congr rfl (fun X hX => congrArg (_ * ·) (hfg X (mem_powerset.mp hX)))

theorem average_add (p : ℝ) (A : Finset I) (f g : Finset I → ℝ) :
    average p A (fun X => f X + g X) = average p A f + average p A g := by
  simp only [average, mul_add, sum_add_distrib]

theorem average_const_mul (p : ℝ) (A : Finset I) (c : ℝ) (f : Finset I → ℝ) :
    average p A (fun X => c * f X) = c * average p A f := by
  simp only [average, mul_sum]
  exact sum_congr rfl fun X _ => by ring

theorem average_sum {K : Type} (p : ℝ) (A : Finset I) (S : Finset K)
    (f : K → Finset I → ℝ) :
    average p A (fun X => ∑ i ∈ S, f i X) = ∑ i ∈ S, average p A (f i) := by
  simp only [average, mul_sum, sum_comm (s := A.powerset)]

theorem weight_union (p : ℝ) {A B X Y : Finset I}
    (hAB : Disjoint A B) (hX : X ⊆ A) (hY : Y ⊆ B) :
    weight p (A ∪ B) (X ∪ Y) = weight p A X * weight p B Y := by
  have h₁ : Disjoint X Y := hAB.mono hX hY
  have h₂ : Disjoint (A \ X) (B \ Y) := hAB.mono sdiff_subset sdiff_subset
  have he : (A ∪ B) \ (X ∪ Y) = (A \ X) ∪ (B \ Y) := by
    ext i
    have hd : ¬ (i ∈ A ∧ i ∈ B) := fun h => Finset.disjoint_left.mp hAB h.1 h.2
    simp only [mem_union]
    grind
  rw [weight, he, card_union_of_disjoint h₁, card_union_of_disjoint h₂, pow_add, pow_add]
  unfold weight
  ring

theorem average_union (p : ℝ) {A B : Finset I} (hAB : Disjoint A B)
    (f : Finset I → ℝ) :
    average p (A ∪ B) f = average p A (fun X => average p B (fun Y => f (X ∪ Y))) := by
  classical
  unfold average
  trans ∑ z ∈ A.powerset ×ˢ B.powerset, weight p (A ∪ B) (z.1 ∪ z.2) * f (z.1 ∪ z.2)
  · symm
    apply sum_bij (fun z _ => z.1 ∪ z.2)
    · intro z hz
      obtain ⟨hx, hy⟩ := mem_product.mp hz
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hx) (mem_powerset.mp hy))
    · intro x hx y hy he
      have hxA := mem_powerset.mp (mem_product.mp hx).1
      have hxB := mem_powerset.mp (mem_product.mp hx).2
      have hyA := mem_powerset.mp (mem_product.mp hy).1
      have hyB := mem_powerset.mp (mem_product.mp hy).2
      have horA (Y : Finset I) (hY : Y ⊆ B) : Disjoint Y A := hAB.symm.mono_left hY
      have horB (X : Finset I) (hX : X ⊆ A) : Disjoint X B := hAB.mono_left hX
      apply Prod.ext
      · simpa only [union_inter_distrib_right, inter_eq_left.mpr hxA, inter_eq_left.mpr hyA,
          disjoint_iff_inter_eq_empty.mp (horA _ hxB), disjoint_iff_inter_eq_empty.mp (horA _ hyB),
          union_empty] using congrArg (· ∩ A) he
      · simpa only [union_inter_distrib_right, inter_eq_left.mpr hxB, inter_eq_left.mpr hyB,
          disjoint_iff_inter_eq_empty.mp (horB _ hxA), disjoint_iff_inter_eq_empty.mp (horB _ hyA),
          empty_union] using congrArg (· ∩ B) he
    · intro Z hZ
      refine ⟨(Z ∩ A, Z ∩ B), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩, ?_⟩
      rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hZ)]
    · intro z hz
      rfl
  · rw [sum_product]
    apply sum_congr rfl
    intro X hx
    rw [mul_sum]
    apply sum_congr rfl
    intro Y hy
    rw [weight_union p hAB (mem_powerset.mp hx) (mem_powerset.mp hy), mul_assoc]

theorem average_empty (p : ℝ) (f : Finset I → ℝ) : average p ∅ f = f ∅ := by
  simp [average, weight]

theorem average_singleton (p : ℝ) (i : I) (f : Finset I → ℝ) :
    average p {i} f = (1 - p) * f ∅ + p * f {i} := by
  have hs : ({i} : Finset I).powerset = {∅, {i}} := by
    ext X
    simp [Finset.subset_singleton_iff]
  simp [average, weight, hs]

theorem average_one (p : ℝ) (A : Finset I) : average p A (fun _ => 1) = 1 := by
  induction A using Finset.induction_on with
  | empty => exact average_empty _ _
  | insert i A hi ih =>
      rw [← singleton_union, average_union p (by simp [hi]), average_singleton]
      change (1 - p) * average p A (fun _ => 1) + p * average p A (fun _ => 1) = 1
      rw [ih]
      ring

theorem average_const (p : ℝ) (A : Finset I) (c : ℝ) :
    average p A (fun _ => c) = c := by
  simpa only [mul_one, average_one] using average_const_mul p A c (fun _ => 1)

theorem average_split (p : ℝ) {A B : Finset I} (hB : B ⊆ A) (f : Finset I → ℝ) :
    average p A f = average p B (fun X => average p (A \ B) (fun Y => f (X ∪ Y))) := by
  rw [← average_union p (disjoint_sdiff_self_right), union_sdiff_of_subset hB]

theorem average_marginal (p : ℝ) {A B : Finset I} (hB : B ⊆ A) (f : Finset I → ℝ) :
    average p A (fun X => f (X ∩ B)) = average p B f := by
  rw [average_split p hB]
  apply average_congr
  intro X hx
  calc
    _ = average p (A \ B) (fun _ => f X) := by
      apply average_congr
      intro Y hy
      rw [union_inter_distrib_right, inter_eq_left.mpr hx,
        disjoint_iff_inter_eq_empty.mp (disjoint_sdiff_self_left.mono_left hy), union_empty]
    _ = f X := average_const _ _ _

def bit (P : Prop) : ℝ := by
  classical
  exact if P then 1 else 0

theorem bit_nonneg (P : Prop) : 0 ≤ bit P := by
  unfold bit
  split_ifs <;> norm_num

theorem bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · simp [bit, hp, h hp]
  · simpa [bit, hp] using bit_nonneg Q

theorem average_no_hit (p : ℝ) {A B : Finset I} (hB : B ⊆ A) :
    average p A (fun X => bit (Disjoint B X)) = (1 - p) ^ B.card := by
  trans average p A (fun X => bit (X ∩ B = ∅))
  · apply average_congr
    intro X _
    have h : Disjoint B X ↔ X ∩ B = ∅ := disjoint_iff_inter_eq_empty.trans (by rw [inter_comm])
    by_cases hh : X ∩ B = ∅ <;> simp [bit, h, hh]
  rw [average_marginal p hB (fun Y => bit (Y = ∅))]
  classical
  simp [average, bit, weight]

theorem weight_modular (p : ℝ) (A X Y : Finset I) :
    weight p A X * weight p A Y = weight p A (X ∩ Y) * weight p A (X ∪ Y) := by
  have h₁ := card_union_add_card_inter X Y
  have h₂ := card_union_add_card_inter (A \ X) (A \ Y)
  have hs : (A \ X) ∪ (A \ Y) = A \ (X ∩ Y) := by ext x; simp; tauto
  have ht : (A \ X) ∩ (A \ Y) = A \ (X ∪ Y) := by ext x; simp; tauto
  rw [hs, ht] at h₂
  simp only [weight, mul_mul_mul_comm, ← pow_add]
  rw [← h₂, ← h₁, Nat.add_comm (X ∪ Y).card]
  simp only [pow_add]
  ring

theorem average_fkg [Fintype I] {p : ℝ} {A : Finset I} {f g : Finset I → ℝ}
    (hp : 0 ≤ p) (hP : p ≤ 1) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hmf : Monotone f) (hmg : Monotone g) :
    average p A f * average p A g ≤ average p A (fun X => f X * g X) := by
  classical
  let μ : Finset I → ℝ := fun X => if X ⊆ A then weight p A X else 0
  have hμ : 0 ≤ μ := by
    intro X
    dsimp [μ]
    split_ifs
    · exact weight_nonneg hp hP
    · exact le_rfl
  have hmod (X Y : Finset I) : μ X * μ Y ≤ μ (X ⊓ Y) * μ (X ⊔ Y) := by
    by_cases hx : X ⊆ A
    · by_cases hy : Y ⊆ A
      · have hi : X ∩ Y ⊆ A := inter_subset_left.trans hx
        have hu : X ∪ Y ⊆ A := union_subset hx hy
        simpa [μ, hx, hy, hi, hu] using (weight_modular p A X Y).le
      · rw [show μ Y = 0 from if_neg hy, mul_zero]
        exact mul_nonneg (hμ _) (hμ _)
    · rw [show μ X = 0 from if_neg hx, zero_mul]
      exact mul_nonneg (hμ _) (hμ _)
  have he (k : Finset I → ℝ) : ∑ X, μ X * k X = average p A k := by
    change ∑ X, (if X ⊆ A then weight p A X else 0) * k X = _
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext X
    simp
  have h := fkg f g μ hμ hf hg hmf hmg hmod
  have hone : ∑ X, μ X = 1 := by
    simpa only [mul_one, average_one] using he (fun _ => 1)
  rw [he f, he g, hone, one_mul, he (fun X => f X * g X)] at h
  exact h

theorem average_hit (p : ℝ) {A B : Finset I} (hB : B ⊆ A) :
    average p A (fun X => bit ((B ∩ X).Nonempty)) = 1 - (1 - p) ^ B.card := by
  have h := average_add p A (fun X => bit ((B ∩ X).Nonempty)) (fun X => bit (Disjoint B X))
  rw [average_no_hit p hB] at h
  have hca : average p A (fun X => bit ((B ∩ X).Nonempty) + bit (Disjoint B X)) = 1 := by
    rw [← average_one p A]
    apply average_congr
    intro X _
    by_cases hh : Disjoint B X <;> simp [bit, ← Finset.not_disjoint_iff_nonempty_inter, hh]
  rw [hca] at h
  linarith

theorem hit_mono (B : Finset I) : Monotone (fun X => bit ((B ∩ X).Nonempty)) :=
  fun _ _ h => bit_mono (fun hx => hx.mono (fun _x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, h (mem_inter.mp hx).2⟩))

theorem average_all_hit [Fintype I] {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1)
    (A : Finset I) (S : Finset J) (B : J → Finset I) (hB : ∀ j ∈ S, B j ⊆ A) :
    ∏ j ∈ S, (1 - (1 - p) ^ (B j).card) ≤
      average p A (fun X => bit (∀ j ∈ S, (B j ∩ X).Nonempty)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [bit, average_one]
  | insert i S hi ih =>
    let f : Finset I → ℝ := fun X => bit ((B i ∩ X).Nonempty)
    let g : Finset I → ℝ := fun X => bit (∀ j ∈ S, (B j ∩ X).Nonempty)
    have hf : 0 ≤ f := fun _ => bit_nonneg _
    have hg : 0 ≤ g := fun _ => bit_nonneg _
    have hmono : Monotone g := fun X Y hXY =>
      bit_mono (fun h j hj => (h j hj).mono (fun _x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, hXY (mem_inter.mp hx).2⟩))
    have hfg : average p A f * average p A g ≤ average p A (fun X => f X * g X) :=
      average_fkg hp hP hf hg (hit_mono _) hmono
    have hEi : average p A f = 1 - (1 - p) ^ (B i).card :=
      average_hit p (hB _ (mem_insert_self _ _))
    rw [prod_insert hi, ← hEi]
    refine (mul_le_mul_of_nonneg_left (ih (fun j hj => hB j (mem_insert_of_mem hj)))
      (average_nonneg hp hP (fun X _ => hf X))).trans (hfg.trans_eq ?_)
    apply average_congr
    intro X _
    change bit ((B i ∩ X).Nonempty) * bit (∀ j ∈ S, (B j ∩ X).Nonempty) = _
    by_cases hFi : (B i ∩ X).Nonempty <;> by_cases hG : ∀ j ∈ S, (B j ∩ X).Nonempty <;>
      simp [bit, hFi, hG]

theorem inter_union_left {X Y W : Finset I} (hX : X ⊆ W) (hY : Disjoint Y W) :
    (X ∪ Y) ∩ W = X := by
  rw [union_inter_distrib_right, inter_eq_left.mpr hX, disjoint_iff_inter_eq_empty.mp hY, union_empty]

theorem inter_union_right {X Y W : Finset I} (hX : Disjoint X W) :
    (X ∪ Y) ∩ W = Y ∩ W := by
  rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hX, empty_union]

theorem average_disjoint_product (p : ℝ) (A : Finset I) (S : Finset J) (W : J → Finset I)
    (F : J → Finset I → ℝ) (hW : ∀ j ∈ S, W j ⊆ A)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j)) :
    average p A (fun X => ∏ j ∈ S, F j (X ∩ W j)) =
      ∏ j ∈ S, average p (W j) (F j) := by
  classical
  induction S using Finset.induction_on generalizing A with
  | empty => simp [average_one]
  | insert i S hi ih =>
    have hiS := mem_insert_self i S
    have hinc : W i ⊆ A := hW _ hiS
    have hdis (j : J) (hj : j ∈ S) : Disjoint (W i) (W j) :=
      hd i hiS j (mem_insert_of_mem hj) (fun he => hi (he ▸ hj))
    have hW' (j : J) (hj : j ∈ S) : W j ⊆ A \ W i := by
      intro z hz
      exact mem_sdiff.mpr ⟨hW _ (mem_insert_of_mem hj) hz, fun hzi =>
        Finset.disjoint_left.mp (hdis j hj) hzi hz⟩
    simp only [prod_insert hi]
    rw [average_split p hinc]
    have hh : ∀ X ⊆ W i,
        average p (A \ W i) (fun Y => F i ((X ∪ Y) ∩ W i) * ∏ j ∈ S, F j ((X ∪ Y) ∩ W j)) =
          F i X * average p (A \ W i) (fun Y => ∏ j ∈ S, F j (Y ∩ W j)) := by
      intro X hX
      rw [← average_const_mul]
      apply average_congr
      intro Y hY
      rw [inter_union_left hX (disjoint_sdiff_self_left.mono_left hY)]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [inter_union_right ((hdis j hj).mono_left hX)]
    rw [← ih _ hW' (fun i' hi' j hj h => hd _ (mem_insert_of_mem hi') _ (mem_insert_of_mem hj) h)]
    simp only [mul_comm _ (average p (A \ W i) _)]
    rw [← average_const_mul]
    apply average_congr
    intro X hX
    exact (hh X hX).trans (mul_comm _ _)

def incident (T : J → Finset I) (V : Finset J) (i : I) : Finset J :=
  V.filter fun j => i ∈ T j

def residual (T : J → Finset I) (U : Finset I) (j : J) : Finset I := T j ∩ U

def neighbors (T : J → Finset I) (V : Finset J) (i : I) : Finset I :=
  insert i ((incident T V i).biUnion T)

abbrev disguised (T : J → Finset I) (V : Finset J) (i : I) (X : Finset I) : Prop :=
  ∀ j ∈ incident T V i, ((T j).erase i ∩ X).Nonempty

omit [DecidableEq J] in
theorem mem_neighbors {T : J → Finset I} {V : Finset J} {i x : I} :
    x ∈ neighbors T V i ↔ x = i ∨ ∃ j ∈ V, i ∈ T j ∧ x ∈ T j := by
  simp only [neighbors, mem_insert, mem_biUnion, incident, mem_filter, and_assoc]

omit [DecidableEq J] in
theorem neighbors_self (T : J → Finset I) (V : Finset J) (i : I) : i ∈ neighbors T V i :=
  mem_neighbors.mpr (Or.inl rfl)

omit [DecidableEq J] in
theorem neighbors_symm {T : J → Finset I} {V : Finset J} {i x : I} :
    x ∈ neighbors T V i ↔ i ∈ neighbors T V x := by
  rw [mem_neighbors, mem_neighbors]
  grind

omit [DecidableEq J] in
theorem neighbors_sub {T : J → Finset I} {V : Finset J} {U : Finset I} {i : I}
    (hi : i ∈ U) (hV : ∀ j ∈ V, T j ⊆ U) : neighbors T V i ⊆ U := by
  intro x hx
  rcases mem_neighbors.mp hx with rfl | ⟨j, hj, _, hx⟩
  · exact hi
  · exact hV j hj hx

omit [DecidableEq J] in
theorem neighbors_card {T : J → Finset I} {V : Finset J} {i : I} {K D : ℕ}
    (hK : ∀ j ∈ V, (T j).card ≤ K) (hD : (incident T V i).card ≤ D) :
    (neighbors T V i).card ≤ D * K + 1 := by
  calc
    _ ≤ ((incident T V i).biUnion T).card + 1 := card_insert_le _ _
    _ ≤ (∑ j ∈ incident T V i, (T j).card) + 1 := Nat.add_le_add_right card_biUnion_le _
    _ ≤ D * K + 1 := by
      apply Nat.add_le_add_right
      refine le_trans (sum_le_sum (fun j hj => hK j (mem_filter.mp hj).1)) ?_
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right K hD

omit [DecidableEq J] in
theorem weighted_incidence (T : J → Finset I) (U : Finset I) (V : Finset J) (cost : J → ℝ) :
    ∑ i ∈ U, ∑ j ∈ incident T V i, cost j =
      ∑ j ∈ V, ((residual T U j).card : ℝ) * cost j := by
  classical
  simp only [incident, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have h : U.filter (fun i => i ∈ T j) = residual T U j := by
    ext i
    simp [residual, and_comm]
  rw [← sum_filter, h, sum_const, nsmul_eq_mul]

omit [DecidableEq J] in
theorem high_count [Fintype I] (T : J → Finset I) (V : Finset J) (K D : ℕ)
    (hsmall : ∀ j ∈ V, (T j).card ≤ K) :
    (((univ.filter (fun i => D < (incident T V i).card)).card : ℕ) : ℝ) * D ≤
      (V.card : ℝ) * K := by
  let W : Finset I := univ.filter fun i => D < (incident T V i).card
  calc
    _ = ∑ i ∈ W, (D : ℝ) := by simp [W, nsmul_eq_mul]
    _ ≤ ∑ i ∈ W, ∑ j ∈ incident T V i, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (mem_filter.mp hi).2.le
    _ = ∑ j ∈ V, ((residual T W j).card : ℝ) * 1 := weighted_incidence _ _ _ _
    _ ≤ ∑ j ∈ V, (K : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [mul_one]
      exact_mod_cast (card_le_card (inter_subset_left : residual T W j ⊆ T j)).trans (hsmall _ hj)
    _ = _ := by simp [nsmul_eq_mul]

theorem peel_singletons (T : J → Finset I) (U : Finset I) (V : Finset J) :
    ∃ U' V', U' ⊆ U ∧ V' ⊆ V ∧ U'.card + V.card = U.card + V'.card ∧
      (∀ j ∈ V', (residual T U' j).card ≠ 1) ∧
      ∀ j ∈ V, j ∉ V' → Disjoint (T j) U' := by
  classical
  induction V using Finset.strongInductionOn generalizing U with
  | _ V ih =>
    by_cases h : ∃ j ∈ V, (residual T U j).card = 1
    · obtain ⟨j, hj, hcard⟩ := h
      obtain ⟨i, hi⟩ := card_eq_one.mp hcard
      have his : i ∈ residual T U j := by rw [hi]; exact mem_singleton_self i
      have hiU : i ∈ U := (mem_inter.mp his).2
      obtain ⟨U', V', hU', hV', hbal, hsing, hdh⟩ :=
        ih (V.erase j) (erase_ssubset hj) (U.erase i)
      refine ⟨U', V', hU'.trans (erase_subset ..), hV'.trans (erase_subset ..), ?_, hsing, ?_⟩
      · rw [card_erase_of_mem hj, card_erase_of_mem hiU] at hbal
        have hVpos := card_pos.mpr ⟨j, hj⟩
        have hUpos := card_pos.mpr ⟨i, hiU⟩
        omega
      · intro j' hj' hnv
        by_cases hje : j' = j
        · subst j'
          apply Finset.disjoint_left.mpr
          intro x hxT hxU
          have hx : x ∈ residual T U j := mem_inter.mpr ⟨hxT, (mem_erase.mp (hU' hxU)).2⟩
          rw [hi, mem_singleton] at hx
          exact (mem_erase.mp (hU' hxU)).1 hx
        · exact hdh j' (mem_erase.mpr ⟨hje, hj'⟩) hnv
    · exact ⟨U, V, Subset.rfl, Subset.rfl, rfl,
        fun j hj he => h ⟨j, hj, he⟩, fun _ hj hnv => (hnv hj).elim⟩

theorem subfamily_separated (G : Finset I) (N : I → Finset I) (D : ℕ)
    (hself : ∀ i ∈ G, i ∈ N i)
    (hD : ∀ i ∈ G, (G.filter fun j => ¬ Disjoint (N i) (N j)).card ≤ D) :
    ∃ S ⊆ G, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (N i) (N j)) ∧ G.card ≤ D * S.card := by
  classical
  let P (S : Finset I) : Prop := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (N i) (N j)
  let C := G.powerset.filter P
  have hne : C.Nonempty := ⟨∅, by simp [C, P]⟩
  obtain ⟨S, hS, hmax⟩ := C.exists_max_image card hne
  have hSG := mem_powerset.mp (mem_filter.mp hS).1
  have hsep := (mem_filter.mp hS).2
  refine ⟨S, hSG, hsep, ?_⟩
  have hcov : G ⊆ S.biUnion (fun i => G.filter (fun j => ¬ Disjoint (N i) (N j))) := by
    intro j hj
    by_contra hmiss
    have hdis : ∀ i ∈ S, Disjoint (N i) (N j) := by
      intro i hi
      by_contra hnot
      exact hmiss (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hj, hnot⟩⟩)
    have hjS : j ∉ S := by
      intro h
      exact Finset.disjoint_left.mp (hdis j h) (hself j hj) (hself j hj)
    have hins : insert j S ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj hSG), ?_⟩
      intro i hi k hk hne
      rcases mem_insert.mp hi with hie | hiS
      · rcases mem_insert.mp hk with hke | hkS
        · exact (hne (hie.trans hke.symm)).elim
        · exact hie ▸ (hdis k hkS).symm
      · rcases mem_insert.mp hk with hke | hkS
        · exact hke ▸ hdis i hiS
        · exact hsep i hiS k hkS hne
    have hc := hmax _ hins
    rw [card_insert_of_notMem hjS] at hc
    omega
  calc
    _ ≤ _ := card_le_card hcov
    _ ≤ ∑ i ∈ S, (G.filter fun j => ¬ Disjoint (N i) (N j)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, D := sum_le_sum (fun i hi => hD i (hSG hi))
    _ = _ := by simp [Nat.mul_comm]

omit [DecidableEq J] in
theorem separated_neighbors {T : J → Finset I} {V : Finset J} {U G : Finset I} {L : ℕ}
    (hGU : G ⊆ U) (hV : ∀ j ∈ V, T j ⊆ U)
    (hL : ∀ i ∈ U, (neighbors T V i).card ≤ L) :
    ∃ S ⊆ G, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (neighbors T V i) (neighbors T V j)) ∧
      G.card ≤ L ^ 2 * S.card := by
  apply subfamily_separated G (neighbors T V) (L ^ 2) (fun i _ => neighbors_self _ _ _)
  intro i hi
  have hsub : (G.filter fun j => ¬ Disjoint (neighbors T V i) (neighbors T V j)) ⊆
      (neighbors T V i).biUnion (neighbors T V) := by
    intro j hj
    obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, neighbors_symm.mp (mem_inter.mp hx).2⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ neighbors T V i, (neighbors T V x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ neighbors T V i, L :=
      sum_le_sum (fun x hx => hL x (neighbors_sub (hGU hi) hV hx))
    _ ≤ L ^ 2 := by
      simp only [sum_const, nsmul_eq_mul, pow_two]
      exact Nat.mul_le_mul_right _ (hL _ (hGU hi))

def localScope (T : J → Finset I) (V : Finset J) (i : I) : Finset I :=
  (neighbors T V i).erase i

omit [DecidableEq J] in
theorem local_disguised (T : J → Finset I) (V : Finset J) (i : I) (X : Finset I) :
    disguised T V i (X ∩ localScope T V i) ↔ disguised T V i X := by
  unfold disguised
  apply forall₂_congr
  intro j hj
  have hsub : (T j).erase i ⊆ localScope T V i := by
    intro x hx
    obtain ⟨hne, ht⟩ := mem_erase.mp hx
    obtain ⟨hjV, hjI⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨hne, mem_neighbors.mpr (Or.inr ⟨j, hjV, hjI, ht⟩)⟩
  have he : (T j).erase i ∩ (X ∩ localScope T V i) = (T j).erase i ∩ X := by
    ext t
    simp only [mem_inter]
    grind
  rw [he]

def fixedResult (T : J → Finset I) (V : Finset J) (X : Finset I) (j : J) : Bool :=
  if j ∈ V then result T X j else true

theorem fixedResult_invisible {T : J → Finset I} {U S X Y W : Finset I} {V₀ V : Finset J}
    (hS : S ⊆ U) (hV : ∀ j ∈ V₀, j ∉ V → Disjoint (T j) U)
    (hW : W ⊆ S) (hhide : ∀ i ∈ W, disguised (residual T U) V i X) :
    fixedResult T V₀ (X ∪ (Y ∪ W)) = fixedResult T V₀ (X ∪ Y) := by
  funext j
  by_cases hj : j ∈ V₀
  · unfold fixedResult
    rw [if_pos hj, if_pos hj]
    have he : (T j ∩ (X ∪ (Y ∪ W))).Nonempty ↔ (T j ∩ (X ∪ Y)).Nonempty := by
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨hiT, hx⟩ := mem_inter.mp hi
        rcases mem_union.mp hx with hx | hy
        · exact ⟨i, mem_inter.mpr ⟨hiT, mem_union_left _ hx⟩⟩
        rcases mem_union.mp hy with hy | hw
        · exact ⟨i, mem_inter.mpr ⟨hiT, mem_union_right _ hy⟩⟩
        have hiU := hS (hW hw)
        have hjV : j ∈ V := by
          by_contra hjV
          exact Finset.disjoint_left.mp (hV j hj hjV) hiT hiU
        obtain ⟨k, hk⟩ := hhide i hw j (mem_filter.mpr ⟨hjV, mem_inter.mpr ⟨hiT, hiU⟩⟩)
        obtain ⟨hkT, hkX⟩ := mem_inter.mp hk
        exact ⟨k, mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hkT).2).1, mem_union_left _ hkX⟩⟩
      · rintro ⟨i, hi⟩
        use i
        obtain ⟨hiT, hx⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨hiT, by
          rcases mem_union.mp hx with hx | hy
          · exact mem_union_left _ hx
          · exact mem_union_right _ (mem_union_left _ hy)⟩
    unfold result
    by_cases h : (T j ∩ (X ∪ (Y ∪ W))).Nonempty
    · simp [h, he.mp h]
    · have h' : ¬ (T j ∩ (X ∪ Y)).Nonempty := fun hx => h (he.mpr hx)
      simp only [decide_eq_false_iff_not.mpr h, decide_eq_false_iff_not.mpr h']
  · simp [fixedResult, hj]

theorem average_complement_first (p : ℝ) {A B : Finset I} (hB : B ⊆ A) (f : Finset I → ℝ) :
    average p A f = average p (A \ B) (fun X => average p B (fun Y => f (X ∪ Y))) := by
  rw [← average_union p disjoint_sdiff_self_left, sdiff_union_of_subset hB]

theorem average_single_weight {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (A target : Finset I) :
    average p A (fun X => bit (X = target)) ≤ (max p (1 - p)) ^ A.card := by
  classical
  let r := max p (1 - p)
  have hr : 0 ≤ r := hp.trans (le_max_left _ _)
  by_cases h : target ⊆ A
  · have hw : average p A (fun X => bit (X = target)) = weight p A target := by
      unfold average
      rw [sum_eq_single target]
      · simp [bit]
      · intro X hX hne
        simp [bit, hne]
      · exact fun hn => (hn (mem_powerset.mpr h)).elim
    rw [hw, weight]
    calc
      _ ≤ r ^ target.card * r ^ (A \ target).card := mul_le_mul
        (pow_le_pow_left₀ hp (le_max_left _ _) _)
        (pow_le_pow_left₀ (sub_nonneg.mpr hP) (le_max_right _ _) _)
        (pow_nonneg (sub_nonneg.mpr hP) _) (pow_nonneg hr _)
      _ = _ := by rw [← pow_add, add_comm, card_sdiff_add_card_eq_card h]
  · have he : average p A (fun X => bit (X = target)) = average p A (fun _ => 0) := by
      apply average_congr
      intro X hX
      have hh : X ≠ target := fun he => h (he ▸ hX)
      simp [bit, hh]
    rw [he, average_const]
    exact pow_nonneg hr _

theorem average_visible_bound [Fintype I] {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1)
    {T : J → Finset I} {U S : Finset I} {V₀ V : Finset J}
    (hS : S ⊆ U) (hV : ∀ j ∈ V₀, j ∉ V → Disjoint (T j) U)
    (D : (J → Bool) → Finset I) {X : Finset I} (hx : X ⊆ univ \ S) :
    average p S (fun Y => bit (D (fixedResult T V₀ (X ∪ Y)) = X ∪ Y)) ≤
      (max p (1 - p)) ^ (S.filter (fun i => disguised (residual T U) V i X)).card := by
  classical
  let H := S.filter (fun i => disguised (residual T U) V i X)
  have hHS : H ⊆ S := filter_subset _ _
  rw [average_complement_first p hHS]
  calc
    _ ≤ average p (S \ H) (fun _ => (max p (1 - p)) ^ H.card) := by
      apply average_mono hp hP
      intro Y hy
      let target := D (fixedResult T V₀ (X ∪ Y))
      have hXY : Disjoint (X ∪ Y) H := by
        rw [disjoint_union_left]
        exact ⟨(disjoint_sdiff_self_left.mono_left hx).mono_right hHS,
          disjoint_sdiff_self_left.mono_left hy⟩
      refine le_trans (average_mono hp hP (g := fun W => bit (W = target ∩ H)) ?_)
        (average_single_weight hp hP H (target ∩ H))
      intro W hw
      apply bit_mono
      intro hsuccess
      have hob := fixedResult_invisible (Y := Y) hS hV (hw.trans hHS)
        (fun i hi => (mem_filter.mp (hw hi)).2)
      have he : target = (X ∪ Y) ∪ W := by
        rw [hob] at hsuccess
        rw [union_assoc]
        exact hsuccess
      rw [he, inter_union_right hXY, inter_eq_left.mpr hw]
    _ = _ := average_const _ _ _

theorem average_sub_one (p : ℝ) (A : Finset I) (c : ℝ) (f : Finset I → ℝ) :
    average p A (fun X => 1 - c * f X) = 1 - c * average p A f := by
  simp only [sub_eq_add_neg, ← neg_mul, average_add, average_const, average_const_mul]

theorem small_success_bound [Fintype I] {p c : ℝ}
    (hp : 0 ≤ p) (hP : p ≤ 1)
    {T : J → Finset I} {U S : Finset I} {V₀ V : Finset J}
    (hS : S ⊆ U) (hV : ∀ j ∈ V₀, j ∉ V → Disjoint (T j) U)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (neighbors (residual T U) V i) (neighbors (residual T U) V j))
    (hprob : ∀ i ∈ S,
      c ≤ average p univ (fun X => bit (disguised (residual T U) V i X)))
    (D : (J → Bool) → Finset I) :
    average p univ (fun X => bit (D (fixedResult T V₀ X) = X)) ≤
      (1 - (1 - max p (1 - p)) * c) ^ S.card := by
  classical
  let R := residual T U
  let r := max p (1 - p)
  let A : Finset I := univ \ S
  let W := localScope R V
  let f : I → Finset I → ℝ := fun i X => 1 - (1 - r) * bit (disguised R V i X)
  have hr0 : 0 ≤ r := hp.trans (le_max_left _ _)
  have hr1 : r ≤ 1 := max_le hP (by linarith)
  have hf0 : ∀ i X, 0 ≤ f i X := by
    intro i X
    by_cases h : disguised R V i X
    · simpa only [f, bit, if_pos h, mul_one, sub_sub_cancel] using hr0
    · simp only [f, bit, if_neg h, mul_zero, sub_zero, zero_le_one]
  have hblock (i : I) (hi : i ∈ S) : W i ⊆ A := by
    intro j hj
    obtain ⟨hne, hjN⟩ := mem_erase.mp hj
    refine mem_sdiff.mpr ⟨mem_univ _, fun hjS => ?_⟩
    exact Finset.disjoint_left.mp (hd i hi j hjS hne.symm) hjN (neighbors_self R V j)
  have hblocks (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) (hne : i ≠ j) :
      Disjoint (W i) (W j) := (hd i hi j hj hne).mono (erase_subset ..) (erase_subset ..)
  have hProd (X : Finset I) : r ^ (S.filter fun i => disguised R V i X).card =
      ∏ i ∈ S, f i (X ∩ W i) := by
    have hEq : ∀ i ∈ S, f i (X ∩ W i) = if disguised R V i X then r else 1 := by
      intro i _
      have he := local_disguised R V i X
      by_cases h : disguised R V i X
      · simp only [f, bit, if_pos h, W, if_pos (he.mpr h), mul_one, sub_sub_cancel]
      · simp only [f, bit, if_neg h, W, if_neg (fun hm => h (he.mp hm)), mul_zero, sub_zero]
    rw [prod_congr rfl hEq, ← prod_filter, prod_const]
  rw [average_complement_first p (subset_univ S)]
  calc
    _ ≤ average p A (fun X => r ^ (S.filter fun i => disguised R V i X).card) :=
      average_mono hp hP fun X hX => average_visible_bound hp hP hS hV D hX
    _ = ∏ i ∈ S, average p (W i) (f i) := by
      simp_rw [hProd]
      exact average_disjoint_product p A S W f hblock hblocks
    _ ≤ _ := by
      rw [← prod_const]
      apply Finset.prod_le_prod
      · exact fun i _ => average_nonneg hp hP (fun X _ => hf0 i X)
      · intro i hi
        have hW : W i ⊆ univ := subset_univ _
        have hE : average p (W i) (fun X => bit (disguised R V i X)) =
            average p univ (fun X => bit (disguised R V i X)) := by
          rw [← average_marginal p hW]
          apply average_congr
          intro X _
          have he := local_disguised R V i X
          by_cases h : disguised R V i X
          · simp only [bit, if_pos h, W, if_pos (he.mpr h)]
          · simp only [bit, if_neg h, W, if_neg (fun hm => h (he.mp hm))]
        change average p (W i) (fun X => 1 - (1 - r) * bit (disguised R V i X)) ≤ _
        rw [average_sub_one, hE]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hprob i hi) (sub_nonneg.mpr hr1)) _

def disguiseCost (p : ℝ) (T : J → Finset I) (V : Finset J) (i : I) : ℝ :=
  ∑ j ∈ incident T V i, (1 - p) ^ ((T j).card - 1)

theorem size_times_geometric {p : ℝ} (hp : 0 < p) (hP : p < 1) (s : ℕ) :
    (s : ℝ) * (1 - p) ^ (s - 1) ≤ 1 / p := by
  let q := 1 - p
  have hq : 0 ≤ q := sub_nonneg.mpr hP.le
  have hq' : q < 1 := by dsimp [q]; linarith
  calc
    _ = ∑ _ ∈ range s, q ^ (s - 1) := by simp [nsmul_eq_mul, q]
    _ ≤ ∑ i ∈ range s, q ^ i := by
      apply sum_le_sum
      intro i hi
      exact pow_le_pow_of_le_one hq hq'.le (Nat.le_sub_one_of_lt (mem_range.mp hi))
    _ ≤ ∑' i : ℕ, q ^ i :=
      (summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun i _ => pow_nonneg hq i)
    _ = _ := by rw [tsum_geometric_of_lt_one hq hq']; simp [q, one_div]

omit [DecidableEq J] in
theorem sum_disguiseCost {p : ℝ} (hp : 0 < p) (hP : p < 1) (T : J → Finset I)
    (U : Finset I) (V : Finset J) (hT : ∀ j ∈ V, T j ⊆ U) :
    ∑ i ∈ U, disguiseCost p T V i ≤ (V.card : ℝ) / p := by
  unfold disguiseCost
  rw [weighted_incidence]
  calc
    _ ≤ ∑ _ ∈ V, 1 / p := by
      apply sum_le_sum
      intro j hj
      have h : residual T U j = T j := inter_eq_left.mpr (hT j hj)
      rw [h]
      exact size_times_geometric hp hP _
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

omit [DecidableEq J] in
theorem low_cost_count {p C : ℝ} (hp : 0 < p) (hP : p < 1) (hC : 0 < C)
    (T : J → Finset I) (U : Finset I) (V : Finset J) (hT : ∀ j ∈ V, T j ⊆ U) :
    (U.card : ℝ) ≤ ((U.filter fun i => disguiseCost p T V i ≤ C).card : ℝ) +
      (V.card : ℝ) / (p * C) := by
  let bad := U.filter fun i => ¬ disguiseCost p T V i ≤ C
  have hbad : (bad.card : ℝ) * C ≤ (V.card : ℝ) / p := by
    calc
      _ = ∑ _ ∈ bad, C := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, disguiseCost p T V i :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ ≤ ∑ i ∈ U, disguiseCost p T V i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
          sum_nonneg fun j _ => pow_nonneg (sub_nonneg.mpr hP.le) _
      _ ≤ _ := sum_disguiseCost hp hP T U V hT
  have hh : (bad.card : ℝ) ≤ (V.card : ℝ) / (p * C) := by
    rw [← div_div]
    exact (le_div_iff₀ hC).mpr hbad
  have hEq := card_filter_add_card_filter_not (s := U) (fun i => disguiseCost p T V i ≤ C)
  have hEq' : ((U.filter fun i => disguiseCost p T V i ≤ C).card : ℝ) + bad.card = U.card := by
    exact_mod_cast hEq
  linarith

theorem exp_lower_factor {p : ℝ} (hp : 0 < p) (hP : p < 1) {s : ℕ} (hs : 1 ≤ s) :
    Real.exp (-((1 - p) ^ s) / p) ≤ 1 - (1 - p) ^ s := by
  let z := (1 - p) ^ s
  let r := 1 - z
  have hz : 0 ≤ z := pow_nonneg (sub_nonneg.mpr hP.le) _
  have hzp : z ≤ 1 - p := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (sub_nonneg.mpr hP.le) (by linarith : 1 - p ≤ 1) hs
  have hpr : p ≤ r := by dsimp [r] at *; linarith
  have hr : 0 < r := hp.trans_le hpr
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at hlog
  have he : r⁻¹ - 1 = z / r := by
    field_simp
    dsimp [r]
    ring
  rw [he] at hlog
  have hfrac := div_le_div_of_nonneg_left hz hp hpr
  calc
    _ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by
      change -z / p ≤ Real.log r
      rw [neg_div]
      linarith)
    _ = _ := Real.exp_log hr

theorem mask_prob_ge [Fintype I] {p C : ℝ} (hp : 0 < p) (hP : p < 1)
    (T : J → Finset I) (V : Finset J) (i : I)
    (hT : ∀ j ∈ V, (T j).card ≠ 1) (hc : disguiseCost p T V i ≤ C) :
    Real.exp (-C / p) ≤ average p univ (fun X => bit (disguised T V i X)) := by
  let L := incident T V i
  have hcard (j : J) (hj : j ∈ L) : 1 ≤ ((T j).erase i).card := by
    obtain ⟨hjV, hi⟩ := mem_filter.mp hj
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i, hi⟩
    have := hT j hjV
    omega
  have hsum : ∑ j ∈ L, -((1 - p) ^ ((T j).erase i).card) / p = -disguiseCost p T V i / p := by
    unfold disguiseCost
    simp only [← sum_div, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [card_erase_of_mem (mem_filter.mp hj).2]
  calc
    _ ≤ Real.exp (-disguiseCost p T V i / p) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hc) hp.le)
    _ = ∏ j ∈ L, Real.exp (-((1 - p) ^ ((T j).erase i).card) / p) := by rw [← Real.exp_sum, hsum]
    _ ≤ ∏ j ∈ L, (1 - (1 - p) ^ ((T j).erase i).card) :=
      Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le)
        (fun j hj => exp_lower_factor hp hP (hcard j hj))
    _ ≤ _ :=
      average_all_hit hp.le hP.le univ L (fun j => (T j).erase i) (fun _ _ => subset_univ _)

omit [DecidableEq J] in
theorem average_large_miss [Fintype I] {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1)
    (T : J → Finset I) (B : Finset J) (K : ℕ) (hB : ∀ j ∈ B, K ≤ (T j).card) :
    average p univ (fun X => bit (∃ j ∈ B, Disjoint (T j) X)) ≤ (B.card : ℝ) * (1 - p) ^ K := by
  classical
  calc
    _ ≤ average p univ (fun X => ∑ j ∈ B, bit (Disjoint (T j) X)) := by
      apply average_mono hp hP
      intro X _
      by_cases hX : ∃ j ∈ B, Disjoint (T j) X
      · obtain ⟨j, hj, hd⟩ := hX
        have h := single_le_sum (fun j' _ => bit_nonneg (Disjoint (T j') X)) hj
        simpa [bit, hd, show ∃ j ∈ B, Disjoint (T j) X from ⟨j, hj, hd⟩] using h
      · rw [show bit (∃ j ∈ B, Disjoint (T j) X) = 0 by simp [bit, hX]]
        exact sum_nonneg fun _ _ => bit_nonneg _
    _ = ∑ j ∈ B, (1 - p) ^ (T j).card := by
      rw [average_sum]
      exact sum_congr rfl fun j _ => average_no_hit p (subset_univ _)
    _ ≤ ∑ _ ∈ B, (1 - p) ^ K := sum_le_sum fun j hj =>
      pow_le_pow_of_le_one (sub_nonneg.mpr hP) (by linarith) (hB j hj)
    _ = _ := by simp [nsmul_eq_mul]

def exactSuccess [Fintype I] (p : ℝ) (T : J → Finset I) (D : (J → Bool) → Finset I) : ℝ :=
  average p univ (fun X => bit (D (result T X) = X))

theorem exact_le_fixed [Fintype I] [Fintype J] {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1)
    (T : J → Finset I) (D : (J → Bool) → Finset I) (V : Finset J)
    (K : ℕ) (hV : ∀ j ∉ V, K ≤ (T j).card) :
    exactSuccess p T D ≤ average p univ (fun X => bit (D (fixedResult T V X) = X)) +
      (Fintype.card J : ℝ) * (1 - p) ^ K := by
  classical
  let B : Finset J := univ \ V
  have hh : average p univ (fun X => bit (∃ j ∈ B, Disjoint (T j) X)) ≤
      (Fintype.card J : ℝ) * (1 - p) ^ K :=
    (average_large_miss hp hP T B K fun j hj => hV j (mem_sdiff.mp hj).2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ B) (pow_nonneg (sub_nonneg.mpr hP) _))
  unfold exactSuccess
  refine (average_mono hp hP (g := fun X =>
    bit (D (fixedResult T V X) = X) + bit (∃ j ∈ B, Disjoint (T j) X)) ?_).trans ?_
  · intro X _
    by_cases hbad : ∃ j ∈ B, Disjoint (T j) X
    · have h₀ := bit_nonneg (D (fixedResult T V X) = X)
      rw [show bit (∃ j ∈ B, Disjoint (T j) X) = 1 by simp [bit, hbad]]
      have h₁ : bit (D (result T X) = X) ≤ 1 := by
        unfold bit
        split_ifs <;> norm_num
      linarith
    · have heq : result T X = fixedResult T V X := by
        funext j
        by_cases hj : j ∈ V
        · simp [fixedResult, hj]
        · have hT : ¬ Disjoint (T j) X := fun h => hbad ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩, h⟩
          simp [fixedResult, result, hj, not_disjoint_iff_nonempty_inter.mp hT]
      rw [heq, show bit (∃ j ∈ B, Disjoint (T j) X) = 0 by simp [bit, hbad], add_zero]
  · rw [average_add]
    exact add_le_add le_rfl hh

def successBase (p δ : ℝ) : ℝ :=
  1 - (1 - max p (1 - p)) * Real.exp (-(4 / (δ * p)) / p)

theorem successBase_lt_one {p δ : ℝ} (hp : 0 < p) (hP : p < 1) (hδ : 0 < δ) :
    0 ≤ successBase p δ ∧ successBase p δ < 1 := by
  unfold successBase
  have hr : 0 ≤ max p (1 - p) := hp.le.trans (le_max_left ..)
  have hr1 : max p (1 - p) < 1 := max_lt hP (by linarith)
  have hE : Real.exp (-(4 / (δ * p)) / p) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hp.le
  have hprod : (1 - max p (1 - p)) * Real.exp (-(4 / (δ * p)) / p) ≤ 1 := by
    calc _ ≤ (1 - max p (1 - p)) * 1 :=
          mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hr1.le)
         _ ≤ 1 := by rw [mul_one]; linarith
  constructor
  · exact sub_nonneg.mpr hprod
  · exact sub_lt_self _ (mul_pos (sub_pos.mpr hr1) (Real.exp_pos _))

theorem power_size_bound {p δ : ℝ} (hp : 0 < p) (hP : p < 1) (hδ : 0 < δ)
    {K m M : ℕ} (hk : 0 < K) (hK : 4 ≤ δ * (K : ℝ))
    (hM : 8 * (M : ℝ) ≤ δ * (K : ℝ) ^ 2)
    (hm : (m : ℝ) ≤ (1 - δ) * (K : ℝ) ^ 8)
    (T : Fin m → Finset (Fin (K ^ 8)))
    (D : (Fin m → Bool) → Finset (Fin (K ^ 8))) :
    exactSuccess p T D ≤ successBase p δ ^ M + (K : ℝ) ^ 8 * (1 - p) ^ K := by
  classical
  let V₀ := (univ : Finset (Fin m)).filter fun j => (T j).card ≤ K
  let D₀ := K ^ 2
  let B := (univ : Finset (Fin (K ^ 8))).filter fun i => D₀ < (incident T V₀ i).card
  let U₀ := (univ : Finset (Fin (K ^ 8))) \ B
  have hkR : 0 < (K : ℝ) := by exact_mod_cast hk
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  have hV₀ (j : Fin m) (hj : j ∈ V₀) : (T j).card ≤ K := (mem_filter.mp hj).2
  have hV₀m : (V₀.card : ℝ) ≤ m := by
    exact_mod_cast (show V₀.card ≤ m by simpa only [Fintype.card_fin] using card_le_univ V₀)
  have hmn : (m : ℝ) ≤ (K : ℝ) ^ 8 := by
    have hz := mul_nonneg hδ.le (pow_nonneg hkR.le 8)
    linarith
  have hB₀ : (B.card : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 8 * K := by
    calc
      _ = (B.card : ℝ) * (D₀ : ℝ) := by simp [D₀]
      _ ≤ (V₀.card : ℝ) * K := high_count T V₀ K D₀ hV₀
      _ ≤ _ := mul_le_mul_of_nonneg_right (hV₀m.trans hmn) hkR.le
  have hB₁ : (B.card : ℝ) * K ≤ (K : ℝ) ^ 8 :=
    (mul_le_mul_iff_of_pos_right hkR).mp (by simpa only [pow_two, mul_assoc] using hB₀)
  have hB₂ : (B.card : ℝ) ≤ δ * (K : ℝ) ^ 8 / 4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    calc
      _ ≤ (B.card : ℝ) * (δ * K) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = δ * ((B.card : ℝ) * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB₁ hδ.le
  obtain ⟨U, V, hUU₀, hVV₀, hbal, hsing, hremoved⟩ := peel_singletons T U₀ V₀
  have hCardU₀ : (U₀.card : ℝ) + B.card = (K : ℝ) ^ 8 := by
    have hh := card_sdiff_add_card_eq_card (subset_univ B)
    norm_cast
    simpa [U₀] using hh
  have hBalR : (U.card : ℝ) + V₀.card = (U₀.card : ℝ) + V.card := by exact_mod_cast hbal
  have hU : 3 * δ * (K : ℝ) ^ 8 / 4 ≤ (U.card : ℝ) := by
    nlinarith [hm, hV₀m, hB₂, (show 0 ≤ (V.card : ℝ) by positivity)]
  let T' := residual T U
  have hT' (j : Fin m) (_ : j ∈ V) : T' j ⊆ U := inter_subset_right
  have hSize (j : Fin m) (hj : j ∈ V) : (T' j).card ≤ K :=
    (card_le_card (inter_subset_left : T' j ⊆ T j)).trans (hV₀ j (hVV₀ hj))
  have hDegree (i : Fin (K ^ 8)) (hi : i ∈ U) : (incident T' V i).card ≤ D₀ := by
    have hinc : incident T' V i ⊆ incident T V₀ i := by
      intro j hj
      obtain ⟨hjV, hiT⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hVV₀ hjV, (mem_inter.mp hiT).1⟩
    have hi' : i ∉ B := (mem_sdiff.mp (hUU₀ hi)).2
    exact (card_le_card hinc).trans (le_of_not_gt fun hh => hi' (mem_filter.mpr ⟨mem_univ _, hh⟩))
  let C := 4 / (δ * p)
  have hC : 0 < C := by dsimp [C]; positivity
  let G := U.filter fun i => disguiseCost p T' V i ≤ C
  have hG₀ : (U.card : ℝ) ≤ G.card + (V.card : ℝ) / (p * C) :=
    low_cost_count hp hP hC T' U V hT'
  have hsmallTerm : (V.card : ℝ) / (p * C) ≤ δ * (K : ℝ) ^ 8 / 4 := by
    have hpc : p * C = 4 / δ := by
      dsimp [C]
      field_simp
    rw [hpc]
    have hv : (V.card : ℝ) ≤ (K : ℝ) ^ 8 :=
      (Nat.cast_le.mpr (card_le_card hVV₀)).trans (hV₀m.trans hmn)
    calc
      _ ≤ (K : ℝ) ^ 8 / (4 / δ) :=
        div_le_div_of_nonneg_right hv (by positivity)
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have hG : δ * (K : ℝ) ^ 8 / 2 ≤ (G.card : ℝ) := by linarith
  let L := D₀ * K + 1
  obtain ⟨S, hSG, hSep, hSCount⟩ := separated_neighbors
    (G := G) (L := L) (filter_subset _ _) hT' (fun i hi => neighbors_card hSize (hDegree i hi))
  have hLR : (L : ℝ) ≤ 2 * (K : ℝ) ^ 3 := by
    dsimp [L, D₀]
    push_cast
    have hh : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hk1
    rw [show (K : ℝ) ^ 2 * K = (K : ℝ) ^ 3 by ring]
    linarith
  have hLpow : (L : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 6 := by
    exact (pow_le_pow_left₀ (by positivity) hLR 2).trans_eq (by ring)
  have hSCountR : (G.card : ℝ) ≤ (L : ℝ) ^ 2 * S.card := by exact_mod_cast hSCount
  have hSCard : M ≤ S.card := by
    have hh : (δ * (K : ℝ) ^ 2 / 2) * (K : ℝ) ^ 6 ≤
        (4 * (S.card : ℝ)) * (K : ℝ) ^ 6 := by
      calc
        _ = δ * (K : ℝ) ^ 8 / 2 := by ring
        _ ≤ _ := hG
        _ ≤ _ := hSCountR
        _ ≤ (4 * (K : ℝ) ^ 6) * S.card := mul_le_mul_of_nonneg_right hLpow (by positivity)
        _ = _ := by ring
    have hh' := (mul_le_mul_iff_of_pos_right (pow_pos hkR 6)).mp hh
    exact_mod_cast (show (M : ℝ) ≤ (S.card : ℝ) by linarith)
  have hS : S ⊆ U := hSG.trans (filter_subset _ _)
  have hProb : ∀ i ∈ S, Real.exp (-C / p) ≤
      average p univ (fun X => bit (disguised T' V i X)) := by
    intro i hi
    exact mask_prob_ge hp hP T' V i hsing (mem_filter.mp (hSG hi)).2
  have hb := successBase_lt_one hp hP hδ
  have hh : average p univ (fun X => bit (D (fixedResult T V₀ X) = X)) ≤
      successBase p δ ^ M := by
    apply (small_success_bound hp.le hP.le hS hremoved hSep hProb D).trans
    exact pow_le_pow_of_le_one hb.1 hb.2.le hSCard
  have hlarge (j : Fin m) (hj : j ∉ V₀) : K ≤ (T j).card :=
    (lt_of_not_ge (fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩))).le
  refine (exact_le_fixed hp.le hP.le T D V₀ K hlarge).trans (add_le_add hh ?_)
  simp only [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right hmn (pow_nonneg (sub_nonneg.mpr hP.le) _)

theorem noisy_bound {p q δ : ℝ} (hp : 0 < p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hδ : 0 < δ) {K m M : ℕ} (hk : 0 < K) (hK : 4 ≤ δ * (K : ℝ))
    (hM : 8 * (M : ℝ) ≤ δ * (K : ℝ) ^ 2)
    (hm : (m : ℝ) ≤ (1 - δ) * (K : ℝ) ^ 8)
    (T : Fin m → Finset (Fin (K ^ 8))) (D : (Fin m → Bool) → Finset (Fin (K ^ 8))) :
    success p q T D ≤ successBase p δ ^ M + (K : ℝ) ^ 8 * (1 - p) ^ K := by
  unfold success
  rw [← average_const q (univ : Finset (Fin m)) (successBase p δ ^ M + (K : ℝ) ^ 8 * (1 - p) ^ K)]
  apply average_mono hq hQ
  intro W _
  let D' : (Fin m → Bool) → Finset (Fin (K ^ 8)) :=
    fun ys => D (fun j => Bool.xor (ys j) (decide (j ∈ W)))
  have he :
      (average p univ (fun X =>
        if D (fun j => Bool.xor (result T X j) (decide (j ∈ W))) = X then 1 else 0)) =
        exactSuccess p T D' := by
    apply average_congr
    intro X _
    by_cases h : D' (result T X) = X <;> simp [bit, D', h]
  rw [he]
  exact power_size_bound hp hP hδ hk hK hM hm T D'

end
end OMA.P_mo_451132

open OMA.S_mo_451132 OMA.P_mo_451132 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451132.main) := by
  rintro ⟨p, q, ε, α, m, T, D, hp, hP, hq, hQ, _, hε, _, hα, _, hlim, hrec⟩
  let δ := (1 - α) / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have ha : α < 1 - δ := by dsimp [δ]; linarith
  have hm : ∀ᶠ n in atTop, (m n : ℝ) / n < 1 - δ :=
    hlim.eventually (Iio_mem_nhds ha)
  have hPow : Tendsto (fun K : ℕ => K ^ 8) atTop atTop := tendsto_pow_atTop (by decide)
  have htε : 0 < (1 - ε) / 2 := by linarith
  have hb := successBase_lt_one hp hP hd
  have hsmall : ∀ᶠ M : ℕ in atTop, successBase p δ ^ M < (1 - ε) / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 hb.2).eventually (Iio_mem_nhds htε)
  obtain ⟨M, hM⟩ := hsmall.exists
  have hKlarge : ∀ᶠ K : ℕ in atTop, max 1 ((4 + 8 * (M : ℝ)) / δ) ≤ (K : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have hError : ∀ᶠ K : ℕ in atTop, (K : ℝ) ^ 8 * (1 - p) ^ K < (1 - ε) / 2 :=
    (tendsto_pow_const_mul_const_pow_of_lt_one 8 (sub_nonneg.mpr hP.le)
      (show 1 - p < 1 by linarith)).eventually (Iio_mem_nhds htε)
  have hNo : ∀ᶠ K : ℕ in atTop, False := by
    filter_upwards [hPow.eventually hm, hPow.eventually hrec, hKlarge, hError] with K hkml hkrec hkbig hkerr
    have hk1 : 1 ≤ (K : ℝ) := (le_max_left ..).trans hkbig
    have hk : 0 < K := by exact_mod_cast (show 0 < (K : ℝ) by linarith)
    have hprod : 4 + 8 * (M : ℝ) ≤ δ * (K : ℝ) := by
      have hh := (div_le_iff₀ hd).mp ((le_max_right ..).trans hkbig)
      simpa only [mul_comm (K : ℝ) δ] using hh
    have hkδ : 4 ≤ δ * (K : ℝ) := by linarith
    have hkM : 8 * (M : ℝ) ≤ δ * (K : ℝ) ^ 2 := by
      have hh : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hh hd.le]
    have hmk : (m (K ^ 8) : ℝ) ≤ (1 - δ) * (K : ℝ) ^ 8 := by
      have hpos : (0 : ℝ) < ((K ^ 8 : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hk
      have hh := (div_lt_iff₀ hpos).mp hkml
      exact (by simpa only [Nat.cast_pow] using hh.le)
    have hbd := noisy_bound hp hP hq hQ.le hd hk hkδ hkM hmk (T (K ^ 8)) (D (K ^ 8))
    linarith
  exact hNo.exists.choose_spec
