import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1`

Any linear space on `Fin 13` with `55 <= |L|`, `7 <= |L3| <= 11`, `max|b| <= 5`,
non-5-colorable `L3`, full 13-point support, and a proper 6-coloring of `L3`
admits a proper 13-coloring.

Outline:
1. Pair-budget cost bound, minimum per-color cost `minCost`, and `sumSq`-maximizing
   sorted proper 6-coloring `3 = s_0 <= s_1 <= ... <= s_5 <= 13`.
2. Two-tier Tutte matching lemma via alternating-component swapping (`card_altComp_endpoints_le_two`).
3. Uniform and non-uniform Tutte-Berge degree helpers using `OptMCVC.tutte_involution_cover`.
4. Arithmetic and structural helpers for the two tight profiles `(3,4,6,6,6,6)` and `(3,6,6,6,6,6)`.
5. Unified-slack 6-step matching sequence `c = 5, 4, 3, 2, 1, 0` leaving max residual degree
   at most `7` with at most `2` vertices of degree `7`.
6. Final assembly via `E19H4Core.color_of_match_absorb_fournier`.
-/

namespace E19N13H4H2H1

open Finset
open scoped Classical

/- ## Section 1: Pair-budget cost bound and `sumSq`-maximal sorted 6-coloring -/

lemma cost_bound
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card * (a.card - 1) - 2) ≤ 46 := by
  set L3 := L.filter (fun b => 3 ≤ b.card)
  set L2 := L.filter (fun b => b.card = 2)
  have hdeg_sum : ∑ v : Fin 13,
      ((L2.filter fun e => v ∈ e).card +
       ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1)) = 156 := by
    have hpt : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card +
        ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) = 12 := fun v =>
      E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
    simp [hpt]
  rw [Finset.sum_add_distrib] at hdeg_sum
  have hsum2 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card = 2 * L2.card := by
    have h1 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card =
        ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 :=
      Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ L2, (∑ v : Fin 13, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hfe : (Finset.univ.filter fun v : Fin 13 => v ∈ e) = e := by ext v; simp
      rw [hfe]; exact (Finset.mem_filter.mp he).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum3 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h1 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
        ∑ v : Fin 13, ∑ a ∈ L3, if v ∈ a then a.card - 1 else 0 :=
      Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfa : (Finset.univ.filter fun v : Fin 13 => v ∈ a) = a := by ext v; simp
    rw [hfa]
  rw [hsum2, hsum3] at hdeg_sum
  have hpart : L2.card + L3.card = L.card := by
    have hdisj : Disjoint L2 L3 := by
      rw [Finset.disjoint_left]; intro a h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : L2 ∪ L3 = L := by
      ext a; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; have := hsize a ha
        by_cases hc : a.card = 2
        · exact Or.inl ⟨ha, hc⟩
        · exact Or.inr ⟨ha, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hsum_add : ∑ a ∈ L3, (a.card * (a.card - 1) - 2) + 2 * L3.card =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h2 : 2 * L3.card = ∑ _a ∈ L3, 2 := by simp [mul_comm]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have hge : 2 ≤ a.card * (a.card - 1) := by
      have h1 : 2 ≤ a.card - 1 := by omega
      nlinarith
    omega
  omega

/-- Minimum half-cost `sum (|b|(|b|-1)/2 - 1)` of a color class of total size `s` with blocks in `{3,4,5}`. -/
def minCost : ℕ → ℕ
  | 3 => 2 | 4 => 5 | 5 => 9 | 6 => 4 | 7 => 7 | 8 => 10
  | 9 => 6 | 10 => 9 | 11 => 12 | 12 => 8 | 13 => 11 | _ => 0

lemma minCost_le_of_blocks
    (cls : Finset (Finset (Fin 13)))
    (hsz : ∀ b ∈ cls, 3 ≤ b.card ∧ b.card ≤ 5)
    (hdisj : ∀ b1 ∈ cls, ∀ b2 ∈ cls, b1 ≠ b2 → Disjoint b1 b2)
    (hne : cls.Nonempty) :
    2 * minCost (cls.biUnion id).card ≤ ∑ b ∈ cls, (b.card * (b.card - 1) - 2) := by
  have hpw : (cls : Set (Finset (Fin 13))).PairwiseDisjoint id := fun a ha b hb hab => hdisj a ha b hb hab
  have hcard_eq : (cls.biUnion id).card = ∑ b ∈ cls, b.card := by
    rw [Finset.card_biUnion hpw]; rfl
  let a := (cls.filter fun b => b.card = 3).card
  let b4 := (cls.filter fun b => b.card = 4).card
  let c5 := (cls.filter fun b => b.card = 5).card
  have hpart : ∀ s : Finset (Finset (Fin 13)), (∀ x ∈ s, 3 ≤ x.card ∧ x.card ≤ 5) →
      (∑ x ∈ s, x.card = 3 * (s.filter fun x => x.card = 3).card +
        4 * (s.filter fun x => x.card = 4).card + 5 * (s.filter fun x => x.card = 5).card) ∧
      (∑ x ∈ s, (x.card * (x.card - 1) - 2) = 4 * (s.filter fun x => x.card = 3).card +
        10 * (s.filter fun x => x.card = 4).card + 18 * (s.filter fun x => x.card = 5).card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert x s hx ih =>
      intro hs
      have hx35 := hs x (Finset.mem_insert_self x s)
      obtain ⟨ih1, ih2⟩ := ih fun y hy => hs y (Finset.mem_insert_of_mem hy)
      rw [Finset.sum_insert hx, Finset.sum_insert hx,
        Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      have hx_cases : x.card = 3 ∨ x.card = 4 ∨ x.card = 5 := by omega
      rcases hx_cases with h3 | h4 | h5
      · rw [if_pos h3, if_neg (by omega), if_neg (by omega),
            Finset.card_insert_of_notMem (by simp [hx]), h3]; omega
      · rw [if_neg (by omega), if_pos h4, if_neg (by omega),
            Finset.card_insert_of_notMem (by simp [hx]), h4]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos h5,
            Finset.card_insert_of_notMem (by simp [hx]), h5]; omega
  obtain ⟨hsum_sz, hsum_cost⟩ := hpart cls hsz
  have hs_ge3 : 3 ≤ (cls.biUnion id).card := by
    obtain ⟨x, hx⟩ := hne
    exact (hsz x hx).1.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr ⟨x, hx, hv⟩)
  have hs_le13 : (cls.biUnion id).card ≤ 13 := (Finset.card_le_univ _).trans (by simp)
  set s := (cls.biUnion id).card
  rw [← hcard_eq] at hsum_sz
  rw [hsum_cost]
  have hs_cases : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
  rcases hs_cases with h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] at hsum_sz ⊢ <;> simp only [minCost] <;> omega

/-- Proper coloring predicate for `L3 → Fin 6`. -/
private def IsProper6 (L3 : Finset (Finset (Fin 13))) (c : L3 → Fin 6) : Prop :=
  ∀ X Y : L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y

/-- Support of color `i` under `c : L3 → Fin 6`. -/
private def colorSupp (L3 : Finset (Finset (Fin 13))) (c : L3 → Fin 6) (i : Fin 6) : Finset (Fin 13) :=
  (L3.attach.filter fun X => c X = i).biUnion fun X => X.1

/-- Sum of squared color-support sizes. -/
private def sumSq6 (L3 : Finset (Finset (Fin 13))) (c : L3 → Fin 6) : ℕ :=
  ∑ i : Fin 6, (colorSupp L3 c i).card * (colorSupp L3 c i).card

lemma exists_sorted_sumSq_max_6col
    {L3 : Finset (Finset (Fin 13))}
    (hsz : ∀ b ∈ L3, 3 ≤ b.card ∧ b.card ≤ 5)
    (hcost : ∑ b ∈ L3, (b.card * (b.card - 1) - 2) ≤ 46)
    (hno5 : ¬ ∃ c5 : L3 → Fin 5, ∀ X Y : L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c5 X ≠ c5 Y)
    (h6 : ∃ c6 : L3 → Fin 6, IsProper6 L3 c6) :
    ∃ c3 : L3 → Fin 6,
      IsProper6 L3 c3 ∧
      (∀ i : Fin 6, 3 ≤ (colorSupp L3 c3 i).card) ∧
      (colorSupp L3 c3 ⟨0, by decide⟩).card = 3 ∧
      (∀ i j : Fin 6, i ≤ j → (colorSupp L3 c3 i).card ≤ (colorSupp L3 c3 j).card) ∧
      (∑ i : Fin 6, minCost (colorSupp L3 c3 i).card ≤ 23) ∧
      (∀ X : L3, ∀ j : Fin 6, j ≠ c3 X →
        (colorSupp L3 c3 (c3 X)).card ≤ (colorSupp L3 c3 j).card + 2 →
        (X.1 ∩ colorSupp L3 c3 j).Nonempty) := by
  -- Step 1: maximize sumSq6 over proper 6-colorings!
  have hbd : ∀ c : L3 → Fin 6, IsProper6 L3 c → sumSq6 L3 c ≤ 6 * 169 := fun c _ => by
    calc sumSq6 L3 c ≤ ∑ _i : Fin 6, 169 := Finset.sum_le_sum fun i _ => by
          have : (colorSupp L3 c i).card ≤ 13 := (Finset.card_le_univ _).trans (by simp)
          nlinarith
      _ = 6 * 169 := by simp
  let Svals : Finset ℕ := (Finset.range (6 * 169 + 1)).filter fun m => ∃ c : L3 → Fin 6, IsProper6 L3 c ∧ sumSq6 L3 c = m
  have hSvals_ne : Svals.Nonempty := by
    obtain ⟨c, hc⟩ := h6
    exact ⟨sumSq6 L3 c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd c hc)), c, hc, rfl⟩⟩
  let m0 := Svals.max' hSvals_ne
  have hm0_mem : m0 ∈ Svals := Finset.max'_mem Svals hSvals_ne
  obtain ⟨c0, hc0_prop, hc0_eq⟩ := (Finset.mem_filter.mp hm0_mem).2
  have hc0_max : ∀ c : L3 → Fin 6, IsProper6 L3 c → sumSq6 L3 c ≤ sumSq6 L3 c0 := fun c hc => by
    rw [hc0_eq]
    exact Finset.le_max' Svals (sumSq6 L3 c) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbd c hc)), c, hc, rfl⟩)
  -- Step 2: sort the 6 colors by nondecreasing |colorSupp L3 c0 i|!
  have hex_perm : ∃ π : Equiv.Perm (Fin 6),
      ∀ i j : Fin 6, i ≤ j → (colorSupp L3 c0 (π i)).card ≤ (colorSupp L3 c0 (π j)).card := by
    let f : Fin 6 → ℕ := fun i => (colorSupp L3 c0 i).card
    have hsort : ∃ σ : Equiv.Perm (Fin 6), Monotone (f ∘ σ) :=
      ⟨Tuple.sort f, Tuple.monotone_sort f⟩
    obtain ⟨σ, hσ⟩ := hsort
    exact ⟨σ, fun i j hij => hσ hij⟩
  obtain ⟨π, hπ_mono⟩ := hex_perm
  let c3 : L3 → Fin 6 := fun X => π.symm (c0 X)
  have hc3_prop : IsProper6 L3 c3 := fun X Y hne hmeet heq =>
    hc0_prop X Y hne hmeet (π.symm.injective heq)
  have hS_eq : ∀ i : Fin 6, colorSupp L3 c3 i = colorSupp L3 c0 (π i) := by
    intro i; ext v; simp only [colorSupp, c3, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨X, hX, hv⟩; exact ⟨X, by rw [← hX, Equiv.apply_symm_apply], hv⟩
    · rintro ⟨X, hX, hv⟩; exact ⟨X, by rw [hX, Equiv.symm_apply_apply], hv⟩
  have hc3_max : ∀ c' : L3 → Fin 6, IsProper6 L3 c' → sumSq6 L3 c' ≤ sumSq6 L3 c3 := by
    intro c' hc'
    have hsum_eq : sumSq6 L3 c3 = sumSq6 L3 c0 := by
      simp only [sumSq6, hS_eq]
      exact Equiv.sum_comp π (fun i => (colorSupp L3 c0 i).card * (colorSupp L3 c0 i).card)
    rw [hsum_eq]; exact hc0_max c' hc'
  -- Every color class is nonempty (otherwise 5-colorable)!
  have hcls_ne : ∀ i : Fin 6, (L3.attach.filter fun X => c3 X = i).Nonempty := by
    intro i; by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hno_i : ∀ X : L3, c3 X ≠ i := fun X hX => by
      have : X ∈ L3.attach.filter fun Y => c3 Y = i := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hX⟩
      rw [hemp] at this; exact Finset.notMem_empty _ this
    let e5 : ({j : Fin 6 | j ≠ i} : Finset (Fin 6)) ≃ Fin 5 :=
      Fintype.equivFinOfCardEq (by
        have hfeq : (Finset.univ.filter fun j : Fin 6 => j ≠ i) = Finset.univ.erase i := by
          ext j; simp [Finset.mem_erase]
        rw [Fintype.card_coe, hfeq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    refine hno5 ⟨fun X => e5 ⟨c3 X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_i X⟩⟩, ?_⟩
    intro X Y hne hmeet heq
    exact hc3_prop X Y hne hmeet (congrArg Subtype.val (e5.injective heq))
  have hs_ge3 : ∀ i : Fin 6, 3 ≤ (colorSupp L3 c3 i).card := by
    intro i; obtain ⟨X, hX⟩ := hcls_ne i
    exact (hsz X.1 X.2).1.trans (Finset.card_le_card fun v hv => Finset.mem_biUnion.mpr ⟨X, hX, hv⟩)
  -- minCost sum <= 23!
  have hminCost_sum : ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card ≤ 23 := by
    let cls : Fin 6 → Finset (Finset (Fin 13)) := fun i => (L3.attach.filter fun X => c3 X = i).image Subtype.val
    have hcls_bi : ∀ i, (cls i).biUnion id = colorSupp L3 c3 i := by
      intro i; ext v; simp only [cls, colorSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, id]
      constructor
      · rintro ⟨_, ⟨X, hX, rfl⟩, hv⟩; exact ⟨X, hX, hv⟩
      · rintro ⟨X, hX, hv⟩; exact ⟨X.1, ⟨X, hX, rfl⟩, hv⟩
    have hper : ∀ i : Fin 6, 2 * minCost (colorSupp L3 c3 i).card ≤ ∑ b ∈ cls i, (b.card * (b.card - 1) - 2) := by
      intro i; rw [← hcls_bi i]
      refine minCost_le_of_blocks (cls i)
        (fun b hb => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hb; exact hsz X.1 X.2)
        (fun b1 h1 b2 h2 hne => by
          obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨X2, hX2, rfl⟩ := Finset.mem_image.mp h2
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne'
          exact hc3_prop X1 X2 (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hne')
            ((Finset.mem_filter.mp hX1).2.trans (Finset.mem_filter.mp hX2).2.symm))
        (by obtain ⟨X, hX⟩ := hcls_ne i; exact ⟨X.1, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩)
    have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint cls := by
      intro i _ j _ hij; change Disjoint (cls i) (cls j)
      rw [Finset.disjoint_left]; intro b h1 h2
      obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨X2, hX2, hXeq⟩ := Finset.mem_image.mp h2
      have h12 : X1 = X2 := Subtype.ext hXeq.symm
      exact hij ((Finset.mem_filter.mp hX1).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hX2).2))
    have hbi_eq : Finset.univ.biUnion cls = L3 := by
      ext b; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
      constructor
      · rintro ⟨_, X, _, rfl⟩; exact X.2
      · intro hb; exact ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩
    have hsum_le : 2 * ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card ≤ ∑ b ∈ L3, (b.card * (b.card - 1) - 2) := by
      calc 2 * ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card
          = ∑ i : Fin 6, 2 * minCost (colorSupp L3 c3 i).card := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin 6, ∑ b ∈ cls i, (b.card * (b.card - 1) - 2) := Finset.sum_le_sum fun i _ => hper i
        _ = ∑ b ∈ Finset.univ.biUnion cls, (b.card * (b.card - 1) - 2) := (Finset.sum_biUnion hpw).symm
        _ = ∑ b ∈ L3, (b.card * (b.card - 1) - 2) := by rw [hbi_eq]
    omega
  -- s_0 = 3 (if s_0 >= 4, every color has minCost >= 4, sum >= 24 > 23)!
  have hs0_eq3 : (colorSupp L3 c3 ⟨0, by decide⟩).card = 3 := by
    have hge3 := hs_ge3 ⟨0, by decide⟩
    by_contra hne3
    have hall4 : ∀ i : Fin 6, 4 ≤ (colorSupp L3 c3 i).card := fun i => by
      have h1 : (colorSupp L3 c3 ⟨0, by decide⟩).card ≤ (colorSupp L3 c3 i).card := by
        rw [hS_eq, hS_eq]; exact hπ_mono ⟨0, by decide⟩ i (Fin.zero_le i)
      omega
    have hmc4 : ∀ i : Fin 6, 4 ≤ minCost (colorSupp L3 c3 i).card := fun i => by
      have h1 := hall4 i; have h2 : (colorSupp L3 c3 i).card ≤ 13 := (Finset.card_le_univ _).trans (by simp)
      set s := (colorSupp L3 c3 i).card
      have hc : s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
      rcases hc with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have h24 : 24 ≤ ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card := by
      calc 24 = ∑ _i : Fin 6, 4 := by decide
        _ ≤ ∑ i : Fin 6, minCost (colorSupp L3 c3 i).card := Finset.sum_le_sum fun i _ => hmc4 i
    omega
  -- sumSq-MAX intersection lemma!
  have hinter : ∀ X : L3, ∀ j : Fin 6, j ≠ c3 X →
      (colorSupp L3 c3 (c3 X)).card ≤ (colorSupp L3 c3 j).card + 2 →
      (X.1 ∩ colorSupp L3 c3 j).Nonempty := by
    intro X j hjne hle2
    by_contra hemp
    have hdisj_Xj : Disjoint X.1 (colorSupp L3 c3 j) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    let c' : L3 → Fin 6 := fun Y => if Y = X then j else c3 Y
    have hc'_prop : IsProper6 L3 c' := by
      intro Y Z hne hmeet heq; dsimp only [c'] at heq
      by_cases hY : Y = X <;> by_cases hZ : Z = X
      · exact hne (hY.trans hZ.symm)
      · rw [if_pos hY, if_neg hZ] at heq
        have hz_in : hmeet.choose ∈ colorSupp L3 c3 j :=
          Finset.mem_biUnion.mpr ⟨Z, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq.symm⟩,
            (Finset.mem_inter.mp hmeet.choose_spec).2⟩
        exact Finset.disjoint_left.mp hdisj_Xj (hY ▸ (Finset.mem_inter.mp hmeet.choose_spec).1) hz_in
      · rw [if_neg hY, if_pos hZ] at heq
        have hz_in : hmeet.choose ∈ colorSupp L3 c3 j :=
          Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq⟩,
            (Finset.mem_inter.mp hmeet.choose_spec).1⟩
        exact Finset.disjoint_left.mp hdisj_Xj (hZ ▸ (Finset.mem_inter.mp hmeet.choose_spec).2) hz_in
      · rw [if_neg hY, if_neg hZ] at heq; exact hc3_prop Y Z hne hmeet heq
    set i0 := c3 X
    -- Compare colorSupp L3 c' k vs colorSupp L3 c3 k for all k!
    have hother : ∀ k : Fin 6, k ≠ i0 → k ≠ j → colorSupp L3 c' k = colorSupp L3 c3 k := by
      intro k hki hkj; ext v; simp only [colorSupp, c', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨Y, hY, hv⟩
        by_cases hYX : Y = X
        · rw [if_pos hYX] at hY; exact (hkj hY.symm).elim
        · rw [if_neg hYX] at hY; exact ⟨Y, hY, hv⟩
      · rintro ⟨Y, hY, hv⟩
        have hYX : Y ≠ X := fun h => hki (hY.symm.trans (congrArg c3 h))
        exact ⟨Y, by rw [if_neg hYX]; exact hY, hv⟩
    have hSj : colorSupp L3 c' j = colorSupp L3 c3 j ∪ X.1 := by
      ext v; simp only [colorSupp, c', Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨Y, hY, hv⟩
        by_cases hYX : Y = X
        · exact Or.inr (hYX ▸ hv)
        · rw [if_neg hYX] at hY; exact Or.inl ⟨Y, hY, hv⟩
      · rintro (⟨Y, hY, hv⟩ | hv)
        · have hYX : Y ≠ X := fun h => hjne (hY.symm.trans (congrArg c3 h))
          exact ⟨Y, by rw [if_neg hYX]; exact hY, hv⟩
        · exact ⟨X, by simp, hv⟩
    have hSi0 : colorSupp L3 c' i0 = colorSupp L3 c3 i0 \ X.1 := by
      ext v; simp only [colorSupp, c', Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨Y, hY, hv⟩
        have hYX : Y ≠ X := fun h => by rw [if_pos h] at hY; exact hjne hY
        rw [if_neg hYX] at hY
        refine ⟨⟨Y, hY, hv⟩, fun hvX => hc3_prop Y X hYX ⟨v, Finset.mem_inter.mpr ⟨hv, hvX⟩⟩ hY⟩
      · rintro ⟨⟨Y, hY, hv⟩, hvnotX⟩
        have hYX : Y ≠ X := fun h => hvnotX (h ▸ hv)
        exact ⟨Y, by rw [if_neg hYX]; exact hY, hv⟩
    have hXsub : X.1 ⊆ colorSupp L3 c3 i0 := fun v hv =>
      Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hv⟩
    have hcj : (colorSupp L3 c' j).card = (colorSupp L3 c3 j).card + X.1.card := by
      rw [hSj, Finset.card_union_of_disjoint hdisj_Xj.symm]
    have hci0 : (colorSupp L3 c' i0).card = (colorSupp L3 c3 i0).card - X.1.card := by
      rw [hSi0, Finset.card_sdiff, Finset.inter_eq_left.mpr hXsub]
    have hmax := hc3_max c' hc'_prop
    -- Split sumSq6 over {i0, j} and rest!
    have hsplit : ∀ f : Fin 6 → ℕ, ∑ k : Fin 6, f k = f i0 + f j + ∑ k ∈ (Finset.univ.erase i0).erase j, f k := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩), add_assoc]
    have hrest_eq : ∑ k ∈ (Finset.univ.erase i0).erase j, (colorSupp L3 c' k).card * (colorSupp L3 c' k).card =
        ∑ k ∈ (Finset.univ.erase i0).erase j, (colorSupp L3 c3 k).card * (colorSupp L3 c3 k).card :=
      Finset.sum_congr rfl fun k hk => by
        rw [hother k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
    simp only [sumSq6] at hmax
    rw [hsplit, hsplit, hrest_eq, hcj, hci0] at hmax
    have hXge3 : 3 ≤ X.1.card := (hsz X.1 X.2).1
    have hXle : X.1.card ≤ (colorSupp L3 c3 i0).card := Finset.card_le_card hXsub
    set a := (colorSupp L3 c3 i0).card
    set b := (colorSupp L3 c3 j).card
    set k := X.1.card
    zify [hXle] at hmax
    nlinarith
  exact ⟨c3, hc3_prop, hs_ge3, hs0_eq3, fun i j hij => by rw [hS_eq, hS_eq]; exact hπ_mono i j hij, hminCost_sum, hinter⟩

/- ## Section 2: Local matching involutions and Two-Tier Tutte Lemma -/

private def IsMatchFn {V : Type*} (G : SimpleGraph V) (f : V → Option V) : Prop :=
  ∀ u v : V, f u = some v → G.Adj u v ∧ f v = some u

private def AltAdj {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  (f₁ u = some v ∧ f₂ u ≠ some v) ∨ (f₂ u = some v ∧ f₁ u ≠ some v)

private def AltReach {V : Type*} (f₁ f₂ : V → Option V) (u v : V) : Prop :=
  Relation.ReflTransGen (AltAdj f₁ f₂) u v

private lemma altAdj_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltAdj f₁ f₂ u v) : AltAdj f₁ f₂ v u := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · left; refine ⟨(hf₁ u v h1).2, fun hvu => h2 (hf₂ v u hvu).2⟩
  · right; refine ⟨(hf₂ u v h2).2, fun hvu => h1 (hf₁ v u hvu).2⟩

private lemma altReach_symm {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) {u v : V}
    (h : AltReach f₁ f₂ u v) : AltReach f₁ f₂ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (altAdj_symm hf₁ hf₂ hstep) ih

private noncomputable def swapComp {V : Type*} (f₁ f₂ : V → Option V) (x : V) : V → Option V :=
  fun v => if AltReach f₁ f₂ x v then f₂ v else f₁ v

private lemma isMatchFn_swapComp {V : Type*} {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    IsMatchFn G (swapComp f₁ f₂ x) := by
  intro u v huv; dsimp only [swapComp] at huv ⊢
  by_cases hu : AltReach f₁ f₂ x u
  · rw [if_pos hu] at huv
    refine ⟨(hf₂ u v huv).1, ?_⟩
    by_cases h1 : f₁ u = some v
    · split_ifs
      · exact (hf₂ u v huv).2
      · exact (hf₁ u v h1).2
    · have hv : AltReach f₁ f₂ x v := Relation.ReflTransGen.trans hu (Relation.ReflTransGen.single (Or.inr ⟨huv, h1⟩))
      rw [if_pos hv]; exact (hf₂ u v huv).2
  · rw [if_neg hu] at huv
    refine ⟨(hf₁ u v huv).1, ?_⟩
    by_cases h2 : f₂ u = some v
    · split_ifs
      · exact (hf₂ u v h2).2
      · exact (hf₁ u v huv).2
    · have hv : ¬ AltReach f₁ f₂ x v := fun hv =>
        hu (Relation.ReflTransGen.trans hv (Relation.ReflTransGen.single (altAdj_symm hf₁ hf₂ (Or.inl ⟨huv, h2⟩))))
      rw [if_neg hv]; exact (hf₁ u v huv).2

private lemma sum_deg_ge_connected {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hsymm : ∀ u v, adj u v → adj v u)
    (K : Finset V) (hKne : K.Nonempty)
    (hclosed : ∀ u ∈ K, ∀ v, adj u v → v ∈ K)
    (hconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen adj u v) :
    2 * (K.card - 1) ≤ ∑ v ∈ K, (K.filter (fun w => adj v w)).card := by
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ K.card →
      ∃ A : Finset V, A ⊆ K ∧ A.card = k ∧
        2 * (k - 1) ≤ ∑ v ∈ A, (A.filter (fun w => adj v w)).card by
    obtain ⟨A, hAK, hAcard, hsum⟩ := h K.card (Finset.card_pos.mpr hKne) le_rfl
    have hAeq : A = K := Finset.eq_of_subset_of_card_le hAK (le_of_eq hAcard.symm)
    rw [hAeq] at hsum; exact hsum
  intro k hk1 hkK
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; obtain ⟨v₀, hv₀⟩ := hKne
      exact ⟨{v₀}, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀, by simp⟩
    · obtain ⟨A, hAK, hAcard, hAsum⟩ := ih (by omega) (by omega)
      have hne_diff : (K \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      have hex_edge : ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
        obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨w₀, hw₀⟩ := hne_diff
        have hr : Relation.ReflTransGen adj u₀ w₀ := hconn u₀ (hAK hu₀) w₀ (Finset.mem_sdiff.mp hw₀).1
        have hstep : ∀ y, Relation.ReflTransGen adj u₀ y → y ∈ K \ A → ∃ u ∈ A, ∃ w ∈ K \ A, adj u w := by
          intro y hry
          induction hry with
          | refl => intro h; exact ((Finset.mem_sdiff.mp h).2 hu₀).elim
          | @tail b c _ hbc ih2 =>
            intro hc
            by_cases hbA : b ∈ A
            · exact ⟨b, hbA, c, hc, hbc⟩
            · exact ih2 (Finset.mem_sdiff.mpr ⟨hclosed c (Finset.mem_sdiff.mp hc).1 b (hsymm b c hbc), hbA⟩)
        exact hstep w₀ hr hw₀
      obtain ⟨u, huA, w, hwKA, huw⟩ := hex_edge
      have hwK := (Finset.mem_sdiff.mp hwKA).1; have hwA := (Finset.mem_sdiff.mp hwKA).2
      refine ⟨insert w A, Finset.insert_subset_iff.mpr ⟨hwK, hAK⟩,
        by rw [Finset.card_insert_of_notMem hwA, hAcard], ?_⟩
      rw [Finset.sum_insert hwA]
      have hw_deg : 1 ≤ ((insert w A).filter (fun z => adj w z)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem huA, hsymm u w huw⟩⟩
      have hA_gain : (∑ v ∈ A, (A.filter (fun z => adj v z)).card) + 1 ≤
          ∑ v ∈ A, ((insert w A).filter (fun z => adj v z)).card := by
        have h1 : ∀ v ∈ A, (A.filter (fun z => adj v z)).card ≤ ((insert w A).filter (fun z => adj v z)).card :=
          fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert w A))
        have hu_strict : (A.filter (fun z => adj u z)).card + 1 ≤ ((insert w A).filter (fun z => adj u z)).card := by
          have hsub : insert w (A.filter (fun z => adj u z)) ⊆ (insert w A).filter (fun z => adj u z) := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, huw⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mp hz').1, (Finset.mem_filter.mp hz').2⟩
          have hw_not : w ∉ A.filter (fun z => adj u z) := fun h => hwA (Finset.mem_filter.mp h).1
          rw [← Finset.card_insert_of_notMem hw_not]; exact Finset.card_le_card hsub
        rw [← Finset.add_sum_erase _ _ huA, ← Finset.add_sum_erase _ _ huA]
        have hrest : ∑ v ∈ A.erase u, (A.filter (fun z => adj v z)).card ≤
            ∑ v ∈ A.erase u, ((insert w A).filter (fun z => adj v z)).card :=
          Finset.sum_le_sum fun v hv => h1 v (Finset.mem_of_mem_erase hv)
        omega
      omega

private lemma card_altComp_endpoints_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {f₁ f₂ : V → Option V}
    (hf₁ : IsMatchFn G f₁) (hf₂ : IsMatchFn G f₂) (x : V) :
    ((Finset.univ.filter fun v => AltReach f₁ f₂ x v).filter (fun v => (f₁ v).isNone ∧ (f₂ v).isSome)).card +
    ((Finset.univ.filter fun v => AltReach f₁ f₂ x v).filter (fun v => (f₁ v).isSome ∧ (f₂ v).isNone)).card ≤ 2 := by
  set K := Finset.univ.filter fun v => AltReach f₁ f₂ x v
  set E₂ := K.filter fun v => (f₁ v).isNone ∧ (f₂ v).isSome
  set E₁ := K.filter fun v => (f₁ v).isSome ∧ (f₂ v).isNone
  set L := E₂ ∪ E₁
  have hdisj : Disjoint E₂ E₁ := by
    rw [Finset.disjoint_left]; intro v h2 h1
    have a := (Finset.mem_filter.mp h2).2.1; have b := (Finset.mem_filter.mp h1).2.1
    cases hfv : f₁ v <;> simp [hfv] at a b
  rw [← Finset.card_union_of_disjoint hdisj]
  change L.card ≤ 2
  have hLsub : L ⊆ K := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hKclosed : ∀ u ∈ K, ∀ v, AltAdj f₁ f₂ u v → v ∈ K := fun u hu v huv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.trans (Finset.mem_filter.mp hu).2 (Relation.ReflTransGen.single huv)⟩
  have hKconn : ∀ u ∈ K, ∀ v ∈ K, Relation.ReflTransGen (AltAdj f₁ f₂) u v := fun u hu v hv =>
    Relation.ReflTransGen.trans (altReach_symm hf₁ hf₂ (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  have hKne : K.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  have hlow := sum_deg_ge_connected (AltAdj f₁ f₂) (fun _ _ h => altAdj_symm hf₁ hf₂ h) K hKne hKclosed hKconn
  have hopt_le1 : ∀ o : Option V, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  have hdeg_le2 : ∀ v : V, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ 2 := fun v => by
    have hsub : K.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset ∪ (f₂ v).toFinset := fun w hw => by
      rcases (Finset.mem_filter.mp hw).2 with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_union_left _ (by simp [h1])
      · exact Finset.mem_union_right _ (by simp [h2])
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (hopt_le1 _) (hopt_le1 _)))
  have hLdeg : ∀ v ∈ L, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ 1 := fun v hv => by
    rcases Finset.mem_union.mp hv with h2 | h1
    · have hn : f₁ v = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.1
      have hsub : K.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₂ v).toFinset := fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
        · rw [hn] at h; cases h
        · simp [h]
      exact (Finset.card_le_card hsub).trans (hopt_le1 _)
    · have hn : f₂ v = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.2
      have hsub : K.filter (fun w => AltAdj f₁ f₂ v w) ⊆ (f₁ v).toFinset := fun w hw => by
        rcases (Finset.mem_filter.mp hw).2 with ⟨h, _⟩ | ⟨h, _⟩
        · simp [h]
        · rw [hn] at h; cases h
      exact (Finset.card_le_card hsub).trans (hopt_le1 _)
  have hsplit : ∑ v ∈ K, (K.filter fun w => AltAdj f₁ f₂ v w).card =
      (∑ v ∈ L, (K.filter fun w => AltAdj f₁ f₂ v w).card) + ∑ v ∈ K \ L, (K.filter fun w => AltAdj f₁ f₂ v w).card :=
    (Finset.sum_sdiff hLsub).symm.trans (add_comm _ _)
  have hup1 : ∑ v ∈ L, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ L.card :=
    (Finset.sum_le_sum hLdeg).trans (by simp)
  have hup2 : ∑ v ∈ K \ L, (K.filter fun w => AltAdj f₁ f₂ v w).card ≤ 2 * (K \ L).card :=
    (Finset.sum_le_sum fun v _ => hdeg_le2 v).trans (by simp [mul_comm])
  have hcard_sdiff : (K \ L).card + L.card = K.card := Finset.card_sdiff_add_card_eq_card hLsub
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr hKne
  omega

/-- Two-tier Tutte matching combination: if `T_must ⊆ T_risk`, one matching covers `T_must` with `0` misses,
and another covers `T_risk` with `<= d` misses, then a single matching achieves both simultaneously. -/
lemma two_tier_tutte {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {T_must T_risk : Finset V} (hsub : T_must ⊆ T_risk) {d : ℕ}
    (hmust : ∃ fm : V → Option V, IsMatchFn G fm ∧ (T_must.filter fun v => (fm v).isNone).card = 0)
    (hrisk : ∃ fr : V → Option V, IsMatchFn G fr ∧ (T_risk.filter fun v => (fr v).isNone).card ≤ d) :
    ∃ f : V → Option V, IsMatchFn G f ∧
      (T_must.filter fun v => (f v).isNone).card = 0 ∧
      (T_risk.filter fun v => (f v).isNone).card ≤ d := by
  obtain ⟨fm, hfm, hfm0⟩ := hmust
  have hfm_some : ∀ v ∈ T_must, (fm v).isSome := by
    intro v hv; by_contra hns
    have hnone : (fm v).isNone := by cases h : fm v <;> simp [h] at hns ⊢
    have hpos : 0 < (T_must.filter fun u => (fm u).isNone).card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hnone⟩⟩
    omega
  suffices h : ∀ k : ℕ, ∀ f : V → Option V, IsMatchFn G f →
      (T_risk.filter fun v => (f v).isNone).card ≤ d →
      (T_must.filter fun v => (f v).isNone).card = k →
      ∃ f' : V → Option V, IsMatchFn G f' ∧
        (T_must.filter fun v => (f' v).isNone).card = 0 ∧
        (T_risk.filter fun v => (f' v).isNone).card ≤ d by
    obtain ⟨fr, hfr, hfrd⟩ := hrisk
    exact h _ fr hfr hfrd rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro f hf hfd hfk
    by_cases hk0 : k = 0
    · exact ⟨f, hf, hfk.trans hk0, hfd⟩
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (T_must.filter fun v => (f v).isNone).card)
      have hxM := (Finset.mem_filter.mp hx).1; have hxf := (Finset.mem_filter.mp hx).2
      have hxm : (fm x).isSome := hfm_some x hxM
      let f' := swapComp f fm x
      have hf' : IsMatchFn G f' := isMatchFn_swapComp hf hfm x
      set K := Finset.univ.filter fun v => AltReach f fm x v
      set E₂ := K.filter fun v => (f v).isNone ∧ (fm v).isSome
      set E₁ := K.filter fun v => (f v).isSome ∧ (fm v).isNone
      have hle2 := card_altComp_endpoints_le_two hf hfm x
      have hxE₂ : x ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, Relation.ReflTransGen.refl⟩, hxf, hxm⟩
      have hE₂_pos : 1 ≤ E₂.card := Finset.card_pos.mpr ⟨x, hxE₂⟩
      have hE₁_le1 : E₁.card ≤ 1 := by change E₂.card + E₁.card ≤ 2 at hle2; omega
      -- f' strictly decreases misses in T_must:
      have hM_sub : T_must.filter (fun v => (f' v).isNone) ⊆ (T_must.filter fun v => (f v).isNone).erase x := by
        intro v hv
        have hvM := (Finset.mem_filter.mp hv).1; have hvf' := (Finset.mem_filter.mp hv).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hvM, ?_⟩⟩
        · intro hvx; subst hvx; dsimp only [f', swapComp] at hvf'
          rw [if_pos (show AltReach f fm v v from Relation.ReflTransGen.refl)] at hvf'; cases h : fm v <;> simp [h] at hxm hvf'
        · dsimp only [f', swapComp] at hvf'
          by_cases hr : AltReach f fm x v
          · rw [if_pos hr] at hvf'; have hs := hfm_some v hvM; cases h : fm v <;> simp [h] at hs hvf'
          · rw [if_neg hr] at hvf'; exact hvf'
      have hM_lt : (T_must.filter fun v => (f' v).isNone).card < k := by
        have h1 := Finset.card_le_card hM_sub
        rw [Finset.card_erase_of_mem hx, hfk] at h1; omega
      -- f' does not increase misses in T_risk:
      have hR_sub : T_risk.filter (fun v => (f' v).isNone) ⊆ ((T_risk.filter fun v => (f v).isNone).erase x) ∪ E₁ := by
        intro v hv
        have hvR := (Finset.mem_filter.mp hv).1; have hvf' := (Finset.mem_filter.mp hv).2
        dsimp only [f', swapComp] at hvf'
        by_cases hr : AltReach f fm x v
        · rw [if_pos hr] at hvf'
          by_cases hfv : (f v).isNone
          · by_cases hvx : v = x
            · subst hvx; cases h : fm v <;> simp [h] at hxm hvf'
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨hvR, hfv⟩⟩)
          · have hfs : (f v).isSome := by cases h : f v <;> simp [h] at hfv ⊢
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hr⟩, hfs, hvf'⟩)
        · rw [if_neg hr] at hvf'
          have hvx : v ≠ x := fun h => hr (h ▸ Relation.ReflTransGen.refl)
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨hvR, hvf'⟩⟩)
      have hxR : x ∈ T_risk.filter fun v => (f v).isNone := Finset.mem_filter.mpr ⟨hsub hxM, hxf⟩
      have hR_le : (T_risk.filter fun v => (f' v).isNone).card ≤ d := by
        have h1 := (Finset.card_le_card hR_sub).trans (Finset.card_union_le _ _)
        rw [Finset.card_erase_of_mem hxR] at h1
        have hpos : 1 ≤ (T_risk.filter fun v => (f v).isNone).card := Finset.card_pos.mpr ⟨x, hxR⟩
        omega
      exact ih _ hM_lt f' hf' hR_le rfl

/- ## Section 3: Uniform and non-uniform Tutte-Berge degree helpers -/

/-- Minimum odd size `m >= 1` satisfying `D <= s + (m - 1)`. -/
def oddMin (D s : ℕ) : ℕ :=
  if D ≤ s then 1 else if (D - s + 1) % 2 = 1 then D - s + 1 else D - s + 2

lemma oddMin_le_of_odd_deg {D s m : ℕ} (hm_odd : Odd m) (hdeg : D ≤ s + (m - 1)) :
    oddMin D s ≤ m := by
  obtain ⟨k, rfl⟩ := hm_odd
  dsimp only [oddMin]
  split_ifs with h1 h2 <;> omega

/-- Core component-size bound in `G - S` for any odd component having a vertex `x` with `deg_G(x) >= D`. -/
private lemma oddComp_card_ge_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : Finset V)
    (c : (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).ConnectedComponent)
    (hodd : c ∈ (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).oddComponents)
    (D : ℕ) (x : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts)
    (hx : x ∈ c.supp) (hdeg : D ≤ (G.neighborFinset x.1).card) :
    oddMin D S.card ≤ c.supp.ncard := by
  have hodd_m : Odd c.supp.ncard := hodd
  have hm_pos : 1 ≤ c.supp.ncard := by obtain ⟨k, hk⟩ := hodd_m; omega
  -- Every neighbor y of x.1 in G lies either in S or in (c.supp.image Subtype.val).erase x.1!
  let C13 : Finset V := Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts,
    (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts) ∈ c.supp
  have hC13_card : C13.card = c.supp.ncard := by
    have hfin : c.supp.Finite := Set.toFinite _
    rw [← Set.ncard_coe_finset C13]
    have himg : (C13 : Set V) = Subtype.val '' c.supp := by
      ext v; simp only [C13, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
      constructor
      · rintro ⟨hv, hmem⟩; exact ⟨⟨v, hv⟩, hmem, rfl⟩
      · rintro ⟨⟨w, hw⟩, hmem, rfl⟩; exact ⟨hw, hmem⟩
    rw [himg, Set.ncard_image_of_injective c.supp Subtype.val_injective]
  have hsub : G.neighborFinset x.1 ⊆ S ∪ C13.erase x.1 := by
    intro y hy
    have hadj : G.Adj x.1 y := (SimpleGraph.mem_neighborFinset G x.1 y).mp hy
    by_cases hyS : y ∈ S
    · exact Finset.mem_union_left _ hyS
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨trivial, hyS⟩, ?_⟩⟩)
      have hGS_adj : (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).Adj x ⟨y, ⟨trivial, hyS⟩⟩ :=
        SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, x.2.2, by simp, hyS, hadj⟩)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable hGS_adj.symm
  have hxC13 : x.1 ∈ C13 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩
  have hle : D ≤ S.card + (c.supp.ncard - 1) := by
    have h1 := hdeg.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    rw [Finset.card_erase_of_mem hxC13, hC13_card] at h1; exact h1
  exact oddMin_le_of_odd_deg hodd_m hle

/-- Core component-size bound in `G - S` for any odd component whose vertices all have `deg_G >= D`. -/
private lemma oddComp_card_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (S : Finset V)
    (c : (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).ConnectedComponent)
    (hodd : c ∈ (((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe).oddComponents)
    (D : ℕ) (hdeg : ∀ x ∈ c.supp, D ≤ (G.neighborFinset x.1).card) :
    oddMin D S.card ≤ c.supp.ncard := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  exact oddComp_card_ge_of_mem S c hodd D x hx (hdeg x hx)

/-- Uniform degree Tutte-Berge wrapper: checks purely arithmetically via `oddMin`. -/
lemma tutte_uniform_d {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T : Finset V) (D d : ℕ)
    (hdeg : ∀ v ∈ T, D ≤ (G.neighborFinset v).card)
    (harith : ∀ s r : ℕ, r * oddMin D s ≤ T.card → s + r * oddMin D s ≤ Fintype.card V → r ≤ s + d) :
    ∃ f : V → Option V, IsMatchFn G f ∧ (T.filter fun v => (f v).isNone).card ≤ d := by
  have htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + d := by
    intro S; dsimp only
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let Cset : Finset GS.ConnectedComponent := Finset.univ.filter fun c => c ∈ GS.oddComponents ∧ ∀ x ∈ c.supp, x.1 ∈ T
    have hncard : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = Cset.card := by
      rw [← Set.ncard_coe_finset Cset]; congr 1; ext c; simp [Cset]
    rw [hncard]
    let suppV : GS.ConnectedComponent → Finset V := fun c =>
      Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, (⟨v, hv⟩ : _ ) ∈ c.supp
    have hsupp_card : ∀ c, (suppV c).card = c.supp.ncard := fun c => by
      rw [← Set.ncard_coe_finset (suppV c)]
      have himg : (suppV c : Set V) = Subtype.val '' c.supp := by
        ext v; simp only [suppV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
        exact ⟨fun ⟨hv, hm⟩ => ⟨⟨v, hv⟩, hm, rfl⟩, fun ⟨⟨w, hw⟩, hm, heq⟩ => heq ▸ ⟨hw, hm⟩⟩
      rw [himg, Set.ncard_image_of_injective c.supp Subtype.val_injective]
    have hpw : (Cset : Set GS.ConnectedComponent).PairwiseDisjoint suppV := by
      intro c1 _ c2 _ hne; change Disjoint (suppV c1) (suppV c2)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨h2, hm2⟩ := (Finset.mem_filter.mp hv2).2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm1 hm2
      exact hne (hm1.symm.trans hm2)
    have hge_om : ∀ c ∈ Cset, oddMin D S.card ≤ (suppV c).card := fun c hc => by
      rw [hsupp_card c]
      exact oddComp_card_ge S c (Finset.mem_filter.mp hc).2.1 D (fun x hx => hdeg x.1 ((Finset.mem_filter.mp hc).2.2 x hx))
    have hsub_T : Cset.biUnion suppV ⊆ T := fun v hv => by
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hvc).2
      exact (Finset.mem_filter.mp hc).2.2 ⟨v, h1⟩ hm1
    have hdisj_S : Disjoint S (Cset.biUnion suppV) := by
      rw [Finset.disjoint_left]; intro v hvS hvc
      obtain ⟨c, _, hvm⟩ := Finset.mem_biUnion.mp hvc
      exact (Finset.mem_filter.mp hvm).2.1.2 hvS
    have hbi_ge : Cset.card * oddMin D S.card ≤ (Cset.biUnion suppV).card := by
      rw [Finset.card_biUnion hpw]
      calc Cset.card * oddMin D S.card = ∑ _c ∈ Cset, oddMin D S.card := by simp
        _ ≤ ∑ c ∈ Cset, (suppV c).card := Finset.sum_le_sum hge_om
    have hle_T : Cset.card * oddMin D S.card ≤ T.card := hbi_ge.trans (Finset.card_le_card hsub_T)
    have hle_V : S.card + Cset.card * oddMin D S.card ≤ Fintype.card V := by
      have h1 : S.card + (Cset.biUnion suppV).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj_S]; exact Finset.card_le_univ _
      omega
    exact harith S.card Cset.card hle_T hle_V
  obtain ⟨f, hf, hnone⟩ := OptMCVC.tutte_involution_cover G T d htutte
  exact ⟨f, fun u v h => hf u v h, hnone⟩

/-- Non-uniform `d = 0` Tutte-Berge wrapper (`T = T_lo ∪ T_hi`, `D_lo <= D_hi`). -/
lemma tutte_nonuniform_d0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (T T_lo : Finset V) (D_lo D_hi : ℕ)
    (hD : D_lo ≤ D_hi)
    (hdeg_lo : ∀ v ∈ T, D_lo ≤ (G.neighborFinset v).card)
    (hdeg_hi : ∀ v ∈ T, v ∉ T_lo → D_hi ≤ (G.neighborFinset v).card)
    (harith : ∀ s r_lo r_hi : ℕ,
      r_lo * oddMin D_lo s ≤ T_lo.card →
      r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ T.card →
      s + r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ Fintype.card V →
      r_lo + r_hi ≤ s) :
    ∃ f : V → Option V, IsMatchFn G f ∧ (T.filter fun v => (f v).isNone).card = 0 := by
  have htutte : ∀ S : Finset V,
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard ≤ S.card + 0 := by
    intro S; dsimp only
    let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
    let Cset : Finset GS.ConnectedComponent := Finset.univ.filter fun c => c ∈ GS.oddComponents ∧ ∀ x ∈ c.supp, x.1 ∈ T
    have hncard : ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ T}).ncard = Cset.card := by
      rw [← Set.ncard_coe_finset Cset]; congr 1; ext c; simp [Cset]
    rw [hncard, add_zero]
    let suppV : GS.ConnectedComponent → Finset V := fun c =>
      Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts, (⟨v, hv⟩ : _) ∈ c.supp
    have hsupp_card : ∀ c, (suppV c).card = c.supp.ncard := fun c => by
      rw [← Set.ncard_coe_finset (suppV c)]
      have himg : (suppV c : Set V) = Subtype.val '' c.supp := by
        ext v; simp only [suppV, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image]
        exact ⟨fun ⟨hv, hm⟩ => ⟨⟨v, hv⟩, hm, rfl⟩, fun ⟨⟨w, hw⟩, hm, heq⟩ => heq ▸ ⟨hw, hm⟩⟩
      rw [himg, Set.ncard_image_of_injective c.supp Subtype.val_injective]
    have hpw : (Cset : Set GS.ConnectedComponent).PairwiseDisjoint suppV := by
      intro c1 _ c2 _ hne; change Disjoint (suppV c1) (suppV c2)
      rw [Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨_, hm1⟩ := (Finset.mem_filter.mp hv1).2
      obtain ⟨_, hm2⟩ := (Finset.mem_filter.mp hv2).2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hm1 hm2
      exact hne (hm1.symm.trans hm2)
    let Clo := Cset.filter fun c => suppV c ⊆ T_lo
    let Chi := Cset.filter fun c => ¬ (suppV c ⊆ T_lo)
    have hpartC : Clo.card + Chi.card = Cset.card := Finset.card_filter_add_card_filter_not _
    have hge_lo : ∀ c ∈ Clo, oddMin D_lo S.card ≤ (suppV c).card := fun c hc => by
      rw [hsupp_card c]
      exact oddComp_card_ge S c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.1 D_lo
        (fun x hx => hdeg_lo x.1 ((Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2 x hx))
    have hClo_le : Clo.card * oddMin D_lo S.card ≤ T_lo.card := by
      have hpw_lo : (Clo : Set GS.ConnectedComponent).PairwiseDisjoint suppV := fun c1 h1 c2 h2 hne =>
        hpw (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
      calc Clo.card * oddMin D_lo S.card = ∑ _c ∈ Clo, oddMin D_lo S.card := by simp
        _ ≤ ∑ c ∈ Clo, (suppV c).card := Finset.sum_le_sum hge_lo
        _ = (Clo.biUnion suppV).card := (Finset.card_biUnion hpw_lo).symm
        _ ≤ T_lo.card := Finset.card_le_card fun v hv => by
            obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_filter.mp hc).2 hvc
    have hge_hi : ∀ c ∈ Chi, oddMin D_hi S.card ≤ (suppV c).card := fun c hc => by
      rw [hsupp_card c]
      obtain ⟨v, hv_supp, hv_not⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hc).2
      obtain ⟨hv_verts, hv_mem⟩ := (Finset.mem_filter.mp hv_supp).2
      exact oddComp_card_ge_of_mem S c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.1 D_hi
        ⟨v, hv_verts⟩ hv_mem
        (hdeg_hi v ((Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2.2 ⟨v, hv_verts⟩ hv_mem) hv_not)
    have hsub_T : Cset.biUnion suppV ⊆ T := fun v hv => by
      obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨h1, hm1⟩ := (Finset.mem_filter.mp hvc).2
      exact (Finset.mem_filter.mp hc).2.2 ⟨v, h1⟩ hm1
    have hdisj_S : Disjoint S (Cset.biUnion suppV) := by
      rw [Finset.disjoint_left]; intro v hvS hvc
      obtain ⟨c, _, hvm⟩ := Finset.mem_biUnion.mp hvc
      exact (Finset.mem_filter.mp hvm).2.1.2 hvS
    have hsum_split : ∑ c ∈ Cset, (suppV c).card = (∑ c ∈ Clo, (suppV c).card) + ∑ c ∈ Chi, (suppV c).card :=
      (Finset.sum_filter_add_sum_filter_not Cset (fun c => suppV c ⊆ T_lo) (fun c => (suppV c).card)).symm
    have hbi_ge : Clo.card * oddMin D_lo S.card + Chi.card * oddMin D_hi S.card ≤ (Cset.biUnion suppV).card := by
      rw [Finset.card_biUnion hpw, hsum_split]
      have h1 : Clo.card * oddMin D_lo S.card ≤ ∑ c ∈ Clo, (suppV c).card := by
        calc Clo.card * oddMin D_lo S.card = ∑ _c ∈ Clo, oddMin D_lo S.card := by simp
          _ ≤ ∑ c ∈ Clo, (suppV c).card := Finset.sum_le_sum hge_lo
      have h2 : Chi.card * oddMin D_hi S.card ≤ ∑ c ∈ Chi, (suppV c).card := by
        calc Chi.card * oddMin D_hi S.card = ∑ _c ∈ Chi, oddMin D_hi S.card := by simp
          _ ≤ ∑ c ∈ Chi, (suppV c).card := Finset.sum_le_sum hge_hi
      omega
    have hle_T : Clo.card * oddMin D_lo S.card + Chi.card * oddMin D_hi S.card ≤ T.card :=
      hbi_ge.trans (Finset.card_le_card hsub_T)
    have hle_V : S.card + Clo.card * oddMin D_lo S.card + Chi.card * oddMin D_hi S.card ≤ Fintype.card V := by
      have h1 : S.card + (Cset.biUnion suppV).card ≤ Fintype.card V := by
        rw [← Finset.card_union_of_disjoint hdisj_S]; exact Finset.card_le_univ _
      omega
    have hres := harith S.card Clo.card Chi.card hClo_le hle_T hle_V
    omega
  obtain ⟨f, hf, hnone⟩ := OptMCVC.tutte_involution_cover G T 0 htutte
  exact ⟨f, fun u v h => hf u v h, by omega⟩

/- ## Section 4: Arithmetic Tutte tables and structural helpers for the two tight profiles -/

def c0Val (h D : ℕ) : ℕ :=
  if D = 0 then 0
  else if D = 1 then if h ≤ 2 then h else 1
  else if D = 2 then if h ≤ 2 then h else 2
  else if D = 3 then if h ≤ 4 then h else if h ≤ 6 then 4 else 3
  else if D = 4 then if h ≤ 4 then h else 4
  else if h ≤ 6 then h else 6

def dVal (h D : ℕ) : ℕ :=
  if D = 0 then h
  else if D = 1 then if h ≤ 2 then 0 else h - 2
  else if D = 2 then if h ≤ 2 then 0 else if h ≤ 5 then 1 else h - 4
  else if D = 3 then if h ≤ 4 then 0 else if h ≤ 7 then 1 else h - 6
  else if D = 4 then if h ≤ 4 then 0 else if h ≤ 9 then 1 else 2
  else if h ≤ 6 then 0 else 1

lemma oddMin_mono {D₁ D₂ s : ℕ} (h : D₁ ≤ D₂) : oddMin D₁ s ≤ oddMin D₂ s := by
  dsimp only [oddMin]; split_ifs <;> omega

def checkC0Arith : Bool :=
  (List.range 11).all fun h =>
    (List.range 7).all fun D =>
      (List.range D).all fun s =>
        let m := oddMin D s
        min (c0Val h D / m) ((h - s) / m) ≤ s

lemma checkC0Arith_true : checkC0Arith = true := by decide

def checkDArith : Bool :=
  (List.range 11).all fun h =>
    (List.range 7).all fun D =>
      (List.range D).all fun s =>
        let m := oddMin D s
        min (h / m) ((h - s) / m) ≤ s + dVal h D

lemma checkDArith_true : checkDArith = true := by decide

lemma c0Val_arith {h D s r : ℕ} (hh : h ≤ 10)
    (hT : r * oddMin D s ≤ c0Val h D) (hV : s + r * oddMin D s ≤ h) : r ≤ s := by
  set D' := min D 6
  have hD'_le : D' ≤ D := Nat.min_le_left D 6
  have hD'_le6 : D' ≤ 6 := Nat.min_le_right D 6
  have hc0_eq : c0Val h D = c0Val h D' := by
    by_cases hD6 : D ≤ 6
    · dsimp only [D']; rw [Nat.min_eq_left hD6]
    · dsimp only [D']; rw [Nat.min_eq_right (by omega)]
      dsimp only [c0Val]
      simp [show D ≠ 0 by omega, show D ≠ 1 by omega, show D ≠ 2 by omega, show D ≠ 3 by omega, show D ≠ 4 by omega]
  have hom_le : oddMin D' s ≤ oddMin D s := oddMin_mono hD'_le
  have hT' : r * oddMin D' s ≤ c0Val h D' := by
    rw [← hc0_eq]; exact (Nat.mul_le_mul_left r hom_le).trans hT
  have hV' : s + r * oddMin D' s ≤ h := by
    have := Nat.mul_le_mul_left r hom_le; omega
  by_cases hDs : D' ≤ s
  · have hom : oddMin D' s = 1 := by simp [oddMin, hDs]
    rw [hom, mul_one] at hT' hV'
    dsimp only [c0Val] at hT'
    split_ifs at hT' <;> omega
  · have hDgt : s < D' := by omega
    have hm_pos : 0 < oddMin D' s := by dsimp only [oddMin]; split_ifs <;> omega
    have hr1 : r ≤ c0Val h D' / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr hT'
    have hr2 : r ≤ (h - s) / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hchk := checkC0Arith_true
    simp only [checkC0Arith, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    have hbd := hchk h (by omega) D' (by omega) s hDgt
    omega

lemma dVal_arith {h D s r : ℕ} (hh : h ≤ 10)
    (hT : r * oddMin D s ≤ h) (hV : s + r * oddMin D s ≤ h) : r ≤ s + dVal h D := by
  set D' := min D 6
  have hD'_le : D' ≤ D := Nat.min_le_left D 6
  have hD'_le6 : D' ≤ 6 := Nat.min_le_right D 6
  have hd_eq : dVal h D = dVal h D' := by
    by_cases hD6 : D ≤ 6
    · dsimp only [D']; rw [Nat.min_eq_left hD6]
    · dsimp only [D']; rw [Nat.min_eq_right (by omega)]
      dsimp only [dVal]
      simp [show D ≠ 0 by omega, show D ≠ 1 by omega, show D ≠ 2 by omega, show D ≠ 3 by omega, show D ≠ 4 by omega]
  rw [hd_eq]
  have hom_le : oddMin D' s ≤ oddMin D s := oddMin_mono hD'_le
  have hT' : r * oddMin D' s ≤ h := (Nat.mul_le_mul_left r hom_le).trans hT
  have hV' : s + r * oddMin D' s ≤ h := by
    have := Nat.mul_le_mul_left r hom_le; omega
  by_cases hDs : D' ≤ s
  · have hom : oddMin D' s = 1 := by simp [oddMin, hDs]
    rw [hom, mul_one] at hT' hV'
    dsimp only [dVal]
    split_ifs <;> omega
  · have hDgt : s < D' := by omega
    have hm_pos : 0 < oddMin D' s := by dsimp only [oddMin]; split_ifs <;> omega
    have hr1 : r ≤ h / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr hT'
    have hr2 : r ≤ (h - s) / oddMin D' s := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hchk := checkDArith_true
    simp only [checkDArith, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    have hbd := hchk h (by omega) D' (by omega) s hDgt
    omega

/-- Non-uniform `d = 0` arithmetic for `(h = 9, |T| <= 5, |T_lo| <= 2, D_lo = 4, D_hi = 5)`. -/
lemma nonunif_h9_arith {s r_lo r_hi : ℕ}
    (hlo : r_lo * oddMin 4 s ≤ 2)
    (hT : r_lo * oddMin 4 s + r_hi * oddMin 5 s ≤ 5)
    (hV : s + r_lo * oddMin 4 s + r_hi * oddMin 5 s ≤ 9) : r_lo + r_hi ≤ s := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | hs5
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin, show 4 ≤ s by omega, show 5 ≤ s by omega] at hlo hT hV; omega

/-- Non-uniform `d = 0` arithmetic for `(h = 7, |T| <= 3, |T_lo| <= 1, D_lo = 2, D_hi = 3)`. -/
lemma nonunif_h7_arith {s r_lo r_hi : ℕ}
    (hlo : r_lo * oddMin 2 s ≤ 1)
    (hT : r_lo * oddMin 2 s + r_hi * oddMin 3 s ≤ 3)
    (hV : s + r_lo * oddMin 2 s + r_hi * oddMin 3 s ≤ 7) : r_lo + r_hi ≤ s := by
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ 3 ≤ s := by omega
  rcases hs with rfl | rfl | rfl | hs3
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin] at hlo hT hV; omega
  · simp [oddMin, show 2 ≤ s by omega, show 3 ≤ s by omega] at hlo hT hV; omega

/-- Check that a monotone tuple `(3, s1, s2, s3, s4, s5)` passes the plain unified `u_slack` 5-step trace. -/
def passPlain (s1 s2 s3 s4 s5 : ℕ) : Bool :=
  let n1_5 := dVal (13 - s5) (11 - s5)
  let ok4 := min n1_5 (13 - s4) ≤ c0Val (13 - s4) (11 - s4)
  let n1_4 := n1_5 + dVal (13 - s4) (10 - s4)
  let ok3 := min n1_4 (13 - s3) ≤ c0Val (13 - s3) (10 - s3)
  let n1_3 := n1_4 + dVal (13 - s3) (9 - s3)
  let ok2 := min n1_3 (13 - s2) ≤ c0Val (13 - s2) (9 - s2)
  let n1_2 := n1_3 + dVal (13 - s2) (8 - s2)
  let ok1 := min n1_2 (13 - s1) ≤ c0Val (13 - s1) (8 - s1)
  ok4 && ok3 && ok2 && ok1

/-- Pruned verifier over all monotone `(s1..s5)` in `[3..13]` with `2 + sum minCost <= 23`. -/
def checkAllPlain : Bool :=
  (List.range 11).all fun i1 =>
    let s1 := i1 + 3
    let rem1 := 21 - minCost s1
    if 21 < minCost s1 then true else
    (List.range (14 - s1)).all fun i2 =>
      let s2 := s1 + i2
      if rem1 < minCost s2 then true else
      let rem2 := rem1 - minCost s2
      (List.range (14 - s2)).all fun i3 =>
        let s3 := s2 + i3
        if rem2 < minCost s3 then true else
        let rem3 := rem2 - minCost s3
        (List.range (14 - s3)).all fun i4 =>
          let s4 := s3 + i4
          if rem3 < minCost s4 then true else
          let rem4 := rem3 - minCost s4
          (List.range (14 - s4)).all fun i5 =>
            let s5 := s4 + i5
            if rem4 < minCost s5 then true else
            if (s1 == 4 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6) ||
               (s1 == 6 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6) then true
            else passPlain s1 s2 s3 s4 s5

set_option maxHeartbeats 800000 in
lemma checkAllPlain_true : checkAllPlain = true := by decide

lemma passPlain_of_bounds {s1 s2 s3 s4 s5 : ℕ}
    (h1 : 3 ≤ s1) (h12 : s1 ≤ s2) (h23 : s2 ≤ s3) (h34 : s3 ≤ s4) (h45 : s4 ≤ s5) (h5 : s5 ≤ 13)
    (hcost : 2 + minCost s1 + minCost s2 + minCost s3 + minCost s4 + minCost s5 ≤ 23)
    (hne1 : ¬ (s1 = 4 ∧ s2 = 6 ∧ s3 = 6 ∧ s4 = 6 ∧ s5 = 6))
    (hne2 : ¬ (s1 = 6 ∧ s2 = 6 ∧ s3 = 6 ∧ s4 = 6 ∧ s5 = 6)) :
    passPlain s1 s2 s3 s4 s5 = true := by
  have hall := checkAllPlain_true
  simp only [checkAllPlain, List.all_eq_true, List.mem_range] at hall
  have hstep := hall (s1 - 3) (by omega)
  have hs1 : s1 - 3 + 3 = s1 := by omega
  rw [hs1, if_neg (by omega)] at hstep
  simp only [List.all_eq_true, List.mem_range] at hstep
  have hstep2 := hstep (s2 - s1) (by omega)
  have hs2 : s1 + (s2 - s1) = s2 := by omega
  rw [hs2, if_neg (by omega)] at hstep2
  simp only [List.all_eq_true, List.mem_range] at hstep2
  have hstep3 := hstep2 (s3 - s2) (by omega)
  have hs3 : s2 + (s3 - s2) = s3 := by omega
  rw [hs3, if_neg (by omega)] at hstep3
  simp only [List.all_eq_true, List.mem_range] at hstep3
  have hstep4 := hstep3 (s4 - s3) (by omega)
  have hs4 : s3 + (s4 - s3) = s4 := by omega
  rw [hs4, if_neg (by omega)] at hstep4
  simp only [List.all_eq_true, List.mem_range] at hstep4
  have hstep5 := hstep4 (s5 - s4) (by omega)
  have hs5 : s4 + (s5 - s4) = s5 := by omega
  rw [hs5, if_neg (by omega)] at hstep5
  have hcond : ((s1 == 4 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6) ||
                (s1 == 6 && s2 == 6 && s3 == 6 && s4 == 6 && s5 == 6)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    constructor <;> tauto
  rw [hcond] at hstep5
  simpa using hstep5

/-- Double-counting lemma: if `R : Finset (Fin 13)` satisfies `|R| = 6` and
`4 * (∑_{v ∈ R} d3 v) > 6 * |L3| + 30`, contradiction! Hence on `s_5 = 6` with `4*(S_tot - 7) > 6*|L3| + 30`,
at most `6` vertices of `U_5` have `d3 v = 1`. -/
lemma linear_sum_inter_4x_le
    {L3 : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (R : Finset (Fin 13)) :
    4 * (∑ v ∈ R, (L3.filter fun b => v ∈ b).card) ≤ 6 * L3.card + R.card * (R.card - 1) := by
  have hswap : ∑ v ∈ R, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, (b ∩ R).card := by
    calc ∑ v ∈ R, (L3.filter fun b => v ∈ b).card
        = ∑ v ∈ R, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ L3, ∑ v ∈ R, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, (b ∩ R).card := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, and_comm]
  rw [hswap, Finset.mul_sum]
  have hpt : ∀ b ∈ L3, 4 * (b ∩ R).card ≤ 6 + (b ∩ R).card * ((b ∩ R).card - 1) := fun b _ => by
    set x := (b ∩ R).card
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
    rcases hx with hx0 | hx1 | hx2 | hx3
    · rw [hx0]; decide
    · rw [hx1]; decide
    · rw [hx2]
    · zify [show 1 ≤ x by omega]; nlinarith
  have hpairs : ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) ≤ R.card * (R.card - 1) := by
    -- Ordered pairs (u, v) in R x R with u != v: each lies in <= 1 block of L3!
    let P : Finset (Fin 13 × Fin 13) := (R ×ˢ R).filter fun p => p.1 ≠ p.2
    have hPcard : P.card = R.card * (R.card - 1) := by
      have hdiag : (R ×ˢ R).filter (fun p => p.1 = p.2) = R.image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : P.card + ((R ×ˢ R).filter fun p => p.1 = p.2).card = (R ×ˢ R).card := by
        have := Finset.card_filter_add_card_filter_not (s := R ×ˢ R) (p := fun p => p.1 ≠ p.2)
        simpa [P] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos R.card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    let Pb : Finset (Fin 13) → Finset (Fin 13 × Fin 13) := fun b => ((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 ≠ p.2
    have hPb_card : ∀ b, (Pb b).card = (b ∩ R).card * ((b ∩ R).card - 1) := fun b => by
      have hdiag : ((b ∩ R) ×ˢ (b ∩ R)).filter (fun p => p.1 = p.2) = (b ∩ R).image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : (Pb b).card + (((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 = p.2).card = ((b ∩ R) ×ˢ (b ∩ R)).card := by
        have := Finset.card_filter_add_card_filter_not (s := (b ∩ R) ×ˢ (b ∩ R)) (p := fun p => p.1 ≠ p.2)
        simpa [Pb] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos (b ∩ R).card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    have hpw : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint Pb := by
      intro b1 hb1 b2 hb2 hne; change Disjoint (Pb b1) (Pb b2)
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
      have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
      have huv : u ≠ v := h1'.2
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ b1 ∩ b2 := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).1).1,
                               (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).1).1⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
           ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).2).1,
            (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).2).1⟩)⟩
      have h2c : 2 ≤ (b1 ∩ b2).card := (Finset.card_pair huv).symm ▸ Finset.card_le_card hsub
      have := hlin b1 hb1 b2 hb2 hne; omega
    have hsubP : L3.biUnion Pb ⊆ P := fun ⟨u, v⟩ h => by
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h
      have hb' := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).1).2,
        (Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).2).2⟩, hb'.2⟩
    calc ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1)
        = ∑ b ∈ L3, (Pb b).card := Finset.sum_congr rfl fun b _ => (hPb_card b).symm
      _ = (L3.biUnion Pb).card := (Finset.card_biUnion hpw).symm
      _ ≤ P.card := Finset.card_le_card hsubP
      _ = R.card * (R.card - 1) := hPcard
  calc ∑ b ∈ L3, 4 * (b ∩ R).card
      ≤ ∑ b ∈ L3, (6 + (b ∩ R).card * ((b ∩ R).card - 1)) := Finset.sum_le_sum hpt
    _ = 6 * L3.card + ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 6 * L3.card + R.card * (R.card - 1) := Nat.add_le_add_left hpairs _

/-- Same pair-budget lemma with `2 * x <= 2 + x * (x - 1)` (used for `exists_pair_inter_le_3`). -/
lemma linear_sum_inter_2x_le
    {L3 : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (R : Finset (Fin 13)) :
    2 * (∑ v ∈ R, (L3.filter fun b => v ∈ b).card) ≤ 2 * L3.card + R.card * (R.card - 1) := by
  have hswap : ∑ v ∈ R, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, (b ∩ R).card := by
    calc ∑ v ∈ R, (L3.filter fun b => v ∈ b).card
        = ∑ v ∈ R, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
      _ = ∑ b ∈ L3, ∑ v ∈ R, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, (b ∩ R).card := Finset.sum_congr rfl fun b _ => by
          rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, and_comm]
  -- Reuse exact pairs bound via 4*x vs 2*x directly:
  have hpairs : ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) ≤ R.card * (R.card - 1) := by
    let P : Finset (Fin 13 × Fin 13) := (R ×ˢ R).filter fun p => p.1 ≠ p.2
    have hPcard : P.card = R.card * (R.card - 1) := by
      have hdiag : (R ×ˢ R).filter (fun p => p.1 = p.2) = R.image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : P.card + ((R ×ˢ R).filter fun p => p.1 = p.2).card = (R ×ˢ R).card := by
        have := Finset.card_filter_add_card_filter_not (s := R ×ˢ R) (p := fun p => p.1 ≠ p.2); simpa [P] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos R.card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    let Pb : Finset (Fin 13) → Finset (Fin 13 × Fin 13) := fun b => ((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 ≠ p.2
    have hPb_card : ∀ b, (Pb b).card = (b ∩ R).card * ((b ∩ R).card - 1) := fun b => by
      have hdiag : ((b ∩ R) ×ˢ (b ∩ R)).filter (fun p => p.1 = p.2) = (b ∩ R).image fun v => (v, v) := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, _⟩, heq⟩ => ⟨u, hu, rfl, heq⟩, fun ⟨w, hw, h1, h2⟩ => ⟨⟨h1 ▸ hw, h2 ▸ hw⟩, h1.symm.trans h2⟩⟩
      have hcomp : (Pb b).card + (((b ∩ R) ×ˢ (b ∩ R)).filter fun p => p.1 = p.2).card = ((b ∩ R) ×ˢ (b ∩ R)).card := by
        have := Finset.card_filter_add_card_filter_not (s := (b ∩ R) ×ˢ (b ∩ R)) (p := fun p => p.1 ≠ p.2); simpa [Pb] using this
      rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
      rcases Nat.eq_zero_or_pos (b ∩ R).card with h0 | hpos
      · simp [h0] at hcomp ⊢; omega
      · zify [hpos] at hcomp ⊢; nlinarith
    have hpw : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint Pb := by
      intro b1 hb1 b2 hb2 hne; change Disjoint (Pb b1) (Pb b2)
      rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
      have h1' := Finset.mem_filter.mp h1; have h2' := Finset.mem_filter.mp h2
      have hsub : ({u, v} : Finset (Fin 13)) ⊆ b1 ∩ b2 := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).1).1,
                               (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).1).1⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr
           ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1'.1).2).1,
            (Finset.mem_inter.mp (Finset.mem_product.mp h2'.1).2).1⟩)⟩
      have h2c : 2 ≤ (b1 ∩ b2).card := (Finset.card_pair h1'.2).symm ▸ Finset.card_le_card hsub
      have := hlin b1 hb1 b2 hb2 hne; omega
    have hsubP : L3.biUnion Pb ⊆ P := fun ⟨u, v⟩ h => by
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp h
      have hb' := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).1).2,
        (Finset.mem_inter.mp (Finset.mem_product.mp hb'.1).2).2⟩, hb'.2⟩
    calc ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1)
        = ∑ b ∈ L3, (Pb b).card := Finset.sum_congr rfl fun b _ => (hPb_card b).symm
      _ = (L3.biUnion Pb).card := (Finset.card_biUnion hpw).symm
      _ ≤ P.card := Finset.card_le_card hsubP
      _ = R.card * (R.card - 1) := hPcard
  rw [hswap, Finset.mul_sum]
  calc ∑ b ∈ L3, 2 * (b ∩ R).card
      ≤ ∑ b ∈ L3, (2 + (b ∩ R).card * ((b ∩ R).card - 1)) := Finset.sum_le_sum fun b _ => by
          set x := (b ∩ R).card
          have : x = 0 ∨ x = 1 ∨ 2 ≤ x := by omega
          rcases this with hx0 | hx1 | hx2
          · rw [hx0]; decide
          · rw [hx1]
          · zify [show 1 ≤ x by omega]; nlinarith
    _ = 2 * L3.card + ∑ b ∈ L3, (b ∩ R).card * ((b ∩ R).card - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * L3.card + R.card * (R.card - 1) := Nat.add_le_add_left hpairs _

set_option maxHeartbeats 1200000 in
/-- In `(3, 6, 6, 6, 6, 6)`, all 11 blocks of `L3` are triples, and two of the five size-6 colors
intersect in at most 3 points. -/
lemma exists_pair_inter_le_3
    {L3 : Finset (Finset (Fin 13))} {c3 : L3 → Fin 6}
    (hc3 : IsProper6 L3 c3)
    (hsz : ∀ b ∈ L3, 3 ≤ b.card ∧ b.card ≤ 5)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ b ∈ L3, (b.card * (b.card - 1) - 2) ≤ 46)
    (hsupp : (L3.biUnion id).card = 13)
    (hs0 : (colorSupp L3 c3 ⟨0, by decide⟩).card = 3)
    (hs15 : ∀ i : Fin 6, 1 ≤ i.1 → (colorSupp L3 c3 i).card = 6)
    (hinter0 : ∀ j : Fin 6, 1 ≤ j.1 → (colorSupp L3 c3 ⟨0, by decide⟩ ∩ colorSupp L3 c3 j).Nonempty) :
    (∀ b ∈ L3, b.card = 3) ∧ L3.card = 11 ∧
    ∃ i j : Fin 6, 1 ≤ i.1 ∧ 1 ≤ j.1 ∧ i ≠ j ∧ (colorSupp L3 c3 i ∩ colorSupp L3 c3 j).card ≤ 3 := by
  -- First show all blocks are triples and L3.card = 11!
  have hsum_sz : ∑ b ∈ L3, b.card = 33 := by
    let cls : Fin 6 → Finset (Finset (Fin 13)) := fun i => (L3.attach.filter fun X => c3 X = i).image Subtype.val
    have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint cls := by
      intro i _ j _ hij; change Disjoint (cls i) (cls j)
      rw [Finset.disjoint_left]; intro b h1 h2
      obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨X2, hX2, hXeq⟩ := Finset.mem_image.mp h2
      have h12 : X1 = X2 := Subtype.ext hXeq.symm
      exact hij ((Finset.mem_filter.mp hX1).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hX2).2))
    have hbi : Finset.univ.biUnion cls = L3 := by
      ext b; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
      exact ⟨fun ⟨_, X, _, h⟩ => h ▸ X.2, fun hb => ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩⟩
    have hper : ∀ i : Fin 6, ∑ b ∈ cls i, b.card = (colorSupp L3 c3 i).card := fun i => by
      have hpw_i : (cls i : Set (Finset (Fin 13))).PairwiseDisjoint id := by
        intro b1 h1 b2 h2 hne
        obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨X2, hX2, rfl⟩ := Finset.mem_image.mp h2
        change Disjoint X1.1 X2.1
        rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hemp
        exact hc3 X1 X2 (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hemp)
          ((Finset.mem_filter.mp hX1).2.trans (Finset.mem_filter.mp hX2).2.symm)
      have heq : (cls i).biUnion id = colorSupp L3 c3 i := by
        ext v; simp only [cls, colorSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, id]
        exact ⟨fun ⟨_, ⟨X, hX, rfl⟩, hv⟩ => ⟨X, hX, hv⟩, fun ⟨X, hX, hv⟩ => ⟨X.1, ⟨X, hX, rfl⟩, hv⟩⟩
      rw [← heq, Finset.card_biUnion hpw_i]; rfl
    rw [← hbi, Finset.sum_biUnion hpw]
    calc ∑ i : Fin 6, ∑ b ∈ cls i, b.card = ∑ i : Fin 6, (colorSupp L3 c3 i).card := Finset.sum_congr rfl fun i _ => hper i
      _ = 33 := by
          rw [Fin.sum_univ_six]
          change (colorSupp L3 c3 ⟨0, by decide⟩).card + (colorSupp L3 c3 ⟨1, by decide⟩).card +
            (colorSupp L3 c3 ⟨2, by decide⟩).card + (colorSupp L3 c3 ⟨3, by decide⟩).card +
            (colorSupp L3 c3 ⟨4, by decide⟩).card + (colorSupp L3 c3 ⟨5, by decide⟩).card = 33
          rw [hs0, hs15 ⟨1, by decide⟩ (by decide), hs15 ⟨2, by decide⟩ (by decide),
              hs15 ⟨3, by decide⟩ (by decide), hs15 ⟨4, by decide⟩ (by decide), hs15 ⟨5, by decide⟩ (by decide)]
  have hall3 : ∀ b ∈ L3, b.card = 3 := by
    have hdiff : ∑ b ∈ L3, (3 * (b.card * (b.card - 1) - 2) - 4 * b.card) ≤ 6 := by
      have h1 : 3 * ∑ b ∈ L3, (b.card * (b.card - 1) - 2) ≤ 138 := by omega
      have h2 : 4 * ∑ b ∈ L3, b.card = 132 := by omega
      have hpt : ∀ b ∈ L3, 4 * b.card ≤ 3 * (b.card * (b.card - 1) - 2) := fun b hb => by
        have := hsz b hb; have : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
      have heq : ∑ b ∈ L3, (3 * (b.card * (b.card - 1) - 2) - 4 * b.card) + ∑ b ∈ L3, 4 * b.card =
          ∑ b ∈ L3, 3 * (b.card * (b.card - 1) - 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b hb => Nat.sub_add_cancel (hpt b hb)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at heq; omega
    intro b hb; by_contra hne3
    have h14 : 14 ≤ 3 * (b.card * (b.card - 1) - 2) - 4 * b.card := by
      have := hsz b hb; have : b.card = 4 ∨ b.card = 5 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    have hle := Finset.single_le_sum (f := fun x => 3 * (x.card * (x.card - 1) - 2) - 4 * x.card) (fun _ _ => Nat.zero_le _) hb
    omega
  have hL3_11 : L3.card = 11 := by
    have : ∑ b ∈ L3, b.card = 3 * L3.card := by
      calc ∑ b ∈ L3, b.card = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => hall3 b hb
        _ = 3 * L3.card := by simp [mul_comm]
    omega
  refine ⟨hall3, hL3_11, ?_⟩
  by_contra hall_ge4; push Not at hall_ge4
  -- Let L' = blocks of colors 1..5 (card 10), and d' v = #{i >= 1 : v in S i} = #{b in L' : v in b}!
  let I15 : Finset (Fin 6) := Finset.univ.erase ⟨0, by decide⟩
  let S : Fin 6 → Finset (Fin 13) := colorSupp L3 c3
  let d' : Fin 13 → ℕ := fun v => (I15.filter fun i => v ∈ S i).card
  let L' : Finset (Finset (Fin 13)) := (L3.attach.filter fun X => 1 ≤ (c3 X).1).image Subtype.val
  have hL'sub : L' ⊆ L3 := fun b hb => by obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hb; exact X.2
  have hcls0_card : (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card = 1 := by
    have hpw : ((L3.attach.filter fun X => c3 X = ⟨0, by decide⟩) : Set L3).PairwiseDisjoint (fun X => X.1) := by
      intro X hX Y hY hne; change Disjoint X.1 Y.1
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hemp
      exact hc3 X Y hne (Finset.nonempty_iff_ne_empty.mpr hemp)
        ((Finset.mem_filter.mp hX).2.trans (Finset.mem_filter.mp hY).2.symm)
    have hc3' : 3 * (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card = 3 := by
      calc 3 * (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card
          = ∑ _X ∈ L3.attach.filter (fun X => c3 X = ⟨0, by decide⟩), 3 := by simp [mul_comm]
        _ = ∑ X ∈ L3.attach.filter (fun X => c3 X = ⟨0, by decide⟩), X.1.card := Finset.sum_congr rfl fun X _ => (hall3 X.1 X.2).symm
        _ = (colorSupp L3 c3 ⟨0, by decide⟩).card := (Finset.card_biUnion hpw).symm
        _ = 3 := hs0
    omega
  have hL'card : L'.card = 10 := by
    have hinj : Set.InjOn (Subtype.val : L3 → Finset (Fin 13)) (L3.attach.filter fun X => 1 ≤ (c3 X).1) :=
      fun _ _ _ _ h => Subtype.ext h
    rw [Finset.card_image_of_injOn hinj]
    have hcomp : (L3.attach.filter fun X => 1 ≤ (c3 X).1).card + (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩).card = L3.attach.card := by
      have heq : (L3.attach.filter fun X => c3 X = ⟨0, by decide⟩) = L3.attach.filter fun X => ¬ 1 ≤ (c3 X).1 := by
        ext X; simp only [Finset.mem_filter, Finset.mem_attach, true_and, Fin.ext_iff]; omega
      rw [heq]; exact Finset.card_filter_add_card_filter_not _
    rw [Finset.card_attach, hL3_11, hcls0_card] at hcomp; omega
  have hd'_eq : ∀ v : Fin 13, d' v = (L'.filter fun b => v ∈ b).card := fun v => by
    symm
    refine Finset.card_bij (fun b hb => c3 ⟨b, hL'sub (Finset.mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb
      have hb' := Finset.mem_filter.mp hb
      obtain ⟨X, hXf, hXeq⟩ := Finset.mem_image.mp hb'.1
      have hX1 : 1 ≤ (c3 X).1 := (Finset.mem_filter.mp hXf).2
      have hXeq' : (⟨b, hL'sub hb'.1⟩ : L3) = X := Subtype.ext hXeq.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => by rw [← hXeq', h0] at hX1; simp at hX1, Finset.mem_univ _⟩, ?_⟩
      exact Finset.mem_biUnion.mpr ⟨⟨b, hL'sub hb'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hb'.2⟩
    · intro b1 h1 b2 h2 heq
      by_contra hne
      exact hc3 ⟨b1, hL'sub (Finset.mem_filter.mp h1).1⟩ ⟨b2, hL'sub (Finset.mem_filter.mp h2).1⟩
        (fun h => hne (congrArg Subtype.val h))
        ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩ heq
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hi1 : 1 ≤ i.1 := by have hne0 := (Finset.mem_erase.mp hi'.1).1; have : i.1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
      obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp hi'.2
      have hXc : c3 X = i := (Finset.mem_filter.mp hXf).2
      refine ⟨X.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXc ▸ hi1⟩, rfl⟩, hvX⟩, hXc⟩
  have hd'_le5 : ∀ v : Fin 13, d' v ≤ 5 := fun v =>
    (Finset.card_le_card (Finset.filter_subset _ I15)).trans (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
  have hsum_d' : ∑ v : Fin 13, d' v = 30 := by
    calc ∑ v : Fin 13, d' v
        = ∑ v : Fin 13, ∑ i ∈ I15, if v ∈ S i then 1 else 0 := Finset.sum_congr rfl fun v _ => by dsimp only [d']; rw [Finset.card_filter]
      _ = ∑ i ∈ I15, ∑ v : Fin 13, if v ∈ S i then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ I15, (S i).card := Finset.sum_congr rfl fun i _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ _i ∈ I15, 6 := Finset.sum_congr rfl fun i hi => hs15 i (by have h := (Finset.mem_erase.mp hi).1; have : i.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega)
      _ = 30 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  -- Sum over distinct ordered pairs (i, j) in I15 of |S i ∩ S j| >= 20 * 4 = 80!
  have hsum_pairs : 80 ≤ ∑ v : Fin 13, d' v * (d' v - 1) := by
    let P15 : Finset (Fin 6 × Fin 6) := (I15 ×ˢ I15).filter fun p => p.1 ≠ p.2
    have hP15_c : P15.card = 20 := by decide
    have hpt4 : ∀ p ∈ P15, 4 ≤ (S p.1 ∩ S p.2).card := fun ⟨i, j⟩ hp => by
      have hp' := Finset.mem_filter.mp hp
      have hi1 : 1 ≤ i.1 := by have h := (Finset.mem_erase.mp (Finset.mem_product.mp hp'.1).1).1; have : i.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
      have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp (Finset.mem_product.mp hp'.1).2).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
      exact hall_ge4 i j hi1 hj1 hp'.2
    have hdouble : ∑ p ∈ P15, (S p.1 ∩ S p.2).card = ∑ v : Fin 13, d' v * (d' v - 1) := by
      calc ∑ p ∈ P15, (S p.1 ∩ S p.2).card
          = ∑ p ∈ P15, ∑ v : Fin 13, if v ∈ S p.1 ∧ v ∈ S p.2 then 1 else 0 :=
              Finset.sum_congr rfl fun p _ => by rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter]
        _ = ∑ v : Fin 13, ∑ p ∈ P15, if v ∈ S p.1 ∧ v ∈ S p.2 then 1 else 0 := Finset.sum_comm
        _ = ∑ v : Fin 13, d' v * (d' v - 1) := Finset.sum_congr rfl fun v _ => by
            rw [← Finset.card_filter]
            let Av := I15.filter fun i => v ∈ S i
            have heq : P15.filter (fun p => v ∈ S p.1 ∧ v ∈ S p.2) = (Av ×ˢ Av).filter fun p => p.1 ≠ p.2 := by
              ext ⟨i, j⟩; simp only [P15, Av, Finset.mem_filter, Finset.mem_product]
              exact ⟨fun ⟨⟨⟨hi, hj⟩, hne⟩, hvi, hvj⟩ => ⟨⟨⟨hi, hvi⟩, ⟨hj, hvj⟩⟩, hne⟩,
                     fun ⟨⟨⟨hi, hvi⟩, ⟨hj, hvj⟩⟩, hne⟩ => ⟨⟨⟨hi, hj⟩, hne⟩, hvi, hvj⟩⟩
            rw [heq]
            have hdiag : (Av ×ˢ Av).filter (fun p => p.1 = p.2) = Av.image fun i => (i, i) := by
              ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
              exact ⟨fun ⟨⟨hi, _⟩, h⟩ => ⟨i, hi, rfl, h⟩, fun ⟨k, hk, h1, h2⟩ => ⟨⟨h1 ▸ hk, h2 ▸ hk⟩, h1.symm.trans h2⟩⟩
            have hcomp : ((Av ×ˢ Av).filter fun p => p.1 ≠ p.2).card + ((Av ×ˢ Av).filter fun p => p.1 = p.2).card = (Av ×ˢ Av).card := by
              simpa using Finset.card_filter_add_card_filter_not (s := Av ×ˢ Av) (p := fun p => p.1 ≠ p.2)
            rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product] at hcomp
            change ((Av ×ˢ Av).filter fun p => p.1 ≠ p.2).card = Av.card * (Av.card - 1)
            rcases Nat.eq_zero_or_pos Av.card with h0 | hpos
            · simp [h0] at hcomp ⊢; omega
            · zify [hpos] at hcomp ⊢; nlinarith
    calc 80 = ∑ _p ∈ P15, 4 := by rw [Finset.sum_const, smul_eq_mul, hP15_c]
      _ ≤ ∑ p ∈ P15, (S p.1 ∩ S p.2).card := Finset.sum_le_sum hpt4
      _ = ∑ v : Fin 13, d' v * (d' v - 1) := hdouble
  -- Let W = {v | 4 <= d' v}, k = W.card, SW = sum_{v in W} d' v, M12 = {v | d' v = 1 ∨ d' v = 2}!
  let W : Finset (Fin 13) := Finset.univ.filter fun v => 4 ≤ d' v
  let M12 : Finset (Fin 13) := Finset.univ.filter fun v => d' v = 1 ∨ d' v = 2
  set k := W.card; set SW := ∑ v ∈ W, d' v; set m := M12.card
  -- Key identity: for every v with d' v <= 5:
  --   d'(v)*(d'(v)-1) + 2*1_{v in M12} <= 2*d'(v) + (if v in W then 6*d'(v) - 20 else 0)!
  have hkey_pt : ∀ v : Fin 13,
      d' v * (d' v - 1) + (if v ∈ M12 then 2 else 0) = 2 * d' v + (if v ∈ W then 6 * d' v - 20 else 0) := by
    intro v; have h5 := hd'_le5 v
    have hc : d' v = 0 ∨ d' v = 1 ∨ d' v = 2 ∨ d' v = 3 ∨ d' v = 4 ∨ d' v = 5 := by omega
    rcases hc with h | h | h | h | h | h <;> simp [W, M12, h]
  have hsum_key : ∑ v : Fin 13, d' v * (d' v - 1) + 2 * m = 2 * 30 + (6 * SW - 20 * k) := by
    have h1 : ∑ v : Fin 13, (d' v * (d' v - 1) + if v ∈ M12 then 2 else 0) =
        ∑ v : Fin 13, (2 * d' v + if v ∈ W then 6 * d' v - 20 else 0) := Finset.sum_congr rfl fun v _ => hkey_pt v
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d'] at h1
    have hm_eq : ∑ v : Fin 13, (if v ∈ M12 then 2 else 0) = 2 * m := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      have hfm : (Finset.univ.filter fun v : Fin 13 => v ∈ M12) = M12 := by ext v; simp
      rw [hfm]
    have hW_eq : ∑ v : Fin 13, (if v ∈ W then 6 * d' v - 20 else 0) = 6 * SW - 20 * k := by
      rw [← Finset.sum_filter]
      have hfw : Finset.univ.filter (fun v : Fin 13 => v ∈ W) = W := by ext v; simp
      rw [hfw]
      have hge20 : ∀ v ∈ W, 20 ≤ 6 * d' v := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
      have hadd : ∑ v ∈ W, (6 * d' v - 20) + ∑ _v ∈ W, 20 = ∑ v ∈ W, 6 * d' v := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hge20 v hv)
      rw [Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.mul_sum] at hadd
      change ∑ v ∈ W, (6 * d' v - 20) = 6 * SW - 20 * k
      omega
    rw [hm_eq, hW_eq] at h1; exact h1
  have hSW_ge4k : 4 * k ≤ SW := by
    calc 4 * k = ∑ _v ∈ W, 4 := by simp [k, mul_comm]
      _ ≤ ∑ v ∈ W, d' v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  have hSW_le5k : SW ≤ 5 * k := by
    calc SW = ∑ v ∈ W, d' v := rfl
      _ ≤ ∑ _v ∈ W, 5 := Finset.sum_le_sum fun v _ => hd'_le5 v
      _ = 5 * k := by simp [k, mul_comm]
  have hSW_ge_eq : 20 + 2 * m ≤ 6 * SW - 20 * k := by omega
  -- Apply linear_sum_inter_2x_le and linear_sum_inter_4x_le to L' (card 10) and R = W!
  have hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb => hlin a (hL'sub ha) b (hL'sub hb)
  have h2x := linear_sum_inter_2x_le hlin' W
  have h4x := linear_sum_inter_4x_le hlin' W
  have hSW_eq : ∑ v ∈ W, (L'.filter fun b => v ∈ b).card = SW := Finset.sum_congr rfl fun v _ => (hd'_eq v).symm
  rw [hSW_eq, hL'card] at h2x h4x
  change 2 * SW ≤ 2 * 10 + k * (k - 1) at h2x
  change 4 * SW ≤ 6 * 10 + k * (k - 1) at h4x
  -- At least 11 vertices have d' v >= 1 (since Fin 13 \ S 0 has 10 verts and S 0 meets S 5)!
  have hnz_ge11 : 11 ≤ (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v).card := by
    obtain ⟨p, hp⟩ := hinter0 ⟨5, by decide⟩ (by decide)
    have hsub : insert p (Finset.univ \ S ⟨0, by decide⟩) ⊆ Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvU
      · exact Finset.card_pos.mpr ⟨⟨5, by decide⟩, Finset.mem_filter.mpr ⟨by decide, (Finset.mem_inter.mp hp).2⟩⟩
      · have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
        obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_univ v)
        have hne0 : c3 ⟨b, hbL3⟩ ≠ ⟨0, by decide⟩ := fun h0 =>
          (Finset.mem_sdiff.mp hvU).2 (Finset.mem_biUnion.mpr ⟨⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h0⟩, hvb⟩)
        exact Finset.card_pos.mpr ⟨c3 ⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩,
          Finset.mem_biUnion.mpr ⟨⟨b, hbL3⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hvb⟩⟩⟩
    have hpnot : p ∉ Finset.univ \ S ⟨0, by decide⟩ := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hp).1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpnot, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs0] at h1
    exact h1
  -- When m = 0, every v ∉ W has d' v ∈ {0, 3}, so 3 ∣ (30 - SW)!
  have hm0_div3 : m = 0 → 3 ∣ (30 - SW) := by
    intro hm0
    have hrem_eq : 30 - SW = ∑ v ∈ Finset.univ \ W, d' v := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ W) (f := d')
      rw [hsum_d'] at hsp; change 30 - SW = _; omega
    rw [hrem_eq]
    refine Finset.dvd_sum fun v hv => ?_
    have hlt4 : d' v < 4 := by have := (Finset.mem_sdiff.mp hv).2; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
    have hnot12 : ¬ (d' v = 1 ∨ d' v = 2) := fun h12 => by
      have : 0 < m := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h12⟩⟩
      omega
    have : d' v = 0 ∨ d' v = 3 := by omega
    rcases this with h0 | h3
    · simp [h0]
    · simp [h3]
  -- Also 30 - SW >= 11 - k (each of the >= 11 - k nonzero verts outside W contributes >= 1)!
  have hrem_ge : 11 - k ≤ 30 - SW := by
    have hsub : (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W ⊆ Finset.univ \ W := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    have hrem_eq : 30 - SW = ∑ v ∈ Finset.univ \ W, d' v := by
      have hsp := Finset.sum_sdiff (Finset.subset_univ W) (f := d'); rw [hsum_d'] at hsp; omega
    have h1 : ((Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W).card ≤ 30 - SW := by
      rw [hrem_eq]
      calc ((Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W).card
          = ∑ _v ∈ (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W, 1 := by simp
        _ ≤ ∑ v ∈ (Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W, d' v :=
            Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
        _ ≤ ∑ v ∈ Finset.univ \ W, d' v := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have h2 : ((Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v) \ W).card ≥ 11 - k := by
      rw [Finset.card_sdiff]
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := W) (s₂ := Finset.univ.filter fun v : Fin 13 => 1 ≤ d' v))
      omega
    omega
  -- Now finish all k ∈ 0..13!
  have hSW_le30 : SW ≤ 30 := by
    rw [← hsum_d']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) (fun _ _ _ => Nat.zero_le _)
  have hk_le6 : k ≤ 6 := by omega
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with hk | hk | hk | hk | hk | hk | hk
  · rw [hk] at hSW_le5k hSW_ge_eq; omega
  · rw [hk] at hSW_le5k hSW_ge_eq; omega
  · rw [hk] at hSW_le5k hSW_ge4k hSW_ge_eq
    have hSW10 : SW = 10 := by omega
    have hm0 : m = 0 := by omega
    have hd3 := hm0_div3 hm0; rw [hSW10] at hd3; omega
  · rw [hk] at h2x hSW_ge_eq; omega
  · rw [hk] at h2x hSW_ge_eq; omega
  · rw [hk] at h2x hSW_ge4k hSW_ge_eq
    have hSW20 : SW = 20 := by omega
    have hm0 : m = 0 := by omega
    have hd3 := hm0_div3 hm0; rw [hSW20] at hd3; omega
  · rw [hk] at h4x hSW_ge4k; omega

/-- Case B helper for `(3, 6, 6, 6, 6, 6)`: if `S_0` has `>= 2` vertices of `L3`-degree 1,
then the 3rd vertex `p ∈ S_0` lies in a triple of every color `1..5`, covering all 10 vertices of `U_0`. -/
lemma caseB_all_U0_hit_S0
    {L3 : Finset (Finset (Fin 13))} {c3 : L3 → Fin 6}
    (hc3 : IsProper6 L3 c3)
    (hall3 : ∀ b ∈ L3, b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hs0 : (colorSupp L3 c3 ⟨0, by decide⟩).card = 3)
    (hinter0 : ∀ j : Fin 6, 1 ≤ j.1 → (colorSupp L3 c3 ⟨0, by decide⟩ ∩ colorSupp L3 c3 j).Nonempty)
    (hge2 : 2 ≤ ((colorSupp L3 c3 ⟨0, by decide⟩).filter fun v => (L3.filter fun b => v ∈ b).card = 1).card) :
    ∀ u ∈ Finset.univ \ colorSupp L3 c3 ⟨0, by decide⟩,
      ∃ X : L3, 1 ≤ (c3 X).1 ∧ u ∈ X.1 ∧ (X.1 ∩ colorSupp L3 c3 ⟨0, by decide⟩).Nonempty := by
  set S0 := colorSupp L3 c3 ⟨0, by decide⟩
  set N10 := S0.filter fun v => (L3.filter fun b => v ∈ b).card = 1
  -- Every v ∈ S0 has a block of color 0; so if v ∈ N10, v lies in NO block of color != 0!
  have hN10_not : ∀ v ∈ N10, ∀ j : Fin 6, 1 ≤ j.1 → v ∉ colorSupp L3 c3 j := by
    intro v hv j hj hvj
    obtain ⟨X0, hX0f, hvX0⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hv).1
    obtain ⟨Xj, hXjf, hvXj⟩ := Finset.mem_biUnion.mp hvj
    have hXne : X0.1 ≠ Xj.1 := fun h => by
      have heq : X0 = Xj := Subtype.ext h
      have h0 := (Finset.mem_filter.mp hX0f).2; have hj' := (Finset.mem_filter.mp hXjf).2
      rw [heq, hj'] at h0; have := congrArg Fin.val h0; simp at this; omega
    have h2 : 2 ≤ (L3.filter fun b => v ∈ b).card := (Finset.card_pair hXne).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨X0.2, hvX0⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Xj.2, hvXj⟩)⟩)
    have h1 := (Finset.mem_filter.mp hv).2; omega
  -- Pick p ∈ S0 ∩ S 5; then p ∉ N10, so S0 \ N10 = {p}!
  obtain ⟨p, hp⟩ := hinter0 ⟨5, by decide⟩ (by decide)
  have hpS0 := (Finset.mem_inter.mp hp).1; have hpS5 := (Finset.mem_inter.mp hp).2
  have hpnotN10 : p ∉ N10 := fun h => hN10_not p h ⟨5, by decide⟩ (by decide) hpS5
  have hS0_sub : S0 ⊆ insert p N10 := by
    have hle : N10.card ≤ 2 := by
      have hsub : N10 ⊆ S0.erase p := fun v hv => Finset.mem_erase.mpr ⟨fun h => hpnotN10 (h ▸ hv), (Finset.mem_filter.mp hv).1⟩
      have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS0, hs0] at this; exact this
    have heq : insert p N10 = S0 := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hpS0 (Finset.filter_subset _ S0))
      (by rw [Finset.card_insert_of_notMem hpnotN10, hs0]; omega)
    exact heq.symm.subset
  -- Therefore p lies in colorSupp L3 c3 j for EVERY j ∈ {1..5}!
  have hp_in_all : ∀ j : Fin 6, 1 ≤ j.1 → ∃ X : L3, c3 X = j ∧ p ∈ X.1 := by
    intro j hj
    obtain ⟨q, hq⟩ := hinter0 j hj
    have hqS0 := (Finset.mem_inter.mp hq).1; have hqSj := (Finset.mem_inter.mp hq).2
    have hqp : q = p := by
      rcases Finset.mem_insert.mp (hS0_sub hqS0) with rfl | hqN
      · rfl
      · exact (hN10_not q hqN j hj hqSj).elim
    obtain ⟨X, hXf, hqX⟩ := Finset.mem_biUnion.mp hqSj
    exact ⟨X, (Finset.mem_filter.mp hXf).2, hqp ▸ hqX⟩
  -- Pick one block X_j for each j ∈ I15 = univ.erase 0; their (X_j.erase p) are 5 disjoint 2-sets in U0 (card 10)!
  let I15 : Finset (Fin 6) := Finset.univ.erase ⟨0, by decide⟩
  let blk : Fin 6 → Finset (Fin 13) := fun j => if h : 1 ≤ j.1 then (hp_in_all j h).choose.1 else ∅
  have hblk_prop : ∀ j ∈ I15, ∃ X : L3, blk j = X.1 ∧ c3 X = j ∧ p ∈ X.1 := fun j hj => by
    have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp hj).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
    refine ⟨(hp_in_all j hj1).choose, by simp [blk, hj1], (hp_in_all j hj1).choose_spec⟩
  have hpw : (I15 : Set (Fin 6)).PairwiseDisjoint (fun j => (blk j).erase p) := by
    intro j1 h1 j2 h2 hne; change Disjoint ((blk j1).erase p) ((blk j2).erase p)
    obtain ⟨X1, hX1e, hX1c, hp1⟩ := hblk_prop j1 h1
    obtain ⟨X2, hX2e, hX2c, hp2⟩ := hblk_prop j2 h2
    have hXne : X1.1 ≠ X2.1 := fun h => hne (hX1c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hX2c))
    rw [hX1e, hX2e, Finset.disjoint_left]; intro z hz1 hz2
    have hsub : ({z, p} : Finset (Fin 13)) ⊆ X1.1 ∩ X2.1 := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩,
       Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hp1, hp2⟩)⟩
    have h2c : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair (Finset.mem_erase.mp hz1).1).symm ▸ Finset.card_le_card hsub
    have := hlin X1.1 X1.2 X2.1 X2.2 hXne; omega
  have hsubU0 : I15.biUnion (fun j => (blk j).erase p) ⊆ Finset.univ \ S0 := by
    intro u hu
    obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨X, hXe, hXc, hpX⟩ := hblk_prop j hj
    rw [hXe] at huj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huS0 => ?_⟩
    have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp hj).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
    rcases Finset.mem_insert.mp (hS0_sub huS0) with rfl | huN
    · exact (Finset.mem_erase.mp huj).1 rfl
    · exact hN10_not u huN j hj1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXc⟩, (Finset.mem_erase.mp huj).2⟩)
  have hbi_card : (I15.biUnion fun j => (blk j).erase p).card = 10 := by
    rw [Finset.card_biUnion hpw]
    calc ∑ j ∈ I15, ((blk j).erase p).card = ∑ _j ∈ I15, 2 := Finset.sum_congr rfl fun j hj => by
          obtain ⟨X, hXe, _, hpX⟩ := hblk_prop j hj
          rw [hXe, Finset.card_erase_of_mem hpX, hall3 X.1 X.2]
      _ = 10 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hbi_eq : I15.biUnion (fun j => (blk j).erase p) = Finset.univ \ S0 :=
    Finset.eq_of_subset_of_card_le hsubU0
      (by rw [hbi_card, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs0])
  intro u hu
  obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp (hbi_eq.symm ▸ hu)
  obtain ⟨X, hXe, hXc, hpX⟩ := hblk_prop j hj
  have hj1 : 1 ≤ j.1 := by have h := (Finset.mem_erase.mp hj).1; have : j.1 ≠ 0 := fun h0 => h (Fin.ext h0); omega
  exact ⟨X, hXc.symm ▸ hj1, (Finset.mem_erase.mp (hXe ▸ huj)).2, ⟨p, Finset.mem_inter.mpr ⟨hpX, hpS0⟩⟩⟩

/- ## Section 5: Unified-slack matching step engine (`c = 5, 4, 3, 2, 1, 0`) -/

/-- Convert a matching involution `f` on `U` into a Finset of pairwise disjoint 2-element edges in `G_edges`. -/
private lemma matchFn_to_edges
    {U : Finset (Fin 13)} {G_edges : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ G_edges, e.card = 2)
    (G : SimpleGraph U)
    (hGadj : ∀ x y : U, G.Adj x y → ({x.1, y.1} : Finset (Fin 13)) ∈ G_edges)
    (f : U → Option U) (hf : IsMatchFn G f) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ G_edges ∧
      (∀ e ∈ M, e ⊆ U) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ x : U, (∃ e ∈ M, x.1 ∈ e) ↔ (f x).isSome) := by
  let M : Finset (Finset (Fin 13)) :=
    (Finset.univ.filter fun x : U => (f x).isSome).image fun x =>
      if h : (f x).isSome then {x.1, (Option.get (f x) h).1} else ∅
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp he
    have hs : (f x).isSome := (Finset.mem_filter.mp hxf).2
    rw [dif_pos hs]
    exact hGadj x (Option.get (f x) hs) (hf x _ (Option.some_get hs).symm).1
  · intro e he
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp he
    have hs : (f x).isSome := (Finset.mem_filter.mp hxf).2
    rw [dif_pos hs]
    exact Finset.insert_subset_iff.mpr ⟨x.2, Finset.singleton_subset_iff.mpr (Option.get (f x) hs).2⟩
  · intro e1 h1 e2 h2 hne
    obtain ⟨x1, hx1f, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨x2, hx2f, rfl⟩ := Finset.mem_image.mp h2
    have hs1 : (f x1).isSome := (Finset.mem_filter.mp hx1f).2
    have hs2 : (f x2).isSome := (Finset.mem_filter.mp hx2f).2
    rw [dif_pos hs1, dif_pos hs2] at hne ⊢
    set y1 := Option.get (f x1) hs1; set y2 := Option.get (f x2) hs2
    have hfx1 : f x1 = some y1 := (Option.some_get hs1).symm
    have hfy1 : f y1 = some x1 := (hf x1 y1 hfx1).2
    have hfx2 : f x2 = some y2 := (Option.some_get hs2).symm
    have hfy2 : f y2 = some x2 := (hf x2 y2 hfx2).2
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    apply hne
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · have h12 : x1 = x2 := Subtype.ext h; subst h12
      have hy : y1 = y2 := Option.some.inj (hfx1.symm.trans hfx2); rw [hy]
    · have h12 : x1 = y2 := Subtype.ext h
      have hy : y1 = x2 := Option.some.inj (hfx1.symm.trans (h12 ▸ hfy2)); rw [h12, hy, Finset.pair_comm]
    · have h12 : y1 = x2 := Subtype.ext h
      have hy : x1 = y2 := Option.some.inj (hfy1.symm.trans (h12 ▸ hfx2)); rw [h12, hy, Finset.pair_comm]
    · have hy : y1 = y2 := Subtype.ext h
      have h12 : x1 = x2 := Option.some.inj (hfy1.symm.trans (hy ▸ hfy2)); rw [h12, hy]
  · intro x; constructor
    · rintro ⟨e, heM, hxe⟩
      obtain ⟨u, huf, rfl⟩ := Finset.mem_image.mp heM
      have hs : (f u).isSome := (Finset.mem_filter.mp huf).2
      rw [dif_pos hs] at hxe
      set y := Option.get (f u) hs
      rcases Finset.mem_insert.mp hxe with h1 | h2
      · have : x = u := Subtype.ext h1; exact this ▸ hs
      · have : x = y := Subtype.ext (Finset.mem_singleton.mp h2)
        rw [this, (hf u y (Option.some_get hs).symm).2]; rfl
    · intro hs
      exact ⟨{x.1, (Option.get (f x) hs).1},
        Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hs⟩, by simp [hs]⟩,
        Finset.mem_insert_self _ _⟩

set_option maxHeartbeats 800000 in
/-- Master degree bound inside `G_rem[U_c]` from unified slack `u_slack(c, v) = 7 + rem(c, v) - deg(v)`. -/
lemma deg_induced_ge_of_uslack
    {L L3 L2 : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_sub : L3 ⊆ L) (hL3_ge3 : ∀ b ∈ L3, 3 ≤ b.card)
    (hL2_sub : L2 ⊆ L) (hL2_2 : ∀ e ∈ L2, e.card = 2)
    {c3 : L3 → Fin 6}
    (hc3 : IsProper6 L3 c3)
    (hs_mono : ∀ i j : Fin 6, i ≤ j → (colorSupp L3 c3 i).card ≤ (colorSupp L3 c3 j).card)
    (hinter : ∀ X : L3, ∀ j : Fin 6, j ≠ c3 X →
      (colorSupp L3 c3 (c3 X)).card ≤ (colorSupp L3 c3 j).card + 2 →
      (X.1 ∩ colorSupp L3 c3 j).Nonempty)
    (G_rem : Finset (Finset (Fin 13)))
    (hGrem_sub : G_rem ⊆ L2)
    (c : Fin 6)
    (v : Fin 13) (hvU : v ∈ Finset.univ \ colorSupp L3 c3 c)
    (bonus : ℕ)
    (hbonus : bonus ≤ (L3.attach.filter fun X =>
      c < c3 X ∧ v ∈ X.1 ∧ (X.1 ∩ colorSupp L3 c3 c).Nonempty).card) :
    let S := colorSupp L3 c3
    let U := Finset.univ \ S c
    let G : SimpleGraph ↑U := {
      Adj := fun x y : ↑U => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
      symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
    }
    let rem := (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ S j).card
    let deg := (G_rem.filter fun e => v ∈ e).card
    (deg : ℤ) - ((S c).card : ℤ) + ((c.1 + 1 - rem : ℕ) : ℤ) + (bonus : ℤ) ≤
      ((G.neighborFinset ⟨v, hvU⟩).card : ℤ) := by
  intro S U G rem deg
  have hvnotSc : v ∉ S c := (Finset.mem_sdiff.mp hvU).2
  -- Split G_rem edges at v into those with other endpoint in U vs those with other endpoint in S c!
  let N_U := (G_rem.filter fun e => v ∈ e).filter fun e => e ⊆ U
  let N_S := (G_rem.filter fun e => v ∈ e).filter fun e => ¬ e ⊆ U
  have hsplit_deg : N_U.card + N_S.card = deg := Finset.card_filter_add_card_filter_not _
  have hNU_eq : N_U.card = (G.neighborFinset ⟨v, hvU⟩).card := by
    refine Finset.card_bij (fun e he =>
      have he1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have he2 : e.card = 2 := hL2_2 e (hGrem_sub he1.1)
      have hpos : 0 < (e.erase v).card := by rw [Finset.card_erase_of_mem he1.2, he2]; decide
      ⟨(Finset.card_pos.mp hpos).choose, (Finset.mem_filter.mp he).2 (Finset.mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).2⟩) ?_ ?_ ?_
    · intro e he
      have he1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      have he2 : e.card = 2 := hL2_2 e (hGrem_sub he1.1)
      have hpos : 0 < (e.erase v).card := by rw [Finset.card_erase_of_mem he1.2, he2]; decide
      set w := (Finset.card_pos.mp hpos).choose
      have hw_ne : w ≠ v := (Finset.mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).1
      have hw_in : w ∈ e := (Finset.mem_erase.mp (Finset.card_pos.mp hpos).choose_spec).2
      have heq : ({v, w} : Finset (Fin 13)) = e := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨he1.2, Finset.singleton_subset_iff.mpr hw_in⟩)
        (by rw [Finset.card_pair hw_ne.symm, he2])
      exact (SimpleGraph.mem_neighborFinset G ⟨v, hvU⟩ _).mpr ⟨fun h => hw_ne.symm (congrArg Subtype.val h), heq.symm ▸ he1.1⟩
    · intro e1 h1 e2 h2 heq
      have h1a := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
      have h2a := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
      have h1c : e1.card = 2 := hL2_2 e1 (hGrem_sub h1a.1)
      have h2c : e2.card = 2 := hL2_2 e2 (hGrem_sub h2a.1)
      have hp1 : 0 < (e1.erase v).card := by rw [Finset.card_erase_of_mem h1a.2, h1c]; decide
      have hp2 : 0 < (e2.erase v).card := by rw [Finset.card_erase_of_mem h2a.2, h2c]; decide
      have hweq : (Finset.card_pos.mp hp1).choose = (Finset.card_pos.mp hp2).choose := congrArg Subtype.val heq
      have he1 : ({v, (Finset.card_pos.mp hp1).choose} : Finset (Fin 13)) = e1 := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h1a.2, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp (Finset.card_pos.mp hp1).choose_spec).2⟩)
        (by rw [Finset.card_pair (Finset.mem_erase.mp (Finset.card_pos.mp hp1).choose_spec).1.symm, h1c])
      have he2 : ({v, (Finset.card_pos.mp hp2).choose} : Finset (Fin 13)) = e2 := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨h2a.2, Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp (Finset.card_pos.mp hp2).choose_spec).2⟩)
        (by rw [Finset.card_pair (Finset.mem_erase.mp (Finset.card_pos.mp hp2).choose_spec).1.symm, h2c])
      rw [← he1, ← he2, hweq]
    · intro y hy
      obtain ⟨hne, hmem⟩ := (SimpleGraph.mem_neighborFinset G ⟨v, hvU⟩ y).mp hy
      have hne' : v ≠ y.1 := fun h => hne (Subtype.ext h)
      have he_in : ({v, y.1} : Finset (Fin 13)) ∈ N_U := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hmem, Finset.mem_insert_self _ _⟩,
         Finset.insert_subset_iff.mpr ⟨hvU, Finset.singleton_subset_iff.mpr y.2⟩⟩
      refine ⟨{v, y.1}, he_in, ?_⟩
      apply Subtype.ext; dsimp only
      have h1 := (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_insert_self v {y.1}), Finset.card_pair hne']; decide : 0 < (({v, y.1} : Finset (Fin 13)).erase v).card)).choose_spec
      have h2 := Finset.mem_erase.mp h1
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp h2.2).resolve_left h2.1)
  -- Bound N_S.card + (c.1 + 1 - rem) + bonus <= (S c).card!
  -- Every e ∈ N_S hits S c in a unique vertex u ∈ S c (distinct across N_S);
  -- every block X ∈ L3 through v with (X ∩ S c).Nonempty covers >= 1 vertex of S c (disjoint across blocks and disjoint from N_S-endpoints)!
  let Sc_from_NS : Finset (Fin 13) := N_S.biUnion fun e => e ∩ S c
  let Hits : Finset L3 := L3.attach.filter fun X => v ∈ X.1 ∧ (X.1 ∩ S c).Nonempty
  let Sc_from_L3 : Finset (Fin 13) := Hits.biUnion fun X => X.1 ∩ S c
  have hNS_card_eq : Sc_from_NS.card = N_S.card := by
    have hpw : (N_S : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ S c) := by
      intro e1 h1 e2 h2 hne; change Disjoint (e1 ∩ S c) (e2 ∩ S c)
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwv : w ≠ v := fun h => hvnotSc (h ▸ (Finset.mem_inter.mp hw1).2)
      have hv1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hv2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have h2c : 2 ≤ (e1 ∩ e2).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv1, hv2⟩)⟩)
      have := hlin e1 (hL2_sub (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1))
        e2 (hL2_sub (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1)) hne
      omega
    rw [Finset.card_biUnion hpw]
    calc ∑ e ∈ N_S, (e ∩ S c).card = ∑ _e ∈ N_S, 1 := Finset.sum_congr rfl fun e he => by
          have he1 := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
          have he2 : e.card = 2 := hL2_2 e (hGrem_sub he1.1)
          have hnotU := (Finset.mem_filter.mp he).2
          obtain ⟨w, hwe, hwnotU⟩ := Finset.not_subset.mp hnotU
          have hwSc : w ∈ S c := by by_contra h; exact hwnotU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩)
          have hwv : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
          have heq : e = {v, w} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨he1.2, Finset.singleton_subset_iff.mpr hwe⟩) (by rw [Finset.card_pair hwv.symm, he2])).symm
          have hi : e ∩ S c = {w} := by
            ext z; rw [heq]; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hz, hzS⟩ => hz.resolve_left (fun h => hvnotSc (h ▸ hzS)), fun h => ⟨Or.inr h, h ▸ hwSc⟩⟩
          rw [hi, Finset.card_singleton]
      _ = N_S.card := by simp
  have hL3_card_ge : Hits.card ≤ Sc_from_L3.card := by
    have hpw : (Hits : Set L3).PairwiseDisjoint (fun X => X.1 ∩ S c) := by
      intro X1 h1 X2 h2 hne; change Disjoint (X1.1 ∩ S c) (X2.1 ∩ S c)
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwv : w ≠ v := fun h => hvnotSc (h ▸ (Finset.mem_inter.mp hw1).2)
      have hv1 := (Finset.mem_filter.mp h1).2.1; have hv2 := (Finset.mem_filter.mp h2).2.1
      have h2c : 2 ≤ (X1.1 ∩ X2.1).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hv1, hv2⟩)⟩)
      have := hlin X1.1 (hL3_sub X1.2) X2.1 (hL3_sub X2.2) (fun h => hne (Subtype.ext h))
      omega
    rw [Finset.card_biUnion hpw]
    calc Hits.card = ∑ _X ∈ Hits, 1 := by simp
      _ ≤ ∑ X ∈ Hits, (X.1 ∩ S c).card := Finset.sum_le_sum fun X hX => Finset.card_pos.mpr (Finset.mem_filter.mp hX).2.2
  have hdisj_NS_L3 : Disjoint Sc_from_NS Sc_from_L3 := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw1
    obtain ⟨X, hX, hwX⟩ := Finset.mem_biUnion.mp hw2
    have hwv : w ≠ v := fun h => hvnotSc (h ▸ (Finset.mem_inter.mp hwe).2)
    have heL := hL2_sub (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    have he2 := hL2_2 _ (hGrem_sub (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)
    have hXL := hL3_sub X.2; have hX3 := hL3_ge3 X.1 X.2
    have hne : e ≠ X.1 := fun h => by rw [h] at he2; omega
    have h2c : 2 ≤ (e ∩ X.1).card := (Finset.card_pair hwv).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwe).1, (Finset.mem_inter.mp hwX).1⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2, (Finset.mem_filter.mp hX).2.1⟩)⟩)
    have := hlin e heL X.1 hXL hne; omega
  have hSc_ge : N_S.card + Hits.card ≤ (S c).card := by
    have hsub : Sc_from_NS ∪ Sc_from_L3 ⊆ S c := Finset.union_subset
      (fun w hw => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp h).2)
      (fun w hw => by obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hw; exact (Finset.mem_inter.mp h).2)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_NS_L3, hNS_card_eq] at h1; omega
  -- Split Hits into c3 X < c (card = c.1 + 1 - rem!) and c < c3 X (card >= bonus)!
  let Hits_lt := Hits.filter fun X => c3 X < c
  let Hits_gt := Hits.filter fun X => c < c3 X
  have hHits_disj : Disjoint Hits_lt Hits_gt := by
    rw [Finset.disjoint_left]; intro X h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hHits_ge : Hits_lt.card + Hits_gt.card ≤ Hits.card := by
    rw [← Finset.card_union_of_disjoint hHits_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hgt_ge : bonus ≤ Hits_gt.card := by
    refine hbonus.trans (Finset.card_le_card fun X hX => ?_)
    have hX' := Finset.mem_filter.mp hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hX'.2.2.1, hX'.2.2.2⟩, hX'.2.1⟩
  have hlt_eq : Hits_lt.card = c.1 + 1 - rem := by
    let LeC := Finset.univ.filter fun j : Fin 6 => j ≤ c
    let InC := LeC.filter fun j => v ∈ S j
    let OutC := LeC.filter fun j => v ∉ S j
    have hLeC_c : LeC.card = c.1 + 1 := by
      have heq : LeC = (Finset.range (c.1 + 1)).attach.image fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; have := c.2; omega⟩ := by
        ext j; simp only [LeC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.le_def]
        exact ⟨fun hj => ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; dsimp only; have := Finset.mem_range.mp k.2; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
    have hOut_eq : OutC.card = rem := by congr 1; ext j; simp [OutC, LeC, Finset.mem_filter]
    have hcomp : InC.card + OutC.card = LeC.card := Finset.card_filter_add_card_filter_not _
    have hbij : Hits_lt.card = InC.card := by
      refine Finset.card_bij (fun X _ => c3 X) ?_ ?_ ?_
      · intro X hX
        have hX' := Finset.mem_filter.mp hX
        have hlt : c3 X < c := hX'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt⟩,
          Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hX'.1).2.1⟩⟩
      · intro X1 h1 X2 h2 heq
        by_contra hne
        exact hc3 X1 X2 hne ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1⟩⟩ heq
      · intro j hj
        have hj' := Finset.mem_filter.mp hj
        have hjle : j ≤ c := (Finset.mem_filter.mp hj'.1).2
        have hjne : j ≠ c := fun h => hvnotSc (h ▸ hj'.2)
        have hjlt : j < c := lt_of_le_of_ne hjle hjne
        obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp hj'.2
        have hXc : c3 X = j := (Finset.mem_filter.mp hXf).2
        have hmeet : (X.1 ∩ S c).Nonempty := hinter X c (hXc.symm ▸ hjne.symm)
          (by have := hs_mono (c3 X) c (hXc ▸ hjle); omega)
        exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hvX, hmeet⟩, hXc ▸ hjlt⟩, hXc⟩
    omega
  omega

/-- Generic step lemma: given residual edges `G_rem` and color `c`, a matching `M ⊆ G_rem` inside `U_c`
updates `u_slack` cleanly (unchanged on `S c` and matched vertices; drops by `1` on missed `U_c` vertices). -/
private lemma step_deg_update
    {G_rem M : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ G_rem, e.card = 2)
    (hMG : M ⊆ G_rem)
    (hMdisj : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2)
    (v : Fin 13) :
    ((G_rem \ M).filter fun e => v ∈ e).card =
      (G_rem.filter fun e => v ∈ e).card - (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
  have hM_le1 : (M.filter fun e => v ∈ e).card = if ∃ e ∈ M, v ∈ e then 1 else 0 := by
    by_cases h : ∃ e ∈ M, v ∈ e
    · rw [if_pos h]
      obtain ⟨e0, he0M, hve0⟩ := h
      have heq : M.filter (fun e => v ∈ e) = {e0} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨heM, hve⟩ => ?_, fun heq => heq ▸ ⟨he0M, hve0⟩⟩
        by_contra hne; exact Finset.disjoint_left.mp (hMdisj e heM e0 he0M hne) hve hve0
      rw [heq, Finset.card_singleton]
    · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e heM hve; exact h ⟨e, heM, hve⟩
  have hsub : M.filter (fun e => v ∈ e) ⊆ G_rem.filter (fun e => v ∈ e) := Finset.filter_subset_filter _ hMG
  have hfeq : (G_rem \ M).filter (fun e => v ∈ e) = (G_rem.filter fun e => v ∈ e) \ (M.filter fun e => v ∈ e) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  rw [hfeq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hM_le1]

set_option maxHeartbeats 800000 in
/-- One uniform Two-Tier Tutte matching step on `G_rem[U_c]`. -/
lemma step_uniform_two_tier
    {L2 : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ L2, e.card = 2)
    (G_rem : Finset (Finset (Fin 13)))
    (hGsub : G_rem ⊆ L2)
    (S_c : Finset (Fin 13)) (hSc_ge3 : 3 ≤ S_c.card)
    (T_must T_risk : Finset (Fin 13))
    (hTm_sub : T_must ⊆ T_risk) (hTr_sub : T_risk ⊆ Finset.univ \ S_c)
    (Dm Dr : ℕ)
    (hTm_card : T_must.card ≤ c0Val (13 - S_c.card) Dm)
    (hTm_deg : ∀ v ∈ T_must, ∀ hvU : v ∈ Finset.univ \ S_c,
      Dm ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
               symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
               loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card)
    (hTr_deg : ∀ v ∈ T_risk, ∀ hvU : v ∈ Finset.univ \ S_c,
      Dr ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
               symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
               loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ G_rem ∧ (∀ e ∈ M, e ⊆ Finset.univ \ S_c) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ v ∈ T_must, ∃ e ∈ M, v ∈ e) ∧
      (T_risk.filter fun v => ¬ ∃ e ∈ M, v ∈ e).card ≤ dVal (13 - S_c.card) Dr := by
  set U := Finset.univ \ S_c
  have hUcard : Fintype.card U = 13 - S_c.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hUle10 : Fintype.card U ≤ 10 := by omega
  let G : SimpleGraph U := {
    Adj := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem
    symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩
    loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩
  }
  let TmU : Finset U := Finset.univ.filter fun x => x.1 ∈ T_must
  let TrU : Finset U := Finset.univ.filter fun x => x.1 ∈ T_risk
  have hTmU_card : TmU.card = T_must.card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hTr_sub (hTm_sub hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hTrU_card : TrU.card = T_risk.card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hTr_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hmust : ∃ fm : U → Option U, IsMatchFn G fm ∧ (TmU.filter fun v => (fm v).isNone).card = 0 := by
    obtain ⟨fm, hfm, h0⟩ := tutte_uniform_d G TmU Dm 0
      (fun x hx => (hTm_deg x.1 (Finset.mem_filter.mp hx).2 x.2).trans_eq
        (congrArg Finset.card (Finset.ext fun y => by
          simp only [G, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
                 fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
      (fun s r hT hV => by
        rw [hTmU_card] at hT; rw [hUcard] at hV
        have := c0Val_arith (h := 13 - S_c.card) (D := Dm) (by omega) (hT.trans hTm_card) hV
        omega)
    exact ⟨fm, hfm, by omega⟩
  have hrisk : ∃ fr : U → Option U, IsMatchFn G fr ∧ (TrU.filter fun v => (fr v).isNone).card ≤ dVal (13 - S_c.card) Dr :=
    tutte_uniform_d G TrU Dr (dVal (13 - S_c.card) Dr)
      (fun x hx => (hTr_deg x.1 (Finset.mem_filter.mp hx).2 x.2).trans_eq
        (congrArg Finset.card (Finset.ext fun y => by
          simp only [G, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
                 fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
      (fun s r hT hV => by
        rw [hUcard] at hV
        have hT' : r * oddMin Dr s ≤ 13 - S_c.card := hT.trans (by rw [← hUcard]; exact Finset.card_le_univ _)
        exact dVal_arith (h := 13 - S_c.card) (D := Dr) (by omega) hT' hV)
  obtain ⟨f, hf, hf0, hfd⟩ := two_tier_tutte (T_must := TmU) (T_risk := TrU)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTm_sub (Finset.mem_filter.mp hx).2⟩) hmust hrisk
  obtain ⟨M, hMG, hMU, hMdisj, hMiff⟩ := matchFn_to_edges (fun e he => hG2 e (hGsub he)) G (fun _ _ h => h.2) f hf
  refine ⟨M, hMG, hMU, hMdisj, ?_, ?_⟩
  · intro v hv
    have hxU : ⟨v, hTr_sub (hTm_sub hv)⟩ ∈ TmU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hnotNone : ¬ (f ⟨v, hTr_sub (hTm_sub hv)⟩).isNone := by
      intro hnone
      have hpos : 0 < (TmU.filter fun x => (f x).isNone).card := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hxU, hnone⟩⟩
      omega
    have hsome : (f ⟨v, hTr_sub (hTm_sub hv)⟩).isSome := by cases h : f _ <;> simp [h] at hnotNone ⊢
    exact (hMiff ⟨v, hTr_sub (hTm_sub hv)⟩).mpr hsome
  · have hbij : (T_risk.filter fun v => ¬ ∃ e ∈ M, v ∈ e).card = (TrU.filter fun x => (f x).isNone).card := by
      refine Finset.card_bij (fun v hv => ⟨v, hTr_sub (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        have hns : ¬ (f ⟨v, hTr_sub hv'.1⟩).isSome := fun hs => hv'.2 ((hMiff _).mpr hs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩, by cases h : f _ <;> simp [h] at hns ⊢⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        refine ⟨x.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx'.1).2, fun hex => ?_⟩, Subtype.eta x x.2⟩
        have hs := (hMiff x).mp hex; have hx2 := hx'.2; cases h : f x <;> simp [h] at hs hx2
    rw [hbij]; exact hfd

set_option maxHeartbeats 800000 in
/-- One non-uniform `d = 0` Tutte matching step on `G_rem[U_c]`. -/
lemma step_nonunif_d0
    {L2 : Finset (Finset (Fin 13))}
    (hG2 : ∀ e ∈ L2, e.card = 2)
    (G_rem : Finset (Finset (Fin 13)))
    (hGsub : G_rem ⊆ L2)
    (S_c : Finset (Fin 13))
    (T T_lo : Finset (Fin 13)) (hT_sub : T ⊆ Finset.univ \ S_c)
    (D_lo D_hi : ℕ) (hD : D_lo ≤ D_hi)
    (hdeg_lo : ∀ v ∈ T, ∀ hvU : v ∈ Finset.univ \ S_c,
      D_lo ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
                 symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
                 loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card)
    (hdeg_hi : ∀ v ∈ T, v ∉ T_lo → ∀ hvU : v ∈ Finset.univ \ S_c,
      D_hi ≤ (({ Adj := fun x y : ↑(Finset.univ \ S_c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
                 symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
                 loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S_c)).neighborFinset ⟨v, hvU⟩).card)
    (harith : ∀ s r_lo r_hi : ℕ, r_lo * oddMin D_lo s ≤ T_lo.card →
      r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ T.card →
      s + r_lo * oddMin D_lo s + r_hi * oddMin D_hi s ≤ 13 - S_c.card → r_lo + r_hi ≤ s) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ G_rem ∧ (∀ e ∈ M, e ⊆ Finset.univ \ S_c) ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) ∧
      (∀ v ∈ T, ∃ e ∈ M, v ∈ e) := by
  set U := Finset.univ \ S_c
  have hUcard : Fintype.card U = 13 - S_c.card := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  let G : SimpleGraph U := {
    Adj := fun x y => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem
    symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩
    loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩
  }
  let TU : Finset U := Finset.univ.filter fun x => x.1 ∈ T
  let TloU : Finset U := Finset.univ.filter fun x => x.1 ∈ T_lo
  have hTU_c : TU.card = T.card :=
    Finset.card_bij (fun x _ => x.1) (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hT_sub hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  have hTlo_le : TloU.card ≤ T_lo.card :=
    Finset.card_le_card_of_injOn (fun x => x.1) (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) (fun _ _ _ _ h => Subtype.ext h)
  obtain ⟨f, hf, h0⟩ := tutte_nonuniform_d0 G TU TloU D_lo D_hi hD
    (fun x hx => (hdeg_lo x.1 (Finset.mem_filter.mp hx).2 x.2).trans_eq
      (congrArg Finset.card (Finset.ext fun y => by
        simp only [G, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
               fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
    (fun x hx hxnot => (hdeg_hi x.1 (Finset.mem_filter.mp hx).2 (fun h => hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) x.2).trans_eq
      (congrArg Finset.card (Finset.ext fun y => by
        simp only [G, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩,
               fun ⟨hn, he⟩ => ⟨fun h => hn (Subtype.ext (congrArg Subtype.val h)), he⟩⟩)))
    (fun s r_lo r_hi hlo hT hV => harith s r_lo r_hi (hlo.trans hTlo_le) (hTU_c ▸ hT) (hUcard ▸ hV))
  obtain ⟨M, hMG, hMU, hMdisj, hMiff⟩ := matchFn_to_edges (fun e he => hG2 e (hGsub he)) G (fun _ _ h => h.2) f hf
  refine ⟨M, hMG, hMU, hMdisj, fun v hv => ?_⟩
  have hxU : ⟨v, hT_sub hv⟩ ∈ TU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hnotNone : ¬ (f ⟨v, hT_sub hv⟩).isNone := by
    intro hnone
    have hpos : 0 < (TU.filter fun x => (f x).isNone).card := Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hxU, hnone⟩⟩
    omega
  have hsome : (f ⟨v, hT_sub hv⟩).isSome := by cases h : f _ <;> simp [h] at hnotNone ⊢
  exact (hMiff ⟨v, hT_sub hv⟩).mpr hsome

/-- Initial unified slack `7 + rem(5, v) - deg_L2(v) >= 2`, and `= 2` implies `d3(v) = 1`. -/
private lemma uslack_init
    {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    {c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6}
    (hc3 : IsProper6 (L.filter fun b => 3 ≤ b.card) c3)
    (v : Fin 13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let L2 := L.filter fun e => e.card = 2
    let S := colorSupp L3 c3
    let rem5 := (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨5, by decide⟩ ∧ v ∉ S j).card
    let deg0 := (L2.filter fun e => v ∈ e).card
    2 ≤ (7 : ℤ) + (rem5 : ℤ) - (deg0 : ℤ) ∧
    ((7 : ℤ) + (rem5 : ℤ) - (deg0 : ℤ) = 2 → (L3.filter fun b => v ∈ b).card = 1) := by
  intro L3 L2 S rem5 deg0
  have hdeg_eq := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  change deg0 + ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 1) = 12 at hdeg_eq
  have hrem_comp : rem5 + (Finset.univ.filter fun j : Fin 6 => v ∈ S j).card = 6 := by
    have heq : Finset.univ.filter (fun j : Fin 6 => j ≤ ⟨5, by decide⟩ ∧ v ∉ S j) =
        Finset.univ.filter fun j : Fin 6 => ¬ (v ∈ S j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      have hj : j.1 ≤ 5 := Nat.le_of_lt_succ j.2
      exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6))) (p := fun j => v ∈ S j)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    dsimp only [rem5]; rw [heq]; omega
  have hd3_eq : (Finset.univ.filter fun j : Fin 6 => v ∈ S j).card = (L3.filter fun b => v ∈ b).card := by
    symm
    refine Finset.card_bij (fun b hb => c3 ⟨b, (Finset.mem_filter.mp hb).1⟩) ?_ ?_ ?_
    · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, (Finset.mem_filter.mp hb).2⟩⟩
    · intro b1 h1 b2 h2 heq; by_contra hne
      exact hc3 ⟨b1, (Finset.mem_filter.mp h1).1⟩ ⟨b2, (Finset.mem_filter.mp h2).1⟩
        (fun h => hne (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩⟩ heq
    · intro j hj; obtain ⟨X, hXf, hvX⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hj).2
      exact ⟨X.1, Finset.mem_filter.mpr ⟨X.2, hvX⟩, (Finset.mem_filter.mp hXf).2⟩
  have hsum_ge : ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 1) =
      (L3.filter fun b => v ∈ b).card + ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) := by
    have h1 : (L3.filter fun b => v ∈ b).card = ∑ _b ∈ L3.filter (fun b => v ∈ b), 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  have hvU : v ∈ L3.biUnion id := by
    have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
    rw [hUeq]; exact Finset.mem_univ v
  have hd3_ge1 : 1 ≤ (L3.filter fun b => v ∈ b).card := by
    obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hvU
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL3, hvb⟩⟩
  have hex_ge : (L3.filter fun b => v ∈ b).card ≤ ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) := by
    calc (L3.filter fun b => v ∈ b).card = ∑ _b ∈ L3.filter (fun b => v ∈ b), 1 := by simp
      _ ≤ ∑ b ∈ L3.filter (fun b => v ∈ b), (b.card - 2) := Finset.sum_le_sum fun b hb => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2; omega
  constructor <;> omega

/-- `rem` decrement from color `c` to `c - 1` (for `1 <= c.1`). -/
private lemma rem_step_eq (S : Fin 6 → Finset (Fin 13)) (c : Fin 6) (hc : 1 ≤ c.1) (v : Fin 13) :
    (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ S j).card =
      (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨c.1 - 1, by omega⟩ ∧ v ∉ S j).card +
      (if v ∉ S c then 1 else 0) := by
  let A := Finset.univ.filter fun j : Fin 6 => j ≤ ⟨c.1 - 1, by omega⟩ ∧ v ∉ S j
  have hcnotA : c ∉ A := by simp only [A, Finset.mem_filter, Fin.le_iff_val_le_val]; omega
  by_cases hv : v ∉ S c
  · rw [if_pos hv]
    have heq : (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ S j) = insert c A := by
      ext j; simp only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, Fin.ext_iff]
      constructor
      · rintro ⟨hjc, hvj⟩
        by_cases h : j.1 = c.1
        · exact Or.inl h
        · exact Or.inr ⟨by omega, hvj⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨by omega, by rw [show j = c from Fin.ext h]; exact hv⟩
        · exact ⟨by omega, h2⟩
    rw [heq, Finset.card_insert_of_notMem hcnotA]
  · rw [if_neg hv, add_zero]
    congr 1; ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    constructor
    · rintro ⟨hjc, hvj⟩
      have hne : j.1 ≠ c.1 := fun h => hv (by rw [← show j = c from Fin.ext h]; exact hvj)
      exact ⟨by omega, hvj⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- Final `rem` at `c = 0`: `rem(0, v) = if v ∉ S 0 then 1 else 0`. -/
private lemma rem_zero_eq (S : Fin 6 → Finset (Fin 13)) (v : Fin 13) :
    (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ S j).card =
      if v ∉ S ⟨0, by decide⟩ then 1 else 0 := by
  by_cases hv : v ∉ S ⟨0, by decide⟩
  · rw [if_pos hv]
    have heq : (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ S j) = {⟨0, by decide⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      change (j.1 ≤ 0 ∧ v ∉ S j) ↔ j.1 = 0
      exact ⟨fun ⟨h, _⟩ => by omega, fun h => ⟨by omega, by rw [show j = ⟨0, by decide⟩ from Fin.ext h]; exact hv⟩⟩
    rw [heq, Finset.card_singleton]
  · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨h0, hvj⟩
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.le_zero.mp (Fin.le_iff_val_le_val.mp h0))
    exact hv (hj0 ▸ hvj)

set_option maxHeartbeats 800000 in
/-- Helper: given 6 edge-disjoint matchings `N : Fin 6 → Finset (Finset (Fin 13))` with `N c ⊆ L2`,
disjoint from `S c`, and residual degree `<= 7` everywhere with `<= 2` vertices of degree `7`,
produce a proper 13-coloring of `L` via `E19H4Core.color_of_match_absorb_fournier`. -/
private lemma finish_coloring_of_matchings
    {L : Finset (Finset (Fin 13))}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6}
    (hc3 : IsProper6 (L.filter fun b => 3 ≤ b.card) c3)
    (N : Fin 6 → Finset (Finset (Fin 13)))
    (hNsub : ∀ c, N c ⊆ L.filter fun e => e.card = 2)
    (hNdisj_S : ∀ c, ∀ e ∈ N c, Disjoint e (colorSupp (L.filter fun b => 3 ≤ b.card) c3 c))
    (hNmatch : ∀ c, ∀ e1 ∈ N c, ∀ e2 ∈ N c, e1 ≠ e2 → Disjoint e1 e2)
    (hdeg7 : ∀ v : Fin 13, (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e).card ≤ 7)
    (hcnt7 : (Finset.univ.filter fun v : Fin 13 =>
      (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e).card = 7).card ≤ 2) :
    ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  have hNL3 : ∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
      e ∈ N (c3 A) → Disjoint A.1 e := fun A e he => by
    rw [Finset.disjoint_left]; intro v hvA hve
    exact Finset.disjoint_left.mp (hNdisj_S (c3 A) e he) hve
      (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, hvA⟩)
  have hinc_eq : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N) =
      (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => v ∈ e) := by
    intro v; ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  refine E19H4Core.color_of_match_absorb_fournier L L Finset.Subset.rfl hsize 6 c3 N hc3 hNmatch hNL3
    (fun v => by rw [hinc_eq v]; have := hdeg7 v; omega) ?_
  intro B hBsub hBne
  have hB_le2 : B.card ≤ 2 := by
    refine (Finset.card_le_card (hBsub.trans ?_)).trans hcnt7
    intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hinc_eq v] at hv; omega
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hsub1 : (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {B} := by
    intro e he
    have he' := Finset.mem_filter.mp he
    have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he'.1).1).2
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le he'.2.2 (by omega))
  exact (Finset.card_le_card hsub1).trans (by simp)

end E19N13H4H2H1

/- ## Section 6: Final assembly (`OMA.solution`) -/

set_option maxHeartbeats 1600000 in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro L hsize hlin hcov h55 _ h11 hle5 hno5 hsupp h6
  open scoped Classical in
  set L3 := L.filter fun b => 3 ≤ b.card
  set L2 := L.filter fun e => e.card = 2
  have hL3_sz : ∀ b ∈ L3, 3 ≤ b.card ∧ b.card ≤ 5 := fun b hb =>
    ⟨(Finset.mem_filter.mp hb).2, hle5 b (Finset.mem_filter.mp hb).1⟩
  have hL2_2 : ∀ e ∈ L2, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  have hcost := E19N13H4H2H1.cost_bound L hsize hlin hcov h55
  obtain ⟨c3, hc3, hs_ge3, hs0, hs_mono, hmc_sum, hinter⟩ :=
    E19N13H4H2H1.exists_sorted_sumSq_max_6col hL3_sz hcost hno5 h6
  -- Helper: run the 6-step sequence for any proper 6-coloring c' sharing the exact same properties!
  -- Wait: for Branch 1 (plain) and Branch 2 ((3,4,6,6,6,6)), we use c3 directly;
  -- for Branch 3 ((3,6,6,6,6,6)), we permute {1..5} so (S 4 ∩ S 1).card <= 3!
  let S := E19N13H4H2H1.colorSupp L3 c3
  let s : Fin 6 → ℕ := fun i => (S i).card
  have hs_le13 : ∀ i : Fin 6, s i ≤ 13 := fun i => (Finset.card_le_univ _).trans (by simp)
  have hmc_6 : 2 + E19N13H4H2H1.minCost (s ⟨1, by decide⟩) + E19N13H4H2H1.minCost (s ⟨2, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨3, by decide⟩) + E19N13H4H2H1.minCost (s ⟨4, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨5, by decide⟩) ≤ 23 := by
    rw [Fin.sum_univ_six] at hmc_sum
    have h0 : E19N13H4H2H1.minCost (s ⟨0, by decide⟩) = 2 := by dsimp only [s, S]; rw [hs0]; rfl
    change E19N13H4H2H1.minCost (s ⟨0, by decide⟩) + E19N13H4H2H1.minCost (s ⟨1, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨2, by decide⟩) + E19N13H4H2H1.minCost (s ⟨3, by decide⟩) +
      E19N13H4H2H1.minCost (s ⟨4, by decide⟩) + E19N13H4H2H1.minCost (s ⟨5, by decide⟩) ≤ 23 at hmc_sum
    omega
  -- Common final step c = 0 (when EVERY v has u_slack(0, v) >= 1, and every v ∈ U 0 gets bonus >= bonus0):
  have hfinish_c0 : ∀ (c' : L3 → Fin 6) (hc' : E19N13H4H2H1.IsProper6 L3 c')
      (hs0' : (E19N13H4H2H1.colorSupp L3 c' ⟨0, by decide⟩).card = 3)
      (hs_mono' : ∀ i j : Fin 6, i ≤ j → (E19N13H4H2H1.colorSupp L3 c' i).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card)
      (hinter' : ∀ X : L3, ∀ j : Fin 6, j ≠ c' X →
        (E19N13H4H2H1.colorSupp L3 c' (c' X)).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card + 2 →
        (X.1 ∩ E19N13H4H2H1.colorSupp L3 c' j).Nonempty)
      (M5 M4 M3 M2 M1 : Finset (Finset (Fin 13)))
      (hM5 : M5 ⊆ L2 ∧ (∀ e ∈ M5, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨5, by decide⟩) ∧ (∀ e1 ∈ M5, ∀ e2 ∈ M5, e1 ≠ e2 → Disjoint e1 e2))
      (hM4 : M4 ⊆ L2 \ M5 ∧ (∀ e ∈ M4, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨4, by decide⟩) ∧ (∀ e1 ∈ M4, ∀ e2 ∈ M4, e1 ≠ e2 → Disjoint e1 e2))
      (hM3 : M3 ⊆ (L2 \ M5) \ M4 ∧ (∀ e ∈ M3, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨3, by decide⟩) ∧ (∀ e1 ∈ M3, ∀ e2 ∈ M3, e1 ≠ e2 → Disjoint e1 e2))
      (hM2 : M2 ⊆ ((L2 \ M5) \ M4) \ M3 ∧ (∀ e ∈ M2, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩) ∧ (∀ e1 ∈ M2, ∀ e2 ∈ M2, e1 ≠ e2 → Disjoint e1 e2))
      (hM1 : M1 ⊆ (((L2 \ M5) \ M4) \ M3) \ M2 ∧ (∀ e ∈ M1, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩) ∧ (∀ e1 ∈ M1, ∀ e2 ∈ M1, e1 ≠ e2 → Disjoint e1 e2)),
      let G5 := ((((L2 \ M5) \ M4) \ M3) \ M2) \ M1
      let S' := E19N13H4H2H1.colorSupp L3 c'
      ∀ (BadS0 : Finset (Fin 13)) (hBadS0_sub : BadS0 ⊆ S' ⟨0, by decide⟩)
      (hS0_ok : ∀ v ∈ S' ⟨0, by decide⟩, (G5.filter fun e => v ∈ e).card ≤ if v ∈ BadS0 then 7 else 6)
      (hU0_ok : ∀ v ∈ Finset.univ \ S' ⟨0, by decide⟩, (G5.filter fun e => v ∈ e).card ≤ 7)
      (bonus0 : ℕ)
      (hbonus0 : ∀ v ∈ Finset.univ \ S' ⟨0, by decide⟩,
        bonus0 ≤ (L3.attach.filter fun X => ⟨0, by decide⟩ < c' X ∧ v ∈ X.1 ∧ (X.1 ∩ S' ⟨0, by decide⟩).Nonempty).card)
      (hcap : BadS0.card + E19N13H4H2H1.dVal 10 (4 + bonus0) ≤ 2),
      ∃ col : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
    intro c' hc' hs0' hs_mono' hinter' M5 M4 M3 M2 M1 hM5 hM4 hM3 hM2 hM1 G5 S' BadS0 hBadS0_sub hS0_ok hU0_ok bonus0 hbonus0 hcap
    have hG5_sub : G5 ⊆ L2 := Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
    let Tr0 := (Finset.univ \ S' ⟨0, by decide⟩).filter fun v => (G5.filter fun e => v ∈ e).card = 7
    have hstep_1 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G5 hG5_sub (S' ⟨0, by decide⟩) (by dsimp only [S']; rw [hs0'])
      ∅ Tr0 (Finset.empty_subset _) (Finset.filter_subset _ _) 0 (4 + bonus0) (by simp [E19N13H4H2H1.c0Val])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun v hv hvU => by
        have hdeg7 : (G5.filter fun e => v ∈ e).card = 7 := (Finset.mem_filter.mp hv).2
        have hrem1 : (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ S' j).card = 1 := by
          rw [E19N13H4H2H1.rem_zero_eq, if_pos (Finset.mem_sdiff.mp hvU).2]
        have hdb := E19N13H4H2H1.deg_induced_ge_of_uslack hlin (Finset.filter_subset _ _) (fun b hb => (hL3_sz b hb).1)
          (Finset.filter_subset _ _) hL2_2 hc' hs_mono' hinter' G5 hG5_sub ⟨0, by decide⟩ v hvU bonus0 (hbonus0 v hvU)
        dsimp only [S'] at hrem1
        change ((G5.filter fun e => v ∈ e).card : ℤ) - ((E19N13H4H2H1.colorSupp L3 c' ⟨0, by decide⟩).card : ℤ) +
          ((0 + 1 - (Finset.univ.filter fun j : Fin 6 => j ≤ ⟨0, by decide⟩ ∧ v ∉ E19N13H4H2H1.colorSupp L3 c' j).card : ℕ) : ℤ) +
          (bonus0 : ℤ) ≤ _ at hdb
        rw [hdeg7, hs0', hrem1] at hdb
        exact Int.ofNat_le.mp (le_trans (by push_cast; omega) hdb))
    obtain ⟨M0, hM0G, hM0U, hM0disj, _, hM0miss⟩ := hstep_1
    let N : Fin 6 → Finset (Finset (Fin 13)) := fun i =>
      match i.1 with | 0 => M0 | 1 => M1 | 2 => M2 | 3 => M3 | 4 => M4 | _ => M5
    have hbi_eq : L2 \ Finset.univ.biUnion N = G5 \ M0 := by
      ext e; simp only [G5, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.val_zero, Fin.val_succ, N]
      simp only [IsEmpty.exists_iff, or_false]; tauto
    have hdeg_end : ∀ v : Fin 13, ((G5 \ M0).filter fun e => v ∈ e).card =
        (G5.filter fun e => v ∈ e).card - if ∃ e ∈ M0, v ∈ e then 1 else 0 := fun v =>
      E19N13H4H2H1.step_deg_update (fun e he => hL2_2 e (hG5_sub he)) hM0G hM0disj v
    refine E19N13H4H2H1.finish_coloring_of_matchings hsize hc' N ?_ ?_ ?_ ?_ ?_
    · intro c; fin_cases c
      · exact hM0G.trans hG5_sub
      · exact hM1.1.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)))
      · exact hM2.1.trans (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
      · exact hM3.1.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
      · exact hM4.1.trans Finset.sdiff_subset
      · exact hM5.1
    · intro c e he; rw [Finset.disjoint_left]; intro v hve hvS
      fin_cases c
      · exact (Finset.mem_sdiff.mp (hM0U e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM1.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM2.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM3.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM4.2.1 e he hve)).2 hvS
      · exact (Finset.mem_sdiff.mp (hM5.2.1 e he hve)).2 hvS
    · intro c; fin_cases c
      · exact hM0disj
      · exact hM1.2.2
      · exact hM2.2.2
      · exact hM3.2.2
      · exact hM4.2.2
      · exact hM5.2.2
    · intro v; rw [hbi_eq, hdeg_end v]
      by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
      · have := hS0_ok v hvS0; split_ifs at this ⊢ <;> omega
      · have := hU0_ok v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS0⟩); omega
    · rw [hbi_eq]
      have hsub : (Finset.univ.filter fun v : Fin 13 => ((G5 \ M0).filter fun e => v ∈ e).card = 7) ⊆
          BadS0 ∪ (Tr0.filter fun v => ¬ ∃ e ∈ M0, v ∈ e) := by
        intro v hv
        have hd7 : ((G5 \ M0).filter fun e => v ∈ e).card = 7 := (Finset.mem_filter.mp hv).2
        rw [hdeg_end v] at hd7
        by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
        · have hok := hS0_ok v hvS0
          by_cases hB : v ∈ BadS0
          · exact Finset.mem_union_left _ hB
          · rw [if_neg hB] at hok; omega
        · have hvU0 : v ∈ Finset.univ \ S' ⟨0, by decide⟩ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS0⟩
          have hok := hU0_ok v hvU0
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvU0, ?_⟩, ?_⟩)
          · split_ifs at hd7 <;> omega
          · intro hex; rw [if_pos hex] at hd7; omega
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hs0'] at hM0miss
      change (Tr0.filter fun v => ¬ ∃ e ∈ M0, v ∈ e).card ≤ E19N13H4H2H1.dVal 10 (4 + bonus0) at hM0miss
      omega
  -- Helper: compute u_slack(c, G_rem, v) = 7 + rem(c, v) - deg(G_rem, v) and update across one step!
  let remF : (L3 → Fin 6) → Fin 6 → Fin 13 → ℕ := fun c' c v =>
    (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ E19N13H4H2H1.colorSupp L3 c' j).card
  let usl : (L3 → Fin 6) → Fin 6 → Finset (Finset (Fin 13)) → Fin 13 → ℤ := fun c' c G_rem v =>
    7 + (remF c' c v : ℤ) - ((G_rem.filter fun e => v ∈ e).card : ℤ)
  have husl_step : ∀ (c' : L3 → Fin 6) (c : Fin 6) (hc : 1 ≤ c.1) (G_rem M : Finset (Finset (Fin 13)))
      (hGsub : G_rem ⊆ L2) (hMG : M ⊆ G_rem) (hMU : ∀ e ∈ M, e ⊆ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c)
      (hMdisj : ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) (v : Fin 13),
      usl c' ⟨c.1 - 1, by omega⟩ (G_rem \ M) v =
        usl c' c G_rem v - (if v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c ∧ ¬ ∃ e ∈ M, v ∈ e then 1 else 0) := by
    intro c' c hc G_rem M hGsub hMG hMU hMdisj v
    dsimp only [usl, remF]
    have hrem := E19N13H4H2H1.rem_step_eq (E19N13H4H2H1.colorSupp L3 c') c hc v
    have hdeg := E19N13H4H2H1.step_deg_update (fun e he => hL2_2 e (hGsub he)) hMG hMdisj v
    by_cases hvSc : v ∈ E19N13H4H2H1.colorSupp L3 c' c
    · have hnotU : ¬ (v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c ∧ ¬ ∃ e ∈ M, v ∈ e) :=
        fun h => (Finset.mem_sdiff.mp h.1).2 hvSc
      have hnom : ¬ ∃ e ∈ M, v ∈ e := fun ⟨e, heM, hve⟩ => (Finset.mem_sdiff.mp (hMU e heM hve)).2 hvSc
      rw [if_neg hnotU]; rw [if_neg hnom] at hdeg; rw [if_neg (by simp [hvSc])] at hrem; omega
    · have hvU : v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvSc⟩
      rw [if_pos hvSc] at hrem
      by_cases hm : ∃ e ∈ M, v ∈ e
      · have hpos : 1 ≤ (G_rem.filter fun e => v ∈ e).card := by
          obtain ⟨e, heM, hve⟩ := hm; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨hMG heM, hve⟩⟩
        rw [if_pos hm] at hdeg; rw [if_neg (by simp [hm])]; omega
      · rw [if_neg hm] at hdeg; rw [if_pos ⟨hvU, hm⟩]; omega
  -- Helper: bound induced degree from usl <= t!
  have hdeg_from_usl : ∀ (c' : L3 → Fin 6) (hc' : E19N13H4H2H1.IsProper6 L3 c')
      (hs_mono' : ∀ i j : Fin 6, i ≤ j → (E19N13H4H2H1.colorSupp L3 c' i).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card)
      (hinter' : ∀ X : L3, ∀ j : Fin 6, j ≠ c' X →
        (E19N13H4H2H1.colorSupp L3 c' (c' X)).card ≤ (E19N13H4H2H1.colorSupp L3 c' j).card + 2 →
        (X.1 ∩ E19N13H4H2H1.colorSupp L3 c' j).Nonempty)
      (G_rem : Finset (Finset (Fin 13))) (hGsub : G_rem ⊆ L2) (c : Fin 6) (v : Fin 13)
      (hvU : v ∈ Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c) (u_ub bonus : ℕ)
      (husl_le : usl c' c G_rem v ≤ (u_ub : ℤ))
      (hbonus : bonus ≤ (L3.attach.filter fun X => c < c' X ∧ v ∈ X.1 ∧ (X.1 ∩ E19N13H4H2H1.colorSupp L3 c' c).Nonempty).card),
      (8 + c.1 + bonus - (E19N13H4H2H1.colorSupp L3 c' c).card - u_ub : ℕ) ≤
        (({ Adj := fun x y : ↑(Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G_rem,
            symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
            loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ E19N13H4H2H1.colorSupp L3 c' c)).neighborFinset ⟨v, hvU⟩).card := by
    intro c' hc' hs_mono' hinter' G_rem hGsub c v hvU u_ub bonus husl_le hbonus
    have hdb := E19N13H4H2H1.deg_induced_ge_of_uslack hlin (Finset.filter_subset _ _) (fun b hb => (hL3_sz b hb).1)
      (Finset.filter_subset _ _) hL2_2 hc' hs_mono' hinter' G_rem hGsub c v hvU bonus hbonus
    change ((G_rem.filter fun e => v ∈ e).card : ℤ) - ((E19N13H4H2H1.colorSupp L3 c' c).card : ℤ) +
      ((c.1 + 1 - remF c' c v : ℕ) : ℤ) + (bonus : ℤ) ≤ _ at hdb
    have hrem_le : remF c' c v ≤ c.1 + 1 := by
      have hsub : (Finset.univ.filter fun j : Fin 6 => j ≤ c ∧ v ∉ E19N13H4H2H1.colorSupp L3 c' j) ⊆
          Finset.univ.filter fun j : Fin 6 => j ≤ c := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1⟩
      have hcard : (Finset.univ.filter fun j : Fin 6 => j ≤ c).card = c.1 + 1 := by
        have heq : (Finset.univ.filter fun j : Fin 6 => j ≤ c) =
            (Finset.range (c.1 + 1)).attach.image fun k => ⟨k.1, by have := Finset.mem_range.mp k.2; have := c.2; omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.le_def]
          exact ⟨fun hj => ⟨⟨j.1, Finset.mem_range.mpr (by omega)⟩, rfl⟩, fun ⟨k, hk⟩ => by rw [← hk]; dsimp only; have := Finset.mem_range.mp k.2; omega⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
    dsimp only [usl] at husl_le
    by_cases hpos : (E19N13H4H2H1.colorSupp L3 c' c).card + u_ub ≤ 8 + c.1 + bonus
    · exact Int.ofNat_le.mp (le_trans (by omega) hdb)
    · have hz : 8 + c.1 + bonus - (E19N13H4H2H1.colorSupp L3 c' c).card - u_ub = 0 := by omega
      rw [hz]; exact Nat.zero_le _
  -- Split into the 3 cases: (3,4,6,6,6,6), (3,6,6,6,6,6), or plain (58/60)!
  by_cases hSp1 : s ⟨1, by decide⟩ = 4 ∧ s ⟨2, by decide⟩ = 6 ∧ s ⟨3, by decide⟩ = 6 ∧ s ⟨4, by decide⟩ = 6 ∧ s ⟨5, by decide⟩ = 6
  · -- Branch 2: s = (3, 4, 6, 6, 6, 6)!
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hSp1
    -- Prove L3.card = 10 and S_tot = 31 -> 4 * (31 - 7) = 96 > 6 * 10 + 30 = 90 -> d_5 = 0!
    have hsum_sz31 : ∑ b ∈ L3, b.card = 31 := by
      let cls : Fin 6 → Finset (Finset (Fin 13)) := fun i => (L3.attach.filter fun X => c3 X = i).image Subtype.val
      have hpw : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint cls := by
        intro i _ j _ hij; change Disjoint (cls i) (cls j)
        rw [Finset.disjoint_left]; intro b h1 h2
        obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨X2, hX2, hXeq⟩ := Finset.mem_image.mp h2
        have h12 : X1 = X2 := Subtype.ext hXeq.symm
        exact hij ((Finset.mem_filter.mp hX1).2.symm.trans (h12 ▸ (Finset.mem_filter.mp hX2).2))
      have hbi : Finset.univ.biUnion cls = L3 := by
        ext b; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_attach]
        exact ⟨fun ⟨_, X, _, h⟩ => h ▸ X.2, fun hb => ⟨c3 ⟨b, hb⟩, ⟨b, hb⟩, rfl, rfl⟩⟩
      have hper : ∀ i : Fin 6, ∑ b ∈ cls i, b.card = s i := fun i => by
        have hpw_i : (cls i : Set (Finset (Fin 13))).PairwiseDisjoint id := by
          intro b1 h1 b2 h2 hne
          obtain ⟨X1, hX1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨X2, hX2, rfl⟩ := Finset.mem_image.mp h2
          change Disjoint X1.1 X2.1
          rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hemp
          exact hc3 X1 X2 (fun h => hne (congrArg Subtype.val h)) (Finset.nonempty_iff_ne_empty.mpr hemp)
            ((Finset.mem_filter.mp hX1).2.trans (Finset.mem_filter.mp hX2).2.symm)
        have heq : (cls i).biUnion id = S i := by
          ext v; simp only [cls, S, E19N13H4H2H1.colorSupp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, id]
          exact ⟨fun ⟨_, ⟨X, hX, rfl⟩, hv⟩ => ⟨X, hX, hv⟩, fun ⟨X, hX, hv⟩ => ⟨X.1, ⟨X, hX, rfl⟩, hv⟩⟩
        dsimp only [s]; rw [← heq, Finset.card_biUnion hpw_i]; rfl
      rw [← hbi, Finset.sum_biUnion hpw]
      calc ∑ i : Fin 6, ∑ b ∈ cls i, b.card = ∑ i : Fin 6, s i := Finset.sum_congr rfl fun i _ => hper i
        _ = 31 := by
            rw [Fin.sum_univ_six]
            change (S ⟨0, by decide⟩).card + s ⟨1, by decide⟩ + s ⟨2, by decide⟩ + s ⟨3, by decide⟩ + s ⟨4, by decide⟩ + s ⟨5, by decide⟩ = 31
            rw [hs0, hs1, hs2, hs3, hs4, hs5]
    have hL3_le10 : L3.card ≤ 10 := by
      have : 3 * L3.card ≤ ∑ b ∈ L3, b.card := by
        calc 3 * L3.card = ∑ _b ∈ L3, 3 := by simp [mul_comm]
          _ ≤ ∑ b ∈ L3, b.card := Finset.sum_le_sum fun b hb => (hL3_sz b hb).1
      omega
    -- Step c = 5: T_must = T_risk = {v ∈ U 5 : usl = 2} has card <= 6 = c0Val 7 5 -> d_5 = 0!
    let Tr5 := (Finset.univ \ S ⟨5, by decide⟩).filter fun v => usl c3 ⟨5, by decide⟩ L2 v = 2
    have hTr5_le6 : Tr5.card ≤ 6 := by
      by_contra hgt6
      have hU5c : (Finset.univ \ S ⟨5, by decide⟩).card = 7 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; change 13 - s ⟨5, by decide⟩ = 7; omega
      have hTr5_eq : Tr5 = Finset.univ \ S ⟨5, by decide⟩ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hsum_all : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 31 := by
        calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
            = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
          _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
          _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
          _ = 31 := hsum_sz31
      have hsum_U5 : ∑ v ∈ Finset.univ \ S ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 7 := by
        calc ∑ v ∈ Finset.univ \ S ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card
            = ∑ _v ∈ Finset.univ \ S ⟨5, by decide⟩, 1 := Finset.sum_congr rfl fun v hv => by
                have hvTr : v ∈ Tr5 := hTr5_eq.symm ▸ hv
                exact (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).2 (Finset.mem_filter.mp hvTr).2
          _ = 7 := by rw [Finset.sum_const, smul_eq_mul, hU5c, mul_one]
      have hsum_S5 : ∑ v ∈ S ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 24 := by
        have hsp := Finset.sum_sdiff (Finset.subset_univ (S ⟨5, by decide⟩)) (f := fun v => (L3.filter fun b => v ∈ b).card)
        rw [hsum_U5, hsum_all] at hsp; omega
      have h4x := E19N13H4H2H1.linear_sum_inter_4x_le (L3 := L3) (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) (S ⟨5, by decide⟩)
      rw [hsum_S5] at h4x; change 4 * 24 ≤ 6 * L3.card + s ⟨5, by decide⟩ * (s ⟨5, by decide⟩ - 1) at h4x; rw [hs5] at h4x; omega
    have hstep_2 := E19N13H4H2H1.step_uniform_two_tier hL2_2 L2 Finset.Subset.rfl (S ⟨5, by decide⟩) (hs_ge3 _)
      Tr5 Tr5 Finset.Subset.rfl (Finset.filter_subset _ _) 5 5 (by change Tr5.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨5, by decide⟩) 5; rw [hs5]; exact hTr5_le6.trans (by decide))
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 5 + 0 - s ⟨5, by decide⟩ - 2; omega)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 5 + 0 - s ⟨5, by decide⟩ - 2; omega)
    obtain ⟨M5, hM5G, hM5U, hM5d, hM5cov, _⟩ := hstep_2
    set G1 := L2 \ M5
    have hG1_sub : G1 ⊆ L2 := Finset.sdiff_subset
    have husl1_ge2 : ∀ v : Fin 13, 2 ≤ usl c3 ⟨4, by decide⟩ G1 v := fun v => by
      rw [show usl c3 ⟨4, by decide⟩ G1 v = _ from husl_step c3 ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v]
      have h0 : 2 ≤ usl c3 ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).1
      split_ifs with hm
      · by_cases heq2 : usl c3 ⟨5, by decide⟩ L2 v = 2
        · exact (hm.2 (hM5cov v (Finset.mem_filter.mpr ⟨hm.1, heq2⟩))).elim
        · omega
      · omega
    -- Step c = 4: n1 = 0, T_risk = {v ∈ U 4 : usl = 2}, D = 4 -> dVal 7 4 = 1!
    let Tr4 := (Finset.univ \ S ⟨4, by decide⟩).filter fun v => usl c3 ⟨4, by decide⟩ G1 v = 2
    have hstep_3 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G1 hG1_sub (S ⟨4, by decide⟩) (hs_ge3 _)
      ∅ Tr4 (Finset.empty_subset _) (Finset.filter_subset _ _) 5 4 (by simp [E19N13H4H2H1.c0Val])
      (fun _ h => (Finset.notMem_empty _ h).elim)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 4 + 0 - s ⟨4, by decide⟩ - 2; omega)
    obtain ⟨M4, hM4G, hM4U, hM4d, _, hM4miss⟩ := hstep_3
    set G2 := G1 \ M4
    have hG2_sub : G2 ⊆ L2 := Finset.sdiff_subset.trans hG1_sub
    have husl2_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨3, by decide⟩ G2 v := fun v => by
      rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have := husl1_ge2 v; split_ifs <;> omega
    have hcnt2_le1 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ⊆ Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e := fun v hv => by
        have heq := (Finset.mem_filter.mp hv).2
        rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v] at heq
        have hge := husl1_ge2 v; split_ifs at heq with hm
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
        · omega
      exact (Finset.card_le_card hsub).trans (hM4miss.trans (by change E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) 4 ≤ 1; rw [hs4]; decide))
    -- Step c = 3: T_must = {v ∈ U 3 : usl = 1} (<= 1 <= 4 = c0Val 7 4), T_risk = {v ∈ U 3 : usl <= 2} (D = 3 -> dVal 7 3 = 1)!
    let Tm3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v = 1
    let Tr3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v ≤ 2
    have hstep_4 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G2 hG2_sub (S ⟨3, by decide⟩) (hs_ge3 _)
      Tm3 Tr3 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
      (Finset.filter_subset _ _) 4 3
      (by have h1 : Tm3.card ≤ 1 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt2_le1
          change Tm3.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨3, by decide⟩) 4; rw [hs3]; exact h1.trans (by decide))
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 1; omega)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 2; omega)
    obtain ⟨M3, hM3G, hM3U, hM3d, hM3cov, hM3miss⟩ := hstep_4
    set G3 := G2 \ M3
    have hG3_sub : G3 ⊆ L2 := Finset.sdiff_subset.trans hG2_sub
    have husl3_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨2, by decide⟩ G3 v := fun v => by
      rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v]; have h1 := husl2_ge1 v
      split_ifs with hm
      · by_cases heq : usl c3 ⟨3, by decide⟩ G2 v = 1
        · exact (hm.2 (hM3cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
        · omega
      · omega
    have hcnt3_le2 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ⊆
          (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ∪ (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e) := fun v hv => by
        have heq := (Finset.mem_filter.mp hv).2
        rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
        split_ifs at heq with hm
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) 3 = 1 := by rw [hs3]; decide
      change (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) 3 at hM3miss
      omega
    -- Step c = 2: T_must = {v ∈ U 2 : usl = 1} (<= 2 <= 3 = c0Val 7 3), T_risk = {v ∈ U 2 : usl <= 2} (D = 2 -> dVal 7 2 = 3)!
    let Tm2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v = 1
    let Tr2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v ≤ 2
    have hstep_5 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G3 hG3_sub (S ⟨2, by decide⟩) (hs_ge3 _)
      Tm2 Tr2 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
      (Finset.filter_subset _ _) 3 2
      (by have h1 : Tm2.card ≤ 2 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt3_le2
          change Tm2.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨2, by decide⟩) 3; rw [hs2]; exact h1.trans (by decide))
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 1; omega)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 2; omega)
    obtain ⟨M2, hM2G, hM2U, hM2d, hM2cov, hM2miss⟩ := hstep_5
    set G4 := G3 \ M2
    have hG4_sub : G4 ⊆ L2 := Finset.sdiff_subset.trans hG3_sub
    have husl4_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨1, by decide⟩ G4 v := fun v => by
      rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v]; have h1 := husl3_ge1 v
      split_ifs with hm
      · by_cases heq : usl c3 ⟨2, by decide⟩ G3 v = 1
        · exact (hm.2 (hM2cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
        · omega
      · omega
    have hcnt4_le5 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1).card ≤ 5 := by
      have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1) ⊆
          (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ∪ (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e) := fun v hv => by
        have heq := (Finset.mem_filter.mp hv).2
        rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v] at heq
        split_ifs at heq with hm
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) 2 = 3 := by rw [hs2]; decide
      change (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) 2 at hM2miss
      omega
    -- Step c = 1 (h = 9): non-uniform d = 0 with T_lo = Tm1 ∩ S 0 (<= 2, D = 4), rest D = 5 (since s 5 = 6 <= s 1 + 2 = 6)!
    let Tm1 := (Finset.univ \ S ⟨1, by decide⟩).filter fun v => usl c3 ⟨1, by decide⟩ G4 v = 1
    let Tlo1 := Tm1 ∩ S ⟨0, by decide⟩
    have hTlo1_le2 : Tlo1.card ≤ 2 := by
      -- S 0 meets S 1 (by hinter on the unique block of color 0!), so |(S 0 \ S 1)| <= 2!
      obtain ⟨X0, hX0f, _⟩ := Finset.mem_biUnion.mp (Finset.card_pos.mp (by rw [hs0]; decide : 0 < (S ⟨0, by decide⟩).card)).choose_spec
      have hX0c : c3 X0 = ⟨0, by decide⟩ := (Finset.mem_filter.mp hX0f).2
      obtain ⟨p, hp⟩ := hinter X0 ⟨1, by decide⟩ (by rw [hX0c]; decide) (by rw [hX0c]; change (S ⟨0, by decide⟩).card ≤ s ⟨1, by decide⟩ + 2; rw [hs0, hs1]; decide)
      have hpS0 : p ∈ S ⟨0, by decide⟩ := Finset.mem_biUnion.mpr ⟨X0, hX0f, (Finset.mem_inter.mp hp).1⟩
      have hpS1 : p ∈ S ⟨1, by decide⟩ := (Finset.mem_inter.mp hp).2
      have hsub : Tlo1 ⊆ (S ⟨0, by decide⟩).erase p := fun v hv =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1).2 (h ▸ hpS1), (Finset.mem_inter.mp hv).2⟩
      have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS0, hs0] at h1; exact h1
    have hstep_6 := E19N13H4H2H1.step_nonunif_d0 hL2_2 G4 hG4_sub (S ⟨1, by decide⟩)
      Tm1 Tlo1 (Finset.filter_subset _ _) 4 5 (by decide)
      (fun v hv hvU => by
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
        refine le_trans ?_ h; change _ ≤ 8 + 1 + 0 - s ⟨1, by decide⟩ - 1; omega)
      (fun v hv hvnot hvU => by
        -- v ∉ S 0 and v ∉ S 1, so v lies in some block X of color >= 2 -> s (c3 X) = 6 <= s 1 + 2 -> bonus >= 1!
        have hvnot0 : v ∉ S ⟨0, by decide⟩ := fun h0 => hvnot (Finset.mem_inter.mpr ⟨hv, h0⟩)
        have hvnot1 : v ∉ S ⟨1, by decide⟩ := (Finset.mem_sdiff.mp hvU).2
        have hvU_L3 : v ∈ L3.biUnion id := by
          have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
          rw [hUeq]; exact Finset.mem_univ v
        obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp hvU_L3
        let X : L3 := ⟨b, hbL3⟩
        have hXc_gt1 : ⟨1, by decide⟩ < c3 X := by
          have hne0 : c3 X ≠ ⟨0, by decide⟩ := fun h => hvnot0 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
          have hne1 : c3 X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
          rw [Fin.lt_def]; change 1 < (c3 X).1; have : (c3 X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c3 X).1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
        have hXmeet : (X.1 ∩ S ⟨1, by decide⟩).Nonempty := hinter X ⟨1, by decide⟩ (ne_of_lt hXc_gt1)
          (by have : s (c3 X) ≤ s ⟨5, by decide⟩ := hs_mono (c3 X) ⟨5, by decide⟩ (Fin.le_def.mpr (Nat.le_of_lt_succ (c3 X).2))
              change s (c3 X) ≤ s ⟨1, by decide⟩ + 2; omega)
        have hbon1 : 1 ≤ (L3.attach.filter fun Y => ⟨1, by decide⟩ < c3 Y ∧ v ∈ Y.1 ∧ (Y.1 ∩ S ⟨1, by decide⟩).Nonempty).card :=
          Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXc_gt1, hvb, hXmeet⟩⟩
        have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 1 (le_of_eq (Finset.mem_filter.mp hv).2) hbon1
        refine le_trans ?_ h; change _ ≤ 8 + 1 + 1 - s ⟨1, by decide⟩ - 1; omega)
      (fun s0 r_lo r_hi hlo hT hV => by
        have hTm1_le5 : Tm1.card ≤ 5 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt4_le5
        change s0 + _ + _ ≤ 13 - s ⟨1, by decide⟩ at hV
        exact E19N13H4H2H1.nonunif_h9_arith (hlo.trans hTlo1_le2) (hT.trans hTm1_le5) (by omega))
    obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov⟩ := hstep_6
    -- Finish at c = 0 (all v have usl >= 1, so deg(G5, v) <= 6 on S 0 and <= 7 on U 0)!
    set G5 := G4 \ M1
    have husl5_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨0, by decide⟩ G5 v := fun v => by
      rw [show usl c3 ⟨0, by decide⟩ G5 v = _ from husl_step c3 ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
      split_ifs with hm
      · by_cases heq : usl c3 ⟨1, by decide⟩ G4 v = 1
        · exact (hm.2 (hM1cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
        · omega
      · omega
    refine hfinish_c0 c3 hc3 hs0 hs_mono hinter M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
      ∅ (Finset.empty_subset _)
      (fun v hvS0 => by
        have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
        rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1; simp; omega)
      (fun v hvU0 => by
        have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
        rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
      0 (fun _ _ => Nat.zero_le _) (by decide)
  · by_cases hSp2 : s ⟨1, by decide⟩ = 6 ∧ s ⟨2, by decide⟩ = 6 ∧ s ⟨3, by decide⟩ = 6 ∧ s ⟨4, by decide⟩ = 6 ∧ s ⟨5, by decide⟩ = 6
    · -- Branch 3: s = (3, 6, 6, 6, 6, 6)!
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hSp2
      have hs15 : ∀ i : Fin 6, 1 ≤ i.1 → (S i).card = 6 := fun i hi => by
        fin_cases i <;> simp at hi <;> assumption
      have hinter0 : ∀ j : Fin 6, 1 ≤ j.1 → (S ⟨0, by decide⟩ ∩ S j).Nonempty := fun j hj => by
        obtain ⟨X0, hX0f, _⟩ := Finset.mem_biUnion.mp (Finset.card_pos.mp (by rw [hs0]; decide : 0 < (S ⟨0, by decide⟩).card)).choose_spec
        have hX0c : c3 X0 = ⟨0, by decide⟩ := (Finset.mem_filter.mp hX0f).2
        obtain ⟨p, hp⟩ := hinter X0 j (by intro heq; rw [heq, hX0c] at hj; simp at hj)
          (by rw [hX0c]; change (S ⟨0, by decide⟩).card ≤ (S j).card + 2; rw [hs0, hs15 j hj]; omega)
        exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨X0, hX0f, (Finset.mem_inter.mp hp).1⟩, (Finset.mem_inter.mp hp).2⟩⟩
      obtain ⟨hall3, hL3_11, i1, i4, hi1_ge, hi4_ge, hi14_ne, hi14_le3⟩ :=
        E19N13H4H2H1.exists_pair_inter_le_3 hc3 hL3_sz (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
          hcost hsupp hs0 hs15 hinter0
      -- Permute Fin 6 fixing 0 so i1 ↦ 1 and i4 ↦ 4!
      have hex_perm : ∃ π : Equiv.Perm (Fin 6), π ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ π ⟨1, by decide⟩ = i1 ∧ π ⟨4, by decide⟩ = i4 := by
        let σ1 : Equiv.Perm (Fin 6) := Equiv.swap ⟨1, by decide⟩ i1
        let j4 := σ1.symm i4
        let σ2 : Equiv.Perm (Fin 6) := Equiv.swap ⟨4, by decide⟩ j4
        refine ⟨σ1 * σ2, ?_, ?_, ?_⟩
        · have hi1_0 : i1 ≠ ⟨0, by decide⟩ := fun h => by rw [h] at hi1_ge; simp at hi1_ge
          have hi4_0 : i4 ≠ ⟨0, by decide⟩ := fun h => by rw [h] at hi4_ge; simp at hi4_ge
          have hj4_0 : j4 ≠ ⟨0, by decide⟩ := fun h => hi4_0 (by
            have h0 : σ1 ⟨0, by decide⟩ = ⟨0, by decide⟩ := Equiv.swap_apply_of_ne_of_ne (by decide) hi1_0.symm
            rw [← h0, ← h]; exact (σ1.apply_symm_apply i4).symm)
          simp only [Equiv.Perm.mul_apply, σ2, σ1]
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj4_0.symm, Equiv.swap_apply_of_ne_of_ne (by decide) hi1_0.symm]
        · have hj4_1 : j4 ≠ ⟨1, by decide⟩ := fun h => hi14_ne (by
            have : i4 = σ1 ⟨1, by decide⟩ := by rw [← h]; exact (σ1.apply_symm_apply i4).symm
            rw [this]; exact (Equiv.swap_apply_left _ _).symm)
          simp only [Equiv.Perm.mul_apply, σ2, σ1]
          rw [Equiv.swap_apply_of_ne_of_ne (by decide) hj4_1.symm, Equiv.swap_apply_left]
        · simp only [Equiv.Perm.mul_apply, σ2]; rw [Equiv.swap_apply_left]; exact σ1.apply_symm_apply i4
      obtain ⟨π, hπ0, hπ1, hπ4⟩ := hex_perm
      let c' : L3 → Fin 6 := fun X => π.symm (c3 X)
      have hc' : E19N13H4H2H1.IsProper6 L3 c' := fun X Y hne hmeet heq => hc3 X Y hne hmeet (π.symm.injective heq)
      let S' := E19N13H4H2H1.colorSupp L3 c'
      have hS'_eq : ∀ i : Fin 6, S' i = S (π i) := fun i => by
        ext v; simp only [S', S, E19N13H4H2H1.colorSupp, c', Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
        exact ⟨fun ⟨X, hX, hv⟩ => ⟨X, by rw [← hX, Equiv.apply_symm_apply], hv⟩,
               fun ⟨X, hX, hv⟩ => ⟨X, by rw [hX, Equiv.symm_apply_apply], hv⟩⟩
      have hs0' : (S' ⟨0, by decide⟩).card = 3 := by rw [hS'_eq, hπ0]; exact hs0
      have hs15' : ∀ i : Fin 6, 1 ≤ i.1 → (S' i).card = 6 := fun i hi => by
        rw [hS'_eq]; refine hs15 (π i) ?_
        have hne0 : π i ≠ ⟨0, by decide⟩ := fun h => by
          have : i = ⟨0, by decide⟩ := π.injective (h.trans hπ0.symm); rw [this] at hi; simp at hi
        have : (π i).1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
      have hs_mono' : ∀ i j : Fin 6, i ≤ j → (S' i).card ≤ (S' j).card := fun i j hij => by
        by_cases hi0 : i.1 = 0
        · rw [show i = ⟨0, by decide⟩ from Fin.ext hi0, hs0']
          by_cases hj0 : j.1 = 0
          · rw [show j = ⟨0, by decide⟩ from Fin.ext hj0, hs0']
          · rw [hs15' j (by omega)]; decide
        · rw [hs15' i (by omega), hs15' j (by have : i.1 ≤ j.1 := hij; omega)]
      have hinter' : ∀ X : L3, ∀ j : Fin 6, j ≠ c' X → (S' (c' X)).card ≤ (S' j).card + 2 → (X.1 ∩ S' j).Nonempty := fun X j hne hle => by
        rw [hS'_eq] at hle ⊢
        have hπc : π (c' X) = c3 X := Equiv.apply_symm_apply π (c3 X)
        rw [hS'_eq, hπc] at hle
        exact hinter X (π j) (fun h => hne (π.injective (h.trans hπc.symm))) hle
      have hU4U1_le4 : ((Finset.univ \ S' ⟨4, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩)).card ≤ 4 := by
        have hcompl : (Finset.univ \ S' ⟨4, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩) = Finset.univ \ (S' ⟨4, by decide⟩ ∪ S' ⟨1, by decide⟩) := by
          ext v; simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
        rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        have hu := Finset.card_union_add_card_inter (S' ⟨4, by decide⟩) (S' ⟨1, by decide⟩)
        rw [hs15' ⟨4, by decide⟩ (by decide), hs15' ⟨1, by decide⟩ (by decide)] at hu
        have hi : (S' ⟨4, by decide⟩ ∩ S' ⟨1, by decide⟩).card ≤ 3 := by
          rw [hS'_eq, hS'_eq, hπ4, hπ1, Finset.inter_comm]; exact hi14_le3
        omega
      -- Step c = 5: 4*(33-7) = 104 > 6*11 + 30 = 96 -> |Tr5| <= 6 = c0Val 7 5 -> d_5 = 0!
      let Tr5 := (Finset.univ \ S' ⟨5, by decide⟩).filter fun v => usl c' ⟨5, by decide⟩ L2 v = 2
      have hTr5_le6 : Tr5.card ≤ 6 := by
        by_contra hgt6
        have hU5c : (Finset.univ \ S' ⟨5, by decide⟩).card = 7 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs15' ⟨5, by decide⟩ (by decide)]
        have hTr5_eq : Tr5 = Finset.univ \ S' ⟨5, by decide⟩ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hsum_all : ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card = 33 := by
          calc ∑ v : Fin 13, (L3.filter fun b => v ∈ b).card
              = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
            _ = ∑ b ∈ L3, b.card := Finset.sum_congr rfl fun b _ => by rw [← Finset.card_filter]; congr 1; ext v; simp
            _ = ∑ _b ∈ L3, 3 := Finset.sum_congr rfl fun b hb => hall3 b hb
            _ = 33 := by rw [Finset.sum_const, smul_eq_mul, hL3_11]
        have hsum_U5 : ∑ v ∈ Finset.univ \ S' ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 7 := by
          calc ∑ v ∈ Finset.univ \ S' ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card
              = ∑ _v ∈ Finset.univ \ S' ⟨5, by decide⟩, 1 := Finset.sum_congr rfl fun v hv => by
                  have hvTr : v ∈ Tr5 := hTr5_eq.symm ▸ hv
                  exact (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc' v).2 (Finset.mem_filter.mp hvTr).2
            _ = 7 := by rw [Finset.sum_const, smul_eq_mul, hU5c, mul_one]
        have hsum_S5 : ∑ v ∈ S' ⟨5, by decide⟩, (L3.filter fun b => v ∈ b).card = 26 := by
          have hsp := Finset.sum_sdiff (Finset.subset_univ (S' ⟨5, by decide⟩)) (f := fun v => (L3.filter fun b => v ∈ b).card)
          rw [hsum_U5, hsum_all] at hsp; omega
        have h4x := E19N13H4H2H1.linear_sum_inter_4x_le (L3 := L3) (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) (S' ⟨5, by decide⟩)
        rw [hsum_S5, hL3_11, hs15' ⟨5, by decide⟩ (by decide)] at h4x; omega
      have hstep_7 := E19N13H4H2H1.step_uniform_two_tier hL2_2 L2 Finset.Subset.rfl (S' ⟨5, by decide⟩) (by rw [hs15' ⟨5, by decide⟩ (by decide)]; decide)
        Tr5 Tr5 Finset.Subset.rfl (Finset.filter_subset _ _) 5 5 (by rw [hs15' ⟨5, by decide⟩ (by decide)]; exact hTr5_le6.trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨5, by decide⟩).card = 6 from hs15' ⟨5, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨5, by decide⟩).card = 6 from hs15' ⟨5, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M5, hM5G, hM5U, hM5d, hM5cov, _⟩ := hstep_7
      set G1 := L2 \ M5
      have hG1_sub : G1 ⊆ L2 := Finset.sdiff_subset
      have husl1_ge2 : ∀ v : Fin 13, 2 ≤ usl c' ⟨4, by decide⟩ G1 v := fun v => by
        rw [show usl c' ⟨4, by decide⟩ G1 v = _ from husl_step c' ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v]
        have h0 : 2 ≤ usl c' ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc' v).1
        split_ifs with hm
        · by_cases heq2 : usl c' ⟨5, by decide⟩ L2 v = 2
          · exact (hm.2 (hM5cov v (Finset.mem_filter.mpr ⟨hm.1, heq2⟩))).elim
          · omega
        · omega
      -- Step c = 4: T_must = {v ∈ U 4 ∩ U 1 : usl = 2} (<= 4 = c0Val 7 4!), T_risk = {v ∈ U 4 : usl = 2} (D = 4 -> dVal 7 4 = 1)!
      let Tm4 := ((Finset.univ \ S' ⟨4, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩)).filter fun v => usl c' ⟨4, by decide⟩ G1 v = 2
      let Tr4 := (Finset.univ \ S' ⟨4, by decide⟩).filter fun v => usl c' ⟨4, by decide⟩ G1 v = 2
      have hstep_8 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G1 hG1_sub (S' ⟨4, by decide⟩) (by rw [hs15' ⟨4, by decide⟩ (by decide)]; decide)
        Tm4 Tr4 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1, (Finset.mem_filter.mp hv).2⟩)
        (Finset.filter_subset _ _) 4 4
        (by rw [hs15' ⟨4, by decide⟩ (by decide)]; exact ((Finset.card_le_card (Finset.filter_subset _ _)).trans hU4U1_le4).trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨4, by decide⟩).card = 6 from hs15' ⟨4, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨4, by decide⟩).card = 6 from hs15' ⟨4, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M4, hM4G, hM4U, hM4d, hM4cov, hM4miss⟩ := hstep_8
      set G2 := G1 \ M4
      have hG2_sub : G2 ⊆ L2 := Finset.sdiff_subset.trans hG1_sub
      have husl2_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨3, by decide⟩ G2 v := fun v => by
        rw [show usl c' ⟨3, by decide⟩ G2 v = _ from husl_step c' ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have := husl1_ge2 v; split_ifs <;> omega
      have hU1_usl2_ge2 : ∀ v ∈ Finset.univ \ S' ⟨1, by decide⟩, 2 ≤ usl c' ⟨3, by decide⟩ G2 v := fun v hvU1 => by
        rw [show usl c' ⟨3, by decide⟩ G2 v = _ from husl_step c' ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have h1 := husl1_ge2 v
        split_ifs with hm
        · by_cases heq2 : usl c' ⟨4, by decide⟩ G1 v = 2
          · exact (hm.2 (hM4cov v (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm.1, hvU1⟩, heq2⟩))).elim
          · omega
        · omega
      have hcnt2_le1 : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨3, by decide⟩ G2 v = 1).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨3, by decide⟩ G2 v = 1) ⊆ Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c' ⟨3, by decide⟩ G2 v = _ from husl_step c' ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v] at heq
          have hge := husl1_ge2 v; split_ifs at heq with hm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · omega
        rw [hs15' ⟨4, by decide⟩ (by decide)] at hM4miss
        exact (Finset.card_le_card hsub).trans (hM4miss.trans (by decide))
      -- Step c = 3: T_must = {v ∈ U 3 : usl = 1} (<= 1 <= 4), T_risk = {v ∈ U 3 : usl <= 2} (D = 3 -> dVal 7 3 = 1)!
      let Tm3 := (Finset.univ \ S' ⟨3, by decide⟩).filter fun v => usl c' ⟨3, by decide⟩ G2 v = 1
      let Tr3 := (Finset.univ \ S' ⟨3, by decide⟩).filter fun v => usl c' ⟨3, by decide⟩ G2 v ≤ 2
      have hstep_9 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G2 hG2_sub (S' ⟨3, by decide⟩) (by rw [hs15' ⟨3, by decide⟩ (by decide)]; decide)
        Tm3 Tr3 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) 4 3
        (by rw [hs15' ⟨3, by decide⟩ (by decide)]
            have h1 : Tm3.card ≤ 1 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt2_le1
            exact h1.trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G2 hG2_sub ⟨3, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨3, by decide⟩).card = 6 from hs15' ⟨3, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G2 hG2_sub ⟨3, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨3, by decide⟩).card = 6 from hs15' ⟨3, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M3, hM3G, hM3U, hM3d, hM3cov, hM3miss⟩ := hstep_9
      set G3 := G2 \ M3
      have hG3_sub : G3 ⊆ L2 := Finset.sdiff_subset.trans hG2_sub
      have husl3_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨2, by decide⟩ G3 v := fun v => by
        rw [show usl c' ⟨2, by decide⟩ G3 v = _ from husl_step c' ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v]; have h1 := husl2_ge1 v
        split_ifs with hm
        · by_cases heq : usl c' ⟨3, by decide⟩ G2 v = 1
          · exact (hm.2 (hM3cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt3_le2 : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨2, by decide⟩ G3 v = 1).card ≤ 2 := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c' ⟨2, by decide⟩ G3 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c' ⟨3, by decide⟩ G2 v = 1) ∪ (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c' ⟨2, by decide⟩ G3 v = _ from husl_step c' ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        rw [hs15' ⟨3, by decide⟩ (by decide)] at hM3miss
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); have : E19N13H4H2H1.dVal (13 - 6) 3 = 1 := by decide
        omega
      have hU1_cnt3_le1 : ((Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1).card ≤ 1 := by
        have hsub : ((Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1) ⊆ Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e := fun v hv => by
          have hvU1 := (Finset.mem_filter.mp hv).1; have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c' ⟨2, by decide⟩ G3 v = _ from husl_step c' ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
          have hge2 := hU1_usl2_ge2 v hvU1
          split_ifs at heq with hm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · omega
        rw [hs15' ⟨3, by decide⟩ (by decide)] at hM3miss
        exact (Finset.card_le_card hsub).trans (hM3miss.trans (by decide))
      -- Step c = 2: T_must = {v ∈ U 2 : usl = 1} (<= 2 <= 3 = c0Val 7 3),
      -- T_risk = T_must ∪ ({v ∈ U 2 ∩ U 1 : usl = 2} \ N10), EVERY v ∈ T_risk has D >= 3 -> dVal 7 3 = 1!
      let N10 := (S' ⟨0, by decide⟩).filter fun v => (L3.filter fun b => v ∈ b).card = 1
      let Tm2 := (Finset.univ \ S' ⟨2, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1
      let Tr2 := Tm2 ∪ (((Finset.univ \ S' ⟨2, by decide⟩) ∩ (Finset.univ \ S' ⟨1, by decide⟩)).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 2 ∧ v ∉ N10)
      have hstep_10 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G3 hG3_sub (S' ⟨2, by decide⟩) (by rw [hs15' ⟨2, by decide⟩ (by decide)]; decide)
        Tm2 Tr2 Finset.subset_union_left
        (Finset.union_subset (Finset.filter_subset _ _) (fun v hv => (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1))
        3 3
        (by rw [hs15' ⟨2, by decide⟩ (by decide)]
            have h1 : Tm2.card ≤ 2 := (Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩).trans hcnt3_le2
            exact h1.trans (by decide))
        (fun v hv hvU => by
          have h := hdeg_from_usl c' hc' hs_mono' hinter' G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩).card = 6 from hs15' ⟨2, by decide⟩ (by decide)]; dsimp only; omega)
        (fun v hv hvU => by
          rcases Finset.mem_union.mp hv with hm | hr
          · have h := hdeg_from_usl c' hc' hs_mono' hinter' G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hm).2) (Nat.zero_le _)
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩).card = 6 from hs15' ⟨2, by decide⟩ (by decide)]; dsimp only; omega
          · have hr' := Finset.mem_filter.mp hr
            have hvnot2 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr'.1).1).2
            have hvnot1 := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hr'.1).2).2
            have hvnotN10 := hr'.2.2
            -- Show v has a block X of color > 2 (since v ∉ S' 1, v ∉ S' 2, and if v ∈ S' 0 then d3 v >= 2 so has a block of color != 0)!
            have hex_gt2 : ∃ X : L3, ⟨2, by decide⟩ < c' X ∧ v ∈ X.1 := by
              have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
              by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
              · have hd_ge2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
                  obtain ⟨X0, _, hvX0⟩ := Finset.mem_biUnion.mp hvS0
                  have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := Finset.card_pos.mpr ⟨X0.1, Finset.mem_filter.mpr ⟨X0.2, hvX0⟩⟩
                  by_contra hlt; exact hvnotN10 (Finset.mem_filter.mpr ⟨hvS0, by omega⟩)
                obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L3.filter fun b => v ∈ b).card)
                let X1 : L3 := ⟨b1, (Finset.mem_filter.mp hb1).1⟩; let X2 : L3 := ⟨b2, (Finset.mem_filter.mp hb2).1⟩
                have hc12 : c' X1 ≠ c' X2 := hc' X1 X2 (fun h => hb12 (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2⟩⟩
                have hgt_of_ne0 : ∀ X : L3, v ∈ X.1 → c' X ≠ ⟨0, by decide⟩ → ⟨2, by decide⟩ < c' X := fun X hvX hne0 => by
                  have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvX⟩)
                  have hne2 : c' X ≠ ⟨2, by decide⟩ := fun h => hvnot2 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvX⟩)
                  rw [Fin.lt_def]; change 2 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); have : (c' X).1 ≠ 2 := fun h => hne2 (Fin.ext h); omega
                by_cases h10 : c' X1 = ⟨0, by decide⟩
                · exact ⟨X2, hgt_of_ne0 X2 (Finset.mem_filter.mp hb2).2 (fun h => hc12 (h10.trans h.symm)), (Finset.mem_filter.mp hb2).2⟩
                · exact ⟨X1, hgt_of_ne0 X1 (Finset.mem_filter.mp hb1).2 h10, (Finset.mem_filter.mp hb1).2⟩
              · obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_univ v)
                let X : L3 := ⟨b, hbL3⟩
                have hne0 : c' X ≠ ⟨0, by decide⟩ := fun h => hvS0 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
                have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
                have hne2 : c' X ≠ ⟨2, by decide⟩ := fun h => hvnot2 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
                refine ⟨X, ?_, hvb⟩
                rw [Fin.lt_def]; change 2 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); have : (c' X).1 ≠ 2 := fun h => hne2 (Fin.ext h); omega
            obtain ⟨X, hXgt, hvX⟩ := hex_gt2
            have hXmeet : (X.1 ∩ S' ⟨2, by decide⟩).Nonempty := hinter' X ⟨2, by decide⟩ (ne_of_lt hXgt)
              (by rw [hs15' (c' X) (by have : 2 < (c' X).1 := hXgt; omega), hs15' ⟨2, by decide⟩ (by decide)]; decide)
            have hbon1 : 1 ≤ (L3.attach.filter fun Y => ⟨2, by decide⟩ < c' Y ∧ v ∈ Y.1 ∧ (Y.1 ∩ S' ⟨2, by decide⟩).Nonempty).card :=
              Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXgt, hvX, hXmeet⟩⟩
            have h := hdeg_from_usl c' hc' hs_mono' hinter' G3 hG3_sub ⟨2, by decide⟩ v hvU 2 1 (le_of_eq hr'.2.1) hbon1
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨2, by decide⟩).card = 6 from hs15' ⟨2, by decide⟩ (by decide)]; dsimp only; omega)
      obtain ⟨M2, hM2G, hM2U, hM2d, hM2cov, hM2miss⟩ := hstep_10
      set G4 := G3 \ M2
      have hG4_sub : G4 ⊆ L2 := Finset.sdiff_subset.trans hG3_sub
      have husl4_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨1, by decide⟩ G4 v := fun v => by
        rw [show usl c' ⟨1, by decide⟩ G4 v = _ from husl_step c' ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v]; have h1 := husl3_ge1 v
        split_ifs with hm
        · by_cases heq : usl c' ⟨2, by decide⟩ G3 v = 1
          · exact (hm.2 (hM2cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      -- Inside U 1, vertices with usl = 1 outside N10 have card <= 2!
      let Tm1_all := (Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨1, by decide⟩ G4 v = 1
      have hTm1_noN10_le2 : (Tm1_all \ N10).card ≤ 2 := by
        have hsub : Tm1_all \ N10 ⊆
            ((Finset.univ \ S' ⟨1, by decide⟩).filter fun v => usl c' ⟨2, by decide⟩ G3 v = 1) ∪
            (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e) := fun v hv => by
          have hvTm := (Finset.mem_sdiff.mp hv).1; have hvnotN := (Finset.mem_sdiff.mp hv).2
          have hvU1 := (Finset.mem_filter.mp hvTm).1; have heq := (Finset.mem_filter.mp hvTm).2
          rw [show usl c' ⟨1, by decide⟩ G4 v = _ from husl_step c' ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hm.1, hvU1⟩, by omega, hvnotN⟩), hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU1, by omega⟩)
        rw [hs15' ⟨2, by decide⟩ (by decide)] at hM2miss
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); have : E19N13H4H2H1.dVal (13 - 6) 3 = 1 := by decide
        omega
      -- Every v ∈ Tm1_all \ N10 has bonus >= 1 at c = 1 (so D >= 3)!
      have hTm1_deg_hi : ∀ v ∈ Tm1_all, v ∉ N10 → ∀ hvU : v ∈ Finset.univ \ S' ⟨1, by decide⟩,
          3 ≤ (({ Adj := fun x y : ↑(Finset.univ \ S' ⟨1, by decide⟩) => x ≠ y ∧ ({x.1, y.1} : Finset (Fin 13)) ∈ G4,
                  symm := ⟨fun _ _ ⟨hn, he⟩ => ⟨hn.symm, by rw [Finset.pair_comm]; exact he⟩⟩,
                  loopless := ⟨fun _ ⟨hn, _⟩ => hn rfl⟩ } : SimpleGraph ↑(Finset.univ \ S' ⟨1, by decide⟩)).neighborFinset ⟨v, hvU⟩).card := by
        intro v hv hvnotN hvU
        have hvnot1 := (Finset.mem_sdiff.mp hvU).2
        have hex_gt1 : ∃ X : L3, ⟨1, by decide⟩ < c' X ∧ v ∈ X.1 := by
          have hUeq : L3.biUnion id = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hsupp, Finset.card_univ, Fintype.card_fin])
          by_cases hvS0 : v ∈ S' ⟨0, by decide⟩
          · have hd_ge2 : 2 ≤ (L3.filter fun b => v ∈ b).card := by
              obtain ⟨X0, _, hvX0⟩ := Finset.mem_biUnion.mp hvS0
              have hpos : 1 ≤ (L3.filter fun b => v ∈ b).card := Finset.card_pos.mpr ⟨X0.1, Finset.mem_filter.mpr ⟨X0.2, hvX0⟩⟩
              by_contra hlt; exact hvnotN (Finset.mem_filter.mpr ⟨hvS0, by omega⟩)
            obtain ⟨b1, hb1, b2, hb2, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (L3.filter fun b => v ∈ b).card)
            let X1 : L3 := ⟨b1, (Finset.mem_filter.mp hb1).1⟩; let X2 : L3 := ⟨b2, (Finset.mem_filter.mp hb2).1⟩
            have hc12 : c' X1 ≠ c' X2 := hc' X1 X2 (fun h => hb12 (congrArg Subtype.val h)) ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hb2).2⟩⟩
            have hgt_of_ne0 : ∀ X : L3, v ∈ X.1 → c' X ≠ ⟨0, by decide⟩ → ⟨1, by decide⟩ < c' X := fun X hvX hne0 => by
              have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvX⟩)
              rw [Fin.lt_def]; change 1 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
            by_cases h10 : c' X1 = ⟨0, by decide⟩
            · exact ⟨X2, hgt_of_ne0 X2 (Finset.mem_filter.mp hb2).2 (fun h => hc12 (h10.trans h.symm)), (Finset.mem_filter.mp hb2).2⟩
            · exact ⟨X1, hgt_of_ne0 X1 (Finset.mem_filter.mp hb1).2 h10, (Finset.mem_filter.mp hb1).2⟩
          · obtain ⟨b, hbL3, hvb⟩ := Finset.mem_biUnion.mp (hUeq.symm ▸ Finset.mem_univ v)
            let X : L3 := ⟨b, hbL3⟩
            have hne0 : c' X ≠ ⟨0, by decide⟩ := fun h => hvS0 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
            have hne1 : c' X ≠ ⟨1, by decide⟩ := fun h => hvnot1 (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, hvb⟩)
            refine ⟨X, ?_, hvb⟩
            rw [Fin.lt_def]; change 1 < (c' X).1; have : (c' X).1 ≠ 0 := fun h => hne0 (Fin.ext h); have : (c' X).1 ≠ 1 := fun h => hne1 (Fin.ext h); omega
        obtain ⟨X, hXgt, hvX⟩ := hex_gt1
        have hXmeet : (X.1 ∩ S' ⟨1, by decide⟩).Nonempty := hinter' X ⟨1, by decide⟩ (ne_of_lt hXgt)
          (by rw [hs15' (c' X) (by have : 1 < (c' X).1 := hXgt; omega), hs15' ⟨1, by decide⟩ (by decide)]; decide)
        have hbon1 : 1 ≤ (L3.attach.filter fun Y => ⟨1, by decide⟩ < c' Y ∧ v ∈ Y.1 ∧ (Y.1 ∩ S' ⟨1, by decide⟩).Nonempty).card :=
          Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hXgt, hvX, hXmeet⟩⟩
        have h := hdeg_from_usl c' hc' hs_mono' hinter' G4 hG4_sub ⟨1, by decide⟩ v hvU 1 1 (le_of_eq (Finset.mem_filter.mp hv).2) hbon1
        refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩).card = 6 from hs15' ⟨1, by decide⟩ (by decide)]; dsimp only; omega
      -- Also N10.card <= 2 (since S' 0 meets S' 5)!
      have hinter0' : ∀ j : Fin 6, 1 ≤ j.1 → (S' ⟨0, by decide⟩ ∩ S' j).Nonempty := fun j hj => by
        rw [hS'_eq, hS'_eq, hπ0]; refine hinter0 (π j) ?_
        have hne0 : π j ≠ ⟨0, by decide⟩ := fun h => by have := π.injective (h.trans hπ0.symm); rw [this] at hj; simp at hj
        have : (π j).1 ≠ 0 := fun h => hne0 (Fin.ext h); omega
      have hN10_le2 : N10.card ≤ 2 := by
        obtain ⟨p, hp⟩ := hinter0' ⟨5, by decide⟩ (by decide)
        have hpS0 := (Finset.mem_inter.mp hp).1; have hpS5 := (Finset.mem_inter.mp hp).2
        have hpnot : p ∉ N10 := fun h => by
          obtain ⟨X0, hX0f, hp0⟩ := Finset.mem_biUnion.mp hpS0
          obtain ⟨X5, hX5f, hp5⟩ := Finset.mem_biUnion.mp hpS5
          have hne : X0.1 ≠ X5.1 := fun heq => by
            have := (Finset.mem_filter.mp hX0f).2.symm.trans ((congrArg c' (Subtype.ext heq)).trans (Finset.mem_filter.mp hX5f).2)
            exact (by decide : (⟨0, by decide⟩ : Fin 6) ≠ ⟨5, by decide⟩) this
          have h2 : 2 ≤ (L3.filter fun b => p ∈ b).card := (Finset.card_pair hne).symm ▸ Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨X0.2, hp0⟩, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨X5.2, hp5⟩)⟩)
          have h1 := (Finset.mem_filter.mp h).2; omega
        have hsub : N10 ⊆ (S' ⟨0, by decide⟩).erase p := fun v hv =>
          Finset.mem_erase.mpr ⟨fun h => hpnot (h ▸ hv), (Finset.mem_filter.mp hv).1⟩
        have h1 := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hpS0, hs0'] at h1; exact h1
      -- Split on N10.card <= 1 (Case A) vs N10.card = 2 (Case B)!
      by_cases hN10_le1 : N10.card ≤ 1
      · -- Case A: cover ALL of Tm1_all (<= 3, <= 1 of D=2, rest D=3) with d = 0, then finish c = 0 with bonus0 = 0!
        have hTm1_le3 : Tm1_all.card ≤ 3 := by
          have h1 := Finset.card_sdiff_add_card_inter Tm1_all N10
          have h2 : (Tm1_all ∩ N10).card ≤ N10.card := Finset.card_le_card Finset.inter_subset_right
          omega
        have hstep_11 := E19N13H4H2H1.step_nonunif_d0 hL2_2 G4 hG4_sub (S' ⟨1, by decide⟩)
          Tm1_all (Tm1_all ∩ N10) (Finset.filter_subset _ _) 2 3 (by decide)
          (fun v hv hvU => by
            have h := hdeg_from_usl c' hc' hs_mono' hinter' G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩).card = 6 from hs15' ⟨1, by decide⟩ (by decide)]; dsimp only; omega)
          (fun v hv hvnot hvU => hTm1_deg_hi v hv (fun hN => hvnot (Finset.mem_inter.mpr ⟨hv, hN⟩)) hvU)
          (fun s0 r_lo r_hi hlo hT hV => by
            rw [hs15' ⟨1, by decide⟩ (by decide)] at hV
            have hlo1 : r_lo * E19N13H4H2H1.oddMin 2 s0 ≤ 1 := hlo.trans ((Finset.card_le_card Finset.inter_subset_right).trans hN10_le1)
            exact E19N13H4H2H1.nonunif_h7_arith hlo1 (hT.trans hTm1_le3) hV)
        obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov⟩ := hstep_11
        set G5 := G4 \ M1
        have husl5_ge1 : ∀ v : Fin 13, 1 ≤ usl c' ⟨0, by decide⟩ G5 v := fun v => by
          rw [show usl c' ⟨0, by decide⟩ G5 v = _ from husl_step c' ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
          split_ifs with hm
          · by_cases heq : usl c' ⟨1, by decide⟩ G4 v = 1
            · exact (hm.2 (hM1cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
            · omega
          · omega
        refine hfinish_c0 c' hc' hs0' hs_mono' hinter' M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
          ∅ (Finset.empty_subset _)
          (fun v hvS0 => by
            have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1; simp; omega)
          (fun v hvU0 => by
            have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
          0 (fun _ _ => Nat.zero_le _) (by decide)
      · -- Case B: N10.card = 2! Exclude one vertex y0 ∈ N10 from Tm1_all, cover the rest with d = 0, then finish c = 0 with bonus0 = 1!
        have hN10_eq2 : N10.card = 2 := by omega
        obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < N10.card)
        let Tm1_B := Tm1_all.erase y0
        let Tlo_B := Tm1_B ∩ (N10.erase y0)
        have hTloB_le1 : Tlo_B.card ≤ 1 := by
          have h1 : Tlo_B.card ≤ (N10.erase y0).card := Finset.card_le_card Finset.inter_subset_right
          rw [Finset.card_erase_of_mem hy0, hN10_eq2] at h1; exact h1
        have hTm1B_le3 : Tm1_B.card ≤ 3 := by
          have h1 := Finset.card_sdiff_add_card_inter Tm1_B (N10.erase y0)
          have hsub : Tm1_B \ (N10.erase y0) ⊆ Tm1_all \ N10 := fun v hv => by
            have hv1 := (Finset.mem_sdiff.mp hv).1; have hv2 := (Finset.mem_sdiff.mp hv).2
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hv1).2, fun hN => hv2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv1).1, hN⟩)⟩
          have h2 := (Finset.card_le_card hsub).trans hTm1_noN10_le2
          change (Tm1_B \ (N10.erase y0)).card + Tlo_B.card = Tm1_B.card at h1
          omega
        have hstep_12 := E19N13H4H2H1.step_nonunif_d0 hL2_2 G4 hG4_sub (S' ⟨1, by decide⟩)
          Tm1_B Tlo_B ((Finset.erase_subset y0 _).trans (Finset.filter_subset _ _)) 2 3 (by decide)
          (fun v hv hvU => by
            have h := hdeg_from_usl c' hc' hs_mono' hinter' G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2) (Nat.zero_le _)
            refine le_trans ?_ h; rw [show (E19N13H4H2H1.colorSupp L3 c' ⟨1, by decide⟩).card = 6 from hs15' ⟨1, by decide⟩ (by decide)]; dsimp only; omega)
          (fun v hv hvnot hvU => hTm1_deg_hi v (Finset.mem_erase.mp hv).2
            (fun hN => hvnot (Finset.mem_inter.mpr ⟨hv, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hN⟩⟩)) hvU)
          (fun s0 r_lo r_hi hlo hT hV => by
            rw [hs15' ⟨1, by decide⟩ (by decide)] at hV
            exact E19N13H4H2H1.nonunif_h7_arith (hlo.trans hTloB_le1) (hT.trans hTm1B_le3) hV)
        obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov⟩ := hstep_12
        set G5 := G4 \ M1
        have husl5_ge : ∀ v : Fin 13, (if v = y0 then 0 else 1) ≤ usl c' ⟨0, by decide⟩ G5 v := fun v => by
          rw [show usl c' ⟨0, by decide⟩ G5 v = _ from husl_step c' ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
          by_cases hvy : v = y0
          · rw [if_pos hvy]; split_ifs <;> omega
          · rw [if_neg hvy]; split_ifs with hm
            · by_cases heq : usl c' ⟨1, by decide⟩ G4 v = 1
              · exact (hm.2 (hM1cov v (Finset.mem_erase.mpr ⟨hvy, Finset.mem_filter.mpr ⟨hm.1, heq⟩⟩))).elim
              · omega
            · omega
        have hall_hit := E19N13H4H2H1.caseB_all_U0_hit_S0 hc' hall3 (fun a ha b hb => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hs0' hinter0' (by change 2 ≤ N10.card; omega)
        refine hfinish_c0 c' hc' hs0' hs_mono' hinter' M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
          {y0} (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hy0).1)
          (fun v hvS0 => by
            have h1 := husl5_ge v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1
            by_cases hvy : v = y0
            · rw [if_pos hvy, hvy] at h1; simp [hvy]; omega
            · rw [if_neg hvy] at h1; simp [hvy]; omega)
          (fun v hvU0 => by
            have hvy : v ≠ y0 := fun h => (Finset.mem_sdiff.mp hvU0).2 (h ▸ (Finset.mem_filter.mp hy0).1)
            have h1 := husl5_ge v; rw [if_neg hvy] at h1; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
            rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
          1 (fun v hvU0 => by
            obtain ⟨X, hX1, hvX, hXmeet⟩ := hall_hit v hvU0
            exact Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.lt_def.mpr (by change 0 < (c' X).1; omega), hvX, hXmeet⟩⟩)
          (by rw [Finset.card_singleton]; decide)
    · -- Branch 1 (58/60 profiles): plain unified u_slack passes c = 5, 4, 3, 2, 1, 0 directly!
      have hpass := E19N13H4H2H1.passPlain_of_bounds
        (show 3 ≤ s ⟨1, by decide⟩ from hs_ge3 ⟨1, by decide⟩)
        (show s ⟨1, by decide⟩ ≤ s ⟨2, by decide⟩ from hs_mono ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide))
        (show s ⟨2, by decide⟩ ≤ s ⟨3, by decide⟩ from hs_mono ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide))
        (show s ⟨3, by decide⟩ ≤ s ⟨4, by decide⟩ from hs_mono ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide))
        (show s ⟨4, by decide⟩ ≤ s ⟨5, by decide⟩ from hs_mono ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide))
        (hs_le13 ⟨5, by decide⟩) hmc_6 hSp1 hSp2
      simp only [E19N13H4H2H1.passPlain, Bool.and_eq_true, decide_eq_true_eq] at hpass
      obtain ⟨⟨⟨hok4, hok3⟩, hok2⟩, hok1⟩ := hpass
      -- Step c = 5:
      let Tr5 := (Finset.univ \ S ⟨5, by decide⟩).filter fun v => usl c3 ⟨5, by decide⟩ L2 v = 2
      have hstep_13 := E19N13H4H2H1.step_uniform_two_tier hL2_2 L2 Finset.Subset.rfl (S ⟨5, by decide⟩) (hs_ge3 _)
        ∅ Tr5 (Finset.empty_subset _) (Finset.filter_subset _ _) 0 (11 - s ⟨5, by decide⟩) (by simp [E19N13H4H2H1.c0Val])
        (fun _ h => (Finset.notMem_empty _ h).elim)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter L2 Finset.Subset.rfl ⟨5, by decide⟩ v hvU 2 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 5 + 0 - s ⟨5, by decide⟩ - 2; omega)
      obtain ⟨M5, hM5G, hM5U, hM5d, _, hM5miss⟩ := hstep_13
      set G1 := L2 \ M5
      have hG1_sub : G1 ⊆ L2 := Finset.sdiff_subset
      have husl1_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨4, by decide⟩ G1 v := fun v => by
        rw [show usl c3 ⟨4, by decide⟩ G1 v = _ from husl_step c3 ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v]
        have h0 : 2 ≤ usl c3 ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).1; split_ifs <;> omega
      have hcnt1 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1).card ≤ E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1) ⊆ Tr5.filter fun v => ¬ ∃ e ∈ M5, v ∈ e := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨4, by decide⟩ G1 v = _ from husl_step c3 ⟨5, by decide⟩ (by decide) L2 M5 Finset.Subset.rfl hM5G hM5U hM5d v] at heq
          have h0 : 2 ≤ usl c3 ⟨5, by decide⟩ L2 v := (E19N13H4H2H1.uslack_init hsize hlin hcov hsupp hc3 v).1
          split_ifs at heq with hm
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩
          · omega
        exact (Finset.card_le_card hsub).trans hM5miss
      -- Step c = 4:
      let Tm4 := (Finset.univ \ S ⟨4, by decide⟩).filter fun v => usl c3 ⟨4, by decide⟩ G1 v = 1
      let Tr4 := (Finset.univ \ S ⟨4, by decide⟩).filter fun v => usl c3 ⟨4, by decide⟩ G1 v ≤ 2
      have hTm4_le : Tm4.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨4, by decide⟩) (11 - s ⟨4, by decide⟩) := by
        have h1 : Tm4.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm4.card ≤ 13 - s ⟨4, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨4, by decide⟩ G1 v = 1) (Finset.univ \ S ⟨4, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_14 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G1 hG1_sub (S ⟨4, by decide⟩) (hs_ge3 _)
        Tm4 Tr4 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) (11 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) hTm4_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G1 hG1_sub ⟨4, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 4 + 0 - s ⟨4, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G1 hG1_sub ⟨4, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 4 + 0 - s ⟨4, by decide⟩ - 2; omega)
      obtain ⟨M4, hM4G, hM4U, hM4d, hM4cov, hM4miss⟩ := hstep_14
      set G2 := G1 \ M4
      have hG2_sub : G2 ⊆ L2 := Finset.sdiff_subset.trans hG1_sub
      have husl2_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨3, by decide⟩ G2 v := fun v => by
        rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v]; have h1 := husl1_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨4, by decide⟩ G1 v = 1
          · exact (hm.2 (hM4cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt2 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1).card ≤
          E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) + E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨4, by decide⟩ G1 v = 1) ∪ (Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨3, by decide⟩ G2 v = _ from husl_step c3 ⟨4, by decide⟩ (by decide) G1 M4 hG1_sub hM4G hM4U hM4d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        change (Tr4.filter fun v => ¬ ∃ e ∈ M4, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) at hM4miss
        omega
      -- Step c = 3:
      let Tm3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v = 1
      let Tr3 := (Finset.univ \ S ⟨3, by decide⟩).filter fun v => usl c3 ⟨3, by decide⟩ G2 v ≤ 2
      have hTm3_le : Tm3.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨3, by decide⟩) (10 - s ⟨3, by decide⟩) := by
        have h1 : Tm3.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm3.card ≤ 13 - s ⟨3, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨3, by decide⟩ G2 v = 1) (Finset.univ \ S ⟨3, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_15 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G2 hG2_sub (S ⟨3, by decide⟩) (hs_ge3 _)
        Tm3 Tr3 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) (10 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) hTm3_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G2 hG2_sub ⟨3, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 3 + 0 - s ⟨3, by decide⟩ - 2; omega)
      obtain ⟨M3, hM3G, hM3U, hM3d, hM3cov, hM3miss⟩ := hstep_15
      set G3 := G2 \ M3
      have hG3_sub : G3 ⊆ L2 := Finset.sdiff_subset.trans hG2_sub
      have husl3_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨2, by decide⟩ G3 v := fun v => by
        rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v]; have h1 := husl2_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨3, by decide⟩ G2 v = 1
          · exact (hm.2 (hM3cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt3 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1).card ≤
          E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨3, by decide⟩ G2 v = 1) ∪ (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨2, by decide⟩ G3 v = _ from husl_step c3 ⟨3, by decide⟩ (by decide) G2 M3 hG2_sub hM3G hM3U hM3d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        change (Tr3.filter fun v => ¬ ∃ e ∈ M3, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) at hM3miss
        omega
      -- Step c = 2:
      let Tm2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v = 1
      let Tr2 := (Finset.univ \ S ⟨2, by decide⟩).filter fun v => usl c3 ⟨2, by decide⟩ G3 v ≤ 2
      have hTm2_le : Tm2.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨2, by decide⟩) (9 - s ⟨2, by decide⟩) := by
        have h1 : Tm2.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm2.card ≤ 13 - s ⟨2, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨2, by decide⟩ G3 v = 1) (Finset.univ \ S ⟨2, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_16 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G3 hG3_sub (S ⟨2, by decide⟩) (hs_ge3 _)
        Tm2 Tr2 (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (Finset.filter_subset _ _) (9 - s ⟨2, by decide⟩) (8 - s ⟨2, by decide⟩) hTm2_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G3 hG3_sub ⟨2, by decide⟩ v hvU 2 0 (Finset.mem_filter.mp hv).2 (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 2 + 0 - s ⟨2, by decide⟩ - 2; omega)
      obtain ⟨M2, hM2G, hM2U, hM2d, hM2cov, hM2miss⟩ := hstep_16
      set G4 := G3 \ M2
      have hG4_sub : G4 ⊆ L2 := Finset.sdiff_subset.trans hG3_sub
      have husl4_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨1, by decide⟩ G4 v := fun v => by
        rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v]; have h1 := husl3_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨2, by decide⟩ G3 v = 1
          · exact (hm.2 (hM2cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      have hcnt4 : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1).card ≤
          E19N13H4H2H1.dVal (13 - s ⟨5, by decide⟩) (11 - s ⟨5, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨4, by decide⟩) (10 - s ⟨4, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨3, by decide⟩) (9 - s ⟨3, by decide⟩) +
          E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) (8 - s ⟨2, by decide⟩) := by
        have hsub : (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1) ⊆
            (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨2, by decide⟩ G3 v = 1) ∪ (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e) := fun v hv => by
          have heq := (Finset.mem_filter.mp hv).2
          rw [show usl c3 ⟨1, by decide⟩ G4 v = _ from husl_step c3 ⟨2, by decide⟩ (by decide) G3 M2 hG3_sub hM2G hM2U hM2d v] at heq
          split_ifs at heq with hm
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, by omega⟩, hm.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        change (Tr2.filter fun v => ¬ ∃ e ∈ M2, v ∈ e).card ≤ E19N13H4H2H1.dVal (13 - s ⟨2, by decide⟩) (8 - s ⟨2, by decide⟩) at hM2miss
        omega
      -- Step c = 1: cover ALL of Tm1 with d = 0!
      let Tm1 := (Finset.univ \ S ⟨1, by decide⟩).filter fun v => usl c3 ⟨1, by decide⟩ G4 v = 1
      have hTm1_le : Tm1.card ≤ E19N13H4H2H1.c0Val (13 - s ⟨1, by decide⟩) (8 - s ⟨1, by decide⟩) := by
        have h1 : Tm1.card ≤ (Finset.univ.filter fun v : Fin 13 => usl c3 ⟨1, by decide⟩ G4 v = 1).card :=
          Finset.card_le_card fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        have h2 : Tm1.card ≤ 13 - s ⟨1, by decide⟩ := by
          have := Finset.card_le_card (Finset.filter_subset (fun v => usl c3 ⟨1, by decide⟩ G4 v = 1) (Finset.univ \ S ⟨1, by decide⟩))
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at this; exact this
        omega
      have hstep_17 := E19N13H4H2H1.step_uniform_two_tier hL2_2 G4 hG4_sub (S ⟨1, by decide⟩) (hs_ge3 _)
        Tm1 Tm1 Finset.Subset.rfl (Finset.filter_subset _ _) (8 - s ⟨1, by decide⟩) (8 - s ⟨1, by decide⟩) hTm1_le
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 1 + 0 - s ⟨1, by decide⟩ - 1; omega)
        (fun v hv hvU => by
          have h := hdeg_from_usl c3 hc3 hs_mono hinter G4 hG4_sub ⟨1, by decide⟩ v hvU 1 0 (le_of_eq (Finset.mem_filter.mp hv).2) (Nat.zero_le _)
          refine le_trans ?_ h; change _ ≤ 8 + 1 + 0 - s ⟨1, by decide⟩ - 1; omega)
      obtain ⟨M1, hM1G, hM1U, hM1d, hM1cov, _⟩ := hstep_17
      -- Finish at c = 0!
      set G5 := G4 \ M1
      have husl5_ge1 : ∀ v : Fin 13, 1 ≤ usl c3 ⟨0, by decide⟩ G5 v := fun v => by
        rw [show usl c3 ⟨0, by decide⟩ G5 v = _ from husl_step c3 ⟨1, by decide⟩ (by decide) G4 M1 hG4_sub hM1G hM1U hM1d v]; have h1 := husl4_ge1 v
        split_ifs with hm
        · by_cases heq : usl c3 ⟨1, by decide⟩ G4 v = 1
          · exact (hm.2 (hM1cov v (Finset.mem_filter.mpr ⟨hm.1, heq⟩))).elim
          · omega
        · omega
      refine hfinish_c0 c3 hc3 hs0 hs_mono hinter M5 M4 M3 M2 M1 ⟨hM5G, hM5U, hM5d⟩ ⟨hM4G, hM4U, hM4d⟩ ⟨hM3G, hM3U, hM3d⟩ ⟨hM2G, hM2U, hM2d⟩ ⟨hM1G, hM1U, hM1d⟩
        ∅ (Finset.empty_subset _)
        (fun v hvS0 => by
          have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
          rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_neg (not_not.mpr hvS0)] at h1; simp; omega)
        (fun v hvU0 => by
          have h1 := husl5_ge1 v; dsimp only [usl, remF, G5, G4, G3, G2, G1] at h1
          rw [E19N13H4H2H1.rem_zero_eq] at h1; rw [if_pos (Finset.mem_sdiff.mp hvU0).2] at h1; omega)
        0 (fun _ _ => Nat.zero_le _) (by decide)


