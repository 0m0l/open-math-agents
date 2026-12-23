import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R4_H2_R1

/-!
Pair counting for Erdős 142 glue steps. Ordered pairs `x < y` of `S ⊆ [1, N]` are counted by
their difference `d = y - x ∈ [1, N - 1]`; there are `|S|(|S| - 1)/2` of them. Some difference
therefore carries at least the average, which is the pigeonhole statement of the step. The
lemma `contains_progression` is that of the merged reduction
`Erdos142.erdos_142.variants.lower.R48.H1.R1`, reproduced because this file only sees its own
parent reduction.
-/

namespace OMA.GK4E142P

theorem contains_progression {k b d : ℕ} {S : Finset ℕ} (hk : 3 ≤ k) (hd : 0 < d)
    (hmem : ∀ i < k, b + i * d ∈ S) : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
  intro hfree
  let f : ℕ → ℕ := fun i ↦ b + i * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let P := (Finset.range k).image f
  have hcard : P.card = k := by
    simp [P, Finset.card_image_of_injective _ hf]
  have hsub : (P : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap : (P : Set ℕ).IsAPOfLength k := by
    refine ⟨b, d, ?_, ?_⟩
    · simpa using congrArg (fun n : ℕ ↦ (n : ℕ∞)) hcard
    · ext x
      simp [P, f]
  have hkle : (k : ℕ∞) ≤ 1 := hfree _ hsub hap
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  omega

theorem pair_count (S : Finset ℕ) (N : ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    2 * ∑ d ∈ Finset.Icc 1 (N - 1), (S.filter (fun x => x + d ∈ S)).card =
      S.card * (S.card - 1) := by
  classical
  set P := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 < p.2) with hP
  have hmaps : ∀ p ∈ P, (fun p : ℕ × ℕ => p.2 - p.1) p ∈ Finset.Icc 1 (N - 1) := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    have := Finset.mem_Icc.mp (hS h1)
    have := Finset.mem_Icc.mp (hS h2)
    exact Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
  have h1 : ∑ d ∈ Finset.Icc 1 (N - 1), (S.filter (fun x => x + d ∈ S)).card = P.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    apply Finset.card_bij' (fun x _ => (x, x + d)) (fun p _ => p.1)
    · intro x hx
      obtain ⟨hxS, hxd⟩ := Finset.mem_filter.mp hx
      simp only [hP, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hxS, hxd⟩, ?_⟩, ?_⟩ <;> omega
    · intro p hp
      simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      refine Finset.mem_filter.mpr ⟨h1, ?_⟩
      rw [show p.1 + d = p.2 by omega]
      exact h2
    · intro x _
      rfl
    · intro p hp
      simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      exact Prod.ext rfl (by dsimp only; omega)
  set Q := (S ×ˢ S).filter (fun p : ℕ × ℕ => p.2 < p.1) with hQdef
  have hQ : Q.card = P.card := by
    have hQP : Q = P.image Prod.swap := by
      ext ⟨a, b⟩
      simp only [hQdef, hP, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, h⟩
        exact ⟨b, a, ⟨⟨hb, ha⟩, h⟩, rfl, rfl⟩
      · rintro ⟨x, y, ⟨⟨hx, hy⟩, h⟩, rfl, rfl⟩
        exact ⟨⟨hy, hx⟩, h⟩
    rw [hQP, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdisj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr (fun p hp hq => ?_)
    simp only [hP, hQdef, Finset.mem_filter] at hp hq
    omega
  have hunion : P ∪ Q = S.offDiag := by
    ext ⟨a, b⟩
    simp only [hP, hQdef, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩) <;> exact ⟨ha, hb, by omega⟩
    · rintro ⟨ha, hb, h⟩
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inl ⟨⟨ha, hb⟩, h'⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h'⟩
  have hc := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.offDiag_card] at hc
  rw [h1, Nat.mul_sub_one]
  omega

theorem pigeon (S : Finset ℕ) (N : ℕ) (hN : 2 ≤ N) (hS : S ⊆ Finset.Icc 1 N) :
    ∃ d ∈ Finset.Icc 1 (N - 1),
      S.card * (S.card - 1) ≤ 2 * (N - 1) * (S.filter (fun x => x + d ∈ S)).card := by
  classical
  have hsum := pair_count S N hS
  have hne : (Finset.Icc 1 (N - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have key : ∑ _d ∈ Finset.Icc 1 (N - 1), S.card * (S.card - 1) ≤
      ∑ d ∈ Finset.Icc 1 (N - 1), 2 * (N - 1) * (S.filter (fun x => x + d ∈ S)).card := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, ← Finset.mul_sum, ← hsum,
      show N - 1 + 1 - 1 = N - 1 by omega]
    exact le_of_eq (by ring)
  exact Finset.exists_le_of_sum_le hne key

end OMA.GK4E142P

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R4_H2_R1.H1 := by
  intro N S hN hS hfree _
  obtain ⟨d, hd, hle⟩ := OMA.GK4E142P.pigeon S N (by omega) hS
  refine ⟨d, hd, hle, fun x hx => ?_⟩
  have hd1 := (Finset.mem_Icc.mp hd).1
  refine OMA.GK4E142P.contains_progression (k := 4) (b := x) (d := d) (by norm_num) hd1 ?_ hfree
  intro i hi
  interval_cases i
  · exact (Finset.mem_filter.mp (hx 0 (by norm_num))).1
  · exact (Finset.mem_filter.mp (hx 1 (by norm_num))).1
  · exact (Finset.mem_filter.mp (hx 2 (by norm_num))).1
  · have h := (Finset.mem_filter.mp (hx 2 (by norm_num))).2
    rw [show x + 3 * d = x + 2 * d + d by ring]
    exact h
