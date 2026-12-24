import OMAReductions.R_oeis_a402170_R1

/-!
# Harmonic separation of incoming edges in rows six and higher

Use the array and row bounds of @masmt555 in the parent reduction.
The row-two harmonic charges of PR 261395 suggest using a joint
potential for rows two and three. A decrease in row two can only end
at a non-record, so the potential can be capped there. A decrease in
row three pays for the potential via an injective assignment to sources.

The first hypothesis is a scalar estimate involving only individual
entries and the row-two inversion test. No row-three inverse is needed.
The second asks for divergence after deleting only later-row targets.
The last bounds the harmonic concentration of early targets on the
remaining set. Together they give vertices with no incoming edge
outside every prescribed initial interval.
-/

open Finset OMA.S_oeis_a402170
namespace OMA.R_oeis_a402170_R1_H2_R1

def H1 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 6 ≤ n →
  ∀ v : ℕ, 0 < v → ∃ M : ℚ, ∀ T : ℕ,
  let I := Icc 1 T
  let U := I.filter fun k : ℕ => ∃ j ∈ Ico (1 : ℕ) k, v < S n j ∧ v + S 2 j = S 2 k + S n j
  let g := fun k : ℕ =>
    let f := 61 + 31 * (((S 3 k - 1 : ℕ) : ℚ) / k)^2
    (if ∀ j ∈ range k, S 2 j ≤ S 2 k then f else min 137 f) / (k : ℚ)
  let r := fun j : ℕ => if v < S n j ∧ S n j + 1 < S 3 j + v then
    (61 + 31 * (((S 3 j + v - S n j - 1 : ℕ) : ℚ) / j)^2) / (j : ℚ) else 0
  6 * (∑ k ∈ I, 1 / (k : ℚ)) + (∑ k ∈ U, 137 / (k : ℚ)) + (∑ j ∈ I, r j) ≤
    (∑ k ∈ I, g k) + M

def H2 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 6 ≤ n →
  (∀ i : ℕ, 1 ≤ i → i < n → Function.Surjective (fun k : ℕ => S i k - 1)) →
  ∀ v : ℕ, 0 < v → ∀ R : ℚ, ∃ T : ℕ,
  let I := Icc 1 T
  let D := I.filter fun k : ℕ => ¬∃ i ∈ Ico (4 : ℕ) n, ∃ j ∈ Ico (1 : ℕ) k,
    v < S n j ∧ v + S i j = S i k + S n j
  R < ∑ k ∈ D, 1 / (k : ℚ)

def H3 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 6 ≤ n →
  (∀ i : ℕ, 1 ≤ i → i < n → Function.Surjective (fun k : ℕ => S i k - 1)) →
  ∀ v : ℕ, 0 < v → ∃ C : ℚ, ∀ T : ℕ,
  let I := Icc 1 T
  let D := I.filter fun k : ℕ => ¬∃ i ∈ Ico (4 : ℕ) n, ∃ j ∈ Ico (1 : ℕ) k,
    v < S n j ∧ v + S i j = S i k + S n j
  let E := I.filter fun k : ℕ => ∃ i ∈ Ico (2 : ℕ) 4, ∃ j ∈ Ico (1 : ℕ) k,
    v < S n j ∧ v + S i j = S i k + S n j
  let w := fun k : ℕ => 1 / (k : ℚ)
  C ≤ (∑ k ∈ D, w k) →
    2 * (∑ k ∈ E ∩ D, w k) * (∑ k ∈ I, w k) ≤
      (∑ k ∈ D, w k) * ((∑ k ∈ I, w k) + (∑ k ∈ E, w k))

theorem early_gap {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n v T : ℕ) (M : ℚ) :
    let I := Icc 1 T
    let U := I.filter fun k : ℕ => ∃ j ∈ Ico (1 : ℕ) k, v < S n j ∧ v + S 2 j = S 2 k + S n j
    let g := fun k : ℕ =>
      let f := 61 + 31 * (((S 3 k - 1 : ℕ) : ℚ) / k)^2
      (if ∀ j ∈ range k, S 2 j ≤ S 2 k then f else min 137 f) / (k : ℚ)
    let r := fun j : ℕ => if v < S n j ∧ S n j + 1 < S 3 j + v then
      (61 + 31 * (((S 3 j + v - S n j - 1 : ℕ) : ℚ) / j)^2) / (j : ℚ) else 0
    let E := I.filter fun k : ℕ => ∃ i ∈ Ico (2 : ℕ) 4, ∃ j ∈ Ico (1 : ℕ) k,
      v < S n j ∧ v + S i j = S i k + S n j
    let w := fun k : ℕ => 1 / (k : ℚ)
    6 * (∑ k ∈ I, w k) + (∑ k ∈ U, 137 / (k : ℚ)) + (∑ j ∈ I, r j) ≤
        (∑ k ∈ I, g k) + M →
    6 * (∑ k ∈ I, w k) ≤ 340 * (∑ k ∈ I \ E, w k) + M := by
  intro I U g r E w cost
  have UE : U ⊆ E := by
    intro k hk
    obtain ⟨hi, hb⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hi, 2, mem_Ico.mpr (by omega), hb⟩
  have EI : E ⊆ I := filter_subset _ _
  have two : (∑ k ∈ U, g k) ≤ ∑ k ∈ U, 137 / (k : ℚ) := by
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨_, j, hj, hv, he⟩ := mem_filter.mp hk
    have hn : ¬∀ a ∈ range k, S 2 a ≤ S 2 k := by
      intro hl
      have := hl j (mem_range.mpr (mem_Ico.mp hj).2)
      omega
    dsimp only [g]
    rw [if_neg hn]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have source (k : ℕ) (hk : k ∈ E \ U) :
      ∃ j ∈ I, v + S 3 j = S 3 k + S n j ∧ g k ≤ r j := by
    obtain ⟨he, hu⟩ := mem_sdiff.mp hk
    obtain ⟨hi, i, hi', j, hj, hv, heq⟩ := mem_filter.mp he
    have hki := mem_Icc.mp hi
    have hjk := mem_Ico.mp hj
    have hi3 : i = 3 := by
      have := mem_Ico.mp hi'
      by_contra hn
      have hi2 : i = 2 := by omega
      subst i
      exact hu (mem_filter.mpr ⟨hi, j, hj, hv, heq⟩)
    subst i
    refine ⟨j, mem_Icc.mpr (by omega), heq, ?_⟩
    have hpos : 1 < S 3 k := by
      have hp := OMA.R_oeis_a402170_R1.pos h (n := 3) (k := k)
      have hne : S 3 k ≠ S 3 0 := fun e =>
        (show k ≠ 0 by omega) (OMA.R_oeis_a402170_R1.row_inj h (by decide : 1 ≤ 3) e)
      rw [h.1] at hne
      omega
    have hjp : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
    have hjq : (j : ℚ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    have hkp : 0 < (k : ℚ) := lt_of_lt_of_le hjp hjq
    dsimp only [r, g]
    rw [if_pos (show v < S n j ∧ S n j + 1 < S 3 j + v by omega),
      show S 3 j + v - S n j - 1 = S 3 k - 1 by omega]
    let a := ((S 3 k - 1 : ℕ) : ℚ)
    refine le_trans (b := (61 + 31 * (a / k)^2) / (k : ℚ)) ?_ ?_
    · refine div_le_div_of_nonneg_right ?_ hkp.le
      split
      · exact le_rfl
      · exact min_le_right _ _
    · change (61 + 31 * (a / k)^2) / (k : ℚ) ≤ (61 + 31 * (a / j)^2) / (j : ℚ)
      have ha : 0 ≤ a := by unfold a; positivity
      gcongr
  choose f hf using source
  have inj : Set.InjOn (fun k => if hk : k ∈ E \ U then f k hk else 0) ↑(E \ U) := by
    intro a ha b hb hab
    change a ∈ E \ U at ha
    change b ∈ E \ U at hb
    simp only [dif_pos ha, dif_pos hb] at hab
    have ea := (hf a ha).2.1
    have eb := (hf b hb).2.1
    rw [hab] at ea
    apply OMA.R_oeis_a402170_R1.row_inj h (by decide : 1 ≤ 3)
    omega
  let b := fun k => if hk : k ∈ E \ U then f k hk else 0
  have three : (∑ k ∈ E \ U, g k) ≤ ∑ j ∈ I, r j := by
    calc
      _ ≤ ∑ k ∈ E \ U, r (b k) := by
        refine sum_le_sum fun k hk => ?_
        simpa only [b, dif_pos hk] using (hf k hk).2.2
      _ = ∑ j ∈ (E \ U).image b, r j := (sum_image inj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
          simpa only [b, dif_pos hk] using (hf k hk).1
        · intro j _ _
          dsimp only [r]
          split <;> positivity
  have rem : (∑ k ∈ I \ E, g k) ≤ 340 * ∑ k ∈ I \ E, w k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hki := mem_Icc.mp (mem_sdiff.mp hk).1
    have hkp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    have hu := OMA.R_oeis_a402170_R1.entry_upper h 3 k
    have hx : ((S 3 k - 1 : ℕ) : ℚ) / k ≤ 3 := by
      rw [div_le_iff₀ hkp]
      exact_mod_cast (show S 3 k - 1 ≤ 3 * k by omega)
    have sq := pow_le_pow_left₀ (by positivity) hx 2
    dsimp only [w, g]
    rw [← mul_div_assoc, mul_one]
    refine div_le_div_of_nonneg_right ?_ hkp.le
    split
    · linarith only [sq]
    · exact le_trans (min_le_left _ _) (by norm_num)
  linarith only [cost, two, three, rem, sum_sdiff UE (f := g), sum_sdiff EI (f := g)]

theorem separation (H X Y Z P Q L M : ℚ)
    (he : P + X = H) (hd : Q + Z = Y)
    (hm : M < H) (hy : 200 * (L + 1) < Y) (hl : 0 ≤ L)
    (hid : Y ≤ H) (gap : 6 * H ≤ 340 * P + M)
    (mix : 2 * Z * H ≤ Y * (H + X)) :
    L < Q := by
  have yp : 0 < Y := by linarith
  have hp : 0 < H := lt_of_lt_of_le yp hid
  have hp' : H ≤ 68 * (H - X) := by linarith
  have hx := mul_le_mul_of_nonneg_left hp' yp.le
  have hz : Y * H ≤ 136 * (Q * H) := by
    nlinarith only [hx, mix, congrArg (fun z => z * H) hd]
  have hq : Y ≤ 136 * Q := le_of_mul_le_mul_right (by linarith only [hz]) hp
  linarith

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402170_R1.H2 := by
  intro h1 h2 h3 S h n hn prior v hv
  obtain ⟨M, hM⟩ := h1 S h n hn v hv
  obtain ⟨C, hC⟩ := h3 S h n hn prior v hv
  refine ⟨1, 1, ?_⟩
  intro K hK
  let w := fun k : ℕ => 1 / (k : ℚ)
  let L := ∑ k ∈ Icc 1 K, w k
  have wn (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have lp : 0 ≤ L := sum_nonneg (fun k _ => wn k)
  obtain ⟨T, hT⟩ := h2 S h n hn prior v hv (max C (max M (200 * (L + 1))))
  let I := Icc 1 T
  let D := I.filter fun k : ℕ => ¬∃ i ∈ Ico (4 : ℕ) n, ∃ j ∈ Ico (1 : ℕ) k,
    v < S n j ∧ v + S i j = S i k + S n j
  let E := I.filter fun k : ℕ => ∃ i ∈ Ico (2 : ℕ) 4, ∃ j ∈ Ico (1 : ℕ) k,
    v < S n j ∧ v + S i j = S i k + S n j
  change max C (max M (200 * (L + 1))) < ∑ k ∈ D, w k at hT
  obtain ⟨hc, ht⟩ := max_lt_iff.mp hT
  obtain ⟨hm, hy⟩ := max_lt_iff.mp ht
  have hi : (∑ k ∈ D, w k) ≤ ∑ k ∈ I, w k :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => wn k)
  have he : (∑ k ∈ I \ E, w k) + (∑ k ∈ E, w k) = ∑ k ∈ I, w k :=
    sum_sdiff (filter_subset _ _)
  have hd : (∑ k ∈ D \ E, w k) + (∑ k ∈ E ∩ D, w k) = ∑ k ∈ D, w k := by
    have aux : D \ E = D \ (E ∩ D) := by ext; simp
    rw [aux]
    exact sum_sdiff inter_subset_right
  have hg := early_gap h n v T M (hM T)
  have big := separation _ _ _ _ _ _ _ _ he hd (lt_of_lt_of_le hm hi) hy lp hi hg (hC T hc.le)
  have outside : ¬ (D \ E) ⊆ Icc 1 K := by
    intro hs
    exact big.not_ge (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => wn k))
  obtain ⟨k, hk, hfar⟩ := not_subset.mp outside
  obtain ⟨hD, hE⟩ := mem_sdiff.mp hk
  obtain ⟨hI, late⟩ := mem_filter.mp hD
  obtain ⟨hk1, hkT⟩ := mem_Icc.mp hI
  refine ⟨T, k, hk1, hkT, ?_⟩
  intro a ha path
  cases path with
  | refl =>
    have := mem_Ico.mp ha
    exact hfar (mem_Icc.mpr (by omega))
  | @tail j _ _ step =>
    obtain ⟨hj, hjk, _, hvj, i, hi', eq⟩ := step
    have hb := mem_Ico.mp hi'
    by_cases small : i < 4
    · exact hE (mem_filter.mpr ⟨hI, i, mem_Ico.mpr (by omega), j,
        mem_Ico.mpr ⟨hj,hjk⟩, hvj, eq⟩)
    · exact late ⟨i, mem_Ico.mpr (by omega), j, mem_Ico.mpr ⟨hj,hjk⟩, hvj, eq⟩

end OMA.R_oeis_a402170_R1_H2_R1
