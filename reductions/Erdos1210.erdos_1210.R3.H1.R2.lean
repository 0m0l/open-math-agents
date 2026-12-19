import OMAReductions.R_Erdos1210_erdos_1210_R3

/-!
Write `m = ⌊√n⌋`. If `a` is in the parent window and has two factors
within `√m` of `m`, their sum is one of six integers. For a fixed factor
sum `s`, write each product as `x(s-x)` with `2x ≤ s`. If `x₀` is the
largest selected smaller factor, the gap grows by at least `(x₀-x)²`.
The reciprocal weights in each band are bounded by three.
-/

open scoped BigOperators

namespace OMA.R_Erdos1210_erdos_1210_R3_H1_R2

private def closeFactors (n a : ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ y ∧ a = x * y ∧
    ((x : ℝ) - (n.sqrt : ℝ)) ^ 2 ≤ n.sqrt ∧ ((y : ℝ) - (n.sqrt : ℝ)) ^ 2 ≤ n.sqrt

private def factorSum (s a : ℕ) : Prop := ∃ x : ℕ, 2 * x ≤ s ∧ a = x * (s - x)

private noncomputable def weight (j : ℕ) : ℝ :=
  if j = 0 then 1 else 2 / ((j : ℝ) * ((j : ℝ) + 1))

private theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight
  split <;> positivity

private theorem weight_sum (s : ℕ) : ∑ j ∈ Finset.range (s + 1), weight j ≤ 3 := by
  have h (m : ℕ) : ∑ j ∈ Finset.range (m + 1), weight j = 3 - 2 / ((m : ℝ) + 1) := by
    induction m with
    | zero => norm_num [weight]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih, weight, if_neg (Nat.succ_ne_zero m)]
        push_cast
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity,
          show (m : ℝ) + 1 + 1 ≠ 0 by positivity] <;> ring
  rw [h s]
  have hp : 0 ≤ (2 : ℝ) / ((s : ℝ) + 1) := by positivity
  linarith

private theorem inverse_bound {z : ℝ} {j : ℕ} (h : 1 + (j : ℝ) ^ 2 ≤ z) :
    1 / z ≤ weight j := by
  have hz : 0 < z := by nlinarith only [h, sq_nonneg (j : ℝ)]
  by_cases hj : j = 0
  · rw [weight, if_pos hj]
    exact (div_le_iff₀ hz).mpr (by nlinarith only [h, sq_nonneg (j : ℝ)])
  · have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hj₀ : 0 < (j : ℝ) := by linarith
    rw [weight, if_neg hj]
    apply (div_le_div_iff₀ hz (by positivity : 0 < (j : ℝ) * ((j : ℝ) + 1))).mpr
    have hprod := mul_nonneg hj₀.le (show 0 ≤ (j : ℝ) - 1 by linarith)
    nlinarith only [h, hprod]

private theorem product_difference {s x y : ℕ} (hxy : x ≤ y) (hy : 2 * y ≤ s) :
    ((x * (s - x) : ℕ) : ℝ) + ((y : ℝ) - x) ^ 2 ≤ ((y * (s - y) : ℕ) : ℝ) := by
  have hxyR : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hyR : 2 * (y : ℝ) ≤ s := by exact_mod_cast hy
  push_cast [show x ≤ s by omega, show y ≤ s by omega]
  have hp := mul_nonneg (sub_nonneg.mpr hxyR) (sub_nonneg.mpr hyR)
  nlinarith only [hp]

private theorem fixed_sum_bound {n s : ℕ} {A : Finset ℕ}
    (hLt : ∀ a ∈ A, a < n) (hBand : ∀ a ∈ A, factorSum s a) :
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ 3 := by
  classical
  let rep := fun x : ℕ => x * (s - x)
  let X := (Finset.range (s + 1)).filter (fun x => 2 * x ≤ s ∧ rep x ∈ A)
  have hmem (x : ℕ) (hx : x ∈ X) : 2 * x ≤ s ∧ rep x ∈ A :=
    (Finset.mem_filter.mp hx).2
  have himage : X.image rep = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact (hmem x hx).2
    · intro ha
      obtain ⟨x, hx, heq⟩ := hBand a ha
      have hre : rep x = a := heq.symm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hx, by rw [hre]; exact ha⟩, hre⟩
  have hstrict : StrictMonoOn rep {x : ℕ | 2 * x ≤ s} := by
    intro x hx y hy hxy
    have hdiff : (rep x : ℝ) + ((y : ℝ) - x) ^ 2 ≤ (rep y : ℝ) :=
      product_difference hxy.le hy
    have hxyr : (x : ℝ) < y := by exact_mod_cast hxy
    have hpos : 0 < ((y : ℝ) - x) ^ 2 := pow_pos (sub_pos.mpr hxyr) 2
    exact_mod_cast (show (rep x : ℝ) < (rep y : ℝ) by linarith)
  have hsum : (∑ a ∈ A, (1 / ((n : ℝ) - a))) = ∑ x ∈ X, (1 / ((n : ℝ) - rep x)) := by
    rw [← himage, Finset.sum_image]
    intro x hx y hy hxy
    exact hstrict.injOn (hmem x hx).1 (hmem y hy).1 hxy
  rw [hsum]
  by_cases hX : X.Nonempty
  · let x₀ := X.max' hX
    have hx₀ : x₀ ∈ X := X.max'_mem hX
    have hmax (x : ℕ) (hx : x ∈ X) : x ≤ x₀ := Finset.le_max' X x hx
    let offset := fun x : ℕ => x₀ - x
    have hInj : Set.InjOn offset (X : Set ℕ) := by
      intro x hx y hy he
      have hax := hmax x hx
      have hay := hmax y hy
      change x₀ - x = x₀ - y at he
      omega
    have hsub : X.image offset ⊆ Finset.range (s + 1) := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
      have h := (hmem x₀ hx₀).1
      exact Finset.mem_range.mpr (by dsimp only [offset]; omega)
    have hgap : 1 ≤ (n : ℝ) - rep x₀ := by
      have hl := hLt (rep x₀) (hmem x₀ hx₀).2
      have hr : (rep x₀ : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hl)
      linarith
    calc
      _ ≤ ∑ x ∈ X, weight (offset x) := by
        apply Finset.sum_le_sum
        intro x hx
        apply inverse_bound
        have hDiff : (rep x : ℝ) + ((x₀ : ℝ) - x) ^ 2 ≤ (rep x₀ : ℝ) :=
          product_difference (hmax x hx) (hmem x₀ hx₀).1
        dsimp only [offset]
        rw [Nat.cast_sub (hmax x hx)]
        linarith
      _ = ∑ j ∈ X.image offset, weight j := by
        symm
        exact Finset.sum_image hInj
      _ ≤ ∑ j ∈ Finset.range (s + 1), weight j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => weight_nonneg j)
      _ ≤ 3 := weight_sum s
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX]
    norm_num

private theorem close_in_six_bands {n a : ℕ} (hlt : a < n) (hd : (n - a) ^ 2 ≤ n)
    (hc : closeFactors n a) :
    ∃ s ∈ Finset.Icc (2 * n.sqrt - 2) (2 * n.sqrt + 3), factorSum s a := by
  let m := n.sqrt
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < n))
  have hnLo : (m : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hnHi : (n : ℝ) ≤ (m : ℝ) ^ 2 + 2 * (m : ℝ) := by
    have h := Nat.sqrt_le_add n
    exact_mod_cast (show n ≤ m ^ 2 + 2 * m by simpa [m, pow_two, two_mul, add_assoc] using h)
  have hgapN : n - a ≤ m := Nat.le_sqrt'.mpr hd
  have hgap : (n : ℝ) - a ≤ (m : ℝ) := by
    have h : ((n - a : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgapN
    simpa only [Nat.cast_sub hlt.le] using h
  have han : (a : ℝ) ≤ n := by exact_mod_cast hlt.le
  obtain ⟨x, y, hxy, heq, hx, hy⟩ := hc
  have hprodLo : -(m : ℝ) ≤ ((x : ℝ) - m) * ((y : ℝ) - m) := by
    nlinarith only [hx, hy, sq_nonneg ((x : ℝ) - m + ((y : ℝ) - m))]
  have hprodHi : ((x : ℝ) - m) * ((y : ℝ) - m) ≤ (m : ℝ) := by
    nlinarith only [hx, hy, sq_nonneg ((x : ℝ) - m - ((y : ℝ) - m))]
  have hxyA : (a : ℝ) = (x : ℝ) * (y : ℝ) := by exact_mod_cast heq
  have hidentity : (m : ℝ) * ((x : ℝ) + y - 2 * m) =
      (a : ℝ) - (m : ℝ) ^ 2 - ((x : ℝ) - m) * ((y : ℝ) - m) := by
    rw [hxyA]
    ring
  have hsLo : (-2 : ℝ) ≤ (x : ℝ) + y - 2 * m :=
    (mul_le_mul_iff_left₀ hm).mp (by nlinarith only [hidentity, hnLo, hgap, hprodHi])
  have hsHi : (x : ℝ) + y - 2 * m ≤ 3 :=
    (mul_le_mul_iff_left₀ hm).mp (by nlinarith only [hidentity, hnHi, han, hprodLo])
  have hsLoN : 2 * m ≤ x + y + 2 := by
    exact_mod_cast (show 2 * (m : ℝ) ≤ (x : ℝ) + y + 2 by linarith)
  have hsHiN : x + y ≤ 2 * m + 3 := by
    exact_mod_cast (show (x : ℝ) + y ≤ 2 * (m : ℝ) + 3 by linarith)
  refine ⟨x + y, Finset.mem_Icc.mpr ⟨by change 2 * m - 2 ≤ x + y; omega, hsHiN⟩,
    x, by omega, ?_⟩
  simpa only [Nat.add_sub_cancel_left] using heq

private theorem close_family_bound {n : ℕ} {A : Finset ℕ}
    (hA : ∀ a ∈ A, a < n ∧ (n - a) ^ 2 ≤ n ∧ closeFactors n a) :
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ 18 := by
  classical
  let D := Finset.Icc (2 * n.sqrt - 2) (2 * n.sqrt + 3)
  have hD : D.card ≤ 6 := by
    dsimp only [D]
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ a ∈ A, ∑ s ∈ D, if factorSum s a then (1 / ((n : ℝ) - a)) else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨s, hs, hsa⟩ := close_in_six_bands (hA a ha).1 (hA a ha).2.1 (hA a ha).2.2
      have hnon : 0 ≤ 1 / ((n : ℝ) - a) :=
        div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (hA a ha).1.le))
      have hOne := Finset.single_le_sum
        (f := fun s => if factorSum s a then (1 / ((n : ℝ) - a)) else 0)
        (fun j _ => by split <;> first | exact hnon | exact le_rfl) hs
      simpa only [if_pos hsa] using hOne
    _ = ∑ s ∈ D, ∑ a ∈ A.filter (factorSum s), (1 / ((n : ℝ) - a)) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _ ∈ D, (3 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      exact fixed_sum_bound (fun a ha => (hA a (Finset.mem_filter.mp ha).1).1)
        (fun a ha => (Finset.mem_filter.mp ha).2)
    _ = (D.card : ℝ) * 3 := by simp
    _ ≤ 18 := by
      have h : (D.card : ℝ) ≤ 6 := by exact_mod_cast hD
      linarith

/-- The residual sums in windows whose lower endpoint is at or below `⌊√n⌋²`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ, n ≤ n.sqrt ^ 2 + n.sqrt →
    (∀ a ∈ A, (1 ≤ a ∧ a < n ∧ (n - a) ^ 2 ≤ n ∧
      (∀ p : ℕ, p.Prime → p ∣ a → n - a < p ^ 2)) ∧ ¬ closeFactors n a) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 / (p : ℝ))) + C

/-- The residual sums in windows strictly above `⌊√n⌋²`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ, n.sqrt ^ 2 + n.sqrt < n →
    (∀ a ∈ A, (1 ≤ a ∧ a < n ∧ (n - a) ^ 2 ≤ n ∧
      (∀ p : ℕ, p.Prime → p ∣ a → n - a < p ^ 2)) ∧ ¬ closeFactors n a) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 / (p : ℝ))) + C

theorem main : H1 → H2 → OMA.R_Erdos1210_erdos_1210_R3.H1 := by
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  refine ⟨max C₁ C₂ + 18, ?_⟩
  intro n A hA hCo
  classical
  let B := A.filter (closeFactors n)
  let U := A.filter (fun a => ¬ closeFactors n a)
  have hB : ∑ a ∈ B, (1 / ((n : ℝ) - a)) ≤ 18 := by
    apply close_family_bound
    intro a ha
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    exact ⟨(hA a ha).2.1, (hA a ha).2.2.1, hc⟩
  have hU (a : ℕ) (ha : a ∈ U) :=
    And.intro (hA a (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2
  have hUCo : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → a.Coprime b :=
    fun a ha b hb hab => hCo a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  have hUB : ∑ a ∈ U, (1 / ((n : ℝ) - a)) ≤
      (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 / (p : ℝ))) + max C₁ C₂ := by
    by_cases hn : n ≤ n.sqrt ^ 2 + n.sqrt
    · have h := h₁ n U hn hU hUCo
      linarith [le_max_left C₁ C₂]
    · have h := h₂ n U (lt_of_not_ge hn) hU hUCo
      linarith [le_max_right C₁ C₂]
  have hsplit : (∑ a ∈ B, (1 / ((n : ℝ) - a))) + (∑ a ∈ U, (1 / ((n : ℝ) - a))) =
      ∑ a ∈ A, (1 / ((n : ℝ) - a)) := by
    dsimp only [B, U]
    rw [Finset.sum_filter_add_sum_filter_not]
  have hfilter : (Finset.range n).filter Prime = (Finset.range n).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Nat.prime_iff]
  rw [← hsplit, hfilter]
  linarith only [hB, hUB]

end OMA.R_Erdos1210_erdos_1210_R3_H1_R2
