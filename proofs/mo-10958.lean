import OMAStatements.S_mo_10958

/-!
Proof for Mark Bittman's question. A small extra atom equalizes the
three means and leaves the original experiment untouched whenever no
user draws it. In the permutation test, the least extreme rejection in
a block bounds the number of rejections. Sum first over blocks and then
over true nulls.
-/

-- Credit: @fallen-blossom

open Finset OMA.S_mo_10958
open scoped Classical

private theorem bern (e : ℝ) (he : e ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * e ≤ (1 - e)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr he))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg e)]

private theorem testBound {n : ℕ} (test : (Fin n → Times) → ℝ) (α : ℝ) (ha : 0 ≤ α)
    (htest : ∀ s, 0 ≤ test s ∧ test s ≤ 1)
    (size : ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
      Law w → (∀ x i, 0 ≤ t x i) →
      (∀ i j, ∑ x, w x * t x i = ∑ x, w x * t x j) → power test w t ≤ α)
    (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times)
    (hw : Law w) (ht : ∀ x i, 0 ≤ t x i) : power test w t ≤ α := by
  by_contra! h
  let P := power test w t
  have hP : 0 < P := ha.trans_lt h
  let e : ℝ := (P - α) / (2 * ((n : ℝ) + 1) * P)
  have he : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have he1 : e ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1) * P)).mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hP.le]
  have gap : α < (1 - e)^n * P := by
    have cancel : e * (2 * ((n : ℝ) + 1) * P) = P - α :=
      div_mul_cancel₀ _ (by positivity)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (bern e he1 n) hP.le)
    change α < P at h
    nlinarith [mul_pos he hP]
  let μ (i : Fin 3) := ∑ x, w x * t x i
  obtain ⟨j, _, hj⟩ := univ.exists_max_image μ ⟨0, mem_univ _⟩
  let v (x : Option Ω) : ℝ := x.elim e fun a => (1 - e) * w a
  let u (x : Option Ω) : Times := x.elim (fun i => (1 - e) * (μ j - μ i) / e) t
  have hv : Law v := by
    constructor
    · rintro (_ | x)
      · exact he.le
      · exact mul_nonneg (sub_nonneg.mpr he1) (hw.1 x)
    · rw [univ_option, sum_insertNone]
      change e + (∑ x, (1 - e) * w x) = 1
      rw [← mul_sum, hw.2]
      ring
  have hu : ∀ x i, 0 ≤ u x i := by
    rintro (_ | x) i
    · exact div_nonneg (mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr (hj i (mem_univ _)))) he.le
    · exact ht x i
  have hmean (i : Fin 3) : ∑ x, v x * u x i = (1 - e) * μ j := by
    rw [univ_option, sum_insertNone]
    change e * ((1 - e) * (μ j - μ i) / e) +
      (∑ x, (1 - e) * w x * t x i) = (1 - e) * μ j
    simp_rw [mul_assoc (1 - e) (w _)]
    rw [← mul_sum]
    change e * ((1 - e) * (μ j - μ i) / e) + (1 - e) * μ i = _
    field_simp
    ring
  have hnull := size _ v u hv hu (fun a b => (hmean a).trans (hmean b).symm)
  let f (s : Fin n → Option Ω) := (∏ i, v (s i)) * test (fun i => u (s i))
  let embed (s : Fin n → Ω) (i : Fin n) := some (s i)
  have inj : Function.Injective embed := by
    intro a b hab
    exact funext fun i => Option.some.inj (congrFun hab i)
  have hsub : ∑ s ∈ univ.image embed, f s ≤ power test v u := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro s _ _
    exact mul_nonneg (prod_nonneg fun i _ => hv.1 (s i)) (htest _).1
  rw [sum_image inj.injOn] at hsub
  apply gap.not_ge
  refine le_trans ?_ (hsub.trans hnull)
  unfold P power
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  change _ ≤ (∏ i, (1 - e) * w (s i)) * test (fun i => t (s i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]

private theorem blockBound {S : Type} [Fintype S] (μ : S → ℝ)
    (hμ : ∀ s, 0 ≤ μ s) (b : S → S) (T : S → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hu : ∀ x y, b x = b y → μ x = μ y) (j : S) :
    (∑ s ∈ univ.filter (fun s => b s = j), if Reject b T β s then μ s else 0)
      ≤ β * ∑ s ∈ univ.filter (fun s => b s = j), μ s := by
  let B := univ.filter (fun s => b s = j)
  let R := B.filter (Reject b T β)
  rw [← sum_filter]
  change ∑ s ∈ R, μ s ≤ β * ∑ s ∈ B, μ s
  by_cases hR : R.Nonempty
  · obtain ⟨x, hx, hlow⟩ := R.exists_min_image T hR
    obtain ⟨hxB, hxT⟩ := mem_filter.mp hx
    have hxj : b x = j := (mem_filter.mp hxB).2
    unfold Reject at hxT
    rw [hxj] at hxT
    have subset : R ⊆ B := filter_subset _ _
    have hcard : (R.card : ℝ) ≤ β * B.card := by
      apply le_trans _ hxT
      apply Nat.cast_le.mpr
      apply card_le_card
      exact fun y hy => mem_filter.mpr ⟨subset hy, hlow y hy⟩
    have const (A : Finset S) (ha : A ⊆ B) : ∑ y ∈ A, μ y = (A.card : ℝ) * μ x := by
      calc
        _ = ∑ _y ∈ A, μ x := sum_congr rfl (fun y hy =>
          hu y x (((mem_filter.mp (ha hy)).2).trans hxj.symm))
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    rw [const R subset, const B (by exact fun _ h => h), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (hμ x)
  · rw [not_nonempty_iff_eq_empty.mp hR, sum_empty]
    exact mul_nonneg hβ (sum_nonneg fun s _ => hμ s)

private theorem marginalBound {Ω S : Type} [Fintype Ω] [Fintype S]
    (w : Ω → ℝ) (obs : Ω → S) (b : S → S) (T : S → ℝ) (β : ℝ)
    (hw : Law w) (hβ : 0 ≤ β)
    (hu : ∀ x y, b x = b y →
      mass w (fun a => obs a = x) = mass w (fun a => obs a = y)) :
    mass w (fun a => Reject b T β (obs a)) ≤ β := by
  let μ (s : S) := ∑ a ∈ univ.filter (fun a => obs a = s), w a
  have hμ (s) : 0 ≤ μ s := sum_nonneg fun a _ => hw.1 a
  have hsum : ∑ s, μ s = 1 := (sum_fiberwise univ obs w).trans hw.2
  have heq : ∀ x y, b x = b y → μ x = μ y := by
    intro x y hxy
    have hh := hu x y hxy
    unfold mass at hh
    rw [← sum_filter, ← sum_filter] at hh
    exact hh
  have push : mass w (fun a => Reject b T β (obs a)) =
      ∑ s, if Reject b T β s then μ s else 0 := by
    unfold mass
    rw [← sum_fiberwise univ obs]
    apply sum_congr rfl
    intro s _
    calc
      _ = ∑ a ∈ univ.filter (fun a => obs a = s), if Reject b T β s then w a else 0 := by
        apply sum_congr rfl
        intro a ha
        simp only [(mem_filter.mp ha).2]
      _ = _ := by rw [sum_ite_irrel, sum_const_zero]
  rw [push]
  have h := sum_le_sum (s := univ) fun j _ => blockBound μ hμ b T β hβ heq j
  rw [sum_fiberwise univ b (fun s => if Reject b T β s then μ s else 0),
    ← mul_sum, sum_fiberwise univ b μ, hsum, mul_one] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_10958.main := by
  refine ⟨fun _ test α => testBound test α, ?_⟩
  intro Ω S ι _ _ _ w obs block score I β hw hβ hu
  let bad (i : ι) (a : Ω) := Reject (block i) (score i) β (obs i a)
  calc
    _ ≤ ∑ a, ∑ i ∈ I, if bad i a then w a else 0 := by
      unfold mass
      apply sum_le_sum
      intro a _
      have nn : ∀ i ∈ I, 0 ≤ (if bad i a then w a else 0) :=
        fun i _ => by split <;> first | exact hw.1 a | exact le_rfl
      split
      · next h =>
        obtain ⟨i, hi, hr⟩ := h
        have hh := single_le_sum nn hi
        rwa [if_pos (show bad i a from hr)] at hh
      · exact sum_nonneg nn
    _ = ∑ i ∈ I, mass w (bad i) := by rw [sum_comm]; rfl
    _ ≤ ∑ _i ∈ I, β := sum_le_sum fun i hi =>
      marginalBound w (obs i) (block i) (score i) β hw hβ (hu i hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

