import OMAStatements.S_mo_350906

/-!
# Proof of MathOverflow 350906: Double Shuffle Lie Algebra and `π_y`

We prove `OMA.S_mo_350906.main` directly from first principles using only the single leaf
import inherited from `OMAStatements.S_mo_350906`:
1. `deltaShuffle` and `deltaStuffle` are algebra homomorphisms satisfying the exact
   generator formulas for `Δ_⧢` and `Δ_*` (proved by structural induction on word pairs).
2. `piYtilde` obeys the exact monomial formula via injectivity and trailing-`y` structure
   of `encodeWord`.
3. Over the dual numbers `ℚ[ε]/(ε²)`, the EDS comparison `Φ ↦ Γ_Φ(y_1) · π̃_y(Φ)`
   linearizes at `Φ_ε = 1 + ε f` to `1 + ε π_y(f)`, giving exact equivalences between
   group-like and primitive conditions.
4. Any `Δ_⧢`-primitive series has `(π̃_y f)(y_1^n) = 0` for all `n ≥ 2`, while any
   `Δ_*`-primitive series satisfies `g(y_1^2) = -(1/2) g(y_2)`.
5. The Lie elements `f_2 = [x, y]` and `f_3 = [x, [x, y]] - [y, [x, y]]` are
   `Δ_⧢`-primitive (since `Δ_⧢`-primitives form a Lie algebra), with `π̃_y(f_i)`
   non-`Δ_*`-primitive and `π_y(f_i)` `Δ_*`-primitive.
-/

namespace OMA.P_mo_350906

open OMA.S_mo_350906

/-! ## Section 1: Finite Sums, Rational Constants, and Series Arithmetic -/

private theorem rat_two_ne_zero : (2 : ℚ) ≠ 0 := by
  intro h
  have := congrArg Rat.num h
  simp at this

private theorem rat_three_ne_zero : (3 : ℚ) ≠ 0 := by
  intro h
  have := congrArg Rat.num h
  simp at this

private theorem rat_half_mul_two : (1 / 2 : ℚ) * 2 = 1 :=
  div_mul_cancel₀ 1 rat_two_ne_zero

private theorem rat_neg_half_ne_zero : -(1 / 2 : ℚ) ≠ 0 :=
  neg_ne_zero.mpr (div_ne_zero one_ne_zero rat_two_ne_zero)

private theorem rat_neg_one_add_neg_one : (-1 : ℚ) + -1 = -2 := by
  rw [← neg_add, one_add_one_eq_two]

private theorem rat_neg_two_add_one : (-2 : ℚ) + 1 = -1 := by
  rw [← one_add_one_eq_two, neg_add, add_assoc, neg_add_cancel, add_zero]

private theorem rat_neg_two_add_one_add_one : (-2 : ℚ) + 1 + 1 = 0 := by
  rw [rat_neg_two_add_one, neg_add_cancel]

private theorem rat_add_div (a b c : ℚ) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem rat_half_sum_zero : (-1 / 2 : ℚ) + ((-1 / 2 : ℚ) + 1) = 0 := by
  rw [← add_assoc, ← rat_add_div, rat_neg_one_add_neg_one, neg_div, div_self rat_two_ne_zero,
      neg_add_cancel]

private theorem rat_third_sum_zero :
    (1 / 3 : ℚ) + ((1 / 3 : ℚ) + ((1 / 3 : ℚ) + ((-2 : ℚ) + 1))) = 0 := by
  have h3 : (1 / 3 : ℚ) + ((1 / 3 : ℚ) + (1 / 3 : ℚ)) = 1 := by
    rw [← add_assoc, ← rat_add_div, ← rat_add_div, one_add_one_eq_two]
    have h21 : (2 : ℚ) + 1 = 3 := by
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_one, ← Nat.cast_add]; rfl
    rw [h21, div_self rat_three_ne_zero]
  rw [← add_assoc, ← add_assoc, add_assoc (1 / 3 : ℚ) (1 / 3 : ℚ) (1 / 3 : ℚ), h3,
      rat_neg_two_add_one, add_neg_cancel]

private theorem sumRat_append (l₁ l₂ : List ℚ) :
    sumRat (l₁ ++ l₂) = sumRat l₁ + sumRat l₂ := by
  induction l₁ with
  | nil => simp [sumRat]
  | cons a t ih =>
    simp [sumRat, ih, add_assoc]

private theorem sumRat_map_eq_zero {α : Type} (l : List α) (f : α → ℚ)
    (hf : ∀ x ∈ l, f x = 0) : sumRat (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    rw [hf a (List.mem_cons_self ..), zero_add]
    exact ih (fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem sumRat_map_congr {α : Type} (l : List α) (f g : α → ℚ)
    (h : ∀ x ∈ l, f x = g x) : sumRat (l.map f) = sumRat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumRat_map_add {α : Type} (l : List α) (f g : α → ℚ) :
    sumRat (l.map (fun x => f x + g x)) = sumRat (l.map f) + sumRat (l.map g) := by
  induction l with
  | nil => simp [sumRat]
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    rw [ih]
    have h1 : f a + g a + (sumRat (t.map f) + sumRat (t.map g)) =
        f a + (g a + (sumRat (t.map f) + sumRat (t.map g))) := add_assoc _ _ _
    have h2 : g a + (sumRat (t.map f) + sumRat (t.map g)) =
        sumRat (t.map f) + (g a + sumRat (t.map g)) := by
      rw [← add_assoc, add_comm (g a) (sumRat (t.map f)), add_assoc]
    rw [h1, h2, ← add_assoc]

private theorem sumRat_map_sub {α : Type} (l : List α) (f g : α → ℚ) :
    sumRat (l.map (fun x => f x - g x)) = sumRat (l.map f) - sumRat (l.map g) := by
  induction l with
  | nil => simp [sumRat]
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    rw [ih, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    have h1 : f a + -g a + (sumRat (t.map f) + -sumRat (t.map g)) =
        f a + (-g a + (sumRat (t.map f) + -sumRat (t.map g))) := add_assoc _ _ _
    have h2 : -g a + (sumRat (t.map f) + -sumRat (t.map g)) =
        sumRat (t.map f) + (-g a + -sumRat (t.map g)) := by
      rw [← add_assoc, add_comm (-g a) (sumRat (t.map f)), add_assoc]
    rw [h1, h2, ← add_assoc]

private theorem sumRat_map_mul_left {α : Type} (c : ℚ) (l : List α) (f : α → ℚ) :
    sumRat (l.map (fun x => c * f x)) = c * sumRat (l.map f) := by
  induction l with
  | nil => simp [sumRat]
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    rw [ih, mul_add]

private theorem sumRat_map_mul_right {α : Type} (c : ℚ) (l : List α) (f : α → ℚ) :
    sumRat (l.map (fun x => f x * c)) = sumRat (l.map f) * c := by
  induction l with
  | nil => simp [sumRat]
  | cons a t ih =>
    simp only [List.map_cons, sumRat]
    rw [ih, add_mul]

private theorem sumRat_map_replicate {α : Type} (n : Nat) (a : α) (f : α → ℚ) :
    sumRat ((List.replicate n a).map f) = (n : ℚ) * f a := by
  induction n with
  | zero => simp [sumRat]
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, sumRat, ih, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm]

private theorem mulSeries_one_left {α : Type} (f : Series α) :
    mulSeries oneSeries f = f := by
  funext w
  cases w with
  | nil => simp [mulSeries, splits, sumRat, oneSeries]
  | cons a t =>
    simp only [mulSeries, splits, List.map_cons, List.map_map, sumRat, oneSeries, one_mul]
    have h0 : sumRat ((splits t).map (fun p => oneSeries (a :: p.1) * f p.2)) = 0 := by
      apply sumRat_map_eq_zero
      intro p _
      simp [oneSeries]
    change f (a :: t) + sumRat ((splits t).map (fun p => oneSeries (a :: p.1) * f p.2)) = f (a :: t)
    rw [h0, add_zero]

private theorem mulSeries_one_right {α : Type} (f : Series α) :
    mulSeries f oneSeries = f := by
  funext w
  induction w generalizing f with
  | nil => simp [mulSeries, splits, sumRat, oneSeries]
  | cons a t ih =>
    simp only [mulSeries, splits, List.map_cons, List.map_map, sumRat, oneSeries, mul_zero, zero_add]
    exact ih (fun u => f (a :: u))

private theorem mulSeries_zero_left {α : Type} (f : Series α) :
    mulSeries zeroSeries f = zeroSeries := by
  funext w
  simp only [mulSeries, zeroSeries]
  apply sumRat_map_eq_zero
  intro p _
  simp

private theorem mulSeries_zero_right {α : Type} (f : Series α) :
    mulSeries f zeroSeries = zeroSeries := by
  funext w
  simp only [mulSeries, zeroSeries]
  apply sumRat_map_eq_zero
  intro p _
  simp

private theorem addSeries_zero_left {α : Type} (f : Series α) :
    addSeries zeroSeries f = f := by
  funext w
  simp [addSeries, zeroSeries]

private theorem addTensor_comm {α : Type} (F G : Tensor α) :
    addTensor F G = addTensor G F := by
  funext uv
  exact add_comm (F uv) (G uv)

private theorem mulTensor_pureTensor {α : Type} (f₁ f₂ g₁ g₂ : Series α) :
    mulTensor (pureTensor f₁ f₂) (pureTensor g₁ g₂) =
      pureTensor (mulSeries f₁ g₁) (mulSeries f₂ g₂) := by
  funext ⟨u, v⟩
  simp only [mulTensor, pureTensor, mulSeries]
  rw [← sumRat_map_mul_right]
  apply sumRat_map_congr
  intro p _
  rw [← sumRat_map_mul_left]
  apply sumRat_map_congr
  intro q _
  have h1 : f₁ p.1 * f₂ q.1 * (g₁ p.2 * g₂ q.2) = f₁ p.1 * (f₂ q.1 * (g₁ p.2 * g₂ q.2)) :=
    mul_assoc _ _ _
  have h2 : f₂ q.1 * (g₁ p.2 * g₂ q.2) = g₁ p.2 * (f₂ q.1 * g₂ q.2) := by
    rw [← mul_assoc, mul_comm (f₂ q.1) (g₁ p.2), mul_assoc]
  rw [h1, h2, ← mul_assoc]

private theorem mulTensor_add_left {α : Type} (F₁ F₂ G : Tensor α) :
    mulTensor (addTensor F₁ F₂) G = addTensor (mulTensor F₁ G) (mulTensor F₂ G) := by
  funext ⟨u, v⟩
  simp only [mulTensor, addTensor]
  rw [← sumRat_map_add]
  apply sumRat_map_congr
  intro p _
  rw [← sumRat_map_add]
  apply sumRat_map_congr
  intro q _
  exact add_mul _ _ _

private theorem mulTensor_add_right {α : Type} (F G₁ G₂ : Tensor α) :
    mulTensor F (addTensor G₁ G₂) = addTensor (mulTensor F G₁) (mulTensor F G₂) := by
  funext ⟨u, v⟩
  simp only [mulTensor, addTensor]
  rw [← sumRat_map_add]
  apply sumRat_map_congr
  intro p _
  rw [← sumRat_map_add]
  apply sumRat_map_congr
  intro q _
  exact mul_add _ _ _

/-! ## Section 2: Coshuffle Coproduct Axioms -/

private theorem mem_shuffle_length :
    ∀ (u v w : WordXY), w ∈ shuffle u v → w.length = u.length + v.length
  | [], v, w, hw => by
    simp only [shuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u, [], w, hw => by
    simp only [shuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u, b :: v, w, hw => by
    simp only [shuffle, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have ih := mem_shuffle_length u (b :: v) w' hw'
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mem_shuffle_length (a :: u) v w' hw'
      simp only [List.length_cons] at ih ⊢
      omega

private theorem deltaShuffle_one :
    deltaShuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext ⟨u, v⟩
  cases u with
  | nil =>
    cases v with
    | nil => simp [deltaShuffle, shuffle, sumRat, pureTensor, oneSeries]
    | cons b vs =>
      simp [deltaShuffle, shuffle, sumRat, pureTensor, oneSeries]
  | cons a us =>
    cases v with
    | nil =>
      simp [deltaShuffle, shuffle, sumRat, pureTensor, oneSeries]
    | cons b vs =>
      simp only [deltaShuffle, pureTensor, oneSeries, mul_zero]
      apply sumRat_map_eq_zero
      intro w hw
      have hlen := mem_shuffle_length (a :: us) (b :: vs) w hw
      cases w with
      | nil => simp at hlen
      | cons _ _ => rfl

private theorem deltaShuffle_gen (c : XY) :
    deltaShuffle (genSeries c) =
      addTensor (pureTensor (genSeries c) oneSeries) (pureTensor oneSeries (genSeries c)) := by
  funext ⟨u, v⟩
  cases u with
  | nil =>
    cases v with
    | nil => simp [deltaShuffle, shuffle, sumRat, addTensor, pureTensor, genSeries, oneSeries]
    | cons b vs =>
      cases vs with
      | nil => simp [deltaShuffle, shuffle, sumRat, addTensor, pureTensor, genSeries, oneSeries]
      | cons b₂ vs₂ =>
        simp [deltaShuffle, shuffle, sumRat, addTensor, pureTensor, genSeries, oneSeries]
  | cons a us =>
    cases v with
    | nil =>
      cases us with
      | nil => simp [deltaShuffle, shuffle, sumRat, addTensor, pureTensor, genSeries, oneSeries]
      | cons a₂ us₂ =>
        simp [deltaShuffle, shuffle, sumRat, addTensor, pureTensor, genSeries, oneSeries]
    | cons b vs =>
      simp only [deltaShuffle, addTensor, pureTensor, oneSeries, mul_zero, zero_mul, add_zero]
      apply sumRat_map_eq_zero
      intro w hw
      have hlen := mem_shuffle_length (a :: us) (b :: vs) w hw
      have hne : w ≠ [c] := by
        intro h
        subst h
        simp only [List.length_cons, List.length_nil] at hlen
        omega
      simp [genSeries, hne]

private theorem shuffle_nil_right : ∀ u : WordXY, shuffle u [] = [u]
  | [] => by simp [shuffle]
  | _ :: _ => by simp [shuffle]

private theorem deltaShuffle_mul_eval :
    ∀ (u v : WordXY) (f g : Series XY),
      deltaShuffle (mulSeries f g) (u, v) = mulTensor (deltaShuffle f) (deltaShuffle g) (u, v)
  | [], v, f, g => by
    simp only [deltaShuffle, mulTensor, shuffle, splits, List.map_cons, List.map_nil, sumRat,
      add_zero, mulSeries]
  | a :: u, [], f, g => by
    simp only [deltaShuffle, mulTensor, shuffle_nil_right, splits, List.map_cons, List.map_nil,
      sumRat, add_zero, mulSeries, List.map_map, Function.comp_def]
  | a :: u, b :: v, f, g => by
    have ihA := deltaShuffle_mul_eval u (b :: v) (fun w => f (a :: w)) g
    have ihB := deltaShuffle_mul_eval (a :: u) v (fun w => f (b :: w)) g
    have hL : deltaShuffle (mulSeries f g) (a :: u, b :: v) =
        f [] * deltaShuffle g (a :: u, b :: v) +
        deltaShuffle (mulSeries (fun w => f (a :: w)) g) (u, b :: v) +
        deltaShuffle (mulSeries (fun w => f (b :: w)) g) (a :: u, v) := by
      simp only [deltaShuffle, shuffle, List.map_append, sumRat_append, List.map_map,
        Function.comp_def]
      have hL1 : sumRat ((shuffle u (b :: v)).map (fun w => mulSeries f g (a :: w))) =
          f [] * sumRat ((shuffle u (b :: v)).map (fun w => g (a :: w))) +
          sumRat ((shuffle u (b :: v)).map (fun w => mulSeries (fun r => f (a :: r)) g w)) := by
        have hstep : ∀ w : WordXY,
            mulSeries f g (a :: w) = f [] * g (a :: w) + mulSeries (fun r => f (a :: r)) g w := by
          intro w
          simp [mulSeries, splits, sumRat, List.map_map, Function.comp_def]
        rw [sumRat_map_congr _ _ _ (fun w _ => hstep w), sumRat_map_add, sumRat_map_mul_left]
      have hL2 : sumRat ((shuffle (a :: u) v).map (fun w => mulSeries f g (b :: w))) =
          f [] * sumRat ((shuffle (a :: u) v).map (fun w => g (b :: w))) +
          sumRat ((shuffle (a :: u) v).map (fun w => mulSeries (fun r => f (b :: r)) g w)) := by
        have hstep : ∀ w : WordXY,
            mulSeries f g (b :: w) = f [] * g (b :: w) + mulSeries (fun r => f (b :: r)) g w := by
          intro w
          simp [mulSeries, splits, sumRat, List.map_map, Function.comp_def]
        rw [sumRat_map_congr _ _ _ (fun w _ => hstep w), sumRat_map_add, sumRat_map_mul_left]
      rw [hL1, hL2, mul_add]
      set X1 := f [] * sumRat ((shuffle u (b :: v)).map (fun w => g (a :: w)))
      set X2 := f [] * sumRat ((shuffle (a :: u) v).map (fun w => g (b :: w)))
      set Y1 := sumRat ((shuffle u (b :: v)).map (fun w => mulSeries (fun r => f (a :: r)) g w))
      set Y2 := sumRat ((shuffle (a :: u) v).map (fun w => mulSeries (fun r => f (b :: r)) g w))
      rw [add_assoc X1 Y1 (X2 + Y2), ← add_assoc Y1 X2 Y2, add_comm Y1 X2,
          add_assoc X2 Y1 Y2, ← add_assoc X1 X2 (Y1 + Y2), ← add_assoc (X1 + X2) Y1 Y2]
    have hR : mulTensor (deltaShuffle f) (deltaShuffle g) (a :: u, b :: v) =
        f [] * deltaShuffle g (a :: u, b :: v) +
        mulTensor (deltaShuffle (fun w => f (a :: w))) (deltaShuffle g) (u, b :: v) +
        mulTensor (deltaShuffle (fun w => f (b :: w))) (deltaShuffle g) (a :: u, v) := by
      simp only [mulTensor, splits, List.map_cons, sumRat, List.map_map, Function.comp_def]
      have h00 : deltaShuffle f ([], []) * deltaShuffle g (a :: u, b :: v) =
          f [] * deltaShuffle g (a :: u, b :: v) := by
        simp [deltaShuffle, shuffle, sumRat]
      have h0b :
          sumRat ((splits v).map (fun q =>
            deltaShuffle f ([], b :: q.1) * deltaShuffle g (a :: u, q.2))) =
          sumRat ((splits v).map (fun q =>
            deltaShuffle (fun w => f (b :: w)) ([], q.1) * deltaShuffle g (a :: u, q.2))) := by
        apply sumRat_map_congr
        intro q _
        simp [deltaShuffle, shuffle, sumRat]
      have htail :
          sumRat ((splits u).map (fun p =>
            deltaShuffle f (a :: p.1, []) * deltaShuffle g (p.2, b :: v) +
            sumRat ((splits v).map (fun q =>
              deltaShuffle f (a :: p.1, b :: q.1) * deltaShuffle g (p.2, q.2))))) =
          sumRat ((splits u).map (fun p =>
            deltaShuffle (fun w => f (a :: w)) (p.1, []) * deltaShuffle g (p.2, b :: v) +
            sumRat ((splits v).map (fun q =>
              deltaShuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaShuffle g (p.2, q.2))))) +
          sumRat ((splits u).map (fun p =>
            sumRat ((splits v).map (fun q =>
              deltaShuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaShuffle g (p.2, q.2))))) := by
        rw [← sumRat_map_add]
        apply sumRat_map_congr
        intro p _
        have hp0 : deltaShuffle f (a :: p.1, []) = deltaShuffle (fun w => f (a :: w)) (p.1, []) := by
          simp [deltaShuffle, shuffle_nil_right, sumRat]
        have hsplit :
            sumRat ((splits v).map (fun q =>
              deltaShuffle f (a :: p.1, b :: q.1) * deltaShuffle g (p.2, q.2))) =
            sumRat ((splits v).map (fun q =>
              deltaShuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaShuffle g (p.2, q.2))) +
            sumRat ((splits v).map (fun q =>
              deltaShuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaShuffle g (p.2, q.2))) := by
          rw [← sumRat_map_add]
          apply sumRat_map_congr
          intro q _
          have hsh : deltaShuffle f (a :: p.1, b :: q.1) =
              deltaShuffle (fun w => f (a :: w)) (p.1, b :: q.1) +
              deltaShuffle (fun w => f (b :: w)) (a :: p.1, q.1) := by
            simp [deltaShuffle, shuffle, List.map_append, sumRat_append, List.map_map,
              Function.comp_def]
          rw [hsh, add_mul]
        rw [hp0, hsplit, add_assoc]
      rw [h00, h0b, htail]
      set X0 := f [] * deltaShuffle g (a :: u, b :: v)
      set B0 := sumRat ((splits v).map (fun q =>
        deltaShuffle (fun w => f (b :: w)) ([], q.1) * deltaShuffle g (a :: u, q.2)))
      set Aall := sumRat ((splits u).map (fun p =>
        deltaShuffle (fun w => f (a :: w)) (p.1, []) * deltaShuffle g (p.2, b :: v) +
        sumRat ((splits v).map (fun q =>
          deltaShuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaShuffle g (p.2, q.2)))))
      set Btail := sumRat ((splits u).map (fun p =>
        sumRat ((splits v).map (fun q =>
          deltaShuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaShuffle g (p.2, q.2)))))
      rw [add_assoc X0 B0 (Aall + Btail), ← add_assoc B0 Aall Btail, add_comm B0 Aall,
          add_assoc Aall B0 Btail, ← add_assoc X0 Aall (B0 + Btail)]
    rw [hL, hR, ihA, ihB]

private theorem deltaShuffle_mul (f g : Series XY) :
    deltaShuffle (mulSeries f g) = mulTensor (deltaShuffle f) (deltaShuffle g) := by
  funext ⟨u, v⟩
  exact deltaShuffle_mul_eval u v f g

/-! ## Section 3: Costuffle Coproduct Axioms -/

private theorem mem_stuffle_length_ge :
    ∀ (u v w : WordY), w ∈ stuffle u v → max u.length v.length ≤ w.length
  | [], v, w, hw => by
    simp only [stuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u, [], w, hw => by
    simp only [stuffle, List.mem_singleton] at hw
    subst hw
    simp
  | a :: u, b :: v, w, hw => by
    simp only [stuffle, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
    · have ih := mem_stuffle_length_ge u (b :: v) w' hw'
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mem_stuffle_length_ge (a :: u) v w' hw'
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mem_stuffle_length_ge u v w' hw'
      simp only [List.length_cons] at ih ⊢
      omega

private theorem deltaStuffle_one :
    deltaStuffle oneSeries = pureTensor oneSeries oneSeries := by
  funext ⟨u, v⟩
  cases u with
  | nil =>
    cases v with
    | nil => simp [deltaStuffle, stuffle, sumRat, pureTensor, oneSeries]
    | cons b vs =>
      simp [deltaStuffle, stuffle, sumRat, pureTensor, oneSeries]
  | cons a us =>
    cases v with
    | nil =>
      simp [deltaStuffle, stuffle, sumRat, pureTensor, oneSeries]
    | cons b vs =>
      simp only [deltaStuffle, pureTensor, oneSeries, mul_zero]
      apply sumRat_map_eq_zero
      intro w hw
      have hlen := mem_stuffle_length_ge (a :: us) (b :: vs) w hw
      cases w with
      | nil => simp at hlen
      | cons _ _ => rfl

private theorem sumRat_range_indicator (k m₀ : Nat) (P : Nat → Prop) [DecidablePred P]
    (hm₀ : m₀ < k) (hiff : ∀ m < k, P m ↔ m = m₀) :
    sumRat ((List.range k).map (fun m => if P m then (1 : ℚ) else 0)) = 1 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, sumRat_append, List.map_singleton]
    change sumRat ((List.range n).map (fun m => if P m then (1 : ℚ) else 0)) +
      ((if P n then (1 : ℚ) else 0) + 0) = 1
    rw [add_zero]
    by_cases hmn : m₀ = n
    · subst hmn
      have hzero : sumRat ((List.range m₀).map (fun m => if P m then (1 : ℚ) else 0)) = 0 := by
        apply sumRat_map_eq_zero
        intro m hm
        rw [List.mem_range] at hm
        have hnot : ¬ P m := by
          rw [hiff m (Nat.lt_succ_of_lt hm)]
          omega
        simp [hnot]
      have hlast : P m₀ := (hiff m₀ (Nat.lt_succ_self m₀)).mpr rfl
      rw [hzero, zero_add]
      simp [hlast]
    · have hm_lt : m₀ < n := by omega
      have hlast : ¬ P n := by
        rw [hiff n (Nat.lt_succ_self n)]
        exact Ne.symm hmn
      rw [ih hm_lt (fun m hm => hiff m (Nat.lt_succ_of_lt hm))]
      simp [hlast]

private theorem deltaStuffle_gen (k : Nat) :
    deltaStuffle (genSeries (yGen k)) = stuffleGenRHS k := by
  funext ⟨u, v⟩
  cases u with
  | nil =>
    cases v with
    | nil =>
      simp only [deltaStuffle, stuffle, stuffleGenRHS, pureTensor, genSeries, oneSeries, sumRat,
        List.map_cons, List.map_nil]
      have hsum : sumRat ((List.range k).map (fun _ => (0 : ℚ))) = 0 :=
        sumRat_map_eq_zero _ _ (fun _ _ => rfl)
      simp [hsum]
    | cons b vs =>
      simp only [deltaStuffle, stuffle, stuffleGenRHS, pureTensor, genSeries, oneSeries, sumRat,
        List.map_cons, List.map_nil]
      have hsum : sumRat ((List.range k).map (fun _ => (0 : ℚ))) = 0 :=
        sumRat_map_eq_zero _ _ (fun _ _ => rfl)
      simp [hsum]
  | cons a us =>
    cases v with
    | nil =>
      simp only [deltaStuffle, stuffle, stuffleGenRHS, pureTensor, genSeries, oneSeries, sumRat,
        List.map_cons, List.map_nil]
      have hsum : sumRat ((List.range k).map (fun _ => (0 : ℚ))) = 0 :=
        sumRat_map_eq_zero _ _ (fun _ _ => rfl)
      simp [hsum]
    | cons b vs =>
      cases us with
      | nil =>
        cases vs with
        | nil =>
          simp only [deltaStuffle, stuffle, stuffleGenRHS, pureTensor, genSeries, oneSeries,
            sumRat, mul_zero, zero_mul, zero_add, add_zero, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append]
          have hne1 : [a, b] ≠ [yGen k] := by simp
          have hne2 : [b, a] ≠ [yGen k] := by simp
          simp only [hne1, hne2, ↓reduceIte, zero_add]
          by_cases hadd : YIdx.add a b = yGen k
          · simp only [hadd, ↓reduceIte]
            have hk : a.pred + b.pred + 1 = k := by
              have := congrArg YIdx.pred hadd
              simpa [YIdx.add, yGen] using this
            symm
            have hcongr : sumRat ((List.range k).map (fun m =>
                (if [a] = [yGen m] then (1 : ℚ) else 0) *
                  (if [b] = [yGen (k - 1 - m)] then (1 : ℚ) else 0))) =
                sumRat ((List.range k).map (fun m =>
                  if a = yGen m ∧ b = yGen (k - 1 - m) then (1 : ℚ) else 0)) := by
              apply sumRat_map_congr
              intro m _
              by_cases h1 : a = yGen m <;> by_cases h2 : b = yGen (k - 1 - m) <;> simp [h1, h2]
            rw [hcongr]
            apply sumRat_range_indicator k a.pred (fun m => a = yGen m ∧ b = yGen (k - 1 - m))
            · omega
            · intro m hm
              constructor
              · rintro ⟨h1, _⟩
                have := congrArg YIdx.pred h1
                simpa [yGen] using this.symm
              · rintro rfl
                constructor
                · cases a; rfl
                · cases b
                  simp only [yGen]
                  congr 1
                  simp only at hk
                  omega
          · have hadd' : [YIdx.add a b] ≠ [yGen k] := fun h => hadd (List.cons.inj h).1
            simp only [hadd', ↓reduceIte]
            symm
            apply sumRat_map_eq_zero
            intro m hm
            rw [List.mem_range] at hm
            by_cases h1 : [a] = [yGen m]
            · have ha : a.pred = m := by
                have := congrArg YIdx.pred (List.cons.inj h1).1
                simpa [yGen] using this
              have h2 : [b] ≠ [yGen (k - 1 - m)] := by
                intro hb
                have hbp : b.pred = k - 1 - m := by
                  have := congrArg YIdx.pred (List.cons.inj hb).1
                  simpa [yGen] using this
                apply hadd
                cases a; cases b
                simp only [YIdx.add, yGen]
                congr 1
                simp only at ha hbp
                omega
              rw [if_neg h2, mul_zero]
            · simp [h1]
        | cons b₂ vs₂ =>
          simp only [deltaStuffle, stuffleGenRHS, pureTensor, genSeries, oneSeries, mul_zero,
            zero_mul, add_zero]
          have hL : sumRat ((stuffle [a] (b :: b₂ :: vs₂)).map (genSeries (yGen k))) = 0 := by
            apply sumRat_map_eq_zero
            intro w hw
            have hlen := mem_stuffle_length_ge [a] (b :: b₂ :: vs₂) w hw
            have hne : w ≠ [yGen k] := by
              intro h; subst h; simp only [List.length_cons, List.length_nil] at hlen; omega
            simp [genSeries, hne]
          have hR : sumRat ((List.range k).map (fun m =>
              (if [a] = [yGen m] then (1 : ℚ) else 0) *
                (if b :: b₂ :: vs₂ = [yGen (k - 1 - m)] then (1 : ℚ) else 0))) = 0 := by
            apply sumRat_map_eq_zero
            intro m _
            simp
          rw [hL, hR, zero_add]
      | cons a₂ us₂ =>
        simp only [deltaStuffle, stuffleGenRHS, pureTensor, genSeries, oneSeries, mul_zero,
          zero_mul, add_zero]
        have hL : sumRat ((stuffle (a :: a₂ :: us₂) (b :: vs)).map (genSeries (yGen k))) = 0 := by
          apply sumRat_map_eq_zero
          intro w hw
          have hlen := mem_stuffle_length_ge (a :: a₂ :: us₂) (b :: vs) w hw
          have hne : w ≠ [yGen k] := by
            intro h; subst h; simp only [List.length_cons, List.length_nil] at hlen; omega
          simp [genSeries, hne]
        have hR : sumRat ((List.range k).map (fun m =>
            (if a :: a₂ :: us₂ = [yGen m] then (1 : ℚ) else 0) *
              (if b :: vs = [yGen (k - 1 - m)] then (1 : ℚ) else 0))) = 0 := by
          apply sumRat_map_eq_zero
          intro m _
          simp
        rw [hL, hR, zero_add]

private theorem stuffle_nil_right : ∀ u : WordY, stuffle u [] = [u]
  | [] => by simp [stuffle]
  | _ :: _ => by simp [stuffle]

private theorem deltaStuffle_mul_eval :
    ∀ (u v : WordY) (f g : Series YIdx),
      deltaStuffle (mulSeries f g) (u, v) = mulTensor (deltaStuffle f) (deltaStuffle g) (u, v)
  | [], v, f, g => by
    simp only [deltaStuffle, mulTensor, stuffle, splits, List.map_cons, List.map_nil, sumRat,
      add_zero, mulSeries]
  | a :: u, [], f, g => by
    simp only [deltaStuffle, mulTensor, stuffle_nil_right, splits, List.map_cons, List.map_nil,
      sumRat, add_zero, mulSeries, List.map_map, Function.comp_def]
  | a :: u, b :: v, f, g => by
    have ihA := deltaStuffle_mul_eval u (b :: v) (fun w => f (a :: w)) g
    have ihB := deltaStuffle_mul_eval (a :: u) v (fun w => f (b :: w)) g
    have ihC := deltaStuffle_mul_eval u v (fun w => f (YIdx.add a b :: w)) g
    have hL : deltaStuffle (mulSeries f g) (a :: u, b :: v) =
        f [] * deltaStuffle g (a :: u, b :: v) +
        deltaStuffle (mulSeries (fun w => f (a :: w)) g) (u, b :: v) +
        deltaStuffle (mulSeries (fun w => f (b :: w)) g) (a :: u, v) +
        deltaStuffle (mulSeries (fun w => f (YIdx.add a b :: w)) g) (u, v) := by
      simp only [deltaStuffle, stuffle, List.map_append, sumRat_append, List.map_map,
        Function.comp_def]
      have hstep : ∀ (c : YIdx) (l : List WordY),
          sumRat (l.map (fun w => mulSeries f g (c :: w))) =
          f [] * sumRat (l.map (fun w => g (c :: w))) +
          sumRat (l.map (fun w => mulSeries (fun r => f (c :: r)) g w)) := by
        intro c l
        have h1 : ∀ w : WordY,
            mulSeries f g (c :: w) = f [] * g (c :: w) + mulSeries (fun r => f (c :: r)) g w := by
          intro w
          simp [mulSeries, splits, sumRat, List.map_map, Function.comp_def]
        rw [sumRat_map_congr _ _ _ (fun w _ => h1 w), sumRat_map_add, sumRat_map_mul_left]
      rw [hstep a _, hstep b _, hstep (YIdx.add a b) _, mul_add, mul_add]
      set X1 := f [] * sumRat ((stuffle u (b :: v)).map (fun w => g (a :: w)))
      set X2 := f [] * sumRat ((stuffle (a :: u) v).map (fun w => g (b :: w)))
      set X3 := f [] * sumRat ((stuffle u v).map (fun w => g (YIdx.add a b :: w)))
      set Y1 := sumRat ((stuffle u (b :: v)).map (fun w => mulSeries (fun r => f (a :: r)) g w))
      set Y2 := sumRat ((stuffle (a :: u) v).map (fun w => mulSeries (fun r => f (b :: r)) g w))
      set Y3 := sumRat ((stuffle u v).map (fun w => mulSeries (fun r => f (YIdx.add a b :: r)) g w))
      have hre1 : X1 + Y1 + (X2 + Y2) = X1 + X2 + Y1 + Y2 := by
        rw [add_assoc X1 Y1 (X2 + Y2), ← add_assoc Y1 X2 Y2, add_comm Y1 X2,
            add_assoc X2 Y1 Y2, ← add_assoc X1 X2 (Y1 + Y2), ← add_assoc (X1 + X2) Y1 Y2]
      rw [hre1]
      rw [add_assoc (X1 + X2) Y1 Y2, add_assoc (X1 + X2) (Y1 + Y2) (X3 + Y3),
          ← add_assoc (Y1 + Y2) X3 Y3, add_comm (Y1 + Y2) X3,
          add_assoc X3 (Y1 + Y2) Y3, ← add_assoc (X1 + X2) X3 ((Y1 + Y2) + Y3),
          ← add_assoc (X1 + X2 + X3) (Y1 + Y2) Y3, ← add_assoc (X1 + X2 + X3) Y1 Y2]
    have hR : mulTensor (deltaStuffle f) (deltaStuffle g) (a :: u, b :: v) =
        f [] * deltaStuffle g (a :: u, b :: v) +
        mulTensor (deltaStuffle (fun w => f (a :: w))) (deltaStuffle g) (u, b :: v) +
        mulTensor (deltaStuffle (fun w => f (b :: w))) (deltaStuffle g) (a :: u, v) +
        mulTensor (deltaStuffle (fun w => f (YIdx.add a b :: w))) (deltaStuffle g) (u, v) := by
      simp only [mulTensor, splits, List.map_cons, sumRat, List.map_map, Function.comp_def]
      have h00 : deltaStuffle f ([], []) * deltaStuffle g (a :: u, b :: v) =
          f [] * deltaStuffle g (a :: u, b :: v) := by
        simp [deltaStuffle, stuffle, sumRat]
      have h0b :
          sumRat ((splits v).map (fun q =>
            deltaStuffle f ([], b :: q.1) * deltaStuffle g (a :: u, q.2))) =
          sumRat ((splits v).map (fun q =>
            deltaStuffle (fun w => f (b :: w)) ([], q.1) * deltaStuffle g (a :: u, q.2))) := by
        apply sumRat_map_congr
        intro q _
        simp [deltaStuffle, stuffle, sumRat]
      have htail :
          sumRat ((splits u).map (fun p =>
            deltaStuffle f (a :: p.1, []) * deltaStuffle g (p.2, b :: v) +
            sumRat ((splits v).map (fun q =>
              deltaStuffle f (a :: p.1, b :: q.1) * deltaStuffle g (p.2, q.2))))) =
          sumRat ((splits u).map (fun p =>
            deltaStuffle (fun w => f (a :: w)) (p.1, []) * deltaStuffle g (p.2, b :: v) +
            sumRat ((splits v).map (fun q =>
              deltaStuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaStuffle g (p.2, q.2))))) +
          sumRat ((splits u).map (fun p =>
            sumRat ((splits v).map (fun q =>
              deltaStuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaStuffle g (p.2, q.2))))) +
          sumRat ((splits u).map (fun p =>
            sumRat ((splits v).map (fun q =>
              deltaStuffle (fun w => f (YIdx.add a b :: w)) (p.1, q.1) *
                deltaStuffle g (p.2, q.2))))) := by
        rw [← sumRat_map_add, ← sumRat_map_add]
        apply sumRat_map_congr
        intro p _
        have hp0 : deltaStuffle f (a :: p.1, []) =
            deltaStuffle (fun w => f (a :: w)) (p.1, []) := by
          simp [deltaStuffle, stuffle_nil_right, sumRat]
        have hsplit :
            sumRat ((splits v).map (fun q =>
              deltaStuffle f (a :: p.1, b :: q.1) * deltaStuffle g (p.2, q.2))) =
            sumRat ((splits v).map (fun q =>
              deltaStuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaStuffle g (p.2, q.2))) +
            sumRat ((splits v).map (fun q =>
              deltaStuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaStuffle g (p.2, q.2))) +
            sumRat ((splits v).map (fun q =>
              deltaStuffle (fun w => f (YIdx.add a b :: w)) (p.1, q.1) *
                deltaStuffle g (p.2, q.2))) := by
          rw [← sumRat_map_add, ← sumRat_map_add]
          apply sumRat_map_congr
          intro q _
          have hst : deltaStuffle f (a :: p.1, b :: q.1) =
              deltaStuffle (fun w => f (a :: w)) (p.1, b :: q.1) +
              deltaStuffle (fun w => f (b :: w)) (a :: p.1, q.1) +
              deltaStuffle (fun w => f (YIdx.add a b :: w)) (p.1, q.1) := by
            simp [deltaStuffle, stuffle, List.map_append, sumRat_append, List.map_map,
              Function.comp_def, add_assoc]
          rw [hst, add_mul, add_mul]
        rw [hp0, hsplit]
        set T0 := deltaStuffle (fun w => f (a :: w)) (p.1, []) * deltaStuffle g (p.2, b :: v)
        set T1 := sumRat ((splits v).map (fun q =>
          deltaStuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaStuffle g (p.2, q.2)))
        set T2 := sumRat ((splits v).map (fun q =>
          deltaStuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaStuffle g (p.2, q.2)))
        set T3 := sumRat ((splits v).map (fun q =>
          deltaStuffle (fun w => f (YIdx.add a b :: w)) (p.1, q.1) * deltaStuffle g (p.2, q.2)))
        rw [← add_assoc T0 (T1 + T2) T3, ← add_assoc T0 T1 T2]
      rw [h00, h0b, htail]
      set X0 := f [] * deltaStuffle g (a :: u, b :: v)
      set B0 := sumRat ((splits v).map (fun q =>
        deltaStuffle (fun w => f (b :: w)) ([], q.1) * deltaStuffle g (a :: u, q.2)))
      set Aall := sumRat ((splits u).map (fun p =>
        deltaStuffle (fun w => f (a :: w)) (p.1, []) * deltaStuffle g (p.2, b :: v) +
        sumRat ((splits v).map (fun q =>
          deltaStuffle (fun w => f (a :: w)) (p.1, b :: q.1) * deltaStuffle g (p.2, q.2)))))
      set Btail := sumRat ((splits u).map (fun p =>
        sumRat ((splits v).map (fun q =>
          deltaStuffle (fun w => f (b :: w)) (a :: p.1, q.1) * deltaStuffle g (p.2, q.2)))))
      set Call := sumRat ((splits u).map (fun p =>
        sumRat ((splits v).map (fun q =>
          deltaStuffle (fun w => f (YIdx.add a b :: w)) (p.1, q.1) * deltaStuffle g (p.2, q.2)))))
      rw [← add_assoc (X0 + B0) (Aall + Btail) Call]
      congr 1
      rw [add_assoc X0 B0 (Aall + Btail), ← add_assoc B0 Aall Btail, add_comm B0 Aall,
          add_assoc Aall B0 Btail, ← add_assoc X0 Aall (B0 + Btail)]
    rw [hL, hR, ihA, ihB, ihC]

private theorem deltaStuffle_mul (f g : Series YIdx) :
    deltaStuffle (mulSeries f g) = mulTensor (deltaStuffle f) (deltaStuffle g) := by
  funext ⟨u, v⟩
  exact deltaStuffle_mul_eval u v f g

/-! ## Section 4: Monomial Formula for `π̃_y` -/

private theorem encodeGen_append_inj (g₁ g₂ : YIdx) (r₁ r₂ : WordXY)
    (h : encodeGen g₁ ++ r₁ = encodeGen g₂ ++ r₂) : g₁ = g₂ ∧ r₁ = r₂ := by
  rcases g₁ with ⟨n₁⟩
  rcases g₂ with ⟨n₂⟩
  simp only [encodeGen, List.append_assoc, List.cons_append, List.nil_append] at h
  have aux : ∀ (a b : Nat),
      List.replicate a XY.x ++ XY.y :: r₁ = List.replicate b XY.x ++ XY.y :: r₂ →
      a = b ∧ r₁ = r₂ := by
    intro a
    induction a with
    | zero =>
      intro b hb
      cases b with
      | zero =>
        simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at hb
        exact ⟨rfl, hb.2⟩
      | succ b' =>
        simp [List.replicate_succ] at hb
    | succ a' ih =>
      intro b hb
      cases b with
      | zero =>
        simp [List.replicate_succ] at hb
      | succ b' =>
        simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at hb
        rcases ih b' hb.2 with ⟨heq, hr⟩
        exact ⟨congrArg Nat.succ heq, hr⟩
  rcases aux n₁ n₂ h with ⟨heq, hr⟩
  subst heq
  exact ⟨rfl, hr⟩

private theorem encodeWord_inj : ∀ {w₁ w₂ : WordY}, encodeWord w₁ = encodeWord w₂ → w₁ = w₂
  | [], [], _ => rfl
  | [], g :: _, h => by
    simp only [encodeWord, List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
      encodeGen] at h
    have hlen := congrArg List.length h
    simp at hlen
  | g :: _, [], h => by
    simp only [encodeWord, List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons,
      encodeGen] at h
    have hlen := congrArg List.length h
    simp at hlen
  | g₁ :: t₁, g₂ :: t₂, h => by
    simp only [encodeWord, List.map_cons, List.flatten_cons] at h
    rcases encodeGen_append_inj g₁ g₂ (encodeWord t₁) (encodeWord t₂) h with ⟨hg, ht⟩
    rw [hg, encodeWord_inj ht]

private theorem encodeWord_ne_append_x (v : WordY) (u : WordXY) :
    encodeWord v ≠ u ++ [XY.x] := by
  cases hrev : v.reverse with
  | nil =>
    have hv : v = [] := List.reverse_eq_nil_iff.mp hrev
    subst hv
    intro h
    have hlen := congrArg List.length h
    simp [encodeWord] at hlen
  | cons g rest =>
    have hv : v = rest.reverse ++ [g] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hv]
    simp only [encodeWord, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, encodeGen, ← List.append_assoc]
    intro h
    have hlast := congrArg List.getLast? h
    simp at hlast

private theorem piYtilde_monomial (w : WordY) (k : Nat) :
    piYtilde (fun u => if u = encodeWord w ++ List.replicate k XY.x then 1 else 0) =
      if k = 0 then (fun v => if v = w then 1 else 0) else zeroSeries := by
  cases k with
  | zero =>
    funext v
    simp only [piYtilde, List.replicate_zero, List.append_nil, ↓reduceIte]
    by_cases hvw : v = w
    · subst hvw; simp
    · have hne : encodeWord v ≠ encodeWord w := fun h => hvw (encodeWord_inj h)
      simp [hvw, hne]
  | succ k' =>
    funext v
    simp only [piYtilde, Nat.succ_ne_zero, ↓reduceIte, zeroSeries]
    have hne : encodeWord v ≠ encodeWord w ++ List.replicate (k' + 1) XY.x := by
      rw [List.replicate_succ', ← List.append_assoc]
      exact encodeWord_ne_append_x v (encodeWord w ++ List.replicate k' XY.x)
    simp [hne]

/-! ## Section 5: Infinitesimal Linearization of the EDS Comparison -/

private theorem corrTerm_oneSeries : corrTerm oneSeries = zeroSeries := by
  funext w
  simp only [corrTerm, zeroSeries]
  split
  · have hne : List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ [] := by simp
    cases h : List.replicate (w.length - 1) XY.x ++ [XY.y] with
    | nil => exact absurd h hne
    | cons _ _ => simp [oneSeries]
  · rfl

private theorem powDualSeries_zero_fst {α : Type} (c : Series α) :
    ∀ k : Nat, k ≥ 2 → powDualSeries (zeroSeries, c) k = (zeroSeries, zeroSeries)
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by
    simp only [powDualSeries, oneDualSeries, mulDualSeries,
      mulSeries_zero_left, mulSeries_zero_right, mulSeries_one_right, addSeries_zero_left]
  | k + 3, _ => by
    simp only [powDualSeries, mulDualSeries, mulSeries_zero_left, mulSeries_zero_right,
      addSeries_zero_left]

private theorem factNat_zero : factNat 0 = 1 := rfl
private theorem factNat_one : factNat 1 = 1 := rfl

private theorem expDualSeries_zero_fst {α : Type} (c : Series α) (hc0 : c [] = 0) :
    expDualSeries (zeroSeries, c) = (oneSeries, c) := by
  have h1 : powDualSeries (zeroSeries, c) 1 = (zeroSeries, c) := by
    simp [powDualSeries, oneDualSeries, mulDualSeries,
      mulSeries_zero_left, mulSeries_one_right, addSeries_zero_left]
  apply Prod.ext
  · funext w
    cases w with
    | nil =>
      simp [expDualSeries, List.range_succ, powDualSeries, oneDualSeries, factNat_zero,
        sumRat, oneSeries]
    | cons a t =>
      simp only [expDualSeries, List.length_cons]
      have hrange : List.range (t.length + 1 + 1) =
          0 :: 1 :: (List.range t.length).map (· + 2) := by
        rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hrange, List.map_cons, List.map_cons, List.map_map, sumRat, sumRat]
      have htail : sumRat ((List.range t.length).map (fun k =>
          (powDualSeries (zeroSeries, c) (k + 2)).1 (a :: t) / (factNat (k + 2) : ℚ))) = 0 := by
        apply sumRat_map_eq_zero
        intro k _
        rw [powDualSeries_zero_fst c (k + 2) (by omega)]
        simp [zeroSeries]
      change (powDualSeries (zeroSeries, c) 0).1 (a :: t) / (factNat 0 : ℚ) +
        ((powDualSeries (zeroSeries, c) 1).1 (a :: t) / (factNat 1 : ℚ) +
        sumRat ((List.range t.length).map (fun k =>
          (powDualSeries (zeroSeries, c) (k + 2)).1 (a :: t) / (factNat (k + 2) : ℚ)))) =
        oneSeries (a :: t)
      rw [htail, h1]
      simp [powDualSeries, oneDualSeries, oneSeries, zeroSeries, factNat_zero, factNat_one]
  · funext w
    cases w with
    | nil =>
      simp [expDualSeries, List.range_succ, powDualSeries, oneDualSeries, factNat_zero,
        sumRat, zeroSeries, hc0]
    | cons a t =>
      simp only [expDualSeries, List.length_cons]
      have hrange : List.range (t.length + 1 + 1) =
          0 :: 1 :: (List.range t.length).map (· + 2) := by
        rw [List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl
      rw [hrange, List.map_cons, List.map_cons, List.map_map, sumRat, sumRat]
      have htail : sumRat ((List.range t.length).map (fun k =>
          (powDualSeries (zeroSeries, c) (k + 2)).2 (a :: t) / (factNat (k + 2) : ℚ))) = 0 := by
        apply sumRat_map_eq_zero
        intro k _
        rw [powDualSeries_zero_fst c (k + 2) (by omega)]
        simp [zeroSeries]
      change (powDualSeries (zeroSeries, c) 0).2 (a :: t) / (factNat 0 : ℚ) +
        ((powDualSeries (zeroSeries, c) 1).2 (a :: t) / (factNat 1 : ℚ) +
        sumRat ((List.range t.length).map (fun k =>
          (powDualSeries (zeroSeries, c) (k + 2)).2 (a :: t) / (factNat (k + 2) : ℚ)))) =
        c (a :: t)
      rw [htail, h1]
      simp [powDualSeries, oneDualSeries, zeroSeries, factNat_zero, factNat_one]

private theorem piYtilde_oneSeries : piYtilde oneSeries = oneSeries := by
  funext w
  cases w with
  | nil => simp [piYtilde, encodeWord, oneSeries]
  | cons g t =>
    simp only [piYtilde, encodeWord, List.map_cons, List.flatten_cons, encodeGen]
    cases g.pred with
    | zero => simp [oneSeries]
    | succ n => simp [List.replicate_succ, oneSeries]

private theorem edsMapDual_infinitesimal (f : Series XY) :
    edsMapDual (oneSeries, f) = (oneSeries, piY f) := by
  have hc0 : corrTerm f [] = 0 := by simp [corrTerm, isY1PowerGe2]
  have hgam : gammaFactorDual (oneSeries, f) = (oneSeries, corrTerm f) := by
    simp only [gammaFactorDual, corrTerm_oneSeries]
    exact expDualSeries_zero_fst (corrTerm f) hc0
  simp only [edsMapDual, hgam, piYtilde_oneSeries, mulDualSeries,
    mulSeries_one_left, mulSeries_one_right, piY]

private theorem groupLikeShuffleDual_iff (f : Series XY) :
    IsGroupLikeShuffleDual (oneSeries, f) ↔ IsPrimShuffle f := by
  simp only [IsGroupLikeShuffleDual, pureDualTensor, IsPrimShuffle, Prod.mk.injEq]
  constructor
  · intro h
    rw [h.2, addTensor_comm]
  · intro h
    exact ⟨deltaShuffle_one, by rw [h, addTensor_comm]⟩

private theorem groupLikeStuffleDual_iff (g : Series YIdx) :
    IsGroupLikeStuffleDual (oneSeries, g) ↔ IsPrimStuffle g := by
  simp only [IsGroupLikeStuffleDual, pureDualTensor, IsPrimStuffle, Prod.mk.injEq]
  constructor
  · intro h
    rw [h.2, addTensor_comm]
  · intro h
    exact ⟨deltaStuffle_one, by rw [h, addTensor_comm]⟩

/-! ## Section 6: Necessity of the Correction Term -/

private theorem shuffle_singleton_replicate (c : XY) :
    ∀ m : Nat, shuffle [c] (List.replicate m c) = List.replicate (m + 1) (List.replicate (m + 1) c)
  | 0 => by simp [shuffle]
  | m + 1 => by
    rw [List.replicate_succ, shuffle, shuffle_singleton_replicate c m]
    simp [shuffle, List.replicate_succ]

private theorem encodeWord_replicate_y1 :
    ∀ n : Nat, encodeWord (List.replicate n y1) = List.replicate n XY.y
  | 0 => rfl
  | n + 1 => by
    simp [List.replicate_succ, encodeWord, encodeGen, y1]

private theorem piYtilde_primShuffle_y1_pow (f : Series XY) (hf : IsPrimShuffle f)
    (n : Nat) (hn : 2 ≤ n) : piYtilde f (List.replicate n y1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hev := congrFun hf ([XY.y], List.replicate (m + 1) XY.y)
  simp only [deltaShuffle, shuffle_singleton_replicate XY.y (m + 1), sumRat_map_replicate,
    addTensor, pureTensor] at hev
  have h1 : oneSeries (List.replicate (m + 1) XY.y) = 0 := by
    simp [List.replicate_succ, oneSeries]
  have h2 : oneSeries [XY.y] = 0 := rfl
  rw [h1, h2, mul_zero, zero_mul, add_zero] at hev
  have hne : ((m + 2 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : f (List.replicate (m + 2) XY.y) = 0 := by
    rcases mul_eq_zero.mp hev with hcast | hval
    · exact absurd hcast hne
    · exact hval
  simpa [piYtilde, encodeWord_replicate_y1 (m + 2)] using hf0

private theorem primStuffle_y1y1_eq (g : Series YIdx) (hg : IsPrimStuffle g) :
    g [y1, y1] = -(1 / 2 : ℚ) * g [y2] := by
  have hev := congrFun hg ([y1], [y1])
  simp only [deltaStuffle, stuffle, YIdx.add, y1, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, sumRat, add_zero, addTensor, pureTensor, oneSeries,
    mul_zero, zero_mul] at hev
  have h1 : g [⟨0⟩, ⟨0⟩] + g [⟨0⟩, ⟨0⟩] = (2 : ℚ) * g [⟨0⟩, ⟨0⟩] := by
    rw [← one_add_one_eq_two, add_mul, one_mul]
  have hsum : (2 : ℚ) * g [⟨0⟩, ⟨0⟩] + g [⟨1⟩] = 0 := by
    rw [← h1, add_assoc]
    exact hev
  have h2 : (2 : ℚ) * g [⟨0⟩, ⟨0⟩] = -g [⟨1⟩] := eq_neg_of_add_eq_zero_left hsum
  have hhalf : -(1 / 2 : ℚ) * g [⟨1⟩] = (1 / 2 : ℚ) * ((2 : ℚ) * g [⟨0⟩, ⟨0⟩]) := by
    rw [h2, mul_neg, neg_mul]
  have hsimp : (1 / 2 : ℚ) * ((2 : ℚ) * g [⟨0⟩, ⟨0⟩]) = g [⟨0⟩, ⟨0⟩] := by
    rw [← mul_assoc, rat_half_mul_two, one_mul]
  exact (hhalf.trans hsimp).symm

private theorem not_primStuffle_piYtilde_of_xy_ne_zero (f : Series XY)
    (hf : IsPrimShuffle f) (hxy : f [XY.x, XY.y] ≠ 0) : ¬ IsPrimStuffle (piYtilde f) := by
  intro hst
  have h1 := primStuffle_y1y1_eq (piYtilde f) hst
  have h0 : piYtilde f [y1, y1] = 0 := by
    simpa [List.replicate] using piYtilde_primShuffle_y1_pow f hf 2 (le_refl 2)
  rw [h0] at h1
  have hy2 : piYtilde f [y2] = f [XY.x, XY.y] := by
    simp [piYtilde, encodeWord, encodeGen, y2]
  rw [hy2] at h1
  rcases mul_eq_zero.mp h1.symm with hcoef | hval
  · exact rat_neg_half_ne_zero hcoef
  · exact hxy hval

/-! ## Section 7: Lie Closure and Explicit Low-Weight Witnesses `f2` and `f3` -/

private theorem deltaShuffle_sub (f g : Series XY) :
    deltaShuffle (subSeries f g) = fun uv => deltaShuffle f uv - deltaShuffle g uv := by
  funext uv
  exact sumRat_map_sub (shuffle uv.1 uv.2) f g

private theorem isPrimShuffle_sub {f g : Series XY}
    (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) : IsPrimShuffle (subSeries f g) := by
  funext uv
  rw [show deltaShuffle (subSeries f g) uv = deltaShuffle f uv - deltaShuffle g uv from
    congrFun (deltaShuffle_sub f g) uv, hf, hg]
  simp only [addTensor, pureTensor, subSeries]
  rw [sub_mul, mul_sub]
  set a := f uv.1 * oneSeries uv.2
  set b := oneSeries uv.1 * f uv.2
  set c := g uv.1 * oneSeries uv.2
  set d := oneSeries uv.1 * g uv.2
  rw [sub_eq_add_neg (a + b) (c + d), neg_add, sub_eq_add_neg a c, sub_eq_add_neg b d]
  rw [add_assoc a b (-c + -d), ← add_assoc b (-c) (-d), add_comm b (-c),
      add_assoc (-c) b (-d), ← add_assoc a (-c) (b + -d)]

private theorem isPrimShuffle_bracket {f g : Series XY}
    (hf : IsPrimShuffle f) (hg : IsPrimShuffle g) : IsPrimShuffle (bracketSeries f g) := by
  funext uv
  simp only [bracketSeries]
  rw [show deltaShuffle (subSeries (mulSeries f g) (mulSeries g f)) uv =
      deltaShuffle (mulSeries f g) uv - deltaShuffle (mulSeries g f) uv from
    congrFun (deltaShuffle_sub _ _) uv]
  rw [deltaShuffle_mul, deltaShuffle_mul, hf, hg]
  rw [mulTensor_add_left, mulTensor_add_right, mulTensor_add_right,
      mulTensor_add_left, mulTensor_add_right, mulTensor_add_right]
  rw [mulTensor_pureTensor, mulTensor_pureTensor, mulTensor_pureTensor, mulTensor_pureTensor,
      mulTensor_pureTensor, mulTensor_pureTensor, mulTensor_pureTensor, mulTensor_pureTensor]
  simp only [mulSeries_one_left, mulSeries_one_right]
  simp only [addTensor, pureTensor, subSeries]
  rw [sub_mul, mul_sub]
  set A1 := mulSeries f g uv.1 * oneSeries uv.2
  set A2 := mulSeries g f uv.1 * oneSeries uv.2
  set B1 := oneSeries uv.1 * mulSeries f g uv.2
  set B2 := oneSeries uv.1 * mulSeries g f uv.2
  set C1 := f uv.1 * g uv.2
  set C2 := g uv.1 * f uv.2
  have h1 : A1 + C1 + (C2 + B1) = (A1 + B1) + (C1 + C2) := by
    rw [add_assoc A1 C1 (C2 + B1), ← add_assoc C1 C2 B1, add_comm (C1 + C2) B1, ← add_assoc]
  have h2 : A2 + C2 + (C1 + B2) = (A2 + B2) + (C1 + C2) := by
    rw [add_assoc A2 C2 (C1 + B2), ← add_assoc C2 C1 B2, add_comm C2 C1,
        add_comm (C1 + C2) B2, ← add_assoc]
  rw [h1, h2, add_sub_add_right_eq_sub, sub_eq_add_neg (A1 + B1) (A2 + B2), neg_add,
      sub_eq_add_neg A1 A2, sub_eq_add_neg B1 B2]
  rw [add_assoc A1 B1 (-A2 + -B2), ← add_assoc B1 (-A2) (-B2), add_comm B1 (-A2),
      add_assoc (-A2) B1 (-B2), ← add_assoc A1 (-A2) (B1 + -B2)]

private theorem isPrimShuffle_f2 : IsPrimShuffle f2 :=
  isPrimShuffle_bracket (deltaShuffle_gen XY.x) (deltaShuffle_gen XY.y)

private theorem isPrimShuffle_f3 : IsPrimShuffle f3 :=
  isPrimShuffle_sub
    (isPrimShuffle_bracket (deltaShuffle_gen XY.x) isPrimShuffle_f2)
    (isPrimShuffle_bracket (deltaShuffle_gen XY.y) isPrimShuffle_f2)

private def weightY : WordY → Nat
  | [] => 0
  | g :: t => g.pred + 1 + weightY t

private theorem mem_stuffle_weight :
    ∀ (u v w : WordY), w ∈ stuffle u v → weightY w = weightY u + weightY v
  | [], v, w, hw => by
    simp only [stuffle, List.mem_singleton] at hw
    subst hw
    simp [weightY]
  | a :: u, [], w, hw => by
    simp only [stuffle, List.mem_singleton] at hw
    subst hw
    simp [weightY]
  | a :: u, b :: v, w, hw => by
    simp only [stuffle, List.mem_append, List.mem_map] at hw
    rcases hw with (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩) | ⟨w', hw', rfl⟩
    · have ih := mem_stuffle_weight u (b :: v) w' hw'
      simp only [weightY] at ih ⊢
      omega
    · have ih := mem_stuffle_weight (a :: u) v w' hw'
      simp only [weightY] at ih ⊢
      omega
    · have ih := mem_stuffle_weight u v w' hw'
      simp only [weightY, YIdx.add] at ih ⊢
      omega

private theorem weightY_eq_zero_iff : ∀ w : WordY, weightY w = 0 ↔ w = []
  | [] => by simp [weightY]
  | g :: t => by simp [weightY]

private theorem weightY_eq_one_iff : ∀ w : WordY, weightY w = 1 ↔ w = [y1]
  | [] => by simp [weightY]
  | ⟨p⟩ :: t => by
    simp only [weightY, y1, List.cons.injEq]
    constructor
    · intro h
      have hp : p = 0 := by omega
      have ht : weightY t = 0 := by omega
      exact ⟨by subst hp; rfl, (weightY_eq_zero_iff t).mp ht⟩
    · rintro ⟨hp, rfl⟩
      cases hp
      simp [weightY]

private theorem weightY_eq_two_iff : ∀ w : WordY, weightY w = 2 ↔ w = [y2] ∨ w = [y1, y1]
  | [] => by simp [weightY]
  | ⟨p⟩ :: t => by
    simp only [weightY, y1, y2]
    constructor
    · intro h
      by_cases hp : p = 0
      · subst hp
        have ht : weightY t = 1 := by omega
        right
        rw [(weightY_eq_one_iff t).mp ht]
        rfl
      · have hp1 : p = 1 := by omega
        subst hp1
        have ht : weightY t = 0 := by omega
        left
        rw [(weightY_eq_zero_iff t).mp ht]
    · rintro (h | h)
      · cases h; simp [weightY]
      · cases h; simp [weightY]

private theorem mulSeries_gen_eq (a : XY) (f : Series XY) (w : WordXY) :
    mulSeries (genSeries a) f w =
      match w with
      | [] => 0
      | c :: t => if c = a then f t else 0 := by
  cases w with
  | nil => simp [mulSeries, splits, sumRat, genSeries]
  | cons c t =>
    simp only [mulSeries, splits, List.map_cons, List.map_map, Function.comp_def, sumRat, genSeries]
    have h0 : (if ([] : WordXY) = [a] then (1 : ℚ) else 0) * f (c :: t) = 0 := by simp
    rw [h0, zero_add]
    cases t with
    | nil =>
      simp only [splits, List.map_cons, List.map_nil, sumRat, add_zero]
      by_cases hca : c = a <;> simp [hca]
    | cons d r =>
      simp only [splits, List.map_cons, List.map_map, Function.comp_def, sumRat]
      have htail : sumRat ((splits r).map (fun p =>
          (if c :: d :: p.1 = [a] then (1 : ℚ) else 0) * f p.2)) = 0 := by
        apply sumRat_map_eq_zero
        intro p _
        simp
      rw [htail, add_zero]
      by_cases hca : c = a <;> simp [hca]

private theorem mulSeries_right_gen_eq (f : Series XY) (a : XY) :
    ∀ w : WordXY, mulSeries f (genSeries a) w =
      match w.reverse with
      | [] => 0
      | c :: t => if c = a then f t.reverse else 0
  | [] => by simp [mulSeries, splits, sumRat, genSeries]
  | b :: w' => by
    simp only [mulSeries, splits, List.map_cons, List.map_map, Function.comp_def, sumRat]
    have ih := mulSeries_right_gen_eq (fun u => f (b :: u)) a w'
    cases w' with
    | nil =>
      simp only [splits, List.map_cons, List.map_nil, sumRat, genSeries, List.reverse_cons,
        List.reverse_nil, List.nil_append, add_zero]
      have hne : ([] : WordXY) ≠ [a] := by simp
      simp only [hne, ↓reduceIte, mul_zero, add_zero]
      by_cases hba : b = a <;> simp [hba]
    | cons d r =>
      have h0 : f [] * genSeries a (b :: d :: r) = 0 := by simp [genSeries]
      rw [h0, zero_add]
      change mulSeries (fun u => f (b :: u)) (genSeries a) (d :: r) = _
      rw [ih]
      rw [List.reverse_cons (a := b) (as := d :: r)]
      cases hrev : (d :: r).reverse with
      | nil =>
        exact absurd (List.reverse_eq_nil_iff.mp hrev) (List.cons_ne_nil d r)
      | cons c t =>
        simp [List.reverse_append]

private theorem f2_eval (w : WordXY) :
    f2 w = if w = [XY.x, XY.y] then 1 else if w = [XY.y, XY.x] then -1 else 0 := by
  simp only [f2, bracketSeries, subSeries, lieX, lieY, mulSeries_gen_eq, genSeries]
  cases w with
  | nil => simp
  | cons a t =>
    cases a <;> cases t with
    | nil => simp
    | cons b r =>
      cases b <;> cases r with
      | nil => simp
      | cons _ _ => simp

private theorem f3_eval (w : WordXY) :
    f3 w =
      if w = [XY.x, XY.x, XY.y] then 1
      else if w = [XY.x, XY.y, XY.x] then -2
      else if w = [XY.y, XY.x, XY.x] then 1
      else if w = [XY.y, XY.x, XY.y] then -2
      else if w = [XY.y, XY.y, XY.x] then 1
      else if w = [XY.x, XY.y, XY.y] then 1
      else 0 := by
  simp only [f3, subSeries, bracketSeries, lieX, lieY, mulSeries_gen_eq, mulSeries_right_gen_eq,
    f2_eval]
  cases w with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => cases a <;> simp
    | cons b r =>
      cases r with
      | nil => cases a <;> cases b <;> simp
      | cons c s =>
        cases s with
        | nil =>
          cases a <;> cases b <;> cases c <;>
            simp [sub_eq_add_neg, rat_neg_one_add_neg_one]
        | cons d u =>
          have hlen4 : (a :: b :: c :: d :: u).reverse.length = u.length + 4 := by simp
          cases hrev : (a :: b :: c :: d :: u).reverse with
          | nil => simp [hrev] at hlen4
          | cons e rest =>
            have hrest_len : rest.reverse.length = u.length + 3 := by
              rw [hrev] at hlen4
              simp only [List.length_cons, List.length_reverse] at hlen4 ⊢
              omega
            have hne2a : rest.reverse ≠ [XY.x, XY.y] := by
              intro h; rw [h] at hrest_len; simp at hrest_len
            have hne2b : rest.reverse ≠ [XY.y, XY.x] := by
              intro h; rw [h] at hrest_len; simp at hrest_len
            cases a <;> cases e <;> simp [hne2a, hne2b]

private theorem encodeWord_length_eq_weightY :
    ∀ w : WordY, (encodeWord w).length = weightY w
  | [] => rfl
  | g :: t => by
    simp only [encodeWord, List.map_cons, List.flatten_cons, List.length_append, encodeGen,
      List.length_replicate, List.length_singleton, weightY]
    have ih := encodeWord_length_eq_weightY t
    simp only [encodeWord] at ih
    omega

private theorem piY_f2_support (w : WordY) (hw : weightY w ≠ 2) : piY f2 w = 0 := by
  simp only [piY, addSeries, piYtilde, corrTerm, f2_eval]
  have h1 : encodeWord w ≠ [XY.x, XY.y] := by
    intro h
    have := congrArg List.length h
    rw [encodeWord_length_eq_weightY] at this
    exact hw this
  have h2 : encodeWord w ≠ [XY.y, XY.x] := by
    intro h
    have := congrArg List.length h
    rw [encodeWord_length_eq_weightY] at this
    exact hw this
  simp only [h1, h2, ↓reduceIte, zero_add]
  split
  · rename_i hy1
    have hall : ∀ g ∈ w, g = y1 := by
      simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hy1
      exact hy1.2
    have hwt : weightY w = w.length := by
      clear hw h1 h2 hy1
      induction w with
      | nil => rfl
      | cons g t ih =>
        have hg : g = y1 := hall g (List.mem_cons_self ..)
        subst hg
        simp [weightY, y1, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
        omega
    have hne1 : List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ [XY.x, XY.y] := by
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    have hne2 : List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ [XY.y, XY.x] := by
      intro h
      have hlast := congrArg List.getLast? h
      simp at hlast
    simp [hne1, hne2]
  · rfl

private theorem piY_f3_support (w : WordY) (hw : weightY w ≠ 3) : piY f3 w = 0 := by
  simp only [piY, addSeries, piYtilde, corrTerm, f3_eval]
  have hne_len : ∀ u : WordXY, u.length = 3 → encodeWord w ≠ u := by
    intro u hu h
    have := congrArg List.length h
    rw [encodeWord_length_eq_weightY, hu] at this
    exact hw this
  simp only [hne_len [XY.x, XY.x, XY.y] rfl, hne_len [XY.x, XY.y, XY.x] rfl,
    hne_len [XY.y, XY.x, XY.x] rfl, hne_len [XY.y, XY.x, XY.y] rfl,
    hne_len [XY.y, XY.y, XY.x] rfl, hne_len [XY.x, XY.y, XY.y] rfl, ↓reduceIte, zero_add]
  split
  · rename_i hy1
    have hall : ∀ g ∈ w, g = y1 := by
      simp only [isY1PowerGe2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hy1
      exact hy1.2
    have hwt : weightY w = w.length := by
      clear hw hne_len hy1
      induction w with
      | nil => rfl
      | cons g t ih =>
        have hg : g = y1 := hall g (List.mem_cons_self ..)
        subst hg
        simp [weightY, y1, ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
        omega
    have hlen_ne : (List.replicate (w.length - 1) XY.x ++ [XY.y]).length ≠ 3 := by
      simp
      omega
    have hne3 : ∀ u : WordXY, u.length = 3 →
        List.replicate (w.length - 1) XY.x ++ [XY.y] ≠ u := by
      intro u hu h
      exact hlen_ne (by rw [h, hu])
    simp [hne3 [XY.x, XY.x, XY.y] rfl, hne3 [XY.x, XY.y, XY.x] rfl,
      hne3 [XY.y, XY.x, XY.x] rfl, hne3 [XY.y, XY.x, XY.y] rfl,
      hne3 [XY.y, XY.y, XY.x] rfl, hne3 [XY.x, XY.y, XY.y] rfl]
  · rfl

private theorem piY_f2_y1y1 : piY f2 [y1, y1] = -1 / 2 := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, f2_eval]

private theorem piY_f2_y2 : piY f2 [y2] = 1 := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, y2, f2_eval]

private theorem piY_f3_y1y2 : piY f3 [y1, y2] = -2 := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, y2, f3_eval]

private theorem piY_f3_y2y1 : piY f3 [y2, y1] = 1 := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, y2, f3_eval]

private theorem piY_f3_y3 : piY f3 [yGen 2] = 1 := by
  simp [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, yGen, f3_eval]

private theorem piY_f3_y1y1y1 : piY f3 [y1, y1, y1] = 1 / 3 := by
  simp only [piY, addSeries, piYtilde, corrTerm, isY1PowerGe2, encodeWord, encodeGen, y1, f3_eval,
    List.length_cons, List.length_nil, List.all_cons, List.all_nil, decide_true, Bool.and_self,
    ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.replicate_zero, List.nil_append, Nat.reduceAdd, Nat.reduceSub, List.replicate_succ,
    List.cons_append, zero_add, one_mul]
  have hne : ∀ u : WordXY, u ∈ [[XY.x, XY.x, XY.y], [XY.x, XY.y, XY.x], [XY.y, XY.x, XY.x],
      [XY.y, XY.x, XY.y], [XY.y, XY.y, XY.x], [XY.x, XY.y, XY.y]] → [XY.y, XY.y, XY.y] ≠ u := by
    intro u hu
    rcases (by simpa using hu) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [hne [XY.x, XY.x, XY.y] (by simp), hne [XY.x, XY.y, XY.x] (by simp),
    hne [XY.y, XY.x, XY.x] (by simp), hne [XY.y, XY.x, XY.y] (by simp),
    hne [XY.y, XY.y, XY.x] (by simp), hne [XY.x, XY.y, XY.y] (by simp), ↓reduceIte, zero_add]
  have hsq : (-1 : ℚ) ^ 2 = 1 := by rw [sq, neg_mul_neg, one_mul]
  rw [hsq]
  rfl

private theorem isPrimStuffle_piY_f2 : IsPrimStuffle (piY f2) := by
  funext ⟨u, v⟩
  cases u with
  | nil =>
    have h0 : piY f2 [] = 0 := piY_f2_support [] (by simp [weightY])
    simp [deltaStuffle, stuffle, sumRat, addTensor, pureTensor, oneSeries, h0]
  | cons a us =>
    cases v with
    | nil =>
      have h0 : piY f2 [] = 0 := piY_f2_support [] (by simp [weightY])
      simp [deltaStuffle, stuffle, sumRat, addTensor, pureTensor, oneSeries, h0]
    | cons b vs =>
      simp only [deltaStuffle, addTensor, pureTensor, oneSeries, mul_zero, zero_mul, add_zero]
      by_cases hwt : weightY (a :: us) + weightY (b :: vs) = 2
      · have hu1 : weightY (a :: us) = 1 := by
          have : 1 ≤ weightY (a :: us) := by simp [weightY]; omega
          have : 1 ≤ weightY (b :: vs) := by simp [weightY]; omega
          omega
        have hv1 : weightY (b :: vs) = 1 := by omega
        rw [(weightY_eq_one_iff (a :: us)).mp hu1, (weightY_eq_one_iff (b :: vs)).mp hv1]
        have hst : stuffle [y1] [y1] = [[y1, y1], [y1, y1], [y2]] := by simp [stuffle, YIdx.add, y1, y2]
        rw [hst]
        simp only [List.map_cons, List.map_nil, sumRat, add_zero, piY_f2_y1y1, piY_f2_y2]
        exact rat_half_sum_zero
      · apply sumRat_map_eq_zero
        intro w hw
        apply piY_f2_support
        rw [mem_stuffle_weight _ _ _ hw]
        exact hwt

private theorem isPrimStuffle_piY_f3 : IsPrimStuffle (piY f3) := by
  funext ⟨u, v⟩
  cases u with
  | nil =>
    have h0 : piY f3 [] = 0 := piY_f3_support [] (by simp [weightY])
    simp [deltaStuffle, stuffle, sumRat, addTensor, pureTensor, oneSeries, h0]
  | cons a us =>
    cases v with
    | nil =>
      have h0 : piY f3 [] = 0 := piY_f3_support [] (by simp [weightY])
      simp [deltaStuffle, stuffle, sumRat, addTensor, pureTensor, oneSeries, h0]
    | cons b vs =>
      simp only [deltaStuffle, addTensor, pureTensor, oneSeries, mul_zero, zero_mul, add_zero]
      by_cases hwt : weightY (a :: us) + weightY (b :: vs) = 3
      · have hposU : 1 ≤ weightY (a :: us) := by simp [weightY]; omega
        have hposV : 1 ≤ weightY (b :: vs) := by simp [weightY]; omega
        have hcases : (weightY (a :: us) = 1 ∧ weightY (b :: vs) = 2) ∨
            (weightY (a :: us) = 2 ∧ weightY (b :: vs) = 1) := by omega
        rcases hcases with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
        · rw [(weightY_eq_one_iff (a :: us)).mp hu1]
          rcases (weightY_eq_two_iff (b :: vs)).mp hv2 with h2 | h2 <;> rw [h2]
          · have hst : stuffle [y1] [y2] = [[y1, y2], [y2, y1], [yGen 2]] := by simp [stuffle, YIdx.add, y1, y2, yGen]
            rw [hst]
            simp only [List.map_cons, List.map_nil, sumRat, add_zero, piY_f3_y1y2, piY_f3_y2y1,
              piY_f3_y3]
            rw [← add_assoc]
            exact rat_neg_two_add_one_add_one
          · have hst : stuffle [y1] [y1, y1] =
                [[y1, y1, y1], [y1, y1, y1], [y1, y1, y1], [y1, y2], [y2, y1]] := by simp [stuffle, YIdx.add, y1, y2]
            rw [hst]
            simp only [List.map_cons, List.map_nil, sumRat, add_zero, piY_f3_y1y1y1, piY_f3_y1y2,
              piY_f3_y2y1]
            exact rat_third_sum_zero
        · rw [(weightY_eq_one_iff (b :: vs)).mp hv1]
          rcases (weightY_eq_two_iff (a :: us)).mp hu2 with h2 | h2 <;> rw [h2]
          · have hst : stuffle [y2] [y1] = [[y2, y1], [y1, y2], [yGen 2]] := by simp [stuffle, YIdx.add, y1, y2, yGen]
            rw [hst]
            simp only [List.map_cons, List.map_nil, sumRat, add_zero, piY_f3_y1y2, piY_f3_y2y1,
              piY_f3_y3]
            rw [← add_assoc, add_comm (1 : ℚ) (-2 : ℚ)]
            exact rat_neg_two_add_one_add_one
          · have hst : stuffle [y1, y1] [y1] =
                [[y1, y1, y1], [y1, y1, y1], [y1, y2], [y1, y1, y1], [y2, y1]] := by simp [stuffle, YIdx.add, y1, y2]
            rw [hst]
            simp only [List.map_cons, List.map_nil, sumRat, add_zero, piY_f3_y1y1y1, piY_f3_y1y2,
              piY_f3_y2y1]
            rw [add_comm (-2 : ℚ) ((1 / 3 : ℚ) + 1), add_assoc (1 / 3 : ℚ) 1 (-2 : ℚ),
                add_comm (1 : ℚ) (-2 : ℚ)]
            exact rat_third_sum_zero
      · apply sumRat_map_eq_zero
        intro w hw
        apply piY_f3_support
        rw [mem_stuffle_weight _ _ _ hw]
        exact hwt

private theorem not_primStuffle_piYtilde_f2 : ¬ IsPrimStuffle (piYtilde f2) := by
  apply not_primStuffle_piYtilde_of_xy_ne_zero f2 isPrimShuffle_f2
  rw [f2_eval]
  simp

private theorem not_primStuffle_piYtilde_f3 : ¬ IsPrimStuffle (piYtilde f3) := by
  intro hst
  have hev := congrFun hst ([y1], [y1, y1])
  have hstL : stuffle [y1] [y1, y1] =
      [[y1, y1, y1], [y1, y1, y1], [y1, y1, y1], [y1, y2], [y2, y1]] := by simp [stuffle, YIdx.add, y1, y2]
  simp only [deltaStuffle, hstL, addTensor, pureTensor, oneSeries, mul_zero, zero_mul, add_zero,
    List.map_cons, List.map_nil, sumRat] at hev
  have h1 : piYtilde f3 [y1, y1, y1] = 0 := by
    simp [piYtilde, encodeWord, encodeGen, y1, f3_eval]
  have h2 : piYtilde f3 [y1, y2] = -2 := by
    simp [piYtilde, encodeWord, encodeGen, y1, y2, f3_eval]
  have h3 : piYtilde f3 [y2, y1] = 1 := by
    simp [piYtilde, encodeWord, encodeGen, y1, y2, f3_eval]
  rw [h1, h2, h3, zero_add, zero_add, zero_add, rat_neg_two_add_one] at hev
  exact neg_ne_zero.mpr one_ne_zero hev

end OMA.P_mo_350906

theorem OMA.solution : type_of% @OMA.S_mo_350906.main := by
  refine ⟨⟨OMA.P_mo_350906.deltaShuffle_one,
      OMA.P_mo_350906.deltaShuffle_gen OMA.S_mo_350906.XY.x,
      OMA.P_mo_350906.deltaShuffle_gen OMA.S_mo_350906.XY.y,
      OMA.P_mo_350906.deltaShuffle_mul⟩,
    ⟨OMA.P_mo_350906.deltaStuffle_one,
      OMA.P_mo_350906.deltaStuffle_gen,
      OMA.P_mo_350906.deltaStuffle_mul⟩,
    OMA.P_mo_350906.piYtilde_monomial,
    fun f => ⟨OMA.P_mo_350906.groupLikeShuffleDual_iff f,
      OMA.P_mo_350906.edsMapDual_infinitesimal f,
      by rw [OMA.P_mo_350906.edsMapDual_infinitesimal f]
         exact OMA.P_mo_350906.groupLikeStuffleDual_iff (OMA.S_mo_350906.piY f)⟩,
    ⟨OMA.P_mo_350906.piYtilde_primShuffle_y1_pow,
      OMA.P_mo_350906.primStuffle_y1y1_eq,
      OMA.P_mo_350906.not_primStuffle_piYtilde_of_xy_ne_zero⟩,
    ⟨⟨OMA.P_mo_350906.isPrimShuffle_f2,
        OMA.P_mo_350906.not_primStuffle_piYtilde_f2,
        OMA.P_mo_350906.isPrimStuffle_piY_f2⟩,
      ⟨OMA.P_mo_350906.isPrimShuffle_f3,
        OMA.P_mo_350906.not_primStuffle_piYtilde_f3,
        OMA.P_mo_350906.isPrimStuffle_piY_f3⟩⟩⟩
