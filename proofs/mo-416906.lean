import OMAStatements.S_mo_416906
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace OMA.S_mo_416906

theorem aux_flat (bs : List ℕ) :
    List.flatMap (fun a : ℕ => [(a : ℚ)]) bs = bs.map (fun a : ℕ => (a : ℚ)) := by
  induction bs with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

theorem aux_lift (bs : List ℕ) :
    (do let a ← bs; pure (a : ℚ) : List ℚ) = bs.map (fun a : ℕ => (a : ℚ)) := by
  exact aux_flat bs

theorem aux_vcons (a : ℕ) (bs : List ℕ) : vandermonde (a :: bs) =
    (bs.map (fun b : ℕ => (a : ℚ) - b)).prod * vandermonde bs := by
  rw [vandermonde, aux_lift, List.map_map]; rfl

theorem aux_len_le_sum (μ : List ℕ) (hpos : ∀ a ∈ μ, 0 < a) : μ.length ≤ μ.sum := by
  induction μ with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have h1 := hpos a (by simp)
    have h2 := ih (fun x hx => hpos x (by simp [hx]))
    omega

theorem aux_shift_lt (μ : List ℕ) (hp : μ.Pairwise (fun a b => b ≤ a)) (a : ℕ)
    (ha : ∀ x ∈ μ, x ≤ a) : ∀ b ∈ shifted μ, b < a + μ.length := by
  induction μ with
  | nil => simp [shifted]
  | cons x t ih =>
    intro b hb
    rw [List.pairwise_cons] at hp
    simp only [shifted, List.mem_cons] at hb
    simp only [List.length_cons]
    rcases hb with hb | hb
    · have := ha x (by simp)
      omega
    · have := ih hp.2 (fun y hy => ha y (by simp [hy])) b hb
      omega

theorem aux_vand_nonneg (μ : List ℕ) (hp : μ.Pairwise (fun a b => b ≤ a)) :
    0 ≤ vandermonde (shifted μ) := by
  induction μ with
  | nil => simp [shifted, vandermonde]
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    simp only [shifted]
    rw [aux_vcons]
    apply mul_nonneg _ (ih hp.2)
    apply List.prod_nonneg
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    have := aux_shift_lt t hp.2 x (fun y hy => hp.1 y hy) b hb
    have : (b : ℚ) < (x : ℚ) + t.length := by exact_mod_cast this
    push_cast
    linarith

theorem aux_dim_nonneg (μ : List ℕ) (hp : μ.Pairwise (fun a b => b ≤ a)) :
    0 ≤ dimension μ := by
  unfold dimension
  apply div_nonneg
  · exact mul_nonneg (by positivity) (aux_vand_nonneg μ hp)
  · apply List.prod_nonneg
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨b, _, rfl⟩ := hc
    positivity

theorem aux_prod_bound (μ : List ℕ) (hp : μ.Pairwise (fun a b => b ≤ a)) (T : ℕ)
    (hT : ∀ x ∈ μ, x ≤ T) :
    0 ≤ ((shifted μ).map (fun b : ℕ => (T : ℚ) + μ.length - b)).prod ∧
    ((shifted μ).map (fun b : ℕ => (T : ℚ) + μ.length - b)).prod ≤
      ((T + μ.length).factorial : ℚ) / (T.factorial : ℚ) := by
  induction μ generalizing T with
  | nil =>
    simp only [shifted, List.map_nil, List.prod_nil, List.length_nil, add_zero]
    rw [div_self (by positivity)]; simp
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    have hxT := hT x (by simp)
    have ih' := ih hp.2 (T + 1) (fun y hy => le_trans (hp.1 y hy) (by omega))
    simp only [shifted, List.map_cons, List.prod_cons, List.length_cons]
    have e : (shifted t).map (fun b : ℕ => (T : ℚ) + ((t.length + 1 : ℕ) : ℚ) - b) =
        (shifted t).map (fun b : ℕ => ((T + 1 : ℕ) : ℚ) + t.length - b) := by
      apply List.map_congr_left
      intro b _
      push_cast; ring
    rw [e]
    have hf : (T : ℚ) + ((t.length + 1 : ℕ) : ℚ) - ((x + t.length : ℕ) : ℚ) =
        (T : ℚ) + 1 - x := by push_cast; ring
    rw [hf]
    have hx0 : (0 : ℚ) ≤ (T : ℚ) + 1 - x := by
      have : (x : ℚ) ≤ T := by exact_mod_cast hxT
      linarith
    have hx1 : (T : ℚ) + 1 - x ≤ (T : ℚ) + 1 := by
      have : (0 : ℚ) ≤ x := by positivity
      linarith
    refine ⟨mul_nonneg hx0 ih'.1, ?_⟩
    calc (T + 1 - x : ℚ) * ((shifted t).map (fun b : ℕ => ((T + 1 : ℕ) : ℚ) + t.length - b)).prod
        ≤ ((T : ℚ) + 1) * (((T + 1 + t.length).factorial : ℚ) / ((T + 1).factorial : ℚ)) :=
          mul_le_mul hx1 ih'.2 ih'.1 (by positivity)
      _ = ((T + (t.length + 1)).factorial : ℚ) / (T.factorial : ℚ) := by
          rw [show T + 1 + t.length = T + (t.length + 1) by omega, Nat.factorial_succ]
          push_cast
          field_simp

theorem aux_dim_cons (μ : List ℕ) (T : ℕ) :
    dimension (T :: μ) = ((T + μ.sum).factorial : ℚ) *
      ((shifted μ).map (fun b : ℕ => (T : ℚ) + μ.length - b)).prod /
      ((T + μ.length).factorial : ℚ) * (dimension μ / (μ.sum.factorial : ℚ)) := by
  unfold dimension
  simp only [shifted, List.sum_cons, List.map_cons, List.prod_cons]
  rw [aux_vcons]
  have e : (shifted μ).map (fun b : ℕ => ((T + μ.length : ℕ) : ℚ) - b) =
      (shifted μ).map (fun b : ℕ => (T : ℚ) + μ.length - b) := by
    apply List.map_congr_left
    intro b _
    push_cast; ring
  rw [e]
  have h1 : ((μ.sum.factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (((shifted μ).map (fun a => (a.factorial : ℚ))).prod) ≠ 0 := by
    refine (List.prod_pos ?_).ne'
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨b, _, rfl⟩ := hc
    positivity
  have h3 : (((T + μ.length).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

theorem aux_eval (μ : List ℕ) (hpos : ∀ a ∈ μ, 0 < a) (m : ℕ) (hm : μ.sum ≤ m) :
    (fixedPointFormula μ).eval (m : ℚ) = dimension ((m - μ.sum) :: μ) := by
  have hl := aux_len_le_sum μ hpos
  rw [aux_dim_cons, Nat.sub_add_cancel hm]
  unfold fixedPointFormula
  rw [eval_mul, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, eval_list_prod]
  try rw [aux_lift]
  rw [List.map_map, List.map_map]
  have hT : m - μ.sum + μ.length = m - (μ.sum - μ.length) := by omega
  have hd := Nat.factorial_mul_descFactorial (show μ.sum - μ.length ≤ m by omega)
  rw [← hT] at hd
  have e : (shifted μ).map ((eval (m : ℚ) ∘ fun a : ℚ => X - C (((μ.sum - μ.length : ℕ) : ℚ) + a))
      ∘ fun a : ℕ => (a : ℚ)) =
      (shifted μ).map (fun b : ℕ => ((m - μ.sum : ℕ) : ℚ) + μ.length - b) := by
    apply List.map_congr_left
    intro b _
    simp only [Function.comp, eval_sub, eval_X, eval_C]
    rw [Nat.cast_sub hm, Nat.cast_sub hl]
    ring
  rw [e]
  have hf : ((m - μ.sum + μ.length).factorial : ℚ) ≠ 0 := by positivity
  have hd' : (m.descFactorial (μ.sum - μ.length) : ℚ) =
      (m.factorial : ℚ) / ((m - μ.sum + μ.length).factorial : ℚ) := by
    rw [eq_div_iff hf, ← hd]; push_cast; ring
  rw [hd']
  ring

theorem aux_part1 (μ : List ℕ) (p : ℚ[X]) (hp : μ.Pairwise (fun a b => b ≤ a))
    (hpos : ∀ a ∈ μ, 0 < a) (hs : IsFixedPointSpecialization μ p) :
    p = fixedPointFormula μ ∧
      ∀ m : ℕ, μ.sum + μ.headD 0 ≤ m →
        |p.eval (m : ℚ)| ≤ (m.choose μ.sum : ℚ) * dimension μ := by
  constructor
  · apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ ((Set.Ici_infinite (μ.sum + μ.headD 0)).image
      (Nat.cast_injective (R := ℚ)).injOn)
    rintro _ ⟨m, hm, rfl⟩
    simp only [Set.mem_setOf_eq]
    rw [hs m hm, aux_eval μ hpos m (by simp at hm; omega)]
  · intro m hm
    rw [hs m hm, aux_dim_cons]
    have hk : μ.sum ≤ m := by omega
    have hhead : ∀ x ∈ μ, x ≤ m - μ.sum := by
      intro x hx
      cases μ with
      | nil => simp at hx
      | cons a t =>
        rw [List.pairwise_cons] at hp
        simp only [List.headD_cons] at hm
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · have := hp.1 x hx; omega
    obtain ⟨b0, b1⟩ := aux_prod_bound μ hp (m - μ.sum) hhead
    have hD := aux_dim_nonneg μ hp
    rw [Nat.sub_add_cancel hk]
    have hnn : 0 ≤ (m.factorial : ℚ) * ((shifted μ).map
        (fun b : ℕ => ((m - μ.sum : ℕ) : ℚ) + μ.length - b)).prod /
        ((m - μ.sum + μ.length).factorial : ℚ) * (dimension μ / (μ.sum.factorial : ℚ)) := by
      positivity
    rw [abs_of_nonneg hnn, Nat.cast_choose ℚ hk]
    have hf1 : (0 : ℚ) < ((m - μ.sum + μ.length).factorial : ℚ) := by positivity
    have hf2 : (0 : ℚ) < ((m - μ.sum).factorial : ℚ) := by positivity
    have hf3 : (0 : ℚ) < (μ.sum.factorial : ℚ) := by positivity
    have hm0 : (0 : ℚ) ≤ (m.factorial : ℚ) := by positivity
    calc (m.factorial : ℚ) * ((shifted μ).map
          (fun b : ℕ => ((m - μ.sum : ℕ) : ℚ) + μ.length - b)).prod /
          ((m - μ.sum + μ.length).factorial : ℚ) * (dimension μ / (μ.sum.factorial : ℚ))
        ≤ (m.factorial : ℚ) * (((m - μ.sum + μ.length).factorial : ℚ) /
            ((m - μ.sum).factorial : ℚ)) /
          ((m - μ.sum + μ.length).factorial : ℚ) * (dimension μ / (μ.sum.factorial : ℚ)) := by
          gcongr
      _ = (m.factorial : ℚ) / ((μ.sum.factorial : ℚ) * ((m - μ.sum).factorial : ℚ)) *
            dimension μ := by
          field_simp

end OMA.S_mo_416906

theorem OMA.solution : type_of% @OMA.S_mo_416906.main := by
  refine ⟨fun μ p hp hpos hs => OMA.S_mo_416906.aux_part1 μ p hp hpos hs, ?_, ?_, ?_⟩
  · intro m hm
    rw [OMA.S_mo_416906.aux_eval [1, 1] (by simp) m (by simp at hm ⊢; omega)]
  · simp [OMA.S_mo_416906.fixedPointFormula, OMA.S_mo_416906.dimension,
      OMA.S_mo_416906.shifted, OMA.S_mo_416906.vandermonde, descPochhammer_zero]
    norm_num
  · simp
