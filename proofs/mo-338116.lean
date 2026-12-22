import OMAStatements.S_mo_338116
import Mathlib

open scoped BigOperators

namespace MahlerProof

open OMA.S_mo_338116

private abbrev Edge (n : ℕ) := Σ j : Fin n, Fin j.val

private def edgeProduct {n : ℕ} (f : Fin n → Fin n → ℚ) : ℚ :=
  ∏ e : Edge n, f ⟨e.2.val, e.2.isLt.trans e.1.isLt⟩ e.1

private lemma edgeProduct_succ {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℚ) :
    edgeProduct f =
      edgeProduct (fun i j => f i.castSucc j.castSucc) *
        ∏ i : Fin n, f i.castSucc (Fin.last n) := by
  simp only [edgeProduct, Fintype.prod_sigma]
  rw [Fin.prod_univ_castSucc]
  rfl

private lemma edgeProduct_mul {n : ℕ} (f g : Fin n → Fin n → ℚ) :
    edgeProduct (fun i j => f i j * g i j) = edgeProduct f * edgeProduct g := by
  simp only [edgeProduct, Finset.prod_mul_distrib]

private lemma card_edge (n : ℕ) : Fintype.card (Edge n) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
    simp only [Fintype.card_fin, Fin.val_castSucc, Fin.val_last, Nat.succ_sub_one]
    rw [Fintype.card_sigma] at ih
    simp only [Fintype.card_fin] at ih
    rw [ih]
    cases n with
    | zero => decide
    | succ n =>
      have h : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
      rw [Nat.add_sub_cancel, h]
      omega

private lemma finProd_eq {n : ℕ} (f : Fin n → ℚ) :
    finProd n f = ∏ i, f i := by
  induction n with
  | zero => simp [finProd]
  | succ n ih => rw [finProd, Fin.prod_univ_castSucc, ih]; rfl

private lemma pairProd_eq {n : ℕ} (α : Fin n → ℚ) :
    pairProdSq n α = edgeProduct (fun i j => (α i - α j) ^ 2) := by
  induction n with
  | zero => simp [pairProdSq, edgeProduct]
  | succ n ih =>
    rw [pairProdSq, edgeProduct_succ, ih, finProd_eq]
    simp only [pow_two, Fin.last]

private lemma edgeProduct_weights {n : ℕ} (w : Fin n → ℚ) :
    edgeProduct (fun i j => w i ^ 2 * w j ^ 2) = (∏ i, w i) ^ (2 * (n - 1)) := by
  induction n with
  | zero => simp [edgeProduct]
  | succ n ih =>
    cases n with
    | zero =>
      rw [edgeProduct_succ]
      simp [edgeProduct]
    | succ n =>
      rw [edgeProduct_succ, ih, Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const]
      simp only [Nat.succ_sub_one]
      conv_rhs => rw [Fin.prod_univ_castSucc, mul_pow]
      rw [← pow_mul]
      change (∏ i : Fin (n + 1), w i.castSucc) ^ (2 * n) *
        ((∏ i : Fin (n + 1), w i.castSucc) ^ 2 * w (Fin.last (n + 1)) ^ (2 * (n + 1))) = _
      rw [← mul_assoc, ← pow_add, ← Nat.mul_succ]

private lemma ratAbs_eq (x : ℚ) : ratAbs x = |x| := by
  unfold ratAbs
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · exact (abs_of_neg (lt_of_not_ge h)).symm

private lemma abs_even (x : ℚ) (n : ℕ) : ratAbs x ^ (2 * n) = x ^ (2 * n) := by
  simp only [ratAbs_eq, pow_mul, sq_abs]

private lemma weight_one (x : ℚ) : 1 ≤ maxOneAbs x := by
  unfold maxOneAbs
  split_ifs with h
  · exact h
  · exact le_rfl

private lemma weight_pos (x : ℚ) : 0 < maxOneAbs x :=
  lt_of_lt_of_le zero_lt_one (weight_one x)

private lemma weight_bounds (x : ℚ) : -maxOneAbs x ≤ x ∧ x ≤ maxOneAbs x := by
  unfold maxOneAbs ratAbs
  split_ifs <;> constructor <;> linarith

private def quotient (x y : ℚ) : ℚ :=
  (x - y) ^ 2 / (maxOneAbs x ^ 2 * maxOneAbs y ^ 2)

private lemma quotient_nonneg (x y : ℚ) : 0 ≤ quotient x y := by
  unfold quotient
  have := weight_pos x
  have := weight_pos y
  positivity

private lemma quotient_mul (x y : ℚ) :
    quotient x y * (maxOneAbs x ^ 2 * maxOneAbs y ^ 2) = (x - y) ^ 2 := by
  unfold quotient
  have := weight_pos x
  have := weight_pos y
  exact div_mul_cancel₀ _ (by positivity)

private lemma quotient_le (x y : ℚ) : quotient x y ≤ 4 := by
  obtain ⟨hx₁, hx₂⟩ := weight_bounds x
  obtain ⟨hy₁, hy₂⟩ := weight_bounds y
  have hu := weight_one x
  have hv := weight_one y
  have hu₀ := weight_pos x
  have hv₀ := weight_pos y
  let u := maxOneAbs x
  let v := maxOneAbs y
  have hsum : u + v ≤ 2 * u * v := by
    have h₁ := mul_le_mul_of_nonneg_right hu hv₀.le
    have h₂ := mul_le_mul_of_nonneg_left hv hu₀.le
    change 1 * v ≤ u * v at h₁
    change u * 1 ≤ u * v at h₂
    linarith
  have hl : -(2 * u * v) ≤ x - y := by dsimp [u, v] at hsum ⊢; linarith
  have hr : x - y ≤ 2 * u * v := by dsimp [u, v] at hsum ⊢; linarith
  apply (div_le_iff₀ (show 0 < maxOneAbs x ^ 2 * maxOneAbs y ^ 2 by positivity)).2
  calc
    (x - y) ^ 2 ≤ (2 * u * v) ^ 2 := sq_le_sq' hl hr
    _ = _ := by dsimp [u, v]; ring

private lemma measure_nonneg {n : ℕ} (a : ℚ) (α : Fin n → ℚ) :
    0 ≤ mahlerMeasure n a α := by
  rw [mahlerMeasure, ratAbs_eq, finProd_eq]
  exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => (weight_pos (α i)).le)

private lemma disc_eq {n : ℕ} (a : ℚ) (α : Fin n → ℚ) :
    polyDisc n a α =
      edgeProduct (fun i j => quotient (α i) (α j)) * mahlerMeasure n a α ^ (2 * (n - 1)) := by
  rw [polyDisc, pairProd_eq, mahlerMeasure, finProd_eq, mul_pow, abs_even,
    ← edgeProduct_weights]
  have h : edgeProduct (fun i j => (α i - α j) ^ 2) =
      edgeProduct (fun i j => quotient (α i) (α j)) *
        edgeProduct (fun i j => maxOneAbs (α i) ^ 2 * maxOneAbs (α j) ^ 2) := by
    rw [← edgeProduct_mul]
    simp only [edgeProduct, quotient_mul]
  rw [h]
  ring

private lemma disc_nonneg {n : ℕ} (a : ℚ) (α : Fin n → ℚ) : 0 ≤ polyDisc n a α := by
  rw [disc_eq]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => quotient_nonneg _ _)
    (pow_nonneg (measure_nonneg a α) _)

private lemma separation {n : ℕ} (a : ℚ) (α : Fin n → ℚ) (k l : Fin n) (hkl : k.val < l.val) :
    polyDisc n a α * (maxOneAbs (α k) * maxOneAbs (α k)) * (maxOneAbs (α l) * maxOneAbs (α l)) ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        mahlerMeasure n a α ^ (2 * (n - 1)) ∧
    polyDisc n a α ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        mahlerMeasure n a α ^ (2 * (n - 1)) := by
  let e : Edge n := ⟨l, ⟨k.val, hkl⟩⟩
  let f : Edge n → ℚ := fun p => quotient (α ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩) (α p.1)
  have h : (∏ p ∈ Finset.univ.erase e, f p) ≤ (4 : ℚ) ^ (n * (n - 1) / 2 - 1) := by
    rw [← card_edge n, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ e),
      ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => quotient_nonneg _ _) (fun _ _ => quotient_le _ _)
  have hsplit : edgeProduct (fun i j => quotient (α i) (α j)) =
      (∏ p ∈ Finset.univ.erase e, f p) * quotient (α k) (α l) :=
    (Finset.prod_erase_mul Finset.univ f (Finset.mem_univ e)).symm
  have hM := pow_nonneg (measure_nonneg a α) (2 * (n - 1))
  have hs : polyDisc n a α * (maxOneAbs (α k) * maxOneAbs (α k)) *
      (maxOneAbs (α l) * maxOneAbs (α l)) ≤
      (4 : ℚ) ^ (n * (n - 1) / 2 - 1) * ((α k - α l) * (α k - α l)) *
        mahlerMeasure n a α ^ (2 * (n - 1)) := by
    rw [disc_eq, hsplit]
    calc
      _ = (∏ p ∈ Finset.univ.erase e, f p) *
          (quotient (α k) (α l) * (maxOneAbs (α k) ^ 2 * maxOneAbs (α l) ^ 2)) *
          mahlerMeasure n a α ^ (2 * (n - 1)) := by ring
      _ ≤ _ := by
        rw [quotient_mul, pow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (mul_self_nonneg _)) hM
  refine ⟨hs, le_trans ?_ hs⟩
  have hk : 1 ≤ maxOneAbs (α k) * maxOneAbs (α k) :=
    one_le_mul_of_one_le_of_one_le (weight_one _) (weight_one _)
  have hl : 1 ≤ maxOneAbs (α l) * maxOneAbs (α l) :=
    one_le_mul_of_one_le_of_one_le (weight_one _) (weight_one _)
  rw [mul_assoc]
  exact le_mul_of_one_le_right (disc_nonneg a α) (one_le_mul_of_one_le_of_one_le hk hl)

private lemma weight_eq_one {x : ℚ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : maxOneAbs x = 1 := by
  rw [maxOneAbs, ratAbs_eq, abs_of_nonneg h₀]
  split_ifs with h
  · exact le_antisymm h₁ h
  · rfl

private lemma quadratic_disc (a : ℚ) (α : Fin 2 → ℚ) :
    polyDisc 2 a α = a ^ 2 * (α 0 - α 1) ^ 2 := by
  change a ^ 2 * ((1 * 1) * (1 * ((α 0 - α 1) * (α 0 - α 1)))) = _
  ring

private lemma quadratic_measure (a : ℚ) (α : Fin 2 → ℚ) :
    mahlerMeasure 2 a α = ratAbs a * (maxOneAbs (α 0) * maxOneAbs (α 1)) := by
  change ratAbs a * ((1 * maxOneAbs (α 0)) * maxOneAbs (α 1)) = _
  rw [one_mul]

end MahlerProof

open OMA.S_mo_338116 MahlerProof

theorem OMA.solution : type_of% @OMA.S_mo_338116.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n a α
    rw [disc_eq a α, disc_eq 1 α]
    ring
  · intro n _ a α k l hkl
    exact separation a α k l hkl
  · intro a α
    have h := (separation a α 0 1 (by decide)).2
    norm_num at h
    refine ⟨h, ?_⟩
    have hD := disc_nonneg a α
    nlinarith only [h, hD]
  · intro a α k l hkl
    have h := (separation a α k l hkl).2
    norm_num at h
    refine ⟨h, ?_⟩
    have hD := disc_nonneg a α
    nlinarith only [h, hD]
  · intro m hm
    let q : ℚ := m
    let α : Fin 2 → ℚ := fun i => if i.val = 0 then 1 / q else 1 / (q + 1)
    change polyDisc 2 (q * (q + 1)) α = 1 ∧
      mahlerMeasure 2 (q * (q + 1)) α = q * (q + 1) ∧
      ratAbs (α 0 - α 1) = 1 / mahlerMeasure 2 (q * (q + 1)) α
    have hq : 1 ≤ q := by
      change (1 : ℚ) ≤ (m : ℚ)
      exact_mod_cast hm
    have hq₀ : 0 < q := by linarith
    have hq₁ : 0 < q + 1 := by linarith
    have h₀ : α 0 = 1 / q := rfl
    have h₁ : α 1 = 1 / (q + 1) := rfl
    have hdiff : 1 / q - 1 / (q + 1) = 1 / (q * (q + 1)) := by
      field_simp [ne_of_gt hq₀, ne_of_gt hq₁]
      ring
    have hw₀ : maxOneAbs (1 / q) = 1 :=
      weight_eq_one (by positivity) ((div_le_one hq₀).2 hq)
    have hw₁ : maxOneAbs (1 / (q + 1)) = 1 :=
      weight_eq_one (by positivity) ((div_le_one hq₁).2 (by linarith))
    have hM : mahlerMeasure 2 (q * (q + 1)) α = q * (q + 1) := by
      rw [quadratic_measure, h₀, h₁, hw₀, hw₁, one_mul, mul_one, ratAbs_eq,
        abs_of_nonneg (by positivity)]
    refine ⟨?_, hM, ?_⟩
    · rw [quadratic_disc, h₀, h₁, hdiff, ← mul_pow]
      have hcancel : q * (q + 1) * (1 / (q * (q + 1))) = 1 := by
        field_simp [ne_of_gt hq₀, ne_of_gt hq₁]
      rw [hcancel, one_pow]
    · rw [hM, h₀, h₁, hdiff, ratAbs_eq, abs_of_nonneg (by positivity)]
