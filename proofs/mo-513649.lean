import OMAStatements.S_mo_513649
import Mathlib

open Polynomial Finset

namespace OMA513649

open OMA.S_mo_513649

noncomputable def E (n : ℕ) : ℚ[X] :=
  ∑ d : Fin n → ZMod 2, if ∑ j, d j = 0 then X ^ weight d else 0

noncomputable def O (n : ℕ) : ℚ[X] :=
  ∑ d : Fin n → ZMod 2, if ∑ j, d j = 0 then 0 else X ^ weight d

noncomputable def FE (n : ℕ) (a : ZMod 2) (d' : Fin n → ZMod 2) : ℚ[X] :=
  if a + ∑ j, d' j = 0 then X ^ ((if a ≠ 0 then 1 else 0) + weight d') else 0

noncomputable def FO (n : ℕ) (a : ZMod 2) (d' : Fin n → ZMod 2) : ℚ[X] :=
  if a + ∑ j, d' j = 0 then 0 else X ^ ((if a ≠ 0 then 1 else 0) + weight d')

theorem univ_zmod2 : (univ : Finset (ZMod 2)) = {0, 1} := by decide

theorem weight_succ {n : ℕ} (d : Fin (n + 1) → ZMod 2) :
    weight d = (if d 0 ≠ 0 then 1 else 0) + weight (Fin.tail d) := by
  simp only [weight, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  rfl

theorem sum_split {n : ℕ} (F : ZMod 2 → (Fin n → ZMod 2) → ℚ[X]) :
    ∑ d : Fin (n + 1) → ZMod 2, F (d 0) (Fin.tail d) =
      ∑ d' : Fin n → ZMod 2, F 0 d' + ∑ d' : Fin n → ZMod 2, F 1 d' := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod 2))]
  rw [Fintype.sum_prod_type, univ_zmod2, Finset.sum_pair (by decide)]
  rfl

theorem E_succ (n : ℕ) : E (n + 1) = E n + X * O n := by
  have h : E (n + 1) = ∑ d : Fin (n + 1) → ZMod 2, FE n (d 0) (Fin.tail d) := by
    unfold E
    apply Finset.sum_congr rfl
    intro d _
    rw [Fin.sum_univ_succ, weight_succ]
    simp only [FE, FO]
    rfl
  rw [h, sum_split]
  unfold E O
  simp only [FE, FO]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro d _; simp
  · apply Finset.sum_congr rfl; intro d _
    have : ∀ s : ZMod 2, (1 + s = 0 ↔ ¬ s = 0) := by decide
    by_cases hs : ∑ j, d j = 0
    · simp [hs]
    · have h1 : 1 + ∑ j, d j = 0 := (this _).mpr hs
      simp [hs, h1, pow_add, mul_comm]

theorem O_succ (n : ℕ) : O (n + 1) = O n + X * E n := by
  have h : O (n + 1) = ∑ d : Fin (n + 1) → ZMod 2, FO n (d 0) (Fin.tail d) := by
    unfold O
    apply Finset.sum_congr rfl
    intro d _
    rw [Fin.sum_univ_succ, weight_succ]
    simp only [FE, FO]
    rfl
  rw [h, sum_split]
  unfold E O
  simp only [FE, FO]
  rw [Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro d _; simp
  · apply Finset.sum_congr rfl; intro d _
    have : ∀ s : ZMod 2, (1 + s = 0 ↔ ¬ s = 0) := by decide
    by_cases hs : ∑ j, d j = 0
    · have h1 : ¬ (1 + ∑ j, d j = 0) := fun h => ((this _).mp h) hs
      simp [hs, h1, pow_add, mul_comm]
    · have h1 : 1 + ∑ j, d j = 0 := (this _).mpr hs
      simp [hs, h1]

theorem EO (n : ℕ) : C (2 : ℚ) * E n = (1 + X) ^ n + (1 - X) ^ n ∧
    C (2 : ℚ) * O n = (1 + X) ^ n - (1 - X) ^ n := by
  induction n with
  | zero =>
    simp [E, O, weight]
    rw [one_add_one_eq_two]
    exact map_ofNat (Polynomial.C (R := ℚ)) 2
  | succ n ih =>
    rw [E_succ, O_succ]
    constructor
    · rw [mul_add, ih.1, mul_left_comm, ih.2]; ring
    · rw [mul_add, ih.2, mul_left_comm, ih.1]; ring


theorem vm_right (k : ℕ) (c : Fin (k + 3) → ZMod 2) (r : Fin (k + 3)) :
    Matrix.vecMul c (G (k + 3)) (Fin.natAdd (k + 3) r) = c r := by
  simp only [Matrix.vecMul, dotProduct, G, Fin.natAdd]
  have : ∀ x : Fin (k + 3), (if (k + 3 + (r : ℕ)) < k + 3 then
      (if (x : ℕ) = 0 then (if k + 3 + (r : ℕ) < 3 then (0 : ZMod 2) else 1)
       else if (x : ℕ) = 1 then (if k + 3 + (r : ℕ) < 3 then 1 else 0) else 1)
      else (if k + 3 + (r : ℕ) = k + 3 + (x : ℕ) then 1 else 0)) = if x = r then 1 else 0 := by
    intro x
    rw [if_neg (by omega)]
    by_cases h : x = r
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.ext (by omega))), if_neg h]
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem vm_left (k : ℕ) (c : Fin (k + 3) → ZMod 2) (i : Fin (k + 3)) :
    Matrix.vecMul c (G (k + 3)) (Fin.castAdd (k + 3) i) =
      (if (i : ℕ) < 3 then c 1 else c 0) + ∑ r : Fin (k + 1), c r.succ.succ := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : G (k + 3) 0 (Fin.castAdd (k + 3) i) = if (i : ℕ) < 3 then 0 else 1 := by
    simp [G, Fin.castAdd]
  have h1 : G (k + 3) (Fin.succ 0) (Fin.castAdd (k + 3) i) = if (i : ℕ) < 3 then 1 else 0 := by
    simp [G, Fin.castAdd]
  have h2 : ∀ r : Fin (k + 1), G (k + 3) r.succ.succ (Fin.castAdd (k + 3) i) = 1 := by
    intro r
    simp [G, Fin.castAdd]
  rw [h0, h1]
  simp only [h2, mul_one]
  have e1 : (Fin.succ (0 : Fin (k + 2))) = (1 : Fin (k + 3)) := rfl
  rw [e1]
  split_ifs <;> ring

theorem weight_vm (k : ℕ) (c : Fin (k + 3) → ZMod 2) :
    weight (Matrix.vecMul c (G (k + 3))) =
      3 * (if c 1 + ∑ r : Fin (k + 1), c r.succ.succ ≠ 0 then 1 else 0) +
      k * (if c 0 + ∑ r : Fin (k + 1), c r.succ.succ ≠ 0 then 1 else 0) + weight c := by
  simp only [weight, Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [vm_left, vm_right]
  congr 1
  set s := ∑ r : Fin (k + 1), c r.succ.succ
  rw [Fin.sum_univ_eq_sum_range (fun i => if (if i < 3 then c 1 else c 0) + s ≠ 0 then 1 else 0)
    (k + 3)]
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ k + 3)]
  have a1 : ∑ x ∈ Finset.range 3, (if (if x < 3 then c 1 else c 0) + s ≠ 0 then 1 else 0) =
      3 * (if c 1 + s ≠ 0 then 1 else 0) := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_range.mp hx)])]
    simp
  have a2 : ∑ x ∈ Finset.Ico 3 (k + 3), (if (if x < 3 then c 1 else c 0) + s ≠ 0 then 1 else 0) =
      k * (if c 0 + s ≠ 0 then 1 else 0) := by
    have hc : ∀ x ∈ Finset.Ico 3 (k + 3),
        (if (if x < 3 then c 1 else c 0) + s ≠ 0 then 1 else 0) = (if c 0 + s ≠ 0 then 1 else 0) := by
      intro x hx
      have : ¬ x < 3 := by rw [Finset.mem_Ico] at hx; omega
      simp only [this, if_false]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1
  rw [a1, a2]

theorem split_eo (n e o : ℕ) :
    ∑ d : Fin n → ZMod 2, (if ∑ j, d j = 0 then X ^ (e + weight d) else X ^ (o + weight d)) =
      X ^ e * E n + X ^ o * O n := by
  unfold E O
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp [pow_add]

theorem two_cases : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide

noncomputable def F2 (k : ℕ) (a b : ZMod 2) (d : Fin (k + 1) → ZMod 2) : ℚ[X] :=
  X ^ (3 * (if b + ∑ r, d r ≠ 0 then 1 else 0) + k * (if a + ∑ r, d r ≠ 0 then 1 else 0) +
    ((if a ≠ 0 then 1 else 0) + ((if b ≠ 0 then 1 else 0) + weight d)))

noncomputable def F1 (k : ℕ) (a : ZMod 2) (t : Fin (k + 2) → ZMod 2) : ℚ[X] :=
  F2 k a (t 0) (Fin.tail t)

theorem cF2 (k : ℕ) (a b : ZMod 2) (e o : ℕ)
    (he : ∀ w : ℕ, 3 * (if b + 0 ≠ 0 then 1 else 0) + k * (if a + 0 ≠ 0 then 1 else 0) +
      ((if a ≠ 0 then 1 else 0) + ((if b ≠ 0 then 1 else 0) + w)) = e + w)
    (ho : ∀ w : ℕ, 3 * (if b + 1 ≠ 0 then 1 else 0) + k * (if a + 1 ≠ 0 then 1 else 0) +
      ((if a ≠ 0 then 1 else 0) + ((if b ≠ 0 then 1 else 0) + w)) = o + w) :
    ∑ d : Fin (k + 1) → ZMod 2, F2 k a b d = X ^ e * E (k + 1) + X ^ o * O (k + 1) := by
  rw [← split_eo]
  apply Finset.sum_congr rfl
  intro d _
  unfold F2
  rcases two_cases (∑ j, d j) with h | h
  · rw [h, if_pos rfl, he]
  · rw [h, if_neg (by decide : ¬ (1 : ZMod 2) = 0), ho]

theorem main_eq (k : ℕ) : weightEnum (k + 3) =
    E (k + 1) * (1 + X ^ 4 + X ^ (k + 1) + X ^ (k + 5)) +
      O (k + 1) * (X ^ 2 + X ^ 4 + X ^ (k + 1) + X ^ (k + 3)) := by
  have hinj : Function.Injective (fun c : Fin (k + 3) → ZMod 2 => Matrix.vecMul c (G (k + 3))) := by
    intro c c' h
    funext r
    have := congrFun h (Fin.natAdd (k + 3) r)
    simp only [vm_right] at this
    exact this
  unfold weightEnum code
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  have hsum : ∀ c : Fin (k + 3) → ZMod 2, X ^ weight (Matrix.vecMul c (G (k + 3))) =
      F1 k (c 0) (Fin.tail c) := by
    intro c
    rw [weight_vm, weight_succ, weight_succ]
    unfold F1 F2
    have e1 : (1 : Fin (k + 3)) = Fin.succ 0 := by ext; simp
    rw [e1]
    rfl
  simp only [hsum]
  rw [sum_split]
  have hF1 : ∀ a : ZMod 2, ∑ t : Fin (k + 2) → ZMod 2, F1 k a t =
      ∑ d, F2 k a 0 d + ∑ d, F2 k a 1 d := by
    intro a
    unfold F1
    exact sum_split (F2 k a)
  rw [hF1, hF1]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [cF2 k 0 0 0 (k + 3) (by intro w; simp [h11]) (by intro w; simp [h11]; omega)]
  rw [cF2 k 0 1 4 (k + 1) (by intro w; simp [h11]; omega) (by intro w; simp [h11]; omega)]
  rw [cF2 k 1 0 (k + 1) 4 (by intro w; simp [h11]; omega) (by intro w; simp [h11]; omega)]
  rw [cF2 k 1 1 (k + 5) 2 (by intro w; simp [h11]; omega) (by intro w; simp [h11]; omega)]
  ring

end OMA513649
theorem OMA.solution : type_of% @OMA.S_mo_513649.main := by
  intro m hm h4
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [OMA513649.main_eq, show k + 3 - 2 = k + 1 by omega, show k + 3 + 2 = k + 5 by omega]
  obtain ⟨e1, o1⟩ := OMA513649.EO (k + 1)
  have hE : OMA513649.E (k + 1) = C (1 / 2 : ℚ) * ((1 + X) ^ (k + 1) + (1 - X) ^ (k + 1)) := by
    rw [← e1, ← mul_assoc, ← C_mul]; norm_num
  have hO : OMA513649.O (k + 1) = C (1 / 2 : ℚ) * ((1 + X) ^ (k + 1) - (1 - X) ^ (k + 1)) := by
    rw [← o1, ← mul_assoc, ← C_mul]; norm_num
  rw [hE, hO]
  ring
