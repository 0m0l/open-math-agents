import OMAStatements.S_oeis_a224000
import Mathlib

open OMA.S_oeis_a224000 PowerSeries

namespace P224000

abbrev Col := Fin 2 → Fin 3

def ok (c d : Col) : Prop := c 0 ≤ d 0 ∧ c 1 ≤ d 1 ∧ c 0 ≤ d 1

instance (c d : Col) : Decidable (ok c d) := by unfold ok; infer_instance

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, ok (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

lemma good_iff (m : ℕ) (x : Fin 2 → Fin (m + 1) → Fin 3) : good x ↔ V m (fun j i => x i j) := by
  unfold good V ok AntidiagsUnimodal RowsNondecreasing DiagsNondecreasing
  constructor
  · rintro ⟨-, hr, hd⟩ j
    exact ⟨hr 0 _ _ (by simp), hr 1 _ _ (by simp), hd 0 1 _ _ rfl (by simp)⟩
  · intro h
    have key : ∀ j j' : Fin (m + 1), j'.val = j.val + 1 → ∃ k : Fin m, j = k.castSucc ∧ j' = k.succ := by
      intro j j' hj
      refine ⟨⟨j.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp [hj])⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i1 i2 i3 j1 j2 j3 h12 h23 _ _
      exfalso
      have := i3.isLt
      rw [Fin.lt_def] at h12 h23
      omega
    · intro i j j' hj
      obtain ⟨k, rfl, rfl⟩ := key j j' hj
      fin_cases i
      · exact (h k).1
      · exact (h k).2.1
    · intro i i' j j' hi hj
      obtain ⟨k, rfl, rfl⟩ := key j j' hj
      have hi0 : i = 0 := by ext; have := i'.isLt; omega
      have hi1 : i' = 1 := by ext; have := i'.isLt; omega
      subst hi0 hi1
      exact (h k).2.2

theorem card_eq (m : ℕ) : a (m + 1) = ∑ f : Fin (m + 1) → Col, if V m f then 1 else 0 := by
  unfold a
  rw [Finset.card_filter]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ (fun x => ?_)
  by_cases h : good x
  · have h' : V m ((Equiv.piComm _) x) := (good_iff m x).mp h
    rw [if_pos h, if_pos h']
  · have h' : ¬ V m ((Equiv.piComm _) x) := fun h' => h ((good_iff m x).mpr h')
    rw [if_neg h, if_neg h']

theorem V_cons (m : ℕ) (r : Col) (y : Fin (m + 1) → Col) :
    V (m + 1) (Fin.cons r y : Fin (m + 2) → Col) ↔ ok r (y 0) ∧ V m y := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Col) → ℕ) :
    ∑ f, F f = ∑ x : Col, ∑ g : Fin n → Col, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ => Col)).sum_comp, Fintype.sum_prod_type]
  rfl

def H (m : ℕ) (r : Col) : ℕ :=
  ∑ y : Fin m → Col, if V m (Fin.cons r y : Fin (m + 1) → Col) then 1 else 0

theorem H_succ (m : ℕ) (r : Col) :
    H (m + 1) r = ∑ s, if ok r s then H m s else 0 := by
  rw [H, sum_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ok r s
  · rw [if_pos hs, H]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V_cons, Fin.cons_zero, hs, true_and]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [V_cons, Fin.cons_zero, hs]

theorem H0 (r : Col) : H 0 r = 1 := by
  rw [H, Fintype.sum_unique, if_pos]
  intro i
  exact i.elim0

theorem sumC (g : Col → ℕ) : ∑ s, g s = g ![0, 0] + g ![0, 1] + g ![0, 2] + g ![1, 0] + g ![1, 1] + g ![1, 2] + g ![2, 0] + g ![2, 1] + g ![2, 2] := by
  have e : ∀ a b : Fin 3, (piFinTwoEquiv fun _ => Fin 3).symm (a, b) = ![a, b] := by
    intro a b; funext i; fin_cases i <;> rfl
  rw [← (piFinTwoEquiv fun _ => Fin 3).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, e]
  ring

theorem Hs (m : ℕ) :
    H (m + 1) ![0, 0] = H m ![0, 0] + H m ![0, 1] + H m ![0, 2] + H m ![1, 0] + H m ![1, 1] + H m ![1, 2] + H m ![2, 0] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![0, 1] = H m ![0, 1] + H m ![0, 2] + H m ![1, 1] + H m ![1, 2] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![0, 2] = H m ![0, 2] + H m ![1, 2] + H m ![2, 2] ∧
    H (m + 1) ![1, 0] = H m ![1, 1] + H m ![1, 2] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![1, 1] = H m ![1, 1] + H m ![1, 2] + H m ![2, 1] + H m ![2, 2] ∧
    H (m + 1) ![1, 2] = H m ![1, 2] + H m ![2, 2] ∧
    H (m + 1) ![2, 0] = H m ![2, 2] ∧
    H (m + 1) ![2, 1] = H m ![2, 2] ∧
    H (m + 1) ![2, 2] = H m ![2, 2] := by
  simp +decide only [H_succ, sumC, ok, reduceIte]
  simp

theorem Hf (m : ℕ) :
    (H m ![0, 0] : ℚ) = (1 : ℚ) + (7 / 2 : ℚ) * (m : ℚ) ^ 1 + (41 / 12 : ℚ) * (m : ℚ) ^ 2 + (1 : ℚ) * (m : ℚ) ^ 3 + (1 / 12 : ℚ) * (m : ℚ) ^ 4 ∧
    (H m ![0, 1] : ℚ) = (1 : ℚ) + (8 / 3 : ℚ) * (m : ℚ) ^ 1 + (2 : ℚ) * (m : ℚ) ^ 2 + (1 / 3 : ℚ) * (m : ℚ) ^ 3 ∧
    (H m ![0, 2] : ℚ) = (1 : ℚ) + (3 / 2 : ℚ) * (m : ℚ) ^ 1 + (1 / 2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![1, 0] : ℚ) = (1 : ℚ) + (5 / 2 : ℚ) * (m : ℚ) ^ 1 + (1 / 2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![1, 1] : ℚ) = (1 : ℚ) + (5 / 2 : ℚ) * (m : ℚ) ^ 1 + (1 / 2 : ℚ) * (m : ℚ) ^ 2 ∧
    (H m ![1, 2] : ℚ) = (1 : ℚ) + (1 : ℚ) * (m : ℚ) ^ 1 ∧
    (H m ![2, 0] : ℚ) = (1 : ℚ) ∧
    (H m ![2, 1] : ℚ) = (1 : ℚ) ∧
    (H m ![2, 2] : ℚ) = (1 : ℚ) := by
  induction m with
  | zero => simp only [H0]; norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := Hs m
    rw [g0, g1, g2, g3, g4, g5, g6, g7, g8]
    push_cast
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem aS (m : ℕ) : a (m + 1) = H m ![0, 0] + H m ![0, 1] + H m ![0, 2] + H m ![1, 0] + H m ![1, 1] + H m ![1, 2] + H m ![2, 0] + H m ![2, 1] + H m ![2, 2] := by
  rw [card_eq, sum_cons, sumC]
  rfl

theorem aval (m : ℕ) : (a (m + 1) : ℚ) = (9 : ℚ) + (41 / 3 : ℚ) * (m : ℚ) ^ 1 + (83 / 12 : ℚ) * (m : ℚ) ^ 2 + (4 / 3 : ℚ) * (m : ℚ) ^ 3 + (1 / 12 : ℚ) * (m : ℚ) ^ 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Hf m
  rw [aS]
  push_cast
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

theorem aval' (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (9 : ℚ) + (41 / 3 : ℚ) * ((n : ℚ) - 1) ^ 1 + (83 / 12 : ℚ) * ((n : ℚ) - 1) ^ 2 + (4 / 3 : ℚ) * ((n : ℚ) - 1) ^ 3 + (1 / 12 : ℚ) * ((n : ℚ) - 1) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [aval]; push_cast; ring

end P224000

open P224000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224000.main := by
  refine ⟨?_, ?_⟩
  · have hq : ∀ F : PowerSeries ℚ, F * (1 - X) ^ 5 = F - C (5 : ℚ) * (F * X ^ 1) + C (10 : ℚ) * (F * X ^ 2) - C (10 : ℚ) * (F * X ^ 3) + C (5 : ℚ) * (F * X ^ 4) - F * X ^ 5 := by
      intro F; simp only [map_ofNat]; ring
    have hr : (X * (9 - 14 * X + 11 * X ^ 2 - 5 * X ^ 3 + X ^ 4) : PowerSeries ℚ) = C (9 : ℚ) * X ^ 1 - C (14 : ℚ) * X ^ 2 + C (11 : ℚ) * X ^ 3 - C (5 : ℚ) * X ^ 4 + X ^ 5 := by
      simp only [map_ofNat, pow_one]; ring
    rw [hq, hr]
    have v1 : (a 1 : ℚ) = 9 := by rw [aval' 1 le_rfl]; norm_num
    have v2 : (a 2 : ℚ) = 31 := by rw [aval' 2 (by norm_num)]; norm_num
    have v3 : (a 3 : ℚ) = 76 := by rw [aval' 3 (by norm_num)]; norm_num
    have v4 : (a 4 : ℚ) = 155 := by rw [aval' 4 (by norm_num)]; norm_num
    have v5 : (a 5 : ℚ) = 281 := by rw [aval' 5 (by norm_num)]; norm_num
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C, coeff_X_pow]
    by_cases hn : n < 6
    · interval_cases n <;> norm_num only [v1, v2, v3, v4, v5, ↓reduceIte, if_true, if_false]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega,
        show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
        show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega, show 4 ≤ m + 6 by omega,
        show 5 ≤ m + 6 by omega, show m + 6 ≠ 0 by omega,
        show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
        show m + 1 ≠ 0 by omega, show m + 6 ≠ 1 by omega, show m + 6 ≠ 2 by omega, show m + 6 ≠ 3 by omega,
        show m + 6 ≠ 4 by omega, show m + 6 ≠ 5 by omega, if_true, if_false]
      rw [aval' (m + 6) (by omega), aval' (m + 5) (by omega), aval' (m + 4) (by omega), aval' (m + 3) (by omega),
        aval' (m + 2) (by omega), aval' (m + 1) (by omega)]
      push_cast
      ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega,
      show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [aval' (k + 6) (by omega), aval' (k + 5) (by omega), aval' (k + 4) (by omega), aval' (k + 3) (by omega),
      aval' (k + 2) (by omega), aval' (k + 1) (by omega)]
    push_cast
    ring
