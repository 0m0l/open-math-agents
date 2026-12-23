import OMAStatements.S_mo_267581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267581.main := by
  intro n hn l
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · rintro ⟨x, hx0, -, hd⟩
    by_contra hl
    set P := ∏ i, x i with hP
    have h5 : ∀ i, x i ^ n = l * P := by
      intro i
      have hm : x i * ∏ j ∈ Finset.univ.erase i, x j = P :=
        Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)
      have hd' : x i ^ (n - 1) = l * ∏ j ∈ Finset.univ.erase i, x j := by
        have := hd i
        rw [mul_assoc] at this
        exact mul_left_cancel₀ hn0 this
      have hxn : x i ^ n = x i * x i ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hxn, hd', ← hm]; ring
    have hPn : P ^ n = l ^ n * P ^ n := by
      calc P ^ n = ∏ i, x i ^ n := by rw [hP, Finset.prod_pow]
        _ = ∏ _i : Fin n, (l * P) := Finset.prod_congr rfl fun i _ => h5 i
        _ = l ^ n * P ^ n := by simp [mul_pow]
    have hP0 : P = 0 := by
      have : (1 - l ^ n) * P ^ n = 0 := by linear_combination hPn
      have h1 : 1 - l ^ n ≠ 0 := fun h => hl (by linear_combination -h)
      exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp this).resolve_left h1)
    apply hx0
    funext i
    have : x i ^ n = 0 := by rw [h5 i, hP0, mul_zero]
    exact pow_eq_zero_iff (by omega) |>.mp this
  · intro hl
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hl
      exact zero_ne_one hl
    let i0 : Fin n := ⟨0, by omega⟩
    let x : Fin n → ℂ := fun i => if i = i0 then l⁻¹ else 1
    have hprod_erase : ∀ i, ∏ j ∈ Finset.univ.erase i, x j = if i = i0 then 1 else l⁻¹ := by
      intro i
      simp only [x]
      rw [Finset.prod_ite]
      simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
      split_ifs with h
      · subst h
        have : (Finset.univ.erase i0).filter (fun j => j = i0) = ∅ := by
          ext j; simp
        rw [this, Finset.card_empty, pow_zero]
      · have : (Finset.univ.erase i).filter (fun j => j = i0) = {i0} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_singleton]
          constructor
          · exact fun h' => h'.2
          · rintro rfl; exact ⟨Ne.symm h, rfl⟩
        rw [this, Finset.card_singleton, pow_one]
    have hprod : ∏ j, x j = l⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i0), hprod_erase i0]
      simp [x]
    have hsum : ∑ j, x j ^ n = l⁻¹ ^ n + (n - 1 : ℂ) := by
      have h2 : ∑ j ∈ Finset.univ.erase i0, x j ^ n = (n - 1 : ℂ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun j hj => by
          simp [x, (Finset.mem_erase.mp hj).1])]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : x i0 ^ n = l⁻¹ ^ n := by simp [x]
      calc ∑ j, x j ^ n = x i0 ^ n + ∑ j ∈ Finset.univ.erase i0, x j ^ n :=
            (Finset.add_sum_erase Finset.univ (fun j => x j ^ n) (Finset.mem_univ i0)).symm
        _ = l⁻¹ ^ n + (n - 1 : ℂ) := by rw [h1, h2]
    have hlinv : l⁻¹ ^ n = 1 := by rw [inv_pow, hl, inv_one]
    refine ⟨x, ?_, ?_, fun i => ?_⟩
    · intro h
      have := congrFun h i0
      simp [x, hl0] at this
    · rw [hsum, hprod, hlinv, mul_assoc, mul_inv_cancel₀ hl0]; ring
    · rw [hprod_erase i]
      by_cases hi : i = i0
      · simp only [hi, if_true, x, mul_one]
        rw [inv_pow]
        have hpow : l ^ (n - 1) = l⁻¹ := by
          have : l ^ (n - 1) * l = 1 := by rw [← pow_succ]; rw [Nat.sub_add_cancel (by omega)]; exact hl
          exact eq_inv_of_mul_eq_one_left this
        rw [hpow, inv_inv]
      · simp only [hi, if_false, x, one_pow, mul_one]
        rw [mul_assoc, mul_inv_cancel₀ hl0, mul_one]
