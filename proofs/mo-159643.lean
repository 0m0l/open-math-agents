import OMAStatements.S_mo_159643

-- The signed sum q + 1 - 2 = q - 1 can have arbitrarily large 2-adic valuation.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159643.main) := by
  rintro ⟨B, h⟩
  let A : Fin 3 → Fin 2 → ℕ := !![0,1;0,0;1,0]
  let t := B 3 2 A + 1
  obtain ⟨q, hq, hgt, hc⟩ := Nat.exists_prime_gt_modEq_one 2 (show 2^t ≠ 0 by positivity)
  let P : Fin 2 → ℕ := ![2,q]
  let s : Fin 3 → ℤ := ![1,1,-1]
  have bound := h 3 2 A P (by intro j; fin_cases j <;> simp [P,hq,Nat.prime_two])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [P] <;> omega)
    (by intro j; fin_cases j <;> first | exact ⟨0, by decide⟩ | exact ⟨2, by decide⟩)
    s (by decide)
  have eqn : (∑ i : Fin 3, s i * ∏ j : Fin 2, (P j : ℤ) ^ A i j) = (q - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    norm_num [s,P,A,Fin.sum_univ_three,Fin.prod_univ_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    ring
  dsimp only at bound
  rw [eqn] at bound
  have upper := bound (by exact_mod_cast (by omega : q - 1 ≠ 0)) 0
  have lower := (padicValNat_dvd_iff_le_of_ne_one (by decide : 2 ≠ 1)
    (by omega : q - 1 ≠ 0)).mp ((Nat.modEq_iff_dvd' (by omega)).mp hc.symm)
  change padicValNat 2 (q - 1) ≤ B 3 2 A at upper
  omega
