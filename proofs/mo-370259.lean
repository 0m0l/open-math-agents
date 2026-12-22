import OMAStatements.S_mo_370259
open OMA.S_mo_370259
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370259.main) := by
  rintro ⟨C, hC⟩
  set k : ℕ := ⌈C⌉₊ + 1
  set n := k ^ 3
  set R : Fin 3 → ℝ := ![1, n, 1]
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h := hC ![1, 0, 0] ![0, 1, 0]
    (LinearIndependent.pair_iff.2 fun _ _ h => ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩)
    R fun i => by fin_cases i <;> simp [R]; exact_mod_cast hn
  have hd : latDet ![1, 0, 0] ![0, 1, 0] = 1 := by simp [latDet, dot, Fin.sum_univ_three]
  have hp : (R 0 * R 1 * R 2) ^ ((2 : ℝ) / 3) = (k : ℝ) ^ 2 := by
    simp [R, n]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
  have hc : n + 1 ≤ count ![1, 0, 0] ![0, 1, 0] R := by
    let f : ℕ → Fin 3 → ℤ := fun b => ![1, b, 0]
    have hle := Set.ncard_le_ncard
      (s := ((Finset.range (n + 1)).image f : Set (Fin 3 → ℤ)))
      (t := {x | x ∈ Submodule.span ℤ {![1, 0, 0], ![0, 1, 0]} ∧ IsPrimitive x ∧ ∀ i, |(x i : ℝ)| ≤ R i})
      (by
        rintro x hx
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        refine ⟨Submodule.mem_span_pair.2 ⟨1, b, by ext i; fin_cases i <;> simp [f]⟩, ?_,
          fun i => by fin_cases i <;> simp [f, R]; omega⟩
        rintro ⟨r, hr, y, hy⟩
        have := Nat.le_of_dvd one_pos (Int.ofNat_dvd.1 ⟨y 0, by simpa [f] using congrFun hy 0⟩)
        omega)
      ((Set.Finite.pi fun _ => Set.finite_Icc (-(n : ℤ)) n).subset fun x hx i _ => by
        have hi := abs_le.1 (hx.2.2 i)
        have hR : R i ≤ n := by fin_cases i <;> simp [R] <;> exact_mod_cast hn
        exact ⟨by exact_mod_cast (by linarith : -(n : ℝ) ≤ x i), by exact_mod_cast hi.2.trans hR⟩)
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _
      (fun a b h => by simpa [f] using congrFun h 1), Finset.card_range] at hle
    exact hle
  rw [hp, hd, div_one] at h
  have hc' : (k : ℝ) ^ 3 + 1 ≤ count ![1, 0, 0] ![0, 1, 0] R := by exact_mod_cast hc
  have : C + 1 ≤ k := by simp [k]; linarith [Nat.le_ceil C]
  nlinarith [sq_nonneg ((k : ℝ) - 1)]
