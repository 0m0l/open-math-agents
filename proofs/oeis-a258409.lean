import OMAStatements.S_oeis_a258409
-- Credit: @bnb9001 (original proof); golfed.
open OMA.S_oeis_a258409 Finset Nat
theorem OMA.solution : type_of% @OMA.S_oeis_a258409.main := fun n _ => by
  have : n ≠ 0 := by omega
  refine ⟨dvd_antisymm (gcd_mono fun _ => by simp_all) (dvd_gcd ?_), dvd_antisymm (dvd_gcd fun p h =>
    have ⟨u, v⟩ := mem_product.1 (mem_filter.1 h).1
    Nat.sub_sub_sub_cancel_right (pos_of_mem_divisors u) ▸ dvd_sub (gcd_dvd v) (gcd_dvd u)) (dvd_gcd fun d h => ?_)⟩
  · simp_all
    intro d h
    induction d using recOnMul with
    | prime => exact gcd_dvd (by simp_all)
    | mul x y i j =>
      cases x <;> cases y
      iterate 3 simp
      exact dvd_add ((j (dvd_of_mul_left_dvd h)).mul_left _) (i (dvd_of_mul_right_dvd h))
    | _ => simp_all
  induction' d using Nat.strongRec with d i
  obtain _ | _ | d := d
  iterate 2 simp
  have ⟨c, k, e⟩ := exists_max_image {x ∈ n.divisors | x < d + 2} id ⟨1, by simp_all⟩
  have ⟨u, v⟩ := mem_filter.1 k
  exact Nat.sub_add_sub_cancel v.le (pos_of_mem_divisors u) ▸ dvd_add (gcd_dvd (b := (c, _)) (by simp_all [consecutiveDivisors]; grind)) (i c v u)
