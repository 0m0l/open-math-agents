import OMAReductions.R_mo_401040_R1

-- Credit: @vavo
open OMA.S_mo_401040 OMA.R_mo_401040_R1

theorem OMA.solution : OMA.R_mo_401040_R1.H1 := by
  classical
  intro G _ cover
  obtain ⟨L, len, hit⟩ := cover
  let D := (L.map List.length).sum.factorial
  let f : G →* G := powMonoidHom D
  let val (l : List G) := l.prod⁻¹ ^ (D / (l.length - 1))
  have finiteImage : (f.range : Set G).Finite := by
    apply (L.toFinset.finite_toSet.image val).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨l,hl,h⟩ := hit x
    refine ⟨l, List.mem_toFinset.mpr hl, ?_⟩
    have hd : l.length - 1 ∣ D := by
      apply Nat.dvd_factorial
      · have := len l hl
        omega
      exact (Nat.sub_le _ _).trans (List.le_sum_of_mem (List.mem_map_of_mem hl))
    have eq : l.prod * x ^ (l.length - 1) = 1 := by
      cases l with
      | nil => simp
      | cons c t => simpa [semiPoly, prod_insert_const, mul_assoc] using h
    have e : l.prod⁻¹ = x ^ (l.length - 1) := by
      rw [← inv_mul_cancel_left l.prod (x ^ (l.length - 1)), eq, mul_one]
    change l.prod⁻¹ ^ (D / (l.length - 1)) = x ^ D
    rw [e, ← pow_mul, Nat.mul_div_cancel' hd]
  letI : Finite f.range := finiteImage.to_subtype
  refine ⟨D * Nat.card f.range, Nat.mul_pos (Nat.factorial_pos _) Nat.card_pos, ?_⟩
  intro x
  let y : f.range := ⟨f x,x,rfl⟩
  have h : y ^ Nat.card f.range = 1 := pow_card_eq_one'
  rw [pow_mul]
  exact congrArg (fun z : f.range => z.val) h
