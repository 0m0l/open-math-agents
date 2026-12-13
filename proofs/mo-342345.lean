import OMAStatements.S_mo_342345

open OMA.S_mo_342345

theorem OMA.solution : type_of% @OMA.S_mo_342345.main := by
  classical
  intro V L c n m hn hm g M s hs
  haveI : NeZero (n * m) := ⟨by positivity⟩
  let f : V → Multiplicative (ZMod (n * m)) :=
    fun v => Multiplicative.ofAdd (if v = c then 1 else 0)
  have hrel : ∀ r ∈ commutators L, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with ⟨v, w, _, rfl⟩
    simp [mul_assoc, mul_left_comm, mul_comm]
  let F : GraphGroup L →* Multiplicative (ZMod (n * m)) :=
    PresentedGroup.toGroup hrel
  let H : M →* Multiplicative (ZMod (n * m)) := F.comp M.subtype
  have hc : F (vertex L c) = Multiplicative.ofAdd 1 := by
    simp [F, vertex, f]
  have hh : H s = Multiplicative.ofAdd (n : ZMod (n * m)) := by
    change F (s : GraphGroup L) = _
    rw [hs, map_mul, map_mul, map_pow, map_inv, hc, mul_inv_cancel_comm]
    rw [← ofAdd_nsmul]
    simp
  refine ⟨H.ker, inferInstance, inferInstance, ?_⟩
  intro j
  rw [MonoidHom.mem_ker, map_zpow, hh, ← ofAdd_zsmul,
    ofAdd_eq_one, zsmul_eq_mul]
  have hj : ((j : ZMod (n * m)) * (n : ZMod (n * m))) =
      ((n : ℤ) * j : ℤ) := by push_cast; ring
  rw [hj, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  exact mul_dvd_mul_iff_left (a := (n : ℤ)) (by exact_mod_cast (Nat.ne_of_gt hn))
