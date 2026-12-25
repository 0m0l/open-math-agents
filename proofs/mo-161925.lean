import OMAStatements.S_mo_161925

open OMA.S_mo_161925

private theorem range_cast (m : ℕ) :
    (mulBy m).range = (Int.castAddHom (ZMod m)).ker := by
  ext x
  change (∃ y : ℤ, (m : ℤ) * y = x) ↔ (x : ZMod m) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

private theorem cast_surj (m : ℕ) :
    Function.Surjective (Int.castAddHom (ZMod m)) := by
  exact ZMod.intCast_surjective

private theorem cyclic_quotient (m : ℕ) :
    Nonempty ((ℤ ⧸ (mulBy m).range) ≃+ ZMod m) := by
  rw [range_cast]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ (cast_surj m)⟩

private theorem not_dvd_one (m : ℕ) (hm : 2 ≤ m) : ¬ (m : ℤ) ∣ 1 := by
  intro hd
  have hn : m ∣ (1 : ℕ) := by exact_mod_cast hd
  have he := Nat.dvd_one.mp hn
  omega

private theorem mul_not_surj (m : ℕ) (hm : 2 ≤ m) :
    ¬ Function.Surjective (mulBy m) := by
  intro hs
  obtain ⟨x, hx⟩ := hs 1
  change (m : ℤ) * x = 1 at hx
  have hd : (m : ℤ) ∣ 1 := ⟨x, hx.symm⟩
  exact not_dvd_one m hm hd

theorem OMA.solution : type_of% @OMA.S_mo_161925.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro GF GX GY _ _ _ i p h
    refine ⟨?_, ?_, ?_⟩
    · intro g
      have hg : i g ∈ i.range := ⟨g, rfl⟩
      rw [h] at hg
      exact p.mem_ker.mp hg
    · rw [h]
      infer_instance
    · intro hp
      exact ⟨QuotientGroup.quotientKerEquivOfSurjective p hp⟩
  · intro GX GY _ _ p H _ h
    exact Subgroup.index_eq_one.mp h
  · intro m hm
    refine ⟨?_, cyclic_quotient m, mul_not_surj m hm, ?_⟩
    · intro h
      apply mul_not_surj m hm
      intro x
      have hx : x ∈ (mulBy m).range := by simp [h]
      exact hx
    · intro h
      have hz : (1 : ZMod m) = 0 := h.elim _ _
      have hd : (m : ℤ) ∣ 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 m).mp (by simpa using hz)
      exact not_dvd_one m hm hd
  · intro m _
    exact ⟨range_cast m, cast_surj m, cyclic_quotient m⟩
  · intro i p
    have hs : Function.Surjective i := fun x => ⟨0, Subsingleton.elim _ _⟩
    exact ⟨by rw [AddMonoidHom.range_eq_top.mpr hs]; ext x; simp, fun x => ⟨(), Subsingleton.elim _ _⟩⟩
  · intro i p hp
    exact Or.inr (hp.symm ▸ mul_not_surj 2 (by decide))
  · intro p hp
    obtain ⟨x, hx⟩ := hp 1
    cases x
    change p 0 = 1 at hx
    rw [map_zero] at hx
    exact (by decide : (0 : ZMod 2) ≠ 1) hx
