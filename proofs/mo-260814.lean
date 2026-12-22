import OMAStatements.S_mo_260814

open OMA.S_mo_260814

theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  classical
  intro p _ k _ _ _ _ _
  constructor
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 5
    refine ⟨ζ, hζ, ?_⟩
    intro x hx
    obtain ⟨hn, hs⟩ := hx
    have hi : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i, hi⟩ := hi
    refine ⟨⟨i, mul_ne_zero (NeZero.ne (5 : k)) (pow_ne_zero _ hi)⟩, ?_⟩
    intro a ha ha'
    constructor
    · have hza : (ζ ^ a) ^ 5 = 1 := by
        rw [← pow_mul, Nat.mul_comm a 5, pow_mul, hζ.pow_eq_one, one_pow]
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, ← pow_mul, Nat.mul_comm j.val 5, pow_mul, hza, one_pow, one_mul]
    · intro ⟨c, hc⟩
      have hp : (ζ ^ a) ^ i.val = c := mul_right_cancel₀ hi (hc i)
      have hprim : IsPrimitiveRoot (ζ ^ a) 5 :=
        hζ.pow_of_coprime a ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr
          (fun h => (Nat.not_le_of_gt ha') (Nat.le_of_dvd ha h))).symm
      have hj (j : Fin 5) (hne : j ≠ i) : x j = 0 := by
        by_contra hj
        have he := (mul_right_cancel₀ hj (hc j)).trans hp.symm
        exact hne (Fin.ext (hprim.pow_inj j.isLt i.isLt he))
      have hsum : (∑ j : Fin 5, x j ^ 5) = x i ^ 5 := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [hj j hji]
        · simp
      exact (pow_ne_zero 5 hi) (hsum.symm.trans hs)
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β htr hc hr hb
    have hu (u : U) : u = 0 := by
      have hz : pull u = 0 := Subsingleton.elim _ _
      have h := htr u
      rw [hz, map_zero] at h
      exact (smul_eq_zero_iff_right (NeZero.ne (5 : k))).mp h.symm
    have hp (x : C) (hx : (p : WittVector p k) • x = 0) : x = 0 := by
      obtain ⟨u, rfl⟩ := (hc x).mp hx
      rw [hu u, map_zero]
    constructor
    · intro r hr x hx
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr
        (WittVector.irreducible (k := k) p)
      rw [mul_smul, ← smul_zero (↑u : WittVector p k)] at hx
      have hz := u.isUnit.smul_left_cancel.mp hx
      clear hr hx
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        rw [pow_succ', mul_smul] at hz
        exact ih (hp _ hz)
    · have hfive : ∀ x : ZMod 5, (5 : ℕ) • x = 0 := by
        intro x
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have hf (f : ZMod 5 →+ (@PadicInt 5 ⟨by decide⟩)) : f = 0 := by
        ext x
        change f x = 0
        have hz : (5 : ℕ) • f x = 0 := by rw [← map_nsmul, hfive, map_zero]
        rw [nsmul_eq_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (by decide))
      let f := AddMonoidHom.id (ZMod 5)
      refine ⟨β f, ?_, hb.apply_apply_eq_zero f⟩
      intro hz
      obtain ⟨g, hg⟩ := (hr f).mp hz
      rw [hf g, map_zero] at hg
      have h := DFunLike.congr_fun hg (1 : ZMod 5)
      have h10 : (1 : ZMod 5) ≠ 0 := by decide
      exact h10 h.symm
