import OMAStatements.S_mo_323327

open OMA.S_mo_323327

theorem OMA.solution : type_of% @OMA.S_mo_323327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    constructor
    · intro h
      refine ⟨T 1, fun v => ?_⟩
      simpa only [act, mul_one, mul_comm] using h v 1
    · rintro ⟨b, hb⟩ a v
      rw [hb, hb]
      simp only [act]
      ac_rfl
  · intro z
    constructor
    · intro _
      exact ⟨z, rfl⟩
    · intro _
      intro a
      exact ⟨mul_comm _ _, mul_comm _ _⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      have hxy := congrArg Prod.fst (h ((1, 0) : Diag)).2
      change (x - y) * 1 = 0 * (x - y) at hxy
      have heq : x = y := sub_eq_zero.mp (by simpa only [mul_one, zero_mul] using hxy)
      subst y
      exact ⟨x, rfl⟩
    · rintro ⟨c, hc⟩
      change (x, y) = (c, c) at hc
      have hx := congrArg Prod.fst hc
      have hy := congrArg Prod.snd hc
      change x = c at hx
      change y = c at hy
      subst x
      subst y
      intro a
      refine ⟨mul_comm _ _, ?_⟩
      change ((c, c) - (c, c) : Diag) * a = a.swap * ((c, c) - (c, c))
      rw [sub_self, zero_mul, mul_zero]
  · intro D _ _ L R hinj hcomm
    rintro ⟨P, hPP, hswap⟩
    obtain ⟨b, hb⟩ := hcomm P fun c => by
      have hRc : R c = algebraMap ℂ D c := R.commutes c
      rw [hRc]
      exact (Algebra.commutes c P).symm
    have heq (a : Diag) : L a * P = L a.swap * P := by
      calc
        L a * P = P * L a := by rw [← hb, ← map_mul, ← map_mul, mul_comm a b]
        _ = L a.swap * P := hswap a
    have hfixed (a : Diag) : a = a.swap := by
      apply hinj
      have h := congrArg (fun t : D => t * P) (heq a)
      simpa only [mul_assoc, hPP, mul_one] using h
    have hzero := congrArg Prod.fst (hfixed ((1, 0) : Diag))
    exact one_ne_zero hzero
