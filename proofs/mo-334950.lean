import OMAStatements.S_mo_334950

open OMA.S_mo_334950

theorem OMA.solution : type_of% @OMA.S_mo_334950.main := by
  constructor
  · intro r α β ha
    let F : RationalMod r → RationalMod (α * r) :=
      Quot.lift (fun x => quotientClass (α * r) (α * x + β)) (by
        intro x y h
        obtain ⟨k, hk⟩ := h
        apply Quot.sound
        refine ⟨k, ?_⟩
        rw [hk]
        ring)
    let G : RationalMod (α * r) → RationalMod r :=
      Quot.lift (fun x => quotientClass r ((x - β) / α)) (by
        intro x y h
        obtain ⟨k, hk⟩ := h
        apply Quot.sound
        refine ⟨k, ?_⟩
        rw [hk]
        field_simp
        ring)
    let e : RationalMod r ≃ RationalMod (α * r) :=
      { toFun := F
        invFun := G
        left_inv := by
          intro x
          refine Quot.inductionOn x ?_
          intro z
          change quotientClass r ((α * z + β - β) / α) = quotientClass r z
          congr 1
          field_simp
          ring
        right_inv := by
          intro x
          refine Quot.inductionOn x ?_
          intro z
          change quotientClass (α * r) (α * ((z - β) / α) + β) =
            quotientClass (α * r) z
          congr 1
          field_simp
          ring }
    refine ⟨e, fun x => rfl, ?_⟩
    intro f hf
    exact e.tsum_eq f
  · intro s hs q hq x y
    constructor
    · rintro ⟨n, hn⟩
      have hdiv : n = n % q + (n / q) * q := (Int.emod_add_ediv_mul n q).symm
      refine ⟨n % q, ⟨Int.emod_nonneg n hq.ne', Int.emod_lt_of_pos n hq, ?_⟩, ?_⟩
      · refine ⟨n / q, ?_⟩
        rw [hn]
        have hh : (n : ℚ) = ((n % q : ℤ) : ℚ) + ((n / q : ℤ) : ℚ) * (q : ℚ) := by
          exact_mod_cast hdiv
        rw [hh]
        ring
      · rintro k ⟨hk0, hkq, m, hm⟩
        have hh : (n : ℚ) * s = ((k : ℚ) + (m : ℚ) * (q : ℚ)) * s := by
          rw [hn] at hm
          linear_combination hm
        have he : n = k + m * q := by
          exact_mod_cast mul_right_cancel₀ hs hh
        calc
          k = k % q := (Int.emod_eq_of_lt hk0 hkq).symm
          _ = (k + m * q) % q := by rw [Int.add_mul_emod_self_right]
          _ = n % q := by rw [← he]
    · rintro ⟨k, ⟨hk0, hkq, m, hm⟩, _⟩
      refine ⟨k + m * q, ?_⟩
      rw [hm]
      push_cast
      ring
