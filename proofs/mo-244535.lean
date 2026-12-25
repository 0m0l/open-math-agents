import OMAStatements.S_mo_244535

open OMA.S_mo_244535

theorem OMA.solution : type_of% @OMA.S_mo_244535.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    let E : Subring ℂ :=
      { carrier := {z | ∀ w ∈ L, z * w ∈ L}
        zero_mem' := fun w _ => by simpa using L.zero_mem
        one_mem' := fun w hw => by simpa using hw
        add_mem' := fun hx hy w hw => by
          rw [add_mul]
          exact L.add_mem (hx w hw) (hy w hw)
        neg_mem' := fun hx w hw => by
          rw [neg_mul]
          exact L.neg_mem (hx w hw)
        mul_mem' := fun hx hy w hw => by
          rw [mul_assoc]
          exact hx _ (hy w hw) }
    refine ⟨E, rfl, ?_⟩
    intro τ a b c hτ ha hpoly hL
    constructor
    · change ∀ w ∈ L, (a : ℂ) * τ * w ∈ L
      intro w hw
      change w ∈ (L : Set ℂ) at hw
      rw [hL] at hw
      obtain ⟨m, n, rfl⟩ := hw
      change (a : ℂ) * τ * ((m : ℂ) + (n : ℂ) * τ) ∈ (L : Set ℂ)
      rw [hL]
      refine ⟨-(n * c), a * m - n * b, ?_⟩
      push_cast
      linear_combination (n : ℂ) * hpoly
    · intro k hk
      have him := congrArg Complex.im hk
      simp [Complex.mul_im] at him
      exact him.elim ha hτ
  · intro t n f
    dsimp only
    refine ⟨dvd_zero _, ?_, ?_, ?_, by ring⟩
    · intro x hx y hy
      exact dvd_add hx hy
    · intro x hx
      exact dvd_neg.mpr hx
    · intro x hx y hy
      change (f : ℤ) ∣ x.1 * y.2 + x.2 * y.1 + t * x.2 * y.2
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left hx _))
        (dvd_mul_of_dvd_right hy _)
  · dsimp only
    intro z
    constructor
    · intro hz
      simpa using hz 1 ⟨1, 0, by simp⟩
    · rintro ⟨m, n, rfl⟩ w ⟨p, q, rfl⟩
      refine ⟨m * p - n * q, m * q + n * p, ?_⟩
      push_cast
      linear_combination (n : ℂ) * (q : ℂ) * Complex.I_sq
  · intro F D V _ _ _ _ _ _ _ _ _ _ _ _ _ d g hd hg
    have hDF := Module.finrank_mul_finrank ℚ F D
    have hVD := Module.finrank_mul_finrank ℚ D V
    rw [hd] at hDF
    rw [← hg, ← hVD, ← hDF, Nat.mul_comm (Module.finrank ℚ F) (d ^ 2)]
    exact dvd_mul_right _ _
