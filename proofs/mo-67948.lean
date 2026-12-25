import OMAStatements.S_mo_67948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67948.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R A _ _ _ inv h1 hm hi ha
    let G : Subgroup Aˣ :=
      { carrier := OMA.S_mo_67948.GU R A inv
        one_mem' := ⟨1, by simp [h1]⟩
        mul_mem' := by
          rintro x y ⟨c, hc⟩ ⟨d, hd⟩
          refine ⟨c * d, ?_⟩
          rw [Units.val_mul, hm, mul_assoc, ← mul_assoc (y:A), hd, Algebra.commutes, ← mul_assoc, hc, ← map_mul, Units.val_mul]
        inv_mem' := by
          rintro x ⟨c, hc⟩
          refine ⟨c⁻¹, ?_⟩
          have hx : inv (x:A) = algebraMap R A c * (x⁻¹ : Aˣ) := by
            have := congrArg (fun z => ((x⁻¹ : Aˣ) : A) * z) hc
            simp only [Units.inv_mul_cancel_left] at this
            rw [this, Algebra.commutes]
          have hy : inv ((x⁻¹ : Aˣ) : A) * inv (x:A) = 1 := by
            rw [← hm, Units.mul_inv, h1]
          have h2 : inv ((x⁻¹ : Aˣ) : A) * algebraMap R A c = (x:A) := by
            have := congrArg (fun z => z * (x:A)) hy
            simp only [hx, one_mul] at this
            rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one] at this
            exact this
          have h3 : inv ((x⁻¹ : Aˣ) : A) = (x:A) * algebraMap R A (c⁻¹ : Rˣ) := by
            rw [← h2, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
          rw [h3, ← mul_assoc, Units.inv_mul, one_mul] }
    refine ⟨G, rfl, fun hinj => ?_⟩
    have key : ∀ x : G, ∃ c : Rˣ, ((x:Aˣ):A) * inv ((x:Aˣ):A) = algebraMap R A c := fun x => x.2
    choose f hf using key
    let ν : G →* Rˣ := MonoidHom.mk' f (by
      intro x y
      apply Units.ext
      apply hinj
      rw [← hf, Units.val_mul, map_mul, ← hf x]
      change (((x:Aˣ):A) * ((y:Aˣ):A)) * inv (((x:Aˣ):A) * ((y:Aˣ):A)) = _
      rw [hm, mul_assoc, ← mul_assoc ((y:Aˣ):A), hf y, Algebra.commutes, ← mul_assoc])
    refine ⟨ν, hf, fun x => ?_⟩
    rw [MonoidHom.mem_ker, hf x]
    change f x = 1 ↔ algebraMap R A (f x) = 1
    constructor
    · intro h; rw [h]; simp
    · intro h
      apply Units.ext
      apply hinj
      simpa using h
  · intro M c hc h
    have hd := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one] at hd
    have h2 : Complex.normSq M.det = c ^ 2 := by
      have : (Complex.normSq M.det : ℂ) = ((c^2 : ℝ) : ℂ) := by
        rw [← Complex.mul_conj]
        simpa using hd
      exact_mod_cast this
    refine ⟨h2, fun h1 => ?_⟩
    rw [Complex.norm_def, h2, h1]; simp
  · intro n a hn
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hn (by rw [h, mul_one])
    · rintro rfl; simp
  · intro ι s n a
    rw [Finset.mul_sum]
