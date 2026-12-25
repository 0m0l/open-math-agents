import OMAStatements.S_mo_402329
import Mathlib

open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_402329.main := by
  intro D X _ _ _ _
  constructor
  · rintro ⟨I, _, A, B, hAB, hBA, hA⟩ g x hx
    by_contra hg
    have h1 : ∑ y : X, (if g • y = y then (1 : ℤ) else 0) = 0 := by
      calc ∑ y : X, (if g • y = y then (1 : ℤ) else 0)
          = ∑ y : X, ∑ j : I × D, A (g • y) j * B j y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hAB]
        _ = ∑ j : I × D, ∑ y : X, B j y * A y (j.1, g⁻¹ * j.2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
            have := hA g y j.1 (g⁻¹ * j.2)
            rw [mul_inv_cancel_left] at this
            rw [← this, mul_comm]
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hBA, if_neg]
            intro h
            have h2 : j.2 = g⁻¹ * j.2 := congrArg Prod.snd h
            exact hg (inv_eq_one.mp (right_eq_mul.mp h2))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y _ => by split_ifs <;> norm_num)).mp h1 x (Finset.mem_univ x)
    simp [hx] at h2
  · intro hfree
    let I := Quotient (MulAction.orbitRel D X)
    let f : I × D → X := fun j => j.2 • (Quotient.out j.1)
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨i, h⟩ ⟨i', h'⟩ he
        change h • Quotient.out i = h' • Quotient.out i' at he
        have hi : i = i' := by
          rw [← Quotient.out_eq i, ← Quotient.out_eq i']
          apply Quotient.sound
          change Quotient.out i ∈ MulAction.orbit D (Quotient.out i')
          exact ⟨h⁻¹ * h', by simp only [mul_smul]; rw [← he, inv_smul_smul]⟩
        subst hi
        have := hfree (h'⁻¹ * h) (Quotient.out i) (by rw [mul_smul, he, inv_smul_smul])
        rw [inv_mul_eq_one] at this
        rw [this]
      · intro x
        have h : (MulAction.orbitRel D X).r x (Quotient.out (Quotient.mk (MulAction.orbitRel D X) x)) :=
          (MulAction.orbitRel D X).symm (Quotient.mk_out (s := MulAction.orbitRel D X) x)
        obtain ⟨g, hg⟩ := h
        exact ⟨(Quotient.mk _ x, g), hg⟩
    refine ⟨I, inferInstance, fun x j => if x = f j then 1 else 0,
      fun j x => if x = f j then 1 else 0, ?_, ?_, ?_⟩
    · intro x y
      obtain ⟨j, rfl⟩ := hf.2 x
      rw [Finset.sum_eq_single j]
      · simp [eq_comm]
      · intro b _ hb
        have h : f j ≠ f b := fun h => hb (hf.1 h).symm
        simp [h]
      · simp
    · intro i j
      rw [Finset.sum_eq_single (f i)]
      · simp [hf.1.eq_iff]
      · intro b _ hb
        simp [hb]
      · simp
    · intro g x i h
      simp only [f, mul_smul, smul_left_cancel_iff]
