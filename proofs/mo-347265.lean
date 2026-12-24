import OMAStatements.S_mo_347265

-- Credit: @mjkang-estrella

open Matrix groupCohomology

namespace OMA.S_mo_347265

/-- The central element `-1` of `Sp_{2g}(ℤ)`. -/
def negOne (g : ℕ) : symplecticGroup (Fin g) ℤ :=
  ⟨-1, SymplecticGroup.neg_mem (symplecticGroup (Fin g) ℤ).one_mem⟩

lemma rho_apply (g : ℕ) (A : symplecticGroup (Fin g) ℤ) (v : Fin g ⊕ Fin g → ℂ) :
    (stdRep g).ρ A v = ((A : Matrix _ _ ℤ).map (Int.cast : ℤ → ℂ)) *ᵥ v := by
  rfl

lemma rho_negOne (g : ℕ) (v : stdRep g) : (stdRep g).ρ (negOne g) v = -v := by
  change ((negOne g : Matrix _ _ ℤ).map (Int.cast : ℤ → ℂ)) *ᵥ (v : Fin g ⊕ Fin g → ℂ) = -v
  have hm : ((negOne g : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
    ext i j
    simp only [negOne, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hm]
  have key : ∀ w : Fin g ⊕ Fin g → ℂ,
      (-1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) *ᵥ w = -w := fun w => by
    rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  exact key v

lemma negOne_central (g : ℕ) (A : symplecticGroup (Fin g) ℤ) : negOne g * A = A * negOne g := by
  ext : 1
  simp [negOne]

lemma eq_zero_of_eq_neg {g : ℕ} {v : stdRep g} (h : -v = v) : v = 0 := by
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; simp
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

lemma cobound (g : ℕ) (f : cocycles₁ (stdRep g)) : ⇑f ∈ coboundaries₁ (stdRep g) := by
  have hf := (mem_cocycles₁_iff (A := stdRep g) f).1 f.2
  set z := negOne g
  refine ⟨(-(1/2 : ℂ)) • f z, ?_⟩
  funext A
  have h1 := hf z A
  have h2 := hf A z
  rw [negOne_central, h2, rho_negOne] at h1
  -- h1 : ρ A (f z) + f A = -f A + f z
  have key : (2 : ℂ) • f A = f z - (stdRep g).ρ A (f z) := by
    rw [two_smul]
    apply eq_sub_of_add_eq
    calc f A + f A + (stdRep g).ρ A (f z) = ((stdRep g).ρ A (f z) + f A) + f A := by abel
      _ = (-f A + f z) + f A := by rw [h1]
      _ = f z := by abel
  rw [d₀₁_hom_apply]
  rw [map_smul]
  have : f A = (1/2 : ℂ) • ((2 : ℂ) • f A) := by
    rw [smul_smul]; norm_num
  rw [this, key, smul_sub, neg_smul, neg_smul]
  abel

end OMA.S_mo_347265

theorem OMA.solution : type_of% @OMA.S_mo_347265.main := by
  intro g
  refine ⟨?_, ?_⟩
  · have hinv : Subsingleton ((OMA.S_mo_347265.stdRep g).ρ.invariants) := by
      refine ⟨fun a b => ?_⟩
      have h : ∀ x : (OMA.S_mo_347265.stdRep g).ρ.invariants, x = 0 := by
        intro x
        apply Subtype.ext
        have := x.2 (OMA.S_mo_347265.negOne g)
        rw [OMA.S_mo_347265.rho_negOne] at this
        exact OMA.S_mo_347265.eq_zero_of_eq_neg this
      rw [h a, h b]
    exact (H0Iso (OMA.S_mo_347265.stdRep g)).toLinearEquiv.toEquiv.subsingleton
  · refine ⟨fun a b => ?_⟩
    have h : ∀ x : H1 (OMA.S_mo_347265.stdRep g), x = 0 := by
      intro x
      induction x using H1_induction_on with
      | h x => exact (H1π_eq_zero_iff x).2 (OMA.S_mo_347265.cobound g x)
    rw [h a, h b]
