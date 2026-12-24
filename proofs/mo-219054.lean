import OMAStatements.S_mo_219054

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_219054.main := by
  intro H
  let P := MvPolynomial (Fin 2) ℂ
  let K := FractionRing P
  let ι := algebraMap P K
  let g : Fin 2 → P := ![X 0 + X 1, X 0 * X 1]
  let φ : P →ₐ[ℂ] P := aeval g
  have hge (k : Fin 2) : g k = esymm (Fin 2) ℂ (k + 1) := by
    fin_cases k
    · simp [g, esymm_one, Fin.sum_univ_two]
    · have h2 : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} := by decide
      simp [g, esymm, h2, Fin.prod_univ_two]
  have hφi : Function.Injective φ := fun p q hpq =>
    esymmAlgHom_injective (σ := Fin 2) ℂ (n := 2) (by simp) <| Subtype.ext <| by
      rw [esymmAlgHom_apply, esymmAlgHom_apply, show (fun i : Fin 2 => esymm (Fin 2) ℂ (i + 1)) = g from
        funext fun k => (hge k).symm]; exact hpq
  have hsw (p : P) : rename (Equiv.swap (0 : Fin 2) 1) (φ p) = φ p := by
    have h : (rename (Equiv.swap (0 : Fin 2) 1)).comp φ = φ :=
      MvPolynomial.algHom_ext fun k => by fin_cases k <;> simp [φ, g, add_comm, mul_comm]
    exact AlgHom.congr_fun h p
  have hinj : Function.Injective ((IsScalarTower.toAlgHom ℂ P K).comp φ) :=
    (IsFractionRing.injective P K).comp hφi
  let i : K →ₐ[ℂ] K := IsFractionRing.liftAlgHom hinj
  have hi (p : P) : i (ι p) = ι (φ p) := by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; rfl
  have hyp : ∀ k : Fin 2, ∃ f : P, OMA.S_mo_219054.IsMultilinear f ∧ i (ι (X k)) = ι f := fun k =>
    ⟨g k, fun j => by
      fin_cases k
      · refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_) <;> (rw [degreeOf_X]; split_ifs <;> simp)
      · refine (degreeOf_mul_le _ _ _).trans ?_; rw [degreeOf_X, degreeOf_X]; fin_cases j <;> simp,
      by rw [hi]; dsimp [φ]; rw [aeval_X]⟩
  have hs : ι (X 0) + ι (X 1) ∈ i.fieldRange := AlgHom.mem_fieldRange.2 ⟨ι (X 0), by rw [hi]; dsimp [φ, g]; rw [aeval_X]; simp⟩
  have hp : ι (X 0) * ι (X 1) ∈ i.fieldRange := AlgHom.mem_fieldRange.2 ⟨ι (X 1), by rw [hi]; dsimp [φ, g]; rw [aeval_X]; simp⟩
  have halg : IsAlgebraic i.fieldRange (ι (X 0)) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C ⟨_, hs⟩ * Polynomial.X + Polynomial.C ⟨_, hp⟩,
      fun h => by have := congrArg (·.coeff 2) h; simp at this, by simp; ring⟩
  obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.1 (H 2 2 i hyp _ halg)
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective P z
  rw [map_div₀, hi, hi] at hz
  have hq0 : φ q ≠ 0 := fun h => nonZeroDivisors.ne_zero hq (hφi (h.trans (map_zero φ).symm))
  rw [div_eq_iff ((map_ne_zero_iff ι (IsFractionRing.injective P K)).2 hq0), ← map_mul] at hz
  have e1 : φ p = X 0 * φ q := IsFractionRing.injective P K hz
  have e2 := congrArg (rename (Equiv.swap (0 : Fin 2) 1)) e1
  rw [hsw, map_mul, hsw, rename_X, Equiv.swap_apply_left] at e2
  rcases mul_eq_zero.1 (show (X 0 - X 1) * φ q = 0 by rw [sub_mul, ← e1, ← e2, sub_self]) with h | h
  · exact absurd (X_injective (sub_eq_zero.1 h)) (by decide)
  · exact hq0 h
