import OMAStatements.S_mo_241640

open OMA.S_mo_241640 MvPolynomial

namespace OMA.P_mo_241640

@[simp] lemma vc3 {α : Type*} (x : α) (u : Fin 2 → α) :
    Matrix.vecCons x u (2 : Fin 3) = u 1 := rfl

@[simp] lemma vc2 {α : Type*} (x : α) (u : Fin 1 → α) :
    Matrix.vecCons x u (1 : Fin 2) = u 0 := rfl

lemma unitG_exists (r a b : ℝ) (hr : r ≠ 0) :
    ∃ g : Matˣ, (g : Mat) = !![r, 0, a; 0, r, b; 0, 0, 1] ∧
      ((g⁻¹ : Matˣ) : Mat) = !![r⁻¹, 0, -a/r; 0, r⁻¹, -b/r; 0, 0, 1] := by
  let g : Matˣ := {
    val := !![r, 0, a; 0, r, b; 0, 0, 1]
    inv := !![r⁻¹, 0, -a/r; 0, r⁻¹, -b/r; 0, 0, 1]
    val_inv := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, vc3, vc2, hr] <;>
        (try field_simp [hr]) <;> ring
    inv_val := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, vc3, vc2, hr] <;>
        (try field_simp [hr]) <;> ring
  }
  exact ⟨g, rfl, rfl⟩

lemma actionFormula (r a b : ℝ) (hr : r ≠ 0) (g : Matˣ)
    (hg : (g : Mat) = !![r, 0, a; 0, r, b; 0, 0, 1]) (p : Fin 3 → ℝ) :
    coAct g p = ![p 0 + p 1 * (a/r) + p 2 * (b/r), p 1 / r, p 2 / r] := by
  obtain ⟨u, hu, huinv⟩ := unitG_exists r a b hr
  have hgu : g = u := Units.ext (hg.trans hu.symm)
  subst g
  funext i
  fin_cases i <;>
    norm_num [coAct, hu, huinv, basisE, coord, Matrix.mul_apply, Fin.sum_univ_three, vc3, vc2, hr] <;>
    (try field_simp [hr]) <;> ring

lemma ratio_deriv (p : Fin 3 → ℝ) (hp : p 1 ≠ 0) :
    ∃ φ : (Fin 3 → ℝ) →L[ℝ] ℝ, φ ≠ 0 ∧ HasFDerivAt (fun x => x 2 / x 1) φ p := by
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) 1 p
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) 2 p
  have hi := (hasFDerivAt_inv hp).comp p h1
  have hd := h2.mul hi
  refine ⟨p 2 • (ContinuousLinearMap.toSpanSingleton ℝ (-(p 1 ^ 2)⁻¹)).comp
    (ContinuousLinearMap.proj 1) + (p 1)⁻¹ • ContinuousLinearMap.proj 2, ?_, ?_⟩
  · intro hh
    have h := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L ![0, 0, 1]) hh
    exact hp (by simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using h)
  · simp only [div_eq_mul_inv]
    exact hd

end OMA.P_mo_241640

open OMA.P_mo_241640

theorem OMA.solution : type_of% @OMA.S_mo_241640.main := by
  constructor
  · intro f hf
    refine ⟨eval 0 f, ?_⟩
    intro p hp
    let q : ℝ → Fin 3 → ℝ := fun t => t • (![0, p 1, p 2] : Fin 3 → ℝ)
    have hcont : Continuous (fun t => eval (q t) f) :=
      (MvPolynomial.continuous_eval f).comp (continuous_id.smul continuous_const)
    have hclosed : IsClosed {t : ℝ | eval (q t) f = eval p f} :=
      isClosed_eq hcont continuous_const
    have hsub : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | eval (q t) f = eval p f} := by
      intro t ht
      have ht' : 0 < t := ht
      let r := t⁻¹
      have hr : 0 < r := inv_pos.mpr ht'
      let a := -r * p 0 / p 1
      obtain ⟨g, hgval, _⟩ := unitG_exists r a 0 hr.ne'
      have hg : IsG g := ⟨r, a, 0, hr, hgval⟩
      have heq : coAct g p = q t := by
        rw [actionFormula r a 0 hr.ne' g hgval p]
        funext i
        fin_cases i <;> simp [q, a, r] <;> field_simp <;> ring
      change eval (q t) f = eval p f
      rw [← heq]
      exact hf g hg p hp
    have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr (le_refl (0 : ℝ))
    have hh := closure_minimal hsub hclosed hz
    change eval (q 0) f = eval p f at hh
    have hq : q 0 = 0 := by simp only [q, zero_smul]
    rw [hq] at hh
    exact hh.symm
  · refine ⟨fun p => p 2 / p 1, ?_, ?_⟩
    · intro g hg p hp
      obtain ⟨r, a, b, hr, heq⟩ := hg
      rw [actionFormula r a b hr.ne' g heq p]
      simp
      field_simp
    · exact ratio_deriv
