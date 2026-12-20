import OMAStatements.S_mo_219743

open OMA.S_mo_219743 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219743.main) := by
  intro h
  let _ : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  obtain ⟨f, _, hinv, hδ⟩ :=
    h ℝ (by norm_num) ℂ 2 (fun _ => -1) (by norm_num [Fin.prod_univ_three])
      (fun _ => Complex.I) (by intro i; simp [Complex.I_sq])
  let s := Complex.conjAe
  have hs₂ : s * s = 1 := AlgEquiv.ext Complex.conj_conj
  have hsInv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs₂
  have hs : sign (k := ℝ) Complex.I s = 1 := by
    norm_num [sign, s, Complex.ext_iff]
  have hid : sign (k := ℝ) Complex.I 1 = 0 := by simp [sign]
  have h₁ : f ![s,1,s] = f ![1,s,1] :=
    Eq.trans (by congr 1; ext i; fin_cases i <;> simp [hs₂]) (hinv s ![1,s,1])
  have h₂ : f ![s,s,s] = f ![1,1,1] :=
    Eq.trans (by congr 1; ext i; fin_cases i <;> simp) (hinv s ![1,1,1])
  have cb (a b c d : Gal(ℂ/ℝ)) : coboundary f ![a,b,c,d] = f ![b,c,d] + f ![a,c,d] + f ![a,b,d] + f ![a,b,c] := by
    rw [coboundary, Fin.sum_univ_four]
    congr! 4 <;> ext i <;> fin_cases i <;> rfl
  have hA := hδ ![1,s,1,s]
  have hB := hδ ![1,1,1,s]
  have hC := hδ ![1,s,s,s]
  simp [cb, cup, Fin.prod_univ_three, h₁, h₂, hs, hid, hsInv, hs₂] at hA hB hC
  clear h₁ h₂
  generalize f ![1,s,1] = a at *
  generalize f ![1,1,s] = b at *
  generalize f ![1,s,s] = c at *
  generalize f ![1,1,1] = d at *
  revert a b c d
  decide
