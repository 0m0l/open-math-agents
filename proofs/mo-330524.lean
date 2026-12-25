import OMAStatements.S_mo_330524

open OMA.S_mo_330524

private theorem genDet (a b c : ℝ) (hb : b ≠ 0) :
    (genJac a b c).det = 1 := by
  simp [genJac, Matrix.det_fin_two]
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_330524.main := by
  refine ⟨?_, ?_, genDet, ?_⟩
  · intro S q₀ q₁ p₁ s1 s2 h1 _ _
    exact ⟨h1.const_sub _, (hasDerivAt_id p₁).const_mul q₁ |>.sub_const _ |>.congr_deriv (mul_one _)⟩
  · classical
    intro S N q j d1 d2 h1 h2
    refine ⟨?_, by constructor <;> intro h <;> linarith⟩
    let a : Fin (N + 1) := j.castSucc
    let b : Fin (N + 1) := j.succ
    let v : Fin (N + 2) := j.succ.castSucc
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      change j.val = j.val + 1 at hv
      omega
    have hav : a.castSucc ≠ v := by
      intro h
      have hv := congrArg Fin.val h
      change j.val = j.val + 1 at hv
      omega
    have hbv : b.succ ≠ v := by
      intro h
      have hv := congrArg Fin.val h
      change j.val + 1 + 1 = j.val + 1 at hv
      omega
    have hasv : a.succ = v := Fin.ext rfl
    let U : Finset (Fin (N + 1)) := Finset.univ
    let T := (U.erase a).erase b
    let C : ℝ := ∑ k ∈ T, S (q k.castSucc) (q k.succ)
    have hb : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have heq (t : ℝ) :
        discAction S N (Function.update q v t) =
          C + S (q j.castSucc.castSucc) t +
            S t (q j.succ.succ) := by
      let F : Fin (N + 1) → ℝ := fun k =>
        S (Function.update q v t k.castSucc) (Function.update q v t k.succ)
      have ha' : F a = S (q j.castSucc.castSucc) t := by
        simp [F, hav, hasv, a]
      have hb' : F b = S t (q j.succ.succ) := by
        have hcast : b.castSucc = v := rfl
        simp [F, hbv, hcast, b]
      have hT : ∑ k ∈ T, F k = C := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
        have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hc : k.castSucc ≠ v := fun h => hkb (Fin.ext (show k.castSucc.val = v.val from congrArg Fin.val h))
        have hs : k.succ ≠ v := by
          intro h
          apply hka
          apply Fin.ext
          have hh := congrArg Fin.val h
          change k.val + 1 = j.val + 1 at hh
          change k.val = j.val
          omega
        simp [F, hc, hs]
      change ∑ k ∈ U, F k = _
      rw [← Finset.sum_erase_add U F (Finset.mem_univ a),
        ← Finset.sum_erase_add (U.erase a) F hb]
      change (∑ k ∈ T, F k) + F b + F a = _
      rw [hT, ha', hb']
      ring
    have hd := (h1.const_add C).add h2
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  · intro h q₀ p₀ hh
    dsimp only
    have hn : h ≠ 0 := ne_of_gt hh
    have hx := (((hasDerivAt_id q₀).const_sub (q₀ + h * p₀)).pow 2).div_const (2 * h)
    have hy := (((hasDerivAt_id (q₀ + h * p₀)).sub_const q₀).pow 2).div_const (2 * h)
    refine ⟨?_, ?_, ?_, genDet _ _ _ (neg_ne_zero.mpr (one_div_ne_zero hn))⟩
    · unfold freeGen
      refine hx.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, pow_one]
      field_simp
      ring
    · unfold freeGen
      refine hy.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, pow_one]
      field_simp
      ring
    · unfold freeGen
      field_simp
      ring
