import OMAStatements.S_mo_219520

open OMA.S_mo_219520
open scoped BigOperators

private theorem dilation (n : ℕ) (t : ℝ) (u v : Fin (2 * n) → ℝ) :
    sympR n (Real.exp (t / 2) • u) (Real.exp (t / 2) • v) =
      Real.exp t * sympR n u v := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2 <;> ring

private theorem dot_smul (n : ℕ) (c : ℝ) (z : Fin (2 * n) → ℝ) :
    dotR n (c • z) z = c * dotR n z z := by
  unfold dotR
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem dot_pos (n : ℕ) (z : Fin (2 * n) → ℝ) (hz : z ≠ 0) :
    0 < dotR n z z := by
  classical
  have h : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (z j))
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem symp_J (n : ℕ) (z : Fin (2 * n) → ℝ) :
    sympR n z (stdJ n z) = dotR n z z := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  unfold dotR
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ i : Fin n,
    (z ⟨2 * i.val, by omega⟩ * stdJ n z ⟨2 * i.val + 1, by omega⟩ -
     z ⟨2 * i.val + 1, by omega⟩ * stdJ n z ⟨2 * i.val, by omega⟩)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  have he : e (i, 0) = ⟨2 * i.val, by omega⟩ := by
    apply Fin.ext
    change 0 + 2 * i.val = 2 * i.val
    omega
  have ho : e (i, 1) = ⟨2 * i.val + 1, by omega⟩ := by
    apply Fin.ext
    change 1 + 2 * i.val = 2 * i.val + 1
    omega
  rw [he, ho]
  have hEven : (2 * i.val) % 2 = 0 := by omega
  have hOdd : (2 * i.val + 1) % 2 ≠ 0 := by omega
  simp only [stdJ, hEven, hOdd, dite_true, dite_false]
  have hs : (⟨2 * i.val + 1 - 1, by omega⟩ : Fin (2 * n)) =
      ⟨2 * i.val, by omega⟩ := by
    apply Fin.ext
    simp
  rw [hs]
  ring

private def jLinear (n : ℕ) : (Fin (2 * n) → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) where
  toFun := stdJ n
  map_add' u v := by
    funext i
    unfold stdJ
    by_cases h : i.val % 2 = 0 <;> simp [h, Pi.add_apply, add_comm]
  map_smul' c v := by
    funext i
    unfold stdJ
    by_cases h : i.val % 2 = 0 <;> simp [h, Pi.smul_apply, smul_eq_mul]

private theorem isotropic_bound (n : ℕ) (I : Submodule ℝ (Fin (2 * n) → ℝ))
    (hI : ∀ u ∈ I, ∀ v ∈ I, sympR n u v = 0) :
    Module.finrank ℝ I ≤ n := by
  have hinj : Function.Injective (jLinear n) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hne
    have hzero : stdJ n z = 0 := hz
    have hp := dot_pos n z hne
    rw [← symp_J, hzero, map_zero] at hp
    exact (lt_irrefl _ hp)
  have hd : Disjoint I (I.map (jLinear n)) := by
    rw [Submodule.disjoint_def]
    intro x hx hm
    obtain ⟨z, hz, rfl⟩ := hm
    by_contra hne
    have hz0 : z ≠ 0 := fun h => hne (by rw [h, map_zero])
    have hp := dot_pos n z hz0
    rw [← symp_J] at hp
    exact (lt_irrefl 0 ((hI z hz (jLinear n z) hx) ▸ hp))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq I (I.map (jLinear n))
  rw [hd.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective (jLinear n) hinj I).finrank_eq] at hdim
  have hb := Submodule.finrank_le (I ⊔ I.map (jLinear n))
  rw [hdim, Module.finrank_pi, Fintype.card_fin] at hb
  omega

theorem OMA.solution : type_of% @OMA.S_mo_219520.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n t u v z
    have hd := (Real.hasDerivAt_exp 0).mul_const (sympR n u v)
    simp only [Real.exp_zero, one_mul] at hd
    have hj : sympR n ((1 / 2 : ℝ) • z) (stdJ n z) = dotR n z z / 2 := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, symp_J]
      ring
    have hdot : dotR n ((1 / 2 : ℝ) • z) z = dotR n z z / 2 := by
      rw [dot_smul]
      ring
    refine ⟨dilation n t u v, ?_, hdot, hj, ?_⟩
    · simpa only [dilation] using hd
    · intro hz
      rw [hdot, hj]
      exact ⟨by linarith [dot_pos n z hz], by linarith [dot_pos n z hz]⟩
  · intro n k I hn hk hI hdim
    have hb := isotropic_bound (n - 1) I hI
    omega
  · intro ub uf vb vf t
    change (sympR 1 ub vb + sympR 1 (Real.exp (t / 2) • uf) (Real.exp (t / 2) • vf) =
      sympR 1 ub vb + Real.exp t * sympR 1 uf vf) ∧
      HasDerivAt (fun s => sympR 1 ub vb +
        sympR 1 (Real.exp (s / 2) • uf) (Real.exp (s / 2) • vf)) (sympR 1 uf vf) 0 ∧
      (sympR 1 ub vb ≠ 0 → sympR 1 uf vf ≠ sympR 1 ub vb + sympR 1 uf vf)
    refine ⟨congrArg (fun x => sympR 1 ub vb + x) (dilation 1 t uf vf), ?_, ?_⟩
    · have heq :
          (fun s : ℝ => sympR 1 ub vb +
            sympR 1 (Real.exp (s / 2) • uf) (Real.exp (s / 2) • vf)) =
          (fun s : ℝ => sympR 1 ub vb + Real.exp s * sympR 1 uf vf) :=
        funext fun s => congrArg (fun x => sympR 1 ub vb + x) (dilation 1 s uf vf)
      rw [heq]
      simpa only [Real.exp_zero, one_mul] using
          ((Real.hasDerivAt_exp 0).mul_const (sympR 1 uf vf)).const_add (sympR 1 ub vb)
    · intro h he
      exact h (by linarith)
