import OMAStatements.S_mo_424880

open OMA.S_mo_424880 Matrix

namespace OMA.P_mo_424880

variable {k : Type} [Field k]
abbrev M (k : Type) := Matrix (Fin 3) (Fin 3) k
abbrev E (i j : Fin 3) : M k := single i j 1

lemma invmul (g : SpecialLinearGroup (Fin 3) k) :
    (↑g : M k) * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : M k) = 1 := by
  exact congrArg (fun a : SpecialLinearGroup (Fin 3) k => (a : M k)) (mul_inv_cancel g)

lemma extract [IsAlgClosed k] {W : Submodule k (M k)} (hw : Stable k W)
    {X : M k} (hx : X ∈ W) {i j : Fin 3} (hij : i ≠ j) :
    E i j * X - X * E i j ∈ W ∧ E i j * X * E i j ∈ W := by
  classical
  let C : M k := E i j * X - X * E i j
  let D : M k := E i j * X * E i j
  have H (t : k) : t • C - (t*t) • D ∈ W := by
    let g := SpecialLinearGroup.transvection hij t
    have hg : g⁻¹ = SpecialLinearGroup.transvection hij (-t) := by
      symm
      apply eq_inv_of_mul_eq_one_right
      apply Subtype.ext
      change transvection i j t * transvection i j (-t) = 1
      rw [transvection_mul_transvection_same _ _ hij, add_neg_cancel, transvection_zero]
    have h := W.sub_mem (hw g X hx) hx
    rw [hg, SpecialLinearGroup.transvection_coe, SpecialLinearGroup.transvection_coe] at h
    convert h using 1
    have hs (s : k) : single i j s = s • (E i j : M k) := by simp [E]
    rw [hs t, hs (-t)]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, C, D, smul_sub, smul_smul]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  have ht0 : t ≠ 0 := by simpa using (fun h : t = 0 => ht (by simp [h]))
  have ht1 : t ≠ 1 := by simpa using (fun h : t = 1 => ht (by simp [h]))
  have hn : t*t-t ≠ 0 := by
    rw [show t*t-t = t*(t-1) by ring]
    exact mul_ne_zero ht0 (sub_ne_zero.mpr ht1)
  have h1 : C - D ∈ W := by simpa using H 1
  have hd : D ∈ W := by
    have h := W.sub_mem (W.smul_mem t h1) (H t)
    have he : t • (C - D) - (t • C - (t*t) • D) = (t*t-t) • D := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [he] at h
    simpa [smul_smul, inv_mul_cancel₀ hn] using W.smul_mem (t*t-t)⁻¹ h
  exact ⟨by simpa using W.add_mem h1 hd, hd⟩

lemma full [IsAlgClosed k] {W : Submodule k (M k)} (hw : Stable k W) (hle : W ≤ sl3 k)
    {i j : Fin 3} (hij : i ≠ j) (he : E i j ∈ W) : W = sl3 k := by
  have rev {a b : Fin 3} (hab : a ≠ b) (h : E a b ∈ W) : E b a ∈ W := by
    simpa [E] using (extract hw h hab.symm).2
  have row {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b) (h : E a b ∈ W) : E c b ∈ W := by
    by_cases hca : c = a
    · simpa [hca] using h
    · simpa [E, single_mul_single_of_ne _ _ _ _ hcb.symm] using (extract hw h hca).1
  have col {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (h : E a b ∈ W) : E a c ∈ W :=
    rev hac.symm (row hab.symm hac.symm (rev hab h))
  have all (a b : Fin 3) (hab : a ≠ b) : E a b ∈ W := by
    by_cases haj : a = j
    · subst a
      exact col hij.symm hab (rev hij he)
    · exact col haj hab (row hij haj he)
  have diag (a b : Fin 3) (hab : a ≠ b) : E a a - E b b ∈ W := by
    simpa [E] using (extract hw (all b a hab.symm) hab).1
  refine le_antisymm hle ?_
  intro X hx
  change trace X = 0 at hx
  rw [trace_fin_three] at hx
  have eqx : X = X 0 0 • (E 0 0 - E 2 2) + X 1 1 • (E 1 1 - E 2 2) +
     X 0 1 • E 0 1 + X 0 2 • E 0 2 + X 1 0 • E 1 0 +
     X 1 2 • E 1 2 + X 2 0 • E 2 0 + X 2 1 • E 2 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [E, Matrix.single, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply] <;> linear_combination hx
  rw [eqx]
  repeat' first | apply W.add_mem | apply W.smul_mem | apply diag | apply all | decide

lemma dichotomy [IsAlgClosed k] {W : Submodule k (M k)} (hw : Stable k W)
    (hle : W ≤ sl3 k) : W ≤ Submodule.span k {1} ∨ W = sl3 k := by
  by_cases h : W = sl3 k
  · exact Or.inr h
  left
  have off {X : M k} (hx : X ∈ W) {i j : Fin 3} (hij : i ≠ j) : X i j = 0 := by
    by_contra hn
    have hd := (extract hw hx hij.symm).2
    have hm : X i j • (E j i : M k) ∈ W := by simpa [E] using hd
    have he : (E j i : M k) ∈ W := by
      simpa [smul_smul, inv_mul_cancel₀ hn] using W.smul_mem (X i j)⁻¹ hm
    exact h (full hw hle hij.symm he)
  intro X hx
  have diag (i j : Fin 3) : X i i = X j j := by
    by_cases hij : i = j
    · subst j; rfl
    have hc := off (extract hw hx hij).1 hij
    simpa [E, sub_eq_zero, eq_comm] using hc
  apply Submodule.mem_span_singleton.mpr
  refine ⟨X 0 0, ?_⟩
  ext a b
  by_cases hab : a = b
  · subst b; simpa using diag 0 a
  · simp [Matrix.one_apply, hab, off hx hab]

end OMA.P_mo_424880

open OMA.P_mo_424880

theorem OMA.solution : type_of% @OMA.S_mo_424880.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g X hx
    change trace X = 0 at hx
    change trace ((↑g : M k) * X * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : M k)) = 0
    rw [trace_mul_comm, ← mul_assoc]
    have hi : ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : M k) * (↑g : M k) = 1 :=
      congrArg (fun a : SpecialLinearGroup (Fin 3) k => (a : M k)) (inv_mul_cancel g)
    rw [hi, one_mul, hx]
  · intro g h z
    have eqg : (↑g : M k) * E 0 2 = E 0 2 * (↑g : M k) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [E, h, z]
    change (↑g : M k) * E 0 2 * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : M k) = E 0 2
    rw [eqg, mul_assoc, invmul, mul_one]
  · intro g h
    have hn : (↑g : M k) 2 2 ≠ 0 := by
      intro hz
      apply g.row_ne_zero 2
      funext j
      fin_cases j <;> simp [h, hz]
    have eqg : (↑g : M k) * E 0 2 =
        ((↑g : M k) 0 0 * ((↑g : M k) 2 2)⁻¹) • (E 0 2 * (↑g : M k)) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [E, Matrix.smul_apply, h, mul_assoc,
        inv_mul_cancel₀ hn]
    change (↑g : M k) * E 0 2 * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : M k) = _ • E 0 2
    rw [eqg, Matrix.smul_mul, mul_assoc, invmul, mul_one]
  · intro hn W hle hw
    rcases dichotomy hw hle with hs | he
    · left
      refine le_antisymm ?_ bot_le
      intro X hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hs hx)
      have hh := hle hx
      change trace (c • (1 : M k)) = 0 at hh
      rw [trace_smul, trace_one] at hh
      simp at hh
      have hc : c = 0 := hh.resolve_right hn
      simp [hc]
    · exact Or.inr he
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · change trace (1 : M k) = 0
      simpa [trace_one] using hz
    · intro g X hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change (↑g : M k) * (c • (1 : M k)) * ((g⁻¹ : SpecialLinearGroup (Fin 3) k) : M k) ∈ _
      rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, invmul]
      exact
        (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ : c • (1 : M k) ∈ Submodule.span k {1})
    · intro W hspan hle hw
      rcases dichotomy hw hle with h | h
      · exact Or.inl (le_antisymm h hspan)
      · exact Or.inr h
