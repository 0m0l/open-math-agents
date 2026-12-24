import OMAStatements.S_mo_354801

-- Credit: @mjkang-estrella


namespace OMA.P_mo_354801

open Matrix

variable {F : Type} [Field F]

/-- upper unitriangular matrix -/
def U (b : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, b; 0, 1], by simp [det_fin_two]⟩

/-- lower unitriangular matrix -/
def L (c : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, 0; c, 1], by simp [det_fin_two]⟩

/-- diagonal matrix `diag(a, a⁻¹)` -/
def D (a : F) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![a, 0; 0, a⁻¹], by simp [det_fin_two, ha]⟩

@[simp] lemma coe_U (b : F) : ((U b : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
    !![1, b; 0, 1] := rfl

@[simp] lemma coe_L (c : F) : ((L c : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
    !![1, 0; c, 1] := rfl

@[simp] lemma coe_D (a : F) (ha : a ≠ 0) :
    ((D a ha : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![a, 0; 0, a⁻¹] := rfl

lemma mem_comm_of_eq {G : Type} [Group G] {x : G} (g h : G) (e : x = g * h * g⁻¹ * h⁻¹) :
    x ∈ commutator G := by
  have := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  rwa [commutatorElement_def, ← e, ← commutator_def] at this

lemma U_mem (a : F) (ha : a ≠ 0) (h2 : a ^ 2 ≠ 1) (b : F) :
    U b ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  have h2' : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h2
  refine mem_comm_of_eq (D a ha) (U (b / (a ^ 2 - 1))) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_U, coe_D, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

lemma L_mem (a : F) (ha : a ≠ 0) (h2 : a ^ 2 ≠ 1) (c : F) :
    L c ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
  have h2' : a ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h2
  refine mem_comm_of_eq (D a⁻¹ (inv_ne_zero ha)) (L (c / (a ^ 2 - 1))) ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_L, coe_D, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

lemma perfect (a : F) (ha : a ≠ 0) (h2 : a ^ 2 ≠ 1) :
    commutator (SpecialLinearGroup (Fin 2) F) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2; rwa [det_fin_two] at this
  -- case `g 1 0 ≠ 0`: `g = U x * L r * U y`
  have key : ∀ g : SpecialLinearGroup (Fin 2) F, g 1 0 ≠ 0 →
      g ∈ commutator (SpecialLinearGroup (Fin 2) F) := by
    intro g hr
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.2; rwa [det_fin_two] at this
    have e : g = U ((g 0 0 - 1) / g 1 0) * L (g 1 0) * U ((g 1 1 - 1) / g 1 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [SpecialLinearGroup.coe_mul, coe_U, coe_L] <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp <;> first | ring1 | linear_combination hdet | linear_combination (-1 : F) * hdet
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (U_mem a ha h2 _) (L_mem a ha h2 _))
      (U_mem a ha h2 _)
  by_cases hr : g 1 0 = 0
  · have hp : g 0 0 ≠ 0 := by
      intro hp; rw [hp, hr] at hdet; simp at hdet
    have e : g = L 1 * (L (-1) * g) := by
      rw [← mul_assoc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [SpecialLinearGroup.coe_mul, coe_L] <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    refine Subgroup.mul_mem _ (L_mem a ha h2 _) (key _ ?_)
    change ((!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F)) 1 0 ≠ 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hr, hp]
  · exact key g hr

end OMA.P_mo_354801

theorem OMA.solution : type_of% @OMA.S_mo_354801.main := by
  have h0 : (2 : ZMod 5) ≠ 0 := by decide
  have h1 : (2 : ZMod 5) ^ 2 ≠ 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨fun F _ ⟨a, ha, h2⟩ => OMA.P_mo_354801.perfect a ha h2, ?_, ?_⟩
  · exact OMA.P_mo_354801.perfect (2 : ZMod 5) h0 h1
  · refine ⟨⟨1, OMA.P_mo_354801.U 1, fun h => ?_⟩⟩
    have := congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) => (g : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1) h
    simp [OMA.P_mo_354801.U] at this
