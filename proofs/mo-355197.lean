import OMAStatements.S_mo_355197

open LieAlgebra.SpecialLinear

private abbrev S := sl (Fin 2) ℂ

private def mat (a b c : ℂ) : S :=
  ⟨!![a,b;c,-a], by
    change Matrix.trace (!![a,b;c,-a] : Matrix (Fin 2) (Fin 2) ℂ) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

private lemma coordinates (x : S) : ∃ a b c : ℂ, x = mat a b c := by
  have ht := x.property
  change Matrix.trace x.val = 0 at ht
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  refine ⟨x.val 0 0, x.val 0 1, x.val 1 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> linear_combination ht

private lemma bracket_coordinates {a b c d e f g h i j k l : ℂ}
    (hz : ⁅mat a b c, mat d e f⁆ + ⁅mat g h i, mat j k l⁆ = 0) :
    b*f-e*c+h*l-k*i = 0 ∧ 2*(a*e-d*b+g*k-j*h) = 0 ∧
      2*(c*d-a*f+i*j-g*l) = 0 := by
  have entry (u v : Fin 2) := congrArg (fun x : S => x.val u v) hz
  change ∀ u v, (((mat a b c).val * (mat d e f).val - (mat d e f).val * (mat a b c).val) +
    ((mat g h i).val * (mat j k l).val - (mat j k l).val * (mat g h i).val)) u v = 0 at entry
  have h₀ := entry 0 0
  have h₁ := entry 0 1
  have h₂ := entry 1 0
  simp [mat, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
  exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination h₂⟩

theorem OMA.solution : type_of% @OMA.S_mo_355197.main := by
  intro α h
  let H := mat 1 0 0
  let E := mat 0 1 0
  let F := mat 0 0 1
  obtain ⟨a,b,c,hH⟩ := coordinates (α H)
  obtain ⟨d,e,f,hE⟩ := coordinates (α E)
  obtain ⟨g,j,k,hF⟩ := coordinates (α F)
  have he := h H E
  have hf := h H F
  have ef := h E F
  rw [hH,hE] at he
  rw [hH,hF] at hf
  rw [hE,hF] at ef
  obtain ⟨p,q,r⟩ := bracket_coordinates he
  obtain ⟨s,t,u⟩ := bracket_coordinates hf
  obtain ⟨v,w,y⟩ := bracket_coordinates ef
  simp at p q r s t u v w y
  have ha : a = 0 := by linear_combination (q-u-v)/2
  have hzero : mat 0 0 0 = 0 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  have zeros : α H = 0 ∧ α E = 0 ∧ α F = 0 := by
    have he₀ : e = 0 := by linear_combination q - ha
    have hk₀ : k = 0 := by linear_combination -u - ha
    simp only [hH,hE,hF,ha,s,p,y,he₀,r,w,t,hk₀,hzero, and_self]
  apply LinearMap.ext
  intro x
  obtain ⟨x,y,z,rfl⟩ := coordinates x
  have split : mat x y z = x • H + y • E + z • F := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,H,E,F]
  simp [split, zeros.1, zeros.2.1, zeros.2.2]

