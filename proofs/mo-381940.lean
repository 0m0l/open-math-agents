import OMAStatements.S_mo_381940

/-!
Source: https://mathoverflow.net/questions/381940
Credit: @Kay0k1

Exact flag-transitivity criterion for a compound with equivariant component projection: transitivity on components and transitivity of one stabilizer on its flags. No geometric classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381940.main := by
  intro G F C _ _ _ p sur eq c
  constructor
  · intro h
    constructor
    · intro i j
      obtain ⟨x,rfl⟩ := sur i
      obtain ⟨y,rfl⟩ := sur j
      obtain ⟨g,hg⟩ := h x y
      exact ⟨g, by rw [← eq,hg]⟩
    · intro x y hx hy
      obtain ⟨g,hg⟩ := h x y
      exact ⟨g, by rw [← hx, ← eq,hg,hy,hx],hg⟩
  · rintro ⟨h,k⟩ x y
    obtain ⟨a,ha⟩ := h (p x) c
    obtain ⟨b,hb⟩ := h (p y) c
    obtain ⟨g,_,hg⟩ := k (a • x) (b • y) ((eq a x).trans ha) ((eq b y).trans hb)
    exact ⟨b⁻¹ * (g * a), by rw [mul_smul,mul_smul,hg,inv_smul_smul]⟩
