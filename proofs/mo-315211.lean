import OMAStatements.S_mo_315211

-- Problem: Universal property of morphism composition as an initial cowedge (MathOverflow 315211)
-- Upstream: statements/mo-315211.lean (OMA.S_mo_315211.main)
-- Credit: @yhay81

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_315211.main := by
  intro C _ a c X β hβ
  refine ⟨fun k => β a (𝟙 a, k), ?_, ?_⟩
  · intro b f g
    have h := hβ a b (𝟙 a) f g
    rw [Category.id_comp] at h
    exact h.symm
  · intro u hu
    funext k
    have h := hu a (𝟙 a) k
    rw [Category.id_comp] at h
    exact h
