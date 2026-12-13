import OMAStatements.S_arxiv_2206_11111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_11111.main := by
  intro k _ n M _ _ _ N
  have hle : Module.annihilator (OMA.S_arxiv_2206_11111.GroupRing k n) M ≤
      Module.annihilator (OMA.S_arxiv_2206_11111.GroupRing k n) N := by
    intro r hr
    rw [Module.mem_annihilator] at hr ⊢
    intro x
    ext
    simp [hr]
  exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle)
