import OMAStatements.S_mo_319051

open OMA.S_mo_319051 MvPolynomial

-- Every map is written as eval of a vector of polynomials, so each PolyMap goal is closed by rfl;
-- the other goals are closed uniformly by fin_cases and simp, the zero fiber by simp and grind.
theorem OMA.solution : type_of% @OMA.S_mo_319051.main := by
  refine ⟨_,_,?_,![1,-1,1,1],(eval ·∘![X 0,(X 0*X 1-1)*X 2,(X 0*X 1-1)*X 3]),?_,?_,⟨(eval ·∘![0,X 0,0,0]),(eval ·∘![X 1]),?_,?_,?_,by ext;simp [funext_iff,Fin.forall_fin_succ,Fin.exists_fin_succ_pi];grind⟩,![1,0,0],?_,(eval ·∘![1,1,X 0,X 1]),(eval ·∘![X 2,X 3]),?_,?_,?_,?_⟩<;>(first|exact fun _=>⟨_,fun _=>rfl⟩|(intro x;ext i)|(intro t x i)|simp)<;>fin_cases i<;>simp [field]
