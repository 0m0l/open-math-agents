import OMAReductions.R_arxiv_1906_08518_R1

theorem OMA.solution : OMA.R_arxiv_1906_08518_R1.H1 := by
  classical
  intro r G hG
  by_contra! none
  refine hG (MvPolynomial.funext_set (fun ij : Fin r × Fin 2 => Set.range fun t : ℝ => (⟨(ij.1.val : ℝ), t⟩ : ℂ))
    (fun _ => Set.infinite_range_of_injective fun t u h => congrArg Complex.im h) fun x hx => ?_)
  have re (i : Fin r) : (x (i, 0)).re = (i.val : ℝ) := by
    obtain ⟨t, ht⟩ := hx (i, 0) (Set.mem_univ _)
    exact (congrArg Complex.re ht).symm
  by_contra hn
  exact none (fun i j => x (i, j)) ⟨fun i j h => Fin.ext (by exact_mod_cast (re i).symm.trans ((congrArg (fun f : Fin 2 → ℂ => (f 0).re) h).trans (re j))), by simpa using hn⟩
