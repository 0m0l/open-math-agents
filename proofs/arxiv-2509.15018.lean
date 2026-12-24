import OMAStatements.S_arxiv_2509_15018

open OMA.S_arxiv_2509_15018 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  rintro ⟨_, _, _, _, _, comm⟩
  have odd : homogeneous true h := by
    simp [homogeneous, sigma, signed, h, eval₂RingHom]
  have eq := comm true true h h odd odd
  have bad := congrArg (fun a : A => eval (1 : ℤ) (eval 0 a)) eq
  norm_num [signed, h] at bad
