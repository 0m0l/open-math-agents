import OMAStatements.S_arxiv_2509_01602

open OMA.S_arxiv_2509_01602

namespace OMA.P_arxiv_2509_01602

theorem two_eq {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    symTwo a b = (a + b) ^ 2 - 1 := by
  unfold symTwo
  linear_combination (-1 : R) * h

theorem four_eq {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    symFour a b = (a + b) ^ 4 - 3 * (a + b) ^ 2 + 1 := by
  unfold symFour
  linear_combination (-(3 * (a ^ 2 + b ^ 2) + 5 * (a * b) - 1)) * h

end OMA.P_arxiv_2509_01602

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602.main := by
  intro R _ a b c d e f hab hcd hef
  rw [OMA.P_arxiv_2509_01602.two_eq a b hab, OMA.P_arxiv_2509_01602.two_eq c d hcd,
    OMA.P_arxiv_2509_01602.two_eq e f hef, OMA.P_arxiv_2509_01602.four_eq a b hab,
    OMA.P_arxiv_2509_01602.four_eq c d hcd]
  constructor <;> ring
