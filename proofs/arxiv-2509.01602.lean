-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2509_01602

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_01602.main := by
  intro R _ a b c d e f hab hcd hef
  constructor <;>
    dsimp [OMA.S_arxiv_2509_01602.symTwo, OMA.S_arxiv_2509_01602.symFour]
  · linear_combination
      (3 * (a + b) ^ 2 - a * b + 2 +
        2 * (c + d) * (e + f)) * hab +
      (e ^ 2 + e * f + f ^ 2 + 1) * hcd +
      (c + d) ^ 2 * hef
  · linear_combination
      (3 * (a + b) ^ 2 + 2 * (c + d) ^ 2 -
        a * b - c * d + 3) * hab +
      (2 * (a + b) ^ 2 + 3 * (c + d) ^ 2 -
        a * b - c * d + 3) * hcd
