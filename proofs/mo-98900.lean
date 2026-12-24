-- Credit: @zhibuzhibu
import OMAStatements.S_mo_98900

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_98900.main) := by
  intro h
  have hthird := (h (1 / 3) (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbad := (h (2 / 3) (by norm_num) (by norm_num)).mp (by
    intro s hs₀ hs₁
    simpa only [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num,
      show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num, add_comm]
      using hthird s hs₀ hs₁)
  norm_num at hbad
