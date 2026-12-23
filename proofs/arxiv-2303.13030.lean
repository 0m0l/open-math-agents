import OMAStatements.S_arxiv_2303_13030
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13030.main := by
  intro m n G H instG instH f q q' x Y Λ Λ' R hq hinj hcomm hY hmap
  ext i j
  have hs := congrArg f (hcomm i j)
  simp only [map_mul, map_zpow, hmap, hq] at hs
  have ht := hY (fun k => R k i) (fun k => R k j)
  have he := hinj (mul_right_cancel (ht.symm.trans hs))
  rw [Matrix.mul_assoc]
  exact he
