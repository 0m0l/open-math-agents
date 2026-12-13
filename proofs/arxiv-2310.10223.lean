import OMAStatements.S_arxiv_2310_10223
import Mathlib
open OMA.S_arxiv_2310_10223
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz A B C
  have b := B 0
  have d := B 2
  have e := A 1
  have f := A 0
  have g := B 6
  have h := A 8
  have j := A 3
  have k := A 2
  have l := A 9
  have p := ha 1
  have q := ha 2
  have r := ha 3
  have s := ha 4
  have t := ha 5
  have v := ha 6
  have w := ha 7
  have n := ha 8
  have X := hx 2
  have Y := hx 3
  have Z := hz 2
  have U := hz 3
  have V := hz 6
  have W := hz 1
  have T := hz 4
  have H := hz 7
  have I := hz 5
  have J := hz 8
  norm_num [y,u] at *
  simp only [p,q,r,s,t,v,w,n,X,Y,Z,V,U,H,T,W,J,I] at d e g h j k l ⊢
  constructor
  · grind
  · grind
