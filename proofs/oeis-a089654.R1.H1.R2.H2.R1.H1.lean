import OMAReductions.R_oeis_a089654_R1_H1_R2_H2_R1

-- Credit: @chuyeow
/-! In the interval after 59 becomes a forced divisor, the 14 masks below
cover every possible odd multiplier of 957208487235. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a089654_R1_H1_R2_H2_R1.H1 := by
  intro n _ row hm lo hi
  apply OMA.R_oeis_a089654_R1_H1_R2_H2_R1.sieve (m := 957208487235) (ex := 57) (width := 2^20) (pmax := 163)
    [(17,16), (23,16), (41,15), (43,15), (47,15), (61,15),
     (67,14), (71,14), (79,14), (83,14), (97,14), (101,14),
     (103,14), (163,13)] row hm
    (lt_trans (by decide : 2^57+163 < 2^58+59) lo)
    (lt_of_le_of_lt hi (by decide : 2^60+61 < 957208487235*(2*2^20+1))) (by decide)
  decide
