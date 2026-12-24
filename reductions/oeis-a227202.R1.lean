import OMAStatements.S_oeis_a227202

/-!
# Finite base case for OEIS A227202

Every prime `r ≤ 200` reaches the orbit of `2` under `next` (the least larger prime `q` such that the
previous term is a primitive root mod `q`), with the chain values certified inside this file.
`H1` and `H2` are the same statement for the primes above `200`, split by their residue class mod 4.
-/

namespace OMA.R_oeis_a227202_R1

open OMA.S_oeis_a227202

theorem next_eq {p q : ℕ} (hq : q.Prime) (hpq : p < q)
    (hprim : IsPrimitiveRoot (p : ZMod q) (q - 1))
    (hmin : ∀ q' : ℕ, p < q' → q' < q → q'.Prime → ¬ IsPrimitiveRoot (p : ZMod q') (q' - 1)) :
    next p = q := by
  have hmem : q ∈ {q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)} :=
    ⟨hpq, hq, hprim⟩
  have hne : ({q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)}).Nonempty :=
    ⟨q, hmem⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨h1, h2, h3⟩ := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  exact hmin (sInf {q : ℕ | p < q ∧ q.Prime ∧ IsPrimitiveRoot (p : ZMod q) (q - 1)}) h1 hlt h2 h3

set_option maxRecDepth 100000 in
theorem ord_17_23 : orderOf (17 : ZMod 23) = 22 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_17_19 : orderOf (17 : ZMod 19) = 9 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_29_41 : orderOf (29 : ZMod 41) = 40 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_29_31 : orderOf (29 : ZMod 31) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_29_37 : orderOf (29 : ZMod 37) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_41_47 : orderOf (41 : ZMod 47) = 46 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_41_43 : orderOf (41 : ZMod 43) = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_31_47 : orderOf (31 : ZMod 47) = 46 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_31_37 : orderOf (31 : ZMod 37) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_31_41 : orderOf (31 : ZMod 41) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_31_43 : orderOf (31 : ZMod 43) = 21 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_37_59 : orderOf (37 : ZMod 59) = 58 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_37_41 : orderOf (37 : ZMod 41) = 5 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_37_43 : orderOf (37 : ZMod 43) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_37_47 : orderOf (37 : ZMod 47) = 23 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_37_53 : orderOf (37 : ZMod 53) = 26 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_43_47 : orderOf (43 : ZMod 47) = 46 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_53_71 : orderOf (53 : ZMod 71) = 70 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_53_59 : orderOf (53 : ZMod 59) = 29 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_53_61 : orderOf (53 : ZMod 61) = 20 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_53_67 : orderOf (53 : ZMod 67) = 22 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_73_83 : orderOf (73 : ZMod 83) = 82 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_73_79 : orderOf (73 : ZMod 79) = 39 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_79_83 : orderOf (79 : ZMod 83) = 82 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_97_107 : orderOf (97 : ZMod 107) = 106 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_97_101 : orderOf (97 : ZMod 101) = 25 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_97_103 : orderOf (97 : ZMod 103) = 51 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_109_127 : orderOf (109 : ZMod 127) = 126 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_109_113 : orderOf (109 : ZMod 113) = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_127_131 : orderOf (127 : ZMod 131) = 130 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_131_137 : orderOf (131 : ZMod 137) = 136 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_139_149 : orderOf (139 : ZMod 149) = 148 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_151_157 : orderOf (151 : ZMod 157) = 156 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_157_179 : orderOf (157 : ZMod 179) = 178 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_157_163 : orderOf (157 : ZMod 163) = 54 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_157_167 : orderOf (157 : ZMod 167) = 83 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_157_173 : orderOf (157 : ZMod 173) = 86 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_173_191 : orderOf (173 : ZMod 191) = 190 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_173_179 : orderOf (173 : ZMod 179) = 89 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_173_181 : orderOf (173 : ZMod 181) = 60 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_193_227 : orderOf (193 : ZMod 227) = 226 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_193_197 : orderOf (193 : ZMod 197) = 49 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_193_199 : orderOf (193 : ZMod 199) = 99 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_193_211 : orderOf (193 : ZMod 211) = 35 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_193_223 : orderOf (193 : ZMod 223) = 74 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_197_199 : orderOf (197 : ZMod 199) = 198 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_199_227 : orderOf (199 : ZMod 227) = 226 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_199_211 : orderOf (199 : ZMod 211) = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_199_223 : orderOf (199 : ZMod 223) = 111 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_2_3 : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_3_5 : orderOf (3 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_5_7 : orderOf (5 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_7_11 : orderOf (7 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_11_13 : orderOf (11 : ZMod 13) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_13_19 : orderOf (13 : ZMod 19) = 18 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_13_17 : orderOf (13 : ZMod 17) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_19_23 : orderOf (19 : ZMod 23) = 22 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_23_47 : orderOf (23 : ZMod 47) = 46 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_23_29 : orderOf (23 : ZMod 29) = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_23_31 : orderOf (23 : ZMod 31) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_23_37 : orderOf (23 : ZMod 37) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_23_41 : orderOf (23 : ZMod 41) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_23_43 : orderOf (23 : ZMod 43) = 21 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_47_59 : orderOf (47 : ZMod 59) = 58 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_47_53 : orderOf (47 : ZMod 53) = 13 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_59_61 : orderOf (59 : ZMod 61) = 60 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_61_67 : orderOf (61 : ZMod 67) = 66 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_67_71 : orderOf (67 : ZMod 71) = 70 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_71_83 : orderOf (71 : ZMod 83) = 82 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_71_73 : orderOf (71 : ZMod 73) = 18 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_71_79 : orderOf (71 : ZMod 79) = 26 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_83_89 : orderOf (83 : ZMod 89) = 88 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_89_101 : orderOf (89 : ZMod 101) = 100 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_89_97 : orderOf (89 : ZMod 97) = 16 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_101_103 : orderOf (101 : ZMod 103) = 102 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_103_107 : orderOf (103 : ZMod 107) = 106 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_107_113 : orderOf (107 : ZMod 113) = 112 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_107_109 : orderOf (107 : ZMod 109) = 36 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_113_137 : orderOf (113 : ZMod 137) = 136 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_113_127 : orderOf (113 : ZMod 127) = 63 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_113_131 : orderOf (113 : ZMod 131) = 13 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_137_149 : orderOf (137 : ZMod 149) = 148 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_137_139 : orderOf (137 : ZMod 139) = 69 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_149_163 : orderOf (149 : ZMod 163) = 162 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_149_151 : orderOf (149 : ZMod 151) = 30 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_149_157 : orderOf (149 : ZMod 157) = 52 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_163_167 : orderOf (163 : ZMod 167) = 166 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_167_179 : orderOf (167 : ZMod 179) = 178 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_167_173 : orderOf (167 : ZMod 173) = 86 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_179_181 : orderOf (179 : ZMod 181) = 180 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_181_191 : orderOf (181 : ZMod 191) = 190 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_191_211 : orderOf (191 : ZMod 211) = 210 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_191_193 : orderOf (191 : ZMod 193) = 96 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_191_197 : orderOf (191 : ZMod 197) = 7 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_191_199 : orderOf (191 : ZMod 199) = 66 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_211_227 : orderOf (211 : ZMod 227) = 226 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
set_option maxRecDepth 100000 in
theorem ord_211_223 : orderOf (211 : ZMod 223) = 111 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩
theorem prim_17_23 : IsPrimitiveRoot (17 : ZMod 23) (23 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_17_23]
theorem prim_29_41 : IsPrimitiveRoot (29 : ZMod 41) (41 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_29_41]
theorem prim_41_47 : IsPrimitiveRoot (41 : ZMod 47) (47 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_41_47]
theorem prim_31_47 : IsPrimitiveRoot (31 : ZMod 47) (47 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_31_47]
theorem prim_37_59 : IsPrimitiveRoot (37 : ZMod 59) (59 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_37_59]
theorem prim_43_47 : IsPrimitiveRoot (43 : ZMod 47) (47 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_43_47]
theorem prim_53_71 : IsPrimitiveRoot (53 : ZMod 71) (71 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_53_71]
theorem prim_73_83 : IsPrimitiveRoot (73 : ZMod 83) (83 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_73_83]
theorem prim_79_83 : IsPrimitiveRoot (79 : ZMod 83) (83 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_79_83]
theorem prim_97_107 : IsPrimitiveRoot (97 : ZMod 107) (107 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_97_107]
theorem prim_109_127 : IsPrimitiveRoot (109 : ZMod 127) (127 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_109_127]
theorem prim_127_131 : IsPrimitiveRoot (127 : ZMod 131) (131 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_127_131]
theorem prim_131_137 : IsPrimitiveRoot (131 : ZMod 137) (137 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_131_137]
theorem prim_139_149 : IsPrimitiveRoot (139 : ZMod 149) (149 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_139_149]
theorem prim_151_157 : IsPrimitiveRoot (151 : ZMod 157) (157 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_151_157]
theorem prim_157_179 : IsPrimitiveRoot (157 : ZMod 179) (179 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_157_179]
theorem prim_173_191 : IsPrimitiveRoot (173 : ZMod 191) (191 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_173_191]
theorem prim_193_227 : IsPrimitiveRoot (193 : ZMod 227) (227 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_193_227]
theorem prim_197_199 : IsPrimitiveRoot (197 : ZMod 199) (199 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_197_199]
theorem prim_199_227 : IsPrimitiveRoot (199 : ZMod 227) (227 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_199_227]
theorem prim_2_3 : IsPrimitiveRoot (2 : ZMod 3) (3 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_2_3]
theorem prim_3_5 : IsPrimitiveRoot (3 : ZMod 5) (5 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_3_5]
theorem prim_5_7 : IsPrimitiveRoot (5 : ZMod 7) (7 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_5_7]
theorem prim_7_11 : IsPrimitiveRoot (7 : ZMod 11) (11 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_7_11]
theorem prim_11_13 : IsPrimitiveRoot (11 : ZMod 13) (13 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_11_13]
theorem prim_13_19 : IsPrimitiveRoot (13 : ZMod 19) (19 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_13_19]
theorem prim_19_23 : IsPrimitiveRoot (19 : ZMod 23) (23 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_19_23]
theorem prim_23_47 : IsPrimitiveRoot (23 : ZMod 47) (47 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_23_47]
theorem prim_47_59 : IsPrimitiveRoot (47 : ZMod 59) (59 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_47_59]
theorem prim_59_61 : IsPrimitiveRoot (59 : ZMod 61) (61 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_59_61]
theorem prim_61_67 : IsPrimitiveRoot (61 : ZMod 67) (67 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_61_67]
theorem prim_67_71 : IsPrimitiveRoot (67 : ZMod 71) (71 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_67_71]
theorem prim_71_83 : IsPrimitiveRoot (71 : ZMod 83) (83 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_71_83]
theorem prim_83_89 : IsPrimitiveRoot (83 : ZMod 89) (89 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_83_89]
theorem prim_89_101 : IsPrimitiveRoot (89 : ZMod 101) (101 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_89_101]
theorem prim_101_103 : IsPrimitiveRoot (101 : ZMod 103) (103 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_101_103]
theorem prim_103_107 : IsPrimitiveRoot (103 : ZMod 107) (107 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_103_107]
theorem prim_107_113 : IsPrimitiveRoot (107 : ZMod 113) (113 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_107_113]
theorem prim_113_137 : IsPrimitiveRoot (113 : ZMod 137) (137 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_113_137]
theorem prim_137_149 : IsPrimitiveRoot (137 : ZMod 149) (149 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_137_149]
theorem prim_149_163 : IsPrimitiveRoot (149 : ZMod 163) (163 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_149_163]
theorem prim_163_167 : IsPrimitiveRoot (163 : ZMod 167) (167 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_163_167]
theorem prim_167_179 : IsPrimitiveRoot (167 : ZMod 179) (179 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_167_179]
theorem prim_179_181 : IsPrimitiveRoot (179 : ZMod 181) (181 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_179_181]
theorem prim_181_191 : IsPrimitiveRoot (181 : ZMod 191) (191 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_181_191]
theorem prim_191_211 : IsPrimitiveRoot (191 : ZMod 211) (211 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_191_211]
theorem prim_211_227 : IsPrimitiveRoot (211 : ZMod 227) (227 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_211_227]
theorem neg_17_19 : ¬ IsPrimitiveRoot (17 : ZMod 19) (19 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_17_19]
  norm_num
theorem neg_29_31 : ¬ IsPrimitiveRoot (29 : ZMod 31) (31 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_29_31]
  norm_num
theorem neg_29_37 : ¬ IsPrimitiveRoot (29 : ZMod 37) (37 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_29_37]
  norm_num
theorem neg_41_43 : ¬ IsPrimitiveRoot (41 : ZMod 43) (43 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_41_43]
  norm_num
theorem neg_31_37 : ¬ IsPrimitiveRoot (31 : ZMod 37) (37 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_31_37]
  norm_num
theorem neg_31_41 : ¬ IsPrimitiveRoot (31 : ZMod 41) (41 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_31_41]
  norm_num
theorem neg_31_43 : ¬ IsPrimitiveRoot (31 : ZMod 43) (43 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_31_43]
  norm_num
theorem neg_37_41 : ¬ IsPrimitiveRoot (37 : ZMod 41) (41 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_37_41]
  norm_num
theorem neg_37_43 : ¬ IsPrimitiveRoot (37 : ZMod 43) (43 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_37_43]
  norm_num
theorem neg_37_47 : ¬ IsPrimitiveRoot (37 : ZMod 47) (47 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_37_47]
  norm_num
theorem neg_37_53 : ¬ IsPrimitiveRoot (37 : ZMod 53) (53 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_37_53]
  norm_num
theorem neg_53_59 : ¬ IsPrimitiveRoot (53 : ZMod 59) (59 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_53_59]
  norm_num
theorem neg_53_61 : ¬ IsPrimitiveRoot (53 : ZMod 61) (61 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_53_61]
  norm_num
theorem neg_53_67 : ¬ IsPrimitiveRoot (53 : ZMod 67) (67 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_53_67]
  norm_num
theorem neg_73_79 : ¬ IsPrimitiveRoot (73 : ZMod 79) (79 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_73_79]
  norm_num
theorem neg_97_101 : ¬ IsPrimitiveRoot (97 : ZMod 101) (101 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_97_101]
  norm_num
theorem neg_97_103 : ¬ IsPrimitiveRoot (97 : ZMod 103) (103 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_97_103]
  norm_num
theorem neg_109_113 : ¬ IsPrimitiveRoot (109 : ZMod 113) (113 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_109_113]
  norm_num
theorem neg_157_163 : ¬ IsPrimitiveRoot (157 : ZMod 163) (163 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_157_163]
  norm_num
theorem neg_157_167 : ¬ IsPrimitiveRoot (157 : ZMod 167) (167 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_157_167]
  norm_num
theorem neg_157_173 : ¬ IsPrimitiveRoot (157 : ZMod 173) (173 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_157_173]
  norm_num
theorem neg_173_179 : ¬ IsPrimitiveRoot (173 : ZMod 179) (179 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_173_179]
  norm_num
theorem neg_173_181 : ¬ IsPrimitiveRoot (173 : ZMod 181) (181 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_173_181]
  norm_num
theorem neg_193_197 : ¬ IsPrimitiveRoot (193 : ZMod 197) (197 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_193_197]
  norm_num
theorem neg_193_199 : ¬ IsPrimitiveRoot (193 : ZMod 199) (199 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_193_199]
  norm_num
theorem neg_193_211 : ¬ IsPrimitiveRoot (193 : ZMod 211) (211 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_193_211]
  norm_num
theorem neg_193_223 : ¬ IsPrimitiveRoot (193 : ZMod 223) (223 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_193_223]
  norm_num
theorem neg_199_211 : ¬ IsPrimitiveRoot (199 : ZMod 211) (211 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_199_211]
  norm_num
theorem neg_199_223 : ¬ IsPrimitiveRoot (199 : ZMod 223) (223 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_199_223]
  norm_num
theorem neg_13_17 : ¬ IsPrimitiveRoot (13 : ZMod 17) (17 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_13_17]
  norm_num
theorem neg_23_29 : ¬ IsPrimitiveRoot (23 : ZMod 29) (29 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_23_29]
  norm_num
theorem neg_23_31 : ¬ IsPrimitiveRoot (23 : ZMod 31) (31 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_23_31]
  norm_num
theorem neg_23_37 : ¬ IsPrimitiveRoot (23 : ZMod 37) (37 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_23_37]
  norm_num
theorem neg_23_41 : ¬ IsPrimitiveRoot (23 : ZMod 41) (41 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_23_41]
  norm_num
theorem neg_23_43 : ¬ IsPrimitiveRoot (23 : ZMod 43) (43 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_23_43]
  norm_num
theorem neg_47_53 : ¬ IsPrimitiveRoot (47 : ZMod 53) (53 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_47_53]
  norm_num
theorem neg_71_73 : ¬ IsPrimitiveRoot (71 : ZMod 73) (73 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_71_73]
  norm_num
theorem neg_71_79 : ¬ IsPrimitiveRoot (71 : ZMod 79) (79 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_71_79]
  norm_num
theorem neg_89_97 : ¬ IsPrimitiveRoot (89 : ZMod 97) (97 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_89_97]
  norm_num
theorem neg_107_109 : ¬ IsPrimitiveRoot (107 : ZMod 109) (109 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_107_109]
  norm_num
theorem neg_113_127 : ¬ IsPrimitiveRoot (113 : ZMod 127) (127 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_113_127]
  norm_num
theorem neg_113_131 : ¬ IsPrimitiveRoot (113 : ZMod 131) (131 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_113_131]
  norm_num
theorem neg_137_139 : ¬ IsPrimitiveRoot (137 : ZMod 139) (139 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_137_139]
  norm_num
theorem neg_149_151 : ¬ IsPrimitiveRoot (149 : ZMod 151) (151 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_149_151]
  norm_num
theorem neg_149_157 : ¬ IsPrimitiveRoot (149 : ZMod 157) (157 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_149_157]
  norm_num
theorem neg_167_173 : ¬ IsPrimitiveRoot (167 : ZMod 173) (173 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_167_173]
  norm_num
theorem neg_191_193 : ¬ IsPrimitiveRoot (191 : ZMod 193) (193 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_191_193]
  norm_num
theorem neg_191_197 : ¬ IsPrimitiveRoot (191 : ZMod 197) (197 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_191_197]
  norm_num
theorem neg_191_199 : ¬ IsPrimitiveRoot (191 : ZMod 199) (199 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_191_199]
  norm_num
theorem neg_211_223 : ¬ IsPrimitiveRoot (211 : ZMod 223) (223 - 1) := by
  rw [IsPrimitiveRoot.iff_orderOf, ord_211_223]
  norm_num
set_option maxRecDepth 100000 in
theorem mn_17 : ∀ q' : ℕ, 17 < q' → q' < 23 → q'.Prime → ¬ IsPrimitiveRoot (17 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_17_19 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_29 : ∀ q' : ℕ, 29 < q' → q' < 41 → q'.Prime → ¬ IsPrimitiveRoot (29 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_29_31 | exact neg_29_37 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_41 : ∀ q' : ℕ, 41 < q' → q' < 47 → q'.Prime → ¬ IsPrimitiveRoot (41 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_41_43 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_31 : ∀ q' : ℕ, 31 < q' → q' < 47 → q'.Prime → ¬ IsPrimitiveRoot (31 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_31_37 | exact neg_31_41 | exact neg_31_43 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_37 : ∀ q' : ℕ, 37 < q' → q' < 59 → q'.Prime → ¬ IsPrimitiveRoot (37 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_37_41 | exact neg_37_43 | exact neg_37_47 | exact neg_37_53 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_43 : ∀ q' : ℕ, 43 < q' → q' < 47 → q'.Prime → ¬ IsPrimitiveRoot (43 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_53 : ∀ q' : ℕ, 53 < q' → q' < 71 → q'.Prime → ¬ IsPrimitiveRoot (53 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_53_59 | exact neg_53_61 | exact neg_53_67 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_73 : ∀ q' : ℕ, 73 < q' → q' < 83 → q'.Prime → ¬ IsPrimitiveRoot (73 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_73_79 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_79 : ∀ q' : ℕ, 79 < q' → q' < 83 → q'.Prime → ¬ IsPrimitiveRoot (79 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_97 : ∀ q' : ℕ, 97 < q' → q' < 107 → q'.Prime → ¬ IsPrimitiveRoot (97 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_97_101 | exact neg_97_103 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_109 : ∀ q' : ℕ, 109 < q' → q' < 127 → q'.Prime → ¬ IsPrimitiveRoot (109 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_109_113 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_127 : ∀ q' : ℕ, 127 < q' → q' < 131 → q'.Prime → ¬ IsPrimitiveRoot (127 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_131 : ∀ q' : ℕ, 131 < q' → q' < 137 → q'.Prime → ¬ IsPrimitiveRoot (131 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_139 : ∀ q' : ℕ, 139 < q' → q' < 149 → q'.Prime → ¬ IsPrimitiveRoot (139 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_151 : ∀ q' : ℕ, 151 < q' → q' < 157 → q'.Prime → ¬ IsPrimitiveRoot (151 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_157 : ∀ q' : ℕ, 157 < q' → q' < 179 → q'.Prime → ¬ IsPrimitiveRoot (157 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_157_163 | exact neg_157_167 | exact neg_157_173 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_173 : ∀ q' : ℕ, 173 < q' → q' < 191 → q'.Prime → ¬ IsPrimitiveRoot (173 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_173_179 | exact neg_173_181 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_193 : ∀ q' : ℕ, 193 < q' → q' < 227 → q'.Prime → ¬ IsPrimitiveRoot (193 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_193_197 | exact neg_193_199 | exact neg_193_211 | exact neg_193_223 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_197 : ∀ q' : ℕ, 197 < q' → q' < 199 → q'.Prime → ¬ IsPrimitiveRoot (197 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_199 : ∀ q' : ℕ, 199 < q' → q' < 227 → q'.Prime → ¬ IsPrimitiveRoot (199 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_199_211 | exact neg_199_223 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_2 : ∀ q' : ℕ, 2 < q' → q' < 3 → q'.Prime → ¬ IsPrimitiveRoot (2 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_3 : ∀ q' : ℕ, 3 < q' → q' < 5 → q'.Prime → ¬ IsPrimitiveRoot (3 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_5 : ∀ q' : ℕ, 5 < q' → q' < 7 → q'.Prime → ¬ IsPrimitiveRoot (5 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_7 : ∀ q' : ℕ, 7 < q' → q' < 11 → q'.Prime → ¬ IsPrimitiveRoot (7 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_11 : ∀ q' : ℕ, 11 < q' → q' < 13 → q'.Prime → ¬ IsPrimitiveRoot (11 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_13 : ∀ q' : ℕ, 13 < q' → q' < 19 → q'.Prime → ¬ IsPrimitiveRoot (13 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_13_17 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_19 : ∀ q' : ℕ, 19 < q' → q' < 23 → q'.Prime → ¬ IsPrimitiveRoot (19 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_23 : ∀ q' : ℕ, 23 < q' → q' < 47 → q'.Prime → ¬ IsPrimitiveRoot (23 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_23_29 | exact neg_23_31 | exact neg_23_37 | exact neg_23_41 | exact neg_23_43 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_47 : ∀ q' : ℕ, 47 < q' → q' < 59 → q'.Prime → ¬ IsPrimitiveRoot (47 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_47_53 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_59 : ∀ q' : ℕ, 59 < q' → q' < 61 → q'.Prime → ¬ IsPrimitiveRoot (59 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_61 : ∀ q' : ℕ, 61 < q' → q' < 67 → q'.Prime → ¬ IsPrimitiveRoot (61 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_67 : ∀ q' : ℕ, 67 < q' → q' < 71 → q'.Prime → ¬ IsPrimitiveRoot (67 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_71 : ∀ q' : ℕ, 71 < q' → q' < 83 → q'.Prime → ¬ IsPrimitiveRoot (71 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_71_73 | exact neg_71_79 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_83 : ∀ q' : ℕ, 83 < q' → q' < 89 → q'.Prime → ¬ IsPrimitiveRoot (83 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_89 : ∀ q' : ℕ, 89 < q' → q' < 101 → q'.Prime → ¬ IsPrimitiveRoot (89 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_89_97 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_101 : ∀ q' : ℕ, 101 < q' → q' < 103 → q'.Prime → ¬ IsPrimitiveRoot (101 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_103 : ∀ q' : ℕ, 103 < q' → q' < 107 → q'.Prime → ¬ IsPrimitiveRoot (103 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_107 : ∀ q' : ℕ, 107 < q' → q' < 113 → q'.Prime → ¬ IsPrimitiveRoot (107 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_107_109 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_113 : ∀ q' : ℕ, 113 < q' → q' < 137 → q'.Prime → ¬ IsPrimitiveRoot (113 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_113_127 | exact neg_113_131 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_137 : ∀ q' : ℕ, 137 < q' → q' < 149 → q'.Prime → ¬ IsPrimitiveRoot (137 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_137_139 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_149 : ∀ q' : ℕ, 149 < q' → q' < 163 → q'.Prime → ¬ IsPrimitiveRoot (149 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_149_151 | exact neg_149_157 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_163 : ∀ q' : ℕ, 163 < q' → q' < 167 → q'.Prime → ¬ IsPrimitiveRoot (163 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_167 : ∀ q' : ℕ, 167 < q' → q' < 179 → q'.Prime → ¬ IsPrimitiveRoot (167 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_167_173 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_179 : ∀ q' : ℕ, 179 < q' → q' < 181 → q'.Prime → ¬ IsPrimitiveRoot (179 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_181 : ∀ q' : ℕ, 181 < q' → q' < 191 → q'.Prime → ¬ IsPrimitiveRoot (181 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first  | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_191 : ∀ q' : ℕ, 191 < q' → q' < 211 → q'.Prime → ¬ IsPrimitiveRoot (191 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_191_193 | exact neg_191_197 | exact neg_191_199 | exact absurd hq' (by decide)
set_option maxRecDepth 100000 in
theorem mn_211 : ∀ q' : ℕ, 211 < q' → q' < 227 → q'.Prime → ¬ IsPrimitiveRoot (211 : ZMod q') (q' - 1) := by
  intro q' h1 h2 hq'
  interval_cases q' <;> first | exact neg_211_223 | exact absurd hq' (by decide)
theorem nxt_17 : next 17 = 23 :=
  next_eq (p := 17) (q := 23) (by norm_num) (by norm_num) prim_17_23 mn_17
theorem nxt_29 : next 29 = 41 :=
  next_eq (p := 29) (q := 41) (by norm_num) (by norm_num) prim_29_41 mn_29
theorem nxt_41 : next 41 = 47 :=
  next_eq (p := 41) (q := 47) (by norm_num) (by norm_num) prim_41_47 mn_41
theorem nxt_31 : next 31 = 47 :=
  next_eq (p := 31) (q := 47) (by norm_num) (by norm_num) prim_31_47 mn_31
theorem nxt_37 : next 37 = 59 :=
  next_eq (p := 37) (q := 59) (by norm_num) (by norm_num) prim_37_59 mn_37
theorem nxt_43 : next 43 = 47 :=
  next_eq (p := 43) (q := 47) (by norm_num) (by norm_num) prim_43_47 mn_43
theorem nxt_53 : next 53 = 71 :=
  next_eq (p := 53) (q := 71) (by norm_num) (by norm_num) prim_53_71 mn_53
theorem nxt_73 : next 73 = 83 :=
  next_eq (p := 73) (q := 83) (by norm_num) (by norm_num) prim_73_83 mn_73
theorem nxt_79 : next 79 = 83 :=
  next_eq (p := 79) (q := 83) (by norm_num) (by norm_num) prim_79_83 mn_79
theorem nxt_97 : next 97 = 107 :=
  next_eq (p := 97) (q := 107) (by norm_num) (by norm_num) prim_97_107 mn_97
theorem nxt_109 : next 109 = 127 :=
  next_eq (p := 109) (q := 127) (by norm_num) (by norm_num) prim_109_127 mn_109
theorem nxt_127 : next 127 = 131 :=
  next_eq (p := 127) (q := 131) (by norm_num) (by norm_num) prim_127_131 mn_127
theorem nxt_131 : next 131 = 137 :=
  next_eq (p := 131) (q := 137) (by norm_num) (by norm_num) prim_131_137 mn_131
theorem nxt_139 : next 139 = 149 :=
  next_eq (p := 139) (q := 149) (by norm_num) (by norm_num) prim_139_149 mn_139
theorem nxt_151 : next 151 = 157 :=
  next_eq (p := 151) (q := 157) (by norm_num) (by norm_num) prim_151_157 mn_151
theorem nxt_157 : next 157 = 179 :=
  next_eq (p := 157) (q := 179) (by norm_num) (by norm_num) prim_157_179 mn_157
theorem nxt_173 : next 173 = 191 :=
  next_eq (p := 173) (q := 191) (by norm_num) (by norm_num) prim_173_191 mn_173
theorem nxt_193 : next 193 = 227 :=
  next_eq (p := 193) (q := 227) (by norm_num) (by norm_num) prim_193_227 mn_193
theorem nxt_197 : next 197 = 199 :=
  next_eq (p := 197) (q := 199) (by norm_num) (by norm_num) prim_197_199 mn_197
theorem nxt_199 : next 199 = 227 :=
  next_eq (p := 199) (q := 227) (by norm_num) (by norm_num) prim_199_227 mn_199
theorem nxt_2 : next 2 = 3 :=
  next_eq (p := 2) (q := 3) (by norm_num) (by norm_num) prim_2_3 mn_2
theorem nxt_3 : next 3 = 5 :=
  next_eq (p := 3) (q := 5) (by norm_num) (by norm_num) prim_3_5 mn_3
theorem nxt_5 : next 5 = 7 :=
  next_eq (p := 5) (q := 7) (by norm_num) (by norm_num) prim_5_7 mn_5
theorem nxt_7 : next 7 = 11 :=
  next_eq (p := 7) (q := 11) (by norm_num) (by norm_num) prim_7_11 mn_7
theorem nxt_11 : next 11 = 13 :=
  next_eq (p := 11) (q := 13) (by norm_num) (by norm_num) prim_11_13 mn_11
theorem nxt_13 : next 13 = 19 :=
  next_eq (p := 13) (q := 19) (by norm_num) (by norm_num) prim_13_19 mn_13
theorem nxt_19 : next 19 = 23 :=
  next_eq (p := 19) (q := 23) (by norm_num) (by norm_num) prim_19_23 mn_19
theorem nxt_23 : next 23 = 47 :=
  next_eq (p := 23) (q := 47) (by norm_num) (by norm_num) prim_23_47 mn_23
theorem nxt_47 : next 47 = 59 :=
  next_eq (p := 47) (q := 59) (by norm_num) (by norm_num) prim_47_59 mn_47
theorem nxt_59 : next 59 = 61 :=
  next_eq (p := 59) (q := 61) (by norm_num) (by norm_num) prim_59_61 mn_59
theorem nxt_61 : next 61 = 67 :=
  next_eq (p := 61) (q := 67) (by norm_num) (by norm_num) prim_61_67 mn_61
theorem nxt_67 : next 67 = 71 :=
  next_eq (p := 67) (q := 71) (by norm_num) (by norm_num) prim_67_71 mn_67
theorem nxt_71 : next 71 = 83 :=
  next_eq (p := 71) (q := 83) (by norm_num) (by norm_num) prim_71_83 mn_71
theorem nxt_83 : next 83 = 89 :=
  next_eq (p := 83) (q := 89) (by norm_num) (by norm_num) prim_83_89 mn_83
theorem nxt_89 : next 89 = 101 :=
  next_eq (p := 89) (q := 101) (by norm_num) (by norm_num) prim_89_101 mn_89
theorem nxt_101 : next 101 = 103 :=
  next_eq (p := 101) (q := 103) (by norm_num) (by norm_num) prim_101_103 mn_101
theorem nxt_103 : next 103 = 107 :=
  next_eq (p := 103) (q := 107) (by norm_num) (by norm_num) prim_103_107 mn_103
theorem nxt_107 : next 107 = 113 :=
  next_eq (p := 107) (q := 113) (by norm_num) (by norm_num) prim_107_113 mn_107
theorem nxt_113 : next 113 = 137 :=
  next_eq (p := 113) (q := 137) (by norm_num) (by norm_num) prim_113_137 mn_113
theorem nxt_137 : next 137 = 149 :=
  next_eq (p := 137) (q := 149) (by norm_num) (by norm_num) prim_137_149 mn_137
theorem nxt_149 : next 149 = 163 :=
  next_eq (p := 149) (q := 163) (by norm_num) (by norm_num) prim_149_163 mn_149
theorem nxt_163 : next 163 = 167 :=
  next_eq (p := 163) (q := 167) (by norm_num) (by norm_num) prim_163_167 mn_163
theorem nxt_167 : next 167 = 179 :=
  next_eq (p := 167) (q := 179) (by norm_num) (by norm_num) prim_167_179 mn_167
theorem nxt_179 : next 179 = 181 :=
  next_eq (p := 179) (q := 181) (by norm_num) (by norm_num) prim_179_181 mn_179
theorem nxt_181 : next 181 = 191 :=
  next_eq (p := 181) (q := 191) (by norm_num) (by norm_num) prim_181_191 mn_181
theorem nxt_191 : next 191 = 211 :=
  next_eq (p := 191) (q := 211) (by norm_num) (by norm_num) prim_191_211 mn_191
theorem nxt_211 : next 211 = 227 :=
  next_eq (p := 211) (q := 227) (by norm_num) (by norm_num) prim_211_227 mn_211
set_option maxRecDepth 100000 in
theorem join_2 : ∃ m n : ℕ, next^[m] 2 = next^[n] 2 :=
  ⟨0, 0, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_3 : ∃ m n : ℕ, next^[m] 3 = next^[n] 2 :=
  ⟨0, 1, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_5 : ∃ m n : ℕ, next^[m] 5 = next^[n] 2 :=
  ⟨0, 2, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_7 : ∃ m n : ℕ, next^[m] 7 = next^[n] 2 :=
  ⟨0, 3, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_11 : ∃ m n : ℕ, next^[m] 11 = next^[n] 2 :=
  ⟨0, 4, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_13 : ∃ m n : ℕ, next^[m] 13 = next^[n] 2 :=
  ⟨0, 5, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_17 : ∃ m n : ℕ, next^[m] 17 = next^[n] 2 :=
  ⟨1, 7, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_19 : ∃ m n : ℕ, next^[m] 19 = next^[n] 2 :=
  ⟨0, 6, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_23 : ∃ m n : ℕ, next^[m] 23 = next^[n] 2 :=
  ⟨0, 7, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_29 : ∃ m n : ℕ, next^[m] 29 = next^[n] 2 :=
  ⟨2, 8, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_31 : ∃ m n : ℕ, next^[m] 31 = next^[n] 2 :=
  ⟨1, 8, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_37 : ∃ m n : ℕ, next^[m] 37 = next^[n] 2 :=
  ⟨1, 9, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_41 : ∃ m n : ℕ, next^[m] 41 = next^[n] 2 :=
  ⟨1, 8, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_43 : ∃ m n : ℕ, next^[m] 43 = next^[n] 2 :=
  ⟨1, 8, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_47 : ∃ m n : ℕ, next^[m] 47 = next^[n] 2 :=
  ⟨0, 8, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_53 : ∃ m n : ℕ, next^[m] 53 = next^[n] 2 :=
  ⟨1, 12, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_59 : ∃ m n : ℕ, next^[m] 59 = next^[n] 2 :=
  ⟨0, 9, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_61 : ∃ m n : ℕ, next^[m] 61 = next^[n] 2 :=
  ⟨0, 10, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_67 : ∃ m n : ℕ, next^[m] 67 = next^[n] 2 :=
  ⟨0, 11, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_71 : ∃ m n : ℕ, next^[m] 71 = next^[n] 2 :=
  ⟨0, 12, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_73 : ∃ m n : ℕ, next^[m] 73 = next^[n] 2 :=
  ⟨1, 13, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_79 : ∃ m n : ℕ, next^[m] 79 = next^[n] 2 :=
  ⟨1, 13, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_83 : ∃ m n : ℕ, next^[m] 83 = next^[n] 2 :=
  ⟨0, 13, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_89 : ∃ m n : ℕ, next^[m] 89 = next^[n] 2 :=
  ⟨0, 14, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_97 : ∃ m n : ℕ, next^[m] 97 = next^[n] 2 :=
  ⟨1, 17, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_101 : ∃ m n : ℕ, next^[m] 101 = next^[n] 2 :=
  ⟨0, 15, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_103 : ∃ m n : ℕ, next^[m] 103 = next^[n] 2 :=
  ⟨0, 16, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_107 : ∃ m n : ℕ, next^[m] 107 = next^[n] 2 :=
  ⟨0, 17, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_109 : ∃ m n : ℕ, next^[m] 109 = next^[n] 2 :=
  ⟨3, 19, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_113 : ∃ m n : ℕ, next^[m] 113 = next^[n] 2 :=
  ⟨0, 18, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_127 : ∃ m n : ℕ, next^[m] 127 = next^[n] 2 :=
  ⟨2, 19, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_131 : ∃ m n : ℕ, next^[m] 131 = next^[n] 2 :=
  ⟨1, 19, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_137 : ∃ m n : ℕ, next^[m] 137 = next^[n] 2 :=
  ⟨0, 19, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_139 : ∃ m n : ℕ, next^[m] 139 = next^[n] 2 :=
  ⟨1, 20, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_149 : ∃ m n : ℕ, next^[m] 149 = next^[n] 2 :=
  ⟨0, 20, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_151 : ∃ m n : ℕ, next^[m] 151 = next^[n] 2 :=
  ⟨2, 23, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_157 : ∃ m n : ℕ, next^[m] 157 = next^[n] 2 :=
  ⟨1, 23, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_163 : ∃ m n : ℕ, next^[m] 163 = next^[n] 2 :=
  ⟨0, 21, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_167 : ∃ m n : ℕ, next^[m] 167 = next^[n] 2 :=
  ⟨0, 22, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_173 : ∃ m n : ℕ, next^[m] 173 = next^[n] 2 :=
  ⟨1, 25, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_179 : ∃ m n : ℕ, next^[m] 179 = next^[n] 2 :=
  ⟨0, 23, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_181 : ∃ m n : ℕ, next^[m] 181 = next^[n] 2 :=
  ⟨0, 24, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_191 : ∃ m n : ℕ, next^[m] 191 = next^[n] 2 :=
  ⟨0, 25, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_193 : ∃ m n : ℕ, next^[m] 193 = next^[n] 2 :=
  ⟨1, 27, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_197 : ∃ m n : ℕ, next^[m] 197 = next^[n] 2 :=
  ⟨2, 27, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
set_option maxRecDepth 100000 in
theorem join_199 : ∃ m n : ℕ, next^[m] 199 = next^[n] 2 :=
  ⟨1, 27, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, nxt_2, nxt_3, nxt_5, nxt_7, nxt_11, nxt_13, nxt_17, nxt_19, nxt_23, nxt_29, nxt_31, nxt_37, nxt_41, nxt_43, nxt_47, nxt_53, nxt_59, nxt_61, nxt_67, nxt_71, nxt_73, nxt_79, nxt_83, nxt_89, nxt_97, nxt_101, nxt_103, nxt_107, nxt_109, nxt_113, nxt_127, nxt_131, nxt_137, nxt_139, nxt_149, nxt_151, nxt_157, nxt_163, nxt_167, nxt_173, nxt_179, nxt_181, nxt_191, nxt_193, nxt_197, nxt_199, nxt_211]⟩
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 200 < r → r % 4 = 1 → ∃ m n : ℕ, next^[m] r = next^[n] 2

def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 200 < r → r % 4 = 3 → ∃ m n : ℕ, next^[m] r = next^[n] 2

theorem base_dummy : 2 = 2 := rfl

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227202.main := by
  intro H1 H2 r hr
  by_cases h200 : r ≤ 200
  · interval_cases r <;> first | exact absurd hr (by decide) | exact join_2 | exact join_3 | exact join_5 | exact join_7 | exact join_11 | exact join_13 | exact join_17 | exact join_19 | exact join_23 | exact join_29 | exact join_31 | exact join_37 | exact join_41 | exact join_43 | exact join_47 | exact join_53 | exact join_59 | exact join_61 | exact join_67 | exact join_71 | exact join_73 | exact join_79 | exact join_83 | exact join_89 | exact join_97 | exact join_101 | exact join_103 | exact join_107 | exact join_109 | exact join_113 | exact join_127 | exact join_131 | exact join_137 | exact join_139 | exact join_149 | exact join_151 | exact join_157 | exact join_163 | exact join_167 | exact join_173 | exact join_179 | exact join_181 | exact join_191 | exact join_193 | exact join_197 | exact join_199
  · have hodd : Odd r := hr.odd_of_ne_two (by omega)
    rcases hodd with ⟨k, hk⟩
    have h4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · exact H1 r hr (by omega) h4
    · exact H2 r hr (by omega) h4

end OMA.R_oeis_a227202_R1
