import OMAStatements.S_oeis_a196935
import Mathlib

/-! # Reduction oeis-a196935.R2

A196935: `a(n)` counts the `k > 0` with `6k < prime(n)` and `prime(n) ± 6k` prime.
The conjecture `a(n) > 0` for all `n ≥ 5` needs, for every prime `p`, primes
`q, r` with `q + r = 2p`, `q < p < r` and `q ≡ r ≡ p (mod 6)`; no such statement is known.

Split at `n = 200`: the finite range `5 ≤ n ≤ 200` is proved here by interval_cases
with explicit witnesses `k`.  The values `prime n` are pinned by `Nat.nth_count`
against a chain of `Nat.count` values (this avoids any `decide` over the noncomputable
`Nat.nth`).  The residual tail is split into the even and odd `n` cases `H1`, `H2`.
-/

namespace OMA.R_oeis_a196935_R2

open OMA.S_oeis_a196935

set_option maxRecDepth 20000 in
lemma count_11 : Nat.count Nat.Prime 11 = 4 := by decide

set_option maxRecDepth 20000 in
lemma count_13 : Nat.count Nat.Prime 13 = 5 := by
  rw [show 13 = 11 + 2 by norm_num, Nat.count_add, count_11]
  have h : Nat.count (fun k => Nat.Prime (11 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_17 : Nat.count Nat.Prime 17 = 6 := by
  rw [show 17 = 13 + 4 by norm_num, Nat.count_add, count_13]
  have h : Nat.count (fun k => Nat.Prime (13 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_19 : Nat.count Nat.Prime 19 = 7 := by
  rw [show 19 = 17 + 2 by norm_num, Nat.count_add, count_17]
  have h : Nat.count (fun k => Nat.Prime (17 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_23 : Nat.count Nat.Prime 23 = 8 := by
  rw [show 23 = 19 + 4 by norm_num, Nat.count_add, count_19]
  have h : Nat.count (fun k => Nat.Prime (19 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_29 : Nat.count Nat.Prime 29 = 9 := by
  rw [show 29 = 23 + 6 by norm_num, Nat.count_add, count_23]
  have h : Nat.count (fun k => Nat.Prime (23 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_31 : Nat.count Nat.Prime 31 = 10 := by
  rw [show 31 = 29 + 2 by norm_num, Nat.count_add, count_29]
  have h : Nat.count (fun k => Nat.Prime (29 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_37 : Nat.count Nat.Prime 37 = 11 := by
  rw [show 37 = 31 + 6 by norm_num, Nat.count_add, count_31]
  have h : Nat.count (fun k => Nat.Prime (31 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_41 : Nat.count Nat.Prime 41 = 12 := by
  rw [show 41 = 37 + 4 by norm_num, Nat.count_add, count_37]
  have h : Nat.count (fun k => Nat.Prime (37 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_43 : Nat.count Nat.Prime 43 = 13 := by
  rw [show 43 = 41 + 2 by norm_num, Nat.count_add, count_41]
  have h : Nat.count (fun k => Nat.Prime (41 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_47 : Nat.count Nat.Prime 47 = 14 := by
  rw [show 47 = 43 + 4 by norm_num, Nat.count_add, count_43]
  have h : Nat.count (fun k => Nat.Prime (43 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_53 : Nat.count Nat.Prime 53 = 15 := by
  rw [show 53 = 47 + 6 by norm_num, Nat.count_add, count_47]
  have h : Nat.count (fun k => Nat.Prime (47 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_59 : Nat.count Nat.Prime 59 = 16 := by
  rw [show 59 = 53 + 6 by norm_num, Nat.count_add, count_53]
  have h : Nat.count (fun k => Nat.Prime (53 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_61 : Nat.count Nat.Prime 61 = 17 := by
  rw [show 61 = 59 + 2 by norm_num, Nat.count_add, count_59]
  have h : Nat.count (fun k => Nat.Prime (59 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_67 : Nat.count Nat.Prime 67 = 18 := by
  rw [show 67 = 61 + 6 by norm_num, Nat.count_add, count_61]
  have h : Nat.count (fun k => Nat.Prime (61 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_71 : Nat.count Nat.Prime 71 = 19 := by
  rw [show 71 = 67 + 4 by norm_num, Nat.count_add, count_67]
  have h : Nat.count (fun k => Nat.Prime (67 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_73 : Nat.count Nat.Prime 73 = 20 := by
  rw [show 73 = 71 + 2 by norm_num, Nat.count_add, count_71]
  have h : Nat.count (fun k => Nat.Prime (71 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_79 : Nat.count Nat.Prime 79 = 21 := by
  rw [show 79 = 73 + 6 by norm_num, Nat.count_add, count_73]
  have h : Nat.count (fun k => Nat.Prime (73 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_83 : Nat.count Nat.Prime 83 = 22 := by
  rw [show 83 = 79 + 4 by norm_num, Nat.count_add, count_79]
  have h : Nat.count (fun k => Nat.Prime (79 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_89 : Nat.count Nat.Prime 89 = 23 := by
  rw [show 89 = 83 + 6 by norm_num, Nat.count_add, count_83]
  have h : Nat.count (fun k => Nat.Prime (83 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_97 : Nat.count Nat.Prime 97 = 24 := by
  rw [show 97 = 89 + 8 by norm_num, Nat.count_add, count_89]
  have h : Nat.count (fun k => Nat.Prime (89 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_101 : Nat.count Nat.Prime 101 = 25 := by
  rw [show 101 = 97 + 4 by norm_num, Nat.count_add, count_97]
  have h : Nat.count (fun k => Nat.Prime (97 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_103 : Nat.count Nat.Prime 103 = 26 := by
  rw [show 103 = 101 + 2 by norm_num, Nat.count_add, count_101]
  have h : Nat.count (fun k => Nat.Prime (101 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_107 : Nat.count Nat.Prime 107 = 27 := by
  rw [show 107 = 103 + 4 by norm_num, Nat.count_add, count_103]
  have h : Nat.count (fun k => Nat.Prime (103 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_109 : Nat.count Nat.Prime 109 = 28 := by
  rw [show 109 = 107 + 2 by norm_num, Nat.count_add, count_107]
  have h : Nat.count (fun k => Nat.Prime (107 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_113 : Nat.count Nat.Prime 113 = 29 := by
  rw [show 113 = 109 + 4 by norm_num, Nat.count_add, count_109]
  have h : Nat.count (fun k => Nat.Prime (109 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_127 : Nat.count Nat.Prime 127 = 30 := by
  rw [show 127 = 113 + 14 by norm_num, Nat.count_add, count_113]
  have h : Nat.count (fun k => Nat.Prime (113 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_131 : Nat.count Nat.Prime 131 = 31 := by
  rw [show 131 = 127 + 4 by norm_num, Nat.count_add, count_127]
  have h : Nat.count (fun k => Nat.Prime (127 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_137 : Nat.count Nat.Prime 137 = 32 := by
  rw [show 137 = 131 + 6 by norm_num, Nat.count_add, count_131]
  have h : Nat.count (fun k => Nat.Prime (131 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_139 : Nat.count Nat.Prime 139 = 33 := by
  rw [show 139 = 137 + 2 by norm_num, Nat.count_add, count_137]
  have h : Nat.count (fun k => Nat.Prime (137 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_149 : Nat.count Nat.Prime 149 = 34 := by
  rw [show 149 = 139 + 10 by norm_num, Nat.count_add, count_139]
  have h : Nat.count (fun k => Nat.Prime (139 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_151 : Nat.count Nat.Prime 151 = 35 := by
  rw [show 151 = 149 + 2 by norm_num, Nat.count_add, count_149]
  have h : Nat.count (fun k => Nat.Prime (149 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_157 : Nat.count Nat.Prime 157 = 36 := by
  rw [show 157 = 151 + 6 by norm_num, Nat.count_add, count_151]
  have h : Nat.count (fun k => Nat.Prime (151 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_163 : Nat.count Nat.Prime 163 = 37 := by
  rw [show 163 = 157 + 6 by norm_num, Nat.count_add, count_157]
  have h : Nat.count (fun k => Nat.Prime (157 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_167 : Nat.count Nat.Prime 167 = 38 := by
  rw [show 167 = 163 + 4 by norm_num, Nat.count_add, count_163]
  have h : Nat.count (fun k => Nat.Prime (163 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_173 : Nat.count Nat.Prime 173 = 39 := by
  rw [show 173 = 167 + 6 by norm_num, Nat.count_add, count_167]
  have h : Nat.count (fun k => Nat.Prime (167 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_179 : Nat.count Nat.Prime 179 = 40 := by
  rw [show 179 = 173 + 6 by norm_num, Nat.count_add, count_173]
  have h : Nat.count (fun k => Nat.Prime (173 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_181 : Nat.count Nat.Prime 181 = 41 := by
  rw [show 181 = 179 + 2 by norm_num, Nat.count_add, count_179]
  have h : Nat.count (fun k => Nat.Prime (179 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_191 : Nat.count Nat.Prime 191 = 42 := by
  rw [show 191 = 181 + 10 by norm_num, Nat.count_add, count_181]
  have h : Nat.count (fun k => Nat.Prime (181 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_193 : Nat.count Nat.Prime 193 = 43 := by
  rw [show 193 = 191 + 2 by norm_num, Nat.count_add, count_191]
  have h : Nat.count (fun k => Nat.Prime (191 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_197 : Nat.count Nat.Prime 197 = 44 := by
  rw [show 197 = 193 + 4 by norm_num, Nat.count_add, count_193]
  have h : Nat.count (fun k => Nat.Prime (193 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_199 : Nat.count Nat.Prime 199 = 45 := by
  rw [show 199 = 197 + 2 by norm_num, Nat.count_add, count_197]
  have h : Nat.count (fun k => Nat.Prime (197 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_211 : Nat.count Nat.Prime 211 = 46 := by
  rw [show 211 = 199 + 12 by norm_num, Nat.count_add, count_199]
  have h : Nat.count (fun k => Nat.Prime (199 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_223 : Nat.count Nat.Prime 223 = 47 := by
  rw [show 223 = 211 + 12 by norm_num, Nat.count_add, count_211]
  have h : Nat.count (fun k => Nat.Prime (211 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_227 : Nat.count Nat.Prime 227 = 48 := by
  rw [show 227 = 223 + 4 by norm_num, Nat.count_add, count_223]
  have h : Nat.count (fun k => Nat.Prime (223 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_229 : Nat.count Nat.Prime 229 = 49 := by
  rw [show 229 = 227 + 2 by norm_num, Nat.count_add, count_227]
  have h : Nat.count (fun k => Nat.Prime (227 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_233 : Nat.count Nat.Prime 233 = 50 := by
  rw [show 233 = 229 + 4 by norm_num, Nat.count_add, count_229]
  have h : Nat.count (fun k => Nat.Prime (229 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_239 : Nat.count Nat.Prime 239 = 51 := by
  rw [show 239 = 233 + 6 by norm_num, Nat.count_add, count_233]
  have h : Nat.count (fun k => Nat.Prime (233 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_241 : Nat.count Nat.Prime 241 = 52 := by
  rw [show 241 = 239 + 2 by norm_num, Nat.count_add, count_239]
  have h : Nat.count (fun k => Nat.Prime (239 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_251 : Nat.count Nat.Prime 251 = 53 := by
  rw [show 251 = 241 + 10 by norm_num, Nat.count_add, count_241]
  have h : Nat.count (fun k => Nat.Prime (241 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_257 : Nat.count Nat.Prime 257 = 54 := by
  rw [show 257 = 251 + 6 by norm_num, Nat.count_add, count_251]
  have h : Nat.count (fun k => Nat.Prime (251 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_263 : Nat.count Nat.Prime 263 = 55 := by
  rw [show 263 = 257 + 6 by norm_num, Nat.count_add, count_257]
  have h : Nat.count (fun k => Nat.Prime (257 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_269 : Nat.count Nat.Prime 269 = 56 := by
  rw [show 269 = 263 + 6 by norm_num, Nat.count_add, count_263]
  have h : Nat.count (fun k => Nat.Prime (263 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_271 : Nat.count Nat.Prime 271 = 57 := by
  rw [show 271 = 269 + 2 by norm_num, Nat.count_add, count_269]
  have h : Nat.count (fun k => Nat.Prime (269 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_277 : Nat.count Nat.Prime 277 = 58 := by
  rw [show 277 = 271 + 6 by norm_num, Nat.count_add, count_271]
  have h : Nat.count (fun k => Nat.Prime (271 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_281 : Nat.count Nat.Prime 281 = 59 := by
  rw [show 281 = 277 + 4 by norm_num, Nat.count_add, count_277]
  have h : Nat.count (fun k => Nat.Prime (277 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_283 : Nat.count Nat.Prime 283 = 60 := by
  rw [show 283 = 281 + 2 by norm_num, Nat.count_add, count_281]
  have h : Nat.count (fun k => Nat.Prime (281 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_293 : Nat.count Nat.Prime 293 = 61 := by
  rw [show 293 = 283 + 10 by norm_num, Nat.count_add, count_283]
  have h : Nat.count (fun k => Nat.Prime (283 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_307 : Nat.count Nat.Prime 307 = 62 := by
  rw [show 307 = 293 + 14 by norm_num, Nat.count_add, count_293]
  have h : Nat.count (fun k => Nat.Prime (293 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_311 : Nat.count Nat.Prime 311 = 63 := by
  rw [show 311 = 307 + 4 by norm_num, Nat.count_add, count_307]
  have h : Nat.count (fun k => Nat.Prime (307 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_313 : Nat.count Nat.Prime 313 = 64 := by
  rw [show 313 = 311 + 2 by norm_num, Nat.count_add, count_311]
  have h : Nat.count (fun k => Nat.Prime (311 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_317 : Nat.count Nat.Prime 317 = 65 := by
  rw [show 317 = 313 + 4 by norm_num, Nat.count_add, count_313]
  have h : Nat.count (fun k => Nat.Prime (313 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_331 : Nat.count Nat.Prime 331 = 66 := by
  rw [show 331 = 317 + 14 by norm_num, Nat.count_add, count_317]
  have h : Nat.count (fun k => Nat.Prime (317 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_337 : Nat.count Nat.Prime 337 = 67 := by
  rw [show 337 = 331 + 6 by norm_num, Nat.count_add, count_331]
  have h : Nat.count (fun k => Nat.Prime (331 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_347 : Nat.count Nat.Prime 347 = 68 := by
  rw [show 347 = 337 + 10 by norm_num, Nat.count_add, count_337]
  have h : Nat.count (fun k => Nat.Prime (337 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_349 : Nat.count Nat.Prime 349 = 69 := by
  rw [show 349 = 347 + 2 by norm_num, Nat.count_add, count_347]
  have h : Nat.count (fun k => Nat.Prime (347 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_353 : Nat.count Nat.Prime 353 = 70 := by
  rw [show 353 = 349 + 4 by norm_num, Nat.count_add, count_349]
  have h : Nat.count (fun k => Nat.Prime (349 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_359 : Nat.count Nat.Prime 359 = 71 := by
  rw [show 359 = 353 + 6 by norm_num, Nat.count_add, count_353]
  have h : Nat.count (fun k => Nat.Prime (353 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_367 : Nat.count Nat.Prime 367 = 72 := by
  rw [show 367 = 359 + 8 by norm_num, Nat.count_add, count_359]
  have h : Nat.count (fun k => Nat.Prime (359 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_373 : Nat.count Nat.Prime 373 = 73 := by
  rw [show 373 = 367 + 6 by norm_num, Nat.count_add, count_367]
  have h : Nat.count (fun k => Nat.Prime (367 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_379 : Nat.count Nat.Prime 379 = 74 := by
  rw [show 379 = 373 + 6 by norm_num, Nat.count_add, count_373]
  have h : Nat.count (fun k => Nat.Prime (373 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_383 : Nat.count Nat.Prime 383 = 75 := by
  rw [show 383 = 379 + 4 by norm_num, Nat.count_add, count_379]
  have h : Nat.count (fun k => Nat.Prime (379 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_389 : Nat.count Nat.Prime 389 = 76 := by
  rw [show 389 = 383 + 6 by norm_num, Nat.count_add, count_383]
  have h : Nat.count (fun k => Nat.Prime (383 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_397 : Nat.count Nat.Prime 397 = 77 := by
  rw [show 397 = 389 + 8 by norm_num, Nat.count_add, count_389]
  have h : Nat.count (fun k => Nat.Prime (389 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_401 : Nat.count Nat.Prime 401 = 78 := by
  rw [show 401 = 397 + 4 by norm_num, Nat.count_add, count_397]
  have h : Nat.count (fun k => Nat.Prime (397 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_409 : Nat.count Nat.Prime 409 = 79 := by
  rw [show 409 = 401 + 8 by norm_num, Nat.count_add, count_401]
  have h : Nat.count (fun k => Nat.Prime (401 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_419 : Nat.count Nat.Prime 419 = 80 := by
  rw [show 419 = 409 + 10 by norm_num, Nat.count_add, count_409]
  have h : Nat.count (fun k => Nat.Prime (409 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_421 : Nat.count Nat.Prime 421 = 81 := by
  rw [show 421 = 419 + 2 by norm_num, Nat.count_add, count_419]
  have h : Nat.count (fun k => Nat.Prime (419 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_431 : Nat.count Nat.Prime 431 = 82 := by
  rw [show 431 = 421 + 10 by norm_num, Nat.count_add, count_421]
  have h : Nat.count (fun k => Nat.Prime (421 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_433 : Nat.count Nat.Prime 433 = 83 := by
  rw [show 433 = 431 + 2 by norm_num, Nat.count_add, count_431]
  have h : Nat.count (fun k => Nat.Prime (431 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_439 : Nat.count Nat.Prime 439 = 84 := by
  rw [show 439 = 433 + 6 by norm_num, Nat.count_add, count_433]
  have h : Nat.count (fun k => Nat.Prime (433 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_443 : Nat.count Nat.Prime 443 = 85 := by
  rw [show 443 = 439 + 4 by norm_num, Nat.count_add, count_439]
  have h : Nat.count (fun k => Nat.Prime (439 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_449 : Nat.count Nat.Prime 449 = 86 := by
  rw [show 449 = 443 + 6 by norm_num, Nat.count_add, count_443]
  have h : Nat.count (fun k => Nat.Prime (443 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_457 : Nat.count Nat.Prime 457 = 87 := by
  rw [show 457 = 449 + 8 by norm_num, Nat.count_add, count_449]
  have h : Nat.count (fun k => Nat.Prime (449 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_461 : Nat.count Nat.Prime 461 = 88 := by
  rw [show 461 = 457 + 4 by norm_num, Nat.count_add, count_457]
  have h : Nat.count (fun k => Nat.Prime (457 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_463 : Nat.count Nat.Prime 463 = 89 := by
  rw [show 463 = 461 + 2 by norm_num, Nat.count_add, count_461]
  have h : Nat.count (fun k => Nat.Prime (461 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_467 : Nat.count Nat.Prime 467 = 90 := by
  rw [show 467 = 463 + 4 by norm_num, Nat.count_add, count_463]
  have h : Nat.count (fun k => Nat.Prime (463 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_479 : Nat.count Nat.Prime 479 = 91 := by
  rw [show 479 = 467 + 12 by norm_num, Nat.count_add, count_467]
  have h : Nat.count (fun k => Nat.Prime (467 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_487 : Nat.count Nat.Prime 487 = 92 := by
  rw [show 487 = 479 + 8 by norm_num, Nat.count_add, count_479]
  have h : Nat.count (fun k => Nat.Prime (479 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_491 : Nat.count Nat.Prime 491 = 93 := by
  rw [show 491 = 487 + 4 by norm_num, Nat.count_add, count_487]
  have h : Nat.count (fun k => Nat.Prime (487 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_499 : Nat.count Nat.Prime 499 = 94 := by
  rw [show 499 = 491 + 8 by norm_num, Nat.count_add, count_491]
  have h : Nat.count (fun k => Nat.Prime (491 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_503 : Nat.count Nat.Prime 503 = 95 := by
  rw [show 503 = 499 + 4 by norm_num, Nat.count_add, count_499]
  have h : Nat.count (fun k => Nat.Prime (499 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_509 : Nat.count Nat.Prime 509 = 96 := by
  rw [show 509 = 503 + 6 by norm_num, Nat.count_add, count_503]
  have h : Nat.count (fun k => Nat.Prime (503 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_521 : Nat.count Nat.Prime 521 = 97 := by
  rw [show 521 = 509 + 12 by norm_num, Nat.count_add, count_509]
  have h : Nat.count (fun k => Nat.Prime (509 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_523 : Nat.count Nat.Prime 523 = 98 := by
  rw [show 523 = 521 + 2 by norm_num, Nat.count_add, count_521]
  have h : Nat.count (fun k => Nat.Prime (521 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_541 : Nat.count Nat.Prime 541 = 99 := by
  rw [show 541 = 523 + 18 by norm_num, Nat.count_add, count_523]
  have h : Nat.count (fun k => Nat.Prime (523 + k)) 18 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_547 : Nat.count Nat.Prime 547 = 100 := by
  rw [show 547 = 541 + 6 by norm_num, Nat.count_add, count_541]
  have h : Nat.count (fun k => Nat.Prime (541 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_557 : Nat.count Nat.Prime 557 = 101 := by
  rw [show 557 = 547 + 10 by norm_num, Nat.count_add, count_547]
  have h : Nat.count (fun k => Nat.Prime (547 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_563 : Nat.count Nat.Prime 563 = 102 := by
  rw [show 563 = 557 + 6 by norm_num, Nat.count_add, count_557]
  have h : Nat.count (fun k => Nat.Prime (557 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_569 : Nat.count Nat.Prime 569 = 103 := by
  rw [show 569 = 563 + 6 by norm_num, Nat.count_add, count_563]
  have h : Nat.count (fun k => Nat.Prime (563 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_571 : Nat.count Nat.Prime 571 = 104 := by
  rw [show 571 = 569 + 2 by norm_num, Nat.count_add, count_569]
  have h : Nat.count (fun k => Nat.Prime (569 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_577 : Nat.count Nat.Prime 577 = 105 := by
  rw [show 577 = 571 + 6 by norm_num, Nat.count_add, count_571]
  have h : Nat.count (fun k => Nat.Prime (571 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_587 : Nat.count Nat.Prime 587 = 106 := by
  rw [show 587 = 577 + 10 by norm_num, Nat.count_add, count_577]
  have h : Nat.count (fun k => Nat.Prime (577 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_593 : Nat.count Nat.Prime 593 = 107 := by
  rw [show 593 = 587 + 6 by norm_num, Nat.count_add, count_587]
  have h : Nat.count (fun k => Nat.Prime (587 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_599 : Nat.count Nat.Prime 599 = 108 := by
  rw [show 599 = 593 + 6 by norm_num, Nat.count_add, count_593]
  have h : Nat.count (fun k => Nat.Prime (593 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_601 : Nat.count Nat.Prime 601 = 109 := by
  rw [show 601 = 599 + 2 by norm_num, Nat.count_add, count_599]
  have h : Nat.count (fun k => Nat.Prime (599 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_607 : Nat.count Nat.Prime 607 = 110 := by
  rw [show 607 = 601 + 6 by norm_num, Nat.count_add, count_601]
  have h : Nat.count (fun k => Nat.Prime (601 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_613 : Nat.count Nat.Prime 613 = 111 := by
  rw [show 613 = 607 + 6 by norm_num, Nat.count_add, count_607]
  have h : Nat.count (fun k => Nat.Prime (607 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_617 : Nat.count Nat.Prime 617 = 112 := by
  rw [show 617 = 613 + 4 by norm_num, Nat.count_add, count_613]
  have h : Nat.count (fun k => Nat.Prime (613 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_619 : Nat.count Nat.Prime 619 = 113 := by
  rw [show 619 = 617 + 2 by norm_num, Nat.count_add, count_617]
  have h : Nat.count (fun k => Nat.Prime (617 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_631 : Nat.count Nat.Prime 631 = 114 := by
  rw [show 631 = 619 + 12 by norm_num, Nat.count_add, count_619]
  have h : Nat.count (fun k => Nat.Prime (619 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_641 : Nat.count Nat.Prime 641 = 115 := by
  rw [show 641 = 631 + 10 by norm_num, Nat.count_add, count_631]
  have h : Nat.count (fun k => Nat.Prime (631 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_643 : Nat.count Nat.Prime 643 = 116 := by
  rw [show 643 = 641 + 2 by norm_num, Nat.count_add, count_641]
  have h : Nat.count (fun k => Nat.Prime (641 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_647 : Nat.count Nat.Prime 647 = 117 := by
  rw [show 647 = 643 + 4 by norm_num, Nat.count_add, count_643]
  have h : Nat.count (fun k => Nat.Prime (643 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_653 : Nat.count Nat.Prime 653 = 118 := by
  rw [show 653 = 647 + 6 by norm_num, Nat.count_add, count_647]
  have h : Nat.count (fun k => Nat.Prime (647 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_659 : Nat.count Nat.Prime 659 = 119 := by
  rw [show 659 = 653 + 6 by norm_num, Nat.count_add, count_653]
  have h : Nat.count (fun k => Nat.Prime (653 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_661 : Nat.count Nat.Prime 661 = 120 := by
  rw [show 661 = 659 + 2 by norm_num, Nat.count_add, count_659]
  have h : Nat.count (fun k => Nat.Prime (659 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_673 : Nat.count Nat.Prime 673 = 121 := by
  rw [show 673 = 661 + 12 by norm_num, Nat.count_add, count_661]
  have h : Nat.count (fun k => Nat.Prime (661 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_677 : Nat.count Nat.Prime 677 = 122 := by
  rw [show 677 = 673 + 4 by norm_num, Nat.count_add, count_673]
  have h : Nat.count (fun k => Nat.Prime (673 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_683 : Nat.count Nat.Prime 683 = 123 := by
  rw [show 683 = 677 + 6 by norm_num, Nat.count_add, count_677]
  have h : Nat.count (fun k => Nat.Prime (677 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_691 : Nat.count Nat.Prime 691 = 124 := by
  rw [show 691 = 683 + 8 by norm_num, Nat.count_add, count_683]
  have h : Nat.count (fun k => Nat.Prime (683 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_701 : Nat.count Nat.Prime 701 = 125 := by
  rw [show 701 = 691 + 10 by norm_num, Nat.count_add, count_691]
  have h : Nat.count (fun k => Nat.Prime (691 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_709 : Nat.count Nat.Prime 709 = 126 := by
  rw [show 709 = 701 + 8 by norm_num, Nat.count_add, count_701]
  have h : Nat.count (fun k => Nat.Prime (701 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_719 : Nat.count Nat.Prime 719 = 127 := by
  rw [show 719 = 709 + 10 by norm_num, Nat.count_add, count_709]
  have h : Nat.count (fun k => Nat.Prime (709 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_727 : Nat.count Nat.Prime 727 = 128 := by
  rw [show 727 = 719 + 8 by norm_num, Nat.count_add, count_719]
  have h : Nat.count (fun k => Nat.Prime (719 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_733 : Nat.count Nat.Prime 733 = 129 := by
  rw [show 733 = 727 + 6 by norm_num, Nat.count_add, count_727]
  have h : Nat.count (fun k => Nat.Prime (727 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_739 : Nat.count Nat.Prime 739 = 130 := by
  rw [show 739 = 733 + 6 by norm_num, Nat.count_add, count_733]
  have h : Nat.count (fun k => Nat.Prime (733 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_743 : Nat.count Nat.Prime 743 = 131 := by
  rw [show 743 = 739 + 4 by norm_num, Nat.count_add, count_739]
  have h : Nat.count (fun k => Nat.Prime (739 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_751 : Nat.count Nat.Prime 751 = 132 := by
  rw [show 751 = 743 + 8 by norm_num, Nat.count_add, count_743]
  have h : Nat.count (fun k => Nat.Prime (743 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_757 : Nat.count Nat.Prime 757 = 133 := by
  rw [show 757 = 751 + 6 by norm_num, Nat.count_add, count_751]
  have h : Nat.count (fun k => Nat.Prime (751 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_761 : Nat.count Nat.Prime 761 = 134 := by
  rw [show 761 = 757 + 4 by norm_num, Nat.count_add, count_757]
  have h : Nat.count (fun k => Nat.Prime (757 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_769 : Nat.count Nat.Prime 769 = 135 := by
  rw [show 769 = 761 + 8 by norm_num, Nat.count_add, count_761]
  have h : Nat.count (fun k => Nat.Prime (761 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_773 : Nat.count Nat.Prime 773 = 136 := by
  rw [show 773 = 769 + 4 by norm_num, Nat.count_add, count_769]
  have h : Nat.count (fun k => Nat.Prime (769 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_787 : Nat.count Nat.Prime 787 = 137 := by
  rw [show 787 = 773 + 14 by norm_num, Nat.count_add, count_773]
  have h : Nat.count (fun k => Nat.Prime (773 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_797 : Nat.count Nat.Prime 797 = 138 := by
  rw [show 797 = 787 + 10 by norm_num, Nat.count_add, count_787]
  have h : Nat.count (fun k => Nat.Prime (787 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_809 : Nat.count Nat.Prime 809 = 139 := by
  rw [show 809 = 797 + 12 by norm_num, Nat.count_add, count_797]
  have h : Nat.count (fun k => Nat.Prime (797 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_811 : Nat.count Nat.Prime 811 = 140 := by
  rw [show 811 = 809 + 2 by norm_num, Nat.count_add, count_809]
  have h : Nat.count (fun k => Nat.Prime (809 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_821 : Nat.count Nat.Prime 821 = 141 := by
  rw [show 821 = 811 + 10 by norm_num, Nat.count_add, count_811]
  have h : Nat.count (fun k => Nat.Prime (811 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_823 : Nat.count Nat.Prime 823 = 142 := by
  rw [show 823 = 821 + 2 by norm_num, Nat.count_add, count_821]
  have h : Nat.count (fun k => Nat.Prime (821 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_827 : Nat.count Nat.Prime 827 = 143 := by
  rw [show 827 = 823 + 4 by norm_num, Nat.count_add, count_823]
  have h : Nat.count (fun k => Nat.Prime (823 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_829 : Nat.count Nat.Prime 829 = 144 := by
  rw [show 829 = 827 + 2 by norm_num, Nat.count_add, count_827]
  have h : Nat.count (fun k => Nat.Prime (827 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_839 : Nat.count Nat.Prime 839 = 145 := by
  rw [show 839 = 829 + 10 by norm_num, Nat.count_add, count_829]
  have h : Nat.count (fun k => Nat.Prime (829 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_853 : Nat.count Nat.Prime 853 = 146 := by
  rw [show 853 = 839 + 14 by norm_num, Nat.count_add, count_839]
  have h : Nat.count (fun k => Nat.Prime (839 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_857 : Nat.count Nat.Prime 857 = 147 := by
  rw [show 857 = 853 + 4 by norm_num, Nat.count_add, count_853]
  have h : Nat.count (fun k => Nat.Prime (853 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_859 : Nat.count Nat.Prime 859 = 148 := by
  rw [show 859 = 857 + 2 by norm_num, Nat.count_add, count_857]
  have h : Nat.count (fun k => Nat.Prime (857 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_863 : Nat.count Nat.Prime 863 = 149 := by
  rw [show 863 = 859 + 4 by norm_num, Nat.count_add, count_859]
  have h : Nat.count (fun k => Nat.Prime (859 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_877 : Nat.count Nat.Prime 877 = 150 := by
  rw [show 877 = 863 + 14 by norm_num, Nat.count_add, count_863]
  have h : Nat.count (fun k => Nat.Prime (863 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_881 : Nat.count Nat.Prime 881 = 151 := by
  rw [show 881 = 877 + 4 by norm_num, Nat.count_add, count_877]
  have h : Nat.count (fun k => Nat.Prime (877 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_883 : Nat.count Nat.Prime 883 = 152 := by
  rw [show 883 = 881 + 2 by norm_num, Nat.count_add, count_881]
  have h : Nat.count (fun k => Nat.Prime (881 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_887 : Nat.count Nat.Prime 887 = 153 := by
  rw [show 887 = 883 + 4 by norm_num, Nat.count_add, count_883]
  have h : Nat.count (fun k => Nat.Prime (883 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_907 : Nat.count Nat.Prime 907 = 154 := by
  rw [show 907 = 887 + 20 by norm_num, Nat.count_add, count_887]
  have h : Nat.count (fun k => Nat.Prime (887 + k)) 20 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_911 : Nat.count Nat.Prime 911 = 155 := by
  rw [show 911 = 907 + 4 by norm_num, Nat.count_add, count_907]
  have h : Nat.count (fun k => Nat.Prime (907 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_919 : Nat.count Nat.Prime 919 = 156 := by
  rw [show 919 = 911 + 8 by norm_num, Nat.count_add, count_911]
  have h : Nat.count (fun k => Nat.Prime (911 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_929 : Nat.count Nat.Prime 929 = 157 := by
  rw [show 929 = 919 + 10 by norm_num, Nat.count_add, count_919]
  have h : Nat.count (fun k => Nat.Prime (919 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_937 : Nat.count Nat.Prime 937 = 158 := by
  rw [show 937 = 929 + 8 by norm_num, Nat.count_add, count_929]
  have h : Nat.count (fun k => Nat.Prime (929 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_941 : Nat.count Nat.Prime 941 = 159 := by
  rw [show 941 = 937 + 4 by norm_num, Nat.count_add, count_937]
  have h : Nat.count (fun k => Nat.Prime (937 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_947 : Nat.count Nat.Prime 947 = 160 := by
  rw [show 947 = 941 + 6 by norm_num, Nat.count_add, count_941]
  have h : Nat.count (fun k => Nat.Prime (941 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_953 : Nat.count Nat.Prime 953 = 161 := by
  rw [show 953 = 947 + 6 by norm_num, Nat.count_add, count_947]
  have h : Nat.count (fun k => Nat.Prime (947 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_967 : Nat.count Nat.Prime 967 = 162 := by
  rw [show 967 = 953 + 14 by norm_num, Nat.count_add, count_953]
  have h : Nat.count (fun k => Nat.Prime (953 + k)) 14 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_971 : Nat.count Nat.Prime 971 = 163 := by
  rw [show 971 = 967 + 4 by norm_num, Nat.count_add, count_967]
  have h : Nat.count (fun k => Nat.Prime (967 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_977 : Nat.count Nat.Prime 977 = 164 := by
  rw [show 977 = 971 + 6 by norm_num, Nat.count_add, count_971]
  have h : Nat.count (fun k => Nat.Prime (971 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_983 : Nat.count Nat.Prime 983 = 165 := by
  rw [show 983 = 977 + 6 by norm_num, Nat.count_add, count_977]
  have h : Nat.count (fun k => Nat.Prime (977 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_991 : Nat.count Nat.Prime 991 = 166 := by
  rw [show 991 = 983 + 8 by norm_num, Nat.count_add, count_983]
  have h : Nat.count (fun k => Nat.Prime (983 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_997 : Nat.count Nat.Prime 997 = 167 := by
  rw [show 997 = 991 + 6 by norm_num, Nat.count_add, count_991]
  have h : Nat.count (fun k => Nat.Prime (991 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1009 : Nat.count Nat.Prime 1009 = 168 := by
  rw [show 1009 = 997 + 12 by norm_num, Nat.count_add, count_997]
  have h : Nat.count (fun k => Nat.Prime (997 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1013 : Nat.count Nat.Prime 1013 = 169 := by
  rw [show 1013 = 1009 + 4 by norm_num, Nat.count_add, count_1009]
  have h : Nat.count (fun k => Nat.Prime (1009 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1019 : Nat.count Nat.Prime 1019 = 170 := by
  rw [show 1019 = 1013 + 6 by norm_num, Nat.count_add, count_1013]
  have h : Nat.count (fun k => Nat.Prime (1013 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1021 : Nat.count Nat.Prime 1021 = 171 := by
  rw [show 1021 = 1019 + 2 by norm_num, Nat.count_add, count_1019]
  have h : Nat.count (fun k => Nat.Prime (1019 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1031 : Nat.count Nat.Prime 1031 = 172 := by
  rw [show 1031 = 1021 + 10 by norm_num, Nat.count_add, count_1021]
  have h : Nat.count (fun k => Nat.Prime (1021 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1033 : Nat.count Nat.Prime 1033 = 173 := by
  rw [show 1033 = 1031 + 2 by norm_num, Nat.count_add, count_1031]
  have h : Nat.count (fun k => Nat.Prime (1031 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1039 : Nat.count Nat.Prime 1039 = 174 := by
  rw [show 1039 = 1033 + 6 by norm_num, Nat.count_add, count_1033]
  have h : Nat.count (fun k => Nat.Prime (1033 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1049 : Nat.count Nat.Prime 1049 = 175 := by
  rw [show 1049 = 1039 + 10 by norm_num, Nat.count_add, count_1039]
  have h : Nat.count (fun k => Nat.Prime (1039 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1051 : Nat.count Nat.Prime 1051 = 176 := by
  rw [show 1051 = 1049 + 2 by norm_num, Nat.count_add, count_1049]
  have h : Nat.count (fun k => Nat.Prime (1049 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1061 : Nat.count Nat.Prime 1061 = 177 := by
  rw [show 1061 = 1051 + 10 by norm_num, Nat.count_add, count_1051]
  have h : Nat.count (fun k => Nat.Prime (1051 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1063 : Nat.count Nat.Prime 1063 = 178 := by
  rw [show 1063 = 1061 + 2 by norm_num, Nat.count_add, count_1061]
  have h : Nat.count (fun k => Nat.Prime (1061 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1069 : Nat.count Nat.Prime 1069 = 179 := by
  rw [show 1069 = 1063 + 6 by norm_num, Nat.count_add, count_1063]
  have h : Nat.count (fun k => Nat.Prime (1063 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1087 : Nat.count Nat.Prime 1087 = 180 := by
  rw [show 1087 = 1069 + 18 by norm_num, Nat.count_add, count_1069]
  have h : Nat.count (fun k => Nat.Prime (1069 + k)) 18 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1091 : Nat.count Nat.Prime 1091 = 181 := by
  rw [show 1091 = 1087 + 4 by norm_num, Nat.count_add, count_1087]
  have h : Nat.count (fun k => Nat.Prime (1087 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1093 : Nat.count Nat.Prime 1093 = 182 := by
  rw [show 1093 = 1091 + 2 by norm_num, Nat.count_add, count_1091]
  have h : Nat.count (fun k => Nat.Prime (1091 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1097 : Nat.count Nat.Prime 1097 = 183 := by
  rw [show 1097 = 1093 + 4 by norm_num, Nat.count_add, count_1093]
  have h : Nat.count (fun k => Nat.Prime (1093 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1103 : Nat.count Nat.Prime 1103 = 184 := by
  rw [show 1103 = 1097 + 6 by norm_num, Nat.count_add, count_1097]
  have h : Nat.count (fun k => Nat.Prime (1097 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1109 : Nat.count Nat.Prime 1109 = 185 := by
  rw [show 1109 = 1103 + 6 by norm_num, Nat.count_add, count_1103]
  have h : Nat.count (fun k => Nat.Prime (1103 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1117 : Nat.count Nat.Prime 1117 = 186 := by
  rw [show 1117 = 1109 + 8 by norm_num, Nat.count_add, count_1109]
  have h : Nat.count (fun k => Nat.Prime (1109 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1123 : Nat.count Nat.Prime 1123 = 187 := by
  rw [show 1123 = 1117 + 6 by norm_num, Nat.count_add, count_1117]
  have h : Nat.count (fun k => Nat.Prime (1117 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1129 : Nat.count Nat.Prime 1129 = 188 := by
  rw [show 1129 = 1123 + 6 by norm_num, Nat.count_add, count_1123]
  have h : Nat.count (fun k => Nat.Prime (1123 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1151 : Nat.count Nat.Prime 1151 = 189 := by
  rw [show 1151 = 1129 + 22 by norm_num, Nat.count_add, count_1129]
  have h : Nat.count (fun k => Nat.Prime (1129 + k)) 22 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1153 : Nat.count Nat.Prime 1153 = 190 := by
  rw [show 1153 = 1151 + 2 by norm_num, Nat.count_add, count_1151]
  have h : Nat.count (fun k => Nat.Prime (1151 + k)) 2 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1163 : Nat.count Nat.Prime 1163 = 191 := by
  rw [show 1163 = 1153 + 10 by norm_num, Nat.count_add, count_1153]
  have h : Nat.count (fun k => Nat.Prime (1153 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1171 : Nat.count Nat.Prime 1171 = 192 := by
  rw [show 1171 = 1163 + 8 by norm_num, Nat.count_add, count_1163]
  have h : Nat.count (fun k => Nat.Prime (1163 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1181 : Nat.count Nat.Prime 1181 = 193 := by
  rw [show 1181 = 1171 + 10 by norm_num, Nat.count_add, count_1171]
  have h : Nat.count (fun k => Nat.Prime (1171 + k)) 10 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1187 : Nat.count Nat.Prime 1187 = 194 := by
  rw [show 1187 = 1181 + 6 by norm_num, Nat.count_add, count_1181]
  have h : Nat.count (fun k => Nat.Prime (1181 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1193 : Nat.count Nat.Prime 1193 = 195 := by
  rw [show 1193 = 1187 + 6 by norm_num, Nat.count_add, count_1187]
  have h : Nat.count (fun k => Nat.Prime (1187 + k)) 6 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1201 : Nat.count Nat.Prime 1201 = 196 := by
  rw [show 1201 = 1193 + 8 by norm_num, Nat.count_add, count_1193]
  have h : Nat.count (fun k => Nat.Prime (1193 + k)) 8 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1213 : Nat.count Nat.Prime 1213 = 197 := by
  rw [show 1213 = 1201 + 12 by norm_num, Nat.count_add, count_1201]
  have h : Nat.count (fun k => Nat.Prime (1201 + k)) 12 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1217 : Nat.count Nat.Prime 1217 = 198 := by
  rw [show 1217 = 1213 + 4 by norm_num, Nat.count_add, count_1213]
  have h : Nat.count (fun k => Nat.Prime (1213 + k)) 4 = 1 := by decide
  omega

set_option maxRecDepth 20000 in
lemma count_1223 : Nat.count Nat.Prime 1223 = 199 := by
  rw [show 1223 = 1217 + 6 by norm_num, Nat.count_add, count_1217]
  have h : Nat.count (fun k => Nat.Prime (1217 + k)) 6 = 1 := by decide
  omega

lemma prime_5 : prime 5 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := count_11
  unfold prime
  rw [show 5 - 1 = Nat.count Nat.Prime 11 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_6 : prime 6 = 13 := by
  have hc : Nat.count Nat.Prime 13 = 5 := count_13
  unfold prime
  rw [show 6 - 1 = Nat.count Nat.Prime 13 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_7 : prime 7 = 17 := by
  have hc : Nat.count Nat.Prime 17 = 6 := count_17
  unfold prime
  rw [show 7 - 1 = Nat.count Nat.Prime 17 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_8 : prime 8 = 19 := by
  have hc : Nat.count Nat.Prime 19 = 7 := count_19
  unfold prime
  rw [show 8 - 1 = Nat.count Nat.Prime 19 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_9 : prime 9 = 23 := by
  have hc : Nat.count Nat.Prime 23 = 8 := count_23
  unfold prime
  rw [show 9 - 1 = Nat.count Nat.Prime 23 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_10 : prime 10 = 29 := by
  have hc : Nat.count Nat.Prime 29 = 9 := count_29
  unfold prime
  rw [show 10 - 1 = Nat.count Nat.Prime 29 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_11 : prime 11 = 31 := by
  have hc : Nat.count Nat.Prime 31 = 10 := count_31
  unfold prime
  rw [show 11 - 1 = Nat.count Nat.Prime 31 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_12 : prime 12 = 37 := by
  have hc : Nat.count Nat.Prime 37 = 11 := count_37
  unfold prime
  rw [show 12 - 1 = Nat.count Nat.Prime 37 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_13 : prime 13 = 41 := by
  have hc : Nat.count Nat.Prime 41 = 12 := count_41
  unfold prime
  rw [show 13 - 1 = Nat.count Nat.Prime 41 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_14 : prime 14 = 43 := by
  have hc : Nat.count Nat.Prime 43 = 13 := count_43
  unfold prime
  rw [show 14 - 1 = Nat.count Nat.Prime 43 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_15 : prime 15 = 47 := by
  have hc : Nat.count Nat.Prime 47 = 14 := count_47
  unfold prime
  rw [show 15 - 1 = Nat.count Nat.Prime 47 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_16 : prime 16 = 53 := by
  have hc : Nat.count Nat.Prime 53 = 15 := count_53
  unfold prime
  rw [show 16 - 1 = Nat.count Nat.Prime 53 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_17 : prime 17 = 59 := by
  have hc : Nat.count Nat.Prime 59 = 16 := count_59
  unfold prime
  rw [show 17 - 1 = Nat.count Nat.Prime 59 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_18 : prime 18 = 61 := by
  have hc : Nat.count Nat.Prime 61 = 17 := count_61
  unfold prime
  rw [show 18 - 1 = Nat.count Nat.Prime 61 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_19 : prime 19 = 67 := by
  have hc : Nat.count Nat.Prime 67 = 18 := count_67
  unfold prime
  rw [show 19 - 1 = Nat.count Nat.Prime 67 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_20 : prime 20 = 71 := by
  have hc : Nat.count Nat.Prime 71 = 19 := count_71
  unfold prime
  rw [show 20 - 1 = Nat.count Nat.Prime 71 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_21 : prime 21 = 73 := by
  have hc : Nat.count Nat.Prime 73 = 20 := count_73
  unfold prime
  rw [show 21 - 1 = Nat.count Nat.Prime 73 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_22 : prime 22 = 79 := by
  have hc : Nat.count Nat.Prime 79 = 21 := count_79
  unfold prime
  rw [show 22 - 1 = Nat.count Nat.Prime 79 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_23 : prime 23 = 83 := by
  have hc : Nat.count Nat.Prime 83 = 22 := count_83
  unfold prime
  rw [show 23 - 1 = Nat.count Nat.Prime 83 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_24 : prime 24 = 89 := by
  have hc : Nat.count Nat.Prime 89 = 23 := count_89
  unfold prime
  rw [show 24 - 1 = Nat.count Nat.Prime 89 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_25 : prime 25 = 97 := by
  have hc : Nat.count Nat.Prime 97 = 24 := count_97
  unfold prime
  rw [show 25 - 1 = Nat.count Nat.Prime 97 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_26 : prime 26 = 101 := by
  have hc : Nat.count Nat.Prime 101 = 25 := count_101
  unfold prime
  rw [show 26 - 1 = Nat.count Nat.Prime 101 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_27 : prime 27 = 103 := by
  have hc : Nat.count Nat.Prime 103 = 26 := count_103
  unfold prime
  rw [show 27 - 1 = Nat.count Nat.Prime 103 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_28 : prime 28 = 107 := by
  have hc : Nat.count Nat.Prime 107 = 27 := count_107
  unfold prime
  rw [show 28 - 1 = Nat.count Nat.Prime 107 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_29 : prime 29 = 109 := by
  have hc : Nat.count Nat.Prime 109 = 28 := count_109
  unfold prime
  rw [show 29 - 1 = Nat.count Nat.Prime 109 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_30 : prime 30 = 113 := by
  have hc : Nat.count Nat.Prime 113 = 29 := count_113
  unfold prime
  rw [show 30 - 1 = Nat.count Nat.Prime 113 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_31 : prime 31 = 127 := by
  have hc : Nat.count Nat.Prime 127 = 30 := count_127
  unfold prime
  rw [show 31 - 1 = Nat.count Nat.Prime 127 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_32 : prime 32 = 131 := by
  have hc : Nat.count Nat.Prime 131 = 31 := count_131
  unfold prime
  rw [show 32 - 1 = Nat.count Nat.Prime 131 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_33 : prime 33 = 137 := by
  have hc : Nat.count Nat.Prime 137 = 32 := count_137
  unfold prime
  rw [show 33 - 1 = Nat.count Nat.Prime 137 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_34 : prime 34 = 139 := by
  have hc : Nat.count Nat.Prime 139 = 33 := count_139
  unfold prime
  rw [show 34 - 1 = Nat.count Nat.Prime 139 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_35 : prime 35 = 149 := by
  have hc : Nat.count Nat.Prime 149 = 34 := count_149
  unfold prime
  rw [show 35 - 1 = Nat.count Nat.Prime 149 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_36 : prime 36 = 151 := by
  have hc : Nat.count Nat.Prime 151 = 35 := count_151
  unfold prime
  rw [show 36 - 1 = Nat.count Nat.Prime 151 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_37 : prime 37 = 157 := by
  have hc : Nat.count Nat.Prime 157 = 36 := count_157
  unfold prime
  rw [show 37 - 1 = Nat.count Nat.Prime 157 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_38 : prime 38 = 163 := by
  have hc : Nat.count Nat.Prime 163 = 37 := count_163
  unfold prime
  rw [show 38 - 1 = Nat.count Nat.Prime 163 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_39 : prime 39 = 167 := by
  have hc : Nat.count Nat.Prime 167 = 38 := count_167
  unfold prime
  rw [show 39 - 1 = Nat.count Nat.Prime 167 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_40 : prime 40 = 173 := by
  have hc : Nat.count Nat.Prime 173 = 39 := count_173
  unfold prime
  rw [show 40 - 1 = Nat.count Nat.Prime 173 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_41 : prime 41 = 179 := by
  have hc : Nat.count Nat.Prime 179 = 40 := count_179
  unfold prime
  rw [show 41 - 1 = Nat.count Nat.Prime 179 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_42 : prime 42 = 181 := by
  have hc : Nat.count Nat.Prime 181 = 41 := count_181
  unfold prime
  rw [show 42 - 1 = Nat.count Nat.Prime 181 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_43 : prime 43 = 191 := by
  have hc : Nat.count Nat.Prime 191 = 42 := count_191
  unfold prime
  rw [show 43 - 1 = Nat.count Nat.Prime 191 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_44 : prime 44 = 193 := by
  have hc : Nat.count Nat.Prime 193 = 43 := count_193
  unfold prime
  rw [show 44 - 1 = Nat.count Nat.Prime 193 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_45 : prime 45 = 197 := by
  have hc : Nat.count Nat.Prime 197 = 44 := count_197
  unfold prime
  rw [show 45 - 1 = Nat.count Nat.Prime 197 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_46 : prime 46 = 199 := by
  have hc : Nat.count Nat.Prime 199 = 45 := count_199
  unfold prime
  rw [show 46 - 1 = Nat.count Nat.Prime 199 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_47 : prime 47 = 211 := by
  have hc : Nat.count Nat.Prime 211 = 46 := count_211
  unfold prime
  rw [show 47 - 1 = Nat.count Nat.Prime 211 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_48 : prime 48 = 223 := by
  have hc : Nat.count Nat.Prime 223 = 47 := count_223
  unfold prime
  rw [show 48 - 1 = Nat.count Nat.Prime 223 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_49 : prime 49 = 227 := by
  have hc : Nat.count Nat.Prime 227 = 48 := count_227
  unfold prime
  rw [show 49 - 1 = Nat.count Nat.Prime 227 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_50 : prime 50 = 229 := by
  have hc : Nat.count Nat.Prime 229 = 49 := count_229
  unfold prime
  rw [show 50 - 1 = Nat.count Nat.Prime 229 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_51 : prime 51 = 233 := by
  have hc : Nat.count Nat.Prime 233 = 50 := count_233
  unfold prime
  rw [show 51 - 1 = Nat.count Nat.Prime 233 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_52 : prime 52 = 239 := by
  have hc : Nat.count Nat.Prime 239 = 51 := count_239
  unfold prime
  rw [show 52 - 1 = Nat.count Nat.Prime 239 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_53 : prime 53 = 241 := by
  have hc : Nat.count Nat.Prime 241 = 52 := count_241
  unfold prime
  rw [show 53 - 1 = Nat.count Nat.Prime 241 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_54 : prime 54 = 251 := by
  have hc : Nat.count Nat.Prime 251 = 53 := count_251
  unfold prime
  rw [show 54 - 1 = Nat.count Nat.Prime 251 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_55 : prime 55 = 257 := by
  have hc : Nat.count Nat.Prime 257 = 54 := count_257
  unfold prime
  rw [show 55 - 1 = Nat.count Nat.Prime 257 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_56 : prime 56 = 263 := by
  have hc : Nat.count Nat.Prime 263 = 55 := count_263
  unfold prime
  rw [show 56 - 1 = Nat.count Nat.Prime 263 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_57 : prime 57 = 269 := by
  have hc : Nat.count Nat.Prime 269 = 56 := count_269
  unfold prime
  rw [show 57 - 1 = Nat.count Nat.Prime 269 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_58 : prime 58 = 271 := by
  have hc : Nat.count Nat.Prime 271 = 57 := count_271
  unfold prime
  rw [show 58 - 1 = Nat.count Nat.Prime 271 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_59 : prime 59 = 277 := by
  have hc : Nat.count Nat.Prime 277 = 58 := count_277
  unfold prime
  rw [show 59 - 1 = Nat.count Nat.Prime 277 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_60 : prime 60 = 281 := by
  have hc : Nat.count Nat.Prime 281 = 59 := count_281
  unfold prime
  rw [show 60 - 1 = Nat.count Nat.Prime 281 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_61 : prime 61 = 283 := by
  have hc : Nat.count Nat.Prime 283 = 60 := count_283
  unfold prime
  rw [show 61 - 1 = Nat.count Nat.Prime 283 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_62 : prime 62 = 293 := by
  have hc : Nat.count Nat.Prime 293 = 61 := count_293
  unfold prime
  rw [show 62 - 1 = Nat.count Nat.Prime 293 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_63 : prime 63 = 307 := by
  have hc : Nat.count Nat.Prime 307 = 62 := count_307
  unfold prime
  rw [show 63 - 1 = Nat.count Nat.Prime 307 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_64 : prime 64 = 311 := by
  have hc : Nat.count Nat.Prime 311 = 63 := count_311
  unfold prime
  rw [show 64 - 1 = Nat.count Nat.Prime 311 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_65 : prime 65 = 313 := by
  have hc : Nat.count Nat.Prime 313 = 64 := count_313
  unfold prime
  rw [show 65 - 1 = Nat.count Nat.Prime 313 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_66 : prime 66 = 317 := by
  have hc : Nat.count Nat.Prime 317 = 65 := count_317
  unfold prime
  rw [show 66 - 1 = Nat.count Nat.Prime 317 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_67 : prime 67 = 331 := by
  have hc : Nat.count Nat.Prime 331 = 66 := count_331
  unfold prime
  rw [show 67 - 1 = Nat.count Nat.Prime 331 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_68 : prime 68 = 337 := by
  have hc : Nat.count Nat.Prime 337 = 67 := count_337
  unfold prime
  rw [show 68 - 1 = Nat.count Nat.Prime 337 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_69 : prime 69 = 347 := by
  have hc : Nat.count Nat.Prime 347 = 68 := count_347
  unfold prime
  rw [show 69 - 1 = Nat.count Nat.Prime 347 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_70 : prime 70 = 349 := by
  have hc : Nat.count Nat.Prime 349 = 69 := count_349
  unfold prime
  rw [show 70 - 1 = Nat.count Nat.Prime 349 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_71 : prime 71 = 353 := by
  have hc : Nat.count Nat.Prime 353 = 70 := count_353
  unfold prime
  rw [show 71 - 1 = Nat.count Nat.Prime 353 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_72 : prime 72 = 359 := by
  have hc : Nat.count Nat.Prime 359 = 71 := count_359
  unfold prime
  rw [show 72 - 1 = Nat.count Nat.Prime 359 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_73 : prime 73 = 367 := by
  have hc : Nat.count Nat.Prime 367 = 72 := count_367
  unfold prime
  rw [show 73 - 1 = Nat.count Nat.Prime 367 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_74 : prime 74 = 373 := by
  have hc : Nat.count Nat.Prime 373 = 73 := count_373
  unfold prime
  rw [show 74 - 1 = Nat.count Nat.Prime 373 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_75 : prime 75 = 379 := by
  have hc : Nat.count Nat.Prime 379 = 74 := count_379
  unfold prime
  rw [show 75 - 1 = Nat.count Nat.Prime 379 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_76 : prime 76 = 383 := by
  have hc : Nat.count Nat.Prime 383 = 75 := count_383
  unfold prime
  rw [show 76 - 1 = Nat.count Nat.Prime 383 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_77 : prime 77 = 389 := by
  have hc : Nat.count Nat.Prime 389 = 76 := count_389
  unfold prime
  rw [show 77 - 1 = Nat.count Nat.Prime 389 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_78 : prime 78 = 397 := by
  have hc : Nat.count Nat.Prime 397 = 77 := count_397
  unfold prime
  rw [show 78 - 1 = Nat.count Nat.Prime 397 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_79 : prime 79 = 401 := by
  have hc : Nat.count Nat.Prime 401 = 78 := count_401
  unfold prime
  rw [show 79 - 1 = Nat.count Nat.Prime 401 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_80 : prime 80 = 409 := by
  have hc : Nat.count Nat.Prime 409 = 79 := count_409
  unfold prime
  rw [show 80 - 1 = Nat.count Nat.Prime 409 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_81 : prime 81 = 419 := by
  have hc : Nat.count Nat.Prime 419 = 80 := count_419
  unfold prime
  rw [show 81 - 1 = Nat.count Nat.Prime 419 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_82 : prime 82 = 421 := by
  have hc : Nat.count Nat.Prime 421 = 81 := count_421
  unfold prime
  rw [show 82 - 1 = Nat.count Nat.Prime 421 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_83 : prime 83 = 431 := by
  have hc : Nat.count Nat.Prime 431 = 82 := count_431
  unfold prime
  rw [show 83 - 1 = Nat.count Nat.Prime 431 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_84 : prime 84 = 433 := by
  have hc : Nat.count Nat.Prime 433 = 83 := count_433
  unfold prime
  rw [show 84 - 1 = Nat.count Nat.Prime 433 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_85 : prime 85 = 439 := by
  have hc : Nat.count Nat.Prime 439 = 84 := count_439
  unfold prime
  rw [show 85 - 1 = Nat.count Nat.Prime 439 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_86 : prime 86 = 443 := by
  have hc : Nat.count Nat.Prime 443 = 85 := count_443
  unfold prime
  rw [show 86 - 1 = Nat.count Nat.Prime 443 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_87 : prime 87 = 449 := by
  have hc : Nat.count Nat.Prime 449 = 86 := count_449
  unfold prime
  rw [show 87 - 1 = Nat.count Nat.Prime 449 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_88 : prime 88 = 457 := by
  have hc : Nat.count Nat.Prime 457 = 87 := count_457
  unfold prime
  rw [show 88 - 1 = Nat.count Nat.Prime 457 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_89 : prime 89 = 461 := by
  have hc : Nat.count Nat.Prime 461 = 88 := count_461
  unfold prime
  rw [show 89 - 1 = Nat.count Nat.Prime 461 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_90 : prime 90 = 463 := by
  have hc : Nat.count Nat.Prime 463 = 89 := count_463
  unfold prime
  rw [show 90 - 1 = Nat.count Nat.Prime 463 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_91 : prime 91 = 467 := by
  have hc : Nat.count Nat.Prime 467 = 90 := count_467
  unfold prime
  rw [show 91 - 1 = Nat.count Nat.Prime 467 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_92 : prime 92 = 479 := by
  have hc : Nat.count Nat.Prime 479 = 91 := count_479
  unfold prime
  rw [show 92 - 1 = Nat.count Nat.Prime 479 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_93 : prime 93 = 487 := by
  have hc : Nat.count Nat.Prime 487 = 92 := count_487
  unfold prime
  rw [show 93 - 1 = Nat.count Nat.Prime 487 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_94 : prime 94 = 491 := by
  have hc : Nat.count Nat.Prime 491 = 93 := count_491
  unfold prime
  rw [show 94 - 1 = Nat.count Nat.Prime 491 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_95 : prime 95 = 499 := by
  have hc : Nat.count Nat.Prime 499 = 94 := count_499
  unfold prime
  rw [show 95 - 1 = Nat.count Nat.Prime 499 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_96 : prime 96 = 503 := by
  have hc : Nat.count Nat.Prime 503 = 95 := count_503
  unfold prime
  rw [show 96 - 1 = Nat.count Nat.Prime 503 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_97 : prime 97 = 509 := by
  have hc : Nat.count Nat.Prime 509 = 96 := count_509
  unfold prime
  rw [show 97 - 1 = Nat.count Nat.Prime 509 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_98 : prime 98 = 521 := by
  have hc : Nat.count Nat.Prime 521 = 97 := count_521
  unfold prime
  rw [show 98 - 1 = Nat.count Nat.Prime 521 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_99 : prime 99 = 523 := by
  have hc : Nat.count Nat.Prime 523 = 98 := count_523
  unfold prime
  rw [show 99 - 1 = Nat.count Nat.Prime 523 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_100 : prime 100 = 541 := by
  have hc : Nat.count Nat.Prime 541 = 99 := count_541
  unfold prime
  rw [show 100 - 1 = Nat.count Nat.Prime 541 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_101 : prime 101 = 547 := by
  have hc : Nat.count Nat.Prime 547 = 100 := count_547
  unfold prime
  rw [show 101 - 1 = Nat.count Nat.Prime 547 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_102 : prime 102 = 557 := by
  have hc : Nat.count Nat.Prime 557 = 101 := count_557
  unfold prime
  rw [show 102 - 1 = Nat.count Nat.Prime 557 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_103 : prime 103 = 563 := by
  have hc : Nat.count Nat.Prime 563 = 102 := count_563
  unfold prime
  rw [show 103 - 1 = Nat.count Nat.Prime 563 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_104 : prime 104 = 569 := by
  have hc : Nat.count Nat.Prime 569 = 103 := count_569
  unfold prime
  rw [show 104 - 1 = Nat.count Nat.Prime 569 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_105 : prime 105 = 571 := by
  have hc : Nat.count Nat.Prime 571 = 104 := count_571
  unfold prime
  rw [show 105 - 1 = Nat.count Nat.Prime 571 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_106 : prime 106 = 577 := by
  have hc : Nat.count Nat.Prime 577 = 105 := count_577
  unfold prime
  rw [show 106 - 1 = Nat.count Nat.Prime 577 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_107 : prime 107 = 587 := by
  have hc : Nat.count Nat.Prime 587 = 106 := count_587
  unfold prime
  rw [show 107 - 1 = Nat.count Nat.Prime 587 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_108 : prime 108 = 593 := by
  have hc : Nat.count Nat.Prime 593 = 107 := count_593
  unfold prime
  rw [show 108 - 1 = Nat.count Nat.Prime 593 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_109 : prime 109 = 599 := by
  have hc : Nat.count Nat.Prime 599 = 108 := count_599
  unfold prime
  rw [show 109 - 1 = Nat.count Nat.Prime 599 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_110 : prime 110 = 601 := by
  have hc : Nat.count Nat.Prime 601 = 109 := count_601
  unfold prime
  rw [show 110 - 1 = Nat.count Nat.Prime 601 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_111 : prime 111 = 607 := by
  have hc : Nat.count Nat.Prime 607 = 110 := count_607
  unfold prime
  rw [show 111 - 1 = Nat.count Nat.Prime 607 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_112 : prime 112 = 613 := by
  have hc : Nat.count Nat.Prime 613 = 111 := count_613
  unfold prime
  rw [show 112 - 1 = Nat.count Nat.Prime 613 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_113 : prime 113 = 617 := by
  have hc : Nat.count Nat.Prime 617 = 112 := count_617
  unfold prime
  rw [show 113 - 1 = Nat.count Nat.Prime 617 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_114 : prime 114 = 619 := by
  have hc : Nat.count Nat.Prime 619 = 113 := count_619
  unfold prime
  rw [show 114 - 1 = Nat.count Nat.Prime 619 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_115 : prime 115 = 631 := by
  have hc : Nat.count Nat.Prime 631 = 114 := count_631
  unfold prime
  rw [show 115 - 1 = Nat.count Nat.Prime 631 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_116 : prime 116 = 641 := by
  have hc : Nat.count Nat.Prime 641 = 115 := count_641
  unfold prime
  rw [show 116 - 1 = Nat.count Nat.Prime 641 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_117 : prime 117 = 643 := by
  have hc : Nat.count Nat.Prime 643 = 116 := count_643
  unfold prime
  rw [show 117 - 1 = Nat.count Nat.Prime 643 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_118 : prime 118 = 647 := by
  have hc : Nat.count Nat.Prime 647 = 117 := count_647
  unfold prime
  rw [show 118 - 1 = Nat.count Nat.Prime 647 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_119 : prime 119 = 653 := by
  have hc : Nat.count Nat.Prime 653 = 118 := count_653
  unfold prime
  rw [show 119 - 1 = Nat.count Nat.Prime 653 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_120 : prime 120 = 659 := by
  have hc : Nat.count Nat.Prime 659 = 119 := count_659
  unfold prime
  rw [show 120 - 1 = Nat.count Nat.Prime 659 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_121 : prime 121 = 661 := by
  have hc : Nat.count Nat.Prime 661 = 120 := count_661
  unfold prime
  rw [show 121 - 1 = Nat.count Nat.Prime 661 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_122 : prime 122 = 673 := by
  have hc : Nat.count Nat.Prime 673 = 121 := count_673
  unfold prime
  rw [show 122 - 1 = Nat.count Nat.Prime 673 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_123 : prime 123 = 677 := by
  have hc : Nat.count Nat.Prime 677 = 122 := count_677
  unfold prime
  rw [show 123 - 1 = Nat.count Nat.Prime 677 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_124 : prime 124 = 683 := by
  have hc : Nat.count Nat.Prime 683 = 123 := count_683
  unfold prime
  rw [show 124 - 1 = Nat.count Nat.Prime 683 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_125 : prime 125 = 691 := by
  have hc : Nat.count Nat.Prime 691 = 124 := count_691
  unfold prime
  rw [show 125 - 1 = Nat.count Nat.Prime 691 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_126 : prime 126 = 701 := by
  have hc : Nat.count Nat.Prime 701 = 125 := count_701
  unfold prime
  rw [show 126 - 1 = Nat.count Nat.Prime 701 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_127 : prime 127 = 709 := by
  have hc : Nat.count Nat.Prime 709 = 126 := count_709
  unfold prime
  rw [show 127 - 1 = Nat.count Nat.Prime 709 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_128 : prime 128 = 719 := by
  have hc : Nat.count Nat.Prime 719 = 127 := count_719
  unfold prime
  rw [show 128 - 1 = Nat.count Nat.Prime 719 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_129 : prime 129 = 727 := by
  have hc : Nat.count Nat.Prime 727 = 128 := count_727
  unfold prime
  rw [show 129 - 1 = Nat.count Nat.Prime 727 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_130 : prime 130 = 733 := by
  have hc : Nat.count Nat.Prime 733 = 129 := count_733
  unfold prime
  rw [show 130 - 1 = Nat.count Nat.Prime 733 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_131 : prime 131 = 739 := by
  have hc : Nat.count Nat.Prime 739 = 130 := count_739
  unfold prime
  rw [show 131 - 1 = Nat.count Nat.Prime 739 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_132 : prime 132 = 743 := by
  have hc : Nat.count Nat.Prime 743 = 131 := count_743
  unfold prime
  rw [show 132 - 1 = Nat.count Nat.Prime 743 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_133 : prime 133 = 751 := by
  have hc : Nat.count Nat.Prime 751 = 132 := count_751
  unfold prime
  rw [show 133 - 1 = Nat.count Nat.Prime 751 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_134 : prime 134 = 757 := by
  have hc : Nat.count Nat.Prime 757 = 133 := count_757
  unfold prime
  rw [show 134 - 1 = Nat.count Nat.Prime 757 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_135 : prime 135 = 761 := by
  have hc : Nat.count Nat.Prime 761 = 134 := count_761
  unfold prime
  rw [show 135 - 1 = Nat.count Nat.Prime 761 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_136 : prime 136 = 769 := by
  have hc : Nat.count Nat.Prime 769 = 135 := count_769
  unfold prime
  rw [show 136 - 1 = Nat.count Nat.Prime 769 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_137 : prime 137 = 773 := by
  have hc : Nat.count Nat.Prime 773 = 136 := count_773
  unfold prime
  rw [show 137 - 1 = Nat.count Nat.Prime 773 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_138 : prime 138 = 787 := by
  have hc : Nat.count Nat.Prime 787 = 137 := count_787
  unfold prime
  rw [show 138 - 1 = Nat.count Nat.Prime 787 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_139 : prime 139 = 797 := by
  have hc : Nat.count Nat.Prime 797 = 138 := count_797
  unfold prime
  rw [show 139 - 1 = Nat.count Nat.Prime 797 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_140 : prime 140 = 809 := by
  have hc : Nat.count Nat.Prime 809 = 139 := count_809
  unfold prime
  rw [show 140 - 1 = Nat.count Nat.Prime 809 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_141 : prime 141 = 811 := by
  have hc : Nat.count Nat.Prime 811 = 140 := count_811
  unfold prime
  rw [show 141 - 1 = Nat.count Nat.Prime 811 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_142 : prime 142 = 821 := by
  have hc : Nat.count Nat.Prime 821 = 141 := count_821
  unfold prime
  rw [show 142 - 1 = Nat.count Nat.Prime 821 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_143 : prime 143 = 823 := by
  have hc : Nat.count Nat.Prime 823 = 142 := count_823
  unfold prime
  rw [show 143 - 1 = Nat.count Nat.Prime 823 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_144 : prime 144 = 827 := by
  have hc : Nat.count Nat.Prime 827 = 143 := count_827
  unfold prime
  rw [show 144 - 1 = Nat.count Nat.Prime 827 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_145 : prime 145 = 829 := by
  have hc : Nat.count Nat.Prime 829 = 144 := count_829
  unfold prime
  rw [show 145 - 1 = Nat.count Nat.Prime 829 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_146 : prime 146 = 839 := by
  have hc : Nat.count Nat.Prime 839 = 145 := count_839
  unfold prime
  rw [show 146 - 1 = Nat.count Nat.Prime 839 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_147 : prime 147 = 853 := by
  have hc : Nat.count Nat.Prime 853 = 146 := count_853
  unfold prime
  rw [show 147 - 1 = Nat.count Nat.Prime 853 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_148 : prime 148 = 857 := by
  have hc : Nat.count Nat.Prime 857 = 147 := count_857
  unfold prime
  rw [show 148 - 1 = Nat.count Nat.Prime 857 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_149 : prime 149 = 859 := by
  have hc : Nat.count Nat.Prime 859 = 148 := count_859
  unfold prime
  rw [show 149 - 1 = Nat.count Nat.Prime 859 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_150 : prime 150 = 863 := by
  have hc : Nat.count Nat.Prime 863 = 149 := count_863
  unfold prime
  rw [show 150 - 1 = Nat.count Nat.Prime 863 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_151 : prime 151 = 877 := by
  have hc : Nat.count Nat.Prime 877 = 150 := count_877
  unfold prime
  rw [show 151 - 1 = Nat.count Nat.Prime 877 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_152 : prime 152 = 881 := by
  have hc : Nat.count Nat.Prime 881 = 151 := count_881
  unfold prime
  rw [show 152 - 1 = Nat.count Nat.Prime 881 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_153 : prime 153 = 883 := by
  have hc : Nat.count Nat.Prime 883 = 152 := count_883
  unfold prime
  rw [show 153 - 1 = Nat.count Nat.Prime 883 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_154 : prime 154 = 887 := by
  have hc : Nat.count Nat.Prime 887 = 153 := count_887
  unfold prime
  rw [show 154 - 1 = Nat.count Nat.Prime 887 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_155 : prime 155 = 907 := by
  have hc : Nat.count Nat.Prime 907 = 154 := count_907
  unfold prime
  rw [show 155 - 1 = Nat.count Nat.Prime 907 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_156 : prime 156 = 911 := by
  have hc : Nat.count Nat.Prime 911 = 155 := count_911
  unfold prime
  rw [show 156 - 1 = Nat.count Nat.Prime 911 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_157 : prime 157 = 919 := by
  have hc : Nat.count Nat.Prime 919 = 156 := count_919
  unfold prime
  rw [show 157 - 1 = Nat.count Nat.Prime 919 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_158 : prime 158 = 929 := by
  have hc : Nat.count Nat.Prime 929 = 157 := count_929
  unfold prime
  rw [show 158 - 1 = Nat.count Nat.Prime 929 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_159 : prime 159 = 937 := by
  have hc : Nat.count Nat.Prime 937 = 158 := count_937
  unfold prime
  rw [show 159 - 1 = Nat.count Nat.Prime 937 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_160 : prime 160 = 941 := by
  have hc : Nat.count Nat.Prime 941 = 159 := count_941
  unfold prime
  rw [show 160 - 1 = Nat.count Nat.Prime 941 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_161 : prime 161 = 947 := by
  have hc : Nat.count Nat.Prime 947 = 160 := count_947
  unfold prime
  rw [show 161 - 1 = Nat.count Nat.Prime 947 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_162 : prime 162 = 953 := by
  have hc : Nat.count Nat.Prime 953 = 161 := count_953
  unfold prime
  rw [show 162 - 1 = Nat.count Nat.Prime 953 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_163 : prime 163 = 967 := by
  have hc : Nat.count Nat.Prime 967 = 162 := count_967
  unfold prime
  rw [show 163 - 1 = Nat.count Nat.Prime 967 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_164 : prime 164 = 971 := by
  have hc : Nat.count Nat.Prime 971 = 163 := count_971
  unfold prime
  rw [show 164 - 1 = Nat.count Nat.Prime 971 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_165 : prime 165 = 977 := by
  have hc : Nat.count Nat.Prime 977 = 164 := count_977
  unfold prime
  rw [show 165 - 1 = Nat.count Nat.Prime 977 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_166 : prime 166 = 983 := by
  have hc : Nat.count Nat.Prime 983 = 165 := count_983
  unfold prime
  rw [show 166 - 1 = Nat.count Nat.Prime 983 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_167 : prime 167 = 991 := by
  have hc : Nat.count Nat.Prime 991 = 166 := count_991
  unfold prime
  rw [show 167 - 1 = Nat.count Nat.Prime 991 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_168 : prime 168 = 997 := by
  have hc : Nat.count Nat.Prime 997 = 167 := count_997
  unfold prime
  rw [show 168 - 1 = Nat.count Nat.Prime 997 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_169 : prime 169 = 1009 := by
  have hc : Nat.count Nat.Prime 1009 = 168 := count_1009
  unfold prime
  rw [show 169 - 1 = Nat.count Nat.Prime 1009 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_170 : prime 170 = 1013 := by
  have hc : Nat.count Nat.Prime 1013 = 169 := count_1013
  unfold prime
  rw [show 170 - 1 = Nat.count Nat.Prime 1013 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_171 : prime 171 = 1019 := by
  have hc : Nat.count Nat.Prime 1019 = 170 := count_1019
  unfold prime
  rw [show 171 - 1 = Nat.count Nat.Prime 1019 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_172 : prime 172 = 1021 := by
  have hc : Nat.count Nat.Prime 1021 = 171 := count_1021
  unfold prime
  rw [show 172 - 1 = Nat.count Nat.Prime 1021 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_173 : prime 173 = 1031 := by
  have hc : Nat.count Nat.Prime 1031 = 172 := count_1031
  unfold prime
  rw [show 173 - 1 = Nat.count Nat.Prime 1031 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_174 : prime 174 = 1033 := by
  have hc : Nat.count Nat.Prime 1033 = 173 := count_1033
  unfold prime
  rw [show 174 - 1 = Nat.count Nat.Prime 1033 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_175 : prime 175 = 1039 := by
  have hc : Nat.count Nat.Prime 1039 = 174 := count_1039
  unfold prime
  rw [show 175 - 1 = Nat.count Nat.Prime 1039 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_176 : prime 176 = 1049 := by
  have hc : Nat.count Nat.Prime 1049 = 175 := count_1049
  unfold prime
  rw [show 176 - 1 = Nat.count Nat.Prime 1049 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_177 : prime 177 = 1051 := by
  have hc : Nat.count Nat.Prime 1051 = 176 := count_1051
  unfold prime
  rw [show 177 - 1 = Nat.count Nat.Prime 1051 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_178 : prime 178 = 1061 := by
  have hc : Nat.count Nat.Prime 1061 = 177 := count_1061
  unfold prime
  rw [show 178 - 1 = Nat.count Nat.Prime 1061 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_179 : prime 179 = 1063 := by
  have hc : Nat.count Nat.Prime 1063 = 178 := count_1063
  unfold prime
  rw [show 179 - 1 = Nat.count Nat.Prime 1063 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_180 : prime 180 = 1069 := by
  have hc : Nat.count Nat.Prime 1069 = 179 := count_1069
  unfold prime
  rw [show 180 - 1 = Nat.count Nat.Prime 1069 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_181 : prime 181 = 1087 := by
  have hc : Nat.count Nat.Prime 1087 = 180 := count_1087
  unfold prime
  rw [show 181 - 1 = Nat.count Nat.Prime 1087 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_182 : prime 182 = 1091 := by
  have hc : Nat.count Nat.Prime 1091 = 181 := count_1091
  unfold prime
  rw [show 182 - 1 = Nat.count Nat.Prime 1091 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_183 : prime 183 = 1093 := by
  have hc : Nat.count Nat.Prime 1093 = 182 := count_1093
  unfold prime
  rw [show 183 - 1 = Nat.count Nat.Prime 1093 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_184 : prime 184 = 1097 := by
  have hc : Nat.count Nat.Prime 1097 = 183 := count_1097
  unfold prime
  rw [show 184 - 1 = Nat.count Nat.Prime 1097 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_185 : prime 185 = 1103 := by
  have hc : Nat.count Nat.Prime 1103 = 184 := count_1103
  unfold prime
  rw [show 185 - 1 = Nat.count Nat.Prime 1103 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_186 : prime 186 = 1109 := by
  have hc : Nat.count Nat.Prime 1109 = 185 := count_1109
  unfold prime
  rw [show 186 - 1 = Nat.count Nat.Prime 1109 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_187 : prime 187 = 1117 := by
  have hc : Nat.count Nat.Prime 1117 = 186 := count_1117
  unfold prime
  rw [show 187 - 1 = Nat.count Nat.Prime 1117 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_188 : prime 188 = 1123 := by
  have hc : Nat.count Nat.Prime 1123 = 187 := count_1123
  unfold prime
  rw [show 188 - 1 = Nat.count Nat.Prime 1123 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_189 : prime 189 = 1129 := by
  have hc : Nat.count Nat.Prime 1129 = 188 := count_1129
  unfold prime
  rw [show 189 - 1 = Nat.count Nat.Prime 1129 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_190 : prime 190 = 1151 := by
  have hc : Nat.count Nat.Prime 1151 = 189 := count_1151
  unfold prime
  rw [show 190 - 1 = Nat.count Nat.Prime 1151 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_191 : prime 191 = 1153 := by
  have hc : Nat.count Nat.Prime 1153 = 190 := count_1153
  unfold prime
  rw [show 191 - 1 = Nat.count Nat.Prime 1153 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_192 : prime 192 = 1163 := by
  have hc : Nat.count Nat.Prime 1163 = 191 := count_1163
  unfold prime
  rw [show 192 - 1 = Nat.count Nat.Prime 1163 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_193 : prime 193 = 1171 := by
  have hc : Nat.count Nat.Prime 1171 = 192 := count_1171
  unfold prime
  rw [show 193 - 1 = Nat.count Nat.Prime 1171 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_194 : prime 194 = 1181 := by
  have hc : Nat.count Nat.Prime 1181 = 193 := count_1181
  unfold prime
  rw [show 194 - 1 = Nat.count Nat.Prime 1181 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_195 : prime 195 = 1187 := by
  have hc : Nat.count Nat.Prime 1187 = 194 := count_1187
  unfold prime
  rw [show 195 - 1 = Nat.count Nat.Prime 1187 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_196 : prime 196 = 1193 := by
  have hc : Nat.count Nat.Prime 1193 = 195 := count_1193
  unfold prime
  rw [show 196 - 1 = Nat.count Nat.Prime 1193 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_197 : prime 197 = 1201 := by
  have hc : Nat.count Nat.Prime 1201 = 196 := count_1201
  unfold prime
  rw [show 197 - 1 = Nat.count Nat.Prime 1201 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_198 : prime 198 = 1213 := by
  have hc : Nat.count Nat.Prime 1213 = 197 := count_1213
  unfold prime
  rw [show 198 - 1 = Nat.count Nat.Prime 1213 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_199 : prime 199 = 1217 := by
  have hc : Nat.count Nat.Prime 1217 = 198 := count_1217
  unfold prime
  rw [show 199 - 1 = Nat.count Nat.Prime 1217 by omega]
  exact Nat.nth_count (by norm_num)

lemma prime_200 : prime 200 = 1223 := by
  have hc : Nat.count Nat.Prime 1223 = 199 := count_1223
  unfold prime
  rw [show 200 - 1 = Nat.count Nat.Prime 1223 by omega]
  exact Nat.nth_count (by norm_num)

theorem finite : ∀ n : ℕ, 5 ≤ n → n ≤ 200 →
    ∃ k : ℕ, 0 < k ∧ 6 * k < prime n ∧ (prime n - 6 * k).Prime ∧ (prime n + 6 * k).Prime := by
  intro n h5 hN
  interval_cases n
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_5] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_6] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_7] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_8] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_9] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_10] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_11] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_12] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_13] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_14] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_15] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_16] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_17] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_18] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_19] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_20] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_21] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_22] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_23] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_24] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_25] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_26] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_27] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_28] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_29] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_30] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_31] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_32] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_33] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_34] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_35] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_36] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_37] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_38] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_39] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_40] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_41] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_42] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_43] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_44] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_45] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_46] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_47] <;> norm_num
  · refine ⟨10, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_48] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_49] <;> norm_num
  · refine ⟨8, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_50] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_51] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_52] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_53] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_54] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_55] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_56] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_57] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_58] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_59] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_60] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_61] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_62] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_63] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_64] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_65] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_66] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_67] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_68] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_69] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_70] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_71] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_72] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_73] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_74] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_75] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_76] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_77] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_78] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_79] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_80] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_81] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_82] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_83] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_84] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_85] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_86] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_87] <;> norm_num
  · refine ⟨14, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_88] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_89] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_90] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_91] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_92] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_93] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_94] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_95] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_96] <;> norm_num
  · refine ⟨8, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_97] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_98] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_99] <;> norm_num
  · refine ⟨13, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_100] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_101] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_102] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_103] <;> norm_num
  · refine ⟨8, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_104] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_105] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_106] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_107] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_108] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_109] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_110] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_111] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_112] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_113] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_114] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_115] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_116] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_117] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_118] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_119] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_120] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_121] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_122] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_123] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_124] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_125] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_126] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_127] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_128] <;> norm_num
  · refine ⟨14, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_129] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_130] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_131] <;> norm_num
  · refine ⟨11, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_132] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_133] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_134] <;> norm_num
  · refine ⟨10, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_135] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_136] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_137] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_138] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_139] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_140] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_141] <;> norm_num
  · refine ⟨10, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_142] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_143] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_144] <;> norm_num
  · refine ⟨13, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_145] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_146] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_147] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_148] <;> norm_num
  · refine ⟨8, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_149] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_150] <;> norm_num
  · refine ⟨15, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_151] <;> norm_num
  · refine ⟨10, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_152] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_153] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_154] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_155] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_156] <;> norm_num
  · refine ⟨15, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_157] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_158] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_159] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_160] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_161] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_162] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_163] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_164] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_165] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_166] <;> norm_num
  · refine ⟨12, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_167] <;> norm_num
  · refine ⟨15, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_168] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_169] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_170] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_171] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_172] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_173] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_174] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_175] <;> norm_num
  · refine ⟨17, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_176] <;> norm_num
  · refine ⟨2, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_177] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_178] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_179] <;> norm_num
  · refine ⟨3, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_180] <;> norm_num
  · refine ⟨6, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_181] <;> norm_num
  · refine ⟨10, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_182] <;> norm_num
  · refine ⟨4, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_183] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_184] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_185] <;> norm_num
  · refine ⟨13, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_186] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_187] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_188] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_189] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_190] <;> norm_num
  · refine ⟨10, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_191] <;> norm_num
  · refine ⟨9, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_192] <;> norm_num
  · refine ⟨7, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_193] <;> norm_num
  · refine ⟨13, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_194] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_195] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_196] <;> norm_num
  · refine ⟨5, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_197] <;> norm_num
  · refine ⟨14, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_198] <;> norm_num
  · refine ⟨11, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_199] <;> norm_num
  · refine ⟨1, by norm_num, ?_, ?_, ?_⟩ <;> rw [prime_200] <;> norm_num

/-- Tail, even `n`. -/
def H1 : Prop := ∀ n : ℕ, 201 ≤ n → Even n → ∃ k : ℕ, 0 < k ∧ 6 * k < prime n ∧ (prime n - 6 * k).Prime ∧ (prime n + 6 * k).Prime

/-- Tail, odd `n`. -/
def H2 : Prop := ∀ n : ℕ, 201 ≤ n → Odd n → ∃ k : ℕ, 0 < k ∧ 6 * k < prime n ∧ (prime n - 6 * k).Prime ∧ (prime n + 6 * k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196935.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact finite n hn h
  · have hn' : 201 ≤ n := by omega
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn' he
    · exact h2 n hn' ho

end OMA.R_oeis_a196935_R2
