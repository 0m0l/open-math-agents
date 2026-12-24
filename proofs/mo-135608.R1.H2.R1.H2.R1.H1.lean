import OMAReductions.R_mo_135608_R1_H2_R1_H2_R1
import Mathlib

namespace Cert135608odd

private theorem pr_641 : Nat.Prime 641 := by norm_num
private theorem pr_661 : Nat.Prime 661 := by norm_num
private theorem pr_797 : Nat.Prime 797 := by norm_num
private theorem pr_809 : Nat.Prime 809 := by norm_num
private theorem pr_821 : Nat.Prime 821 := by norm_num
private theorem pr_829 : Nat.Prime 829 := by norm_num
private theorem pr_853 : Nat.Prime 853 := by norm_num
private theorem pr_857 : Nat.Prime 857 := by norm_num
private theorem pr_877 : Nat.Prime 877 := by norm_num
private theorem pr_881 : Nat.Prime 881 := by norm_num
private theorem pr_929 : Nat.Prime 929 := by norm_num
private theorem pr_937 : Nat.Prime 937 := by norm_num
private theorem pr_941 : Nat.Prime 941 := by norm_num
private theorem pr_953 : Nat.Prime 953 := by norm_num
private theorem pr_977 : Nat.Prime 977 := by norm_num
private theorem pr_997 : Nat.Prime 997 := by norm_num
private theorem pr_1013 : Nat.Prime 1013 := by norm_num
private theorem pr_1021 : Nat.Prime 1021 := by norm_num
private theorem pr_1033 : Nat.Prime 1033 := by norm_num
private theorem pr_1049 : Nat.Prime 1049 := by norm_num
private theorem pr_1061 : Nat.Prime 1061 := by norm_num
private theorem pr_1069 : Nat.Prime 1069 := by norm_num
private theorem pr_1093 : Nat.Prime 1093 := by norm_num
private theorem pr_1097 : Nat.Prime 1097 := by norm_num
private theorem pr_1109 : Nat.Prime 1109 := by norm_num
private theorem pr_1117 : Nat.Prime 1117 := by norm_num
private theorem pr_1129 : Nat.Prime 1129 := by norm_num
private theorem pr_1153 : Nat.Prime 1153 := by norm_num
private theorem pr_1181 : Nat.Prime 1181 := by norm_num
private theorem pr_1193 : Nat.Prime 1193 := by norm_num
private theorem pr_1201 : Nat.Prime 1201 := by norm_num
private theorem pr_1213 : Nat.Prime 1213 := by norm_num
private theorem pr_1217 : Nat.Prime 1217 := by norm_num
private theorem pr_1229 : Nat.Prime 1229 := by norm_num
private theorem pr_1237 : Nat.Prime 1237 := by norm_num
private theorem pr_1249 : Nat.Prime 1249 := by norm_num
private theorem pr_1277 : Nat.Prime 1277 := by norm_num
private theorem pr_1289 : Nat.Prime 1289 := by norm_num
private theorem pr_1297 : Nat.Prime 1297 := by norm_num
private theorem pr_1301 : Nat.Prime 1301 := by norm_num
private theorem pr_1321 : Nat.Prime 1321 := by norm_num
private theorem pr_1361 : Nat.Prime 1361 := by norm_num
private theorem pr_1373 : Nat.Prime 1373 := by norm_num
private theorem pr_1381 : Nat.Prime 1381 := by norm_num
private theorem pr_1409 : Nat.Prime 1409 := by norm_num
private theorem pr_1429 : Nat.Prime 1429 := by norm_num
private theorem pr_1433 : Nat.Prime 1433 := by norm_num
private theorem pr_1453 : Nat.Prime 1453 := by norm_num
private theorem pr_1481 : Nat.Prime 1481 := by norm_num
private theorem pr_1489 : Nat.Prime 1489 := by norm_num
private theorem pr_1493 : Nat.Prime 1493 := by norm_num
private theorem pr_1549 : Nat.Prime 1549 := by norm_num
private theorem pr_1553 : Nat.Prime 1553 := by norm_num
private theorem pr_1597 : Nat.Prime 1597 := by norm_num
private theorem pr_1601 : Nat.Prime 1601 := by norm_num
private theorem pr_1613 : Nat.Prime 1613 := by norm_num
private theorem pr_1621 : Nat.Prime 1621 := by norm_num
private theorem pr_1637 : Nat.Prime 1637 := by norm_num
private theorem pr_1657 : Nat.Prime 1657 := by norm_num
private theorem pr_1669 : Nat.Prime 1669 := by norm_num
private theorem pr_1693 : Nat.Prime 1693 := by norm_num
private theorem pr_1697 : Nat.Prime 1697 := by norm_num
private theorem pr_1709 : Nat.Prime 1709 := by norm_num
private theorem pr_1721 : Nat.Prime 1721 := by norm_num
private theorem pr_1733 : Nat.Prime 1733 := by norm_num
private theorem pr_1741 : Nat.Prime 1741 := by norm_num
private theorem pr_1753 : Nat.Prime 1753 := by norm_num
private theorem pr_1777 : Nat.Prime 1777 := by norm_num
private theorem pr_1789 : Nat.Prime 1789 := by norm_num
private theorem pr_1801 : Nat.Prime 1801 := by norm_num
private theorem pr_1861 : Nat.Prime 1861 := by norm_num
private theorem pr_1873 : Nat.Prime 1873 := by norm_num
private theorem pr_1877 : Nat.Prime 1877 := by norm_num
private theorem pr_1889 : Nat.Prime 1889 := by norm_num
private theorem pr_1901 : Nat.Prime 1901 := by norm_num
private theorem pr_1913 : Nat.Prime 1913 := by norm_num
private theorem pr_1933 : Nat.Prime 1933 := by norm_num
private theorem pr_1949 : Nat.Prime 1949 := by norm_num
private theorem pr_1973 : Nat.Prime 1973 := by norm_num
private theorem pr_1997 : Nat.Prime 1997 := by norm_num

private def P (n : ℕ) : Prop := ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2 + 2*p
private theorem at_201 : P 201 := ⟨9, 661, by decide, pr_661, by decide⟩
private theorem at_203 : P 203 := ⟨2, 809, by decide, pr_809, by decide⟩
private theorem at_205 : P 205 := ⟨1, 821, by decide, pr_821, by decide⟩
private theorem at_207 : P 207 := ⟨1, 829, by decide, pr_829, by decide⟩
private theorem at_209 : P 209 := ⟨5, 797, by decide, pr_797, by decide⟩
private theorem at_211 : P 211 := ⟨4, 821, by decide, pr_821, by decide⟩
private theorem at_213 : P 213 := ⟨1, 853, by decide, pr_853, by decide⟩
private theorem at_215 : P 215 := ⟨2, 857, by decide, pr_857, by decide⟩
private theorem at_217 : P 217 := ⟨3, 857, by decide, pr_857, by decide⟩
private theorem at_219 : P 219 := ⟨1, 877, by decide, pr_877, by decide⟩
private theorem at_221 : P 221 := ⟨2, 881, by decide, pr_881, by decide⟩
private theorem at_223 : P 223 := ⟨3, 881, by decide, pr_881, by decide⟩
private theorem at_225 : P 225 := ⟨4, 877, by decide, pr_877, by decide⟩
private theorem at_227 : P 227 := ⟨8, 797, by decide, pr_797, by decide⟩
private theorem at_229 : P 229 := ⟨5, 877, by decide, pr_877, by decide⟩
private theorem at_231 : P 231 := ⟨12, 661, by decide, pr_661, by decide⟩
private theorem at_233 : P 233 := ⟨2, 929, by decide, pr_929, by decide⟩
private theorem at_235 : P 235 := ⟨1, 941, by decide, pr_941, by decide⟩
private theorem at_237 : P 237 := ⟨3, 937, by decide, pr_937, by decide⟩
private theorem at_239 : P 239 := ⟨2, 953, by decide, pr_953, by decide⟩
private theorem at_241 : P 241 := ⟨3, 953, by decide, pr_953, by decide⟩
private theorem at_243 : P 243 := ⟨9, 829, by decide, pr_829, by decide⟩
private theorem at_245 : P 245 := ⟨2, 977, by decide, pr_977, by decide⟩
private theorem at_247 : P 247 := ⟨3, 977, by decide, pr_977, by decide⟩
private theorem at_249 : P 249 := ⟨1, 997, by decide, pr_997, by decide⟩
private theorem at_251 : P 251 := ⟨14, 641, by decide, pr_641, by decide⟩
private theorem at_253 : P 253 := ⟨1, 1013, by decide, pr_1013, by decide⟩
private theorem at_255 : P 255 := ⟨1, 1021, by decide, pr_1021, by decide⟩
private theorem at_257 : P 257 := ⟨11, 809, by decide, pr_809, by decide⟩
private theorem at_259 : P 259 := ⟨2, 1033, by decide, pr_1033, by decide⟩
private theorem at_261 : P 261 := ⟨3, 1033, by decide, pr_1033, by decide⟩
private theorem at_263 : P 263 := ⟨2, 1049, by decide, pr_1049, by decide⟩
private theorem at_265 : P 265 := ⟨1, 1061, by decide, pr_1061, by decide⟩
private theorem at_267 : P 267 := ⟨1, 1069, by decide, pr_1069, by decide⟩
private theorem at_269 : P 269 := ⟨11, 857, by decide, pr_857, by decide⟩
private theorem at_271 : P 271 := ⟨4, 1061, by decide, pr_1061, by decide⟩
private theorem at_273 : P 273 := ⟨1, 1093, by decide, pr_1093, by decide⟩
private theorem at_275 : P 275 := ⟨2, 1097, by decide, pr_1097, by decide⟩
private theorem at_277 : P 277 := ⟨1, 1109, by decide, pr_1109, by decide⟩
private theorem at_279 : P 279 := ⟨1, 1117, by decide, pr_1117, by decide⟩
private theorem at_281 : P 281 := ⟨8, 1013, by decide, pr_1013, by decide⟩
private theorem at_283 : P 283 := ⟨2, 1129, by decide, pr_1129, by decide⟩
private theorem at_285 : P 285 := ⟨3, 1129, by decide, pr_1129, by decide⟩
private theorem at_287 : P 287 := ⟨5, 1109, by decide, pr_1109, by decide⟩
private theorem at_289 : P 289 := ⟨2, 1153, by decide, pr_1153, by decide⟩
private theorem at_291 : P 291 := ⟨3, 1153, by decide, pr_1153, by decide⟩
private theorem at_293 : P 293 := ⟨8, 1061, by decide, pr_1061, by decide⟩
private theorem at_295 : P 295 := ⟨1, 1181, by decide, pr_1181, by decide⟩
private theorem at_297 : P 297 := ⟨6, 1129, by decide, pr_1129, by decide⟩
private theorem at_299 : P 299 := ⟨2, 1193, by decide, pr_1193, by decide⟩
private theorem at_301 : P 301 := ⟨2, 1201, by decide, pr_1201, by decide⟩
private theorem at_303 : P 303 := ⟨1, 1213, by decide, pr_1213, by decide⟩
private theorem at_305 : P 305 := ⟨2, 1217, by decide, pr_1217, by decide⟩
private theorem at_307 : P 307 := ⟨1, 1229, by decide, pr_1229, by decide⟩
private theorem at_309 : P 309 := ⟨1, 1237, by decide, pr_1237, by decide⟩
private theorem at_311 : P 311 := ⟨14, 881, by decide, pr_881, by decide⟩
private theorem at_313 : P 313 := ⟨2, 1249, by decide, pr_1249, by decide⟩
private theorem at_315 : P 315 := ⟨3, 1249, by decide, pr_1249, by decide⟩
private theorem at_317 : P 317 := ⟨5, 1229, by decide, pr_1229, by decide⟩
private theorem at_319 : P 319 := ⟨1, 1277, by decide, pr_1277, by decide⟩
private theorem at_321 : P 321 := ⟨7, 1201, by decide, pr_1201, by decide⟩
private theorem at_323 : P 323 := ⟨2, 1289, by decide, pr_1289, by decide⟩
private theorem at_325 : P 325 := ⟨1, 1301, by decide, pr_1301, by decide⟩
private theorem at_327 : P 327 := ⟨3, 1297, by decide, pr_1297, by decide⟩
private theorem at_329 : P 329 := ⟨5, 1277, by decide, pr_1277, by decide⟩
private theorem at_331 : P 331 := ⟨2, 1321, by decide, pr_1321, by decide⟩
private theorem at_333 : P 333 := ⟨3, 1321, by decide, pr_1321, by decide⟩
private theorem at_335 : P 335 := ⟨5, 1301, by decide, pr_1301, by decide⟩
private theorem at_337 : P 337 := ⟨6, 1289, by decide, pr_1289, by decide⟩
private theorem at_339 : P 339 := ⟨6, 1297, by decide, pr_1297, by decide⟩
private theorem at_341 : P 341 := ⟨2, 1361, by decide, pr_1361, by decide⟩
private theorem at_343 : P 343 := ⟨1, 1373, by decide, pr_1373, by decide⟩
private theorem at_345 : P 345 := ⟨1, 1381, by decide, pr_1381, by decide⟩
private theorem at_347 : P 347 := ⟨8, 1277, by decide, pr_1277, by decide⟩
private theorem at_349 : P 349 := ⟨4, 1373, by decide, pr_1373, by decide⟩
private theorem at_351 : P 351 := ⟨4, 1381, by decide, pr_1381, by decide⟩
private theorem at_353 : P 353 := ⟨2, 1409, by decide, pr_1409, by decide⟩
private theorem at_355 : P 355 := ⟨3, 1409, by decide, pr_1409, by decide⟩
private theorem at_357 : P 357 := ⟨1, 1429, by decide, pr_1429, by decide⟩
private theorem at_359 : P 359 := ⟨2, 1433, by decide, pr_1433, by decide⟩
private theorem at_361 : P 361 := ⟨3, 1433, by decide, pr_1433, by decide⟩
private theorem at_363 : P 363 := ⟨1, 1453, by decide, pr_1453, by decide⟩
private theorem at_365 : P 365 := ⟨14, 1097, by decide, pr_1097, by decide⟩
private theorem at_367 : P 367 := ⟨5, 1429, by decide, pr_1429, by decide⟩
private theorem at_369 : P 369 := ⟨4, 1453, by decide, pr_1453, by decide⟩
private theorem at_371 : P 371 := ⟨2, 1481, by decide, pr_1481, by decide⟩
private theorem at_373 : P 373 := ⟨1, 1493, by decide, pr_1493, by decide⟩
private theorem at_375 : P 375 := ⟨3, 1489, by decide, pr_1489, by decide⟩
private theorem at_377 : P 377 := ⟨11, 1289, by decide, pr_1289, by decide⟩
private theorem at_379 : P 379 := ⟨4, 1493, by decide, pr_1493, by decide⟩
private theorem at_381 : P 381 := ⟨9, 1381, by decide, pr_1381, by decide⟩
private theorem at_383 : P 383 := ⟨5, 1493, by decide, pr_1493, by decide⟩
private theorem at_385 : P 385 := ⟨6, 1481, by decide, pr_1481, by decide⟩
private theorem at_387 : P 387 := ⟨1, 1549, by decide, pr_1549, by decide⟩
private theorem at_389 : P 389 := ⟨2, 1553, by decide, pr_1553, by decide⟩
private theorem at_391 : P 391 := ⟨3, 1553, by decide, pr_1553, by decide⟩
private theorem at_393 : P 393 := ⟨4, 1549, by decide, pr_1549, by decide⟩
private theorem at_395 : P 395 := ⟨11, 1361, by decide, pr_1361, by decide⟩
private theorem at_397 : P 397 := ⟨5, 1549, by decide, pr_1549, by decide⟩
private theorem at_399 : P 399 := ⟨1, 1597, by decide, pr_1597, by decide⟩
private theorem at_401 : P 401 := ⟨2, 1601, by decide, pr_1601, by decide⟩
private theorem at_403 : P 403 := ⟨1, 1613, by decide, pr_1613, by decide⟩
private theorem at_405 : P 405 := ⟨1, 1621, by decide, pr_1621, by decide⟩
private theorem at_407 : P 407 := ⟨11, 1409, by decide, pr_1409, by decide⟩
private theorem at_409 : P 409 := ⟨1, 1637, by decide, pr_1637, by decide⟩
private theorem at_411 : P 411 := ⟨4, 1621, by decide, pr_1621, by decide⟩
private theorem at_413 : P 413 := ⟨5, 1613, by decide, pr_1613, by decide⟩
private theorem at_415 : P 415 := ⟨2, 1657, by decide, pr_1657, by decide⟩
private theorem at_417 : P 417 := ⟨1, 1669, by decide, pr_1669, by decide⟩
private theorem at_419 : P 419 := ⟨5, 1637, by decide, pr_1637, by decide⟩
private theorem at_421 : P 421 := ⟨7, 1601, by decide, pr_1601, by decide⟩
private theorem at_423 : P 423 := ⟨1, 1693, by decide, pr_1693, by decide⟩
private theorem at_425 : P 425 := ⟨2, 1697, by decide, pr_1697, by decide⟩
private theorem at_427 : P 427 := ⟨1, 1709, by decide, pr_1709, by decide⟩
private theorem at_429 : P 429 := ⟨4, 1693, by decide, pr_1693, by decide⟩
private theorem at_431 : P 431 := ⟨2, 1721, by decide, pr_1721, by decide⟩
private theorem at_433 : P 433 := ⟨1, 1733, by decide, pr_1733, by decide⟩
private theorem at_435 : P 435 := ⟨1, 1741, by decide, pr_1741, by decide⟩
private theorem at_437 : P 437 := ⟨5, 1709, by decide, pr_1709, by decide⟩
private theorem at_439 : P 439 := ⟨2, 1753, by decide, pr_1753, by decide⟩
private theorem at_441 : P 441 := ⟨3, 1753, by decide, pr_1753, by decide⟩
private theorem at_443 : P 443 := ⟨5, 1733, by decide, pr_1733, by decide⟩
private theorem at_445 : P 445 := ⟨2, 1777, by decide, pr_1777, by decide⟩
private theorem at_447 : P 447 := ⟨1, 1789, by decide, pr_1789, by decide⟩
private theorem at_449 : P 449 := ⟨14, 1433, by decide, pr_1433, by decide⟩
private theorem at_451 : P 451 := ⟨2, 1801, by decide, pr_1801, by decide⟩
private theorem at_453 : P 453 := ⟨3, 1801, by decide, pr_1801, by decide⟩
private theorem at_455 : P 455 := ⟨8, 1709, by decide, pr_1709, by decide⟩
private theorem at_457 : P 457 := ⟨5, 1789, by decide, pr_1789, by decide⟩
private theorem at_459 : P 459 := ⟨6, 1777, by decide, pr_1777, by decide⟩
private theorem at_461 : P 461 := ⟨8, 1733, by decide, pr_1733, by decide⟩
private theorem at_463 : P 463 := ⟨8, 1741, by decide, pr_1741, by decide⟩
private theorem at_465 : P 465 := ⟨1, 1861, by decide, pr_1861, by decide⟩
private theorem at_467 : P 467 := ⟨20, 1109, by decide, pr_1109, by decide⟩
private theorem at_469 : P 469 := ⟨1, 1877, by decide, pr_1877, by decide⟩
private theorem at_471 : P 471 := ⟨3, 1873, by decide, pr_1873, by decide⟩
private theorem at_473 : P 473 := ⟨2, 1889, by decide, pr_1889, by decide⟩
private theorem at_475 : P 475 := ⟨1, 1901, by decide, pr_1901, by decide⟩
private theorem at_477 : P 477 := ⟨13, 1597, by decide, pr_1597, by decide⟩
private theorem at_479 : P 479 := ⟨2, 1913, by decide, pr_1913, by decide⟩
private theorem at_481 : P 481 := ⟨3, 1913, by decide, pr_1913, by decide⟩
private theorem at_483 : P 483 := ⟨1, 1933, by decide, pr_1933, by decide⟩
private theorem at_485 : P 485 := ⟨5, 1901, by decide, pr_1901, by decide⟩
private theorem at_487 : P 487 := ⟨1, 1949, by decide, pr_1949, by decide⟩
private theorem at_489 : P 489 := ⟨4, 1933, by decide, pr_1933, by decide⟩
private theorem at_491 : P 491 := ⟨14, 1601, by decide, pr_1601, by decide⟩
private theorem at_493 : P 493 := ⟨1, 1973, by decide, pr_1973, by decide⟩
private theorem at_495 : P 495 := ⟨10, 1801, by decide, pr_1801, by decide⟩
private theorem at_497 : P 497 := ⟨5, 1949, by decide, pr_1949, by decide⟩
private theorem at_499 : P 499 := ⟨1, 1997, by decide, pr_1997, by decide⟩

set_option maxRecDepth 1000000 in
private theorem block_0 (v : Fin 15) : P (201 + 2*v.val) := by
  fin_cases v
  · exact at_201
  · exact at_203
  · exact at_205
  · exact at_207
  · exact at_209
  · exact at_211
  · exact at_213
  · exact at_215
  · exact at_217
  · exact at_219
  · exact at_221
  · exact at_223
  · exact at_225
  · exact at_227
  · exact at_229

set_option maxRecDepth 1000000 in
private theorem block_15 (v : Fin 15) : P (231 + 2*v.val) := by
  fin_cases v
  · exact at_231
  · exact at_233
  · exact at_235
  · exact at_237
  · exact at_239
  · exact at_241
  · exact at_243
  · exact at_245
  · exact at_247
  · exact at_249
  · exact at_251
  · exact at_253
  · exact at_255
  · exact at_257
  · exact at_259

set_option maxRecDepth 1000000 in
private theorem block_30 (v : Fin 15) : P (261 + 2*v.val) := by
  fin_cases v
  · exact at_261
  · exact at_263
  · exact at_265
  · exact at_267
  · exact at_269
  · exact at_271
  · exact at_273
  · exact at_275
  · exact at_277
  · exact at_279
  · exact at_281
  · exact at_283
  · exact at_285
  · exact at_287
  · exact at_289

set_option maxRecDepth 1000000 in
private theorem block_45 (v : Fin 15) : P (291 + 2*v.val) := by
  fin_cases v
  · exact at_291
  · exact at_293
  · exact at_295
  · exact at_297
  · exact at_299
  · exact at_301
  · exact at_303
  · exact at_305
  · exact at_307
  · exact at_309
  · exact at_311
  · exact at_313
  · exact at_315
  · exact at_317
  · exact at_319

set_option maxRecDepth 1000000 in
private theorem block_60 (v : Fin 15) : P (321 + 2*v.val) := by
  fin_cases v
  · exact at_321
  · exact at_323
  · exact at_325
  · exact at_327
  · exact at_329
  · exact at_331
  · exact at_333
  · exact at_335
  · exact at_337
  · exact at_339
  · exact at_341
  · exact at_343
  · exact at_345
  · exact at_347
  · exact at_349

set_option maxRecDepth 1000000 in
private theorem block_75 (v : Fin 15) : P (351 + 2*v.val) := by
  fin_cases v
  · exact at_351
  · exact at_353
  · exact at_355
  · exact at_357
  · exact at_359
  · exact at_361
  · exact at_363
  · exact at_365
  · exact at_367
  · exact at_369
  · exact at_371
  · exact at_373
  · exact at_375
  · exact at_377
  · exact at_379

set_option maxRecDepth 1000000 in
private theorem block_90 (v : Fin 15) : P (381 + 2*v.val) := by
  fin_cases v
  · exact at_381
  · exact at_383
  · exact at_385
  · exact at_387
  · exact at_389
  · exact at_391
  · exact at_393
  · exact at_395
  · exact at_397
  · exact at_399
  · exact at_401
  · exact at_403
  · exact at_405
  · exact at_407
  · exact at_409

set_option maxRecDepth 1000000 in
private theorem block_105 (v : Fin 15) : P (411 + 2*v.val) := by
  fin_cases v
  · exact at_411
  · exact at_413
  · exact at_415
  · exact at_417
  · exact at_419
  · exact at_421
  · exact at_423
  · exact at_425
  · exact at_427
  · exact at_429
  · exact at_431
  · exact at_433
  · exact at_435
  · exact at_437
  · exact at_439

set_option maxRecDepth 1000000 in
private theorem block_120 (v : Fin 15) : P (441 + 2*v.val) := by
  fin_cases v
  · exact at_441
  · exact at_443
  · exact at_445
  · exact at_447
  · exact at_449
  · exact at_451
  · exact at_453
  · exact at_455
  · exact at_457
  · exact at_459
  · exact at_461
  · exact at_463
  · exact at_465
  · exact at_467
  · exact at_469

set_option maxRecDepth 1000000 in
private theorem block_135 (v : Fin 15) : P (471 + 2*v.val) := by
  fin_cases v
  · exact at_471
  · exact at_473
  · exact at_475
  · exact at_477
  · exact at_479
  · exact at_481
  · exact at_483
  · exact at_485
  · exact at_487
  · exact at_489
  · exact at_491
  · exact at_493
  · exact at_495
  · exact at_497
  · exact at_499

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_mo_135608_R1_H2_R1_H2_R1.H1 := by
  intro n hn hl hu
  obtain ⟨k,hk⟩ := hn
  let i := (n-201)/2
  by_cases h15 : i < 15
  · have hlo : 0 ≤ i := by omega
    let v : Fin 15 := ⟨i-0, by omega⟩
    have he : 201 + 2*v.val = n := by
      change 201 + 2*(i-0) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_0 v
    exact hp
  by_cases h30 : i < 30
  · have hlo : 15 ≤ i := by omega
    let v : Fin 15 := ⟨i-15, by omega⟩
    have he : 231 + 2*v.val = n := by
      change 231 + 2*(i-15) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_15 v
    exact hp
  by_cases h45 : i < 45
  · have hlo : 30 ≤ i := by omega
    let v : Fin 15 := ⟨i-30, by omega⟩
    have he : 261 + 2*v.val = n := by
      change 261 + 2*(i-30) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_30 v
    exact hp
  by_cases h60 : i < 60
  · have hlo : 45 ≤ i := by omega
    let v : Fin 15 := ⟨i-45, by omega⟩
    have he : 291 + 2*v.val = n := by
      change 291 + 2*(i-45) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_45 v
    exact hp
  by_cases h75 : i < 75
  · have hlo : 60 ≤ i := by omega
    let v : Fin 15 := ⟨i-60, by omega⟩
    have he : 321 + 2*v.val = n := by
      change 321 + 2*(i-60) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_60 v
    exact hp
  by_cases h90 : i < 90
  · have hlo : 75 ≤ i := by omega
    let v : Fin 15 := ⟨i-75, by omega⟩
    have he : 351 + 2*v.val = n := by
      change 351 + 2*(i-75) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_75 v
    exact hp
  by_cases h105 : i < 105
  · have hlo : 90 ≤ i := by omega
    let v : Fin 15 := ⟨i-90, by omega⟩
    have he : 381 + 2*v.val = n := by
      change 381 + 2*(i-90) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_90 v
    exact hp
  by_cases h120 : i < 120
  · have hlo : 105 ≤ i := by omega
    let v : Fin 15 := ⟨i-105, by omega⟩
    have he : 411 + 2*v.val = n := by
      change 411 + 2*(i-105) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_105 v
    exact hp
  by_cases h135 : i < 135
  · have hlo : 120 ≤ i := by omega
    let v : Fin 15 := ⟨i-120, by omega⟩
    have he : 441 + 2*v.val = n := by
      change 441 + 2*(i-120) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_120 v
    exact hp
  by_cases h150 : i < 150
  · have hlo : 135 ≤ i := by omega
    let v : Fin 15 := ⟨i-135, by omega⟩
    have he : 471 + 2*v.val = n := by
      change 471 + 2*(i-135) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_135 v
    exact hp
  · exfalso; dsimp only [i] at *; omega

end Cert135608odd

theorem OMA.solution : OMA.R_mo_135608_R1_H2_R1_H2_R1.H1 := Cert135608odd.proof
