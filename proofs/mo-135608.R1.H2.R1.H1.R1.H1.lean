import OMAReductions.R_mo_135608_R1_H2_R1_H1_R1
import Mathlib

namespace Cert135608even

private theorem pr_673 : Nat.Prime 673 := by norm_num
private theorem pr_757 : Nat.Prime 757 := by norm_num
private theorem pr_761 : Nat.Prime 761 := by norm_num
private theorem pr_773 : Nat.Prime 773 := by norm_num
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
private theorem pr_1009 : Nat.Prime 1009 := by norm_num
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
private theorem pr_1601 : Nat.Prime 1601 := by norm_num
private theorem pr_1609 : Nat.Prime 1609 := by norm_num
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
private theorem pr_1993 : Nat.Prime 1993 := by norm_num
private theorem pr_1997 : Nat.Prime 1997 := by norm_num

private def P (n : ℕ) : Prop := ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8*n+3 = (2*k-1)^2 + 2*p
private theorem at_202 : P 202 := ⟨1, 809, by decide, pr_809, by decide⟩
private theorem at_204 : P 204 := ⟨6, 757, by decide, pr_757, by decide⟩
private theorem at_206 : P 206 := ⟨2, 821, by decide, pr_821, by decide⟩
private theorem at_208 : P 208 := ⟨2, 829, by decide, pr_829, by decide⟩
private theorem at_210 : P 210 := ⟨3, 829, by decide, pr_829, by decide⟩
private theorem at_212 : P 212 := ⟨5, 809, by decide, pr_809, by decide⟩
private theorem at_214 : P 214 := ⟨1, 857, by decide, pr_857, by decide⟩
private theorem at_216 : P 216 := ⟨3, 853, by decide, pr_853, by decide⟩
private theorem at_218 : P 218 := ⟨8, 761, by decide, pr_761, by decide⟩
private theorem at_220 : P 220 := ⟨1, 881, by decide, pr_881, by decide⟩
private theorem at_222 : P 222 := ⟨3, 877, by decide, pr_877, by decide⟩
private theorem at_224 : P 224 := ⟨5, 857, by decide, pr_857, by decide⟩
private theorem at_226 : P 226 := ⟨4, 881, by decide, pr_881, by decide⟩
private theorem at_228 : P 228 := ⟨6, 853, by decide, pr_853, by decide⟩
private theorem at_230 : P 230 := ⟨5, 881, by decide, pr_881, by decide⟩
private theorem at_232 : P 232 := ⟨1, 929, by decide, pr_929, by decide⟩
private theorem at_234 : P 234 := ⟨1, 937, by decide, pr_937, by decide⟩
private theorem at_236 : P 236 := ⟨2, 941, by decide, pr_941, by decide⟩
private theorem at_238 : P 238 := ⟨1, 953, by decide, pr_953, by decide⟩
private theorem at_240 : P 240 := ⟨4, 937, by decide, pr_937, by decide⟩
private theorem at_242 : P 242 := ⟨5, 929, by decide, pr_929, by decide⟩
private theorem at_244 : P 244 := ⟨1, 977, by decide, pr_977, by decide⟩
private theorem at_246 : P 246 := ⟨13, 673, by decide, pr_673, by decide⟩
private theorem at_248 : P 248 := ⟨5, 953, by decide, pr_953, by decide⟩
private theorem at_250 : P 250 := ⟨2, 997, by decide, pr_997, by decide⟩
private theorem at_252 : P 252 := ⟨1, 1009, by decide, pr_1009, by decide⟩
private theorem at_254 : P 254 := ⟨2, 1013, by decide, pr_1013, by decide⟩
private theorem at_256 : P 256 := ⟨2, 1021, by decide, pr_1021, by decide⟩
private theorem at_258 : P 258 := ⟨1, 1033, by decide, pr_1033, by decide⟩
private theorem at_260 : P 260 := ⟨8, 929, by decide, pr_929, by decide⟩
private theorem at_262 : P 262 := ⟨1, 1049, by decide, pr_1049, by decide⟩
private theorem at_264 : P 264 := ⟨4, 1033, by decide, pr_1033, by decide⟩
private theorem at_266 : P 266 := ⟨2, 1061, by decide, pr_1061, by decide⟩
private theorem at_268 : P 268 := ⟨2, 1069, by decide, pr_1069, by decide⟩
private theorem at_270 : P 270 := ⟨3, 1069, by decide, pr_1069, by decide⟩
private theorem at_272 : P 272 := ⟨5, 1049, by decide, pr_1049, by decide⟩
private theorem at_274 : P 274 := ⟨1, 1097, by decide, pr_1097, by decide⟩
private theorem at_276 : P 276 := ⟨3, 1093, by decide, pr_1093, by decide⟩
private theorem at_278 : P 278 := ⟨2, 1109, by decide, pr_1109, by decide⟩
private theorem at_280 : P 280 := ⟨2, 1117, by decide, pr_1117, by decide⟩
private theorem at_282 : P 282 := ⟨1, 1129, by decide, pr_1129, by decide⟩
private theorem at_284 : P 284 := ⟨5, 1097, by decide, pr_1097, by decide⟩
private theorem at_286 : P 286 := ⟨7, 1061, by decide, pr_1061, by decide⟩
private theorem at_288 : P 288 := ⟨1, 1153, by decide, pr_1153, by decide⟩
private theorem at_290 : P 290 := ⟨8, 1049, by decide, pr_1049, by decide⟩
private theorem at_292 : P 292 := ⟨5, 1129, by decide, pr_1129, by decide⟩
private theorem at_294 : P 294 := ⟨4, 1153, by decide, pr_1153, by decide⟩
private theorem at_296 : P 296 := ⟨2, 1181, by decide, pr_1181, by decide⟩
private theorem at_298 : P 298 := ⟨1, 1193, by decide, pr_1193, by decide⟩
private theorem at_300 : P 300 := ⟨1, 1201, by decide, pr_1201, by decide⟩
private theorem at_302 : P 302 := ⟨8, 1097, by decide, pr_1097, by decide⟩
private theorem at_304 : P 304 := ⟨1, 1217, by decide, pr_1217, by decide⟩
private theorem at_306 : P 306 := ⟨3, 1213, by decide, pr_1213, by decide⟩
private theorem at_308 : P 308 := ⟨2, 1229, by decide, pr_1229, by decide⟩
private theorem at_310 : P 310 := ⟨2, 1237, by decide, pr_1237, by decide⟩
private theorem at_312 : P 312 := ⟨1, 1249, by decide, pr_1249, by decide⟩
private theorem at_314 : P 314 := ⟨5, 1217, by decide, pr_1217, by decide⟩
private theorem at_316 : P 316 := ⟨7, 1181, by decide, pr_1181, by decide⟩
private theorem at_318 : P 318 := ⟨4, 1249, by decide, pr_1249, by decide⟩
private theorem at_320 : P 320 := ⟨2, 1277, by decide, pr_1277, by decide⟩
private theorem at_322 : P 322 := ⟨1, 1289, by decide, pr_1289, by decide⟩
private theorem at_324 : P 324 := ⟨1, 1297, by decide, pr_1297, by decide⟩
private theorem at_326 : P 326 := ⟨2, 1301, by decide, pr_1301, by decide⟩
private theorem at_328 : P 328 := ⟨3, 1301, by decide, pr_1301, by decide⟩
private theorem at_330 : P 330 := ⟨1, 1321, by decide, pr_1321, by decide⟩
private theorem at_332 : P 332 := ⟨5, 1289, by decide, pr_1289, by decide⟩
private theorem at_334 : P 334 := ⟨5, 1297, by decide, pr_1297, by decide⟩
private theorem at_336 : P 336 := ⟨4, 1321, by decide, pr_1321, by decide⟩
private theorem at_338 : P 338 := ⟨17, 809, by decide, pr_809, by decide⟩
private theorem at_340 : P 340 := ⟨1, 1361, by decide, pr_1361, by decide⟩
private theorem at_342 : P 342 := ⟨18, 757, by decide, pr_757, by decide⟩
private theorem at_344 : P 344 := ⟨2, 1373, by decide, pr_1373, by decide⟩
private theorem at_346 : P 346 := ⟨2, 1381, by decide, pr_1381, by decide⟩
private theorem at_348 : P 348 := ⟨3, 1381, by decide, pr_1381, by decide⟩
private theorem at_350 : P 350 := ⟨5, 1361, by decide, pr_1361, by decide⟩
private theorem at_352 : P 352 := ⟨1, 1409, by decide, pr_1409, by decide⟩
private theorem at_354 : P 354 := ⟨10, 1237, by decide, pr_1237, by decide⟩
private theorem at_356 : P 356 := ⟨14, 1061, by decide, pr_1061, by decide⟩
private theorem at_358 : P 358 := ⟨1, 1433, by decide, pr_1433, by decide⟩
private theorem at_360 : P 360 := ⟨3, 1429, by decide, pr_1429, by decide⟩
private theorem at_362 : P 362 := ⟨5, 1409, by decide, pr_1409, by decide⟩
private theorem at_364 : P 364 := ⟨2, 1453, by decide, pr_1453, by decide⟩
private theorem at_366 : P 366 := ⟨3, 1453, by decide, pr_1453, by decide⟩
private theorem at_368 : P 368 := ⟨5, 1433, by decide, pr_1433, by decide⟩
private theorem at_370 : P 370 := ⟨1, 1481, by decide, pr_1481, by decide⟩
private theorem at_372 : P 372 := ⟨1, 1489, by decide, pr_1489, by decide⟩
private theorem at_374 : P 374 := ⟨2, 1493, by decide, pr_1493, by decide⟩
private theorem at_376 : P 376 := ⟨3, 1493, by decide, pr_1493, by decide⟩
private theorem at_378 : P 378 := ⟨4, 1489, by decide, pr_1489, by decide⟩
private theorem at_380 : P 380 := ⟨5, 1481, by decide, pr_1481, by decide⟩
private theorem at_382 : P 382 := ⟨5, 1489, by decide, pr_1489, by decide⟩
private theorem at_384 : P 384 := ⟨7, 1453, by decide, pr_1453, by decide⟩
private theorem at_386 : P 386 := ⟨8, 1433, by decide, pr_1433, by decide⟩
private theorem at_388 : P 388 := ⟨1, 1553, by decide, pr_1553, by decide⟩
private theorem at_390 : P 390 := ⟨3, 1549, by decide, pr_1549, by decide⟩
private theorem at_392 : P 392 := ⟨20, 809, by decide, pr_809, by decide⟩
private theorem at_394 : P 394 := ⟨4, 1553, by decide, pr_1553, by decide⟩
private theorem at_396 : P 396 := ⟨12, 1321, by decide, pr_1321, by decide⟩
private theorem at_398 : P 398 := ⟨5, 1553, by decide, pr_1553, by decide⟩
private theorem at_400 : P 400 := ⟨1, 1601, by decide, pr_1601, by decide⟩
private theorem at_402 : P 402 := ⟨1, 1609, by decide, pr_1609, by decide⟩
private theorem at_404 : P 404 := ⟨2, 1613, by decide, pr_1613, by decide⟩
private theorem at_406 : P 406 := ⟨2, 1621, by decide, pr_1621, by decide⟩
private theorem at_408 : P 408 := ⟨3, 1621, by decide, pr_1621, by decide⟩
private theorem at_410 : P 410 := ⟨2, 1637, by decide, pr_1637, by decide⟩
private theorem at_412 : P 412 := ⟨3, 1637, by decide, pr_1637, by decide⟩
private theorem at_414 : P 414 := ⟨1, 1657, by decide, pr_1657, by decide⟩
private theorem at_416 : P 416 := ⟨8, 1553, by decide, pr_1553, by decide⟩
private theorem at_418 : P 418 := ⟨2, 1669, by decide, pr_1669, by decide⟩
private theorem at_420 : P 420 := ⟨3, 1669, by decide, pr_1669, by decide⟩
private theorem at_422 : P 422 := ⟨20, 929, by decide, pr_929, by decide⟩
private theorem at_424 : P 424 := ⟨1, 1697, by decide, pr_1697, by decide⟩
private theorem at_426 : P 426 := ⟨3, 1693, by decide, pr_1693, by decide⟩
private theorem at_428 : P 428 := ⟨2, 1709, by decide, pr_1709, by decide⟩
private theorem at_430 : P 430 := ⟨1, 1721, by decide, pr_1721, by decide⟩
private theorem at_432 : P 432 := ⟨6, 1669, by decide, pr_1669, by decide⟩
private theorem at_434 : P 434 := ⟨2, 1733, by decide, pr_1733, by decide⟩
private theorem at_436 : P 436 := ⟨2, 1741, by decide, pr_1741, by decide⟩
private theorem at_438 : P 438 := ⟨1, 1753, by decide, pr_1753, by decide⟩
private theorem at_440 : P 440 := ⟨5, 1721, by decide, pr_1721, by decide⟩
private theorem at_442 : P 442 := ⟨6, 1709, by decide, pr_1709, by decide⟩
private theorem at_444 : P 444 := ⟨1, 1777, by decide, pr_1777, by decide⟩
private theorem at_446 : P 446 := ⟨23, 773, by decide, pr_773, by decide⟩
private theorem at_448 : P 448 := ⟨2, 1789, by decide, pr_1789, by decide⟩
private theorem at_450 : P 450 := ⟨1, 1801, by decide, pr_1801, by decide⟩
private theorem at_452 : P 452 := ⟨8, 1697, by decide, pr_1697, by decide⟩
private theorem at_454 : P 454 := ⟨5, 1777, by decide, pr_1777, by decide⟩
private theorem at_456 : P 456 := ⟨4, 1801, by decide, pr_1801, by decide⟩
private theorem at_458 : P 458 := ⟨8, 1721, by decide, pr_1721, by decide⟩
private theorem at_460 : P 460 := ⟨5, 1801, by decide, pr_1801, by decide⟩
private theorem at_462 : P 462 := ⟨6, 1789, by decide, pr_1789, by decide⟩
private theorem at_464 : P 464 := ⟨11, 1637, by decide, pr_1637, by decide⟩
private theorem at_466 : P 466 := ⟨2, 1861, by decide, pr_1861, by decide⟩
private theorem at_468 : P 468 := ⟨1, 1873, by decide, pr_1873, by decide⟩
private theorem at_470 : P 470 := ⟨2, 1877, by decide, pr_1877, by decide⟩
private theorem at_472 : P 472 := ⟨1, 1889, by decide, pr_1889, by decide⟩
private theorem at_474 : P 474 := ⟨4, 1873, by decide, pr_1873, by decide⟩
private theorem at_476 : P 476 := ⟨2, 1901, by decide, pr_1901, by decide⟩
private theorem at_478 : P 478 := ⟨1, 1913, by decide, pr_1913, by decide⟩
private theorem at_480 : P 480 := ⟨6, 1861, by decide, pr_1861, by decide⟩
private theorem at_482 : P 482 := ⟨5, 1889, by decide, pr_1889, by decide⟩
private theorem at_484 : P 484 := ⟨2, 1933, by decide, pr_1933, by decide⟩
private theorem at_486 : P 486 := ⟨3, 1933, by decide, pr_1933, by decide⟩
private theorem at_488 : P 488 := ⟨2, 1949, by decide, pr_1949, by decide⟩
private theorem at_490 : P 490 := ⟨3, 1949, by decide, pr_1949, by decide⟩
private theorem at_492 : P 492 := ⟨10, 1789, by decide, pr_1789, by decide⟩
private theorem at_494 : P 494 := ⟨2, 1973, by decide, pr_1973, by decide⟩
private theorem at_496 : P 496 := ⟨3, 1973, by decide, pr_1973, by decide⟩
private theorem at_498 : P 498 := ⟨1, 1993, by decide, pr_1993, by decide⟩
private theorem at_500 : P 500 := ⟨2, 1997, by decide, pr_1997, by decide⟩

set_option maxRecDepth 1000000 in
private theorem block_0 (v : Fin 15) : P (202 + 2*v.val) := by
  fin_cases v
  · exact at_202
  · exact at_204
  · exact at_206
  · exact at_208
  · exact at_210
  · exact at_212
  · exact at_214
  · exact at_216
  · exact at_218
  · exact at_220
  · exact at_222
  · exact at_224
  · exact at_226
  · exact at_228
  · exact at_230

set_option maxRecDepth 1000000 in
private theorem block_15 (v : Fin 15) : P (232 + 2*v.val) := by
  fin_cases v
  · exact at_232
  · exact at_234
  · exact at_236
  · exact at_238
  · exact at_240
  · exact at_242
  · exact at_244
  · exact at_246
  · exact at_248
  · exact at_250
  · exact at_252
  · exact at_254
  · exact at_256
  · exact at_258
  · exact at_260

set_option maxRecDepth 1000000 in
private theorem block_30 (v : Fin 15) : P (262 + 2*v.val) := by
  fin_cases v
  · exact at_262
  · exact at_264
  · exact at_266
  · exact at_268
  · exact at_270
  · exact at_272
  · exact at_274
  · exact at_276
  · exact at_278
  · exact at_280
  · exact at_282
  · exact at_284
  · exact at_286
  · exact at_288
  · exact at_290

set_option maxRecDepth 1000000 in
private theorem block_45 (v : Fin 15) : P (292 + 2*v.val) := by
  fin_cases v
  · exact at_292
  · exact at_294
  · exact at_296
  · exact at_298
  · exact at_300
  · exact at_302
  · exact at_304
  · exact at_306
  · exact at_308
  · exact at_310
  · exact at_312
  · exact at_314
  · exact at_316
  · exact at_318
  · exact at_320

set_option maxRecDepth 1000000 in
private theorem block_60 (v : Fin 15) : P (322 + 2*v.val) := by
  fin_cases v
  · exact at_322
  · exact at_324
  · exact at_326
  · exact at_328
  · exact at_330
  · exact at_332
  · exact at_334
  · exact at_336
  · exact at_338
  · exact at_340
  · exact at_342
  · exact at_344
  · exact at_346
  · exact at_348
  · exact at_350

set_option maxRecDepth 1000000 in
private theorem block_75 (v : Fin 15) : P (352 + 2*v.val) := by
  fin_cases v
  · exact at_352
  · exact at_354
  · exact at_356
  · exact at_358
  · exact at_360
  · exact at_362
  · exact at_364
  · exact at_366
  · exact at_368
  · exact at_370
  · exact at_372
  · exact at_374
  · exact at_376
  · exact at_378
  · exact at_380

set_option maxRecDepth 1000000 in
private theorem block_90 (v : Fin 15) : P (382 + 2*v.val) := by
  fin_cases v
  · exact at_382
  · exact at_384
  · exact at_386
  · exact at_388
  · exact at_390
  · exact at_392
  · exact at_394
  · exact at_396
  · exact at_398
  · exact at_400
  · exact at_402
  · exact at_404
  · exact at_406
  · exact at_408
  · exact at_410

set_option maxRecDepth 1000000 in
private theorem block_105 (v : Fin 15) : P (412 + 2*v.val) := by
  fin_cases v
  · exact at_412
  · exact at_414
  · exact at_416
  · exact at_418
  · exact at_420
  · exact at_422
  · exact at_424
  · exact at_426
  · exact at_428
  · exact at_430
  · exact at_432
  · exact at_434
  · exact at_436
  · exact at_438
  · exact at_440

set_option maxRecDepth 1000000 in
private theorem block_120 (v : Fin 15) : P (442 + 2*v.val) := by
  fin_cases v
  · exact at_442
  · exact at_444
  · exact at_446
  · exact at_448
  · exact at_450
  · exact at_452
  · exact at_454
  · exact at_456
  · exact at_458
  · exact at_460
  · exact at_462
  · exact at_464
  · exact at_466
  · exact at_468
  · exact at_470

set_option maxRecDepth 1000000 in
private theorem block_135 (v : Fin 15) : P (472 + 2*v.val) := by
  fin_cases v
  · exact at_472
  · exact at_474
  · exact at_476
  · exact at_478
  · exact at_480
  · exact at_482
  · exact at_484
  · exact at_486
  · exact at_488
  · exact at_490
  · exact at_492
  · exact at_494
  · exact at_496
  · exact at_498
  · exact at_500

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_mo_135608_R1_H2_R1_H1_R1.H1 := by
  intro n hn hl hu
  obtain ⟨k,hk⟩ := hn
  let i := (n-202)/2
  by_cases h15 : i < 15
  · have hlo : 0 ≤ i := by omega
    let v : Fin 15 := ⟨i-0, by omega⟩
    have he : 202 + 2*v.val = n := by
      change 202 + 2*(i-0) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_0 v
    exact hp
  by_cases h30 : i < 30
  · have hlo : 15 ≤ i := by omega
    let v : Fin 15 := ⟨i-15, by omega⟩
    have he : 232 + 2*v.val = n := by
      change 232 + 2*(i-15) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_15 v
    exact hp
  by_cases h45 : i < 45
  · have hlo : 30 ≤ i := by omega
    let v : Fin 15 := ⟨i-30, by omega⟩
    have he : 262 + 2*v.val = n := by
      change 262 + 2*(i-30) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_30 v
    exact hp
  by_cases h60 : i < 60
  · have hlo : 45 ≤ i := by omega
    let v : Fin 15 := ⟨i-45, by omega⟩
    have he : 292 + 2*v.val = n := by
      change 292 + 2*(i-45) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_45 v
    exact hp
  by_cases h75 : i < 75
  · have hlo : 60 ≤ i := by omega
    let v : Fin 15 := ⟨i-60, by omega⟩
    have he : 322 + 2*v.val = n := by
      change 322 + 2*(i-60) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_60 v
    exact hp
  by_cases h90 : i < 90
  · have hlo : 75 ≤ i := by omega
    let v : Fin 15 := ⟨i-75, by omega⟩
    have he : 352 + 2*v.val = n := by
      change 352 + 2*(i-75) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_75 v
    exact hp
  by_cases h105 : i < 105
  · have hlo : 90 ≤ i := by omega
    let v : Fin 15 := ⟨i-90, by omega⟩
    have he : 382 + 2*v.val = n := by
      change 382 + 2*(i-90) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_90 v
    exact hp
  by_cases h120 : i < 120
  · have hlo : 105 ≤ i := by omega
    let v : Fin 15 := ⟨i-105, by omega⟩
    have he : 412 + 2*v.val = n := by
      change 412 + 2*(i-105) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_105 v
    exact hp
  by_cases h135 : i < 135
  · have hlo : 120 ≤ i := by omega
    let v : Fin 15 := ⟨i-120, by omega⟩
    have he : 442 + 2*v.val = n := by
      change 442 + 2*(i-120) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_120 v
    exact hp
  by_cases h150 : i < 150
  · have hlo : 135 ≤ i := by omega
    let v : Fin 15 := ⟨i-135, by omega⟩
    have he : 472 + 2*v.val = n := by
      change 472 + 2*(i-135) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_135 v
    exact hp
  · exfalso; dsimp only [i] at *; omega

end Cert135608even

theorem OMA.solution : OMA.R_mo_135608_R1_H2_R1_H1_R1.H1 := Cert135608even.proof
