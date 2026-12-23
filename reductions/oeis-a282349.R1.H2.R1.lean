import OMAReductions.R_oeis_a282349_R1

/-
  Every integer n with 250 < n ≤ 600 is a sum of seven octahedral numbers
  (zeros allowed), by an explicit witness.  The leftover claims are the
  same assertion on 600 < n ≤ 2000 and on n > 2000.
-/

namespace OMA.R_oeis_a282349_R1_H2_R1

open OMA.S_oeis_a282349

private theorem of_ks (n : ℕ) (k : Fin 7 → ℕ)
    (h : n = ∑ i, octahedral (k i)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) :=
  ⟨k, h⟩

private theorem block_251_265 {n : ℕ} (h1 : 250 < n) (h2 : n ≤ 265) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 251 ![0, 0, 0, 0, 1, 3, 7] (by decide)
  · exact of_ks 252 ![0, 0, 0, 1, 1, 3, 7] (by decide)
  · exact of_ks 253 ![0, 0, 0, 3, 4, 4, 6] (by decide)
  · exact of_ks 254 ![0, 0, 1, 3, 4, 4, 6] (by decide)
  · exact of_ks 255 ![0, 0, 0, 0, 5, 5, 5] (by decide)
  · exact of_ks 256 ![0, 0, 0, 0, 2, 3, 7] (by decide)
  · exact of_ks 257 ![0, 0, 0, 1, 2, 3, 7] (by decide)
  · exact of_ks 258 ![0, 0, 0, 4, 4, 5, 5] (by decide)
  · exact of_ks 259 ![0, 0, 1, 4, 4, 5, 5] (by decide)
  · exact of_ks 260 ![0, 1, 1, 4, 4, 5, 5] (by decide)
  · exact of_ks 261 ![0, 0, 0, 2, 5, 5, 5] (by decide)
  · exact of_ks 262 ![0, 0, 0, 2, 2, 3, 7] (by decide)
  · exact of_ks 263 ![0, 0, 1, 2, 2, 3, 7] (by decide)
  · exact of_ks 264 ![0, 0, 2, 4, 4, 5, 5] (by decide)
  · exact of_ks 265 ![0, 1, 2, 4, 4, 5, 5] (by decide)

private theorem block_266_280 {n : ℕ} (h1 : 265 < n) (h2 : n ≤ 280) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 266 ![0, 3, 3, 3, 3, 4, 6] (by decide)
  · exact of_ks 267 ![0, 0, 2, 2, 5, 5, 5] (by decide)
  · exact of_ks 268 ![0, 0, 2, 2, 2, 3, 7] (by decide)
  · exact of_ks 269 ![0, 0, 0, 0, 3, 3, 7] (by decide)
  · exact of_ks 270 ![0, 0, 0, 1, 3, 3, 7] (by decide)
  · exact of_ks 271 ![0, 0, 1, 1, 3, 3, 7] (by decide)
  · exact of_ks 272 ![0, 0, 3, 3, 4, 4, 6] (by decide)
  · exact of_ks 273 ![0, 1, 3, 3, 4, 4, 6] (by decide)
  · exact of_ks 274 ![0, 0, 0, 3, 5, 5, 5] (by decide)
  · exact of_ks 275 ![0, 0, 0, 0, 0, 4, 7] (by decide)
  · exact of_ks 276 ![0, 0, 0, 0, 1, 4, 7] (by decide)
  · exact of_ks 277 ![0, 0, 0, 1, 1, 4, 7] (by decide)
  · exact of_ks 278 ![0, 0, 0, 4, 4, 4, 6] (by decide)
  · exact of_ks 279 ![0, 0, 1, 4, 4, 4, 6] (by decide)
  · exact of_ks 280 ![0, 0, 2, 3, 5, 5, 5] (by decide)

private theorem block_281_295 {n : ℕ} (h1 : 280 < n) (h2 : n ≤ 295) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 281 ![0, 0, 0, 0, 2, 4, 7] (by decide)
  · exact of_ks 282 ![0, 0, 0, 1, 2, 4, 7] (by decide)
  · exact of_ks 283 ![0, 0, 1, 1, 2, 4, 7] (by decide)
  · exact of_ks 284 ![0, 0, 2, 4, 4, 4, 6] (by decide)
  · exact of_ks 285 ![0, 1, 2, 4, 4, 4, 6] (by decide)
  · exact of_ks 286 ![0, 2, 2, 3, 5, 5, 5] (by decide)
  · exact of_ks 287 ![0, 0, 0, 2, 2, 4, 7] (by decide)
  · exact of_ks 288 ![0, 0, 0, 3, 3, 3, 7] (by decide)
  · exact of_ks 289 ![0, 0, 1, 3, 3, 3, 7] (by decide)
  · exact of_ks 290 ![0, 1, 1, 3, 3, 3, 7] (by decide)
  · exact of_ks 291 ![0, 3, 3, 3, 4, 4, 6] (by decide)
  · exact of_ks 292 ![0, 0, 0, 0, 0, 6, 6] (by decide)
  · exact of_ks 293 ![0, 0, 0, 0, 1, 6, 6] (by decide)
  · exact of_ks 294 ![0, 0, 0, 0, 3, 4, 7] (by decide)
  · exact of_ks 295 ![0, 0, 0, 1, 3, 4, 7] (by decide)

private theorem block_296_310 {n : ℕ} (h1 : 295 < n) (h2 : n ≤ 310) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 296 ![0, 0, 1, 1, 3, 4, 7] (by decide)
  · exact of_ks 297 ![0, 0, 3, 4, 4, 4, 6] (by decide)
  · exact of_ks 298 ![0, 0, 0, 0, 2, 6, 6] (by decide)
  · exact of_ks 299 ![0, 0, 0, 1, 2, 6, 6] (by decide)
  · exact of_ks 300 ![0, 0, 0, 2, 3, 4, 7] (by decide)
  · exact of_ks 301 ![0, 0, 1, 2, 3, 4, 7] (by decide)
  · exact of_ks 302 ![0, 0, 4, 4, 4, 5, 5] (by decide)
  · exact of_ks 303 ![0, 1, 4, 4, 4, 5, 5] (by decide)
  · exact of_ks 304 ![0, 0, 0, 2, 2, 6, 6] (by decide)
  · exact of_ks 305 ![0, 0, 1, 2, 2, 6, 6] (by decide)
  · exact of_ks 306 ![0, 0, 2, 2, 3, 4, 7] (by decide)
  · exact of_ks 307 ![0, 0, 3, 3, 3, 3, 7] (by decide)
  · exact of_ks 308 ![0, 1, 3, 3, 3, 3, 7] (by decide)
  · exact of_ks 309 ![1, 1, 3, 3, 3, 3, 7] (by decide)
  · exact of_ks 310 ![0, 0, 2, 2, 2, 6, 6] (by decide)

private theorem block_311_325 {n : ℕ} (h1 : 310 < n) (h2 : n ≤ 325) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 311 ![0, 0, 0, 0, 3, 6, 6] (by decide)
  · exact of_ks 312 ![0, 0, 0, 1, 3, 6, 6] (by decide)
  · exact of_ks 313 ![0, 0, 0, 3, 3, 4, 7] (by decide)
  · exact of_ks 314 ![0, 0, 1, 3, 3, 4, 7] (by decide)
  · exact of_ks 315 ![0, 1, 1, 3, 3, 4, 7] (by decide)
  · exact of_ks 316 ![0, 0, 0, 0, 0, 5, 7] (by decide)
  · exact of_ks 317 ![0, 0, 0, 0, 1, 5, 7] (by decide)
  · exact of_ks 318 ![0, 0, 0, 1, 1, 5, 7] (by decide)
  · exact of_ks 319 ![0, 0, 0, 0, 4, 4, 7] (by decide)
  · exact of_ks 320 ![0, 0, 0, 1, 4, 4, 7] (by decide)
  · exact of_ks 321 ![0, 0, 1, 1, 4, 4, 7] (by decide)
  · exact of_ks 322 ![0, 0, 0, 0, 2, 5, 7] (by decide)
  · exact of_ks 323 ![0, 0, 0, 1, 2, 5, 7] (by decide)
  · exact of_ks 324 ![0, 0, 1, 1, 2, 5, 7] (by decide)
  · exact of_ks 325 ![0, 0, 0, 2, 4, 4, 7] (by decide)

private theorem block_326_340 {n : ℕ} (h1 : 325 < n) (h2 : n ≤ 340) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 326 ![0, 0, 1, 2, 4, 4, 7] (by decide)
  · exact of_ks 327 ![0, 1, 1, 2, 4, 4, 7] (by decide)
  · exact of_ks 328 ![0, 0, 0, 2, 2, 5, 7] (by decide)
  · exact of_ks 329 ![0, 0, 1, 2, 2, 5, 7] (by decide)
  · exact of_ks 330 ![0, 0, 0, 3, 3, 6, 6] (by decide)
  · exact of_ks 331 ![0, 0, 1, 3, 3, 6, 6] (by decide)
  · exact of_ks 332 ![0, 0, 3, 3, 3, 4, 7] (by decide)
  · exact of_ks 333 ![0, 1, 3, 3, 3, 4, 7] (by decide)
  · exact of_ks 334 ![0, 0, 2, 2, 2, 5, 7] (by decide)
  · exact of_ks 335 ![0, 0, 0, 0, 3, 5, 7] (by decide)
  · exact of_ks 336 ![0, 0, 0, 0, 4, 6, 6] (by decide)
  · exact of_ks 337 ![0, 0, 0, 1, 4, 6, 6] (by decide)
  · exact of_ks 338 ![0, 0, 0, 3, 4, 4, 7] (by decide)
  · exact of_ks 339 ![0, 0, 1, 3, 4, 4, 7] (by decide)
  · exact of_ks 340 ![0, 0, 0, 5, 5, 5, 5] (by decide)

private theorem block_341_355 {n : ℕ} (h1 : 340 < n) (h2 : n ≤ 355) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 341 ![0, 0, 0, 2, 3, 5, 7] (by decide)
  · exact of_ks 342 ![0, 0, 0, 2, 4, 6, 6] (by decide)
  · exact of_ks 343 ![0, 0, 1, 2, 4, 6, 6] (by decide)
  · exact of_ks 344 ![0, 0, 0, 0, 0, 0, 8] (by decide)
  · exact of_ks 345 ![0, 0, 0, 0, 0, 1, 8] (by decide)
  · exact of_ks 346 ![0, 0, 0, 0, 1, 1, 8] (by decide)
  · exact of_ks 347 ![0, 0, 0, 1, 1, 1, 8] (by decide)
  · exact of_ks 348 ![0, 0, 1, 1, 1, 1, 8] (by decide)
  · exact of_ks 349 ![0, 0, 3, 3, 3, 6, 6] (by decide)
  · exact of_ks 350 ![0, 0, 0, 0, 0, 2, 8] (by decide)
  · exact of_ks 351 ![0, 0, 0, 0, 1, 2, 8] (by decide)
  · exact of_ks 352 ![0, 0, 0, 1, 1, 2, 8] (by decide)
  · exact of_ks 353 ![0, 0, 1, 1, 1, 2, 8] (by decide)
  · exact of_ks 354 ![0, 0, 0, 3, 3, 5, 7] (by decide)
  · exact of_ks 355 ![0, 0, 0, 3, 4, 6, 6] (by decide)

private theorem block_356_370 {n : ℕ} (h1 : 355 < n) (h2 : n ≤ 370) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 356 ![0, 0, 0, 0, 2, 2, 8] (by decide)
  · exact of_ks 357 ![0, 0, 0, 1, 2, 2, 8] (by decide)
  · exact of_ks 358 ![0, 0, 1, 1, 2, 2, 8] (by decide)
  · exact of_ks 359 ![0, 0, 3, 5, 5, 5, 5] (by decide)
  · exact of_ks 360 ![0, 0, 0, 0, 4, 5, 7] (by decide)
  · exact of_ks 361 ![0, 0, 0, 1, 4, 5, 7] (by decide)
  · exact of_ks 362 ![0, 0, 0, 2, 2, 2, 8] (by decide)
  · exact of_ks 363 ![0, 0, 0, 0, 0, 3, 8] (by decide)
  · exact of_ks 364 ![0, 0, 0, 0, 1, 3, 8] (by decide)
  · exact of_ks 365 ![0, 0, 0, 1, 1, 3, 8] (by decide)
  · exact of_ks 366 ![0, 0, 0, 2, 4, 5, 7] (by decide)
  · exact of_ks 367 ![0, 0, 1, 2, 4, 5, 7] (by decide)
  · exact of_ks 368 ![0, 0, 2, 2, 2, 2, 8] (by decide)
  · exact of_ks 369 ![0, 0, 0, 0, 2, 3, 8] (by decide)
  · exact of_ks 370 ![0, 0, 0, 1, 2, 3, 8] (by decide)

private theorem block_371_385 {n : ℕ} (h1 : 370 < n) (h2 : n ≤ 385) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 371 ![0, 0, 1, 1, 2, 3, 8] (by decide)
  · exact of_ks 372 ![0, 0, 2, 2, 4, 5, 7] (by decide)
  · exact of_ks 373 ![0, 0, 3, 3, 3, 5, 7] (by decide)
  · exact of_ks 374 ![0, 0, 3, 3, 4, 6, 6] (by decide)
  · exact of_ks 375 ![0, 0, 0, 2, 2, 3, 8] (by decide)
  · exact of_ks 376 ![0, 0, 1, 2, 2, 3, 8] (by decide)
  · exact of_ks 377 ![0, 0, 0, 0, 0, 6, 7] (by decide)
  · exact of_ks 378 ![0, 0, 0, 0, 1, 6, 7] (by decide)
  · exact of_ks 379 ![0, 0, 0, 1, 1, 6, 7] (by decide)
  · exact of_ks 380 ![0, 0, 0, 4, 4, 6, 6] (by decide)
  · exact of_ks 381 ![0, 0, 1, 4, 4, 6, 6] (by decide)
  · exact of_ks 382 ![0, 0, 0, 0, 3, 3, 8] (by decide)
  · exact of_ks 383 ![0, 0, 0, 0, 2, 6, 7] (by decide)
  · exact of_ks 384 ![0, 0, 0, 1, 2, 6, 7] (by decide)
  · exact of_ks 385 ![0, 0, 1, 1, 2, 6, 7] (by decide)

private theorem block_386_400 {n : ℕ} (h1 : 385 < n) (h2 : n ≤ 400) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 386 ![0, 0, 2, 4, 4, 6, 6] (by decide)
  · exact of_ks 387 ![0, 1, 2, 4, 4, 6, 6] (by decide)
  · exact of_ks 388 ![0, 0, 0, 0, 0, 4, 8] (by decide)
  · exact of_ks 389 ![0, 0, 0, 0, 1, 4, 8] (by decide)
  · exact of_ks 390 ![0, 0, 0, 1, 1, 4, 8] (by decide)
  · exact of_ks 391 ![0, 0, 1, 1, 1, 4, 8] (by decide)
  · exact of_ks 392 ![0, 1, 1, 1, 1, 4, 8] (by decide)
  · exact of_ks 393 ![0, 3, 3, 3, 4, 6, 6] (by decide)
  · exact of_ks 394 ![0, 0, 0, 0, 2, 4, 8] (by decide)
  · exact of_ks 395 ![0, 0, 0, 1, 2, 4, 8] (by decide)
  · exact of_ks 396 ![0, 0, 0, 0, 3, 6, 7] (by decide)
  · exact of_ks 397 ![0, 0, 0, 1, 3, 6, 7] (by decide)
  · exact of_ks 398 ![0, 0, 1, 1, 3, 6, 7] (by decide)
  · exact of_ks 399 ![0, 0, 3, 4, 4, 6, 6] (by decide)
  · exact of_ks 400 ![0, 0, 0, 2, 2, 4, 8] (by decide)

private theorem block_401_415 {n : ℕ} (h1 : 400 < n) (h2 : n ≤ 415) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 401 ![0, 0, 0, 0, 5, 5, 7] (by decide)
  · exact of_ks 402 ![0, 0, 0, 1, 5, 5, 7] (by decide)
  · exact of_ks 403 ![0, 0, 1, 1, 5, 5, 7] (by decide)
  · exact of_ks 404 ![0, 0, 0, 4, 4, 5, 7] (by decide)
  · exact of_ks 405 ![0, 0, 1, 4, 4, 5, 7] (by decide)
  · exact of_ks 406 ![0, 0, 2, 2, 2, 4, 8] (by decide)
  · exact of_ks 407 ![0, 0, 0, 0, 3, 4, 8] (by decide)
  · exact of_ks 408 ![0, 0, 0, 1, 3, 4, 8] (by decide)
  · exact of_ks 409 ![0, 0, 1, 1, 3, 4, 8] (by decide)
  · exact of_ks 410 ![0, 0, 2, 4, 4, 5, 7] (by decide)
  · exact of_ks 411 ![0, 1, 2, 4, 4, 5, 7] (by decide)
  · exact of_ks 412 ![0, 2, 2, 2, 2, 4, 8] (by decide)
  · exact of_ks 413 ![0, 0, 0, 2, 3, 4, 8] (by decide)
  · exact of_ks 414 ![0, 0, 1, 2, 3, 4, 8] (by decide)
  · exact of_ks 415 ![0, 0, 0, 3, 3, 6, 7] (by decide)

private theorem block_416_430 {n : ℕ} (h1 : 415 < n) (h2 : n ≤ 430) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 416 ![0, 0, 1, 3, 3, 6, 7] (by decide)
  · exact of_ks 417 ![0, 1, 1, 3, 3, 6, 7] (by decide)
  · exact of_ks 418 ![0, 3, 3, 4, 4, 6, 6] (by decide)
  · exact of_ks 419 ![0, 0, 2, 2, 3, 4, 8] (by decide)
  · exact of_ks 420 ![0, 0, 0, 3, 5, 5, 7] (by decide)
  · exact of_ks 421 ![0, 0, 0, 0, 4, 6, 7] (by decide)
  · exact of_ks 422 ![0, 0, 0, 1, 4, 6, 7] (by decide)
  · exact of_ks 423 ![0, 0, 1, 1, 4, 6, 7] (by decide)
  · exact of_ks 424 ![0, 0, 4, 4, 4, 6, 6] (by decide)
  · exact of_ks 425 ![0, 0, 5, 5, 5, 5, 5] (by decide)
  · exact of_ks 426 ![0, 0, 0, 3, 3, 4, 8] (by decide)
  · exact of_ks 427 ![0, 0, 0, 2, 4, 6, 7] (by decide)
  · exact of_ks 428 ![0, 0, 1, 2, 4, 6, 7] (by decide)
  · exact of_ks 429 ![0, 0, 0, 0, 0, 5, 8] (by decide)
  · exact of_ks 430 ![0, 0, 0, 0, 1, 5, 8] (by decide)

private theorem block_431_445 {n : ℕ} (h1 : 430 < n) (h2 : n ≤ 445) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 431 ![0, 0, 0, 1, 1, 5, 8] (by decide)
  · exact of_ks 432 ![0, 0, 0, 0, 4, 4, 8] (by decide)
  · exact of_ks 433 ![0, 0, 0, 1, 4, 4, 8] (by decide)
  · exact of_ks 434 ![0, 0, 1, 1, 4, 4, 8] (by decide)
  · exact of_ks 435 ![0, 0, 0, 0, 2, 5, 8] (by decide)
  · exact of_ks 436 ![0, 0, 0, 1, 2, 5, 8] (by decide)
  · exact of_ks 437 ![0, 0, 1, 1, 2, 5, 8] (by decide)
  · exact of_ks 438 ![0, 0, 0, 0, 6, 6, 6] (by decide)
  · exact of_ks 439 ![0, 0, 0, 1, 6, 6, 6] (by decide)
  · exact of_ks 440 ![0, 0, 0, 3, 4, 6, 7] (by decide)
  · exact of_ks 441 ![0, 0, 0, 2, 2, 5, 8] (by decide)
  · exact of_ks 442 ![0, 0, 1, 2, 2, 5, 8] (by decide)
  · exact of_ks 443 ![0, 1, 1, 2, 2, 5, 8] (by decide)
  · exact of_ks 444 ![0, 0, 0, 2, 6, 6, 6] (by decide)
  · exact of_ks 445 ![0, 0, 0, 4, 5, 5, 7] (by decide)

private theorem block_446_460 {n : ℕ} (h1 : 445 < n) (h2 : n ≤ 460) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 446 ![0, 0, 1, 4, 5, 5, 7] (by decide)
  · exact of_ks 447 ![0, 0, 2, 2, 2, 5, 8] (by decide)
  · exact of_ks 448 ![0, 0, 0, 0, 3, 5, 8] (by decide)
  · exact of_ks 449 ![0, 0, 0, 1, 3, 5, 8] (by decide)
  · exact of_ks 450 ![0, 0, 1, 1, 3, 5, 8] (by decide)
  · exact of_ks 451 ![0, 0, 0, 3, 4, 4, 8] (by decide)
  · exact of_ks 452 ![0, 0, 1, 3, 4, 4, 8] (by decide)
  · exact of_ks 453 ![0, 1, 1, 3, 4, 4, 8] (by decide)
  · exact of_ks 454 ![0, 0, 0, 2, 3, 5, 8] (by decide)
  · exact of_ks 455 ![0, 0, 1, 2, 3, 5, 8] (by decide)
  · exact of_ks 456 ![0, 1, 1, 2, 3, 5, 8] (by decide)
  · exact of_ks 457 ![0, 0, 0, 3, 6, 6, 6] (by decide)
  · exact of_ks 458 ![0, 0, 1, 3, 6, 6, 6] (by decide)
  · exact of_ks 459 ![0, 0, 3, 3, 4, 6, 7] (by decide)
  · exact of_ks 460 ![0, 0, 2, 2, 3, 5, 8] (by decide)

private theorem block_461_475 {n : ℕ} (h1 : 460 < n) (h2 : n ≤ 475) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 461 ![0, 1, 2, 2, 3, 5, 8] (by decide)
  · exact of_ks 462 ![0, 0, 0, 0, 0, 7, 7] (by decide)
  · exact of_ks 463 ![0, 0, 0, 0, 1, 7, 7] (by decide)
  · exact of_ks 464 ![0, 0, 0, 1, 1, 7, 7] (by decide)
  · exact of_ks 465 ![0, 0, 0, 4, 4, 6, 7] (by decide)
  · exact of_ks 466 ![0, 0, 1, 4, 4, 6, 7] (by decide)
  · exact of_ks 467 ![0, 0, 0, 3, 3, 5, 8] (by decide)
  · exact of_ks 468 ![0, 0, 0, 0, 2, 7, 7] (by decide)
  · exact of_ks 469 ![0, 0, 0, 1, 2, 7, 7] (by decide)
  · exact of_ks 470 ![0, 0, 1, 1, 2, 7, 7] (by decide)
  · exact of_ks 471 ![0, 0, 2, 4, 4, 6, 7] (by decide)
  · exact of_ks 472 ![0, 1, 2, 4, 4, 6, 7] (by decide)
  · exact of_ks 473 ![0, 0, 0, 0, 4, 5, 8] (by decide)
  · exact of_ks 474 ![0, 0, 0, 1, 4, 5, 8] (by decide)
  · exact of_ks 475 ![0, 0, 1, 1, 4, 5, 8] (by decide)

private theorem block_476_490 {n : ℕ} (h1 : 475 < n) (h2 : n ≤ 490) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 476 ![0, 0, 0, 4, 4, 4, 8] (by decide)
  · exact of_ks 477 ![0, 0, 1, 4, 4, 4, 8] (by decide)
  · exact of_ks 478 ![0, 1, 1, 4, 4, 4, 8] (by decide)
  · exact of_ks 479 ![0, 0, 0, 2, 4, 5, 8] (by decide)
  · exact of_ks 480 ![0, 0, 1, 2, 4, 5, 8] (by decide)
  · exact of_ks 481 ![0, 0, 0, 0, 3, 7, 7] (by decide)
  · exact of_ks 482 ![0, 0, 0, 1, 3, 7, 7] (by decide)
  · exact of_ks 483 ![0, 0, 1, 1, 3, 7, 7] (by decide)
  · exact of_ks 484 ![0, 0, 3, 4, 4, 6, 7] (by decide)
  · exact of_ks 485 ![0, 0, 2, 2, 4, 5, 8] (by decide)
  · exact of_ks 486 ![0, 0, 0, 5, 5, 5, 7] (by decide)
  · exact of_ks 487 ![0, 0, 0, 2, 3, 7, 7] (by decide)
  · exact of_ks 488 ![0, 0, 1, 2, 3, 7, 7] (by decide)
  · exact of_ks 489 ![0, 0, 0, 0, 0, 0, 9] (by decide)
  · exact of_ks 490 ![0, 0, 0, 0, 0, 1, 9] (by decide)

private theorem block_491_505 {n : ℕ} (h1 : 490 < n) (h2 : n ≤ 505) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 491 ![0, 0, 0, 0, 1, 1, 9] (by decide)
  · exact of_ks 492 ![0, 0, 0, 1, 1, 1, 9] (by decide)
  · exact of_ks 493 ![0, 0, 1, 1, 1, 1, 9] (by decide)
  · exact of_ks 494 ![0, 1, 1, 1, 1, 1, 9] (by decide)
  · exact of_ks 495 ![0, 0, 0, 0, 0, 2, 9] (by decide)
  · exact of_ks 496 ![0, 0, 0, 0, 1, 2, 9] (by decide)
  · exact of_ks 497 ![0, 0, 0, 1, 1, 2, 9] (by decide)
  · exact of_ks 498 ![0, 0, 1, 1, 1, 2, 9] (by decide)
  · exact of_ks 499 ![0, 1, 1, 1, 1, 2, 9] (by decide)
  · exact of_ks 500 ![0, 0, 0, 3, 3, 7, 7] (by decide)
  · exact of_ks 501 ![0, 0, 0, 0, 2, 2, 9] (by decide)
  · exact of_ks 502 ![0, 0, 0, 1, 2, 2, 9] (by decide)
  · exact of_ks 503 ![0, 0, 1, 1, 2, 2, 9] (by decide)
  · exact of_ks 504 ![0, 1, 1, 1, 2, 2, 9] (by decide)
  · exact of_ks 505 ![0, 0, 3, 5, 5, 5, 7] (by decide)

private theorem block_506_520 {n : ℕ} (h1 : 505 < n) (h2 : n ≤ 520) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 506 ![0, 0, 0, 0, 4, 7, 7] (by decide)
  · exact of_ks 507 ![0, 0, 0, 1, 4, 7, 7] (by decide)
  · exact of_ks 508 ![0, 0, 0, 0, 0, 3, 9] (by decide)
  · exact of_ks 509 ![0, 0, 0, 0, 1, 3, 9] (by decide)
  · exact of_ks 510 ![0, 0, 0, 1, 1, 3, 9] (by decide)
  · exact of_ks 511 ![0, 0, 1, 1, 1, 3, 9] (by decide)
  · exact of_ks 512 ![0, 0, 0, 2, 4, 7, 7] (by decide)
  · exact of_ks 513 ![0, 0, 1, 2, 4, 7, 7] (by decide)
  · exact of_ks 514 ![0, 0, 0, 0, 2, 3, 9] (by decide)
  · exact of_ks 515 ![0, 0, 0, 1, 2, 3, 9] (by decide)
  · exact of_ks 516 ![0, 0, 1, 1, 2, 3, 9] (by decide)
  · exact of_ks 517 ![0, 0, 0, 4, 4, 5, 8] (by decide)
  · exact of_ks 518 ![0, 0, 1, 4, 4, 5, 8] (by decide)
  · exact of_ks 519 ![0, 0, 3, 3, 3, 7, 7] (by decide)
  · exact of_ks 520 ![0, 0, 0, 2, 2, 3, 9] (by decide)

private theorem block_521_535 {n : ℕ} (h1 : 520 < n) (h2 : n ≤ 535) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 521 ![0, 0, 1, 2, 2, 3, 9] (by decide)
  · exact of_ks 522 ![0, 1, 1, 2, 2, 3, 9] (by decide)
  · exact of_ks 523 ![0, 0, 0, 0, 6, 6, 7] (by decide)
  · exact of_ks 524 ![0, 0, 0, 1, 6, 6, 7] (by decide)
  · exact of_ks 525 ![0, 0, 0, 3, 4, 7, 7] (by decide)
  · exact of_ks 526 ![0, 0, 1, 3, 4, 7, 7] (by decide)
  · exact of_ks 527 ![0, 0, 0, 0, 3, 3, 9] (by decide)
  · exact of_ks 528 ![0, 0, 0, 1, 3, 3, 9] (by decide)
  · exact of_ks 529 ![0, 0, 0, 2, 6, 6, 7] (by decide)
  · exact of_ks 530 ![0, 0, 1, 2, 6, 6, 7] (by decide)
  · exact of_ks 531 ![0, 0, 2, 3, 4, 7, 7] (by decide)
  · exact of_ks 532 ![0, 1, 2, 3, 4, 7, 7] (by decide)
  · exact of_ks 533 ![0, 0, 0, 0, 0, 4, 9] (by decide)
  · exact of_ks 534 ![0, 0, 0, 0, 1, 4, 9] (by decide)
  · exact of_ks 535 ![0, 0, 0, 1, 1, 4, 9] (by decide)

private theorem block_536_550 {n : ℕ} (h1 : 535 < n) (h2 : n ≤ 550) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 536 ![0, 0, 1, 1, 1, 4, 9] (by decide)
  · exact of_ks 537 ![0, 1, 1, 1, 1, 4, 9] (by decide)
  · exact of_ks 538 ![0, 3, 3, 3, 3, 7, 7] (by decide)
  · exact of_ks 539 ![0, 0, 0, 0, 2, 4, 9] (by decide)
  · exact of_ks 540 ![0, 0, 0, 1, 2, 4, 9] (by decide)
  · exact of_ks 541 ![0, 0, 1, 1, 2, 4, 9] (by decide)
  · exact of_ks 542 ![0, 0, 0, 3, 6, 6, 7] (by decide)
  · exact of_ks 543 ![0, 0, 1, 3, 6, 6, 7] (by decide)
  · exact of_ks 544 ![0, 0, 3, 3, 4, 7, 7] (by decide)
  · exact of_ks 545 ![0, 0, 0, 2, 2, 4, 9] (by decide)
  · exact of_ks 546 ![0, 0, 0, 3, 3, 3, 9] (by decide)
  · exact of_ks 547 ![0, 0, 0, 0, 5, 7, 7] (by decide)
  · exact of_ks 548 ![0, 0, 0, 1, 5, 7, 7] (by decide)
  · exact of_ks 549 ![0, 0, 1, 1, 5, 7, 7] (by decide)
  · exact of_ks 550 ![0, 0, 0, 4, 4, 7, 7] (by decide)

private theorem block_551_565 {n : ℕ} (h1 : 550 < n) (h2 : n ≤ 565) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 551 ![0, 0, 1, 4, 4, 7, 7] (by decide)
  · exact of_ks 552 ![0, 0, 0, 0, 3, 4, 9] (by decide)
  · exact of_ks 553 ![0, 0, 0, 1, 3, 4, 9] (by decide)
  · exact of_ks 554 ![0, 0, 1, 1, 3, 4, 9] (by decide)
  · exact of_ks 555 ![0, 1, 1, 1, 3, 4, 9] (by decide)
  · exact of_ks 556 ![0, 0, 2, 4, 4, 7, 7] (by decide)
  · exact of_ks 557 ![0, 1, 2, 4, 4, 7, 7] (by decide)
  · exact of_ks 558 ![0, 0, 0, 2, 3, 4, 9] (by decide)
  · exact of_ks 559 ![0, 0, 1, 2, 3, 4, 9] (by decide)
  · exact of_ks 560 ![0, 1, 1, 2, 3, 4, 9] (by decide)
  · exact of_ks 561 ![0, 0, 3, 3, 6, 6, 7] (by decide)
  · exact of_ks 562 ![0, 1, 3, 3, 6, 6, 7] (by decide)
  · exact of_ks 563 ![0, 3, 3, 3, 4, 7, 7] (by decide)
  · exact of_ks 564 ![0, 0, 2, 2, 3, 4, 9] (by decide)
  · exact of_ks 565 ![0, 0, 3, 3, 3, 3, 9] (by decide)

private theorem block_566_580 {n : ℕ} (h1 : 565 < n) (h2 : n ≤ 580) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 566 ![0, 0, 0, 3, 5, 7, 7] (by decide)
  · exact of_ks 567 ![0, 0, 0, 4, 6, 6, 7] (by decide)
  · exact of_ks 568 ![0, 0, 1, 4, 6, 6, 7] (by decide)
  · exact of_ks 569 ![0, 0, 3, 4, 4, 7, 7] (by decide)
  · exact of_ks 570 ![0, 1, 3, 4, 4, 7, 7] (by decide)
  · exact of_ks 571 ![0, 0, 0, 3, 3, 4, 9] (by decide)
  · exact of_ks 572 ![0, 0, 1, 3, 3, 4, 9] (by decide)
  · exact of_ks 573 ![0, 0, 2, 4, 6, 6, 7] (by decide)
  · exact of_ks 574 ![0, 0, 0, 0, 0, 5, 9] (by decide)
  · exact of_ks 575 ![0, 0, 0, 0, 0, 7, 8] (by decide)
  · exact of_ks 576 ![0, 0, 0, 0, 1, 7, 8] (by decide)
  · exact of_ks 577 ![0, 0, 0, 0, 4, 4, 9] (by decide)
  · exact of_ks 578 ![0, 0, 0, 1, 4, 4, 9] (by decide)
  · exact of_ks 579 ![0, 0, 1, 1, 4, 4, 9] (by decide)
  · exact of_ks 580 ![0, 0, 0, 0, 2, 5, 9] (by decide)

private theorem block_581_595 {n : ℕ} (h1 : 580 < n) (h2 : n ≤ 595) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 581 ![0, 0, 0, 0, 2, 7, 8] (by decide)
  · exact of_ks 582 ![0, 0, 0, 1, 2, 7, 8] (by decide)
  · exact of_ks 583 ![0, 0, 0, 2, 4, 4, 9] (by decide)
  · exact of_ks 584 ![0, 0, 0, 6, 6, 6, 6] (by decide)
  · exact of_ks 585 ![0, 0, 1, 6, 6, 6, 6] (by decide)
  · exact of_ks 586 ![0, 0, 0, 2, 2, 5, 9] (by decide)
  · exact of_ks 587 ![0, 0, 0, 2, 2, 7, 8] (by decide)
  · exact of_ks 588 ![0, 0, 1, 2, 2, 7, 8] (by decide)
  · exact of_ks 589 ![0, 0, 2, 2, 4, 4, 9] (by decide)
  · exact of_ks 590 ![0, 0, 2, 6, 6, 6, 6] (by decide)
  · exact of_ks 591 ![0, 0, 0, 4, 5, 7, 7] (by decide)
  · exact of_ks 592 ![0, 0, 1, 4, 5, 7, 7] (by decide)
  · exact of_ks 593 ![0, 0, 0, 0, 3, 5, 9] (by decide)
  · exact of_ks 594 ![0, 0, 0, 0, 3, 7, 8] (by decide)
  · exact of_ks 595 ![0, 0, 0, 1, 3, 7, 8] (by decide)

private theorem block_596_600 {n : ℕ} (h1 : 595 < n) (h2 : n ≤ 600) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact of_ks 596 ![0, 0, 0, 3, 4, 4, 9] (by decide)
  · exact of_ks 597 ![0, 0, 1, 3, 4, 4, 9] (by decide)
  · exact of_ks 598 ![0, 1, 1, 3, 4, 4, 9] (by decide)
  · exact of_ks 599 ![0, 0, 0, 2, 3, 5, 9] (by decide)
  · exact of_ks 600 ![0, 0, 0, 2, 3, 7, 8] (by decide)

private theorem mid {n : ℕ} (h1 : 250 < n) (h2 : n ≤ 600) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  rcases Nat.lt_or_ge 265 n with hgt0 | hle0
  · have hlo := hgt0
    rcases Nat.lt_or_ge 280 n with hgt1 | hle1
    · have hlo := hgt1
      rcases Nat.lt_or_ge 295 n with hgt2 | hle2
      · have hlo := hgt2
        rcases Nat.lt_or_ge 310 n with hgt3 | hle3
        · have hlo := hgt3
          rcases Nat.lt_or_ge 325 n with hgt4 | hle4
          · have hlo := hgt4
            rcases Nat.lt_or_ge 340 n with hgt5 | hle5
            · have hlo := hgt5
              rcases Nat.lt_or_ge 355 n with hgt6 | hle6
              · have hlo := hgt6
                rcases Nat.lt_or_ge 370 n with hgt7 | hle7
                · have hlo := hgt7
                  rcases Nat.lt_or_ge 385 n with hgt8 | hle8
                  · have hlo := hgt8
                    rcases Nat.lt_or_ge 400 n with hgt9 | hle9
                    · have hlo := hgt9
                      rcases Nat.lt_or_ge 415 n with hgt10 | hle10
                      · have hlo := hgt10
                        rcases Nat.lt_or_ge 430 n with hgt11 | hle11
                        · have hlo := hgt11
                          rcases Nat.lt_or_ge 445 n with hgt12 | hle12
                          · have hlo := hgt12
                            rcases Nat.lt_or_ge 460 n with hgt13 | hle13
                            · have hlo := hgt13
                              rcases Nat.lt_or_ge 475 n with hgt14 | hle14
                              · have hlo := hgt14
                                rcases Nat.lt_or_ge 490 n with hgt15 | hle15
                                · have hlo := hgt15
                                  rcases Nat.lt_or_ge 505 n with hgt16 | hle16
                                  · have hlo := hgt16
                                    rcases Nat.lt_or_ge 520 n with hgt17 | hle17
                                    · have hlo := hgt17
                                      rcases Nat.lt_or_ge 535 n with hgt18 | hle18
                                      · have hlo := hgt18
                                        rcases Nat.lt_or_ge 550 n with hgt19 | hle19
                                        · have hlo := hgt19
                                          rcases Nat.lt_or_ge 565 n with hgt20 | hle20
                                          · have hlo := hgt20
                                            rcases Nat.lt_or_ge 580 n with hgt21 | hle21
                                            · have hlo := hgt21
                                              rcases Nat.lt_or_ge 595 n with hgt22 | hle22
                                              · have hlo := hgt22
                                                exact block_596_600 hlo h2
                                              · exact block_581_595 hlo hle22
                                            · exact block_566_580 hlo hle21
                                          · exact block_551_565 hlo hle20
                                        · exact block_536_550 hlo hle19
                                      · exact block_521_535 hlo hle18
                                    · exact block_506_520 hlo hle17
                                  · exact block_491_505 hlo hle16
                                · exact block_476_490 hlo hle15
                              · exact block_461_475 hlo hle14
                            · exact block_446_460 hlo hle13
                          · exact block_431_445 hlo hle12
                        · exact block_416_430 hlo hle11
                      · exact block_401_415 hlo hle10
                    · exact block_386_400 hlo hle9
                  · exact block_371_385 hlo hle8
                · exact block_356_370 hlo hle7
              · exact block_341_355 hlo hle6
            · exact block_326_340 hlo hle5
          · exact block_311_325 hlo hle4
        · exact block_296_310 hlo hle3
      · exact block_281_295 hlo hle2
    · exact block_266_280 hlo hle1
  · exact block_251_265 h1 hle0

/-- Every integer n with 600 < n ≤ 2000 is a sum of seven octahedral numbers. -/
def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 2000 → ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

/-- Every integer n > 2000 is a sum of seven octahedral numbers. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

theorem main : H1 → H2 → OMA.R_oeis_a282349_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 600 n with hgt | hle
  · rcases Nat.lt_or_ge 2000 n with hgt2 | hle2
    · exact h2 n hgt2
    · exact h1 n hgt hle2
  · exact mid hn hle

end OMA.R_oeis_a282349_R1_H2_R1
