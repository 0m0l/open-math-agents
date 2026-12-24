import OMAReductions.R_oeis_a157996_R1_H1_R1_H2_R1

-- Credit: @Stewasev

theorem OMA.solution : OMA.R_oeis_a157996_R1_H1_R1_H2_R1.H1 := by
  intro q hq1 hq2 hq
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with rfl | h
    · omega
    · exact h
  by_cases h_473 : q ≤ 473
  ·
    by_cases h_435 : q ≤ 435
    ·
      by_cases h_417 : q ≤ 417
      ·
        by_cases h_407 : q ≤ 407
        ·
          rcases (show q = 401 ∨ q = 403 ∨ q = 405 ∨ q = 407 by omega) with rfl | rfl | rfl | rfl
          · exact ⟨3, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
        ·
          rcases (show q = 409 ∨ q = 411 ∨ q = 413 ∨ q = 415 ∨ q = 417 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
      ·
        by_cases h_425 : q ≤ 425
        ·
          rcases (show q = 419 ∨ q = 421 ∨ q = 423 ∨ q = 425 by omega) with rfl | rfl | rfl | rfl
          · exact ⟨17, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨11, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
        ·
          rcases (show q = 427 ∨ q = 429 ∨ q = 431 ∨ q = 433 ∨ q = 435 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨11, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨11, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
    ·
      by_cases h_453 : q ≤ 453
      ·
        by_cases h_443 : q ≤ 443
        ·
          rcases (show q = 437 ∨ q = 439 ∨ q = 441 ∨ q = 443 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact ⟨5, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact ⟨3, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
        ·
          rcases (show q = 445 ∨ q = 447 ∨ q = 449 ∨ q = 451 ∨ q = 453 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨5, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
      ·
        by_cases h_463 : q ≤ 463
        ·
          rcases (show q = 455 ∨ q = 457 ∨ q = 459 ∨ q = 461 ∨ q = 463 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact ⟨7, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact ⟨3, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨5, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
        ·
          rcases (show q = 465 ∨ q = 467 ∨ q = 469 ∨ q = 471 ∨ q = 473 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact ⟨3, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
  ·
    by_cases h_511 : q ≤ 511
    ·
      by_cases h_491 : q ≤ 491
      ·
        by_cases h_481 : q ≤ 481
        ·
          rcases (show q = 475 ∨ q = 477 ∨ q = 479 ∨ q = 481 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨11, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
        ·
          rcases (show q = 483 ∨ q = 485 ∨ q = 487 ∨ q = 489 ∨ q = 491 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨7, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact ⟨3, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
      ·
        by_cases h_501 : q ≤ 501
        ·
          rcases (show q = 493 ∨ q = 495 ∨ q = 497 ∨ q = 499 ∨ q = 501 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨7, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
        ·
          rcases (show q = 503 ∨ q = 505 ∨ q = 507 ∨ q = 509 ∨ q = 511 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨5, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
    ·
      by_cases h_529 : q ≤ 529
      ·
        by_cases h_519 : q ≤ 519
        ·
          rcases (show q = 513 ∨ q = 515 ∨ q = 517 ∨ q = 519 by omega) with rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
        ·
          rcases (show q = 521 ∨ q = 523 ∨ q = 525 ∨ q = 527 ∨ q = 529 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨11, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact ⟨13, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
      ·
        by_cases h_539 : q ≤ 539
        ·
          rcases (show q = 531 ∨ q = 533 ∨ q = 535 ∨ q = 537 ∨ q = 539 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
        ·
          rcases (show q = 541 ∨ q = 543 ∨ q = 545 ∨ q = 547 ∨ q = 549 by omega) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨17, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
          · exact absurd hq (by norm_num)
          · exact ⟨5, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
          · exact absurd hq (by norm_num)
