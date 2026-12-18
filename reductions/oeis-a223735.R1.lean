import OMAStatements.S_oeis_a223735

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a223735

private def isExcPos (m : ℕ) : Bool :=
  m == 1 || m == 2 || m == 5 || m == 10 || m == 13 ||
    m == 25 || m == 37 || m == 58 || m == 85 || m == 130

private def isBadPos (m : ℕ) : Bool :=
  0 < m && (m % 8 == 0 || m % 8 == 4 || m % 8 == 7 || isExcPos m)

private lemma mod8_obstruction :
    ∀ x y z : Fin 8,
      ¬(x.1 % 2 = 0 ∧ y.1 % 2 = 0 ∧ z.1 % 2 = 0) →
      let r := (x.1 ^ 2 + y.1 ^ 2 + z.1 ^ 2) % 8
      r ≠ 0 ∧ r ≠ 4 ∧ r ≠ 7 := by
  decide

private lemma propP_of_mod8 (m : ℕ) (hm0 : 0 < m) (hm : m % 8 = 0 ∨ m % 8 = 4 ∨ m % 8 = 7) :
    P m := by
  refine ⟨hm0, ?_⟩
  rintro ⟨x, y, z, _, _, _, hgcd, hsum⟩
  by_cases hev : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0
  · obtain ⟨hx, hy, hz⟩ := hev
    have h2 : 2 ∣ Nat.gcd (Nat.gcd x y) z :=
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy))
        (Nat.dvd_of_mod_eq_zero hz)
    rw [hgcd] at h2
    omega
  · have hmod := mod8_obstruction ⟨x % 8, Nat.mod_lt _ (by decide)⟩
      ⟨y % 8, Nat.mod_lt _ (by decide)⟩ ⟨z % 8, Nat.mod_lt _ (by decide)⟩ (by
        intro h
        dsimp only at h
        exact hev ⟨by omega, by omega, by omega⟩)
    have hr : ((x % 8) ^ 2 + (y % 8) ^ 2 + (z % 8) ^ 2) % 8 = m % 8 := by
      rw [← hsum]
      simp [Nat.add_mod, Nat.pow_mod]
    dsimp only at hmod
    rw [hr] at hmod
    rcases hm with h | h | h <;> omega

private def hasOrdBoundedRep (m : ℕ) : Bool :=
  (List.range 12).any fun x =>
    0 < x &&
    (List.range 12).any fun y =>
      x ≤ y &&
      (List.range 12).any fun z =>
        y ≤ z && (x * x + y * y + z * z == m) && (Nat.gcd (Nat.gcd x y) z == 1)

private lemma no_ord_rep_list :
    ([1, 2, 5, 10, 13, 25, 37, 58, 85, 130] : List ℕ).all (fun m => !hasOrdBoundedRep m) = true := by
  decide

private lemma propP_of_isExcPos (m : ℕ) (hexc : isExcPos m = true) :
    P m := by
  have hmem : m ∈ ([1, 2, 5, 10, 13, 25, 37, 58, 85, 130] : List ℕ) := by
    unfold isExcPos at hexc
    simp only [Bool.or_eq_true, beq_iff_eq] at hexc
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hexc with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hm_bounds : 0 < m ∧ m ≤ 130 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h <;> omega
  refine ⟨hm_bounds.1, ?_⟩
  rintro ⟨x, y, z, hx0, hxy, hyz, hgcd, hsum⟩
  have hz12 : z < 12 := by nlinarith
  have hy12 : y < 12 := by omega
  have hx12 : x < 12 := by omega
  have htrue : hasOrdBoundedRep m = true := by
    unfold hasOrdBoundedRep
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨x, hx12, hx0, y, hy12, hxy, z, hz12, ⟨⟨hyz, by nlinarith⟩, hgcd⟩⟩
  have hall := List.all_eq_true.mp no_ord_rep_list m hmem
  rw [htrue] at hall
  contradiction

private def smallOrdWit (k : ℕ) : ℕ × ℕ × ℕ :=
  if k < 74 then
    if k < 45 then
      if k < 29 then
        if k < 18 then
          if k < 17 then
            if k = 9 then (1, 2, 2) else (0, 0, 0)
          else
            if k = 17 then (2, 2, 3) else (0, 0, 0)
        else
          if k < 21 then
            if k = 18 then (1, 1, 4) else (0, 0, 0)
          else
            if k < 26 then
              if k = 21 then (1, 2, 4) else (0, 0, 0)
            else
              if k = 26 then (1, 3, 4) else (0, 0, 0)
      else
        if k < 34 then
          if k < 33 then
            if k = 29 then (2, 3, 4) else (0, 0, 0)
          else
            if k = 33 then (1, 4, 4) else (0, 0, 0)
        else
          if k < 41 then
            if k = 34 then (3, 3, 4) else (0, 0, 0)
          else
            if k < 42 then
              if k = 41 then (1, 2, 6) else (0, 0, 0)
            else
              if k = 42 then (1, 4, 5) else (0, 0, 0)
    else
      if k < 61 then
        if k < 50 then
          if k < 49 then
            if k = 45 then (2, 4, 5) else (0, 0, 0)
          else
            if k = 49 then (2, 3, 6) else (0, 0, 0)
        else
          if k < 53 then
            if k = 50 then (3, 4, 5) else (0, 0, 0)
          else
            if k < 57 then
              if k = 53 then (1, 4, 6) else (0, 0, 0)
            else
              if k = 57 then (2, 2, 7) else (0, 0, 0)
      else
        if k < 66 then
          if k < 65 then
            if k = 61 then (3, 4, 6) else (0, 0, 0)
          else
            if k = 65 then (2, 5, 6) else (0, 0, 0)
        else
          if k < 69 then
            if k = 66 then (1, 1, 8) else (0, 0, 0)
          else
            if k < 73 then
              if k = 69 then (1, 2, 8) else (0, 0, 0)
            else
              if k = 73 then (1, 6, 6) else (0, 0, 0)
  else
    if k < 105 then
      if k < 90 then
        if k < 81 then
          if k < 77 then
            if k = 74 then (1, 3, 8) else (0, 0, 0)
          else
            if k = 77 then (2, 3, 8) else (0, 0, 0)
        else
          if k < 82 then
            if k = 81 then (1, 4, 8) else (0, 0, 0)
          else
            if k < 89 then
              if k = 82 then (3, 3, 8) else (0, 0, 0)
            else
              if k = 89 then (2, 2, 9) else (0, 0, 0)
      else
        if k < 97 then
          if k < 93 then
            if k = 90 then (1, 5, 8) else (0, 0, 0)
          else
            if k = 93 then (2, 5, 8) else (0, 0, 0)
        else
          if k < 98 then
            if k = 97 then (5, 6, 6) else (0, 0, 0)
          else
            if k < 101 then
              if k = 98 then (1, 4, 9) else (0, 0, 0)
            else
              if k = 101 then (1, 6, 8) else (0, 0, 0)
    else
      if k < 117 then
        if k < 109 then
          if k < 106 then
            if k = 105 then (1, 2, 10) else (0, 0, 0)
          else
            if k = 106 then (3, 4, 9) else (0, 0, 0)
        else
          if k < 113 then
            if k = 109 then (3, 6, 8) else (0, 0, 0)
          else
            if k < 114 then
              if k = 113 then (2, 3, 10) else (0, 0, 0)
            else
              if k = 114 then (1, 7, 8) else (0, 0, 0)
      else
        if k < 122 then
          if k < 121 then
            if k = 117 then (1, 4, 10) else (0, 0, 0)
          else
            if k = 121 then (2, 6, 9) else (0, 0, 0)
        else
          if k < 125 then
            if k = 122 then (3, 7, 8) else (0, 0, 0)
          else
            if k < 129 then
              if k = 125 then (3, 4, 10) else (0, 0, 0)
            else
              if k = 129 then (1, 8, 8) else (0, 0, 0)

private def validSmallOrdWit (m : ℕ) : Bool :=
  let (x, y, z) := smallOrdWit m
  0 < x && x ≤ y && y ≤ z && (Nat.gcd (Nat.gcd x y) z == 1) && (x ^ 2 + y ^ 2 + z ^ 2 == m)

private lemma validSmallOrdWit_ok :
    ∀ m : Fin 131,
      (m.1 % 8 == 1 || m.1 % 8 == 2 || m.1 % 8 == 5) = true →
      isExcPos m.1 = false →
      validSmallOrdWit m.1 = true := by
  decide

private lemma not_propP_small_125 (m : ℕ) (hm : m ≤ 130)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) (hexc : isExcPos m = false) :
    ¬P m := by
  have hmod' : (m % 8 == 1 || m % 8 == 2 || m % 8 == 5) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hmod with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hv := validSmallOrdWit_ok ⟨m, by omega⟩ hmod' hexc
  unfold validSmallOrdWit at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  intro hp
  exact hp.2 ⟨(smallOrdWit m).1, (smallOrdWit m).2.1, (smallOrdWit m).2.2,
    hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2⟩

private lemma propP_iff_isBadPos
    (h₁ : ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → ¬P m)
    (h₂ : ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → ¬P m)
    (m : ℕ) :
    P m ↔ isBadPos m = true := by
  constructor
  · intro hp
    unfold isBadPos
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    refine ⟨hp.1, ?_⟩
    by_cases hmod : m % 8 = 0 ∨ m % 8 = 4 ∨ m % 8 = 7
    · rcases hmod with h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · right
      cases he : isExcPos m
      · exfalso
        have hrem : (m % 8 = 3 ∨ m % 8 = 6) ∨ (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) := by omega
        rcases hrem with h36 | h125
        · exact h₁ m h36 hp
        · by_cases hm130 : m ≤ 130
          · exact not_propP_small_125 m hm130 h125 he hp
          · exact h₂ m (by omega) h125 hp
      · rfl
  · intro hb
    unfold isBadPos at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hb
    obtain ⟨hm0, hcases⟩ := hb
    rcases hcases with ((h0 | h4) | h7) | hexc
    · exact propP_of_mod8 m hm0 (Or.inl h0)
    · exact propP_of_mod8 m hm0 (Or.inr (Or.inl h4))
    · exact propP_of_mod8 m hm0 (Or.inr (Or.inr h7))
    · exact propP_of_isExcPos m hexc

private def initSeq (k : ℕ) : ℕ :=
  if k < 30 then
    if k < 15 then
      if k < 7 then
        if k < 3 then
          if k < 1 then
            if k = 0 then 1 else 0
          else
            if k < 2 then
              if k = 1 then 2 else 0
            else
              if k = 2 then 4 else 0
        else
          if k < 5 then
            if k < 4 then
              if k = 3 then 5 else 0
            else
              if k = 4 then 7 else 0
          else
            if k < 6 then
              if k = 5 then 8 else 0
            else
              if k = 6 then 10 else 0
      else
        if k < 11 then
          if k < 9 then
            if k < 8 then
              if k = 7 then 12 else 0
            else
              if k = 8 then 13 else 0
          else
            if k < 10 then
              if k = 9 then 15 else 0
            else
              if k = 10 then 16 else 0
        else
          if k < 13 then
            if k < 12 then
              if k = 11 then 20 else 0
            else
              if k = 12 then 23 else 0
          else
            if k < 14 then
              if k = 13 then 24 else 0
            else
              if k = 14 then 25 else 0
    else
      if k < 22 then
        if k < 18 then
          if k < 16 then
            if k = 15 then 28 else 0
          else
            if k < 17 then
              if k = 16 then 31 else 0
            else
              if k = 17 then 32 else 0
        else
          if k < 20 then
            if k < 19 then
              if k = 18 then 36 else 0
            else
              if k = 19 then 37 else 0
          else
            if k < 21 then
              if k = 20 then 39 else 0
            else
              if k = 21 then 40 else 0
      else
        if k < 26 then
          if k < 24 then
            if k < 23 then
              if k = 22 then 44 else 0
            else
              if k = 23 then 47 else 0
          else
            if k < 25 then
              if k = 24 then 48 else 0
            else
              if k = 25 then 52 else 0
        else
          if k < 28 then
            if k < 27 then
              if k = 26 then 55 else 0
            else
              if k = 27 then 56 else 0
          else
            if k < 29 then
              if k = 28 then 58 else 0
            else
              if k = 29 then 60 else 0
  else
    if k < 45 then
      if k < 37 then
        if k < 33 then
          if k < 31 then
            if k = 30 then 63 else 0
          else
            if k < 32 then
              if k = 31 then 64 else 0
            else
              if k = 32 then 68 else 0
        else
          if k < 35 then
            if k < 34 then
              if k = 33 then 71 else 0
            else
              if k = 34 then 72 else 0
          else
            if k < 36 then
              if k = 35 then 76 else 0
            else
              if k = 36 then 79 else 0
      else
        if k < 41 then
          if k < 39 then
            if k < 38 then
              if k = 37 then 80 else 0
            else
              if k = 38 then 84 else 0
          else
            if k < 40 then
              if k = 39 then 85 else 0
            else
              if k = 40 then 87 else 0
        else
          if k < 43 then
            if k < 42 then
              if k = 41 then 88 else 0
            else
              if k = 42 then 92 else 0
          else
            if k < 44 then
              if k = 43 then 95 else 0
            else
              if k = 44 then 96 else 0
    else
      if k < 52 then
        if k < 48 then
          if k < 46 then
            if k = 45 then 100 else 0
          else
            if k < 47 then
              if k = 46 then 103 else 0
            else
              if k = 47 then 104 else 0
        else
          if k < 50 then
            if k < 49 then
              if k = 48 then 108 else 0
            else
              if k = 49 then 111 else 0
          else
            if k < 51 then
              if k = 50 then 112 else 0
            else
              if k = 51 then 116 else 0
      else
        if k < 56 then
          if k < 54 then
            if k < 53 then
              if k = 52 then 119 else 0
            else
              if k = 53 then 120 else 0
          else
            if k < 55 then
              if k = 54 then 124 else 0
            else
              if k = 55 then 127 else 0
        else
          if k < 58 then
            if k < 57 then
              if k = 56 then 128 else 0
            else
              if k = 57 then 130 else 0
          else
            if k < 59 then
              if k = 58 then 132 else 0
            else
              if k = 59 then 135 else 0

private def initInv (k : ℕ) : ℕ :=
  if k < 63 then
    if k < 28 then
      if k < 12 then
        if k < 5 then
          if k < 2 then
            if k = 1 then 0 else 0
          else
            if k < 4 then
              if k = 2 then 1 else 0
            else
              if k = 4 then 2 else 0
        else
          if k < 8 then
            if k < 7 then
              if k = 5 then 3 else 0
            else
              if k = 7 then 4 else 0
          else
            if k < 10 then
              if k = 8 then 5 else 0
            else
              if k = 10 then 6 else 0
      else
        if k < 20 then
          if k < 15 then
            if k < 13 then
              if k = 12 then 7 else 0
            else
              if k = 13 then 8 else 0
          else
            if k < 16 then
              if k = 15 then 9 else 0
            else
              if k = 16 then 10 else 0
        else
          if k < 24 then
            if k < 23 then
              if k = 20 then 11 else 0
            else
              if k = 23 then 12 else 0
          else
            if k < 25 then
              if k = 24 then 13 else 0
            else
              if k = 25 then 14 else 0
    else
      if k < 44 then
        if k < 36 then
          if k < 31 then
            if k = 28 then 15 else 0
          else
            if k < 32 then
              if k = 31 then 16 else 0
            else
              if k = 32 then 17 else 0
        else
          if k < 39 then
            if k < 37 then
              if k = 36 then 18 else 0
            else
              if k = 37 then 19 else 0
          else
            if k < 40 then
              if k = 39 then 20 else 0
            else
              if k = 40 then 21 else 0
      else
        if k < 55 then
          if k < 48 then
            if k < 47 then
              if k = 44 then 22 else 0
            else
              if k = 47 then 23 else 0
          else
            if k < 52 then
              if k = 48 then 24 else 0
            else
              if k = 52 then 25 else 0
        else
          if k < 58 then
            if k < 56 then
              if k = 55 then 26 else 0
            else
              if k = 56 then 27 else 0
          else
            if k < 60 then
              if k = 58 then 28 else 0
            else
              if k = 60 then 29 else 0
  else
    if k < 100 then
      if k < 80 then
        if k < 71 then
          if k < 64 then
            if k = 63 then 30 else 0
          else
            if k < 68 then
              if k = 64 then 31 else 0
            else
              if k = 68 then 32 else 0
        else
          if k < 76 then
            if k < 72 then
              if k = 71 then 33 else 0
            else
              if k = 72 then 34 else 0
          else
            if k < 79 then
              if k = 76 then 35 else 0
            else
              if k = 79 then 36 else 0
      else
        if k < 88 then
          if k < 85 then
            if k < 84 then
              if k = 80 then 37 else 0
            else
              if k = 84 then 38 else 0
          else
            if k < 87 then
              if k = 85 then 39 else 0
            else
              if k = 87 then 40 else 0
        else
          if k < 95 then
            if k < 92 then
              if k = 88 then 41 else 0
            else
              if k = 92 then 42 else 0
          else
            if k < 96 then
              if k = 95 then 43 else 0
            else
              if k = 96 then 44 else 0
    else
      if k < 119 then
        if k < 108 then
          if k < 103 then
            if k = 100 then 45 else 0
          else
            if k < 104 then
              if k = 103 then 46 else 0
            else
              if k = 104 then 47 else 0
        else
          if k < 112 then
            if k < 111 then
              if k = 108 then 48 else 0
            else
              if k = 111 then 49 else 0
          else
            if k < 116 then
              if k = 112 then 50 else 0
            else
              if k = 116 then 51 else 0
      else
        if k < 128 then
          if k < 124 then
            if k < 120 then
              if k = 119 then 52 else 0
            else
              if k = 120 then 53 else 0
          else
            if k < 127 then
              if k = 124 then 54 else 0
            else
              if k = 127 then 55 else 0
        else
          if k < 132 then
            if k < 130 then
              if k = 128 then 56 else 0
            else
              if k = 130 then 57 else 0
          else
            if k < 135 then
              if k = 132 then 58 else 0
            else
              if k = 135 then 59 else 0

private def mod3Off : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | _ => 7

private def enumSeq (k : ℕ) : ℕ :=
  if k < 60 then initSeq k
  else 136 + 8 * ((k - 60) / 3) + mod3Off ((k - 60) % 3)

private lemma initSeq_strict_step :
    ∀ k : Fin 59, initSeq k.1 < initSeq (k.1 + 1) := by
  decide

private lemma mod3Off_lt_succ (r : ℕ) (hr : r < 2) : mod3Off r < mod3Off (r + 1) := by
  interval_cases r <;> decide

private lemma enumSeq_step_lt (k : ℕ) : enumSeq k < enumSeq (k + 1) := by
  by_cases hk : k < 59
  · unfold enumSeq
    rw [if_pos (by omega), if_pos (by omega)]
    exact initSeq_strict_step ⟨k, hk⟩
  · by_cases hk59 : k = 59
    · subst hk59
      decide
    · unfold enumSeq
      rw [if_neg (by omega), if_neg (by omega)]
      set u := k - 60
      have hu1 : k + 1 - 60 = u + 1 := by omega
      rw [hu1]
      have hur : u % 3 < 3 := Nat.mod_lt _ (by decide)
      by_cases hr2 : u % 3 < 2
      · rw [show (u + 1) / 3 = u / 3 by omega, show (u + 1) % 3 = u % 3 + 1 by omega]
        have := mod3Off_lt_succ (u % 3) hr2
        omega
      · rw [show (u + 1) / 3 = u / 3 + 1 by omega, show (u + 1) % 3 = 0 by omega,
            show u % 3 = 2 by omega]
        change 136 + 8 * (u / 3) + 7 < 136 + 8 * (u / 3 + 1) + 0
        omega

private lemma enumSeq_strictMono : StrictMono enumSeq :=
  strictMono_nat_of_lt_succ enumSeq_step_lt

private lemma initSeq_isBad : ∀ k : Fin 60, isBadPos (initSeq k.1) = true := by
  decide

private lemma enumSeq_isBad (k : ℕ) : isBadPos (enumSeq k) = true := by
  by_cases hk : k < 60
  · unfold enumSeq
    rw [if_pos hk]
    exact initSeq_isBad ⟨k, hk⟩
  · unfold enumSeq
    rw [if_neg hk]
    set u := k - 60
    set v := 136 + 8 * (u / 3) + mod3Off (u % 3)
    have hr : u % 3 < 3 := Nat.mod_lt _ (by decide)
    have hv_pos : 0 < v := by omega
    have hmod : v % 8 = 0 ∨ v % 8 = 4 ∨ v % 8 = 7 := by
      have hvm : v % 8 = mod3Off (u % 3) % 8 := by omega
      rw [hvm]
      interval_cases (u % 3) <;> decide
    unfold isBadPos
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    refine ⟨hv_pos, ?_⟩
    rcases hmod with h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)

private lemma initInv_spec :
    ∀ m : Fin 136, isBadPos m.1 = true → initInv m.1 < 60 ∧ initSeq (initInv m.1) = m.1 := by
  decide

private def mod8BadIdx (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 4 then 1 else 2

private lemma isBad_in_range (m : ℕ) (hb : isBadPos m = true) :
    ∃ k : ℕ, enumSeq k = m := by
  by_cases hm : m < 136
  · obtain ⟨hk_lt, hk_eq⟩ := initInv_spec ⟨m, hm⟩ hb
    refine ⟨initInv m, ?_⟩
    unfold enumSeq
    rw [if_pos hk_lt]
    exact hk_eq
  · have hm136 : 136 ≤ m := by omega
    have hnot_exc : isExcPos m = false := by
      unfold isExcPos
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
        by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    unfold isBadPos at hb
    rw [hnot_exc] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hb
    set q := (m - 136) / 8
    set r := (m - 136) % 8
    have hr_cases : r = 0 ∨ r = 4 ∨ r = 7 := by
      rcases hb.2 with (h | h) | h <;> omega
    refine ⟨60 + 3 * q + mod8BadIdx r, ?_⟩
    have hidx_lt : mod8BadIdx r < 3 := by
      rcases hr_cases with h | h | h <;> rw [h] <;> decide
    have hoff : mod3Off (mod8BadIdx r) = r := by
      rcases hr_cases with h | h | h <;> rw [h] <;> decide
    unfold enumSeq
    rw [if_neg (by omega)]
    rw [show 60 + 3 * q + mod8BadIdx r - 60 = 3 * q + mod8BadIdx r by omega,
        show (3 * q + mod8BadIdx r) / 3 = q by omega,
        show (3 * q + mod8BadIdx r) % 3 = mod8BadIdx r by omega, hoff]
    omega

private lemma strictMono_eq_of_same_pred {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ k, f k = m) :
    ∀ k, Nat.nth p k = f k := by
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem hf.injective ?_
    intro k
    exact (hp (f k)).mpr ⟨k, rfl⟩
  have hg_mono : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hg_mem : ∀ k, p (Nat.nth p k) := Nat.nth_mem_of_infinite hinf
  have hg_surj : ∀ m, p m → ∃ j, Nat.nth p j = m := by
    let _ : DecidablePred p := Classical.decPred p
    intro m hm
    exact ⟨Nat.count p m, Nat.nth_count hm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j₁, hj₁⟩ := (hp (Nat.nth p k)).mp (hg_mem k)
    have hkj₁ : k ≤ j₁ := by
      by_contra hlt
      have hlt' : j₁ < k := by omega
      have heq := ih j₁ hlt'
      rw [hj₁] at heq
      exact absurd (hg_mono.injective heq) (by omega)
    have hle₁ : f k ≤ Nat.nth p k := by
      rw [← hj₁]
      exact hf.monotone hkj₁
    obtain ⟨j₂, hj₂⟩ := hg_surj (f k) ((hp (f k)).mpr ⟨k, rfl⟩)
    have hkj₂ : k ≤ j₂ := by
      by_contra hlt
      have hlt' : j₂ < k := by omega
      have heq := ih j₂ hlt'
      rw [hj₂] at heq
      exact absurd (hf.injective heq) (by omega)
    have hle₂ : Nat.nth p k ≤ f k := by
      rw [← hj₂]
      exact hg_mono.monotone hkj₂
    omega

private def seq0 (n : ℕ) : ℤ :=
  if n = 0 then 0 else (enumSeq (n - 1) : ℤ)

private lemma a_eq_seq0
    (h₁ : ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → ¬P m)
    (h₂ : ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → ¬P m)
    (n : ℕ) :
    (if n = 0 then (0 : ℚ) else (a n : ℚ)) = (seq0 n : ℚ) := by
  have hp : ∀ m, P m ↔ ∃ k, enumSeq k = m := by
    intro m
    rw [propP_iff_isBadPos h₁ h₂ m]
    exact ⟨isBad_in_range m, fun ⟨k, hk⟩ => hk ▸ enumSeq_isBad k⟩
  have hnth := strictMono_eq_of_same_pred enumSeq_strictMono hp
  unfold seq0 a
  split_ifs with hn
  · simp
  · push_cast
    exact_mod_cast hnth (n - 1)

private lemma enumSeq_add3 (k : ℕ) (hk : 60 ≤ k) :
    enumSeq (k + 3) = enumSeq k + 8 := by
  unfold enumSeq
  rw [if_neg (by omega), if_neg (by omega)]
  rw [show k + 3 - 60 = (k - 60) + 3 by omega,
      show ((k - 60) + 3) / 3 = (k - 60) / 3 + 1 by omega,
      show ((k - 60) + 3) % 3 = (k - 60) % 3 by omega]
  omega

private lemma seq0_rec_tail (n : ℕ) (hn : 65 ≤ n) :
    seq0 (n - 4) - seq0 (n - 3) - seq0 (n - 1) + seq0 n = 0 := by
  unfold seq0
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have h1 := enumSeq_add3 (n - 5) (by omega)
  have h2 := enumSeq_add3 (n - 4) (by omega)
  rw [show n - 5 + 3 = n - 2 by omega, show n - 4 - 1 = n - 5 by omega,
      show n - 1 - 1 = n - 2 by omega] at *
  rw [show n - 4 + 3 = n - 1 by omega, show n - 3 - 1 = n - 4 by omega] at *
  omega

private def lhsCoeffInit (n : ℕ) : ℤ :=
  (if 4 ≤ n then seq0 (n - 4) else 0) -
    (if 3 ≤ n then seq0 (n - 3) else 0) -
    (if 1 ≤ n then seq0 (n - 1) else 0) +
    seq0 n

private def rhsPolyShift (m : ℕ) : ℤ :=
  ((((((((((((((((((((((((((((((((if m = 61 then (2 : ℤ) else 0) - (if m = 60 then (1 : ℤ) else 0)) + (if m = 59 then (2 : ℤ) else 0)) - (if m = 58 then (1 : ℤ) else 0)) - (if m = 57 then (2 : ℤ) else 0)) + (if m = 43 then (1 : ℤ) else 0)) + (if m = 42 then (3 : ℤ) else 0)) - (if m = 41 then (3 : ℤ) else 0)) + (if m = 40 then (1 : ℤ) else 0)) - (if m = 39 then (2 : ℤ) else 0)) + (if m = 32 then (2 : ℤ) else 0)) - (if m = 31 then (1 : ℤ) else 0)) + (if m = 30 then (2 : ℤ) else 0)) - (if m = 29 then (1 : ℤ) else 0)) - (if m = 28 then (2 : ℤ) else 0)) + (if m = 23 then (1 : ℤ) else 0)) + (if m = 22 then (3 : ℤ) else 0)) - (if m = 21 then (3 : ℤ) else 0)) + (if m = 20 then (1 : ℤ) else 0)) - (if m = 19 then (2 : ℤ) else 0)) + (if m = 18 then (1 : ℤ) else 0)) + (if m = 16 then (2 : ℤ) else 0)) - (if m = 14 then (3 : ℤ) else 0)) + (if m = 12 then (1 : ℤ) else 0)) + (if m = 11 then (3 : ℤ) else 0)) - (if m = 10 then (1 : ℤ) else 0)) + (if m = 6 then (1 : ℤ) else 0)) - (if m = 5 then (1 : ℤ) else 0)) + (if m = 4 then (1 : ℤ) else 0)) + (if m = 2 then (2 : ℤ) else 0)) + (if m = 1 then (1 : ℤ) else 0)) + (if m = 0 then (1 : ℤ) else 0))

private def rhsCoeffInt (n : ℕ) : ℤ :=
  if 1 ≤ n then rhsPolyShift (n - 1) else 0

private lemma lhsCoeffInit_eq_rhs :
    ∀ n : Fin 65, lhsCoeffInit n.1 = rhsCoeffInt n.1 := by
  decide

private lemma rhsPolyShift_zero (m : ℕ) (hm : 62 ≤ m) : rhsPolyShift m = 0 := by
  unfold rhsPolyShift
  simp only [show m ≠ 61 by omega, show m ≠ 60 by omega, show m ≠ 59 by omega, show m ≠ 58 by omega, show m ≠ 57 by omega, show m ≠ 43 by omega, show m ≠ 42 by omega, show m ≠ 41 by omega, show m ≠ 40 by omega, show m ≠ 39 by omega, show m ≠ 32 by omega, show m ≠ 31 by omega, show m ≠ 30 by omega, show m ≠ 29 by omega, show m ≠ 28 by omega, show m ≠ 23 by omega, show m ≠ 22 by omega, show m ≠ 21 by omega, show m ≠ 20 by omega, show m ≠ 19 by omega, show m ≠ 18 by omega, show m ≠ 16 by omega, show m ≠ 14 by omega, show m ≠ 12 by omega, show m ≠ 11 by omega, show m ≠ 10 by omega, show m ≠ 6 by omega, show m ≠ 5 by omega, show m ≠ 4 by omega, show m ≠ 2 by omega, show m ≠ 1 by omega, show m ≠ 0 by omega, ite_false]
  rfl

open PowerSeries in
private lemma coeff_two_X_pow (k m : ℕ) :
    coeff (R := ℚ) m (2 * X ^ k) = ((if m = k then (2 : ℤ) else 0 : ℤ) : ℚ) := by
  rw [← map_ofNat (C (R := ℚ)) 2, coeff_C_mul_X_pow]
  split_ifs <;> norm_num

open PowerSeries in
private lemma coeff_three_X_pow (k m : ℕ) :
    coeff (R := ℚ) m (3 * X ^ k) = ((if m = k then (3 : ℤ) else 0 : ℤ) : ℚ) := by
  rw [← map_ofNat (C (R := ℚ)) 3, coeff_C_mul_X_pow]
  split_ifs <;> norm_num

open PowerSeries in
private lemma coeff_X_pow_int (k m : ℕ) :
    coeff (R := ℚ) m (X ^ k) = ((if m = k then (1 : ℤ) else 0 : ℤ) : ℚ) := by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

open PowerSeries in
private lemma coeff_X_int (m : ℕ) :
    coeff (R := ℚ) m X = ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℚ) := by
  simpa using coeff_X_pow_int 1 m

open PowerSeries in
private lemma coeff_one_int (m : ℕ) :
    coeff (R := ℚ) m 1 = ((if m = 0 then (1 : ℤ) else 0 : ℤ) : ℚ) := by
  simpa using coeff_X_pow_int 0 m

open PowerSeries in
private lemma coeff_X_mul_right (p : PowerSeries ℚ) (n : ℕ) :
    coeff (R := ℚ) n (X * p) = if 1 ≤ n then coeff (R := ℚ) (n - 1) p else 0 := by
  rw [mul_comm, ← pow_one X, coeff_mul_X_pow']

open PowerSeries in
private lemma coeff_rhs_poly (m : ℕ) :
    coeff (R := ℚ) m
      (2 * X ^ 61 - X ^ 60 + 2 * X ^ 59 - X ^ 58 - 2 * X ^ 57 + X ^ 43 + 3 * X ^ 42
        - 3 * X ^ 41 + X ^ 40 - 2 * X ^ 39 + 2 * X ^ 32 - X ^ 31 + 2 * X ^ 30 - X ^ 29
        - 2 * X ^ 28 + X ^ 23 + 3 * X ^ 22 - 3 * X ^ 21 + X ^ 20 - 2 * X ^ 19 + X ^ 18
        + 2 * X ^ 16 - 3 * X ^ 14 + X ^ 12 + 3 * X ^ 11 - X ^ 10 + X ^ 6 - X ^ 5 + X ^ 4
        + 2 * X ^ 2 + X + 1) = (rhsPolyShift m : ℚ) := by
  unfold rhsPolyShift
  simp only [map_add, map_sub, coeff_two_X_pow, coeff_three_X_pow, coeff_X_pow_int,
    coeff_X_int, coeff_one_int]
  push_cast
  rfl

open PowerSeries in
private lemma gf_main
    (h₁ : ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → ¬P m)
    (h₂ : ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → ¬P m) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (X ^ 4 - X ^ 3 - X + 1) =
      X * (2 * X ^ 61 - X ^ 60 + 2 * X ^ 59 - X ^ 58 - 2 * X ^ 57 + X ^ 43 + 3 * X ^ 42
        - 3 * X ^ 41 + X ^ 40 - 2 * X ^ 39 + 2 * X ^ 32 - X ^ 31 + 2 * X ^ 30 - X ^ 29
        - 2 * X ^ 28 + X ^ 23 + 3 * X ^ 22 - 3 * X ^ 21 + X ^ 20 - 2 * X ^ 19 + X ^ 18
        + 2 * X ^ 16 - 3 * X ^ 14 + X ^ 12 + 3 * X ^ 11 - X ^ 10 + X ^ 6 - X ^ 5 + X ^ 4
        + 2 * X ^ 2 + X + 1) := by
  have hF_eq :
      (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.mk fun n => (seq0 n : ℚ) := by
    ext n
    simp [a_eq_seq0 h₁ h₂ n]
  rw [hF_eq]
  set F : PowerSeries ℚ := PowerSeries.mk fun n => (seq0 n : ℚ) with hF
  have hlhs :
      F * (X ^ 4 - X ^ 3 - X + 1) = F * X ^ 4 - F * X ^ 3 - F * X ^ 1 + F := by
    ring
  rw [hlhs]
  ext n
  rw [coeff_X_mul_right, coeff_rhs_poly]
  simp only [map_add, map_sub, coeff_mul_X_pow', hF, coeff_mk]
  have hlhs_eq :
      (if 4 ≤ n then (seq0 (n - 4) : ℚ) else 0) -
        (if 3 ≤ n then (seq0 (n - 3) : ℚ) else 0) -
        (if 1 ≤ n then (seq0 (n - 1) : ℚ) else 0) +
        (seq0 n : ℚ) = (lhsCoeffInit n : ℚ) := by
    unfold lhsCoeffInit
    push_cast
    split_ifs <;> ring
  have hrhs_eq :
      (if 1 ≤ n then (rhsPolyShift (n - 1) : ℚ) else 0) = (rhsCoeffInt n : ℚ) := by
    unfold rhsCoeffInt
    split_ifs <;> simp
  rw [hlhs_eq, hrhs_eq]
  by_cases hn : 65 ≤ n
  · have htail : lhsCoeffInit n = 0 := by
      unfold lhsCoeffInit
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      exact seq0_rec_tail n hn
    have hr0 : rhsCoeffInt n = 0 := by
      unfold rhsCoeffInt
      rw [if_pos (by omega)]
      exact rhsPolyShift_zero (n - 1) (by omega)
    rw [htail, hr0]
  · exact_mod_cast lhsCoeffInit_eq_rhs ⟨n, by omega⟩

namespace OMA.R_oeis_a223735_R1

/-- No positive integer congruent to 3 or 6 modulo 8 fails to be a primitive sum of three nonzero squares. -/
def H1 : Prop :=
  ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → ¬OMA.S_oeis_a223735.P m

/-- No integer above 130 congruent to 1, 2, or 5 modulo 8 fails to be a primitive sum of three nonzero squares. -/
def H2 : Prop :=
  ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → ¬OMA.S_oeis_a223735.P m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223735.main :=
  gf_main

end OMA.R_oeis_a223735_R1
