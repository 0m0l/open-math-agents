import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1

private def ok (n c : Nat) : Bool :=
  Nat.beq ((c % 32) * (c % 32 + 1) / 2 + (2 * (c / 1024)) ^ 2 +
    ((c / 32) % 32) * (3 * ((c / 32) % 32) - 1) / 2) n

private def check (n : Nat) : List Nat → Bool
  | [] => true
  | c :: cs =>
    match ok n c with
    | true => check (n + 1) cs
    | false => false

private theorem check_sound (n : Nat) (cs : List Nat) (h : check n cs = true)
    (m : Nat) (hlo : n ≤ m) (hhi : m < n + cs.length) :
    ∃ t j k : Nat, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = m := by
  induction cs generalizing n with
  | nil =>
    simp [List.length_nil] at hhi
    omega
  | cons c cs ih =>
    unfold check at h
    cases hok : ok n c with
    | false =>
      simp [hok] at h
    | true =>
      simp [hok] at h
      cases Nat.eq_or_lt_of_le hlo with
      | inl heq =>
        exact ⟨c % 32, c / 1024, (c / 32) % 32, (Nat.eq_of_beq_eq_true hok).trans heq⟩
      | inr hlt =>
        exact ih (n + 1) h hlt (by simp [List.length_cons] at hhi; omega)

private theorem check_chunk (n : Nat) (cs : List Nat) (h : check n cs = true)
    (hlen : cs.length = 30) (m : Nat) (hlo : n ≤ m) (hhi : m < n + 30) :
    ∃ t j k : Nat, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = m :=
  check_sound n cs h m hlo (by rw [hlen]; exact hhi)

private def w0 : List Nat :=
  [26, 58, 459, 2477, 340, 90, 1483, 487, 1364, 185, 2326, 1511, 122, 1209, 460,
   371, 431, 279, 1484, 248, 1455, 1303, 154, 1272, 489, 217, 513, 27, 59, 1241]

private def w1 : List Nat :=
  [402, 515, 91, 2327, 490, 186, 1115, 3130, 1514, 123, 517, 280, 311, 1147, 249,
   491, 518, 342, 1273, 155, 1542, 218, 3503, 519, 5208, 28, 60, 492, 2359, 1052]

private def w2 : List Nat :=
  [92, 520, 187, 2390, 1116, 1544, 281, 124, 3163, 404, 250, 1148, 464, 1428, 544,
   545, 1488, 156, 219, 1569, 522, 1180, 1243, 2172, 29, 61, 435, 3290, 1053, 93]

private def w3 : List Nat :=
  [188, 313, 282, 1117, 344, 550, 125, 251, 1368, 495, 1149, 375, 551, 524, 4613,
   1399, 157, 466, 2330, 4587, 552, 1490, 406, 2299, 30, 62, 525, 314, 1054, 94]

private def w4 : List Nat :=
  [1549, 1338, 2205, 1118, 4188, 252, 126, 437, 2454, 554, 526, 1461, 497, 1578, 1550,
   221, 158, 3447, 3623, 1245, 555, 581, 2174, 2485, 315, 31, 63, 284, 1339, 190]

theorem OMA.solution : OMA.R_oeis_a160325_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  if h1 : n < 381 then
    exact check_chunk 351 w0 (by rfl) (by rfl) n (by omega) h1
  else if h2 : n < 411 then
    exact check_chunk 381 w1 (by rfl) (by rfl) n (by omega) h2
  else if h3 : n < 441 then
    exact check_chunk 411 w2 (by rfl) (by rfl) n (by omega) h3
  else if h4 : n < 471 then
    exact check_chunk 441 w3 (by rfl) (by rfl) n (by omega) h4
  else
    exact check_chunk 471 w4 (by rfl) (by rfl) n (by omega) (by omega)
