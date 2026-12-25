import OMAReductions.R_oeis_a387043_R1_H2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a387043

private theorem prime_eq (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k-1) :
    prime k = p := by
  unfold prime
  rw [← hc, Nat.nth_count hp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a387043_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  have h2 : prime 2 + prime (2+1) + prime (2+2) = 15 := by
    rw [prime_eq 2 3 (by decide) (by decide +kernel),
      prime_eq (2+1) 5 (by decide) (by decide +kernel),
      prime_eq (2+2) 7 (by decide) (by decide +kernel)]
  have h3 : prime 3 + prime (3+1) + prime (3+2) = 23 := by
    rw [prime_eq 3 5 (by decide) (by decide +kernel),
      prime_eq (3+1) 7 (by decide) (by decide +kernel),
      prime_eq (3+2) 11 (by decide) (by decide +kernel)]
  have h4 : prime 4 + prime (4+1) + prime (4+2) = 31 := by
    rw [prime_eq 4 7 (by decide) (by decide +kernel),
      prime_eq (4+1) 11 (by decide) (by decide +kernel),
      prime_eq (4+2) 13 (by decide) (by decide +kernel)]
  have h5 : prime 5 + prime (5+1) + prime (5+2) = 41 := by
    rw [prime_eq 5 11 (by decide) (by decide +kernel),
      prime_eq (5+1) 13 (by decide) (by decide +kernel),
      prime_eq (5+2) 17 (by decide) (by decide +kernel)]
  have h6 : prime 6 + prime (6+1) + prime (6+2) = 49 := by
    rw [prime_eq 6 13 (by decide) (by decide +kernel),
      prime_eq (6+1) 17 (by decide) (by decide +kernel),
      prime_eq (6+2) 19 (by decide) (by decide +kernel)]
  have h7 : prime 7 + prime (7+1) + prime (7+2) = 59 := by
    rw [prime_eq 7 17 (by decide) (by decide +kernel),
      prime_eq (7+1) 19 (by decide) (by decide +kernel),
      prime_eq (7+2) 23 (by decide) (by decide +kernel)]
  have h8 : prime 8 + prime (8+1) + prime (8+2) = 71 := by
    rw [prime_eq 8 19 (by decide) (by decide +kernel),
      prime_eq (8+1) 23 (by decide) (by decide +kernel),
      prime_eq (8+2) 29 (by decide) (by decide +kernel)]
  have h9 : prime 9 + prime (9+1) + prime (9+2) = 83 := by
    rw [prime_eq 9 23 (by decide) (by decide +kernel),
      prime_eq (9+1) 29 (by decide) (by decide +kernel),
      prime_eq (9+2) 31 (by decide) (by decide +kernel)]
  have h10 : prime 10 + prime (10+1) + prime (10+2) = 97 := by
    rw [prime_eq 10 29 (by decide) (by decide +kernel),
      prime_eq (10+1) 31 (by decide) (by decide +kernel),
      prime_eq (10+2) 37 (by decide) (by decide +kernel)]
  have h11 : prime 11 + prime (11+1) + prime (11+2) = 109 := by
    rw [prime_eq 11 31 (by decide) (by decide +kernel),
      prime_eq (11+1) 37 (by decide) (by decide +kernel),
      prime_eq (11+2) 41 (by decide) (by decide +kernel)]
  have h12 : prime 12 + prime (12+1) + prime (12+2) = 121 := by
    rw [prime_eq 12 37 (by decide) (by decide +kernel),
      prime_eq (12+1) 41 (by decide) (by decide +kernel),
      prime_eq (12+2) 43 (by decide) (by decide +kernel)]
  have h13 : prime 13 + prime (13+1) + prime (13+2) = 131 := by
    rw [prime_eq 13 41 (by decide) (by decide +kernel),
      prime_eq (13+1) 43 (by decide) (by decide +kernel),
      prime_eq (13+2) 47 (by decide) (by decide +kernel)]
  have h14 : prime 14 + prime (14+1) + prime (14+2) = 143 := by
    rw [prime_eq 14 43 (by decide) (by decide +kernel),
      prime_eq (14+1) 47 (by decide) (by decide +kernel),
      prime_eq (14+2) 53 (by decide) (by decide +kernel)]
  have h15 : prime 15 + prime (15+1) + prime (15+2) = 159 := by
    rw [prime_eq 15 47 (by decide) (by decide +kernel),
      prime_eq (15+1) 53 (by decide) (by decide +kernel),
      prime_eq (15+2) 59 (by decide) (by decide +kernel)]
  have h16 : prime 16 + prime (16+1) + prime (16+2) = 173 := by
    rw [prime_eq 16 53 (by decide) (by decide +kernel),
      prime_eq (16+1) 59 (by decide) (by decide +kernel),
      prime_eq (16+2) 61 (by decide) (by decide +kernel)]
  have h17 : prime 17 + prime (17+1) + prime (17+2) = 187 := by
    rw [prime_eq 17 59 (by decide) (by decide +kernel),
      prime_eq (17+1) 61 (by decide) (by decide +kernel),
      prime_eq (17+2) 67 (by decide) (by decide +kernel)]
  have h18 : prime 18 + prime (18+1) + prime (18+2) = 199 := by
    rw [prime_eq 18 61 (by decide) (by decide +kernel),
      prime_eq (18+1) 67 (by decide) (by decide +kernel),
      prime_eq (18+2) 71 (by decide) (by decide +kernel)]
  have h20 : prime 20 + prime (20+1) + prime (20+2) = 223 := by
    rw [prime_eq 20 71 (by decide) (by decide +kernel),
      prime_eq (20+1) 73 (by decide) (by decide +kernel),
      prime_eq (20+2) 79 (by decide) (by decide +kernel)]
  have h21 : prime 21 + prime (21+1) + prime (21+2) = 235 := by
    rw [prime_eq 21 73 (by decide) (by decide +kernel),
      prime_eq (21+1) 79 (by decide) (by decide +kernel),
      prime_eq (21+2) 83 (by decide) (by decide +kernel)]
  have h23 : prime 23 + prime (23+1) + prime (23+2) = 269 := by
    rw [prime_eq 23 83 (by decide) (by decide +kernel),
      prime_eq (23+1) 89 (by decide) (by decide +kernel),
      prime_eq (23+2) 97 (by decide) (by decide +kernel)]
  have h25 : prime 25 + prime (25+1) + prime (25+2) = 301 := by
    rw [prime_eq 25 97 (by decide) (by decide +kernel),
      prime_eq (25+1) 101 (by decide) (by decide +kernel),
      prime_eq (25+2) 103 (by decide) (by decide +kernel)]
  have h28 : prime 28 + prime (28+1) + prime (28+2) = 329 := by
    rw [prime_eq 28 107 (by decide) (by decide +kernel),
      prime_eq (28+1) 109 (by decide) (by decide +kernel),
      prime_eq (28+2) 113 (by decide) (by decide +kernel)]
  have h33 : prime 33 + prime (33+1) + prime (33+2) = 425 := by
    rw [prime_eq 33 137 (by decide) (by decide +kernel),
      prime_eq (33+1) 139 (by decide) (by decide +kernel),
      prime_eq (33+2) 149 (by decide) (by decide +kernel)]
  have h35 : prime 35 + prime (35+1) + prime (35+2) = 457 := by
    rw [prime_eq 35 149 (by decide) (by decide +kernel),
      prime_eq (35+1) 151 (by decide) (by decide +kernel),
      prime_eq (35+2) 157 (by decide) (by decide +kernel)]
  have h40 : prime 40 + prime (40+1) + prime (40+2) = 533 := by
    rw [prime_eq 40 173 (by decide) (by decide +kernel),
      prime_eq (40+1) 179 (by decide) (by decide +kernel),
      prime_eq (40+2) 181 (by decide) (by decide +kernel)]
  have h42 : prime 42 + prime (42+1) + prime (42+2) = 565 := by
    rw [prime_eq 42 181 (by decide) (by decide +kernel),
      prime_eq (42+1) 191 (by decide) (by decide +kernel),
      prime_eq (42+2) 193 (by decide) (by decide +kernel)]
  have h47 : prime 47 + prime (47+1) + prime (47+2) = 661 := by
    rw [prime_eq 47 211 (by decide) (by decide +kernel),
      prime_eq (47+1) 223 (by decide) (by decide +kernel),
      prime_eq (47+2) 227 (by decide) (by decide +kernel)]
  interval_cases n
  · exact ⟨1471, 13, by norm_num, by decide, by rw [add_assoc (2 * 1471 + _), add_assoc, ← add_assoc _ (prime (13+1)), h13]⟩
  · exact ⟨1489, 10, by norm_num, by decide, by rw [add_assoc (2 * 1489 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1531, 2, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1453, 16, by norm_num, by decide, by rw [add_assoc (2 * 1453 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1511, 7, by norm_num, by decide, by rw [add_assoc (2 * 1511 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1493, 10, by norm_num, by decide, by rw [add_assoc (2 * 1493 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1531, 3, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1523, 5, by norm_num, by decide, by rw [add_assoc (2 * 1523 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1451, 17, by norm_num, by decide, by rw [add_assoc (2 * 1451 + _), add_assoc, ← add_assoc _ (prime (17+1)), h17]⟩
  · exact ⟨1459, 16, by norm_num, by decide, by rw [add_assoc (2 * 1459 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1531, 4, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1523, 6, by norm_num, by decide, by rw [add_assoc (2 * 1523 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1483, 13, by norm_num, by decide, by rw [add_assoc (2 * 1483 + _), add_assoc, ← add_assoc _ (prime (13+1)), h13]⟩
  · exact ⟨1489, 12, by norm_num, by decide, by rw [add_assoc (2 * 1489 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1543, 2, by norm_num, by decide, by rw [add_assoc (2 * 1543 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1531, 5, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1523, 7, by norm_num, by decide, by rw [add_assoc (2 * 1523 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1499, 11, by norm_num, by decide, by rw [add_assoc (2 * 1499 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1543, 3, by norm_num, by decide, by rw [add_assoc (2 * 1543 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1531, 6, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1549, 2, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1471, 16, by norm_num, by decide, by rw [add_assoc (2 * 1471 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1543, 4, by norm_num, by decide, by rw [add_assoc (2 * 1543 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1511, 10, by norm_num, by decide, by rw [add_assoc (2 * 1511 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1553, 2, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1427, 23, by norm_num, by decide, by rw [add_assoc (2 * 1427 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1483, 15, by norm_num, by decide, by rw [add_assoc (2 * 1483 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1543, 5, by norm_num, by decide, by rw [add_assoc (2 * 1543 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1553, 3, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1511, 11, by norm_num, by decide, by rw [add_assoc (2 * 1511 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1559, 2, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1543, 6, by norm_num, by decide, by rw [add_assoc (2 * 1543 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1553, 4, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1549, 5, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1559, 3, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1523, 10, by norm_num, by decide, by rw [add_assoc (2 * 1523 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1543, 7, by norm_num, by decide, by rw [add_assoc (2 * 1543 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1553, 5, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1567, 2, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1489, 16, by norm_num, by decide, by rw [add_assoc (2 * 1489 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1511, 13, by norm_num, by decide, by rw [add_assoc (2 * 1511 + _), add_assoc, ← add_assoc _ (prime (13+1)), h13]⟩
  · exact ⟨1553, 6, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1571, 2, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1559, 5, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1487, 17, by norm_num, by decide, by rw [add_assoc (2 * 1487 + _), add_assoc, ← add_assoc _ (prime (17+1)), h17]⟩
  · exact ⟨1447, 23, by norm_num, by decide, by rw [add_assoc (2 * 1447 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1571, 3, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1559, 6, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1549, 8, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1531, 11, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1579, 2, by norm_num, by decide, by rw [add_assoc (2 * 1579 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1567, 5, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1559, 7, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1439, 25, by norm_num, by decide, by rw [add_assoc (2 * 1439 + _), add_assoc, ← add_assoc _ (prime (25+1)), h25]⟩
  · exact ⟨1583, 2, by norm_num, by decide, by rw [add_assoc (2 * 1583 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1571, 5, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1499, 17, by norm_num, by decide, by rw [add_assoc (2 * 1499 + _), add_assoc, ← add_assoc _ (prime (17+1)), h17]⟩
  · exact ⟨1459, 23, by norm_num, by decide, by rw [add_assoc (2 * 1459 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1583, 3, by norm_num, by decide, by rw [add_assoc (2 * 1583 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1571, 6, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1567, 7, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1549, 10, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1583, 4, by norm_num, by decide, by rw [add_assoc (2 * 1583 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1579, 5, by norm_num, by decide, by rw [add_assoc (2 * 1579 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1571, 7, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1553, 10, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1567, 8, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1583, 5, by norm_num, by decide, by rw [add_assoc (2 * 1583 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1597, 2, by norm_num, by decide, by rw [add_assoc (2 * 1597 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1471, 23, by norm_num, by decide, by rw [add_assoc (2 * 1471 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1571, 8, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1583, 6, by norm_num, by decide, by rw [add_assoc (2 * 1583 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1601, 2, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1549, 12, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1531, 15, by norm_num, by decide, by rw [add_assoc (2 * 1531 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1447, 28, by norm_num, by decide, by rw [add_assoc (2 * 1447 + _), add_assoc, ← add_assoc _ (prime (28+1)), h28]⟩
  · exact ⟨1601, 3, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1559, 11, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1607, 2, by norm_num, by decide, by rw [add_assoc (2 * 1607 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1567, 10, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1609, 2, by norm_num, by decide, by rw [add_assoc (2 * 1609 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1597, 5, by norm_num, by decide, by rw [add_assoc (2 * 1597 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1607, 3, by norm_num, by decide, by rw [add_assoc (2 * 1607 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1571, 10, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1613, 2, by norm_num, by decide, by rw [add_assoc (2 * 1613 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1601, 5, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1607, 4, by norm_num, by decide, by rw [add_assoc (2 * 1607 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1489, 23, by norm_num, by decide, by rw [add_assoc (2 * 1489 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1613, 3, by norm_num, by decide, by rw [add_assoc (2 * 1613 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1601, 6, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1619, 2, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1607, 5, by norm_num, by decide, by rw [add_assoc (2 * 1607 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1621, 2, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1609, 5, by norm_num, by decide, by rw [add_assoc (2 * 1609 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1619, 3, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1607, 6, by norm_num, by decide, by rw [add_assoc (2 * 1607 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1621, 3, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1613, 5, by norm_num, by decide, by rw [add_assoc (2 * 1613 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1627, 2, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1549, 16, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1621, 4, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1613, 6, by norm_num, by decide, by rw [add_assoc (2 * 1613 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1627, 3, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1619, 5, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1523, 21, by norm_num, by decide, by rw [add_assoc (2 * 1523 + _), add_assoc, ← add_assoc _ (prime (21+1)), h21]⟩
  · exact ⟨1621, 5, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1627, 4, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1619, 6, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1637, 2, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1621, 6, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1567, 15, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1627, 5, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1637, 3, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1601, 10, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1621, 7, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1627, 6, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1637, 4, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1567, 16, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1619, 8, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1607, 10, by norm_num, by decide, by rw [add_assoc (2 * 1607 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1627, 7, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1637, 5, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1579, 15, by norm_num, by decide, by rw [add_assoc (2 * 1579 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1447, 33, by norm_num, by decide, by rw [add_assoc (2 * 1447 + _), add_assoc, ← add_assoc _ (prime (33+1)), h33]⟩
  · exact ⟨1619, 9, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (9+1)), h9]⟩
  · exact ⟨1637, 6, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1627, 8, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1609, 11, by norm_num, by decide, by rw [add_assoc (2 * 1609 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1657, 2, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1579, 16, by norm_num, by decide, by rw [add_assoc (2 * 1579 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1637, 7, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1619, 10, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1657, 3, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1621, 10, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1663, 2, by norm_num, by decide, by rw [add_assoc (2 * 1663 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1459, 33, by norm_num, by decide, by rw [add_assoc (2 * 1459 + _), add_assoc, ← add_assoc _ (prime (33+1)), h33]⟩
  · exact ⟨1657, 4, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1619, 11, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1667, 2, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1627, 10, by norm_num, by decide, by rw [add_assoc (2 * 1627 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1669, 2, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1657, 5, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1667, 3, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1619, 12, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1669, 3, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1657, 6, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1667, 4, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1663, 5, by norm_num, by decide, by rw [add_assoc (2 * 1663 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1669, 4, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1637, 10, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1657, 7, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1667, 5, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1609, 15, by norm_num, by decide, by rw [add_assoc (2 * 1609 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1669, 5, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1619, 14, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (14+1)), h14]⟩
  · exact ⟨1667, 6, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1663, 7, by norm_num, by decide, by rw [add_assoc (2 * 1663 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1669, 6, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1601, 17, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (17+1)), h17]⟩
  · exact ⟨1609, 16, by norm_num, by decide, by rw [add_assoc (2 * 1609 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1667, 7, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1637, 12, by norm_num, by decide, by rw [add_assoc (2 * 1637 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1669, 7, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1613, 16, by norm_num, by decide, by rw [add_assoc (2 * 1613 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1693, 2, by norm_num, by decide, by rw [add_assoc (2 * 1693 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1567, 23, by norm_num, by decide, by rw [add_assoc (2 * 1567 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1667, 8, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1553, 25, by norm_num, by decide, by rw [add_assoc (2 * 1553 + _), add_assoc, ← add_assoc _ (prime (25+1)), h25]⟩
  · exact ⟨1697, 2, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1657, 10, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1699, 2, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1621, 16, by norm_num, by decide, by rw [add_assoc (2 * 1621 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1697, 3, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1559, 25, by norm_num, by decide, by rw [add_assoc (2 * 1559 + _), add_assoc, ← add_assoc _ (prime (25+1)), h25]⟩
  · exact ⟨1699, 3, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1663, 10, by norm_num, by decide, by rw [add_assoc (2 * 1663 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1697, 4, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1693, 5, by norm_num, by decide, by rw [add_assoc (2 * 1693 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1699, 4, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1667, 10, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1709, 2, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1697, 5, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1619, 18, by norm_num, by decide, by rw [add_assoc (2 * 1619 + _), add_assoc, ← add_assoc _ (prime (18+1)), h18]⟩
  · exact ⟨1699, 5, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1709, 3, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1697, 6, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1693, 7, by norm_num, by decide, by rw [add_assoc (2 * 1693 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1699, 6, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1709, 4, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1459, 40, by norm_num, by decide, by rw [add_assoc (2 * 1459 + _), add_assoc, ← add_assoc _ (prime (40+1)), h40]⟩
  · exact ⟨1697, 7, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1667, 12, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1721, 2, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1709, 5, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1723, 2, by norm_num, by decide, by rw [add_assoc (2 * 1723 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1597, 23, by norm_num, by decide, by rw [add_assoc (2 * 1597 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1721, 3, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1709, 6, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1723, 3, by norm_num, by decide, by rw [add_assoc (2 * 1723 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1601, 23, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1721, 4, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1471, 40, by norm_num, by decide, by rw [add_assoc (2 * 1471 + _), add_assoc, ← add_assoc _ (prime (40+1)), h40]⟩
  · exact ⟨1723, 4, by norm_num, by decide, by rw [add_assoc (2 * 1723 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1511, 35, by norm_num, by decide, by rw [add_assoc (2 * 1511 + _), add_assoc, ← add_assoc _ (prime (35+1)), h35]⟩
  · exact ⟨1733, 2, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1721, 5, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1663, 15, by norm_num, by decide, by rw [add_assoc (2 * 1663 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1723, 5, by norm_num, by decide, by rw [add_assoc (2 * 1723 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1733, 3, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1721, 6, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1667, 15, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1723, 6, by norm_num, by decide, by rw [add_assoc (2 * 1723 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1741, 2, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1663, 16, by norm_num, by decide, by rw [add_assoc (2 * 1663 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1721, 7, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1697, 11, by norm_num, by decide, by rw [add_assoc (2 * 1697 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1741, 3, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1733, 5, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1747, 2, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1669, 16, by norm_num, by decide, by rw [add_assoc (2 * 1669 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1741, 4, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1733, 6, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1747, 3, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1699, 12, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1753, 2, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1741, 5, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1747, 4, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1709, 11, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1753, 3, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1741, 6, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1759, 2, by norm_num, by decide, by rw [add_assoc (2 * 1759 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1747, 5, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1753, 4, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1721, 10, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1759, 3, by norm_num, by decide, by rw [add_assoc (2 * 1759 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1747, 6, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1693, 15, by norm_num, by decide, by rw [add_assoc (2 * 1693 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1753, 5, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1759, 4, by norm_num, by decide, by rw [add_assoc (2 * 1759 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1721, 11, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1747, 7, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1753, 6, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1699, 15, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1759, 5, by norm_num, by decide, by rw [add_assoc (2 * 1759 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1709, 14, by norm_num, by decide, by rw [add_assoc (2 * 1709 + _), add_assoc, ← add_assoc _ (prime (14+1)), h14]⟩
  · exact ⟨1733, 10, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1753, 7, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1759, 6, by norm_num, by decide, by rw [add_assoc (2 * 1759 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1777, 2, by norm_num, by decide, by rw [add_assoc (2 * 1777 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1699, 16, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1721, 13, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (13+1)), h13]⟩
  · exact ⟨1733, 11, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (11+1)), h11]⟩
  · exact ⟨1777, 3, by norm_num, by decide, by rw [add_assoc (2 * 1777 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1741, 10, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1783, 2, by norm_num, by decide, by rw [add_assoc (2 * 1783 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1657, 23, by norm_num, by decide, by rw [add_assoc (2 * 1657 + _), add_assoc, ← add_assoc _ (prime (23+1)), h23]⟩
  · exact ⟨1777, 4, by norm_num, by decide, by rw [add_assoc (2 * 1777 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1733, 12, by norm_num, by decide, by rw [add_assoc (2 * 1733 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1787, 2, by norm_num, by decide, by rw [add_assoc (2 * 1787 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1747, 10, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (10+1)), h10]⟩
  · exact ⟨1789, 2, by norm_num, by decide, by rw [add_assoc (2 * 1789 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1777, 5, by norm_num, by decide, by rw [add_assoc (2 * 1777 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1787, 3, by norm_num, by decide, by rw [add_assoc (2 * 1787 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1571, 35, by norm_num, by decide, by rw [add_assoc (2 * 1571 + _), add_assoc, ← add_assoc _ (prime (35+1)), h35]⟩
  · exact ⟨1789, 3, by norm_num, by decide, by rw [add_assoc (2 * 1789 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1777, 6, by norm_num, by decide, by rw [add_assoc (2 * 1777 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1787, 4, by norm_num, by decide, by rw [add_assoc (2 * 1787 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1783, 5, by norm_num, by decide, by rw [add_assoc (2 * 1783 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1789, 4, by norm_num, by decide, by rw [add_assoc (2 * 1789 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1523, 42, by norm_num, by decide, by rw [add_assoc (2 * 1523 + _), add_assoc, ← add_assoc _ (prime (42+1)), h42]⟩
  · exact ⟨1777, 7, by norm_num, by decide, by rw [add_assoc (2 * 1777 + _), add_assoc, ← add_assoc _ (prime (7+1)), h7]⟩
  · exact ⟨1787, 5, by norm_num, by decide, by rw [add_assoc (2 * 1787 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1801, 2, by norm_num, by decide, by rw [add_assoc (2 * 1801 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1789, 5, by norm_num, by decide, by rw [add_assoc (2 * 1789 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1699, 20, by norm_num, by decide, by rw [add_assoc (2 * 1699 + _), add_assoc, ← add_assoc _ (prime (20+1)), h20]⟩
  · exact ⟨1787, 6, by norm_num, by decide, by rw [add_assoc (2 * 1787 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1801, 3, by norm_num, by decide, by rw [add_assoc (2 * 1801 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1789, 6, by norm_num, by decide, by rw [add_assoc (2 * 1789 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1721, 17, by norm_num, by decide, by rw [add_assoc (2 * 1721 + _), add_assoc, ← add_assoc _ (prime (17+1)), h17]⟩
  · exact ⟨1549, 40, by norm_num, by decide, by rw [add_assoc (2 * 1549 + _), add_assoc, ← add_assoc _ (prime (40+1)), h40]⟩
  · exact ⟨1801, 4, by norm_num, by decide, by rw [add_assoc (2 * 1801 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1667, 25, by norm_num, by decide, by rw [add_assoc (2 * 1667 + _), add_assoc, ← add_assoc _ (prime (25+1)), h25]⟩
  · exact ⟨1811, 2, by norm_num, by decide, by rw [add_assoc (2 * 1811 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1759, 12, by norm_num, by decide, by rw [add_assoc (2 * 1759 + _), add_assoc, ← add_assoc _ (prime (12+1)), h12]⟩
  · exact ⟨1741, 15, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1801, 5, by norm_num, by decide, by rw [add_assoc (2 * 1801 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1811, 3, by norm_num, by decide, by rw [add_assoc (2 * 1811 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1493, 47, by norm_num, by decide, by rw [add_assoc (2 * 1493 + _), add_assoc, ← add_assoc _ (prime (47+1)), h47]⟩
  · exact ⟨1789, 8, by norm_num, by decide, by rw [add_assoc (2 * 1789 + _), add_assoc, ← add_assoc _ (prime (8+1)), h8]⟩
  · exact ⟨1801, 6, by norm_num, by decide, by rw [add_assoc (2 * 1801 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
  · exact ⟨1811, 4, by norm_num, by decide, by rw [add_assoc (2 * 1811 + _), add_assoc, ← add_assoc _ (prime (4+1)), h4]⟩
  · exact ⟨1741, 16, by norm_num, by decide, by rw [add_assoc (2 * 1741 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1787, 9, by norm_num, by decide, by rw [add_assoc (2 * 1787 + _), add_assoc, ← add_assoc _ (prime (9+1)), h9]⟩
  · exact ⟨1601, 35, by norm_num, by decide, by rw [add_assoc (2 * 1601 + _), add_assoc, ← add_assoc _ (prime (35+1)), h35]⟩
  · exact ⟨1823, 2, by norm_num, by decide, by rw [add_assoc (2 * 1823 + _), add_assoc, ← add_assoc _ (prime (2+1)), h2]⟩
  · exact ⟨1811, 5, by norm_num, by decide, by rw [add_assoc (2 * 1811 + _), add_assoc, ← add_assoc _ (prime (5+1)), h5]⟩
  · exact ⟨1753, 15, by norm_num, by decide, by rw [add_assoc (2 * 1753 + _), add_assoc, ← add_assoc _ (prime (15+1)), h15]⟩
  · exact ⟨1747, 16, by norm_num, by decide, by rw [add_assoc (2 * 1747 + _), add_assoc, ← add_assoc _ (prime (16+1)), h16]⟩
  · exact ⟨1823, 3, by norm_num, by decide, by rw [add_assoc (2 * 1823 + _), add_assoc, ← add_assoc _ (prime (3+1)), h3]⟩
  · exact ⟨1811, 6, by norm_num, by decide, by rw [add_assoc (2 * 1811 + _), add_assoc, ← add_assoc _ (prime (6+1)), h6]⟩
