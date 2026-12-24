import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1

private def ok (n k x y z : Nat) : Bool :=
  if x ≤ y then
    if y ≤ z then
      if 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n then true else false
    else false
  else false

private theorem ok_sound {n k x y z : Nat} (h : ok n k x y z = true) :
    x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  unfold ok at h
  by_cases h1 : x ≤ y
  · rw [if_pos h1] at h
    by_cases h2 : y ≤ z
    · rw [if_pos h2] at h
      by_cases h3 : 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n
      · exact ⟨h1, h2, h3⟩
      · rw [if_neg h3] at h
        cases h
    · rw [if_neg h2] at h
      cases h
  · rw [if_neg h1] at h
    cases h

private def check : Nat → Nat → List (Nat × Nat × Nat × Nat) → Bool
  | _, 0, _ => true
  | n, m + 1, (k, x, y, z) :: ws =>
    match ok n k x y z with
    | true => check (n + 1) m ws
    | false => false
  | _, _ + 1, [] => false

private theorem check_sound :
    ∀ (m a : Nat) (ws : List (Nat × Nat × Nat × Nat)),
      check a m ws = true →
      ∀ n, a ≤ n → n < a + m →
        ∃ k x y z : Nat, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n
  | 0, _, _, _, _, h1, h2 => by omega
  | _ + 1, _, [], h, _, _, _ => by unfold check at h; cases h
  | m + 1, a, (k, x, y, z) :: ws, h, n, h1, h2 => by
    unfold check at h
    by_cases hok : ok a k x y z = true
    · rw [hok] at h
      by_cases heq : n = a
      · subst heq
        exact ⟨k, x, y, z, ok_sound hok⟩
      · exact check_sound m (a + 1) ws h n (by omega) (by omega)
    · have hf : ok a k x y z = false := Bool.eq_false_iff.mpr hok
      rw [hf] at h
      cases h

private def w1 : List (Nat × Nat × Nat × Nat) :=
[
  (0,1,5,18), (2,1,2,16), (0,8,12,12), (0,0,8,17), (0,1,8,17), (0,3,11,15),
  (0,0,10,16), (0,1,10,16), (0,3,5,18), (1,0,5,16), (0,0,6,18), (0,0,0,19),
  (0,0,1,19), (0,1,1,19), (0,2,6,18), (0,0,2,19), (0,1,2,19), (1,1,3,18),
  (1,0,1,19), (0,0,12,15), (0,0,3,19), (0,1,3,19), (0,4,10,16), (0,0,7,18),
  (0,1,7,18), (1,2,5,16), (0,4,6,18), (0,0,4,19), (0,1,4,19), (0,3,3,19)
]

private def w2 : List (Nat × Nat × Nat × Nat) :=
[
  (1,0,2,19), (0,2,4,19), (0,3,7,18), (3,0,1,16), (0,8,8,16), (0,4,12,15),
  (0,0,5,19), (0,1,5,19), (0,0,8,18), (0,0,10,17), (0,1,10,17), (1,0,4,18),
  (0,0,14,14), (0,1,14,14), (0,0,13,15), (0,1,13,15), (0,2,14,14), (0,0,6,19),
  (0,1,6,19), (1,1,7,14), (0,0,0,20), (0,0,1,20), (0,1,1,20), (0,3,13,15),
  (0,0,2,20), (0,0,9,18), (0,1,9,18), (1,0,1,20), (0,2,2,20), (0,0,3,20)
]

private def w3 : List (Nat × Nat × Nat × Nat) :=
[
  (0,0,7,19), (0,1,7,19), (1,1,9,9), (0,2,3,20), (0,2,7,19), (2,0,0,20),
  (0,0,4,20), (0,1,4,20), (0,3,3,20), (0,3,7,19), (0,2,4,20), (0,0,14,15),
  (0,1,14,15), (1,1,2,20), (0,0,10,18), (0,0,5,20), (0,1,5,20), (0,9,11,15),
  (0,2,10,18), (0,2,5,20), (0,3,14,15), (1,1,5,18), (0,4,4,20), (0,0,12,17),
  (0,1,12,17), (0,5,7,19), (0,0,6,20), (0,1,6,20), (0,7,10,17), (1,0,3,20)
]

private def w4 : List (Nat × Nat × Nat × Nat) :=
[
  (0,2,6,20), (0,0,0,21), (0,0,1,21), (0,1,1,21), (1,0,0,21), (0,0,2,21),
  (0,1,2,21), (2,1,1,20), (1,0,1,21), (0,0,7,20), (0,0,3,21), (0,1,3,21),
  (0,0,14,16), (0,1,14,16), (0,2,3,21), (1,0,7,16), (0,2,14,16), (0,0,4,21),
  (0,0,13,17), (0,1,13,17), (0,6,10,18), (0,0,10,19), (0,1,10,19), (1,3,5,18),
  (0,0,8,20), (0,1,8,20), (0,0,5,21), (0,1,5,21), (0,0,12,18), (0,1,12,18)
]

private def w5 : List (Nat × Nat × Nat × Nat) :=
[
  (0,2,5,21), (1,0,6,18), (0,2,12,18), (0,3,8,20), (0,4,13,17), (0,3,5,21),
  (1,2,2,21), (0,0,6,21), (0,1,6,21), (2,0,2,20), (0,4,8,20), (0,0,9,20),
  (0,0,11,19), (0,1,11,19), (0,0,0,22), (0,0,1,22), (0,1,1,22), (1,0,0,22),
  (0,0,2,22), (0,1,2,22), (0,0,7,21), (0,1,7,21), (0,2,2,22), (0,0,3,22),
  (0,1,3,22), (1,1,1,22), (1,0,9,13), (0,2,3,22), (0,4,11,19), (0,3,7,21)
]

private theorem w1_ok : check 351 30 w1 = true := rfl
private theorem w2_ok : check 381 30 w2 = true := rfl
private theorem w3_ok : check 411 30 w3 = true := rfl
private theorem w4_ok : check 441 30 w4 = true := rfl
private theorem w5_ok : check 471 30 w5 = true := rfl

theorem OMA.solution : OMA.R_oeis_a275656_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h1 : n < 381
  · exact check_sound 30 351 w1 w1_ok n (by omega) h1
  · by_cases h2 : n < 411
    · exact check_sound 30 381 w2 w2_ok n (by omega) h2
    · by_cases h3 : n < 441
      · exact check_sound 30 411 w3 w3_ok n (by omega) h3
      · by_cases h4 : n < 471
        · exact check_sound 30 441 w4 w4_ok n (by omega) h4
        · exact check_sound 30 471 w5 w5_ok n (by omega) (by omega)
