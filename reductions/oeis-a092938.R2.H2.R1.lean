import OMAReductions.R_oeis_a092938_R2

/-!
# Small prime moduli in the second A092938 reduction

Source: https://oeis.org/A092938
Credit: @kimihiro64; the merged reduction R2 is by @perturbedmuffin.

Each list stores the first two primes in the nonzero residue classes of
a single modulus, in order. Only primality, distinctness, the upper bound,
and the residues are needed; the checker does not assume minimality.
-/

namespace OMA.R_oeis_a092938_R2_H2_R1

private def Witness (r s a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a < 1200 ∧ b < 1200 ∧ a ≠ b ∧ a % r = s ∧ b % r = s

private def Checked (r : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∀ i : Fin ps.length, Witness r (i.val+1) (ps.get i).1 (ps.get i).2

private lemma from_row {r : ℕ} (ps : List (ℕ × ℕ)) (hk : Checked r ps)
    (hl : ps.length = r-1) (s : ℕ) (hs : 0 < s) (hsr : s < r) :
    ∃ a b : ℕ, Witness r s a b := by
  let i : Fin ps.length := ⟨s-1, by omega⟩
  have hi : i.val+1 = s := by change s-1+1=s; omega
  exact ⟨_,_,hi ▸ hk i⟩

private def row3 : List (ℕ × ℕ) :=
  [(7,13), (2,5)]

set_option maxHeartbeats 8000000 in
private theorem checked3 : Checked 3 row3 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row3]

private def row5 : List (ℕ × ℕ) :=
  [(11,31), (2,7), (3,13), (19,29)]

set_option maxHeartbeats 8000000 in
private theorem checked5 : Checked 5 row5 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row5]

private def row7 : List (ℕ × ℕ) :=
  [(29,43), (2,23), (3,17), (11,53), (5,19), (13,41)]

set_option maxHeartbeats 8000000 in
private theorem checked7 : Checked 7 row7 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row7]

private def row11 : List (ℕ × ℕ) :=
  [(23,67), (2,13), (3,47), (37,59), (5,71), (17,61), (7,29), (19,41),
   (31,53), (43,109)]

set_option maxHeartbeats 8000000 in
private theorem checked11 : Checked 11 row11 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row11]

private def row13 : List (ℕ × ℕ) :=
  [(53,79), (2,41), (3,29), (17,43), (5,31), (19,71), (7,59), (47,73),
   (61,113), (23,101), (11,37), (103,181)]

set_option maxHeartbeats 8000000 in
private theorem checked13 : Checked 13 row13 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row13]

private def row17 : List (ℕ × ℕ) :=
  [(103,137), (2,19), (3,37), (89,157), (5,73), (23,193), (7,41), (59,127),
   (43,179), (61,163), (11,79), (29,97), (13,47), (31,167), (83,151), (67,101)]

set_option maxHeartbeats 8000000 in
private theorem checked17 : Checked 17 row17 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row17]

private def row19 : List (ℕ × ℕ) :=
  [(191,229), (2,59), (3,41), (23,61), (5,43), (101,139), (7,83), (103,179),
   (47,199), (29,67), (11,163), (31,107), (13,89), (71,109), (53,167), (73,149),
   (17,131), (37,113)]

set_option maxHeartbeats 8000000 in
private theorem checked19 : Checked 19 row19 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row19]

private def row23 : List (ℕ × ℕ) :=
  [(47,139), (2,71), (3,233), (73,211), (5,97), (29,167), (7,53), (31,307),
   (101,193), (79,263), (11,103), (127,173), (13,59), (37,83), (61,107), (131,223),
   (17,109), (41,179), (19,157), (43,89), (67,113), (137,229)]

set_option maxHeartbeats 8000000 in
private theorem checked23 : Checked 23 row23 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row23]

private def row29 : List (ℕ × ℕ) :=
  [(59,233), (2,31), (3,61), (149,439), (5,179), (151,383), (7,181), (37,211),
   (67,241), (97,271), (11,127), (41,157), (13,71), (43,101), (73,131), (103,277),
   (17,191), (47,163), (19,193), (107,223), (79,137), (109,167), (23,139), (53,227),
   (83,199), (113,229), (317,433), (173,347)]

set_option maxHeartbeats 8000000 in
private theorem checked29 : Checked 29 row29 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row29]

private def row31 : List (ℕ × ℕ) :=
  [(311,373), (2,157), (3,127), (97,283), (5,67), (37,223), (7,131), (101,163),
   (71,257), (41,103), (11,73), (43,167), (13,137), (107,293), (139,263), (47,109),
   (17,79), (173,359), (19,577), (113,547), (83,269), (53,239), (23,271), (179,241),
   (149,211), (181,367), (89,151), (59,307), (29,277), (61,433)]

set_option maxHeartbeats 8000000 in
private theorem checked31 : Checked 31 row31 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row31]

private def row37 : List (ℕ × ℕ) :=
  [(149,223), (2,113), (3,151), (41,263), (5,79), (43,191), (7,229), (193,563),
   (83,157), (47,269), (11,233), (197,271), (13,383), (199,347), (89,163), (53,127),
   (17,239), (277,499), (19,167), (131,353), (317,613), (59,281), (23,97), (61,283),
   (173,617), (137,211), (101,397), (139,509), (29,103), (67,659), (31,179), (439,587),
   (107,181), (71,293), (109,257), (73,443)]

set_option maxHeartbeats 8000000 in
private theorem checked37 : Checked 37 row37 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row37]

private def row41 : List (ℕ × ℕ) :=
  [(83,739), (2,43), (3,167), (127,373), (5,251), (47,211), (7,89), (131,541),
   (173,337), (379,461), (11,257), (53,463), (13,587), (137,383), (97,179), (139,467),
   (17,181), (59,223), (19,101), (61,307), (103,349), (227,719), (23,269), (229,311),
   (107,271), (67,149), (109,191), (151,233), (29,193), (71,317), (31,113), (73,401),
   (197,443), (157,239), (199,281), (241,487), (37,283), (79,571), (367,449), (163,409)]

set_option maxHeartbeats 8000000 in
private theorem checked41 : Checked 41 row41 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row41]

private def row43 : List (ℕ × ℕ) :=
  [(173,431), (2,131), (3,89), (47,563), (5,263), (307,479), (7,179), (137,223),
   (181,353), (53,139), (11,97), (227,313), (13,271), (229,401), (101,359), (59,317),
   (17,103), (61,233), (19,191), (149,751), (107,193), (151,409), (23,109), (67,239),
   (197,283), (241,499), (113,199), (71,157), (29,373), (73,331), (31,461), (419,677),
   (463,1151), (163,421), (293,379), (79,251), (37,467), (167,683), (211,383), (83,599),
   (41,127), (257,601)]

set_option maxHeartbeats 8000000 in
private theorem checked43 : Checked 43 row43 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row43]

private def row47 : List (ℕ × ℕ) :=
  [(283,659), (2,331), (3,97), (239,521), (5,193), (53,241), (7,101), (149,337),
   (103,197), (151,433), (11,199), (59,811), (13,107), (61,719), (109,673), (157,251),
   (17,487), (347,911), (19,113), (67,349), (397,491), (163,257), (23,211), (71,353),
   (307,401), (73,167), (967,1061), (263,733), (29,311), (359,547), (31,313), (79,173),
   (127,409), (269,457), (223,317), (83,271), (37,131), (179,367), (227,509), (181,463),
   (41,229), (89,277), (43,137), (373,467), (139,233), (281,563)]

set_option maxHeartbeats 8000000 in
private theorem checked47 : Checked 47 row47 := by
  unfold Checked
  intro i
  fin_cases i <;> norm_num [Witness, row47]

/-- Two distinct primes below 1200 for each nonzero class modulo an odd prime up to 47. -/
theorem small_moduli (r : ℕ) (hr : r.Prime) (hlo : 2 < r) (hhi : r ≤ 47) :
    ∀ s : ℕ, 0 < s → s < r → ∃ a b : ℕ, Witness r s a b := by
  interval_cases r <;>
    first
    | exact from_row row3 checked3 (by decide)
    | exact from_row row5 checked5 (by decide)
    | exact from_row row7 checked7 (by decide)
    | exact from_row row11 checked11 (by decide)
    | exact from_row row13 checked13 (by decide)
    | exact from_row row17 checked17 (by decide)
    | exact from_row row19 checked19 (by decide)
    | exact from_row row23 checked23 (by decide)
    | exact from_row row29 checked29 (by decide)
    | exact from_row row31 checked31 (by decide)
    | exact from_row row37 checked37 (by decide)
    | exact from_row row41 checked41 (by decide)
    | exact from_row row43 checked43 (by decide)
    | exact from_row row47 checked47 (by decide)
    | norm_num at hr

private def Candidate (q r : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < q ∧ b < q ∧ a ≠ b ∧
    a % r = (2*q) % r ∧ b % r = (2*q) % r

private lemma small_for_center (q r : ℕ) (hq : q.Prime) (hqL : 1000000 < q)
    (hr : r.Prime) (hrL : 2 < r) (hrU : r ≤ 47) : Candidate q r := by
  have hs : 0 < (2*q) % r := by
    by_contra! hz
    have hd : r ∣ 2*q := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hr.dvd_mul.mp hd with h | h
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    · have he := (Nat.prime_dvd_prime_iff_eq hr hq).mp h
      omega
  obtain ⟨a,b,ha,hb,hal,hbl,hab,ham,hbm⟩ :=
    small_moduli r hr hrL hrU ((2*q)%r) hs (Nat.mod_lt _ (by omega))
  exact ⟨a,b,ha,hb,by omega,by omega,hab,ham,hbm⟩

/-- Large prime moduli congruent to one modulo four. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → 1000000 < q → r.Prime → 47 < r → r^2 < 2*q →
    r % 4 = 1 → Candidate q r

/-- Large prime moduli congruent to three modulo four. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → 1000000 < q → r.Prime → 47 < r → r^2 < 2*q →
    r % 4 = 3 → Candidate q r

theorem main : H1 → H2 → OMA.R_oeis_a092938_R2.H2 := by
  intro h₁ h₂ q hq hqL r hr hrL hrSq
  by_cases h : r ≤ 47
  · exact small_for_center q r hq hqL hr hrL h
  have ho := hr.mod_two_eq_one_iff_ne_two.mpr (by omega)
  rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with hl | hl
  · exact h₁ q r hq hqL hr (by omega) hrSq hl
  · exact h₂ q r hq hqL hr (by omega) hrSq hl

end OMA.R_oeis_a092938_R2_H2_R1

