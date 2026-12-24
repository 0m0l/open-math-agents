import OMAStatements.S_oeis_a292083
import Mathlib
-- Reduction oeis-a292083.R2 of the OEIS A292083 conjecture
-- Credit: @MBimrose

/-!
# Reduction R2 of OEIS A292083

The target asserts that the set of odd `k` which are uniquely representable as
`k = (2*p + 1)/q` (with `p`, `q` prime and `q < 2*k`) is exactly
`{3, 7, 11, 19, 23, 37, 47, 227, 313}`.

This file proves the complete finite range `k <= 313` outright: for each of the nine listed
values uniqueness is established by an exhaustive finite check of all primes `q < 2*k`, and
for every other odd `k <= 313` with `k ≠ 1` two distinct explicit prime representations are
exhibited; for `k = 1` no representation exists.
The remaining hypotheses `H1` and `H2` cover the strict tail `k > 313` split into prime and
composite `k`; `main` assembles the exact target from them and the verified finite range.
-/

namespace OMA.R_oeis_a292083_R2

private def S : Finset ℕ := {3, 7, 11, 19, 23, 37, 47, 227, 313}

private def UniqueK (k : ℕ) : Prop :=
  ∃! t : ℕ × ℕ, t.1.Prime ∧ t.2.Prime ∧ t.2 < 2 * k ∧ k * t.2 = 2 * t.1 + 1

private lemma unique_of_q_unique {k p0 q0 : ℕ}
    (hp0 : p0.Prime) (hq0 : q0.Prime) (hq0lt : q0 < 2 * k)
    (hmul0 : k * q0 = 2 * p0 + 1)
    (huniq : ∀ q : ℕ, q < 2 * k → q.Prime → ((k * q - 1) / 2).Prime →
      k * q = 2 * ((k * q - 1) / 2) + 1 → q = q0) :
    UniqueK k := by
  refine ⟨(p0, q0), ⟨hp0, hq0, hq0lt, hmul0⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨hp, hq, hqlt, hmul⟩
  have h2p : k * q - 1 = 2 * p := by
    rw [hmul]
    omega
  have hqp : p = (k * q - 1) / 2 := by
    rw [h2p]
    omega
  have hpar : k * q = 2 * ((k * q - 1) / 2) + 1 := by
    rw [← hqp]
    exact hmul
  have hqq : q = q0 := huniq q hqlt hq (by rwa [← hqp]) hpar
  have hpp : p = p0 := by
    rw [hqq] at hmul
    have hlin : 2 * p + 1 = 2 * p0 + 1 := by
      calc 2 * p + 1 = k * q0 := hmul.symm
        _ = 2 * p0 + 1 := hmul0
    omega
  rw [hpp, hqq]

private lemma not_unique_of_two {k : ℕ} {t1 t2 : ℕ × ℕ}
    (h1 : t1.1.Prime ∧ t1.2.Prime ∧ t1.2 < 2 * k ∧ k * t1.2 = 2 * t1.1 + 1)
    (h2 : t2.1.Prime ∧ t2.2.Prime ∧ t2.2 < 2 * k ∧ k * t2.2 = 2 * t2.1 + 1)
    (hne : t1 ≠ t2) : ¬ UniqueK k := by
  rintro ⟨t, _, huniq⟩
  have e1 : t1 = t := huniq t1 h1
  have e2 : t2 = t := huniq t2 h2
  exact hne (e1.trans e2.symm)

private lemma finite_part (k : ℕ) (hk : k ≤ 313) (hodd : Odd k) :
    UniqueK k ↔ k ∈ S := by
  interval_cases k
  · norm_num at hodd
  · have hnU : ¬ UniqueK 1 := by
      rintro ⟨⟨p, q⟩, ⟨hp, hq, hlt, hmul⟩, _⟩
      interval_cases q <;> norm_num at hq
    have hnS : (1 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 3 := by
      refine unique_of_q_unique (p0 := 7) (q0 := 5) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 5 := not_unique_of_two
      (t1 := (7, 3)) (t2 := (17, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (5 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 7 := by
      refine unique_of_q_unique (p0 := 17) (q0 := 5) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 9 := not_unique_of_two
      (t1 := (13, 3)) (t2 := (31, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (9 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 11 := by
      refine unique_of_q_unique (p0 := 71) (q0 := 13) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 13 := not_unique_of_two
      (t1 := (19, 3)) (t2 := (71, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (13 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 15 := not_unique_of_two
      (t1 := (37, 5)) (t2 := (97, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (15 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 17 := not_unique_of_two
      (t1 := (59, 7)) (t2 := (263, 31))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (17 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 19 := by
      refine unique_of_q_unique (p0 := 47) (q0 := 5) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 21 := not_unique_of_two
      (t1 := (31, 3)) (t2 := (73, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (21 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 23 := by
      refine unique_of_q_unique (p0 := 149) (q0 := 13) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 25 := not_unique_of_two
      (t1 := (37, 3)) (t2 := (137, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (25 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 27 := not_unique_of_two
      (t1 := (67, 5)) (t2 := (229, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (27 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 29 := not_unique_of_two
      (t1 := (43, 3)) (t2 := (101, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (29 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 31 := not_unique_of_two
      (t1 := (263, 17)) (t2 := (449, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (31 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 33 := not_unique_of_two
      (t1 := (181, 11)) (t2 := (313, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (33 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 35 := not_unique_of_two
      (t1 := (227, 13)) (t2 := (647, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (35 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 37 := by
      refine unique_of_q_unique (p0 := 1091) (q0 := 59) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 39 := not_unique_of_two
      (t1 := (97, 5)) (t2 := (331, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (39 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 41 := not_unique_of_two
      (t1 := (61, 3)) (t2 := (389, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (41 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 43 := not_unique_of_two
      (t1 := (107, 5)) (t2 := (881, 41))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (43 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 45 := not_unique_of_two
      (t1 := (67, 3)) (t2 := (157, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (45 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 47 := by
      refine unique_of_q_unique (p0 := 1433) (q0 := 61) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 49 := not_unique_of_two
      (t1 := (73, 3)) (t2 := (269, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (49 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 51 := not_unique_of_two
      (t1 := (127, 5)) (t2 := (331, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (51 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 53 := not_unique_of_two
      (t1 := (79, 3)) (t2 := (503, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (53 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 55 := not_unique_of_two
      (t1 := (137, 5)) (t2 := (467, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (55 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 57 := not_unique_of_two
      (t1 := (199, 7)) (t2 := (313, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (57 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 59 := not_unique_of_two
      (t1 := (383, 13)) (t2 := (1091, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (59 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 61 := not_unique_of_two
      (t1 := (701, 23)) (t2 := (1433, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (61 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 63 := not_unique_of_two
      (t1 := (157, 5)) (t2 := (409, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (63 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 65 := not_unique_of_two
      (t1 := (97, 3)) (t2 := (227, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (65 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 67 := not_unique_of_two
      (t1 := (167, 5)) (t2 := (569, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (67 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 69 := not_unique_of_two
      (t1 := (103, 3)) (t2 := (241, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (69 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 71 := not_unique_of_two
      (t1 := (461, 13)) (t2 := (2591, 73))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (71 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 73 := not_unique_of_two
      (t1 := (109, 3)) (t2 := (401, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (73 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 75 := not_unique_of_two
      (t1 := (487, 13)) (t2 := (1087, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (75 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 77 := not_unique_of_two
      (t1 := (269, 7)) (t2 := (1193, 31))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (77 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 79 := not_unique_of_two
      (t1 := (197, 5)) (t2 := (1619, 41))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (79 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 81 := not_unique_of_two
      (t1 := (283, 7)) (t2 := (769, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (81 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 83 := not_unique_of_two
      (t1 := (2531, 61)) (t2 := (4523, 109))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (83 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 85 := not_unique_of_two
      (t1 := (127, 3)) (t2 := (467, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (85 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 87 := not_unique_of_two
      (t1 := (739, 17)) (t2 := (1609, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (87 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 89 := not_unique_of_two
      (t1 := (311, 7)) (t2 := (1913, 43))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (89 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 91 := not_unique_of_two
      (t1 := (227, 5)) (t2 := (773, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (91 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 93 := not_unique_of_two
      (t1 := (139, 3)) (t2 := (883, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (93 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 95 := not_unique_of_two
      (t1 := (617, 13)) (t2 := (2897, 61))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (95 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 97 := not_unique_of_two
      (t1 := (2861, 59)) (t2 := (5189, 107))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (97 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 99 := not_unique_of_two
      (t1 := (643, 13)) (t2 := (1831, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (99 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 101 := not_unique_of_two
      (t1 := (151, 3)) (t2 := (353, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (101 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 103 := not_unique_of_two
      (t1 := (257, 5)) (t2 := (1493, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (103 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 105 := not_unique_of_two
      (t1 := (157, 3)) (t2 := (367, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (105 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 107 := not_unique_of_two
      (t1 := (1979, 37)) (t2 := (5189, 97))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (107 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 109 := not_unique_of_two
      (t1 := (163, 3)) (t2 := (599, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (109 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 111 := not_unique_of_two
      (t1 := (277, 5)) (t2 := (1609, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (111 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 113 := not_unique_of_two
      (t1 := (4463, 79)) (t2 := (7853, 139))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (113 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 115 := not_unique_of_two
      (t1 := (977, 17)) (t2 := (1667, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (115 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 117 := not_unique_of_two
      (t1 := (409, 7)) (t2 := (643, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (117 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 119 := not_unique_of_two
      (t1 := (773, 13)) (t2 := (9341, 157))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (119 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 121 := not_unique_of_two
      (t1 := (181, 3)) (t2 := (2843, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (121 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 123 := not_unique_of_two
      (t1 := (307, 5)) (t2 := (1783, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (123 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 125 := not_unique_of_two
      (t1 := (1187, 19)) (t2 := (2687, 43))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (125 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 127 := not_unique_of_two
      (t1 := (317, 5)) (t2 := (5651, 89))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (127 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 129 := not_unique_of_two
      (t1 := (193, 3)) (t2 := (709, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (129 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 131 := not_unique_of_two
      (t1 := (2423, 37)) (t2 := (6353, 97))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (131 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 133 := not_unique_of_two
      (t1 := (199, 3)) (t2 := (3923, 59))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (133 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 135 := not_unique_of_two
      (t1 := (337, 5)) (t2 := (877, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (135 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 137 := not_unique_of_two
      (t1 := (479, 7)) (t2 := (1301, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (137 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 139 := not_unique_of_two
      (t1 := (347, 5)) (t2 := (1181, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (139 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 141 := not_unique_of_two
      (t1 := (211, 3)) (t2 := (1621, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (141 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 143 := not_unique_of_two
      (t1 := (929, 13)) (t2 := (7793, 109))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (143 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 145 := not_unique_of_two
      (t1 := (797, 11)) (t2 := (1667, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (145 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 147 := not_unique_of_two
      (t1 := (367, 5)) (t2 := (1249, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (147 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 149 := not_unique_of_two
      (t1 := (223, 3)) (t2 := (521, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (149 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 151 := not_unique_of_two
      (t1 := (1283, 17)) (t2 := (4001, 53))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (151 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 153 := not_unique_of_two
      (t1 := (229, 3)) (t2 := (1453, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (153 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 155 := not_unique_of_two
      (t1 := (5657, 73)) (t2 := (7517, 97))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (155 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 157 := not_unique_of_two
      (t1 := (863, 11)) (t2 := (5573, 71))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (157 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 159 := not_unique_of_two
      (t1 := (397, 5)) (t2 := (1033, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (159 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 161 := not_unique_of_two
      (t1 := (241, 3)) (t2 := (563, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (161 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 163 := not_unique_of_two
      (t1 := (7253, 89)) (t2 := (8231, 101))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (163 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 165 := not_unique_of_two
      (t1 := (577, 7)) (t2 := (907, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (165 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 167 := not_unique_of_two
      (t1 := (3089, 37)) (t2 := (13109, 157))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (167 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 169 := not_unique_of_two
      (t1 := (929, 11)) (t2 := (7013, 83))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (169 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 171 := not_unique_of_two
      (t1 := (1453, 17)) (t2 := (3163, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (171 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 173 := not_unique_of_two
      (t1 := (3719, 43)) (t2 := (6833, 79))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (173 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 175 := not_unique_of_two
      (t1 := (1487, 17)) (t2 := (4637, 53))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (175 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 177 := not_unique_of_two
      (t1 := (619, 7)) (t2 := (4159, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (177 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 179 := not_unique_of_two
      (t1 := (1163, 13)) (t2 := (8681, 97))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (179 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 181 := not_unique_of_two
      (t1 := (271, 3)) (t2 := (2081, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (181 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 183 := not_unique_of_two
      (t1 := (457, 5)) (t2 := (5581, 61))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (183 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 185 := not_unique_of_two
      (t1 := (277, 3)) (t2 := (647, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (185 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 187 := not_unique_of_two
      (t1 := (467, 5)) (t2 := (2711, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (187 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 189 := not_unique_of_two
      (t1 := (283, 3)) (t2 := (661, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (189 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 191 := not_unique_of_two
      (t1 := (3533, 37)) (t2 := (6971, 73))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (191 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 193 := not_unique_of_two
      (t1 := (1061, 11)) (t2 := (5693, 59))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (193 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 195 := not_unique_of_two
      (t1 := (487, 5)) (t2 := (1657, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (195 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 197 := not_unique_of_two
      (t1 := (1871, 19)) (t2 := (6599, 67))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (197 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 199 := not_unique_of_two
      (t1 := (4079, 41)) (t2 := (5273, 53))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (199 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 201 := not_unique_of_two
      (t1 := (2311, 23)) (t2 := (4723, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (201 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 203 := not_unique_of_two
      (t1 := (1319, 13)) (t2 := (18371, 181))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (203 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 205 := not_unique_of_two
      (t1 := (307, 3)) (t2 := (2357, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (205 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 207 := not_unique_of_two
      (t1 := (1759, 17)) (t2 := (3001, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (207 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 209 := not_unique_of_two
      (t1 := (313, 3)) (t2 := (4493, 43))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (209 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 211 := not_unique_of_two
      (t1 := (5591, 53)) (t2 := (18251, 173))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (211 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 213 := not_unique_of_two
      (t1 := (1171, 11)) (t2 := (3301, 31))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (213 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 215 := not_unique_of_two
      (t1 := (10427, 97)) (t2 := (11717, 109))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (215 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 217 := not_unique_of_two
      (t1 := (1193, 11)) (t2 := (5099, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (217 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 219 := not_unique_of_two
      (t1 := (547, 5)) (t2 := (1423, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (219 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 221 := not_unique_of_two
      (t1 := (331, 3)) (t2 := (773, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (221 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 223 := not_unique_of_two
      (t1 := (557, 5)) (t2 := (9923, 89))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (223 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 225 := not_unique_of_two
      (t1 := (337, 3)) (t2 := (787, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (225 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 227 := by
      refine unique_of_q_unique (p0 := 20543) (q0 := 181) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq
  · norm_num at hodd
  · have hnU : ¬ UniqueK 229 := not_unique_of_two
      (t1 := (1259, 11)) (t2 := (2633, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (229 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 231 := not_unique_of_two
      (t1 := (577, 5)) (t2 := (4273, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (231 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 233 := not_unique_of_two
      (t1 := (349, 3)) (t2 := (2213, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (233 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 235 := not_unique_of_two
      (t1 := (587, 5)) (t2 := (1997, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (235 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 237 := not_unique_of_two
      (t1 := (829, 7)) (t2 := (1303, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (237 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 239 := not_unique_of_two
      (t1 := (1553, 13)) (t2 := (4421, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (239 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 241 := not_unique_of_two
      (t1 := (7109, 59)) (t2 := (12893, 107))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (241 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 243 := not_unique_of_two
      (t1 := (607, 5)) (t2 := (1579, 13))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (243 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 245 := not_unique_of_two
      (t1 := (367, 3)) (t2 := (857, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (245 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 247 := not_unique_of_two
      (t1 := (617, 5)) (t2 := (2099, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (247 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 249 := not_unique_of_two
      (t1 := (373, 3)) (t2 := (5851, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (249 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 251 := not_unique_of_two
      (t1 := (4643, 37)) (t2 := (9161, 73))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (251 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 253 := not_unique_of_two
      (t1 := (379, 3)) (t2 := (2909, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (253 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 255 := not_unique_of_two
      (t1 := (1657, 13)) (t2 := (3697, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (255 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 257 := not_unique_of_two
      (t1 := (2441, 19)) (t2 := (8609, 67))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (257 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 259 := not_unique_of_two
      (t1 := (647, 5)) (t2 := (5309, 41))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (259 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 261 := not_unique_of_two
      (t1 := (3001, 23)) (t2 := (6133, 47))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (261 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 263 := not_unique_of_two
      (t1 := (1709, 13)) (t2 := (23801, 181))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (263 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 265 := not_unique_of_two
      (t1 := (397, 3)) (t2 := (7817, 59))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (265 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 267 := not_unique_of_two
      (t1 := (2269, 17)) (t2 := (14551, 109))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (267 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 269 := not_unique_of_two
      (t1 := (941, 7)) (t2 := (5783, 43))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (269 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 271 := not_unique_of_two
      (t1 := (677, 5)) (t2 := (3929, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (271 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 273 := not_unique_of_two
      (t1 := (409, 3)) (t2 := (2593, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (273 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 275 := not_unique_of_two
      (t1 := (1787, 13)) (t2 := (5087, 37))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (275 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 277 := not_unique_of_two
      (t1 := (1523, 11)) (t2 := (8171, 59))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (277 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 279 := not_unique_of_two
      (t1 := (2371, 17)) (t2 := (7393, 53))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (279 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 281 := not_unique_of_two
      (t1 := (421, 3)) (t2 := (983, 7))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (281 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 283 := not_unique_of_two
      (t1 := (5801, 41)) (t2 := (7499, 53))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (283 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 285 := not_unique_of_two
      (t1 := (997, 7)) (t2 := (1567, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (285 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 287 := not_unique_of_two
      (t1 := (5309, 37)) (t2 := (8753, 61))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (287 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 289 := not_unique_of_two
      (t1 := (433, 3)) (t2 := (3323, 23))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (289 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 291 := not_unique_of_two
      (t1 := (727, 5)) (t2 := (2473, 17))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (291 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 293 := not_unique_of_two
      (t1 := (439, 3)) (t2 := (6299, 43))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (293 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 295 := not_unique_of_two
      (t1 := (6047, 41)) (t2 := (7817, 53))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (295 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 297 := not_unique_of_two
      (t1 := (1039, 7)) (t2 := (4603, 31))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (297 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 299 := not_unique_of_two
      (t1 := (5531, 37)) (t2 := (27059, 181))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (299 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 301 := not_unique_of_two
      (t1 := (3461, 23)) (t2 := (12491, 83))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (301 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 303 := not_unique_of_two
      (t1 := (757, 5)) (t2 := (6211, 41))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (303 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 305 := not_unique_of_two
      (t1 := (457, 3)) (t2 := (2897, 19))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (305 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 307 := not_unique_of_two
      (t1 := (2609, 17)) (t2 := (4451, 29))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (307 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 309 := not_unique_of_two
      (t1 := (463, 3)) (t2 := (1699, 11))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (309 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have hnU : ¬ UniqueK 311 := not_unique_of_two
      (t1 := (11351, 73)) (t2 := (15083, 97))
      (by norm_num) (by norm_num) (by decide)
    have hnS : (311 : ℕ) ∉ S := by norm_num [S]
    constructor
    · intro h; exact absurd h hnU
    · intro h; exact absurd h hnS
  · norm_num at hodd
  · have huniq : UniqueK 313 := by
      refine unique_of_q_unique (p0 := 1721) (q0 := 11) ?_ ?_ ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · intro q hqlt hq hpq hpar
        interval_cases q <;> (norm_num at hq <;> norm_num at hpq <;> norm_num at hpar <;> norm_num)
    constructor
    · intro _; norm_num [S]
    · intro _; exact huniq

/-- Tail statement for odd `k > 313` which are prime. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → 313 < k → k.Prime → ¬ UniqueK k

/-- Tail statement for odd `k > 313` which are composite. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 313 < k → ¬ k.Prime → ¬ UniqueK k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292083.main := by
  intro h1 h2
  ext k
  constructor
  · rintro ⟨hodd, huniq⟩
    by_cases hk : k ≤ 313
    · exact (finite_part k hk hodd).mp huniq
    · have hgt : 313 < k := by omega
      by_cases hkp : k.Prime
      · exact absurd huniq (h1 k hodd hgt hkp)
      · exact absurd huniq (h2 k hodd hgt hkp)
  · intro hmem
    have hmem' := hmem
    simp at hmem'
    have hk : k ≤ 313 := by omega
    have hodd : Odd k := by
      rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨hodd, (finite_part k hk hodd).mpr hmem⟩

end OMA.R_oeis_a292083_R2
