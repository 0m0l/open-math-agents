import OMAReductions.R_oeis_a258139_R1

/-
  Every positive window of length six is proved to contain a number of the form
  p^2+q with p and q prime, for starting points n ≤ 40, by an explicit shift r
  and primes p, q.  The remaining claim is split into a finite range and an
  unbounded tail.
-/

namespace OMA.R_oeis_a258139_R1_H1_R1

private theorem witnesses_ok :
    ∀ t ∈ ([(1, 5, 2), (2, 4, 2), (3, 3, 2), (4, 2, 2), (5, 1, 2), (6, 0, 2), (7, 0, 2), (8, 1, 2), (9, 0, 2), (10, 1, 2), (11, 0, 2), (12, 0, 3), (13, 1, 3), (14, 0, 3), (15, 0, 2), (16, 0, 3), (17, 0, 2), (18, 2, 3), (19, 1, 3), (20, 0, 3), (21, 0, 2), (22, 0, 3), (23, 0, 2), (24, 2, 3), (25, 1, 3), (26, 0, 3), (27, 0, 2), (28, 0, 3), (29, 1, 5), (30, 0, 5), (31, 1, 3), (32, 0, 3), (33, 0, 2), (34, 1, 2), (35, 0, 2), (36, 0, 5), (37, 1, 3), (38, 0, 3), (39, 1, 3), (40, 0, 3)] : List (ℕ × ℕ × ℕ)),
      0 < t.1 ∧ t.1 ≤ 40 ∧ t.2.1 ≤ 5 ∧ t.2.2.Prime ∧
        (t.1 + t.2.1 - t.2.2 ^ 2).Prime ∧ t.2.2 ^ 2 < t.1 + t.2.1 := by
  decide +kernel

private theorem witnesses_complete :
    ∀ n : ℕ, 0 < n → n ≤ 40 →
      n ∈ (([(1, 5, 2), (2, 4, 2), (3, 3, 2), (4, 2, 2), (5, 1, 2), (6, 0, 2), (7, 0, 2), (8, 1, 2), (9, 0, 2), (10, 1, 2), (11, 0, 2), (12, 0, 3), (13, 1, 3), (14, 0, 3), (15, 0, 2), (16, 0, 3), (17, 0, 2), (18, 2, 3), (19, 1, 3), (20, 0, 3), (21, 0, 2), (22, 0, 3), (23, 0, 2), (24, 2, 3), (25, 1, 3), (26, 0, 3), (27, 0, 2), (28, 0, 3), (29, 1, 5), (30, 0, 5), (31, 1, 3), (32, 0, 3), (33, 0, 2), (34, 1, 2), (35, 0, 2), (36, 0, 5), (37, 1, 3), (38, 0, 3), (39, 1, 3), (40, 0, 3)] : List (ℕ × ℕ × ℕ)).map Prod.fst) := by
  intro n hn0 hn
  interval_cases n
  · exact List.mem_map.mpr ⟨(1, 5, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(2, 4, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(3, 3, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(4, 2, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(5, 1, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(6, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(7, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(8, 1, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(9, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(10, 1, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(11, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(12, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(13, 1, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(14, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(15, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(16, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(17, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(18, 2, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(19, 1, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(20, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(21, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(22, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(23, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(24, 2, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(25, 1, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(26, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(27, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(28, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(29, 1, 5), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(30, 0, 5), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(31, 1, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(32, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(33, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(34, 1, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(35, 0, 2), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(36, 0, 5), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(37, 1, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(38, 0, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(39, 1, 3), by decide, rfl⟩
  · exact List.mem_map.mpr ⟨(40, 0, 3), by decide, rfl⟩

private theorem from_witness {n r p : ℕ}
    (hr : r ≤ 5) (hp : p.Prime) (hlt : p ^ 2 < n + r)
    (hq : (n + r - p ^ 2).Prime) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r :=
  ⟨r, p, n + r - p ^ 2, hr, hp, hq, by omega⟩

private theorem finite_range :
    ∀ n : ℕ, 0 < n → n ≤ 40 →
      ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  intro n hn0 hn
  have hmem := witnesses_complete n hn0 hn
  obtain ⟨t, ht, htn⟩ := List.mem_map.mp hmem
  have hok := witnesses_ok t ht
  rw [htn] at hok
  exact from_witness (r := t.2.1) (p := t.2.2)
    hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.2 hok.2.2.2.2.1

/-- Every positive length-six window starting at n with 40 < n ≤ 400 contains p^2+q. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 40 < n → n ≤ 400 →
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

/-- Every positive length-six window starting at n > 400 contains p^2+q. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 400 < n →
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 40 n with hgt | hle
  · rcases Nat.lt_or_ge 400 n with hgt2 | hle2
    · exact h2 n hn hgt2
    · exact h1 n hn hgt hle2
  · exact finite_range n hn hle

end OMA.R_oeis_a258139_R1_H1_R1
