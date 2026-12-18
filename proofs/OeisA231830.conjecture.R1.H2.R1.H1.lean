import OMAReductions.R_OeisA231830_conjecture_R1_H2_R1

-- Credit: @damred
-- Complementary residues have the same square modulo p.
private theorem square_complement (p a b : Nat) (h : a + b = p) :
    a ^ 2 % p = b ^ 2 % p := by
  have eq : a ^ 2 + p * b = b ^ 2 + p * a := by
    rw [← h, Nat.add_mul, Nat.add_mul, Nat.pow_two, Nat.pow_two, Nat.mul_comm b a]
    omega
  have e := congrArg (fun x => x % p) eq
  simpa only [Nat.add_mul_mod_self_left] using e

-- Before reaching p - 1, each orbit value is a nonzero square, with a
-- representative root between 1 and p / 2. Only oddness and the size bound are used.
private theorem orbit_bound (p : Nat) (odd : p % 4 = 1) (large : 4 < p) (r : Nat → Nat)
    (start : r 0 = 4) (step : ∀ i, r (i+1) = (r i * (r i + 1)^2) % p)
    (n : Nat) (hit : r n + 1 = p) : 2 * (n + 1) ≤ p - 1 := by
  have nonzero (i : Nat) (hi : i ≤ n) : r i ≠ 0 := by
    intro hz
    have stays (k : Nat) : r (i+k) = 0 := by
      induction k with
      | zero => exact hz
      | succ k ih => rw [← Nat.add_assoc, step, ih]; simp
    have endval := stays (n-i)
    rw [Nat.add_sub_of_le hi] at endval
    omega
  have first (i : Nat) (hi : i < n) : r i + 1 ≠ p := by
    intro h
    apply nonzero (i+1) hi
    rw [step, h, Nat.pow_two, ← Nat.mul_assoc, Nat.mul_mod_left]
  have distinct (i j : Nat) (lt : i < j) (hj : j ≤ n) : r i ≠ r j := by
    intro same
    have sync (k : Nat) : r (i+k) = r (j+k) := by
      induction k with
      | zero => exact same
      | succ k ih =>
        rw [← Nat.add_assoc, ← Nat.add_assoc j, step, step (j+k), ih]
    have endval := sync (n-j)
    rw [Nat.add_sub_of_le hj] at endval
    exact first (i+(n-j)) (by omega) (by rw [endval, hit])
  have square (i : Nat) : ∃ t : Nat, t ^ 2 % p = r i := by
    induction i with
    | zero =>
      refine ⟨2, ?_⟩
      rw [start]
      exact Nat.mod_eq_of_lt large
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t * (r i + 1), ?_⟩
      rw [Nat.mul_pow, step, ← ht, Nat.mul_mod (t^2),
        Nat.mul_mod (t^2 % p) ((t^2 % p + 1)^2), Nat.mod_mod]
  have small (i : Nat) : ∃ t : Nat, t ≤ p / 2 ∧ t ^ 2 % p = r i := by
    obtain ⟨t, ht⟩ := square i
    rw [Nat.pow_mod] at ht
    have hlt := Nat.mod_lt t (by omega : 0 < p)
    by_cases h : t % p ≤ p / 2
    · exact ⟨_, h, ht⟩
    · exact ⟨p - t % p, by omega, (square_complement p _ (t % p)
        (Nat.sub_add_cancel (Nat.le_of_lt hlt))).trans ht⟩
  let root (i : Nat) := (small i).choose
  have spec (i : Nat) : root i ≤ p / 2 ∧ root i ^ 2 % p = r i :=
    (small i).choose_spec
  let xs := (List.range (n+1)).map root
  have unique : xs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt eq
    apply distinct i j lt (by have := List.mem_range.mp hj; omega)
    rw [← (spec i).2, ← (spec j).2, eq]
  have incl : xs ⊆ (List.range (p / 2)).map Nat.succ := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hn := nonzero i (by have := List.mem_range.mp hi; omega)
    have h := spec i
    have nz : root i ≠ 0 := by
      intro he
      apply hn
      rw [← h.2, he]
      simp
    exact List.mem_map.mpr ⟨root i - 1, List.mem_range.mpr (by omega), by omega⟩
  have count := unique.length_le_of_subset incl
  simp only [xs, List.length_map, List.length_range] at count
  omega

theorem OMA.solution : OMA.R_OeisA231830_conjecture_R1_H2_R1.H1 := by
  intro p _ odd large r start step n hit
  exact orbit_bound p odd (by omega) r start step n hit
