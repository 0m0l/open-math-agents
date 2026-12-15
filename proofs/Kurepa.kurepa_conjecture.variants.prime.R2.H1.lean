import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R2

/- Credit: @bigdegenenergy -/

private def residues (p n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl
    (fun (a : ℕ × ℕ) k => ((a.1 * (k + 1)) % p, (a.2 + a.1) % p))
    (1 % p, 0)

private theorem residues_spec (p n : ℕ) :
    residues p n = (n.factorial % p, Kurepa.left_factorial n % p) := by
  induction n with
  | zero => simp [residues, Kurepa.left_factorial]
  | succ n ih =>
    unfold residues at ih ⊢
    rw [List.range_succ, List.foldl_concat, ih]
    simp only [Kurepa.left_factorial, Finset.sum_range_succ, Nat.factorial_succ, Prod.mk.injEq]
    constructor
    · rw [Nat.mul_comm (n + 1), Nat.mod_mul_mod]
    · simp only [Nat.mod_add_mod, Nat.add_mod_mod]

private def blockCheck (b : ℕ) : Bool :=
  (List.range' (100 * b) 100).all (fun p =>
    (p ≤ 2) || (List.range' 2 98).any (fun d => (d < p) && (p % d == 0)) ||
      (residues p p).2 != 0)

private theorem block_sound (b : ℕ) (h : blockCheck b = true)
    (p : ℕ) (hp : 2 < p) (hprime : p.Prime) (hb : p / 100 = b) :
    Kurepa.left_factorial p % p ≠ 0 := by
  have hmem : p ∈ List.range' (100 * b) 100 := by
    rw [List.mem_range']
    exact ⟨p % 100, by omega, by omega⟩
  have hcheck := List.all_eq_true.mp h p hmem
  have htrial : (List.range' 2 98).any (fun d => (d < p) && (p % d == 0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    obtain ⟨d, hd, hdiv⟩ := List.any_eq_true.mp hall
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
    have hd' : d ≠ 1 := by
      have := List.left_le_of_mem_range' hd
      omega
    have heq := (hprime.dvd_iff_eq hd').mp (Nat.dvd_of_mod_eq_zero hdiv.2)
    omega
  simpa [htrial, not_le.mpr hp, residues_spec] using hcheck

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem blocks_verified (b : ℕ) (hb : b < 100) : blockCheck b = true := by
  interval_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2.H1 := by
  intro p hp hlt hprime
  exact block_sound (p / 100) (blocks_verified _ (by omega)) p hp hprime rfl
