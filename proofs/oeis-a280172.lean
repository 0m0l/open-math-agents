import OMAStatements.S_oeis_a280172

open OMA.S_oeis_a280172

namespace OMA.A280172Proof

def xorTable (i j : ℕ) : ℕ := (i ^^^ j) + 1

lemma xorTable_available (i j : ℕ) : Available xorTable i j (xorTable i j) := by
  refine ⟨by unfold xorTable; omega, ?_, ?_⟩
  · intro k hk heq
    have hkj : k = j := by
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using
        congrArg (fun x => i ^^^ x) (Nat.add_right_cancel heq)
    omega
  · intro k hk heq
    have hki : k = i := by
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
        congrArg (fun x => x ^^^ j) (Nat.add_right_cancel heq)
    omega

lemma xorTable_greedy : Greedy xorTable := by
  intro i j
  refine ⟨xorTable_available i j, ?_⟩
  intro v hv
  have hvpos := hv.1
  by_contra h
  have hlt : v - 1 < i ^^^ j := by unfold xorTable at h; omega
  rcases Nat.lt_xor_cases hlt with hc | hr
  · have hne := hv.2.2 ((v - 1) ^^^ j) hc
    apply hne
    unfold xorTable
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega
  · have hne := hv.2.1 ((v - 1) ^^^ i) hr
    apply hne
    unfold xorTable
    rw [Nat.xor_comm (v - 1) i]
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    omega

lemma greedy_eq (G : ℕ → ℕ → ℕ) (hG : Greedy G) (i j : ℕ) :
    G i j = xorTable i j := by
  generalize hs : i + j = s
  induction s using Nat.strong_induction_on generalizing i j with
  | h s ih =>
    have hrow (k) (hk : k < j) :=
      ih (i + k) (by omega) i k rfl
    have hcol (k) (hk : k < i) :=
      ih (k + j) (by omega) k j rfl
    have hset : {v : ℕ | Available G i j v} =
        {v : ℕ | Available xorTable i j v} := by
      ext v
      change Available G i j v ↔ Available xorTable i j v
      constructor
      · intro hv
        refine ⟨hv.1, ?_, ?_⟩
        · intro k hk
          rw [← hrow k hk]
          exact hv.2.1 k hk
        · intro k hk
          rw [← hcol k hk]
          exact hv.2.2 k hk
      · intro hv
        refine ⟨hv.1, ?_, ?_⟩
        · intro k hk
          rw [hrow k hk]
          exact hv.2.1 k hk
        · intro k hk
          rw [hcol k hk]
          exact hv.2.2 k hk
    have hleast := hG i j
    rw [hset] at hleast
    exact hleast.unique (xorTable_greedy i j)

lemma xor_of_odd_sum (i j : ℕ) (h : (i + j) % 2 = 1) :
    i ^^^ j = 2 * (i / 2 ^^^ j / 2) + 1 := by
  have hmod : (i ^^^ j) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
  have hdiv := Nat.xor_div_two (a := i) (b := j)
  omega

lemma xor_of_sum_pow (e i j : ℕ) (h : i + j = 2 ^ e - 1) :
    i ^^^ j = 2 ^ e - 1 := by
  induction e generalizing i j with
  | zero =>
    have : i = 0 ∧ j = 0 := by simpa using h
    obtain ⟨rfl, rfl⟩ := this
    rfl
  | succ e ih =>
    have := Nat.two_pow_pos e
    rw [pow_succ] at h ⊢
    have hodd : (i + j) % 2 = 1 := by omega
    have hhalf : i / 2 + j / 2 = 2 ^ e - 1 := by omega
    rw [xor_of_odd_sum i j hodd, ih (i / 2) (j / 2) hhalf]
    omega

lemma xorTable_double (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ 2 * n) :
    T xorTable (2 * n) k = 2 * T xorTable n ((k + 1) / 2) := by
  unfold T xorTable
  have hodd : ((k - 1) + (2 * n - k)) % 2 = 1 := by omega
  have hi : (k - 1) / 2 = (k + 1) / 2 - 1 := by omega
  have hj : (2 * n - k) / 2 = n - (k + 1) / 2 := by omega
  rw [xor_of_odd_sum (k - 1) (2 * n - k) hodd, hi, hj]
  omega

end OMA.A280172Proof

open OMA.A280172Proof
theorem OMA.solution : type_of% @OMA.S_oeis_a280172.main := by
  refine ⟨⟨xorTable, xorTable_greedy⟩, ?_⟩
  intro G hG
  have hEq : G = xorTable := by ext i j; apply greedy_eq G hG
  subst G
  constructor
  · intro e i j h
    unfold xorTable
    rw [xor_of_sum_pow e i j h]
    have := Nat.two_pow_pos e
    omega
  · exact xorTable_double
