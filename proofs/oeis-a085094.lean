import OMAStatements.S_oeis_a085094

/-!
For OEIS A085094, take a positive exponent d for which 10^d is idempotent
modulo n. Start with 3d+1 nines and replace the digits in positions d and 2d
(counting from zero) by fours. They are mirror images, and adding one to the
result gives 10·(10^d)^3 - 5·(10^d)^2 - 5·10^d, which vanishes modulo n.
The earlier wrapping construction and first credited proof are in #20860
and #30894.
-/
-- Credit: @ANaka

private lemma idempotent_power {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ d : ℕ, 0 < d ∧ x ^ d * x ^ d = x ^ d := by
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (fun i : ℕ => Set.mem_univ (x ^ i)) Set.finite_univ
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hij
  let t := s + 1
  have h : x ^ i * x ^ t = x ^ i := by
    rw [← pow_add]
    exact he.symm
  have stable (k : ℕ) : x ^ i * (x ^ t) ^ k = x ^ i := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, h]
  let d := t * (i + 1)
  have hd : i ≤ d := by dsimp [d,t]; nlinarith
  refine ⟨d, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
  calc
    x ^ d * x ^ d = x ^ (d - i) * (x ^ i * (x ^ t) ^ (i+1)) := by
      rw [← pow_mul, ← mul_assoc, ← pow_add x (d-i) i, Nat.sub_add_cancel hd]
    _ = x ^ d := by rw [stable, ← pow_add, Nat.sub_add_cancel hd]

private def pattern (k : ℕ) : List ℕ :=
  List.replicate (k+1) 9 ++ (4 :: (List.replicate k 9 ++ (4 :: List.replicate (k+1) 9)))

private lemma nines (k : ℕ) : 10 ^ k = Nat.ofDigits 10 (List.replicate k 9) + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, List.replicate_succ, Nat.ofDigits_cons]; ring

private lemma value (k : ℕ) :
    Nat.ofDigits 10 (pattern k) + 1 + 5 * 10^(k+1) + 5 * (10^(k+1))^2 =
      10 * (10^(k+1))^3 := by
  simp only [pattern, Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_cons,
    List.replicate_succ, List.length_cons, pow_succ, nines k]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a085094.main := by
  intro n hn
  let : NeZero n := ⟨by omega⟩
  obtain ⟨_ | k, hd, h⟩ := idempotent_power (10 : ZMod n)
  · omega
  let P := Nat.ofDigits 10 (pattern k)
  have v : P + 1 + 5 * 10^(k+1) + 5 * (10^(k+1))^2 = 10 * (10^(k+1))^3 := value k
  have hv := congrArg (fun a : ℕ => (a : ZMod n)) v
  push_cast at hv
  have hdiv : n ∣ P+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination hv + 10 * ((10 : ZMod n) ^ (k+1)) * h + 5 * h
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp at hm), ?_⟩
  change (Nat.digits 10 (n*m-1)).reverse = _
  rw [← hm, Nat.add_sub_cancel, show P = Nat.ofDigits 10 (pattern k) from rfl]
  have digits (a : ℕ) (ha : a ∈ pattern k) : a = 4 ∨ a = 9 := by
    simp [pattern] at ha
    aesop
  rw [Nat.digits_ofDigits 10 (by decide) _ (fun a ha => by rcases digits _ ha with h | h <;> omega)
    (fun hn => by rcases digits _ (List.getLast_mem hn) with h | h <;> omega)]
  simp [pattern, List.append_assoc]
