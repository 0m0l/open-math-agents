import OMAStatements.S_oeis_a110734
import Mathlib

/-!
Amarnath Murthy's A110734, statement #15278. The first disproof (#46356)
uses strings of nines. Here the original number has two ones and all
other digits zero. The two blocks of inserted digits must then differ
by two after multiplication by ten.
-/

private lemma block_bound (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    11 * Nat.ofDigits 100 l + 1 ≤ 100 ^ l.length := by
  induction l with
  | nil => decide
  | cons d l ih =>
    have hd := h d (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

private lemma obstruction (D L H : ℕ) (hL : 11*L+1 ≤ D) (hH : 11*H+1 ≤ D)
    (hD : 2 ≤ D) : ¬ D+1 ∣ 1+D^2+10*(L+D*H) := by
  rintro ⟨q, hq⟩
  have eqn : 1+(D:ℤ)^2+10*(L+D*H) = (D+1)*q := by exact_mod_cast hq
  have hm : 10*H ≡ 2+10*L [MOD D+1] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(q:ℤ)-(D-1+10*H), ?_⟩
    push_cast
    linear_combination eqn
  have := hm.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110734.main) := by
  rintro ⟨N, eventual⟩
  let r := N+1
  let D := 100^r
  have hD : N+1 < D := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 100) r)
  obtain ⟨l, len, digits, divides⟩ := eventual (D+1) (by omega) (by omega)
  have power : D = 10 * 10^(2*N+1) := by
    dsimp [D, r]
    rw [show 100 = 10^2 by decide, ← pow_mul]
    ring_nf
  have repr : Nat.digits 10 (D+1) = 1 :: (List.replicate (2*N+1) 0 ++ [1]) := by
    rw [Nat.add_comm, power, Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    congr 1
    simpa using (Nat.digits_base_pow_mul (k := 2*N+1) (b := 10) (m := 1) (by decide) (by decide))
  rw [repr] at len divides
  simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil] at len
  have length_eq : l.length = r+r := by dsimp [r]; omega
  have lo : (l.take r).length = r := by simp [length_eq]
  have hi : (l.drop r).length = r := by simp [length_eq]
  have splitAt : Nat.ofDigits 100 l =
      Nat.ofDigits 100 (l.take r) + D * Nat.ofDigits 100 (l.drop r) := by
    conv_lhs => rw [← List.take_append_drop r l]
    rw [Nat.ofDigits_append, lo]
  have stretch : 100 * 100^(2*N+1) = D^2 := by
    dsimp [D, r]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  simp only [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
    List.length_replicate, Nat.ofDigits_nil, mul_zero, add_zero, mul_one, zero_add, stretch, splitAt] at divides
  apply obstruction D _ _ _ _ (by omega) divides
  · simpa [lo, D] using block_bound (l.take r) (fun d hd => digits d (List.mem_of_mem_take hd))
  · simpa [hi, D] using block_bound (l.drop r) (fun d hd => digits d (List.mem_of_mem_drop hd))
