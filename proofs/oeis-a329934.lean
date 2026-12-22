import OMAStatements.S_oeis_a329934

/-
Suppose term n is at most C log2 n for n at least N. Let A bound the first N terms, s = 4 C + A + 2
and B = 4 C s + A + 2. Every term up to index 2^(4 s) is below B, and each value occurs at most B times
among the first B^2 + 2 entries, since a repeated value v makes the next term at least its count.
So these B^2 + 2 entries, all below B, fit into B * B slots, a contradiction; here B^2 + 3 is at most
(s + 1)^4, which is at most 2^(4 s).
-/

open OMA.S_oeis_a329934 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329934.main) := by
  intro ⟨C, N, _, h⟩
  have l (m) : (reverseTerms m).length = m + 2 := by induction m <;> simp [reverseTerms, *]
  set A := (range N).sup term
  set s := 4 * C + A + 2 with q
  set B := C * (s * 4) + A + 2 with p
  have b (n) (o : n ≤ 2 ^ (s * 4)) : term n < B := by
    have := Nat.mul_le_mul_left C (Nat.log_pow one_lt_two _ ▸ Nat.log_monotone o)
    have := h n
    have := @le_sup _ _ _ _ (range N) term n ∘ mem_range.2
    omega
  have : B * B + 3 ≤ 2 ^ (s * 4) := by rw [pow_mul]; nlinarith [Nat.pow_le_pow_left s.lt_two_pow_self 4, (by nlinarith : B ≤ s * s)]
  have E (m) : m ≤ B * B → ∀ v ∈ (reverseTerms m : Multiset ℕ), v ∈ range B := m.rec (by simp [reverseTerms]; omega) fun m i _ => List.forall_mem_cons.2 ⟨mem_range.2 (b (m + 3) (by omega)), i (by omega)⟩
  have c (m) : m ≤ B * B → ∀ v, (reverseTerms m).count v ≤ B := m.rec (fun _ _ => List.count_le_length.trans le_add_self) fun m i _ v => if e : nextValue (reverseTerms m) = v then e ▸ le_self_add.trans (b (m + 4) (by omega)).le else (List.count_cons_of_ne e).trans_le (i (by omega) v)
  have := Multiset.sum_count_eq_card (E _ le_rfl)
  have := sum_le_card_nsmul (range B) _ B fun v _ => c _ le_rfl v
  simp [l] at *
  omega
