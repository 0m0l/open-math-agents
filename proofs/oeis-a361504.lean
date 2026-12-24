import OMAStatements.S_oeis_a361504

-- Problem: A361504, the inverse index sequence for A359804.
-- Credit: @wzwzwz9394
-- The six internal primes evolve by a finite projection. Each checked span
-- bounds all intermediate cursors. Separate counting estimates keep every
-- external selection below the internal cursors. An affine pair then forces
-- any given large prime by the Chinese remainder theorem.
namespace Replay
inductive R where
  | st (a b c d e f g h i : Nat)
  deriving DecidableEq
noncomputable def adv3 (c : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add c 3)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 6)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 9)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 12)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 15)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 18)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 21)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 24)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 27)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add c 30)) (fun _ _ => 0) (Nat.sub (Nat.gcd (Nat.add c 30) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 27) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 24) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 21) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 18) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 15) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 12) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 9) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 6) 385) 1))) (Nat.sub (Nat.gcd (Nat.add c 3) 385) 1))
noncomputable def adv5 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add d 5)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 10)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 15)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 20)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 25)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 30)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 35)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 40)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 45)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add d 50)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 50) 7) (Nat.sub (Nat.add d 50) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 50) 11) (Nat.sub (Nat.add d 50) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 45) 7) (Nat.sub (Nat.add d 45) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 45) 11) (Nat.sub (Nat.add d 45) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 40) 7) (Nat.sub (Nat.add d 40) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 40) 11) (Nat.sub (Nat.add d 40) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 35) 7) (Nat.sub (Nat.add d 35) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 35) 11) (Nat.sub (Nat.add d 35) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 30) 7) (Nat.sub (Nat.add d 30) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 30) 11) (Nat.sub (Nat.add d 30) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 25) 7) (Nat.sub (Nat.add d 25) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 25) 11) (Nat.sub (Nat.add d 25) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 20) 7) (Nat.sub (Nat.add d 20) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 20) 11) (Nat.sub (Nat.add d 20) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 15) 7) (Nat.sub (Nat.add d 15) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 15) 11) (Nat.sub (Nat.add d 15) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 10) 7) (Nat.sub (Nat.add d 10) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 10) 11) (Nat.sub (Nat.add d 10) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 5) 7) (Nat.sub (Nat.add d 5) e))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add d 5) 11) (Nat.sub (Nat.add d 5) f)))))
noncomputable def adv7 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add e 7)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 14)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 21)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 28)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 35)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 42)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 49)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 56)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 63)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add e 70)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 70) 5) (Nat.sub (Nat.add e 70) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 70) 11) (Nat.sub (Nat.add e 70) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 63) 5) (Nat.sub (Nat.add e 63) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 63) 11) (Nat.sub (Nat.add e 63) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 56) 5) (Nat.sub (Nat.add e 56) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 56) 11) (Nat.sub (Nat.add e 56) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 49) 5) (Nat.sub (Nat.add e 49) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 49) 11) (Nat.sub (Nat.add e 49) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 42) 5) (Nat.sub (Nat.add e 42) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 42) 11) (Nat.sub (Nat.add e 42) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 35) 5) (Nat.sub (Nat.add e 35) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 35) 11) (Nat.sub (Nat.add e 35) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 28) 5) (Nat.sub (Nat.add e 28) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 28) 11) (Nat.sub (Nat.add e 28) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 21) 5) (Nat.sub (Nat.add e 21) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 21) 11) (Nat.sub (Nat.add e 21) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 14) 5) (Nat.sub (Nat.add e 14) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 14) 11) (Nat.sub (Nat.add e 14) f)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 7) 5) (Nat.sub (Nat.add e 7) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add e 7) 11) (Nat.sub (Nat.add e 7) f)))))
noncomputable def adv11 (d e f : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add f 11)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 22)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 33)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 44)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 55)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 66)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 77)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 88)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 99)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add f 110)) (fun _ _ => 0) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 110) 5) (Nat.sub (Nat.add f 110) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 110) 7) (Nat.sub (Nat.add f 110) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 99) 5) (Nat.sub (Nat.add f 99) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 99) 7) (Nat.sub (Nat.add f 99) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 88) 5) (Nat.sub (Nat.add f 88) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 88) 7) (Nat.sub (Nat.add f 88) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 77) 5) (Nat.sub (Nat.add f 77) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 77) 7) (Nat.sub (Nat.add f 77) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 66) 5) (Nat.sub (Nat.add f 66) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 66) 7) (Nat.sub (Nat.add f 66) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 55) 5) (Nat.sub (Nat.add f 55) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 55) 7) (Nat.sub (Nat.add f 55) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 44) 5) (Nat.sub (Nat.add f 44) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 44) 7) (Nat.sub (Nat.add f 44) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 33) 5) (Nat.sub (Nat.add f 33) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 33) 7) (Nat.sub (Nat.add f 33) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 22) 5) (Nat.sub (Nat.add f 22) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 22) 7) (Nat.sub (Nat.add f 22) e)))))) (Nat.add (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 11) 5) (Nat.sub (Nat.add f 11) d))) (Nat.sub 1 (Nat.add (Nat.mod (Nat.add f 11) 7) (Nat.sub (Nat.add f 11) e)))))
noncomputable def adv13 (g : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) ((Nat.add g 13)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 26)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 39)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 52)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 65)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 78)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 91)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 104)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 117)) (fun _ _ => (Nat.rec (motive := fun _ => Nat) ((Nat.add g 130)) (fun _ _ => 0) (Nat.sub (Nat.gcd (Nat.add g 130) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 117) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 104) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 91) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 78) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 65) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 52) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 39) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 26) 1155) 1))) (Nat.sub (Nat.gcd (Nat.add g 13) 1155) 1))
noncomputable def step (s : R) : R :=
 R.rec (motive := fun _ => R) (fun a b c d e f g h i =>
   let t := Nat.mul a b
   (Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) ((Nat.rec (motive := fun _ => R) (R.st b 1 c d e f g h (Nat.add i 1)) (fun _ _ => let u := adv13 g; R.st b u c d e f u h i) (Nat.mod t 13))) (fun _ _ => let u := adv11 d e f; R.st b u c d e u g h i) (Nat.mod t 11))) (fun _ _ => let u := adv7 d e f; R.st b u c d u f g h i) (Nat.mod t 7))) (fun _ _ => let u := adv5 d e f; R.st b u c u e f g h i) (Nat.mod t 5))) (fun _ _ => let u := adv3 c; R.st b u u d e f g h i) (Nat.mod t 3))) (fun _ _ => R.st b 2 c d e f g (Nat.add h 1) i) (Nat.mod t 2))) s

noncomputable def run (k : Nat) (s : R) : R :=
 Nat.rec (motive := fun _ => R → R) step (fun _ f x => f (f x)) k s

end Replay

namespace A361504Closure

open OMA.S_oeis_a361504

noncomputable def item : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => OMA.S_oeis_a361504.next (terms i)

lemma first_pair (i : ℕ) :
    (terms i).getD 1 0 = item i ∧ (terms i).getD 0 0 = item (i + 1) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    rw [terms]
    exact ⟨ih.2, rfl⟩

lemma chooser_prime (x : ℕ) (hx : 0 < x) : (leastNonDivPrime x).Prime := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (x + 1)
  have h : ¬p ∣ x := fun hd ↦ (Nat.not_le_of_lt hp) (Nat.le_of_dvd hx hd)
  exact (Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ x}) ⟨p, hprime, h⟩).1

lemma choose_spec (i : ℕ) (hi : 0 < item i) (hj : 0 < item (i + 1)) :
    0 < item (i + 2) ∧
    leastNonDivPrime ((terms i).getD 1 0 * (terms i).getD 0 0) ∣ item (i + 2) ∧
    item (i + 2) ∉ terms i := by
  let p := leastNonDivPrime ((terms i).getD 1 0 * (terms i).getD 0 0)
  have hp : p.Prime := by
    apply chooser_prime
    rw [(first_pair i).1, (first_pair i).2]
    exact Nat.mul_pos hi hj
  have hgt : (terms i).sum < ((terms i).sum + 1) * p :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hp.pos)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ terms i})
    ⟨_, Nat.lt_of_le_of_lt (Nat.zero_le _) hgt, dvd_mul_left _ _,
      fun h ↦ hgt.not_ge (List.le_sum_of_mem h)⟩

lemma item_positive (i : ℕ) : 0 < item i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact Nat.zero_lt_succ 0
    | 1 => exact Nat.zero_lt_succ 1
    | j + 2 => exact (choose_spec j (ih j (by omega)) (ih (j + 1) (by omega))).1

lemma mem_terms {x k : ℕ} : x ∈ terms k ↔ ∃ i : ℕ, i < k + 2 ∧ item i = x := by
  induction k with
  | zero =>
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨0, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp [item]
  | succ k ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k + 2, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases he : i = k + 2
      · subst i
        exact .inl rfl
      · exact .inr ⟨i, by omega, rfl⟩

lemma item_ne {i j : ℕ} (h : i < j) : item i ≠ item j := by
  match j with
  | 0 => omega
  | 1 =>
    have : i = 0 := by omega
    rw [this, item, item]
    decide
  | k + 2 =>
    intro he
    exact (choose_spec k (item_positive k) (item_positive (k + 1))).2.2
      (mem_terms.mpr ⟨i, h, he⟩)

lemma item_injective : Function.Injective item := by
  intro i j h
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (item_ne h' h).elim
  · exact h'
  · exact (item_ne h' h.symm).elim

lemma length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [terms, List.length_cons, ih]

lemma reverse_terms {i k : ℕ} (hi : i < k + 2) : (terms k).reverse.getD i 0 = item i := by
  induction k with
  | zero => interval_cases i <;> rfl
  | succ k ih =>
    rw [terms, List.reverse_cons]
    by_cases h : i < k + 2
    · rw [List.getD_append _ _ _ _ (by simpa [length_terms] using h)]
      exact ih h
    · have he : i = k + 2 := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
        length_terms, Nat.sub_self]
      rfl

lemma source_item (i : ℕ) : A359804 (i + 1) = item i := by
  rw [A359804, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  exact reverse_terms (by omega)

lemma inverse_item (i : ℕ) : a (item i) = (↑(i + 1) : ℤ) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ A359804 k = item i :=
    ⟨i + 1, by omega, source_item i⟩
  rw [a, dif_pos hex]
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have h3 : item (Nat.find hex - 1) = item i := by
    rw [← source_item, Nat.sub_add_cancel h1, h2]
  have he : Nat.find hex = i + 1 := by
    have := item_injective h3
    omega
  rw [he]

theorem closure
    (h : ∀ p : ℕ, p.Prime → ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧
      leastNonDivPrime ((terms k).getD 1 0 * (terms k).getD 0 0) = p) :
    type_of% @OMA.S_oeis_a361504.main := by
  have covered (n : ℕ) (hn : 1 ≤ n) : ∃ i, item i = n := by
    by_cases h1 : n = 1
    · exact ⟨0, h1.symm⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨B, hB⟩ := ((Set.finite_Iic n).preimage item_injective.injOn).bddAbove
    obtain ⟨k, hk, he⟩ := h p hp B
    by_cases hm : n ∈ terms k
    · obtain ⟨i, _, hi⟩ := mem_terms.mp hm
      exact ⟨i, hi⟩
    · have hu : item (k + 2) ≤ n := by
        rw [item, OMA.S_oeis_a361504.next, he]
        exact Nat.sInf_le (s := {m : ℕ | 0 < m ∧ p ∣ m ∧ m ∉ terms k}) ⟨hn, hd, hm⟩
      have : k + 2 ≤ B := hB (show k + 2 ∈ item ⁻¹' Set.Iic n from hu)
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ := covered n hn
    show 1 ≤ a (item i)
    rw [inverse_item]
    omega
  · intro m hm n hn he
    obtain ⟨i, rfl⟩ := covered m hm
    obtain ⟨j, rfl⟩ := covered n hn
    rw [inverse_item, inverse_item] at he
    exact congrArg item (by omega)
  · intro z hz
    change 1 ≤ z at hz
    refine ⟨item (z.toNat - 1), item_positive _, ?_⟩
    rw [inverse_item]
    omega

end A361504Closure

namespace A361504Closure

open OMA.S_oeis_a361504

/-- The next prime after the prefix of length k+2. -/
noncomputable def selected (k : ℕ) : ℕ :=
  leastNonDivPrime ((terms k).getD 1 0 * (terms k).getD 0 0)

/-- Last output selected by p, including the initial 2 as a 2-step. -/
noncomputable def b : ℕ → ℕ → ℕ
  | 0, p => if p = 2 then 2 else 0
  | k + 1, p => if p = selected k then item (k + 2) else b k p

lemma selected_item (k : ℕ) : selected k = leastNonDivPrime (item k * item (k + 1)) := by
  rw [selected, (first_pair k).1, (first_pair k).2]

lemma selected_spec (k : ℕ) :
    (selected k).Prime ∧ ¬selected k ∣ item k * item (k + 1) := by
  rw [selected_item]
  have hpos := Nat.mul_pos (item_positive k) (item_positive (k + 1))
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (item k * item (k + 1) + 1)
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ ¬p ∣ item k * item (k + 1)})
    ⟨p, hprime, fun hd ↦ (Nat.not_le_of_lt hp) (Nat.le_of_dvd hpos hd)⟩

lemma selected_prime (k : ℕ) : (selected k).Prime := (selected_spec k).1

lemma smaller_dvd {k q : ℕ} (hq : q.Prime) (hlt : q < selected k) :
    q ∣ item k * item (k + 1) := by
  by_contra hn
  rw [selected_item] at hlt
  exact hlt.not_ge (Nat.sInf_le (s := {p : ℕ | p.Prime ∧ ¬p ∣ item k * item (k + 1)}) ⟨hq, hn⟩)

lemma selected_eq_iff {k p : ℕ} (hp : p.Prime) :
    selected k = p ↔ ¬p ∣ item k * item (k + 1) ∧
      ∀ q : ℕ, q.Prime → q < p → q ∣ item k * item (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨(selected_spec k).2, fun _ hq hl ↦ smaller_dvd hq hl⟩
  · rintro ⟨hn, hall⟩
    apply le_antisymm
    · rw [selected_item]
      exact Nat.sInf_le (s := {q : ℕ | q.Prime ∧ ¬q ∣ item k * item (k + 1)}) ⟨hp, hn⟩
    · exact le_of_not_gt fun h ↦ (selected_spec k).2 (hall _ (selected_prime k) h)

lemma selected_dvd (k : ℕ) : selected k ∣ item (k + 2) :=
  (choose_spec k (item_positive k) (item_positive (k + 1))).2.1

lemma next_fresh (k : ℕ) : item (k + 2) ∉ terms k :=
  (choose_spec k (item_positive k) (item_positive (k + 1))).2.2

lemma next_le {k v : ℕ} (hv : 0 < v) (hd : selected k ∣ v) (hf : v ∉ terms k) :
    item (k + 2) ≤ v :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ selected k ∣ u ∧ u ∉ terms k}) ⟨hv, hd, hf⟩

lemma before_next {k v : ℕ} (hv : 0 < v) (hd : selected k ∣ v) (hl : v < item (k + 2)) :
    v ∈ terms k :=
  by_contra fun h ↦ hl.not_ge (next_le hv hd h)

lemma b_zero (p : ℕ) : b 0 p = if p = 2 then 2 else 0 := by rw [b]

lemma b_succ (k p : ℕ) :
    b (k + 1) p = if p = selected k then item (k + 2) else b k p := by rw [b]

lemma b_update {k p : ℕ} (h : selected k = p) : b (k + 1) p = item (k + 2) := by
  rw [b_succ, if_pos h.symm]

lemma b_stays {k p : ℕ} (h : p ≠ selected k) : b (k + 1) p = b k p := by
  rw [b_succ, if_neg h]

lemma b_dvd (k p : ℕ) : p ∣ b k p := by
  induction k with
  | zero =>
    rw [b_zero]
    split
    · subst p
      exact dvd_refl _
    · exact dvd_zero _
  | succ k ih =>
    by_cases he : p = selected k
    · subst p
      rw [b_update rfl]
      exact selected_dvd k
    · rwa [b_stays he]

lemma b_covers {k p x : ℕ} (hx : 0 < x) (hd : p ∣ x) (hl : x ≤ b k p) :
    x ∈ terms k := by
  induction k with
  | zero =>
    rw [b_zero] at hl
    split at hl
    · subst p
      have : x = 2 := by omega
      rw [this, terms]
      simp
    · omega
  | succ k ih =>
    rw [terms, List.mem_cons]
    by_cases he : p = selected k
    · subst p
      rw [b_update rfl] at hl
      rcases hl.eq_or_lt with he | hlt
      · exact .inl he
      · exact .inr (before_next hx hd hlt)
    · rw [b_stays he] at hl
      exact .inr (ih hl)

lemma b_lt_next {k q : ℕ} (hd : q ∣ item (k + 2)) : b k q < item (k + 2) :=
  lt_of_not_ge fun hl ↦ next_fresh k (b_covers (item_positive _) hd hl)

lemma b_lt_updated {k p : ℕ} (h : selected k = p) : b k p < b (k + 1) p := by
  subst p
  rw [b_update rfl]
  exact b_lt_next (selected_dvd k)

lemma b_mono (p : ℕ) : Monotone (fun k ↦ b k p) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases he : p = selected k
  · exact (b_lt_updated he.symm).le
  · exact (b_stays he).ge

/-- Formula (1), with k+2 terms and with the isolated first term made explicit. -/
theorem mem_iff {k x : ℕ} :
    x ∈ terms k ↔ x = 1 ∨ 0 < x ∧ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ x ≤ b k p := by
  constructor
  · induction k with
    | zero =>
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl)
      · exact .inr ⟨by decide, 2, Nat.prime_two, dvd_refl _, by simp [b_zero]⟩
      · exact .inl rfl
    | succ k ih =>
      rw [terms, List.mem_cons]
      rintro (rfl | hm)
      · exact .inr ⟨item_positive (k + 2), selected k, selected_prime k, selected_dvd k,
          (b_update (k := k) rfl).ge⟩
      · rcases ih hm with h | ⟨hx, p, hp, hd, hl⟩
        · exact .inl h
        · exact .inr ⟨hx, p, hp, hd, hl.trans (b_mono p (Nat.le_succ _))⟩
  · rintro (rfl | ⟨hx, p, _, hd, hl⟩)
    · exact mem_terms.mpr ⟨0, by omega, rfl⟩
    · exact b_covers hx hd hl

lemma fresh_iff {k x : ℕ} (hx : 1 < x) :
    x ∉ terms k ↔ ∀ p : ℕ, p.Prime → p ∣ x → b k p < x := by
  constructor
  · intro h p _ hd
    exact lt_of_not_ge fun hl ↦ h (b_covers (by omega) hd hl)
  · intro h hm
    rcases mem_iff.mp hm with he | ⟨_, p, hp, hd, hl⟩
    · omega
    · exact (h p hp hd).not_ge hl

/-- A previous step selected by p. For p = 2 the initial label counts too. -/
def recorded (k p x : ℕ) : Prop :=
  (p = 2 ∧ x = 2) ∨ ∃ i : ℕ, i < k ∧ selected i = p ∧ item (i + 2) = x

lemma b_record (k p : ℕ) : b k p = 0 ∨ recorded k p (b k p) := by
  induction k with
  | zero =>
    rw [b_zero]
    split
    · next h => exact .inr (.inl ⟨h, rfl⟩)
    · exact .inl rfl
  | succ k ih =>
    by_cases he : p = selected k
    · rw [b_update he.symm]
      exact .inr (.inr ⟨k, by omega, he.symm, rfl⟩)
    · rw [b_stays he]
      rcases ih with h | h | ⟨i, hi, hs, hx⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨i, by omega, hs, hx⟩)

lemma recorded_le {k p x : ℕ} (h : recorded k p x) : x ≤ b k p := by
  rcases h with ⟨rfl, rfl⟩ | ⟨i, hi, hs, rfl⟩
  · exact le_trans (by simp [b_zero] : 2 ≤ b 0 2) (b_mono 2 (Nat.zero_le _))
  · exact (b_update hs).ge.trans (b_mono p hi)

lemma b_greatest (k p : ℕ) : IsGreatest {x : ℕ | x = 0 ∨ recorded k p x} (b k p) := by
  refine ⟨b_record k p, ?_⟩
  rintro x (rfl | hx)
  · exact Nat.zero_le _
  · exact recorded_le hx

lemma selected_between {i j p : ℕ} (h : b i p < b j p) :
    ∃ k : ℕ, i ≤ k ∧ k < j ∧ selected k = p := by
  rcases b_record j p with hz | hr | ⟨k, hk, hs, he⟩
  · omega
  · have := recorded_le (k := i) (p := p) (x := b j p) (.inl hr)
    omega
  · refine ⟨k, ?_, hk, hs⟩
    by_contra! hki
    have := recorded_le (k := i) (p := p) (x := b j p) (.inr ⟨k, hki, hs, he⟩)
    omega

lemma selected_of_unbounded {p : ℕ} (h : ∀ N : ℕ, ∃ j : ℕ, N < b j p) :
    ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ selected k = p := by
  intro M
  obtain ⟨j, hj⟩ := h (b M p)
  obtain ⟨k, hk, _, hs⟩ := selected_between hj
  exact ⟨k, hk, hs⟩

end A361504Closure

namespace A361504Closure
open OMA.S_oeis_a361504

/-- Number of external steps in the first k+2 terms. -/
noncomputable def outside : ℕ → ℕ
  | 0 => 0
  | k + 1 => outside k + if 13 < selected k then 1 else 0

lemma outside_succ (k : ℕ) :
    outside (k + 1) = outside k + if 13 < selected k then 1 else 0 := by rw [outside]

lemma outside_card (k : ℕ) :
    outside k = ((Finset.range k).filter fun i ↦ 13 < selected i).card := by
  induction k with
  | zero => simp [outside]
  | succ k ih =>
    rw [outside_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : 13 < selected k
    · simp [h, Finset.card_insert_of_notMem]
    · simp [h]

/-- Every preceding external step produced an integer prime to 30030. -/
def rough (k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → 13 < selected i → (item (i + 2)).Coprime 30030

lemma rough_zero : rough 0 := by
  intro i h
  omega

lemma rough_succ {k : ℕ} (h : rough k)
    (hn : 13 < selected k → (item (k + 2)).Coprime 30030) : rough (k + 1) := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · exact h i hlt
  · exact hn

lemma next_eq_of_mem {k p v : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : v ∉ terms k) (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → x ∈ terms k) :
    item (k + 2) = v := by
  subst p
  refine le_antisymm (next_le (by omega) hd hf) (le_of_not_gt ?_)
  exact fun hl ↦ next_fresh k (hc _ (b_lt_next (selected_dvd k)) hl (selected_dvd k))

lemma next_eq_of_threshold {k p v : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : ∀ q : ℕ, q.Prime → q ∣ v → b k q < v)
    (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → x ∈ terms k) :
    item (k + 2) = v := by
  have hp : p.Prime := h ▸ selected_prime k
  have h1 : 1 < v := hp.one_lt.trans_le (Nat.le_of_dvd (by omega) hd)
  exact next_eq_of_mem h hv hd ((fresh_iff h1).mpr hf) hc

lemma next_eq_of_coprime {k p v D : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : v.Coprime D)
    (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → ¬x.Coprime D)
    (hhi : ∀ q : ℕ, q.Prime → q ∣ D → v ≤ b k q)
    (hlo : ∀ q : ℕ, q.Prime → ¬q ∣ D → b k q ≤ b k p) : item (k + 2) = v := by
  apply next_eq_of_threshold h hv hd
  · intro q hq hqv
    exact (hlo q hq (hq.coprime_iff_not_dvd.mp (hf.of_dvd_left hqv))).trans_lt hv
  · intro x h₁ h₂ hx
    obtain ⟨q, hq, hqx, hqD⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hc x h₁ h₂ hx)
    exact b_covers (by omega) hqx (h₂.le.trans (hhi q hq hqD))

/-- Availability after accounting for the coupled group of primes. -/
def available (k x : ℕ) : Prop :=
  (5 ∣ x → b k 5 < x) ∧ (7 ∣ x → b k 7 < x) ∧ (11 ∣ x → b k 11 < x)

lemma next_eq_of_coupled {k p v : ℕ} (h : selected k = p) (hv : b k p < v) (hd : p ∣ v)
    (hf : available k v)
    (hc : ∀ x : ℕ, b k p < x → x < v → p ∣ x → ¬available k x)
    (hlo : ∀ q : ℕ, q.Prime → q ≠ 5 → q ≠ 7 → q ≠ 11 → b k q ≤ b k p) :
    item (k + 2) = v := by
  apply next_eq_of_threshold h hv hd
  · intro q hq hqv
    by_cases h5 : q = 5
    · subst q
      exact hf.1 hqv
    by_cases h7 : q = 7
    · subst q
      exact hf.2.1 hqv
    by_cases h11 : q = 11
    · subst q
      exact hf.2.2 hqv
    exact (hlo q hq h5 h7 h11).trans_lt hv
  · intro x h₁ h₂ hx
    by_contra hn
    apply hc x h₁ h₂ hx
    exact ⟨fun h5 ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) h5 hle),
      fun h7 ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) h7 hle),
      fun h11 ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) h11 hle)⟩

lemma next_coprime_of_covered {k D : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ∣ D → item (k + 2) ≤ b k q) :
    (item (k + 2)).Coprime D :=
  Nat.coprime_of_dvd fun q hq hd hqD ↦ (b_lt_next hd).not_ge (h q hq hqD)

end A361504Closure

namespace A361504CRT

open OMA.S_oeis_a361504

private def target (t : ℕ) : ℕ :=
  (13485780 + (404 * 30030) * t) * (7553962 + (226 * 30030) * t)

private theorem linear {q a b : ℕ} (hq : q.Prime) (hb : ¬ q ∣ b) :
    ∃ u : ℕ, q ∣ a + b * u := by
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_of_coprime (q * a - a)
    (hq.coprime_iff_not_dvd.mpr hb).symm hq.ne_zero
  have h : b * u ≡ q * a - a [MOD q] := hu
  have he := h.add_left a
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left a hq.pos)] at he
  exact ⟨u, (he.dvd_iff (dvd_refl q)).mpr (dvd_mul_right q a)⟩

private theorem divisible {q : ℕ} (hq : q.Prime) : ∃ u : ℕ, q ∣ target u := by
  by_cases h₁ : q ∣ 404 * 30030
  · by_cases h₂ : q ∣ 226 * 30030
    · exact ⟨0, (Nat.dvd_gcd h₁ h₂).trans (by decide)⟩
    · obtain ⟨u, hu⟩ := linear (a := 7553962) hq h₂
      exact ⟨u, dvd_mul_of_dvd_right hu _⟩
  · obtain ⟨u, hu⟩ := linear (a := 13485780) hq h₁
    exact ⟨u, dvd_mul_of_dvd_left hu _⟩

private theorem avoids {p : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) :
    ∃ u : ℕ, ¬ p ∣ target u := by
  by_cases h₀ : p ∣ target 0
  · refine ⟨1, fun h₁ ↦ ?_⟩
    have h : p ∣ Nat.factorial 16 := (Nat.dvd_gcd h₀ h₁).trans (by decide)
    have := hp.dvd_factorial.mp h
    omega
  · exact ⟨0, h₀⟩

private theorem target_modEq {q a b : ℕ} (h : a ≡ b [MOD q]) :
    target a ≡ target b [MOD q] :=
  ((h.mul_left (404 * 30030)).add_left 13485780).mul
    ((h.mul_left (226 * 30030)).add_left 7553962)

theorem crt : ∀ p : ℕ, p.Prime → 17 ≤ p → ∀ M : ℕ, ∃ t : ℕ, M ≤ t ∧
    leastNonDivPrime ((13485780 + (404 * 30030) * t) * (7553962 + (226 * 30030) * t)) = p := by
  intro p hp h17 M
  classical
  have localChoice : ∀ q : ℕ, ∃ u : ℕ, q.Prime → (q ∣ target u ↔ q ≠ p) := by
    intro q
    by_cases hq : q.Prime
    · by_cases h : q = p
      · subst q
        obtain ⟨u, hu⟩ := avoids hp h17
        exact ⟨u, fun _ ↦ by simp [hu]⟩
      · obtain ⟨u, hu⟩ := divisible hq
        exact ⟨u, fun _ ↦ by simp [hu, h]⟩
    · exact ⟨0, fun h ↦ (hq h).elim⟩
  choose residue hres using localChoice
  let S := (Finset.range (p + 1)).filter Nat.Prime
  have prime (q : ℕ) (hq : q ∈ S) : q.Prime := (Finset.mem_filter.mp hq).2
  have pairwise : (S : Set ℕ).Pairwise Nat.Coprime :=
    fun i hi j hj hne ↦ (Nat.coprime_primes (prime i hi) (prime j hj)).mpr hne
  obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset residue id S
    (fun q hq ↦ (prime q hq).ne_zero) pairwise
  let t := r + M * p.factorial
  have ht : t ≡ r [MOD p.factorial] := by
    exact (Nat.modEq_add_mul_modulus_iff.mpr (Nat.ModEq.refl r)).symm
  have spec (q : ℕ) (hq : q.Prime) (hle : q ≤ p) : q ∣ target t ↔ q ≠ p := by
    have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hqmod : t ≡ residue q [MOD q] :=
      (ht.of_dvd (Nat.dvd_factorial hq.pos hle)).trans (hr q hmem)
    exact ((target_modEq hqmod).dvd_iff (dvd_refl q)).trans (hres q hq)
  refine ⟨t, (Nat.le_mul_of_pos_right M (Nat.factorial_pos p)).trans (Nat.le_add_left _ _), ?_⟩
  let A := {q : ℕ | q.Prime ∧ ¬ q ∣ target t}
  have hpA : p ∈ A := ⟨hp, fun h ↦ (spec p hp le_rfl).mp h rfl⟩
  have hs : sInf A ∈ A := Nat.sInf_mem ⟨p, hpA⟩
  change sInf A = p
  exact by_contra fun h ↦ hs.2 ((spec _ hs.1 (Nat.sInf_le hpA)).mpr h)

end A361504CRT

namespace Replay

noncomputable def seek (f : ℕ → ℕ) (p x j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.rec (motive := fun _ => ℕ) (x+p*j)
      (fun _ _ => seek f p x (j+1) n) (f (x+p*j))

def legal (f : ℕ → ℕ) (p x y : ℕ) : Prop :=
  (∃ i : ℕ, 1 ≤ i ∧ i ≤ 10 ∧ y = x+p*i) ∧ f y = 0 ∧
    (∀ i : ℕ, 1 ≤ i → f (x+p*i) = 0 → y ≤ x+p*i)

lemma seek_good (f : ℕ → ℕ) (p x j n : ℕ)
    (h : ∃ i, j ≤ i ∧ i < j+n ∧ f (x+p*i) = 0) :
    (∃ i : ℕ, j ≤ i ∧ i < j+n ∧ seek f p x j n = x+p*i) ∧
     f (seek f p x j n) = 0 ∧
    (∀ i : ℕ, j ≤ i → f (x+p*i) = 0 → seek f p x j n ≤ x+p*i) := by
  induction n generalizing j with
  | zero => obtain ⟨i,h1,h2,_⟩ := h; omega
  | succ n ih =>
    rw [seek]
    cases he : f (x+p*j) with
    | zero =>
      exact ⟨⟨j, le_rfl, by omega, rfl⟩, he, fun _ hi _ => Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _⟩
    | succ k =>
      obtain ⟨i,h1,h2,hi⟩ := h
      have hij : j ≠ i := by rintro rfl; omega
      obtain ⟨⟨l,hl,hl',heq⟩,h0,hm⟩ := ih (j+1) ⟨i, by omega, by omega, hi⟩
      refine ⟨⟨l,by omega,by omega,heq⟩,h0,fun u hu hz => hm u ?_ hz⟩
      have : j ≠ u := by rintro rfl; omega
      omega

lemma seek_legal (f : ℕ → ℕ) (p x : ℕ) (h : ∃ i, 1 ≤ i ∧ i ≤ 10 ∧ f (x+p*i)=0) :
    legal f p x (seek f p x 1 10) := by
  obtain ⟨i,hi,hu,he⟩ := h
  obtain ⟨⟨l,hl,hl',eq⟩,h0,hm⟩ := seek_good f p x 1 10 ⟨i,hi,by omega,he⟩
  exact ⟨⟨l,hl,by omega,eq⟩,h0,hm⟩

def solo (m y : ℕ) := Nat.sub (Nat.gcd y m) 1
def duo (q r b c y : ℕ) := Nat.add (Nat.sub 1 (Nat.add (Nat.mod y q) (Nat.sub y b)))
       (Nat.sub 1 (Nat.add (Nat.mod y r) (Nat.sub y c)))

lemma wheel (p m x : ℕ) (hm : 0 < m)
    (h : ∀ u : Fin m, ∃ i : Fin 10, Nat.gcd (u.val + p*(i.val+1)) m = 1) :
    ∃ i, 1 ≤ i ∧ i ≤ 10 ∧ Nat.gcd (x+p*i) m=1 := by
  obtain ⟨i,hi⟩ := h ⟨x%m, Nat.mod_lt _ hm⟩
  refine ⟨i.val+1,by omega,by omega,?_⟩
  change Nat.gcd (x%m + p*(i.val+1)) m = 1 at hi
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod, Nat.mod_mod] at hi
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mod]
  exact hi


lemma both (q r y b c : ℕ) (hq : 1 < q) (hr : 1 < r) (hy : y.gcd (q*r) = 1) :
    duo q r b c y = 0 := by
  have h1 : y % q ≠ 0 := by
    intro h
    have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_mul_right q r)
    rw [hy] at t
    exact (Nat.not_le_of_lt hq) (Nat.le_of_dvd (by decide) t)
  have h2 : y % r ≠ 0 := by
    intro h
    have t := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_mul_left r q)
    rw [hy] at t
    exact (Nat.not_le_of_lt hr) (Nat.le_of_dvd (by decide) t)
  unfold duo
  change 1 - (y % q + (y-b)) + (1 - (y % r + (y-c))) = 0
  omega

lemma translate {f g : ℕ → ℕ} {p x y z a : ℕ}
    (hf : legal f p x y) (hg : legal g p (x+a) z) (he : ∀ i, g (i+a) = f i) :
    z = y + a := by
  obtain ⟨⟨i,hi,_,rfl⟩,hfy,hm⟩ := hf
  obtain ⟨⟨j,hj,_,rfl⟩,hgz,hn⟩ := hg
  rw [Nat.add_right_comm,he] at hgz
  have h := hm j hj hgz
  have l := hn i hi (by rw [Nat.add_right_comm,he,hfy])
  omega

lemma modShift (x m a : ℕ) (h : m ∣ a) : (x+a)%m = x%m := by
  obtain ⟨t,rfl⟩ := h
  exact Nat.add_mul_mod_self_left _ _ _

lemma soloShift (m a : ℕ) (h : m ∣ a) (i : ℕ) : solo m (i+a) = solo m i := by
  obtain ⟨t,rfl⟩ := h
  unfold solo
  rw [Nat.gcd_add_mul_left_left]

lemma duoShift (q r b c a : ℕ) (hq : q ∣ a) (hr : r ∣ a) (i : ℕ) :
    duo q r (b+a) (c+a) (i+a) = duo q r b c i := by
  change 1 - ((i+a)%q + (i+a-(b+a))) + (1 - ((i+a)%r+(i+a-(c+a)))) =
    1 - (i%q + (i-b)) + (1 - (i%r+(i-c)))
  rw [modShift i q a hq,modShift i r a hr,Nat.add_sub_add_right,Nat.add_sub_add_right]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv3_legal (c : ℕ) : legal (solo 385) 3 c (adv3 c) := by
  change legal _ _ _ (seek (solo 385) 3 c 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 3 385 c (by decide) (by decide +kernel)
  exact ⟨i,a,b,by simp [solo,h]⟩
theorem adv3_shift (c t : ℕ) :
    adv3 (c + (277*30030)*t) = adv3 c + (277*30030)*t := by
  apply translate (adv3_legal c) (adv3_legal (c + (277*30030)*t))
  exact soloShift 385 _ (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv5_legal (d e f : ℕ) : legal (duo 7 11 e f) 5 d (adv5 d e f) := by
  change legal _ _ _ (seek (duo 7 11 e f) 5 d 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 5 77 d (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 7 11 _ _ _ (by decide) (by decide) h⟩
theorem adv5_shift (d e f t : ℕ) :
    adv5 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv5 d e f + (404*30030)*t := by
  apply translate (adv5_legal d e f) (adv5_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 7 11 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv7_legal (d e f : ℕ) : legal (duo 5 11 d f) 7 e (adv7 d e f) := by
  change legal _ _ _ (seek (duo 5 11 d f) 7 e 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 7 55 e (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 5 11 _ _ _ (by decide) (by decide) h⟩
theorem adv7_shift (d e f t : ℕ) :
    adv7 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv7 d e f + (404*30030)*t := by
  apply translate (adv7_legal d e f) (adv7_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 5 11 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv11_legal (d e f : ℕ) : legal (duo 5 7 d e) 11 f (adv11 d e f) := by
  change legal _ _ _ (seek (duo 5 7 d e) 11 f 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 11 35 f (by decide) (by decide +kernel)
  exact ⟨i,a,b,both 5 7 _ _ _ (by decide) (by decide) h⟩
theorem adv11_shift (d e f t : ℕ) :
    adv11 (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t) = adv11 d e f + (404*30030)*t := by
  apply translate (adv11_legal d e f) (adv11_legal (d + (404*30030)*t) (e + (404*30030)*t) (f + (404*30030)*t))
  exact duoShift 5 7 _ _ _ (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem adv13_legal (g : ℕ) : legal (solo 1155) 13 g (adv13 g) := by
  change legal _ _ _ (seek (solo 1155) 13 g 1 10)
  apply seek_legal
  obtain ⟨i,a,b,h⟩ := wheel 13 1155 g (by decide) (by decide +kernel)
  exact ⟨i,a,b,by simp [solo,h]⟩
theorem adv13_shift (g t : ℕ) :
    adv13 (g + (226*30030)*t) = adv13 g + (226*30030)*t := by
  apply translate (adv13_legal g) (adv13_legal (g + (226*30030)*t))
  exact soloShift 1155 _ (dvd_mul_of_dvd_left (by decide) _)

end Replay

namespace Replay
inductive Moves (t : ℕ) : R → R → Prop where
  | mk {a b a' b' c d e f g h i : ℕ}
      (ha : a ≡ a' [MOD 30030]) (hb : b ≡ b' [MOD 30030]) :
     Moves t (.st a b c d e f g h i)
       (.st a' b' (c+(277*30030)*t) (d+(404*30030)*t) (e+(404*30030)*t) (f+(404*30030)*t)
         (g+(226*30030)*t) (h+1077541*t) (i+43952*t))

lemma iteR (a b : R) (n : ℕ) :
    Nat.rec (motive := fun _ => R) a (fun _ _ => b) n = if n = 0 then a else b := by
  cases n <;> rfl

theorem step_eq (a b c d e f g h i : ℕ) :
    step (.st a b c d e f g h i) =
      if (a*b)%2 ≠ 0 then R.st b 2 c d e f g (h+1) i
      else if (a*b)%3 ≠ 0 then R.st b (adv3 c) (adv3 c) d e f g h i
      else if (a*b)%5 ≠ 0 then R.st b (adv5 d e f) c (adv5 d e f) e f g h i
      else if (a*b)%7 ≠ 0 then R.st b (adv7 d e f) c d (adv7 d e f) f g h i
      else if (a*b)%11 ≠ 0 then R.st b (adv11 d e f) c d e (adv11 d e f) g h i
      else if (a*b)%13 ≠ 0 then R.st b (adv13 g) c d e f (adv13 g) h i
      else R.st b 1 c d e f g h (i+1) := by
  simp only [step, iteR, Nat.mul_eq, Nat.add_eq, ne_eq, ite_not]
  rfl

lemma residue (x t m : ℕ) (h : 30030 ∣ m) : x ≡ x+m*t [MOD 30030] :=
  (modShift x _ _ (dvd_mul_of_dvd_left h t)).symm

theorem advance {s z : R} {t : ℕ} (hs : Moves t s z) : Moves t (step s) (step z) := by
  rcases hs with @⟨a,b,a',b',c,d,e,f,g,h,i,ha,hb⟩
  have hm (p : ℕ) (hp : p ∣ 30030) : a'*b'%p = a*b%p := ((ha.mul hb).of_dvd hp).symm
  rw [step_eq,step_eq,hm 2 (by decide),hm 3 (by decide),hm 5 (by decide),hm 7 (by decide),
    hm 11 (by decide),hm 13 (by decide)]
  split
  · rw [Nat.add_right_comm h (1077541*t) 1]; exact .mk hb (.refl _)
  split
  · rw [adv3_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv5_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv7_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv11_shift]; exact .mk hb (residue _ _ _ (by decide))
  split
  · rw [adv13_shift]; exact .mk hb (residue _ _ _ (by decide))
  · rw [Nat.add_right_comm i (43952*t) 1]; exact .mk hb (.refl _)

theorem many {t : ℕ} {s z : R} (hs : Moves t s z) (k : ℕ) :
    Moves t (step^[k] s) (step^[k] z) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact advance ih

lemma reflM (s : R) : Moves 0 s s := by
  cases s
  exact .mk (.refl _) (.refl _)

lemma compose {s y z : R} {t u : ℕ} (hs : Moves t s y) (hy : Moves u y z) :
    Moves (t+u) s z := by
  cases hs with
  | mk ha hb =>
    cases hy with
    | mk hc hd =>
      simp only [Nat.add_assoc, ← Nat.mul_add]
      exact .mk (ha.trans hc) (hb.trans hd)

noncomputable def seed := R.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827
theorem repeat_cycle (h : Moves 1 seed (step^[7636173] seed)) (t j : ℕ) :
    Moves t (step^[j] seed) (step^[j+7636173*t] seed) := by
  rw [Function.iterate_add_apply]
  apply many
  induction t with
  | zero => exact reflM _
  | succ t ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    exact compose ih (many h (7636173*t))
end Replay
namespace Replay
def Safe (n : ℕ) : R → Prop
  | .st _ _ c d e f g h i =>
    1020*n < 1000*c ∧ 1000*c < 1200*n ∧ 1450*n < 1000*d ∧ 1000*d < 1620*n ∧
    1450*n < 1000*e ∧ 1000*e < 1620*n ∧ 1450*n < 1000*f ∧ 1000*f < 1620*n ∧
    800*n < 1000*g ∧ 1000*g < 980*n ∧ 192*721*n+5553000 < 1001000*h ∧
    1001000*h+1357000 < 192*770*n ∧ 10000*i < 59*n ∧ (n ≤ 50000 → 10000*i < 58*n)
end Replay
namespace Replay
theorem iter_run (k : ℕ) (s : R) : step^[2^k] s = run k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_two,Function.iterate_add_apply, ih,ih]
    rfl
theorem join {a b c : R} {m n l : ℕ}
    (h : step^[m] a = b) (g : step^[n] b = c) (e : l = n+m) : step^[l] a = c := by
  rw [e, Function.iterate_add_apply,h,g]
theorem bridge {a b : R} {k n : ℕ}
    (h : run k a = b) (e : n = 2^k) : step^[n] a = b := by
  rw [e,iter_run,h]
end Replay
namespace Replay
def rises : R → R → Prop
 | .st _ _ c d e f g h i, .st _ _ C D E F G H I =>
  c ≤ C ∧ d ≤ D ∧ e ≤ E ∧ f ≤ F ∧ g ≤ G ∧ h ≤ H ∧ i ≤ I

lemma rises_trans {a b c : R} (h : rises a b) (g : rises b c) : rises a c := by
  cases a; cases b; cases c
  simp only [rises] at *
  rcases h with ⟨_,_,_,_,_,_,_⟩
  rcases g with ⟨_,_,_,_,_,_,_⟩
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

lemma rise_of_good {p x y : ℕ} {f : ℕ → ℕ} (h : legal f p x y) : x ≤ y := by
  obtain ⟨i,_,_,rfl⟩ := h.1
  omega

lemma rise_step (s : R) : rises s (step s) := by
  cases s with
  | st a b c d e f g h i =>
    have h3 := rise_of_good (adv3_legal c)
    have h5 := rise_of_good (adv5_legal d e f)
    have h7 := rise_of_good (adv7_legal d e f)
    have h11 := rise_of_good (adv11_legal d e f)
    have h13 := rise_of_good (adv13_legal g)
    rw [step_eq]
    repeat' first | split | simp only [rises,le_refl, and_true,h3,h5,h7,h11,h13,Nat.le_succ]

lemma rise_many (s : R) (m : ℕ) : rises s (step^[m] s) := by
  induction m with
  | zero => cases s; simp [rises]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact rises_trans ih (rise_step _)

def guard (n m : ℕ) : R → R → Bool
  | .st _ _ c d e f g h _, .st _ _ C D E F G H I =>
    decide (1020*m < 1000*c ∧ 1000*C < 1200*n ∧ 1450*m < 1000*d ∧ 1000*D < 1620*n ∧
      1450*m < 1000*e ∧ 1000*E < 1620*n ∧ 1450*m < 1000*f ∧ 1000*F < 1620*n ∧
      800*m < 1000*g ∧ 1000*G < 980*n ∧ 192*721*m+5553000 < 1001000*h ∧
      1001000*H+1357000 < 192*770*n ∧ 10000*I < 59*n ∧ (n ≤ 50000 → 10000*I < 58*n))

set_option maxHeartbeats 1000000 in
lemma guard_safe {s u z : R} {n i m : ℕ}
    (lo : n ≤ i) (hi : i ≤ m) (hs : rises s u) (hz : rises u z) (hg : guard n m s z = true) :
    Safe i u := by
  cases s; cases u; cases z
  simp only [guard,decide_eq_true_eq,rises,Safe] at *
  rcases hs with ⟨_,_,_,_,_,_,_⟩
  rcases hz with ⟨_,_,_,_,_,_,_⟩
  rcases hg with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,fun hh => ?_⟩
  have := hl (by omega)
  omega

structure Span (n m : ℕ) (s z : R) : Prop where
  le : n ≤ m
  eq : step^[m-n] s = z
  safe : ∀ i, n ≤ i → i ≤ m → Safe i (step^[i-n] s)

lemma leaf (n m : ℕ) {k : ℕ} {s z : R}
    (h : run k s = z) (e : n + 2^k = m) (hg : guard n m s z = true) : Span n m s z := by
  have he : step^[m-n] s = z := by rw [show m-n=2^k by rw [← e, Nat.add_sub_cancel_left],iter_run,h]
  refine ⟨e ▸ Nat.le_add_right n (2^k),he,fun i hi hj => guard_safe hi hj (rise_many s _) ?_ hg⟩
  rw [← he,show m-n = m-i+(i-n) by omega, Function.iterate_add_apply]
  exact rise_many _ _

lemma glue {n m l : ℕ} {s z y : R} (a : Span n m s z) (b : Span m l z y) : Span n l s y := by
  have h := a.le
  have k := b.le
  refine ⟨by omega,?_,fun i hi hj => ?_⟩
  · rw [show l-n = l-m+(m-n) by omega,Function.iterate_add_apply,a.eq,b.eq]
  · by_cases hm : i ≤ m
    · exact a.safe i hi hm
    · rw [show i-n = i-m+(m-n) by omega,Function.iterate_add_apply,a.eq]
      exact b.safe i (by omega) hj

set_option maxHeartbeats 1000000 in
lemma safe_move {n t : ℕ} {s z : R} (hs : Safe n s) (hm : Moves t s z) :
    Safe (n+7636173*t) z := by
  cases hm
  simp only [Safe] at *
  rcases hs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,fun hh => ?_⟩
  have := hl (by omega)
  omega
end Replay
namespace Replay
open A361504Closure
open OMA.S_oeis_a361504

noncomputable def initial := R.st 3523 6385 4332 6385 6384 6347 3523 567 17
noncomputable def before := R.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722

inductive aligned (k : ℕ) : R → Prop where
  | mk {a z c d e f g h i : ℕ} (he : b k 7 = e) (hg : b k 13 = g) :
    aligned k (.st a z c d e f g h i)

def follows : Prop := ∀ j : ℕ, aligned (3998+j) (step^[j] initial) ∧
    ∀ p : ℕ, p.Prime → p < 17 → 3998+j ≤ 2*b (3998+j) p

lemma lift_pair {k t a c d e f g h i z : ℕ} {s : R}
    (hrel : Moves t (.st a z c d e f g h i) s) (hs : aligned k s) :
    b k 7 = e + (404*30030)*t ∧ b k 13 = g + (226*30030)*t := by
  cases hrel
  cases hs with | mk he hg => exact ⟨he,hg⟩

lemma forced {k p : ℕ} (h : b k p < b (k+1) p) : item (k+2) = b (k+1) p := by
  rw [b_succ] at *
  split at h
  · split <;> rfl
  · omega

lemma shiftedH (h : follows) (hstart : step^[3455964] initial = seed) (j : ℕ) :
    aligned (3998+(j+3455964)) (step^[j] seed) ∧
    aligned (3998+(j+3455964)+1) (step (step^[j] seed)) ∧
    aligned (3998+(j+3455964)+1+1) (step (step (step^[j] seed))) := by
  have align (i : ℕ) : aligned (3998+i) (step^[i] initial) := (h i).1
  rw [← hstart, ← Function.iterate_add_apply, ← Function.iterate_succ_apply' step, ← Function.iterate_succ_apply' step]
  have triples (u : ℕ) : aligned (3998+u) (step^[u] initial) ∧
      aligned (3998+u+1) (step^[u.succ] initial) ∧
      aligned (3998+u+1+1) (step^[u.succ.succ] initial) := ⟨align u,align u.succ,align u.succ.succ⟩
  exact triples (j+3455964)

theorem finish (hstart : step^[3455964] initial = seed)
    (hpre : step^[5029153] seed = before)
    (hloop : Moves 1 seed (step^[7636173] seed))
    (h : follows) : type_of% @OMA.S_oeis_a361504.main := by
  apply A361504Closure.closure
  intro p hp
  by_cases h17 : p < 17
  · apply selected_of_unbounded
    intro N
    exact ⟨3998+2*N,by have := (h (2*N)).2 p hp h17; omega⟩
  intro M
  obtain ⟨t,ht,he⟩ := A361504CRT.crt p hp (by omega) M
  let j := 5029153 + 7636173*t
  let k := 3998+(j+3455964)
  have hr := repeat_cycle hloop t 5029153
  rw [hpre] at hr
  obtain ⟨ha,hb,hc⟩ := shiftedH h hstart j
  have hb0 : step before = .st 9248238 13485780 9248238 13485775 13485780 13485769 7553936 1198140 48722 := by decide +kernel
  have hc0 : step (step before) = .st 13485780 7553962 9248238 13485775 13485780 13485769 7553962 1198140 48722 := by decide +kernel
  have hr' := advance hr
  have hr'' := advance hr'
  rw [hb0] at hr'
  rw [hc0] at hr''
  unfold before at hr
  have h0 := lift_pair hr ha
  have h1 := lift_pair hr' hb
  have h2 := lift_pair hr'' hc
  have x := (forced (p:=7) (k:=k) (by rw [h0.1,h1.1]; omega)).trans h1.1
  have y := (forced (p:=13) (k:=k+1) (by rw [h1.2,h2.2]; omega)).trans h2.2
  refine ⟨k+2,by unfold k j; omega, ?_⟩
  change selected (k+2) = p
  rw [selected_item,x,y]
  exact he
end Replay
namespace A361504Closure

open OMA.S_oeis_a361504

structure Bands (k : ℕ) : Prop where
  base : 3998 ≤ k
  two : 721 * (k + 2) < 1000 * b k 2 ∧ 1000 * b k 2 < 770 * (k + 2)
  thirteen : 800 * (k + 2) < 1000 * b k 13 ∧ 1000 * b k 13 < 980 * (k + 2)
  three : 1020 * (k + 2) < 1000 * b k 3 ∧ 1000 * b k 3 < 1200 * (k + 2)
  five : 1450 * (k + 2) < 1000 * b k 5 ∧ 1000 * b k 5 < 1620 * (k + 2)
  seven : 1450 * (k + 2) < 1000 * b k 7 ∧ 1000 * b k 7 < 1620 * (k + 2)
  eleven : 1450 * (k + 2) < 1000 * b k 11 ∧ 1000 * b k 11 < 1620 * (k + 2)
  large : ∀ q : ℕ, q.Prime → 13 < q → 1000 * b k q ≤ 720 * (k + 2)

lemma internal_cases {q : ℕ} (hq : q.Prime) (hs : q ≤ 13) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  interval_cases q <;> first | decide | exact absurd hq (by decide)

lemma prime_factor_W {q : ℕ} (hq : q.Prime) (hd : q ∣ 30030) : q ≤ 13 := by
  rw [show 30030 = 2 * (3 * (5 * (7 * (11 * 13)))) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h | h | h | h | h | h <;>
    exact (Nat.le_of_dvd (by decide) h).trans (by decide)

lemma Bands.minimum {k : ℕ} (H : Bands k) {q : ℕ} (hq : q.Prime) (hs : q ≤ 13) :
    b k 2 ≤ b k q := by
  rcases H with ⟨_, _, _, _, _, _, _, _⟩
  rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma Bands.raised {k : ℕ} (H : Bands k) {q : ℕ} (hq : q.Prime)
    (hs : 13 < q) : b k q ≤ b k 2 := by
  have := H.large q hq hs
  have := H.two
  omega

lemma Bands.step_large {k : ℕ} (H : Bands k) (hu : 1000 * item (k + 2) ≤ 720 * (k + 3)) :
    (item (k + 2)).Coprime 30030 := by
  apply next_coprime_of_covered
  intro q hq hd
  have ht := H.two
  have hb := H.base
  exact le_trans (by omega : item (k + 2) ≤ b k 2) (H.minimum hq (prime_factor_W hq hd))

lemma above_as_offset {k p x : ℕ} (hx : b k p < x) (hd : p ∣ x) :
    ∃ i : ℕ, 1 ≤ i ∧ x = b k p + p * i := by
  obtain ⟨i, hi⟩ := Nat.dvd_sub hd (b_dvd k p)
  have he : x = b k p + p * i := by rw [← hi, Nat.add_sub_of_le hx.le]
  refine ⟨i, ?_, he⟩
  by_contra! hz
  rw [show i = 0 by omega, mul_zero, add_zero] at he
  omega

lemma legal_data {k p v : ℕ} {f : ℕ → ℕ} (hp : p.Prime)
    (ha : Replay.legal f p (b k p) v) :
    b k p < v ∧ p ∣ v ∧ v ≤ b k p + p * 10 ∧
      ∀ x : ℕ, b k p < x → x < v → p ∣ x → f x ≠ 0 := by
  obtain ⟨⟨i, hi, hi', hi''⟩, _, hm⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.mul_pos hp.pos hi
    omega
  · rw [hi'']
    exact Nat.dvd_add (b_dvd k p) (Nat.dvd_mul_right _ _)
  · rw [hi'']
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p hi') _
  · intro x hx hlt hd hf
    obtain ⟨j, hj, rfl⟩ := above_as_offset hx hd
    exact hlt.not_ge (hm j hj hf)

lemma solo_zero {m x : ℕ} (hm : 0 < m) : Replay.solo m x = 0 ↔ x.Coprime m := by
  change x.gcd m - 1 = 0 ↔ x.gcd m = 1
  have : 0 < x.gcd m := by rw [Nat.gcd_comm]; exact Nat.gcd_pos_of_pos_left _ hm
  omega

lemma step_solo {k p v D : ℕ} (h : selected k = p) (hD : 0 < D)
    (ha : Replay.legal (Replay.solo D) p (b k p) v)
    (hhi : ∀ q : ℕ, q.Prime → q ∣ D → b k p + p * 10 ≤ b k q)
    (hlo : ∀ q : ℕ, q.Prime → ¬q ∣ D → b k q ≤ b k p) : item (k + 2) = v := by
  have hp : p.Prime := h ▸ selected_prime k
  obtain ⟨hv, hd, hle, hc⟩ := legal_data hp ha
  apply next_eq_of_coprime h hv hd ((solo_zero hD).mp ha.2.1)
  · exact fun x h1 h2 h3 h4 ↦ hc x h1 h2 h3 ((solo_zero hD).mpr h4)
  · exact fun q hq hqD ↦ hle.trans (hhi q hq hqD)
  · exact hlo

lemma duo_zero (q r u v x : ℕ) :
    Replay.duo q r u v x = 0 ↔ (q ∣ x → u < x) ∧ (r ∣ x → v < x) := by
  change 1 - (x % q + (x - u)) + (1 - (x % r + (x - v))) = 0 ↔ _
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  omega

lemma step_duo {k p q r v : ℕ} (h : selected k = p)
    (ha : Replay.legal (Replay.duo q r (b k q) (b k r)) p (b k p) v)
    (hlo : ∀ t : ℕ, t.Prime → t ≠ q → t ≠ r → b k t ≤ b k p) : item (k + 2) = v := by
  have hp : p.Prime := h ▸ selected_prime k
  obtain ⟨hv, hd, _, hc⟩ := legal_data hp ha
  obtain ⟨hq, hr⟩ := (duo_zero _ _ _ _ _).mp ha.2.1
  apply next_eq_of_threshold h hv hd
  · intro t ht htv
    by_cases he : t = q
    · subst t
      exact hq htv
    by_cases he' : t = r
    · subst t
      exact hr htv
    exact (hlo t ht he he').trans_lt hv
  · intro x h1 h2 h3
    by_contra hn
    apply hc x h1 h2 h3
    exact (duo_zero ..).mpr
      ⟨fun hq' ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) hq' hle),
        fun hr' ↦ lt_of_not_ge fun hle ↦ hn (b_covers (by omega) hr' hle)⟩

lemma Bands.step3 {k : ℕ} (H : Bands k) (h : selected k = 3) :
    item (k + 2) = Replay.adv3 (b k 3) := by
  apply step_solo h (by decide : 0 < 385) (Replay.adv3_legal _)
  · intro q hq hd
    have hs := prime_factor_W hq (hd.trans (by decide))
    rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hd (by decide) | omega
  · intro q hq hn
    by_cases hs : q ≤ 13
    · rcases H with ⟨_, _, _, _, _, _, _, _⟩
      rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd (by decide) hn | omega
    · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step13 {k : ℕ} (H : Bands k) (h : selected k = 13) :
    item (k + 2) = Replay.adv13 (b k 13) := by
  apply step_solo h (by decide : 0 < 1155) (Replay.adv13_legal _)
  · intro q hq hd
    have hs := prime_factor_W hq (hd.trans (by decide))
    rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hd (by decide) | omega
  · intro q hq hn
    by_cases hs : q ≤ 13
    · rcases H with ⟨_, _, _, _, _, _, _, _⟩
      rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd (by decide) hn | omega
    · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step5 {k : ℕ} (H : Bands k) (h : selected k = 5) :
    item (k + 2) = Replay.adv5 (b k 5) (b k 7) (b k 11) := by
  apply step_duo h (Replay.adv5_legal _ _ _)
  intro q hq h₁ h₂
  by_cases hs : q ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step7 {k : ℕ} (H : Bands k) (h : selected k = 7) :
    item (k + 2) = Replay.adv7 (b k 5) (b k 7) (b k 11) := by
  apply step_duo h (Replay.adv7_legal _ _ _)
  intro q hq h₁ h₂
  by_cases hs : q ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

lemma Bands.step11 {k : ℕ} (H : Bands k) (h : selected k = 11) :
    item (k + 2) = Replay.adv11 (b k 5) (b k 7) (b k 11) := by
  apply step_duo h (Replay.adv11_legal _ _ _)
  intro q hq h₁ h₂
  by_cases hs : q ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (H.raised hq (by omega)).trans (H.minimum (by decide) (by decide))

end A361504Closure

namespace A361504Closure

lemma gcd_W_two {x : ℕ} : x.gcd 30030 = 2 ↔ 2 ∣ x ∧ x.Coprime 15015 := by
  constructor
  · intro he
    refine ⟨he ▸ Nat.gcd_dvd_left x 30030, ?_⟩
    have h : x.gcd 15015 ∣ x.gcd 30030 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (by decide))
    rw [he] at h
    apply Nat.eq_one_of_dvd_one
    exact Nat.dvd_gcd h (Nat.gcd_dvd_right x 15015)
  · rintro ⟨⟨y, rfl⟩, hc⟩
    have hy : y.Coprime 15015 := hc.of_dvd_left (dvd_mul_left _ _)
    rw [show 30030 = 2 * 15015 by decide, Nat.gcd_mul_left, hy.gcd_eq_one, mul_one]

def test_prime (q : Fin 3) : ℕ := if q = 0 then 7 else if q = 1 then 11 else 13

lemma distinct_offsets : ∀ i j : Fin 4, ∀ q : Fin 3,
    test_prime q ∣ (30 * i.val - 30 * j.val) →
    test_prime q ∣ (30 * j.val - 30 * i.val) → i = j := by decide

lemma near_two (x : ℕ) : ∃ y : ℕ, x < y ∧ y ≤ x + 120 ∧ 2 ∣ y ∧ y.Coprime 15015 := by
  let z := 30 * ((x + 28) / 30) + 2
  have hz : x < z ∧ z ≤ x + 30 ∧ z % 30 = 2 := by unfold z; omega
  by_contra hn
  have blocked (i : ℕ) (hi : i ≤ 3) :
      7 ∣ z + 30 * i ∨ 11 ∣ z + 30 * i ∨ 13 ∣ z + 30 * i := by
    by_contra! hh
    apply hn
    refine ⟨z + 30 * i, by omega, by omega, by omega, ?_⟩
    apply Nat.coprime_of_dvd
    intro q hq hd hd'
    have hs := prime_factor_W hq (hd'.trans (by decide))
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd hd' (by decide) | omega
  have step (i : Fin 4) : ∃ q : Fin 3, test_prime q ∣ z + 30 * i.val := by
    rcases blocked i.val (by omega) with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  choose f hf using step
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hi := hf i
  have hj := hf j
  rw [← he] at hj
  apply hne
  apply distinct_offsets i j (f i)
  · simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hj hi

lemma Bands.two_le_candidate {k x : ℕ} (H : Bands k) (h : selected k = 2)
    (hx : b k 2 < x) (hxg : x.gcd 30030 = 2) : item (k + 2) ≤ x := by
  obtain ⟨hd, hc⟩ := gcd_W_two.mp hxg
  have h1 : 1 < x := Nat.le_of_dvd (by omega) hd
  apply next_le (by omega) (h.symm ▸ hd)
  apply (fresh_iff h1).mpr
  intro q hq hdq
  by_cases hs : q ≤ 13
  · have hn := hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hdq)
    rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hx | exact absurd (by decide) hn
  · exact (H.raised hq (by omega)).trans_lt hx

lemma Bands.step2 {k : ℕ} (H : Bands k) (h : selected k = 2) :
    b k 2 < item (k + 2) ∧ 2 ∣ item (k + 2) ∧ (item (k + 2)).gcd 30030 = 2 ∧
    ∀ x : ℕ, b k 2 < x → x.gcd 30030 = 2 → item (k + 2) ≤ x := by
  have hd := selected_dvd k
  rw [h] at hd
  refine ⟨b_lt_next hd, hd, gcd_W_two.mpr ⟨hd, ?_⟩, fun x ↦ H.two_le_candidate h⟩
  obtain ⟨y, hy, hl, he⟩ := near_two (b k 2)
  have hle := H.two_le_candidate h hy (gcd_W_two.mpr he)
  apply next_coprime_of_covered
  intro q hq hqd
  have hs := prime_factor_W hq (hqd.trans (by decide))
  rcases H with ⟨_, _, _, _, _, _, _, _⟩
  rcases internal_cases hq hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hqd (by decide) | omega

end A361504Closure

namespace A361504Prefix

open OMA.S_oeis_a361504 A361504Closure

structure State where
  x : ℕ
  y : ℕ
  u : ℕ
  c2 : ℕ
  c3 : ℕ
  c5 : ℕ
  c7 : ℕ
  c11 : ℕ
  c13 : ℕ
  c17 : ℕ
  c19 : ℕ
  ext : ℕ
  two : ℕ
  ok : Bool
  deriving DecidableEq

def init : State := ⟨1, 2, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, true⟩

def get (s : State) (p : ℕ) : ℕ :=
  if p = 2 then s.c2 else if p = 3 then s.c3 else if p = 5 then s.c5 else
  if p = 7 then s.c7 else if p = 11 then s.c11 else if p = 13 then s.c13 else
  if p = 17 then s.c17 else if p = 19 then s.c19 else 0

def choose (n : ℕ) : ℕ :=
  if n % 2 ≠ 0 then 2 else if n % 3 ≠ 0 then 3 else if n % 5 ≠ 0 then 5 else
  if n % 7 ≠ 0 then 7 else if n % 11 ≠ 0 then 11 else if n % 13 ≠ 0 then 13 else
  if n % 17 ≠ 0 then 17 else if n % 19 ≠ 0 then 19 else 0

def seek (u p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, z => if u.testBit (z+p) then seek u p n (z+p) else z+p

def put (s : State) (p v : ℕ) : State :=
  ⟨s.y, v, s.u ||| 2 ^ v,
    if p = 2 then v else s.c2, if p = 3 then v else s.c3,
    if p = 5 then v else s.c5, if p = 7 then v else s.c7,
    if p = 11 then v else s.c11, if p = 13 then v else s.c13,
    if p = 17 then v else s.c17, if p = 19 then v else s.c19,
    s.ext + (if 13 < p then 1 else 0), s.two + (if p = 2 then 1 else 0),
    s.ok && decide (p ≠ 0) && decide (v ≠ 0) && decide (p ≤ 13 ∨ Nat.gcd v 30030 = 1)⟩

def step (s : State) : State :=
  let p := choose (s.x*s.y)
  put s p (seek s.u p 16 (get s p))

def run : ℕ → State → State
  | 0, s => s
  | n+1, s => run n (step s)

section

set_option maxHeartbeats 500000 in
lemma small_prime {q : ℕ} (hq : q.Prime) (h : q ≤ 19) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
  interval_cases q <;> norm_num at *

set_option maxHeartbeats 500000 in
lemma choose_correct (k : ℕ) (hn : choose (item k * item (k+1)) ≠ 0) :
    selected k = choose (item k * item (k+1)) ∧ selected k ≤ 19 := by
  let m := item k * item (k+1)
  change choose m ≠ 0 at hn
  change selected k = choose m ∧ _
  unfold choose at hn ⊢
  by_cases h2 : m % 2 ≠ 0
  · rw [if_pos h2]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h2 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h2 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h2] at hn ⊢
  push Not at h2
  by_cases h3 : m % 3 ≠ 0
  · rw [if_pos h3]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h3 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h3 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h3] at hn ⊢
  push Not at h3
  by_cases h5 : m % 5 ≠ 0
  · rw [if_pos h5]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h5 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h5 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h5] at hn ⊢
  push Not at h5
  by_cases h7 : m % 7 ≠ 0
  · rw [if_pos h7]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h7 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h7 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h7] at hn ⊢
  push Not at h7
  by_cases h11 : m % 11 ≠ 0
  · rw [if_pos h11]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h11 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h11 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h11] at hn ⊢
  push Not at h11
  by_cases h13 : m % 13 ≠ 0
  · rw [if_pos h13]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h13 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h13 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h13] at hn ⊢
  push Not at h13
  by_cases h17 : m % 17 ≠ 0
  · rw [if_pos h17]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h17 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h17 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h17] at hn ⊢
  push Not at h17
  by_cases h19 : m % 19 ≠ 0
  · rw [if_pos h19]
    refine ⟨(selected_eq_iff (by decide)).mpr ⟨fun hd ↦ h19 (Nat.mod_eq_zero_of_dvd hd), ?_⟩, ?_⟩
    · intro q hq hl
      have h := small_prime hq (by omega)
      rw [Nat.dvd_iff_mod_eq_zero]
      change m % q = 0
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · by_contra! h
      exact h19 (Nat.mod_eq_zero_of_dvd (smaller_dvd (k := k) (by decide) (by omega)))
  rw [if_neg h19] at hn ⊢
  push Not at h19
  exact (hn rfl).elim

set_option maxHeartbeats 500000 in
lemma get_put (s : State) {p v : ℕ} (hp : p.Prime) (hl : p ≤ 19) (q : ℕ) :
    get (put s p v) q = if q = p then v else get s q := by
  by_cases h2 : q = 2
  · subst q
    simp [get, put, eq_comm]
  by_cases h3 : q = 3
  · subst q
    simp [get, put, eq_comm]
  by_cases h5 : q = 5
  · subst q
    simp [get, put, eq_comm]
  by_cases h7 : q = 7
  · subst q
    simp [get, put, eq_comm]
  by_cases h11 : q = 11
  · subst q
    simp [get, put, eq_comm]
  by_cases h13 : q = 13
  · subst q
    simp [get, put, eq_comm]
  by_cases h17 : q = 17
  · subst q
    simp [get, put, eq_comm]
  by_cases h19 : q = 19
  · subst q
    simp [get, put, eq_comm]
  have hne : q ≠ p := by
    have hh := small_prime hp hl
    omega
  simp [get, hne,h2, h3, h5, h7, h11, h13, h17, h19]

set_option maxHeartbeats 500000 in
lemma seek_correct (u p : ℕ) (hp : 0 < p) (n z : ℕ) (hz : p ∣ z)
    (hn : seek u p n z ≠ 0) :
    z < seek u p n z ∧ p ∣ seek u p n z ∧ u.testBit (seek u p n z) = false ∧
      ∀ x, z < x → x < seek u p n z → p ∣ x → u.testBit x = true := by
  induction n generalizing z with
  | zero => simp [seek] at hn
  | succ n ih =>
    rw [seek] at hn ⊢
    have hnext : p ∣ z + p := dvd_add hz (dvd_refl _)
    have hfirst (x : ℕ) (hx : z < x) (hd : p ∣ x) : z+p ≤ x := by
      have := Nat.le_of_dvd (show 0 < x-z by omega) (Nat.dvd_sub hd hz)
      omega
    split_ifs at hn ⊢
    · next h =>
        obtain ⟨hlt, hd, hf, hr⟩ := ih _ hnext hn
        refine ⟨by omega, hd, hf, ?_⟩
        intro x hx hx' hdiv
        rcases (hfirst x hx hdiv).eq_or_lt with rfl|hgt
        · exact h
        · exact hr _ hgt hx' hdiv
    · next h =>
        refine ⟨by omega, hnext, by simpa using h, ?_⟩
        exact fun x hx hx' hd ↦ (hx'.not_ge (hfirst x hx hd)).elim

def Rep (k : ℕ) (s : State) : Prop :=
  item k = s.x ∧ item (k+1) = s.y ∧ (∀ p, b k p = get s p) ∧
  (∀ v, s.u.testBit v = true ↔ v ∈ terms k) ∧ outside k = s.ext ∧ rough k

def Sound (k : ℕ) (s : State) : Prop := s.ok = true → Rep k s

set_option maxHeartbeats 500000 in
lemma base : Sound 0 init := by
  intro _
  refine ⟨rfl, rfl, ?_, ?_, rfl, rough_zero⟩
  · intro p
    rw [b_zero]
    simp [get, init]
  · intro v
    change (6 : ℕ).testBit v = true ↔ v ∈ terms 0
    rw [show (6 : ℕ) = 2^1 ||| 2^2 by decide, Nat.testBit_or,
      Nat.testBit_two_pow, Nat.testBit_two_pow, terms]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil]
    tauto

set_option maxHeartbeats 500000 in
lemma sound_step {k : ℕ} {s : State} (hs : Sound k s) : Sound (k+1) (step s) := by
  let p := choose (s.x*s.y)
  let v := seek s.u p 16 (get s p)
  change Sound (k+1) (put s p v)
  intro h
  change (s.ok && decide (p ≠ 0) && decide (v ≠ 0) &&
    decide (p ≤ 13 ∨ Nat.gcd v 30030 = 1)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hok, hp⟩, hv⟩, hc⟩ := h
  obtain ⟨hx, hy, hb, hu, ho, hr⟩ := hs hok
  have ⟨he, hl⟩ : selected k = p ∧ selected k ≤ 19 := by
    have hh := choose_correct k (by rw [hx, hy]; exact hp)
    rw [hx,hy] at hh
    exact hh
  have hprime : p.Prime := he ▸ selected_prime k
  obtain ⟨hlt, hd, hf, hcov⟩ := seek_correct s.u p hprime.pos 16 (get s p)
    (by rw [← hb]; exact b_dvd k p) hv
  have hvv : item (k+2) = v := by
    apply next_eq_of_mem he
    · rwa [hb]
    · exact hd
    · intro hm
      exact Bool.false_ne_true (hf.symm.trans ((hu _).mpr hm))
    · intro x h1 h2 h3
      rw [hb] at h1
      exact (hu _).mp (hcov x h1 h2 h3)
  refine ⟨hy, hvv, ?_, ?_, ?_, rough_succ hr ?_⟩
  · intro q
    rw [get_put s hprime (by omega), b_succ, he, hvv, hb]
  · intro z
    change (s.u ||| 2^v).testBit z = true ↔ z ∈ terms (k+1)
    rw [Nat.testBit_or, Nat.testBit_two_pow, terms]
    change _ ↔ z ∈ item (k+2) :: terms k
    simp only [Bool.or_eq_true, decide_eq_true_eq, hu, hvv, List.mem_cons]
    tauto
  · rw [outside_succ, he, ho]
    rfl
  · intro hgt
    rw [hvv]
    exact hc.resolve_left (by omega)

set_option maxHeartbeats 500000 in
lemma sound_run (n k : ℕ) (s : State) (h : Sound k s) : Sound (k+n) (run n s) := by
  induction n generalizing k s with
  | zero => exact h
  | succ n ih =>
    rw [run, show k + (n + 1) = k+1+n by omega]
    exact ih _ _ (sound_step h)
def s130 : State := ⟨210, 220, 0x100629586a5185230c4a94b66badd35dadf77d77d7df75df5f75fffe, 86, 138, 205, 210, 220, 117, 0, 0, 0, 18, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run130 : run 128 init = s130 := by decide +kernel
def s258 : State := ⟨413, 282, 0x24e1994214cc392942b18625885232c4e59a4f3cb66d6cd35ba7bb596fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f75fffe, 184, 282, 410, 413, 407, 208, 0, 0, 0, 38, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run258 : run 128 s130 = s258 := by decide +kernel
def s386 : State := ⟨426, 609, 0x6250852b0d4a30a4618952168c71284391a62508d230c6e96ede59b4b34de792dd2fda6b7c976bacdf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 284, 426, 610, 609, 583, 338, 17, 0, 1, 58, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run386 : run 128 s258 = s386 := by decide +kernel
def s514 : State := ⟨814, 558, 0x408542949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a34b669add25facf3696793ef259adb74d6e97eded9b4b36de7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 362, 558, 810, 826, 814, 442, 17, 0, 1, 74, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run514 : run 128 s386 = s514 := by decide +kernel
def s642 : State := ⟨458, 696, 0x1422d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b11a4f7c9e696cf35fa4bb5966d2cd2f9f4b34b669afd25facf36d67b3ef25dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 458, 696, 1025, 1036, 1034, 533, 17, 0, 1, 91, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run642 : run 128 s514 = s642 := by decide +kernel
def s770 : State := ⟨1232, 831, 0x10942148c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11ad659f4bb49e7b2cd2d9e7b76976b2cdb59a6f7d9e696cf35fa4bb59e6d6cd2f9f4b3cb77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 548, 831, 1240, 1232, 1199, 754, 17, 0, 1, 109, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run770 : run 128 s642 = s770 := by decide +kernel
def s898 : State := ⟨1440, 1449, 0x205085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a569add65dacb36b66d3cf259a7b34d6e93ed659f4fb4be7b2cdad9e7b76976b2cdb59a6f7d9e696cf75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 646, 963, 1440, 1449, 1430, 806, 17, 0, 1, 128, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run898 : run 128 s770 = s898 := by decide +kernel
def s1026 : State := ⟨1640, 1661, 0x281421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac63c96696cdb5ba4bb5d66d2dd279e4b3cb769add65dacbb6b66d3cf359afb34d6e93fd659f4fb4be7b2cdad9e7b76976f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffddf5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 722, 1101, 1640, 1659, 1661, 923, 17, 0, 1, 143, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1026 : run 128 s898 = s1026 := by decide +kernel
def s1154 : State := ⟨1242, 1860, 0x205885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e46d9b4b349e79acd2dba6f74977b2eda59acf3c96696cdb5ba4bb5d66d2dd279e4b3cb76dadf65dacbb6b66d3cf359afb34d6e93fd65df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 818, 1242, 1860, 1869, 1859, 962, 289, 0, 2, 161, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1154 : run 128 s1026 = s1154 := by decide +kernel
def s1282 : State := ⟨2070, 2072, 0x152168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461add35dacb769e693cf25da5b35d6e92ed6d9b4b349e79acd2dba6f74977b2eda59acf3c96696cdf5ba4bb5d6ed2dd279e5b3cb76dadf65dacbb6f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7f7dd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 914, 1377, 2070, 2072, 2068, 1066, 289, 0, 2, 178, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1282 : run 128 s1154 = s1282 := by decide +kernel
def s1410 : State := ⟨1524, 2268, 0x5230c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a673c96e97cd35be4bb5966f2cd279e5b36b669add35dacb769e693cf25da5b35d6e92ed6d9b4b349e79acd2dba6f76977b2eda5dacf3c9669ecdf5ba4bb5d6fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddf5f77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1024, 1524, 2270, 2268, 2255, 1157, 323, 0, 3, 199, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1410 : run 128 s1282 = s1410 := by decide +kernel
def s1538 : State := ⟨2470, 1656, 0x4312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b4639b4b3c9f792cd6d9a6b74b76f2cda59a6f3c96e97cd35be4bb5966f2cd279e5b36b669add35dacb769e693cf25da5b35d6eb2ed6d9b4b749e79bcd2dba6f76977b2edf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1126, 1656, 2470, 2464, 2453, 1261, 391, 0, 4, 219, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1538 : run 128 s1410 = s1538 := by decide +kernel
def s1666 : State := ⟨2681, 1226, 0x20c4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718fd25dacb3696697cfa59a5b34d6e92fd679b4b3c9f792cd6d9a6b74b76f2cda59a6f3c96e97cd35be4bb5966f2cd279e5b36b669add35dbcb7e9e693ef25da5b35d6eb2ed6d9b4f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77d77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1226, 1794, 2675, 2681, 2662, 1352, 391, 0, 4, 238, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1666 : run 128 s1538 = s1666 := by decide +kernel
def s1794 : State := ⟨2877, 2827, 0x12842918625085a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1d96696cd3dbb4bb5966dacd27be4f34b679afd25dacb3696697cfa59a5b34d6e92fd679b4b3c9f792cd6d9a6b74b76f2cda59a6f3c96e97cd35be4bb5966f2cd27be5b36be69edd35dbcb7e9e7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff5ff5df7d7dd7fdf5f7df77dffd75ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1324, 1938, 2880, 2877, 2827, 1417, 493, 0, 5, 258, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1794 : run 128 s1666 = s1794 := by decide +kernel
def s1922 : State := ⟨3065, 3066, 0x61894a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4659b5b369e792cd3d9a6b749f6b2cfa5da4f3d96696cd3dbb4bb5966dacd27be4f34b679afd25dacb3696697cfa59a5b34d6e92fd679b4b3c9f792cd6d9a6b74b76f2cda59e6f3c97e97cd35be6bb5966f3dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1436, 2082, 3065, 3066, 3047, 1534, 629, 0, 7, 279, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run1922 : run 128 s1794 = s1922 := by decide +kernel
def s2050 : State := ⟨3270, 3269, 0x625085230c4a10a46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a465add25daeb3696e93cf259e5bb4d6eb2ed659b5b369e792cd3d9a6b749f6b2cfa5da4f3d96696cd3dbb4bb5966dacd27be4f34b679afd25dacb36966d7cfa59a5bb4d6e92fd779bcb3c9f792dd6d9a6f74b76f2cda5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1538, 2217, 3270, 3269, 3201, 1742, 629, 0, 7, 298, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2050 : run 128 s1922 = s2050 := by decide +kernel
def s2178 : State := ⟨2358, 3475, 0x8942148c312942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a461cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb3696e93cf259e5bb4d6eb2ed659b5b369e792cd3d9a6b749f6b2cfa5da4f3d96696cd3dfb4bb5966dacd67be4f34b6f9afd27dadb36966d7cfa59a5bb4d6e92fd779bcb3c9f7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5df7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1622, 2358, 3475, 3479, 3432, 1898, 629, 0, 7, 314, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2178 : run 128 s2050 = s2178 := by decide +kernel
def s2306 : State := ⟨3680, 3689, 0x205085230d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561ab4f349e792ed2d9aeb74976b6cda59a4f3cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb3696e93cf259e5bb4d6eb2ed659b5b369e792cd3d9a6b749f6b2cfa5da4f3f96796cd3dfb4bb5966dacd67be4f34b6f9afd27dadb36966d7cfa5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1718, 2493, 3680, 3689, 3652, 1937, 697, 0, 8, 332, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2306 : run 128 s2178 = s2306 := by decide +kernel
def s2434 : State := ⟨3875, 3899, 0x8102849c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618df25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed2d9aeb74976b6cda59a4f3cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb3696e93cf259e5bb4d6eb2ed659b5b36de7b2cd3d9a6b749f6b3cfadda4f3f96796cd3dfb4bb5966dacd67be4f34b6f9ffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1798, 2634, 3875, 3899, 3883, 2054, 697, 0, 8, 347, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2434 : run 128 s2306 = s2434 := by decide +kernel
def s2562 : State := ⟨2778, 4085, 0x400c091230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e469c966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed2d9aeb74976b6cda59a4f3cd6696dd37ba4bbd976d2cd679e4b34b66dadd25daeb369ee97cf259f5bbcd6eb2ed659b5b36de7b2cd3d9a6b749f6b3cfadda4f3f96796cd3dfb4bf5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1882, 2778, 4085, 4102, 4114, 2171, 697, 0, 8, 363, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2562 : run 128 s2434 = s2562 := by decide +kernel
def s2690 : State := ⟨2922, 4290, 0x4312852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a4659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed2d9aeb74976b6cda59a4f3cf6696ddb7be4bbd976d2cd679e6b35b66dadd25faeb369ee97cf259f5bbcd6eb2ed659b5b36de7b2cd3d9a6b75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77d77f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 1996, 2922, 4290, 4284, 4268, 2353, 697, 0, 8, 384, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2690 : run 128 s2562 = s2690 := by decide +kernel
def s2818 : State := ⟨4494, 4490, 0x45a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c95a5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aed65bb4f349e792ed3d9aeb74976b6dda59a4f3cf6696ddb7be4bbd976d2cd679e6b35b66dadd25faeb369ee97cf259f5bbcd6ef7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77d7df75dfff75d7fd7fd75df5ff5ff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2102, 3048, 4490, 4494, 4488, 2444, 731, 0, 9, 405, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2818 : run 128 s2690 = s2818 := by decide +kernel
def s2946 : State := ⟨4711, 2192, 0x91028469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421ccd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796693cf2d9b5b34d6e9aef65bb4fb49e792ed3d9aeb74976b6dda59a4f3cf6696ddb7be4bbd976d2cd679e6b35b66dadd25fbff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2192, 3174, 4695, 4711, 4708, 2509, 901, 0, 11, 423, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run2946 : run 128 s2818 = s2946 := by decide +kernel
def s3074 : State := ⟨4910, 4914, 0x44e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42549e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd35ba5bb7966d2cd379e4b74be69adf25dacb3796e93cf2f9b5b34d6edaef65bb4fb49e792ed3d9aeb74976b6dda59a4f3cf6696ddb7be4bbd976d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2278, 3312, 4910, 4914, 4906, 2587, 901, 0, 11, 440, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3074 : run 128 s2946 = s3074 := by decide +kernel
def s3202 : State := ⟨5115, 2384, 0x84391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e199421decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cd7e92ed659b4b34be7d2cd2d9a6b7497eb3cda59e4fbc966b6cd3dba5bb7967d2cd37de4b74be69adf65dacb3796e93cf2f9b5b34d6edaef65bb4fb49e792ed3d9aeb74976b6ddb5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd77df5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2384, 3459, 5115, 5103, 5104, 2743, 901, 0, 11, 459, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3202 : run 128 s3074 = s3202 := by decide +kernel
def s3330 : State := ⟨5302, 5310, 0x10246589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a461895296cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b669edda5dacb36d6693df279a5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dba5bb7967d2cd37de4b74be69adf65dacb3796e93cf2f9b5b34d6edaef65bb4fb49e797fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff5d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2458, 3603, 5310, 5320, 5302, 2951, 1003, 0, 12, 474, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3330 : run 128 s3202 = s3330 := by decide +kernel
def s3458 : State := ⟨5522, 3741, 0x40c18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669ecd35ba4fb5967d2ed279ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dba5bb7967d2cd37de4b74be69adf65dacb3796e93cf2f9b5b35d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f77fffe, 2536, 3741, 5515, 5530, 5522, 3068, 1037, 0, 13, 489, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3458 : run 128 s3330 = s3458 := by decide +kernel
def s3586 : State := ⟨5730, 5740, 0x1024618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d429dbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6b75976b2cdad9b4f3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dba5bb7967d2cd37de4b74be69adf65dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2614, 3879, 5730, 5740, 5720, 3172, 1037, 19, 14, 506, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3586 : run 128 s3458 = s3586 := by decide +kernel
def s3714 : State := ⟨5930, 5943, 0x810625085231c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a94616cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf259a5b36d6e92ed759b4b749e792cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b74d7eb3cda59e4ffc966b7cd3dbb5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77f7fdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2732, 4017, 5930, 5943, 5896, 3263, 1037, 19, 14, 526, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3714 : run 128 s3586 = s3714 := by decide +kernel
def s3842 : State := ⟨6127, 2836, 0x94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962149ef93cd2d9e6bf4976b2cda59a5f3e96696cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b34b6e9bdd25decbb6966b3cf659a5b36d6e92ed779b5b749e7d2cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed659b4b3cbe7d2ed2d9a6b75d7ff7ddf5df5ffdd77f7dd7dff5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7ddf5f75df7dfdd7dff7f77d77fffdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2836, 4152, 6135, 6132, 6127, 3406, 1139, 19, 15, 545, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3842 : run 128 s3714 = s3842 := by decide +kernel
def s3970 : State := ⟨6292, 4302, 0x85230c4a10b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e46989427dacb3e97693cf659a5b34f6ed2ed659b6b349ef93cd2d9e6bf4976b2cda59a5f3e96696cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd279e6b36b6f9bdd25decbb6966bbcf659a5b36d6e92ed779b5b749e7d2cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfe96ed65df5f7dff7d7fd7ddf7f75d7ff7ddf5df5ffdd77f7dd7dff5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7fdf5f75dffdfdd7dff7f77d77fffdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2918, 4302, 6330, 6335, 6292, 3497, 1241, 19, 17, 563, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run3970 : run 128 s3842 = s3970 := by decide +kernel
def s4000 : State := ⟨3523, 6385, 0x3128429186a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10e4698942348c31a852938665085330e4a50ac618962148cb1384291c62d095230c4a18a561a946148c312a42d18e25087234c4a11a4618d42949c332842998725285630c4b10a46589c2148e31684a9186250c52b0d4a30a4618952168c71284391a62508d230c6a14a4e1994214cc392942b18625885232c4e10a4718b42548c3128629586a5185230c4a90b46389421c8d3128469186350a5270cca10a661c94a158c312c42919627085238c5a12a461894314ac3528c2918625485a31c4a10f669add27dacb3e97693cf659a5b34f6ed2ed659b6b349ef93cd2d9e6bf4976b2cda59a5f3e96696cd35ba4bf59e6d2cf27de4b35b669add2ddbcb369669bcf25ba5f34d6f92ed659bcb349e796cdad9a6b74d76b2dda79a4f3c97696cd75ba4bb5b66d2cd2f9e6b36b6f9bdd25decbb6966bbcf659a5b36d6e92ed779b5b749e7d2cf2dda6bf5976b2cdbd9bcf3c9669edd35ba4fb5b67d2eda79ecb34b769edda5daeb37d6693df27ba5b3cdfed7fd75df5f7dff7d7fd7ddf7f75d7ff7ddf5df5ffdd77f7dd7dff5ff7d77d7dd77df5f75ff7dfdf75dfdf77d7fd7df7fdf5f75d7fdfff75ff5ff5df7d7fd7ddfff75d77f7ddf5df5f7df77d7ddf7ff5ffdd77d7dd77df7f75f77dfdd75ffff77dffd7df75df5ffdd7ff7fd75df5f77df7f7dd7ddf7f75df7f7dffddf5f7fd77d7dd7dff5ff5d77dfdd77ff5f75f7fdffd77dfdf77d77d7dff5df5ff5d7fd7fd77dfdf7ddf7d7dd7ddf7f75f77f7ddf5df7f7dd7fd7dd75ff7ff5d77f7dd77ff5f77ff7dfdd75dfdf7fdf7d7ff75df5f75d7ff7fd7fdf5f75dffdfdd7dff7f77d77fffdf5dfdf7dd77dfddf5ff5ff7d7fd7dd7fdf5f7df77dfdf75dfdff7f77f7df75dfff75d7fd7fd75df5ffdff7f7ddfddf7f77df7f7ddf5ff7f7ddf7d7df75ff7ff5df7d7dd7fdf5f7df77dffdf5ffdf77f77f7ff75dfdf75d7fd7fdfddfdf77df7d7dd7fdf7ffdd77ffdff5df5f7df7fd7dd77ff7ff5d7fd7df77df5ff5f77ffdd75dfdf77d77d7df75df5f7ffffe, 2942, 4332, 6385, 6384, 6347, 3523, 1241, 19, 17, 567, true⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem run4000 : run 30 s3970 = s4000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem prefixRep : Rep 3998 s4000 := by
  have h130 := sound_run 128 0 init base
  rw [run130] at h130
  have h258 := sound_run 128 128 s130 h130
  rw [run258] at h258
  have h386 := sound_run 128 256 s258 h258
  rw [run386] at h386
  have h514 := sound_run 128 384 s386 h386
  rw [run514] at h514
  have h642 := sound_run 128 512 s514 h514
  rw [run642] at h642
  have h770 := sound_run 128 640 s642 h642
  rw [run770] at h770
  have h898 := sound_run 128 768 s770 h770
  rw [run898] at h898
  have h1026 := sound_run 128 896 s898 h898
  rw [run1026] at h1026
  have h1154 := sound_run 128 1024 s1026 h1026
  rw [run1154] at h1154
  have h1282 := sound_run 128 1152 s1154 h1154
  rw [run1282] at h1282
  have h1410 := sound_run 128 1280 s1282 h1282
  rw [run1410] at h1410
  have h1538 := sound_run 128 1408 s1410 h1410
  rw [run1538] at h1538
  have h1666 := sound_run 128 1536 s1538 h1538
  rw [run1666] at h1666
  have h1794 := sound_run 128 1664 s1666 h1666
  rw [run1794] at h1794
  have h1922 := sound_run 128 1792 s1794 h1794
  rw [run1922] at h1922
  have h2050 := sound_run 128 1920 s1922 h1922
  rw [run2050] at h2050
  have h2178 := sound_run 128 2048 s2050 h2050
  rw [run2178] at h2178
  have h2306 := sound_run 128 2176 s2178 h2178
  rw [run2306] at h2306
  have h2434 := sound_run 128 2304 s2306 h2306
  rw [run2434] at h2434
  have h2562 := sound_run 128 2432 s2434 h2434
  rw [run2562] at h2562
  have h2690 := sound_run 128 2560 s2562 h2562
  rw [run2690] at h2690
  have h2818 := sound_run 128 2688 s2690 h2690
  rw [run2818] at h2818
  have h2946 := sound_run 128 2816 s2818 h2818
  rw [run2946] at h2946
  have h3074 := sound_run 128 2944 s2946 h2946
  rw [run3074] at h3074
  have h3202 := sound_run 128 3072 s3074 h3074
  rw [run3202] at h3202
  have h3330 := sound_run 128 3200 s3202 h3202
  rw [run3330] at h3330
  have h3458 := sound_run 128 3328 s3330 h3330
  rw [run3458] at h3458
  have h3586 := sound_run 128 3456 s3458 h3458
  rw [run3586] at h3586
  have h3714 := sound_run 128 3584 s3586 h3586
  rw [run3714] at h3714
  have h3842 := sound_run 128 3712 s3714 h3714
  rw [run3842] at h3842
  have h3970 := sound_run 128 3840 s3842 h3842
  rw [run3970] at h3970
  have h4000 := sound_run 30 3968 s3970 h3970
  rw [run4000] at h4000
  exact h4000 rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem initial :
    item 3998 = 3523 ∧ item 3999 = 6385 ∧
    b 3998 2 = 2942 ∧ b 3998 3 = 4332 ∧ b 3998 5 = 6385 ∧
    b 3998 7 = 6384 ∧ b 3998 11 = 6347 ∧ b 3998 13 = 3523 ∧
    b 3998 17 = 1241 ∧ b 3998 19 = 19 ∧
    (∀ p : ℕ, 19 < p → b 3998 p = 0) ∧ outside 3998 = 17 ∧ rough 3998 := by
  obtain ⟨hx, hy, hb, _, ho, hr⟩ := prefixRep
  refine ⟨hx, hy, hb 2, hb 3, hb 5, hb 7, hb 11, hb 13, hb 17, hb 19, ?_, ho, hr⟩
  intro p hp
  rw [hb]
  unfold get
  split_ifs <;> first | rfl | omega

end

end A361504Prefix

namespace A361504Two

open A361504Closure

/-- Number of positive even labels through z having no odd prime factor below 17. -/
def R (z : ℕ) : ℕ :=
  ((Finset.range (z+1)).filter fun i ↦ Nat.gcd i 30030 = 2).card

lemma R_zero : R 0 = 0 := by
  simp [R]

lemma R_succ (z : ℕ) :
    R (z+1) = R z + if Nat.gcd (z+1) 30030 = 2 then 1 else 0 := by
  unfold R
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp_all

def Bound (z r : ℕ) : Prop :=
  192*z ≤ 1001*r + 3359 ∧ 1001*r ≤ 192*z + 3551

structure Check where
  n : ℕ
  r : ℕ
  good : Bool
  deriving DecidableEq

def step (s : Check) : Check :=
  let n := s.n + 1
  let r := s.r + if Nat.gcd n 30030 = 2 then 1 else 0
  ⟨n, r, s.good && decide (192*n ≤ 1001*r+3359) && decide (1001*r ≤ 192*n+3551)⟩

def run : ℕ → Check → Check
  | 0, s => s
  | n+1, s => run n (step s)

def Valid (s : Check) : Prop :=
  s.good = true → R s.n = s.r ∧ ∀ z ≤ s.n, Bound z (R z)

lemma zero_valid : Valid ⟨0, 0, true⟩ := by
  intro _
  refine ⟨R_zero, ?_⟩
  intro z hz
  change z ≤ 0 at hz
  rw [show z = 0 by omega, R_zero]
  exact ⟨by decide, by decide⟩

lemma step_valid {s : Check} (h : Valid s) : Valid (step s) := by
  intro hg
  simp only [step, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨he, hall⟩ := h hg.1.1
  have ht : R (s.n+1) = (step s).r := by rw [R_succ, he]; rfl
  refine ⟨ht, ?_⟩
  intro z hz
  change z ≤ s.n+1 at hz
  rcases Nat.lt_or_eq_of_le hz with hlt|rfl
  · exact hall z (by omega)
  · rw [ht]
    exact ⟨hg.1.2, hg.2⟩

lemma run_valid {s : Check} (h : Valid s) (n : ℕ) : Valid (run n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (step_valid h)

lemma check {s t : Check} (h : Valid s) (n : ℕ) (he : run n s = t) : Valid t :=
  he ▸ run_valid h n

section

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk192 : Valid ⟨192, 37, true⟩ := check zero_valid 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk384 : Valid ⟨384, 75, true⟩ := check chk192 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk576 : Valid ⟨576, 112, true⟩ := check chk384 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk768 : Valid ⟨768, 149, true⟩ := check chk576 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk960 : Valid ⟨960, 185, true⟩ := check chk768 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1152 : Valid ⟨1152, 221, true⟩ := check chk960 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1344 : Valid ⟨1344, 259, true⟩ := check chk1152 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1536 : Valid ⟨1536, 295, true⟩ := check chk1344 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1728 : Valid ⟨1728, 332, true⟩ := check chk1536 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk1920 : Valid ⟨1920, 367, true⟩ := check chk1728 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2112 : Valid ⟨2112, 405, true⟩ := check chk1920 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2304 : Valid ⟨2304, 441, true⟩ := check chk2112 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2496 : Valid ⟨2496, 479, true⟩ := check chk2304 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2688 : Valid ⟨2688, 516, true⟩ := check chk2496 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2880 : Valid ⟨2880, 553, true⟩ := check chk2688 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk2942 : Valid ⟨2942, 565, true⟩ := check chk2880 62 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3134 : Valid ⟨3134, 602, true⟩ := check chk2942 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3326 : Valid ⟨3326, 638, true⟩ := check chk3134 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3518 : Valid ⟨3518, 676, true⟩ := check chk3326 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3710 : Valid ⟨3710, 711, true⟩ := check chk3518 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk3902 : Valid ⟨3902, 748, true⟩ := check chk3710 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4094 : Valid ⟨4094, 785, true⟩ := check chk3902 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4286 : Valid ⟨4286, 821, true⟩ := check chk4094 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4478 : Valid ⟨4478, 858, true⟩ := check chk4286 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4670 : Valid ⟨4670, 893, true⟩ := check chk4478 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk4862 : Valid ⟨4862, 932, true⟩ := check chk4670 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5054 : Valid ⟨5054, 968, true⟩ := check chk4862 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5246 : Valid ⟨5246, 1007, true⟩ := check chk5054 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5438 : Valid ⟨5438, 1044, true⟩ := check chk5246 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5630 : Valid ⟨5630, 1080, true⟩ := check chk5438 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk5822 : Valid ⟨5822, 1118, true⟩ := check chk5630 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6014 : Valid ⟨6014, 1154, true⟩ := check chk5822 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6206 : Valid ⟨6206, 1190, true⟩ := check chk6014 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6398 : Valid ⟨6398, 1228, true⟩ := check chk6206 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6590 : Valid ⟨6590, 1263, true⟩ := check chk6398 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6782 : Valid ⟨6782, 1301, true⟩ := check chk6590 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk6974 : Valid ⟨6974, 1337, true⟩ := check chk6782 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7166 : Valid ⟨7166, 1375, true⟩ := check chk6974 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7358 : Valid ⟨7358, 1411, true⟩ := check chk7166 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7550 : Valid ⟨7550, 1448, true⟩ := check chk7358 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7742 : Valid ⟨7742, 1486, true⟩ := check chk7550 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk7934 : Valid ⟨7934, 1521, true⟩ := check chk7742 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8126 : Valid ⟨8126, 1559, true⟩ := check chk7934 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8318 : Valid ⟨8318, 1595, true⟩ := check chk8126 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8510 : Valid ⟨8510, 1632, true⟩ := check chk8318 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8702 : Valid ⟨8702, 1669, true⟩ := check chk8510 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk8894 : Valid ⟨8894, 1705, true⟩ := check chk8702 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9086 : Valid ⟨9086, 1741, true⟩ := check chk8894 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9278 : Valid ⟨9278, 1780, true⟩ := check chk9086 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9470 : Valid ⟨9470, 1816, true⟩ := check chk9278 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9662 : Valid ⟨9662, 1854, true⟩ := check chk9470 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk9854 : Valid ⟨9854, 1891, true⟩ := check chk9662 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10046 : Valid ⟨10046, 1928, true⟩ := check chk9854 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10238 : Valid ⟨10238, 1964, true⟩ := check chk10046 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10430 : Valid ⟨10430, 1999, true⟩ := check chk10238 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10622 : Valid ⟨10622, 2037, true⟩ := check chk10430 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk10814 : Valid ⟨10814, 2075, true⟩ := check chk10622 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11006 : Valid ⟨11006, 2111, true⟩ := check chk10814 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11198 : Valid ⟨11198, 2148, true⟩ := check chk11006 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11390 : Valid ⟨11390, 2184, true⟩ := check chk11198 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11582 : Valid ⟨11582, 2221, true⟩ := check chk11390 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11774 : Valid ⟨11774, 2259, true⟩ := check chk11582 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk11966 : Valid ⟨11966, 2296, true⟩ := check chk11774 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12158 : Valid ⟨12158, 2332, true⟩ := check chk11966 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12350 : Valid ⟨12350, 2370, true⟩ := check chk12158 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12542 : Valid ⟨12542, 2406, true⟩ := check chk12350 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12734 : Valid ⟨12734, 2443, true⟩ := check chk12542 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk12926 : Valid ⟨12926, 2478, true⟩ := check chk12734 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13118 : Valid ⟨13118, 2516, true⟩ := check chk12926 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13310 : Valid ⟨13310, 2553, true⟩ := check chk13118 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13502 : Valid ⟨13502, 2591, true⟩ := check chk13310 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13694 : Valid ⟨13694, 2627, true⟩ := check chk13502 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk13886 : Valid ⟨13886, 2664, true⟩ := check chk13694 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14078 : Valid ⟨14078, 2703, true⟩ := check chk13886 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14270 : Valid ⟨14270, 2737, true⟩ := check chk14078 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14462 : Valid ⟨14462, 2775, true⟩ := check chk14270 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14654 : Valid ⟨14654, 2811, true⟩ := check chk14462 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk14846 : Valid ⟨14846, 2846, true⟩ := check chk14654 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15038 : Valid ⟨15038, 2884, true⟩ := check chk14846 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15230 : Valid ⟨15230, 2922, true⟩ := check chk15038 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15422 : Valid ⟨15422, 2958, true⟩ := check chk15230 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15614 : Valid ⟨15614, 2994, true⟩ := check chk15422 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15806 : Valid ⟨15806, 3030, true⟩ := check chk15614 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk15998 : Valid ⟨15998, 3067, true⟩ := check chk15806 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16190 : Valid ⟨16190, 3104, true⟩ := check chk15998 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16382 : Valid ⟨16382, 3142, true⟩ := check chk16190 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16574 : Valid ⟨16574, 3179, true⟩ := check chk16382 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16766 : Valid ⟨16766, 3217, true⟩ := check chk16574 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk16958 : Valid ⟨16958, 3254, true⟩ := check chk16766 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17150 : Valid ⟨17150, 3289, true⟩ := check chk16958 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17342 : Valid ⟨17342, 3325, true⟩ := check chk17150 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17534 : Valid ⟨17534, 3362, true⟩ := check chk17342 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17726 : Valid ⟨17726, 3401, true⟩ := check chk17534 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk17918 : Valid ⟨17918, 3437, true⟩ := check chk17726 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18110 : Valid ⟨18110, 3473, true⟩ := check chk17918 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18302 : Valid ⟨18302, 3510, true⟩ := check chk18110 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18494 : Valid ⟨18494, 3548, true⟩ := check chk18302 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18686 : Valid ⟨18686, 3584, true⟩ := check chk18494 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk18878 : Valid ⟨18878, 3622, true⟩ := check chk18686 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19070 : Valid ⟨19070, 3658, true⟩ := check chk18878 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19262 : Valid ⟨19262, 3696, true⟩ := check chk19070 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19454 : Valid ⟨19454, 3732, true⟩ := check chk19262 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19646 : Valid ⟨19646, 3768, true⟩ := check chk19454 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk19838 : Valid ⟨19838, 3807, true⟩ := check chk19646 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20030 : Valid ⟨20030, 3842, true⟩ := check chk19838 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20222 : Valid ⟨20222, 3878, true⟩ := check chk20030 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20414 : Valid ⟨20414, 3916, true⟩ := check chk20222 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20606 : Valid ⟨20606, 3954, true⟩ := check chk20414 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20798 : Valid ⟨20798, 3990, true⟩ := check chk20606 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk20990 : Valid ⟨20990, 4026, true⟩ := check chk20798 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21182 : Valid ⟨21182, 4064, true⟩ := check chk20990 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21374 : Valid ⟨21374, 4101, true⟩ := check chk21182 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21566 : Valid ⟨21566, 4137, true⟩ := check chk21374 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21758 : Valid ⟨21758, 4175, true⟩ := check chk21566 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk21950 : Valid ⟨21950, 4210, true⟩ := check chk21758 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22142 : Valid ⟨22142, 4249, true⟩ := check chk21950 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22334 : Valid ⟨22334, 4284, true⟩ := check chk22142 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22526 : Valid ⟨22526, 4320, true⟩ := check chk22334 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22718 : Valid ⟨22718, 4359, true⟩ := check chk22526 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk22910 : Valid ⟨22910, 4394, true⟩ := check chk22718 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23102 : Valid ⟨23102, 4431, true⟩ := check chk22910 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23294 : Valid ⟨23294, 4469, true⟩ := check chk23102 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23486 : Valid ⟨23486, 4506, true⟩ := check chk23294 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23678 : Valid ⟨23678, 4543, true⟩ := check chk23486 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk23870 : Valid ⟨23870, 4579, true⟩ := check chk23678 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24062 : Valid ⟨24062, 4616, true⟩ := check chk23870 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24254 : Valid ⟨24254, 4652, true⟩ := check chk24062 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24446 : Valid ⟨24446, 4690, true⟩ := check chk24254 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24638 : Valid ⟨24638, 4726, true⟩ := check chk24446 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk24830 : Valid ⟨24830, 4763, true⟩ := check chk24638 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25022 : Valid ⟨25022, 4799, true⟩ := check chk24830 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25214 : Valid ⟨25214, 4837, true⟩ := check chk25022 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25406 : Valid ⟨25406, 4873, true⟩ := check chk25214 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25598 : Valid ⟨25598, 4912, true⟩ := check chk25406 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25790 : Valid ⟨25790, 4947, true⟩ := check chk25598 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk25982 : Valid ⟨25982, 4985, true⟩ := check chk25790 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26174 : Valid ⟨26174, 5021, true⟩ := check chk25982 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26366 : Valid ⟨26366, 5057, true⟩ := check chk26174 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26558 : Valid ⟨26558, 5094, true⟩ := check chk26366 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26750 : Valid ⟨26750, 5131, true⟩ := check chk26558 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk26942 : Valid ⟨26942, 5168, true⟩ := check chk26750 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27134 : Valid ⟨27134, 5205, true⟩ := check chk26942 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27326 : Valid ⟨27326, 5241, true⟩ := check chk27134 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27518 : Valid ⟨27518, 5279, true⟩ := check chk27326 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27710 : Valid ⟨27710, 5315, true⟩ := check chk27518 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk27902 : Valid ⟨27902, 5352, true⟩ := check chk27710 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28094 : Valid ⟨28094, 5390, true⟩ := check chk27902 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28286 : Valid ⟨28286, 5427, true⟩ := check chk28094 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28478 : Valid ⟨28478, 5462, true⟩ := check chk28286 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28670 : Valid ⟨28670, 5498, true⟩ := check chk28478 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk28862 : Valid ⟨28862, 5537, true⟩ := check chk28670 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29054 : Valid ⟨29054, 5573, true⟩ := check chk28862 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29246 : Valid ⟨29246, 5607, true⟩ := check chk29054 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29438 : Valid ⟨29438, 5645, true⟩ := check chk29246 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29630 : Valid ⟨29630, 5681, true⟩ := check chk29438 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk29822 : Valid ⟨29822, 5720, true⟩ := check chk29630 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk30014 : Valid ⟨30014, 5757, true⟩ := check chk29822 192 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma chk30030 : Valid ⟨30030, 5760, true⟩ := check chk30014 16 (by decide +kernel)

end

lemma R_initial : R 2942 = 565 := (chk2942 rfl).1

lemma R_period (z : ℕ) : R (z+30030) = R z + 5760 := by
  induction z with
  | zero => rw [zero_add, R_zero, zero_add]; exact (chk30030 rfl).1
  | succ z ih =>
    rw [Nat.succ_add, R_succ, ih, R_succ, Nat.add_right_comm z 30030 1,
      Nat.gcd_add_self_left]
    omega

lemma R_bounds (z : ℕ) :
    192*z ≤ 1001*R z + 3359 ∧ 1001*R z ≤ 192*z + 3551 := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hl : z ≤ 30030
    · exact (chk30030 rfl).2 z hl
    · have hi := ih (z-30030) (by omega)
      have he := R_period (z-30030)
      rw [Nat.sub_add_cancel (by omega)] at he
      omega

lemma R_jump {z v : ℕ} (hlt : z < v) (hc : Nat.gcd v 30030 = 2)
    (hm : ∀ x : ℕ, z < x → Nat.gcd x 30030 = 2 → v ≤ x) :
    R v = R z + 1 := by
  have hsame (x : ℕ) (h₁ : z ≤ x) (h₂ : x < v) : R x = R z := by
    induction x, h₁ using Nat.le_induction with
    | base => rfl
    | succ x hx ih =>
      rw [R_succ, if_neg (show Nat.gcd (x+1) 30030 ≠ 2 from
        fun h ↦ h₂.not_ge (hm _ (by omega) h)), add_zero]
      exact ih (by omega)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v ≠ 0 by omega)
  rw [R_succ, if_pos hc, hsame w (by omega) (by omega)]

lemma R_same {k : ℕ} (h : selected k ≠ 2) : R (b (k+1) 2) = R (b k 2) := by
  rw [b_stays (Ne.symm h)]

lemma R_band {k h l : ℕ} (he : R (b k 2) + 2 = h)
    (hl : 192*l*(k+2) + 3551000 < 1001000*(h-2))
    (hu : 1001000*(h-2) + 3359000 < 192*770*(k+2)) :
    l*(k+2) < 1000*b k 2 ∧ 1000*b k 2 < 770*(k+2) := by
  have ht := R_bounds (b k 2)
  rw [mul_assoc] at hl
  omega

lemma R_ratio {k h l : ℕ} (he : R (b k 2) + 2 = h)
    (hl : 192*l*(k+2) + 5553000 < 1001000*h)
    (hu : 1001000*h + 1357000 < 192*770*(k+2)) :
    l*(k+2) < 1000*b k 2 ∧ 1000*b k 2 < 770*(k+2) := by
  exact R_band he (by omega) (by omega)

end A361504Two

namespace A361504Two

open A361504Closure

lemma R_step {k : ℕ} (H : Bands k) (h : selected k = 2) :
    R (b (k+1) 2) = R (b k 2) + 1 := by
  obtain ⟨hlt, _, hc, hm⟩ := H.step2 h
  rw [b_update h]
  exact R_jump hlt hc hm

end A361504Two

namespace Replay
open A361504Closure

inductive Fits (k : ℕ) : R → Prop where
  | mk {a z c d e f g h i : ℕ}
      (ha : (item k).gcd 30030 = a.gcd 30030)
      (hz : (item (k + 1)).gcd 30030 = z.gcd 30030)
      (hc : b k 3 = c) (hd : b k 5 = d) (he : b k 7 = e)
      (hf : b k 11 = f) (hg : b k 13 = g)
      (hh : A361504Two.R (b k 2) + 2 = h)
      (hi : outside k = i) (hr : rough k)
      (hl : ∀ q : ℕ, q.Prime → 13 < q → 1000 * b k q ≤ 720 * (k + 2)) :
      Fits k (.st a z c d e f g h i)

lemma fits_initial : Fits 3998 initial := by
  obtain ⟨hx, hy, h2, h3, h5, h7, h11, h13, h17, h19, hother, ho, hr⟩ :=
    A361504Prefix.initial
  refine .mk (congrArg (fun x : ℕ ↦ x.gcd 30030) hx) (congrArg (fun x : ℕ ↦ x.gcd 30030) hy)
    h3 h5 h7 h11 h13 ?_ ho hr ?_
  · rw [h2, A361504Two.R_initial]
  · intro q hq hq13
    by_cases hgt : 19 < q
    · rw [hother q hgt]
      decide
    · have he : q = 17 ∨ q = 19 := by
        have hu : q ≤ 19 := by omega
        interval_cases q <;> first | decide | exact absurd hq (by decide)
      rcases he with rfl | rfl
      · rw [h17]
        decide
      · rw [h19]
        decide

lemma Fits.bands {k : ℕ} {s : R} (h : Fits k s) (hk : 3998 ≤ k) (hs : Safe (k + 2) s) :
    Bands k ∧ rough k ∧ 10000 * outside k < 59 * (k + 2) ∧
      (k + 2 ≤ 50000 → 10000 * outside k < 58 * (k + 2)) := by
  cases h with
  | mk ha hz hc hd he hf hg hh hi hr hl =>
    rw [Safe, ← hc, ← hd, ← he, ← hf, ← hg, ← hi] at hs
    obtain ⟨c₁, c₂, d₁, d₂, e₁, e₂, f₁, f₂, g₁, g₂, h₁, h₂, i₁, i₂⟩ := hs
    exact ⟨⟨hk, A361504Two.R_ratio hh h₁ h₂, ⟨g₁, g₂⟩, ⟨c₁, c₂⟩, ⟨d₁, d₂⟩,
      ⟨e₁, e₂⟩, ⟨f₁, f₂⟩, hl⟩, hr, i₁, i₂⟩

lemma Fits.aligned {k : ℕ} {s : R} (h : Fits k s) : Replay.aligned k s := by
  cases h with
  | mk _ _ _ _ he _ hg _ _ _ _ => exact .mk he hg

lemma gcd_divisor_test {x y q : ℕ} (h : x.gcd 30030 = y.gcd 30030) (hd : q ∣ 30030) :
    q ∣ y ↔ q ∣ x := by
  constructor
  · intro hy
    have hg := Nat.dvd_gcd hy hd
    rw [← h] at hg
    exact hg.trans (Nat.gcd_dvd_left _ _)
  · intro hx
    have hg := Nat.dvd_gcd hx hd
    rw [h] at hg
    exact hg.trans (Nat.gcd_dvd_left _ _)

lemma matched_test {k a z q : ℕ} (ha : (item k).gcd 30030 = a.gcd 30030)
    (hz : (item (k + 1)).gcd 30030 = z.gcd 30030) (hq : q.Prime) (hd : q ∣ 30030) :
    (a * z) % q ≠ 0 ↔ ¬q ∣ item k * item (k + 1) := by
  rw [ne_eq, ← Nat.dvd_iff_mod_eq_zero, hq.dvd_mul, hq.dvd_mul,
    gcd_divisor_test ha hd, gcd_divisor_test hz hd]

set_option maxHeartbeats 1200000 in
lemma Fits.succ {k : ℕ} {s : R} (h : Fits k s) (H : Bands k)
    (hbig : 13 < selected k → 1000 * item (k + 2) ≤ 720 * (k + 3)) :
    Fits (k + 1) (step s) := by
  cases h with
  | @mk a z c d e f g h i ha hz hc hd he hf hg hh hi hr hl =>
    have hr' : rough (k + 1) := rough_succ hr (fun hgt ↦ H.step_large (hbig hgt))
    have hl' (q : ℕ) (hq : q.Prime) (hgt : 13 < q) :
        1000 * b (k + 1) q ≤ 720 * (k + 1 + 2) := by
      rw [b_succ]
      split
      · next heq => exact hbig (heq ▸ hgt)
      · have := hl q hq hgt
        omega
    have old (q : ℕ) (hq : q.Prime) (hdq : q ∣ 30030) (hlt : q < selected k) :
        ¬(a * z) % q ≠ 0 :=
      fun hn ↦ (matched_test ha hz hq hdq).mp hn (smaller_dvd hq hlt)
    have hit (q : ℕ) (hs : selected k = q) (hdq : q ∣ 30030) : (a * z) % q ≠ 0 := by
      subst q
      exact (matched_test ha hz (selected_prime k) hdq).mpr (selected_spec k).2
    have same (hn : selected k ≠ 2) : A361504Two.R (b (k + 1) 2) + 2 = h := by
      rw [A361504Two.R_same hn, hh]
    have keep (hn : selected k ≤ 13) : outside (k + 1) = i := by
      rw [outside_succ, if_neg (by omega), add_zero, hi]
    rw [step_eq]
    by_cases hsmall : selected k ≤ 13
    · rcases internal_cases (selected_prime k) hsmall with hs | hs | hs | hs | hs | hs
      · rw [if_pos (hit 2 hs (by decide))]
        have ht : A361504Two.R (b (k + 1) 2) + 2 = h + 1 := by
          rw [A361504Two.R_step H hs]
          omega
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ ht (keep hsmall) hr' hl'
        · exact (H.step2 hs).2.2.1.trans (by decide)
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_pos (hit 3 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step3 hs, hc]
        · rw [b_update hs, H.step3 hs, hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_pos (hit 5 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step5 hs, hd, he, hf]
        · rw [b_stays (by omega), hc]
        · rw [b_update hs, H.step5 hs, hd, he, hf]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_neg (old 5 (by decide) (by decide) (by omega)),
            if_pos (hit 7 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step7 hs, hd, he, hf]
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_update hs, H.step7 hs, hd, he, hf]
        · rw [b_stays (by omega), hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_neg (old 5 (by decide) (by decide) (by omega)),
            if_neg (old 7 (by decide) (by decide) (by omega)),
            if_pos (hit 11 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step11 hs, hd, he, hf]
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_update hs, H.step11 hs, hd, he, hf]
        · rw [b_stays (by omega), hg]
      · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
            if_neg (old 3 (by decide) (by decide) (by omega)),
            if_neg (old 5 (by decide) (by decide) (by omega)),
            if_neg (old 7 (by decide) (by decide) (by omega)),
            if_neg (old 11 (by decide) (by decide) (by omega)),
            if_pos (hit 13 hs (by decide))]
        refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) (keep hsmall) hr' hl'
        · rw [H.step13 hs, hg]
        · rw [b_stays (by omega), hc]
        · rw [b_stays (by omega), hd]
        · rw [b_stays (by omega), he]
        · rw [b_stays (by omega), hf]
        · rw [b_update hs, H.step13 hs, hg]
    · rw [if_neg (old 2 (by decide) (by decide) (by omega)),
          if_neg (old 3 (by decide) (by decide) (by omega)),
          if_neg (old 5 (by decide) (by decide) (by omega)),
          if_neg (old 7 (by decide) (by decide) (by omega)),
          if_neg (old 11 (by decide) (by decide) (by omega)),
          if_neg (old 13 (by decide) (by decide) (by omega))]
      have ht : outside (k + 1) = i + 1 := by rw [outside_succ, if_pos (by omega), hi]
      refine .mk hz ?_ ?_ ?_ ?_ ?_ ?_ (same (by omega)) ht hr' hl'
      · exact (H.step_large (hbig (by omega))).gcd_eq_one.trans (by decide)
      · rw [b_stays (by omega), hc]
      · rw [b_stays (by omega), hd]
      · rw [b_stays (by omega), he]
      · rw [b_stays (by omega), hf]
      · rw [b_stays (by omega), hg]

theorem follows_of_bounds (hsafe : ∀ j, Safe (4000 + j) (step^[j] initial))
    (houter : ∀ k, Bands k → rough k → 10000 * outside k < 59 * (k + 2) →
      (k + 2 ≤ 50000 → 10000 * outside k < 58 * (k + 2)) →
      13 < selected k → 1000 * item (k + 2) ≤ 720 * (k + 3)) : follows := by
  have safe' (j : ℕ) : Safe (3998 + j + 2) (step^[j] initial) := by
    rw [show 3998 + j + 2 = 4000 + j by omega]
    exact hsafe j
  have fit (j : ℕ) : Fits (3998 + j) (step^[j] initial) := by
    induction j with
    | zero => exact fits_initial
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨H, hr, hi, hi'⟩ := ih.bands (by omega) (safe' j)
      exact ih.succ H (houter _ H hr hi hi')
  intro j
  refine ⟨(fit j).aligned, ?_⟩
  intro p hp h17
  have hs : p ≤ 13 := by
    by_contra! hgt
    interval_cases p <;> exact absurd hp (by decide)
  have H := ((fit j).bands (by omega) (safe' j)).1
  have := H.minimum hp hs
  have := H.two
  omega

end Replay

namespace A361504Bounds

open Finset

def P (p : ℕ) : Finset ℕ := (range p).filter Nat.Prime

def V (p : ℕ) : ℕ := ∏ q ∈ P p, q

def F (p : ℕ) : ℕ := ∏ q ∈ P p, (q - 1)

def K (p : ℕ) : ℕ := 2 ^ (P p).card

theorem mem_P {p q : ℕ} : q ∈ P p ↔ q < p ∧ q.Prime := by
  simp [P]

theorem V_pos (p : ℕ) : 0 < V p :=
  prod_pos fun _ h ↦ (mem_P.mp h).2.pos

private theorem step {q p : ℕ} (hq : q.Prime) (h43 : 43 ≤ q) (hgap : p ≤ 2 * q)
    (hset : P p = insert q (P q))
    (ih : V q * (125 * K q * q) ^ 2 < (27 * F q) ^ 2) :
    V p * (125 * K p * p) ^ 2 < (27 * F p) ^ 2 := by
  have hx : q ∉ P q := fun h ↦ (lt_irrefl q) (mem_P.mp h).1
  have hv : V p = q * V q := by unfold V; rw [hset, prod_insert hx]
  have hf : F p = (q - 1) * F q := by unfold F; rw [hset, prod_insert hx]
  have hk : K p = K q * 2 := by unfold K; rw [hset, card_insert_of_notMem hx, pow_succ]
  have hcoef : 16 * q ≤ (q - 1) ^ 2 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h43
    rw [show 43 + z - 1 = 42 + z by omega]
    nlinarith
  rw [hv, hf, hk]
  calc
    _ ≤ q * V q * (125 * (K q * 2) * (2 * q)) ^ 2 := by gcongr
    _ = 16 * q * (V q * (125 * K q * q) ^ 2) := by ring
    _ < 16 * q * (27 * F q) ^ 2 := Nat.mul_lt_mul_of_pos_left ih (by omega)
    _ ≤ (q - 1) ^ 2 * (27 * F q) ^ 2 := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem bertrand_bound {p : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) :
    V p * (125 * K p * p) ^ 2 < (27 * F p) ^ 2 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p = 43
    · subst p
      decide +kernel
    have hmem : 43 ∈ P p := mem_P.mpr ⟨by omega, by decide⟩
    have hne : (P p).Nonempty := ⟨43, hmem⟩
    let q := (P p).max' hne
    have hqmem : q ∈ P p := max'_mem _ _
    obtain ⟨hqp, hq⟩ := mem_P.mp hqmem
    have hq43 : 43 ≤ q := le_max' _ _ hmem
    have hgap : p ≤ 2 * q := by
      obtain ⟨r, hr, hqr, hrq⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
      by_contra! hbad
      have rm : r ∈ P p := mem_P.mpr ⟨by omega, hr⟩
      exact hqr.not_ge (le_max' _ _ rm)
    have hset : P p = insert q (P q) := by
      ext r
      rw [mem_insert]
      constructor
      · intro hr
        have hrq : r ≤ q := le_max' _ _ hr
        exact hrq.eq_or_lt.imp_right fun hlt ↦ mem_P.mpr ⟨hlt, (mem_P.mp hr).2⟩
      · rintro (rfl | hr)
        · exact hqmem
        · exact mem_P.mpr ⟨(mem_P.mp hr).1.trans hqp, (mem_P.mp hr).2⟩
    exact step hq hq43 hgap hset (ih q hqp hq hq43)

theorem large_bound {p n e : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hn : 0 < n)
    (hnow : 9 * V p ≤ (5 * n) ^ 2)
    (hlow : 18 * n * F p ≤ 25 * p * V p * (e + K p))
    (hhigh : (3 * e) ^ 2 * V p ≤ (5 * n * K p) ^ 2) : False := by
  have hK : (3 * K p) ^ 2 * V p ≤ (5 * n * K p) ^ 2 := by
    calc
      _ = 9 * V p * K p ^ 2 := by ring
      _ ≤ (5 * n) ^ 2 * K p ^ 2 := Nat.mul_le_mul_right _ hnow
      _ = _ := by ring
  have hsum : (3 * (e + K p)) ^ 2 * V p ≤ (10 * n * K p) ^ 2 := by
    let m := max e (K p)
    have hm : (3 * m) ^ 2 * V p ≤ (5 * n * K p) ^ 2 := by
      rcases le_total e (K p) with h | h
      · simpa [m, max_eq_right h] using hK
      · simpa [m, max_eq_left h] using hhigh
    have hle : e + K p ≤ 2 * m := by unfold m; omega
    calc
      _ ≤ (3 * (2 * m)) ^ 2 * V p := by gcongr
      _ = 4 * ((3 * m) ^ 2 * V p) := by ring
      _ ≤ 4 * (5 * n * K p) ^ 2 := Nat.mul_le_mul_left 4 hm
      _ = _ := by ring
  have hbad : (2 * n) ^ 2 * (27 * F p) ^ 2 ≤
      (2 * n) ^ 2 * (V p * (125 * K p * p) ^ 2) := by
    calc
      _ = (3 * (18 * n * F p)) ^ 2 := by ring
      _ ≤ (3 * (25 * p * V p * (e + K p))) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hlow) 2
      _ = ((3 * (e + K p)) ^ 2 * V p) * ((25 * p) ^ 2 * V p) := by ring
      _ ≤ (10 * n * K p) ^ 2 * ((25 * p) ^ 2 * V p) := Nat.mul_le_mul_right _ hsum
      _ = _ := by ring
  exact (Nat.mul_lt_mul_of_pos_left (bertrand_bound hp h43)
    (show 0 < (2 * n) ^ 2 by positivity)).not_ge hbad

theorem pred_bound {ι : Type*} (S : Finset ι) (u : ι → ℕ) {n D : ℕ}
    (hinj : Set.InjOn u S)
    (hu : ∀ i ∈ S, 0 < u i ∧ 3 * u i ≤ 5 * n ∧ D ∣ u i) :
    3 * S.card * D ≤ 5 * n := by
  have hm : S.card ≤ ((5 * n) / 3) / D := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply Finset.card_le_card_of_injOn u _ hinj
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hu i hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1, (Nat.le_div_iff_mul_le (by decide)).mpr
      (by simpa [mul_comm] using h2)⟩, h3⟩
  calc
    3 * S.card * D = 3 * (S.card * D) := by ring
    _ ≤ 3 * (((5 * n / 3) / D) * D) := by gcongr
    _ ≤ 3 * (5 * n / 3) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ 5 * n := Nat.mul_div_le _ _

theorem upper {ι : Type*} {p n : ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 3 * u i ≤ 5 * n ∧ 0 < v i ∧ 3 * v i ≤ 5 * n)
    (div : ∀ i ∈ I, V p ∣ u i * v i) :
    (3 * I.card) ^ 2 * V p ≤ (5 * n * K p) ^ 2 := by
  classical
  let f (i : ι) := (P p).filter (fun q ↦ q ∣ u i)
  let count (s : Finset ℕ) := (I.filter fun i ↦ f i = s).card
  have hf : Set.MapsTo f (I : Set ι) ((P p).powerset : Set (Finset ℕ)) :=
    fun i _ ↦ mem_powerset.mpr (filter_subset _ _)
  obtain ⟨s, hs, hmax⟩ := exists_max_image (P p).powerset count
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hs' : s ⊆ P p := mem_powerset.mp hs
  let J := I.filter fun i ↦ f i = s
  have hcard : I.card ≤ K p * J.card := by
    calc
      _ = ∑ t ∈ (P p).powerset, count t := Finset.card_eq_sum_card_fiberwise hf
      _ ≤ ∑ _t ∈ (P p).powerset, count s := sum_le_sum hmax
      _ = K p * J.card := by simp [K, J, count]
  let A := ∏ q ∈ s, q
  let B := ∏ q ∈ P p \ s, q
  have hA : 3 * J.card * A ≤ 5 * n := by
    apply pred_bound J u (ui.mono (show (J : Set ι) ⊆ I from fun _ hi ↦ (mem_filter.mp hi).1))
    intro i hi
    obtain ⟨hI, he⟩ := mem_filter.mp hi
    refine ⟨(bounds i hI).1, (bounds i hI).2.1, ?_⟩
    exact Finset.prod_primes_dvd (u i)
      (fun _ hq ↦ Nat.prime_iff.mp (mem_P.mp (hs' hq)).2)
      (fun q hq ↦ (mem_filter.mp (show q ∈ f i by rw [he]; exact hq)).2)
  have hB : 3 * J.card * B ≤ 5 * n := by
    apply pred_bound J v (vi.mono (show (J : Set ι) ⊆ I from fun _ hi ↦ (mem_filter.mp hi).1))
    intro i hi
    obtain ⟨hI, he⟩ := mem_filter.mp hi
    refine ⟨(bounds i hI).2.2.1, (bounds i hI).2.2.2, ?_⟩
    refine Finset.prod_primes_dvd (v i)
      (fun _ hq ↦ Nat.prime_iff.mp (mem_P.mp (mem_sdiff.mp hq).1).2) ?_
    intro q hq
    obtain ⟨hqP, hqs⟩ := mem_sdiff.mp hq
    have hd : q ∣ V p := dvd_prod_of_mem (fun x ↦ x) hqP
    refine ((mem_P.mp hqP).2.dvd_mul.mp (hd.trans (div i hI))).resolve_left ?_
    intro hqu
    exact hqs (he ▸ show q ∈ f i from mem_filter.mpr ⟨hqP, hqu⟩)
  have hprod : B * A = V p := prod_sdiff hs'
  calc
    _ ≤ (3 * (K p * J.card)) ^ 2 * V p := by gcongr
    _ = (3 * J.card * B) * (3 * J.card * A) * K p ^ 2 := by rw [← hprod]; ring
    _ ≤ (5 * n) * (5 * n) * K p ^ 2 := by gcongr
    _ = _ := by ring

def sift (s : Finset ℕ) (a X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun x ↦ a ∣ x ∧ ∀ q ∈ s, ¬ q ∣ x

theorem mem_sift {s : Finset ℕ} {a X x : ℕ} :
    x ∈ sift s a X ↔ (0 < x ∧ x ≤ X) ∧ a ∣ x ∧ ∀ q ∈ s, ¬ q ∣ x := by
  simp [sift]

private theorem split_sift {s : Finset ℕ} {q a : ℕ} (h : a.Coprime q) (X : ℕ) :
    (sift s a X).card = (sift s (a * q) X).card + (sift (insert q s) a X).card := by
  have h₁ : (sift s a X).filter (fun x ↦ q ∣ x) = sift s (a * q) X := by
    ext x
    rw [mem_filter, mem_sift, mem_sift]
    exact ⟨fun h' ↦ ⟨h'.1.1, h.mul_dvd_of_dvd_of_dvd h'.1.2.1 h'.2, h'.1.2.2⟩,
      fun h' ↦ ⟨⟨h'.1, (dvd_mul_right a q).trans h'.2.1, h'.2.2⟩,
        (dvd_mul_left q a).trans h'.2.1⟩⟩
  have h₂ : (sift s a X).filter (fun x ↦ ¬ q ∣ x) = sift (insert q s) a X := by
    ext x
    simp only [mem_filter, mem_sift, forall_mem_insert]
    tauto
  rw [← h₁, ← h₂]
  exact (Finset.card_filter_add_card_filter_not (s := sift s a X) (fun x ↦ q ∣ x)).symm

private theorem sieve_step {L R J A C K q : ℕ} (hq : 1 ≤ q) (hj : L = R + J)
    (hl : C ≤ A * (L + K)) (hu : A * L ≤ C + A * K)
    (rl : C ≤ A * q * (R + K)) (ru : A * q * R ≤ C + A * q * K) :
    C * (q - 1) ≤ A * q * (J + 2 * K) ∧
    A * q * J ≤ C * (q - 1) + A * q * (2 * K) := by
  have h₁ := Nat.mul_le_mul_right q hl
  have h₂ := Nat.mul_le_mul_right q hu
  rw [hj] at h₁ h₂
  have h₃ : C * (q - 1) + C = C * q := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
  constructor <;> linarith only [h₁, h₂, h₃, rl, ru]

set_option maxHeartbeats 800000 in
theorem sieve {s : Finset ℕ} {a w : ℕ} (X : ℕ) (hw : 0 < w) (ha : 0 < a)
    (hprime : ∀ q ∈ s, q.Prime) (hcop : ∀ q ∈ s, ¬ q ∣ a) :
    X * (∏ q ∈ s, (q - 1)) ≤
      w * a * (∏ q ∈ s, q) * ((sift s a (X / w)).card + 2 ^ s.card) ∧
    w * a * (∏ q ∈ s, q) * (sift s a (X / w)).card ≤
      X * (∏ q ∈ s, (q - 1)) + w * a * (∏ q ∈ s, q) * 2 ^ s.card := by
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have hc : (sift ∅ a (X / w)).card = X / (w * a) := by
      simp [sift, Nat.Ioc_filter_dvd_card_eq_div, Nat.div_div_eq_div_mul]
    rw [hc]
    simp only [prod_empty, mul_one, card_empty, pow_zero]
    have h₁ := Nat.mod_lt X (Nat.mul_pos hw ha)
    have h₂ := Nat.mod_add_div X (w * a)
    rw [mul_add, mul_one]
    constructor <;> omega
  | @insert q s hqs ih =>
    have hp := hprime q (mem_insert_self q s)
    have hc : a.Coprime q :=
      (hp.coprime_iff_not_dvd.mpr (hcop q (mem_insert_self q s))).symm
    have hs : ∀ r ∈ s, Nat.Prime r := fun r hr ↦ hprime r (mem_insert_of_mem hr)
    have hn : ∀ r ∈ s, ¬ r ∣ a := fun r hr ↦ hcop r (mem_insert_of_mem hr)
    have hm : ∀ r ∈ s, ¬ r ∣ a * q := by
      intro r hr hd
      have hrq := ((hs r hr).dvd_mul.mp hd).resolve_left (hn r hr)
      have heq := (Nat.prime_dvd_prime_iff_eq (hs r hr) hp).mp hrq
      exact hqs (heq ▸ hr)
    obtain ⟨hl, hu⟩ := ih ha hs hn
    obtain ⟨rl, ru⟩ := ih (Nat.mul_pos ha hp.pos) hs hm
    rw [show w * (a * q) * (∏ r ∈ s, r) = w * a * (∏ r ∈ s, r) * q by ring] at rl ru
    have res := sieve_step hp.pos (split_sift (s := s) hc (X / w)) hl hu rl ru
    rw [prod_insert hqs, prod_insert hqs, card_insert_of_notMem hqs, pow_succ]
    convert res using 2 <;> ring

theorem lower {p r n e : ℕ} (hp : p.Prime) (hr : r ≤ p)
    (hcount : (sift (P r) p (18 * n / 25)).card ≤ e) :
    18 * n * F r ≤ 25 * p * V r * (e + K r) := by
  have hprime : ∀ q ∈ P r, Nat.Prime q := fun _ h ↦ (mem_P.mp h).2
  have hcop : ∀ q ∈ P r, ¬ q ∣ p := by
    intro q h hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq (hprime q h) hp).mp hdiv
    exact ((mem_P.mp h).1.trans_le hr).ne heq
  exact (sieve (18 * n) (show 0 < 25 by decide) hp.pos hprime hcop).1.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcount _))

theorem count_small {ι : Type*} {p r n x : ℕ} (I : Finset ι) (labels : ι → ℕ)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P r, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) (hbig : 18 * n < 25 * x) :
    (sift (P r) p (18 * n / 25)).card ≤ I.card := by
  apply le_trans _ (Finset.card_image_le (s := I) (f := labels))
  apply card_le_card
  intro z hz
  obtain ⟨⟨hpos, hle⟩, hd, hrest⟩ := mem_sift.mp hz
  exact Finset.mem_image.mpr (hit z hpos (by omega) hd hrest)

theorem current {p n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ua : 3 * a ≤ 5 * n) (ub : 3 * b ≤ 5 * n) (hd : V p ∣ a * b) :
    9 * V p ≤ (5 * n) ^ 2 := by
  calc
    _ ≤ 9 * (a * b) := Nat.mul_le_mul_left 9 (Nat.le_of_dvd (Nat.mul_pos ha hb) hd)
    _ = 3 * a * (3 * b) := by ring
    _ ≤ (5 * n) ^ 2 := by rw [sq]; exact Nat.mul_le_mul ua ub

theorem V_dvd_of_le {p x : ℕ}
    (hle : p ≤ OMA.S_oeis_a361504.leastNonDivPrime x) : V p ∣ x := by
  refine Finset.prod_primes_dvd x (fun q hq ↦ Nat.prime_iff.mp (mem_P.mp hq).2) ?_
  intro q hq
  by_contra h
  have hs : OMA.S_oeis_a361504.leastNonDivPrime x ≤ q :=
    Nat.sInf_le (s := {r : ℕ | r.Prime ∧ ¬ r ∣ x}) ⟨(mem_P.mp hq).2, h⟩
  exact (mem_P.mp hq).1.not_ge (hle.trans hs)

theorem large_external {ι : Type*} {p n x a b : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (ua : 3 * a ≤ 5 * n) (ub : 3 * b ≤ 5 * n)
    (hd : V p ∣ a * b) (I : Finset ι) (u v labels : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 3 * u i ≤ 5 * n ∧ 0 < v i ∧ 3 * v i ≤ 5 * n)
    (div : ∀ i ∈ I, V p ∣ u i * v i)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P p, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25 * x ≤ 18 * n := by
  by_contra! hbig
  exact large_bound hp h43 hn (current ha hb ua ub hd)
    (lower hp le_rfl (count_small I labels hit hbig)) (upper I u v ui vi bounds div)


end A361504Bounds

namespace A361504Bounds

open Finset

def rough (W t : ℕ) := (Ioc 0 t).filter fun i ↦ W.gcd i = 1

def C (W t : ℕ) := (rough W t).card

private theorem C_succ (W t : ℕ) :
    C W (t+1) = C W t + if W.gcd (t+1) = 1 then 1 else 0 := by
  have eq : Ioc 0 (t+1) = insert (t+1) (Ioc 0 t) := by
    ext i
    simp only [mem_Ioc, mem_insert]
    omega
  have hm : t+1 ∉ rough W t := by simp [rough]
  unfold C rough
  rw [eq, filter_insert]
  split
  · exact card_insert_of_notMem hm
  · simp

private def scan (W : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, i, c =>
    let z := c + if Nat.gcd W (i+1) = 1 then 1 else 0
    test (i+1) z && scan W test l (i+1) z

private theorem scan_ok (W : ℕ) (test : ℕ → ℕ → Bool) (l i : ℕ)
    (h : scan W test l i (C W i) = true) (t : ℕ) (ht : i < t) (hl : t ≤ i+l) :
    test t (C W t) = true := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    simp only [scan, ← C_succ, Bool.and_eq_true] at h
    by_cases he : t = i + 1
    · subst t
      exact h.1
    · exact ih (i+1) h.2 (by omega) (by omega)

private def wheelTest (i c : ℕ) : Bool :=
  decide (480*i ≤ 2310*c + 5340 ∧ 2310*c ≤ 480*i + 5820 ∧ (i = 2310 → c = 480))

private def test17 (i c : ℕ) : Bool :=
  decide ((100 ≤ i → 187*(i+1) ≤ 1000*c) ∧ (1500 ≤ i → 190*(i+1) ≤ 1000*c))

private def test29 (i c : ℕ) : Bool := decide (99 ≤ i → 150*(i+1) ≤ 1000*c)

private def test31 (i c : ℕ) : Bool := decide (59 ≤ i → 120*(i+1) ≤ 1000*c)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem wheelSmall : scan 2310 wheelTest 2310 0 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite17 : scan 30030 test17 3000 0 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite29 : scan 223092870 test29 3000 0 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem finite31 : scan 6469693230 test31 3000 0 0 = true := by decide +kernel

private theorem init_scan (W : ℕ) (test : ℕ → ℕ → Bool) (l : ℕ)
    (h : scan W test l 0 0 = true) (t : ℕ) (ht : 0 < t) (hl : t ≤ l) :
    test t (C W t) = true :=
  scan_ok W test l 0 (by simpa [C, rough] using h) t ht (by omega)

set_option maxRecDepth 10000 in
private theorem wheel_period (t : ℕ) : C 2310 (t+2310) = C 2310 t + 480 := by
  induction t with
  | zero =>
    have h := init_scan 2310 wheelTest 2310 wheelSmall 2310 (by decide) le_rfl
    have hh := (of_decide_eq_true h).2.2 rfl
    simpa [show C 2310 0 = 0 by simp [C, rough]] using hh
  | succ t ih =>
    rw [show t+1+2310 = t+2310+1 by omega, C_succ 2310 (t+2310), ih, C_succ 2310 t,
      show t+2310+1 = t+1+2310 by omega]
    have he := Nat.gcd_add_self_right 2310 (t+1)
    split_ifs <;> omega

private theorem wheel_estimate (t : ℕ) :
    480*t ≤ 2310*C 2310 t + 5340 ∧ 2310*C 2310 t ≤ 480*t + 5820 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 0
    · subst t; simp [C, rough]
    by_cases ht : t ≤ 2310
    · have hh := init_scan 2310 wheelTest 2310 wheelSmall t (by omega) ht
      unfold wheelTest at hh
      exact ⟨(of_decide_eq_true hh).1, (of_decide_eq_true hh).2.1⟩
    have hsmall := ih (t-2310) (by omega)
    have hw := wheel_period (t-2310)
    rw [Nat.sub_add_cancel (by omega)] at hw
    omega

private theorem C_loss (t W d : ℕ) (hw : 2310 ∣ W) (hd : d.Prime) :
    C W t ≤ C (W*d) t + C 2310 (t/d) := by
  let s := rough W t
  have h₁ : (s.filter fun x ↦ ¬ d ∣ x).card ≤ C (W*d) t := by
    apply card_le_card
    intro x hx
    obtain ⟨hx, hdx⟩ := mem_filter.mp hx
    obtain ⟨hr, hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hr, Nat.coprime_mul_iff_left.mpr
      ⟨hc, hd.coprime_iff_not_dvd.mpr hdx⟩⟩
  have h₂ : (s.filter fun x ↦ d ∣ x).card ≤ C 2310 (t/d) := by
    apply Finset.card_le_card_of_injOn (fun x ↦ x / d)
    · intro x hx
      obtain ⟨hx, hdx⟩ := mem_filter.mp hx
      obtain ⟨hr, hc⟩ := mem_filter.mp hx
      obtain ⟨hp, hu⟩ := mem_Ioc.mp hr
      have hcp : W.Coprime x := hc
      have hdiv : x / d ∣ x := ⟨d, (Nat.div_mul_cancel hdx).symm⟩
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hp hdx) hd.pos, Nat.div_le_div_right hu⟩,
          (hcp.of_dvd_left hw).of_dvd_right hdiv⟩
    · intro x hx y hy hxy
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (fun z ↦ z * d) hxy).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  change s.card ≤ _
  rw [← card_filter_add_card_filter_not (s := s) (fun x ↦ d ∣ x), add_comm]
  exact Nat.add_le_add h₁ h₂

private theorem wheel_sub (t d : ℕ) :
    2310 * C 2310 (t/d) * d ≤ 480*t+5820*d := by
  have h := Nat.mul_le_mul_right d (wheel_estimate (t/d)).2
  linarith only [h, Nat.mul_le_mul_left 480 (Nat.div_mul_le_self t d)]

private theorem lower17_long (t : ℕ) (ht : 3000 ≤ t) :
    190 * (t+1) ≤ 1000 * C 30030 t := by
  have h : C 2310 t ≤ C 30030 t + C 2310 (t/13) :=
    C_loss t 2310 13 (dvd_refl _) (by decide)
  linarith only [ht, h, (wheel_estimate t).1, wheel_sub t 13]

private theorem lower29_long (t : ℕ) (ht : 3000 ≤ t) :
    150 * (t+1) ≤ 1000 * C 223092870 t := by
  have h₁ : C 2310 t ≤ C 30030 t + C 2310 (t/13) :=
    C_loss t 2310 13 (dvd_refl _) (by decide)
  have h₂ : C 30030 t ≤ C 510510 t + C 2310 (t/17) :=
    C_loss t 30030 17 (by decide) (by decide)
  have h₃ : C 510510 t ≤ C 9699690 t + C 2310 (t/19) :=
    C_loss t 510510 19 (by decide) (by decide)
  have h₄ : C 9699690 t ≤ C 223092870 t + C 2310 (t/23) :=
    C_loss t 9699690 23 (by decide) (by decide)
  linarith only [ht, h₁, h₂, h₃, h₄, (wheel_estimate t).1, wheel_sub t 13,
    wheel_sub t 17, wheel_sub t 19, wheel_sub t 23]

theorem wheel17 (t : ℕ) (ht : 100 ≤ t) :
    187 * (t+1) ≤ 1000 * C 30030 t ∧
    (1500 ≤ t → 190 * (t+1) ≤ 1000 * C 30030 t) := by
  rcases le_total t 3000 with h | h
  · have hh := init_scan 30030 test17 3000 finite17 t (by omega) h
    unfold test17 at hh
    exact ⟨(of_decide_eq_true hh).1 ht, (of_decide_eq_true hh).2⟩
  · have := lower17_long t h
    omega

theorem wheel29 (t : ℕ) (ht : 99 ≤ t) : 150 * (t+1) ≤ 1000 * C 223092870 t := by
  rcases le_total t 3000 with h | h
  · have hh := init_scan 223092870 test29 3000 finite29 t (by omega) h
    unfold test29 at hh
    exact of_decide_eq_true hh ht
  · exact lower29_long t h

theorem wheel31 (t : ℕ) (ht : 59 ≤ t) : 120 * (t+1) ≤ 1000 * C 6469693230 t := by
  rcases le_total t 3000 with h | h
  · have hh := init_scan 6469693230 test31 3000 finite31 t (by omega) h
    unfold test31 at hh
    exact of_decide_eq_true hh ht
  · have h₅ : C 223092870 t ≤ C 6469693230 t + C 2310 (t/29) :=
      C_loss t 223092870 29 (by decide) (by decide)
    linarith only [h, h₅, lower29_long t h, wheel_sub t 29]


theorem wheel_count {ι : Type*} {p r n x : ℕ} (hp : p.Prime) (hr : r ≤ p)
    (I : Finset ι) (labels : ι → ℕ)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P r, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) (hbig : 18 * n < 25 * x) :
    C (V r) (18 * n / (25*p)) ≤ I.card := by
  apply le_trans _ (Finset.card_image_le (s := I) (f := labels))
  apply Finset.card_le_card_of_injOn (fun i ↦ p * i)
  · intro i hi
    obtain ⟨hrg,hc⟩ := mem_filter.mp hi
    obtain ⟨hi0, hi1⟩ := mem_Ioc.mp hrg
    have he : 25 * (p*i) ≤ 18*n := by
      have h' := (Nat.le_div_iff_mul_le (show 0 < 25*p by have := hp.pos; omega)).mp hi1
      nlinarith
    have hp0 := Nat.mul_pos hp.pos hi0
    have hcop : Nat.Coprime (V r) i := hc
    apply mem_image.mpr
    refine hit (p * i) hp0 (by omega : p * i < x) (dvd_mul_right p i) ?_
    intro q hq hd
    obtain ⟨hlt,hprime⟩ := mem_P.mp hq
    have hqp : ¬ q ∣ p := fun h ↦ (hlt.trans_le hr).ne
      ((Nat.prime_dvd_prime_iff_eq hprime hp).mp h)
    exact (hprime.coprime_iff_not_dvd.mp ((Nat.coprime_prod_left_iff.mp hcop) q hq))
      ((hprime.dvd_mul.mp hd).resolve_left hqp)
  · exact fun i _ j _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h

theorem pass_to_length {p n e c b : ℕ} (hp : p.Prime) (hpb : p ≤ b) (hc : 0 < c)
    (h : c * (18 * n / (25*p) + 1) ≤ 1000 * e) :
    c * (18*n) < 1000*e*(25*b) := by
  have h₁ := Nat.div_add_mod (18*n) (25*p)
  have h₂ := Nat.mod_lt (18*n) (show 0 < 25*p by have := hp.pos; omega)
  have h₃ : 18*n < (18*n/(25*p)+1)*(25*p) := by nlinarith
  exact (Nat.mul_lt_mul_of_pos_left h₃ (by omega : 0 < c)).trans_le (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul h (Nat.mul_le_mul_left 25 hpb))

theorem length_lb {n p b t : ℕ} (hp : p.Prime) (hpb : p ≤ b)
    (h : t * (25 * b) ≤ 18*n) : t ≤ 18*n/(25*p) := by
  apply (Nat.le_div_iff_mul_le (by have := hp.pos; omega)).mpr
  exact (Nat.mul_le_mul_left t (Nat.mul_le_mul_left 25 hpb)).trans h

theorem value17 : V 17 = 30030 := by decide +kernel
theorem value29 : V 29 = 223092870 := by decide +kernel
theorem value31 : V 31 = 6469693230 := by decide +kernel

theorem external17 {ι : Type*} {p n x : ℕ} (hp : p.Prime) (h17 : 17 ≤ p) (h23 : p ≤ 23)
    (hn : 4001 ≤ n) (I : Finset ι) (labels : ι → ℕ) (bound : 10000*I.card ≤ 59*n)
    (early : n ≤ 50000 → 10000*I.card ≤ 58*n)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P 17, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25*x ≤ 18*n := by
  by_contra! hbig
  have hc := wheel_count hp h17 I labels hit hbig
  rw [value17] at hc
  have hw := wheel17 _ (length_lb (n := n) (t := 100) hp h23 (by omega))
  by_cases he : n ≤ 50000
  · have hl := pass_to_length hp h23 (by decide : 0 < 187)
      (hw.1.trans (Nat.mul_le_mul_left 1000 hc))
    have := early he
    omega
  · have hh := hw.2 (length_lb hp h23 (by omega))
    have hl := pass_to_length hp h23 (by decide : 0 < 190)
      (hh.trans (Nat.mul_le_mul_left 1000 hc))
    omega

end A361504Bounds

namespace A361504Bounds

open Finset

private def check (ds : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], a, b => ds.any fun d ↦ (a % d == 0) || (b % d == 0)
  | p :: ps, a, b => check ds ps (a * p) b && check ds ps a (b * p)

def weight (v : ℕ) (ds : List ℕ) : ℕ := (ds.map fun d ↦ v / d).sum

private theorem check_sound {ds ps : List ℕ} {a b x y : ℕ}
    (hp : ∀ q ∈ ps, Nat.Prime q) (h : check ds ps a b = true)
    (hd : ps.prod ∣ x * y) : ∃ d ∈ ds, d ∣ a * x ∨ d ∣ b * y := by
  induction ps generalizing a b x y with
  | nil =>
    simp only [check, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨d, hm, hd | hd⟩ := h
    · exact ⟨d, hm, .inl (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)⟩
    · exact ⟨d, hm, .inr (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd) _)⟩
  | cons p ps ih =>
    have hpr := hp p List.mem_cons_self
    have hs : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)
    rw [check, Bool.and_eq_true] at h
    rw [List.prod_cons] at hd
    rcases hpr.dvd_mul.mp ((dvd_mul_right p _).trans hd) with hx | hy
    · obtain ⟨z, rfl⟩ := hx
      have hz : ps.prod ∣ z * y :=
        Nat.dvd_of_mul_dvd_mul_left hpr.pos (by simpa only [mul_assoc] using hd)
      simpa only [mul_assoc] using ih hs h.1 hz
    · obtain ⟨z, rfl⟩ := hy
      have hz : ps.prod ∣ x * z :=
        Nat.dvd_of_mul_dvd_mul_left hpr.pos (by simpa only [mul_left_comm x p] using hd)
      simpa only [mul_assoc] using ih hs h.2 hz

private def ds29 : List ℕ :=
  [15015, 15249, 15295, 15470, 16302, 16422, 16445, 17017, 17043, 17290, 17710, 17765, 18354,
   19019, 19635, 19734, 20930, 20995, 21318, 21505, 21945, 22287, 22610, 23023, 23205, 24035,
   24310, 24871, 25194, 25415, 25806, 25935, 26565, 27170, 27370, 28405, 28842, 29393, 30107,
   31395, 33649, 33915, 35581, 36465, 37145, 39767, 40755, 41055, 46189, 52003, 55913, 62491,
   81719, 96577]
private def ps29 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private theorem prod29 : ps29.prod = 223092870 := by decide +kernel
private theorem prime29 : ∀ q ∈ ps29, Nat.Prime q := by decide +kernel
private theorem divisors29 : ∀ d ∈ ds29, d ∣ 223092870 := by decide +kernel
private theorem mass29 : weight 223092870 ds29 = 496216 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem check29 : check ds29 ps29 1 1 = true := by decide +kernel

private def ds31 : List ℕ :=
  [81345, 81510, 81719, 82110, 84854, 85085, 85215, 86710, 87087, 88179, 88711, 89726, 90321,
   90915, 91770, 92378, 93670, 95095, 95381, 96135, 96577, 98670, 100282, 100947, 102102, 102718,
   103037, 103530, 104006, 106590, 106743, 107445, 110055, 111435, 111826, 113390, 113883, 114114,
   115115, 115710, 119301, 121394, 121771, 124355, 124410, 124729, 124982, 125970, 126730, 127281,
   129030, 130065, 131138, 134589, 138138, 138567, 139403, 140070, 140505, 140998, 144210, 145145,
   146965, 147407, 149226, 150423, 150535, 152490, 154077, 156009, 157586, 158746, 164749, 167739,
   168245, 170085, 177905, 182091, 187473, 189805, 190095, 196707, 198835, 211497, 212135, 215441,
   224315, 230945, 236379, 238119, 250705, 256795, 260015, 279565, 303485, 312455, 323323, 327845,
   352495, 391391, 393965, 396865, 437437, 493493, 551551]
private def ps31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
private theorem prod31 : ps31.prod = 6469693230 := by decide +kernel
private theorem prime31 : ∀ q ∈ ps31, Nat.Prime q := by decide +kernel
private theorem divisors31 : ∀ d ∈ ds31, d ∣ 6469693230 := by decide +kernel
private theorem mass31 : weight 6469693230 ds31 = 5077958 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
private theorem check31 : check ds31 ps31 1 1 = true := by decide +kernel

private def bucket (ds : List ℕ) (X : ℕ) :=
  (Ioc 0 X).filter fun z ↦ ∃ d ∈ ds, d ∣ z

private theorem multiple_weight {A d X : ℕ} (h : d ∣ A) :
    A * (((Ioc 0 X).filter fun z ↦ d ∣ z).card) ≤ X * (A / d) := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  calc
    _ = (X / d * d) * (A / d) := by
      rw [mul_assoc, Nat.mul_div_cancel' h, mul_comm]
    _ ≤ X * (A / d) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self X d)

private theorem bucket_weight {A : ℕ} (ds : List ℕ) (X : ℕ) (h : ∀ d ∈ ds, d ∣ A) :
    A * (bucket ds X).card ≤ X * weight A ds := by
  induction ds with
  | nil => simp [bucket, weight]
  | cons d ds ih =>
    let S := (Ioc 0 X).filter fun z ↦ d ∣ z
    have he : bucket (d :: ds) X ⊆ S ∪ bucket ds X := by
      intro z hz
      obtain ⟨hr, c, hc, hd⟩ := mem_filter.mp hz
      rcases List.mem_cons.mp hc with rfl | hc
      · exact mem_union_left _ (mem_filter.mpr ⟨hr, hd⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hr, c, hc, hd⟩)
    have hs : A * S.card ≤ X * (A / d) :=
      multiple_weight (h d List.mem_cons_self)
    have hh := ih fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    calc
      _ ≤ A * (S.card + (bucket ds X).card) :=
        Nat.mul_le_mul_left _ ((card_le_card he).trans (card_union_le _ _))
      _ ≤ X * (A / d) + X * weight A ds := by rw [mul_add]; exact Nat.add_le_add hs hh
      _ = X * weight A (d :: ds) := by simp [weight, mul_add]

private theorem assign {ι : Type*} {A n : ℕ} {ds : List ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i)
    (hd : ∀ d ∈ ds, d ∣ A) (hW : 30030 ∣ A)
    (meet : ∀ i ∈ I, ∃ d ∈ ds, d ∣ u i ∨ d ∣ v i) :
    50 * (A * I.card) ≤ (81 * n) * (weight A ds + A / 30030) := by
  classical
  let X := 81 * n / 50
  let S := bucket ds X
  let J := I.filter fun i ↦ u i ∈ S
  let L := I.filter fun i ↦ ¬ u i ∈ S
  let U := J.image u
  let B := L.image v
  have hJ : Set.InjOn u J := ui.mono fun _ h ↦ (mem_filter.mp h).1
  have hL : Set.InjOn v L := vi.mono fun _ h ↦ (mem_filter.mp h).1
  have size : I.card = (U ∪ B).card + (U ∩ B).card := by
    rw [card_union_add_card_inter]
    change I.card = (J.image u).card + (L.image v).card
    rw [card_image_iff.mpr hJ, card_image_iff.mpr hL]
    exact (card_filter_add_card_filter_not (s := I) (fun i ↦ u i ∈ S)).symm
  have ub {x : ℕ} (h : 50 * x ≤ 81 * n) : x ≤ X :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [mul_comm] using h)
  have hU : U ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  have hB : B ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hi, hno⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds i hi
    obtain ⟨d, hd, hu | hv⟩ := meet i hi
    · exact (hno (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,ub h₂⟩,d,hd,hu⟩)).elim
    · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₃,ub h₄⟩,d,hd,hv⟩
  have hut : A * (U ∪ B).card ≤ X * weight A ds :=
    (Nat.mul_le_mul_left _ (card_le_card (union_subset hU hB))).trans (bucket_weight ds X hd)
  have hit : A * (U ∩ B).card ≤ X * (A / 30030) := by
    apply le_trans _ (multiple_weight hW)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro z hz
    obtain ⟨hu,hb⟩ := mem_inter.mp hz
    have hr := (mem_filter.mp (hU hu)).1
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, he⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨hr,rep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 he.symm⟩
  rw [size, mul_add]
  calc
    _ ≤ 50 * (X * weight A ds + X * (A / 30030)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add hut hit)
    _ = 50 * X * (weight A ds + A / 30030) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem heavy29 {ι : Type*} {n : ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, 223092870 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i) :
    50 * (223092870 * I.card) ≤ (81 * n) * 503645 := by
  have hit (i : ι) (hi : i ∈ I) : ∃ d ∈ ds29, d ∣ u i ∨ d ∣ v i := by
    have h : ps29.prod ∣ u i * v i := prod29 ▸ div i hi
    simpa only [one_mul] using check_sound prime29 check29 h
  have h := assign I u v ui vi bounds rep divisors29 (by decide) hit
  rw [mass29] at h
  exact h

theorem heavy31 {ι : Type*} {n : ℕ} (I : Finset ι) (u v : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, 6469693230 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i) :
    50 * (6469693230 * I.card) ≤ (81 * n) * 5293399 := by
  have hit (i : ι) (hi : i ∈ I) : ∃ d ∈ ds31, d ∣ u i ∨ d ∣ v i := by
    have h : ps31.prod ∣ u i * v i := prod31 ▸ div i hi
    simpa only [one_mul] using check_sound prime31 check31 h
  have h := assign I u v ui vi bounds rep divisors31 (by decide) hit
  rw [mass31] at h
  exact h

end A361504Bounds

namespace A361504Closure

open OMA.S_oeis_a361504 A361504Bounds

/-- Previous steps whose required prime is at least r. -/
noncomputable def E (k r : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i ↦ r ≤ selected i

lemma mem_E {k r i : ℕ} : i ∈ E k r ↔ i < k ∧ r ≤ selected i := by simp [E]

lemma E_le_outside (k : ℕ) : (E k 17).card ≤ outside k := by
  rw [outside_card]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hl⟩ := mem_E.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by omega⟩

lemma E_hit (k : ℕ) {r : ℕ} (hp : 17 ≤ selected k)
    (z : ℕ) (hz : 0 < z) (hlt : z < item (k+2)) (hd : selected k ∣ z)
    (havoid : ∀ q ∈ P r, ¬ q ∣ z) :
    ∃ i ∈ E k r, item (i+2) = z := by
  obtain ⟨j, hj, he⟩ := mem_terms.mp (before_next hz hd hlt)
  have h17 := hp.trans (Nat.le_of_dvd hz hd)
  match j with
  | 0 => simp [item] at he; omega
  | 1 => simp [item] at he; omega
  | i+2 =>
    refine ⟨i, mem_E.mpr ⟨by omega, ?_⟩, he⟩
    by_contra! h
    exact havoid (selected i) (mem_P.mpr ⟨h, selected_prime i⟩) (he ▸ selected_dvd i)

lemma E_div {i k r : ℕ} (h : i ∈ E k r) : V r ∣ item i * item (i+1) := by
  apply V_dvd_of_le
  rw [← selected_item]
  exact (mem_E.mp h).2

lemma E_shift_inj (k r : ℕ) : Set.InjOn (fun i : ℕ ↦ item (i+1)) (E k r) := by
  intro i _ j _ h
  exact Nat.succ.inj (item_injective h)

lemma E_repeat {k r : ℕ} (hr : 17 ≤ r) (h : rough k)
    (i : ℕ) (hi : i ∈ E k r) (j : ℕ) (hj : j ∈ E k r)
    (he : item i = item (j+1)) : 30030 ∣ item i := by
  have hdiv : V 17 ∣ item i * item (i+1) := by
    apply V_dvd_of_le
    rw [← selected_item]
    exact hr.trans (mem_E.mp hi).2
  rw [show V 17 = 30030 by decide +kernel] at hdiv
  have hc := h j (mem_E.mp hj).1 (lt_of_lt_of_le (by decide : 13 < 17)
    (hr.trans (mem_E.mp hj).2))
  rw [item_injective he] at hdiv ⊢
  exact hc.symm.dvd_of_dvd_mul_right hdiv

lemma Bands.prime_cap {k : ℕ} (H : Bands k) (p : ℕ) (hp : p.Prime) :
    50*b k p ≤ 81*(k+2) := by
  by_cases h : p ≤ 13
  · rcases H with ⟨_, _, _, _, _, _, _, _⟩
    rcases internal_cases hp h with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have := H.large p hp (by omega)
    omega

lemma Bands.history {k : ℕ} (H : Bands k) (j : ℕ) (hj : j < k+2) :
    50*item j ≤ 81*(k+3) := by
  match j with
  | 0 => rw [item]; omega
  | 1 => rw [item]; omega
  | i+2 =>
    have hb : item (i+2) ≤ b k (selected i) :=
      recorded_le (.inr ⟨i, by omega, rfl, rfl⟩)
    have he := H.prime_cap _ (selected_prime i)
    omega

lemma E_bounds {k r : ℕ} (H : Bands k) (i : ℕ) (hi : i ∈ E k r) :
    0 < item i ∧ 50*item i ≤ 81*(k+3) ∧ 0 < item (i+1) ∧ 50*item (i+1) ≤ 81*(k+3) := by
  have := (mem_E.mp hi).1
  exact ⟨item_positive _, H.history i (by omega), item_positive _, H.history _ (by omega)⟩

lemma external_big {k : ℕ} (H : Bands k) (h : 43 ≤ selected k) :
    25*item (k+2) ≤ 18*(k+3) := by
  have h₁ := H.history k (by omega)
  have h₂ := H.history (k+1) (by omega)
  apply large_external (selected_prime k) h (by omega) (item_positive k)
    (item_positive (k+1)) (by omega) (by omega) _ (E k (selected k)) item
    (fun i ↦ item (i+1)) (fun i ↦ item (i+2)) item_injective.injOn
    (E_shift_inj _ _) _ (fun _ hi ↦ E_div hi) (E_hit k (by omega))
  · apply V_dvd_of_le
    rw [← selected_item]
  · intro i hi
    have he := E_bounds H i hi
    exact ⟨he.1, by omega, he.2.2.1, by omega⟩

end A361504Closure

namespace A361504Closure

open A361504Bounds

lemma selected_ge17 {k : ℕ} (hs : 13 < selected k) : 17 ≤ selected k := by
  by_contra! h
  have hp := selected_prime k
  generalize selected k = p at *
  interval_cases p <;> norm_num at hp

lemma external_low {k : ℕ} (H : Bands k)
    (ho : 10000*outside k < 59*(k+2))
    (he : k+2 ≤ 50000 → 10000*outside k < 58*(k+2))
    (h₁ : 17 ≤ selected k) (h₂ : selected k ≤ 23) :
    25*item (k+2) ≤ 18*(k+3) := by
  have hcount := E_le_outside k
  have hk := H.base
  apply external17 (selected_prime k) h₁ h₂ (by omega) (E k 17) (fun i ↦ item (i+2))
  · omega
  · intro hn
    have := he (by omega)
    omega
  · exact E_hit k h₁

lemma bands29 {k : ℕ} (h : 23 < selected k) (h' : selected k < 31) :
    selected k = 29 := by
  have hp := selected_prime k
  generalize selected k = p at *
  interval_cases p <;> norm_num at *

lemma bands31 {k : ℕ} (h : selected k < 43) : selected k ≤ 41 := by
  by_contra! h'
  have hp := selected_prime k
  rw [show selected k = 42 by omega] at hp
  exact absurd hp (by decide)

end A361504Closure

namespace A361504Bounds

theorem external29 {ι : Type*} {p n x : ℕ} (hp : p.Prime) (he : p = 29)
    (hn : 4001 ≤ n) (I : Finset ι) (u v labels : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, V 29 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P 29, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25*x ≤ 18*n := by
  by_contra! hbig
  have hc := wheel_count hp (show 29 ≤ p by omega) I labels hit hbig
  rw [value29] at hc div
  have hu := heavy29 I u v ui vi bounds div rep
  have hpb : p ≤ 29 := he.le
  have hlen := length_lb (n := n) (t := 99) hp hpb (by omega)
  have hl := pass_to_length hp hpb (by decide : 0 < 150)
    ((wheel29 _ hlen).trans (Nat.mul_le_mul_left 1000 hc))
  omega

theorem external31 {ι : Type*} {p n x : ℕ} (hp : p.Prime) (h31 : 31 ≤ p) (h41 : p ≤ 41)
    (hn : 4001 ≤ n) (I : Finset ι) (u v labels : ι → ℕ)
    (ui : Set.InjOn u I) (vi : Set.InjOn v I)
    (bounds : ∀ i ∈ I, 0 < u i ∧ 50 * u i ≤ 81 * n ∧ 0 < v i ∧ 50 * v i ≤ 81 * n)
    (div : ∀ i ∈ I, V 31 ∣ u i * v i)
    (rep : ∀ i ∈ I, ∀ j ∈ I, u i = v j → 30030 ∣ u i)
    (hit : ∀ z, 0 < z → z < x → p ∣ z → (∀ q ∈ P 31, ¬ q ∣ z) →
      ∃ i ∈ I, labels i = z) : 25*x ≤ 18*n := by
  by_contra! hbig
  have hc := wheel_count hp h31 I labels hit hbig
  rw [value31] at hc div
  have hu := heavy31 I u v ui vi bounds div rep
  have hlen := length_lb (n := n) (t := 59) hp h41 (by omega)
  have hl := pass_to_length hp h41 (by decide : 0 < 120)
    ((wheel31 _ hlen).trans (Nat.mul_le_mul_left 1000 hc))
  omega

end A361504Bounds

namespace A361504Closure

open A361504Bounds

theorem external (k : ℕ) (H : Bands k) (hr : rough k)
    (ho : 10000*outside k < 59*(k+2))
    (he : k+2 ≤ 50000 → 10000*outside k < 58*(k+2))
    (hs : 13 < selected k) : 1000*item (k+2) ≤ 720*(k+3) := by
  have h17 := selected_ge17 hs
  have hn : 4001 ≤ k+3 := by have := H.base; omega
  suffices 25*item (k+2) ≤ 18*(k+3) by omega
  by_cases h : selected k ≤ 23
  · exact external_low H ho he h17 h
  by_cases hl : 43 ≤ selected k
  · exact external_big H hl
  by_cases h31 : 31 ≤ selected k
  · exact external31 (selected_prime k) h31 (bands31 (by omega)) hn (E k 31) item
      (fun i ↦ item (i+1)) (fun i ↦ item (i+2)) item_injective.injOn (E_shift_inj _ _)
      (E_bounds H) (fun _ hi ↦ E_div hi) (E_repeat (by decide) hr) (E_hit k h17)
  · exact external29 (selected_prime k) (bands29 (by omega) (by omega)) hn (E k 29) item
      (fun i ↦ item (i+1)) (fun i ↦ item (i+2)) item_injective.injOn (E_shift_inj _ _)
      (E_bounds H) (fun _ hi ↦ E_div hi) (E_repeat (by decide) hr) (E_hit k h17)

end A361504Closure

namespace Replay
-- Each leaf uses kernel reduction to check 2^k projected transitions.
-- Combining the leaves in a single proof limits simultaneous evaluations.
-- The three ranges end at the start of a cycle, the prefix immediately
-- before the affine pair, and the end of the cycle.
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allSpans :
  Span 4000 3459964 (.st 3523 6385 4332 6385 6384 6347 3523 567 17) (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) ∧
  Span 3459964 8489117 (.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827) (.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722) ∧
  Span 8489117 11096137 (.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722) (.st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779) := by
  exact ⟨
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 4000 4032 (k:=5) (s:=(.st 3523 6385 4332 6385 6384 6347 3523 567 17)) (z:=(.st 6433 4377 4377 6430 6433 6369 3536 572 17)) (by decide +kernel) rfl rfl)
    (leaf 4032 4064 (k:=5) (s:=(.st 6433 4377 4377 6430 6433 6369 3536 572 17)) (z:=(.st 6485 4407 4407 6485 6489 6413 3562 576 18)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4064 4096 (k:=5) (s:=(.st 6485 4407 4407 6485 6489 6413 3562 576 18)) (z:=(.st 6535 4446 4446 6535 6531 6457 3601 581 18)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4096 4128 (k:=5) (s:=(.st 6535 4446 4446 6535 6531 6457 3601 581 18)) (z:=(.st 6587 4479 4479 6585 6587 6523 3601 586 18)) (by decide +kernel) rfl rfl)
    (leaf 4128 4160 (k:=5) (s:=(.st 6587 4479 4479 6585 6587 6523 3601 586 18)) (z:=(.st 6635 4512 4512 6635 6629 6567 3653 591 18)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4160 4224 (k:=6) (s:=(.st 6635 4512 4512 6635 6629 6567 3653 591 18)) (z:=(.st 4593 6730 4593 6730 6727 6677 3679 602 18)) (by decide +kernel) rfl rfl)
    (leaf 4224 4288 (k:=6) (s:=(.st 4593 6730 4593 6730 6727 6677 3679 602 18)) (z:=(.st 6839 2 4659 6830 6839 6809 3679 610 18)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4288 4352 (k:=6) (s:=(.st 6839 2 4659 6830 6839 6809 3679 610 18)) (z:=(.st 6935 6944 4728 6935 6944 6908 3757 619 19)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4352 4416 (k:=6) (s:=(.st 6935 6944 4728 6935 6944 6908 3757 619 19)) (z:=(.st 7035 7040 4794 7035 7028 7040 3796 629 19)) (by decide +kernel) rfl rfl)
    (leaf 4416 4480 (k:=6) (s:=(.st 7035 7040 4794 7035 7028 7040 3796 629 19)) (z:=(.st 2 7135 4863 7135 7133 7117 3848 639 20)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 4480 4544 (k:=6) (s:=(.st 2 7135 4863 7135 7133 7117 3848 639 20)) (z:=(.st 4941 7230 4941 7230 7224 7227 3887 649 20)) (by decide +kernel) rfl rfl)
    (leaf 4544 4608 (k:=6) (s:=(.st 4941 7230 4941 7230 7224 7227 3887 649 20)) (z:=(.st 7325 5013 5013 7325 7336 7337 3952 657 20)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4608 4672 (k:=6) (s:=(.st 7325 5013 5013 7325 7336 7337 3952 657 20)) (z:=(.st 7434 7430 5079 7430 7434 7414 4043 668 20)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4672 4736 (k:=6) (s:=(.st 7434 7430 5079 7430 7434 7414 4043 668 20)) (z:=(.st 7535 5142 5142 7530 7532 7535 4082 677 20)) (by decide +kernel) rfl rfl)
    (leaf 4736 4800 (k:=6) (s:=(.st 7535 5142 5142 7530 7532 7535 4082 677 20)) (z:=(.st 7630 7612 5223 7630 7623 7612 4199 688 20)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4800 4864 (k:=6) (s:=(.st 7630 7612 5223 7630 7623 7612 4199 688 20)) (z:=(.st 2 5298 5298 7730 7735 7711 4238 696 20)) (by decide +kernel) rfl rfl)
    (leaf 4864 4928 (k:=6) (s:=(.st 2 5298 5298 7730 7735 7711 4238 696 20)) (z:=(.st 4342 7845 5358 7845 7840 7788 4342 704 20)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 4928 4992 (k:=6) (s:=(.st 4342 7845 5358 7845 7840 7788 4342 704 20)) (z:=(.st 7887 7940 5433 7940 7938 7887 4381 714 21)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4992 5000 (k:=3) (s:=(.st 7887 7940 5433 7940 7938 7887 4381 714 21)) (z:=(.st 5442 7955 5442 7955 7952 7909 4381 714 21)) (by decide +kernel) rfl rfl)
    (leaf 5000 5064 (k:=6) (s:=(.st 5442 7955 5442 7955 7952 7909 4381 714 21)) (z:=(.st 4472 8055 5508 8055 8043 8019 4472 724 22)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 5064 5128 (k:=6) (s:=(.st 4472 8055 5508 8055 8043 8019 4472 724 22)) (z:=(.st 8155 4511 5571 8155 8148 8118 4511 732 23)) (by decide +kernel) rfl rfl)
    (leaf 5128 5192 (k:=6) (s:=(.st 8155 4511 5571 8155 8148 8118 4511 732 23)) (z:=(.st 5652 8253 5652 8245 8253 8206 4589 742 24)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5192 5256 (k:=6) (s:=(.st 5652 8253 5652 8245 8253 8206 4589 742 24)) (z:=(.st 8345 2 5721 8345 8344 8294 4693 752 24)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5256 5320 (k:=6) (s:=(.st 8345 2 5721 8345 8344 8294 4693 752 24)) (z:=(.st 8442 8448 5787 8440 8442 8448 4706 761 24)) (by decide +kernel) rfl rfl)
    (leaf 5320 5384 (k:=6) (s:=(.st 8442 8448 5787 8440 8442 8448 4706 761 24)) (z:=(.st 5868 8536 5868 8535 8540 8536 4784 771 24)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 5384 5448 (k:=6) (s:=(.st 5868 8536 5868 8535 8540 8536 4784 771 24)) (z:=(.st 5937 2 5937 8635 8631 8613 4901 781 25)) (by decide +kernel) rfl rfl)
    (leaf 5448 5512 (k:=6) (s:=(.st 5937 2 5937 8635 8631 8613 4901 781 25)) (z:=(.st 5997 8740 5997 8740 8736 8734 4979 788 26)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5512 5576 (k:=6) (s:=(.st 5997 8740 5997 8740 8736 8734 4979 788 26)) (z:=(.st 8840 8833 6078 8840 8841 8833 5044 796 27)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5576 5640 (k:=6) (s:=(.st 8840 8833 6078 8840 8841 8833 5044 796 27)) (z:=(.st 8939 8921 6141 8940 8939 8921 5122 806 27)) (by decide +kernel) rfl rfl)
    (leaf 5640 5704 (k:=6) (s:=(.st 8939 8921 6141 8940 8939 8921 5122 806 27)) (z:=(.st 9040 9051 6201 9040 9051 9031 5161 816 28)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 5704 5768 (k:=6) (s:=(.st 9040 9051 6201 9040 9051 9031 5161 816 28)) (z:=(.st 9142 9145 6273 9145 9142 9141 5174 826 28)) (by decide +kernel) rfl rfl)
    (leaf 5768 5832 (k:=6) (s:=(.st 9142 9145 6273 9145 9142 9141 5174 826 28)) (z:=(.st 6348 9254 6348 9250 9254 9218 5213 834 29)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5832 5896 (k:=6) (s:=(.st 6348 9254 6348 9250 9254 9218 5213 834 29)) (z:=(.st 6414 9359 6414 9355 9359 9339 5213 843 29)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5896 5960 (k:=6) (s:=(.st 6414 9359 6414 9355 9359 9339 5213 843 29)) (z:=(.st 9460 9464 6474 9460 9464 9427 5317 853 29)) (by decide +kernel) rfl rfl)
    (leaf 5960 6024 (k:=6) (s:=(.st 9460 9464 6474 9460 9464 9427 5317 853 29)) (z:=(.st 2 6543 6543 9565 9562 9526 5356 862 31)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6024 6088 (k:=6) (s:=(.st 2 6543 6543 9565 9562 9526 5356 862 31)) (z:=(.st 9665 2 6609 9665 9667 9614 5447 872 31)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6088 6152 (k:=6) (s:=(.st 9665 2 6609 9665 9667 9614 5447 872 31)) (z:=(.st 9779 2 6684 9755 9779 9713 5512 880 31)) (by decide +kernel) rfl rfl)
    (leaf 6152 6216 (k:=6) (s:=(.st 9779 2 6684 9755 9779 9713 5512 880 31)) (z:=(.st 2 9891 6747 9855 9891 9823 5603 888 31)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6216 6280 (k:=6) (s:=(.st 2 9891 6747 9855 9891 9823 5603 888 31)) (z:=(.st 2 6822 6822 9955 9975 9944 5668 898 31)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6280 6344 (k:=6) (s:=(.st 2 6822 6822 9955 9975 9944 5668 898 31)) (z:=(.st 10073 10065 6894 10065 10073 10032 5668 908 32)) (by decide +kernel) rfl rfl)
    (leaf 6344 6408 (k:=6) (s:=(.st 10073 10065 6894 10065 10073 10032 5668 908 32)) (z:=(.st 2 10153 6954 10165 10185 10153 5707 916 32)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 6408 6472 (k:=6) (s:=(.st 2 10153 6954 10165 10185 10153 5707 916 32)) (z:=(.st 7032 10275 7032 10275 10283 10263 5759 924 32)) (by decide +kernel) rfl rfl)
    (leaf 6472 6536 (k:=6) (s:=(.st 7032 10275 7032 10275 10283 10263 5759 924 32)) (z:=(.st 7101 2 7101 10370 10381 10362 5902 933 33)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6536 6600 (k:=6) (s:=(.st 7101 2 7101 10370 10381 10362 5902 933 33)) (z:=(.st 2 7173 7173 10470 10479 10439 5941 942 34)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6600 6664 (k:=6) (s:=(.st 2 7173 7173 10470 10479 10439 5941 942 34)) (z:=(.st 10575 2 7248 10575 10570 10527 6019 952 34)) (by decide +kernel) rfl rfl)
    (leaf 6664 6728 (k:=6) (s:=(.st 10575 2 7248 10575 10570 10527 6019 952 34)) (z:=(.st 10661 2 7332 10665 10661 10637 6032 962 35)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6728 6792 (k:=6) (s:=(.st 10661 2 7332 10665 10661 10637 6032 962 35)) (z:=(.st 10765 7401 7401 10765 10766 10714 6136 971 35)) (by decide +kernel) rfl rfl)
    (leaf 6792 6856 (k:=6) (s:=(.st 10765 7401 7401 10765 10766 10714 6136 971 35)) (z:=(.st 10865 10864 7464 10865 10864 10813 6227 981 35)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 6856 6920 (k:=6) (s:=(.st 10865 10864 7464 10865 10864 10813 6227 981 35)) (z:=(.st 10970 10976 7536 10970 10976 10901 6253 990 36)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6920 6984 (k:=6) (s:=(.st 10970 10976 7536 10970 10976 10901 6253 990 36)) (z:=(.st 7599 11081 7599 11080 11081 10989 6344 997 36)) (by decide +kernel) rfl rfl)
    (leaf 6984 7048 (k:=6) (s:=(.st 7599 11081 7599 11080 11081 10989 6344 997 36)) (z:=(.st 7671 2 7671 11175 11179 11099 6422 1007 36)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 7048 7112 (k:=6) (s:=(.st 7671 2 7671 11175 11179 11099 6422 1007 36)) (z:=(.st 7746 11277 7746 11275 11277 11198 6448 1016 37)) (by decide +kernel) rfl rfl)
    (leaf 7112 7176 (k:=6) (s:=(.st 7746 11277 7746 11275 11277 11198 6448 1016 37)) (z:=(.st 11382 11308 7806 11380 11382 11308 6487 1026 37)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7176 7240 (k:=6) (s:=(.st 11382 11308 7806 11380 11382 11308 6487 1026 37)) (z:=(.st 11485 2 7869 11485 11480 11418 6539 1037 37)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7240 7304 (k:=6) (s:=(.st 11485 2 7869 11485 11480 11418 6539 1037 37)) (z:=(.st 7944 11585 7944 11585 11578 11528 6604 1044 38)) (by decide +kernel) rfl rfl)
    (leaf 7304 7368 (k:=6) (s:=(.st 7944 11585 7944 11585 11578 11528 6604 1044 38)) (z:=(.st 8013 11638 8013 11680 11690 11638 6617 1054 38)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 7368 7432 (k:=6) (s:=(.st 8013 11638 8013 11680 11690 11638 6617 1054 38)) (z:=(.st 11795 8082 8082 11780 11795 11726 6773 1063 39)) (by decide +kernel) rfl rfl)
    (leaf 7432 7496 (k:=6) (s:=(.st 11795 8082 8082 11780 11795 11726 6773 1063 39)) (z:=(.st 8154 11885 8154 11885 11893 11836 6812 1072 39)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7496 7560 (k:=6) (s:=(.st 8154 11885 8154 11885 11893 11836 6812 1072 39)) (z:=(.st 8223 11985 8223 11985 11991 11957 6838 1082 39)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7560 7624 (k:=6) (s:=(.st 8223 11985 8223 11985 11991 11957 6838 1082 39)) (z:=(.st 8298 12090 8298 12090 12096 12023 6838 1092 40)) (by decide +kernel) rfl rfl)
    (leaf 7624 7688 (k:=6) (s:=(.st 8298 12090 8298 12090 12096 12023 6838 1092 40)) (z:=(.st 8373 2 8373 12185 12180 12122 6929 1103 40)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 7688 7752 (k:=6) (s:=(.st 8373 2 8373 12185 12180 12122 6929 1103 40)) (z:=(.st 8439 12280 8439 12280 12278 12199 7033 1113 40)) (by decide +kernel) rfl rfl)
    (leaf 7752 7816 (k:=6) (s:=(.st 8439 12280 8439 12280 12278 12199 7033 1113 40)) (z:=(.st 12298 8523 8523 12375 12390 12298 7111 1120 40)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 7816 7880 (k:=6) (s:=(.st 12298 8523 8523 12375 12390 12298 7111 1120 40)) (z:=(.st 12419 8586 8586 12480 12502 12419 7163 1126 40)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7880 7944 (k:=6) (s:=(.st 12419 8586 8586 12480 12502 12419 7163 1126 40)) (z:=(.st 12614 12562 8658 12585 12614 12562 7228 1132 40)) (by decide +kernel) rfl rfl)
    (leaf 7944 8008 (k:=6) (s:=(.st 12614 12562 8658 12585 12614 12562 7228 1132 40)) (z:=(.st 12685 2 8727 12685 12712 12661 7267 1142 40)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8008 8072 (k:=6) (s:=(.st 12685 2 8727 12685 12712 12661 7267 1142 40)) (z:=(.st 2 8796 8796 12785 12810 12771 7319 1150 40)) (by decide +kernel) rfl rfl)
    (leaf 8072 8136 (k:=6) (s:=(.st 2 8796 8796 12785 12810 12771 7319 1150 40)) (z:=(.st 8868 12890 8868 12890 12922 12881 7358 1158 41)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8136 8200 (k:=6) (s:=(.st 8868 12890 8868 12890 12922 12881 7358 1158 41)) (z:=(.st 2 8934 8934 12995 13020 12991 7397 1166 41)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8200 8264 (k:=6) (s:=(.st 2 8934 8934 12995 13020 12991 7397 1166 41)) (z:=(.st 2 9006 9006 13105 13118 13079 7423 1176 41)) (by decide +kernel) rfl rfl)
    (leaf 8264 8328 (k:=6) (s:=(.st 2 9006 9006 13105 13118 13079 7423 1176 41)) (z:=(.st 9078 13215 9078 13215 13223 13178 7501 1184 41)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 8328 8456 (k:=7) (s:=(.st 9078 13215 9078 13215 13223 13178 7501 1184 41)) (z:=(.st 13420 9231 9231 13420 13419 13387 7631 1201 41)) (by decide +kernel) rfl rfl)
    (leaf 8456 8584 (k:=7) (s:=(.st 13420 9231 9231 13420 13419 13387 7631 1201 41)) (z:=(.st 9381 13610 9381 13610 13615 13596 7748 1220 41)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8584 8712 (k:=7) (s:=(.st 9381 13610 9381 13610 13615 13596 7748 1220 41)) (z:=(.st 2 13830 9516 13830 13825 13827 7774 1237 42)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8712 8840 (k:=7) (s:=(.st 2 13830 9516 13830 13825 13827 7774 1237 42)) (z:=(.st 14030 9651 9651 14030 14035 14047 7787 1255 44)) (by decide +kernel) rfl rfl)
    (leaf 8840 8968 (k:=7) (s:=(.st 14030 9651 9651 14030 14035 14047 7787 1255 44)) (z:=(.st 14240 9783 9783 14240 14238 14212 7904 1274 45)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8968 9096 (k:=7) (s:=(.st 14240 9783 9783 14240 14238 14212 7904 1274 45)) (z:=(.st 14448 14432 9924 14440 14448 14432 8021 1291 45)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9096 9224 (k:=7) (s:=(.st 14448 14432 9924 14440 14448 14432 8021 1291 45)) (z:=(.st 10068 14650 10068 14650 14651 14641 8138 1308 46)) (by decide +kernel) rfl rfl)
    (leaf 9224 9352 (k:=7) (s:=(.st 10068 14650 10068 14650 14651 14641 8138 1308 46)) (z:=(.st 14855 10212 10212 14855 14847 14828 8242 1325 46)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 9352 9480 (k:=7) (s:=(.st 14855 10212 10212 14855 14847 14828 8242 1325 46)) (z:=(.st 10344 15065 10344 15065 15064 15059 8359 1341 47)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9480 9608 (k:=7) (s:=(.st 10344 15065 10344 15065 15064 15059 8359 1341 47)) (z:=(.st 15270 15267 10491 15270 15267 15257 8489 1360 47)) (by decide +kernel) rfl rfl)
    (leaf 9608 9736 (k:=7) (s:=(.st 15270 15267 10491 15270 15267 15257 8489 1360 47)) (z:=(.st 15465 15477 10632 15465 15477 15433 8593 1379 47)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 9736 9864 (k:=7) (s:=(.st 15465 15477 10632 15465 15477 15433 8593 1379 47)) (z:=(.st 10776 15685 10776 15685 15680 15609 8762 1395 47)) (by decide +kernel) rfl rfl)
    (leaf 9864 9992 (k:=7) (s:=(.st 10776 15685 10776 15685 15680 15609 8762 1395 47)) (z:=(.st 15875 15904 10908 15875 15904 15829 8879 1413 47)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9992 10000 (k:=3) (s:=(.st 15875 15904 10908 15875 15904 15829 8879 1413 47)) (z:=(.st 15851 15895 10914 15895 15918 15851 8879 1413 47)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10000 10128 (k:=7) (s:=(.st 15851 15895 10914 15895 15918 15851 8879 1413 47)) (z:=(.st 16104 16105 11058 16105 16114 16104 9022 1428 47)) (by decide +kernel) rfl rfl)
    (leaf 10128 10256 (k:=7) (s:=(.st 16104 16105 11058 16105 16114 16104 9022 1428 47)) (z:=(.st 11199 2 11199 16300 16310 16313 9113 1447 48)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 10256 10384 (k:=7) (s:=(.st 11199 2 11199 16300 16310 16313 9113 1447 48)) (z:=(.st 16510 11331 11331 16510 16520 16489 9269 1465 49)) (by decide +kernel) rfl rfl)
    (leaf 10384 10512 (k:=7) (s:=(.st 16510 11331 11331 16510 16520 16489 9269 1465 49)) (z:=(.st 16716 16698 11463 16710 16716 16698 9347 1486 49)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10512 10640 (k:=7) (s:=(.st 16716 16698 11463 16710 16716 16698 9347 1486 49)) (z:=(.st 16929 2 11598 16920 16933 16929 9451 1502 50)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10640 10768 (k:=7) (s:=(.st 16929 2 11598 16920 16933 16929 9451 1502 50)) (z:=(.st 2 11751 11751 17115 17108 17083 9659 1524 50)) (by decide +kernel) rfl rfl)
    (leaf 10768 10896 (k:=7) (s:=(.st 2 11751 11751 17115 17108 17083 9659 1524 50)) (z:=(.st 11892 17325 11892 17315 17325 17281 9763 1542 51)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 10896 11024 (k:=7) (s:=(.st 11892 17325 11892 17315 17325 17281 9763 1542 51)) (z:=(.st 12039 17520 12039 17520 17521 17424 9854 1562 52)) (by decide +kernel) rfl rfl)
    (leaf 11024 11152 (k:=7) (s:=(.st 12039 17520 12039 17520 17521 17424 9854 1562 52)) (z:=(.st 17717 2 12186 17715 17717 17666 9958 1580 54)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 11152 11280 (k:=7) (s:=(.st 17717 2 12186 17715 17717 17666 9958 1580 54)) (z:=(.st 12321 17925 12321 17925 17920 17886 10049 1596 54)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11280 11408 (k:=7) (s:=(.st 12321 17925 12321 17925 17920 17886 10049 1596 54)) (z:=(.st 10166 18125 12468 18125 18130 18051 10166 1613 56)) (by decide +kernel) rfl rfl)
    (leaf 11408 11536 (k:=7) (s:=(.st 10166 18125 12468 18125 18130 18051 10166 1613 56)) (z:=(.st 18330 18333 12603 18330 18333 18227 10309 1632 57)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 11536 11664 (k:=7) (s:=(.st 18330 18333 12603 18330 18333 18227 10309 1632 57)) (z:=(.st 18536 12741 12741 18530 18536 18469 10322 1651 59)) (by decide +kernel) rfl rfl)
    (leaf 11664 11792 (k:=7) (s:=(.st 18536 12741 12741 18530 18536 18469 10322 1651 59)) (z:=(.st 12882 18730 12882 18730 18718 18678 10504 1670 59)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 11792 11920 (k:=7) (s:=(.st 12882 18730 12882 18730 18718 18678 10504 1670 59)) (z:=(.st 18921 18915 13026 18915 18921 18876 10634 1691 60)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11920 12048 (k:=7) (s:=(.st 18921 18915 13026 18915 18921 18876 10634 1691 60)) (z:=(.st 1 19115 13173 19115 19103 19074 10751 1710 61)) (by decide +kernel) rfl rfl)
    (leaf 12048 12176 (k:=7) (s:=(.st 1 19115 13173 19115 19103 19074 10751 1710 61)) (z:=(.st 19320 19294 13308 19320 19313 19294 10907 1727 61)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 12176 12304 (k:=7) (s:=(.st 19320 19294 13308 19320 19313 19294 10907 1727 61)) (z:=(.st 19510 13446 13446 19510 19509 19503 11024 1748 62)) (by decide +kernel) rfl rfl)
    (leaf 12304 12432 (k:=7) (s:=(.st 19510 13446 13446 19510 19509 19503 11024 1748 62)) (z:=(.st 19715 13584 13584 19715 19719 19701 11128 1766 62)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 12432 12560 (k:=7) (s:=(.st 19715 13584 13584 19715 19719 19701 11128 1766 62)) (z:=(.st 19910 19922 13737 19910 19922 19877 11219 1786 62)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 12560 12688 (k:=7) (s:=(.st 19910 19922 13737 19910 19922 19877 11219 1786 62)) (z:=(.st 13884 20120 13884 20120 20111 20053 11323 1805 63)) (by decide +kernel) rfl rfl)
    (leaf 12688 12816 (k:=7) (s:=(.st 13884 20120 13884 20120 20111 20053 11323 1805 63)) (z:=(.st 14022 20321 14022 20315 20321 20273 11479 1823 63)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 12816 12944 (k:=7) (s:=(.st 14022 20321 14022 20315 20321 20273 11479 1823 63)) (z:=(.st 20530 14166 14166 20530 20524 20449 11596 1839 64)) (by decide +kernel) rfl rfl)
    (leaf 12944 13072 (k:=7) (s:=(.st 20530 14166 14166 20530 20524 20449 11596 1839 64)) (z:=(.st 20734 20724 14292 20730 20734 20724 11609 1858 65)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 13072 13200 (k:=7) (s:=(.st 20734 20724 14292 20730 20734 20724 11609 1858 65)) (z:=(.st 20933 2 14424 20920 20937 20933 11713 1878 66)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 13200 13328 (k:=7) (s:=(.st 20933 2 14424 20920 20937 20933 11713 1878 66)) (z:=(.st 14577 21130 14577 21130 21133 21087 11882 1896 66)) (by decide +kernel) rfl rfl)
    (leaf 13328 13456 (k:=7) (s:=(.st 14577 21130 14577 21130 21133 21087 11882 1896 66)) (z:=(.st 2 14727 14727 21325 21329 21307 11947 1915 67)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 13456 13584 (k:=7) (s:=(.st 2 14727 14727 21325 21329 21307 11947 1915 67)) (z:=(.st 21532 14862 14862 21530 21532 21527 11999 1934 68)) (by decide +kernel) rfl rfl)
    (leaf 13584 13712 (k:=7) (s:=(.st 21532 14862 14862 21530 21532 21527 11999 1934 68)) (z:=(.st 15009 2 15009 21730 21735 21736 12116 1951 69)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 13712 13840 (k:=7) (s:=(.st 15009 2 15009 21730 21735 21736 12116 1951 69)) (z:=(.st 15153 21940 15153 21940 21938 21945 12233 1967 70)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 13840 13968 (k:=7) (s:=(.st 15153 21940 15153 21940 21938 21945 12233 1967 70)) (z:=(.st 22132 15294 15294 22140 22148 22132 12311 1986 71)) (by decide +kernel) rfl rfl)
    (leaf 13968 14096 (k:=7) (s:=(.st 22132 15294 15294 22140 22148 22132 12311 1986 71)) (z:=(.st 22345 2 15429 22345 22358 22319 12493 2004 71)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 14096 14224 (k:=7) (s:=(.st 22345 2 15429 22345 22358 22319 12493 2004 71)) (z:=(.st 2 22555 15573 22555 22554 22528 12571 2021 71)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 14224 14352 (k:=7) (s:=(.st 2 22555 15573 22555 22554 22528 12571 2021 71)) (z:=(.st 15711 22760 15711 22760 22757 22737 12701 2039 72)) (by decide +kernel) rfl rfl)
    (leaf 14352 14480 (k:=7) (s:=(.st 15711 22760 15711 22760 22757 22737 12701 2039 72)) (z:=(.st 15849 22968 15849 22955 22960 22968 12844 2057 72)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 14480 14608 (k:=7) (s:=(.st 15849 22968 15849 22955 22960 22968 12844 2057 72)) (z:=(.st 2 15984 15984 23160 23177 23133 12961 2075 73)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 14608 14736 (k:=7) (s:=(.st 2 15984 15984 23160 23177 23133 12961 2075 73)) (z:=(.st 16131 23380 16131 23360 23380 23309 13091 2093 74)) (by decide +kernel) rfl rfl)
    (leaf 14736 14864 (k:=7) (s:=(.st 16131 23380 16131 23360 23380 23309 13091 2093 74)) (z:=(.st 2 16272 16272 23550 23569 23551 13208 2114 74)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 14864 14992 (k:=7) (s:=(.st 2 16272 16272 23550 23569 23551 13208 2114 74)) (z:=(.st 13312 16413 16413 23755 23779 23760 13312 2130 74)) (by decide +kernel) rfl rfl)
    (leaf 14992 15120 (k:=7) (s:=(.st 13312 16413 16413 23755 23779 23760 13312 2130 74)) (z:=(.st 23980 16554 16554 23970 23989 23980 13403 2145 74)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 15120 15248 (k:=7) (s:=(.st 23980 16554 16554 23970 23989 23980 13403 2145 74)) (z:=(.st 24180 24199 16686 24180 24199 24167 13507 2164 75)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 15248 15376 (k:=7) (s:=(.st 24180 24199 16686 24180 24199 24167 13507 2164 75)) (z:=(.st 13637 2 16824 24390 24402 24409 13637 2178 76)) (by decide +kernel) rfl rfl)
    (leaf 15376 15504 (k:=7) (s:=(.st 13637 2 16824 24390 24402 24409 13637 2178 76)) (z:=(.st 16971 24610 16971 24610 24605 24596 13754 2194 78)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 15504 15632 (k:=7) (s:=(.st 16971 24610 16971 24610 24605 24596 13754 2194 78)) (z:=(.st 24783 24815 17097 24815 24808 24783 13988 2209 79)) (by decide +kernel) rfl rfl)
    (leaf 15632 15760 (k:=7) (s:=(.st 24783 24815 17097 24815 24808 24783 13988 2209 79)) (z:=(.st 17244 25010 17244 25010 25004 24992 14131 2228 79)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 15760 15888 (k:=7) (s:=(.st 17244 25010 17244 25010 25004 24992 14131 2228 79)) (z:=(.st 25207 2 17382 25205 25207 25201 14183 2249 80)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 15888 16016 (k:=7) (s:=(.st 25207 2 17382 25205 25207 25201 14183 2249 80)) (z:=(.st 25415 17526 17526 25415 25417 25377 14222 2269 81)) (by decide +kernel) rfl rfl)
    (leaf 16016 16144 (k:=7) (s:=(.st 25415 17526 17526 25415 25417 25377 14222 2269 81)) (z:=(.st 25625 25627 17658 25625 25627 25586 14326 2285 82)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 16144 16272 (k:=7) (s:=(.st 25625 25627 17658 25625 25627 25586 14326 2285 82)) (z:=(.st 25825 25830 17796 25825 25830 25784 14456 2303 83)) (by decide +kernel) rfl rfl)
    (leaf 16272 16400 (k:=7) (s:=(.st 25825 25830 17796 25825 25830 25784 14456 2303 83)) (z:=(.st 26025 26047 17928 26025 26047 26004 14534 2320 85)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 16400 16528 (k:=7) (s:=(.st 26025 26047 17928 26025 26047 26004 14534 2320 85)) (z:=(.st 26243 26235 18066 26235 26243 26213 14638 2337 85)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 16528 16656 (k:=7) (s:=(.st 26243 26235 18066 26235 26243 26213 14638 2337 85)) (z:=(.st 26460 26466 18198 26440 26460 26466 14794 2351 86)) (by decide +kernel) rfl rfl)
    (leaf 16656 16912 (k:=8) (s:=(.st 26460 26466 18198 26440 26460 26466 14794 2351 86)) (z:=(.st 26865 26873 18471 26865 26866 26873 15041 2387 86)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 16912 17168 (k:=8) (s:=(.st 26865 26873 18471 26865 26866 26873 15041 2387 86)) (z:=(.st 2 18747 18747 27275 27286 27214 15353 2423 89)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 17168 17424 (k:=8) (s:=(.st 2 18747 18747 27275 27286 27214 15353 2423 89)) (z:=(.st 2 27685 19023 27675 27685 27621 15548 2461 91)) (by decide +kernel) rfl rfl)
    (leaf 17424 17680 (k:=8) (s:=(.st 2 27685 19023 27675 27685 27621 15548 2461 91)) (z:=(.st 28090 28091 19302 28090 28091 28039 15782 2495 94)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 17680 17936 (k:=8) (s:=(.st 28090 28091 19302 28090 28091 28039 15782 2495 94)) (z:=(.st 28504 28479 19578 28500 28504 28479 16003 2528 94)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 17936 18192 (k:=8) (s:=(.st 28504 28479 19578 28500 28504 28479 16003 2528 94)) (z:=(.st 19854 28917 19854 28900 28917 28886 16367 2561 95)) (by decide +kernel) rfl rfl)
    (leaf 18192 18448 (k:=8) (s:=(.st 19854 28917 19854 28900 28917 28886 16367 2561 95)) (z:=(.st 20136 29309 20136 29305 29309 29282 16523 2599 99)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 18448 18704 (k:=8) (s:=(.st 20136 29309 20136 29305 29309 29282 16523 2599 99)) (z:=(.st 29708 20421 20421 29705 29708 29612 16861 2635 103)) (by decide +kernel) rfl rfl)
    (leaf 18704 18960 (k:=8) (s:=(.st 29708 20421 20421 29705 29708 29612 16861 2635 103)) (z:=(.st 30121 2 20688 30105 30121 30052 16978 2673 106)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 18960 19216 (k:=8) (s:=(.st 30121 2 20688 30105 30121 30052 16978 2673 106)) (z:=(.st 30510 30527 20976 30510 30527 30448 17212 2709 106)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 19216 19472 (k:=8) (s:=(.st 30510 30527 20976 30510 30527 30448 17212 2709 106)) (z:=(.st 2 21261 21261 30915 30912 30899 17498 2745 107)) (by decide +kernel) rfl rfl)
    (leaf 19472 19728 (k:=8) (s:=(.st 2 21261 21261 30915 30912 30899 17498 2745 107)) (z:=(.st 31310 31273 21537 31310 31311 31273 17771 2784 108)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 19728 19984 (k:=8) (s:=(.st 31310 31273 21537 31310 31311 31273 17771 2784 108)) (z:=(.st 31731 31658 21828 31720 31731 31658 18083 2817 108)) (by decide +kernel) rfl rfl)
    (leaf 19984 20000 (k:=4) (s:=(.st 31731 31658 21828 31720 31731 31658 18083 2817 108)) (z:=(.st 31740 31752 21843 31740 31752 31691 18083 2820 108)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 20000 20256 (k:=8) (s:=(.st 31740 31752 21843 31740 31752 31691 18083 2820 108)) (z:=(.st 2 22128 22128 32155 32165 32131 18317 2853 109)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 20256 20512 (k:=8) (s:=(.st 2 22128 22128 32155 32165 32131 18317 2853 109)) (z:=(.st 32570 18499 22413 32570 32571 32483 18499 2891 111)) (by decide +kernel) rfl rfl)
    (leaf 20512 20768 (k:=8) (s:=(.st 32570 18499 22413 32570 32571 32483 18499 2891 111)) (z:=(.st 22686 32975 22686 32975 32963 32901 18577 2929 116)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 20768 21024 (k:=8) (s:=(.st 22686 32975 22686 32975 32963 32901 18577 2929 116)) (z:=(.st 33370 22959 22959 33370 33376 33253 18824 2969 118)) (by decide +kernel) rfl rfl)
    (leaf 21024 21280 (k:=8) (s:=(.st 33370 22959 22959 33370 33376 33253 18824 2969 118)) (z:=(.st 33782 33638 23244 33780 33782 33638 19084 3006 119)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 21280 21536 (k:=8) (s:=(.st 33782 33638 23244 33780 33782 33638 19084 3006 119)) (z:=(.st 34181 23538 23538 34180 34181 34001 19318 3045 120)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 21536 21792 (k:=8) (s:=(.st 34181 23538 23538 34180 34181 34001 19318 3045 120)) (z:=(.st 34573 34575 23808 34575 34573 34507 19604 3079 121)) (by decide +kernel) rfl rfl)
    (leaf 21792 22048 (k:=8) (s:=(.st 34573 34575 23808 34575 34573 34507 19604 3079 121)) (z:=(.st 34993 19799 24072 34980 34993 34947 19799 3115 122)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 22048 22304 (k:=8) (s:=(.st 34993 19799 24072 34980 34993 34947 19799 3115 122)) (z:=(.st 24366 20033 24366 35380 35420 35376 20033 3147 123)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 22304 22560 (k:=8) (s:=(.st 24366 20033 24366 35380 35420 35376 20033 3147 123)) (z:=(.st 35833 24639 24639 35800 35833 35783 20189 3182 124)) (by decide +kernel) rfl rfl)
    (leaf 22560 22816 (k:=8) (s:=(.st 35833 24639 24639 35800 35833 35783 20189 3182 124)) (z:=(.st 24921 2 24921 36210 36232 36179 20501 3217 125)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 22816 23072 (k:=8) (s:=(.st 24921 2 24921 36210 36232 36179 20501 3217 125)) (z:=(.st 36620 25203 25203 36620 36631 36597 20761 3252 126)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 23072 23328 (k:=8) (s:=(.st 36620 25203 25203 36620 36631 36597 20761 3252 126)) (z:=(.st 2 37020 25488 37020 37023 37004 20969 3289 129)) (by decide +kernel) rfl rfl)
    (leaf 23328 23584 (k:=8) (s:=(.st 2 37020 25488 37020 37023 37004 20969 3289 129)) (z:=(.st 37420 37422 25761 37420 37422 37411 21242 3327 131)) (by decide +kernel) rfl rfl)))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 23584 23840 (k:=8) (s:=(.st 37420 37422 25761 37420 37422 37411 21242 3327 131)) (z:=(.st 26043 2 26043 37820 37835 37796 21619 3362 131)) (by decide +kernel) rfl rfl)
    (leaf 23840 24096 (k:=8) (s:=(.st 26043 2 26043 37820 37835 37796 21619 3362 131)) (z:=(.st 38225 38227 26316 38225 38227 38203 21853 3402 133)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 24096 24352 (k:=8) (s:=(.st 38225 38227 26316 38225 38227 38203 21853 3402 133)) (z:=(.st 26583 2 26583 38625 38633 38588 22126 3440 134)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 24352 24608 (k:=8) (s:=(.st 26583 2 26583 38625 38633 38588 22126 3440 134)) (z:=(.st 39039 39035 26868 39035 39032 39039 22373 3474 134)) (by decide +kernel) rfl rfl)
    (leaf 24608 24864 (k:=8) (s:=(.st 39039 39035 26868 39035 39032 39039 22373 3474 134)) (z:=(.st 39452 39446 27123 39450 39452 39446 22633 3512 135)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 24864 25120 (k:=8) (s:=(.st 39452 39446 27123 39450 39452 39446 22633 3512 135)) (z:=(.st 39837 2 27414 39835 39837 39831 22789 3555 136)) (by decide +kernel) rfl rfl)
    (leaf 25120 25376 (k:=8) (s:=(.st 39837 2 27414 39835 39837 39831 22789 3555 136)) (z:=(.st 27708 40240 27708 40240 40236 40227 22984 3591 138)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 25376 25632 (k:=8) (s:=(.st 27708 40240 27708 40240 40236 40227 22984 3591 138)) (z:=(.st 2 27981 27981 40645 40656 40623 23153 3628 140)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 25632 25888 (k:=8) (s:=(.st 2 27981 27981 40645 40656 40623 23153 3628 140)) (z:=(.st 41041 1 28263 41040 41041 41019 23374 3668 142)) (by decide +kernel) rfl rfl)
    (leaf 25888 26144 (k:=8) (s:=(.st 41041 1 28263 41040 41041 41019 23374 3668 142)) (z:=(.st 2 41435 28551 41435 41440 41437 23699 3704 142)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 26144 26400 (k:=8) (s:=(.st 2 41435 28551 41435 41440 41437 23699 3704 142)) (z:=(.st 2 41855 28821 41855 41860 41833 23894 3739 145)) (by decide +kernel) rfl rfl)
    (leaf 26400 26656 (k:=8) (s:=(.st 2 41855 28821 41855 41860 41833 23894 3739 145)) (z:=(.st 42265 29109 29109 42265 42266 42163 24089 3778 146)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 26656 26912 (k:=8) (s:=(.st 42265 29109 29109 42265 42266 42163 24089 3778 146)) (z:=(.st 42672 42675 29394 42675 42672 42537 24362 3814 146)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 26912 27168 (k:=8) (s:=(.st 42672 42675 29394 42675 42672 42537 24362 3814 146)) (z:=(.st 42977 2 29679 43070 43071 42977 24674 3850 147)) (by decide +kernel) rfl rfl)
    (leaf 27168 27424 (k:=8) (s:=(.st 42977 2 29679 43070 43071 42977 24674 3850 147)) (z:=(.st 29952 43477 29952 43475 43477 43384 24947 3887 147)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 27424 27680 (k:=8) (s:=(.st 29952 43477 29952 43475 43477 43384 24947 3887 147)) (z:=(.st 43875 43890 30234 43875 43890 43857 25051 3924 148)) (by decide +kernel) rfl rfl)
    (leaf 27680 27936 (k:=8) (s:=(.st 43875 43890 30234 43875 43890 43857 25051 3924 148)) (z:=(.st 44296 44290 30516 44290 44296 44253 25259 3958 150)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 27936 28192 (k:=8) (s:=(.st 44296 44290 30516 44290 44296 44253 25259 3958 150)) (z:=(.st 2 44685 30813 44685 44681 44572 25519 3999 152)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 28192 28448 (k:=8) (s:=(.st 2 44685 30813 44685 44681 44572 25519 3999 152)) (z:=(.st 2 31092 31092 45070 45080 45001 25688 4040 154)) (by decide +kernel) rfl rfl)
    (leaf 28448 28704 (k:=8) (s:=(.st 2 31092 31092 45070 45080 45001 25688 4040 154)) (z:=(.st 45408 1 31368 45480 45500 45408 25961 4073 156)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 28704 28960 (k:=8) (s:=(.st 45408 1 31368 45480 45500 45408 25961 4073 156)) (z:=(.st 45899 45900 31644 45900 45899 45771 26182 4113 156)) (by decide +kernel) rfl rfl)
    (leaf 28960 29216 (k:=8) (s:=(.st 45899 45900 31644 45900 45899 45771 26182 4113 156)) (z:=(.st 31908 46312 31908 46310 46312 46233 26377 4148 157)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 29216 29472 (k:=8) (s:=(.st 31908 46312 31908 46310 46312 46233 26377 4148 157)) (z:=(.st 32178 46715 32178 46715 46711 46673 26702 4182 158)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 29472 29728 (k:=8) (s:=(.st 32178 46715 32178 46715 46711 46673 26702 4182 158)) (z:=(.st 47105 32469 32469 47105 47103 47091 27014 4218 159)) (by decide +kernel) rfl rfl)
    (leaf 29728 29984 (k:=8) (s:=(.st 47105 32469 32469 47105 47103 47091 27014 4218 159)) (z:=(.st 47523 47520 32742 47520 47523 47487 27196 4255 160)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 29984 30240 (k:=8) (s:=(.st 47523 47520 32742 47520 47523 47487 27196 4255 160)) (z:=(.st 47929 33018 33018 47930 47929 47927 27469 4290 160)) (by decide +kernel) rfl rfl)
    (leaf 30240 30496 (k:=8) (s:=(.st 47929 33018 33018 47930 47929 47927 27469 4290 160)) (z:=(.st 33294 48335 33294 48325 48335 48312 27703 4328 162)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 30496 30752 (k:=8) (s:=(.st 33294 48335 33294 48325 48335 48312 27703 4328 162)) (z:=(.st 48735 48734 33576 48735 48734 48697 27976 4364 165)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 30752 31008 (k:=8) (s:=(.st 48735 48734 33576 48735 48734 48697 27976 4364 165)) (z:=(.st 33846 49150 33846 49150 49140 49137 28132 4400 166)) (by decide +kernel) rfl rfl)
    (leaf 31008 31264 (k:=8) (s:=(.st 33846 49150 33846 49150 49140 49137 28132 4400 166)) (z:=(.st 34134 49567 34134 49555 49567 49533 28366 4432 168)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 31264 31520 (k:=8) (s:=(.st 34134 49567 34134 49555 49567 49533 28366 4432 168)) (z:=(.st 49980 49984 34416 49965 49980 49984 28613 4463 170)) (by decide +kernel) rfl rfl)
    (leaf 31520 31776 (k:=8) (s:=(.st 49980 49984 34416 49965 49980 49984 28613 4463 170)) (z:=(.st 50385 2 34701 50385 50386 50391 28717 4498 172)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 31776 32032 (k:=8) (s:=(.st 50385 2 34701 50385 50386 50391 28717 4498 172)) (z:=(.st 2 34977 34977 50805 50806 50809 28912 4532 172)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 32032 32288 (k:=8) (s:=(.st 2 34977 34977 50805 50806 50809 28912 4532 172)) (z:=(.st 29081 2 35268 51205 51198 51194 29081 4572 174)) (by decide +kernel) rfl rfl)
    (leaf 32288 32544 (k:=8) (s:=(.st 29081 2 35268 51205 51198 51194 29081 4572 174)) (z:=(.st 35547 51610 35547 51610 51611 51601 29341 4605 176)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 32544 32800 (k:=8) (s:=(.st 35547 51610 35547 51610 51611 51601 29341 4605 176)) (z:=(.st 52045 2 35832 52015 52045 52008 29497 4638 177)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 32800 33056 (k:=8) (s:=(.st 52045 2 35832 52015 52045 52008 29497 4638 177)) (z:=(.st 52435 2 36117 52435 52444 52426 29653 4674 178)) (by decide +kernel) rfl rfl)
    (leaf 33056 33312 (k:=8) (s:=(.st 52435 2 36117 52435 52444 52426 29653 4674 178)) (z:=(.st 52845 2 36387 52845 52850 52844 29978 4709 179)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 33312 33824 (k:=9) (s:=(.st 52845 2 36387 52845 52850 52844 29978 4709 179)) (z:=(.st 36951 2 36951 53660 53669 53647 30407 4783 182)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 33824 34336 (k:=9) (s:=(.st 36951 2 36951 53660 53669 53647 30407 4783 182)) (z:=(.st 54475 37533 37533 54475 54474 54472 30784 4855 183)) (by decide +kernel) rfl rfl)
    (leaf 34336 34848 (k:=9) (s:=(.st 54475 37533 37533 54475 54474 54472 30784 4855 183)) (z:=(.st 2 38103 38103 55275 55279 55264 31187 4927 188)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 34848 35360 (k:=9) (s:=(.st 2 38103 38103 55275 55279 55264 31187 4927 188)) (z:=(.st 2 56084 38646 56085 56084 56067 31616 5004 193)) (by decide +kernel) rfl rfl)
    (leaf 35360 35872 (k:=9) (s:=(.st 2 56084 38646 56085 56084 56067 31616 5004 193)) (z:=(.st 31993 56900 39198 56900 56910 56892 31993 5076 195)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 35872 36384 (k:=9) (s:=(.st 31993 56900 39198 56900 56910 56892 31993 5076 195)) (z:=(.st 57705 2 39747 57705 57722 57684 32422 5154 198)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 36384 36896 (k:=9) (s:=(.st 57705 2 39747 57705 57722 57684 32422 5154 198)) (z:=(.st 58535 2 40311 58535 58534 58509 32864 5224 200)) (by decide +kernel) rfl rfl)
    (leaf 36896 37408 (k:=9) (s:=(.st 58535 2 40311 58535 58534 58509 32864 5224 200)) (z:=(.st 59345 1 40872 59345 59346 59257 33449 5297 203)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 37408 37920 (k:=9) (s:=(.st 59345 1 40872 59345 59346 59257 33449 5297 203)) (z:=(.st 60165 2 41424 60155 60165 60071 33878 5369 206)) (by decide +kernel) rfl rfl)
    (leaf 37920 38432 (k:=9) (s:=(.st 60165 2 41424 60155 60165 60071 33878 5369 206)) (z:=(.st 61005 60929 41994 60960 61005 60929 34294 5435 210)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 38432 38944 (k:=9) (s:=(.st 61005 60929 41994 60960 61005 60929 34294 5435 210)) (z:=(.st 61785 61789 42573 61785 61789 61666 34736 5510 212)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 38944 39456 (k:=9) (s:=(.st 61785 61789 42573 61785 61789 61666 34736 5510 212)) (z:=(.st 62615 43122 43122 62570 62615 62568 35269 5578 216)) (by decide +kernel) rfl rfl)
    (leaf 39456 39968 (k:=9) (s:=(.st 62615 43122 43122 62570 62615 62568 35269 5578 216)) (z:=(.st 63327 63395 43689 63395 63392 63327 35867 5651 219)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 39968 40480 (k:=9) (s:=(.st 63327 63395 43689 63395 63392 63327 35867 5651 219)) (z:=(.st 64210 44256 44256 64210 64204 64196 36374 5721 219)) (by decide +kernel) rfl rfl)
    (leaf 40480 40992 (k:=9) (s:=(.st 64210 44256 44256 64210 64204 64196 36374 5721 219)) (z:=(.st 2 65035 44802 65035 65037 64977 36881 5791 222)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 40992 41504 (k:=9) (s:=(.st 2 65035 44802 65035 65037 64977 36881 5791 222)) (z:=(.st 65850 65849 45354 65850 65849 65813 37349 5863 224)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 41504 42016 (k:=9) (s:=(.st 65850 65849 45354 65850 65849 65813 37349 5863 224)) (z:=(.st 45897 2 45897 66660 66668 66594 37687 5940 229)) (by decide +kernel) rfl rfl)
    (leaf 42016 42528 (k:=9) (s:=(.st 45897 2 45897 66660 66668 66594 37687 5940 229)) (z:=(.st 46461 67465 46461 67465 67466 67452 38077 6014 232)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 42528 43040 (k:=9) (s:=(.st 46461 67465 46461 67465 67466 67452 38077 6014 232)) (z:=(.st 68233 47013 47013 68280 68278 68233 38636 6088 234)) (by decide +kernel) rfl rfl)
    (leaf 43040 43552 (k:=9) (s:=(.st 68233 47013 47013 68280 68278 68233 38636 6088 234)) (z:=(.st 69080 69104 47568 69080 69104 69058 39169 6159 236)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 43552 44064 (k:=9) (s:=(.st 69080 69104 47568 69080 69104 69058 39169 6159 236)) (z:=(.st 48123 69902 48123 69890 69902 69861 39598 6235 240)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 44064 44576 (k:=9) (s:=(.st 48123 69902 48123 69890 69902 69861 39598 6235 240)) (z:=(.st 70715 70721 48672 70715 70721 70631 40144 6309 241)) (by decide +kernel) rfl rfl)
    (leaf 44576 45088 (k:=9) (s:=(.st 70715 70721 48672 70715 70721 70631 40144 6309 241)) (z:=(.st 71547 2 49212 71535 71547 71467 40573 6380 244)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 45088 45600 (k:=9) (s:=(.st 71547 2 49212 71535 71547 71467 40573 6380 244)) (z:=(.st 2 49773 49773 72355 72373 72347 40937 6451 247)) (by decide +kernel) rfl rfl)
    (leaf 45600 46112 (k:=9) (s:=(.st 2 49773 49773 72355 72373 72347 40937 6451 247)) (z:=(.st 2 73180 50331 73180 73171 73161 41366 6524 248)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 46112 46624 (k:=9) (s:=(.st 2 73180 50331 73180 73171 73161 41366 6524 248)) (z:=(.st 50868 74011 50868 73985 74011 73942 41938 6593 254)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 46624 47136 (k:=9) (s:=(.st 50868 74011 50868 73985 74011 73942 41938 6593 254)) (z:=(.st 2 74810 51432 74810 74823 74778 42458 6662 255)) (by decide +kernel) rfl rfl)
    (leaf 47136 47648 (k:=9) (s:=(.st 2 74810 51432 74810 74823 74778 42458 6662 255)) (z:=(.st 51999 75642 51999 75640 75642 75603 42913 6728 256)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 47648 48160 (k:=9) (s:=(.st 51999 75642 51999 75640 75642 75603 42913 6728 256)) (z:=(.st 52566 76475 52566 76465 76475 76439 43303 6795 258)) (by decide +kernel) rfl rfl)
    (leaf 48160 48672 (k:=9) (s:=(.st 52566 76475 52566 76465 76475 76439 43303 6795 258)) (z:=(.st 77280 77242 53133 77280 77273 77242 43706 6868 263)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 48672 49184 (k:=9) (s:=(.st 77280 77242 53133 77280 77273 77242 43706 6868 263)) (z:=(.st 78080 78071 53679 78080 78071 78067 44252 6942 266)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 49184 49696 (k:=9) (s:=(.st 78080 78071 53679 78080 78071 78067 44252 6942 266)) (z:=(.st 78900 78904 54228 78900 78904 78859 44642 7018 268)) (by decide +kernel) rfl rfl)
    (leaf 49696 49952 (k:=8) (s:=(.st 78900 78904 54228 78900 78904 78859 44642 7018 268)) (z:=(.st 54519 79310 54519 79300 79310 79288 44837 7051 270)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 49952 49984 (k:=5) (s:=(.st 54519 79310 54519 79300 79310 79288 44837 7051 270)) (z:=(.st 79355 2 54546 79355 79359 79332 44876 7057 270)) (by decide +kernel) rfl rfl)
    (leaf 49984 50000 (k:=4) (s:=(.st 79355 2 54546 79355 79359 79332 44876 7057 270)) (z:=(.st 79375 2 54567 79375 79380 79343 44941 7060 270)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 50000 50512 (k:=9) (s:=(.st 79375 2 54567 79375 79380 79343 44941 7060 270)) (z:=(.st 2 80190 55119 80190 80185 80179 45344 7136 273)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 50512 51024 (k:=9) (s:=(.st 2 80190 55119 80190 80185 80179 45344 7136 273)) (z:=(.st 80980 80990 55686 80980 80990 80938 45929 7210 275)) (by decide +kernel) rfl rfl)
    (leaf 51024 51536 (k:=9) (s:=(.st 80980 80990 55686 80980 80990 80938 45929 7210 275)) (z:=(.st 81741 81785 56247 81785 81788 81741 46423 7285 278)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 51536 52048 (k:=9) (s:=(.st 81741 81785 56247 81785 81788 81741 46423 7285 278)) (z:=(.st 82590 82607 56802 82590 82607 82566 46969 7357 280)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 52048 52560 (k:=9) (s:=(.st 82590 82607 56802 82590 82607 82566 46969 7357 280)) (z:=(.st 83410 83412 57363 83410 83412 83402 47398 7428 282)) (by decide +kernel) rfl rfl)
    (leaf 52560 53072 (k:=9) (s:=(.st 83410 83412 57363 83410 83412 83402 47398 7428 282)) (z:=(.st 84245 57924 57924 84220 84245 84205 47879 7499 285)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 53072 53584 (k:=9) (s:=(.st 84245 57924 57924 84220 84245 84205 47879 7499 285)) (z:=(.st 85045 85036 58482 85045 85036 85019 48308 7568 291)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 53584 54096 (k:=9) (s:=(.st 85045 85036 58482 85045 85036 85019 48308 7568 291)) (z:=(.st 48659 85860 59034 85860 85855 85833 48659 7641 297)) (by decide +kernel) rfl rfl)
    (leaf 54096 54608 (k:=9) (s:=(.st 48659 85860 59034 85860 85855 85833 48659 7641 297)) (z:=(.st 59589 86675 59589 86675 86667 86647 49127 7714 298)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 54608 55120 (k:=9) (s:=(.st 59589 86675 59589 86675 86667 86647 49127 7714 298)) (z:=(.st 87465 2 60153 87465 87458 87439 49582 7790 305)) (by decide +kernel) rfl rfl)
    (leaf 55120 55632 (k:=9) (s:=(.st 87465 2 60153 87465 87458 87439 49582 7790 305)) (z:=(.st 88285 60702 60702 88285 88284 88286 49933 7864 308)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 55632 56144 (k:=9) (s:=(.st 88285 60702 60702 88285 88284 88286 49933 7864 308)) (z:=(.st 2 89100 61266 89100 89103 89056 50362 7937 310)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 56144 56656 (k:=9) (s:=(.st 2 89100 61266 89100 89103 89056 50362 7937 310)) (z:=(.st 61827 89915 61827 89900 89915 89837 50921 8010 314)) (by decide +kernel) rfl rfl)
    (leaf 56656 57168 (k:=9) (s:=(.st 61827 89915 61827 89900 89915 89837 50921 8010 314)) (z:=(.st 62388 90710 62388 90710 90706 90662 51298 8087 316)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 57168 57680 (k:=9) (s:=(.st 62388 90710 62388 90710 90706 90662 51298 8087 316)) (z:=(.st 2 91505 62973 91505 91504 91487 51857 8159 318)) (by decide +kernel) rfl rfl)
    (leaf 57680 58192 (k:=9) (s:=(.st 2 91505 62973 91505 91504 91487 51857 8159 318)) (z:=(.st 63534 92337 63534 92320 92337 92301 52364 8225 318)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 58192 58704 (k:=9) (s:=(.st 63534 92337 63534 92320 92337 92301 52364 8225 318)) (z:=(.st 93149 2 64101 93125 93149 93126 52793 8300 320)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 58704 59216 (k:=9) (s:=(.st 93149 2 64101 93125 93149 93126 52793 8300 320)) (z:=(.st 93947 64662 64662 93945 93947 93940 53261 8373 321)) (by decide +kernel) rfl rfl)
    (leaf 59216 59728 (k:=9) (s:=(.st 93947 64662 64662 93945 93947 93940 53261 8373 321)) (z:=(.st 53729 2 65211 94760 94780 94743 53729 8444 323)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 59728 60240 (k:=9) (s:=(.st 53729 2 65211 94760 94780 94743 53729 8444 323)) (z:=(.st 95590 95592 65757 95590 95592 95579 54106 8516 328)) (by decide +kernel) rfl rfl)
    (leaf 60240 60752 (k:=9) (s:=(.st 95590 95592 65757 95590 95592 95579 54106 8516 328)) (z:=(.st 96425 96349 66312 96415 96425 96349 54574 8587 330)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 60752 61264 (k:=9) (s:=(.st 96425 96349 66312 96415 96425 96349 54574 8587 330)) (z:=(.st 2 66876 66876 97240 97237 97196 54977 8657 334)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 61264 61776 (k:=9) (s:=(.st 2 66876 66876 97240 97237 97196 54977 8657 334)) (z:=(.st 98035 67443 67443 98035 98028 98032 55549 8728 337)) (by decide +kernel) rfl rfl)
    (leaf 61776 62288 (k:=9) (s:=(.st 98035 67443 67443 98035 98028 98032 55549 8728 337)) (z:=(.st 2 67986 67986 98830 98833 98824 56069 8804 342)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 62288 62800 (k:=9) (s:=(.st 2 67986 67986 98830 98833 98824 56069 8804 342)) (z:=(.st 2 68538 68538 99640 99645 99649 56498 8880 344)) (by decide +kernel) rfl rfl)
    (leaf 62800 63312 (k:=9) (s:=(.st 2 68538 68538 99640 99645 99649 56498 8880 344)) (z:=(.st 2 69084 69084 100465 100464 100463 56953 8952 346)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 63312 63824 (k:=9) (s:=(.st 2 69084 69084 100465 100464 100463 56953 8952 346)) (z:=(.st 101262 101265 69654 101265 101262 101222 57538 9025 350)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 63824 64336 (k:=9) (s:=(.st 101262 101265 69654 101265 101262 101222 57538 9025 350)) (z:=(.st 102075 2 70227 102075 102074 102058 57941 9095 352)) (by decide +kernel) rfl rfl)
    (leaf 64336 64848 (k:=9) (s:=(.st 102075 2 70227 102075 102074 102058 57941 9095 352)) (z:=(.st 102865 2 70782 102865 102858 102861 58448 9171 358)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 64848 65360 (k:=9) (s:=(.st 102865 2 70782 102865 102858 102861 58448 9171 358)) (z:=(.st 71349 103705 71349 103690 103705 103697 58942 9236 359)) (by decide +kernel) rfl rfl)
    (leaf 65360 65872 (k:=9) (s:=(.st 71349 103705 71349 103690 103705 103697 58942 9236 359)) (z:=(.st 2 71922 71922 104490 104489 104478 59267 9315 363)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 65872 66384 (k:=9) (s:=(.st 2 71922 71922 104490 104489 104478 59267 9315 363)) (z:=(.st 72462 105294 72462 105290 105294 105237 60008 9389 366)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 66384 66896 (k:=9) (s:=(.st 72462 105294 72462 105290 105294 105237 60008 9389 366)) (z:=(.st 106099 106095 73032 106095 106099 106073 60593 9458 368)) (by decide +kernel) rfl rfl)
    (leaf 66896 67920 (k:=10) (s:=(.st 106099 106095 73032 106095 106099 106073 60593 9458 368)) (z:=(.st 107730 107712 74142 107725 107730 107712 61438 9601 375)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 67920 68944 (k:=10) (s:=(.st 107730 107712 74142 107725 107730 107712 61438 9601 375)) (z:=(.st 109368 109365 75249 109365 109368 109307 62114 9751 384)) (by decide +kernel) rfl rfl)
    (leaf 68944 69968 (k:=10) (s:=(.st 109368 109365 75249 109365 109368 109307 62114 9751 384)) (z:=(.st 110992 111001 76344 111000 110992 111001 63076 9891 392)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 69968 70992 (k:=10) (s:=(.st 110992 111001 76344 111000 110992 111001 63076 9891 392)) (z:=(.st 112630 77478 77478 112620 112630 112618 63908 10033 399)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 70992 72016 (k:=10) (s:=(.st 112630 77478 77478 112620 112630 112618 63908 10033 399)) (z:=(.st 78567 114280 78567 114280 114275 114224 64727 10177 406)) (by decide +kernel) rfl rfl)
    (leaf 72016 73040 (k:=10) (s:=(.st 78567 114280 78567 114280 114275 114224 64727 10177 406)) (z:=(.st 2 115885 79692 115875 115885 115841 65572 10330 413)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 73040 74064 (k:=10) (s:=(.st 2 115885 79692 115875 115885 115841 65572 10330 413)) (z:=(.st 117467 80832 80832 117465 117467 117414 66599 10480 421)) (by decide +kernel) rfl rfl)
    (leaf 74064 75088 (k:=10) (s:=(.st 117467 80832 80832 117465 117467 117414 66599 10480 421)) (z:=(.st 81933 2 81933 119090 119091 119053 67444 10626 429)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 75088 76112 (k:=10) (s:=(.st 81933 2 81933 119090 119091 119053 67444 10626 429)) (z:=(.st 83022 120729 83022 120730 120729 120725 68536 10765 434)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 76112 77136 (k:=10) (s:=(.st 83022 120729 83022 120730 120729 120725 68536 10765 434)) (z:=(.st 122374 122370 84138 122370 122374 122342 69472 10906 438)) (by decide +kernel) rfl rfl)
    (leaf 77136 78160 (k:=10) (s:=(.st 122374 122370 84138 122370 122374 122342 69472 10906 438)) (z:=(.st 124015 123992 85248 124015 124026 123992 70369 11047 443)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 78160 79184 (k:=10) (s:=(.st 124015 123992 85248 124015 124026 123992 70369 11047 443)) (z:=(.st 125636 86364 86364 125635 125636 125642 71383 11189 450)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 79184 80208 (k:=10) (s:=(.st 125636 86364 86364 125635 125636 125642 71383 11189 450)) (z:=(.st 127265 87477 87477 127265 127281 127193 72319 11330 458)) (by decide +kernel) rfl rfl)
    (leaf 80208 81232 (k:=10) (s:=(.st 127265 87477 87477 127265 127281 127193 72319 11330 458)) (z:=(.st 128870 88617 88617 128865 128870 128843 73307 11477 463)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 81232 82256 (k:=10) (s:=(.st 128870 88617 88617 128865 128870 128843 73307 11477 463)) (z:=(.st 130522 89724 89724 130510 130522 130504 74048 11618 471)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 82256 83280 (k:=10) (s:=(.st 130522 89724 89724 130510 130522 130504 74048 11618 471)) (z:=(.st 132154 90828 90828 132150 132160 132154 74906 11760 477)) (by decide +kernel) rfl rfl)
    (leaf 83280 84304 (k:=10) (s:=(.st 132154 90828 90828 132150 132160 132154 74906 11760 477)) (z:=(.st 133780 133791 91944 133780 133791 133727 75881 11905 484)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 84304 85328 (k:=10) (s:=(.st 133780 133791 91944 133780 133791 133727 75881 11905 484)) (z:=(.st 135408 135400 93066 135400 135408 135399 76726 12051 489)) (by decide +kernel) rfl rfl)
    (leaf 85328 86352 (k:=10) (s:=(.st 135408 135400 93066 135400 135408 135399 76726 12051 489)) (z:=(.st 94167 2 94167 137045 137046 137038 77701 12193 493)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 86352 87376 (k:=10) (s:=(.st 94167 2 94167 137045 137046 137038 77701 12193 493)) (z:=(.st 138649 95283 95283 138645 138649 138644 78754 12340 500)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 87376 88400 (k:=10) (s:=(.st 138649 95283 95283 138645 138649 138644 78754 12340 500)) (z:=(.st 140273 2 96399 140260 140273 140228 79768 12487 505)) (by decide +kernel) rfl rfl)
    (leaf 88400 89424 (k:=10) (s:=(.st 140273 2 96399 140260 140273 140228 79768 12487 505)) (z:=(.st 97539 141885 97539 141885 141876 141878 80561 12631 512)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 89424 90448 (k:=10) (s:=(.st 97539 141885 97539 141885 141876 141878 80561 12631 512)) (z:=(.st 143507 2 98676 143505 143507 143429 81406 12778 520)) (by decide +kernel) rfl rfl)
    (leaf 90448 91472 (k:=10) (s:=(.st 143507 2 98676 143505 143507 143429 81406 12778 520)) (z:=(.st 145120 99798 99798 145120 145110 145101 82472 12917 528)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 91472 92496 (k:=10) (s:=(.st 145120 99798 99798 145120 145110 145101 82472 12917 528)) (z:=(.st 146735 146727 100923 146735 146727 146718 83239 13067 534)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 92496 93520 (k:=10) (s:=(.st 146735 146727 100923 146735 146727 146718 83239 13067 534)) (z:=(.st 148372 102027 102027 148355 148372 148357 84032 13212 544)) (by decide +kernel) rfl rfl)
    (leaf 93520 94544 (k:=10) (s:=(.st 148372 102027 102027 148355 148372 148357 84032 13212 544)) (z:=(.st 149982 149952 103161 149980 149982 149952 84929 13359 550)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 94544 95568 (k:=10) (s:=(.st 149982 149952 103161 149980 149982 149952 84929 13359 550)) (z:=(.st 85982 104262 104262 151610 151620 151624 85982 13499 554)) (by decide +kernel) rfl rfl)
    (leaf 95568 96592 (k:=10) (s:=(.st 85982 104262 104262 151610 151620 151624 85982 13499 554)) (z:=(.st 2 153235 105372 153235 153244 153219 86788 13652 557)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 96592 97616 (k:=10) (s:=(.st 2 153235 105372 153235 153244 153219 86788 13652 557)) (z:=(.st 154865 106494 106494 154865 154875 154836 87646 13799 560)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 97616 98640 (k:=10) (s:=(.st 154865 106494 106494 154865 154875 154836 87646 13799 560)) (z:=(.st 156520 156519 107607 156510 156520 156519 88504 13937 565)) (by decide +kernel) rfl rfl)
    (leaf 98640 99664 (k:=10) (s:=(.st 156520 156519 107607 156510 156520 156519 88504 13937 565)) (z:=(.st 158135 158137 108726 158135 158137 158114 89596 14081 570)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 99664 99920 (k:=8) (s:=(.st 158135 158137 108726 158135 158137 158114 89596 14081 570)) (z:=(.st 2 158530 109002 158530 158529 158477 89882 14122 571)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 99920 99984 (k:=6) (s:=(.st 2 158530 109002 158530 158529 158477 89882 14122 571)) (z:=(.st 2 158627 109071 158625 158627 158576 90064 14131 571)) (by decide +kernel) rfl rfl)
    (leaf 99984 100000 (k:=4) (s:=(.st 2 158627 109071 158625 158627 158576 90064 14131 571)) (z:=(.st 109089 158650 109089 158650 158648 158598 90064 14133 571)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 100000 101024 (k:=10) (s:=(.st 109089 158650 109089 158650 158648 158598 90064 14133 571)) (z:=(.st 160258 160255 110217 160255 160258 160226 90883 14284 577)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 101024 102048 (k:=10) (s:=(.st 160258 160255 110217 160255 160258 160226 90883 14284 577)) (z:=(.st 161870 161882 111348 161870 161882 161832 91702 14433 582)) (by decide +kernel) rfl rfl)
    (leaf 102048 103072 (k:=10) (s:=(.st 161870 161882 111348 161870 161882 161832 91702 14433 582)) (z:=(.st 2 163493 112482 163475 163485 163493 92599 14577 590)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 103072 104096 (k:=10) (s:=(.st 2 163493 112482 163475 163485 163493 92599 14577 590)) (z:=(.st 165102 165022 113613 165090 165102 165022 93301 14736 595)) (by decide +kernel) rfl rfl)
    (leaf 104096 105120 (k:=10) (s:=(.st 165102 165022 113613 165090 165102 165022 93301 14736 595)) (z:=(.st 166700 166617 114738 166700 166698 166617 94406 14881 600)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 105120 106144 (k:=10) (s:=(.st 166700 166617 114738 166700 166698 166617 94406 14881 600)) (z:=(.st 168212 115881 115881 168275 168294 168212 95342 15032 608)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 106144 107168 (k:=10) (s:=(.st 168212 115881 115881 168275 168294 168212 95342 15032 608)) (z:=(.st 2 169910 117003 169910 169918 169741 96343 15176 617)) (by decide +kernel) rfl rfl)
    (leaf 107168 108192 (k:=10) (s:=(.st 2 169910 117003 169910 169918 169741 96343 15176 617)) (z:=(.st 171540 171549 118116 171540 171549 171424 97318 15317 621)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 108192 109216 (k:=10) (s:=(.st 171540 171549 118116 171540 171549 171424 97318 15317 621)) (z:=(.st 173166 173165 119208 173165 173166 173008 98228 15468 627)) (by decide +kernel) rfl rfl)
    (leaf 109216 110240 (k:=10) (s:=(.st 173166 173165 119208 173165 173166 173008 98228 15468 627)) (z:=(.st 120282 174800 120282 174800 174797 174702 99112 15616 634)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 110240 111264 (k:=10) (s:=(.st 120282 174800 120282 174800 174797 174702 99112 15616 634)) (z:=(.st 176352 99983 121413 176400 176386 176352 99983 15768 640)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 111264 112288 (k:=10) (s:=(.st 176352 99983 121413 176400 176386 176352 99983 15768 640)) (z:=(.st 178025 122523 122523 178025 178024 177969 100841 15913 647)) (by decide +kernel) rfl rfl)
    (leaf 112288 113312 (k:=10) (s:=(.st 178025 122523 122523 178025 178024 177969 100841 15913 647)) (z:=(.st 123609 2 123609 179645 179655 179663 101803 16060 650)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 113312 114336 (k:=10) (s:=(.st 123609 2 123609 179645 179655 179663 101803 16060 650)) (z:=(.st 124746 181280 124746 181280 181279 181269 102778 16200 656)) (by decide +kernel) rfl rfl)
    (leaf 114336 115360 (k:=10) (s:=(.st 124746 181280 124746 181280 181279 181269 102778 16200 656)) (z:=(.st 125844 182924 125844 182905 182924 182908 103792 16340 661)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 115360 116384 (k:=10) (s:=(.st 125844 182924 125844 182905 182924 182908 103792 16340 661)) (z:=(.st 184536 184535 126939 184535 184527 184536 104806 16489 666)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 116384 117408 (k:=10) (s:=(.st 184536 184535 126939 184535 184527 184536 104806 16489 666)) (z:=(.st 105872 128061 128061 186160 186165 186164 105872 16625 674)) (by decide +kernel) rfl rfl)
    (leaf 117408 118432 (k:=10) (s:=(.st 105872 128061 128061 186160 186165 186164 105872 16625 674)) (z:=(.st 187759 187785 129174 187785 187782 187759 106808 16774 679)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 118432 119456 (k:=10) (s:=(.st 187759 187785 129174 187785 187782 187759 106808 16774 679)) (z:=(.st 2 189395 130299 189395 189392 189409 107692 16918 687)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 119456 120480 (k:=10) (s:=(.st 2 189395 130299 189395 189392 189409 107692 16918 687)) (z:=(.st 131409 191040 131409 191040 191030 191026 108628 17060 693)) (by decide +kernel) rfl rfl)
    (leaf 120480 121504 (k:=10) (s:=(.st 131409 191040 131409 191040 191030 191026 108628 17060 693)) (z:=(.st 192675 192643 132516 192670 192675 192643 109499 17200 701)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 121504 122528 (k:=10) (s:=(.st 192675 192643 132516 192670 192675 192643 109499 17200 701)) (z:=(.st 194320 194293 133638 194300 194320 194293 110266 17346 707)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 122528 123552 (k:=10) (s:=(.st 194320 194293 133638 194300 194320 194293 110266 17346 707)) (z:=(.st 111332 195935 134766 195935 195930 195921 111332 17490 708)) (by decide +kernel) rfl rfl)
    (leaf 123552 124576 (k:=10) (s:=(.st 111332 195935 134766 195935 195930 195921 111332 17490 708)) (z:=(.st 2 135873 135873 197545 197554 197494 112307 17641 713)) (by decide +kernel) rfl rfl))))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 124576 125600 (k:=10) (s:=(.st 2 135873 135873 197545 197554 197494 112307 17641 713)) (z:=(.st 137007 2 137007 199190 199199 199188 112957 17780 717)) (by decide +kernel) rfl rfl)
    (leaf 125600 126624 (k:=10) (s:=(.st 137007 2 137007 199190 199199 199188 112957 17780 717)) (z:=(.st 200850 200865 138123 200850 200865 200827 113737 17913 728)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 126624 127648 (k:=10) (s:=(.st 200850 200865 138123 200850 200865 200827 113737 17913 728)) (z:=(.st 202503 202490 139233 202490 202503 202444 114647 18055 735)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 127648 128672 (k:=10) (s:=(.st 202503 202490 139233 202490 202503 202444 114647 18055 735)) (z:=(.st 140361 2 140361 204120 204113 204094 115453 18199 741)) (by decide +kernel) rfl rfl)
    (leaf 128672 129696 (k:=10) (s:=(.st 140361 2 140361 204120 204113 204094 115453 18199 741)) (z:=(.st 205744 116428 141468 205740 205744 205678 116428 18348 747)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 129696 130720 (k:=10) (s:=(.st 205744 116428 141468 205740 205744 205678 116428 18348 747)) (z:=(.st 207368 207355 142584 207355 207368 207339 117377 18490 752)) (by decide +kernel) rfl rfl)
    (leaf 130720 131744 (k:=10) (s:=(.st 207368 207355 142584 207355 207368 207339 117377 18490 752)) (z:=(.st 143751 2 143751 208985 208971 208934 118066 18635 760)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 131744 132768 (k:=10) (s:=(.st 143751 2 143751 208985 208971 208934 118066 18635 760)) (z:=(.st 210584 144882 144882 210615 210616 210584 118859 18776 765)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 132768 133792 (k:=10) (s:=(.st 210584 144882 144882 210615 210616 210584 118859 18776 765)) (z:=(.st 212234 212255 145983 212255 212247 212234 120133 18912 767)) (by decide +kernel) rfl rfl)
    (leaf 133792 135840 (k:=11) (s:=(.st 212234 212255 145983 212255 212247 212234 120133 18912 767)) (z:=(.st 215509 148209 148209 215505 215509 215501 122174 19197 775)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 135840 137888 (k:=11) (s:=(.st 215509 148209 148209 215505 215509 215501 122174 19197 775)) (z:=(.st 2 218760 150468 218760 218757 218746 123994 19481 787)) (by decide +kernel) rfl rfl)
    (leaf 137888 139936 (k:=11) (s:=(.st 2 218760 150468 218760 218757 218746 123994 19481 787)) (z:=(.st 152706 221995 152706 221995 221991 221903 125749 19782 799)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 139936 141984 (k:=11) (s:=(.st 152706 221995 152706 221995 221991 221903 125749 19782 799)) (z:=(.st 154956 225210 154956 225210 225204 225203 127517 20080 809)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 141984 144032 (k:=11) (s:=(.st 154956 225210 154956 225210 225204 225203 127517 20080 809)) (z:=(.st 228492 228495 157191 228495 228501 228492 129194 20360 821)) (by decide +kernel) rfl rfl)
    (leaf 144032 146080 (k:=11) (s:=(.st 228492 228495 157191 228495 228501 228492 129194 20360 821)) (z:=(.st 231740 231742 159399 231740 231742 231737 131144 20652 835)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 146080 148128 (k:=11) (s:=(.st 231740 231742 159399 231740 231742 231737 131144 20652 835)) (z:=(.st 235000 235018 161631 235000 235018 234971 132886 20938 849)) (by decide +kernel) rfl rfl)
    (leaf 148128 150176 (k:=11) (s:=(.st 235000 235018 161631 235000 235018 234971 132886 20938 849)) (z:=(.st 163833 238285 163833 238285 238294 238282 134641 21220 863)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 150176 152224 (k:=11) (s:=(.st 163833 238285 163833 238285 238294 238282 134641 21220 863)) (z:=(.st 166098 241515 166098 241515 241507 241494 136487 21514 874)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 152224 154272 (k:=11) (s:=(.st 166098 241515 166098 241515 241507 241494 136487 21514 874)) (z:=(.st 2 168384 168384 244735 244734 244717 138632 21799 881)) (by decide +kernel) rfl rfl)
    (leaf 154272 156320 (k:=11) (s:=(.st 2 168384 168384 244735 244734 244717 138632 21799 881)) (z:=(.st 247961 170622 170622 247965 247961 247907 140608 22094 891)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 156320 158368 (k:=11) (s:=(.st 247961 170622 170622 247965 247961 247907 140608 22094 891)) (z:=(.st 251196 251209 172842 251190 251209 251196 142337 22389 905)) (by decide +kernel) rfl rfl)
    (leaf 158368 160416 (k:=11) (s:=(.st 251196 251209 172842 251190 251209 251196 142337 22389 905)) (z:=(.st 254457 254460 175086 254460 254457 254441 144014 22678 919)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 160416 162464 (k:=11) (s:=(.st 254457 254460 175086 254460 254457 254441 144014 22678 919)) (z:=(.st 177333 257685 177333 257685 257684 257664 146107 22968 928)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 162464 164512 (k:=11) (s:=(.st 177333 257685 177333 257685 257684 257664 146107 22968 928)) (z:=(.st 2 260925 179577 260925 260918 260920 147979 23258 939)) (by decide +kernel) rfl rfl)
    (leaf 164512 166560 (k:=11) (s:=(.st 2 260925 179577 260925 260918 260920 147979 23258 939)) (z:=(.st 2 181761 181761 264185 264187 264143 149656 23556 954)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 166560 168608 (k:=11) (s:=(.st 2 181761 181761 264185 264187 264143 149656 23556 954)) (z:=(.st 267407 2 184011 267405 267407 267399 151528 23846 970)) (by decide +kernel) rfl rfl)
    (leaf 168608 170656 (k:=11) (s:=(.st 267407 2 184011 267405 267407 267399 151528 23846 970)) (z:=(.st 270683 186216 186216 270680 270683 270666 153361 24133 981)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 170656 172704 (k:=11) (s:=(.st 270683 186216 186216 270680 270683 270666 153361 24133 981)) (z:=(.st 188484 273931 188484 273925 273931 273922 155233 24418 989)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 172704 174752 (k:=11) (s:=(.st 188484 273931 188484 273925 273931 273922 155233 24418 989)) (z:=(.st 190713 2 190713 277160 277165 277101 157274 24716 998)) (by decide +kernel) rfl rfl)
    (leaf 174752 176800 (k:=11) (s:=(.st 190713 2 190713 277160 277165 277101 157274 24716 998)) (z:=(.st 192924 280392 192924 280390 280392 280302 159367 25011 1009)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 176800 178848 (k:=11) (s:=(.st 192924 280392 192924 280390 280392 280302 159367 25011 1009)) (z:=(.st 283645 283647 195186 283645 283647 283602 161278 25293 1018)) (by decide +kernel) rfl rfl)
    (leaf 178848 180896 (k:=11) (s:=(.st 283645 283647 195186 283645 283647 283602 161278 25293 1018)) (z:=(.st 197427 286888 197427 286880 286888 286836 163111 25584 1029)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 180896 182944 (k:=11) (s:=(.st 197427 286888 197427 286880 286888 286836 163111 25584 1029)) (z:=(.st 290150 290037 199641 290145 290150 290037 164723 25877 1045)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 182944 184992 (k:=11) (s:=(.st 290150 290037 199641 290145 290150 290037 164723 25877 1045)) (z:=(.st 293365 293391 201858 293365 293391 293304 166673 26169 1061)) (by decide +kernel) rfl rfl)
    (leaf 184992 187040 (k:=11) (s:=(.st 293365 293391 201858 293365 293391 293304 166673 26169 1061)) (z:=(.st 296680 296681 204096 296680 296681 296648 168506 26437 1070)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 187040 189088 (k:=11) (s:=(.st 296680 296681 204096 296680 296681 296648 168506 26437 1070)) (z:=(.st 299926 206322 206322 299940 299957 299926 170404 26719 1081)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 189088 191136 (k:=11) (s:=(.st 299926 206322 206322 299940 299957 299926 170404 26719 1081)) (z:=(.st 303204 172367 208578 303205 303191 303204 172367 26999 1093)) (by decide +kernel) rfl rfl)
    (leaf 191136 193184 (k:=11) (s:=(.st 303204 172367 208578 303205 303191 303204 172367 26999 1093)) (z:=(.st 174122 306465 210789 306465 306460 306372 174122 27295 1107)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 193184 195232 (k:=11) (s:=(.st 174122 306465 210789 306465 306460 306372 174122 27295 1107)) (z:=(.st 309720 309736 213018 309720 309736 309716 175708 27581 1120)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 195232 197280 (k:=11) (s:=(.st 309720 309736 213018 309720 309736 309716 175708 27581 1120)) (z:=(.st 312945 312963 215262 312945 312963 312961 177437 27880 1131)) (by decide +kernel) rfl rfl)
    (leaf 197280 199328 (k:=11) (s:=(.st 312945 312963 215262 312945 312963 312961 177437 27880 1131)) (z:=(.st 316173 2 217509 316175 316190 316173 179686 28163 1142)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 199328 199840 (k:=9) (s:=(.st 316173 2 217509 316175 316190 316173 179686 28163 1142)) (z:=(.st 218073 316990 218073 316990 316981 316943 180193 28239 1144)) (by decide +kernel) rfl rfl)
    (leaf 199840 199968 (k:=7) (s:=(.st 218073 316990 218073 316990 316981 316943 180193 28239 1144)) (z:=(.st 218214 317191 218214 317185 317191 317174 180349 28255 1145)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 199968 200000 (k:=5) (s:=(.st 218214 317191 218214 317185 317191 317174 180349 28255 1145)) (z:=(.st 317235 317247 218256 317235 317247 317218 180388 28258 1145)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 200000 202048 (k:=11) (s:=(.st 317235 317247 218256 317235 317247 317218 180388 28258 1145)) (z:=(.st 320470 320474 220488 320470 320474 320452 182156 28550 1161)) (by decide +kernel) rfl rfl)
    (leaf 202048 204096 (k:=11) (s:=(.st 320470 320474 220488 320470 320474 320452 182156 28550 1161)) (z:=(.st 323697 2 222699 323700 323701 323697 183976 28850 1175)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 204096 206144 (k:=11) (s:=(.st 323697 2 222699 323700 323701 323697 183976 28850 1175)) (z:=(.st 326960 326963 224946 326960 326963 326931 185588 29132 1196)) (by decide +kernel) rfl rfl)
    (leaf 206144 208192 (k:=11) (s:=(.st 326960 326963 224946 326960 326963 326931 185588 29132 1196)) (z:=(.st 330187 227166 227166 330225 330218 330187 187447 29423 1205)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 208192 210240 (k:=11) (s:=(.st 330187 227166 227166 330225 330218 330187 187447 29423 1205)) (z:=(.st 333470 333473 229407 333470 333473 333388 189137 29721 1215)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 210240 212288 (k:=11) (s:=(.st 333470 333473 229407 333470 333473 333388 189137 29721 1215)) (z:=(.st 336728 231657 231657 336710 336728 336677 190853 30013 1224)) (by decide +kernel) rfl rfl)
    (leaf 212288 214336 (k:=11) (s:=(.st 336728 231657 231657 336710 336728 336677 190853 30013 1224)) (z:=(.st 233892 339960 233892 339960 339955 339944 192634 30302 1239)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 214336 216384 (k:=11) (s:=(.st 233892 339960 233892 339960 339955 339944 192634 30302 1239)) (z:=(.st 2 236154 236154 343205 343203 343156 194272 30592 1253)) (by decide +kernel) rfl rfl)
    (leaf 216384 218432 (k:=11) (s:=(.st 2 236154 236154 343205 343203 343156 194272 30592 1253)) (z:=(.st 346495 2 238374 346495 346493 346467 196261 30870 1259)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 218432 220480 (k:=11) (s:=(.st 346495 2 238374 346495 346493 346467 196261 30870 1259)) (z:=(.st 349750 349762 240609 349750 349762 349679 198146 31155 1271)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 220480 222528 (k:=11) (s:=(.st 349750 349762 240609 349750 349762 349679 198146 31155 1271)) (z:=(.st 352996 352995 242808 352995 352996 352913 199901 31456 1285)) (by decide +kernel) rfl rfl)
    (leaf 222528 224576 (k:=11) (s:=(.st 352996 352995 242808 352995 352996 352913 199901 31456 1285)) (z:=(.st 356251 356246 245031 356250 356251 356246 201617 31747 1296)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 224576 226624 (k:=11) (s:=(.st 356251 356246 245031 356250 356251 356246 201617 31747 1296)) (z:=(.st 359515 359520 247242 359515 359520 359469 203606 32035 1304)) (by decide +kernel) rfl rfl)
    (leaf 226624 228672 (k:=11) (s:=(.st 359515 359520 247242 359515 359520 359469 203606 32035 1304)) (z:=(.st 249429 362736 249429 362730 362740 362736 205673 32335 1317)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 228672 230720 (k:=11) (s:=(.st 249429 362736 249429 362730 362740 362736 205673 32335 1317)) (z:=(.st 251682 365995 251682 365990 365995 365959 207532 32619 1327)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 230720 232768 (k:=11) (s:=(.st 251682 365995 251682 365990 365995 365959 207532 32619 1327)) (z:=(.st 2 253917 253917 369265 369285 369281 209248 32899 1338)) (by decide +kernel) rfl rfl)
    (leaf 232768 234816 (k:=11) (s:=(.st 2 253917 253917 369265 369285 369281 209248 32899 1338)) (z:=(.st 372570 372589 256098 372565 372589 372570 210964 33187 1349)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 234816 236864 (k:=11) (s:=(.st 372570 372589 256098 372565 372589 372570 210964 33187 1349)) (z:=(.st 258318 375855 258318 375855 375851 375848 212563 33470 1364)) (by decide +kernel) rfl rfl)
    (leaf 236864 238912 (k:=11) (s:=(.st 258318 375855 258318 375855 375851 375848 212563 33470 1364)) (z:=(.st 260571 379100 260571 379100 379106 379027 214474 33760 1376)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 238912 240960 (k:=11) (s:=(.st 260571 379100 260571 379100 379106 379027 214474 33760 1376)) (z:=(.st 382217 2 262809 382325 382340 382217 216541 34054 1386)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 240960 243008 (k:=11) (s:=(.st 382217 2 262809 382325 382340 382217 216541 34054 1386)) (z:=(.st 385588 385585 265038 385585 385588 385561 218387 34334 1398)) (by decide +kernel) rfl rfl)
    (leaf 243008 245056 (k:=11) (s:=(.st 385588 385585 265038 385585 385588 385561 218387 34334 1398)) (z:=(.st 267252 388885 267252 388870 388885 388883 220298 34611 1408)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 245056 247104 (k:=11) (s:=(.st 267252 388885 267252 388870 388885 388883 220298 34611 1408)) (z:=(.st 392160 222092 269466 392160 392161 392062 222092 34901 1418)) (by decide +kernel) rfl rfl)
    (leaf 247104 249152 (k:=11) (s:=(.st 392160 222092 269466 392160 392161 392062 222092 34901 1418)) (z:=(.st 395384 395400 271713 395400 395409 395384 223808 35192 1429)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 249152 251200 (k:=11) (s:=(.st 395384 395400 271713 395400 395409 395384 223808 35192 1429)) (z:=(.st 273957 398635 273957 398635 398636 398574 225784 35485 1438)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 251200 253248 (k:=11) (s:=(.st 273957 398635 273957 398635 398636 398574 225784 35485 1438)) (z:=(.st 401890 401898 276174 401890 401898 401885 227669 35773 1448)) (by decide +kernel) rfl rfl)
    (leaf 253248 255296 (k:=11) (s:=(.st 401890 401898 276174 401890 401898 401885 227669 35773 1448)) (z:=(.st 405160 278412 278412 405160 405153 405141 229463 36053 1463)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 255296 257344 (k:=11) (s:=(.st 405160 278412 278412 405160 405153 405141 229463 36053 1463)) (z:=(.st 408395 280656 280656 408395 408387 408364 231647 36341 1471)) (by decide +kernel) rfl rfl)
    (leaf 257344 259392 (k:=11) (s:=(.st 408395 280656 280656 408395 408387 408364 231647 36341 1471)) (z:=(.st 411645 2 282873 411645 411649 411609 233402 36634 1481)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 259392 261440 (k:=11) (s:=(.st 411645 2 282873 411645 411649 411609 233402 36634 1481)) (z:=(.st 285078 414930 285078 414930 414918 414887 235196 36917 1498)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 261440 263488 (k:=11) (s:=(.st 285078 414930 285078 414930 414918 414887 235196 36917 1498)) (z:=(.st 2 287289 287289 418160 418173 418121 237107 37213 1509)) (by decide +kernel) rfl rfl)
    (leaf 263488 265536 (k:=11) (s:=(.st 2 287289 287289 418160 418173 418121 237107 37213 1509)) (z:=(.st 421377 2 289539 421390 421400 421377 239161 37501 1519)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 265536 267584 (k:=11) (s:=(.st 421377 2 289539 421390 421400 421377 239161 37501 1519)) (z:=(.st 424660 424662 291798 424660 424662 424567 241124 37784 1526)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 267584 271680 (k:=12) (s:=(.st 424660 424662 291798 424660 424662 424567 241124 37784 1526)) (z:=(.st 431134 244439 296292 431120 431130 431134 244439 38373 1553)) (by decide +kernel) rfl rfl)
    (leaf 271680 275776 (k:=12) (s:=(.st 431134 244439 296292 431120 431130 431134 244439 38373 1553)) (z:=(.st 437595 437591 300732 437595 437591 437558 248417 38961 1576)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 275776 279872 (k:=12) (s:=(.st 437595 437591 300732 437595 437591 437558 248417 38961 1576)) (z:=(.st 444073 2 305199 444065 444073 444048 252031 39547 1604)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 279872 283968 (k:=12) (s:=(.st 444073 2 305199 444065 444073 444048 252031 39547 1604)) (z:=(.st 309642 450646 309642 450610 450646 450593 255463 40122 1624)) (by decide +kernel) rfl rfl)
    (leaf 283968 288064 (k:=12) (s:=(.st 309642 450646 309642 450610 450646 450593 255463 40122 1624)) (z:=(.st 314121 457120 314121 457120 457114 457039 259571 40689 1647)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 288064 292160 (k:=12) (s:=(.st 314121 457120 314121 457120 457114 457039 259571 40689 1647)) (z:=(.st 463585 463562 318597 463585 463596 463562 263276 41269 1673)) (by decide +kernel) rfl rfl)
    (leaf 292160 296256 (k:=12) (s:=(.st 463585 463562 318597 463585 463596 463562 263276 41269 1673)) (z:=(.st 323031 2 323031 470140 470155 470107 267137 41834 1692)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 296256 300352 (k:=12) (s:=(.st 323031 2 323031 470140 470155 470107 267137 41834 1692)) (z:=(.st 2 327468 327468 476675 476693 476674 270712 42408 1715)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 300352 304448 (k:=12) (s:=(.st 2 327468 327468 476675 476693 476674 270712 42408 1715)) (z:=(.st 331953 483215 331953 483215 483217 483142 274378 42982 1731)) (by decide +kernel) rfl rfl)
    (leaf 304448 308544 (k:=12) (s:=(.st 331953 483215 331953 483215 483217 483142 274378 42982 1731)) (z:=(.st 336408 489690 336408 489690 489678 489676 278447 43561 1752)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 308544 312640 (k:=12) (s:=(.st 336408 489690 336408 489690 489678 489676 278447 43561 1752)) (z:=(.st 340878 496235 340878 496235 496230 496177 282113 44127 1774)) (by decide +kernel) rfl rfl)
    (leaf 312640 316736 (k:=12) (s:=(.st 340878 496235 340878 496235 496230 496177 282113 44127 1774)) (z:=(.st 502725 502678 345348 502725 502726 502678 286052 44697 1799)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 316736 320832 (k:=12) (s:=(.st 502725 502678 345348 502725 502726 502678 286052 44697 1799)) (z:=(.st 349806 509210 349806 509210 509222 509212 289588 45277 1827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 320832 324928 (k:=12) (s:=(.st 349806 509210 349806 509210 509222 509212 289588 45277 1827)) (z:=(.st 515825 515837 354168 515825 515837 515779 293176 45844 1846)) (by decide +kernel) rfl rfl)
    (leaf 324928 329024 (k:=12) (s:=(.st 515825 515837 354168 515825 515837 515779 293176 45844 1846)) (z:=(.st 358671 2 358671 522335 522333 522302 296894 46412 1870)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 329024 333120 (k:=12) (s:=(.st 358671 2 358671 522335 522333 522302 296894 46412 1870)) (z:=(.st 2 528864 363117 528855 528864 528814 300638 46988 1891)) (by decide +kernel) rfl rfl)
    (leaf 333120 337216 (k:=12) (s:=(.st 2 528864 363117 528855 528864 528814 300638 46988 1891)) (z:=(.st 535300 535304 367611 535300 535304 535238 304538 47577 1913)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 337216 341312 (k:=12) (s:=(.st 535300 535304 367611 535300 535304 535238 304538 47577 1913)) (z:=(.st 2 372051 372051 541805 541821 541673 308243 48159 1939)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 341312 345408 (k:=12) (s:=(.st 2 372051 372051 541805 541821 541673 308243 48159 1939)) (z:=(.st 548305 548324 376452 548305 548324 548251 312104 48734 1967)) (by decide +kernel) rfl rfl)
    (leaf 345408 349504 (k:=12) (s:=(.st 548305 548324 376452 548305 548324 548251 312104 48734 1967)) (z:=(.st 554806 554805 380943 554805 554806 554763 315653 49313 1993)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 349504 353600 (k:=12) (s:=(.st 554806 554805 380943 554805 554806 554763 315653 49313 1993)) (z:=(.st 561297 561305 385452 561305 561302 561297 318851 49895 2017)) (by decide +kernel) rfl rfl)
    (leaf 353600 357696 (k:=12) (s:=(.st 561297 561305 385452 561305 561302 561297 318851 49895 2017)) (z:=(.st 567815 389931 389931 567815 567840 567831 322517 50457 2047)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 357696 361792 (k:=12) (s:=(.st 567815 389931 389931 567815 567840 567831 322517 50457 2047)) (z:=(.st 2 574330 394392 574330 574329 574321 326092 51040 2069)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 361792 365888 (k:=12) (s:=(.st 2 574330 394392 574330 574329 574321 326092 51040 2069)) (z:=(.st 398868 580865 398868 580865 580874 580866 329537 51607 2095)) (by decide +kernel) rfl rfl)
    (leaf 365888 369984 (k:=12) (s:=(.st 398868 580865 398868 580865 580874 580866 329537 51607 2095)) (z:=(.st 587398 587375 403338 587375 587398 587378 333086 52183 2119)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 369984 374080 (k:=12) (s:=(.st 587398 587375 403338 587375 587398 587378 333086 52183 2119)) (z:=(.st 2 407817 407817 593925 593929 593912 336739 52750 2139)) (by decide +kernel) rfl rfl)
    (leaf 374080 378176 (k:=12) (s:=(.st 2 407817 407817 593925 593929 593912 336739 52750 2139)) (z:=(.st 600470 600488 412212 600470 600488 600457 340301 53328 2162)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 378176 382272 (k:=12) (s:=(.st 600470 600488 412212 600470 600488 600457 340301 53328 2162)) (z:=(.st 606995 416643 416643 606995 607005 607002 344266 53899 2182)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 382272 386368 (k:=12) (s:=(.st 606995 416643 416643 606995 607005 607002 344266 53899 2182)) (z:=(.st 421074 613465 421074 613465 613480 613393 348218 54489 2208)) (by decide +kernel) rfl rfl)
    (leaf 386368 390464 (k:=12) (s:=(.st 421074 613465 421074 613465 613480 613393 348218 54489 2208)) (z:=(.st 352196 425532 425532 619950 619962 619960 352196 55063 2228)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 390464 394560 (k:=12) (s:=(.st 352196 425532 425532 619950 619962 619960 352196 55063 2228)) (z:=(.st 430011 626470 430011 626470 626465 626417 355862 55640 2250)) (by decide +kernel) rfl rfl)
    (leaf 394560 398656 (k:=12) (s:=(.st 430011 626470 430011 626470 626465 626417 355862 55640 2250)) (z:=(.st 434493 2 434493 633005 633024 632984 359437 56201 2273)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 398656 402752 (k:=12) (s:=(.st 434493 2 434493 633005 633024 632984 359437 56201 2273)) (z:=(.st 639527 438957 438957 639525 639527 639463 363389 56770 2295)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 402752 406848 (k:=12) (s:=(.st 639527 438957 438957 639525 639527 639463 363389 56770 2295)) (z:=(.st 645990 645988 443463 645990 645988 645986 367016 57352 2321)) (by decide +kernel) rfl rfl)
    (leaf 406848 410944 (k:=12) (s:=(.st 645990 645988 443463 645990 645988 645986 367016 57352 2321)) (z:=(.st 652515 652454 447933 652515 652512 652454 370474 57931 2343)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 410944 415040 (k:=12) (s:=(.st 652515 652454 447933 652515 652512 652454 370474 57931 2343)) (z:=(.st 659025 659036 452367 659025 659036 659021 374153 58513 2362)) (by decide +kernel) rfl rfl)
    (leaf 415040 419136 (k:=12) (s:=(.st 659025 659036 452367 659025 659036 659021 374153 58513 2362)) (z:=(.st 456801 2 456801 665565 665567 665544 378001 59083 2382)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 419136 423232 (k:=12) (s:=(.st 456801 2 456801 665565 665567 665544 378001 59083 2382)) (z:=(.st 2 672095 461271 672095 672098 672023 381407 59665 2401)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 423232 427328 (k:=12) (s:=(.st 2 672095 461271 672095 672098 672023 381407 59665 2401)) (z:=(.st 678635 678650 465702 678635 678650 678612 385333 60227 2423)) (by decide +kernel) rfl rfl)
    (leaf 427328 431424 (k:=12) (s:=(.st 678635 678650 465702 678635 678650 678612 385333 60227 2423)) (z:=(.st 470166 685167 470166 685165 685167 685157 389012 60797 2446)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 431424 435520 (k:=12) (s:=(.st 470166 685167 470166 685165 685167 685157 389012 60797 2446)) (z:=(.st 474627 691690 474627 691690 691684 691669 392639 61369 2467)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 435520 439616 (k:=12) (s:=(.st 474627 691690 474627 691690 691684 691669 392639 61369 2467)) (z:=(.st 698155 698148 479103 698155 698166 698148 396383 61962 2485)) (by decide +kernel) rfl rfl)
    (leaf 439616 443712 (k:=12) (s:=(.st 698155 698148 479103 698155 698166 698148 396383 61962 2485)) (z:=(.st 483543 2 483543 704675 704690 704649 399737 62549 2507)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 443712 447808 (k:=12) (s:=(.st 483543 2 483543 704675 704690 704649 399737 62549 2507)) (z:=(.st 711180 711193 488031 711180 711193 711062 403442 63136 2525)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 447808 451904 (k:=12) (s:=(.st 711180 711193 488031 711180 711193 711062 403442 63136 2525)) (z:=(.st 492519 2 492519 717660 717675 717673 407186 63704 2549)) (by decide +kernel) rfl rfl)
    (leaf 451904 456000 (k:=12) (s:=(.st 492519 2 492519 717660 717675 717673 407186 63704 2549)) (z:=(.st 724199 2 496938 724195 724199 724174 410891 64288 2568)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 456000 460096 (k:=12) (s:=(.st 724199 2 496938 724195 724199 724174 410891 64288 2568)) (z:=(.st 730680 730681 501384 730680 730681 730631 414518 64883 2589)) (by decide +kernel) rfl rfl)
    (leaf 460096 464192 (k:=12) (s:=(.st 730680 730681 501384 730680 730681 730631 414518 64883 2589)) (z:=(.st 2 505884 505884 737095 737100 737033 418249 65485 2613)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 464192 468288 (k:=12) (s:=(.st 2 505884 505884 737095 737100 737033 418249 65485 2613)) (z:=(.st 743610 743578 510306 743605 743610 743578 421954 66063 2637)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 468288 472384 (k:=12) (s:=(.st 743610 743578 510306 743605 743610 743578 421954 66063 2637)) (z:=(.st 750165 750176 514743 750165 750176 750123 425386 66639 2657)) (by decide +kernel) rfl rfl)
    (leaf 472384 476480 (k:=12) (s:=(.st 750165 750176 514743 750165 750176 750123 425386 66639 2657)) (z:=(.st 2 756695 519201 756695 756700 756668 428779 67213 2684)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 476480 480576 (k:=12) (s:=(.st 2 756695 519201 756695 756700 756668 428779 67213 2684)) (z:=(.st 763158 763238 523662 763230 763238 763158 432484 67783 2707)) (by decide +kernel) rfl rfl)
    (leaf 480576 484672 (k:=12) (s:=(.st 763158 763238 523662 763230 763238 763158 432484 67783 2707)) (z:=(.st 769681 2 528102 769710 769727 769681 436319 68368 2727)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 484672 488768 (k:=12) (s:=(.st 769681 2 528102 769710 769727 769681 436319 68368 2727)) (z:=(.st 776235 2 532536 776235 776230 776237 439478 68963 2750)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 488768 492864 (k:=12) (s:=(.st 776235 2 532536 776235 776230 776237 439478 68963 2750)) (z:=(.st 536982 782720 536982 782720 782726 782672 443248 69554 2769)) (by decide +kernel) rfl rfl)
    (leaf 492864 496960 (k:=12) (s:=(.st 536982 782720 536982 782720 782726 782672 443248 69554 2769)) (z:=(.st 541473 2 541473 789155 789152 789151 446641 70160 2795)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 496960 499008 (k:=11) (s:=(.st 541473 2 541473 789155 789152 789151 446641 70160 2795)) (z:=(.st 2 792407 543699 792405 792407 792363 448279 70455 2809)) (by decide +kernel) rfl rfl)
    (leaf 499008 499520 (k:=9) (s:=(.st 2 792407 543699 792405 792407 792363 448279 70455 2809)) (z:=(.st 793232 544266 544266 793230 793240 793232 448604 70521 2812)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 499520 499776 (k:=8) (s:=(.st 793232 544266 544266 793230 793240 793232 448604 70521 2812)) (z:=(.st 793640 793639 544557 793640 793639 793573 448838 70560 2812)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 499776 499904 (k:=7) (s:=(.st 793640 793639 544557 793640 793639 793573 448838 70560 2812)) (z:=(.st 544704 793840 544704 793840 793835 793804 448981 70577 2813)) (by decide +kernel) rfl rfl)
    (leaf 499904 499968 (k:=6) (s:=(.st 544704 793840 544704 793840 793835 793804 448981 70577 2813)) (z:=(.st 793935 793940 544776 793935 793940 793892 449033 70587 2813)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 499968 500000 (k:=5) (s:=(.st 793935 793940 544776 793935 793940 793892 449033 70587 2813)) (z:=(.st 793990 544818 544818 793990 793989 793914 449072 70591 2813)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 500000 504096 (k:=12) (s:=(.st 793990 544818 544818 793990 793989 793914 449072 70591 2813)) (z:=(.st 549267 800510 549267 800510 800520 800503 452387 71172 2835)) (by decide +kernel) rfl rfl)
    (leaf 504096 508192 (k:=12) (s:=(.st 549267 800510 549267 800510 800520 800503 452387 71172 2835)) (z:=(.st 807009 806949 553743 807010 807009 806949 456157 71750 2860)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 508192 512288 (k:=12) (s:=(.st 807009 806949 553743 807010 807009 806949 456157 71750 2860)) (z:=(.st 558189 2 558189 813445 813442 813439 459667 72352 2892)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 512288 516384 (k:=12) (s:=(.st 558189 2 558189 813445 813442 813439 459667 72352 2892)) (z:=(.st 819924 819841 562659 819900 819924 819841 463567 72938 2917)) (by decide +kernel) rfl rfl)
    (leaf 516384 520480 (k:=12) (s:=(.st 819924 819841 562659 819900 819924 819841 463567 72938 2917)) (z:=(.st 826385 567114 567114 826385 826378 826309 467207 73526 2944)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 520480 524576 (k:=12) (s:=(.st 826385 567114 567114 826385 826378 826309 467207 73526 2944)) (z:=(.st 832870 832881 571596 832870 832881 832821 470938 74107 2963)) (by decide +kernel) rfl rfl)
    (leaf 524576 528672 (k:=12) (s:=(.st 832870 832881 571596 832870 832881 832821 470938 74107 2963)) (z:=(.st 576063 839385 576063 839385 839384 839344 474721 74681 2983)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 528672 532768 (k:=12) (s:=(.st 576063 839385 576063 839385 839384 839344 474721 74681 2983)) (z:=(.st 845922 845925 580476 845925 845922 845856 478634 75256 3002)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 532768 540960 (k:=13) (s:=(.st 845922 845925 580476 845925 845922 845856 478634 75256 3002)) (z:=(.st 858865 589404 589404 858865 858851 858847 485732 76433 3056)) (by decide +kernel) rfl rfl)
    (leaf 540960 549152 (k:=13) (s:=(.st 858865 589404 589404 858865 858851 858847 485732 76433 3056)) (z:=(.st 871878 871684 598341 871870 871878 871684 493051 77601 3101)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 549152 557344 (k:=13) (s:=(.st 871878 871684 598341 871870 871878 871684 493051 77601 3101)) (z:=(.st 884873 607323 607323 884870 884863 884873 500123 78751 3144)) (by decide +kernel) rfl rfl)
    (leaf 557344 565536 (k:=13) (s:=(.st 884873 607323 607323 884870 884863 884873 500123 78751 3144)) (z:=(.st 897860 616236 616236 897860 897869 897842 507481 79919 3190)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 565536 573728 (k:=13) (s:=(.st 897860 616236 616236 897860 897869 897842 507481 79919 3190)) (z:=(.st 910910 1 625179 910910 910903 910888 514813 81058 3236)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 573728 581920 (k:=13) (s:=(.st 910910 1 625179 910910 910903 910888 514813 81058 3236)) (z:=(.st 923935 2 634071 923935 923930 923901 522223 82209 3289)) (by decide +kernel) rfl rfl)
    (leaf 581920 590112 (k:=13) (s:=(.st 923935 2 634071 923935 923930 923901 522223 82209 3289)) (z:=(.st 936738 936905 643059 936905 936908 936738 529399 83378 3334)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 590112 598304 (k:=13) (s:=(.st 936738 936905 643059 936905 936908 936738 529399 83378 3334)) (z:=(.st 949815 949773 651999 949815 949816 949773 536744 84562 3382)) (by decide +kernel) rfl rfl)
    (leaf 598304 606496 (k:=13) (s:=(.st 949815 949773 651999 949815 949816 949773 536744 84562 3382)) (z:=(.st 962735 2 660987 962735 962745 962698 544414 85734 3420)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 606496 614688 (k:=13) (s:=(.st 962735 2 660987 962735 962745 962698 544414 85734 3420)) (z:=(.st 975815 669903 669903 975815 975828 975799 551486 86879 3462)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 614688 622880 (k:=13) (s:=(.st 975815 669903 669903 975815 975828 975799 551486 86879 3462)) (z:=(.st 1 988850 678771 988850 988848 988823 558818 88038 3510)) (by decide +kernel) rfl rfl)
    (leaf 622880 631072 (k:=13) (s:=(.st 1 988850 678771 988850 988848 988823 558818 88038 3510)) (z:=(.st 2 1001861 687717 1001865 1001861 1001836 565877 89192 3563)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 631072 639264 (k:=13) (s:=(.st 2 1001861 687717 1001865 1001861 1001836 565877 89192 3563)) (z:=(.st 2 696693 696693 1014935 1014944 1014926 573092 90313 3612)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 639264 647456 (k:=13) (s:=(.st 2 696693 696693 1014935 1014944 1014926 573092 90313 3612)) (z:=(.st 1027972 1028005 705624 1028005 1028013 1027972 580177 91455 3659)) (by decide +kernel) rfl rfl)
    (leaf 647456 655648 (k:=13) (s:=(.st 1027972 1028005 705624 1028005 1028013 1027972 580177 91455 3659)) (z:=(.st 1040977 2 714612 1040965 1040977 1040919 587353 92615 3714)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 655648 663840 (k:=13) (s:=(.st 1040977 2 714612 1040965 1040977 1040919 587353 92615 3714)) (z:=(.st 1054005 2 723522 1054005 1053997 1053987 594802 93766 3756)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 663840 672032 (k:=13) (s:=(.st 1054005 2 723522 1054005 1053997 1053987 594802 93766 3756)) (z:=(.st 1067087 732429 732429 1067085 1067087 1067033 601757 94916 3799)) (by decide +kernel) rfl rfl)
    (leaf 672032 680224 (k:=13) (s:=(.st 1067087 732429 732429 1067085 1067087 1067033 601757 94916 3799)) (z:=(.st 1080128 741339 741339 1080125 1080128 1080024 609271 96069 3836)) (by decide +kernel) rfl rfl)))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 680224 688416 (k:=13) (s:=(.st 1080128 741339 741339 1080125 1080128 1080024 609271 96069 3836)) (z:=(.st 1093200 1093197 750216 1093200 1093197 1093202 616174 97220 3885)) (by decide +kernel) rfl rfl)
    (leaf 688416 696608 (k:=13) (s:=(.st 1093200 1093197 750216 1093200 1093197 1093202 616174 97220 3885)) (z:=(.st 1106165 1106168 759162 1106165 1106168 1106127 623584 98390 3927)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 696608 704800 (k:=13) (s:=(.st 1106165 1106168 759162 1106165 1106168 1106127 623584 98390 3927)) (z:=(.st 1119209 2 768066 1119185 1119209 1119173 631228 99534 3975)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 704800 712992 (k:=13) (s:=(.st 1119209 2 768066 1119185 1119209 1119173 631228 99534 3975)) (z:=(.st 1132243 777039 777039 1132230 1132243 1132219 638014 100682 4024)) (by decide +kernel) rfl rfl)
    (leaf 712992 721184 (k:=13) (s:=(.st 1132243 777039 777039 1132230 1132243 1132219 638014 100682 4024)) (z:=(.st 645658 1145265 785949 1145265 1145270 1145232 645658 101811 4085)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 721184 729376 (k:=13) (s:=(.st 645658 1145265 785949 1145265 1145270 1145232 645658 101811 4085)) (z:=(.st 1158201 2 794868 1158240 1158241 1158201 652808 102989 4132)) (by decide +kernel) rfl rfl)
    (leaf 729376 737568 (k:=13) (s:=(.st 1158201 2 794868 1158240 1158241 1158201 652808 102989 4132)) (z:=(.st 803799 2 803799 1171255 1171254 1171258 659776 104148 4182)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 737568 745760 (k:=13) (s:=(.st 803799 2 803799 1171255 1171254 1171258 659776 104148 4182)) (z:=(.st 1184245 812718 812718 1184245 1184246 1184227 667433 105311 4223)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 745760 753952 (k:=13) (s:=(.st 1184245 812718 812718 1184245 1184246 1184227 667433 105311 4223)) (z:=(.st 1197294 1197284 821619 1197290 1197294 1197284 674921 106454 4267)) (by decide +kernel) rfl rfl)
    (leaf 753952 762144 (k:=13) (s:=(.st 1197294 1197284 821619 1197290 1197294 1197284 674921 106454 4267)) (z:=(.st 2 830616 830616 1210290 1210307 1210319 681889 107605 4318)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 762144 770336 (k:=13) (s:=(.st 2 830616 830616 1210290 1210307 1210319 681889 107605 4318)) (z:=(.st 1223292 1223189 839577 1223280 1223292 1223189 689078 108767 4368)) (by decide +kernel) rfl rfl)
    (leaf 770336 778528 (k:=13) (s:=(.st 1223292 1223189 839577 1223280 1223292 1223189 689078 108767 4368)) (z:=(.st 1236396 1236367 848466 1236380 1236396 1236367 695929 109913 4410)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 778528 786720 (k:=13) (s:=(.st 1236396 1236367 848466 1236380 1236396 1236367 695929 109913 4410)) (z:=(.st 857457 1249300 857457 1249300 1249297 1249259 702949 111100 4463)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 786720 794912 (k:=13) (s:=(.st 857457 1249300 857457 1249300 1249297 1249259 702949 111100 4463)) (z:=(.st 1262282 866394 866394 1262270 1262282 1262228 709969 112278 4507)) (by decide +kernel) rfl rfl)
    (leaf 794912 803104 (k:=13) (s:=(.st 1262282 866394 866394 1262270 1262282 1262228 709969 112278 4507)) (z:=(.st 1275288 717197 875283 1275285 1275288 1275263 717197 113439 4557)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 803104 811296 (k:=13) (s:=(.st 1275288 717197 875283 1275285 1275288 1275263 717197 113439 4557)) (z:=(.st 1288240 1288266 884238 1288240 1288266 1288232 724373 114614 4601)) (by decide +kernel) rfl rfl)
    (leaf 811296 819488 (k:=13) (s:=(.st 1288240 1288266 884238 1288240 1288266 1288232 724373 114614 4601)) (z:=(.st 1301293 893133 893133 1301290 1301293 1301278 731887 115763 4646)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 819488 827680 (k:=13) (s:=(.st 1301293 893133 893133 1301290 1301293 1301278 731887 115763 4646)) (z:=(.st 2 902016 902016 1314310 1314313 1314291 739258 116923 4693)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 827680 835872 (k:=13) (s:=(.st 2 902016 902016 1314310 1314313 1314291 739258 116923 4693)) (z:=(.st 1327340 1327337 910941 1327335 1327340 1327337 746668 118072 4739)) (by decide +kernel) rfl rfl)
    (leaf 835872 844064 (k:=13) (s:=(.st 1327340 1327337 910941 1327335 1327340 1327337 746668 118072 4739)) (z:=(.st 919812 1340420 919812 1340420 1340423 1340383 754052 119215 4781)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 844064 852256 (k:=13) (s:=(.st 919812 1340420 919812 1340420 1340423 1340383 754052 119215 4781)) (z:=(.st 1353408 1353396 928701 1353390 1353408 1353396 761644 120389 4822)) (by decide +kernel) rfl rfl)
    (leaf 852256 860448 (k:=13) (s:=(.st 1353408 1353396 928701 1353390 1353408 1353396 761644 120389 4822)) (z:=(.st 1366425 2 937617 1366425 1366428 1366376 769327 121532 4866)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 860448 868640 (k:=13) (s:=(.st 1366425 2 937617 1366425 1366428 1366376 769327 121532 4866)) (z:=(.st 946557 2 946557 1379410 1379413 1379356 776659 122700 4911)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 868640 876832 (k:=13) (s:=(.st 946557 2 946557 1379410 1379413 1379356 776659 122700 4911)) (z:=(.st 955536 1392447 955536 1392425 1392447 1392424 783562 123850 4955)) (by decide +kernel) rfl rfl)
    (leaf 876832 885024 (k:=13) (s:=(.st 955536 1392447 955536 1392425 1392447 1392424 783562 123850 4955)) (z:=(.st 964452 1405400 964452 1405400 1405397 1405404 791141 125012 5006)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 885024 893216 (k:=13) (s:=(.st 964452 1405400 964452 1405400 1405397 1405404 791141 125012 5006)) (z:=(.st 1418382 1418362 973347 1418370 1418382 1418362 798382 126182 5062)) (by decide +kernel) rfl rfl)
    (leaf 893216 901408 (k:=13) (s:=(.st 1418382 1418362 973347 1418370 1418382 1418362 798382 126182 5062)) (z:=(.st 1431380 1431381 982266 1431380 1431381 1431331 805597 127351 5108)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 901408 909600 (k:=13) (s:=(.st 1431380 1431381 982266 1431380 1431381 1431331 805597 127351 5108)) (z:=(.st 812747 2 991146 1444375 1444380 1444377 812747 128520 5159)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 909600 917792 (k:=13) (s:=(.st 812747 2 991146 1444375 1444380 1444377 812747 128520 5159)) (z:=(.st 1457421 1457420 1000053 1457420 1457421 1457368 819611 129691 5198)) (by decide +kernel) rfl rfl)
    (leaf 917792 925984 (k:=13) (s:=(.st 1457421 1457420 1000053 1457420 1457421 1457368 819611 129691 5198)) (z:=(.st 2 1470497 1008927 1470495 1470497 1470458 826774 130847 5238)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 925984 934176 (k:=13) (s:=(.st 2 1470497 1008927 1470495 1470497 1470458 826774 130847 5238)) (z:=(.st 2 1483570 1017816 1483570 1483587 1483449 834067 131996 5276)) (by decide +kernel) rfl rfl)
    (leaf 934176 942368 (k:=13) (s:=(.st 2 1483570 1017816 1483570 1483587 1483449 834067 131996 5276)) (z:=(.st 1496663 1026744 1026744 1496660 1496663 1496594 841373 133121 5326)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 942368 950560 (k:=13) (s:=(.st 1496663 1026744 1026744 1496660 1496663 1496594 841373 133121 5326)) (z:=(.st 1035654 1509618 1035654 1509655 1509648 1509618 848653 134283 5375)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 950560 958752 (k:=13) (s:=(.st 1035654 1509618 1035654 1509655 1509648 1509618 848653 134283 5375)) (z:=(.st 1522720 1522724 1044594 1522720 1522724 1522708 856063 135417 5418)) (by decide +kernel) rfl rfl)
    (leaf 958752 966944 (k:=13) (s:=(.st 1522720 1522724 1044594 1522720 1522724 1522708 856063 135417 5418)) (z:=(.st 2 1053537 1053537 1535720 1535730 1535677 863486 136565 5471)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 966944 975136 (k:=13) (s:=(.st 2 1053537 1053537 1535720 1535730 1535677 863486 136565 5471)) (z:=(.st 2 1062426 1062426 1548710 1548715 1548712 871078 137732 5512)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 975136 983328 (k:=13) (s:=(.st 2 1062426 1062426 1548710 1548715 1548712 871078 137732 5512)) (z:=(.st 1561703 1071402 1071402 1561700 1561693 1561703 878293 138881 5565)) (by decide +kernel) rfl rfl)
    (leaf 983328 991520 (k:=13) (s:=(.st 1561703 1071402 1071402 1561700 1561693 1561703 878293 138881 5565)) (z:=(.st 1574639 1080318 1080318 1574655 1574678 1574639 885898 140054 5609)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 991520 999712 (k:=13) (s:=(.st 1574639 1080318 1080318 1574655 1574678 1574639 885898 140054 5609)) (z:=(.st 1587691 1587674 1089321 1587690 1587691 1587674 892567 141210 5656)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 999712 999968 (k:=8) (s:=(.st 1587691 1587674 1089321 1587690 1587691 1587674 892567 141210 5656)) (z:=(.st 1588111 1588114 1089597 1588110 1588111 1588114 892853 141239 5657)) (by decide +kernel) rfl rfl)
    (leaf 999968 1000000 (k:=5) (s:=(.st 1588111 1588114 1089597 1588110 1588111 1588114 892853 141239 5657)) (z:=(.st 1089639 2 1089639 1588155 1588153 1588147 892879 141245 5657)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 1000000 1008192 (k:=13) (s:=(.st 1089639 2 1089639 1588155 1588153 1588147 892879 141245 5657)) (z:=(.st 1601259 1601270 1098549 1601270 1601264 1601259 900302 142366 5699)) (by decide +kernel) rfl rfl)
    (leaf 1008192 1016384 (k:=13) (s:=(.st 1601259 1601270 1098549 1601270 1601264 1601259 900302 142366 5699)) (z:=(.st 1107483 2 1107483 1614225 1614242 1614217 907868 143530 5748)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1016384 1024576 (k:=13) (s:=(.st 1107483 2 1107483 1614225 1614242 1614217 907868 143530 5748)) (z:=(.st 1627339 1627329 1116372 1627320 1627339 1627329 914966 144674 5788)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1024576 1032768 (k:=13) (s:=(.st 1627339 1627329 1116372 1627320 1627339 1627329 914966 144674 5788)) (z:=(.st 1640364 1640385 1125261 1640385 1640380 1640364 921869 145835 5836)) (by decide +kernel) rfl rfl)
    (leaf 1032768 1040960 (k:=13) (s:=(.st 1640364 1640385 1125261 1640385 1640380 1640364 921869 145835 5836)) (z:=(.st 1134213 1653445 1134213 1653445 1653449 1653432 929344 146967 5877)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1040960 1049152 (k:=13) (s:=(.st 1134213 1653445 1134213 1653445 1653449 1653432 929344 146967 5877)) (z:=(.st 1143201 1666470 1143201 1666470 1666469 1666412 936728 148102 5928)) (by decide +kernel) rfl rfl)
    (leaf 1049152 1057344 (k:=13) (s:=(.st 1143201 1666470 1143201 1666470 1666469 1666412 936728 148102 5928)) (z:=(.st 1679436 1679465 1152099 1679465 1679461 1679436 943982 149270 5975)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1057344 1065536 (k:=13) (s:=(.st 1679436 1679465 1152099 1679465 1679461 1679436 943982 149270 5975)) (z:=(.st 1692440 1692446 1161087 1692440 1692446 1692416 951418 150424 6021)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1065536 1081920 (k:=14) (s:=(.st 1692440 1692446 1161087 1692440 1692446 1692416 951418 150424 6021)) (z:=(.st 1718315 1718318 1179006 1718315 1718318 1718277 966446 152765 6115)) (by decide +kernel) rfl rfl)
    (leaf 1081920 1098304 (k:=14) (s:=(.st 1718315 1718318 1179006 1718315 1718318 1718277 966446 152765 6115)) (z:=(.st 1196754 1744480 1196754 1744480 1744470 1744457 981487 155046 6196)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 1098304 1114688 (k:=14) (s:=(.st 1196754 1744480 1196754 1744480 1744470 1744457 981487 155046 6196)) (z:=(.st 1214706 1770550 1214706 1770550 1770559 1770549 996164 157322 6282)) (by decide +kernel) rfl rfl)
    (leaf 1114688 1131072 (k:=14) (s:=(.st 1214706 1770550 1214706 1770550 1770559 1770549 996164 157322 6282)) (z:=(.st 1232592 1796543 1232592 1796495 1796543 1796443 1011608 159622 6382)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1131072 1147456 (k:=14) (s:=(.st 1232592 1796543 1232592 1796495 1796543 1796443 1011608 159622 6382)) (z:=(.st 1822469 1250472 1250472 1822470 1822478 1822469 1026688 161934 6476)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1147456 1163840 (k:=14) (s:=(.st 1822469 1250472 1250472 1822470 1822478 1822469 1026688 161934 6476)) (z:=(.st 1848469 2 1268307 1848440 1848469 1848407 1041482 164260 6573)) (by decide +kernel) rfl rfl)
    (leaf 1163840 1180224 (k:=14) (s:=(.st 1848469 2 1268307 1848440 1848469 1848407 1041482 164260 6573)) (z:=(.st 1286157 1874495 1286157 1874495 1874488 1874466 1055548 166588 6662)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1180224 1196608 (k:=14) (s:=(.st 1286157 1874495 1286157 1874495 1874488 1874466 1055548 166588 6662)) (z:=(.st 2 1304088 1304088 1900520 1900521 1900481 1069757 168892 6759)) (by decide +kernel) rfl rfl)
    (leaf 1196608 1212992 (k:=14) (s:=(.st 2 1304088 1304088 1900520 1900521 1900481 1069757 168892 6759)) (z:=(.st 1926610 1926573 1321926 1926600 1926610 1926573 1083706 171204 6854)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1212992 1229376 (k:=14) (s:=(.st 1926610 1926573 1321926 1926600 1926610 1926573 1083706 171204 6854)) (z:=(.st 1339731 1952620 1339731 1952620 1952615 1952522 1098851 173519 6946)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1229376 1245760 (k:=14) (s:=(.st 1339731 1952620 1339731 1952620 1952615 1952522 1098851 173519 6946)) (z:=(.st 2 1978690 1357563 1978690 1978683 1978669 1113242 175820 7041)) (by decide +kernel) rfl rfl)
    (leaf 1245760 1262144 (k:=14) (s:=(.st 2 1978690 1357563 1978690 1978683 1978669 1113242 175820 7041)) (z:=(.st 2004716 2004705 1375443 2004705 2004716 2004684 1127347 178142 7136)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 1262144 1278528 (k:=14) (s:=(.st 2004716 2004705 1375443 2004705 2004716 2004684 1127347 178142 7136)) (z:=(.st 1393386 2030760 1393386 2030760 2030756 2030688 1141166 180449 7235)) (by decide +kernel) rfl rfl)
    (leaf 1278528 1294912 (k:=14) (s:=(.st 1393386 2030760 1393386 2030760 2030756 2030688 1141166 180449 7235)) (z:=(.st 1411134 2056838 1411134 2056840 2056838 2056791 1155817 182748 7338)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1294912 1311296 (k:=14) (s:=(.st 1411134 2056838 1411134 2056840 2056838 2056791 1155817 182748 7338)) (z:=(.st 1428996 2082855 1428996 2082855 2082850 2082828 1170754 185062 7422)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1311296 1327680 (k:=14) (s:=(.st 1428996 2082855 1428996 2082855 2082850 2082828 1170754 185062 7422)) (z:=(.st 1446807 2 1446807 2108885 2108890 2108832 1185314 187383 7514)) (by decide +kernel) rfl rfl)
    (leaf 1327680 1344064 (k:=14) (s:=(.st 1446807 2 1446807 2108885 2108890 2108832 1185314 187383 7514)) (z:=(.st 1464642 2134910 1464642 2134910 2134909 2134869 1200082 189694 7610)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1344064 1360448 (k:=14) (s:=(.st 1464642 2134910 1464642 2134910 2134909 2134869 1200082 189694 7610)) (z:=(.st 1482489 2 1482489 2160880 2160893 2160862 1214902 192022 7699)) (by decide +kernel) rfl rfl)
    (leaf 1360448 1376832 (k:=14) (s:=(.st 1482489 2 1482489 2160880 2160893 2160862 1214902 192022 7699)) (z:=(.st 1500441 2 1500441 2186930 2186940 2186822 1229449 194318 7787)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1376832 1393216 (k:=14) (s:=(.st 1500441 2 1500441 2186930 2186940 2186822 1229449 194318 7787)) (z:=(.st 1518366 2212850 1518366 2212850 2212847 2212804 1244906 196635 7870)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1393216 1409600 (k:=14) (s:=(.st 1518366 2212850 1518366 2212850 2212847 2212804 1244906 196635 7870)) (z:=(.st 2238950 1536156 1536156 2238945 2238950 2238797 1259011 198949 7971)) (by decide +kernel) rfl rfl)
    (leaf 1409600 1425984 (k:=14) (s:=(.st 2238950 1536156 1536156 2238945 2238950 2238797 1259011 198949 7971)) (z:=(.st 2265011 1554066 1554066 2265010 2265011 2264977 1272778 201244 8074)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 1425984 1442368 (k:=14) (s:=(.st 2265011 1554066 1554066 2265010 2265011 2264977 1272778 201244 8074)) (z:=(.st 2291023 2291005 1571904 2291005 2291023 2291014 1287247 203561 8177)) (by decide +kernel) rfl rfl)
    (leaf 1442368 1458752 (k:=14) (s:=(.st 2291023 2291005 1571904 2291005 2291023 2291014 1287247 203561 8177)) (z:=(.st 2317073 1589739 1589739 2317070 2317063 2317073 1301521 205876 8270)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1458752 1475136 (k:=14) (s:=(.st 2317073 1589739 1589739 2317070 2317063 2317073 1301521 205876 8270)) (z:=(.st 2343130 2343124 1607454 2343130 2343124 2343121 1315327 208218 8375)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1475136 1491520 (k:=14) (s:=(.st 2343130 2343124 1607454 2343130 2343124 2343121 1315327 208218 8375)) (z:=(.st 2369240 1625298 1625298 2369240 2369241 2369224 1329497 210499 8484)) (by decide +kernel) rfl rfl)
    (leaf 1491520 1507904 (k:=14) (s:=(.st 2369240 1625298 1625298 2369240 2369241 2369224 1329497 210499 8484)) (z:=(.st 2395253 1643184 1643184 2395245 2395253 2395250 1343849 212818 8576)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1507904 1524288 (k:=14) (s:=(.st 2395253 1643184 1643184 2395245 2395253 2395250 1343849 212818 8576)) (z:=(.st 2 1661013 1661013 2421260 2421265 2421254 1358773 215132 8667)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1524288 1540672 (k:=14) (s:=(.st 2 1661013 1661013 2421260 2421265 2421254 1358773 215132 8667)) (z:=(.st 2 1678827 1678827 2447285 2447291 2447258 1373723 217444 8761)) (by decide +kernel) rfl rfl)
    (leaf 1540672 1557056 (k:=14) (s:=(.st 2 1678827 1678827 2447285 2447291 2447258 1373723 217444 8761)) (z:=(.st 2473365 2473361 1696647 2473365 2473366 2473361 1388153 219748 8855)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 1557056 1573440 (k:=14) (s:=(.st 2473365 2473361 1696647 2473365 2473366 2473361 1388153 219748 8855)) (z:=(.st 1402414 1 1714542 2499405 2499420 2499376 1402414 222056 8947)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1573440 1589824 (k:=14) (s:=(.st 1402414 1 1714542 2499405 2499420 2499376 1402414 222056 8947)) (z:=(.st 1732404 2525446 1732404 2525440 2525446 2525413 1417468 224352 9037)) (by decide +kernel) rfl rfl)
    (leaf 1589824 1606208 (k:=14) (s:=(.st 1732404 2525446 1732404 2525440 2525446 2525413 1417468 224352 9037)) (z:=(.st 2551390 2551402 1750293 2551390 2551402 2551373 1432028 226687 9131)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 1606208 1622592 (k:=14) (s:=(.st 2551390 2551402 1750293 2551390 2551402 2551373 1432028 226687 9131)) (z:=(.st 2577400 1768251 1768251 2577395 2577400 2577377 1446952 228969 9230)) (by decide +kernel) rfl rfl)
    (leaf 1622592 1638976 (k:=14) (s:=(.st 2577400 1768251 1768251 2577395 2577400 2577377 1446952 228969 9230)) (z:=(.st 2603445 2603447 1786119 2603445 2603447 2603403 1461616 231268 9324)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1638976 1655360 (k:=14) (s:=(.st 2603445 2603447 1786119 2603445 2603447 2603403 1461616 231268 9324)) (z:=(.st 1803972 2629417 1803972 2629420 2629417 2629407 1476098 233596 9424)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1655360 1671744 (k:=14) (s:=(.st 1803972 2629417 1803972 2629420 2629417 2629407 1476098 233596 9424)) (z:=(.st 2655405 2655401 1821846 2655405 2655401 2655389 1490593 235919 9520)) (by decide +kernel) rfl rfl)
    (leaf 1671744 1688128 (k:=14) (s:=(.st 2655405 2655401 1821846 2655405 2655401 2655389 1490593 235919 9520)) (z:=(.st 1839612 2681470 1839612 2681470 2681462 2681426 1505543 238230 9609)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1688128 1704512 (k:=14) (s:=(.st 1839612 2681470 1839612 2681470 2681462 2681426 1505543 238230 9609)) (z:=(.st 2707418 2707331 1857528 2707410 2707418 2707331 1519856 240567 9707)) (by decide +kernel) rfl rfl)
    (leaf 1704512 1720896 (k:=14) (s:=(.st 2707418 2707331 1857528 2707410 2707418 2707331 1519856 240567 9707)) (z:=(.st 1875393 2 1875393 2733415 2733416 2733401 1534481 242878 9804)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1720896 1737280 (k:=14) (s:=(.st 1875393 2 1875393 2733415 2733416 2733401 1534481 242878 9804)) (z:=(.st 2 2759410 1893219 2759410 2759400 2759394 1549444 245198 9897)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1737280 1753664 (k:=14) (s:=(.st 2 2759410 1893219 2759410 2759400 2759394 1549444 245198 9897)) (z:=(.st 2785530 2785538 1911069 2785530 2785538 2785508 1563874 247479 9988)) (by decide +kernel) rfl rfl)
    (leaf 1753664 1770048 (k:=14) (s:=(.st 2785530 2785538 1911069 2785530 2785538 2785508 1563874 247479 9988)) (z:=(.st 1928874 2811605 1928874 2811605 2811613 2811567 1578356 249791 10078)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 1770048 1786432 (k:=14) (s:=(.st 1928874 2811605 1928874 2811605 2811613 2811567 1578356 249791 10078)) (z:=(.st 2837667 2837637 1946754 2837650 2837667 2837637 1592669 252087 10181)) (by decide +kernel) rfl rfl)
    (leaf 1786432 1802816 (k:=14) (s:=(.st 2837667 2837637 1946754 2837650 2837667 2837637 1592669 252087 10181)) (z:=(.st 1964577 2863625 1964577 2863625 2863637 2863619 1607294 254422 10277)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1802816 1819200 (k:=14) (s:=(.st 1964577 2863625 1964577 2863625 2863637 2863619 1607294 254422 10277)) (z:=(.st 2889760 1982406 1982406 2889760 2889768 2889744 1621672 256705 10372)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1819200 1835584 (k:=14) (s:=(.st 2889760 1982406 1982406 2889760 2889768 2889744 1621672 256705 10372)) (z:=(.st 2915801 2000226 2000226 2915800 2915801 2915748 1636622 259007 10469)) (by decide +kernel) rfl rfl)
    (leaf 1835584 1851968 (k:=14) (s:=(.st 2915801 2000226 2000226 2915800 2915801 2915748 1636622 259007 10469)) (z:=(.st 2018133 2941720 2018133 2941720 2941715 2941576 1651429 261344 10567)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1851968 1868352 (k:=14) (s:=(.st 2018133 2941720 2018133 2941720 2941715 2941576 1651429 261344 10567)) (z:=(.st 2035896 2967776 2035896 2967770 2967776 2967767 1665976 263655 10662)) (by decide +kernel) rfl rfl)
    (leaf 1868352 1884736 (k:=14) (s:=(.st 2035896 2967776 2035896 2967770 2967776 2967767 1665976 263655 10662)) (z:=(.st 2993835 2 2053701 2993835 2993837 2993826 1680419 265971 10754)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1884736 1901120 (k:=14) (s:=(.st 2993835 2 2053701 2993835 2993837 2993826 1680419 265971 10754)) (z:=(.st 3019772 2071623 2071623 3019760 3019772 3019764 1694641 268306 10857)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1901120 1917504 (k:=14) (s:=(.st 3019772 2071623 2071623 3019760 3019772 3019764 1694641 268306 10857)) (z:=(.st 3045819 3045779 2089449 3045810 3045819 3045779 1709201 270627 10942)) (by decide +kernel) rfl rfl)
    (leaf 1917504 1933888 (k:=14) (s:=(.st 3045819 3045779 2089449 3045810 3045819 3045779 1709201 270627 10942)) (z:=(.st 3071755 2 2107293 3071755 3071754 3071673 1724164 272967 11034)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 1933888 1950272 (k:=14) (s:=(.st 3071755 2 2107293 3071755 3071754 3071673 1724164 272967 11034)) (z:=(.st 2125182 3097752 2125182 3097750 3097752 3097732 1738087 275290 11139)) (by decide +kernel) rfl rfl)
    (leaf 1950272 1966656 (k:=14) (s:=(.st 2125182 3097752 2125182 3097750 3097752 3097732 1738087 275290 11139)) (z:=(.st 3123799 2143041 2143041 3123795 3123799 3123791 1752452 277596 11235)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 1966656 1983040 (k:=14) (s:=(.st 3123799 2143041 2143041 3123795 3123799 3123791 1752452 277596 11235)) (z:=(.st 3149820 3149832 2160891 3149820 3149832 3149773 1767077 279920 11318)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 1983040 1999424 (k:=14) (s:=(.st 3149820 3149832 2160891 3149820 3149832 3149773 1767077 279920 11318)) (z:=(.st 3175832 3175845 2178756 3175845 3175851 3175832 1782443 282196 11421)) (by decide +kernel) rfl rfl)
    (leaf 1999424 1999936 (k:=9) (s:=(.st 3175832 3175845 2178756 3175845 3175851 3175832 1782443 282196 11421)) (z:=(.st 2 3176677 2179323 3176655 3176677 3176591 1782937 282267 11424)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 1999936 2000000 (k:=6) (s:=(.st 2 3176677 2179323 3176655 3176677 3176591 1782937 282267 11424)) (z:=(.st 3176679 2 2179389 3176760 3176775 3176679 1782989 282276 11424)) (by decide +kernel) rfl rfl)
    (leaf 2000000 2016384 (k:=14) (s:=(.st 3176679 2 2179389 3176760 3176775 3176679 1782989 282276 11424)) (z:=(.st 2 3202759 2197266 3202755 3202759 3202749 1797601 284589 11522)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2016384 2032768 (k:=14) (s:=(.st 2 3202759 2197266 3202755 3202759 3202749 1797601 284589 11522)) (z:=(.st 3228770 3228785 2215203 3228770 3228785 3228753 1812577 286874 11614)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2032768 2049152 (k:=14) (s:=(.st 3228770 3228785 2215203 3228770 3228785 3228753 1812577 286874 11614)) (z:=(.st 3254797 2233101 2233101 3254800 3254797 3254768 1827293 289171 11714)) (by decide +kernel) rfl rfl)
    (leaf 2049152 2065536 (k:=14) (s:=(.st 3254797 2233101 2233101 3254800 3254797 3254768 1827293 289171 11714)) (z:=(.st 3280735 2 2250951 3280735 3280732 3280717 1841632 291522 11810)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 2065536 2081920 (k:=14) (s:=(.st 3280735 2 2250951 3280735 3280732 3280717 1841632 291522 11810)) (z:=(.st 3306670 3306667 2268747 3306670 3306667 3306666 1856413 293874 11902)) (by decide +kernel) rfl rfl)
    (leaf 2081920 2098304 (k:=14) (s:=(.st 3306670 3306667 2268747 3306670 3306667 3306666 1856413 293874 11902)) (z:=(.st 2286624 3332742 2286624 3332720 3332742 3332692 1870531 296189 11991)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2098304 2114688 (k:=14) (s:=(.st 2286624 3332742 2286624 3332720 3332742 3332692 1870531 296189 11991)) (z:=(.st 3358828 3358870 2304387 3358870 3358866 3358828 1884649 298489 12090)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2114688 2131072 (k:=14) (s:=(.st 3358828 3358870 2304387 3358870 3358866 3358828 1884649 298489 12090)) (z:=(.st 2322246 3384865 2322246 3384865 3384864 3384832 1899287 300810 12182)) (by decide +kernel) rfl rfl)
    (leaf 2131072 2163840 (k:=15) (s:=(.st 2322246 3384865 2322246 3384865 3384864 3384832 1899287 300810 12182)) (z:=(.st 3436972 2357853 2357853 3436960 3436972 3436906 1927939 305449 12376)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 2163840 2196608 (k:=15) (s:=(.st 3436972 2357853 2357853 3436960 3436972 3436906 1927939 305449 12376)) (z:=(.st 3489025 1957982 2393514 3489025 3489024 3489013 1957982 310041 12570)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2196608 2229376 (k:=15) (s:=(.st 3489025 1957982 2393514 3489025 3489024 3489013 1957982 310041 12570)) (z:=(.st 2429157 2 2429157 3541015 3541020 3541010 1987193 314699 12760)) (by decide +kernel) rfl rfl)
    (leaf 2229376 2262144 (k:=15) (s:=(.st 2429157 2 2429157 3541015 3541020 3541010 1987193 314699 12760)) (z:=(.st 3593007 2 2464842 3593065 3593058 3593007 2017093 319317 12940)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 2262144 2294912 (k:=15) (s:=(.st 3593007 2 2464842 3593065 3593058 3593007 2017093 319317 12940)) (z:=(.st 3645201 2 2500488 3645185 3645201 3645147 2045849 323936 13129)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2294912 2327680 (k:=15) (s:=(.st 3645201 2 2500488 3645185 3645201 3645147 2045849 323936 13129)) (z:=(.st 3697170 3697166 2536146 3697170 3697169 3697166 2074826 328590 13329)) (by decide +kernel) rfl rfl)
    (leaf 2327680 2360448 (k:=15) (s:=(.st 3697170 3697166 2536146 3697170 3697169 3697166 2074826 328590 13329)) (z:=(.st 3749185 2571783 2571783 3749185 3749193 3749163 2104778 333205 13528)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 2360448 2393216 (k:=15) (s:=(.st 3749185 2571783 2571783 3749185 3749193 3749163 2104778 333205 13528)) (z:=(.st 3801215 2607537 2607537 3801215 3801210 3801171 2133742 337839 13715)) (by decide +kernel) rfl rfl)
    (leaf 2393216 2425984 (k:=15) (s:=(.st 3801215 2607537 2607537 3801215 3801210 3801171 2133742 337839 13715)) (z:=(.st 3853145 3853157 2643252 3853145 3853157 3853113 2163551 342485 13901)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2425984 2458752 (k:=15) (s:=(.st 3853145 3853157 2643252 3853145 3853157 3853113 2163551 342485 13901)) (z:=(.st 3905260 3905265 2678922 3905260 3905265 3905231 2192294 347107 14090)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2458752 2491520 (k:=15) (s:=(.st 3905260 3905265 2678922 3905260 3905265 3905231 2192294 347107 14090)) (z:=(.st 3957420 3957422 2714694 3957420 3957422 3957404 2220829 351698 14279)) (by decide +kernel) rfl rfl)
    (leaf 2491520 2524288 (k:=15) (s:=(.st 3957420 3957422 2714694 3957420 3957422 3957404 2220829 351698 14279)) (z:=(.st 4009423 4009440 2750532 4009440 4009446 4009423 2249468 356323 14465)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 2524288 2557056 (k:=15) (s:=(.st 4009423 4009440 2750532 4009440 4009446 4009423 2249468 356323 14465)) (z:=(.st 4061430 4061428 2786241 4061430 4061428 4061387 2278471 360981 14651)) (by decide +kernel) rfl rfl)
    (leaf 2557056 2589824 (k:=15) (s:=(.st 4061430 4061428 2786241 4061430 4061428 4061387 2278471 360981 14651)) (z:=(.st 2 4113575 2822079 4113575 4113585 4113538 2307188 365555 14839)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2589824 2622592 (k:=15) (s:=(.st 2 4113575 2822079 4113575 4113585 4113538 2307188 365555 14839)) (z:=(.st 4165595 2857758 2857758 4165575 4165595 4165568 2336386 370204 15023)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2622592 2655360 (k:=15) (s:=(.st 4165595 2857758 2857758 4165575 4165595 4165568 2336386 370204 15023)) (z:=(.st 4217790 4217787 2893329 4217790 4217787 4217774 2365493 374803 15207)) (by decide +kernel) rfl rfl)
    (leaf 2655360 2688128 (k:=15) (s:=(.st 4217790 4217787 2893329 4217790 4217787 4217774 2365493 374803 15207)) (z:=(.st 2 2928999 2928999 4269745 4269741 4269694 2395289 379458 15389)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 2688128 2720896 (k:=15) (s:=(.st 2 2928999 2928999 4269745 4269741 4269694 2395289 379458 15389)) (z:=(.st 4321720 4321723 2964708 4321720 4321723 4321713 2425072 384095 15571)) (by decide +kernel) rfl rfl)
    (leaf 2720896 2753664 (k:=15) (s:=(.st 4321720 4321723 2964708 4321720 4321723 4321713 2425072 384095 15571)) (z:=(.st 3000534 4373735 3000534 4373735 4373733 4373743 2454751 388699 15750)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 2753664 2786432 (k:=15) (s:=(.st 3000534 4373735 3000534 4373735 4373733 4373743 2454751 388699 15750)) (z:=(.st 2 3036102 3036102 4425845 4425841 4425784 2483182 393346 15951)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2786432 2819200 (k:=15) (s:=(.st 2 3036102 3036102 4425845 4425841 4425784 2483182 393346 15951)) (z:=(.st 4477995 4477998 3071781 4477995 4477998 4477968 2512198 397961 16119)) (by decide +kernel) rfl rfl)
    (leaf 2819200 2851968 (k:=15) (s:=(.st 4477995 4477998 3071781 4477995 4477998 4477968 2512198 397961 16119)) (z:=(.st 2 3107352 3107352 4529970 4529980 4529943 2541838 402600 16334)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 2851968 2884736 (k:=15) (s:=(.st 2 3107352 3107352 4529970 4529980 4529943 2541838 402600 16334)) (z:=(.st 4582116 4582115 3143004 4582115 4582109 4582116 2569814 407244 16514)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2884736 2917504 (k:=15) (s:=(.st 4582116 4582115 3143004 4582115 4582109 4582116 2569814 407244 16514)) (z:=(.st 2 3178836 3178836 4634155 4634154 4634157 2598466 411854 16714)) (by decide +kernel) rfl rfl)
    (leaf 2917504 2950272 (k:=15) (s:=(.st 2 3178836 3178836 4634155 4634154 4634157 2598466 411854 16714)) (z:=(.st 4686269 3214644 3214644 4686230 4686269 4686242 2628028 416445 16887)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 2950272 2983040 (k:=15) (s:=(.st 4686269 3214644 3214644 4686230 4686269 4686242 2628028 416445 16887)) (z:=(.st 3250284 4738345 3250284 4738345 4738349 4738327 2656576 421075 17085)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 2983040 3015808 (k:=15) (s:=(.st 3250284 4738345 3250284 4738345 4738349 4738327 2656576 421075 17085)) (z:=(.st 4790445 4790450 3285918 4790445 4790450 4790423 2685644 425703 17269)) (by decide +kernel) rfl rfl)
    (leaf 3015808 3048576 (k:=15) (s:=(.st 4790445 4790450 3285918 4790445 4790450 4790423 2685644 425703 17269)) (z:=(.st 4842563 4842570 3321498 4842570 4842565 4842563 2714933 430309 17470)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 3048576 3081344 (k:=15) (s:=(.st 4842563 4842570 3321498 4842570 4842565 4842563 2714933 430309 17470)) (z:=(.st 4894764 4894747 3357246 4894760 4894764 4894747 2744092 434882 17649)) (by decide +kernel) rfl rfl)
    (leaf 3081344 3114112 (k:=15) (s:=(.st 4894764 4894747 3357246 4894760 4894764 4894747 2744092 434882 17649)) (z:=(.st 2 4946830 3392757 4946830 4946823 4946821 2773381 439530 17843)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3114112 3146880 (k:=15) (s:=(.st 2 4946830 3392757 4946830 4946823 4946821 2773381 439530 17843)) (z:=(.st 4998851 3428442 3428442 4998870 4998868 4998851 2803411 444146 18022)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3146880 3179648 (k:=15) (s:=(.st 4998851 3428442 3428442 4998870 4998868 4998851 2803411 444146 18022)) (z:=(.st 3464001 5050925 3464001 5050925 5050934 5050859 2833844 448739 18231)) (by decide +kernel) rfl rfl)
    (leaf 3179648 3212416 (k:=15) (s:=(.st 3464001 5050925 3464001 5050925 5050934 5050859 2833844 448739 18231)) (z:=(.st 5102940 5102937 3499593 5102940 5102937 5102933 2863627 453393 18404)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3212416 3245184 (k:=15) (s:=(.st 5102940 5102937 3499593 5102940 5102937 5102933 2863627 453393 18404)) (z:=(.st 2 5155030 3535299 5155030 5155031 5155029 2892266 458002 18607)) (by decide +kernel) rfl rfl)
    (leaf 3245184 3277952 (k:=15) (s:=(.st 2 5155030 3535299 5155030 5155031 5155029 2892266 458002 18607)) (z:=(.st 5206980 5206992 3570999 5206980 5206992 5206949 2921386 462671 18793)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3277952 3310720 (k:=15) (s:=(.st 5206980 5206992 3570999 5206980 5206992 5206949 2921386 462671 18793)) (z:=(.st 3606648 5259080 3606648 5259080 5259079 5259089 2950597 467298 18970)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3310720 3343488 (k:=15) (s:=(.st 3606648 5259080 3606648 5259080 5259079 5259089 2950597 467298 18970)) (z:=(.st 5311030 5311026 3642402 5311030 5311026 5310976 2979392 471970 19154)) (by decide +kernel) rfl rfl)
    (leaf 3343488 3376256 (k:=15) (s:=(.st 5311030 5311026 3642402 5311030 5311026 5310976 2979392 471970 19154)) (z:=(.st 5362931 3678153 3678153 5362930 5362931 5362918 3009019 476626 19342)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3376256 3409024 (k:=15) (s:=(.st 5362931 3678153 3678153 5362930 5362931 5362918 3009019 476626 19342)) (z:=(.st 3713907 5414969 3713907 5414960 5414969 5414937 3037723 481257 19534)) (by decide +kernel) rfl rfl)
    (leaf 3409024 3441792 (k:=15) (s:=(.st 3713907 5414969 3713907 5414960 5414969 5414937 3037723 481257 19534)) (z:=(.st 5467021 3749628 3749628 5467010 5467021 5467011 3066661 485881 19726)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3441792 3458176 (k:=14) (s:=(.st 5467021 3749628 3749628 5467010 5467021 5467011 3066661 485881 19726)) (z:=(.st 3767487 5493012 3767487 5493010 5493012 5492883 3081611 488201 19818)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3458176 3459200 (k:=10) (s:=(.st 3767487 5493012 3767487 5493010 5493012 5492883 3081611 488201 19818)) (z:=(.st 5494577 3082573 3768588 5494650 5494636 5494577 3082573 488341 19824)) (by decide +kernel) rfl rfl)
    (leaf 3459200 3459712 (k:=9) (s:=(.st 5494577 3082573 3768588 5494650 5494636 5494577 3082573 488341 19824)) (z:=(.st 3769134 5495450 3769134 5495450 5495455 5495446 3083041 488416 19825)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3459712 3459840 (k:=7) (s:=(.st 3769134 5495450 3769134 5495450 5495455 5495446 3083041 488416 19825)) (z:=(.st 3769272 5495650 3769272 5495650 5495651 5495622 3083119 488436 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459840 3459904 (k:=6) (s:=(.st 3769272 5495650 3769272 5495650 5495651 5495622 3083119 488436 19827)) (z:=(.st 5495763 5495743 3769341 5495750 5495763 5495743 3083132 488445 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459904 3459936 (k:=5) (s:=(.st 5495763 5495743 3769341 5495750 5495763 5495743 3083132 488445 19827)) (z:=(.st 2 5495810 3769377 5495810 5495805 5495787 3083158 488450 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3459936 3459952 (k:=4) (s:=(.st 2 5495810 3769377 5495810 5495805 5495787 3083158 488450 19827)) (z:=(.st 3769398 5495835 3769398 5495835 5495833 5495809 3083197 488451 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459952 3459960 (k:=3) (s:=(.st 3769398 5495835 3769398 5495835 5495833 5495809 3083197 488451 19827)) (z:=(.st 5495847 5495850 3769404 5495850 5495847 5495831 3083197 488452 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459960 3459964 (k:=2) (s:=(.st 5495847 5495850 3769404 5495850 5495847 5495831 3083197 488452 19827)) (z:=(.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827)) (by decide +kernel) rfl rfl))))))))))),
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 3459964 3459965 (k:=0) (s:=(.st 3769407 5495855 3769407 5495855 5495854 5495842 3083197 488452 19827)) (z:=(.st 5495855 2 3769407 5495855 5495854 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459965 3459966 (k:=0) (s:=(.st 5495855 2 3769407 5495855 5495854 5495842 3083197 488453 19827)) (z:=(.st 2 3769413 3769413 5495855 5495854 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 3459966 3459967 (k:=0) (s:=(.st 2 3769413 3769413 5495855 5495854 5495842 3083197 488453 19827)) (z:=(.st 3769413 5495860 3769413 5495860 5495854 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459967 3459968 (k:=0) (s:=(.st 3769413 5495860 3769413 5495860 5495854 5495842 3083197 488453 19827)) (z:=(.st 5495860 5495861 3769413 5495860 5495861 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459968 3459969 (k:=0) (s:=(.st 5495860 5495861 3769413 5495860 5495861 5495842 3083197 488453 19827)) (z:=(.st 5495861 3769419 3769419 5495860 5495861 5495842 3083197 488453 19827)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3459969 3459970 (k:=0) (s:=(.st 5495861 3769419 3769419 5495860 5495861 5495842 3083197 488453 19827)) (z:=(.st 3769419 2 3769419 5495860 5495861 5495842 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459970 3459971 (k:=0) (s:=(.st 3769419 2 3769419 5495860 5495861 5495842 3083197 488454 19827)) (z:=(.st 2 5495865 3769419 5495865 5495861 5495842 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459971 3459972 (k:=0) (s:=(.st 2 5495865 3769419 5495865 5495861 5495842 3083197 488454 19827)) (z:=(.st 5495865 5495868 3769419 5495865 5495868 5495842 3083197 488454 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3459972 3459973 (k:=0) (s:=(.st 5495865 5495868 3769419 5495865 5495868 5495842 3083197 488454 19827)) (z:=(.st 5495868 5495853 3769419 5495865 5495868 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459973 3459974 (k:=0) (s:=(.st 5495868 5495853 3769419 5495865 5495868 5495853 3083197 488454 19827)) (z:=(.st 5495853 5495870 3769419 5495870 5495868 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459974 3459975 (k:=0) (s:=(.st 5495853 5495870 3769419 5495870 5495868 5495853 3083197 488454 19827)) (z:=(.st 5495870 5495875 3769419 5495870 5495875 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3459975 3459976 (k:=0) (s:=(.st 5495870 5495875 3769419 5495870 5495875 5495853 3083197 488454 19827)) (z:=(.st 5495875 3769422 3769422 5495870 5495875 5495853 3083197 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459976 3459977 (k:=0) (s:=(.st 5495875 3769422 3769422 5495870 5495875 5495853 3083197 488454 19827)) (z:=(.st 3769422 3083236 3769422 5495870 5495875 5495853 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459977 3459978 (k:=0) (s:=(.st 3769422 3083236 3769422 5495870 5495875 5495853 3083236 488454 19827)) (z:=(.st 3083236 5495880 3769422 5495880 5495875 5495853 3083236 488454 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3459978 3459979 (k:=0) (s:=(.st 3083236 5495880 3769422 5495880 5495875 5495853 3083236 488454 19827)) (z:=(.st 5495880 5495882 3769422 5495880 5495882 5495853 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459979 3459980 (k:=0) (s:=(.st 5495880 5495882 3769422 5495880 5495882 5495853 3083236 488454 19827)) (z:=(.st 5495882 5495864 3769422 5495880 5495882 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459980 3459981 (k:=0) (s:=(.st 5495882 5495864 3769422 5495880 5495882 5495864 3083236 488454 19827)) (z:=(.st 5495864 3769428 3769428 5495880 5495882 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3459981 3459982 (k:=0) (s:=(.st 5495864 3769428 3769428 5495880 5495882 5495864 3083236 488454 19827)) (z:=(.st 3769428 5495885 3769428 5495885 5495882 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459982 3459983 (k:=0) (s:=(.st 3769428 5495885 3769428 5495885 5495882 5495864 3083236 488454 19827)) (z:=(.st 5495885 5495889 3769428 5495885 5495889 5495864 3083236 488454 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459983 3459984 (k:=0) (s:=(.st 5495885 5495889 3769428 5495885 5495889 5495864 3083236 488454 19827)) (z:=(.st 5495889 2 3769428 5495885 5495889 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3459984 3459985 (k:=0) (s:=(.st 5495889 2 3769428 5495885 5495889 5495864 3083236 488455 19827)) (z:=(.st 2 5495890 3769428 5495890 5495889 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459985 3459986 (k:=0) (s:=(.st 2 5495890 3769428 5495890 5495889 5495864 3083236 488455 19827)) (z:=(.st 5495890 3769431 3769431 5495890 5495889 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459986 3459987 (k:=0) (s:=(.st 5495890 3769431 3769431 5495890 5495889 5495864 3083236 488455 19827)) (z:=(.st 3769431 5495896 3769431 5495890 5495896 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 3459987 3459988 (k:=0) (s:=(.st 3769431 5495896 3769431 5495890 5495896 5495864 3083236 488455 19827)) (z:=(.st 5495896 5495895 3769431 5495895 5495896 5495864 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459988 3459989 (k:=0) (s:=(.st 5495896 5495895 3769431 5495895 5495896 5495864 3083236 488455 19827)) (z:=(.st 5495895 5495886 3769431 5495895 5495896 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459989 3459990 (k:=0) (s:=(.st 5495895 5495886 3769431 5495895 5495896 5495886 3083236 488455 19827)) (z:=(.st 5495886 5495903 3769431 5495895 5495903 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3459990 3459991 (k:=0) (s:=(.st 5495886 5495903 3769431 5495895 5495903 5495886 3083236 488455 19827)) (z:=(.st 5495903 5495900 3769431 5495900 5495903 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459991 3459992 (k:=0) (s:=(.st 5495903 5495900 3769431 5495900 5495903 5495886 3083236 488455 19827)) (z:=(.st 5495900 3769434 3769434 5495900 5495903 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (leaf 3459992 3459993 (k:=0) (s:=(.st 5495900 3769434 3769434 5495900 5495903 5495886 3083236 488455 19827)) (z:=(.st 3769434 5495910 3769434 5495900 5495910 5495886 3083236 488455 19827)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3459993 3459994 (k:=0) (s:=(.st 3769434 5495910 3769434 5495900 5495910 5495886 3083236 488455 19827)) (z:=(.st 5495910 5495897 3769434 5495900 5495910 5495897 3083236 488455 19827)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3459994 3492762 (k:=15) (s:=(.st 5495910 5495897 3769434 5495900 5495910 5495897 3083236 488455 19827)) (z:=(.st 2 5548140 3805194 5548140 5548137 5548059 3111719 493022 20019)) (by decide +kernel) rfl rfl)
    (leaf 3492762 3525530 (k:=15) (s:=(.st 2 5548140 3805194 5548140 5548137 5548059 3111719 493022 20019)) (z:=(.st 3840792 5600185 3840792 5600185 5600182 5600122 3140696 497675 20209)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3525530 3558298 (k:=15) (s:=(.st 3840792 5600185 3840792 5600185 5600182 5600122 3140696 497675 20209)) (z:=(.st 5652304 3876669 3876669 5652300 5652304 5652284 3169114 502272 20385)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3558298 3591066 (k:=15) (s:=(.st 5652304 3876669 3876669 5652300 5652304 5652284 3169114 502272 20385)) (z:=(.st 5704490 5704489 3912372 5704490 5704489 5704457 3197974 506880 20549)) (by decide +kernel) rfl rfl)
    (leaf 3591066 3623834 (k:=15) (s:=(.st 5704490 5704489 3912372 5704490 5704489 5704457 3197974 506880 20549)) (z:=(.st 3948108 5756583 3948108 5756575 5756583 5756487 3227458 511492 20723)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 3623834 3656602 (k:=15) (s:=(.st 3948108 5756583 3948108 5756575 5756583 5756487 3227458 511492 20723)) (z:=(.st 2 3983796 3983796 5808655 5808656 5808638 3256916 516086 20922)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3656602 3689370 (k:=15) (s:=(.st 2 3983796 3983796 5808655 5808656 5808638 3256916 516086 20922)) (z:=(.st 2 4019382 4019382 5860755 5860757 5860756 3285971 520716 21115)) (by decide +kernel) rfl rfl)
    (leaf 3689370 3722138 (k:=15) (s:=(.st 2 4019382 4019382 5860755 5860757 5860756 3285971 520716 21115)) (z:=(.st 5912704 5912700 4055256 5912700 5912704 5912632 3315793 525342 21289)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3722138 3754906 (k:=15) (s:=(.st 5912704 5912700 4055256 5912700 5912704 5912632 3315793 525342 21289)) (z:=(.st 5964690 5964693 4090962 5964690 5964693 5964673 3345316 529965 21486)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3754906 3787674 (k:=15) (s:=(.st 5964690 5964693 4090962 5964690 5964693 5964673 3345316 529965 21486)) (z:=(.st 6016745 6016692 4126659 6016740 6016745 6016692 3375853 534552 21671)) (by decide +kernel) rfl rfl)
    (leaf 3787674 3820442 (k:=15) (s:=(.st 6016745 6016692 4126659 6016740 6016745 6016692 3375853 534552 21671)) (z:=(.st 6068727 6068725 4162446 6068725 6068727 6068689 3405064 539176 21867)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 3820442 3853210 (k:=15) (s:=(.st 6068727 6068725 4162446 6068725 6068727 6068689 3405064 539176 21867)) (z:=(.st 4198182 6120940 4198182 6120925 6120940 6120873 3433586 543753 22058)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3853210 3885978 (k:=15) (s:=(.st 4198182 6120940 4198182 6120925 6120940 6120873 3433586 543753 22058)) (z:=(.st 4233804 6172850 4233804 6172850 6172859 6172639 3463876 548405 22260)) (by decide +kernel) rfl rfl)
    (leaf 3885978 3918746 (k:=15) (s:=(.st 4233804 6172850 4233804 6172850 6172859 6172639 3463876 548405 22260)) (z:=(.st 2 6225002 4269558 6224985 6225002 6224889 3493139 552970 22454)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 3918746 3951514 (k:=15) (s:=(.st 2 6225002 4269558 6224985 6225002 6224889 3493139 552970 22454)) (z:=(.st 6277026 6277007 4305204 6277000 6277026 6277007 3522493 557609 22640)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 3951514 3984282 (k:=15) (s:=(.st 6277026 6277007 4305204 6277000 6277026 6277007 3522493 557609 22640)) (z:=(.st 6329057 2 4340883 6329055 6329057 6329037 3551132 562255 22834)) (by decide +kernel) rfl rfl)
    (leaf 3984282 4017050 (k:=15) (s:=(.st 6329057 2 4340883 6329055 6329057 6329037 3551132 562255 22834)) (z:=(.st 2 6381070 4376469 6381070 6381081 6381034 3580811 566893 23029)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 4017050 4049818 (k:=15) (s:=(.st 2 6381070 4376469 6381070 6381081 6381034 3580811 566893 23029)) (z:=(.st 6433063 4412154 4412154 6433040 6433063 6433053 3609658 571554 23220)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4049818 4082586 (k:=15) (s:=(.st 6433063 4412154 4412154 6433040 6433063 6433053 3609658 571554 23220)) (z:=(.st 4447776 6485230 4447776 6485230 6485227 6485182 3639389 576138 23404)) (by decide +kernel) rfl rfl)
    (leaf 4082586 4115354 (k:=15) (s:=(.st 4447776 6485230 4447776 6485230 6485227 6485182 3639389 576138 23404)) (z:=(.st 6537440 4483368 4483368 6537420 6537440 6537388 3667729 580766 23582)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 4115354 4148122 (k:=15) (s:=(.st 6537440 4483368 4483368 6537420 6537440 6537388 3667729 580766 23582)) (z:=(.st 6589394 4519149 4519149 6589375 6589394 6589341 3696797 585398 23785)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4148122 4180890 (k:=15) (s:=(.st 6589394 4519149 4519149 6589375 6589394 6589341 3696797 585398 23785)) (z:=(.st 4554861 2 4554861 6641305 6641306 6641283 3726034 590078 23962)) (by decide +kernel) rfl rfl)
    (leaf 4180890 4213658 (k:=15) (s:=(.st 4554861 2 4554861 6641305 6641306 6641283 3726034 590078 23962)) (z:=(.st 6693475 4590588 4590588 6693475 6693477 6693478 3754582 594668 24156)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4213658 4246426 (k:=15) (s:=(.st 6693475 4590588 4590588 6693475 6693477 6693478 3754582 594668 24156)) (z:=(.st 6745697 2 4626186 6745695 6745697 6745673 3783338 599258 24351)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4246426 4279194 (k:=15) (s:=(.st 6745697 2 4626186 6745695 6745697 6745673 3783338 599258 24351)) (z:=(.st 4661886 6797680 4661886 6797680 6797672 6797648 3812692 603894 24551)) (by decide +kernel) rfl rfl)
    (leaf 4279194 4311962 (k:=15) (s:=(.st 4661886 6797680 4661886 6797680 6797672 6797648 3812692 603894 24551)) (z:=(.st 6849752 6849755 4697622 6849750 6849752 6849755 3841448 608514 24738)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 4311962 4344730 (k:=15) (s:=(.st 6849752 6849755 4697622 6849750 6849752 6849755 3841448 608514 24738)) (z:=(.st 6901928 6901935 4733259 6901935 6901923 6901928 3870659 613098 24931)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4344730 4377498 (k:=15) (s:=(.st 6901928 6901935 4733259 6901935 6901923 6901928 3870659 613098 24931)) (z:=(.st 3900143 2 4769022 6953930 6953940 6953881 3900143 617734 25106)) (by decide +kernel) rfl rfl)
    (leaf 4377498 4410266 (k:=15) (s:=(.st 3900143 2 4769022 6953930 6953940 6953881 3900143 617734 25106)) (z:=(.st 7006010 7006020 4804752 7006010 7006020 7005966 3928262 622360 25309)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 4410266 4443034 (k:=15) (s:=(.st 7006010 7006020 4804752 7006010 7006020 7005966 3928262 622360 25309)) (z:=(.st 7058002 7057941 4840524 7057980 7058002 7057941 3957343 627001 25499)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4443034 4475802 (k:=15) (s:=(.st 7058002 7057941 4840524 7057980 7058002 7057941 3957343 627001 25499)) (z:=(.st 7110185 7110187 4876188 7110185 7110187 7110169 3986632 631592 25670)) (by decide +kernel) rfl rfl)
    (leaf 4475802 4508570 (k:=15) (s:=(.st 7110185 7110187 4876188 7110185 7110187 7110169 3986632 631592 25670)) (z:=(.st 4911999 7162215 4911999 7162215 7162204 7162177 4014179 636248 25865)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 4508570 4541338 (k:=15) (s:=(.st 4911999 7162215 4911999 7162215 7162204 7162177 4014179 636248 25865)) (z:=(.st 1 2 4947729 7214290 7214298 7214295 4042909 640864 26057)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4541338 4574106 (k:=15) (s:=(.st 1 2 4947729 7214290 7214298 7214295 4042909 640864 26057)) (z:=(.st 7266399 2 4983294 7266405 7266399 7266391 4072484 645484 26246)) (by decide +kernel) rfl rfl)
    (leaf 4574106 4606874 (k:=15) (s:=(.st 7266399 2 4983294 7266405 7266399 7266391 4072484 645484 26246)) (z:=(.st 5019024 7318486 5019024 7318480 7318486 7318454 4101422 650113 26420)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 4606874 4639642 (k:=15) (s:=(.st 5019024 7318486 5019024 7318480 7318486 7318454 4101422 650113 26420)) (z:=(.st 7370352 7370345 5054799 7370345 7370342 7370352 4131517 654754 26617)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4639642 4672410 (k:=15) (s:=(.st 7370352 7370345 5054799 7370345 7370342 7370352 4131517 654754 26617)) (z:=(.st 5090472 7422370 5090472 7422370 7422359 7422327 4160689 659382 26823)) (by decide +kernel) rfl rfl)
    (leaf 4672410 4705178 (k:=15) (s:=(.st 5090472 7422370 5090472 7422370 7422359 7422327 4160689 659382 26823)) (z:=(.st 5126181 2 5126181 7474460 7474453 7474423 4189874 663979 27022)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 4705178 4737946 (k:=15) (s:=(.st 5126181 2 5126181 7474460 7474453 7474423 4189874 663979 27022)) (z:=(.st 5161998 7526450 5161998 7526450 7526449 7526398 4219319 668596 27210)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4737946 4770714 (k:=15) (s:=(.st 5161998 7526450 5161998 7526450 7526449 7526398 4219319 668596 27210)) (z:=(.st 7578527 7578550 5197782 7578540 7578550 7578527 4248686 673170 27406)) (by decide +kernel) rfl rfl)
    (leaf 4770714 4803482 (k:=15) (s:=(.st 7578527 7578550 5197782 7578540 7578550 7578527 4248686 673170 27406)) (z:=(.st 5233476 7630546 5233476 7630535 7630546 7630513 4277806 677841 27575)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 4803482 4836250 (k:=15) (s:=(.st 5233476 7630546 5233476 7630535 7630546 7630513 4277806 677841 27575)) (z:=(.st 7682598 4306627 5269083 7682580 7682598 7682499 4306627 682499 27765)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4836250 4869018 (k:=15) (s:=(.st 7682598 4306627 5269083 7682580 7682598 7682499 4306627 682499 27765)) (z:=(.st 7734660 7734664 5304798 7734660 7734664 7734617 4336124 687101 27952)) (by decide +kernel) rfl rfl)
    (leaf 4869018 4901786 (k:=15) (s:=(.st 7734660 7734664 5304798 7734660 7734664 7734617 4336124 687101 27952)) (z:=(.st 5340411 2 5340411 7786675 7786674 7786658 4366843 691708 28139)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 4901786 4934554 (k:=15) (s:=(.st 5340411 2 5340411 7786675 7786674 7786658 4366843 691708 28139)) (z:=(.st 7838670 7838567 5376198 7838665 7838670 7838567 4395781 696349 28330)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 4934554 4967322 (k:=15) (s:=(.st 7838670 7838567 5376198 7838665 7838670 7838567 4395781 696349 28330)) (z:=(.st 7890690 7890687 5411886 7890690 7890687 7890663 4426253 700943 28515)) (by decide +kernel) rfl rfl)
    (leaf 4967322 5000090 (k:=15) (s:=(.st 7890690 7890687 5411886 7890690 7890687 7890663 4426253 700943 28515)) (z:=(.st 2 7942600 5447604 7942600 7942599 7942583 4456036 705580 28721)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 5000090 5032858 (k:=15) (s:=(.st 2 7942600 5447604 7942600 7942599 7942583 4456036 705580 28721)) (z:=(.st 7994497 7994500 5483364 7994500 7994497 7994492 4485793 710236 28906)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5032858 5065626 (k:=15) (s:=(.st 7994497 7994500 5483364 7994500 7994497 7994492 4485793 710236 28906)) (z:=(.st 5519067 8046645 5519067 8046645 8046640 8046632 4514536 714843 29089)) (by decide +kernel) rfl rfl)
    (leaf 5065626 5098394 (k:=15) (s:=(.st 5519067 8046645 5519067 8046645 8046640 8046632 4514536 714843 29089)) (z:=(.st 5554629 2 5554629 8098830 8098846 8098860 4543786 719440 29276)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 5098394 5131162 (k:=15) (s:=(.st 5554629 2 5554629 8098830 8098846 8098860 4543786 719440 29276)) (z:=(.st 5590338 8151040 5590338 8151040 8151031 8151011 4572958 724015 29461)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5131162 5163930 (k:=15) (s:=(.st 5590338 8151040 5590338 8151040 8151031 8151011 4572958 724015 29461)) (z:=(.st 8203035 2 5626056 8203035 8203027 8203008 4601948 728658 29653)) (by decide +kernel) rfl rfl)
    (leaf 5163930 5196698 (k:=15) (s:=(.st 8203035 2 5626056 8203035 8203027 8203008 4601948 728658 29653)) (z:=(.st 5661666 8255149 5661666 8255140 8255149 8255137 4631237 733264 29852)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 5196698 5229466 (k:=15) (s:=(.st 5661666 8255149 5661666 8255140 8255149 8255137 4631237 733264 29852)) (z:=(.st 2 8307288 5697306 8307275 8307285 8307288 4660682 737866 30032)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5229466 5262234 (k:=15) (s:=(.st 2 8307288 5697306 8307275 8307285 8307288 4660682 737866 30032)) (z:=(.st 5732823 2 5732823 8359355 8359365 8359373 4690426 742494 30228)) (by decide +kernel) rfl rfl)
    (leaf 5262234 5295002 (k:=15) (s:=(.st 5732823 2 5732823 8359355 8359365 8359373 4690426 742494 30228)) (z:=(.st 8411312 5768676 5768676 8411315 8411312 8411304 4720027 747108 30420)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 5295002 5327770 (k:=15) (s:=(.st 8411312 5768676 5768676 8411315 8411312 8411304 4720027 747108 30420)) (z:=(.st 5804439 8463390 5804439 8463390 8463399 8463389 4748783 751718 30613)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5327770 5360538 (k:=15) (s:=(.st 5804439 8463390 5804439 8463390 8463399 8463389 4748783 751718 30613)) (z:=(.st 2 5840139 5840139 8515445 8515444 8515419 4778267 756336 30800)) (by decide +kernel) rfl rfl)
    (leaf 5360538 5393306 (k:=15) (s:=(.st 2 5840139 5840139 8515445 8515444 8515419 4778267 756336 30800)) (z:=(.st 8567538 8567526 5875872 8567535 8567538 8567526 4807322 760940 30989)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 5393306 5426074 (k:=15) (s:=(.st 8567538 8567526 5875872 8567535 8567538 8567526 4807322 760940 30989)) (z:=(.st 4836143 2 5911503 8619600 8619597 8619567 4836143 765592 31176)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5426074 5458842 (k:=15) (s:=(.st 4836143 2 5911503 8619600 8619597 8619567 4836143 765592 31176)) (z:=(.st 5947092 8671745 5947092 8671745 8671740 8671718 4864613 770226 31364)) (by decide +kernel) rfl rfl)
    (leaf 5458842 5491610 (k:=15) (s:=(.st 5947092 8671745 5947092 8671745 8671740 8671718 4864613 770226 31364)) (z:=(.st 8723827 2 5982744 8723825 8723827 8723759 4893811 774851 31552)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 5491610 5524378 (k:=15) (s:=(.st 8723827 2 5982744 8723825 8723827 8723759 4893811 774851 31552)) (z:=(.st 6018468 8775886 6018468 8775880 8775886 8775866 4922242 779485 31746)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5524378 5557146 (k:=15) (s:=(.st 6018468 8775886 6018468 8775880 8775886 8775866 4922242 779485 31746)) (z:=(.st 8827985 8827987 6054186 8827985 8827987 8827951 4951154 784099 31932)) (by decide +kernel) rfl rfl)
    (leaf 5557146 5589914 (k:=15) (s:=(.st 8827985 8827987 6054186 8827985 8827987 8827951 4951154 784099 31932)) (z:=(.st 8880090 8880102 6089841 8880090 8880102 8880047 4980313 788713 32119)) (by decide +kernel) rfl rfl))))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 5589914 5622682 (k:=15) (s:=(.st 8880090 8880102 6089841 8880090 8880102 8880047 4980313 788713 32119)) (z:=(.st 8932066 8932060 6125604 8932060 8932070 8932066 5009407 793354 32308)) (by decide +kernel) rfl rfl)
    (leaf 5622682 5655450 (k:=15) (s:=(.st 8932066 8932060 6125604 8932060 8932070 8932066 5009407 793354 32308)) (z:=(.st 6161289 8984155 6161289 8984155 8984150 8984096 5038904 797948 32511)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 5655450 5688218 (k:=15) (s:=(.st 6161289 8984155 6161289 8984155 8984150 8984096 5038904 797948 32511)) (z:=(.st 9036082 9036135 6197043 9036135 9036132 9036082 5068544 802572 32701)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5688218 5720986 (k:=15) (s:=(.st 9036082 9036135 6197043 9036135 9036132 9036082 5068544 802572 32701)) (z:=(.st 2 6232686 6232686 9088195 9088191 9088189 5097482 807203 32896)) (by decide +kernel) rfl rfl)
    (leaf 5720986 5753754 (k:=15) (s:=(.st 2 6232686 6232686 9088195 9088191 9088189 5097482 807203 32896)) (z:=(.st 9140175 9140187 6268359 9140175 9140187 9140164 5126732 811859 33082)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 5753754 5786522 (k:=15) (s:=(.st 9140175 9140187 6268359 9140175 9140187 9140164 5126732 811859 33082)) (z:=(.st 2 9192194 6304029 9192225 9192218 9192194 5157191 816477 33247)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5786522 5819290 (k:=15) (s:=(.st 2 9192194 6304029 9192225 9192218 9192194 5157191 816477 33247)) (z:=(.st 9244305 5186051 6339798 9244290 9244305 9244213 5186051 821108 33420)) (by decide +kernel) rfl rfl)
    (leaf 5819290 5852058 (k:=15) (s:=(.st 9244305 5186051 6339798 9244290 9244305 9244213 5186051 821108 33420)) (z:=(.st 9296285 9296301 6375624 9296285 9296301 9296276 5215379 825743 33582)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 5852058 5884826 (k:=15) (s:=(.st 9296285 9296301 6375624 9296285 9296301 9296276 5215379 825743 33582)) (z:=(.st 5243719 2 6411414 9348335 9348360 9348361 5243719 830383 33762)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5884826 5917594 (k:=15) (s:=(.st 5243719 2 6411414 9348335 9348360 9348361 5243719 830383 33762)) (z:=(.st 9400320 9400321 6447171 9400320 9400321 9400281 5272423 835028 33966)) (by decide +kernel) rfl rfl)
    (leaf 5917594 5950362 (k:=15) (s:=(.st 9400320 9400321 6447171 9400320 9400321 9400281 5272423 835028 33966)) (z:=(.st 5301634 1 6482706 9452515 9452520 9452509 5301634 839640 34143)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 5950362 5983130 (k:=15) (s:=(.st 5301634 1 6482706 9452515 9452520 9452509 5301634 839640 34143)) (z:=(.st 9504605 6518454 6518454 9504605 9504600 9504528 5330572 844266 34320)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 5983130 6015898 (k:=15) (s:=(.st 9504605 6518454 6518454 9504605 9504600 9504528 5330572 844266 34320)) (z:=(.st 6554166 9556630 6554166 9556630 9556645 9556613 5360368 848890 34490)) (by decide +kernel) rfl rfl)
    (leaf 6015898 6048666 (k:=15) (s:=(.st 6554166 9556630 6554166 9556630 9556645 9556613 5360368 848890 34490)) (z:=(.st 9608704 9608698 6589827 9608685 9608704 9608698 5388799 853529 34692)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6048666 6081434 (k:=15) (s:=(.st 9608704 9608698 6589827 9608685 9608704 9608698 5388799 853529 34692)) (z:=(.st 9660816 9660810 6625524 9660810 9660819 9660816 5417438 858159 34870)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6081434 6114202 (k:=15) (s:=(.st 9660816 9660810 6625524 9660810 9660819 9660816 5417438 858159 34870)) (z:=(.st 6661218 9712830 6661218 9712830 9712829 9712813 5447923 862769 35046)) (by decide +kernel) rfl rfl)
    (leaf 6114202 6146970 (k:=15) (s:=(.st 6661218 9712830 6661218 9712830 9712829 9712813 5447923 862769 35046)) (z:=(.st 2 9764910 6696909 9764910 9764902 9764821 5476003 867413 35246)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6146970 6179738 (k:=15) (s:=(.st 2 9764910 6696909 9764910 9764902 9764821 5476003 867413 35246)) (z:=(.st 9817125 9817143 6732468 9817125 9817143 9817093 5504174 872019 35447)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6179738 6212506 (k:=15) (s:=(.st 9817125 9817143 6732468 9817125 9817143 9817093 5504174 872019 35447)) (z:=(.st 9869265 9869266 6768141 9869260 9869265 9869266 5534152 876591 35635)) (by decide +kernel) rfl rfl)
    (leaf 6212506 6245274 (k:=15) (s:=(.st 9869265 9869266 6768141 9869260 9869265 9869266 5534152 876591 35635)) (z:=(.st 9921300 9921303 6803694 9921300 9921303 9921263 5562349 881271 35839)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6245274 6278042 (k:=15) (s:=(.st 9921300 9921303 6803694 9921300 9921303 9921263 5562349 881271 35839)) (z:=(.st 6839268 9973474 6839268 9973465 9973474 9973392 5591053 885879 36045)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6278042 6310810 (k:=15) (s:=(.st 6839268 9973474 6839268 9973465 9973474 9973392 5591053 885879 36045)) (z:=(.st 2 6874893 6874893 10025630 10025659 10025587 5619601 890496 36227)) (by decide +kernel) rfl rfl)
    (leaf 6310810 6343578 (k:=15) (s:=(.st 2 6874893 6874893 10025630 10025659 10025587 5619601 890496 36227)) (z:=(.st 10077823 6910593 6910593 10077800 10077823 10077804 5648591 895100 36396)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 6343578 6376346 (k:=15) (s:=(.st 10077823 6910593 6910593 10077800 10077823 10077804 5648591 895100 36396)) (z:=(.st 2 6946248 6946248 10129965 10129966 10129933 5677711 899705 36579)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6376346 6409114 (k:=15) (s:=(.st 2 6946248 6946248 10129965 10129966 10129933 5677711 899705 36579)) (z:=(.st 10181965 2 6982071 10181965 10181962 10181908 5706818 904331 36764)) (by decide +kernel) rfl rfl)
    (leaf 6409114 6441882 (k:=15) (s:=(.st 10181965 2 6982071 10181965 10181962 10181908 5706818 904331 36764)) (z:=(.st 2 7017807 7017807 10233995 10234007 10233982 5735782 908957 36952)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6441882 6474650 (k:=15) (s:=(.st 2 7017807 7017807 10233995 10234007 10233982 5735782 908957 36952)) (z:=(.st 10286080 7053366 7053366 10286065 10286080 10286034 5764252 913608 37162)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6474650 6507418 (k:=15) (s:=(.st 10286080 7053366 7053366 10286065 10286080 10286034 5764252 913608 37162)) (z:=(.st 7089042 10338060 7089042 10338060 10338062 10338042 5793541 918262 37347)) (by decide +kernel) rfl rfl)
    (leaf 6507418 6540186 (k:=15) (s:=(.st 7089042 10338060 7089042 10338060 10338062 10338042 5793541 918262 37347)) (z:=(.st 7124778 10390121 7124778 10390120 10390121 10390094 5822596 922870 37544)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6540186 6572954 (k:=15) (s:=(.st 7124778 10390121 7124778 10390120 10390121 10390094 5822596 922870 37544)) (z:=(.st 10442159 10442157 7160457 10442160 10442159 10442157 5852314 927501 37718)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6572954 6605722 (k:=15) (s:=(.st 10442159 10442157 7160457 10442160 10442159 10442157 5852314 927501 37718)) (z:=(.st 10494230 10494246 7196214 10494230 10494246 10494209 5881798 932106 37896)) (by decide +kernel) rfl rfl)
    (leaf 6605722 6638490 (k:=15) (s:=(.st 10494230 10494246 7196214 10494230 10494246 10494209 5881798 932106 37896)) (z:=(.st 10546186 7231923 7231923 10546180 10546186 10546063 5911321 936751 38096)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6638490 6671258 (k:=15) (s:=(.st 10546186 7231923 7231923 10546180 10546186 10546063 5911321 936751 38096)) (z:=(.st 7267503 10598295 7267503 10598295 10598301 10598269 5939869 941399 38278)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6671258 6704026 (k:=15) (s:=(.st 7267503 10598295 7267503 10598295 10598301 10598269 5939869 941399 38278)) (z:=(.st 10650233 10650260 7303248 10650260 10650276 10650233 5968586 946067 38460)) (by decide +kernel) rfl rfl)
    (leaf 6704026 6736794 (k:=15) (s:=(.st 10650233 10650260 7303248 10650260 10650276 10650233 5968586 946067 38460)) (z:=(.st 7338957 10702305 7338957 10702305 10702300 10702274 5997199 950704 38658)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 6736794 6769562 (k:=15) (s:=(.st 7338957 10702305 7338957 10702305 10702300 10702274 5997199 950704 38658)) (z:=(.st 10754156 7374711 7374711 10754150 10754156 10754106 6025643 955414 38850)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6769562 6802330 (k:=15) (s:=(.st 10754156 7374711 7374711 10754150 10754156 10754106 6025643 955414 38850)) (z:=(.st 10806360 10806369 7410324 10806360 10806369 10806356 6054074 960020 39035)) (by decide +kernel) rfl rfl)
    (leaf 6802330 6835098 (k:=15) (s:=(.st 10806360 10806369 7410324 10806360 10806369 10806356 6054074 960020 39035)) (z:=(.st 10858455 2 7445979 10858455 10858456 10858441 6082544 964679 39206)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 6835098 6867866 (k:=15) (s:=(.st 10858455 2 7445979 10858455 10858456 10858441 6082544 964679 39206)) (z:=(.st 10910536 7481541 7481541 10910530 10910536 10910504 6111898 969325 39390)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6867866 6900634 (k:=15) (s:=(.st 10910536 7481541 7481541 10910530 10910536 10910504 6111898 969325 39390)) (z:=(.st 10962560 7517199 7517199 10962550 10962560 10962512 6140719 973975 39583)) (by decide +kernel) rfl rfl)
    (leaf 6900634 6933402 (k:=15) (s:=(.st 10962560 7517199 7517199 10962550 10962560 10962512 6140719 973975 39583)) (z:=(.st 6170333 2 7552863 11014740 11014745 11014707 6170333 978568 39747)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 6933402 6966170 (k:=15) (s:=(.st 6170333 2 7552863 11014740 11014745 11014707 6170333 978568 39747)) (z:=(.st 11066803 7588536 7588536 11066810 11066811 11066803 6199661 983172 39949)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 6966170 6998938 (k:=15) (s:=(.st 11066803 7588536 7588536 11066810 11066811 11066803 6199661 983172 39949)) (z:=(.st 6228469 11118955 7624209 11118955 11118954 11118866 6228469 987785 40136)) (by decide +kernel) rfl rfl)
    (leaf 6998938 7031706 (k:=15) (s:=(.st 6228469 11118955 7624209 11118955 11118954 11118866 6228469 987785 40136)) (z:=(.st 11170951 11170965 7659864 11170965 11170992 11170951 6258187 992402 40332)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 7031706 7064474 (k:=15) (s:=(.st 11170951 11170965 7659864 11170965 11170992 11170951 6258187 992402 40332)) (z:=(.st 11222946 11222838 7695648 11222940 11222946 11222838 6287021 997057 40521)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7064474 7097242 (k:=15) (s:=(.st 11222946 11222838 7695648 11222940 11222946 11222838 6287021 997057 40521)) (z:=(.st 11275022 11275080 7731258 11275080 11275075 11275022 6316661 1001646 40714)) (by decide +kernel) rfl rfl)
    (leaf 7097242 7130010 (k:=15) (s:=(.st 11275022 11275080 7731258 11275080 11275075 11275022 6316661 1001646 40714)) (z:=(.st 2 7766964 7766964 11327060 11327071 11327041 6345859 1006286 40908)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 7130010 7162778 (k:=15) (s:=(.st 2 7766964 7766964 11327060 11327071 11327041 6345859 1006286 40908)) (z:=(.st 7802583 11379190 7802583 11379190 11379193 11379126 6375967 1010883 41084)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7162778 7195546 (k:=15) (s:=(.st 7802583 11379190 7802583 11379190 11379193 11379126 6375967 1010883 41084)) (z:=(.st 11431301 7838256 7838256 11431300 11431301 11431288 6404918 1015490 41280)) (by decide +kernel) rfl rfl)
    (leaf 7195546 7228314 (k:=15) (s:=(.st 11431301 7838256 7838256 11431300 11431301 11431288 6404918 1015490 41280)) (z:=(.st 11483350 7874049 7874049 11483350 11483346 11483351 6434129 1020101 41463)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 7228314 7261082 (k:=15) (s:=(.st 11483350 7874049 7874049 11483350 11483346 11483351 6434129 1020101 41463)) (z:=(.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7261082 7293850 (k:=15) (s:=(.st 11535425 7909767 7909767 11535415 11535440 11535425 6462443 1024740 41649)) (z:=(.st 2 11587555 7945401 11587545 11587555 11587521 6492109 1029345 41833)) (by decide +kernel) rfl rfl)
    (leaf 7293850 7326618 (k:=15) (s:=(.st 2 11587555 7945401 11587545 11587555 11587521 6492109 1029345 41833)) (z:=(.st 7981047 2 7981047 11639515 11639516 11639507 6521567 1034013 42009)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 7326618 7359386 (k:=15) (s:=(.st 7981047 2 7981047 11639515 11639516 11639507 6521567 1034013 42009)) (z:=(.st 11691550 11691554 8016801 11691550 11691554 11691537 6550349 1038638 42206)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7359386 7392154 (k:=15) (s:=(.st 11691550 11691554 8016801 11691550 11691554 11691537 6550349 1038638 42206)) (z:=(.st 11743615 11743620 8052432 11743615 11743620 11743446 6580444 1043240 42406)) (by decide +kernel) rfl rfl)
    (leaf 7392154 7424922 (k:=15) (s:=(.st 11743615 11743620 8052432 11743615 11743620 11743446 6580444 1043240 42406)) (z:=(.st 11795535 2 8088252 11795535 11795532 11795509 6608576 1047908 42600)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 7424922 7457690 (k:=15) (s:=(.st 11795535 2 8088252 11795535 11795532 11795509 6608576 1047908 42600)) (z:=(.st 11847829 2 8123979 11847825 11847829 11847792 6637046 1052468 42783)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7457690 7490458 (k:=15) (s:=(.st 11847829 2 8123979 11847825 11847829 11847792 6637046 1052468 42783)) (z:=(.st 11899944 6666127 8159604 11899910 11899944 11899899 6666127 1057086 42977)) (by decide +kernel) rfl rfl)
    (leaf 7490458 7523226 (k:=15) (s:=(.st 11899944 6666127 8159604 11899910 11899944 11899899 6666127 1057086 42977)) (z:=(.st 11951984 8195379 8195379 11951985 11951996 11951984 6695923 1061673 43161)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 7523226 7555994 (k:=15) (s:=(.st 11951984 8195379 8195379 11951985 11951996 11951984 6695923 1061673 43161)) (z:=(.st 12004097 2 8231028 12004095 12004097 12004091 6724952 1066289 43355)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7555994 7588762 (k:=15) (s:=(.st 12004097 2 8231028 12004095 12004097 12004091 6724952 1066289 43355)) (z:=(.st 8266677 2 8266677 12056050 12056065 12056055 6754618 1070948 43537)) (by decide +kernel) rfl rfl)
    (leaf 7588762 7621530 (k:=15) (s:=(.st 8266677 2 8266677 12056050 12056065 12056055 6754618 1070948 43537)) (z:=(.st 8302332 12108131 8302332 12108130 12108131 12108118 6783608 1075586 43721)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 7621530 7654298 (k:=15) (s:=(.st 8302332 12108131 8302332 12108130 12108131 12108118 6783608 1075586 43721)) (z:=(.st 8338023 12160057 8338023 12160060 12160057 12160038 6813586 1080239 43905)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7654298 7687066 (k:=15) (s:=(.st 8338023 12160057 8338023 12160060 12160057 12160038 6813586 1080239 43905)) (z:=(.st 2 8373681 8373681 12212005 12212011 12211958 6842771 1084910 44094)) (by decide +kernel) rfl rfl)
    (leaf 7687066 7719834 (k:=15) (s:=(.st 2 8373681 8373681 12212005 12212011 12211958 6842771 1084910 44094)) (z:=(.st 8409444 12264075 8409444 12264075 12264077 12264065 6872372 1089512 44271)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 7719834 7752602 (k:=15) (s:=(.st 8409444 12264075 8409444 12264075 12264077 12264065 6872372 1089512 44271)) (z:=(.st 12316018 8445267 8445267 12316050 12316052 12316018 6901271 1094154 44455)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7752602 7785370 (k:=15) (s:=(.st 12316018 8445267 8445267 12316050 12316052 12316018 6901271 1094154 44455)) (z:=(.st 12368062 8480889 8480889 12368060 12368062 12368059 6931132 1098800 44631)) (by decide +kernel) rfl rfl)
    (leaf 7785370 7818138 (k:=15) (s:=(.st 12368062 8480889 8480889 12368060 12368062 12368059 6931132 1098800 44631)) (z:=(.st 12420090 12420107 8516553 12420090 12420107 12420034 6960343 1103455 44805)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 7818138 7850906 (k:=15) (s:=(.st 12420090 12420107 8516553 12420090 12420107 12420034 6960343 1103455 44805)) (z:=(.st 12471976 1 8552316 12471990 12472005 12471976 6989333 1108118 45003)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7850906 7883674 (k:=15) (s:=(.st 12471976 1 8552316 12471990 12472005 12471976 6989333 1108118 45003)) (z:=(.st 12524145 12524155 8587893 12524145 12524155 12524138 7018453 1112726 45197)) (by decide +kernel) rfl rfl)
    (leaf 7883674 7916442 (k:=15) (s:=(.st 12524145 12524155 8587893 12524145 12524155 12524138 7018453 1112726 45197)) (z:=(.st 8623611 12576175 8623611 12576175 12576172 12576146 7048249 1117342 45384)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 7916442 7949210 (k:=15) (s:=(.st 8623611 12576175 8623611 12576175 12576172 12576146 7048249 1117342 45384)) (z:=(.st 12628175 8659362 8659362 12628160 12628175 12628044 7077746 1121970 45573)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 7949210 7981978 (k:=15) (s:=(.st 12628175 8659362 8659362 12628160 12628175 12628044 7077746 1121970 45573)) (z:=(.st 8694999 12680330 8694999 12680330 12680325 12680327 7106788 1126551 45776)) (by decide +kernel) rfl rfl)
    (leaf 7981978 8014746 (k:=15) (s:=(.st 8694999 12680330 8694999 12680330 12680325 12680327 7106788 1126551 45776)) (z:=(.st 12732321 2 8730894 12732315 12732321 12732302 7135258 1131179 45966)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 8014746 8047514 (k:=15) (s:=(.st 12732321 2 8730894 12732315 12732321 12732302 7135258 1131179 45966)) (z:=(.st 12784422 12784425 8766531 12784425 12784422 12784376 7163897 1135812 46159)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8047514 8080282 (k:=15) (s:=(.st 12784422 12784425 8766531 12784425 12784422 12784376 7163897 1135812 46159)) (z:=(.st 12836348 8802324 8802324 12836340 12836348 12836274 7193147 1140472 46341)) (by decide +kernel) rfl rfl)
    (leaf 8080282 8113050 (k:=15) (s:=(.st 12836348 8802324 8802324 12836340 12836348 12836274 7193147 1140472 46341)) (z:=(.st 8838054 12888400 8838054 12888385 12888400 12888381 7221448 1145108 46537)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8113050 8145818 (k:=15) (s:=(.st 8838054 12888400 8838054 12888385 12888400 12888381 7221448 1145108 46537)) (z:=(.st 2 12940495 8873751 12940495 12940501 12940488 7250542 1149721 46721)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8145818 8178586 (k:=15) (s:=(.st 2 12940495 8873751 12940495 12940501 12940488 7250542 1149721 46721)) (z:=(.st 7279168 1 8909382 12992595 12992588 12992551 7279168 1154359 46914)) (by decide +kernel) rfl rfl)
    (leaf 8178586 8211354 (k:=15) (s:=(.st 7279168 1 8909382 12992595 12992588 12992551 7279168 1154359 46914)) (z:=(.st 13044591 13044590 8945151 13044590 13044591 13044559 7307768 1158994 47116)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 8211354 8244122 (k:=15) (s:=(.st 13044591 13044590 8945151 13044590 13044591 13044559 7307768 1158994 47116)) (z:=(.st 2 13096732 8980767 13096755 13096748 13096732 7336277 1163617 47303)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8244122 8276890 (k:=15) (s:=(.st 2 13096732 8980767 13096755 13096748 13096732 7336277 1163617 47303)) (z:=(.st 13148755 2 9016533 13148755 13148751 13148729 7364474 1168265 47505)) (by decide +kernel) rfl rfl)
    (leaf 8276890 8309658 (k:=15) (s:=(.st 13148755 2 9016533 13148755 13148751 13148729 7364474 1168265 47505)) (z:=(.st 13200750 13200754 9052368 13200750 13200754 13200682 7393412 1172891 47695)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 8309658 8342426 (k:=15) (s:=(.st 13200750 13200754 9052368 13200750 13200754 13200682 7393412 1172891 47695)) (z:=(.st 13252869 13252865 9088038 13252865 13252869 13252844 7422818 1177496 47875)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8342426 8375194 (k:=15) (s:=(.st 13252869 13252865 9088038 13252865 13252869 13252844 7422818 1177496 47875)) (z:=(.st 9123921 2 9123921 13304525 13304529 13304522 7453043 1182173 48087)) (by decide +kernel) rfl rfl)
    (leaf 8375194 8407962 (k:=15) (s:=(.st 9123921 2 9123921 13304525 13304529 13304522 7453043 1182173 48087)) (z:=(.st 13356609 2 9159663 13356610 13356609 13356607 7482163 1186774 48279)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 8407962 8440730 (k:=15) (s:=(.st 13356609 2 9159663 13356610 13356609 13356607 7482163 1186774 48279)) (z:=(.st 13408635 13408654 9195504 13408635 13408654 13408604 7511309 1191382 48463)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8440730 8473498 (k:=15) (s:=(.st 13408635 13408654 9195504 13408635 13408654 13408604 7511309 1191382 48463)) (z:=(.st 9231192 13460845 9231192 13460845 13460846 13460799 7540832 1195959 48636)) (by decide +kernel) rfl rfl)
    (leaf 8473498 8481690 (k:=13) (s:=(.st 9231192 13460845 9231192 13460845 13460846 13460799 7540832 1195959 48636)) (z:=(.st 13473895 9240159 9240159 13473895 13473908 13473823 7547839 1197106 48681)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8481690 8485786 (k:=12) (s:=(.st 13473895 9240159 9240159 13473895 13473908 13473823 7547839 1197106 48681)) (z:=(.st 2 13480474 9244602 13480455 13480474 13480456 7551154 1197672 48705)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8485786 8487834 (k:=11) (s:=(.st 2 13480474 9244602 13480455 13480474 13480456 7551154 1197672 48705)) (z:=(.st 13483712 13483735 9246813 13483735 13483743 13483712 7552922 1197961 48717)) (by decide +kernel) rfl rfl)
    (leaf 8487834 8488858 (k:=10) (s:=(.st 13483712 13483735 9246813 13483735 13483743 13483712 7552922 1197961 48717)) (z:=(.st 9247944 13485367 9247944 13485350 13485367 13485351 7553858 1198104 48720)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 8488858 8489114 (k:=8) (s:=(.st 9247944 13485367 9247944 13485350 13485367 13485351 7553858 1198104 48720)) (z:=(.st 13485773 9248229 9248229 13485770 13485773 13485769 7553936 1198139 48722)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8489114 8489116 (k:=1) (s:=(.st 13485773 9248229 9248229 13485770 13485773 13485769 7553936 1198139 48722)) (z:=(.st 2 13485775 9248229 13485775 13485773 13485769 7553936 1198140 48722)) (by decide +kernel) rfl rfl)
    (leaf 8489116 8489117 (k:=0) (s:=(.st 2 13485775 9248229 13485775 13485773 13485769 7553936 1198140 48722)) (z:=(.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722)) (by decide +kernel) rfl rfl))))))))),
    (glue
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 8489117 8489118 (k:=0) (s:=(.st 13485775 9248238 9248238 13485775 13485773 13485769 7553936 1198140 48722)) (z:=(.st 9248238 13485780 9248238 13485775 13485780 13485769 7553936 1198140 48722)) (by decide +kernel) rfl rfl)
    (leaf 8489118 8489119 (k:=0) (s:=(.st 9248238 13485780 9248238 13485775 13485780 13485769 7553936 1198140 48722)) (z:=(.st 13485780 7553962 9248238 13485775 13485780 13485769 7553962 1198140 48722)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8489119 8489120 (k:=0) (s:=(.st 13485780 7553962 9248238 13485775 13485780 13485769 7553962 1198140 48722)) (z:=(.st 7553962 1 9248238 13485775 13485780 13485769 7553962 1198140 48723)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8489120 8521888 (k:=15) (s:=(.st 7553962 1 9248238 13485775 13485780 13485769 7553962 1198140 48723)) (z:=(.st 9283818 13537804 9283818 13537805 13537804 13537766 7583173 1202801 48911)) (by decide +kernel) rfl rfl)
    (leaf 8521888 8554656 (k:=15) (s:=(.st 9283818 13537804 9283818 13537805 13537804 13537766 7583173 1202801 48911)) (z:=(.st 13589829 2 9319554 13589850 13589863 13589829 7612189 1207414 49106)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8554656 8587424 (k:=15) (s:=(.st 13589829 2 9319554 13589850 13589863 13589829 7612189 1207414 49106)) (z:=(.st 9355173 13641935 9355173 13641935 13641943 13641892 7641283 1212042 49303)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8587424 8620192 (k:=15) (s:=(.st 9355173 13641935 9355173 13641935 13641943 13641892 7641283 1212042 49303)) (z:=(.st 13693999 9390879 9390879 13694000 13694016 13693999 7670819 1216630 49507)) (by decide +kernel) rfl rfl)
    (leaf 8620192 8652960 (k:=15) (s:=(.st 13693999 9390879 9390879 13694000 13694016 13693999 7670819 1216630 49507)) (z:=(.st 9426702 13746100 9426702 13746100 13746089 13746073 7700134 1221216 49689)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 8652960 8685728 (k:=15) (s:=(.st 9426702 13746100 9426702 13746100 13746089 13746073 7700134 1221216 49689)) (z:=(.st 9462336 13798180 9462336 13798180 13798183 13798158 7729787 1225819 49885)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8685728 8718496 (k:=15) (s:=(.st 9462336 13798180 9462336 13798180 13798183 13798158 7729787 1225819 49885)) (z:=(.st 9498033 13850270 9498033 13850260 13850270 13850188 7759193 1230424 50080)) (by decide +kernel) rfl rfl)
    (leaf 8718496 8751264 (k:=15) (s:=(.st 9498033 13850270 9498033 13850260 13850270 13850188 7759193 1230424 50080)) (z:=(.st 13902405 7788092 9533679 13902405 13902406 13902372 7788092 1235016 50285)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 8751264 8784032 (k:=15) (s:=(.st 13902405 7788092 9533679 13902405 13902406 13902372 7788092 1235016 50285)) (z:=(.st 9569517 13954385 9569517 13954385 13954381 13954347 7817056 1239657 50462)) (by decide +kernel) rfl rfl)
    (leaf 8784032 8816800 (k:=15) (s:=(.st 9569517 13954385 9569517 13954385 13954381 13954347 7817056 1239657 50462)) (z:=(.st 9605307 14006370 9605307 14006370 14006363 14006344 7845461 1244304 50658)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 8816800 8849568 (k:=15) (s:=(.st 9605307 14006370 9605307 14006370 14006363 14006344 7845461 1244304 50658)) (z:=(.st 14058297 14058360 9641106 14058360 14058366 14058297 7874698 1248936 50843)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8849568 8882336 (k:=15) (s:=(.st 14058297 14058360 9641106 14058360 14058366 14058297 7874698 1248936 50843)) (z:=(.st 9676797 2 9676797 14110340 14110355 14110338 7903909 1253594 51020)) (by decide +kernel) rfl rfl)
    (leaf 8882336 8915104 (k:=15) (s:=(.st 9676797 2 9676797 14110340 14110355 14110338 7903909 1253594 51020)) (z:=(.st 9712491 14162450 9712491 14162450 14162456 14162434 7933237 1258198 51205)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 8915104 8947872 (k:=15) (s:=(.st 9712491 14162450 9712491 14162450 14162456 14162434 7933237 1258198 51205)) (z:=(.st 7962877 14214424 9748086 14214420 14214424 14214376 7962877 1262860 51397)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 8947872 8980640 (k:=15) (s:=(.st 7962877 14214424 9748086 14214420 14214424 14214376 7962877 1262860 51397)) (z:=(.st 14266540 14266539 9783684 14266540 14266539 14266538 7992088 1267471 51590)) (by decide +kernel) rfl rfl)
    (leaf 8980640 9013408 (k:=15) (s:=(.st 14266540 14266539 9783684 14266540 14266539 14266538 7992088 1267471 51590)) (z:=(.st 14318633 14318635 9819342 14318635 14318633 14318623 8021312 1272082 51784)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 9013408 9046176 (k:=15) (s:=(.st 14318633 14318635 9819342 14318635 14318633 14318623 8021312 1272082 51784)) (z:=(.st 9854991 14370820 9854991 14370820 14370825 14370796 8051602 1276629 51975)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9046176 9078944 (k:=15) (s:=(.st 9854991 14370820 9854991 14370820 14370825 14370796 8051602 1276629 51975)) (z:=(.st 14422926 14422892 9890631 14422910 14422926 14422892 8080748 1281263 52153)) (by decide +kernel) rfl rfl)
    (leaf 9078944 9111712 (k:=15) (s:=(.st 14422926 14422892 9890631 14422910 14422926 14422892 8080748 1281263 52153)) (z:=(.st 9926403 14474890 9926403 14474890 14474887 14474823 8109257 1285927 52340)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 9111712 9144480 (k:=15) (s:=(.st 9926403 14474890 9926403 14474890 14474887 14474823 8109257 1285927 52340)) (z:=(.st 14527055 14527065 9962103 14527055 14527065 14527062 8137207 1290548 52523)) (by decide +kernel) rfl rfl)
    (leaf 9144480 9177248 (k:=15) (s:=(.st 14527055 14527065 9962103 14527055 14527065 14527062 8137207 1290548 52523)) (z:=(.st 2 9997761 9997761 14579045 14579047 14578993 8165807 1295198 52743)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9177248 9210016 (k:=15) (s:=(.st 2 9997761 9997761 14579045 14579047 14578993 8165807 1295198 52743)) (z:=(.st 2 10033446 10033446 14631125 14631120 14631034 8194784 1299833 52922)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9210016 9242784 (k:=15) (s:=(.st 2 10033446 10033446 14631125 14631120 14631034 8194784 1299833 52922)) (z:=(.st 10069137 2 10069137 14683190 14683193 14683174 8224333 1304436 53110)) (by decide +kernel) rfl rfl)
    (leaf 9242784 9275552 (k:=15) (s:=(.st 10069137 2 10069137 14683190 14683193 14683174 8224333 1304436 53110)) (z:=(.st 14735100 14735119 10104921 14735100 14735119 14735083 8253778 1309097 53287)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 9275552 9308320 (k:=15) (s:=(.st 14735100 14735119 10104921 14735100 14735119 14735083 8253778 1309097 53287)) (z:=(.st 14787165 14787146 10140657 14787165 14787164 14787146 8283613 1313689 53479)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9308320 9341088 (k:=15) (s:=(.st 14787165 14787146 10140657 14787165 14787164 14787146 8283613 1313689 53479)) (z:=(.st 14839235 10176354 10176354 14839235 14839230 14839231 8312408 1318321 53667)) (by decide +kernel) rfl rfl)
    (leaf 9341088 9373856 (k:=15) (s:=(.st 14839235 10176354 10176354 14839235 14839230 14839231 8312408 1318321 53667)) (z:=(.st 14891316 14891355 10212018 14891355 14891352 14891316 8340527 1322964 53855)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 9373856 9406624 (k:=15) (s:=(.st 14891316 14891355 10212018 14891355 14891352 14891316 8340527 1322964 53855)) (z:=(.st 14943502 14943478 10247679 14943435 14943502 14943478 8369608 1327571 54044)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9406624 9439392 (k:=15) (s:=(.st 14943502 14943478 10247679 14943435 14943502 14943478 8369608 1327571 54044)) (z:=(.st 10283403 14995500 10283403 14995500 14995491 14995486 8398364 1332206 54241)) (by decide +kernel) rfl rfl)
    (leaf 9439392 9472160 (k:=15) (s:=(.st 10283403 14995500 10283403 14995500 14995491 14995486 8398364 1332206 54241)) (z:=(.st 10319139 2 10319139 15047555 15047550 15047538 8427016 1336833 54435)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 9472160 9504928 (k:=15) (s:=(.st 10319139 2 10319139 15047555 15047550 15047538 8427016 1336833 54435)) (z:=(.st 10354836 15099670 10354836 15099670 15099665 15099667 8456669 1341419 54623)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9504928 9537696 (k:=15) (s:=(.st 10354836 15099670 10354836 15099670 15099665 15099667 8456669 1341419 54623)) (z:=(.st 15151584 15151587 10390689 15151580 15151584 15151587 8484827 1346083 54825)) (by decide +kernel) rfl rfl)
    (leaf 9537696 9570464 (k:=15) (s:=(.st 15151584 15151587 10390689 15151580 15151584 15151587 8484827 1346083 54825)) (z:=(.st 15203625 2 10426512 15203625 15203622 15203617 8513492 1350700 55016)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 9570464 9603232 (k:=15) (s:=(.st 15203625 2 10426512 15203625 15203622 15203617 8513492 1350700 55016)) (z:=(.st 15255595 15255597 10462308 15255595 15255597 15255559 8542274 1355338 55217)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9603232 9636000 (k:=15) (s:=(.st 15255595 15255597 10462308 15255595 15255597 15255559 8542274 1355338 55217)) (z:=(.st 15307712 10497846 10497846 15307690 15307712 15307688 8571394 1359981 55401)) (by decide +kernel) rfl rfl)
    (leaf 9636000 9668768 (k:=15) (s:=(.st 15307712 10497846 10497846 15307690 15307712 15307688 8571394 1359981 55401)) (z:=(.st 10533507 15359751 10533507 15359740 15359750 15359751 8600527 1364614 55591)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 9668768 9701536 (k:=15) (s:=(.st 10533507 15359751 10533507 15359740 15359750 15359751 8600527 1364614 55591)) (z:=(.st 10569231 15411745 10569231 15411745 15411746 15411693 8630362 1369228 55786)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9701536 9734304 (k:=15) (s:=(.st 10569231 15411745 10569231 15411745 15411746 15411693 8630362 1369228 55786)) (z:=(.st 15463775 2 10604808 15463775 15463770 15463734 8659729 1373881 55975)) (by decide +kernel) rfl rfl)
    (leaf 9734304 9767072 (k:=15) (s:=(.st 15463775 2 10604808 15463775 15463770 15463734 8659729 1373881 55975)) (z:=(.st 10640472 15515930 10640472 15515930 15515927 15515874 8689369 1378471 56154)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 9767072 9799840 (k:=15) (s:=(.st 10640472 15515930 10640472 15515930 15515927 15515874 8689369 1378471 56154)) (z:=(.st 15568080 15568084 10676163 15568080 15568084 15568058 8718112 1383068 56344)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9799840 9832608 (k:=15) (s:=(.st 15568080 15568084 10676163 15568080 15568084 15568058 8718112 1383068 56344)) (z:=(.st 10711893 15620140 10711893 15620140 15620129 15620099 8747128 1387705 56520)) (by decide +kernel) rfl rfl)
    (leaf 9832608 9865376 (k:=15) (s:=(.st 10711893 15620140 10711893 15620140 15620129 15620099 8747128 1387705 56520)) (z:=(.st 2 10747596 10747596 15672235 15672230 15672217 8776079 1392301 56725)) (by decide +kernel) rfl rfl)))))))
    (glue
    (glue
    (glue
    (glue
    (glue
    (leaf 9865376 9898144 (k:=15) (s:=(.st 2 10747596 10747596 15672235 15672230 15672217 8776079 1392301 56725)) (z:=(.st 15724215 15724203 10783392 15724215 15724212 15724203 8804744 1396940 56922)) (by decide +kernel) rfl rfl)
    (leaf 9898144 9930912 (k:=15) (s:=(.st 15724215 15724203 10783392 15724215 15724212 15724203 8804744 1396940 56922)) (z:=(.st 15776390 15776387 10819056 15776385 15776390 15776387 8833357 1401542 57113)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 9930912 9963680 (k:=15) (s:=(.st 15776390 15776387 10819056 15776385 15776390 15776387 8833357 1401542 57113)) (z:=(.st 2 10854777 10854777 15828445 15828442 15828439 8862958 1406142 57306)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 9963680 9996448 (k:=15) (s:=(.st 2 10854777 10854777 15828445 15828442 15828439 8862958 1406142 57306)) (z:=(.st 10890381 15880485 10890381 15880485 15880487 15880381 8892572 1410789 57487)) (by decide +kernel) rfl rfl)
    (leaf 9996448 10029216 (k:=15) (s:=(.st 10890381 15880485 10890381 15880485 15880487 15880381 8892572 1410789 57487)) (z:=(.st 10926072 15932550 10926072 15932550 15932574 15932521 8922563 1415386 57666)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 10029216 10061984 (k:=15) (s:=(.st 10926072 15932550 10926072 15932550 15932574 15932521 8922563 1415386 57666)) (z:=(.st 2 10961703 10961703 15984690 15984689 15984683 8951839 1419994 57852)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10061984 10094752 (k:=15) (s:=(.st 2 10961703 10961703 15984690 15984689 15984683 8951839 1419994 57852)) (z:=(.st 10997484 16036785 10997484 16036785 16036783 16036691 8981323 1424585 58036)) (by decide +kernel) rfl rfl)
    (leaf 10094752 10127520 (k:=15) (s:=(.st 10997484 16036785 10997484 16036785 16036783 16036691 8981323 1424585 58036)) (z:=(.st 16088905 16088886 11033166 16088905 16088898 16088886 9010066 1429203 58220)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 10127520 10160288 (k:=15) (s:=(.st 16088905 16088886 11033166 16088905 16088898 16088886 9010066 1429203 58220)) (z:=(.st 16141034 16141026 11068698 16141035 16141034 16141026 9039719 1433815 58411)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10160288 10193056 (k:=15) (s:=(.st 16141034 16141026 11068698 16141035 16141034 16141026 9039719 1433815 58411)) (z:=(.st 16192975 11104497 11104497 16192975 16192988 16192957 9068137 1438481 58602)) (by decide +kernel) rfl rfl)
    (leaf 10193056 10225824 (k:=15) (s:=(.st 16192975 11104497 11104497 16192975 16192988 16192957 9068137 1438481 58602)) (z:=(.st 16245250 11140197 11140197 16245235 16245250 16245174 9097166 1443023 58801)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 10225824 10258592 (k:=15) (s:=(.st 16245250 11140197 11140197 16245235 16245250 16245174 9097166 1443023 58801)) (z:=(.st 11175891 16297440 11175891 16297440 16297421 16297369 9125441 1447638 58979)) (by decide +kernel) rfl rfl)
    (leaf 10258592 10291360 (k:=15) (s:=(.st 11175891 16297440 11175891 16297440 16297421 16297369 9125441 1447638 58979)) (z:=(.st 2 16349335 11211699 16349335 16349333 16349322 9154886 1452282 59169)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10291360 10324128 (k:=15) (s:=(.st 2 16349335 11211699 16349335 16349333 16349322 9154886 1452282 59169)) (z:=(.st 16401400 16401399 11247426 16401400 16401399 16401374 9183733 1456898 59366)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10324128 10356896 (k:=15) (s:=(.st 16401400 16401399 11247426 16401400 16401399 16401374 9183733 1456898 59366)) (z:=(.st 16453563 16453503 11283108 16453550 16453563 16453503 9211891 1461510 59566)) (by decide +kernel) rfl rfl)
    (leaf 10356896 10389664 (k:=15) (s:=(.st 16453563 16453503 11283108 16453550 16453563 16453503 9211891 1461510 59566)) (z:=(.st 11318688 16505622 11318688 16505620 16505622 16505599 9241219 1466153 59751)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 10389664 10422432 (k:=15) (s:=(.st 11318688 16505622 11318688 16505620 16505622 16505599 9241219 1466153 59751)) (z:=(.st 11354271 16557675 11354271 16557675 16557674 16557662 9269923 1470802 59954)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10422432 10455200 (k:=15) (s:=(.st 11354271 16557675 11354271 16557675 16557674 16557662 9269923 1470802 59954)) (z:=(.st 2 11389929 11389929 16609665 16609663 16609626 9299173 1475453 60147)) (by decide +kernel) rfl rfl)
    (leaf 10455200 10487968 (k:=15) (s:=(.st 2 11389929 11389929 16609665 16609663 16609626 9299173 1475453 60147)) (z:=(.st 16661701 9328514 11425737 16661700 16661701 16661623 9328514 1480058 60334)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 10487968 10520736 (k:=15) (s:=(.st 16661701 9328514 11425737 16661700 16661701 16661623 9328514 1480058 60334)) (z:=(.st 16713564 16713554 11461518 16713560 16713564 16713554 9358154 1484723 60519)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10520736 10553504 (k:=15) (s:=(.st 16713564 16713554 11461518 16713560 16713564 16713554 9358154 1484723 60519)) (z:=(.st 16765639 2 11497272 16765675 16765686 16765639 9387313 1489311 60711)) (by decide +kernel) rfl rfl)
    (leaf 10553504 10586272 (k:=15) (s:=(.st 16765639 2 11497272 16765675 16765686 16765639 9387313 1489311 60711)) (z:=(.st 11532846 16817765 11532846 16817765 16817780 16817669 9415757 1493971 60902)) (by decide +kernel) rfl rfl))))))
    (glue
    (glue
    (glue
    (glue
    (leaf 10586272 10619040 (k:=15) (s:=(.st 11532846 16817765 11532846 16817765 16817780 16817669 9415757 1493971 60902)) (z:=(.st 16869874 16869864 11568432 16869870 16869874 16869864 9444773 1498596 61096)) (by decide +kernel) rfl rfl)
    (leaf 10619040 10651808 (k:=15) (s:=(.st 16869874 16869864 11568432 16869870 16869874 16869864 9444773 1498596 61096)) (z:=(.st 16921955 11604192 11604192 16921955 16921947 16921916 9474166 1503196 61278)) (by decide +kernel) rfl rfl))
    (glue
    (leaf 10651808 10684576 (k:=15) (s:=(.st 16921955 11604192 11604192 16921955 16921947 16921916 9474166 1503196 61278)) (z:=(.st 16974095 2 11639856 16974095 16974090 16974078 9502337 1507821 61473)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10684576 10717344 (k:=15) (s:=(.st 16974095 2 11639856 16974095 16974090 16974078 9502337 1507821 61473)) (z:=(.st 17026175 2 11675487 17026175 17026184 17026174 9532016 1512440 61651)) (by decide +kernel) rfl rfl)
    (leaf 10717344 10750112 (k:=15) (s:=(.st 17026175 2 11675487 17026175 17026184 17026174 9532016 1512440 61651)) (z:=(.st 2 17078194 11711226 17078175 17078194 17078171 9561344 1517088 61822)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 10750112 10782880 (k:=15) (s:=(.st 2 17078194 11711226 17078175 17078194 17078171 9561344 1517088 61822)) (z:=(.st 11746899 17130250 11746899 17130250 17130239 17130124 9590321 1521742 61996)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10782880 10815648 (k:=15) (s:=(.st 11746899 17130250 11746899 17130250 17130239 17130124 9590321 1521742 61996)) (z:=(.st 17182207 17182210 11782572 17182210 17182207 17182176 9619844 1526404 62170)) (by decide +kernel) rfl rfl)
    (leaf 10815648 10848416 (k:=15) (s:=(.st 17182207 17182210 11782572 17182210 17182207 17182176 9619844 1526404 62170)) (z:=(.st 11818263 17234285 11818263 17234285 17234273 17234162 9648314 1531040 62369)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 10848416 10881184 (k:=15) (s:=(.st 11818263 17234285 11818263 17234285 17234273 17234162 9648314 1531040 62369)) (z:=(.st 2 11853939 11853939 17286355 17286360 17286357 9677317 1535659 62558)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10881184 10913952 (k:=15) (s:=(.st 2 11853939 11853939 17286355 17286360 17286357 9677317 1535659 62558)) (z:=(.st 2 17338360 11889609 17338360 17338349 17338299 9707113 1540298 62739)) (by decide +kernel) rfl rfl)
    (leaf 10913952 10946720 (k:=15) (s:=(.st 2 17338360 11889609 17338360 17338349 17338299 9707113 1540298 62739)) (z:=(.st 17390445 17390464 11925192 17390445 17390464 17390417 9736337 1544937 62919)) (by decide +kernel) rfl rfl)))))
    (glue
    (glue
    (glue
    (leaf 10946720 10979488 (k:=15) (s:=(.st 17390445 17390464 11925192 17390445 17390464 17390417 9736337 1544937 62919)) (z:=(.st 17442537 17442546 11960904 17442520 17442537 17442546 9765418 1549554 63103)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 10979488 11012256 (k:=15) (s:=(.st 17442537 17442546 11960904 17442520 17442537 17442546 9765418 1549554 63103)) (z:=(.st 2 17494740 11996409 17494740 17494736 17494664 9794837 1554157 63292)) (by decide +kernel) rfl rfl)
    (leaf 11012256 11045024 (k:=15) (s:=(.st 2 17494740 11996409 17494740 17494736 17494664 9794837 1554157 63292)) (z:=(.st 17546793 9824516 12031962 17546820 17546830 17546793 9824516 1558769 63491)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 11045024 11077792 (k:=15) (s:=(.st 17546793 9824516 12031962 17546820 17546830 17546793 9824516 1558769 63491)) (z:=(.st 17598867 2 12067644 17598860 17598861 17598867 9853909 1563395 63681)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11077792 11094176 (k:=14) (s:=(.st 17598867 2 12067644 17598860 17598861 17598867 9853909 1563395 63681)) (z:=(.st 17624816 17624855 12085587 17624855 17624859 17624816 9868274 1565717 63768)) (by decide +kernel) rfl rfl)
    (leaf 11094176 11095200 (k:=10) (s:=(.st 17624816 17624855 12085587 17624855 17624859 17624816 9868274 1565717 63768)) (z:=(.st 17626480 12086703 12086703 17626480 17626497 17626444 9869119 1565860 63775)) (by decide +kernel) rfl rfl))))
    (glue
    (glue
    (leaf 11095200 11095712 (k:=9) (s:=(.st 17626480 12086703 12086703 17626480 17626497 17626444 9869119 1565860 63775)) (z:=(.st 17627302 9869743 12087261 17627280 17627302 17627258 9869743 1565932 63777)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11095712 11095968 (k:=8) (s:=(.st 17627302 9869743 12087261 17627280 17627302 17627258 9869743 1565932 63777)) (z:=(.st 2 12087543 12087543 17627695 17627701 17627698 9869821 1565970 63779)) (by decide +kernel) rfl rfl)
    (leaf 11095968 11096096 (k:=7) (s:=(.st 2 12087543 12087543 17627695 17627701 17627698 9869821 1565970 63779)) (z:=(.st 2 12087678 12087678 17627905 17627904 17627907 9869938 1565987 63779)) (by decide +kernel) rfl rfl)))
    (glue
    (leaf 11096096 11096128 (k:=5) (s:=(.st 2 12087678 12087678 17627905 17627904 17627907 9869938 1565987 63779)) (z:=(.st 17627960 17627951 12087711 17627955 17627960 17627951 9869977 1565992 63779)) (by decide +kernel) rfl rfl)
    (glue
    (leaf 11096128 11096136 (k:=3) (s:=(.st 17627960 17627951 12087711 17627955 17627960 17627951 9869977 1565992 63779)) (z:=(.st 17627962 12087717 12087717 17627970 17627974 17627962 9869977 1565993 63779)) (by decide +kernel) rfl rfl)
    (leaf 11096136 11096137 (k:=0) (s:=(.st 17627962 12087717 12087717 17627970 17627974 17627962 9869977 1565993 63779)) (z:=(.st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779)) (by decide +kernel) rfl rfl))))))))⟩
end Replay
namespace Replay
theorem start_ok : step^[3455964] initial = seed := allSpans.1.eq
theorem before_ok : step^[5029153] seed = before := allSpans.2.1.eq
theorem loop_ok : Moves 1 seed (step^[7636173] seed) := by
  have eq : step^[7636173] seed =
      .st 12087717 17627975 12087717 17627975 17627974 17627962 9869977 1565993 63779 :=
    (glue allSpans.2.1 allSpans.2.2).eq
  rw [eq]
  exact Moves.mk (a:=3769407) (b:=5495855) (c:=3769407) (d:=5495855) (e:=5495854) (f:=5495842)
    (g:=3083197) (h:=488452) (i:=19827) (a':=12087717) (b':=17627975) (by decide) (by decide)

theorem safe_offset {n m : ℕ} {s z : R} (hs : Span n m s z) (j : ℕ)
    (le : n+j ≤ m) : Safe (n+j) (step^[j] s) := by
  have h := hs.safe (n+j) (by omega) le
  rw [Nat.add_sub_cancel_left] at h
  exact h

theorem first_part (j : ℕ) (hj : j ≤ 3455964) :
    Safe (4000+j) (step^[j] initial) := by
  exact safe_offset allSpans.1 j (by omega)

theorem first_cycle (j : ℕ) (hj : j < 7636173) :
    Safe (3459964+j) (step^[j] seed) := by
  exact safe_offset (glue allSpans.2.1 allSpans.2.2) j (by omega)

theorem after_start (j : ℕ) :
    Safe (3459964+j) (step^[j] seed) := by
  have h := safe_move (first_cycle (j%7636173) (Nat.mod_lt _ (by decide)))
    (repeat_cycle loop_ok (j/7636173) (j%7636173))
  rw [Nat.add_assoc, Nat.mod_add_div] at h
  exact h

theorem safe_all (j : ℕ) : Safe (4000+j) (step^[j] initial) := by
  by_cases hj : j ≤ 3455964
  · exact first_part j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hj)
  rw [Nat.add_comm 3455964 k, Function.iterate_add_apply, start_ok, show 4000 + (k + 3455964) = 3459964+k by omega]
  exact after_start k

theorem conditional (h : follows) : type_of% @OMA.S_oeis_a361504.main :=
  finish start_ok before_ok loop_ok h
end Replay

theorem OMA.solution : type_of% @OMA.S_oeis_a361504.main := by
  exact Replay.conditional (Replay.follows_of_bounds Replay.safe_all A361504Closure.external)
