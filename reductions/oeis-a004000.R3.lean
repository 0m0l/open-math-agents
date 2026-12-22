import OMAStatements.S_oeis_a004000

/-!
# RATS on the three cycles of doubling modulo nine

Reversing or sorting decimal digits preserves their sum, so RATS doubles the residue modulo
nine. Once the digits are sorted, every trajectory visits residue zero, three, or one within
five further steps. The corresponding first return times are one, two, and six.
Multiples of three can only satisfy the periodic alternative.

For the third class the meeting test is an explicit family of decimal words. Write A(k) for
12 followed by k+2 threes and four fours, and B(k) for 55 followed by k+2 sixes and four
sevens. The block calculations below prove that RATS takes A(k) to B(k) and B(k) to A(k+1).
The orbit of one visits A(2) at step 20. In particular the same orbit visits A(3t+4)
at step 24+6t, when it returns to residue one.

Credit to @teamwong111.
-/

namespace OMA.R_oeis_a004000_R3

open OMA.S_oeis_a004000

/-- Multiples of 9 form an invariant class. -/
def H1 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 0 →
    ∃ i p : ℕ, 0 < p ∧ rats^[i + p] m = rats^[i] m

/-- On residue 3 the first return occurs after two steps. -/
def H2 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 3 →
    ∃ i p : ℕ, 0 < p ∧ (rats^[2])^[i + p] m = (rats^[2])^[i] m

/-- A sorted start of residue one, sampled every six steps, reaches one of the explicit
growing words or repeats. Natural-number digit lists below start at the units digit. -/
def H3 : Prop := ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 1 →
    (∃ i t : ℕ, (rats^[6])^[i] m = Nat.ofDigits 10
      ([4, 4, 4, 4] ++ (List.replicate (3 * t + 4) 3 ++ [3, 3, 2, 1]))) ∨
    (∃ i p : ℕ, 0 < p ∧ (rats^[6])^[i + p] m = (rats^[6])^[i] m)

theorem permuted_digits_mod_nine (n : ℕ) (l : List ℕ) (h : l.Perm (Nat.digits 10 n)) :
    Nat.ofDigits 10 l ≡ n [MOD 9] := by
  trans l.sum
  · simpa only [show 10 % 9 = 1 by decide, Nat.ofDigits_one] using Nat.ofDigits_modEq 10 9 l
  · rw [h.sum_eq]
    exact (Nat.modEq_nine_digits_sum n).symm

theorem rats_mod_nine (n : ℕ) : rats n ≡ 2 * n [MOD 9] := by
  have hr : rev n ≡ n [MOD 9] := permuted_digits_mod_nine _ _ (List.reverse_perm _)
  have hs (a : ℕ) : sortDigits a ≡ a [MOD 9] :=
    permuted_digits_mod_nine _ _ ((List.reverse_perm _).trans (List.mergeSort_perm _ _))
  simpa only [rats, two_mul] using (hs (n + rev n)).trans ((Nat.ModEq.refl n).add hr)

theorem iterate_mod_nine (k m : ℕ) : rats^[k] m ≡ 2 ^ k * m [MOD 9] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      (rats_mod_nine _).trans (ih.mul_left 2)

theorem three_dvd_iterate_iff (k m : ℕ) : 3 ∣ rats^[k] m ↔ 3 ∣ m := by
  rw [(iterate_mod_nine k m).dvd_iff (by decide : 3 ∣ 9), Nat.prime_three.dvd_mul]
  have hn : ¬ 3 ∣ 2 ^ k := fun hk =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hk)
  simp [hn]

theorem disjoint_from_one (m : ℕ) (hm : 3 ∣ m) (i j : ℕ) :
    rats^[i] m ≠ rats^[j] 1 := by
  intro h
  have hd := (three_dvd_iterate_iff i m).2 hm
  rw [h] at hd
  exact (by decide : ¬ 3 ∣ 1) ((three_dvd_iterate_iff j 1).1 hd)

theorem reaches_residue (m : ℕ) :
    ∃ k : ℕ, k < 6 ∧ ((rats^[k] m) % 9 = 0 ∨ (rats^[k] m) % 9 = 3 ∨ (rats^[k] m) % 9 = 1) := by
  have h (k : ℕ) : (rats^[k] m) % 9 = ((2 ^ k) % 9 * (m % 9)) % 9 :=
    (iterate_mod_nine k m).trans (Nat.mul_mod _ _ _)
  have phases : ∀ r : Fin 9, ∃ k : Fin 6,
      let s := ((2 ^ (k : ℕ)) % 9 * (r : ℕ)) % 9
      s = 0 ∨ s = 3 ∨ s = 1 := by decide
  obtain ⟨k, hk⟩ := phases ⟨m % 9, Nat.mod_lt _ (by decide)⟩
  exact ⟨k, k.isLt, by simpa only [h] using hk⟩

theorem lift_repeat (m k d i p : ℕ) (hd : 0 < d) (hp : 0 < p)
    (h : (rats^[d])^[i + p] (rats^[k] m) = (rats^[d])^[i] (rats^[k] m)) :
    ∃ a q : ℕ, 0 < q ∧ rats^[a + q] m = rats^[a] m := by
  refine ⟨d * i + k, d * p, Nat.mul_pos hd hp, ?_⟩
  rw [← Function.iterate_mul, ← Function.iterate_mul, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply] at h
  simpa only [Nat.mul_add, Nat.add_right_comm] using h

theorem sort_digits_desc (a : ℕ) : (Nat.digits 10 (sortDigits a)).SortedGE := by
  let l := (Nat.digits 10 a).mergeSort (fun x y => decide (x ≤ y))
  have hl : l.SortedLE := List.sortedLE_mergeSort
  have hb : ∀ x ∈ l.reverse, x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by decide : 1 < 10)
      ((List.mergeSort_perm _ _).mem_iff.mp (List.mem_reverse.mp hx))
  have he := (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) l.reverse.length).1
    (x := l.reverse) ⟨rfl, hb⟩
  have pre : List.IsPrefix (Nat.digits 10 (sortDigits a)) l.reverse :=
    ⟨_, he⟩
  exact (hl.reverse.pairwise.sublist pre.sublist).sortedGE

theorem digits_word (l : List ℕ) (h : ∀ x ∈ l, 0 < x ∧ x < 10) :
    Nat.digits 10 (Nat.ofDigits 10 l) = l :=
  Nat.digits_ofDigits 10 (by decide) l (fun x hx => (h x hx).2)
    (fun hn => Nat.ne_of_gt (h _ (List.getLast_mem hn)).1)

theorem rats_word (l s t : List ℕ) (hl : ∀ x ∈ l, 0 < x ∧ x < 10)
    (hs : ∀ x ∈ s, 0 < x ∧ x < 10)
    (ha : Nat.ofDigits 10 l + Nat.ofDigits 10 l.reverse = Nat.ofDigits 10 s)
    (hp : s.Perm t) (ht : t.Pairwise (· ≤ ·)) :
    rats (Nat.ofDigits 10 l) = Nat.ofDigits 10 t.reverse := by
  unfold rats rev sortDigits
  rw [digits_word l hl, ha, digits_word s hs]
  have hsort := ((List.mergeSort_perm s (fun x y => decide (x ≤ y))).trans hp).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≤ ·) s) ht
  rw [hsort]

theorem sorted_blocks (lo hi : List ℕ) (d k : ℕ) (hl : lo.Pairwise (· ≤ ·))
    (hh : hi.Pairwise (· ≤ ·)) (hld : ∀ x ∈ lo, x ≤ d) (hdh : ∀ x ∈ hi, d ≤ x) :
    (lo ++ (List.replicate k d ++ hi)).Pairwise (· ≤ ·) := by
  apply List.pairwise_append.mpr
  refine ⟨hl, List.pairwise_append.mpr ⟨List.pairwise_replicate_of_refl, hh, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [(List.mem_replicate.mp ha).2]
    exact hdh b hb
  · intro a ha b hb
    rcases List.mem_append.mp hb with hb | hb
    · rw [(List.mem_replicate.mp hb).2]
      exact hld a ha
    · exact (hld a ha).trans (hdh b hb)

theorem repdigit_value (k d : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate k d) + d = 10 ^ k * d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    nlinarith only [ih]

theorem block_value (l h : List ℕ) (k d : ℕ) :
    9 * Nat.ofDigits 10 (l ++ (List.replicate k d ++ h)) + 10 ^ l.length * d =
    9 * Nat.ofDigits 10 l + 10 ^ l.length * (10 ^ k * (9 * Nat.ofDigits 10 h + d)) := by
  simp only [Nat.ofDigits_append, List.length_replicate]
  have hr := congrArg (fun v : ℕ => 10 ^ l.length * v) (repdigit_value k d)
  nlinarith only [hr]

/-- A decimal word with a repeated middle digit is affine in ten to the power of the
run length. The values at lengths zero and one determine every other value. -/
theorem block_interpolate (l h : List ℕ) (d k : ℕ) :
    let v := fun j => Nat.ofDigits 10 (l ++ (List.replicate j d ++ h))
    9 * v k + v 1 + 10 ^ k * v 0 = 10 ^ k * v 1 + 10 * v 0 := by
  intro v
  let slope := 10 ^ l.length * (9 * Nat.ofDigits 10 h + d)
  have line (j : ℕ) :
      9 * v j + 10 ^ l.length * d = 9 * Nat.ofDigits 10 l + 10 ^ j * slope := by
    simpa only [v, slope, Nat.mul_left_comm] using block_value l h j d
  have h0 := line 0
  have h1 := line 1
  have hk := line k
  simp only [pow_zero, one_mul, pow_one] at h0 h1
  have hs : v 1 = v 0 + slope := by omega
  rw [hs, Nat.mul_add]
  omega

theorem block_add (l₁ h₁ l₂ h₂ l₃ h₃ : List ℕ) (d₁ d₂ d₃ k : ℕ) :
    let v := fun (l h : List ℕ) (d j : ℕ) => Nat.ofDigits 10 (l ++ (List.replicate j d ++ h))
    v l₁ h₁ d₁ 0 + v l₂ h₂ d₂ 0 = v l₃ h₃ d₃ 0 →
    v l₁ h₁ d₁ 1 + v l₂ h₂ d₂ 1 = v l₃ h₃ d₃ 1 →
    v l₁ h₁ d₁ k + v l₂ h₂ d₂ k = v l₃ h₃ d₃ k := by
  intro v h0 h1
  have line (l h : List ℕ) (d : ℕ) :
      9 * v l h d k + v l h d 1 + 10 ^ k * v l h d 0 =
        10 ^ k * v l h d 1 + 10 * v l h d 0 :=
    block_interpolate l h d k
  have hx := line l₁ h₁ d₁
  have hy := line l₂ h₂ d₂
  have hz := line l₃ h₃ d₃
  rw [← h0, ← h1, Nat.mul_add, Nat.mul_add, Nat.mul_add] at hz
  omega

theorem block_members (l h : List ℕ) (d k : ℕ)
    (hp : ∀ x ∈ l ++ (d :: h), 0 < x ∧ x < 10) :
    ∀ x ∈ l ++ (List.replicate k d ++ h), 0 < x ∧ x < 10 := by
  intro x hx
  apply hp
  simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hx ⊢
  tauto

/-- Check the reverse sum at two run lengths, and check the permutation and order
of the fixed boundary digits. These checks certify a whole family of RATS steps. -/
theorem rats_blocks (l h s t a b : List ℕ) (d e k : ℕ)
    (hl : ∀ x ∈ l ++ (d :: h), 0 < x ∧ x < 10)
    (hs : ∀ x ∈ s ++ (e :: t), 0 < x ∧ x < 10)
    (samples : ∀ j : Fin 2, Nat.ofDigits 10 (l ++ (List.replicate (j : ℕ) d ++ h)) +
      Nat.ofDigits 10 (h.reverse ++ (List.replicate (j : ℕ) d ++ l.reverse)) =
      Nat.ofDigits 10 (s ++ (List.replicate (j : ℕ) e ++ t)))
    (hp : (s ++ t).Perm (a ++ b))
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (hal : ∀ x ∈ a, x ≤ e) (hbl : ∀ x ∈ b, e ≤ x) :
    rats (Nat.ofDigits 10 (l ++ (List.replicate k d ++ h))) =
      Nat.ofDigits 10 (b.reverse ++ (List.replicate k e ++ a.reverse)) := by
  have perm : (s ++ (List.replicate k e ++ t)).Perm (a ++ (List.replicate k e ++ b)) := by
    apply List.perm_iff_count.mpr
    intro x
    have hx := List.perm_iff_count.mp hp x
    simp only [List.count_append] at hx ⊢
    omega
  have hsum := block_add l h h.reverse l.reverse s t d d e k (samples 0) (samples 1)
  have step := rats_word _ _ _ (block_members l h d k hl) (block_members s t e k hs)
    (by simpa only [List.reverse_append, List.reverse_replicate, List.append_assoc] using hsum)
    perm (sorted_blocks a b e k ha hb hal hbl)
  simpa only [List.reverse_append, List.reverse_replicate, List.append_assoc] using step

theorem creeper_first_step (k : ℕ) :
    rats (Nat.ofDigits 10 ([4, 4, 4, 4] ++ (List.replicate k 3 ++ [3, 3, 2, 1]))) =
      Nat.ofDigits 10 ([7, 7, 7, 7] ++ (List.replicate k 6 ++ [6, 6, 5, 5])) := by
  have h := rats_blocks [4, 4, 4, 4] [3, 3, 2, 1] [5, 6, 7, 7] [7, 7, 6, 5]
    [5, 5, 6, 6] [7, 7, 7, 7] 3 6 k (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append] using h

theorem creeper_second_step (k : ℕ) :
    rats (Nat.ofDigits 10 ([7, 7, 7, 7] ++ (List.replicate k 6 ++ [6, 6, 5, 5]))) =
      Nat.ofDigits 10 ([4, 4, 4, 4] ++ (List.replicate (k + 1) 3 ++ [3, 3, 2, 1])) := by
  have h := rats_blocks [7, 7, 7, 7] [6, 6, 5, 5] [2, 3, 4, 4] [4, 4, 3, 3, 1]
    [1, 2, 3, 3, 3] [4, 4, 4, 4] 6 3 k (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa only [List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
    List.replicate_succ', List.append_assoc] using h

set_option maxRecDepth 10000 in
theorem creeper_entry : rats^[20] 1 = 1233334444 := by
  let f := fun n => Nat.ofDigits 10
      ((Nat.digits 10 (n + rev n)).insertionSort (· ≤ ·)).reverse
  have hr : rats = f := by
    funext n
    unfold rats sortDigits
    rw [List.mergeSort_eq_insertionSort]
  rw [hr]
  have step {k a b : ℕ} (h : f^[k] 1 = a) (h' : f a = b) : f^[k+1] 1 = b := by
    rwa [Function.iterate_succ_apply', h]
  have h : f^[0] 1 = 1 := rfl
  have h := step (b := 2) h (by decide)
  have h := step (b := 4) h (by decide)
  have h := step (b := 8) h (by decide)
  have h := step (b := 16) h (by decide)
  have h := step (b := 77) h (by decide)
  have h := step (b := 145) h (by decide)
  have h := step (b := 668) h (by decide)
  have h := step (b := 1345) h (by decide)
  have h := step (b := 6677) h (by decide)
  have h := step (b := 13444) h (by decide)
  have h := step (b := 55778) h (by decide)
  have h := step (b := 133345) h (by decide)
  have h := step (b := 666677) h (by decide)
  have h := step (b := 1333444) h (by decide)
  have h := step (b := 5567777) h (by decide)
  have h := step (b := 12333445) h (by decide)
  have h := step (b := 66666677) h (by decide)
  have h := step (b := 133333444) h (by decide)
  have h := step (b := 556667777) h (by decide)
  exact step h (by decide)

theorem creeper_reached (A B : ℕ → ℕ) (hbase : A 2 = 1233334444)
    (hfirst : ∀ k, rats (A k) = B k) (hsecond : ∀ k, rats (B k) = A (k + 1))
    (k : ℕ) : A (k + 2) = rats^[20 + 2 * k] 1 := by
  induction k with
  | zero => exact hbase.trans creeper_entry.symm
  | succ k ih =>
    rw [show 20 + 2 * (k + 1) = 2 + (20 + 2 * k) by omega,
      Function.iterate_add_apply, ← ih]
    change A (k + 2 + 1) = rats (rats (A (k + 2)))
    rw [hfirst, hsecond]

theorem phase_one_creeper (t : ℕ) :
    Nat.ofDigits 10 ([4, 4, 4, 4] ++ (List.replicate (3 * t + 4) 3 ++ [3, 3, 2, 1])) =
      rats^[24 + 6 * t] 1 := by
  have h := creeper_reached
    (fun j => Nat.ofDigits 10 ([4, 4, 4, 4] ++ (List.replicate j 3 ++ [3, 3, 2, 1])))
    (fun j => Nat.ofDigits 10 ([7, 7, 7, 7] ++ (List.replicate j 6 ++ [6, 6, 5, 5])))
    (by decide) creeper_first_step creeper_second_step (3 * t + 2)
  rw [show 24 + 6 * t = 20 + 2 * (3 * t + 2) by omega]
  exact h

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a004000.main := by
  intro h1 h2 h3 m _
  obtain ⟨k, _, hphase⟩ := reaches_residue (rats m)
  rw [← Function.iterate_succ_apply] at hphase
  have hsorted : (Nat.digits 10 (rats^[k + 1] m)).SortedGE := by
    rw [Function.iterate_succ_apply']
    exact sort_digits_desc _
  rcases hphase with hz | ht | hu
  · obtain ⟨i, p, hp, h⟩ := h1 _ hsorted hz
    exact Or.inr (lift_repeat m (k + 1) 1 i p (by decide) hp (by simpa using h))
  · obtain ⟨i, p, hp, h⟩ := h2 _ hsorted ht
    exact Or.inr (lift_repeat m (k + 1) 2 i p (by decide) hp h)
  · rcases h3 _ hsorted hu with ⟨i, t, h⟩ | ⟨i, p, hp, h⟩
    · refine Or.inl ⟨6 * i + (k + 1), 24 + 6 * t, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_mul]
      exact h.trans (phase_one_creeper t)
    · exact Or.inr (lift_repeat m (k + 1) 6 i p (by decide) hp h)

end OMA.R_oeis_a004000_R3
