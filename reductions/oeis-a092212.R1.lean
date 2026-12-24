import OMAStatements.S_oeis_a092212

-- Credit: @Cameron-Lyons
/-!
## Infinitely many binary reverse-and-add classes with palindrome-free companions

We prove unconditionally that A092210 has infinitely many true terms
and that the least companion of A092212 exists at infinitely many
indices. The construction uses a variable number of copies of the
three-bit blocks 100 and 110. A four-step induction rules out palindromes
and computes the exact power of two dividing a deficit at a crossing.
Two orbits which ever meet have identical late crossings, so a different
number of repetitions gives a different class.

For the remaining indices, H1 and H2 concern returns to much smaller
sets. We only need palindromes p divisible by three for which 3p fails
to be a palindrome, separated by parity of the number of bits in p.
There are at most four palindrome visits in any run at spacing two.
Indeed, two steps on a palindrome triple it. Multiplication by 81
preserves the bottom three bits but cannot preserve the top three.
The lemma converse checks necessity of the two remaining conditions.

Sources include Klaus Brockhaus, OEIS A092212, A092210, A092215
(conjecture 1), and his 2001 note https://oeis.org/A058042/a058042.txt .
See also A.H.M. Smeets's growing-block description at OEIS A075252.
The word lemmas and crossing argument extend my A092210 submission
(LeftToSolve receipt 114812). The proof does not assume any of the
experimentally guessed class representatives.
-/

namespace OMA.R_oeis_a092212_R1

open OMA.S_oeis_a092212 Nat

lemma ones_value (k : ℕ) :
    ofDigits 2 (List.replicate k 1) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, ofDigits_cons, pow_succ, ← ih]
    ring

lemma step_word (l : List ℕ) (hl : ∀ i ∈ l, i < 2)
    (hlast : ∀ h, l.getLast h ≠ 0) (x y : ℕ)
    (hx : ofDigits 2 l = x) (hy : ofDigits 2 l.reverse = y) : reverseAddBaseTwo x = x + y := by
  rw [reverseAddBaseTwo, reverseBaseTwo, ← hx, digits_ofDigits 2 (by decide) l hl hlast, hy]

lemma padded_value (d x : ℕ) : ofDigits 2 (digitsAppend 2 d x) = x := by
  rw [digitsAppend, ofDigits_append_replicate_zero, ofDigits_digits]

/-- In most significant bit first order, the word is 10, k ones, d bits
encoding a, and k zeros. The leading zero bits of the middle block matter. -/
lemma step_low (d a k q : ℕ) (ha : a < 2^d) (hq : q+1 = 2^k) :
    let x := (a + 2^d * (3*q+2))*(q+1)
    reverseAddBaseTwo x = x + (1 + 4*(q + (q+1)*ofDigits 2 (digitsAppend 2 d a).reverse)) := by
  have ones : ofDigits 2 (List.replicate k 1) = q :=
    Nat.add_right_cancel ((ones_value k).trans hq.symm)
  have len := length_digitsAppend (b := 2) (by decide) d ha
  apply step_word (((List.replicate k 0 ++ digitsAppend 2 d a) ++
    List.replicate k 1) ++ [0,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    by_cases hm : i ∈ digitsAppend 2 d a
    · exact lt_of_mem_digitsAppend (b := 2) (n := a) (by decide) d i hm
    · simp only [hm, or_false] at hi
      omega
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  · simp only [ofDigits_append, List.length_append, List.length_replicate, len,
      ofDigits_replicate_zero, padded_value, ones, ofDigits_cons, ofDigits_nil, pow_add, ← hq]
    ring
  · simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_reverse, List.length_replicate, len, ones,
      ofDigits_replicate_zero, ← hq]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      ofDigits_cons, ofDigits_nil, List.length_cons, List.length_nil]
    ring

/-- The other phase is 11, k zeros, e bits encoding b, k ones, 01. -/
lemma step_high (e b k q : ℕ) (hb : b < 2^e) (hq : q+1 = 2^k) :
    let y := 1+4*(q+(q+1)*(b+2^e*(q+1)*3))
    reverseAddBaseTwo y = y + (3+4*(q+1)*(ofDigits 2 (digitsAppend 2 e b).reverse + 2^e*(3*q+2))) := by
  have ones : ofDigits 2 (List.replicate k 1) = q :=
    Nat.add_right_cancel ((ones_value k).trans hq.symm)
  have len := length_digitsAppend (b := 2) (by decide) e hb
  apply step_word (((([1,0] ++ List.replicate k 1) ++ digitsAppend 2 e b) ++
    List.replicate k 0) ++ [1,1])
  · intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil] at hi
    by_cases hm : i ∈ digitsAppend 2 e b
    · exact lt_of_mem_digitsAppend (b := 2) (n := b) (by decide) e i hm
    · simp only [hm, or_false] at hi
      omega
  · intro h
    rw [List.getLast_append_of_right_ne_nil _ _ (by decide)]
    decide
  · simp only [ofDigits_append, List.length_append, List.length_replicate, len,
      ofDigits_replicate_zero, padded_value, ones, ofDigits_cons, ofDigits_nil, pow_add, ← hq,
      List.length_cons, List.length_nil]
    ring
  · simp only [List.reverse_append, List.reverse_replicate, ofDigits_append,
      List.length_reverse, List.length_replicate, len, ones,
      ofDigits_replicate_zero, ← hq]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      ofDigits_cons, ofDigits_nil, List.length_cons, List.length_nil]
    ring

lemma doubles {x : ℕ} (pal : IsBaseTwoPalindrome x) : reverseAddBaseTwo x = x+x := by
  unfold reverseAddBaseTwo reverseBaseTwo
  unfold IsBaseTwoPalindrome at pal
  rw [← pal, ofDigits_digits]

/-- Two reverse-and-add steps can be certified by two identities between
fixed-width middle blocks, independently of the run length k. The first
step crosses a threshold which does not depend on the middle block. -/
lemma two_steps (f a b c k q : ℕ) (ha : a < 2^(f+2)) (hb : b < 2^f)
    (hab : a + 4 * ofDigits 2 (digitsAppend 2 (f+2) a).reverse = 2^(f+2) + 4*b)
    (hbc : c = 2^(f+2) + 4*(b + ofDigits 2 (digitsAppend 2 f b).reverse + 1))
    (hc : c < 2^(f+3)) (hq : q+1 = 2^k) :
    let x := (a + 2^(f+2) * (3*q+2))*(q+1)
    reverseAddBaseTwo^[2] x = (c + 2^(f+3)*(3*q+2))*(q+1) ∧
    3*2^(f+2)*(q+1)^2 ≤ reverseAddBaseTwo x ∧
    ¬ IsBaseTwoPalindrome x ∧ ¬ IsBaseTwoPalindrome (reverseAddBaseTwo x) := by
  dsimp only
  have h : reverseAddBaseTwo ((a + 2^(f+2) * (3*q+2))*(q+1)) =
      1+4*(q+(q+1)*(b+2^f*(q+1)*3)) := by
    rw [step_low _ _ k q ha hq]
    rw [pow_add] at hab ⊢
    linear_combination (q+1)*hab
  let x := (a + 2^(f+2) * (3*q+2))*(q+1)
  have eq : reverseAddBaseTwo (reverseAddBaseTwo x) = (c + 2^(f+3)*(3*q+2))*(q+1) := by
    unfold x
    rw [h, step_high _ _ k q hb hq, hbc, pow_add, pow_add]
    ring
  have cross : 3*2^(f+2)*(q+1)^2 ≤ reverseAddBaseTwo x := by
    unfold x
    rw [h, pow_add]
    nlinarith [Nat.zero_le (b*(q+1))]
  refine ⟨eq, cross, ?_, ?_⟩
  · intro pal
    rw [doubles pal] at h
    omega
  · intro pal
    rw [doubles pal] at eq
    have lt := Nat.mul_lt_mul_of_pos_right
      (Nat.add_lt_add_right hc (2^(f+3)*(3*q+2))) (Nat.succ_pos q)
    have rhs : (2^(f+3) + 2^(f+3)*(3*q+2))*(q+1) =
        2*(3*2^(f+2)*(q+1)^2) := by
      rw [pow_succ 2 (f+2)]
      ring
    rw [rhs, ← eq, ← two_mul] at lt
    exact (not_lt_of_ge (Nat.mul_le_mul_left 2 cross)) lt

/-- After four steps both runs have grown by one bit, and the
same two block certificates apply again. -/
lemma four_steps (f a b c e k q : ℕ) (hq : q+1 = 2^k)
    (h : a < 2^(f+2) ∧ b < 2^f ∧
      a + 4 * ofDigits 2 (digitsAppend 2 (f+2) a).reverse = 2^(f+2) + 4*b ∧
      c = 2^(f+2) + 4*(b + ofDigits 2 (digitsAppend 2 f b).reverse + 1) ∧
      c < 2^(f+3) ∧ e < 2^(f+1) ∧
      c + 4 * ofDigits 2 (digitsAppend 2 (f+3) c).reverse = 2^(f+3) + 4*e ∧
      2*2^(f+2)+2*a = 2^(f+3) + 4*(e + ofDigits 2 (digitsAppend 2 (f+1) e).reverse + 1)) :
    let x := (a + 2^(f+2) * (3*q+2))*(q+1)
    reverseAddBaseTwo^[4] x = (a + 2^(f+2)*(3*(2*q+1)+2))*((2*q+1)+1) ∧
    3*2^(f+2)*(q+1)^2 ≤ reverseAddBaseTwo x ∧
    ∀ j < 4, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[j] x) := by
  rcases h with ⟨ha,hb,hab,hbc,hc,he,hce,hea⟩
  obtain ⟨u, hu, p0, p1⟩ := two_steps f a b c k q ha hb hab hbc hc hq
  have hnext : 2*2^(f+2)+2*a < 2^(f+4) := by
    rw [show f+4 = f+2+2 by omega, pow_add 2 (f+2)]
    omega
  obtain ⟨v, _, p2, p3⟩ :=
    two_steps (f+1) c e (2*2^(f+2)+2*a) k q hc he hce hea hnext hq
  refine ⟨?_, hu, ?_⟩
  · change reverseAddBaseTwo^[2] (reverseAddBaseTwo^[2] _) = _
    rw [u]
    refine v.trans ?_
    simp only [pow_add]
    ring
  · intro j hj
    rw [← u] at p2 p3
    interval_cases j
    · exact p0
    · exact p1
    · exact p2
    · exact p3

/-- The two middle blocks are m copies of 100 and 110, respectively.
Lists of digits below are little-endian. -/
lemma repetitions (m : ℕ) :
    ∃ r : ℕ, 2^(3*m) = 7*r+1 ∧ ∃ u v : List ℕ,
      u.length = 3*m ∧ (∀ i ∈ u, i < 2) ∧
      ofDigits 2 u = 4*r ∧ ofDigits 2 u.reverse = r ∧
      v.length = 3*m ∧ (∀ i ∈ v, i < 2) ∧
      ofDigits 2 v = 6*r ∧ ofDigits 2 v.reverse = 3*r := by
  induction m with
  | zero => exact ⟨0, by decide, [], [], by simp⟩
  | succ m ih =>
    obtain ⟨r, hr, u, v, hu, hbu, h1, h2, hv, hbv, h3, h4⟩ := ih
    refine ⟨8*r+1, ?_, [0,0,1] ++ u, [0,1,1] ++ v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.mul_succ, pow_add, hr]
      ring
    · simp only [List.length_append, List.length_cons, List.length_nil, hu]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, h1]
      norm_num [ofDigits_cons]
      ring
    · rw [List.reverse_append, ofDigits_append, h2, List.length_reverse, hu, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.length_append, List.length_cons, List.length_nil, hv]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, h3]
      norm_num [ofDigits_cons]
      ring
    · rw [List.reverse_append, ofDigits_append, h4, List.length_reverse, hv, hr]
      norm_num [ofDigits_cons]
      ring

lemma fixed_word (w : List ℕ) {d x y : ℕ}
    (len : w.length = d) (valid : ∀ i ∈ w, i < 2)
    (lo : ofDigits 2 w = x) (hi : ofDigits 2 w.reverse = y) :
    x < 2^d ∧ ofDigits 2 (digitsAppend 2 d x).reverse = y := by
  rw [← lo]
  refine ⟨mapsTo_ofDigits (b := 2) (by decide) d ⟨len, valid⟩, ?_⟩
  rw [(setInvOn_digitsAppend_ofDigits (b := 2) (by decide) d).1
    (show w ∈ {L : List ℕ | L.length = d ∧ ∀ x ∈ L, x < 2} from ⟨len, valid⟩)]
  exact hi

/-- In most significant digit order, the four middle blocks are
(100)^(m+1)0100, 000(110)^m10, 101(110)^m01100, and 1000(100)^m00. -/
lemma family_rule (m : ℕ) :
    ∃ r : ℕ, 2^(3*m) = 7*r+1 ∧
    ∀ k q : ℕ, q+1 = 2^k →
      let x := ((68+512*r) + 2^(3*m+7)*(3*q+2))*(q+1)
      reverseAddBaseTwo^[4] x =
        ((68+512*r) + 2^(3*m+7)*(3*(2*q+1)+2))*((2*q+1)+1) ∧
      3*2^(3*m+7)*(q+1)^2 ≤ reverseAddBaseTwo x ∧
      ∀ j < 4, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[j] x) := by
  obtain ⟨r, hr, u, v, hu, hbu, h1, h2, hv, hbv, h3, h4⟩ := repetitions m
  have ha : 68+512*r < 2^(3*m+7) ∧
      ofDigits 2 (digitsAppend 2 (3*m+7) (68+512*r)).reverse = 17+120*r := by
    apply fixed_word ([0,0,1,0] ++ (u ++ [0,0,1]))
    · simp [hu, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h1, hu, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h2, hu, pow_add, hr]
      norm_num [ofDigits_cons]
      ring
  have hb : 2+24*r < 2^(3*m+5) ∧
      ofDigits 2 (digitsAppend 2 (3*m+5) (2+24*r)).reverse = 8+80*r := by
    apply fixed_word ([0,1] ++ (v ++ [0,0,0]))
    · simp [hv, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h3, hv, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h4, hv, pow_add, hr]
      norm_num [ofDigits_cons]
      ring
  have hc : 172+1312*r < 2^(3*m+8) ∧
      ofDigits 2 (digitsAppend 2 (3*m+8) (172+1312*r)).reverse = 53+360*r := by
    apply fixed_word ([0,0,1,1,0] ++ (v ++ [1,0,1]))
    · simp [hv, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h3, hv, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h4, hv, pow_add, hr]
      norm_num [ofDigits_cons]
      ring
  have he : 32+240*r < 2^(3*m+6) ∧
      ofDigits 2 (digitsAppend 2 (3*m+6) (32+240*r)).reverse = 1+16*r := by
    apply fixed_word ([0,0] ++ (u ++ [0,0,0,1]))
    · simp [hu, Nat.add_comm]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hi
      grind
    · rw [ofDigits_append, ofDigits_append, h1, hu, hr]
      norm_num [ofDigits_cons]
      ring
    · simp only [List.reverse_append, ofDigits_append, List.length_append, List.length_reverse,
        h2, hu, pow_add, hr]
      norm_num [ofDigits_cons]
  refine ⟨r, hr, ?_⟩
  intro k q hq
  apply four_steps (3*m+5) (68+512*r) (2+24*r) (172+1312*r) (32+240*r) k q hq
  refine ⟨ha.1,hb.1,?_,?_,hc.1,he.1,?_,?_⟩
  all_goals
    simp only [show 3*m+5+2 = 3*m+7 by omega, show 3*m+5+3 = 3*m+8 by omega,
      show 3*m+5+1 = 3*m+6 by omega, ha.2,hb.2,hc.2,he.2, pow_add, hr]
    ring

/-- For each n the deficit at the crossing of 3·2^(2(k+3n)+7) has
exactly k+2 trailing zeros, for every k. This separates the orbits
without assuming any particular order of their initial values. -/
lemma family (n : ℕ) :
    ∃ s : ℕ, 0 < s ∧ (∀ i, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s)) ∧
    ∀ k : ℕ, ∃ w : ℕ,
      reverseAddBaseTwo^[4*k] s + (2*w+1)*2^(k+2) = 3*2^(2*(k+3*n)+7) ∧
      reverseAddBaseTwo^[4*k] s < 3*2^(2*(k+3*n)+7) ∧
      3*2^(2*(k+3*n)+7) ≤ reverseAddBaseTwo (reverseAddBaseTwo^[4*k] s) := by
  obtain ⟨r, hr, rule⟩ := family_rule (2*n)
  let s := 2*2^(3*(2*n)+7) + (68+512*r)
  have run (k q : ℕ) (hq : q+1 = 2^k) :
      reverseAddBaseTwo^[4*k] s = ((68+512*r) + 2^(3*(2*n)+7)*(3*q+2))*(q+1) := by
    induction k generalizing q with
    | zero =>
      have hzero : q = 0 := by rw [pow_zero] at hq; omega
      rw [hzero, mul_zero, Function.iterate_zero_apply]
      unfold s
      ring
    | succ k ih =>
      obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q'+1 = 2^k :=
        ⟨2^k-1, Nat.sub_add_cancel (show 0 < 2^k by positivity)⟩
      have hnext : q = 2*q'+1 := by rw [pow_succ, ← hq'] at hq; omega
      rw [show 4*(k+1) = 4+4*k by omega, Function.iterate_add_apply, ih q' hq', hnext]
      exact (rule k q' hq').1
  refine ⟨s, by unfold s; positivity, ?_, ?_⟩
  · intro i
    obtain ⟨q,hq⟩ : ∃ q : ℕ, q+1 = 2^(i/4) :=
      ⟨2^(i/4)-1, Nat.sub_add_cancel (show 0 < 2^(i/4) by positivity)⟩
    have h := (rule (i/4) q hq).2.2 (i%4) (by omega)
    rw [← run (i/4) q hq, ← Function.iterate_add_apply, Nat.mod_add_div] at h
    exact h
  intro k
  obtain ⟨q,hq⟩ : ∃ q : ℕ, q+1 = 2^k :=
    ⟨2^k-1, Nat.sub_add_cancel (show 0 < 2^k by positivity)⟩
  have hscale : 2^(2*(k+3*n)+7) = 2^(3*(2*n)+7)*(q+1)^2 := by
    rw [hq, ← pow_mul, ← pow_add]
    congr 1
    omega
  refine ⟨7+48*r, ?_⟩
  rw [run k q hq, hscale, ← mul_assoc 3 (2^(3*(2*n)+7)) ((q+1)^2)]
  refine ⟨?_, ?_, (rule k q hq).2.1⟩
  · rw [pow_add 2 k 2, ← hq, pow_add 2 (3*(2*n)) 7, hr]
    ring
  · rw [pow_add 2 (3*(2*n)) 7, hr]
    nlinarith [Nat.zero_le (r*q)]

/-- Once trajectories meet, the whole subsequent tail is shared. -/
lemma shared {s t i j : ℕ} (hit : reverseAddBaseTwo^[i] s = reverseAddBaseTwo^[j] t) {u : ℕ} (hu : i ≤ u) :
    reverseAddBaseTwo^[u] s = reverseAddBaseTwo^[(u-i)+j] t := by
  have h := congrArg (reverseAddBaseTwo^[u-i]) hit
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hu,
    ← Function.iterate_add_apply] at h

/-- On a single orbit there is at most one step crossing a given threshold. -/
lemma unique_crossing (s M i j : ℕ) (hi : reverseAddBaseTwo^[i] s < M) (hi' : M ≤ reverseAddBaseTwo (reverseAddBaseTwo^[i] s))
    (hj : reverseAddBaseTwo^[j] s < M) (hj' : M ≤ reverseAddBaseTwo (reverseAddBaseTwo^[j] s)) : i = j := by
  have mono : Monotone (fun n : ℕ => reverseAddBaseTwo^[n] s) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact Nat.le_add_right _ _
  rw [← Function.iterate_succ_apply' reverseAddBaseTwo] at hi' hj'
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hj.not_ge (hi'.trans (mono hij))).elim
  · exact hij
  · exact (hi.not_ge (hj'.trans (mono hij))).elim

lemma odd_part {a b k l : ℕ} (eq : (2*a+1)*2^k = (2*b+1)*2^l) : k = l := by
  have aux {c d i j : ℕ} (lt : i < j)
      (h : (2*c+1)*2^i = (2*d+1)*2^j) : False := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le lt
    have hmul : (2*c+1)*2^i = ((2*d+1)*2^z*2)*2^i := by
      rw [h, hz, pow_add, pow_succ]
      ring
    have hh := Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    omega
  exact le_antisymm (le_of_not_gt fun t => aux t eq.symm) (le_of_not_gt fun t => aux t eq)

lemma join_self (x : ℕ) : BaseTwoTrajectoriesJoin x x := ⟨0, 0, rfl⟩

lemma join_symm {x y : ℕ} (h : BaseTwoTrajectoriesJoin x y) : BaseTwoTrajectoriesJoin y x := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

lemma join_trans {x y z : ℕ} (h : BaseTwoTrajectoriesJoin x y)
    (g : BaseTwoTrajectoriesJoin y z) : BaseTwoTrajectoriesJoin x z := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨k, l, g⟩ := g
  refine ⟨k+i, j+l, ?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply,
    add_comm k j, Function.iterate_add_apply, g, Function.iterate_add_apply]

lemma representative {s : ℕ} (hs : 0 < s) :
    ∃ x, IsA092210Term x ∧ BaseTwoTrajectoriesJoin x s := by
  classical
  let P := fun x => 0 < x ∧ BaseTwoTrajectoriesJoin x s
  have h : ∃ x, P x := ⟨s, hs, join_self s⟩
  obtain ⟨pos, hit⟩ := Nat.find_spec h
  refine ⟨Nat.find h, ⟨pos, ?_⟩, hit⟩
  intro m hm hlt join
  exact Nat.find_min h hlt ⟨hm, join_trans join hit⟩

lemma least_candidate {n : ℕ} (existsK : ∃ k, IsA092212Candidate n k) :
    ∃! k, IsA092212Candidate n k ∧ ∀ j, IsA092212Candidate n j → k ≤ j := by
  classical
  refine ⟨Nat.find existsK, ⟨Nat.find_spec existsK, ?_⟩, ?_⟩
  · exact fun _ hj => Nat.find_min' existsK hj
  · exact fun _ hj => le_antisymm (hj.2 _ (Nat.find_spec existsK)) (Nat.find_min' existsK hj.1)

/-- Infinitely many different classes have a palindrome-free orbit. -/
theorem good_classes :
    {x : ℕ | IsA092210Term x ∧ ∃ s, (∀ i, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s)) ∧
      BaseTwoTrajectoriesJoin s x}.Infinite := by
  choose s hs pal cross using family
  choose f hf joins using fun n => representative (hs n)
  have inj : Function.Injective f := by
    intro n m hnm
    have hit : BaseTwoTrajectoriesJoin (s n) (s m) := by
      have h := join_symm (joins n)
      rw [hnm] at h
      exact join_trans h (joins m)
    obtain ⟨i,j,hit⟩ := hit
    let k := i+3*m
    let l := i+3*n
    obtain ⟨u, eu, lu, ru⟩ := cross n k
    obtain ⟨v, ev, lv, rv⟩ := cross m l
    have sameScale : l+3*m = k+3*n := by omega
    rw [sameScale] at ev lv rv
    have share := shared hit (show i ≤ 4*k by omega)
    rw [share] at eu lu ru
    have align := unique_crossing (s m) _ (4*k-i+j) (4*l) lu ru lv rv
    rw [align] at eu
    have := odd_part (Nat.add_left_cancel (eu.trans ev.symm))
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨hf n, s n, pal n, join_symm (joins n)⟩

/-- Thus the enumeration of true minimal seeds never runs out. -/
theorem infinitely_many_classes : (Set.ofPred IsA092210Term).Infinite :=
  good_classes.mono fun _ hx => hx.1

theorem term_spec {n : ℕ} (hn : 0 < n) : IsA092210Term (A092210Term n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Nat.nth_mem_of_infinite infinitely_many_classes k

/-- An unconditional infinite set of indices for which the least
palindrome-free companion exists. No assertion is made here about the
positions of particular experimentally listed seeds. -/
theorem infinitely_many_indices :
    {n : ℕ | 0 < n ∧ ∃! k, IsA092212Candidate n k ∧ ∀ j, IsA092212Candidate n j → k ≤ j}.Infinite := by
  intro finite
  apply good_classes
  apply (finite.image A092210Term).subset
  rintro x ⟨hx,s,pal,joined⟩
  obtain ⟨m,hm⟩ := Nat.subset_range_nth (p := IsA092210Term) hx
  have heq : A092210Term (m+1) = x := hm
  refine ⟨m+1, ⟨by omega, least_candidate ⟨s, pal 0, pal, ?_⟩⟩, heq⟩
  rw [heq]
  exact joined

/-- Two steps after a palindrome give its triple. -/
lemma tripled {x : ℕ} (hx : 0 < x) (pal : IsBaseTwoPalindrome x) :
    reverseAddBaseTwo^[2] x = 3*x := by
  change reverseAddBaseTwo (reverseAddBaseTwo x) = _
  rw [doubles pal, ← two_mul]
  unfold reverseAddBaseTwo reverseBaseTwo
  rw [digits_base_mul (by decide) hx, ofDigits_reverse_cons]
  unfold IsBaseTwoPalindrome at pal
  rw [← pal, ofDigits_digits]
  ring

/-- A palindrome with at least three digits has leading three bits
determined by its residue modulo eight, with zeros kept in the block. -/
lemma leading_three {x : ℕ} (hx : 4 ≤ x) (pal : IsBaseTwoPalindrome x) :
    let c := ofDigits 2 (digitsAppend 2 3 (x%8)).reverse
    4 ≤ c ∧ ∃ k : ℕ, c*2^k ≤ x ∧ x < (c+1)*2^k := by
  let u := (digits 2 x).take 3
  let v := (digits 2 x).drop 3
  have hd : 2 < (digits 2 x).length := (lt_digits_length_iff (by decide) x).mpr hx
  have hu : u.length = 3 := by simp [u]; exact hd
  have huv : u ++ v = digits 2 x := List.take_append_drop _ _
  have bu : ∀ a ∈ u, a < 2 :=
    fun _ h => digits_lt_base (by decide) (List.mem_of_mem_take h)
  have bv : ∀ a ∈ v.reverse, a < 2 :=
    fun _ h => digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_reverse.mp h))
  have low : ofDigits 2 u = x%8 := by
    have hlo : ofDigits 2 u < 2^3 := mapsTo_ofDigits (by decide) 3 ⟨hu,bu⟩
    have eq : ofDigits 2 (u ++ v) = x := by rw [huv, ofDigits_digits]
    rw [ofDigits_append, hu] at eq
    omega
  have ueq : digitsAppend 2 3 (x%8) = u := by
    rw [← low]
    exact (setInvOn_digitsAppend_ofDigits (by decide) 3).1 ⟨hu,bu⟩
  have val : ofDigits 2 (u ++ v).reverse = x := by
    unfold IsBaseTwoPalindrome at pal
    rw [huv, ← pal, ofDigits_digits]
  rw [List.reverse_append, ofDigits_append, List.length_reverse, mul_comm] at val
  have lt := ofDigits_lt_base_pow_length (by decide : 1 < 2) bv
  rw [List.length_reverse] at lt
  have lo : 2^(v.length+2) ≤ x := by
    apply (lt_digits_length_iff (by decide) x).mp
    rw [← huv, List.length_append, hu]
    omega
  dsimp only
  rw [ueq]
  have hi : x < (ofDigits 2 u.reverse+1)*2^v.length := by
    rw [add_mul, one_mul]
    omega
  refine ⟨?_, v.length, by omega, hi⟩
  by_contra! h
  rw [pow_add, mul_comm] at lo
  have : (ofDigits 2 u.reverse+1)*2^v.length ≤ 2^2*2^v.length :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Multiplication by 81 leaves the bottom three bits fixed but cannot
leave the top three bits fixed. -/
lemma no_eighty_one {x : ℕ} (hx : 0 < x) (p : IsBaseTwoPalindrome x) :
    ¬ IsBaseTwoPalindrome (81*x) := by
  by_cases small : x < 4
  · interval_cases x <;> unfold IsBaseTwoPalindrome <;> decide
  intro p'
  obtain ⟨hc,k,lk,rk⟩ := leading_three (show 4 ≤ x by omega) p
  obtain ⟨_,l,ll,rl⟩ := leading_three (show 4 ≤ 81*x by omega) p'
  rw [show 81*x%8 = x%8 by omega] at ll rl
  let c := ofDigits 2 (digitsAppend 2 3 (x%8)).reverse
  by_cases h : l ≤ k+6
  · have c1 : 64*(c+1) ≤ 81*c := by unfold c; omega
    apply (not_lt_of_ge (Nat.mul_le_mul_left 81 lk))
    calc
      81*x < (c+1)*2^l := rl
      _ ≤ (c+1)*2^(k+6) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
      _ = 64*(c+1)*2^k := by rw [pow_add]; ring
      _ ≤ 81*c*2^k := Nat.mul_le_mul_right _ c1
      _ = _ := by rw [mul_assoc]
  · have c2 : 81*(c+1) ≤ 128*c := by unfold c; omega
    apply (not_lt_of_ge ll)
    calc
      81*x < 81*((c+1)*2^k) := Nat.mul_lt_mul_of_pos_left rk (by decide)
      _ = 81*(c+1)*2^k := by rw [mul_assoc]
      _ ≤ 128*c*2^k := Nat.mul_le_mul_right _ c2
      _ = c*2^(k+7) := by rw [pow_add]; ring
      _ ≤ c*2^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma mod_three (w : List ℕ) :
    2 * ofDigits 2 w.reverse ≡ 2^w.length * ofDigits 2 w [MOD 3] := by
  induction w with
  | nil => simp [Nat.ModEq]
  | cons a w ih =>
    rw [ofDigits_reverse_cons, ofDigits_cons, List.length_cons, pow_succ]
    calc
      _ = 2 * ofDigits 2 w.reverse + 2 * (2^w.length * a) := by ring
      _ ≡ 2^w.length * ofDigits 2 w + 2 * (2^w.length * a) [MOD 3] := ih.add_right _
      _ ≡ 4 * (2^w.length * ofDigits 2 w) + 2 * (2^w.length * a) [MOD 3] := by
        unfold Nat.ModEq
        omega
      _ = _ := by ring

/-- Once a multiple of three occurs, every later value is a multiple of three. -/
lemma keep_three {x : ℕ} (h : 3 ∣ x) (n : ℕ) : 3 ∣ reverseAddBaseTwo^[n] x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let y := reverseAddBaseTwo^[n] x
    refine dvd_add ih ?_
    have hh := mod_three (digits 2 y)
    rw [ofDigits_digits] at hh
    have he : 3 ∣ 2 * ofDigits 2 (digits 2 y).reverse :=
      Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right ih _)))
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp he).resolve_left (by decide)

lemma pos_iter {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < reverseAddBaseTwo^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

/-- Within six steps of any positive palindrome there is a palindrome
whose triple is not a palindrome. The four possibilities correspond
to the end of a run of length one, two, three or four. -/
lemma last_of_run {p : ℕ} (hp : 0 < p) (pal : IsBaseTwoPalindrome p) :
    ∃ i ≤ 6, IsBaseTwoPalindrome (reverseAddBaseTwo^[i] p) ∧
      ¬ IsBaseTwoPalindrome (3 * reverseAddBaseTwo^[i] p) := by
  by_cases h1 : IsBaseTwoPalindrome (3*p)
  · have e2 := tripled hp pal
    by_cases h2 : IsBaseTwoPalindrome (3*(3*p))
    · have e4 : reverseAddBaseTwo^[4] p = 3*(3*p) := by
        change reverseAddBaseTwo^[2] (reverseAddBaseTwo^[2] p) = _
        rw [e2, tripled (by positivity) h1]
      by_cases h3 : IsBaseTwoPalindrome (3*(3*(3*p)))
      · have e6 : reverseAddBaseTwo^[6] p = 3*(3*(3*p)) := by
          change reverseAddBaseTwo^[2] (reverseAddBaseTwo^[4] p) = _
          rw [e4, tripled (by positivity) h2]
        refine ⟨6, le_rfl, ?_⟩
        rw [e6]
        exact ⟨h3, by convert no_eighty_one hp pal using 2; ring⟩
      · exact ⟨4, by decide, by rw [e4]; exact ⟨h2,h3⟩⟩
    · exact ⟨2, by decide, by rw [e2]; exact ⟨h1,h2⟩⟩
  · exact ⟨0, by decide, pal, h1⟩

/-- No infinite sequence of visits to even-width ends of palindrome
runs, starting at such an end divisible by three. -/
def H1 : Prop :=
  let E := fun p : ℕ => 0 < p ∧ 3 ∣ p ∧ IsBaseTwoPalindrome p ∧
    ¬ IsBaseTwoPalindrome (3*p) ∧ Even (digits 2 p).length
  ∀ p, E p → ∃ B : ℕ, ∀ i ≥ B, ¬ E (reverseAddBaseTwo^[i] p)

/-- The analogous return problem for odd widths. -/
def H2 : Prop :=
  let E := fun p : ℕ => 0 < p ∧ 3 ∣ p ∧ IsBaseTwoPalindrome p ∧
    ¬ IsBaseTwoPalindrome (3*p) ∧ Odd (digits 2 p).length
  ∀ p, E p → ∃ B : ℕ, ∀ i ≥ B, ¬ E (reverseAddBaseTwo^[i] p)

lemma after_first (P : ℕ → Prop) (h : ∀ p, P p → ∃ B : ℕ, ∀ i ≥ B,
    ¬ P (reverseAddBaseTwo^[i] p)) (x : ℕ) :
    ∃ B : ℕ, ∀ i ≥ B, ¬ P (reverseAddBaseTwo^[i] x) := by
  by_cases first : ∃ j : ℕ, P (reverseAddBaseTwo^[j] x)
  · obtain ⟨j,hj⟩ := first
    obtain ⟨B,hB⟩ := h _ hj
    refine ⟨B+j, ?_⟩
    intro i hi
    have he := hB (i-j) (by omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (show j ≤ i by omega)] at he
  · exact ⟨0, fun i _ hi => first ⟨i,hi⟩⟩

lemma clear_tail (h1 : H1) (h2 : H2) {s : ℕ} (hs : 0 < s) :
    ∃ B : ℕ, ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] s) := by
  obtain ⟨evenB,evenH⟩ := after_first _ h1 s
  obtain ⟨oddB,oddH⟩ := after_first _ h2 s
  by_cases first : ∃ j : ℕ, IsBaseTwoPalindrome (reverseAddBaseTwo^[j] s)
  · obtain ⟨j,hj⟩ := first
    have hthree : 3 ∣ reverseAddBaseTwo^[2+j] s := by
      rw [Function.iterate_add_apply, tripled (pos_iter hs _) hj]
      exact dvd_mul_right _ _
    refine ⟨evenB+oddB+(2+j), ?_⟩
    intro i hi pal
    obtain ⟨k,_,hp,he⟩ := last_of_run (pos_iter hs i) pal
    rw [← Function.iterate_add_apply] at hp he
    have h3 := keep_three hthree (k+i-(2+j))
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (show 2+j ≤ k+i by omega)] at h3
    rcases Nat.even_or_odd (digits 2 (reverseAddBaseTwo^[k+i] s)).length with h|h
    · exact evenH (k+i) (by omega) ⟨pos_iter hs _, h3, hp, he, h⟩
    · exact oddH (k+i) (by omega) ⟨pos_iter hs _, h3, hp, he, h⟩
  · exact ⟨0, fun i _ hi => first ⟨i,hi⟩⟩

/-- The two remaining conditions are necessary as well. Mere existence
of a candidate at each index suffices for both. -/
lemma converse (h : ∀ n : ℕ, 0 < n → ∃ k, IsA092212Candidate n k) : H1 ∧ H2 := by
  have any (p : ℕ) (hp : 0 < p) :
      ∃ B : ℕ, ∀ i ≥ B, ¬ IsBaseTwoPalindrome (reverseAddBaseTwo^[i] p) := by
    obtain ⟨x,hx,join⟩ := representative hp
    obtain ⟨m,hm⟩ := Nat.subset_range_nth (p := IsA092210Term) hx
    obtain ⟨k,_,clear,meets⟩ := h (m+1) (by omega)
    rw [show A092210Term (m+1) = x from hm] at meets
    obtain ⟨i,j,hit⟩ := join_symm (join_trans meets join)
    refine ⟨i, ?_⟩
    intro t ht
    rw [shared hit ht]
    exact clear _
  constructor
  · intro p hp
    obtain ⟨B, hb⟩ := any p hp.1
    exact ⟨B, fun i hi hx => hb i hi hx.2.2.1⟩
  · intro p hp
    obtain ⟨B, hb⟩ := any p hp.1
    exact ⟨B, fun i hi hx => hb i hi hx.2.2.1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092212.main := by
  intro h1 h2 n hn
  obtain ⟨B,hB⟩ := clear_tail h1 h2 (term_spec hn).1
  refine least_candidate ⟨reverseAddBaseTwo^[B] (A092210Term n), hB B le_rfl, ?_, 0, B, rfl⟩
  intro i
  rw [← Function.iterate_add_apply]
  exact hB (i+B) (by omega)

end OMA.R_oeis_a092212_R1
