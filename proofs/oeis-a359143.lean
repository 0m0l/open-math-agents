import OMAStatements.S_oeis_a359143
import Mathlib

open Function
open OMA.S_oeis_a359143

namespace DecimalErasure

private def word (z : ℤ) : List ℕ :=
  if z < 0 then 0 :: decimal z.natAbs else decimal z.natAbs

private def value (l : List ℕ) : ℕ := Nat.ofDigits 10 l.reverse

private def encode (l : List ℕ) : ℤ :=
  if l.headD 0 = 0 then -(value l : ℤ) else value l

private lemma decimal_cons {n : ℕ} (hn : n ≠ 0) :
    ∃ a s, a ≠ 0 ∧ decimal n = a :: s := by
  have hne := (Nat.digits_ne_nil_iff_ne_zero (b := 10)).mpr hn
  cases h : (Nat.digits 10 n).reverse with
  | nil => exact False.elim (hne (List.reverse_eq_nil_iff.mp h))
  | cons a s =>
    have h' : Nat.digits 10 n = s.reverse ++ [a] := by
      simpa using congrArg List.reverse h
    refine ⟨a, s, ?_, by simpa [decimal, hn] using h⟩
    simpa [h'] using Nat.getLast_digit_ne_zero 10 hn

private lemma decimal_digit {n a : ℕ} (ha : a ∈ decimal n) : a < 10 := by
  by_cases hn : n = 0
  · simp [decimal, hn] at ha
    omega
  exact Nat.digits_lt_base (by decide) (by simpa [decimal, hn] using ha)

private lemma word_digit {z : ℤ} {a : ℕ} (ha : a ∈ word z) : a < 10 := by
  by_cases hz : z < 0
  · simp [word, hz] at ha
    rcases ha with rfl | ha
    · decide
    · exact decimal_digit ha
  · exact decimal_digit (by simpa [word, hz] using ha)

private lemma sum_bound (l : List ℕ) (h : ∀ a ∈ l, a < 10) :
    l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    omega

private lemma decimal_sum_pos {n : ℕ} (h : 0 < n) : 0 < (decimal n).sum := by
  obtain ⟨a, l, ha, hl⟩ := decimal_cons h.ne'
  rw [hl, List.sum_cons]
  omega

private lemma word_sum_pos {z : ℤ} (hz : z ≠ 0) : 0 < (word z).sum := by
  have hp : 0 < z.natAbs := by omega
  unfold word
  split <;> simpa using decimal_sum_pos hp

private lemma word_ne_nil (z : ℤ) : word z ≠ [] := by
  by_cases hz : z = 0
  · simp [hz, word, decimal]
  · exact fun h => by simpa [h] using word_sum_pos hz

private lemma value_zero_cons (l : List ℕ) : value (0 :: l) = value l :=
  Nat.ofDigits_reverse_zero_cons l

private lemma value_cons_pos {a : ℕ} {l : List ℕ} (ha : a ≠ 0) :
    0 < value (a :: l) := by
  unfold value
  rw [Nat.ofDigits_reverse_cons]
  positivity

private lemma value_word (z : ℤ) : value (word z) = z.natAbs := by
  have h (n : ℕ) : value (decimal n) = n := by
    by_cases hn : n = 0
    · simp [value, decimal, hn]
    · simp [value, decimal, hn, Nat.ofDigits_digits]
  unfold word
  split
  · rw [value_zero_cons, h]
  · exact h _

private lemma decimal_value_cons {a : ℕ} {l : List ℕ} (ha : a ≠ 0)
    (hd : ∀ x ∈ a :: l, x < 10) : decimal (value (a :: l)) = a :: l := by
  have hv := (value_cons_pos (l := l) ha).ne'
  unfold decimal
  rw [if_neg hv]
  unfold value
  rw [Nat.digits_ofDigits 10 (by decide)]
  · simp
  · intro x hx
    exact hd x (List.mem_reverse.mp hx)
  · intro hn
    simpa using ha

private lemma word_encode_cons {a : ℕ} {l : List ℕ} (ha : a ≠ 0)
    (hd : ∀ x ∈ a :: l, x < 10) : word (encode (a :: l)) = a :: l := by
  have hv := value_cons_pos (l := l) ha
  simp [encode, word, ha, show ¬ (value (a :: l) : ℤ) < 0 by omega,
    decimal_value_cons ha hd]

private lemma word_encode_zero_cons {a : ℕ} {l : List ℕ} (ha : a ≠ 0)
    (hd : ∀ x ∈ a :: l, x < 10) : word (encode (0 :: a :: l)) = 0 :: a :: l := by
  have hv := value_cons_pos (l := l) ha
  simp [encode, word, value_zero_cons, hv.ne', decimal_value_cons ha hd]

private lemma word_encode_sublist (l : List ℕ) (hd : ∀ x ∈ l, x < 10)
    (h : encode l ≠ 0) : (word (encode l)).Sublist l := by
  induction l with
  | nil => simp [encode, value] at h
  | cons a l ih =>
    by_cases ha : a = 0
    · subst a
      cases l with
      | nil => simp [encode, value] at h
      | cons a l =>
        by_cases ha : a = 0
        · subst a
          have he : encode (0 :: 0 :: l) = encode (0 :: l) := by
            simp [encode, value_zero_cons]
          rw [he] at h ⊢
          exact (ih (fun x hx => hd x (by simp [hx])) h).cons 0
        · rw [word_encode_zero_cons ha (fun x hx => hd x (by simp [hx]))]
    · rw [word_encode_cons ha hd]

private lemma encode_append_word {z : ℤ} (hz : z ≠ 0) (e : List ℕ)
    (hd : ∀ x ∈ e, x < 10) : word (encode (word z ++ e)) = word z ++ e := by
  have hna : z.natAbs ≠ 0 := by omega
  obtain ⟨a, l, ha, he⟩ := decimal_cons hna
  have ha' : ∀ x ∈ a :: (l ++ e), x < 10 := by
    intro x hx
    have hm : x ∈ (a :: l) ++ e := hx
    rw [List.mem_append] at hm
    exact hm.elim (fun h => decimal_digit (he ▸ h)) (hd x)
  by_cases h : z < 0
  · simpa [word, h, he] using word_encode_zero_cons ha ha'
  · simpa [word, h, he] using word_encode_cons ha ha'

private lemma step_word (z : ℤ) :
    step z =
      let l := word z
      let d := l.headD 0
      let e := decimal l.sum
      encode (if d ∈ e then (l ++ e).filter (· != d) else l ++ e) := by
  simp [step, word, encode, value, Nat.coe_ofDigits]

private lemma step_zero : step 0 = 0 := by decide

private lemma no_erase_word {z : ℤ} (hz : z ≠ 0)
    (h : (word z).headD 0 ∉ decimal (word z).sum) :
    word (step z) = word z ++ decimal (word z).sum := by
  rw [step_word]
  dsimp only
  rw [if_neg h]
  exact encode_append_word hz _ (fun _ => decimal_digit)

private lemma next_block (x b d : ℕ) (hb : 0 < b) (hd : d < 10) :
    ∃ a, x < a ∧ a ≤ x + 19 * b ∧ b ≤ a ∧
      ∀ y, a ≤ y → y < a + b → y / b % 10 = d := by
  let q := x / (10 * b)
  let a := (q + 1) * (10 * b) + d * b
  have hm := Nat.mod_add_div x (10 * b)
  have hr := Nat.mod_lt x (show 0 < 10 * b by positivity)
  have hlow : x < a := by
    dsimp [a, q] at *
    nlinarith
  have hhigh : a ≤ x + 19 * b := by
    have hd' := Nat.mul_le_mul_right b (show d ≤ 9 by omega)
    have hq : 10 * b * q ≤ x := by dsimp [q]; omega
    calc
      a = 10 * b * q + 10 * b + d * b := by dsimp [a]; ring
      _ ≤ x + 10 * b + 9 * b := Nat.add_le_add (Nat.add_le_add_right hq _) hd'
      _ = x + 19 * b := by ring
  have hab : b ≤ a := by
    dsimp [a]
    nlinarith
  refine ⟨a, hlow, hhigh, hab, fun y hy hy' => ?_⟩
  have he : y / b = (q + 1) * 10 + d := by
    apply (Nat.div_eq_iff hb).2
    have ha' : ((q + 1) * 10 + d) * b = a := by dsimp [a]; ring
    rw [ha']
    omega
  rw [he]
  simp [Nat.add_mod, Nat.mod_eq_of_lt hd]

private lemma decimal_contains_digit {k y d : ℕ} (hy : 10 ^ k ≤ y)
    (hd : y / 10 ^ k % 10 = d) : d ∈ decimal y := by
  have hny : y ≠ 0 := by
    have : 0 < (10 : ℕ)^k := by positivity
    omega
  have hk : k < (Nat.digits 10 y).length :=
    (Nat.lt_digits_length_iff (by decide) y).2 hy
  have he : (Nat.digits 10 y).getD k 0 = d := (Nat.getD_digits y k (by decide)).trans hd
  rw [decimal, if_neg hny, List.mem_reverse, ← he]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private lemma pow_large (k : ℕ) (hk : 3 ≤ k) :
    1000 ≤ (10 : ℕ)^k ∧ 9 * (3 * k + 2) < (10 : ℕ)^k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 3 + (m+1) = (3+m)+1 by omega, pow_succ]
    omega

private lemma small_sum_decimal {k n : ℕ} (hn : 0 < n) (h : n < 100 * (10 ^ k) ^ 3) :
    (decimal n).length ≤ 3 * k + 2 := by
  rw [decimal, if_neg hn.ne', List.length_reverse]
  apply (Nat.digits_length_le_iff (by decide) n).2
  rw [show 3 * k + 2 = 2 + k * 3 by omega, pow_add, pow_mul]
  exact h

private def grow (n : ℕ) : ℕ := n + (decimal n).sum

private lemma digit_hit (k x d : ℕ) (hk : 3 ≤ k)
    (hx : 0 < x) (hxl : x ≤ 18 * (10 ^ k) ^ 3) (hd : d < 10) :
    ∃ t ≤ 19 * 10 ^ k, d ∈ decimal ((grow^[t]) x) ∧
      ∀ j ≤ t, (decimal ((grow^[j]) x)).length ≤ 3 * k + 2 := by
  let b := (10 : ℕ)^k
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨hb0, hb1⟩ := pow_large k hk
  change 1000 ≤ b at hb0
  change 9 * (3 * k + 2) < b at hb1
  change x ≤ 18 * b ^ 3 at hxl
  obtain ⟨a, hxa, ha, hab, hblock⟩ := next_block x b d hb hd
  have ha_bound : a + b < 100 * b^3 := by
    have h20 : 20 * b ≤ b^3 := by
      calc
        20 * b ≤ (b * b) * b :=
          Nat.mul_le_mul_right b ((show 20 ≤ b by omega).trans (Nat.le_mul_self b))
        _ = b^3 := by ring
    omega
  let s := fun t => (grow^[t]) x
  have hs t : s (t + 1) = s t + (decimal (s t)).sum := by
    simp only [s, iterate_succ_apply', grow]
  have hs_inc : Monotone s := monotone_nat_of_le_succ (fun i => by rw [hs]; omega)
  have hs_lower t : x + t ≤ s t := by
    induction t with
    | zero => simp [s]
    | succ t ih =>
      have h := decimal_sum_pos (show 0 < s t by omega)
      rw [hs]
      omega
  have hex : ∃ t, a ≤ s t := ⟨a-x, by have := hs_lower (a-x); omega⟩
  let r := Nat.find hex
  have hr : a ≤ s r := Nat.find_spec hex
  have hrt : r ≤ 19 * b := by
    have hr' : r ≤ a-x := Nat.find_min' hex (by have := hs_lower (a-x); omega)
    omega
  have hr0 : r ≠ 0 := by
    intro he
    rw [he] at hr
    exact (not_le_of_gt hxa) hr
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hj_low : s j < a := Nat.lt_of_not_ge (Nat.find_min hex (by omega : j < r))
  have hj_pos : 0 < s j := by have := hs_lower j; omega
  have hj_len : (decimal (s j)).length ≤ 3*k+2 :=
    small_sum_decimal hj_pos (by change s j < 100 * b^3; omega)
  have hj_sum := sum_bound (decimal (s j)) (fun _ => decimal_digit)
  have hr_high : s r < a + b := by rw [hj, hs]; omega
  refine ⟨r, hrt, decimal_contains_digit (hab.trans hr) (hblock _ hr hr_high), ?_⟩
  intro i hi
  have hil : s i ≤ s r := hs_inc hi
  have hp : 0 < s i := lt_of_lt_of_le hx ((Nat.le_add_right x i).trans (hs_lower i))
  exact small_sum_decimal (k := k) (n := s i) hp
    (hil.trans_lt (hr_high.trans ha_bound))

private def cost (k : ℕ) : ℕ := 20 * 10^k * (3*k+2)

private lemma phase (k : ℕ) (hk : 3 ≤ k) (z : ℤ) (hz : z ≠ 0)
    (A B : List ℕ) (hA : A ≠ []) (hw : word z = A ++ B)
    (hl : (word z).length ≤ 2 * (10^k)^3) :
    ∃ t > 0, (step^[t]) z = 0 ∨
      ∃ A' B', word ((step^[t]) z) = A' ++ B' ∧ A'.Sublist A ∧
        A'.toFinset.card < A.toFinset.card ∧ B'.length ≤ B.length + cost k := by
  let x := (word z).sum
  let d := (word z).headD 0
  let s := fun t => (grow^[t]) x
  have hx : 0 < x := word_sum_pos hz
  have hxs : x ≤ 18 * (10^k)^3 := by
    have h := sum_bound (word z) (fun _ => word_digit)
    dsimp [x]
    omega
  have hdA : d ∈ A := by
    unfold d
    rw [hw]
    cases A with
    | nil => contradiction
    | cons a As => simp
  have hd : d < 10 := word_digit (by rw [hw]; exact List.mem_append_left _ hdA)
  obtain ⟨r, hr, hhit, hlen⟩ := digit_hit k x d hk hx hxs hd
  have ex : ∃ i, d ∈ decimal (s i) := ⟨r, hhit⟩
  let u := Nat.find ex
  have hu : d ∈ decimal (s u) := Nat.find_spec ex
  have hur : u ≤ r := Nat.find_min' ex hhit
  have hbase i : 0 < s i := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [show s (i+1) = grow (s i) by simp only [s, iterate_succ_apply']]; exact lt_of_lt_of_le ih (Nat.le_add_right ..)
  have hstep i : s (i+1) = s i + (decimal (s i)).sum := by
    simp only [s, iterate_succ_apply', grow]
  have hhead (T : List ℕ) : (A ++ T).headD 0 = d := by
    unfold d
    rw [hw]
    cases A <;> simp_all
  have hprefix (i : ℕ) (hi : i ≤ u) :
      ∃ E, word ((step^[i]) z) = A ++ (B ++ E) ∧
        E.length ≤ i * (3*k+2) ∧ (word ((step^[i]) z)).sum = s i := by
    induction i with
    | zero => exact ⟨[], by simpa using hw, by simp, rfl⟩
    | succ i ih =>
      obtain ⟨E, hwe, hE, hS⟩ := ih (by omega)
      have hne : (step^[i]) z ≠ 0 := by
        intro he
        have := hbase i
        simp [he, word, decimal] at hS
        omega
      have hmiss : d ∉ decimal (s i) := Nat.find_min ex (by omega : i < u)
      have hna := no_erase_word hne (by rwa [hwe, hhead, ← hwe, hS])
      refine ⟨E ++ decimal (s i), ?_, ?_, ?_⟩
      · rw [iterate_succ_apply', hna, hS, hwe]
        simp [List.append_assoc]
      · simp only [List.length_append]
        rw [show i.succ * (3*k+2) = i * (3*k+2) + (3*k+2) by
          rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul]]
        exact Nat.add_le_add hE (hlen _ (by omega))
      · rw [iterate_succ_apply', hna, List.sum_append, hS, hstep]
  obtain ⟨E, hwe, hE, hS⟩ := hprefix u le_rfl
  refine ⟨u+1, by omega, ?_⟩
  by_cases h0 : (step^[u+1]) z = 0
  · exact Or.inl h0
  right
  have he : (step^[u+1]) z =
      encode ((A.filter (· != d)) ++ ((B ++ E ++ decimal (s u)).filter (· != d))) := by
    rw [iterate_succ_apply', step_word]
    dsimp only
    rw [hS, hwe, hhead, if_pos hu]
    simp [List.append_assoc, List.filter_append]
  have hdigits : ∀ a ∈ (A.filter (· != d)) ++ ((B ++ E ++ decimal (s u)).filter (· != d)),
      a < 10 := by
    intro a ha
    simp only [List.mem_append, List.mem_filter] at ha
    rcases ha with h | h
    · exact word_digit (by rw [hwe]; simp [h.1])
    · rcases h.1 with h | h
      · exact word_digit (by rw [hwe]; simpa [List.mem_append, or_assoc] using Or.inr h)
      · exact decimal_digit h
  have hsl := word_encode_sublist _ hdigits (by rwa [← he])
  rw [← he] at hsl
  obtain ⟨A', B', hw', hA', hB'⟩ := List.sublist_append_iff.1 hsl
  have hsub : A'.Sublist A := hA'.trans List.filter_sublist
  refine ⟨A', B', hw', hsub, Finset.card_lt_card ?_, ?_⟩
  · have hs' : A'.toFinset ⊆ A.toFinset := by
      intro a ha
      simpa using hsub.subset (List.mem_toFinset.mp ha)
    refine (Finset.ssubset_iff_of_subset hs').2 ⟨d, List.mem_toFinset.mpr hdA, ?_⟩
    intro ha
    have h := hA'.subset (List.mem_toFinset.mp ha)
    simp at h
  · have hB := (hB'.trans List.filter_sublist).length_le
    have hl' : (decimal (s u)).length ≤ 3*k+2 := hlen u hur
    have hb : 0 < (10 : ℕ)^k := by positivity
    have hu' : u + 1 ≤ 20 * (10 : ℕ)^k := by omega
    have hmul : u * (3*k+2) + (3*k+2) ≤ cost k := by
      calc
        _ = (u+1) * (3*k+2) := by ring
        _ ≤ cost k := Nat.mul_le_mul_right _ hu'
    simp only [List.length_append] at hB
    omega

private lemma cost_le (k : ℕ) (hk : 3 ≤ k) :
    10 * cost k ≤ (10^k)^3 := by
  let b := (10 : ℕ)^k
  obtain ⟨hb0, hb1⟩ := pow_large k hk
  change 1000 ≤ b at hb0
  change 9 * (3*k+2) < b at hb1
  calc
    10 * cost k = (200*b) * (3*k+2) := by unfold cost b; ring
    _ ≤ (200*b) * b := Nat.mul_le_mul_left _ (by omega)
    _ = 200 * (b*b) := by ring
    _ ≤ b * (b*b) := Nat.mul_le_mul_right _ (by omega)
    _ = (10^k)^3 := by unfold b; ring

private lemma finish (k : ℕ) (hk : 3 ≤ k) (m : ℕ) (z : ℤ) (A B : List ℕ)
    (hw : word z = A ++ B) (hcard : A.toFinset.card = m)
    (hA : A.length ≤ (10^k)^3) (hB : B.length + m * cost k ≤ (10^k)^3) :
    ∃ t, (word ((step^[t]) z)).length ≤ (10^k)^3 ∧ (0 < m → 0 < t) := by
  induction m using Nat.strong_induction_on generalizing z A B with
  | h m ih =>
    by_cases hnil : A = []
    · have hzero : m = 0 := by simpa [hnil] using hcard.symm
      exact ⟨0, by simpa [hnil, hw, hzero] using hB, by simp [hzero]⟩
    have hp : 1 ≤ (10^k : ℕ)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    by_cases hz : z = 0
    · subst z
      exact ⟨1, by simpa [step_zero, word, decimal] using hp, by simp⟩
    have hlen : (word z).length ≤ 2 * (10^k)^3 := by
      rw [hw, List.length_append]
      omega
    obtain ⟨t, ht, hzero | ⟨A', B', hw', hsub, hc, hlen'⟩⟩ :=
      phase k hk z hz A B hnil hw hlen
    · exact ⟨t, by simpa [hzero, word, decimal] using hp, fun _ => ht⟩
    rw [hcard] at hc
    have hAffordable : B'.length + A'.toFinset.card * cost k ≤ (10^k)^3 := by
      have hmul := Nat.mul_le_mul_right (cost k) (show A'.toFinset.card + 1 ≤ m by omega)
      rw [Nat.add_mul, one_mul] at hmul
      omega
    obtain ⟨u, hu, _⟩ := ih _ hc _ _ _ hw' rfl (hsub.length_le.trans hA) hAffordable
    refine ⟨u+t, ?_, by omega⟩
    rwa [iterate_add_apply]

private lemma return_small (k : ℕ) (hk : 3 ≤ k) (z : ℤ)
    (h : (word z).length ≤ (10^k)^3) :
    ∃ t > 0, (word ((step^[t]) z)).length ≤ (10^k)^3 := by
  have hz : (word z).toFinset.card ≤ 10 := by
    have hs : (word z).toFinset ⊆ Finset.range 10 := by
      intro a ha
      exact Finset.mem_range.mpr (word_digit (List.mem_toFinset.mp ha))
    simpa using Finset.card_le_card hs
  have hpos : 0 < (word z).toFinset.card :=
    Finset.card_pos.mpr ((List.toFinset_nonempty_iff _).mpr (word_ne_nil z))
  obtain ⟨t, ht, ht'⟩ := finish k hk _ z (word z) [] (by simp) rfl h (by
    simp only [List.length_nil, zero_add]
    exact (Nat.mul_le_mul_right (cost k) hz).trans (cost_le k hk))
  exact ⟨t, ht' hpos, ht⟩

private lemma finite_region (N : ℕ) : {z : ℤ | (word z).length ≤ N}.Finite := by
  apply (Set.finite_Icc (-(10^N : ℤ)) (10^N : ℤ)).subset
  intro z hz
  change (word z).length ≤ N at hz
  have hn := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (word z).reverse)
    (by decide) (fun d hd => word_digit (List.mem_reverse.mp hd))
  rw [List.length_reverse] at hn
  change value (word z) < _ at hn
  rw [value_word] at hn
  have hm : (10 : ℕ)^(word z).length ≤ 10^N := Nat.pow_le_pow_right (by decide) hz
  have hp : z.natAbs < (10 : ℕ)^N := hn.trans_le hm
  have hp' : (z.natAbs : ℤ) < (10 : ℤ)^N := by exact_mod_cast hp
  change -(10^N : ℤ) ≤ z ∧ z ≤ (10^N : ℤ)
  omega

private theorem bounded_return_loop (k : ℕ) (hk : 3 ≤ k) (z : ℤ)
    (h : (word z).length ≤ (10^k)^3) :
    ∃ i j : ℕ, i < j ∧ (step^[i]) z = (step^[j]) z := by
  classical
  let N := (10^k : ℕ)^3
  let R := {w : ℤ | (word w).length ≤ N}
  have : Finite R := (finite_region N).to_subtype
  let q : R := ⟨z, h⟩
  let jump (w : R) : ℕ := Classical.choose (return_small k hk w.1 w.2)
  have hjump (w : R) := Classical.choose_spec (return_small k hk w.1 w.2)
  let f (w : R) : R := ⟨(step^[jump w]) w.1, (hjump w).2⟩
  let t : ℕ → ℕ := Nat.rec 0 fun i last => jump ((f^[i]) q) + last
  have ht i : t (i+1) = jump ((f^[i]) q) + t i := rfl
  have hmon : StrictMono t := strictMono_nat_of_lt_succ fun i => by
    rw [ht]
    exact Nat.lt_add_of_pos_left (hjump ((f^[i]) q)).1
  have hiter i : ((f^[i]) q).1 = (step^[t i]) z := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ht, iterate_add_apply]
      change (step^[jump ((f^[i]) q)]) ((f^[i]) q).1 =
        (step^[jump ((f^[i]) q)]) ((step^[t i]) z)
      rw [ih]
  obtain ⟨i, j, hij, hne⟩ := not_injective_iff.1 (not_injective_infinite_finite (fun i => (f^[i]) q))
  have he := congrArg Subtype.val hij
  rw [hiter, hiter] at he
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨t i, t j, hmon hlt, he⟩
  · exact ⟨t j, t i, hmon hlt, he.symm⟩

private theorem integer_orbit (z : ℤ) : ∃ i j : ℕ, i < j ∧ (step^[i]) z = (step^[j]) z := by
  let k := (word z).length + 3
  have hk : 3 ≤ k := by dsimp [k]; omega
  have h1 : (word z).length ≤ k := by dsimp [k]; omega
  have h2 : k ≤ (10 : ℕ)^k := by
    obtain ⟨h0, h'⟩ := pow_large k hk
    omega
  have h3 : (10 : ℕ)^k ≤ ((10 : ℕ)^k)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < (10 : ℕ)^k by positivity) (show 1 ≤ 3 by decide)
  exact bounded_return_loop k hk z (h1.trans (h2.trans h3))

end DecimalErasure

theorem OMA.solution : type_of% @OMA.S_oeis_a359143.main := by
  intro n
  exact DecimalErasure.integer_orbit (n : ℤ)
