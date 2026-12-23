import OMAStatements.S_oeis_a087600

/-!
A087600. A count of qualifying triangular numbers using Walsh characters.
Credit: @Cameron-Lyons

For every k with n-digit triangular number T(k), let d be the adjacent
difference number. Lift the triangular congruence one bit at a time. There
is exactly one j below 2^(4n) with T(j) congruent to d modulo 2^(4n).
Its top 2n bits vanish precisely when d is triangular.

Each upper bit gives a sign, negative for one, positive for zero. The sum
over all subsets of the products of these signs is 4^n for a witness and
zero otherwise. In particular exact_count computes the number of witnesses.
The two open estimates concern disjoint ranges of Walsh degrees. They
involve only the digit transform, bit lifts and signed correlations.
To evaluate the degree sums, if h upper bits are set, the contribution at
degree r is the coefficient of X^r in (1-X)^h (1+X)^(2n-h).
-/

namespace OMA.R_oeis_a087600_R1

open OMA.S_oeis_a087600 Finset

/-- Positive total over degrees zero through n. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 < n →
    let K := (range (Nat.sqrt (2*10^n)+1)).filter fun k =>
      10^(n-1) ≤ triangular k ∧ triangular k < 10^n
    let u (d : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun t j =>
      if triangular j % 2^(t+1) = d % 2^(t+1) then j else 2^(t+1)-1-j)
    let X (k : ℕ) := u (adjacentDifferences (triangular k)) (4*n) / 2^(2*n)
    0 < ∑ k ∈ K, ∑ s ∈ (range (2*n)).powerset with s.card ≤ n,
      ∏ i ∈ s, if (X k).testBit i then (-1:ℤ) else 1

/-- Nonnegative total over degrees n+1 through 2n. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 < n →
    let K := (range (Nat.sqrt (2*10^n)+1)).filter fun k =>
      10^(n-1) ≤ triangular k ∧ triangular k < 10^n
    let u (d : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun t j =>
      if triangular j % 2^(t+1) = d % 2^(t+1) then j else 2^(t+1)-1-j)
    let X (k : ℕ) := u (adjacentDifferences (triangular k)) (4*n) / 2^(2*n)
    0 ≤ ∑ k ∈ K, ∑ s ∈ (range (2*n)).powerset with ¬ s.card ≤ n,
      ∏ i ∈ s, if (X k).testBit i then (-1:ℤ) else 1

lemma double_tri (k : ℕ) : 2 * triangular k = k*(k+1) := by
  have he : 2 ∣ k*(k+1) := by
    rcases Nat.even_or_odd k with h | h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · obtain ⟨u,hu⟩ := h
      exact dvd_mul_of_dvd_right ⟨u+1,by omega⟩ _
  exact Nat.mul_div_cancel' he

lemma tri_sq (j : ℕ) : 8 * triangular j + 1 = (2*j+1)^2 := by
  nlinarith [double_tri j]

lemma square_test (t : ℕ) : isTriangular t ↔ ∃ j, triangular j = t := by
  unfold isTriangular
  constructor
  · intro h
    let r := Nat.sqrt (8*t+1)
    have e : r^2 = 8*t+1 := h
    have o : r%2=1 := by
      have em := congrArg (· % 2) e
      simp [pow_two,Nat.add_mod,Nat.mul_mod] at em
      by_contra hn
      have h0 : r%2 = 0 := by omega
      simp [h0] at em
    have hr : 2*(r/2)+1 = r := by omega
    use r/2
    have ha := tri_sq (r/2)
    rw [hr,e] at ha
    omega
  · rintro ⟨j,rfl⟩
    rw [tri_sq,Nat.sqrt_eq']

lemma witness {k n : ℕ} (lo : 10 ^ (n-1) ≤ triangular k)
    (hi : triangular k < 10^n)
    (h : isTriangular (adjacentDifferences (triangular k))) : a n ≠ 0 := by
  have hk : k ≤ Nat.sqrt (2*10^n) := Nat.le_sqrt.mpr (by nlinarith [double_tri k])
  have h₁ : inA087597 (triangular k) := ⟨(square_test _).mpr ⟨k,rfl⟩, h⟩
  have hb : triangular k ≤ a n :=
    Finset.le_sup (f := triangular)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),lo,hi,h₁⟩)
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (lo.trans hb))

-- The witnesses through 23 digits are the A087599 b-file of Sean A. Irvine.
-- Indices for 24 and 25 digits are from the pending A087599 reduction, PR 224726.
-- For 26 digits and above the indices were found by a search using triangular residues.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma through28 (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 28) : a n ≠ 0 := by
  have cert : ∀ i : Fin 28,
      let w := ([
        (1, 0),(4, 1),(14, 5),
        (66, 4),(183, 102),(458, 175),
        (2107, 73),(5351, 2501),(21028, 1543),
        (46627, 19066),(151014, 26169),(668696, 49401),
        (1590424, 533579),(10086597, 3412697),(14922197, 636257),
        (69279085, 17901080),(149273100, 8137289),(505876343, 174585877),
        (1462958671, 595167933),(4714797473, 80151966),(15066149576, 2076059933),
        (66935936095, 6961207863),(153373459223, 35090685453),(1289788782087, 324346124011),
        (2980531372514, 85033312959),(6691586366677, 548092062017),(43968562301122, 7753258944797),
        (62165545341602, 41498198577517)] : List (ℕ × ℕ)).getD i.val (0,0)
      10^i.val ≤ triangular w.1 ∧ triangular w.1 < 10^(i.val+1) ∧
        triangular w.2 = adjacentDifferences (triangular w.1) := by decide
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  have h := cert ⟨i,by omega⟩
  exact witness h.1 h.2.1 ((square_test _).mpr ⟨_,h.2.2⟩)

lemma diff_small {v n : ℕ} (hv : v < 10^n) : adjacentDifferences v < 10^(n-1) := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1<10) v).mpr hv
  unfold adjacentDifferences
  apply lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (by decide : 1<10) ?_)
  · apply Nat.pow_le_pow_right (by decide : 0 < 10)
    simp only [List.length_zipWith,List.length_tail]
    omega
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_zipWith]
    rw [List.length_zipWith] at hi
    have h₁ := Nat.digits_lt_base (by decide : 1<10)
      (List.getElem_mem (l := Nat.digits 10 v) (lt_min_iff.mp hi).1)
    have h₂ := Nat.digits_lt_base (by decide : 1<10)
      (List.mem_of_mem_tail (List.getElem_mem (l := (Nat.digits 10 v).tail) (lt_min_iff.mp hi).2))
    unfold Nat.dist
    omega

/-- Fold the second half back on the first half. The two indices produce the
same residue modulo s, with opposite next bits. -/
lemma fold (s j : ℕ) (hj : j < s) :
    triangular (2*s-1-j) = triangular j + s + (s-1-j)*(2*s) := by
  have h₁ : 2*s-1-j+j+1 = 2*s := by omega
  have h₂ : s-1-j+j+1 = s := by omega
  nlinarith [double_tri (2*s-1-j), double_tri j,
    congrArg (fun z : ℕ => z^2) h₁, congrArg (fun z : ℕ => z*s) h₂]

lemma either_bit {s d t : ℕ} (hs : 0 < s) (h : t % s = d % s) :
    t % (2*s) = d % (2*s) ∨ (t+s) % (2*s) = d % (2*s) := by
  have aux (z : ℕ) : z % (2*s) = z%s ∨ z % (2*s) = z%s+s := by
    have h₁ := Nat.mod_lt z (show 0<2*s by omega)
    have h₂ := Nat.mod_mul_left_mod z 2 s
    by_cases e : z % (2*s) < s
    · rw [Nat.mod_eq_of_lt e] at h₂
      exact .inl h₂
    rw [Nat.mod_eq_sub_mod (by omega : z%(2*s) ≥ s), Nat.mod_eq_of_lt (by omega)] at h₂
    exact .inr (by omega)
  have h₁ := Nat.mod_lt d hs
  rw [← Nat.mod_add_mod t (2*s) s]
  rcases aux d with h₃ | h₃ <;> rcases aux t with h₄ | h₄
  · left; omega
  · right
    rw [Nat.mod_eq_sub_mod (by omega : t%(2*s)+s ≥ 2*s), Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · left; omega

lemma lifted (d m : ℕ) :
    let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun t j =>
      if triangular j % 2^(t+1) = d % 2^(t+1) then j else 2^(t+1)-1-j)
    u m < 2^m ∧ triangular (u m) % 2^m = d % 2^m := by
  intro u
  induction m with
  | zero =>
    change 0 < 2^0 ∧ triangular 0 % 2^0 = d % 2^0
    rw [pow_zero,Nat.mod_one,Nat.mod_one]
    decide
  | succ m ih =>
    have step : u (m+1) =
        if triangular (u m) % 2^(m+1) = d % 2^(m+1) then u m else 2^(m+1)-1-u m := rfl
    rw [step,pow_succ']
    split
    · exact ⟨by omega,by assumption⟩
    · have e := (either_bit (by positivity) ih.2).resolve_left (by assumption)
      exact ⟨by omega,by rw [fold _ _ ih.1,Nat.add_mul_mod_self_right,e]⟩

lemma tri_unique {m j k : ℕ} (hj : j < 2^m) (hk : k < 2^m)
    (e : triangular j % (2^m) = triangular k % (2^m)) : j = k := by
  let f (x : Fin (2^m)) : Fin (2^m) := ⟨triangular x % (2^m),Nat.mod_lt _ (by positivity)⟩
  have hf : Function.Surjective f := by
    intro x
    have hyx := lifted x m
    obtain ⟨hy,he⟩ := hyx
    exact ⟨⟨_,hy⟩, Fin.ext (he.trans (Nat.mod_eq_of_lt x.isLt))⟩
  exact congrArg Fin.val ((Finite.injective_iff_surjective.mpr hf) (a₁ := ⟨j,hj⟩)
    (a₂ := ⟨k,hk⟩) (Fin.ext e))

lemma within {v n : ℕ} (hn : 1 ≤ n) (hv : v < 10^n) :
    2 * adjacentDifferences v < 2^(4*n) := by
  have hb : 10^n ≤ 2^(4*n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hh := pow_succ (10:ℕ) (n-1)
  rw [Nat.sub_add_cancel hn] at hh
  have := diff_small hv
  omega

lemma top_bits {n d j : ℕ} (hd : 2*d < 2^(4*n)) (hj : j < 2^(4*n))
    (he : triangular j % 2^(4*n) = d % 2^(4*n)) :
    j / 2^(2*n) < 2^(2*n) ∧ (j / 2^(2*n) = 0 ↔ isTriangular d) := by
  have hpow : 2^(4*n) = 2^(2*n)*2^(2*n) := by
    rw [← pow_add,show 2*n+2*n=4*n by omega]
  have hle : 2^(2*n) ≤ (2:ℕ)^(4*n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.div_lt_iff_lt_mul (by positivity),← hpow,
    Nat.div_eq_zero_iff_lt (by positivity),square_test]
  refine ⟨hj,?_⟩
  constructor
  · intro h
    have ht : triangular j < 2^(4*n) := by
      rw [hpow]
      have hm := Nat.mul_le_mul h.le (show j+1 ≤ 2^(2*n) by omega)
      have := double_tri j
      omega
    rw [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (by omega : d < 2^(4*n))] at he
    exact ⟨j,he⟩
  · rintro ⟨a,rfl⟩
    have ha : a < 2^(2*n) := by
      by_contra! h
      have hm := Nat.mul_le_mul h (show 2^(2*n) ≤ a+1 by omega)
      rw [hpow] at hd
      have := double_tri a
      omega
    have eq := tri_unique hj (ha.trans_le hle) he
    exact eq ▸ ha

/-- A word with any set bit contributes zero by cancellation. -/
lemma walsh_all {m x : ℕ} (hx : x < 2^m) :
    (∑ s ∈ (range m).powerset, ∏ i ∈ s, if x.testBit i then (-1:ℤ) else 1) =
      if x=0 then (2:ℤ)^m else 0 := by
  rw [← Finset.prod_one_add]
  split
  · next e =>
    subst x
    simp
  · next h =>
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero h
    have him : i < m := by
      by_contra! hle
      have e := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hle))
      simp [hi] at e
    exact Finset.prod_eq_zero (mem_range.mpr him) (by simp [hi])

lemma exact_count (n : ℕ) (K : Finset ℕ) (D J : ℕ → ℕ)
    (small : ∀ k ∈ K, 2 * D k < 2^(4*n))
    (spec : ∀ k ∈ K, J k < 2^(4*n) ∧ triangular (J k) % 2^(4*n) = D k % 2^(4*n)) :
    (∑ k ∈ K, ∑ s ∈ (range (2*n)).powerset,
        ∏ i ∈ s, if (J k / 2^(2*n)).testBit i then (-1:ℤ) else 1) =
        ((K.filter fun k => isTriangular (D k)).card : ℤ) * 2^(2*n) := by
  calc
    _ = ∑ k ∈ K, if isTriangular (D k) then (2:ℤ)^(2*n) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      have h := top_bits (small k hk) (spec k hk).1 (spec k hk).2
      rw [walsh_all h.1]
      simp only [h.2]
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

open Polynomial in
/-- A Krawtchouk coefficient evaluates one Walsh degree in polynomial time.
The only data needed from the word are its length and Hamming weight. -/
lemma degree_sum (m x r : ℕ) :
    let h := ((range m).filter fun i => x.testBit i).card
    (∑ s ∈ (range m).powerset with s.card = r,
      ∏ i ∈ s, if x.testBit i then (-1:ℤ) else 1) =
      (((1-X)^h * (1+X)^(m-h) : ℤ[X])).coeff r := by
  intro h
  let w (i : ℕ) : ℤ := if x.testBit i then -1 else 1
  let A (i : ℕ) : ℤ[X] := 1 + C (w i) * X
  let p (i : ℕ) := x.testBit i = true
  have ha : (∏ i ∈ range m with p i, A i) = (1-X)^h := by
    calc
      _ = ∏ _i ∈ range m with p _i, (1-X : ℤ[X]) := by
        refine prod_congr rfl fun i hi => ?_
        have e : x.testBit i = true := (mem_filter.mp hi).2
        simp [A,w,e,sub_eq_add_neg]
      _ = _ := Finset.prod_const _
  have hb : (∏ i ∈ range m with ¬ p i, A i) = (1+X)^(m-h) := by
    have e := card_filter_add_card_filter_not (s := range m) p
    rw [card_range] at e
    have he : ((range m).filter fun i => ¬ p i).card = m-h := by
      change h + _ = m at e
      omega
    calc
      _ = ∏ _i ∈ range m with ¬ p _i, (1+X : ℤ[X]) := by
        refine prod_congr rfl fun i hi => ?_
        have ne : ¬ x.testBit i = true := (mem_filter.mp hi).2
        simp [A,w,ne]
      _ = _ := by rw [Finset.prod_const,he]
  have gen : ((1-X)^h * (1+X)^(m-h) : ℤ[X]) =
      ∑ s ∈ (range m).powerset, C (∏ i ∈ s, w i) * X^s.card := by
    rw [← ha,← hb,prod_filter_mul_prod_filter_not]
    unfold A
    rw [Finset.prod_one_add]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_mul_distrib,Finset.prod_const,map_prod]
  rw [gen,Polynomial.finsetSum_coeff,Finset.sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases e : s.card = r
  · simp [w,e]
  · simp [e,Ne.symm e]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087600.main := by
  intro low high n hn
  by_cases he : n ≤ 28
  · exact through28 n hn he
  let K := (range (Nat.sqrt (2*10^n)+1)).filter fun k =>
      10^(n-1) ≤ triangular k ∧ triangular k < 10^n
  let D (k : ℕ) := adjacentDifferences (triangular k)
  let u (d : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun t j =>
    if triangular j % 2^(t+1) = d % 2^(t+1) then j else 2^(t+1)-1-j)
  let J (k : ℕ) := u (D k) (4*n)
  let P (s : Finset ℕ) := s.card ≤ n
  let F (k : ℕ) (s : Finset ℕ) :=
    ∏ i ∈ s, if (J k / 2^(2*n)).testBit i then (-1:ℤ) else 1
  let A := (range (2*n)).powerset
  have hl : 0 < ∑ k ∈ K, ∑ s ∈ A with P s, F k s := low n (by omega)
  have hh : 0 ≤ ∑ k ∈ K, ∑ s ∈ A with ¬ P s, F k s := high n (by omega)
  have h := add_pos_of_pos_of_nonneg hl hh
  rw [← sum_add_distrib] at h
  have hp : 0 < ∑ k ∈ K, ∑ s ∈ A, F k s := by
    simpa only [sum_filter_add_sum_filter_not A P] using h
  have eq := exact_count n K D J
    (fun k hk => within hn (mem_filter.mp hk).2.2)
    (fun k _ => lifted (D k) (4*n))
  have hpos := lt_of_lt_of_eq hp eq
  have hne : (K.filter fun k => isTriangular (D k)).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0] at hpos
    simp at hpos
  obtain ⟨k,hk⟩ := hne
  obtain ⟨hk',ht⟩ := mem_filter.mp hk
  exact witness (mem_filter.mp hk').2.1 (mem_filter.mp hk').2.2 ht

end OMA.R_oeis_a087600_R1

