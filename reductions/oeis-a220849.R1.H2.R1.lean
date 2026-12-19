import OMAReductions.R_oeis_a220849_R1

/-!
# Fifth-power-free uniqueness and divisor counts for A220849

For a prime of exponent A in an input with t divisors, the valuation of
the output lies between two explicit polynomials after clearing denominators.
The upper bound sums prefixes of each prime-power row. For the lower bound,
each unordered divisor pair contributes its smaller member. Its prime exponent
is at least the smaller of the two exponents.

A collision with a cube-free input could increase only exponents from 2 to 3
on the side with more divisors. Two such increases are incompatible: the
joint lower bound counts the 256 ordered pairs in a four-by-four grid.
A single increase cannot offset any exponent decrease in the divisor count.
To reach exponent four, compare two output valuations as one input exponent grows.
A common cofactor contributes an error with nonpositive total over its divisor
pairs. Thus changing only two prime exponents cannot produce a collision.
Counting joint divisors for three increasing exponents then shows that any
collision requires a prime fourth power in each input. Grouping ordered divisor
pairs by their reduced ratio gives a further bound that uses the common order
of those ratios in both inputs. Exact divisor counts in each prime direction
exclude five families of exponent changes with any common coprime factor.
Exhaustion of the gain and loss lists for inputs of exponent at most four
therefore excludes fifth-power-free inputs altogether.

Credit: @sknowledge1
-/

namespace OMA.R_oeis_a220849_R1_H2_R1
open Finset OMA.S_oeis_a220849

/-- Separate equal divisor counts among inputs containing prime fifth powers.
The exponent bounds hold in both directions. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → ¬m ∣ n → ¬n ∣ m →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    m.divisors.card = n.divisors.card →
    (∃ p, p.Prime ∧ 5 ≤ m.factorization p) →
    (∃ q, q.Prime ∧ 5 ≤ n.factorization q) →
    (∀ p, p.Prime → 2*n.factorization p ≤ 3*m.factorization p ∧
      2*m.factorization p ≤ 3*n.factorization p) →
    (∀ u v : ℕ, ∃ k, k ≠ u ∧ k ≠ v ∧ m.factorization k ≠ n.factorization k) →
    (∀ p, p.Prime →
      let key (z : ℕ × ℕ) := (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
      let pairs (v : ℕ) := v.divisors ×ˢ v.divisors
      let multiplicity (v : ℕ) (z : ℕ × ℕ) : ℤ := ((pairs v).filter (fun u => key u = z)).card
      let centre (v q : ℕ) : ℤ := (v.divisors.card : ℤ) * (v.divisors.card + 1) * (v.factorization q : ℤ)
      let s := (pairs m).image key ∪ (pairs n).image key
      |centre n p - centre m p| ≤ ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
        |(z.1.factorization p : ℤ) - z.2.factorization p|) →
    (∀ (c p : ℕ) (l : List (ℕ × ℕ × ℕ)),
      let number (xs : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ → ℕ) := (xs.map (fun t => t.1 ^ e t)).prod
      let shape (q : ℕ) (t : ℕ × ℕ × ℕ) := (t.2.1, t.2.2, decide (t.1=q))
      (∀ t ∈ l, t.1.Prime) → (l.map Prod.fst).Nodup → p.Prime → c ≠ 0 → ¬p ∣ c →
      c.Coprime (number l (fun t => t.2.1)) → c.Coprime (number l (fun t => t.2.2)) →
      l.map (shape p) ∈ [[(2,3,true),(3,4,false),(3,2,false),(4,3,false)],
        [(2,3,true),(4,5,false),(4,3,false),(4,3,false)], [(3,4,true),(3,4,false),(4,3,false),(4,3,false)],
        [(5,6,true),(5,3,false),(2,3,false)], [(6,7,false),(5,6,true),(3,2,false)]] →
      m = c * number l (fun t => t.2.1) → n ≠ c * number l (fun t => t.2.2)) → a m ≠ a n

/-- Separate unequal divisor counts within the remaining window. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → ¬m ∣ n → ¬n ∣ m →
    m.primeFactors = n.primeFactors → 3 ≤ m.primeFactors.card →
    m.divisors.card < n.divisors.card → 2*n.divisors.card^2 < 3*m.divisors.card^2 →
    (∃ p, p.Prime ∧ 5 ≤ m.factorization p) →
    (∃ q, q.Prime ∧ 5 ≤ n.factorization q) →
    (∀ p, p.Prime → 2*n.factorization p ≤ 3*m.factorization p) →
    (∀ u v : ℕ, ∃ k, k ≠ u ∧ k ≠ v ∧ m.factorization k ≠ n.factorization k) →
    (∀ p, p.Prime →
      let key (z : ℕ × ℕ) := (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
      let pairs (v : ℕ) := v.divisors ×ˢ v.divisors
      let multiplicity (v : ℕ) (z : ℕ × ℕ) : ℤ := ((pairs v).filter (fun u => key u = z)).card
      let centre (v q : ℕ) : ℤ := (v.divisors.card : ℤ) * (v.divisors.card + 1) * (v.factorization q : ℤ)
      let s := (pairs m).image key ∪ (pairs n).image key
      |centre n p - centre m p| ≤ ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
        |(z.1.factorization p : ℤ) - z.2.factorization p|) →
    (∀ (c p : ℕ) (l : List (ℕ × ℕ × ℕ)),
      let number (xs : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ → ℕ) := (xs.map (fun t => t.1 ^ e t)).prod
      let shape (q : ℕ) (t : ℕ × ℕ × ℕ) := (t.2.1, t.2.2, decide (t.1=q))
      (∀ t ∈ l, t.1.Prime) → (l.map Prod.fst).Nodup → p.Prime → c ≠ 0 → ¬p ∣ c →
      c.Coprime (number l (fun t => t.2.1)) → c.Coprime (number l (fun t => t.2.2)) →
      l.map (shape p) ∈ [[(2,3,true),(3,4,false),(3,2,false),(4,3,false)],
        [(2,3,true),(4,5,false),(4,3,false),(4,3,false)], [(3,4,true),(3,4,false),(4,3,false),(4,3,false)],
        [(5,6,true),(5,3,false),(2,3,false)], [(6,7,false),(5,6,true),(3,2,false)]] →
      m = c * number l (fun t => t.2.1) → n ≠ c * number l (fun t => t.2.2)) → a m ≠ a n


theorem pair_identity (S : Finset ℕ) (f : ℕ → ℕ) :
    2 * (∑ x ∈ S, ∑ y ∈ S, if x ≤ y then f x else 0) =
    (∑ x ∈ S, ∑ y ∈ S, f (min x y)) + ∑ x ∈ S, f x := by
  have single (x y : ℕ) :
      (if x ≤ y then f x else 0) + (if y ≤ x then f y else 0) =
      f (min x y) + (if y = x then f x else 0) := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h.le, not_le.mpr h, h.ne']
    · simp
    · simp [h.le, not_le.mpr h, h.ne]
  conv_lhs => rw [two_mul]; rhs; rw [sum_comm]
  simp_rw [← sum_add_distrib, single, sum_add_distrib]
  simp

theorem pair_count (S : Finset ℕ) :
    2 * (∑ x ∈ S, ∑ y ∈ S, if x ≤ y then 1 else 0) = S.card * (S.card+1) := by
  simpa [mul_add] using pair_identity S (fun _ => 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a220849.R1.H1.lean (via LTS Wiki)
theorem prefix_weight (n p : ℕ) :
    (a n).factorization p =
    ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, if x ≤ y then x.factorization p else 0 := by
  unfold a
  rw [Nat.factorization_prod (fun d _ => (OMA.R_oeis_a220849_R1.prefix_pos n d).ne'), Finset.sum_apply', sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [Nat.factorization_prod (fun e he => (Nat.pos_of_mem_divisors (mem_filter.mp he).1).ne'),
    Finset.sum_apply', sum_filter]

theorem row_exp {p c : ℕ} (hp : p.Prime) (hc : c ≠ 0) (hn : ¬p ∣ c) (i : ℕ) :
    (p^i*c).factorization p = i := by
  simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc, hp.factorization,
    Nat.factorization_eq_zero_of_not_dvd hn]

theorem grid_sum {M : Type*} [AddCommMonoid M] {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) (f : ℕ → M) :
    ∑ d ∈ (p^A*r).divisors, f d =
    ∑ c ∈ r.divisors, ∑ i ∈ range (A+1), f (p^i*c) := by
  let box := r.divisors ×ˢ range (A+1)
  let v (z : ℕ × ℕ) := p^z.2*z.1
  have e : (p^A*r).divisors = box.image v := by
    ext d
    simp only [Nat.divisors_mul, Finset.mem_mul, Nat.mem_divisors_prime_pow hp, box, v,
      Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,c,hc,rfl⟩
      exact ⟨(c,i),⟨hc,by omega⟩,rfl⟩
    · rintro ⟨⟨c,i⟩,⟨hc,hi⟩,rfl⟩
      exact ⟨p^i,⟨i,by omega,rfl⟩,c,hc,rfl⟩
  rw [e, sum_image]
  · exact sum_product _ _ _
  · rintro ⟨c,i⟩ h ⟨d,j⟩ h' eq
    have hc := (mem_product.mp h).1
    have hd := (mem_product.mp h').1
    change p^i*c = p^j*d at eq
    have val := congrArg (fun x : ℕ => x.factorization p) eq
    change (p^i*c).factorization p = (p^j*d).factorization p at val
    rw [row_exp hp (Nat.pos_of_mem_divisors hc).ne' (fun he => nr (he.trans (Nat.dvd_of_mem_divisors hc))),
      row_exp hp (Nat.pos_of_mem_divisors hd).ne' (fun he => nr (he.trans (Nat.dvd_of_mem_divisors hd)))] at val
    subst j
    have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) eq
    subst d
    rfl

theorem row_card {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    (p^A*r).divisors.card = r.divisors.card * (A+1) := by
  simpa using grid_sum hp nr A (fun _ => (1:ℕ))

theorem row_triangle (n : ℕ) : 2 * (∑ i ∈ range (n+1), i) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.mul_add, ih]; ring

theorem row_prefix (p c d A : ℕ) (hp : 0 < p) :
    2 * (∑ i ∈ range (A+1), if p^i*c ≤ d then i else 0) ≤
      A * (∑ i ∈ range (A+1), if p^i*c ≤ d then 1 else 0) := by
  induction A with
  | zero => simp
  | succ A ih =>
    by_cases hb : p^(A+1)*c ≤ d
    · have h (i : ℕ) (hi : i ∈ range (A+1+1)) : p^i*c ≤ d :=
        (Nat.mul_le_mul_right c (Nat.pow_le_pow_right hp (by simpa using hi : i ≤ A+1))).trans hb
      simp only [sum_congr rfl (fun i hi => if_pos (h i hi) : ∀ i ∈ range (A+1+1), (if p^i*c ≤ d then i else 0) = i)]
      have ones : (∑ i ∈ range (A+1+1), if p^i*c ≤ d then 1 else 0) = A+1+1 :=
        by rw [sum_congr rfl (fun i hi => if_pos (h i hi) : ∀ i ∈ range (A+1+1), (if p^i*c ≤ d then 1 else 0) = 1)]; simp
      rw [ones, row_triangle]
    · simp only [sum_range_succ (n:=A+1), if_neg hb, add_zero]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem row_not_dvd {p c r : ℕ} (nr : ¬p ∣ r) (hc : c ∈ r.divisors) : ¬p ∣ c :=
  fun h => nr (h.trans (Nat.dvd_of_mem_divisors hc))

theorem upper {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    4 * (a (p^A*r)).factorization p ≤
      A * ((p^A*r).divisors.card * ((p^A*r).divisors.card+1)) := by
  let D := (p^A*r).divisors
  have cut (d : ℕ) :
      2 * (∑ x ∈ D, if x ≤ d then x.factorization p else 0) ≤
        A * (∑ x ∈ D, if x ≤ d then 1 else 0) := by
    dsimp only [D]
    rw [grid_sum hp nr, grid_sum hp nr, mul_sum, mul_sum]
    refine sum_le_sum fun c hc => ?_
    simp_rw [row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nr hc)]
    exact row_prefix p c d A hp.pos
  have h := sum_le_sum (s:=D) (fun d _ => cut d)
  simp only [← mul_sum] at h
  rw [sum_comm, ← prefix_weight] at h
  have cnt := pair_count D
  rw [sum_comm] at cnt
  change 4 * (a (p^A*r)).factorization p ≤ A * (D.card * (D.card+1))
  rw [← cnt]
  nlinarith only [h]

theorem min_sum (A : ℕ) :
    6 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j) = A*(A+1)*(2*A+1) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [sum_range_succ']
    simp only [sum_range_succ' (n:=A+1), Nat.min_zero, Nat.zero_min,
      min_add_add_right, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      add_zero, Nat.mul_zero]
    nlinarith only [ih]

theorem min_total {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    r.divisors.card^2 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j) ≤
      ∑ x ∈ (p^A*r).divisors, ∑ y ∈ (p^A*r).divisors, (min x y).factorization p := by
  rw [grid_sum hp nr]
  simp_rw [grid_sum hp nr]
  calc
    _ = ∑ c ∈ r.divisors, ∑ i ∈ range (A+1), ∑ d ∈ r.divisors,
          ∑ j ∈ range (A+1), min i j := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun c hc => sum_le_sum fun i _ => sum_le_sum fun d hd => sum_le_sum fun j _ => ?_
      rcases le_total (p^i*c) (p^j*d) with h | h
      · rw [min_eq_left h, row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nr hc)]
        exact min_le_left _ _
      · rw [min_eq_right h, row_exp hp (Nat.pos_of_mem_divisors hd).ne' (row_not_dvd nr hd)]
        exact min_le_right _ _

theorem diag_sum {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    2 * (∑ x ∈ (p^A*r).divisors, x.factorization p) = r.divisors.card*(A*(A+1)) := by
  rw [grid_sum hp nr, mul_sum]
  calc
    _ = ∑ _c ∈ r.divisors, A*(A+1) := by
      refine sum_congr rfl fun c hc => ?_
      simp_rw [row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nr hc)]
      exact row_triangle A
    _ = _ := by simp

theorem lower {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A : ℕ) :
    A*(2*A+1)*(p^A*r).divisors.card^2 + 3*(A+1)*A*(p^A*r).divisors.card ≤
      12*(A+1)*(a (p^A*r)).factorization p := by
  let D := (p^A*r).divisors
  have pair := pair_identity D (fun x => x.factorization p)
  rw [← prefix_weight] at pair
  have small := min_total hp nr A
  have diag := diag_sum hp nr A
  have s := min_sum A
  have amplified := Nat.mul_le_mul_left 6 small
  rw [show 6 * (r.divisors.card^2 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j)) =
      r.divisors.card^2 * (6 * (∑ i ∈ range (A+1), ∑ j ∈ range (A+1), min i j)) by ring, s] at amplified
  dsimp only [D] at pair
  rw [row_card hp nr]
  have bound : r.divisors.card^2 * (A*(A+1)*(2*A+1)) + 3 * (r.divisors.card * (A*(A+1))) ≤
      12 * (a (p^A*r)).factorization p := by omega
  exact (by nlinarith only [Nat.mul_le_mul_left (A+1) bound])

theorem bands {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    4*(a n).factorization p ≤ n.factorization p*(n.divisors.card*(n.divisors.card+1)) ∧
    n.factorization p*(2*n.factorization p+1)*n.divisors.card^2 +
        3*(n.factorization p+1)*n.factorization p*n.divisors.card ≤
      12*(n.factorization p+1)*(a n).factorization p := by
  have eq := Nat.ordProj_mul_ordCompl_eq_self n p
  have hi := upper hp (Nat.not_dvd_ordCompl hp hn) (n.factorization p)
  have lo := lower hp (Nat.not_dvd_ordCompl hp hn) (n.factorization p)
  rw [eq] at hi lo
  exact ⟨hi,lo⟩

theorem divisor_count_pos {n : ℕ} (hn : n ≠ 0) : 0 < n.divisors.card :=
  Finset.card_pos.mpr ⟨n, Nat.mem_divisors_self n hn⟩

theorem exponent_bound {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (ht : m.divisors.card ≤ n.divisors.card) (eq : a m = a n) :
    2*n.factorization p ≤ 3*m.factorization p := by
  let b := m.factorization p
  let A := n.factorization p
  let s := m.divisors.card
  let t := n.divisors.card
  have ub := (bands hm hp).1
  rw [eq] at ub
  change 4*(a n).factorization p ≤ b*(s*(s+1)) at ub
  have lb := (bands hn hp).2
  change A*(2*A+1)*t^2 + 3*(A+1)*A*t ≤ 12*(A+1)*(a n).factorization p at lb
  have hst : s*(s+1) ≤ t*(t+1) := Nat.mul_le_mul ht (Nat.succ_le_succ ht)
  have h := Nat.mul_le_mul_left (3*(A+1)) (ub.trans (Nat.mul_le_mul_left b hst))
  have pos : 0 < t := divisor_count_pos hn
  change 2*A ≤ 3*b
  by_contra! bad
  have hb : 3*b*(A+1) < A*(2*A+1) := by nlinarith only [Nat.mul_le_mul_right (A+1) (show 3*b+1 ≤ 2*A by omega)]
  have hbig := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos pos (n:=2))
  have hlin := Nat.mul_le_mul_left (3*(A+1)*t) (show b ≤ A by omega)
  nlinarith only [lb,h,hbig,hlin]

theorem count_band {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (ht : m.divisors.card ≤ n.divisors.card) (inc : m.factorization p < n.factorization p)
    (eq : a m = a n) : 2*n.divisors.card^2 < 3*m.divisors.card^2 := by
  let b := m.factorization p
  let A := n.factorization p
  let s := m.divisors.card
  let t := n.divisors.card
  change b < A at inc
  have ub := (bands hm hp).1
  rw [eq] at ub
  change 4*(a n).factorization p ≤ b*(s*(s+1)) at ub
  have lb := (bands hn hp).2
  change A*(2*A+1)*t^2 + 3*(A+1)*A*t ≤ 12*(A+1)*(a n).factorization p at lb
  have h := Nat.mul_le_mul_left (3*(A+1)) ub
  have lin := Nat.mul_le_mul_left (3*(A+1)) (Nat.mul_le_mul inc.le ht)
  have hc : 2*((A+1)*b) < A*(2*A+1) := by
    nlinarith only [Nat.mul_le_mul_left (2*(A+1)) (show b+1 ≤ A by omega)]
  have hs := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (divisor_count_pos hn) (n:=2))
  change 2*t^2 < 3*s^2
  by_contra! bad
  have imp := Nat.mul_le_mul_left ((A+1)*b) bad
  nlinarith only [h, lb, lin, hs, imp]

theorem two_decomp {p q n : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) :
    ∃ r : ℕ, r ≠ 0 ∧ ¬p ∣ r ∧ ¬q ∣ r ∧
      n = p^(n.factorization p)*(q^(n.factorization q)*r) ∧
      ∀ k, r.factorization k = if k = p ∨ k = q then 0 else n.factorization k := by
  let s := ordCompl[p] n
  let r := ordCompl[q] s
  have sn : s ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have sv : s.factorization q = n.factorization q := by simp [s, Nat.factorization_ordCompl, pq.symm]
  refine ⟨r,(Nat.ordCompl_pos q sn).ne', (fun h => Nat.not_dvd_ordCompl hp hn (h.trans (Nat.ordCompl_dvd s q))),
    Nat.not_dvd_ordCompl hq sn, ?_, ?_⟩
  · have u := Nat.ordProj_mul_ordCompl_eq_self s q
    change q^(s.factorization q)*r=s at u
    rw [sv] at u
    rw [u]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  · intro k
    change (ordCompl[q] s).factorization k = _
    rw [Nat.factorization_ordCompl, show s.factorization = n.factorization.erase p from Nat.factorization_ordCompl n p]
    by_cases h : k = p
    · subst k; simp [pq]
    · by_cases hh : k = q
      · subst k; simp
      · simp [h,hh]

theorem two_profile {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (pr : ¬p ∣ r) (qr : ¬q ∣ r) (A B : ℕ) (he : n = p^A*(q^B*r)) (f : ℕ → ℕ → ℕ) :
    ∑ x ∈ n.divisors, f (x.factorization p) (x.factorization q) =
      r.divisors.card * ∑ j ∈ range (B+1), ∑ i ∈ range (A+1), f i j := by
  have npq : ¬p ∣ q^B*r := by
    exact fun h => (hp.dvd_mul.mp h).elim
        (fun u => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow u))) pr
  rw [he, grid_sum hp npq, grid_sum hq qr]
  calc
    _ = ∑ _c ∈ r.divisors, ∑ j ∈ range (B+1), ∑ i ∈ range (A+1), f i j := by
      refine sum_congr rfl fun c hc => sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      have cp := row_not_dvd pr hc
      have cq := row_not_dvd qr hc
      have cn := (Nat.pos_of_mem_divisors hc).ne'
      have sn := mul_ne_zero (pow_ne_zero j hq.ne_zero) cn
      have sp : ¬p ∣ q^j*c := fun h => (hp.dvd_mul.mp h).elim
        (fun u => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow u))) cp
      rw [row_exp hp sn sp, Nat.factorization_mul (pow_ne_zero i hp.ne_zero) sn]
      simp [hp.factorization_pow, pq.symm, row_exp hq cn cq]
    _ = _ := by simp

theorem two_card {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (pr : ¬p ∣ r) (qr : ¬q ∣ r) (A B : ℕ) (he : n = p^A*(q^B*r)) :
    n.divisors.card = r.divisors.card*((B+1)*(A+1)) := by
  simpa using two_profile hp hq pq pr qr A B he (fun _ _ => 1)

theorem joint_three {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (pr : ¬p ∣ r) (qr : ¬q ∣ r) (he : n = p^3*(q^3*r)) :
    540*r.divisors.card^2+48*r.divisors.card ≤
      2*((a n).factorization p + (a n).factorization q) := by
  let w (x : ℕ) := x.factorization p + x.factorization q
  have pair := pair_identity n.divisors w
  have eq (x y : ℕ) : (if x ≤ y then w x else 0) =
      (if x ≤ y then x.factorization p else 0) + (if x ≤ y then x.factorization q else 0) := by
    by_cases h : x ≤ y <;> simp [h,w]
  simp_rw [eq,sum_add_distrib,←prefix_weight] at pair
  have diag := two_profile hp hq pq pr qr 3 3 he (fun i j => i+j)
  have dc : (∑ j ∈ range (3+1), ∑ i ∈ range (3+1), (i+j)) = 48 := by decide
  rw [dc] at diag
  have hmin : (∑ x ∈ n.divisors, ∑ y ∈ n.divisors, min (w x) (w y)) ≤
      ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, w (min x y) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => by
      rcases le_total x y with h|h
      · rw [min_eq_left h]; exact min_le_left _ _
      · rw [min_eq_right h]; exact min_le_right _ _
  let U := range (3+1)
  have single (x : ℕ) := two_profile hp hq pq pr qr 3 3 he (fun i j => min (w x) (i+j))
  change ∀ x, (∑ y ∈ n.divisors, min (w x) (w y)) =
    r.divisors.card*(∑ j ∈ U, ∑ i ∈ U, min (w x) (i+j)) at single
  simp_rw [single] at hmin
  rw [←mul_sum] at hmin
  have outer := two_profile hp hq pq pr qr 3 3 he
    (fun i j => ∑ l ∈ U, ∑ k ∈ U, min (i+j) (k+l))
  change (∑ x ∈ n.divisors, ∑ l ∈ U, ∑ k ∈ U, min (w x) (k+l)) = _ at outer
  rw [outer] at hmin
  have mc : (∑ j ∈ U, ∑ i ∈ U, ∑ l ∈ U, ∑ k ∈ U, min (i+j) (k+l)) = 540 := by decide
  change r.divisors.card*(r.divisors.card*(∑ j ∈ U, ∑ i ∈ U, ∑ l ∈ U, ∑ k ∈ U, min (i+j) (k+l))) ≤ _ at hmin
  rw [mc] at hmin
  change (∑ x ∈ n.divisors, w x) = r.divisors.card*48 at diag
  nlinarith only [hmin,pair,diag]

theorem increasing_prime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hd : ¬n ∣ m) :
    ∃ p, p.Prime ∧ m.factorization p < n.factorization p := by
  by_contra! h
  apply hd
  apply (Nat.factorization_le_iff_dvd hn hm).mp
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

theorem no_double_gain {m n p q : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (pq : p ≠ q) (pm : m.factorization p ≤ 2) (qm : m.factorization q ≤ 2)
    (pn : n.factorization p = 3) (qn : n.factorization q = 3)
    (ht : m.divisors.card ≤ n.divisors.card) (eq : a m = a n) : False := by
  obtain ⟨r,rn,pr,qr,he,_⟩ := two_decomp hn hp hq pq
  rw [pn,qn] at he
  have cnt := two_card hp hq pq pr qr 3 3 he
  have lower := joint_three hp hq pq pr qr he
  have u := (bands hm hp).1
  have v := (bands hm hq).1
  rw [eq] at u v
  have cmp := Nat.mul_le_mul ht (Nat.succ_le_succ ht)
  have up := u.trans (Nat.mul_le_mul pm cmp)
  have uq := v.trans (Nat.mul_le_mul qm cmp)
  rw [cnt] at up uq
  have pos := divisor_count_pos rn
  nlinarith only [lower,up,uq,pos,sq_nonneg r.divisors.card]

theorem collision_cubes {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : ¬m ∣ n) (hnm : ¬n ∣ m)
    (ht : m.divisors.card ≤ n.divisors.card) (eq : a m = a n) :
    (∃ p, p.Prime ∧ 3 ≤ m.factorization p) ∧ (∃ p, p.Prime ∧ 3 ≤ n.factorization p) := by
  obtain ⟨p,hp,inc⟩ := increasing_prime hm hn hnm
  have ep := exponent_bound hm hn hp ht eq
  refine ⟨?_,⟨p,hp,by omega⟩⟩
  by_contra! small
  have pm := small p hp
  have pn : n.factorization p = 3 := by omega
  have p2 : m.factorization p = 2 := by omega
  have rest (k : ℕ) (kp : k ≠ p) : n.factorization k ≤ m.factorization k := by
    by_contra! hi
    have hk : k.Prime := by
      by_contra h
      simp [Nat.factorization_eq_zero_of_not_prime n h] at hi
    have km := small k hk
    have kn := exponent_bound hm hn hk ht eq
    exact no_double_gain hm hn hp hk kp.symm (by omega) (by omega) pn (by omega) ht eq
  obtain ⟨q,hq,dec⟩ := increasing_prime hn hm hmn
  have pq : p ≠ q := by rintro rfl; omega
  obtain ⟨r,rn,pr,qr,he,hv⟩ := two_decomp hn hp hq pq
  obtain ⟨s,sn,ps,qs,hf,hw⟩ := two_decomp hm hp hq pq
  have rs : r ∣ s := by
    apply (Nat.factorization_le_iff_dvd rn sn).mp
    intro k
    rw [hv,hw]
    split_ifs with h
    · rfl
    · exact rest k (fun e => h (Or.inl e))
  have cards := card_le_card (Nat.divisors_subset_of_dvd sn rs)
  have cn := two_card hp hq pq pr qr _ _ he
  have cm := two_card hp hq pq ps qs _ _ hf
  rw [pn] at cn
  rw [p2] at cm
  have qm := small q hq
  have ratio : (n.factorization q + 1)*(3+1) < (m.factorization q+1)*(2+1) := by omega
  have pos := divisor_count_pos rn
  have lt := Nat.mul_lt_mul_of_pos_left ratio pos
  have le := Nat.mul_le_mul_right ((m.factorization q+1)*(2+1)) cards
  omega

/-- A cube-free positive integer is the unique input with its output. -/
theorem cube_free_input {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (free : ∀ p, p.Prime → m.factorization p ≤ 2) (eq : a m = a n) : m = n := by
  by_contra h
  have nd {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (ne : u ≠ v) (same : a u = a v) : ¬ u ∣ v := by
    intro hd
    have lt := lt_of_le_of_ne (Nat.le_of_dvd hv hd) ne
    exact (OMA.R_oeis_a220849_R1.strict_of_dvd hu lt hd).ne same
  have mn := nd hm hn h eq
  have nm := nd hn hm (Ne.symm h) eq.symm
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · obtain ⟨p,hp,hv⟩ := (collision_cubes hm.ne' hn.ne' mn nm ht eq).1
    have := free p hp
    omega
  · obtain ⟨p,hp,hv⟩ := (collision_cubes hn.ne' hm.ne' nm mn ht eq.symm).2
    have := free p hp
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a220849.R1.H1.lean (via LTS Wiki)
-- The prime-power row and switch formulas below are due to @kelanok.
theorem first_sum (k : ℕ) : ∑ i ∈ range k, (i:ℚ) = (k:ℚ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

theorem cut_sum (f : ℕ → ℚ) {r t : ℕ} (hr : r ≤ t) :
    (∑ i ∈ range t, if i < r then f i else 0) = ∑ i ∈ range r, f i := by
  rw [← sum_filter]
  have eq : (range t).filter (· < r)=range r := by ext i; simp; omega
  rw [eq]

theorem switch_subsum (t i h : ℕ) (hi : i < t) :
    (∑ l ∈ range t, if l+h < i then (1:ℚ) else 0) = (i-h : ℕ) := by
  simp_rw [show ∀ l, l+h < i ↔ l < i-h from by intro; omega]
  rw [cut_sum (fun _ => 1) (by omega)]
  simp

theorem loss_subsum (t i h : ℕ) (hi : i < t) :
    (∑ l ∈ range t, if l+h < i then (i:ℚ)-l else 0) =
      (i-h : ℕ)*(i:ℚ)-(i-h : ℕ)*(((i-h : ℕ):ℚ)-1)/2 := by
  simp_rw [show ∀ l, l+h < i ↔ l < i-h from by intro; omega]
  rw [cut_sum (fun l => (i:ℚ)-l) (by omega),sum_sub_distrib,first_sum]
  simp


/- Growing one prime-power row increases its own valuation faster than any other prime valuation at the displayed common rate. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 7000000 in
theorem coordinate_growth {p₀ q₀ r₀ : ℕ} (hp₀ : p₀.Prime) (hq₀ : q₀.Prime) (pq₀ : p₀ ≠ q₀)
    (r₀nz : r₀ ≠ 0) (pr₀ : ¬p₀ ∣ r₀) (A₀ : ℕ) :
    let t : ℚ := A₀+1
    (t+1)^2*(2*t+1)*((a (p₀^A₀*r₀)).factorization p₀:ℚ) <
      2*t^3*((a (p₀^(A₀+1)*r₀)).factorization p₀:ℚ) ∧
    2*t^3*((a (p₀^(A₀+1)*r₀)).factorization q₀:ℚ) ≤
      (t+1)^2*(2*t+1)*((a (p₀^A₀*r₀)).factorization q₀:ℚ) := by
  let leftScale (t : ℚ) := (t+1)^2*(2*t+1)
  let rightScale (t : ℚ) := 2*t^3
  let switches (K : ℚ) := K*(K+1)/2
  let own (t K : ℚ) := t^2*(t-1)/2-t*switches K+K*(K+1)*(2*K+1)/6
  let diag (t : ℚ) := t*(t-1)*(t+1)/6

  have own_active (u s : ℚ) (hu : 0 ≤ u) (hs : 0 ≤ s) :
      0 < rightScale (u+s+1)*own (u+s+1+1) (u+1)-leftScale (u+s+1)*own (u+s+1) u := by
    have eq : 6*(rightScale (u+s+1)*own (u+s+1+1) (u+1)-leftScale (u+s+1)*own (u+s+1) u) = 3*s^5 + 3*s^4*u + 12*s^4 + 3*s^3*u^2 + 21*s^3*u + 27*s^3 + 11*s^2*u^3 + 51*s^2*u^2 + 79*s^2*u + 42*s^2 + 10*s*u^4 + 59*s*u^3 + 125*s*u^2 + 112*s*u + 36*s + 2*u^5 + 17*u^4 + 53*u^3 + 76*u^2 + 50*u + 12 := by
      unfold leftScale rightScale own switches
      ring
    have pos : 0 < 3*s^5 + 3*s^4*u + 12*s^4 + 3*s^3*u^2 + 21*s^3*u + 27*s^3 + 11*s^2*u^3 + 51*s^2*u^2 + 79*s^2*u + 42*s^2 + 10*s*u^4 + 59*s*u^3 + 125*s*u^2 + 112*s*u + 36*s + 2*u^5 + 17*u^4 + 53*u^3 + 76*u^2 + 50*u + 12 := by positivity
    linarith only [eq,pos]

  have own_inactive (s : ℚ) (hs : 0 ≤ s) :
      0 < rightScale (s+1)*own (s+1+1) 0-leftScale (s+1)*own (s+1) 0 := by
    have eq : 6*(rightScale (s+1)*own (s+1+1) 0-leftScale (s+1)*own (s+1) 0) = 3*s^5 + 24*s^4 + 75*s^3 + 114*s^2 + 84*s + 24 := by
      unfold leftScale rightScale own switches
      ring
    have pos : 0 < 3*s^5 + 24*s^4 + 75*s^3 + 114*s^2 + 84*s + 24 := by positivity
    linarith only [eq,pos]

  have diag_gap (s : ℚ) (hs : 0 ≤ s) :
      0 < rightScale (s+1)*diag (s+1+1)-leftScale (s+1)*diag (s+1) := by
    have eq : 6*(rightScale (s+1)*diag (s+1+1)-leftScale (s+1)*diag (s+1)) = s^5 + 7*s^4 + 22*s^3 + 38*s^2 + 34*s + 12 := by
      unfold leftScale rightScale diag
      ring
    have pos : 0 < s^5 + 7*s^4 + 22*s^3 + 38*s^2 + 34*s + 12 := by positivity
    linarith only [eq,pos]

  have switch_low (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ (2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u)+1)-((2*u + v + 1)+1)^2*switches (u)) := by
    have eq : 1*((2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u)+1)-((2*u + v + 1)+1)^2*switches (u))) = 2*u^2 + 2*u*v^2 + 2*u + v^3 + v^2 := by
      unfold switches
      ring
    have pos : 0 ≤ 2*u^2 + 2*u*v^2 + 2*u + v^3 + v^2 := by positivity
    linarith only [eq,pos]

  have switch_high (u v : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ (2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u + v)+1)-((2*u + v + 1)+1)^2*switches (u + v)) := by
    have eq : 1*((2*u + v + 1)*((2*u + v + 1)+1)^2-4*((2*u + v + 1)^2*switches ((u + v)+1)-((2*u + v + 1)+1)^2*switches (u + v))) = 2*u^2 + 2*u*v^2 + 4*u*v + 2*u + v^3 + 3*v^2 + 2*v := by
      unfold switches
      ring
    have pos : 0 ≤ 2*u^2 + 2*u*v^2 + 4*u*v + 2*u + v^3 + 3*v^2 + 2*v := by positivity
    linarith only [eq,pos]


  let sw (t h : ℕ) : ℚ := switches (t-(h+1) : ℕ)
  let ow (t h : ℕ) : ℚ := own t (t-(h+1) : ℕ)
  have sw_nonneg (t h : ℕ) : 0 ≤ sw t h := by unfold sw switches; positivity

  have ow_rate {t : ℕ} (ht : 0<t) (h : ℕ) :
      leftScale t * ow t h < rightScale t * ow (t+1) h := by
    unfold ow
    by_cases active : h<t
    · let u := t-(h+1)
      have A : t=u+h+1 := by dsimp [u]; omega
      have B : t+1-(h+1)=u+1 := by omega
      change _*own _ (u:ℚ) < _
      rw [B]
      have e : (t:ℚ)=(u:ℚ)+h+1 := by exact_mod_cast A
      have z := own_active (u:ℚ) h (by positivity) (by positivity)
      dsimp only [leftScale,rightScale,own,switches] at z ⊢
      push_cast
      rw [e]
      linarith only [z]
    · have a : t-(h+1)=0 := by omega
      have b : t+1-(h+1)=0 := by omega
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      rw [a,b]
      have z := own_inactive (s:ℚ) (by positivity)
      dsimp only [leftScale,rightScale,own,switches] at z ⊢
      push_cast
      linarith only [z]

  have diag_rate {t : ℕ} (ht : 0<t) :
      leftScale t * diag t < rightScale t * diag (t+1 : ℕ) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have z := diag_gap (s:ℚ) (by positivity)
    dsimp only [leftScale,rightScale,diag] at z ⊢
    push_cast
    linarith only [z]

  have sw_rate {t : ℕ} (ht : 0<t) (h : ℕ) :
      4*((t:ℚ)^2 * sw (t+1) h - (t+1:ℚ)^2 * sw t h) ≤ t*(t+1:ℚ)^2 := by
    unfold sw
    by_cases active : h<t
    · let u := t-(h+1)
      have a : t=u+h+1 := by dsimp [u]; omega
      have b : t+1-(h+1)=u+1 := by omega
      change 4*(_*switches _ - _*switches (u:ℚ)) ≤ _
      rw [b]
      push_cast
      rcases le_total u h with low | high
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le low
        have e : (t:ℚ)=2*(u:ℚ)+v+1 := by exact_mod_cast (by omega : t=2*u+v+1)
        rw [e]
        linarith only [switch_low (u:ℚ) v (by positivity) (by positivity)]
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le high
        have e : (t:ℚ)=2*(h:ℚ)+v+1 := by exact_mod_cast (by omega : t=2*h+v+1)
        have f : (u:ℚ)=h+(v:ℚ) := by exact_mod_cast hv
        rw [e,f]
        linarith only [switch_high (h:ℚ) v (by positivity) (by positivity)]
    · have a : t-(h+1)=0 := by omega
      have b : t+1-(h+1)=0 := by omega
      simp only [a,b,Nat.cast_zero,switches,zero_mul,zero_div,mul_zero,sub_self]
      positivity

  let loss (t K : ℚ) := t*switches K-K*(K+1)*(2*K+1)/6

  have triangular_switch (t h : ℕ) :
      (∑ i ∈ range t, ((i-h : ℕ):ℚ))=switches ((t-(h+1):ℕ):ℚ) := by
    induction t with
    | zero => simp [switches]
    | succ t ih =>
      rw [sum_range_succ,ih]
      by_cases hi : h < t
      · have a : t-h=t-(h+1)+1 := by omega
        have b : t+1-(h+1)=t-h := by omega
        rw [b,a]
        push_cast
        unfold switches
        ring
      · simp [show t-h=0 by omega, show t+1-(h+1)=0 by omega,
          show t-(h+1)=0 by omega,switches]

  have triangular_loss (t h : ℕ) :
      (∑ i ∈ range t, (((i-h : ℕ):ℚ)*i-((i-h : ℕ):ℚ)*(((i-h : ℕ):ℚ)-1)/2)) =
        loss t ((t-(h+1):ℕ):ℚ) := by
    induction t with
    | zero => simp [loss,switches]
    | succ t ih =>
      rw [sum_range_succ,ih]
      by_cases hi : h < t
      · have a : t-h=t-(h+1)+1 := by omega
        have b : t+1-(h+1)=t-h := by omega
        rw [b,a]
        push_cast
        unfold loss switches
        ring
      · simp [show t-h=0 by omega,show t+1-(h+1)=0 by omega,
          show t-(h+1)=0 by omega,loss,switches]

  have pair_own (t h : ℕ) :
      (∑ i ∈ range t, ∑ l ∈ range t, if l+h < i then (l:ℚ) else i) =
      own t ((t-(h+1):ℕ):ℚ) := by
    have eq (i l : ℕ) : (if l+h < i then (l:ℚ) else i) =
        i-(if l+h < i then (i:ℚ)-l else 0) := by split <;> ring
    simp_rw [eq,sum_sub_distrib]
    rw [sum_congr rfl (g:=fun i => ((i-h : ℕ):ℚ)*i-((i-h : ℕ):ℚ)*(((i-h : ℕ):ℚ)-1)/2)
      (fun i hi => loss_subsum t i h (mem_range.mp hi)),triangular_loss]
    simp only [sum_const,card_range,nsmul_eq_mul]
    rw [←mul_sum,first_sum]
    unfold own loss
    ring

  have pair_other (t h j k : ℕ) :
      (∑ i ∈ range t, ∑ l ∈ range t, if l+h < i then (k:ℚ) else j) =
        j*(t:ℚ)^2+((k:ℚ)-j)*switches ((t-(h+1):ℕ):ℚ) := by
    have eq (i l : ℕ) : (if l+h < i then (k:ℚ) else j) =
        (j:ℚ)+((k:ℚ)-j)*(if l+h < i then (1:ℚ) else 0) := by split <;> ring
    simp_rw [eq,sum_add_distrib,←mul_sum]
    rw [sum_congr rfl (g:=fun i => ((i-h : ℕ):ℚ))
      (fun i hi => switch_subsum t i h (mem_range.mp hi)),triangular_switch]
    simp only [sum_const,card_range,nsmul_eq_mul]
    ring

  have same_own (t : ℕ) :
      (∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then (i:ℚ) else 0)=diag t := by
    have g (l : ℕ) (hl : l∈range t) : (∑ i ∈ range t, if i ≤ l then (i:ℚ) else 0) =
        (l:ℚ)*(l+1)/2 := by
      simp_rw [← Nat.lt_succ_iff]
      rw [cut_sum (fun i => (i:ℚ)) (by have := mem_range.mp hl; omega),first_sum]
      push_cast
      ring
    rw [sum_congr rfl g]
    clear g
    induction t with
    | zero => simp [diag]
    | succ t ih => rw [sum_range_succ,ih]; unfold diag; push_cast; ring

  have same_other (t k : ℕ) :
      (∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then (k:ℚ) else 0) = (k:ℚ)*t*(t+1)/2 := by
    have g (l : ℕ) (hl : l∈range t) : (∑ i ∈ range t, if i ≤ l then (k:ℚ) else 0) =
        (l+1:ℚ)*k := by
      simp_rw [← Nat.lt_succ_iff]
      rw [cut_sum (fun _ => (k:ℚ)) (by have := mem_range.mp hl; omega)]
      simp
    rw [sum_congr rfl g]
    clear g
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ,ih]; push_cast; ring

  let block (p t c d : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
    ∑ i ∈ range t, ∑ l ∈ range t, if p^i*c ≤ p^l*d then w i c else 0

  let total (p t c d : ℕ) (w : ℕ → ℕ → ℚ) : ℚ :=
    block p t c d w + block p t d c w

  have total_symm (p t c d : ℕ) (w : ℕ → ℕ → ℚ) :
      total p t c d w = total p t d c w := add_comm _ _

  have cutoff_test {p c d : ℕ} (hp : p.Prime) (hc : 0 < c) (cd : c ≤ d) (i l : ℕ) :
      p^l*d < p^i*c ↔ l + Nat.log p (d/c) < i := by
    have df : 0 < d/c := Nat.div_pos cd hc
    by_cases li : l ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le li
      rw [pow_add,Nat.mul_assoc,Nat.mul_lt_mul_left (pow_pos hp.pos l),
        Nat.add_lt_add_iff_left, Nat.log_lt_iff_lt_pow hp.one_lt df.ne', Nat.div_lt_iff_lt_mul hc]
    · have pl : p^i ≤ p^l := Nat.pow_le_pow_right hp.pos (by omega)
      have := Nat.mul_le_mul pl cd
      omega

  have cross {p c d : ℕ} (hp : p.Prime) (hc : 0 < c) (cd : c < d) (pc : ¬p ∣ c)
      (pd : ¬p ∣ d) (t : ℕ) (w : ℕ → ℕ → ℚ) :
      total p t c d w = ∑ i ∈ range t, ∑ l ∈ range t,
        if l + Nat.log p (d/c) < i then w l d else w i c := by
    unfold total block
    conv_lhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    have ne : p^i*c ≠ p^l*d := by
      intro eq
      have e := congrArg (fun k : ℕ => k.factorization p) eq
      change (p^i*c).factorization p = (p^l*d).factorization p at e
      rw [row_exp hp hc.ne' pc,row_exp hp (hc.trans cd).ne' pd] at e
      subst l
      exact cd.ne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) eq)
    have e := cutoff_test hp hc cd.le i l
    by_cases h : p^l*d < p^i*c
    · simp [h.le,h.not_ge,e.mp h]
    · have h' := lt_of_le_of_ne (le_of_not_gt h) ne
      simp [h'.le,h'.not_ge,mt e.mpr h]

  have diagonal {p c : ℕ} (hp : p.Prime) (hc : 0 < c) (t : ℕ) (w : ℕ → ℕ → ℚ) :
      block p t c c w = ∑ l ∈ range t, ∑ i ∈ range t, if i ≤ l then w i c else 0 := by
    unfold block
    rw [sum_comm]
    simp_rw [Nat.mul_le_mul_right_iff hc, pow_le_pow_iff_right₀ hp.one_lt]

  have own_rate {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 0 < t) {c d : ℕ}
      (hc : 0 < c) (hd : 0 < d) (pc : ¬p ∣ c) (pd : ¬p ∣ d) :
      leftScale t * total p t c d (fun i _ => i) <
        rightScale t * total p (t+1) c d (fun i _ => i) := by
    have ltcase {u v : ℕ} (hu : 0 < u) (uv : u < v) (pu : ¬p ∣ u) (pv : ¬p ∣ v) :
        leftScale t * total p t u v (fun i _ => i) <
          rightScale t * total p (t+1) u v (fun i _ => i) := by
      simp_rw [cross hp hu uv pu pv,pair_own]
      exact ow_rate ht _
    rcases lt_trichotomy c d with h|rfl|h
    · exact ltcase hc h pc pd
    · simp_rw [total,diagonal hp hc,same_own,mul_add]
      exact add_lt_add (diag_rate ht) (diag_rate ht)
    · rw [total_symm p t c d (fun i _ => i), total_symm p (t+1) c d (fun i _ => i)]
      exact ltcase hd h pd pc

  have switch_step_lower {t : ℕ} (_ht : 0<t) (h : ℕ) :
      -(t:ℚ)^2*(t+1)^2/2 ≤ rightScale t*sw (t+1) h - leftScale t*sw t h := by
    by_cases hh : h < t
    · let u := t-(h+1)
      have tu : t=u+h+1 := by dsimp [u]; omega
      have un : t+1-(h+1)=u+1 := by omega
      unfold sw
      rw [un,show t-(h+1)=u from rfl]
      push_cast
      have te : (t:ℚ)=(u:ℚ)+h+1 := by exact_mod_cast tu
      unfold rightScale leftScale switches
      rw [te]
      apply sub_nonneg.mp
      ring_nf
      positivity
    · have a : t-(h+1)=0 := by omega
      have b : t+1-(h+1)=0 := by omega
      simp only [sw,a,b,Nat.cast_zero,switches,zero_mul,zero_div,mul_zero,sub_self]
      nlinarith only [sq_nonneg ((t:ℚ)*(t+1))]

  have switch_step_upper {t : ℕ} (ht : 0<t) (h : ℕ) :
      rightScale t*sw (t+1) h - leftScale t*sw t h ≤ (t:ℚ)^2*(t+1)^2/2 := by
    have v := sw_rate (t:=t) ht h
    have hx := mul_nonneg (sq_nonneg ((t:ℚ)+1)) (sw_nonneg t h)
    unfold rightScale leftScale
    nlinarith only [mul_nonneg (show 0 ≤ (t:ℚ) by positivity) (sub_nonneg.mpr v),hx]

  let penalty (u v : ℚ) := |v-u|/2 - min u v

  have cross_bound {t : ℕ} (ht : 0<t) (h b e : ℕ) :
      rightScale t*(b*(t+1:ℚ)^2 + ((e:ℚ)-b)*sw (t+1) h) -
        leftScale t*(b*(t:ℚ)^2 + ((e:ℚ)-b)*sw t h) ≤ (t:ℚ)^2*(t+1)^2*penalty b e := by
    let D := (t:ℚ)^2*(t+1)^2
    have base : rightScale t*(t+1:ℚ)^2-leftScale t*(t:ℚ)^2 = -D := by
      unfold rightScale leftScale D
      ring
    have v : -(D/2) ≤ rightScale t*sw (t+1) h-leftScale t*sw t h := by
      dsimp [D]
      linarith only [switch_step_lower ht h]
    have u := switch_step_upper ht h
    change _ ≤ D/2 at u
    by_cases be : (b:ℚ) ≤ e
    · simp only [penalty,abs_of_nonneg (sub_nonneg.mpr be),min_eq_left be]
      nlinarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr be), congrArg (fun z : ℚ => (b:ℚ)*z) base]
    · have eb := le_of_not_ge be
      simp only [penalty,abs_of_nonpos (sub_nonpos.mpr eb),min_eq_right eb]
      have w := mul_le_mul_of_nonpos_left v (sub_nonpos.mpr eb)
      have de := mul_nonneg (show 0 ≤ D by dsimp [D]; positivity) (sub_nonneg.mpr eb)
      nlinarith only [w,de,congrArg (fun z : ℚ => (b:ℚ)*z) base]

  have other_rate {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : 0 < t) {c d : ℕ}
      (hc : 0 < c) (hd : 0 < d) (pc : ¬p ∣ c) (pd : ¬p ∣ d) (v : ℕ → ℕ) :
      rightScale t*total p (t+1) c d (fun _ k => v k) - leftScale t*total p t c d (fun _ k => v k) ≤
        (t:ℚ)^2*(t+1)^2*penalty (v c) (v d) := by
    have ltcase {u z : ℕ} (hu : 0<u) (uz : u < z) (pu : ¬p ∣ u) (pz : ¬p ∣ z) :
        rightScale t*total p (t+1) u z (fun _ k => v k) - leftScale t*total p t u z (fun _ k => v k) ≤
          (t:ℚ)^2*(t+1)^2*penalty (v u) (v z) := by
      rw [cross hp hu uz pu pz (t+1) (fun _ k => v k),cross hp hu uz pu pz t (fun _ k => v k)]
      rw [pair_other,pair_other]
      push_cast
      simpa only [sw, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right] using cross_bound ht (Nat.log p (z/u)) (v u) (v z)
    rcases lt_trichotomy c d with h|rfl|h
    · exact ltcase hc h pc pd
    · simp_rw [total,diagonal hp hc,same_other]
      simp only [penalty,sub_self,abs_zero,zero_div,min_self,zero_sub]
      unfold leftScale rightScale
      push_cast
      have hb : 0 ≤ (v c:ℚ) * t * (t+1) * (3*t+1) := by positivity
      nlinarith only [hb]
    · rw [total_symm p t c d (fun _ k => v k),total_symm p (t+1) c d (fun _ k => v k)]
      have hs : penalty (v c) (v d) = penalty (v d) (v c) := by unfold penalty; rw [abs_sub_comm,min_comm]
      rw [hs]
      exact ltcase hd h pd pc

  have factor_total {p r : ℕ} (hp : p.Prime) (nr : ¬p ∣ r) (A z : ℕ)
      (w : ℕ → ℕ → ℚ) (hw : ∀ c ∈ r.divisors, ∀ i, ((p^i*c).factorization z:ℚ) = w i c) :
      2*((a (p^A*r)).factorization z:ℚ) =
        ∑ c ∈ r.divisors, ∑ d ∈ r.divisors, total p (A+1) c d w := by
    have baseSum : ((a (p^A*r)).factorization z:ℚ) =
        ∑ x ∈ (p^A*r).divisors, ∑ y ∈ (p^A*r).divisors, if x ≤ y then (x.factorization z:ℚ) else 0 := by
      exact_mod_cast prefix_weight (p^A*r) z
    rw [grid_sum hp nr] at baseSum
    simp_rw [grid_sum hp nr] at baseSum
    have one : ((a (p^A*r)).factorization z:ℚ) =
        ∑ c ∈ r.divisors, ∑ d ∈ r.divisors, block p (A+1) c d w := by
      rw [baseSum]
      refine sum_congr rfl fun c hc => ?_
      rw [sum_comm]
      unfold block
      simp_rw [hw c hc]
    rw [two_mul,one]
    conv_lhs => rhs; rw [sum_comm]
    simp_rw [←sum_add_distrib,total]

  have uniform_penalty (B : ℕ) :
      (∑ i ∈ range (B+1), ∑ j ∈ range (B+1), penalty i j) ≤ 0 := by
    have ev (i j : ℕ) : penalty i j = ((i:ℚ)+j)/2-2*(min i j:ℕ) := by
      rcases le_total i j with h|h
      · have le : (i:ℚ) ≤ j := by exact_mod_cast h
        simp [penalty,abs_of_nonneg (sub_nonneg.mpr le),min_eq_left le,min_eq_left h]
        ring
      · have le : (j:ℚ) ≤ i := by exact_mod_cast h
        simp [penalty,abs_of_nonpos (sub_nonpos.mpr le),min_eq_right le,min_eq_right h]
        ring
    have mi : 6*(∑ i ∈ range (B+1), ∑ j ∈ range (B+1), (min i j : ℕ) : ℚ) =
        B*(B+1:ℚ)*(2*B+1) := by exact_mod_cast min_sum B
    have tr := first_sum (B+1)
    push_cast at tr
    simp_rw [ev,add_div,sum_sub_distrib,sum_add_distrib,←sum_div,←mul_sum]
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [←mul_sum]
    have sign : 0 ≤ (B:ℚ)*(B+1)*((B:ℚ)-1) := by
      rcases B with _|B
      · simp
      · push_cast; ring_nf; positivity
    nlinarith only [mi, congrArg (fun z : ℚ => z*((B:ℚ)+1)) tr,sign]

  have sum_penalty {r q : ℕ} (hr : r ≠ 0) (hq : q.Prime) :
      (∑ c ∈ r.divisors, ∑ d ∈ r.divisors, penalty (c.factorization q) (d.factorization q)) ≤ 0 := by
    let v := ordCompl[q] r
    let B := r.factorization q
    have eq : q^B*v = r := Nat.ordProj_mul_ordCompl_eq_self r q
    have nd : ¬q ∣ v := Nat.not_dvd_ordCompl hq hr
    have uniform (f : ℕ → ℚ) : (∑ c ∈ r.divisors, f (c.factorization q)) =
        v.divisors.card * ∑ i ∈ range (B+1), f i := by
      conv_lhs => rw [←eq]
      rw [grid_sum hq nd]
      calc
        _ = ∑ _c ∈ v.divisors, ∑ i ∈ range (B+1), f i := by
          exact sum_congr rfl fun c hc => sum_congr rfl fun i _ => congrArg f
            (row_exp hq (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd nd hc) i)
        _ = _ := by simp
    have inner (c : ℕ) := uniform (fun j => penalty (c.factorization q) j)
    simp_rw [inner,←mul_sum]
    rw [uniform (fun i => ∑ j ∈ range (B+1), penalty i j)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (uniform_penalty B))

  have rates {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
      (hr : r ≠ 0) (pr : ¬p ∣ r) (A : ℕ) :
      leftScale (A+1:ℚ)*((a (p^A*r)).factorization p:ℚ) <
        rightScale (A+1:ℚ)*((a (p^(A+1)*r)).factorization p:ℚ) ∧
      rightScale (A+1:ℚ)*((a (p^(A+1)*r)).factorization q:ℚ) ≤
        leftScale (A+1:ℚ)*((a (p^A*r)).factorization q:ℚ) := by
    let t := A+1
    have ht : 0<t := Nat.succ_pos _
    let D := r.divisors
    have ne : D.Nonempty := ⟨r,Nat.mem_divisors_self r hr⟩
    have wc (c : ℕ) (hc : c ∈ D) (i : ℕ) : ((p^i*c).factorization p:ℚ) = i := by
      exact_mod_cast row_exp hp (Nat.pos_of_mem_divisors hc).ne' (row_not_dvd pr hc) i
    have wd (c : ℕ) (hc : c ∈ D) (i : ℕ) : ((p^i*c).factorization q:ℚ) = (c.factorization q:ℚ) := by
      simp [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (Nat.pos_of_mem_divisors hc).ne',
        hp.factorization_pow,pq.symm]
    have toP (k : ℕ) := factor_total hp pr k p _ wc
    have toQ (k : ℕ) := factor_total hp pr k q _ wd
    constructor
    · have a1 := sum_lt_sum_of_nonempty ne (fun c hc => sum_lt_sum_of_nonempty ne (fun d hd =>
        own_rate hp ht (Nat.pos_of_mem_divisors hc) (Nat.pos_of_mem_divisors hd)
          (row_not_dvd pr hc) (row_not_dvd pr hd)))
      simp only [←mul_sum] at a1
      dsimp only [t,D] at a1
      rw [←toP,←toP] at a1
      dsimp only [leftScale,rightScale] at a1 ⊢
      push_cast at a1
      linarith only [a1]
    · let v := fun c : ℕ => c.factorization q
      have a2 := sum_le_sum (s:=D) (fun c hc => sum_le_sum (s:=D) (fun d hd =>
        other_rate hp ht (Nat.pos_of_mem_divisors hc) (Nat.pos_of_mem_divisors hd)
          (row_not_dvd pr hc) (row_not_dvd pr hd) v))
      simp only [sum_sub_distrib,←mul_sum] at a2
      have sign := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (t:ℚ)^2*(t+1)^2 by positivity) (sum_penalty hr hq)
      dsimp only [t,D,v] at a2 sign
      rw [←toQ,←toQ] at a2
      dsimp only [leftScale,rightScale] at a2 ⊢
      push_cast at a2 sign
      linarith only [a2,sign]

  exact rates hp₀ hq₀ pq₀ r₀nz pr₀ A₀

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a220849.R1.H1.lean (via LTS Wiki)
-- The prime-power row and switch formulas below are due to @kelanok.
theorem compare_ratios {L R x y X Y : ℚ} (hr : 0 < R) (hx : 0 ≤ x)
    (hy : 0 < y) (hY : 0 < Y) (grow : L*x < R*X) (bound : R*Y ≤ L*y) : x/y < X/Y := by
  apply (div_lt_div_iff₀ hy hY).mpr
  apply (mul_lt_mul_iff_right₀ hr).mp
  linarith only [mul_lt_mul_of_pos_right grow hy, mul_le_mul_of_nonneg_left bound hx]


theorem separate_two {p q r A B C D : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
    (hr : r ≠ 0) (pr : ¬p ∣ r) (qr : ¬q ∣ r) (ac : A < C) (db : D < B)
    (hD : 0 < D) :
    a (p^A*(q^B*r)) ≠ a (p^C*(q^D*r)) := by
  let ratioAt (p q n : ℕ) : ℚ :=
    ((a n).factorization p:ℚ) / ((a n).factorization q:ℚ)

  have denominator {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (qd : q ∣ n) :
      0 < ((a n).factorization q:ℚ) := by
    have mem : q ∈ (a n).primeFactors := by
      rw [OMA.R_oeis_a220849_R1.support (Nat.pos_of_ne_zero hn)]
      exact hq.mem_primeFactors qd hn
    rw [←Nat.support_factorization, Finsupp.mem_support_iff] at mem
    exact_mod_cast Nat.pos_of_ne_zero mem

  have rise {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q)
      (hr : r ≠ 0) (pr : ¬p ∣ r) (qr : q ∣ r) :
      StrictMono (fun A => ratioAt p q (p^A*r)) := by
    apply strictMono_nat_of_lt_succ
    intro A
    obtain ⟨grow,bound⟩ := coordinate_growth hp hq pq hr pr A
    have pos (k : ℕ) := denominator (mul_ne_zero (pow_ne_zero k hp.ne_zero) hr) hq
      (qr.trans (dvd_mul_left r (p^k)))
    exact compare_ratios (by positivity) (by positivity) (pos A) (pos (A+1)) grow bound

  have nondiv {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≠ q) (nr : ¬p ∣ r)
      (B : ℕ) : ¬p ∣ q^B*r := fun h => (hp.dvd_mul.mp h).elim
        (fun u => pq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow u))) nr

  have hpp := hp.pos
  have hqq := hq.pos
  have hrp := Nat.pos_of_ne_zero hr
  let m := p^A*(q^B*r)
  let n := p^C*(q^D*r)
  let v := p^C*(q^B*r)
  have qrB := (dvd_pow_self q (show B ≠ 0 by omega)).trans (dvd_mul_right (q^B) r)
  have prC := (dvd_pow_self p (show C ≠ 0 by omega)).trans (dvd_mul_right (p^C) r)
  have h1 : ratioAt p q m < ratioAt p q v :=
    rise hp hq pq (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hr) (nondiv hp hq pq pr _) qrB ac
  have h2 := rise hq hp pq.symm (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hr)
    (nondiv hq hp pq.symm qr _) prC db
  change ratioAt q p (q^D*(p^C*r)) < ratioAt q p (q^B*(p^C*r)) at h2
  rw [show q^D*(p^C*r)=n by dsimp [n]; ring,show q^B*(p^C*r)=v by dsimp [v]; ring] at h2
  have pn : 0 < ((a n).factorization p:ℚ) := by
    apply denominator (by dsimp [n]; positivity) hp
    exact (dvd_pow_self p (by omega : C≠0)).trans (dvd_mul_right _ _)
  have pv : 0 < ((a v).factorization p:ℚ) := by
    apply denominator (by dsimp [v]; positivity) hp
    exact (dvd_pow_self p (by omega : C≠0)).trans (dvd_mul_right _ _)
  have qn : 0 < ((a n).factorization q:ℚ) := by
    apply denominator (by dsimp [n]; positivity) hq
    exact ((dvd_pow_self q hD.ne').trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have qv : 0 < ((a v).factorization q:ℚ) :=
    denominator (by dsimp [v]; positivity) hq (qrB.trans (dvd_mul_left _ _))
  have rev : ratioAt p q v < ratioAt p q n := by
    have xy := (div_lt_div_iff₀ pn pv).mp h2
    apply (div_lt_div_iff₀ qv qn).mpr
    linarith only [xy]
  intro eq
  change a m = a n at eq
  have impossible := h1.trans rev
  unfold ratioAt at impossible
  rw [eq] at impossible
  exact (lt_irrefl _ impossible)

theorem single_pair {m n p q : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (inc : m.factorization p < n.factorization p) (dec : n.factorization q < m.factorization q)
    (support : m.primeFactors = n.primeFactors)
    (rest : ∀ k, k ≠ p → k ≠ q → n.factorization k = m.factorization k) : a m ≠ a n := by
  have pq : p ≠ q := by rintro rfl; omega
  obtain ⟨r,hr,pr,qr,em,wm⟩ := two_decomp hm hp hq pq
  obtain ⟨s,hs,ps,qs,en,wn⟩ := two_decomp hn hp hq pq
  have sr : s=r := Nat.eq_of_factorization_eq hs hr (fun k => by
    rw [wm,wn]
    by_cases h : k=p ∨ k=q
    · simp [h]
    · exact (if_neg h).trans ((rest k (fun e => h (Or.inl e)) (fun e => h (Or.inr e))).trans (if_neg h).symm))
  subst s
  have hqm : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  rw [support,← Nat.support_factorization,Finsupp.mem_support_iff] at hqm
  have h := separate_two hp hq pq hr pr qr inc dec (Nat.pos_of_ne_zero hqm)
  rwa [←em,←en] at h

theorem gain_prime {m n p : ℕ} (inc : m.factorization p < n.factorization p) : p.Prime := by
  by_contra h
  simp [Nat.factorization_eq_zero_of_not_prime n h] at inc


theorem centred_valuation {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    4 * ((a n).factorization p : ℤ) =
      (n.divisors.card : ℤ) * (n.divisors.card + 1) * (n.factorization p : ℤ) -
      ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, (if x ≤ y then (y.factorization p : ℤ) - x.factorization p else (x.factorization p : ℤ) - y.factorization p) := by
  let tilt (p x y : ℕ) : ℤ :=
    if x ≤ y then (y.factorization p : ℤ) - x.factorization p
    else (x.factorization p : ℤ) - y.factorization p
  change 4 * ((a n).factorization p : ℤ) = _ - ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, tilt p x y
  let D := n.divisors
  let f (d : ℕ) : ℤ := d.factorization p
  have dr : 2 * (∑ x ∈ n.divisors, x.factorization p) =
      n.divisors.card * n.factorization p := by
    let c := ordCompl[p] n
    let e := n.factorization p
    have h : p^e*c=n := Nat.ordProj_mul_ordCompl_eq_self n p
    have nd : ¬p ∣ c := Nat.not_dvd_ordCompl hp hn
    have ds := diag_sum hp nd e
    have dc := row_card hp nd e
    rw [h] at ds dc
    rw [ds, dc]
    dsimp only [e]
    ring
  have diag : 2 * (∑ x ∈ D, f x) = (D.card : ℤ)*f n := by
    dsimp only [D, f]
    exact_mod_cast dr
  have pn := pair_identity D (fun x => x.factorization p)
  change 2 * (∑ x ∈ n.divisors, ∑ y ∈ n.divisors,
    if x ≤ y then x.factorization p else 0) = _ at pn
  rw [← prefix_weight] at pn
  have pair : 2*((a n).factorization p : ℤ) =
      (∑ x ∈ D, ∑ y ∈ D, f (min x y)) + ∑ x ∈ D, f x := by
    dsimp only [f]
    exact_mod_cast pn
  have cell (x y : ℕ) : tilt p x y = f x + f y - 2 * f (min x y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h]; simp only [tilt, if_pos h]; dsimp [f]; ring
    · rw [min_eq_right h]; dsimp only [tilt]
      split_ifs with h'
      · have := le_antisymm h h'; subst y; ring
      · dsimp [f]; ring
  have sumTilt : (∑ x ∈ D, ∑ y ∈ D, tilt p x y) =
      2 * D.card * (∑ x ∈ D, f x) - 2 * (∑ x ∈ D, ∑ y ∈ D, f (min x y)) := by
    simp only [cell, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]
    ring
  change _ = (D.card : ℤ) * (D.card + 1) * f n - _
  rw [show n.divisors = D from rfl, sumTilt]
  nlinarith only [pair,diag,congrArg (fun x : ℤ => (D.card : ℤ)*x) diag]

/- A collision bounds the difference of the centred prime exponents by the
weighted difference of the two divisor-ratio histograms. -/
set_option maxHeartbeats 1800000 in
theorem collision_necessary {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
    (eq : a m = a n) :
    let key (z : ℕ × ℕ) := (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
    let pairs (v : ℕ) := v.divisors ×ˢ v.divisors
    let multiplicity (v : ℕ) (z : ℕ × ℕ) : ℤ := ((pairs v).filter (fun u => key u = z)).card
    let centre (v q : ℕ) : ℤ := (v.divisors.card : ℤ) * (v.divisors.card + 1) * (v.factorization q : ℤ)
    let s := (pairs m).image key ∪ (pairs n).image key
    |centre n p - centre m p| ≤ ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
      |(z.1.factorization p : ℤ) - z.2.factorization p| := by
  intro key pairs multiplicity centre s
  let tilt (p x y : ℕ) : ℤ :=
    if x ≤ y then (y.factorization p : ℤ) - x.factorization p
    else (x.factorization p : ℤ) - y.factorization p
  have centred {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
      4 * ((a n).factorization p : ℤ) =
        (n.divisors.card : ℤ) * (n.divisors.card + 1) * (n.factorization p : ℤ) -
        ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, tilt p x y := centred_valuation hn hp
  have tilt_scale {c x y : ℕ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
      tilt p (c*x) (c*y) = tilt p x y := by
    simp only [tilt, Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hc),
      Nat.factorization_mul hc hx, Nat.factorization_mul hc hy, Finsupp.add_apply, Nat.cast_add]
    split <;> ring
  have tilt_key {z : ℕ × ℕ} (hx : 0 < z.1) (hy : 0 < z.2) (p : ℕ) :
      tilt p (key z).1 (key z).2 = tilt p z.1 z.2 := by
    let c := z.1.gcd z.2
    have a : c * (key z).1 = z.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have b : c * (key z).2 = z.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have pos : c ≠ 0 := (Nat.gcd_pos_of_pos_left _ hx).ne'
    have px : (key z).1 ≠ 0 := fun h => by rw [h, mul_zero] at a; omega
    have py : (key z).2 ≠ 0 := fun h => by rw [h, mul_zero] at b; omega
    simpa only [a,b] using (tilt_scale pos px py p).symm
  have grouped {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (s : Finset (ℕ × ℕ))
      (cover : ∀ u ∈ pairs n, key u ∈ s) :
      4 * ((a n).factorization p : ℤ) = centre n p -
        ∑ z ∈ s, multiplicity n z * tilt p z.1 z.2 := by
    rw [centred hn hp]
    apply congrArg (fun v : ℤ => centre n p - v)
    have hh := sum_fiberwise_of_maps_to' cover (fun z => tilt p z.1 z.2)
    simp only [sum_const, nsmul_eq_mul] at hh
    change _ = ∑ z ∈ s, _ * _
    rw [show (∑ z ∈ s, multiplicity n z * tilt p z.1 z.2) = _ from hh]
    rw [← sum_product']
    apply sum_congr rfl
    intro z hz
    exact (tilt_key (Nat.pos_of_mem_divisors (mem_product.mp hz).1)
      (Nat.pos_of_mem_divisors (mem_product.mp hz).2) p).symm
  have M := grouped hm hp s (fun u h => mem_union_left _ (mem_image_of_mem key h))
  have N := grouped hn hp s (fun u h => mem_union_right _ (mem_image_of_mem key h))
  rw [eq] at M
  have e : centre n p - centre m p =
      ∑ z ∈ s, (multiplicity n z - multiplicity m z) * tilt p z.1 z.2 := by
    simp only [sub_mul, sum_sub_distrib]
    omega
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro z hz
  rw [abs_mul]
  have t : |tilt p z.1 z.2| = |(z.1.factorization p : ℤ) - z.2.factorization p| := by
    unfold tilt
    split
    · exact abs_sub_comm _ _
    · rfl
  rw [t]

open scoped Pointwise

/- Reduced divisor-ratio multiplicities separate five exponent patterns at arbitrary
distinct primes, even after multiplication by any common coprime factor. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem avoids_profiles {m n : ℕ} (eq : a m = a n) :
    ∀ (c p : ℕ) (l : List (ℕ × ℕ × ℕ)),
      let number (xs : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ → ℕ) := (xs.map (fun t => t.1 ^ e t)).prod
      let shape (q : ℕ) (t : ℕ × ℕ × ℕ) := (t.2.1, t.2.2, decide (t.1=q))
      (∀ t ∈ l, t.1.Prime) → (l.map Prod.fst).Nodup → p.Prime → c ≠ 0 → ¬p ∣ c →
      c.Coprime (number l (fun t => t.2.1)) → c.Coprime (number l (fun t => t.2.2)) →
      l.map (shape p) ∈ [[(2,3,true),(3,4,false),(3,2,false),(4,3,false)],
        [(2,3,true),(4,5,false),(4,3,false),(4,3,false)], [(3,4,true),(3,4,false),(4,3,false),(4,3,false)],
        [(5,6,true),(5,3,false),(2,3,false)], [(6,7,false),(5,6,true),(3,2,false)]] →
      m = c * number l (fun t => t.2.1) → n ≠ c * number l (fun t => t.2.2) := by
  intro c p l number shape pr nd hp hc pc cm cn profile hm hn
  let tilt (p x y : ℕ) : ℤ :=
    if x ≤ y then (y.factorization p : ℤ) - x.factorization p
    else (x.factorization p : ℤ) - y.factorization p
  have centred {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
      4 * ((a n).factorization p : ℤ) =
        (n.divisors.card : ℤ) * (n.divisors.card + 1) * (n.factorization p : ℤ) -
        ∑ x ∈ n.divisors, ∑ y ∈ n.divisors, tilt p x y := centred_valuation hn hp
  let key (z : ℕ × ℕ) : ℕ × ℕ :=
    (z.1 / z.1.gcd z.2, z.2 / z.1.gcd z.2)
  let pairs (n : ℕ) := n.divisors ×ˢ n.divisors
  let multiplicity (n : ℕ) (z : ℕ × ℕ) : ℤ :=
    ((pairs n).filter (fun u => key u = z)).card
  have tilt_scale {c x y : ℕ} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (p : ℕ) :
      tilt p (c*x) (c*y) = tilt p x y := by
    simp only [tilt, Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hc),
      Nat.factorization_mul hc hx, Nat.factorization_mul hc hy, Finsupp.add_apply, Nat.cast_add]
    split <;> ring
  let centre (n p : ℕ) : ℤ :=
    (n.divisors.card : ℤ) * (n.divisors.card + 1) * (n.factorization p : ℤ)
  have product_sum {c n : ℕ} (co : c.Coprime n) (f : ℕ → ℤ) :
      ∑ x ∈ (c*n).divisors, f x =
      ∑ u ∈ c.divisors, ∑ v ∈ n.divisors, f (u*v) := by
    have im := (Nat.divisors_mul c n).trans Finset.mul_def
    have inj : Set.InjOn (fun z : ℕ × ℕ => z.1*z.2) (c.divisors ×ˢ n.divisors : Finset _) :=
      Finset.card_image_iff.mp (by
      rw [← im, co.card_divisors_mul, card_product])
    rw [im, sum_image inj]
    exact sum_product' _ _ (fun u v => f (u*v))
  let term (p c d : ℕ) (z : ℕ × ℕ) : ℤ :=
    if c*z.1 ≤ d*z.2 then (z.2.factorization p : ℤ) - z.1.factorization p
    else (z.1.factorization p : ℤ) - z.2.factorization p
  have term_original {p c d x y : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
      (pc : ¬p ∣ c) (pd : ¬p ∣ d) (hx : x ≠ 0) (hy : y ≠ 0) :
      tilt p (c*x) (d*y) = term p c d (key (x,y)) := by
    let z := key (x,y)
    let g := x.gcd y
    have e : g * z.1 = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have f : g * z.2 = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have gz : g ≠ 0 := (Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hx)).ne'
    have za : z.1 ≠ 0 := fun h => hx (by rw [← e,h,mul_zero])
    have zb : z.2 ≠ 0 := fun h => hy (by rw [← f,h,mul_zero])
    have h := tilt_scale gz (mul_ne_zero hc za) (mul_ne_zero hd zb) p
    rw [mul_left_comm g c, e, mul_left_comm g d, f] at h
    rw [h]
    simp only [tilt, term, Nat.factorization_mul hc za, Nat.factorization_mul hd zb,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd pc,
      Nat.factorization_eq_zero_of_not_dvd pd, zero_add, z]
  have row {p c d n : ℕ} (hc : c ≠ 0) (hd : d ≠ 0) (pc : ¬p ∣ c) (pd : ¬p ∣ d)
      (s : Finset (ℕ × ℕ)) (cover : ∀ u ∈ pairs n, key u ∈ s) :
      (∑ x ∈ n.divisors, ∑ y ∈ n.divisors, tilt p (c*x) (d*y)) =
      ∑ z ∈ s, multiplicity n z * term p c d z := by
    have grouped := sum_fiberwise_of_maps_to' cover (term p c d)
    simp only [sum_const,nsmul_eq_mul] at grouped
    rw [show (∑ z ∈ s, multiplicity n z * term p c d z) = _ from grouped, ← sum_product']
    refine sum_congr rfl fun z hz => ?_
    exact term_original hc hd pc pd (Nat.pos_of_mem_divisors (mem_product.mp hz).1).ne'
      (Nat.pos_of_mem_divisors (mem_product.mp hz).2).ne'
  have expand {p c n : ℕ} (co : c.Coprime n) (pc : ¬p ∣ c)
      (s : Finset (ℕ × ℕ)) (cover : ∀ u ∈ pairs n, key u ∈ s) :
      (∑ x ∈ (c*n).divisors, ∑ y ∈ (c*n).divisors, tilt p x y) =
      ∑ d ∈ c.divisors, ∑ e ∈ c.divisors, ∑ z ∈ s, multiplicity n z * term p d e z := by
    rw [product_sum co]
    simp_rw [product_sum co]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    exact row (Nat.pos_of_mem_divisors hd).ne' (Nat.pos_of_mem_divisors he).ne'
      (fun h => pc (h.trans (Nat.dvd_of_mem_divisors hd)))
      (fun h => pc (h.trans (Nat.dvd_of_mem_divisors he))) s cover
  let distance (m n p : ℕ) : ℤ :=
    let s := (pairs m).image key ∪ (pairs n).image key
    ∑ z ∈ s, |multiplicity n z - multiplicity m z| *
        |(z.1.factorization p : ℤ) - z.2.factorization p|
  have common_bound {m n c p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : c ≠ 0)
      (cm : c.Coprime m) (cn : c.Coprime n) (hp : p.Prime) (pc : ¬p ∣ c)
      (eq : a (c*m) = a (c*n)) :
      |centre (c*n) p - centre (c*m) p| ≤ (c.divisors.card : ℤ)^2 * distance m n p := by
    let s := (pairs m).image key ∪ (pairs n).image key
    have M := centred (mul_ne_zero hc hm) hp
    have N := centred (mul_ne_zero hc hn) hp
    rw [eq, expand cm pc s (fun u h => mem_union_left _ (mem_image_of_mem key h))] at M
    rw [expand cn pc s (fun u h => mem_union_right _ (mem_image_of_mem key h))] at N
    let diff (z : ℕ × ℕ) := multiplicity n z - multiplicity m z
    have e : centre (c*n) p - centre (c*m) p =
        ∑ i ∈ c.divisors, ∑ j ∈ c.divisors, ∑ z ∈ s, diff z * term p i j z := by
      simp only [centre, diff, sub_mul, sum_sub_distrib]
      omega
    have rowBound (i j : ℕ) :
        |∑ z ∈ s, diff z * term p i j z| ≤ distance m n p := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro z hz
      rw [abs_mul]
      have exactAbs : |term p i j z| = |(z.1.factorization p : ℤ) - z.2.factorization p| := by
        unfold term
        split
        · exact abs_sub_comm _ _
        · rfl
      rw [exactAbs]
    rw [e]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ c.divisors, ∑ _j ∈ c.divisors, distance m n p :=
        sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => rowBound i j)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  have separates {m n c p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : c ≠ 0)
      (cm : c.Coprime m) (cn : c.Coprime n) (hp : p.Prime) (pc : ¬p ∣ c)
      (quadratic : distance m n p <
        (n.divisors.card : ℤ)^2*n.factorization p - (m.divisors.card : ℤ)^2*m.factorization p)
      (linear : (m.divisors.card : ℤ)*m.factorization p ≤ (n.divisors.card : ℤ)*n.factorization p) :
      a (c*m) ≠ a (c*n) := by
    intro eq
    have h := (le_abs_self _).trans (common_bound hm hn hc cm cn hp pc eq)
    have cp : (0 : ℤ) < c.divisors.card := by exact_mod_cast divisor_count_pos hc
    simp only [centre, cm.card_divisors_mul, cn.card_divisors_mul, Nat.cast_mul,
      Nat.factorization_mul hc hm, Nat.factorization_mul hc hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd pc, zero_add] at h
    nlinarith only [h, mul_lt_mul_of_pos_left quadratic (sq_pos_of_pos cp),
      mul_le_mul_of_nonneg_left linear cp.le]
  have fibre {n u v : ℕ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (co : u.Coprime v) :
      (pairs n).filter (fun z => key z = (u,v)) =
      ((if u*v ∣ n then (n/(u*v)).divisors else ∅) : Finset ℕ).image
        (fun k => (k*u, k*v)) := by
    ext z
    constructor
    · intro h
      obtain ⟨hz,hk⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      let k := z.1.gcd z.2
      have ex : k*u=z.1 := by
        have h1 : z.1 / k = u := congrArg Prod.fst hk
        rw [← h1]
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_left z.1 z.2)
      have ey : k*v=z.2 := by
        have h1 : z.2 / k = v := congrArg Prod.snd hk
        rw [← h1]
        exact Nat.mul_div_cancel' (Nat.gcd_dvd_right z.1 z.2)
      have hkpos : 0 < k := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hx)
      have kxn : k*u ∣ n := ex ▸ Nat.dvd_of_mem_divisors hx
      have kyn : k*v ∣ n := ey ▸ Nat.dvd_of_mem_divisors hy
      have kn : k ∣ n := (dvd_mul_right k u).trans kxn
      obtain ⟨s,hs⟩ := kn
      have us : u ∣ s := Nat.dvd_of_mul_dvd_mul_left hkpos (hs ▸ kxn)
      have vs : v ∣ s := Nat.dvd_of_mul_dvd_mul_left hkpos (hs ▸ kyn)
      obtain ⟨t,ht⟩ := co.mul_dvd_of_dvd_of_dvd us vs
      have form : n = k*t*(u*v) := by rw [hs,ht]; ring
      have uvn : u*v ∣ n := form ▸ dvd_mul_left _ _
      rw [if_pos uvn]
      refine mem_image.mpr ⟨k,?_,Prod.ext ex ey⟩
      rw [form,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (mul_ne_zero hu hv))]
      exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, fun h => hn (by rw [form,h,zero_mul])⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      split_ifs at hk with uvn
      · obtain ⟨kd,hnz⟩ := Nat.mem_divisors.mp hk
        have form : k*(u*v) ∣ n := by
          rw [mul_comm k]
          exact (Nat.dvd_div_iff_mul_dvd uvn).mp kd
        have hx : k*u ∣ n := dvd_trans (by exact ⟨v,by ring⟩) form
        have hy : k*v ∣ n := dvd_trans (by exact ⟨u,by ring⟩) form
        have kp := Nat.pos_of_mem_divisors hk
        refine mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hx,hn⟩,
          Nat.mem_divisors.mpr ⟨hy,hn⟩⟩,?_⟩
        simp [key,Nat.gcd_mul_left,co.gcd_eq_one,Nat.mul_div_cancel_left _ kp]
      · simp at hk
  have count {n u v : ℕ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (co : u.Coprime v) :
      multiplicity n (u,v) = if u*v ∣ n then ((n/(u*v)).divisors.card : ℤ) else 0 := by
    unfold multiplicity
    rw [fibre hn hu hv co, card_image_of_injective]
    · split_ifs <;> simp
    · intro x y e
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hu) (congrArg Prod.fst e)
  let keys (m n : ℕ) := (pairs m).image key ∪ (pairs n).image key
  have key_props {n : ℕ} {z : ℕ × ℕ} (h : z ∈ (pairs n).image key) :
      0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧ z.1*z.2 ∣ n := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    have q := mem_product.mp hw
    have hx := Nat.pos_of_mem_divisors q.1
    have hy := Nat.pos_of_mem_divisors q.2
    have g := Nat.gcd_pos_of_pos_left w.2 hx
    have ex : w.1.gcd w.2 * (key w).1 = w.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have ey : w.1.gcd w.2 * (key w).2 = w.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have co : (key w).1.Coprime (key w).2 := Nat.coprime_div_gcd_div_gcd g
    refine ⟨Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ex; omega),
      Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ey; omega), co, ?_⟩
    exact co.mul_dvd_of_dvd_of_dvd
      ((ex ▸ dvd_mul_left _ _).trans (Nat.dvd_of_mem_divisors q.1))
      ((ey ▸ dvd_mul_left _ _).trans (Nat.dvd_of_mem_divisors q.2))
  have no_second {u v p : ℕ} (co : u.Coprime v) (hp : p.Prime) (hu : p ∣ u) : ¬p ∣ v :=
    fun hv => hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd hu hv)
  have splits_bound (s : Finset (ℕ × ℕ)) {d : ℕ}
      (valid : ∀ z ∈ s, 0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2) :
      (s.filter (fun z => z.1*z.2=d)).card ≤ 2^d.primeFactors.card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun z : ℕ × ℕ => z.1.primeFactors)
    · intro z h
      obtain ⟨hz,hd⟩ := mem_filter.mp h
      obtain ⟨ha,hb,_⟩ := valid z hz
      rw [← hd, Nat.primeFactors_mul ha.ne' hb.ne']
      exact mem_powerset.mpr subset_union_left
    · intro z hz w hw eq
      obtain ⟨az,dz⟩ := mem_filter.mp hz
      obtain ⟨aw,dw⟩ := mem_filter.mp hw
      obtain ⟨zx,zy,zc⟩ := valid z az
      obtain ⟨wx,wy,wc⟩ := valid w aw
      change z.1.primeFactors=w.1.primeFactors at eq
      have ex : z.1=w.1 := by
        apply Nat.eq_of_factorization_eq zx.ne' wx.ne'
        intro p
        by_cases hp : p ∈ z.1.primeFactors
        · have wp : p ∈ w.1.primeFactors := eq ▸ hp
          obtain ⟨pr,pz,_⟩ := Nat.mem_primeFactors.mp hp
          have pw := (Nat.mem_primeFactors.mp wp).2.1
          have h := congrArg (fun v : ℕ => v.factorization p) (dz.trans dw.symm)
          simpa [Nat.factorization_mul zx.ne' zy.ne',Nat.factorization_mul wx.ne' wy.ne',
            Nat.factorization_eq_zero_of_not_dvd (no_second zc pr pz),
            Nat.factorization_eq_zero_of_not_dvd (no_second wc pr pw)] using h
        · have wp : p ∉ w.1.primeFactors := eq ▸ hp
          rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp wp
          rw [hp,wp]
      exact Prod.ext ex (Nat.eq_of_mul_eq_mul_left wx (by simpa [ex] using dz.trans dw.symm))
  let extensions (n d : ℕ) : ℤ := if d ∣ n then (n/d).divisors.card else 0
  let cost (m n p : ℕ) : ℤ := ∑ d ∈ m.divisors ∪ n.divisors,
    (2:ℤ)^d.primeFactors.card * d.factorization p * |extensions n d - extensions m d|
  have cost_bound {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime) :
      distance m n p ≤ cost m n p := by
    let s := keys m n
    let F (d : ℕ) : ℤ := (d.factorization p : ℤ) * |extensions n d - extensions m d|
    have keyData (z) (hz : z ∈ s) : 0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧
        z.1*z.2 ∈ m.divisors ∪ n.divisors := by
      rcases mem_union.mp hz with h|h
      · obtain ⟨hu,hv,co,d⟩ := key_props h
        exact ⟨hu,hv,co,mem_union_left _ (Nat.mem_divisors.mpr ⟨d,hm⟩)⟩
      · obtain ⟨hu,hv,co,d⟩ := key_props h
        exact ⟨hu,hv,co,mem_union_right _ (Nat.mem_divisors.mpr ⟨d,hn⟩)⟩
    have reindex := sum_fiberwise_of_maps_to' (fun z (hz : z ∈ s) => (keyData z hz).2.2.2) F
    have rewriteCost : distance m n p = ∑ z ∈ s, F (z.1*z.2) := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨u,v,co,_⟩ := keyData z hz
      have coeff : |(z.1.factorization p : ℤ) - z.2.factorization p| =
          ((z.1*z.2).factorization p : ℤ) := by
        rw [Nat.factorization_mul u.ne' v.ne',Finsupp.add_apply,Nat.cast_add]
        by_cases pp : p ∣ z.1
        · simp [Nat.factorization_eq_zero_of_not_dvd (no_second co hp pp)]
        · simp [Nat.factorization_eq_zero_of_not_dvd pp]
      rw [coeff, count hn u.ne' v.ne' co, count hm u.ne' v.ne' co, mul_comm]
    rw [rewriteCost, ← reindex]
    apply sum_le_sum
    intro d hd
    simp only [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (2:ℤ)^d.primeFactors.card * F d := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast splits_bound s (d:=d) (fun z hz => ⟨(keyData z hz).1,
            (keyData z hz).2.1,(keyData z hz).2.2.1⟩)
        · dsimp [F]; positivity
      _ = _ := by dsimp [F]; ring
  let ext (n d : ℕ) : ℕ := if d ∣ n then (n/d).divisors.card else 0
  have row_ext {q n d : ℕ} (hq : q.Prime) (nn : n ≠ 0) (dn : d ≠ 0)
      (qn : ¬q ∣ n) (qd : ¬q ∣ d) (a j : ℕ) :
      ext (q^a*n) (q^j*d) = (a+1-j)*ext n d := by
    have co := (hq.coprime_iff_not_dvd.mpr qd).pow_left a
    have criterion : q^j*d ∣ q^a*n ↔ j ≤ a ∧ d ∣ n := by
      constructor
      · intro h
        have hval := (Nat.factorization_le_iff_dvd (mul_ne_zero (pow_ne_zero _ hq.ne_zero) dn)
          (mul_ne_zero (pow_ne_zero _ hq.ne_zero) nn)).mpr h q
        rw [row_exp hq dn qd, row_exp hq nn qn] at hval
        exact ⟨hval,co.symm.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans h)⟩
      · rintro ⟨h,k⟩
        exact Nat.mul_dvd_mul (pow_dvd_pow q h) k
    by_cases jd : j ≤ a
    · by_cases h : d ∣ n
      · dsimp only [ext]; rw [if_pos (criterion.mpr ⟨jd,h⟩), if_pos h]
        have hj : q^a*n = (q^(a-j)*(n/d)) * (q^j*d) := by
          rw [show q^(a-j)*(n/d)*(q^j*d) = (q^(a-j)*q^j)*((n/d)*d) by ring,
            ← pow_add,Nat.sub_add_cancel jd,Nat.div_mul_cancel h]
        rw [hj, Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hq.pos _) (Nat.pos_of_ne_zero dn))]
        have notD : ¬q ∣ n/d := fun hq' => qn (hq'.trans (Nat.div_dvd_of_dvd h))
        rw [((hq.coprime_iff_not_dvd.mpr notD).pow_left _).card_divisors_mul,
          Nat.divisors_prime_pow hq, card_map, card_range, show a+1-j=a-j+1 by omega]
      · simp [ext,criterion,h]
    · simp [ext,criterion,jd,show a+1-j=0 by omega]
  have row_width {q d : ℕ} (hq : q.Prime) (dn : d ≠ 0) (qd : ¬q ∣ d) (j : ℕ) :
      2^(q^j*d).primeFactors.card = (if j=0 then 1 else 2) * 2^d.primeFactors.card := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) dn,
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hq]
      simp [Finset.card_insert_of_notMem, Nat.mem_primeFactors,qd,pow_succ, mul_comm]
  let cap (t : ℕ × ℕ × ℕ) := max t.2.1 t.2.2
  have nonzero {l : List (ℕ × ℕ × ℕ)} (h : ∀ t ∈ l, t.1.Prime) (e) : number l e ≠ 0 := by
    induction l with
    | nil => simp [number]
    | cons t l ih =>
      change t.1^e t * number l e ≠ 0
      exact mul_ne_zero (pow_ne_zero _ (h t (by simp)).ne_zero) (ih (fun x hx => h x (by simp [hx])))
  have missing {q : ℕ} (hq : q.Prime) {l : List (ℕ × ℕ × ℕ)}
      (h : ∀ t ∈ l, t.1.Prime) (absent : q ∉ l.map Prod.fst) (e) : ¬q ∣ number l e := by
    induction l with
    | nil => simp [number,hq.not_dvd_one]
    | cons t l ih =>
      have neq : q ≠ t.1 := fun e => absent (by simp [e])
      change ¬q ∣ t.1^e t * number l e
      exact fun d => (hq.dvd_mul.mp d).elim
        (fun v => neq ((Nat.prime_dvd_prime_iff_eq hq (h t (by simp))).mp (hq.dvd_of_dvd_pow v)))
        (ih (fun x hx => h x (by simp [hx])) (fun v => absent (by simp [v])))
  let table (ls : List (ℕ × ℕ × Bool)) (f : ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ :=
    ls.foldr (fun (t : ℕ × ℕ × Bool) (next : (ℕ → ℕ → ℕ → ℕ → ℤ) → ℤ) g =>
      ∑ j ∈ range (max t.1 t.2.1 + 1),
        next (fun u v w k => g ((t.1+1-j)*u) ((t.2.1+1-j)*v) ((if j=0 then 1 else 2)*w)
            ((if t.2.2 then j else 0)+k))) (fun g => g 1 1 1 0) f
  have histogram (l : List (ℕ × ℕ × ℕ)) (pr : ∀ t ∈ l, t.1.Prime)
      (nd : (l.map Prod.fst).Nodup) (p : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℤ) :
      (∑ d ∈ (number l cap).divisors,
        f (ext (number l (fun t => t.2.1)) d) (ext (number l (fun t => t.2.2)) d)
          (2^d.primeFactors.card) (d.factorization p)) = table (l.map (shape p)) f := by
    induction l generalizing f with
    | nil => simp [number,ext,table]
    | cons t l ih =>
      let q := t.1
      let A := number l (fun z => z.2.1)
      let B := number l (fun z => z.2.2)
      let L := number l cap
      have qt : q.Prime := pr t (by simp)
      have tail (x) (h : x ∈ l) := pr x (by simp [h])
      have qL : ¬q ∣ L := missing qt tail nd.notMem cap
      have qA : ¬q ∣ A := missing qt tail nd.notMem _
      have qB : ¬q ∣ B := missing qt tail nd.notMem _
      change (∑ d ∈ (q^(cap t)*L).divisors,
        f (ext (q^t.2.1*A) d) (ext (q^t.2.2*B) d) (2^d.primeFactors.card) (d.factorization p)) = _
      rw [product_sum ((qt.coprime_iff_not_dvd.mpr qL).pow_left _),Nat.sum_divisors_prime_pow qt]
      change (∑ j ∈ range (cap t+1), _) = ∑ j ∈ range (cap t+1), _
      refine sum_congr rfl fun j hj => ?_
      change _ = table (l.map (shape p)) (fun u v w k =>
        f ((t.2.1+1-j)*u) ((t.2.2+1-j)*v) ((if j=0 then 1 else 2)*w)
          ((if decide (q=p) then j else 0)+k))
      rw [← ih tail nd.of_cons]
      apply sum_congr rfl
      intro d hd
      have dn := (Nat.pos_of_mem_divisors hd).ne'
      have qd : ¬q ∣ d := fun h => qL (h.trans (Nat.dvd_of_mem_divisors hd))
      have vp : (q^j*d).factorization p = (if decide (q=p) then j else 0)+d.factorization p := by
        rw [Nat.factorization_mul (pow_ne_zero _ qt.ne_zero) dn, qt.factorization_pow]
        simp [Finsupp.single_apply]
      rw [row_ext qt (nonzero tail _) dn qA qd, row_ext qt (nonzero tail _) dn qB qd,
        row_width qt dn qd,vp]
  let weight (u v w k : ℕ) : ℤ := (w : ℤ)*k*|(v : ℤ)-u|
  have divides {l : List (ℕ × ℕ × ℕ)} (e f : ℕ × ℕ × ℕ → ℕ)
      (le : ∀ x ∈ l, e x ≤ f x) : number l e ∣ number l f := by
    induction l with
    | nil => simp [number]
    | cons t l ih =>
      exact Nat.mul_dvd_mul (pow_dvd_pow _ (le t (by simp))) (ih (fun x hx => le x (by simp [hx])))
  have total_bound (l : List (ℕ × ℕ × ℕ)) (pr : ∀ t ∈ l, t.1.Prime)
      (nd : (l.map Prod.fst).Nodup) {p : ℕ} (hp : p.Prime) :
      distance (number l (fun t => t.2.1)) (number l (fun t => t.2.2)) p ≤
        table (l.map (shape p)) weight := by
    let A := number l (fun t => t.2.1)
    let B := number l (fun t => t.2.2)
    let L := number l cap
    have la : A ∣ L := divides _ _ (fun t _ => le_max_left _ _)
    have lb : B ∣ L := divides _ _ (fun t _ => le_max_right _ _)
    have sup : A.divisors ∪ B.divisors ⊆ L.divisors :=
      union_subset (Nat.divisors_subset_of_dvd (nonzero pr _) la)
        (Nat.divisors_subset_of_dvd (nonzero pr _) lb)
    apply (cost_bound (nonzero pr _) (nonzero pr _) hp).trans
    rw [← histogram l pr nd p weight]
    unfold cost
    have castExt (n d : ℕ) : ((ext n d : ℕ) : ℤ) = extensions n d := by
      unfold ext extensions
      split <;> rfl
    simp only [weight,Nat.cast_pow,Nat.cast_ofNat,castExt]
    exact sum_le_sum_of_subset_of_nonneg sup (fun i hi ho => by positivity)
  have cardNumber (l : List (ℕ × ℕ × ℕ)) (pr : ∀ t ∈ l, t.1.Prime)
      (nd : (l.map Prod.fst).Nodup) (e) :
      (number l e).divisors.card = (l.map (fun t => e t+1)).prod := by
    induction l with
    | nil => simp [number]
    | cons t l ih =>
      have hp := pr t (by simp)
      have tail (x) (hx : x ∈ l) := pr x (by simp [hx])
      change (t.1^e t*number l e).divisors.card = (e t+1)*(l.map (fun t => e t+1)).prod
      rw [row_card hp (missing hp tail nd.notMem e), ih tail nd.of_cons, mul_comm]
  have valNumber (l : List (ℕ × ℕ × ℕ)) (pr : ∀ t ∈ l, t.1.Prime) (e) (p : ℕ) :
      (number l e).factorization p = (l.map (fun t => if t.1=p then e t else 0)).sum := by
    induction l with
    | nil => simp [number]
    | cons t l ih =>
      have hp := pr t (by simp)
      have tail (x) (hx : x ∈ l) := pr x (by simp [hx])
      change (t.1^e t*number l e).factorization p =
        (if t.1=p then e t else 0) + (l.map (fun t => if t.1=p then e t else 0)).sum
      simp only [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (nonzero tail _),
        Finsupp.add_apply,hp.factorization_pow,Finsupp.single_apply,ih tail]
  let passes (l : List (ℕ × ℕ × Bool)) : Prop :=
    let A : ℤ := ((l.map (fun t => t.1+1)).prod : ℕ)
    let B : ℤ := ((l.map (fun t => t.2.1+1)).prod : ℕ)
    let a : ℤ := ((l.map (fun t => if t.2.2 then t.1 else 0)).sum : ℕ)
    let b : ℤ := ((l.map (fun t => if t.2.2 then t.2.1 else 0)).sum : ℕ)
    table l weight < B^2*b-A^2*a ∧ A*a ≤ B*b
  have certificate (l : List (ℕ × ℕ × ℕ)) (pr : ∀ t ∈ l, t.1.Prime)
      (nd : (l.map Prod.fst).Nodup) {p c : ℕ} (hp : p.Prime) (hc : c ≠ 0) (pc : ¬p ∣ c)
      (cm : c.Coprime (number l (fun t => t.2.1))) (cn : c.Coprime (number l (fun t => t.2.2)))
      (pass : passes (l.map (shape p))) :
      a (c * number l (fun t => t.2.1)) ≠ a (c * number l (fun t => t.2.2)) := by
    unfold passes at pass
    simp only [List.map_map,Function.comp_def,shape, decide_eq_true_eq] at pass
    apply separates (nonzero pr _) (nonzero pr _) hc cm cn hp pc
    · apply (total_bound l pr nd hp).trans_lt
      simp only [cardNumber l pr nd, valNumber l pr]
      exact pass.1
    · simp only [cardNumber l pr nd, valNumber l pr]
      exact pass.2
  subst m
  subst n
  apply certificate l pr nd hp hc pc cm cn _ eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at profile
  rcases profile with h|h|h|h|h <;> rw [h] <;> dsimp only [passes, table, weight] <;> decide +kernel

/- A fifth-power-free positive input is uniquely determined by its output.
Sort the growing and shrinking prime exponents separately. Joint valuation
bounds reduce the exponent lists to three finite cases, which the common-
cofactor ratio theorem separates for every choice of distinct primes. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
theorem fifth_power_free_input {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cap : ∀ p, p.Prime → m.factorization p ≤ 4) (eq : a m=a n) : m=n := by
  let weight (ps : List ℕ) (x : ℕ) := (ps.map (fun p => x.factorization p)).sum

  let box (as : List ℕ) (f : ℕ → ℕ) : ℕ :=
    as.foldr (fun (a : ℕ) (next : (ℕ → ℕ) → ℕ) g =>
      ∑ i ∈ range (a+1), next (fun j => g (i+j))) (fun g => g 0) f

  have weight_mul {p c : ℕ} (hp : p.Prime) (hc : c ≠ 0) (ps : List ℕ) (out : p ∉ ps) (i : ℕ) :
      weight ps (p^i*c) = weight ps c := by
    unfold weight
    congr 1
    apply List.map_congr_left
    intro q hq
    have ne : q ≠ p := fun he => out (he ▸ hq)
    simp [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) hc, hp.factorization_pow, ne]

  have profile {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) :
      ∃ r : ℕ, 0 < r ∧ ∀ f : ℕ → ℕ, (∑ d ∈ n.divisors, f (weight ps d)) =
        r * box (ps.map (fun p => n.factorization p)) f := by
    induction ps generalizing n with
    | nil =>
      refine ⟨n.divisors.card,divisor_count_pos hn,?_⟩
      simp [weight,box]
    | cons p ps ih =>
      have hp := pr p (by simp)
      let c := ordCompl[p] n
      let A := n.factorization p
      have eq : p^A*c=n := Nat.ordProj_mul_ordCompl_eq_self n p
      have pc := Nat.not_dvd_ordCompl hp hn
      have nc := (Nat.ordCompl_pos p hn).ne'
      obtain ⟨r,hr,he⟩ := ih nc nd.of_cons (fun q hq => pr q (by simp [hq]))
      have coeff : ps.map (fun q => c.factorization q) = ps.map (fun q => n.factorization q) := by
        apply List.map_congr_left
        intro q hq
        have ne : q ≠ p := fun h => nd.notMem (h ▸ hq)
        simp [c,Nat.factorization_ordCompl,ne]
      refine ⟨r,hr,fun f => ?_⟩
      conv_lhs => rw [←eq]
      rw [grid_sum hp pc]
      rw [sum_comm]
      simp only [List.map_cons,box,List.foldr_cons,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ d ∈ c.divisors, f (i + weight ps d) := by
          refine sum_congr rfl fun d hd => ?_
          change f ((p^i*d).factorization p + weight ps (p^i*d)) = _
          rw [row_exp hp (Nat.pos_of_mem_divisors hd).ne' (row_not_dvd pc hd),
            weight_mul hp (Nat.pos_of_mem_divisors hd).ne' ps nd.notMem]
        _ = _ := by rw [←coeff]; exact he (fun j => f (i+j))

  have prefix_formula (ps : List ℕ) (n : ℕ) :
      weight ps (a n) =
        ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, if d ≤ e then weight ps d else 0 := by
    induction ps with
    | nil => simp [weight]
    | cons p ps ih =>
      change (a n).factorization p + weight ps (a n) = _
      rw [prefix_weight, ih, ←sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [←sum_add_distrib]
      refine sum_congr rfl fun e _ => ?_
      split <;> simp [*,weight]

  have upper_list {n : ℕ} (hn : n ≠ 0) (ps : List ℕ) (pr : ∀ p ∈ ps, p.Prime) :
      4*weight ps (a n) ≤ weight ps n*(n.divisors.card*(n.divisors.card+1)) := by
    induction ps with
    | nil => simp [weight]
    | cons p ps ih =>
      have h := ih (fun q hq => pr q (by simp [hq]))
      have b := (bands hn (pr p (by simp))).1
      change 4*((a n).factorization p+weight ps (a n)) ≤ (n.factorization p+weight ps n)*_
      nlinarith only [b,h]

  have collision_bound {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) :
      let as := ps.map (fun p => n.factorization p)
      ∃ R : ℕ, 0<R ∧ n.divisors.card = R * box as (fun _ => 1) ∧
        2*(R^2*box as (fun i => box as (min i)) + R*box as id) ≤
          weight ps m*(m.divisors.card*(m.divisors.card+1)) := by
    dsimp only
    obtain ⟨R,hR,h⟩ := profile hn ps nd pr
    refine ⟨R,hR,by simpa using h (fun _ => 1),?_⟩
    have h1 := pair_identity n.divisors (weight ps)
    rw [←prefix_formula] at h1
    have v (d e : ℕ) : min (weight ps d) (weight ps e) ≤ weight ps (min d e) := by
      rcases le_total d e with hh|hh
      · rw [min_eq_left hh]; exact min_le_left _ _
      · rw [min_eq_right hh]; exact min_le_right _ _
    have h2 := sum_le_sum (s:=n.divisors) fun d _ => sum_le_sum (s:=n.divisors) fun e _ => v d e
    have inner (d : ℕ) := h (min (weight ps d))
    simp_rw [inner,←mul_sum] at h2
    have outer := h (fun i => box (ps.map fun p => n.factorization p) (min i))
    rw [outer] at h2
    have diag := h id
    change (∑ d ∈ n.divisors, weight ps d) = _ at diag
    rw [diag] at h1
    have u := upper_list hm ps pr
    rw [eq] at u
    nlinarith only [u,h1,h2]

  let volume (ps : List ℕ) (x : ℕ) := (ps.map (fun p => x.factorization p + 1)).prod

  have project_count {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (ps : List ℕ)
      (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime)
      (rest : ∀ k, k ∉ ps → n.factorization k ≤ m.factorization k) :
      n.divisors.card * volume ps m ≤ m.divisors.card * volume ps n := by
    induction ps generalizing m n with
    | nil =>
      have hd : n ∣ m := (Nat.factorization_le_iff_dvd hn hm).mp fun k => rest k (by simp)
      simpa [volume] using card_le_card (Nat.divisors_subset_of_dvd hm hd)
    | cons p ps ih =>
      have hp := pr p (by simp)
      have aux (x : ℕ) (hx : x ≠ 0) : x.divisors.card =
          (ordCompl[p] x).divisors.card*(x.factorization p+1) := by
        have h := row_card hp (Nat.not_dvd_ordCompl hp hx) (x.factorization p)
        rwa [Nat.ordProj_mul_ordCompl_eq_self] at h
      have as (x : ℕ) : volume ps (ordCompl[p] x) = volume ps x := by
        unfold volume
        congr 1
        apply List.map_congr_left
        intro k hk
        have ne : k ≠ p := fun h => nd.notMem (h ▸ hk)
        simp [Nat.factorization_ordCompl,ne]
      have inc (k : ℕ) (hk : k ∉ ps) :
          (ordCompl[p] n).factorization k ≤ (ordCompl[p] m).factorization k := by
        by_cases e : k=p
        · simp [Nat.factorization_ordCompl,e]
        · simpa [Nat.factorization_ordCompl,e] using rest k (by simp [e,hk])
      have h := ih (Nat.ordCompl_pos p hm).ne' (Nat.ordCompl_pos p hn).ne' nd.of_cons
        (fun q hq => pr q (by simp [hq])) inc
      rw [as,as] at h
      rw [aux n hn,aux m hm]
      change _ * ((m.factorization p+1)*volume ps m) ≤ _ * ((n.factorization p+1)*volume ps n)
      nlinarith only [Nat.mul_le_mul_right ((n.factorization p+1)*(m.factorization p+1)) h]

  have box_nil (f : ℕ → ℕ) : box [] f = f 0 := rfl
  have box_cons (a : ℕ) (l : List ℕ) (f : ℕ → ℕ) :
      box (a::l) f = ∑ i ∈ range (a+1), box l (fun j => f (i+j)) := rfl
  let number (xs : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ → ℕ) := (xs.map (fun t => t.1 ^ e t)).prod
  let shape (q : ℕ) (t : ℕ × ℕ × ℕ) := (t.2.1,t.2.2,decide (t.1=q))
  let size (l : List ℕ) := (l.map (·+1)).prod

  let tick (t x : ℕ) := if t<x then 1 else 0

  let tailCount (l : List ℕ) (t : ℕ) := box l (tick t)

  let moment (l : List ℕ) := ∑ t ∈ range l.sum, (tailCount l t)^2

  have box_add (l : List ℕ) (f g : ℕ → ℕ) :
      box l (fun i => f i + g i) = box l f + box l g := by
    induction l generalizing f g with
    | nil => rfl
    | cons a l ih => simp only [box_nil,box_cons,ih,sum_add_distrib]

  have box_mul (l : List ℕ) (k : ℕ) (f : ℕ → ℕ) :
      box l (fun i => k*f i) = k*box l f := by
    induction l generalizing f with
    | nil => rfl
    | cons a l ih => simp only [box_nil,box_cons,ih,mul_sum]

  have box_const (l : List ℕ) (k : ℕ) : box l (fun _ => k) = k*size l := by
    induction l with
    | nil => simp [box_nil,size]
    | cons a l ih => simp [box_nil,box_cons,ih,size,mul_left_comm]

  have box_ext (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ x, x ≤ l.sum → f x = g x) :
      box l f = box l g := by
    induction l generalizing f g with
    | nil => exact h 0 (by simp)
    | cons a l ih =>
      refine sum_congr rfl fun i hi => ih _ _ (fun x hx => h _ ?_)
      simp only [List.sum_cons]
      exact Nat.add_le_add (by simpa using hi) hx

  have box_sum (l : List ℕ) (k : ℕ) (f : ℕ → ℕ → ℕ) :
      box l (fun x => ∑ j ∈ range k, f j x) = ∑ j ∈ range k, box l (f j) := by
    induction k with
    | zero => simp [box_const]
    | succ k ih => simp only [sum_range_succ,box_add,ih]

  have ticks (s x y : ℕ) (hx : x ≤ s) (hy : y ≤ s) :
      min x y = ∑ j ∈ range s, tick j x * tick j y := by
    have h (j : ℕ) : tick j x * tick j y = if j < min x y then 1 else 0 := by
      simp only [tick,lt_min_iff]
      split_ifs <;> omega
    simp only [h,← sum_filter]
    have e : (range s).filter (fun j => j < min x y) = range (min x y) := by
      ext j; simp only [mem_filter,mem_range]; omega
    rw [e]
    simp

  have moment_eq (l : List ℕ) : box l (fun x => box l (min x)) = moment l := by
    calc
      _ = box l (fun x => ∑ t ∈ range l.sum, tick t x * tailCount l t) := by
        apply box_ext
        intro x hx
        calc
          _ = box l (fun y => ∑ t ∈ range l.sum, tick t x * tick t y) :=
            box_ext _ _ _ (fun y hy => ticks _ _ _ hx hy)
          _ = _ := by rw [box_sum]; simp only [box_mul,tailCount]
      _ = _ := by
        rw [box_sum]
        refine sum_congr rfl fun t ht => ?_
        simp_rw [mul_comm (tick t _),box_mul]
        simp [pow_two,tailCount]

  have twice_diag (l : List ℕ) : 2*box l id = l.sum*size l := by
    induction l with
    | nil => simp [box_nil,size]
    | cons a l ih =>
      change 2*(∑ i ∈ range (a+1), box l (fun j => i+j)) = _
      have step (i : ℕ) : box l (fun j => i+j) = i*size l + box l id := by
        exact (box_add l (fun _ => i) id).trans (by rw [box_const])
      simp only [step,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,List.sum_cons,
        size,List.map_cons,List.prod_cons,card_range]
      have h := row_triangle a
      change 2 * box l id = l.sum * (l.map (·+1)).prod at ih
      nlinarith only [congrArg (fun t => t*(l.map (·+1)).prod) h,
        congrArg (fun t => (a+1)*t) ih]

  let excludes (l : List (ℕ × ℕ)) (A B : ℕ) : Bool :=
    let as := l.map Prod.fst
    let bs := l.map Prod.snd
    let k := size bs
    decide (as.sum * k^2 * A^2 ≤ 2 * moment bs * B^2 ∧ as.sum*A < bs.sum*B)

  have necessary {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m = a n)
      (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) {A B : ℕ}
      (hB : 0<B) (order : B*m.divisors.card ≤ A*n.divisors.card) :
      excludes (ps.map fun p => (m.factorization p,n.factorization p)) A B = false := by
    let as := ps.map (fun p => m.factorization p)
    let bs := ps.map (fun p => n.factorization p)
    obtain ⟨r,hr,card,ineq⟩ := collision_bound hm hn eq ps nd pr
    change n.divisors.card = r*box bs (fun _ => 1) at card
    rw [box_const,one_mul] at card
    change 2*(r^2*box bs (fun x => box bs (min x))+r*box bs id) ≤
      as.sum*(m.divisors.card*(m.divisors.card+1)) at ineq
    rw [moment_eq] at ineq
    have diag := twice_diag bs
    have positive := divisor_count_pos hm
    simp only [excludes,List.map_map,Function.comp_def,decide_eq_false_iff_not]
    have hb : (ps.map (fun p => (m.factorization p,n.factorization p))).map Prod.snd = bs := by
      simp [bs,List.map_map,Function.comp_def]
    rw [hb]
    change ¬(as.sum*(size bs)^2*A^2 ≤ 2*moment bs*B^2 ∧ as.sum*A < bs.sum*B)
    rintro ⟨quad,lin⟩
    have ord : B*m.divisors.card ≤ A*(r*size bs) := by rwa [←card]
    have big : as.sum*m.divisors.card^2 ≤ 2*r^2*moment bs := by
      apply Nat.le_of_mul_le_mul_right (c:=B^2)
      · calc
          _ ≤ as.sum*(size bs)^2*A^2*r^2 := by
            nlinarith only [Nat.mul_le_mul_left as.sum (Nat.pow_le_pow_left ord 2)]
          _ ≤ 2*moment bs*B^2*r^2 := Nat.mul_le_mul_right _ quad
          _ = _ := by ring
      · positivity
    have little : as.sum*m.divisors.card < bs.sum*(r*size bs) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=A)
      calc
        _ = (as.sum*A)*m.divisors.card := by ring
        _ < (bs.sum*B)*m.divisors.card := Nat.mul_lt_mul_of_pos_right lin positive
        _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left bs.sum ord]
    nlinarith only [ineq,big,little,congrArg (fun t => r*t) diag]

  have tail_zero (l : List ℕ) (t : ℕ) (ht : l.sum ≤ t) : tailCount l t = 0 := by
    calc
      _ = box l (fun _ => 0) := box_ext _ _ _ (fun x hx => if_neg (by omega))
      _ = 0 := by simp [box_const]

  let tails (xs : List ℕ) : List ℕ :=
    xs.rec [] (fun b l prior => (List.range (b+l.sum)).map (fun t =>
      ∑ j ∈ range (b+1), if t<j then size l else (prior : List ℕ)[t-j]?.getD 0))

  have tails_correct (l : List ℕ) (t : ℕ) : (tails l)[t]?.getD 0 = tailCount l t := by
    induction l generalizing t with
    | nil => simp [tails,tailCount,box_nil,tick]
    | cons b l ih =>
      by_cases inside : t < b+l.sum
      · have get : (List.range (b+l.sum))[t]? = some t := by
          rw [List.getElem?_eq_getElem (by simpa using inside),List.getElem_range]
        simp only [tails,List.getElem?_map,get,Option.map_some,Option.getD_some]
        change _ = ∑ j ∈ range (b+1), box l (fun x => tick t (j+x))
        apply sum_congr rfl
        intro j hj
        by_cases h : t<j
        · rw [if_pos h]
          have e := box_ext l (fun x => tick t (j+x)) (fun _ => 1)
            (fun x hx => if_pos (by omega))
          rw [e,box_const,one_mul]
        · rw [if_neg h, ih]
          apply box_ext
          intro x hx
          simp only [tick]
          split_ifs <;> omega
      · rw [tail_zero _ _ (by simpa using Nat.le_of_not_gt inside)]
        simp [tails,inside]

  let fastMoment (l : List ℕ) := let v := tails l
    ∑ t ∈ range l.sum, (v[t]?.getD 0)^2

  have fastMoment_eq (l : List ℕ) : fastMoment l = moment l := by
    simp [fastMoment,moment,tails_correct]

  let code (a : (ℕ × ℕ)) := 10*a.1 + a.2

  let sorted (l : List (ℕ × ℕ)) := l.Pairwise (fun a b => code a ≤ code b)

  let words (alphabet : List (ℕ × ℕ)) (n : ℕ) : List (List (ℕ × ℕ)) :=
    n.rec [[]] (fun _ prior => [] :: alphabet.flatMap (fun a =>
      ((prior : List (List (ℕ × ℕ))).filter (fun l =>
        l.all (fun b => decide (code a ≤ code b)))).map (a :: ·)))

  have words_cover {alphabet l : List (ℕ × ℕ)} (k : ℕ) (mem : ∀ t ∈ l, t ∈ alphabet)
      (ord : sorted l) (len : l.length ≤ k) : l ∈ words alphabet k := by
    induction k generalizing l with
    | zero => obtain rfl : l=[] := List.length_eq_zero_iff.mp (by omega); simp [words]
    | succ k ih =>
      cases l with
      | nil => simp [words]
      | cons a l =>
        have pair := List.pairwise_cons.mp ord
        apply List.mem_cons_of_mem
        apply List.mem_flatMap.mpr
        refine ⟨a,mem a (by simp),List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
        · exact ih (fun t h => mem t (by simp [h])) pair.2 (by simpa using len)
        · simpa using pair.1

  let gainSmall : List (ℕ × ℕ) := [(2,3),(3,4),(4,5),(4,6)]

  let gainBig : List (ℕ × ℕ) := [(2,3),(3,4)]

  let lossSmall : List (ℕ × ℕ) := [(2,1),(3,1),(3,2),(4,1),(4,2),(4,3)]

  let lossBig : List (ℕ × ℕ) := [(2,1),(3,2),(4,2),(4,3),(5,3),(6,3),(7,3),
    (5,4),(6,4),(7,4),(8,4),(9,4)]

  let check (l : List (ℕ × ℕ)) (A B : ℕ) : Bool :=
    let as := l.map Prod.fst
    let bs := l.map Prod.snd
    decide (as.sum * (size bs)^2 * A^2 ≤ 2 * fastMoment bs * B^2 ∧ as.sum*A < bs.sum*B)

  have check_eq (l : List (ℕ × ℕ)) (A B : ℕ) : check l A B = excludes l A B := by
    simp [check,excludes,fastMoment_eq]

  let volumeA (l : List (ℕ × ℕ)) := size (l.map Prod.fst)

  let volumeB (l : List (ℕ × ℕ)) := size (l.map Prod.snd)

  let residuals : List (List (ℕ × ℕ)) :=
    [[(2,3),(3,4),(3,2),(4,3)],[(2,3),(4,5),(4,3),(4,3)],[(3,4),(3,4),(4,3),(4,3)]]

  let test (g l : List (ℕ × ℕ)) : Bool :=
    let xs := g++l
    let A := volumeA xs
    let B := volumeB xs
    xs.length < 3 || B<A || 3*A^2 ≤ 2*B^2 || check g A B ||
      check (l.map Prod.swap) B A || residuals.contains xs

  have gains_small : ((words gainSmall 4).all fun g => g.length < 4 || check g 1 1) = true := by
    dsimp only [words,code,gainSmall,gainBig,lossSmall,lossBig,test,check,
      volumeA,volumeB,size,fastMoment,tails,residuals]; decide +kernel

  have gains_big : ((words gainBig 3).all fun g => g.length < 3 || check g 1 1) = true := by
    dsimp only [words,code,gainSmall,gainBig,lossSmall,lossBig,test,check,
      volumeA,volumeB,size,fastMoment,tails,residuals]; decide +kernel

  have small : ((words gainSmall 3).all fun g => (words lossSmall 4).all (test g)) = true := by
    dsimp only [words,code,gainSmall,gainBig,lossSmall,lossBig,test,check,
      volumeA,volumeB,size,fastMoment,tails,residuals]; decide +kernel

  have big : ((words gainBig 2).all fun g => (words lossBig 3).all (test g)) = true := by
    dsimp only [words,code,gainSmall,gainBig,lossSmall,lossBig,test,check,
      volumeA,volumeB,size,fastMoment,tails,residuals]; decide +kernel

  have losses_small : ((words gainSmall 3).all fun g => (words lossSmall 5).all fun l =>
      l.length < 5 || volumeB (g++l) < volumeA (g++l)) = true := by
    dsimp only [words,code,gainSmall,gainBig,lossSmall,lossBig,test,check,
      volumeA,volumeB,size,fastMoment,tails,residuals]; decide +kernel

  have losses_big : ((words gainBig 2).all fun g => (words lossBig 4).all fun l =>
      l.length < 4 || volumeB (g++l) < volumeA (g++l)) = true := by
    dsimp only [words,code,gainSmall,gainBig,lossSmall,lossBig,test,check,
      volumeA,volumeB,size,fastMoment,tails,residuals]; decide +kernel

  let sig (m n p : ℕ) : (ℕ × ℕ) := (m.factorization p,n.factorization p)

  have partitions (m n : ℕ) (supp : m.primeFactors=n.primeFactors) :
      ∃ g l : List ℕ, (g++l).Nodup ∧ sorted (g.map (sig m n)) ∧ sorted (l.map (sig m n)) ∧
        (∀ p, p ∈ g ↔ m.factorization p < n.factorization p) ∧
        (∀ p, p ∈ l ↔ n.factorization p < m.factorization p) := by
    classical
    let cmp := fun p q => decide (code (sig m n p) ≤ code (sig m n q))
    have ord (ps : List ℕ) : sorted ((ps.mergeSort cmp).map (sig m n)) := by
      apply List.pairwise_map.mpr
      have h := List.pairwise_mergeSort (le:=cmp) (fun a b c h₁ h₂ => by
        simpa [cmp] using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
        (fun a b => by simpa [cmp] using le_total (code (sig m n a)) (code (sig m n b))) ps
      exact h.imp fun hh => of_decide_eq_true hh
    let inc := m.primeFactors.toList.filter (fun p => decide (m.factorization p < n.factorization p))
    let dec := m.primeFactors.toList.filter (fun p => decide (n.factorization p < m.factorization p))
    have gi (p) : p ∈ inc.mergeSort cmp ↔ m.factorization p < n.factorization p := by
      rw [(List.mergeSort_perm inc cmp).mem_iff]
      simp only [inc,List.mem_filter,Finset.mem_toList,decide_eq_true_eq, and_iff_right_iff_imp]
      intro h
      rw [supp,← Nat.support_factorization,Finsupp.mem_support_iff]; omega
    have lo (p) : p ∈ dec.mergeSort cmp ↔ n.factorization p < m.factorization p := by
      rw [(List.mergeSort_perm dec cmp).mem_iff]
      simp only [dec,List.mem_filter,Finset.mem_toList,decide_eq_true_eq,and_iff_right_iff_imp]
      intro h
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
    refine ⟨_,_, List.nodup_append.mpr ⟨(List.mergeSort_perm inc cmp).nodup_iff.mpr
      (m.primeFactors.nodup_toList.filter _), (List.mergeSort_perm dec cmp).nodup_iff.mpr
        (m.primeFactors.nodup_toList.filter _), ?_⟩,ord inc,ord dec,gi,lo⟩
    intro a ha b hb e
    subst b
    exact (gi a |>.mp ha).asymm ((lo a).mp hb)

  have reverse_band {m n p : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hp : p.Prime)
      (band : 2*n.divisors.card^2 < 3*m.divisors.card^2) (eq : a m = a n) :
      4*m.factorization p < 9*n.factorization p+2 := by
    let x := m.factorization p
    let y := n.factorization p
    let A := m.divisors.card
    let B := n.divisors.card
    have M := (bands hm hp).2
    have N := (bands hn hp).1
    rw [←eq] at N
    have total : x*(2*x+1)*A^2+3*(x+1)*x*A ≤ 3*(x+1)*(y*(B*(B+1))) := by
      change x*(2*x+1)*A^2+3*(x+1)*x*A ≤ 12*(x+1)*(a m).factorization p at M
      change 4*(a m).factorization p ≤ y*(B*(B+1)) at N
      nlinarith only [M,Nat.mul_le_mul_left (3*(x+1)) N]
    change 2*B^2 < 3*A^2 at band
    change 4*x < 9*y+2
    by_contra! h
    have coeff : 9*(x+1)*y < 2*x*(2*x+1) := by
      nlinarith only [Nat.mul_le_mul_right (x+1) h]
    have ratio : 2*B ≤ 3*A := by
      by_contra! bigger
      nlinarith only [Nat.pow_lt_pow_left bigger (by decide : 2 ≠ 0),band]
    have lo : 3*y ≤ 2*x := by omega
    have Apos : 0 < A^2 := pow_pos (divisor_count_pos hm) _
    have q := Nat.mul_lt_mul_of_pos_right coeff Apos
    have trans := Nat.mul_le_mul_left (3*(x+1)*y) band.le
    have lin := Nat.mul_le_mul_left (3*(x+1)*y) ratio
    have aux := Nat.mul_le_mul_right (3*(x+1)*A) lo
    change x*(2*x+1)*A^2+3*(x+1)*x*A ≤ 3*(x+1)*(y*(B*(B+1))) at total
    nlinarith only [total,q,trans,lin,aux]

  have word_gains {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m=a n)
      (ht : m.divisors.card ≤ n.divisors.card) (g : List ℕ) (nd : g.Nodup)
      (pr : ∀ p ∈ g, p.Prime) (srt : sorted (g.map (sig m n))) (alphabet : List (ℕ × ℕ)) (k : ℕ)
      (allowed : ∀ p ∈ g, sig m n p ∈ alphabet)
      (checked : ((words alphabet (k+1)).all (fun z => z.length < k+1 || check z 1 1)) = true) :
      (g.map (sig m n)) ∈ words alphabet k := by
    apply words_cover _ (by simpa using allowed) srt
    simp only [List.length_map]
    by_contra! many
    let ps := g.take (k+1)
    have full : ps.length=k+1 := by simp [ps,List.length_take,Nat.min_eq_left many]
    have member : ps.map (sig m n) ∈ words alphabet (k+1) := by
      apply words_cover (alphabet:=alphabet) (l:=ps.map (sig m n)) (k+1) (by simpa using (fun p (h : p ∈ ps) => allowed p (List.mem_of_mem_take h)))
      · unfold sorted at srt ⊢
        simpa only [ps,List.map_take] using srt.take (i:=k+1)
      · simp [full]
    have test := List.all_eq_true.mp checked _ member
    have no := necessary hm hn eq ps (nd.take) (fun p hp => pr p (List.mem_of_mem_take hp))
      (by decide : 0 < 1) (by simpa using ht : 1*m.divisors.card ≤ 1*n.divisors.card)
    change excludes (ps.map (sig m n)) 1 1 = false at no
    simpa [full,check_eq,no] using test

  have word_losses {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (ht : m.divisors.card ≤ n.divisors.card)
      (g l : List ℕ) (nd : (g++l).Nodup) (pr : ∀ p ∈ g++l, p.Prime)
      (outside : ∀ p, p ∉ g → n.factorization p ≤ m.factorization p)
      (srt : sorted (l.map (sig m n))) (G L : List (ℕ × ℕ)) (k t : ℕ) (gw : g.map (sig m n) ∈ words G k)
      (allowed : ∀ p ∈ l, sig m n p ∈ L)
      (checked : ((words G k).all fun a => (words L (t+1)).all fun b =>
        b.length < t+1 || volumeB (a++b) < volumeA (a++b)) = true) :
      l.map (sig m n) ∈ words L t := by
    apply words_cover _ (by simpa using allowed) srt
    simp only [List.length_map]
    by_contra! many
    let ls := l.take (t+1)
    have full : ls.length=t+1 := by simp [ls,List.length_take,Nat.min_eq_left many]
    have member : ls.map (sig m n) ∈ words L (t+1) := by
      apply words_cover (alphabet:=L) (l:=ls.map (sig m n)) (t+1) (by simpa using (fun p (h : p ∈ ls) => allowed p (List.mem_of_mem_take h)))
      · unfold sorted at srt ⊢
        simpa only [ls,List.map_take] using srt.take (i:=t+1)
      · simp [full]
    have bad := List.all_eq_true.mp (List.all_eq_true.mp checked _ gw) _ member
    simp only [List.length_map,full,lt_self_iff_false,decide_false,Bool.false_or,decide_eq_true_eq] at bad
    have sub : (g++ls).Sublist (g++l) := (List.take_sublist _ _).append_left g
    have ratio := project_count hm hn (g++ls) (sub.nodup nd) (fun _ h => pr _ (sub.subset h))
      (fun p h => outside p (fun h' => h (List.mem_append_left _ h')))
    have base := Nat.mul_le_mul_right (volume (g++ls) m) ht
    have le := Nat.le_of_mul_le_mul_left (base.trans ratio) (divisor_count_pos hm)
    apply Nat.not_lt_of_ge le
    simpa only [volumeB,volumeA,size,volume,List.map_append,List.map_map,Function.comp_def,sig] using bad

  let base (ps : List ℕ) (x : ℕ) := (ps.map (fun p => p^x.factorization p)).prod

  have peel (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) {x : ℕ} (hx : x ≠ 0) :
      ∃ c, c ≠ 0 ∧ x=c*base ps x ∧
        ∀ k, c.factorization k = if k ∈ ps then 0 else x.factorization k := by
    clear * - ps nd pr x hx base
    induction ps generalizing x with
    | nil => exact ⟨x,hx,by simp [base],by simp⟩
    | cons p ps ih =>
      let y := ordCompl[p] x
      have hp := pr p (by simp)
      obtain ⟨c,hc,cy,val⟩ := ih nd.of_cons (fun q h => pr q (by simp [h])) (Nat.ordCompl_pos p hx).ne'
      change y = c * base ps y at cy
      have bases : base ps y = base ps x := by
        unfold base
        congr 1
        apply List.map_congr_left
        intro q h
        have ne : q ≠ p := fun e => nd.notMem (e ▸ h)
        simp [y,Nat.factorization_ordCompl,ne]
      refine ⟨c,hc,?_,?_⟩
      · have reconstruct : p^x.factorization p*y=x := Nat.ordProj_mul_ordCompl_eq_self x p
        rw [cy,bases] at reconstruct
        change x=c*(p^x.factorization p*base ps x)
        calc x = _ := reconstruct.symm
             _ = _ := by ring
      · intro k
        rw [val]
        by_cases h : k ∈ ps
        · simp [h]
        · by_cases e : k=p <;> simp [y,Nat.factorization_ordCompl,h,e]

  have base_coprime {c x : ℕ} (ps : List ℕ) (pr : ∀ p ∈ ps, p.Prime)
      (out : ∀ p ∈ ps, ¬p ∣ c) : c.Coprime (base ps x) := by
    induction ps with
    | nil => simp [base]
    | cons p ps ih =>
      apply Nat.Coprime.mul_right
      · exact ((pr p (by simp)).coprime_iff_not_dvd.mpr (out p (by simp))).symm.pow_right _
      · exact ih (fun q h => pr q (by simp [h])) (fun q h => out q (by simp [h]))

  let flagged (s : List (ℕ × ℕ)) : List (ℕ × ℕ × Bool) :=
    match s with
    | [] => []
    | a::l => (a.1,a.2,true)::l.map (fun b => (b.1,b.2,false))

  have dispatch {m n c : ℕ} (hc : c ≠ 0) (ps : List ℕ) (nd : ps.Nodup)
      (pr : ∀ p ∈ ps, p.Prime) (pc : ∀ p ∈ ps, ¬p ∣ c)
      (cm : c.Coprime (base ps m)) (cn : c.Coprime (base ps n))
      (em : m=c*base ps m) (en : n=c*base ps n) (eq : a m=a n)
      (res : ps.map (sig m n) ∈ residuals) : False := by
    clear * - hc ps nd pr pc cm cn em en eq res shape number sig residuals flagged base
    cases ps with
    | nil => simp [residuals] at res
    | cons p ps =>
      let axes := (p::ps).map (fun q => (q,sig m n q))
      have labels : axes.map (shape p) = flagged ((p::ps).map (sig m n)) := by
        simp only [axes,List.map_cons,List.map_map,flagged,shape,decide_true]
        congr 1
        apply List.map_congr_left
        intro q hq
        have h : q ≠ p := fun e => nd.notMem (e ▸ hq)
        simp [shape,h]
      have A : number axes (fun t => t.2.1)=base (p::ps) m := by
        simp [number,axes,base,List.map_map,Function.comp_def,sig]
      have B : number axes (fun t => t.2.2)=base (p::ps) n := by
        simp [number,axes,base,List.map_map,Function.comp_def,sig]
      have copM : c.Coprime (number axes (fun t => t.2.1)) := by rwa [A]
      have copN : c.Coprime (number axes (fun t => t.2.2)) := by rwa [B]
      have mform := em.trans (congrArg (c * ·) A.symm)
      have nform := en.trans (congrArg (c * ·) B.symm)
      apply avoids_profiles eq c p axes (by simpa [axes] using pr)
        (by simpa [axes,List.map_map,Function.comp_def] using nd)
        (pr p (by simp)) hc (pc p (by simp)) copM copN _ mform nform
      change axes.map (shape p) ∈ _
      rw [labels]
      simp only [residuals,List.mem_cons,List.not_mem_nil,or_false] at res
      rcases res with h|h|h <;> rw [h] <;> dsimp only [flagged] <;> decide

  have base_count (ps : List ℕ) (nd : ps.Nodup) (pr : ∀ p ∈ ps, p.Prime) (x : ℕ) :
      (base ps x).divisors.card = volume ps x := by
    clear * - ps nd pr x base volume base_coprime
    induction ps with
    | nil => simp [base,volume]
    | cons p ps ih =>
      have hp := pr p (by simp)
      have tail (q) (h : q ∈ ps) := pr q (by simp [h])
      have co := base_coprime (x:=x) ps tail (c:=p) (fun q h d =>
        nd.notMem (((Nat.prime_dvd_prime_iff_eq (tail q h) hp).mp d) ▸ h))
      change (p^x.factorization p*base ps x).divisors.card =
        (x.factorization p+1)*volume ps x
      rw [row_card hp (hp.coprime_iff_not_dvd.mp co), ih nd.of_cons tail, mul_comm]

  have normalized {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (ps : List ℕ) (nd : ps.Nodup)
      (pr : ∀ p ∈ ps, p.Prime) (same : ∀ p, p ∉ ps → m.factorization p=n.factorization p) :
      ∃ c, c ≠ 0 ∧ (∀ p ∈ ps, ¬p ∣ c) ∧ c.Coprime (base ps m) ∧ c.Coprime (base ps n) ∧
        m=c*base ps m ∧ n=c*base ps n ∧ m.divisors.card=c.divisors.card*volume ps m ∧
        n.divisors.card=c.divisors.card*volume ps n := by
    clear * - hm hn ps nd pr same peel base_coprime base_count volume base
    obtain ⟨c,hc,em,v⟩ := peel ps nd pr hm
    obtain ⟨d,hd,en,w⟩ := peel ps nd pr hn
    have cd : c=d := Nat.eq_of_factorization_eq hc hd fun k => by
      rw [v,w]; split_ifs with h <;> first | rfl | exact same k h
    subst d
    have out (p) (h : p ∈ ps) : ¬p ∣ c := by
      intro d
      have mem := Nat.mem_primeFactors.mpr ⟨pr p h,d,hc⟩
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,v,if_pos h] at mem
      exact mem rfl
    have cm := base_coprime (x:=m) ps pr out
    have cn := base_coprime (x:=n) ps pr out
    refine ⟨c,hc,out,cm,cn,em,en,?_,?_⟩
    · calc m.divisors.card = (c*base ps m).divisors.card := congrArg (fun x : ℕ => x.divisors.card) em
           _ = _ := by rw [cm.card_divisors_mul,base_count ps nd pr]
    · calc n.divisors.card = (c*base ps n).divisors.card := congrArg (fun x : ℕ => x.divisors.card) en
           _ = _ := by rw [cn.card_divisors_mul,base_count ps nd pr]

  have long {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m=a n)
      (mn : ¬m ∣ n) (nm : ¬n ∣ m) (supp : m.primeFactors=n.primeFactors) (g l : List ℕ)
      (gi : ∀ p, p ∈ g ↔ m.factorization p < n.factorization p)
      (lo : ∀ p, p ∈ l ↔ n.factorization p < m.factorization p) : 3 ≤ (g++l).length := by
    clear * - hm hn eq mn nm supp g l gi lo
    obtain ⟨p,hp,up⟩ := increasing_prime hm hn nm
    obtain ⟨q,hq,dn⟩ := increasing_prime hn hm mn
    have pg := (gi p).mpr up
    have ql := (lo q).mpr dn
    by_contra! short
    have g1 : g=[p] := by
      cases g with
      | nil => simp at pg
      | cons x xs =>
        cases xs with
        | nil => simp at pg; simp [pg]
        | cons y ys => have := List.length_pos_of_mem ql; simp at short; omega
    have l1 : l=[q] := by
      cases l with
      | nil => simp at ql
      | cons x xs =>
        cases xs with
        | nil => simp at ql; simp [ql]
        | cons y ys => simp [g1] at short; omega
    exact single_pair hm hn hp hq up dn supp (fun k kp kq => by
      have h := gi k; have j := lo k
      simp [g1,kp] at h; simp [l1,kq] at j; omega) eq

  have finish {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m=a n)
      (ht : m.divisors.card ≤ n.divisors.card) (band : 2*n.divisors.card^2 < 3*m.divisors.card^2)
      (g l : List ℕ) (nd : (g++l).Nodup) (pr : ∀ p ∈ g++l, p.Prime)
      (same : ∀ p, p ∉ g++l → m.factorization p=n.factorization p) (three : 3 ≤ (g++l).length)
      (G L : List (ℕ × ℕ)) (k t : ℕ) (gw : g.map (sig m n) ∈ words G k)
      (lw : l.map (sig m n) ∈ words L t)
      (checked : ((words G k).all fun a => (words L t).all (test a)) = true) : False := by
    clear * - hm hn eq ht band g l nd pr same three G L k t gw lw checked normalized sig volumeA volumeB volume size necessary check_eq excludes dispatch residuals check test
    let ps := g++l
    obtain ⟨c,hc,pc,cm,cn,em,en,DM,DN⟩ := normalized hm hn ps nd pr same
    let gs := g.map (sig m n)
    let ls := l.map (sig m n)
    let A := volumeA (gs++ls)
    let B := volumeB (gs++ls)
    have eA : volume ps m = A := by simp [ps,A,gs,ls,volumeA,volume,size,List.map_map,Function.comp_def,sig]
    have eB : volume ps n = B := by simp [ps,B,gs,ls,volumeB,volume,size,List.map_map,Function.comp_def,sig]
    rw [eA] at DM; rw [eB] at DN
    have Cpos := divisor_count_pos hc
    have Apos : 0<A := by by_contra! h; have := divisor_count_pos hm; simp [Nat.eq_zero_of_le_zero h] at DM; omega
    have Bpos : 0<B := by by_contra! h; have := divisor_count_pos hn; simp [Nat.eq_zero_of_le_zero h] at DN; omega
    have le : A ≤ B := Nat.le_of_mul_le_mul_left (by rwa [←DM,←DN]) Cpos
    have gap : 2*B^2 < 3*A^2 := by
      rw [DM,DN,mul_pow,mul_pow] at band
      by_contra! h
      nlinarith only [band,Nat.mul_le_mul_left (c.divisors.card^2) h]
    obtain ⟨gn,ln,_⟩ := List.nodup_append.mp nd
    have clearG := necessary hm hn eq g gn (fun p h => pr p (List.mem_append_left _ h)) Bpos
      (A:=A) (by rw [DM,DN]; exact le_of_eq (by ring))
    have clearL := necessary hn hm eq.symm l ln (fun p h => pr p (List.mem_append_right _ h)) Apos
      (A:=B) (by rw [DM,DN]; exact le_of_eq (by ring))
    have cg : check gs A B=false := (check_eq ..).trans clearG
    have cl : check (ls.map Prod.swap) B A=false := by
      rw [check_eq]
      simpa only [ls,sig,List.map_map,Function.comp_def,Prod.swap] using clearL
    have cert := List.all_eq_true.mp (List.all_eq_true.mp checked _ gw) _ lw
    change ((gs++ls).length < 3 || B<A || 3*A^2 ≤ 2*B^2 || check gs A B ||
      check (ls.map Prod.swap) B A || residuals.contains (gs++ls)) = true at cert
    have len : ¬(gs++ls).length < 3 := by simpa [gs,ls] using Nat.not_lt.mpr three
    simp [le.not_gt,gap.not_ge,cg,cl] at cert
    apply dispatch hc ps nd pr pc cm cn em en eq
    simpa only [ps,List.map_append] using cert.resolve_left (by simpa only [List.length_append] using len)

  have ordered_fifth {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (eq : a m=a n)
      (ht : m.divisors.card ≤ n.divisors.card) (mn : ¬m ∣ n) (nm : ¬n ∣ m)
      (supp : m.primeFactors=n.primeFactors)
      (free : (∀ p, p.Prime → m.factorization p ≤ 4) ∨ (∀ p, p.Prime → n.factorization p ≤ 4)) : False := by
    clear * - hm hn eq ht mn nm supp free partitions sig long word_gains word_losses gains_small gains_big losses_small losses_big gainSmall gainBig lossSmall lossBig reverse_band finish small big
    obtain ⟨g,l,nd,gs,ls,gi,lo⟩ := partitions m n supp
    obtain ⟨p,hp,inc⟩ := increasing_prime hm hn nm
    have band := count_band hm hn hp ht inc eq
    have pr (q) (h : q ∈ g++l) : q.Prime := by
      rcases List.mem_append.mp h with h|h
      · exact gain_prime ((gi q).mp h)
      · exact gain_prime ((lo q).mp h)
    have gp (q) (h : q ∈ g) := pr q (List.mem_append_left _ h)
    have lp (q) (h : q ∈ l) := pr q (List.mem_append_right _ h)
    have outside (q) (h : q ∉ g) : n.factorization q ≤ m.factorization q := by
      exact le_of_not_gt (fun e => h ((gi q).mpr e))
    have same (q) (h : q ∉ g++l) : m.factorization q=n.factorization q := by
      simp only [List.mem_append,not_or] at h
      exact le_antisymm (le_of_not_gt (fun e => h.2 ((lo q).mpr e))) (outside q h.1)
    have pos (q) (h : q ∈ l) : 0<n.factorization q := by
      have dec := (lo q).mp h
      have a : q ∈ m.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
      rw [supp,← Nat.support_factorization,Finsupp.mem_support_iff] at a; omega
    have len := long hm hn eq mn nm supp g l gi lo
    rcases free with cap|cap
    · have wg := word_gains hm hn eq ht g (List.nodup_append.mp nd).1 gp gs gainSmall 3 (fun q h => by
        have := exponent_bound hm hn (gp q h) ht eq
        have := cap q (gp q h); have := (gi q).mp h
        simp [gainSmall,sig,Prod.mk.injEq]; omega) gains_small
      have wl := word_losses hm hn ht g l nd pr outside ls gainSmall lossSmall 3 4 wg (fun q h => by
        have := cap q (lp q h); have := pos q h; have := (lo q).mp h
        simp [lossSmall,sig,Prod.mk.injEq]; omega) losses_small
      exact finish hm hn eq ht band g l nd pr same len gainSmall lossSmall 3 4 wg wl small
    · have wg := word_gains hm hn eq ht g (List.nodup_append.mp nd).1 gp gs gainBig 2 (fun q h => by
        have := exponent_bound hm hn (gp q h) ht eq
        have := cap q (gp q h); have := (gi q).mp h
        simp [gainBig,sig,Prod.mk.injEq]; omega) gains_big
      have allowed (a b : ℕ) (rev : 4*a < 9*b+2) (lim : b ≤ 4) (pos : 0 < b) (lt : b < a) :
          (a,b) ∈ lossBig := by
        clear * - rev lim pos lt lossBig
        have bl : a ≤ 9 := by omega
        dsimp only [lossBig]
        interval_cases b <;> interval_cases a <;> first | decide | omega
      have wl := word_losses hm hn ht g l nd pr outside ls gainBig lossBig 2 3 wg (fun q h =>
        allowed _ _ (reverse_band hm hn (lp q h) band eq) (cap q (lp q h)) (pos q h) ((lo q).mp h)) losses_big
      exact finish hm hn eq ht band g l nd pr same len gainBig lossBig 2 3 wg wl big

  by_contra ne
  have not_dvd {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (ne : x≠y) (eq : a x = a y) : ¬x ∣ y := by
    intro h
    exact (OMA.R_oeis_a220849_R1.strict_of_dvd hx (lt_of_le_of_ne (Nat.le_of_dvd hy h) ne) h).ne eq
  have mn := not_dvd hm hn ne eq
  have nm := not_dvd hn hm (Ne.symm ne) eq.symm
  have supp : m.primeFactors=n.primeFactors := by
    rw [←OMA.R_oeis_a220849_R1.support hm,eq,OMA.R_oeis_a220849_R1.support hn]
  rcases le_total m.divisors.card n.divisors.card with le|le
  · exact ordered_fifth hm.ne' hn.ne' eq le mn nm supp (Or.inl cap)
  · exact ordered_fifth hn.ne' hm.ne' eq.symm le nm mn supp.symm (Or.inr cap)

theorem fourth_power_free_input {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (free : ∀ p, p.Prime → m.factorization p ≤ 3) (eq : a m = a n) : m=n :=
  fifth_power_free_input hm hn (fun p hp => (free p hp).trans (by decide)) eq

theorem ordered (h1 : H1) (h2 : H2) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (mn : ¬m ∣ n) (nm : ¬n ∣ m) (supp : m.primeFactors = n.primeFactors)
    (many : 3 ≤ m.primeFactors.card) (ht : m.divisors.card ≤ n.divisors.card)
    (eq : a m = a n) : False := by
  have changes : ∀ u v : ℕ, ∃ k, k ≠ u ∧ k ≠ v ∧ m.factorization k ≠ n.factorization k := by
    intro u v
    by_contra! same
    obtain ⟨p,hp,gp⟩ := increasing_prime hm.ne' hn.ne' nm
    obtain ⟨q,hq,lq⟩ := increasing_prime hn.ne' hm.ne' mn
    have pq : p ≠ q := by rintro rfl; omega
    have pmem : p=u ∨ p=v := by
      by_contra! h
      exact gp.ne (same p h.1 h.2)
    have qmem : q=u ∨ q=v := by
      by_contra! h
      exact lq.ne' (same q h.1 h.2)
    apply single_pair hm.ne' hn.ne' hp hq gp lq supp _ eq
    intro k kp kq
    rcases pmem with rfl|rfl <;> rcases qmem with h|h <;> subst_vars <;>
      first | contradiction | exact (same k kp kq).symm | exact (same k kq kp).symm
  have mc : ∃ p, p.Prime ∧ 5 ≤ m.factorization p := by
    by_contra! h
    exact mn ((fifth_power_free_input hm hn (fun p hp => by have := h p hp; omega) eq) ▸ dvd_rfl)
  have nc : ∃ p, p.Prime ∧ 5 ≤ n.factorization p := by
    by_contra! h
    exact nm ((fifth_power_free_input hn hm (fun p hp => by have := h p hp; omega) eq.symm) ▸ dvd_rfl)
  have eb := fun (p : ℕ) (hp : p.Prime) => exponent_bound hm.ne' hn.ne' hp ht eq
  rcases lt_or_eq_of_le ht with lt|same
  · obtain ⟨p,hp,inc⟩ := increasing_prime hm.ne' hn.ne' nm
    exact h2 m n hm hn mn nm supp many lt (count_band hm.ne' hn.ne' hp ht inc eq) mc nc eb changes (fun _ hp => collision_necessary hm.ne' hn.ne' hp eq) (avoids_profiles eq) eq
  · exact h1 m n hm hn mn nm supp many same mc nc
      (fun p hp => ⟨eb p hp, exponent_bound hn.ne' hm.ne' hp same.ge eq.symm⟩) changes (fun _ hp => collision_necessary hm.ne' hn.ne' hp eq) (avoids_profiles eq) eq

theorem main : H1 → H2 → OMA.R_oeis_a220849_R1.H2 := by
  intro h1 h2 m n hm lt mn supp many _ _ eq
  have hn := hm.trans lt
  have nm : ¬n ∣ m := fun hd => lt.not_ge (Nat.le_of_dvd hm hd)
  rcases le_total m.divisors.card n.divisors.card with ht|ht
  · exact ordered h1 h2 hm hn mn nm supp many ht eq
  · exact ordered h1 h2 hn hm nm mn supp.symm (supp ▸ many) ht eq.symm

end OMA.R_oeis_a220849_R1_H2_R1
