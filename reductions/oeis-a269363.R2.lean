import OMAStatements.S_oeis_a269363

/-!
# The greedy fibbinary chain via its odd parts

Values differing by a power of two have the same compatible neighbors. One
recurrent odd part propagates along every edge in the graph of odd parts.
The arithmetic of odd parts and binary shifts below uses desk note #512491,
also available in PR #121781. The recurrence and connectivity argument is independent.
-/

-- uses note #512491
namespace OMA.R_oeis_a269363_R2
open OMA.S_oeis_a269363

/-- The static graph of odd residues 3 modulo 4, with an edge for a fibbinary product, is connected. -/
def H1 : Prop :=
  ∀ u v : ℕ, u % 4 = 3 → v % 4 = 3 →
    Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p % 4 = 3 ∧ q % 4 = 3) u v

/-- At least one allowed odd part reappears arbitrarily far out in the greedy sequence. -/
def H2 : Prop :=
  ∃ u : ℕ, u % 4 = 3 ∧ ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = u

theorem oddPart_spec (m : ℕ) : 2 ^ (m.factorization 2) * oddPart m = m :=
  Nat.ordProj_mul_ordCompl_eq_self m 2

theorem oddPart_odd {m : ℕ} (hm : m ≠ 0) : ¬ 2 ∣ oddPart m :=
  Nat.not_dvd_ordCompl Nat.prime_two hm

theorem oddPart_mul (x y : ℕ) : oddPart (x * y) = oddPart x * oddPart y :=
  Nat.ordCompl_mul x y 2

theorem oddPart_of_odd {m : ℕ} (hm : ¬ 2 ∣ m) : oddPart m = m := by
  unfold oddPart
  rw [Nat.factorization_eq_zero_of_not_dvd hm, pow_zero, Nat.div_one]

/-- Doubling keeps a number fibbinary. -/
theorem fib_double {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (2 * x) := by
  intro i hi
  rcases i with _ | i
  · have h0 : (2 * x).testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp
    rw [h0] at hi
    exact Bool.false_ne_true hi.1
  · rw [Nat.testBit_succ, Nat.testBit_succ, show 2 * x / 2 = x by omega] at hi
    exact hx i hi

theorem fib_mul_pow {x : ℕ} (hx : IsFibbinary x) (v : ℕ) : IsFibbinary (2 ^ v * x) := by
  induction v with
  | zero => simpa using hx
  | succ v ih =>
    rw [pow_succ, mul_comm (2 ^ v) 2, mul_assoc]
    exact fib_double ih


/-- The odd part of a positive fibbinary number is `1 (mod 4)`. -/
theorem fib_oddPart {x : ℕ} (hx : IsFibbinary x) (h0 : x ≠ 0) : oddPart x % 4 = 1 := by
  set v := x.factorization 2
  set o := oddPart x with ho
  have hxo : x = 2 ^ v * o := (oddPart_spec x).symm
  have hodd : ¬ 2 ∣ o := oddPart_odd h0
  have shift : ∀ i, x.testBit (v + i) = o.testBit i := by
    intro i
    rw [hxo, mul_comm, Nat.testBit_mul_two_pow]
    simp
  have b0 : o.testBit 0 = true := by
    rw [Nat.testBit_zero]
    simp
    omega
  have hv0 : x.testBit v = o.testBit 0 := by simpa using shift 0
  have hv1 : x.testBit (v + 1) = o.testBit 1 := shift 1
  have b1 : o.testBit 1 = false := by
    have := hx v
    rw [hv0, hv1, b0] at this
    simpa using this
  rw [Nat.testBit_succ, Nat.testBit_zero] at b1
  simp at b1
  omega

theorem oddPart_step {h k : ℕ} (hh : h ≠ 0) (hk : k ≠ 0) (h3 : oddPart h % 4 = 3)
    (hf : IsFibbinary (h * k)) : oddPart k % 4 = 3 := by
  have h1 := fib_oddPart hf (Nat.mul_ne_zero hh hk)
  rw [oddPart_mul, Nat.mul_mod, h3] at h1
  have hodd := oddPart_odd hk
  have : oddPart k % 4 = 1 ∨ oddPart k % 4 = 3 := by omega
  rcases this with h | h
  · rw [h] at h1
    norm_num at h1
  · exact h

lemma first_compatible : IsFibbinary (3*3) := by
  intro i
  rcases i with _|i
  · decide
  rcases i with _|i
  · decide
  rcases i with _|i
  · decide
  rcases i with _|i
  · decide
  simp [Nat.testBit_succ]

/-- A known positive neighbor supplies a fresh neighbor beyond any given finite list. -/
lemma fresh_of_neighbor (l : List ℕ) {h b : ℕ} (hb : 0 < b) (hf : IsFibbinary (h*b)) :
    ∃ t, 0 < t ∧ t ∉ l ∧ IsFibbinary (h*t) := by
  let e := l.sum + 1
  have hlarge : l.sum < 2^e * b := by
    have hpow : e < 2^e := Nat.lt_two_pow_self
    have hmul := Nat.le_mul_of_pos_right (2^e) hb
    dsimp [e] at *
    omega
  refine ⟨2^e*b,by omega,fun ht => (Nat.not_lt_of_ge (List.le_sum_of_mem ht)) hlarge,?_⟩
  simpa only [mul_left_comm] using fib_mul_pow hf e

lemma head_invariant (n : ℕ) : 0 < a (n+1) ∧ oddPart (a (n+1)) % 4 = 3 ∧
    ∃ b, 0 < b ∧ IsFibbinary (a (n+1)*b) := by
  induction n with
  | zero =>
    change 0 < 3 ∧ oddPart 3 % 4 = 3 ∧ ∃ b, 0 < b ∧ IsFibbinary (3*b)
    rw [oddPart_of_odd (by decide : ¬ 2 ∣ 3)]
    exact ⟨by decide,by decide,3,by decide,first_compatible⟩
  | succ n ih =>
    obtain ⟨hh,h3,b,hb,hcomp⟩ := ih
    have hne := fresh_of_neighbor (terms n) hb hcomp
    have hn : next (terms n) ∈ {t : ℕ | 0 < t ∧ t ∉ terms n ∧ IsFibbinary (a (n+1)*t)} :=
      Nat.sInf_mem hne
    refine ⟨hn.1,oddPart_step hh.ne' hn.1.ne' h3 hn.2.2, a (n+1),hh,?_⟩
    change IsFibbinary (next (terms n) * a (n+1))
    rw [mul_comm]
    exact hn.2.2

lemma next_spec (n : ℕ) : 0 < a (n+2) ∧ a (n+2) ∉ terms n ∧
    IsFibbinary (a (n+1) * a (n+2)) := by
  obtain ⟨b,hb,h⟩ := (head_invariant n).2.2
  exact Nat.sInf_mem (fresh_of_neighbor (terms n) hb h)

lemma mem_prefix (m n : ℕ) : m ∈ terms n ↔ ∃ j ≤ n, a (j+1) = m := by
  induction n with
  | zero => simp [terms,a,eq_comm]
  | succ n ih =>
    change m ∈ a (n+2) :: terms n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,hj,e⟩)
      · exact ⟨n+1,le_rfl,h.symm⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,hj,e⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Or.inl e.symm
      · exact Or.inr ⟨j,by omega,e⟩

lemma sequence_injective : Function.Injective (fun n : ℕ => a (n+1)) := by
  have diff {i j : ℕ} (h : i < j) : a (i+1) ≠ a (j+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    intro e
    exact (next_spec j).2.1 ((mem_prefix _ _).mpr ⟨i,by omega,e⟩)
  intro i j h
  rcases lt_trichotomy i j with l|e|r
  · exact (diff l h).elim
  · exact e
  · exact (diff r h.symm).elim

/-- A value that is eligible infinitely far out must be visited. -/
lemma greedy_fair (m : ℕ) (hm : 0 < m)
    (often : ∀ N : ℕ, ∃ n ≥ N, IsFibbinary (a (n+1) * m)) : ∃ n : ℕ, a (n+1) = m := by
  by_contra! missing
  have hinj : Function.Injective (fun n : ℕ => a (n+2)) := by
    intro i j h
    have := sequence_injective (a₁ := i+1) (a₂ := j+1) h
    omega
  have fin := (Set.finite_Iic m).preimage hinj.injOn
  obtain ⟨B,hB⟩ := fin.bddAbove
  obtain ⟨n,hn,he⟩ := often (B+1)
  have hnew : m ∉ terms n := by
    rintro hm'
    obtain ⟨j,_,ej⟩ := (mem_prefix m n).mp hm'
    exact missing j ej
  have hle : a (n+2) ≤ m :=
    Nat.sInf_le (s := {t : ℕ | 0 < t ∧ t ∉ terms n ∧ IsFibbinary (a (n+1)*t)}) ⟨hm,hnew,he⟩
  have := hB (show n ∈ (fun j : ℕ => a (j+2)) ⁻¹' Set.Iic m from hle)
  omega

lemma oddPart_dyadic {q : ℕ} (hq : q % 4 = 3) (e : ℕ) : oddPart (2^e*q) = q := by
  have ho : oddPart q = q := oddPart_of_odd (by omega)
  have htwo : oddPart 2 = 1 := by decide +kernel
  induction e with
  | zero => simpa using ho
  | succ e ih =>
    rw [pow_succ,mul_comm (2^e) 2,mul_assoc,oddPart_mul,htwo,one_mul,ih]

lemma fib_odd_core {x : ℕ} (hf : IsFibbinary x) : IsFibbinary (oddPart x) := by
  have shift (i : ℕ) : x.testBit (x.factorization 2+i) = (oddPart x).testBit i := by
    calc x.testBit (x.factorization 2+i) =
        (oddPart x * 2^x.factorization 2).testBit (x.factorization 2+i) := by
          rw [mul_comm (oddPart x),oddPart_spec]
      _ = _ := by simp [Nat.testBit_mul_two_pow]
  intro i hi
  apply hf (x.factorization 2+i)
  exact ⟨(shift i).trans hi.1, by simpa only [Nat.add_assoc] using (shift (i+1)).trans hi.2⟩

lemma fib_product_of_cores {x y : ℕ} (h : IsFibbinary (oddPart x * oddPart y)) :
    IsFibbinary (x*y) := by
  have e : x*y = 2^(x.factorization 2+y.factorization 2) * (oddPart x*oddPart y) := by
    calc x*y = (2^x.factorization 2*oddPart x)*(2^y.factorization 2*oddPart y) := by
             rw [oddPart_spec,oddPart_spec]
      _ = _ := by rw [pow_add]; ring
  rw [e]
  exact fib_mul_pow h _

lemma occurs_next_to_recurrent {p q : ℕ}
    (often : ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = p) (edge : IsFibbinary (p*q))
    {m : ℕ} (hm : 0 < m) (hcore : oddPart m = q) : ∃ n : ℕ, a (n+1) = m := by
  apply greedy_fair m hm
  intro N
  obtain ⟨n,hn,hp⟩ := often N
  exact ⟨n,hn,fib_product_of_cores (by rwa [hp,hcore])⟩

lemma often_of_all_powers {q : ℕ} (hq : q % 4 = 3)
    (hit : ∀ e : ℕ, ∃ n : ℕ, a (n+1) = 2^e*q) :
    ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = q := by
  intro N
  let e := (terms N).sum + 1
  obtain ⟨n,hn⟩ := hit e
  refine ⟨n,?_,by rw [hn,oddPart_dyadic hq]⟩
  by_contra! lt
  have mem := (mem_prefix (2^e*q) N).mpr ⟨n,lt.le,hn⟩
  have hpow : e < 2^e := Nat.lt_two_pow_self
  have hmul := Nat.le_mul_of_pos_right (2^e) (show 0 < q by omega)
  have hs := List.le_sum_of_mem mem
  dsimp [e] at *
  omega

lemma recurrent_crosses_edge {p q : ℕ}
    (often : ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = p)
    (edge : IsFibbinary (p*q)) (hq : q % 4 = 3) :
    ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = q := by
  apply often_of_all_powers hq
  intro e
  have hqpos : 0 < q := by omega
  exact occurs_next_to_recurrent often edge (Nat.mul_pos (by positivity) hqpos) (oddPart_dyadic hq e)

lemma recurrent_full {q m : ℕ} (often : ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = q)
    (hm : 0 < m) (hcore : oddPart m = q) : ∃ n : ℕ, a (n+1) = m := by
  apply greedy_fair m hm
  intro N
  obtain ⟨j,hj,he⟩ := often (N+1)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have h := fib_odd_core (next_spec i).2.2
  rw [oddPart_mul,he] at h
  exact ⟨i,by omega,fib_product_of_cores (by rwa [hcore])⟩

/-- Disjoint binary supports allow two bounded integers to be added without a carry. -/
lemma disjoint_digits_bound {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (h : ∀ i : ℕ, ¬ (x.testBit i = true ∧ y.testBit i = true)) : x+y < 2^n := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at *; omega
  | succ n ih =>
    rw [pow_succ] at hx hy ⊢
    have lo := h 0
    simp [Nat.testBit_zero] at lo
    have smaller := ih (x := x/2) (y := y/2) (by omega) (by omega)
        (fun i => by simpa only [Nat.testBit_succ] using h (i+1))
    omega

/-- The leading bit of a fibbinary integer confines it to a narrower dyadic interval. -/
lemma fib_envelope {x n : ℕ} (hf : IsFibbinary x) (hx : x < 2^n) : 3*x < 2^(n+1) := by
  have hd (i : ℕ) : ¬(x.testBit i = true ∧ (2*x).testBit i = true) := by
    intro h
    cases i with
    | zero => have e := h.2; simp [Nat.testBit_zero] at e
    | succ i =>
      have e := h.2
      rw [Nat.testBit_succ,show 2*x/2=x by omega] at e
      exact hf i ⟨e,h.1⟩
  have hh := disjoint_digits_bound (x := x) (y := 2*x) (n := n+1)
      (by rw [pow_succ];omega) (by rw [pow_succ];omega) hd
  omega

/-- In a gap between the possible dyadic ratios, two distinct numbers have no common neighbor. -/
lemma no_common_of_ratio_gap {u v z : ℕ} (hu : 0 < u) (hz : 0 < z) (r : ℕ)
    (lo : 4*2^r*u ≤ 3*v) (hi : 2*v ≤ 3*2^r*u) :
    ¬(IsFibbinary (u*z) ∧ IsFibbinary (v*z)) := by
  rintro ⟨fu,fv⟩
  let A := u*z
  let B := v*z
  let L := 2^A.log2
  let S : ℕ := 2^r
  have hL : L ≤ A := Nat.log2_self_le (Nat.mul_pos hu hz).ne'
  have hA : 3*A < 4*L := by
    calc 3*A < 2^(A.log2+1+1) := fib_envelope fu Nat.lt_log2_self
      _ = 4*L := by simp [L,pow_succ]; ring
  have h₁ : 4*S*A ≤ 3*B := by simpa only [A,B,S,mul_assoc] using Nat.mul_le_mul_right z lo
  have h₂ : 2*B ≤ 3*S*A := by simpa only [A,B,S,mul_assoc] using Nat.mul_le_mul_right z hi
  have scale : 2^(A.log2+r+1) = 2*S*L := by simp [L,S,pow_add];ring
  by_cases hb : B < 2^(A.log2+r+1)
  · have hB : 3*B < 4*S*L := by
      calc 3*B < 2^(A.log2+r+1+1) := fib_envelope fv hb
        _ = 4*S*L := by rw [pow_succ,scale];ring
    have lower := Nat.mul_le_mul_left (4*S) hL
    omega
  · have upper := Nat.mul_lt_mul_of_pos_left hA (show 0 < S by dsimp [S]; positivity)
    rw [scale] at hb
    nlinarith

/-- Infinitely many allowed odd parts already have no two-edge path from three. -/
lemma three_has_no_shared_neighbor (r z : ℕ) (hz : 0 < z) :
    ¬(IsFibbinary (3*z) ∧ IsFibbinary ((2^(r+5)+3)*z)) := by
  have hp : 0 < (2:ℕ)^r := by positivity
  apply no_common_of_ratio_gap (by decide) hz (r+3)
  · simp only [pow_add]; norm_num; omega
  · simp only [pow_add]; norm_num; omega

lemma fib_of_zero_and {x : ℕ} (h : x &&& (2*x) = 0) : IsFibbinary x := by
  intro i ⟨lo,hi⟩
  have hbit := congrArg (fun v : ℕ => v.testBit (i+1)) h
  have hleft : (2*x).testBit (i+1) = true := by
    rw [Nat.testBit_succ,show 2*x/2=x by omega]
    exact lo
  simp [Nat.testBit_and,hi,hleft] at hbit

lemma path_to_thirtyfive :
    IsFibbinary (3*7) ∧ IsFibbinary (7*39) ∧ IsFibbinary (39*35) := by
  refine ⟨fib_of_zero_and ?_,fib_of_zero_and ?_,fib_of_zero_and ?_⟩ <;> decide

/-- Both hypotheses are necessary as well. The actual sequence traces a path in the graph. -/
lemma necessary (complete : type_of% @OMA.S_oeis_a269363.main) : H1 ∧ H2 := by
  let R := fun p q : ℕ => IsFibbinary (p*q) ∧ p%4=3 ∧ q%4=3
  have walk (n : ℕ) : Relation.ReflTransGen R 3 (oddPart (a (n+1))) := by
    induction n with
    | zero =>
      change Relation.ReflTransGen R 3 (oddPart 3)
      rw [oddPart_of_odd (by decide : ¬ 2 ∣ 3)]
    | succ n ih =>
      have h := fib_odd_core (next_spec n).2.2
      rw [oddPart_mul] at h
      exact ih.tail ⟨h,(head_invariant n).2.1,(head_invariant (n+1)).2.1⟩
  have visit (q : ℕ) (hq : 0 < q) (hc : oddPart q % 4=3) : ∃ j, a (j+1) = q := by
    have h : q ∈ {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = m} := complete.symm ▸ (show q ∈ {m : ℕ | 1 ≤ m ∧ oddPart m % 4=3} from ⟨hq,hc⟩)
    obtain ⟨n,hn,he⟩ := h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨j,he⟩
  have connect (q : ℕ) (hq : q%4=3) : Relation.ReflTransGen R 3 q := by
    have co : oddPart q = q := oddPart_of_odd (by omega)
    obtain ⟨j,hj⟩ := visit q (by omega) (by rwa [co])
    simpa only [hj,co] using walk j
  have rev {p q} (h : Relation.ReflTransGen R p q) : Relation.ReflTransGen R q p := by
    induction h with
    | refl => exact .refl
    | tail hp e ih => exact ih.head ⟨by simpa only [mul_comm] using e.1,e.2.2,e.2.1⟩
  refine ⟨fun p q hp hq => (rev (connect p hp)).trans (connect q hq),3,by decide,?_⟩
  apply often_of_all_powers (by decide)
  intro e
  exact visit _ (Nat.mul_pos (by positivity) (by decide : 0<3)) (by rw [oddPart_dyadic (by decide)])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269363.main := by
  intro connected recurrent
  obtain ⟨u,hu,hoften⟩ := recurrent
  ext m
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨(head_invariant n).1,(head_invariant n).2.1⟩
  · rintro ⟨hm,hq⟩
    have path := connected u (oddPart m) hu hq
    have propagate {q} (h : Relation.ReflTransGen (fun p q : ℕ => IsFibbinary (p*q) ∧ p%4=3 ∧ q%4=3) u q) :
        ∀ N : ℕ, ∃ n ≥ N, oddPart (a (n+1)) = q := by
      induction h with
      | refl => exact hoften
      | tail hp edge ih => exact recurrent_crosses_edge ih edge.1 edge.2.2
    obtain ⟨n,hit⟩ := recurrent_full (propagate path) hm rfl
    exact ⟨n+1,by omega,hit⟩

end OMA.R_oeis_a269363_R2
