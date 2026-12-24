import OMAReductions.R_mo_461569_R2_H1_R1

-- Reduction mo-461569.R2.H1.R1.H3.R1
-- Credit: @georgevenven
-- AI-generated Lean proof. Parent by @MBimrose in PR #300391.
-- The methods adapted from other contributors are credited below.

/-!
# A complete weight-three classification and four weight-five subproblems

First solve the weight-three conjunct with no hypotheses. The only pairs
(C,r) are (3,9) and (1011,159). After the low digits are removed there are
two exponents. A finite sieve leaves three unordered pairs modulo 25200.
After shifting these exponents, extract a common power of two. Eight
constant Jacobi tests and a pair of linear tests exclude every nonzero
shift. The longest period is 6288. For these two cycles, each 7-bit
field supplies a candidate divisor. The kernel checks the witnesses,
all joins and the return to the initial state.

For weight five, separate C not divisible by 1000, including the two small
exceptional roots. Otherwise write C = 10^(m+2) S with m positive and no
trailing zero in S. Then u = (r-1)/2 satisfies u(u+1) = 2^m 5^(m+4) S.
Each prime power belongs entirely to one neighbour. This gives two
single-parameter families for each m and a mixed coprime-powers case.
The expected infinite family lies in the first of the same-side cases.
-/

/-! Expand a decimal number as a sum of as many powers of ten as its digit sum. -/

namespace ThreeDigits

private theorem expand (b : ℕ) (ds : List ℕ) :
    ∃ es : List ℕ, es.length = ds.sum ∧ Nat.ofDigits b ds = (es.map (b ^ ·)).sum := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨es, hl, hv⟩ := ih
    refine ⟨List.replicate d 0 ++ es.map Nat.succ, by simp [hl], ?_⟩
    rw [Nat.ofDigits_cons, hv, List.map_append, List.sum_append, List.map_replicate,
      List.map_map]
    simp only [pow_zero, List.sum_const_nat, mul_one, Function.comp_def,
      pow_succ', List.sum_map_mul_left]

/-- Expand each digit into that many copies of its place value. -/
theorem digitSumPowers (b n : ℕ) :
    ∃ es : Multiset ℕ, es.card = (Nat.digits b n).sum ∧ n = (es.map (b ^ ·)).sum := by
  obtain ⟨es, hl, hv⟩ := expand b (Nat.digits b n)
  rw [Nat.ofDigits_digits] at hv
  exact ⟨↑es, hl, hv⟩

private theorem threePowers (C : ℕ) (hd : (Nat.digits 10 C).sum = 3) :
    ∃ x y z : ℕ, C = 10 ^ x + 10 ^ y + 10 ^ z := by
  obtain ⟨es, hl, hv⟩ := expand 10 (Nat.digits 10 C)
  rw [Nat.ofDigits_digits] at hv
  rw [hd] at hl
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
  exact ⟨x, y, z, by simpa [add_assoc] using hv⟩

private theorem squareMod (r : ℕ) :
    r ^ 2 % 16 = 0 ∨ r ^ 2 % 16 = 1 ∨ r ^ 2 % 16 = 4 ∨ r ^ 2 % 16 = 9 := by
  have h : ∀ a : Fin 16, a.val ^ 2 % 16 = 0 ∨ a.val ^ 2 % 16 = 1 ∨
      a.val ^ 2 % 16 = 4 ∨ a.val ^ 2 % 16 = 9 := by decide
  simpa only [← Nat.pow_mod] using h ⟨r % 16, Nat.mod_lt _ (by decide)⟩

private theorem powerMod (x : ℕ) (hx : x ≠ 1) :
    10 ^ x = 1 ∨ 10 ^ x % 4 = 0 := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => contradiction
  | x + 2 =>
    right
    rw [pow_add, show (10 : ℕ) ^ 2 = 100 by decide]
    omega

private theorem betweenSquares (r a : ℕ) (lo : a ^ 2 < r ^ 2)
    (hi : r ^ 2 < (a + 1) ^ 2) : False := by
  rcases le_or_gt r a with h | h
  · exact lo.not_ge (Nat.pow_le_pow_left h 2)
  · exact hi.not_ge (Nat.pow_le_pow_left h 2)

private theorem twoUnits (C r e : ℕ) (he : e ≠ 1) (hc : C = 2 + 10 ^ e)
    (hs : r ^ 2 = 6 + 25 * C) : r = 9 ∧ C = 3 := by
  match e with
  | 0 =>
    have h : C = 3 := hc
    exact ⟨by apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp; rw [hs, h], h⟩
  | 1 => contradiction
  | 2 =>
    norm_num at hc
    exact (betweenSquares r 50 (by norm_num; omega) (by norm_num; omega)).elim
  | 3 =>
    norm_num at hc
    exact (betweenSquares r 158 (by norm_num; omega) (by norm_num; omega)).elim
  | e + 4 =>
    rw [pow_add, show (10 : ℕ) ^ 4 = 10000 by decide] at hc
    have hm := squareMod r
    omega

theorem solve (pair : ∀ x y r : ℕ, r^2 = 256+25*(10^x+10^y) →
    (x=0 ∧ y=3) ∨ (x=3 ∧ y=0)) (C r : ℕ) (hd : (Nat.digits 10 C).sum = 3)
    (hs : r^2 = 6 + 25*C) : (r=9 ∧ C=3) ∨ (r=159 ∧ C=1011) := by
  obtain ⟨x, y, z, hc⟩ := threePowers C hd
  have tens (a b : ℕ) (h : C = 10 + 10 ^ a + 10 ^ b) : r = 159 ∧ C = 1011 := by
    have hc' : C = 1011 := by
      rcases pair a b r (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h
    exact ⟨by apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp; rw [hs, hc'], hc'⟩
  by_cases hx : x = 1
  · subst x
    exact Or.inr (tens y z hc)
  by_cases hy : y = 1
  · subst y
    rw [pow_one] at hc
    exact Or.inr (tens x z (by omega))
  by_cases hz : z = 1
  · subst z
    rw [pow_one] at hc
    exact Or.inr (tens x y (by omega))
  left
  -- Without a tens term, the square residues force at least two units.
  have hm := squareMod r
  rcases powerMod x hx with ux | dx <;>
    rcases powerMod y hy with uy | dy <;>
    rcases powerMod z hz with uz | dz
  · exact twoUnits C r z hz (by omega) hs
  · exact twoUnits C r z hz (by omega) hs
  · exact twoUnits C r y hy (by omega) hs
  · omega
  · exact twoUnits C r x hx (by omega) hs
  all_goals omega

end ThreeDigits

/-!
The finite exponent sieve follows @Aranduil's idea in PR #273944. The
period reduction and lifting argument adapt mo-461569.R1.H3.R1.H1.R1.
Fermat's little theorem
tests squares, including zero.
-/

namespace ThreeSieve

private def passes (ps : List ℕ) (a b : ℕ) : Bool :=
  ps.all fun p =>
    let x := (256 + 25 * (10^a + 10^b)) % p
    x ^ ((p+1)/2) % p == x

private theorem passes_of_square {a b W D : ℕ} {ps : List ℕ}
    (hs : W^2 = 256 + 25*(10^a + 10^b))
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ p%2 = 1 ∧ 10^D%p = 1%p) :
    passes ps (a%D) (b%D) = true := by
  apply List.all_eq_true.mpr
  intro p h
  obtain ⟨prime, odd, period⟩ := hp p h
  have per (n : ℕ) : 10^n ≡ 10^(n%D) [MOD p] := by
    have H : 10^D ≡ 1 [MOD p] := period
    have t := (H.pow (n/D)).mul_left (10^(n%D))
    rwa [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at t
  have t := (((per a).add (per b)).mul_left 25).add_left 256
  rw [← hs] at t
  have fermat : W^p ≡ W [MOD p] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self prime W
  apply beq_iff_eq.mpr
  rw [← Nat.pow_mod]
  refine ((t.pow _).symm.trans ?_).trans t
  rw [← pow_mul, show 2*((p+1)/2) = p+1 by omega, pow_succ, pow_two]
  exact fermat.mul_right W

private abbrev Fits (xs : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  (a,b) ∈ xs ∨ (b,a) ∈ xs

-- Lift either orientation of each surviving pair, then project to d.
private theorem liftStep {a b W s n d : ℕ} {ps : List ℕ} {xs ys : List (ℕ × ℕ)}
    (hs : W^2 = 256 + 25*(10^a + 10^b))
    (old : Fits xs (a%s) (b%s))
    (hd : d ∣ s*n)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ p%2 = 1 ∧ 10^(s*n)%p = 1%p)
    (ht : (xs.all fun q => (List.range n).all fun i => (List.range n).all fun j =>
      let x := q.1+s*i
      let y := q.2+s*j
      !passes ps x y || decide (Fits ys (x%d) (y%d))) = true)
    (hn : 0 < n := by decide) (sp : 0 < s := by decide) :
    Fits ys (a%d) (b%d) := by
  have dec (x : ℕ) : ∃ i : Fin n, x%(s*n) = x%s+s*i.val := by
    have h := Nat.mod_lt x (Nat.mul_pos sp hn)
    refine ⟨⟨x%(s*n)/s, (Nat.div_lt_iff_lt_mul sp).mpr (by rwa [mul_comm n])⟩, ?_⟩
    have t := Nat.mod_add_div (x%(s*n)) s
    rw [Nat.mod_mod_of_dvd x (dvd_mul_right s n)] at t
    exact t.symm
  have orient (x y : ℕ) (h : W^2 = 256 + 25*(10^x + 10^y))
      (mem : (x%s,y%s) ∈ xs) : Fits ys (x%d) (y%d) := by
    obtain ⟨i,hi⟩ := dec x
    obtain ⟨j,hj⟩ := dec y
    have row := List.all_eq_true.mp ht _ mem
    have col := List.all_eq_true.mp row i.val (List.mem_range.mpr i.isLt)
    have t := List.all_eq_true.mp col j.val (List.mem_range.mpr j.isLt)
    dsimp only at t
    rw [← hi, ← hj, Nat.mod_mod_of_dvd x hd, Nat.mod_mod_of_dvd y hd] at t
    rw [passes_of_square h hp] at t
    exact of_decide_eq_true t
  rcases old with h|h
  · exact orient a b hs h
  · rw [add_comm (10^a)] at hs
    exact (orient b a hs h).symm

-- Bound trial division by the square root for the larger certificate primes.
local instance (priority := high) (p : ℕ) : Decidable (Nat.Prime p) :=
  decidable_of_iff' _ Nat.prime_def_le_sqrt

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem sieve {a b W : ℕ} (_hab : a ≤ b) (hs : W^2 = 256 + 25*(10^a+10^b)) :
    ((a%25200=0 ∧ b%25200=3) ∨ (a%25200=1 ∧ b%25200=25198) ∨
      (a%25200=2 ∧ b%25200=25198)) ∨
    ((b%25200=0 ∧ a%25200=3) ∨ (b%25200=1 ∧ a%25200=25198) ∨
      (b%25200=2 ∧ a%25200=25198)) := by
  have h1 : Fits [(0,0)] (a%1) (b%1) := by simp [Fits, Nat.mod_one]
  have h6 := liftStep (n:=6) (d:=6) (ps:=[7,11,13,37])
    (ys:=[(0,3),(1,4),(2,4),(4,4)])
    hs h1 (by decide) (by decide +kernel) (by decide +kernel)
  have h12 := liftStep (n:=2) (d:=12) (ps:=[101,9901])
    (ys:=[(0,3),(1,10),(2,4),(2,10),(3,6),(4,10),(7,10),(10,10)])
    hs h6 (by decide) (by decide +kernel) (by decide +kernel)
  have h24 := liftStep (n:=2) (d:=24) (ps:=[73,137])
    (ys:=[(0,3),(1,22),(2,10),(2,22),(4,14),(4,22),(10,10),(10,14),(10,22),(13,22)])
    hs h12 (by decide) (by decide +kernel) (by decide +kernel)
  have h96 := liftStep (n:=4) (d:=96) (ps:=[17,97,353,449,641,1409])
    (ys:=[(0,3),(1,94),(2,94),(10,26),(10,58),(34,94),(49,94),(58,74)])
    hs h24 (by decide) (by decide +kernel) (by decide +kernel)
  have h480 := liftStep (n:=5) (d:=480) (ps:=[31,41,61,211,241,271,27961])
    (ys:=[(0,3),(1,478),(2,478),(58,362),(122,298),(241,478)])
    hs h96 (by decide) (by decide +kernel) (by decide +kernel)
  have h1440 := liftStep (n:=3) (d:=1440) (ps:=[19,181,3169,13249])
    (ys:=[(0,3),(1,1438),(2,1438),(362,538),(480,963),(721,1438),(1082,1258)])
    hs h480 (by decide) (by decide +kernel) (by decide +kernel)
  have h10080 := liftStep (n:=7) (d:=10080) (ps:=[29,43,71,113,127,239,281,631])
    (ys:=[(0,3),(1,10078),(2,10078),(5041,10078)])
    hs h1440 (by decide) (by decide +kernel) (by decide +kernel)
  have h := liftStep (n:=5) (d:=25200) (ps:=[151,251,401,601,1051,1201])
    (ys:=[(0,3),(1,25198),(2,25198)])
    hs h10080 (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Fits, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] using h

end ThreeSieve

/-!
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The Jacobi evaluator, cycle and reciprocity lemmas, and common power extraction
are adapted from lefttosolve2/open-math-agents, reductions/mo-461569.R1.H3.R1.H1.R1.lean
(which credits sibling reduction #296048). See also @Aranduil's exponent sieve
in #273944.
We use modulus 4p for reciprocity in each constant test.
-/

namespace ThreeBasic
open scoped NumberTheorySymbols

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]

private def rs := [1,3,5,7,9,15,21,25,35,45]

private def pm (z r m : ℕ) := z^r % m

private def hit (p b : ℕ) := ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
  rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
      ← ev_ok 64 _ _ hb (by omega), he]

private def simple (p z : ℕ) := rs.any fun r => hit p ((pm z r (4*p) + 1) % (4*p))

private def step (m z : ℕ) := z*z%m
private def scan (f : ℕ → Bool) (m w : ℕ) : ℕ → ℕ → Bool
  | 0, z => f z && step m z == w
  | n+1,z => f z && scan f m w n (step m z)

private def Path (f : ℕ → Bool) (m z w : ℕ) : Prop :=
  ∀ k : ℕ, f ((step m)^[k] z) = true ∨ ∃ j < k, (step m)^[k] z = (step m)^[j] w

private theorem segment {f : ℕ → Bool} {m z w n : ℕ} (h : scan f m w n z = true) :
    Path f m z w := by
  induction n generalizing z with
  | zero =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at h
    rintro (_|k)
    · exact .inl h.1
    · exact .inr ⟨k,by omega,by rw [Function.iterate_succ_apply,h.2]⟩
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rintro (_|k)
    · exact .inl h.1
    · rw [Function.iterate_succ_apply]
      rcases ih h.2 k with a|⟨j,hj,e⟩
      · exact .inl a
      · exact .inr ⟨j,by omega,e⟩

private theorem cycle {f : ℕ → Bool} {m z : ℕ} (h : Path f m z z) (n : ℕ) :
    f ((step m)^[n] z) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases h n with a|⟨j,hj,e⟩
    · exact a
    rw [e]; exact ih j hj

private theorem states {f : ℕ → Bool} {m : ℕ}
    (h : ∀ n : ℕ, f ((step m)^[n] (10^16%m)) = true)
    (k : ℕ) (hk : 4 ≤ k) : f (10^(2^k)%m) = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices (step m)^[n] (10^16%m) = 10^(2^(4+n))%m by rw [← this]; exact h n
  clear h hk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, pow_succ (2:ℕ), pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm

private theorem divisor {r : ℕ} (hr : r ∈ rs) : r ∣ 1575 := by
  have h : ∀ i ∈ rs, i ∣ 1575 := by decide
  exact h _ hr

private theorem hit_full {p b : ℕ} (h : hit p (b%(4*p)) = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  rw [jacobiSym.mod_right' p (Nat.odd_iff.mpr hb)]
  apply hit_ok h
  rwa [Nat.mod_mod_of_dvd _ (show 2 ∣ 4*p from dvd_mul_of_dvd_left (by decide) _)]

private theorem simple_ok {p k : ℕ} (hk : 4 ≤ k)
    (cert : ∀ n : ℕ, (simple p) ((step (4*p))^[n] (10^16%(4*p))) = true) :
    ∃ r : ℕ, r ∣ 1575 ∧ J(p | 10^(2^k*r)+1) = -1 := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (states cert k hk)
  refine ⟨r, divisor hr, hit_full ?_ ?_⟩
  · rw [pow_mul]
    have he : (10^(2^k))^r ≡ pm (10^(2^k)%(4*p)) r (4*p) [MOD 4*p] := by
      unfold Nat.ModEq pm
      rw [Nat.mod_mod, Nat.pow_mod]
    rw [show _ % (4*p) = _ % (4*p) from he.add (Nat.ModEq.refl 1)]
    exact h
  · have hpos := Nat.pos_of_dvd_of_pos (divisor hr) (by decide)
    have h4 : 4 ∣ (10:ℕ)^(2^k*r) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
      (pow_dvd_pow _ (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
                         exact le_trans (by omega) (Nat.le_mul_of_pos_right _ hpos)))
    omega

private lemma oddr {r : ℕ} (hr : r ∣ 1575) : r%2 = 1 := by
  by_contra h
  have hd : 2 ∣ r := by omega
  exact (by decide : ¬2 ∣ (1575:ℕ)) (hd.trans hr)

private lemma power {M k r u : ℕ} (hr : r ∣ 1575) (hu : 1575 ∣ u)
    (w : ZMod M) (h : (10:ZMod M)^(2^k*r) = w) :
    (10:ZMod M)^(2^k*u) = w^(u/r) := by
  obtain ⟨y,rfl⟩ := hr.trans hu
  rw [← mul_assoc, pow_mul, h, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hr (by decide))]

private lemma signPow {M k r u : ℕ} (hr : r ∣ 1575) (hu : 1575 ∣ u)
    (h : (10:ZMod M)^(2^k*r) = -1) :
    (10:ZMod M)^(2^k*u) = (-1)^(u%2) := by
  have hq : u%2 = (u/r)%2 := by
    conv_lhs => rw [← Nat.mul_div_cancel' (hr.trans hu), Nat.mul_mod, oddr hr, one_mul, Nat.mod_mod]
  rw [power hr hu _ h, hq]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 2]
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private theorem extractAux (u v : ℕ) (hu : 1575 ∣ u) (hv : 1575 ∣ v) (hp : 0 < u ∨ 0 < v) :
    ∃ k i j : ℕ, 1575 ∣ i ∧ 1575 ∣ j ∧ (i%2=1 ∨ j%2=1) ∧
      u = 2^k*i ∧ v = 2^k*j := by
  generalize hn : u + v = n
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases h : u%2=1 ∨ v%2=1
    · exact ⟨0,u,v,hu,hv,h,by simp,by simp⟩
    have half (z : ℕ) (hz : 1575 ∣ z) (he : z%2 ≠ 1) : 1575 ∣ z/2 := by
      apply (by decide : Nat.Coprime 1575 2).dvd_of_dvd_mul_left
      rwa [show 2*(z/2)=z by clear hz hu hv; omega]
    obtain ⟨k,i,j,hi,hj,hij,eu,ev⟩ := ih (u/2+v/2) (by clear hu hv; omega) (u/2) (v/2)
      (half u hu (by tauto)) (half v hv (by tauto)) (by clear hu hv; omega) rfl
    refine ⟨k+1,i,j,hi,hj,hij,?_,?_⟩
    · rw [pow_succ', mul_assoc, ← eu]; clear hu hv hi hj; omega
    · rw [pow_succ', mul_assoc, ← ev]; clear hu hv hi hj; omega


private theorem extract {u v : ℕ} (hu : 25200 ∣ u) (hv : 25200 ∣ v) (hp : 0 < u ∨ 0 < v) :
    ∃ k i j : ℕ, 4 ≤ k ∧ 1575 ∣ i ∧ 1575 ∣ j ∧ (i%2=1 ∨ j%2=1) ∧
      u = 2^k*i ∧ v = 2^k*j := by
  obtain ⟨k,i,j,hi,hj,hij,eu,ev⟩ := extractAux (u/16) (v/16)
    (by omega) (by omega) (by omega)
  refine ⟨4+k,i,j,by omega,hi,hj,hij,?_,?_⟩
  · rw [pow_add,mul_assoc,← eu]; omega
  · rw [pow_add,mul_assoc,← ev]; omega

private def Cert (p : ℕ) : Prop :=
  ∀ n : ℕ, simple p ((step (4*p))^[n] (10^16%(4*p))) = true

private theorem check24719 : Cert 24719 := by
  apply cycle (f := simple 24719) (m := 4*24719) (z := 10^16%(4*24719))
  exact segment (n := 59) (by decide +kernel)

private theorem check25231 : Cert 25231 := by
  apply cycle (f := simple 25231) (m := 4*25231) (z := 10^16%(4*25231))
  exact segment (n := 339) (by decide +kernel)

private theorem check24769 : Cert 24769 := by
  apply cycle (f := simple 24769) (m := 4*24769) (z := 10^16%(4*24769))
  exact segment (n := 43) (by decide +kernel)

private theorem check2023 : Cert 2023 := by
  apply cycle (f := simple 2023) (m := 4*2023) (z := 10^16%(4*2023))
  exact segment (n := 7) (by decide +kernel)

private theorem check23 : Cert 23 := by
  apply cycle (f := simple 23) (m := 4*23) (z := 10^16%(4*23))
  exact segment (n := 9) (by decide +kernel)

private theorem check11023 : Cert 11023 := by
  apply cycle (f := simple 11023) (m := 4*11023) (z := 10^16%(4*11023))
  exact segment (n := 19) (by decide +kernel)

private theorem check8975 : Cert 8975 := by
  apply cycle (f := simple 8975) (m := 4*8975) (z := 10^16%(4*8975))
  exact segment (n := 177) (by decide +kernel)

private theorem check8977 : Cert 8977 := by
  apply cycle (f := simple 8977) (m := 4*8977) (z := 10^16%(4*8977))
  exact segment (n := 395) (by decide +kernel)

private theorem reject {C A B p k i j W : ℕ} (hk : 4 ≤ k) (hi : 1575 ∣ i) (hj : 1575 ∣ j)
    (hs : W^2 = C + A*10^(2^k*i) + B*10^(2^k*j))
    (cert : Cert p)
    (row : (C:ℤ) + A*(-1)^(i%2) + B*(-1)^(j%2) = p ∨
           (C:ℤ) + A*(-1)^(i%2) + B*(-1)^(j%2) = -(p:ℤ)) : False := by
  obtain ⟨r,hr,h⟩ := simple_ok (p:=p) hk cert
  let M := (10:ℕ)^(2^k*r)+1
  have hm : M%4 = 1 := by
    have hp := Nat.pos_of_dvd_of_pos hr (by decide)
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hd : 4 ∣ (10:ℕ)^(2^k*r) := dvd_trans (by decide : 4 ∣ (10:ℕ)^2)
      (pow_dvd_pow _ (le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)))
    unfold M
    omega
  have hh : (10:ZMod M)^(2^k*r) = -1 := by
    have hz : (M : ZMod M) = 0 := ZMod.natCast_self _
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast hz
  have hJ : J((C:ℤ) + A*(-1)^(i%2) + B*(-1)^(j%2) | M) = -1 := by
    rcases row with e|e
    · rw [e]; exact h
    · rw [e, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_mod_four, hm]
      simpa using h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  refine ⟨W, ?_⟩
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) hs
  push_cast at hx
  rw [signPow hr hi hh, signPow hr hj hh] at hx
  rw [← sq, hx]
  push_cast
  rfl

private lemma parities {i j : ℕ} (h : i%2=1 ∨ j%2=1) :
    (i%2=0 ∧ j%2=1) ∨ (i%2=1 ∧ j%2=0) ∨ (i%2=1 ∧ j%2=1) := by omega

theorem first {u v W : ℕ} (hu : 25200 ∣ u) (hv : 25200 ∣ v)
    (hs : W^2 = 256 + 25*10^u + 25000*10^v) : u=0 ∧ v=0 := by
  by_contra h
  obtain ⟨k,i,j,hk,hi,hj,ho,rfl,rfl⟩ := extract hu hv (by omega)
  rcases parities ho with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact reject hk hi hj hs check24719 (by rw [a,b]; decide)
  · exact reject hk hi hj hs check25231 (by rw [a,b]; decide)
  · exact reject hk hi hj hs check24769 (by rw [a,b]; decide)

theorem second {u v W : ℕ} (hu : 25200 ∣ u) (hv : 25200 ∣ v) (hp : 0 < v)
    (hs : W^2 = 1024 + 1000*10^u + 10^v) :
    ∃ k i j : ℕ, 4 ≤ k ∧ 1575 ∣ i ∧ 1575 ∣ j ∧ i%2=1 ∧ j%2=0 ∧
      u=2^k*i ∧ v=2^k*j := by
  obtain ⟨k,i,j,hk,hi,hj,ho,rfl,rfl⟩ := extract hu hv (.inr hp)
  rw [← one_mul (10^(2^k*j) : ℕ)] at hs
  rcases parities ho with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact (reject hk hi hj hs check2023 (by rw [a,b]; decide)).elim
  · exact ⟨k,i,j,hk,hi,hj,a,b,rfl,rfl⟩
  · exact (reject hk hi hj hs check23 (by rw [a,b]; decide)).elim

theorem third {u v W : ℕ} (hu : 25200 ∣ u) (hv : 25200 ∣ v) (hp : 0 < v)
    (hs : W^2 = 1024 + 10000*10^u + 10^v) : False := by
  obtain ⟨k,i,j,hk,hi,hj,ho,rfl,rfl⟩ := extract hu hv (.inr hp)
  rw [← one_mul (10^(2^k*j) : ℕ)] at hs
  rcases parities ho with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact reject hk hi hj hs check11023 (by rw [a,b]; decide)
  · exact reject hk hi hj hs check8975 (by rw [a,b]; decide)
  · exact reject hk hi hj hs check8977 (by rw [a,b]; decide)

end ThreeBasic

/-!
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (see LICENSE).

The Jacobi evaluator, cycle and reciprocity lemmas, and common power extraction
are adapted from lefttosolve2/open-math-agents, reductions/mo-461569.R1.H3.R1.H1.R1.lean
(which credits sibling reduction #296048). See also @Aranduil's exponent sieve
in #273944. We rescale the mixed-sign test at 1025 by the square 25 and
check a separate pair of cycles for the coefficients 1023 and 1000.
-/

namespace ThreeLinear
open scoped NumberTheorySymbols

private def ev : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, b =>
    if b = 1 then 1
    else if a = 0 then 0
    else if a%2 = 0 then
      if b%8 = 3 ∨ b%8 = 5 then -ev n (a/2) b else ev n (a/2) b
    else if a%4 = 3 ∧ b%4 = 3 then -ev n (b%a) a else ev n (b%a) a

private theorem ev_ok (n a b : ℕ) (hb : b%2 = 1) (nz : ev n a b ≠ 0) :
    ev n a b = J(a | b) := by
  induction n generalizing a b with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    rw [ev] at nz ⊢
    split_ifs at nz ⊢ with h1 h0 h2 h8 h4
    · simp [h1]
    · contradiction
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_pos h8,
        ih _ _ hb (by simpa using nz), Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.even_odd (by omega : (a:ℤ)%2 = 0) hb, if_neg h8,
        ih _ _ hb nz, Int.natCast_ediv, Nat.cast_ofNat]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_pos h4,
        ih _ _ (by omega) (by simpa using nz), Int.natCast_mod, ← jacobiSym.mod_left]
    · rw [← jacobiSym.quadratic_reciprocity_if (by omega : a%2=1) hb, if_neg h4,
        ih _ _ (by omega) nz, Int.natCast_mod, ← jacobiSym.mod_left]

private def rs := [1,3,5,7,9,15,21,25,35,45,63,75,105]

private def pm (z r m : ℕ) := z^r % m

/- The long cycle has norm 1023² + 1000² = 389·5261.
Euler's criterion at those primes replaces thousands of calls to the
Euclidean algorithm. The two unequal signs multiply to -1. -/
private def fast (b : ℕ) : Bool :=
  let s := (b%389)^194 % 389
  let y := b%5261
  let t := (((y^50 % 5261)^52) * y^30) % 5261
  (s == 1 && t == 5260) || (s == 388 && t == 1)

private lemma num (b p : ℕ) [Fact (Nat.Prime p)] :
    (b % p)^(p/2) % p = ((J(b | p) : ℤ) : ZMod p).val := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow, Int.cast_natCast, ← Nat.cast_pow,
      ZMod.val_natCast, Nat.pow_mod b]

private lemma fast_ok {b : ℕ} (ho : b%2 = 1) (h : fast b = true) :
    J(↑(2046529:ℕ) | b) = -1 := by
  have he : ((b%5261)^50 % 5261)^52 * (b%5261)^30 % 5261 =
      (b%5261)^(5261/2) % 5261 := by
    rw [show (5261:ℕ)/2 = 50*52+30 by decide, pow_add, pow_mul]
    exact ((Nat.mod_modEq _ _).pow 52).mul_right _
  have h1 := @num b 389 ⟨by norm_num⟩
  have h2 := @num b 5261 ⟨by norm_num⟩
  change (b%389)^194%389 = _ at h1
  simp only [fast, he, h1, h2] at h
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (Nat.odd_iff.mpr ho),
    show (2046529:ℕ) = 389*5261 by decide, jacobiSym.mul_right]
  rcases jacobiSym.trichotomy b 389 with a|a|a <;>
    rcases jacobiSym.trichotomy b 5261 with c|c|c <;>
    rw [a,c] at h ⊢ <;> first | rfl | exact absurd h (by decide +kernel)

private def hit (p b : ℕ) : Bool :=
  if p = 2046529 then fast b else ev 64 (p%b) b == -1

private lemma hit_ok {p b : ℕ} (h : hit p b = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  unfold hit at h
  split at h
  · subst p
    exact fast_ok hb h
  · have he : ev 64 (p%b) b = -1 := beq_iff_eq.mp h
    rw [← show J(↑(p%b) | b) = J(p | b) by rw [Int.natCast_mod, ← jacobiSym.mod_left],
        ← ev_ok 64 _ _ hb (by omega), he]
private def lin (c d i z : ℕ) := rs.any fun r =>
  let p := c*c+d*d
  let m := 4*p
  hit p (((d*pm z r m + (if i*r%4=1 then c else m-c)) % m))

private def step (m z : ℕ) := z*z%m
private def scan (f : ℕ → Bool) (m w : ℕ) : ℕ → ℕ → Bool
  | 0, z => f z && step m z == w
  | n+1,z => f z && scan f m w n (step m z)

private def Path (f : ℕ → Bool) (m z w : ℕ) : Prop :=
  ∀ k : ℕ, f ((step m)^[k] z) = true ∨ ∃ j < k, (step m)^[k] z = (step m)^[j] w

private theorem segment {f : ℕ → Bool} {m z w n : ℕ} (h : scan f m w n z = true) :
    Path f m z w := by
  induction n generalizing z with
  | zero =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at h
    rintro (_|k)
    · exact .inl h.1
    · exact .inr ⟨k,by omega,by rw [Function.iterate_succ_apply,h.2]⟩
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rintro (_|k)
    · exact .inl h.1
    · rw [Function.iterate_succ_apply]
      rcases ih h.2 k with a|⟨j,hj,e⟩
      · exact .inl a
      · exact .inr ⟨j,by omega,e⟩

private theorem Path.join {f : ℕ → Bool} {m z w u : ℕ}
    (h : Path f m z w) (g : Path f m w u) : Path f m z u := by
  intro k
  rcases h k with a|⟨j,hj,e⟩
  · exact .inl a
  rw [e]
  rcases g j with b|⟨i,hi,t⟩
  · exact .inl b
  exact .inr ⟨i,by omega,t⟩

private theorem cycle {f : ℕ → Bool} {m z : ℕ} (h : Path f m z z) (n : ℕ) :
    f ((step m)^[n] z) = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases h n with a|⟨j,hj,e⟩
    · exact a
    rw [e]; exact ih j hj

private theorem states {f : ℕ → Bool} {m : ℕ}
    (h : ∀ n : ℕ, f ((step m)^[n] (10^16%m)) = true)
    (k : ℕ) (hk : 4 ≤ k) : f (10^(2^k)%m) = true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices (step m)^[n] (10^16%m) = 10^(2^(4+n))%m by rw [← this]; exact h n
  clear h hk
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, pow_succ (2:ℕ), pow_mul, sq]
    exact (Nat.mul_mod _ _ _).symm
private theorem divisor {r : ℕ} (hr : r ∈ rs) : r ∣ 1575 := by
  have h : ∀ i ∈ rs, i ∣ 1575 := by decide
  exact h _ hr

private theorem hit_full {p b : ℕ} (h : hit p (b%(4*p)) = true) (hb : b%2=1) :
    J(p | b) = -1 := by
  rw [jacobiSym.mod_right' p (Nat.odd_iff.mpr hb)]
  apply hit_ok h
  rwa [Nat.mod_mod_of_dvd _ (show 2 ∣ 4*p from dvd_mul_of_dvd_left (by decide) _)]
private theorem times {k r : ℕ} (hk : 4 ≤ k) (hr : r ∣ 1575) :
    4 ∣ 10^(2^k*r) ∧ 5 ∣ 10^(2^k*r) ∧ 100 ≤ (10:ℕ)^(2^k*r) := by
  have hp := Nat.pos_of_dvd_of_pos hr (by decide)
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he : 2 ≤ 2^k*r := le_trans (by omega) (Nat.le_mul_of_pos_right _ hp)
  have hd := pow_dvd_pow 10 he
  exact ⟨dvd_trans (by decide) hd, dvd_trans (by decide) hd,
    Nat.pow_le_pow_right (by decide : 0 < 10) he⟩

private theorem flip {p : ℕ} {a : ℤ} (h : p%4=1) :
    J(-a | p) = J(a | p) := by
  rw [jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_mod_four, h]
  simp

private theorem linearQR {c d t D : ℕ} (ht : 4 ∣ t) (ho : D%2=1) (hlt : c < d*t)
    (hd : D ∣ d*t+c ∨ D ∣ d*t-c) (h : J(↑(c*c+d*d) | D) = -1) :
    J(D | t^2+1) = -1 := by
  have he : d^2*(t^2+1) ≡ c*c+d*d [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rcases hd with hd|hd
    · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hz
      linear_combination ((d : ZMod D)*(t : ZMod D)-(c : ZMod D))*hz
    · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub hlt.le, Nat.cast_mul] at hz
      linear_combination ((d : ZMod D)*(t : ZMod D)+(c : ZMod D))*hz
  have he' : J(↑(d^2*(t^2+1) : ℕ) | D) = J(↑(c*c+d*d) | D) := by
    apply jacobiSym.mod_left'
    unfold Nat.ModEq at he; rw [← Int.natCast_mod, ← Int.natCast_mod, he]
  have hm : (t^2+1)%4=1 := by
    have : 4 ∣ t^2 := dvd_pow ht (by decide)
    omega
  rw [h, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left] at he'
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr ho) hm]
  rcases jacobiSym.trichotomy (↑(t^2+1 : ℕ)) D with e|e|e
  · rw [e] at he'; norm_num at he'
  · rw [e] at he'; nlinarith [sq_nonneg J(↑d | D)]
  · exact e

private theorem linear_ok {c d i k : ℕ} (hk : 4 ≤ k)
    (hc : c%2=1) (hl : c < d*100)
    (cert : ∀ n : ℕ, lin c d i ((step (4*(c*c+d*d)))^[n] (10^16%(4*(c*c+d*d)))) = true) :
    ∃ r : ℕ, r ∣ 1575 ∧
      let t := (10:ℕ)^(2^k*r)
      J((if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t) | t^2+1) = -1 := by
  obtain ⟨r,hr,h⟩ := List.any_eq_true.mp (states cert k hk)
  refine ⟨r, divisor hr, ?_⟩
  let t := (10:ℕ)^(2^k*r)
  let m := 4*(c*c+d*d)
  have ht := times hk (divisor hr)
  have hd : c < d*t := lt_of_lt_of_le hl (Nat.mul_le_mul_left d ht.2.2)
  have hdiv : 4 ∣ d*t := dvd_mul_of_dvd_right ht.1 _
  have cm : c ≤ m := by unfold m; nlinarith
  have hm : t ≡ pm (10^(2^k)%m) r m [MOD m] := by
    unfold Nat.ModEq pm t
    rw [pow_mul, Nat.mod_mod, Nat.pow_mod]
  let D := if i*r%4=1 then d*t+c else d*t-c
  have ho : D%2=1 := by unfold D; split <;> omega
  have e : D ≡ d*pm (10^(2^k)%m) r m + (if i*r%4=1 then c else m-c) [MOD m] := by
    apply Nat.ModEq.trans _ ((hm.mul_left d).add (Nat.ModEq.refl _))
    unfold D
    split
    · exact Nat.ModEq.refl _
    · rw [show d*t+(m-c)=d*t-c+m by omega]
      unfold Nat.ModEq; rw [Nat.add_mod_right]
  have q : J(↑(c*c+d*d) | D) = -1 := by
    apply hit_full _ ho
    change hit _ (D%m) = true
    rw [show _ % m = _ % m from e]
    exact h
  have side : D ∣ d*t+c ∨ D ∣ d*t-c := by
    unfold D
    split
    · exact .inl dvd_rfl
    · exact .inr dvd_rfl
  have u := linearQR (t:=t) ht.1 ho hd side q
  change J((if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t) | t^2+1) = -1
  unfold D at u
  split_ifs at u ⊢
  · rw [Nat.cast_add, Nat.cast_mul, add_comm] at u; exact u
  · have m4 : (t^2+1)%4=1 := by
      have : 4 ∣ t^2 := dvd_pow ht.1 (by decide)
      omega
    rw [Nat.cast_sub hd.le, Nat.cast_mul] at u
    rw [← neg_sub, flip m4]
    exact u

private lemma oddr {r : ℕ} (hr : r ∣ 1575) : r%2 = 1 := by
  by_contra h
  have hd : 2 ∣ r := by omega
  exact (by decide : ¬2 ∣ (1575:ℕ)) (hd.trans hr)

private lemma power {M k r u : ℕ} (hr : r ∣ 1575) (hu : 1575 ∣ u)
    (w : ZMod M) (h : (10:ZMod M)^(2^k*r) = w) :
    (10:ZMod M)^(2^k*u) = w^(u/r) := by
  obtain ⟨y,rfl⟩ := hr.trans hu
  rw [← mul_assoc, pow_mul, h, Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hr (by decide))]

private theorem fourth {M k r u : ℕ} (hr : r ∣ 1575) (hu : 1575 ∣ u)
    {w : ZMod M} (h : (10:ZMod M)^(2^k*r) = w) (h2 : w^2 = -1) :
    (10:ZMod M)^(2^k*u) = w^((u%4)*r%4) := by
  have hr2 : r*r ≡ 1 [MOD 4] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    have := oddr hr
    rcases (by omega : r%4=1 ∨ r%4=3) with e|e <;> rw [e]
  have hy : (u%4)*r%4 = u/r%4 := by
    have hc := hr2.mul_right (u/r)
    rw [one_mul, mul_assoc, Nat.mul_div_cancel' (hr.trans hu), mul_comm] at hc
    exact (show u%4 * r ≡ u*r [MOD 4] from (Nat.mod_modEq _ _).mul_right _).trans hc
  have h4 : w^4 = 1 := by rw [show 4=2*2 by decide, pow_mul,h2,neg_one_sq]
  rw [power hr hu _ h, hy]
  conv_lhs => arg 2; rw [← Nat.mod_add_div (u/r) 4]
  rw [pow_add, pow_mul, h4, one_pow, mul_one]

private def re (n : ℕ) : ℤ := if n=0 then 1 else if n=2 then -1 else 0
private def im (n : ℕ) : ℤ := if n=1 then 1 else if n=3 then -1 else 0

private lemma parts {M : ℕ} (w : ZMod M) (h : w^2 = -1) (u r : ℕ) :
    w^((u%4)*r%4) = (re (u%4*(r%4)%4) : ZMod M) + (im (u%4*(r%4)%4) : ZMod M)*w := by
  rw [← Nat.mul_mod_mod (u%4) r 4]
  have hw : w^3 = -w := by rw [pow_succ,h,neg_one_mul]
  have ht := Nat.mod_lt (u%4*(r%4)) (by decide : 0<4)
  generalize u%4*(r%4)%4 = z at *
  interval_cases z <;> norm_num [re,im,h,hw]


private def good (i j c d a : ℕ) (g : ℤ) : Prop :=
  ∀ r ∈ [1,3], 1024 + 1000*re (i*r%4) + re (j*r%4) = g*c ∧
    1000*im (i*r%4) + im (j*r%4) = g*(if a*r%4=1 then (d:ℤ) else -(d:ℤ))

private instance (i j c d a : ℕ) (g : ℤ) : Decidable (good i j c d a g) := by
  unfold good; infer_instance

private theorem reject {k u v x c d i : ℕ} {g : ℤ} (hk : 4 ≤ k)
    (hu : 1575 ∣ u) (hv : 1575 ∣ v)
    (e : x^2 = 1024 + 1000*10^(2^k*u) + 10^(2^k*v))
    (hc : c%2=1) (hl : c < d*100)
    (cert : ∀ n : ℕ, lin c d i ((step (4*(c*c+d*d)))^[n] (10^16%(4*(c*c+d*d)))) = true)
    (hg : g=1 ∨ g=25) (par : good (u%4) (v%4) c d i g) : False := by
  obtain ⟨r,hr,h⟩ := linear_ok hk hc hl cert
  let t := (10:ℕ)^(2^k*r)
  let M := t^2+1
  let y : ℤ := if i*r%4=1 then (c:ℤ)+d*t else (c:ℤ)-d*t
  change J(y | M) = -1 at h
  have hh : (10:ZMod M)^(2^k*r) = t := by unfold t; push_cast; rfl
  have h2 : (t:ZMod M)^2 = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_self M)
  have hj : J(g*y | M) = -1 := by
    rcases hg with rfl|rfl
    · rwa [one_mul]
    · have h5 : 5 ∣ t^2 := dvd_pow (times hk hr).2.1 (by decide)
      have hm : M%5 = 1 := by unfold M; omega
      have cop : Int.gcd 5 M = 1 := by
        change Nat.gcd 5 M = 1
        rw [Nat.gcd_rec, hm]
        decide
      rw [show (25:ℤ)=5^2 by decide,jacobiSym.mul_left,jacobiSym.sq_one' cop,one_mul,h]
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨x,?_⟩
  have hx := congrArg (fun z : ℕ => (z : ZMod M)) e
  push_cast at hx
  rw [fourth hr hu hh h2, fourth hr hv hh h2, parts _ h2, parts _ h2] at hx
  have rr : r%4 ∈ [1,3] := by simp; have := oddr hr; omega
  obtain ⟨a,b⟩ := par _ rr
  rw [Nat.mul_mod_mod i r 4] at b
  have he : g*y = 1024 + 1000*(re (u%4*(r%4)%4)+im (u%4*(r%4)%4)*t) +
      (re (v%4*(r%4)%4)+im (v%4*(r%4)%4)*t) := by
    unfold y
    split_ifs at b ⊢ <;> linear_combination -a - (t:ℤ)*b
  rw [he, ← sq,hx]
  push_cast
  ring

private theorem lin41_1 : ∀ n : ℕ, lin 41 40 1 ((step 13124)^[n] (10^16%13124)) = true := by
  have start : Path (lin 41 40 1) 13124 7464 7056 := segment (n:=1) (by decide +kernel)
  have h : Path (lin 41 40 1) 13124 7056 7056 := segment (n:=1) (by decide +kernel)
  intro n
  rcases start n with a | ⟨j, _, e⟩
  · exact a
  · change lin 41 40 1 ((step 13124)^[n] 7464) = true
    rw [e]
    exact cycle h j

private theorem lin41_3 : ∀ n : ℕ, lin 41 40 3 ((step 13124)^[n] (10^16%13124)) = true := by
  have start : Path (lin 41 40 3) 13124 7464 7056 := segment (n:=1) (by decide +kernel)
  have h : Path (lin 41 40 3) 13124 7056 7056 := segment (n:=1) (by decide +kernel)
  intro n
  rcases start n with a | ⟨j, _, e⟩
  · exact a
  · change lin 41 40 3 ((step 13124)^[n] 7464) = true
    rw [e]
    exact cycle h j
/-- Each 7-bit field supplies a candidate divisor. The verifier checks
membership, both signs and the endpoint of every finite segment. -/
private def bitHit (i z r : ℕ) : Bool :=
  rs.contains r &&
  fast ((1000 * (z^r % 8186116) + (if i*r%4=1 then 1023 else 8185093)) % 8186116)

private theorem bitHit_ok {i z r : ℕ} (h : bitHit i z r = true) :
    lin 1023 1000 i z = true := by
  simp only [bitHit, Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  exact List.any_eq_true.mpr ⟨r,List.mem_of_elem_eq_true h₁,h₂⟩

private def bitscan (i w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,z,l => bitHit i z (l%128) && step 8186116 z == w
  | n+1,z,l => bitHit i z (l%128) && bitscan i w n (step 8186116 z) (l/128)

private theorem packed {i w n z l : ℕ} (h : bitscan i w n z l = true) :
    Path (lin 1023 1000 i) 8186116 z w := by
  apply segment (n:=n)
  induction n generalizing z l with
  | zero =>
    simp only [bitscan, Bool.and_eq_true] at h
    rw [scan, Bool.and_eq_true]
    exact ⟨bitHit_ok h.1,h.2⟩
  | succ n ih =>
    simp only [bitscan,Bool.and_eq_true] at h
    rw [scan, Bool.and_eq_true]
    exact ⟨bitHit_ok h.1, ih h.2⟩

set_option maxHeartbeats 1800000 in
private theorem seg1_0 : Path (lin 1023 1000 1) 8186116 4403476 3334504 :=
  packed (l:=1119727065563517570752873932486128677776867772407118555508908749485758755265697856797199453334389123) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_1 : Path (lin 1023 1000 1) 8186116 3334504 4487500 :=
  packed (l:=1102239722753821533785823386216740890024947970401852193055174187878686692473723519244938923074404739) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_2 : Path (lin 1023 1000 1) 8186116 4487500 6048168 :=
  packed (l:=7681076672713779371950871341717772319505273463178145376601869510790726762199059848764332943433810049) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_3 : Path (lin 1023 1000 1) 8186116 6048168 3781076 :=
  packed (l:=3306708706104870114024100385662479828465478569943410961333485052549160225817601450062764811464229249) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_4 : Path (lin 1023 1000 1) 8186116 3781076 4555964 :=
  packed (l:=3306709830421903853751830362363886850686803594300183188497498800835944266049685169089007438664843649) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_5 : Path (lin 1023 1000 1) 8186116 4555964 6270676 :=
  packed (l:=1136546920444832117162937881811775240623759312179946572468382423247227249582675823026410787379888259) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_6 : Path (lin 1023 1000 1) 8186116 6270676 3858876 :=
  packed (l:=3289623938577439963227668631427577402478832659736718612799784468452948149097592955061861246715314305) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_7 : Path (lin 1023 1000 1) 8186116 3858876 6569428 :=
  packed (l:=3289620817838324218557855951874427574461885135352404473805305359398821975731933989317529787091140741) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_8 : Path (lin 1023 1000 1) 8186116 6569428 910256 :=
  packed (l:=1102637083287664805093968643083594592814612335039490838222887018001828405201623020016845922133627269) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_9 : Path (lin 1023 1000 1) 8186116 910256 6809052 :=
  packed (l:=1119327610893052679545465797038127186659584929491892765139334865915994800370934895850054452949074049) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_10 : Path (lin 1023 1000 1) 8186116 6809052 6066840 :=
  packed (l:=1102370093118996865810283101169239455971161691782497571281717350292933439245971882682182498179399809) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_11 : Path (lin 1023 1000 1) 8186116 6066840 3018636 :=
  packed (l:=1119457981258694282934427722055787509970635033466302114423156876925613410142162985452159219582124933) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_12 : Path (lin 1023 1000 1) 8186116 3018636 2316880 :=
  packed (l:=5493826974533238229967937840080912270577253743271638435394937685668323132249442833439477349008556929) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_13 : Path (lin 1023 1000 1) 8186116 2316880 474576 :=
  packed (l:=1136553210875075128813220709226199844128902511292941918876771869295853179230431112661671164128608385) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_14 : Path (lin 1023 1000 1) 8186116 474576 3420084 :=
  packed (l:=1136546928657118790322294097435092180194404282585198759187328013462597615219652674134578475336548995) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_15 : Path (lin 1023 1000 1) 8186116 3420084 620840 :=
  packed (l:=3306575215001107442327399492020203431961463998941633362501611621911373612212942998435080217615679617) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_16 : Path (lin 1023 1000 1) 8186116 620840 1223012 :=
  packed (l:=7681078742535292803990698239533385056619723137186942547313054368416050786854843845695090072271995009) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_17 : Path (lin 1023 1000 1) 8186116 1223012 6191320 :=
  packed (l:=16447167459922383831395889087865014210169986018693047083172345255038416681980189699544681718757769857) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_18 : Path (lin 1023 1000 1) 8186116 6191320 1389504 :=
  packed (l:=7681343662883449697787824002273597163046751806225437171877064185615810258593293970732373080623072129) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_19 : Path (lin 1023 1000 1) 8186116 1389504 7632176 :=
  packed (l:=1102237628680340599170786841461569789755682781978476199789954260200812209843458624721862173279666817) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_20 : Path (lin 1023 1000 1) 8186116 7632176 3868212 :=
  packed (l:=3289488353526516429550915095642266171346717593727987525852893934638424924645310355919619402217374085) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_21 : Path (lin 1023 1000 1) 8186116 3868212 2192400 :=
  packed (l:=1170855169247874538310556960888741026551432232240312835558948525054872290904191263231028217803456897) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_22 : Path (lin 1023 1000 1) 8186116 2192400 6298684 :=
  packed (l:=1119592523411850014562513416302330853245663787491626402094719936997914446883328134488652311972298881) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_23 : Path (lin 1023 1000 1) 8186116 6298684 3899332 :=
  packed (l:=9851242630096683725902397579200568624978520401774251216179000353375396627576805600274746977426653317) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_24 : Path (lin 1023 1000 1) 8186116 3899332 5786760 :=
  packed (l:=5477138533109305026915176727228768472786965676325791369594894700956741331846901237513114728636924545) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_25 : Path (lin 1023 1000 1) 8186116 5786760 420116 :=
  packed (l:=3340752042585581555056332843869368450696506132316131887908889619788870253696812614742227909678777219) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_26 : Path (lin 1023 1000 1) 8186116 420116 7425228 :=
  packed (l:=5545092757531977232956910894534834762810172723700030480128314521412055849374027328584758599052476807) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_27 : Path (lin 1023 1000 1) 8186116 7425228 4003584 :=
  packed (l:=3289892012575586932733599303032370533982331541449612571486346325499016943581237574827045972688814209) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_28 : Path (lin 1023 1000 1) 8186116 4003584 1515540 :=
  packed (l:=5477006101260761016526468997444697764379335626610649967713295544329240287019427134113557711549612163) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_29 : Path (lin 1023 1000 1) 8186116 1515540 1030068 :=
  packed (l:=1120261143803439528179378965598829828423479992065807275419055634025555667927243480943806825520710023) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_30 : Path (lin 1023 1000 1) 8186116 1030068 558600 :=
  packed (l:=1102370084907184142681662619567257727450173202079449180792112793440656451291076081760341991501119617) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_31 : Path (lin 1023 1000 1) 8186116 558600 1026956 :=
  packed (l:=3306709757088119244449193245720213301961472960060464054235021772719616200089689642259186020081778819) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_32 : Path (lin 1023 1000 1) 8186116 1026956 5934580 :=
  packed (l:=1170590256919544414293641029933052095115880686463165190005324599839460832777892356978678181983699843) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_33 : Path (lin 1023 1000 1) 8186116 5934580 3611472 :=
  packed (l:=1102236585781585830732974228757709900728048732378960789612577900063373629174125250225187996555067777) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_34 : Path (lin 1023 1000 1) 8186116 3611472 4261880 :=
  packed (l:=1102640236618353753967082477155231056411398810936129737639245560209832860145941213922495877393465985) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_35 : Path (lin 1023 1000 1) 8186116 4261880 3292492 :=
  packed (l:=1102503600393698610707323896008691529398634250457524602288546993176706770070363924588136557552091265) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_36 : Path (lin 1023 1000 1) 8186116 3292492 2747892 :=
  packed (l:=7664122267531670678275204148314404615148371442979004751111247849069445027686161440870826310251856259) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_37 : Path (lin 1023 1000 1) 8186116 2747892 4968304 :=
  packed (l:=3289488369886461584368387983212823278707414084123608939749142878454369081697169716288799360732381313) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_38 : Path (lin 1023 1000 1) 8186116 4968304 6763928 :=
  packed (l:=5476738043432092294861530454756652219443157010189759620500660819802255074080093568499500383473844353) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_39 : Path (lin 1023 1000 1) 8186116 6763928 1361496 :=
  packed (l:=1119457997491328575043005954233805596411933611489987060575363460329496387292195199156222546302485123) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_40 : Path (lin 1023 1000 1) 8186116 1361496 2628080 :=
  packed (l:=3289488353527013722675838360473296052781922281702723000623863055570326973833195264844352238701797251) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_41 : Path (lin 1023 1000 1) 8186116 2628080 35784 :=
  packed (l:=1102236585719412685621287245451638193088030735688673359713075447554041479766026198243290612488028291) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_42 : Path (lin 1023 1000 1) 8186116 35784 2721440 :=
  packed (l:=1119591488597088308471274731989693142426326967500799461489719979468655676199631339450583761190732677) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_43 : Path (lin 1023 1000 1) 8186116 2721440 4896728 :=
  packed (l:=1102373213921746794373375901779873616167862178292690451532865930625839832360457690673759725010567553) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_44 : Path (lin 1023 1000 1) 8186116 4896728 3571016 :=
  packed (l:=1103172123008058643982070869214578094167793765294508520808708360857497670941228354879501276085993605) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_45 : Path (lin 1023 1000 1) 8186116 3571016 5806988 :=
  packed (l:=1136413421255078985116636085620395336626895166802432367298189822146284931051010945596558548897121155) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_46 : Path (lin 1023 1000 1) 8186116 5806988 270740 :=
  packed (l:=1119457981195032992746771532670806167844349604026295052146663038594650442334024520712793134026736001) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_47 : Path (lin 1023 1000 1) 8186116 270740 2668536 :=
  packed (l:=1119325557560780764182162912778073719686441820909391444867262116269542198520783341854011600293478785) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_48 : Path (lin 1023 1000 1) 8186116 2668536 6686128 :=
  packed (l:=1102237636827998777049703823341687113059978428402705208025483435662804279357777706856205117017900161) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_49 : Path (lin 1023 1000 1) 8186116 6686128 6673680 :=
  packed (l:=7681610669409094423944104978208791816637119415027643802387812338712253727989701504243470515440828801) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_50 : Path (lin 1023 1000 1) 8186116 6673680 7988500 :=
  packed (l:=9885682275868347725274704248906298843541123124908875229562663494475428205627322546117337282139701379) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_51 : Path (lin 1023 1000 1) 8186116 7988500 984944 :=
  packed (l:=1102236593865575220701016211590321444365361675834380012632717353682922875228849621309456813565985409) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_52 : Path (lin 1023 1000 1) 8186116 984944 8058520 :=
  packed (l:=1102503584096913749271426152237677783964587040020285788394020019807753973088157231043912128369017219) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_53 : Path (lin 1023 1000 1) 8186116 8058520 3543008 :=
  packed (l:=3306710791966542058128667785898689720220287426232418431213243360162778591917683423275267467876778121) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_54 : Path (lin 1023 1000 1) 8186116 3543008 4663328 :=
  packed (l:=3289487310501433849333038758874023647395939139871464504871665052957302246479168064461590045663576449) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_55 : Path (lin 1023 1000 1) 8186116 4663328 8016508 :=
  packed (l:=1119591480384789766344885266170825057557072872910525061016298912895919408341325153499845658673234049) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_56 : Path (lin 1023 1000 1) 8186116 8016508 3784188 :=
  packed (l:=1119459024347935567640869446311241327821022098249247097146120235388154729225076044176038871110303873) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_57 : Path (lin 1023 1000 1) 8186116 3784188 116696 :=
  packed (l:=9851376112991625110437517369033123291811565596095644607488666225717454938079724379585812681271034497) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_58 : Path (lin 1023 1000 1) 8186116 116696 567936 :=
  packed (l:=9851510655142305821182947150133741107475656133051922424271283803423291632678559549221437790079697025) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_59 : Path (lin 1023 1000 1) 8186116 567936 6533640 :=
  packed (l:=1102373213794443579969161339099190412670706998594902099937638031074473312519014923146095240859926657) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_60 : Path (lin 1023 1000 1) 8186116 6533640 5698068 :=
  packed (l:=3289487343157165575188416588336779139729079614250839958894882570049657666095455687877930215322699651) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_61 : Path (lin 1023 1000 1) 8186116 5698068 48232 :=
  packed (l:=1102638151330581228666752518008661097136505049108371556864792884542248016127166449383146360582193283) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_62 : Path (lin 1023 1000 1) 8186116 48232 2853700 :=
  packed (l:=1119457981194535669506555080218452229680671747118871644274718747277917264052324116058675048253309057) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_63 : Path (lin 1023 1000 1) 8186116 2853700 533704 :=
  packed (l:=9885415277424702974720416089309777914393434392687406583426686578524314951949566520071993339896971651) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_64 : Path (lin 1023 1000 1) 8186116 533704 160264 :=
  packed (l:=5476889273047130125319442050646223417352114150782937307106832988819412698544499716766973249137525379) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_65 : Path (lin 1023 1000 1) 8186116 160264 4920068 :=
  packed (l:=5476740129356430882920000475651422546437882260226144648159852042504031276472013837081388259091694467) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_66 : Path (lin 1023 1000 1) 8186116 4920068 3185128 :=
  packed (l:=7663989803093033716196397332332891836321526554353462890248042166086773047809591802059932631121838213) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_67 : Path (lin 1023 1000 1) 8186116 3185128 6309576 :=
  packed (l:=5545492203991655009972317103361837196469262416653939626627186469275531080829930282869418561607058305) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_68 : Path (lin 1023 1000 1) 8186116 6309576 871356 :=
  packed (l:=3323664170483020009686822196940431879057265083219962223407403219018636301093097503970644971801821825) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_69 : Path (lin 1023 1000 1) 8186116 871356 3734396 :=
  packed (l:=1102238696087196053660368581895363877524746629267716308242913507477477014488319500088524953908002945) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_70 : Path (lin 1023 1000 1) 8186116 3734396 1955888 :=
  packed (l:=5494092929951800490887126142008223195688146008215047615712607192017255848347449700691649393774903427) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_71 : Path (lin 1023 1000 1) 8186116 1955888 4369244 :=
  packed (l:=5493825939718958366950447906655020304571083214253666460443627348832799192665440037995828949414854785) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_72 : Path (lin 1023 1000 1) 8186116 4369244 4727124 :=
  packed (l:=1102237628680367736543903046017568207887249874124271926337282690194189847561490017861979145100148867) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_73 : Path (lin 1023 1000 1) 8186116 4727124 3998916 :=
  packed (l:=5476871534538341611916341538648695266066861852040612354671573060624328446380028027777906779342553475) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_74 : Path (lin 1023 1000 1) 8186116 3998916 4305448 :=
  packed (l:=5477138557933687870685034051149146073574309845646107992749062712517391334537664492703780084291485829) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_75 : Path (lin 1023 1000 1) 8186116 4305448 676856 :=
  packed (l:=1119591496681567069112192356164676137512355961805353313583869555650955005791235191298213448089944197) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_76 : Path (lin 1023 1000 1) 8186116 676856 1857860 :=
  packed (l:=1102236602013715027980932832438997368941915537108869927346621775401597392667768876071762394139902595) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_77 : Path (lin 1023 1000 1) 8186116 1857860 2901936 :=
  packed (l:=1136682587040354511468450885929659138922840407170219207665456715799188618926202666101306886614729091) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_78 : Path (lin 1023 1000 1) 8186116 2901936 7294524 :=
  packed (l:=3324198159220673726799727339721789436958888721943014917789963153988634544833099352064015957353382277) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_79 : Path (lin 1023 1000 1) 8186116 7294524 1307036 :=
  packed (l:=1102238679981390782615506000057562860582420123251398583637260493600321627061755052647125491285803395) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_80 : Path (lin 1023 1000 1) 8186116 1307036 1429960 :=
  packed (l:=1102236585717427217317998383151539738819660908536126285122150501096089351193505296497096705970290817) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_81 : Path (lin 1023 1000 1) 8186116 1429960 3331392 :=
  packed (l:=3323664162398032269797950683143254121241797768541462181466084085814888100146776916994021732758471297) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_82 : Path (lin 1023 1000 1) 8186116 3331392 3592800 :=
  packed (l:=3289487326860380441276117886274003584232408390902202324704133959748322724129834204636369793614659719) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_83 : Path (lin 1023 1000 1) 8186116 3592800 543040 :=
  packed (l:=1102370084907176280943475034417524467214103644646606501627031734598162421458156944445195243959107715) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_84 : Path (lin 1023 1000 1) 8186116 543040 658184 :=
  packed (l:=3306575223085085024740870090271489346630431687721044032206308599105114656304767657141473084843278721) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_85 : Path (lin 1023 1000 1) 8186116 658184 3564792 :=
  packed (l:=1102236602014208466590984763959143417467257876120731852808200906668024219608609548799565510360449409) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_86 : Path (lin 1023 1000 1) 8186116 3564792 1554440 :=
  packed (l:=1102637083350813200106409660697731342451462757504430378462603779893099568394401666616883608830362761) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_87 : Path (lin 1023 1000 1) 8186116 1554440 7510808 :=
  packed (l:=3289620809690180313219897358945861791787103548520116014916467997292327057959085245097594063167832455) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_88 : Path (lin 1023 1000 1) 8186116 7510808 7333424 :=
  packed (l:=3289620809881653644575449442409137261662776005561685275881574506800925555772879016203201400363041409) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_89 : Path (lin 1023 1000 1) 8186116 7333424 483912 :=
  packed (l:=3289620818475403055552336814642622118931426573625544538760829511670440597490908257685961949409460609) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_90 : Path (lin 1023 1000 1) 8186116 483912 5455332 :=
  packed (l:=5510916956745445278798978482531187281921720711911716545095644628446267756028511003972245555005964419) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_91 : Path (lin 1023 1000 1) 8186116 5455332 7182492 :=
  packed (l:=7664930555131613777106537342453866364140625248490908503930820685198824118645977682612242099245957249) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_92 : Path (lin 1023 1000 1) 8186116 7182492 6907080 :=
  packed (l:=1102236594311196054737547186054891935223892110308873696864458140288844744928147549664241836693144451) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_93 : Path (lin 1023 1000 1) 8186116 6907080 1604232 :=
  packed (l:=1136412386440301798860753765258417515651419632748893869302438290746756527505409859332402051696083079) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_94 : Path (lin 1023 1000 1) 8186116 1604232 3152452 :=
  packed (l:=3289621852654092257248606985255056377316995899531430239276535630973809685249191831028306901496643713) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_95 : Path (lin 1023 1000 1) 8186116 3152452 1345936 :=
  packed (l:=3306709757151768756736212133493089313000203083460509832791643337122450449528877195959910263175594113) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_96 : Path (lin 1023 1000 1) 8186116 1345936 5478672 :=
  packed (l:=7732607343595418341485426380201703314250274956730098996365552804701054983811345186090458058724491393) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_97 : Path (lin 1023 1000 1) 8186116 5478672 6164868 :=
  packed (l:=1102370084907665742680764361512188198889208437157588890590456035227548931010744754702274084147904897) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_98 : Path (lin 1023 1000 1) 8186116 6164868 3510332 :=
  packed (l:=1119757319558181232062218712711207636831909210971165340844489604054459376032407359363135696757966721) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_99 : Path (lin 1023 1000 1) 8186116 3510332 1143656 :=
  packed (l:=7732481153291751111227170637564455806494606435900426689887996569242919746486266550714205480188658049) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_100 : Path (lin 1023 1000 1) 8186116 1143656 121364 :=
  packed (l:=1102236593866561884493141197578972739451441572600349747951065626062006706066504455817782279222083715) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_101 : Path (lin 1023 1000 1) 8186116 121364 1635352 :=
  packed (l:=1119325541454474375386715995157727114045818960336371422023987321080243439225279668018973459569721985) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_102 : Path (lin 1023 1000 1) 8186116 1635352 6914860 :=
  packed (l:=3306842343686240280432685488699412268715571675256443297034263886745165217126614997748602759370784897) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_103 : Path (lin 1023 1000 1) 8186116 6914860 5106788 :=
  packed (l:=9851239484849471030168680835542076785218520959971458204108550017009795019744427394728679951969599619) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_104 : Path (lin 1023 1000 1) 8186116 5106788 7593276 :=
  packed (l:=3289494611428346561919267762613759689127699341128786476532119655436445564718218262343030489294585985) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_105 : Path (lin 1023 1000 1) 8186116 7593276 1750496 :=
  packed (l:=1102238679791409724511226408698862580594716525813724815905247990341240405251831065929901475236954241) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_106 : Path (lin 1023 1000 1) 8186116 1750496 7366100 :=
  packed (l:=5493828025708955248105514267554877822987260481857679461267365143513827496181189397984587498622435461) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_107 : Path (lin 1023 1000 1) 8186116 7366100 1976116 :=
  packed (l:=1102373295403679285171602382987390274191009046796464728630666254881881379142885225292234714530234499) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_108 : Path (lin 1023 1000 1) 8186116 1976116 158708 :=
  packed (l:=1102505670023245242662677945218128910503912367962186305362550365090957251528323907551700049301913731) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_109 : Path (lin 1023 1000 1) 8186116 158708 7812672 :=
  packed (l:=3306709749004126059972462025629277659300535685088547709674620113180774562222058375675916997118443649) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_110 : Path (lin 1023 1000 1) 8186116 7812672 7419004 :=
  packed (l:=3306575239509686085156881125549994227033053466756044043328441519102348669414617139717280528326476163) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_111 : Path (lin 1023 1000 1) 8186116 7419004 1406620 :=
  packed (l:=1120261062257845777303087400736712794937482954488547313704405558513681522725363755479500210198135173) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_112 : Path (lin 1023 1000 1) 8186116 1406620 672188 :=
  packed (l:=3323665189063678616105621565996431743139695141649263954738537314134425217192562454570103310875902081) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_113 : Path (lin 1023 1000 1) 8186116 672188 1531100 :=
  packed (l:=7663988768278757707923264066935464973231052721727333481254195100818789693225680300001138831062483073) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_114 : Path (lin 1023 1000 1) 8186116 1531100 5514460 :=
  packed (l:=1136414488661429679355180050428326488618594406634916194760302276392120364632660082173008006560664195) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_115 : Path (lin 1023 1000 1) 8186116 5514460 4881168 :=
  packed (l:=3306577300860790126202614759514381908154668132064220280762751724588132341352176792159506091657448577) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_116 : Path (lin 1023 1000 1) 8186116 4881168 6777932 :=
  packed (l:=7663988760066462990424389023060884439017632562805935666344151064686876999158541786676236223013535875) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_117 : Path (lin 1023 1000 1) 8186116 6777932 7166932 :=
  packed (l:=16412991675558455873087881850744005702672928349354604635153067308362945288708651780499737141879816323) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_118 : Path (lin 1023 1000 1) 8186116 7166932 5141020 :=
  packed (l:=3289487310501433788637619054197034464319412697417979942523018894830970541327770578923618556834988417) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_119 : Path (lin 1023 1000 1) 8186116 5141020 907144 :=
  packed (l:=5476739078246368302899388667074685322718544405815307654117944649105421455430310497703400858393297281) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_120 : Path (lin 1023 1000 1) 8186116 907144 709532 :=
  packed (l:=1119457989408337928658993941416063039751855216462038721137614511093005423773374383016848906101211265) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_121 : Path (lin 1023 1000 1) 8186116 709532 6015492 :=
  packed (l:=3289620817901981593294431465166278569352298573898608644936902482853887835153217367734079170205991553) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_122 : Path (lin 1023 1000 1) 8186116 6015492 144704 :=
  packed (l:=5493826974597392988171365564070886595336948346443937224070218036394538106452388487389188258093154433) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_123 : Path (lin 1023 1000 1) 8186116 144704 6082400 :=
  packed (l:=1153501325881065486917255585389453955751199665547119408615139035262947408305324744676625121863024771) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_124 : Path (lin 1023 1000 1) 8186116 6082400 4165408 :=
  packed (l:=7664255791038524840439586884354549807791587837215450121467851378713247047598343612299800866363294085) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_125 : Path (lin 1023 1000 1) 8186116 4165408 6323580 :=
  packed (l:=1102504627250309337103577760029606217084134386778763001882777365761442349641690056726442816284148097) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_126 : Path (lin 1023 1000 1) 8186116 6323580 4350572 :=
  packed (l:=1102236593929228496903426705309839862413681304834645482773210901753691713038806432944224259060810113) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_127 : Path (lin 1023 1000 1) 8186116 4350572 3424752 :=
  packed (l:=3289487343093010968754129486550682218024624696169089478930537042713473065012724451981731434776805761) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_128 : Path (lin 1023 1000 1) 8186116 3424752 7319420 :=
  packed (l:=1102371152314019988355246536142290492527131692801196271686688749402759335032204979443572617555034503) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_129 : Path (lin 1023 1000 1) 8186116 7319420 622396 :=
  packed (l:=1102371136017732207798269653927486418631321442762134937790608687952700488820789823615764695265362565) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg1_130 : Path (lin 1023 1000 1) 8186116 622396 4403476 :=
  packed (l:=3306576266046518031968853514835305844311218572587207039831839115305084178760388377261521362271355009) (n:=47) (by decide +kernel)

private theorem lin1023_1 : ∀ n : ℕ, lin 1023 1000 1 ((step 8186116)^[n] (10^16%8186116)) = true := by
  exact cycle (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg1_0 seg1_1) (Path.join seg1_2 seg1_3)) (Path.join (Path.join seg1_4 seg1_5) (Path.join seg1_6 seg1_7))) (Path.join (Path.join (Path.join seg1_8 seg1_9) (Path.join seg1_10 seg1_11)) (Path.join (Path.join seg1_12 seg1_13) (Path.join seg1_14 seg1_15)))) (Path.join (Path.join (Path.join (Path.join seg1_16 seg1_17) (Path.join seg1_18 seg1_19)) (Path.join (Path.join seg1_20 seg1_21) (Path.join seg1_22 seg1_23))) (Path.join (Path.join (Path.join seg1_24 seg1_25) (Path.join seg1_26 seg1_27)) (Path.join (Path.join seg1_28 seg1_29) (Path.join seg1_30 seg1_31))))) (Path.join (Path.join (Path.join (Path.join (Path.join seg1_32 seg1_33) (Path.join seg1_34 seg1_35)) (Path.join (Path.join seg1_36 seg1_37) (Path.join seg1_38 seg1_39))) (Path.join (Path.join (Path.join seg1_40 seg1_41) (Path.join seg1_42 seg1_43)) (Path.join (Path.join seg1_44 seg1_45) (Path.join seg1_46 seg1_47)))) (Path.join (Path.join (Path.join (Path.join seg1_48 seg1_49) (Path.join seg1_50 seg1_51)) (Path.join (Path.join seg1_52 seg1_53) (Path.join seg1_54 seg1_55))) (Path.join (Path.join (Path.join seg1_56 seg1_57) (Path.join seg1_58 seg1_59)) (Path.join (Path.join seg1_60 seg1_61) (Path.join seg1_62 (Path.join seg1_63 seg1_64))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg1_65 seg1_66) (Path.join seg1_67 seg1_68)) (Path.join (Path.join seg1_69 seg1_70) (Path.join seg1_71 seg1_72))) (Path.join (Path.join (Path.join seg1_73 seg1_74) (Path.join seg1_75 seg1_76)) (Path.join (Path.join seg1_77 seg1_78) (Path.join seg1_79 seg1_80)))) (Path.join (Path.join (Path.join (Path.join seg1_81 seg1_82) (Path.join seg1_83 seg1_84)) (Path.join (Path.join seg1_85 seg1_86) (Path.join seg1_87 seg1_88))) (Path.join (Path.join (Path.join seg1_89 seg1_90) (Path.join seg1_91 seg1_92)) (Path.join (Path.join seg1_93 seg1_94) (Path.join seg1_95 (Path.join seg1_96 seg1_97)))))) (Path.join (Path.join (Path.join (Path.join (Path.join seg1_98 seg1_99) (Path.join seg1_100 seg1_101)) (Path.join (Path.join seg1_102 seg1_103) (Path.join seg1_104 seg1_105))) (Path.join (Path.join (Path.join seg1_106 seg1_107) (Path.join seg1_108 seg1_109)) (Path.join (Path.join seg1_110 seg1_111) (Path.join seg1_112 seg1_113)))) (Path.join (Path.join (Path.join (Path.join seg1_114 seg1_115) (Path.join seg1_116 seg1_117)) (Path.join (Path.join seg1_118 seg1_119) (Path.join seg1_120 seg1_121))) (Path.join (Path.join (Path.join seg1_122 seg1_123) (Path.join seg1_124 seg1_125)) (Path.join (Path.join seg1_126 seg1_127) (Path.join seg1_128 (Path.join seg1_129 seg1_130))))))))
set_option maxHeartbeats 1800000 in
private theorem seg3_0 : Path (lin 1023 1000 3) 8186116 4403476 3334504 :=
  packed (l:=1102374509795411906811141786380489994001871850019907535134521456812546202158184126089577655173136513) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_1 : Path (lin 1023 1000 3) 8186116 3334504 4487500 :=
  packed (l:=1170590256791747792824830283735763229001149013306116448986253208315111406106618311203873369855377539) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_2 : Path (lin 1023 1000 3) 8186116 4487500 6048168 :=
  packed (l:=3306708738698440412202899006439058291750339156272394218976668085310657416217901371572160988478324865) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_3 : Path (lin 1023 1000 3) 8186116 6048168 3781076 :=
  packed (l:=7698298051830938723283221936973716321298112097893488621144994977965047245975756077452216572133392519) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_4 : Path (lin 1023 1000 3) 8186116 3781076 4555964 :=
  packed (l:=1102637083286662388660610791941430148165023975984718868446258215426825668986690920531287234339422593) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_5 : Path (lin 1023 1000 3) 8186116 4555964 6270676 :=
  packed (l:=7698434696331546019488700989948417267305229324959916890376114372104216523435773354189981336360468609) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_6 : Path (lin 1023 1000 3) 8186116 6270676 3858876 :=
  packed (l:=3289887816217814332792468901289381689892243517767467498381529322013666662938145183156650567488651395) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_7 : Path (lin 1023 1000 3) 8186116 3858876 6569428 :=
  packed (l:=1119324482259925203580195635887871789995244597043250343213655196450329450213194987760837204184679047) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_8 : Path (lin 1023 1000 3) 8186116 6569428 910256 :=
  packed (l:=1119592547791637449927299450291407118963988687061572227735467467428978667903525469484310585485049987) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_9 : Path (lin 1023 1000 3) 8186116 910256 6809052 :=
  packed (l:=1102771633587965879893282985513466751411220363964793602360020060287227860218538791191136306492096899) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_10 : Path (lin 1023 1000 3) 8186116 6809052 6066840 :=
  packed (l:=3323798688189754671406171262681429998820081994718649588169304758554079054304978631576273784213128069) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_11 : Path (lin 1023 1000 3) 8186116 6066840 3018636 :=
  packed (l:=1119591480448435454474939834610860972251612272813532877833267850323752903522109488719292498616271493) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_12 : Path (lin 1023 1000 3) 8186116 3018636 2316880 :=
  packed (l:=3289888851032090310238939828269490831610177280943959829553830808492193878133943872451720729694683265) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_13 : Path (lin 1023 1000 3) 8186116 2316880 474576 :=
  packed (l:=1102370093055813533350891602649045474655013200198055413120836419475895075031015342086373425184653697) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_14 : Path (lin 1023 1000 3) 8186116 474576 3420084 :=
  packed (l:=3323665205296810259438961873573328196603525563865404064277613961188361562233314145385919073759576199) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_15 : Path (lin 1023 1000 3) 8186116 3420084 620840 :=
  packed (l:=1307696010649436277659972344050240507272209892160196816245308877606691518799910289440816533266808961) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_16 : Path (lin 1023 1000 3) 8186116 620840 1223012 :=
  packed (l:=1102370101205445523062119057367741094935836996836491902633181966591807931853728525095417172834927233) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_17 : Path (lin 1023 1000 3) 8186116 1223012 6191320 :=
  packed (l:=1136412386504957765404822292692960820070601499687647502723238857664556839291343696488587227700413061) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_18 : Path (lin 1023 1000 3) 8186116 6191320 1389504 :=
  packed (l:=1136545877481906835740656604244759103346282135785278090738155506464337636998521561336079284019675521) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_19 : Path (lin 1023 1000 3) 8186116 1389504 7632176 :=
  packed (l:=7698164552642685666466517522198295183838744992914598370912521252680494782498101123932880084052000901) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_20 : Path (lin 1023 1000 3) 8186116 7632176 3868212 :=
  packed (l:=1102236585909390161929855151917486113141736220978767285182545828279271572972372362562280421484150917) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_21 : Path (lin 1023 1000 3) 8186116 3868212 2192400 :=
  packed (l:=5493825939719455689947616651617316765632832520459947138549099856665801860234603096914694551258579073) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_22 : Path (lin 1023 1000 3) 8186116 2192400 6298684 :=
  packed (l:=1102771625440828277515781491610052313098171369845337178829094764389139629400646664458180556564218245) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_23 : Path (lin 1023 1000 3) 8186116 6298684 3899332 :=
  packed (l:=1102238679855059024554066951646980648934769956301094323408557431143585870110234805433064454082282369) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_24 : Path (lin 1023 1000 3) 8186116 3899332 5786760 :=
  packed (l:=5476871534537350881135478118293392987388208757668670614768661717764814621258360783299051836076475265) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_25 : Path (lin 1023 1000 3) 8186116 5786760 420116 :=
  packed (l:=1102504635207477264676581364202872731035956718303217079385424957832348119579834511672066981729681545) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_26 : Path (lin 1023 1000 3) 8186116 420116 7425228 :=
  packed (l:=7715254534854395360997387714293692932272623871401105915197469321939222937562702720828081028326244739) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_27 : Path (lin 1023 1000 3) 8186116 7425228 4003584 :=
  packed (l:=1136412378356320391812198384895291588032472263668684558769891056857856474565303044498610977828290945) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_28 : Path (lin 1023 1000 3) 8186116 4003584 1515540 :=
  packed (l:=1119334911628993425627002189004740811097513142398943228682949175899605725397395010737909320558592133) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_29 : Path (lin 1023 1000 3) 8186116 1515540 1030068 :=
  packed (l:=1102503584097418539641419492633264469702704333716150431359192939308908262320108177854616121825575043) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_30 : Path (lin 1023 1000 3) 8186116 1030068 558600 :=
  packed (l:=3323930117750955512769824763782383924028470555679961143727889261420430674133753286975397657411862657) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_31 : Path (lin 1023 1000 3) 8186116 558600 1026956 :=
  packed (l:=1103572620704612418121450308981168591329826792349139284623422597322586992330211436290914874357203841) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_32 : Path (lin 1023 1000 3) 8186116 1026956 5934580 :=
  packed (l:=1136412402736593555345586047692585669758163418889992043398648008202062806565174533204581907028787329) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_33 : Path (lin 1023 1000 3) 8186116 5934580 3611472 :=
  packed (l:=1136415507244069563789482732274441200078728505309224877761380912021870140351856920069331767198237059) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_34 : Path (lin 1023 1000 3) 8186116 3611472 4261880 :=
  packed (l:=3306576249813879855698923870754332166536732997035652556808391390729170634096822077810605921994326153) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_35 : Path (lin 1023 1000 3) 8186116 4261880 3292492 :=
  packed (l:=1119591505083843148490856149595114621754672134985528523160923865723208967664844346023123081375006849) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_36 : Path (lin 1023 1000 3) 8186116 3292492 2747892 :=
  packed (l:=3306575206983748195688230639179667327874810558350736132812381333241152198668811685631758204336620175) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_37 : Path (lin 1023 1000 3) 8186116 2747892 4968304 :=
  packed (l:=1102237644976131025900010415655377173852418184672283876837231860675874674201363080308326177469251971) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_38 : Path (lin 1023 1000 3) 8186116 4968304 6763928 :=
  packed (l:=1119457981194539555318638403217654131225416080180121725960748470746795515789269731152311417955172993) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_39 : Path (lin 1023 1000 3) 8186116 6763928 1361496 :=
  packed (l:=9868460880326583367000298282683364107336687264461704098982557946605700714364233153099384068608410241) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_40 : Path (lin 1023 1000 3) 8186116 1361496 2628080 :=
  packed (l:=1170989711529347405014785099399223113809780735561070761805534220597184136574174536045808721158291841) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_41 : Path (lin 1023 1000 3) 8186116 2628080 35784 :=
  packed (l:=1119328662004109936394937041993128061342361791578821250517694113306463722248818101215897552060268931) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_42 : Path (lin 1023 1000 3) 8186116 35784 2721440 :=
  packed (l:=3306709749131934246634808865427791093024543602369331761288438580662466642966207302940724735850332289) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_43 : Path (lin 1023 1000 3) 8186116 2721440 4896728 :=
  packed (l:=3340750999362541014012962627145573609141732850266059795237141731427323777879955191399354322554765443) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_44 : Path (lin 1023 1000 3) 8186116 4896728 3571016 :=
  packed (l:=1102637083286658503081978795773799397478745396834577444894583041993422792874446710608740727589454209) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_45 : Path (lin 1023 1000 3) 8186116 3571016 5806988 :=
  packed (l:=1119594617419684281971414692541868640297021570254468432115045055507157268379326712162974550659711107) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_46 : Path (lin 1023 1000 3) 8186116 5806988 270740 :=
  packed (l:=3340750999367514246610483096731241637860548883253555059334150682788500561819581727002445477992054913) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_47 : Path (lin 1023 1000 3) 8186116 270740 2668536 :=
  packed (l:=1102236593865582778893469567363139082857126142736235611682960175566718858333844147426965024573342081) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_48 : Path (lin 1023 1000 3) 8186116 2668536 6686128 :=
  packed (l:=1136416550587439076494145975120042326656220363022307900629404939077227646659668376387340464484827265) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_49 : Path (lin 1023 1000 3) 8186116 6686128 6673680 :=
  packed (l:=1102238671642764307058955262867401079933939407839608138562095744918069687033636607593855462122996097) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_50 : Path (lin 1023 1000 3) 8186116 6673680 7988500 :=
  packed (l:=5476739094542667739234415136662760165761881508947281063125471290234649360242229808715928403603112329) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_51 : Path (lin 1023 1000 3) 8186116 7988500 984944 :=
  packed (l:=1102236585718417978677250637937727167421697656972304452727009892469141057409076412218522831232712833) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_52 : Path (lin 1023 1000 3) 8186116 984944 8058520 :=
  packed (l:=3306709748939967598552797136919094238561203139125154276429078364883727401694432833669112787938361733) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_53 : Path (lin 1023 1000 3) 8186116 8058520 3543008 :=
  packed (l:=3290021315408056712671842642911516883913736773815811731471622163253644745556381620618501535052152961) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_54 : Path (lin 1023 1000 3) 8186116 3543008 4663328 :=
  packed (l:=7732342439288923555588541364486336078137744816165489185552261764724904575568941703518499549671932033) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_55 : Path (lin 1023 1000 3) 8186116 4663328 8016508 :=
  packed (l:=49238973926549111286040524287846329576279383402028058310406768867827965206754913801660454585342378373) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_56 : Path (lin 1023 1000 3) 8186116 8016508 3784188 :=
  packed (l:=1102771625440315473175321210739421401154600471810883389954886728208607812959725691542623694864040833) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_57 : Path (lin 1023 1000 3) 8186116 3784188 116696 :=
  packed (l:=1102238679790410889156755300264699873180779900824458453030542014193549136684148560323900296526872719) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_58 : Path (lin 1023 1000 3) 8186116 116696 567936 :=
  packed (l:=1102506713047838301144465177848106044945654558426983926673902723570264257739145605106773847795843457) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_59 : Path (lin 1023 1000 3) 8186116 567936 6533640 :=
  packed (l:=5493828017495654228124157056657623188872333558535914690750797671190057430009008774178373774222574465) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_60 : Path (lin 1023 1000 3) 8186116 6533640 5698068 :=
  packed (l:=1119324482195762735407807110125514291821238829164515397218644579672767698304347465192333217181483137) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_61 : Path (lin 1023 1000 3) 8186116 5698068 48232 :=
  packed (l:=16430214154738703765351226200340844250711443116760434652008477123572244313481615936639318810114998403) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_62 : Path (lin 1023 1000 3) 8186116 48232 2853700 :=
  packed (l:=1102236585781096247578835939048372070248132905710676180081286618708193755222732344060321761698267265) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_63 : Path (lin 1023 1000 3) 8186116 2853700 533704 :=
  packed (l:=1102504635207974557566185590303898916691677133718618467398425682047065468388578366875576834029831297) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_64 : Path (lin 1023 1000 3) 8186116 533704 160264 :=
  packed (l:=1102371136273368068032803544805201843681890017936389639724714908380943784031654772078655822557626753) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_65 : Path (lin 1023 1000 3) 8186116 160264 4920068 :=
  packed (l:=1119324498301078514366765778171955154513776997900751508132076774670326474039645374701356704824574083) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_66 : Path (lin 1023 1000 3) 8186116 4920068 3185128 :=
  packed (l:=1102243902751155419590417043372607515871081105797620811931196838334100910913730580214562939188920705) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_67 : Path (lin 1023 1000 3) 8186116 3185128 6309576 :=
  packed (l:=7664122259320856182698173852271779644043355824589466199223165676107022698102279753912168198875169411) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_68 : Path (lin 1023 1000 3) 8186116 6309576 871356 :=
  packed (l:=1221853945717491528421910198735097755263150436888446157167004720391832696004572741498586758300024961) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_69 : Path (lin 1023 1000 3) 8186116 871356 3734396 :=
  packed (l:=1136415507371881636022933049682448366158042779430633583688487015020497839039391441589540162787065985) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_70 : Path (lin 1023 1000 3) 8186116 3734396 1955888 :=
  packed (l:=1119460091563807152037846139521189794941061630548264715402943511504648280623139749133601646636482695) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_71 : Path (lin 1023 1000 3) 8186116 1955888 4369244 :=
  packed (l:=1102503584096917331306177951195928083540996771634864962519866035151864872889110435128642399285330817) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_72 : Path (lin 1023 1000 3) 8186116 4369244 4727124 :=
  packed (l:=1136546936741107998639512810465097932998901598876591798410201130906984602812269074204566133948825729) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_73 : Path (lin 1023 1000 3) 8186116 4727124 3998916 :=
  packed (l:=1102238671833239107076291736679864781626063369736542529987167472973206595278187084487430470094572675) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_74 : Path (lin 1023 1000 3) 8186116 3998916 4305448 :=
  packed (l:=5493826974598881224313788170438095751920243872014885734293756482549186744559454788566221717531312259) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_75 : Path (lin 1023 1000 3) 8186116 4305448 676856 :=
  packed (l:=1119591480448435515183328242639882364664457892732805293555175072159266271237653780851351687096451713) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_76 : Path (lin 1023 1000 3) 8186116 676856 1857860 :=
  packed (l:=1102237628679847130917959953055750899913665995799500590724551668733387243190719087443582776911085697) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_77 : Path (lin 1023 1000 3) 8186116 1857860 2901936 :=
  packed (l:=3289487310755064783735774232846543383336118440737264169346579241077023113731482982391091114524328067) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_78 : Path (lin 1023 1000 3) 8186116 2901936 7294524 :=
  packed (l:=1102506729408276863743445923882588292698466028837757792434694740231852738050386095856455932442591361) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_79 : Path (lin 1023 1000 3) 8186116 7294524 1307036 :=
  packed (l:=27349649952532481128581362758400580036366470643316661193462307016043633496743841393230835998382932097) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_80 : Path (lin 1023 1000 3) 8186116 1307036 1429960 :=
  packed (l:=3289620809690180313457039444625672368408637393906909327934984381039706489539072673905219276342608257) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_81 : Path (lin 1023 1000 3) 8186116 1429960 3331392 :=
  packed (l:=3289488353463352493189087628435705807357667285935719219536711789828528082490213635876243840572604549) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_82 : Path (lin 1023 1000 3) 8186116 3331392 3592800 :=
  packed (l:=1136547963471899831326600279426031678800895558400451675784575810212541043792393747696863003084374401) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_83 : Path (lin 1023 1000 3) 8186116 3592800 543040 :=
  packed (l:=7681076656354323739334523299486626661462093809736627913215720894916902171661927480165388985235947651) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_84 : Path (lin 1023 1000 3) 8186116 543040 658184 :=
  packed (l:=1105173568082786706350934962624538100735842757835162288285561903151462578688024886677118893764395139) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_85 : Path (lin 1023 1000 3) 8186116 658184 3564792 :=
  packed (l:=1170589238273744054823163912884042668890428613408038403150442101433609563713158488059739961527681423) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_86 : Path (lin 1023 1000 3) 8186116 3564792 1554440 :=
  packed (l:=3306709748944956254882586527037310867594446480034658833934780351775381432494940345028176371010060423) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_87 : Path (lin 1023 1000 3) 8186116 1554440 7510808 :=
  packed (l:=3290021307323072858122694985900294397491441222303822427714661062092044609210982559881032812646646145) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_88 : Path (lin 1023 1000 3) 8186116 7510808 7333424 :=
  packed (l:=16430347605166938961992796353698024518118697121855678264867027834819793362509351884489020468224901249) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_89 : Path (lin 1023 1000 3) 8186116 7333424 483912 :=
  packed (l:=1103172123073207987946223959277595178684584145267031299907743971479152607512371126683333634493071489) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_90 : Path (lin 1023 1000 3) 8186116 483912 5455332 :=
  packed (l:=1102237645040783046635135126393362241708299573689508495121004604587075467619580140115616387311878277) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_91 : Path (lin 1023 1000 3) 8186116 5455332 7182492 :=
  packed (l:=1273249056056801057879451525619662477523861679773981721090771351763188441192549225591583856618652289) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_92 : Path (lin 1023 1000 3) 8186116 7182492 6907080 :=
  packed (l:=9851241579049769449829856193174975918938278752690290434068678203546828659033918474354204174083702919) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_93 : Path (lin 1023 1000 3) 8186116 6907080 1604232 :=
  packed (l:=3306708705978044918064050477852679722725956253738439521700956927881709792983214242400013168586866817) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_94 : Path (lin 1023 1000 3) 8186116 1604232 3152452 :=
  packed (l:=3340884514848577736548835248575158667045336749551444354676095454528093992144661395124289509611585665) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_95 : Path (lin 1023 1000 3) 8186116 3152452 1345936 :=
  packed (l:=1102236585909397872139692095723067391102779255509588318147543276105868872412636063646002923264033665) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_96 : Path (lin 1023 1000 3) 8186116 1345936 5478672 :=
  packed (l:=7664255758445949249201105503442001825392619633348063323621139104798894887178348028748393575312572545) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_97 : Path (lin 1023 1000 3) 8186116 5478672 6164868 :=
  packed (l:=5528002775256610134520975193333156930230449905472989262714708288585288929115552683308196310435382145) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_98 : Path (lin 1023 1000 3) 8186116 6164868 3510332 :=
  packed (l:=1103839627233244969269293267917329557036080914480257654247864621646879167323929120760656272329556105) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_99 : Path (lin 1023 1000 3) 8186116 3510332 1143656 :=
  packed (l:=1102505686320030407166291338995377956487960606697965607212529369637770880306200306431169386835361921) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_100 : Path (lin 1023 1000 3) 8186116 1143656 121364 :=
  packed (l:=1137747370317917857555071803879285580749052421096137320256333366387940275403159410832595860756382081) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_101 : Path (lin 1023 1000 3) 8186116 121364 1635352 :=
  packed (l:=3306576249877537199605175459157840801923538005462774414384418193401278095493605805253566240798097537) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_102 : Path (lin 1023 1000 3) 8186116 1635352 6914860 :=
  packed (l:=1153633773769771500344643920594503376850340462852693966728087529975784033143757014354831681360248961) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_103 : Path (lin 1023 1000 3) 8186116 6914860 5106788 :=
  packed (l:=22975145390502800553281357094190588227035747697625896958452965049006208466143558510738619108042031745) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_104 : Path (lin 1023 1000 3) 8186116 5106788 7593276 :=
  packed (l:=1102371136018237271354194449003570823587499874337752213985061985643432073070811217541020420459741825) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_105 : Path (lin 1023 1000 3) 8186116 7593276 1750496 :=
  packed (l:=1119326576078279408749854926353509340364699355120175045707715804247636012636156378101153675518001285) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_106 : Path (lin 1023 1000 3) 8186116 1750496 7366100 :=
  packed (l:=3289623939023045468388635709798930111305551131082464079399466774552230299151603741417176971752784001) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_107 : Path (lin 1023 1000 3) 8186116 7366100 1976116 :=
  packed (l:=9851241587135751835958067004524607190267430079270931082762415393424418760189884674524209106242257537) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_108 : Path (lin 1023 1000 3) 8186116 1976116 158708 :=
  packed (l:=3306842229611724488189846023500555795952071498039485680305371975389685754839305414313408248219189379) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_109 : Path (lin 1023 1000 3) 8186116 158708 7812672 :=
  packed (l:=3306849506032541350205027685036375357201198713779359152993273019645946459381038171239895265708097665) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_110 : Path (lin 1023 1000 3) 8186116 7812672 7419004 :=
  packed (l:=5510915913851652145523074354881979282794743602654053855337778797825959871718337083191050092811436167) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_111 : Path (lin 1023 1000 3) 8186116 7419004 1406620 :=
  packed (l:=5476872577436610652897021865950752309416247615592414808483972094852997078530349546140890609487987075) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_112 : Path (lin 1023 1000 3) 8186116 1406620 672188 :=
  packed (l:=1136949512086541676153732045146526602894029480743387754563530756673930862305512128998404656778494083) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_113 : Path (lin 1023 1000 3) 8186116 672188 1531100 :=
  packed (l:=1102238671642764307055249689855381827600278024438300056350153063090289757721402874173632902259032705) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_114 : Path (lin 1023 1000 3) 8186116 1531100 5514460 :=
  packed (l:=9868328440460198055375647735219870094558564742296908970131412078991702770538355759874987468666192527) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_115 : Path (lin 1023 1000 3) 8186116 5514460 4881168 :=
  packed (l:=1102370085353267392615391106797346128315353848298974895695488347752184981013860316429987839152800129) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_116 : Path (lin 1023 1000 3) 8186116 4881168 6777932 :=
  packed (l:=1136547963406742777387884949690947828309197540200665434700446061872059868912465020340034592011469185) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_117 : Path (lin 1023 1000 3) 8186116 6777932 7166932 :=
  packed (l:=5493826982936505070483474839943610335728500952898710524897358990333889769427030468592652021544304771) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_118 : Path (lin 1023 1000 3) 8186116 7166932 5141020 :=
  packed (l:=1119457997554480885745695983864161629520996069798331188486778798876521451493603385908206525566959747) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_119 : Path (lin 1023 1000 3) 8186116 5141020 907144 :=
  packed (l:=5493960481873116515485857762329769125777090952637142694440564267680006385361510929390279854240317575) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_120 : Path (lin 1023 1000 3) 8186116 907144 709532 :=
  packed (l:=5476871542622828112876715263679133563062385515365380168486824323782557042011553232401528646585565569) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_121 : Path (lin 1023 1000 3) 8186116 709532 6015492 :=
  packed (l:=1170588203459468076904232089417762159529698875034755253796736446600071374155851116235853740105646209) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_122 : Path (lin 1023 1000 3) 8186116 6015492 144704 :=
  packed (l:=5477672554120248992384036766388221598310112895569295141492605402154093419278355571729139435927781761) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_123 : Path (lin 1023 1000 3) 8186116 144704 6082400 :=
  packed (l:=1153502360505359647643406670393111588064746993208314019302153191214327170674179342491891353025265799) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_124 : Path (lin 1023 1000 3) 8186116 6082400 4165408 :=
  packed (l:=1136412378355815267546047429378840359575212034638993042328118913695623708736369294755540168263876739) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_125 : Path (lin 1023 1000 3) 8186116 4165408 6323580 :=
  packed (l:=7663989819325166830083144795061805843533610756781283906174598528836680951403088260244358029268566147) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_126 : Path (lin 1023 1000 3) 8186116 6323580 4350572 :=
  packed (l:=3306578335739220769841325259159810640037365333064122901737969382567847186812262251284797521494294657) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_127 : Path (lin 1023 1000 3) 8186116 4350572 3424752 :=
  packed (l:=1102370084907665712091215386915484607777513243261554377652952885209618463701449836997542422318760079) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_128 : Path (lin 1023 1000 3) 8186116 3424752 7319420 :=
  packed (l:=5493959487797566977271118251173620238838929994639707354049196641297535323567055498299592367130296709) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_129 : Path (lin 1023 1000 3) 8186116 7319420 622396 :=
  packed (l:=3306975704357542832392789926268851426692894724479603019215733741148543828551057940064430854521241729) (n:=47) (by decide +kernel)

set_option maxHeartbeats 1800000 in
private theorem seg3_130 : Path (lin 1023 1000 3) 8186116 622396 4403476 :=
  packed (l:=1119327635336979392709909992647454129541843928729812050654301187820616242449619612578657502568169601) (n:=47) (by decide +kernel)

private theorem lin1023_3 : ∀ n : ℕ, lin 1023 1000 3 ((step 8186116)^[n] (10^16%8186116)) = true := by
  exact cycle (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg3_0 seg3_1) (Path.join seg3_2 seg3_3)) (Path.join (Path.join seg3_4 seg3_5) (Path.join seg3_6 seg3_7))) (Path.join (Path.join (Path.join seg3_8 seg3_9) (Path.join seg3_10 seg3_11)) (Path.join (Path.join seg3_12 seg3_13) (Path.join seg3_14 seg3_15)))) (Path.join (Path.join (Path.join (Path.join seg3_16 seg3_17) (Path.join seg3_18 seg3_19)) (Path.join (Path.join seg3_20 seg3_21) (Path.join seg3_22 seg3_23))) (Path.join (Path.join (Path.join seg3_24 seg3_25) (Path.join seg3_26 seg3_27)) (Path.join (Path.join seg3_28 seg3_29) (Path.join seg3_30 seg3_31))))) (Path.join (Path.join (Path.join (Path.join (Path.join seg3_32 seg3_33) (Path.join seg3_34 seg3_35)) (Path.join (Path.join seg3_36 seg3_37) (Path.join seg3_38 seg3_39))) (Path.join (Path.join (Path.join seg3_40 seg3_41) (Path.join seg3_42 seg3_43)) (Path.join (Path.join seg3_44 seg3_45) (Path.join seg3_46 seg3_47)))) (Path.join (Path.join (Path.join (Path.join seg3_48 seg3_49) (Path.join seg3_50 seg3_51)) (Path.join (Path.join seg3_52 seg3_53) (Path.join seg3_54 seg3_55))) (Path.join (Path.join (Path.join seg3_56 seg3_57) (Path.join seg3_58 seg3_59)) (Path.join (Path.join seg3_60 seg3_61) (Path.join seg3_62 (Path.join seg3_63 seg3_64))))))) (Path.join (Path.join (Path.join (Path.join (Path.join (Path.join seg3_65 seg3_66) (Path.join seg3_67 seg3_68)) (Path.join (Path.join seg3_69 seg3_70) (Path.join seg3_71 seg3_72))) (Path.join (Path.join (Path.join seg3_73 seg3_74) (Path.join seg3_75 seg3_76)) (Path.join (Path.join seg3_77 seg3_78) (Path.join seg3_79 seg3_80)))) (Path.join (Path.join (Path.join (Path.join seg3_81 seg3_82) (Path.join seg3_83 seg3_84)) (Path.join (Path.join seg3_85 seg3_86) (Path.join seg3_87 seg3_88))) (Path.join (Path.join (Path.join seg3_89 seg3_90) (Path.join seg3_91 seg3_92)) (Path.join (Path.join seg3_93 seg3_94) (Path.join seg3_95 (Path.join seg3_96 seg3_97)))))) (Path.join (Path.join (Path.join (Path.join (Path.join seg3_98 seg3_99) (Path.join seg3_100 seg3_101)) (Path.join (Path.join seg3_102 seg3_103) (Path.join seg3_104 seg3_105))) (Path.join (Path.join (Path.join seg3_106 seg3_107) (Path.join seg3_108 seg3_109)) (Path.join (Path.join seg3_110 seg3_111) (Path.join seg3_112 seg3_113)))) (Path.join (Path.join (Path.join (Path.join seg3_114 seg3_115) (Path.join seg3_116 seg3_117)) (Path.join (Path.join seg3_118 seg3_119) (Path.join seg3_120 seg3_121))) (Path.join (Path.join (Path.join seg3_122 seg3_123) (Path.join seg3_124 seg3_125)) (Path.join (Path.join seg3_126 seg3_127) (Path.join seg3_128 (Path.join seg3_129 seg3_130))))))))

private theorem oddCases {u : ℕ} (ou : u%2 = 1) : u%4=1 ∨ u%4=3 := by omega

private theorem evenCases {v : ℕ} (ov : v%2 = 0) : v%4=0 ∨ v%4=2 := by omega

theorem excluded {k u v x : ℕ} (hk : 4 ≤ k) (hu : 1575 ∣ u) (hv : 1575 ∣ v)
    (ou : u%2 = 1) (ov : v%2 = 0)
    (e : x^2 = 1024 + 1000*10^(2^k*u) + 10^(2^k*v)) : False := by
  rcases oddCases ou with h1|h1 <;>
    rcases evenCases ov with h2|h2
  · exact reject (c:=41) (d:=40) (g:=25) (i:=1) hk hu hv e (by decide) (by decide)
      lin41_1 (by decide) (by rw [h1,h2]; decide)
  · exact reject (c:=1023) (d:=1000) (g:=1) (i:=1) hk hu hv e (by decide) (by decide)
      lin1023_1 (by decide) (by rw [h1,h2]; decide)
  · exact reject (c:=41) (d:=40) (g:=25) (i:=3) hk hu hv e (by decide) (by decide)
      lin41_3 (by decide) (by rw [h1,h2]; decide)
  · exact reject (c:=1023) (d:=1000) (g:=1) (i:=3) hk hu hv e (by decide) (by decide)
      lin1023_3 (by decide) (by rw [h1,h2]; decide)

end ThreeLinear

namespace ThreeCompletion

private theorem orient {a b r : ℕ} (hs : r^2 = 256 + 25*(10^a + 10^b))
    (h : (a%25200=0 ∧ b%25200=3) ∨ (a%25200=1 ∧ b%25200=25198) ∨
      (a%25200=2 ∧ b%25200=25198)) : a=0 ∧ b=3 := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · have he : r^2 = 256 + 25*10^a + 25000*10^(b-3) := by
      have q : 10^b = 10^(b-3)*((10:ℕ)^3) := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
      rw [hs,q]
      ring
    obtain ⟨h₁,h₂⟩ := ThreeBasic.first (by omega) (by omega) he
    omega
  · have he : (2*r)^2 = 1024 + 1000*10^(a-1) + 10^(b+2) := by
      have q : (10:ℕ)^a = 10^(a-1)*10 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      rw [mul_pow,hs,q,pow_add]
      ring
    obtain ⟨k,i,j,hk,hi,hj,oi,oj,hu,hv⟩ :=
      ThreeBasic.second (by omega) (by omega) (by omega) he
    rw [hu,hv] at he
    exact (ThreeLinear.excluded hk hi hj oi oj he).elim
  · have he : (2*r)^2 = 1024 + 10000*10^(a-2) + 10^(b+2) := by
      have q : (10:ℕ)^a = 10^(a-2)*10^2 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
      rw [mul_pow,hs,q,pow_add]
      ring
    exact (ThreeBasic.third (by omega) (by omega) (by omega) he).elim

private theorem sorted_pair {a b r : ℕ} (hab : a ≤ b) (hs : r^2 = 256 + 25*(10^a + 10^b)) :
    a=0 ∧ b=3 := by
  rcases ThreeSieve.sieve hab hs with h|h
  · exact orient hs h
  · rw [add_comm (10^a)] at hs
    have := orient hs h
    omega

theorem pair (x y r : ℕ) (hs : r^2 = 256 + 25*(10^x+10^y)) :
    (x=0 ∧ y=3) ∨ (x=3 ∧ y=0) := by
  rcases le_total x y with h|h
  · exact .inl (sorted_pair h hs)
  · rw [add_comm (10^x)] at hs
    exact .inr (sorted_pair h hs).symm

theorem complete (C r : ℕ) (hd : (Nat.digits 10 C).sum = 3) (hs : r^2 = 6 + 25*C) :
    (r=9 ∧ C=3) ∨ (r=159 ∧ C=1011) :=
  ThreeDigits.solve pair C r hd hs

end ThreeCompletion

namespace OMA.R_mo_461569_R2_H1_R1_H3_R1

/-- The low decimal positions, including both exceptional roots. -/
def H1 : Prop :=
  ∀ C r : ℕ, (Nat.digits 10 C).sum = 5 → ¬1000 ∣ C → r^2 = 1 + 25*C →
    r = 24 ∨ r = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ r = 5*10^a + 1

/-- When the normalized powers both divide the lower neighbour, the
parametric family is precisely the residual factor v = 4. -/
def H2 : Prop :=
  ∀ m v : ℕ, 1 ≤ m → 1 ≤ v → ¬10 ∣ v →
    (Nat.digits 10 (v * (625*10^m*v + 1))).sum = 5 → v = 4

/-- Both powers divide the upper neighbour. -/
def H3 : Prop :=
  ∀ m v : ℕ, 1 ≤ m → 1 ≤ v → ¬10 ∣ v →
    (Nat.digits 10 (v * (625*10^m*v - 1))).sum ≠ 5

/-- The two different prime powers belong to opposite neighbours. -/
def H4 : Prop :=
  ∀ m v w : ℕ, 1 ≤ m → 1 ≤ v → 1 ≤ w → ¬10 ∣ v*w →
    (2^m*v + 1 = 5^(m+4)*w ∨ 5^(m+4)*w + 1 = 2^m*v) →
      (Nat.digits 10 (v*w)).sum ≠ 5

section

private lemma splitPower {p n u : ℕ} (hp : p.Prime) (h : p^n ∣ u*(u+1)) :
    p^n ∣ u ∨ p^n ∣ u+1 := by
  by_cases hu : p ∣ u
  · have hn : ¬ p ∣ u+1 := fun he => hp.not_dvd_one ((Nat.dvd_add_right hu).mp he)
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left n).dvd_of_dvd_mul_right h)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr hu).pow_left n).dvd_of_dvd_mul_left h)

private lemma normalize {C : ℕ} (hd : (Nat.digits 10 C).sum = 5) (hdv : 1000 ∣ C) :
    ∃ m S : ℕ, 1 ≤ m ∧ 0 < S ∧ ¬10 ∣ S ∧ C = 10^(m+2)*S ∧ (Nat.digits 10 S).sum = 5 := by
  have hne : C ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨z,hz⟩ := hdv
  have hn : z ≠ 0 := by rintro rfl; simp [hz] at hne
  obtain ⟨e,S,hs,hz'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 10 (by decide)
  have hp : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; exact hs (dvd_zero _))
  have he : C = 10^(e+1+2)*S := by rw [hz,hz',pow_add]; ring
  refine ⟨e+1,S,by omega,hp,hs,he,?_⟩
  rw [he,Nat.digits_base_pow_mul (by decide) hp] at hd
  simpa using hd

theorem five (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (C r : ℕ) (hd : (Nat.digits 10 C).sum = 5) (hs : r^2 = 1+25*C) :
    r = 24 ∨ r = 174 ∨ ∃ a : ℕ, 1 ≤ a ∧ r = 5*10^a + 1 := by
  by_cases h : 1000 ∣ C
  case neg => exact h₁ C r hd h hs
  obtain ⟨m,S,hm,hS,ht,hC,hds⟩ := normalize hd h
  have hodd : r%2=1 := by
    obtain ⟨z,hz⟩ := h
    have hr : r^2%2 = 1 := by omega
    rw [Nat.pow_mod] at hr
    rcases (by omega : r%2=0 ∨ r%2=1) with he|he
    · rw [he] at hr; contradiction
    · exact he
  let u := r/2
  have hu : r = 2*u+1 := by unfold u; omega
  let D := 625*10^m
  have hp : 0 < D := by unfold D; positivity
  have hprod : 2^m*5^(m+4) = D := by
    unfold D
    rw [pow_add,← mul_assoc,← mul_pow]
    ring
  have hmul : u*(u+1) = D*S := by
    rw [hu,hC,pow_add] at hs
    unfold D
    nlinarith only [hs]
  have hu0 : 0 < u := by
    by_contra! h0
    have := Nat.mul_pos hp hS
    rw [show u=0 by omega] at hmul
    omega
  have hdiv : 2^m * 5^(m+4) ∣ u*(u+1) := by rw [hprod,hmul]; exact dvd_mul_right _ _
  have ha := splitPower Nat.prime_two ((dvd_mul_right _ _).trans hdiv)
  have hb := splitPower (by decide : Nat.Prime 5) ((dvd_mul_left _ _).trans hdiv)
  have hc : Nat.Coprime (2^m) (5^(m+4)) :=
    ((by decide : Nat.Coprime 2 5).pow_left _).pow_right _
  have nonzero (a v : ℕ) (hv : a*v = u ∨ a*v = u+1) : 1 ≤ v := by
    by_contra! hv0
    rw [show v=0 by omega,mul_zero] at hv
    omega
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have hx := hc.mul_dvd_of_dvd_of_dvd ha hb
    rw [hprod] at hx
    obtain ⟨v,hv⟩ := hx
    have he : S = v*(D*v+1) := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [←hmul, hv, mul_assoc]
    rw [he] at hds ht
    have hv' := h₂ m v hm (nonzero D v (.inl hv.symm))
      (fun h10 => ht (dvd_mul_of_dvd_left h10 _)) hds
    right; right
    refine ⟨m+3,by omega,?_⟩
    rw [hu,hv,hv',pow_add]
    unfold D
    ring
  · obtain ⟨v,hv⟩ := ha
    obtain ⟨w,hw⟩ := hb
    have he : S = v*w := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [←hmul,←hprod,mul_mul_mul_comm (2^m) _ v w,←hv,←hw]
    rw [he] at hds ht
    exact (h₄ m v w hm (nonzero _ _ (.inl hv.symm)) (nonzero _ _ (.inr hw.symm)) ht
      (.inl (by rw [←hv,←hw])) hds).elim
  · obtain ⟨v,hv⟩ := ha
    obtain ⟨w,hw⟩ := hb
    have he : S = v*w := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [←hmul,←hprod,mul_mul_mul_comm (2^m) _ v w,←hv,←hw,mul_comm]
    rw [he] at hds ht
    exact (h₄ m v w hm (nonzero _ _ (.inr hv.symm)) (nonzero _ _ (.inl hw.symm)) ht
      (.inr (by rw [←hv,←hw])) hds).elim
  · have hx := hc.mul_dvd_of_dvd_of_dvd ha hb
    rw [hprod] at hx
    obtain ⟨v,hv⟩ := hx
    have he : S = v*(D*v-1) := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [←hmul, ←mul_assoc, ←hv, Nat.add_sub_cancel, mul_comm]
    rw [he] at hds ht
    exact (h₃ m v hm (nonzero D v (.inr hv.symm))
      (fun h10 => ht (dvd_mul_of_dvd_left h10 _)) hds).elim

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_461569_R2_H1_R1.H3 := by
  intro low sameLower sameUpper split
  exact ⟨ThreeCompletion.complete, five low sameLower sameUpper split⟩

end OMA.R_mo_461569_R2_H1_R1_H3_R1
