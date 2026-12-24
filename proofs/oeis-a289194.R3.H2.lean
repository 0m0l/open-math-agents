import OMAReductions.R_oeis_a289194_R3

-- Step oeis-a289194.R3.H2: hypothesis H2 of reduction oeis-a289194.R3
-- Credit: @Cameron-Lyons
-- H2 := ∀ u v : ℕ, Odd u → Odd v →   Relation.ReflTransGen (fun x y : ℕ => Odd x ∧ Odd y ∧ NoIsolatedOne (x * y)) u v
/-!
# Connectivity for the graph of products with no isolated binary one

We adapt the carry permutation in PR 324556 for A269361 and A269363
(see also note 2902378). A carry c now stands for a discrepancy of 3c.
The low blocks 00 and 11 permit all the moves in that argument.

For each odd n ≥ 5 we construct an even walk to some odd s ≤ n − 4.
One residue class needs a detour from n to n+4. We descend recursively
from (n+4)/3 and lift that walk by a factor of three, replacing both
products of each consecutive pair of edges by two separated copies.
The bit and path arguments build on reduction A289194.R3.H2.R1.
-/

namespace SolidRuns

open OMA.S_oeis_a289194

-- Binary concatenation and the bit test from A289194.R3.H2.R1.

private theorem good_or {a b : ℕ} (ha : NoIsolatedOne a) (hb : NoIsolatedOne b) :
    NoIsolatedOne (a ||| b) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h | h
  · rcases ha _ h with n | ⟨pos, n⟩
    · exact Or.inl (by simp [Nat.testBit_or, n])
    · exact Or.inr ⟨pos, by simp [Nat.testBit_or, n]⟩
  · rcases hb _ h with n | ⟨pos, n⟩
    · exact Or.inl (by simp [Nat.testBit_or, n])
    · exact Or.inr ⟨pos, by simp [Nat.testBit_or, n]⟩

private theorem good_shift {a : ℕ} (k : ℕ) (ha : NoIsolatedOne a) :
    NoIsolatedOne (2 ^ k * a) := by
  intro i hi
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases ha _ hi.2 with n | ⟨pos,n⟩
  · left
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i + 1 - k = i - k + 1 by omega]⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by rwa [show i - 1 - k = i - k - 1 by omega]⟩

private theorem good_concat {a b k : ℕ} (ha : NoIsolatedOne a) (hb : NoIsolatedOne b)
    (below : b < 2 ^ k) : NoIsolatedOne (2 ^ k * a + b) := by
  rw [Nat.two_pow_add_eq_or_of_lt below]
  exact good_or (good_shift k ha) hb

private theorem good_bitwise {m : ℕ}
    (h : m &&& ((m <<< 1) ||| (m >>> 1)) = m) : NoIsolatedOne m := by
  intro i hi
  have check := congrArg (fun w : ℕ => w.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_or, hi, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at check
  rw [Nat.add_comm] at check
  exact check.symm

private theorem append11 {v : ℕ} (hv : NoIsolatedOne v) : NoIsolatedOne (4*v+3) :=
  good_concat (k := 2) hv (good_bitwise (by decide)) (by decide)

private def Can (m c : ℤ) : Prop :=
  ∃ x y : ℕ, NoIsolatedOne x ∧ NoIsolatedOne y ∧ (m+4)*x + 3*c = m*y

private def Move (m c d : ℤ) : Prop :=
  2*d = c ∨ 4*d = c-m ∨ 4*d = c+(m+4)

private theorem liftMove {m c d : ℤ} (mv : Move m c d) (hd : Can m d) : Can m c := by
  obtain ⟨x, y, hx, hy, eq⟩ := hd
  rcases mv with h | h | h
  · refine ⟨2*x, 2*y, good_shift 1 hx, good_shift 1 hy, ?_⟩
    push_cast
    linear_combination 2*eq - 3*h
  · refine ⟨4*x, 4*y+3, good_shift 2 hx, append11 hy, ?_⟩
    push_cast
    linear_combination 4*eq - 3*h
  · refine ⟨4*x+3, 4*y, append11 hx, good_shift 2 hy, ?_⟩
    push_cast
    linear_combination 4*eq - 3*h

private def Inside (m c : ℤ) : Prop := -m ≤ 3*c ∧ 3*c ≤ m+4

-- Each possible target carry has at most one predecessor in the interval.
private theorem uniqueInput {m a b d : ℤ} (large : 200 < m) (odd : m % 2 = 1)
    (good : (m+4) % 6 ≠ 5) (ha : Inside m a) (hb : Inside m b)
    (A : Move m a d) (B : Move m b d) : a = b := by
  unfold Inside at ha hb
  rcases A with e | e | e <;> rcases B with f | f | f <;> omega

-- If a carry cannot be realized, one of the short moves produces another
-- such carry. An injection of this finite set into itself is surjective.
private theorem halve {m : ℤ} (large : 200 < m) (odd : m % 2 = 1)
    (good : (m+4) % 6 ≠ 5) {c : ℤ} (hc : Inside m (2*c)) (h : Can m (2*c)) :
    Can m c := by
  classical
  let bad := {d : ℤ // Inside m d ∧ ¬ Can m d}
  let incl : bad → Set.Icc (-m) (m+4) := fun d =>
    ⟨d.val, by have i := d.property.1; unfold Inside at i; constructor <;> omega⟩
  have : Finite bad := Finite.of_injective incl (by
    intro a b e
    have v := congrArg Subtype.val e
    exact Subtype.ext v)
  have step (d : bad) : ∃ e : bad, Move m d.val e.val := by
    have i := d.property.1
    obtain ⟨e, mv⟩ : ∃ e : ℤ, Move m d.val e := by
      by_cases even : d.val % 2 = 0
      · exact ⟨d.val/2, Or.inl (by omega)⟩
      by_cases r : (d.val-m) % 4 = 0
      · exact ⟨(d.val-m)/4, Or.inr (Or.inl (by omega))⟩
      exact ⟨(d.val+(m+4))/4, Or.inr (Or.inr (by omega))⟩
    have ie : Inside m e := by
      unfold Inside at *
      rcases mv with v | v | v <;> constructor <;> omega
    exact ⟨⟨e, ie, fun he => d.property.2 (liftMove mv he)⟩, mv⟩
  choose f hf using step
  have inj : Function.Injective f := by
    intro a b eq
    have fa := hf a
    rw [eq] at fa
    exact Subtype.ext (uniqueInput large odd good a.property.1 b.property.1 fa (hf b))
  by_contra absent
  have ci : Inside m c := by unfold Inside at *; constructor <;> omega
  obtain ⟨z, hz⟩ := Finite.surjective_of_injective inj (⟨c, ci, absent⟩ : bad)
  have next := hf z
  rw [hz] at next
  have eq := uniqueInput large odd good z.property.1 hc next (Or.inl rfl)
  exact z.property.2 (eq.symm ▸ h)


-- Equal low blocks in both products let us decrease an attainable carry by one.
private theorem lower {m c : ℤ} (large : 200 < m) (odd : m % 2 = 1)
    (good : (m+4) % 6 ≠ 5) (lo : -m ≤ 12*c) (hi : 12*c ≤ m+4)
    (h : Can m (c+1)) : Can m c := by
  apply halve large odd good (by unfold Inside; constructor <;> omega)
  apply halve large odd good (by unfold Inside; constructor <;> omega)
  obtain ⟨x,y,hx,hy,e⟩ := h
  refine ⟨4*x+3,4*y+3,append11 hx,append11 hy,?_⟩
  push_cast
  linear_combination 4*e

private theorem descend {m : ℤ} (large : 200 < m) (odd : m % 2 = 1)
    (good : (m+4) % 6 ≠ 5) (c : ℤ) (k : ℕ)
    (lo : -m ≤ 12*c) (hi : 12*(c+k) ≤ m+4)
    (h : Can m (c+k)) : Can m c := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih (by omega)
    apply lower large odd good (by omega) (by omega)
    rwa [show c + (k:ℤ) + 1 = c + ↑(k+1) by omega]

-- Starting at zero, reach −⌊m/16⌋. Two doublings followed by appending
-- 11 on one side give the residue m mod 16, which is positive and small.
private theorem carryOne {m : ℤ} (large : 200 < m) (odd : m % 2 = 1)
    (good : (m+4) % 6 ≠ 5) : Can m 1 := by
  let k := (m/16).toNat
  have eq : m = 16*(k:ℤ) + m%16 := by dsimp [k]; omega
  have start : Can m (-(k:ℤ)) := by
    apply descend large odd good _ k (by omega) (by omega)
    have z : NoIsolatedOne 0 := by simp [NoIsolatedOne]
    exact ⟨0,0,z,z,by simp⟩
  have twice {z : ℤ} : Can m z → Can m (2*z) := liftMove (Or.inl rfl)
  have res : Can m (m%16) :=
    liftMove (Or.inr (Or.inl (by omega))) (twice (twice start))
  apply descend large odd good 1 (m%16-1).toNat (by omega) (by omega)
  rwa [show 1 + ((m%16-1).toNat:ℤ) = m%16 by omega]

private def Pair (x y : ℕ) : Prop :=
  Odd x ∧ Odd y ∧ ∃ z : ℕ, Odd z ∧ NoIsolatedOne (x*z) ∧ NoIsolatedOne (y*z)

private theorem bridge (m : ℕ) (large : 200 < m) (odd : Odd m)
    (good : (m+4) % 6 ≠ 5) : Pair (m+4) m := by
  have mod2 := Nat.odd_iff.mp odd
  obtain ⟨x,y,hx,hy,h⟩ := carryOne (m := m) (by omega) (by omega) (by omega)
  have A : (m:ℤ)*(y-x) = 4*x+3 := by linear_combination -h
  have B : ((m:ℤ)+4)*(y-x) = 4*y+3 := by linear_combination -h
  have le : x ≤ y := by
    by_contra bad
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m)
      (show (y:ℤ)-x ≤ 0 by omega)
    omega
  have a : m*(y-x) = 4*x+3 := by exact_mod_cast (by rwa [← Nat.cast_sub le] at A :
    (m:ℤ)*↑(y-x) = 4*x+3)
  have b : (m+4)*(y-x) = 4*y+3 := by exact_mod_cast (by rwa [← Nat.cast_sub le] at B :
    ((m:ℤ)+4)*↑(y-x) = 4*y+3)
  have wo : Odd (m*(y-x)) := Nat.odd_iff.mpr (by omega)
  refine ⟨Nat.odd_iff.mpr (by omega),odd,y-x,(Nat.odd_mul.mp wo).2,?_,?_⟩
  · rw [b]
    exact append11 hy
  · rw [a]
    exact append11 hx


private theorem flip {x y : ℕ} (h : Pair x y) : Pair y x := by
  obtain ⟨a,b,z,c,d,e⟩ := h
  exact ⟨b,a,z,c,e,d⟩

-- An odd separation k makes the duplication factor 2^k+1 divisible by three.
private theorem triple {x y : ℕ} (h : Pair x y) : Pair (3*x) (3*y) := by
  obtain ⟨a,b,z,c,d,e⟩ := h
  let r := x*z + y*z + 1
  let k := 2*r+1
  have hx : x*z < 2^k := lt_trans (by dsimp [k,r]; omega) Nat.lt_two_pow_self
  have hy : y*z < 2^k := lt_trans (by dsimp [k,r]; omega) Nat.lt_two_pow_self
  have eq : (2:ℕ)^k ≡ 2 [MOD 3] := by
    have base : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    dsimp [k]
    rw [pow_succ, pow_mul]
    simpa only [one_pow,one_mul] using (base.pow r).mul_right 2
  obtain ⟨s,hs⟩ : 3 ∣ (2:ℕ)^k+1 := Nat.dvd_of_mod_eq_zero (by
    change 2^k%3 = 2%3 at eq
    omega)
  have os : Odd s := by
    have : Odd (3*s) := by
      rw [← hs]
      exact ⟨2^(2*r), by rw [show k = 2*r+1 from rfl, pow_succ, mul_comm]⟩
    exact (Nat.odd_mul.mp this).2
  have o3 : Odd (3:ℕ) := by decide
  refine ⟨o3.mul a,o3.mul b,s*z,os.mul c,?_,?_⟩
  · rw [show 3*x*(s*z) = (3*s)*(x*z) by ring, ← hs, add_mul, one_mul]
    exact good_concat d d hx
  · rw [show 3*y*(s*z) = (3*s)*(y*z) by ring, ← hs, add_mul, one_mul]
    exact good_concat e e hy

private abbrev Walk := Relation.ReflTransGen Pair

private theorem tripleWalk {x y : ℕ} (h : Walk x y) : Walk (3*x) (3*y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (triple step)

-- Each entry is (smaller endpoint, common neighbor).
private def table : List (ℕ × ℕ) :=
  [(1,3),(3,1),(3,21),(1,511),(9,171),(3,5),(15,53),(13,35),
   (3,301),(5,639),(1,999),(23,353),(1,7)]

private def bitsOK (m : ℕ) : Bool := m &&& ((m <<< 1) ||| (m >>> 1)) == m

private def valid (n : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1+4 ≤ n ∧ p.1%2 = 1 ∧ p.2%2 = 1) &&
    bitsOK (n*p.2) && bitsOK (p.1*p.2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ i : Fin 100, table.any (valid (2*i.val+5)) = true := by
  decide +kernel

private theorem small (n : ℕ) (hn : Odd n) (lo : 5 ≤ n) (hi : n ≤ 204) :
    ∃ t, Odd t ∧ t+4 ≤ n ∧ Walk n t := by
  have ho := Nat.odd_iff.mp hn
  have pass := checked ⟨(n-5)/2, by omega⟩
  dsimp only at pass
  rw [show 2*((n-5)/2)+5 = n by omega] at pass
  obtain ⟨⟨s,z⟩, _, ok⟩ := List.any_eq_true.mp pass
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, bitsOK, beq_iff_eq] at ok
  obtain ⟨⟨⟨lt,os,oz⟩,x⟩,y⟩ := ok
  exact ⟨s, Nat.odd_iff.mpr os, lt, .single
    ⟨hn, Nat.odd_iff.mpr os, z, Nat.odd_iff.mpr oz, good_bitwise x, good_bitwise y⟩⟩


-- Going up by four in the exceptional case is harmless. The recursive
-- descent drops at least four, hence after tripling it drops at least twelve.
private theorem down (n : ℕ) (hn : Odd n) (lo : 5 ≤ n) :
    ∃ t, Odd t ∧ t+4 ≤ n ∧ Walk n t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases tiny : n ≤ 204
    · exact small n hn lo tiny
    have ho := Nat.odd_iff.mp hn
    by_cases bad : n%6 = 5
    · have up := flip (bridge n (by omega) hn (by omega))
      let q := (n+4)/3
      have mul : 3*q = n+4 := by dsimp [q]; omega
      obtain ⟨t,ht,lt,walk⟩ := ih q (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
      have w := tripleWalk walk
      rw [mul] at w
      exact ⟨3*t, (show Odd (3:ℕ) by decide).mul ht, by omega, w.head up⟩
    · have e : n-4+4 = n := by omega
      have step := bridge (n-4) (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
      rw [e] at step
      exact ⟨n-4,step.2.1,by omega,.single step⟩

private def Edge (u v : ℕ) : Prop := Odd u ∧ Odd v ∧ NoIsolatedOne (u*v)
private abbrev Path := Relation.ReflTransGen Edge

private theorem reverse {u v : ℕ} (p : Path u v) : Path v u := by
  induction p with
  | refl => exact .refl
  | tail _ edge ih =>
    exact ih.head ⟨edge.2.1, edge.1, by rw [mul_comm]; exact edge.2.2⟩

private theorem expand {u v : ℕ} (p : Walk u v) : Path u v := by
  induction p with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨hu,hv,z,hz,a,b⟩ := step
    exact (ih.tail (c := z) ⟨hu,hz,a⟩).tail ⟨hz,hv,by rwa [mul_comm]⟩

private theorem toOne (n : ℕ) (h : Odd n) : Path n 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases big : 5 ≤ n
    · obtain ⟨t,ht,lt,w⟩ := down n h big
      exact (expand w).trans (ih t (by omega) ht)
    have ho := Nat.odd_iff.mp h
    rcases (show n = 1 ∨ n = 3 by omega) with rfl | rfl
    · exact .refl
    · exact .single ⟨h,by decide,good_bitwise (by decide)⟩

end SolidRuns

theorem OMA.solution : OMA.R_oeis_a289194_R3.H2 := by
  intro u v hu hv
  exact (SolidRuns.toOne u hu).trans (SolidRuns.reverse (SolidRuns.toOne v hv))
