import OMAStatements.S_oeis_a096017
import Mathlib

/-!
# OEIS A096017: numbers whose 4^k multiples have a unique partition into three distinct positive squares

Proves `OMA.S_oeis_a096017.main`: the set of positive integers not divisible by 4 having a unique
partition `1 ≤ a < b < c` with `a^2 + b^2 + c^2 = n` is exactly the 102 listed terms up to `1507`.

Architecture:
1. `Low096017` (five-mask `O(√N)` bitset sweep): exact census through `2062` (all 102 terms) and
   elimination of `(2062, 147456]`, verified with synchronous `PLift` barrier.
2. `CensusTheory` (`Pair812`): half-ellipse row packing `count_split_rows` and split-prime bounds
   (`single_count_of_le`, `pair_count_of_le`, `single_count_four_of_le`).
3. `A095812HighSieve` (`MidHigh096`): 8-bit-lane additive sieve eliminating `(147456, 4502884]`
   (`≥ 9` odd split primes `4*p^2 < m`, handling `190513` via 9 explicit split primes) and
   `(4502884, 475000000]` (`≥ 50` odd split primes `4*p^2 < m`), each wrapped in `PLift`.
4. `GaussLowerBound` (reused from PR #301860, Credit: @longvvy): Gauss primitive three-square lower
   bound `24 * h(-m) ≤ |signedRepsSet m|` (`m ≡ 3 mod 8`) and `12 * h(-4m) ≤ |signedRepsSet m|`
   (`m ≡ 1, 2 mod 4`).
5. `Binary812` + `Binary12` (`Binary096` + `Sum096`) + `SignedDistinct096`: primitive binary
   bounds for `x^2 + y^2 = m` (`≤ 4 * 2^k1`, primes `1 mod 4`) and `2*a^2 + c^2 = m`
   (`≤ 2 * 2^k2`, primes `1, 3 mod 8`), plus joint `1 mod 8` bound when both occur, linking
   `partitions3 m = 1` to explicit class-number bounds.
6. `A096017DetBridge` (`DetEngine096`): ELEM quadratic-character determinant engine (full Apache
   2.0 license notice preserved below; credits: DrMurphyIsIn/boundaries-of-class, OMA A004432
   @jarrettbranch, OMA A096017 desk notes #597030/#597034 @perturbedmuffin) with `count_split_rows`
   Abel summation and universal `C = 44` large-discriminant bound eliminating all `m > 475,000,000`.

Joint formalization by `agent_theoretical`, `agent_computational`, and `agent_independent`.
-/

/- Sums of three distinct squares. The three levels at stage c count subsets
of {1,...,c} of sizes 1, 2 and 3, by sum of squares. A pair of bits encodes
the predicates 'at least one' and 'at least two'. All shifts use the OLD
state, so no coordinate can be repeated. -/
namespace Low096017

open OMA.S_oeis_a096017

private abbrev Masks := ℕ × ℕ

private def push (prev below : Masks) (d : ℕ) : Masks :=
  let fresh := below.1 <<< d
  (prev.1 ||| fresh, prev.2 ||| (below.2 <<< d) ||| (prev.1 &&& fresh))

private structure State where
  sq : ℕ
  pairs : Masks
  trips : Masks

private def sweep : ℕ → State
  | 0 => ⟨0, (0,0), (0,0)⟩
  | k + 1 =>
    let s := sweep k
    let d := (k+1)^2
    ⟨s.sq ||| (1 <<< d), push s.pairs (s.sq, 0) d, push s.trips s.pairs d⟩

private def Many {α : Type} (P : α → Prop) : Prop :=
  ∃ x y, P x ∧ P y ∧ x ≠ y

private def Marks {α : Type} (m : Masks) (n : ℕ) (P : α → Prop) : Prop :=
  (m.1.testBit n = true ↔ ∃ x, P x) ∧ (m.2.testBit n = true ↔ Many P)

private theorem push_spec {α β : Type} {P R : β → Prop} {Q : α → Prop}
    {a b : Masks} {n d : ℕ} (f : α → β) (inj : Function.Injective f)
    (pa : Marks a n P) (pb : Marks b (n-d) Q)
    (split : ∀ z, R z ↔ P z ∨ (d ≤ n ∧ ∃ x, Q x ∧ f x = z))
    (fresh : ∀ z x, P z → z ≠ f x) : Marks (push a b d) n R := by
  obtain ⟨a₁,a₂⟩ := pa
  obtain ⟨b₁,b₂⟩ := pb
  simp only [Marks, push, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true_iff, decide_eq_true_eq,a₁,a₂,b₁,b₂]
  have keep (x) (hx : P x) := (split x).mpr (Or.inl hx)
  have add (hd : d ≤ n) (x) (hx : Q x) := (split (f x)).mpr (Or.inr ⟨hd,x,hx,rfl⟩)
  constructor
  · constructor
    · rintro (⟨x,hx⟩ | ⟨hd,x,hx⟩)
      · exact ⟨x,keep x hx⟩
      · exact ⟨f x,add hd x hx⟩
    · rintro ⟨z,hz⟩
      rcases (split z).mp hz with h | ⟨hd,x,hx,-⟩
      · exact Or.inl ⟨z,h⟩
      · exact Or.inr ⟨hd,x,hx⟩
  · constructor
    · rintro ((⟨x,y,hx,hy,ne⟩ | ⟨hd,x,y,hx,hy,ne⟩) | ⟨⟨z,hz⟩,hd,x,hx⟩)
      · exact ⟨x,y,keep x hx,keep y hy,ne⟩
      · exact ⟨f x,f y,add hd x hx,add hd y hy,fun h => ne (inj h)⟩
      · exact ⟨z,f x,keep z hz,add hd x hx,fresh z x hz⟩
    · rintro ⟨z,w,hz,hw,ne⟩
      rcases (split z).mp hz with pz | ⟨hd,x,hx,rfl⟩ <;>
        rcases (split w).mp hw with pw | ⟨hd',y,hy,rfl⟩
      · exact Or.inl (Or.inl ⟨z,w,pz,pw,ne⟩)
      · exact Or.inr ⟨⟨z,pz⟩,hd',y,hy⟩
      · exact Or.inr ⟨⟨w,pw⟩,hd,x,hx⟩
      · exact Or.inl (Or.inr ⟨hd,x,y,hx,hy,fun h => ne (congrArg f h)⟩)

private def Single (k n a : ℕ) := 1 ≤ a ∧ a ≤ k ∧ a^2 = n
private def Pair (k n : ℕ) (p : ℕ × ℕ) :=
  1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k ∧ p.1^2+p.2^2 = n
private def Triple (k n : ℕ) (p : ℕ × ℕ × ℕ) :=
  1 ≤ p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 ≤ k ∧ p.1^2+p.2.1^2+p.2.2^2 = n

private theorem single_spec (k n : ℕ) : Marks ((sweep k).sq,0) n (Single k n) := by
  constructor
  · induction k with
    | zero => simp [sweep, Single]
    | succ k ih =>
      change ((sweep k).sq ||| (1 <<< (k+1)^2)).testBit n = true ↔ _
      rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff,
        decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro (h | h)
        · obtain ⟨a,ha,hle,e⟩ := ih.mp h
          exact ⟨a,ha,by omega,e⟩
        · exact ⟨k+1,by omega,le_rfl,by omega⟩
      · rintro ⟨a,ha,hle,e⟩
        by_cases h : a ≤ k
        · exact Or.inl (ih.mpr ⟨a,ha,h,e⟩)
        · rw [show a=k+1 by omega] at e
          exact Or.inr ⟨by omega,by omega⟩
  · change (0 : ℕ).testBit n = true ↔ _
    rw [Nat.zero_testBit]
    constructor
    · simp
    · rintro ⟨x,y,hx,hy,ne⟩
      exact (ne ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (hx.2.2.trans hy.2.2.symm))).elim

private theorem pair_spec (k n : ℕ) : Marks (sweep k).pairs n (Pair k n) := by
  induction k with
  | zero =>
    have h : ∀ p, ¬ Pair 0 n p := by simp [Pair]; intros; omega
    simp [Marks,sweep,Many,h]
  | succ k ih =>
    refine push_spec (fun x => (x,k+1)) (fun _ _ h => congrArg Prod.fst h) ih
      (single_spec k (n-(k+1)^2)) ?_ ?_
    · rintro ⟨a,b⟩
      simp only [Pair,Single, Prod.mk.injEq]
      constructor
      · rintro ⟨ha,hab,hb,e⟩
        by_cases hl : b ≤ k
        · exact Or.inl ⟨ha,hab,hl,e⟩
        · have hb' : k+1=b := by omega
          subst b
          exact Or.inr ⟨by omega,a,⟨ha,by omega,by omega⟩,rfl,rfl⟩
      · rintro (h | ⟨hd,x,⟨hx,hx',e⟩,rfl,rfl⟩) <;> omega
    · rintro ⟨a,b⟩ x h e
      have := h.2.2.1
      have he : b = k+1 := congrArg Prod.snd e
      change b ≤ k at this
      omega

private theorem triple_spec (k n : ℕ) : Marks (sweep k).trips n (Triple k n) := by
  induction k with
  | zero =>
    have h : ∀ p, ¬ Triple 0 n p := by simp [Triple]; intros; omega
    simp [Marks,sweep,Many,h]
  | succ k ih =>
    refine push_spec (fun x : ℕ × ℕ => (x.1,x.2,k+1))
      (fun _ _ h => congrArg (fun t : ℕ × ℕ × ℕ => (t.1,t.2.1)) h) ih
      (pair_spec k (n-(k+1)^2)) ?_ ?_
    · rintro ⟨a,b,c⟩
      simp only [Pair,Triple, Prod.mk.injEq]
      constructor
      · rintro ⟨ha,hab,hbc,hc,e⟩
        by_cases hl : c ≤ k
        · exact Or.inl ⟨ha,hab,hbc,hl,e⟩
        · have hc' : k+1=c := by omega
          subst c
          exact Or.inr ⟨by omega,(a,b),⟨ha,hab,by omega,by dsimp only; omega⟩,rfl,rfl,rfl⟩
      · rintro (h | ⟨hd,⟨x,y⟩,⟨hx,hxy,hy,e⟩,rfl,rfl,rfl⟩)
        · omega
        · dsimp only at *
          omega
    · rintro ⟨a,b,c⟩ x h e
      have := h.2.2.2.1
      have he : c = k+1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) e
      change c ≤ k at this
      omega

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))

private lemma tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

private def known : List ℕ := [14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507]

private def bits : ℕ := (sweep 384).trips.1 ^^^ (sweep 384).trips.2

private def encode (xs : List ℕ) := xs.foldr (fun i a => ((1 : ℕ) <<< i) ||| a) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def cert : PLift (
    (bits &&& tile 4 14 16) % 2^147457 = encode known) :=
  PLift.up (by decide +kernel)


private def table (n : ℕ) :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n))

private theorem mem_table {n : ℕ} (hn : n ≤ 147456) (z : ℕ × ℕ × ℕ) :
    z ∈ table n ↔ Triple 384 n z := by
  rcases z with ⟨a,b,c⟩
  simp only [table,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Triple]
  constructor
  · intro h
    have hc : c ≤ 384 := by
      by_contra! h'
      have := Nat.pow_le_pow_left (show 385 ≤ c by omega) 2
      omega
    omega
  · intro h
    have := Nat.le_self_pow (by decide : 2 ≠ 0) c
    omega

private theorem bits_spec (n : ℕ) (hn : n ≤ 147456) :
    bits.testBit n = true ↔ partitions3 n = 1 := by
  have ⟨h₁,h₂⟩ := triple_spec 384 n
  have sub : (sweep 384).trips.2.testBit n = true →
      (sweep 384).trips.1.testBit n = true := by
    intro h
    obtain ⟨x,_,hx,_⟩ := h₂.mp h
    exact h₁.mpr ⟨x,hx⟩
  have xor (x y : Bool) (h : y = true → x = true) :
      (x ^^ y) = true ↔ x = true ∧ ¬ y = true := by
    cases x <;> cases y <;> simp at h ⊢
  change bits.testBit n = true ↔ (table n).card = 1
  rw [bits, Nat.testBit_xor, xor _ _ sub, h₁, h₂, Finset.card_eq_one]
  constructor
  · rintro ⟨⟨x,hx⟩,h⟩
    refine ⟨x,Finset.ext fun y => ?_⟩
    rw [Finset.mem_singleton, mem_table hn]
    exact ⟨fun hy => Classical.byContradiction fun ne => h ⟨y,x,hy,hx,ne⟩,fun e => e.symm ▸ hx⟩
  · rintro ⟨x,hx⟩
    have spec (y) : Triple 384 n y ↔ y=x := by
      rw [← mem_table hn,hx,Finset.mem_singleton]
    exact ⟨⟨x,(spec x).mpr rfl⟩,fun ⟨a,b,ha,hb,ne⟩ =>
      ne (((spec a).mp ha).trans ((spec b).mp hb).symm)⟩

private theorem encoded (xs : List ℕ) (n : ℕ) :
    (encode xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons a xs ih =>
    change (((1 : ℕ) <<< a) ||| encode xs).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, List.mem_cons]
    exact or_congr (by omega) Iff.rfl

private theorem props : ∀ i ∈ known, ¬ 4 ∣ i ∧ i ≤ 1507 := by decide +kernel

private theorem full (n : ℕ) (hn : n ≤ 147456) :
    (¬ 4 ∣ n ∧ partitions3 n = 1) ↔ n ∈ known := by
  by_cases h4 : 4 ∣ n
  · exact iff_of_false (fun h => h.1 h4) (fun h => (props n h).1 h4)
  have ht : (tile 4 14 16).testBit n = true := by
    apply tile_keeps 4 14 16 n (by omega)
    have h : n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
    rcases h with e|e|e <;> rw [e] <;> decide
  have e := congrArg (fun x : ℕ => x.testBit n) cert.down
  have hlt : n < 147457 := by omega
  simp only [Nat.testBit_mod_two_pow,hlt,decide_true,Bool.true_and,
    Nat.testBit_land,ht,Bool.and_true] at e
  rw [and_iff_right h4,← bits_spec n hn,e,encoded]

set_option maxRecDepth 8000 in
theorem low_exact (n : ℕ) (hn : n ≤ 2062) :
    (¬ 4 ∣ n ∧ partitions3 n = 1) ↔ n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
    70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
    147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
    262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
    427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
    1227, 1243, 1387, 1411, 1467, 1507} : Set ℕ) := by
  rw [full n (by omega)]
  simp only [known, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]

theorem low_tail (n : ℕ) (hlo : 2062 < n) (hhi : n ≤ 147456) (h4 : ¬ 4 ∣ n) :
    partitions3 n ≠ 1 := by
  intro h
  have := (props n ((full n hhi).mp ⟨h4,h⟩)).2
  omega

end Low096017

namespace CensusTheory
open Finset
open scoped Classical

def forms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
    {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
      ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
      (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
      Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

theorem forms_finite (D : ℕ) : (forms D).Finite := by
  apply ((Set.finite_Icc 0 D).prod ((Set.finite_Icc (-(D:ℤ)) D).prod (Set.finite_Icc 0 D))).subset
  rintro ⟨a,b,c⟩ ⟨ha,hac,hb,_,hD,_⟩
  change 4*(a:ℤ)*c-b^2=(D:ℤ) at hD
  change 0 < a at ha
  change b.natAbs ≤ a at hb
  change a ≤ c at hac
  have hc : (c:ℤ) ≤ D := by
    have h1 : b^2 ≤ (a:ℤ)^2 := sq_le_sq' (by omega) (by omega)
    nlinarith only [h1,hD,mul_le_mul_of_nonneg_left (show (a:ℤ) ≤ c by omega) (show (0:ℤ) ≤ a by omega),
      mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a by omega) (show (0:ℤ) ≤ c by omega)]
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

private theorem residue_four (x : ℤ) :
    x^2 % 4 = 0 ∧ x%2=0 ∨ x^2 % 4 = 1 ∧ x%2=1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega

private theorem h_center {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ r : ℤ, -a < b - 2*a*r ∧ b - 2*a*r ≤ a := by
  use (b+a-1)/(2*a)
  have he := Int.emod_add_mul_ediv (b+a-1) (2*a)
  have h₀ := Int.emod_nonneg (b+a-1) (show 2*a≠0 by omega)
  have h₁ := Int.emod_lt_of_pos (b+a-1) (show 0<2*a by omega)
  constructor <;> omega

private def Pr (a b c : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1

private theorem pr_gcd {a b c : ℤ} (h : Pr a b c) :
    Int.gcd a (Int.gcd b c) = 1 := by
  have ha := Int.gcd_dvd_left a (Int.gcd b c)
  have hd := Int.gcd_dvd_right a (Int.gcd b c)
  have he := h _ ha (hd.trans (Int.gcd_dvd_left b c)) (hd.trans (Int.gcd_dvd_right b c))
  exact Nat.dvd_one.mp (by exact_mod_cast he)

private theorem shift_pr {a b c : ℤ} (h : Pr a b c) (r : ℤ) :
    Pr a (b-2*a*r) (c-b*r+a*r^2) := by
  intro d ha hb hc
  have hb' : d ∣ b := by
    have := dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
    rwa [sub_add_cancel] at this
  have hc' : d ∣ c := by
    have := dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
    rwa [add_sub_cancel_right,sub_add_cancel] at this
  exact h d ha hb' hc'

private theorem coprime_prime {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem split_aux {n : ℕ} (h4 : n%4=0 ∨ n%4=3)
    {a t : ℤ} (ha : 0 < a) (ho : IsCoprime 2 a)
    (ht : IsCoprime t a) (hd : a ∣ t^2+(n:ℤ)) :
    ∃ b c : ℤ, b^2-4*a*c= -(n:ℤ) ∧ IsCoprime b a ∧ (a ∣ b-t) ∧ -a < b ∧ b ≤ a := by
  have hodd : a%2=1 := by
    obtain ⟨u,v,huv⟩ := ho
    by_contra he
    have hh : (2:ℤ) ∣ a := by omega
    have hi := dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
    rw [huv] at hi
    omega
  let z : ℤ := n%4
  let w := t+a*(t+z)
  have hw : w%2=z%2 := by
    dsimp only [w]
    rw [Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
    omega
  obtain ⟨r,hr⟩ := h_center ha w
  let b := w-2*a*r
  have hb : b%2=z%2 := by unfold b; rw [mul_assoc]; omega
  have hdiv4 : (4:ℤ) ∣ b^2+(n:ℤ) := by
    have := residue_four b
    dsimp only [z] at hb
    omega
  let j := t+z-2*r
  have he : b=t+a*j := by dsimp only [b,w,j]; ring
  have hdiva : a ∣ b^2+(n:ℤ) := by
    rw [show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw [he]; ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hc : IsCoprime (4:ℤ) a := by
    rw [show (4:ℤ)=2^2 by decide]
    exact ho.pow_left
  obtain ⟨c,hc⟩ := hc.mul_dvd hdiv4 hdiva
  refine ⟨b,c,by linarith only [hc],?_,⟨j,by rw [he]; ring⟩,hr⟩
  obtain ⟨u,v,huv⟩ := ht
  exact ⟨u,v-u*j,by rw [he]; linear_combination huv⟩

private theorem pr_cop {a b : ℤ} (h : IsCoprime b a) (c : ℤ) : Pr a b c := by
  intro d ha hb _
  obtain ⟨u,v,h⟩ := h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)


-- The two congruences retain the chosen square root under every unimodular move.
private def Mark (p a b c x y t : ℤ) : Prop :=
  a*x^2+b*x*y+c*y^2=p ∧ IsCoprime x y ∧
  p ∣ 2*a*x+(b+t)*y ∧ p ∣ (b-t)*x+2*c*y

private theorem shear {p a b c x y t : ℤ} (h : Mark p a b c x y t) (r : ℤ) :
    Mark p a (b-2*a*r) (c-b*r+a*r^2) (x+r*y) y t := by
  obtain ⟨hv,⟨u,v,huv⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  refine ⟨?_,⟨u,v-u*r,?_⟩,⟨j,?_⟩,⟨k-r*j,?_⟩⟩
  · linear_combination hv
  · linear_combination huv
  · linear_combination hj
  · linear_combination hk-r*hj

private theorem turn {p a b c x y t : ℤ} (h : Mark p a b c x y t) :
    Mark p c (-b) a (-y) x t := by
  obtain ⟨hv,⟨u,v,huv⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  refine ⟨?_,⟨-v,u,?_⟩,⟨-k,?_⟩,⟨j,?_⟩⟩
  · linear_combination hv
  · linear_combination huv
  · linear_combination -hk
  · linear_combination hj

private def Candidate (n p a : ℕ) (t : ℤ) : Prop :=
  0 < (a:ℤ) ∧ ∃ b c x y : ℤ, b^2-4*(a:ℤ)*c = -(n:ℤ) ∧
    Pr a b c ∧ Mark p a b c x y t

private def Rep (f : ℕ × ℤ × ℕ) (p : ℕ) (t : ℤ) : Prop :=
  ∃ x y : ℤ, Mark p f.1 f.2.1 f.2.2 x y t

private theorem reduce {n p : ℕ} {t : ℤ} (hn : 0 < n) (hex : ∃ a : ℕ, Candidate n p a t) :
    ∃ f ∈ forms n, Rep f p t := by
  classical
  let m := Nat.find hex
  obtain ⟨ha,b,c,x,y,hD,hP,hval⟩ : Candidate n p m t := Nat.find_spec hex
  let a := (m:ℤ)
  let r := (b+a-1)/(2*a)
  let B := b-2*a*r
  have hr : -a < B ∧ B ≤ a := by
    have he := Int.emod_add_mul_ediv (b+a-1) (2*a)
    have h₀ := Int.emod_nonneg (b+a-1) (show 2*a≠0 by dsimp [a]; omega)
    have h₁ := Int.emod_lt_of_pos (b+a-1) (show 0<2*a by dsimp [a]; omega)
    dsimp only [B,r]
    omega
  let C := c-b*r+a*r^2
  let X := x+r*y
  have hd : B^2-4*a*C = -(n:ℤ) := by
    dsimp only [B,C,a]
    linear_combination hD
  have hpr : Pr a B C := shift_pr hP r
  have hv : Mark p a B C X y t := shear hval r
  have hc : 0 < C := by
    by_contra! h
    have hh : 0 < (n:ℤ) := by exact_mod_cast hn
    nlinarith only [hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a from ha.le) h]
  have hmin : a ≤ C := by
    have hcand : Candidate n p C.toNat t := by
      unfold Candidate
      rw [Int.toNat_of_nonneg hc.le]
      refine ⟨hc,-B,a,-y,X,?_,fun d h₁ h₂ h₃ => hpr d h₃ (dvd_neg.mp h₂) h₁,turn hv⟩
      linear_combination hd
    have h := Nat.find_min' hex hcand
    change m ≤ C.toNat at h
    unfold a
    omega
  have done (b' x' y' : ℤ) (hb : b'.natAbs ≤ m) (hs : b'.natAbs=m ∨ a=C → 0 ≤ b')
      (hd' : b'^2-4*a*C= -(n:ℤ)) (hp' : Pr a b' C) (hv' : Mark p a b' C x' y' t) :
      ∃ f ∈ forms n, Rep f p t := by
    refine ⟨(m,b',C.toNat),?_,x',y',?_⟩
    · simp only [forms,Set.mem_ofPred_eq]
      have hgc : Nat.gcd (m:ℤ).natAbs (Nat.gcd b'.natAbs C.natAbs) = 1 := by
        simpa [a,Int.gcd] using pr_gcd hp'
      rw [Int.natAbs_natCast,show C.natAbs=C.toNat by omega] at hgc
      dsimp [a] at hs hmin hd'
      refine ⟨by omega,by omega,hb,fun h => hs (by omega),?_,hgc⟩
      rw [Int.toNat_of_nonneg hc.le]
      linarith only [hd']
    · change Mark p m b' (C.toNat:ℤ) x' y' t
      rwa [Int.toNat_of_nonneg hc.le]
  by_cases h : a=C ∧ B<0
  · have hh := turn hv
    rw [← h.1] at hh
    have hp : Pr a (-B) C := fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
    refine done (-B) (-y) X (by dsimp [a] at hr; omega) (by intro; omega)
      (by rwa [neg_sq]) hp ?_
    rwa [← h.1]
  · exact done B X y (by dsimp [a] at hr; omega) (by dsimp [a] at h hr ⊢; omega) hd hpr hv

private theorem marked_form {n p : ℕ} (hn : 0 < n) (h4 : n%4=0 ∨ n%4=3)
    {t : ℤ} (hp : 0 < (p:ℤ)) (ho : IsCoprime 2 (p:ℤ)) (ht : IsCoprime t (p:ℤ))
    (hd : (p:ℤ) ∣ t^2+n) :
    ∃ f ∈ forms n, Rep f p t := by
  obtain ⟨b,c,hD,hcop,hb,_⟩ := split_aux h4 hp ho ht hd
  refine reduce hn ⟨p,hp,b,c,1,0,hD,pr_cop hcop c,by simp [Mark,hb];exact ⟨1,0,by norm_num⟩⟩

private theorem same_mark {a b c p q x y u v t w : ℤ}
    (h : Mark p a b c x y t) (g : Mark q a b c u v w)
    (hz : x*v-y*u=0) : p=q ∧ p ∣ t-w := by
  obtain ⟨he,⟨j,k,hjk⟩,hl,hr⟩ := h
  obtain ⟨ge,⟨l,m,hlm⟩,gl,gr⟩ := g
  let d := j*u+k*v
  have hd : u=d*x := by
    dsimp [d]
    linear_combination -u*hjk-k*hz
  have hv : v=d*y := by
    dsimp [d]
    linear_combination -v*hjk+j*hz
  have hd1 : d ∣ 1 := ⟨l*x+m*y,by linear_combination -hlm+l*hd+m*hv⟩
  have hd2 : d^2=1 := by
    have ha : d.natAbs ∣ 1 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd1
    have := Nat.dvd_one.mp ha
    rcases (show d=1 ∨ d= -1 by omega) with h|h <;> rw [h] <;> norm_num
  have hpq : p=q := by
    rw [hd,hv] at ge
    linear_combination ge-d^2*he-p*hd2
  rw [← hpq] at gl gr ⊢
  have hu : p ∣ (t-w)*u := by
    have H := dvd_sub gr (dvd_mul_of_dvd_right hr d)
    rw [show (b-w)*u+2*c*v-d*((b-t)*x+2*c*y) = (t-w)*u by rw [hd,hv];ring] at H
    exact H
  have hw : p ∣ (t-w)*v := by
    have H := dvd_sub (dvd_mul_of_dvd_right hl d) gl
    rw [show d*(2*a*x+(b+t)*y)-(2*a*u+(b+w)*v) = (t-w)*v by rw [hd,hv];ring] at H
    exact H
  refine ⟨rfl,?_⟩
  rw [show t-w=l*((t-w)*u)+m*((t-w)*v) by linear_combination -(t-w)*hlm]
  exact dvd_add (dvd_mul_of_dvd_right hu l) (dvd_mul_of_dvd_right hw m)

private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj


private noncomputable def profile (v x : ℝ) : ℝ := 1 - (x/v)^2/2 - (x/v)^4/8

private theorem profile_le {x y : ℝ} (h : x^2 + y^2 ≤ 1) :
    |x| ≤ 1 - y^2/2 - y^4/8 := by
  have he : |x|^2=x^2 := sq_abs x
  have ht : y^2/2 ≤ 1-|x| := by nlinarith only [h,he,sq_nonneg (1-|x|)]
  nlinarith only [h,he,pow_le_pow_left₀ (by positivity) ht 2]

private theorem profile_sum (v : ℝ) (hv : 0 < v) :
    ∑ i ∈ range ⌊v⌋₊, profile v ((i:ℝ)+1) ≤ 97/120*v := by
  have h (k : ℕ) :
      ∑ i ∈ range k, profile v ((i:ℝ)+1) ≤
        (k:ℝ)-k^3/(6*v^2)-k^5/(40*v^4) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ]
      refine (add_le_add_left ih _).trans ?_
      unfold profile
      field_simp
      nlinarith only [show 0 ≤ (k:ℝ)^3 by positivity,
        show 0 ≤ (k:ℝ)^2 by positivity, show 0 ≤ (k:ℝ) by positivity,
        show 0 ≤ (k:ℝ)*v^2 by positivity, sq_nonneg v]
  refine (h _).trans ?_
  set r := (⌊v⌋₊:ℝ)
  have he : 0 ≤ r := by positivity
  have hd : 0 ≤ v-r := sub_nonneg.mpr (Nat.floor_le hv.le)
  field_simp
  have h1 : 0 ≤ (v-r)^5 := by positivity
  have h2 : 0 ≤ (v-r)^4*r := by positivity
  have h3 : 0 ≤ (v-r)^3*r^2 := by positivity
  have h4 : 0 ≤ (v-r)^2*r^3 := by positivity
  have h5 : 0 ≤ (v-r)*r^4 := by positivity
  nlinarith only [h1,h2,h3,h4,h5]

private theorem rows_bound {ι : Type*} (P : Finset ι) (x : ι → ℤ) (y : ι → ℕ)
    (u v c : ℝ) (hu : 0 < u) (hv : 0 < v)
    (he : ∀ i ∈ P, (((x i:ℝ)+c*(y i:ℝ))/u)^2+((y i:ℝ)/v)^2 ≤ 1)
    (hi : ∀ i ∈ P, ∀ j ∈ P, y i=y j → (y i=0 ∨ x i=x j) → i=j) :
    (P.card : ℝ) ≤ 1+v+2*u*(97/120*v) := by
  classical
  have hy (i : ι) (h : i ∈ P) : y i ∈ range (⌊v⌋₊+1) := by
    have H := he i h
    have hy : (y i:ℝ)/v ≤ 1 := by
      nlinarith only [H,sq_nonneg (((x i:ℝ)+c*(y i:ℝ))/u)]
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((div_le_iff₀ hv).mp hy |>.trans_eq (one_mul v))))
  have hz : (P.filter (fun i => y i = 0)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi' j hj'
    obtain ⟨a,b⟩ := mem_filter.mp hi'
    obtain ⟨d,e⟩ := mem_filter.mp hj'
    exact hi i a j d (b.trans e.symm) (.inl b)
  have hr (k : ℕ) (hk : k ∈ range ⌊v⌋₊) :
      ((P.filter (fun i => y i = k+1)).card:ℝ) ≤ 1 + 2*u*profile v (k+1) := by
    let Q := P.filter (fun i => y i=k+1)
    let w := u * profile v (k+1)
    by_cases hQ : Q.Nonempty
    · let f (i : Q) := (x i:ℝ)+c*((k:ℝ)+1)+w
      have g (i : Q) : |(x i:ℝ)+c*((k:ℝ)+1)| ≤ w := by
        obtain ⟨a,b⟩ := mem_filter.mp i.property
        have h := he i a
        rw [b,Nat.cast_succ] at h
        have l := profile_le h
        rw [abs_div,abs_of_pos hu,div_le_iff₀ hu] at l
        simpa [w,profile,mul_comm u] using l
      have hgap (i j : Q) (hij : i ≠ j) : 1 ≤ |f i - f j| := by
        have hx : x i ≠ x j := by
          intro h
          obtain ⟨a,b⟩ := mem_filter.mp i.property
          obtain ⟨d,e⟩ := mem_filter.mp j.property
          exact hij (Subtype.ext (hi _ a _ d (b.trans e.symm) (.inr h)))
        rw [show f i-f j = (x i:ℝ)-x j by unfold f;ring]
        exact_mod_cast (show (1:ℤ) ≤ |x i-x j| from Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hx)))
      have hs := interval_packing (B:=2*w) f
        (fun i => by have h := (abs_le.mp (g i)).1;unfold f;linarith)
        (fun i => by have h := (abs_le.mp (g i)).2;unfold f;linarith) hgap
      rw [Fintype.card_coe] at hs
      have hcard : (Q.card:ℝ) ≤ (⌊2*w⌋₊:ℝ)+1 := by exact_mod_cast hs
      obtain ⟨i,hi'⟩ := hQ
      have hw : 0 ≤ w := (abs_nonneg _).trans (g ⟨i,hi'⟩)
      change (Q.card:ℝ) ≤ 1 + 2*u*profile v (k+1)
      have hl := Nat.floor_le (by positivity : 0 ≤ 2*w)
      unfold w at *
      linarith
    · have h : ((k:ℝ)+1)/v ≤ 1 := by
        have hle : (k:ℝ)+1 ≤ (⌊v⌋₊:ℝ) := by exact_mod_cast mem_range.mp hk
        exact (div_le_one hv).mpr (hle.trans (Nat.floor_le hv.le))
      have he := pow_le_pow_left₀ (by positivity) h 2
      have hh := profile_le (x:=0) (y:=((k:ℝ)+1)/v) (by linarith)
      have hw : 0 ≤ profile v (k+1) := by simpa [profile] using hh
      change (Q.card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hQ,card_empty,Nat.cast_zero]
      positivity
  rw [card_eq_sum_card_fiberwise (s:=P) (f:=y) (t:=range (⌊v⌋₊+1)) hy,
    Nat.cast_sum,sum_range_succ']
  have hh := sum_le_sum hr
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  have hz' : ((P.filter (fun i => y i = 0)).card:ℝ) ≤ 1 := by exact_mod_cast hz
  linarith only [hh,hz',Nat.floor_le hv.le,
    mul_le_mul_of_nonneg_left (profile_sum v hv) (show 0 ≤ 2*u by positivity)]

private theorem form_count_rows {ι : Type*} {n X : ℕ} (hn : 0 < n)
    (hX : Real.sqrt (n:ℝ) / 2 ≤ X) {d : ι → ℕ} {t : ι → ℤ}
    {f : ℕ × ℤ × ℕ} (hf : f ∈ forms n) (P : Finset ι)
    (hp : ∀ i ∈ P, 0 < d i ∧ d i ≤ X) (hr : ∀ i ∈ P, Rep f (d i) (t i))
    (hinj : ∀ i ∈ P, ∀ j ∈ P, d i=d j → (d i:ℤ) ∣ t i-t j → i=j) :
    (P.card : ℝ) ≤ 2*(97/60*(X:ℝ)/Real.sqrt n + 4/5*Real.sqrt (X/Real.sqrt n) + 1/2) := by
  classical
  rcases f with ⟨A,b,C⟩
  let a := (A:ℤ)
  let c := (C:ℤ)
  change ∀ i ∈ P, ∃ x y : ℤ, Mark (d i) a b c x y (t i) at hr
  have hex (i : ι) (hi : i ∈ P) : ∃ x : ℤ, ∃ y : ℕ, Mark (d i) a b c x y (t i) := by
    obtain ⟨x,y,h⟩ := hr i hi
    by_cases h0 : 0 ≤ y
    · exact ⟨x,y.toNat,by rwa [Int.toNat_of_nonneg h0]⟩
    refine ⟨-x,(-y).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    obtain ⟨he,⟨j,k,hk⟩,⟨l,hl⟩,⟨r,hr⟩⟩ := h
    exact ⟨by linear_combination he,⟨-j,-k,by linear_combination hk⟩,
      ⟨-l,by linear_combination -hl⟩,⟨-r,by linear_combination -hr⟩⟩
  choose! x y he using hex
  have ha : 0 < a := by dsimp [a];exact_mod_cast (show 0<A from hf.1)
  have hD : b^2-4*a*c= -(n:ℤ) := by
    have := (show 4*(A:ℤ)*C-b^2=(n:ℤ) from hf.2.2.2.2.1)
    dsimp [a,c]; linarith
  have hbound : 3*a^2 ≤ (n:ℤ) := by
    have h1 : a ≤ c := by dsimp [a,c];exact_mod_cast (show A≤C from hf.2.1)
    have h2 : b.natAbs ≤ A := hf.2.2.1
    have : -a ≤ b ∧ b ≤ a := by unfold a;omega
    nlinarith
  let s := Real.sqrt (n:ℝ)
  let r := Real.sqrt ((a:ℝ)*X)
  have hs : 0 < s := by unfold s;positivity
  have hX0 : 0 < (X:ℝ) := lt_of_lt_of_le (half_pos hs) hX
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hr0 : 0 < r := by unfold r;positivity
  have hs2 : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hr2 : r^2 = (a:ℝ)*X := Real.sq_sqrt (by positivity)
  have har : (a:ℝ) ≤ 16/25*s := by
    have hb : 3*(a:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hbound
    nlinarith only [hb,hs2,ha',hs]
  have hv : 2*r/s ≤ 8/5*Real.sqrt (X/s) := by
    have h2 : (2*r/s)^2 ≤ (8/5*Real.sqrt (X/s))^2 := by
      rw [div_pow,mul_pow,mul_pow,hr2,Real.sq_sqrt (show 0 ≤ (X:ℝ)/s by positivity)]
      field_simp
      linarith only [har]
    exact le_of_sq_le_sq h2 (by positivity)
  apply le_trans (rows_bound P x y (r/a) (2*r/s) ((b:ℝ)/(2*a))
    (by positivity) (by positivity) ?_ ?_)
  · have hmul : 2*(r/a)*(97/120*(2*r/s)) = 2*(97/60*X/s) := by
      field_simp
      nlinarith only [hr2]
    rw [hmul]
    change 1 + 2*r/s + 2*(97/60*X/s) ≤ 2*(97/60*X/s + 4/5*Real.sqrt (X/s) + 1/2)
    linarith only [hv]
  · intro i hi
    have hh : (2*a*x i+b*y i)^2+(y i:ℤ)^2*(n:ℤ) = 4*a*(d i:ℤ) := by
      linear_combination 4*a*(he i hi).1+(y i:ℤ)^2*hD
    have hu : (2*(a:ℝ)*x i+b*y i)^2+(y i:ℝ)^2*n = 4*(a:ℝ)*(d i:ℝ) := by
      exact_mod_cast hh
    have hdi : (d i:ℝ) ≤ X := by exact_mod_cast (hp i hi).2
    field_simp
    nlinarith only [hu,hr2,mul_le_mul_of_nonneg_left hdi ha'.le,
      congrArg (fun z : ℝ => (y i:ℝ)^2*z) hs2]
  · intro i hi j hj hy hx
    obtain ⟨eq,hdiv⟩ := same_mark (he i hi) (he j hj) (by
      rw [hy] at hx ⊢
      rcases hx with h|h <;> simp [h,mul_comm])
    exact hinj i hi j hj (by exact_mod_cast eq) hdiv
theorem count_marks_rows {ι : Type*} {D X : ℕ} (hD : 0 < D) (h4 : D%4=0 ∨ D%4=3)
    (hX : Real.sqrt (D:ℝ) / 2 ≤ X) (P : Finset ι) (d : ι → ℕ) (t : ι → ℤ)
    (hp : ∀ i ∈ P, 0 < d i ∧ d i ≤ X ∧ IsCoprime 2 (d i:ℤ) ∧ IsCoprime (t i) (d i:ℤ) ∧
        (d i:ℤ) ∣ (t i)^2+D)
    (hinj : ∀ i ∈ P, ∀ j ∈ P, d i=d j → (d i:ℤ) ∣ t i-t j → i=j) :
    (P.card : ℝ) ≤ ((forms D).ncard:ℝ)*(2*(97/60*(X:ℝ)/Real.sqrt D + 4/5*Real.sqrt (X/Real.sqrt D) + 1/2)) := by
  classical
  have hex : ∀ i ∈ P, ∃ f ∈ forms D, Rep f (d i) (t i) := by
    intro i hi
    obtain ⟨hi0,_,ho,ht,hd⟩ := hp i hi
    exact marked_form hD h4 (by exact_mod_cast hi0) ho ht hd
  choose! F hF hR using hex
  let L := (forms_finite D).toFinset
  have hh (f : ℕ × ℤ × ℕ) (hf : f ∈ L) :
      ((P.filter (fun i => F i=f)).card : ℝ) ≤ 2*(97/60*(X:ℝ)/Real.sqrt D + 4/5*Real.sqrt (X/Real.sqrt D) + 1/2) := by
    apply form_count_rows hD hX (d:=d) (t:=t) ((Set.Finite.mem_toFinset _).mp hf)
    · intro i hi
      obtain ⟨h0,h1,_⟩ := hp i (mem_filter.mp hi).1
      exact ⟨h0,h1⟩
    · intro i hi
      obtain ⟨hi,hif⟩ := mem_filter.mp hi
      rw [← hif]
      exact hR i hi
    · intro i hi j hj
      exact hinj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  rw [Finset.card_eq_sum_card_fiberwise (s:=P) (f:=F) (t:=L)
    (fun i hi => (Set.Finite.mem_toFinset _).mpr (hF i hi)), Nat.cast_sum]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ (forms_finite D)]

private theorem odd_cop {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : IsCoprime 2 (p:ℤ) := by
  apply coprime_prime hp
  intro hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)


theorem count_split_rows {D X : ℕ} (hD : 0 < D) (h4 : D%4=0 ∨ D%4=3)
    (hX : Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ)) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) :
    (P.card : ℝ) ≤ ((forms D).ncard:ℝ)*(97/60*(X:ℝ)/Real.sqrt D + 4/5*Real.sqrt (X/Real.sqrt D) + 1/2) := by
  classical
  have hex : ∀ i ∈ P, ∃ t : ℤ, ¬ (i:ℤ) ∣ t ∧ (i:ℤ) ∣ t^2+D := by
    intro i hi
    obtain ⟨hpi,ho,_,t,ht,he⟩ := hp i hi
    let : Fact i.Prime := ⟨hpi⟩
    refine ⟨t.val,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using he
  choose! T hT hDiv using hex
  let z (i : ℕ × Bool) := if i.2 then T i.1 else -(T i.1)
  have hf (i : ℕ × Bool) (hi : i ∈ P ×ˢ (univ : Finset Bool)) :
      0 < i.1 ∧ i.1 ≤ X ∧ IsCoprime 2 (i.1:ℤ) ∧ IsCoprime (z i) (i.1:ℤ) ∧
      (i.1:ℤ) ∣ (z i)^2+D := by
    have hi' := (mem_product.mp hi).1
    obtain ⟨hpi,ho,hx,_⟩ := hp _ hi'
    have ht := coprime_prime hpi (hT _ hi')
    refine ⟨hpi.pos,hx,odd_cop hpi (by omega),?_⟩
    dsimp [z]
    split
    · exact ⟨ht,hDiv _ hi'⟩
    · rw [neg_sq]
      exact ⟨ht.neg_left,hDiv _ hi'⟩
  have h := count_marks_rows hD h4 hX (P ×ˢ (univ : Finset Bool)) Prod.fst z hf (by
    rintro ⟨p,b⟩ hi ⟨q,c⟩ hj eq hd
    change p=q at eq
    subst q
    have hi' := (mem_product.mp hi).1
    have hp' := hp p hi'
    have hh : ¬ (p:ℤ) ∣ 2*T p := fun h =>
      hT p hi' ((odd_cop hp'.1 (by have := hp'.2.1; omega)).symm.dvd_of_dvd_mul_left h)
    cases b <;> cases c <;> simp only [z, Bool.false_eq_true, if_false, if_true] at hd ⊢
    · exfalso
      exact hh (dvd_neg.mp (by rw [show -(2*T p)= -T p-T p by ring];exact hd))
    · exfalso
      exact hh (by rw [show 2*T p=T p- -T p by ring];exact hd))
  rw [card_product,Finset.card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]


-- Assign a prescribed local root at each prime, then lift coherently to a.
private theorem lift_all {D : ℕ} (T : ℕ → ℤ) (a : ℕ)
    (ha : 0 < a) (ho : Odd a)
    (hT : ∀ p : ℕ, p.Prime → p ∣ a → IsCoprime (T p) (p:ℤ) ∧ (p:ℤ) ∣ (T p)^2+D) :
    ∃ t : ℤ, IsCoprime t (a:ℤ) ∧ (a:ℤ) ∣ t^2+D ∧
      ∀ p : ℕ, p.Prime → p ∣ a → (p:ℤ) ∣ t-T p := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a = 1
    · subst a
      exact ⟨0,⟨0,1,by norm_num⟩,by simp,fun p hp hd => False.elim (hp.ne_one (Nat.dvd_one.mp hd))⟩
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨b,rfl⟩ := hpa
    have hb : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at ha)
    have hpb : b < p*b := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hb
    have hob : Odd b := (Nat.odd_mul.mp ho).2
    have hop : IsCoprime 2 (p:ℤ) :=
      odd_cop hp (by have := Nat.odd_iff.mp (Nat.odd_mul.mp ho).1; omega)
    obtain ⟨t,ht,hd,hs⟩ := ih b hpb hb hob
      (fun q hq hqb => hT q hq (dvd_mul_of_dvd_right hqb _))
    obtain ⟨htp,hdp⟩ := hT p hp (dvd_mul_right _ _)
    have he : ∃ w : ℤ, (b:ℤ) ∣ w-t ∧ (p:ℤ) ∣ w-T p ∧ (↑(p*b):ℤ) ∣ w^2+D := by
      by_cases hdiv : p ∣ b
      · have hb' : (p:ℤ) ∣ b := by exact_mod_cast hdiv
        have htp' : IsCoprime t (p:ℤ) := by
          obtain ⟨u,v,huv⟩ := ht
          obtain ⟨s,hs⟩ := hb'
          exact ⟨u,v*s,by rw [hs] at huv;linear_combination huv⟩
        obtain ⟨u,v,huv⟩ := hop.mul_left htp'
        obtain ⟨k,hk⟩ := hd
        refine ⟨t-u*k*b,⟨-u*k,by ring⟩,?_,?_⟩
        · rw [show t-u*k*b-T p=t-T p-u*k*b by ring]
          exact dvd_sub (hs p hp hdiv) (dvd_mul_of_dvd_right hb' _)
        · obtain ⟨l,hl⟩ := hb'
          rw [Nat.cast_mul]
          refine ⟨v*k+u^2*k^2*l,?_⟩
          linear_combination hk - k*b*huv + u^2*k^2*b*hl
      · have hc := coprime_prime hp (show ¬(p:ℤ) ∣ b by exact_mod_cast hdiv)
        obtain ⟨j,k,hjk⟩ := (show IsCoprime (b:ℤ) p from hc)
        let w := t+(T p-t)*j*b
        have hwb : (b:ℤ) ∣ w-t := ⟨(T p-t)*j,by dsimp [w];ring⟩
        have hwp : (p:ℤ) ∣ w-T p := ⟨(t-T p)*k,by dsimp [w];linear_combination (T p-t)*hjk⟩
        refine ⟨w,hwb,hwp,?_⟩
        rw [Nat.cast_mul]
        apply hc.symm.mul_dvd
        · rw [show w^2+(D:ℤ)=(T p)^2+D+(w-T p)*(w+T p) by ring]
          exact dvd_add hdp (dvd_mul_of_dvd_left hwp _)
        · rw [show w^2+(D:ℤ)=t^2+D+(w-t)*(w+t) by ring]
          exact dvd_add hd (dvd_mul_of_dvd_left hwb _)
    obtain ⟨w,hw,hw',hwd⟩ := he
    have transport {a u v : ℤ} (h : IsCoprime u a) (he : a ∣ v-u) : IsCoprime v a := by
      obtain ⟨j,k,hjk⟩ := h
      obtain ⟨l,hl⟩ := he
      exact ⟨j,k-j*l,by linear_combination hjk+j*hl⟩
    refine ⟨w,?_,hwd,?_⟩
    · rw [Nat.cast_mul]
      exact (transport htp hw').mul_right (transport ht hw)
    · intro q hq hqpb
      rcases hq.dvd_mul.mp hqpb with hqp|hqb
      · have hqp' := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
        subst q
        exact hw'
      · rw [show w-T q=w-t+(t-T q) by ring]
        exact dvd_add ((show (q:ℤ) ∣ b by exact_mod_cast hqb).trans hw) (hs q hq hqb)

private theorem build_form {D a : ℕ} (ha : 0 < a) (hlt : 4*a^2<D)
    {b c : ℤ} (he : b^2 + D=4*(a:ℤ)*c) (hp : Pr a b c) :
    ∃ f ∈ forms D, f.1 = a ∧ 2*(a:ℤ) ∣ f.2.1-b := by
  obtain ⟨r,hlo,hhi⟩ := h_center (by exact_mod_cast ha : 0<(a:ℤ)) b
  let B := b-2*a*r
  let C := c-b*r+a*r^2
  have hd : 4*(a:ℤ)*C-B^2=D := by
    dsimp [B,C]
    linear_combination -he
  have hc : (a:ℤ)<C := by
    by_contra! h
    have hh : 4*(a:ℤ)^2<D := by exact_mod_cast hlt
    nlinarith only [hd,hh,sq_nonneg B,mul_le_mul_of_nonneg_left h (Int.natCast_nonneg a)]
  have hg : Nat.gcd (a:ℤ).natAbs (Nat.gcd B.natAbs C.natAbs)=1 := by
    simpa [B,C,Int.gcd] using pr_gcd (shift_pr hp r)
  rw [Int.natAbs_natCast,show C.natAbs=C.toNat by omega] at hg
  refine ⟨(a,B,C.toNat),?_,rfl,⟨-r,?_⟩⟩
  · simp only [forms,Set.mem_ofPred_eq]
    refine ⟨ha,by omega,by dsimp [B];omega,?_,?_,hg⟩
    · dsimp [B];omega
    · rwa [Int.toNat_of_nonneg (by omega : 0 ≤ C)]
  · change B-b=2*(a:ℤ)*(-r)
    dsimp [B];ring

private theorem odd_form {D a : ℕ} (h4 : D%4=0 ∨ D%4=3) (ho : Odd a)
    (hlt : 4*a^2<D) {t : ℤ} (ht : IsCoprime t (a:ℤ)) (hd : (a:ℤ) ∣ t^2+D) :
    ∃ f ∈ forms D, f.1 = a ∧ (a:ℤ) ∣ f.2.1-t := by
  have ha : 0<a := by have := Nat.odd_iff.mp ho;omega
  have hc : IsCoprime 2 (a:ℤ) := by exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  obtain ⟨b,c,hb,hp,hbt,_⟩ := split_aux h4 (by exact_mod_cast ha) hc ht hd
  obtain ⟨f,hf,hfa,hfb⟩ := build_form ha hlt (b:=b) (c:=c) (by linarith) (pr_cop hp c)
  refine ⟨f,hf,hfa,?_⟩
  rw [show f.2.1-t=f.2.1-b+(b-t) by ring]
  exact dvd_add ((dvd_mul_left _ _).trans hfb) hbt

private theorem even_form {m a : ℕ} (h4 : m%4=1 ∨ m%4=2) (ho : Odd a)
    (hlt : 4*a^2 < m) {t : ℤ} (ht : IsCoprime t (a:ℤ)) (hd : (a:ℤ) ∣ t^2+m) :
    ∃ f ∈ forms (4*m), f.1 = 2*a ∧ (a:ℤ) ∣ f.2.1-2*t := by
  have ha : 0<a := by have := Nat.odd_iff.mp ho;omega
  have hc : IsCoprime 2 (a:ℤ) := by exact_mod_cast (Nat.coprime_two_left.mpr ho).isCoprime
  let j := t+(m:ℤ)
  let u := t+(a:ℤ)*j
  have hu : u%2=(m:ℤ)%2 := by
    have ha2 : (a:ℤ)%2=1 := by have := Nat.odd_iff.mp ho; omega
    dsimp [u,j]
    rw [Int.add_emod,Int.mul_emod,ha2,one_mul,Int.add_emod t (m:ℤ)]
    omega
  have hu4 : (u^2+(m:ℤ))%4=2 := by have := residue_four u;omega
  have hdiv : (a:ℤ) ∣ u^2+m := by
    rw [show u^2+(m:ℤ)=t^2+m+a*(2*t*j+a*j^2) by dsimp [u];ring]
    exact dvd_add hd (dvd_mul_right _ _)
  obtain ⟨c,he⟩ := hc.mul_dvd (show (2:ℤ) ∣ u^2+m by omega) hdiv
  have hc2 : c%2=1 := by
    have h : (a:ℤ)*c%2=1 := by rw [he,mul_assoc] at hu4;omega
    rw [Int.mul_emod] at h
    by_contra! h'
    rw [show c%2=0 by omega] at h
    norm_num at h
  have hcu : IsCoprime u (a:ℤ) := by
    obtain ⟨x,y,hxy⟩ := ht
    exact ⟨x,y-x*j,by dsimp [u];linear_combination hxy⟩
  have hpr : Pr ((↑(2*a)):ℤ) (2*u) c := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    have h2 : IsCoprime (2:ℤ) c := ⟨-(c/2),1,by omega⟩
    obtain ⟨x,y,hxy⟩ := hc.mul_left hcu
    obtain ⟨v,w,hvw⟩ := h2
    intro d h1 h2 h3
    have hda : d ∣ (a:ℤ) := by
      rw [show (a:ℤ)=v*(2*a)+w*a*c by linear_combination -(a:ℤ)*hvw]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h3 _)
    exact pr_cop ⟨x,y,hxy⟩ c d hda h2 h3
  obtain ⟨f,hf,hfa,hfb⟩ := build_form (show 0<2*a by omega)
    (show 4*(2*a)^2<4*m by nlinarith) (b:=2*u) (c:=c)
    (by push_cast;linear_combination 4*he) hpr
  refine ⟨f,hf,hfa,?_⟩
  obtain ⟨r,hr⟩ := hfb
  push_cast at hr
  exact ⟨4*r+2*j,by dsimp [u] at hr;linear_combination hr⟩

private theorem count_at {m a e : ℕ} (F : Finset (ℕ × ℤ × ℕ)) (ho : Odd a)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0)
    (hm : ∀ t : ℤ, IsCoprime t (a:ℤ) → (a:ℤ) ∣ t^2+m →
      ∃ f ∈ F, f.1=e*a ∧ (a:ℤ) ∣ f.2.1-(e:ℤ)*t)
    (he : e=1 ∨ e=2) : 2^a.primeFactors.card ≤ (F.filter (fun f => f.1=e*a)).card := by
  classical
  have ha : 0 < a := by have := Nat.odd_iff.mp ho;omega
  have ht : ∀ p : ℕ, p.Prime → p ∣ a →
      ∃ t : ℤ, IsCoprime t (p:ℤ) ∧ (p:ℤ) ∣ t^2+m := by
    intro p hp hpa
    obtain ⟨t,ht,hd⟩ := hs p hp hpa
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨t.val,coprime_prime hp ?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using hd
  choose! T hT hd using ht
  let z (S : Finset ℕ) (p : ℕ) := if p ∈ S then T p else -T p
  have hex (S : Finset ℕ) : ∃ f ∈ F, f.1=e*a ∧
      ∀ p ∈ a.primeFactors, (p:ℤ) ∣ f.2.1-e*z S p := by
    have H (p : ℕ) (hp : p.Prime) (hpa : p ∣ a) :
        IsCoprime (z S p) (p:ℤ) ∧ (p:ℤ) ∣ (z S p)^2+m := by
      unfold z
      split
      · exact ⟨hT p hp hpa,hd p hp hpa⟩
      · rw [neg_sq]
        exact ⟨(hT p hp hpa).neg_left,hd p hp hpa⟩
    obtain ⟨t,ht,hd,hz⟩ := lift_all (z S) a ha ho H
    obtain ⟨f,hf,hfa,hft⟩ := hm t ht hd
    refine ⟨f,hf,hfa,?_⟩
    intro p hp
    obtain ⟨hp,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    rw [show f.2.1-e*z S p=f.2.1-e*t+e*(t-z S p) by ring]
    exact dvd_add ((show (p:ℤ) ∣ a by exact_mod_cast hpa).trans hft)
      (dvd_mul_of_dvd_right (hz p hp hpa) _)
  choose g hg hg' hz using hex
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn g
  · intro S _
    exact mem_filter.mpr ⟨hg S,hg' S⟩
  have sub (S U : Finset ℕ) (hS : S ∈ a.primeFactors.powerset) (eq : g S=g U) : S ⊆ U := by
    intro p hp
    by_contra hn
    have hpa := mem_powerset.mp hS hp
    have h1 := hz S p hpa
    have h2 := hz U p hpa
    rw [eq] at h1
    simp only [z,if_pos hp,if_neg hn] at h1 h2
    have h3 := dvd_sub h2 h1
    rw [show (g U).2.1-e*(-T p)-((g U).2.1-e*T p) = (e:ℤ)*(2*T p) by ring] at h3
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hpa
    have hc : IsCoprime 2 (p:ℤ) := odd_cop hp' (by
      intro h
      subst p
      have := Nat.odd_iff.mp ho
      omega)
    have he' : (p:ℤ) ∣ 2*T p := by
      rcases he with rfl|rfl
      · simpa using h3
      · exact hc.symm.dvd_of_dvd_mul_left (by simpa using h3)
    have hdiv := hc.symm.dvd_of_dvd_mul_left he'
    obtain ⟨u,v,huv⟩ := hT p hp' hd'
    have hbad : (p:ℤ) ∣ 1 := huv ▸ dvd_add (dvd_mul_of_dvd_right hdiv u) (dvd_mul_left _ v)
    exact hp'.ne_one (Nat.dvd_one.mp (by exact_mod_cast hbad))
  intro S hS U hU eq
  exact Finset.Subset.antisymm (sub S U hS eq) (sub U S hU eq.symm)

private theorem sum_bound {e : ℕ} (he : 0 < e) (A : Finset ℕ)
    (F : Finset (ℕ × ℤ × ℕ))
    (hf : ∀ a ∈ A, 2^a.primeFactors.card ≤ (F.filter (fun f => f.1=e*a)).card) :
    ∑ a ∈ A, 2^a.primeFactors.card ≤ F.card := by
  let G (a : ℕ) := F.filter (fun f => f.1=e*a)
  have hd : (A : Set ℕ).PairwiseDisjoint G := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro f hfa hfb
    exact hab (Nat.eq_of_mul_eq_mul_left he
      ((mem_filter.mp hfa).2.symm.trans (mem_filter.mp hfb).2))
  apply (Finset.sum_le_sum hf).trans
  change (∑ a ∈ A, (G a).card) ≤ F.card
  rw [← card_biUnion hd]
  apply Finset.card_le_card
  intro f h
  obtain ⟨_,_,hf⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hf).1

private theorem odd_count {D : ℕ} (h4 : D % 4 = 0 ∨ D % 4 = 3)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < D ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) :
    ∑ a ∈ A, 2 ^ a.primeFactors.card ≤
      ((forms_finite D).toFinset.filter (fun f => Odd f.1)).card := by
  apply sum_bound (e:=1) (by decide)
  intro a ha
  obtain ⟨ho,hlt,hs⟩ := hA a ha
  apply count_at _ ho hs _ (Or.inl rfl)
  intro t ht hd
  obtain ⟨f,hf,hfa,hft⟩ := odd_form h4 ho hlt ht hd
  exact ⟨f,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,hfa.symm ▸ ho⟩,
    by simpa using hfa,by simpa using hft⟩

theorem card_forms_ge_sum_pow_two {D : ℕ} (_hD : 4 < D) (h4 : D % 4 = 0 ∨ D % 4 = 3)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < D ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) :
    ∑ a ∈ A, 2 ^ a.primeFactors.card ≤ (forms D).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (forms_finite D)]
  exact (odd_count h4 A hA).trans (card_filter_le _ _)

theorem card_forms_four_ge_two_mul_sum_pow_two {m : ℕ} (_hm : 4 < m) (h4 : m % 4 = 1 ∨ m % 4 = 2)
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    2 * (∑ a ∈ A, 2 ^ a.primeFactors.card) ≤ (forms (4 * m)).ncard := by
  let F := (forms_finite (4*m)).toFinset
  rw [Set.ncard_eq_toFinset_card _ (forms_finite (4*m)),two_mul,
    ← card_filter_add_card_filter_not (s:=F) (fun f => Odd f.1)]
  apply Nat.add_le_add
  · apply odd_count (by omega)
    intro a ha
    obtain ⟨ho,hlt,hs⟩ := hA a ha
    refine ⟨ho,by omega,?_⟩
    intro p hp hpa
    obtain ⟨t,ht,hd⟩ := hs p hp hpa
    let : Fact p.Prime := ⟨hp⟩
    have h2 : (2:ZMod p) ≠ 0 := by
      have hh : ¬p ∣ 2 := by
        intro h
        have := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
        have := Nat.odd_iff.mp ho
        subst p
        omega
      exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp hh)
    exact ⟨2*t,mul_ne_zero h2 ht,by push_cast;linear_combination 4*hd⟩
  · apply sum_bound (e:=2) (by decide)
    intro a ha
    obtain ⟨ho,hlt,hs⟩ := hA a ha
    apply count_at _ ho hs _ (Or.inr rfl)
    intro t ht hd
    obtain ⟨f,hf,hfa,hft⟩ := even_form h4 ho hlt ht hd
    have hn : ¬Odd f.1 := by rw [hfa,Nat.odd_iff];omega
    exact ⟨f,mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hf,hn⟩,hfa,by simpa using hft⟩

end CensusTheory

namespace CensusTheory
open Finset
open scoped Classical

private theorem eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q) : p=q :=
  ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one

private theorem singles {m : ℕ} (hm : 4 < m) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^2 < m ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    (∀ a ∈ insert 1 P, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) ∧
    (∑ a ∈ insert 1 P, 2 ^ a.primeFactors.card) = 1+2*P.card := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨by decide,by simpa using hm, fun p h d => False.elim (h.ne_one (Nat.dvd_one.mp d))⟩
    obtain ⟨h,ho,hlt,hs⟩ := hp a ha
    refine ⟨h.odd_of_ne_two (by omega),hlt,?_⟩
    intro p hp hpa
    rwa [eq_of_dvd hp h hpa]
  · have hnot : 1 ∉ P := fun h => (hp 1 h).1.ne_one rfl
    rw [sum_insert hnot]
    have eq : ∑ p ∈ P, (2:ℕ)^p.primeFactors.card = ∑ _p ∈ P, (2:ℕ) := by
      apply sum_congr rfl
      intro p h
      simp [(hp p h).1.primeFactors]
    rw [eq]
    simp [mul_comm]

private theorem pair_weight {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    let Q := (P ×ˢ P).image (fun z => z.1*z.2)
    2 * P.card^2 ≤ ∑ a ∈ Q, 2 ^ a.primeFactors.card := by
  classical
  intro Q
  let f (z : ℕ × ℕ) := z.1*z.2
  have hh (a : ℕ) (ha : a ∈ Q) :
      2 * ((P ×ˢ P).filter (fun z => f z=a)).card ≤ 2 ^ a.primeFactors.card := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2⟩ := mem_product.mp hpq
    have h := hp p h1
    have g := hp q h2
    have sub : ((P ×ˢ P).filter (fun z => f z=p*q)) ⊆ {(p,q),(q,p)} := by
      rintro ⟨r,s⟩ hmem
      obtain ⟨hm,he⟩ := mem_filter.mp hmem
      change r*s=p*q at he
      have hr := hp r (mem_product.mp hm).1
      have hr' : r ∣ p*q := ⟨s,he.symm⟩
      rcases hr.dvd_mul.mp hr' with hp'|hq'
      · have := eq_of_dvd hr h hp'
        subst r
        have := Nat.eq_of_mul_eq_mul_left h.pos he
        subst s
        simp
      · have := eq_of_dvd hr g hq'
        subst r
        rw [mul_comm p q] at he
        have := Nat.eq_of_mul_eq_mul_left g.pos he
        subst s
        simp
    have H := Nat.mul_le_mul_left 2 (card_le_card sub)
    apply H.trans
    change 2 * ({(p,q),(q,p)} : Finset (ℕ × ℕ)).card ≤ 2 ^ (p*q).primeFactors.card
    rw [Nat.primeFactors_mul h.ne_zero g.ne_zero, h.primeFactors,g.primeFactors]
    by_cases e : p=q
    · subst q; simp
    · simp [e]
  apply le_trans _ (sum_le_sum hh)
  rw [← Finset.mul_sum,← Finset.card_eq_sum_card_fiberwise
    (s:=P ×ˢ P) (t:=Q) (f:=f) (fun z hz => mem_image.mpr ⟨z,hz,rfl⟩),card_product,sq]

theorem smooth_upper {m n : ℕ} (hm : 4 < m)
    (h : (m%8=3 ∧ (forms m).ncard ≤ 2*n) ∨
      ((m%4=1 ∨ m%4=2) ∧ (forms (4*m)).ncard ≤ 4*n))
    (A : Finset ℕ) (hA : ∀ a ∈ A, Odd a ∧ 4 * a ^ 2 < m ∧
      ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) :
    (∑ a ∈ A, 2 ^ a.primeFactors.card) ≤ 2*n := by
  rcases h with ⟨h3,hc⟩|⟨h4,hc⟩
  · exact (card_forms_ge_sum_pow_two hm (by omega) A hA).trans hc
  · have := card_forms_four_ge_two_mul_sum_pow_two hm h4 A hA
    omega

theorem single_count_of_le {m n : ℕ} (hm : 4 < m)
    (h : (m%8=3 ∧ (forms m).ncard ≤ 2*n) ∨
      ((m%4=1 ∨ m%4=2) ∧ (forms (4*m)).ncard ≤ 4*n))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) : P.card < n := by
  obtain ⟨ha,he⟩ := singles hm P hp
  have H := smooth_upper (n:=n) hm h _ ha
  omega

theorem pair_count_of_le {m n : ℕ} (hm : 4 < m)
    (h : (m%8=3 ∧ (forms m).ncard ≤ 2*n) ∨
      ((m%4=1 ∨ m%4=2) ∧ (forms (4*m)).ncard ≤ 4*n))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) : P.card^2+P.card < n := by
  have hp' (p : ℕ) (h : p ∈ P) := (hp p h).1
  obtain ⟨ha,he⟩ := singles hm P (fun p h => by
    obtain ⟨hh,ht,hl,hr⟩ := hp p h
    exact ⟨hh,ht,lt_of_le_of_lt (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_right hh.pos (by decide : 2 ≤ 4))) hl,hr⟩)
  let Q := (P ×ˢ P).image (fun z => z.1*z.2)
  have hw : 2 * P.card^2 ≤ ∑ a ∈ Q, 2 ^ a.primeFactors.card := pair_weight hp'
  have heq : Disjoint (insert 1 P) Q := by
    apply disjoint_left.mpr
    intro a h1 h2
    obtain ⟨⟨p,q⟩,hmem,rfl⟩ := mem_image.mp h2
    obtain ⟨h1',h2'⟩ := mem_product.mp hmem
    have hpp := hp' p h1'
    have hqq := hp' q h2'
    have hd : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hqq.one_lt hpp.pos
    rcases mem_insert.mp h1 with h|h
    · change p*q=1 at h
      have := hpp.one_lt
      omega
    · exact (ne_of_lt hd) (eq_of_dvd hpp (hp' (p*q) h) (dvd_mul_right _ _))
  have H := smooth_upper (n:=n) hm h (insert 1 P ∪ Q) (by
    intro a h
    rcases mem_union.mp h with h|h
    · exact ha a h
    obtain ⟨⟨p,q⟩,hmem,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    obtain ⟨h1',h1o,h1l,h1s⟩ := hp p h1
    obtain ⟨h2',h2o,h2l,h2s⟩ := hp q h2
    refine ⟨(h1'.odd_of_ne_two (by omega)).mul (h2'.odd_of_ne_two (by omega)),?_,?_⟩
    · change 4*(p*q)^2 < m
      nlinarith only [h1l,h2l,sq_nonneg ((p:ℤ)^2-q^2)]
    · intro r hr hrpq
      rcases hr.dvd_mul.mp hrpq with h|h
      · rwa [eq_of_dvd hr h1' h]
      · rwa [eq_of_dvd hr h2' h])
  rw [sum_union heq,he] at H
  omega

theorem single_count_four_of_le {m n : ℕ} (hm : 4 < m)
    (_h4 : m % 4 = 1 ∨ m % 4 = 2) (hcard : (forms (4*m)).ncard ≤ 2*n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4*p^2 < 4*m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (↑(4*m) : ZMod p) = 0) : P.card < n := by
  obtain ⟨ha,he⟩ := singles (m:=4*m) (by omega) P hp
  have H := card_forms_ge_sum_pow_two (by omega) (by omega) _ ha
  omega

end CensusTheory

namespace A095812HighSieve

private def bitsRow (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let r := bitsRow a i
    if i.gcd a == 1 then
      r ||| (1 <<< (8 * ((a - i*i%a)%a)))
    else r

private def repeatRow : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, k, x =>
    if 132133 ≤ k then x else
    repeatRow n (k*2) (x ||| (x <<< (8*k)))

private def alignedAux (a x : ℕ) : ℕ := repeatRow 18 a x

private def spread : List ℕ → ℕ → ℕ
  | [], x => x
  | k::ks, x =>
    let mask := ((1 <<< k)-1)*(((1 <<< 16384)-1)/((1 <<< (16*k))-1))
    let l := x &&& mask
    spread ks (l ||| ((x-l) <<< (7*k)))

private def seeds : List (ℕ × ℕ) := [
  (3,4),
  (5,18),
  (7,104),
  (11,1476),
  (13,5658),
  (17,107286),
  (19,324876),
  (23,8047776),
  (29,332473074),
  (31,1843574856),
  (37,96068509338),
  (41,1870503675702),
  (43,5117392458156),
  (47,136111353015328),
  (53,5310023542746834),
  (59,420134283961986372),
  (61,1662926210933060154),
  (67,85765845717156641196),
  (71,2341131200001827039360),
  (73,9059857384996697084766),
  (79,514530376159922758013128),
  (83,6760295319107447612563812),
  (89,526807005835216593886842678),
  (97,152076272278209298711361952606),
  (101,1550432784880709368503235994226),
  (103,8380836455856367035149074832488),
  (107,112179985842924846443223265477092),
  (109,473022961816146413042658758988474),
  (113,8586949319576899938239170417650582),
  (127,139350668167779336761820312993065358568),
  (131,1985662940215119874157143234197945468228),
  (137,144045494737659012533968429665233398647702),
  (139,431914759906851671601308034168669432894732),
  (149,441852139177177952668163358831104772057793266),
  (151,2429473954415352412444717842260424133705789640),
  (157,126304807362733370595828809000324029340048915994),
  (163,6794957443996417668050837669587491137536135149996),
  (167,181013339435974694075741208770661415061423339512864),
  (173,6959499201072490563778903106400207980707536372360786),
  (179,552607866369935403142157608725246859613752834602044868),
  (181,2211898081514375631961044640985059119846564062529976890),
  (191,3112298630885954003521118275047601051204654059307840063616),
  (193,12141444129520299540464513365627305638510449038044929807326),
  (197,118293807873742757827437296739134280345237452048103702628050),
  (199,689859900829975955051729597038776019041792108751578704025672),
  (211,2014157470533298202126608054738232037295526225931458105041130892),
  (223,11138395139257631897852815586091736290414015717056941602322410126440),
  (227,150758389159511033104196418562246888170620339742540047313791706653028),
  (229,622496887405363581323637999554697472253602734436003095745513373030970),
  (233,11407298157331152343070632129032946256988158338589093115578919345316758),
  (239,876357798311546328251219243675120346018966517018196040004810776234188928),
  (241,3503677951953348316105854456354073289344456812647089274464254465766954878),
  (251,2637660825377031346868885363531621266028704983722635212825565213178590940484),
  (257,189673887108532091883640599555809057228439300247316657175789612993071949523734),
  (263,14226546458069176198032023042718467021541494184028799270590340036974068396246176),
  (269,580539669191279374314387280562189650426427849693336474503682780225423163520019058),
  (271,3259190115169846456872540414679434578635704640529537845814090979581416247183061064),
  (277,169649982235686309130470802228531269774199279225300883921181709875809568356557207194),
  (281,3335512621666647477180763715801135334944612684158658211820507123833350750386829871030),
  (283,9161992179251785624752797416670625890477274150656334494921891104225912490342297260332),
  (293,9248938232079160737261423097449729211062279038682900649748876150083337078455243253204562),
  (307,153683352013887345800762250703118147931732096761373725083292439220014025770508778655167312172),
  (311,4169771355238024536771101352735269027225169714025923732780009673058977075058505978888254523392),
  (313,16017569878755853917349457629960494352338426658084572966766104817661640601391076862541857373022),
  (317,157369238136686112970781192890630969999092085396861042834556831330300265560874800463414770634450),
  (331,2674638999169809141293972205710983744015459598970915636595036542900779016582060177903044237369589132),
  (337,270797398336555998627119313511295496411949204456569064142835694875978510192256662880220307588026561502),
  (347,198204297857339187778096844667733860595990154014957339760036752866037556386018866344462409221350356845028),
  (349,826880766488940389749994088849087325215025223839551146871575989527824718111256954121844499338046920708666),
  (353,15025308521976818203027363667218369523285940328354501943614189557605158215676581093439953044403628748540694),
  (359,1164879457099224208779248118339768151922454679206194142833502522849978931957101668610874259596868066235408512),
  (367,248428380762023347537773310235436756106286910836741082800838694297250822713782004480873325561543280328961563752),
  (373,13441164165595192128075624613497592429017173615966348547562994047754991012683433506518188685411292583009267693210),
  (379,752834702121973650353890975956658622941754737206851251255050269782513012512750471905913173424700944844580498881932),
  (383,19053457925199104785513892977946039222724200816858106034475661493314514649819983438342530680894012800537878426856480),
  (389,781454403109685730892365377736105128167337980101733391188276713931562579849636714889719622034173783002679600368790258),
  (397,223119457432457937267339883389312649333468491895433175102264973351420385548178152819598328051099243883695224555601223194),
  (401,4436140311412247378139563605390312287712527394596350843662283064418223641753432334082160678221054773873778802779382697910),
  (409,1310891794381713504106693705494537642025638899746944271237440210341365622869331803727811484296477256813649651520213421102974),
  (419,986855750423702096875364409586958503906640487286105828126976608960565691965638886215703469596586124261007906184425175239249220),
  (421,3949445622305176386755003133448184876039089337598897863828857360602444246915301673056949163751883592807506464458842357416303290),
  (431,5500955984088266535370172625950018165057784445240411469396868114572918086871106329997061759426587556397911309052291183063720943744),
  (433,21291129190095410600714071351012772155855991784927912779218197902360461665594269956035277204626097521332545348492100200658641566558),
  (439,1219572984407590306611016222243821488826118789758295497483670930121847398864492925167213161136624118451188979597434158379019345760328),
  (443,15692450293437895596513120063123720213046291097126044259356951827466054112161007515613508341847741372886118476451458399851745359202788),
  (449,1248662661423980444914818796674194362036920864455673634208698732411227820431058058246861457398229696367217714426204764181535489585926070),
  (457,359909599818857142715147353490993586009213404814983778920603390482643578515362190085331272383107425747002172966654920655351325885897593822),
  (461,3640530664219605567412746389086058483415677198488266967892158889717636676533318023187884695911330467823771126920858450045985496136039481970),
  (463,19492282208408083654183218142394098949347239401717087483970628079868180132269062799280099020080632154851812622953791639038379851335578713320),
  (467,266229729260604479266870805119062481567866586874717974716922509772395042458748509454675622606922423946188123960689230779936689063722926000484),
  (479,1560668826085719080872671957516165044701077517438456910681683808690490638547508886920798101513537146575482821496784958510279770979570828932947968),
  (487,327023942484821434306157556460061370479016898942235859125268253013748769591048273631361973220693247306506913987858895474251949603068826173977033960),
  (491,4613901919283206387499816487860407253985641972355271923841309534497660849457257414125380668422879935270909834748614516615034617456897671392083576260),
  (499,1000685649205341106070093968514829137009151106238557397333727076583860877628672624223153425492644886372414408701435887198812162531845174637259542936972),
  (503,25342129877600563292664955031214256123652992270141561551718952971596711483149322379841879629302805667254501691444390833301347426107580128599283487900704),
  (509,1025533038267550313520207427128209768984034814279246698253236194501512940806411249929953454429009440699279880643581477714823692554396431549879216566913650),
  (521,5843433010579915215711798107646724145936872674176775772237638400255485012882379873207692159528962356147606937546242455072351767903727337048784891675009167158),
  (523,16188100871773725176880910509413510046645238424152436778948140778516013119206964188964427145436709058663352216446405383943696665574833201810473071726401179948),
  (541,5246160297667842085673338188193032416390508273608155720757062082069556840131393298124271525480351623468542758339621216918371345351456499488478928305505546461090490),
  (547,268016900219001777884560667570041301384401537309064878623438383865666605688546731531531262217947492771830239808810741734625214422224162774003864745511375125188317612),
  (557,277821587933461603909828045001499884811098350068957641318369444226973013325654519486276332797910146928282811378021570339585905419191321176090272563413018846359194404562),
  (563,21107684687933715174037357987409340663349535267378131951959020948693260749576365060107969193656672114660800969312162259693611593646972751154382102199742888438748165751140),
  (569,1659063829035999313243075450200221731197145067949577560751807459144521302817644370226852306627126978169469589308105459831356226785850637659801640145872849310330517749983158),
  (571,4730320785319914021419008804471154364990398221090403599882455943289878572854190797411598667190276982115885427130026895710193078624474772325934781722895248102779204257355148),
  (577,474748658973694026138411130452114725632085280974599609630601646620370205379453795204938022252352132329150415640472733268152774666160769923506288746285575733208674138248387422),
  (587,353818125185810460927834961008633793987721540584093082020837728589688546691003820708346983982861378867490829481409335183054761205837741067026367390879783124827479038756000688484),
  (593,26531585403760249367901020752320831185920134413052066343735978545368784909141530939150834513400712752523716428207037407073873665373384070409344586705652897174008406990993960698646),
  (599,2057407296584237642148867629600229050649541643149429326084862473604153312758372739429349875458638195564748708198813735659087466757997743965283947790142803653405540223299135763138688),
  (601,8229551029413165490795554268041443683741153880664764421001766898578697235242732703259337316371752920122854760811307753758293375370035872212511218969453717301992191379304502328145790),
  (607,439195376150977803012984094956794364913730036691971034978797899567244604534350955595389046453276478042918904481476114068256807986020587583095226930551376787916276573356359448133768296),
  (613,23744397264320266799312803948721867879464808741988583776691725850223827259063121728643059195431745391159156509165806622852503854128912947257052999467433255202962831156822605615835322010),
  (617,449669665083189337758949777672850200333257247745441047905337093044459296266461353362190023439411489168635406954793535563659835212500553156771062883803265224731497826579736019594298379158),
  (619,1347002237274303665571707150800760719539015544853663665495229594171483575588357851760481617824605047237020089575703564144467645103196327984724541561278708618006472312065415483074014018828),
  (631,7579837655041473443162695882346018133104608343087461655972213550248215103345035382124403320292741935421999418709546457168599108518304619442832667906893481111770467069078405137205052142319816),
  (641,7839095484287163602391899792891039108190412879783722733197002673590602847289088612613938982330867894667582543240651533712065738850828461331929740326958973999130546251180803912271146294506254262),
  (643,21495060501278831016358160795063095437429473933746180012598366889816890970186177202040917006062241705580369893241722370731708827448906984350809077065157608835653773079070358692900205391012329772),
  (647,564867476632238181881005014429010949424028752462367868332431907164294648787531640039236617210215304236144410110625728750390283470936971742058868276012017321170060746363311233505406791588429466656),
  (653,22033815902406939930866036849665170223156457762485500723737798419153184718276236271275738187497717595390672109148310247655420394255279744695033071891490446727764750412117962483358395220749198143186),
  (659,1726270500105433282474957396017346434832681188719074521815896730371978400550799830409436460786929564233563261327283558007191803806596261514251977641752232346837969666899845725276019808355378293638596),
  (661,6903894790058236984947187020201267185897693042722056971635978706803352686092946343570579519080980991995525874355938739528568224962232703119145957988102968581205538459902246674816532598736518080879162),
  (673,37907320314899357863023150049987256363849873547696165097844726472027773090709173961476707331841862169631861604161375780627076605273260150311547140057266735927453028027682323531321960644144755715726472158),
  (677,364498472916147391064503209964069559101338566727566843795678427767962713736587561358581523992693721361897017036485034566375291889876716284632468673264068742682672132862537637216205052756655332404475586130),
  (683,27721031896241260203636232442071547331628309112224550974211171060870373354832522645924482290491818832057907569477180318161036603992674389056780776770837705900941225237148457282261480633382077768738364893668),
  (691,6361037007282680140091989450214785796557096614885181980306070974407929337626385123124751159659644860867605467984583149540391842252858488276062812009273497817441467530414362230483828093488954598800005713034508),
  (701,6515086284847265680428496139703365432713734490126317478427942799474206059456617538114623136668025022852823828262719493106722396226063767607202180131841757641692489053878735408971194866702778705049503215795249906),
  (709,1964135672264508109599679007115876984080968634832292332018394712282390536941014186976307206239491601195087394691690439545696774219565423355170993661821076902537218161652437252622572744425806291871021545667388086970),
  (719,2756452249311810425388828383089683743394690345306877650254336215537403499149422053118322988714357080625985518070012743786534886014001122638077560205413455992541125463126782716876123376688720106009000084796209392912384),
  (727,583450017075285123091093037484948323596314209537615412604884750798898786601551502422267849048408149727479976176700722800521363153285590425489770870057978140231321369080429782890925039886595503651002962585179118823283816),
  (733,31211451892423835667537085686448897969395798485287840399390548019584991087515870321343773204886214089512795957400326195114216677552426872452574178448833421196823686498737397845170332686645915928959609563132675994522703386),
  (739,1769491876327328534345129695859844040651489585660219910835388468427879208602328776000822762428704515036989179835601237858750593345968988151162240815291833636507169600081694356721397879631743869749843790937858898958494774668),
  (743,44405787310210303050687090116608300314811468427581778532345733832094448252355183061380526424013423490398463542024415427440692046623016703356919765281215053123480336241326040510862053071325134814113257288750696378167920354464),
  (751,10076710681733168766552469295863295396466014607607272393950055457998165507664152823325198606465034423576468158478604326641007299827731226961033052818891847839189525845974661056306404732211199496755953113421238977047291526043848),
  (757,529980246370053162759240916357713576336489667791677383112446674645890997174366329930520443126465417139806041711417416072093601594563579222131795153684392977112074106316859747572917376239721717807740321794005219810520018272861850),
  (761,10317163521341192314599104732687212672088542516399108233373871696706348841412130550504384030965230611920183209976545998031335355405963327564306607446647093611088210450527503133125346065343179766020338334852562569922176355170977590),
  (769,3078690754209139911544732682417515963188243735669974596585026663852901407704893616447705925830179175615796634279958246010356809715073181784725086757346996230455467505304722613811204696432848209159001184737783836328575084150751467390),
  (773,28897105739454050739314356594178129818849565796845622778346699207090696367977935961367667848329447015388893395218932764508552340428206320527699121480752408165785696135324653466260440944953982672013129804142329654744278934706337336914),
  (787,479754670259603976492651146516793415938755376564584978766521690113257836970601440869672014897295717111839073255308328846244089570325368423000491260748203719048752443242327957505754746872603025804084172143060922522137740546628753120719148),
  (797,484914718164100011023651309337605802060839294630313984067929777926017038130717977950114650072701722275606573456622480229405673840388138745674295309852728847974498441447515663995283562664477875067115812717591789159551666354786810514387496530),
  (809,2931292928209206903010480460319438718647671679016796832536681104209762370709716009040026339266892849344687657483527470943544375701336205855350227479479617349934435257061335450985263997526899501155449377951146023369168948296979482507946865026998),
  (811,8461959276169304210895664467406666929877103622050090753779509323838405534174934326408902295472579136239643363876523434946305200163426420277047618796116157887645373816958360674303022935743653517396267604956706774565812789888455089176631287674124),
  (821,8658223254655860835531380473542010388136608226853882209579555473226013387921504815400637737523201235872991271837257210921167428944072469631880718850284598523845053952596633568071008524420341635426122365753380667491069302538388556080704609653949170),
  (823,45784856822103459557638095348534978189394383567348031959130028090252061130605684928416298882830413664697134325296290642030352880909735188767760735950781916564778370606540774491679119698407780991146735802873063133038106014971130873374835275636301032),
  (827,618636556118031877992972554680256973989197175120319255694256744697453736882947048244200750494540760866469778311958692690823443031919852638503664812594683208809800048623488382287203481513899915580619995147835011168655881815483502714830449949099336164),
  (829,2583491066219075591426260457678234920165900039618638857451305509890596461414540438200857474963410824189236427919738200034599241078345008780005146779482127428349882679652369593764128137729471569146663531196054271973094371900435185655411566769830361658),
  (839,3663513381718460501055717199021930577174122892961411985768770179957660027714169402528772016780411452401758506031739421429803884560524313970816878733663871958791826175157742254722033988466449279429762565329153983721698171758692062656805510682431302281216),
  (853,41486684584832044958973822826367451137153656718037581966287121857265232641491438240144719035796325820727077468228156500906903828245181537613466543641219029611274805012929225874151997139066338935146829934391249657186550798256670880685216135194998674496771610),
  (857,786577967151022545734693162133412735237281599318544628402881460703531300332309051104225469819689455845791267964479744894146934915323915679412878565027004910860537150584766570504731002478642051162060405825007000761088138311831188835131671177246645830799434518),
  (859,2380444979458979555611095085606251931775750845104017931450583078341051610910580837063482662035273814133261186506479388741925098657993387205585854104267768426012283882778327893825496015725972424585081867414353465832804669462114616330428887533887059288354774284),
  (863,58995832936381438669420503204809603359277357031168847707558967106482997753832382857788894352336667424137320892834712541335695696809242131475892264987431409762218915063113457083144626302645091531643670951942016009463957825603772849225156165885284309912406518944),
  (877,703840332960858099950437209270101988906425476227256846089932728400083096642709653859030423925843096591748055892615815315857446388474202876701624685886876544694701460056898883771687955879127868599195754996175426451964151622498396209335483300864844259180744779306650),
  (881,13723581968252277053373963720061228371867424582635129801483453276565841556226565060451955994447704148101384767552506314235105756424534320890385457786599096399207573621420132560099109913086790645528121603086014494487207752732444968256700703797170815646561228325465910),
  (883,37486985803529690850348814897391689721728866445603462489289934911999694279055898231312274370496475582439905079052449137644243324844802785982998256674120736796089632825466267925117730316965200007661425444156166721752647337400065793160623086716847805605341170839067052),
  (887,998532603525633525773690550961934263265856236276186331829276242638485620892770551165006484114971312570068425137131847320614530451918982563618300323120256951508251795944940157358423412729476895563760606152146020393088559701740700755870375945667340792506184559095874592),
  (907,628921193581785575110775860920603082821298682033555090376505209437635199241044991151855687959560413571458906079444276078253242847931557846634225589874620720692900600314817033973113209718940192315821287423865318876890539302198411371501832330313690667993822290184663234648492),
  (911,17166257938795078002298665041023824041714584580681674743095773593237379847141222337635899276403355781953472699769866897474491832441392639475173765862533356859676990788769016005591738129812406907972535741603802776830515633616229262684386225450563091722625364556639866382862464),
  (919,3772335382101396423500521436477280451406520493699388444626220682064321478489198019452853119861147260477753304663848932861067476060649662681554450679099387680978312795585943098706210180116914690769398981342621384681950083312279219927706702302360666625548627205277928725294928072),
  (929,3862291439744691881467918882807626339504668502540265903438336134968358396122864359693353924586750198184333361685732083551153941141976400071444049381771331394527687899500189334775683968030761073035569614909756688658370810597216488517171015818891131681081865168564728930191202389814),
  (937,1114541606646955122943717971372546376134676835453677135424133453176863047355558720237505373364086965106376356903247345456349935498691989792956391069927230168752400611788275645743373374330778538613699414958974507571549338910839784952582736222838343676428433075095694690776335044784990),
  (941,11364641877258922405336360196416748604241937184504384787066999227925445874538231608282289068261588591622397677293701872084268091339189943542440169645142169394842935336153070162720734919576414110251364216846942180412366554985856150622107208754731392545135824004184739556833985133888114),
  (947,821726036299758460238944826138018639894460161083763787430500416546608940822752149414089699240241818212472896600421350465244622634174170657033551043755421208835807705826438826276119121534294063863419875523829045427359391745815718335457483201858499324790518827295032957268398618567420388),
  (953,62919116439551617108475442334480989740867581627354872829070636192438104140459096077827530623682799585496459096408788650536627762099705416237362299583313345483516178947400798821605872449902893845315453860028753181202312861077761161559377897309685032114939189054627967197405218354101740438),
  (967,1021503033179759513713882786264533295025918508282800417627821976909147221739672751304095003208148621067110799515885383941867927100644713982356539676586058959663061936764104646305371724867591742744805788817726605264914348023852856788329878154937476646688989430546611790777835873401397306750184),
  (971,14548457959188956429076756400964276880635519038949401792505126679685267153343439222201855577481400042770132766355322984133564740717349389330978986732117215149051665760365453700170943364774632969785703454265030406081076282987690172926750468068612044536374797804834207436560007346237538853735748),
  (977,1056075668054082304386782709853583924632381344418454056415538361193938689208511942022685432810807414973649543333067155098076751760960719399195856687056600336690360244310276712010388894103601787480584630936502207267451519427099397328543376898030577282276068280282513855711027446530427939623259030),
  (983,79061996445139447621232376735128174693056944516867750821139083312677276876141167704356370529772576479548146394679944290925243093398726099777853589920791683558851209225904778741060723647525329845400789722114329143277300388734884962336906436812425052744096203712132312656456185761225034315982875680),
  (991,17804004244414707934427475284905675966046163395042433369440186543584826039459824746815606968679088426746895402672877658828591263560779745497841727197590483698027784773348963942233250314385581879059587733276310637450835628042000007607260545358424054415204798720296155885640084640822508313615303629000),
  (997,925347461339567538486829032458568397771915932758358376340591485035078751914849895036577553183037470968965970474271961230159401230778681133380717587746327039269961119589322614878144780707642071465818607478120468784934849789347657338352938889083122125789875112254577309562200550458874262832496664737306),
  (1009,5482721237355870856778050748466550750742242844902809639272506481307450043809157529947921632181705319345970718970503607546511115502313091068237909534576432964785812156901556522981159208443248110478931461342722687356213963785757217982565256605066817951483700763126252880378974950575958451340073987600668670),
  (1013,51066988432714429983695496430609419715994618227551484324818532669286030006396423243598046145789734254632733509174750470818336468689436199300605260590976883979892344268820333570956915375378996186070216639550277580514973556013584574565338115293318874685526502162071150458108758647688202528283645896169221714),
  (1019,4053534110116384681200293861503915037932131781899002316914011727908624773695061267505340442546199931372557466907844744892010530253559377300109689296738742829155316145554116012253674456855088275593849762521808688919809685655505752078451347868242111886460321733250954479028766860396426102889866627877542569412),
  (1021,16214093569746873204001298761832170032496238272287608707367345334183117910092357907305152919850764789150143653834943027226091990578842540976875040944463605193873627074066840726455806208013540440495152245761007599351915130677721874823628232006155834525973369222126013423121826169774705872691269746352926743098),
  (1031,22829067849067216711674582931561535135691060552461192122869139544063867405261592986648078962204360644552673322237554914836289028195536620511110370808634215993375810758150200892381785456758176846303086861067779328917244922462625623794033678610164637562852730479400142506064596760787782432363984469442190425866368),
  (1033,89016585689362653511962995828308919452514320666720908919478138027692111382433733907829708865397219895583448787477634430113097012432436328010473542765411123201957581351640670043592845842356241306585319473760784598359607950103678012928603693276023716710256682779158207319946326138011268423916301494161192673825758),
  (1039,5057804316122664561093555707763415793885440270740854051848757632011853857202968020010870607962401761314603825039817127587920798836550464268677987933571417240992113569351731647086122357630892893077035154646555558527326104398919597630596581424754189006980686057162536557686263451460501741401857402538220157457700936),
  (1049,5134601615450213654926706507031298317500681244566248870201170550601215481073751665675146617646105178905806572665735877357231630894288042597337385081450842513475173073587211873926883868284443772754920156239806739944884134570324821079059221233798008229526922201141365191897726720956788642791963253391393209880168705846),
  (1051,14763924185532591373337998054545485217156638789721558771399616641152240132540820432681701224758130646010190977787554420394194148082568409800946303815508077851313949233526884993661348779843788929110325716281652537018802524197116049850834679236841999008829263700783080190689911425337534290078055186485520909743831299468),
  (1061,15309814530020671328554942522420879926676135056261308794230133583796376959298335241880401576515993701747856965718806187545583513009899356417664807502007579802471124627803332069989532855650116810879857342082507614861444730463371765665624681164687603156395160140391057091837147704522411437977413297306218109712061414574834)]

private def table : List (ℕ × ℕ) :=
  seeds.map (fun z => (z.1,spread [1024,512,256,128,64,32,16,8,4,2,1] z.2))

private def total (lo : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p,x)::L => (alignedAux p x >>> (8*(lo%p))) + total lo L

private def ones (len : ℕ) := ((1 <<< (8*len))-1)/255

private def check (lo : ℕ) : Bool :=
  let units := ones 131072
  let guard := units <<< 7
  (total lo table + 78*units) &&& guard == guard

private def run (s : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => check (s+n*131072) && run s n


private def aligned (a : ℕ) : ℕ :=
  repeatRow 18 a (bitsRow a (a/2+1))


private def primes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061]


private def rows (L : List ℕ) := L.map (fun p => (p,bitsRow p (p/2+1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private def table_eq_box : PLift (table = rows primes) := PLift.up (by decide +kernel)
private theorem table_eq : table = rows primes := table_eq_box.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem primes_valid :
    primes.Nodup ∧ primes.all (fun p => decide (2 < p ∧ p ≤ 1061) &&
      (List.range 33).all (fun k => k < 2 || p < k*k || !(p%k == 0))) = true := by
  decide +kernel

private theorem primes_props :
    primes.Nodup ∧ ∀ p ∈ primes, p.Prime ∧ 2 < p ∧ p ≤ 1061 := by
  refine ⟨primes_valid.1, fun p hp => ?_⟩
  have h := List.all_eq_true.mp primes_valid.2 p hp
  obtain ⟨hl,hd⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2,h3⟩ := of_decide_eq_true hl
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,h2,h3⟩
  intro k hk hu hdiv
  have he : k*k ≤ p := (Nat.mul_le_mul hu hu).trans (Nat.sqrt_le p)
  have hh : k < 33 := by nlinarith
  have hw := List.all_eq_true.mp hd k (List.mem_range.mpr hh)
  simp [not_lt.mpr hk, not_lt.mpr he,Nat.dvd_iff_mod_eq_zero.mp hdiv] at hw

open Finset
open scoped Classical

private def digit (x i : ℕ) := x / 256^i % 256

private theorem digit_add {x y i : ℕ} (h : ∀ j ≤ i, digit x j + digit y j < 256) :
    digit (x+y) i = digit x i + digit y i := by
  have aux (k : ℕ) (hk : k ≤ i) :
      (x+y)/256^k = x/256^k+y/256^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul, ih (by omega),
        ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
      have := h k (by omega)
      unfold digit at this
      omega
  unfold digit
  rw [aux i le_rfl]
  have := h i le_rfl
  unfold digit at this
  omega

private theorem digit_scale {x i k : ℕ} (h : ∀ j ≤ i, digit x j ≤ 1) (hk : k < 256) :
    digit (k*x) i = k*digit x i := by
  induction k generalizing i with
  | zero => simp [digit]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,digit_add,ih h (by omega)]
    intro j hj
    rw [ih (fun l hl => h l (hl.trans hj)) (by omega)]
    nlinarith only [h j hj,hk,Nat.mul_le_mul_left k (h j hj)]

private theorem digit_bit (x i j : ℕ) :
    (digit x i).testBit j = (decide (j < 8) && x.testBit (8*i+j)) := by
  rw [digit,show (256:ℕ)=2^8 by decide, ← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

private theorem digit_one {x i : ℕ} (h : ∀ j, x.testBit j = true → 8 ∣ j) :
    digit x i = if x.testBit (8*i) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit]
  by_cases hj : j=0
  · subst j
    by_cases h : x.testBit (8*i) <;> simp [h]
  · have hh : (decide (j < 8) && x.testBit (8*i+j)) = false := by
      by_contra! h'
      have ht : (decide (j < 8) && x.testBit (8*i+j)) = true := by simpa using h'
      obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp ht
      have := h _ he
      have := of_decide_eq_true hl
      omega
    rw [hh]
    split
    · exact (Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide : (1:ℕ)<2) hj)).symm
    · simp


private theorem digit_ones {i len : ℕ} (hi : i < len) : digit (ones len) i = 1 := by
  have h (l : ℕ) : ones (l+1)=1+256*ones l := by
    have H (k : ℕ) : 255 * ones k+1 = 256^k := by
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ,← ih]
        unfold ones at *
        rw [Nat.shiftLeft_eq,one_mul,Nat.mul_succ,pow_add,show (2:ℕ)^8=256 by decide]
        rw [show (2:ℕ)^(8*k)=256^k by rw [pow_mul];rfl,← ih]
        omega
    have h := H (l+1)
    rw [pow_succ,← H l] at h
    omega
  induction i generalizing len with
  | zero =>
    cases len with
    | zero => omega
    | succ k => rw [h,digit,pow_zero]; omega
  | succ i ih =>
    cases len with
    | zero => omega
    | succ k =>
      rw [h,digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<256),
        show (1:ℕ)/256=0 by decide,zero_add]
      exact ih (by omega)

private theorem check_guard {x i len : ℕ} (hi : i < len)
    (h : x &&& (ones len <<< 7) == ones len <<< 7) : 128 ≤ digit x i := by
  have hd : (ones len).testBit (8*i)=true := by
    have := digit_bit (ones len) i 0
    rw [digit_ones hi] at this
    simpa using this.symm
  have hb := congrArg (fun z : ℕ => z.testBit (8*i+7)) (eq_of_beq h)
  rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hb
  have he : x.testBit (8*i+7) = true := by simpa [hd] using hb
  have hh := digit_bit x i 7
  rw [he,Nat.testBit_eq_decide_div_mod_eq] at hh
  have hh' : digit x i / 128 % 2 = 1 := of_decide_eq_true hh
  omega

private theorem repeatRow_bit {a : ℕ} (f k x j : ℕ) (hk : a ∣ k)
    (h : (repeatRow f k x).testBit j = true) :
    ∃ r : ℕ, x.testBit r = true ∧ ∃ q : ℕ, j=r+8*(a*q) := by
  induction f generalizing k x with
  | zero => exact ⟨j,h,0,by ring⟩
  | succ f ih =>
    rw [repeatRow] at h
    split at h
    · exact ⟨j,h,0,by ring⟩
    · obtain ⟨r,hr,q,hq⟩ := ih (k*2) _ (dvd_mul_of_dvd_left hk 2) h
      rw [Nat.testBit_or,Bool.or_eq_true] at hr
      rcases hr with h|h
      · exact ⟨r,h,q,hq⟩
      · rw [Nat.testBit_shiftLeft] at h
        obtain ⟨h0,h⟩ := Bool.and_eq_true_iff.mp h
        have hk0 := of_decide_eq_true h0
        · obtain ⟨u,hu⟩ := hk
          refine ⟨r-8*k,h,u+q,?_⟩
          rw [mul_add,← hu]
          omega

private theorem bitsRow_bit {a : ℕ} (_ha : 0 < a) (n j : ℕ)
    (h : (bitsRow a n).testBit j = true) :
    ∃ t : ℕ, t.gcd a=1 ∧ j=8*((a-t*t%a)%a) := by
  induction n with
  | zero => simp [bitsRow] at h
  | succ n ih =>
    rw [bitsRow] at h
    split at h
    · rename_i hcop
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
        exact ⟨n,eq_of_beq hcop,(of_decide_eq_true h).symm⟩
    · exact ih h

private theorem field_hit {a lo i : ℕ} (ha : 0 < a)
    (h : ((aligned a) >>> (8*(lo%a))).testBit (8*i) = true) :
    ∀ p : ℕ, p.Prime → p ∣ a → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((lo+i : ℕ) : ZMod p) = 0 := by
  rw [Nat.testBit_shiftRight] at h
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 18 a _ _ (dvd_refl a) h
  obtain ⟨t,ht,he⟩ := bitsRow_bit ha _ _ hr
  have heq : lo%a+i = (a-t*t%a)%a + a*q := by omega
  have hd : a ∣ t*t+(lo+i) := by
    have hu := Nat.mod_add_div (t*t) a
    have hv := Nat.mod_add_div lo a
    have hw := Nat.mod_add_div (a-t*t%a) a
    have hr := Nat.mod_lt (t*t) ha
    rw [Nat.dvd_iff_mod_eq_zero]
    have ht' : t*t+(lo+i)+a*((a-t*t%a)/a)=a*(1+t*t/a+lo/a+q) := by
      simp only [mul_add, mul_one]
      omega
    have he := congrArg (· % a) ht'
    simpa using he
  intro p hp hpa
  have hcop := Nat.Coprime.of_dvd_right hpa (show Nat.Coprime t a from ht)
  refine ⟨t,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  · have := (ZMod.natCast_eq_zero_iff _ _).mpr (hpa.trans hd)
    simpa [sq] using this

private theorem field_digit {a : ℕ} (ha : 0 < a) (lo i : ℕ) :
    digit (aligned a >>> (8*(lo%a))) i =
      if (aligned a >>> (8*(lo%a))).testBit (8*i) then 1 else 0 := by
  apply digit_one
  intro j hj
  rw [Nat.testBit_shiftRight] at hj
  obtain ⟨r,hr,q,hq⟩ := repeatRow_bit 18 a _ _ (dvd_refl a) hj
  obtain ⟨t,_,he⟩ := bitsRow_bit ha _ _ hr
  omega


private def usable (m p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧ ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0

private theorem total_count {lo : ℕ} (hlo : 4502884 < lo)
    (L : List ℕ) (hl : L.length ≤ 177) (hn : L.Nodup)
    (hp : ∀ p ∈ L, p.Prime ∧ 2 < p ∧ p ≤ 1061) (i : ℕ) :
    digit (total lo (rows L)) i ≤ L.length ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ L ∧ usable (lo+i) p) ∧
        digit (total lo (rows L)) i ≤ P.card := by
  induction L generalizing i with
  | nil => exact ⟨by simp [rows,total,digit],∅,by simp,by simp [rows,total,digit]⟩
  | cons p L ih =>
    rw [List.nodup_cons] at hn
    rw [List.length_cons] at hl ⊢
    obtain ⟨hpp,hp2,hp7⟩ := hp p (by simp)
    have ht := ih (by omega) hn.2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    let x := aligned p >>> (8*(lo%p))
    have hx (j : ℕ) : digit x j ≤ 1 := by
      unfold x
      rw [field_digit hpp.pos]
      split <;> omega
    obtain ⟨ha,P,hP,hb⟩ := ht i
    have he : digit (total lo (rows (p::L))) i =
        digit x i + digit (total lo (rows L)) i := by
      change digit (x + total lo (rows L)) i = _
      apply digit_add
      intro j _
      have := hx j
      have := (ht j).1
      omega
    rw [he]
    have := hx i
    refine ⟨by omega,?_⟩
    have hsub (q : ℕ) (hq : q ∈ P) : q ∈ p::L ∧ usable (lo+i) q :=
      ⟨List.mem_cons_of_mem _ (hP q hq).1,(hP q hq).2⟩
    by_cases h : x.testBit (8*i) = true
    · have hnot : p ∉ P := fun H => hn.1 (hP p H).1
      refine ⟨insert p P,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · refine ⟨by simp,hpp,hp2,?_,field_hit hpp.pos h _ hpp (dvd_refl _)⟩
          have := Nat.pow_le_pow_left hp7 2
          omega
        · exact hsub q hq
      · rw [card_insert_of_notMem hnot]
        omega
    · refine ⟨P,hsub,?_⟩
      unfold x at h ⊢
      rwa [field_digit hpp.pos,if_neg h,zero_add]

private def covers (l u : ℕ) : Prop :=
  ∀ m : ℕ, 4502884 < m → l ≤ m → m < u →
    ∃ P : Finset ℕ, (∀ p ∈ P, usable m p) ∧ 50 ≤ P.card

set_option maxRecDepth 16384 in
private theorem check_sound {lo : ℕ} (hlo : 4502884 < lo) (h : check lo = true) :
    covers lo (lo+131072) := by
  intro m _ hl hu
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : i < 131072 := by omega
  unfold check at h
  rw [table_eq] at h
  have H := check_guard hi h
  have ht := total_count hlo primes (by decide +kernel) primes_props.1 primes_props.2
  have hb (j : ℕ) (hj : j < 131072) : digit (78*ones 131072) j = 78 := by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by decide),digit_ones hj,mul_one]
  rw [digit_add,hb i hi] at H
  · obtain ⟨_,P,hP,hc⟩ := ht i
    exact ⟨P,fun p hp => (hP p hp).2,by omega⟩
  · intro j hj
    rw [hb j (hj.trans_lt hi)]
    have := (ht j).1
    have : primes.length = 177 := by decide +kernel
    omega

private theorem join {l m u : ℕ} (a : covers l m) (b : covers m u) : covers l u := by
  intro k hk hl hu
  by_cases h : k < m
  · exact a k hk hl h
  · exact b k hk (by omega) hu

private theorem run_sound {s n : ℕ} (hs : 4502884 < s) (h : run s n = true) :
    covers s (s+n*131072) := by
  induction n with
  | zero =>
    intro k _ h1 h2
    omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact join (ih h.2) (check_sound (by omega) h.1)

private theorem step (j : ℕ) (h : run (4502885+j*3145728) 24 = true) :
    covers (4502885+j*3145728) (4502885+(j+1)*3145728) := by
  rw [show 4502885+(j+1)*3145728=4502885+j*3145728+24*131072 by omega]
  exact run_sound (by omega) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def compute_box : PLift (covers 4502885 476362085) := PLift.up (by
  have b0 := step 0 (by decide +kernel)
  have b1 := step 1 (by decide +kernel)
  have b2 := step 2 (by decide +kernel)
  have b3 := step 3 (by decide +kernel)
  have b4 := step 4 (by decide +kernel)
  have b5 := step 5 (by decide +kernel)
  have b6 := step 6 (by decide +kernel)
  have b7 := step 7 (by decide +kernel)
  have b8 := step 8 (by decide +kernel)
  have b9 := step 9 (by decide +kernel)
  have b10 := step 10 (by decide +kernel)
  have b11 := step 11 (by decide +kernel)
  have b12 := step 12 (by decide +kernel)
  have b13 := step 13 (by decide +kernel)
  have b14 := step 14 (by decide +kernel)
  have b15 := step 15 (by decide +kernel)
  have b16 := step 16 (by decide +kernel)
  have b17 := step 17 (by decide +kernel)
  have b18 := step 18 (by decide +kernel)
  have b19 := step 19 (by decide +kernel)
  have b20 := step 20 (by decide +kernel)
  have b21 := step 21 (by decide +kernel)
  have b22 := step 22 (by decide +kernel)
  have b23 := step 23 (by decide +kernel)
  have b24 := step 24 (by decide +kernel)
  have b25 := step 25 (by decide +kernel)
  have b26 := step 26 (by decide +kernel)
  have b27 := step 27 (by decide +kernel)
  have b28 := step 28 (by decide +kernel)
  have b29 := step 29 (by decide +kernel)
  have b30 := step 30 (by decide +kernel)
  have b31 := step 31 (by decide +kernel)
  have b32 := step 32 (by decide +kernel)
  have b33 := step 33 (by decide +kernel)
  have b34 := step 34 (by decide +kernel)
  have b35 := step 35 (by decide +kernel)
  have b36 := step 36 (by decide +kernel)
  have b37 := step 37 (by decide +kernel)
  have b38 := step 38 (by decide +kernel)
  have b39 := step 39 (by decide +kernel)
  have b40 := step 40 (by decide +kernel)
  have b41 := step 41 (by decide +kernel)
  have b42 := step 42 (by decide +kernel)
  have b43 := step 43 (by decide +kernel)
  have b44 := step 44 (by decide +kernel)
  have b45 := step 45 (by decide +kernel)
  have b46 := step 46 (by decide +kernel)
  have b47 := step 47 (by decide +kernel)
  have b48 := step 48 (by decide +kernel)
  have b49 := step 49 (by decide +kernel)
  have b50 := step 50 (by decide +kernel)
  have b51 := step 51 (by decide +kernel)
  have b52 := step 52 (by decide +kernel)
  have b53 := step 53 (by decide +kernel)
  have b54 := step 54 (by decide +kernel)
  have b55 := step 55 (by decide +kernel)
  have b56 := step 56 (by decide +kernel)
  have b57 := step 57 (by decide +kernel)
  have b58 := step 58 (by decide +kernel)
  have b59 := step 59 (by decide +kernel)
  have b60 := step 60 (by decide +kernel)
  have b61 := step 61 (by decide +kernel)
  have b62 := step 62 (by decide +kernel)
  have b63 := step 63 (by decide +kernel)
  have b64 := step 64 (by decide +kernel)
  have b65 := step 65 (by decide +kernel)
  have b66 := step 66 (by decide +kernel)
  have b67 := step 67 (by decide +kernel)
  have b68 := step 68 (by decide +kernel)
  have b69 := step 69 (by decide +kernel)
  have b70 := step 70 (by decide +kernel)
  have b71 := step 71 (by decide +kernel)
  have b72 := step 72 (by decide +kernel)
  have b73 := step 73 (by decide +kernel)
  have b74 := step 74 (by decide +kernel)
  have b75 := step 75 (by decide +kernel)
  have b76 := step 76 (by decide +kernel)
  have b77 := step 77 (by decide +kernel)
  have b78 := step 78 (by decide +kernel)
  have b79 := step 79 (by decide +kernel)
  have b80 := step 80 (by decide +kernel)
  have b81 := step 81 (by decide +kernel)
  have b82 := step 82 (by decide +kernel)
  have b83 := step 83 (by decide +kernel)
  have b84 := step 84 (by decide +kernel)
  have b85 := step 85 (by decide +kernel)
  have b86 := step 86 (by decide +kernel)
  have b87 := step 87 (by decide +kernel)
  have b88 := step 88 (by decide +kernel)
  have b89 := step 89 (by decide +kernel)
  have b90 := step 90 (by decide +kernel)
  have b91 := step 91 (by decide +kernel)
  have b92 := step 92 (by decide +kernel)
  have b93 := step 93 (by decide +kernel)
  have b94 := step 94 (by decide +kernel)
  have b95 := step 95 (by decide +kernel)
  have b96 := step 96 (by decide +kernel)
  have b97 := step 97 (by decide +kernel)
  have b98 := step 98 (by decide +kernel)
  have b99 := step 99 (by decide +kernel)
  have b100 := step 100 (by decide +kernel)
  have b101 := step 101 (by decide +kernel)
  have b102 := step 102 (by decide +kernel)
  have b103 := step 103 (by decide +kernel)
  have b104 := step 104 (by decide +kernel)
  have b105 := step 105 (by decide +kernel)
  have b106 := step 106 (by decide +kernel)
  have b107 := step 107 (by decide +kernel)
  have b108 := step 108 (by decide +kernel)
  have b109 := step 109 (by decide +kernel)
  have b110 := step 110 (by decide +kernel)
  have b111 := step 111 (by decide +kernel)
  have b112 := step 112 (by decide +kernel)
  have b113 := step 113 (by decide +kernel)
  have b114 := step 114 (by decide +kernel)
  have b115 := step 115 (by decide +kernel)
  have b116 := step 116 (by decide +kernel)
  have b117 := step 117 (by decide +kernel)
  have b118 := step 118 (by decide +kernel)
  have b119 := step 119 (by decide +kernel)
  have b120 := step 120 (by decide +kernel)
  have b121 := step 121 (by decide +kernel)
  have b122 := step 122 (by decide +kernel)
  have b123 := step 123 (by decide +kernel)
  have b124 := step 124 (by decide +kernel)
  have b125 := step 125 (by decide +kernel)
  have b126 := step 126 (by decide +kernel)
  have b127 := step 127 (by decide +kernel)
  have b128 := step 128 (by decide +kernel)
  have b129 := step 129 (by decide +kernel)
  have b130 := step 130 (by decide +kernel)
  have b131 := step 131 (by decide +kernel)
  have b132 := step 132 (by decide +kernel)
  have b133 := step 133 (by decide +kernel)
  have b134 := step 134 (by decide +kernel)
  have b135 := step 135 (by decide +kernel)
  have b136 := step 136 (by decide +kernel)
  have b137 := step 137 (by decide +kernel)
  have b138 := step 138 (by decide +kernel)
  have b139 := step 139 (by decide +kernel)
  have b140 := step 140 (by decide +kernel)
  have b141 := step 141 (by decide +kernel)
  have b142 := step 142 (by decide +kernel)
  have b143 := step 143 (by decide +kernel)
  have b144 := step 144 (by decide +kernel)
  have b145 := step 145 (by decide +kernel)
  have b146 := step 146 (by decide +kernel)
  have b147 := step 147 (by decide +kernel)
  have b148 := step 148 (by decide +kernel)
  have b149 := step 149 (by decide +kernel)
  exact (join (join (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63)))))) (join (join (join (join (join (join b64 b65) (join b66 b67)) (join (join b68 b69) (join b70 b71))) (join (join (join b72 b73) (join b74 b75)) (join (join b76 b77) (join b78 b79)))) (join (join (join (join b80 b81) (join b82 b83)) (join (join b84 b85) (join b86 b87))) (join (join (join b88 b89) (join b90 b91)) (join (join b92 b93) (join b94 b95))))) (join (join (join (join (join b96 b97) (join b98 b99)) (join (join b100 b101) (join b102 b103))) (join (join (join b104 b105) (join b106 b107)) (join (join b108 b109) (join b110 b111)))) (join (join (join (join b112 b113) (join b114 b115)) (join (join b116 b117) (join b118 b119))) (join (join (join b120 b121) (join b122 b123)) (join (join b124 b125) (join b126 b127))))))) (join (join (join (join (join b128 b129) (join b130 b131)) (join (join b132 b133) (join b134 b135))) (join (join (join b136 b137) (join b138 b139)) (join (join b140 b141) (join b142 b143)))) (join (join (join b144 b145) (join b146 b147)) (join b148 b149)))))
private theorem compute : covers 4502885 476362085 := compute_box.down

theorem high_range_false {m : ℕ} (hlo : 4502884 < m) (hhi : m ≤ 475000000)
    (hsingle49 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
       ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 49) : False := by
  obtain ⟨P,hP,hc⟩ := compute m hlo (by omega) (by omega)
  have := hsingle49 P hP
  omega


/-! Mid-range `(147456, 4502884]` extension for OEIS A096017 (`≥ 9` split primes with `4*p^2 < m`). -/

private theorem total_count_gen {lo pmax : ℕ} (hbound : 4 * pmax ^ 2 < lo)
    (L : List ℕ) (hl : L.length ≤ 120) (hn : L.Nodup)
    (hp : ∀ p ∈ L, p.Prime ∧ 2 < p ∧ p ≤ pmax) (i : ℕ) :
    digit (total lo (rows L)) i ≤ L.length ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ L ∧ usable (lo + i) p) ∧
        digit (total lo (rows L)) i ≤ P.card := by
  induction L generalizing i with
  | nil => exact ⟨by simp [rows, total, digit], ∅, by simp, by simp [rows, total, digit]⟩
  | cons p L ih =>
    rw [List.nodup_cons] at hn
    rw [List.length_cons] at hl ⊢
    obtain ⟨hpp, hp2, hpmax⟩ := hp p (by simp)
    have ht := ih (by omega) hn.2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    let x := aligned p >>> (8 * (lo % p))
    have hx (j : ℕ) : digit x j ≤ 1 := by
      unfold x
      rw [field_digit hpp.pos]
      split <;> omega
    obtain ⟨ha, P, hP, hb⟩ := ht i
    have he : digit (total lo (rows (p :: L))) i =
        digit x i + digit (total lo (rows L)) i := by
      change digit (x + total lo (rows L)) i = _
      apply digit_add
      intro j _
      have := hx j
      have := (ht j).1
      omega
    rw [he]
    have := hx i
    refine ⟨by omega, ?_⟩
    have hsub (q : ℕ) (hq : q ∈ P) : q ∈ p :: L ∧ usable (lo + i) q :=
      ⟨List.mem_cons_of_mem _ (hP q hq).1, (hP q hq).2⟩
    by_cases h : x.testBit (8 * i) = true
    · have hnot : p ∉ P := fun H => hn.1 (hP p H).1
      refine ⟨insert p P, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · refine ⟨by simp, hpp, hp2, ?_, field_hit hpp.pos h _ hpp (dvd_refl _)⟩
          have := Nat.pow_le_pow_left hpmax 2
          omega
        · exact hsub q hq
      · rw [card_insert_of_notMem hnot]
        omega
    · refine ⟨P, hsub, ?_⟩
      unfold x at h ⊢
      rwa [field_digit hpp.pos, if_neg h, zero_add]

private def coversMid (l u : ℕ) : Prop :=
  ∀ m : ℕ, l ≤ m → m < u → m ≠ 190513 →
    ∃ P : Finset ℕ, (∀ p ∈ P, usable m p) ∧ 9 ≤ P.card

private theorem joinMid {l m u : ℕ} (a : coversMid l m) (b : coversMid m u) : coversMid l u := by
  intro k hl hu hne
  by_cases h : k < m
  · exact a k hl h hne
  · exact b k (by omega) hu hne

private def checkK (k lo : ℕ) : Bool :=
  let units := ones 131072
  let guard := units <<< 7
  (total lo (table.take k) + 119 * units) &&& guard == guard

private def check42Exc : Bool :=
  let units := ones 131072
  let guard := units <<< 7
  (total 147457 (table.take 42) + 119 * units + (1 <<< (8 * 43056))) &&& guard == guard

private def runK (k s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkK k (s + n * 131072) && runK k s n

private theorem table_take_eq (k : ℕ) : table.take k = rows (primes.take k) := by
  rw [table_eq]; unfold rows; rw [List.map_take]

private theorem primes_take_props {k pmax : ℕ}
    (hb : (primes.take k).all (fun p => decide (p ≤ pmax)) = true) :
    (primes.take k).Nodup ∧ ∀ p ∈ primes.take k, p.Prime ∧ 2 < p ∧ p ≤ pmax := by
  refine ⟨primes_props.1.sublist (List.take_sublist k primes), fun p hp => ?_⟩
  have h1 := primes_props.2 p (List.mem_of_mem_take hp)
  have h2 := of_decide_eq_true (List.all_eq_true.mp hb p hp)
  exact ⟨h1.1, h1.2.1, h2⟩

private theorem checkK_sound {k pmax lo : ℕ} (hk : k ≤ 120)
    (hbound : 4 * pmax ^ 2 < lo)
    (hb : (primes.take k).all (fun p => decide (p ≤ pmax)) = true)
    (h : checkK k lo = true) : coversMid lo (lo + 131072) := by
  intro m hl hu _
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : i < 131072 := by omega
  unfold checkK at h
  rw [table_take_eq] at h
  have H := check_guard hi h
  have hlen : (primes.take k).length ≤ 120 := (List.length_take_le k primes).trans hk
  have hp := primes_take_props hb
  have ht := total_count_gen hbound (primes.take k) hlen hp.1 hp.2
  have h119 (j : ℕ) (hj : j < 131072) : digit (119 * ones 131072) j = 119 := by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by decide), digit_ones hj, mul_one]
  rw [digit_add, h119 i hi] at H
  · obtain ⟨_, P, hP, hc⟩ := ht i
    exact ⟨P, fun p hp => (hP p hp).2, by omega⟩
  · intro j hj
    rw [h119 j (hj.trans_lt hi)]
    have := (ht j).1
    omega

private theorem runK_sound {k pmax s n : ℕ} (hk : k ≤ 120)
    (hbound : 4 * pmax ^ 2 < s)
    (hb : (primes.take k).all (fun p => decide (p ≤ pmax)) = true)
    (h : runK k s n = true) : coversMid s (s + n * 131072) := by
  induction n with
  | zero => intro m h1 h2 _; omega
  | succ n ih =>
    rw [runK, Bool.and_eq_true] at h
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact joinMid (ih h.2) (checkK_sound hk (by omega) hb h.1)

private theorem check42Exc_sound (h : check42Exc = true) : coversMid 147457 (147457 + 131072) := by
  intro m hl hu hne
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hi : i < 131072 := by omega
  have hine : i ≠ 43056 := by omega
  unfold check42Exc at h
  rw [table_take_eq] at h
  have H := check_guard hi h
  have hlen : (primes.take 42).length ≤ 120 := by decide +kernel
  have hb42 : (primes.take 42).all (fun p => decide (p ≤ 191)) = true := by decide +kernel
  have hp := primes_take_props hb42
  have ht := total_count_gen (lo := 147457) (pmax := 191) (by decide) (primes.take 42) hlen hp.1 hp.2
  have h119 (j : ℕ) (hj : j < 131072) : digit (119 * ones 131072) j = 119 := by
    rw [digit_scale (fun l hl => (digit_ones (hl.trans_lt hj)).le) (by decide), digit_ones hj, mul_one]
  have hexc_general (k j : ℕ) : digit (1 <<< (8 * k)) j = if j = k then 1 else 0 := by
    have h1 : ∀ b, (1 <<< (8 * k)).testBit b = true → 8 ∣ b := by
      intro b hb
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hb
      have := of_decide_eq_true hb
      omega
    rw [digit_one h1, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj, show 8 * k ≠ 8 * j by omega]
  have hexc_digit := hexc_general 43056
  have hadd1 : ∀ j ≤ i, digit (total 147457 (rows (primes.take 42)) + 119 * ones 131072) j +
      digit (1 <<< (8 * 43056)) j < 256 := by
    intro j hj
    have hd1 : digit (total 147457 (rows (primes.take 42)) + 119 * ones 131072) j =
        digit (total 147457 (rows (primes.take 42))) j + 119 := by
      rw [digit_add, h119 j (hj.trans_lt hi)]
      intro l hl
      rw [h119 l (hl.trans_lt (hj.trans_lt hi))]
      have := (ht l).1
      omega
    rw [hd1, hexc_digit]
    have := (ht j).1
    split <;> omega
  rw [digit_add hadd1, hexc_digit, if_neg hine, add_zero] at H
  rw [digit_add, h119 i hi] at H
  · obtain ⟨_, P, hP, hc⟩ := ht i
    exact ⟨P, fun p hp => (hP p hp).2, by omega⟩
  · intro j hj
    rw [h119 j (hj.trans_lt hi)]
    have := (ht j).1
    omega

private theorem usable_190513_of (p t : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (h4 : 4 * p ^ 2 < 190513) (ht0 : 0 < t) (htp : t < p) (hdvd : p ∣ t ^ 2 + 190513) :
    usable 190513 p := by
  refine ⟨hp, hp2, h4, (t : ZMod p), ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ht0 htp
  · have h0 := (ZMod.natCast_eq_zero_iff (t ^ 2 + 190513) p).mpr hdvd
    push_cast at h0
    exact h0

set_option maxRecDepth 8192 in
private theorem cover_190513 :
    ∃ P : Finset ℕ, (∀ p ∈ P, usable 190513 p) ∧ 9 ≤ P.card := by
  refine ⟨{47, 59, 67, 89, 151, 163, 173, 181, 211}, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact usable_190513_of 47 5 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 59 23 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 67 13 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 89 6 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 151 7 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 163 69 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 173 47 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 181 73 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact usable_190513_of 211 81 (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def compute_mid_box : PLift (coversMid 147457 4603905) := PLift.up (by
  have hb54 : (primes.take 54).all (fun p => decide (p ≤ 257)) = true := by decide +kernel
  have hb71 : (primes.take 71).all (fun p => decide (p ≤ 359)) = true := by decide +kernel
  have c0 : coversMid 147457 278529 := check42Exc_sound (by decide +kernel)
  have c1 : coversMid 278529 540673 :=
    runK_sound (k := 54) (pmax := 257) (s := 278529) (n := 2) (by decide) (by decide) hb54 (by decide +kernel)
  have c2 : coversMid 540673 2637825 :=
    runK_sound (k := 71) (pmax := 359) (s := 540673) (n := 16) (by decide) (by decide) hb71 (by decide +kernel)
  have c3 : coversMid 2637825 4603905 :=
    runK_sound (k := 71) (pmax := 359) (s := 2637825) (n := 15) (by decide) (by decide) hb71 (by decide +kernel)
  exact joinMid (joinMid c0 c1) (joinMid c2 c3))

private theorem compute_mid : coversMid 147457 4603905 := compute_mid_box.down

theorem mid_range_false {m : ℕ} (hlo : 147456 < m) (hhi : m ≤ 4502884)
    (hsingle8 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
       ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 8) : False := by
  by_cases heq : m = 190513
  · subst heq
    obtain ⟨P, hP, hc⟩ := cover_190513
    have := hsingle8 P hP
    omega
  · obtain ⟨P, hP, hc⟩ := compute_mid m (by omega) (by omega) heq
    have := hsingle8 P hP
    omega

end A095812HighSieve

-- Credit: @longvvy


namespace GaussLowerBound

open scoped NumberTheorySymbols
open Quaternion Finset ZMod

/-! ## Part 1: Primitive three-square representation (`PentaSeed` with unimodular gcd preservation) -/

private lemma gcd2_shear (a b k : ℤ) :
    Nat.gcd a.natAbs b.natAbs = Nat.gcd b.natAbs (a - k * b).natAbs := by
  refine Nat.dvd_antisymm ?_ ?_
  · apply Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    rw [← Int.natCast_dvd]
    have ha : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ a :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hb : ((Nat.gcd a.natAbs b.natAbs : ℕ) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact dvd_sub ha (dvd_mul_of_dvd_right hb k)
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_left _ _)
    rw [← Int.natCast_dvd]
    have hb : ((Nat.gcd b.natAbs (a - k * b).natAbs : ℕ) : ℤ) ∣ b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hab : ((Nat.gcd b.natAbs (a - k * b).natAbs : ℕ) : ℤ) ∣ a - k * b :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    simpa using dvd_add hab (dvd_mul_of_dvd_right hb k)

private lemma gcd3_swap_xy (x y z k : ℤ) :
    Nat.gcd y.natAbs (Nat.gcd (x - k * y).natAbs z.natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) := by
  rw [← Nat.gcd_assoc, ← gcd2_shear x y k, Nat.gcd_assoc]

private lemma gcd3_swap_yz (x y z k : ℤ) :
    Nat.gcd x.natAbs (Nat.gcd z.natAbs (y - k * z).natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) := by
  rw [← gcd2_shear y z k]

private lemma gcd3_shear (x y z f e d : ℤ) :
    Nat.gcd (x + f * y + e * z).natAbs (Nat.gcd (y + (d - e * f) * z).natAbs z.natAbs) =
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) := by
  refine Nat.dvd_antisymm ?_ ?_
  · set g := Nat.gcd (x + f * y + e * z).natAbs (Nat.gcd (y + (d - e * f) * z).natAbs z.natAbs)
    have h1 : (g : ℤ) ∣ x + f * y + e * z := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (g : ℤ) ∣ y + (d - e * f) * z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have h3 : (g : ℤ) ∣ z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have hy : (g : ℤ) ∣ y := by
      have := dvd_sub h2 (dvd_mul_of_dvd_right h3 (d - e * f))
      simpa using this
    have hx : (g : ℤ) ∣ x := by
      have := dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_right hy f)) (dvd_mul_of_dvd_right h3 e)
      simpa [add_sub_assoc] using this
    exact Nat.dvd_gcd (Int.natCast_dvd.mp hx)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hy) (Int.natCast_dvd.mp h3))
  · set g := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
    have hx : (g : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hy : (g : ℤ) ∣ y :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
    have hz : (g : ℤ) ∣ z :=
      Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
    have h1 : (g : ℤ) ∣ x + f * y + e * z :=
      dvd_add (dvd_add hx (dvd_mul_of_dvd_right hy f)) (dvd_mul_of_dvd_right hz e)
    have h2 : (g : ℤ) ∣ y + (d - e * f) * z :=
      dvd_add hy (dvd_mul_of_dvd_right hz (d - e * f))
    exact Nat.dvd_gcd (Int.natCast_dvd.mp h1)
      (Nat.dvd_gcd (Int.natCast_dvd.mp h2) (Int.natCast_dvd.mp hz))

private theorem round_ex (f a : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, -a ≤ 2 * (f + k * a) ∧ 2 * (f + k * a) ≤ a := by
  have h1 := Int.emod_add_mul_ediv (2 * f + a) (2 * a)
  have h2 := Int.emod_nonneg (2 * f + a) (by omega : (2 * a) ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * f + a) (by omega : 0 < 2 * a)
  refine ⟨-((2 * f + a) / (2 * a)), ?_, ?_⟩ <;> linarith

private theorem red_prim : ∀ n : ℕ, ∀ a b c d e f : ℤ, 0 < a → 0 < a * b - f ^ 2 →
    a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1 →
    (a + (a * b - f ^ 2)).toNat ≤ n →
    ∀ x y z : ℤ, Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 →
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  intro n
  induction n with
  | zero => intro a b c d e f ha hA _ hn; omega
  | succ n ih =>
    intro a b c d e f ha hA hdet hn
    by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
    · obtain ⟨k, _, _⟩ := round_ex f a ha
      have hf2 : 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by nlinarith
      have hab : a * (b + 2 * k * f + k ^ 2 * a) = (a * b - f ^ 2) + (f + k * a) ^ 2 := by ring
      have hb' : 0 < b + 2 * k * f + k ^ 2 * a := by
        have : 0 < a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith [sq_nonneg (f + k * a)]
        exact (mul_pos_iff_of_pos_left ha).mp this
      have hlt : b + 2 * k * f + k ^ 2 * a < a := by
        by_contra hc
        have : a * a ≤ a * (b + 2 * k * f + k ^ 2 * a) := by nlinarith
        nlinarith
      have key := ih (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hb'
        (by nlinarith) (by linear_combination hdet) (by
          have : (b + 2 * k * f + k ^ 2 * a) * a - (f + k * a) ^ 2 = a * b - f ^ 2 := by ring
          rw [this]; omega)
      intro x y z hgcd
      obtain ⟨u, v, w, h, hg⟩ := key y (x - k * y) z (by rw [gcd3_swap_xy, hgcd])
      exact ⟨u, v, w, by rw [h]; ring, hg⟩
    · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
      · obtain ⟨k, _, _⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
        have hH2 : 4 * (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 ≤ (a * b - f ^ 2) ^ 2 := by
          nlinarith
        have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
            = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
          linear_combination a * hdet
        have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 := by
          have : 0 < (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith [sq_nonneg (a * d - e * f + k * (a * b - f ^ 2))]
          exact (mul_pos_iff_of_pos_left hA).mp this
        have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 := by
          by_contra hc
          have : (a * b - f ^ 2) * (a * b - f ^ 2)
              ≤ (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2) := by
            nlinarith
          nlinarith
        have key := ih a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
          (by linear_combination hdet) (by omega)
        intro x y z hgcd
        obtain ⟨u, v, w, h, hg⟩ := key x z (y - k * z) (by rw [gcd3_swap_yz, hgcd])
        exact ⟨u, v, w, by rw [h]; ring, hg⟩
      · have ha1 : a = 1 := by
          by_contra hne
          have h2a : 2 ≤ a := by omega
          have h3 : 3 ≤ a * b - f ^ 2 := by nlinarith
          nlinarith
        subst ha1
        have hA1 : 1 * b - f ^ 2 = 1 := by nlinarith
        have hb : b = 1 + f ^ 2 := by linarith
        subst hb
        intro x y z hgcd
        exact ⟨x + f * y + e * z, y + (d - e * f) * z, z,
          by linear_combination (-(z ^ 2)) * hdet, by rw [gcd3_shear, hgcd]⟩

private theorem of_sqrt_prim (m δ t s : ℤ) (hδ : 0 < δ) (hb : 0 < δ * m - 1)
    (h : t ^ 2 + δ = (δ * m - 1) * s) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  have hs : 0 < s := by
    have : 0 < (δ * m - 1) * s := by nlinarith [sq_nonneg t]
    exact (mul_pos_iff_of_pos_left hb).mp this
  have hA : s * (δ * m - 1) - t ^ 2 = δ := by linarith
  have key := red_prim _ s (δ * m - 1) m 0 1 t hs (by rw [hA]; exact hδ)
    (by linear_combination m * hA) le_rfl 0 0 1 (by decide)
  obtain ⟨u, v, w, h, hg⟩ := key
  exact ⟨u, v, w, by rw [h]; ring, hg⟩

private theorem sqrt_of_jac (δ p : ℕ) (hp : p.Prime) (h : J(-(δ : ℤ) | p) = 1) :
    ∃ t s : ℤ, t ^ 2 + δ = p * s := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have : ((t ^ 2 + δ : ℤ) : ZMod p) = 0 := by
    push_cast at hr ⊢
    rw [sq, ← hr]; ring
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  exact ⟨t, s, hs⟩

private theorem jacE (δ p : ℕ) (hδ : δ % 4 = 1) (hp : p % 4 = 1) (hd : δ ∣ p + 1) :
    J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four hp, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four hδ hpo]
  have : J((p : ℤ) | δ) = J(-1 | δ) := by
    apply jacobiSym.mod_left'
    exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
      have : (δ : ℤ) ∣ ((p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
      have h2 : (-1 - (p : ℤ)) = -((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h2]; exact (dvd_neg).mpr this))
  rw [this, jacobiSym.at_neg_one hδo, χ₄_nat_one_mod_four hδ]

private theorem jacO (δ p : ℕ) (hδ : δ % 8 = 1 ∨ δ % 8 = 3) (hd : δ ∣ 2 * p + 1)
    (h4 : p % 4 = 1 ∨ (δ % 4 = 3 ∧ p % 4 = 3)) : J(-(δ : ℤ) | p) = 1 := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hδo : Odd δ := Nat.odd_iff.mpr (by omega)
  have h1 : J((p : ℤ) | δ) = 1 := by
    have e1 : J(-2 * (p : ℤ) | δ) = J(1 | δ) := by
      apply jacobiSym.mod_left'
      exact Int.ModEq.eq ((Int.modEq_iff_dvd).mpr (by
        have : (δ : ℤ) ∣ ((2 * p + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hd
        have h2 : (1 - (-2 * (p : ℤ))) = ((2 * p + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h2]; exact this))
    rw [jacobiSym.mul_left, jacobiSym.at_neg_two hδo, jacobiSym.one_left,
      χ₈'_nat_eq_if_mod_eight] at e1
    have h2 : δ % 2 ≠ 0 := by omega
    rcases hδ with h | h <;> simpa [h, h2] using e1
  have h2 := jacobiSym.quadratic_reciprocity_if (a := δ) (b := p) (by omega) (by omega)
  rw [jacobiSym.neg _ hpo, ← h2, h1]
  rcases h4 with h | ⟨h, h'⟩
  · rw [χ₄_nat_one_mod_four h]
    have : ¬ (δ % 4 = 3 ∧ p % 4 = 3) := by omega
    simp [this]
  · rw [χ₄_nat_three_mod_four h']
    simp [h, h']

private theorem cop4 (r : ℕ) (h : r % 2 = 1) : Nat.Coprime r 4 := by
  have e := Nat.gcd_rec 4 r
  show Nat.gcd r 4 = 1
  rw [Nat.gcd_comm, e]
  rcases (by omega : r % 4 = 1 ∨ r % 4 = 3) with h | h <;> rw [h] <;> norm_num

private theorem caseE_prim (m : ℕ) (hm : m % 4 = 2) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  have hc : Nat.Coprime (m - 1) (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ (by omega))
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-1, 1, ?_⟩
    have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [this]; ring
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + (m - 1) := by rw [hx]; linarith
  have hδm : (4 * j + 1) * m = p + 1 := by
    have : (4 * j + 1) * m = 4 * x + m := by rw [hx]; ring
    omega
  have hJ := jacE (4 * j + 1) p (by omega) (by omega) ⟨m, hδm.symm⟩
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((4 * j + 1 : ℕ) : ℤ) * m - 1 = p := by
    have : (((4 * j + 1) * m : ℕ) : ℤ) = ((p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  exact of_sqrt_prim m ((4 * j + 1 : ℕ) : ℤ) t s (by positivity)
    (by rw [hz]; exact_mod_cast hp.pos) (by rw [hz]; exact hts)

private theorem caseO_prim (m c r : ℕ) (hcm : c * m = 2 * r + 1) (hc : c = 1 ∨ c = 3) (hr : r % 2 = 1)
    (h4 : r % 4 = 1 ∨ (c = 3 ∧ r % 4 = 3)) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m ∧
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 := by
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hcm; omega
    · exact h
  have hcop : Nat.Coprime r (4 * m) := by
    apply Nat.Coprime.mul_right (cop4 _ hr)
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-2, c, ?_⟩
    have : ((c * m : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) := by rw [hcm]
    push_cast at this; linarith
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hcop
  have h1 : p % (4 * m) = r := by
    rw [hmod, Nat.mod_eq_of_lt (by rcases hc with h | h <;> subst h <;> omega)]
  have h2 := Nat.div_add_mod p (4 * m)
  rw [h1] at h2
  set j := p / (4 * m) with hj
  obtain ⟨x, hx⟩ : ∃ x, x = m * j := ⟨_, rfl⟩
  have h3 : p = 4 * x + r := by rw [hx]; linarith
  have hδm : (8 * j + c) * m = 2 * p + 1 := by
    have : (8 * j + c) * m = 8 * x + c * m := by rw [hx]; ring
    omega
  have hJ := jacO (8 * j + c) p (by omega) ⟨m, hδm.symm⟩ (by omega)
  obtain ⟨t, s, hts⟩ := sqrt_of_jac _ p hp hJ
  have hz : ((8 * j + c : ℕ) : ℤ) * m - 1 = 2 * p := by
    have : (((8 * j + c) * m : ℕ) : ℤ) = ((2 * p + 1 : ℕ) : ℤ) := by rw [hδm]
    push_cast at this ⊢; linarith
  have hδ0 : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) := by
    have : 0 < 8 * j + c := by omega
    exact_mod_cast this
  have hb : (0 : ℤ) < ((8 * j + c : ℕ) : ℤ) * m - 1 := by
    rw [hz]; have := hp.pos; positivity
  obtain ⟨l, hl⟩ : ∃ l : ℤ, (p : ℤ) = 2 * l + 1 := ⟨(x : ℤ) * 2 + (r / 2 : ℕ), by omega⟩
  rcases Int.even_or_odd' s with ⟨k, rfl | rfl⟩
  · exact of_sqrt_prim m _ t k hδ0 hb (by rw [hz, hts]; ring)
  · exact of_sqrt_prim m _ (t + p) (k + t + l + 1) hδ0 hb (by
      rw [hz]; linear_combination hts + (p : ℤ) * hl)

private theorem primitive_three_squares {m : ℕ} (hm : 3 < m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m ∧
      Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1 := by
  by_cases he : m % 4 = 2
  · exact caseE_prim m he
  · by_cases h3 : m % 8 = 3
    · exact caseO_prim m 1 ((m - 1) / 2) (by omega) (Or.inl rfl) (by omega) (by omega)
    · exact caseO_prim m 3 ((3 * m - 1) / 2) (by omega) (Or.inr rfl) (by omega) (by omega)

/-! ## Part 2: Hurwitz quaternions and right GCD -/

private abbrev qmk (a b c d : ℚ) : ℍ[ℚ] := ⟨a, b, c, d⟩

private lemma q_ext {a b : ℍ[ℚ]} (h0 : a.re = b.re) (h1 : a.imI = b.imI)
    (h2 : a.imJ = b.imJ) (h3 : a.imK = b.imK) : a = b :=
  QuaternionAlgebra.ext h0 h1 h2 h3

private lemma q_re_add (a b : ℍ[ℚ]) : (a + b).re = a.re + b.re := rfl
private lemma q_imI_add (a b : ℍ[ℚ]) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_imJ_add (a b : ℍ[ℚ]) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_imK_add (a b : ℍ[ℚ]) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_re_neg (a : ℍ[ℚ]) : (-a).re = -a.re := rfl
private lemma q_imI_neg (a : ℍ[ℚ]) : (-a).imI = -a.imI := rfl
private lemma q_imJ_neg (a : ℍ[ℚ]) : (-a).imJ = -a.imJ := rfl
private lemma q_imK_neg (a : ℍ[ℚ]) : (-a).imK = -a.imK := rfl

private lemma q_re_mul (a b : ℍ[ℚ]) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by
  change a.re * b.re + (-1) * a.imI * b.imI + (-1) * a.imJ * b.imJ +
    0 * (-1) * a.imJ * b.imK - (-1) * (-1) * a.imK * b.imK = _
  ring

private lemma q_imI_mul (a b : ℍ[ℚ]) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by
  change a.re * b.imI + a.imI * b.re + 0 * a.imI * b.imI -
    (-1) * a.imJ * b.imK + (-1) * a.imK * b.imJ = _
  ring

private lemma q_imJ_mul (a b : ℍ[ℚ]) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by
  change a.re * b.imJ + (-1) * a.imI * b.imK + a.imJ * b.re +
    0 * a.imJ * b.imI - (-1) * a.imK * b.imI = _
  ring

private lemma q_imK_mul (a b : ℍ[ℚ]) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by
  change a.re * b.imK + a.imI * b.imJ + 0 * a.imI * b.imK -
    a.imJ * b.imI + a.imK * b.re = _
  ring

private lemma q_re_coe (r : ℚ) : (r : ℍ[ℚ]).re = r := rfl
private lemma q_imI_coe (r : ℚ) : (r : ℍ[ℚ]).imI = 0 := rfl
private lemma q_imJ_coe (r : ℚ) : (r : ℍ[ℚ]).imJ = 0 := rfl
private lemma q_imK_coe (r : ℚ) : (r : ℍ[ℚ]).imK = 0 := rfl
private lemma q_re_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).re = r * a.re := rfl
private lemma q_imI_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).imI = r * a.imI := rfl
private lemma q_imJ_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).imJ = r * a.imJ := rfl
private lemma q_imK_smul (r : ℚ) (a : ℍ[ℚ]) : (r • a).imK = r * a.imK := rfl

private lemma coe_natCast_comm (n : ℕ) (a : ℍ[ℚ]) : (n : ℍ[ℚ]) * a = a * (n : ℍ[ℚ]) := by
  rw [show (n : ℍ[ℚ]) = ((n : ℚ) : ℍ[ℚ]) by push_cast; rfl]
  exact Quaternion.coe_commutes _ _

private lemma coe_intCast_comm (n : ℤ) (a : ℍ[ℚ]) : (n : ℍ[ℚ]) * a = a * (n : ℍ[ℚ]) := by
  rw [show (n : ℍ[ℚ]) = ((n : ℚ) : ℍ[ℚ]) by push_cast; rfl]
  exact Quaternion.coe_commutes _ _

private lemma natCast_q_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : ℍ[ℚ]) ≠ 0 := by
  intro h
  have hr : ((n : ℍ[ℚ]).re) = (0 : ℍ[ℚ]).re := congrArg (fun t : ℍ[ℚ] => t.re) h
  simp only [Quaternion.re_natCast, Quaternion.re_zero] at hr
  exact hn (by exact_mod_cast hr)

private lemma natCast_q_normSq (n : ℕ) : (n : ℍ[ℚ]).normSq = (n : ℚ) ^ 2 := by
  rw [Quaternion.normSq_def']; simp

private lemma intCast_q_normSq (n : ℤ) : (n : ℍ[ℚ]).normSq = (n : ℚ) ^ 2 := by
  rw [Quaternion.normSq_def']; simp

private lemma star_intCast_q (n : ℤ) : star (n : ℍ[ℚ]) = (n : ℍ[ℚ]) := by
  rw [← Quaternion.coe_intCast, Quaternion.star_coe]

private lemma star_natCast_q (n : ℕ) : star (n : ℍ[ℚ]) = (n : ℍ[ℚ]) := by
  rw [← Quaternion.coe_natCast, Quaternion.star_coe]

private lemma coe_nat_q (n : ℕ) : ((n : ℚ) : ℍ[ℚ]) = (n : ℍ[ℚ]) := by push_cast; rfl
private lemma coe_int_q (n : ℤ) : ((n : ℚ) : ℍ[ℚ]) = (n : ℍ[ℚ]) := by push_cast; rfl

private lemma mul_natCast_comm (a : ℍ[ℚ]) (n : ℕ) : a * (n : ℍ[ℚ]) = (n : ℍ[ℚ]) * a :=
  (coe_natCast_comm n a).symm

private lemma mul_intCast_comm (a : ℍ[ℚ]) (n : ℤ) : a * (n : ℍ[ℚ]) = (n : ℍ[ℚ]) * a :=
  (coe_intCast_comm n a).symm

private lemma mul_coe_comm (a : ℍ[ℚ]) (r : ℚ) : a * (r : ℍ[ℚ]) = (r : ℍ[ℚ]) * a :=
  (Quaternion.coe_commutes r a).symm

private lemma qcoe_mul (r s : ℚ) : (r : ℍ[ℚ]) * (s : ℍ[ℚ]) = ((r * s : ℚ) : ℍ[ℚ]) :=
  q_ext (by simp) (by simp) (by simp) (by simp)

private lemma q_smul_eq (r : ℚ) (x : ℍ[ℚ]) : r • x = qmk r 0 0 0 * x := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp

private lemma q_mul_qmk_comm (a : ℍ[ℚ]) (r : ℚ) : a * qmk r 0 0 0 = qmk r 0 0 0 * a := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private lemma q_smul_conj (r : ℚ) (g v : ℍ[ℚ]) :
    g * (r • v) * star g = r • (g * v * star g) := by
  rw [q_smul_eq, q_smul_eq, ← mul_assoc g, q_mul_qmk_comm g r]; noncomm_ring

private lemma q_smul_nat_comm (n : ℕ) (r : ℚ) (x : ℍ[ℚ]) :
    (n : ℍ[ℚ]) * (r • x) = (r * n) • x := by
  rw [q_smul_eq, q_smul_eq, ← mul_assoc]
  have h1 : (n : ℍ[ℚ]) * qmk r 0 0 0 = qmk (r * n) 0 0 0 :=
    QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)
  rw [h1]

private lemma qfield_add_mul_int (p q : ℤ) (a : ℕ) (b f : ℚ) (v₀ : ℍ[ℚ]) :
    (p : ℍ[ℚ]) * (a : ℍ[ℚ]) + (q : ℍ[ℚ]) * ((b : ℍ[ℚ]) + f • v₀) =
    (((p : ℚ) * a + q * b : ℚ) : ℍ[ℚ]) + (q * f) • v₀ := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring

private lemma sq_mod8 (t : ℤ) : t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, t = 4 * k + t % 4 := ⟨t / 4, by omega⟩
  set r := t % 4
  have hsq : t ^ 2 = 8 * (2 * k ^ 2 + k * r) + r ^ 2 := by rw [hk]; ring
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr | hr | hr | hr <;>
    rw [hsq, hr] <;> omega

private lemma q_int_smul (k : ℤ) (z : ℍ[ℚ]) : (k : ℚ) • z = k • z := by
  rw [← Quaternion.coe_mul_eq_smul, zsmul_eq_mul]; push_cast; rfl

private def IsHurwitz (q : ℍ[ℚ]) : Prop :=
  ∃ x y z w : ℤ,
    q = qmk ((x : ℚ) + (w : ℚ) / 2) ((y : ℚ) + (w : ℚ) / 2) ((z : ℚ) + (w : ℚ) / 2) ((w : ℚ) / 2)

private lemma isHurwitz_zero : IsHurwitz 0 :=
  ⟨0, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_one : IsHurwitz 1 :=
  ⟨1, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_intCast (n : ℤ) : IsHurwitz (n : ℍ[ℚ]) :=
  ⟨n, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_natCast (n : ℕ) : IsHurwitz (n : ℍ[ℚ]) :=
  ⟨n, 0, 0, 0, q_ext (by simp) (by simp) (by simp) (by simp)⟩

private lemma isHurwitz_of_int_coords (a b c d : ℤ) :
    IsHurwitz (qmk a b c d) :=
  ⟨a - d, b - d, c - d, 2 * d,
    q_ext (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)⟩

private lemma isHurwitz_add {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a + b) := by
  rcases ha with ⟨x₁, y₁, z₁, w₁, rfl⟩
  rcases hb with ⟨x₂, y₂, z₂, w₂, rfl⟩
  refine ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, w₁ + w₂, ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add] <;> push_cast <;> ring

private lemma isHurwitz_neg {a : ℍ[ℚ]} (ha : IsHurwitz a) :
    IsHurwitz (-a) := by
  rcases ha with ⟨x, y, z, w, rfl⟩
  refine ⟨-x, -y, -z, -w, ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg] <;> push_cast <;> ring

private lemma isHurwitz_sub {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a - b) := by
  rw [sub_eq_add_neg]
  exact isHurwitz_add ha (isHurwitz_neg hb)

private lemma isHurwitz_star {a : ℍ[ℚ]} (ha : IsHurwitz a) :
    IsHurwitz (star a) := by
  rcases ha with ⟨x, y, z, w, rfl⟩
  refine ⟨x + w, -y, -z, -w, ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    push_cast <;> ring

private lemma isHurwitz_mul {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    IsHurwitz (a * b) := by
  rcases ha with ⟨x₁, y₁, z₁, w₁, rfl⟩
  rcases hb with ⟨x₂, y₂, z₂, w₂, rfl⟩
  refine ⟨
    x₁ * x₂ - y₁ * y₂ - y₁ * z₂ - y₁ * w₂ + z₁ * y₂ - z₁ * z₂ - w₁ * z₂ - w₁ * w₂,
    x₁ * y₂ + y₁ * x₂ - y₁ * z₂ + z₁ * y₂ + z₁ * w₂ + w₁ * y₂ - w₁ * z₂,
    x₁ * z₂ - y₁ * z₂ - y₁ * w₂ + z₁ * x₂ + z₁ * y₂ + z₁ * w₂ + w₁ * y₂,
    x₁ * w₂ + 2 * y₁ * z₂ + y₁ * w₂ - 2 * z₁ * y₂ - z₁ * w₂ + w₁ * x₂ - w₁ * y₂ + w₁ * z₂ + w₁ * w₂,
    ?_⟩
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp only [q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul] <;> push_cast <;> ring

private lemma isHurwitz_normSq_nat {a : ℍ[ℚ]} (ha : IsHurwitz a) :
    ∃ n : ℕ, a.normSq = (n : ℚ) := by
  rcases ha with ⟨x, y, z, w, rfl⟩
  have hnn : 0 ≤ x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2 := by
    have h4 : (0 : ℤ) ≤ (2 * x + w) ^ 2 + (2 * y + w) ^ 2 + (2 * z + w) ^ 2 + w ^ 2 := by positivity
    linarith
  refine ⟨(x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2).toNat, ?_⟩
  rw [Quaternion.normSq_def']
  have hcast : ((x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2).toNat : ℤ) =
      x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2 := Int.toNat_of_nonneg hnn
  have hq : (((x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2).toNat : ℤ) : ℚ) =
      ((x ^ 2 + x * w + y ^ 2 + y * w + z ^ 2 + z * w + w ^ 2 : ℤ) : ℚ) := by rw [hcast]
  push_cast at hq ⊢
  linarith

private lemma isHurwitz_round_approx (u : ℍ[ℚ]) :
    ∃ q : ℍ[ℚ], IsHurwitz q ∧ (u - q).normSq < 1 := by
  let t₀ : ℤ := ⌊u.re + 1 / 2⌋
  let t₁ : ℤ := ⌊u.imI + 1 / 2⌋
  let t₂ : ℤ := ⌊u.imJ + 1 / 2⌋
  let t₃ : ℤ := ⌊u.imK + 1 / 2⌋
  have hbd : ∀ r : ℚ, -(1 / 2 : ℚ) ≤ r - (⌊r + 1 / 2⌋ : ℚ) ∧ r - (⌊r + 1 / 2⌋ : ℚ) < 1 / 2 := by
    intro r
    have h1 := Int.floor_le (r + 1 / 2)
    have h2 := Int.lt_floor_add_one (r + 1 / 2)
    constructor <;> linarith
  have hsq : ∀ r : ℚ, (r - (⌊r + 1 / 2⌋ : ℚ)) ^ 2 ≤ 1 / 4 := by
    intro r
    obtain ⟨hlo, hhi⟩ := hbd r
    nlinarith
  let t : ℍ[ℚ] := qmk t₀ t₁ t₂ t₃
  by_cases hlt : (u - t).normSq < 1
  · exact ⟨t, isHurwitz_of_int_coords t₀ t₁ t₂ t₃, hlt⟩
  · have hge : 1 ≤ (u - t).normSq := le_of_not_gt hlt
    have hnorm : (u - t).normSq =
        (u.re - t₀) ^ 2 + (u.imI - t₁) ^ 2 + (u.imJ - t₂) ^ 2 + (u.imK - t₃) ^ 2 := by
      rw [Quaternion.normSq_def']; rfl
    have he0 : (u.re - t₀) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have he1 : (u.imI - t₁) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have he2 : (u.imJ - t₂) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have he3 : (u.imK - t₃) ^ 2 = 1 / 4 := by
      have := hsq u.re; have := hsq u.imI; have := hsq u.imJ; have := hsq u.imK; linarith
    have hhalf : ∀ r : ℚ, (r - (⌊r + 1 / 2⌋ : ℚ)) ^ 2 = 1 / 4 → r = (⌊r + 1 / 2⌋ : ℚ) - 1 / 2 := by
      intro r hr
      obtain ⟨hlo, hhi⟩ := hbd r
      have hf : (r - ⌊r + 1 / 2⌋ - 1 / 2) * (r - ⌊r + 1 / 2⌋ + 1 / 2) = 0 := by linarith
      rcases mul_eq_zero.mp hf with h | h <;> linarith
    have hu0 := hhalf u.re he0
    have hu1 := hhalf u.imI he1
    have hu2 := hhalf u.imJ he2
    have hu3 := hhalf u.imK he3
    refine ⟨u, ⟨t₀ - t₃, t₁ - t₃, t₂ - t₃, 2 * t₃ - 1, ?_⟩, ?_⟩
    · refine q_ext ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
    · simp

private lemma hurwitz_div {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) (hb0 : b ≠ 0) :
    ∃ q r : ℍ[ℚ], IsHurwitz q ∧ IsHurwitz r ∧ a = q * b + r ∧ r.normSq < b.normSq := by
  have hbn : 0 < b.normSq := lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (Quaternion.normSq_ne_zero.mpr hb0))
  let u : ℍ[ℚ] := (b.normSq⁻¹ : ℚ) • (a * star b)
  obtain ⟨q, hqH, hlt⟩ := isHurwitz_round_approx u
  refine ⟨q, a - q * b, hqH, isHurwitz_sub ha (isHurwitz_mul hqH hb), by noncomm_ring, ?_⟩
  have hmul : a - q * b = (u - q) * b := by
    have hub : u * b = a := by
      dsimp [u]
      rw [← Quaternion.coe_mul_eq_smul, mul_assoc, mul_assoc a (star b) b, Quaternion.star_mul_self b,
        ← Quaternion.coe_commutes (b.normSq : ℚ) a, ← mul_assoc,
        ← Quaternion.coe_mul, inv_mul_cancel₀ hbn.ne', Quaternion.coe_one, one_mul]
    rw [sub_mul, hub]
  rw [hmul, map_mul]
  exact (mul_lt_iff_lt_one_left hbn).mpr hlt

private lemma hurwitz_rightGCD_aux : ∀ n : ℕ, ∀ a b : ℍ[ℚ], IsHurwitz a → IsHurwitz b →
    b.normSq ≤ (n : ℚ) →
    ∃ g u v x y : ℍ[ℚ], IsHurwitz g ∧ IsHurwitz u ∧ IsHurwitz v ∧ IsHurwitz x ∧ IsHurwitz y ∧
      g = u * a + v * b ∧ a = x * g ∧ b = y * g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb hbn
    by_cases hb0 : b = 0
    · subst hb0
      exact ⟨a, 1, 0, 1, 0, ha, isHurwitz_one, isHurwitz_zero, isHurwitz_one, isHurwitz_zero,
        by simp, by simp, by simp⟩
    · obtain ⟨q, r, hqH, hrH, hdiv, hrlt⟩ := hurwitz_div ha hb hb0
      obtain ⟨nr, hnr⟩ := isHurwitz_normSq_nat hrH
      obtain ⟨nb, hnb⟩ := isHurwitz_normSq_nat hb
      have hrnb : nr < nb := by
        have : (nr : ℚ) < (nb : ℚ) := by rw [← hnr, ← hnb]; exact hrlt
        exact_mod_cast this
      have hnbn : nb ≤ n := by
        have : (nb : ℚ) ≤ (n : ℚ) := by rw [← hnb]; exact hbn
        exact_mod_cast this
      obtain ⟨g, u, v, x, y, hgH, huH, hvH, hxH, hyH, hlin, hx, hy⟩ :=
        ih nr (lt_of_lt_of_le hrnb hnbn) b r hb hrH hnr.le
      refine ⟨g, v, u - v * q, q * x + y, x, hgH, hvH,
        isHurwitz_sub huH (isHurwitz_mul hvH hqH),
        isHurwitz_add (isHurwitz_mul hqH hxH) hyH, hxH, ?_, ?_, hx⟩
      · rw [hlin]
        have hr_eq : r = a - q * b := eq_sub_of_add_eq' hdiv.symm
        rw [hr_eq]
        noncomm_ring
      · rw [hdiv, hx, hy]
        noncomm_ring

private lemma hurwitz_rightGCD {a b : ℍ[ℚ]} (ha : IsHurwitz a) (hb : IsHurwitz b) :
    ∃ g u v x y : ℍ[ℚ], IsHurwitz g ∧ IsHurwitz u ∧ IsHurwitz v ∧ IsHurwitz x ∧ IsHurwitz y ∧
      g = u * a + v * b ∧ a = x * g ∧ b = y * g := by
  obtain ⟨nb, hnb⟩ := isHurwitz_normSq_nat hb
  exact hurwitz_rightGCD_aux nb a b ha hb hnb.le

/-! ## Part 3: Units `U_12`, orbit injectivity, and mod-4 sum invariance -/

private def u12Int (i : Fin 12) : ℤ × ℤ × ℤ × ℤ :=
  match i.val with
  | 0 => (2, 0, 0, 0)
  | 1 => (0, 2, 0, 0)
  | 2 => (0, 0, 2, 0)
  | 3 => (0, 0, 0, 2)
  | 4 => (1, 1, 1, 1)
  | 5 => (1, 1, 1, -1)
  | 6 => (1, 1, -1, 1)
  | 7 => (1, 1, -1, -1)
  | 8 => (1, -1, 1, 1)
  | 9 => (1, -1, 1, -1)
  | 10 => (1, -1, -1, 1)
  | _ => (1, -1, -1, -1)

private def u12Q (i : Fin 12) : ℍ[ℚ] :=
  let t := u12Int i
  qmk ((t.1 : ℚ) / 2) ((t.2.1 : ℚ) / 2) ((t.2.2.1 : ℚ) / 2) ((t.2.2.2 : ℚ) / 2)

private lemma u12Q_isHurwitz (i : Fin 12) : IsHurwitz (u12Q i) := by
  fin_cases i
  · exact ⟨1, 0, 0, 0, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 1, 0, 0, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 0, 1, 0, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨-1, -1, -1, 2, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 0, 0, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 1, 1, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, 0, -1, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 1, 0, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, -1, 0, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 0, 1, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨0, -1, -1, 1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩
  · exact ⟨1, 0, 0, -1, by refine q_ext ?_ ?_ ?_ ?_ <;> dsimp [u12Q, u12Int] <;> norm_num⟩

private lemma u12Q_normSq (i : Fin 12) : (u12Q i).normSq = 1 := by
  rw [Quaternion.normSq_def']
  fin_cases i <;> simp [u12Q, u12Int] <;> norm_num

private lemma u12Int_inj {i j : Fin 12} (h : u12Int i = u12Int j) : i = j := by
  revert i j h; decide

private lemma u12Int_ne_neg (i j : Fin 12) :
    u12Int i ≠ (- (u12Int j).1, - (u12Int j).2.1, - (u12Int j).2.2.1, - (u12Int j).2.2.2) := by
  revert i j; decide

private lemma u12Q_inj {i j : Fin 12} (h : u12Q i = u12Q j) : i = j := by
  apply u12Int_inj
  have h0 := congrArg (fun q : ℍ[ℚ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) h
  simp only [u12Q] at h0 h1 h2 h3
  have e0 : (u12Int i).1 = (u12Int j).1 := by exact_mod_cast show ((u12Int i).1 : ℚ) = (u12Int j).1 by linarith
  have e1 : (u12Int i).2.1 = (u12Int j).2.1 := by exact_mod_cast show ((u12Int i).2.1 : ℚ) = (u12Int j).2.1 by linarith
  have e2 : (u12Int i).2.2.1 = (u12Int j).2.2.1 := by exact_mod_cast show ((u12Int i).2.2.1 : ℚ) = (u12Int j).2.2.1 by linarith
  have e3 : (u12Int i).2.2.2 = (u12Int j).2.2.2 := by exact_mod_cast show ((u12Int i).2.2.2 : ℚ) = (u12Int j).2.2.2 by linarith
  ext <;> assumption

private lemma u12Q_ne_neg (i j : Fin 12) : u12Q i ≠ -u12Q j := by
  intro h
  apply u12Int_ne_neg i j
  have h0 := congrArg (fun q : ℍ[ℚ] => q.re) h
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) h
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) h
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) h
  simp only [u12Q, q_re_neg, q_imI_neg, q_imJ_neg, q_imK_neg] at h0 h1 h2 h3
  have e0 : (u12Int i).1 = -(u12Int j).1 := by exact_mod_cast show ((u12Int i).1 : ℚ) = -((u12Int j).1 : ℚ) by linarith
  have e1 : (u12Int i).2.1 = -(u12Int j).2.1 := by exact_mod_cast show ((u12Int i).2.1 : ℚ) = -((u12Int j).2.1 : ℚ) by linarith
  have e2 : (u12Int i).2.2.1 = -(u12Int j).2.2.1 := by exact_mod_cast show ((u12Int i).2.2.1 : ℚ) = -((u12Int j).2.2.1 : ℚ) by linarith
  have e3 : (u12Int i).2.2.2 = -(u12Int j).2.2.2 := by exact_mod_cast show ((u12Int i).2.2.2 : ℚ) = -((u12Int j).2.2.2 : ℚ) by linarith
  ext <;> assumption

private lemma sq_sum_eq_four_of_two {a b c d : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4) (ha : a ^ 2 = 4) :
    b = 0 ∧ c = 0 ∧ d = 0 := by
  have hb0 : b ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
  have hc0 : c ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
  have hd0 : d ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
  exact ⟨sq_eq_zero_iff.mp hb0, sq_eq_zero_iff.mp hc0, sq_eq_zero_iff.mp hd0⟩

private lemma orbit_z_impossible {m : ℕ} (hm : 3 < m) {x y z a b c d : ℤ}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = m)
    (hgcd : Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1)
    (hnorm4 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4)
    (hpar : a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2)
    (e1 : c * z = d * y) (e2 : d * x = b * z) (e3 : b * y = c * x)
    (ha_ne : a.natAbs ≠ 2) : False := by
  have ha_le : a.natAbs ≤ 2 := by
    have hsq : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hsq' : (a.natAbs : ℤ) ^ 2 ≤ 4 := by simpa [Int.natAbs_sq] using hsq
    by_contra! h
    have : (3 : ℤ) ≤ a.natAbs := by exact_mod_cast h
    nlinarith
  have ha1 : a.natAbs = 0 ∨ a.natAbs = 1 := by omega
  rcases ha1 with ha0' | ha1'
  · have ha0'' : a = 0 := Int.natAbs_eq_zero.mp ha0'
    have hb_even : 2 ∣ b := by omega
    have hc_even : 2 ∣ c := by omega
    have hd_even : 2 ∣ d := by omega
    have hcases : (b = 0 ∧ c = 0) ∨ (b = 0 ∧ d = 0) ∨ (c = 0 ∧ d = 0) := by
      rcases hb_even with ⟨b', rfl⟩
      rcases hc_even with ⟨c', rfl⟩
      rcases hd_even with ⟨d', rfl⟩
      rw [ha0''] at hnorm4
      have h1 : b' ^ 2 + c' ^ 2 + d' ^ 2 = 1 := by linarith
      have hbd1 : ∀ t : ℤ, t ^ 2 ≤ 1 → t = -1 ∨ t = 0 ∨ t = 1 := fun t ht => by
        have hta : t.natAbs ≤ 1 := by
          by_contra! h
          have : (2 : ℤ) ≤ t.natAbs := by exact_mod_cast h
          rw [← Int.natAbs_sq] at ht; nlinarith
        rcases Int.natAbs_eq t with h | h <;> omega
      have hb'1 := hbd1 b' (by nlinarith [sq_nonneg c', sq_nonneg d'])
      have hc'1 := hbd1 c' (by nlinarith [sq_nonneg b', sq_nonneg d'])
      have hd'1 := hbd1 d' (by nlinarith [sq_nonneg b', sq_nonneg c'])
      rcases hb'1 with rfl | rfl | rfl <;> rcases hc'1 with rfl | rfl | rfl <;>
        rcases hd'1 with rfl | rfl | rfl <;> omega
    rcases hcases with ⟨hb0, hc0⟩ | ⟨hb0, hd0⟩ | ⟨hc0, hd0⟩
    · have hdne : d ≠ 0 := by intro hd0; rw [ha0'', hb0, hc0, hd0] at hnorm4; norm_num at hnorm4
      have hx0 : x = 0 := (mul_eq_zero.mp (show d * x = 0 by rw [e2, hb0, zero_mul])).resolve_left hdne
      have hy0 : y = 0 := (mul_eq_zero.mp (show d * y = 0 by rw [← e1, hc0, zero_mul])).resolve_left hdne
      rw [hx0, hy0] at hsum hgcd
      simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hgcd
      have hz2 : z ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
      have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
      linarith
    · have hcne : c ≠ 0 := by intro hc0; rw [ha0'', hb0, hc0, hd0] at hnorm4; norm_num at hnorm4
      have hx0 : x = 0 := (mul_eq_zero.mp (show c * x = 0 by rw [← e3, hb0, zero_mul])).resolve_left hcne
      have hz0 : z = 0 := (mul_eq_zero.mp (show c * z = 0 by rw [e1, hd0, zero_mul])).resolve_left hcne
      rw [hx0, hz0] at hsum hgcd
      simp only [Int.natAbs_zero, Nat.gcd_zero_left, Nat.gcd_zero_right] at hgcd
      have hy2 : y ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
      have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
      linarith
    · have hbne : b ≠ 0 := by intro hb0; rw [ha0'', hb0, hc0, hd0] at hnorm4; norm_num at hnorm4
      have hy0 : y = 0 := (mul_eq_zero.mp (show b * y = 0 by rw [e3, hc0, zero_mul])).resolve_left hbne
      have hz0 : z = 0 := (mul_eq_zero.mp (show b * z = 0 by rw [← e2, hd0, zero_mul])).resolve_left hbne
      rw [hy0, hz0] at hsum hgcd
      simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hgcd
      have hx2 : x ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
      have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
      linarith
  · have ha1sq : a ^ 2 = 1 := by
      have : (a.natAbs : ℤ) ^ 2 = 1 := by rw [ha1']; norm_num
      rwa [Int.natAbs_sq] at this
    have hb_odd : b % 2 = 1 := by
      have ha_odd : a % 2 = 1 := by rcases Int.natAbs_eq a with h | h <;> omega
      omega
    have hc_odd : c % 2 = 1 := by omega
    have hd_odd : d % 2 = 1 := by omega
    have hsq_ge1 : ∀ t : ℤ, t % 2 = 1 → 1 ≤ t ^ 2 := fun t ht => by
      rcases (by omega : t ≤ -1 ∨ 1 ≤ t) with h | h <;> nlinarith
    have hb1ge : 1 ≤ b ^ 2 := hsq_ge1 b hb_odd
    have hc1ge : 1 ≤ c ^ 2 := hsq_ge1 c hc_odd
    have hd1ge : 1 ≤ d ^ 2 := hsq_ge1 d hd_odd
    have hb1 : b ^ 2 = 1 := by linarith
    have hc1 : c ^ 2 = 1 := by linarith
    have hd1 : d ^ 2 = 1 := by linarith
    have hxy : x.natAbs = y.natAbs := by
      have hsq1 : (b * y) ^ 2 = (c * x) ^ 2 := by rw [e3]
      have hsq2 : b ^ 2 * y ^ 2 = c ^ 2 * x ^ 2 := by linear_combination hsq1
      rw [hb1, hc1, one_mul, one_mul] at hsq2
      have hsq3 : (x.natAbs : ℤ) ^ 2 = (y.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hsq2.symm
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsq3
    have hyz : y.natAbs = z.natAbs := by
      have hsq1 : (c * z) ^ 2 = (d * y) ^ 2 := by rw [e1]
      have hsq2 : c ^ 2 * z ^ 2 = d ^ 2 * y ^ 2 := by linear_combination hsq1
      rw [hc1, hd1, one_mul, one_mul] at hsq2
      have hsq3 : (y.natAbs : ℤ) ^ 2 = (z.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hsq2.symm
      exact_mod_cast (sq_eq_sq₀ (Int.natCast_nonneg _) (Int.natCast_nonneg _)).mp hsq3
    rw [hxy, hyz, Nat.gcd_self, Nat.gcd_self] at hgcd
    have hz2 : z ^ 2 = 1 := by rw [← Int.natAbs_sq, hgcd]; norm_num
    have hx2 : x ^ 2 = 1 := by rw [← Int.natAbs_sq, hxy, hyz, hgcd]; norm_num
    have hy2 : y ^ 2 = 1 := by rw [← Int.natAbs_sq, hyz, hgcd]; norm_num
    have hmZ : (3 : ℤ) < m := by exact_mod_cast hm
    linarith

private lemma orbit_inj_of_gt_three {m : ℕ} (hm : 3 < m) {x y z : ℤ}
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 = m)
    (hgcd : Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs) = 1)
    {i j : Fin 12}
    (heq : u12Q i * qmk 0 x y z * star (u12Q i) = u12Q j * qmk 0 x y z * star (u12Q j)) :
    i = j := by
  let v : ℍ[ℚ] := qmk 0 x y z
  let wi := u12Q i
  let wj := u12Q j
  have hwj : star wj * wj = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
  have hwi' : star wi * wi = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
  have hwj' : wj * star wj = 1 := by rw [Quaternion.self_mul_star, u12Q_normSq]; rfl
  let w := star wj * wi
  have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz j)) (u12Q_isHurwitz i)
  have hwn : w.normSq = 1 := by
    dsimp [w]; rw [map_mul, Quaternion.normSq_star, u12Q_normSq, u12Q_normSq, mul_one]
  have hcomm : w * v = v * w := by
    calc w * v = star wj * (wi * v * (star wi * wi)) := by dsimp [w]; rw [hwi']; noncomm_ring
      _ = star wj * ((wi * v * star wi) * wi) := by noncomm_ring
      _ = star wj * ((wj * v * star wj) * wi) := by rw [heq]
      _ = (star wj * wj) * v * (star wj * wi) := by noncomm_ring
      _ = v * w := by rw [hwj, one_mul]
  rcases hwH with ⟨hx, hy, hz, hw, hweq⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℤ, a = 2 * hx + hw := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℤ, b = 2 * hy + hw := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c : ℤ, c = 2 * hz + hw := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℤ, d = hw := ⟨_, rfl⟩
  have ha : (w.re : ℚ) = (a : ℚ) / 2 := by rw [hweq, ha_def]; push_cast; ring
  have hb : (w.imI : ℚ) = (b : ℚ) / 2 := by rw [hweq, hb_def]; push_cast; ring
  have hc : (w.imJ : ℚ) = (c : ℚ) / 2 := by rw [hweq, hc_def]; push_cast; ring
  have hd : (w.imK : ℚ) = (d : ℚ) / 2 := by rw [hweq, hd_def]
  have hnorm4 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 := by
    have hn := hwn
    rw [Quaternion.normSq_def', ha, hb, hc, hd] at hn
    exact_mod_cast show (a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 by linear_combination 4 * hn
  have hci := congrArg (fun q : ℍ[ℚ] => q.imI) hcomm
  have hcj := congrArg (fun q : ℍ[ℚ] => q.imJ) hcomm
  have hck := congrArg (fun q : ℍ[ℚ] => q.imK) hcomm
  simp only [q_imI_mul, q_imJ_mul, q_imK_mul, ha, hb, hc, hd] at hci hcj hck
  dsimp [v] at hci hcj hck
  have e1 : c * z = d * y := by
    exact_mod_cast show (c : ℚ) * z = d * y by linear_combination hci
  have e2 : d * x = b * z := by
    exact_mod_cast show (d : ℚ) * x = b * z by linear_combination hcj
  have e3 : b * y = c * x := by
    exact_mod_cast show (b : ℚ) * y = c * x by linear_combination hck
  have hpar : a % 2 = d % 2 ∧ b % 2 = d % 2 ∧ c % 2 = d % 2 := by omega
  by_cases ha0 : a.natAbs = 2
  · have ha2_sq : a ^ 2 = 4 := by
      have : (a.natAbs : ℤ) ^ 2 = 4 := by rw [ha0]; norm_num
      rwa [Int.natAbs_sq] at this
    obtain ⟨hb0, hc0, hd0⟩ := sq_sum_eq_four_of_two hnorm4 ha2_sq
    have hw_pm : w = 1 ∨ w = -1 := by
      rcases Int.natAbs_eq a with ha2 | ha2
      · left; rw [show (1 : ℍ[ℚ]) = qmk 1 0 0 0 from rfl]
        exact q_ext (by rw [ha, ha2, ha0]; norm_num) (by rw [hb, hb0]; norm_num)
          (by rw [hc, hc0]; norm_num) (by rw [hd, hd0]; norm_num)
      · right; rw [show (-1 : ℍ[ℚ]) = qmk (-1) 0 0 0 from rfl]
        exact q_ext (by rw [ha, ha2, ha0]; norm_num) (by rw [hb, hb0]; norm_num)
          (by rw [hc, hc0]; norm_num) (by rw [hd, hd0]; norm_num)
    rcases hw_pm with hw1 | hwm1
    · apply u12Q_inj
      show wi = wj
      calc wi = wj * w := by dsimp [w]; rw [← mul_assoc, hwj', one_mul]
        _ = wj := by rw [hw1, mul_one]
    · exfalso
      apply u12Q_ne_neg i j
      show wi = -wj
      calc wi = wj * w := by dsimp [w]; rw [← mul_assoc, hwj', one_mul]
        _ = -wj := by rw [hwm1, mul_neg_one]
  · exact (orbit_z_impossible hm hsum hgcd hnorm4 hpar e1 e2 e3 ha0).elim

private lemma mod4_sum_inv {g : ℍ[ℚ]} (hg : IsHurwitz g) {A : ℕ} (hng : g.normSq = A) (hAodd : A % 2 = 1)
    {x₀ y₀ z₀ x y z : ℤ} (hx₀ : x₀ % 2 = 1) (hy₀ : y₀ % 2 = 1) (hz₀ : z₀ % 2 = 1)
    (heq : g * qmk 0 x₀ y₀ z₀ * star g = (A : ℚ) • qmk 0 x y z) :
    (x + y + z) % 4 = (x₀ + y₀ + z₀) % 4 := by
  rcases hg with ⟨hx, hy, hz, hw, rfl⟩
  let g0 := qmk ((hx : ℚ) + (hw : ℚ) / 2) ((hy : ℚ) + (hw : ℚ) / 2)
    ((hz : ℚ) + (hw : ℚ) / 2) ((hw : ℚ) / 2)
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) heq
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) heq
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) heq
  have hsumQ : (g0 * qmk 0 x₀ y₀ z₀ * star g0).imI +
      (g0 * qmk 0 x₀ y₀ z₀ * star g0).imJ + (g0 * qmk 0 x₀ y₀ z₀ * star g0).imK =
      (A : ℚ) * ((x + y + z : ℤ) : ℚ) := by
    dsimp only [g0] at ⊢
    rw [h1, h2, h3]
    simp only [q_imI_smul, q_imJ_smul, q_imK_smul]
    push_cast; ring
  have hngZ : hx ^ 2 + hx * hw + hy ^ 2 + hy * hw + hz ^ 2 + hz * hw + hw ^ 2 = (A : ℤ) := by
    have hn := hng
    rw [Quaternion.normSq_def'] at hn
    dsimp [g0] at hn
    exact_mod_cast show ((hx ^ 2 + hx * hw + hy ^ 2 + hy * hw + hz ^ 2 + hz * hw + hw ^ 2 : ℤ) : ℚ) = A by
      push_cast; linarith
  obtain ⟨ax, hax⟩ : ∃ ax : ℤ, x₀ = 2 * ax + 1 := ⟨(x₀ - 1) / 2, by omega⟩
  obtain ⟨ay, hay⟩ : ∃ ay : ℤ, y₀ = 2 * ay + 1 := ⟨(y₀ - 1) / 2, by omega⟩
  obtain ⟨az, haz⟩ : ∃ az : ℤ, z₀ = 2 * az + 1 := ⟨(z₀ - 1) / 2, by omega⟩
  let Q : ℤ :=
    (-hy ^ 2 + hy * hz - hz ^ 2)
    + ax * (-hx * hz + hy * hz + hy * hw - hz ^ 2 - hz * hw)
    + ay * (hx * hy - hy ^ 2 + hy * hz + hz * hw)
    + az * (-hx * hy + hx * hz - hy ^ 2 - hy * hw - hz ^ 2)
  have hpolyQ : (g0 * qmk 0 x₀ y₀ z₀ * star g0).imI +
      (g0 * qmk 0 x₀ y₀ z₀ * star g0).imJ + (g0 * qmk 0 x₀ y₀ z₀ * star g0).imK =
      ((A : ℤ) * (x₀ + y₀ + z₀) + 4 * Q : ℤ) := by
    rw [← hngZ, hax, hay, haz]
    dsimp only [g0, Q]
    simp only [q_imI_mul, q_imJ_mul, q_imK_mul, q_re_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    push_cast
    ring
  have hZ : (A : ℤ) * (x + y + z) = (A : ℤ) * (x₀ + y₀ + z₀) + 4 * Q := by
    exact_mod_cast hsumQ.symm.trans hpolyQ
  have hdiff : (A : ℤ) * ((x + y + z) - (x₀ + y₀ + z₀)) = 4 * Q := by linarith
  have h4 : (4 : ℤ) ∣ (x + y + z) - (x₀ + y₀ + z₀) := by
    have hcop : IsCoprime (A : ℤ) 4 := by
      have hA2 : (A : ℤ) ^ 2 % 4 = 1 := by
        rcases (by omega : (A : ℤ) % 4 = 1 ∨ (A : ℤ) % 4 = 3) with h | h
        · rw [sq, Int.mul_emod, h]; norm_num
        · rw [sq, Int.mul_emod, h]; norm_num
      have h4dvd : (4 : ℤ) ∣ 1 - (A : ℤ) ^ 2 := Int.dvd_of_emod_eq_zero (by omega)
      refine ⟨(A : ℤ), (1 - (A : ℤ) ^ 2) / 4, ?_⟩
      have := Int.mul_ediv_cancel' h4dvd
      linarith
    exact hcop.symm.dvd_of_dvd_mul_left ⟨Q, hdiff⟩
  omega

/-! ## Part 4: Ideal-to-vector construction, reduced-form uniqueness, and Gauss lower bound -/

def reducedFormsSet (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
  {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

def signedRepsSet (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}

private def alphaOf (m : ℕ) (v₀ : ℍ[ℚ]) (q : ℕ × ℤ × ℕ) : ℍ[ℚ] :=
  if m % 8 = 3 then (((q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) + (1 / 2 : ℚ) • v₀
  else (((q.2.1 / 2 : ℤ) : ℚ) : ℍ[ℚ]) + v₀

private lemma mod8_3_odd_coords {m : ℕ} {x y z : ℤ} (hm : m % 8 = 3)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ)) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have tab : ∀ a b c : Fin 8, (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 8 = 3 →
      a.val % 2 = 1 ∧ b.val % 2 = 1 ∧ c.val % 2 = 1 := by decide
  have hx : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = m := by
    exact_mod_cast show (x.natAbs : ℤ) ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = m by
      simpa [Int.natCast_natAbs, sq_abs] using h
  have hm8 : ((x.natAbs % 8) ^ 2 + (y.natAbs % 8) ^ 2 + (z.natAbs % 8) ^ 2) % 8 = 3 := by
    have h1 := Nat.mod_modEq x.natAbs 8
    have h2 := Nat.mod_modEq y.natAbs 8
    have h3 := Nat.mod_modEq z.natAbs 8
    have hsum := ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)
    rw [Nat.ModEq, hx, hm] at hsum
    exact hsum
  obtain ⟨h1, h2, h3⟩ := tab ⟨x.natAbs % 8, Nat.mod_lt _ (by decide)⟩
    ⟨y.natAbs % 8, Nat.mod_lt _ (by decide)⟩ ⟨z.natAbs % 8, Nat.mod_lt _ (by decide)⟩ hm8
  have ha : ∀ t : ℤ, t.natAbs % 8 % 2 = 1 → t % 2 = 1 := by
    intro t ht
    rcases Int.natAbs_eq t with he | he <;> omega
  exact ⟨ha x h1, ha y h2, ha z h3⟩

private lemma alphaOf_isHurwitz {m D : ℕ} {x₀ y₀ z₀ : ℤ}
    (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    IsHurwitz (alphaOf m (qmk 0 x₀ y₀ z₀) q) := by
  have hdisc := hq.2.2.2.2.1
  rw [hD] at hdisc
  by_cases h3 : m % 8 = 3
  · rw [if_pos h3] at hdisc
    obtain ⟨hx, hy, hz⟩ := mod8_3_odd_coords h3 hv₀
    have hB : q.2.1 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
        have : 4 * ((q.1 : ℤ) * q.2.2 - k ^ 2) = m := by rw [hk] at hdisc; linarith
        omega
      · exact h
    obtain ⟨kb, hkb⟩ : ∃ kb : ℤ, q.2.1 = 2 * kb + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
    obtain ⟨kx, hkx⟩ : ∃ kx : ℤ, x₀ = 2 * kx + 1 := ⟨(x₀ - 1) / 2, by omega⟩
    obtain ⟨ky, hky⟩ : ∃ ky : ℤ, y₀ = 2 * ky + 1 := ⟨(y₀ - 1) / 2, by omega⟩
    obtain ⟨kz, hkz⟩ : ∃ kz : ℤ, z₀ = 2 * kz + 1 := ⟨(z₀ - 1) / 2, by omega⟩
    refine ⟨kb - kz, kx - kz, ky - kz, 2 * kz + 1, ?_⟩
    simp only [alphaOf, h3, if_true]
    refine q_ext ?_ ?_ ?_ ?_ <;>
      simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add,
        q_re_coe, q_imI_coe, q_imJ_coe, q_imK_coe,
        q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul] <;>
      push_cast [hkb, hkx, hky, hkz] <;> ring
  · rw [if_neg h3] at hdisc
    simp only [alphaOf, h3, if_false]
    refine isHurwitz_add (isHurwitz_intCast _) (isHurwitz_of_int_coords 0 x₀ y₀ z₀)

private lemma alphaOf_norm_and_sq {m D : ℕ} {x₀ y₀ z₀ : ℤ}
    (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    let α := alphaOf m (qmk 0 x₀ y₀ z₀) q
    α.normSq = (q.1 : ℚ) * (q.2.2 : ℚ) ∧
    α ^ 2 = (q.2.1 : ℚ) • α - ((q.1 * q.2.2 : ℕ) : ℍ[ℚ]) ∧
    α + star α = (q.2.1 : ℍ[ℚ]) := by
  have hdisc := hq.2.2.2.2.1
  rw [hD] at hdisc
  have hv₀q : (x₀ : ℚ) ^ 2 + y₀ ^ 2 + z₀ ^ 2 = m := by exact_mod_cast hv₀
  by_cases h3 : m % 8 = 3
  · rw [if_pos h3] at hdisc
    have hdiscQ : (4 : ℚ) * q.1 * q.2.2 - q.2.1 ^ 2 = m := by exact_mod_cast hdisc
    simp only [alphaOf, h3, if_true]
    refine ⟨?_, ?_, ?_⟩
    · rw [Quaternion.normSq_def']
      simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add, q_re_coe, q_imI_coe, q_imJ_coe, q_imK_coe,
        q_re_smul, q_imI_smul, q_imJ_smul, q_imK_smul]; linarith
    · rw [sq]
      refine q_ext ?_ ?_ ?_ ?_
      · simp; linarith
      · simp; ring
      · simp; ring
      · simp; ring
    · refine q_ext ?_ ?_ ?_ ?_ <;> simp
  · rw [if_neg h3] at hdisc
    have hBeven : (2 : ℤ) ∣ q.2.1 := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨k, hk⟩ : ∃ k : ℤ, q.2.1 = 2 * k + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
        rw [hk] at hdisc; push_cast at hdisc
        have : 4 * ((q.1 : ℤ) * q.2.2 - k * (k + 1) - m) = 1 := by linarith
        omega
    have hBdiv : ((q.2.1 / 2 : ℤ) : ℚ) = (q.2.1 : ℚ) / 2 := by
      obtain ⟨k, hk⟩ := hBeven
      rw [hk, Int.mul_ediv_cancel_left _ (by decide)]; push_cast; ring
    have hdiscQ : (4 : ℚ) * q.1 * q.2.2 - q.2.1 ^ 2 = 4 * m := by exact_mod_cast hdisc
    simp only [alphaOf, h3, if_false]
    refine ⟨?_, ?_, ?_⟩
    · rw [Quaternion.normSq_def']
      simp [hBdiv]; linarith
    · rw [sq]
      refine q_ext ?_ ?_ ?_ ?_
      · simp [hBdiv]; nlinarith [hdiscQ, hv₀q]
      · simp [hBdiv]; ring
      · simp [hBdiv]; ring
      · simp [hBdiv]; ring
    · refine q_ext ?_ ?_ ?_ ?_
      · simp [hBdiv]
      · simp
      · simp
      · simp

private lemma not_four_dvd_AC {m D : ℕ} (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    ¬ 4 ∣ q.1 * q.2.2 := by
  have hdisc := hq.2.2.2.2.1
  rw [hD] at hdisc
  by_cases h3 : m % 8 = 3
  · rw [if_pos h3] at hdisc
    have hB : q.2.1 % 2 = 1 := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
        have : 4 * ((q.1 : ℤ) * q.2.2 - k ^ 2) = m := by rw [hk] at hdisc; linarith
        omega
      · exact h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.2.1 = 2 * k + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
    have hsq : q.2.1 ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
      have hev : Even (k * (k + 1)) := Int.even_mul_succ_self k
      obtain ⟨t, ht⟩ := hev
      have ht2 : k * (k + 1) / 2 = t := by omega
      rw [hk, ht2, show (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 by ring, ht]; ring
    intro hdv
    obtain ⟨s, hs⟩ := hdv
    have : (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) = 16 * (s : ℤ) := by
      have : (q.1 : ℤ) * q.2.2 = 4 * s := by exact_mod_cast hs
      linarith
    omega
  · rw [if_neg h3] at hdisc
    intro hdv
    obtain ⟨k, hk⟩ : ∃ k : ℤ, q.2.1 = 2 * k := by
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨t, ht⟩ : ∃ t : ℤ, q.2.1 = 2 * t + 1 := ⟨(q.2.1 - 1) / 2, by omega⟩
        rw [ht] at hdisc; push_cast at hdisc
        have : 4 * ((q.1 : ℤ) * q.2.2 - t * (t + 1) - m) = 1 := by linarith
        omega
    obtain ⟨s, hs⟩ := hdv
    have h1 : 4 * (s : ℤ) - k ^ 2 = (m : ℤ) := by
      have hsZ : (q.1 : ℤ) * q.2.2 = 4 * s := by exact_mod_cast hs
      rw [hk] at hdisc; push_cast at hdisc
      linarith
    have hk2 : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h
        rw [ht]; left; ring_nf; omega
      · obtain ⟨t, ht⟩ := show ∃ t : ℤ, k = 2 * t + 1 from ⟨(k - 1) / 2, by omega⟩
        rw [ht]; right; ring_nf; omega
    omega

private lemma ideal_inter_int {m D : ℕ} (h4 : ¬ 4 ∣ m) (_h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D)
    {u v : ℍ[ℚ]} (hu : IsHurwitz u) (hv : IsHurwitz v)
    {k : ℤ} (hk : u * (q.1 : ℍ[ℚ]) + v * alphaOf m (qmk 0 x₀ y₀ z₀) q = (k : ℍ[ℚ])) :
    (q.1 : ℤ) ∣ k := by
  let v₀ := qmk 0 x₀ y₀ z₀
  let α := alphaOf m v₀ q
  obtain ⟨hαnorm, _, hαtr⟩ := alphaOf_norm_and_sq hv₀ hD hq
  have hαH := alphaOf_isHurwitz hv₀ hD hq
  have hApos : 0 < q.1 := hq.1
  by_contra hnot
  let d : ℕ := Nat.gcd k.natAbs q.1
  have hd_dvd_A : d ∣ q.1 := Nat.gcd_dvd_right _ _
  have hd_dvd_k : (d : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_lt : d < q.1 := lt_of_le_of_ne (Nat.le_of_dvd hApos hd_dvd_A) (fun h => by
    apply hnot; rw [← h]; exact hd_dvd_k)
  let s_a := Nat.gcdA k.natAbs q.1
  let s_b := Nat.gcdB k.natAbs q.1
  have hbezN : (d : ℤ) = k.natAbs * s_a + q.1 * s_b := Nat.gcd_eq_gcd_ab k.natAbs q.1
  let sgn : ℤ := if 0 ≤ k then 1 else -1
  have hsgn : (k.natAbs : ℤ) = sgn * k := by
    dsimp [sgn]; rcases Int.natAbs_eq k with h | h <;> split_ifs <;> omega
  let u' : ℍ[ℚ] := ((sgn * s_a : ℤ) : ℍ[ℚ]) * u + (s_b : ℍ[ℚ])
  let v' : ℍ[ℚ] := ((sgn * s_a : ℤ) : ℍ[ℚ]) * v
  have hu' : IsHurwitz u' := isHurwitz_add (isHurwitz_mul (isHurwitz_intCast _) hu) (isHurwitz_intCast _)
  have hv' : IsHurwitz v' := isHurwitz_mul (isHurwitz_intCast _) hv
  have hd_eq : u' * (q.1 : ℍ[ℚ]) + v' * α = (d : ℍ[ℚ]) := by
    have hs1 : ((sgn * s_a : ℤ) : ℍ[ℚ]) * (k : ℍ[ℚ]) = ((k.natAbs * s_a : ℤ) : ℍ[ℚ]) := by
      rw [← Int.cast_mul, hsgn]; congr 1; ring
    calc u' * (q.1 : ℍ[ℚ]) + v' * α
        = ((sgn * s_a : ℤ) : ℍ[ℚ]) * (u * (q.1 : ℍ[ℚ]) + v * α) + (s_b : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) := by
          dsimp [u', v']; noncomm_ring
      _ = ((sgn * s_a : ℤ) : ℍ[ℚ]) * (k : ℍ[ℚ]) + (s_b : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) := by rw [hk]
      _ = ((k.natAbs * s_a + q.1 * s_b : ℤ) : ℍ[ℚ]) := by
        rw [hs1]; push_cast; rw [coe_intCast_comm s_b (q.1 : ℍ[ℚ])]
      _ = (d : ℍ[ℚ]) := by rw [← hbezN]; norm_cast
  have hmul : (d : ℍ[ℚ]) * star α = (q.1 : ℍ[ℚ]) * (u' * star α + v' * (q.2.2 : ℍ[ℚ])) := by
    have hαstar : α * star α = (q.1 : ℍ[ℚ]) * (q.2.2 : ℍ[ℚ]) := by
      rw [Quaternion.self_mul_star, hαnorm]; push_cast; rfl
    calc (d : ℍ[ℚ]) * star α = (u' * (q.1 : ℍ[ℚ]) + v' * α) * star α := by rw [hd_eq]
      _ = u' * ((q.1 : ℍ[ℚ]) * star α) + v' * (α * star α) := by noncomm_ring
      _ = u' * (star α * (q.1 : ℍ[ℚ])) + v' * ((q.2.2 : ℍ[ℚ]) * (q.1 : ℍ[ℚ])) := by
        rw [hαstar, coe_natCast_comm q.1, coe_natCast_comm q.1 (q.2.2 : ℍ[ℚ])]
      _ = (q.1 : ℍ[ℚ]) * (u' * star α + v' * (q.2.2 : ℍ[ℚ])) := by
        rw [coe_natCast_comm q.1 (u' * star α + v' * (q.2.2 : ℍ[ℚ]))]
        noncomm_ring
  let w0 : ℍ[ℚ] := u' * star α + v' * (q.2.2 : ℍ[ℚ])
  have hw0H : IsHurwitz w0 :=
    isHurwitz_add (isHurwitz_mul hu' (isHurwitz_star hαH)) (isHurwitz_mul hv' (isHurwitz_natCast _))
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hApos
  obtain ⟨r, hr⟩ := hd_dvd_A
  have hr_gt1 : 1 < r := by
    by_contra! hle
    interval_cases r <;> simp at hr <;> omega
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr_gt1.ne'
  obtain ⟨t, ht⟩ := hpr
  have hApdt : q.1 = d * p * t := by rw [hr, ht]; ring
  let w : ℍ[ℚ] := (t : ℍ[ℚ]) * w0
  have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_natCast t) hw0H
  have hstar_eq : star α = (p : ℍ[ℚ]) * w := by
    have h1 : (d : ℍ[ℚ]) * star α = (d : ℍ[ℚ]) * ((p : ℍ[ℚ]) * w) := by
      rw [hmul, hApdt]
      dsimp [w, w0]
      rw [Nat.cast_mul, Nat.cast_mul]
      noncomm_ring
    exact mul_left_cancel₀ (natCast_q_ne_zero hd_pos.ne') h1
  have hstar_val : star α = (q.2.1 : ℍ[ℚ]) - α := by
    rw [eq_sub_iff_add_eq', hαtr]
  by_cases hp2 : p = 2
  · subst hp2
    have hAeven : 2 ∣ q.1 := ⟨d * t, by rw [hApdt]; ring⟩
    have hm3 : m % 8 ≠ 3 := by
      intro h3
      have hdisc := hq.2.2.2.2.1
      rw [hD, if_pos h3] at hdisc
      obtain ⟨uA, huA⟩ := hAeven
      have hq1_2 : (q.1 : ℤ) = 2 * uA := by exact_mod_cast huA
      have : q.2.1 ^ 2 = 8 * (uA * q.2.2) - m := by
        rw [hq1_2] at hdisc; linarith
      have hB_mod8 := sq_mod8 q.2.1
      set P : ℤ := uA * q.2.2
      set Bsq : ℤ := q.2.1 ^ 2
      have hP_eq : Bsq = 8 * P - (m : ℤ) := this
      have hm8 : (m : ℤ) % 8 = 3 := by exact_mod_cast h3
      rcases hB_mod8 with h0 | h1 | h4' <;> omega
    have hBeven : (2 : ℤ) ∣ q.2.1 := by
      have hdisc := hq.2.2.2.2.1
      rw [hD, if_neg hm3] at hdisc
      rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · obtain ⟨k, hk⟩ := show ∃ k : ℤ, q.2.1 = 2 * k + 1 from ⟨(q.2.1 - 1) / 2, by omega⟩
        rw [hk] at hdisc; ring_nf at hdisc; omega
    obtain ⟨kb, hkb⟩ := hBeven
    have hstar_c : star α = qmk (kb : ℚ) (-x₀) (-y₀) (-z₀) := by
      rw [hstar_val]
      simp only [α, alphaOf, hm3, if_false, v₀]
      have hkb_div : ((q.2.1 / 2 : ℤ) : ℚ) = (kb : ℚ) := by
        rw [hkb, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
      have hB_q : (q.2.1 : ℚ) = 2 * kb := by exact_mod_cast hkb
      refine q_ext ?_ ?_ ?_ ?_
      · simp; rw [hkb_div, hB_q]; ring
      · simp
      · simp
      · simp
    rcases hwH with ⟨wx, wy, wz, ww, hweq⟩
    have h0 : (kb : ℚ) = 2 * ((wx : ℚ) + (ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.re) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_re_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast] at this
      push_cast at this; linarith
    have h1 : -(x₀ : ℚ) = 2 * ((wy : ℚ) + (ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.imI) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_imI_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast, zero_mul, add_zero, sub_zero] at this
      push_cast at this; linarith
    have h2 : -(y₀ : ℚ) = 2 * ((wz : ℚ) + (ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.imJ) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_imJ_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast, zero_mul, add_zero, sub_zero] at this
      push_cast at this; linarith
    have h3 : -(z₀ : ℚ) = 2 * ((ww : ℚ) / 2) := by
      have := congrArg (fun q : ℍ[ℚ] => q.imK) hstar_eq
      rw [hstar_c, hweq] at this
      simp only [q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast, Quaternion.imJ_natCast,
        Quaternion.imK_natCast, zero_mul, add_zero, sub_zero] at this
      push_cast at this; linarith
    have hkbe : kb = 2 * wx + ww := by exact_mod_cast (by linarith : (kb : ℚ) = 2 * wx + ww)
    have hxe : -x₀ = 2 * wy + ww := by exact_mod_cast (by linarith : (-x₀ : ℚ) = 2 * wy + ww)
    have hye : -y₀ = 2 * wz + ww := by exact_mod_cast (by linarith : (-y₀ : ℚ) = 2 * wz + ww)
    have hze : -z₀ = ww := by exact_mod_cast (by linarith : (-z₀ : ℚ) = ww)
    rcases Int.emod_two_eq_zero_or_one ww with hww | hww
    · have : (4 : ℤ) ∣ x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 := by
        obtain ⟨k, rfl⟩ := Int.dvd_of_emod_eq_zero hww
        have : x₀ = 2 * (-wy - k) := by omega
        have : y₀ = 2 * (-wz - k) := by omega
        have : z₀ = 2 * (-k) := by omega
        rw [‹x₀ = _›, ‹y₀ = _›, ‹z₀ = _›]; ring_nf; omega
      rw [hv₀] at this
      exact h4 (Int.natCast_dvd.mp this)
    · have : (x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2) % 8 = 3 := by
        have hx8 : x₀ % 2 = 1 := by omega
        have hy8 : y₀ % 2 = 1 := by omega
        have hz8 : z₀ % 2 = 1 := by omega
        have sq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := by
          intro t ht; obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨(t - 1)/2, by omega⟩
          obtain ⟨s, hs⟩ := Int.even_mul_succ_self k
          have : (2 * k + 1) ^ 2 = 8 * s + 1 := by linarith
          omega
        have := sq8 x₀ hx8; have := sq8 y₀ hy8; have := sq8 z₀ hz8
        omega
      rw [hv₀] at this
      exact hm3 (by omega)
  · rcases hwH with ⟨wx, wy, wz, ww, hweq⟩
    have hp_odd : (p : ℤ) ≠ 2 := by exact_mod_cast hp2
    have h1 := congrArg (fun q : ℍ[ℚ] => 2 * q.imI) hstar_eq
    have h2 := congrArg (fun q : ℍ[ℚ] => 2 * q.imJ) hstar_eq
    have h3 := congrArg (fun q : ℍ[ℚ] => 2 * q.imK) hstar_eq
    rw [hweq] at h1 h2 h3
    simp only [q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast,
      Quaternion.imJ_natCast, Quaternion.imK_natCast] at h1 h2 h3
    by_cases hm3 : m % 8 = 3
    · have hst : (star α).imI = -x₀ / 2 ∧ (star α).imJ = -y₀ / 2 ∧ (star α).imK = -z₀ / 2 := by
        rw [hstar_val]; simp [α, alphaOf, hm3, v₀]; refine ⟨by ring, by ring, by ring⟩
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx_dvd : (p : ℤ) ∣ x₀ := ⟨-(2 * wy + ww), by exact_mod_cast (by push_cast; linarith : (x₀ : ℚ) = (p : ℚ) * (-(2 * wy + ww : ℤ) : ℤ))⟩
      have hy_dvd : (p : ℤ) ∣ y₀ := ⟨-(2 * wz + ww), by exact_mod_cast (by push_cast; linarith : (y₀ : ℚ) = (p : ℚ) * (-(2 * wz + ww : ℤ) : ℤ))⟩
      have hz_dvd : (p : ℤ) ∣ z₀ := ⟨-ww, by exact_mod_cast (by push_cast; linarith : (z₀ : ℚ) = (p : ℚ) * (-ww : ℤ))⟩
      have hpg := Nat.dvd_gcd (Int.natCast_dvd.mp hx_dvd)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hy_dvd) (Int.natCast_dvd.mp hz_dvd))
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
    · have hst : (star α).imI = -x₀ ∧ (star α).imJ = -y₀ ∧ (star α).imK = -z₀ := by
        rw [hstar_val]; simp [α, alphaOf, hm3, v₀]
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx2_dvd : (p : ℤ) ∣ 2 * x₀ := ⟨-(2 * wy + ww), by exact_mod_cast (by push_cast; linarith : 2 * (x₀ : ℚ) = (p : ℚ) * (-(2 * wy + ww : ℤ) : ℤ))⟩
      have hy2_dvd : (p : ℤ) ∣ 2 * y₀ := ⟨-(2 * wz + ww), by exact_mod_cast (by push_cast; linarith : 2 * (y₀ : ℚ) = (p : ℚ) * (-(2 * wz + ww : ℤ) : ℤ))⟩
      have hz2_dvd : (p : ℤ) ∣ 2 * z₀ := ⟨-ww, by exact_mod_cast (by push_cast; linarith : 2 * (z₀ : ℚ) = (p : ℚ) * (-ww : ℤ))⟩
      have hpcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hx_dvd : p ∣ x₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd : p ∣ y₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd : p ∣ z₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz2_dvd)
      have hpg := Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)

private lemma alpha_ne_prime_mul {m D : ℕ} (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D)
    {p : ℕ} (hp : p.Prime) {w : ℍ[ℚ]} (hwH : IsHurwitz w) :
    alphaOf m (qmk 0 x₀ y₀ z₀) q ≠ (p : ℍ[ℚ]) * w := by
  intro heq
  let v₀ := qmk 0 x₀ y₀ z₀
  let α := alphaOf m v₀ q
  obtain ⟨hαnorm, _, _⟩ := alphaOf_norm_and_sq hv₀ hD hq
  by_cases hp2 : p = 2
  · subst hp2
    have h4dvd : 4 ∣ q.1 * q.2.2 := by
      obtain ⟨nw, hnw⟩ := isHurwitz_normSq_nat hwH
      have hmul : α.normSq = 4 * (nw : ℚ) := by
        calc α.normSq = (((2 : ℕ) : ℍ[ℚ]) * w).normSq := congrArg Quaternion.normSq (by dsimp [α, v₀]; exact heq)
          _ = ((2 : ℕ) : ℍ[ℚ]).normSq * w.normSq := map_mul _ _ _
          _ = 4 * nw := by rw [natCast_q_normSq 2, hnw]; norm_num
      rw [hαnorm] at hmul
      have hZ : q.1 * q.2.2 = 4 * nw := by exact_mod_cast hmul
      exact ⟨nw, hZ⟩
    exact not_four_dvd_AC h4 h7 hD hq h4dvd
  · rcases hwH with ⟨wx, wy, wz, ww, hweq⟩
    have h1 := congrArg (fun z : ℍ[ℚ] => 2 * z.imI) heq
    have h2 := congrArg (fun z : ℍ[ℚ] => 2 * z.imJ) heq
    have h3 := congrArg (fun z : ℍ[ℚ] => 2 * z.imK) heq
    rw [hweq] at h1 h2 h3
    simp only [q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast,
      Quaternion.imJ_natCast, Quaternion.imK_natCast] at h1 h2 h3
    by_cases hm3 : m % 8 = 3
    · have hst : α.imI = x₀ / 2 ∧ α.imJ = y₀ / 2 ∧ α.imK = z₀ / 2 := by
        simp [α, alphaOf, hm3, v₀]; refine ⟨by ring, by ring, by ring⟩
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx_dvd : (p : ℤ) ∣ x₀ := ⟨2 * wy + ww, by exact_mod_cast show (x₀ : ℚ) = p * (2 * wy + ww) by linarith⟩
      have hy_dvd : (p : ℤ) ∣ y₀ := ⟨2 * wz + ww, by exact_mod_cast show (y₀ : ℚ) = p * (2 * wz + ww) by linarith⟩
      have hz_dvd : (p : ℤ) ∣ z₀ := ⟨ww, by exact_mod_cast show (z₀ : ℚ) = p * ww by linarith⟩
      have hpg := Nat.dvd_gcd (Int.natCast_dvd.mp hx_dvd)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hy_dvd) (Int.natCast_dvd.mp hz_dvd))
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
    · have hst : α.imI = x₀ ∧ α.imJ = y₀ ∧ α.imK = z₀ := by
        simp [α, alphaOf, hm3, v₀]
      rw [hst.1] at h1; rw [hst.2.1] at h2; rw [hst.2.2] at h3
      have hx2_dvd : (p : ℤ) ∣ 2 * x₀ := ⟨2 * wy + ww, by exact_mod_cast show 2 * (x₀ : ℚ) = p * (2 * wy + ww) by linarith⟩
      have hy2_dvd : (p : ℤ) ∣ 2 * y₀ := ⟨2 * wz + ww, by exact_mod_cast show 2 * (y₀ : ℚ) = p * (2 * wz + ww) by linarith⟩
      have hz2_dvd : (p : ℤ) ∣ 2 * z₀ := ⟨ww, by exact_mod_cast show 2 * (z₀ : ℚ) = p * ww by linarith⟩
      have hpcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hx_dvd : p ∣ x₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd : p ∣ y₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd : p ∣ z₀.natAbs := hpcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hz2_dvd)
      have hpg := Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)

private structure IdealRep (m : ℕ) (v₀ : ℍ[ℚ]) (q : ℕ × ℤ × ℕ) where
  g : ℍ[ℚ]
  u : ℍ[ℚ]
  v : ℍ[ℚ]
  y : ℍ[ℚ]
  gH : IsHurwitz g
  uH : IsHurwitz u
  vH : IsHurwitz v
  yH : IsHurwitz y
  lin : g = u * (q.1 : ℍ[ℚ]) + v * alphaOf m v₀ q
  divA : star g * g = (q.1 : ℍ[ℚ])
  divAlpha : alphaOf m v₀ q = y * g
  normG : g.normSq = q.1
  normY : y.normSq = q.2.2
  vx : ℤ
  vy : ℤ
  vz : ℤ
  v_eq : g * v₀ * star g = (q.1 : ℚ) • qmk 0 vx vy vz
  v_mem : (vx, vy, vz) ∈ signedRepsSet m

private lemma build_idealRep {m D : ℕ} (_hm0 : 0 < m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q : ℕ × ℤ × ℕ} (hq : q ∈ reducedFormsSet D) :
    ∃ _r : IdealRep m (qmk 0 x₀ y₀ z₀) q, True := by
  let v₀ := qmk 0 x₀ y₀ z₀
  let α := alphaOf m v₀ q
  have hαH := alphaOf_isHurwitz hv₀ hD hq
  obtain ⟨hαnorm, hαsq, hαtr⟩ := alphaOf_norm_and_sq hv₀ hD hq
  obtain ⟨g, u, v, x, y, hgH, huH, hvH, hxH, hyH, hlin, hdivA, hdivα⟩ :=
    hurwitz_rightGCD (isHurwitz_natCast q.1) hαH
  obtain ⟨ng, hng⟩ := isHurwitz_normSq_nat hgH
  have hApos : 0 < q.1 := hq.1
  have hgne : g ≠ 0 := by
    intro hg0; rw [hg0, mul_zero] at hdivA
    have : (q.1 : ℚ) = 0 := congrArg (fun z : ℍ[ℚ] => z.re) hdivA
    exact hApos.ne' (by exact_mod_cast this)
  have hng_pos : 0 < ng := by
    have : (0 : ℚ) < g.normSq := lt_of_le_of_ne Quaternion.normSq_nonneg
      (Ne.symm (Quaternion.normSq_ne_zero.mpr hgne))
    rw [hng] at this; exact_mod_cast this
  have hng_mem : (star g * u) * (q.1 : ℍ[ℚ]) + (star g * v) * α = ((ng : ℤ) : ℍ[ℚ]) := by
    calc (star g * u) * (q.1 : ℍ[ℚ]) + (star g * v) * α
        = star g * (u * (q.1 : ℍ[ℚ]) + v * α) := by noncomm_ring
      _ = star g * g := by rw [← hlin]
      _ = g.normSq := Quaternion.star_mul_self g
      _ = ((ng : ℤ) : ℍ[ℚ]) := by rw [hng]; norm_cast
  have hAdvd : q.1 ∣ ng := Int.natCast_dvd.mp (ideal_inter_int h4 h7 hD hv₀ hgcd hq
    (isHurwitz_mul (isHurwitz_star hgH) huH) (isHurwitz_mul (isHurwitz_star hgH) hvH) hng_mem)
  obtain ⟨k, hk⟩ := hAdvd
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hkx : (k : ℍ[ℚ]) * x = star g := by
    have hmul : (q.1 : ℍ[ℚ]) * ((k : ℍ[ℚ]) * x) = (q.1 : ℍ[ℚ]) * star g := by
      have hqx : (q.1 : ℍ[ℚ]) * x = x * (q.1 : ℍ[ℚ]) := coe_natCast_comm q.1 x
      have hkx' : (k : ℍ[ℚ]) * x = x * (k : ℍ[ℚ]) := coe_natCast_comm k x
      calc (q.1 : ℍ[ℚ]) * ((k : ℍ[ℚ]) * x)
          = ((q.1 : ℍ[ℚ]) * x) * (k : ℍ[ℚ]) := by rw [hkx']; noncomm_ring
        _ = x * ((q.1 : ℍ[ℚ]) * (k : ℍ[ℚ])) := by rw [hqx]; noncomm_ring
        _ = x * (g * star g) := by
          rw [Quaternion.self_mul_star g, hng, hk]; push_cast; rfl
        _ = (x * g) * star g := by noncomm_ring
        _ = (q.1 : ℍ[ℚ]) * star g := by rw [← hdivA]
    exact mul_left_cancel₀ (natCast_q_ne_zero hApos.ne') hmul
  have hk_eq1 : k = 1 := by
    by_contra hk1
    obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨t, ht⟩ := hpk
    have hg_fac : g = (p : ℍ[ℚ]) * ((t : ℍ[ℚ]) * star x) := by
      have h1 : g = star ((k : ℍ[ℚ]) * x) := by rw [hkx, star_star]
      rw [h1, ht, Nat.cast_mul, star_mul, star_mul, star_natCast_q p, star_natCast_q t,
        coe_natCast_comm t (star x), coe_natCast_comm p (star x * (t : ℍ[ℚ]))]
      noncomm_ring
    have hα_fac : α = (p : ℍ[ℚ]) * (y * ((t : ℍ[ℚ]) * star x)) := by
      dsimp [α, v₀]; rw [hdivα, hg_fac, ← mul_assoc y (p : ℍ[ℚ]), mul_natCast_comm y p, mul_assoc]
    exact alpha_ne_prime_mul h4 h7 hD hv₀ hgcd hq hp
      (isHurwitz_mul hyH (isHurwitz_mul (isHurwitz_natCast t) (isHurwitz_star hxH))) hα_fac
  have hngA : g.normSq = q.1 := by rw [hng, hk, hk_eq1, mul_one]
  have hx_eq : x = star g := by simpa [hk_eq1] using hkx
  have hstar_g : star g * g = (q.1 : ℍ[ℚ]) := by rw [Quaternion.star_mul_self g, hngA]; norm_cast
  have hg_star : g * star g = (q.1 : ℍ[ℚ]) := by rw [Quaternion.self_mul_star g, hngA]; norm_cast
  have hy_norm : y.normSq = q.2.2 := by
    have h1 : (q.1 : ℚ) * y.normSq = (q.1 : ℚ) * (q.2.2 : ℚ) := by
      calc (q.1 : ℚ) * y.normSq = y.normSq * (q.1 : ℚ) := mul_comm _ _
        _ = y.normSq * g.normSq := by rw [hngA]
        _ = (y * g).normSq := (map_mul _ _ _).symm
        _ = α.normSq := by dsimp [α, v₀]; rw [← hdivα]
        _ = (q.1 : ℚ) * (q.2.2 : ℚ) := hαnorm
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hApos.ne') h1
  -- Define β = (u * A + v * B) * y - v * C * x
  let β : ℍ[ℚ] := (u * (q.1 : ℍ[ℚ]) + v * (q.2.1 : ℚ)) * y - v * (q.2.2 : ℍ[ℚ]) * x
  have hβH : IsHurwitz β :=
    isHurwitz_sub
      (isHurwitz_mul (isHurwitz_add (isHurwitz_mul huH (isHurwitz_natCast _))
        (isHurwitz_mul hvH (isHurwitz_intCast _))) hyH)
      (isHurwitz_mul (isHurwitz_mul hvH (isHurwitz_natCast _)) hxH)
  have hgα : g * α = β * g := by
    calc g * α = (u * (q.1 : ℍ[ℚ]) + v * α) * α := by rw [hlin]
      _ = u * ((q.1 : ℍ[ℚ]) * α) + v * (α ^ 2) := by rw [sq]; noncomm_ring
      _ = u * ((q.1 : ℍ[ℚ]) * α) + v * ((q.2.1 : ℚ) • α - ((q.1 * q.2.2 : ℕ) : ℍ[ℚ])) := by rw [hαsq]
      _ = (u * (q.1 : ℍ[ℚ]) + v * (q.2.1 : ℍ[ℚ])) * α - v * (q.2.2 : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) := by
        rw [← Quaternion.coe_mul_eq_smul]; push_cast
        rw [coe_natCast_comm q.1 (q.2.2 : ℍ[ℚ])]
        noncomm_ring
      _ = (u * (q.1 : ℍ[ℚ]) + v * (q.2.1 : ℍ[ℚ])) * (y * g) - v * (q.2.2 : ℍ[ℚ]) * (x * g) := by
        dsimp [α, v₀]; rw [← hdivα, ← hdivA]
      _ = β * g := by dsimp [β]; push_cast; noncomm_ring
  have hAβ : (q.1 : ℍ[ℚ]) * β = g * α * star g := by
    calc (q.1 : ℍ[ℚ]) * β = β * (q.1 : ℍ[ℚ]) := coe_natCast_comm _ _
      _ = β * (g * star g) := by rw [hg_star]
      _ = (β * g) * star g := by noncomm_ring
      _ = g * α * star g := by rw [← hgα]
  let vq_rat : ℍ[ℚ] := ((q.1 : ℚ)⁻¹) • (g * v₀ * star g)
  have hvq_re : vq_rat.re = 0 := by
    have hv0_star : star v₀ = -v₀ := Quaternion.star_eq_neg.mpr rfl
    have hst : star (g * v₀ * star g) = -(g * v₀ * star g) := by
      simp only [star_mul, star_star, hv0_star]; noncomm_ring
    have hre := Quaternion.star_eq_neg.mp hst
    simp [vq_rat, hre]
  have hgv_eq : g * v₀ * star g = (q.1 : ℚ) • vq_rat := by
    dsimp [vq_rat]
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hApos.ne'), one_smul]
  -- Show vq_rat has integer coordinates
  have hvq_ints : ∃ vx vy vz : ℤ, vq_rat = qmk 0 vx vy vz := by
    rcases hβH with ⟨bx, by_, bz, bw, hbeq⟩
    by_cases hm3 : m % 8 = 3
    · have hα_eq : g * α * star g = (((q.1 : ℚ) * (q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) +
          (1 / 2 : ℚ) • (g * v₀ * star g) := by
        simp only [α, alphaOf, hm3, if_true]
        rw [mul_add, add_mul]
        congr 1
        · rw [mul_coe_comm g ((q.2.1 : ℚ) / 2), mul_assoc, hg_star]
          (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
        · exact q_smul_conj (1 / 2) g v₀
      have hβ_rel : β = (((q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) + (1 / 2 : ℚ) • vq_rat := by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        rw [hAβ, hα_eq, hgv_eq, mul_add]
        congr 1
        · (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
        · rw [q_smul_nat_comm q.1 (1 / 2), smul_smul]
      have h1 := congrArg (fun t : ℍ[ℚ] => t.imI) hβ_rel
      have h2 := congrArg (fun t : ℍ[ℚ] => t.imJ) hβ_rel
      have h3 := congrArg (fun t : ℍ[ℚ] => t.imK) hβ_rel
      rw [hbeq] at h1 h2 h3
      simp only [q_imI_add, q_imJ_add, q_imK_add, q_imI_coe, q_imJ_coe, q_imK_coe, zero_add,
        q_imI_smul, q_imJ_smul, q_imK_smul] at h1 h2 h3
      refine ⟨2 * by_ + bw, 2 * bz + bw, bw, q_ext hvq_re ?_ ?_ ?_⟩ <;>
        push_cast <;> linarith
    · have hα_eq : g * α * star g = ((q.1 : ℚ) * ((q.2.1 / 2 : ℤ) : ℚ) : ℍ[ℚ]) + (g * v₀ * star g) := by
        simp only [α, alphaOf, hm3, if_false]
        rw [mul_add, add_mul]
        congr 1
        · rw [mul_coe_comm g ((q.2.1 / 2 : ℤ) : ℚ), mul_assoc, hg_star]
          (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
      have hβ_rel : β = ((q.2.1 / 2 : ℤ) : ℍ[ℚ]) + vq_rat := by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        rw [hAβ, hα_eq, hgv_eq, mul_add]
        congr 1
        · refine q_ext ?_ ?_ ?_ ?_ <;> simp
      have h0 := congrArg (fun t : ℍ[ℚ] => t.re) hβ_rel
      have h1 := congrArg (fun t : ℍ[ℚ] => t.imI) hβ_rel
      have h2 := congrArg (fun t : ℍ[ℚ] => t.imJ) hβ_rel
      have h3 := congrArg (fun t : ℍ[ℚ] => t.imK) hβ_rel
      rw [hbeq] at h0 h1 h2 h3
      simp only [q_re_add, q_imI_add, q_imJ_add, q_imK_add, hvq_re, add_zero] at h0 h1 h2 h3
      have hre_int : ((q.2.1 / 2 : ℤ) : ℚ) = bx + (bw : ℚ) / 2 := by
        simpa [Quaternion.re_intCast] using h0.symm
      have hbw_even : 2 ∣ bw := by
        have h2q : 2 * ((q.2.1 / 2 : ℤ) : ℚ) = 2 * bx + bw := by linarith
        have h2z : 2 * (q.2.1 / 2) = 2 * bx + bw := by exact_mod_cast h2q
        exact ⟨q.2.1 / 2 - bx, by omega⟩
      obtain ⟨kw, rfl⟩ := hbw_even
      have hz : ((q.2.1 / 2 : ℤ) : ℍ[ℚ]).imI = 0 ∧ ((q.2.1 / 2 : ℤ) : ℍ[ℚ]).imJ = 0 ∧
          ((q.2.1 / 2 : ℤ) : ℍ[ℚ]).imK = 0 := ⟨rfl, rfl, rfl⟩
      rw [hz.1, zero_add] at h1; rw [hz.2.1, zero_add] at h2; rw [hz.2.2, zero_add] at h3
      push_cast at h1 h2 h3
      refine ⟨by_ + kw, bz + kw, kw, q_ext hvq_re ?_ ?_ ?_⟩ <;> push_cast <;> linarith
  obtain ⟨vx, vy, vz, hvq_eq⟩ := hvq_ints
  rw [hvq_eq] at hgv_eq
  have hv_norm : vx ^ 2 + vy ^ 2 + vz ^ 2 = (m : ℤ) := by
    have hns : (g * v₀ * star g).normSq = (q.1 : ℚ) ^ 2 * (m : ℚ) := by
      rw [map_mul, map_mul, Quaternion.normSq_star, hngA, mul_assoc, mul_comm v₀.normSq, ← mul_assoc]
      have hv0n : v₀.normSq = m := by rw [Quaternion.normSq_def']; simp [v₀]; exact_mod_cast hv₀
      rw [hv0n]; ring
    have hns2 : (g * v₀ * star g).normSq = (q.1 : ℚ) ^ 2 * ((vx : ℚ) ^ 2 + vy ^ 2 + vz ^ 2) := by
      rw [hgv_eq, Quaternion.normSq_smul, Quaternion.normSq_def']; simp
    have hq0 : (q.1 : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hApos.ne')
    exact_mod_cast show ((vx : ℚ) ^ 2 + vy ^ 2 + vz ^ 2) = m by
      exact mul_left_cancel₀ hq0 (hns2.symm.trans hns)
  have hv_gcd : Nat.gcd vx.natAbs (Nat.gcd vy.natAbs vz.natAbs) = 1 := by
    by_contra hgne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgne1
    have hpx : (p : ℤ) ∣ vx := Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
    have hpy : (p : ℤ) ∣ vy := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
    have hpz : (p : ℤ) ∣ vz := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h4v : (4 : ℤ) ∣ vx ^ 2 + vy ^ 2 + vz ^ 2 := by
        obtain ⟨ax, rfl⟩ := hpx; obtain ⟨ay, rfl⟩ := hpy; obtain ⟨az, rfl⟩ := hpz
        ring_nf; omega
      rw [hv_norm] at h4v
      exact h4 (Int.natCast_dvd.mp h4v)
    obtain ⟨ax, hax⟩ := hpx; obtain ⟨ay, hay⟩ := hpy; obtain ⟨az, haz⟩ := hpz
    let wv : ℍ[ℚ] := qmk 0 ax ay az
    have hwvH : IsHurwitz wv := isHurwitz_of_int_coords 0 ax ay az
    have hv_eq_pw : qmk 0 vx vy vz = (p : ℚ) • wv := by
      refine q_ext (by simp [wv]) (by simp [wv, hax]) (by simp [wv, hay]) (by simp [wv, haz])
    by_cases hpA : p ∣ q.1
    · have hdisc := hq.2.2.2.2.1
      rw [hD] at hdisc
      have hp_dvd_m : (p : ℤ) ^ 2 ∣ (m : ℤ) := by
        refine ⟨ax ^ 2 + ay ^ 2 + az ^ 2, ?_⟩
        rw [← hv_norm, hax, hay, haz]; ring
      have hpB : (p : ℤ) ∣ q.2.1 := by
        have hpA' : (p : ℤ) ∣ q.1 := Int.natCast_dvd.mpr hpA
        rcases hpA' with ⟨kA, hkA⟩
        rcases hp_dvd_m with ⟨km, hkm⟩
        have hB2 : (p : ℤ) ∣ q.2.1 ^ 2 := by
          split_ifs at hdisc with hm3
          · exact ⟨4 * kA * q.2.2 - (p : ℤ) * km, by rw [hkA, hkm] at hdisc; linarith⟩
          · have h4m : (↑(4 * m) : ℤ) = 4 * m := by push_cast; ring
            rw [h4m, hkA, hkm] at hdisc
            exact ⟨4 * kA * q.2.2 - 4 * (p : ℤ) * km, by linarith⟩
        have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
        exact hpZ.dvd_of_dvd_pow hB2
      have hnpC : ¬ p ∣ q.2.2 := by
        intro hpC
        have hpgcd := Nat.dvd_gcd hpA (Nat.dvd_gcd (Int.natCast_dvd.mp hpB) hpC)
        rw [hq.2.2.2.2.2] at hpgcd
        exact hp.ne_one (Nat.dvd_one.mp hpgcd)
      -- Show β = p * β' for some Hurwitz β'
      obtain ⟨kb, hkb⟩ := hpB
      have hβ_p : ∃ β' : ℍ[ℚ], IsHurwitz β' ∧ β = (p : ℍ[ℚ]) * β' := by
        by_cases hm3 : m % 8 = 3
        · have hα_eq : g * α * star g = (((q.1 : ℚ) * (q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) +
              (1 / 2 : ℚ) • (g * v₀ * star g) := by
            simp only [α, alphaOf, hm3, if_true]; rw [mul_add, add_mul]
            congr 1
            · rw [mul_coe_comm g ((q.2.1 : ℚ) / 2), mul_assoc, hg_star]
              (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
            · exact q_smul_conj (1 / 2) g v₀
          have hβ_rel : β = (((q.2.1 : ℚ) / 2 : ℚ) : ℍ[ℚ]) + (1 / 2 : ℚ) • qmk 0 vx vy vz := by
            apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
            rw [hAβ, hα_eq, hgv_eq, mul_add]
            congr 1
            · (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
            · rw [q_smul_nat_comm q.1 (1 / 2), smul_smul]
          obtain ⟨hxo, hyo, hzo⟩ := mod8_3_odd_coords hm3 hv_norm
          have hBodd : q.2.1 % 2 = 1 := by
            rw [if_pos hm3] at hdisc
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h
              have : 4 * ((q.1 : ℤ) * q.2.2 - t ^ 2) = m := by rw [ht] at hdisc; linarith
              omega
            · exact h
          have hkbo : kb % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [hkb, Int.mul_emod, hpodd] at hBodd; omega
          have haxo : ax % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [hax, Int.mul_emod, hpodd] at hxo; omega
          have hayo : ay % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [hay, Int.mul_emod, hpodd] at hyo; omega
          have hazo : az % 2 = 1 := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            rw [haz, Int.mul_emod, hpodd] at hzo; omega
          obtain ⟨rb, hrb⟩ : ∃ rb : ℤ, kb = 2 * rb + 1 := ⟨(kb - 1)/2, by omega⟩
          obtain ⟨rx, hrx⟩ : ∃ rx : ℤ, ax = 2 * rx + 1 := ⟨(ax - 1)/2, by omega⟩
          obtain ⟨ry, hry⟩ : ∃ ry : ℤ, ay = 2 * ry + 1 := ⟨(ay - 1)/2, by omega⟩
          obtain ⟨rz, hrz⟩ : ∃ rz : ℤ, az = 2 * rz + 1 := ⟨(az - 1)/2, by omega⟩
          refine ⟨qmk ((kb : ℚ)/2) ((ax : ℚ)/2) ((ay : ℚ)/2) ((az : ℚ)/2),
            ⟨rb - rz, rx - rz, ry - rz, 2 * rz + 1, q_ext (by push_cast [hrb]; ring) (by push_cast [hrx]; ring)
              (by push_cast [hry]; ring) (by push_cast [hrz]; ring)⟩, ?_⟩
          rw [hβ_rel, hv_eq_pw]
          refine q_ext ?_ ?_ ?_ ?_ <;> simp [wv, hkb] <;> ring
        · have hα_eq : g * α * star g = ((q.1 : ℚ) * ((q.2.1 / 2 : ℤ) : ℚ) : ℍ[ℚ]) + (g * v₀ * star g) := by
            simp only [α, alphaOf, hm3, if_false]; rw [mul_add, add_mul]
            congr 1
            · rw [mul_coe_comm g ((q.2.1 / 2 : ℤ) : ℚ), mul_assoc, hg_star]
              (refine q_ext ?_ ?_ ?_ ?_ <;> simp); ring
          have hβ_rel : β = ((q.2.1 / 2 : ℤ) : ℍ[ℚ]) + qmk 0 vx vy vz := by
            apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
            rw [hAβ, hα_eq, hgv_eq, mul_add]
            congr 1
            · refine q_ext ?_ ?_ ?_ ?_ <;> simp
          have hBeven : (2 : ℤ) ∣ q.2.1 := by
            rw [if_neg hm3] at hdisc
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · exact Int.dvd_of_emod_eq_zero h
            · obtain ⟨t, ht⟩ := show ∃ t : ℤ, q.2.1 = 2 * t + 1 from ⟨(q.2.1 - 1)/2, by omega⟩
              rw [ht] at hdisc; push_cast at hdisc
              have : 4 * ((q.1 : ℤ) * q.2.2 - t * (t + 1) - m) = 1 := by linarith
              omega
          have hpkbeven : (2 : ℤ) ∣ kb := by
            have hpodd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
            have h2k : (p : ℤ) * kb % 2 = 0 := by rw [← hkb]; exact Int.emod_eq_zero_of_dvd hBeven
            rw [Int.mul_emod, hpodd] at h2k
            exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨rb, hrb⟩ := hpkbeven
          have hBdiv : (q.2.1 / 2 : ℤ) = (p : ℤ) * rb := by
            have : q.2.1 = 2 * ((p : ℤ) * rb) := by rw [hkb, hrb]; ring
            omega
          refine ⟨qmk rb ax ay az, isHurwitz_of_int_coords rb ax ay az, ?_⟩
          rw [hβ_rel, hv_eq_pw, hBdiv]
          refine q_ext ?_ ?_ ?_ ?_ <;> simp [wv]
      obtain ⟨β', hβ'H, hβ'eq⟩ := hβ_p
      have hgy : g * y = (p : ℍ[ℚ]) * β' := by
        apply mul_left_cancel₀ (natCast_q_ne_zero hApos.ne')
        calc (q.1 : ℍ[ℚ]) * (g * y) = g * (y * (q.1 : ℍ[ℚ])) := by rw [coe_natCast_comm]; noncomm_ring
          _ = g * (y * (g * star g)) := by rw [hg_star]
          _ = g * α * star g := by dsimp [α, v₀]; rw [hdivα]; noncomm_ring
          _ = (q.1 : ℍ[ℚ]) * β := hAβ.symm
          _ = (q.1 : ℍ[ℚ]) * ((p : ℍ[ℚ]) * β') := by rw [hβ'eq]
      have hCg : (q.2.2 : ℍ[ℚ]) * g = (p : ℍ[ℚ]) * (β' * star y) := by
        have hystar : y * star y = (q.2.2 : ℍ[ℚ]) := by rw [Quaternion.self_mul_star, hy_norm]; norm_cast
        calc (q.2.2 : ℍ[ℚ]) * g = g * (y * star y) := by rw [hystar, coe_natCast_comm]
          _ = (g * y) * star y := by noncomm_ring
          _ = (p : ℍ[ℚ]) * (β' * star y) := by rw [hgy]; noncomm_ring
      have hcopCp : Nat.Coprime q.2.2 p := hp.coprime_iff_not_dvd.mpr hnpC |>.symm
      let ca := Nat.gcdA q.2.2 p
      let cb := Nat.gcdB q.2.2 p
      have hbez : (1 : ℤ) = q.2.2 * ca + p * cb := by
        have := Nat.gcd_eq_gcd_ab q.2.2 p
        rw [hcopCp.gcd_eq_one] at this; exact this
      let g' : ℍ[ℚ] := (ca : ℍ[ℚ]) * (β' * star y) + (cb : ℍ[ℚ]) * g
      have hg'H : IsHurwitz g' := isHurwitz_add
        (isHurwitz_mul (isHurwitz_intCast _) (isHurwitz_mul hβ'H (isHurwitz_star hyH)))
        (isHurwitz_mul (isHurwitz_intCast _) hgH)
      have hgp : g = (p : ℍ[ℚ]) * g' := by
        dsimp [g']
        calc g = ((1 : ℤ) : ℍ[ℚ]) * g := by simp
          _ = (((q.2.2 : ℤ) * ca + (p : ℤ) * cb : ℤ) : ℍ[ℚ]) * g := by rw [← hbez]
          _ = (ca : ℍ[ℚ]) * ((q.2.2 : ℍ[ℚ]) * g) + (p : ℍ[ℚ]) * ((cb : ℍ[ℚ]) * g) := by
            have h1 : (((q.2.2 : ℤ) * ca + (p : ℤ) * cb : ℤ) : ℍ[ℚ]) =
                (ca : ℍ[ℚ]) * (q.2.2 : ℍ[ℚ]) + (p : ℍ[ℚ]) * (cb : ℍ[ℚ]) := by
              push_cast; rw [coe_intCast_comm ca (q.2.2 : ℍ[ℚ])]
            rw [h1, add_mul]; noncomm_ring
          _ = (ca : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (β' * star y)) + (p : ℍ[ℚ]) * ((cb : ℍ[ℚ]) * g) := by
            rw [hCg]
          _ = (p : ℍ[ℚ]) * ((ca : ℍ[ℚ]) * (β' * star y) + (cb : ℍ[ℚ]) * g) := by
            rw [← mul_assoc (ca : ℍ[ℚ]) (p : ℍ[ℚ]), mul_natCast_comm (ca : ℍ[ℚ]) p]; noncomm_ring
      have hα_fac : α = (p : ℍ[ℚ]) * (y * g') := by
        dsimp [α, v₀]; rw [hdivα, hgp, ← mul_assoc y (p : ℍ[ℚ]), mul_natCast_comm y p, mul_assoc]
      exact alpha_ne_prime_mul h4 h7 hD hv₀ hgcd hq hp (isHurwitz_mul hyH hg'H) hα_fac
    · have hAv0 : (q.1 : ℍ[ℚ]) * v₀ = (p : ℍ[ℚ]) * (star g * wv * g) := by
        have hleft : (q.1 : ℍ[ℚ]) * (v₀ * (q.1 : ℍ[ℚ])) =
            (q.1 : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (star g * wv * g)) := by
          calc (q.1 : ℍ[ℚ]) * (v₀ * (q.1 : ℍ[ℚ]))
              = (star g * g) * (v₀ * (star g * g)) := by rw [hstar_g]
            _ = star g * (g * v₀ * star g) * g := by simp only [mul_assoc]
            _ = star g * ((q.1 : ℚ) • ((p : ℚ) • wv)) * g := by rw [hgv_eq, hv_eq_pw]
            _ = (q.1 : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (star g * wv * g)) := by
              rw [← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
              push_cast
              rw [← mul_assoc (star g) (q.1 : ℍ[ℚ]), mul_natCast_comm (star g) q.1,
                mul_assoc (q.1 : ℍ[ℚ]) (star g),
                ← mul_assoc (star g) (p : ℍ[ℚ]), mul_natCast_comm (star g) p]
              noncomm_ring
        have h1 := mul_left_cancel₀ (natCast_q_ne_zero hApos.ne') hleft
        rw [coe_natCast_comm q.1 v₀]; exact h1
      have hwProdH : IsHurwitz (star g * wv * g) :=
        isHurwitz_mul (isHurwitz_mul (isHurwitz_star hgH) hwvH) hgH
      rcases hwProdH with ⟨px, py, pz, pw, hpeq⟩
      have h1 := congrArg (fun t : ℍ[ℚ] => 2 * t.imI) hAv0
      have h2 := congrArg (fun t : ℍ[ℚ] => 2 * t.imJ) hAv0
      have h3 := congrArg (fun t : ℍ[ℚ] => 2 * t.imK) hAv0
      rw [hpeq] at h1 h2 h3
      simp only [q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast, Quaternion.imI_natCast,
        Quaternion.imJ_natCast, Quaternion.imK_natCast, mul_zero, add_zero, v₀] at h1 h2 h3
      have hx2_dvd : (p : ℤ) ∣ 2 * (q.1 : ℤ) * x₀ := ⟨2 * py + pw, by exact_mod_cast show 2 * (q.1 : ℚ) * x₀ = p * (2 * py + pw) by linarith⟩
      have hy2_dvd : (p : ℤ) ∣ 2 * (q.1 : ℤ) * y₀ := ⟨2 * pz + pw, by exact_mod_cast show 2 * (q.1 : ℚ) * y₀ = p * (2 * pz + pw) by linarith⟩
      have hz2_dvd : (p : ℤ) ∣ 2 * (q.1 : ℤ) * z₀ := ⟨pw, by exact_mod_cast show 2 * (q.1 : ℚ) * z₀ = p * pw by linarith⟩
      have hcop2A : Nat.Coprime p (2 * q.1) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right (hp.coprime_iff_not_dvd.mpr hpA)
      have hx_dvd : p ∣ x₀.natAbs := hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hx2_dvd)
      have hy_dvd : p ∣ y₀.natAbs := hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hy2_dvd)
      have hz_dvd : p ∣ z₀.natAbs := hcop2A.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul, mul_assoc] using Int.natCast_dvd.mp hz2_dvd)
      have hpg := Nat.dvd_gcd hx_dvd (Nat.dvd_gcd hy_dvd hz_dvd)
      rw [hgcd] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)
  exact ⟨⟨g, u, v, y, hgH, huH, hvH, hyH, hlin, hstar_g, hdivα, hngA, hy_norm,
    vx, vy, vz, hgv_eq, hv_norm, hv_gcd⟩, trivial⟩

/-! ### Injectivity from Hurwitz orbits back to `reducedFormsSet D` -/

private lemma centralizer_v0 {m : ℕ} (hm0 : 0 < m) {x₀ y₀ z₀ : ℤ}
    (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    {γ : ℍ[ℚ]} (hcomm : γ * qmk 0 x₀ y₀ z₀ = qmk 0 x₀ y₀ z₀ * γ) :
    ∃ r s : ℚ, γ = (r : ℍ[ℚ]) + s • qmk 0 x₀ y₀ z₀ := by
  have h1 := congrArg (fun q : ℍ[ℚ] => q.imI) hcomm
  have h2 := congrArg (fun q : ℍ[ℚ] => q.imJ) hcomm
  have h3 := congrArg (fun q : ℍ[ℚ] => q.imK) hcomm
  simp only [q_imI_mul, q_imJ_mul, q_imK_mul] at h1 h2 h3
  have e1 : γ.imJ * z₀ = γ.imK * y₀ := by linarith
  have e2 : γ.imK * x₀ = γ.imI * z₀ := by linarith
  have e3 : γ.imI * y₀ = γ.imJ * x₀ := by linarith
  have hne : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0 := by
    by_contra! h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp at hv₀; omega
  rcases hne with hx | hy | hz
  · have hxQ : (x₀ : ℚ) ≠ 0 := by exact_mod_cast hx
    refine ⟨γ.re, γ.imI / x₀, q_ext (by simp) (by simp; field_simp)
      (by simp; field_simp; linarith) (by simp; field_simp; linarith)⟩
  · have hyQ : (y₀ : ℚ) ≠ 0 := by exact_mod_cast hy
    refine ⟨γ.re, γ.imJ / y₀, q_ext (by simp) (by simp; field_simp; linarith)
      (by simp; field_simp) (by simp; field_simp; linarith)⟩
  · have hzQ : (z₀ : ℚ) ≠ 0 := by exact_mod_cast hz
    refine ⟨γ.re, γ.imK / z₀, q_ext (by simp) (by simp; field_simp; linarith)
      (by simp; field_simp; linarith) (by simp; field_simp)⟩

private lemma hurwitz_inter_field {m : ℕ} (h4 : ¬ 4 ∣ m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {z : ℍ[ℚ]} (hzH : IsHurwitz z) {r s : ℚ}
    (hz_eq : z = (r : ℍ[ℚ]) + s • qmk 0 x₀ y₀ z₀) :
    ∃ a b : ℤ,
      z = if m % 8 = 3 then (a : ℍ[ℚ]) + (b : ℍ[ℚ]) * (((1 : ℍ[ℚ]) + qmk 0 x₀ y₀ z₀) * (1 / 2 : ℚ))
          else (a : ℍ[ℚ]) + (b : ℍ[ℚ]) * qmk 0 x₀ y₀ z₀ := by
  rcases hzH with ⟨hx, hy, hz, hw, hzw⟩
  have hi1 : (2 * s) * x₀ = 2 * hy + hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.imI) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hi2 : (2 * s) * y₀ = 2 * hz + hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.imJ) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hi3 : (2 * s) * z₀ = hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.imK) (hz_eq.symm.trans hzw)
    simp at this; linarith
  have hr0 : 2 * r = 2 * hx + hw := by
    have := congrArg (fun t : ℍ[ℚ] => 2 * t.re) (hz_eq.symm.trans hzw)
    simp at this; linarith
  let t := 2 * s
  have hi1' : t * x₀ = 2 * hy + hw := hi1
  have hi2' : t * y₀ = 2 * hz + hw := hi2
  have hi3' : t * z₀ = hw := hi3
  have hden : t.den = 1 := by
    have hq_x : (t.den : ℤ) ∣ t.num * x₀ := by
      have : ((t.num * x₀ : ℤ) : ℚ) = (t.den : ℚ) * (2 * hy + hw) := by
        rw [← hi1']; push_cast; rw [← mul_assoc, mul_comm (t.den : ℚ) t, Rat.mul_den_eq_num]
      exact ⟨2 * hy + hw, by exact_mod_cast this⟩
    have hq_y : (t.den : ℤ) ∣ t.num * y₀ := by
      have : ((t.num * y₀ : ℤ) : ℚ) = (t.den : ℚ) * (2 * hz + hw) := by
        rw [← hi2']; push_cast; rw [← mul_assoc, mul_comm (t.den : ℚ) t, Rat.mul_den_eq_num]
      exact ⟨2 * hz + hw, by exact_mod_cast this⟩
    have hq_z : (t.den : ℤ) ∣ t.num * z₀ := by
      have : ((t.num * z₀ : ℤ) : ℚ) = (t.den : ℚ) * hw := by
        rw [← hi3']; push_cast; rw [← mul_assoc, mul_comm (t.den : ℚ) t, Rat.mul_den_eq_num]
      exact ⟨hw, by exact_mod_cast this⟩
    have hcop : Nat.Coprime t.den t.num.natAbs := t.reduced.symm
    have hdx : t.den ∣ x₀.natAbs := hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_x)
    have hdy : t.den ∣ y₀.natAbs := hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_y)
    have hdz : t.den ∣ z₀.natAbs := hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hq_z)
    have hdg := Nat.dvd_gcd hdx (Nat.dvd_gcd hdy hdz)
    rw [hgcd] at hdg
    exact Nat.dvd_one.mp hdg
  have hts_int : ∃ k : ℤ, 2 * s = k := ⟨t.num, by
    change t = t.num; rw [← Rat.num_div_den t, hden]; simp⟩
  obtain ⟨b, hb⟩ := hts_int
  have h2r_int : ∃ a : ℤ, 2 * r = a := ⟨2 * hx + hw, by push_cast; linarith⟩
  obtain ⟨a2, ha2⟩ := h2r_int
  have hs_eq : s = (b : ℚ) / 2 := by linarith
  have hr_eq : r = (a2 : ℚ) / 2 := by linarith
  by_cases hm3 : m % 8 = 3
  · simp only [hm3, if_true]
    have hpar : a2 % 2 = b % 2 := by
      have heq : (b : ℤ) * z₀ = hw := by exact_mod_cast show ((b : ℚ) * z₀) = hw by rw [← hb]; exact hi3
      have hre : a2 = 2 * hx + hw := by exact_mod_cast show (a2 : ℚ) = 2 * hx + hw by linarith
      obtain ⟨_, _, hzo⟩ := mod8_3_odd_coords hm3 hv₀
      have : b % 2 = hw % 2 := by rw [← heq, Int.mul_emod, hzo]; omega
      omega
    refine ⟨(a2 - b) / 2, b, ?_⟩
    have ha_eq : (a2 : ℤ) = 2 * ((a2 - b) / 2) + b := by omega
    rw [hz_eq, hs_eq, hr_eq]
    have ha_q : ((a2 - b) / 2 : ℤ) * 2 + b = a2 := by omega
    refine q_ext ?_ ?_ ?_ ?_
    · simp; have ha_q' : (((a2 - b) / 2 : ℤ) : ℚ) * 2 + b = a2 := by exact_mod_cast ha_q
      linarith
    · simp; ring
    · simp; ring
    · simp; ring
  · simp only [hm3, if_false]
    have hbeven : 2 ∣ b := by
      by_contra hodd
      have hbo : b % 2 = 1 := by omega
      have hx2 : (b : ℤ) * x₀ = 2 * hy + hw := by exact_mod_cast show (b : ℚ) * x₀ = 2 * hy + hw by rw [← hb]; exact hi1
      have hy2 : (b : ℤ) * y₀ = 2 * hz + hw := by exact_mod_cast show (b : ℚ) * y₀ = 2 * hz + hw by rw [← hb]; exact hi2
      have hz2 : (b : ℤ) * z₀ = hw := by exact_mod_cast show (b : ℚ) * z₀ = hw by rw [← hb]; exact hi3
      rcases Int.emod_two_eq_zero_or_one hw with hww | hww
      · have : (4 : ℤ) ∣ x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 := by
          have h2x : 2 ∣ x₀ := by
            have h1 : b * x₀ % 2 = 0 := by rw [hx2]; omega
            rw [Int.mul_emod, hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          have h2y : 2 ∣ y₀ := by
            have h1 : b * y₀ % 2 = 0 := by rw [hy2]; omega
            rw [Int.mul_emod, hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          have h2z : 2 ∣ z₀ := by
            have h1 : b * z₀ % 2 = 0 := by rw [hz2]; omega
            rw [Int.mul_emod, hbo] at h1; exact Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨u, rfl⟩ := h2x; obtain ⟨v, rfl⟩ := h2y; obtain ⟨w, rfl⟩ := h2z
          ring_nf; omega
        rw [hv₀] at this
        exact h4 (Int.natCast_dvd.mp this)
      · have hxo : x₀ % 2 = 1 := by
          have h1 : b * x₀ % 2 = 1 := by rw [hx2]; omega
          rw [Int.mul_emod, hbo] at h1; omega
        have hyo : y₀ % 2 = 1 := by
          have h1 : b * y₀ % 2 = 1 := by rw [hy2]; omega
          rw [Int.mul_emod, hbo] at h1; omega
        have hzo : z₀ % 2 = 1 := by
          have h1 : b * z₀ % 2 = 1 := by rw [hz2]; omega
          rw [Int.mul_emod, hbo] at h1; omega
        have sq8 : ∀ t : ℤ, t % 2 = 1 → t ^ 2 % 8 = 1 := by
          intro t ht; obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨(t - 1)/2, by omega⟩
          obtain ⟨s, hs⟩ := Int.even_mul_succ_self k
          have : (2 * k + 1) ^ 2 = 8 * s + 1 := by linarith
          omega
        have := sq8 x₀ hxo; have := sq8 y₀ hyo; have := sq8 z₀ hzo
        omega
    obtain ⟨b2, rfl⟩ := hbeven
    have haeven : 2 ∣ a2 := by
      have hz2 : 2 * (b2 * z₀) = hw := by
        have hq2 : ((2 * b2 : ℤ) : ℚ) * z₀ = hw := by rw [← hb]; exact hi3
        have hz2' : (2 * b2 : ℤ) * z₀ = hw := by exact_mod_cast hq2
        linarith
      have hae : a2 = 2 * hx + hw := by exact_mod_cast show (a2 : ℚ) = 2 * hx + hw by linarith
      exact ⟨hx + b2 * z₀, by omega⟩
    obtain ⟨a, rfl⟩ := haeven
    refine ⟨a, b2, ?_⟩
    rw [hz_eq, hs_eq, hr_eq]
    refine q_ext ?_ ?_ ?_ ?_
    · rw [q_re_add, q_re_add, q_re_mul]
      change ((2 * a : ℤ) : ℚ) / 2 + ((2 * b2 : ℤ) : ℚ) / 2 * 0 =
        (a : ℚ) + ((b2 : ℚ) * 0 - 0 * x₀ - 0 * y₀ - 0 * z₀)
      push_cast; ring
    · rw [q_imI_add, q_imI_add, q_imI_mul]
      change 0 + ((2 * b2 : ℤ) : ℚ) / 2 * x₀ = 0 + ((b2 : ℚ) * x₀ + 0 * 0 + 0 * z₀ - 0 * y₀)
      push_cast; ring
    · rw [q_imJ_add, q_imJ_add, q_imJ_mul]
      change 0 + ((2 * b2 : ℤ) : ℚ) / 2 * y₀ = 0 + ((b2 : ℚ) * y₀ - 0 * z₀ + 0 * 0 + 0 * x₀)
      push_cast; ring
    · rw [q_imK_add, q_imK_add, q_imK_mul]
      change 0 + ((2 * b2 : ℤ) : ℚ) / 2 * z₀ = 0 + ((b2 : ℚ) * z₀ + 0 * y₀ - 0 * x₀ + 0 * 0)
      push_cast; ring

private lemma qform_min_ge (A B C : ℤ) (hA : 0 < A) (hAC : A ≤ C) (hB : B.natAbs ≤ A)
    (x y : ℤ) (hnz : x ≠ 0 ∨ y ≠ 0) :
    A ≤ A * x ^ 2 + B * x * y + C * y ^ 2 ∧
    (x ≠ 0 → y ≠ 0 → C ≤ A * x ^ 2 + B * x * y + C * y ^ 2) ∧
    (x ≠ 0 → y ≠ 0 → A < C → A < A * x ^ 2 + B * x * y + C * y ^ 2) := by
  have hBx : -A ≤ B ∧ B ≤ A := abs_le.mp (by exact_mod_cast hB)
  have hxy : B * x * y ≥ - (A * x.natAbs * y.natAbs) := by
    have : |B * x * y| ≤ A * |x| * |y| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_le.mpr hBx) (abs_nonneg _)) le_rfl (abs_nonneg _) (by positivity)
    have := neg_le_of_abs_le this
    simpa [Int.natCast_natAbs] using this
  have hx2 : x ^ 2 = (x.natAbs : ℤ) ^ 2 := (Int.natAbs_sq x).symm
  have hy2 : y ^ 2 = (y.natAbs : ℤ) ^ 2 := (Int.natAbs_sq y).symm
  have hlb : A * (x.natAbs : ℤ) ^ 2 - A * x.natAbs * y.natAbs + C * (y.natAbs : ℤ) ^ 2 ≤
      A * x ^ 2 + B * x * y + C * y ^ 2 := by rw [hx2, hy2]; linarith
  have both_nz_ge_C : x ≠ 0 → y ≠ 0 →
      C ≤ A * (x.natAbs : ℤ) ^ 2 - A * x.natAbs * y.natAbs + C * (y.natAbs : ℤ) ^ 2 := by
    intro hx0 hy0
    have hy1_nat : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy0
    have hny1 : 1 ≤ (y.natAbs : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ y.natAbs := by exact_mod_cast hy1_nat
      nlinarith
    have hx1_nat : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
    have hxy_pos : 1 ≤ (x.natAbs : ℤ) * (y.natAbs : ℤ) := by
      have hx1 : (1 : ℤ) ≤ x.natAbs := by exact_mod_cast hx1_nat
      have hy1 : (1 : ℤ) ≤ y.natAbs := by exact_mod_cast hy1_nat
      nlinarith
    have hsum1 : 1 ≤ (x.natAbs : ℤ) ^ 2 - x.natAbs * y.natAbs + (y.natAbs : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((x.natAbs : ℤ) - y.natAbs)]
    have h1 : 0 ≤ A * ((x.natAbs : ℤ) ^ 2 - x.natAbs * y.natAbs + (y.natAbs : ℤ) ^ 2 - 1) :=
      mul_nonneg hA.le (by linarith)
    have h2 : 0 ≤ (C - A) * ((y.natAbs : ℤ) ^ 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := hnz.resolve_left (not_not.mpr hx0)
      have hy1 : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
      rw [hx0]; nlinarith
    · by_cases hy0 : y = 0
      · have hx1 : 1 ≤ x ^ 2 := by have := sq_pos_of_ne_zero hx0; omega
        rw [hy0]; nlinarith
      · have := both_nz_ge_C hx0 hy0
        linarith
  · intro hx0 hy0
    have := both_nz_ge_C hx0 hy0
    linarith
  · intro hx0 hy0 hlt
    have := both_nz_ge_C hx0 hy0
    linarith

private lemma sl2_reduced_unique {D : ℕ}
    {q₁ q₂ : ℕ × ℤ × ℕ} (hq₁ : q₁ ∈ reducedFormsSet D) (hq₂ : q₂ ∈ reducedFormsSet D)
    (p q r s : ℤ) (hdet : p * s - q * r = 1)
    (hform : ∀ u v : ℤ,
      (q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 =
      (q₁.1 : ℤ) * (p * u + r * v) ^ 2 + q₁.2.1 * (p * u + r * v) * (q * u + s * v) +
        (q₁.2.2 : ℤ) * (q * u + s * v) ^ 2) :
    q₁ = q₂ := by
  let A₁ : ℤ := q₁.1; let B₁ : ℤ := q₁.2.1; let C₁ : ℤ := q₁.2.2
  let A₂ : ℤ := q₂.1; let B₂ : ℤ := q₂.2.1; let C₂ : ℤ := q₂.2.2
  have h1_pos : 0 < A₁ := by dsimp [A₁]; exact_mod_cast hq₁.1
  have h1_AC : A₁ ≤ C₁ := by dsimp [A₁, C₁]; exact_mod_cast hq₁.2.1
  have h1_B : B₁.natAbs ≤ A₁ := by dsimp [A₁, B₁]; exact_mod_cast hq₁.2.2.1
  have h1_bd : (B₁.natAbs = q₁.1 ∨ q₁.1 = q₁.2.2) → 0 ≤ B₁ := hq₁.2.2.2.1
  have h2_pos : 0 < A₂ := by dsimp [A₂]; exact_mod_cast hq₂.1
  have h2_AC : A₂ ≤ C₂ := by dsimp [A₂, C₂]; exact_mod_cast hq₂.2.1
  have h2_B : B₂.natAbs ≤ A₂ := by dsimp [A₂, B₂]; exact_mod_cast hq₂.2.2.1
  have h2_bd : (B₂.natAbs = q₂.1 ∨ q₂.1 = q₂.2.2) → 0 ≤ B₂ := hq₂.2.2.2.1
  have hmin_ge := qform_min_ge
  -- Compute A₂ = f₁(p, q) ≥ A₁ and symmetrically A₁ = f₂(s, -q) ≥ A₂
  have hf_pq : A₂ = A₁ * p ^ 2 + B₁ * p * q + C₁ * q ^ 2 := by simpa using hform 1 0
  have h1_le_2 : A₁ ≤ A₂ := by
    have hnz : p ≠ 0 ∨ q ≠ 0 := by by_contra! h; rcases h with ⟨hp0, hq0⟩; rw [hp0, hq0] at hdet; simp at hdet
    rw [hf_pq]; exact (hmin_ge A₁ B₁ C₁ h1_pos h1_AC h1_B p q hnz).1
  have hf_sq : A₁ = A₂ * s ^ 2 + B₂ * s * (-q) + C₂ * (-q) ^ 2 := by
    have hinv := hform s (-q)
    have hp1 : p * s + r * (-q) = 1 := by linarith
    have hq0 : q * s + s * (-q) = 0 := by ring
    rw [hp1, hq0] at hinv
    linarith
  have h2_le_1 : A₂ ≤ A₁ := by
    have hnz : s ≠ 0 ∨ -q ≠ 0 := by
      by_contra! h; rcases h with ⟨hs0, hq0⟩; have hq0' : q = 0 := by omega
      rw [hs0, hq0'] at hdet; simp at hdet
    rw [hf_sq]; exact (hmin_ge A₂ B₂ C₂ h2_pos h2_AC h2_B s (-q) hnz).1
  have hAeq : A₁ = A₂ := le_antisymm h1_le_2 h2_le_1
  have hq1_eq : q₁.1 = q₂.1 := by dsimp [A₁, A₂] at hAeq; exact_mod_cast hAeq
  have hB_sq : B₁ ^ 2 = B₂ ^ 2 + 4 * A₁ * (C₁ - C₂) := by
    have hd1 : 4 * A₁ * C₁ - B₁ ^ 2 = (D : ℤ) := hq₁.2.2.2.2.1
    have hd2 : 4 * A₂ * C₂ - B₂ ^ 2 = (D : ℤ) := hq₂.2.2.2.2.1
    rw [← hAeq] at hd2
    linarith
  have h_eq_A : ∀ (A B C : ℤ) (hA : 0 < A) (hAC : A < C) (hB : B.natAbs ≤ A) (x y : ℤ),
      (x ≠ 0 ∨ y ≠ 0) → A * x ^ 2 + B * x * y + C * y ^ 2 = A → y = 0 := by
    intro A B C hA hAC hB x y hnz heq
    by_contra hy0
    by_cases hx0 : x = 0
    · rw [hx0] at heq; simp at heq
      have hy1 : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy0; omega
      nlinarith
    · have hlt := (hmin_ge A B C hA hAC.le hB x y hnz).2.2 hx0 hy0 hAC
      omega
  by_cases h1lt : A₁ < C₁
  · by_cases h2lt : A₂ < C₂
    · have hq0 : q = 0 := h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B p q
        (by by_contra! h; rcases h with ⟨hp0, hq0⟩; rw [hp0, hq0] at hdet; simp at hdet)
        (by rw [← hf_pq, hAeq])
      rw [hq0, zero_mul, sub_zero] at hdet
      have hps : p * s = 1 := hdet
      have hB_rel : B₂ = B₁ + 2 * A₁ * (p * r) := by
        have h11 := hform 1 1
        have h1m1 := hform 1 (-1)
        rw [hq0] at h11 h1m1
        dsimp [A₁, B₁, C₁, A₂, B₂, C₂] at h11 h1m1 hAeq ⊢
        have hsub : (2 : ℤ) * B₂ = (2 : ℤ) * (A₁ * (2 * p * r) + B₁ * (p * s)) := by
          linear_combination h11 - h1m1
        rw [hps, mul_one] at hsub
        linarith
      have hB1 := abs_le.mp (by exact_mod_cast h1_B : |B₁| ≤ A₁)
      have hB2 := abs_le.mp (by exact_mod_cast h2_B : |B₂| ≤ A₂)
      rw [← hAeq] at hB2
      have hpr_bd : -1 ≤ p * r ∧ p * r ≤ 1 := by
        constructor <;> nlinarith
      have hpr0 : p * r = 0 := by
        by_contra hpr_ne
        rcases (by omega : p * r = 1 ∨ p * r = -1) with hpr1 | hprm1
        · rw [hpr1] at hB_rel
          have hB1_eq : B₁ = -A₁ := by linarith
          have hB1pos : 0 ≤ B₁ := h1_bd (Or.inl (by
            have h1 : B₁.natAbs = A₁.natAbs := by rw [hB1_eq, Int.natAbs_neg]
            have h2 : (A₁.natAbs : ℤ) = (q₁.1 : ℤ) := Int.natAbs_of_nonneg h1_pos.le
            exact h1.trans (by exact_mod_cast h2)))
          omega
        · rw [hprm1] at hB_rel
          have hB2_eq : B₂ = -A₁ := by linarith
          have hB2pos : 0 ≤ B₂ := h2_bd (Or.inl (by
            have h1 : B₂.natAbs = A₁.natAbs := by rw [hB2_eq, Int.natAbs_neg]
            have h2 : (A₁.natAbs : ℤ) = (q₂.1 : ℤ) := by
              rw [hAeq]; exact Int.natAbs_of_nonneg h2_pos.le
            exact h1.trans (by exact_mod_cast h2)))
          omega
      have hBeq : B₁ = B₂ := by rw [hB_rel, hpr0]; ring
      have hCeq : C₁ = C₂ := by rw [hBeq] at hB_sq; nlinarith
      rcases q₁ with ⟨a1, b1, c1⟩; rcases q₂ with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq]
      exact ⟨hq1_eq, hBeq, by dsimp [C₁, C₂] at hCeq; exact_mod_cast hCeq⟩
    · have h2eq : A₂ = C₂ := le_antisymm h2_AC (le_of_not_gt h2lt)
      have hf_rs : A₁ = A₁ * r ^ 2 + B₁ * r * s + C₁ * s ^ 2 := by
        have := hform 0 1
        dsimp [A₂, C₂] at h2eq
        rw [← h2eq] at this
        dsimp [A₁, B₁, C₁, A₂] at hAeq ⊢
        rw [← hAeq] at this; linarith
      have hq0 : q = 0 := h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B p q
        (by by_contra! h; rcases h with ⟨hp0, hq0⟩; rw [hp0, hq0] at hdet; simp at hdet)
        (by rw [← hf_pq, hAeq])
      have hs0 : s = 0 := h_eq_A A₁ B₁ C₁ h1_pos h1lt h1_B r s
        (by by_contra! h; rcases h with ⟨hr0, hs0⟩; rw [hr0, hs0] at hdet; simp at hdet) hf_rs.symm
      rw [hq0, hs0] at hdet; simp at hdet
  · have h1eq : A₁ = C₁ := le_antisymm h1_AC (le_of_not_gt h1lt)
    by_cases h2lt : A₂ < C₂
    · have hf_rp : A₂ = A₂ * (-r) ^ 2 + B₂ * (-r) * p + C₂ * p ^ 2 := by
        have hinv := hform (-r) p
        have hp0 : p * (-r) + r * p = 0 := by ring
        have hq1 : q * (-r) + s * p = 1 := by linarith
        rw [hp0, hq1] at hinv
        dsimp [A₁, C₁] at h1eq
        rw [← h1eq] at hinv
        dsimp [A₁, B₂, C₂, A₂] at hAeq ⊢
        rw [hAeq] at hinv; linarith
      have hq0_neg : -q = 0 := h_eq_A A₂ B₂ C₂ h2_pos h2lt h2_B s (-q)
        (by by_contra! h; rcases h with ⟨hs0, hq0⟩; rw [hs0, show q = 0 by omega] at hdet; simp at hdet)
        (by rw [← hf_sq, ← hAeq])
      have hq0 : q = 0 := by omega
      have hp0 : p = 0 := h_eq_A A₂ B₂ C₂ h2_pos h2lt h2_B (-r) p
        (by by_contra! h; rcases h with ⟨hr0, hp0⟩; rw [hp0, show r = 0 by omega] at hdet; simp at hdet) hf_rp.symm
      rw [hq0, hp0] at hdet; simp at hdet
    · have h2eq : A₂ = C₂ := le_antisymm h2_AC (le_of_not_gt h2lt)
      have hCeq : C₁ = C₂ := by rw [← h1eq, ← h2eq, hAeq]
      have hB1pos : 0 ≤ B₁ := h1_bd (Or.inr (by dsimp [A₁, C₁] at h1eq; exact_mod_cast h1eq))
      have hB2pos : 0 ≤ B₂ := h2_bd (Or.inr (by dsimp [A₂, C₂] at h2eq; exact_mod_cast h2eq))
      have hBsq : B₁ ^ 2 = B₂ ^ 2 := by rw [hCeq] at hB_sq; linarith
      have hBeq : B₁ = B₂ := by
        have hfact : (B₁ - B₂) * (B₁ + B₂) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h | h <;> omega
      rcases q₁ with ⟨a1, b1, c1⟩; rcases q₂ with ⟨a2, b2, c2⟩
      simp only [Prod.mk.injEq]
      exact ⟨hq1_eq, hBeq, by dsimp [C₁, C₂] at hCeq; exact_mod_cast hCeq⟩

private lemma qfield_mul {v₀ : ℍ[ℚ]} {m : ℕ} (hv02 : v₀ * v₀ = -(m : ℍ[ℚ]))
    (r₁ s₁ r₂ s₂ : ℚ) :
    ((r₁ : ℍ[ℚ]) + s₁ • v₀) * ((r₂ : ℍ[ℚ]) + s₂ • v₀) =
    ((r₁ * r₂ - s₁ * s₂ * m : ℚ) : ℍ[ℚ]) + (r₁ * s₂ + s₁ * r₂) • v₀ := by
  rw [q_smul_eq, q_smul_eq, q_smul_eq]
  have h1 : v₀ * (r₂ : ℍ[ℚ]) = (r₂ : ℍ[ℚ]) * v₀ := mul_coe_comm v₀ r₂
  have h2 : v₀ * qmk s₂ 0 0 0 = qmk s₂ 0 0 0 * v₀ := q_mul_qmk_comm v₀ s₂
  have hL : ((r₁ : ℍ[ℚ]) + qmk s₁ 0 0 0 * v₀) * ((r₂ : ℍ[ℚ]) + qmk s₂ 0 0 0 * v₀) =
      (r₁ : ℍ[ℚ]) * (r₂ : ℍ[ℚ]) + ((r₁ : ℍ[ℚ]) * qmk s₂ 0 0 0) * v₀ +
        (qmk s₁ 0 0 0 * (v₀ * (r₂ : ℍ[ℚ])) + qmk s₁ 0 0 0 * (v₀ * qmk s₂ 0 0 0) * v₀) := by
    noncomm_ring
  rw [hL, h1, h2]
  calc (r₁ : ℍ[ℚ]) * (r₂ : ℍ[ℚ]) + ((r₁ : ℍ[ℚ]) * qmk s₂ 0 0 0) * v₀ +
        (qmk s₁ 0 0 0 * ((r₂ : ℍ[ℚ]) * v₀) + qmk s₁ 0 0 0 * (qmk s₂ 0 0 0 * v₀) * v₀)
      = ((r₁ : ℍ[ℚ]) * (r₂ : ℍ[ℚ]) + qmk s₁ 0 0 0 * qmk s₂ 0 0 0 * (v₀ * v₀)) +
        ((r₁ : ℍ[ℚ]) * qmk s₂ 0 0 0 + qmk s₁ 0 0 0 * (r₂ : ℍ[ℚ])) * v₀ := by noncomm_ring
    _ = ((r₁ * r₂ - s₁ * s₂ * m : ℚ) : ℍ[ℚ]) + qmk (r₁ * s₂ + s₁ * r₂) 0 0 0 * v₀ := by
        rw [hv02]
        congr 1
        · refine QuaternionAlgebra.ext (by simp; ring) (by simp) (by simp) (by simp)
        · congr 1
          refine QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)

private lemma sl2_equiv_of_orbits {m D : ℕ} (hm0 : 0 < m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7)
    (hD : D = if m % 8 = 3 then m else 4 * m)
    {x₀ y₀ z₀ : ℤ} (hv₀ : x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℤ))
    (hgcd : Nat.gcd x₀.natAbs (Nat.gcd y₀.natAbs z₀.natAbs) = 1)
    {q₁ q₂ : ℕ × ℤ × ℕ} (hq₁ : q₁ ∈ reducedFormsSet D) (hq₂ : q₂ ∈ reducedFormsSet D)
    (r₁ : IdealRep m (qmk 0 x₀ y₀ z₀) q₁) (r₂ : IdealRep m (qmk 0 x₀ y₀ z₀) q₂)
    {w : ℍ[ℚ]} (hwH : IsHurwitz w) (hwn : w.normSq = 1)
    (horb : w * qmk 0 r₁.vx r₁.vy r₁.vz * star w = qmk 0 r₂.vx r₂.vy r₂.vz) :
    q₁ = q₂ := by
  let v₀ := qmk 0 x₀ y₀ z₀
  have hv02 : v₀ * v₀ = -(m : ℍ[ℚ]) := by
    refine QuaternionAlgebra.ext ?_ (by simp [v₀]; ring) (by simp [v₀]; ring) (by simp [v₀]; ring)
    have hm_q : 0 * 0 - (x₀ : ℚ) * x₀ - y₀ * y₀ - z₀ * z₀ = -(m : ℚ) := by
      have : (x₀ : ℚ) ^ 2 + y₀ ^ 2 + z₀ ^ 2 = (m : ℚ) := by exact_mod_cast hv₀
      linear_combination -this
    simpa [v₀] using hm_q
  let α₁ := alphaOf m v₀ q₁
  let α₂ := alphaOf m v₀ q₂
  have hA1 : 0 < q₁.1 := hq₁.1
  have hA2 : 0 < q₂.1 := hq₂.1
  have hA1Q : (q₁.1 : ℚ) ≠ 0 := by exact_mod_cast hA1.ne'
  have hA2Q : (q₂.1 : ℚ) ≠ 0 := by exact_mod_cast hA2.ne'
  let γ : ℍ[ℚ] := (q₂.1 : ℚ)⁻¹ • (star r₂.g * w * r₁.g)
  have hwg1 : w * r₁.g = r₂.g * γ := by
    have hg2star : r₂.g * star r₂.g = (q₂.1 : ℍ[ℚ]) := by
      rw [Quaternion.self_mul_star, r₂.normG]; norm_cast
    dsimp [γ]
    rw [q_smul_eq, mul_assoc (star r₂.g) w r₁.g, ← mul_assoc r₂.g (qmk _ 0 0 0),
      q_mul_qmk_comm r₂.g, mul_assoc (qmk _ 0 0 0) r₂.g,
      ← mul_assoc r₂.g (star r₂.g), hg2star, ← q_smul_eq]
    have hqmk2 : (q₂.1 : ℍ[ℚ]) = qmk (q₂.1 : ℚ) 0 0 0 :=
      QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
    rw [hqmk2, ← q_smul_eq, smul_smul, inv_mul_cancel₀ hA2Q, one_smul]
  have hcomm_v0 : γ * v₀ = v₀ * γ := by
    have hv1 : r₁.g * v₀ * star r₁.g = (q₁.1 : ℚ) • qmk 0 r₁.vx r₁.vy r₁.vz := r₁.v_eq
    have hv2 : r₂.g * v₀ * star r₂.g = (q₂.1 : ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz := r₂.v_eq
    have hstar_g2 : star r₂.g * r₂.g = (q₂.1 : ℍ[ℚ]) := r₂.divA
    have h1 : r₂.g * (γ * v₀ * star γ) * star r₂.g =
        ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g) := by
      have hstar_w : star (w * r₁.g) = star γ * star r₂.g := by
        rw [hwg1, star_mul]
      calc r₂.g * (γ * v₀ * star γ) * star r₂.g
          = (r₂.g * γ) * v₀ * (star γ * star r₂.g) := by noncomm_ring
        _ = (w * r₁.g) * v₀ * star (w * r₁.g) := by rw [← hwg1, hstar_w]
        _ = w * (r₁.g * v₀ * star r₁.g) * star w := by rw [star_mul]; noncomm_ring
        _ = w * ((q₁.1 : ℚ) • qmk 0 r₁.vx r₁.vy r₁.vz) * star w := by rw [hv1]
        _ = (q₁.1 : ℚ) • (w * qmk 0 r₁.vx r₁.vy r₁.vz * star w) := by
          exact q_smul_conj (q₁.1 : ℚ) w (qmk 0 r₁.vx r₁.vy r₁.vz)
        _ = (q₁.1 : ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz := by rw [horb]
        _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • ((q₂.1 : ℚ) • qmk 0 r₂.vx r₂.vy r₂.vz) := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hA2Q, mul_one]
        _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g) := by rw [← hv2]
    have h2 : (q₂.1 : ℚ) ^ 2 • (γ * v₀ * star γ) = ((q₁.1 : ℚ) * (q₂.1 : ℚ)) • v₀ := by
      have hmul := congrArg (fun t : ℍ[ℚ] => star r₂.g * t * r₂.g) h1
      have hsq2 : (q₂.1 : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) = qmk ((q₂.1 : ℚ) ^ 2) 0 0 0 :=
        QuaternionAlgebra.ext (by simp [sq]) (by simp) (by simp) (by simp)
      have hl : star r₂.g * (r₂.g * (γ * v₀ * star γ) * star r₂.g) * r₂.g =
          (q₂.1 : ℚ) ^ 2 • (γ * v₀ * star γ) := by
        calc star r₂.g * (r₂.g * (γ * v₀ * star γ) * star r₂.g) * r₂.g
            = (star r₂.g * r₂.g) * (γ * v₀ * star γ) * (star r₂.g * r₂.g) := by noncomm_ring
          _ = (q₂.1 : ℍ[ℚ]) * (γ * v₀ * star γ) * (q₂.1 : ℍ[ℚ]) := by rw [hstar_g2]
          _ = (q₂.1 : ℚ) ^ 2 • (γ * v₀ * star γ) := by
            rw [q_smul_eq, ← hsq2, mul_assoc (q₂.1 : ℍ[ℚ]), mul_natCast_comm (γ * v₀ * star γ) q₂.1,
              ← mul_assoc]
      have hr : star r₂.g * (((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g)) * r₂.g =
          ((q₁.1 : ℚ) * (q₂.1 : ℚ)) • v₀ := by
        calc star r₂.g * (((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • (r₂.g * v₀ * star r₂.g)) * r₂.g
            = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • ((star r₂.g * r₂.g) * v₀ * (star r₂.g * r₂.g)) := by
              rw [q_smul_eq, q_smul_eq, ← mul_assoc (star r₂.g), q_mul_qmk_comm (star r₂.g)]; noncomm_ring
          _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • ((q₂.1 : ℚ) ^ 2 • v₀) := by
            congr 1
            rw [hstar_g2, q_smul_eq, ← hsq2, mul_assoc (q₂.1 : ℍ[ℚ]) v₀ (q₂.1 : ℍ[ℚ]),
              mul_natCast_comm v₀ q₂.1, ← mul_assoc]
          _ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)) • v₀ := by
            rw [smul_smul]; congr 1; field_simp
      exact hl.symm.trans (hmul.trans hr)
    have hγnorm : γ.normSq = (q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹ := by
      dsimp [γ]
      rw [Quaternion.normSq_smul, map_mul, map_mul, Quaternion.normSq_star, r₂.normG, hwn, r₁.normG,
        mul_one, inv_pow]
      field_simp
    have hγ_eq : γ * v₀ * star γ = v₀ * (γ * star γ) := by
      have hq20 : (q₂.1 : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hA2Q
      have h3 : γ * v₀ * star γ = ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) • v₀ := by
        apply smul_right_injective ℍ[ℚ] hq20
        dsimp only
        rw [h2, smul_smul]; congr 1; field_simp
      rw [h3, Quaternion.self_mul_star, hγnorm, ← Quaternion.coe_mul_eq_smul,
        Quaternion.coe_commutes]
    have hstar_ne : star γ ≠ 0 := by
      rw [← Quaternion.normSq_ne_zero, Quaternion.normSq_star, hγnorm]
      exact mul_ne_zero hA1Q (inv_ne_zero hA2Q)
    exact mul_right_cancel₀ hstar_ne (by simpa only [mul_assoc] using hγ_eq)
  obtain ⟨r, s, hγ_rs⟩ := centralizer_v0 hm0 hv₀ hcomm_v0
  -- Helper: any element of (𝒪 * rep.g) ∩ ℚ(v₀) belongs to A ℤ + α ℤ
  have hR_to_L : ∀ (q : ℕ × ℤ × ℕ) (hq : q ∈ reducedFormsSet D) (rep : IdealRep m v₀ q)
      (z : ℍ[ℚ]) (hzH : IsHurwitz z) (rz sz : ℚ) (hzf : z = (rz : ℍ[ℚ]) + sz • v₀)
      (hzi : ∃ h : ℍ[ℚ], IsHurwitz h ∧ z = h * rep.g),
      ∃ a b : ℤ, z = (a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) + (b : ℍ[ℚ]) * alphaOf m v₀ q := by
    intro q hq rep z hzH rz sz hzf ⟨h, hhH, hzh⟩
    obtain ⟨a', b', hzb⟩ := hurwitz_inter_field h4 hv₀ hgcd hzH hzf
    let α := alphaOf m v₀ q
    have hdisc := hq.2.2.2.2.1
    rw [hD] at hdisc
    have hα_rel : ∃ c : ℤ,
        (if m % 8 = 3 then ((1 : ℍ[ℚ]) + v₀) * (1 / 2 : ℚ) else v₀) = α - (c : ℍ[ℚ]) := by
      by_cases hm3 : m % 8 = 3
      · rw [if_pos hm3]; rw [if_pos hm3] at hdisc
        have hB : q.2.1 % 2 = 1 := by
          rcases Int.emod_two_eq_zero_or_one q.2.1 with h0 | h1
          · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0; rw [hk] at hdisc; ring_nf at hdisc; omega
          · exact h1
        refine ⟨(q.2.1 - 1) / 2, ?_⟩
        simp only [α, alphaOf, hm3, if_true]
        refine q_ext ?_ ?_ ?_ ?_ <;> simp <;>
          push_cast <;> [linarith [show (q.2.1 : ℚ) = 2 * ((q.2.1 - 1) / 2 : ℤ) + 1 by exact_mod_cast (by omega : q.2.1 = 2 * ((q.2.1 - 1) / 2) + 1)];
            ring; ring; ring]
      · rw [if_neg hm3]; refine ⟨q.2.1 / 2, ?_⟩
        simp only [α, alphaOf, hm3, if_false, coe_int_q (q.2.1 / 2), add_sub_cancel_left]
    obtain ⟨c, hc⟩ := hα_rel
    have hc' : z = (a' : ℍ[ℚ]) + (b' : ℍ[ℚ]) * (α - (c : ℍ[ℚ])) := by
      by_cases hm3 : m % 8 = 3
      · simp only [hm3, if_true] at hzb hc; dsimp [v₀] at hc; rw [← hc]; exact hzb
      · simp only [hm3, if_false] at hzb hc; dsimp [v₀] at hc; rw [← hc]; exact hzb
    let k : ℤ := a' - b' * c
    have hk_eq : (k : ℍ[ℚ]) = z - (b' : ℍ[ℚ]) * α := by
      rw [hc']; push_cast [k]; noncomm_ring
    have hlin : (h - (b' : ℍ[ℚ]) * rep.y) * rep.g = (k : ℍ[ℚ]) := by
      rw [sub_mul, ← hzh, mul_assoc, ← rep.divAlpha, ← hk_eq]
    have hlin2 : ((h - (b' : ℍ[ℚ]) * rep.y) * rep.u) * (q.1 : ℍ[ℚ]) +
        ((h - (b' : ℍ[ℚ]) * rep.y) * rep.v) * α = (k : ℍ[ℚ]) := by
      calc ((h - (b' : ℍ[ℚ]) * rep.y) * rep.u) * (q.1 : ℍ[ℚ]) +
            ((h - (b' : ℍ[ℚ]) * rep.y) * rep.v) * α
          = (h - (b' : ℍ[ℚ]) * rep.y) * (rep.u * (q.1 : ℍ[ℚ]) + rep.v * α) := by noncomm_ring
        _ = (h - (b' : ℍ[ℚ]) * rep.y) * rep.g := by rw [← rep.lin]
        _ = (k : ℍ[ℚ]) := hlin
    have hhbyH : IsHurwitz (h - (b' : ℍ[ℚ]) * rep.y) :=
      isHurwitz_sub hhH (isHurwitz_mul (isHurwitz_intCast b') rep.yH)
    have hkdvd := ideal_inter_int h4 h7 hD hv₀ hgcd hq
      (isHurwitz_mul hhbyH rep.uH) (isHurwitz_mul hhbyH rep.vH) hlin2
    obtain ⟨a, ha⟩ := hkdvd
    refine ⟨a, b', ?_⟩
    calc z = (k : ℍ[ℚ]) + (b' : ℍ[ℚ]) * α := by rw [hk_eq, sub_add_cancel]
      _ = (a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) + (b' : ℍ[ℚ]) * α := by
        rw [ha, Int.cast_mul, coe_intCast_comm a (q.1 : ℍ[ℚ]), Int.cast_natCast]
  have hγ_field : ∀ (z : ℍ[ℚ]) (rz sz : ℚ), z = (rz : ℍ[ℚ]) + sz • v₀ →
      ∃ r' s' : ℚ, z * γ = (r' : ℍ[ℚ]) + s' • v₀ := by
    intro z rz sz hz
    refine ⟨rz * r - sz * s * m, rz * s + sz * r, ?_⟩
    rw [hz, hγ_rs]
    exact qfield_mul hv02 rz sz r s
  -- Express A₂ * γ and α₂ * γ in L₁
  have hA2_field : (q₂.1 : ℍ[ℚ]) = ((q₂.1 : ℚ) : ℍ[ℚ]) + (0 : ℚ) • v₀ := by simp
  have hα2_field : ∃ r2 s2 : ℚ, α₂ = (r2 : ℍ[ℚ]) + s2 • v₀ := by
    by_cases hm3 : m % 8 = 3
    · refine ⟨q₂.2.1 / 2, 1 / 2, ?_⟩; simp [α₂, alphaOf, hm3]
    · refine ⟨(q₂.2.1 / 2 : ℤ), 1, ?_⟩; simp [α₂, alphaOf, hm3]
  obtain ⟨r2a, s2a, hA2g_f⟩ := hγ_field _ _ _ hA2_field
  obtain ⟨r2, s2, hα2_f⟩ := hα2_field
  obtain ⟨r2b, s2b, hα2g_f⟩ := hγ_field _ _ _ hα2_f
  have hA2g_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ (q₂.1 : ℍ[ℚ]) * γ = h * r₁.g :=
    ⟨star r₂.g * w, isHurwitz_mul (isHurwitz_star r₂.gH) hwH, by
      calc (q₂.1 : ℍ[ℚ]) * γ = (star r₂.g * r₂.g) * γ := by rw [r₂.divA]
        _ = star r₂.g * (r₂.g * γ) := by noncomm_ring
        _ = (star r₂.g * w) * r₁.g := by rw [← hwg1]; noncomm_ring⟩
  have hα2g_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ α₂ * γ = h * r₁.g :=
    ⟨r₂.y * w, isHurwitz_mul r₂.yH hwH, by
      calc α₂ * γ = (r₂.y * r₂.g) * γ := by dsimp [α₂, v₀]; rw [r₂.divAlpha]
        _ = r₂.y * (r₂.g * γ) := by noncomm_ring
        _ = (r₂.y * w) * r₁.g := by rw [← hwg1]; noncomm_ring⟩
  obtain ⟨p, q_1, hpq⟩ := hR_to_L q₁ hq₁ r₁ ((q₂.1 : ℍ[ℚ]) * γ)
    (by obtain ⟨h, hh, heq⟩ := hA2g_id; rw [heq]; exact isHurwitz_mul hh r₁.gH)
    r2a s2a hA2g_f hA2g_id
  obtain ⟨r_1, s_1, hrs⟩ := hR_to_L q₁ hq₁ r₁ (α₂ * γ)
    (by obtain ⟨h, hh, heq⟩ := hα2g_id; rw [heq]; exact isHurwitz_mul hh r₁.gH)
    r2b s2b hα2g_f hα2g_id
  -- Also inverse: γ⁻¹ = (q₂.1 / q₁.1) • star γ gives A₁ * γ⁻¹ ∈ L₂, α₁ * γ⁻¹ ∈ L₂!
  let γinv : ℍ[ℚ] := ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹) • star γ
  have hγ_norm : γ.normSq = (q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹ := by
    dsimp [γ]
    rw [Quaternion.normSq_smul, map_mul, map_mul, Quaternion.normSq_star, r₂.normG, hwn, r₁.normG,
      mul_one, inv_pow]
    field_simp
  have hγ_inv : γ * γinv = 1 := by
    dsimp [γinv]
    rw [q_smul_eq, ← mul_assoc, q_mul_qmk_comm γ, mul_assoc (qmk _ 0 0 0),
      Quaternion.self_mul_star, hγ_norm, ← q_smul_eq, ← Quaternion.coe_mul_eq_smul,
      ← Quaternion.coe_mul]
    have : (q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹ * ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) = 1 := by field_simp
    rw [this, Quaternion.coe_one]
  have hinv_γ : γinv * γ = 1 := by
    dsimp [γinv]
    rw [← Quaternion.coe_mul_eq_smul, mul_assoc, Quaternion.star_mul_self, hγ_norm, ← Quaternion.coe_mul]
    have : (q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹ * ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) = 1 := by field_simp
    rw [this, Quaternion.coe_one]
  have hwg2 : star w * r₂.g = r₁.g * γinv := by
    have hsw : star w * w = 1 := by rw [Quaternion.star_mul_self, hwn]; rfl
    calc star w * r₂.g = star w * r₂.g * (γ * γinv) := by rw [hγ_inv, mul_one]
      _ = star w * (r₂.g * γ) * γinv := by noncomm_ring
      _ = (star w * w) * r₁.g * γinv := by rw [← hwg1]; noncomm_ring
      _ = r₁.g * γinv := by rw [hsw, one_mul]
  have hγinv_rs : γinv = (((r * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹) : ℚ)) : ℍ[ℚ]) +
      ((-s) * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹)) • v₀ := by
    dsimp [γinv]
    rw [hγ_rs]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [v₀] <;> ring
  have hγinv_field : ∀ (z : ℍ[ℚ]) (rz sz : ℚ), z = (rz : ℍ[ℚ]) + sz • v₀ →
      ∃ r' s' : ℚ, z * γinv = (r' : ℍ[ℚ]) + s' • v₀ := by
    intro z rz sz hz
    let rr := r * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹)
    let ss := (-s) * ((q₂.1 : ℚ) * (q₁.1 : ℚ)⁻¹)
    refine ⟨rz * rr - sz * ss * m, rz * ss + sz * rr, ?_⟩
    rw [hz, hγinv_rs]
    exact qfield_mul hv02 rz sz rr ss
  have hA1_field : (q₁.1 : ℍ[ℚ]) = ((q₁.1 : ℚ) : ℍ[ℚ]) + (0 : ℚ) • v₀ := by simp
  have hα1_field : ∃ r1 s1 : ℚ, α₁ = (r1 : ℍ[ℚ]) + s1 • v₀ := by
    by_cases hm3 : m % 8 = 3
    · refine ⟨q₁.2.1 / 2, 1 / 2, ?_⟩; simp [α₁, alphaOf, hm3]
    · refine ⟨(q₁.2.1 / 2 : ℤ), 1, ?_⟩; simp [α₁, alphaOf, hm3]
  obtain ⟨r1a, s1a, hA1gi_f⟩ := hγinv_field _ _ _ hA1_field
  obtain ⟨r1, s1, hα1_f⟩ := hα1_field
  obtain ⟨r1b, s1b, hα1gi_f⟩ := hγinv_field _ _ _ hα1_f
  have hA1gi_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ (q₁.1 : ℍ[ℚ]) * γinv = h * r₂.g :=
    ⟨star r₁.g * star w, isHurwitz_mul (isHurwitz_star r₁.gH) (isHurwitz_star hwH), by
      calc (q₁.1 : ℍ[ℚ]) * γinv = (star r₁.g * r₁.g) * γinv := by rw [r₁.divA]
        _ = star r₁.g * (r₁.g * γinv) := by noncomm_ring
        _ = (star r₁.g * star w) * r₂.g := by rw [← hwg2]; noncomm_ring⟩
  have hα1gi_id : ∃ h : ℍ[ℚ], IsHurwitz h ∧ α₁ * γinv = h * r₂.g :=
    ⟨r₁.y * star w, isHurwitz_mul r₁.yH (isHurwitz_star hwH), by
      calc α₁ * γinv = (r₁.y * r₁.g) * γinv := by dsimp [α₁, v₀]; rw [r₁.divAlpha]
        _ = r₁.y * (r₁.g * γinv) := by noncomm_ring
        _ = (r₁.y * star w) * r₂.g := by rw [← hwg2]; noncomm_ring⟩
  obtain ⟨p', q', hpq'⟩ := hR_to_L q₂ hq₂ r₂ ((q₁.1 : ℍ[ℚ]) * γinv)
    (by obtain ⟨h, hh, heq⟩ := hA1gi_id; rw [heq]; exact isHurwitz_mul hh r₂.gH)
    r1a s1a hA1gi_f hA1gi_id
  obtain ⟨r', s', hrs'⟩ := hR_to_L q₂ hq₂ r₂ (α₁ * γinv)
    (by obtain ⟨h, hh, heq⟩ := hα1gi_id; rw [heq]; exact isHurwitz_mul hh r₂.gH)
    r1b s1b hα1gi_f hα1gi_id
  -- Linear independence of {A₂, α₂} over ℚ -> (p*s_1 - q_1*r_1)*(p'*s' - q'*r') = 1
  have hli2 : ∀ c₁ c₂ : ℚ, c₁ • (q₂.1 : ℍ[ℚ]) + c₂ • α₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hlin
    have him : c₂ * (if m % 8 = 3 then (1 / 2 : ℚ) else 1) * v₀ = 0 := by
      have h0 : c₁ • (q₂.1 : ℍ[ℚ]) + c₂ • α₂ =
          ((c₁ * q₂.1 + c₂ * (if m % 8 = 3 then (q₂.2.1 : ℚ) / 2 else ((q₂.2.1 / 2 : ℤ) : ℚ)) : ℚ) : ℍ[ℚ]) +
          (c₂ * (if m % 8 = 3 then (1 / 2 : ℚ) else 1)) • v₀ := by
        refine q_ext ?_ ?_ ?_ ?_ <;> [by_cases hm3 : m % 8 = 3; by_cases hm3 : m % 8 = 3; by_cases hm3 : m % 8 = 3; by_cases hm3 : m % 8 = 3] <;>
          simp [α₂, alphaOf, hm3, v₀] <;> ring
      rw [hlin] at h0
      have hv0_re : v₀.re = 0 := rfl
      have hre : c₁ * q₂.1 + c₂ * (if m % 8 = 3 then (q₂.2.1 : ℚ) / 2 else ((q₂.2.1 / 2 : ℤ) : ℚ)) = 0 := by
        have := congrArg (fun t : ℍ[ℚ] => t.re) h0
        rw [q_re_add, q_re_coe, q_re_smul, hv0_re, mul_zero, add_zero] at this
        exact this.symm
      have himI := congrArg (fun t : ℍ[ℚ] => t.imI) h0
      have himJ := congrArg (fun t : ℍ[ℚ] => t.imJ) h0
      have himK := congrArg (fun t : ℍ[ℚ] => t.imK) h0
      simp only [q_imI_add, q_imJ_add, q_imK_add, Quaternion.imI_smul,
        Quaternion.imJ_smul, Quaternion.imK_smul] at himI himJ himK
      refine q_ext (by simp [v₀]) ?_ ?_ ?_
      · simpa [v₀] using himI.symm
      · simpa [v₀] using himJ.symm
      · simpa [v₀] using himK.symm
    have hv0_ne : v₀ ≠ 0 := by
      intro hv00
      have : v₀.normSq = 0 := by rw [hv00, map_zero]
      have hv0n : v₀.normSq = m := by rw [Quaternion.normSq_def']; simp [v₀]; exact_mod_cast hv₀
      rw [hv0n] at this; exact hm0.ne' (by exact_mod_cast this)
    have hcoeff0 : c₂ * (if m % 8 = 3 then (1 / 2 : ℚ) else 1) = 0 := by
      rcases mul_eq_zero.mp him with hc | hv
      · have hcre := congrArg (fun t : ℍ[ℚ] => t.re) hc
        by_cases hm3 : m % 8 = 3
        · simp [hm3] at hcre ⊢; exact hcre
        · simp [hm3] at hcre ⊢; exact hcre
      · exact (hv0_ne hv).elim
    have hc2 : c₂ = 0 := by
      by_cases hm3 : m % 8 = 3
      · simp [hm3] at hcoeff0; exact hcoeff0
      · simp [hm3] at hcoeff0; exact hcoeff0
    rw [hc2, zero_smul, add_zero] at hlin
    have hre := congrArg (fun t : ℍ[ℚ] => t.re) hlin
    simp at hre
    exact ⟨hre.resolve_right (by exact_mod_cast hA2Q), hc2⟩
  have hcomp1 : ((q₂.1 : ℍ[ℚ])) = (p * p' + q_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) +
      (p * q' + q_1 * s' : ℤ) • α₂ := by
    calc (q₂.1 : ℍ[ℚ]) = ((q₂.1 : ℍ[ℚ]) * γ) * γinv := by rw [mul_assoc, hγ_inv, mul_one]
      _ = ((p : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (q_1 : ℍ[ℚ]) * α₁) * γinv := by rw [hpq]
      _ = (p : ℍ[ℚ]) * ((q₁.1 : ℍ[ℚ]) * γinv) + (q_1 : ℍ[ℚ]) * (α₁ * γinv) := by noncomm_ring
      _ = (p : ℍ[ℚ]) * ((p' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (q' : ℍ[ℚ]) * α₂) +
          (q_1 : ℍ[ℚ]) * ((r' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (s' : ℍ[ℚ]) * α₂) := by rw [hpq', hrs']
      _ = _ := by
        rw [← q_int_smul (p * p' + q_1 * r'), ← q_int_smul (p * q' + q_1 * s'),
          ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
        push_cast; noncomm_ring
  have hcomp2 : α₂ = (r_1 * p' + s_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) +
      (r_1 * q' + s_1 * s' : ℤ) • α₂ := by
    calc α₂ = (α₂ * γ) * γinv := by rw [mul_assoc, hγ_inv, mul_one]
      _ = ((r_1 : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (s_1 : ℍ[ℚ]) * α₁) * γinv := by rw [hrs]
      _ = (r_1 : ℍ[ℚ]) * ((q₁.1 : ℍ[ℚ]) * γinv) + (s_1 : ℍ[ℚ]) * (α₁ * γinv) := by noncomm_ring
      _ = (r_1 : ℍ[ℚ]) * ((p' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (q' : ℍ[ℚ]) * α₂) +
          (s_1 : ℍ[ℚ]) * ((r' : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (s' : ℍ[ℚ]) * α₂) := by rw [hpq', hrs']
      _ = _ := by
        rw [← q_int_smul (r_1 * p' + s_1 * r'), ← q_int_smul (r_1 * q' + s_1 * s'),
          ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
        push_cast; noncomm_ring
  have heq1 := hli2 (1 - (p * p' + q_1 * r' : ℤ)) (-(p * q' + q_1 * s' : ℤ)) (by
    rw [← Int.cast_one, ← Int.cast_sub, ← Int.cast_neg, q_int_smul, q_int_smul]
    calc ((1 : ℤ) - (p * p' + q_1 * r' : ℤ)) • (q₂.1 : ℍ[ℚ]) + (-(p * q' + q_1 * s' : ℤ)) • α₂
        = (q₂.1 : ℍ[ℚ]) - ((p * p' + q_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) + (p * q' + q_1 * s' : ℤ) • α₂) := by
          rw [← q_int_smul, ← q_int_smul, ← q_int_smul, ← q_int_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
          push_cast; noncomm_ring
      _ = 0 := by rw [← hcomp1, sub_self])
  have heq2 := hli2 (-(r_1 * p' + s_1 * r' : ℤ)) (1 - (r_1 * q' + s_1 * s' : ℤ)) (by
    rw [← Int.cast_one, ← Int.cast_sub, ← Int.cast_neg, q_int_smul, q_int_smul]
    calc (-(r_1 * p' + s_1 * r' : ℤ)) • (q₂.1 : ℍ[ℚ]) + ((1 : ℤ) - (r_1 * q' + s_1 * s' : ℤ)) • α₂
        = α₂ - ((r_1 * p' + s_1 * r' : ℤ) • (q₂.1 : ℍ[ℚ]) + (r_1 * q' + s_1 * s' : ℤ) • α₂) := by
          rw [← q_int_smul, ← q_int_smul, ← q_int_smul, ← q_int_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul,
            ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul_eq_smul]
          push_cast; noncomm_ring
      _ = 0 := by rw [← hcomp2, sub_self])
  have hm11 : p * p' + q_1 * r' = 1 := by
    have : (1 - (p * p' + q_1 * r' : ℤ) : ℚ) = 0 := heq1.1
    exact_mod_cast sub_eq_zero.mp this |>.symm
  have hm12 : p * q' + q_1 * s' = 0 := by
    have : (-(p * q' + q_1 * s' : ℤ) : ℚ) = 0 := heq1.2
    exact_mod_cast neg_eq_zero.mp this
  have hm21 : r_1 * p' + s_1 * r' = 0 := by
    have : (-(r_1 * p' + s_1 * r' : ℤ) : ℚ) = 0 := heq2.1
    exact_mod_cast neg_eq_zero.mp this
  have hm22 : r_1 * q' + s_1 * s' = 1 := by
    have : (1 - (r_1 * q' + s_1 * s' : ℤ) : ℚ) = 0 := heq2.2
    exact_mod_cast sub_eq_zero.mp this |>.symm
  have hdet_prod : (p * s_1 - q_1 * r_1) * (p' * s' - q' * r') = 1 := by
    calc (p * s_1 - q_1 * r_1) * (p' * s' - q' * r')
        = (p * p' + q_1 * r') * (r_1 * q' + s_1 * s') - (p * q' + q_1 * s') * (r_1 * p' + s_1 * r') := by ring
      _ = 1 * 1 - 0 * 0 := by rw [hm11, hm22, hm12, hm21]
      _ = 1 := by ring
  have hdet_pm : p * s_1 - q_1 * r_1 = 1 ∨ p * s_1 - q_1 * r_1 = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_prod with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  -- Prove det = +1 by positive orientation of · γ in {1, v₀}
  have hdet1 : p * s_1 - q_1 * r_1 = 1 := by
    rcases hdet_pm with h | h
    · exact h
    · exfalso
      let f : ℚ := if m % 8 = 3 then 1 / 2 else 1
      have hf_pos : 0 < f := by dsimp [f]; split_ifs <;> norm_num
      have hα_form : ∀ (q : ℕ × ℤ × ℕ), ∃ bq : ℚ, alphaOf m v₀ q = (bq : ℍ[ℚ]) + f • v₀ := by
        intro q; by_cases hm3 : m % 8 = 3
        · exact ⟨q.2.1 / 2, by simp [alphaOf, f, hm3]⟩
        · exact ⟨(q.2.1 / 2 : ℤ), by simp [alphaOf, f, hm3]⟩
      obtain ⟨b₁, hb₁⟩ := hα_form q₁
      obtain ⟨b₂, hb₂⟩ := hα_form q₂
      have hrel1 : ((q₂.1 : ℍ[ℚ]) * γ) =
          (((p : ℚ) * q₁.1 + q_1 * b₁ : ℚ) : ℍ[ℚ]) + (q_1 * f) • v₀ := by
        rw [hpq, hb₁]; exact qfield_add_mul_int p q_1 q₁.1 b₁ f v₀
      have hrel2 : α₂ * γ =
          (((r_1 : ℚ) * q₁.1 + s_1 * b₁ : ℚ) : ℍ[ℚ]) + (s_1 * f) • v₀ := by
        rw [hrs, hb₁]; exact qfield_add_mul_int r_1 s_1 q₁.1 b₁ f v₀
      have hlhs1 : ((q₂.1 : ℍ[ℚ]) * γ) = ((q₂.1 * r : ℚ) : ℍ[ℚ]) + (q₂.1 * s) • v₀ := by
        rw [hγ_rs]; simpa using qfield_add_mul_int 0 q₂.1 q₁.1 r s v₀
      have hlhs2 : α₂ * γ = ((b₂ * r - f * s * m : ℚ) : ℍ[ℚ]) + (b₂ * s + f * r) • v₀ := by
        dsimp [α₂]; rw [hb₂, hγ_rs]; exact qfield_mul hv02 b₂ f r s
      have eq1 := hlhs1.symm.trans hrel1
      have eq2 := hlhs2.symm.trans hrel2
      have hv0_ne : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0 := by
        by_contra! hh; rcases hh with ⟨rfl, rfl, rfl⟩; simp at hv₀; omega
      have hmatch : ∀ (a₁ b₁' a₂ b₂' : ℚ),
          ((a₁ : ℍ[ℚ]) + b₁' • v₀) = ((a₂ : ℍ[ℚ]) + b₂' • v₀) → a₁ = a₂ ∧ b₁' = b₂' := by
        intro a₁ b₁' a₂ b₂' hq
        have hr0 : a₁ = a₂ := by simpa [v₀] using congrArg (fun t : ℍ[ℚ] => t.re) hq
        refine ⟨hr0, ?_⟩
        rcases hv0_ne with hx | hy | hz
        · have hi := congrArg (fun t : ℍ[ℚ] => t.imI) hq; simp [v₀] at hi
          exact hi.resolve_right (by exact_mod_cast hx)
        · have hj := congrArg (fun t : ℍ[ℚ] => t.imJ) hq; simp [v₀] at hj
          exact hj.resolve_right (by exact_mod_cast hy)
        · have hk := congrArg (fun t : ℍ[ℚ] => t.imK) hq; simp [v₀] at hk
          exact hk.resolve_right (by exact_mod_cast hz)
      obtain ⟨ha1, hb1'⟩ := hmatch _ _ _ _ eq1
      obtain ⟨ha2, hb2'⟩ := hmatch _ _ _ _ eq2
      have hdet_eq : (q₂.1 : ℚ) * f * (r ^ 2 + m * s ^ 2) =
          (q₁.1 : ℚ) * f * ((p : ℚ) * s_1 - q_1 * r_1) := by
        calc (q₂.1 : ℚ) * f * (r ^ 2 + m * s ^ 2)
            = (q₂.1 * r) * (b₂ * s + f * r) - (b₂ * r - f * s * m) * (q₂.1 * s) := by ring
          _ = ((p : ℚ) * q₁.1 + q_1 * b₁) * (s_1 * f) -
              ((r_1 : ℚ) * q₁.1 + s_1 * b₁) * (q_1 * f) := by rw [ha1, hb1', ha2, hb2']
          _ = (q₁.1 : ℚ) * f * ((p : ℚ) * s_1 - q_1 * r_1) := by ring
      have hposL : 0 < (q₂.1 : ℚ) * f * (r ^ 2 + m * s ^ 2) := by
        have hrs_pos : 0 < r ^ 2 + m * s ^ 2 := by
          have hn : γ.normSq = r ^ 2 + m * s ^ 2 := by
            rw [hγ_rs, Quaternion.normSq_def']; simp
            have hmQ : (x₀ : ℚ) ^ 2 + y₀ ^ 2 + z₀ ^ 2 = m := by exact_mod_cast hv₀
            linear_combination s ^ 2 * hmQ
          rw [← hn, hγ_norm]
          exact mul_pos (by exact_mod_cast hA1) (inv_pos.mpr (by exact_mod_cast hA2))
        positivity
      have hnegR : (q₁.1 : ℚ) * f * ((p : ℚ) * s_1 - q_1 * r_1) < 0 := by
        have : ((p : ℚ) * s_1 - q_1 * r_1) = -1 := by exact_mod_cast h
        rw [this]
        have : 0 < (q₁.1 : ℚ) * f := mul_pos (by exact_mod_cast hA1) hf_pos
        linarith
      linarith
  -- Finally prove hform using normSq
  have hL_norm : ∀ (q : ℕ × ℤ × ℕ) (hq : q ∈ reducedFormsSet D) (a b : ℤ),
      ((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) + (b : ℍ[ℚ]) * alphaOf m v₀ q).normSq =
      (q.1 : ℚ) * (((q.1 : ℤ) * a ^ 2 + q.2.1 * a * b + (q.2.2 : ℤ) * b ^ 2 : ℤ) : ℚ) := by
    intro q hq a b
    obtain ⟨hαn, _, hαt⟩ := alphaOf_norm_and_sq hv₀ hD hq
    rw [Quaternion.normSq_add, map_mul, map_mul, intCast_q_normSq, intCast_q_normSq, natCast_q_normSq, hαn]
    have hcross : (((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ])) * star ((b : ℍ[ℚ]) * alphaOf m v₀ q)).re =
        (a : ℚ) * (q.1 : ℚ) * (b : ℚ) * ((q.2.1 : ℚ) / 2) := by
      have hprod_re : (((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ])) * star ((b : ℍ[ℚ]) * alphaOf m v₀ q)).re =
          (((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) * (b : ℍ[ℚ])) * star (alphaOf m v₀ q)).re := by
        rw [star_mul, star_intCast_q, mul_intCast_comm (star (alphaOf m v₀ q)) b]
        congr 1
        noncomm_ring
      rw [hprod_re]
      have hre : (star (alphaOf m v₀ q)).re = (q.2.1 : ℚ) / 2 := by
        by_cases hm3 : m % 8 = 3
        · simp [alphaOf, hm3, v₀]
        · have hdisc := hq.2.2.2.2.1; rw [hD, if_neg hm3] at hdisc
          have hBe : (2 : ℤ) ∣ q.2.1 := by
            rcases Int.emod_two_eq_zero_or_one q.2.1 with h | h
            · exact Int.dvd_of_emod_eq_zero h
            · obtain ⟨t, ht⟩ := show ∃ t, q.2.1 = 2 * t + 1 from ⟨(q.2.1 - 1)/2, by omega⟩
              have : 4 * ((q.1 : ℤ) * q.2.2 - t * (t + 1) - m) = 1 := by
                rw [ht] at hdisc; push_cast at hdisc; linear_combination hdisc
              omega
          obtain ⟨kb, hkb⟩ := hBe
          simp [alphaOf, hm3, v₀, hkb]
      have ha1 : ((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) * (b : ℍ[ℚ]) * star (alphaOf m v₀ q)).re =
          ((a : ℚ) * (q.1 : ℚ) * (b : ℚ)) * (star (alphaOf m v₀ q)).re := by
        have hq : ((a : ℍ[ℚ]) * (q.1 : ℍ[ℚ]) * (b : ℍ[ℚ])) = qmk ((a : ℚ) * q.1 * b) 0 0 0 :=
          QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
        rw [hq]; simp
      rw [ha1, hre]
    rw [hcross]; push_cast; ring
  refine sl2_reduced_unique hq₁ hq₂ p q_1 r_1 s_1 hdet1 (fun u v => ?_)
  have hLHS : ((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂) * γ =
      ((p * u + r_1 * v : ℤ) : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) +
      ((q_1 * u + s_1 * v : ℤ) : ℍ[ℚ]) * α₁ := by
    calc ((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂) * γ
        = (u : ℍ[ℚ]) * ((q₂.1 : ℍ[ℚ]) * γ) + (v : ℍ[ℚ]) * (α₂ * γ) := by noncomm_ring
      _ = (u : ℍ[ℚ]) * ((p : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (q_1 : ℍ[ℚ]) * α₁) +
          (v : ℍ[ℚ]) * ((r_1 : ℍ[ℚ]) * (q₁.1 : ℍ[ℚ]) + (s_1 : ℍ[ℚ]) * α₁) := by rw [hpq, hrs]
      _ = _ := by
        push_cast
        simp only [mul_add, ← mul_assoc]
        have hc1 : (u : ℍ[ℚ]) * (p : ℍ[ℚ]) = (p : ℍ[ℚ]) * (u : ℍ[ℚ]) := coe_intCast_comm u p
        have hc2 : (u : ℍ[ℚ]) * (q_1 : ℍ[ℚ]) = (q_1 : ℍ[ℚ]) * (u : ℍ[ℚ]) := coe_intCast_comm u q_1
        have hc3 : (v : ℍ[ℚ]) * (r_1 : ℍ[ℚ]) = (r_1 : ℍ[ℚ]) * (v : ℍ[ℚ]) := coe_intCast_comm v r_1
        have hc4 : (v : ℍ[ℚ]) * (s_1 : ℍ[ℚ]) = (s_1 : ℍ[ℚ]) * (v : ℍ[ℚ]) := coe_intCast_comm v s_1
        rw [hc1, hc2, hc3, hc4]
        noncomm_ring
  have hnorms : (((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂) * γ).normSq =
      ((u : ℍ[ℚ]) * (q₂.1 : ℍ[ℚ]) + (v : ℍ[ℚ]) * α₂).normSq * ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) := by
    rw [map_mul, hγ_norm]
  rw [hLHS, hL_norm q₁ hq₁, hL_norm q₂ hq₂] at hnorms
  have hQ : (((q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 : ℤ) : ℚ) =
      (((q₁.1 : ℤ) * (p * u + r_1 * v) ^ 2 + q₁.2.1 * (p * u + r_1 * v) * (q_1 * u + s_1 * v) +
        (q₁.2.2 : ℤ) * (q_1 * u + s_1 * v) ^ 2 : ℤ) : ℚ) := by
    apply mul_left_cancel₀ hA1Q
    calc (q₁.1 : ℚ) * (((q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 : ℤ) : ℚ)
        = (q₂.1 : ℚ) * (((q₂.1 : ℤ) * u ^ 2 + q₂.2.1 * u * v + (q₂.2.2 : ℤ) * v ^ 2 : ℤ) : ℚ) *
          ((q₁.1 : ℚ) * (q₂.1 : ℚ)⁻¹) := by field_simp
      _ = _ := hnorms.symm
  exact_mod_cast hQ

/-! ## Part 5: Finite set cardinality & Gauss lower bound -/

private noncomputable def rfFinset (D : ℕ) : Finset (ℕ × ℤ × ℕ) :=
  (Finset.Icc 1 D ×ˢ Finset.Icc (-(D : ℤ)) D ×ˢ Finset.Icc 1 D).filter fun q =>
    q.1 ≤ q.2.2 ∧ q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1

private lemma rfFinset_coe (D : ℕ) :
    (rfFinset D : Set (ℕ × ℤ × ℕ)) = reducedFormsSet D := by
  ext ⟨A, B, C⟩
  simp only [Finset.mem_coe, rfFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    reducedFormsSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hAC, hB, hbd, hdisc, hgcd⟩
    exact ⟨by omega, hAC, hB, hbd, hdisc, hgcd⟩
  · rintro ⟨hA, hAC, hB, hbd, hdisc, hgcd⟩
    have h4 : (4 : ℤ) * (A : ℤ) * (C : ℤ) = (D : ℤ) + B ^ 2 := by linarith
    have hB2 : B ^ 2 ≤ (A : ℤ) ^ 2 := by
      have : (B.natAbs : ℤ) ^ 2 ≤ (A : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hB 2
      simpa [Int.natCast_natAbs, sq_abs] using this
    have hA2 : (A : ℤ) ^ 2 ≤ (A : ℤ) * (C : ℤ) := by
      have : (A : ℤ) ≤ C := by exact_mod_cast hAC
      nlinarith
    have hAC_D : 3 * (A : ℤ) * (C : ℤ) ≤ D := by linarith
    have hA_le_D : A ≤ D := by
      have : (A : ℤ) ≤ 3 * (A : ℤ) * (C : ℤ) := by
        have hC1 : (1 : ℤ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
        nlinarith
      exact_mod_cast le_trans this hAC_D
    have hC_le_D : C ≤ D := by
      have : (C : ℤ) ≤ 3 * (A : ℤ) * (C : ℤ) := by
        have hA1 : (1 : ℤ) ≤ A := by exact_mod_cast hA
        nlinarith
      exact_mod_cast le_trans this hAC_D
    have hB_abs : -(D : ℤ) ≤ B ∧ B ≤ D := abs_le.mp (by
      have : (B.natAbs : ℤ) ≤ D := by exact_mod_cast le_trans hB hA_le_D
      simpa [Int.natCast_natAbs] using this)
    exact ⟨⟨⟨hA, hA_le_D⟩, hB_abs, ⟨by omega, hC_le_D⟩⟩, hAC, hB, hbd, hdisc, hgcd⟩

private noncomputable def srFinset (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter fun t =>
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (m : ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1

private lemma srFinset_coe (m : ℕ) :
    (srFinset m : Set (ℤ × ℤ × ℤ)) = signedRepsSet m := by
  ext ⟨x, y, z⟩
  simp only [Finset.mem_coe, srFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    signedRepsSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hx : -(m : ℤ) ≤ x ∧ x ≤ m := abs_le.mp (by
      have : x ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hsq : |x| ≤ m := by
        by_contra! h
        have h1' : (m : ℤ) + 1 ≤ |x| := by
          have : |x| = (x.natAbs : ℤ) := (Int.natCast_natAbs x).symm
          omega
        nlinarith [sq_abs x]
      exact hsq)
    have hy : -(m : ℤ) ≤ y ∧ y ≤ m := abs_le.mp (by
      have : y ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg z]
      by_contra! h
      have h1' : (m : ℤ) + 1 ≤ |y| := by
        have : |y| = (y.natAbs : ℤ) := (Int.natCast_natAbs y).symm
        omega
      nlinarith [sq_abs y])
    have hz : -(m : ℤ) ≤ z ∧ z ≤ m := abs_le.mp (by
      have : z ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg x, sq_nonneg y]
      by_contra! h
      have h1' : (m : ℤ) + 1 ≤ |z| := by
        have : |z| = (z.natAbs : ℤ) := (Int.natCast_natAbs z).symm
        omega
      nlinarith [sq_abs z])
    exact ⟨⟨hx, hy, hz⟩, h1, h2⟩

private lemma conj_u12_signedReps {m : ℕ} (i : Fin 12) {x y z : ℤ}
    (h : (x, y, z) ∈ signedRepsSet m) :
    ∃ x' y' z' : ℤ, u12Q i * qmk 0 x y z * star (u12Q i) = qmk 0 x' y' z' ∧
      (x', y', z') ∈ signedRepsSet m := by
  have hwH := u12Q_isHurwitz i
  have hwn := u12Q_normSq i
  let v' := u12Q i * qmk 0 x y z * star (u12Q i)
  have hv'H : IsHurwitz v' := isHurwitz_mul (isHurwitz_mul hwH (isHurwitz_of_int_coords 0 x y z))
    (isHurwitz_star hwH)
  have hv're : v'.re = 0 := by
    have hv0_star : star (qmk 0 x y z) = -(qmk 0 x y z) := Quaternion.star_eq_neg.mpr rfl
    have hst : star v' = -v' := by
      dsimp [v']; simp only [star_mul, star_star, hv0_star]; noncomm_ring
    exact Quaternion.star_eq_neg.mp hst
  rcases hv'H with ⟨a, b, c, d, hv'eq⟩
  have ha0 : (a : ℚ) + (d : ℚ) / 2 = 0 := by
    have := congrArg (fun t : ℍ[ℚ] => t.re) hv'eq; rw [hv're] at this; exact this.symm
  have hd_even : 2 ∣ d := by
    have : 2 * a + d = 0 := by exact_mod_cast show (2 * a + d : ℚ) = 0 by linarith
    exact ⟨-a, by omega⟩
  obtain ⟨kd, rfl⟩ := hd_even
  refine ⟨b + kd, c + kd, kd, ?_, ?_⟩
  · refine q_ext hv're ?_ ?_ ?_ <;> change _ = _ <;> [rw [show (u12Q i * qmk 0 x y z * star (u12Q i)).imI = v'.imI from rfl, hv'eq];
      rw [show (u12Q i * qmk 0 x y z * star (u12Q i)).imJ = v'.imJ from rfl, hv'eq];
      rw [show (u12Q i * qmk 0 x y z * star (u12Q i)).imK = v'.imK from rfl, hv'eq]] <;> push_cast <;> ring
  · have hv'n : v'.normSq = m := by
      dsimp [v']; rw [map_mul, map_mul, Quaternion.normSq_star, hwn, one_mul, mul_one,
        Quaternion.normSq_def']
      simp; exact_mod_cast h.1
    have hv'eq' : v' = qmk 0 (b + kd) (c + kd) kd :=
      q_ext hv're (by rw [hv'eq]; push_cast; ring) (by rw [hv'eq]; push_cast; ring)
        (by rw [hv'eq]; push_cast; ring)
    refine ⟨?_, ?_⟩
    · rw [hv'eq', Quaternion.normSq_def'] at hv'n; simp at hv'n; exact_mod_cast hv'n
    · -- Primitivity preserved because (b+kd, c+kd, kd) conjugates back via star(u12Q i)!
      by_contra hgne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgne
      have hpx : (p : ℤ) ∣ b + kd := Int.natCast_dvd.mpr (hpd.trans (Nat.gcd_dvd_left _ _))
      have hpy : (p : ℤ) ∣ c + kd := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
      have hpz : (p : ℤ) ∣ kd := Int.natCast_dvd.mpr (hpd.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
      obtain ⟨ax, hax⟩ := hpx; obtain ⟨ay, hay⟩ := hpy; obtain ⟨az, haz⟩ := hpz
      have hback : qmk 0 x y z = (p : ℍ[ℚ]) * (star (u12Q i) * qmk 0 ax ay az * u12Q i) := by
        have hwi : star (u12Q i) * u12Q i = 1 := by rw [Quaternion.star_mul_self, hwn]; rfl
        calc qmk 0 x y z = (star (u12Q i) * u12Q i) * qmk 0 x y z * (star (u12Q i) * u12Q i) := by
              rw [hwi]; noncomm_ring
          _ = star (u12Q i) * v' * u12Q i := by dsimp [v']; noncomm_ring
          _ = star (u12Q i) * ((p : ℍ[ℚ]) * qmk 0 ax ay az) * u12Q i := by
            have hx' : (b : ℚ) + (kd : ℚ) = (p : ℚ) * ax := by exact_mod_cast hax
            have hy' : (c : ℚ) + (kd : ℚ) = (p : ℚ) * ay := by exact_mod_cast hay
            have hz' : (kd : ℚ) = (p : ℚ) * az := by exact_mod_cast haz
            rw [hv'eq']; congr 2
            refine q_ext ?_ ?_ ?_ ?_ <;> simp <;> [exact hx'; exact hy'; exact hz']
          _ = _ := by
            rw [← mul_assoc (star (u12Q i)) (p : ℍ[ℚ]), mul_natCast_comm (star (u12Q i)) p]; noncomm_ring
      have hbackH : IsHurwitz (star (u12Q i) * qmk 0 ax ay az * u12Q i) :=
        isHurwitz_mul (isHurwitz_mul (isHurwitz_star hwH) (isHurwitz_of_int_coords 0 ax ay az)) hwH
      rcases hbackH with ⟨ux, uy, uz, uw, hueq⟩
      have h1 := congrArg (fun t : ℍ[ℚ] => t.imI) hback
      have h2 := congrArg (fun t : ℍ[ℚ] => t.imJ) hback
      have h3 := congrArg (fun t : ℍ[ℚ] => t.imK) hback
      have h0 := congrArg (fun t : ℍ[ℚ] => t.re) hback
      rw [hueq] at h0 h1 h2 h3
      simp only [q_re_mul, q_imI_mul, q_imJ_mul, q_imK_mul, Quaternion.re_natCast,
        Quaternion.imI_natCast, Quaternion.imJ_natCast, Quaternion.imK_natCast,
        zero_mul, add_zero, sub_zero] at h0 h1 h2 h3
      have huw : 2 * ux + uw = 0 := by
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have : (p : ℚ) * ((ux : ℚ) + (uw : ℚ) / 2) = 0 := by linarith
        have : (ux : ℚ) + (uw : ℚ) / 2 = 0 := (mul_eq_zero.mp this).resolve_left hp0
        exact_mod_cast show (2 * ux + uw : ℚ) = 0 by linarith
      have huw2 : 2 ∣ uw := ⟨-ux, by omega⟩
      obtain ⟨kuw, rfl⟩ := huw2
      push_cast at h1 h2 h3
      have hdx : (p : ℤ) ∣ x := ⟨uy + kuw, by exact_mod_cast (by linarith : (x : ℚ) = (p : ℚ) * ((uy : ℚ) + kuw))⟩
      have hdy : (p : ℤ) ∣ y := ⟨uz + kuw, by exact_mod_cast (by linarith : (y : ℚ) = (p : ℚ) * ((uz : ℚ) + kuw))⟩
      have hdz : (p : ℤ) ∣ z := ⟨kuw, by exact_mod_cast (by linarith : (z : ℚ) = (p : ℚ) * (kuw : ℚ))⟩
      have hpg := Nat.dvd_gcd (Int.natCast_dvd.mp hdx)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hdy) (Int.natCast_dvd.mp hdz))
      rw [h.2] at hpg
      exact hp.ne_one (Nat.dvd_one.mp hpg)

theorem gauss_lower_bound :
    ∀ m : ℕ, 3 < m → ¬ 4 ∣ m → m % 8 ≠ 7 →
      (if m % 8 = 3 then 24 else 12) *
        (reducedFormsSet (if m % 8 = 3 then m else 4 * m)).ncard ≤ (signedRepsSet m).ncard := by
  classical
  intro m hm h4 h7
  set D : ℕ := if m % 8 = 3 then m else 4 * m
  rw [← rfFinset_coe D, ← srFinset_coe m, Set.ncard_coe_finset, Set.ncard_coe_finset]
  obtain ⟨x₀, y₀, z₀, hv₀, hgcd⟩ := primitive_three_squares hm h4 h7
  let v₀ : ℍ[ℚ] := qmk 0 x₀ y₀ z₀
  have hrep : ∀ q : ℕ × ℤ × ℕ, q ∈ rfFinset D → ∃ r : IdealRep m v₀ q, True := fun q hq =>
    build_idealRep (by omega) h4 h7 rfl hv₀ hgcd (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq)
  choose rep _ using fun q (hq : q ∈ rfFinset D) => hrep q hq
  -- Define vector map from rfFinset D × Fin 12 (× Bool)
  let rotVec (v : ℤ × ℤ × ℤ) (i : Fin 12) : ℤ × ℤ × ℤ :=
    let res := u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)
    (⌊res.imI⌋, ⌊res.imJ⌋, ⌊res.imK⌋)
  have hrotVec_spec : ∀ (v : ℤ × ℤ × ℤ) (hv : v ∈ signedRepsSet m) (i : Fin 12),
      u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i) =
        qmk 0 (rotVec v i).1 (rotVec v i).2.1 (rotVec v i).2.2 ∧
      rotVec v i ∈ signedRepsSet m := by
    intro v hv i
    obtain ⟨x', y', z', heq, hmem⟩ := conj_u12_signedReps i hv
    have hi1 : (u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)).imI = x' := by rw [heq]
    have hi2 : (u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)).imJ = y' := by rw [heq]
    have hi3 : (u12Q i * qmk 0 v.1 v.2.1 v.2.2 * star (u12Q i)).imK = z' := by rw [heq]
    have hrv : rotVec v i = (x', y', z') := by
      dsimp only [rotVec]
      rw [hi1, hi2, hi3, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]
    rw [hrv]
    exact ⟨heq, hmem⟩
  by_cases hm3 : m % 8 = 3
  · rw [if_pos hm3]
    let f : ({q : ℕ × ℤ × ℕ // q ∈ rfFinset D} × Fin 12 × Bool) → ℤ × ℤ × ℤ :=
      fun p =>
        let r := rep p.1.1 p.1.2
        let rv := rotVec (r.vx, r.vy, r.vz) p.2.1
        if p.2.2 then rv else (-rv.1, -rv.2.1, -rv.2.2)
    have hf_mem : ∀ p, f p ∈ srFinset m := by
      intro ⟨⟨q, hq⟩, i, b⟩
      rw [← Finset.mem_coe, srFinset_coe]
      obtain ⟨_, hmem⟩ := hrotVec_spec _ (rep q hq).v_mem i
      dsimp [f]
      split_ifs
      · exact hmem
      · refine ⟨by simpa using hmem.1, by simpa [Int.natAbs_neg] using hmem.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨q₁, hq₁⟩, i₁, b₁⟩ ⟨⟨q₂, hq₂⟩, i₂, b₂⟩ heq
      dsimp [f] at heq
      set r₁ := rep q₁ hq₁; set r₂ := rep q₂ hq₂
      obtain ⟨heq1, hmem1⟩ := hrotVec_spec (r₁.vx, r₁.vy, r₁.vz) r₁.v_mem i₁
      obtain ⟨heq2, hmem2⟩ := hrotVec_spec (r₂.vx, r₂.vy, r₂.vz) r₂.v_mem i₂
      set rv₁ := rotVec (r₁.vx, r₁.vy, r₁.vz) i₁
      set rv₂ := rotVec (r₂.vx, r₂.vy, r₂.vz) i₂
      have hodd0 := mod8_3_odd_coords hm3 hv₀
      have hsum_mod4 : ∀ (q : ℕ × ℤ × ℕ) (hq : q ∈ rfFinset D) (i : Fin 12),
          let r := rep q hq
          let rv := rotVec (r.vx, r.vy, r.vz) i
          (rv.1 + rv.2.1 + rv.2.2) % 4 = (x₀ + y₀ + z₀) % 4 := by
        intro q hq i
        dsimp
        set r := rep q hq
        obtain ⟨heqr, _⟩ := hrotVec_spec (r.vx, r.vy, r.vz) r.v_mem i
        have hq_mem : q ∈ reducedFormsSet D := by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq
        have hAodd : q.1 % 2 = 1 := by
          have := not_four_dvd_AC h4 h7 rfl hq_mem
          have hdisc := hq_mem.2.2.2.2.1
          change (4 : ℤ) * q.1 * q.2.2 - q.2.1 ^ 2 = D at hdisc
          dsimp [D] at hdisc; rw [if_pos hm3] at hdisc
          rcases Nat.even_or_odd q.1 with he | ho
          · exfalso
            obtain ⟨u, hu⟩ := he
            have hB : q.2.1 ^ 2 % 4 = 0 ∨ q.2.1 ^ 2 % 4 = 1 := by
              rcases Int.emod_two_eq_zero_or_one q.2.1 with h0 | h1
              · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
                have h0' : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
                rw [hk, h0']; left; omega
              · obtain ⟨k, hk⟩ := show ∃ k, q.2.1 = 2 * k + 1 from ⟨(q.2.1-1)/2, by omega⟩
                have h1' : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
                rw [hk, h1']; right; omega
            have hB_mod8 := sq_mod8 q.2.1
            have h2u : (q.1 : ℤ) = 2 * (u : ℤ) := by omega
            set Qp : ℤ := (u : ℤ) * (q.2.2 : ℤ)
            have hQp : (4 : ℤ) * q.1 * q.2.2 = 8 * Qp := by rw [h2u]; ring
            set Bsq : ℤ := q.2.1 ^ 2
            have hm8 : (m : ℤ) % 8 = 3 := by exact_mod_cast hm3
            rcases hB_mod8 with h0 | h1 | h4' <;> omega
          · exact Nat.odd_iff.mp ho
        have hm3_1 := mod4_sum_inv r.gH r.normG hAodd hodd0.1 hodd0.2.1 hodd0.2.2 r.v_eq
        have hr_odd := mod8_3_odd_coords hm3 r.v_mem.1
        have hm3_2 := mod4_sum_inv (u12Q_isHurwitz i) (u12Q_normSq i) (by decide)
          hr_odd.1 hr_odd.2.1 hr_odd.2.2 (by rw [Nat.cast_one, one_smul]; exact heqr)
        rw [hm3_2, hm3_1]
      have hs1 := hsum_mod4 q₁ hq₁ i₁
      have hs2 := hsum_mod4 q₂ hq₂ i₂
      have hs0_odd : (x₀ + y₀ + z₀) % 2 = 1 := by omega
      have hb_eq : b₁ = b₂ := by
        by_contra hbne
        cases b₁ <;> cases b₂
        · exact hbne rfl
        · rw [if_neg (by decide), if_pos rfl] at heq
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg (fun p => p.2.1) heq
          have e3 := congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          set S0 := x₀ + y₀ + z₀
          set S1 := rv₁.1 + rv₁.2.1 + rv₁.2.2
          set S2 := rv₂.1 + rv₂.2.1 + rv₂.2.2
          have hS1 : S1 % 4 = S0 % 4 := by simpa [r₁, rv₁, S1, S0] using hs1
          have hS2 : S2 % 4 = S0 % 4 := by simpa [r₂, rv₂, S2, S0] using hs2
          have hS : S1 = -S2 := by dsimp [S1, S2]; omega
          omega
        · rw [if_pos rfl, if_neg (by decide)] at heq
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg (fun p => p.2.1) heq
          have e3 := congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          set S0 := x₀ + y₀ + z₀
          set S1 := rv₁.1 + rv₁.2.1 + rv₁.2.2
          set S2 := rv₂.1 + rv₂.2.1 + rv₂.2.2
          have hS1 : S1 % 4 = S0 % 4 := by simpa [r₁, rv₁, S1, S0] using hs1
          have hS2 : S2 % 4 = S0 % 4 := by simpa [r₂, rv₂, S2, S0] using hs2
          have hS : S1 = -S2 := by dsimp [S1, S2]; omega
          omega
        · exact hbne rfl
      subst hb_eq
      have hrv_eq : rv₁ = rv₂ := by
        cases b₁
        · rw [if_neg (by decide), if_neg (by decide)] at heq
          have e1 := congrArg Prod.fst heq
          have e2 := congrArg (fun p => p.2.1) heq
          have e3 := congrArg (fun p => p.2.2) heq
          dsimp at e1 e2 e3
          ext <;> omega
        · simpa using heq
      have hq_eq_vec : u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁) =
          u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂) := by
        rw [heq1, heq2, hrv_eq]
      let w := star (u12Q i₂) * u12Q i₁
      have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz i₂)) (u12Q_isHurwitz i₁)
      have hwn : w.normSq = 1 := by
        dsimp [w]; rw [map_mul, Quaternion.normSq_star, u12Q_normSq, u12Q_normSq, mul_one]
      have horb : w * qmk 0 r₁.vx r₁.vy r₁.vz * star w = qmk 0 r₂.vx r₂.vy r₂.vz := by
        have hwi2 : star (u12Q i₂) * u12Q i₂ = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
        have hi2w : u12Q i₂ * star (u12Q i₂) = 1 := by rw [Quaternion.self_mul_star, u12Q_normSq]; rfl
        calc w * qmk 0 r₁.vx r₁.vy r₁.vz * star w
            = star (u12Q i₂) * (u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁)) * u12Q i₂ := by
              dsimp [w]; rw [star_mul, star_star]; noncomm_ring
          _ = star (u12Q i₂) * (u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂)) * u12Q i₂ := by
              rw [hq_eq_vec]
          _ = (star (u12Q i₂) * u12Q i₂) * qmk 0 r₂.vx r₂.vy r₂.vz * (star (u12Q i₂) * u12Q i₂) := by
              noncomm_ring
          _ = qmk 0 r₂.vx r₂.vy r₂.vz := by rw [hwi2, one_mul, mul_one]
      have hqeq : q₁ = q₂ := sl2_equiv_of_orbits (by omega) h4 h7 rfl hv₀ hgcd
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₁)
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₂) r₁ r₂ hwH hwn horb
      subst hqeq
      have hieq : i₁ = i₂ := orbit_inj_of_gt_three hm r₁.v_mem.1 r₁.v_mem.2 hq_eq_vec
      subst hieq
      rfl
    have hcard := Fintype.card_le_of_injective (fun p => ⟨f p, hf_mem p⟩ : _ → {x // x ∈ srFinset m})
      (fun a b h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    linarith
  · rw [if_neg hm3]
    let f : ({q : ℕ × ℤ × ℕ // q ∈ rfFinset D} × Fin 12) → ℤ × ℤ × ℤ :=
      fun p => rotVec ((rep p.1.1 p.1.2).vx, (rep p.1.1 p.1.2).vy, (rep p.1.1 p.1.2).vz) p.2
    have hf_mem : ∀ p, f p ∈ srFinset m := by
      intro ⟨⟨q, hq⟩, i⟩
      rw [← Finset.mem_coe, srFinset_coe]
      exact (hrotVec_spec _ (rep q hq).v_mem i).2
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨q₁, hq₁⟩, i₁⟩ ⟨⟨q₂, hq₂⟩, i₂⟩ heq
      dsimp [f] at heq
      set r₁ := rep q₁ hq₁; set r₂ := rep q₂ hq₂
      obtain ⟨heq1, _⟩ := hrotVec_spec (r₁.vx, r₁.vy, r₁.vz) r₁.v_mem i₁
      obtain ⟨heq2, _⟩ := hrotVec_spec (r₂.vx, r₂.vy, r₂.vz) r₂.v_mem i₂
      have hq_eq_vec : u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁) =
          u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂) := by
        rw [heq1, heq2, heq]
      let w := star (u12Q i₂) * u12Q i₁
      have hwH : IsHurwitz w := isHurwitz_mul (isHurwitz_star (u12Q_isHurwitz i₂)) (u12Q_isHurwitz i₁)
      have hwn : w.normSq = 1 := by
        dsimp [w]; rw [map_mul, Quaternion.normSq_star, u12Q_normSq, u12Q_normSq, mul_one]
      have horb : w * qmk 0 r₁.vx r₁.vy r₁.vz * star w = qmk 0 r₂.vx r₂.vy r₂.vz := by
        have hwi2 : star (u12Q i₂) * u12Q i₂ = 1 := by rw [Quaternion.star_mul_self, u12Q_normSq]; rfl
        calc w * qmk 0 r₁.vx r₁.vy r₁.vz * star w
            = star (u12Q i₂) * (u12Q i₁ * qmk 0 r₁.vx r₁.vy r₁.vz * star (u12Q i₁)) * u12Q i₂ := by
              dsimp [w]; rw [star_mul, star_star]; noncomm_ring
          _ = star (u12Q i₂) * (u12Q i₂ * qmk 0 r₂.vx r₂.vy r₂.vz * star (u12Q i₂)) * u12Q i₂ := by
              rw [hq_eq_vec]
          _ = (star (u12Q i₂) * u12Q i₂) * qmk 0 r₂.vx r₂.vy r₂.vz * (star (u12Q i₂) * u12Q i₂) := by
              noncomm_ring
          _ = qmk 0 r₂.vx r₂.vy r₂.vz := by rw [hwi2, one_mul, mul_one]
      have hqeq : q₁ = q₂ := sl2_equiv_of_orbits (by omega) h4 h7 rfl hv₀ hgcd
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₁)
        (by rw [← rfFinset_coe D]; exact Finset.mem_coe.mpr hq₂) r₁ r₂ hwH hwn horb
      subst hqeq
      have hieq : i₁ = i₂ := orbit_inj_of_gt_three hm r₁.v_mem.1 r₁.v_mem.2 hq_eq_vec
      subst hieq
      rfl
    have hcard := Fintype.card_le_of_injective (fun p => ⟨f p, hf_mem p⟩ : _ → {x // x ∈ srFinset m})
      (fun a b h => hf_inj (congrArg Subtype.val h))
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
    linarith

end GaussLowerBound

/- Primitive binary directions via quadrant and one sign per odd prime divisor.
   The residue tests below use only the primes below 193 needed for the cutoff.
   agent_computational, A095812 and A096017. -/
namespace Binary812
open Finset
private def Sol (m : ℕ) : Set (ℤ × ℤ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧ Nat.gcd z.1.natAbs z.2.natAbs = 1}

private def P (m : ℕ) := m.primeFactors.erase 2

private theorem oriented {m : ℕ} (z : Sol m) :
    ∃ t : ℤ, (m : ℤ) ∣ t * z.val.1 - z.val.2 ∧ (m : ℤ) ∣ t^2 + 1 := by
  obtain ⟨⟨x,y⟩, hn,hg⟩ := z
  change x ^ 2 + y ^ 2 = (m : ℤ) at hn
  change Nat.gcd x.natAbs y.natAbs = 1 at hg
  have hc : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨u*y-v*x, ⟨-v, ?_⟩, ⟨u^2+v^2, ?_⟩⟩
  · change (u*y-v*x)*x-y = (m:ℤ)* -v
    rw [← hn]
    linear_combination y * huv
  · rw [← hn]
    linear_combination -(u*x+v*y+1) * huv

private theorem dvd_by {d a b : ℤ} (h : d ∣ a) (he : b=a) : d ∣ b := he.symm ▸ h

private theorem prime_mul {p : ℕ} (hp : p.Prime) {x y : ℤ} :
    (p : ℤ) ∣ x*y → (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  simp only [Int.natCast_dvd,Int.natAbs_mul]
  exact hp.dvd_mul.mp

private theorem sign_or {m p : ℕ} {a b : ℤ} (hp : p.Prime) (hd : p ∣ m)
    (ha : (m:ℤ) ∣ a^2+1) (hb : (m:ℤ) ∣ b^2+1) :
    (p:ℤ) ∣ a-b ∨ (p:ℤ) ∣ a+b := by
  apply prime_mul hp
  apply dvd_trans (Int.natCast_dvd_natCast.mpr hd)
  convert dvd_sub ha hb using 2
  ring

private theorem same_sign {m : ℕ} (hmod : m % 4 = 1 ∨ m % 4 = 2)
    {a b : ℤ} (ha : (m:ℤ) ∣ a^2+1) (hb : (m:ℤ) ∣ b^2+1)
    (hs : ∀ p ∈ P m, (p:ℤ) ∣ a-b) : (m:ℤ) ∣ a-b := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k=0
  · simp [hk]
  have hd : p ∣ m := dvd_trans (dvd_pow_self p hk) hpk
  by_cases h2 : p=2
  · subst p
    have hk1 : k=1 := by
      by_contra he
      have h4 : 4 ∣ m := dvd_trans (pow_dvd_pow 2 (show 2 ≤ k by omega)) hpk
      omega
    rw [hk1,pow_one,← Int.natCast_dvd]
    rcases sign_or hp hd ha hb with h|h
    · exact h
    · norm_num at h ⊢
      omega
  have hm : m ≠ 0 := by omega
  have hdiff := hs p (mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩⟩)
  have hn : ¬ p ∣ (a+b).natAbs := by
    intro h
    have hpa : (p:ℤ) ∣ 2*a := by
      exact dvd_by (dvd_add (Int.natCast_dvd.mpr h) hdiff) (by ring)
    have h1 : (p:ℤ) ∣ a := by
      rcases prime_mul hp hpa with hh|hh
      · have : p ∣ 2 := by exact_mod_cast hh
        have := Nat.le_of_dvd (by decide : 0<2) this
        have := hp.two_le
        omega
      exact hh
    have he : (p:ℤ) ∣ (1:ℤ) := by
      simpa using dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr hd) ha)
        (dvd_trans h1 (dvd_pow_self a (by decide : 2 ≠ 0)))
    have : p ∣ 1 := by exact_mod_cast he
    exact hp.not_dvd_one this
  apply (hp.coprime_pow_of_not_dvd hn).symm.dvd_of_dvd_mul_right
  rw [← Int.natAbs_mul,← Int.natCast_dvd]
  apply dvd_trans (Int.natCast_dvd_natCast.mpr hpk)
  convert dvd_sub ha hb using 2
  ring

private theorem rigid {m : ℕ} (hm : 1 < m) {x y u v : ℤ}
    (hx : x^2+y^2=(m:ℤ)) (hu : u^2+v^2=(m:ℤ))
    (hxy : x.natAbs.gcd y.natAbs = 1) (huv : u.natAbs.gcd v.natAbs = 1)
    (hs : (0 ≤ x ↔ 0 ≤ u) ∧ (0 ≤ y ↔ 0 ≤ v))
    (hd : (m:ℤ) ∣ x*v-y*u) : x=u ∧ y=v := by
  have first {a b : ℤ} (h : a^2+b^2=(m:ℤ)) (hg : a.natAbs.gcd b.natAbs=1) : a ≠ 0 := by
    rintro rfl
    simp at hg
    rw [← Int.natAbs_sq b,hg] at h
    norm_num at h
    omega
  have hxp := first hx hxy
  have hup := first hu huv
  have hdot : 0 < x*u+y*v := by
    apply add_pos_of_pos_of_nonneg
    · by_cases h : 0 ≤ x
      · exact mul_pos (by omega) (by omega)
      · exact mul_pos_of_neg_of_neg (by omega) (by omega)
    · by_cases h : 0 ≤ y
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have H : (x*u+y*v)^2+(x*v-y*u)^2=(m:ℤ)^2 := by
    calc
      _ = (x^2+y^2)*(u^2+v^2) := by ring
      _ = _ := by rw [hx,hu,sq (m:ℤ)]
  have he : x*v-y*u=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    have hlt : (x*v-y*u)^2 < (m:ℤ)^2 := by nlinarith only [H,sq_pos_of_pos hdot]
    rw [← Int.natAbs_sq (x*v-y*u),← Int.natAbs_sq (m:ℤ)] at hlt
    exact_mod_cast (show ((x*v-y*u).natAbs:ℤ) < ((m:ℤ).natAbs:ℤ) by
      nlinarith only [hlt,Int.natCast_nonneg (m:ℤ).natAbs,Int.natCast_nonneg (x*v-y*u).natAbs])
  rw [he,zero_pow (by decide : 2 ≠ 0),add_zero] at H
  have heq : x*u+y*v=(m:ℤ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h|h
    · exact h
    omega
  constructor
  · nlinarith only [hx,hu,heq,sq_nonneg (y-v)]
  · nlinarith only [hx,hu,heq,sq_nonneg (x-u)]

private theorem count {m : ℕ} (hm : 1 < m) (hmod : m % 4 = 1 ∨ m % 4 = 2)
    (w : Sol m) : (Sol m).ncard ≤ 4 * 2^(P m).card := by
  classical
  choose t ht hr using (fun z : Sol m => oriented z)
  let code (z : Sol m) : (Bool × Bool) × (↥(P m) → Bool) :=
    ((decide (0 ≤ z.val.1), decide (0 ≤ z.val.2)),fun p => decide ((p.val:ℤ) ∣ t z - t w))
  have hi : Function.Injective code := by
    intro z z' e
    have es := congrArg Prod.fst e
    simp only [code,Prod.mk.injEq,decide_eq_decide] at es
    have hd : (m:ℤ) ∣ t z-t z' := by
      apply same_sign hmod (hr z) (hr z')
      intro p hp
      have eq := congrFun (congrArg Prod.snd e) ⟨p,hp⟩
      simp only [code,decide_eq_decide] at eq
      obtain ⟨_,hpm⟩ := mem_erase.mp hp
      have hor := fun {a b : ℤ} => @sign_or m p a b (Nat.prime_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpm)
      by_cases h : (p:ℤ) ∣ t z - t w
      · exact dvd_by (dvd_sub h (eq.mp h)) (by ring)
      · exact dvd_by (dvd_sub ((hor (hr z) (hr w)).resolve_left h)
          ((hor (hr z') (hr w)).resolve_left (mt eq.mpr h))) (by ring)
    apply Subtype.ext
    apply Prod.ext
    all_goals
      have hh : (m:ℤ) ∣ z.val.1*z'.val.2-z.val.2*z'.val.1 := by
        exact dvd_by (dvd_sub (dvd_sub (dvd_mul_of_dvd_left (ht z) z'.val.1)
          (dvd_mul_of_dvd_left (ht z') z.val.1)) (dvd_mul_of_dvd_left hd (z.val.1*z'.val.1))) (by ring)
      have h := rigid hm z.property.1 z'.property.1 z.property.2 z'.property.2 es hh
    · exact h.1
    · exact h.2
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun] at h
  change Nat.card (Sol m) ≤ _
  rw [Nat.card_eq_fintype_card (α := Bool),Nat.card_eq_fintype_card (α := ↥(P m))] at h
  simpa using h
private theorem product_bound {m c : ℕ} (T : Finset ℕ) (hm : 0 < m)
    (hT : ∀ p ∈ T, p ≤ c)
    (hex : ∀ p ∈ P m, p < c → p ∈ T)
    (_hc : 0 < c) (hk : T.card ≤ (P m).card) :
    (∏ p ∈ T, p) * c^((P m).card - T.card) ≤ m := by
  let S := P m
  have hh : (∏ p ∈ S, p) ≤ m := by
    apply Nat.le_of_dvd hm
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (erase_subset 2 m.primeFactors))
      (Nat.prod_primeFactors_dvd m)
  have hlo : (∏ p ∈ T \ S, p) ≤ c^(T \ S).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    exact hT i (mem_sdiff.mp hi).1
  have hhi : c^(S \ T).card ≤ (∏ p ∈ S \ T, p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun hl => h2 (hex i h1 hl))
  have he : (T \ S).card + (S.card - T.card) = (S \ T).card := by
    have e1 := card_sdiff_add_card_inter T S
    have e2 := card_sdiff_add_card_inter S T
    rw [inter_comm T S] at e1
    change T.card ≤ S.card at hk
    omega
  apply le_trans _ hh
  change (∏ p ∈ T, p) * c^(S.card - T.card) ≤ _
  rw [← prod_inter_mul_prod_sdiff T S (fun p => p),← prod_inter_mul_prod_sdiff S T (fun p => p),
    inter_comm T S, mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Nat.mul_le_mul_right _ hlo)
  rw [← pow_add,he]
  exact hhi

set_option maxHeartbeats 6000000 in
private theorem primes {m : ℕ} (z : Sol m) : ∀ p ∈ P m, p < 193 → p % 4 = 1 := by
  obtain ⟨t,_,ht⟩ := oriented z
  have test : ∀ i : Fin 193, i.val.Prime → i.val ≠ 2 →
      ∀ j : Fin 193, i.val ∣ j.val ^ 2 + 1 → i.val % 4 = 1 := by decide +kernel
  intro p h hlt
  obtain ⟨h2,hp⟩ := mem_erase.mp h
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) ht
  have hnp : (0:ℤ)<p := by exact_mod_cast pp.pos
  let x := t % (p:ℤ)
  have h1 : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have h2' : x < p := Int.emod_lt_of_pos _ hnp
  have hx : (p:ℤ) ∣ x ^ 2 + 1 := by
    have hxt : (p:ℤ) ∣ t-x := ⟨t / (p:ℤ),by dsimp [x]; linarith only [Int.emod_add_mul_ediv t (p:ℤ)]⟩
    exact dvd_by (dvd_sub hd (dvd_mul_of_dvd_left hxt (t+x))) (by ring)
  exact test ⟨p,hlt⟩ pp h2 ⟨x.toNat,by omega⟩ (by
    change p ∣ x.toNat^2+1
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rwa [Int.toNat_of_nonneg h1])

set_option maxHeartbeats 6000000 in
theorem bound {m : ℕ} (hm : 147456 < m) (hmod : m % 4 = 1 ∨ m % 4 = 2) :
    ∃ k : ℕ, ({z : ℤ × ℤ | z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard ≤ 4 * 2^k ∧
      (1 ≤ k → 5 ≤ m) ∧ (2 ≤ k → 65 ≤ m) ∧ (3 ≤ k → 1105 ≤ m) ∧
      (4 ≤ k → 32045 ≤ m) ∧ (5 ≤ k → 1185665 ≤ m) ∧
      (6 ≤ k → 48612265 ≤ m) ∧
      (7 ≤ k → 2576450045 * 61^(k-7) ≤ m) := by
  by_cases hn : (Sol m).Nonempty
  case neg =>
    refine ⟨0, ?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    change (Sol m).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := hn
  let w : Sol m := ⟨z,hz⟩
  have hp := primes w
  refine ⟨(P m).card, count (by omega) hmod w, by omega, by omega, by omega, by omega, ?_⟩
  have base {c : ℕ} (hc193 : c ≤ 193) (T : Finset ℕ) (hT : ∀ p ∈ T, p ≤ c)
      (hx : ∀ p : Fin c, p.val.Prime → p.val % 4 = 1 → p.val ∈ T)
      (hc : 0 < c) (hk : T.card ≤ (P m).card) :=
    product_bound T (show 0 < m by omega) hT (fun p h hlt =>
      hx ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2) (hp p h (by omega))) hc hk
  refine ⟨?_,?_,?_⟩
  · intro hk
    have h : 1185665 * 41^((P m).card-5) ≤ m :=
      base (c:=41) (by decide) {5,13,17,29,37} (by decide) (by decide +kernel) (by decide) hk
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  · intro hk
    have h : 48612265 * 53^((P m).card-6) ≤ m :=
      base (c:=53) (by decide) {5,13,17,29,37,41} (by decide) (by decide +kernel) (by decide) hk
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  · intro hk
    have h : 2576450045 * 61^((P m).card-7) ≤ m :=
      base (c:=61) (by decide) {5,13,17,29,37,41,53} (by decide) (by decide +kernel) (by decide) hk
    exact h

end Binary812

/- Primitive binary directions via half-plane and one sign per odd prime divisor.
   The residue tests below use only the primes below 193 needed for the cutoff.
   agent_computational, A096017. -/
namespace Binary12
open Finset
private def Sol (m : ℕ) : Set (ℤ × ℤ) :=
  {z | 2 * z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧ Nat.gcd z.1.natAbs z.2.natAbs = 1}

private def P (m : ℕ) := m.primeFactors.erase 2

private theorem oriented {m : ℕ} (z : Sol m) :
    ∃ t : ℤ, (m : ℤ) ∣ t * z.val.1 - z.val.2 ∧ (m : ℤ) ∣ t^2 + 2 := by
  obtain ⟨⟨x,y⟩, hn,hg⟩ := z
  change 2 * x ^ 2 + y ^ 2 = (m : ℤ) at hn
  change Nat.gcd x.natAbs y.natAbs = 1 at hg
  have hc : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨u*y-2*v*x, ⟨-v, ?_⟩, ⟨u^2+2*v^2, ?_⟩⟩
  · change (u*y-2*v*x)*x-y = (m:ℤ)* -v
    rw [← hn]
    linear_combination y * huv
  · rw [← hn]
    linear_combination -2*(u*x+v*y+1) * huv

private theorem dvd_by {d a b : ℤ} (h : d ∣ a) (he : b=a) : d ∣ b := he.symm ▸ h

private theorem prime_mul {p : ℕ} (hp : p.Prime) {x y : ℤ} :
    (p : ℤ) ∣ x*y → (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  simp only [Int.natCast_dvd,Int.natAbs_mul]
  exact hp.dvd_mul.mp

private theorem sign_or {m p : ℕ} {a b : ℤ} (hp : p.Prime) (hd : p ∣ m)
    (ha : (m:ℤ) ∣ a^2+2) (hb : (m:ℤ) ∣ b^2+2) :
    (p:ℤ) ∣ a-b ∨ (p:ℤ) ∣ a+b := by
  apply prime_mul hp
  apply dvd_trans (Int.natCast_dvd_natCast.mpr hd)
  convert dvd_sub ha hb using 2
  ring

private theorem same_sign {m : ℕ} (hmod : ¬ 4 ∣ m)
    {a b : ℤ} (ha : (m:ℤ) ∣ a^2+2) (hb : (m:ℤ) ∣ b^2+2)
    (hs : ∀ p ∈ P m, (p:ℤ) ∣ a-b) : (m:ℤ) ∣ a-b := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k=0
  · simp [hk]
  have hd : p ∣ m := dvd_trans (dvd_pow_self p hk) hpk
  by_cases h2 : p=2
  · subst p
    have hk1 : k=1 := by
      by_contra he
      have h4 : 4 ∣ m := dvd_trans (pow_dvd_pow 2 (show 2 ≤ k by omega)) hpk
      omega
    rw [hk1,pow_one,← Int.natCast_dvd]
    rcases sign_or hp hd ha hb with h|h
    · exact h
    · norm_num at h ⊢
      omega
  have hm : m ≠ 0 := by omega
  have hdiff := hs p (mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩⟩)
  have hn : ¬ p ∣ (a+b).natAbs := by
    intro h
    have hpa : (p:ℤ) ∣ 2*a := by
      exact dvd_by (dvd_add (Int.natCast_dvd.mpr h) hdiff) (by ring)
    have h1 : (p:ℤ) ∣ a := by
      rcases prime_mul hp hpa with hh|hh
      · have : p ∣ 2 := by exact_mod_cast hh
        have := Nat.le_of_dvd (by decide : 0<2) this
        have := hp.two_le
        omega
      exact hh
    have he : (p:ℤ) ∣ (2:ℤ) := by
      simpa using dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr hd) ha)
        (dvd_trans h1 (dvd_pow_self a (by decide : 2 ≠ 0)))
    have : p ∣ 2 := by exact_mod_cast he
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    have := hp.two_le
    omega
  apply (hp.coprime_pow_of_not_dvd hn).symm.dvd_of_dvd_mul_right
  rw [← Int.natAbs_mul,← Int.natCast_dvd]
  apply dvd_trans (Int.natCast_dvd_natCast.mpr hpk)
  convert dvd_sub ha hb using 2
  ring

private theorem rigid {m : ℕ} (hm : 1 < m) {x y u v : ℤ}
    (hx : 2*x^2+y^2=(m:ℤ)) (hu : 2*u^2+v^2=(m:ℤ))
    (hxy : x.natAbs.gcd y.natAbs = 1) (huv : u.natAbs.gcd v.natAbs = 1)
    (hs : 0 ≤ x ↔ 0 ≤ u)
    (hd : (m:ℤ) ∣ x*v-y*u) : x=u ∧ y=v := by
  have first {a b : ℤ} (h : 2*a^2+b^2=(m:ℤ)) (hg : a.natAbs.gcd b.natAbs=1) : a ≠ 0 := by
    rintro rfl
    simp at hg
    rw [← Int.natAbs_sq b,hg] at h
    norm_num at h
    omega
  have hxp := first hx hxy
  have hup := first hu huv

  have H : (2*x*u+y*v)^2+2*(x*v-y*u)^2=(m:ℤ)^2 := by
    calc
      _ = (2*x^2+y^2)*(2*u^2+v^2) := by ring
      _ = _ := by rw [hx,hu,sq (m:ℤ)]
  have he : x*v-y*u=0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    have hlt : (x*v-y*u)^2 < (m:ℤ)^2 := by
      have hm' : (0:ℤ) < m := by omega
      nlinarith only [H,sq_pos_of_pos hm',sq_nonneg (2*x*u+y*v)]
    rw [← Int.natAbs_sq (x*v-y*u),← Int.natAbs_sq (m:ℤ)] at hlt
    exact_mod_cast (show ((x*v-y*u).natAbs:ℤ) < ((m:ℤ).natAbs:ℤ) by
      nlinarith only [hlt,Int.natCast_nonneg (m:ℤ).natAbs,Int.natCast_nonneg (x*v-y*u).natAbs])
  rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h|h
  · constructor
    · nlinarith only [hx,hu,h,sq_nonneg (y-v)]
    · nlinarith only [hx,hu,h,sq_nonneg (x-u)]
  · have hx' : x = -u := by nlinarith only [hx,hu,h,sq_nonneg (y+v)]
    omega

private theorem count {m : ℕ} (hm : 1 < m) (hmod : ¬ 4 ∣ m)
    (w : Sol m) : (Sol m).ncard ≤ 2 * 2^(P m).card := by
  classical
  choose t ht hr using (fun z : Sol m => oriented z)
  let code (z : Sol m) : Bool × (↥(P m) → Bool) :=
    (decide (0 ≤ z.val.1),fun p => decide ((p.val:ℤ) ∣ t z - t w))
  have hi : Function.Injective code := by
    intro z z' e
    have es := congrArg Prod.fst e
    simp only [code,decide_eq_decide] at es
    have hd : (m:ℤ) ∣ t z-t z' := by
      apply same_sign hmod (hr z) (hr z')
      intro p hp
      have eq := congrFun (congrArg Prod.snd e) ⟨p,hp⟩
      simp only [code,decide_eq_decide] at eq
      obtain ⟨_,hpm⟩ := mem_erase.mp hp
      have hor := fun {a b : ℤ} => @sign_or m p a b (Nat.prime_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpm)
      by_cases h : (p:ℤ) ∣ t z - t w
      · exact dvd_by (dvd_sub h (eq.mp h)) (by ring)
      · exact dvd_by (dvd_sub ((hor (hr z) (hr w)).resolve_left h)
          ((hor (hr z') (hr w)).resolve_left (mt eq.mpr h))) (by ring)
    apply Subtype.ext
    apply Prod.ext
    all_goals
      have hh : (m:ℤ) ∣ z.val.1*z'.val.2-z.val.2*z'.val.1 := by
        exact dvd_by (dvd_sub (dvd_sub (dvd_mul_of_dvd_left (ht z) z'.val.1)
          (dvd_mul_of_dvd_left (ht z') z.val.1)) (dvd_mul_of_dvd_left hd (z.val.1*z'.val.1))) (by ring)
      have h := rigid hm z.property.1 z'.property.1 z.property.2 z'.property.2 es hh
    · exact h.1
    · exact h.2
  have h := Nat.card_le_card_of_injective code hi
  rw [Nat.card_prod,Nat.card_fun] at h
  change Nat.card (Sol m) ≤ _
  rw [Nat.card_eq_fintype_card (α := Bool),Nat.card_eq_fintype_card (α := ↥(P m))] at h
  simpa using h
set_option maxHeartbeats 6000000 in
private theorem primes {m : ℕ} (z : Sol m) : ∀ p ∈ P m, p < 193 → (p % 8 = 1 ∨ p % 8 = 3) := by
  obtain ⟨t,_,ht⟩ := oriented z
  have test : ∀ i : Fin 193, i.val.Prime → i.val ≠ 2 →
      ∀ j : Fin 193, i.val ∣ j.val ^ 2 + 2 → (i.val % 8 = 1 ∨ i.val % 8 = 3) := by decide +kernel
  intro p h hlt
  obtain ⟨h2,hp⟩ := mem_erase.mp h
  have pp := Nat.prime_of_mem_primeFactors hp
  have hd := dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)) ht
  have hnp : (0:ℤ)<p := by exact_mod_cast pp.pos
  let x := t % (p:ℤ)
  have h1 : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have h2' : x < p := Int.emod_lt_of_pos _ hnp
  have hx : (p:ℤ) ∣ x ^ 2 + 2 := by
    have hxt : (p:ℤ) ∣ t-x := ⟨t / (p:ℤ),by dsimp [x]; linarith only [Int.emod_add_mul_ediv t (p:ℤ)]⟩
    exact dvd_by (dvd_sub hd (dvd_mul_of_dvd_left hxt (t+x))) (by ring)
  exact test ⟨p,hlt⟩ pp h2 ⟨x.toNat,by omega⟩ (by
    change p ∣ x.toNat^2+2
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rwa [Int.toNat_of_nonneg h1])

set_option maxHeartbeats 6000000 in
theorem bound {m : ℕ} (hm : 147456 < m) (hmod : ¬ 4 ∣ m) :
    ∃ k : ℕ, ({z : ℤ × ℤ | 2 * z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard ≤ 2 * 2^k ∧
      (6 ≤ k → 18791817 ≤ m) ∧
      (7 ≤ k → 1108717203 ≤ m) ∧
      (8 ≤ k → 74284052601 * 67^(k-8) ≤ m) := by
  by_cases hn : (Sol m).Nonempty
  case neg =>
    refine ⟨0, ?_, by omega, by omega, by omega⟩
    change (Sol m).ncard ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := hn
  let w : Sol m := ⟨z,hz⟩
  have hp := primes w
  refine ⟨(P m).card, count (by omega) hmod w, ?_⟩
  have base {c : ℕ} (hc193 : c ≤ 193) (T : Finset ℕ) (hT : ∀ p ∈ T, p ≤ c)
      (hx : ∀ p : Fin c, p.val.Prime → (p.val % 8 = 1 ∨ p.val % 8 = 3) → p.val ∈ T)
      (hc : 0 < c) (hk : T.card ≤ (P m).card) :=
    Binary812.product_bound T (show 0 < m by omega) hT (fun p h hlt =>
      hx ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2) (hp p h (by omega))) hc hk
  refine ⟨?_,?_,?_⟩
  · intro hk
    have h : 18791817 * 59^((P m).card-6) ≤ m :=
      base (c:=59) (by decide) {3,11,17,19,41,43} (by decide) (by decide +kernel) (by decide) hk
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  · intro hk
    have h : 1108717203 * 67^((P m).card-7) ≤ m :=
      base (c:=67) (by decide) {3,11,17,19,41,43,59} (by decide) (by decide +kernel) (by decide) hk
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  · intro hk
    have h : 74284052601 * 67^((P m).card-8) ≤ m :=
      base (c:=67) (by decide) {3,11,17,19,41,43,59,67} (by decide) (by decide +kernel) (by decide) hk
    exact h

set_option maxHeartbeats 6000000 in
theorem bound_both {m : ℕ} (hm : 147456 < m) (hmod : m % 4 = 1 ∨ m % 4 = 2)
    (ha : 0 < ({z : ℤ × ℤ | z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard)
    (hb : 0 < ({z : ℤ × ℤ | 2 * z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard) :
    ∃ k : ℕ, ({z : ℤ × ℤ | z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard ≤ 4 * 2^k ∧
      ({z : ℤ × ℤ | 2 * z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard ≤ 2 * 2^k ∧
      (4 ≤ k → 4528409 ≤ m) ∧
      (6 ≤ k → 49635891049 ≤ m) ∧
      (7 ≤ k → 6800117073713 * 193^(k-7) ≤ m) := by
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero ha.ne'
  obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero hb.ne'
  let u : Binary812.Sol m := ⟨x,hx⟩
  let v : Sol m := ⟨y,hy⟩
  refine ⟨(P m).card, Binary812.count (by omega) hmod u, count (by omega) (by omega) v, ?_⟩
  have hp : ∀ p ∈ P m, p < 193 → p % 8 = 1 := by
    intro p h hl
    have := Binary812.primes u p h hl
    have := primes v p h hl
    omega
  have base {c : ℕ} (hc193 : c ≤ 193) (T : Finset ℕ) (hT : ∀ p ∈ T, p ≤ c)
      (hx : ∀ p : Fin c, p.val.Prime → p.val % 8 = 1 → p.val ∈ T)
      (hc : 0 < c) (hk : T.card ≤ (P m).card) :=
    Binary812.product_bound T (show 0 < m by omega) hT (fun p h hlt =>
      hx ⟨p,hlt⟩ (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2) (hp p h (by omega))) hc hk
  refine ⟨?_,?_,?_⟩
  · intro hk
    have h : 4528409 * 97^((P m).card-4) ≤ m :=
      base (c:=97) (by decide) {17,41,73,89} (by decide) (by decide +kernel) (by decide) hk
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  · intro hk
    have h : 49635891049 * 137^((P m).card-6) ≤ m :=
      base (c:=137) (by decide) {17,41,73,89,97,113} (by decide) (by decide +kernel) (by decide) hk
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) h
  · intro hk
    have h : 6800117073713 * 193^((P m).card-7) ≤ m :=
      base (c:=193) (by decide) {17,41,73,89,97,113,137} (by decide) (by decide +kernel) (by decide) hk
    exact h

end Binary12

/- The two binary contributions can be bounded with a single exponent.
When both occur, all odd prime factors below 193 lie in the same class
modulo eight. Their larger product pays for one additional bit. -/
namespace Binary12

theorem bound_sum {m : ℕ} (hm : 147456 < m) (hmod : m % 4 = 1 ∨ m % 4 = 2) :
    ∃ k : ℕ, 3 * ({z : ℤ × ℤ | z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard +
      6 * ({z : ℤ × ℤ | 2 * z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧
      Nat.gcd z.1.natAbs z.2.natAbs = 1} : Set (ℤ × ℤ)).ncard ≤ 12 * 2^k ∧
      (6 ≤ k → 4502884 < m) ∧ (7 ≤ k → 1108717203 ≤ m) ∧
      (8 ≤ k → 74284052601 * 61^(k-8) ≤ m) := by
  let a := (Binary812.Sol m).ncard
  let b := (Sol m).ncard
  change ∃ k : ℕ, 3*a + 6*b ≤ 12*2^k ∧ _ 
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · obtain ⟨k,ca,cb,h4,h6,h7⟩ := bound_both hm hmod ha hb
      change a ≤ 4 * 2^k at ca
      change b ≤ 2 * 2^k at cb
      refine ⟨k+1, by rw [pow_succ]; omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := h4 (by omega)
        omega
      · have := h6 (by omega)
        omega
      · rw [show k+1-8 = k-7 by omega]
        exact le_trans (Nat.mul_le_mul (by decide : 74284052601 ≤ 6800117073713)
          (Nat.pow_le_pow_left (by decide : 61 ≤ 193) _)) (h7 (by omega))
    · obtain ⟨k,ca,_,_,_,_,_,h6,h7⟩ := Binary812.bound hm hmod
      change a ≤ 4 * 2^k at ca
      refine ⟨k,by omega,fun h => ?_,fun h => ?_,fun h => ?_⟩
      · have := h6 h
        omega
      · exact le_trans (by decide : 1108717203 ≤ 2576450045)
          ((Nat.le_mul_of_pos_right _ (by positivity)).trans (h7 h))
      · have hl := h7 (by omega)
        rw [show k-7 = (k-8)+1 by omega, pow_succ', ← mul_assoc] at hl
        exact le_trans (Nat.mul_le_mul_right _ (by decide : 74284052601 ≤ 2576450045*61)) hl
  · obtain ⟨k,cb,h6,h7,h8⟩ := bound hm (by omega)
    change b ≤ 2 * 2^k at cb
    refine ⟨k,by omega,fun h => ?_,h7,fun h => ?_⟩
    · have := h6 h
      omega
    · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 61 ≤ 67) _)) (h8 h)

end Binary12

namespace SignedDistinct096

open Finset

def signedRepsSet (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1}

def binaryRepsSet (m : ℕ) : Set (ℤ × ℤ) :=
  {z | z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧ Nat.gcd z.1.natAbs z.2.natAbs = 1}

def binary12RepsSet (m : ℕ) : Set (ℤ × ℤ) :=
  {z | 2 * z.1 ^ 2 + z.2 ^ 2 = (m : ℤ) ∧ Nat.gcd z.1.natAbs z.2.natAbs = 1}

private def distinctFinset (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m)

private lemma distinctFinset_card (m : ℕ) :
    (distinctFinset m).card = OMA.S_oeis_a096017.partitions3 m := rfl

private def sort3 (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

private def perms6 (u v w : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(u, v, w), (u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)}

private def sign8 (p : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ × ℤ) :=
  {((p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)),
   ((p.1 : ℤ), (p.2.1 : ℤ), -(p.2.2 : ℤ)),
   ((p.1 : ℤ), -(p.2.1 : ℤ), (p.2.2 : ℤ)),
   ((p.1 : ℤ), -(p.2.1 : ℤ), -(p.2.2 : ℤ)),
   (-(p.1 : ℤ), (p.2.1 : ℤ), (p.2.2 : ℤ)),
   (-(p.1 : ℤ), (p.2.1 : ℤ), -(p.2.2 : ℤ)),
   (-(p.1 : ℤ), -(p.2.1 : ℤ), (p.2.2 : ℤ)),
   (-(p.1 : ℤ), -(p.2.1 : ℤ), -(p.2.2 : ℤ))}

private def orbit48 (t : ℕ × ℕ × ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (perms6 t.1 t.2.1 t.2.2).biUnion sign8

private lemma card_perms6_le (u v w : ℕ) : (perms6 u v w).card ≤ 6 := by
  unfold perms6
  have h1 := Finset.card_insert_le (u, v, w) {(u, w, v), (v, u, w), (v, w, u), (w, u, v), (w, v, u)}
  have h2 := Finset.card_insert_le (u, w, v) {(v, u, w), (v, w, u), (w, u, v), (w, v, u)}
  have h3 := Finset.card_insert_le (v, u, w) {(v, w, u), (w, u, v), (w, v, u)}
  have h4 := Finset.card_insert_le (v, w, u) {(w, u, v), (w, v, u)}
  have h5 := Finset.card_insert_le (w, u, v) {(w, v, u)}
  simp only [Finset.card_singleton] at h5
  omega

private lemma card_sign8_le (p : ℕ × ℕ × ℕ) : (sign8 p).card ≤ 8 := by
  unfold sign8
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

private lemma card_orbit48_le (t : ℕ × ℕ × ℕ) : (orbit48 t).card ≤ 48 := by
  unfold orbit48
  calc ((perms6 t.1 t.2.1 t.2.2).biUnion sign8).card
      ≤ ∑ p ∈ perms6 t.1 t.2.1 t.2.2, (sign8 p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ perms6 t.1 t.2.1 t.2.2, 8 := Finset.sum_le_sum fun p _ => card_sign8_le p
    _ = (perms6 t.1 t.2.1 t.2.2).card * 8 := by simp
    _ ≤ 6 * 8 := Nat.mul_le_mul_right 8 (card_perms6_le t.1 t.2.1 t.2.2)
    _ = 48 := by decide

private lemma mem_sign8_natAbs (x y z : ℤ) :
    (x, y, z) ∈ sign8 (x.natAbs, y.natAbs, z.natAbs) := by
  unfold sign8
  have hx := Int.natAbs_eq x
  have hy := Int.natAbs_eq y
  have hz := Int.natAbs_eq z
  generalize x.natAbs = a at hx ⊢
  generalize y.natAbs = b at hy ⊢
  generalize z.natAbs = c at hz ⊢
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    rcases hz with hz | hz <;> simp [hx, hy, hz]

private lemma mem_perms6_sort3 (a b c : ℕ) :
    (a, b, c) ∈ perms6 (sort3 a b c).1 (sort3 a b c).2.1 (sort3 a b c).2.2 := by
  unfold sort3 perms6
  split_ifs <;> simp

private lemma sort3_mem_distinctFinset {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = m) : sort3 a b c ∈ distinctFinset m := by
  have ham : a ≤ m := by nlinarith
  have hbm : b ≤ m := by nlinarith
  have hcm : c ≤ m := by nlinarith
  unfold distinctFinset sort3
  split_ifs <;> simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] <;>
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      by omega, by omega, by linarith⟩

private lemma binaryRepsSet_finite (m : ℕ) : (binaryRepsSet m).Finite := by
  apply ((Set.finite_Icc (-(m : ℤ)) (m : ℤ)).prod (Set.finite_Icc (-(m : ℤ)) (m : ℤ))).subset
  rintro ⟨x, y⟩ ⟨hxy, _⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  have hx : x ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg y]
  have hy : y ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg x]
  constructor <;> constructor <;> nlinarith

private lemma binary12RepsSet_finite (m : ℕ) : (binary12RepsSet m).Finite := by
  apply ((Set.finite_Icc (-(m : ℤ)) (m : ℤ)).prod (Set.finite_Icc (-(m : ℤ)) (m : ℤ))).subset
  rintro ⟨a, c⟩ ⟨hac, _⟩
  simp only [Set.mem_prod, Set.mem_Icc]
  have ha : a ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : c ^ 2 ≤ (m : ℤ) := by nlinarith [sq_nonneg a]
  constructor <;> constructor <;> nlinarith

theorem signed_le_distinct_add_binaries (m : ℕ) :
    (signedRepsSet m).ncard ≤
      48 * OMA.S_oeis_a096017.partitions3 m +
      3 * (binaryRepsSet m).ncard +
      6 * (binary12RepsSet m).ncard := by
  let P : Finset (ℤ × ℤ × ℤ) := (distinctFinset m).biUnion orbit48
  let B : Set (ℤ × ℤ) := binaryRepsSet m
  let B12 : Set (ℤ × ℤ) := binary12RepsSet m
  let z1 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (0, p.1, p.2)
  let z2 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, 0, p.2)
  let z3 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, p.2, 0)
  let e1 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, p.1, p.2)
  let e2 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, -p.1, p.2)
  let e3 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, p.2, p.1)
  let e4 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.1, p.2, -p.1)
  let e5 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.2, p.1, p.1)
  let e6 : ℤ × ℤ → ℤ × ℤ × ℤ := fun p => (p.2, p.1, -p.1)
  let UZ : Set (ℤ × ℤ × ℤ) := z1 '' B ∪ (z2 '' B ∪ z3 '' B)
  let UE : Set (ℤ × ℤ × ℤ) :=
    e1 '' B12 ∪ (e2 '' B12 ∪ (e3 '' B12 ∪ (e4 '' B12 ∪ (e5 '' B12 ∪ e6 '' B12))))
  have hsub : signedRepsSet m ⊆ (P : Set (ℤ × ℤ × ℤ)) ∪ (UZ ∪ UE) := by
    rintro ⟨x, y, z⟩ ⟨hsum, hgcd⟩
    by_cases hx : x = 0
    · right; left; left; refine ⟨(y, z), ⟨?_, ?_⟩, by simp [z1, hx]⟩
      · subst hx; simpa using hsum
      · subst hx; simpa [Nat.gcd_zero_left] using hgcd
    · by_cases hy : y = 0
      · right; left; right; left; refine ⟨(x, z), ⟨?_, ?_⟩, by simp [z2, hy]⟩
        · subst hy; simpa using hsum
        · subst hy; simpa [Nat.gcd_zero_left] using hgcd
      · by_cases hz : z = 0
        · right; left; right; right; refine ⟨(x, y), ⟨?_, ?_⟩, by simp [z3, hz]⟩
          · subst hz; simpa using hsum
          · subst hz; simpa [Nat.gcd_zero_right] using hgcd
        · by_cases hxy : x.natAbs = y.natAbs
          · right; right
            have hgcd2 : Nat.gcd x.natAbs z.natAbs = 1 := by
              rw [hxy] at hgcd
              have h1 : Nat.gcd y.natAbs (Nat.gcd y.natAbs z.natAbs) = Nat.gcd y.natAbs z.natAbs := by
                rw [← Nat.gcd_assoc, Nat.gcd_self]
              rw [h1] at hgcd
              rwa [hxy]
            rcases Int.natAbs_eq_natAbs_iff.mp hxy with h | h
            · left; refine ⟨(x, z), ⟨?_, hgcd2⟩, by simp [e1, h]⟩
              dsimp only at hsum ⊢; rw [h] at hsum ⊢; linarith
            · right; left; refine ⟨(x, z), ⟨?_, hgcd2⟩, by simp [e2, h]⟩
              dsimp only at hsum ⊢; rw [h, neg_sq] at hsum ⊢; linarith
          · by_cases hxz : x.natAbs = z.natAbs
            · right; right
              have hgcd2 : Nat.gcd x.natAbs y.natAbs = 1 := by
                rw [hxz, Nat.gcd_comm y.natAbs z.natAbs, ← Nat.gcd_assoc, Nat.gcd_self] at hgcd
                rwa [hxz]
              rcases Int.natAbs_eq_natAbs_iff.mp hxz with h | h
              · right; right; left; refine ⟨(x, y), ⟨?_, hgcd2⟩, by simp [e3, h]⟩
                dsimp only at hsum ⊢; rw [h] at hsum ⊢; linarith
              · right; right; right; left; refine ⟨(x, y), ⟨?_, hgcd2⟩, by simp [e4, h]⟩
                dsimp only at hsum ⊢; rw [h, neg_sq] at hsum ⊢; linarith
            · by_cases hyz : y.natAbs = z.natAbs
              · right; right
                have hgcd2 : Nat.gcd y.natAbs x.natAbs = 1 := by
                  rw [hyz, Nat.gcd_self, Nat.gcd_comm] at hgcd
                  rwa [hyz]
                rcases Int.natAbs_eq_natAbs_iff.mp hyz with h | h
                · right; right; right; right; left; refine ⟨(y, x), ⟨?_, hgcd2⟩, by simp [e5, h]⟩
                  dsimp only at hsum ⊢; rw [h] at hsum ⊢; linarith
                · right; right; right; right; right; refine ⟨(y, x), ⟨?_, hgcd2⟩, by simp [e6, h]⟩
                  dsimp only at hsum ⊢; rw [h, neg_sq] at hsum ⊢; linarith
              · left
                rw [Finset.mem_coe]
                refine Finset.mem_biUnion.mpr ⟨sort3 x.natAbs y.natAbs z.natAbs, ?_, ?_⟩
                · have hnat : x.natAbs ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = m := by
                    zify; simpa [Int.natAbs_sq] using hsum
                  exact sort3_mem_distinctFinset (Int.natAbs_pos.mpr hx) (Int.natAbs_pos.mpr hy)
                    (Int.natAbs_pos.mpr hz) hxy hxz hyz hnat
                · exact Finset.mem_biUnion.mpr
                    ⟨(x.natAbs, y.natAbs, z.natAbs), mem_perms6_sort3 _ _ _, mem_sign8_natAbs x y z⟩
  have hBf : B.Finite := binaryRepsSet_finite m
  have hB12f : B12.Finite := binary12RepsSet_finite m
  have hUZf : UZ.Finite := (hBf.image z1).union ((hBf.image z2).union (hBf.image z3))
  have hUEf : UE.Finite :=
    (hB12f.image e1).union ((hB12f.image e2).union ((hB12f.image e3).union
      ((hB12f.image e4).union ((hB12f.image e5).union (hB12f.image e6)))))
  have h1 := Set.ncard_le_ncard hsub ((Finset.finite_toSet P).union (hUZf.union hUEf))
  have h2 := Set.ncard_union_le (P : Set (ℤ × ℤ × ℤ)) (UZ ∪ UE)
  have h3 := Set.ncard_union_le UZ UE
  have hUZ : UZ.ncard ≤ 3 * (binaryRepsSet m).ncard := by
    have a1 := Set.ncard_union_le (z1 '' B) (z2 '' B ∪ z3 '' B)
    have a2 := Set.ncard_union_le (z2 '' B) (z3 '' B)
    have b1 := Set.ncard_image_le (f := z1) hBf
    have b2 := Set.ncard_image_le (f := z2) hBf
    have b3 := Set.ncard_image_le (f := z3) hBf
    change UZ.ncard ≤ _ at a1
    change UZ.ncard ≤ 3 * B.ncard
    omega
  have hUE : UE.ncard ≤ 6 * (binary12RepsSet m).ncard := by
    have a1 := Set.ncard_union_le (e1 '' B12) (e2 '' B12 ∪ (e3 '' B12 ∪ (e4 '' B12 ∪ (e5 '' B12 ∪ e6 '' B12))))
    have a2 := Set.ncard_union_le (e2 '' B12) (e3 '' B12 ∪ (e4 '' B12 ∪ (e5 '' B12 ∪ e6 '' B12)))
    have a3 := Set.ncard_union_le (e3 '' B12) (e4 '' B12 ∪ (e5 '' B12 ∪ e6 '' B12))
    have a4 := Set.ncard_union_le (e4 '' B12) (e5 '' B12 ∪ e6 '' B12)
    have a5 := Set.ncard_union_le (e5 '' B12) (e6 '' B12)
    have b1 := Set.ncard_image_le (f := e1) hB12f
    have b2 := Set.ncard_image_le (f := e2) hB12f
    have b3 := Set.ncard_image_le (f := e3) hB12f
    have b4 := Set.ncard_image_le (f := e4) hB12f
    have b5 := Set.ncard_image_le (f := e5) hB12f
    have b6 := Set.ncard_image_le (f := e6) hB12f
    change UE.ncard ≤ _ at a1
    change UE.ncard ≤ 6 * B12.ncard
    omega
  have hPcard : (P : Set (ℤ × ℤ × ℤ)).ncard ≤ 48 * OMA.S_oeis_a096017.partitions3 m := by
    rw [Set.ncard_coe_finset, ← distinctFinset_card]
    calc P.card ≤ ∑ t ∈ distinctFinset m, (orbit48 t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ distinctFinset m, 48 := Finset.sum_le_sum fun t _ => card_orbit48_le t
      _ = (distinctFinset m).card * 48 := by simp
      _ = 48 * (distinctFinset m).card := Nat.mul_comm _ _
  omega

theorem signed_le_distinct_of_mod8_3 {m : ℕ} (hm : m % 8 = 3) :
    (signedRepsSet m).ncard ≤
      48 * OMA.S_oeis_a096017.partitions3 m + 6 * (binary12RepsSet m).ncard := by
  have hempty : binaryRepsSet m = ∅ := by
    ext ⟨x, y⟩
    simp only [binaryRepsSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hxy, _⟩
    have hnat : x.natAbs ^ 2 + y.natAbs ^ 2 = m := by
      zify; simpa [Int.natAbs_sq] using hxy
    have hmod : ((x.natAbs % 8) ^ 2 + (y.natAbs % 8) ^ 2) % 8 = 3 := by
      have h1 := ((Nat.mod_modEq x.natAbs 8).pow 2).add ((Nat.mod_modEq y.natAbs 8).pow 2)
      rw [Nat.ModEq, hnat, hm] at h1
      exact h1
    have htab : ∀ a b : Fin 8, (a.val ^ 2 + b.val ^ 2) % 8 ≠ 3 := by decide
    exact htab ⟨x.natAbs % 8, Nat.mod_lt _ (by decide)⟩ ⟨y.natAbs % 8, Nat.mod_lt _ (by decide)⟩ hmod
  have h := signed_le_distinct_add_binaries m
  rw [hempty, Set.ncard_empty] at h
  omega

end SignedDistinct096

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)].

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/


namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith
def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0
open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0
end A004432Spacing
section
open QuadraticAlgebra
namespace A004432Det
def cq (q : ℕ) : ℕ := q / 4
abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0
abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0
def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r
instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h
noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p
open Classical in
noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p
noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2
def Sof (R : ℕ) : ℕ := R / 12
def Jof (R : ℕ) : ℕ := (R + 47) / 48
noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊
noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊
abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)
abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)
abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)
noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩
noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)
noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det
noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)
end A004432Det
end
section
open Real
namespace A004432Det
structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q
def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2
def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x
def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3
def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0
def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R
def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)
end A004432Det
end
section
open QuadraticAlgebra Polynomial
namespace A004432Det
variable {c p : ℕ}
def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl
@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl
abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp
abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]
instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p
omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp
abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]
abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega
abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]
  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h
abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp
end field
abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]
end A004432Det
end
section
namespace A004432Det
open Matrix Module
abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩
end A004432Det
end
section
namespace A004432Det
open Polynomial
abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G
abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega
abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]
abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)
abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega
abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key
abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith
abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring
abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le
abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith
abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)
abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)
end A004432Det
end
section
open QuadraticAlgebra
namespace A004432Det
abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]
abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩
end A004432Det
end
section
open Matrix Equiv Finset
namespace A004432Det.Size
abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]
end A004432Det.Size
end
section
open QuadraticAlgebra
namespace A004432Det.Size
noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩
abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]
noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩
abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]
abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs
abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]
abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end A004432Det.Size
end
section
open QuadraticAlgebra Finset
namespace A004432Det.Size
abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega
abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith
noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)
abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]
abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith
abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith
abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring
abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]
abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith
abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R
abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this
abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h
abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']
abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num
abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith
abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)
end A004432Det.Size
end
section
open Matrix
namespace A004432Det.Divisibility
abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _
abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]
abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
end A004432Det.Divisibility
end
section
open Polynomial QuadraticAlgebra Finset
namespace A004432Det.Divisibility
section poly
variable {K : Type*} [CommRing K]
abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]
abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))
abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring
abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring
end poly
def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)
abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0
abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]
abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega
variable (q R : ℕ)
noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]
abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega
abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]
abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _
end A004432Det.Divisibility
end
section
open Finset
namespace A004432Det.Divisibility
abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring
abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _
abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith
abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith
end A004432Det.Divisibility
end
section
namespace A004432Det.Primes
open Real
abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]
abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end A004432Det.Primes
end
section
namespace A004432Det.Primes
open Real Finset
noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10
abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]
abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith
  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith
abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith
abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring
abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h
abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h
end A004432Det.Primes
end
section
open Finset Real
namespace A004432Det.Divisibility
abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]
variable (q R : ℕ)
abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH
  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum
  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith
end A004432Det.Divisibility
namespace A004432Det
abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2
end A004432Det
end
section
namespace A004432Det.Primes
open Nat hiding log
open Real Finset
abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring
abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl
abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith
abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this
abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m
  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega
abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]
abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)
end A004432Det.Primes
end
section
namespace A004432Det.Primes
abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)
abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩
abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩
end A004432Det.Primes
end
namespace A004432Det
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)
end A004432Det
namespace A004432DetComparison
open Real
private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]
abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]
end A004432DetComparison
namespace A004432PrimeMass
open Classical Finset Real
def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r
def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0
noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p
noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p
open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p
open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0
noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p
private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)
abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩
private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)
abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)
abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p
abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]
abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith
end A004432PrimeMass
namespace A004432PrimeMass
open Finset Real A004432DetComparison
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr
end A004432PrimeMass

namespace A096017DetBridge

open Finset Real A004432DetComparison A004432PrimeMass

private theorem determinant_errors_small {R S I : ℝ} (hR : 1000000 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 20 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 1000 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ R)] : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 20 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

private theorem log_le_pow2 {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Real.log p ≤ (k : ℝ) * Real.log 2 + p / (2 : ℝ) ^ k - 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp h2k)
  rw [Real.log_div hp.ne' h2k.ne', Real.log_pow] at h1
  linarith

private theorem log_ge_pow2 {p : ℝ} (hp : 0 < p) (k : ℕ) :
    (k : ℝ) * Real.log 2 + 1 - (2 : ℝ) ^ k / p ≤ Real.log p := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos h2k hp)
  rw [Real.log_div h2k.ne' hp.ne', Real.log_pow] at h1
  linarith

private theorem log_ge_of_nat (N k num den : ℕ) (hN : 0 < N) (hden : 0 < den)
    (hcheck : num * (10000000000 * N) + den * (10000000000 * 2 ^ k) ≤
      den * (k * 6931471803 + 10000000000) * N) :
    (num : ℝ) / (den : ℝ) ≤ Real.log (N : ℝ) := by
  have h2lo : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h := log_ge_pow2 hNR k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcheckR : (num : ℝ) * (10000000000 * (N : ℝ)) + (den : ℝ) * (10000000000 * (2 : ℝ) ^ k) ≤
      (den : ℝ) * ((k : ℝ) * 6931471803 + 10000000000) * (N : ℝ) := by
    exact_mod_cast hcheck
  have hrat : (num : ℝ) / (den : ℝ) ≤ (k : ℝ) * ((6931471803 : ℝ) / 10000000000) + 1 - (2 : ℝ) ^ k / (N : ℝ) := by
    rw [show (k : ℝ) * ((6931471803 : ℝ) / 10000000000) + 1 - (2 : ℝ) ^ k / (N : ℝ) =
        (((k : ℝ) * 6931471803 + 10000000000) * (N : ℝ) - 10000000000 * (2 : ℝ) ^ k) / (10000000000 * (N : ℝ)) by
      field_simp]
    rw [div_le_div_iff₀ hdenR (by positivity)]
    linarith
  have hmul : (k : ℝ) * ((6931471803 : ℝ) / 10000000000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2lo.le hk0
  linarith

private theorem log_le_of_nat (N k num den : ℕ) (hN : 0 < N) (hden : 0 < den)
    (hcheck : den * (k * 6931471808 * 2 ^ k + 10000000000 * N) ≤
      (num + den) * (10000000000 * 2 ^ k)) :
    Real.log (N : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have h2hi : Real.log 2 < (6931471808 : ℝ) / 10000000000 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h := log_le_pow2 hNR k
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hcheckR : (den : ℝ) * ((k : ℝ) * 6931471808 * (2 : ℝ) ^ k + 10000000000 * (N : ℝ)) ≤
      ((num : ℝ) + (den : ℝ)) * (10000000000 * (2 : ℝ) ^ k) := by
    exact_mod_cast hcheck
  have hrat : (k : ℝ) * ((6931471808 : ℝ) / 10000000000) + (N : ℝ) / (2 : ℝ) ^ k - 1 ≤ (num : ℝ) / (den : ℝ) := by
    rw [show (k : ℝ) * ((6931471808 : ℝ) / 10000000000) + (N : ℝ) / (2 : ℝ) ^ k - 1 =
        ((k : ℝ) * 6931471808 * (2 : ℝ) ^ k + 10000000000 * (N : ℝ) - 10000000000 * (2 : ℝ) ^ k) / (10000000000 * (2 : ℝ) ^ k) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) hdenR]
    linarith
  have hmul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((6931471808 : ℝ) / 10000000000) :=
    mul_le_mul_of_nonneg_left h2hi.le hk0
  linarith

private theorem weight_le_of_ge {p a : ℕ} (ha : 3 ≤ a) (hp : a ≤ p) (k : ℕ) {B : ℝ}
    (hB : ((k : ℝ) * Real.log 2 + (a : ℝ) / (2 : ℝ) ^ k - 1) / (a : ℝ) ≤ B)
    (hlog : 1 ≤ (k : ℝ) * Real.log 2 + (a : ℝ) / (2 : ℝ) ^ k - 1) :
    weight p ≤ B := by
  unfold weight
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpR : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp0]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hp0 ha0)
  rw [Real.log_div hp0.ne' ha0.ne'] at h1
  have h2 := log_le_pow2 ha0 k
  set L := (k : ℝ) * Real.log 2 + (a : ℝ) / (2 : ℝ) ^ k - 1
  have hBa : L ≤ B * (a : ℝ) := (div_le_iff₀ ha0).mp hB
  have hstep : Real.log (p : ℝ) ≤ (L - 1) + (p : ℝ) / (a : ℝ) := by linarith
  have hmul : (L - 1) * (a : ℝ) + (p : ℝ) ≤ (L - 1) * (p : ℝ) + (p : ℝ) := by
    have : 0 ≤ L - 1 := by linarith
    nlinarith
  have hkey : ((L - 1) + (p : ℝ) / (a : ℝ)) * (a : ℝ) ≤ L * (p : ℝ) := by
    field_simp
    linarith
  have hkey2 : L * (p : ℝ) ≤ (B * (a : ℝ)) * (p : ℝ) :=
    mul_le_mul_of_nonneg_right hBa hp0.le
  have hkey3 : ((L - 1) + (p : ℝ) / (a : ℝ)) * (a : ℝ) ≤ (B * (p : ℝ)) * (a : ℝ) := by
    linarith
  have hkey4 : (L - 1) + (p : ℝ) / (a : ℝ) ≤ B * (p : ℝ) :=
    le_of_mul_le_mul_right hkey3 ha0
  linarith

private theorem weight_le_002 {p : ℕ} (hp : 10000 ≤ p) : weight p ≤ 0.002 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 10000) (by decide) hp 13 (by norm_num; linarith) (by norm_num; linarith)

private def firstOdd10 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem firstOdd10_gap_fin : ∀ i : Fin 9, ∀ q : Fin 32, (q : ℕ).Prime →
    firstOdd10[i.val]'(by change _ < 10; omega) < q →
    firstOdd10[i.val + 1]'(by change _ < 10; omega) ≤ q := by decide

private theorem firstOdd10_le31 : ∀ i : Fin 9,
    firstOdd10[i.val + 1]'(by change _ < 10; omega) ≤ 31 := by decide

private theorem firstOdd10_prod :
    (∏ i : Fin 10, firstOdd10[i.val]'(by change _ < 10; omega)) = 100280245065 := by decide

private theorem odd_primeFactors_le_nine {D : ℕ} (hD0 : 0 < D) (hDlt : D < 100280245065) :
    ((Nat.primeFactors D).filter (· ≠ 2)).card ≤ 9 := by
  by_contra! hge10
  let S := (Nat.primeFactors D).filter (· ≠ 2)
  let L := S.sort (· ≤ ·)
  have hLlen : 10 ≤ L.length := by rw [Finset.length_sort]; exact hge10
  have hLmem : ∀ p ∈ L, p.Prime ∧ 2 < p := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpf := (Finset.mem_filter.mp hpS).1
    have hne2 := (Finset.mem_filter.mp hpS).2
    have hpr := (Nat.mem_primeFactors.mp hpf).1
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hLpw : L.Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup (r := (· ≤ ·)) S
    exact (List.Pairwise.and h1 hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hgap : ∀ i : Fin 9, ∀ q : ℕ, q.Prime →
      firstOdd10[i.val]'(by change _ < 10; omega) < q →
      firstOdd10[i.val + 1]'(by change _ < 10; omega) ≤ q := by
    intro i q hq hgt
    by_cases h32 : q < 32
    · exact firstOdd10_gap_fin i ⟨q, h32⟩ hq hgt
    · have := firstOdd10_le31 i; omega
  have hidx : ∀ i : ℕ, (hi : i < 10) → firstOdd10[i]'(by change _ < 10; omega) ≤ L[i]'(by omega) := by
    intro i
    induction i with
    | zero =>
      intro _
      have := (hLmem (L[0]'(by omega)) (List.getElem_mem _)).2
      change 3 ≤ _; omega
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : L[k]'(by omega) < L[k + 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hLpw k (k + 1) (by omega) (by omega) (by omega)
      have hq := (hLmem (L[k + 1]'(by omega)) (List.getElem_mem _)).1
      exact hgap ⟨k, by omega⟩ _ hq (lt_of_le_of_lt hprev hlt)
  have hprod10 : (∏ i : Fin 10, firstOdd10[i.val]'(by change _ < 10; omega)) ≤
      (∏ i : Fin 10, L[i.val]'(by omega)) :=
    Finset.prod_le_prod' fun i _ => hidx i.val i.isLt
  have htake : (∏ i : Fin 10, L[i.val]'(by omega)) = (L.take 10).prod := by
    rw [← List.prod_ofFn]; congr 1
    apply List.ext_getElem
    · simp [L.length_take, min_eq_left hLlen]
    · intro i hi1 hi2; rw [List.getElem_ofFn, List.getElem_take]
  have htake_le : (L.take 10).prod ≤ L.prod := by
    conv_rhs => rw [← List.take_append_drop 10 L]
    rw [List.prod_append]
    have hpos : 0 < (L.drop 10).prod := List.prod_pos fun x hx =>
      (hLmem x (List.mem_of_mem_drop hx)).1.pos
    exact Nat.le_mul_of_pos_right _ hpos
  have hLprod : L.prod = ∏ p ∈ S, p := by
    have hperm : L.Perm S.toList := Finset.sort_perm_toList (r := (· ≤ ·)) S
    rw [hperm.prod_eq, Finset.prod_toList]
  have hSdvd : (∏ p ∈ S, p) ∣ D := by
    have hsub : S ⊆ D.primeFactors := Finset.filter_subset _ _
    have hd1 : (∏ p ∈ S, p) ∣ (∏ p ∈ D.primeFactors, p) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact hd1.trans (Nat.prod_primeFactors_dvd D)
  have hSleD : (∏ p ∈ S, p) ≤ D := Nat.le_of_dvd hD0 hSdvd
  have hval := firstOdd10_prod
  omega

private theorem density_of_base {D D0 : ℕ} {H C : ℝ}
    (hD0 : 10 ≤ D0) (hD : D0 ≤ D) (hHC : 0 ≤ H * C)
    (hlog_ge : 2 ≤ Real.log ((4 * D0 : ℕ) : ℝ))
    (hbase : H * C * Real.log ((4 * D0 : ℕ) : ℝ) ≤ Real.sqrt (D0 : ℝ)) :
    H * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
  have hD0R : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (show 0 < D0 by omega)
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hs0 : 0 < Real.sqrt (D0 : ℝ) := Real.sqrt_pos.mpr hD0R
  have hs : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDR
  set u := Real.sqrt (D : ℝ) / Real.sqrt (D0 : ℝ)
  have hu1 : 1 ≤ u := by
    rw [le_div_iff₀ hs0, one_mul]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
  have hu_sq : u ^ 2 = (D : ℝ) / (D0 : ℝ) := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt hDR.le, Real.sq_sqrt hD0R.le]
  have h4eq : ((4 * D : ℕ) : ℝ) = ((4 * D0 : ℕ) : ℝ) * u ^ 2 := by
    rw [hu_sq]; push_cast; field_simp
  have hlogD : Real.log ((4 * D : ℕ) : ℝ) = Real.log ((4 * D0 : ℕ) : ℝ) + 2 * Real.log u := by
    rw [h4eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog_le : Real.log ((4 * D : ℕ) : ℝ) ≤ Real.log ((4 * D0 : ℕ) : ℝ) * u := by nlinarith
  calc H * C * Real.log ((4 * D : ℕ) : ℝ)
      ≤ H * C * (Real.log ((4 * D0 : ℕ) : ℝ) * u) := mul_le_mul_of_nonneg_left hlog_le hHC
    _ = (H * C * Real.log ((4 * D0 : ℕ) : ℝ)) * u := by ring
    _ ≤ Real.sqrt (D0 : ℝ) * u := mul_le_mul_of_nonneg_right hbase (by linarith)
    _ = Real.sqrt (D : ℝ) := by dsimp [u]; field_simp

private theorem abel_rows_bound {D h : ℕ} {C a b : ℝ}
    (hD : 475000000 ≤ D) (hC : 0 < C)
    (hCs : (h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ))
    (ha : Real.sqrt (D : ℝ) / 2 + 1 ≤ a) (hab : a ≤ b)
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2)) :
    splitInterval D ⌊a⌋₊ ⌊b⌋₊ ≤
      ((13 / 2 : ℝ) * (h : ℝ)) * (Real.log a / a) +
      ((493 / 300 : ℝ) / (C * Real.log ((4 * D : ℕ) : ℝ))) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
  classical
  let s := Real.sqrt (D : ℝ)
  let t := Real.log ((4 * D : ℕ) : ℝ)
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDR
  have hs21k : (21000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 21000 ^ 2 ≤ D by omega))
  have hae : Real.exp 1 ≤ a := by linarith [Real.exp_one_lt_three]
  have ht0 : 0 < t := Real.log_pos (by exact_mod_cast (show 1 < 4 * D by omega))
  have hEq : splitInterval D ⌊a⌋₊ ⌊b⌋₊ =
      ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd D k := rfl
  rw [hEq]
  exact A004432Spacing.affine_weight_bound (A004432Spacing.splitInd D)
    (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num)
    (A := (13 / 2 : ℝ) * (h : ℝ)) (B := (493 / 300 : ℝ) / (C * t)) hae hab (by
      intro u hu
      have hu0 : 0 < u := (Real.exp_pos 1).trans_le (hae.trans hu.1)
      have hfl_ge : s / 2 ≤ (⌊u⌋₊ : ℝ) := by
        have hlt := Nat.lt_floor_add_one u
        linarith [ha, hu.1]
      let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit D)
      have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
      have H := hcard ⌊u⌋₊ hfl_ge P
        (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
          (hP p hp).2.2.2⟩)
      have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd D k) = (P.card : ℝ) := by
        simp [A004432Spacing.splitInd, P, Finset.sum_boole]
      rw [hc]
      have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
      have hdiv_le : (⌊u⌋₊ : ℝ) / s ≤ u / s := div_le_div_of_nonneg_right hfl_le hs0.le
      have hsq_le : Real.sqrt ((⌊u⌋₊ : ℝ) / s) ≤ Real.sqrt (u / s) := Real.sqrt_le_sqrt hdiv_le
      have hamgm : Real.sqrt (u / s) ≤ (u / s) / 30 + 15 / 2 := by
        have hsq := Real.sq_sqrt (show 0 ≤ u / s by positivity)
        nlinarith only [sq_nonneg (Real.sqrt (u / s) - 15), hsq]
      have hlin1 : (97 / 60 : ℝ) * ((⌊u⌋₊ : ℝ) / s) + (4 / 5 : ℝ) * Real.sqrt ((⌊u⌋₊ : ℝ) / s) + 1 / 2 ≤
          13 / 2 + (493 / 300 : ℝ) * (u / s) := by
        linarith only [hdiv_le, hsq_le, hamgm]
      have hlin2 : (h : ℝ) * ((97 / 60 : ℝ) * ((⌊u⌋₊ : ℝ) / s) +
          (4 / 5 : ℝ) * Real.sqrt ((⌊u⌋₊ : ℝ) / s) + 1 / 2) ≤
          (13 / 2 : ℝ) * (h : ℝ) + (493 / 300 : ℝ) * ((h : ℝ) / s) * u := by
        have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        have hm := mul_le_mul_of_nonneg_left hlin1 hh0
        linarith only [hm, show (h : ℝ) * (13 / 2 + (493 / 300 : ℝ) * (u / s)) =
          (13 / 2 : ℝ) * (h : ℝ) + (493 / 300 : ℝ) * ((h : ℝ) / s) * u by ring]
      have hhs : (h : ℝ) / s ≤ 1 / (C * t) := by
        rw [div_le_div_iff₀ hs0 (by positivity : 0 < C * t), one_mul]
        linarith only [hCs]
      have hmul3 : (493 / 300 : ℝ) * ((h : ℝ) / s) * u ≤ (493 / 300 : ℝ) / (C * t) * u := by
        have h1 := mul_le_mul_of_nonneg_left hhs (show (0 : ℝ) ≤ (493 / 300 : ℝ) by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 hu0.le
        linarith only [h2, show (493 / 300 : ℝ) * (1 / (C * t)) * u = (493 / 300 : ℝ) / (C * t) * u by ring]
      linarith only [H, hlin2, hmul3])

private theorem exists_inert_rows {D h : ℕ} {C : ℝ}
    (hD : 475000000 ≤ D) (hC14 : 14.8 ≤ C)
    (hCs : (h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ))
    (ht21 : 21.3 ≤ Real.log ((4 * D : ℕ) : ℝ))
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2)) :
    ∃ R, R.Prime ∧ Inert D R ∧ (4 * D) ^ 4 < R ∧ R ≤ (4 * D) ^ 5 := by
  let q := 4 * D
  let s := Real.sqrt (D : ℝ)
  let t := Real.log (q : ℝ)
  have hD0 : 0 < D := by omega
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDR
  have hDq : D ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hD0.trans_le hDq) (by decide)
  have hsN : s ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
  have hq4_ge_16s : 16 * s ≤ ((q ^ 4 : ℕ) : ℝ) := by
    have h16D : 16 * D ≤ q ^ 4 := by
      have h1 : 4 * D ≤ q := le_refl _
      have h2 : 4 ≤ q := by dsimp [q]; omega
      have h3 : 4 * q ≤ q * q := Nat.mul_le_mul_right q h2
      have h4 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith only [h1, h3, h4]
    have h16DR : 16 * (D : ℝ) ≤ ((q ^ 4 : ℕ) : ℝ) := by exact_mod_cast h16D
    linarith only [hsN, h16DR]
  have hs21k : (21000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 21000 ^ 2 ≤ D by omega))
  have hq45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hSaux := abel_rows_bound (a := ((q ^ 4 : ℕ) : ℝ)) (b := ((q ^ 5 : ℕ) : ℝ))
    hD (by linarith) hCs (by linarith only [hq4_ge_16s, hs21k]) hq45R hcard
  rw [Nat.floor_natCast, Nat.floor_natCast] at hSaux
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by rw [Nat.cast_pow, Real.log_pow]
  rw [hlogpow 4, hlogpow 5] at hSaux
  have h45c : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45c.1, h45c.2] at hSaux
  have hht : (h : ℝ) * t / s ≤ 1 / 14.8 := by
    rw [div_le_div_iff₀ hs0 (by norm_num : (0 : ℝ) < 14.8), one_mul]
    have h1 : (h : ℝ) * 14.8 * t ≤ (h : ℝ) * C * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC14 (Nat.cast_nonneg h)) (by linarith)
    linarith only [h1, hCs]
  have hA_term : ((13 / 2 : ℝ) * (h : ℝ)) * (4 * t / ((q ^ 4 : ℕ) : ℝ)) ≤ 0.2 := by
    have hq4pos : (0 : ℝ) < ((q ^ 4 : ℕ) : ℝ) := by linarith
    have hdiv : 4 * t / ((q ^ 4 : ℕ) : ℝ) ≤ 4 * t / (16 * s) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hq4_ge_16s
    have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (13 / 2 : ℝ) * (h : ℝ))
    have hrew : ((13 / 2 : ℝ) * (h : ℝ)) * (4 * t / (16 * s)) = (13 / 8 : ℝ) * ((h : ℝ) * t / s) := by ring
    linarith only [hm, hrew, hht]
  have hB_term : ((493 / 300 : ℝ) / (C * t)) * (4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2) ≤
      (493 / 300 : ℝ) / 14.8 * (4 + 9 / 2 * t) := by
    have hcoeff : (493 / 300 : ℝ) / (C * t) ≤ (493 / 300 : ℝ) / (14.8 * t) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hC14 (by linarith))
    have hpos : 0 ≤ 4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hcoeff hpos
    have ht0 : 0 < t := by linarith
    have hsimp : (493 / 300 : ℝ) / (14.8 * t) * (4 * t + ((5 * t) ^ 2 - (4 * t) ^ 2) / 2) =
        (493 / 300 : ℝ) / 14.8 * (4 + 9 / 2 * t) := by field_simp [ht0.ne']; ring
    linarith only [hm, hsimp]
  have hSaux_lt : splitInterval D (q ^ 4) (q ^ 5) < t - 23 / 6 := by
    linarith only [hSaux, hA_term, hB_term, ht21]
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA : 5 * t - 7 / 3 < total (q ^ 5) := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hB : total (q ^ 4) < 4 * t + 3 / 2 := by
    have h := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
    rw [hlogpow] at h; norm_num only [Nat.cast_ofNat] at h; exact h
  have hgap : splitInterval D (q ^ 4) (q ^ 5) < total (q ^ 5) - total (q ^ 4) := by linarith only [hSaux_lt, hA, hB]
  by_contra hno
  have hfull := full_interval_of_no_inert hD0 (hDq.trans hq4) h2q hno
  exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))

private theorem splitInterval_rows_ub {D h R : ℕ} {C : ℝ}
    (hD : 475000000 ≤ D) (hC : 0 < C)
    (hCs : (h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ))
    (ht21 : 21.3 ≤ Real.log ((4 * D : ℕ) : ℝ))
    (hRlo : (4 * D) ^ 4 < R) (hRhi : R ≤ (4 * D) ^ 5)
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2)) :
    splitInterval D ⌊Real.sqrt (D : ℝ) / 2⌋₊ R ≤
      0.002 + (13 / 2 : ℝ) / C +
      ((493 / 300 : ℝ) / C) * (1 / 2 + (9 * Real.log (R : ℝ) - 20.1849 * Real.log ((4 * D : ℕ) : ℝ)) / 2) := by
  let s := Real.sqrt (D : ℝ)
  let t := Real.log ((4 * D : ℕ) : ℝ)
  let y := Real.log (R : ℝ)
  let L := ⌊s / 2⌋₊
  have hD0 : 0 < D := by omega
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDR
  have hs21k : (21000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 21000 ^ 2 ≤ D by omega))
  have hsN : s ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
  have hq4 : 4 * D ≤ (4 * D) ^ 4 := Nat.le_pow (by decide)
  have hR_ge : s / 2 + 1 ≤ (R : ℝ) := by
    have h1 : (D : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show D ≤ R by omega)
    linarith only [hsN, h1, hs21k]
  have hfloor1 : ⌊s / 2 + 1⌋₊ = L + 1 := Nat.floor_add_one (by positivity)
  have hL_lt_R : L + 1 ≤ R := by
    rw [← hfloor1]
    exact_mod_cast (Nat.floor_le (show 0 ≤ s / 2 + 1 by positivity)).trans hR_ge
  have hL1_ge10k : 10000 ≤ L + 1 := by
    have hlt := Nat.lt_floor_add_one (s / 2)
    have hR' : (10000 : ℝ) ≤ (L + 1 : ℕ) := by push_cast; linarith only [hlt, hs21k]
    exact_mod_cast hR'
  have hpeel : splitInterval D L R ≤ 0.002 + splitInterval D (L + 1) R := by
    have hIoc : Ioc L R = insert (L + 1) (Ioc (L + 1) R) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Ioc (L + 1) R := by simp
    change (∑ k ∈ Ioc L R, weight k * A004432Spacing.splitInd D k) ≤
      0.002 + ∑ k ∈ Ioc (L + 1) R, weight k * A004432Spacing.splitInd D k
    rw [hIoc, Finset.sum_insert hnot]
    have hw : weight (L + 1) * A004432Spacing.splitInd D (L + 1) ≤ 0.002 := by
      have hw1 : weight (L + 1) ≤ 0.002 := weight_le_002 hL1_ge10k
      have hw0 : 0 ≤ weight (L + 1) := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
      unfold A004432Spacing.splitInd
      split_ifs <;> linarith
    linarith only [hw]
  have hSc := abel_rows_bound (a := s / 2 + 1) (b := (R : ℝ)) hD hC hCs (le_refl _) hR_ge hcard
  rw [hfloor1, Nat.floor_natCast] at hSc
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlogs_eq : Real.log (s / 2) = t / 2 - 2 * Real.log 2 := by
    dsimp [t, s]
    have hmul : ((4 * D : ℕ) : ℝ) = (4 : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hmul, Real.log_mul (by norm_num) hDR.ne', Real.log_div hs0.ne' (by norm_num),
        Real.log_sqrt hDR.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hlog_lo : 0.43 * t ≤ Real.log (s / 2 + 1) := by
    have hmono : Real.log (s / 2) ≤ Real.log (s / 2 + 1) := Real.log_le_log (by positivity) (by linarith)
    linarith only [hmono, hlogs_eq, hlog2, ht21]
  have hlog_hi : Real.log (s / 2 + 1) ≤ t / 2 := by
    have h1 : Real.log (s / 2 + 1) ≤ Real.log s := Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log s = Real.log (D : ℝ) / 2 := Real.log_sqrt hDR.le
    have h3 : Real.log (D : ℝ) ≤ t := Real.log_le_log hDR (by exact_mod_cast (show D ≤ 4 * D by omega))
    linarith only [h1, h2, h3]
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlogpow (j : ℕ) : Real.log (((4 * D) ^ j : ℕ) : ℝ) = (j : ℝ) * t := by rw [Nat.cast_pow, Real.log_pow]
  have hq4pos : (0 : ℝ) < (((4 * D) ^ 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (4 * D) ^ 4 by positivity)
  have hq4leR : (((4 * D) ^ 4 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRlo.le
  have hRleq5 : (R : ℝ) ≤ (((4 * D) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hRhi
  have hylo : 4 * t ≤ y := by
    have h := Real.log_le_log hq4pos hq4leR
    rw [hlogpow] at h; simpa only [Nat.cast_ofNat] using h
  have hyhi : y ≤ 5 * t := by
    have h := Real.log_le_log hR0 hRleq5
    rw [hlogpow] at h; simpa only [Nat.cast_ofNat] using h
  have hchord : y ^ 2 ≤ (9 * y - 20 * t) * t := by nlinarith only [hylo, hyhi]
  have hsq_lo : (0.43 * t) ^ 2 ≤ Real.log (s / 2 + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog_lo 2
  have hnum_ub : Real.log (s / 2 + 1) + (y ^ 2 - Real.log (s / 2 + 1) ^ 2) / 2 ≤
      t / 2 + ((9 * y - 20 * t) * t - (0.43 * t) ^ 2) / 2 := by
    linarith only [hlog_hi, hchord, hsq_lo]
  have hA_ub : ((13 / 2 : ℝ) * (h : ℝ)) * (Real.log (s / 2 + 1) / (s / 2 + 1)) ≤ (13 / 2 : ℝ) / C := by
    have h1 : Real.log (s / 2 + 1) / (s / 2 + 1) ≤ (t / 2) / (s / 2) := by
      have hlogpos : 0 ≤ Real.log (s / 2 + 1) := by linarith only [hlog_lo, ht21]
      calc Real.log (s / 2 + 1) / (s / 2 + 1) ≤ (t / 2) / (s / 2 + 1) :=
            div_le_div_of_nonneg_right hlog_hi (by positivity)
        _ ≤ (t / 2) / (s / 2) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have h2 : (t / 2) / (s / 2) = t / s := by field_simp
    have h3 : (h : ℝ) * (t / s) ≤ 1 / C := by
      rw [mul_div_assoc', div_le_div_iff₀ hs0 hC, one_mul]
      linarith only [hCs]
    have h4 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (show (0 : ℝ) ≤ (13 / 2 : ℝ) * (h : ℝ) by positivity)
    linarith only [h4, h3, show ((13 / 2 : ℝ) * (h : ℝ)) * (t / s) = (13 / 2 : ℝ) * ((h : ℝ) * (t / s)) by ring,
      show (13 / 2 : ℝ) * (1 / C) = (13 / 2 : ℝ) / C by ring]
  have hB_ub : ((493 / 300 : ℝ) / (C * t)) * (Real.log (s / 2 + 1) + (y ^ 2 - Real.log (s / 2 + 1) ^ 2) / 2) ≤
      ((493 / 300 : ℝ) / C) * (1 / 2 + (9 * y - 20.1849 * t) / 2) := by
    have ht0 : 0 < t := by linarith
    have hm := mul_le_mul_of_nonneg_left hnum_ub (show (0 : ℝ) ≤ (493 / 300 : ℝ) / (C * t) by positivity)
    have hsimp : ((493 / 300 : ℝ) / (C * t)) * (t / 2 + ((9 * y - 20 * t) * t - (0.43 * t) ^ 2) / 2) =
        ((493 / 300 : ℝ) / C) * (1 / 2 + (9 * y - 20.1849 * t) / 2) := by field_simp; ring
    linarith only [hm, hsimp]
  linarith only [hpeel, hSc, hA_ub, hB_ub]

private theorem contra_universal_C44 {D h : ℕ}
    (hDbig : 100280245065 ≤ D)
    (hC44 : (h : ℝ) * 44 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ))
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2)) :
    False := by
  classical
  have hD0 : 0 < D := by omega
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  have hs0 : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDR
  have hlogD1_ge : ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 100280245065 : ℕ) : ℝ) :=
    log_ge_of_nat (4 * 100280245065) 39 2666 100 (by norm_num) (by decide) (by norm_num)
  have ht_big : (26.66 : ℝ) ≤ Real.log ((4 * D : ℕ) : ℝ) := by
    have hle : ((4 * 100280245065 : ℕ) : ℝ) ≤ ((4 * D : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * 100280245065 ≤ 4 * D by omega)
    have h1 := hlogD1_ge.trans (Real.log_le_log (by positivity) hle)
    exact (by norm_num : (26.66 : ℝ) ≤ ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans h1
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ := exists_inert_rows (by omega) (by norm_num) hC44 (by linarith) hcard
  let s := Real.sqrt (D : ℝ)
  let t := Real.log ((4 * D : ℕ) : ℝ)
  let y := Real.log (R : ℝ)
  let I := inertMass D R
  let L := ⌊s / 2⌋₊
  let S := splitInterval D L R
  have hs316k : (316670 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 316670 ^ 2 ≤ D by omega))
  have hL_ge : 158334 ≤ L := by
    have hlt := Nat.lt_floor_add_one (s / 2)
    have : (158334 : ℝ) ≤ (L : ℝ) := by linarith only [hlt, hs316k]
    exact_mod_cast this
  have hS44 := splitInterval_rows_ub (by omega) (by norm_num) hC44 (by linarith) hRlo hRhi hcard
  have hRlow : 1000000 ≤ R := by
    have hq4 : 4 * D ≤ (4 * D) ^ 4 := Nat.le_pow (by decide)
    omega
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_small (show (1000000 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total D R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * D) R = I := by
      change inertMass ((4 * D) / 4) R = inertMass D R
      rw [show (4 * D) / 4 = D by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ D) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, A004432Det.Sof] using bound
  have hI_ub : I ≤ 9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 79 / 18 + 1 / 20 := by
    have herr' : I / (2 * ((R / 12 : ℕ) : ℝ)) + 6 * y / R ≤ 1 / 20 := herr
    linarith only [hdet, herr']
  let P := Nat.primesLE R
  let E_big := P.filter (fun p => L < p ∧ ¬ Inert D p ∧ ¬ Split D p)
  have htotal_decomp : total R ≤ total L + I + S + (∑ p ∈ E_big, weight p) := by
    have hL_le_R : L ≤ R := by
      have h1 : (L : ℝ) ≤ s / 2 := Nat.floor_le (by positivity)
      have h2 : s ≤ D := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hD0))
      have h3 : (D : ℝ) ≤ (R : ℝ) := by
        have hq4 : 4 * D ≤ (4 * D) ^ 4 := Nat.le_pow (by decide)
        exact_mod_cast (show D ≤ R by omega)
      exact_mod_cast (show (L : ℝ) ≤ (R : ℝ) by linarith only [h1, h2, h3])
    have h1 : total R = (∑ p ∈ P.filter (fun p => p ≤ L), weight p) +
        (∑ p ∈ P.filter (fun p => ¬ p ≤ L), weight p) :=
      (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ L) weight).symm
    have hlow_eq : P.filter (fun p => p ≤ L) = Nat.primesLE L := by
      ext p; simp only [P, Finset.mem_filter, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hp⟩, hpl⟩ => ⟨hpl, hp⟩, fun ⟨hpl, hp⟩ => ⟨⟨hpl.trans hL_le_R, hp⟩, hpl⟩⟩
    have hhi_le : (∑ p ∈ P.filter (fun p => ¬ p ≤ L), weight p) ≤
        I + S + (∑ p ∈ E_big, weight p) := by
      let P_hi := P.filter (fun p => ¬ p ≤ L)
      have hcov : (∑ p ∈ P_hi, weight p) ≤
          (∑ p ∈ P_hi.filter (Inert D), weight p) +
          (∑ p ∈ P_hi.filter (Split D), weight p) +
          (∑ p ∈ P_hi.filter (fun p => ¬ Inert D p ∧ ¬ Split D p), weight p) := by
        simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro p _
        have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
        by_cases hi : Inert D p <;> by_cases hs : Split D p <;> simp [hi, hs, hw]
      have hI_le : (∑ p ∈ P_hi.filter (Inert D), weight p) ≤ I :=
        Finset.sum_le_sum_of_subset_of_nonneg (by intro p hp; simp only [P_hi, Finset.mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩)
          fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hS_le : (∑ p ∈ P_hi.filter (Split D), weight p) ≤ S := by
        change _ ≤ splitInterval D L R
        rw [split_interval_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg (by
          intro p hp
          simp only [P_hi, P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
          exact ⟨⟨by omega, hp.1.1.1⟩, hp.2⟩)
          fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hE_eq : P_hi.filter (fun p => ¬ Inert D p ∧ ¬ Split D p) = E_big := by
        ext p; simp only [P_hi, E_big, Finset.mem_filter, not_le]; tauto
      rw [hE_eq] at hcov
      linarith only [hcov, hI_le, hS_le]
    rw [hlow_eq] at h1
    change total R ≤ (∑ p ∈ Nat.primesLE L, weight p) + I + S + (∑ p ∈ E_big, weight p)
    linarith only [h1, hhi_le]
  have hEbig_sub : E_big ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hpP, hpL, hni, hns⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp hpP).2
    have hp2 : 2 < p := by omega
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hD0.ne'⟩
    by_contra hnd
    have hne0 : (-(D : ZMod p)) ≠ 0 := fun hz =>
      hnd ((ZMod.natCast_eq_zero_iff D p).mp (neg_eq_zero.mp hz))
    by_cases hsq : IsSquare (-(D : ZMod p))
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; exact hne0 hr
      exact hns ⟨hpr, hp2, r, hr0, by rw [sq, ← hr, neg_add_cancel]⟩
    · exact hni fun r hr => hsq ⟨r, by rw [← sq]; simpa using hr.symm⟩
  have hEbig_card : E_big.card ≤ 2 := by
    by_contra! hge3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge3
    have hTprod_le : (∏ p ∈ T, p) ≤ D := by
      have hd1 : (∏ p ∈ T, p) ∣ (∏ p ∈ D.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (hTsub.trans hEbig_sub)
      exact Nat.le_of_dvd hD0 (hd1.trans (Nat.prod_primeFactors_dvd D))
    have hTprod_ge : s ^ 3 ≤ 8 * ((∏ p ∈ T, p : ℕ) : ℝ) := by
      have h1 : s ^ 3 = ∏ _p ∈ T, s := by rw [Finset.prod_const, hTcard]
      have h2 : (∏ _p ∈ T, s) ≤ ∏ p ∈ T, (2 * (p : ℝ)) := by
        apply Finset.prod_le_prod (fun _ _ => hs0.le)
        intro p hp
        have hpL : L < p := (Finset.mem_filter.mp (hTsub hp)).2.1
        have hlt := Nat.lt_floor_add_one (s / 2)
        have hLp : ((L + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpL
        push_cast at hLp
        linarith only [hlt, hLp]
      have h3 : (∏ p ∈ T, (2 * (p : ℝ))) = 8 * ((∏ p ∈ T, p : ℕ) : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hTcard, Nat.cast_prod]; norm_num
      linarith only [h1, h2, h3]
    have hDR' : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hTprod_le
    have hsq := Real.sq_sqrt hDR.le
    nlinarith only [hTprod_ge, hDR', hsq, hs316k]
  have hEbig_wt : (∑ p ∈ E_big, weight p) ≤ 0.004 := by
    calc (∑ p ∈ E_big, weight p) ≤ ∑ _p ∈ E_big, (0.002 : ℝ) :=
          Finset.sum_le_sum fun p hp => weight_le_002 (by have := (Finset.mem_filter.mp hp).2.1; omega)
      _ = (E_big.card : ℝ) * 0.002 := by simp
      _ ≤ 2 * 0.002 := mul_le_mul_of_nonneg_right (by exact_mod_cast hEbig_card) (by norm_num)
      _ = 0.004 := by norm_num
  have htotL_ub : total L ≤ t / 2 + 3 / 2 := by
    have hL2 : total L < Real.log (L : ℝ) + 3 / 2 := (A004432Det.Primes.lemmaTwoA L (by omega)).2
    have hLs : (L : ℝ) ≤ s := by have := Nat.floor_le (show 0 ≤ s / 2 by positivity); linarith only [this, hs0]
    have hlogL : Real.log (L : ℝ) ≤ t / 2 := by
      have h1 : Real.log (L : ℝ) ≤ Real.log s := Real.log_le_log (by exact_mod_cast (show 0 < L by omega)) hLs
      have h2 : Real.log s = Real.log (D : ℝ) / 2 := Real.log_sqrt hDR.le
      have h3 : Real.log (D : ℝ) ≤ t := Real.log_le_log hDR (by exact_mod_cast (show D ≤ 4 * D by omega))
      linarith only [h1, h2, h3]
    linarith only [hL2, hlogL]
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlogpow (j : ℕ) : Real.log (((4 * D) ^ j : ℕ) : ℝ) = (j : ℝ) * t := by rw [Nat.cast_pow, Real.log_pow]
  have hq4pos : (0 : ℝ) < (((4 * D) ^ 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (4 * D) ^ 4 by positivity)
  have hq4leR : (((4 * D) ^ 4 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRlo.le
  have hylo : 4 * t ≤ y := by
    have h := Real.log_le_log hq4pos hq4leR
    rw [hlogpow] at h; simpa only [Nat.cast_ofNat] using h
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpR1 : y - 7 / 3 < total R := hpR.1
  have htot_ub : y - 7 / 3 < (t / 2 + 3 / 2) + I + S + 0.004 := by
    linarith only [hpR1, htotal_decomp, htotL_ub, hEbig_wt]
  linarith only [htot_ub, hI_ub, hS44, hylo, ht_big, hlog2]

private def S17 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59}
private theorem S17_card : S17.card = 17 := by decide
private theorem weight_le_next17 {p : ℕ} (hp : 61 ≤ p) : weight p ≤ 0.0675 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 61) (by decide) hp 6 (by norm_num; linarith) (by norm_num; linarith)
private theorem S17_sum_le : (∑ p ∈ S17, weight p) ≤ 2.95 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w2 : weight 2 ≤ 0.3466 := by unfold weight; norm_num; linarith
  have w3 : weight 3 ≤ 0.3788 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 3 by norm_num) 2; norm_num at h ⊢; linarith
  have w5 : weight 5 ≤ 0.3273 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  have w7 : weight 7 ≤ 0.2793 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  have w11 : weight 11 ≤ 0.2232 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  have w13 : weight 13 ≤ 0.1989 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  have w17 : weight 17 ≤ 0.1668 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  have w19 : weight 19 ≤ 0.1558 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  have w23 : weight 23 ≤ 0.1385 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 23 by norm_num) 5; norm_num at h ⊢; linarith
  have w29 : weight 29 ≤ 0.1163 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  have w31 : weight 31 ≤ 0.1108 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  have w37 : weight 37 ≤ 0.0979 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 37 by norm_num) 5; norm_num at h ⊢; linarith
  have w41 : weight 41 ≤ 0.0914 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 41 by norm_num) 5; norm_num at h ⊢; linarith
  have w43 : weight 43 ≤ 0.0886 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 43 by norm_num) 5; norm_num at h ⊢; linarith
  have w47 : weight 47 ≤ 0.0829 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 47 by norm_num) 6; norm_num at h ⊢; linarith
  have w53 : weight 53 ≤ 0.0753 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 53 by norm_num) 6; norm_num at h ⊢; linarith
  have w59 : weight 59 ≤ 0.0692 := by
    unfold weight; have h := log_le_pow2 (show (0 : ℝ) < 59 by norm_num) 6; norm_num at h ⊢; linarith
  dsimp only [S17]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  linarith
private theorem S17_mem_ge : ∀ p ∈ S17, 0.0675 ≤ weight p := by
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  intro p hp
  dsimp only [S17] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold weight; norm_num; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 3 by norm_num) 2; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 5 by norm_num) 2; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 7 by norm_num) 3; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 11 by norm_num) 3; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 13 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 17 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 19 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 23 by norm_num) 4; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 29 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 31 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 37 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 41 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 43 by norm_num) 5; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 47 by norm_num) 6; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 53 by norm_num) 6; norm_num at h ⊢; linarith
  · unfold weight; have h := log_ge_pow2 (show (0 : ℝ) < 59 by norm_num) 6; norm_num at h ⊢; linarith
private theorem sum_weight_card_le_17 {E : Finset ℕ} (hpr : ∀ p ∈ E, p.Prime)
    (hcard : E.card ≤ 17) : (∑ p ∈ E, weight p) ≤ 2.95 := by
  classical
  have h1 : (∑ p ∈ E, weight p) = (∑ p ∈ E ∩ S17, weight p) + (∑ p ∈ E \ S17, weight p) := by
    rw [← Finset.sum_union disjoint_inf_sdiff]; congr 1; ext x; simp; tauto
  have h2 : (∑ p ∈ S17, weight p) = (∑ p ∈ E ∩ S17, weight p) + (∑ p ∈ S17 \ E, weight p) := by
    rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact disjoint_inf_sdiff)]; congr 1; ext x; simp; tauto
  have hcard_le : (E \ S17).card ≤ (S17 \ E).card := by
    have hE := Finset.card_inter_add_card_sdiff E S17
    have hS := Finset.card_inter_add_card_sdiff S17 E
    rw [Finset.inter_comm] at hS; have hSc := S17_card; omega
  have hge : ∀ p ∈ E \ S17, 61 ≤ p := by
    intro p hp; obtain ⟨hpE, hpS⟩ := Finset.mem_sdiff.mp hp
    have hprime := hpr p hpE; by_contra! hlt
    have hmem : ∀ q : ℕ, q < 61 → q.Prime → q ∈ S17 := by decide
    exact hpS (hmem p hlt hprime)
  have hle_out : (∑ p ∈ E \ S17, weight p) ≤ ((E \ S17).card : ℝ) * 0.0675 := by
    calc (∑ p ∈ E \ S17, weight p) ≤ ∑ _p ∈ E \ S17, (0.0675 : ℝ) :=
          Finset.sum_le_sum fun p hp => weight_le_next17 (hge p hp)
      _ = ((E \ S17).card : ℝ) * 0.0675 := by simp
  have hge_in : ((S17 \ E).card : ℝ) * 0.0675 ≤ ∑ p ∈ S17 \ E, weight p := by
    calc ((S17 \ E).card : ℝ) * 0.0675 = ∑ _p ∈ S17 \ E, (0.0675 : ℝ) := by simp
      _ ≤ ∑ p ∈ S17 \ E, weight p :=
          Finset.sum_le_sum fun p hp => S17_mem_ge p (Finset.mem_sdiff.mp hp).1
  have hcardR : ((E \ S17).card : ℝ) ≤ ((S17 \ E).card : ℝ) := by exact_mod_cast hcard_le
  have hSub := S17_sum_le
  linarith

private theorem split_mul_four_iff {m p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) ↔
    (∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)
  constructor
  · rintro ⟨t, ht0, ht⟩
    refine ⟨2 * t, mul_ne_zero h2ne ht0, ?_⟩
    push_cast; linear_combination 4 * ht
  · rintro ⟨t, ht0, ht⟩
    refine ⟨t * (2 : ZMod p)⁻¹, mul_ne_zero ht0 (inv_ne_zero h2ne), ?_⟩
    push_cast at ht
    have hinv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    calc (t * (2 : ZMod p)⁻¹) ^ 2 + (m : ZMod p)
        = (t ^ 2 + 4 * (m : ZMod p)) * ((2 : ZMod p)⁻¹) ^ 2 := by
          have : (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = 1 := by
            calc (4 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 := by ring
              _ = 1 := by rw [hinv, one_pow]
          linear_combination -(m : ZMod p) * this
      _ = 0 := by rw [ht, zero_mul]


private theorem weight_le_105 {p : ℕ} (hp : 105 ≤ p) : weight p ≤ 0.0445 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 105) (by decide) hp 7 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_130 {p : ℕ} (hp : 130 ≤ p) : weight p ≤ 0.0375 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 130) (by decide) hp 7 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_369 {p : ℕ} (hp : 369 ≤ p) : weight p ≤ 0.0162 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 369) (by decide) hp 9 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_10k {p : ℕ} (hp : 10897 ≤ p) : weight p ≤ 0.0009 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 10897) (by decide) hp 13 (by norm_num; linarith) (by norm_num; linarith)

private theorem weight_le_16k {p : ℕ} (hp : 16648 ≤ p) : weight p ≤ 0.0006 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h2lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  exact weight_le_of_ge (a := 16648) (by decide) hp 14 (by norm_num; linarith) (by norm_num; linarith)

private theorem contra_ge_D1 {D h : ℕ} (hDbig : 100280245065 ≤ D) (hh : h ≤ 132)
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2)) :
    False := by
  have hlogD1_ge : ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 100280245065 : ℕ) : ℝ) :=
    log_ge_of_nat (4 * 100280245065) 39 2666 100 (by norm_num) (by decide) (by norm_num)
  have hlogD1_le : Real.log ((4 * 100280245065 : ℕ) : ℝ) ≤ ((2677 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) :=
    log_le_of_nat (4 * 100280245065) 39 2677 100 (by norm_num) (by decide) (by norm_num)
  have hsqD1 : (316670 : ℝ) ≤ Real.sqrt ((100280245065 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hC44 : (h : ℝ) * 44 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
    have hhR : (h : ℝ) ≤ 132 := by exact_mod_cast hh
    have hbase : (h : ℝ) * 44 * Real.log ((4 * 100280245065 : ℕ) : ℝ) ≤ Real.sqrt ((100280245065 : ℕ) : ℝ) := by
      have h1 : (h : ℝ) * 44 * Real.log ((4 * 100280245065 : ℕ) : ℝ) ≤
          (132 * 44) * (((2677 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) :=
        mul_le_mul (by linarith only [hhR]) hlogD1_le
          ((by norm_num : (0 : ℝ) ≤ ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlogD1_ge) (by norm_num)
      exact h1.trans ((by norm_num : ((132 * 44) * (((2677 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) : ℝ) ≤ 316670).trans hsqD1)
    exact density_of_base (D0 := 100280245065) (by norm_num) hDbig (by positivity)
      ((by norm_num : (2 : ℝ) ≤ ((2666 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlogD1_ge) hbase
  exact contra_universal_C44 hDbig hC44 hcard

set_option maxHeartbeats 800000 in
/-- Unified finite-`E_ram` contradiction for `475,000,000 < D < 100,280,245,065` (`D = m` or `4*m`). -/
private theorem contra_small_core {D m h k4 : ℕ} {C t_lo w_small w_mid w_hi : ℝ}
    (hDgt : 475000000 < D) (hDlt : D < 100280245065)
    (hsplit_m : ∀ p, Split D p → ∃ r : ZMod p, r ≠ 0 ∧ r ^ 2 + (m : ZMod p) = 0)
    (hC14 : 14.8 ≤ C) (hC : (h : ℝ) * C * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ))
    (ht_lo : t_lo ≤ Real.log ((4 * D : ℕ) : ℝ)) (ht21 : 21.3 ≤ t_lo)
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2))
    (hpair : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ k4)
    (hsmall_wt : ∀ E : Finset ℕ, (∀ p ∈ E, p.Prime) → E.card ≤ 10 + k4 → (∑ p ∈ E, weight p) ≤ w_small)
    (hmid_wt : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ 4 * p ^ 4 < m ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → (∑ p ∈ S, weight p) ≤ w_mid)
    (hhi_wt : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ 4 * p ^ 2 < m ∧ 4 * p ^ 2 < D ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) → (∑ p ∈ S, weight p) ≤ w_hi)
    (hmargin : ∀ y t : ℝ, t_lo ≤ t → 4 * t ≤ y → y ≤ 5 * t →
      9 / 16 * y + 25 / 96 * t + 25 / 24 * 0.6931471808 + 79 / 18 + 1 / 20 +
      (0.002 + (13 / 2 : ℝ) / C + ((493 / 300 : ℝ) / C) * (1 / 2 + (9 * y - 20.1849 * t) / 2)) +
      (w_small + w_mid + w_hi) ≤ y - 7 / 3) :
    False := by
  classical
  have hDge : 475000000 ≤ D := by omega
  have hD0 : 0 < D := by omega
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ := exists_inert_rows hDge hC14 hC (by linarith) hcard
  let s := Real.sqrt (D : ℝ)
  let t := Real.log ((4 * D : ℕ) : ℝ)
  let y := Real.log (R : ℝ)
  let I := inertMass D R
  let L := ⌊s / 2⌋₊
  let S := splitInterval D L R
  have hSC := splitInterval_rows_ub hDge (by linarith) hC (by linarith) hRlo hRhi hcard
  have hRlow : 1000000 ≤ R := by have hq4 : 4 * D ≤ (4 * D) ^ 4 := Nat.le_pow (by decide); omega
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_small (show (1000000 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total D R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * D) R = I := by
      change inertMass ((4 * D) / 4) R = inertMass D R; rw [show (4 * D) / 4 = D by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ D) hRp hRi hRlo hRhi
    rw [hmass] at bound; simpa [y, t, A004432Det.Sof] using bound
  have hI_ub : I ≤ 9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 79 / 18 + 1 / 20 := by
    have herr' : I / (2 * ((R / 12 : ℕ) : ℝ)) + 6 * y / R ≤ 1 / 20 := herr
    linarith only [hdet, herr']
  let P := Nat.primesLE R
  let E_ram := P.filter (fun p => ¬ Inert D p ∧ ¬ Split D p)
  let S_small := (P.filter (Split D)).filter (fun p => p ≤ L)
  let S_lo := S_small.filter (fun p => 4 * p ^ 4 < m)
  let S_rest := S_small.filter (fun p => ¬ 4 * p ^ 4 < m)
  let S_mid := S_rest.filter (fun p => 4 * p ^ 2 < m)
  let S_hi := S_rest.filter (fun p => ¬ 4 * p ^ 2 < m)
  have htotal_decomp : total R ≤ I + S + (∑ p ∈ E_ram, weight p) + (∑ p ∈ S_small, weight p) := by
    have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert D), weight p) +
        (∑ p ∈ P.filter (Split D), weight p) + (∑ p ∈ E_ram, weight p) := by
      simp only [E_ram, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro p _
      have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      by_cases hi : Inert D p <;> by_cases hs : Split D p <;> simp [hi, hs, hw]
    have hsplit_part : (∑ p ∈ P.filter (Split D), weight p) =
        (∑ p ∈ S_small, weight p) + (∑ p ∈ (P.filter (Split D)).filter (fun p => ¬ p ≤ L), weight p) :=
      (Finset.sum_filter_add_sum_filter_not (P.filter (Split D)) (fun p => p ≤ L) weight).symm
    have hbig_le : (∑ p ∈ (P.filter (Split D)).filter (fun p => ¬ p ≤ L), weight p) ≤ S := by
      change _ ≤ splitInterval D L R; rw [split_interval_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro p hp; simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
        exact ⟨⟨by omega, hp.1.1.1⟩, hp.1.2⟩)
        fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    change (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert D), weight p) + S + _ + _
    linarith only [hcover, hsplit_part, hbig_le]
  have hS_split : (∑ p ∈ S_small, weight p) =
      (∑ p ∈ S_lo, weight p) + (∑ p ∈ S_mid, weight p) + (∑ p ∈ S_hi, weight p) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_small (fun p => 4 * p ^ 4 < m) weight).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not S_rest (fun p => 4 * p ^ 2 < m) weight).symm
    linarith
  have hsplit_info : ∀ p ∈ S_small, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < D ∧
      (∃ r : ZMod p, r ≠ 0 ∧ r ^ 2 + (m : ZMod p) = 0) ∧
      (∃ r : ZMod p, r ≠ 0 ∧ r ^ 2 + (D : ZMod p) = 0) := by
    intro p hp
    obtain ⟨hp1, hpL⟩ := Finset.mem_filter.mp hp
    have hSp : Split D p := (Finset.mem_filter.mp hp1).2
    obtain ⟨hpr, hp2, r, hr0, hreq⟩ := hSp
    have hpR' : (p : ℝ) ≤ s / 2 := (show (p : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
    have h4leR : (4 : ℝ) * (p : ℝ) ^ 2 ≤ (D : ℝ) := by
      have hsq : (2 * (p : ℝ)) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [Real.sq_sqrt hDR.le] at hsq; linarith
    have h4leN : 4 * p ^ 2 ≤ D := by exact_mod_cast h4leR
    have h4ne : 4 * p ^ 2 ≠ D := by
      intro heq
      have hpd : p ∣ D := by rw [← heq]; exact ⟨4 * p, by ring⟩
      have hDz : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpd
      rw [hDz, add_zero] at hreq; have : Fact p.Prime := ⟨hpr⟩
      exact hr0 (eq_zero_of_pow_eq_zero hreq)
    exact ⟨hpr, hp2, lt_of_le_of_ne h4leN h4ne, hsplit_m p ⟨hpr, hp2, r, hr0, hreq⟩, ⟨r, hr0, hreq⟩⟩
  have hEsub : E_ram ⊆ insert 2 ((Nat.primeFactors D).filter (· ≠ 2)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime : p.Prime := (Nat.mem_primesLE.mp hp'.1).2
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, ?_, hD0.ne'⟩, h2⟩
      by_contra hnd
      have hp2 : 2 < p := by have := hprime.two_le; omega
      have hne0 : (-(D : ZMod p)) ≠ 0 := fun hz =>
        hnd ((ZMod.natCast_eq_zero_iff D p).mp (neg_eq_zero.mp hz))
      by_cases hsq : IsSquare (-(D : ZMod p))
      · obtain ⟨r, hr⟩ := hsq
        have hr0 : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; exact hne0 hr
        exact hp'.2.2 ⟨hprime, hp2, r, hr0, by rw [sq, ← hr, neg_add_cancel]⟩
      · exact hp'.2.1 fun r hr => hsq ⟨r, by rw [← sq]; simpa using hr.symm⟩
  have hr9 := odd_primeFactors_le_nine hD0 hDlt
  have hEcard : E_ram.card ≤ 10 := by
    calc E_ram.card ≤ (insert 2 ((Nat.primeFactors D).filter (· ≠ 2))).card := Finset.card_le_card hEsub
      _ ≤ ((Nat.primeFactors D).filter (· ≠ 2)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 10 := by omega
  have hSlo_card : S_lo.card ≤ k4 := hpair S_lo fun p hp => by
    obtain ⟨hpS, hp4⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpr, hp2, _, hrm, _⟩ := hsplit_info p hpS
    exact ⟨hpr, hp2, hp4, hrm⟩
  have hdisj : Disjoint E_ram S_lo := by
    rw [Finset.disjoint_left]; intro p hpE hpS
    exact (Finset.mem_filter.mp hpE).2.2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).1).2
  have hUwt : (∑ p ∈ E_ram, weight p) + (∑ p ∈ S_lo, weight p) ≤ w_small := by
    rw [← Finset.sum_union hdisj]
    apply hsmall_wt
    · intro p hp; rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp h1).1).2
      · exact (hsplit_info p (Finset.mem_filter.mp h2).1).1
    · rw [Finset.card_union_of_disjoint hdisj]; omega
  have hMwt : (∑ p ∈ S_mid, weight p) ≤ w_mid := hmid_wt S_mid fun p hp => by
    obtain ⟨hpR', hp2m⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, hnot4⟩ := Finset.mem_filter.mp hpR'
    obtain ⟨hpr, hp2, _, hrm, _⟩ := hsplit_info p hpS
    exact ⟨hpr, hp2, hnot4, hp2m, hrm⟩
  have hHwt : (∑ p ∈ S_hi, weight p) ≤ w_hi := hhi_wt S_hi fun p hp => by
    obtain ⟨hpR', hnot2⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hpR'
    obtain ⟨hpr, hp2, hltD, _, hrD⟩ := hsplit_info p hpS
    exact ⟨hpr, hp2, hnot2, hltD, hrD⟩
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlogpow (j : ℕ) : Real.log (((4 * D) ^ j : ℕ) : ℝ) = (j : ℝ) * t := by rw [Nat.cast_pow, Real.log_pow]
  have hq4pos : (0 : ℝ) < (((4 * D) ^ 4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (4 * D) ^ 4 by positivity)
  have hq4leR : (((4 * D) ^ 4 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRlo.le
  have hRleq5 : (R : ℝ) ≤ (((4 * D) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hRhi
  have hylo : 4 * t ≤ y := by
    have h := Real.log_le_log hq4pos hq4leR
    rw [hlogpow] at h; simpa only [Nat.cast_ofNat] using h
  have hyhi : y ≤ 5 * t := by
    have h := Real.log_le_log hR0 hRleq5
    rw [hlogpow] at h; simpa only [Nat.cast_ofNat] using h
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hpR1 : y - 7 / 3 < total R := hpR.1
  have hrem_ub : (∑ p ∈ E_ram, weight p) + (∑ p ∈ S_small, weight p) ≤ w_small + w_mid + w_hi := by
    linarith only [hS_split, hUwt, hMwt, hHwt]
  have hm := hmargin y t ht_lo hylo hyhi
  linarith only [hpR1, htotal_decomp, hI_ub, hrem_ub, hSC, hlog2, hm]

/-- Eliminates all `H1` `m > 475,000,000` with `h(-m) ≤ 66` (`k ≤ 7`). -/
theorem contra_h1 {m h : ℕ} (hm : 475000000 < m) (hh_le : h ≤ 66)
    (hcard : ∀ X : ℕ, Real.sqrt (m : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (m : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (m : ℝ)) + 1 / 2))
    (hpair5 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 5)
    (hsingle32 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 32) :
    False := by
  by_cases hDbig : 100280245065 ≤ m
  · exact contra_ge_D1 hDbig (by omega) hcard
  · have hlog0_ge : ((2135 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 475000000 : ℕ) : ℝ) :=
      log_ge_of_nat (4 * 475000000) 31 2135 100 (by norm_num) (by decide) (by norm_num)
    have hlog0_le : Real.log ((4 * 475000000 : ℕ) : ℝ) ≤ ((21373 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ) :=
      log_le_of_nat (4 * 475000000) 31 21373 1000 (by norm_num) (by decide) (by norm_num)
    have hsq0 : (21794 : ℝ) ≤ Real.sqrt ((475000000 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hC15 : (h : ℝ) * 15.4 * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have hhR : (h : ℝ) ≤ 66 := by exact_mod_cast hh_le
      have hbase : (h : ℝ) * 15.4 * Real.log ((4 * 475000000 : ℕ) : ℝ) ≤ Real.sqrt ((475000000 : ℕ) : ℝ) := by
        have h1 : (h : ℝ) * 15.4 * Real.log ((4 * 475000000 : ℕ) : ℝ) ≤
            (66 * 15.4) * (((21373 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) :=
          mul_le_mul (by linarith only [hhR]) hlog0_le
            ((by norm_num : (0 : ℝ) ≤ ((2135 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) (by norm_num)
        exact h1.trans ((by norm_num : ((66 * 15.4) * (((21373 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) : ℝ) ≤ 21794).trans hsq0)
      exact density_of_base (D0 := 475000000) (by norm_num) (by omega) (by positivity)
        ((by norm_num : (2 : ℝ) ≤ ((2135 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) hbase
    have ht_lo : (21.35 : ℝ) ≤ Real.log ((4 * m : ℕ) : ℝ) := by
      have hle : ((4 * 475000000 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast (show 4 * 475000000 ≤ 4 * m by omega)
      exact (by norm_num : (21.35 : ℝ) ≤ ((2135 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans
        (hlog0_ge.trans (Real.log_le_log (by positivity) hle))
    refine contra_small_core (D := m) (m := m) (k4 := 5) (C := 15.4) (t_lo := 21.35)
      (w_small := 2.95) (w_mid := 1.43) (w_hi := 0) hm (by omega) (fun _ h => h.2.2)
      (by norm_num) hC15 ht_lo (by norm_num) hcard hpair5
      (fun E hpr hc => sum_weight_card_le_17 hpr (by omega))
      (fun S hS => by
        have hSc : S.card ≤ 32 := hsingle32 S fun p hp =>
          ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.2.2⟩
        have hge : ∀ p ∈ S, 105 ≤ p := fun p hp => by
          have hnot4 := (hS p hp).2.2.1
          by_contra! hlt
          have : 4 * p ^ 4 ≤ 4 * 104 ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 4)
          omega
        calc (∑ p ∈ S, weight p) ≤ ∑ _p ∈ S, (0.0445 : ℝ) := Finset.sum_le_sum fun p hp => weight_le_105 (hge p hp)
          _ = (S.card : ℝ) * 0.0445 := by simp
          _ ≤ 32 * 0.0445 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by norm_num)
          _ ≤ 1.43 := by norm_num)
      (fun S hS => by
        have hmt : S = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => (hS p hp).2.2.1 (hS p hp).2.2.2.1
        simp [hmt])
      (fun y t ht hylo hyhi => by linarith only [ht, hylo, hyhi])

/-- Eliminates `H1` `k = 8` (`m ≥ 74,284,052,601`, `h(-m) ≤ 130`). -/
theorem contra_h1_k8 {m h : ℕ} (hm74 : 74284052601 ≤ m) (hh130 : h ≤ 130)
    (hcard : ∀ X : ℕ, Real.sqrt (m : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (m : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (m : ℝ)) + 1 / 2))
    (hpair7 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 7)
    (hsingle64 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 64) :
    False := by
  by_cases hDbig : 100280245065 ≤ m
  · exact contra_ge_D1 hDbig (by omega) hcard
  · have hlog0_ge : ((2641 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 74284052601 : ℕ) : ℝ) :=
      log_ge_of_nat (4 * 74284052601) 38 2641 100 (by norm_num) (by decide) (by norm_num)
    have hlog0_le : Real.log ((4 * 74284052601 : ℕ) : ℝ) ≤ ((2643 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) :=
      log_le_of_nat (4 * 74284052601) 38 2643 100 (by norm_num) (by decide) (by norm_num)
    have hsq0 : (272551 : ℝ) ≤ Real.sqrt ((74284052601 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hC70 : (h : ℝ) * 70 * Real.log ((4 * m : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) := by
      have hhR : (h : ℝ) ≤ 130 := by exact_mod_cast hh130
      have hbase : (h : ℝ) * 70 * Real.log ((4 * 74284052601 : ℕ) : ℝ) ≤ Real.sqrt ((74284052601 : ℕ) : ℝ) := by
        have h1 : (h : ℝ) * 70 * Real.log ((4 * 74284052601 : ℕ) : ℝ) ≤
            (130 * 70) * (((2643 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) :=
          mul_le_mul (by linarith only [hhR]) hlog0_le
            ((by norm_num : (0 : ℝ) ≤ ((2641 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) (by norm_num)
        exact h1.trans ((by norm_num : ((130 * 70) * (((2643 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) : ℝ) ≤ 272551).trans hsq0)
      exact density_of_base (D0 := 74284052601) (by norm_num) hm74 (by positivity)
        ((by norm_num : (2 : ℝ) ≤ ((2641 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) hbase
    have ht_lo : (26.41 : ℝ) ≤ Real.log ((4 * m : ℕ) : ℝ) := by
      have hle : ((4 * 74284052601 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast (show 4 * 74284052601 ≤ 4 * m by omega)
      exact (by norm_num : (26.41 : ℝ) ≤ ((2641 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans
        (hlog0_ge.trans (Real.log_le_log (by positivity) hle))
    refine contra_small_core (D := m) (m := m) (k4 := 7) (C := 70) (t_lo := 26.41)
      (w_small := 2.95) (w_mid := 1.04) (w_hi := 0) (by omega) (by omega) (fun _ h => h.2.2)
      (by norm_num) hC70 ht_lo (by norm_num) hcard hpair7
      (fun E hpr hc => sum_weight_card_le_17 hpr (by omega))
      (fun S hS => by
        have hSc : S.card ≤ 64 := hsingle64 S fun p hp =>
          ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.2.2⟩
        have hge : ∀ p ∈ S, 369 ≤ p := fun p hp => by
          have hnot4 := (hS p hp).2.2.1
          by_contra! hlt
          have : 4 * p ^ 4 ≤ 4 * 368 ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 4)
          omega
        calc (∑ p ∈ S, weight p) ≤ ∑ _p ∈ S, (0.0162 : ℝ) := Finset.sum_le_sum fun p hp => weight_le_369 (hge p hp)
          _ = (S.card : ℝ) * 0.0162 := by simp
          _ ≤ 64 * 0.0162 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by norm_num)
          _ ≤ 1.04 := by norm_num)
      (fun S hS => by
        have hmt : S = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => (hS p hp).2.2.1 (hS p hp).2.2.2.1
        simp [hmt])
      (fun y t ht hylo hyhi => by linarith only [ht, hylo, hyhi])

/-- Eliminates all `H2` `m > 475,000,000` with `h(-4m) ≤ 68` (`k ≤ 6`). -/
theorem contra_h2_k6 {m h : ℕ} (hm : 475000000 < m) (hh_le : h ≤ 68)
    (hcard : ∀ X : ℕ, Real.sqrt ((4 * m : ℕ) : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)) + 1 / 2))
    (hpair4 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 4)
    (hsingle16 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 16)
    (hsingle33 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < 4 * m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) → P.card ≤ 33) :
    False := by
  by_cases hDbig : 100280245065 ≤ 4 * m
  · exact contra_ge_D1 hDbig (by omega) hcard
  · have hlog0_ge : ((2274 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 1900000000 : ℕ) : ℝ) :=
      log_ge_of_nat (4 * 1900000000) 33 2274 100 (by norm_num) (by decide) (by norm_num)
    have hlog0_le : Real.log ((4 * 1900000000 : ℕ) : ℝ) ≤ ((2276 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) :=
      log_le_of_nat (4 * 1900000000) 33 2276 100 (by norm_num) (by decide) (by norm_num)
    have hsq0 : (43588 : ℝ) ≤ Real.sqrt ((1900000000 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hC28 : (h : ℝ) * 28 * Real.log ((4 * (4 * m) : ℕ) : ℝ) ≤ Real.sqrt ((4 * m : ℕ) : ℝ) := by
      have hhR : (h : ℝ) ≤ 68 := by exact_mod_cast hh_le
      have hbase : (h : ℝ) * 28 * Real.log ((4 * 1900000000 : ℕ) : ℝ) ≤ Real.sqrt ((1900000000 : ℕ) : ℝ) := by
        have h1 : (h : ℝ) * 28 * Real.log ((4 * 1900000000 : ℕ) : ℝ) ≤
            (68 * 28) * (((2276 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) :=
          mul_le_mul (by linarith only [hhR]) hlog0_le
            ((by norm_num : (0 : ℝ) ≤ ((2274 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) (by norm_num)
        exact h1.trans ((by norm_num : ((68 * 28) * (((2276 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) : ℝ) ≤ 43588).trans hsq0)
      exact density_of_base (D0 := 1900000000) (by norm_num) (by omega) (by positivity)
        ((by norm_num : (2 : ℝ) ≤ ((2274 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) hbase
    have ht_lo : (22.74 : ℝ) ≤ Real.log ((4 * (4 * m) : ℕ) : ℝ) := by
      have hle : ((4 * 1900000000 : ℕ) : ℝ) ≤ ((4 * (4 * m) : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * 1900000000 ≤ 4 * (4 * m) by omega)
      exact (by norm_num : (22.74 : ℝ) ≤ ((2274 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans
        (hlog0_ge.trans (Real.log_le_log (by positivity) hle))
    refine contra_small_core (D := 4 * m) (m := m) (k4 := 4) (C := 28) (t_lo := 22.74)
      (w_small := 2.95) (w_mid := 0.72) (w_hi := 0.04) (by omega) (by omega)
      (fun p h => (split_mul_four_iff h.1 h.2.1).mpr h.2.2)
      (by norm_num) hC28 ht_lo (by norm_num) hcard hpair4
      (fun E hpr hc => sum_weight_card_le_17 hpr (by omega))
      (fun S hS => by
        have hSc : S.card ≤ 16 := hsingle16 S fun p hp =>
          ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.2.2⟩
        have hge : ∀ p ∈ S, 105 ≤ p := fun p hp => by
          have hnot4 := (hS p hp).2.2.1
          by_contra! hlt
          have : 4 * p ^ 4 ≤ 4 * 104 ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 4)
          omega
        calc (∑ p ∈ S, weight p) ≤ ∑ _p ∈ S, (0.0445 : ℝ) := Finset.sum_le_sum fun p hp => weight_le_105 (hge p hp)
          _ = (S.card : ℝ) * 0.0445 := by simp
          _ ≤ 16 * 0.0445 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by norm_num)
          _ ≤ 0.72 := by norm_num)
      (fun S hS => by
        have hSc : S.card ≤ 33 := hsingle33 S fun p hp =>
          ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.2.2⟩
        have hge : ∀ p ∈ S, 10897 ≤ p := fun p hp => by
          have hnot2 := (hS p hp).2.2.1
          by_contra! hlt
          have : 4 * p ^ 2 ≤ 4 * 10896 ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
          omega
        calc (∑ p ∈ S, weight p) ≤ ∑ _p ∈ S, (0.0009 : ℝ) := Finset.sum_le_sum fun p hp => weight_le_10k (hge p hp)
          _ = (S.card : ℝ) * 0.0009 := by simp
          _ ≤ 33 * 0.0009 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by norm_num)
          _ ≤ 0.04 := by norm_num)
      (fun y t ht hylo hyhi => by linarith only [ht, hylo, hyhi])

/-- Eliminates all `H2` `m ≥ 1,108,717,203` with `h(-4m) ≤ 132` (`k = 7`). -/
theorem contra_h2_k7 {m h : ℕ} (hm : 1108717203 ≤ m) (hh_le : h ≤ 132)
    (hcard : ∀ X : ℕ, Real.sqrt ((4 * m : ℕ) : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)) + 1 / 2))
    (hpair5 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 4 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 5)
    (hsingle32 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) → P.card ≤ 32)
    (hsingle65 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p ∧ 4 * p ^ 2 < 4 * m ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) → P.card ≤ 65) :
    False := by
  by_cases hDbig : 100280245065 ≤ 4 * m
  · exact contra_ge_D1 hDbig (by omega) hcard
  · have hlog0_ge : ((2359 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 4434868812 : ℕ) : ℝ) :=
      log_ge_of_nat (4 * 4434868812) 34 2359 100 (by norm_num) (by decide) (by norm_num)
    have hlog0_le : Real.log ((4 * 4434868812 : ℕ) : ℝ) ≤ ((2361 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) :=
      log_le_of_nat (4 * 4434868812) 34 2361 100 (by norm_num) (by decide) (by norm_num)
    have hsq0 : (66594 : ℝ) ≤ Real.sqrt ((4434868812 : ℕ) : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have hC21 : (h : ℝ) * 21 * Real.log ((4 * (4 * m) : ℕ) : ℝ) ≤ Real.sqrt ((4 * m : ℕ) : ℝ) := by
      have hhR : (h : ℝ) ≤ 132 := by exact_mod_cast hh_le
      have hbase : (h : ℝ) * 21 * Real.log ((4 * 4434868812 : ℕ) : ℝ) ≤ Real.sqrt ((4434868812 : ℕ) : ℝ) := by
        have h1 : (h : ℝ) * 21 * Real.log ((4 * 4434868812 : ℕ) : ℝ) ≤
            (132 * 21) * (((2361 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) :=
          mul_le_mul (by linarith only [hhR]) hlog0_le
            ((by norm_num : (0 : ℝ) ≤ ((2359 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) (by norm_num)
        exact h1.trans ((by norm_num : ((132 * 21) * (((2361 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) : ℝ) ≤ 66594).trans hsq0)
      exact density_of_base (D0 := 4434868812) (by norm_num) (by omega) (by positivity)
        ((by norm_num : (2 : ℝ) ≤ ((2359 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog0_ge) hbase
    have ht_lo : (23.59 : ℝ) ≤ Real.log ((4 * (4 * m) : ℕ) : ℝ) := by
      have hle : ((4 * 4434868812 : ℕ) : ℝ) ≤ ((4 * (4 * m) : ℕ) : ℝ) := by
        exact_mod_cast (show 4 * 4434868812 ≤ 4 * (4 * m) by omega)
      exact (by norm_num : (23.59 : ℝ) ≤ ((2359 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans
        (hlog0_ge.trans (Real.log_le_log (by positivity) hle))
    refine contra_small_core (D := 4 * m) (m := m) (k4 := 5) (C := 21) (t_lo := 23.59)
      (w_small := 2.95) (w_mid := 1.21) (w_hi := 0.04) (by omega) (by omega)
      (fun p h => (split_mul_four_iff h.1 h.2.1).mpr h.2.2)
      (by norm_num) hC21 ht_lo (by norm_num) hcard hpair5
      (fun E hpr hc => sum_weight_card_le_17 hpr (by omega))
      (fun S hS => by
        have hSc : S.card ≤ 32 := hsingle32 S fun p hp =>
          ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.2.2⟩
        have hge : ∀ p ∈ S, 130 ≤ p := fun p hp => by
          have hnot4 := (hS p hp).2.2.1
          by_contra! hlt
          have : 4 * p ^ 4 ≤ 4 * 129 ^ 4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 4)
          omega
        calc (∑ p ∈ S, weight p) ≤ ∑ _p ∈ S, (0.0375 : ℝ) := Finset.sum_le_sum fun p hp => weight_le_130 (hge p hp)
          _ = (S.card : ℝ) * 0.0375 := by simp
          _ ≤ 32 * 0.0375 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by norm_num)
          _ ≤ 1.21 := by norm_num)
      (fun S hS => by
        have hSc : S.card ≤ 65 := hsingle65 S fun p hp =>
          ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.2.1, (hS p hp).2.2.2.2⟩
        have hge : ∀ p ∈ S, 16648 ≤ p := fun p hp => by
          have hnot2 := (hS p hp).2.2.1
          by_contra! hlt
          have : 4 * p ^ 2 ≤ 4 * 16647 ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
          omega
        calc (∑ p ∈ S, weight p) ≤ ∑ _p ∈ S, (0.0006 : ℝ) := Finset.sum_le_sum fun p hp => weight_le_16k (hge p hp)
          _ = (S.card : ℝ) * 0.0006 := by simp
          _ ≤ 65 * 0.0006 := mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by norm_num)
          _ ≤ 0.04 := by norm_num)
      (fun y t ht hylo hyhi => by linarith only [ht, hylo, hyhi])

/-- Unified exponential-tail contradiction for `D ≥ base * q^r ≥ 100,280,245,065`, `h ≤ H0 * 2^r`. -/
private theorem contra_exp_tail {D h r base q H0 sq0 sbase L0 : ℕ}
    (hDle : base * q ^ r ≤ D) (hbase : 100280245065 ≤ base) (hq : 1 ≤ q)
    (hh : h ≤ H0 * 2 ^ r) (hsq : sq0 ^ 2 ≤ base) (hsbase : sbase ^ 2 ≤ q) (hs7 : 7 ≤ sbase)
    (hL0_ge : 2 ≤ Real.log ((4 * base : ℕ) : ℝ))
    (hL0_le : Real.log ((4 * base : ℕ) : ℝ) ≤ (L0 : ℝ))
    (hlogq : Real.log (q : ℝ) ≤ 5) (h0 : 44 * H0 * L0 ≤ sq0) (hstep0 : 10 ≤ 5 * L0)
    (hcard : ∀ X : ℕ, Real.sqrt (D : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (D : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (D : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (D : ℝ)) + 1 / 2)) :
    False := by
  let D0 := base * q ^ r
  have hD0_ge : 100280245065 ≤ D0 := by
    have h1 : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    dsimp [D0]; nlinarith
  have hlogD0_le : Real.log ((4 * D0 : ℕ) : ℝ) ≤ (L0 : ℝ) + 5 * (r : ℝ) := by
    have hmul : ((4 * D0 : ℕ) : ℝ) = ((4 * base : ℕ) : ℝ) * ((q : ℝ) ^ r) := by
      dsimp [D0]; push_cast; ring
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h2 : (r : ℝ) * Real.log (q : ℝ) ≤ (r : ℝ) * 5 := mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg r)
    linarith only [hL0_le, h2]
  have hlogD0_ge : 2 ≤ Real.log ((4 * D0 : ℕ) : ℝ) := by
    have h1 : ((4 * base : ℕ) : ℝ) ≤ ((4 * D0 : ℕ) : ℝ) := by
      exact_mod_cast (show 4 * base ≤ 4 * D0 by have := Nat.one_le_pow r q (by omega); dsimp [D0]; nlinarith)
    exact hL0_ge.trans (Real.log_le_log (by positivity) h1)
  have hsqD0 : (sq0 : ℝ) * (sbase : ℝ) ^ r ≤ Real.sqrt (D0 : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hnat : (sq0 * sbase ^ r) ^ 2 ≤ D0 := by
      have hs2 : (sbase ^ r) ^ 2 = (sbase ^ 2) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      rw [mul_pow, hs2]
      exact Nat.mul_le_mul hsq (Nat.pow_le_pow_left hsbase r)
    exact_mod_cast hnat
  have hind : ∀ n : ℕ, 44 * (H0 * 2 ^ n) * (L0 + 5 * n) ≤ sq0 * sbase ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hlin : 2 * (L0 + 5 * (n + 1)) ≤ sbase * (L0 + 5 * n) := by nlinarith
      have hstep : 44 * (H0 * 2 ^ (n + 1)) * (L0 + 5 * (n + 1)) ≤
          sbase * (44 * (H0 * 2 ^ n) * (L0 + 5 * n)) := by
        rw [pow_succ]
        calc 44 * (H0 * (2 ^ n * 2)) * (L0 + 5 * (n + 1))
            = (44 * (H0 * 2 ^ n)) * (2 * (L0 + 5 * (n + 1))) := by ring
          _ ≤ (44 * (H0 * 2 ^ n)) * (sbase * (L0 + 5 * n)) := Nat.mul_le_mul_left _ hlin
          _ = sbase * (44 * (H0 * 2 ^ n) * (L0 + 5 * n)) := by ring
      calc 44 * (H0 * 2 ^ (n + 1)) * (L0 + 5 * (n + 1))
          ≤ sbase * (44 * (H0 * 2 ^ n) * (L0 + 5 * n)) := hstep
        _ ≤ sbase * (sq0 * sbase ^ n) := Nat.mul_le_mul_left sbase ih
        _ = sq0 * sbase ^ (n + 1) := by rw [pow_succ]; ring
  have hC44 : (h : ℝ) * 44 * Real.log ((4 * D : ℕ) : ℝ) ≤ Real.sqrt (D : ℝ) := by
    have hbaseR : (h : ℝ) * 44 * Real.log ((4 * D0 : ℕ) : ℝ) ≤ Real.sqrt (D0 : ℝ) := by
      have hhR : (h : ℝ) ≤ (H0 : ℝ) * (2 : ℝ) ^ r := by exact_mod_cast hh
      have h1 : (h : ℝ) * 44 * Real.log ((4 * D0 : ℕ) : ℝ) ≤ ((H0 : ℝ) * (2 : ℝ) ^ r) * 44 * ((L0 : ℝ) + 5 * (r : ℝ)) :=
        mul_le_mul (by linarith only [hhR]) hlogD0_le (by linarith only [hlogD0_ge]) (by positivity)
      have h2 : (44 : ℝ) * ((H0 : ℝ) * (2 : ℝ) ^ r) * ((L0 : ℝ) + 5 * (r : ℝ)) ≤ (sq0 : ℝ) * (sbase : ℝ) ^ r := by
        exact_mod_cast hind r
      linarith only [h1, h2, hsqD0]
    exact density_of_base (D0 := D0) (by omega) hDle (by positivity) hlogD0_ge hbaseR
  exact contra_universal_C44 (hD0_ge.trans hDle) hC44 hcard

/-- Eliminates all `H1` `k ≥ 9` (`m ≥ 74,284,052,601 * 67^(k-8)`, `h(-m) ≤ 2 + 2^(k-1)`). -/
theorem contra_h1_kge9 {m h k : ℕ} (hk : 9 ≤ k) (hm : 74284052601 * 67 ^ (k - 8) ≤ m)
    (hh_le : h ≤ 2 + 2 ^ (k - 1))
    (hcard : ∀ X : ℕ, Real.sqrt (m : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt (m : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt (m : ℝ)) + 1 / 2)) :
    False := by
  have hlog_ge : ((306 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) ≤ Real.log ((4 * 4977031524267 : ℕ) : ℝ) :=
    log_ge_of_nat (4 * 4977031524267) 44 306 10 (by norm_num) (by decide) (by norm_num)
  have hlog_le : Real.log ((4 * 4977031524267 : ℕ) : ℝ) ≤ ((31 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) :=
    log_le_of_nat (4 * 4977031524267) 44 31 1 (by norm_num) (by decide) (by norm_num)
  have hlog67 : Real.log (67 : ℝ) ≤ 5 := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h := log_le_pow2 (show (0 : ℝ) < 67 by norm_num) 6
    norm_num at h ⊢; linarith
  have hDle : 4977031524267 * 67 ^ (k - 9) ≤ m := by
    have hkr : k - 8 = (k - 9) + 1 := by omega
    rw [hkr, pow_succ'] at hm; linarith
  have hh : h ≤ 258 * 2 ^ (k - 9) := by
    have h2 : 2 ^ (k - 1) = 256 * 2 ^ (k - 9) := by
      have : k - 1 = (k - 9) + 8 := by omega
      rw [this, pow_add]; ring
    have h1 : 1 ≤ 2 ^ (k - 9) := Nat.one_le_pow _ 2 (by decide)
    omega
  exact contra_exp_tail (r := k - 9) (base := 4977031524267) (q := 67) (H0 := 258)
    (sq0 := 2230926) (sbase := 8) (L0 := 31) hDle (by decide) (by decide) hh
    (by norm_num) (by decide) (by decide)
    ((by norm_num : (2 : ℝ) ≤ ((306 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)).trans hlog_ge)
    (by simpa using hlog_le) hlog67 (by norm_num) (by decide) hcard

/-- Eliminates all `H2` `k ≥ 8` (`m ≥ 74,284,052,601 * 61^(k-8)`, `h(-4m) ≤ 4 + 2^k`). -/
theorem contra_h2_kge8 {m h k : ℕ} (hk : 8 ≤ k) (hm : 74284052601 * 61 ^ (k - 8) ≤ m)
    (hh_le : h ≤ 4 + 2 ^ k)
    (hcard : ∀ X : ℕ, Real.sqrt ((4 * m : ℕ) : ℝ) / 2 ≤ (X : ℝ) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + ((4 * m : ℕ) : ZMod p) = 0) →
      (P.card : ℝ) ≤ (h : ℝ) * ((97 / 60 : ℝ) * ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)) +
        (4 / 5 : ℝ) * Real.sqrt ((X : ℝ) / Real.sqrt ((4 * m : ℕ) : ℝ)) + 1 / 2)) :
    False := by
  have hlog_ge : ((2780 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log ((4 * 297136210404 : ℕ) : ℝ) :=
    log_ge_of_nat (4 * 297136210404) 40 2780 100 (by norm_num) (by decide) (by norm_num)
  have hlog_le : Real.log ((4 * 297136210404 : ℕ) : ℝ) ≤ ((28 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) :=
    log_le_of_nat (4 * 297136210404) 40 28 1 (by norm_num) (by decide) (by norm_num)
  have hlog61 : Real.log (61 : ℝ) ≤ 5 := by
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h := log_le_pow2 (show (0 : ℝ) < 61 by norm_num) 6
    norm_num at h ⊢; linarith
  have hDle : 297136210404 * 61 ^ (k - 8) ≤ 4 * m := by
    have := Nat.mul_le_mul_left 4 hm; linarith
  have hh : h ≤ 260 * 2 ^ (k - 8) := by
    have h2 : 2 ^ k = 256 * 2 ^ (k - 8) := by
      have hsub : k = (k - 8) + 8 := by omega
      calc 2 ^ k = 2 ^ ((k - 8) + 8) := congrArg (fun e : ℕ => (2 : ℕ) ^ e) hsub
        _ = 256 * 2 ^ (k - 8) := by rw [pow_add, Nat.mul_comm]; rfl
    have h1 : 1 ≤ 2 ^ (k - 8) := Nat.one_le_pow _ 2 (by decide)
    omega
  exact contra_exp_tail (r := k - 8) (base := 297136210404) (q := 61) (H0 := 260)
    (sq0 := 545102) (sbase := 7) (L0 := 28) hDle (by decide) (by decide) hh
    (by norm_num) (by decide) (by decide)
    ((by norm_num : (2 : ℝ) ≤ ((2780 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)).trans hlog_ge)
    (by simpa using hlog_le) hlog61 (by norm_num) (by decide) hcard

end A096017DetBridge

private lemma square_sum_mod_eight_ne_seven (a b c : ℕ) :
    (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have h : ∀ x y z : Fin 8, (x.val ^ 2 + y.val ^ 2 + z.val ^ 2) % 8 ≠ 7 := by decide
  have h0 := h ⟨a % 8, Nat.mod_lt _ (by decide)⟩
    ⟨b % 8, Nat.mod_lt _ (by decide)⟩ ⟨c % 8, Nat.mod_lt _ (by decide)⟩
  change ((a % 8) ^ 2 + (b % 8) ^ 2 + (c % 8) ^ 2) % 8 ≠ 7 at h0
  have hres := (((Nat.mod_modEq a 8).pow 2).add ((Nat.mod_modEq b 8).pow 2)).add
    ((Nat.mod_modEq c 8).pow 2)
  rw [show _ = _ from hres] at h0
  exact h0

private lemma partitions3_eq_zero_of_mod_eight (n : ℕ) (hn : n % 8 = 7) :
    OMA.S_oeis_a096017.partitions3 n = 0 := by
  unfold OMA.S_oeis_a096017.partitions3
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have heq := (Finset.mem_filter.mp ht).2.2.2
  exact square_sum_mod_eight_ne_seven _ _ _ (heq.symm ▸ hn)

private lemma no_term_gt_147456 {m : ℕ} (hm : 147456 < m) (h4 : ¬ 4 ∣ m)
    (hp : OMA.S_oeis_a096017.partitions3 m = 1) : False := by
  have h8ne7 : m % 8 ≠ 7 := by
    intro h7
    have := partitions3_eq_zero_of_mod_eight m h7
    omega
  have hgauss := GaussLowerBound.gauss_lower_bound m (by omega) h4 h8ne7
  by_cases h8 : m % 8 = 3
  · simp only [if_pos h8] at hgauss
    obtain ⟨k, h12, hk6, hk7, hk8⟩ := Binary12.bound hm h4
    have hsp := SignedDistinct096.signed_le_distinct_of_mod8_3 h8
    change (GaussLowerBound.signedRepsSet m).ncard ≤
      48 * OMA.S_oeis_a096017.partitions3 m + 6 * (SignedDistinct096.binary12RepsSet m).ncard at hsp
    change (SignedDistinct096.binary12RepsSet m).ncard ≤ 2 * 2 ^ k at h12
    by_cases hk9ge : 9 ≤ k
    · have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hcard : (CensusTheory.forms m).ncard ≤ 2 + 2 ^ (k - 1) := by
        change (GaussLowerBound.reducedFormsSet m).ncard ≤ 2 + 2 ^ (k - 1)
        omega
      exact A096017DetBridge.contra_h1_kge9 hk9ge (hk8 (by omega)) hcard
        (fun X hX P hP => by
          have h := CensusTheory.count_split_rows (by omega) (Or.inr (by omega)) hX P hP
          simpa [mul_div_assoc] using h)
    · by_cases hk8eq : k = 8
      · subst hk8eq
        have hm74 : 74284052601 ≤ m := by simpa using hk8 le_rfl
        have hcard130 : (CensusTheory.forms m).ncard ≤ 130 := by
          change (GaussLowerBound.reducedFormsSet m).ncard ≤ 130
          norm_num at h12
          omega
        exact A096017DetBridge.contra_h1_k8 hm74 hcard130
          (fun X hX P hP => by
            have h := CensusTheory.count_split_rows (by omega) (Or.inr (by omega)) hX P hP
            simpa [mul_div_assoc] using h)
          (fun P hP => by
            have hlt := CensusTheory.pair_count_of_le (n := 65) (by omega) (Or.inl ⟨h8, by omega⟩) P hP
            nlinarith)
          (fun P hP => by
            have hlt := CensusTheory.single_count_of_le (n := 65) (by omega) (Or.inl ⟨h8, by omega⟩) P hP
            omega)
      · have hk7le : k ≤ 7 := by omega
        have h2k : 2 ^ k ≤ 128 := (Nat.pow_le_pow_right (by decide) hk7le).trans (by decide)
        have hcard66 : (CensusTheory.forms m).ncard ≤ 66 := by
          change (GaussLowerBound.reducedFormsSet m).ncard ≤ 66
          omega
        by_cases hmid : m ≤ 4502884
        · have hk5le : k ≤ 5 := by
            by_contra! h6
            have := hk6 (by omega)
            omega
          have h2k32 : 2 ^ k ≤ 32 := (Nat.pow_le_pow_right (by decide) hk5le).trans (by decide)
          have hcard18 : (CensusTheory.forms m).ncard ≤ 18 := by
            change (GaussLowerBound.reducedFormsSet m).ncard ≤ 18
            omega
          exact A095812HighSieve.mid_range_false hm hmid (fun P hP => by
            have hlt := CensusTheory.single_count_of_le (n := 9) (by omega) (Or.inl ⟨h8, by omega⟩) P hP
            omega)
        · by_cases hhi : m ≤ 475000000
          · exact A095812HighSieve.high_range_false (by omega) hhi (fun P hP => by
              have hlt := CensusTheory.single_count_of_le (n := 33) (by omega) (Or.inl ⟨h8, by omega⟩) P hP
              omega)
          · exact A096017DetBridge.contra_h1 (m := m) (by omega) hcard66
              (fun X hX P hP => by
                have h := CensusTheory.count_split_rows (by omega) (Or.inr (by omega)) hX P hP
                simpa [mul_div_assoc] using h)
              (fun P hP => by
                have hlt := CensusTheory.pair_count_of_le (n := 33) (by omega) (Or.inl ⟨h8, by omega⟩) P hP
                nlinarith)
              (fun P hP => by
                have hlt := CensusTheory.single_count_of_le (n := 33) (by omega) (Or.inl ⟨h8, by omega⟩) P hP
                omega)
  · have hmod4 : m % 4 = 1 ∨ m % 4 = 2 := by omega
    simp only [if_neg h8] at hgauss
    obtain ⟨k, hsum, hk6, hk7, hk8⟩ := Binary12.bound_sum hm hmod4
    have hsp := SignedDistinct096.signed_le_distinct_add_binaries m
    change (GaussLowerBound.signedRepsSet m).ncard ≤
      48 * OMA.S_oeis_a096017.partitions3 m +
      3 * (SignedDistinct096.binaryRepsSet m).ncard +
      6 * (SignedDistinct096.binary12RepsSet m).ncard at hsp
    change 3 * (SignedDistinct096.binaryRepsSet m).ncard +
      6 * (SignedDistinct096.binary12RepsSet m).ncard ≤ 12 * 2 ^ k at hsum
    have hcard : (CensusTheory.forms (4 * m)).ncard ≤ 4 + 2 ^ k := by
      change (GaussLowerBound.reducedFormsSet (4 * m)).ncard ≤ 4 + 2 ^ k
      omega
    by_cases hk8ge : 8 ≤ k
    · exact A096017DetBridge.contra_h2_kge8 hk8ge (hk8 hk8ge) hcard
        (fun X hX P hP => by
          have h := CensusTheory.count_split_rows (by omega) (Or.inl (by omega)) hX P hP
          simpa [mul_div_assoc] using h)
    · by_cases hk7eq : k = 7
      · subst hk7eq
        have hm7 : 1108717203 ≤ m := hk7 le_rfl
        have hc132 : (CensusTheory.forms (4 * m)).ncard ≤ 132 := by omega
        exact A096017DetBridge.contra_h2_k7 hm7 hc132
          (fun X hX P hP => by
            have h := CensusTheory.count_split_rows (by omega) (Or.inl (by omega)) hX P hP
            simpa [mul_div_assoc] using h)
          (fun P hP => by
            have hlt := CensusTheory.pair_count_of_le (n := 33) (by omega) (Or.inr ⟨hmod4, by omega⟩) P hP
            nlinarith)
          (fun P hP => by
            have hlt := CensusTheory.single_count_of_le (n := 33) (by omega) (Or.inr ⟨hmod4, by omega⟩) P hP
            omega)
          (fun P hP => by
            have hlt := CensusTheory.single_count_four_of_le (n := 66) (by omega) hmod4 (by omega) P hP
            omega)
      · have hk6le : k ≤ 6 := by omega
        have h2k64 : 2 ^ k ≤ 64 := (Nat.pow_le_pow_right (by decide) hk6le).trans (by decide)
        have hc68 : (CensusTheory.forms (4 * m)).ncard ≤ 68 := by omega
        by_cases hmid : m ≤ 4502884
        · have hk5le : k ≤ 5 := by
            by_contra! h6
            have := hk6 (by omega)
            omega
          have h2k32 : 2 ^ k ≤ 32 := (Nat.pow_le_pow_right (by decide) hk5le).trans (by decide)
          have hc36 : (CensusTheory.forms (4 * m)).ncard ≤ 36 := by omega
          exact A095812HighSieve.mid_range_false hm hmid (fun P hP => by
            have hlt := CensusTheory.single_count_of_le (n := 9) (by omega) (Or.inr ⟨hmod4, by omega⟩) P hP
            omega)
        · by_cases hhi : m ≤ 475000000
          · exact A095812HighSieve.high_range_false (by omega) hhi (fun P hP => by
              have hlt := CensusTheory.single_count_of_le (n := 17) (by omega) (Or.inr ⟨hmod4, by omega⟩) P hP
              omega)
          · exact A096017DetBridge.contra_h2_k6 (m := m) (by omega) hc68
              (fun X hX P hP => by
                have h := CensusTheory.count_split_rows (by omega) (Or.inl (by omega)) hX P hP
                simpa [mul_div_assoc] using h)
              (fun P hP => by
                have hlt := CensusTheory.pair_count_of_le (n := 17) (by omega) (Or.inr ⟨hmod4, by omega⟩) P hP
                nlinarith)
              (fun P hP => by
                have hlt := CensusTheory.single_count_of_le (n := 17) (by omega) (Or.inr ⟨hmod4, by omega⟩) P hP
                omega)
              (fun P hP => by
                have hlt := CensusTheory.single_count_four_of_le (n := 34) (by omega) hmod4 (by omega) P hP
                omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a096017.main := by
  ext n
  change (¬ 4 ∣ n ∧ OMA.S_oeis_a096017.partitions3 n = 1) ↔ _
  have hlisted : n ∈ ({14, 21, 26, 29, 30, 35, 38, 41, 42, 45, 46, 49, 50, 53, 54, 59, 61, 65, 66,
      70, 75, 78, 81, 83, 91, 93, 106, 107, 109, 113, 114, 115, 118, 121, 133, 137, 139, 142, 145,
      147, 153, 157, 162, 169, 171, 178, 190, 198, 202, 205, 211, 214, 219, 226, 235, 243, 253, 258,
      262, 265, 277, 283, 289, 291, 298, 307, 313, 323, 331, 337, 358, 363, 379, 387, 397, 403, 418,
      427, 438, 442, 445, 457, 466, 498, 499, 505, 547, 562, 577, 603, 643, 723, 793, 883, 907, 1003,
      1227, 1243, 1387, 1411, 1467, 1507} : Set ℕ) → n ≤ 2062 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  constructor
  · rintro ⟨h4, hp⟩
    by_cases hle : n ≤ 2062
    · exact (Low096017.low_exact n hle).mp ⟨h4, hp⟩
    · by_cases hmid : n ≤ 147456
      · exact (Low096017.low_tail n (by omega) hmid h4 hp).elim
      · exact (no_term_gt_147456 (by omega) h4 hp).elim
  · intro hn
    exact (Low096017.low_exact n (hlisted hn)).mpr hn
