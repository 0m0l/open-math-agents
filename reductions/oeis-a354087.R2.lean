import OMAStatements.S_oeis_a354087

/-!
# A354087, descent at small divisors and finite paths of odd integers

Source: Scott R. Shannon, https://oeis.org/A354087 .
Credit: @Cameron-Lyons (Codex, gpt-6.3-astra).

The entry starts with 1 and 3. The least unused compatible neighbor
rule starts after those seeds, as in the statement. Compatibility
requires a gcd above one and a single common binary digit equal to one.

I use the even recurrence criterion and several elementary lemmas from
@jh005479-sudo (R1) and @KagariLinghuasdo (R1.H1.R1), reproduced here
because this reduction imports only the statement. The observation of
@connoranderson in PR 273241 that one can bound missing digits below
the scale of the successor is important. I prove a weaker quadratic
bound with repeated residues. The argument below works for every fixed
odd divisor greater than one, with no order restriction on two.

On an odd tail I prove the following.

* At a multiple of a fixed divisor, the predecessor eventually exceeds
  the successor by any prescribed factor. Also the second successor
  must eventually be smaller than the multiple.
* Every sufficiently late step beats all compatible positive even
  integers, including ones used before the odd tail.
* Arbitrarily large minima of tails therefore start paths satisfying
  the arithmetic conditions below.

For the first conclusion let x be the multiple and y a compatible
neighbor with successor at least x. Suppose y is at most a bounded
multiple of the successor of x. Up to the binary length of y, the
missing digits of x form a bounded set containing the positive digits
of y. If x is very large compared to y, use y as a small multiple of
their gcd. Otherwise remove a leading block from each, writing
x = a*2^k - d and y = b*2^k + f. A gap in the marked positions makes
a*f + b*d = a*y - b*x small enough, with bounded coefficients.
The low digits of the two summands cannot cancel to arbitrarily high
order at two. Shift this positive combination away from the marked
positions, and multiply it by a bounded coefficient. Subtracting the
result from x preserves compatibility with y while prescribing a
block of digits. The resulting number has to be visited. At its own
visit it forces a bounded, missing even number, a contradiction.

H1 and H2 ask for descent on finite paths starting at specified pairs.
The length may depend on the pair. For a fixed start and length the
conditions involve finitely many choices. Every odd x greater than one
has the compatible even neighbor x times its leading binary place.
Neither question requires the original sequence, the initial segment,
or a claim about any particular prime recurring. Both remain open.
-/

namespace OMA.R_oeis_a354087_R2

open Finset OMA.S_oeis_a354087

/-! ## Recurrence, freshness and even visits -/

-- Adapted from R1.H1.R1 by @KagariLinghuasdo.
-- The following recurrence and freshness lemmas are reproduced from R1 by
-- @jh005479-sudo. That file declares them private.
private theorem two_part (x : ℕ) (hx : 0 < x) :
    ∃ s u : ℕ, x = 2^s*u ∧ u%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2 = 1
    · exact ⟨0, x, by simp, odd⟩
    · obtain ⟨s, u, he, hu⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨s+1, u, ?_, hu⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← he]; omega

/-- An inverse to the odd part modulo a binary place, obtained by lifting one bit. -/
private theorem inverse_odd (u L : ℕ) (hu : u%2 = 1) :
    ∃ v q : ℕ, u*v = 1 + 2^L*q := by
  induction L with
  | zero => exact ⟨1, u-1, by simp; omega⟩
  | succ L ih =>
    obtain ⟨v, q, h⟩ := ih
    by_cases even : q%2 = 0
    · refine ⟨v, q/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*(q/2)=q by omega, h]
    · refine ⟨v+2^L, (q+u)/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*((q+u)/2)=q+u by omega,
          Nat.mul_add u, h, Nat.mul_add, Nat.mul_comm u (2^L), Nat.add_assoc]

private theorem bit_at (s u : ℕ) (hu : u%2 = 1) : (2^s*u).testBit s = true := by
  simpa [hu] using Nat.testBit_mul_two_pow_add_eq u 0 s

private theorem common_bit {x y s L : ℕ} (hx : x < 2^L)
    (hbit : x.testBit s = true) (hy : y%2^L = 2^s) :
    y &&& x = 2^s := by
  have le : y &&& x < 2^L := Nat.lt_of_le_of_lt Nat.and_le_right hx
  rw [← Nat.mod_eq_of_lt le, Nat.and_mod_two_pow, hy, Nat.mod_eq_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : s = j
  · subst j; simp [Nat.testBit_and, hbit]
  · simp [Nat.testBit_and, h]

private theorem count_power (s : ℕ) : popcount (2^s) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := s) (m := 1) (by decide) (by decide)
  rw [Nat.mul_one] at h
  have one : Nat.digits 2 1 = [1] := by decide
  rw [popcount, h, one, List.count_append, List.count_replicate]
  rfl

/-- Every vertex x>1 has arbitrarily large eligible multiples. -/
private theorem candidates (x B : ℕ) (hx : 1 < x) :
    ∃ y : ℕ, B < y ∧ 1 < y.gcd x ∧ popcount (y &&& x) = 1 := by
  obtain ⟨s,u,he,odd⟩ := two_part x (by omega)
  let L := x+1
  have limit : x < 2^L := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n := L))
  have pw := Nat.pow_pos (by decide : 0<2) (n := s)
  have uu : 1 ≤ u := by omega
  have small : 2^s < 2^L := by
    have le := Nat.mul_le_mul_left (2^s) uu
    rw [Nat.mul_one, ← he] at le
    omega
  obtain ⟨v,q,hv⟩ := inverse_odd u L odd
  let w := v + 2^L*(B+1)
  have adj : x*w = 2^s + (2^s*q + x*(B+1))*2^L := by
    dsimp [w]
    calc
      _ = 2^s*(u*v) + x*(2^L*(B+1)) := by rw [← Nat.mul_assoc, ← he, Nat.mul_add]
      _ = _ := by rw [hv, Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
  have modw : x*w % 2^L = 2^s := by
    rw [adj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  have bound : B < x*w := by
    have pL : 1 ≤ 2^L := Nat.two_pow_pos _
    have wl := Nat.mul_le_mul_right (B+1) pL
    have wb : B+1 ≤ w := by dsimp [w]; omega
    have out := Nat.mul_le_mul_right w (show 1 ≤ x by omega)
    omega
  refine ⟨x*w, bound, ?_, ?_⟩
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (show x ∣ x*w from ⟨w,rfl⟩)]
    exact hx
  · rw [common_bit limit (he ▸ bit_at s u odd) modw, count_power]

private theorem within_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

private theorem fresh (l : List ℕ) (hl : 1 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < (next l).gcd (l.headD 0) ∧
      popcount (next l &&& l.headD 0) = 1 := by
  obtain ⟨y, big, common, bit⟩ := candidates (l.headD 0) l.sum hl
  have eligible : y ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1} :=
    ⟨by omega, fun h => (Nat.not_le_of_lt big) (within_sum h), common, bit⟩
  exact Nat.sInf_mem ⟨y, eligible⟩

private theorem least {l : List ℕ} {v : ℕ} (hv : 0 < v) (unused : v ∉ l)
    (g : 1 < v.gcd (l.headD 0)) (b : popcount (v &&& l.headD 0) = 1) : next l ≤ v := by
  apply Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1})
  exact ⟨hv, unused, g, b⟩

private theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨pos, _, g, _⟩ := fresh (terms k) ih
    exact Nat.lt_of_lt_of_le g (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))

private theorem head_mem (i j : ℕ) (h : i ≤ j) : (terms i).headD 0 ∈ terms j := by
  induction h with
  | refl => cases i <;> simp [terms]
  | step j ih => exact List.mem_cons_of_mem _ ih

private theorem distinct {i j : ℕ} (lt : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    apply (fresh (terms j) (heads j)).2.1
    change (terms j.succ).headD 0 ∈ terms j
    rw [← he]
    exact head_mem i j (by omega)

/-- An injective natural-valued sequence eventually leaves every bounded interval. -/
private theorem escapes (B : ℕ) : ∃ K, ∀ j : ℕ, K ≤ j → B ≤ (terms j).headD 0 := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨K, hk⟩ := ih
    by_cases hit : ∃ i, (terms i).headD 0 = B
    · obtain ⟨i, hi⟩ := hit
      refine ⟨K+i+1, fun j hj => ?_⟩
      have ne := distinct (show i < j by omega)
      have lo := hk j (by omega)
      omega
    · refine ⟨K, fun j hj => ?_⟩
      have lo := hk j hj
      have ne : (terms j).headD 0 ≠ B := fun e => hit ⟨j,e⟩
      omega

private theorem of_history {v j : ℕ} (h : v ∈ terms j) (hv : 1 < v) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  induction j with
  | zero =>
    change v ∈ [3,1] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨0, by change 3 = v; omega⟩
  | succ j ih =>
    change v ∈ next (terms j) :: terms j at h
    rcases List.mem_cons.mp h with he | he
    · exact ⟨j+1, he.symm⟩
    · exact ih he

private theorem two_gc {x y : ℕ} (hx : 0 < x) (he : 2 ∣ x) (hf : 2 ∣ y) : 1 < x.gcd y :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd he hf)

private theorem even_power {k : ℕ} (hk : 0 < k) : 2 ∣ 2^k :=
  dvd_pow_self 2 (by omega)

private theorem seen_from_neighbors {v : ℕ} (hv : 1 < v) (even : 2 ∣ v)
    (hn : ∀ K : ℕ, ∃ j ≥ K, 2 ∣ ((terms j).headD 0) ∧ popcount (v &&& ((terms j).headD 0)) = 1) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  obtain ⟨K,hK⟩ := escapes (v+1)
  obtain ⟨j,hj,he,hbits⟩ := hn K
  by_contra hnot
  have unused : v ∉ terms j := fun h => hnot (of_history h hv)
  have hle := least (by omega : 0 < v) unused (two_gc (by omega) even he) hbits
  have hlarge := hK (j+1) (by omega)
  change v+1 ≤ next (terms j) at hlarge
  omega

private theorem late_of_large {P : ℕ → Prop} (large : ∀ B, ∃ v ≥ B, (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) ∧ P v) :
    ∀ K, ∃ j ≥ K, P (((terms j).headD 0)) := by
  intro K
  let bound := ∑ i ∈ Finset.range K, ((terms i).headD 0)
  obtain ⟨v,hv,⟨j,rfl⟩,hp⟩ := large (bound+1)
  refine ⟨j, ?_, hp⟩
  by_contra! h
  have hl : ((terms j).headD 0) ≤ bound :=
    Finset.single_le_sum (f := fun j : ℕ => (terms j).headD 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
  dsimp only at hv
  omega

private theorem member_above {j k : ℕ} (h : ((terms j).headD 0) = 2^k) (hk : 1 < k) : ((2^k+2) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  let x := ((terms (j+1)).headD 0)
  obtain ⟨hx,unused,g,bits⟩ := fresh (terms j) (heads j)
  change 1 < x.gcd (((terms j).headD 0)) at g
  change popcount (x &&& ((terms j).headD 0)) = 1 at bits
  rw [h] at g bits
  have even : 2 ∣ x := by
    by_contra hn
    have cop : x.Coprime (2^k) := Nat.prime_two.coprime_pow_of_not_dvd hn
    rw [cop.gcd_eq_one] at g
    omega
  have hbit : x.testBit k = true := by
    rw [Nat.and_two_pow] at bits
    cases hh : x.testBit k with
    | true => rfl
    | false => simp [hh,popcount] at bits
  have hpx : 2^k ≤ x := by
    by_contra! hl
    have := Nat.testBit_lt_two_pow hl
    simp_all
  have hne : x ≠ 2^k := by
    intro hn
    apply unused
    change x ∈ terms j
    rw [hn, ← h]
    exact head_mem j j le_rfl
  have hp := even_power (by omega : 0 < k)
  have hpos := Nat.two_pow_pos k
  by_cases already : 2^k+2 ∈ terms j
  · exact of_history already (by omega)
  · have hb : (2^k+2).testBit k = true := by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow]
      · rfl
      · exact (by simpa using (Nat.pow_lt_pow_right (by decide : 1<2) hk))
    have he : 2 ∣ 2^k+2 := dvd_add hp (dvd_refl 2)
    have hbits : popcount ((2^k+2) &&& ((terms j).headD 0))=1 := by
      rw [h,Nat.and_two_pow,hb]; simpa using count_power k
    have hl := least (by omega : 0<2^k+2) already
      (two_gc (by omega) he (show 2 ∣ ((terms j).headD 0) by simpa only [h] using hp)) hbits
    change x ≤ 2^k+2 at hl
    exact ⟨j+1, show x=2^k+2 by omega⟩

private theorem high_or {k r : ℕ} (hr : r < 2^k) : 2^k+r = 2^k ||| r := by
  simpa using Nat.two_pow_add_eq_or_of_lt hr 1

private theorem ignore_high {v r k : ℕ} (hv : v < 2^k) (hr : r < 2^k) :
    v &&& (2^k+r) = v &&& r := by
  rw [high_or hr, Nat.and_or_distrib_left, Nat.and_two_pow, Nat.testBit_lt_two_pow hv]
  simp

private theorem even_seen_of_powers (powers : ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0))) :
    ∀ v : ℕ, 1 < v → 2 ∣ v → (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have bitone (v : ℕ) (hv : 1<v) (even : 2 ∣ v) (one : v.testBit 1 = true) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    apply seen_from_neighbors hv even
    apply late_of_large (P := fun x => 2 ∣ x ∧ popcount (v &&& x) = 1)
    intro B
    obtain ⟨k, hk, j, hj⟩ := powers (v+B+2)
    have hbig := Nat.lt_two_pow_self (n := k)
    have hk1 : 1 < k := by omega
    have hpow := even_power (by omega : 0<k)
    refine ⟨2^k+2, by omega, member_above hj hk1, dvd_add hpow (dvd_refl _), ?_⟩
    rw [ignore_high (by omega) (by omega)]
    change popcount (v &&& 2^1) = 1
    rw [Nat.and_two_pow, one]
    decide
  intro v hv even
  cases hbit : v.testBit 1 with
  | true => exact bitone v hv even hbit
  | false =>
    obtain ⟨s,u,hu,hodd⟩ := two_part v (by omega)
    have hsbit : v.testBit s = true := hu ▸ bit_at s u hodd
    have hs : 1 < s := by
      by_contra! hn
      rcases (by omega : s=0 ∨ s=1) with rfl | rfl
      · simp at hu; omega
      · simp_all
    have hp : 2 < 2^s := by simpa using Nat.pow_lt_pow_right (by decide : 1<2) hs
    let r := 2^s+2
    have hre : 2 ∣ r := dvd_add (even_power (by omega)) (dvd_refl 2)
    have hrbit : r.testBit 1 = true := by
      dsimp [r]; rw [high_or hp, Nat.testBit_or, show (2:ℕ).testBit 1 = true by decide]; simp
    have hvand : v &&& r = 2^s := by
      dsimp [r]; rw [high_or hp, Nat.and_or_distrib_left, Nat.and_two_pow, hsbit]
      change _ ||| (v &&& 2^1) = 2^s
      rw [Nat.and_two_pow, hbit]; simp
    apply seen_from_neighbors hv even
    apply late_of_large (P := fun x => 2 ∣ x ∧ popcount (v &&& x) = 1)
    intro B
    let k := v+r+B+1
    have hk : v+r+B < k := by dsimp [k]; omega
    have hbig := Nat.lt_two_pow_self (n := k)
    have hvr : v < 2^k := by omega
    have hrr : r < 2^k := by omega
    have he : 2 ∣ 2^k+r := dvd_add (even_power (by omega)) hre
    have hb : (2^k+r).testBit 1=true := by rw [high_or hrr, Nat.testBit_or, hrbit]; simp
    exact ⟨2^k+r, by omega, bitone _ (by omega) he hb, he,
      by rw [ignore_high hvr hrr,hvand]; exact count_power s⟩

private theorem low_pivot {j : ℕ} (even : 2 ∣ ((terms j).headD 0)) :
    ∃ s : ℕ, 0 < s ∧ (((terms j).headD 0)).testBit s = true ∧ ((2^s) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have hw : 1 < ((terms j).headD 0) := heads j
  obtain ⟨s,u,he,hu⟩ := two_part (((terms j).headD 0)) (by omega)
  have hs : 0<s := by
    by_contra! h
    have hzero : s = 0 := by omega
    rw [hzero, pow_zero, one_mul] at he
    omega
  have hbit : (((terms j).headD 0)).testBit s = true := he ▸ bit_at s u hu
  have hp : 1 < 2^s := Nat.one_lt_two_pow (by omega)
  refine ⟨s, hs, hbit, ?_⟩
  by_cases already : 2^s ∈ terms j
  · exact of_history already hp
  have hb : popcount (2^s &&& ((terms j).headD 0))=1 := by rw [Nat.two_pow_and, hbit]; simpa using count_power s
  have hl := least (by omega : 0<2^s) already (two_gc (by omega) (even_power hs) even) hb
  refine ⟨j+1, Nat.le_antisymm hl ?_⟩
  by_contra! hlt
  obtain ⟨_,_,_,hnext⟩ := fresh (terms j) (heads j)
  change popcount (((terms (j+1)).headD 0) &&& ((terms j).headD 0))=1 at hnext
  have hrem : ((terms j).headD 0) % 2^s = 0 := Nat.mod_eq_zero_of_dvd (he ▸ dvd_mul_right _ _)
  have hx : ((terms (j+1)).headD 0) &&& ((terms j).headD 0) < 2^s := lt_of_le_of_lt Nat.and_le_left hlt
  have hz : ((terms (j+1)).headD 0) &&& ((terms j).headD 0) = 0 := by
    rw [← Nat.mod_eq_of_lt hx, Nat.and_mod_two_pow, hrem, Nat.and_zero]
  rw [hz] at hnext
  contradiction

open Filter in
private theorem powers_of_even_recurrence (evens : ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0)) :
    ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  classical
  intro K
  by_contra notFound
  have bounded : ∀ k ≥ K, ¬((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := fun k hk hv => notFound ⟨k,hk,hv⟩
  let R (s : ℕ) := ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0) ∧ (((terms j).headD 0)).testBit s = true
  have avoid (s : ℕ) (hr : ¬ R s) : ∀ᶠ j : ℕ in atTop, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s = false := by
    dsimp [R] at hr
    push Not at hr
    obtain ⟨B,hB⟩ := hr
    filter_upwards [eventually_ge_atTop B] with j hj he
    simpa using hB j hj he
  have hseen (s : ℕ) (hs : 0 < s) (hr : R s) : ((2^s) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    apply seen_from_neighbors (Nat.one_lt_two_pow (by omega)) (even_power hs)
    intro B
    obtain ⟨j,hj,he,hb⟩ := hr B
    exact ⟨j,hj,he,by rw [Nat.two_pow_and,hb]; simpa using count_power s⟩
  have pivot : ∃ s < K, 0 < s ∧ R s := by
    by_contra! none
    have clean : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Finset.Ico 1 K, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s = false := by
      apply (eventually_all_finset _).mpr
      exact fun s hs => avoid s (none s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1)
    obtain ⟨B,hB⟩ := eventually_atTop.mp clean
    obtain ⟨j,hj,he⟩ := evens B
    obtain ⟨s,hs,hbit,hvisit⟩ := low_pivot he
    by_cases hK : K ≤ s
    · exact bounded s hK hvisit
    · have hfalse := hB j hj s (Finset.mem_Ico.mpr ⟨hs,by omega⟩) he
      simp_all
  obtain ⟨s,hsK,hs,hsR⟩ := pivot
  have vanish (k : ℕ) (hk : K ≤ k) :
      ∀ᶠ j : ℕ in atTop, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit k = false :=
    avoid k (fun hr => bounded k hk (hseen k (by omega) hr))
  have masks (k t : ℕ) (hk : K ≤ k) (ht : k<t) :
      (((2^s ||| 2^k) ||| 2^t) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    let v := (2^s ||| 2^k) ||| 2^t
    have ve : 2 ∣ v := by
      apply Nat.dvd_of_mod_eq_zero
      have hz : v.testBit 0 = false := by simp [v, ne_of_gt hs,
        show k ≠ 0 by omega, show t ≠ 0 by omega]
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hz
      omega
    have vp : 1 < v := by
      have hb : v.testBit s = true := by simp [v, Nat.testBit_two_pow]
      have hi : 2^s ≤ v := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hb
      exact lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hi
    apply seen_from_neighbors vp ve
    intro B
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((vanish k hk).and (vanish t (by omega)))
    obtain ⟨j,hj,he,hb⟩ := hsR (max B T)
    obtain ⟨hk0,ht0⟩ := hT j (by omega)
    refine ⟨j,by omega,he,?_⟩
    change popcount (((2^s ||| 2^k) ||| 2^t) &&& ((terms j).headD 0))=1
    rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left]
    simp only [Nat.and_two_pow, hb, hk0 he, ht0 he, Bool.toNat_true, Bool.toNat_false,
      one_mul, zero_mul, Nat.or_zero]
    exact count_power s
  apply bounded K (le_refl _)
  apply hseen K (by omega)
  apply late_of_large (P := fun x => 2 ∣ x ∧ x.testBit K = true)
  intro B
  let t := K+B+1
  let v := (2^s ||| 2^K) ||| 2^t
  have ht : K<t ∧ B<t := by dsimp [t]; omega
  have hb : v.testBit t = true := by simp [v,Nat.testBit_two_pow]
  have hi : 2^t ≤ v := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hb
  have hz : v.testBit 0 = false := by simp [v, ne_of_gt hs,
    show K ≠ 0 by omega, show t ≠ 0 by omega]
  simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hz
  refine ⟨v, by have := Nat.lt_two_pow_self (n := t); omega, masks K t le_rfl ht.1,
    Nat.dvd_of_mod_eq_zero (by omega), ?_⟩
  simp [v,Nat.testBit_two_pow]

private theorem positive_pop {n : ℕ} (hn : 0<n) : 0 < popcount n := by
  have hh := Nat.getLast_digit_ne_zero 2 hn.ne'
  have hm := List.getLast_mem (l := Nat.digits 2 n) (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hlt := Nat.digits_lt_base (by decide : 1<2) hm
  have he : (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne') = 1 := by omega
  exact List.count_pos_iff.mpr (he ▸ hm)

private theorem odd_pop_one {n : ℕ} (ho : n%2=1) (hc : popcount n=1) : n=1 := by
  by_contra hn
  have hpos : 0<n := by omega
  have hhalf : 0<n/2 := by omega
  have hh := positive_pop hhalf
  unfold popcount at hc hh
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<2) hpos.ne', ho, List.count_cons_self] at hc
  omega

private theorem no_shared_high {j t : ℕ} (h : Odd (((terms j).headD 0))) (h' : Odd (((terms (j+1)).headD 0))) (ht : 0<t) :
    ¬((((terms j).headD 0)).testBit t=true ∧ (((terms (j+1)).headD 0)).testBit t=true) := by
  obtain ⟨_,_,_,hc⟩ := fresh (terms j) (heads j)
  change popcount (((terms (j+1)).headD 0) &&& ((terms j).headD 0)) = 1 at hc
  have ho : (((terms (j+1)).headD 0) &&& ((terms j).headD 0))%2=1 := by
    apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.odd_iff.mp h, Nat.odd_iff.mp h']
    decide
  have he := odd_pop_one ho hc
  intro ⟨hb,hb'⟩
  have ht1 := congrArg (fun z : ℕ => z.testBit t) he
  have hf : (1:ℕ).testBit t=false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow ht.ne')
  change (((terms (j+1)).headD 0) &&& ((terms j).headD 0)).testBit t = (1:ℕ).testBit t at ht1
  rw [Nat.testBit_and,hb,hb',hf] at ht1
  contradiction

private theorem force_at {v j : ℕ} (hv : 1<v) (late : v<((terms (j+1)).headD 0)) (g : 1<v.gcd (((terms j).headD 0)))
    (hbits : popcount (v &&& ((terms j).headD 0))=1) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  by_contra! never
  have hnot : v ∉ terms j := by
    intro hm
    obtain ⟨i,hi⟩ := of_history hm hv
    exact never ⟨i,hi⟩
  exact (Nat.not_le.mpr late) (least (by omega) hnot g hbits)

/-- The binary expansion of a sum of distinct powers of two records exactly its summands. -/
private theorem bit_of_mask (S : Finset ℕ) (k : ℕ) :
    (∑ i ∈ S, (2:ℕ)^i).testBit k = true ↔ k ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

private theorem mask_one_intersection {S : Finset ℕ} {x a : ℕ}
    (one : ∀ k : ℕ, (k ∈ S ∧ x.testBit k = true) ↔ k = a) :
    popcount ((∑ i ∈ S, (2:ℕ)^i) &&& x) = 1 := by
  have h : (∑ i ∈ S, (2:ℕ)^i) &&& x = 2^a := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bit_of_mask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact (one k).trans eq_comm
  rw [h, count_power]

private theorem maximum_early (K : ℕ) :
    ∃ B : ℕ, 1 < B ∧ ∀ j < K, (terms j).headD 0 ≤ B := by
  refine ⟨(∑ j ∈ range K, (terms j).headD 0)+2,by omega,fun j hj => ?_⟩
  exact (single_le_sum (f := fun j => (terms j).headD 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans (Nat.le_add_right ..)

private theorem proportional_neighbor {y v p : ℕ} (hp : 1 < p) (hv : 0 < v)
    (pv : p ∣ v) (py : p ∣ y) : 1 < v.gcd y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd pv py))

private theorem common_large (j : ℕ) : 1 < ((terms j).headD 0).gcd ((terms (j+1)).headD 0) := by
  rw [Nat.gcd_comm]
  exact (fresh (terms j) (heads j)).2.2.1

private theorem missing_even {B : ℕ} (tail : ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∃ M : ℕ, 1 < M ∧ ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := by
  obtain ⟨M,hM,bound⟩ := maximum_early B
  refine ⟨M,hM,fun v hv he => ?_⟩
  rintro ⟨j,rfl⟩
  by_cases h : j < B
  · exact hv.not_ge (bound j h)
  exact Nat.not_even_iff_odd.mpr (tail j (by omega)) (even_iff_two_dvd.mpr he)

-- Residue construction from @KagariLinghuasdo.
private theorem multiples_at_residue {u L r : ℕ} (hu : 1 < u) (ho : u%2=1) (hr : r < 2^L) (B : ℕ) :
    ∃ v > B, u ∣ v ∧ v % 2^L = r := by
  obtain ⟨a,b,ha⟩ := inverse_odd u L ho
  let z := r*a+2^L*(B+1)
  have eqn : u*z = r + (r*b+u*(B+1))*2^L := by
    calc
      u*z = r*(u*a)+u*(B+1)*2^L := by dsimp [z]; ring
      _ = _ := by rw [ha]; ring
  have hz : B < z := by
    have := Nat.mul_le_mul_right (B+1) (Nat.two_pow_pos L)
    dsimp [z]; omega
  exact ⟨u*z, lt_of_lt_of_le hz (Nat.le_mul_of_pos_left _ (by omega)), dvd_mul_right _ _,
    by rw [eqn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

-- Indexing and injectivity from @jh005479-sudo.
private theorem lengths (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem at_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_reverse' (j := 2) (by rw [lengths]; omega)]
  change ((terms k)[0]?).getD 0 = (terms k).headD 0
  cases terms k <;> rfl

private theorem pos_index {i j : ℕ} (h : a (i+1) = a (j+1)) : i = j := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [at_head] at h
      change 1 = _ at h
      have := heads j
      omega
  | succ i =>
    cases j with
    | zero =>
      rw [at_head] at h
      change _ = 1 at h
      have := heads i
      omega
    | succ j =>
      rw [at_head, at_head] at h
      rcases Nat.lt_trichotomy i j with lt | eq | gt
      · exact False.elim (distinct lt h)
      · rw [eq]
      · exact False.elim (distinct gt h.symm)

-- Passage from all evens to all odd targets by @KagariLinghuasdo.
private theorem odd_seen_from_evens (evenHits : ∀ v : ℕ, 1 < v → 2 ∣ v → (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)))
    {u : ℕ} (hu : 1<u) (ho : u%2=1) : (u ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have bit : ∃ s : ℕ, 0<s ∧ u.testBit s = true := by
    by_contra! none
    have eq1 : u=1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero => simp [Nat.testBit_zero, ho]
      | succ k =>
        have hz := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k+1 ≠ 0))
        simp [none _ (by omega : 0 < k+1), hz]
    omega
  obtain ⟨s,hs,hbit⟩ := bit
  let L := u+1
  have hsmall : u<2^L := by dsimp [L]; have := Nat.lt_two_pow_self (n := u+1); omega
  have hlow : 2^s ≤ u := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hbit
  have late : ∀ K : ℕ, ∃ j ≥ K, u ∣ ((terms j).headD 0) ∧ ((terms j).headD 0) % 2^L=2^s := by
    apply late_of_large (P := fun x => u ∣ x ∧ x%2^L=2^s)
    intro B
    obtain ⟨x,hx,hd,hres⟩ := multiples_at_residue hu ho (lt_of_le_of_lt hlow hsmall) (B+1)
    have hmod := Nat.mod_mod_of_dvd x (even_power (show 0<L by dsimp [L]; omega))
    rw [hres, Nat.mod_eq_zero_of_dvd (even_power hs)] at hmod
    exact ⟨x,by omega,evenHits x (by omega) (Nat.dvd_of_mod_eq_zero hmod.symm), hd,hres⟩
  obtain ⟨K,hK⟩ := escapes (u+1)
  obtain ⟨j,hj,hd,hres⟩ := late K
  by_contra never
  have unused : u ∉ terms j := fun hm => never (of_history hm hu)
  have hg : 1 < u.gcd (((terms j).headD 0)) := by rw [Nat.gcd_eq_left_iff_dvd.mpr hd]; exact hu
  have hbit' : popcount (u &&& ((terms j).headD 0))=1 := by
    rw [Nat.and_comm, common_bit hsmall hbit hres, count_power]
  have hle := least (by omega : 0<u) unused hg hbit'
  have hbig := hK (j+1) (by omega)
  change u+1 ≤ next (terms j) at hbig
  omega

theorem finish_by_evens (recur : ∀ B, ∃ j ≥ B, 2 ∣ (terms j).headD 0) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have hits := even_seen_of_powers (powers_of_even_recurrence recur)
  change (∀ ⦃n : ℕ⦄, 1 ≤ n → 1 ≤ a n) ∧
    (∀ ⦃i : ℕ⦄, 1 ≤ i → ∀ ⦃j : ℕ⦄, 1 ≤ j → a i = a j → i = j) ∧
    (∀ ⦃v : ℕ⦄, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ a n = v)
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    cases i with
    | zero => decide
    | succ i => exact Nat.le_of_lt ((at_head i) ▸ heads i)
  · intro i hi j hj eq
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by omega)
    exact congrArg Nat.succ (pos_index eq)

  · intro v hv
    by_cases one : v = 1
    · exact ⟨1,le_rfl,one.symm⟩
    have seen : v ∈ Set.range (fun j : ℕ => (terms j).headD 0) := by
      by_cases ev : 2 ∣ v
      · exact hits _ (by omega) ev
      exact odd_seen_from_evens hits (by omega) (by omega)
    obtain ⟨i,hi⟩ := seen
    exact ⟨i+2,by omega,(at_head i).trans hi⟩

/-! ## Gaps and binary digits -/

/-- A bounded set of marked positions leaves a gap even if its required
length is specified as a function of its starting point. -/
private theorem gap_bound (r m : ℕ) (f : ℕ → ℕ) :
    ∃ b : ℕ, ∀ S : Finset ℕ, S.card ≤ r → ∃ s ∈ Icc m b,
      ∀ i ∈ S, i < s ∨ s + f s < i := by
  induction r generalizing m with
  | zero =>
    refine ⟨m, fun S h => ⟨m, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩⟩
    simp [card_eq_zero.mp (by omega : S.card = 0)]
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih (m + f m + 1)
    refine ⟨max b m, fun S size => ?_⟩
    by_cases h : ∀ i ∈ S, i < m ∨ m + f m < i
    · exact ⟨m, mem_Icc.mpr ⟨le_rfl, le_max_right ..⟩, h⟩
    push Not at h
    obtain ⟨j,hj,_,hj'⟩ := h
    obtain ⟨s,hs,hh⟩ := hb (S.erase j) (by rw [card_erase_of_mem hj]; omega)
    obtain ⟨lo,hi⟩ := mem_Icc.mp hs
    refine ⟨s,mem_Icc.mpr ⟨by omega,by omega⟩,fun i hS => ?_⟩
    by_cases eq : i = j
    · exact Or.inl (by omega)
    exact hh _ (mem_erase.mpr ⟨eq,hS⟩)

private theorem clean_low {x a b : ℕ}
    (gap : ∀ i : ℕ, a ≤ i → i < b → x.testBit i ≠ true) :
    x % 2^b < 2^a := by
  let z := x % 2^b
  by_contra! large
  have nz : z ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) large).ne'
  have hi : z.log2 < b := (Nat.log2_lt nz).mpr (Nat.mod_lt _ (Nat.two_pow_pos b))
  have lo : a ≤ z.log2 := by
    by_contra! small
    exact (Nat.not_lt.mpr large) ((Nat.log2_lt nz).mp small)
  have t := Nat.testBit_log2 nz
  change (x % 2^b).testBit z.log2 = true at t
  exact gap _ lo hi (by simpa [Nat.testBit_mod_two_pow,hi] using t)

/-- Binary negation below a power of two complements all positive bits of odd x. -/
private theorem opposite {L x i : ℕ} (hx : x < 2^L) (odd : x%2=1)
    (pos : 0 < i) (hi : i < L) :
    (2^L-x).testBit i = !(x.testBit i) := by
  have h := Nat.testBit_two_pow_sub_succ (show x-1 < 2^L by omega) i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h
  have eq : (x-1).testBit i = x.testBit i := by
    cases i with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (x-1)/2 = x/2 by omega]
  simpa [hi,eq] using h

private theorem carry_free {d w i : ℕ} (hd : d.testBit i = true)
    (clear : ∀ k : ℕ, d.testBit k = true → w.testBit k = false) :
    (d+w).testBit i = true := by
  let A := d.bitIndices.toFinset
  let B := w.bitIndices.toFinset
  have ab : Disjoint A B := by
    rw [disjoint_left]
    intro k hk hk'
    have h := clear k (by simpa [A] using hk)
    simp [B,h] at hk'
  have fill (x : ℕ) : ∑ j ∈ x.bitIndices.toFinset, 2^j = x := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    simp
  have add : (∑ j ∈ A ∪ B, 2^j) = d+w := by
    rw [sum_union ab,fill d,fill w]
  rw [← add,bit_of_mask,mem_union]
  exact Or.inl (by simpa [A] using hd)

/-! ## Bounding the number of missing positions -/

private theorem weighted_holes {p : ℕ} (hp : 1 < p) (ho : Odd p)
    (S : Finset ℕ) (size : p*p < S.card) (a : ℕ) :
    ∃ U ⊆ S, p ∣ 2^a + ∑ i ∈ U, (2:ℕ)^i := by
  obtain ⟨v,hv,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := range p) (f := fun i => 2^i % p) (n := p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))) (by simpa using size)
  let T := S.filter fun i => 2^i % p = v
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by change p < T.card at many; omega)
  have cop : Nat.Coprime (2^u) p := (Nat.coprime_two_left.mpr ho).pow_left _
  obtain ⟨w,_,hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hp
  let z := (p-1)*2^a
  have cancel : 2^a + z ≡ 0 [MOD p] := by
    dsimp [z]
    rw [show 2^a+(p-1)*2^a=p*2^a by
      rw [← one_add_mul, Nat.add_sub_of_le (show 1 ≤ p by omega)]]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  let k := w*z % p
  have hk : k ≤ T.card := (Nat.mod_lt _ (by omega : 0<p)).le.trans many.le
  obtain ⟨U,hU,card⟩ := exists_subset_card_eq hk
  have hweights : (∑ i ∈ U, (2:ℕ)^i) ≡ U.card * 2^u [MOD p] := by
    have cols : ∀ i ∈ U, 2^i ≡ 2^u [MOD p] := fun i hi =>
      ((mem_filter.mp (hU hi)).2).trans ((mem_filter.mp hu).2).symm
    clear hU card
    induction U using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i U hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm (U.card * 2^u)]
      exact (cols i (by simp)).add (ih (fun t ht => cols _ (by simp [ht])))
  have inv : 2^u*w ≡ 1 [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hp] using hw
  have km : k ≡ w*z [MOD p] := by simp [k,Nat.ModEq]
  have km' := km.mul_right (2^u)
  rw [show w*z*2^u=2^u*w*z by ring] at km'
  rw [card] at hweights
  refine ⟨U,hU.trans (filter_subset ..),Nat.modEq_zero_iff_dvd.mp ?_⟩
  have hz := hweights.trans (km'.trans (inv.mul_right z))
  rw [one_mul] at hz
  exact (hz.add_left _).trans cancel

/-- This weaker version of the bound from @connoranderson in PR 273241
uses repeated residues. The uniform estimate here suffices. -/
private theorem sparse_at_rise {j p L M : ℕ} (hp : 1 < p) (po : Odd p)
    (div : p ∣ (terms j).headD 0)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (low : 2^L ≤ (terms (j+1)).headD 0)
    (a : ℕ) (ha : 0 < a) (haL : a < L) (haM : M < 2^a)
    (active : ((terms j).headD 0).testBit a = true)
    (S : Finset ℕ)
    (holes : ∀ i ∈ S, 0 < i ∧ i < L ∧ ((terms j).headD 0).testBit i = false) :
    S.card ≤ p*p := by
  by_contra! big
  obtain ⟨U,hU,hd⟩ := weighted_holes hp po S big a
  have na : a ∉ U := fun h => Bool.noConfusion (active.symm.trans (holes a (hU h)).2.2)
  let A := insert a U
  let v := ∑ i ∈ A, (2:ℕ)^i
  have hv : p ∣ v := by simpa [v,A,sum_insert na] using hd
  have above : 2^a ≤ v := single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _)
    (mem_insert_self a U)
  have upper : v < 2^L := by
    apply Nat.geomSum_lt (by decide : 2 ≤ 2)
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact haL
    exact (holes _ (hU hi)).2.1
  have bits : popcount (v &&& (terms j).headD 0) = 1 := by
    apply mask_one_intersection (a := a)
    intro k
    constructor
    · rintro ⟨hk,hs⟩
      rcases mem_insert.mp hk with eq|hk
      · exact eq
      rw [(holes k (hU hk)).2.2] at hs
      contradiction
    rintro rfl
    exact ⟨mem_insert_self ..,active⟩
  have even : 2 ∣ v := by
    apply dvd_sum
    intro k hk
    apply even_power
    rcases mem_insert.mp hk with rfl|hk
    · exact ha
    exact (holes _ (hU hk)).1
  have gt : 1 < v := (Nat.one_lt_two_pow ha.ne').trans_le above
  exact bound v (haM.trans_le above) even (force_at gt (upper.trans_le low)
    (hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hv div))) bits)

/-! ## Controlling carries and the valuation at two -/

/-- At a sufficiently long gap in both inputs, bounded linear
combinations have zero in the last place of the gap. -/
private theorem clear_product {d f a b i C : ℕ} (small : a+b < 2^C)
    (gap : ∀ k : ℕ, i-C ≤ k → k ≤ i → d.testBit k = true ∨ f.testBit k = true → False) :
    (a*d+b*f).testBit i = false := by
  have hd : d % 2^(i+1) < 2^(i-C) :=
    clean_low (fun k hk hk' hb => gap k hk (by omega) (.inl hb))
  have hf : f % 2^(i+1) < 2^(i-C) :=
    clean_low (fun k hk hk' hb => gap k hk (by omega) (.inr hb))
  have h : (a*d+b*f) % 2^(i+1) < 2^i := by
    rw [Nat.add_mod,Nat.mul_mod a,Nat.mul_mod b]
    by_cases le : C ≤ i
    · apply lt_of_le_of_lt (Nat.mod_le ..)
      apply lt_of_le_of_lt (Nat.add_le_add (Nat.mod_le ..) (Nat.mod_le ..))
      calc
        _ ≤ a*2^(i-C) + b*2^(i-C) :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mod_le ..) hd.le)
            (Nat.mul_le_mul (Nat.mod_le ..) hf.le)
        _ < 2^C * 2^(i-C) := by
          rw [← Nat.add_mul]
          exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
        _ = _ := by rw [← pow_add,Nat.add_sub_of_le le]
    · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ C),pow_zero] at hd hf
      simp [Nat.eq_zero_of_le_zero (by omega : d % 2^(i+1) ≤ 0),
        Nat.eq_zero_of_le_zero (by omega : f % 2^(i+1) ≤ 0)]
  simpa [Nat.testBit_mod_two_pow] using Nat.testBit_eq_false_of_lt h

private theorem separated_shifts (r m C : ℕ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ r →
      ∃ s ∈ Icc m B, ∀ d f : ℕ, (∀ k, d.testBit k = true ∨ f.testBit k = true → k ∈ S) →
        ∀ a b : ℕ, a+b < 2^C →
        ∀ i ∈ S, ((a*d+b*f)*2^s).testBit i = false := by
  obtain ⟨B,hB⟩ := gap_bound (r*r) m (fun _ => C)
  refine ⟨B,fun S hS => ?_⟩
  let D := (S ×ˢ S).image (fun u => u.1-u.2)
  have size : D.card ≤ r*r := card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hS hS)
  obtain ⟨s,hs,g⟩ := hB D size
  refine ⟨s,hs,fun d f sup a b small i hi => ?_⟩
  rw [Nat.testBit_mul_two_pow]
  by_cases si : s ≤ i
  · have clear : (a*d+b*f).testBit (i-s) = false := by
      apply clear_product small
      intro k hk lk hk'
      have sub : i-k ∈ D := mem_image.mpr ⟨(i,k),mem_product.mpr ⟨hi,sup k hk'⟩,rfl⟩
      have z : i-k < s ∨ s+C < i-k := g _ sub
      omega
    simp [clear]
  simp [si]

/-- Positive sums prevent cancellation in a low gap. Thus the
valuation at two is uniformly bounded even if the integers grow. -/
private theorem small_valuation (r C : ℕ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ r →
      ∀ d f : ℕ, (∀ k, d.testBit k = true ∨ f.testBit k = true → k ∈ S) →
      d%2 = 1 → ∀ a b : ℕ, 0 < a → a+b < 2^C →
        ∃ t u : ℕ, t ≤ B ∧ u%2 = 1 ∧ a*d+b*f = 2^t*u := by
  obtain ⟨B,hB⟩ := gap_bound r 1 (fun _ => C)
  refine ⟨B+C,fun S size d f sup od a b pa small => ?_⟩
  obtain ⟨s,hs,g⟩ := hB S size
  obtain ⟨lo,hi⟩ := mem_Icc.mp hs
  have missing (k : ℕ) (hk : s ≤ k) (lk : k < s+C) (u : d.testBit k = true ∨ f.testBit k = true) :
      False := by
    have h : k < s ∨ s+C < k := g k (sup k u)
    omega
  let m := 2^(s+C)
  have hd : d % m < 2^s := clean_low (fun k h l e => missing k h l (.inl e))
  have hf : f % m < 2^s := clean_low (fun k h l e => missing k h l (.inr e))
  have dm : 0 < d % m := by
    have h := Nat.mod_mod_of_dvd d (even_power (show 0 < s+C by omega))
    change d%m%2 = d%2 at h
    omega
  have lt : a*(d%m) + b*(f%m) < m := calc
    _ ≤ (a+b)*2^s := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left a hd.le) (Nat.mul_le_mul_left b hf.le)
    _ < 2^C*2^s := Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
    _ = _ := by unfold m; rw [← pow_add,add_comm]
  have res : 0 < (a*d+b*f) % m := by
    rw [Nat.mod_eq_of_modEq
        (show a*d+b*f ≡ a*(d%m) + b*(f%m) [MOD m] by
          exact (Nat.ModEq.mul_left a (by simp [Nat.ModEq])).add
            (Nat.ModEq.mul_left b (by simp [Nat.ModEq]))) lt]
    exact Nat.add_pos_left (Nat.mul_pos pa dm) _
  obtain ⟨t,u,eq,odd⟩ := two_part (a*d+b*f) (lt_of_lt_of_le res (Nat.mod_le ..))
  refine ⟨t,u,?_,odd,eq⟩
  by_contra! bad
  have div : m ∣ a*d+b*f := by
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : s+C ≤ t)) _
  have := Nat.mod_eq_zero_of_dvd div
  omega

/-! ## An adjustable block of digits -/

/-- Choose a small multiple of an odd step to leave exactly one
in a block of p consecutive digits, starting at position n. -/
private theorem dial (x n : ℕ) {p u : ℕ} (hp : 1 < p) (ou : u%2=1) :
    ∃ j < 2^p, ∀ v : ℕ, v + 2^n*(u*j) = x → (v/2^n) % 2^p = 1 := by
  let m := 2^p
  let z := x/2^n + m - 1
  have big : 1 < m := Nat.one_lt_two_pow (by omega)
  have cop : Nat.Coprime u m :=
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ou)).pow_left p).symm
  obtain ⟨w,_,hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop big
  have iw : u*w ≡ 1 [MOD m] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt big] using hw
  let j := w*z%m
  have red : j ≡ w*z [MOD m] := by simp [Nat.ModEq,j]
  have prod : u*j ≡ z [MOD m] := by
    have g := red.mul_left u
    rw [← mul_assoc] at g
    simpa only [one_mul] using g.trans (iw.mul_right z)
  refine ⟨j,Nat.mod_lt _ (by omega : 0 < m),fun v hv => ?_⟩
  have eq : v/2^n + u*j = x/2^n := by
    rw [← hv, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have h : v/2^n + u*j ≡ 1 + z [MOD m] := by
    rw [eq,show 1+z = x/2^n + m from Nat.add_sub_of_le (big.le.trans (Nat.le_add_left ..))]
    simp [Nat.ModEq]
  exact Nat.mod_eq_of_modEq (Nat.ModEq.add_right_cancel prod h) big

private theorem clean_block {v p n : ℕ} (op : p%2=1)
    (clean : (v/2^n)%2^p = 1) :
    popcount ((p*2^n) &&& v) = 1 := by
  have small : p < 2^p := Nat.lt_two_pow_self
  have one : p &&& (v/2^n) = 1 := by
    have lt : p &&& (v/2^n) < 2^p := lt_of_le_of_lt Nat.and_le_left small
    rw [← Nat.mod_eq_of_lt lt,Nat.and_mod_two_pow,clean,Nat.mod_eq_of_lt small]
    simp [op]
  let e := (p*2^n) &&& v
  have hi : e/2^n = 1 := by
    rw [show e = (p*2^n) &&& v by rfl,Nat.and_div_two_pow,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact one
  have lo : e%2^n = 0 := by
    rw [show e = (p*2^n) &&& v by rfl,Nat.and_mod_two_pow,Nat.mul_mod_left,Nat.zero_and]
  have eq := Nat.mod_add_div e (2^n)
  rw [lo,hi,mul_one,zero_add] at eq
  change popcount e = 1
  rw [←eq,count_power]

/-- A shift avoiding all marked digits, followed by a choice of a
small factor, clears a prescribed block. The bound on e is independent
of the actual digit positions. -/
private theorem adjust (r M : ℕ) {p : ℕ} (hp : 1 < p) (po : Odd p) (h : ℕ) :
    ∃ R : ℕ, ∀ S : Finset ℕ, S.card ≤ r → ∀ a b d f x : ℕ,
      0 < a → a+b ≤ 3*2^h → d%2 = 1 →
      (∀ i, d.testBit i = true ∨ f.testBit i = true → i ∈ S) →
      R * (a*d+b*f) < x →
      ∃ w e : ℕ, 2*w < x ∧ 2 ∣ w ∧ p ∣ w ∧ (a*d+b*f) ∣ w ∧
        (∀ i ∈ S, w.testBit i = false) ∧
        M < e ∧ e ≤ R ∧ 2 ∣ e ∧ p ∣ e ∧ popcount (e &&& (x-w)) = 1 := by
  let C := (2^p*p+1)*(3*2^h)
  obtain ⟨B,hB⟩ := separated_shifts r (M+1) C
  obtain ⟨K,hK⟩ := small_valuation r C
  let R := 2*(2^p*p)*2^B + p*2^(B+K)
  refine ⟨R,fun S size a b d f x pa ab od sup short => ?_⟩
  have hC : a+b < 2^C := lt_of_le_of_lt
    (ab.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2^p*p+1))) Nat.lt_two_pow_self
  obtain ⟨t,u,tk,ou,eq⟩ := hK S size d f sup od a b pa hC
  obtain ⟨s,hs,avoid⟩ := hB S size
  obtain ⟨sm,sb⟩ := mem_Icc.mp hs
  have op := Nat.odd_iff.mp po
  have pu : (p*u)%2=1 := by rw [Nat.mul_mod,op,ou]
  obtain ⟨j,hj,shape⟩ := dial x (s+t) hp pu
  let w := (j*p*(a*d+b*f))*2^s
  let e := p*2^(s+t)
  have tiny : 2*w < x := by
    apply lt_of_le_of_lt _ short
    have le : 2*(j*p)*2^s ≤ R :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p hj.le))
        (Nat.pow_le_pow_right (by decide : 0 < 2) sb)).trans (Nat.le_add_right ..)
    calc
      2*w = 2*(j*p)*2^s*(a*d+b*f) := by unfold w; ring
      _ ≤ _ := Nat.mul_le_mul_right _ le
  have we : 2 ∣ w := dvd_mul_of_dvd_right (even_power (by omega : 0 < s)) _
  have wp : p ∣ w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  have wt : (a*d+b*f) ∣ w := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have clear : ∀ i ∈ S, w.testBit i = false := by
    have lim : j*p*a+j*p*b < 2^C := by
      rw [← Nat.mul_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul
        ((Nat.mul_le_mul_right p hj.le).trans (Nat.le_succ _)) ab) Nat.lt_two_pow_self
    dsimp [w]
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (j*p) b]
    exact avoid d f sup _ _ lim
  have sm' : M < 2^(s+t) := lt_trans (by omega : M < s+t) Nat.lt_two_pow_self
  have em : M < e := sm'.trans_le (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  have er : e ≤ R := (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add sb tk))).trans (Nat.le_add_left ..)
  refine ⟨w,e,tiny,we,wp,wt,clear,em,er,dvd_mul_of_dvd_right
    (even_power (by omega : 0 < s+t)) _,dvd_mul_right ..,clean_block op (shape _ ?_)⟩
  have wf : 2^(s+t)*(p*u*j) = w := by unfold w; rw [eq,pow_add]; ring
  rw [wf,Nat.sub_add_cancel (by omega : w ≤ x)]

/-! ## Positive linear combinations from two leading blocks -/

/-- Removing the matched leading blocks from x and y gives a small
positive multiple of every common divisor. Only the low marked digits
enter with positive coefficients. -/
private theorem trim_pair (r : ℕ) (R : ℕ → ℕ) :
    ∃ B : ℕ, ∀ L x y D : ℕ, B < L →
      x + D = 2^L → D < 2^L → y < 2^L → y%2=1 →
      ∀ S : Finset ℕ, S.card ≤ r →
        (∀ i, D.testBit i = true ∨ y.testBit i = true → i ∈ S) →
        ∃ h ≤ B, ∃ a b d f : ℕ,
          0 < a ∧ a+b ≤ 3*2^h ∧ d%2=1 ∧
          (∀ i, d.testBit i = true ∨ f.testBit i = true → i ∈ S) ∧
          a*y = b*x + (a*d+b*f) ∧ R h * (a*d+b*f) < x := by
  let g := fun h => R h * (3*2^h) + 1
  obtain ⟨B,hB⟩ := gap_bound r 0 g
  refine ⟨B,fun L x y D large hx hD hF odd S size sup => ?_⟩
  obtain ⟨h,hh,gap⟩ := hB (S.image fun i => L-i) (card_image_le.trans size)
  have hb : h ≤ B := (mem_Icc.mp hh).2
  let k := L-h
  have kg : g h < k := by
    have mem := sup 0 (.inr (Nat.mod_two_eq_one_iff_testBit_zero.mp odd))
    have hole : L-0 < h ∨ h+g h < L-0 := gap (L-0) (mem_image.mpr ⟨0,mem,rfl⟩)
    dsimp [k]; omega
  have length : 2^h * 2^k = 2^L := by rw [← pow_add,show h+k=L by dsimp [k]; omega]
  have top : D/2^k < 2^h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rwa [length])
  have top' : y/2^k < 2^h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rwa [length])
  let d := D%2^k
  let f := y%2^k
  let a := y/2^k
  let b := 2^h - D/2^k
  have b0 : 0 < b := Nat.sub_pos_of_lt top
  have ble : b ≤ 2^h := Nat.sub_le ..
  have ab : a+b ≤ 3*2^h := by dsimp [a]; omega
  have eqX : x+d = b*2^k := by
    have u := Nat.mod_add_div D (2^k)
    rw [mul_comm (2^k)] at u
    dsimp [d,b]
    rw [Nat.sub_mul,length]
    omega
  have eqY : y = a*2^k + f := by
    simpa only [a,f,mul_comm (2^k),add_comm] using (Nat.mod_add_div y (2^k)).symm
  have odd' : f%2=1 := (Nat.mod_mod_of_dvd y (even_power (show 0 < k by omega))).trans odd
  have stay : ∀ i, d.testBit i = true ∨ f.testBit i = true → i ∈ S := by
    intro i bit
    simp only [d,f,Nat.testBit_mod_two_pow,Bool.and_eq_true] at bit
    exact sup i (bit.imp And.right And.right)
  refine ⟨h,hb,b,a,f,d,b0,by omega,odd',fun i bit => stay i bit.symm,?_,?_⟩
  · calc
      b*y = a*(b*2^k)+b*f := by rw [eqY]; ring
      _ = _ := by rw [← eqX]; ring
  have lo (i : ℕ) (l : k-g h ≤ i) (u : i < k)
      (bit : D.testBit i = true ∨ y.testBit i = true) : False := by
    have miss : L-i < h ∨ h+g h < L-i := gap (L-i) (mem_image.mpr ⟨i,sup i bit,rfl⟩)
    dsimp [k] at l u; omega
  have smallD : d < 2^(k-g h) := clean_low (fun i l u v => lo i l u (.inl v))
  have smallF : f < 2^(k-g h) := clean_low (fun i l u v => lo i l u (.inr v))
  have short : R h*(a*d+b*f)+d < 2^k := calc
    _ ≤ R h*((a+b)*2^(k-g h))+2^(k-g h) := by
      rw [Nat.add_mul a b]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left a smallD.le) (Nat.mul_le_mul_left b smallF.le))) smallD.le
    _ = (R h*(a+b)+1)*2^(k-g h) := by ring
    _ ≤ g h * 2^(k-g h) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ ab) 1)
    _ < 2^(g h) * 2^(k-g h) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le kg.le]
  have le : 2^k ≤ b*2^k := by simpa using Nat.mul_le_mul_right (2^k) (show 1 ≤ b from b0)
  rw [add_comm (b*f)]
  omega

/-! ## Compatibility below the length of the neighbor -/

private theorem complement_mod {D x L i : ℕ} (odd : x%2=1) (sum : 2^L ∣ D+x)
    (h : 0 < i) (hi : i < L) : D.testBit i = !(x.testBit i) := by
  let r := x%2^L
  have hr : r < 2^L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ro : r%2=1 := (Nat.mod_mod_of_dvd x (even_power (show 0 < L by omega))).trans odd
  have rm : r ≡ x [MOD 2^L] := by simp [Nat.ModEq,r]
  have hm : D ≡ 2^L-r [MOD 2^L] := by
    have u : D+x ≡ 2^L-r+r [MOD 2^L] := by
      rw [Nat.sub_add_cancel hr.le]
      simpa [Nat.ModEq] using Nat.mod_eq_zero_of_dvd sum
    exact Nat.ModEq.add_right_cancel rm.symm u
  have sm := Nat.mod_eq_of_modEq hm (by omega : 2^L-r < 2^L)
  have bit := opposite hr ro h hi
  rw [← sm] at bit
  simpa [r,Nat.testBit_mod_two_pow,hi] using bit

private theorem shifted_other {x y w D L : ℕ} (ox : x%2=1) (oy : y%2=1)
    (hy : y < 2^L) (sum : 2^L ∣ D+x)
    (join : ∀ i, 0 < i → x.testBit i = true → y.testBit i ≠ true)
    (low : w < x) (even : 2 ∣ w)
    (clear : ∀ k, D.testBit k = true → w.testBit k = false) :
    popcount ((x-w) &&& y) = 1 := by
  have ov : (x-w)%2=1 := by omega
  have congr : (x-w) &&& y = 2^0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow]
    by_cases h : 0 < i
    · have hh : 0 ≠ i := by omega
      simp only [hh,decide_false]
      by_cases on : y.testBit i = true
      · have off : x.testBit i = false := Bool.eq_false_iff.mpr (fun hx => join _ h hx on)
        have lt : i < L := by
          by_contra! bad
          have z := Nat.testBit_eq_false_of_lt (hy.trans_le (Nat.pow_le_pow_right (by decide) bad))
          rw [z] at on; contradiction
        have bit : D.testBit i = true := by rw [complement_mod ox sum h lt,off]; rfl
        have keep := carry_free bit clear
        have div : 2^L ∣ (D+w)+(x-w) := by rwa [show (D+w)+(x-w)=D+x by omega]
        rw [complement_mod ov div h lt] at keep
        simp_all only [Bool.not_eq_true', Bool.false_and]
      · simp [Bool.eq_false_iff.mpr on]
    · have e : i = 0 := by omega
      simp [e,Nat.testBit_zero,ov,oy]
  rw [congr,count_power]

private theorem force_le {v j : ℕ} (hv : 1<v) (late : v ≤ (terms (j+1)).headD 0)
    (g : 1 < v.gcd ((terms j).headD 0)) (b : popcount (v &&& (terms j).headD 0)=1) :
    v ∈ Set.range (fun i : ℕ => (terms i).headD 0) := by
  rcases late.eq_or_lt with eq|lt
  · exact ⟨j+1,eq.symm⟩
  exact force_at hv lt g b

/-! ## A forbidden neighbor detects a window of zero digits -/

/-- Any sufficiently large term, even if visited earlier, has a
successor above a chosen fixed bound. -/
private theorem avoid_small_even {M : ℕ} (m1 : 1 < M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (U : ℕ) :
    ∃ N : ℕ, 1 < N ∧ ∀ v > N, v ∈ Set.range (fun j : ℕ => (terms j).headD 0) →
      ∀ e > M, e ≤ U → 2 ∣ e → 1 < e.gcd v → popcount (e &&& v) ≠ 1 := by
  obtain ⟨K,hK⟩ := escapes (U+1)
  obtain ⟨N,n1,early⟩ := maximum_early K
  refine ⟨N,n1,?_⟩
  rintro v hv ⟨i,rfl⟩ e em eu he eg bits
  have above : K ≤ i := by
    by_contra! small
    exact hv.not_ge (early i small)
  have late : e < (terms (i+1)).headD 0 :=
    lt_of_lt_of_le (by omega : e < U+1) (hK _ (by omega))
  exact bound _ em he (force_at (m1.trans em) late eg bits)

/-- A fixed missing odd neighbor detects terms with no active bit in
the window. This supplies an anchor without an ultrafilter. -/
private theorem fixed_window {M p : ℕ} (m1 : 1 < M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (hp : 1 < p) (po : Odd p) :
    ∃ H : ℕ, ∀ j : ℕ, Odd ((terms j).headD 0) → p ∣ (terms j).headD 0 →
      2^H ≤ (terms (j+1)).headD 0 →
      ∃ a : ℕ, 0 < a ∧ a < H ∧ M < 2^a ∧ ((terms j).headD 0).testBit a = true := by
  let e := p*2^M
  have big : 1 < 2^M := Nat.one_lt_two_pow (by omega)
  have em : M < e := (Nat.lt_two_pow_self (n:=M)).trans_le
    (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
  obtain ⟨N,n1,no⟩ := avoid_small_even m1 bound e
  have lim : 1+2^M < 2^(M+p) := by
    rw [pow_add]
    have h := Nat.mul_le_mul_left (2^M) (show 2 ≤ 2^p from Nat.one_lt_two_pow (by omega))
    omega
  obtain ⟨v,vn,pv,res⟩ := multiples_at_residue hp (Nat.odd_iff.mp po) lim N
  have block : (v/2^M)%2^p = 1 := by
    rw [← Nat.mod_mul_right_div_self,← pow_add,res,
      Nat.add_div_right _ (Nat.two_pow_pos M),Nat.div_eq_of_lt big]
  have absent : v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := fun hit =>
    no v vn hit e em le_rfl (dvd_mul_of_dvd_right (even_power (by omega : 0 < M)) _)
      (proportional_neighbor hp (by omega : 0 < e) (dvd_mul_right ..) pv)
      (clean_block (Nat.odd_iff.mp po) block)
  have small : v%2^M=1 := by
    rw [← Nat.mod_mod_of_dvd v (pow_dvd_pow (2:ℕ) (show M ≤ M+p by omega)),
      res,Nat.add_mod_right,Nat.mod_eq_of_lt big]
  refine ⟨v,fun j oj pj late => ?_⟩
  by_contra! holes
  have bits : popcount (v &&& (terms j).headD 0) = 1 := by
    have eq : v &&& (terms j).headD 0 = 2^0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases top : v ≤ i
      · have iv : v < 2^i := top.trans_lt Nat.lt_two_pow_self
        have ip : 0 ≠ i := by omega
        rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.testBit_eq_false_of_lt iv]; simp [ip]
      by_cases bot : i < M
      · have vi : v.testBit i = (2^0 : ℕ).testBit i := by
          have h := congrArg (fun n : ℕ => n.testBit i) small
          simpa [Nat.testBit_mod_two_pow,bot] using h
        rw [Nat.testBit_and,vi]
        by_cases zero : i = 0
        · rw [zero,Nat.testBit_zero ((terms j).headD 0),Nat.odd_iff.mp oj]; decide
        rw [Nat.testBit_two_pow]; simp [Ne.symm zero]
      have zero : 0 ≠ i := by omega
      have low : M < 2^i := (Nat.lt_two_pow_self (n:=M)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h := holes i (by omega) (by omega) low
      rw [Nat.testBit_and,Nat.testBit_two_pow,Bool.eq_false_iff.mpr h]; simp [zero]
    rw [eq,count_power]
  exact absent (force_at (n1.trans vn) (Nat.lt_two_pow_self.trans_le late)
    (proportional_neighbor hp (by omega) pv pj) bits)

/-- Mark all absent positive bits of a multiple of p up to the
successor scale, allowing c extra positions at the top. -/
private theorem marked_pair {M p : ℕ} (m1 : 1 < M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (hp : 1 < p) (po : Odd p) :
    ∃ H : ℕ, ∀ j K c y : ℕ, H < K → Odd ((terms j).headD 0) → p ∣ (terms j).headD 0 →
      2^K ≤ (terms (j+1)).headD 0 → y < 2^(K+c) →
      (∀ i, 0 < i → ((terms j).headD 0).testBit i = true → y.testBit i ≠ true) →
      ∃ D : ℕ, D < 2^(K+c) ∧ 2^(K+c) ∣ D + (terms j).headD 0 ∧
        ∃ S : Finset ℕ, S.card ≤ p*p+1+c ∧
          (∀ i, D.testBit i = true ∨ y.testBit i = true → i ∈ S) := by
  obtain ⟨H,hH⟩ := fixed_window m1 bound hp po
  refine ⟨H,fun j K c y high ox px large hy disj => ?_⟩
  let x := (terms j).headD 0
  let L := K+c
  let D := 2^L-x%2^L
  have pos : 0 < L := by dsimp [L]; omega
  have xo : x%2=1 := Nat.odd_iff.mp ox
  have xr : x%2^L%2=1 := (Nat.mod_mod_of_dvd x (even_power pos)).trans xo
  have hd : D < 2^L := by dsimp [D]; omega
  have sum : 2^L ∣ D+x := by
    have eq : D+x = 2^L+2^L*(x/2^L) := by
      have := Nat.mod_add_div x (2^L)
      have := Nat.mod_lt x (Nat.two_pow_pos L)
      dsimp [D]; omega
    rw [eq]
    exact dvd_add (dvd_refl _) (dvd_mul_right ..)
  obtain ⟨a,pa,ah,am,act⟩ := hH j ox px
    ((Nat.pow_le_pow_right (by decide : 0 < 2) high.le).trans large)
  let T := (Ico 1 K).filter fun i => x.testBit i = false
  have count : T.card ≤ p*p := by
    apply sparse_at_rise hp po px bound large a pa (ah.trans high) am act
    intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2,e⟩
  let S := (insert 0 T) ∪ Ico K L
  have size : S.card ≤ p*p+1+c := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add ((card_insert_le ..).trans (Nat.add_le_add_right count _))
    simp [L]
  refine ⟨D,hd,sum,S,size,fun i bit => ?_⟩
  have il : i < L := by
    by_contra! bad
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    simp [Nat.testBit_eq_false_of_lt (hd.trans_le le),
      Nat.testBit_eq_false_of_lt (hy.trans_le le)] at bit
  by_cases ik : K ≤ i
  · exact mem_union.mpr (.inr (mem_Ico.mpr ⟨ik,il⟩))
  apply mem_union.mpr
  left
  by_cases iz : i=0
  · exact mem_insert.mpr (.inl iz)
  refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩))
  rcases bit with hit|hit
  · rw [complement_mod xo sum (by omega : 0 < i) il] at hit
    simpa using hit
  exact Bool.eq_false_iff.mpr (fun h => disj _ (by omega : 0 < i) h hit)

/-! ## Forcing a contradiction at an earlier visit -/

/-- The smaller neighbor of y must already have been seen or be
chosen next. At its own visit it forces an unseen even number. -/
private theorem block_neighbor {M p r : ℕ} (m1 : 1 < M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (hp : 1 < p) (po : Odd p) :
    ∃ R : ℕ → ℕ, ∀ H : ℕ, ∃ N : ℕ,
      ∀ h ≤ H, ∀ i x L D : ℕ,
        N < x → x%2=1 → p ∣ x → Odd ((terms i).headD 0) →
        1 < x.gcd ((terms i).headD 0) → x ≤ (terms (i+1)).headD 0 →
        (terms i).headD 0 < 2^L → 2^L ∣ D+x →
        (∀ k, 0 < k → x.testBit k = true → ((terms i).headD 0).testBit k ≠ true) →
        ∀ S : Finset ℕ, S.card ≤ r → (∀ k, D.testBit k = true → k ∈ S) →
        ∀ a b d f : ℕ, 0 < a → a+b ≤ 3*2^h → d%2=1 →
        (∀ k, d.testBit k = true ∨ f.testBit k = true → k ∈ S) →
        x.gcd ((terms i).headD 0) ∣ a*d+b*f → R h * (a*d+b*f) < x → False := by
  classical
  choose R adjust' using adjust r M hp po
  refine ⟨R,fun H => ?_⟩
  let U := ∑ h ∈ range (H+1), R h
  obtain ⟨N,n1,ban⟩ := avoid_small_even m1 bound U
  refine ⟨2*N,fun h hh i x L D large ox px oy hg limit yl sum join
    S size allD a b d f pa ab od supp gt short => ?_⟩
  obtain ⟨w,e,tiny,we,wp,wt,clear,em,er,even,pe,single⟩ :=
    adjust' h S size a b d f x pa ab od supp short
  have vn : N < x-w := by omega
  have pv : p ∣ x-w := Nat.dvd_sub px wp
  have gv := Nat.dvd_sub (Nat.gcd_dvd_left x ((terms i).headD 0)) (gt.trans wt)
  have vc := proportional_neighbor hg (show 0 < x-w by omega) gv (Nat.gcd_dvd_right ..)
  have bits := shifted_other ox (Nat.odd_iff.mp oy) yl sum join (by omega : w < x) we
    (fun k hit => clear k (allD k hit))
  have seen := force_le (j:=i) (n1.trans vn) ((Nat.sub_le x w).trans limit) vc bits
  have eu : e ≤ U := er.trans (single_le_sum (f := R) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show h < H+1 by omega)))
  exact ban _ vn seen e em eu even (proportional_neighbor hp (by omega) pe pv) single

/-- At a large odd multiple x of a fixed p, any compatible late term y
whose next value is at least x must exceed the next value after x by
an arbitrarily large factor. In particular y can be the predecessor. -/
theorem avoid_fixed (C : ℕ) {p B : ℕ} (hp : 1 < p) (po : Odd p)
    (tail : ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∃ J, ∀ j ≥ J, ∀ i ≥ J, p ∣ (terms j).headD 0 →
      1 < ((terms j).headD 0).gcd ((terms i).headD 0) →
      (∀ k, 0 < k → ((terms j).headD 0).testBit k = true → ((terms i).headD 0).testBit k ≠ true) →
      (terms i).headD 0 ≤ 2^C * (terms (j+1)).headD 0 →
      (terms j).headD 0 ≤ (terms (i+1)).headD 0 → False := by
  obtain ⟨M,m1,bound⟩ := missing_even tail
  obtain ⟨P,marked⟩ := marked_pair m1 bound hp po
  obtain ⟨R₀,tall⟩ := block_neighbor (r:=p*p+1+(C+1)) m1 bound hp po
  obtain ⟨N₀,long⟩ := tall 0
  let c := R₀ 0 + (C+1)
  obtain ⟨R,short⟩ := block_neighbor (r:=p*p+1+c) m1 bound hp po
  obtain ⟨H,trim'⟩ := trim_pair (p*p+1+c) R
  obtain ⟨N,close⟩ := short H
  obtain ⟨I,late⟩ := escapes (max N N₀ + 2^(max P H + 1) + 1)
  refine ⟨B+I,fun j hj i hi px hg join lim back => ?_⟩
  let x := (terms j).headD 0
  let y := (terms i).headD 0
  let z := (terms (j+1)).headD 0
  let K := z.log2
  have ox := tail j (by omega)
  have oy := tail i (by omega)
  have xbig : max N N₀ + 2^(max P H + 1)+1 ≤ x := late j (by omega)
  have zbig : max N N₀ + 2^(max P H + 1)+1 ≤ z := late (j+1) (by omega)
  have ly : 2^K ≤ z := Nat.log2_self_le (show z ≠ 0 from (lt_trans Nat.zero_lt_one (heads (j+1))).ne')
  have upper' : z < 2^(K+1) := Nat.lt_log2_self
  have upper : y < 2^(K+(C+1)) := by
    rw [show K+(C+1) = C+(K+1) by omega, pow_add]
    exact lt_of_le_of_lt lim (Nat.mul_lt_mul_of_pos_left upper' (Nat.two_pow_pos _))
  have kl : max P H < K := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right bad 1)
    omega
  have big : N < x ∧ N₀ < x := by
    have := Nat.two_pow_pos (max P H + 1)
    omega
  by_cases height : R₀ 0*y < x
  · obtain ⟨D,_,sum,S,size,sup⟩ := marked j K (C+1) y (by omega) ox px ly upper join
    apply long 0 le_rfl i x (K+(C+1)) D big.2 (Nat.odd_iff.mp ox) px oy hg back upper sum join
      S size (fun k hk => sup k (.inl hk)) 1 0 y 0 (by decide) (by decide) (Nat.odd_iff.mp oy)
    · intro k hk
      exact sup k (.inr (by simpa using hk))
    · simpa only [one_mul,zero_mul,add_zero] using Nat.gcd_dvd_right x y
    · simpa only [one_mul,zero_mul,add_zero] using height
  have yl : y < 2^(K+c) := upper.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [c]; omega))
  have xl : x < 2^(K+c) := calc
    _ ≤ R₀ 0*y := le_of_not_gt height
    _ < 2^(R₀ 0)*2^(K+(C+1)) :=
      Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self upper
    _ = _ := by rw [← pow_add, show R₀ 0+(K+(C+1))=K+c by dsimp [c]; omega]
  obtain ⟨D,hd,sum,S,size,sup⟩ := marked j K c y (by omega) ox px ly yl join
  have xp : 0 < x := by omega
  have eqD : x+D = 2^(K+c) := by
    have hv : 2^(K+c) ∣ D+x := sum
    obtain ⟨w,hw⟩ := hv
    have small : w ≤ 1 := by
      by_contra! bad
      have := Nat.mul_le_mul_left (2^(K+c)) (show 2 ≤ w by omega)
      omega
    have we : w = 1 := by
      by_contra bad
      rw [show w=0 by omega,mul_zero] at hw
      omega
    rw [we,mul_one] at hw
    omega
  obtain ⟨h,hh,a,b,d,f,pa,ab,od,supp,eq,tiny⟩ :=
    trim' (K+c) x y D (by omega) eqD hd yl (Nat.odd_iff.mp oy) S size sup
  have gt : x.gcd y ∣ a*d+b*f := by
    have div : x.gcd y ∣ a*y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) a
    rw [eq] at div
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) b)).mpr div
  exact close h hh i x (K+c) D big.1 (Nat.odd_iff.mp ox) px oy hg back yl sum join
    S size (fun k hk => sup k (.inl hk)) a b d f pa ab od supp gt tiny

/-! ## Eliminating even competitors already seen -/

private theorem unique_digit {u : ℕ} (h : popcount u = 1) : ∃ a : ℕ, u = 2^a := by
  have pos : 0 < u := by
    by_contra! hn
    rw [show u=0 by omega] at h
    contradiction
  obtain ⟨a,v,eq,odd⟩ := two_part u pos
  have digits := Nat.digits_base_pow_mul (b:=2) (k:=a) (m:=v) (by decide) (by omega)
  rw [eq,popcount,digits,List.count_append,List.count_replicate] at h
  have hv := odd_pop_one odd (by simpa [popcount] using h)
  exact ⟨a,by rw [eq,hv,mul_one]⟩

private theorem remove_digit {e x a : ℕ} (eq : e &&& x = 2^a) :
    ∃ r, e = 2^a+r ∧ r &&& x = 0 := by
  let A := e.bitIndices.toFinset
  have atBit : ∀ i : ℕ, (i ∈ A ∧ x.testBit i = true) ↔ a = i := by
    intro i
    have hit := congrArg (fun n : ℕ => n.testBit i) eq
    rw [Nat.testBit_and,Nat.testBit_two_pow] at hit
    simpa [A] using (Bool.eq_iff_iff.mp hit)
  let r := ∑ i ∈ A.erase a, (2:ℕ)^i
  refine ⟨r,?_,?_⟩
  · have h : e = ∑ i ∈ A, (2:ℕ)^i := by
      apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      simp [A]
    exact h.trans (add_sum_erase A _ ((atBit a).mpr rfl).1).symm
  · apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and,Bool.and_eq_true,r,bit_of_mask,mem_erase,
      Nat.zero_testBit,Bool.false_eq_true,iff_false]
    rintro ⟨⟨ne,mem⟩,hit⟩
    exact ne ((atBit i).mp ⟨mem,hit⟩).symm

/-- A fixed even competitor cannot occur even if it was used before
the odd tail. Its one shared digit can be lifted by multiples of φ(p).
All the lifted positions would have to be missing. -/
private theorem lift_competitor {p M : ℕ} (hp : 1 < p) (po : Odd p) (m1 : 1 < M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (a : ℕ) :
    ∃ K : ℕ, ∀ j ≥ K, Odd ((terms j).headD 0) → p ∣ (terms j).headD 0 →
      ∀ r ≤ M, 2 ∣ r → p ∣ 2^a+r → r &&& (terms j).headD 0 ≠ 0 := by
  obtain ⟨H,hH⟩ := fixed_window m1 bound hp po
  let f := fun n => a+p.totient*(M+n+1)
  let S := (range (p*p+1)).image f
  have pos : 0 < p.totient := Nat.totient_pos.mpr (by omega)
  have inj : Function.Injective f := by
    intro i j hij
    have eq := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel
      (show a+p.totient*(M+i+1) = a+p.totient*(M+j+1) from hij))
    omega
  have count : S.card = p*p+1 := (card_image_of_injective _ inj).trans (card_range _)
  let L := f (p*p+1)+H+1
  obtain ⟨K,hK⟩ := escapes (2^L)
  refine ⟨K,fun j hj ox px r rm re pd off => ?_⟩
  have late : 2^L ≤ (terms (j+1)).headD 0 := hK _ (by omega)
  obtain ⟨u,pu,hu,mu,on⟩ := hH j ox px
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show H ≤ L by dsimp [L]; omega)).trans late)
  suffices S.card ≤ p*p by omega
  apply sparse_at_rise hp po px bound late u pu (by dsimp [L]; omega) mu on
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have il := mem_range.mp hi
  have mt : M < f i := by
    have := Nat.le_mul_of_pos_left (M+i+1) pos
    dsimp [f]; omega
  have tl : f i < L := by
    have := Nat.mul_le_mul_left p.totient (show M+i+1 ≤ M+(p*p+1)+1 by omega)
    dsimp [L,f]; omega
  refine ⟨by omega,tl,?_⟩
  apply Bool.eq_false_iff.mpr
  intro bit
  have residue : 2^(f i) ≡ 2^a [MOD p] := by
    dsimp [f]
    rw [pow_add,pow_mul]
    simpa using ((Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr po)).pow (M+i+1)).mul_left (2^a)
  have vd : p ∣ 2^(f i)+r := Nat.modEq_zero_iff_dvd.mp
    ((residue.add_right r).trans (Nat.modEq_zero_iff_dvd.mpr pd))
  have gt : M < 2^(f i) := mt.trans Nat.lt_two_pow_self
  have big : M < 2^(f i)+r := gt.trans_le (Nat.le_add_right ..)
  have small : 2^(f i)+r < 2^L := calc
    _ < 2^(f i+1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) tl
  have mask : popcount ((2^(f i)+r) &&& (terms j).headD 0) = 1 := by
    rw [high_or (rm.trans_lt gt),Nat.and_or_distrib_right,Nat.two_pow_and,bit,off]
    simpa using count_power (f i)
  exact bound _ big (dvd_add (even_power (by omega : 0 < f i)) re)
    (force_at (m1.trans big) (small.trans_le late) (proportional_neighbor hp (by omega) vd px) mask)

private theorem uniform_limit {n : ℕ} (P : ℕ → ℕ → Prop)
    (h : ∀ i ≤ n, ∃ K, ∀ j ≥ K, P i j) :
    ∃ K, ∀ j ≥ K, ∀ i ≤ n, P i j := by
  induction n with
  | zero =>
    obtain ⟨K,hK⟩ := h 0 le_rfl
    exact ⟨K,fun j hj i hi => (show 0=i by omega) ▸ hK j hj⟩
  | succ n ih =>
    obtain ⟨K,hK⟩ := h (n+1) le_rfl
    obtain ⟨L,hL⟩ := ih (fun i hi => h _ (by omega))
    refine ⟨K+L,fun j hj i hi => ?_⟩
    rcases eq_or_lt_of_le hi with rfl|lt
    · exact hK j (by omega)
    exact hL j (by omega) _ (by omega)

private theorem odd_divisor {x p : ℕ} (ox : Odd x) (div : p ∣ x) : Odd p :=
  Nat.not_even_iff_odd.mp (fun e => Nat.not_even_iff_odd.mpr ox
    (even_iff_two_dvd.mpr (e.two_dvd.trans div)))

/-- Every sufficiently late odd step is smaller than *every* compatible
positive even integer, including those already used. -/
theorem before_evens {B : ℕ} (tail : ∀ j ≥ B, Odd ((terms j).headD 0)) :
    ∃ K, ∀ j ≥ K, ∀ e : ℕ, 0 < e → 2 ∣ e → 1 < e.gcd ((terms j).headD 0) →
      popcount (e &&& (terms j).headD 0) = 1 → (terms (j+1)).headD 0 < e := by
  obtain ⟨M,m1,bound⟩ := missing_even tail
  have per : ∀ p ≤ M, ∃ K, ∀ j ≥ K, 1 < p → Odd p → Odd ((terms j).headD 0) →
      p ∣ (terms j).headD 0 → ∀ a ≤ M, ∀ r ≤ M, 2 ∣ r → p ∣ 2^a+r →
        r &&& (terms j).headD 0 ≠ 0 := by
    intro p _
    by_cases valid : 1 < p ∧ Odd p
    · obtain ⟨K,hK⟩ := uniform_limit (n:=M) (fun a j => Odd ((terms j).headD 0) →
        p ∣ (terms j).headD 0 → ∀ r ≤ M, 2 ∣ r → p ∣ 2^a+r → r &&& (terms j).headD 0 ≠ 0)
        (fun a _ => lift_competitor valid.1 valid.2 m1 bound a)
      exact ⟨K,fun j hj _ _ oj pj a ha => hK _ hj _ ha oj pj⟩
    exact ⟨0,fun _ _ hp op => (valid ⟨hp,op⟩).elim⟩
  obtain ⟨K,hK⟩ := uniform_limit _ per
  refine ⟨B+K,fun j hj e pe even hg bits => ?_⟩
  have oj := tail j (by omega)
  by_contra! le
  by_cases large : M < e
  · exact bound _ large even (force_le (m1.trans large) le hg bits)
  let p := e.gcd ((terms j).headD 0)
  have px : p ∣ (terms j).headD 0 := Nat.gcd_dvd_right ..
  have pd : p ∣ e := Nat.gcd_dvd_left ..
  have pm : p ≤ M := (Nat.le_of_dvd pe pd).trans (by omega)
  obtain ⟨a,eq⟩ := unique_digit bits
  obtain ⟨r,hr,off⟩ := remove_digit eq
  have a0 : 0 < a := by
    have hd : 2 ∣ e &&& (terms j).headD 0 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_two_eq_zero_iff_testBit_zero,Nat.testBit_and,
        Nat.mod_two_eq_zero_iff_testBit_zero.mp (Nat.mod_eq_zero_of_dvd even)]
      rfl
    rw [eq] at hd
    by_contra! bad
    rw [show a=0 by omega,pow_zero] at hd
    omega
  have even' := even_power a0
  have am : a ≤ M := by have := Nat.lt_two_pow_self (n:=a); omega
  exact hK j (by omega) p pm hg (odd_divisor oj px) oj px a am r (by omega)
    (by omega) (hr ▸ pd) off

/-! ## Consequences for pairs of odd steps -/

/-- The two distinct consequences of the comparison. At a step
with small first factor the value two moves later is smaller. With
small middle factor the drop can be made arbitrarily steep. -/
theorem small_factor_drop {B : ℕ} (tail : ∀ j ≥ B, Odd ((terms j).headD 0)) (C : ℕ) :
    ∃ J, ∀ j ≥ J, ∀ p ≤ C, 1 < p →
      (p ∣ (terms j).headD 0 → (terms (j+2)).headD 0 < (terms j).headD 0) ∧
      (p ∣ (terms (j+1)).headD 0 → 2^C * (terms (j+2)).headD 0 < (terms j).headD 0) := by
  apply uniform_limit
  intro p _
  by_cases valid : 1 < p ∧ Odd p
  · obtain ⟨K,hK⟩ := avoid_fixed C valid.1 valid.2 tail
    refine ⟨B+K,fun j late _ => ?_⟩
    have ox := tail j (by omega)
    have oy := tail (j+1) (by omega)
    have g := common_large j
    have both := fun i hi => no_shared_high (t:=i) ox oy hi
    constructor
    · intro px
      by_contra! bad
      exact hK j (by omega) (j+1) (by omega) px g
        (fun i hi u v => both i hi ⟨u,v⟩)
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos C)) bad
    intro py
    by_contra! bad
    rw [Nat.gcd_comm] at g
    exact hK (j+1) (by omega) j (by omega) py g
      (fun i hi v u => both i hi ⟨u,v⟩) bad le_rfl
  exact ⟨B,fun j late hp => ⟨fun px => (valid ⟨hp,odd_divisor (tail j late) px⟩).elim,
    fun py => (valid ⟨hp,odd_divisor (tail (j+1) (by omega)) py⟩).elim⟩⟩

private theorem later_priority {i j : ℕ} (h : i < j)
    (g : 1 < ((terms j).headD 0).gcd ((terms i).headD 0))
    (b : popcount (((terms j).headD 0) &&& (terms i).headD 0)=1) :
    (terms (i+1)).headD 0 ≤ (terms j).headD 0 := by
  have hn : (terms j).headD 0 ∉ terms i := by
    intro mem
    cases j with
    | zero => omega
    | succ j =>
      have incl : ∀ k ≥ i, ∀ v ∈ terms i, v ∈ terms k := by
        intro k h'
        induction h' with
        | refl => exact fun _ hv => hv
        | step _ ih => exact fun v hv => List.mem_cons_of_mem _ (ih v hv)
      exact (fresh (terms j) (heads j)).2.1 (incl j (by omega) _ mem)
  exact least (Nat.lt_trans Nat.zero_lt_one (heads j)) hn g b

private theorem rise_bound {x : ℕ} (odd : x%2=1) (big : 1 < x) :
    0 < x*2^x.log2 ∧ 2 ∣ x*2^x.log2 ∧
    1 < (x*2^x.log2).gcd x ∧ popcount ((x*2^x.log2) &&& x) = 1 := by
  have nx := (Nat.zero_lt_one.trans big).ne'
  have k0 : 0 < x.log2 := by
    by_contra! h
    have hl := Nat.lt_log2_self (n:=x)
    rw [show x.log2=0 by omega] at hl
    norm_num at hl
    omega
  refine ⟨Nat.mul_pos (by omega) (Nat.two_pow_pos _),
    dvd_mul_of_dvd_right (even_power k0) _,?_,?_⟩
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right ..)]
    exact big
  have eq : (x*2^x.log2) &&& x = 2^x.log2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i x.log2 with lt|eq|gt
    · simp [lt.not_ge,lt.ne']
    · subst i
      simp [Nat.testBit_log2 nx,Nat.testBit_zero,odd]
    · simp [Nat.testBit_eq_false_of_lt ((Nat.log2_lt nx).mp gt),gt.ne]
  rw [eq,count_power]

/-! ## Passing to finite paths -/

private theorem late_low (K : ℕ) : ∃ m ≥ K, ∀ j ≥ K, (terms m).headD 0 ≤ (terms j).headD 0 := by
  classical
  let P := fun n => ∃ m ≥ K, (terms m).headD 0 = n
  have ex : ∃ n, P n := ⟨_,K,le_rfl,rfl⟩
  obtain ⟨m,hm,eq⟩ := Nat.find_spec ex
  exact ⟨m,hm,fun j hj => eq.symm ▸ Nat.find_min' ex (show P ((terms j).headD 0) from ⟨j,hj,rfl⟩)⟩

/-- Start at a minimum of a late tail. The first two vertices have
no factor between two and the chosen bound. -/
theorem walk_start {B : ℕ} (tail : ∀ j ≥ B, Odd ((terms j).headD 0)) (A : ℕ) :
    ∃ u : ℕ → ℕ, A < u 0 ∧ u 0 < u 1 ∧ u 1 < u 0 * 2^(u 0).log2 ∧
      (∀ i, u 0 ≤ u i) ∧ (∀ d ≤ A, 1 < d → ¬ d ∣ u 0 ∧ ¬ d ∣ u 1) ∧
      ∀ C ≤ A, ∀ L : ℕ,
      (∀ i ≤ L, 1 < u i ∧ Odd (u i)) ∧
      (∀ i j, i < j → j ≤ L → u i ≠ u j ∧
        (1 < (u j).gcd (u i) → popcount (u j &&& u i) = 1 → u (i+1) ≤ u j)) ∧
      (∀ i < L, 1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1 ∧
        ∀ e < u (i+1), 0 < e → 2 ∣ e → 1 < e.gcd (u i) → popcount (e &&& u i) ≠ 1) ∧
      (∀ i, i+2 ≤ L → ∀ d ≤ C, 1 < d →
        (d ∣ u i → u (i+2) < u i) ∧ (d ∣ u (i+1) → 2^C * u (i+2) < u i)) := by
  obtain ⟨E,early⟩ := before_evens tail
  obtain ⟨J,drop⟩ := small_factor_drop tail A
  obtain ⟨N,hN⟩ := escapes (A+1)
  obtain ⟨m,hm,low⟩ := late_low (B+N+J+E)
  let u := fun i => (terms (m+i)).headD 0
  have pos (i : ℕ) : 1 < u i := heads _
  have odd (i : ℕ) : Odd (u i) := tail _ (by omega)
  have min' (i : ℕ) : u 0 ≤ u i := low _ (by omega)
  have rise : u 0 < u 1 := (min' 1).lt_of_ne (distinct (by omega : m+0 < m+1))
  obtain ⟨lo,even,g,bits⟩ := rise_bound (Nat.odd_iff.mp (odd 0)) (pos 0)
  have limit : u 1 < u 0 * 2^(u 0).log2 := early m (by omega) _ lo even g bits
  refine ⟨u,hN m (by omega),rise,limit,min',?_,?_⟩
  · intro d da hd
    obtain ⟨first,second⟩ := drop m (by omega) d da hd
    exact ⟨fun p => (min' 2).not_gt (first p),
      fun p => ((min' 2).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos A))).not_gt (second p)⟩
  intro C hc L
  refine ⟨fun i _ => ⟨pos i,odd i⟩,?_,?_,?_⟩
  · intro i j ij _
    exact ⟨distinct (by omega : m+i < m+j), fun h h' =>
      later_priority (by omega : m+i < m+j) h h'⟩
  · intro i _
    have gc : 1 < (u (i+1)).gcd (u i) := (fresh _ (heads (m+i))).2.2.1
    have eq : u (i+1) &&& u i = 1 := by
      have bit : popcount (u (i+1) &&& u i) = 1 := (fresh _ (heads (m+i))).2.2.2
      apply odd_pop_one _ bit
      rw [Nat.mod_two_eq_one_iff_testBit_zero,Nat.testBit_and,Nat.testBit_zero,
        Nat.testBit_zero,Nat.odd_iff.mp (odd i),Nat.odd_iff.mp (odd (i+1))]
      decide
    exact ⟨gc,eq,fun e lt pe he ge be =>
      lt.not_ge (early (m+i) (by omega) e pe he ge be).le⟩
  · intro i _ d dc hd
    obtain ⟨one,two⟩ := drop (m+i) (by omega) d (dc.trans hc) hd
    exact ⟨one,fun pd => lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hc)) (two pd)⟩

/-! ## The two arithmetic questions -/

/-- Prime starting value. The first rise has the form p to p*k,
with the cofactor below the leading binary place of p. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ p k : ℕ, p.Prime → C < p → 1 < k → k < 2^p.log2 →
    (∀ d ≤ C, 1 < d → ¬ d ∣ k) →
    ∃ L ≥ 2, ∀ u : ℕ → ℕ, u 0 = p → u 1 = p*k →
      (∀ i ≤ L, 1 < u i ∧ Odd (u i)) →
      (∀ i j, i < j → j ≤ L → u i ≠ u j ∧
        (1 < (u j).gcd (u i) → popcount (u j &&& u i) = 1 → u (i+1) ≤ u j)) →
      (∀ i < L, 1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1 ∧
        ∀ e < u (i+1), 0 < e → 2 ∣ e → 1 < e.gcd (u i) → popcount (e &&& u i) ≠ 1) →
      (∀ i, i+2 ≤ L → ∀ d ≤ C, 1 < d →
        (d ∣ u i → u (i+2) < u i) ∧ (d ∣ u (i+1) → 2^C * u (i+2) < u i)) →
      ∃ i ≤ L, u i < p

/-- Composite starting value. Both the starting value and its
larger neighbor avoid every divisor from two through C. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ x y : ℕ, 1 < x → ¬ x.Prime → x < y →
    (∀ d ≤ C, 1 < d → ¬ d ∣ x ∧ ¬ d ∣ y) →
    ∃ L ≥ 2, ∀ u : ℕ → ℕ, u 0 = x → u 1 = y →
      (∀ i ≤ L, 1 < u i ∧ Odd (u i)) →
      (∀ i j, i < j → j ≤ L → u i ≠ u j ∧
        (1 < (u j).gcd (u i) → popcount (u j &&& u i) = 1 → u (i+1) ≤ u j)) →
      (∀ i < L, 1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1 ∧
        ∀ e < u (i+1), 0 < e → 2 ∣ e → 1 < e.gcd (u i) → popcount (e &&& u i) ≠ 1) →
      (∀ i, i+2 ≤ L → ∀ d ≤ C, 1 < d →
        (d ∣ u i → u (i+2) < u i) ∧ (d ∣ u (i+1) → 2^C * u (i+2) < u i)) →
      ∃ i ≤ L, u i < x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354087.main := by
  rintro ⟨P,prime⟩ ⟨Q,composite⟩
  apply finish_by_evens
  by_contra! stop
  obtain ⟨B,hB⟩ := stop
  have tail : ∀ j ≥ B, Odd ((terms j).headD 0) := fun j hj =>
    Nat.not_even_iff_odd.mp (fun e => hB j hj e.two_dvd)
  obtain ⟨u,big,rise,cap,low,clean,paths⟩ := walk_start tail (P+Q)
  have first := paths P (by omega) 2
  by_cases pr : (u 0).Prime
  · have gt : 1 < (u 1).gcd (u 0) := (first.2.2.1 0 (by decide)).1
    have eq := ((Nat.dvd_prime pr).mp (Nat.gcd_dvd_right (u 1) (u 0))).resolve_left gt.ne'
    have div : u 0 ∣ u 1 := eq ▸ Nat.gcd_dvd_left (u 1) (u 0)
    obtain ⟨k,hk⟩ := div
    have large : 1 < k := by
      by_contra! bad
      exact rise.not_ge (hk.trans_le (by simpa using Nat.mul_le_mul_left (u 0) bad))
    have small : k < 2^(u 0).log2 := by
      rw [hk] at cap
      exact Nat.lt_of_mul_lt_mul_left cap
    have cofactor : ∀ d ≤ P, 1 < d → ¬ d ∣ k := by
      intro d hd nd dk
      apply (clean d (by omega) nd).2
      rw [hk]
      exact dvd_mul_of_dvd_right dk _
    obtain ⟨L,_,hL⟩ := prime _ k pr (by omega) large small cofactor
    obtain ⟨odd,priority,step,drop⟩ := paths P (by omega) L
    obtain ⟨i,_,bad⟩ := hL u rfl hk odd priority step drop
    exact (low i).not_gt bad
  obtain ⟨L,_,hL⟩ := composite _ _ (first.1 0 (by decide)).1 pr rise
    (fun d hd nd => clean d (by omega) nd)
  obtain ⟨odd,priority,step,drop⟩ := paths Q (by omega) L
  obtain ⟨i,_,bad⟩ := hL u rfl rfl odd priority step drop
  exact (low i).not_gt bad

end OMA.R_oeis_a354087_R2
