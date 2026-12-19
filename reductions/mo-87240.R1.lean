import OMAStatements.S_mo_87240
import Mathlib

-- Reduction mo-87240.R1 of Divisibility in products of prime numbers
-- Credit: @i-qedaudit

/-!
# Short blocks of consecutive primes and returns of prefix products

Let M be the product of the first i primes and m = φ(M). There are m
possible unit residues. If a prefix walk avoids one unit in a window of H
observations, then Cauchy–Schwarz forces at least H²/(m−1) ordered collisions
when m > 1. A collision between two prefixes asks only whether the intervening
block of primes has product one. Its test is independent of the starting residue.

The proof counts collisions over sliding windows of length H = 2m², including
the diagonal, and bounds how often each visit can be counted. Under the two
upper frequency estimates, every unit receives at least 2N/H² visits in the
first N+H observations for all sufficiently large N. Conversely, if a unit is
missed eventually, one fixed length below H has excess collisions infinitely often.

The earlier notes by @CBaquero use the unit-group representation and a prescribed
covering word. H1 follows from the prime number theorem for arithmetic
progressions. The longer product counts are open. The consecutive-prime pattern
conjecture of Lemke Oliver and Soundararajan predicts their leading density.
https://mathoverflow.net/questions/87240
https://arxiv.org/abs/1603.03720
-/

open Finset Filter
open scoped BigOperators

namespace OMA.PrimeWalk

/-- If one state is missing, Cauchy–Schwarz forces collisions among the H samples. -/
theorem missing_collisions {G : Type*} [Fintype G] [DecidableEq G] (v : G)
    (f : ℕ → G) (H : ℕ) (avoid : ∀ j < H, f j ≠ v) :
    H ^ 2 ≤ (Fintype.card G - 1) *
      ∑ j ∈ range H, ∑ k ∈ range H, (if f j = f k then 1 else 0 : ℕ) := by
  classical
  let S := (univ : Finset G).erase v
  let c := fun g : G => ∑ j ∈ range H, (if f j = g then 1 else 0 : ℕ)
  have hmem (j : ℕ) (hj : j ∈ range H) : f j ∈ S := by
    simp [S, avoid j (mem_range.mp hj)]
  have mass : ∑ g ∈ S, c g = H := by
    change (∑ g ∈ S, ∑ j ∈ range H, (if f j = g then 1 else 0 : ℕ)) = H
    rw [sum_comm]
    calc
      _ = ∑ j ∈ range H, (1 : ℕ) := by
        apply sum_congr rfl
        intro j hj
        simp [hmem j hj]
      _ = H := by simp
  have square (g : G) : c g ^ 2 = ∑ j ∈ range H, ∑ k ∈ range H,
      (if f j = g ∧ f k = g then 1 else 0 : ℕ) := by
    simp only [c, sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    by_cases a : f j = g <;> by_cases b : f k = g <;> simp [a, b]
  have energy : ∑ g ∈ S, c g ^ 2 =
      ∑ j ∈ range H, ∑ k ∈ range H, (if f j = f k then 1 else 0 : ℕ) := by
    simp_rw [square]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    by_cases h : f j = f k
    · simp [← h, hmem j hj]
    · have hnone (g : G) : ¬ (f j = g ∧ f k = g) := fun t => h (t.1.trans t.2.symm)
      simp [hnone, h]
  have cs : (∑ g ∈ S, c g) ^ 2 ≤ S.card * ∑ g ∈ S, c g ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simpa [mass, energy, S, card_erase_of_mem] using cs

/-- A shifted segment fits inside the longer prefix. -/
theorem shift_count_prefix (P : ℕ → Prop) [DecidablePred P] (b N H : ℕ) (hb : b ≤ H) :
    ((range N).filter (fun s => P (b+s))).card ≤ ((range (N+H)).filter P).card := by
  have split : ((range (b+N)).filter P).card =
      ((range b).filter P).card + ((range N).filter (fun s => P (b+s))).card := by
    simpa only [sum_boole, Nat.cast_id] using
      sum_range_add (fun s => (if P s then 1 else 0 : ℕ)) b N
  calc
    _ ≤ ((range (b+N)).filter P).card := by rw [split]; omega
    _ ≤ _ := card_le_card (filter_subset_filter P (range_mono (by omega)))

/-- Shifting an interval of a fixed length changes its count by at most the shift. -/
theorem shift_count_le (P : ℕ → Prop) [DecidablePred P] (b N : ℕ) :
    ((range N).filter (fun s => P (b+s))).card ≤ ((range N).filter P).card + b := by
  have split (u v : ℕ) : ((range (u+v)).filter P).card =
      ((range u).filter P).card + ((range v).filter (fun s => P (u+s))).card := by
    simpa only [sum_boole, Nat.cast_id] using
      sum_range_add (fun s => (if P s then 1 else 0 : ℕ)) u v
  have one := split b N
  have two := split N b
  rw [Nat.add_comm b N] at one
  have small : ((range b).filter (fun s => P (N+s))).card ≤ b :=
    (card_filter_le _ _).trans_eq (card_range _)
  omega

/-- A fixed offset costs a bounded number of samples, absorbed by half the
density allowance once the sample is long enough. -/
theorem shift_frequency (P : ℕ → Prop) [DecidablePred P] (m b : ℕ)
    (freq : ∀ᶠ N : ℕ in atTop, 4*m^2*((range N).filter P).card ≤ (4*m+1)*N) :
    ∀ᶠ N : ℕ in atTop,
      2*m^2*((range N).filter (fun s => P (b+s))).card ≤ (2*m+1)*N := by
  filter_upwards [freq, eventually_ge_atTop (4*m^2*b)] with N hf hN
  have hs := Nat.mul_le_mul_left (2*m^2) (shift_count_le P b N)
  nlinarith

/-- Each block with a missing state has excess collisions. Summing this
inequality across sliding windows bounds the number of visits to each state. -/
theorem visits_from_collisions {G : Type*} [Fintype G] [DecidableEq G]
    (f : ℕ → G) (v : G) (H B N : ℕ) (hH : 0 < H)
    (freq : ∀ j ∈ range H, ∀ k ∈ range H, j ≠ k →
      H * (∑ s ∈ range N, (if f (s+j) = f (s+k) then 1 else 0 : ℕ)) ≤ B*N) :
    N*H ≤ N*((Fintype.card G-1)*(B+1)) +
      H^2*((range (N+H)).filter (fun t => f t = v)).card := by
  classical
  let C := fun (s j k : ℕ) => (if f (s+j) = f (s+k) then 1 else 0 : ℕ)
  let E := ∑ s ∈ range N, ∑ j ∈ range H, ∑ k ∈ range H, C s j k
  let q := Fintype.card G-1
  let V := ((range (N+H)).filter (fun t => f t = v)).card
  let hits := fun s => ∑ j ∈ range H, (if f (s+j) = v then 1 else 0 : ℕ)
  have count_shift (j : ℕ) (hj : j ∈ range H) :
      (∑ s ∈ range N, (if f (s+j) = v then 1 else 0 : ℕ)) ≤ V := by
    simpa only [sum_boole, Nat.cast_id, Nat.add_comm j, V] using
      shift_count_prefix (fun t => f t = v) j N H (mem_range.mp hj).le
  have hits_le : (∑ s ∈ range N, hits s) ≤ H*V := by
    change (∑ s ∈ range N, ∑ j ∈ range H, _) ≤ _
    rw [sum_comm]
    simpa using (sum_le_sum count_shift)
  have low : N * H^2 ≤ q*E + H^2*(H*V) := by
    have each (s : ℕ) (_hs : s ∈ range N) : H^2 ≤
        q * (∑ j ∈ range H, ∑ k ∈ range H, C s j k) + H^2*hits s := by
      by_cases avoid : ∀ j < H, f (s+j) ≠ v
      · exact (missing_collisions v (fun j => f (s+j)) H avoid).trans (Nat.le_add_right ..)
      · push Not at avoid
        obtain ⟨j,hj,hit⟩ := avoid
        have pos : 0 < hits s := by
          dsimp only [hits]
          rw [sum_boole]
          exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hit⟩⟩
        exact (show H^2 ≤ H^2*hits s by
          simpa using Nat.mul_le_mul_left (H^2) (show 1 ≤ hits s from pos)).trans
            (Nat.le_add_left ..)
    calc
      N*H^2 ≤ q*E + H^2*(∑ s ∈ range N, hits s) := by
        simpa [E, mul_sum, sum_add_distrib] using sum_le_sum each
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hits_le) _
  have exchange : E = ∑ j ∈ range H, ∑ k ∈ range H, ∑ s ∈ range N, C s j k := by
    dsimp only [E]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  have pair (j : ℕ) (hj : j ∈ range H) (k : ℕ) (hk : k ∈ range H) :
      H * ∑ s ∈ range N, C s j k ≤
        B * N + (if j = k then H * N else 0) := by
    by_cases h : j = k
    · subst k
      simp [C]
    · simpa [h, C] using freq j hj k hk h
  have row (j : ℕ) (hj : j ∈ range H) :
      (∑ k ∈ range H, (B * N + (if j = k then H * N else 0))) =
        H * (B * N) + H * N := by simp [sum_add_distrib, hj]
  have high : H * E ≤ (N * H^2) * (B+1) := by
    calc
      H * E = ∑ j ∈ range H, ∑ k ∈ range H, H * ∑ s ∈ range N, C s j k := by
        rw [exchange, mul_sum]
        exact sum_congr rfl fun j _ => mul_sum _ _ _
      _ ≤ ∑ j ∈ range H, ∑ k ∈ range H,
            (B * N + (if j = k then H * N else 0)) :=
        sum_le_sum fun j hj => sum_le_sum (pair j hj)
      _ = ∑ _j ∈ range H, (H * (B * N) + H * N) :=
        sum_congr rfl row
      _ = (N * H ^ 2) * (B+1) := by simp; ring
  have scaled : H^2*(N*H) ≤ H^2*(N*(q*(B+1)) + H^2*V) := calc
    _ = (N*H^2)*H := by ring
    _ ≤ (q*E + H^2*(H*V))*H := Nat.mul_le_mul_right H low
    _ = q*(H*E) + H^2*(H^2*V) := by ring
    _ ≤ q*((N*H^2)*(B+1)) + H^2*(H^2*V) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left q high) _
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

/-- Uniform bounds at finitely many fixed lags force a lower visit frequency
in every tail, for any chosen residue. -/
theorem eventual_visits {G : Type*} [Fintype G] [DecidableEq G]
    (f : ℕ → G) (H B : ℕ) (hH : 0 < H)
    (freq : ∀ b h : ℕ, 0 < h → h < H → ∀ᶠ N : ℕ in atTop,
        H * (∑ s ∈ range N, (if f (b+s) = f (b+s+h) then 1 else 0 : ℕ)) ≤ B*N)
    (v : G) (start : ℕ) : ∀ᶠ N : ℕ in atTop,
      N*H ≤ N*((Fintype.card G-1)*(B+1)) +
        H^2*((range (N+H)).filter (fun t => f (start+t) = v)).card := by
  let g := fun s => f (start+s)
  have forward (j k : ℕ) (hjk : j < k) (hk : k < H) :
      ∀ᶠ N : ℕ in atTop, H * (∑ s ∈ range N,
        (if g (s+j) = g (s+k) then 1 else 0 : ℕ)) ≤ B*N := by
    have h := freq (start+j) (k-j) (by omega) (by omega)
    have shift (s : ℕ) : start+j+s+(k-j) = start+(s+k) := by omega
    simp_rw [shift] at h
    simpa only [show ∀ s : ℕ, start+j+s = start+(s+j) by omega, g] using h
  have each (j : ℕ) (hj : j ∈ range H) (k : ℕ) (hk : k ∈ range H) :
      ∀ᶠ N : ℕ in atTop, j ≠ k → H * (∑ s ∈ range N,
        (if g (s+j) = g (s+k) then 1 else 0 : ℕ)) ≤ B*N := by
    rcases lt_trichotomy j k with h|h|h
    · exact (forward j k h (mem_range.mp hk)).mono fun _ t _ => t
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    · filter_upwards [forward k j h (mem_range.mp hj)] with N hn
      intro _
      simpa only [eq_comm (a := g (_+j)) (b := g (_+k))] using hn
  have together := (eventually_all_finset (range H)).2
    (fun j hj => (eventually_all_finset (range H)).2 (each j hj))
  exact together.mono fun N hfreq => visits_from_collisions g v H B N hH hfreq

/-- A positive gap in the collision bound forces arbitrarily late visits. -/
theorem visits_arbitrarily_late {G : Type*} [Fintype G] [DecidableEq G]
    (f : ℕ → G) (H B : ℕ) (hH : 0 < H) (gap : (Fintype.card G-1)*(B+1) < H)
    (freq : ∀ b h : ℕ, 0 < h → h < H → ∀ᶠ N : ℕ in atTop,
        H*(∑ s ∈ range N, (if f (b+s) = f (b+s+h) then 1 else 0 : ℕ)) ≤ B*N)
    (v : G) (L : ℕ) : ∃ k, L < k ∧ f k = v := by
  obtain ⟨N,hN,hb⟩ := ((eventually_ge_atTop 1).and
    (eventual_visits f H B hH freq v (L+1))).exists
  have pos : 0 < ((range (N+H)).filter (fun t => f (L+1+t) = v)).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero, add_zero] at hb
    exact (Nat.not_le_of_gt gap) (Nat.le_of_mul_le_mul_left hb hN)
  obtain ⟨t,ht⟩ := card_pos.mp pos
  exact ⟨L+1+t, by omega, (mem_filter.mp ht).2⟩

/-- Adding a block multiplies the earlier prefix by the block product.
The unit-group formulation also works for the empty primorial. -/
theorem prime_density_and_visits (i : ℕ) :
    let p := Nat.nth Nat.Prime
    let M := ∏ j ∈ range i, p j
    let m := M.totient
    (∀ b h : ℕ, 0 < h → h < 2 * m ^ 2 → ∀ᶠ N : ℕ in atTop,
      2 * m ^ 2 * ((range N).filter (fun s =>
        (∏ j ∈ range h, p (i+(b+s+j))) ≡ 1 [MOD M])).card ≤ (2*m+1)*N) →
    ∀ a : ℕ, a.Coprime M →
      (∀ᶠ N : ℕ in atTop, 2*N ≤ (2*m^2)^2 *
        ((range (N+2*m^2)).filter (fun k => (∏ j ∈ range k, p (i+j)) ≡ a [MOD M])).card) ∧
      ∀ L : ℕ, ∃ k, L < k ∧ (∏ j ∈ range k, p (i+j)) ≡ a [MOD M] := by
  classical
  intro p M m freq a ha
  have hM : 0 < M := prod_pos fun j _ => (Nat.prime_nth_prime j).pos
  let : NeZero M := ⟨hM.ne'⟩
  have hc (t : ℕ) : (p (i+t)).Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    apply (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr
    exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      (show j < i+t by have := mem_range.mp hj; omega)).ne'
  let u := fun t => ZMod.unitOfCoprime (p (i+t)) (hc t)
  let P := fun k => ∏ j ∈ range k, u j
  have block (l h : ℕ) : (P l = P (l+h)) ↔
      (∏ j ∈ range h, p (i+(l+j))) ≡ 1 [MOD M] := by
    have mult : P (l+h) = P l * ∏ j ∈ range h, u (l+j) := by
      exact prod_range_add _ _ _
    have cancel : (P l = P l * ∏ j ∈ range h, u (l+j)) ↔
        (∏ j ∈ range h, u (l+j)) = 1 := by
      constructor
      · intro he
        exact mul_left_cancel (show P l * (∏ j ∈ range h, u (l+j)) = P l * 1 by
          simpa using he.symm)
      · intro he
        simp [he]
    rw [mult, cancel, ← ZMod.natCast_eq_natCast_iff]
    constructor
    · intro he
      simpa [u, Nat.cast_prod] using congrArg (fun e : (ZMod M)ˣ => (e : ZMod M)) he
    · intro he
      apply Units.ext
      simpa [u, Nat.cast_prod] using he
  have hbound (b h : ℕ) (hh : 0 < h) (lim : h < 2*m^2) :
      ∀ᶠ N : ℕ in atTop, 2*m^2 * (∑ s ∈ range N,
        (if P (b+s) = P (b+s+h) then 1 else 0 : ℕ)) ≤ (2*m+1)*N := by
    simpa only [block, sum_boole, Nat.cast_id] using freq b h hh lim
  have hm : 0 < m := Nat.totient_pos.mpr hM
  have slack : (Fintype.card (ZMod M)ˣ - 1) * ((2*m+1)+1) + 2 = 2*m^2 := by
    rw [ZMod.card_units_eq_totient]
    change (m-1)*((2*m+1)+1)+2 = 2*m^2
    have he : m = (m-1)+1 := by omega
    conv_rhs => rw [he]
    conv_lhs => arg 1; arg 2; rw [he]
    ring
  have same (k : ℕ) : P k = ZMod.unitOfCoprime a ha ↔
      (∏ j ∈ range k, p (i+j)) ≡ a [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    constructor
    · intro he
      simpa [P,u,Nat.cast_prod] using congrArg (fun e : (ZMod M)ˣ => (e : ZMod M)) he
    · intro he
      apply Units.ext
      simpa [P,u,Nat.cast_prod] using he
  constructor
  · have mass := eventual_visits P (2*m^2) (2*m+1) (by positivity)
      hbound (ZMod.unitOfCoprime a ha) 0
    simp only [Nat.zero_add, same] at mass
    filter_upwards [mass] with N hN
    have scale := congrArg (fun x : ℕ => N*x) slack
    change N*((Fintype.card (ZMod M)ˣ - 1)*((2*m+1)+1)+2) = N*(2*m^2) at scale
    nlinarith only [scale, hN]
  · intro L
    have gap : (Fintype.card (ZMod M)ˣ - 1)*((2*m+1)+1) < 2*m^2 := by omega
    obtain ⟨k,hk,hit⟩ := visits_arbitrarily_late P (2*m^2) (2*m+1) (by positivity)
      gap hbound (ZMod.unitOfCoprime a ha) L
    exact ⟨k,hk,(same k).mp hit⟩

/-- Upper bounds at the unshifted start already control all later prefixes. -/
theorem unshifted_density_and_visits (i : ℕ) :
    let p := Nat.nth Nat.Prime
    let M := ∏ j ∈ range i, p j
    let m := M.totient
    (∀ h : ℕ, 0 < h → h < 2*m^2 → ∀ᶠ N : ℕ in atTop,
      4*m^2 * ((range N).filter (fun s =>
        (∏ j ∈ range h, p (i+(s+j))) ≡ 1 [MOD M])).card ≤ (4*m+1)*N) →
    ∀ a : ℕ, a.Coprime M →
      (∀ᶠ N : ℕ in atTop, 2*N ≤ (2*m^2)^2 *
        ((range (N+2*m^2)).filter (fun k => (∏ j ∈ range k, p (i+j)) ≡ a [MOD M])).card) ∧
      ∀ L : ℕ, ∃ k, L < k ∧ (∏ j ∈ range k, p (i+j)) ≡ a [MOD M] := by
  intro p M m bounds
  apply prime_density_and_visits i
  intro b h hh lim
  exact shift_frequency (fun s => (∏ j ∈ range h, p (i+(s+j))) ≡ 1 [MOD M]) m b
    (bounds h hh lim)

/-- If a unit occurs only finitely often, a single fixed short length has
an excess of blocks of product one along arbitrarily large sample sizes. -/
theorem all_residues_or_excess (i : ℕ) :
    let p := Nat.nth Nat.Prime
    let M := ∏ j ∈ range i, p j
    let m := M.totient
    (∀ a : ℕ, a.Coprime M → ∀ L : ℕ, ∃ k, L < k ∧
      (∏ j ∈ range k, p (i+j)) ≡ a [MOD M]) ∨
    ∃ h : ℕ, 0 < h ∧ h < 2*m^2 ∧ ∃ᶠ N : ℕ in atTop,
      (4*m+1)*N < 4*m^2 * ((range N).filter (fun s =>
        (∏ j ∈ range h, p (i+(s+j))) ≡ 1 [MOD M])).card := by
  classical
  intro p M m
  by_cases hb : ∀ h : ℕ, 0 < h → h < 2*m^2 → ∀ᶠ N : ℕ in atTop,
      4*m^2 * ((range N).filter (fun s =>
        (∏ j ∈ range h, p (i+(s+j))) ≡ 1 [MOD M])).card ≤ (4*m+1)*N
  · exact Or.inl fun a ha => (unshifted_density_and_visits i hb a ha).2
  · right
    push Not at hb
    obtain ⟨h, hh, lim, bad⟩ := hb
    refine ⟨h, hh, lim, ?_⟩
    simpa only [Filter.Frequently, not_lt] using bad

end OMA.PrimeWalk

namespace OMA.R_mo_87240_R1

/-- The one-prime estimate concerns the single progression 1 mod M.
Here the allowed density is 1/φ(M) + 1/(4φ(M)²). -/
def H1 : Prop := ∀ i : ℕ,
  let p := Nat.nth Nat.Prime
  let M := ∏ j ∈ range i, p j
  let m := M.totient
  ∀ᶠ N : ℕ in atTop,
    4*m^2 * ((range N).filter (fun s => p (i+s) ≡ 1 [MOD M])).card ≤ (4*m+1)*N

/-- For each of finitely many longer lags, bound how often a consecutive
block has product one among the first N starting positions. -/
def H2 : Prop := ∀ i : ℕ,
  let p := Nat.nth Nat.Prime
  let M := ∏ j ∈ range i, p j
  let m := M.totient
  ∀ h : ℕ, 2 ≤ h → h < 2*m^2 → ∀ᶠ N : ℕ in atTop,
    4*m^2 * ((range N).filter (fun s =>
      (∏ j ∈ range h, p (i+(s+j))) ≡ 1 [MOD M])).card ≤ (4*m+1)*N

/-- The same estimates force every unit residue of the primorial arbitrarily late. -/
theorem all_unit_residues (one : H1) (many : H2) (i : ℕ) :
    let p := Nat.nth Nat.Prime
    let M := ∏ j ∈ range i, p j
    let m := M.totient
    ∀ a : ℕ, a.Coprime M →
      (∀ᶠ N : ℕ in atTop, 2*N ≤ (2*m^2)^2 *
        ((range (N+2*m^2)).filter (fun k => (∏ j ∈ range k, p (i+j)) ≡ a [MOD M])).card) ∧
      ∀ L : ℕ, ∃ k, L < k ∧ (∏ j ∈ range k, p (i+j)) ≡ a [MOD M] := by
  apply OMA.PrimeWalk.unshifted_density_and_visits i
  intro h hh lim
  rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl|hl
  · simpa using one i
  · exact many i h hl lim

theorem main : H1 → H2 → type_of% @OMA.S_mo_87240.main := by
  intro one many i
  exact (all_unit_residues one many i 1 (Nat.coprime_one_left _)).2 0

end OMA.R_mo_87240_R1
