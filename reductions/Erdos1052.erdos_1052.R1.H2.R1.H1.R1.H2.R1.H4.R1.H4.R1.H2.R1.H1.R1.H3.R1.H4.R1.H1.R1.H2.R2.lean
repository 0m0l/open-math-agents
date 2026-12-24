import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2
-- Credit: @Jerry1-cell

/-!
# Four cores force additional ordinary primes

The residual product estimate forces a least additional ordinary prime below
an explicit cutoff for each core. Its successor has only two exceptional
prime factors, 2 and19, and available core factors occurring once. Finite
proper-divisor certificates then localize it to the listed short sets.
The four remaining obligations retain the original hypotheses and add one
of these forced primes. This is a reduction, not an upper-bound proof.

Provenance: the ancestor path and leaf machinery, the repeated17 residual
argument and rational balance are reused with explicit source pointers below.
The finite localization is based on an independent exact rational audit.
No claim of novelty is made for the individual prime continuations.
-/

-- Source component: math/sole19_least_prime.lean
/-
A specialization to 19 of the existing repeated-17 least-prime machinery.
The generic path and leaf bounds are imported, not reproved.

Proof provenance (all sources from lefttosolve2/open-math-agents):
* one_fiber, smooth_tail, residual_weight, residual_eq, and find_least:
  reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R1.lean,
  lines 39-179 and 307-359; the source credits Graham's decreasing-prime paths.
* balance_q: reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean,
  lines 488-509.

Only the fixed repeated prime, exponent cutoffs, and strict cutoff convention
are changed. No global helper definitions are introduced.
-/

namespace NineteenLeast

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (tail_bound zleaf_bound facts prime_dvd_prime_pow exists_child two_mul_le path_bound
   one_add_le_B B_step B_nonneg B_anti prod_le_pow_of_card zleaf_form)

/-- Bound the weight of numbers with successor a power of two times a fixed odd part. -/
theorem one_fiber {Q : Finset ℕ} {u b : ℕ} (hb : 4 ≤ b)
    (lo : ∀ x ∈ Q, b ≤ x) (form : ∀ x ∈ Q, ∃ k, x + 1 = 2 ^ k * u) :
    ∏ x ∈ Q, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((b : ℚ) + 1) / ((b : ℚ) - 3) := by
  apply tail_bound Q.card Q b rfl hb lo
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ := form x hx
  obtain ⟨l, hl⟩ := form y hy
  have hkl : k < l := by
    by_contra! hn
    have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    omega
  have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hkl)
  rw [pow_succ, Nat.mul_right_comm (2 ^ k) 2 u, ← hk, ← hl] at this
  omega

/-- Separate the finitely many low powers of 19 and bound all remaining powers together. -/
theorem smooth_tail {S : Finset ℕ} {l : ℕ} (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (form : ∀ p ∈ S, ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 19 ^ j)
    (lo : ∀ p ∈ S, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 19 ^ j → b j ≤ p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
      ((19 : ℚ) ^ l / (19 ^ l - 3)) := by
  classical
  choose! K J spec using form
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let low := S.filter (fun p => J p < l)
  have small : ∏ x ∈ low, B x ≤
      ∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := Finset.range l)
      (fun p (hp : p ∈ low) => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    apply Finset.prod_le_prod
    · intro j _
      apply Finset.prod_nonneg
      intro p hp
      exact B_nonneg (prime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.one_le
    · intro j hj
      apply one_fiber (u := 19 ^ j) (hb j (Finset.mem_range.mp hj))
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        have hpS := (Finset.mem_filter.mp hp').1
        exact lo p hpS (K p) j (Finset.mem_range.mp hj) (hpJ ▸ (spec p hpS).2)
      · intro p hp
        obtain ⟨hp', hpJ⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, hpJ ▸ (spec p (Finset.mem_filter.mp hp').1).2⟩
  have large := zleaf_bound (z := 19) (by decide) l hl
      (S.filter (fun p => ¬ J p < l)) (fun p hp => by
        obtain ⟨hpS, hj⟩ := Finset.mem_filter.mp hp
        exact ⟨K p, J p, (spec p hpS).1, Nat.le_of_not_gt hj, (spec p hpS).2⟩)
  change (∏ p ∈ S, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => J p < l)]
  apply mul_le_mul small large
  · exact Finset.prod_nonneg fun p hp => B_nonneg (prime p (Finset.mem_filter.mp hp).1).1.one_le
  · apply Finset.prod_nonneg
    intro j hj
    have h : (4 : ℚ) ≤ b j := by exact_mod_cast hb j (Finset.mem_range.mp hj)
    exact div_nonneg (by linarith) (by linarith)

/-- Follow a decreasing odd-prime-divisor path within the primes left after removing a core.
A path either reaches a pure 2,19 successor or uses one of the available core primes.
Each available prime can end at most one path. -/
theorem residual_weight {a e t l : ℕ} {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (ht : 4 ≤ t) (allLarge : ∀ p ∈ P \ C, t ≤ p)
    (hl : 1 ≤ l) (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 19 ^ j → b j ≤ p) :
    ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) ≤
      ((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
       ((19 : ℚ) ^ l / (19 ^ l - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card := by
  classical
  let Q := P \ C
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have prime (p : ℕ) (hp : p ∈ Q) := hP p (Finset.mem_sdiff.mp hp).1
  obtain ⟨close, _, unique, _⟩ := facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 19)) E
  obtain ⟨g, hg⟩ := exists_child ({19} : Finset ℕ)
  have neOne {p : ℕ} (h : g p ∈ Q) : g p ≠ 1 := (prime _ h).1.ne_one
  have step (p : ℕ) (hp : p ∈ Q) (hc : g p ∈ Q) : 2 * g p ≤ p + 1 :=
    two_mul_le (prime _ hc).1 (prime _ hc).2 (prime _ hp).1 (prime _ hp).2 (hg p).1
  have inj {p r : ℕ} (hp : p ∈ Q) (hr : r ∈ Q) (hn : g p ≠ 1) (eq : g p = g r) : p = r := by
    obtain ⟨hc, h2, h17⟩ := (hg p).2.2.1 hn
    exact unique _ hc h2 h17 p (Finset.mem_sdiff.mp hp).1 r (Finset.mem_sdiff.mp hr).1
      (hg p).1 (eq ▸ (hg r).1)
  let L := Q.filter (fun p => g p ∉ Q)
  have path : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ L, B p :=
    path_bound g B Q.card Q rfl (fun p hp => (prime p hp).1.pos)
      (fun p hp hc => by have := step p hp hc; have := (prime _ hc).1.two_le; omega)
      (fun _ hp _ hr hc eq => inj hp hr (neOne hc) eq)
      (fun p hp => one_add_le_B (prime p hp).1.two_le)
      (fun p hp hc => B_step (prime _ hc).1.two_le (step p hp hc))
  let S := L.filter (fun p => g p = 1)
  let X := L.filter (fun p => ¬ g p = 1)
  have toQ {p : ℕ} (hp : p ∈ L) : p ∈ Q := (Finset.mem_filter.mp hp).1
  have toS {p : ℕ} (hp : p ∈ S) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have toX {p : ℕ} (hp : p ∈ X) : p ∈ Q := toQ (Finset.mem_filter.mp hp).1
  have form (p : ℕ) (hp : p ∈ S) : ∃ k j : ℕ, 1 ≤ k ∧ p + 1 = 2 ^ k * 19 ^ j := by
    have hleaf := (hg p).2.1 (Finset.mem_filter.mp hp).2
    by_cases pow2 : ∃ k : ℕ, p + 1 = 2 ^ k
    · obtain ⟨k, hk⟩ := pow2
      exact ⟨k, 0, by
        by_contra! h
        have hz : k = 0 := by omega
        have := (prime p (toS hp)).1.pos
        simp [hz] at hk
        omega, by simpa using hk⟩
    · obtain ⟨k, j, hk, _, hj⟩ := zleaf_form (by decide : Nat.Prime 19) (by decide)
          (prime p (toS hp)).1 (prime p (toS hp)).2 hleaf pow2
      exact ⟨k, j, hk, hj⟩
  have xs : X.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn g
    · intro p hp
      have hpX : p ∈ X := hp
      obtain ⟨hpL, hn⟩ := Finset.mem_filter.mp hpX
      obtain ⟨hc, h2, h17⟩ := (hg p).2.2.1 hn
      have hgp := close (g p) hc h2 h17 p (Finset.mem_sdiff.mp (toX hpX)).1 (hg p).1
      have hcC : g p ∈ C := by
        by_contra hno
        exact (Finset.mem_filter.mp hpL).2 (Finset.mem_sdiff.mpr ⟨hgp, hno⟩)
      exact available p (toX hpX) (g p) hcC (hg p).1
    · intro p hp r hr eq
      exact inj (toX hp) (toX hr) (Finset.mem_filter.mp (show p ∈ X from hp)).2 eq
  have tℚ : (4 : ℚ) ≤ t := by exact_mod_cast ht
  have xweight : ∏ p ∈ X, B p ≤ (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card :=
    prod_le_pow_of_card (by rw [le_div_iff₀ (by linarith : (0 : ℚ) < t - 1)]; linarith)
      (fun p hp => ⟨B_nonneg (prime p (toX hp)).1.one_le,
        B_anti (by omega) (allLarge p (toX hp))⟩) xs
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => g p = 1)]
  exact mul_le_mul (smooth_tail hl b hb (fun p hp => prime p (toS hp)) form
      (fun p hp => lo p (toS hp))) xweight
      (Finset.prod_nonneg fun p hp => B_nonneg (prime p (toX hp)).1.one_le)
      (le_trans (Finset.prod_nonneg fun p hp => B_nonneg (prime p (toS hp)).1.one_le)
        (smooth_tail hl b hb (fun p hp => prime p (toS hp)) form (fun p hp => lo p (toS hp))))

theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem residual_eq {a e : ℕ} {P C : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (core : R * (∏ p ∈ C, (1 + 1 / (p : ℚ))) = 2) :
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (19 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R := by
  have eq := balance_q hP (by positivity : 0 < 19 ^ e) E
  have seed : ((1 + 19 ^ e : ℕ) : ℚ) / ((19 ^ e : ℕ) : ℚ) = 1 + 1 / (19 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed, ← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1 / (p : ℚ)) sub] at eq
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) := Finset.prod_pos fun _ _ => by positivity
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc, eq, core]

theorem find_least_lt {a e t l : ℕ} {P C D : Finset ℕ} {R : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (eq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (19 : ℚ) ^ e) *
      ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = R)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (ha : 64 ≤ a) (he : 32 ≤ e) (ht : 4 ≤ t) (hl : 1 ≤ l)
    (b : ℕ → ℕ) (hb : ∀ j < l, 4 ≤ b j)
    (lo : ∀ p ∈ P \ C, t ≤ p → ∀ k j : ℕ, j < l → p + 1 = 2 ^ k * 19 ^ j → b j ≤ p)
    (limit : (1 + 1 / (2 : ℚ) ^ 64) * (1 + 1 / (19 : ℚ) ^ 32) *
      (((∏ j ∈ Finset.range l, (((b j : ℕ) : ℚ) + 1) / (((b j : ℕ) : ℚ) - 3)) *
        ((19 : ℚ) ^ l / (19 ^ l - 3))) * (((t : ℚ) + 1) / ((t : ℚ) - 1)) ^ D.card) < R) :
    ∃ p ∈ P \ C, p < t ∧ ∀ q ∈ P \ C, p ≤ q := by
  classical
  have existsSmall : ∃ p ∈ P \ C, p < t := by
    by_contra! far
    have weight := residual_weight hP E available ht (fun p hp => far p hp) hl b hb
        (fun p hp => lo p hp (far p hp))
    have pow2 : (2 : ℚ) ^ 64 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
    have pow17 : (19 : ℚ) ^ 32 ≤ 19 ^ e := pow_le_pow_right₀ (by norm_num) he
    have s2 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow2) 1
    have s17 := add_le_add_right (one_div_le_one_div_of_le (by positivity) pow17) 1
    have hprod : (0 : ℚ) ≤ ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have le := mul_le_mul (mul_le_mul s2 s17 (by positivity) (by positivity)) weight hprod (by positivity)
    rw [eq] at le
    exact (not_lt_of_ge le) limit
  obtain ⟨x, hx, hxt⟩ := existsSmall
  let Q := P \ C
  have ne : Q.Nonempty := ⟨x, hx⟩
  exact ⟨Q.min' ne, Q.min'_mem ne, lt_of_le_of_lt (Q.min'_le x hx) hxt, fun q hq => Q.min'_le q hq⟩


/-- A constant low-fiber floor gives the direct core-abundancy criterion.
The core product is exact, while the two exceptional power factors are bounded
using `64 ≤ a` and `32 ≤ e`. This proves existence and leastness, not a uniform
upper bound on either exponent. -/
theorem find_least_from_core {a e N l : ℕ} {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P)
    (available : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D)
    (ha : 64 ≤ a) (he : 32 ≤ e) (hN : 4 ≤ N) (hl : 1 ≤ l)
    (limit : (1 + 1 / (2 : ℚ) ^ 64) * (1 + 1 / (19 : ℚ) ^ 32) *
      (∏ p ∈ C, (1 + 1 / (p : ℚ))) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ D.card *
      ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ l *
        ((19 : ℚ) ^ l / (19 ^ l - 3))) < 2) :
    ∃ p ∈ P \ C, p < N ∧ ∀ q ∈ P \ C, p ≤ q := by
  classical
  have pos : 0 < ∏ p ∈ C, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun _ _ => by positivity
  have eqR := residual_eq hP E sub
    (R := 2 / (∏ p ∈ C, (1 + 1 / (p : ℚ))))
    (div_mul_cancel₀ 2 pos.ne')
  refine find_least_lt hP E eqR available ha he hN hl (fun _ => N)
    (fun _ _ => hN) (fun _ _ h _ _ _ _ => h) ?_
  apply (lt_div_iff₀ pos).mpr
  simp only [Finset.prod_const, Finset.card_range]
  calc
    _ = (1 + 1 / (2 : ℚ) ^ 64) * (1 + 1 / (19 : ℚ) ^ 32) *
        (∏ p ∈ C, (1 + 1 / (p : ℚ))) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ D.card *
        ((((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ l *
          ((19 : ℚ) ^ l / (19 ^ l - 3))) := by ring
    _ < 2 := limit

end NineteenLeast

-- Source component: math/sole19_least_shape.lean
/-
Generic available-endpoint version of the existing repeated-17 `least_shape`.
Proof provenance:
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R1.lean,
lines 206-248. The closure and square-exclusion facts are imported from the base.
Here the exceptional prime is 19 and the finite set of available ordinary
primes is a parameter. No global helper definitions are introduced.
-/

namespace NineteenLeast

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow two_mul_le)

/-- Every ordinary prime in the successor of the least extra prime is an
available core prime and occurs exactly once. -/
theorem least_shape_filter {a e p : ℕ} {P C D : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ q ∈ P, q)
    (hD : ∀ q ∈ D, q.Prime ∧ q ≠ 2 ∧ q ≠ 19)
    (hp : p ∈ P \ C) (least : ∀ q ∈ P \ C, p ≤ q)
    (available : ∀ q ∈ C, q ∣ p + 1 → q ∈ D) :
    ∃ k j : ℕ, 1 ≤ k ∧
      p + 1 = 2 ^ k * 19 ^ j * ∏ c ∈ D.filter (fun c => c ∣ p + 1), c := by
  classical
  obtain ⟨close, _, _, _, _, sq, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 19)) E
  have pP := (Finset.mem_sdiff.mp hp).1
  let S := D.filter (fun c => c ∣ p + 1)
  have support : (p + 1).primeFactors ⊆ insert 2 (insert 19 S) := by
    intro q hq
    obtain ⟨hq', hdiv, _⟩ := Nat.mem_primeFactors.mp hq
    by_cases h2 : q = 2
    · simp [h2]
    by_cases h19 : q = 19
    · simp [h19]
    have hqP := close q hq' h2 (by simpa using h19) p pP hdiv
    have hqC : q ∈ C := by
      by_contra no
      have hleast := least q (Finset.mem_sdiff.mpr ⟨hqP, no⟩)
      have hstep := two_mul_le hq' h2 (hP p pP).1 (hP p pP).2 hdiv
      have hq2 := hq'.two_le
      clear * - hleast hstep hq2
      omega
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨available q hqC hdiv, hdiv⟩))
  have cap {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h19 : q ≠ 19) :
      (p + 1).factorization q < 2 := by
    by_contra! h
    have hd := (hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
    exact sq q hq h2 (by simpa using h19) p pP (by simpa [pow_two] using hd)
  have factors : ∀ q ∈ S, (p + 1).factorization q = 1 := by
    intro q hq
    obtain ⟨hqD, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqPrime, hq2, hq19⟩ := hD q hqD
    have hlt : (p + 1).factorization q < 2 := cap hqPrime hq2 hq19
    have hpos : 0 < (p + 1).factorization q :=
      hqPrime.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
    exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hpos
  have two_not : 2 ∉ S := by
    intro h
    exact (hD 2 (Finset.mem_filter.mp h).1).2.1 rfl
  have nineteen_not : 19 ∉ S := by
    intro h
    exact (hD 19 (Finset.mem_filter.mp h).1).2.2 rfl
  have h2div : 2 ∣ p + 1 := by
    have hpmod := (hP p pP).1.mod_two_eq_one_iff_ne_two.mpr (hP p pP).2
    apply Nat.dvd_of_mod_eq_zero
    clear * - hpmod
    omega
  have hk : 1 ≤ (p + 1).factorization 2 :=
    (by decide : Nat.Prime 2).factorization_pos_of_dvd (Nat.succ_ne_zero p) h2div
  refine ⟨(p + 1).factorization 2, (p + 1).factorization 19, hk, ?_⟩
  have prod_power : (∏ q ∈ S, q ^ (p + 1).factorization q) = ∏ q ∈ S, q := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [factors q hq, pow_one]
  change p + 1 = 2 ^ (p + 1).factorization 2 *
    19 ^ (p + 1).factorization 19 * ∏ q ∈ S, q
  calc
    p + 1 = ∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
    _ = ∏ q ∈ insert 2 (insert 19 S), q ^ (p + 1).factorization q := by
      apply Finset.prod_subset support
      intro q _ hq
      have hz : (p + 1).factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa using hq)
      simp [hz]
    _ = _ := by
      rw [Finset.prod_insert (by simp [two_not]), Finset.prod_insert nineteen_not,
        prod_power]
      ring

/-- Form suited to the finite squarefree-product certificate. -/
theorem least_shape {a e p : ℕ} {P C D : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ q ∈ P, q)
    (hD : ∀ q ∈ D, q.Prime ∧ q ≠ 2 ∧ q ≠ 19)
    (hp : p ∈ P \ C) (least : ∀ q ∈ P \ C, p ≤ q)
    (available : ∀ q ∈ C, q ∣ p + 1 → q ∈ D) :
    ∃ k j : ℕ, ∃ S : Finset ℕ, 1 ≤ k ∧ S ⊆ D ∧
      p + 1 = 2 ^ k * 19 ^ j * ∏ c ∈ S, c := by
  obtain ⟨k, j, hk, eq⟩ := least_shape_filter hP E hD hp least available
  exact ⟨k, j, D.filter (fun c => c ∣ p + 1), hk, Finset.filter_subset _ _, eq⟩

end NineteenLeast

-- Source component: core-localization-bridge.lean
/- Core supplier bookkeeping and abundancy bounds for least-prime localization. -/

namespace CoreLocalization

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow five_dvd_two_pow_add_one kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

theorem available_of_suppliers {a e : ℕ} {P C D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (no19 : 19 ∉ C) (ha : a % 4 = 2)
    (suppliers : ∀ c ∈ C, c ∉ D → c = 5 ∨ ∃ q ∈ C, c ∣ q + 1) :
    ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D := by
  classical
  obtain ⟨_, _, unique, binary, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 19)) E
  intro p hp c hc hd
  by_contra hn
  have hc19 : c ∉ ({19} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using (fun h : c = 19 => no19 (h ▸ hc))
  rcases suppliers c hc hn with rfl | ⟨q, hq, hqd⟩
  · exact binary 5 (by norm_num) (by decide) (by simp)
      (five_dvd_two_pow_add_one ha) p (Finset.mem_sdiff.mp hp).1 hd
  · have eq := unique c (hP c (sub hc)).1 (hP c (sub hc)).2 hc19
      p (Finset.mem_sdiff.mp hp).1 q (sub hq) hd hqd
    exact (Finset.mem_sdiff.mp hp).2 (eq ▸ hq)

theorem core_insert_lt_two {a e r : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (hr : r ∈ P \ C) :
    (∏ p ∈ C, (1 + 1 / (p : ℚ))) * (1 + 1 / (r : ℚ)) < 2 := by
  classical
  have eq := NineteenLeast.balance_q hP (by positivity : 0 < 19 ^ e) E
  have seed : ((1 + 19 ^ e : ℕ) : ℚ) / ((19 ^ e : ℕ) : ℚ) =
      1 + 1 / (19 : ℚ) ^ e := by
    push_cast
    field_simp
    ring
  rw [seed] at eq
  have hp : 0 < ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun _ _ => by positivity
  have hs : 1 < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (19 : ℚ) ^ e) := by
    have h2 : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    have h19 : (0 : ℚ) < 1 / (19 : ℚ) ^ e := by positivity
    nlinarith
  have hlt : (∏ p ∈ P, (1 + 1 / (p : ℚ))) < 2 := by
    nlinarith
  have hsub : insert r C ⊆ P := Finset.insert_subset (Finset.mem_sdiff.mp hr).1 sub
  have hle : (∏ p ∈ insert r C, (1 + 1 / (p : ℚ))) ≤
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hp
      positivity
    · intro p hp _
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
  rw [Finset.prod_insert (Finset.mem_sdiff.mp hr).2] at hle
  simpa only [mul_comm] using hle.trans_lt hlt

theorem lower_of_core {a e r lo : ℕ} {P C : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : C ⊆ P) (hr : r ∈ P \ C)
    (cutoff : 2 ≤ (∏ p ∈ C, (1 + 1 / (p : ℚ))) * (1 + 1 / (lo : ℚ))) :
    lo < r := by
  have bound := core_insert_lt_two hP E sub hr
  by_contra! h
  have hr0 : (0 : ℚ) < r := by
    exact_mod_cast (hP r (Finset.mem_sdiff.mp hr).1).1.pos
  have hle : (r : ℚ) ≤ lo := by exact_mod_cast h
  have inv := one_div_le_one_div_of_le hr0 hle
  have hprod : 0 ≤ ∏ p ∈ C, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add_left inv 1) hprod
  linarith

theorem unitary_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19)
    (he : 256 ∣ n.factorization 19) (ha : padicValNat 2 n % 4 = 2) :
    ∃ P : Finset ℕ,
      (∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ≠ 19 ∧ p ∣ n) ∧
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 19 ^ n.factorization 19) *
        ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 19 ^ n.factorization 19 * ∏ p ∈ P, p ∧
      32 ≤ n.factorization 19 ∧ 3 ∈ P ∧ 5 ∈ P := by
  classical
  obtain ⟨h19n, hs⟩ := simple_of_unique_repeated hn.2.ne' sole
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19} : Finset ℕ))
  have h19pf : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h19n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h19pf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨close, binary, _⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 19)) E
  have h5 : 5 ∈ P := binary 5 (by norm_num) (by decide) (by simp)
    (five_dvd_two_pow_add_one ha)
  have h3 : 3 ∈ P := close 3 (by norm_num) (by decide) (by simp) 5 h5 (by norm_num)
  refine ⟨P, ?_, hP, E, ?_, h3, h5⟩
  · intro p
    clear * - hn
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, hp⟩, h19⟩
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨hp, h2, h19, hd⟩
    · rintro ⟨hp, h2, h19, hd⟩
      exact ⟨⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, h19⟩
  · have hpos : 0 < n.factorization 19 :=
      (by norm_num : Nat.Prime 19).factorization_pos_of_dvd hn.2.ne' h19n
    have := Nat.le_of_dvd hpos he
    omega

end CoreLocalization

-- Source component: literature/core_least_forms.lean
/-
Finite direct-form classification for the four remaining sole19 cores.
Source-only draft: lead-owned kernel checking is required.
Arithmetic independently enumerated in core-least-direct-audit.json.
The chain/leaf method is existing work of the ancestor reductions;
@ANaka and @cristian-frunze already recorded numeric continuations including
91807 and92383. No individual prime or chain is claimed newly discovered.
Only lemmas are declared here; local computations obey the reduction rule.
-/

namespace Sole19LeastForms

private theorem prime_mem_from_divisor_certificate {r : ℕ} {W : Finset ℕ}
    (hp : r.Prime)
    (hc : r ∈ W ∨ ∃ d : Fin 548, 1 < (d : ℕ) ∧ (d : ℕ) < r ∧ r % (d : ℕ) = 0) :
    r ∈ W := by
  rcases hc with hm | ⟨d, hlo, hlt, hmod⟩
  · exact hm
  · rcases hp.eq_one_or_self_of_dvd (d : ℕ) (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
    · exact (hlo.ne' h1).elim
    · exact (hlt.ne heq).elim

private theorem shape_exponent_bounds {r k j m : ℕ}
    (hr : r < 300000) (hm : 0 < m)
    (he : r + 1 = 2 ^ k * 19 ^ j * m) : k < 19 ∧ j < 5 := by
  have hmul : 2 ^ k * 19 ^ j ≤ 2 ^ k * 19 ^ j * m :=
    Nat.le_mul_of_pos_right _ hm
  have htwo : 2 ^ k ≤ r + 1 := by
    calc
      2 ^ k ≤ 2 ^ k * 19 ^ j := Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) j)
      _ ≤ 2 ^ k * 19 ^ j * m := hmul
      _ = r + 1 := he.symm
  have hnineteen : 19 ^ j ≤ r + 1 := by
    calc
      19 ^ j ≤ 2 ^ k * 19 ^ j := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) k)
      _ ≤ 2 ^ k * 19 ^ j * m := hmul
      _ = r + 1 := he.symm
  constructor
  · by_contra h
    have hk : 19 ≤ k := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    norm_num at hpow
    clear * - hr htwo hpow
    omega
  · by_contra h
    have hj : 5 ≤ j := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < 19) hj
    norm_num at hpow
    clear * - hr hnineteen hpow
    omega

private theorem subset_products_1 {S : Finset ℕ} (hS : S ⊆ ({127, 151, 1663, 2887} : Finset ℕ)) :
    (∏ c ∈ S, c) ∈ ({1, 127, 151, 1663, 2887, 19177, 211201, 251113, 366649, 435937, 4801081, 31891351, 55363999, 609737287, 724963231, 92070330337} : Finset ℕ) := by
  have ht : ∀ T ∈ ({127, 151, 1663, 2887} : Finset ℕ).powerset, (∏ c ∈ T, c) ∈ ({1, 127, 151, 1663, 2887, 19177, 211201, 251113, 366649, 435937, 4801081, 31891351, 55363999, 609737287, 724963231, 92070330337} : Finset ℕ) := by
    decide +kernel
  exact ht S (Finset.mem_powerset.mpr hS)

set_option maxRecDepth 24000 in
private theorem finite_forms_1 : ∀ (k : Fin 19) (j : Fin 5) (m : ℕ),
    m ∈ ({1, 127, 151, 1663, 2887, 19177, 211201, 251113, 366649, 435937, 4801081, 31891351, 55363999, 609737287, 724963231, 92070330337} : Finset ℕ) →
    let r := 2 ^ (k : ℕ) * 19 ^ (j : ℕ) * m - 1
    8859 ≤ r → r < 300000 → r ∉ ({3, 5, 7, 13, 127, 151, 1663, 2887} : Finset ℕ) →
    r ∈ ({11551, 91807, 92383, 131071, 184831} : Finset ℕ) ∨
      ∃ d : Fin 548, 1 < (d : ℕ) ∧ (d : ℕ) < r ∧ r % (d : ℕ) = 0 := by
  decide +kernel

/-- Direct factor-form classifier for core 1; primality is an input, never a finite decision. -/
theorem core1 {r k j : ℕ} {S : Finset ℕ} (hp : r.Prime)
    (hlo : 8859 ≤ r) (hhi : r < 300000) (hout : r ∉ ({3, 5, 7, 13, 127, 151, 1663, 2887} : Finset ℕ))
    (hS : S ⊆ ({127, 151, 1663, 2887} : Finset ℕ)) (he : r + 1 = 2 ^ k * 19 ^ j * ∏ c ∈ S, c) :
    r ∈ ({11551, 91807, 92383, 131071, 184831} : Finset ℕ) := by
  let m := ∏ c ∈ S, c
  have hm : m ∈ ({1, 127, 151, 1663, 2887, 19177, 211201, 251113, 366649, 435937, 4801081, 31891351, 55363999, 609737287, 724963231, 92070330337} : Finset ℕ) := subset_products_1 hS
  have hmpos : 0 < m := by
    have hpos : ∀ v ∈ ({1, 127, 151, 1663, 2887, 19177, 211201, 251113, 366649, 435937, 4801081, 31891351, 55363999, 609737287, 724963231, 92070330337} : Finset ℕ), 0 < v := by decide
    exact hpos m hm
  have hr : r < 300000 := by
    clear * - hhi
    omega
  have he' : r + 1 = 2 ^ k * 19 ^ j * m := he
  obtain ⟨hk, hj⟩ := shape_exponent_bounds hr hmpos he'
  have heq : 2 ^ k * 19 ^ j * m - 1 = r := by
    clear * - he'
    omega
  have hc := finite_forms_1 ⟨k, hk⟩ ⟨j, hj⟩ m hm
  dsimp only at hc
  rw [heq] at hc
  exact prime_mem_from_divisor_certificate hp (hc hlo hhi hout)

private theorem subset_products_2 {S : Finset ℕ} (hS : S ⊆ ({127, 1663, 4831} : Finset ℕ)) :
    (∏ c ∈ S, c) ∈ ({1, 127, 1663, 4831, 211201, 613537, 8033953, 1020312031} : Finset ℕ) := by
  have ht : ∀ T ∈ ({127, 1663, 4831} : Finset ℕ).powerset, (∏ c ∈ T, c) ∈ ({1, 127, 1663, 4831, 211201, 613537, 8033953, 1020312031} : Finset ℕ) := by
    decide +kernel
  exact ht S (Finset.mem_powerset.mpr hS)

set_option maxRecDepth 24000 in
private theorem finite_forms_2 : ∀ (k : Fin 19) (j : Fin 5) (m : ℕ),
    m ∈ ({1, 127, 1663, 4831, 211201, 613537, 8033953, 1020312031} : Finset ℕ) →
    let r := 2 ^ (k : ℕ) * 19 ^ (j : ℕ) * m - 1
    3964 ≤ r → r < 120000 → r ∉ ({3, 5, 7, 13, 127, 151, 1663, 4831} : Finset ℕ) →
    r ∈ ({8191, 9661, 11551} : Finset ℕ) ∨
      ∃ d : Fin 548, 1 < (d : ℕ) ∧ (d : ℕ) < r ∧ r % (d : ℕ) = 0 := by
  decide +kernel

/-- Direct factor-form classifier for core 2; primality is an input, never a finite decision. -/
theorem core2 {r k j : ℕ} {S : Finset ℕ} (hp : r.Prime)
    (hlo : 3964 ≤ r) (hhi : r < 120000) (hout : r ∉ ({3, 5, 7, 13, 127, 151, 1663, 4831} : Finset ℕ))
    (hS : S ⊆ ({127, 1663, 4831} : Finset ℕ)) (he : r + 1 = 2 ^ k * 19 ^ j * ∏ c ∈ S, c) :
    r ∈ ({8191, 9661, 11551} : Finset ℕ) := by
  let m := ∏ c ∈ S, c
  have hm : m ∈ ({1, 127, 1663, 4831, 211201, 613537, 8033953, 1020312031} : Finset ℕ) := subset_products_2 hS
  have hmpos : 0 < m := by
    have hpos : ∀ v ∈ ({1, 127, 1663, 4831, 211201, 613537, 8033953, 1020312031} : Finset ℕ), 0 < v := by decide
    exact hpos m hm
  have hr : r < 300000 := by
    clear * - hhi
    omega
  have he' : r + 1 = 2 ^ k * 19 ^ j * m := he
  obtain ⟨hk, hj⟩ := shape_exponent_bounds hr hmpos he'
  have heq : 2 ^ k * 19 ^ j * m - 1 = r := by
    clear * - he'
    omega
  have hc := finite_forms_2 ⟨k, hk⟩ ⟨j, hj⟩ m hm
  dsimp only at hc
  rw [heq] at hc
  exact prime_mem_from_divisor_certificate hp (hc hlo hhi hout)

private theorem subset_products_3 {S : Finset ℕ} (hS : S ⊆ ({127, 1663, 5737} : Finset ℕ)) :
    (∏ c ∈ S, c) ∈ ({1, 127, 1663, 5737, 211201, 728599, 9540631, 1211660137} : Finset ℕ) := by
  have ht : ∀ T ∈ ({127, 1663, 5737} : Finset ℕ).powerset, (∏ c ∈ T, c) ∈ ({1, 127, 1663, 5737, 211201, 728599, 9540631, 1211660137} : Finset ℕ) := by
    decide +kernel
  exact ht S (Finset.mem_powerset.mpr hS)

set_option maxRecDepth 24000 in
private theorem finite_forms_3 : ∀ (k : Fin 19) (j : Fin 5) (m : ℕ),
    m ∈ ({1, 127, 1663, 5737, 211201, 728599, 9540631, 1211660137} : Finset ℕ) →
    let r := 2 ^ (k : ℕ) * 19 ^ (j : ℕ) * m - 1
    3509 ≤ r → r < 100000 → r ∉ ({3, 5, 7, 13, 127, 151, 1663, 5737} : Finset ℕ) →
    r ∈ ({8191, 11551} : Finset ℕ) ∨
      ∃ d : Fin 548, 1 < (d : ℕ) ∧ (d : ℕ) < r ∧ r % (d : ℕ) = 0 := by
  decide +kernel

/-- Direct factor-form classifier for core 3; primality is an input, never a finite decision. -/
theorem core3 {r k j : ℕ} {S : Finset ℕ} (hp : r.Prime)
    (hlo : 3509 ≤ r) (hhi : r < 100000) (hout : r ∉ ({3, 5, 7, 13, 127, 151, 1663, 5737} : Finset ℕ))
    (hS : S ⊆ ({127, 1663, 5737} : Finset ℕ)) (he : r + 1 = 2 ^ k * 19 ^ j * ∏ c ∈ S, c) :
    r ∈ ({8191, 11551} : Finset ℕ) := by
  let m := ∏ c ∈ S, c
  have hm : m ∈ ({1, 127, 1663, 5737, 211201, 728599, 9540631, 1211660137} : Finset ℕ) := subset_products_3 hS
  have hmpos : 0 < m := by
    have hpos : ∀ v ∈ ({1, 127, 1663, 5737, 211201, 728599, 9540631, 1211660137} : Finset ℕ), 0 < v := by decide
    exact hpos m hm
  have hr : r < 300000 := by
    clear * - hhi
    omega
  have he' : r + 1 = 2 ^ k * 19 ^ j * m := he
  obtain ⟨hk, hj⟩ := shape_exponent_bounds hr hmpos he'
  have heq : 2 ^ k * 19 ^ j * m - 1 = r := by
    clear * - he'
    omega
  have hc := finite_forms_3 ⟨k, hk⟩ ⟨j, hj⟩ m hm
  dsimp only at hc
  rw [heq] at hc
  exact prime_mem_from_divisor_certificate hp (hc hlo hhi hout)

private theorem subset_products_4 {S : Finset ℕ} (hS : S ⊆ ({151, 2887, 3301} : Finset ℕ)) :
    (∏ c ∈ S, c) ∈ ({1, 151, 2887, 3301, 435937, 498451, 9529987, 1439028037} : Finset ℕ) := by
  have ht : ∀ T ∈ ({151, 2887, 3301} : Finset ℕ).powerset, (∏ c ∈ T, c) ∈ ({1, 151, 2887, 3301, 435937, 498451, 9529987, 1439028037} : Finset ℕ) := by
    decide +kernel
  exact ht S (Finset.mem_powerset.mpr hS)

set_option maxRecDepth 24000 in
private theorem finite_forms_4 : ∀ (k : Fin 19) (j : Fin 5) (m : ℕ),
    m ∈ ({1, 151, 2887, 3301, 435937, 498451, 9529987, 1439028037} : Finset ℕ) →
    let r := 2 ^ (k : ℕ) * 19 ^ (j : ℕ) * m - 1
    2431 ≤ r → r < 70000 → r ∉ ({3, 5, 7, 13, 127, 151, 2887, 3301} : Finset ℕ) →
    r ∈ ({4831, 5737, 8191, 11551, 26407} : Finset ℕ) ∨
      ∃ d : Fin 548, 1 < (d : ℕ) ∧ (d : ℕ) < r ∧ r % (d : ℕ) = 0 := by
  decide +kernel

/-- Direct factor-form classifier for core 4; primality is an input, never a finite decision. -/
theorem core4 {r k j : ℕ} {S : Finset ℕ} (hp : r.Prime)
    (hlo : 2431 ≤ r) (hhi : r < 70000) (hout : r ∉ ({3, 5, 7, 13, 127, 151, 2887, 3301} : Finset ℕ))
    (hS : S ⊆ ({151, 2887, 3301} : Finset ℕ)) (he : r + 1 = 2 ^ k * 19 ^ j * ∏ c ∈ S, c) :
    r ∈ ({4831, 5737, 8191, 11551, 26407} : Finset ℕ) := by
  let m := ∏ c ∈ S, c
  have hm : m ∈ ({1, 151, 2887, 3301, 435937, 498451, 9529987, 1439028037} : Finset ℕ) := subset_products_4 hS
  have hmpos : 0 < m := by
    have hpos : ∀ v ∈ ({1, 151, 2887, 3301, 435937, 498451, 9529987, 1439028037} : Finset ℕ), 0 < v := by decide
    exact hpos m hm
  have hr : r < 300000 := by
    clear * - hhi
    omega
  have he' : r + 1 = 2 ^ k * 19 ^ j * m := he
  obtain ⟨hk, hj⟩ := shape_exponent_bounds hr hmpos he'
  have heq : 2 ^ k * 19 ^ j * m - 1 = r := by
    clear * - he'
    omega
  have hc := finite_forms_4 ⟨k, hk⟩ ⟨j, hj⟩ m hm
  dsimp only at hc
  rw [heq] at hc
  exact prime_mem_from_divisor_certificate hp (hc hlo hhi hout)

end Sole19LeastForms

-- Source component: core-localization-cases.lean
/- Localization of the least additional ordinary prime for four explicit cores.
The generic residual path bounds are credited in the imported scratch modules.
Final submission must bundle these modules and retain that attribution. -/

namespace CoreLocalization

theorem core1 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : ({3, 5, 7, 13, 127, 151, 1663, 2887} : Finset ℕ) ⊆ P)
    (ha : 64 ≤ a) (he : 32 ≤ e) (hamod : a % 4 = 2) :
    ∃ r ∈ P, r ∈ ({11551, 91807, 92383, 131071, 184831} : Finset ℕ) := by
  classical
  have available := available_of_suppliers (D := ({127, 151, 1663, 2887} : Finset ℕ)) hP E sub
    (by norm_num) hamod (by
      intro c hc hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨5, by norm_num, by norm_num⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨13, by norm_num, by norm_num⟩
      · exact Or.inr ⟨1663, by norm_num, by norm_num⟩
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
)
  obtain ⟨r, hr, hi, least⟩ := NineteenLeast.find_least_from_core
    (N := 300000) (l := 5) hP E sub available ha he (by norm_num) (by norm_num)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have lo : 8859 < r := lower_of_core hP E sub hr
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hD : ∀ q ∈ ({127, 151, 1663, 2887} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ 19 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    all_goals norm_num
  obtain ⟨k, j, S, _, hS, shape⟩ := NineteenLeast.least_shape hP E hD hr least
    (available r hr)
  exact ⟨r, (Finset.mem_sdiff.mp hr).1,
    Sole19LeastForms.core1 (hP r (Finset.mem_sdiff.mp hr).1).1 lo.le hi
      (Finset.mem_sdiff.mp hr).2 hS shape⟩

theorem core2 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : ({3, 5, 7, 13, 127, 151, 1663, 4831} : Finset ℕ) ⊆ P)
    (ha : 64 ≤ a) (he : 32 ≤ e) (hamod : a % 4 = 2) :
    ∃ r ∈ P, r ∈ ({8191, 9661, 11551} : Finset ℕ) := by
  classical
  have available := available_of_suppliers (D := ({127, 1663, 4831} : Finset ℕ)) hP E sub
    (by norm_num) hamod (by
      intro c hc hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨5, by norm_num, by norm_num⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨13, by norm_num, by norm_num⟩
      · exact Or.inr ⟨1663, by norm_num, by norm_num⟩
      · exact (hn (by norm_num)).elim
      · exact Or.inr ⟨4831, by norm_num, by norm_num⟩
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
)
  obtain ⟨r, hr, hi, least⟩ := NineteenLeast.find_least_from_core
    (N := 120000) (l := 5) hP E sub available ha he (by norm_num) (by norm_num)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have lo : 3964 < r := lower_of_core hP E sub hr
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hD : ∀ q ∈ ({127, 1663, 4831} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ 19 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    all_goals norm_num
  obtain ⟨k, j, S, _, hS, shape⟩ := NineteenLeast.least_shape hP E hD hr least
    (available r hr)
  exact ⟨r, (Finset.mem_sdiff.mp hr).1,
    Sole19LeastForms.core2 (hP r (Finset.mem_sdiff.mp hr).1).1 lo.le hi
      (Finset.mem_sdiff.mp hr).2 hS shape⟩

theorem core3 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : ({3, 5, 7, 13, 127, 151, 1663, 5737} : Finset ℕ) ⊆ P)
    (ha : 64 ≤ a) (he : 32 ≤ e) (hamod : a % 4 = 2) :
    ∃ r ∈ P, r ∈ ({8191, 11551} : Finset ℕ) := by
  classical
  have available := available_of_suppliers (D := ({127, 1663, 5737} : Finset ℕ)) hP E sub
    (by norm_num) hamod (by
      intro c hc hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨5, by norm_num, by norm_num⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨13, by norm_num, by norm_num⟩
      · exact Or.inr ⟨1663, by norm_num, by norm_num⟩
      · exact (hn (by norm_num)).elim
      · exact Or.inr ⟨5737, by norm_num, by norm_num⟩
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
)
  obtain ⟨r, hr, hi, least⟩ := NineteenLeast.find_least_from_core
    (N := 100000) (l := 5) hP E sub available ha he (by norm_num) (by norm_num)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have lo : 3509 < r := lower_of_core hP E sub hr
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hD : ∀ q ∈ ({127, 1663, 5737} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ 19 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    all_goals norm_num
  obtain ⟨k, j, S, _, hS, shape⟩ := NineteenLeast.least_shape hP E hD hr least
    (available r hr)
  exact ⟨r, (Finset.mem_sdiff.mp hr).1,
    Sole19LeastForms.core3 (hP r (Finset.mem_sdiff.mp hr).1).1 lo.le hi
      (Finset.mem_sdiff.mp hr).2 hS shape⟩

theorem core4 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 19 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 19 ^ e * ∏ p ∈ P, p)
    (sub : ({3, 5, 7, 13, 127, 151, 2887, 3301} : Finset ℕ) ⊆ P)
    (ha : 64 ≤ a) (he : 32 ≤ e) (hamod : a % 4 = 2) :
    ∃ r ∈ P, r ∈ ({4831, 5737, 8191, 11551, 26407} : Finset ℕ) := by
  classical
  have available := available_of_suppliers (D := ({151, 2887, 3301} : Finset ℕ)) hP E sub
    (by norm_num) hamod (by
      intro c hc hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨5, by norm_num, by norm_num⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨13, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3301, by norm_num, by norm_num⟩
      · exact Or.inr ⟨3301, by norm_num, by norm_num⟩
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
      · exact (hn (by norm_num)).elim
)
  obtain ⟨r, hr, hi, least⟩ := NineteenLeast.find_least_from_core
    (N := 70000) (l := 5) hP E sub available ha he (by norm_num) (by norm_num)
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have lo : 2431 < r := lower_of_core hP E sub hr
    (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  have hD : ∀ q ∈ ({151, 2887, 3301} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ 19 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    all_goals norm_num
  obtain ⟨k, j, S, _, hS, shape⟩ := NineteenLeast.least_shape hP E hD hr least
    (available r hr)
  exact ⟨r, (Finset.mem_sdiff.mp hr).1,
    Sole19LeastForms.core4 (hP r (Finset.mem_sdiff.mp hr).1).1 lo.le hi
      (Finset.mem_sdiff.mp hr).2 hS shape⟩

end CoreLocalization

-- Source component: math/sole19_core_reduction_r2.lean
/-
Four residual cases for the existing four-core branch. The least-extra-prime
localization and finite factor-form certificates are proved in the imported
scratch modules. Final assembly must retain their prior-art credit.

Only H1--H4 are new global definitions. Each asks for a uniform binary
exponent bound in one explicit core with a forced additional prime. The
small-exponent branch is handled directly by the final maximum with 64.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R2

/-- Core 1, with one of its forced additional ordinary primes. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n →
    (∀ p ∈ ({7, 13, 127, 151, 1663, 2887} : Finset ℕ), p ∣ n) →
    (∃ r ∈ ({11551, 91807, 92383, 131071, 184831} : Finset ℕ), r ∣ n) → padicValNat 2 n ≤ A

/-- Core 2, with one of its forced additional ordinary primes. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n →
    (∀ p ∈ ({7, 13, 127, 151, 1663, 4831} : Finset ℕ), p ∣ n) →
    (∃ r ∈ ({8191, 9661, 11551} : Finset ℕ), r ∣ n) → padicValNat 2 n ≤ A

/-- Core 3, with one of its forced additional ordinary primes. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n →
    (∀ p ∈ ({7, 13, 127, 151, 1663, 5737} : Finset ℕ), p ∣ n) →
    (∃ r ∈ ({8191, 11551} : Finset ℕ), r ∣ n) → padicValNat 2 n ≤ A

/-- Core 4, with one of its forced additional ordinary primes. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    256 ∣ n.factorization 19 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → 13 ∣ n → ¬ 31 ∣ n → ¬ 37 ∣ n →
    (∀ p ∈ ({7, 13, 127, 151, 2887, 3301} : Finset ℕ), p ∣ n) →
    (∃ r ∈ ({4831, 5737, 8191, 11551, 26407} : Finset ℕ), r ∣ n) → padicValNat 2 n ≤ A

/-- Add the forced primes 3 and 5 to an ordinary six-prime core. -/
theorem core_subset {n : ℕ} {P C : Finset ℕ}
    (mem : ∀ p, p ∈ P ↔ p.Prime ∧ p ≠ 2 ∧ p ≠ 19 ∧ p ∣ n)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (ordinary : ∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ≠ 19)
    (divides : ∀ p ∈ C, p ∣ n) : insert 3 (insert 5 C) ⊆ P := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h3
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h5
  exact (mem p).mpr ⟨(ordinary p hp).1, (ordinary p hp).2.1,
    (ordinary p hp).2.2, divides p hp⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3bound⟩ ⟨A4, h4⟩
  refine ⟨max 64 (max (max A1 A2) (max A3 A4)), ?_⟩
  intro n hn sole he ha h20 h28 h7 h13 h31 h37 hcore
  by_cases ha64 : 64 ≤ padicValNat 2 n
  · obtain ⟨P, mem, hP, E, he32, h3, h5⟩ := CoreLocalization.unitary_data hn sole he ha
    obtain ⟨C, hC, hCn⟩ := hcore
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · have ordinary : ∀ p ∈ ({7, 13, 127, 151, 1663, 2887} : Finset ℕ), p.Prime ∧ p ≠ 2 ∧ p ≠ 19 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals norm_num
      have sub := core_subset mem h3 h5 ordinary hCn
      obtain ⟨r, hrP, hrlist⟩ := CoreLocalization.core1 hP E sub ha64 he32 ha
      have extra : ∃ r ∈ ({11551, 91807, 92383, 131071, 184831} : Finset ℕ), r ∣ n :=
        ⟨r, hrlist, ((mem r).mp hrP).2.2.2⟩
      exact (h1 n hn sole he ha h20 h28 h7 h13 h31 h37 hCn extra).trans
        ((le_max_left A1 A2).trans ((le_max_left (max A1 A2) (max A3 A4)).trans (le_max_right 64 _)))
    · have ordinary : ∀ p ∈ ({7, 13, 127, 151, 1663, 4831} : Finset ℕ), p.Prime ∧ p ≠ 2 ∧ p ≠ 19 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals norm_num
      have sub := core_subset mem h3 h5 ordinary hCn
      obtain ⟨r, hrP, hrlist⟩ := CoreLocalization.core2 hP E sub ha64 he32 ha
      have extra : ∃ r ∈ ({8191, 9661, 11551} : Finset ℕ), r ∣ n :=
        ⟨r, hrlist, ((mem r).mp hrP).2.2.2⟩
      exact (h2 n hn sole he ha h20 h28 h7 h13 h31 h37 hCn extra).trans
        ((le_max_right A1 A2).trans ((le_max_left (max A1 A2) (max A3 A4)).trans (le_max_right 64 _)))
    · have ordinary : ∀ p ∈ ({7, 13, 127, 151, 1663, 5737} : Finset ℕ), p.Prime ∧ p ≠ 2 ∧ p ≠ 19 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals norm_num
      have sub := core_subset mem h3 h5 ordinary hCn
      obtain ⟨r, hrP, hrlist⟩ := CoreLocalization.core3 hP E sub ha64 he32 ha
      have extra : ∃ r ∈ ({8191, 11551} : Finset ℕ), r ∣ n :=
        ⟨r, hrlist, ((mem r).mp hrP).2.2.2⟩
      exact (h3bound n hn sole he ha h20 h28 h7 h13 h31 h37 hCn extra).trans
        ((le_max_left A3 A4).trans ((le_max_right (max A1 A2) (max A3 A4)).trans (le_max_right 64 _)))
    · have ordinary : ∀ p ∈ ({7, 13, 127, 151, 2887, 3301} : Finset ℕ), p.Prime ∧ p ≠ 2 ∧ p ≠ 19 := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals norm_num
      have sub := core_subset mem h3 h5 ordinary hCn
      obtain ⟨r, hrP, hrlist⟩ := CoreLocalization.core4 hP E sub ha64 he32 ha
      have extra : ∃ r ∈ ({4831, 5737, 8191, 11551, 26407} : Finset ℕ), r ∣ n :=
        ⟨r, hrlist, ((mem r).mp hrP).2.2.2⟩
      exact (h4 n hn sole he ha h20 h28 h7 h13 h31 h37 hCn extra).trans
        ((le_max_right A3 A4).trans ((le_max_right (max A1 A2) (max A3 A4)).trans (le_max_right 64 _)))
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge ha64)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R2
