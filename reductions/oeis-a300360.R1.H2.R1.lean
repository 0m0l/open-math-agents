import OMAReductions.R_oeis_a300360_R1
import Mathlib

-- Reduction oeis-a300360.R1.H2.R1 of step oeis-a300360.R1.H2
-- Credit: @MBimrose

/-!
Genuine new-family decomposition of the open `n = 2 (mod 4)` hypothesis.

The four components isolated here were proved during this run (lead `sw-x4q.5.10`):

* `m = 2*s^2 + 2*s + 9`, `s >= 5` (worker `sw-x4q.5.10.3`, seed `(8,0)`);
* the second tower `m = 2*s^2+2*s+1+2^(2*d-3)`, `d` odd `>= 3`, `2^(d-2) < s`
  (worker `sw-x4q.5.10.4`);
* the third tower `m = t^2+2^(2*d-6)+4`, `d` odd `>= 5`, `t` odd,
  `2^(2*d-6) <= t^2` (worker `sw-x4q.5.10.5`);
* the even tower `m = t^2 + 4^(beta-1) + 1` with `beta` even `>= 4` and `t` even `>= 2`
  (lead `sw-x4q.5.10`; `beta = 4` gives `m = t^2+65`, `beta = 6` gives `m = t^2+1025`).
  The `beta = 2` member is deliberately EXCLUDED: it is the previously known `m = t^2+5`
  family and gets no novelty claim here.

`H1` is the unconditional H2 conclusion on the union of these four new components and is
proved in-file by `H1_proof`.  `H2` is the residual target with precisely those new cases
removed, so it is strictly weaker than the original target and is not the current seven-family
`H2Residual` of `proofs/oeis-a300360.R1.H2.lean`.  The union is contained in that file's
`KnownFamily` predicate; the already-known first three families are deliberately not claimed.

Helper provenance: the family proofs below are copied from
`proofs/oeis-a300360.R1.H2.lean` at SHA256
`bce2c200e7faf9ac78af383d2a735c4b4ccf5b27bc361a1d12cd0730f2104323`
(lines 340-373 and 375-498).  `one_lt_of_two_reps` is the corresponding adaptation of lines
73-110 of that file, with its local set inlined because the reduction lint permits only the
H definitions as declarations.  The seven-family arithmetic was originally worker
`sw-x4q.5.10.3`'s `scratch_a300360_family_r1h2.lean`; the tower was lead `sw-x4q.5.10`'s
`scratch_a300360_tower_r1h2.lean`; the second/third tower cores are worker
`sw-x4q.5.10.4`'s `scratch_a300360_family2_r1h2.lean` and worker `sw-x4q.5.10.5`'s
`scratch_a300360_family3_r1h2.lean` (SHAs recorded below).  No proof is imported from the
canonical file, so this reduction has no sorry dependency.
-/

namespace OMA.R_oeis_a300360_R1_H2_R1

open OMA.S_oeis_a300360

/-- **Proved bridge.**  Two distinct quadruples satisfying `P n` force `1 < a n`.
The set of quadruples is inlined (rather than declared) to satisfy the reduction lint. -/
lemma one_lt_of_two_reps (n x y z w x' y' z' w' : ℕ)
    (h : P n x y z w) (h' : P n x' y' z' w')
    (hne : (x, y, z, w) ≠ (x', y', z', w')) : 1 < a n := by
  let R : Set (ℕ × ℕ × ℕ × ℕ) := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hR : R.Finite := by
    have finite := (Set.finite_le_nat n).prod
      ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_le_nat n)))
    apply finite.subset
    rintro ⟨x,y,z,w⟩ ⟨eq,_,_,_⟩
    dsimp only at eq
    change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
    have bound (a : ℕ) (ha : a^2 ≤ n^2) : a ≤ n := by nlinarith
    exact ⟨bound _ (by omega), bound _ (by omega), bound _ (by omega), bound _ (by omega)⟩
  have hsub : ({(x, y, z, w), (x', y', z', w')} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆ R := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact h
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact h'
  have hcard := Set.ncard_le_ncard hsub hR
  rw [Set.ncard_pair (by simpa using hne)] at hcard
  have ha : a n = R.ncard := rfl
  rw [ha]
  exact hcard

/-- The new-family membership component: unconditional H2 on the four new families. -/
def H1 : Prop := ∀ m : ℕ, ((∃ s : ℕ, 5 ≤ s ∧ m = 2*s^2 + 2*s + 9) ∨
    (∃ β t : ℕ, 4 ≤ β ∧ Even β ∧ Even t ∧ 2 ≤ t ∧ m = t^2 + 4^(β-1) + 1) ∨
    (∃ d s : ℕ, 3 ≤ d ∧ Odd d ∧ 2^(d-2) < s ∧ m = 2*s^2+2*s+1+2^(2*d-3)) ∨
    (∃ d t : ℕ, 5 ≤ d ∧ Odd d ∧ Odd t ∧ 2^(2*d-6) ≤ t^2 ∧ m = t^2 + 2^(2*d-6)+4)) → 1 < a (2*m)

/-- The target with precisely the four genuinely new families removed. -/
def H2 : Prop := ∀ m : ℕ, Odd m → m ∉ ({1,3,5,7,11,15,19,23} : Finset ℕ) →
  ¬ ((∃ s : ℕ, 5 ≤ s ∧ m = 2*s^2 + 2*s + 9) ∨
    (∃ β t : ℕ, 4 ≤ β ∧ Even β ∧ Even t ∧ 2 ≤ t ∧ m = t^2 + 4^(β-1) + 1) ∨
    (∃ d s : ℕ, 3 ≤ d ∧ Odd d ∧ 2^(d-2) < s ∧ m = 2*s^2+2*s+1+2^(2*d-3)) ∨
    (∃ d t : ℕ, 5 ≤ d ∧ Odd d ∧ Odd t ∧ 2^(2*d-6) ≤ t^2 ∧ m = t^2 + 2^(2*d-6)+4)) → 1 < a (2*m)

theorem seed_seven_identities (s : ℕ) (hs : 2 ≤ s) :
    (4*s+2)^2 + (4*s^2+4*s+16)^2 + 64 = (2*(2*s^2+2*s+9))^2 ∧
    (16*s+8)^2 + (4*s^2+4*s-14)^2 + 64 = (2*(2*s^2+2*s+9))^2 := by
  have h14 : 14 ≤ 4*s^2+4*s := by nlinarith
  constructor
  · ring
  · zify [h14]
    ring

/-- Unconditional H2 on `m = 2s²+2s+9`, `s ≥ 5` (always odd). -/
theorem family_seven_H2 (s : ℕ) (hs : 5 ≤ s) : 1 < a (2*(2*s^2+2*s+9)) := by
  obtain ⟨h1, h2⟩ := seed_seven_identities s (by omega)
  have hzw1 : 4*s+2 ≤ 4*s^2+4*s+16 := by nlinarith
  have hzw2 : 16*s+8 ≤ 4*s^2+4*s-14 := by
    have h : 16*s+8+14 ≤ 4*s^2+4*s := by nlinarith
    omega
  have hcert1 : P (2*(2*s^2+2*s+9)) 8 0 (4*s+2) (4*s^2+4*s+16) := by
    refine ⟨?_, hzw1, Or.inl ⟨3, by norm_num⟩, 1, by norm_num⟩
    nlinarith [h1]
  have hcert2 : P (2*(2*s^2+2*s+9)) 8 0 (16*s+8) (4*s^2+4*s-14) := by
    refine ⟨?_, hzw2, Or.inl ⟨3, by norm_num⟩, 1, by norm_num⟩
    have h14 : 14 ≤ 4*s^2+4*s := by nlinarith
    have h2' := h2
    zify [h14] at h2'
    zify [h14]
    nlinarith [h2']
  exact one_lt_of_two_reps _ _ _ _ _ _ _ _ _ hcert1 hcert2 (by
    intro hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨-, -, hz, -⟩ := hc
    omega)

/-! Arithmetic core of the tower: with `m = t²+P²+1` and `16P²` the seed square,
`(2(t²+P²-1))² + (4t)²` and `(2(t²+1-P²))² + (4Pt)²` both equal `(2m)² - 16P²`. -/

theorem tower_ident_one (t P : ℕ) (h1 : 1 ≤ t^2 + P^2) :
    (2*(t^2+P^2-1))^2 + (4*t)^2 + 16*P^2 = (2*(t^2+P^2+1))^2 := by
  zify [h1]
  ring

theorem tower_ident_two_le (t P : ℕ) (h : P^2 ≤ t^2+1) :
    (2*(t^2+1-P^2))^2 + (4*P*t)^2 + 16*P^2 = (2*(t^2+P^2+1))^2 := by
  zify [h]
  ring

theorem tower_ident_two_ge (t P : ℕ) (h : t^2+1 ≤ P^2) :
    (2*(P^2-(t^2+1)))^2 + (4*P*t)^2 + 16*P^2 = (2*(t^2+P^2+1))^2 := by
  zify [h]
  ring

theorem tower_four_t_le (t P : ℕ) (ht : 2 ≤ t) (hP : 2 ≤ P) :
    4*t ≤ 2*(t^2+P^2-1) := by
  have h1 : 1 ≤ t^2 + P^2 := by nlinarith
  zify [h1]
  have ht' : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  have hP' : (2 : ℤ) ≤ (P : ℤ) := by exact_mod_cast hP
  nlinarith [sq_nonneg ((t : ℤ) - 1), sq_nonneg ((P : ℤ) - 1)]

theorem tower_sq_min_max (a b : ℕ) : (min a b)^2 + (max a b)^2 = a^2 + b^2 := by
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h]
    ring

theorem tower_pairs_ne_le (t P : ℕ) (ht : Even t) (ht2 : 2 ≤ t) (hP : Even P) (hP2 : 2 ≤ P)
    (h : P^2 ≤ t^2+1) :
    4*t ≠ min (4*P*t) (2*(t^2+1-P^2)) := by
  by_cases hlt : 4*P*t ≤ 2*(t^2+1-P^2)
  · rw [min_eq_left hlt]
    intro heq
    have h1 : t = P*t := by
      have h4 : 4*t = 4*(P*t) := by calc 4*t = 4*P*t := heq
                                        _ = 4*(P*t) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) h4
    have h2 : t*1 = t*P := by calc t*1 = t := by ring
                                _ = P*t := h1
                                _ = t*P := by ring
    have h3 : 1 = P := Nat.eq_of_mul_eq_mul_left (by omega) h2
    omega
  · rw [min_eq_right (by omega)]
    intro heq
    have h' : 2*t + P^2 = t^2 + 1 := by omega
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := hP
    ring_nf at h'
    omega

theorem tower_pairs_ne_ge (t P : ℕ) (ht : Even t) (ht2 : 2 ≤ t) (hP : Even P) (hP2 : 2 ≤ P)
    (h : t^2+1 ≤ P^2) :
    4*t ≠ min (4*P*t) (2*(P^2-(t^2+1))) := by
  by_cases hlt : 4*P*t ≤ 2*(P^2-(t^2+1))
  · rw [min_eq_left hlt]
    intro heq
    have h1 : t = P*t := by
      have h4 : 4*t = 4*(P*t) := by calc 4*t = 4*P*t := heq
                                        _ = 4*(P*t) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) h4
    have h2 : t*1 = t*P := by calc t*1 = t := by ring
                                _ = P*t := h1
                                _ = t*P := by ring
    have h3 : 1 = P := Nat.eq_of_mul_eq_mul_left (by omega) h2
    omega
  · rw [min_eq_right (by omega)]
    intro heq
    have h' : 2*t + t^2 + 1 = P^2 := by omega
    obtain ⟨a, rfl⟩ := ht
    obtain ⟨b, rfl⟩ := hP
    ring_nf at h'
    omega

/-- Unconditional H2 on the tower `m = t² + 4^(β-1) + 1`, `β` even `≥ 2`, `t` even `≥ 2`.
(`β = 2`: `m = t²+5`; `β = 4`: `m = t²+65`; `β = 6`: `m = t²+1025`; ….) -/
theorem family_tower_H2 (β t : ℕ) (hβ : 2 ≤ β) (hβe : Even β) (hte : Even t) (ht2 : 2 ≤ t) :
    1 < a (2*(t^2 + 4^(β-1) + 1)) := by
  obtain ⟨k, hk⟩ := hβe
  set p := 2^(β-1) with hPdef
  have hP2 : 2 ≤ p := by
    rw [hPdef]
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(β-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPe : Even p := by
    rw [hPdef]
    obtain ⟨j, hj⟩ : ∃ j, β - 1 = j + 1 := ⟨β - 2, by omega⟩
    rw [hj, pow_succ]
    exact ⟨2^j, by ring⟩
  have hPQ : 4^(β-1) = p^2 := by
    have h4 : (4:ℕ) = 2^2 := by norm_num
    rw [h4, ← pow_mul, hPdef, ← pow_mul]
    congr 1
    omega
  have hx : 2^(β+1) = 4*p := by
    rw [show β+1 = (β-1)+2 by omega, pow_add, hPdef]
    ring
  have hseed : (2^(β+1) : ℕ) + 63*0 = 2^(2*k+1) := by
    rw [hk, show k + k + 1 = 2*k+1 by omega]
    norm_num
  have h1 : 1 ≤ t^2 + p^2 := by nlinarith
  have hcert1 : P (2*(t^2 + 4^(β-1) + 1)) (2^(β+1)) 0 (4*t) (2*(t^2+p^2-1)) := by
    refine ⟨?_, tower_four_t_le t p ht2 hP2, Or.inl ⟨β+1, rfl⟩, ⟨k, hseed⟩⟩
    rw [hPQ, hx]
    nlinarith [tower_ident_one t p h1]
  by_cases hcase : p^2 ≤ t^2 + 1
  · have hcert2 : P (2*(t^2 + 4^(β-1) + 1)) (2^(β+1)) 0
        (min (4*p*t) (2*(t^2+1-p^2))) (max (4*p*t) (2*(t^2+1-p^2))) := by
      refine ⟨?_, min_le_max, Or.inl ⟨β+1, rfl⟩, ⟨k, hseed⟩⟩
      rw [hPQ, hx]
      nlinarith [tower_ident_two_le t p hcase, tower_sq_min_max (4*p*t) (2*(t^2+1-p^2))]
    exact one_lt_of_two_reps _ _ _ _ _ _ _ _ _ hcert1 hcert2 (by
      intro hc
      simp only [Prod.mk.injEq] at hc
      obtain ⟨-, -, hz, -⟩ := hc
      exact tower_pairs_ne_le t p hte ht2 hPe hP2 hcase hz)
  · have hcase2 : t^2 + 1 ≤ p^2 := by omega
    have hcert2 : P (2*(t^2 + 4^(β-1) + 1)) (2^(β+1)) 0
        (min (4*p*t) (2*(p^2-(t^2+1)))) (max (4*p*t) (2*(p^2-(t^2+1)))) := by
      refine ⟨?_, min_le_max, Or.inl ⟨β+1, rfl⟩, ⟨k, hseed⟩⟩
      rw [hPQ, hx]
      nlinarith [tower_ident_two_ge t p hcase2, tower_sq_min_max (4*p*t) (2*(p^2-(t^2+1)))]
    exact one_lt_of_two_reps _ _ _ _ _ _ _ _ _ hcert1 hcert2 (by
      intro hc
      simp only [Prod.mk.injEq] at hc
      obtain ⟨-, -, hz, -⟩ := hc
      exact tower_pairs_ne_ge t p hte ht2 hPe hP2 hcase2 hz)

/-! ### Second and third towers (workers `sw-x4q.5.10.4` / `sw-x4q.5.10.5`)

Merged from `scratch_a300360_family2_r1h2.lean` (SHA256 `cfe491e525c38607959754f527ab59d0c2e8098af8dfbd9156d7dc60c30639d6`) and
`scratch_a300360_family3_r1h2.lean` (SHA256 `3227b7eac89c5b42a370cf611e8e6d0db3ff3a38fe0630aba2f9bfdd7aadb23e`). -/

namespace A300360Fam2

/-- The first representation.
`(2^d)² + (2(2s+1))² + (4s²+4s+2^(2d-2))² = (2(2s²+2s+1+2^(2d-3)))²`. -/
theorem fam2_ident_one (d s : ℕ) (hd : 3 ≤ d) :
    (2 ^ d) ^ 2 + (4 * s + 2) ^ 2 + (4 * s ^ 2 + 4 * s + 2 ^ (2 * d - 2)) ^ 2
      = (2 * (2 * s ^ 2 + 2 * s + 1 + 2 ^ (2 * d - 3))) ^ 2 := by
  -- `2^(2d-2) = 2 · 2^(2d-3)` and `(2^d)² = 8 · 2^(2d-3)`.
  have hC : 2 ^ (2 * d - 2) = 2 * 2 ^ (2 * d - 3) := by
    rw [show 2 * d - 2 = (2 * d - 3) + 1 by omega, pow_succ]
    ring
  have hX : (2 ^ d) ^ 2 = 8 * 2 ^ (2 * d - 3) := by
    rw [← pow_mul, show d * 2 = (2 * d - 3) + 3 by omega, pow_add,
      show (2 : ℕ) ^ 3 = 8 by norm_num]
    ring
  rw [hX, hC]
  ring

/-- The bound `2^(2d-2) ≤ 4s²` that makes the truncated subtraction exact, from `2^(d-2) < s`. -/
theorem fam2_pow_le (d s : ℕ) (hd : 3 ≤ d) (hs : 2 ^ (d - 2) < s) :
    2 ^ (2 * d - 2) ≤ 4 * s ^ 2 := by
  have hA : 2 ^ (2 * d - 2) = 4 * (2 ^ (d - 2)) ^ 2 := by
    rw [show 2 * d - 2 = (2 * d - 4) + 2 by omega, pow_add,
      show 2 * d - 4 = (d - 2) * 2 by omega, ← pow_mul,
      show (2 : ℕ) ^ 2 = 4 by norm_num]
    ring
  rw [hA]
  have h2 : (2 ^ (d - 2)) ^ 2 ≤ s ^ 2 := by
    have h := Nat.mul_le_mul (le_of_lt hs) (le_of_lt hs)
    simpa [pow_two] using h
  exact Nat.mul_le_mul_left 4 h2

/-- Strict form `2^(2d-2) < 4s²`, from `2^(d-2) < s` (both sides divided by `4`). -/
theorem fam2_pow_lt (d s : ℕ) (hd : 3 ≤ d) (hs : 2 ^ (d - 2) < s) :
    2 ^ (2 * d - 2) < 4 * s ^ 2 := by
  have hA : 2 ^ (2 * d - 2) = 4 * (2 ^ (d - 2)) ^ 2 := by
    rw [show 2 * d - 2 = (2 * d - 4) + 2 by omega, pow_add,
      show 2 * d - 4 = (d - 2) * 2 by omega, ← pow_mul,
      show (2 : ℕ) ^ 2 = 4 by norm_num]
    ring
  rw [hA]
  have h2 : (2 ^ (d - 2)) ^ 2 < s ^ 2 := by
    have h1 : 2 ^ (d - 2) * 2 ^ (d - 2) < s * 2 ^ (d - 2) :=
      Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos (d - 2))
    have h2' : s * 2 ^ (d - 2) ≤ s * s := Nat.mul_le_mul_left s (le_of_lt hs)
    have h := lt_of_lt_of_le h1 h2'
    simpa [pow_two] using h
  exact Nat.mul_lt_mul_of_pos_left h2 (by norm_num)

/-- Second representation.
`(2^d)² + (2^d(2s+1))² + (4s²+4s+2-2^(2d-2))² = (2(2s²+2s+1+2^(2d-3)))²`. -/
theorem fam2_ident_two (d s : ℕ) (hd : 3 ≤ d) (hs : 2 ^ (d - 2) < s) :
    (2 ^ d) ^ 2 + (2 ^ d * (2 * s + 1)) ^ 2
        + (4 * s ^ 2 + 4 * s + 2 - 2 ^ (2 * d - 2)) ^ 2
      = (2 * (2 * s ^ 2 + 2 * s + 1 + 2 ^ (2 * d - 3))) ^ 2 := by
  have hC : 2 ^ (2 * d - 2) = 2 * 2 ^ (2 * d - 3) := by
    rw [show 2 * d - 2 = (2 * d - 3) + 1 by omega, pow_succ]
    ring
  have hX : (2 ^ d) ^ 2 = 8 * 2 ^ (2 * d - 3) := by
    rw [← pow_mul, show d * 2 = (2 * d - 3) + 3 by omega, pow_add,
      show (2 : ℕ) ^ 3 = 8 by norm_num]
    ring
  have hle : 2 ^ (2 * d - 2) ≤ 4 * s ^ 2 := fam2_pow_le d s hd hs
  -- bound in the rewritten shape, for the truncated subtraction
  have hle' : 2 * 2 ^ (2 * d - 3) ≤ 4 * s ^ 2 + 4 * s + 2 := by
    rw [← hC]
    omega
  rw [mul_pow, hX, hC]
  zify [hle']
  ring

/-- The first `z` entry is at most the first `w` entry: `4s+2 ≤ 4s²+4s+2^(2d-2)`.

NOTE: without a hypothesis this is false (`d = s = 0` gives `2 ≤ 1`), so the context
hypothesis `hd : 3 ≤ d` of the family is required; then `2^(2d-2) ≥ 16`. -/
theorem fam2_z1_le (d s : ℕ) (hd : 3 ≤ d) :
    4 * s + 2 ≤ 4 * s ^ 2 + 4 * s + 2 ^ (2 * d - 2) := by
  have h16 : (16 : ℕ) ≤ 2 ^ (2 * d - 2) := by
    rw [show 2 * d - 2 = (2 * d - 6) + 4 by omega, pow_add]
    nlinarith [Nat.two_pow_pos (2 * d - 6)]
  nlinarith

/-- The two representations have distinct first coordinates. -/
theorem fam2_distinct (d s : ℕ) (hd : 3 ≤ d) (hs : 2 ^ (d - 2) < s) :
    4 * s + 2 ≠ min (2 ^ d * (2 * s + 1)) (4 * s ^ 2 + 4 * s + 2 - 2 ^ (2 * d - 2)) := by
  have hd8 : 8 ≤ 2 ^ d := by
    rw [show d = (d - 3) + 3 by omega, pow_add]
    have h0 : 0 < 2 ^ (d - 3) := Nat.two_pow_pos (d - 3)
    have h3 : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [h3]
    nlinarith
  have hz1 : 4 * s + 2 < 2 ^ d * (2 * s + 1) := by
    have hmono : 8 * (2 * s + 1) ≤ 2 ^ d * (2 * s + 1) := Nat.mul_le_mul_right _ hd8
    nlinarith
  have hlt : 2 ^ (2 * d - 2) < 4 * s ^ 2 := fam2_pow_lt d s hd hs
  have hle1 : 2 ^ (2 * d - 2) ≤ 4 * s ^ 2 - 1 := by
    have hpos : 0 < 2 ^ (2 * d - 2) := Nat.two_pow_pos (2 * d - 2)
    omega
  have hz2 : 4 * s + 2 < 4 * s ^ 2 + 4 * s + 2 - 2 ^ (2 * d - 2) := by omega
  intro heq
  rcases le_total (2 ^ d * (2 * s + 1)) (4 * s ^ 2 + 4 * s + 2 - 2 ^ (2 * d - 2)) with h | h
  · rw [min_eq_left h] at heq
    exact absurd heq (ne_of_lt hz1)
  · rw [min_eq_right h] at heq
    exact absurd heq (ne_of_lt hz2)

end A300360Fam2

namespace A300360Fam3

/-- `2^(2d-5) = 2 * 2^(2d-6)` (the only power identity used by the family). -/
lemma fam3_pow_succ (d : ℕ) (hd : 5 ≤ d) : 2^(2*d-5) = 2 * 2^(2*d-6) := by
  rw [show 2*d-5 = (2*d-6)+1 by omega, pow_succ]
  ring

/-- `8 ≤ 2^(2d-5)` for `d ≥ 5`, so the truncated subtraction in `w1` is exact. -/
lemma fam3_eight_le (d : ℕ) (hd : 5 ≤ d) : 8 ≤ 2^(2*d-5) := by
  calc 8 = 2^3 := by norm_num
    _ ≤ 2^(2*d-5) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma fam3_sixteen_le (d : ℕ) (hd : 5 ≤ d) : 16 ≤ 2^(2*d-5) := by
  calc 16 = 2^4 := by norm_num
    _ ≤ 2^(2*d-5) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma fam3_sq_d (d : ℕ) (hd : 5 ≤ d) :
    ((2:ℤ)^d)^2 = 64 * (2:ℤ)^(2*d-6) := by
  rw [← pow_mul, show d*2 = 6 + (2*d-6) by omega, pow_add]
  norm_num

lemma fam3_sq_d_sub1 (d : ℕ) (hd : 5 ≤ d) :
    ((2:ℤ)^(d-1))^2 = 16 * (2:ℤ)^(2*d-6) := by
  rw [← pow_mul, show (d-1)*2 = 4 + (2*d-6) by omega, pow_add]
  norm_num

/-- **Identity one.**  `X^2 + z1^2 + w1^2 = (2m)^2`. -/
theorem fam3_ident_one (d t : ℕ) (hd : 5 ≤ d) :
    (2^d)^2 + (8*t)^2 + (2*t^2 + 2^(2*d-5) - 8)^2
      = (2*(t^2 + 2^(2*d-6)+4))^2 := by
  have hle := fam3_eight_le d hd
  have hp := fam3_pow_succ d hd
  have hp' : (2:ℤ)^(2*d-5) = 2 * (2:ℤ)^(2*d-6) := by
    have h := hp
    zify at h ⊢
    exact h
  have hle' : 8 ≤ 2*t^2 + 2^(2*d-5) := by omega
  zify [hle']
  rw [hp', fam3_sq_d d hd]
  ring

/-- **Identity two.**  `X^2 + z2^2 + w2^2 = (2m)^2`, with `w2` exact under
`2^(2d-6) ≤ t^2`. -/
theorem fam3_ident_two (d t : ℕ) (hd : 5 ≤ d) (ht : 2^(2*d-6) ≤ t^2) :
    (2^d)^2 + (2^(d-1)*t)^2 + (2*t^2 + 8 - 2^(2*d-5))^2
      = (2*(t^2 + 2^(2*d-6)+4))^2 := by
  have hp := fam3_pow_succ d hd
  have hle : 2^(2*d-5) ≤ 2*t^2 + 8 := by
    rw [hp]; nlinarith
  have hp' : (2:ℤ)^(2*d-5) = 2 * (2:ℤ)^(2*d-6) := by
    have h := hp
    zify at h ⊢
    exact h
  zify [hle]
  rw [hp', mul_pow, fam3_sq_d d hd, fam3_sq_d_sub1 d hd]
  ring

/-- **Ordering of representation one.**  `z1 ≤ w1`. -/
theorem fam3_z1_le (d t : ℕ) (hd : 5 ≤ d) :
    8*t ≤ 2*t^2 + 2^(2*d-5) - 8 := by
  have h16 := fam3_sixteen_le d hd
  have hsq : 8*t ≤ 2*t^2 + 8 := by
    zify
    nlinarith [sq_nonneg ((t:ℤ)-2)]
  omega

/-- **Distinctness.**  For odd `d` and odd `t` the two representations of
`4m^2 - X^2` are genuinely different: `8t` is neither `z2` nor `w2`. -/
theorem fam3_distinct (d t : ℕ) (hd : 5 ≤ d) (hdo : Odd d) (hto : Odd t)
    (ht : 2^(2*d-6) ≤ t^2) :
    8*t ≠ min (2^(d-1)*t) (2*t^2 + 8 - 2^(2*d-5)) := by
  intro h
  have hp := fam3_pow_succ d hd
  have hw2 : 2^(2*d-5) ≤ 2*t^2 + 8 := by
    rw [hp]; nlinarith
  have ht16 : 16 ≤ 2^(d-1) := by
    calc 16 = 2^4 := by norm_num
      _ ≤ 2^(d-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htpos : 0 < t := by
    obtain ⟨k, hk⟩ := hto
    omega
  have hlt : 8*t < 2^(d-1)*t := by
    have h1 : 8*t < 16*t := by nlinarith
    have h2 : 16*t ≤ 2^(d-1)*t := Nat.mul_le_mul_right t ht16
    omega
  rcases Nat.le_total (2^(d-1)*t) (2*t^2 + 8 - 2^(2*d-5)) with hcase | hcase
  · rw [Nat.min_eq_left hcase] at h
    omega
  · rw [Nat.min_eq_right hcase] at h
    -- h : 8*t = 2*t^2 + 8 - 2^(2*d-5), exact by `hw2`
    have hint : (8:ℤ)*(t:ℤ) = 2*(t:ℤ)^2 + 8 - (2:ℤ)^(2*d-5) := by
      have h' := h
      zify [hw2] at h'
      exact h'
    have hp' : (2:ℤ)^(2*d-5) = 2 * (2:ℤ)^(2*d-6) := by
      have hh := hp
      zify at hh ⊢
      exact hh
    have hp2 : (2:ℤ)^(2*d-6) = (2:ℤ)^(d-3) * (2:ℤ)^(d-3) := by
      rw [show 2*d-6 = (d-3)+(d-3) by omega, pow_add]
    have hsq : ((t:ℤ) - 2)^2 = ((2:ℤ)^(d-3))^2 := by
      nlinarith [hint, hp', hp2]
    have hpos : (0:ℤ) < (2:ℤ)^(d-3) := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · -- t = 2 + 2^(d-3), which is even
      have ht_eq : t = 2 + 2^(d-3) := by
        have hcast : (t:ℤ) = ((2 + 2^(d-3) : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast hcast
      obtain ⟨k, hk⟩ := hto
      have hd3 : 2^(d-3) = 2 * 2^(d-4) := by
        rw [show d-3 = (d-4)+1 by omega, pow_succ]
        ring
      omega
    · -- t = 2 - 2^(d-3) ≤ 0, impossible
      have : (t:ℤ) = 2 - (2:ℤ)^(d-3) := by linarith
      have : (2:ℤ)^(d-3) ≥ 4 := by
        calc (4:ℤ) = 2^2 := by norm_num
          _ ≤ 2^(d-3) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ d-3)
      omega

end A300360Fam3

/-- Second tower wrapper: exact P/admissible-seed bridge. -/
theorem family_two_tower_H2 (d s : ℕ) (hd : 3 ≤ d) (hdo : Odd d) (hs : 2^(d-2) < s) :
    1 < a (2*(2*s^2+2*s+1+2^(2*d-3))) := by
  obtain ⟨k, hk⟩ := hdo
  have hseed : (2^d : ℕ) + 63*0 = 2^(2*k+1) := by rw [hk]; norm_num
  have hcert1 : P (2*(2*s^2+2*s+1+2^(2*d-3))) (2^d) 0 (4*s+2)
      (4*s^2+4*s+2^(2*d-2)) := by
    refine ⟨?_, A300360Fam2.fam2_z1_le d s hd, Or.inl ⟨d, rfl⟩, ⟨k, hseed⟩⟩
    nlinarith [A300360Fam2.fam2_ident_one d s hd]
  have hcert2 : P (2*(2*s^2+2*s+1+2^(2*d-3))) (2^d) 0
      (min (2^d*(2*s+1)) (4*s^2+4*s+2-2^(2*d-2)))
      (max (2^d*(2*s+1)) (4*s^2+4*s+2-2^(2*d-2))) := by
    refine ⟨?_, min_le_max, Or.inl ⟨d, rfl⟩, ⟨k, hseed⟩⟩
    nlinarith [A300360Fam2.fam2_ident_two d s hd hs,
      tower_sq_min_max (2^d*(2*s+1)) (4*s^2+4*s+2-2^(2*d-2))]
  exact one_lt_of_two_reps _ _ _ _ _ _ _ _ _ hcert1 hcert2 (by
    intro hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨-, -, hz, -⟩ := hc
    exact A300360Fam2.fam2_distinct d s hd hs hz)

/-- Third tower wrapper: exact P/admissible-seed bridge. -/
theorem family_three_tower_H2 (d t : ℕ) (hd : 5 ≤ d) (hdo : Odd d) (hto : Odd t)
    (ht : 2^(2*d-6) ≤ t^2) : 1 < a (2*(t^2 + 2^(2*d-6)+4)) := by
  have hdo_copy := hdo
  obtain ⟨k, hk⟩ := hdo
  have hseed : (2^d : ℕ) + 63*0 = 2^(2*k+1) := by rw [hk]; norm_num
  have hcert1 : P (2*(t^2 + 2^(2*d-6)+4)) (2^d) 0 (8*t) (2*t^2+2^(2*d-5)-8) := by
    refine ⟨?_, A300360Fam3.fam3_z1_le d t hd, Or.inl ⟨d, rfl⟩, ⟨k, hseed⟩⟩
    nlinarith [A300360Fam3.fam3_ident_one d t hd]
  have hcert2 : P (2*(t^2 + 2^(2*d-6)+4)) (2^d) 0
      (min (2^(d-1)*t) (2*t^2+8-2^(2*d-5))) (max (2^(d-1)*t) (2*t^2+8-2^(2*d-5))) := by
    refine ⟨?_, min_le_max, Or.inl ⟨d, rfl⟩, ⟨k, hseed⟩⟩
    nlinarith [A300360Fam3.fam3_ident_two d t hd ht,
      tower_sq_min_max (2^(d-1)*t) (2*t^2+8-2^(2*d-5))]
  exact one_lt_of_two_reps _ _ _ _ _ _ _ _ _ hcert1 hcert2 (by
    intro hc
    simp only [Prod.mk.injEq] at hc
    obtain ⟨-, -, hz, -⟩ := hc
    exact A300360Fam3.fam3_distinct d t hd hdo_copy hto ht hz)


/-- The new-family component is proved outright; in particular it is not an assumption
smuggling the target.  Only the strictly weaker residual `H2` remains open. -/
theorem H1_proof : H1 := by
  intro m hm
  rcases hm with ⟨s, hs, rfl⟩ | ⟨β, t, hβ, hβe, hte, ht2, rfl⟩
    | ⟨d, s, hd, hdo, hs, rfl⟩ | ⟨d, t, hd, hdo, hto, ht, rfl⟩
  · exact family_seven_H2 s hs
  · exact family_tower_H2 β t (by omega) hβe hte ht2
  · exact family_two_tower_H2 d s hd hdo hs
  · exact family_three_tower_H2 d t hd hdo hto ht

theorem main : H1 → H2 → OMA.R_oeis_a300360_R1.H2 := by
  intro hnew hres m ho hex
  by_cases h : ((∃ s : ℕ, 5 ≤ s ∧ m = 2*s^2 + 2*s + 9) ∨
    (∃ β t : ℕ, 4 ≤ β ∧ Even β ∧ Even t ∧ 2 ≤ t ∧ m = t^2 + 4^(β-1) + 1) ∨
    (∃ d s : ℕ, 3 ≤ d ∧ Odd d ∧ 2^(d-2) < s ∧ m = 2*s^2+2*s+1+2^(2*d-3)) ∨
    (∃ d t : ℕ, 5 ≤ d ∧ Odd d ∧ Odd t ∧ 2^(2*d-6) ≤ t^2 ∧ m = t^2 + 2^(2*d-6)+4))
  · exact hnew m h
  · exact hres m ho hex h

end OMA.R_oeis_a300360_R1_H2_R1
