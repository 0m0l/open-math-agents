-- Credit: @MBimrose
-- Header citation: `reductions/oeis-a216468.R1.lean` (lefttosolve main). The lemmas `start_ge`, `obstruction`, and `product_dvd` are copied from it, and `forward_form` adapts its stepsize argument.
-- This file's new contribution is the 210-divisibility refinement and the witness-equivalence refinement.
import OMAStatements.S_oeis_a216468

namespace OMA.R_oeis_a216468_R2
open OMA.S_oeis_a216468

noncomputable section

/-! ## Exact 210-step refinement

If a seven-term prime progression has common difference `d`, then `210 ∣ d`
unless it is the exceptional progression with first term `7`.  In the first
case write `d = 210*s`; in the second case `p % 180 = 7` forces `d = 30*(p/180)`.
The two hypotheses below are therefore the exact finite census and exact tail
with a strictly smaller witness search. -/

private lemma start_ge {k p d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (terms : ∀ i < k, (p + i*d).Prime) : k ≤ p := by
  by_contra! lt
  have hp : p.Prime := by simpa using terms 0 hk
  have div : p ∣ p + p*d := dvd_add dvd_rfl (dvd_mul_right _ _)
  have eq := ((terms p lt).eq_one_or_self_of_dvd _ div).resolve_left hp.ne_one
  have := Nat.mul_pos hp.pos hd
  omega

/-- A prime `q ≤ k` either divides the step or is the first term (which then equals `k`). -/
private lemma obstruction {k p d q : ℕ} (hd : 0 < d) (hq : q.Prime)
    (small : q ≤ k) (terms : ∀ i < k, (p + i*d).Prime) :
    q ∣ d ∨ (q = k ∧ p = k) := by
  by_cases divides : q ∣ d
  · exact Or.inl divides
  right
  let : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := -(p : ZMod q) / d
  have unit : (d : ZMod q) ≠ 0 := fun h => divides ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have div : q ∣ p + z.val*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    simp [z, div_mul_cancel₀ _ unit]
  have eq := ((terms z.val (z.val_lt.trans_le small)).eq_one_or_self_of_dvd _ div).resolve_left hq.ne_one
  have := start_ge (hq.pos.trans_le small) hd terms
  omega

/-- The primorial of `m` divides `d` if every prime `q ≤ m` does. -/
private lemma product_dvd {m d : ℕ} (hd : 0 < d)
    (factors : ∀ q ≤ m, q.Prime → q ∣ d) : primorial m ∣ d := by
  rw [primorial_eq_prod_primesLE]
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_) (Nat.prod_primeFactors_dvd d)
  intro q hq
  obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hq
  exact Nat.mem_primeFactors.mpr ⟨prime, factors q le prime, hd.ne'⟩

/-- Forward form of the seven-term prime AP: `a, a+d, …, a+6d` with `a = p - 6d`. -/
private lemma forward_form {p d : ℕ} (hp : p.Prime)
    (h : ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime) :
    6*d ≤ p ∧ ∀ i < 7, ((p - 6*d) + i*d).Prime := by
  have bound : 6*d ≤ p := by
    have := (h 6 (by decide)).pos
    omega
  refine ⟨bound, ?_⟩
  intro i hi
  have : i*d ≤ 6*d := Nat.mul_le_mul_right d (by omega)
  by_cases endpt : i = 6
  · subst i
    simpa [Nat.sub_add_cancel bound] using hp
  have hit := h (6-i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Nat.sub_mul] at hit
  convert hit using 1 <;> omega

/-- **Structural step.** A prime top `p` with six prime predecessors has step divisible by
`30`, and either the step is divisible by `210` or the progression starts at `7`
(`p = 6d + 7`).  This is independent of R1's private `stepsize`. -/
theorem step210 {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime) :
    30 ∣ d ∧ (210 ∣ d ∨ p = 6*d + 7) := by
  obtain ⟨bound, fwd⟩ := forward_form hp h
  have h30 : 30 ∣ d := by
    have eq : primorial 6 = 30 := by decide
    rw [← eq]
    apply product_dvd hd
    intro q hq prime
    exact (obstruction hd prime (by omega : q ≤ 7) fwd).resolve_right (by omega)
  refine ⟨h30, ?_⟩
  by_cases h7 : 7 ∣ d
  · left
    have : Nat.lcm 30 7 ∣ d := Nat.lcm_dvd h30 h7
    simpa [show Nat.lcm 30 7 = 210 by decide] using this
  · right
    have hobs := obstruction hd (by norm_num : Nat.Prime 7) (by omega : 7 ≤ 7) fwd
    rcases hobs with h7d | ⟨_, ha⟩
    · exact absurd h7d h7
    · omega

/-- Corollary: `d = 30*t` always, and the `t` range used by R1 is available. -/
theorem witness30_iff (p : ℕ) (hp : p.Prime) :
    (∃ d : ℕ, 0 < d ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime) ↔
      (∃ t ∈ Finset.Icc 1 (p/180), ∀ i ∈ Finset.Icc 1 6, (p - i*(30*t)).Prime) := by
  constructor
  · rintro ⟨d, hd, hP⟩
    obtain ⟨h30, _⟩ := step210 hp hd hP
    obtain ⟨t, rfl⟩ := h30
    refine ⟨t, ?_, hP⟩
    rw [Finset.mem_Icc]
    constructor
    · omega
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 180)]
      have := (hP 6 (by decide)).pos
      omega
  · rintro ⟨t, ht, hP⟩
    exact ⟨30*t, by have := (Finset.mem_Icc.mp ht).1; omega, hP⟩

/-- `goodExc` is exactly the existential form with `t = p/180` (no extra cases). -/
lemma goodExc_iff_exists (p : ℕ) :
    (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime) ↔ ∃ t ∈ Finset.Icc 1 (p/180),
      p = 180*t + 7 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*t)).Prime := by
  constructor
  · rintro ⟨hmod, hne, hP⟩
    refine ⟨p/180, ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · omega
      · omega
    · omega
    · simpa using hP
  · rintro ⟨t, ht, heq, hP⟩
    have ht_eq : p / 180 = t := by omega
    have ht1 := (Finset.mem_Icc.mp ht).1
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · simpa [ht_eq] using hP

/-! ## 3. Exact membership characterisation -/

lemma good210_witness {p : ℕ} (h : (∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime := by
  rcases h with ⟨s, hs, hP⟩
  refine ⟨210*s, ?_, hP⟩
  have := (Finset.mem_Icc.mp hs).1
  omega

lemma goodExc_witness {p : ℕ} (h : (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime := by
  rcases h with ⟨_, hne, hP⟩
  exact ⟨30*(p/180), by have := Nat.pos_of_ne_zero hne; omega, hP⟩

lemma good_of_witness {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : 0 < d)
    (hP : ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime) :
    (∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime) := by
  obtain ⟨h30, h210 | hexc⟩ := step210 hp hd hP
  · obtain ⟨s, rfl⟩ := h210
    left
    have hb : 6 * (210*s) ≤ p := by
      have := (hP 6 (by decide)).pos
      omega
    refine ⟨s, ?_, hP⟩
    rw [Finset.mem_Icc]
    constructor
    · omega
    · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 1260)]
      omega
  · obtain ⟨t, rfl⟩ := h30
    right
    have hb : 6 * (30*t) ≤ p := by
      have := (hP 6 (by decide)).pos
      omega
    have ht_eq : p / 180 = t := by omega
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · simpa [ht_eq] using hP

/-- **Witness equivalence**: a prime `p` is in the sequence iff it has a `210`-step witness
or the forced exceptional witness. -/
theorem witness_iff_good (p : ℕ) (hp : p.Prime) :
    (∃ d : ℕ, 0 < d ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*d).Prime) ↔
      ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime)) := by
  constructor
  · rintro ⟨d, hd, hP⟩
    exact good_of_witness hp hd hP
  · rintro (h | h)
    · exact good210_witness h
    · exact goodExc_witness h

/-- Exact characterisation of the missing primes with the reduced witness predicates. -/
theorem mem_missing_iff (p : ℕ) :
    p ∈ missing ↔ p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime)) := by
  rw [missing, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hnotin⟩
    refine ⟨hp, ?_⟩
    intro hgood
    exact hnotin ⟨hp, (witness_iff_good p hp).mpr hgood⟩
  · rintro ⟨hp, hne⟩
    refine ⟨hp, ?_⟩
    rintro ⟨_, d, hd, hP⟩
    exact hne ((witness_iff_good p hp).mp ⟨d, hd, hP⟩)

/-- Exact finite census, using the reduced `210`-step witness search. -/
def H1 : Prop :=
  letI : DecidablePred (fun p : ℕ => p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))) := Classical.decPred _
  let exceptional : Finset ℕ := (Finset.range (198702899+1)).filter fun p =>
    p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))
  exceptional.card = 312722 ∧ 198702899 ∈ exceptional

/-- Exact prime-top tail, using the reduced `210`-step witness search. -/
def H2 : Prop := ∀ p : ℕ, 198702899 < p → p.Prime → ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))

/-- The two refined obligations prove the unchanged catalogue target. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216468.main := by
  classical
  intro finiteCheck tail
  letI : DecidablePred (fun p : ℕ => p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))) := Classical.decPred _
  let exceptional : Finset ℕ := (Finset.range (198702899+1)).filter fun p =>
    p.Prime ∧ ¬ ((∃ s ∈ Finset.Icc 1 (p/1260), ∀ i ∈ Finset.Icc 1 6, (p - i*(210*s)).Prime) ∨ (p % 180 = 7 ∧ p / 180 ≠ 0 ∧ ∀ i ∈ Finset.Icc 1 6, (p - i*(30*(p/180))).Prime))
  change exceptional.card = 312722 ∧ 198702899 ∈ exceptional at finiteCheck
  have eq : missing = (exceptional : Set ℕ) := by
    ext p
    rw [mem_missing_iff]
    simp only [exceptional, Finset.mem_filter, Finset.mem_range, Finset.mem_coe]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra! above
      exact h.2 (tail p (by omega) h.1)
    · exact And.right
  rw [eq]
  refine ⟨?_, finiteCheck.2, ?_⟩
  · simpa using finiteCheck.1
  · intro p hp
    have small := Finset.mem_range.mp (Finset.mem_filter.mp (show p ∈ exceptional from hp)).1
    omega

end

end OMA.R_oeis_a216468_R2
