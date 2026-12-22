import OMAStatements.S_mo_466903

-- Problem: Do all polynomials (other than generalized cyclotomic polynomials) have the spaced polynomial property?
-- Upstream: formal-conjectures statements/mo-466903.lean:0 (declaration OMA.S_mo_466903.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/- PART M (session 4): Mann's theorem on vanishing sums of roots of unity, with integer
coefficients, on a Finset of indices, and its class form `mann_class`.
The lemmas from `powers_equal_iff` to `mann_fin` are adapted from the namespace ThreeRays.Roots of
this repository's proofs/oeis-a338124.lean (there: coefficients 1, indices in Fin k).
Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki) -/

namespace OMA.W466903

open Finset Polynomial

/-- a minimal vanishing subsum -/
def MinVanish {ι : Type*} (f : ι → ℂ) (T : Finset ι) : Prop :=
  T.Nonempty ∧ ∑ i ∈ T, f i = 0 ∧ ∀ U ⊆ T, U.Nonempty → ∑ i ∈ U, f i = 0 → U = T

lemma MinVanish.congr {ι : Type*} {f g : ι → ℂ} {T : Finset ι} (h : MinVanish f T)
    (hfg : ∀ i ∈ T, g i = f i) : MinVanish g T := by
  refine ⟨h.1, ?_, fun U hU hne h0 => ?_⟩
  · rw [Finset.sum_congr rfl hfg]
    exact h.2.1
  · refine h.2.2 U hU hne ?_
    rw [← Finset.sum_congr rfl (fun i hi => hfg i (hU hi))]
    exact h0

lemma MinVanish.const_mul {ι : Type*} {f : ι → ℂ} {T : Finset ι} (h : MinVanish f T)
    {a : ℂ} (ha : a ≠ 0) : MinVanish (fun i => a * f i) T := by
  refine ⟨h.1, ?_, fun U hU hne h0 => ?_⟩
  · rw [← Finset.mul_sum, h.2.1, mul_zero]
  · refine h.2.2 U hU hne ?_
    rw [← Finset.mul_sum] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha

theorem exists_minVanish_aux {ι : Type*} (f : ι → ℂ) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n → ∑ i ∈ S, f i = 0 → ∀ i ∈ S,
      ∃ T ⊆ S, i ∈ T ∧ MinVanish f T := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard hS i hi
    have hSc : S ∈ S.powerset.filter (fun U => U.Nonempty ∧ ∑ j ∈ U, f j = 0) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.refl S, ⟨i, hi⟩, hS⟩
    obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
      (S.powerset.filter (fun U => U.Nonempty ∧ ∑ j ∈ U, f j = 0)) Finset.card ⟨S, hSc⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTS, hTne, hT0⟩ := hT
    have hTmin : MinVanish f T := by
      refine ⟨hTne, hT0, fun U hU hUne hU0 => ?_⟩
      have hUc : U ∈ S.powerset.filter (fun U => U.Nonempty ∧ ∑ j ∈ U, f j = 0) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hU.trans hTS, hUne, hU0⟩
      exact Finset.eq_of_subset_of_card_le hU (hmin U hUc)
    by_cases hiT : i ∈ T
    · exact ⟨T, hTS, hiT, hTmin⟩
    · have hdiff : ∑ j ∈ S \ T, f j = 0 := by
        have h := Finset.sum_sdiff hTS (f := f)
        rw [hT0, add_zero, hS] at h
        exact h
      have hlt : (S \ T).card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hTS hTne)
      obtain ⟨T', hT'S, hiT', hT'⟩ :=
        ih _ hlt (S \ T) rfl hdiff i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩)
      exact ⟨T', hT'S.trans Finset.sdiff_subset, hiT', hT'⟩

/-- Every index of a vanishing finite sum lies in a minimal vanishing subsum. -/
theorem exists_minVanish {ι : Type*} (f : ι → ℂ) (S : Finset ι) (hS : ∑ i ∈ S, f i = 0)
    (i : ι) (hi : i ∈ S) : ∃ T ⊆ S, i ∈ T ∧ MinVanish f T :=
  exists_minVanish_aux f _ S rfl hS i hi

/-- If every minimal vanishing subsum lies inside or outside a class, the class sum vanishes. -/
theorem class_sum_zero {ι : Type*} (f : ι → ℂ) (cls : ι → Prop) [DecidablePred cls]
    (S : Finset ι)
    (hcls : ∀ T ⊆ S, MinVanish f T → (∀ u ∈ T, cls u) ∨ (∀ u ∈ T, ¬ cls u)) :
    ∀ (m : ℕ) (T : Finset ι), T.card = m → T ⊆ S → ∑ u ∈ T, f u = 0 →
      ∑ u ∈ T.filter cls, f u = 0 := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T hcard hTS h0
    rcases T.eq_empty_or_nonempty with hT | ⟨i, hi⟩
    · rw [hT, Finset.filter_empty, Finset.sum_empty]
    · obtain ⟨T', hT'T, _, hmin⟩ := exists_minVanish f T h0 i hi
      have hdiff : ∑ j ∈ T \ T', f j = 0 := by
        have h := Finset.sum_sdiff hT'T (f := f)
        rw [hmin.2.1, add_zero, h0] at h
        exact h
      have hlt : (T \ T').card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hT'T hmin.1)
      have h1 := ih _ hlt (T \ T') rfl (Finset.sdiff_subset.trans hTS) hdiff
      have h2 : ∑ u ∈ T'.filter cls, f u = 0 := by
        rcases hcls T' (hT'T.trans hTS) hmin with hall | hnone
        · rw [Finset.filter_true_of_mem hall]
          exact hmin.2.1
        · rw [Finset.filter_false_of_mem hnone, Finset.sum_empty]
      rw [Finset.sum_filter] at h1 h2 ⊢
      rw [← Finset.sum_sdiff hT'T, h1, h2, add_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
lemma powers_equal_iff {p : ℕ} {z : ℂ} (hp : 0 < p) (h : IsPrimitiveRoot z p) (a b : ℕ) :
    z ^ a = z ^ b ↔ a % p = b % p := by
  have red (k : ℕ) : z ^ k = z ^ (k % p) := by
    conv_lhs => rw [← Nat.mod_add_div k p, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]
  rw [red a, red b]
  constructor
  · exact h.pow_inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  · exact congrArg (fun k : ℕ => z ^ k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
lemma character_sum {p : ℕ} {z : ℂ} (hp : 0 < p) (h : IsPrimitiveRoot z p) (a b : ℕ) :
    (∑ t ∈ range p, (z ^ a / z ^ b) ^ t) = if a % p = b % p then (p : ℂ) else 0 := by
  have nz := h.ne_zero hp.ne'
  by_cases eql : a % p = b % p
  · rw [if_pos eql, (powers_equal_iff hp h a b).2 eql, div_self (pow_ne_zero _ nz)]
    simp
  · rw [if_neg eql]
    have neq : z ^ a / z ^ b ≠ 1 := fun e =>
      eql ((powers_equal_iff hp h a b).1 ((div_eq_one_iff_eq (pow_ne_zero _ nz)).1 e))
    have eqn : (z ^ a / z ^ b) ^ p = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a p, Nat.mul_comm b p, pow_mul, pow_mul,
        h.pow_eq_one]
      simp
    have zero := geom_sum_mul (z ^ a / z ^ b) p
    rw [eqn, sub_self] at zero
    exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr neq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- the sum with the terms twisted by the `t`-th power of a character -/
def twisted {ι : Type*} (T : Finset ι) (c : ι → ℤ) (base z : ℂ) (e : ι → ℕ) (t : ℕ) : ℂ :=
  ∑ i ∈ T, (c i : ℂ) * base ^ (e i) * (z ^ (e i)) ^ t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- the terms whose exponent lies in one residue class -/
def residueSum {ι : Type*} (T : Finset ι) (c : ι → ℤ) (base : ℂ) (e : ι → ℕ) (p r : ℕ) : ℂ :=
  ∑ i ∈ T, if e i % p = r % p then (c i : ℂ) * base ^ (e i) else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- Fourier projection onto a single residue class. -/
theorem project_residue {ι : Type*} (T : Finset ι) (c : ι → ℤ) {p : ℕ} (base z : ℂ)
    (e : ι → ℕ) (hp : 0 < p) (h : IsPrimitiveRoot z p) (r : ℕ) :
    (∑ t ∈ range p, twisted T c base z e t / (z ^ r) ^ t) =
      (p : ℂ) * residueSum T c base e p r := by
  unfold twisted residueSum
  simp_rw [Finset.sum_div, mul_div_assoc, ← div_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, character_sum hp h]
  split_ifs <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- A relation with integer coefficients among powers of a primitive root persists after
raising the root to an exponent coprime to its order. -/
theorem coprime_conjugate {ι : Type*} (T : Finset ι) (c : ι → ℤ) {N : ℕ} (z : ℂ) (e : ι → ℕ)
    (hn : 0 < N) (h : IsPrimitiveRoot z N) (zero : (∑ i ∈ T, (c i : ℂ) * z ^ (e i)) = 0)
    (t : ℕ) (cop : t.Coprime N) : (∑ i ∈ T, (c i : ℂ) * (z ^ t) ^ (e i)) = 0 := by
  let f : ℚ[X] := ∑ i ∈ T, C (c i : ℚ) * X ^ (e i)
  have hz : aeval z f = 0 := by simpa [f] using zero
  have ht := h.pow_of_coprime t cop
  have d : minpoly ℚ z ∣ f := minpoly.dvd ℚ z hz
  have eqmin : minpoly ℚ (z ^ t) = minpoly ℚ z := by
    rw [← cyclotomic_eq_minpoly_rat h hn, ← cyclotomic_eq_minpoly_rat ht hn]
  rw [← eqmin] at d
  have out := (minpoly.dvd_iff.mp d)
  simpa [f] using out

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
lemma good_exponent {p m t : ℕ} (hp : p.Prime) (h : ¬ p ∣ 1 + t * m) :
    (1 + t * m).Coprime (m * p) := by
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · simpa [Nat.add_comm] using
      (Nat.coprime_mul_right_add_right m 1 t).2 (Nat.coprime_one_right m) |>.symm
  · exact (hp.coprime_iff_not_dvd.mpr h).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
lemma unique_bad {p m t s : ℕ} (hp : p.Prime) (m_not : ¬ p ∣ m)
    (ht : t < p) (hs : s < p) (bt : p ∣ 1 + t * m) (bs : p ∣ 1 + s * m) : t = s := by
  letI : Fact p.Prime := ⟨hp⟩
  have zero (j : ℕ) (b : p ∣ 1 + j * m) : (1 : ZMod p) + (j : ZMod p) * m = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (1 + j * m) p).2 b
  have h : ((t : ZMod p) - s) * m = 0 := by linear_combination zero t bt - zero s bs
  have mn : (m : ZMod p) ≠ 0 := fun e => m_not ((ZMod.natCast_eq_zero_iff m p).1 e)
  have elt := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right mn)
  have eqmod := (ZMod.natCast_eq_natCast_iff t s p).1 elt
  exact eqmod.eq_of_lt_of_lt ht hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
lemma twist_zero_of_good {ι : Type*} (T : Finset ι) (c : ι → ℤ) {m p : ℕ} (base : ℂ)
    (e : ι → ℕ) (hn : 0 < m * p) (pr : IsPrimitiveRoot base (m * p))
    (zero : (∑ i ∈ T, (c i : ℂ) * base ^ (e i)) = 0)
    (t : ℕ) (good : (1 + t * m).Coprime (m * p)) : twisted T c base (base ^ m) e t = 0 := by
  have z := coprime_conjugate T c base e hn pr zero _ good
  rw [← z]
  unfold twisted
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  rw [pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 2
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
lemma absent_residue {ι : Type*} (T : Finset ι) {p : ℕ} (less : T.card < p) (e : ι → ℕ) :
    ∃ r : ℕ, r < p ∧ ∀ i ∈ T, e i % p ≠ r := by
  classical
  by_contra h
  push_neg at h
  have hsub : range p ⊆ T.image (fun i => e i % p) := by
    intro r hr
    obtain ⟨i, hi, hir⟩ := h r (mem_range.mp hr)
    exact mem_image.mpr ⟨i, hi, hir⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := T) (f := fun i => e i % p)
  rw [card_range] at h1
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- When one residue is missing and all nonzero Fourier modes are concentrated at one
frequency, every mode vanishes. -/
lemma no_lone_mode {ι : Type*} (T : Finset ι) (c : ι → ℤ) {p : ℕ} (base z : ℂ) (e : ι → ℕ)
    (hp : 0 < p) (pr : IsPrimitiveRoot z p) (absent : ∃ r : ℕ, r < p ∧ ∀ i ∈ T, e i % p ≠ r)
    (unique : ∀ t s, t < p → s < p → twisted T c base z e t ≠ 0 → twisted T c base z e s ≠ 0 →
      t = s)
    (t : ℕ) (ht : t < p) : twisted T c base z e t = 0 := by
  classical
  by_contra hn
  obtain ⟨r, hrp, hr⟩ := absent
  have total := project_residue T c base z e hp pr r
  have miss : residueSum T c base e p r = 0 := by
    unfold residueSum
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [if_neg]
    rw [Nat.mod_eq_of_lt hrp]
    exact hr i hi
  rw [miss, mul_zero, Finset.sum_eq_single t] at total
  · exact hn ((div_eq_zero_iff.mp total).resolve_right
      (pow_ne_zero _ (pow_ne_zero _ (pr.ne_zero hp.ne'))))
  · intro j hj ne
    have h : twisted T c base z e j = 0 := by
      by_contra h
      exact ne (unique j t (Finset.mem_range.mp hj) ht h hn)
    simp [h]
  · simp [ht]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- A repeated prime factor of the order, or a prime above the number of terms, divides every
exponent of a minimal relation one of whose terms is 1. -/
theorem strip_prime {ι : Type*} (T : Finset ι) (c : ι → ℤ) {m p : ℕ} (base : ℂ) (e : ι → ℕ)
    (hm : 0 < m) (hp : p.Prime) (pr : IsPrimitiveRoot base (m * p))
    (mn : MinVanish (fun i => (c i : ℂ) * base ^ (e i)) T)
    (first : ∃ i ∈ T, base ^ (e i) = 1) (factor : p ∣ m ∨ T.card < p) : ∀ i ∈ T, p ∣ e i := by
  classical
  have zero : (∑ i ∈ T, (c i : ℂ) * base ^ (e i)) = 0 := mn.2.1
  let z := base ^ m
  have hz : IsPrimitiveRoot z p := by
    have a := pr.pow_of_dvd hm.ne' (dvd_mul_right m p)
    simpa [z, Nat.mul_div_cancel_left _ hm] using a
  have orderPos := Nat.mul_pos hm hp.pos
  have good (t : ℕ) (h : ¬ p ∣ 1 + t * m) : twisted T c base z e t = 0 :=
    twist_zero_of_good T c base e orderPos pr zero t (good_exponent hp h)
  have modes (t : ℕ) (ht : t < p) : twisted T c base z e t = 0 := by
    by_cases sub : p ∣ m
    · apply good t
      intro bad
      have h := Nat.dvd_sub bad (dvd_mul_of_dvd_right sub t)
      exact hp.not_dvd_one (by simpa using h)
    · apply no_lone_mode T c base z e hp.pos hz
        (absent_residue T (factor.resolve_left sub) e) _ t ht
      intro a b ha hb za zb
      apply unique_bad hp sub ha hb
      · by_contra ng
        exact za (good a ng)
      · by_contra ng
        exact zb (good b ng)
  have proj := project_residue T c base z e hp.pos hz 0
  have lhs : (∑ t ∈ range p, twisted T c base z e t / (z ^ 0) ^ t) = 0 :=
    Finset.sum_eq_zero (fun t h => by rw [modes t (mem_range.mp h)]; simp)
  rw [lhs] at proj
  have zp : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have sum0 := (mul_eq_zero.mp proj.symm).resolve_left zp
  obtain ⟨i, hiT, hi⟩ := first
  have hpe : p ∣ e i := by
    have h1 : m * p ∣ e i := (pr.pow_eq_one_iff_dvd _).mp hi
    exact (dvd_mul_left p m).trans h1
  have nonempty : (T.filter fun i => e i % p = 0).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hiT, Nat.mod_eq_zero_of_dvd hpe⟩⟩
  have van : (∑ i ∈ T.filter (fun i => e i % p = 0), (c i : ℂ) * base ^ (e i)) = 0 := by
    calc
      _ = residueSum T c base e p 0 := by
        unfold residueSum
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : e a % p = 0 <;> simp [h]
      _ = 0 := sum0
  have all := mn.2.2 _ (Finset.filter_subset _ _) nonempty van
  intro j hj
  have mem : j ∈ T.filter (fun i => e i % p = 0) := by
    rw [all]
    exact hj
  exact Nat.dvd_of_mod_eq_zero (mem_filter.mp mem).2

/-- the product of the primes up to `k` -/
def mannL (k : ℕ) : ℕ := ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p

lemma mannL_pos (k : ℕ) : 0 < mannL k := by
  unfold mannL
  refine Finset.prod_pos fun p hp => ?_
  exact (Finset.mem_filter.mp hp).2.pos

lemma mannL_dvd {a b : ℕ} (h : a ≤ b) : mannL a ∣ mannL b := by
  unfold mannL
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
theorem bad_prime_gen (k : ℕ) {n : ℕ} (hn : 0 < n) (not_small : ¬ n ∣ mannL k) :
    ∃ p, p.Prime ∧ p ∣ n ∧ (p ∣ n / p ∨ k < p) := by
  by_contra hcon
  have hall : ∀ p, p.Prime → p ∣ n → ¬ p ∣ n / p ∧ p ≤ k := by
    intro p hp hpn
    constructor
    · intro h
      exact hcon ⟨p, hp, hpn, Or.inl h⟩
    · by_contra h
      exact hcon ⟨p, hp, hpn, Or.inr (not_le.mp h)⟩
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpn : p ∣ n := (dvd_mul_right p p).trans hpp
    refine (hall p hp hpn).1 ?_
    obtain ⟨c, hc⟩ := hpp
    refine ⟨c, ?_⟩
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  apply not_small
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  unfold mannL
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (hall p hp' hpn).2, hp'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ca80aa9d4ed46aed36e277243c578a586eee87c6/proofs/oeis-a338124.lean (via LTS Wiki)
/-- Mann's theorem: in a minimal vanishing sum of integer multiples of roots of unity, one of
them 1, every root has order dividing the product of the primes up to the number of terms. -/
theorem mann_fin {ι : Type*} (T : Finset ι) (c : ι → ℤ) (N : ℕ) (z : ℂ) (e : ι → ℕ)
    (hn : 0 < N) (pr : IsPrimitiveRoot z N)
    (mn : MinVanish (fun i => (c i : ℂ) * z ^ (e i)) T)
    (first : ∃ i ∈ T, z ^ (e i) = 1) :
    ∀ i ∈ T, (z ^ (e i)) ^ (mannL T.card) = 1 := by
  induction N using Nat.strong_induction_on generalizing z e with
  | h N ih =>
    intro i hi
    by_cases d : N ∣ mannL T.card
    · obtain ⟨t, ht⟩ := d
      calc
        (z ^ (e i)) ^ (mannL T.card) = (z ^ N) ^ (e i * t) := by
          rw [← pow_mul, ← pow_mul, ht]; congr 1; ring
        _ = 1 := by rw [pr.pow_eq_one, one_pow]
    · obtain ⟨p, prime, dp, factor⟩ := bad_prime_gen T.card hn d
      have eq : N / p * p = N := Nat.div_mul_cancel dp
      have mpos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hn dp) prime.pos
      have mlt : N / p < N := Nat.div_lt_self hn prime.one_lt
      have all := strip_prime T c z e mpos prime (eq.symm ▸ pr) mn first factor
      have rep (j : ι) (hj : j ∈ T) : (z ^ p) ^ (e j / p) = z ^ (e j) := by
        rw [← pow_mul, Nat.mul_comm, Nat.div_mul_cancel (all j hj)]
      have min' : MinVanish (fun j => (c j : ℂ) * (z ^ p) ^ (e j / p)) T :=
        mn.congr (fun j hj => by rw [rep j hj])
      have first' : ∃ j ∈ T, (z ^ p) ^ (e j / p) = 1 := by
        obtain ⟨j, hj, hj1⟩ := first
        exact ⟨j, hj, by rw [rep j hj, hj1]⟩
      rw [← rep i hi]
      exact ih (N / p) mlt (z ^ p) (fun j => e j / p) mpos
        (pr.pow_of_dvd prime.ne_zero dp) min' first' i hi

/-- A minimal vanishing subsum of `∑ c u * ζ ^ (w u)` at a root of unity lies in one class of
`u ↦ ζ ^ (L * w u)`, `L` the product of the primes up to the number of all terms. -/
theorem minVanish_class {ι : Type*} (S T : Finset ι) (hTS : T ⊆ S) (c : ι → ℤ) (w : ι → ℕ)
    (ζ : ℂ) (n : ℕ) (hn : 0 < n) (hζ : ζ ^ n = 1)
    (hT : MinVanish (fun u => (c u : ℂ) * ζ ^ (w u)) T) :
    ∀ u ∈ T, ∀ v ∈ T, ζ ^ (mannL S.card * w u) = ζ ^ (mannL S.card * w v) := by
  intro u hu v hv
  have hNpos : 0 < orderOf ζ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hζ⟩)
  have pr : IsPrimitiveRoot ζ (orderOf ζ) := IsPrimitiveRoot.orderOf ζ
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hζ
    exact zero_ne_one hζ
  have hNv : (orderOf ζ - 1) * w v + w v = orderOf ζ * w v := by
    have h1 : orderOf ζ - 1 + 1 = orderOf ζ := Nat.sub_add_cancel hNpos
    calc (orderOf ζ - 1) * w v + w v = (orderOf ζ - 1 + 1) * w v := by ring
      _ = orderOf ζ * w v := by rw [h1]
  have mn : MinVanish (fun x => (c x : ℂ) * ζ ^ (w x + (orderOf ζ - 1) * w v)) T := by
    have h1 := hT.const_mul (pow_ne_zero ((orderOf ζ - 1) * w v) hζ0)
    refine h1.congr (fun x _ => ?_)
    rw [pow_add]
    ring
  have first : ∃ i ∈ T, ζ ^ (w i + (orderOf ζ - 1) * w v) = 1 := by
    refine ⟨v, hv, ?_⟩
    rw [add_comm, hNv, pow_mul, pr.pow_eq_one, one_pow]
  have h1 := mann_fin T c (orderOf ζ) ζ (fun x => w x + (orderOf ζ - 1) * w v) hNpos pr mn
    first u hu
  obtain ⟨q, hq⟩ := mannL_dvd (Finset.card_le_card hTS)
  have h2 : (ζ ^ (w u + (orderOf ζ - 1) * w v)) ^ (mannL S.card) = 1 := by
    rw [hq, pow_mul, h1, one_pow]
  have h3 : ζ ^ (mannL S.card * w u) * ζ ^ (mannL S.card * ((orderOf ζ - 1) * w v)) = 1 := by
    rw [← pow_add, ← mul_add, mul_comm, pow_mul]
    exact h2
  have h4 : ζ ^ (mannL S.card * ((orderOf ζ - 1) * w v)) * ζ ^ (mannL S.card * w v) = 1 := by
    rw [← pow_add, ← mul_add, hNv, mul_comm, mul_assoc, pow_mul, pr.pow_eq_one, one_pow]
  calc ζ ^ (mannL S.card * w u)
      = ζ ^ (mannL S.card * w u) * (ζ ^ (mannL S.card * ((orderOf ζ - 1) * w v)) *
          ζ ^ (mannL S.card * w v)) := by rw [h4, mul_one]
    _ = (ζ ^ (mannL S.card * w u) * ζ ^ (mannL S.card * ((orderOf ζ - 1) * w v))) *
          ζ ^ (mannL S.card * w v) := by ring
    _ = ζ ^ (mannL S.card * w v) := by rw [h3, one_mul]

/-- Mann's theorem, class form: at a root of unity `ζ` with `∑ u ∈ S, c u * ζ ^ (w u) = 0`, the
terms with one value of `ζ ^ (L * w u)` sum to zero, `L = mannL S.card`. -/
theorem mann_class {ι : Type*} (S : Finset ι) (c : ι → ℤ) (w : ι → ℕ) (ζ : ℂ) (n : ℕ)
    (hn : 0 < n) (hζ : ζ ^ n = 1) (h0 : ∑ u ∈ S, (c u : ℂ) * ζ ^ (w u) = 0) (x : ℂ) :
    ∑ u ∈ S with ζ ^ (mannL S.card * w u) = x, (c u : ℂ) * ζ ^ (w u) = 0 := by
  classical
  refine class_sum_zero (fun u => (c u : ℂ) * ζ ^ (w u))
    (fun u => ζ ^ (mannL S.card * w u) = x) S ?_ S.card S rfl (Finset.Subset.refl S) h0
  intro T hTS hT
  have hcl := minVanish_class S T hTS c w ζ n hn hζ hT
  by_cases hex : ∃ u ∈ T, ζ ^ (mannL S.card * w u) = x
  · obtain ⟨u, hu, hux⟩ := hex
    left
    intro v hv
    rw [hcl v hv u hu, hux]
  · right
    intro v hv hvx
    exact hex ⟨v, hv, hvx⟩

end OMA.W466903

/- PART H (from session 3): the multiplicity bound of Hajos for sparse polynomials. -/

namespace OMA.W466903

open Polynomial

/-- Hajós, by induction on the number of terms: `X * p' - a * p` with `a` an exponent of `p`
has one term less and loses at most one from the multiplicity. -/
theorem hajos_aux (z : ℂ) (hz : z ≠ 0) : ∀ (t : ℕ) (p : ℂ[X]), p ≠ 0 → p.support.card = t →
    p.rootMultiplicity z < t := by
  intro t
  induction t with
  | zero =>
    intro p hp hc
    exact absurd (Polynomial.support_eq_empty.mp (Finset.card_eq_zero.mp hc)) hp
  | succ t ih =>
    intro p hp hc
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      obtain ⟨k, x, hx, rfl⟩ := Polynomial.card_support_eq_one.mp hc
      have hroot : ¬ IsRoot (C x * X ^ k) z := by
        simp [hx, hz]
      rw [Polynomial.rootMultiplicity_eq_zero hroot]
      exact Nat.zero_lt_one
    · have ha : p.natDegree ∈ p.support := Polynomial.natDegree_mem_support_of_nonzero hp
      have hcoeff : ∀ n : ℕ, (X * derivative p - C (p.natDegree : ℂ) * p).coeff n =
          ((n : ℂ) - p.natDegree) * p.coeff n := by
        intro n
        rw [coeff_sub, coeff_C_mul]
        rcases n with _ | n
        · simp
        · rw [coeff_X_mul, coeff_derivative]
          push_cast
          ring
      have hsupp : (X * derivative p - C (p.natDegree : ℂ) * p).support =
          p.support.erase p.natDegree := by
        ext n
        rw [Finset.mem_erase, mem_support_iff, mem_support_iff, hcoeff]
        constructor
        · intro h
          refine ⟨fun hna => h ?_, fun hp0 => h ?_⟩
          · rw [hna, sub_self, zero_mul]
          · rw [hp0, mul_zero]
        · rintro ⟨hna, hp0⟩
          refine mul_ne_zero (sub_ne_zero.mpr ?_) hp0
          exact_mod_cast hna
      have hcard : (X * derivative p - C (p.natDegree : ℂ) * p).support.card = t := by
        rw [hsupp, Finset.card_erase_of_mem ha, hc]
        simp
      have hr0 : X * derivative p - C (p.natDegree : ℂ) * p ≠ 0 := by
        intro h
        rw [h, support_zero, Finset.card_empty] at hcard
        omega
      have hlt := ih _ hr0 hcard
      have h1 : (X - C z) ^ (p.rootMultiplicity z - 1) ∣ p :=
        (pow_dvd_pow _ (Nat.sub_le _ 1)).trans (Polynomial.pow_rootMultiplicity_dvd p z)
      have h2 : (X - C z) ^ (p.rootMultiplicity z - 1) ∣ derivative p := by
        obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p z
        have e : derivative p = derivative ((X - C z) ^ (p.rootMultiplicity z) * q) :=
          congrArg derivative hq
        rw [e, derivative_mul, derivative_pow]
        refine dvd_add ?_ ?_
        · exact ((dvd_mul_left _ _).mul_right _).mul_right _
        · exact (pow_dvd_pow _ (Nat.sub_le _ 1)).mul_right _
      have hdvd : (X - C z) ^ (p.rootMultiplicity z - 1) ∣
          X * derivative p - C (p.natDegree : ℂ) * p :=
        dvd_sub (h2.mul_left X) (h1.mul_left _)
      have hle := (Polynomial.le_rootMultiplicity_iff hr0).mpr hdvd
      omega

/-- Hajós: a nonzero root of a polynomial with `t` nonzero terms has multiplicity below `t`. -/
theorem hajos (p : ℂ[X]) (hp : p ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    p.rootMultiplicity z < p.support.card :=
  hajos_aux z hz _ p hp rfl

/-- Step (c) of proof 5: a polynomial with `t` terms has at least
`(natDegree - natTrailingDegree) / (t - 1)` distinct nonzero roots. -/
theorem natDegree_le_of_hajos (p : ℂ[X]) (hp : p ≠ 0) :
    p.natDegree ≤ p.natTrailingDegree +
      (p.support.card - 1) * (p.roots.toFinset.erase 0).card := by
  classical
  have h1 : p.natDegree = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
    rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  have h2 : ∑ a ∈ p.roots.toFinset, p.roots.count a ≤
      p.roots.count 0 + ∑ a ∈ p.roots.toFinset.erase 0, p.roots.count a := by
    by_cases h0 : (0 : ℂ) ∈ p.roots.toFinset
    · exact (Finset.add_sum_erase _ (fun a => p.roots.count a) h0).ge
    · rw [Finset.erase_eq_of_notMem h0]
      exact Nat.le_add_left _ _
  have h3 : ∑ a ∈ p.roots.toFinset.erase 0, p.roots.count a ≤
      ∑ _a ∈ p.roots.toFinset.erase 0, (p.support.card - 1) := by
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Polynomial.count_roots]
    have := hajos p hp a (Finset.ne_of_mem_erase ha)
    omega
  rw [Finset.sum_const, smul_eq_mul, mul_comm] at h3
  rw [Polynomial.count_roots, Polynomial.rootMultiplicity_eq_natTrailingDegree'] at h2
  linarith

end OMA.W466903


open MvPolynomial OMA.S_mo_466903

namespace OMA.W466903

variable {k : ℕ}

/-- reversal of a polynomial inside the box `[0, A]` -/
noncomputable def rev (A : Fin k →₀ ℕ) (f : MvPolynomial (Fin k) ℤ) : MvPolynomial (Fin k) ℤ :=
  ∑ t ∈ f.support, monomial (A - t) (coeff t f)

/-- sum of the squares of the coefficients -/
noncomputable def sqn (f : MvPolynomial (Fin k) ℤ) : ℤ :=
  ∑ t ∈ f.support, (coeff t f) ^ 2

lemma rev_eq_sum (A : Fin k →₀ ℕ) (f : MvPolynomial (Fin k) ℤ) (F : Finset (Fin k →₀ ℕ))
    (hF : f.support ⊆ F) : rev A f = ∑ t ∈ F, monomial (A - t) (coeff t f) := by
  unfold rev
  refine Finset.sum_subset hF ?_
  intro t _ ht
  rw [notMem_support_iff.mp ht, monomial_zero]

lemma rev_add (A : Fin k →₀ ℕ) (f g : MvPolynomial (Fin k) ℤ) :
    rev A (f + g) = rev A f + rev A g := by
  classical
  have h1 : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [rev_eq_sum A (f + g) _ h1, rev_eq_sum A f _ Finset.subset_union_left,
    rev_eq_sum A g _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [coeff_add, map_add]

lemma rev_zero (A : Fin k →₀ ℕ) : rev A (0 : MvPolynomial (Fin k) ℤ) = 0 := by
  simp [rev]

lemma rev_monomial (A t : Fin k →₀ ℕ) (c : ℤ) : rev A (monomial t c) = monomial (A - t) c := by
  classical
  rw [rev_eq_sum A (monomial t c) {t} support_monomial_subset]
  simp

lemma rev_sum {ι : Type*} (A : Fin k →₀ ℕ) (F : Finset ι) (g : ι → MvPolynomial (Fin k) ℤ) :
    rev A (∑ i ∈ F, g i) = ∑ i ∈ F, rev A (g i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [rev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rev_add, ih]

lemma rev_mul (A B : Fin k →₀ ℕ) (f g : MvPolynomial (Fin k) ℤ)
    (hf : ∀ u ∈ f.support, u ≤ A) (hg : ∀ v ∈ g.support, v ≤ B) :
    rev (A + B) (f * g) = rev A f * rev B g := by
  have e1 : f * g = ∑ u ∈ f.support, ∑ v ∈ g.support,
      monomial (u + v) (coeff u f * coeff v g) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [monomial_mul]
  rw [e1, rev_sum]
  rw [show rev A f = ∑ t ∈ f.support, monomial (A - t) (coeff t f) from rfl,
    show rev B g = ∑ t ∈ g.support, monomial (B - t) (coeff t g) from rfl, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [rev_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [rev_monomial, monomial_mul, tsub_add_tsub_comm (hf u hu) (hg v hv)]

lemma coeff_rev (A : Fin k →₀ ℕ) (f : MvPolynomial (Fin k) ℤ)
    (hf : ∀ u ∈ f.support, u ≤ A) (b : Fin k →₀ ℕ) :
    coeff b (rev A f) = if b ≤ A then coeff (A - b) f else 0 := by
  classical
  unfold rev
  rw [coeff_sum]
  simp only [coeff_monomial]
  split_ifs with hb
  · by_cases hm : A - b ∈ f.support
    · rw [Finset.sum_eq_single (A - b)]
      · rw [if_pos (tsub_tsub_cancel_of_le hb)]
      · intro t ht hne
        rw [if_neg]
        intro h
        apply hne
        rw [← h, tsub_tsub_cancel_of_le (hf t ht)]
      · intro h; exact absurd hm h
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero ?_
      intro t ht
      rw [if_neg]
      intro h
      apply hm
      rw [← h, tsub_tsub_cancel_of_le (hf t ht)]
      exact ht
  · refine Finset.sum_eq_zero ?_
    intro t _
    rw [if_neg]
    intro h
    apply hb
    rw [← h]
    exact tsub_le_self

lemma support_rev_le (A : Fin k →₀ ℕ) (f : MvPolynomial (Fin k) ℤ)
    (hf : ∀ u ∈ f.support, u ≤ A) : ∀ e ∈ (rev A f).support, e ≤ A := by
  intro e he
  rw [mem_support_iff, coeff_rev A f hf] at he
  by_contra h
  rw [if_neg h] at he
  exact he rfl

lemma rev_rev (A : Fin k →₀ ℕ) (f : MvPolynomial (Fin k) ℤ)
    (hf : ∀ u ∈ f.support, u ≤ A) : rev A (rev A f) = f := by
  ext b
  rw [coeff_rev A _ (support_rev_le A f hf), ]
  split_ifs with hb
  · rw [coeff_rev A f hf, if_pos tsub_le_self, tsub_tsub_cancel_of_le hb]
  · symm
    by_contra h
    exact hb (hf b (mem_support_iff.mpr h))

lemma sqn_eq_coeff (A : Fin k →₀ ℕ) (f : MvPolynomial (Fin k) ℤ)
    (hf : ∀ u ∈ f.support, u ≤ A) : sqn f = coeff A (f * rev A f) := by
  classical
  rw [coeff_mul]
  unfold sqn
  refine Finset.sum_bij_ne_zero (fun t _ _ => (t, A - t)) ?_ ?_ ?_ ?_
  · intro t ht _
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le (hf t ht))
  · intro t₁ _ _ t₂ _ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = A := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha : coeff a f ≠ 0 := left_ne_zero_of_mul hne
    refine ⟨a, mem_support_iff.mpr ha, pow_ne_zero 2 ha, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    rw [← hab, add_tsub_cancel_left]
  · intro t ht _
    simp only
    rw [coeff_rev A f hf, if_pos tsub_le_self, tsub_tsub_cancel_of_le (hf t ht), sq]

lemma sqn_rev_mul (D : Fin k →₀ ℕ) (P H : MvPolynomial (Fin k) ℤ)
    (hD : ∀ u ∈ P.support, u ≤ D) : sqn (rev D P * H) = sqn (P * H) := by
  classical
  set T : Fin k →₀ ℕ := H.support.sup id with hT
  have hH : ∀ v ∈ H.support, v ≤ T := fun v hv => Finset.le_sup (f := id) hv
  have hmul : ∀ (f g : MvPolynomial (Fin k) ℤ), (∀ u ∈ f.support, u ≤ D) →
      (∀ v ∈ g.support, v ≤ T) → ∀ m ∈ (f * g).support, m ≤ D + T := by
    intro f g hf hg m hm
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    exact add_le_add (hf u hu) (hg v hv)
  have hR := support_rev_le D P hD
  rw [sqn_eq_coeff (D + T) _ (hmul _ _ hR hH), sqn_eq_coeff (D + T) _ (hmul _ _ hD hH),
    rev_mul D T _ _ hR hH, rev_mul D T _ _ hD hH, rev_rev D P hD]
  congr 1
  ring

lemma sqn_expand (N : ℕ) (hN : 0 < N) (Q : MvPolynomial (Fin k) ℤ)
    (hter : ∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) :
    sqn (expand N Q) = (Q.support.card : ℤ) := by
  classical
  unfold sqn
  rw [support_expand Q hN.ne', Finset.sum_image]
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [coeff_expand_smul N hN.ne']
    rcases hter s with h | h | h
    · rw [h]; norm_num
    · exact absurd h (mem_support_iff.mp hs)
    · rw [h]; norm_num
  · intro a _ b _ h
    ext i
    have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at h1
    exact Nat.eq_of_mul_eq_mul_left hN h1

lemma card_le_sqn (S : MvPolynomial (Fin k) ℤ) : (S.support.card : ℤ) ≤ sqn S := by
  unfold sqn
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum ?_
  intro t ht
  have h := mem_support_iff.mp ht
  rw [Nat.cast_one]
  exact (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs h)

lemma div_helper (N a e s s' : ℕ) (hN : 0 < N) (ha : a < N) (he : e < N)
    (h : a + N * s' = N * s + e) : s' = s ∧ a = e := by
  have h1 : (a + N * s') / N = s' := by
    rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt ha, zero_add]
  have h2 : (N * s + e) / N = s := by
    rw [add_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt he, zero_add]
  have h3 : s' = s := by rw [← h1, h, h2]
  subst h3
  exact ⟨rfl, by omega⟩

lemma coeff_mul_expand (N : ℕ) (hN : 0 < N) (D : Fin k →₀ ℕ) (hDN : ∀ i, D i < N)
    (E Q : MvPolynomial (Fin k) ℤ) (hE : ∀ e ∈ E.support, e ≤ D) (s e : Fin k →₀ ℕ)
    (he : e ≤ D) :
    coeff (N • s + e) (E * expand N Q) = coeff e E * coeff s Q := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (e, N • s)]
  · simp only
    rw [coeff_expand_smul N hN.ne']
  · rintro ⟨a, b⟩ hab hne
    replace hab : a + b = N • s + e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_contra hcon
    have ha : coeff a E ≠ 0 := left_ne_zero_of_mul hcon
    have hb : coeff b (expand N Q) ≠ 0 := right_ne_zero_of_mul hcon
    have hb' : b ∈ (expand N Q).support := mem_support_iff.mpr hb
    rw [support_expand Q hN.ne', Finset.mem_image] at hb'
    obtain ⟨s', _, rfl⟩ := hb'
    have haD := hE a (mem_support_iff.mpr ha)
    have hpt : ∀ i, s' i = s i ∧ a i = e i := by
      intro i
      have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) hab
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      exact div_helper N (a i) (e i) (s i) (s' i) hN (lt_of_le_of_lt (haD i) (hDN i))
        (lt_of_le_of_lt (he i) (hDN i)) h1
    apply hne
    have e1 : a = e := Finsupp.ext fun i => (hpt i).2
    have e2 : s' = s := Finsupp.ext fun i => (hpt i).1
    rw [e1, e2]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_comm e (N • s))) h

/-- the lattice site of an exponent -/
noncomputable def site (N : ℕ) (D t : Fin k →₀ ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (t i + D i) / N

lemma site_apply (N : ℕ) (D t : Fin k →₀ ℕ) (i : Fin k) : site N D t i = (t i + D i) / N := by
  simp [site]

lemma site_eq_of (N : ℕ) (D m s : Fin k →₀ ℕ)
    (h1 : ∀ i, N * s i ≤ m i + D i) (h2 : ∀ i, m i + D i < N * s i + N) : site N D m = s := by
  ext i
  rw [site_apply]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · have := h1 i
    nlinarith
  · have := h2 i
    nlinarith

/-- Theorem B: a polynomial that is not a signed monomial multiple of its own reversal has
the spaced polynomial property. -/
theorem spaced_of_not_selfRec (P : MvPolynomial (Fin k) ℤ) (hP : P ≠ 0) (D : Fin k →₀ ℕ)
    (hD : ∀ u ∈ P.support, u ≤ D)
    (hns : ∀ a b : Fin k →₀ ℕ, monomial a (1 : ℤ) * P ≠ monomial b 1 * rev D P ∧
      monomial a (1 : ℤ) * P ≠ -(monomial b 1 * rev D P)) :
    SpacedPolynomialProperty P := by
  classical
  have hN : ∀ i, 3 * D i < 3 * (∑ j, D j) + 1 := by
    intro i
    have := Finset.single_le_sum (f := fun j => D j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hN0 : 0 < 3 * (∑ j, D j) + 1 := by omega
  generalize 3 * (∑ j, D j) + 1 = N at hN hN0
  refine ⟨N, hN0, ?_⟩
  rintro Q hQ hter ⟨H, hH⟩
  have hPr_le := support_rev_le D P hD
  have hPr_ne : rev D P ≠ 0 := by
    intro h
    apply hP
    rw [← rev_rev D P hD, h, rev_zero]
  have hPS : P * (rev D P * H) = rev D P * expand N Q := by rw [hH]; ring
  have hsq : sqn (rev D P * H) = (Q.support.card : ℤ) := by
    rw [sqn_rev_mul D P H hD, ← hH]
    exact sqn_expand N hN0 Q hter
  generalize rev D P * H = S at hPS hsq
  generalize hPr : rev D P = Pr at *
  -- every site of Q has a term of S next to it
  have hnear : ∀ s ∈ Q.support, ∃ t ∈ S.support,
      (∀ i, N * s i ≤ t i + D i) ∧ (∀ i, t i + D i ≤ N * s i + 2 * D i) := by
    intro s hs
    obtain ⟨e, he⟩ : ∃ e, e ∈ Pr.support := by
      by_contra hcon
      apply hPr_ne
      rw [← support_eq_empty]
      exact Finset.eq_empty_of_forall_notMem fun e he => hcon ⟨e, he⟩
    have heD := hPr_le e he
    have hcoef : coeff (N • s + e) (Pr * expand N Q) = coeff e Pr * coeff s Q :=
      coeff_mul_expand N hN0 D (fun i => by have := hN i; omega) Pr Q hPr_le s e heD
    have hne : coeff (N • s + e) (P * S) ≠ 0 := by
      rw [hPS, hcoef]
      exact mul_ne_zero (mem_support_iff.mp he) (mem_support_iff.mp hs)
    obtain ⟨u, hu, t, ht, hut⟩ :=
      Finset.mem_add.mp (MvPolynomial.support_mul P S (mem_support_iff.mpr hne))
    have key : ∀ i, u i + t i = N * s i + e i := by
      intro i
      have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) hut
      simpa only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h1
    refine ⟨t, ht, ?_, ?_⟩
    · intro i
      have h1 := key i
      have h2 := hD u hu i
      omega
    · intro i
      have h1 := key i
      have h2 := heD i
      omega
  -- counting
  set T' : Finset (Fin k →₀ ℕ) := S.support.filter (fun t => ∃ s ∈ Q.support,
      (∀ i, N * s i ≤ t i + D i) ∧ (∀ i, t i + D i ≤ N * s i + 2 * D i)) with hT'
  have hsite : ∀ t s : Fin k →₀ ℕ, (∀ i, N * s i ≤ t i + D i) →
      (∀ i, t i + D i ≤ N * s i + 2 * D i) → site N D t = s := by
    intro t s h1 h2
    refine site_eq_of N D t s h1 fun i => ?_
    have := h2 i
    have := hN i
    omega
  have hsurj : Set.SurjOn (site N D) (T' : Set (Fin k →₀ ℕ)) (Q.support : Set (Fin k →₀ ℕ)) := by
    intro s hs
    obtain ⟨t, ht, h1, h2⟩ := hnear s (Finset.mem_coe.mp hs)
    refine ⟨t, ?_, hsite t s h1 h2⟩
    rw [Finset.mem_coe, hT', Finset.mem_filter]
    exact ⟨ht, s, Finset.mem_coe.mp hs, h1, h2⟩
  have hc1 : Q.support.card ≤ T'.card := Finset.card_le_card_of_surjOn _ hsurj
  have hc2 : T'.card ≤ S.support.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hc3 := card_le_sqn S
  rw [hsq] at hc3
  have hc4 : S.support.card = Q.support.card := by
    have : S.support.card ≤ Q.support.card := by exact_mod_cast hc3
    omega
  have hTS : T' = S.support :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hall : ∀ t ∈ S.support, ∃ s ∈ Q.support,
      (∀ i, N * s i ≤ t i + D i) ∧ (∀ i, t i + D i ≤ N * s i + 2 * D i) := by
    intro t ht
    rw [← hTS, hT', Finset.mem_filter] at ht
    exact ht.2
  have hinj : Set.InjOn (site N D) (S.support : Set (Fin k →₀ ℕ)) := by
    rw [← Finset.card_image_iff]
    refine le_antisymm Finset.card_image_le ?_
    rw [hc4]
    refine Finset.card_le_card ?_
    intro s hs
    obtain ⟨t, ht, h1, h2⟩ := hnear s hs
    exact Finset.mem_image.mpr ⟨t, ht, hsite t s h1 h2⟩
  have hone : ∀ t ∈ S.support, (coeff t S) ^ 2 = 1 := by
    have h1 : ∀ t ∈ S.support, (1 : ℤ) ≤ (coeff t S) ^ 2 := fun t ht =>
      (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs (mem_support_iff.mp ht))
    have h2 : ∑ t ∈ S.support, (1 : ℤ) = ∑ t ∈ S.support, (coeff t S) ^ 2 := by
      have : sqn S = ∑ t ∈ S.support, (coeff t S) ^ 2 := rfl
      rw [← this, hsq, ← hc4, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    intro t ht
    exact ((Finset.sum_eq_sum_iff_of_le h1).mp h2 t ht).symm
  -- localisation of the two products
  have hL : ∀ t ∈ S.support, ∀ m, coeff m (monomial t (coeff t S) * P) ≠ 0 →
      site N D m = site N D t := by
    intro t ht m hm
    rw [coeff_monomial_mul'] at hm
    have htm : t ≤ m := by
      by_contra h
      rw [if_neg h] at hm
      exact hm rfl
    rw [if_pos htm] at hm
    have hu : m - t ∈ P.support := mem_support_iff.mpr (right_ne_zero_of_mul hm)
    have huD := hD _ hu
    obtain ⟨s, _, h1, h2⟩ := hall t ht
    rw [hsite t s h1 h2]
    refine site_eq_of N D m s (fun i => ?_) (fun i => ?_)
    · have a1 := h1 i
      have a2 := htm i
      omega
    · have a1 := h2 i
      have a2 := huD i
      have a3 := htm i
      have a4 := hN i
      simp only [Finsupp.tsub_apply] at a2
      omega
  have hR : ∀ s ∈ Q.support, ∀ m, coeff m (monomial (N • s) (coeff s Q) * Pr) ≠ 0 →
      site N D m = s := by
    intro s _ m hm
    rw [coeff_monomial_mul'] at hm
    have hsm : N • s ≤ m := by
      by_contra h
      rw [if_neg h] at hm
      exact hm rfl
    rw [if_pos hsm] at hm
    have hu : m - N • s ∈ Pr.support := mem_support_iff.mpr (right_ne_zero_of_mul hm)
    have huD := hPr_le _ hu
    refine site_eq_of N D m s (fun i => ?_) (fun i => ?_)
    · have a2 := hsm i
      simp only [Finsupp.smul_apply, smul_eq_mul] at a2
      omega
    · have a2 := huD i
      have a3 := hsm i
      have a4 := hN i
      simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at a2 a3
      omega
  have hPSsum : P * S = ∑ t ∈ S.support, monomial t (coeff t S) * P := by
    conv_lhs => rw [S.as_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hRsum : Pr * expand N Q = ∑ s ∈ Q.support, monomial (N • s) (coeff s Q) * Pr := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [expand_monomial, mul_comm]
  -- one site
  obtain ⟨s0, hs0⟩ : ∃ s, s ∈ Q.support := by
    by_contra hcon
    apply hQ
    rw [← support_eq_empty]
    exact Finset.eq_empty_of_forall_notMem fun e he => hcon ⟨e, he⟩
  obtain ⟨t0, ht0, h01, h02⟩ := hnear s0 hs0
  have hst0 : site N D t0 = s0 := hsite t0 s0 h01 h02
  have key : monomial t0 (coeff t0 S) * P = monomial (N • s0) (coeff s0 Q) * Pr := by
    ext m
    by_cases hm : site N D m = s0
    · have hl : coeff m (P * S) = coeff m (monomial t0 (coeff t0 S) * P) := by
        rw [hPSsum, coeff_sum]
        refine Finset.sum_eq_single t0 ?_ (fun h => absurd ht0 h)
        intro t ht hne
        by_contra h
        exact hne (hinj ht ht0 (((hL t ht m h).symm.trans hm).trans hst0.symm))
      have hr : coeff m (Pr * expand N Q) = coeff m (monomial (N • s0) (coeff s0 Q) * Pr) := by
        rw [hRsum, coeff_sum]
        refine Finset.sum_eq_single s0 ?_ (fun h => absurd hs0 h)
        intro s hs hne
        by_contra h
        exact hne ((hR s hs m h).symm.trans hm)
      rw [← hl, hPS, hr]
    · have e1 : coeff m (monomial t0 (coeff t0 S) * P) = 0 := by
        by_contra h
        exact hm ((hL t0 ht0 m h).trans hst0)
      have e2 : coeff m (monomial (N • s0) (coeff s0 Q) * Pr) = 0 := by
        by_contra h
        exact hm (hR s0 hs0 m h)
      rw [e1, e2]
  have hneg : ∀ a : Fin k →₀ ℕ, (monomial a (-1 : ℤ) : MvPolynomial (Fin k) ℤ) = -monomial a 1 :=
    fun a => map_neg (monomial a) 1
  have hc : coeff t0 S = 1 ∨ coeff t0 S = -1 := by
    have h := hone t0 ht0
    have h' : (coeff t0 S - 1) * (coeff t0 S + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; omega
    · right; omega
  have hq : coeff s0 Q = 1 ∨ coeff s0 Q = -1 := by
    rcases hter s0 with h | h | h
    · right; exact h
    · exact absurd h (mem_support_iff.mp hs0)
    · left; exact h
  rcases hc with hc | hc <;> rcases hq with hq | hq <;> rw [hc, hq] at key
  · exact (hns t0 (N • s0)).1 key
  · rw [hneg, neg_mul] at key
    exact (hns t0 (N • s0)).2 key
  · rw [hneg, neg_mul, neg_eq_iff_eq_neg] at key
    exact (hns t0 (N • s0)).2 key
  · rw [hneg, hneg, neg_mul, neg_mul, neg_inj] at key
    exact (hns t0 (N • s0)).1 key



/-- box of radius `r` round the lattice point `N • s` -/
def inBox (N r : ℕ) (s t : Fin k →₀ ℕ) : Prop :=
  ∀ i, N * s i ≤ t i + r ∧ t i ≤ N * s i + r

lemma inBox_mono (N r r' : ℕ) (h : r ≤ r') (s t : Fin k →₀ ℕ) (hb : inBox N r s t) :
    inBox N r' s t := by
  intro i
  have := hb i
  omega

lemma box_site_unique (N r : ℕ) (hr : 2 * r < N) (s s' t : Fin k →₀ ℕ)
    (h : inBox N r s t) (h' : inBox N r s' t) : s = s' := by
  ext i
  have a := h i
  have b := h' i
  have h1 : N * s i < N * (s' i + 1) := by rw [mul_add_one]; omega
  have h2 : N * s' i < N * (s i + 1) := by rw [mul_add_one]; omega
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  have h4 := Nat.lt_of_mul_lt_mul_left h2
  omega

lemma coeff_monomial_mul_ne (t m : Fin k →₀ ℕ) (c : ℤ) (P : MvPolynomial (Fin k) ℤ)
    (h : coeff m (monomial t c * P) ≠ 0) : t ≤ m ∧ m - t ∈ P.support := by
  rw [coeff_monomial_mul'] at h
  have htm : t ≤ m := by
    by_contra h'
    rw [if_neg h'] at h
    exact h rfl
  rw [if_pos htm] at h
  exact ⟨htm, mem_support_iff.mpr (right_ne_zero_of_mul h)⟩

/-- General multiplier principle: an integer polynomial `E` outside the Laurent ideal of `P`
whose multiplication is bounded by that of `P` in the square norm gives the property. -/
theorem spaced_of_multiplier (P : MvPolynomial (Fin k) ℤ)
    (E : MvPolynomial (Fin k) ℤ) (C : ℕ)
    (hE : ∀ b : Fin k →₀ ℕ, ¬ P ∣ monomial b (1 : ℤ) * E)
    (hC : ∀ H : MvPolynomial (Fin k) ℤ, sqn (E * H) ≤ (C : ℤ) * sqn (P * H)) :
    SpacedPolynomialProperty P := by
  classical
  -- a common bound for the exponents of P and E
  obtain ⟨w, hwP, hwE⟩ : ∃ w : ℕ, (∀ u ∈ P.support, ∀ i, u i ≤ w) ∧
      (∀ e ∈ E.support, ∀ i, e i ≤ w) := by
    refine ⟨∑ i, (P.support.sup id) i + ∑ i, (E.support.sup id) i, ?_, ?_⟩
    · intro u hu i
      have h1 : u i ≤ (P.support.sup id) i := (Finset.le_sup (f := id) hu : u ≤ _) i
      have h2 := Finset.single_le_sum (f := fun j => (P.support.sup id) j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro e he i
      have h1 : e i ≤ (E.support.sup id) i := (Finset.le_sup (f := id) he : e ≤ _) i
      have h2 := Finset.single_le_sum (f := fun j => (E.support.sup id) j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  have hN0 : 0 < 2 * ((C + 2) * w) + 1 := by omega
  have hNw : 2 * ((C + 2) * w) < 2 * ((C + 2) * w) + 1 := by omega
  generalize 2 * ((C + 2) * w) + 1 = N at hN0 hNw
  refine ⟨N, hN0, ?_⟩
  rintro Q hQ hter ⟨H, hH⟩
  have hPS : P * (E * H) = E * expand N Q := by rw [hH]; ring
  have hsq : sqn (E * H) ≤ (C : ℤ) * (Q.support.card : ℤ) := by
    have := hC H
    rwa [← hH, sqn_expand N hN0 Q hter] at this
  generalize E * H = S at hPS hsq
  have hcard : S.support.card ≤ C * Q.support.card := by
    have := le_trans (card_le_sqn S) hsq
    exact_mod_cast this
  have hn : 0 < Q.support.card := by
    rw [Finset.card_pos]
    by_contra hcon
    apply hQ
    rw [← support_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp hcon
  -- pigeonhole 1: a site with at most C terms of S in its big box
  obtain ⟨s0, hs0, hfew⟩ : ∃ s0 ∈ Q.support,
      (S.support.filter (fun t => inBox N ((C + 2) * w) s0 t)).card ≤ C := by
    by_contra hcon
    push Not at hcon
    have h1 : Q.support.card • (C + 1) ≤
        ∑ s ∈ Q.support, (S.support.filter (fun t => inBox N ((C + 2) * w) s t)).card :=
      Finset.card_nsmul_le_sum _ _ _ (fun s hs => hcon s hs)
    have h2 : ∑ s ∈ Q.support, (S.support.filter (fun t => inBox N ((C + 2) * w) s t)).card =
        (Q.support.biUnion fun s => S.support.filter (fun t => inBox N ((C + 2) * w) s t)).card := by
      rw [Finset.card_biUnion]
      intro s _ s' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht ht'
      exact hne (box_site_unique N _ hNw s s' t (Finset.mem_filter.mp ht).2
        (Finset.mem_filter.mp ht').2)
    have h3 : (Q.support.biUnion fun s =>
        S.support.filter (fun t => inBox N ((C + 2) * w) s t)).card ≤ S.support.card := by
      refine Finset.card_le_card ?_
      intro t ht
      obtain ⟨s, _, hts⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp hts).1
    rw [smul_eq_mul] at h1
    have h4 : Q.support.card * (C + 1) ≤ C * Q.support.card := by omega
    nlinarith
  -- pigeonhole 2: an empty shell
  obtain ⟨j, hj1, hj2, hshell⟩ : ∃ j, 1 ≤ j ∧ j ≤ C + 1 ∧
      ∀ t ∈ S.support, inBox N ((j + 1) * w) s0 t → inBox N (j * w) s0 t := by
    by_contra hcon
    push Not at hcon
    have hch : ∀ j, ∃ t, 1 ≤ j → j ≤ C + 1 →
        t ∈ S.support ∧ inBox N ((j + 1) * w) s0 t ∧ ¬ inBox N (j * w) s0 t := by
      intro j
      by_cases hj : 1 ≤ j ∧ j ≤ C + 1
      · obtain ⟨t, h⟩ := hcon j hj.1 hj.2
        exact ⟨t, fun _ _ => h⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    choose f hf using hch
    have h1 : (Finset.Icc 1 (C + 1)).card ≤
        (S.support.filter (fun t => inBox N ((C + 2) * w) s0 t)).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro a ha
        have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
        obtain ⟨h1, h2, _⟩ := hf a ha'.1 ha'.2
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨h1, inBox_mono N _ _ (Nat.mul_le_mul_right w (by omega)) s0 _ h2⟩
      · intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
        obtain ⟨_, ha2, ha3⟩ := hf a ha'.1 ha'.2
        obtain ⟨_, hb2, hb3⟩ := hf b hb'.1 hb'.2
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · apply hb3
          rw [← hab]
          exact inBox_mono N _ _ (Nat.mul_le_mul_right w (by omega)) s0 _ ha2
        · apply ha3
          rw [hab]
          exact inBox_mono N _ _ (Nat.mul_le_mul_right w (by omega)) s0 _ hb2
    rw [Nat.card_Icc] at h1
    omega
  have hrN : j * w + w ≤ (C + 2) * w := by
    have : (j + 1) * w ≤ (C + 2) * w := Nat.mul_le_mul_right w (by omega)
    have e : (j + 1) * w = j * w + w := by ring
    omega
  rw [show (j + 1) * w = j * w + w from by ring] at hshell
  generalize j * w = r at hshell hrN
  -- the inner part of S
  set F : Finset (Fin k →₀ ℕ) := S.support.filter (fun t => inBox N r s0 t) with hF
  have hPSsum : P * S = ∑ t ∈ S.support, monomial t (coeff t S) * P := by
    conv_lhs => rw [S.as_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hRsum : E * expand N Q = ∑ s ∈ Q.support, monomial (N • s) (coeff s Q) * E := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [expand_monomial, mul_comm]
  have hL1 : ∀ t ∈ S.support, inBox N r s0 t → ∀ m, coeff m (monomial t (coeff t S) * P) ≠ 0 →
      ∀ i, N * s0 i ≤ m i + r ∧ m i ≤ N * s0 i + r + w := by
    intro t _ hbox m hm i
    obtain ⟨htm, hu⟩ := coeff_monomial_mul_ne t m _ P hm
    have a1 := hbox i
    have a2 := htm i
    have a3 := hwP _ hu i
    simp only [Finsupp.tsub_apply] at a3
    omega
  have hL2 : ∀ t ∈ S.support, ¬ inBox N r s0 t → ∀ m,
      coeff m (monomial t (coeff t S) * P) ≠ 0 →
      ¬ ∀ i, N * s0 i ≤ m i + r ∧ m i ≤ N * s0 i + r + w := by
    intro t ht hbox m hm hin
    obtain ⟨htm, hu⟩ := coeff_monomial_mul_ne t m _ P hm
    apply hbox
    apply hshell t ht
    intro i
    have a1 := hin i
    have a2 := htm i
    have a3 := hwP _ hu i
    simp only [Finsupp.tsub_apply] at a3
    omega
  have hR1 : ∀ m, coeff m (monomial (N • s0) (coeff s0 Q) * E) ≠ 0 →
      ∀ i, N * s0 i ≤ m i + r ∧ m i ≤ N * s0 i + r + w := by
    intro m hm i
    obtain ⟨hsm, hu⟩ := coeff_monomial_mul_ne _ m _ E hm
    have a2 := hsm i
    have a3 := hwE _ hu i
    simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at a2 a3
    omega
  have hR2 : ∀ s ∈ Q.support, s ≠ s0 → ∀ m, coeff m (monomial (N • s) (coeff s Q) * E) ≠ 0 →
      ¬ ∀ i, N * s0 i ≤ m i + r ∧ m i ≤ N * s0 i + r + w := by
    intro s _ hne m hm hin
    obtain ⟨hsm, hu⟩ := coeff_monomial_mul_ne _ m _ E hm
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ s0 i := by
      by_contra hcon
      push Not at hcon
      exact hne (Finsupp.ext hcon)
    have a1 := hin i
    have a2 := hsm i
    have a3 := hwE _ hu i
    simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul] at a2 a3
    rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
    · have h5 : N * (s i + 1) ≤ N * s0 i := Nat.mul_le_mul_left N hlt
      rw [mul_add_one] at h5
      omega
    · have h5 : N * (s0 i + 1) ≤ N * s i := Nat.mul_le_mul_left N hgt
      rw [mul_add_one] at h5
      omega
  have key : (∑ t ∈ F, monomial t (coeff t S) * P) = monomial (N • s0) (coeff s0 Q) * E := by
    ext m
    rw [coeff_sum]
    by_cases hm : ∀ i, N * s0 i ≤ m i + r ∧ m i ≤ N * s0 i + r + w
    · have e1 : ∑ t ∈ F, coeff m (monomial t (coeff t S) * P) =
          ∑ t ∈ S.support, coeff m (monomial t (coeff t S) * P) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro t ht htF
        by_contra h
        exact hL2 t ht (fun hb => htF (Finset.mem_filter.mpr ⟨ht, hb⟩)) m h hm
      have e2 : ∑ s ∈ Q.support, coeff m (monomial (N • s) (coeff s Q) * E) =
          coeff m (monomial (N • s0) (coeff s0 Q) * E) := by
        refine Finset.sum_eq_single s0 ?_ (fun h => absurd hs0 h)
        intro s hs hne
        by_contra h
        exact hR2 s hs hne m h hm
      rw [e1, ← coeff_sum, ← hPSsum, hPS, hRsum, coeff_sum, e2]
    · have e3 : coeff m (monomial (N • s0) (coeff s0 Q) * E) = 0 := by
        by_contra h
        exact hm (hR1 m h)
      rw [e3]
      refine Finset.sum_eq_zero ?_
      intro t ht
      by_contra h
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      exact hm (hL1 t ht1 ht2 m h)
  have hdvd : P ∣ monomial (N • s0) (coeff s0 Q) * E := by
    refine ⟨∑ t ∈ F, monomial t (coeff t S), ?_⟩
    rw [← key, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  rcases hter s0 with h | h | h
  · rw [h, show (monomial (N • s0) (-1 : ℤ) : MvPolynomial (Fin k) ℤ) = -monomial (N • s0) 1 from
      map_neg (monomial (N • s0)) 1, neg_mul, dvd_neg] at hdvd
    exact hE _ hdvd
  · exact absurd h (mem_support_iff.mp hs0)
  · rw [h] at hdvd
    exact hE _ hdvd

/-- Attack A: if `P` divides a nonzero ternary polynomial then every leading coefficient of `P`
is a unit; so a non-unit leading coefficient gives the property with `N = 1`. -/
theorem spaced_of_leadingCoeff (P : MvPolynomial (Fin k) ℤ) (m : MonomialOrder (Fin k))
    (h : ¬ IsUnit (m.leadingCoeff P)) : SpacedPolynomialProperty P := by
  refine ⟨1, Nat.one_pos, ?_⟩
  rintro Q hQ hter ⟨H, hH⟩
  rw [expand_one, AlgHom.id_apply] at hH
  apply h
  have h1 : m.leadingCoeff Q = m.leadingCoeff P * m.leadingCoeff H := by
    rw [hH, MonomialOrder.leadingCoeff_mul]
  have h2 : m.leadingCoeff Q ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mpr hQ
  have h3 : IsUnit (m.leadingCoeff Q) := by
    rw [Int.isUnit_iff]
    rcases hter (m.degree Q) with h' | h' | h'
    · right; exact h'
    · exact absurd h' h2
    · left; exact h'
  rw [h1] at h3
  exact isUnit_of_mul_isUnit_left h3
/-- an exponent as an integer vector -/
def iv (t : Fin k →₀ ℕ) : Fin k → ℤ := fun i => (t i : ℤ)

lemma iv_add (s t : Fin k →₀ ℕ) : iv (s + t) = iv s + iv t := by
  funext i
  simp [iv]

lemma iv_injective : Function.Injective (iv : (Fin k →₀ ℕ) → Fin k → ℤ) := by
  intro s t h
  ext i
  have h1 := congrFun h i
  simpa [iv] using h1

/-- pairing of a polynomial with a function on the integer lattice -/
noncomputable def pair (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ) (f : MvPolynomial (Fin k) ℤ) : ℂ :=
  ∑ t ∈ f.support, ((coeff t f : ℤ) : ℂ) * z (c - iv t)

lemma pair_eq_sum (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ) (f : MvPolynomial (Fin k) ℤ)
    (F : Finset (Fin k →₀ ℕ)) (hF : f.support ⊆ F) :
    pair z c f = ∑ t ∈ F, ((coeff t f : ℤ) : ℂ) * z (c - iv t) := by
  unfold pair
  refine Finset.sum_subset hF ?_
  intro t _ ht
  rw [notMem_support_iff.mp ht, Int.cast_zero, zero_mul]

lemma pair_add (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ) (f g : MvPolynomial (Fin k) ℤ) :
    pair z c (f + g) = pair z c f + pair z c g := by
  classical
  have h1 : (f + g).support ⊆ f.support ∪ g.support := MvPolynomial.support_add
  rw [pair_eq_sum z c (f + g) _ h1, pair_eq_sum z c f _ Finset.subset_union_left,
    pair_eq_sum z c g _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [coeff_add, Int.cast_add, add_mul]

lemma pair_zero (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ) :
    pair z c (0 : MvPolynomial (Fin k) ℤ) = 0 := by
  simp [pair]

lemma pair_monomial (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ) (t : Fin k →₀ ℕ) (a : ℤ) :
    pair z c (monomial t a) = (a : ℂ) * z (c - iv t) := by
  classical
  rw [pair_eq_sum z c (monomial t a) {t} support_monomial_subset]
  simp

lemma pair_sum {ι : Type*} (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ) (F : Finset ι)
    (g : ι → MvPolynomial (Fin k) ℤ) :
    pair z c (∑ i ∈ F, g i) = ∑ i ∈ F, pair z c (g i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [pair_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pair_add, ih]

/-- a `P`-harmonic function kills every multiple of `P` -/
lemma pair_mul_eq_zero (P : MvPolynomial (Fin k) ℤ) (z : (Fin k → ℤ) → ℂ)
    (hz : ∀ t : Fin k → ℤ, ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * z (t - iv u) = 0)
    (c : Fin k → ℤ) (H : MvPolynomial (Fin k) ℤ) : pair z c (P * H) = 0 := by
  have e1 : P * H = ∑ s ∈ H.support, ∑ u ∈ P.support,
      monomial (u + s) (coeff u P * coeff s H) := by
    conv_lhs => rw [P.as_sum, H.as_sum]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
    rw [monomial_mul]
  rw [e1, pair_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [pair_sum]
  have e2 : ∀ u ∈ P.support, pair z c (monomial (u + s) (coeff u P * coeff s H)) =
      ((coeff s H : ℤ) : ℂ) * (((coeff u P : ℤ) : ℂ) * z ((c - iv s) - iv u)) := by
    intro u _
    rw [pair_monomial, iv_add, Int.cast_mul]
    have e3 : c - (iv u + iv s) = c - iv s - iv u := by abel
    rw [e3]
    ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, hz, mul_zero]

lemma pair_expand (N : ℕ) (hN : 0 < N) (z : (Fin k → ℤ) → ℂ) (c : Fin k → ℤ)
    (Q : MvPolynomial (Fin k) ℤ) :
    pair z c (expand N Q) = ∑ s ∈ Q.support, ((coeff s Q : ℤ) : ℂ) * z (c - iv (N • s)) := by
  classical
  unfold pair
  rw [support_expand Q hN.ne', Finset.sum_image]
  · refine Finset.sum_congr rfl ?_
    intro s _
    rw [coeff_expand_smul N hN.ne']
  · intro a _ b _ h
    ext i
    have h1 := congrArg (fun f : Fin k →₀ ℕ => f i) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at h1
    exact Nat.eq_of_mul_eq_mul_left hN h1

/-- T4, the wave criterion. A `P`-harmonic function `z` on the integer lattice whose values
on the nonzero points of `N` times a closed half space are small against `z 0`. -/
theorem spaced_of_wave (P : MvPolynomial (Fin k) ℤ) (N : ℕ) (hN : 0 < N) (l : Fin k → ℝ)
    (z : (Fin k → ℤ) → ℂ)
    (hz : ∀ t : Fin k → ℤ, ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * z (t - iv u) = 0)
    (hs : ∀ F : Finset (Fin k → ℤ), (∀ v ∈ F, v ≠ 0 ∧ 0 ≤ ∑ i, l i * (v i : ℝ)) →
      ∑ v ∈ F, ‖z (fun i => (N : ℤ) * v i)‖ < ‖z 0‖) :
    SpacedPolynomialProperty P := by
  classical
  refine ⟨N, hN, ?_⟩
  intro Q hQ hter hdvd
  obtain ⟨H, hH⟩ := hdvd
  have hne : Q.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hQ (support_eq_empty.mp h)
  obtain ⟨s0, hs0, hmax⟩ :=
    Finset.exists_max_image Q.support (fun s : Fin k →₀ ℕ => ∑ i, l i * (s i : ℝ)) hne
  have h0 : pair z (iv (N • s0)) (expand N Q) = 0 := by
    rw [hH]
    exact pair_mul_eq_zero P z hz _ H
  rw [pair_expand N hN, ← Finset.add_sum_erase Q.support _ hs0, sub_self] at h0
  have hnorm : ∀ s ∈ Q.support, ‖((coeff s Q : ℤ) : ℂ)‖ = 1 := by
    intro s hs
    rcases hter s with h | h | h
    · rw [h]; simp
    · exact absurd h (mem_support_iff.mp hs)
    · rw [h]; simp
  have h1 : ‖z 0‖ ≤ ∑ s ∈ Q.support.erase s0, ‖z (iv (N • s0) - iv (N • s))‖ := by
    have h2 : ((coeff s0 Q : ℤ) : ℂ) * z 0 =
        -∑ s ∈ Q.support.erase s0, ((coeff s Q : ℤ) : ℂ) * z (iv (N • s0) - iv (N • s)) :=
      eq_neg_of_add_eq_zero_left h0
    have h3 : ‖z 0‖ = ‖((coeff s0 Q : ℤ) : ℂ) * z 0‖ := by
      rw [norm_mul, hnorm s0 hs0, one_mul]
    rw [h3, h2, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl ?_
    intro s hs
    rw [norm_mul, hnorm s (Finset.mem_of_mem_erase hs), one_mul]
  have h4 := hs ((Q.support.erase s0).image (fun s => iv s0 - iv s)) (by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    constructor
    · intro h
      have h5 : iv s0 = iv s := sub_eq_zero.mp h
      exact (Finset.ne_of_mem_erase hs) (iv_injective h5).symm
    · have h6 := hmax s (Finset.mem_of_mem_erase hs)
      have h7 : ∑ i, l i * (((iv s0 - iv s) i : ℤ) : ℝ) =
          ∑ i, l i * (s0 i : ℝ) - ∑ i, l i * (s i : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp only [iv, Pi.sub_apply]
        push_cast
        ring
      rw [h7]
      linarith)
  rw [Finset.sum_image] at h4
  · have h8 : ∀ s ∈ Q.support.erase s0,
        ‖z (fun i => (N : ℤ) * (iv s0 - iv s) i)‖ = ‖z (iv (N • s0) - iv (N • s))‖ := by
      intro s _
      congr 2
      funext i
      simp only [iv, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl h8] at h4
    exact absurd h1 (not_le.mpr h4)
  · intro a _ b _ h
    have h9 : iv a = iv b := by
      have := sub_right_injective h
      exact this
    exact iv_injective h9

/-- the one-dimensional weight `(1 + |n|)⁻²` -/
noncomputable def wt (n : ℤ) : ℝ := ((1 + |(n : ℝ)|)⁻¹) ^ 2

lemma wt_pos (n : ℤ) : 0 < wt n := by
  unfold wt
  positivity

lemma wt_summable : Summable wt := by
  have h1 : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  have h2 : Summable (fun n : ℤ => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => (wt_pos n).le) ?_ (h1.add h2)
  intro n
  by_cases hn : n = 0
  · subst hn
    simp [wt]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h3 : 0 < (n : ℝ) ^ 2 := by positivity
    have h4 : (n : ℝ) ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by
      nlinarith [abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
    simp only [wt, if_neg hn, add_zero, inv_pow]
    rw [one_div]
    exact inv_anti₀ h3 h4

lemma wt_mul_le (N : ℕ) (hN : 0 < N) (n : ℤ) : wt ((N : ℤ) * n) ≤ wt n := by
  unfold wt
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (0 : ℝ) < 1 + |(n : ℝ)| := by positivity
  have h2 : 1 + |(n : ℝ)| ≤ 1 + |(((N : ℤ) * n : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    nlinarith [abs_nonneg (n : ℝ)]
  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h1 h2) 2

lemma wt_mul_le' (N : ℕ) (hN : 0 < N) (n : ℤ) (hn : n ≠ 0) :
    wt ((N : ℤ) * n) ≤ 4 / (N : ℝ) ^ 2 * wt n := by
  unfold wt
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have h1 : (0 : ℝ) < (N : ℝ) * (1 + |(n : ℝ)|) / 2 := by positivity
  have h2 : (N : ℝ) * (1 + |(n : ℝ)|) / 2 ≤ 1 + |(((N : ℤ) * n : ℤ) : ℝ)| := by
    push_cast
    rw [abs_mul, abs_of_nonneg hN0.le]
    nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) (inv_anti₀ h1 h2) 2
  refine h3.trans (le_of_eq ?_)
  field_simp
  ring

/-- product weight on the lattice -/
noncomputable def wtk (v : Fin k → ℤ) : ℝ := ∏ i, wt (v i)

lemma wtk_mul_le (N : ℕ) (hN : 0 < N) (v : Fin k → ℤ) (hv : v ≠ 0) :
    wtk (fun i => (N : ℤ) * v i) ≤ 4 / (N : ℝ) ^ 2 * wtk v := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  unfold wtk
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      wt ((N : ℤ) * v i) ≤ (if i = i0 then 4 / (N : ℝ) ^ 2 else 1) * wt (v i) := by
    intro i _
    by_cases hi : i = i0
    · rw [if_pos hi]
      exact wt_mul_le' N hN (v i) (hi ▸ hi0)
    · rw [if_neg hi, one_mul]
      exact wt_mul_le N hN (v i)
  refine (Finset.prod_le_prod (fun i _ => (wt_pos _).le) h1).trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i0]
  simp

lemma sum_wtk_le (F : Finset (Fin k → ℤ)) : ∑ v ∈ F, wtk v ≤ (∑' n, wt n) ^ k := by
  classical
  have h1 : F ⊆ Fintype.piFinset (fun i : Fin k => F.image (fun v => v i)) := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_image_of_mem _ hv
  have h2 : ∑ v ∈ F, wtk v ≤
      ∑ v ∈ Fintype.piFinset (fun i : Fin k => F.image (fun v => v i)), wtk v :=
    Finset.sum_le_sum_of_subset_of_nonneg h1
      (fun v _ _ => Finset.prod_nonneg (fun i _ => (wt_pos _).le))
  refine h2.trans ?_
  unfold wtk
  rw [← Finset.prod_univ_sum]
  have h3 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ∑ n ∈ F.image (fun v => v i), wt n ≤ ∑' n, wt n := by
    intro i _
    exact wt_summable.sum_le_tsum _ (fun n _ => (wt_pos n).le)
  refine (Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun n _ => (wt_pos n).le)) h3).trans
    (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A function with product decay on a closed half space is small on a sparse sublattice. -/
theorem small_of_decay (l : Fin k → ℝ) (z : (Fin k → ℤ) → ℂ) (C : ℝ) (h0 : z 0 ≠ 0)
    (hd : ∀ t : Fin k → ℤ, t ≠ 0 → 0 ≤ ∑ i, l i * (t i : ℝ) → ‖z t‖ ≤ C * wtk t) :
    ∃ N : ℕ, 0 < N ∧ ∀ F : Finset (Fin k → ℤ),
      (∀ v ∈ F, v ≠ 0 ∧ 0 ≤ ∑ i, l i * (v i : ℝ)) →
      ∑ v ∈ F, ‖z (fun i => (N : ℤ) * v i)‖ < ‖z 0‖ := by
  classical
  set T : ℝ := ∑' n, wt n with hT
  have hz0 : 0 < ‖z 0‖ := norm_pos_iff.mpr h0
  have hTk : 0 ≤ T ^ k := pow_nonneg (tsum_nonneg (fun n => (wt_pos n).le)) k
  obtain ⟨N, hNgt⟩ := exists_nat_gt (4 * |C| * T ^ k / ‖z 0‖ + 1)
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 0 ≤ 4 * |C| * T ^ k / ‖z 0‖ := by positivity
    linarith
  have hN : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨N, hN, ?_⟩
  intro F hF
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h1 : ∀ v ∈ F, ‖z (fun i => (N : ℤ) * v i)‖ ≤ |C| * (4 / (N : ℝ) ^ 2) * wtk v := by
    intro v hv
    obtain ⟨hv0, hvl⟩ := hF v hv
    have ht0 : (fun i => (N : ℤ) * v i) ≠ 0 := by
      intro h
      apply hv0
      funext i
      have h2 := congrFun h i
      simp only [Pi.zero_apply] at h2
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exfalso
        have : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
        exact this h3
      · exact h3
    have htl : 0 ≤ ∑ i, l i * (((N : ℤ) * v i : ℤ) : ℝ) := by
      have h4 : ∑ i, l i * (((N : ℤ) * v i : ℤ) : ℝ) = (N : ℝ) * ∑ i, l i * (v i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        push_cast
        ring
      rw [h4]
      exact mul_nonneg hN0.le hvl
    have h5 := hd _ ht0 htl
    have h6 := wtk_mul_le N hN v hv0
    have h7 : 0 ≤ wtk (fun i => (N : ℤ) * v i) := Finset.prod_nonneg (fun i _ => (wt_pos _).le)
    calc ‖z (fun i => (N : ℤ) * v i)‖ ≤ C * wtk (fun i => (N : ℤ) * v i) := h5
      _ ≤ |C| * wtk (fun i => (N : ℤ) * v i) := mul_le_mul_of_nonneg_right (le_abs_self C) h7
      _ ≤ |C| * (4 / (N : ℝ) ^ 2 * wtk v) := mul_le_mul_of_nonneg_left h6 (abs_nonneg C)
      _ = |C| * (4 / (N : ℝ) ^ 2) * wtk v := by ring
  have h8 : ∑ v ∈ F, ‖z (fun i => (N : ℤ) * v i)‖ ≤ |C| * (4 / (N : ℝ) ^ 2) * T ^ k := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_wtk_le F) (by positivity)
  refine lt_of_le_of_lt h8 ?_
  have h9 : 4 * |C| * T ^ k / ‖z 0‖ < (N : ℝ) ^ 2 := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    linarith
  have h10 : 4 * |C| * T ^ k < (N : ℝ) ^ 2 * ‖z 0‖ := (div_lt_iff₀ hz0).mp h9
  have h11 : |C| * (4 / (N : ℝ) ^ 2) * T ^ k = 4 * |C| * T ^ k / (N : ℝ) ^ 2 := by
    field_simp
  rw [h11, div_lt_iff₀ (by positivity)]
  linarith


/-- `P` on the twisted monomial curve `x i = c i * s ^ m i`, as a function of `s`. -/
noncomputable def sub1 (P : MvPolynomial (Fin k) ℤ) (c : Fin k → ℂ) (m : Fin k → ℤ) (s : ℂ) : ℂ :=
  ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * ∏ i, (c i * s ^ m i) ^ u i

/- STEP A (analysis), proved below as `packet_of_root`. A zero `s0` off the unit circle of `P` on
one twisted monomial curve, on which `P` does not vanish identically, gives a wave packet for the
half space `m ⬝ t ≥ 0`: a function `z` on the integer lattice, not zero at the origin,
annihilated by `P` as a difference operator, with product decay on the half space.
With `c = c0 * exp (i θ)` and `μ` the multiplicity of `s0`, the packet `zpk` is the average over
`θ` near 0, against a smooth bump `a`, of `exp (-i θ ⬝ t)` times the circle integral round `s0`
of `(c0 * s ^ m) ^ (-t) * (s - s0) ^ (μ - 1) / P (c * s ^ m)`. Cauchy gives the annihilation
(`zpk_harmonic`); the value at the origin is close to the residue times the mass of the bump
(`zpk_zero_ne`); on the half space the power of `s` is bounded by one and the decay of Fourier
transforms of smooth compactly supported functions, uniform on the circle, gives the decay
(`zpk_decay`). -/

section StepA

open Complex Metric Topology MeasureTheory
open scoped FourierTransform Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma iteratedFDeriv_eq_zero_of_notMem (n : ℕ) (f : V → ℂ) (K : Set V) (hK : IsCompact K)
    (hzero : ∀ v, v ∉ K → f v = 0) (i : ℕ) (v : V) (hv : v ∉ K) : iteratedFDeriv ℝ i f v = 0 := by
  have h1 : tsupport f ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hzero x hxK)
  have h2 : v ∉ tsupport (iteratedFDeriv ℝ i f) :=
    fun h => hv (h1 (tsupport_iteratedFDeriv_subset i h))
  exact image_eq_zero_of_notMem_tsupport h2

theorem fourier_decay_bound (n : ℕ) (f : V → ℂ) (hf : ContDiff ℝ n f) (K : Set V)
    (hK : IsCompact K) (hzero : ∀ v, v ∉ K → f v = 0) (M : ℝ)
    (hM : ∀ i ≤ n, ∀ v, ‖iteratedFDeriv ℝ i f v‖ ≤ M) (w : V) :
    (1 + ‖w‖) ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * (1 + 2 ^ n) * (n + 1) * (M * (volume K).toReal) := by
  have hc : HasCompactSupport f := HasCompactSupport.intro hK hzero
  have hf' : ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) f := by exact_mod_cast hf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le n) 0)
  have hMV : 0 ≤ M * (volume K).toReal := mul_nonneg hM0 ENNReal.toReal_nonneg
  have hint : ∀ (k' n' : ℕ), (k' : ℕ∞) ≤ (0 : ℕ∞) → (n' : ℕ∞) ≤ (n : ℕ∞) →
      Integrable (fun v : V => ‖v‖ ^ k' * ‖iteratedFDeriv ℝ n' f v‖) := by
    intro k' n' hk' hn'
    have hk0 : k' = 0 := by simpa using hk'
    subst hk0
    simp only [pow_zero, one_mul]
    have hcont : Continuous (fun v : V => ‖iteratedFDeriv ℝ n' f v‖) :=
      (hf.continuous_iteratedFDeriv (by exact_mod_cast hn')).norm
    exact hcont.integrable_of_hasCompactSupport (hc.iteratedFDeriv n').norm
  have hterm : ∀ i ≤ n, ∫ v, ‖iteratedFDeriv ℝ i f v‖ ≤ M * (volume K).toReal := by
    intro i hi
    have h1 : ∫ v, ‖iteratedFDeriv ℝ i f v‖ = ∫ v in K, ‖iteratedFDeriv ℝ i f v‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
      intro v hv
      rw [iteratedFDeriv_eq_zero_of_notMem n f K hK hzero i v hv, norm_zero]
    rw [h1]
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure V)) (s := K)
      (f := fun v => ‖iteratedFDeriv ℝ i f v‖) (C := M) hK.measure_lt_top
      (fun v _ => by rw [norm_norm]; exact hM i hi v)
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, Measure.real] using h2)
  have key : ∀ j : ℕ, j ≤ n → ‖w‖ ^ j * ‖𝓕 f w‖ ≤
      2 ^ j * ((j + 1 : ℕ) * (M * (volume K).toReal)) := by
    intro j hj
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := n) (k := 0) (n := j)
      hf' hint le_rfl (by exact_mod_cast hj) w
    have h3 : ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (j + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ≤ (j + 1 : ℕ) * (M * (volume K).toReal) := by
      have h4 : ∀ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (j + 1),
          ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ≤ M * (volume K).toReal := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        have hp1 : p.1 = 0 := by omega
        rw [hp1]
        simp only [pow_zero, one_mul]
        exact hterm p.2 (by omega)
      have h5 := Finset.sum_le_card_nsmul _ _ _ h4
      rw [Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul] at h5
      simpa using h5
    have h6 : ‖w‖ ^ j * ‖𝓕 f w‖ ≤ 2 ^ j * ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (j + 1),
        ∫ v, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ := by
      simpa using h
    exact h6.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h0 : ‖𝓕 f w‖ ≤ (n + 1 : ℝ) * (M * (volume K).toReal) := by
    have h := key 0 (Nat.zero_le n)
    simp only [pow_zero, one_mul, zero_add, Nat.cast_one] at h
    have h7 : (1 : ℝ) * (M * (volume K).toReal) ≤ (n + 1 : ℝ) * (M * (volume K).toReal) :=
      mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hMV
    linarith
  have hn : ‖w‖ ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * ((n + 1 : ℝ) * (M * (volume K).toReal)) := by
    have h := key n le_rfl
    push_cast at h
    exact h
  have hF : 0 ≤ ‖𝓕 f w‖ := norm_nonneg _
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  have hpow : (1 + ‖w‖) ^ n ≤ 2 ^ n * (1 + ‖w‖ ^ n) := by
    rcases le_total ‖w‖ 1 with h | h
    · have h1 : (1 + ‖w‖) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      have h2 : (0 : ℝ) ≤ 2 ^ n * ‖w‖ ^ n := by positivity
      nlinarith
    · have h1 : (1 + ‖w‖) ^ n ≤ (2 * ‖w‖) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      rw [mul_pow] at h1
      have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
      nlinarith
  calc (1 + ‖w‖) ^ n * ‖𝓕 f w‖ ≤ 2 ^ n * (1 + ‖w‖ ^ n) * ‖𝓕 f w‖ :=
        mul_le_mul_of_nonneg_right hpow hF
    _ = 2 ^ n * (‖𝓕 f w‖ + ‖w‖ ^ n * ‖𝓕 f w‖) := by ring
    _ ≤ 2 ^ n * ((n + 1 : ℝ) * (M * (volume K).toReal) +
          2 ^ n * ((n + 1 : ℝ) * (M * (volume K).toReal))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = 2 ^ n * (1 + 2 ^ n) * (n + 1) * (M * (volume K).toReal) := by ring

/-- iterated derivatives in the first variable are bounded by the full ones -/
lemma norm_iteratedFDeriv_slice_le (n : ℕ) (g : V × ℝ → ℂ) (hg : ContDiff ℝ n g) (φ : ℝ)
    (i : ℕ) (hi : i ≤ n) (θ : V) :
    ‖iteratedFDeriv ℝ i (fun θ' : V => g (θ', φ)) θ‖ ≤ ‖iteratedFDeriv ℝ i g (θ, φ)‖ := by
  have hgb : ContDiff ℝ n (fun x : V × ℝ => g (x + ((0 : V), φ))) :=
    hg.comp (contDiff_id.add contDiff_const)
  have h1 : (fun θ' : V => g (θ', φ)) =
      (fun x : V × ℝ => g (x + ((0 : V), φ))) ∘ (ContinuousLinearMap.inl ℝ V ℝ) := by
    funext θ'
    simp
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.inl ℝ V ℝ) hgb θ
    (by exact_mod_cast hi), iteratedFDeriv_comp_add_right]
  have h2 : (ContinuousLinearMap.inl ℝ V ℝ) θ + ((0 : V), φ) = (θ, φ) := by simp
  rw [h2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h3 : ∏ _j : Fin i, ‖ContinuousLinearMap.inl ℝ V ℝ‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => ContinuousLinearMap.opNorm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ V ℝ)
  calc ‖iteratedFDeriv ℝ i g (θ, φ)‖ * ∏ _j : Fin i, ‖ContinuousLinearMap.inl ℝ V ℝ‖
      ≤ ‖iteratedFDeriv ℝ i g (θ, φ)‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i g (θ, φ)‖ := mul_one _

/-- uniform Fourier decay for a jointly smooth family with common compact support -/
theorem param_decay (n : ℕ) (g : V × ℝ → ℂ) (hg : ContDiff ℝ n g) (K : Set V) (hK : IsCompact K)
    (hzero : ∀ θ φ, θ ∉ K → g (θ, φ) = 0) (a b : ℝ) :
    ∃ C : ℝ, ∀ φ ∈ Set.Icc a b, ∀ w : V,
      (1 + ‖w‖) ^ n * ‖𝓕 (fun θ : V => g (θ, φ)) w‖ ≤ C := by
  have hcont : Continuous (fun x : V × ℝ => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i g x‖) := by
    refine continuous_finsetSum _ (fun i hi => ?_)
    have hi' : i ≤ n := by
      rw [Finset.mem_range] at hi
      omega
    exact (hg.continuous_iteratedFDeriv (by exact_mod_cast hi')).norm
  obtain ⟨M, hMb⟩ := (hK.prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨2 ^ n * (1 + 2 ^ n) * (n + 1) * (max M 0 * (volume K).toReal), ?_⟩
  intro φ hφ w
  have hf : ContDiff ℝ n (fun θ : V => g (θ, φ)) := hg.comp (contDiff_id.prodMk contDiff_const)
  refine fourier_decay_bound n _ hf K hK (fun θ hθ => hzero θ φ hθ) (max M 0) ?_ w
  intro i hi θ
  by_cases hθ : θ ∈ K
  · have h1 := norm_iteratedFDeriv_slice_le n g hg φ i hi θ
    have h2 := hMb (θ, φ) ⟨hθ, hφ⟩
    have h3 : ‖iteratedFDeriv ℝ i g (θ, φ)‖ ≤
        ∑ j ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ j g (θ, φ)‖ :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j g (θ, φ)‖)
        (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    rw [Real.norm_eq_abs] at h2
    exact h1.trans (h3.trans ((le_abs_self _).trans (h2.trans (le_max_left _ _))))
  · rw [iteratedFDeriv_eq_zero_of_notMem n _ K hK (fun θ hθ => hzero θ φ hθ) i θ hθ, norm_zero]
    exact le_max_right _ _

theorem residue_ne_zero (f : ℂ → ℂ) (s0 : ℂ) (hf : AnalyticAt ℂ f s0) (h0 : f s0 = 0)
    (hne : ¬ ∀ᶠ s in 𝓝 s0, f s = 0) (r : ℝ) (hr : 0 < r) :
    ∃ (μ : ℕ) (ε : ℝ), 0 < μ ∧ 0 < ε ∧ ε < r ∧ (∀ s ∈ sphere s0 ε, f s ≠ 0) ∧
      (∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / f s) ≠ 0 := by
  obtain ⟨μ, q, hq_an, hq0, hfq⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hμ : 0 < μ := by
    rcases Nat.eq_zero_or_pos μ with h | h
    · exfalso
      have h1 := hfq.self_of_nhds
      rw [h, pow_zero, one_smul, h0] at h1
      exact hq0 h1.symm
    · exact h
  have hq_ev : ∀ᶠ s in 𝓝 s0, AnalyticAt ℂ q s := hq_an.eventually_analyticAt
  have hq_ne : ∀ᶠ s in 𝓝 s0, q s ≠ 0 := hq_an.continuousAt.eventually_ne hq0
  obtain ⟨ε1, hε1, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hfq.and (hq_ev.and hq_ne))
  set ε : ℝ := min ε1 r / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hεr : ε < r := by
    have : min ε1 r ≤ r := min_le_right _ _
    linarith
  have hε1' : ε < ε1 := by
    have : min ε1 r ≤ ε1 := min_le_left _ _
    linarith
  have hsub : closedBall s0 ε ⊆ ball s0 ε1 := closedBall_subset_ball hε1'
  refine ⟨μ, ε, hμ, hεpos, hεr, ?_, ?_⟩
  · intro s hs
    have hs' : s ∈ ball s0 ε1 := hsub (sphere_subset_closedBall hs)
    obtain ⟨h1, -, h3⟩ := hball s hs'
    rw [h1, smul_eq_mul]
    have hss : s - s0 ≠ 0 := by
      intro h
      have : dist s s0 = ε := hs
      rw [dist_eq_norm, h, norm_zero] at this
      linarith
    exact mul_ne_zero (pow_ne_zero μ hss) h3
  · have hcongr : (∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / f s) =
        ∮ s in C(s0, ε), (s - s0)⁻¹ • (q s)⁻¹ := by
      refine circleIntegral.integral_congr hεpos.le ?_
      intro s hs
      have hs' : s ∈ ball s0 ε1 := hsub (sphere_subset_closedBall hs)
      obtain ⟨h1, -, h3⟩ := hball s hs'
      have hss : s - s0 ≠ 0 := by
        intro h
        have : dist s s0 = ε := hs
        rw [dist_eq_norm, h, norm_zero] at this
        linarith
      simp only [smul_eq_mul]
      rw [h1, smul_eq_mul]
      have hpow : (s - s0) ^ μ = (s - s0) ^ (μ - 1) * (s - s0) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow]
      field_simp
    rw [hcongr]
    have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (R := ε) (c := s0) (w := s0) (f := fun s => (q s)⁻¹) (s := ∅) Set.countable_empty
      (mem_ball_self hεpos)
      (by
        intro s hs
        obtain ⟨-, h2, h3⟩ := hball s (hsub hs)
        exact (h2.continuousAt.inv₀ h3).continuousWithinAt)
      (by
        intro s hs
        obtain ⟨-, h2, h3⟩ := hball s (hsub (ball_subset_closedBall hs.1))
        exact h2.differentiableAt.inv h3)
    rw [hcauchy]
    simp only [smul_eq_mul]
    refine mul_ne_zero ?_ (inv_ne_zero hq0)
    simp [Real.pi_ne_zero]

/-- the point `c0 * exp (i θ)` of the torus -/
noncomputable def cth (c0 : Fin k → ℂ) (θ : EuclideanSpace ℝ (Fin k)) : Fin k → ℂ :=
  fun i => c0 i * Complex.exp (Complex.I * ((θ i : ℝ) : ℂ))

/-- `P` on the curve through `c0 * exp (i θ)`, as a function of `(θ, s)` -/
noncomputable def pj (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (x : EuclideanSpace ℝ (Fin k) × ℂ) : ℂ :=
  sub1 P (cth c0 x.1) m x.2

lemma cth_zero (c0 : Fin k → ℂ) : cth c0 0 = c0 := by
  funext i
  simp [cth]

lemma pj_zero (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ) (s : ℂ) :
    pj P c0 m (0, s) = sub1 P c0 m s := by
  simp [pj, cth_zero]

lemma zpow_contDiffAt {n : WithTop ℕ∞} (j : ℤ) (x : EuclideanSpace ℝ (Fin k) × ℂ)
    (hx : x.2 ≠ 0) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin k) × ℂ => y.2 ^ j) x := by
  cases j with
  | ofNat a =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact contDiffAt_snd.pow a
  | negSucc a =>
    simp only [zpow_negSucc]
    exact (contDiffAt_snd.pow (a + 1)).inv (pow_ne_zero _ hx)

lemma pj_contDiffAt {n : WithTop ℕ∞} (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ)
    (m : Fin k → ℤ) (x : EuclideanSpace ℝ (Fin k) × ℂ) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ n (pj P c0 m) x := by
  unfold pj sub1 cth
  refine ContDiffAt.sum (fun u _ => ?_)
  refine contDiffAt_const.mul ?_
  refine contDiffAt_prod (fun i _ => ?_)
  refine ContDiffAt.pow ?_ (u i)
  refine ContDiffAt.mul (contDiffAt_const.mul ?_) (zpow_contDiffAt (m i) x hx)
  refine Complex.contDiff_exp.contDiffAt.comp x ?_
  refine contDiffAt_const.mul ?_
  have h0 : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin k) × ℂ => (y.1 i : ℝ)) := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) i).contDiff (n := n)).comp
      (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k)) (F := ℂ) (n := n))
    exact h
  have h1 : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin k) × ℂ => ((y.1 i : ℝ) : ℂ)) := by
    have h := (Complex.ofRealCLM.contDiff (n := n)).comp h0
    exact h
  exact h1.contDiffAt

lemma zpow_contDiffAt_complex {n : WithTop ℕ∞} (j : ℤ) (s : ℂ) (hs : s ≠ 0) :
    ContDiffAt ℂ n (fun y : ℂ => y ^ j) s := by
  cases j with
  | ofNat a =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact contDiffAt_id.pow a
  | negSucc a =>
    simp only [zpow_negSucc]
    exact (contDiffAt_id.pow (a + 1)).inv (pow_ne_zero _ hs)

lemma sub1_analyticAt (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ) (s : ℂ)
    (hs : s ≠ 0) : AnalyticAt ℂ (sub1 P c0 m) s := by
  have h : ContDiffAt ℂ ⊤ (sub1 P c0 m) s := by
    unfold sub1
    refine ContDiffAt.sum (fun u _ => ?_)
    refine contDiffAt_const.mul ?_
    refine contDiffAt_prod (fun i _ => ?_)
    refine ContDiffAt.pow ?_ (u i)
    exact contDiffAt_const.mul (zpow_contDiffAt_complex (m i) s hs)
  exact h.analyticAt

/-- not locally zero at any nonzero point, if nonzero at one nonzero point -/
lemma sub1_not_eventually_zero (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (s0 s1 : ℂ) (hs0 : s0 ≠ 0) (hs1 : s1 ≠ 0) (hne : sub1 P c0 m s1 ≠ 0) :
    ¬ ∀ᶠ s in 𝓝 s0, sub1 P c0 m s = 0 := by
  intro h
  have han : AnalyticOnNhd ℂ (sub1 P c0 m) {(0 : ℂ)}ᶜ :=
    fun s hs => sub1_analyticAt P c0 m s hs
  have hconn : IsPreconnected ({(0 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn (z₀ := s0) hs0 h
  exact hne (this hs1)

/-- for `θ` near `0` the function has no zero on the circle and its inverse is close to the
inverse at `θ = 0`, uniformly on the circle -/
theorem good_nhds (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ) (s0 : ℂ)
    (ε : ℝ) (hne : ∀ s ∈ sphere s0 ε, sub1 P c0 m s ≠ 0) (hs0 : ∀ s ∈ sphere s0 ε, s ≠ 0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), ∀ s ∈ sphere s0 ε,
      pj P c0 m (θ, s) ≠ 0 ∧ ‖(pj P c0 m (θ, s))⁻¹ - (sub1 P c0 m s)⁻¹‖ < η := by
  refine (isCompact_sphere s0 ε).eventually_forall_of_forall_eventually ?_
  intro s hs
  have hcont : ContinuousAt (pj P c0 m) ((0 : EuclideanSpace ℝ (Fin k)), s) :=
    (pj_contDiffAt (n := 0) P c0 m (0, s) (hs0 s hs)).continuousAt
  have hval : pj P c0 m ((0 : EuclideanSpace ℝ (Fin k)), s) ≠ 0 := by
    rw [pj_zero]; exact hne s hs
  have h1 : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin k)), s), pj P c0 m z ≠ 0 :=
    hcont.eventually_ne hval
  have hcont2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin k) × ℂ =>
      pj P c0 m ((0 : EuclideanSpace ℝ (Fin k)), z.2)) ((0 : EuclideanSpace ℝ (Fin k)), s) := by
    have hmap : ContinuousAt (fun z : EuclideanSpace ℝ (Fin k) × ℂ =>
        ((0 : EuclideanSpace ℝ (Fin k)), z.2)) ((0 : EuclideanSpace ℝ (Fin k)), s) :=
      (continuous_const.prodMk continuous_snd).continuousAt
    exact ContinuousAt.comp (g := pj P c0 m) hcont hmap
  have hh : ContinuousAt (fun z : EuclideanSpace ℝ (Fin k) × ℂ =>
      ‖(pj P c0 m z)⁻¹ - (pj P c0 m ((0 : EuclideanSpace ℝ (Fin k)), z.2))⁻¹‖)
      ((0 : EuclideanSpace ℝ (Fin k)), s) :=
    ((hcont.inv₀ hval).sub (hcont2.inv₀ hval)).norm
  have h2 : ∀ᶠ z in 𝓝 ((0 : EuclideanSpace ℝ (Fin k)), s),
      ‖(pj P c0 m z)⁻¹ - (pj P c0 m ((0 : EuclideanSpace ℝ (Fin k)), z.2))⁻¹‖ < η :=
    hh.eventually_lt continuousAt_const (by simpa using hη)
  filter_upwards [h1, h2] with z hz1 hz2
  refine ⟨hz1, ?_⟩
  rw [pj_zero] at hz2
  exact hz2


/-- frequency of the lattice point `t` -/
noncomputable def lv (t : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  (2 * Real.pi)⁻¹ • WithLp.toLp 2 (fun i => (t i : ℝ))

lemma lv_apply (t : Fin k → ℤ) (i : Fin k) : lv t i = (2 * Real.pi)⁻¹ * (t i : ℝ) := by
  simp [lv]

lemma one_add_le (t : Fin k → ℤ) (i : Fin k) :
    (1 + |(t i : ℝ)|) / (2 * Real.pi) ≤ 1 + ‖lv t‖ := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hpos : (0 : ℝ) < 2 * Real.pi := by linarith
  have h1 : ‖lv t i‖ ≤ ‖lv t‖ := PiLp.norm_apply_le (lv t) i
  rw [lv_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at h1
  have h2 : (1 : ℝ) / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one hpos]; exact hpi
  have h3 : (1 + |(t i : ℝ)|) / (2 * Real.pi) =
      1 / (2 * Real.pi) + (2 * Real.pi)⁻¹ * |(t i : ℝ)| := by
    field_simp
  rw [h3]
  linarith

/-- decay in the frequency norm gives the product decay of the summation lemma -/
lemma lattice_of_decay (C : ℝ) (F : ℂ) (t : Fin k → ℤ)
    (h : (1 + ‖lv t‖) ^ (2 * k) * ‖F‖ ≤ C) : ‖F‖ ≤ C * (2 * Real.pi) ^ (2 * k) * wtk t := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  set D : ℝ := ∏ i : Fin k, ((1 + |(t i : ℝ)|) / (2 * Real.pi)) ^ 2 with hD
  have hDpos : 0 < D := Finset.prod_pos (fun i _ => by positivity)
  have hDle : D ≤ (1 + ‖lv t‖) ^ (2 * k) := by
    have h1 : D ≤ ∏ _i : Fin k, (1 + ‖lv t‖) ^ 2 :=
      Finset.prod_le_prod (fun i _ => by positivity)
        (fun i _ => pow_le_pow_left₀ (by positivity) (one_add_le t i) 2)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at h1
    exact h1
  have hF : 0 ≤ ‖F‖ := norm_nonneg _
  have h2 : D * ‖F‖ ≤ C := (mul_le_mul_of_nonneg_right hDle hF).trans h
  have hDinv : D⁻¹ = (2 * Real.pi) ^ (2 * k) * wtk t := by
    rw [hD, ← Finset.prod_inv_distrib]
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (((1 + |(t i : ℝ)|) / (2 * Real.pi)) ^ 2)⁻¹ = (2 * Real.pi) ^ 2 * wt (t i) := by
      intro i _
      have : (0 : ℝ) < 1 + |(t i : ℝ)| := by positivity
      unfold wt
      field_simp
    rw [Finset.prod_congr rfl h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    rfl
  calc ‖F‖ = D * ‖F‖ * D⁻¹ := by field_simp
    _ ≤ C * D⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hDpos.le)
    _ = C * (2 * Real.pi) ^ (2 * k) * wtk t := by rw [hDinv]; ring

/-- The Fourier transform at `lv t` is the integral against `exp (-i θ ⬝ t)`. -/
lemma fourier_lv (f : EuclideanSpace ℝ (Fin k) → ℂ) (t : Fin k → ℤ) :
    𝓕 f (lv t) = ∫ v : EuclideanSpace ℝ (Fin k),
      Complex.exp (-(Complex.I * ∑ i, ((v i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) * f v := by
  rw [Real.fourier_eq']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  congr 2
  have hpos : (2 * Real.pi) ≠ 0 := by nlinarith [Real.pi_gt_three]
  have h1 : inner ℝ v (lv t) = (2 * Real.pi)⁻¹ * ∑ i, v i * (t i : ℝ) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lv_apply]
    simp
    ring
  rw [h1]
  push_cast
  field_simp

/-- the smooth family `a θ / P (c0 * exp (i θ) * s ^ m)` with `s` on the circle -/
noncomputable def gfam (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin k) × ℝ) : ℂ :=
  ((a x.1 : ℝ) : ℂ) / pj P c0 m (x.1, circleMap s0 ε x.2)

lemma gfam_zero (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ)
    (hsupp : ∀ θ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' → a θ = 0)
    (θ : EuclideanSpace ℝ (Fin k)) (φ : ℝ)
    (hθ : θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r') :
    gfam P c0 m a s0 ε (θ, φ) = 0 := by
  simp [gfam, hsupp θ hθ]

lemma gfam_contDiff {n : WithTop ℕ∞} (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ)
    (m : Fin k → ℤ) (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r r' : ℝ)
    (ha : ContDiff ℝ n a) (hr : r' < r) (hε : 0 ≤ ε)
    (hsupp : ∀ θ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' → a θ = 0)
    (hs : ∀ s ∈ sphere s0 ε, s ≠ 0)
    (hgood : ∀ θ ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, ∀ s ∈ sphere s0 ε,
      pj P c0 m (θ, s) ≠ 0) :
    ContDiff ℝ n (gfam P c0 m a s0 ε) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.1 ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r
  · have hS : circleMap s0 ε x.2 ∈ sphere s0 ε := circleMap_mem_sphere s0 hε x.2
    have h1 : ContDiffAt ℝ n
        (fun y : EuclideanSpace ℝ (Fin k) × ℝ => ((a y.1 : ℝ) : ℂ)) x := by
      have h0 : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin k) × ℝ => a y.1) :=
        ha.comp (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k)) (F := ℝ) (n := n))
      have h := (Complex.ofRealCLM.contDiff (n := n)).comp h0
      exact h.contDiffAt
    have h2 : ContDiffAt ℝ n ((pj P c0 m) ∘ (fun y : EuclideanSpace ℝ (Fin k) × ℝ =>
        (y.1, circleMap s0 ε y.2))) x := by
      have hmap : ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin k) × ℝ =>
          (y.1, circleMap s0 ε y.2)) :=
        contDiff_fst.prodMk ((contDiff_circleMap s0 ε).comp contDiff_snd)
      exact ContDiffAt.comp (g := pj P c0 m) x
        (pj_contDiffAt P c0 m (x.1, circleMap s0 ε x.2) (hs _ hS)) hmap.contDiffAt
    have h3 := h1.mul (h2.inv (hgood x.1 hx _ hS))
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [gfam, div_eq_mul_inv]
  · have hx' : x.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' := by
      intro h
      apply hx
      exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp h) hr)
    have hopen : {y : EuclideanSpace ℝ (Fin k) × ℝ |
        y.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r'} ∈ 𝓝 x :=
      ((isClosed_closedBall.preimage continuous_fst).isOpen_compl).mem_nhds hx'
    have hev : gfam P c0 m a s0 ε =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen] with y hy
      simp [gfam, hsupp y.1 hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma prod_zpow_eq_zpow_sum {ι : Type*} (x : ℝ) (hx : x ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hx, ih]

/-- the part of the character that does not depend on `θ` -/
noncomputable def cst (c0 : Fin k → ℂ) (m : Fin k → ℤ) (s : ℂ) (t : Fin k → ℤ) : ℂ :=
  ∏ i, (c0 i * s ^ m i) ^ (-(t i))

lemma norm_cst_le (c0 : Fin k → ℂ) (m : Fin k → ℤ) (hc : ∀ i, ‖c0 i‖ = 1) (s : ℂ)
    (hs : 1 ≤ ‖s‖) (t : Fin k → ℤ) (ht : 0 ≤ ∑ i, m i * t i) : ‖cst c0 m s t‖ ≤ 1 := by
  unfold cst
  rw [norm_prod]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      ‖(c0 i * s ^ m i) ^ (-(t i))‖ = ‖s‖ ^ (m i * (-(t i))) := by
    intro i _
    rw [norm_zpow, norm_mul, hc i, one_mul, norm_zpow, zpow_mul]
  have hs0 : ‖s‖ ≠ 0 := by linarith
  rw [Finset.prod_congr rfl h1, prod_zpow_eq_zpow_sum ‖s‖ hs0]
  have h2 : ∑ i, m i * (-(t i)) ≤ 0 := by
    have : ∑ i, m i * (-(t i)) = -∑ i, m i * t i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linarith
  exact zpow_le_one_of_nonpos₀ hs h2

lemma yprod_eq (c0 : Fin k → ℂ) (m : Fin k → ℤ) (θ : EuclideanSpace ℝ (Fin k)) (s : ℂ)
    (t : Fin k → ℤ) :
    ∏ i, (cth c0 θ i * s ^ m i) ^ (-(t i)) =
      cst c0 m s t * Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) := by
  unfold cst cth
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      (c0 i * Complex.exp (Complex.I * ((θ i : ℝ) : ℂ)) * s ^ m i) ^ (-(t i)) =
        (c0 i * s ^ m i) ^ (-(t i)) *
          Complex.exp (((-(t i) : ℤ) : ℂ) * (Complex.I * ((θ i : ℝ) : ℂ))) := by
    intro i _
    rw [Complex.exp_int_mul, ← mul_zpow]
    congr 1
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- the wave packet of step A -/
noncomputable def zpk (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ) (μ : ℕ) (t : Fin k → ℤ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ φ in (0 : ℝ)..2 * π,
    deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
      ∫ θ : EuclideanSpace ℝ (Fin k),
        (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) * gfam P c0 m a s0 ε (θ, φ)

lemma inner_eq (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ) (φ : ℝ) (t : Fin k → ℤ) :
    ∫ θ : EuclideanSpace ℝ (Fin k),
        (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) * gfam P c0 m a s0 ε (θ, φ) =
      cst c0 m (circleMap s0 ε φ) t *
        𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv t) := by
  rw [fourier_lv, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only []
  rw [yprod_eq]
  ring

lemma norm_weight (s0 : ℂ) (ε : ℝ) (hε : 0 < ε) (μ : ℕ) (φ : ℝ) :
    ‖deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1)‖ = ε * ε ^ (μ - 1) := by
  rw [norm_mul, norm_pow, deriv_circleMap, circleMap_sub_center, norm_mul, Complex.norm_I,
    mul_one, norm_circleMap_zero, abs_of_pos hε]

theorem zpk_decay (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ) (μ : ℕ) (hc : ∀ i, ‖c0 i‖ = 1)
    (hε : 0 < ε) (hS1 : ∀ s ∈ sphere s0 ε, 1 ≤ ‖s‖)
    (hg : ContDiff ℝ ((2 * k : ℕ)) (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0) :
    ∃ C : ℝ, ∀ t : Fin k → ℤ, 0 ≤ ∑ i, (m i : ℝ) * (t i : ℝ) →
      ‖zpk P c0 m a s0 ε μ t‖ ≤ C * wtk t := by
  obtain ⟨C0, hC0⟩ := param_decay (2 * k) (gfam P c0 m a s0 ε) hg
    (closedBall (0 : EuclideanSpace ℝ (Fin k)) r') (isCompact_closedBall _ _) hzero 0 (2 * π)
  have hpi : (0 : ℝ) < 2 * π := by positivity
  refine ⟨ε * ε ^ (μ - 1) * (C0 * (2 * Real.pi) ^ (2 * k)), ?_⟩
  intro t ht
  have ht' : 0 ≤ ∑ i, m i * t i := by exact_mod_cast ht
  have hbound : ∀ φ ∈ Set.uIoc (0 : ℝ) (2 * π),
      ‖deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
        ∫ θ : EuclideanSpace ℝ (Fin k),
          (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) *
            gfam P c0 m a s0 ε (θ, φ)‖ ≤
        ε * ε ^ (μ - 1) * (C0 * (2 * Real.pi) ^ (2 * k) * wtk t) := by
    intro φ hφ
    rw [Set.uIoc_of_le hpi.le] at hφ
    have hφ' : φ ∈ Set.Icc (0 : ℝ) (2 * π) := Set.Ioc_subset_Icc_self hφ
    rw [norm_mul, norm_weight s0 ε hε μ φ, inner_eq, norm_mul]
    have h1 := norm_cst_le c0 m hc (circleMap s0 ε φ)
      (hS1 _ (circleMap_mem_sphere s0 hε.le φ)) t ht'
    have h2 := lattice_of_decay C0 _ t (hC0 φ hφ' (lv t))
    have h3 : 0 ≤ ‖𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv t)‖ :=
      norm_nonneg _
    have h4 : ‖cst c0 m (circleMap s0 ε φ) t‖ *
        ‖𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv t)‖ ≤
        C0 * (2 * Real.pi) ^ (2 * k) * wtk t := by
      calc _ ≤ 1 * ‖𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv t)‖ :=
            mul_le_mul_of_nonneg_right h1 h3
        _ ≤ C0 * (2 * Real.pi) ^ (2 * k) * wtk t := by rw [one_mul]; exact h2
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  unfold zpk
  rw [norm_mul]
  have hnorm : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one]
    simp [abs_of_pos Real.pi_pos]
  rw [hnorm]
  have h5 : |2 * π - 0| = 2 * π := by rw [sub_zero, abs_of_pos hpi]
  rw [h5] at hint
  calc (2 * π)⁻¹ * ‖∫ φ in (0 : ℝ)..2 * π,
        deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
          ∫ θ : EuclideanSpace ℝ (Fin k),
            (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) *
              gfam P c0 m a s0 ε (θ, φ)‖
      ≤ (2 * π)⁻¹ * (ε * ε ^ (μ - 1) * (C0 * (2 * Real.pi) ^ (2 * k) * wtk t) * (2 * π)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ε * ε ^ (μ - 1) * (C0 * (2 * Real.pi) ^ (2 * k)) * wtk t := by
        field_simp

lemma ekern_continuous (t : Fin k → ℤ) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin k) =>
      Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ)))) := by
  have h : ∀ i : Fin k, Continuous (fun θ : EuclideanSpace ℝ (Fin k) => ((θ i : ℝ) : ℂ)) :=
    fun i => Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin k) i).continuous
  have h2 : Continuous (fun θ : EuclideanSpace ℝ (Fin k) =>
      ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ)) :=
    continuous_finsetSum _ (fun i _ => (h i).mul continuous_const)
  exact Complex.continuous_exp.comp (continuous_const.mul h2).neg

lemma term_integrable (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ)
    (hg : Continuous (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0)
    (f : EuclideanSpace ℝ (Fin k) → ℂ) (hf : Continuous f) (φ : ℝ) :
    Integrable (fun θ : EuclideanSpace ℝ (Fin k) => f θ * gfam P c0 m a s0 ε (θ, φ)) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin k) =>
      f θ * gfam P c0 m a s0 ε (θ, φ)) :=
    hf.mul (hg.comp (continuous_id.prodMk continuous_const))
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r')
      fun θ hθ => ?_)
  simp [hzero θ φ hθ]

lemma fint_continuous (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ)
    (hg : Continuous (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0) (t : Fin k → ℤ) :
    Continuous (fun φ : ℝ =>
      𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv t)) := by
  have he := ekern_continuous (k := k) t
  have hu : Continuous (Function.uncurry (fun (φ : ℝ) (θ : EuclideanSpace ℝ (Fin k)) =>
      Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) *
        gfam P c0 m a s0 ε (θ, φ))) :=
    (he.comp continuous_snd).mul (hg.comp (continuous_snd.prodMk continuous_fst))
  have h1 := continuous_parametric_integral_of_continuous (μ := volume) hu
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r')
  refine h1.congr fun φ => ?_
  rw [fourier_lv]
  exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun θ hθ => by rw [hzero θ φ hθ, mul_zero])

lemma cst_differentiableAt (c0 : Fin k → ℂ) (m : Fin k → ℤ) (hc0 : ∀ i, c0 i ≠ 0) (s : ℂ)
    (hs : s ≠ 0) (t : Fin k → ℤ) : DifferentiableAt ℂ (fun s : ℂ => cst c0 m s t) s := by
  unfold cst
  refine DifferentiableAt.fun_finsetProd (𝕜 := ℂ) (u := Finset.univ)
    (f := fun (i : Fin k) (s : ℂ) => (c0 i * s ^ m i) ^ (-(t i))) (fun i _ => ?_)
  exact ((differentiableAt_id.zpow (Or.inl hs)).const_mul (c0 i)).zpow
    (Or.inl (mul_ne_zero (hc0 i) (zpow_ne_zero _ hs)))

lemma cst_circle_continuous (c0 : Fin k → ℂ) (m : Fin k → ℤ) (hc0 : ∀ i, c0 i ≠ 0) (s0 : ℂ)
    (ε : ℝ) (hSne : ∀ φ : ℝ, circleMap s0 ε φ ≠ 0) (t : Fin k → ℤ) :
    Continuous (fun φ : ℝ => cst c0 m (circleMap s0 ε φ) t) := by
  rw [continuous_iff_continuousAt]
  intro φ
  exact ContinuousAt.comp (f := circleMap s0 ε) (g := fun s : ℂ => cst c0 m s t)
    (cst_differentiableAt c0 m hc0 _ (hSne φ) t).continuousAt
    (continuous_circleMap s0 ε).continuousAt

lemma sum_point (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ) (hc0 : ∀ i, c0 i ≠ 0) (φ : ℝ)
    (hS : circleMap s0 ε φ ≠ 0)
    (hgood : ∀ θ, a θ ≠ 0 → pj P c0 m (θ, circleMap s0 ε φ) ≠ 0) (t : Fin k → ℤ)
    (θ : EuclideanSpace ℝ (Fin k)) :
    ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
      ((∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i))) *
        gfam P c0 m a s0 ε (θ, φ)) =
    (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) * ((a θ : ℝ) : ℂ) := by
  have hY : ∀ i, cth c0 θ i * circleMap s0 ε φ ^ m i ≠ 0 := fun i =>
    mul_ne_zero (mul_ne_zero (hc0 i) (Complex.exp_ne_zero _)) (zpow_ne_zero _ hS)
  have h1 : ∀ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
      ((∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i))) *
        gfam P c0 m a s0 ε (θ, φ)) =
      (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) * gfam P c0 m a s0 ε (θ, φ) *
        (((coeff u P : ℤ) : ℂ) * ∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ u i) := by
    intro u _
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i)) =
          (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i)) *
            (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ u i := by
      intro i _
      rw [← zpow_natCast, ← zpow_add₀ (hY i)]
      congr 1
      show -(t i - (u i : ℤ)) = -(t i) + (u i : ℤ)
      ring
    rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have h3 : ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
      ∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ u i = pj P c0 m (θ, circleMap s0 ε φ) := rfl
  rw [h3]
  unfold gfam
  dsimp only
  by_cases ha : a θ = 0
  · simp [ha]
  · have hp := hgood θ ha
    field_simp

lemma sum_inner (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ)
    (hg : Continuous (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0)
    (hc0 : ∀ i, c0 i ≠ 0) (φ : ℝ) (hS : circleMap s0 ε φ ≠ 0)
    (hgood : ∀ θ, a θ ≠ 0 → pj P c0 m (θ, circleMap s0 ε φ) ≠ 0) (t : Fin k → ℤ) :
    ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
      (cst c0 m (circleMap s0 ε φ) (t - iv u) *
        𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv (t - iv u))) =
    cst c0 m (circleMap s0 ε φ) t *
      ∫ θ : EuclideanSpace ℝ (Fin k),
        Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) *
          ((a θ : ℝ) : ℂ) := by
  have hint : ∀ u ∈ P.support, Integrable (fun θ : EuclideanSpace ℝ (Fin k) =>
      ((coeff u P : ℤ) : ℂ) *
        ((∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i))) *
          gfam P c0 m a s0 ε (θ, φ))) := by
    intro u _
    have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin k) =>
        ∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i))) :=
      (continuous_const.mul (ekern_continuous (t - iv u))).congr
        (fun θ => (yprod_eq c0 m θ (circleMap s0 ε φ) (t - iv u)).symm)
    exact (term_integrable P c0 m a s0 ε r' hg hzero _ hcont φ).const_mul _
  calc ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
        (cst c0 m (circleMap s0 ε φ) (t - iv u) *
          𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv (t - iv u)))
      = ∑ u ∈ P.support, ∫ θ : EuclideanSpace ℝ (Fin k), ((coeff u P : ℤ) : ℂ) *
          ((∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i))) *
            gfam P c0 m a s0 ε (θ, φ)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [MeasureTheory.integral_const_mul, inner_eq]
    _ = ∫ θ : EuclideanSpace ℝ (Fin k), ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
          ((∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-((t - iv u) i))) *
            gfam P c0 m a s0 ε (θ, φ)) := (MeasureTheory.integral_finsetSum _ hint).symm
    _ = ∫ θ : EuclideanSpace ℝ (Fin k),
          (∏ i, (cth c0 θ i * circleMap s0 ε φ ^ m i) ^ (-(t i))) * ((a θ : ℝ) : ℂ) := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        exact sum_point P c0 m a s0 ε hc0 φ hS hgood t θ
    _ = cst c0 m (circleMap s0 ε φ) t *
          ∫ θ : EuclideanSpace ℝ (Fin k),
            Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) *
              ((a θ : ℝ) : ℂ) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
        simp only []
        rw [yprod_eq]
        ring

/-- the integrand in `φ` of the wave packet, in factored form -/
noncomputable def gterm (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ) (μ : ℕ) (t : Fin k → ℤ) (φ : ℝ) : ℂ :=
  deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
    (cst c0 m (circleMap s0 ε φ) t *
      𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ)) (lv t))

lemma zpk_eq (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ) (μ : ℕ) (t : Fin k → ℤ) :
    zpk P c0 m a s0 ε μ t =
      (2 * π * I)⁻¹ * ∫ φ in (0 : ℝ)..2 * π, gterm P c0 m a s0 ε μ t φ := by
  unfold zpk
  congr 1
  refine intervalIntegral.integral_congr fun φ _ => ?_
  simp only [gterm]
  rw [inner_eq]

lemma gterm_continuous (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ) (μ : ℕ)
    (hg : Continuous (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0)
    (hc0 : ∀ i, c0 i ≠ 0) (hSne : ∀ φ : ℝ, circleMap s0 ε φ ≠ 0) (t : Fin k → ℤ) :
    Continuous (gterm P c0 m a s0 ε μ t) := by
  have hd : Continuous (fun φ : ℝ => deriv (circleMap s0 ε) φ) := by
    have h : (fun φ : ℝ => deriv (circleMap s0 ε) φ) = fun φ => circleMap 0 ε φ * I := by
      funext φ
      rw [deriv_circleMap]
    rw [h]
    exact (continuous_circleMap 0 ε).mul continuous_const
  have hp : Continuous (fun φ : ℝ => (circleMap s0 ε φ - s0) ^ (μ - 1)) :=
    ((continuous_circleMap s0 ε).sub continuous_const).pow _
  exact (hd.mul hp).mul ((cst_circle_continuous c0 m hc0 s0 ε hSne t).mul
    (fint_continuous P c0 m a s0 ε r' hg hzero t))

theorem zpk_harmonic (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' : ℝ) (μ : ℕ)
    (hc0 : ∀ i, c0 i ≠ 0) (hε : 0 ≤ ε) (hball : ∀ s ∈ closedBall s0 ε, s ≠ 0)
    (hg : Continuous (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0)
    (hgood : ∀ θ φ, a θ ≠ 0 → pj P c0 m (θ, circleMap s0 ε φ) ≠ 0) (t : Fin k → ℤ) :
    ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * zpk P c0 m a s0 ε μ (t - iv u) = 0 := by
  have hSne : ∀ φ : ℝ, circleMap s0 ε φ ≠ 0 := fun φ =>
    hball _ (sphere_subset_closedBall (circleMap_mem_sphere s0 hε φ))
  have hcauchy : (∮ s in C(s0, ε), (s - s0) ^ (μ - 1) * cst c0 m s t) = 0 := by
    have hd : ∀ s ∈ closedBall s0 ε,
        DifferentiableAt ℂ (fun s : ℂ => (s - s0) ^ (μ - 1) * cst c0 m s t) s := by
      intro s hs
      exact ((differentiableAt_id.sub_const s0).pow _).mul
        (cst_differentiableAt c0 m hc0 s (hball s hs) t)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε
      Set.countable_empty (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => hd s (ball_subset_closedBall hs.1))
  have hcirc : ∫ φ in (0 : ℝ)..2 * π, deriv (circleMap s0 ε) φ •
      (fun s : ℂ => (s - s0) ^ (μ - 1) * cst c0 m s t) (circleMap s0 ε φ) = 0 := hcauchy
  have hpt : ∀ φ : ℝ, ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
      gterm P c0 m a s0 ε μ (t - iv u) φ =
      (deriv (circleMap s0 ε) φ •
        (fun s : ℂ => (s - s0) ^ (μ - 1) * cst c0 m s t) (circleMap s0 ε φ)) *
      ∫ θ : EuclideanSpace ℝ (Fin k),
        Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) *
          ((a θ : ℝ) : ℂ) := by
    intro φ
    have h3 := sum_inner P c0 m a s0 ε r' hg hzero hc0 φ (hSne φ) (fun θ h => hgood θ φ h) t
    calc ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * gterm P c0 m a s0 ε μ (t - iv u) φ
        = deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
            ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
              (cst c0 m (circleMap s0 ε φ) (t - iv u) *
                𝓕 (fun θ : EuclideanSpace ℝ (Fin k) => gfam P c0 m a s0 ε (θ, φ))
                  (lv (t - iv u))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          unfold gterm
          ring
      _ = _ := by
          rw [h3, smul_eq_mul]
          ring
  have key : ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
      ∫ φ in (0 : ℝ)..2 * π, gterm P c0 m a s0 ε μ (t - iv u) φ = 0 := by
    have hI : ∀ u ∈ P.support, IntervalIntegrable
        (fun φ : ℝ => ((coeff u P : ℤ) : ℂ) * gterm P c0 m a s0 ε μ (t - iv u) φ)
        volume 0 (2 * π) := fun u _ =>
      (continuous_const.mul
        (gterm_continuous P c0 m a s0 ε r' μ hg hzero hc0 hSne (t - iv u))).intervalIntegrable _ _
    calc ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
          ∫ φ in (0 : ℝ)..2 * π, gterm P c0 m a s0 ε μ (t - iv u) φ
        = ∑ u ∈ P.support, ∫ φ in (0 : ℝ)..2 * π,
            ((coeff u P : ℤ) : ℂ) * gterm P c0 m a s0 ε μ (t - iv u) φ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [intervalIntegral.integral_const_mul]
      _ = ∫ φ in (0 : ℝ)..2 * π, ∑ u ∈ P.support,
            ((coeff u P : ℤ) : ℂ) * gterm P c0 m a s0 ε μ (t - iv u) φ :=
          (intervalIntegral.integral_finsetSum hI).symm
      _ = ∫ φ in (0 : ℝ)..2 * π, (deriv (circleMap s0 ε) φ •
            (fun s : ℂ => (s - s0) ^ (μ - 1) * cst c0 m s t) (circleMap s0 ε φ)) *
            ∫ θ : EuclideanSpace ℝ (Fin k),
              Complex.exp (-(Complex.I * ∑ i, ((θ i : ℝ) : ℂ) * ((t i : ℤ) : ℂ))) *
                ((a θ : ℝ) : ℂ) := intervalIntegral.integral_congr fun φ _ => hpt φ
      _ = 0 := by
          rw [intervalIntegral.integral_mul_const, hcirc, zero_mul]
  calc ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * zpk P c0 m a s0 ε μ (t - iv u)
      = (2 * π * I)⁻¹ * ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) *
          ∫ φ in (0 : ℝ)..2 * π, gterm P c0 m a s0 ε μ (t - iv u) φ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [zpk_eq]
        ring
    _ = 0 := by rw [key, mul_zero]

lemma gterm_zero (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε : ℝ) (μ : ℕ) (φ : ℝ) :
    gterm P c0 m a s0 ε μ 0 φ =
      deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
        ∫ θ : EuclideanSpace ℝ (Fin k),
          ((a θ : ℝ) : ℂ) / pj P c0 m (θ, circleMap s0 ε φ) := by
  unfold gterm
  rw [fourier_lv]
  simp [cst, gfam]

theorem zpk_zero_ne (P : MvPolynomial (Fin k) ℤ) (c0 : Fin k → ℂ) (m : Fin k → ℤ)
    (a : EuclideanSpace ℝ (Fin k) → ℝ) (s0 : ℂ) (ε r' η : ℝ) (μ : ℕ)
    (hc0 : ∀ i, c0 i ≠ 0) (hε : 0 < ε) (hSne : ∀ φ : ℝ, circleMap s0 ε φ ≠ 0)
    (hg : Continuous (gfam P c0 m a s0 ε))
    (hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) r' →
      gfam P c0 m a s0 ε (θ, φ) = 0)
    (ha0 : ∀ θ, 0 ≤ a θ) (ha_int : Integrable a) (hApos : 0 < ∫ θ, a θ)
    (hclose : ∀ θ φ, a θ ≠ 0 →
      ‖(pj P c0 m (θ, circleMap s0 ε φ))⁻¹ - (sub1 P c0 m (circleMap s0 ε φ))⁻¹‖ ≤ η)
    (hsmall : 2 * π * (ε * ε ^ (μ - 1)) * η <
      ‖∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / sub1 P c0 m s‖) :
    zpk P c0 m a s0 ε μ 0 ≠ 0 := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  have hsm : 2 * π * (ε * ε ^ (μ - 1)) * η <
      ‖∫ φ in (0 : ℝ)..2 * π, deriv (circleMap s0 ε) φ •
        (fun s : ℂ => (s - s0) ^ (μ - 1) / sub1 P c0 m s) (circleMap s0 ε φ)‖ := hsmall
  have hηA : 0 ≤ 2 * π * (ε * ε ^ (μ - 1)) * η * ∫ θ, a θ := by
    by_contra hneg
    push_neg at hneg
    have hη : η < 0 := by
      by_contra hη
      push_neg at hη
      have : 0 ≤ 2 * π * (ε * ε ^ (μ - 1)) * η * ∫ θ, a θ := by positivity
      linarith
    obtain ⟨θ, hθ⟩ : ∃ θ, a θ ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : ∫ θ, a θ = 0 := by simp [hall]
      linarith
    have := hclose θ 0 hθ
    have := norm_nonneg ((pj P c0 m (θ, circleMap s0 ε 0))⁻¹ - (sub1 P c0 m (circleMap s0 ε 0))⁻¹)
    linarith
  have hhi : IntervalIntegrable (fun φ : ℝ => deriv (circleMap s0 ε) φ •
      (fun s : ℂ => (s - s0) ^ (μ - 1) / sub1 P c0 m s) (circleMap s0 ε φ))
      volume 0 (2 * π) := by
    by_contra hni
    rw [intervalIntegral.integral_undef hni, norm_zero] at hsm
    have : 0 < ∫ θ, a θ := hApos
    nlinarith
  have hgi : IntervalIntegrable (gterm P c0 m a s0 ε μ 0) volume 0 (2 * π) :=
    (gterm_continuous P c0 m a s0 ε r' μ hg hzero hc0 hSne 0).intervalIntegrable _ _
  have hAc : (((∫ θ, a θ : ℝ)) : ℂ) = ∫ θ, ((a θ : ℝ) : ℂ) := integral_ofReal.symm
  have hpt : ∀ φ : ℝ, ‖gterm P c0 m a s0 ε μ 0 φ - (((∫ θ, a θ : ℝ)) : ℂ) *
      (deriv (circleMap s0 ε) φ •
        (fun s : ℂ => (s - s0) ^ (μ - 1) / sub1 P c0 m s) (circleMap s0 ε φ))‖ ≤
      ε * ε ^ (μ - 1) * (η * ∫ θ, a θ) := by
    intro φ
    have hgi' : Integrable (fun θ : EuclideanSpace ℝ (Fin k) =>
        ((a θ : ℝ) : ℂ) / pj P c0 m (θ, circleMap s0 ε φ)) := by
      have h := term_integrable P c0 m a s0 ε r' hg hzero (fun _ => 1) continuous_const φ
      simpa [gfam] using h
    have hci : Integrable (fun θ : EuclideanSpace ℝ (Fin k) =>
        ((a θ : ℝ) : ℂ) * (sub1 P c0 m (circleMap s0 ε φ))⁻¹) := ha_int.ofReal.mul_const _
    have h1 : ∫ θ : EuclideanSpace ℝ (Fin k), ((a θ : ℝ) : ℂ) *
        ((pj P c0 m (θ, circleMap s0 ε φ))⁻¹ - (sub1 P c0 m (circleMap s0 ε φ))⁻¹) =
        (∫ θ : EuclideanSpace ℝ (Fin k), ((a θ : ℝ) : ℂ) / pj P c0 m (θ, circleMap s0 ε φ)) -
          (((∫ θ, a θ : ℝ)) : ℂ) * (sub1 P c0 m (circleMap s0 ε φ))⁻¹ := by
      rw [hAc, ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_sub hgi' hci]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      simp only []
      ring
    have h2 : gterm P c0 m a s0 ε μ 0 φ - (((∫ θ, a θ : ℝ)) : ℂ) *
        (deriv (circleMap s0 ε) φ •
          (fun s : ℂ => (s - s0) ^ (μ - 1) / sub1 P c0 m s) (circleMap s0 ε φ)) =
        deriv (circleMap s0 ε) φ * (circleMap s0 ε φ - s0) ^ (μ - 1) *
          ∫ θ : EuclideanSpace ℝ (Fin k), ((a θ : ℝ) : ℂ) *
            ((pj P c0 m (θ, circleMap s0 ε φ))⁻¹ - (sub1 P c0 m (circleMap s0 ε φ))⁻¹) := by
      rw [h1, gterm_zero, smul_eq_mul]
      ring
    rw [h2, norm_mul, norm_weight s0 ε hε μ φ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ θ : EuclideanSpace ℝ (Fin k), ((a θ : ℝ) : ℂ) *
          ((pj P c0 m (θ, circleMap s0 ε φ))⁻¹ - (sub1 P c0 m (circleMap s0 ε φ))⁻¹)‖
        ≤ ∫ θ : EuclideanSpace ℝ (Fin k), η * a θ := by
          refine MeasureTheory.norm_integral_le_of_norm_le (ha_int.const_mul η)
            (Filter.Eventually.of_forall fun θ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 θ), mul_comm]
          by_cases ha : a θ = 0
          · simp [ha]
          · exact mul_le_mul_of_nonneg_right (hclose θ φ ha) (ha0 θ)
      _ = η * ∫ θ, a θ := MeasureTheory.integral_const_mul η a
  have hbound : ‖(∫ φ in (0 : ℝ)..2 * π, gterm P c0 m a s0 ε μ 0 φ) -
      (((∫ θ, a θ : ℝ)) : ℂ) * ∫ φ in (0 : ℝ)..2 * π, deriv (circleMap s0 ε) φ •
        (fun s : ℂ => (s - s0) ^ (μ - 1) / sub1 P c0 m s) (circleMap s0 ε φ)‖ ≤
      ε * ε ^ (μ - 1) * (η * ∫ θ, a θ) * (2 * π) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hgi
      (hhi.const_mul _)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun φ : ℝ => gterm P c0 m a s0 ε μ 0 φ - (((∫ θ, a θ : ℝ)) : ℂ) *
        (deriv (circleMap s0 ε) φ •
          (fun s : ℂ => (s - s0) ^ (μ - 1) / sub1 P c0 m s) (circleMap s0 ε φ)))
      (C := ε * ε ^ (μ - 1) * (η * ∫ θ, a θ)) (fun φ _ => hpt φ)
    rwa [sub_zero, abs_of_pos hpi] at h
  intro hz
  rw [zpk_eq] at hz
  have hne : (2 * (π : ℂ) * I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have hz' : ∫ φ in (0 : ℝ)..2 * π, gterm P c0 m a s0 ε μ 0 φ = 0 := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hne
    · exact h
  rw [hz', zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hApos] at hbound
  have h3 := mul_lt_mul_of_pos_left hsm hApos
  nlinarith

/-- Step A: a zero of the restriction of `P` to a curve `c0 * s ^ m` outside the unit circle
gives a `P`-harmonic wave packet that decays on the half space `m ⬝ t ≥ 0`. -/
theorem packet_of_root (P : MvPolynomial (Fin k) ℤ) (m : Fin k → ℤ) (c0 : Fin k → ℂ)
    (hc : ∀ i, ‖c0 i‖ = 1) (s0 s1 : ℂ) (h1 : 1 < ‖s0‖) (h0 : sub1 P c0 m s0 = 0)
    (hs1 : s1 ≠ 0) (hne : sub1 P c0 m s1 ≠ 0) :
    ∃ (z : (Fin k → ℤ) → ℂ) (C : ℝ), z 0 ≠ 0 ∧
      (∀ t : Fin k → ℤ, ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * z (t - iv u) = 0) ∧
      ∀ t : Fin k → ℤ, t ≠ 0 → 0 ≤ ∑ i, (m i : ℝ) * (t i : ℝ) → ‖z t‖ ≤ C * wtk t := by
  have hs0 : s0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  have hc0 : ∀ i, c0 i ≠ 0 := by
    intro i h
    have h2 := hc i
    rw [h, norm_zero] at h2
    linarith
  obtain ⟨μ, ε, _, hε, hεr, hfne, hR0⟩ := residue_ne_zero (sub1 P c0 m) s0
    (sub1_analyticAt P c0 m s0 hs0) h0 (sub1_not_eventually_zero P c0 m s0 s1 hs0 hs1 hne)
    (‖s0‖ - 1) (by linarith)
  have hnorm : ∀ s ∈ closedBall s0 ε, 1 ≤ ‖s‖ := by
    intro s hs
    have h2 : ‖s0 - s‖ ≤ ε := by
      rw [← dist_eq_norm, dist_comm]
      exact mem_closedBall.mp hs
    have h3 : ‖s0‖ ≤ ‖s0 - s‖ + ‖s‖ := by
      calc ‖s0‖ = ‖(s0 - s) + s‖ := by rw [sub_add_cancel]
        _ ≤ ‖s0 - s‖ + ‖s‖ := norm_add_le _ _
    linarith
  have hball : ∀ s ∈ closedBall s0 ε, s ≠ 0 := by
    intro s hs h
    have h2 := hnorm s hs
    rw [h, norm_zero] at h2
    linarith
  have hsph : ∀ s ∈ sphere s0 ε, s ≠ 0 := fun s hs => hball s (sphere_subset_closedBall hs)
  have hSne : ∀ φ : ℝ, circleMap s0 ε φ ≠ 0 := fun φ =>
    hsph _ (circleMap_mem_sphere s0 hε.le φ)
  have hRpos : 0 < ‖∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / sub1 P c0 m s‖ :=
    norm_pos_iff.mpr hR0
  have hwpos : 0 < 2 * π * (ε * ε ^ (μ - 1)) := by positivity
  obtain ⟨η, hη, hsmall⟩ : ∃ η : ℝ, 0 < η ∧ 2 * π * (ε * ε ^ (μ - 1)) * η <
      ‖∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / sub1 P c0 m s‖ := by
    refine ⟨‖∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / sub1 P c0 m s‖ /
      (2 * (2 * π * (ε * ε ^ (μ - 1)))), by positivity, ?_⟩
    have h : 2 * π * (ε * ε ^ (μ - 1)) *
        (‖∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / sub1 P c0 m s‖ /
          (2 * (2 * π * (ε * ε ^ (μ - 1))))) =
        ‖∮ s in C(s0, ε), (s - s0) ^ (μ - 1) / sub1 P c0 m s‖ / 2 := by
      field_simp
    rw [h]
    linarith
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.mp
    (good_nhds P c0 m s0 ε hfne hsph η hη)
  obtain ⟨a, _, haOut⟩ : ∃ a : ContDiffBump (0 : EuclideanSpace ℝ (Fin k)),
      a.rIn = r / 4 ∧ a.rOut = r / 2 :=
    ⟨⟨r / 4, r / 2, by positivity, by linarith⟩, rfl, rfl⟩
  have hanz : ∀ θ, a θ ≠ 0 → θ ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r := by
    intro θ hθ
    have hmem : θ ∈ Function.support (⇑a) := hθ
    rw [a.support_eq, haOut] at hmem
    exact ball_subset_ball (by linarith) hmem
  have hsupp : ∀ θ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) (r / 2) → a θ = 0 := by
    intro θ hθ
    by_contra hne'
    have hmem : θ ∈ Function.support (⇑a) := hne'
    rw [a.support_eq, haOut] at hmem
    exact hθ (ball_subset_closedBall hmem)
  have haC : ContDiff ℝ (((2 * k : ℕ) : ℕ∞) : WithTop ℕ∞) (⇑a) := a.contDiff
  have hgC' : ContDiff ℝ (((2 * k : ℕ) : ℕ∞) : WithTop ℕ∞) (gfam P c0 m (⇑a) s0 ε) :=
    gfam_contDiff P c0 m (⇑a) s0 ε r (r / 2) haC (by linarith) hε.le hsupp hsph
      (fun θ hθ s hs => (hrb θ hθ s hs).1)
  have hgC : ContDiff ℝ ((2 * k : ℕ)) (gfam P c0 m (⇑a) s0 ε) := by exact_mod_cast hgC'
  have hgc : Continuous (gfam P c0 m (⇑a) s0 ε) := hgC.continuous
  have hzero : ∀ θ φ, θ ∉ closedBall (0 : EuclideanSpace ℝ (Fin k)) (r / 2) →
      gfam P c0 m (⇑a) s0 ε (θ, φ) = 0 :=
    fun θ φ hθ => gfam_zero P c0 m (⇑a) s0 ε (r / 2) hsupp θ φ hθ
  obtain ⟨C, hC⟩ := zpk_decay P c0 m (⇑a) s0 ε (r / 2) μ hc hε
    (fun s hs => hnorm s (sphere_subset_closedBall hs)) hgC hzero
  refine ⟨zpk P c0 m (⇑a) s0 ε μ, C, ?_, ?_, ?_⟩
  · exact zpk_zero_ne P c0 m (⇑a) s0 ε (r / 2) η μ hc0 hε hSne hgc hzero
      (fun θ => a.nonneg' θ) a.integrable a.integral_pos
      (fun θ φ hθ => (hrb θ (hanz θ hθ) _ (circleMap_mem_sphere s0 hε.le φ)).2.le) hsmall
  · intro t
    exact zpk_harmonic P c0 m (⇑a) s0 ε (r / 2) μ hc0 hε.le hball hgc hzero
      (fun θ φ hθ => (hrb θ (hanz θ hθ) _ (circleMap_mem_sphere s0 hε.le φ)).1) t
  · intro t _ ht
    exact hC t ht

end StepA

/- STEP B (arithmetic). Reduced below, by the Kronecker substitution `x i = X ^ (d ^ (k - 1 - i))`
and Kronecker's theorem in one variable, to the one open leaf `krr_leaf`. -/

/-- base-`d` value of an exponent vector, first coordinate most significant -/
def wgt (d k : ℕ) (u : Fin k → ℕ) : ℕ := ∑ j : Fin k, u j * d ^ (k - 1 - (j : ℕ))

lemma wgt_succ (d k : ℕ) (u : Fin (k + 1) → ℕ) :
    wgt d (k + 1) u = u 0 * d ^ k + wgt d k (fun j => u j.succ) := by
  unfold wgt
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : k + 1 - 1 - ((j.succ : Fin (k + 1)) : ℕ) = k - 1 - (j : ℕ) := by
    rw [Fin.val_succ]
    omega
  rw [h]

lemma wgt_lt (d k : ℕ) (u : Fin k → ℕ) (hu : ∀ j, u j < d) : wgt d k u < d ^ k := by
  induction k with
  | zero => simp [wgt]
  | succ k ih =>
    rw [wgt_succ]
    have h1 := ih (fun j => u j.succ) (fun j => hu j.succ)
    have h2 : u 0 + 1 ≤ d := hu 0
    calc u 0 * d ^ k + wgt d k (fun j => u j.succ) < u 0 * d ^ k + d ^ k := by omega
      _ = (u 0 + 1) * d ^ k := by ring
      _ ≤ d * d ^ k := Nat.mul_le_mul_right _ h2
      _ = d ^ (k + 1) := by ring

lemma wgt_lt_of_lex (d k : ℕ) (u v : Fin k → ℕ) (hu : ∀ j, u j < d) (i : Fin k)
    (heq : ∀ j, j < i → u j = v j) (hlt : u i < v i) : wgt d k u < wgt d k v := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [wgt_succ, wgt_succ]
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨i', h⟩
    · subst h
      have h1 := wgt_lt d k (fun j => u j.succ) (fun j => hu j.succ)
      have h2 : u 0 + 1 ≤ v 0 := hlt
      calc u 0 * d ^ k + wgt d k (fun j => u j.succ) < u 0 * d ^ k + d ^ k := by omega
        _ = (u 0 + 1) * d ^ k := by ring
        _ ≤ v 0 * d ^ k := Nat.mul_le_mul_right _ h2
        _ ≤ v 0 * d ^ k + wgt d k (fun j => v j.succ) := Nat.le_add_right _ _
    · subst h
      have h0 : u 0 = v 0 := heq 0 (Fin.succ_pos i')
      have h3 := ih (fun j => u j.succ) (fun j => v j.succ) (fun j => hu j.succ) i'
        (fun j hj => heq j.succ (Fin.succ_lt_succ_iff.mpr hj)) hlt
      rw [h0]
      omega

/-- Kronecker substitution `x i = X ^ (d ^ (k - 1 - i))`. -/
noncomputable def krr (d : ℕ) (P : MvPolynomial (Fin k) ℤ) : Polynomial ℤ :=
  ∑ u ∈ P.support, Polynomial.C (coeff u P) * Polynomial.X ^ (wgt d k (fun i => u i))

lemma sub1_krr (d : ℕ) (P : MvPolynomial (Fin k) ℤ) (s : ℂ) :
    sub1 P (fun _ => 1) (fun i => ((d ^ (k - 1 - (i : ℕ)) : ℕ) : ℤ)) s =
      Polynomial.aeval s (krr d P) := by
  unfold sub1 krr wgt
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [one_mul, zpow_natCast, ← pow_mul, mul_comm]

/-- For `d` above the exponents of `P`, the leading coefficient of the Kronecker substitution
is the leading coefficient of `P` for the lexicographic order. -/
theorem krr_leadingCoeff (d : ℕ) (P : MvPolynomial (Fin k) ℤ) (hP : P ≠ 0)
    (hd : ∀ u ∈ P.support, ∀ i, u i < d) :
    (krr d P).leadingCoeff = (MonomialOrder.lex (σ := Fin k)).leadingCoeff P := by
  have hmem : (MonomialOrder.lex (σ := Fin k)).degree P ∈ P.support :=
    MonomialOrder.degree_mem_support hP
  have hlt : ∀ v ∈ P.support, v ≠ (MonomialOrder.lex (σ := Fin k)).degree P →
      wgt d k (fun i => v i) <
        wgt d k (fun i => (MonomialOrder.lex (σ := Fin k)).degree P i) := by
    intro v hv hne
    have hle : (MonomialOrder.lex (σ := Fin k)).toSyn v ≤
        (MonomialOrder.lex (σ := Fin k)).toSyn ((MonomialOrder.lex (σ := Fin k)).degree P) :=
      MonomialOrder.le_degree hv
    have hlt' : (MonomialOrder.lex (σ := Fin k)).toSyn v <
        (MonomialOrder.lex (σ := Fin k)).toSyn ((MonomialOrder.lex (σ := Fin k)).degree P) :=
      lt_of_le_of_ne hle (fun h => hne ((MonomialOrder.lex (σ := Fin k)).toSyn.injective h))
    have h2 : toLex v < toLex ((MonomialOrder.lex (σ := Fin k)).degree P) := hlt'
    obtain ⟨i, heq, hi⟩ := Finsupp.Lex.lt_iff.mp h2
    exact wgt_lt_of_lex d k (fun i => v i) _ (fun j => hd v hv j) i (fun j hj => heq j hj) hi
  have hcoeff : (krr d P).coeff
      (wgt d k (fun i => (MonomialOrder.lex (σ := Fin k)).degree P i)) =
      coeff ((MonomialOrder.lex (σ := Fin k)).degree P) P := by
    unfold krr
    rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single
      ((MonomialOrder.lex (σ := Fin k)).degree P)]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro v hv hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (hlt v hv hne).ne']
    · intro h
      exact absurd hmem h
  have hdeg : (krr d P).natDegree ≤
      wgt d k (fun i => (MonomialOrder.lex (σ := Fin k)).degree P i) := by
    unfold krr
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun v hv => ?_)
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    by_cases h : v = (MonomialOrder.lex (σ := Fin k)).degree P
    · rw [h]
    · exact (hlt v hv h).le
  have hne0 : coeff ((MonomialOrder.lex (σ := Fin k)).degree P) P ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hmem
  have hdeg' : (krr d P).natDegree =
      wgt d k (fun i => (MonomialOrder.lex (σ := Fin k)).degree P i) :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hne0))
  rw [Polynomial.leadingCoeff, hdeg', hcoeff]
  rfl

/-- Kronecker's theorem, in the form used: an integer polynomial with unit leading coefficient
and a nonzero complex root that is not a root of unity has a root outside the closed unit disc. -/
lemma exists_root_gt_one (p : Polynomial ℤ) (hp : p ≠ 0) (hu : IsUnit p.leadingCoeff)
    (z : ℂ) (hz0 : z ≠ 0) (hz : Polynomial.aeval z p = 0) (hnot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) :
    ∃ s0 : ℂ, 1 < ‖s0‖ ∧ Polynomial.aeval s0 p = 0 := by
  by_contra hcon
  have hcon' : ∀ s0 : ℂ, 1 < ‖s0‖ → Polynomial.aeval s0 p ≠ 0 := by
    intro s0 h1 h2
    exact hcon ⟨s0, h1, h2⟩
  have hroots : ∀ a ∈ (p.map (Int.castRingHom ℂ)).roots, max 1 ‖a‖ = 1 := by
    intro a ha
    have ha2 : a ∈ p.aroots ℂ := by
      rw [Polynomial.aroots_def, algebraMap_int_eq]
      exact ha
    have ha' : Polynomial.aeval a p = 0 := (Polynomial.mem_aroots.mp ha2).2
    by_contra hmax
    have h1 : 1 < ‖a‖ := by
      by_contra h
      exact hmax (max_eq_left (not_lt.mp h))
    exact hcon' a h1 ha'
  have hlc : ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ = 1 := by
    rw [Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int]
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  have hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, Multiset.map_congr rfl hroots,
      hlc]
    simp
  have hzr : z ∈ p.aroots ℂ := Polynomial.mem_aroots.mpr ⟨hp, hz⟩
  obtain ⟨n, hn, hzn⟩ := Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hM hz0 hzr
  exact hnot n hn hzn

/-- The conclusion of step B from a root of a Kronecker substitution that is neither zero nor
a root of unity. -/
theorem root_of_krr (P : MvPolynomial (Fin k) ℤ) (d : ℕ) (hP : P ≠ 0)
    (hd : ∀ u ∈ P.support, ∀ i, u i < d)
    (hlc : ∀ m : MonomialOrder.{0, 0} (Fin k), IsUnit (m.leadingCoeff P))
    (z : ℂ) (hz0 : z ≠ 0) (hz : Polynomial.aeval z (krr d P) = 0)
    (hnot : ∀ n : ℕ, 0 < n → z ^ n ≠ 1) :
    ∃ (m : Fin k → ℤ) (c0 : Fin k → ℂ) (s0 s1 : ℂ), (∀ i, ‖c0 i‖ = 1) ∧ 1 < ‖s0‖ ∧
      sub1 P c0 m s0 = 0 ∧ s1 ≠ 0 ∧ sub1 P c0 m s1 ≠ 0 := by
  have hu : IsUnit (krr d P).leadingCoeff := by
    rw [krr_leadingCoeff d P hP hd]
    exact hlc _
  have hne : krr d P ≠ 0 := by
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at hu
    exact not_isUnit_zero hu
  have hmapne : (krr d P).map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_eq_zero_iff (Int.castRingHom ℂ).injective_int).not.mpr hne
  obtain ⟨s0, hs0, hroot⟩ := exists_root_gt_one (krr d P) hne hu z hz0 hz hnot
  obtain ⟨s1, hs1, hs1ne⟩ : ∃ s1 : ℂ, s1 ≠ 0 ∧ Polynomial.aeval s1 (krr d P) ≠ 0 := by
    by_contra hall
    have hall' : ∀ s1 : ℂ, s1 ≠ 0 → Polynomial.aeval s1 (krr d P) = 0 := by
      intro s1 h1
      by_contra h2
      exact hall ⟨s1, h1, h2⟩
    have hinf : Set.Infinite
        {x : ℂ | Polynomial.IsRoot ((krr d P).map (Int.castRingHom ℂ)) x} := by
      refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
      intro x hx
      have h := hall' x hx
      simpa [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def,
        algebraMap_int_eq] using h
    exact hmapne (Polynomial.eq_zero_of_infinite_isRoot _ hinf)
  refine ⟨fun i => ((d ^ (k - 1 - (i : ℕ)) : ℕ) : ℤ), fun _ => 1, s0, s1, fun _ => norm_one,
    hs0, ?_, hs1, ?_⟩
  · rw [sub1_krr]
    exact hroot
  · rw [sub1_krr]
    exact hs1ne

/-- the Kronecker direction `(d ^ (k - 1), ..., d, 1)` -/
def kdir (d k : ℕ) : Fin k → ℤ := fun i => ((d ^ (k - 1 - (i : ℕ)) : ℕ) : ℤ)

/-- digits in base `d`: a relation with coefficients of absolute value below `d` is trivial -/
theorem kdir_rel_zero (d : ℕ) (hd : 0 < d) : ∀ (k : ℕ) (s : Fin k → ℤ),
    (∀ j, |s j| < (d : ℤ)) → ∑ j, s j * kdir d k j = 0 → s = 0 := by
  intro k
  induction k with
  | zero =>
    intro s _ _
    funext j
    exact j.elim0
  | succ k ih =>
    intro s hs hsum
    rw [Fin.sum_univ_castSucc] at hsum
    have hlast : kdir d (k + 1) (Fin.last k) = 1 := by simp [kdir]
    have hcast : ∀ j : Fin k, kdir d (k + 1) j.castSucc = (d : ℤ) * kdir d k j := by
      intro j
      have h : k + 1 - 1 - ((j.castSucc : Fin (k + 1)) : ℕ) = (k - 1 - (j : ℕ)) + 1 := by
        have := j.isLt
        simp only [Fin.val_castSucc]
        omega
      unfold kdir
      rw [h, pow_succ]
      push_cast
      ring
    have hfac : (d : ℤ) * ∑ j : Fin k, s j.castSucc * kdir d k j + s (Fin.last k) = 0 := by
      rw [← hsum, hlast, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcast]
      ring
    have hdvd : (d : ℤ) ∣ s (Fin.last k) :=
      ⟨-(∑ j : Fin k, s j.castSucc * kdir d k j), by linarith⟩
    have h0 : s (Fin.last k) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hs _)
    rw [h0, add_zero] at hfac
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hsum' : ∑ j : Fin k, s j.castSucc * kdir d k j = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hd'
    have ih' := ih (fun j => s j.castSucc) (fun j => hs _) hsum'
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact h0
    · exact congrFun ih' i
/-- the Kronecker substitution has at most as many terms as `P` (proved) -/
theorem krr_support_card_le {k : ℕ} (d : ℕ) (P : MvPolynomial (Fin k) ℤ) :
    (krr d P).support.card ≤ P.support.card := by
  classical
  have h : (krr d P).support ⊆ P.support.image (fun u => wgt d k (fun i => u i)) := by
    intro n hn
    rw [Polynomial.mem_support_iff] at hn
    by_contra hnot
    apply hn
    unfold krr
    rw [Polynomial.finset_sum_coeff]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    exact hnot (Finset.mem_image.mpr ⟨u, hu, h.symm⟩)
  exact (Finset.card_le_card h).trans Finset.card_image_le

/- PART C (session 4): counting. For one large `d` some root of `krr d P` is a good root. -/

/-- the integer linear form of the Kronecker direction -/
def cw (d k : ℕ) (δ : Fin k → ℤ) : ℤ := ∑ j, δ j * kdir d k j

lemma cw_add (d k : ℕ) (δ δ' : Fin k → ℤ) : cw d k (δ + δ') = cw d k δ + cw d k δ' := by
  unfold cw
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, add_mul]

lemma cw_sub (d k : ℕ) (δ δ' : Fin k → ℤ) : cw d k (δ - δ') = cw d k δ - cw d k δ' := by
  unfold cw
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply, sub_mul]

lemma cw_smul (d k : ℕ) (n : ℤ) (δ : Fin k → ℤ) : cw d k (n • δ) = n * cw d k δ := by
  unfold cw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma kdir_eq (d k : ℕ) (j : Fin k) : kdir d k j = (d : ℤ) ^ (k - 1 - (j : ℕ)) := by
  unfold kdir
  push_cast
  rfl

lemma wgt_cast (d k : ℕ) (u : Fin k → ℕ) :
    ((wgt d k u : ℕ) : ℤ) = cw d k (fun j => (u j : ℤ)) := by
  unfold wgt cw
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kdir_eq]

lemma d_mul_cw_le (d k M : ℕ) (hd : 0 < d) (j0 : Fin k) (δ : Fin k → ℤ)
    (hM : ∀ j, |δ j| ≤ (M : ℤ)) (h0 : ∀ j : Fin k, j ≤ j0 → δ j = 0) :
    (d : ℤ) * |cw d k δ| ≤ (M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := by
  have hd1 : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  have h1 : |cw d k δ| ≤ ∑ j, |δ j| * kdir d k j := by
    unfold cw
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, kdir_eq,
      abs_of_nonneg (pow_nonneg (Int.natCast_nonneg d) (k - 1 - (j : ℕ)))]
  have h2 : ∀ j : Fin k, (d : ℤ) * (|δ j| * kdir d k j) ≤
      (M : ℤ) * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := by
    intro j
    by_cases hj : j ≤ j0
    · rw [h0 j hj, abs_zero, zero_mul, mul_zero]
      positivity
    · have hj' : (j0 : ℕ) < (j : ℕ) := not_le.mp hj
      have hjk := j.isLt
      rw [kdir_eq]
      have h3 : (d : ℤ) * (d : ℤ) ^ (k - 1 - (j : ℕ)) ≤ (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hd1 (by omega)
      calc (d : ℤ) * (|δ j| * (d : ℤ) ^ (k - 1 - (j : ℕ)))
          = |δ j| * ((d : ℤ) * (d : ℤ) ^ (k - 1 - (j : ℕ))) := by ring
        _ ≤ (M : ℤ) * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) :=
          mul_le_mul (hM j) h3 (by positivity) (by positivity)
  calc (d : ℤ) * |cw d k δ| ≤ (d : ℤ) * ∑ j, |δ j| * kdir d k j :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ∑ j, (d : ℤ) * (|δ j| * kdir d k j) := Finset.mul_sum _ _ _
    _ ≤ ∑ _j : Fin k, (M : ℤ) * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) :=
        Finset.sum_le_sum fun j _ => h2 j
    _ = (M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma d_mul_cw_ge (d k D : ℕ) (hd : 0 < d) (j0 : Fin k) (u v : Fin k → ℕ)
    (hu : ∀ j, u j < D) (hv : ∀ j, v j < D)
    (hlt : ∀ j : Fin k, j < j0 → u j = v j) (hj0 : u j0 < v j0) :
    ((d : ℤ) - D * k) * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) ≤
      (d : ℤ) * ((wgt d k v : ℤ) - (wgt d k u : ℤ)) := by
  have hsplit : (wgt d k v : ℤ) - (wgt d k u : ℤ) = ((v j0 : ℤ) - u j0) * kdir d k j0 +
      cw d k (fun j => if j = j0 then 0 else (v j : ℤ) - (u j : ℤ)) := by
    rw [wgt_cast, wgt_cast]
    unfold cw
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin k, (v j : ℤ) * kdir d k j - (u j : ℤ) * kdir d k j =
        (if j = j0 then ((v j0 : ℤ) - u j0) * kdir d k j0 else 0) +
          (if j = j0 then 0 else (v j : ℤ) - (u j : ℤ)) * kdir d k j := by
      intro j
      by_cases h : j = j0
      · subst h
        rw [if_pos rfl, if_pos rfl]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j0, if_pos (Finset.mem_univ j0)]
  have hb := d_mul_cw_le d k D hd j0 (fun j => if j = j0 then 0 else (v j : ℤ) - (u j : ℤ))
    (fun j => by
      by_cases h : j = j0
      · rw [if_pos h, abs_zero]
        positivity
      · rw [if_neg h, abs_le]
        have h1 := hu j
        have h2 := hv j
        constructor <;> omega)
    (fun j hj => by
      by_cases h : j = j0
      · rw [if_pos h]
      · rw [if_neg h, hlt j (lt_of_le_of_ne hj h), sub_self])
  have h1 : (1 : ℤ) ≤ (v j0 : ℤ) - u j0 := by omega
  have hE : (0 : ℤ) ≤ (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := by positivity
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := by positivity
  have h2 := neg_abs_le (cw d k (fun j => if j = j0 then 0 else (v j : ℤ) - (u j : ℤ)))
  rw [hsplit, kdir_eq]
  have h3 : (d : ℤ) * (d : ℤ) ^ (k - 1 - (j0 : ℕ)) ≤
      (d : ℤ) * (((v j0 : ℤ) - u j0) * (d : ℤ) ^ (k - 1 - (j0 : ℕ))) := by
    refine mul_le_mul_of_nonneg_left ?_ hd0
    exact le_mul_of_one_le_left hE h1
  have h4 : -((d : ℤ) * |cw d k (fun j => if j = j0 then 0 else (v j : ℤ) - (u j : ℤ))|) ≤
      (d : ℤ) * cw d k (fun j => if j = j0 then 0 else (v j : ℤ) - (u j : ℤ)) := by
    have := mul_le_mul_of_nonneg_left h2 hd0
    linarith
  linarith

lemma wgt_inj (d : ℕ) (u v : Fin k →₀ ℕ) (hu : ∀ i, u i < d) (hv : ∀ i, v i < d)
    (h : wgt d k (fun i => u i) = wgt d k (fun i => v i)) : u = v := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · ext i
    exact absurd (hu i) (by omega)
  · have hz : (fun j => (u j : ℤ) - (v j : ℤ)) = 0 := by
      refine kdir_rel_zero d hd k _ (fun j => ?_) ?_
      · have h1 := hu j
        have h2 := hv j
        rw [abs_lt]
        constructor <;> omega
      · have h1 := wgt_cast d k (fun i => u i)
        have h2 := wgt_cast d k (fun i => v i)
        unfold cw at h1 h2
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← h1, ← h2, h, sub_self]
    ext i
    have := congrFun hz i
    simp only [Pi.zero_apply] at this
    omega

lemma krr_coeff (d : ℕ) (P : MvPolynomial (Fin k) ℤ) (hd : ∀ u ∈ P.support, ∀ i, u i < d)
    (u : Fin k →₀ ℕ) (hu : u ∈ P.support) :
    (krr d P).coeff (wgt d k (fun i => u i)) = coeff u P := by
  unfold krr
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single u]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro v hv hne
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    exact hne (wgt_inj d v u (hd v hv) (hd u hu) h.symm)
  · intro h
    exact absurd hu h

lemma pow_natAbs_eq_one {ζ : ℂ} {L : ℕ} {a : ℤ} (h : ζ ^ ((L : ℤ) * a) = 1) :
    ζ ^ (L * a.natAbs) = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [Int.natAbs_natCast]
    rw [← Nat.cast_mul, zpow_natCast] at h
    exact h
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    rw [mul_neg, zpow_neg, inv_eq_one, ← Nat.cast_mul, zpow_natCast] at h
    exact h

/-- For one large `d`, if every nonzero root of `krr d P` is a root of unity, one of them is
good: no nonzero short integer vector `δ` with `δ j = 0` for `j ≤ j0` has `ζ ^ (L * cw δ) = 1`. -/
theorem exists_good_root (P : MvPolynomial (Fin k) ℤ) (D L M d : ℕ) (hL : 0 < L)
    (hD : ∀ u ∈ P.support, ∀ i, u i < D) (j0 : Fin k)
    (hj0 : ∀ u ∈ P.support, ∀ v ∈ P.support, ∀ j : Fin k, j < j0 → u j = v j)
    (u v : Fin k →₀ ℕ) (hu : u ∈ P.support) (hv : v ∈ P.support) (huv : u j0 < v j0)
    (hdD : D ≤ d) (hdM : M < d)
    (hd : D * k + P.support.card * (2 * M + 1) ^ k * L * M * k < d)
    (H : ∀ z : ℂ, z ≠ 0 → Polynomial.aeval z (krr d P) = 0 → ∃ n : ℕ, 0 < n ∧ z ^ n = 1) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ Polynomial.aeval ζ (krr d P) = 0 ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      ∀ δ : Fin k → ℤ, (∀ j, |δ j| ≤ (M : ℤ)) → (∀ j : Fin k, j ≤ j0 → δ j = 0) →
        ζ ^ ((L : ℤ) * cw d k δ) = 1 → δ = 0 := by
  classical
  by_contra hcon
  have hd0 : 0 < d := by omega
  have hdu : ∀ u ∈ P.support, ∀ i, u i < d := fun u hu i => lt_of_lt_of_le (hD u hu i) hdD
  have hcoeff : ∀ x ∈ P.support,
      ((krr d P).map (Int.castRingHom ℂ)).coeff (wgt d k (fun i => x i)) ≠ 0 := by
    intro x hx
    rw [Polynomial.coeff_map, krr_coeff d P hdu x hx]
    have := MvPolynomial.mem_support_iff.mp hx
    simpa using this
  have hpc0 : (krr d P).map (Int.castRingHom ℂ) ≠ 0 :=
    fun h => hcoeff u hu (by rw [h, Polynomial.coeff_zero])
  have hdeg : wgt d k (fun i => v i) ≤ ((krr d P).map (Int.castRingHom ℂ)).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (hcoeff v hv)
  have htr : ((krr d P).map (Int.castRingHom ℂ)).natTrailingDegree ≤ wgt d k (fun i => u i) :=
    Polynomial.natTrailingDegree_le_of_ne_zero (hcoeff u hu)
  have hcard : ((krr d P).map (Int.castRingHom ℂ)).support.card ≤ P.support.card :=
    (Finset.card_le_card (Polynomial.support_map_subset _ _)).trans (krr_support_card_le d P)
  have hhaj := natDegree_le_of_hajos _ hpc0
  have h1 : (wgt d k (fun i => v i) : ℤ) - (wgt d k (fun i => u i) : ℤ) ≤
      (P.support.card : ℤ) *
        (((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card := by
    have h2 : ((krr d P).map (Int.castRingHom ℂ)).natDegree ≤
        ((krr d P).map (Int.castRingHom ℂ)).natTrailingDegree + P.support.card *
          (((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card :=
      hhaj.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hcard)) _)
    have h3 : wgt d k (fun i => v i) ≤ wgt d k (fun i => u i) + P.support.card *
        (((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card :=
      hdeg.trans (h2.trans (Nat.add_le_add_right htr _))
    have h4 : ((wgt d k (fun i => v i) : ℕ) : ℤ) ≤ ((wgt d k (fun i => u i) + P.support.card *
        (((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card : ℕ) : ℤ) := by
      exact_mod_cast h3
    push_cast at h4
    linarith
  have hbad : ∀ ζ ∈ ((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0,
      ∃ δ : Fin k → ℤ, (∀ j, |δ j| ≤ (M : ℤ)) ∧ (∀ j : Fin k, j ≤ j0 → δ j = 0) ∧
        ζ ^ ((L : ℤ) * cw d k δ) = 1 ∧ δ ≠ 0 := by
    intro ζ hζ
    by_contra hno
    apply hcon
    have hζ0 : ζ ≠ 0 := Finset.ne_of_mem_erase hζ
    have hroot : Polynomial.aeval ζ (krr d P) = 0 := by
      have h := (Polynomial.mem_roots hpc0).mp
        (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hζ))
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq]
      exact h
    refine ⟨ζ, hζ0, hroot, H ζ hζ0 hroot, fun δ h1 h2 h3 => ?_⟩
    by_contra hne
    exact hno ⟨δ, h1, h2, h3, hne⟩
  have hcw0 : ∀ δ : Fin k → ℤ, (∀ j, |δ j| ≤ (M : ℤ)) → δ ≠ 0 → cw d k δ ≠ 0 := by
    intro δ hδ hne h0
    refine hne (kdir_rel_zero d hd0 k δ (fun j => ?_) h0)
    have h2 : (M : ℤ) < (d : ℤ) := by exact_mod_cast hdM
    exact lt_of_le_of_lt (hδ j) h2
  have hsub : ((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0 ⊆
      ((Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
        (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0)).biUnion
        (fun δ => Polynomial.nthRootsFinset (L * (cw d k δ).natAbs) (1 : ℂ)) := by
    intro ζ hζ
    obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ := hbad ζ hζ
    rw [Finset.mem_biUnion]
    refine ⟨δ, ?_, ?_⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨fun j => Finset.mem_Icc.mpr (abs_le.mp (hδ1 j)), hδ4, hδ2⟩
    · have hpos : 0 < L * (cw d k δ).natAbs :=
        Nat.mul_pos hL (Int.natAbs_pos.mpr (hcw0 δ hδ1 hδ4))
      rw [Polynomial.mem_nthRootsFinset hpos]
      exact pow_natAbs_eq_one hδ3
  have hE : (0 : ℤ) < (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := by positivity
  have hRcard : ((((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card : ℤ) * d ≤
      (((2 * M + 1) ^ k : ℕ) : ℤ) * ((L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ)))) := by
    have h2 : (((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card ≤
        ∑ δ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
          (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0), L * (cw d k δ).natAbs := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun δ _ => ?_
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    have h3 : ∀ δ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
        (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0),
        ((L * (cw d k δ).natAbs : ℕ) : ℤ) * d ≤
          (L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ))) := by
      intro δ hδ
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hδ
      have h4 := d_mul_cw_le d k M hd0 j0 δ
        (fun j => abs_le.mpr (Finset.mem_Icc.mp (hδ.1 j))) hδ.2.2
      rw [Nat.cast_mul, Int.natCast_natAbs]
      calc (L : ℤ) * |cw d k δ| * d = (L : ℤ) * ((d : ℤ) * |cw d k δ|) := by ring
        _ ≤ (L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
    have hBox : ((Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
        (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0)).card ≤ (2 * M + 1) ^ k := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 1
      omega
    have h5 : ((((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card : ℤ) ≤
        ((∑ δ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
          (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0), L * (cw d k δ).natAbs : ℕ) : ℤ) := by
      exact_mod_cast h2
    have hBox' : ((((Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
        (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0)).card : ℕ) : ℤ) ≤
        (((2 * M + 1) ^ k : ℕ) : ℤ) := by
      exact_mod_cast hBox
    calc ((((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card : ℤ) * d
        ≤ ((∑ δ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
          (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0), L * (cw d k δ).natAbs : ℕ) : ℤ) * d :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = ∑ δ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
          (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0),
            ((L * (cw d k δ).natAbs : ℕ) : ℤ) * d := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ _δ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
          (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0),
            (L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ))) := Finset.sum_le_sum h3
      _ = (((Fintype.piFinset fun _ : Fin k => Finset.Icc (-(M : ℤ)) M).filter
          (fun δ => δ ≠ 0 ∧ ∀ j : Fin k, j ≤ j0 → δ j = 0)).card : ℤ) *
            ((L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * M + 1) ^ k : ℕ) : ℤ) *
            ((L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ)))) :=
          mul_le_mul_of_nonneg_right hBox' (by positivity)
  have hge := d_mul_cw_ge d k D hd0 j0 (fun i => u i) (fun i => v i) (hD u hu) (hD v hv)
    (hj0 u hu v hv) huv
  have hd' : ((D * k + P.support.card * (2 * M + 1) ^ k * L * M * k : ℕ) : ℤ) < (d : ℤ) := by
    exact_mod_cast hd
  push_cast at hd' hRcard
  have h6 : (d : ℤ) * ((wgt d k (fun i => v i) : ℤ) - (wgt d k (fun i => u i) : ℤ)) ≤
      (P.support.card : ℤ) * ((2 * (M : ℤ) + 1) ^ k *
        ((L : ℤ) * ((M : ℤ) * k * (d : ℤ) ^ (k - 1 - (j0 : ℕ))))) := by
    calc (d : ℤ) * ((wgt d k (fun i => v i) : ℤ) - (wgt d k (fun i => u i) : ℤ))
        ≤ (d : ℤ) * ((P.support.card : ℤ) *
          (((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (P.support.card : ℤ) *
          (((((krr d P).map (Int.castRingHom ℂ)).roots.toFinset.erase 0).card : ℤ) * d) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRcard (by positivity)
  have h7 : 0 < ((d : ℤ) - (D * k + P.support.card * (2 * (M : ℤ) + 1) ^ k * L * M * k)) *
      (d : ℤ) ^ (k - 1 - (j0 : ℕ)) := mul_pos (by linarith) hE
  nlinarith [h6, hge, h7]


/- PART R (session 4): at a good root the polynomial is generalized cyclotomic. -/

lemma genCyc_of_dvd_monomial (P : MvPolynomial (Fin k) ℤ) (hirr : Irreducible P)
    (c : Fin k →₀ ℕ) (h : P ∣ monomial c (1 : ℤ)) : IsGenCyclotomic P := by
  refine ⟨hirr, c, c + c, ?_, ?_⟩
  · intro hc
    have hc0 : c = 0 := by
      ext i
      have h1 := DFunLike.congr_fun hc i
      simp only [Finsupp.coe_add, Pi.add_apply] at h1
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    rw [hc0] at h
    have h1 : (monomial (0 : Fin k →₀ ℕ) (1 : ℤ)) = 1 := rfl
    rw [h1] at h
    exact hirr.not_isUnit (isUnit_of_dvd_one h)
  · have h1 : monomial c (1 : ℤ) - monomial (c + c) 1 = monomial c 1 * (1 - monomial c 1) := by
      rw [mul_sub, mul_one, monomial_mul, one_mul]
    rw [h1]
    exact h.mul_right _

/-- the integer points of a line through 0 are the multiples of one vector -/
lemma line_gen (δ1 : Fin k → ℤ) (j0 : Fin k) (hb : δ1 j0 ≠ 0) :
    ∃ δ0 : Fin k → ℤ, δ0 ≠ 0 ∧ ∀ δ : Fin k → ℤ, (δ1 j0) • δ = (δ j0) • δ1 →
      ∃ j : ℤ, δ = j • δ0 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin k → ℤ, (δ1 j0) • v = (v j0) • δ1 ∧ (v j0).natAbs = n :=
    ⟨(δ1 j0).natAbs, Int.natAbs_pos.mpr hb, δ1, rfl, rfl⟩
  obtain ⟨hn0, δ0, hδ0, hδ0n⟩ := Nat.find_spec hex
  have hδ0j : δ0 j0 ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hδ0n
    omega
  refine ⟨δ0, fun h => hδ0j (by rw [h]; rfl), fun δ hδ => ?_⟩
  have hr : (δ1 j0) • (δ - (δ j0 / δ0 j0) • δ0) = ((δ - (δ j0 / δ0 j0) • δ0) j0) • δ1 := by
    rw [smul_sub, hδ, smul_comm, hδ0]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_smul, mul_smul]
  have hrj : (δ - (δ j0 / δ0 j0) • δ0) j0 = δ j0 % δ0 j0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.emod_def]
    ring
  have hr0 : (δ - (δ j0 / δ0 j0) • δ0) j0 = 0 := by
    by_contra hne
    have h1 : 0 ≤ δ j0 % δ0 j0 := Int.emod_nonneg _ hδ0j
    have h2 : δ j0 % δ0 j0 < |δ0 j0| := Int.emod_lt_abs _ hδ0j
    refine Nat.find_min hex (m := ((δ - (δ j0 / δ0 j0) • δ0) j0).natAbs) ?_
      ⟨Int.natAbs_pos.mpr hne, δ - (δ j0 / δ0 j0) • δ0, hr, rfl⟩
    rw [← hδ0n, hrj]
    have h3 := Int.natAbs_lt_natAbs_of_nonneg_of_lt h1 h2
    rwa [Int.natAbs_abs] at h3
  have hrz : δ - (δ j0 / δ0 j0) • δ0 = 0 := by
    rw [hr0, zero_smul] at hr
    funext i
    have h1 := congrFun hr i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left hb
  exact ⟨δ j0 / δ0 j0, sub_eq_zero.mp hrz⟩

/-- two-variable homogenization of `g` in degree `N`, evaluated at `A`, `B` -/
noncomputable def hom2 {R : Type*} [CommRing R] (N : ℕ) (g : Polynomial ℤ) (A B : R) : R :=
  MvPolynomial.aeval ![A, B] (g.homogenize N)

lemma hom2_mul {R : Type*} [CommRing R] (g1 g2 : Polynomial ℤ) {N1 N2 : ℕ}
    (h1 : g1.natDegree ≤ N1) (h2 : g2.natDegree ≤ N2) (A B : R) :
    hom2 (N1 + N2) (g1 * g2) A B = hom2 N1 g1 A B * hom2 N2 g2 A B := by
  unfold hom2
  rw [Polynomial.homogenize_mul _ _ h1 h2, map_mul]

lemma hom2_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℤ)
    (N : ℕ) (A B : R) : hom2 N (∑ i ∈ s, g i) A B = ∑ i ∈ s, hom2 N (g i) A B := by
  unfold hom2
  rw [Polynomial.homogenize_finsetSum, map_sum]

lemma hom2_C_mul_X_pow {R : Type*} [CommRing R] (c : ℤ) {m N : ℕ} (h : m ≤ N) (A B : R) :
    hom2 N (Polynomial.C c * Polynomial.X ^ m) A B = (c : R) * (A ^ m * B ^ (N - m)) := by
  unfold hom2
  rw [Polynomial.homogenize_C_mul, Polynomial.homogenize_X_pow h, map_mul, map_mul, map_pow,
    map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp

lemma hom2_X_pow_sub_one {R : Type*} [CommRing R] (m n : ℕ) (A B : R) :
    hom2 (m + n) (Polynomial.X ^ n - 1) A B = B ^ m * (A ^ n - B ^ n) := by
  unfold hom2
  rw [Polynomial.homogenize_sub, Polynomial.homogenize_X_pow (Nat.le_add_left n m),
    Polynomial.homogenize_one, map_sub, map_mul, map_pow, map_pow, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, Nat.add_sub_cancel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma hom2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (g : Polynomial ℤ) (A B : R) : φ (hom2 N g A B) = hom2 N g (φ A) (φ B) := by
  unfold hom2
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i
    fin_cases i <;> rfl

lemma hom2_field (N : ℕ) (g : Polynomial ℤ) (hg : g.natDegree ≤ N) (α β : ℂ) (hβ : β ≠ 0) :
    hom2 N g α β = Polynomial.aeval (α / β) g * β ^ N := by
  unfold hom2
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, ← Polynomial.homogenize_map,
    Polynomial.eval_homogenize ((Polynomial.natDegree_map_le).trans hg) _ (by simpa using hβ)]
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- evaluation of a monomial at the Kronecker point -/
lemma aeval_kpoint_monomial (d : ℕ) (ζ : ℂ) (c : Fin k →₀ ℕ) :
    MvPolynomial.aeval (fun i : Fin k => ζ ^ (d ^ (k - 1 - (i : ℕ)))) (monomial c (1 : ℤ)) =
      ζ ^ (wgt d k (fun i => c i)) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  unfold wgt
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm]

/-- At a good root of `krr d P` the polynomial `P` is generalized cyclotomic. -/
theorem genCyc_of_good_root (P : MvPolynomial (Fin k) ℤ) (hirr : Irreducible P) (D d L : ℕ)
    (hL : L = mannL P.support.card)
    (hD : ∀ u ∈ P.support, ∀ i, u i < D) (j0 : Fin k)
    (hj0 : ∀ u ∈ P.support, ∀ v ∈ P.support, ∀ j : Fin k, j < j0 → u j = v j)
    (ζ : ℂ) (hζ0 : ζ ≠ 0) (hroot : Polynomial.aeval ζ (krr d P) = 0)
    (n : ℕ) (hn : 0 < n) (hζn : ζ ^ n = 1)
    (hgood : ∀ δ : Fin k → ℤ, (∀ j, |δ j| ≤ ((2 * D ^ 2 : ℕ) : ℤ)) →
      (∀ j : Fin k, j ≤ j0 → δ j = 0) → ζ ^ ((L : ℤ) * cw d k δ) = 1 → δ = 0) :
    IsGenCyclotomic P := by
  classical
  have hsum : ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * ζ ^ (wgt d k (fun i => u i)) = 0 := by
    rw [← hroot]
    unfold krr
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    simp
  have hcls : ∀ x : ℂ, ∑ u ∈ P.support with ζ ^ (L * wgt d k (fun i => u i)) = x,
      ((coeff u P : ℤ) : ℂ) * ζ ^ (wgt d k (fun i => u i)) = 0 := by
    intro x
    rw [hL]
    exact mann_class P.support (fun u => coeff u P) (fun u => wgt d k (fun i => u i)) ζ n hn hζn
      hsum x
  have hres : ∀ u v : Fin k →₀ ℕ,
      ζ ^ (L * wgt d k (fun i => u i)) = ζ ^ (L * wgt d k (fun i => v i)) →
      ζ ^ ((L : ℤ) * cw d k (fun j => (u j : ℤ) - (v j : ℤ))) = 1 := by
    intro u v h
    have e : (fun j => (u j : ℤ) - (v j : ℤ)) = (fun j => (u j : ℤ)) - (fun j => (v j : ℤ)) := rfl
    rw [e, cw_sub, ← wgt_cast, ← wgt_cast, mul_sub, zpow_sub₀ hζ0, ← Nat.cast_mul,
      ← Nat.cast_mul, zpow_natCast, zpow_natCast, h]
    exact div_self (pow_ne_zero _ hζ0)
  obtain ⟨u0, hu0⟩ : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hirr.ne_zero
  obtain ⟨u1, hu1, hne1, hr1⟩ : ∃ u1 ∈ P.support, u1 ≠ u0 ∧
      ζ ^ (L * wgt d k (fun i => u1 i)) = ζ ^ (L * wgt d k (fun i => u0 i)) := by
    by_contra hno
    have hfil : (P.support.filter
        (fun u => ζ ^ (L * wgt d k (fun i => u i)) = ζ ^ (L * wgt d k (fun i => u0 i)))) =
        {u0} := by
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, h⟩
        by_contra hne
        exact hno ⟨u, hu, hne, h⟩
      · rintro rfl
        exact ⟨hu0, rfl⟩
    have h := hcls (ζ ^ (L * wgt d k (fun i => u0 i)))
    rw [hfil, Finset.sum_singleton] at h
    rcases mul_eq_zero.mp h with h | h
    · exact MvPolynomial.mem_support_iff.mp hu0 (by exact_mod_cast h)
    · exact pow_ne_zero _ hζ0 h
  have hbnd : ∀ u ∈ P.support, ∀ v ∈ P.support, ∀ j, |(u j : ℤ) - (v j : ℤ)| ≤ (D : ℤ) := by
    intro u hu v hv j
    have h1 := hD u hu j
    have h2 := hD v hv j
    rw [abs_le]
    constructor <;> omega
  have hDM : (D : ℤ) ≤ ((2 * D ^ 2 : ℕ) : ℤ) := by
    have h1 : D ≤ 2 * D ^ 2 := by
      rcases Nat.eq_zero_or_pos D with h | h
      · rw [h]
        simp
      · nlinarith
    exact_mod_cast h1
  obtain ⟨δ1, hδ1⟩ : ∃ δ1 : Fin k → ℤ, δ1 = fun j => (u1 j : ℤ) - (u0 j : ℤ) := ⟨_, rfl⟩
  have hδ1j : ∀ j, δ1 j = (u1 j : ℤ) - (u0 j : ℤ) := fun j => by rw [hδ1]
  have hδ1res : ζ ^ ((L : ℤ) * cw d k δ1) = 1 := by
    rw [hδ1]
    exact hres u1 u0 hr1
  have hδ1bnd : ∀ j, |δ1 j| ≤ (D : ℤ) := fun j => by
    rw [hδ1j]
    exact hbnd u1 hu1 u0 hu0 j
  have hδ1head : ∀ j : Fin k, j < j0 → δ1 j = 0 := fun j hj => by
    rw [hδ1j, hj0 u1 hu1 u0 hu0 j hj, sub_self]
  have hb : δ1 j0 ≠ 0 := by
    intro hb0
    have hz := hgood δ1 (fun j => (hδ1bnd j).trans hDM) (fun j hj => by
      rcases eq_or_lt_of_le hj with h | h
      · rw [h]
        exact hb0
      · exact hδ1head j h) hδ1res
    apply hne1
    ext i
    have h1 := congrFun hz i
    rw [hδ1j] at h1
    simp only [Pi.zero_apply] at h1
    omega
  have hline : ∀ u ∈ P.support, ∀ v ∈ P.support,
      ζ ^ (L * wgt d k (fun i => u i)) = ζ ^ (L * wgt d k (fun i => v i)) →
      (δ1 j0) • (fun j => (u j : ℤ) - (v j : ℤ)) = ((u j0 : ℤ) - (v j0 : ℤ)) • δ1 := by
    intro u hu v hv h
    have hz := hgood
      ((δ1 j0) • (fun j => (u j : ℤ) - (v j : ℤ)) - ((u j0 : ℤ) - (v j0 : ℤ)) • δ1) ?_ ?_ ?_
    · exact sub_eq_zero.mp hz
    · intro j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hδ1bnd j0
      have h2 := hbnd u hu v hv j
      have h3 := hbnd u hu v hv j0
      have h4 := hδ1bnd j
      have hD0 : (0 : ℤ) ≤ (D : ℤ) := Int.natCast_nonneg D
      calc |δ1 j0 * ((u j : ℤ) - (v j : ℤ)) - ((u j0 : ℤ) - (v j0 : ℤ)) * δ1 j|
          ≤ |δ1 j0 * ((u j : ℤ) - (v j : ℤ))| + |((u j0 : ℤ) - (v j0 : ℤ)) * δ1 j| := abs_sub _ _
        _ = |δ1 j0| * |(u j : ℤ) - (v j : ℤ)| + |(u j0 : ℤ) - (v j0 : ℤ)| * |δ1 j| := by
          rw [abs_mul, abs_mul]
        _ ≤ (D : ℤ) * D + (D : ℤ) * D :=
          add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hD0) (mul_le_mul h3 h4 (abs_nonneg _) hD0)
        _ = ((2 * D ^ 2 : ℕ) : ℤ) := by
          push_cast
          ring
    · intro j hj
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le hj with h' | h'
      · rw [h']
        ring
      · rw [hδ1head j h', hj0 u hu v hv j h']
        ring
    · rw [cw_sub, cw_smul, cw_smul, mul_sub, zpow_sub₀ hζ0]
      have e1 : ζ ^ ((L : ℤ) * (δ1 j0 * cw d k (fun j => (u j : ℤ) - (v j : ℤ)))) = 1 := by
        have e : (L : ℤ) * (δ1 j0 * cw d k (fun j => (u j : ℤ) - (v j : ℤ))) =
            ((L : ℤ) * cw d k (fun j => (u j : ℤ) - (v j : ℤ))) * δ1 j0 := by ring
        rw [e, zpow_mul, hres u v h, one_zpow]
      have e2 : ζ ^ ((L : ℤ) * (((u j0 : ℤ) - (v j0 : ℤ)) * cw d k δ1)) = 1 := by
        have e : (L : ℤ) * (((u j0 : ℤ) - (v j0 : ℤ)) * cw d k δ1) =
            ((L : ℤ) * cw d k δ1) * ((u j0 : ℤ) - (v j0 : ℤ)) := by ring
        rw [e, zpow_mul, hδ1res, one_zpow]
      rw [e1, e2, div_one]
  obtain ⟨δ0, hδ0, hgen⟩ := line_gen δ1 j0 hb
  have hmult : ∀ u ∈ P.support, ∀ v ∈ P.support,
      ζ ^ (L * wgt d k (fun i => u i)) = ζ ^ (L * wgt d k (fun i => v i)) →
      ∃ j : ℤ, (fun i => (u i : ℤ) - (v i : ℤ)) = j • δ0 ∧ |j| ≤ (D : ℤ) := by
    intro u hu v hv h
    obtain ⟨j, hj⟩ := hgen (fun i => (u i : ℤ) - (v i : ℤ)) (hline u hu v hv h)
    refine ⟨j, hj, ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, δ0 i ≠ 0 := by
      by_contra hno
      push_neg at hno
      exact hδ0 (funext hno)
    have h1 := congrFun hj i
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 := hbnd u hu v hv i
    rw [h1, abs_mul] at h2
    have h3 : 1 ≤ |δ0 i| := Int.one_le_abs hi
    nlinarith [abs_nonneg j]
  obtain ⟨a, ha⟩ : ∃ a : Fin k →₀ ℕ, ∀ i, a i = (δ0 i).toNat :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i => (δ0 i).toNat), fun i => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Fin k →₀ ℕ, ∀ i, b' i = (-δ0 i).toNat :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i => (-δ0 i).toNat), fun i => rfl⟩
  have hab : ∀ i, (a i : ℤ) - (b' i : ℤ) = δ0 i := by
    intro i
    rw [ha, hb']
    exact Int.toNat_sub_toNat_neg (δ0 i)
  have hab_ne : a ≠ b' := by
    intro h
    apply hδ0
    funext i
    have h1 := hab i
    rw [h, sub_self] at h1
    exact h1.symm
  obtain ⟨η, hη⟩ : ∃ η : ℂ, η = ζ ^ (cw d k δ0) := ⟨_, rfl⟩
  have hηn : η ^ n = 1 := by
    rw [hη, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζn, one_zpow]
  have hη0 : η ≠ 0 := by
    rw [hη]
    exact zpow_ne_zero _ hζ0
  have hint : IsIntegral ℤ η := by
    refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
    simp [hηn]
  have hμm : (minpoly ℤ η).Monic := minpoly.monic hint
  have hμη : Polynomial.aeval η (minpoly ℤ η) = 0 := minpoly.aeval ℤ η
  have hμdvd : ∀ g : Polynomial ℤ, Polynomial.aeval η g = 0 → minpoly ℤ η ∣ g :=
    fun g hg => minpoly.isIntegrallyClosed_dvd hint hg
  have hWa : ∀ c : Fin k →₀ ℕ, ζ ^ (wgt d k (fun i => c i)) = ζ ^ (cw d k (fun j => (c j : ℤ))) := by
    intro c
    rw [← wgt_cast, zpow_natCast]
  -- every class part of `P`, times one monomial, is a multiple of `Ψ`
  have hclass : ∀ x : ℂ, hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ))
      (monomial b' (1 : ℤ)) ∣ monomial (D • (a + b') + (minpoly ℤ η).natDegree • b') (1 : ℤ) *
        ∑ u ∈ P.support with ζ ^ (L * wgt d k (fun i => u i)) = x, monomial u (coeff u P) := by
    intro x
    rcases (P.support.filter
      (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x)).eq_empty_or_nonempty with hem | ⟨v0, hv0⟩
    · rw [hem, Finset.sum_empty, mul_zero]
      exact dvd_zero _
    · rw [Finset.mem_filter] at hv0
      have hj : ∀ u ∈ P.support.filter (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x),
          ∃ j : ℤ, (fun i => (u i : ℤ) - (v0 i : ℤ)) = j • δ0 ∧ |j| ≤ (D : ℤ) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        exact hmult u hu.1 v0 hv0.1 (hu.2.trans hv0.2.symm)
      choose! jf hjf using hj
      have hjnn : ∀ u ∈ P.support.filter (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x),
          (((D : ℤ) + jf u).toNat : ℤ) = (D : ℤ) + jf u ∧ ((D : ℤ) + jf u).toNat ≤ 2 * D := by
        intro u hu
        have h1 := (hjf u hu).2
        rw [abs_le] at h1
        have h2 : 0 ≤ (D : ℤ) + jf u := by linarith
        refine ⟨Int.toNat_of_nonneg h2, ?_⟩
        have h3 : (((D : ℤ) + jf u).toNat : ℤ) ≤ ((2 * D : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg h2]
          push_cast
          linarith
        exact_mod_cast h3
      obtain ⟨g, hg⟩ : ∃ g : Polynomial ℤ, g = ∑ u ∈ P.support.filter
          (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x),
          Polynomial.C (coeff u P) * Polynomial.X ^ (((D : ℤ) + jf u).toNat) := ⟨_, rfl⟩
      have hgdeg : g.natDegree ≤ 2 * D := by
        rw [hg]
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun u hu =>
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hjnn u hu).2)
      have hgη : Polynomial.aeval η g = 0 := by
        have hterm : ∀ u ∈ P.support.filter (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x),
            ((coeff u P : ℤ) : ℂ) * η ^ (((D : ℤ) + jf u).toNat) =
              (η ^ D / ζ ^ (wgt d k (fun i => v0 i))) *
                (((coeff u P : ℤ) : ℂ) * ζ ^ (wgt d k (fun i => u i))) := by
          intro u hu
          have e1 : η ^ (((D : ℤ) + jf u).toNat) = η ^ D * η ^ (jf u) := by
            rw [← zpow_natCast, (hjnn u hu).1, zpow_add₀ hη0, zpow_natCast]
          have e2 : η ^ (jf u) =
              ζ ^ (wgt d k (fun i => u i)) / ζ ^ (wgt d k (fun i => v0 i)) := by
            have e3 : (fun j => (u j : ℤ)) - (fun j => (v0 j : ℤ)) = jf u • δ0 := (hjf u hu).1
            rw [hη, ← zpow_mul, mul_comm, ← cw_smul, ← e3, cw_sub, zpow_sub₀ hζ0, ← hWa, ← hWa]
          rw [e1, e2]
          ring
        rw [hg, map_sum]
        have hterm' : ∀ u ∈ P.support.filter (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x),
            Polynomial.aeval η
              (Polynomial.C (coeff u P) * Polynomial.X ^ (((D : ℤ) + jf u).toNat)) =
              (η ^ D / ζ ^ (wgt d k (fun i => v0 i))) *
                (((coeff u P : ℤ) : ℂ) * ζ ^ (wgt d k (fun i => u i))) := by
          intro u hu
          rw [← hterm u hu, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
          simp
        rw [Finset.sum_congr rfl hterm', ← Finset.mul_sum, hcls x, mul_zero]
      obtain ⟨q, hq⟩ := hμdvd g hgη
      have hqdeg : q.natDegree ≤ 2 * D := by
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.natDegree_zero]
          exact Nat.zero_le _
        · have h1 := hμm.natDegree_mul' hq0
          rw [← hq] at h1
          omega
      have hprod : hom2 ((minpoly ℤ η).natDegree + 2 * D) g (monomial a (1 : ℤ))
          (monomial b' (1 : ℤ)) =
          hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ)) (monomial b' (1 : ℤ)) *
            hom2 (2 * D) q (monomial a (1 : ℤ)) (monomial b' (1 : ℤ)) := by
        rw [hq]
        exact hom2_mul (minpoly ℤ η) q le_rfl hqdeg _ _
      have hmono : ∀ u ∈ P.support.filter (fun u => ζ ^ (L * wgt d k (fun i => u i)) = x),
          monomial (D • (a + b') + (minpoly ℤ η).natDegree • b') (1 : ℤ) *
            monomial u (coeff u P) =
          monomial v0 (1 : ℤ) * hom2 ((minpoly ℤ η).natDegree + 2 * D)
            (Polynomial.C (coeff u P) * Polynomial.X ^ (((D : ℤ) + jf u).toNat))
            (monomial a (1 : ℤ)) (monomial b' (1 : ℤ)) := by
        intro u hu
        have hle : ((D : ℤ) + jf u).toNat ≤ (minpoly ℤ η).natDegree + 2 * D :=
          (hjnn u hu).2.trans (Nat.le_add_left _ _)
        rw [hom2_C_mul_X_pow _ hle, monomial_pow, monomial_pow, one_pow, one_pow,
          ← eq_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin k) ℤ) (coeff u P)]
        simp only [monomial_mul, C_mul_monomial, one_mul, mul_one]
        have hexp : D • (a + b') + (minpoly ℤ η).natDegree • b' + u =
            v0 + (((D : ℤ) + jf u).toNat • a +
              ((minpoly ℤ η).natDegree + 2 * D - ((D : ℤ) + jf u).toNat) • b') := by
          ext i
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 := congrFun (hjf u hu).1 i
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          have h2 := hab i
          have h3 := (hjnn u hu).1
          zify [hle]
          rw [h3]
          linear_combination h1 - jf u * h2
        rw [hexp]
      rw [Finset.mul_sum, Finset.sum_congr rfl hmono, ← Finset.mul_sum, ← hom2_sum, ← hg, hprod]
      exact (dvd_mul_right _ _).mul_left _
  have hΨP : hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ))
      (monomial b' (1 : ℤ)) ∣
      monomial (D • (a + b') + (minpoly ℤ η).natDegree • b') (1 : ℤ) * P := by
    have hP : ∑ x ∈ P.support.image (fun u => ζ ^ (L * wgt d k (fun i => u i))),
        ∑ u ∈ P.support with ζ ^ (L * wgt d k (fun i => u i)) = x, monomial u (coeff u P) =
        P := by
      rw [Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem _ hu)]
      exact MvPolynomial.support_sum_monomial_coeff P
    have h2 : hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ))
        (monomial b' (1 : ℤ)) ∣
        monomial (D • (a + b') + (minpoly ℤ η).natDegree • b') (1 : ℤ) *
          ∑ x ∈ P.support.image (fun u => ζ ^ (L * wgt d k (fun i => u i))),
            ∑ u ∈ P.support with ζ ^ (L * wgt d k (fun i => u i)) = x,
              monomial u (coeff u P) := by
      rw [Finset.mul_sum]
      exact Finset.dvd_sum fun x _ => hclass x
    rwa [hP] at h2
  have hprime : Prime P := hirr.prime
  obtain ⟨Hc, hHc⟩ := hΨP
  have hdvd : P ∣ hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ))
      (monomial b' (1 : ℤ)) * Hc := ⟨_, by rw [← hHc, mul_comm]⟩
  rcases hprime.dvd_or_dvd hdvd with h | h
  · obtain ⟨q, hq⟩ := hμdvd (Polynomial.X ^ n - 1) (by simp [hηn])
    have hqdeg : q.natDegree ≤ n := by
      by_cases hq0 : q = 0
      · rw [hq0, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · have h1 := hμm.natDegree_mul' hq0
        rw [← hq] at h1
        have h2 : (Polynomial.X ^ n - 1 : Polynomial ℤ).natDegree = n := by
          have := Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := n) (r := 1)
          simpa using this
        omega
    have h1 : hom2 ((minpoly ℤ η).natDegree + n) (Polynomial.X ^ n - 1) (monomial a (1 : ℤ))
        (monomial b' (1 : ℤ)) =
        hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ)) (monomial b' (1 : ℤ)) *
          hom2 n q (monomial a (1 : ℤ)) (monomial b' (1 : ℤ)) := by
      rw [hq]
      exact hom2_mul (minpoly ℤ η) q le_rfl hqdeg _ _
    rw [hom2_X_pow_sub_one] at h1
    have h3 : P ∣ (monomial b' (1 : ℤ)) ^ (minpoly ℤ η).natDegree *
        ((monomial a (1 : ℤ)) ^ n - (monomial b' (1 : ℤ)) ^ n) := by
      rw [h1]
      exact h.mul_right _
    rcases hprime.dvd_or_dvd h3 with h4 | h4
    · exact genCyc_of_dvd_monomial P hirr b' (hprime.dvd_of_dvd_pow h4)
    · refine ⟨hirr, n • a, n • b', ?_, ?_⟩
      · intro heq
        apply hab_ne
        ext i
        have h5 := DFunLike.congr_fun heq i
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h5
        exact Nat.eq_of_mul_eq_mul_left hn h5
      · rw [monomial_pow, monomial_pow, one_pow] at h4
        exact h4
  · obtain ⟨H', hH'⟩ := h
    have hMono : monomial (D • (a + b') + (minpoly ℤ η).natDegree • b') (1 : ℤ) =
        hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ)) (monomial b' (1 : ℤ)) *
          H' := by
      have h1 : monomial (D • (a + b') + (minpoly ℤ η).natDegree • b') (1 : ℤ) * P =
          (hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ))
            (monomial b' (1 : ℤ)) * H') * P := by
        rw [hHc, hH']
        ring
      exact mul_right_cancel₀ hirr.ne_zero h1
    have e1 := congrArg (MvPolynomial.aeval (fun i : Fin k => ζ ^ (d ^ (k - 1 - (i : ℕ))))) hMono
    rw [map_mul, aeval_kpoint_monomial] at e1
    have e2 : MvPolynomial.aeval (fun i : Fin k => ζ ^ (d ^ (k - 1 - (i : ℕ))))
        (hom2 (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ))
          (monomial b' (1 : ℤ))) = 0 := by
      have e3 := hom2_map
        (MvPolynomial.aeval (R := ℤ) (fun i : Fin k => ζ ^ (d ^ (k - 1 - (i : ℕ))))).toRingHom
        (minpoly ℤ η).natDegree (minpoly ℤ η) (monomial a (1 : ℤ)) (monomial b' (1 : ℤ))
      have e4 : ζ ^ (wgt d k (fun i => a i)) / ζ ^ (wgt d k (fun i => b' i)) = η := by
        rw [hη, hWa, hWa, ← zpow_sub₀ hζ0, ← cw_sub]
        congr 2
        funext i
        exact hab i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e3
      rw [e3, aeval_kpoint_monomial, aeval_kpoint_monomial,
        hom2_field _ _ le_rfl _ _ (pow_ne_zero _ hζ0), e4, hμη, zero_mul]
    rw [e2, zero_mul] at e1
    exact (pow_ne_zero _ hζ0 e1).elim


/- ASSEMBLY (session 4): step B for every `k`, by algebra alone. -/

/-- Some Kronecker substitution of `P` has a root that is neither zero nor a root of unity.
Otherwise, for one large `d`, Hajos gives many distinct roots, all roots of unity; by Mann's
theorem the terms of `P` split at each of them into classes with vanishing sums; only few roots
have classes spanning more than a line (`exists_good_root`), and at a root whose classes lie on
one line a cyclotomic polynomial in a monomial divides `P` (`genCyc_of_good_root`). -/
theorem krr_leaf (P : MvPolynomial (Fin k) ℤ) (hirr : Irreducible P)
    (hng : ¬ IsGenCyclotomic P)
    (hlc : ∀ m : MonomialOrder.{0, 0} (Fin k), IsUnit (m.leadingCoeff P)) :
    ∃ d : ℕ, (∀ u ∈ P.support, ∀ i, u i < d) ∧ ∃ z : ℂ, z ≠ 0 ∧
      Polynomial.aeval z (krr d P) = 0 ∧ ∀ n : ℕ, 0 < n → z ^ n ≠ 1 := by
  classical
  have hP := hirr.ne_zero
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ u ∈ P.support, ∀ i, u i < D := by
    refine ⟨P.support.sup (fun u => Finset.univ.sup (fun i => u i)) + 1, fun u hu i => ?_⟩
    have h1 : u i ≤ Finset.univ.sup (fun i => u i) :=
      Finset.le_sup (f := fun i => u i) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun i => u i) ≤
        P.support.sup (fun u => Finset.univ.sup (fun i => u i)) :=
      Finset.le_sup (f := fun u : Fin k →₀ ℕ => Finset.univ.sup (fun i => u i)) hu
    omega
  have hcard : 1 < P.support.card := by
    by_contra hc
    have hc1 : P.support.card = 1 := by
      have h1 : 0 < P.support.card :=
        Finset.card_pos.mpr (MvPolynomial.support_nonempty.mpr hP)
      omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
    have hPm : monomial u (coeff u P) = P := by
      have h1 := MvPolynomial.support_sum_monomial_coeff P
      rw [hu, Finset.sum_singleton] at h1
      exact h1
    have hdeg : (MonomialOrder.lex (σ := Fin k)).degree P = u := by
      have h1 := MonomialOrder.degree_mem_support (m := MonomialOrder.lex (σ := Fin k)) hP
      rw [hu, Finset.mem_singleton] at h1
      exact h1
    have hunit : IsUnit (coeff u P) := by
      have h1 := hlc (MonomialOrder.lex (σ := Fin k))
      unfold MonomialOrder.leadingCoeff at h1
      rw [hdeg] at h1
      exact h1
    apply hng
    refine genCyc_of_dvd_monomial P hirr u ?_
    obtain ⟨c, hc⟩ := hunit.exists_right_inv
    refine ⟨C c, ?_⟩
    rw [← hPm, mul_comm, C_mul_monomial, mul_comm]
    congr 1
    exact hc.symm
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  have hJ : ∃ j : Fin k, ∃ x ∈ P.support, ∃ y ∈ P.support, x j ≠ y j := by
    by_contra hno
    apply huv
    ext j
    by_contra hne
    exact hno ⟨j, u, hu, v, hv, hne⟩
  obtain ⟨j0, hj0P, hj0min⟩ := WellFounded.has_min (wellFounded_lt (α := Fin k))
    {j | ∃ x ∈ P.support, ∃ y ∈ P.support, x j ≠ y j} hJ
  have hj0 : ∀ x ∈ P.support, ∀ y ∈ P.support, ∀ j : Fin k, j < j0 → x j = y j := by
    intro x hx y hy j hj
    by_contra hne
    exact hj0min j ⟨x, hx, y, hy, hne⟩ hj
  obtain ⟨x, hx, y, hy, hxy⟩ := hj0P
  obtain ⟨x', hx', y', hy', hlt⟩ : ∃ x' ∈ P.support, ∃ y' ∈ P.support, x' j0 < y' j0 := by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = mannL P.support.card := ⟨_, rfl⟩
  have hLpos : 0 < L := by
    rw [hL]
    exact mannL_pos _
  obtain ⟨T, hT⟩ : ∃ T : ℕ,
      T = D * k + P.support.card * (2 * (2 * D ^ 2) + 1) ^ k * L * (2 * D ^ 2) * k := ⟨_, rfl⟩
  by_contra hcon
  have H : ∀ z : ℂ, z ≠ 0 → Polynomial.aeval z (krr (T + 2 * D ^ 2 + D + 1) P) = 0 →
      ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
    intro z hz0 hz
    by_contra hno
    apply hcon
    refine ⟨T + 2 * D ^ 2 + D + 1, fun w hw i => lt_of_lt_of_le (hD w hw i) (by omega),
      z, hz0, hz, fun n hn h1 => hno ⟨n, hn, h1⟩⟩
  obtain ⟨ζ, hζ0, hroot, ⟨n, hn, hζn⟩, hgood⟩ := exists_good_root P D L (2 * D ^ 2)
    (T + 2 * D ^ 2 + D + 1) hLpos hD j0 hj0 x' y' hx' hy' hlt (by omega) (by omega)
    (by rw [← hT]; omega) H
  exact hng (genCyc_of_good_root P hirr D (T + 2 * D ^ 2 + D + 1) L hL hD j0 hj0 ζ hζ0 hroot
    n hn hζn hgood)

/-- Step B: a zero off the unit circle on a monomial curve; from `krr_leaf`.
(Any other proof of this statement would do: `packet_of_root` allows every integer direction
`m` and every `c0` on the unit torus.) -/
theorem root_of_not_genCyc (P : MvPolynomial (Fin k) ℤ) (hirr : Irreducible P)
    (hng : ¬ IsGenCyclotomic P)
    (hlc : ∀ m : MonomialOrder.{0, 0} (Fin k), IsUnit (m.leadingCoeff P)) :
    ∃ (m : Fin k → ℤ) (c0 : Fin k → ℂ) (s0 s1 : ℂ), (∀ i, ‖c0 i‖ = 1) ∧ 1 < ‖s0‖ ∧
      sub1 P c0 m s0 = 0 ∧ s1 ≠ 0 ∧ sub1 P c0 m s1 ≠ 0 := by
  obtain ⟨d, hd, z, hz0, hz, hnot⟩ := krr_leaf P hirr hng hlc
  exact root_of_krr P d hirr.ne_zero hd hlc z hz0 hz hnot

/-- Existence of a wave packet, from step A (proved) and step B (reduced to `krr_leaf`). -/
theorem exists_packet (P : MvPolynomial (Fin k) ℤ) (hirr : Irreducible P)
    (hng : ¬ IsGenCyclotomic P)
    (hlc : ∀ m : MonomialOrder.{0, 0} (Fin k), IsUnit (m.leadingCoeff P)) :
    ∃ (l : Fin k → ℝ) (z : (Fin k → ℤ) → ℂ) (C : ℝ), z 0 ≠ 0 ∧
      (∀ t : Fin k → ℤ, ∑ u ∈ P.support, ((coeff u P : ℤ) : ℂ) * z (t - iv u) = 0) ∧
      ∀ t : Fin k → ℤ, t ≠ 0 → 0 ≤ ∑ i, l i * (t i : ℝ) → ‖z t‖ ≤ C * wtk t := by
  obtain ⟨m, c0, s0, s1, hc, h1, h0, hs1, hne⟩ := root_of_not_genCyc P hirr hng hlc
  obtain ⟨z, C, hz0, hz, hd⟩ := packet_of_root P m c0 hc s0 s1 h1 h0 hs1 hne
  exact ⟨fun i => (m i : ℝ), z, C, hz0, hz, hd⟩

/-- The case left over by T1, T2 and T3 (the toral case); it follows from the wave criterion,
the summation lemma and `exists_packet`. -/
theorem core_toral (P : MvPolynomial (Fin k) ℤ) (hirr : Irreducible P)
    (hng : ¬ IsGenCyclotomic P)
    (hlc : ∀ m : MonomialOrder.{0, 0} (Fin k), IsUnit (m.leadingCoeff P)) :
    SpacedPolynomialProperty P := by
  obtain ⟨l, z, C, h0, hz, hd⟩ := exists_packet P hirr hng hlc
  obtain ⟨N, hN, hs⟩ := small_of_decay l z C h0 hd
  exact spaced_of_wave P N hN l z hz hs

end OMA.W466903

theorem OMA.solution : type_of% @OMA.S_mo_466903.main := by
  intro k P hP hirr hng
  classical
  by_cases hlc : ∀ m : MonomialOrder.{0, 0} (Fin k), IsUnit (m.leadingCoeff P)
  · by_cases hsr : ∃ a b : Fin k →₀ ℕ,
        monomial a (1 : ℤ) * P = monomial b 1 * OMA.W466903.rev (P.support.sup id) P ∨
        monomial a (1 : ℤ) * P = -(monomial b 1 * OMA.W466903.rev (P.support.sup id) P)
    · by_cases hm : ∃ (E : MvPolynomial (Fin k) ℤ) (C : ℕ),
          (∀ b : Fin k →₀ ℕ, ¬ P ∣ monomial b (1 : ℤ) * E) ∧
          ∀ H : MvPolynomial (Fin k) ℤ,
            OMA.W466903.sqn (E * H) ≤ (C : ℤ) * OMA.W466903.sqn (P * H)
      · obtain ⟨E, C, h1, h2⟩ := hm
        exact OMA.W466903.spaced_of_multiplier P E C h1 h2
      · exact OMA.W466903.core_toral P hirr hng hlc
    · refine OMA.W466903.spaced_of_not_selfRec P hP (P.support.sup id)
        (fun u hu => Finset.le_sup (f := id) hu) ?_
      intro a b
      constructor
      · intro h
        exact hsr ⟨a, b, Or.inl h⟩
      · intro h
        exact hsr ⟨a, b, Or.inr h⟩
  · obtain ⟨m, hm⟩ := not_forall.mp hlc
    exact OMA.W466903.spaced_of_leadingCoeff P m hm
