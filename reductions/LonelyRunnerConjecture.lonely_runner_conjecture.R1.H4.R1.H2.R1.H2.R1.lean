import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1
import Mathlib

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H1.lean (zonotope merge, shifts by multiples of 1/D, rational witness)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.lean (sieve statements, normalization mod 10p, product bound)

/-!
# Ten runners from nine runners and four prime sieves

The step asks for a rational time with separation `1/10` for nine speeds with gcd 1 and some size and gap conditions. This
reduction needs only the gcd condition. It follows Trakulthongchai (arXiv:2511.22427) and Rosenfeld (arXiv:2512.01912).

Hypotheses: `H1` is the nine-runner theorem (eight speeds, separation `1/9`). `H2`, `H3`, `H4` are the sieve mod `10 p` for the
46 primes `89 .. 379` listed there, in the form of the ten-runner reduction of the other branch.

Proved in this file, for nine speeds `w` with gcd 1 and no rational time:
1. *Merge* (`mss_gcd_sum_reduction_gen`, Malikiosis, Santos, Schymura). `H1` gives separation `1/9` for at most eight speeds
   (`pad_eight`). If the sum of the subset gcds of `w` exceeds `45 ^ 8`, two directions of a zonotope merge and eight speeds
   suffice, at the loss `1/90 = 1/9 - 1/10`. So `∑ w ≤ 45 ^ 8`.
2. *Counts* (`count_lt`). At most seven speeds are even and at most six are multiples of 5: otherwise a time for these speeds,
   divided by `D = 2` or `5`, has a shift by a multiple of `1/D` that also serves the others.
3. *Small divisors*. Each `j ≤ 10` divides a speed, by the time `1/j`. So `2520 ∣ ∏ w`.
4. *Sieve* (`dvd_prod_of_mod_10p`). Every sieve prime divides `∏ w`.
5. *Size*. `9 ^ 9 * ∏ w ≤ (∑ w) ^ 9 ≤ 45 ^ 72 < 9 ^ 9 * 2520 * ∏ P`, a contradiction.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1

/-- Nine runners, without extra hypotheses: eight distinct positive integer speeds have a rational time `a / q` at which
every speed is at distance at least `1/9` from the integers. -/
def H1 : Prop :=
  ∀ w : Fin 8 → ℕ, (∀ i : Fin 8, 0 < w i) → StrictMono w →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q

/-- Prime sieve mod `10 * p` for the 26 primes 89..239: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H2 : Prop :=
  ∀ p ∈ ({89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- Prime sieve mod `10 * p` for the 9 primes 241..283: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H3 : Prop :=
  ∀ p ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- Prime sieve mod `10 * p` for the 11 primes 293..379: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H4 : Prop :=
  ∀ p ∈ ({293, 307, 311, 313, 317, 337, 347, 349, 359, 367, 379} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

section ReductionProofs

/-! ### Distances on the circle and the zonotope merge -/

private lemma unitAddCircle_dist_neg (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right, QuotientAddGroup.mk_neg, norm_neg]

private lemma unitAddCircle_dist_abs_single (x : ℝ) :
    dist ((|x| : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, unitAddCircle_dist_neg]

private lemma unitAddCircle_dist_eq_abs_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
    dist (x : UnitAddCircle) 0 = |x| := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  have hround_zero : round x = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
      have hint : (1 : ℤ) ≤ |round x| := Int.one_le_abs hne
      exact_mod_cast hint
    have h2 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have h3 : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
      calc
        |(round x : ℝ)| = |((round x : ℝ) - x) + x| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x| := by rw [abs_sub_comm]
    linarith
  rw [hround_zero, Int.cast_zero, sub_zero]

private lemma unitAddCircle_int_cast_eq_zero (z : ℤ) :
    (((z : ℝ) : UnitAddCircle)) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

private lemma unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
    (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq]
  set m : ℤ := round x
  rcases le_or_gt m k with hmk | hkm
  · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    have hle : δ ≤ x - (m : ℝ) := by linarith
    exact hle.trans (le_abs_self _)
  · have hkm1 : k + 1 ≤ m := Int.add_one_le_iff.mpr hkm
    have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm1
    have hle : δ ≤ -(x - (m : ℝ)) := by linarith
    exact hle.trans (neg_le_abs _)

private lemma mss_gcd_eq_nat_gcd (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)
  · exact GCDMonoid.dvd_gcd (Nat.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)

private lemma finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ) :
    ∃ c : ι → ℤ, ((s.gcd w : ℕ) : ℤ) = ∑ i ∈ s, c i * (w i : ℤ) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact ⟨fun _ => 0, by simp⟩
  | cons a s has ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_cons, mss_gcd_eq_nat_gcd]
    let A := Nat.gcdA (w a) (s.gcd w)
    let B := Nat.gcdB (w a) (s.gcd w)
    refine ⟨fun i => if i = a then A else B * c i, ?_⟩
    rw [Finset.sum_cons]
    dsimp only
    rw [if_pos rfl]
    have hsum : ∑ x ∈ s, (if x = a then A else B * c x) * (w x : ℤ) =
        B * ∑ x ∈ s, c x * (w x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => has (h ▸ hx)
      rw [if_neg hne, mul_assoc]
    rw [hsum, ← hc]
    have hbez := Nat.gcd_eq_gcd_ab (w a) (s.gcd w)
    linarith

private lemma exists_short_nonproportional_vec_gen {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ_pos : 0 < ℓ)
    {w : Fin k → ℕ} (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (hsum : ℓ ^ (k - 1) < ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) :
    ∃ (q : Fin k → ℤ) (β : ℝ),
      (¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) ∧
      (∀ i : Fin k, |(q i : ℝ) + β * (w i : ℝ)| ≤ 1 / (ℓ : ℝ)) := by
  obtain ⟨c, hc0⟩ := finset_gcd_bezout (Finset.univ : Finset (Fin k)) w
  rw [hgcd] at hc0
  have hc : ∑ i : Fin k, c i * (w i : ℤ) = 1 := hc0.symm
  have : NeZero ℓ := ⟨Nat.ne_of_gt hℓ_pos⟩
  let bLin : (Fin k → ZMod ℓ) → ZMod ℓ := fun y => ∑ i : Fin k, (c i : ZMod ℓ) * y i
  have hbLin_w : bLin (fun i => (w i : ZMod ℓ)) = 1 := by
    have h := congr_arg (Int.cast : ℤ → ZMod ℓ) hc
    simpa [bLin, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h
  have hbLin_add : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i + t * (w i : ZMod ℓ)) = bLin y + t := by
    intro y t
    dsimp [bLin]
    have h1 : ∑ i : Fin k, (c i : ZMod ℓ) * (y i + t * (w i : ZMod ℓ)) =
        (∑ i : Fin k, (c i : ZMod ℓ) * y i) +
        t * (∑ i : Fin k, (c i : ZMod ℓ) * (w i : ZMod ℓ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    change bLin y + t * bLin (fun i => (w i : ZMod ℓ)) = bLin y + t
    rw [hbLin_w, mul_one]
  have hbLin_sub : ∀ (y : Fin k → ZMod ℓ) (t : ZMod ℓ),
      bLin (fun i => y i - t * (w i : ZMod ℓ)) = bLin y - t := by
    intro y t
    have h := hbLin_add y (-t)
    simpa [sub_eq_add_neg, neg_mul] using h
  let kerEquiv : { u : Fin k → ZMod ℓ // bLin u = 0 } × ZMod ℓ ≃ (Fin k → ZMod ℓ) :=
    { toFun := fun p i => p.1.1 i + p.2 * (w i : ZMod ℓ)
      invFun := fun y => (⟨fun i => y i - bLin y * (w i : ZMod ℓ), by
        rw [hbLin_sub, sub_self]⟩, bLin y)
      left_inv := by
        rintro ⟨⟨u, hu⟩, t⟩
        have hL : bLin (fun i => u i + t * (w i : ZMod ℓ)) = t := by
          rw [hbLin_add, hu, zero_add]
        ext i
        · dsimp; rw [hL]; ring
        · dsimp; exact hL
      right_inv := by
        intro y; ext i; dsimp; ring }
  have hcard_ker : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } = ℓ ^ (k - 1) := by
    have hcard := Fintype.card_congr kerEquiv
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    have hk_eq : ℓ ^ k = ℓ ^ (k - 1) * ℓ := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hk_eq] at hcard
    exact Nat.mul_right_cancel hℓ_pos hcard
  let NP : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
  let Idx : Type := Σ S : { S : Finset (Fin k) // S ∈ NP }, Fin (S.1.gcd w)
  have hcard_idx : Fintype.card Idx = ∑ S ∈ NP, S.gcd w := by
    dsimp [Idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach NP (fun S => S.gcd w)
  have hsub_ne : ∀ {S : Finset (Fin k)}, S ∈ NP → S.Nonempty :=
    fun hS => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have hsub_gcd_pos : ∀ {S : Finset (Fin k)}, S ∈ NP → 0 < S.gcd w := by
    intro S hS
    obtain ⟨i₀, hi₀⟩ := hsub_ne hS
    have hdvd : S.gcd w ∣ w i₀ := Finset.gcd_dvd hi₀
    rcases Nat.eq_zero_or_pos (S.gcd w) with h0 | hpos
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd (Nat.ne_of_gt (hw i₀))
    · exact hpos
  let alphaVal : Idx → ℝ := fun x => (x.2.val : ℝ) / ((x.1.1.gcd w : ℕ) : ℝ)
  have halpha_nonneg : ∀ x : Idx, 0 ≤ alphaVal x := fun x => by dsimp [alphaVal]; positivity
  have halpha_lt_one : ∀ x : Idx, alphaVal x < 1 := by
    intro x
    dsimp [alphaVal]
    have hg : (0 : ℝ) < ((x.1.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    rw [div_lt_one hg]
    exact Nat.cast_lt.mpr x.2.isLt
  let zVec : Idx → Fin k → ℤ := fun x i =>
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    if i ∈ x.1.1 then - ((x.2.val : ℤ) * (q_div : ℤ))
    else ⌊(1 : ℝ) - alphaVal x * (w i : ℝ)⌋
  have hz_mem : ∀ (x : Idx) {i : Fin k}, i ∈ x.1.1 →
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 := by
    intro x i hi
    let g : ℕ := x.1.1.gcd w
    let q_div : ℕ := w i / g
    have hz : zVec x i = - ((x.2.val : ℤ) * (q_div : ℤ)) := by simp [zVec, hi, g, q_div]
    have hdvd : g ∣ w i := Finset.gcd_dvd hi
    have hmul : q_div * g = w i := Nat.div_mul_cancel hdvd
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos x.1.2)
    have hmul_real : (q_div : ℝ) * (g : ℝ) = (w i : ℝ) := by exact_mod_cast hmul
    have ha : alphaVal x = (x.2.val : ℝ) / (g : ℝ) := rfl
    rw [hz, ha, ← hmul_real]
    push_cast
    field_simp [ne_of_gt hg_pos]
    ring
  have hz_not_mem : ∀ (x : Idx) {i : Fin k}, i ∉ x.1.1 →
      0 < (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i hi
    dsimp [zVec]
    simp only [hi, ↓reduceIte]
    have h1 := Int.sub_one_lt_floor ((1 : ℝ) - alphaVal x * (w i : ℝ))
    have h2 := Int.floor_le ((1 : ℝ) - alphaVal x * (w i : ℝ))
    constructor <;> linarith
  have hz_Icc : ∀ (x : Idx) (i : Fin k),
      0 ≤ (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ∧
        (zVec x i : ℝ) + alphaVal x * (w i : ℝ) ≤ 1 := by
    intro x i
    by_cases hi : i ∈ x.1.1
    · rw [hz_mem x hi]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨hpos, hle⟩ := hz_not_mem x hi; exact ⟨le_of_lt hpos, hle⟩
  have hz_zero_iff : ∀ (x : Idx) (i : Fin k),
      (zVec x i : ℝ) + alphaVal x * (w i : ℝ) = 0 ↔ i ∈ x.1.1 := by
    intro x i
    constructor
    · intro h0
      by_contra hi
      have hpos := (hz_not_mem x hi).1
      linarith
    · exact hz_mem x
  have hz_inj : ∀ {x₁ x₂ : Idx} {m : ℤ},
      (∀ i : Fin k, zVec x₁ i - zVec x₂ i = m * (w i : ℤ)) → x₁ = x₂ := by
    intro x₁ x₂ m hmod
    obtain ⟨i₁, hi₁⟩ := hsub_ne x₁.1.2
    obtain ⟨i₂, hi₂⟩ := hsub_ne x₂.1.2
    have hm_le : (m : ℝ) ≤ alphaVal x₂ - alphaVal x₁ := by
      have hz1 := hz_mem x₁ hi₁
      have hz2 := (hz_Icc x₂ i₁).1
      have hdiff : (zVec x₁ i₁ : ℝ) - (zVec x₂ i₁ : ℝ) = (m : ℝ) * (w i₁ : ℝ) := by
        exact_mod_cast hmod i₁
      have hw1 : (0 : ℝ) < (w i₁ : ℝ) := Nat.cast_pos.mpr (hw i₁)
      have hprod : 0 ≤ (alphaVal x₂ - alphaVal x₁ - (m : ℝ)) * (w i₁ : ℝ) := by linarith
      have hnonneg : 0 ≤ alphaVal x₂ - alphaVal x₁ - (m : ℝ) :=
        nonneg_of_mul_nonneg_left hprod hw1
      linarith
    have hm_ge : alphaVal x₂ - alphaVal x₁ ≤ (m : ℝ) := by
      have hz2 := hz_mem x₂ hi₂
      have hz1 := (hz_Icc x₁ i₂).1
      have hdiff : (zVec x₁ i₂ : ℝ) - (zVec x₂ i₂ : ℝ) = (m : ℝ) * (w i₂ : ℝ) := by
        exact_mod_cast hmod i₂
      have hw2 : (0 : ℝ) < (w i₂ : ℝ) := Nat.cast_pos.mpr (hw i₂)
      have hprod : 0 ≤ ((m : ℝ) - (alphaVal x₂ - alphaVal x₁)) * (w i₂ : ℝ) := by linarith
      have hnonneg : 0 ≤ (m : ℝ) - (alphaVal x₂ - alphaVal x₁) :=
        nonneg_of_mul_nonneg_left hprod hw2
      linarith
    have hm_eq : (m : ℝ) = alphaVal x₂ - alphaVal x₁ := le_antisymm hm_le hm_ge
    have ha1_0 := halpha_nonneg x₁
    have ha1_1 := halpha_lt_one x₁
    have ha2_0 := halpha_nonneg x₂
    have ha2_1 := halpha_lt_one x₂
    have hm_gt : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have hm_lt : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hm_gt_int : (-1 : ℤ) < m := Int.cast_lt.mp hm_gt
    have hm_lt_int : m < 1 := Int.cast_lt.mp hm_lt
    have hm0 : m = 0 := by omega
    have halpha : alphaVal x₁ = alphaVal x₂ := by
      rw [hm0, Int.cast_zero] at hm_eq
      linarith
    have hz_eq : ∀ i : Fin k, zVec x₁ i = zVec x₂ i := by
      intro i
      have h := hmod i
      rw [hm0, zero_mul, sub_eq_zero] at h
      exact h
    have hS_eq : x₁.1 = x₂.1 := by
      apply Subtype.ext
      ext i
      rw [← hz_zero_iff x₁ i, ← hz_zero_iff x₂ i, hz_eq i, halpha]
    rcases x₁ with ⟨S₁, r₁⟩
    rcases x₂ with ⟨S₂, r₂⟩
    dsimp at hS_eq
    subst hS_eq
    congr 1
    apply Fin.ext
    dsimp [alphaVal] at halpha
    have hg_pos : (0 : ℝ) < ((S₁.1.gcd w : ℕ) : ℝ) := Nat.cast_pos.mpr (hsub_gcd_pos S₁.2)
    have hr_real : (r₁.val : ℝ) = (r₂.val : ℝ) := (div_left_inj' (ne_of_gt hg_pos)).mp halpha
    exact_mod_cast hr_real
  let proj : Idx → { u : Fin k → ZMod ℓ // bLin u = 0 } :=
    fun x => (kerEquiv.symm (fun i => (zVec x i : ZMod ℓ))).1
  have hcard_lt : Fintype.card { u : Fin k → ZMod ℓ // bLin u = 0 } < Fintype.card Idx := by
    rw [hcard_ker, hcard_idx]
    exact hsum
  obtain ⟨x₁, x₂, hne, hproj⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hcard_lt
  let y₁ : Fin k → ZMod ℓ := fun i => (zVec x₁ i : ZMod ℓ)
  let y₂ : Fin k → ZMod ℓ := fun i => (zVec x₂ i : ZMod ℓ)
  let t_mod : ZMod ℓ := bLin y₁ - bLin y₂
  let m : ℤ := (t_mod.val : ℤ)
  have hdvd : ∀ i : Fin k, (ℓ : ℤ) ∣ (zVec x₁ i - zVec x₂ i - m * (w i : ℤ)) := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h_eq_i := congr_fun (congr_arg Subtype.val hproj) i
    dsimp [proj, kerEquiv] at h_eq_i
    have ht_cast : (m : ZMod ℓ) = t_mod := by
      dsimp [m]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    push_cast
    rw [ht_cast]
    dsimp [t_mod, y₁, y₂]
    linear_combination h_eq_i
  let q : Fin k → ℤ := fun i => Classical.choose (hdvd i)
  have hq_spec : ∀ i : Fin k, zVec x₁ i - zVec x₂ i - m * (w i : ℤ) = (ℓ : ℤ) * q i :=
    fun i => Classical.choose_spec (hdvd i)
  have hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ) := by
    rintro ⟨γ, hγ⟩
    have hreal : ∀ i : Fin k,
        (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) = ((m : ℝ) + (ℓ : ℝ) * γ) * (w i : ℝ) := by
      intro i
      have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
          (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
      rw [hγ i] at hi
      linarith
    let m' : ℤ := ∑ i : Fin k, c i * (zVec x₁ i - zVec x₂ i)
    have hm'_real : (m' : ℝ) = (m : ℝ) + (ℓ : ℝ) * γ := by
      dsimp [m']
      push_cast
      have hsum_eq : ∑ i : Fin k, (c i : ℝ) * ((zVec x₁ i : ℝ) - (zVec x₂ i : ℝ)) =
          ((m : ℝ) + (ℓ : ℝ) * γ) * ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hreal i]
        ring
      have hc_real : ∑ i : Fin k, (c i : ℝ) * (w i : ℝ) = 1 := by exact_mod_cast hc
      rw [hsum_eq, hc_real, mul_one]
    have hmod_m' : ∀ i : Fin k, zVec x₁ i - zVec x₂ i = m' * (w i : ℤ) := by
      intro i
      have hi := hreal i
      rw [← hm'_real] at hi
      exact_mod_cast hi
    exact hne (hz_inj hmod_m')
  let β : ℝ := (alphaVal x₁ - alphaVal x₂ + (m : ℝ)) / (ℓ : ℝ)
  refine ⟨q, β, hnot_prop, ?_⟩
  intro i
  have hℓ_real_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  have hlin : (ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ)) =
      ((zVec x₁ i : ℝ) + alphaVal x₁ * (w i : ℝ)) -
      ((zVec x₂ i : ℝ) + alphaVal x₂ * (w i : ℝ)) := by
    have hi : (zVec x₁ i : ℝ) - (zVec x₂ i : ℝ) - (m : ℝ) * (w i : ℝ) =
        (ℓ : ℝ) * (q i : ℝ) := by exact_mod_cast hq_spec i
    dsimp [β]
    field_simp [ne_of_gt hℓ_real_pos]
    linarith
  obtain ⟨hz1_0, hz1_1⟩ := hz_Icc x₁ i
  obtain ⟨hz2_0, hz2_1⟩ := hz_Icc x₂ i
  have habs_mul : |(ℓ : ℝ) * ((q i : ℝ) + β * (w i : ℝ))| ≤ 1 := by
    rw [hlin, abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hℓ_real_pos] at habs_mul
  rw [le_div_iff₀ hℓ_real_pos]
  linarith

private lemma exists_merged_speeds {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hmono : StrictMono w) {q : Fin k → ℤ}
    (hnot_prop : ¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) :
    ∃ (Δw Δq : ℤ) (m : ℕ) (u : Fin m → ℕ),
      1 ≤ m ∧ m < k ∧ (∀ j : Fin m, 0 < u j) ∧ StrictMono u ∧
      ∀ i : Fin k, ∃ j : Fin m, |q i * Δw - (w i : ℤ) * Δq| = (u j : ℤ) := by
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ratio : Fin k → ℝ := fun i => (q i : ℝ) / (w i : ℝ)
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ ratio huniv_ne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ ratio huniv_ne
  have hlt_ratio : ratio i_min < ratio i_max := by
    rcases lt_or_eq_of_le (hmin i_max (Finset.mem_univ _)) with hlt | heq
    · exact hlt
    · exfalso
      apply hnot_prop
      refine ⟨ratio i_min, fun i => ?_⟩
      have hi_ge := hmin i (Finset.mem_univ _)
      have hi_le := hmax i (Finset.mem_univ _)
      have hi_eq : ratio i = ratio i_min := by linarith
      dsimp [ratio] at hi_eq
      have hwi : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
      exact (div_eq_iff (ne_of_gt hwi)).mp hi_eq
  have hne_idx : i_min ≠ i_max := fun h => by rw [h] at hlt_ratio; exact lt_irrefl _ hlt_ratio
  let a : Fin k := if i_min < i_max then i_min else i_max
  let b : Fin k := if i_min < i_max then i_max else i_min
  have hab_lt : a < b := by
    dsimp [a, b]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne_idx.symm
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  have hwa_lt_wb : w a < w b := hmono hab_lt
  let Δw : ℤ := (w b : ℤ) - (w a : ℤ)
  let Δq : ℤ := q b - q a
  have hΔw_pos : (0 : ℝ) < (Δw : ℝ) := by
    dsimp [Δw]
    push_cast
    exact sub_pos.mpr (Nat.cast_lt.mpr hwa_lt_wb)
  have hdet_ne : ∀ i : Fin k, q i * Δw - (w i : ℤ) * Δq ≠ 0 := by
    intro i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
    have hwa_pos : (0 : ℝ) < (w a : ℝ) := Nat.cast_pos.mpr (hw a)
    have hwb_pos : (0 : ℝ) < (w b : ℝ) := Nat.cast_pos.mpr (hw b)
    have hreal_ne : (q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ) ≠ 0 := by
      by_cases hcond : i_min < i_max
      · have ha_eq : a = i_min := if_pos hcond
        have hb_eq : b = i_max := if_pos hcond
        have hi_le : ratio i ≤ ratio b := by rw [hb_eq]; exact hmax i (Finset.mem_univ _)
        have ha_lt_b : ratio a < ratio b := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_le ha_lt_b
        rw [div_lt_div_iff₀ hwa_pos hwb_pos] at ha_lt_b
        rw [div_le_div_iff₀ hwi_pos hwb_pos] at hi_le
        have h1 : (q i : ℝ) * (w b : ℝ) ≤ (q b : ℝ) * (w i : ℝ) := hi_le
        have h2 : (q a : ℝ) * (w b : ℝ) < (q b : ℝ) * (w a : ℝ) := ha_lt_b
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) < 0 := by
          calc
            ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ)
              = ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by ring
            _ < 0 := by
              have hterm1 : ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
              have hterm2 : (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) < 0 :=
                mul_neg_of_pos_of_neg hwi_pos (by linarith)
              linarith
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
      · have ha_eq : a = i_max := if_neg hcond
        have hb_eq : b = i_min := if_neg hcond
        have hi_ge : ratio b ≤ ratio i := by rw [hb_eq]; exact hmin i (Finset.mem_univ _)
        have hb_lt_a : ratio b < ratio a := by rw [ha_eq, hb_eq]; exact hlt_ratio
        dsimp [ratio] at hi_ge hb_lt_a
        rw [div_lt_div_iff₀ hwb_pos hwa_pos] at hb_lt_a
        rw [div_le_div_iff₀ hwb_pos hwi_pos] at hi_ge
        have h1 : (q b : ℝ) * (w i : ℝ) ≤ (q i : ℝ) * (w b : ℝ) := hi_ge
        have h2 : (q b : ℝ) * (w a : ℝ) < (q a : ℝ) * (w b : ℝ) := hb_lt_a
        have hΔw_eq : (Δw : ℝ) = (w b : ℝ) - (w a : ℝ) := by dsimp [Δw]; push_cast; rfl
        have hΔq_eq : (Δq : ℝ) = (q b : ℝ) - (q a : ℝ) := by dsimp [Δq]; push_cast; rfl
        rw [hΔw_eq, hΔq_eq]
        have hprod : 0 < ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
            (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by
          calc
            0 < ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) * ((w b : ℝ) - (w a : ℝ)) +
                (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) := by
              have hterm1 : 0 ≤ ((q i : ℝ) * (w b : ℝ) - (q b : ℝ) * (w i : ℝ)) *
                  ((w b : ℝ) - (w a : ℝ)) :=
                mul_nonneg (by linarith) (by linarith)
              have hterm2 : 0 < (w i : ℝ) * ((q a : ℝ) * (w b : ℝ) - (q b : ℝ) * (w a : ℝ)) :=
                mul_pos hwi_pos (by linarith)
              linarith
            _ = ((q i : ℝ) * ((w b : ℝ) - (w a : ℝ)) -
                (w i : ℝ) * ((q b : ℝ) - (q a : ℝ))) * (w b : ℝ) := by ring
        intro hzero
        rw [hzero, zero_mul] at hprod
        exact lt_irrefl 0 hprod
    intro hzero
    apply hreal_ne
    exact_mod_cast hzero
  have hdet_ab : q a * Δw - (w a : ℤ) * Δq = q b * Δw - (w b : ℤ) * Δq := by
    dsimp [Δw, Δq]
    ring
  let D : Fin k → ℕ := fun i => (q i * Δw - (w i : ℤ) * Δq).natAbs
  let U : Finset ℕ := (Finset.univ.erase b).image D
  have ha_mem_erase : a ∈ Finset.univ.erase b :=
    Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_univ a⟩
  have hU_nonempty : U.Nonempty := ⟨D a, Finset.mem_image_of_mem D ha_mem_erase⟩
  let m : ℕ := U.card
  have hm_ge : 1 ≤ m := Finset.card_pos.mpr hU_nonempty
  have hm_lt : m < k := by
    calc
      m ≤ (Finset.univ.erase b).card := Finset.card_image_le
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
      _ < k := by omega
  let emb := U.orderEmbOfFin rfl
  let u : Fin m → ℕ := fun j => emb j
  have hu_mono : StrictMono u := emb.strictMono
  have hu_pos : ∀ j : Fin m, 0 < u j := by
    intro j
    have hj_mem : u j ∈ U := Finset.orderEmbOfFin_mem U rfl j
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hj_mem
    rw [← hi_eq]
    exact Int.natAbs_pos.mpr (hdet_ne i)
  refine ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, ?_⟩
  intro i
  have hDi_mem : D i ∈ U := by
    by_cases hib : i = b
    · subst hib
      have hDa_eq : D b = D a := by
        dsimp [D]
        rw [hdet_ab]
      rw [hDa_eq]
      exact Finset.mem_image_of_mem D ha_mem_erase
    · exact Finset.mem_image_of_mem D (Finset.mem_erase.mpr ⟨hib, Finset.mem_univ i⟩)
  have hDi_range : D i ∈ Set.range emb := by
    rw [Finset.range_orderEmbOfFin]
    exact hDi_mem
  obtain ⟨j, hj⟩ := hDi_range
  refine ⟨j, ?_⟩
  have hcast : ((D i : ℕ) : ℤ) = |q i * Δw - (w i : ℤ) * Δq| := Int.natCast_natAbs _
  rw [← hcast, ← hj]

private lemma mss_gcd_sum_reduction_gen (k ℓ : ℕ) (δ₁ δ : ℝ) (hk : 3 ≤ k)
    (hℓ : 2 ≤ ℓ)
    (hgap : δ + 1 / (2 * (ℓ : ℝ)) ≤ δ₁)
    (w : Fin k → ℕ) (hw : ∀ i : Fin k, 0 < w i) (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hsum : ℓ ^ (k - 1) < ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ₁) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ := by
  obtain ⟨q, β, hnot_prop, hshort⟩ := exists_short_nonproportional_vec_gen hk (by omega) hw hgcd hsum
  obtain ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, hu_cover⟩ :=
    exists_merged_speeds hk hw hmono hnot_prop
  obtain ⟨τ, hτ_nonneg, hτ⟩ := h_smaller m hm_ge hm_lt u hu_pos hu_mono
  let s : ℝ := τ * (Δw : ℝ)
  let t₀ : ℝ := -τ * (Δq : ℝ)
  let sqReal : Fin k → ℝ := fun i => s * (q i : ℝ) + t₀ * (w i : ℝ)
  have hdist_sq : ∀ i : Fin k,
      dist ((sqReal i : ℝ) : UnitAddCircle) 0 ≥ δ₁ := by
    intro i
    obtain ⟨j, hj⟩ := hu_cover i
    have hj_real : |(q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)| = (u j : ℝ) := by
      exact_mod_cast hj
    have hexpr : sqReal i = τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ)) := by
      dsimp [sqReal, s, t₀]
      ring
    have habs_tau : |τ * ((q i : ℝ) * (Δw : ℝ) - (w i : ℝ) * (Δq : ℝ))| = τ * (u j : ℝ) := by
      rw [abs_mul, abs_of_nonneg hτ_nonneg, hj_real]
    rw [hexpr, ← unitAddCircle_dist_abs_single, habs_tau]
    exact hτ j
  let z_s : ℤ := ⌊s + 1 / 2⌋
  let θ : ℝ := (z_s : ℝ) - s
  have hθ_abs : |θ| ≤ 1 / 2 := by
    dsimp [θ, z_s]
    rw [abs_le]
    have h1 := Int.sub_one_lt_floor (s + 1 / 2)
    have h2 := Int.floor_le (s + 1 / 2)
    constructor <;> linarith
  let t₁ : ℝ := t₀ + θ * β
  let t : ℝ := |t₁|
  refine ⟨t, abs_nonneg t₁, ?_⟩
  intro i
  have ht_abs : dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 =
      dist ((t₁ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := by
    dsimp [t]
    have hw_abs : |(w i : ℝ)| = (w i : ℝ) := abs_of_pos (Nat.cast_pos.mpr (hw i))
    have hmul : |t₁| * (w i : ℝ) = |t₁ * (w i : ℝ)| := by rw [abs_mul, hw_abs]
    rw [hmul, unitAddCircle_dist_abs_single]
  rw [ht_abs]
  let yReal : ℝ := t₁ * (w i : ℝ)
  let errReal : ℝ := -θ * ((q i : ℝ) + β * (w i : ℝ))
  let X : UnitAddCircle := (sqReal i : UnitAddCircle)
  let Y : UnitAddCircle := (yReal : UnitAddCircle)
  have hdiff_eq : X - Y = (errReal : UnitAddCircle) := by
    change (sqReal i : UnitAddCircle) - (yReal : UnitAddCircle) = (errReal : UnitAddCircle)
    rw [← QuotientAddGroup.mk_sub]
    have hring : sqReal i - yReal = (((z_s * q i : ℤ) : ℝ)) + errReal := by
      dsimp [sqReal, yReal, errReal, t₁, θ]
      push_cast
      ring
    rw [hring, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, zero_add]
  have herr_le : |errReal| ≤ 1 / (2 * (ℓ : ℝ)) := by
    dsimp [errReal]
    calc
      |-θ * ((q i : ℝ) + β * (w i : ℝ))| = |θ| * |(q i : ℝ) + β * (w i : ℝ)| := by
        rw [abs_mul, abs_neg]
      _ ≤ (1 / 2) * (1 / (ℓ : ℝ)) := mul_le_mul hθ_abs (hshort i) (abs_nonneg _) (by norm_num)
      _ = 1 / (2 * (ℓ : ℝ)) := by ring
  have herr_lt_half : |errReal| < 1 / 2 := by
    have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have hfrac_lt : 1 / (2 * (ℓ : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt herr_le hfrac_lt
  have hdist_XY : dist X Y ≤ 1 / (2 * (ℓ : ℝ)) := by
    rw [dist_eq_norm, hdiff_eq, ← dist_zero_right, unitAddCircle_dist_eq_abs_of_lt_half herr_lt_half]
    exact herr_le
  have htri : dist X 0 ≤ dist X Y + dist Y 0 := dist_triangle X Y 0
  have hX0 : δ₁ ≤ dist X 0 := hdist_sq i
  linarith

private lemma sum_le_gcd_sum_gen {m : ℕ} (w : Fin m → ℕ) :
    ∑ i : Fin m, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i : Fin m, w i =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).image (fun i : Fin m => ({i} : Finset (Fin m))), S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _; exact Nat.zero_le _

private lemma dist_of_mod {N s y n d : ℕ} (hN : 0 < N) (hd : 0 < d) (hnd : n ≤ d)
    (h1 : n * N ≤ d * (s * y % N)) (h2 : d * (s * y % N) ≤ (d - n) * N) :
    dist ((((s : ℝ) / N * (y : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ (n : ℝ) / d := by
  have h := Nat.div_add_mod (s * y) N
  generalize s * y / N = q at h
  generalize s * y % N = r at h h1 h2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (N : ℝ) * q + r = s * y := by exact_mod_cast h
  have h1' : (n : ℝ) * N ≤ d * r := by exact_mod_cast h1
  have h2' : (d : ℝ) * r ≤ (d - n) * N := by
    have : ((d - n : ℕ) : ℝ) = (d : ℝ) - n := by rw [Nat.cast_sub hnd]
    rw [← this]; exact_mod_cast h2
  have e : (s : ℝ) / N * y = ((q : ℤ) : ℝ) + r / N := by
    rw [Int.cast_natCast]; field_simp; linarith
  have a1 : (n : ℝ) / d ≤ r / N := by rw [div_le_div_iff₀ hd' hN']; linarith
  have a2 : (r : ℝ) / N ≤ 1 - n / d := by
    rw [show (1 : ℝ) - n / d = (d - n) / d by field_simp, div_le_div_iff₀ hN' hd']; linarith
  refine unitAddCircle_dist_ge_of_Icc _ _ (q : ℤ) ?_ ?_
  · rw [e]; linarith
  · rw [e]; linarith

private lemma exists_rat_of_exists_real {k D : ℕ} (hk : 0 < k) (hD : 2 ≤ D)
    (w : Fin k → ℕ) (hw : ∀ i : Fin k, 0 < w i)
    (hreal : ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (D : ℝ)) :
    ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin k, q ≤ D * ((a * w i) % q) ∧ D * ((a * w i) % q) ≤ (D - 1) * q := by
  obtain ⟨t, ht0, ht⟩ := hreal
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1D_le_half : (1 : ℝ) / (D : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hD2
  let n : Fin k → ℕ := fun i => ⌊t * (w i : ℝ)⌋₊
  have hn_bounds : ∀ i : Fin k,
      (n i : ℝ) + 1 / (D : ℝ) ≤ t * (w i : ℝ) ∧ t * (w i : ℝ) ≤ (n i : ℝ) + 1 - 1 / (D : ℝ) := by
    intro i
    have hnonneg : 0 ≤ t * (w i : ℝ) := mul_nonneg ht0 (Nat.cast_nonneg _)
    have hlo_f : (n i : ℝ) ≤ t * (w i : ℝ) := Nat.floor_le hnonneg
    have hhi_f : t * (w i : ℝ) < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdist_i : 1 / (D : ℝ) ≤ dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := ht i
    rcases lt_or_ge (t * (w i : ℝ)) ((n i : ℝ) + 1 / 2) with hlt_half | hge_half
    · have hsub_lt : |t * (w i : ℝ) - (n i : ℝ)| < 1 / 2 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hmk_eq : ((t * (w i : ℝ) : ℝ) : UnitAddCircle) =
          (((t * (w i : ℝ) - (n i : ℝ)) : ℝ) : UnitAddCircle) := by
        have hadd : t * (w i : ℝ) = (t * (w i : ℝ) - (n i : ℝ)) + (((n i : ℤ) : ℝ)) := by
          push_cast; ring
        conv_lhs => rw [hadd]
        rw [QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
      rw [hmk_eq, unitAddCircle_dist_eq_abs_of_lt_half hsub_lt, abs_of_nonneg (by linarith)] at hdist_i
      exact ⟨by linarith, by linarith⟩
    · rcases eq_or_lt_of_le hge_half with heq_half | hgt_half
      · exact ⟨by linarith, by linarith⟩
      · have hsub_lt : |t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)| < 1 / 2 := by
          push_cast; rw [abs_of_neg (by linarith)]; linarith
        have hmk_eq : ((t * (w i : ℝ) : ℝ) : UnitAddCircle) =
            (((t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)) : ℝ) : UnitAddCircle) := by
          have hadd : t * (w i : ℝ) =
              (t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)) + ((((n i + 1 : ℕ) : ℤ) : ℝ)) := by
            push_cast; ring
          conv_lhs => rw [hadd]
          rw [QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
        rw [hmk_eq, unitAddCircle_dist_eq_abs_of_lt_half hsub_lt] at hdist_i
        have habs_val : |t * (w i : ℝ) - ((n i + 1 : ℕ) : ℝ)| = ((n i : ℝ) + 1) - t * (w i : ℝ) := by
          push_cast; rw [abs_of_neg (by linarith)]; ring
        rw [habs_val] at hdist_i
        exact ⟨by linarith, by linarith⟩
  let L : Fin k → ℝ := fun i => ((D * n i + 1 : ℕ) : ℝ) / ((D * w i : ℕ) : ℝ)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ L hne
  let a : ℕ := D * n i₀ + 1
  let q : ℕ := D * w i₀
  have hq_pos : 0 < q := Nat.mul_pos (by omega) (hw i₀)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hLi₀_le_t : (a : ℝ) / (q : ℝ) ≤ t := by
    have h1 := (hn_bounds i₀).1
    have hwi₀ : (0 : ℝ) < (w i₀ : ℝ) := Nat.cast_pos.mpr (hw i₀)
    have hDwi₀ : (0 : ℝ) < (D : ℝ) * (w i₀ : ℝ) := by positivity
    have hmul : (D : ℝ) * ((n i₀ : ℝ) + 1 / (D : ℝ)) ≤ (D : ℝ) * (t * (w i₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hD_pos.le
    have hlhs : (D : ℝ) * ((n i₀ : ℝ) + 1 / (D : ℝ)) = (a : ℝ) := by
      dsimp [a]; push_cast; field_simp [ne_of_gt hD_pos]
    have hq_cast : (q : ℝ) = (D : ℝ) * (w i₀ : ℝ) := by dsimp [q]; push_cast; rfl
    rw [div_le_iff₀ hq_rpos, hq_cast]
    linarith
  refine ⟨a, q, hq_pos, fun i => ?_⟩
  have hwi_pos : (0 : ℝ) < (w i : ℝ) := Nat.cast_pos.mpr (hw i)
  have hDwi_pos : (0 : ℝ) < ((D * w i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (by omega) (hw i))
  have hL_le : L i ≤ (a : ℝ) / (q : ℝ) := hi₀_max i (Finset.mem_univ i)
  have hR_ge : (a : ℝ) / (q : ℝ) ≤ ((D * n i + (D - 1) : ℕ) : ℝ) / ((D * w i : ℕ) : ℝ) := by
    have h2 := (hn_bounds i).2
    have hmul : (D : ℝ) * (t * (w i : ℝ)) ≤ (D : ℝ) * ((n i : ℝ) + 1 - 1 / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 hD_pos.le
    have hrhs : (D : ℝ) * ((n i : ℝ) + 1 - 1 / (D : ℝ)) = ((D * n i + (D - 1) : ℕ) : ℝ) := by
      have hDsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      push_cast; rw [hDsub]; field_simp [ne_of_gt hD_pos]; ring
    have hDwi_eq : ((D * w i : ℕ) : ℝ) = (D : ℝ) * (w i : ℝ) := by push_cast; rfl
    have ht_le : t ≤ ((D * n i + (D - 1) : ℕ) : ℝ) / ((D * w i : ℕ) : ℝ) := by
      rw [le_div_iff₀ hDwi_pos, hDwi_eq]; linarith
    exact le_trans hLi₀_le_t ht_le
  have hlo_real : ((D * n i + 1 : ℕ) : ℝ) * (q : ℝ) ≤ (a : ℝ) * ((D * w i : ℕ) : ℝ) :=
    (div_le_div_iff₀ hDwi_pos hq_rpos).mp hL_le
  have hhi_real : (a : ℝ) * ((D * w i : ℕ) : ℝ) ≤ ((D * n i + (D - 1) : ℕ) : ℝ) * (q : ℝ) :=
    (div_le_div_iff₀ hq_rpos hDwi_pos).mp hR_ge
  have hlo_nat : (D * n i + 1) * q ≤ a * (D * w i) := by exact_mod_cast hlo_real
  have hhi_nat : a * (D * w i) ≤ (D * n i + (D - 1)) * q := by exact_mod_cast hhi_real
  have hD1 : (D - 1) + 1 = D := by omega
  have hlo_nat' : D * (q * n i) + q ≤ D * (a * w i) := by
    have h1 : a * (D * w i) = D * (a * w i) := by ring
    have h2 : (D * n i + 1) * q = D * (q * n i) + q := by ring
    omega
  have hhi_nat' : D * (a * w i) + q ≤ D * (q * (n i + 1)) := by
    have h1 : a * (D * w i) = D * (a * w i) := by ring
    have h2 : (D * n i + (D - 1)) * q + q = D * (q * (n i + 1)) := by
      calc (D * n i + (D - 1)) * q + q = (D * n i + ((D - 1) + 1)) * q := by ring
        _ = (D * n i + D) * q := by rw [hD1]
        _ = D * (q * (n i + 1)) := by ring
    omega
  have hge_qn : q * n i ≤ a * w i := by nlinarith
  have hlt_qn1 : a * w i < q * (n i + 1) := by nlinarith
  have hmod_eq : (a * w i) % q = a * w i - q * n i := by
    have hsplit : a * w i = (a * w i - q * n i) + q * n i := (Nat.sub_add_cancel hge_qn).symm
    have hq_succ : q * (n i + 1) = q * n i + q := by ring
    have hsub_lt : a * w i - q * n i < q := by omega
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
  rw [hmod_eq]
  have hmul_sub : D * (a * w i - q * n i) = D * (a * w i) - D * (q * n i) := Nat.mul_sub_left_distrib _ _ _
  rw [hmul_sub]
  have hge_Dqn : D * (q * n i) ≤ D * (a * w i) := Nat.mul_le_mul_left D hge_qn
  have hsub_eq : D * (q * (n i + 1)) = D * (q * n i) + (D - 1) * q + q := by
    calc D * (q * (n i + 1)) = D * (q * n i) + ((D - 1) + 1) * q := by rw [hD1]; ring
      _ = D * (q * n i) + (D - 1) * q + q := by ring
  constructor <;> omega

/-! ### Normalization mod `10 p` and the product bound -/

private lemma coprime_of_mod_eq_one {d M u : ℕ} (hd : d ∣ M) (hu : u % M = 1) :
    Nat.Coprime d u := by
  refine Nat.coprime_of_dvd' fun q hq hqd hqu => ?_
  have hqM : q ∣ M := dvd_trans hqd hd
  have hmod : u % q = 1 % q := by
    rw [← Nat.mod_mod_of_dvd u hqM, hu]
  have h0 : u % q = 0 := Nat.mod_eq_zero_of_dvd hqu
  rw [h0] at hmod
  have h1lt : 1 < q := hq.one_lt
  rw [Nat.mod_eq_of_lt h1lt] at hmod
  omega

private lemma coprime_sub_one_of_dvd {d N : ℕ} (hN : 1 ≤ N) (hd : d ∣ N) :
    Nat.Coprime d (N - 1) := by
  refine Nat.coprime_of_dvd' fun q hq hqd hqN1 => ?_
  have hqN : q ∣ N := dvd_trans hqd hd
  have hq1 : q ∣ N - (N - 1) := Nat.dvd_sub hqN hqN1
  have hsub : N - (N - 1) = 1 := by omega
  rw [hsub] at hq1
  exact hq1

private lemma neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

private lemma amgm_nat (m : ℕ) (hm : 0 < m) (w : Fin m → ℕ) :
    m ^ m * ∏ i : Fin m, w i ≤ (∑ i : Fin m, w i) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_wt : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (ne_of_gt hm_pos)
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ : Fin m => (1 / (m : ℝ))) (fun i => (w i : ℝ))
    (fun _ _ => by positivity) hsum_wt (fun i _ => Nat.cast_nonneg (w i))
  have hl : (∏ i : Fin m, (w i : ℝ) ^ (1 / (m : ℝ))) ^ m = ∏ i : Fin m, (w i : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (w i))]
    have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hm_pos)
    rw [this, Real.rpow_one]
  have hr : ∑ i : Fin m, (1 / (m : ℝ)) * (w i : ℝ) = (∑ i : Fin m, (w i : ℝ)) / (m : ℝ) := by
    rw [← Finset.mul_sum]; ring
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) h m
  rw [hl, hr, div_pow, le_div_iff₀ (pow_pos hm_pos m)] at hpow
  have h' : (m : ℝ) ^ m * ∏ i : Fin m, (w i : ℝ) ≤ (∑ i : Fin m, (w i : ℝ)) ^ m := by linarith
  exact_mod_cast h'

/-- One sieve prime: the statement mod `10 * p` forces `p ∣ ∏ w` for a counterexample `w`. -/
private lemma dvd_prod_of_mod_10p (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (w : Fin 9 → ℕ)
    (hno : ¬ ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin 9, q ≤ 10 * ((a * w i) % q) ∧ 10 * ((a * w i) % q) ≤ 9 * q)
    (hS : ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
      ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
        (∀ d : ℕ, d ∣ 10 →
          (Finset.univ.filter (fun i : Fin 9 => d ∣ y i)).card =
            (Finset.univ.filter (fun i : Fin 9 => d ∣ w i)).card) →
        ∃ s : ℕ, ∀ i : Fin 9, p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p) :
    p ∣ ∏ i : Fin 9, w i := by
  by_cases hd : ∃ i : Fin 9, p ∣ w i
  · obtain ⟨i, hi⟩ := hd
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · exfalso
    have hx : ∀ i : Fin 9, ¬ p ∣ w i := fun i hi => hd ⟨i, hi⟩
    have hp0 : 0 < p := hp.pos
    have hcop : Nat.Coprime p 10 := by
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr (by omega)
      have := Nat.Coprime.mul_right h2 h5
      norm_num at this
      exact this
    obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (hx 0)).symm hp.one_lt
    obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hcop v 1
    have hu1' : u % p = v % p := hu1
    have huM : u % 10 = 1 := by
      have : u % 10 = 1 % 10 := hu2
      rw [Nat.mod_eq_of_lt (by omega : 1 < 10)] at this
      exact this
    have hb0 : u * w 0 % p = 1 := by
      rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]
      exact hv
    have hpu : ¬ p ∣ u := fun h => by
      have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
      omega
    have hbne : ∀ i : Fin 9, u * w i % p ≠ 0 := fun i h =>
      (Nat.Prime.not_dvd_mul hp hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
    let f : Fin 9 → ℕ := fun i => if u * w i % p ≤ p / 2 then u * w i % p else p - u * w i % p
    have hf : ∀ i : Fin 9, 1 ≤ f i ∧ f i ≤ p / 2 := by
      intro i
      have h1 := hbne i
      have h2 := Nat.mod_lt (u * w i) hp0
      simp only [f]
      split <;> omega
    have hf0 : f 0 = 1 := by
      simp only [f, hb0]
      split <;> omega
    let σ : Equiv.Perm (Fin 9) := Tuple.sort f
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    have hg0 : f (σ 0) = 1 := by
      have h1 := hmono (Fin.zero_le (σ.symm 0))
      change f (σ 0) ≤ f (σ (σ.symm 0)) at h1
      rw [Equiv.apply_symm_apply, hf0] at h1
      have := (hf (σ 0)).1
      omega
    let N : ℕ := 10 * p
    have hN_eq : N = 10 * p := rfl
    let e : Fin 9 → ℕ := fun i => if u * w (σ i) % p ≤ p / 2 then 1 else N - 1
    let y : Fin 9 → ℕ := fun i => e i * (u * w (σ i)) % N
    have hy_modp : ∀ i : Fin 9, y i % p = f (σ i) := by
      intro i
      simp only [y, e, f]
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 10 rfl)]
      by_cases hc_le : u * w (σ i) % p ≤ p / 2
      · rw [if_pos hc_le, if_pos hc_le, Nat.one_mul]
      · rw [if_neg hc_le, if_neg hc_le]
        exact neg_mod N p _ hp0 (Dvd.intro_left 10 rfl) (by omega) (hbne _)
    have hd_iff : ∀ d : ℕ, d ∣ 10 → ∀ i : Fin 9, d ∣ y i ↔ d ∣ w (σ i) := by
      intro d hdM i
      have hdN : d ∣ N := dvd_mul_of_dvd_left hdM p
      have hcop_u : Nat.Coprime d u := coprime_of_mod_eq_one hdM huM
      have hcop_e : Nat.Coprime d (e i) := by
        dsimp [e]
        split_ifs
        · exact Nat.coprime_one_right d
        · exact coprime_sub_one_of_dvd (by omega) hdN
      dsimp [y]
      rw [Nat.dvd_mod_iff hdN]
      constructor
      · intro h
        exact hcop_u.dvd_of_dvd_mul_left (hcop_e.dvd_of_dvd_mul_left h)
      · intro h
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h u) (e i)
    have hcard_d : ∀ d : ℕ, d ∣ 10 →
        (Finset.univ.filter (fun i : Fin 9 => d ∣ y i)).card =
          (Finset.univ.filter (fun i : Fin 9 => d ∣ w i)).card := by
      intro d hdM
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun i => hd_iff d hdM i))
    obtain ⟨s, hs⟩ := hS (fun i => f (σ i)) hg0 hmono (hf _).2 y hy_modp hcard_d
    apply hno
    refine ⟨s * u, 10 * p, by positivity, fun j => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin 9, σ i = j := ⟨σ.symm j, Equiv.apply_symm_apply _ _⟩
    have hsi := hs i
    simp only [y, e, hN_eq] at hsi
    have hmul : s * (u * w (σ i)) = s * u * w (σ i) := by ring
    by_cases hc_le : u * w (σ i) % p ≤ p / 2
    · rw [if_pos hc_le, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
      exact ⟨by omega, by omega⟩
    · rw [if_neg hc_le, Nat.mul_mod_mod] at hsi
      have hre : s * ((10 * p - 1) * (u * w (σ i))) = (10 * p - 1) * (s * u * w (σ i)) := by ring
      rw [hre] at hsi
      by_cases hz : s * u * w (σ i) % (10 * p) = 0
      · exfalso
        have : (10 * p - 1) * (s * u * w (σ i)) % (10 * p) = 0 := by
          rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
        rw [this] at hsi
        omega
      · rw [neg_mod (10 * p) (10 * p) _ (by positivity) (dvd_refl _)
          (Nat.succ_le_of_lt (by positivity)) hz] at hsi
        have hr_lt := Nat.mod_lt (s * u * w (σ i)) (show 0 < 10 * p by positivity)
        exact ⟨by omega, by omega⟩

private lemma prime_g1 (p : ℕ) (hp : p ∈ ({89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g1 : ∏ p ∈ ({89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ), p = 3573832366238180477426857758977597525628753947937506675867 := by decide

private lemma prime_g2 (p : ℕ) (hp : p ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g2 : ∏ p ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ), p = 6565589581274034776249 := by decide

private lemma prime_g3 (p : ℕ) (hp : p ∈ ({293, 307, 311, 313, 317, 337} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g3 : ∏ p ∈ ({293, 307, 311, 313, 317, 337} : Finset ℕ), p = 935405427517997 := by decide

private lemma prime_g4 (p : ℕ) (hp : p ∈ ({347, 349, 359, 367, 379} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g4 : ∏ p ∈ ({347, 349, 359, 367, 379} : Finset ℕ), p = 6047204068861 := by decide

private lemma bound_contradiction_k9 (n S : ℕ) (hn : 0 < n)
    (hdvd : 2520 * 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211 ∣ n)
    (hS : S ≤ 45 ^ 8) (hamgm : 9 ^ 9 * n ≤ S ^ 9) : False := by
  have hle := Nat.le_of_dvd hn hdvd
  have hpow : S ^ 9 ≤ (45 ^ 8) ^ 9 := Nat.pow_le_pow_left hS 9
  have hfinal : 9 ^ 9 * (2520 * 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211) ≤ (45 ^ 8) ^ 9 :=
    le_trans (Nat.mul_le_mul_left _ hle) (le_trans hamgm hpow)
  norm_num at hfinal

/-! ### At most eight speeds, from the nine-runner theorem -/

/-- `H1` gives times with separation `1/9` for every number `m ≤ 8` of speeds: pad with larger speeds. -/
private lemma pad_eight (h : H1) {m : ℕ} (hm : m ≤ 8) (u : Fin m → ℕ) (hu : ∀ i, 0 < u i) (hmono : StrictMono u) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9 := by
  let M : ℕ := ∑ i, u i
  have hM : ∀ i, u i ≤ M := fun i =>
    Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let w : Fin 8 → ℕ := fun i => if hi : i.val < m then u ⟨i.val, hi⟩ else M + i.val + 1
  have hw : ∀ i, 0 < w i := by
    intro i
    simp only [w]
    split_ifs
    · exact hu _
    · omega
  have hwm : StrictMono w := by
    intro i j hij
    have hij' : i.val < j.val := hij
    simp only [w]
    split_ifs with h1 h2 h2
    · exact hmono (Fin.mk_lt_mk.mpr hij')
    · have := hM ⟨i.val, h1⟩
      omega
    · omega
    · omega
  obtain ⟨q, a, hq, -, hqa⟩ := h w hw hwm
  refine ⟨(a : ℝ) / q, by positivity, fun i => ?_⟩
  have hi := hqa ⟨i.val, by omega⟩
  have hwi : w ⟨i.val, by omega⟩ = u i := by simp [w]
  rw [hwi] at hi
  have := dist_of_mod (n := 1) (d := 9) hq (by decide) (by decide) (by rw [Nat.one_mul]; exact hi.1) hi.2
  exact_mod_cast this

/-! ### How many speeds are divisible by 2 and by 5 -/

/-- If the speeds in `S` are multiples of `D` and `|S|` speeds always have a time with separation `1/10`, then one of the
`D` shifts of that time serves all nine speeds, provided the other speeds spoil fewer than `D` shifts. -/
private lemma shift_time {D m b : ℕ} (hD : 0 < D) (w : Fin 9 → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w)
    (S : Finset (Fin 9)) (hS : ∀ i ∈ S, D ∣ w i) (hm : S.card = m) (hLR : ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10)
    (hb : ∀ t : ℝ, ∀ i ∉ S, (Finset.univ.filter (fun j : Fin D =>
      ¬ (dist (((t + (j.val : ℝ)) / (D : ℝ) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10))).card ≤ b)
    (hlt : (9 - m) * b < D) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 9, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10 := by
  let emb := S.orderEmbOfFin hm
  let u : Fin m → ℕ := fun l => w (emb l) / D
  have hu_mul : ∀ l, D * u l = w (emb l) := fun l =>
    Nat.mul_div_cancel' (hS _ (Finset.orderEmbOfFin_mem S hm l))
  have hu_pos : ∀ l, 0 < u l := by
    intro l
    rcases Nat.eq_zero_or_pos (u l) with h0 | hpos
    · exact absurd (hw (emb l)) (by rw [← hu_mul l, h0, mul_zero]; exact lt_irrefl 0)
    · exact hpos
  have hu_mono : StrictMono u := fun l₁ l₂ hl =>
    lt_of_mul_lt_mul_left' (by rw [hu_mul l₁, hu_mul l₂]; exact hmono (emb.strictMono hl))
  obtain ⟨t, ht0, ht⟩ := hLR u hu_pos hu_mono
  let bad : Fin 9 → Finset (Fin D) := fun i => Finset.univ.filter (fun j : Fin D =>
    ¬ (dist (((t + (j.val : ℝ)) / (D : ℝ) * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10))
  have hSc : Sᶜ.card = 9 - m := by rw [Finset.card_compl, Fintype.card_fin, hm]
  have hun : (Sᶜ.biUnion bad).card < D := by
    calc (Sᶜ.biUnion bad).card ≤ ∑ i ∈ Sᶜ, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Sᶜ, b := Finset.sum_le_sum fun i hi => hb t i (Finset.mem_compl.mp hi)
      _ = (9 - m) * b := by rw [Finset.sum_const, hSc, smul_eq_mul]
      _ < D := hlt
  obtain ⟨j, hj⟩ : ∃ j : Fin D, j ∉ Sᶜ.biUnion bad := by
    by_contra h
    push Not at h
    have h1 : Sᶜ.biUnion bad = Finset.univ := Finset.eq_univ_iff_forall.mpr h
    rw [h1, Finset.card_univ, Fintype.card_fin] at hun
    exact lt_irrefl _ hun
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨(t + (j.val : ℝ)) / D, by positivity, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have hr : Set.range emb = (S : Set (Fin 9)) := Finset.range_orderEmbOfFin S hm
    obtain ⟨l, hl⟩ : i ∈ Set.range emb := by rw [hr]; exact hi
    have hwi : (w i : ℝ) = D * (u l : ℝ) := by rw [← hl]; exact_mod_cast (hu_mul l).symm
    have hmul : (t + (j.val : ℝ)) / D * (w i : ℝ) = t * (u l : ℝ) + (((j.val * u l : ℕ) : ℤ) : ℝ) := by
      rw [hwi]; push_cast; field_simp
    rw [hmul, QuotientAddGroup.mk_add, unitAddCircle_int_cast_eq_zero, add_zero]
    exact ht l
  · by_contra hbad
    exact hj (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_compl.mpr hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbad⟩⟩)

/-- For a prime `D ≤ 5`, a speed that is not a multiple of `D` spoils at most one of the `D` shifts by `1/D`. -/
private lemma bad_one {D : ℕ} (hD : D.Prime) (hD5 : D ≤ 5) (t : ℝ) (v : ℕ) (hv : ¬ D ∣ v) :
    (Finset.univ.filter (fun j : Fin D =>
      ¬ (dist (((t + (j.val : ℝ)) / (D : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10))).card ≤ 1 := by
  rw [Finset.card_le_one]
  have hD0 : 0 < D := hD.pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD0
  have hD5R : (D : ℝ) ≤ 5 := by exact_mod_cast hD5
  have key : ∀ a b : Fin D, a < b →
      ¬ (dist (((t + (a.val : ℝ)) / (D : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10) →
      ¬ (dist (((t + (b.val : ℝ)) / (D : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10) → False := by
    intro a b hab ha hb
    rw [not_le] at ha hb
    have hab' : a.val < b.val := hab
    have hbD := b.isLt
    obtain ⟨c, hc⟩ : ∃ c, b.val = a.val + c := ⟨b.val - a.val, by omega⟩
    have hnd : ¬ D ∣ c * v := by
      intro h
      rcases (Nat.Prime.dvd_mul hD).mp h with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · exact hv h
    have hq := Nat.div_add_mod (c * v) D
    have hr := Nat.mod_lt (c * v) hD0
    have hr0 : c * v % D ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    generalize c * v / D = q at hq
    generalize c * v % D = r at hq hr hr0
    have hqR : (D : ℝ) * q + r = c * v := by exact_mod_cast hq
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have h2 : (r : ℝ) + 1 ≤ D := by exact_mod_cast hr
    have hsplit : (q : ℝ) + r / D = c * v / D := by
      rw [← hqR]
      field_simp
    have hdiff : (t + (b.val : ℝ)) / (D : ℝ) * (v : ℝ) =
        (t + (a.val : ℝ)) / (D : ℝ) * (v : ℝ) + (q + r / D) := by
      rw [hsplit, hc]
      push_cast
      ring
    have hfar : dist (((q : ℝ) + r / D : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 := by
      have hlo : (1 : ℝ) / 5 ≤ r / D := by
        rw [div_le_div_iff₀ (by norm_num) hDR]
        linarith
      have hhi : (r : ℝ) / D ≤ 4 / 5 := by
        rw [div_le_div_iff₀ hDR (by norm_num)]
        linarith
      refine unitAddCircle_dist_ge_of_Icc _ _ (q : ℤ) ?_ ?_
      · push_cast
        linarith
      · push_cast
        linarith
    rw [hdiff, QuotientAddGroup.mk_add] at hb
    generalize (((t + (a.val : ℝ)) / (D : ℝ) * (v : ℝ) : ℝ) : UnitAddCircle) = X at ha hb
    generalize (((q : ℝ) + r / D : ℝ) : UnitAddCircle) = Y at hb hfar
    rw [dist_zero_right] at ha hb hfar
    have h3 : ‖Y‖ ≤ ‖X + Y‖ + ‖X‖ := by
      have := norm_sub_le (X + Y) X
      rwa [add_sub_cancel_left] at this
    linarith
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h ha' hb').elim
  · exact h
  · exact (key b a h hb' ha').elim

/-- Nine speeds without a time of separation `1/10`, not all multiples of the prime `D ≤ 5`: fewer than `m` of them are
multiples of `D` as soon as `9 - m < D`. -/
private lemma count_lt {D : ℕ} (hD : D.Prime) (hD5 : D ≤ 5) (w : Fin 9 → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w)
    (hg : Finset.univ.gcd w = 1)
    (hprev : ∀ m : ℕ, 1 ≤ m → m < 9 → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10)
    (hno : ¬ ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 9, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10)
    (m : ℕ) (hm : 1 ≤ m) (hmD : 9 - m < D) :
    (Finset.univ.filter (fun i : Fin 9 => D ∣ w i)).card < m := by
  by_contra h
  have hlt : (Finset.univ.filter (fun i : Fin 9 => D ∣ w i)).card < 9 := by
    refine lt_of_le_of_ne ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 9)) fun h9 => ?_
    have hall : (Finset.univ.filter (fun i : Fin 9 => D ∣ w i)) = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).mp (h9.trans (Fintype.card_fin 9).symm)
    have hdvd : D ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ =>
      (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun i : Fin 9 => D ∣ w i) by
        rw [hall]
        exact Finset.mem_univ i)).2
    rw [hg] at hdvd
    exact hD.one_lt.ne' (Nat.dvd_one.mp hdvd)
  refine hno (shift_time (D := D) (b := 1) hD.pos w hw hmono (Finset.univ.filter (fun i : Fin 9 => D ∣ w i))
    (fun i hi => (Finset.mem_filter.mp hi).2) rfl (hprev _ (by omega) hlt) ?_ (by omega))
  intro t i hi
  exact bad_one hD hD5 t (w i) fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

end ReductionProofs

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 w hpos hmono hg _ _ _
  have hprev : ∀ m : ℕ, 1 ≤ m → m < 9 → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 9 :=
    fun m _ hm u hu hum => pad_eight h1 (by omega) u hu hum
  suffices hQ : ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin 9, q ≤ 10 * ((a * w i) % q) ∧ 10 * ((a * w i) % q) ≤ 9 * q by
    obtain ⟨a, q, hq, ha⟩ := hQ
    refine ⟨q, a % q, hq, Nat.mod_lt _ hq, fun i => ?_⟩
    rw [Nat.mod_mul_mod]
    exact ha i
  by_contra hno
  have hnoR : ¬ ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 9, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10 := by
    intro hreal
    exact hno (exists_rat_of_exists_real (k := 9) (D := 10) (by decide) (by decide) w hpos
      (by exact_mod_cast hreal))
  -- the merge step: the sum of the subset gcds is at most `45 ^ 8`
  have hgs : ∑ S ∈ (Finset.univ : Finset (Fin 9)).powerset.erase ∅, S.gcd w ≤ 45 ^ 8 := by
    by_contra hs
    exact hnoR (mss_gcd_sum_reduction_gen 9 45 (1 / 9) (1 / 10) (by decide) (by decide) (by norm_num)
      w hpos hmono hg (not_le.mp hs) hprev)
  have hbd : ∑ i : Fin 9, w i ≤ 45 ^ 8 := (sum_le_gcd_sum_gen w).trans hgs
  -- the counts
  have hprev10 : ∀ m : ℕ, 1 ≤ m → m < 9 → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 10 := by
    intro m hm1 hm9 u hu hum
    obtain ⟨t, ht0, ht⟩ := hprev m hm1 hm9 u hu hum
    exact ⟨t, ht0, fun i => le_trans (by norm_num) (ht i)⟩
  have h2hi : (Finset.univ.filter (fun i : Fin 9 => 2 ∣ w i)).card ≤ 7 :=
    Nat.lt_succ_iff.mp (count_lt Nat.prime_two (by decide) w hpos hmono hg hprev10 hnoR 8 (by decide) (by decide))
  have h5hi : (Finset.univ.filter (fun i : Fin 9 => 5 ∣ w i)).card ≤ 6 :=
    Nat.lt_succ_iff.mp (count_lt Nat.prime_five (by decide) w hpos hmono hg hprev10 hnoR 7 (by decide) (by decide))
  have hdiv : ∀ j : ℕ, 2 ≤ j → j ≤ 10 → ∃ i : Fin 9, j ∣ w i := by
    intro j hj2 hj10
    by_contra h
    push Not at h
    refine hno ⟨1, j, by omega, fun i => ?_⟩
    have h1 : w i % j ≠ 0 := fun h0 => h i (Nat.dvd_of_mod_eq_zero h0)
    have h3 := Nat.mod_lt (w i) (show 0 < j by omega)
    rw [Nat.one_mul]
    omega
  have h2lo : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 2 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have h5lo : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 5 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have h10lo : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 10 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 10 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have key : ∀ p : ℕ, p.Prime → 7 ≤ p →
      (∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
        ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
          1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
          (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
          1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
          (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
          (∃ i : Fin 9, 10 ∣ y i) →
          ∃ s : ℕ, ∀ i : Fin 9,
            p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p) →
      p ∣ ∏ i : Fin 9, w i := by
    intro p hp hp7 hP
    refine dvd_prod_of_mod_10p p hp hp7 w hno ?_
    intro a ha0 hmono_a ha8 y hy hcard
    have hy2 := hcard 2 (by norm_num)
    have hy5 := hcard 5 (by norm_num)
    have hy10 := hcard 10 (by norm_num)
    have hex : ∃ i : Fin 9, 10 ∣ y i := by
      have hpos10 : 0 < (Finset.univ.filter (fun i : Fin 9 => 10 ∣ y i)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos10
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    exact hP a ha0 hmono_a ha8 y hy (by omega) (by omega) (by omega) (by omega) hex
  have hdvd1 : 3573832366238180477426857758977597525628753947937506675867 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g1]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g1 p hp).1) fun p hp => ?_
    exact key p (prime_g1 p hp).1 (prime_g1 p hp).2 (h2 p hp)
  have hdvd2 : 6565589581274034776249 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g2]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g2 p hp).1) fun p hp => ?_
    exact key p (prime_g2 p hp).1 (prime_g2 p hp).2 (h3 p hp)
  have hdvd3 : 935405427517997 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g3]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g3 p hp).1) fun p hp => ?_
    exact key p (prime_g3 p hp).1 (prime_g3 p hp).2 (h4 p (Finset.mem_of_subset (by decide) hp))
  have hdvd4 : 6047204068861 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g4]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g4 p hp).1) fun p hp => ?_
    exact key p (prime_g4 p hp).1 (prime_g4 p hp).2 (h4 p (Finset.mem_of_subset (by decide) hp))
  have hsmall : ∀ j : ℕ, 2 ≤ j → j ≤ 10 → j ∣ ∏ i : Fin 9, w i := by
    intro j hj2 hj10
    obtain ⟨i, hi⟩ := hdiv j hj2 hj10
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h2520 : 2520 ∣ ∏ i : Fin 9, w i := by
    have h72 : 72 ∣ ∏ i : Fin 9, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 9)
      (hsmall 8 (by decide) (by decide)) (hsmall 9 (by decide) (by decide))
    have h360 : 360 ∣ ∏ i : Fin 9, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 72 5)
      h72 (hsmall 5 (by decide) (by decide))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 360 7)
      h360 (hsmall 7 (by decide) (by decide))
  have h12 : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hdvd1 hdvd2
  have h123 : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 * 935405427517997 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h12 hdvd3
  have h1234 : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 * 935405427517997 * 6047204068861 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h123 hdvd4
  have heq : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 * 935405427517997 * 6047204068861 = 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211 := by norm_num
  rw [heq] at h1234
  have hall : 2520 * 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2520 h1234
  exact bound_contradiction_k9 _ _ (Finset.prod_pos (fun i _ => hpos i)) hall hbd (amgm_nat 9 (by decide) w)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1
