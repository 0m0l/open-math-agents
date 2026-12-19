import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2
import Mathlib

/-!
# Eight lonely runners (`k = 7`, Rosenfeld 2025)

Proof of step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3`.

* If the sum of the gcds of the nonempty subsets of speeds exceeds `C(8,2)^6 = 28^6`, the
  gcd-sum reduction `LRA.RA.mss_gcd_sum_reduction` gives a lonely time from the theorem for
  fewer runners, `LRA.smaller` (`k ≤ 6`, after the Left to Solve formalizations of
  Bohman-Holzman-Kleitman, Renault and Barajas-Serra).
* Otherwise the speeds are bounded and the prime sieve `LR8` (27 primes from 31 to 163,
  without 41; Rosenfeld arXiv:2509.14111, levels after Trakulthongchai arXiv:2511.22427)
  gives a lonely time, checked by the kernel (`decide +kernel`).
-/

namespace LRA

def unpackWitnesses (base tag : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,data =>
    let width := base + data % 2^tag
    let payload := data >>> tag
    payload % 2^width :: unpackWitnesses base tag n (payload >>> width)

namespace RA

def H1 : Prop :=
  ∀ (w : Fin 5 → ℕ),
    (∀ i : Fin 5, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 5, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ i : Fin 5, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 5 => q ∣ w i)).card ≤ 2) →
    (∃ i j : Fin 5, i.val + 1 = j.val ∧ j.val + 1 < 5 ∧ (5 - 1) * w j < 2 * 5 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 6 2) ^ 4 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 5, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (w : Fin 6 → ℕ),
    (∀ i : Fin 6, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 6, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 7 → ∃ i : Fin 6, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 6 => q ∣ w i)).card ≤ 3) →
    (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 2 →
    (∃ i j : Fin 6, i.val + 1 = j.val ∧ j.val + 1 < 6 ∧ (6 - 1) * w j < 2 * 6 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 6)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 7 2) ^ 5 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ)

def H3 : Prop :=
  ∀ (w : Fin 7 → ℕ),
    (∀ i : Fin 7, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 7 => q ∣ w i)).card ≤ 4) →
    (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin 7 => q ∣ w i)).card ≤ 3) →
    (∃ i j : Fin 7, i.val + 1 = j.val ∧ j.val + 1 < 7 ∧ (7 - 1) * w j < 2 * 7 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ)

open private OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_lacunary_nat OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_four OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_gcd_reduction OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_not_dvd_le OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_one_exception_sieve OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_prime_coset_sieve OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_six_three_subset_sieve OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_pos_one OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_pos_three OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_pos_two from OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2

section ReductionProofs

noncomputable section

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 1) 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    ring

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

private lemma lrc_nat_prime_multiplicity_sieve {k q m₀ : ℕ} (hk : 3 ≤ k) (hq : Nat.Prime q)
    (hm₀_ge : 1 ≤ m₀)
    (hcap : (k - m₀) * (1 + (2 * q - 1) / (k + 1)) < q)
    (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (hmono : StrictMono w) (hgcd : Finset.univ.gcd w = 1)
    (hmult : m₀ ≤ (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq hmult
  apply OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_prime_coset_sieve k hk w hw hmono hgcd S (Finset.card_pos.mp (by omega)) q hq
    (fun i hi => (Finset.mem_filter.mp (hsub hi)).2) _ h_smaller
  simpa only [hcard,Nat.add_comm 1] using hcap

private lemma odd_prime_cap_le {k q : ℕ} (hk : 5 ≤ k) (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (k - (k - 2)) * (1 + (2 * q - 1) / (k + 1)) < q := by
  have hsub : k - (k - 2) = 2 := by omega
  have hdiv_le : (2 * q - 1) / (k + 1) ≤ (2 * q - 1) / 6 :=
    Nat.div_le_div_left (by omega : 6 ≤ k + 1) (by decide : 0 < 6)
  have hq4 : q ≠ 4 := fun h => absurd (h ▸ hq) (by decide)
  rw [hsub]
  omega

private lemma prime_ge_seven_cap_le {k q : ℕ} (hk : 7 ≤ k) (hq : Nat.Prime q) (hq7 : 7 ≤ q) :
    (k - (k - 3)) * (1 + (2 * q - 1) / (k + 1)) < q := by
  have hsub : k - (k - 3) = 3 := by omega
  have hdiv_le : (2 * q - 1) / (k + 1) ≤ (2 * q - 1) / 8 :=
    Nat.div_le_div_left (by omega : 8 ≤ k + 1) (by decide : 0 < 8)
  have hq9 : q ≠ 9 := fun h => absurd (h ▸ hq) (by decide)
  rw [hsub]
  omega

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

private lemma exists_short_nonproportional_vec {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
    (hw : ∀ i, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (hsum : (Nat.choose (k + 1) 2) ^ (k - 1) <
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) :
    ∃ (q : Fin k → ℤ) (β : ℝ),
      (¬ ∃ γ : ℝ, ∀ i : Fin k, (q i : ℝ) = γ * (w i : ℝ)) ∧
      (∀ i : Fin k, |(q i : ℝ) + β * (w i : ℝ)| ≤ 2 / ((k : ℝ) * ((k : ℝ) + 1))) := by
  obtain ⟨c, hc0⟩ := finset_gcd_bezout (Finset.univ : Finset (Fin k)) w
  rw [hgcd] at hc0
  have hc : ∑ i : Fin k, c i * (w i : ℤ) = 1 := hc0.symm
  let ℓ : ℕ := Nat.choose (k + 1) 2
  have hℓ_two : 2 * ℓ = k * (k + 1) := two_mul_choose_two k
  have hk_mul_pos : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
  have hℓ_pos : 0 < ℓ := by omega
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
  have hℓ_real_eq : (ℓ : ℝ) = ((k : ℝ) * ((k : ℝ) + 1)) / 2 := by
    have h2 : (2 : ℝ) * (ℓ : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hℓ_two
    linarith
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
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  rw [hℓ_real_eq] at habs_mul
  rw [le_div_iff₀ hk_pos]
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

lemma mss_gcd_sum_reduction (k : ℕ) (hk : 3 ≤ k) (w : Fin k → ℕ)
    (hw : ∀ i : Fin k, 0 < w i) (hmono : StrictMono w) (hgcd : Finset.univ.gcd w = 1)
    (hsum : (Nat.choose (k + 1) 2) ^ (k - 1) <
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  obtain ⟨q, β, hnot_prop, hshort⟩ := exists_short_nonproportional_vec hk hw hgcd hsum
  obtain ⟨Δw, Δq, m, u, hm_ge, hm_lt, hu_pos, hu_mono, hu_cover⟩ :=
    exists_merged_speeds hk hw hmono hnot_prop
  obtain ⟨τ, hτ_nonneg, hτ⟩ := h_smaller m hm_ge hm_lt u hu_pos hu_mono
  let s : ℝ := τ * (Δw : ℝ)
  let t₀ : ℝ := -τ * (Δq : ℝ)
  let sqReal : Fin k → ℝ := fun i => s * (q i : ℝ) + t₀ * (w i : ℝ)
  have hdist_sq : ∀ i : Fin k,
      dist ((sqReal i : ℝ) : UnitAddCircle) 0 ≥ 1 / (k : ℝ) := by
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
    have hm_le_k : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_lt
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      dist ((τ * (u j : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := hτ j
      _ ≥ 1 / (k : ℝ) := one_div_le_one_div_of_le hm_pos hm_le_k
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
    have hmul : |t₁| * (w i : ℝ) = |t₁ * (w i : ℝ)| := by
      rw [abs_mul, hw_abs]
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
  have herr_le : |errReal| ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    dsimp [errReal]
    calc
      |-θ * ((q i : ℝ) + β * (w i : ℝ))| = |θ| * |(q i : ℝ) + β * (w i : ℝ)| := by
        rw [abs_mul, abs_neg]
      _ ≤ (1 / 2) * (2 / ((k : ℝ) * ((k : ℝ) + 1))) :=
        mul_le_mul hθ_abs (hshort i) (abs_nonneg _) (by norm_num)
      _ = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by ring
  have herr_lt_half : |errReal| < 1 / 2 := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_prod : (12 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hfrac_lt : 1 / ((k : ℝ) * ((k : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt herr_le hfrac_lt
  have hdist_XY : dist X Y ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    rw [dist_eq_norm, hdiff_eq, ← dist_zero_right, unitAddCircle_dist_eq_abs_of_lt_half herr_lt_half]
    exact herr_le
  have htri : dist X 0 ≤ dist X Y + dist Y 0 := dist_triangle X Y 0
  have hX0 : 1 / (k : ℝ) ≤ dist X 0 := hdist_sq i
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfrac : 1 / (k : ℝ) - 1 / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (((k + 1 : ℕ) : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
    ring
  linarith

private lemma lrc_nat_le_four :
    ∀ (m : ℕ), 1 ≤ m → m ≤ 4 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  intro m hm1 hm4 u hu_pos hu_mono
  rcases eq_or_ne m 1 with rfl | hm_ne1
  · exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_pos_one (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu_pos i))
  rcases eq_or_ne m 2 with rfl | hm_ne2
  · exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_pos_two (fun i => (u i : ℝ))
      (fun i => Nat.cast_pos.mpr (hu_pos i)) (fun i j hij => Nat.cast_lt.mpr (hu_mono hij))
  rcases eq_or_ne m 3 with rfl | hm_ne3
  · exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_pos_three (fun i => (u i : ℝ))
      (fun i => Nat.cast_pos.mpr (hu_pos i)) (fun i j hij => Nat.cast_lt.mpr (hu_mono hij))
  have hm_eq4 : m = 4 := by omega
  subst hm_eq4
  exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_four u hu_pos hu_mono

private lemma lrc_sieved_prim_step {k : ℕ} (hk5 : 5 ≤ k)
    (h_smaller : ∀ (m : ℕ), 1 ≤ m → m < k → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ))
    (h_core : ∀ (w : Fin k → ℕ),
      (∀ i : Fin k, 0 < w i) →
      StrictMono w →
      Finset.univ.gcd w = 1 →
      (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
      (∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i) →
      (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 3) →
      (7 ≤ k → ∀ q : ℕ, Nat.Prime q → 7 ≤ q →
        (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 4) →
      (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
        (Nat.choose (k + 1) 2) ^ (k - 1) →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) :
    ∀ (w : Fin k → ℕ), (∀ i : Fin k, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  intro w hw_pos hw_mono hw_gcd
  rcases lt_or_ge ((Nat.choose (k + 1) 2) ^ (k - 1))
      (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) with hsum_gt | hsum_le
  · exact mss_gcd_sum_reduction k (by omega) w hw_pos hw_mono hw_gcd hsum_gt h_smaller
  by_cases h_sub : ∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1
  · by_cases h_sdiv : ∀ j : ℕ, 2 ≤ j → j ≤ k + 1 → ∃ i : Fin k, j ∣ w i
    · by_cases h_odd : ∀ q : ℕ, Nat.Prime q → 3 ≤ q →
          (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 3
      · by_cases h_p7 : 7 ≤ k → ∀ q : ℕ, Nat.Prime q → 7 ≤ q →
            (Finset.univ.filter (fun i : Fin k => q ∣ w i)).card ≤ k - 4
        · by_cases hlac : ∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧
              (k - 1) * w j < 2 * k * w i
          · exact h_core w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd h_p7 hlac hsum_le
          · exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_lacunary_nat k (by omega) w hw_pos hw_mono hlac
        · simp only [not_forall, not_le] at h_p7
          obtain ⟨hk7, q, hq, hq7, hmult⟩ := h_p7
          exact lrc_nat_prime_multiplicity_sieve (m₀ := k - 3) (by omega) hq (by omega)
            (prime_ge_seven_cap_le hk7 hq hq7) w hw_pos hw_mono hw_gcd (by omega) h_smaller
      · simp only [not_forall, not_le] at h_odd
        obtain ⟨q, hq, hq3, hmult⟩ := h_odd
        exact lrc_nat_prime_multiplicity_sieve (m₀ := k - 2) (by omega) hq (by omega)
          (odd_prime_cap_le hk5 hq hq3) w hw_pos hw_mono hw_gcd (by omega) h_smaller
    · simp only [not_forall, not_exists] at h_sdiv
      obtain ⟨j, hj2, hjk, hndvd⟩ := h_sdiv
      exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_not_dvd_le k j (by omega) (by omega) hjk w hndvd
  · simp only [not_forall] at h_sub
    obtain ⟨i₀, hi₀⟩ := h_sub
    exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_one_exception_sieve k (by omega) w hw_pos hw_mono hw_gcd i₀ hi₀ h_smaller

end

end ReductionProofs

theorem le6 : H1 → H2 → ∀ (m : ℕ), 1 ≤ m → m ≤ 6 → ∀ (u : Fin m → ℕ), (∀ i, 0 < u i) → StrictMono u →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
  intro h1 h2
  have h_le5 : ∀ (m : ℕ), 1 ≤ m → m ≤ 5 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm1 hm5 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm5 with hlt | rfl
    · exact lrc_nat_le_four m hm1 (by omega) u hu_pos hu_mono
    · refine OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_gcd_reduction 5 (by decide) u hu_pos hu_mono ?_
      exact lrc_sieved_prim_step (by decide)
        (fun m' hm'1 hm'lt u' hu'_pos hu'_mono => lrc_nat_le_four m' hm'1 (by omega) u' hu'_pos hu'_mono)
        (fun w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd _ hlac hsum_le =>
          h1 w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd hlac hsum_le)
  have h_le6 : ∀ (m : ℕ), 1 ≤ m → m ≤ 6 → ∀ (u : Fin m → ℕ),
      (∀ i : Fin m, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm1 hm6 u hu_pos hu_mono
    rcases lt_or_eq_of_le hm6 with hlt | rfl
    · exact h_le5 m hm1 (by omega) u hu_pos hu_mono
    · refine OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_gcd_reduction 6 (by decide) u hu_pos hu_mono ?_
      refine lrc_sieved_prim_step (by decide)
        (fun m' hm'1 hm'lt u' hu'_pos hu'_mono => h_le5 m' hm'1 (by omega) u' hu'_pos hu'_mono) ?_
      intro w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd _ hlac hsum_le
      have hc7_le3 : (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 3 :=
        h_odd 7 (by decide) (by decide)
      rcases lt_or_eq_of_le hc7_le3 with hc7_lt3 | hc7_eq3
      · exact h2 w hw_pos hw_mono hw_gcd h_sub h_sdiv h_odd (by omega) hlac hsum_le
      · exact OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.lrc_nat_six_three_subset_sieve w hw_pos hw_mono hw_gcd _ hc7_eq3 7 (by decide)
          (Or.inl rfl) (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun m' hm' hlt => h_le5 m' hm' (by omega))
  exact h_le6

end RA

namespace LRC

def g (N x : ℕ) : Bool := Nat.ble N (6 * (x % N)) && Nat.ble (6 * (x % N)) (5 * N)

def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

def mk (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mk f n ||| (bif f n then 2 ^ n else 0)

theorem mk_spec (f : ℕ → Bool) (n s : ℕ) (h : (mk f n).testBit s = true) : s < n ∧ f s = true := by
  induction n with
  | zero => simp [mk] at h
  | succ n ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    · cases hf : f n with
      | false => simp [hf] at h
      | true =>
        simp only [hf, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst h
        exact ⟨Nat.lt_succ_self _, hf⟩

def tbl (N W : ℕ) (need : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    force (bif need n then acc ||| (mk (fun s => g N (s * n)) W <<< (W * n)) else acc)
      (tbl N W need n)

def row (T W r : ℕ) : ℕ := (T >>> (W * r)) % 2 ^ W

def Inv (N W T : ℕ) : Prop := ∀ i, T.testBit i = true → g N ((i % W) * (i / W)) = true

theorem inv_zero (N W : ℕ) : Inv N W 0 := by
  intro i hi
  simp at hi

theorem tbl_inv (N W : ℕ) (need : ℕ → Bool) (hW : 0 < W) (n acc : ℕ) (h : Inv N W acc) :
    Inv N W (tbl N W need n acc) := by
  induction n generalizing acc with
  | zero => simpa [tbl] using h
  | succ n ih =>
    rw [tbl, force_eq]
    apply ih
    cases need n with
    | false => simpa using h
    | true =>
      intro i hi
      simp only [cond_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | ⟨hge, hi⟩
      · exact h i hi
      · obtain ⟨hlt, hg⟩ := mk_spec _ _ _ hi
        obtain ⟨s, rfl⟩ : ∃ s, i = W * n + s := ⟨i - W * n, by omega⟩
        rw [Nat.add_sub_cancel_left] at hlt hg
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt,
          Nat.add_zero]
        exact hg

theorem row_spec {N W T : ℕ} (hT : Inv N W T) (hW : 0 < W) {r s : ℕ}
    (h : (row T W r).testBit s = true) : g N (s * r) = true := by
  rw [row, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  have := hT _ h.2
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.1, Nat.mul_add_div hW, Nat.div_eq_of_lt h.1,
    Nat.add_zero] at this

def G (N s a b c d e : ℕ) : Prop :=
  g N (s * a) = true ∧ g N (s * b) = true ∧ g N (s * c) = true ∧ g N (s * d) = true ∧
    g N (s * e) = true

theorem leaf {N W T : ℕ} (hT : Inv N W T) (hW : 0 < W) {a b c d e : ℕ}
    (h : Nat.ble 1 (row T W a &&& row T W b &&& row T W c &&& row T W d &&& row T W e) = true) :
    ∃ s, G N s a b c d e := by
  have hne : row T W a &&& row T W b &&& row T W c &&& row T W d &&& row T W e ≠ 0 := by
    have := Nat.le_of_ble_eq_true h
    omega
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  simp only [Nat.testBit_and, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := hs
  exact ⟨s, row_spec hT hW ha, row_spec hT hW hb, row_spec hT hW hc, row_spec hT hW hd,
    row_spec hT hW he⟩

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allB n f

theorem allB_spec {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) (x : ℕ) (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
    · exact ih h.2 h1
    · rw [h1]
      exact h.1

def allGe : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, lo, f => Nat.blt n lo || (f n && allGe n lo f)

theorem allGe_spec {n lo : ℕ} {f : ℕ → Bool} (h : allGe n lo f = true) (x : ℕ) (hlo : lo ≤ x)
    (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allGe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [Nat.blt_eq] at h
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
      · exact ih h.2 h1
      · rw [h1]
        exact h.1

def c2 (a b c d e : ℕ) : Bool := Nat.ble 2 (a % 2 + b % 2 + c % 2 + d % 2 + e % 2)

def c3 (a b c d e : ℕ) : Bool :=
  Nat.ble 2 ((a % 3 + 1) / 2 + (b % 3 + 1) / 2 + (c % 3 + 1) / 2 + (d % 3 + 1) / 2 + (e % 3 + 1) / 2)

def lift6 (p W T a b c d e : ℕ) : Bool :=
  allB 3 fun i => force (row T W (a + 2 * (p * i))) fun m0 =>
  allB 3 fun j => force (m0 &&& row T W (b + 2 * (p * j))) fun m1 =>
  allB 3 fun k => force (m1 &&& row T W (c + 2 * (p * k))) fun m2 =>
  allB 3 fun l => force (m2 &&& row T W (d + 2 * (p * l))) fun m3 =>
  allB 3 fun m => Nat.ble 1 (m3 &&& row T W (e + 2 * (p * m)))
    || !(c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l)) (e + 2 * (p * m)))

def lift2 (p W2 T2 W6 T6 a b c d e : ℕ) : Bool :=
  allB 2 fun i => force (row T2 W2 (a + p * i)) fun m0 =>
  allB 2 fun j => force (m0 &&& row T2 W2 (b + p * j)) fun m1 =>
  allB 2 fun k => force (m1 &&& row T2 W2 (c + p * k)) fun m2 =>
  allB 2 fun l => force (m2 &&& row T2 W2 (d + p * l)) fun m3 =>
  allB 2 fun m => Nat.ble 1 (m3 &&& row T2 W2 (e + p * m))
    || !(c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m))
    || lift6 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)

def chk (p h : ℕ) : Bool :=
  force (tbl p (h + 1) (fun _ => true) (h + 1) 0) fun T1 =>
  force (tbl (2 * p) (p + 1) (fun _ => true) (2 * p) 0) fun T2 =>
  force (tbl (6 * p) (3 * p + 1) (fun r => Nat.ble (r % p) h) (6 * p) 0) fun T6 =>
  force (row T1 (h + 1) 1) fun m0 =>
  allGe (h + 1) 1 fun a1 => force (m0 &&& row T1 (h + 1) a1) fun m1 =>
  allGe (h + 1) a1 fun a2 => force (m1 &&& row T1 (h + 1) a2) fun m2 =>
  allGe (h + 1) a2 fun a3 => force (m2 &&& row T1 (h + 1) a3) fun m3 =>
  allGe (h + 1) a3 fun a4 => Nat.ble 1 (m3 &&& row T1 (h + 1) a4)
    || lift2 p (p + 1) T2 (3 * p + 1) T6 1 a1 a2 a3 a4

theorem lift6_sound {p W T a b c d e : ℕ} (hT : Inv (6 * p) W T) (hW : 0 < W)
    (h : lift6 p W T a b c d e = true) (i j k l m : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hl : l < 3) (hm : m < 3)
    (hc : c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) = true) :
    ∃ s, G (6 * p) s (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) := by
  simp only [lift6, force_eq] at h
  have h1 := allB_spec (allB_spec (allB_spec (allB_spec (allB_spec h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false] at h1
  exact leaf hT hW h1

theorem lift2_sound {p W2 T2 W6 T6 a b c d e : ℕ} (h2 : Inv (2 * p) W2 T2) (hW2 : 0 < W2)
    (h : lift2 p W2 T2 W6 T6 a b c d e = true) (i j k l m : ℕ) (hi : i < 2) (hj : j < 2)
    (hk : k < 2) (hl : l < 2) (hm : m < 2)
    (hc : c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true) :
    (∃ s, G (2 * p) s (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)) ∨
      lift6 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true := by
  simp only [lift2, force_eq] at h
  have h1 := allB_spec (allB_spec (allB_spec (allB_spec (allB_spec h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (leaf h2 hW2 h1)
  · exact Or.inr h1

theorem chk_all {p h : ℕ} (hc : chk p h = true) (hp : 0 < p) (a1 a2 a3 a4 : ℕ) (h1 : 1 ≤ a1)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (h4 : a4 ≤ h)
    (e0 e1 e2 e3 e4 : ℕ) (he0 : e0 < 2) (he1 : e1 < 2) (he2 : e2 < 2) (he3 : e3 < 2) (he4 : e4 < 2)
    (c0 c1 c2' c3' c4 : ℕ) (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2' < 3) (hc3 : c3' < 3)
    (hc4 : c4 < 3)
    (hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true)
    (htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1)) (a2 + p * e2 + 2 * (p * c2'))
      (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4)) = true) :
    (∃ s, G p s 1 a1 a2 a3 a4) ∨
    (∃ s, G (2 * p) s (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4)) ∨
    (∃ s, G (6 * p) s (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))) := by
  simp only [chk, force_eq] at hc
  have h5 := allGe_spec (allGe_spec (allGe_spec (allGe_spec hc a1 h1 (by omega)) a2 h12 (by omega))
    a3 h23 (by omega)) a4 h34 (by omega)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h5 | h5
  · exact Or.inl (leaf (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h5)
  · rcases lift2_sound (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h5 e0 e1 e2 e3 e4
      he0 he1 he2 he3 he4 hpar with h6 | h6
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (lift6_sound (tbl_inv _ _ _ (by omega) _ _ (inv_zero _ _)) (by omega) h6
        c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 htri))

def far (t : ℝ) (z : ℤ) : Prop := (1 : ℝ) / 6 ≤ dist ((t * (z : ℝ) : ℝ) : UnitAddCircle) 0

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 6 ≤ f) (h2 : f ≤ 5 / 6) :
    (1 : ℝ) / 6 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

theorem far_of_g {N s r : ℕ} {z k : ℤ} (hN : 0 < N) (hz : z = (r : ℤ) + (N : ℤ) * k)
    (hg : g N (s * r) = true) : far ((s : ℝ) / N) z := by
  rw [g, Bool.and_eq_true] at hg
  have h1 : N ≤ 6 * (s * r % N) := Nat.le_of_ble_eq_true hg.1
  have h2 : 6 * (s * r % N) ≤ 5 * N := Nat.le_of_ble_eq_true hg.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdm : ((s : ℝ) * r) = (N : ℝ) * ((s * r / N : ℕ) : ℝ) + ((s * r % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * r) N).symm
  have h1' : (N : ℝ) ≤ 6 * ((s * r % N : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : 6 * ((s * r % N : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast h2
  unfold far
  refine dist_ge _ (((s * r / N : ℕ) : ℤ) + s * k) (((s * r % N : ℕ) : ℝ) / N) ?_ ?_ ?_
  · rw [hz]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN']
    linarith
  · rw [div_le_iff₀ hN']
    linarith

theorem decomp (p : ℕ) (hp : 0 < p) (y : ℤ) :
    ∃ (a e c : ℕ) (k1 k2 k3 : ℤ), (a : ℤ) = y % p ∧ e < 2 ∧ c < 3 ∧
      y = (a : ℤ) + (p : ℤ) * k1 ∧
      y = ((a + p * e : ℕ) : ℤ) + 2 * ((p : ℤ) * k2) ∧
      y = ((a + p * e + 2 * (p * c) : ℕ) : ℤ) + 6 * ((p : ℤ) * k3) := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hy : y = y % p + p * (y / p) := (Int.emod_add_mul_ediv y p).symm
  have hm2 : y / p = y / p % 2 + 2 * (y / p / 2) := (Int.emod_add_mul_ediv _ 2).symm
  have hm3 : y / p / 2 = y / p / 2 % 3 + 3 * (y / p / 2 / 3) := (Int.emod_add_mul_ediv _ 3).symm
  have ha : ((y % p).toNat : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp')
  have he : ((y / p % 2).toNat : ℤ) = y / p % 2 := Int.toNat_of_nonneg (by omega)
  have hc : ((y / p / 2 % 3).toNat : ℤ) = y / p / 2 % 3 := Int.toNat_of_nonneg (by omega)
  refine ⟨(y % p).toNat, (y / p % 2).toNat, (y / p / 2 % 3).toNat, y / p, y / p / 2, y / p / 2 / 3,
    ha, by omega, by omega, ?_, ?_, ?_⟩
  · rw [ha]
    exact hy
  · push_cast
    rw [ha, he]
    linear_combination hy + (p : ℤ) * hm2
  · push_cast
    rw [ha, he, hc]
    linear_combination hy + (p : ℤ) * hm2 + 2 * (p : ℤ) * hm3

theorem core {p h : ℕ} (hc : chk p h = true) (hp : 0 < p) (y0 y1 y2 y3 y4 : ℤ)
    (h0 : y0 % p = 1) (h1 : 1 ≤ y1 % p) (h12 : y1 % p ≤ y2 % p) (h23 : y2 % p ≤ y3 % p)
    (h34 : y3 % p ≤ y4 % p) (h4 : y4 % p ≤ h)
    (hE : 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2)
    (hT : 2 ≤ (y0 % 3 + 1) / 2 + (y1 % 3 + 1) / 2 + (y2 % 3 + 1) / 2 + (y3 % 3 + 1) / 2
      + (y4 % 3 + 1) / 2) :
    ∃ t : ℝ, 0 ≤ t ∧ far t y0 ∧ far t y1 ∧ far t y2 ∧ far t y3 ∧ far t y4 := by
  obtain ⟨a0, e0, c0, k0, l0, n0, ha0, he0, hc0, hA0, hB0, hC0⟩ := decomp p hp y0
  obtain ⟨a1, e1, c1, k1, l1, n1, ha1, he1, hc1, hA1, hB1, hC1⟩ := decomp p hp y1
  obtain ⟨a2, e2, c2', k2, l2, n2, ha2, he2, hc2, hA2, hB2, hC2⟩ := decomp p hp y2
  obtain ⟨a3, e3, c3', k3, l3, n3, ha3, he3, hc3, hA3, hB3, hC3⟩ := decomp p hp y3
  obtain ⟨a4, e4, c4, k4, l4, n4, ha4, he4, hc4, hA4, hB4, hC4⟩ := decomp p hp y4
  have ha0' : a0 = 1 := by omega
  subst ha0'
  have hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))
      = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have hp2 : 0 < 2 * p := by omega
  have hp6 : 0 < 6 * p := by omega
  rcases chk_all hc hp a1 a2 a3 a4 (by omega) (by omega) (by omega) (by omega) (by omega)
      e0 e1 e2 e3 e4 he0 he1 he2 he3 he4 c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 hpar htri with
    ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩
  · exact ⟨(s : ℝ) / p, by positivity, far_of_g hp hA0 g0, far_of_g hp hA1 g1, far_of_g hp hA2 g2,
      far_of_g hp hA3 g3, far_of_g hp hA4 g4⟩
  · exact ⟨(s : ℝ) / (2 * p : ℕ), by positivity,
      far_of_g (k := l0) hp2 (by rw [hB0]; push_cast; ring) g0, far_of_g (k := l1) hp2 (by rw [hB1]; push_cast; ring) g1,
      far_of_g (k := l2) hp2 (by rw [hB2]; push_cast; ring) g2, far_of_g (k := l3) hp2 (by rw [hB3]; push_cast; ring) g3,
      far_of_g (k := l4) hp2 (by rw [hB4]; push_cast; ring) g4⟩
  · exact ⟨(s : ℝ) / (6 * p : ℕ), by positivity,
      far_of_g (k := n0) hp6 (by rw [hC0]; push_cast; ring) g0, far_of_g (k := n1) hp6 (by rw [hC1]; push_cast; ring) g1,
      far_of_g (k := n2) hp6 (by rw [hC2]; push_cast; ring) g2, far_of_g (k := n3) hp6 (by rw [hC3]; push_cast; ring) g3,
      far_of_g (k := n4) hp6 (by rw [hC4]; push_cast; ring) g4⟩

theorem prime_case {p h : ℕ} (hc : chk p h = true) (hp : p.Prime) (hh : p = 2 * h + 1) (h5 : 5 ≤ p)
    (w : Fin 5 → ℕ) (hE : 2 ≤ ∑ i, (w i : ℤ) % 2) (hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2)
    (hnd : ∀ i, ¬ p ∣ w i) : ∃ t : ℝ, 0 ≤ t ∧ ∀ i, far t (w i) := by
  have hp0 : 0 < p := hp.pos
  have hco6 : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> omega
  have hcow : Nat.Coprime (w 0) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (hnd 0))
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcow hp.one_lt
  obtain ⟨u, hu6, hup⟩ := Nat.chineseRemainder hco6 1 v
  have hu6' : u % 6 = 1 := hu6
  have hu0 : u * w 0 % p = 1 := by
    have h1 := hup.mul_right (w 0)
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := by
    intro hd
    have h1 : p ∣ u * w 0 := Dvd.dvd.mul_right hd _
    rw [Nat.dvd_iff_mod_eq_zero] at h1
    omega
  have hpuw : ∀ i, ¬ p ∣ u * w i := fun i hd => (hp.dvd_mul.1 hd).elim hpu (hnd i)
  obtain ⟨u', hu'⟩ : ∃ u', u = 6 * u' + 1 := ⟨u / 6, by omega⟩
  let z : Fin 5 → ℤ := fun i =>
    if u * w i % p ≤ h then ((u * w i : ℕ) : ℤ) else -((u * w i : ℕ) : ℤ)
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ h ∧ z i % 2 = (w i : ℤ) % 2 ∧
      (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 ∧ ∀ t : ℝ, far t (z i) → far (t * u) (w i) := by
    intro i
    have hr0 : u * w i % p ≠ 0 := fun h0 => hpuw i (Nat.dvd_of_mod_eq_zero h0)
    have hrlt : u * w i % p < p := Nat.mod_lt _ hp0
    have hx : u * w i = 6 * (u' * w i) + w i := by
      rw [hu']
      ring
    have hdm : ((u * w i : ℕ) : ℤ) = (p : ℤ) * ((u * w i / p : ℕ) : ℤ) + ((u * w i % p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (u * w i) p).symm
    obtain ⟨r, hr⟩ : ∃ r, r = u * w i % p := ⟨_, rfl⟩
    rw [← hr] at hr0 hrlt hdm
    by_cases hle : u * w i % p ≤ h
    · have hzi : z i = ((u * w i : ℕ) : ℤ) := if_pos hle
      rw [← hr] at hle
      have hmod : z i % p = (r : ℤ) := by
        rw [hzi, hdm, Int.add_comm, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro t ht
      unfold far at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = t * u * (((w i : ℕ) : ℤ) : ℝ) := by
        rw [hzi]
        push_cast
        ring
      rwa [h1] at ht
    · have hzi : z i = -((u * w i : ℕ) : ℤ) := if_neg hle
      rw [← hr] at hle
      have hmod : z i % p = (p : ℤ) - (r : ℤ) := by
        have h1 : z i = ((p : ℤ) - (r : ℤ)) + (p : ℤ) * (-((u * w i / p : ℕ) : ℤ) - 1) := by
          rw [hzi, hdm]
          ring
        rw [h1, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h3 : (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 := by
        rcases (by omega : (w i : ℤ) % 3 = 0 ∨ (w i : ℤ) % 3 = 1 ∨ (w i : ℤ) % 3 = 2) with
          h3 | h3 | h3 <;> omega
      refine ⟨by omega, by omega, by omega, h3, ?_⟩
      intro t ht
      unfold far at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = -(t * u * (((w i : ℕ) : ℤ) : ℝ)) := by
        rw [hzi]
        push_cast
        ring
      rw [h1, AddCircle.coe_neg, dist_zero_right, norm_neg, ← dist_zero_right] at ht
      exact ht
  let σ := Tuple.sort (fun i => z i % (p : ℤ))
  have hmono : Monotone ((fun i => z i % (p : ℤ)) ∘ σ) := Tuple.monotone_sort _
  have hle0 : u * w 0 % p ≤ h := by omega
  have hz0 : z 0 % p = 1 := by
    have hzi : z 0 = ((u * w 0 : ℕ) : ℤ) := if_pos hle0
    rw [hzi, ← Int.natCast_mod, hu0]
    rfl
  have hy0 : z (σ 0) % p = 1 := by
    have h1 := (hz (σ 0)).1
    have h2 : z (σ 0) % p ≤ z (σ (σ.symm 0)) % p := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hz0] at h2
    omega
  have hE' : 2 ≤ z (σ 0) % 2 + z (σ 1) % 2 + z (σ 2) % 2 + z (σ 3) % 2 + z (σ 4) % 2 := by
    have h1 : ∑ i, z (σ i) % 2 = ∑ i, (w i : ℤ) % 2 := by
      rw [Equiv.sum_comp σ (fun i => z i % 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  have hT' : 2 ≤ (z (σ 0) % 3 + 1) / 2 + (z (σ 1) % 3 + 1) / 2 + (z (σ 2) % 3 + 1) / 2
      + (z (σ 3) % 3 + 1) / 2 + (z (σ 4) % 3 + 1) / 2 := by
    have h1 : ∑ i, (z (σ i) % 3 + 1) / 2 = ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
      rw [Equiv.sum_comp σ (fun i => (z i % 3 + 1) / 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  obtain ⟨t, ht, f0, f1, f2, f3, f4⟩ := core hc hp0 (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3))
    (z (σ 4)) hy0 (hz _).1 (hmono (by decide : (1 : Fin 5) ≤ 2)) (hmono (by decide : (2 : Fin 5) ≤ 3))
    (hmono (by decide : (3 : Fin 5) ≤ 4)) (hz _).2.1 hE' hT'
  have hall : ∀ k : Fin 5, far t (z (σ k)) := by
    intro k
    fin_cases k <;> assumption
  refine ⟨t * u, by positivity, fun i => ?_⟩
  have h1 := hall (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact (hz i).2.2.2.2 t h1

theorem amgm5 (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 5) ^ 5 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 5 => (1 : ℝ) / 5) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 5, (1 : ℝ) / 5 * x i = (∑ i, x i) / 5 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 5)) ^ 5 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 5

theorem chk29 : chk 29 14 = true := by decide +kernel

theorem chk31 : chk 31 15 = true := by decide +kernel

theorem chk37 : chk 37 18 = true := by decide +kernel

theorem chk41 : chk 41 20 = true := by decide +kernel

theorem chk43 : chk 43 21 = true := by decide +kernel

theorem chk47 : chk 47 23 = true := by decide +kernel

theorem chk53 : chk 53 26 = true := by decide +kernel

theorem chk59 : chk 59 29 = true := by decide +kernel

theorem chk61 : chk 61 30 = true := by decide +kernel

theorem chk67 : chk 67 33 = true := by decide +kernel

theorem chk71 : chk 71 35 = true := by decide +kernel

end LRC

theorem h1_proof : RA.H1 := by
  intro w hpos _ _ herase hsieve _ _ hsum
  have hunit : ∀ q : ℕ, 1 < q → ∃ i j : Fin 5, i ≠ j ∧ ¬ q ∣ w i ∧ ¬ q ∣ w j := by
    intro q hq
    have key : ∀ i₀ : Fin 5, ∃ j, j ≠ i₀ ∧ ¬ q ∣ w j := by
      intro i₀
      by_contra hcon
      push Not at hcon
      have h1 : q ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hcon j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have hE : 2 ≤ ∑ i, (w i : ℤ) % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 2 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => (w i : ℤ) % 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : (w i : ℤ) % 2 = 1 := by omega
    have h3 : (w j : ℤ) % 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  have hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 3 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => ((w i : ℤ) % 3 + 1) / 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : ((w i : ℤ) % 3 + 1) / 2 = 1 := by omega
    have h3 : ((w j : ℤ) % 3 + 1) / 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  by_contra hcon
  have key : ∀ p h : ℕ, LRC.chk p h = true → p.Prime → p = 2 * h + 1 → 5 ≤ p → ∃ i, p ∣ w i := by
    intro p h hc hp hh h5
    by_contra hnd
    push Not at hnd
    obtain ⟨t, ht, hfar⟩ := LRC.prime_case hc hp hh h5 w hE hT hnd
    refine hcon ⟨t, ht, fun i => ?_⟩
    have h6 : (1 : ℝ) / ((5 + 1 : ℕ) : ℝ) = 1 / 6 := by norm_num
    have h7 := hfar i
    unfold LRC.far at h7
    rw [Int.cast_natCast] at h7
    rw [ge_iff_le, h6]
    exact h7
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  obtain ⟨_, q4⟩ := hsieve 4 (by norm_num) (by norm_num)
  obtain ⟨_, q3⟩ := hsieve 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsieve 5 (by norm_num) (by norm_num)
  obtain ⟨_, q29⟩ := key 29 14 LRC.chk29 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q31⟩ := key 31 15 LRC.chk31 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q37⟩ := key 37 18 LRC.chk37 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q41⟩ := key 41 20 LRC.chk41 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q43⟩ := key 43 21 LRC.chk43 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q47⟩ := key 47 23 LRC.chk47 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q53⟩ := key 53 26 LRC.chk53 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q59⟩ := key 59 29 LRC.chk59 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q61⟩ := key 61 30 LRC.chk61 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q67⟩ := key 67 33 LRC.chk67 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q71⟩ := key 71 35 LRC.chk71 (by norm_num) (by norm_num) (by norm_num)
  have d1 : 4 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q4.trans (hd _)) (q3.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q5.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (q29.trans (hd _))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (q31.trans (hd _))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (q37.trans (hd _))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (q41.trans (hd _))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (q43.trans (hd _))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (q47.trans (hd _))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (q53.trans (hd _))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (q59.trans (hd _))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (q61.trans (hd _))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (q67.trans (hd _))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (q71.trans (hd _))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 150056117022484571820 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d13
    norm_num at h1
    exact h1
  have hS : ∑ i, w i ≤ 50625 := by
    have h1 : ∑ i : Fin 5, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 5, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h2 : (Nat.choose 6 2) ^ 4 = 50625 := by decide
    omega
  have hA := LRC.amgm5 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (150056117022484571820 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 50625 := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 5) ^ 5 ≤ ((50625 : ℝ) / 5) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  norm_num at hB
  linarith

namespace RB

open Finset

def H1 : Prop :=
  ∀ p ∈ ({37, 41, 53, 73, 107} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

def H2 : Prop :=
  ∀ p ∈ ({47, 67, 79, 103} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

def H3 : Prop :=
  ∀ p ∈ ({13, 31, 59, 89, 101} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

def H4 : Prop :=
  ∀ p ∈ ({19, 61, 71, 83, 97} : Finset ℕ), ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p

theorem dist_ge_seventh (y f : ℝ) (q : ℤ) (hy : y = q + f) (h1 : 1 / 7 ≤ f) (h2 : f ≤ 6 / 7) :
    dist (y : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round ((q : ℝ) + f) = m
  rcases le_or_gt (m - q) 0 with h | h
  · have h' : ((m : ℝ) - q) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - q := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - q := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

theorem lonely_of_mod (p s x : ℕ) (hp : 0 < p) (h1 : p ≤ s * x % (7 * p))
    (h2 : s * x % (7 * p) ≤ 6 * p) :
    dist ((((s : ℝ) / (7 * p : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hN : (0 : ℝ) < 7 * p := by positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = s * x / (7 * p) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = s * x % (7 * p) := ⟨_, rfl⟩
  rw [← hr] at h1 h2
  have hdm : ((s : ℝ) * x) = (7 * p : ℝ) * (q : ℝ) + (r : ℝ) := by
    have := (Nat.div_add_mod (s * x) (7 * p)).symm
    rw [← hq, ← hr] at this
    exact_mod_cast this
  have h1' : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
  have h2' : (r : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast h2
  refine dist_ge_seventh _ ((r : ℝ) / (7 * p : ℝ)) (q : ℤ) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN]
    linarith
  · rw [div_le_iff₀ hN]
    linarith

theorem amgm6 (z : Fin 6 → ℝ) (hz : ∀ i, 0 ≤ z i) : ∏ i, z i ≤ ((∑ i, z i) / 6) ^ 6 := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (1 / 6 : ℝ)) z
    (fun _ _ => by norm_num) (by simp) (fun i _ => hz i)
  have hl : (∏ i, z i ^ (1 / 6 : ℝ)) ^ 6 = ∏ i, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i)]
    norm_num
  have hr : ∑ i, (1 / 6 : ℝ) * z i = (∑ i, z i) / 6 := by
    rw [← Finset.mul_sum]
    ring
  rw [← hl, ← hr]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hz i) _)) h 6

theorem amgm6_nat (w : Fin 6 → ℕ) : 6 ^ 6 * ∏ i, w i ≤ (∑ i, w i) ^ 6 := by
  have h := amgm6 (fun i => (w i : ℝ)) (fun i => by positivity)
  have h' : (6 : ℝ) ^ 6 * ∏ i, (w i : ℝ) ≤ (∑ i, (w i : ℝ)) ^ 6 := by
    have h6 : ((∑ i, (w i : ℝ)) / 6) ^ 6 = (∑ i, (w i : ℝ)) ^ 6 / 6 ^ 6 := by ring
    rw [h6, le_div_iff₀ (by norm_num)] at h
    linarith
  exact_mod_cast h'

theorem sum_le_gcd_sum (w : Fin 6 → ℕ) :
    ∑ i, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 6)).powerset.erase ∅, S.gcd w := by
  have himg : ∑ i, w i = ∑ S ∈ (Finset.univ : Finset (Fin 6)).image (fun i => ({i} : Finset (Fin 6))),
      S.gcd w := by
    rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.gcd_singleton, normalize_eq]
  rw [himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨i, rfl⟩ := hS
    simp
  · intro _ _ _
    exact Nat.zero_le _

theorem main : H1 → H2 → H3 → H4 →
    LRA.RA.H2 := by
  intro h1 h2 h3 h4 w hpos _ _ _ hdiv _ h7 _ hsum
  by_contra hno
  have h7lo : 1 ≤ (Finset.univ.filter (fun i => 7 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 7 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

  have key : ∀ p : ℕ, 0 < p →
      (∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) →
        1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
        (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
        ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p) →
      p ∣ ∏ i, w i := by
    intro p hp hP
    by_cases hd : ∃ i, p ∣ w i
    · obtain ⟨i, hi⟩ := hd
      exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    · obtain ⟨s, hs⟩ := hP w (fun i hi => hd ⟨i, hi⟩) h7lo h7
      exact absurd ⟨(s : ℝ) / (7 * p : ℝ), by positivity,
        fun i => lonely_of_mod p s (w i) hp (hs i).1 (hs i).2⟩ hno
  have hd1 : ∀ p ∈ ({37, 41, 53, 73, 107} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h1 p hp)
  have hd2 : ∀ p ∈ ({47, 67, 79, 103} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h2 p hp)
  have hd3 : ∀ p ∈ ({13, 31, 59, 89, 101} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h3 p hp)
  have hd4 : ∀ p ∈ ({19, 61, 71, 83, 97} : Finset ℕ), p ∣ ∏ i, w i := fun p hp =>
    key p (by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; omega) (h4 p hp)
  set P : Finset ℕ := {37, 41, 53, 73, 107, 47, 67, 79, 103, 13, 31, 59, 89, 101, 19, 61, 71, 83,
    97} with hPdef
  have hPdvd : ∏ p ∈ P, p ∣ ∏ i, w i := by
    apply Finset.prod_primes_dvd
    · intro a ha
      rw [hPdef] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.prime_iff.mp (by norm_num)
    · intro a ha
      rw [hPdef] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hd1 _ (by simp), hd1 _ (by simp), hd1 _ (by simp), hd1 _ (by simp),
        hd1 _ (by simp), hd2 _ (by simp), hd2 _ (by simp), hd2 _ (by simp), hd2 _ (by simp),
        hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp), hd3 _ (by simp),
        hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp), hd4 _ (by simp)]
  have hsmall : ∀ j, 2 ≤ j → j ≤ 7 → j ∣ ∏ i, w i := by
    intro j hj2 hj7
    obtain ⟨i, hi⟩ := hdiv j hj2 hj7
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h420 : 420 ∣ ∏ i, w i := by
    have h12 : 12 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3)
      (hsmall 4 (by norm_num) (by norm_num)) (hsmall 3 (by norm_num) (by norm_num))
    have h60 : 60 ∣ ∏ i, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 12 5)
      h12 (hsmall 5 (by norm_num) (by norm_num))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 60 7)
      h60 (hsmall 7 (by norm_num) (by norm_num))
  have hPval : ∏ p ∈ P, p = 2278584371888353098558292597922681 := by
    rw [hPdef]
    decide
  have hcop : Nat.Coprime 420 2278584371888353098558292597922681 := by norm_num
  have hall : 420 * 2278584371888353098558292597922681 ∣ ∏ i, w i := by
    rw [← hPval] at hcop ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h420 hPdvd
  have hpos' : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hle : 420 * 2278584371888353098558292597922681 ≤ ∏ i, w i := Nat.le_of_dvd hpos' hall
  have hS : ∑ i, w i ≤ 21 ^ 5 := by
    have := sum_le_gcd_sum w
    have h75 : (Nat.choose 7 2) ^ 5 = 21 ^ 5 := by decide
    rw [h75] at hsum
    omega
  have hamgm := amgm6_nat w
  have hpow : (∑ i, w i) ^ 6 ≤ (21 ^ 5) ^ 6 := Nat.pow_le_pow_left hS 6
  have hfinal : 6 ^ 6 * (420 * 2278584371888353098558292597922681) ≤ (21 ^ 5) ^ 6 :=
    le_trans (Nat.mul_le_mul_left _ hle) (le_trans hamgm hpow)
  norm_num at hfinal

end RB

namespace LR7

def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (m + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by
  cases x <;> rfl

def forUp {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem forUp_sound {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', forUp f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : forUp f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => forUp f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

def slots (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => slots B f n + f n * 2 ^ (B * n)

theorem slots_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    slots B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slots, h3]
    calc slots B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slots {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (slots B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slots_lt (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [slots, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slots_of_lt {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (slots B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := testBit_slots hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem testBit_slots_ge {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (slots B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slots_lt hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem slots_mul (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * slots B f n = slots B (fun a => m * f a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, Nat.mul_add, ih, Nat.mul_assoc]

theorem slots_add (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slots B f n + slots B g n = slots B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [slots]
  | succ n ih => rw [slots, slots, slots, ← ih]; ring

def good (p a s : ℕ) : Bool := Nat.ble p (7 * (s * a % p)) && Nat.ble (7 * (s * a % p)) (6 * p)

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 7 * (s * a % p) ∧ 7 * (s * a % p) ≤ 6 * p := by
  simp [good, Nat.ble_eq]

def row (p W a : ℕ) : ℕ := slots 1 (fun s => bif good p a s then 1 else 0) W

theorem row_lt (p W a : ℕ) : row p W a < 2 ^ W := by
  have := slots_lt (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp)
  rw [Nat.one_mul] at this
  exact this

theorem testBit_row {p W a s : ℕ} (hs : s < W) : (row p W a).testBit s = good p a s := by
  have := testBit_slots (B := 1) (f := fun s => bif good p a s then 1 else 0) (n := W)
    (fun s _ => by cases good p a s <;> simp) hs Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [row, this]
  cases good p a s <;> simp

def TB (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (row p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := slots (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem pow_lt_pow_succ' (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem slotAt_eq (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (slots (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (pow_lt_pow_succ' _)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [testBit_slots hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem rowAt_eq (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
  slotAt_eq _ _ _ (fun a => row_lt _ _ _) a (by omega)

def zeroBits (T R O G m : ℕ) : ℕ := ((((m * R) &&& T) + O) &&& G) ^^^ G

theorem guard_bit (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem testBit_zeroBits_gen (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (zeroBits (slots (W + 1) rows n) (slots (W + 1) (fun _ => 1) n)
      (slots (W + 1) (fun _ => 2 ^ W - 1) n) (slots (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n =
      slots (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, slots_mul]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [testBit_slots_of_lt b1 hi, testBit_slots_of_lt b2 hi, testBit_slots_of_lt b3 hi,
        Nat.testBit_and]
    · rw [testBit_slots_ge b1 hi, testBit_slots_ge b2 hi, testBit_slots_ge b3 hi]
      rfl
  have hY : ((m * slots (W + 1) (fun _ => 1) n) &&& slots (W + 1) rows n) +
      slots (W + 1) (fun _ => 2 ^ W - 1) n =
      slots (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, slots_add]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => pow_lt_pow_succ' _
  rw [zeroBits, Nat.testBit_xor, Nat.testBit_and, hY,
    testBit_slots hb ha (by omega), testBit_slots hg ha (by omega),
    guard_bit _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem testBit_zeroBits (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (zeroBits (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& row p (p / 2 + 1) a = 0) :=
  testBit_zeroBits_gen _ _ _ _ (fun a => row_lt _ _ _) hm a (by omega)

def Q (p : ℕ) (t : List ℕ) : Prop :=
  ∀ y : Fin 6 → ℕ, (∀ i : Fin 6, y i % p = t.getD i 0) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ y i)).card →
    (Finset.univ.filter (fun i => 7 ∣ y i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, p ≤ s * y i % (7 * p) ∧ s * y i % (7 * p) ≤ 6 * p

theorem Q_of_good {p : ℕ} {t : List ℕ} (s : ℕ) (hs : ∀ i < 6, good p (t.getD i 0) s = true) :
    Q p t := by
  intro y hy _ _
  refine ⟨7 * s, fun i => ?_⟩
  have h1 : 7 * s * y i % (7 * p) = 7 * (s * y i % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have h2 : s * y i % p = s * t.getD i 0 % p := by
    rw [← hy i, Nat.mul_mod_mod]
  obtain ⟨g1, g2⟩ := good_iff.mp (hs i i.isLt)
  rw [h1, h2]
  exact ⟨g1, g2⟩

def okv (v : ℕ) : Bool := Nat.ble 1 v && Nat.ble v 5

theorem okv_iff {v : ℕ} : okv v = true ↔ 1 ≤ v ∧ v ≤ 5 := by simp [okv, Nat.ble_eq]

theorem key_mod (p α β y t c : ℕ) (hp : 0 < p) (hyt : y % p = t % p) (hyc : y % 7 = c % 7)
    (h : okv ((7 * (α * t % p) / p + β * c) % 7) = true) :
    p ≤ (7 * α + p * β) * y % (7 * p) ∧ (7 * α + p * β) * y % (7 * p) ≤ 6 * p := by
  obtain ⟨h1, h2⟩ := okv_iff.mp h
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = α * t % p := ⟨_, rfl⟩
  have hρ : α * y % p = ρ := by rw [hρdef, Nat.mul_mod, hyt, ← Nat.mul_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = 7 * ρ / p := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 7 * ρ % p := ⟨_, rfl⟩
  have h7ρ : 7 * ρ = p * j + f := by rw [hj, hf]; exact (Nat.div_add_mod _ _).symm
  have hfp : f < p := by rw [hf]; exact Nat.mod_lt _ hp
  obtain ⟨m, hm⟩ : ∃ m, m = β * c % 7 := ⟨_, rfl⟩
  have hβ : β * y % 7 = m := by rw [hm, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hjm : (j + β * c) % 7 = (j + m) % 7 := by
    rw [hm]; generalize β * c = X; omega
  rw [← hρdef, ← hj, hjm] at h1 h2
  obtain ⟨r, hr⟩ : ∃ r, r = (j + m) % 7 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (j + m) / 7 := ⟨_, rfl⟩
  have hjmq : j + m = 7 * q + r := by rw [hq, hr]; exact (Nat.div_add_mod _ _).symm
  rw [← hr] at h1 h2
  have hA : α * y = p * (α * y / p) + ρ := by rw [← hρ]; exact (Nat.div_add_mod _ _).symm
  have hB : β * y = 7 * (β * y / 7) + m := by rw [← hβ]; exact (Nat.div_add_mod _ _).symm
  have E : (7 * α + p * β) * y = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by
    calc (7 * α + p * β) * y = 7 * (α * y) + p * (β * y) := by ring
      _ = 7 * (p * (α * y / p) + ρ) + p * (7 * (β * y / 7) + m) := by rw [← hA, ← hB]
      _ = 7 * p * (α * y / p) + 7 * ρ + 7 * p * (β * y / 7) + p * m := by ring
      _ = 7 * p * (α * y / p) + (p * j + f) + 7 * p * (β * y / 7) + p * m := by rw [h7ρ]
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (j + m) + f := by ring
      _ = 7 * p * (α * y / p) + 7 * p * (β * y / 7) + p * (7 * q + r) + f := by rw [hjmq]
      _ = 7 * p * (α * y / p + β * y / 7 + q) + (p * r + f) := by ring
  have hr5 : p * r ≤ p * 5 := Nat.mul_le_mul_left p h2
  have hr1 : p * 1 ≤ p * r := Nat.mul_le_mul_left p h1
  have hlt : p * r + f < 7 * p := by omega
  rw [E, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  omega

def VMV : ℕ := 282673290876798

def zeroSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => zm.testBit i)
def freeSlots (zm : ℕ) : List ℕ := [0, 1, 2, 3, 4, 5].filter (fun i => !zm.testBit i)

theorem mem_zeroSlots {zm i : ℕ} : i ∈ zeroSlots zm ↔ i < 6 ∧ zm.testBit i = true := by
  simp only [zeroSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem mem_freeSlots {zm i : ℕ} : i ∈ freeSlots zm ↔ i < 6 ∧ zm.testBit i = false := by
  simp only [freeSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.not_eq_true']
  exact and_congr_left (fun _ => by constructor <;> intro h <;> omega)

theorem valid_of_card : ∀ zm < 64,
    1 ≤ (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card →
    (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card ≤ 2 → VMV.testBit zm = true := by
  decide +kernel

theorem free_len : ∀ zm < 64, VMV.testBit zm = true →
    1 ≤ (freeSlots zm).length ∧ (freeSlots zm).length ≤ 5 := by
  decide +kernel

def jv (p : ℕ) (t : List ℕ) (α i : ℕ) : ℕ := 7 * (α * t.getD i 0 % p) / p

theorem jv_lt {p : ℕ} (hp : 0 < p) (t : List ℕ) (α i : ℕ) : jv p t α i < 7 := by
  rw [jv, Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt (α * t.getD i 0) hp
  omega

def m7 (j β : ℕ) : ℕ := slots 1 (fun c => bif okv ((j + β * c) % 7) then 1 else 0) 7
def AT7 : ℕ := slots 7 (fun k => m7 (k / 7) (k % 7)) 49
def am7 (j β : ℕ) : ℕ := Nat.land (Nat.shiftRight AT7 (Nat.mul 7 (Nat.add (Nat.mul 7 j) β))) 127

theorem am7_spec : ∀ j < 7, ∀ β < 7, ∀ c < 7,
    (am7 j β).testBit c = okv ((j + β * c) % 7) := by
  decide +kernel

theorem am7_lt : ∀ j < 7, ∀ β < 7, am7 j β < 128 := by
  decide +kernel

def sp8 (B m : ℕ) : ℕ := slots B (fun c => bif m.testBit c then 1 else 0) 8
def KK (B : ℕ) : ℕ := slots (B - 1) (fun _ => 1) 8
def MM (B : ℕ) : ℕ := slots B (fun _ => 1) 8
def K1 : ℕ := KK 8
def Q1 : ℕ := MM 8
def K2 : ℕ := KK 64
def Q2 : ℕ := MM 64
def K3 : ℕ := KK 512
def Q3 : ℕ := MM 512
def K4 : ℕ := KK 4096
def Q4 : ℕ := MM 4096
def K5 : ℕ := KK 32768
def Q5 : ℕ := MM 32768

theorem spf_eq : ∀ m < 128, Nat.land (Nat.mul m K1) Q1 = sp8 8 m ∧
    Nat.land (Nat.mul m K2) Q2 = sp8 64 m ∧ Nat.land (Nat.mul m K3) Q3 = sp8 512 m ∧
    Nat.land (Nat.mul m K4) Q4 = sp8 4096 m ∧ Nat.land (Nat.mul m K5) Q5 = sp8 32768 m := by
  decide +kernel

theorem mul_sp8 {B X m c r : ℕ} (hX : X < 2 ^ B) (hc : c < 8) (hr : r < B) :
    (X * sp8 B m).testBit (B * c + r) = (m.testBit c && X.testBit r) := by
  have hf : ∀ a < 8, X * (bif m.testBit a then 1 else 0) < 2 ^ B := by
    intro a _
    cases m.testBit a
    · simp
    · simpa using hX
  rw [sp8, slots_mul, testBit_slots hf hc hr]
  cases m.testBit c <;> simp

theorem mul_sp8_lt {B X m : ℕ} (hX : X < 2 ^ B) : X * sp8 B m < 2 ^ (B * 8) := by
  have hf : ∀ a < 8, X * (bif m.testBit a then 1 else 0) < 2 ^ B := by
    intro a _
    cases m.testBit a
    · simp
    · simpa using hX
  rw [sp8, slots_mul]
  exact slots_lt hf

def P6 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  a0 * sp8 8 a1 * sp8 64 a2 * sp8 512 a3 * sp8 4096 a4 * sp8 32768 a5

theorem P6_spec {a0 a1 a2 a3 a4 a5 c0 c1 c2 c3 c4 c5 : ℕ} (h0 : a0 < 128)
    (hc0 : c0 < 8) (hc1 : c1 < 8) (hc2 : c2 < 8) (hc3 : c3 < 8) (hc4 : c4 < 8) (hc5 : c5 < 8) :
    (P6 a0 a1 a2 a3 a4 a5).testBit
      (32768 * c5 + (4096 * c4 + (512 * c3 + (64 * c2 + (8 * c1 + c0))))) =
    (a5.testBit c5 && (a4.testBit c4 && (a3.testBit c3 && (a2.testBit c2 &&
      (a1.testBit c1 && a0.testBit c0))))) := by
  have b1 : a0 < 2 ^ 8 := lt_trans h0 (by norm_num)
  have b2 : a0 * sp8 8 a1 < 2 ^ 64 := mul_sp8_lt b1
  have b3 : a0 * sp8 8 a1 * sp8 64 a2 < 2 ^ 512 := mul_sp8_lt b2
  have b4 : a0 * sp8 8 a1 * sp8 64 a2 * sp8 512 a3 < 2 ^ 4096 := mul_sp8_lt b3
  have b5 : a0 * sp8 8 a1 * sp8 64 a2 * sp8 512 a3 * sp8 4096 a4 < 2 ^ 32768 := mul_sp8_lt b4
  rw [P6, mul_sp8 b5 hc5 (by omega), mul_sp8 b4 hc4 (by omega), mul_sp8 b3 hc3 (by omega),
    mul_sp8 b2 hc2 (by omega), mul_sp8 b1 hc1 hc0]

def pr6 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a0 (Nat.land (Nat.mul a1 K1) Q1))
    (Nat.land (Nat.mul a2 K2) Q2)) (Nat.land (Nat.mul a3 K3) Q3)) (Nat.land (Nat.mul a4 K4) Q4))
    (Nat.land (Nat.mul a5 K5) Q5)

theorem pr6_eq {a0 a1 a2 a3 a4 a5 : ℕ} (h1 : a1 < 128) (h2 : a2 < 128) (h3 : a3 < 128)
    (h4 : a4 < 128) (h5 : a5 < 128) : pr6 a0 a1 a2 a3 a4 a5 = P6 a0 a1 a2 a3 a4 a5 := by
  rw [pr6, P6, ← (spf_eq a1 h1).1, ← (spf_eq a2 h2).2.1, ← (spf_eq a3 h3).2.2.1,
    ← (spf_eq a4 h4).2.2.2.1, ← (spf_eq a5 h5).2.2.2.2]
  rfl

def ix (c : ℕ → ℕ) : ℕ := 32768 * c 5 + (4096 * c 4 + (512 * c 3 + (64 * c 2 + (8 * c 1 + c 0))))

def bx (j0 j1 j2 j3 j4 j5 β : ℕ) : ℕ :=
  pr6 (am7 j0 β) (am7 j1 β) (am7 j2 β) (am7 j3 β) (am7 j4 β) (am7 j5 β)

theorem bx_sound (J c : ℕ → ℕ) (β : ℕ) (hJ : ∀ i, J i < 7) (hβ : β < 7) (hc : ∀ i < 6, c i < 7)
    (h : (bx (J 0) (J 1) (J 2) (J 3) (J 4) (J 5) β).testBit (ix c) = true) :
    ∀ i < 6, okv ((J i + β * c i) % 7) = true := by
  have a := fun i => am7_lt (J i) (hJ i) β hβ
  have c8 : ∀ i < 6, c i < 8 := fun i hi => Nat.lt_succ_of_lt (hc i hi)
  rw [bx, pr6_eq (a 1) (a 2) (a 3) (a 4) (a 5), ix, P6_spec (a 0) (c8 0 (by norm_num))
    (c8 1 (by norm_num)) (c8 2 (by norm_num)) (c8 3 (by norm_num)) (c8 4 (by norm_num))
    (c8 5 (by norm_num))] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := h
  have key : ∀ k < 6, (am7 (J k) β).testBit (c k) = true → okv ((J k + β * c k) % 7) = true := by
    intro k hk hb
    rwa [am7_spec (J k) (hJ k) β hβ (c k) (hc k hk)] at hb
  intro i hi
  interval_cases i
  · exact key 0 (by norm_num) h0
  · exact key 1 (by norm_num) h1
  · exact key 2 (by norm_num) h2
  · exact key 3 (by norm_num) h3
  · exact key 4 (by norm_num) h4
  · exact key 5 (by norm_num) h5

def bxA (p : ℕ) (t : List ℕ) (α : ℕ) : ℕ :=
  force (jv p t α 0) fun j0 => force (jv p t α 1) fun j1 => force (jv p t α 2) fun j2 =>
  force (jv p t α 3) fun j3 => force (jv p t α 4) fun j4 => force (jv p t α 5) fun j5 =>
    bx j0 j1 j2 j3 j4 j5 1 ||| (bx j0 j1 j2 j3 j4 j5 2 ||| (bx j0 j1 j2 j3 j4 j5 3 |||
      (bx j0 j1 j2 j3 j4 j5 4 ||| (bx j0 j1 j2 j3 j4 j5 5 ||| bx j0 j1 j2 j3 j4 j5 6))))

theorem bxA_sound {p : ℕ} {t : List ℕ} {α x : ℕ} (h : (bxA p t α).testBit x = true) :
    ∃ β < 7, (bx (jv p t α 0) (jv p t α 1) (jv p t α 2) (jv p t α 3) (jv p t α 4)
      (jv p t α 5) β).testBit x = true := by
  simp only [bxA, force_eq, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨1, by norm_num, h⟩
  · exact ⟨2, by norm_num, h⟩
  · exact ⟨3, by norm_num, h⟩
  · exact ⟨4, by norm_num, h⟩
  · exact ⟨5, by norm_num, h⟩
  · exact ⟨6, by norm_num, h⟩

def orA (F : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih n acc => bif Nat.beq n 0 then acc else
      force (acc ||| F (n % 64)) fun acc' => force (n / 64) fun n' => ih n' acc')

theorem orA_sound (F : ℕ → ℕ) (x : ℕ) : ∀ k n acc, (orA F k n acc).testBit x = true →
    acc.testBit x = true ∨ ∃ α, (F α).testBit x = true := by
  intro k
  induction k with
  | zero => intro n acc h; exact Or.inl h
  | succ k ih =>
    intro n acc h
    have e : orA F (k + 1) n acc = (bif Nat.beq n 0 then acc else
        force (acc ||| F (n % 64)) fun acc' => force (n / 64) fun n' => orA F k n' acc') := rfl
    rw [e] at h
    cases hb : Nat.beq n 0
    · rw [hb, cond_false] at h
      simp only [force_eq] at h
      rcases ih _ _ h with h1 | h1
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨_, h2⟩
      · exact Or.inr h1
    · rw [hb, cond_true] at h
      exact Or.inl h

def wm (zm i : ℕ) : ℕ := bif zm.testBit i then 1 else 126
def wz (zm : ℕ) : ℕ := pr6 (wm zm 0) (wm zm 1) (wm zm 2) (wm zm 3) (wm zm 4) (wm zm 5)

def WALL : ℕ := (List.range 64).foldl (fun acc zm => bif VMV.testBit zm then acc ||| wz zm else acc) 0

theorem wall_spec : ∀ zm < 64, VMV.testBit zm = true → WALL &&& wz zm = wz zm := by
  decide +kernel

theorem wm_lt (zm i : ℕ) : wm zm i < 128 := by
  unfold wm
  cases zm.testBit i <;> simp

theorem bit126 : ∀ v < 7, 1 ≤ v → (126 : ℕ).testBit v = true := by decide

theorem wm_bit {zm i v : ℕ} (hz : zm.testBit i = true → v = 0)
    (hf : zm.testBit i = false → 1 ≤ v ∧ v ≤ 6) : (wm zm i).testBit v = true := by
  unfold wm
  cases h : zm.testBit i
  · obtain ⟨h1, h2⟩ := hf h
    exact bit126 v (by omega) h1
  · rw [hz h]
    rfl

theorem wz_bit (zm : ℕ) (c : ℕ → ℕ) (hz : ∀ i < 6, zm.testBit i = true → c i = 0)
    (hf : ∀ i < 6, zm.testBit i = false → 1 ≤ c i ∧ c i ≤ 6) (h8 : ∀ i < 6, c i < 8) :
    (wz zm).testBit (ix c) = true := by
  rw [wz, pr6_eq (wm_lt _ _) (wm_lt _ _) (wm_lt _ _) (wm_lt _ _) (wm_lt _ _), ix,
    P6_spec (wm_lt _ _) (h8 0 (by norm_num)) (h8 1 (by norm_num)) (h8 2 (by norm_num))
    (h8 3 (by norm_num)) (h8 4 (by norm_num)) (h8 5 (by norm_num))]
  simp only [Bool.and_eq_true]
  exact ⟨wm_bit (hz 5 (by norm_num)) (hf 5 (by norm_num)),
    wm_bit (hz 4 (by norm_num)) (hf 4 (by norm_num)),
    wm_bit (hz 3 (by norm_num)) (hf 3 (by norm_num)),
    wm_bit (hz 2 (by norm_num)) (hf 2 (by norm_num)),
    wm_bit (hz 1 (by norm_num)) (hf 1 (by norm_num)),
    wm_bit (hz 0 (by norm_num)) (hf 0 (by norm_num))⟩

def liftOK (p : ℕ) (t : List ℕ) (c : ℕ) : Bool := Nat.beq (orA (bxA p t) 30 c 0 &&& WALL) WALL

theorem lift_cover {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true)
    (zm : ℕ) (hzm : zm < 64) (hv : VMV.testBit zm = true) (cr : ℕ → ℕ)
    (hz : ∀ i < 6, zm.testBit i = true → cr i = 0)
    (hf : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6) :
    ∃ α β, β < 7 ∧ ∀ i < 6, okv ((jv p t α i + β * cr i) % 7) = true := by
  have h7 : ∀ i < 6, cr i < 7 := by
    intro i hi
    cases hb : zm.testBit i
    · have := hf i hi hb; omega
    · have := hz i hi hb; omega
  have hx := wz_bit zm cr hz hf (fun i hi => Nat.lt_succ_of_lt (h7 i hi))
  rw [← wall_spec zm hzm hv, Nat.testBit_and, Bool.and_eq_true] at hx
  have he := Nat.eq_of_beq_eq_true hl
  have hW := hx.1
  rw [← he, Nat.testBit_and, Bool.and_eq_true] at hW
  rcases orA_sound _ _ _ _ _ hW.1 with h0 | ⟨α, hα⟩
  · simp at h0
  obtain ⟨β, hβ, hb⟩ := bxA_sound hα
  exact ⟨α, β, hβ, bx_sound (fun i => jv p t α i) cr β (fun i => jv_lt hp t α i) hβ h7 hb⟩

theorem Q_of_lift {p : ℕ} (hp : 0 < p) {t : List ℕ} {c : ℕ} (hl : liftOK p t c = true) : Q p t := by
  intro y hy hlo hhi

  let zf : ℕ → ℕ := fun i => if h : i < 6 then (if 7 ∣ y ⟨i, h⟩ then 1 else 0) else 0
  have hzf : ∀ a < 6, zf a < 2 ^ 1 := by
    intro a ha; simp only [zf, ha, dite_true]; split <;> norm_num
  obtain ⟨zm, hzm⟩ : ∃ zm, zm = slots 1 zf 6 := ⟨_, rfl⟩
  have hzm64 : zm < 64 := by rw [hzm]; simpa using slots_lt hzf
  have hbit : ∀ i : Fin 6, zm.testBit i = decide (7 ∣ y i) := by
    intro i
    have := testBit_slots hzf (a := i) (r := 0) i.isLt Nat.zero_lt_one
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [hzm, this]
    simp only [zf, i.isLt, dite_true, Fin.eta]
    split <;> simp [*]
  have hcard : (Finset.univ.filter (fun i : Fin 6 => zm.testBit i = true)).card =
      (Finset.univ.filter (fun i => 7 ∣ y i)).card := by
    congr 1; ext i; simp [hbit i]
  have hv : VMV.testBit zm = true := valid_of_card zm hzm64 (by omega) (by omega)

  let cr : ℕ → ℕ := fun i => if h : i < 6 then y ⟨i, h⟩ % 7 else 0
  have hcr0 : ∀ i < 6, zm.testBit i = true → cr i = 0 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : 7 ∣ y ⟨i, hi⟩ := of_decide_eq_true h1.symm
    simp only [cr, hi, dite_true]
    exact Nat.mod_eq_zero_of_dvd h7
  have hcr1 : ∀ i < 6, zm.testBit i = false → 1 ≤ cr i ∧ cr i ≤ 6 := by
    intro i hi hz
    have h1 := hbit ⟨i, hi⟩
    rw [Fin.val_mk, hz] at h1
    have h7 : ¬ 7 ∣ y ⟨i, hi⟩ := of_decide_eq_false h1.symm
    simp only [cr, hi, dite_true]
    have h2 := Nat.mod_lt (y ⟨i, hi⟩) (show 0 < 7 by norm_num)
    have h3 : y ⟨i, hi⟩ % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨α, β, hβ7, hall⟩ := lift_cover hp hl zm hzm64 hv cr hcr0 hcr1
  refine ⟨7 * α + p * β, fun i => ?_⟩
  have hi := hall i i.isLt
  have hcri : cr i = y i % 7 := by simp [cr, i.isLt]
  apply key_mod p α β (y i) (t.getD i 0) (cr i) hp
  · rw [← hy i, Nat.mod_mod]
  · rw [hcri, Nat.mod_mod]
  · exact hi

def liftStep (p : ℕ) (t : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | [] => none
  | c :: cs => bif liftOK p t c then some cs else none

def mainCheck (p lo n : ℕ) (cs : List ℕ) : Option (List ℕ) :=
  force (p / 2) fun h =>
  force (TB p) fun T => force (RR p) fun R => force (OO p) fun O => force (GG p) fun G =>
  force (2 ^ (h + 1) - 1) fun M =>
  force ((T >>> ((h + 1 + 1) * 1)) &&& M) fun m0 =>
  forUp (fun a1 s =>
    force (m0 &&& ((T >>> ((h + 1 + 1) * a1)) &&& M)) fun m1 =>
    forUp (fun a2 s =>
      force (m1 &&& ((T >>> ((h + 1 + 1) * a2)) &&& M)) fun m2 =>
      forUp (fun a3 s =>
        force (m2 &&& ((T >>> ((h + 1 + 1) * a3)) &&& M)) fun m3 =>
        forUp (fun a4 s =>
          force (m3 &&& ((T >>> ((h + 1 + 1) * a4)) &&& M)) fun m4 =>
          force (zeroBits T R O G m4 >>> ((h + 1 + 1) * a4)) fun K =>
          bif Nat.beq K 0 then some s else
          forUp (fun a5 s =>
            bif K.testBit ((h + 1 + 1) * (a5 - a4) + (h + 1)) then
              liftStep p [1, a1, a2, a3, a4, a5] s
            else some s) (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo cs

theorem Q_of_mask {p a1 a2 a3 a4 a5 : ℕ}
    (hne : row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) a1 &&& row p (p / 2 + 1) a2 &&&
      row p (p / 2 + 1) a3 &&& row p (p / 2 + 1) a4 &&& row p (p / 2 + 1) a5 ≠ 0) :
    Q p [1, a1, a2, a3, a4, a5] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (row_lt p (p / 2 + 1) a5)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_row hsW] at hs
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hs
  refine Q_of_good s (fun i hi => ?_)
  interval_cases i <;> simpa

theorem mainCheck_sound {p lo n : ℕ} {cs cs' : List ℕ} (hp : 0 < p)
    (h : mainCheck p lo n cs = some cs') :
    ∀ a1 a2 a3 a4 a5, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
      a5 ≤ p / 2 → Q p [1, a1, a2, a3, a4, a5] := by
  simp only [mainCheck, force_eq] at h
  have hra : ∀ a ≤ p / 2,
      (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = row p (p / 2 + 1) a :=
    fun a ha => rowAt_eq p a ha
  intro a1 a2 a3 a4 a5 hlo hhi h1 h12 h23 h34 h45 h5
  refine forUp_sound (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ p / 2 → Q p [1, b1, b2, b3, b4, b5]) ?_ n lo cs cs' h a1 hlo hhi h1
      a2 a3 a4 a5 h12 h23 h34 h45 h5
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 g12 g23 g34 g45 g5
  refine forUp_sound (P := fun c2 => ∀ c3 c4 c5, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ p / 2 →
      Q p [1, b1, c2, c3, c4, c5]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega) b3 b4 b5 g23 g34 g45 g5
  intro c2 s2 s2' hs2 c3 c4 c5 k23 k34 k45 k5
  refine forUp_sound (P := fun d3 => ∀ d4 d5, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ p / 2 →
      Q p [1, b1, c2, d3, d4, d5]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 k34 k45 k5
  intro d3 s3 s3' hs3 d4 d5 l34 l45 l5
  refine forUp_sound (P := fun e4 => ∀ e5, e4 ≤ e5 → e5 ≤ p / 2 →
      Q p [1, b1, c2, d3, e4, e5]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 l45 l5
  intro e4 s4 s4' hs4 e5 m45 m5
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h] at hs4
  set m4 := row p (p / 2 + 1) 1 &&& row p (p / 2 + 1) b1 &&& row p (p / 2 + 1) c2 &&&
    row p (p / 2 + 1) d3 &&& row p (p / 2 + 1) e4 with hm4
  have hm4lt : m4 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (row_lt _ _ _)
  have hK : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = decide (m4 &&& row p (p / 2 + 1) a5 = 0) := by
    intro a5 ha5 ha5'
    rw [Nat.testBit_shiftRight, ← testBit_zeroBits p m4 a5 hm4lt ha5']
    congr 1
    have : (p / 2 + 1 + 1) * a5 = (p / 2 + 1 + 1) * e4 + (p / 2 + 1 + 1) * (a5 - e4) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha5]
    omega
  have hgood : ∀ a5, e4 ≤ a5 → a5 ≤ p / 2 →
      (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (a5 - e4) + (p / 2 + 1)) = false → Q p [1, b1, c2, d3, e4, a5] := by
    intro a5 ha5 ha5' hf
    rw [hK a5 ha5 ha5'] at hf
    exact Q_of_mask (of_decide_eq_false hf)
  cases hk0 : Nat.beq (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)) 0
  · rw [hk0, cond_false] at hs4
    refine forUp_sound (P := fun f5 => e4 ≤ f5 → f5 ≤ p / 2 → Q p [1, b1, c2, d3, e4, f5]) ?_ _ e4
      s4 s4' hs4 e5 m45 (by omega) m45 m5
    intro f5 s5 s5' hs5 hf5 hf5'
    cases hbit : (zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4)).testBit
        ((p / 2 + 1 + 1) * (f5 - e4) + (p / 2 + 1))
    · exact hgood f5 hf5 hf5' hbit
    · rw [hbit, cond_true] at hs5
      unfold liftStep at hs5
      split at hs5
      · simp at hs5
      · rename_i c cs
        cases hl : liftOK p [1, b1, c2, d3, e4, f5] c
        · rw [hl] at hs5; simp at hs5
        · exact Q_of_lift hp hl
  · have hk : zeroBits (TB p) (RR p) (OO p) (GG p) m4 >>> ((p / 2 + 1 + 1) * e4) = 0 :=
      Nat.eq_of_beq_eq_true hk0
    exact hgood e5 m45 m5 (by rw [hk]; simp)

theorem neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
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

theorem solve_of_sorted (p : ℕ) (hP : p.Prime) (hp7 : 7 < p)
    (hQ : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 → a5 ≤ p / 2 →
      Q p [1, a1, a2, a3, a4, a5]) :
    ∀ x : Fin 6 → ℕ, (∀ i, ¬ p ∣ x i) → 1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
      (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
      ∃ s : ℕ, ∀ i, p ≤ s * x i % (7 * p) ∧ s * x i % (7 * p) ≤ 6 * p := by
  intro x hx hlo hhi
  have hp0 : 0 < p := by omega
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hx 0)).symm hP.one_lt
  have hco : Nat.Coprime p 7 := (Nat.coprime_primes hP (by norm_num)).mpr (by omega)
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu7 : u % 7 = 1 := hu2
  have hb0 : u * x 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]; exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * x 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * x i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
  let f : Fin 6 → ℕ := fun i => if u * x i % p ≤ p / 2 then u * x i % p else p - u * x i % p
  have hf : ∀ i, 1 ≤ f i ∧ f i ≤ p / 2 := by
    intro i
    have h1 := hbne i
    have h2 := Nat.mod_lt (u * x i) hp0
    simp only [f]
    split <;> omega
  have hf0 : f 0 = 1 := by
    simp only [f, hb0]
    split <;> omega
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have hm : ∀ i j : Fin 6, i ≤ j → f (Tuple.sort f i) ≤ f (Tuple.sort f j) := fun i j h => hmono h
  have hg0 : f (Tuple.sort f 0) = 1 := by
    have h1 := hm 0 ((Tuple.sort f).symm 0) (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hf0] at h1
    have := (hf (Tuple.sort f 0)).1
    omega
  have hQt := hQ (f (Tuple.sort f 1)) (f (Tuple.sort f 2)) (f (Tuple.sort f 3))
    (f (Tuple.sort f 4)) (f (Tuple.sort f 5))
    (by have := hm 0 1 (by decide); omega) (hm 1 2 (by decide)) (hm 2 3 (by decide))
    (hm 3 4 (by decide)) (hm 4 5 (by decide)) (hf _).2
  have hget : ∀ i : Fin 6, [1, f (Tuple.sort f 1), f (Tuple.sort f 2), f (Tuple.sort f 3),
      f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 = f (Tuple.sort f i) := by
    intro i
    fin_cases i
    · simp [hg0]
    all_goals rfl
  let e : Fin 6 → ℕ := fun i => if u * x (Tuple.sort f i) % p ≤ p / 2 then 1 else 7 * p - 1
  let y : Fin 6 → ℕ := fun i => e i * (u * x (Tuple.sort f i)) % (7 * p)
  have hy : ∀ i : Fin 6, y i % p = [1, f (Tuple.sort f 1), f (Tuple.sort f 2),
      f (Tuple.sort f 3), f (Tuple.sort f 4), f (Tuple.sort f 5)].getD i 0 := by
    intro i
    rw [hget i]
    simp only [y, e, f]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 7 rfl)]
    by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
    · rw [if_pos hc, if_pos hc, Nat.one_mul]
    · rw [if_neg hc, if_neg hc]
      exact neg_mod (7 * p) p _ hp0 (Dvd.intro_left 7 rfl) (by omega) (hbne _)
  have h7y : ∀ i : Fin 6, 7 ∣ y i ↔ 7 ∣ x (Tuple.sort f i) := by
    intro i
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have he : e i % 7 = 1 ∨ e i % 7 = 6 := by
      simp only [e]
      split
      · left; rfl
      · right; omega
    simp only [y]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), Nat.mul_mod, Nat.mul_mod u, hu7, Nat.one_mul,
      Nat.mod_mod]
    have hr := Nat.mod_lt (x (Tuple.sort f i)) (show 0 < 7 by norm_num)
    generalize x (Tuple.sort f i) % 7 = r at hr ⊢
    rcases he with he | he <;> rw [he] <;> interval_cases r <;> simp
  have hcard : (Finset.univ.filter (fun i => 7 ∣ y i)).card =
      (Finset.univ.filter (fun i => 7 ∣ x i)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Tuple.sort f) (fun i => h7y i))
  obtain ⟨s, hs⟩ := hQt y hy (by omega) (by omega)
  refine ⟨s * u, fun j => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, Tuple.sort f i = j := ⟨(Tuple.sort f).symm j, Equiv.apply_symm_apply _ _⟩
  have hsi := hs i
  simp only [y, e] at hsi
  have hmul : s * (u * x (Tuple.sort f i)) = s * u * x (Tuple.sort f i) := by ring
  by_cases hc : u * x (Tuple.sort f i) % p ≤ p / 2
  · rw [if_pos hc, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
    exact hsi
  · rw [if_neg hc, Nat.mul_mod_mod] at hsi
    have hre : s * ((7 * p - 1) * (u * x (Tuple.sort f i))) =
        (7 * p - 1) * (s * u * x (Tuple.sort f i)) := by ring
    rw [hre] at hsi
    by_cases hz : s * u * x (Tuple.sort f i) % (7 * p) = 0
    · exfalso
      have : (7 * p - 1) * (s * u * x (Tuple.sort f i)) % (7 * p) = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      omega
    · rw [neg_mod (7 * p) (7 * p) _ (by omega) (dvd_refl _) (by omega) hz] at hsi
      have := Nat.mod_lt (s * u * x (Tuple.sort f i)) (show 0 < 7 * p by omega)
      omega

def c37_0 : PLift (mainCheck 37 1 2
    (LRA.unpackWitnesses 32 4 91 0x1a48331e54698cbc9b4b8ef968af0848555960b3f2c848784bdd0db489663c4a4fac21e35e088547e542f3291d1e91a88e50f0c6a6d975685e2d5327cc40b1172c84b5573ca302efaa59c281aa58e59c51e6348350341820b3ac8c3ee1470b614559184c4171da3ea863ae2629d75a644487e81b042c9e4d6e259d4e79e259194281d888a4ca105b66a67bd105d87c4385c6de3534b10d79050a27916e16938d05de6496aca8ec478f113a118f0e6c83902e99c6d86cba9af536166605c39c9a312eaa7991f78d48e14192d6213104a13da3a3a83658839c1674450e2a7e40689c61c2258e60a3d3b12ecb08cf9b6178825675e7502a228528d4448efe22abb6616950a05c63f8c68577188b28dc03987c52465a421f0e8ee0aa1d873097453a1e9babc0762c84443499c41714974bb01e88cba13e43ef48e311c2c26dd60eb030eac39c848863ce3a070834f085a3951d44b390150b27e45c2c518f70d295782c64de2212898b06f927611128c18e22b3eeb23f35e05c2e39c5922ca8958d9aea309e710c1633c1e2434506069ae9a9b230c4f04e1a526310a84365779518420eabacfc2d1d8c7ae13a54b3c430116912447e23e72d1908b02be3cb202818791a245d616881a6c64164) = some []) := ⟨by decide +kernel⟩

def c37_1 : PLift (mainCheck 37 3 1
    (LRA.unpackWitnesses 31 5 81 0x221d52987cbc7832993dd54557c772427a8b8ce863d84d2ae987aa4be43cc83946880851f8859814924813a7aac38b9aabe4a611ade7c40cc493759b54278988cf4d0889572113473d123c231f54912120987c9e711602209880cd1d109147c51e238903a8240e349e36f9e402481e424f6c74923692409d0465d482155a00d874e248b6c240e2487348b69c6bd4452e92a48ca549608597c93713a78ecd1048a992029d78b9135f20a703905b0d0657589d3d814470966c3809649048cb04c0f719a99e49303123892129e8823121db8e889825265d81f4db1c2a82a30fb8be03d12190c26bf1a4e162345f69c1c650c6c2396d042a3a7124a3c32c22ea8167156542f524597215958688155e285f024a1cd0f4501ea9c2f9b21100e4a0cba090a4b24d046a2492f08c81a48ba6b3e88a17ce48278f5c039af90497c67827540533a8beb9e39fe3c8c4713aaf46934a3a4c944b1d08ae98a61f112903cb0861eb683a7843e44430aac4d2e3891ba4c8453d24470c6e2033c589af44b40faa8db0f40e135d69f2a28d38e118552591d148f7187d10d4e339f5913c90d25d0346eaefaad40b) = some []) := ⟨by decide +kernel⟩

def c37_2 : PLift (mainCheck 37 4 1
    (LRA.unpackWitnesses 31 5 81 0xfaef028967aa14c72952d95e5218d1103d59a55d14716a10badc46266a1821aa936440a7c41c98c21ac860585545265321e2b6b8c5d14279f4844e963111b82264bc2f9a446aac2a14e344d403329b0481e90d30b497725168f484558e6247083b826c6fba7ab1b6170931c0446312f169851c2de813e8c87cf5c911d64d87e156094827d159568905df4c9e482ac4c2e9841a82c10ae12a4a829221d362118be8d440f489209f6501c9b0941b4f2a9f66339d6054c9819aea2384f31f89c2c8985565126176c888f243d76d0485eb98214a8f861ebbed44a80e3113c8497efc8892a8f9e2235a031363230449ae9f84f20e824d2af36c8812a44aac6b628c8d1cf9448065cd54f297b1845902c920d3e7221b419e7320a329ae7bb02b12b081302db012c82e4941f3cd0a24dd12cd7a4249619510d24494f16a86ce54715b1d0ea991c4d274e19616125320ca2d754902e8baaa6c2f4190832b93420c93df1f389bf03038465cd49b2c54e28f245a3c7458089ae1e12060f20ab0a2c13cea65c011242b48b672ca844f391b65aad16457d71f0d0903e224411759705132d8c78a11318346c9ee168) = some []) := ⟨by decide +kernel⟩

def c37_3 : PLift (mainCheck 37 5 1
    (LRA.unpackWitnesses 32 4 46 0x6a61143105944e4c814e894070c199385606c94ce2904cf603c932c14d2b348863aa9b11e80c2ca4cf2886724a9c6f9cea30a471a8a4304f28824184811dc283427a98ed3211ecc8d149f38d92875224aa22921c945271970b238d3ada0ba709f1c62179544e065b3482d3a314984a9c5936c354e791149c5464986019d6cadc1915d8823a3210a5029397c529a88e05ae68261c945c51a36a6a59ce86499322c130fa4dd5593c9051626262cac291ee342471e4a6aa3a51868333c5c27229b7d44e3385766ca8c330e4e2683509ab95303ac484a89243a04b41669951e8e19f224a0642983f1987ae8369b9171191a39) = some []) := ⟨by decide +kernel⟩

def c37_4 : PLift (mainCheck 37 6 2
    (LRA.unpackWitnesses 31 5 81 0x5c1106611264121234e258529190e276409768d2789d39b60509ab0c4aecae6cbec48392ec180a841222eb4626f238b900acc12c70c0908934b70a5a31d1879b0d22758e64d05d469d79790f274a0573da253043890c3a78b0dc523653230e402198544c90e0c736bfc2d9809e73d0bac448ab24dd24c6a00ccb45510f24824a7ce0452a9b44c8790ab07940ca24a4a884e02990dae4d409a2bbe4f5e17cb50726160b640eedbb1a648eaa2e5a123e4850b1a23870d49b422160738574f715f29530475a56d90b32b8622e530302a944dc6f1246cb7e354b036c28f0872f67b5240c13c261021a1e412095976d500b87b630fce65392129307b0d0628e1008a39f81a7f30c9edbe2a6e88edc8220ae3243504882a6504bc8e8ca85cb8cd3e44d203469a87a79341b0da1c8a0975462d558d660e6c9a42db560179b1322ba3a35c7414079764991a0d1b04f688247556459f11345522c40e814bae43d76dd1cb72013d578966476c1749334339b45654038566d7615644e49b22054cd81d5c9243690ab1aba690c04b0b137972d4903a1cf601243563c8438cb67b267028381aa68ac10afb6aa1f2123444) = some []) := ⟨by decide +kernel⟩

def c37_5 : PLift (mainCheck 37 8 11
    (LRA.unpackWitnesses 31 5 40 0x28eb0f331132416728093e8911b6f24ac2c124510faa23122958cb21c90ecba5831289b20e8e3092f1184a5a2836fc68ccbc9c042e8e2611cdbad2ab8eac19c28d991b3cd1d7e5d53526c98c2a70490f87ba340c13a81303c992281e49b212ba72668c4a20126f9a71355e65d34364a254c046548538ab0b26bb65529f4c7f1ce8dc4095595d12c192c261d70912868dd1c90714e483b49a1af264364994132f2eaaa2459938a1c30b4861c3fb0428ab4703099ea021304f1a7361a84c9e0bc31cc2a918736130694632023a6aa6306c2e810a) = some []) := ⟨by decide +kernel⟩

theorem sorted37 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 37 / 2 → Q 37 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 18 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c37_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c37_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol37 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 37 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 37 ≤ s * x i % (7 * 37) ∧ s * x i % (7 * 37) ≤ 6 * 37 :=
  solve_of_sorted 37 (by norm_num) (by norm_num) sorted37

def c41_0 : PLift (mainCheck 41 1 20
    (LRA.unpackWitnesses 32 4 90 0x59272831a3e04c8ea4c34de08a40f4d79286890c2cc2b4f19a7a72d405185e23030ccd9c4755995326760c041651cc14956e73d2165d874b88f42d02cbc888df6e738845da9d922be3125cf41e571835623f44e94d65d8b1c44f4247b65a1949ce870b95530eab3667466878b125aa20cdccbae34102dc70b7db2433b2909128dd895b8d93ca7aa0d94f2301c7d674f547f02880d2193194e32889054c08caac7a55f08b5185c69838a45270a47083657290f64b51f4e2a581978a86da25c2330d55dea0f99cf18ea1d26a2d8f38ae9d81e51d4047ea6db8a2e760976da41599637564144c3508815a38df60778e05a88d3657695a8227151173cc93195a27666308aa145daae09f60d8558b851506bc84c8478a3418e66a1b20a89eae4a3249a8dcd0e4289477674eae09ad9ce83eab48a45e7653923f31229c96489311274322cc6d025266c95191b08828698bbea9898ce4aa43e6254a2d27028666572843822a20e381a6a4b138cba34dca428bc65f02528b1bb1656212768f8bb480e14b3202b0b427345534453878f9e2b31cf3698528d8d19f2233e1387aa0715120c9c83f14f08d20238b867c7177a79087e7f31f13681db054e98c5889676428fb12a22619e212644e638e071b2d54d2433e2a0a4f188572823) = some []) := ⟨by decide +kernel⟩

theorem sorted41 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 41 / 2 → Q 41 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 20 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c41_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol41 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 41 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 41 ≤ s * x i % (7 * 41) ∧ s * x i % (7 * 41) ≤ 6 * 41 :=
  solve_of_sorted 41 (by norm_num) (by norm_num) sorted41

def c53_0 : PLift (mainCheck 53 1 4
    (LRA.unpackWitnesses 32 4 86 0x109ec89eb8e0d596c789e4908f19626e41209893b4191f552cea4a9033811ed376b7063884817d40c497d69b87963e4c651c24855280f317948b070762d5851c7a4b0675a68b9cab713953b94a5f4b4a9c78c948696c496348a0bda4504c9074fab449884d7be14b7d548560a8a7b906558d5b40a7b33fd71370dc74a7d8eac1f24b09848ef32595929e4762d3d63c7b24df90b55c970b29c290f64aba7733a9b535663561c522368c044e2ca70ccd203a8e49b034752caca55e85a24e548277d87434554ad19151c190d8e9754d24308e0641f5cd28bd04d7b071242bee54973cedb42c99c4f4552139e8c56652b38a4e3844a2ccc0a1d66983c0625e9554eb59d722e7a351b1c10ec5ef0d37531ba271d22a5c6127ca708b155870ed3168c4812b62e09051e17a6322f3edae5f28f24d0ca11012dc49f7aa2465667747532bd5b33f7952a6a4bdf40f3ae23867684edc3567447c8b5d19e1c9de192514862249c2826db18b964f2a945a0876048121199a248a67d66030cdaf5540a624631e67203eaef99d48ad34542421cf2189919a599ceaad424b6323c13a4f61f5e95240b8ad824515840cf589145fa2a5c33) = some []) := ⟨by decide +kernel⟩

def c53_1 : PLift (mainCheck 53 5 4
    (LRA.unpackWitnesses 32 4 84 0x22a668c9c92714aa6e9285455f9a2ace352912aba515b611f4a4274630e93806b627564a64484938ca5355671a724b891545aad478314e487a762a3295a11f90f48db2c83c5ad9758212a75836a97295922a9cc12576d02530a4a2809c5b386a82735cbe42786261d821cfc74a7c9823c4d3b5b958cd94d3a296d80baa878bd69cf449d8593e796a24c21ab2dc37359356a0138c1eb8284bb65896979cefb4eb027bae5d5352be33c10373450d625505179a0fa73429931657bf038c509cdab28a6146f326b79a54c0c562ab955926b29297631efaa03ba17e54d14c8cc219da4c875ae4d075b45c2de1c957d87a078d92aaa3092b9402c4c90ad276ba134f48505695cb68b51a1551a2428837a6e1ab7a161c085b4099b5585514a13494925dd5b09cc218e6a151ed0c19940e5e673387288b48e9194b0e1e2a424bd06d83244d1d6b2b9794cc92830ee26a0905b6e39453282334b0e8239cc7f426b9d90e21090ed52ba9975aed1034e877604e43d2ae547e077a4bb8ed29d90a66978ea3da4068d3278f59a39207c91a8ae33825410b169f927c20c4f91c437c8289d26b8024ea4dce0b6e8) = some []) := ⟨by decide +kernel⟩

def c53_2 : PLift (mainCheck 53 9 18
    (LRA.unpackWitnesses 32 4 61 0x2e36a9630d388c1a1ad1c81f3598c7636883f029357036988cf16479963af3f9f236fb4f168502141c6daa92084ecbe421c3a62b84d39a1d510eb883395ab9d14b489e02939a4bd230a6764353a8ac81d72dc45d973a742293460ea9bd35ea46c4ca649845e9ea471878361e3a8b79d45d67b950563565c7213924246f48e7390fb5ace252b43105919d3038d92aa822392aec5836356b232c9a14c10fc64d46c40be36a424aa9d59a5ceaf440ca5e6cd24e425bc1456485a1a8cab94ad41f914b685e4a69f350e423ed5869c76ae8509a55a1875aba6aea2b31c3d8292cac47047a3ab349e4c815471597ad15ce271279f0943907355aea481c48f5074a3f3070167c3e8ab384fe58ee1f2e7359018e0610b24be143b1148f20536199e316eb72b2ac2075e941281c861a7c1a80d89990348aaa1d0474) = some []) := ⟨by decide +kernel⟩

theorem sorted53 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 53 / 2 → Q 53 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 26 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c53_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c53_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol53 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 53 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 53 ≤ s * x i % (7 * 53) ∧ s * x i % (7 * 53) ≤ 6 * 53 :=
  solve_of_sorted 53 (by norm_num) (by norm_num) sorted53

def c73_0 : PLift (mainCheck 73 1 3
    (LRA.unpackWitnesses 31 4 65 0x103a779d59d788ceae72d1c2692ef2d7793416caccb9cdc6a7229c0cbecb2a349ffaabfcabcf368b30f3ca816b66f4025d2b2d4af79d2ec823009c96ee3f2626bd7eeab2ceb452424ccab9fb320c81c47ee6c5f4fece178fb5c3e513df09359c1eae9ca9ccf9bfdb75f7fdb33ab595dd1174b752570f42b46cfc4952be9ea845695edd524e1cd98fd19b2fb012f4ed2cb2e14dc4778a4d1159fbca52f43488a577950999ae31351d443777684fe7db7c129efe3d51d8be967ccf6289bd6c22a59de70d4d49161a8b7f9f34e9ec409d4ebc5605fee76387559eb93d6c85872a9cf09543e5894c7b7a89d506b7aab55251f4f8da4be7cf5169592c095e7bc8f66de5290a6a68fd258aeb771502baef6ca31f54e08ba36655e5de846915cc51d98bb5c622b23ec5fae50d7e1510fa4d084b0656e9095b07c2033558761aeebe5) = some []) := ⟨by decide +kernel⟩

def c73_1 : PLift (mainCheck 73 4 2
    (LRA.unpackWitnesses 31 4 60 0x4da3701ffaef5562978adcafa4bfc4f8d4357fcf08020f7317487a9a7957b9485f35568a812195962cffb660efb95447f7e05c1d196b82f6fadf5333a554a3a6184cde7c838da0ee14c24332f324133e3ecad7dd56e010593095febda7f6c961ea8592c2670dd00bc4ebc60f3ec0aba797a0e0929ef2d16097d043aa339719dcf2b53b6474cd129caf426a612758731cd3ebe50e3475e3a2afaa05fd7bab2c0e5e354cb0716bb923fa522fb21ae4c4a3e2c9b5ed2cc6a21eb8ba2f1096911d95f6b87b7dee41d4ee3b945acd1ae17ba725570fd11ee66160ad2d2d7227982f4c6a9b42af037d6ff22ece344695acc2baf2d7aeb2aab4bb48ab85a4465b68b8c1ce918f540860ba90799164b12b55dfb8bb8ecbdec0bf74ee9b236a0efd88d334fb21b9169dab331e84b) = some []) := ⟨by decide +kernel⟩

def c73_2 : PLift (mainCheck 73 6 5
    (LRA.unpackWitnesses 32 4 77 0x234abf4d072ac6f1abfd07a8c93ad46965c9c6728f66dae27c332a944ed92cf2325039391ab73e613c7250984d2e07e5492a69d9e74870b6cb7a5b893cf95e5329d0a0cb833a43f38eb4125ce20b062f159b5808c70945c2cdda197e94caace7cb39830353ac65ea1d92370a474d9a121d347ed022d1c89023f3cff691e4451734eb6bc09305bef687ad7024a82d7d690a650d96c232805c3d438783eb69b615533a6b593f82176e904f87eeed782ab41ce76de348c7ec854f081c40f01ee8d052f938892f378a77874e4544fed09d5799cb43b9ed4a79ef2709ba4b58bd982ea60cc185f41248621d2834e69f8eb1808db79b3481e71231876b6a121c8f832d22be1d257bda5a27739db30a389096762e70610b0ad699d5006db0995692656698d3db243a9f98f0e82a9d445f135971c2b3f4867b835ecfa611043bb85553f5bbc8fab62d3223a0bc64e869caa387a18fc64f2a2c2fbda037b849fa6bc80674b9a2294429f7655d84449acde48867831fff31950787c663a5e44de82da7) = some []) := ⟨by decide +kernel⟩

def c73_3 : PLift (mainCheck 73 11 5
    (LRA.unpackWitnesses 31 4 96 0x174d82d5aab253dd2aa30c74c40a6bdf4cff3e3606e5c956bc99d24886b17c35b7c52d78385bb168d1c30765c3560c2a9c215ee328ac84b135c12e157dc220babc0b679dba5d02ec1e42d0dcc8ee54c7590856c5d1263d230e7f761d16967921ac91166919cc2ad705c4d06624fa9749be78439e03d1e0cfb28f67f560c505ab327969cd9d98e50bc08312309bc58b758f2d89cb2af99849dc33d2d8fbafaab6cf810770dbe3eab1dd6c8fe012f55fb56444bbb4a05c158163f985c992c388269ea74cbcbc7979f9cf5c69dd7d80b9aadefc4d48148c5da4c88e5278e057a4d3a3a066e17c1c0ebf09c276a2bbcbbff73ba84d0abc624af78dd1d20afb6525057ace7de6f792ecca04893f4dd6c072a1afa19325a5ada987c5034e2c211958f32509e14d79f2e4848a6d3a8c770bda4e0fec962fe4eb1e396380989d5c51bce2725bbbc0758ce827ced5b97b424496d3af7b033de97890107991de045b7d331d77c0df1a9aba17b3284abf2b10a7cabf2a323c8ab933fc1c19e9ac6149c2c99a518ceafa1a6bb352f2e3d77822e40443ae2714c64a416b08e1ec899c24b9e3a8fe6395698ea0d55b79ac1dbc162075ad88c7fd7abb2e84aa85e4c6897c8585f060e225cc2ae92fb597451c0d91eea59c154ea6b35c0b52dbec098dd308b) = some []) := ⟨by decide +kernel⟩

def c73_4 : PLift (mainCheck 73 16 21
    (LRA.unpackWitnesses 33 4 44 0xfcc25ea2067b64a713573b37cdfb9065480f91238c39202b87d27cbf90b74f572a6bc41cb5cff0d31fd6eb3c7227380bb5fab07eb42a9a21f4d8699e9723f1c3cbeba7e50175364b590d2bbb57187d97e2ad2cd4d0a71589ef166bfff1f9093de199c5d64ad2d9fae91a3342457105f80f2976b7e305f2b37a3b309ef7772c784ea2cb6a599583a21dd6363b550ba0e3baac0d83db3910b863f3c3295306d2a02a4d1dbdcdfec02debe1e2b0fdb050e22cfea5531e81af2e088fa6fe93e2144cbe5d09f108e04e0623e17f6c01b5b2bb1b8faa05484a7bcc9d3ca4a12cd0) = some []) := ⟨by decide +kernel⟩

theorem sorted73 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 73 / 2 → Q 73 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 36 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c73_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c73_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol73 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 73 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 73 ≤ s * x i % (7 * 73) ∧ s * x i % (7 * 73) ≤ 6 * 73 :=
  solve_of_sorted 73 (by norm_num) (by norm_num) sorted73

def c107_0 : PLift (mainCheck 107 1 1
    [] = some []) := ⟨by decide +kernel⟩

def c107_1 : PLift (mainCheck 107 2 1
    [0x2507f166a, 0xbaf01e441c, 0xbdc80d4eb, 0x65a4bf945] = some []) := ⟨by decide +kernel⟩

def c107_2 : PLift (mainCheck 107 3 1
    [0x13ca482b35d, 0xf9ce6784a, 0x807e9c494, 0x5f13604c6, 0x295ebc10808] = some []) := ⟨by decide +kernel⟩

def c107_3 : PLift (mainCheck 107 4 1
    [0xa1c761507, 0x6cc85f5a7] = some []) := ⟨by decide +kernel⟩

def c107_4 : PLift (mainCheck 107 5 1
    [0x60d77b7e5, 0x34b8c0510fa, 0xf16cff444] = some []) := ⟨by decide +kernel⟩

def c107_5 : PLift (mainCheck 107 6 1
    [0x12b32ab31cf, 0xedf719152, 0x7f2303471, 0xd2a840362b, 0x37e78829257] = some []) := ⟨by decide +kernel⟩

def c107_6 : PLift (mainCheck 107 7 1
    [0x3322956d902, 0x1a171f4f9] = some []) := ⟨by decide +kernel⟩

def c107_7 : PLift (mainCheck 107 8 1
    [0x48374a4a95, 0x913c28220] = some []) := ⟨by decide +kernel⟩

def c107_8 : PLift (mainCheck 107 9 1
    [0x8ca4dc5667, 0x2d09b994fe2, 0x882ce64a1] = some []) := ⟨by decide +kernel⟩

def c107_9 : PLift (mainCheck 107 10 2
    [0x237d813b490] = some []) := ⟨by decide +kernel⟩

def c107_10 : PLift (mainCheck 107 12 2
    [0xdb0f2e290, 0x13196c4b0, 0x6123d57f7, 0xb690c06bd6] = some []) := ⟨by decide +kernel⟩

def c107_11 : PLift (mainCheck 107 14 2
    [0xbe7e11ac4, 0x3856824dca, 0x64d9aa17e2, 0x20d8b8a55ba] = some []) := ⟨by decide +kernel⟩

def c107_12 : PLift (mainCheck 107 16 3
    (LRA.unpackWitnesses 34 4 15 0xce5d97d3113c62ab3f28411b505433885c8035efb17824f33e81410f351eeb716f2cea2d0b47ccf62a9a15a1b72386a51f1e1a17165cd131694e5058a6b5a865751ec648a59d52ced08854de09c2) = some []) := ⟨by decide +kernel⟩

def c107_13 : PLift (mainCheck 107 19 4
    [0x483bb1a2b, 0xa8c23579f, 0xe932f9864, 0x99aecda9d, 0x496f9f275, 0x1919b858490] = some []) := ⟨by decide +kernel⟩

def c107_14 : PLift (mainCheck 107 23 7
    [0x1086e6a8d8a, 0x227bd0528, 0x373d336e867, 0x1998da07f, 0x5958b1f06, 0x678a92c63, 0x491c612e9, 0xcd41eddead] = some []) := ⟨by decide +kernel⟩

def c107_15 : PLift (mainCheck 107 30 24
    [0x7ff5c64af, 0xc753b6591b] = some []) := ⟨by decide +kernel⟩

theorem sorted107 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 107 / 2 → Q 107 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 53 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_11.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 19 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_12.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 23 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_13.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 30 with hc | hc
  · exact mainCheck_sound (by norm_num) c107_14.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c107_15.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol107 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 107 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 107 ≤ s * x i % (7 * 107) ∧ s * x i % (7 * 107) ≤ 6 * 107 :=
  solve_of_sorted 107 (by norm_num) (by norm_num) sorted107

def c47_0 : PLift (mainCheck 47 1 3
    (LRA.unpackWitnesses 31 4 64 0x628dea250b5d560a23584470a7605cc62d2d81d2c715f99219949640976f209449a4d94298d8baa93493daaa6d38170c44809337516987b818e69cf2930b152ce045654d1ea45ad4e23d68558c6a03826d91768e08ab52a2d6928b64e81622ceb4c0c8bd08895318faa9d1921a52fd6ab142ca212c1d1ae5b5d0ab87642694b4cbe5c98431124cc03425a5576ca0cf4a53463a885b1a9905245c10eb88d2906d956a31223760a5e3d03ab5aa1508d292ed2f38a8ee58388e89a1b1caeea32551e9d6729e613b1752a6fd92276cf3a218bd59171133a8b1be9929cd0cbbcd9f974c8b0596a222e73e3dd5714ebed84e5c4d3e90b3ad494f2d00c479d3b61246d209293813a8111278565449848624183321981d698b4a9156654c2d3dc4b7eca254a554bcc949b30b787b535111c9ca426162789b156c6bb5d48256344710a4) = some []) := ⟨by decide +kernel⟩

def c47_1 : PLift (mainCheck 47 4 1
    (LRA.unpackWitnesses 32 4 66 0x1356bbc62494e25383516ae3370be51cd38d5a294aed9ccbe9119a559719819d1b214a9f4aef4c7f2ed1da18e970765fb52921c0cfa13e43ce1d71d121224806b35e99c1d212528bae1d24ca3e9049845019c3e168050227aae04634cf2a4d4b451c2a2c51d05a70a1dd5e99dcc3c68107482b6217cf9380c52b2e2c72aa5a749f45c9a2854c2d71aa425c226579a3c98fbc75a7d6a4856b144124e7253c349d8fa8749930a2096a79640893858eb4da4aab8da4282d8c7a51387353c683810a2c9e90c939364833c9485e60c14fe210998f1f4405232068252128c685826d7552818a70f89310b24d4e1e96045d5c67813b0c1d2c79394c1d2af5ad912c93e1307593140332128aa68de82c247e656b2871c4868621c6a8479264135da573e12a07238ac39bdb419b5a291d58b33078b9e09ac19ab1150042cc255c20f656515a85c20ca) = some []) := ⟨by decide +kernel⟩

def c47_2 : PLift (mainCheck 47 5 2
    (LRA.unpackWitnesses 32 4 84 0xc5103c66ad88e5a75e30a5a8d02e54a5d3886c44c7cf4eb6cb1e65fae52d4658682834e16a8da24266948d9cb15faa25b6b71f32aa77893ce2bb486975918a4ac1cd8cab658e4a03e956594b9404198a2c5283192bac97928543b89994c304c1078997686890a885c2fb6734f64b182921d988118e025c84a19368a651132b5f9a730a4abcec76c076ccc1d2ba928cfae5bc922a414321739419b1971424c4162c5909072aa5ba883113cea44c5a73dba8c858545049061222419eb63130dac1c26798b8e3d0b13ca68ed2d2c4b0588e10c688ed146984c1ec260f2da5b42aca0c16b2f8d5245618d318ba31eb188ca08ec61a4d16d0aa147182a27213241ac1452984daca4445ae21a3b0834b4c248e836c94e4ad95be922ccd323a52085696ab20be974c368764e425953572e35e0dc40ad8e2ba0253f72e5ab01dd3aa9c6c24434ea04d25ad7d59e539911908544dae4acd107b36441dacfde09c7cd2e816b9a441ac69e7603130728f5219c458a8b633a976883a99ab075354d11ec42e51e23f71108e90aa90e62668daa910a871a4d8738b598715082c408e655b45489f1423da49e7) = some []) := ⟨by decide +kernel⟩

def c47_3 : PLift (mainCheck 47 7 5
    (LRA.unpackWitnesses 31 4 96 0x51209923272b17201b8b2c870cb8ebf687ba54d3a81569a1a491310b93496f9329e12910c0196b1552e96987336140e09d326970821255e24660b4891c2a28df9a25c61e41e686616a15b21570b09588e27a45b1e0cb3a09a58b7835d373d111553b56a1212a32b34f6d2b48b05d18e426bd2880537d22aa35c6a1dbd7d232c9649b8f3941d55e62a89d58eeadd2b8b13580921072d296518095ddbb6de4ec98e5b184476d65352584da4ed690611495191d52e5855269598599631e96d5a4a810eb95162373f0af0db412204ea14b12369495634f045373da61311c653a1d08ad530ef068277a4ed60f292c329c4ae666525191a0d61a118c1c1c73dba6754aa7492dcc272256c688b13a4e0302491a3c2319883e1b0190f07b3150fdb5ed4f61c5d53716a4a1466de5a45c46878c512826a2e55cb9a52692c94443950cc80265b09e260a84232f810651a8a40e4475c92c16251b88496059e188fb6b28aaba7dd7056a44c6891c57109f346a0e849c3ee50a6134ec083c0a595b43a174a086a562d58947682b0ecf96c9d5393d185510f344ad2e124ce9d0300adcf15920d48938152c8594909e0cc95ba39ca512690aabe6242e4e95874ae2369c914f13a0bd637719b02223685cb619004dac21ae8d12ac472ed0ca4e960b820e931917eaa04a) = some []) := ⟨by decide +kernel⟩

def c47_4 : PLift (mainCheck 47 12 12
    [0x4e9942221, 0x3666ce047, 0x621287a64, 0x1ed58a744, 0xb9f45670b, 0x5cd0df096, 0x464388643, 0x8228ec265] = some []) := ⟨by decide +kernel⟩

theorem sorted47 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 47 / 2 → Q 47 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 23 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c47_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c47_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol47 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 47 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 47 ≤ s * x i % (7 * 47) ∧ s * x i % (7 * 47) ≤ 6 * 47 :=
  solve_of_sorted 47 (by norm_num) (by norm_num) sorted47

def c67_0 : PLift (mainCheck 67 1 4
    (LRA.unpackWitnesses 32 4 93 0x1ccb2a6a61a9eede2169f3def7180f3536d6e113a5fc93c99f51065d2ca505d6849d2604970d86a6d6ea75df3e52b7b61d4b5cfb7a0c7a57d5b7149882752d11ad5c74ba078649521b0fd83b7e5c1305a22dab9f3122f08c3d9792628249913291df4a96a1f290b3e09dd6293e78efc6c3716d78a40913ee1d279504cca375397d2f16df4f6ea558307ebfaba5109c456ffa60fd616379a2be7a105c64ec2e63e5e762d933f84e5a92c3e89db66bd339a7fdf268913f507eb5dcc6a3d0b75129d0b7839e13b0e61de434b61fed0a8af1603a66530895689b13c3b155b992a9c98bbc2a3e4b58a549564f9d68bcc72177acd335ccc5cf895e6bbbc7c11d0b6e02517fccb899627bc3f332ba6eb83b0cf2652b7aef504747e2550b25f5a98d205ea59b161490b893e964ffdcd136d1fb5f81d6c6d4633fa69ca25cd47127fef0c72fa1503a149b3c9f4c6d9694ece4dd5ff2c2b3b816048cafab4ee782d46cf6849da4270c7670bcd5790cfc5de3584528c39b09a284fa8cbca7c0beab0989eb74d9fcc939f387504e6a8f8c339ed567270259e360f8149bfe5ca4a9628c20ce45f5d8703be019e905a57e70fd02db59519771fe28144c8745a898dd511a49463508155251077cd93a4e7e142663) = some []) := ⟨by decide +kernel⟩

def c67_1 : PLift (mainCheck 67 5 1
    (LRA.unpackWitnesses 31 4 64 0x35974b5b868ce3c74ba639faf8207b3d0059d6bd273ff5292b13363c852ba612424bffb43ef659a93abd029eaebd27e3c92f913dcb2c83fa6dd3d79cc2dda7e5daeb104f48e6b9595e1b8f12ab59dd440b3e93c6ae162139f946e703bd747bfe4e159d89023ba885c934f70f5056aa6494b60462fe749358449967c27195c7595da8c954226330d3aeb1ccfdd7ada5d2687e4e63904220965e775f24b36178347c5df2f57aaf54b36c042a09cd88b6226b5e0a936c1d7ca436902de1037dfe7b0ec2f0c938a42954656b6e3eff797108bbf46973ec485d2a45add7fca7e53f84132a3eae255d5c422d1a0d5c1c315f0e9fa335d496bd2e43f0c1c530b750848eb32a11163b4644942d12d5084a2ede1973f67dc6086de9e7f39b178afb99bc0582e822d8f714f31d972f35b8e764f325cb6bcd806856c37585544) = some []) := ⟨by decide +kernel⟩

def c67_2 : PLift (mainCheck 67 6 4
    (LRA.unpackWitnesses 31 4 86 0x13c68426313d5f1a5f3164fce1f5f3e025a252458af9384165b8a07091a584f692d2a98abd5b9b3a5ce23d433a2e1645ede52f6349b273488d50ec3a5d210d47069cbc1de01122b1ac261249e5f2e5c4cf65972f25f90681e1e5ac17ef3c936fde95be39a4eb64889479251302d1ce0a897222ce28cc99668c67c468c92d79ca042c2b4d0a940ec62dfd5ddc8c770b9ca6beba338ffb1cb67c4d62293c913d1b4575ae306d497a328b79bbfbddc1b0ee492acd46eb1c9ae84370fd01ee950aeac702f5071f21d914cb78e4cfad52b3e1ff00d75beaba20a66e988db4aa1903f9857862a1e3a2639c815694a596c74d55c20d035375c07ff3066fd505ea4601ad343912c74e18254b7496d9a136ad23fbb9b3613d0d667974e80da73791622c2a1acd67a7b9ed5250e673218ce9eb3e224a35ec153692bea616e930e3567b52548896f00bbf1e6c735de6d069ba9da4dc9149fb77107607bfd97a7d9db28ac3b12ff615cf4e7ad09e13512a21b738516067d3e5bd6f30799c416462faad09627dd1593d7ebecccc9d70f785cd657722e50f03ed35c0f8693179aae01e3b7ba6cf05e24c37348b9953ee063da) = some []) := ⟨by decide +kernel⟩

def c67_3 : PLift (mainCheck 67 10 6
    (LRA.unpackWitnesses 31 4 100 0x784625db87483ca38ceb482dfaba2bc9595b971d1925762249227195fcb6f91b28034d6883a52a857861b32d216ef3fd5f824dc746d99ac5c283d2b2f5f686d9da579c3994b235745f1288697b645aba918f0cedc8b5576ba19eb1236ae370b60c9b659cb0dcf070d96ab986c28445ab30ab7fa5cce901a2959f33200b95d0b5ad771d110bbca490a5b846e8b163e58536bb19f4b884b9f9650928b4d6ceb809c50bb40cc7b9bd8502eb1cbc363976aa8c9ac015f4518461a9b370c46793c87938633e9cce5bef89e5aaf0541f4158817532636e2213aa4ca2b33d6e5b59aae13a8d182a219e387fba45a024aeb1a93904cdb813f184c6c23eaebf6aa1cc12b7902ba9089f474befeb85941d312216604a4b0d98fe90d21dc8f29d3691a4a955f61ddcabba8be0210b4fddcb1320ac9fe54f52cefc124b7d2383fa4c7f45fe94d875f5cf4bc36be9b58304bad3d3c6e9093b5015185c5eaee54c245ed3f056c69a60e3247abd20354dc1c98e4f73eaec093a5827e0f28f56539c9174c8460cdc1c92c290eff29e577c20ae8e0bd6b2f39dcbc2ce270893891cc14fd67b9798573a860cd4b897347f5820b73a09f838b1819a3b3d3b482bb3c261a96e2bd2c1d7ff93334ceeb688ea7c265390b920572992056076a6c87179db70545264c0bf02c79bee9ac052712e33105dbada943db1) = some []) := ⟨by decide +kernel⟩

def c67_4 : PLift (mainCheck 67 16 18
    (LRA.unpackWitnesses 31 4 23 0x198c110399fc42d6e5e71f173db035d5492c09c32861758f5cb27ee82ef73710595b797936d5e1eb4039852acc72f7ca78ceb70f586a4a0bd1d0c85dc8e0b788e005caf1c16e7dc7560384180c7c259cc336dc35994fb2c2e10ad240b92bf751825f2efad81734eea3b8e91a4d63458354) = some []) := ⟨by decide +kernel⟩

theorem sorted67 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 67 / 2 → Q 67 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 33 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c67_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c67_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol67 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 67 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 67 ≤ s * x i % (7 * 67) ∧ s * x i % (7 * 67) ≤ 6 * 67 :=
  solve_of_sorted 67 (by norm_num) (by norm_num) sorted67

def c79_0 : PLift (mainCheck 79 1 3
    (LRA.unpackWitnesses 33 4 39 0x14e319a40f14c4a6c795029c02f3a0e55258ee3b0be1d263a854e9d34e78fe30acf8c1e0cf9c288f62fb1213634ea2f9d4e01e5aa8e34c3cdc4a19407e5d4cc85165370cfea3ac2312954a072a14e1ce583eeef91937ee54043e937ec4c06b2687cde8f590f24e58f45545f27711b83c51740cee4a72562f6e05afa03d14a4e6e25e7c9bc490844f53e4e3de65f52d93b01cef1b86e3d049f31ffd2e65659e844b88661e1530697d9c0656a10edd3f987ecc70b34e478ce1ebe1b43033b0c1bb7503) = some []) := ⟨by decide +kernel⟩

def c79_1 : PLift (mainCheck 79 4 2
    (LRA.unpackWitnesses 32 4 72 0x1a587ef6f4e4b567c9c53a81a2b9893b99097692e785499ce4e5e234960aa846d7251260ac91c5931d72d6609f04cd2beda6874a0c7c26d62e0b7325f5d2a8bf25e66c911426c3e392c8266ce2c281272988b9d825bfe6823a5d342a3dc895c53544794d11125eb895a06c76f5692523c1c1915621d312cc24f18900ae26790b36bc77e1b24aa30499b54131ca0585893392d6ee2ae4e93c4f5eef0899c860bbc69880aab87967a126d1f27c5d2c9f83beeb74e34b0df077ed2c19d6d65cb5a0fcbb99ec9febecf3dcf7b851a74657636b69c686e453176bb6e2e8670fc1b403ed3a35c5286a2b7c64492c3216414f8ad3dd6b4e574aebc54bf8cc4dd34d557845e24cc74c0ba4aed4923ec93fac352d25232fedafb925ac566049e8558723124c9afd6be5afa6139469986f0f2494302ceea43d300ef1964b83f2cd194e5abc6264b899616548a2e561e72f282ca837274b48a99c214fcf0c55594ca0eb314d42aff1112331da) = some []) := ⟨by decide +kernel⟩

def c79_2 : PLift (mainCheck 79 6 4
    (LRA.unpackWitnesses 32 4 52 0x9b1bb23ab4da107743149d4e2a2f44cd2979f90c6bc4231068dac4833a2debe8b0a4e193c35c421cbdad9b35191c7ada1d3328e23efc55f9fb59d1087a46137e8cfa79b6e17ca5ace221f314d74df3e1a7bc4aa0b6970753e6ac1f52a2149dd02938f364c1ee8a8ee3c5eae30d2fcedfcbebed5344216aa64330bc4a55aa39c29afedc0b2f1bc49552577cc3ca31c4238143c9ec68326934f974814d04c759af2d54b9ec79ae0bb856c752522af63c069dcb7a2a0da5c2fbd03da58683f09727c091732927a44c14f05dec511a85a59174560f693c091d52c125d89c3c8b71928089d4651c4634eba40d150bd7e1efe392554e2fbf11aefbd69f8e781e37f74c93b43bcc1f99) = some []) := ⟨by decide +kernel⟩

def c79_3 : PLift (mainCheck 79 10 8
    (LRA.unpackWitnesses 31 4 89 0x44e02fbaf2c213badfb2e2dcad65c837fe556aa94dddcae9f88b4a510783249e694085aaba09cdbb21d6c1f2678ff3b0f4f0c3f64908c5e422fe52a5ea5e29321efd0b64655d513d6f285a3525fcf95c0b3acfe4f51a2813a57126734bc9753cbf86f5cb48cfdaed8be92c6d13ebfc82c6ced3238736a4564275545eba70e96809c3fa82743d97290be1da7b68abe7828d3b6f901857728761c7a832489e7aac89e1adc2887d0ccfe60f0e2d4eaf35c6c9089f3e21a7aebec0fc8c98ba87ed79a31dfe6ad23222fd11e44f74da772e20a90dc784612d0269855c5832c5c254fd1d42f1416740db0a9e242f9199f3ae6a472229fcfe3140cccc779883e6f2318435f0f2d3f90b6f8e8fd933653c9b6e647d8549d37f23670e586c931f75bc2158ff7b8be254f065b8b5f5b2bb1a25c953920c1fb1aebc0f2a74934ff958acbbe6cac506a5e4313b73c497c74478896f67d0c43c441f6f82d5e150ad67b4b26ac252ab56d37b8265b4fb7e8306280237171741413b2ea5f57e4f8a7362ef62fab2e5fc0e08b12ee2d3a2f6b6c360a9e04deb6adbaa4f6367e4e98b991673a909b8c445eff50ce2c9957c2b6e3a3c4060e5cd6e3993dbb3ccc3e6d9ea9) = some []) := ⟨by decide +kernel⟩

def c79_4 : PLift (mainCheck 79 18 22
    (LRA.unpackWitnesses 32 4 20 0x1b2e9a2cc4f623c46c115ae7a0651514a0d4490744df9762a123885637b3767191d3413cf0638f072da24a55c341d3405e7258a8ac027a553e7f3e0ac9a89872a0b1cccd63757e0cda5a341839e4f5bd77c9301d16f9abf1bdba6b5c59eab7bab456d3ab2d927c2) = some []) := ⟨by decide +kernel⟩

theorem sorted79 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 79 / 2 → Q 79 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 39 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c79_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c79_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol79 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 79 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 79 ≤ s * x i % (7 * 79) ∧ s * x i % (7 * 79) ≤ 6 * 79 :=
  solve_of_sorted 79 (by norm_num) (by norm_num) sorted79

def c103_0 : PLift (mainCheck 103 1 1
    [] = some []) := ⟨by decide +kernel⟩

def c103_1 : PLift (mainCheck 103 2 1
    [0xb6c70e790, 0x1dff54dea47, 0x2da813b69, 0x7dbbd1156, 0xaa454afee, 0x80ba3a658] = some []) := ⟨by decide +kernel⟩

def c103_2 : PLift (mainCheck 103 3 1
    (LRA.unpackWitnesses 34 3 13 0x10872fbd88d523e2aca5c4a759422ba6161e141660a7074cb680ebe5a168e49e86f3ac182771caaba7481111cb105460f0c9592785954cec9409631bfa9ae7) = some []) := ⟨by decide +kernel⟩

def c103_3 : PLift (mainCheck 103 4 1
    (LRA.unpackWitnesses 33 2 9 0x7152134a0fc84a193b6ebd2a141b52bd82cef7a43b551239d56e9e13310e85fef82ab46651e710fa8cc3) = some []) := ⟨by decide +kernel⟩

def c103_4 : PLift (mainCheck 103 5 1
    (LRA.unpackWitnesses 32 3 14 0xdc2f13568ea6351c9766a743929277e9b5a0fb2b6197c63e724f33e889cb4b1bde971b341f6723fc3466766f37aaf8cba71e8250659fa0e322cf9e5f5638ee2b727d907) = some []) := ⟨by decide +kernel⟩

def c103_5 : PLift (mainCheck 103 6 1
    [0x6a11f1986d, 0x1e5a05f4144, 0x989f0f731, 0xf666c5427, 0x6eb804878, 0x6c7151e1c, 0x7af1fad14, 0xb47e125e7] = some []) := ⟨by decide +kernel⟩

def c103_6 : PLift (mainCheck 103 7 1
    [0x65870a62] = some []) := ⟨by decide +kernel⟩

def c103_7 : PLift (mainCheck 103 8 2
    [0xda82837d8, 0x9ad1f27de, 0x822181ed8, 0x129f605e8, 0x420c77d49, 0x47dfc6cd2, 0x7b5fd3c4a] = some []) := ⟨by decide +kernel⟩

def c103_8 : PLift (mainCheck 103 10 2
    [0x882e7acde, 0x9acaea207, 0x3119bede25f, 0x2498b85a837, 0x6da397b68, 0x918642ba0, 0xd16acd75e, 0x1d0f576d6] = some []) := ⟨by decide +kernel⟩

def c103_9 : PLift (mainCheck 103 12 2
    [0xdefc84a827, 0xa4159dc14, 0xb8d1e3815, 0x5d47a444d, 0x786bee7f4] = some []) := ⟨by decide +kernel⟩

def c103_10 : PLift (mainCheck 103 14 3
    (LRA.unpackWitnesses 31 4 18 0x1ea0ef1db245e8da15ba6ad4ee016682d0e1c2c88e2645ac6daec786ddc54f79389f93829f3946039eb8a50787a399b6caf73e9492d4c839ad4eeb9f82aebe85e78874586c583d2a9c6ba419e9d0eead33d27fd643eda5b457c4424) = some []) := ⟨by decide +kernel⟩

def c103_11 : PLift (mainCheck 103 17 4
    (LRA.unpackWitnesses 31 4 15 0x74b0ae9de70671f0422b3d7882d11c735de05a4c7e525162b98b5912de8980f7074024cdd197493b94023fd5ce1cf2dca6d7c8e93bd884417de11f24fb84721d358813a148ce389a58d43) = some []) := ⟨by decide +kernel⟩

def c103_12 : PLift (mainCheck 103 21 7
    (LRA.unpackWitnesses 31 4 14 0x1216d23a9ab5397fe769266b346b156faad9e83567e0d89a45753bf6708766b07980b48033bfb246ebd68ea2d9456999d4fb01d080e9ee67e74761d784bc11a9d76d35651307b) = some []) := ⟨by decide +kernel⟩

def c103_13 : PLift (mainCheck 103 28 24
    [0xe5f3733d3, 0x3e1cae21889] = some []) := ⟨by decide +kernel⟩

theorem sorted103 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 103 / 2 → Q 103 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 51 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 17 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 21 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_11.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 28 with hc | hc
  · exact mainCheck_sound (by norm_num) c103_12.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c103_13.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol103 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 103 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 103 ≤ s * x i % (7 * 103) ∧ s * x i % (7 * 103) ≤ 6 * 103 :=
  solve_of_sorted 103 (by norm_num) (by norm_num) sorted103

def c13_0 : PLift (mainCheck 13 1 6
    [0x20b04a1c9] = some []) := ⟨by decide +kernel⟩

theorem sorted13 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 13 / 2 → Q 13 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 6 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c13_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol13 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 13 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 13 ≤ s * x i % (7 * 13) ∧ s * x i % (7 * 13) ≤ 6 * 13 :=
  solve_of_sorted 13 (by norm_num) (by norm_num) sorted13

def c31_0 : PLift (mainCheck 31 1 2
    (LRA.unpackWitnesses 25 5 85 0x39e290594c87482cc2adb2a83c348e65391cd0954155c3d411631d3452644415d11514e3c68654458f4d8768c9a813443f691c402aab5901411cf614774c4558f10b14c268121c1d459f6b100b0e260e68a4828bb2718a92aa302aa2127c30db229c5aa1c6163de51f630242c3a60e2a28edaa048e5229870d168140b2c426194b22baaac40e6388d2965dc45336d53de2551645598108869cbaa5bc9e2ef0cd2cab06282a22bc2c738c025af0969441b613044d1032d5b1ce5946958aae71ada68e302187a50c7521d42817e1444143111328d14145c459119e36115992d7695e4da5496d08692e20aa69f1c23466c97c48850264c74a631a0b0bbe8b5d81904f0f34c2026a174dd59570e874c5389184764825355b0a10f30db24a70dbaa18d2a22acb96c890b41b15760c7e8842c3baa3e2b34eb06090a2ed0ee1ea853cc1cb45b750769231e84520d45c299e88642c6261a19d1cb4c12d38c989b45a6046530396ab433af84c975c3da7c1669d1185518b9ae347095a10636522e4310f2da44fc1415143458a11ab0e9f1c604a0aaab6d2c71aa847324a06e61911251363de55375517505135958aa24b8827444d42904da5d4181e3aed3a196f) = some []) := ⟨by decide +kernel⟩

def c31_1 : PLift (mainCheck 31 3 1
    (LRA.unpackWitnesses 28 4 79 0x201344b832bbac9461e134977091cf79240961912ab008ce947de1075129c7d32db0f1cf675a1873df08909b2f3bb24140d961f3a3b67944dd4f2c444679a2100cb4d3a08e7b246d5a1c87060b64f06320c3e8c82c1385649661019b7e93273c82b774d01d6445de2921983dbc60d46926a0ed0819e76d9a6060d77762d11d6212836d63116b3cc2283416e1641d4467a32ba20a0eec1d2861cb1773ad2e69cb629008c71eb0bb2094b65de0901de870d611a6d384b0320becba689eb27b4ca2b02d73d271104bdb9c12c9a0f161b18f709d8641e68d4eae8b2aa696d980425d07d948ac99ef517025563ef6a9061a88db959148221e472a3367bf1a7aacba0e70868232ed034971943aee4b45841b3b8482a3266d4c209328ab59c696c3255422eaac2866406a1878ad84d5150746da7a8b3a1aecf34614a3b7035ca7429ceac78835e84382196782cdb28b4fa5d944b75e3279090a75c153042597e41d24b495cb0650eeaefa2117494d8d8a2050d44aa974424896915b74f19aca083346232c12eca2abe0643449edaa2212ed375024864e7) = some []) := ⟨by decide +kernel⟩

def c31_2 : PLift (mainCheck 31 4 2
    (LRA.unpackWitnesses 31 4 91 0x38505518f2e6d06d814e389213051e9979b51015326a14f34ec714c1283c34d0561741d4bb480c3969a24c292717a8b02c94c16b870aea064fb0526702bce6cd3907898859208e3ce226bab30544066055c93aa029cb8212d5b479cb3633c2cc79a44a2f163364262e1ac894f4da3c81c625b967574953c12051c494f08b8c734c6e9851724e06aab98e1cb249c6472967ab86d26b82595d67984529ec980b85298ab8611d0f54c59e0eaef209127075218250e21ba8e68a40961f20daa4a67454404e3c652a9340b68d6e70640574a3a1c331e48f2228c344a50c1204367e59a41c2193049a1c655ba9188083149060cd4021e367a6c9c6a64e40a10c4d2ac82498a5709628f2dc8a2e8887ac939b64a3186a20c9a62e9724e31e552903125023892e8c2a09660441ad1e2011c5ae794db1497933cd946a68c64b6026ca4d8c61a41c555b31819a35a4316408c271a5b2818dcc8124660449841a06ac3d68aa84bb23cdd151265e4b64325249b72e902996e4cce6ca61676a0c88712aa7a2224d324cc2cd9cc827190ca5c5089e89032c59e15504898d164cd55993170b2136425499c649569e1f34910521c992e3028b490f36d22b1c5e1095c616bc4a2b9ad8b5245454119245215707191fa32892e1e9561c10d54c4) = some []) := ⟨by decide +kernel⟩

def c31_3 : PLift (mainCheck 31 6 10
    (LRA.unpackWitnesses 26 5 75 0x1904e2963d3b1d63d90557c0361e48a4ca9ec2e2b8c99a7122201bea3368bc4a62e68ea387c1e0aa9accbf79949514f664d2c470f69f0f265a02b04d33a51eb307d61a05374676346a0ea8abb453cc92ba724390b027b0cbb0702ebf9324120505416164d77d74e79050c6f3a2a6abc88ba920b2a9eb432e0b098081a4b948bec194f0c4272e087a4c2664b870ca9efda6d02a1a9c882b8c2c13eedb0b148a68909440c45d430459e153e430696ca301b222a7260d30210cacfb0adbca1c9b1d03571067549e1075d36d9c0b06b433ac635b41346a04b0d8c13b306a8d827b21275e606764a79b4ce4f3906da24fada8f0a323a4cb6abc7c0898c902abf8565e116466811d448f420eb24ca2a59c43c90cfc12d0288899540c241e39019858a7c1a031a61b156035de59dc7ba4a66a28838cac126bd7c5946ac890f85326a259e4bb4e948a6409661c4270ef046a87d59c51d18f7729e24b0d36da6f241228c5aa72c61e0ce69e38c24de5d54944167c0d0894464f9a6107048b20f1c349e7785198587a87a4c186) = some []) := ⟨by decide +kernel⟩

theorem sorted31 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 31 / 2 → Q 31 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 15 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c31_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c31_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol31 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 31 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 31 ≤ s * x i % (7 * 31) ∧ s * x i % (7 * 31) ≤ 6 * 31 :=
  solve_of_sorted 31 (by norm_num) (by norm_num) sorted31

def c59_0 : PLift (mainCheck 59 1 3
    (LRA.unpackWitnesses 33 4 61 0xc516dc7773a5cc3cb698445538be981e500cb3ba2a81175c206540348cb0e4de4ce6e94e592fbd89d71b48a78368bfb42b97094edb4b9eed1315b51d2f1498b71f66cbb84a3531a14f24b693c17181b3e9c4c0d489185b3638540da3661a7238535c4c7a32bcf73670ab2c0d1208c3d1070aa599ccb7620abc550e8bcf36d57cc1a19b7549b8e13e1a2d1ac43a4a8c622c3cc03a29b8518e1d5d38bb0a90f381a3124149e4cd109f869b9dd33888454234e45227a1acb8d321b3ae937b52c729df43498f3564884412e34dfc32752cf08d38a375a097414b6473bbd1da544dd119d06768ce22b1591b8805032265361dcf76f4cc309d23042cae36242d0165ad4c4a71c72aad6e71c0e603c93289c2365953ac98876e9393012c4a83db19e09d654b8dea5a27a7222e4c8e49cd14212) = some []) := ⟨by decide +kernel⟩

def c59_1 : PLift (mainCheck 59 4 1
    (LRA.unpackWitnesses 32 4 64 0xf1567ae171b321aeda8d3e9ac593ca0b58c834733a907493ea45356a45aa4cd27488e57d93b52d51a2349e53c210e7119d4a70696928054a4f33964095e0ae89c313da8ea1ccd8e019d898e1e533a82d1821c7b36ab59d0f4b1b9c491d496282b25a98264a5cfd5a78de12a8e903c6c4ce64f44b0d6a6d4938c8ca27d1c3f44654468da98d2d3924c28d52a23b745d66684e70c60d4c7a4553ac669b08d172c11ba256d2c90a376b5b96b13f8c3426884841302477f2b26d248ad96f0ca448ac40b843552eee25960d57c54951e540266b19ca9eef5a912d4d5f916752f4bf0a4c54aa7643a4892a4eb4b1c95eb98a5ce74b13d34e60b4da9d248904c5a42a98788726782dd0a03b1d119c2a4c3c2248c27a990e2f48ea4d779c41f129b73b83b36ea438c7f0da552c14adbbcea92577bd0a1a381509ab2326ac0e6c5c5daa) = some []) := ⟨by decide +kernel⟩

def c59_2 : PLift (mainCheck 59 5 1
    (LRA.unpackWitnesses 33 4 58 0x11eaa3ac9c760aaec9a08cec8ad78386e9c66fa39cd1a19896e732ae58624f3b650e880f903c42e6954e8c0d379eae8b52579c899421d99d41a4b4339daf3ed4a41f5b3059e128ec4d09783e4e2dd9b13c69dee41f3cba642f845168422bc0a849e70124f64552f5acf6b959b0f945e81dbb6a3f0dbb748a9ee898f1b31d250ae7212ac0286e487cad3b85010ccf0889a7dc5e14de0b8a706479383b4beb0c531aa088de79a6ba85b67a4d570c6ca6402a5bc0f9b36cd724e383aa8c5b05afacf0480e1e82255c2c1136c2023b34a2566656d259a2e8f4a346ec23eaafd25acaac8733241868932d286dcb9bdca25985b2a943064655250315b6c624c823052a6ab948691edde3934838c846cc9561073929c3006c3c5e321a368ca2571b5d1ab9) = some []) := ⟨by decide +kernel⟩

def c59_3 : PLift (mainCheck 59 6 2
    (LRA.unpackWitnesses 32 4 91 0x199a3ddf5ceadd82e44eeaf50486dda7772a0e060e2d8462f11d9caae198394b7e7a794b51094ba04f2d9dd78872fa6e90d959cd1ea2256770f3f515d8e6fc0f276d6f27f83de71dcfbc795a44e9e0fe320690a1cd1cb694b3c50b7ac234aba43c240abdee2d67d29947abb82f04c497a9d5859ae73366ab838e525342cb89f07339cc12228a9f083dc6f89df3baa75a3da7a4dc504d1072534876c6975758945cc21ec109e9b7a6b94b76983b675204e58c8912e7337a0ad24d6f6dd39cb55aae933fb3b2ced8716cfd931093b0b1ab44e373ce116e939a29d8f4a92c639b6aa99a4af3a81b4cae39b08d6f05c407c1a38a02cf42deccf41dd3d23b36251166b248a54fec9a4b26d5947447a405e1c75a3e3d8a12d86cd2a93c9ed24d07916373a89cf0948ce7c19b5aa4e2c2adeda64fcd847139493829a44adfb8acd8773d4d8c68f0fc0f0ac9dd5b80f0b25b24684843894aaae8ca84d525a830939c994136ca35e2d53fb4cdcba9e8ca88ec62451a613e424b0ba31cda60b18d40f7a63970abaf2dcf7b042f4c5faed6867ab038d586ad2f057e6d59348a5bcbb53da9d13079c843f347124c74b1095276d4fc6a862296ae1e3c5a91572db8be474989ca3e167ca157a) = some []) := ⟨by decide +kernel⟩

def c59_4 : PLift (mainCheck 59 8 4
    (LRA.unpackWitnesses 32 4 99 0x93311b72d4a2c5f780e4846641a8e482979c1d548e5d243514bcecda4c14adccbab994c11a9d53cbcd9276cd2f375833df71556a41c09a5b1a927be5bcd98ff21c9c09b8969439698af291910d414a7552fc02b32389c5577d9cce49d511c1a78d539e134a6f804ac83d303c199319baebf9c17247205095350ee4b60abb9ff8bb6c193e761c3300db46869e43a90f813ccb94dec410d3adc208b8c73e43492e28f8ead7a09d24d09c44aecae225c5888a799a05c6121e9dac912cebb4655426a5d9a54832d998d24427458cb5be8e2b43c34ad210680ef25340ccf56fe5306d27a989652b485723cb6e4d1e6740653c70494c21db5c499a48129be9c45234e369509c8ee0ce0cf465dc9ce61ed31a3a8d60607ca6505c4b25319233d31121e282a2b2ce147643248c0a554c8ba604a92a1e5db1f1b63c947f0b687604960ebd29a6ccb566b4cdfb504d21ceabd3562e258ba1b9d7a5bc08ea392402be5e5bb15558b68a14e3b765ab552164b666e2d1131878e7aba5655f496cdb57b9a4d725f5ec9877242465131308a89b49091e7420eca0d709ce6de73930cc20aa7b4e97c2e8ecb6e42fcd3756d6033532df59e599eae628e59374c7f7825b8a0ad50cec526c572f5309acac3438e54bb4a8454074a56097019c5aad4884aba553c6e4b242dc9a271a60a88709494e0a79a9c845ba64ba9) = some []) := ⟨by decide +kernel⟩

def c59_5 : PLift (mainCheck 59 12 18
    (LRA.unpackWitnesses 31 4 59 0x17b15dc588b3d232c4a33fb20908a64883929bae902d4d7976aaeaddca5a089c954e7792856936f3b784bbe639304f55046ce4a60a2e55d0b784cd44a5c04aa4714921e4c6328b9358dc272e9475688ec99827992549a34140e6d37ca406c4d76f156e1c25d25b4c02ad0030bac8dc13c614dacd631ee622cc99bcdbed2d2ce97606baadd20aca23e4ef94370e9c8558445265f846b92b55a260056d729c0d8258f0cdaf44df51ad3aa9f754d53b12ad9e993abcf43ca7dd53f88df51a4932be66cd9e6d6ecdeb2dd286c2114962d697f35aacbf50db1575b69905c4eec142fb696be7d6483bdce6f24b62788e32e40301b6a3d73aa9a37e245e4eb01b985f609237869b6afa4eccb68c0e9642fe903b9896b506176aed743378c71f22a16273eff2b990c0d6a) = some []) := ⟨by decide +kernel⟩

theorem sorted59 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 59 / 2 → Q 59 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 29 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c59_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c59_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol59 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 59 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 59 ≤ s * x i % (7 * 59) ∧ s * x i % (7 * 59) ≤ 6 * 59 :=
  solve_of_sorted 59 (by norm_num) (by norm_num) sorted59

def c89_0 : PLift (mainCheck 89 1 2
    [0x39ac59d0c, 0x1ee70e997, 0xc7fd4f1d6, 0x48e611fc1, 0xb4f476ecb, 0x6b736f2d5] = some []) := ⟨by decide +kernel⟩

def c89_1 : PLift (mainCheck 89 3 2
    (LRA.unpackWitnesses 33 4 13 0x42714b6e41d7b1915543b32ea75634077c52cb728ff71263736d39533b4b60da462ba7650559b18d49b3b7091589621a39408281195a638788cfe6441b91999e083) = some []) := ⟨by decide +kernel⟩

def c89_2 : PLift (mainCheck 89 5 2
    [0xeb893f387, 0x8b215cf3e, 0x131d1d02796, 0x272e3e723, 0x6786bd326, 0x1e4a31da551, 0x1584f11231b] = some []) := ⟨by decide +kernel⟩

def c89_3 : PLift (mainCheck 89 7 3
    [0x2d749d3f0a3, 0xf1e2fd9df, 0x9d6ca453d7, 0x3d544990911, 0x6cf84e297] = some []) := ⟨by decide +kernel⟩

def c89_4 : PLift (mainCheck 89 10 4
    (LRA.unpackWitnesses 31 4 19 0x57c2878682dae0571fe2c918f383c7128d7d8c13e8348c53d75279bbe413bcd953712359ea342744baefe24a2e05622f74a7d278fd0e4b08735c4f61d9b709fe893ded78808babfb53db435fa947dd062f44376a3f7aa6d5a6ba062c66d4d318b) = some []) := ⟨by decide +kernel⟩

def c89_5 : PLift (mainCheck 89 14 7
    (LRA.unpackWitnesses 34 4 24 0xb5805188f2b992f34ac2ac654bff92eb57a48ec2b867d8344bbd9690e6faf71e768582fc6293a08881219ed8ea653b94d71307af0c62944b895a58423c8db053a87e43d419bdc0e1a4d23573c2ea518c8a0aa05b91938b375a55498c253eff5e9b7fbc2c84e21e3790e8a38a3fb1b8694b637de6110b6370963a0) = some []) := ⟨by decide +kernel⟩

def c89_6 : PLift (mainCheck 89 21 24
    [0x9a5b42a3a, 0x3b03e276b, 0x38612475981, 0x38a7cd6f1] = some []) := ⟨by decide +kernel⟩

theorem sorted89 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 89 / 2 → Q 89 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 44 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 21 with hc | hc
  · exact mainCheck_sound (by norm_num) c89_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c89_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol89 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 89 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 89 ≤ s * x i % (7 * 89) ∧ s * x i % (7 * 89) ≤ 6 * 89 :=
  solve_of_sorted 89 (by norm_num) (by norm_num) sorted89

def c101_0 : PLift (mainCheck 101 1 1
    [] = some []) := ⟨by decide +kernel⟩

def c101_1 : PLift (mainCheck 101 2 1
    (LRA.unpackWitnesses 34 2 9 0x6a9a9e02dd0cde54e25a68e4951ace4099aa77b185a4db21299433633e0a9cf3f7d1e0e67e79adb34f7a) = some []) := ⟨by decide +kernel⟩

def c101_2 : PLift (mainCheck 101 3 1
    (LRA.unpackWitnesses 34 3 15 0x4c62e8d17347eb1d4deb77ad5bcc10dcdf9eccc4f58705db7ce8c699d8a97f4b0704717bc2e5b15a318ca92adc639f5ad573f11e088ff242b1a0783aad48f2fa73dfc0a71782b9bc9d) = some []) := ⟨by decide +kernel⟩

def c101_3 : PLift (mainCheck 101 4 1
    (LRA.unpackWitnesses 31 3 13 0x337dd4043ed3c9a17c1d17468b420a7db85cec55060eb17389d13d4dea770c120b70c5bab825a6705827986adfa21a4be98ad8d49f6673b5999d94b503) = some []) := ⟨by decide +kernel⟩

def c101_4 : PLift (mainCheck 101 5 1
    (LRA.unpackWitnesses 35 3 13 0xbef6a873a2369d0a5b0ddb81638f1a44ab936e6418bdd9a0c32b86e3b14690bc76c7e4b71aa5897f690dc33d41f3bc225d83be36c927912c60f188cfab6a8f76) = some []) := ⟨by decide +kernel⟩

def c101_5 : PLift (mainCheck 101 6 1
    (LRA.unpackWitnesses 33 4 12 0x3f26a45e9a110914dfdd679ed7ae41cb5926e4c6141a25847a2a01f1c6993d2c2feb8a38557847006f6c60dc039b2ef6414aa7ec70268e571f2e85e19) = some []) := ⟨by decide +kernel⟩

def c101_6 : PLift (mainCheck 101 7 2
    [0x33a5f6699, 0x3cf7ab45a8d, 0x1eff91b2e, 0x207d5ad3c, 0x1d44f96c8, 0xbad11a676] = some []) := ⟨by decide +kernel⟩

def c101_7 : PLift (mainCheck 101 9 2
    [0xa6b9fa36, 0x49bae084e, 0x9d1a24701, 0x2996d8789, 0x7e8c41d76, 0xe5765f35c] = some []) := ⟨by decide +kernel⟩

def c101_8 : PLift (mainCheck 101 11 2
    (LRA.unpackWitnesses 35 3 10 0x1e0672a2904936c1c149a77f6c19736efae82e4705ae1a9c4dd5d09b5916e8fbf43074814b3501a181609733c1de442ab1f) = some []) := ⟨by decide +kernel⟩

def c101_9 : PLift (mainCheck 101 13 3
    (LRA.unpackWitnesses 34 4 15 0xb2f28b0b031cbd3cad05356ce05017be895e301f0f124fdf37c1097e2fd2b05570dae3341515ac06449dc6e90a21c09cfe33222eb6a8e45c8531ac695b42da8d014ccdb3d5a1f613c2f142) = some []) := ⟨by decide +kernel⟩

def c101_10 : PLift (mainCheck 101 16 4
    (LRA.unpackWitnesses 34 4 18 0xf17e065842e870ff3024b4bba87da455d3e91220623be20920d33de00642f7e19b50c22cce411b8a2f718e51cb7b58add30d7f02caa97f1ca5117a105f3d87341055202f14946eda1359191bd741a79f8b370b3a980e8a7674db1) = some []) := ⟨by decide +kernel⟩

def c101_11 : PLift (mainCheck 101 20 7
    (LRA.unpackWitnesses 32 4 15 0x18bb3910549062c92c4e9ade6a0a5c9e84bdb7ce1d9444179b39cbf79fce4a4b9a017e4ed5ab04842fed61a7703cd498192f88a66cc44230a57281b60d3bdba7bc48b2ccd217821f171d942fa) = some []) := ⟨by decide +kernel⟩

def c101_12 : PLift (mainCheck 101 27 24
    [] = some []) := ⟨by decide +kernel⟩

theorem sorted101 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 101 / 2 → Q 101 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 50 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 13 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 27 with hc | hc
  · exact mainCheck_sound (by norm_num) c101_11.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c101_12.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol101 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 101 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 101 ≤ s * x i % (7 * 101) ∧ s * x i % (7 * 101) ≤ 6 * 101 :=
  solve_of_sorted 101 (by norm_num) (by norm_num) sorted101

def c19_0 : PLift (mainCheck 19 1 9
    (LRA.unpackWitnesses 31 4 45 0x79c09880c115f090c214121340c28810227083869266a22a420e78288a68f063242227a71018451c0838204d4c4067140891c42048e6893c8123223913a2968140853421870482e1814093ce884523cd16638c296484d20c511131344241405390a69e5929492101912c1169187140671e60254c1211a706710ce2cc18aa851a4022951c225020b4e3c10c722704438c207cb3050c23660219858a5829e4225213621c3241213128f488383aa5043a419a47728f48b40b906a2486244862cc1054a11148e2079a0c444c18f1119004a3e78848d30f391670e89a9478c08a41c052cc4844) = some []) := ⟨by decide +kernel⟩

theorem sorted19 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 19 / 2 → Q 19 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 9 := by norm_num at h5; exact h5
  exact mainCheck_sound (by norm_num) c19_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol19 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 19 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 19 ≤ s * x i % (7 * 19) ∧ s * x i % (7 * 19) ≤ 6 * 19 :=
  solve_of_sorted 19 (by norm_num) (by norm_num) sorted19

def c61_0 : PLift (mainCheck 61 1 7
    (LRA.unpackWitnesses 31 4 100 0xe9158b30a5b1e53b11d59282aac80ebc9c0d959679b178cfa78b22901a24c84ecdb1c7d7d9386b938aa327c652f4334ce6b849519190b709947d82a455a2ac0921f846a70b84328ba553b31da339398e1b4d61be80eb7e059cf13d1e8f8bd17282427776c708c962112bd01a6ceaac3c8acb53161aa4a5e121c2b5b5e3453d15cf208e9cf59ce245c04e4c8127085e197322a2d321553aa7d5dfadc21243f311b8576a936acba7585bd5747395bb63713ebc36ebb26881d70e32c12cecd9a71cd792deabb1b2c1abf9dc55106f75ae8d56d906ac49f92cd0ae1226e1c66b779b524318b52d63a131e9341640e719f5ccd90b40b66273d2a1be5c6ba5a9d595aa7687363a5cbd6c7cf9493396b4c881652a9c32ea67255aee154ccf6642a12d728e9c90a0b41572e39ab1e61cb09eb78348aa212a5e015a7d74b929a221736ec4c41a57416dbb04a747510b977acee4759772ece3ebd6b29b2739acfde2280e0b04f2fbd8e2c9e8550e3c93e92bbe5024ae9d43242c1524c3522e87cbc1782f712a76127a36d1676d263356bdaa5a47127ba4ea940d1469dfc1c0d22aded717105ea0c0ce68956b6804bd3ac37d1a42753a59e0190bbd1295f51d496f6bc54eba99c48b058e32879a1c4a683b16acfc1a42aead47c223184ee1b266c0e21c56095967706d6c526ab5a1d504e55aef9735) = some []) := ⟨by decide +kernel⟩

def c61_1 : PLift (mainCheck 61 8 23
    (LRA.unpackWitnesses 31 4 92 0x665827793dce4779125dad8bb1b0b82d81671d0f2d8a2ecc90fd1f132f34c1593e2d09d4c7da8aab590eabe2eb6e8ae4702b8ad7b8c86b073bdbf11f9c2b209a4889a0241a9eed8d7cb8557a1371824a737a1974fadf0a5cdd07e832368645af5e5aad6a99822c8cd12adacc50357766060eb26f2b9a4972f2c748e20a4bf066ce5bb6cec4315a9d5619629bc0bc708ebb349ae301c1b0f76294fb13468f69de22a5a23bd4a40f84bb5f9229413070663b6979758af98af5a1a0c18c8fab36ca033358346eede55be7b178109c2a54ae41f7c3b27e44eaa4353765a6c14a639510649ea6ac95bf54184ef73631ec91915e4c28bfad5bc6753b2df816a915294ac5582b5d0606d3d3ba898d1835badd521e229e707199a28ab6459e95cf0d5d3db5f852b0368ebb2f2bc357ce6e7a833929d34fb15cddb2aed4bd6e3b6635d59c74da7586d8460a4e5b150cc9df5df89de562ada9e2411a36852aa35d4941f6dd596d75ba74911f3697a9dada843039d5d5a4a1edb76fdb71265250519f340d20066c3191774651e583ce5b0b1e25d585872c29cb5b4303d95ed217a1492e3648394d2f9b136209497c9c6a5a1eb014dbf7382dec73651567c959439c52aa3d0a7938f14796d65a4c0954d75) = some []) := ⟨by decide +kernel⟩

theorem sorted61 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 61 / 2 → Q 61 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 30 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 8 with hc | hc
  · exact mainCheck_sound (by norm_num) c61_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c61_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol61 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 61 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 61 ≤ s * x i % (7 * 61) ∧ s * x i % (7 * 61) ≤ 6 * 61 :=
  solve_of_sorted 61 (by norm_num) (by norm_num) sorted61

def c71_0 : PLift (mainCheck 71 1 2
    (LRA.unpackWitnesses 31 4 39 0xe12c3684a9355506512a4bfd6de15e54a856745de08e41c4fb034f17ea6fa05da48ad22c9aa4a4c938dcb4179619c7a0dc9bc49785cd53a92c25a53064d8f5f50248dc0eab1e25f356e1deaf78d7ff6487a076c85b4e5963612f2c8169b7efea53cdc656d10f430edb22973c75405ed6ef9651c99670ae97185a0372d6a2bb8a9413b580e95e62cf3c9f30f5a5db8521f84ba535a120fee9d60e816431d1e7b577442254b57c74d862c5b88a9c58d9ddae2907bcaf44b4fcd64c1c3939c75) = some []) := ⟨by decide +kernel⟩

def c71_1 : PLift (mainCheck 71 3 1
    (LRA.unpackWitnesses 32 4 81 0xdfa54f1b54e3d3d4adc74e5eefd489d0f85688292297dcab96855b424ea7db847e4a3c464799944bf91b8d9449c3c77568b928cf3789e0d49c1563a2906d84748d73147647e89b67ea959af1b8fb2403737bfaa51d6235486fe15d3b1274c5c47e4385a113e254fd6ea91354a7ab058df4b748ee9e0a7d57bbd24c937f7044aa22360f112c49751ac33a71adcfe94ca6a8858e6438cc3f1352a2b24e32f3125391e2d2a6354787e7308d49974ff8cdcf3398b5c03757bea33a9fd53c761c9c0d7fbb0978cd4450f24e43976cd274d4b5faa5b19c5698152703f7185bfbdcf70896bc66506955b2e4fe85f490ddfa95ff13742c5ff6166a34e94a4cff41ec7b60ef43a84a616ca4ff0a8a93671546cf06161b59019e92781b3ba47d27d0fbaac1def79c84a3f6d239ab54963e870d470759903629e970f5f54eaea4c9d12e4779a8f24cd5907c7a4b151753cc7d8c51c8ac917583face93fe608d1c9eabca660a963a580560e265246311f881995c22658e80588717ca363a48aec3231e134d77b562c44d4b286edb49b4f2e3c44) = some []) := ⟨by decide +kernel⟩

def c71_2 : PLift (mainCheck 71 4 1
    (LRA.unpackWitnesses 31 4 110 0x2575ffbc1a446a6101c34c615b11f675bdd3a54cb2c18fe9f4b747ff77cebe5836ac5ab2eb6a3dd9dcecfd99c75eab3142d26d8f644b579bf8a8b725844caf11adfbf958a42f55d82bc878d51fdfe1ef74fad609171b58c8ee0b2a2da57d0caf9285a16fb900c0b6628495cef1f1f195c6f12e0645be9a5fb94fd62a39d2a621a717704898272b1a5931d8d4ba9d0ad5ecfd3d8088cebd765fc68ae16eb44908aa4fc241d1fadbe4f77e0adfed1dde74dfce25e88e99d84c5897ff445c21a4148c9b642c2487bd392cf3542dfcacd5e7d557ad4d4e7d842ef028d713493dca29fa5bcb4033909cebea7de3731361e51ebbc70bb8e3e89bcce7c3215fd6d3c28efa369784257b3e26215f5bd02db66ac8ee2d9a51c2554d914ccab4976e411523021cdc5deb1c5fb2fe1f9115a58c7bdc3c9e5d38c7424a9d796e1fba1d7c8ddfcee27e8b9f70b2dd11a98264f553a4360906af1573ab2c9c28bed33f6a1ecea7a36a8d28f19c7bb48a315a11de565b02ae665f8b2d4449ed89957a1ad6bbf76e4b520ea626a4f2d5f848af004c96d255e9885a74d28bdc2705fa7d57eb25bfd56da2c5e86cb5fa15ceea606e1453581fe8b6af89e1c5fce953d3eb1faabad8cb5e60c66f936b43bfc073babf8305d4b6d4403afd462656b1ee9fce193fe0a5dc4703f9dd953e75988650e5e9af9c33d743c0a4cf783daa5fd75acbcf943ba01137635b0f7ad584fdbfb85c0d73e459ef656d0f5f20736b) = some []) := ⟨by decide +kernel⟩

def c71_3 : PLift (mainCheck 71 5 1
    (LRA.unpackWitnesses 32 4 92 0x96f7994034c616a453c728c77d4f178ec457722477bd1143a41fe3d9063a82584e48ad65887d152fc818526935fdbe274d34d86e68f52f00c4ace9d9f9514ec26a7b0e528500d1954aceccbf096c13152d77df9cd1ee24aea690ca0ab825a2dc16b3a7c0defb59275fa7d3ec504482fe3e92bb02e1d09a958de84cf0c899416d3dc25dfed1365ae78ebd34521865f1c2bd031245a3853d9509b967d58fceb8a2e7fa340c0a79c1501caf8a43e988db165481594582675a7dc48d0f820d68b91310dc3ae5d26e2d45782cb0231a9249e4ebfdf14f835eb9e24a994c4a087db65494e0944217722c9bbc6563b1517e82ec726954778b9253797b896a601b6ae8ca4c59504a63fc6dcb70a7263084ba692db63e1989848e7b534950694fb7691e83fef40e103eb8d19ccaba5d9fa5b9253f8ea43b952cf626b415ccbb24b251fc0da6abb6ae2527c69a90923ae74ee2f67194fb99529aff613ac8eb9c24a5a139a8b8fd833381852af129d504d0560e5e99baf41d8b779154a52cacce605be15b45e64568b103e603c8b0e8580a61583898bd9e63dd5d2ae2dc68152e3b9292a9c46bdd0f93dcbba2cf8eeb3d88d04a4b77f3324b282fa483a31685ce4bf0f1cac82bec77e5a563) = some []) := ⟨by decide +kernel⟩

def c71_4 : PLift (mainCheck 71 6 1
    (LRA.unpackWitnesses 31 4 100 0x3ab2954ac56cc64e28eddd8dcb32504a3d3e39069798147d82902e254345aaee15f3d2d465d4186cbcc858bf81647bf07eb26c708ea4b2cfcf62fd9ae5fcbc40b2f1b4dff704baa9e56e972c03ae88ae2cb6168e2e50c130f94a4686da8c5e912f03e49649084ff0ba4e124bed2c1188be696efb62378161c653c6d577d7a6dc2567e1c0e46d7611d36971657751b751693a83e886956f80fc2ccf06adde49088a6eb298087371d4bdc0f6d8c925045468226855a49947977721122db23afa84996320f508bafef9eeecba8a68290935994089357811d6a0897d3107942544bad1d19257ff1139a4ffa22af54ede0d2d375972ed328c930fbbd5e1d72cea9652de9e47133adafd7a0d12dc34e71da4f8a7e966c59df412f938af215aed7a26ea73d88d2d6cf718907447affb14b67d3101a52ec7b9274a6d015c68b4d4146769f5a759b76a4e82caf1ed27e378ea2f2f7bcc2d474be7854380fc674e23c7174bf2787670578d49683449b54d65ab5786857085d6b989771342b1425f47090adaca281ffa64d3880cbd49bc1ab5b120dd7f5b5bbcb2708692317b552efa05cc763a218b20e84ebd2bdd65b60fd24e7419de9630617e711610fd6ae75786d65d5427d9e802eb55832653a44f266347205ec1b42ecab424cd7ec0b906146756b3a141c8c4b56b3dc6fab1cc632b3a0a) = some []) := ⟨by decide +kernel⟩

def c71_5 : PLift (mainCheck 71 7 3
    (LRA.unpackWitnesses 32 4 71 0x5ce6929a42539f609c1a6adb5e8787ed0a2f2a2b4c141f154a641c60a675867a52e69d19f4b108e0b4295bc52a32cba6f1c723b34023a82278968a382758b51d4d24e07ba538935e7124ca952e01a548b41e174f549542d70a9803d0d146fd748782d8b25dfa8df6d3f564f6805a2a09aceb431f278bbe66a73644dc94790ed7ae2e93557c05650901eb031769c7f005d58faa838c4a2b28171aa04831c0319148797016724c570937194975cce61e7dafd9df64f9dc99a99537bbf80471f2e1e84ed3f31519a8d08cbc4b9dac7e730b5918f982e8c2693c5fb1956c4a85ec0c12a4b4869b194a08f980dd1cd62bcd5fa7b7b8475456d8f0b29cfc0dc84289e7d8594dd24ddcee1c87b6ce3e3f2a269489e44ffb81495b4d670e28df4881856ddd4d3f315140b6134f57c9f65855e7826e10a368b3f6b00a3a276761609b8927cdc91e11a82663bcfd7621dfb1cccb02cd73b17129e6b4e0881720f3ce8a4af27af7) = some []) := ⟨by decide +kernel⟩

def c71_6 : PLift (mainCheck 71 10 2
    (LRA.unpackWitnesses 31 4 74 0x157f29b24cb753de3ff2b4e594d469f25711eceaeeddabea0ad57da0bc12dcfcd7edeadea7b608f2d6d4b96827f2e5e02d1d2549630a2d5828136aac3d6e65ef4f7486f97958049f87e496bff8379cb61b3c5b728c17f68165b353880c893fb904f70b941361afab577a11aad300ed03fc24c25489fcaf132347fead4f2262b64f117ad344e4c3e55ab1673e5ebfaa4423b6a1b2f31651a03ac3d4c3daa483b12bd02976bfd9f72b1af7f8e43613c239aabbc1dfc71555f43fe46a47a0d487889c5c8d16c7d12c44a999d84cc9abf6a1b9318844b7aecba3e84817e92da6c196def90d245680d9797724d8ebee424c95ed55815f14d3b90a607cd50b978ec99d8156228f80d996e14568d2249bc24f9a48e9eb0fd2966f1e0d08bd21206ea6b21c4a47528092db25e94ba9fe249361217b6e2c4f1b024a92ca0b1e25dac31b59bc5eebe93c53b725cb3c4d594ab4941d88f42ac52c139736faf41ef0d6e216b4679136893382cfaa297e2b2e7585fb) = some []) := ⟨by decide +kernel⟩

def c71_7 : PLift (mainCheck 71 12 2
    (LRA.unpackWitnesses 31 4 92 0x853e94e045fccd30236997db2a9893b80809f326a4fcccca77ef7255f1e92b11cc12fa66f8230be0d0a240ed74172fc96d382aea4a7ff9843e48aa8249172b26274cceb8cb9b03a384cea16c6e89d880df048b823c8f46526d48d852a600dbf22ead17381980ae6ea44ecdaf13057580a3aac0d4ca5a0eb823d2e084b26c12d864da64e7db61d1a0eb896bf4d06b61c847284be97e76659ec376a51cba432888756936b7a21a78e841dbc2f3c355dc748f113e35fcaf5ce0d84390bc521b29685f93d568a02ae38b786a25729093e30a401af17654f155a5a50f8d9513eba56908db164e4ae32ec25f5d5394b0ea078dc75d60079bcab96b0a6d69417d75815543bfcad565a15640d9ab2e2c4271a9b54ef0d7d07a9fa44fcdd2eef80849e9b3a828206b6eae8f51d2d02ad772a6c4c3d6482cd2bf56422c1ac45f2a7f1d6eeb852dbb28920a484a2e4532d709cc6c24fea34d07c9444bc0da6baf0732b892506a3aa90c7e757e4142dcc1a1632ac779c0328db7be6e8a8b772d954bfcb486c1d39ab863973bc2038974f116306695df978a9551e2f35b3d5593f93bdedeb50d7c64386c05c6c60b8c9ce228418c2effc9a88b495ddc7b7e5dd12441409e0d74b907e3037c41dc3) = some []) := ⟨by decide +kernel⟩

def c71_8 : PLift (mainCheck 71 14 6
    (LRA.unpackWitnesses 31 4 100 0x2feccc8435a71b9f7a51961706c1955764aeacf0d7631a5b51d682ec9e5296f18e0d23d65ff9aadd572369030a9d5e6a2b906cbc3bbb209cb1346c90053406ab8439661e917a33f30fdc5169de87adb612326351c52737fad029ae3ef414542efdcfd5b0b172bd2acfe591b04d388aeacd245d7538bb0298fb3b1902b47d1f5ce8bd47a0270cbc6c0fab24b2fdfd69c9e927b28d82fcb3ed40a7a73df429ebd663d5cc36945782ea7b80446924b8fe54d46988de44feab5daf32122beaf2d78152479f1b186db85b4a99035bf946dd4a5f150b53ba9b044f5a56bef55b9fc534af50814567db3a9c0a7cd4acfb1486c099aba9913f4ab8f6a9ab78a75497065631413dd6ecd01d73005294e3e2bc462a0ee9fc1f5e574e7e60bca4bf53486981611954b01ed7b9e0f2c9abdae141bd8bb0a825261ddb19b5008b8182bf55954679b5759c78767ac5ddbe93a0a5aa75c8205dd6fbccef310eb49e2ddc46fd92c41b30bb0b05e4505b92df91115854a66d61c336fd9812afb4be7e50bc98de11de1ba0e36adbaef803cada5c8782b4eb62f8ec55e4b1fd6a69f192589953caaef9e397291b4540a5996b3770aa84ad04c580b98312359bd3b5582954e97f5dc62e649ddc034fc1a514935f46d43521a88865c635d640aa4b9627b1790273960f098d3c16d8257a5271d9720f026206e15) = some []) := ⟨by decide +kernel⟩

def c71_9 : PLift (mainCheck 71 20 16
    (LRA.unpackWitnesses 34 4 15 0xf915953083fa0d30f68f4c5c0fab14dd161c12e9e3d30445b0b3e3948298c1d7ba0bc19e42d0bf50d4b3fe8ee258a8ff9b0c57222d5c3c347ae066b1718baa0983e3b0963fc5107b3b09a9282) = some []) := ⟨by decide +kernel⟩

theorem sorted71 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 71 / 2 → Q 71 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 35 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 12 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 20 with hc | hc
  · exact mainCheck_sound (by norm_num) c71_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c71_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol71 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 71 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 71 ≤ s * x i % (7 * 71) ∧ s * x i % (7 * 71) ≤ 6 * 71 :=
  solve_of_sorted 71 (by norm_num) (by norm_num) sorted71

def c83_0 : PLift (mainCheck 83 1 2
    [0x6642b0316, 0x55f3d0225, 0x66d69184a, 0x2b3a9bd52, 0x56f7cb379] = some []) := ⟨by decide +kernel⟩

def c83_1 : PLift (mainCheck 83 3 3
    (LRA.unpackWitnesses 32 4 16 0x6dcb9ee4138b1cc6b60b0d9cbdf22e8a8ca460c269fde605b784c506c5590925ad9379a09da63944c6da08be0fb3a14e20bcfb04830fe53827a819569c57d0989e8c49d8ba9c4425e7d18581e88264) = some []) := ⟨by decide +kernel⟩

def c83_2 : PLift (mainCheck 83 6 4
    [0x2a0fdeb64d7, 0x77d4c98a7, 0x1050407ed13, 0x74e645d7b, 0xee32a01e74, 0x6b2211c53, 0x68a633843, 0x991cc53c7] = some []) := ⟨by decide +kernel⟩

def c83_3 : PLift (mainCheck 83 10 6
    (LRA.unpackWitnesses 33 4 22 0x1307570894a9b5e265c4b9e2e227cf65f5a1e0408fd48feb101c5e642ccb1feed193451fc3f15cba395ca12f8554e98b07ba0355c3a62b0e25c4df0b423348d2187389ecdcf0a461791411f0fc5883bd8468d25ddf27d1ef9086bb783382dc8a66334d87aaea1e1633a76525c110b474cd4d8) = some []) := ⟨by decide +kernel⟩

def c83_4 : PLift (mainCheck 83 16 26
    (LRA.unpackWitnesses 31 4 15 0x1fc0918e9288e60448a96e63311f333db3d270e4e2b4670e4571fac2fd6a47ab45cd64fdba038515eefb9a90cd3ecaff78e45e8c1015375e9c3712cccebb0ace262290849db6f1ee31765a0) = some []) := ⟨by decide +kernel⟩

theorem sorted83 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 83 / 2 → Q 83 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 41 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 16 with hc | hc
  · exact mainCheck_sound (by norm_num) c83_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c83_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol83 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 83 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 83 ≤ s * x i % (7 * 83) ∧ s * x i % (7 * 83) ≤ 6 * 83 :=
  solve_of_sorted 83 (by norm_num) (by norm_num) sorted83

def c97_0 : PLift (mainCheck 97 1 1
    [] = some []) := ⟨by decide +kernel⟩

def c97_1 : PLift (mainCheck 97 2 1
    [0x69e3763b9, 0xb584672dc, 0x5888fc634] = some []) := ⟨by decide +kernel⟩

def c97_2 : PLift (mainCheck 97 3 1
    [0x6927bc1ad, 0xa9f6dc485, 0x1c33c4715a1] = some []) := ⟨by decide +kernel⟩

def c97_3 : PLift (mainCheck 97 4 1
    [0x5507cda04, 0xdda33dac4, 0x7386cbe9e] = some []) := ⟨by decide +kernel⟩

def c97_4 : PLift (mainCheck 97 5 2
    (LRA.unpackWitnesses 32 4 10 0xeb9983be026a501b61d4373c3655c341a22e2d054ef997070d9ececf97e06ae69cc6b1331f4997b0fafa6ddb610fa8deeecab8) = some []) := ⟨by decide +kernel⟩

def c97_5 : PLift (mainCheck 97 7 2
    [0xf134881dd] = some []) := ⟨by decide +kernel⟩

def c97_6 : PLift (mainCheck 97 9 2
    [0x4c98d0d9ba, 0xf4bb0eca1] = some []) := ⟨by decide +kernel⟩

def c97_7 : PLift (mainCheck 97 11 3
    [0x60c551d0a] = some []) := ⟨by decide +kernel⟩

def c97_8 : PLift (mainCheck 97 14 4
    (LRA.unpackWitnesses 31 4 10 0xb0183e3ad6af6d4ffda102bae28cdebb5e5469fc349710f0edfcbfa52d6602b1c0d48689b35f9361a85f9ef5ae408d014a61d5) = some []) := ⟨by decide +kernel⟩

def c97_9 : PLift (mainCheck 97 18 7
    [0xe44592a43, 0x71fb1e2d8, 0x7603c89be, 0x77fd3859, 0xe5f4dc0d6, 0x1bcc1516f, 0x6d5789767, 0x3cecc5960] = some []) := ⟨by decide +kernel⟩

def c97_10 : PLift (mainCheck 97 25 24
    [0x6c247333fb, 0x830418848, 0xbf965f313] = some []) := ⟨by decide +kernel⟩

theorem sorted97 : ∀ a1 a2 a3 a4 a5, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 → a4 ≤ a5 →
    a5 ≤ 97 / 2 → Q 97 [1, a1, a2, a3, a4, a5] := by
  intro a1 a2 a3 a4 a5 h1 h12 h23 h34 h45 h5
  have h5' : a5 ≤ 48 := by norm_num at h5; exact h5
  rcases Nat.lt_or_ge a1 2 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_0.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 3 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_1.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_2.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_3.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 7 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_4.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_5.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_6.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_7.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 18 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_8.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  rcases Nat.lt_or_ge a1 25 with hc | hc
  · exact mainCheck_sound (by norm_num) c97_9.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5
  exact mainCheck_sound (by norm_num) c97_10.down a1 a2 a3 a4 a5 (by omega) (by omega) h1 h12 h23 h34 h45 h5

theorem sol97 : ∀ x : Fin 6 → ℕ, (∀ i, ¬ 97 ∣ x i) →
    1 ≤ (Finset.univ.filter (fun i => 7 ∣ x i)).card →
    (Finset.univ.filter (fun i => 7 ∣ x i)).card ≤ 2 →
    ∃ s : ℕ, ∀ i, 97 ≤ s * x i % (7 * 97) ∧ s * x i % (7 * 97) ≤ 6 * 97 :=
  solve_of_sorted 97 (by norm_num) (by norm_num) sorted97

end LR7

theorem d1_proof : RB.H1 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol37, LR7.sol41, LR7.sol53, LR7.sol73, LR7.sol107]

theorem d2_proof : RB.H2 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [LR7.sol47, LR7.sol67, LR7.sol79, LR7.sol103]

theorem d3_proof : RB.H3 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol13, LR7.sol31, LR7.sol59, LR7.sol89, LR7.sol101]

theorem d4_proof : RB.H4 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [LR7.sol19, LR7.sol61, LR7.sol71, LR7.sol83, LR7.sol97]

end LRA

theorem LRA.smaller (m : ℕ) (hm : 1 ≤ m) (hm' : m < 7) :
    ∀ (u : Fin m → ℕ), (∀ i, 0 < u i) → StrictMono u →
      ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((m + 1 : ℕ) : ℝ) :=
  RA.le6 h1_proof (RB.main d1_proof d2_proof d3_proof d4_proof) m hm (by omega)

/-
# Eight lonely runners on the bounded sieved regime (`k = 7`)

The eight-runner case of the Lonely Runner Conjecture is a theorem of Rosenfeld
(arXiv:2509.14111, 2025). This file proves the bounded, sieved regime of the reduction by the
prime sieve of that paper, with the level structure of Trakulthongchai (arXiv:2511.22427), checked
by the kernel (`decide +kernel`).

Outline. If no time is lonely, every prime `p` of a list of 27 primes (31 to 163 except 41) divides
some speed: otherwise scaling by a unit mod `8p` and folding signs gives lifts `y` of residues in
`[1, p/2]`, one of them `1`, with at least two odd lifts and a lift divisible by 8 (from the sieve
conditions of the reduction), and `Sieve p` gives a lonely time `s / (8p)`. With the divisors
8, 3, 5 and 7, the product of the speeds is at least `840` times the product of the 27 primes, which
contradicts AM-GM and `sum w ≤ 28^6`.

`Sieve p` is proved by a search over the residue tuples (`root`):

* Level `p`. A time is a bit; `R p a` holds the times `s ∈ ((p-1)/8, p/2]` with `s a mod p` in
  `[p/8, 7p/8]`. The search keeps the set `U` of times that are good for the residues chosen so far,
  takes the lowest time left (a gcd with a power of two) and branches on the residues that are bad at
  that time (`node`); a residue tried earlier is put in a set `F` and never used again below, so each
  tuple is visited once. With two residues left, one big-number test settles all pairs at once
  (`node4`, `fast_sound`): the blocks `U ∧ R x ∧ R y` are laid side by side and a single addition
  detects a zero block.
* Lifts. A tuple with no good time at level `p` goes to `liftCheck`: for the parities, then the
  classes mod 4, then mod 8 of the lifts, a time `(L α + p β) / (L p)` with `L = 2, 4, 8` is found
  for all 128 patterns at once, again in blocks (`V`, `andV`, `NZ`). The rows are taken in the log
  domain of a generator `g`, so a row is a shift of a base row; soundness does not need `g` to be a
  primitive root.

The search is split into pieces (`root p g lo n`) to bound the memory of each kernel check. The
pieces are stated as `def`s of type `PLift _`, not as theorems: theorems are elaborated on parallel
threads, and the memory of the checks would add up.
-/

namespace LR8

/- ## Kernel helpers -/

/-- The bits `s < n` with `f s`. -/
def bitsR (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (bif f k then Nat.pow 2 k else 0)) n

/-- The values `f i`, `i < n`, side by side in slots of `W` bits. -/
def slotsR (W : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih (Nat.mul (f k) (Nat.pow 2 (Nat.mul W k)))) n

/-- The values of a list side by side in slots of `S` bits. -/
def slotsL (S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add v (Nat.mul (Nat.pow 2 S) ih)) l

/-- `n` slots of `W` bits, each holding `1`. -/
def rep (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- `f` holds on the value `2^i` of every set bit `i` of `Z` (lowest first). -/
def allLow (BIG : Nat) (f : Nat → Bool) (fuel Z : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun Z => Nat.beq Z 0)
    (fun _ ih Z => bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then ih (Nat.xor Z (Nat.succ m)) else false) (Nat.gcd Z BIG))
    fuel Z

/-- `k` from `v = (2^W)^k`. -/
def idx (W v : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.mod v (Nat.mul (Nat.sub (Nat.pow 2 W) 1) (Nat.sub (Nat.pow 2 W) 1))) 1)
    (Nat.sub (Nat.pow 2 W) 1)

/-- Residues `y0 + i`, `i < n`, with bit `W i` of `C` set (as literals `Nat.succ m`). -/
def scan (W n y0 C : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => [])
    (fun _ ih y C =>
      Nat.rec (motive := fun _ => List Nat) (ih 1 (Nat.shiftRight C W))
        (fun m _ => bif Nat.beq (Nat.mod C 2) 1 then
            Nat.succ m :: ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)
          else ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)) y)
    n y0 C

/-- Run `sub x F` on the entries `x` of `l` outside `F`, adding each of them to `F` afterwards. -/
def iter (sub : Nat → Nat → Bool) (l : List Nat) (F : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih F => bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
        (bif sub x F then ih (Nat.lor F (Nat.pow 2 x)) else false)
      else ih F) l F

/- ## Level `p`: rows and tables -/

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def good (p a s : Nat) : Bool :=
  Nat.ble p (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) (Nat.mul 7 p)

def hh (p : Nat) : Nat := Nat.div p 2
def mm (p : Nat) : Nat := Nat.div (Nat.sub p 1) 8
def dd (p : Nat) : Nat := Nat.sub (hh p) (mm p)
def ww (p : Nat) : Nat := Nat.add (dd p) 1
def BIG (p : Nat) : Nat := Nat.pow 2 (dd p)

/-- Bit `r` is set iff the time `r + (p - 1) / 8 + 1` is good for the residue `a`. -/
def R (p a : Nat) : Nat :=
  Nat.shiftRight (bitsR (good p a) (Nat.add (hh p) 1)) (Nat.add (mm p) 1)

def RALL (p : Nat) : Nat := slotsR (ww p) (fun i => R p (Nat.succ i)) (hh p)
def REPH (p : Nat) : Nat := rep (ww p) (hh p)
def ONESH (p : Nat) : Nat := Nat.mul (REPH p) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDH (p : Nat) : Nat := Nat.mul (REPH p) (Nat.pow 2 (dd p))

/-- The residues in `[1, p/2]` that are bad at the time with bit value `v`. -/
def cl (p v : Nat) : List Nat :=
  scan (ww p) (hh p) 1 (Nat.xor (REPH p) (Nat.land (Nat.div (RALL p) v) (REPH p)))

def rowvec (p x : Nat) : Nat := Nat.land (Nat.mul (R p x) (REPH p)) (RALL p)
def PT (p v : Nat) : Nat := slotsL (Nat.mul (ww p) (hh p)) ((cl p v).map (rowvec p))
def REPv (p v : Nat) : Nat := rep (ww p) (Nat.mul (cl p v).length (hh p))
def ONESv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.sub (Nat.pow 2 (dd p)) 1)
def GUARDv (p v : Nat) : Nat := Nat.mul (REPv p v) (Nat.pow 2 (dd p))

/- ## Lifts: levels `2p`, `4p`, `8p` (rows in the log domain of the generator `g`) -/

/-- The position `m / p + o / L` is at distance at least `1/8` from `0`. -/
def okb (p L o m : Nat) : Bool :=
  Nat.ble (Nat.mul L p) (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p))) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p)))
      (Nat.mul 7 (Nat.mul L p))

def BASE (p g L o : Nat) : Nat :=
  bitsR (fun k => okb p L o (Nat.mod (Nat.pow g k) p)) (Nat.mul 2 (Nat.sub p 1))

def DL (p g : Nat) : Nat :=
  slotsR 0 (fun j => Nat.mul j (Nat.pow 2 (Nat.mul 8 (Nat.mod (Nat.pow g j) p)))) (Nat.sub p 1)

def dl (p g t : Nat) : Nat := Nat.mod (Nat.shiftRight (DL p g) (Nat.mul 8 t)) 256

/-- Bit `i < p - 1` set: the time `g^i % p` is good for the residue `t` with offset `o / L`. -/
def rowl (p g L o t : Nat) : Nat :=
  bif Nat.beq (Nat.mod (Nat.pow g (dl p g t)) p) t then
    Nat.mod (Nat.shiftRight (BASE p g L o) (dl p g t)) (Nat.pow 2 (Nat.sub p 1))
  else 0

def REPl (p : Nat) : Nat := rep p 128
def ONESl (p : Nat) : Nat := Nat.mul (REPl p) (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1)
def GUARDl (p : Nat) : Nat := Nat.mul (REPl p) (Nat.pow 2 (Nat.sub p 1))

/-- The blocks `q < 128` with bit `i` of `q` equal to `b`, filled with `c`. -/
def SEL (p c b i : Nat) : Nat :=
  slotsR p (fun q => bif Nat.beq (Nat.mod (Nat.shiftRight q i) 2) b then c else 0) 128

/-- Block `q`: the row of `t` with offset `o0` (bit `i` of `q` clear) or `o1` (bit set). -/
def V (p g L o0 o1 t i : Nat) : Nat :=
  Nat.lor
    (Nat.land (Nat.mul (rowl p g L o0 t) (REPl p)) (SEL p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 0 i))
    (Nat.land (Nat.mul (rowl p g L o1 t) (REPl p)) (SEL p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 1 i))

/-- AND of the `V`s of the residues `ts` with known classes `ds` mod `L / 2`, positions from `i`. -/
def andV (p g L β : Nat) (ts ds : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ _ => ONESl p)
    (fun t _ ih ds i => List.rec (motive := fun _ => Nat) (ONESl p)
      (fun d ds' _ => Nat.land
        (V p g L (Nat.mod (Nat.mul β d) L) (Nat.mod (Nat.mul β (Nat.add d (Nat.div L 2))) L) t i)
        (ih ds' (Nat.succ i))) ds) ts ds i

/-- Guard bit of block `q` set iff block `q` of `X` is not zero. -/
def NZ (p X : Nat) : Nat := Nat.land (Nat.add X (ONESl p)) (GUARDl p)

def bit (q i : Nat) : Nat := Nat.mod (Nat.shiftRight q i) 2

/-- Parity patterns (bit `i` = parity of entry `i`) with one to five even entries. -/
def VALID2 (p : Nat) : Nat :=
  slotsR p (fun q => bif (Nat.ble 2 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bit q 0)
      (bit q 1)) (bit q 2)) (bit q 3)) (bit q 4)) (bit q 5)) (bit q 6)) &&
    Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bit q 0)
      (bit q 1)) (bit q 2)) (bit q 3)) (bit q 4)) (bit q 5)) (bit q 6)) 6)
    then Nat.pow 2 (Nat.sub p 1) else 0) 128

def vzs (p z i acc : Nat) : Nat :=
  bif Nat.beq (bit z i) 1 then Nat.land acc (SEL p (Nat.pow 2 (Nat.sub p 1)) 1 i) else acc

/-- Guard bits of the blocks `q` with bit `i` clear for some `i < 7` with bit `i` of `z` set. -/
def VZ (p z : Nat) : Nat :=
  Nat.xor (GUARDl p)
    (vzs p z 6 (vzs p z 5 (vzs p z 4 (vzs p z 3 (vzs p z 2 (vzs p z 1 (vzs p z 0 (GUARDl p))))))))

def dg (q b i : Nat) (acc : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (Nat.add (bit q i) (Nat.mul 2 (bit b i)))

/-- The digits `bit q i + 2 * bit b i`, `i < 7`, as literals. -/
def digs (q b : Nat) : List Nat :=
  dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 []))))))

def lift8 (p g : Nat) (ts : List Nat) (q b : Nat) : Bool :=
  Nat.beq (Nat.land (VZ p (Nat.sub 127 (Nat.lor q b)))
    (Nat.lor (NZ p (andV p g 8 1 ts (digs q b) 0)) (NZ p (andV p g 8 3 ts (digs q b) 0))))
    (VZ p (Nat.sub 127 (Nat.lor q b)))

def lift4 (p g : Nat) (ts : List Nat) (q : Nat) : Bool :=
  allLow (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (lift8 p g ts q 0)
      (fun m _ => lift8 p g ts q (Nat.succ m)) (idx p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VZ p (Nat.sub 127 q))
      (Nat.land (VZ p (Nat.sub 127 q)) (NZ p (andV p g 4 1 ts (digs q 0) 0))))

def liftCheck (p g : Nat) (ts : List Nat) : Bool :=
  allLow (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (lift4 p g ts 0)
      (fun m _ => lift4 p g ts (Nat.succ m)) (idx p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VALID2 p) (Nat.land (VALID2 p) (NZ p (andV p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))))

/- ## The search -/

/-- Row `x` of the pair test: every `y` outside `F` whose block is zero passes the lift check. -/
def rowchk (p g : Nat) (ch : List Nat) (U x F : Nat) : Bool :=
  bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (REPH p)) (RALL p)) (ONESH p))
      (GUARDH p)) (GUARDH p) then true
  else allLow (Nat.pow 2 (Nat.mul (ww p) (hh p)))
    (fun vz => Nat.rec (motive := fun _ => Bool) false
      (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
          liftCheck p g (Nat.succ m :: x :: ch) else true)
      (Nat.succ (idx (ww p) (Nat.div vz (Nat.pow 2 (dd p))))))
    (Nat.succ (hh p))
    (Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (REPH p)) (RALL p)) (ONESH p))
      (GUARDH p)) (GUARDH p))

/-- Two residues left: the pair test, then row by row if it finds a zero block. -/
def node4 (p g : Nat) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ =>
      bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (Nat.succ m))) (PT p (Nat.succ m)))
        (ONESv p (Nat.succ m))) (GUARDv p (Nat.succ m))) (GUARDv p (Nat.succ m)) then true
      else iter (rowchk p g ch U) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

/-- Branch on the residues that are bad at the lowest time left in `U`. -/
def node (p : Nat) (sub : List Nat → Nat → Nat → Bool) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p (Nat.succ m)) F)
    (Nat.gcd U (BIG p))

def node1 (p g : Nat) : List Nat → Nat → Nat → Bool := node p (node p (node p (node4 p g)))

def rootLoop (p g lo n cnt x F : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ ih x' F => Nat.rec (motive := fun _ => Bool) false
      (fun m _ =>
        bif Nat.beq (Nat.mod (R p (Nat.succ m)) 2) 1 then ih (Nat.succ (Nat.succ m)) F
        else bif Nat.ble lo (Nat.succ m) && Nat.blt (Nat.succ m) (Nat.add lo n) then
          (bif node1 p g [Nat.succ m, 1] (Nat.land (R p 1) (R p (Nat.succ m))) F then
            ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m))) else false)
        else ih (Nat.succ (Nat.succ m)) (Nat.lor F (Nat.pow 2 (Nat.succ m)))) x')
    cnt x F

/-- The tuples whose smallest residue that is bad at the first time lies in `[lo, lo + n)`. -/
def root (p g lo n : Nat) : Bool :=
  Nat.beq (Nat.mod (R p 1) 2) 1 && rootLoop p g lo n (hh p) 1 0

/- ## Bit lemmas -/

theorem bitsR_succ (f : ℕ → Bool) (n : ℕ) :
    bitsR f (n + 1) = bitsR f n + (bif f n then 2 ^ n else 0) := rfl

theorem bitsR_lt (f : ℕ → Bool) (n : ℕ) : bitsR f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [bitsR_succ, pow_succ]
    cases f n
    · simp only [cond_false]; omega
    · simp only [cond_true]; omega

theorem testBit_bitsR (f : ℕ → Bool) (n s : ℕ) :
    (bitsR f n).testBit s = (decide (s < n) && f s) := by
  induction n with
  | zero =>
    have : bitsR f 0 = 0 := rfl
    simp [this]
  | succ n ih =>
    have hlt := bitsR_lt f n
    have e : bitsR f (n + 1) = 2 ^ n * (bif f n then 1 else 0) + bitsR f n := by
      rw [bitsR_succ]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, ih]
    by_cases h : s < n
    · simp [h, Nat.lt_succ_of_lt h]
    · rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h1 | h1
      · subst h1; cases f n <;> simp
      · have h3 : ¬ s < n + 1 := by omega
        have h4 : (bif f n then 1 else 0 : ℕ).testBit (s - n) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 1 ≤ 2 ^ (s - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          cases f n <;> simp <;> omega
        simp [h, h3, h4]

theorem slotsR_succ (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    slotsR W f (n + 1) = slotsR W f n + f n * 2 ^ (W * n) := rfl

theorem slotsR_lt {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    slotsR W f n < 2 ^ (W * n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (by omega)
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsR_succ, h3]
    calc slotsR W f n + f n * 2 ^ (W * n) < 2 ^ (W * n) + f n * 2 ^ (W * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2

theorem testBit_slotsR {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (i r : ℕ)
    (hi : i < n) (hr : r < W) : (slotsR W f n).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := slotsR_lt (fun a (ha : a < n) => hf a (by omega))
    rw [slotsR_succ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge i n with h | h
    · have h4 : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      have : W * i + r < W * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a ha => hf a (by omega)) h]
    · have hn : i = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem testBit_slotsR_ge {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (j : ℕ)
    (hj : W * n ≤ j) : (slotsR W f n).testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (slotsR_lt hf) (Nat.pow_le_pow_right (by norm_num) hj))

theorem slotsR_const_mul (W c n : ℕ) :
    slotsR W (fun _ => c) n = c * slotsR W (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, ih]; ring

theorem slotsR_add (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    slotsR W f n + slotsR W g n = slotsR W (fun a => f a + g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slotsR_succ, slotsR_succ, slotsR_succ, ← ih]; ring

theorem rep_eq (W n : ℕ) (hW : 0 < W) : rep W n = slotsR W (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have key : slotsR W (fun _ => 1) n * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero =>
      show 0 * (2 ^ W - 1) = 2 ^ (W * 0) - 1
      simp
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h4 : 2 ^ (W * n) * (2 ^ W - 1) = 2 ^ (W * n) * 2 ^ W - 2 ^ (W * n) := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 ^ (W * n) ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      rw [slotsR_succ, Nat.add_mul, ih, Nat.one_mul, h4, h3]
      omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← key]
  exact Nat.mul_div_cancel _ (by omega)

theorem mul_rep (W n c : ℕ) (hW : 0 < W) : c * rep W n = slotsR W (fun _ => c) n := by
  rw [rep_eq W n hW, slotsR_const_mul W c n]

theorem testBit_mul_rep {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) (i r : ℕ) (hi : i < n)
    (hr : r < W) : (c * rep W n).testBit (W * i + r) = c.testBit r := by
  rw [mul_rep _ _ _ hW]
  exact testBit_slotsR (fun _ _ => hc) i r hi hr

theorem mul_rep_lt {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) : c * rep W n < 2 ^ (W * n) := by
  rw [mul_rep _ _ _ hW]
  exact slotsR_lt (fun _ _ => hc)

theorem block_decomp (W n X : ℕ) (hW : 0 < W) (hX : X < 2 ^ (W * n)) :
    X = slotsR W (fun b => (X >>> (W * b)) % 2 ^ W) n := by
  have hf : ∀ i < n, (fun b => (X >>> (W * b)) % 2 ^ W) i < 2 ^ W :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.lt_or_ge j (W * n) with h | h
  · have hb : j / W < n := (Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm] at h)
    have h1 := testBit_slotsR hf (j / W) (j % W) hb (Nat.mod_lt _ hW)
    rw [Nat.div_add_mod] at h1
    rw [h1, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
    simp [Nat.mod_lt _ hW]
  · rw [testBit_slotsR_ge hf j h]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) h))

/-- Zero detection: if adding `2^D - 1` to every block sets the guard bit of block `b`, that block
is not zero. -/
theorem nz_block {D n X : ℕ} (hX : X < 2 ^ ((D + 1) * n))
    (hg : ∀ b < n, X.testBit ((D + 1) * b + D) = false) {b : ℕ} (hb : b < n)
    (h : (X + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, X.testBit ((D + 1) * b + r) = true := by
  have hW : 0 < D + 1 := Nat.succ_pos D
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun b => (X >>> ((D + 1) * b)) % 2 ^ (D + 1) := ⟨_, rfl⟩
  have hfb : ∀ a r, r < D + 1 → (f a).testBit r = X.testBit ((D + 1) * a + r) := by
    intro a r hr
    rw [hf]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hr, decide_true, Bool.true_and]
  have hflt : ∀ a < n, f a < 2 ^ D := by
    intro a ha
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h1 | h1
    · rw [← h1, hfb a D (by omega)]; exact hg a ha
    · apply Nat.testBit_lt_two_pow
      have h2 : f a < 2 ^ (D + 1) := by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h1)
  have hXeq : X = slotsR (D + 1) f n := by rw [hf]; exact block_decomp _ _ _ hW hX
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have hsum : X + rep (D + 1) n * (2 ^ D - 1) = slotsR (D + 1) (fun a => f a + (2 ^ D - 1)) n := by
    rw [Nat.mul_comm, mul_rep _ _ _ hW, ← slotsR_add, ← hXeq]
  have hbd : ∀ a < n, (fun a => f a + (2 ^ D - 1)) a < 2 ^ (D + 1) := by
    intro a ha
    have := hflt a ha
    rw [pow_succ]
    show f a + (2 ^ D - 1) < 2 ^ D * 2
    omega
  rw [hsum, testBit_slotsR hbd b D hb (by omega)] at h
  have hne : f b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega : 2 ^ D - 1 < 2 ^ D)] at h
    cases h
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero hne
  have hrD : r < D := by
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hflt b hb)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [this] at hr
    cases hr
  exact ⟨r, hrD, by rw [← hfb b r (by omega)]; exact hr⟩

theorem testBit_guard {D n b : ℕ} (hb : b < n) :
    (rep (D + 1) n * 2 ^ D).testBit ((D + 1) * b + D) = true := by
  rw [Nat.mul_comm, testBit_mul_rep (Nat.succ_pos D) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    b D hb (by omega), Nat.testBit_two_pow_self]

/-- The lowest set bit, by a gcd with a power of two. -/
theorem lowbit {Z N : ℕ} (hZ : Z ≠ 0) (hlt : Z < 2 ^ N) :
    ∃ r < N, Nat.gcd Z (2 ^ N) = 2 ^ r ∧ Z.testBit r = true := by
  obtain ⟨r, hr, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right Z (2 ^ N))
  have hdz : 2 ^ r ∣ Z := hg ▸ Nat.gcd_dvd_left Z (2 ^ N)
  have hrN : r < N := by
    rcases Nat.lt_or_ge r N with h | h
    · exact h
    · have : r = N := le_antisymm hr h
      subst this
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hZ) hdz) (not_le.mpr hlt)
  refine ⟨r, hrN, hg, ?_⟩
  obtain ⟨q, hq⟩ := hdz
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have hq0 : q % 2 = 0 := by omega
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hq0
    have h1 : 2 ^ (r + 1) ∣ Z := ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have h2 : 2 ^ (r + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
    have h3 : 2 ^ (r + 1) ∣ 2 ^ r := hg ▸ Nat.dvd_gcd h1 h2
    have h4 := Nat.le_of_dvd (Nat.two_pow_pos r) h3
    rw [pow_succ] at h4
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  simp [hq2]

theorem allLow_zero (BIG : ℕ) (f : ℕ → Bool) (Z : ℕ) : allLow BIG f 0 Z = Nat.beq Z 0 := rfl

theorem allLow_succ (BIG : ℕ) (f : ℕ → Bool) (fuel Z : ℕ) :
    allLow BIG f (fuel + 1) Z = (bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then allLow BIG f fuel (Nat.xor Z (Nat.succ m)) else false)
        (Nat.gcd Z BIG)) := rfl

theorem beq_zero_false {Z : ℕ} (hZ : Z ≠ 0) : Nat.beq Z 0 = false := by
  cases h : Nat.beq Z 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hZ

theorem allLow_spec {N : ℕ} {f : ℕ → Bool} : ∀ (fuel Z : ℕ), allLow (2 ^ N) f fuel Z = true →
    Z < 2 ^ N → ∀ i, Z.testBit i = true → f (2 ^ i) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro Z h _ i hi
    rw [allLow_zero] at h
    have : Z = 0 := Nat.eq_of_beq_eq_true h
    subst this
    simp at hi
  | succ fuel ih =>
    intro Z h hlt i hi
    rw [allLow_succ] at h
    have hZ : Z ≠ 0 := by
      rintro rfl
      simp at hi
    rw [beq_zero_false hZ, cond_false] at h
    obtain ⟨r, hrN, hg, hbit⟩ := lowbit hZ hlt
    rw [hg] at h
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
    rw [hm] at h
    change (bif f (m + 1) then allLow (2 ^ N) f fuel (Nat.xor Z (m + 1)) else false) = true at h
    rw [← hm] at h
    cases hf : f (2 ^ r) with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf, cond_true] at h
      by_cases hir : i = r
      · subst hir; exact hf
      · apply ih _ h (Nat.xor_lt_two_pow hlt (Nat.pow_lt_pow_right (by norm_num) hrN)) i
        show (Z ^^^ 2 ^ r).testBit i = true
        rw [Nat.testBit_xor, hi, Nat.testBit_two_pow]
        simp [Ne.symm hir]

/-- The exponent of a power of `2^W`, by a reduction modulo `(2^W - 1)^2`. -/
theorem idx_pow (W k : ℕ) (hW : 2 ≤ W) (hk : k + 1 < 2 ^ W) : idx W ((2 ^ W) ^ k) = k := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ W = c + 1 := ⟨2 ^ W - 1, by have := Nat.two_pow_pos W; omega⟩
  have key : ∀ k, ∃ q, (c + 1) ^ k = q * (c * c) + (1 + k * c) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q * (c + 1) + k, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := key k
  have hkc : k < c := by omega
  have hc2 : 2 ≤ c := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    omega
  have hlt : 1 + k * c < c * c := by
    have h1 : (k + 1) * c ≤ c * c := Nat.mul_le_mul_right c hkc
    have h2 : (k + 1) * c = k * c + c := by ring
    omega
  have hcpos : 0 < c := by omega
  show ((2 ^ W) ^ k % ((2 ^ W - 1) * (2 ^ W - 1)) - 1) / (2 ^ W - 1) = k
  rw [hc, Nat.add_sub_cancel, hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hcpos]

theorem scan_succ (W n m C : ℕ) :
    scan W (n + 1) (m + 1) C = (bif Nat.beq (C % 2) 1 then
      (m + 1) :: scan W n (m + 2) (C >>> W) else scan W n (m + 2) (C >>> W)) := rfl

theorem mem_scan (W : ℕ) : ∀ n y C, 1 ≤ y → ∀ i < n, C.testBit (W * i) = true →
    y + i ∈ scan W n y C := by
  intro n
  induction n with
  | zero => intro y C _ i hi; omega
  | succ n ih =>
    intro y C hy i hi hbit
    obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    rw [scan_succ]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have h1 : C % 2 = 1 := by
        rw [Nat.mul_zero, Nat.testBit_zero] at hbit
        simpa using hbit
      have h2 : Nat.beq (C % 2) 1 = true := by rw [h1]; rfl
      rw [h2]
      simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 : (C >>> W).testBit (W * i') = true := by
        rw [Nat.testBit_shiftRight, ← hbit]
        congr 1
        ring
      have h3 := ih (m + 2) (C >>> W) (by omega) i' (by omega) h2
      have e : m + 1 + (i' + 1) = m + 2 + i' := by omega
      rw [e]
      cases Nat.beq (C % 2) 1
      · exact h3
      · exact List.mem_cons_of_mem _ h3

theorem slotsL_cons (S v : ℕ) (vs : List ℕ) : slotsL S (v :: vs) = v + 2 ^ S * slotsL S vs := rfl

theorem slotsL_lt (S : ℕ) : ∀ l : List ℕ, (∀ v ∈ l, v < 2 ^ S) → slotsL S l < 2 ^ (S * l.length) := by
  intro l
  induction l with
  | nil => intro _; exact Nat.one_pos
  | cons v vs ih =>
    intro h
    have h1 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    have h3 : 2 ^ (S * (vs.length + 1)) = 2 ^ S * 2 ^ (S * vs.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [slotsL_cons, List.length_cons, h3]
    calc v + 2 ^ S * slotsL S vs < 2 ^ S + 2 ^ S * slotsL S vs := Nat.add_lt_add_right h2 _
      _ = 2 ^ S * (slotsL S vs + 1) := by ring
      _ ≤ 2 ^ S * 2 ^ (S * vs.length) := Nat.mul_le_mul_left _ h1

theorem testBit_slotsL (S : ℕ) : ∀ (l : List ℕ), (∀ v ∈ l, v < 2 ^ S) → ∀ j r, j < l.length →
    r < S → (slotsL S l).testBit (S * j + r) = (l.getD j 0).testBit r := by
  intro l
  induction l with
  | nil => intro _ j r hj; simp at hj
  | cons v vs ih =>
    intro h j r hj hr
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    rw [slotsL_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h2]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [Nat.mul_zero, Nat.zero_add, if_pos hr]
      rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e : S * (j' + 1) + r - S = S * j' + r := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hge : ¬ S * (j' + 1) + r < S := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [if_neg hge, e, ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) j' r
        (by simpa using hj) hr]
      rfl

theorem and_pow_eq_zero_iff (F x : ℕ) : F &&& 2 ^ x = 0 ↔ F.testBit x = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.testBit x) h
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : x = j
    · subst hj; simp [h]
    · simp [hj]

theorem iter_cons (sub : ℕ → ℕ → Bool) (x : ℕ) (xs : List ℕ) (F : ℕ) :
    iter sub (x :: xs) F = (bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
      (bif sub x F then iter sub xs (Nat.lor F (Nat.pow 2 x)) else false) else iter sub xs F) := rfl

/-- `iter` reaches the first entry of `l` with the property `P`, with a set `F'` that still avoids
`P`. -/
theorem iter_sound {sub : ℕ → ℕ → Bool} {P : ℕ → Prop} : ∀ (l : List ℕ) (F : ℕ),
    iter sub l F = true → (∃ x ∈ l, P x) → (∀ x, P x → F.testBit x = false) →
    ∃ x F', P x ∧ sub x F' = true ∧ ∀ z, P z → F'.testBit z = false := by
  intro l
  induction l with
  | nil =>
    intro F _ hex
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons x xs ih =>
    intro F h hex hF
    rw [iter_cons] at h
    by_cases hx : F.testBit x = true
    · have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = false := by
        apply beq_zero_false
        intro h0
        have := (and_pow_eq_zero_iff F x).1 h0
        rw [this] at hx
        cases hx
      rw [hb, cond_false] at h
      have hnP : ¬ P x := fun hp => by rw [hF x hp] at hx; cases hx
      obtain ⟨z, hz, hPz⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hPz hnP
      · exact ih F h ⟨z, hz', hPz⟩ hF
    · have hx' : F.testBit x = false := by simpa using hx
      have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = true := by
        have h0 : F &&& 2 ^ x = 0 := (and_pow_eq_zero_iff F x).2 hx'
        show Nat.beq (F &&& 2 ^ x) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at h
      cases hs : sub x F with
      | false => rw [hs] at h; cases h
      | true =>
        rw [hs, cond_true] at h
        by_cases hP : P x
        · exact ⟨x, F, hP, hs, hF⟩
        · obtain ⟨z, hz, hPz⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hPz hP
          · refine ih _ h ⟨z, hz', hPz⟩ (fun w hw => ?_)
            show (F ||| 2 ^ x).testBit w = false
            rw [Nat.testBit_or, hF w hw, Nat.testBit_two_pow]
            have : x ≠ w := fun e => hP (e ▸ hw)
            simp [this]

/- ## Soundness of the search -/

/-- The runner with speed `y` is lonely at the time `s / (8p)`. -/
def In (p s y : ℕ) : Prop := p ≤ s * y % (8 * p) ∧ s * y % (8 * p) ≤ 7 * p

/-- Two odd lifts and a lift divisible by 8. -/
def Cond (ys : List ℕ) : Prop := 2 ≤ (ys.map (· % 2)).sum ∧ ∃ y ∈ ys, y % 8 = 0

def Goal (p : ℕ) (ys : List ℕ) : Prop := Cond ys → ∃ s, ∀ y ∈ ys, In p s y

theorem Goal_perm {p : ℕ} {l l' : List ℕ} (h : l.Perm l') (hg : Goal p l) : Goal p l' := by
  intro hc
  have hc' : Cond l := by
    refine ⟨?_, ?_⟩
    · rw [(h.map (· % 2)).sum_eq]; exact hc.1
    · obtain ⟨y, hy, h8⟩ := hc.2; exact ⟨y, h.mem_iff.mpr hy, h8⟩
  obtain ⟨s, hs⟩ := hg hc'
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem good_iff {p a s : ℕ} :
    good p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
  show (Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)) = true ↔ _
  simp [Nat.ble_eq]

theorem good_In {p a s y : ℕ} (h : good p a s = true) (hy : y % p = a) : In p (8 * s) y := by
  obtain ⟨h1, h2⟩ := good_iff.mp h
  have e1 : 8 * s * y % (8 * p) = 8 * (s * y % p) := by rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have e2 : s * y % p = s * a % p := by rw [← hy, Nat.mul_mod_mod]
  unfold In
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem dd_def (p : ℕ) : dd p = p / 2 - (p - 1) / 8 := rfl

theorem R_def (p a : ℕ) : R p a = bitsR (good p a) (p / 2 + 1) >>> ((p - 1) / 8 + 1) := rfl

theorem testBit_R (p a r : ℕ) : (R p a).testBit r =
    (decide ((p - 1) / 8 + 1 + r < p / 2 + 1) && good p a ((p - 1) / 8 + 1 + r)) := by
  rw [R_def, Nat.testBit_shiftRight, testBit_bitsR]

theorem R_lt (p a : ℕ) : R p a < 2 ^ dd p := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_R]
  have : ¬ ((p - 1) / 8 + 1 + i < p / 2 + 1) := by rw [dd_def] at hi; omega
  simp [this]

theorem R_lt' (p a : ℕ) : R p a < 2 ^ (dd p + 1) :=
  lt_trans (R_lt p a) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

theorem good_of_R {p a r : ℕ} (h : (R p a).testBit r = true) :
    good p a ((p - 1) / 8 + 1 + r) = true := by
  rw [testBit_R, Bool.and_eq_true] at h
  exact h.2

theorem RALL_def (p : ℕ) : RALL p = slotsR (dd p + 1) (fun i => R p (i + 1)) (p / 2) := rfl

theorem testBit_RALL (p i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (RALL p).testBit ((dd p + 1) * i + r) = (R p (i + 1)).testBit r := by
  rw [RALL_def]
  exact testBit_slotsR (fun a _ => R_lt' p (a + 1)) i r hi hr

theorem RALL_lt (p : ℕ) : RALL p < 2 ^ ((dd p + 1) * (p / 2)) := by
  rw [RALL_def]
  exact slotsR_lt (fun a _ => R_lt' p (a + 1))

theorem REPH_def (p : ℕ) : REPH p = rep (dd p + 1) (p / 2) := rfl

theorem cl_def (p v : ℕ) :
    cl p v = scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / v) &&& REPH p)) := rfl

theorem mem_cl {p r x : ℕ} (hr : r < dd p) (hx1 : 1 ≤ x) (hxh : x ≤ p / 2)
    (hbad : (R p x).testBit r = false) : x ∈ cl p (2 ^ r) := by
  rw [cl_def]
  have hrep : (REPH p).testBit ((dd p + 1) * (x - 1)) = true := by
    have h1 := testBit_mul_rep (W := dd p + 1) (n := p / 2) (c := 1) (Nat.succ_pos _)
      (Nat.one_lt_two_pow (by omega)) (x - 1) 0 (by omega) (Nat.succ_pos _)
    rw [Nat.one_mul] at h1
    rw [REPH_def]
    exact h1
  have hrall : (RALL p / 2 ^ r).testBit ((dd p + 1) * (x - 1)) = false := by
    rw [Nat.testBit_div_two_pow, testBit_RALL p (x - 1) r (by omega) (by omega),
      show x - 1 + 1 = x by omega]
    exact hbad
  have h := mem_scan (dd p + 1) (p / 2) 1 (REPH p ^^^ ((RALL p / 2 ^ r) &&& REPH p)) le_rfl (x - 1)
    (by omega) (by rw [Nat.testBit_xor, Nat.testBit_and, hrep, hrall]; rfl)
  rwa [show 1 + (x - 1) = x by omega] at h

/-- A set guard bit after the addition gives a common bit of `U` and of block `b` of `P`. -/
theorem block_nz {D n U P : ℕ} (hU : U < 2 ^ D) {b : ℕ} (hb : b < n)
    (h : (((U * rep (D + 1) n) &&& P) + rep (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, U.testBit r = true ∧ P.testBit ((D + 1) * b + r) = true := by
  have hU' : U < 2 ^ (D + 1) :=
    lt_trans hU (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hX : (U * rep (D + 1) n) &&& P < 2 ^ ((D + 1) * n) :=
    lt_of_le_of_lt Nat.and_le_left (mul_rep_lt (Nat.succ_pos D) hU')
  have hg : ∀ b' < n, ((U * rep (D + 1) n) &&& P).testBit ((D + 1) * b' + D) = false := by
    intro b' hb'
    rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b' D hb' (Nat.lt_succ_self D),
      Nat.testBit_lt_two_pow hU]
    rfl
  obtain ⟨r, hr, hbit⟩ := nz_block hX hg hb h
  rw [Nat.testBit_and, testBit_mul_rep (Nat.succ_pos D) hU' b r hb (by omega),
    Bool.and_eq_true] at hbit
  exact ⟨r, hr, hbit.1, hbit.2⟩

theorem PT_def (p v : ℕ) :
    PT p v = slotsL ((dd p + 1) * (p / 2)) ((cl p v).map (rowvec p)) := rfl
theorem rowvec_def (p x : ℕ) : rowvec p x = (R p x * REPH p) &&& RALL p := rfl
theorem REPv_def (p v : ℕ) : REPv p v = rep (dd p + 1) ((cl p v).length * (p / 2)) := rfl
theorem ONESv_def (p v : ℕ) : ONESv p v = REPv p v * (2 ^ dd p - 1) := rfl
theorem GUARDv_def (p v : ℕ) : GUARDv p v = REPv p v * 2 ^ dd p := rfl
theorem ONESH_def (p : ℕ) : ONESH p = REPH p * (2 ^ dd p - 1) := rfl
theorem GUARDH_def (p : ℕ) : GUARDH p = REPH p * 2 ^ dd p := rfl

theorem testBit_rowvec (p x i r : ℕ) (hi : i < p / 2) (hr : r < dd p + 1) :
    (rowvec p x).testBit ((dd p + 1) * i + r) = ((R p x).testBit r && (R p (i + 1)).testBit r) := by
  rw [rowvec_def, Nat.testBit_and, REPH_def,
    testBit_mul_rep (Nat.succ_pos _) (R_lt' p x) i r hi hr, testBit_RALL p i r hi hr]

theorem rowvec_lt (p x : ℕ) : rowvec p x < 2 ^ ((dd p + 1) * (p / 2)) :=
  lt_of_le_of_lt Nat.and_le_right (RALL_lt p)

/-- The pair test: if no block is zero, every pair `(x, i + 1)` with `x` in the list shares a time
with `U`. -/
theorem fast_sound {p v U : ℕ} (hU : U < 2 ^ dd p)
    (h : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v))
      (GUARDv p v)) (GUARDv p v) = true) :
    ∀ x ∈ cl p v, ∀ i < p / 2, ∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true := by
  intro x hx i hi
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  have heq : (((U * REPv p v) &&& PT p v) + ONESv p v) &&& GUARDv p v = GUARDv p v :=
    Nat.eq_of_beq_eq_true h
  have hb : j * (p / 2) + i < (cl p v).length * (p / 2) := by
    have h1 : (j + 1) * (p / 2) ≤ (cl p v).length * (p / 2) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hbit := congrArg (fun z => z.testBit ((dd p + 1) * (j * (p / 2) + i) + dd p)) heq
  simp only [Nat.testBit_and] at hbit
  have hG : (GUARDv p v).testBit ((dd p + 1) * (j * (p / 2) + i) + dd p) = true := by
    rw [GUARDv_def, REPv_def]
    exact testBit_guard hb
  rw [hG, Bool.and_true, ONESv_def, REPv_def] at hbit
  obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU hb hbit
  refine ⟨r, hr, hUr, ?_⟩
  have e : (dd p + 1) * (j * (p / 2) + i) + r =
      (dd p + 1) * (p / 2) * j + ((dd p + 1) * i + r) := by ring
  have hlt : (dd p + 1) * i + r < (dd p + 1) * (p / 2) := by
    have h1 : (dd p + 1) * (i + 1) ≤ (dd p + 1) * (p / 2) := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hjm : j < ((cl p v).map (rowvec p)).length := by simpa using hj
  rw [e, PT_def, testBit_slotsL _ _ (by
      intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      exact rowvec_lt p z) j _ hjm hlt,
    List.getD_eq_getElem _ _ hjm, List.getElem_map, hjx, testBit_rowvec p x i r hi (by omega),
    Bool.and_eq_true] at hPr
  exact hPr

theorem rowchk_def (p g : ℕ) (ch : List ℕ) (U x F : ℕ) : rowchk p g ch U x F =
    (bif Nat.beq (((((U &&& R p x) * REPH p) &&& RALL p) + ONESH p) &&& GUARDH p) (GUARDH p) then true
     else allLow (2 ^ ((dd p + 1) * (p / 2)))
       (fun vz => Nat.rec (motive := fun _ => Bool) false
          (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
            liftCheck p g (Nat.succ m :: x :: ch) else true)
          (Nat.succ (idx (dd p + 1) (vz / 2 ^ dd p))))
       (p / 2 + 1)
       ((((((U &&& R p x) * REPH p) &&& RALL p) + ONESH p) &&& GUARDH p) ^^^ GUARDH p)) := rfl

theorem pow_bound (p i : ℕ) (hi : i < p / 2) : i + 1 < 2 ^ (dd p + 1) := by
  have h1 : dd p < 2 ^ dd p := Nat.lt_two_pow_self
  have h2 : 2 ^ (dd p + 1) = 2 * 2 ^ dd p := by rw [pow_succ]; ring
  rw [dd_def] at h1 h2 ⊢
  omega

/-- A row of the pair test: every `i + 1` shares a time with `x` and `U`, or lies in `F`, or passes the
lift check together with `x` and the chosen residues. -/
theorem rowchk_sound {p g : ℕ} {ch : List ℕ} {U x F : ℕ} (hp : 8 ≤ p) (hU : U < 2 ^ dd p)
    (h : rowchk p g ch U x F = true) :
    ∀ i < p / 2, (∃ r < dd p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true) ∨ F.testBit (i + 1) = true ∨
      liftCheck p g ((i + 1) :: x :: ch) = true := by
  intro i hi
  rw [rowchk_def] at h
  have hU' : U &&& R p x < 2 ^ dd p := lt_of_le_of_lt Nat.and_le_left hU
  obtain ⟨X, hXdef⟩ : ∃ X, X = (((U &&& R p x) * REPH p) &&& RALL p) + ONESH p := ⟨_, rfl⟩
  rw [← hXdef] at h
  by_cases hbit : X.testBit ((dd p + 1) * i + dd p) = true
  · left
    rw [hXdef, ONESH_def, REPH_def] at hbit
    obtain ⟨r, hr, hUr, hPr⟩ := block_nz hU' hi hbit
    rw [testBit_RALL p i r hi (by omega)] at hPr
    rw [Nat.testBit_and, Bool.and_eq_true] at hUr
    exact ⟨r, hr, hUr.1, hUr.2, hPr⟩
  · right
    have hbit' : X.testBit ((dd p + 1) * i + dd p) = false := by simpa using hbit
    have hG : (GUARDH p).testBit ((dd p + 1) * i + dd p) = true := by
      rw [GUARDH_def, REPH_def]
      exact testBit_guard hi
    have hne : Nat.beq (X &&& GUARDH p) (GUARDH p) = false := by
      cases hc : Nat.beq (X &&& GUARDH p) (GUARDH p) with
      | false => rfl
      | true =>
        have h1 := congrArg (fun z => z.testBit ((dd p + 1) * i + dd p)) (Nat.eq_of_beq_eq_true hc)
        simp only [Nat.testBit_and, hbit', hG] at h1
        cases h1
    rw [hne, cond_false] at h
    have hGlt : GUARDH p < 2 ^ ((dd p + 1) * (p / 2)) := by
      rw [GUARDH_def, REPH_def, Nat.mul_comm]
      exact mul_rep_lt (Nat.succ_pos _) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have hZlt : (X &&& GUARDH p) ^^^ GUARDH p < 2 ^ ((dd p + 1) * (p / 2)) :=
      Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_right hGlt) hGlt
    have hZbit : ((X &&& GUARDH p) ^^^ GUARDH p).testBit ((dd p + 1) * i + dd p) = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hbit', hG]
      rfl
    have hf := allLow_spec _ _ h hZlt _ hZbit
    have e1 : 2 ^ ((dd p + 1) * i + dd p) / 2 ^ dd p = (2 ^ (dd p + 1)) ^ i := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
    have hW2 : 2 ≤ dd p + 1 := by rw [dd_def]; omega
    simp only [e1, idx_pow _ _ hW2 (pow_bound p i hi)] at hf
    change (bif Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 then
      liftCheck p g ((i + 1) :: x :: ch) else true) = true at hf
    by_cases hF : F.testBit (i + 1) = true
    · left; exact hF
    · right
      have h0 : F &&& 2 ^ (i + 1) = 0 := (and_pow_eq_zero_iff F (i + 1)).2 (by simpa using hF)
      have hb : Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 = true := by
        show Nat.beq (F &&& 2 ^ (i + 1)) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at hf
      exact hf

/-- The lift check is sound for the generator `g`. -/
def LiftOK (p g : ℕ) : Prop :=
  ∀ ts : List ℕ, liftCheck p g ts = true → ∀ ys : List ℕ, ys.map (· % p) = ts → ys.length = 7 →
    Goal p ys

/-- `sub` settles every tuple made of the chosen lifts `yc` and `k` more lifts outside `F`. -/
def Sound (p k : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ (ch : List ℕ) (U F : ℕ), sub ch U F = true → ∀ yc yr : List ℕ, yc.map (· % p) = ch →
    yr.length = k → yc.length + k = 7 →
    (∀ y ∈ yr, 1 ≤ y % p ∧ y % p ≤ p / 2 ∧ F.testBit (y % p) = false) → U < 2 ^ dd p →
    (∀ r, U.testBit r = true → ∀ y ∈ yc, good p (y % p) ((p - 1) / 8 + 1 + r) = true) →
    Goal p (yc ++ yr)

theorem witness {p r : ℕ} {l : List ℕ}
    (h : ∀ y ∈ l, good p (y % p) ((p - 1) / 8 + 1 + r) = true) : Goal p l :=
  fun _ => ⟨8 * ((p - 1) / 8 + 1 + r), fun y hy => good_In (h y hy) rfl⟩

theorem lowbit_rec {D U : ℕ} {F : ℕ → Bool} (hU : U < 2 ^ D)
    (h : (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => F (Nat.succ m)) (Nat.gcd U (2 ^ D))) = true) :
    ∃ r < D, U.testBit r = true ∧ F (2 ^ r) = true := by
  have hU0 : U ≠ 0 := by
    rintro rfl
    cases h
  rw [beq_zero_false hU0, cond_false] at h
  obtain ⟨r, hr, hg, hbit⟩ := lowbit hU0 hU
  rw [hg] at h
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
  rw [hm] at h
  exact ⟨r, hr, hbit, by rw [hm]; exact h⟩

theorem node4_def (p g : ℕ) (ch : List ℕ) (U F : ℕ) : node4 p g ch U F =
    (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p v)) (PT p v))
          (ONESv p v)) (GUARDv p v)) (GUARDv p v) then true
        else iter (rowchk p g ch U) (cl p v) F) (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node4_sound {p g : ℕ} (hp : 8 ≤ p) (hL : LiftOK p g) : Sound p 2 (node4 p g) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [node4_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec (F := fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land
    (Nat.mul U (REPv p v)) (PT p v)) (ONESv p v)) (GUARDv p v)) (GUARDv p v) then true
    else iter (rowchk p g ch U) (cl p v) F) hU h
  obtain ⟨y1, y2, rfl⟩ := List.length_eq_two.mp hlen
  have hy1 := hyr y1 (by simp)
  have hy2 := hyr y2 (by simp)
  -- a time that is good for the chosen lifts and for both remaining ones
  have fin : ∀ ya yb r', U.testBit r' = true → (R p (ya % p)).testBit r' = true →
      (R p (yb % p)).testBit r' = true → Goal p (yc ++ [ya, yb]) := by
    intro ya yb r' h0 h1 h2
    apply witness (r := r')
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r' h0 y hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact good_of_R h1
      · exact good_of_R h2
  -- a row of the pair test, for the lift `yx` of the row and the other lift `yo`
  have row : ∀ yx yo F', 1 ≤ yo % p → yo % p ≤ p / 2 → rowchk p g ch U (yx % p) F' = true →
      F'.testBit (yo % p) = false → Goal p (yc ++ [yx, yo]) := by
    intro yx yo F' ho1 ho2 hrow hFo
    have e : yo % p - 1 + 1 = yo % p := by omega
    rcases rowchk_sound hp hU hrow (yo % p - 1) (by omega) with ⟨r', _, h0, h1, h2⟩ | hF | hlift
    · rw [e] at h2
      exact fin yx yo r' h0 h1 h2
    · rw [e, hFo] at hF
      cases hF
    · rw [e] at hlift
      have hG := hL _ hlift (yo :: yx :: yc) (by simp [hch]) (by simp; omega)
      exact Goal_perm ((List.Perm.swap yx yo yc).trans
        (List.perm_append_comm (l₁ := [yx, yo]) (l₂ := yc))) hG
  -- the case of a lift `ya` that is bad at the time `r`
  have key : ∀ ya yb, 1 ≤ ya % p → ya % p ≤ p / 2 → 1 ≤ yb % p → yb % p ≤ p / 2 →
      F.testBit (ya % p) = false → F.testBit (yb % p) = false →
      (R p (ya % p)).testBit r = false → Goal p (yc ++ [ya, yb]) := by
    intro ya yb ha1 ha2 hb1 hb2 hFa hFb hbad
    have hmem : ya % p ∈ cl p (2 ^ r) := mem_cl hr ha1 ha2 hbad
    cases hfast : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (REPv p (2 ^ r))) (PT p (2 ^ r)))
        (ONESv p (2 ^ r))) (GUARDv p (2 ^ r))) (GUARDv p (2 ^ r)) with
    | true =>
      obtain ⟨r', _, h0, h1, h2⟩ := fast_sound hU hfast (ya % p) hmem (yb % p - 1) (by omega)
      rw [show yb % p - 1 + 1 = yb % p by omega] at h2
      exact fin ya yb r' h0 h1 h2
    | false =>
      simp only [hfast, cond_false] at h
      obtain ⟨x, F', hP, hrow, hF'⟩ := iter_sound (P := fun x => x = ya % p ∨ x = yb % p) _ F h
        ⟨ya % p, hmem, Or.inl rfl⟩ (fun x hx => by rcases hx with rfl | rfl <;> assumption)
      rcases hP with rfl | rfl
      · exact row ya yb F' hb1 hb2 hrow (hF' _ (Or.inr rfl))
      · refine Goal_perm ?_ (row yb ya F' ha1 ha2 hrow (hF' _ (Or.inl rfl)))
        exact (List.Perm.swap ya yb []).append_left yc
  by_cases hb1 : (R p (y1 % p)).testBit r = true
  · by_cases hb2 : (R p (y2 % p)).testBit r = true
    · exact fin y1 y2 r hUr hb1 hb2
    · refine Goal_perm ?_ (key y2 y1 hy2.1 hy2.2.1 hy1.1 hy1.2.1 hy2.2.2 hy1.2.2 (by simpa using hb2))
      exact (List.Perm.swap y1 y2 []).append_left yc
  · exact key y1 y2 hy1.1 hy1.2.1 hy2.1 hy2.2.1 hy1.2.2 hy2.2.2 (by simpa using hb1)

theorem node_def (p : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) (ch : List ℕ) (U F : ℕ) :
    node p sub ch U F = (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F)
        (Nat.succ m)) (Nat.gcd U (2 ^ dd p))) := rfl

theorem node_sound {p k : ℕ} {sub : List ℕ → ℕ → ℕ → Bool} (hs : Sound p k sub) :
    Sound p (k + 1) (node p sub) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [node_def] at h
  obtain ⟨r, hr, hUr, h⟩ := lowbit_rec
    (F := fun v => iter (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F) hU h
  by_cases hall : ∀ y ∈ yr, (R p (y % p)).testBit r = true
  · apply witness (r := r)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r hUr y hy
    · exact good_of_R (hall y hy)
  · obtain ⟨yb, hall⟩ := not_forall.mp hall
    obtain ⟨hyb, hbad⟩ := Classical.not_imp.mp hall
    have hbad' : (R p (yb % p)).testBit r = false := by simpa using hbad
    obtain ⟨x, F', ⟨y, hy, hyx⟩, hsub, hF'⟩ := iter_sound (P := fun x => ∃ y ∈ yr, y % p = x) _ F h
      ⟨yb % p, mem_cl hr (hyr yb hyb).1 (hyr yb hyb).2.1 hbad', yb, hyb, rfl⟩
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hyr y hy).2.2)
    subst hyx
    have hG := hs (y % p :: ch) (U &&& R p (y % p)) F' hsub (y :: yc) (yr.erase y)
      (by simp [hch]) (by rw [List.length_erase_of_mem hy, hlen]; rfl)
      (by simp only [List.length_cons]; omega)
      (fun y' hy' => ⟨(hyr y' (List.mem_of_mem_erase hy')).1, (hyr y' (List.mem_of_mem_erase hy')).2.1,
        hF' _ ⟨y', List.mem_of_mem_erase hy', rfl⟩⟩)
      (lt_of_le_of_lt Nat.and_le_left hU)
      (fun r' hr' y' hy' => by
        rw [Nat.testBit_and, Bool.and_eq_true] at hr'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact good_of_R hr'.2
        · exact hgood r' hr'.1 y' hy')
    exact Goal_perm ((List.perm_middle (a := y) (l₁ := yc) (l₂ := yr.erase y)).symm.trans
      ((List.perm_cons_erase hy).symm.append_left yc)) hG

theorem rootLoop_succ (p g lo n c m F : ℕ) : rootLoop p g lo n (c + 1) (m + 1) F =
    (bif Nat.beq (R p (m + 1) % 2) 1 then rootLoop p g lo n c (m + 2) F
     else bif Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n) then
       (bif node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F then
         rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1)) else false)
     else rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1))) := rfl

theorem mod_two_of_testBit_zero {x : ℕ} (b : Bool) (h : x.testBit 0 = b) :
    Nat.beq (x % 2) 1 = b := by
  rw [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
  · have hb : b = false := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl
  · have hb : b = true := by rw [← h, h0]; rfl
    rw [h0, hb]; rfl

theorem rootLoop_sound {p g lo n : ℕ} (hS : Sound p 5 (node1 p g)) (y0 : ℕ) (ys : List ℕ)
    (hy0 : y0 % p = 1) (hlen : ys.length = 6) (hys : ∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2)
    (hR1 : (R p 1).testBit 0 = true)
    (hrange : ∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
      (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
      lo ≤ y % p ∧ y % p < lo + n) :
    ∀ c x F, rootLoop p g lo n c x F = true → 1 ≤ x → x + c = p / 2 + 1 →
      (∀ y ∈ ys, F.testBit (y % p) = false) →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false → x ≤ y % p) → Goal p (y0 :: ys) := by
  intro c
  induction c with
  | zero =>
    intro x F _ hx hxc _ hmin
    apply witness (r := 0)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hy0]; exact good_of_R hR1
    · apply good_of_R
      by_contra hb
      have h1 := hmin y hy (by simpa using hb)
      have h2 := (hys y hy).2
      omega
  | succ c ih =>
    intro x F h hx hxc hF hmin
    obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
    rw [rootLoop_succ] at h
    by_cases hodd : (R p (m + 1)).testBit 0 = true
    · rw [mod_two_of_testBit_zero true hodd, cond_true] at h
      exact ih (m + 2) F h (by omega) (by omega) hF (fun y hy hbad => by
        have h1 := hmin y hy hbad
        rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, hodd] at hbad; cases hbad
        · omega)
    · have hev : (R p (m + 1)).testBit 0 = false := by simpa using hodd
      rw [mod_two_of_testBit_zero false hev, cond_false] at h
      by_cases hex : ∃ y ∈ ys, y % p = m + 1
      · obtain ⟨y, hy, hyx⟩ := hex
        have hbady : (R p (y % p)).testBit 0 = false := by rw [hyx]; exact hev
        have hr := hrange y hy hbady (fun y' hy' hb' => by rw [hyx]; exact hmin y' hy' hb')
        rw [hyx] at hr
        have hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) = true := by
          rw [Bool.and_eq_true]
          exact ⟨Nat.ble_eq.mpr hr.1, Nat.ble_eq.mpr hr.2⟩
        rw [hb2, cond_true] at h
        cases hnode : node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F with
        | false => rw [hnode] at h; cases h
        | true =>
          have hG := hS [m + 1, 1] (R p 1 &&& R p (m + 1)) F hnode [y, y0] (ys.erase y)
            (by simp [hyx, hy0]) (by rw [List.length_erase_of_mem hy, hlen]) rfl
            (fun y' hy' => ⟨(hys y' (List.mem_of_mem_erase hy')).1,
              (hys y' (List.mem_of_mem_erase hy')).2, hF y' (List.mem_of_mem_erase hy')⟩)
            (lt_of_le_of_lt Nat.and_le_left (R_lt p 1))
            (fun r hr y' hy' => by
              rw [Nat.testBit_and, Bool.and_eq_true] at hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
              rcases hy' with rfl | rfl
              · rw [hyx]; exact good_of_R hr.2
              · rw [hy0]; exact good_of_R hr.1)
          exact Goal_perm ((List.Perm.swap y0 y (ys.erase y)).trans
            ((List.perm_cons_erase hy).symm.cons y0)) hG
      · have hex : ∀ y ∈ ys, y % p ≠ m + 1 := fun y hy e => hex ⟨y, hy, e⟩
        have hrest : rootLoop p g lo n c (m + 2) (F ||| 2 ^ (m + 1)) = true := by
          cases hb2 : (Nat.ble lo (m + 1) && Nat.blt (m + 1) (lo + n)) with
          | false => rw [hb2, cond_false] at h; exact h
          | true =>
            rw [hb2, cond_true] at h
            cases hnode : node1 p g [m + 1, 1] (R p 1 &&& R p (m + 1)) F with
            | false => rw [hnode] at h; cases h
            | true => rw [hnode, cond_true] at h; exact h
        exact ih (m + 2) _ hrest (by omega) (by omega)
          (fun y hy => by
            rw [Nat.testBit_or, hF y hy, Nat.testBit_two_pow]
            have : m + 1 ≠ y % p := fun e => hex y hy e.symm
            simp [this])
          (fun y hy hbad => by
            have h1 := hmin y hy hbad
            have h2 := hex y hy
            omega)

theorem root_def (p g lo n : ℕ) :
    root p g lo n = (Nat.beq (R p 1 % 2) 1 && rootLoop p g lo n (p / 2) 1 0) := rfl

/-- The sieve for the prime `p`: lifts of seven residues in `[1, p/2]`, one of them `1`. -/
def Sieve (p : ℕ) : Prop :=
  ∀ (y0 : ℕ) (ys : List ℕ), y0 % p = 1 → ys.length = 6 →
    (∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2) → Goal p (y0 :: ys)

theorem sieve_of_cover {p g : ℕ} (hp : 8 ≤ p) (hL : LiftOK p g)
    (hc : ∀ x, 1 ≤ x → x ≤ p / 2 → ∃ lo n, lo ≤ x ∧ x < lo + n ∧ root p g lo n = true) :
    Sieve p := by
  intro y0 ys hy0 hlen hys
  have hS : Sound p 5 (node1 p g) := node_sound (node_sound (node_sound (node4_sound hp hL)))
  have fin : ∀ lo n, root p g lo n = true →
      (∀ y ∈ ys, (R p (y % p)).testBit 0 = false →
        (∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → y % p ≤ y' % p) →
        lo ≤ y % p ∧ y % p < lo + n) → Goal p (y0 :: ys) := by
    intro lo n hroot hrange
    rw [root_def, Bool.and_eq_true] at hroot
    have hR1 : (R p 1).testBit 0 = true := by
      rw [Nat.testBit_zero, Nat.eq_of_beq_eq_true hroot.1]
      rfl
    exact rootLoop_sound hS y0 ys hy0 hlen hys hR1 hrange (p / 2) 1 0 hroot.2 le_rfl (by omega)
      (fun _ _ => Nat.zero_testBit _) (fun y' hy' _ => (hys y' hy').1)
  by_cases hex : ∃ x, ∃ y ∈ ys, (R p (y % p)).testBit 0 = false ∧ y % p = x
  · classical
    obtain ⟨y, hy, hbad, hyx⟩ := Nat.find_spec hex
    have hmin : ∀ y' ∈ ys, (R p (y' % p)).testBit 0 = false → Nat.find hex ≤ y' % p :=
      fun y' hy' hb' => Nat.find_min' hex ⟨y', hy', hb', rfl⟩
    obtain ⟨lo, n, hlo, hhi, hroot⟩ := hc (Nat.find hex) (by rw [← hyx]; exact (hys y hy).1)
      (by rw [← hyx]; exact (hys y hy).2)
    refine fin lo n hroot (fun y' hy' hb' hmin' => ?_)
    have h1 := hmin y' hy' hb'
    have h2 := hmin' y hy hbad
    rw [hyx] at h2
    have h3 : y' % p = Nat.find hex := le_antisymm h2 h1
    rw [h3]
    exact ⟨hlo, hhi⟩
  · obtain ⟨lo, n, _, _, hroot⟩ := hc 1 le_rfl (by omega)
    refine fin lo n hroot (fun y' hy' hb' _ => ?_)
    exact absurd ⟨y' % p, y', hy', hb', rfl⟩ hex

/- ## Soundness of the lift check -/

theorem okb_iff {p L o m : ℕ} : okb p L o m = true ↔
    L * p ≤ 8 * ((L * m + p * o) % (L * p)) ∧ 8 * ((L * m + p * o) % (L * p)) ≤ 7 * (L * p) := by
  show (Nat.ble (L * p) (8 * ((L * m + p * o) % (L * p))) &&
    Nat.ble (8 * ((L * m + p * o) % (L * p))) (7 * (L * p))) = true ↔ _
  simp [Nat.ble_eq]

/-- A good residue at level `L` (with `L K = 8`) gives the lonely time `K (L α + p β) / (8p)`. -/
theorem okb_In {p L K α β y : ℕ} (hL : 0 < L) (hLK : L * K = 8)
    (h : okb p L (β * (y % L) % L) (α * (y % p) % p) = true) :
    In p (K * (L * α + p * β)) y := by
  obtain ⟨h1, h2⟩ := okb_iff.mp h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * (y % p) % p) + p * (β * (y % L) % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * (y % p) % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have e2 : p * β * y % (L * p) = p * (β * (y % L) % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod (L * α * y), e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  unfold In
  rw [hfin]
  constructor
  · have h3 : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left h3 hL
  · have h3 : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]
      exact h2
    exact Nat.le_of_mul_le_mul_left h3 hL

theorem rowl_def (p g L o t : ℕ) : rowl p g L o t =
    (bif Nat.beq (g ^ dl p g t % p) t then (BASE p g L o >>> dl p g t) % 2 ^ (p - 1) else 0) := rfl

theorem BASE_def (p g L o : ℕ) :
    BASE p g L o = bitsR (fun k => okb p L o (g ^ k % p)) (2 * (p - 1)) := rfl

theorem rowl_lt (p g L o t : ℕ) : rowl p g L o t < 2 ^ (p - 1) := by
  rw [rowl_def]
  cases Nat.beq (g ^ dl p g t % p) t
  · exact Nat.two_pow_pos _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rowl_spec {p g L o t i : ℕ} (h : (rowl p g L o t).testBit i = true) :
    okb p L o ((g ^ i % p) * t % p) = true := by
  rw [rowl_def] at h
  cases hb : Nat.beq (g ^ dl p g t % p) t with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb, cond_true, Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight, BASE_def,
      testBit_bitsR, Bool.and_eq_true] at h
    have ht : g ^ dl p g t % p = t := Nat.eq_of_beq_eq_true hb
    have e : g ^ (dl p g t + i) % p = (g ^ i % p) * t % p := by
      rw [Nat.pow_add, Nat.mul_comm, Nat.mul_mod, ht]
    rw [← e]
    exact h.2.2

theorem SEL_def (p c b i : ℕ) :
    SEL p c b i = slotsR p (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) 128 := rfl

theorem testBit_SEL {p c b i q a : ℕ} (hc : c < 2 ^ p) (hq : q < 128) (ha : a < p) :
    (SEL p c b i).testBit (p * q + a) = (Nat.beq ((q >>> i) % 2) b && c.testBit a) := by
  have hbd : ∀ q' < 128, (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) q' < 2 ^ p := by
    intro q' _
    show (bif Nat.beq ((q' >>> i) % 2) b then c else 0) < 2 ^ p
    cases Nat.beq ((q' >>> i) % 2) b
    · exact Nat.two_pow_pos p
    · exact hc
  rw [SEL_def, testBit_slotsR hbd q a hq ha]
  cases Nat.beq ((q >>> i) % 2) b <;> simp

theorem V_def (p g L o0 o1 t i : ℕ) : V p g L o0 o1 t i =
    ((rowl p g L o0 t * REPl p) &&& SEL p (2 ^ (p - 1) - 1) 0 i) |||
      ((rowl p g L o1 t * REPl p) &&& SEL p (2 ^ (p - 1) - 1) 1 i) := rfl

theorem REPl_def (p : ℕ) : REPl p = rep p 128 := rfl
theorem ONESl_def (p : ℕ) : ONESl p = REPl p * (2 ^ (p - 1) - 1) := rfl
theorem GUARDl_def (p : ℕ) : GUARDl p = REPl p * 2 ^ (p - 1) := rfl

theorem data_lt (p : ℕ) : 2 ^ (p - 1) - 1 < 2 ^ p :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

theorem V_spec {p g L o0 o1 t i q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p)
    (h : (V p g L o0 o1 t i).testBit (p * q + a) = true) :
    okb p L (if (q >>> i) % 2 = 1 then o1 else o0) ((g ^ a % p) * t % p) = true := by
  have hrl : ∀ o, rowl p g L o t < 2 ^ p := fun o =>
    lt_of_lt_of_le (rowl_lt p g L o t) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  rw [V_def, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_and, Bool.and_eq_true, REPl_def, testBit_mul_rep (by omega) (hrl o0) q a hq ha,
      testBit_SEL (data_lt p) hq ha, Bool.and_eq_true] at h
    have h0 : (q >>> i) % 2 = 0 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_neg (by omega)]
    exact rowl_spec h.1
  · rw [Nat.testBit_and, Bool.and_eq_true, REPl_def, testBit_mul_rep (by omega) (hrl o1) q a hq ha,
      testBit_SEL (data_lt p) hq ha, Bool.and_eq_true] at h
    have h1 : (q >>> i) % 2 = 1 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_pos h1]
    exact rowl_spec h.1

theorem andV_cons (p g L β t : ℕ) (ts : List ℕ) (d : ℕ) (ds : List ℕ) (i : ℕ) :
    andV p g L β (t :: ts) (d :: ds) i =
      V p g L (β * d % L) (β * (d + L / 2) % L) t i &&& andV p g L β ts ds (i + 1) := rfl

theorem ONESl_lt {p : ℕ} (hp : 1 ≤ p) : ONESl p < 2 ^ (p * 128) := by
  rw [ONESl_def, REPl_def, Nat.mul_comm]
  exact mul_rep_lt (by omega) (data_lt p)

theorem ONESl_guard {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (ONESl p).testBit (p * q + (p - 1)) = false := by
  rw [ONESl_def, REPl_def, Nat.mul_comm, testBit_mul_rep (by omega) (data_lt p) q (p - 1) hq (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

theorem andV_lt {p g L β : ℕ} (hp : 1 ≤ p) : ∀ (ts ds : List ℕ) (i : ℕ),
    andV p g L β ts ds i < 2 ^ (p * 128) := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ONESl_lt hp
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ONESl_lt hp
    | cons d ds => rw [andV_cons]; exact lt_of_le_of_lt Nat.and_le_right (ih ds (i + 1))

theorem andV_guard {p g L β q : ℕ} (hp : 1 ≤ p) (hq : q < 128) : ∀ (ts ds : List ℕ) (i : ℕ),
    (andV p g L β ts ds i).testBit (p * q + (p - 1)) = false := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ONESl_guard hp hq
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ONESl_guard hp hq
    | cons d ds => rw [andV_cons, Nat.testBit_and, ih ds (i + 1), Bool.and_false]

theorem andV_spec {p g L β q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p) :
    ∀ (ts ds : List ℕ) (i : ℕ), (andV p g L β ts ds i).testBit (p * q + a) = true →
      ts.length ≤ ds.length → ∀ j < ts.length,
      okb p L (β * (ds.getD j 0 + L / 2 * ((q >>> (i + j)) % 2)) % L)
        ((g ^ a % p) * ts.getD j 0 % p) = true := by
  intro ts
  induction ts with
  | nil => intro ds i _ _ j hj; simp at hj
  | cons t ts ih =>
    intro ds i h hlen j hj
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      rw [andV_cons, Nat.testBit_and, Bool.and_eq_true] at h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have hv := V_spec hp hq ha h.1
        simp only [List.getD_cons_zero, Nat.add_zero]
        rcases Nat.mod_two_eq_zero_or_one (q >>> i) with hb | hb
        · rw [hb] at hv ⊢
          simpa using hv
        · rw [hb] at hv ⊢
          simpa using hv
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h1 := ih ds (i + 1) h.2 (by simpa using hlen) j' (by simpa using hj)
        simp only [List.getD_cons_succ]
        rw [show i + (j' + 1) = i + 1 + j' by omega]
        exact h1

theorem NZ_def (p X : ℕ) : NZ p X = (X + ONESl p) &&& GUARDl p := rfl

theorem GUARDl_bit {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (GUARDl p).testBit (p * q + (p - 1)) = true := by
  have h1 := testBit_guard (D := p - 1) (n := 128) hq
  rw [show p - 1 + 1 = p by omega] at h1
  rw [GUARDl_def, REPl_def]
  exact h1

theorem GUARDl_lt {p : ℕ} (hp : 1 ≤ p) : GUARDl p < 2 ^ (p * 128) := by
  rw [GUARDl_def, REPl_def, Nat.mul_comm]
  exact mul_rep_lt (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem NZ_spec {p X q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (hX : X < 2 ^ (p * 128))
    (hg : ∀ q' < 128, X.testBit (p * q' + (p - 1)) = false)
    (h : (NZ p X).testBit (p * q + (p - 1)) = true) : ∃ a < p - 1, X.testBit (p * q + a) = true := by
  rw [NZ_def, Nat.testBit_and, Bool.and_eq_true] at h
  have h1 := h.1
  rw [ONESl_def, REPl_def] at h1
  have e : p - 1 + 1 = p := by omega
  have h2 := nz_block (D := p - 1) (n := 128) (X := X) (by rw [e]; exact hX)
    (by intro b hb; rw [e]; exact hg b hb) hq (by rw [e]; exact h1)
  rw [e] at h2
  exact h2

theorem bit_def (q i : ℕ) : bit q i = (q >>> i) % 2 := rfl

/-- The number with the binary digits `f 0, …, f 6`. -/
def pat (f : ℕ → ℕ) : ℕ := f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6

theorem pat_lt {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) : pat f < 128 := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  unfold pat
  omega

theorem bit_pat {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) (j : ℕ) (hj : j < 7) : bit (pat f) j = f j := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  rw [bit_def, Nat.shiftRight_eq_div_pow]
  unfold pat
  interval_cases j <;> norm_num <;> omega

theorem bit_lt (q i : ℕ) : bit q i < 2 := Nat.mod_lt _ (by norm_num)

theorem bit_compl {q i : ℕ} (hq : q < 128) (hi : i < 7) : bit (127 - q) i = 1 - bit q i := by
  rw [bit_def, bit_def, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> norm_num <;> omega

theorem bit_eq_zero_iff (x i : ℕ) : bit x i = 0 ↔ x.testBit i = false := by
  rw [bit_def, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : ¬ (x / 2 ^ i % 2 = 1) := by simpa using h
    omega

theorem bit_or_zero {q b i : ℕ} (h1 : bit q i = 0) (h2 : bit b i = 0) : bit (q ||| b) i = 0 := by
  rw [bit_eq_zero_iff] at h1 h2 ⊢
  rw [Nat.testBit_or, h1, h2]
  rfl

theorem VALID2_def (p : ℕ) : VALID2 p = slotsR p (fun q =>
    bif (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6)
    then 2 ^ (p - 1) else 0) 128 := rfl

theorem VALID2_bd (p : ℕ) (hp : 1 ≤ p) : ∀ q' < 128, (fun q =>
    bif (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6)
    then 2 ^ (p - 1) else 0) q' < 2 ^ p := by
  intro q' _
  show (bif (Nat.ble 2 (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) &&
      Nat.ble (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) 6)
    then 2 ^ (p - 1) else 0) < 2 ^ p
  cases (Nat.ble 2 (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) &&
      Nat.ble (bit q' 0 + bit q' 1 + bit q' 2 + bit q' 3 + bit q' 4 + bit q' 5 + bit q' 6) 6)
  · exact Nat.two_pow_pos p
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem VALID2_lt {p : ℕ} (hp : 1 ≤ p) : VALID2 p < 2 ^ (p * 128) := by
  rw [VALID2_def]
  exact slotsR_lt (VALID2_bd p hp)

theorem VALID2_spec {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128)
    (h2 : 2 ≤ bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6)
    (h6 : bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6 ≤ 6) :
    (VALID2 p).testBit (p * q + (p - 1)) = true := by
  rw [VALID2_def, testBit_slotsR (VALID2_bd p hp) q (p - 1) hq (by omega)]
  have h : (Nat.ble 2 (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) &&
      Nat.ble (bit q 0 + bit q 1 + bit q 2 + bit q 3 + bit q 4 + bit q 5 + bit q 6) 6) = true := by
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h2, Nat.ble_eq.mpr h6⟩
  rw [h, cond_true, Nat.testBit_two_pow_self]

theorem vzs_def (p z i acc : ℕ) : vzs p z i acc =
    (bif Nat.beq (bit z i) 1 then acc &&& SEL p (2 ^ (p - 1)) 1 i else acc) := rfl

theorem vzs_le (p z i acc : ℕ) : vzs p z i acc ≤ acc := by
  rw [vzs_def]
  cases Nat.beq (bit z i) 1
  · exact le_rfl
  · exact Nat.and_le_left

theorem vzs_bit {p z i acc q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (vzs p z i acc).testBit (p * q + (p - 1)) =
      (acc.testBit (p * q + (p - 1)) && (!(Nat.beq (bit z i) 1) || Nat.beq (bit q i) 1)) := by
  rw [vzs_def]
  cases hz : Nat.beq (bit z i) 1
  · simp
  · rw [cond_true, Nat.testBit_and, testBit_SEL (Nat.pow_lt_pow_right (by norm_num) (by omega)) hq
      (by omega), Nat.testBit_two_pow_self, ← bit_def]
    simp

theorem VZ_def (p z : ℕ) : VZ p z = GUARDl p ^^^ vzs p z 6 (vzs p z 5 (vzs p z 4 (vzs p z 3
    (vzs p z 2 (vzs p z 1 (vzs p z 0 (GUARDl p))))))) := rfl

theorem VZ_lt {p : ℕ} (hp : 1 ≤ p) (z : ℕ) : VZ p z < 2 ^ (p * 128) := by
  rw [VZ_def]
  refine Nat.xor_lt_two_pow (GUARDl_lt hp) (lt_of_le_of_lt ?_ (GUARDl_lt hp))
  exact (vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans
    ((vzs_le _ _ _ _).trans ((vzs_le _ _ _ _).trans (vzs_le _ _ _ _))))))

theorem VZ_spec {p z q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (h : ∃ i < 7, bit z i = 1 ∧ bit q i = 0) :
    (VZ p z).testBit (p * q + (p - 1)) = true := by
  obtain ⟨i, hi, hz, hqi⟩ := h
  have hz' : Nat.beq (bit z i) 1 = true := by rw [hz]; rfl
  have hq' : Nat.beq (bit q i) 1 = false := by rw [hqi]; rfl
  rw [VZ_def, Nat.testBit_xor, GUARDl_bit hp hq]
  simp only [vzs_bit hp hq, GUARDl_bit hp hq]
  interval_cases i <;> simp [hz', hq']

theorem dg_eq (q b i : ℕ) (acc : List ℕ) : dg q b i acc = (bit q i + 2 * bit b i) :: acc := by
  show Nat.rec (motive := fun _ => List ℕ) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (bit q i + 2 * bit b i) = _
  cases (bit q i + 2 * bit b i) <;> rfl

theorem digs_eq (q b : ℕ) : digs q b = [bit q 0 + 2 * bit b 0, bit q 1 + 2 * bit b 1,
    bit q 2 + 2 * bit b 2, bit q 3 + 2 * bit b 3, bit q 4 + 2 * bit b 4, bit q 5 + 2 * bit b 5,
    bit q 6 + 2 * bit b 6] := by
  show dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 [])))))) = _
  simp only [dg_eq]

theorem digs_getD (q b j : ℕ) (hj : j < 7) : (digs q b).getD j 0 = bit q j + 2 * bit b j := by
  rw [digs_eq]
  interval_cases j <;> rfl

theorem digs_length (q b : ℕ) : (digs q b).length = 7 := by rw [digs_eq]; rfl

theorem lift8_def (p g : ℕ) (ts : List ℕ) (q b : ℕ) : lift8 p g ts q b =
    Nat.beq (VZ p (127 - (q ||| b)) &&& (NZ p (andV p g 8 1 ts (digs q b) 0) |||
      NZ p (andV p g 8 3 ts (digs q b) 0))) (VZ p (127 - (q ||| b))) := rfl

theorem lift4_def (p g : ℕ) (ts : List ℕ) (q : ℕ) : lift4 p g ts q =
    allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (lift8 p g ts q 0)
      (fun m _ => lift8 p g ts q (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129
      (VZ p (127 - q) ^^^ (VZ p (127 - q) &&& NZ p (andV p g 4 1 ts (digs q 0) 0))) := rfl

theorem liftCheck_def (p g : ℕ) (ts : List ℕ) : liftCheck p g ts =
    allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (lift4 p g ts 0)
      (fun m _ => lift4 p g ts (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129
      (VALID2 p ^^^ (VALID2 p &&& NZ p (andV p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))) := rfl

theorem force_eq (f : ℕ → Bool) (x : ℕ) :
    Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x = f x := by
  cases x <;> rfl

/-- A valid pattern that the level does not settle is passed on to the next level. -/
theorem resid {p : ℕ} (hp : 8 ≤ p) {VAL N : ℕ} {f : ℕ → Bool} {q : ℕ} (hq : q < 128)
    (hVlt : VAL < 2 ^ (p * 128)) (hV : VAL.testBit (p * q + (p - 1)) = true)
    (hN : N.testBit (p * q + (p - 1)) = false)
    (h : allLow (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (f 0)
      (fun m _ => f (Nat.succ m)) (idx p (vz / 2 ^ (p - 1)))) 129 (VAL ^^^ (VAL &&& N)) = true) :
    f q = true := by
  have hlt : VAL ^^^ (VAL &&& N) < 2 ^ (p * 128) :=
    Nat.xor_lt_two_pow hVlt (lt_of_le_of_lt Nat.and_le_left hVlt)
  have hbit : (VAL ^^^ (VAL &&& N)).testBit (p * q + (p - 1)) = true := by
    rw [Nat.testBit_xor, Nat.testBit_and, hV, hN]
    rfl
  have h1 := allLow_spec _ _ h hlt _ hbit
  have e1 : 2 ^ (p * q + (p - 1)) / 2 ^ (p - 1) = (2 ^ p) ^ q := by
    rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
  have hq2 : q + 1 < 2 ^ p := by
    have : 2 ^ 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  simp only [e1, idx_pow p q (by omega) hq2, force_eq] at h1
  exact h1

theorem list7 {l : List ℕ} (h : l.length = 7) : ∃ a b c d e f g, l = [a, b, c, d, e, f, g] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl⟩
    | (simp at h)

theorem liftCheck_sound {p g : ℕ} (hp : 8 ≤ p) : LiftOK p g := by
  intro ts hl ys hmap hlen hcond
  have hp1 : 1 ≤ p := by omega
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ := list7 hlen
  subst hmap
  obtain ⟨c2, hc2d⟩ : ∃ c2 : ℕ → ℕ, c2 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := ⟨_, rfl⟩
  obtain ⟨c4, hc4d⟩ : ∃ c4 : ℕ → ℕ, c4 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨c8, hc8d⟩ : ∃ c8 : ℕ → ℕ, c8 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 / 4 :=
    ⟨_, rfl⟩
  have hc2 : ∀ j < 7, c2 j < 2 := fun j _ => by rw [hc2d]; exact Nat.mod_lt _ (by norm_num)
  have hc4 : ∀ j < 7, c4 j < 2 := fun j _ => by rw [hc4d]; show _ % 4 / 2 < 2; omega
  have hc8 : ∀ j < 7, c8 j < 2 := fun j _ => by rw [hc8d]; show _ % 8 / 4 < 2; omega
  have hq := pat_lt hc2
  have hb := pat_lt hc4
  have hd := pat_lt hc8
  have hbq := bit_pat hc2
  have hbb := bit_pat hc4
  have hbd := bit_pat hc8
  have hts : ∀ j < 7, (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]).getD j 0 =
      [y0, y1, y2, y3, y4, y5, y6].getD j 0 % p := by
    intro j hj
    interval_cases j <;> rfl
  -- a set bit of the AND at some level gives a lonely time
  have fin : ∀ (L K β a : ℕ) (ds : List ℕ) (pt : ℕ), 0 < L → L * K = 8 → pt < 128 → a < p →
      ds.length = 7 →
      (∀ j < 7, β * (ds.getD j 0 + L / 2 * bit pt j) % L =
        β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % L) % L) →
      (andV p g L β (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]) ds 0).testBit
        (p * pt + a) = true → ∃ s, ∀ y ∈ [y0, y1, y2, y3, y4, y5, y6], In p s y := by
    intro L K β a ds pt hL hLK hpt ha hdl hcls hbit
    refine ⟨K * (L * (g ^ a % p) + p * β), fun y hy => ?_⟩
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hj7 : j < 7 := by simpa using hj
    have h1 := andV_spec hp1 hpt ha _ ds 0 hbit (by simp [hdl]) j (by simpa using hj7)
    rw [Nat.zero_add, ← bit_def, hcls j hj7, hts j hj7, List.getD_eq_getElem _ _ hj, hjy] at h1
    exact okb_In hL hLK h1
  obtain ⟨hsum, y8, hy8, h8⟩ := hcond
  obtain ⟨i8, hi8, hi8y⟩ := List.getElem_of_mem hy8
  have hi7 : i8 < 7 := by simpa using hi8
  have hy8' : [y0, y1, y2, y3, y4, y5, y6].getD i8 0 % 8 = 0 := by
    rw [List.getD_eq_getElem _ _ hi8, hi8y]; exact h8
  have hz2 : c2 i8 = 0 := by rw [hc2d]; show _ % 2 = 0; omega
  have hz4 : c4 i8 = 0 := by rw [hc4d]; show _ % 4 / 2 = 0; omega
  have hz8 : c8 i8 = 0 := by rw [hc8d]; show _ % 8 / 4 = 0; omega
  have hsum2 : 2 ≤ bit (pat c2) 0 + bit (pat c2) 1 + bit (pat c2) 2 + bit (pat c2) 3 +
      bit (pat c2) 4 + bit (pat c2) 5 + bit (pat c2) 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num), hc2d]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
    show 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2 + y5 % 2 + y6 % 2
    omega
  have hsum6 : bit (pat c2) 0 + bit (pat c2) 1 + bit (pat c2) 2 + bit (pat c2) 3 +
      bit (pat c2) 4 + bit (pat c2) 5 + bit (pat c2) 6 ≤ 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num)]
    have e0 := hc2 0 (by norm_num); have e1 := hc2 1 (by norm_num); have e2 := hc2 2 (by norm_num)
    have e3 := hc2 3 (by norm_num); have e4 := hc2 4 (by norm_num); have e5 := hc2 5 (by norm_num)
    have e6 := hc2 6 (by norm_num)
    interval_cases i8 <;> omega
  -- the residue classes mod 2, 4, 8 from the patterns
  have hcl2 : ∀ j < 7, c2 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := fun j _ => by rw [hc2d]
  have hcl4 : ∀ j < 7, c2 j + 2 * c4 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 := fun j _ => by
    rw [hc2d, hc4d]; show _ % 2 + 2 * (_ % 4 / 2) = _ % 4; omega
  have hcl8 : ∀ j < 7, c2 j + 2 * c4 j + 4 * c8 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 :=
    fun j _ => by
      rw [hc2d, hc4d, hc8d]; show _ % 2 + 2 * (_ % 4 / 2) + 4 * (_ % 8 / 4) = _ % 8; omega
  have hbit0 : ∀ j, bit 0 j = 0 := fun j => by rw [bit_def]; simp
  rw [liftCheck_def] at hl
  by_cases hN2 : (NZ p (andV p g 2 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      [0, 0, 0, 0, 0, 0, 0] 0)).testBit (p * pat c2 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hq (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN2
    refine fin 2 4 1 a _ (pat c2) (by norm_num) (by norm_num) hq (by omega) rfl (fun j hj => ?_) hbit
    have e : [0, 0, 0, 0, 0, 0, 0].getD j 0 = 0 := by interval_cases j <;> rfl
    rw [e, hbq j hj, hcl2 j hj]
    norm_num
  have h4 := resid hp hq (VALID2_lt hp1) (VALID2_spec hp1 hq hsum2 hsum6) (by simpa using hN2) hl
  rw [lift4_def] at h4
  have hzq : bit (pat c2) i8 = 0 := by rw [hbq i8 hi7]; exact hz2
  have hzb : bit (pat c4) i8 = 0 := by rw [hbb i8 hi7]; exact hz4
  have hzd : bit (pat c8) i8 = 0 := by rw [hbd i8 hi7]; exact hz8
  by_cases hN4 : (NZ p (andV p g 4 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      (digs (pat c2) 0) 0)).testBit (p * pat c4 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hb (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN4
    refine fin 4 2 1 a _ (pat c4) (by norm_num) (by norm_num) hb (by omega) (digs_length _ _)
      (fun j hj => ?_) hbit
    rw [digs_getD _ _ j hj, hbit0, hbq j hj, hbb j hj, ← hcl4 j hj]
    norm_num
  have h8 := resid hp hb (VZ_lt hp1 _)
    (VZ_spec hp1 hb ⟨i8, hi7, by rw [bit_compl hq hi7, hzq], hzb⟩) (by simpa using hN4) h4
  rw [lift8_def] at h8
  have heq := Nat.eq_of_beq_eq_true h8
  have hqb : pat c2 ||| pat c4 < 128 := Nat.or_lt_two_pow (n := 7) hq hb
  have hVd : (VZ p (127 - (pat c2 ||| pat c4))).testBit (p * pat c8 + (p - 1)) = true :=
    VZ_spec hp1 hd ⟨i8, hi7, by rw [bit_compl hqb hi7, bit_or_zero hzq hzb], hzd⟩
  have hor := congrArg (fun z => z.testBit (p * pat c8 + (p - 1))) heq
  simp only [Nat.testBit_and, hVd, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hor
  have cls8 : ∀ β j, j < 7 → β * ((digs (pat c2) (pat c4)).getD j 0 + 8 / 2 * bit (pat c8) j) % 8 =
      β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8) % 8 := by
    intro β j hj
    rw [digs_getD _ _ j hj, hbq j hj, hbb j hj, hbd j hj, ← hcl8 j hj]
  rcases hor with hN | hN
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hd (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN
    exact fin 8 1 1 a _ (pat c8) (by norm_num) (by norm_num) hd (by omega) (digs_length _ _)
      (cls8 1) hbit
  · obtain ⟨a, ha, hbit⟩ := NZ_spec hp1 hd (andV_lt hp1 _ _ _) (fun q' hq' => andV_guard hp1 hq' _ _ _) hN
    exact fin 8 1 3 a _ (pat c8) (by norm_num) (by norm_num) hd (by omega) (digs_length _ _)
      (cls8 3) hbit

/- ## From the sieves to the step -/

theorem dist_ge (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 8 ≤ f) (h2 : f ≤ 7 / 8) :
    (1 : ℝ) / 8 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

/-- A residue `s x mod 8p` in `[p, 7p]` makes `s / (8p)` a lonely time for the speed `x`. -/
theorem lonely {p s x : ℕ} (hp : 0 < p) (h : In p s x) :
    (1 : ℝ) / 8 ≤ dist ((((s : ℝ) / ((8 * p : ℕ) : ℝ)) * (x : ℝ) : ℝ) : UnitAddCircle) 0 := by
  obtain ⟨h1, h2⟩ := h
  have hN : (0 : ℝ) < ((8 * p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 8 * p)
  have hdm : ((s : ℝ) * x) = ((8 * p : ℕ) : ℝ) * ((s * x / (8 * p) : ℕ) : ℝ) +
      ((s * x % (8 * p) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * x) (8 * p)).symm
  have h1' : (p : ℝ) ≤ ((s * x % (8 * p) : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((s * x % (8 * p) : ℕ) : ℝ) ≤ 7 * (p : ℝ) := by exact_mod_cast h2
  have hN8 : ((8 * p : ℕ) : ℝ) = 8 * (p : ℝ) := by push_cast; ring
  refine dist_ge _ ((s * x / (8 * p) : ℕ) : ℤ)
    (((s * x % (8 * p) : ℕ) : ℝ) / ((8 * p : ℕ) : ℝ)) ?_ ?_ ?_
  · rw [Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN, hN8]
    linarith
  · rw [div_le_iff₀ hN, hN8]
    linarith

theorem sum_eq_mul {N a b k : ℕ} (hk : a + b = N * k) (ha : 0 < a) (ha' : a < N)
    (hb : b < N) : a + b = N := by
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 1 with h0 | h0
    · have : k = 0 := by omega
      subst this
      omega
    · rcases Nat.lt_or_ge k 2 with h3 | h3
      · omega
      · have : N * 2 ≤ N * k := Nat.mul_le_mul_left _ h3
        omega
  subst hk1
  omega

theorem In_neg {p s m : ℕ} (hp : 0 < p) (h : In p s ((8 * p - 1) * m)) : In p s m := by
  obtain ⟨h1, h2⟩ := h
  have hsum : (s * ((8 * p - 1) * m) + s * m) % (8 * p) = 0 := by
    have h8 : 8 * p - 1 + 1 = 8 * p := by omega
    have e : s * ((8 * p - 1) * m) + s * m = 8 * p * (s * m) := by
      calc s * ((8 * p - 1) * m) + s * m = (8 * p - 1 + 1) * (s * m) := by ring
        _ = 8 * p * (s * m) := by rw [h8]
    rw [e]
    exact Nat.mul_mod_right _ _
  have hb := Nat.mod_lt (s * m) (by omega : 0 < 8 * p)
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul hk (by omega) (by omega) hb
  unfold In
  omega

theorem neg_mod {p m : ℕ} (hp : 0 < p) (hm : m % p ≠ 0) :
    ((8 * p - 1) * m) % p = p - m % p := by
  have hsum : ((8 * p - 1) * m + m) % p = 0 := by
    have h8 : 8 * p - 1 + 1 = 8 * p := by omega
    have e : (8 * p - 1) * m + m = p * (8 * m) := by
      calc (8 * p - 1) * m + m = (8 * p - 1 + 1) * m := by ring
        _ = p * (8 * m) := by rw [h8]; ring
    rw [e]
    exact Nat.mul_mod_right _ _
  have h1 := Nat.mod_lt ((8 * p - 1) * m) hp
  have h2 := Nat.mod_lt m hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have h3 := sum_eq_mul (by rw [Nat.add_comm]; exact hk) (by omega) h2 h1
  omega

/-- Scaling by a unit mod `8p` and folding signs reduce speeds not divisible by `p` to the sieve. -/
theorem norm_prime {p : ℕ} (hP : p.Prime) (h7 : 7 < p) (hS : Sieve p) (w : Fin 7 → ℕ)
    (hnd : ∀ i, ¬ p ∣ w i) (h2 : 2 ≤ ∑ i, w i % 2) (h8 : ∃ i, w i % 8 = 0) :
    ∃ s, ∀ i, In p s (w i) := by
  have hp0 : 0 < p := by omega
  have hco : Nat.Coprime p 8 := by
    have h2' : Nat.Coprime p 2 := (Nat.coprime_primes hP Nat.prime_two).mpr (by omega)
    have : Nat.Coprime p (2 ^ 3) := Nat.Coprime.pow_right 3 h2'
    simpa using this
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hP).mpr (hnd 0)).symm hP.one_lt
  obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hco v 1
  have hu1' : u % p = v % p := hu1
  have hu8 : u % 8 = 1 := hu2
  have hb0 : u * w 0 % p = 1 := by
    rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := fun h => by
    have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
    omega
  have hbne : ∀ i, u * w i % p ≠ 0 := fun i h =>
    (Nat.Prime.not_dvd_mul hP hpu (hnd i)) (Nat.dvd_of_mod_eq_zero h)
  have hu2' : u % 2 = 1 := by omega
  obtain ⟨z, hzdef⟩ : ∃ z : Fin 7 → ℕ, z = fun i =>
      if u * w i % p ≤ p / 2 then u * w i else (8 * p - 1) * (u * w i) := ⟨_, rfl⟩
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ p / 2 ∧ z i % 2 = w i % 2 ∧
      (w i % 8 = 0 → z i % 8 = 0) ∧ (∀ s, In p s (z i) → In p (s * u) (w i)) := by
    intro i
    have hlt := Nat.mod_lt (u * w i) hp0
    have hne := hbne i
    have hodd : p % 2 = 1 := by
      rcases hP.eq_two_or_odd with h | h <;> omega
    have e2 : u * w i % 2 = w i % 2 := by
      rw [Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    have e8 : w i % 8 = 0 → u * w i % 8 = 0 := by
      intro h
      rw [Nat.mul_mod, h, Nat.mul_zero]
    by_cases hc : u * w i % p ≤ p / 2
    · have hzi : z i = u * w i := by rw [hzdef]; exact if_pos hc
      rw [hzi]
      refine ⟨by omega, hc, e2, e8, ?_⟩
      intro s hs
      unfold In at hs ⊢
      rw [Nat.mul_assoc]
      exact hs
    · have hzi : z i = (8 * p - 1) * (u * w i) := by rw [hzdef]; exact if_neg hc
      rw [hzi]
      have hm := neg_mod hp0 hne
      refine ⟨by rw [hm]; omega, by rw [hm]; omega, ?_, ?_, ?_⟩
      · have h1 : (8 * p - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, h1, Nat.one_mul, Nat.mod_mod]
        exact e2
      · intro h
        rw [Nat.mul_mod, e8 h, Nat.mul_zero]
      · intro s hs
        have h3 := In_neg hp0 hs
        unfold In at h3 ⊢
        rw [Nat.mul_assoc]
        exact h3
  have hz0 : z 0 % p = 1 := by
    have : z 0 = u * w 0 := by rw [hzdef]; exact if_pos (by rw [hb0]; omega)
    rw [this]
    exact hb0
  have hG := hS (z 0) (List.ofFn (fun i : Fin 6 => z i.succ)) hz0 (by simp) (fun y hy => by
    have hy' : ∃ i : Fin 6, z i.succ = y := by
      rw [List.mem_ofFn] at hy
      exact hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨(hz _).1, (hz _).2.1⟩)
  have hlist : z 0 :: List.ofFn (fun i : Fin 6 => z i.succ) = List.ofFn z :=
    (List.ofFn_succ (f := z)).symm
  rw [hlist] at hG
  have hmem : ∀ i, z i ∈ List.ofFn z := fun i => by
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hcond : Cond (List.ofFn z) := by
    refine ⟨?_, ?_⟩
    · have e : ((List.ofFn z).map (· % 2)).sum = ∑ i, z i % 2 := by
        rw [List.map_ofFn, List.sum_ofFn]
        rfl
      rw [e]
      calc 2 ≤ ∑ i, w i % 2 := h2
        _ = ∑ i, z i % 2 := Finset.sum_congr rfl (fun i _ => ((hz i).2.2.1).symm)
    · obtain ⟨i, hi⟩ := h8
      exact ⟨z i, hmem i, (hz i).2.2.2.1 hi⟩
  obtain ⟨s, hs⟩ := hG hcond
  exact ⟨s * u, fun i => (hz i).2.2.2.2 s (hs (z i) (hmem i))⟩

theorem amgm7 (x : Fin 7 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 7) ^ 7 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 7 => (1 : ℝ) / 7) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 7, (1 : ℝ) / 7 * x i = (∑ i, x i) / 7 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 7)) ^ 7 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 7

/-- The primes of the sieve. -/
def PL : List ℕ := [31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

theorem PL_prime : ∀ p ∈ PL, p.Prime ∧ 7 < p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by norm_num, by norm_num⟩

/-- The step, from the sieves of all the primes of the list. -/
theorem main_of_sieves (hS : ∀ p ∈ PL, Sieve p) (w : Fin 7 → ℕ) (hpos : ∀ i, 0 < w i)
    (herase : ∀ i₀ : Fin 7, (Finset.univ.erase i₀).gcd w = 1)
    (hsmall : ∀ j : ℕ, 2 ≤ j → j ≤ 8 → ∃ i : Fin 7, j ∣ w i)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 7, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((7 + 1 : ℕ) : ℝ) := by
  have hodd : ∃ i j : Fin 7, i ≠ j ∧ ¬ 2 ∣ w i ∧ ¬ 2 ∣ w j := by
    have key : ∀ i₀ : Fin 7, ∃ j, j ≠ i₀ ∧ ¬ 2 ∣ w j := by
      intro i₀
      by_contra hcon
      have hall : ∀ j, j ≠ i₀ → 2 ∣ w j := fun j hj => by
        by_contra hd
        exact hcon ⟨j, hj, hd⟩
      have h1 : 2 ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hall j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have h2 : 2 ≤ ∑ i, w i % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hodd
    have h1 := Finset.add_le_sum (f := fun i => w i % 2) (s := Finset.univ)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h3 : w i % 2 = 1 := by omega
    have h4 : w j % 2 = 1 := by omega
    simp only [h3, h4] at h1
    omega
  obtain ⟨i8, q8⟩ := hsmall 8 (by norm_num) (by norm_num)
  have h8 : ∃ i, w i % 8 = 0 := ⟨i8, Nat.mod_eq_zero_of_dvd q8⟩
  by_contra hcon
  have key : ∀ p ∈ PL, ∃ i, p ∣ w i := by
    intro p hp
    by_contra hnd
    have hnd' : ∀ i, ¬ p ∣ w i := fun i h => hnd ⟨i, h⟩
    obtain ⟨hP, hP7⟩ := PL_prime p hp
    obtain ⟨s, hs⟩ := norm_prime hP hP7 (hS p hp) w hnd' h2 h8
    refine hcon ⟨(s : ℝ) / ((8 * p : ℕ) : ℝ), by positivity, fun i => ?_⟩
    have h1 := lonely (by omega : 0 < p) (hs i)
    have h6 : (1 : ℝ) / ((7 + 1 : ℕ) : ℝ) = 1 / 8 := by norm_num
    rw [ge_iff_le, h6]
    exact h1
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  have hdp : ∀ p ∈ PL, p ∣ ∏ i, w i := fun p hp => by
    obtain ⟨i, hi⟩ := key p hp
    exact hi.trans (hd i)
  obtain ⟨_, q3⟩ := hsmall 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsmall 5 (by norm_num) (by norm_num)
  obtain ⟨_, q7⟩ := hsmall 7 (by norm_num) (by norm_num)
  have d0 : 8 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q8.trans (hd _)) (q3.trans (hd _))
  have d1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d0 (q5.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q7.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (hdp 31 (by decide))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (hdp 37 (by decide))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (hdp 43 (by decide))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (hdp 47 (by decide))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (hdp 53 (by decide))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (hdp 59 (by decide))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (hdp 61 (by decide))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (hdp 67 (by decide))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (hdp 71 (by decide))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (hdp 73 (by decide))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (hdp 79 (by decide))
  have d14 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d13 (hdp 83 (by decide))
  have d15 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d14 (hdp 89 (by decide))
  have d16 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d15 (hdp 97 (by decide))
  have d17 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d16 (hdp 101 (by decide))
  have d18 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d17 (hdp 103 (by decide))
  have d19 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d18 (hdp 107 (by decide))
  have d20 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d19 (hdp 109 (by decide))
  have d21 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d20 (hdp 113 (by decide))
  have d22 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d21 (hdp 127 (by decide))
  have d23 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d22 (hdp 131 (by decide))
  have d24 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d23 (hdp 137 (by decide))
  have d25 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d24 (hdp 139 (by decide))
  have d26 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d25 (hdp 149 (by decide))
  have d27 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d26 (hdp 151 (by decide))
  have d28 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d27 (hdp 157 (by decide))
  have d29 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d28 (hdp 163 (by decide))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 18259876841176765835693901603001989245843108576228864280 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d29
    norm_num at h1
    exact h1
  have hSb : ∑ i, w i ≤ 481890304 := by
    have h1 : ∑ i : Fin 7, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 7, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 7 => ({i} : Finset (Fin 7))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h3 : (Nat.choose 8 2) ^ 6 = 481890304 := by decide
    omega
  have hA := amgm7 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (18259876841176765835693901603001989245843108576228864280 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 481890304 := by exact_mod_cast hSb
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 7) ^ 7 ≤ ((481890304 : ℝ) / 7) ^ 7 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 7
  norm_num at hB
  linarith

/- ## The kernel checks -/

def c31_1 : PLift (root 31 3 1 15 = true) := ⟨by decide +kernel⟩
theorem s31 : Sieve 31 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 15, h1, by omega, c31_1.down⟩)

def c37_1 : PLift (root 37 2 1 18 = true) := ⟨by decide +kernel⟩
theorem s37 : Sieve 37 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 18, h1, by omega, c37_1.down⟩)

def c43_1 : PLift (root 43 3 1 21 = true) := ⟨by decide +kernel⟩
theorem s43 : Sieve 43 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 21, h1, by omega, c43_1.down⟩)

def c47_1 : PLift (root 47 5 1 23 = true) := ⟨by decide +kernel⟩
theorem s47 : Sieve 47 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 23, h1, by omega, c47_1.down⟩)

def c53_1 : PLift (root 53 2 1 26 = true) := ⟨by decide +kernel⟩
theorem s53 : Sieve 53 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 26, h1, by omega, c53_1.down⟩)

def c59_1 : PLift (root 59 2 1 29 = true) := ⟨by decide +kernel⟩
theorem s59 : Sieve 59 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 29, h1, by omega, c59_1.down⟩)

def c61_1 : PLift (root 61 2 1 30 = true) := ⟨by decide +kernel⟩
theorem s61 : Sieve 61 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 30, h1, by omega, c61_1.down⟩)

def c67_1 : PLift (root 67 2 1 33 = true) := ⟨by decide +kernel⟩
theorem s67 : Sieve 67 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 33, h1, by omega, c67_1.down⟩)

def c71_1 : PLift (root 71 7 1 35 = true) := ⟨by decide +kernel⟩
theorem s71 : Sieve 71 := sieve_of_cover (g := 7) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 35, h1, by omega, c71_1.down⟩)

def c73_1 : PLift (root 73 5 1 28 = true) := ⟨by decide +kernel⟩
def c73_29 : PLift (root 73 5 29 8 = true) := ⟨by decide +kernel⟩
theorem s73 : Sieve 73 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 29 with h | h
    · exact ⟨1, 28, by omega, by omega, c73_1.down⟩
    exact ⟨29, 8, by omega, by omega, c73_29.down⟩)

def c79_1 : PLift (root 79 3 1 39 = true) := ⟨by decide +kernel⟩
theorem s79 : Sieve 79 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 39, h1, by omega, c79_1.down⟩)

def c83_1 : PLift (root 83 2 1 36 = true) := ⟨by decide +kernel⟩
def c83_37 : PLift (root 83 2 37 5 = true) := ⟨by decide +kernel⟩
theorem s83 : Sieve 83 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 37 with h | h
    · exact ⟨1, 36, by omega, by omega, c83_1.down⟩
    exact ⟨37, 5, by omega, by omega, c83_37.down⟩)

def c89_1 : PLift (root 89 3 1 22 = true) := ⟨by decide +kernel⟩
def c89_23 : PLift (root 89 3 23 22 = true) := ⟨by decide +kernel⟩
theorem s89 : Sieve 89 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c89_1.down⟩
    exact ⟨23, 22, by omega, by omega, c89_23.down⟩)

def c97_1 : PLift (root 97 5 1 28 = true) := ⟨by decide +kernel⟩
def c97_29 : PLift (root 97 5 29 20 = true) := ⟨by decide +kernel⟩
theorem s97 : Sieve 97 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 29 with h | h
    · exact ⟨1, 28, by omega, by omega, c97_1.down⟩
    exact ⟨29, 20, by omega, by omega, c97_29.down⟩)

def c101_1 : PLift (root 101 2 1 50 = true) := ⟨by decide +kernel⟩
theorem s101 : Sieve 101 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 50, h1, by omega, c101_1.down⟩)

def c103_1 : PLift (root 103 5 1 51 = true) := ⟨by decide +kernel⟩
theorem s103 : Sieve 103 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => ⟨1, 51, h1, by omega, c103_1.down⟩)

def c107_1 : PLift (root 107 2 1 44 = true) := ⟨by decide +kernel⟩
def c107_45 : PLift (root 107 2 45 9 = true) := ⟨by decide +kernel⟩
theorem s107 : Sieve 107 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 45 with h | h
    · exact ⟨1, 44, by omega, by omega, c107_1.down⟩
    exact ⟨45, 9, by omega, by omega, c107_45.down⟩)

def c109_1 : PLift (root 109 6 1 46 = true) := ⟨by decide +kernel⟩
def c109_47 : PLift (root 109 6 47 8 = true) := ⟨by decide +kernel⟩
theorem s109 : Sieve 109 := sieve_of_cover (g := 6) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨1, 46, by omega, by omega, c109_1.down⟩
    exact ⟨47, 8, by omega, by omega, c109_47.down⟩)

def c113_1 : PLift (root 113 3 1 22 = true) := ⟨by decide +kernel⟩
def c113_23 : PLift (root 113 3 23 30 = true) := ⟨by decide +kernel⟩
def c113_53 : PLift (root 113 3 53 4 = true) := ⟨by decide +kernel⟩
theorem s113 : Sieve 113 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c113_1.down⟩
    rcases Nat.lt_or_ge x 53 with h | h
    · exact ⟨23, 30, by omega, by omega, c113_23.down⟩
    exact ⟨53, 4, by omega, by omega, c113_53.down⟩)

def c127_1 : PLift (root 127 3 1 23 = true) := ⟨by decide +kernel⟩
def c127_24 : PLift (root 127 3 24 31 = true) := ⟨by decide +kernel⟩
def c127_55 : PLift (root 127 3 55 9 = true) := ⟨by decide +kernel⟩
theorem s127 : Sieve 127 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 24 with h | h
    · exact ⟨1, 23, by omega, by omega, c127_1.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨24, 31, by omega, by omega, c127_24.down⟩
    exact ⟨55, 9, by omega, by omega, c127_55.down⟩)

def c131_1 : PLift (root 131 2 1 22 = true) := ⟨by decide +kernel⟩
def c131_23 : PLift (root 131 2 23 15 = true) := ⟨by decide +kernel⟩
def c131_38 : PLift (root 131 2 38 16 = true) := ⟨by decide +kernel⟩
def c131_54 : PLift (root 131 2 54 12 = true) := ⟨by decide +kernel⟩
theorem s131 : Sieve 131 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨1, 22, by omega, by omega, c131_1.down⟩
    rcases Nat.lt_or_ge x 38 with h | h
    · exact ⟨23, 15, by omega, by omega, c131_23.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨38, 16, by omega, by omega, c131_38.down⟩
    exact ⟨54, 12, by omega, by omega, c131_54.down⟩)

def c137_1 : PLift (root 137 3 1 15 = true) := ⟨by decide +kernel⟩
def c137_16 : PLift (root 137 3 16 14 = true) := ⟨by decide +kernel⟩
def c137_30 : PLift (root 137 3 30 15 = true) := ⟨by decide +kernel⟩
def c137_45 : PLift (root 137 3 45 16 = true) := ⟨by decide +kernel⟩
def c137_61 : PLift (root 137 3 61 8 = true) := ⟨by decide +kernel⟩
theorem s137 : Sieve 137 := sieve_of_cover (g := 3) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨1, 15, by omega, by omega, c137_1.down⟩
    rcases Nat.lt_or_ge x 30 with h | h
    · exact ⟨16, 14, by omega, by omega, c137_16.down⟩
    rcases Nat.lt_or_ge x 45 with h | h
    · exact ⟨30, 15, by omega, by omega, c137_30.down⟩
    rcases Nat.lt_or_ge x 61 with h | h
    · exact ⟨45, 16, by omega, by omega, c137_45.down⟩
    exact ⟨61, 8, by omega, by omega, c137_61.down⟩)

def c139_1 : PLift (root 139 2 1 15 = true) := ⟨by decide +kernel⟩
def c139_16 : PLift (root 139 2 16 14 = true) := ⟨by decide +kernel⟩
def c139_30 : PLift (root 139 2 30 9 = true) := ⟨by decide +kernel⟩
def c139_39 : PLift (root 139 2 39 16 = true) := ⟨by decide +kernel⟩
def c139_55 : PLift (root 139 2 55 15 = true) := ⟨by decide +kernel⟩
theorem s139 : Sieve 139 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨1, 15, by omega, by omega, c139_1.down⟩
    rcases Nat.lt_or_ge x 30 with h | h
    · exact ⟨16, 14, by omega, by omega, c139_16.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨30, 9, by omega, by omega, c139_30.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨39, 16, by omega, by omega, c139_39.down⟩
    exact ⟨55, 15, by omega, by omega, c139_55.down⟩)

def c149_1 : PLift (root 149 2 1 14 = true) := ⟨by decide +kernel⟩
def c149_15 : PLift (root 149 2 15 8 = true) := ⟨by decide +kernel⟩
def c149_23 : PLift (root 149 2 23 8 = true) := ⟨by decide +kernel⟩
def c149_31 : PLift (root 149 2 31 9 = true) := ⟨by decide +kernel⟩
def c149_40 : PLift (root 149 2 40 14 = true) := ⟨by decide +kernel⟩
def c149_54 : PLift (root 149 2 54 16 = true) := ⟨by decide +kernel⟩
def c149_70 : PLift (root 149 2 70 5 = true) := ⟨by decide +kernel⟩
theorem s149 : Sieve 149 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨1, 14, by omega, by omega, c149_1.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c149_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c149_23.down⟩
    rcases Nat.lt_or_ge x 40 with h | h
    · exact ⟨31, 9, by omega, by omega, c149_31.down⟩
    rcases Nat.lt_or_ge x 54 with h | h
    · exact ⟨40, 14, by omega, by omega, c149_40.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨54, 16, by omega, by omega, c149_54.down⟩
    exact ⟨70, 5, by omega, by omega, c149_70.down⟩)

def c151_1 : PLift (root 151 6 1 14 = true) := ⟨by decide +kernel⟩
def c151_15 : PLift (root 151 6 15 8 = true) := ⟨by decide +kernel⟩
def c151_23 : PLift (root 151 6 23 8 = true) := ⟨by decide +kernel⟩
def c151_31 : PLift (root 151 6 31 9 = true) := ⟨by decide +kernel⟩
def c151_40 : PLift (root 151 6 40 15 = true) := ⟨by decide +kernel⟩
def c151_55 : PLift (root 151 6 55 16 = true) := ⟨by decide +kernel⟩
def c151_71 : PLift (root 151 6 71 5 = true) := ⟨by decide +kernel⟩
theorem s151 : Sieve 151 := sieve_of_cover (g := 6) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨1, 14, by omega, by omega, c151_1.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c151_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c151_23.down⟩
    rcases Nat.lt_or_ge x 40 with h | h
    · exact ⟨31, 9, by omega, by omega, c151_31.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨40, 15, by omega, by omega, c151_40.down⟩
    rcases Nat.lt_or_ge x 71 with h | h
    · exact ⟨55, 16, by omega, by omega, c151_55.down⟩
    exact ⟨71, 5, by omega, by omega, c151_71.down⟩)

def c157_1 : PLift (root 157 5 1 7 = true) := ⟨by decide +kernel⟩
def c157_8 : PLift (root 157 5 8 7 = true) := ⟨by decide +kernel⟩
def c157_15 : PLift (root 157 5 15 8 = true) := ⟨by decide +kernel⟩
def c157_23 : PLift (root 157 5 23 8 = true) := ⟨by decide +kernel⟩
def c157_31 : PLift (root 157 5 31 8 = true) := ⟨by decide +kernel⟩
def c157_39 : PLift (root 157 5 39 8 = true) := ⟨by decide +kernel⟩
def c157_47 : PLift (root 157 5 47 8 = true) := ⟨by decide +kernel⟩
def c157_55 : PLift (root 157 5 55 15 = true) := ⟨by decide +kernel⟩
def c157_70 : PLift (root 157 5 70 9 = true) := ⟨by decide +kernel⟩
theorem s157 : Sieve 157 := sieve_of_cover (g := 5) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 8 with h | h
    · exact ⟨1, 7, by omega, by omega, c157_1.down⟩
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨8, 7, by omega, by omega, c157_8.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨15, 8, by omega, by omega, c157_15.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨23, 8, by omega, by omega, c157_23.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨31, 8, by omega, by omega, c157_31.down⟩
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨39, 8, by omega, by omega, c157_39.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨47, 8, by omega, by omega, c157_47.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨55, 15, by omega, by omega, c157_55.down⟩
    exact ⟨70, 9, by omega, by omega, c157_70.down⟩)

def c163_1 : PLift (root 163 2 1 7 = true) := ⟨by decide +kernel⟩
def c163_8 : PLift (root 163 2 8 7 = true) := ⟨by decide +kernel⟩
def c163_15 : PLift (root 163 2 15 1 = true) := ⟨by decide +kernel⟩
def c163_16 : PLift (root 163 2 16 7 = true) := ⟨by decide +kernel⟩
def c163_23 : PLift (root 163 2 23 1 = true) := ⟨by decide +kernel⟩
def c163_24 : PLift (root 163 2 24 7 = true) := ⟨by decide +kernel⟩
def c163_31 : PLift (root 163 2 31 1 = true) := ⟨by decide +kernel⟩
def c163_32 : PLift (root 163 2 32 6 = true) := ⟨by decide +kernel⟩
def c163_38 : PLift (root 163 2 38 1 = true) := ⟨by decide +kernel⟩
def c163_39 : PLift (root 163 2 39 8 = true) := ⟨by decide +kernel⟩
def c163_47 : PLift (root 163 2 47 8 = true) := ⟨by decide +kernel⟩
def c163_55 : PLift (root 163 2 55 8 = true) := ⟨by decide +kernel⟩
def c163_63 : PLift (root 163 2 63 7 = true) := ⟨by decide +kernel⟩
def c163_70 : PLift (root 163 2 70 8 = true) := ⟨by decide +kernel⟩
def c163_78 : PLift (root 163 2 78 4 = true) := ⟨by decide +kernel⟩
theorem s163 : Sieve 163 := sieve_of_cover (g := 2) (by norm_num)
  (liftCheck_sound (by norm_num)) (fun x h1 h2 => by
    rcases Nat.lt_or_ge x 8 with h | h
    · exact ⟨1, 7, by omega, by omega, c163_1.down⟩
    rcases Nat.lt_or_ge x 15 with h | h
    · exact ⟨8, 7, by omega, by omega, c163_8.down⟩
    rcases Nat.lt_or_ge x 16 with h | h
    · exact ⟨15, 1, by omega, by omega, c163_15.down⟩
    rcases Nat.lt_or_ge x 23 with h | h
    · exact ⟨16, 7, by omega, by omega, c163_16.down⟩
    rcases Nat.lt_or_ge x 24 with h | h
    · exact ⟨23, 1, by omega, by omega, c163_23.down⟩
    rcases Nat.lt_or_ge x 31 with h | h
    · exact ⟨24, 7, by omega, by omega, c163_24.down⟩
    rcases Nat.lt_or_ge x 32 with h | h
    · exact ⟨31, 1, by omega, by omega, c163_31.down⟩
    rcases Nat.lt_or_ge x 38 with h | h
    · exact ⟨32, 6, by omega, by omega, c163_32.down⟩
    rcases Nat.lt_or_ge x 39 with h | h
    · exact ⟨38, 1, by omega, by omega, c163_38.down⟩
    rcases Nat.lt_or_ge x 47 with h | h
    · exact ⟨39, 8, by omega, by omega, c163_39.down⟩
    rcases Nat.lt_or_ge x 55 with h | h
    · exact ⟨47, 8, by omega, by omega, c163_47.down⟩
    rcases Nat.lt_or_ge x 63 with h | h
    · exact ⟨55, 8, by omega, by omega, c163_55.down⟩
    rcases Nat.lt_or_ge x 70 with h | h
    · exact ⟨63, 7, by omega, by omega, c163_63.down⟩
    rcases Nat.lt_or_ge x 78 with h | h
    · exact ⟨70, 8, by omega, by omega, c163_70.down⟩
    exact ⟨78, 4, by omega, by omega, c163_78.down⟩)

theorem allSieves : ∀ p ∈ PL, Sieve p := by
  intro p hp
  simp only [PL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s31, s37, s43, s47, s53, s59, s61, s67, s71, s73, s79, s83, s89, s97, s101, s103, s107, s109, s113, s127, s131, s137, s139, s149, s151, s157, s163]

end LR8

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2.H3 := by
  intro w hpos hm hgcd hgcd6 _ _ hdiv _ _
  by_cases hs : (∑ S ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 8 2) ^ 6
  · exact LR8.main_of_sieves LR8.allSieves w hpos hgcd6 (fun j hj hj' => hdiv j (by omega) hj') hs
  · exact LRA.RA.mss_gcd_sum_reduction 7 (by decide) w hpos hm hgcd (lt_of_not_ge hs) LRA.smaller
