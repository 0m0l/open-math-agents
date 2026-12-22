import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1
import Mathlib.Data.Finset.Sort

/-!
Reduction `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1` of the prime-denominator
super-concentration frontier `R2.H3.R1.H2` (`10 ≤ k`, `Nat.Prime (k + 1)`, with `≥ k / 2 + 1`
speeds colliding at a sub-maximal `(k + 1)^j`-valuation shell for some `j ≥ 1`).

Unconditionally proved in-file for all `k ≥ 10` with `Nat.Prime (k + 1)`:
1. Non-multiples lower bound (`2 ≤ #{i : ¬ ((k + 1) ∣ w i)}`) from `(k - 1)`-subset coprimality,
   bounding every lower `(k + 1)`-adic shell `0 ≤ r < j` by `k / 2 - 2 < k / 2` and bounding the
   upper multiple set `S_{≥ j} = {i : (k + 1)^j ∣ w i}` strictly below `k - 1` (`7 ≤ m ≤ k - 2`).
2. Real-time `(k + 1)`-adic Hensel lifting collapse (`hensel_lift_from_shell`): any real time
   `τ ≥ 0` achieving separation `1 / (k + 1)` on the primitive reduced `m`-tuple
   `z : Fin m → ℕ` (`m = |S_{≥ j}| ≤ k - 2`, obtained by dividing `S_{≥ j}` by `(k + 1)^j` and its
   common GCD) lifts across all shells `r < j` to a valid Lonely Runner time `t ≥ 0` for `w`,
   completely eliminating the arbitrary exponent `j ≥ 1` and dropping at least two runners.
3. Full transfer and strengthening of multi-prime arithmetic sieves directly onto the reduced
   `m`-tuple `z`:
   - Full small-divisor sieve (`∀ d ∈ [2, k + 1], ∃ r, d ∣ z r`),
   - First-harmonic `q`-adic valuation concentration across all odd primes `3 ≤ q ≤ k`,
   - Unconditional forced divisibility (`∃ r, q ∣ z r`) for every prime `2 * m + 2 ≤ q ≤ 2 * k + 1`
     (via unit-seed pigeonhole on `m ≤ k - 2` speeds) and second-harmonic `q`-adic concentration across
     all primes `k + 1 < q ≤ 2 * k + 1` dividing a reduced speed,
   - Giant-shell `(q, c)`-thinning obstruction (`giant_shell_thinning_sieve`): for every `q ≥ 2`
     coprime to `k + 1` and `1 ≤ c < q` keeping the `(k + 1)`-multiples of `z` separated mod `q`,
     at least `k / 2` non-multiples of `k + 1` in `z` fail `q ∣ c * z r`,
   - Strengthened subset-GCD sum bound `(k + 1) * ∑_{∅ ≠ T} T.gcd z ≤ C(k + 1, 2)^(k - 1)`.

Remaining regimes on the primitive collapsed `m`-tuple `z` (`m ≤ k - 2`):
- `H1`: Exact `k = 10` (`p = 11`), `m = 7` collapsed regime (`6` non-multiples and `1` multiple of
  `11`, forced divisibility by `17` and `19`, target separation `1 / 11` on `7` moving speeds).
- `H2`: Low-runner `k ∈ {10, 12}` (`p ∈ {11, 13}`), `m ∈ {8, 9}` collapsed regime (within the
  verified `≤ 9`-moving-runner range, with weakened separation `1 / (k + 1)`).
- `H3`: High-runner collapsed prime-denominator frontier (`12 ≤ k`, `10 ≤ m ≤ k - 2`).
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1

-- Regime 1: Collapsed k = 10 (p = 11), m = 7 primitive tuple (6 non-multiples and 1 multiple of 11,
-- forced multiples of 2..11, 17, 19, and target separation 1 / 11 on 7 moving speeds).
def H1 : Prop :=
  forall (z : Fin 7 -> Nat),
    (forall r : Fin 7, 0 < z r) ->
    StrictMono z ->
    Finset.univ.gcd z = 1 ->
    (forall d : Nat, 2 <= d -> d <= 11 -> exists r : Fin 7, Dvd.dvd d (z r)) ->
    (Finset.univ.filter (fun r : Fin 7 => Not (Dvd.dvd 11 (z r)))).card = 6 ->
    (Finset.univ.filter (fun r : Fin 7 => Dvd.dvd 11 (z r))).card = 1 ->
    (exists r : Fin 7, Dvd.dvd 17 (z r)) ->
    (exists r : Fin 7, Dvd.dvd 19 (z r)) ->
    (forall q : Nat, Nat.Prime q -> 3 <= q -> q <= 10 ->
      exists a : Nat, (exists r_hi : Fin 7, Dvd.dvd (q ^ (a + 1)) (z r_hi)) /\
        (q - 1) / 2 < (Finset.univ.filter
          (fun r : Fin 7 => Dvd.dvd (q ^ a) (z r) /\ Not (Dvd.dvd (q ^ (a + 1)) (z r)))).card) ->
    (forall q c : Nat, 2 <= q -> Not (Dvd.dvd 11 q) -> 1 <= c -> c < q ->
      (forall r : Fin 7, Dvd.dvd 11 (z r) ->
        q <= 11 * ((c * (z r / 11)) % q) /\ 11 * ((c * (z r / 11)) % q) <= 10 * q) ->
      5 <= (Finset.univ.filter
        (fun r : Fin 7 => Not (Dvd.dvd 11 (z r)) /\ Not (Dvd.dvd q (c * z r)))).card) ->
    11 * Finset.sum ((Finset.univ : Finset (Fin 7)).powerset.erase {}) (fun T => T.gcd z) <=
      55 ^ 9 ->
    exists t : Real, t >= 0 /\
      forall r : Fin 7, dist ((t * (z r : Real) : Real) : UnitAddCircle) 0 >= 1 / (11 : Real)

-- Regime 2: Collapsed k in {10, 12} (p in {11, 13}), m in {8, 9} primitive tuple
-- (within the <= 9 moving-runner range, with weakened separation 1 / (k + 1)).
def H2 : Prop :=
  forall (k m : Nat), 10 <= k -> k <= 12 -> Nat.Prime (k + 1) -> 8 <= m -> m <= 9 -> m <= k - 2 ->
    forall (z : Fin m -> Nat),
      (forall r : Fin m, 0 < z r) ->
      StrictMono z ->
      Finset.univ.gcd z = 1 ->
      (forall d : Nat, 2 <= d -> d <= k + 1 -> exists r : Fin m, Dvd.dvd d (z r)) ->
      k / 2 + 1 <= (Finset.univ.filter (fun r : Fin m => Not (Dvd.dvd (k + 1) (z r)))).card ->
      1 <= (Finset.univ.filter (fun r : Fin m => Dvd.dvd (k + 1) (z r))).card ->
      (Finset.univ.filter (fun r : Fin m => Dvd.dvd (k + 1) (z r))).card <= k / 2 - 3 ->
      (forall q : Nat, Nat.Prime q -> 3 <= q -> q <= k ->
        exists a : Nat, (exists r_hi : Fin m, Dvd.dvd (q ^ (a + 1)) (z r_hi)) /\
          (q - 1) / 2 < (Finset.univ.filter
            (fun r : Fin m => Dvd.dvd (q ^ a) (z r) /\ Not (Dvd.dvd (q ^ (a + 1)) (z r)))).card) ->
      (forall q : Nat, Nat.Prime q -> 2 * m + 2 <= q -> q <= 2 * k + 1 ->
        exists r : Fin m, Dvd.dvd q (z r)) ->
      (forall q c : Nat, 2 <= q -> Not (Dvd.dvd (k + 1) q) -> 1 <= c -> c < q ->
        (forall r : Fin m, Dvd.dvd (k + 1) (z r) ->
          q <= (k + 1) * ((c * (z r / (k + 1))) % q) /\
          (k + 1) * ((c * (z r / (k + 1))) % q) <= k * q) ->
        k / 2 <= (Finset.univ.filter
          (fun r : Fin m => Not (Dvd.dvd (k + 1) (z r)) /\ Not (Dvd.dvd q (c * z r)))).card) ->
      (k + 1) * Finset.sum ((Finset.univ : Finset (Fin m)).powerset.erase {}) (fun T => T.gcd z) <=
        (Nat.choose (k + 1) 2) ^ (k - 1) ->
      exists t : Real, t >= 0 /\
        forall r : Fin m,
          dist ((t * (z r : Real) : Real) : UnitAddCircle) 0 >= 1 / ((k + 1 : Nat) : Real)

-- Regime 3: High-runner collapsed prime-denominator frontier (12 <= k, 10 <= m <= k - 2).
def H3 : Prop :=
  forall (k m : Nat), 12 <= k -> Nat.Prime (k + 1) -> 10 <= m -> m <= k - 2 ->
    forall (z : Fin m -> Nat),
      (forall r, 0 < z r) ->
      StrictMono z ->
      Finset.univ.gcd z = 1 ->
      (forall d, 2 <= d -> d <= k + 1 -> exists r, Dvd.dvd d (z r)) ->
      k / 2 + 1 <= (Finset.univ.filter fun r => Not (Dvd.dvd (k + 1) (z r))).card ->
      1 <= (Finset.univ.filter fun r => Dvd.dvd (k + 1) (z r)).card ->
      (Finset.univ.filter fun r => Dvd.dvd (k + 1) (z r)).card <= k / 2 - 3 ->
      (forall q, Nat.Prime q -> 3 <= q -> q <= k ->
        exists a, (exists r_hi, Dvd.dvd (q ^ (a + 1)) (z r_hi)) /\
          (q - 1) / 2 < (Finset.univ.filter
            fun r => Dvd.dvd (q ^ a) (z r) /\ Not (Dvd.dvd (q ^ (a + 1)) (z r))).card) ->
      (forall q, Nat.Prime q -> 2 * m + 2 <= q -> q <= 2 * k + 1 ->
        exists r, Dvd.dvd q (z r)) ->
      (forall q, Nat.Prime q -> k + 1 < q -> q <= 2 * k + 1 -> (exists r, Dvd.dvd q (z r)) ->
        (exists a, 1 <= a /\ (forall r, Not (Dvd.dvd (q ^ (a + 1)) (z r))) /\
          (q - 3) / 2 < (Finset.univ.filter fun r => Dvd.dvd (q ^ a) (z r)).card) \/
        (exists a, (exists r_hi, Dvd.dvd (q ^ (a + 1)) (z r_hi)) /\
          (q - 1) / 4 < (Finset.univ.filter
            fun r => Dvd.dvd (q ^ a) (z r) /\ Not (Dvd.dvd (q ^ (a + 1)) (z r))).card)) ->
      (forall q c, 2 <= q -> Not (Dvd.dvd (k + 1) q) -> 1 <= c -> c < q ->
        (forall r, Dvd.dvd (k + 1) (z r) ->
          q <= (k + 1) * ((c * (z r / (k + 1))) % q) /\
          (k + 1) * ((c * (z r / (k + 1))) % q) <= k * q) ->
        k / 2 <= (Finset.univ.filter
          fun r => Not (Dvd.dvd (k + 1) (z r)) /\ Not (Dvd.dvd q (c * z r))).card) ->
      (k + 1) * Finset.sum ((Finset.univ : Finset (Fin m)).powerset.erase {}) (fun T => T.gcd z) <=
        (Nat.choose (k + 1) 2) ^ (k - 1) ->
      exists t : Real, t >= 0 /\
        forall r, dist ((t * (z r : Real) : Real) : UnitAddCircle) 0 >= 1 / ((k + 1 : Nat) : Real)

section ReductionProofs

noncomputable section

/- ### Module 1: UnitAddCircle Distance, Integer Periodicity & Shifted Coset Sieve -/

private lemma unitAddCircle_coe_natCast (n : ℕ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, QuotientAddGroup.mk_add, ih, zero_add]
    exact AddCircle.coe_period (1 : ℝ)

private lemma unitAddCircle_add_natCast (x : ℝ) (n : ℕ) :
    ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [QuotientAddGroup.mk_add, unitAddCircle_coe_natCast, add_zero]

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

private lemma unitAddCircle_dist_ge_of_mod_Icc {N p : ℕ} (hN : 0 < N) (hp : 2 ≤ p)
    (lam w : ℕ) (hlo : N ≤ p * ((lam * w) % N)) (hhi : p * ((lam * w) % N) ≤ (p - 1) * N) :
    dist (((((lam : ℝ) / (N : ℝ)) * (w : ℝ) : ℝ)) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  let q_nat : ℕ := (lam * w) / N
  let r_nat : ℕ := (lam * w) % N
  have hdiv : N * q_nat + r_nat = lam * w := Nat.div_add_mod (lam * w) N
  have hdiv_real : (N : ℝ) * (q_nat : ℝ) + (r_nat : ℝ) = (lam : ℝ) * (w : ℝ) := by
    exact_mod_cast hdiv
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hx_eq : ((lam : ℝ) / (N : ℝ)) * (w : ℝ) = ((q_nat : ℤ) : ℝ) + (r_nat : ℝ) / (N : ℝ) := by
    push_cast
    field_simp [ne_of_gt hN_pos]
    linarith
  have hlo_real : (N : ℝ) ≤ (p : ℝ) * (r_nat : ℝ) := by exact_mod_cast hlo
  have hhi_real : (p : ℝ) * (r_nat : ℝ) ≤ ((p - 1 : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hhi
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hp1] at hhi_real
  refine unitAddCircle_dist_ge_of_Icc _ (1 / (p : ℝ)) (q_nat : ℤ) ?_ ?_
  · rw [hx_eq]
    have h1 : 1 / (p : ℝ) ≤ (r_nat : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hN_pos]; linarith
    linarith
  · rw [hx_eq]
    have h2 : (r_nat : ℝ) / (N : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      have hsub : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [ne_of_gt hp_pos]
      rw [hsub, div_le_div_iff₀ hN_pos hp_pos]; linarith
    linarith

private lemma add_mul_mod_inj {p : ℕ} (hp : Nat.Prime p) {q₀ b : ℕ} (hb : ¬ (p ∣ b)) :
    Function.Injective (fun x : Fin p => (q₀ + x.val * b) % p) := by
  intro x₁ x₂ heq
  by_contra hne
  have hval_ne : x₁.val ≠ x₂.val := fun hv => hne (Fin.ext hv)
  have hcop : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hb
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hle : q₀ + x₁.val * b ≤ q₀ + x₂.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hlt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₂.val * b) - (q₀ + x₁.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq
    have hsub : (q₀ + x₂.val * b) - (q₀ + x₁.val * b) = (x₂.val - x₁.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd1)
    omega
  · have hle : q₀ + x₂.val * b ≤ q₀ + x₁.val * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_right b hgt.le) q₀
    have hdvd1 : p ∣ (q₀ + x₁.val * b) - (q₀ + x₂.val * b) :=
      (Nat.modEq_iff_dvd' hle).mp heq.symm
    have hsub : (q₀ + x₁.val * b) - (q₀ + x₂.val * b) = (x₁.val - x₂.val) * b := by
      rw [Nat.add_sub_add_left, ← Nat.sub_mul]
    rw [hsub] at hdvd1
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd1)
    omega

private lemma card_filter_eq_le_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) {f : α → β} (hf : Function.Injective f) (y : β) :
    (s.filter (fun x => f x = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  exact hf (ha.2.trans hb.2.symm)

private lemma card_bad_shifts_le_two {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (θ : ℝ) (u : ℕ) (hu : ¬ (p ∣ u)) :
    (Finset.univ.filter (fun x : Fin p =>
      ¬ (dist ((θ + ((x.val * u : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥
        1 / (p : ℝ)))).card ≤ 2 := by
  let q_int : ℤ := ⌊(p : ℝ) * θ⌋
  let β : ℝ := (p : ℝ) * θ - (q_int : ℝ)
  have hβ_lo : 0 ≤ β := sub_nonneg.mpr (Int.floor_le ((p : ℝ) * θ))
  have hβ_hi : β ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ((p : ℝ) * θ))).le
  have hp_int_ne : (p : ℤ) ≠ 0 := by omega
  have hmod_nonneg : 0 ≤ q_int % (p : ℤ) := Int.emod_nonneg q_int hp_int_ne
  let r₀ : ℕ := (q_int % (p : ℤ)).toNat
  have hr₀_cast : (r₀ : ℤ) = q_int % (p : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hq_div : (p : ℤ) * (q_int / (p : ℤ)) + (r₀ : ℤ) = q_int := by
    rw [hr₀_cast]; exact Int.mul_ediv_add_emod q_int (p : ℤ)
  let g : Fin p → ℕ := fun x => (r₀ + x.val * u) % p
  have hg_inj : Function.Injective g := add_mul_mod_inj hp hu
  let F0 : Finset (Fin p) := Finset.univ.filter (fun x => g x = 0)
  let F1 : Finset (Fin p) := Finset.univ.filter (fun x => g x = p - 1)
  have hsub : Finset.univ.filter (fun x : Fin p =>
      ¬ (dist ((θ + ((x.val * u : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ))) ⊆
      F0 ∪ F1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hgx_lt : g x < p := Nat.mod_lt _ (by omega)
    by_cases h0 : g x = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩)
    · by_cases hp1 : g x = p - 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp1⟩)
      · exfalso
        apply hx.2
        have hgx_lo : 1 ≤ g x := by omega
        have hgx_hi : g x ≤ p - 2 := by omega
        let m_x : ℕ := (r₀ + x.val * u) / p
        let k_z : ℤ := q_int / (p : ℤ) + (m_x : ℤ)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hq_real : (p : ℝ) * ((q_int / (p : ℤ) : ℤ) : ℝ) + (r₀ : ℝ) = (q_int : ℝ) := by
          exact_mod_cast hq_div
        have hm_real : (p : ℝ) * (m_x : ℝ) + (g x : ℝ) = (r₀ : ℝ) + (x.val : ℝ) * (u : ℝ) := by
          exact_mod_cast Nat.div_add_mod (r₀ + x.val * u) p
        have hθ_eq : θ + ((x.val * u : ℕ) : ℝ) / (p : ℝ) =
            (k_z : ℝ) + ((g x : ℝ) + β) / (p : ℝ) := by
          dsimp [k_z, β]
          push_cast
          field_simp [ne_of_gt hp_pos]
          linarith
        refine unitAddCircle_dist_ge_of_Icc _ (1 / (p : ℝ)) k_z ?_ ?_
        · rw [hθ_eq]
          have hgx_r : (1 : ℝ) ≤ (g x : ℝ) := by exact_mod_cast hgx_lo
          have h1 : 1 / (p : ℝ) ≤ ((g x : ℝ) + β) / (p : ℝ) := by
            rw [div_le_div_iff_of_pos_right hp_pos]; linarith
          linarith
        · rw [hθ_eq]
          have hgx_r : (g x : ℝ) ≤ ((p - 2 : ℕ) : ℝ) := by exact_mod_cast hgx_hi
          have hp2_r : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
          rw [hp2_r] at hgx_r
          have h2 : ((g x : ℝ) + β) / (p : ℝ) ≤ 1 - 1 / (p : ℝ) := by
            have hsub_r : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by
              field_simp [ne_of_gt hp_pos]
            rw [hsub_r, div_le_div_iff_of_pos_right hp_pos]; linarith
          linarith
  calc
    (Finset.univ.filter (fun x : Fin p =>
      ¬ (dist ((θ + ((x.val * u : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥
        1 / (p : ℝ)))).card ≤ (F0 ∪ F1).card := Finset.card_le_card hsub
    _ ≤ F0.card + F1.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (card_filter_eq_le_one _ hg_inj 0)
        (card_filter_eq_le_one _ hg_inj (p - 1))
    _ = 2 := rfl

/- ### Module 2: Valuation Decomposition, Shell Hensel Collapse & Multi-Prime Sieves -/

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → ∃ e u : ℕ, 0 < u ∧ ¬ (p ∣ u) ∧ n = p ^ e * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdvd : p ∣ n
    · obtain ⟨m, hm⟩ := hdvd
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by nlinarith
      obtain ⟨e, u, hu_pos, hnot, hmu⟩ := ih m hm_lt hm_pos
      refine ⟨e + 1, u, hu_pos, hnot, ?_⟩
      rw [hm, hmu, pow_succ]; ring
    · exact ⟨0, n, hn, hdvd, by simp⟩

private lemma pow_dvd_pow_mul_iff {p e u j : ℕ} (hp : Nat.Prime p) (hu : ¬ (p ∣ u)) :
    p ^ j ∣ p ^ e * u ↔ j ≤ e := by
  constructor
  · intro hdvd
    by_contra hlt
    have hsplit : j = e + (j - e) := by omega
    rw [hsplit, pow_add] at hdvd
    have hdvd_u : p ^ (j - e) ∣ u :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp (by simpa [mul_assoc] using hdvd)
    have hp_dvd_pow : p ∣ p ^ (j - e) := dvd_pow_self p (by omega)
    exact hu (dvd_trans hp_dvd_pow hdvd_u)
  · intro hle
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) u

private lemma exact_pow_dvd_iff_eq {p e u j : ℕ} (hp : Nat.Prime p) (hu : ¬ (p ∣ u)) :
    (p ^ j ∣ p ^ e * u ∧ ¬ (p ^ (j + 1) ∣ p ^ e * u)) ↔ e = j := by
  rw [pow_dvd_pow_mul_iff hp hu, pow_dvd_pow_mul_iff hp hu]
  omega

private theorem hensel_lift_from_shell {k p j : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (w e u : Fin k → ℕ) (hu_not : ∀ i : Fin k, ¬ (p ∣ u i))
    (hw_decomp : ∀ i : Fin k, w i = p ^ (e i) * u i)
    (hlevel : ∀ r < j, (Finset.univ.filter (fun i : Fin k => e i = r)).card ≤ (p - 1) / 2)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (htop : ∀ i : Fin k, j ≤ e i →
      dist ((t₀ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
  have hstep : ∀ s ≤ j, ∃ t : ℝ, 0 ≤ t ∧
      ∀ i : Fin k, j - s ≤ e i →
        dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨t₀, ht₀, fun i hi => htop i (by omega)⟩
    | succ s ih =>
      intro hs_le
      obtain ⟨t_prev, ht_prev, hprev⟩ := ih (by omega)
      let r : ℕ := j - (s + 1)
      have hr_lt : r < j := by omega
      let Sr : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => e i = r)
      let badFor : Fin k → Finset (Fin p) := fun i =>
        Finset.univ.filter (fun x : Fin p =>
          ¬ (dist ((t_prev * (w i : ℝ) + ((x.val * u i : ℕ) : ℝ) / (p : ℝ) : ℝ) :
            UnitAddCircle) 0 ≥ 1 / (p : ℝ)))
      have hbad_card : ∀ i ∈ Sr, (badFor i).card ≤ 2 :=
        fun i _ => card_bad_shifts_le_two hp hp3 (t_prev * (w i : ℝ)) (u i) (hu_not i)
      let allBad : Finset (Fin p) := Sr.biUnion badFor
      have hallBad_lt : allBad.card < p := by
        calc
          allBad.card ≤ ∑ i ∈ Sr, (badFor i).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ Sr, 2 := Finset.sum_le_sum hbad_card
          _ = 2 * Sr.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left 2 (hlevel r hr_lt)
          _ ≤ p - 1 := Nat.mul_div_le (p - 1) 2
          _ < p := by omega
      have hex : (Finset.univ \ allBad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_fin] at hcard; omega
      obtain ⟨x₀, hx₀⟩ := hex
      have hx₀_not : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
      let t_next : ℝ := t_prev + (x₀.val : ℝ) / ((p ^ (r + 1) : ℕ) : ℝ)
      have ht_next : 0 ≤ t_next := by dsimp [t_next]; positivity
      refine ⟨t_next, ht_next, fun i hge => ?_⟩
      rcases eq_or_lt_of_le hge with hei_eq | hei_gt
      · have hi_Sr : i ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei_eq.symm⟩
        have hx₀_i : x₀ ∉ badFor i := fun h => hx₀_not (Finset.mem_biUnion.mpr ⟨i, hi_Sr, h⟩)
        have hgood : dist ((t_prev * (w i : ℝ) + ((x₀.val * u i : ℕ) : ℝ) / (p : ℝ) : ℝ) :
            UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
          by_contra hnot
          exact hx₀_i (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hnot⟩)
        have hrew : t_next * (w i : ℝ) =
            t_prev * (w i : ℝ) + ((x₀.val * u i : ℕ) : ℝ) / (p : ℝ) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
          have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by positivity
          dsimp [t_next]
          rw [hw_decomp i, ← hei_eq, pow_succ]
          push_cast
          field_simp [ne_of_gt hp_pos, ne_of_gt hpr_pos]
          ring
        rwa [hrew]
      · have hdvd_r1 : p ^ (r + 1) ∣ w i := by
          rw [hw_decomp i, pow_dvd_pow_mul_iff hp (hu_not i)]; omega
        obtain ⟨q_i, hqi⟩ := hdvd_r1
        have hrew : t_next * (w i : ℝ) = t_prev * (w i : ℝ) + ((x₀.val * q_i : ℕ) : ℝ) := by
          have hpr1_pos : (0 : ℝ) < ((p ^ (r + 1) : ℕ) : ℝ) := by positivity
          dsimp [t_next]
          rw [hqi]
          push_cast
          field_simp [ne_of_gt hpr1_pos]
        rw [hrew, unitAddCircle_add_natCast]
        exact hprev i (by omega)
  obtain ⟨t, ht0, hall⟩ := hstep j le_rfl
  exact ⟨t, ht0, fun i => hall i (by omega)⟩

private lemma card_not_dvd_ge_two {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (w : Fin k → ℕ)
    (hsub : ∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) :
    2 ≤ (Finset.univ.filter (fun i : Fin k => ¬ (p ∣ w i))).card := by
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ (p ∣ w i))
  by_contra hlt
  change ¬ (2 ≤ S₀.card) at hlt
  have hle1 : S₀.card ≤ 1 := by omega
  have hex_i₀ : ∃ i₀ : Fin k, ∀ i ∈ Finset.univ.erase i₀, p ∣ w i := by
    rcases S₀.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
    · refine ⟨⟨0, by omega⟩, fun i _ => ?_⟩
      by_contra hndvd
      have hmem : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hndvd⟩
      rw [hemp] at hmem; exact Finset.notMem_empty i hmem
    · refine ⟨i₀, fun i hi => ?_⟩
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      by_contra hndvd
      have hi_S₀ : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hndvd⟩
      have heq : i = i₀ := Finset.card_le_one.mp hle1 i hi_S₀ i₀ hi₀
      exact hne heq
  obtain ⟨i₀, hall_dvd⟩ := hex_i₀
  have hdvd_gcd : p ∣ (Finset.univ.erase i₀).gcd w := Finset.dvd_gcd hall_dvd
  rw [hsub i₀] at hdvd_gcd
  have := Nat.le_of_dvd zero_lt_one hdvd_gcd
  omega

private lemma lrc_small_divisor_sieve_gen {m K d : ℕ} (hd2 : 2 ≤ d) (hdK : d ≤ K + 1)
    (z : Fin m → ℕ) (hnot_dvd : ∀ r : Fin m, ¬ (d ∣ z r)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((K + 1 : ℕ) : ℝ) := by
  refine ⟨1 / (d : ℝ), by positivity, fun r => ?_⟩
  have hmod_ne : (1 * z r) % d ≠ 0 := by
    rw [one_mul]; intro h0; exact hnot_dvd r (Nat.dvd_of_mod_eq_zero h0)
  have hmod_ge : 1 ≤ (1 * z r) % d := Nat.one_le_iff_ne_zero.mpr hmod_ne
  have hmod_lt : (1 * z r) % d < d := Nat.mod_lt _ (by omega)
  have hmod_le : (1 * z r) % d ≤ d - 1 := by omega
  have hdist_d : dist ((((1 : ℝ) / (d : ℝ)) * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (d : ℝ) := by
    simpa [Nat.cast_one] using
      unitAddCircle_dist_ge_of_mod_Icc (N := d) (p := d) (by omega) hd2 1 (z r)
        (by nlinarith) (by nlinarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hdK_real : (d : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hdK
  exact le_trans (one_div_le_one_div_of_le hd_pos hdK_real) hdist_d

private theorem first_harmonic_padic_sieve_gen {m K q : ℕ} (hm : 1 ≤ m) (hq : Nat.Prime q)
    (hq3 : 3 ≤ q) (hqK : q ≤ K + 1) (z : Fin m → ℕ) (hz : ∀ r : Fin m, 0 < z r)
    (hdvd_q : ∃ r : Fin m, q ∣ z r)
    (h_no_conc : ¬ ∃ a : ℕ, (∃ r_hi : Fin m, q ^ (a + 1) ∣ z r_hi) ∧
      (q - 1) / 2 < (Finset.univ.filter (fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r))).card) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((K + 1 : ℕ) : ℝ) := by
  have hex := fun r => exists_pow_mul_not_dvd hq.two_le (z r) (hz r)
  let e : Fin m → ℕ := fun r => Classical.choose (hex r)
  let u : Fin m → ℕ := fun r => Classical.choose (Classical.choose_spec (hex r))
  have hu_spec : ∀ r, 0 < u r ∧ ¬ (q ∣ u r) ∧ z r = q ^ (e r) * u r :=
    fun r => Classical.choose_spec (Classical.choose_spec (hex r))
  have hu_not : ∀ r, ¬ (q ∣ u r) := fun r => (hu_spec r).2.1
  have hz_decomp : ∀ r, z r = q ^ (e r) * u r := fun r => (hu_spec r).2.2
  let top_e : ℕ := Finset.univ.sup e
  have he_le : ∀ r, e r ≤ top_e := fun r => Finset.le_sup (Finset.mem_univ r)
  obtain ⟨r_max, _, hr_max⟩ := Finset.exists_max_image Finset.univ e ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have he_max : e r_max = top_e :=
    le_antisymm (he_le r_max) (Finset.sup_le fun r _ => hr_max r (Finset.mem_univ r))
  have hlevel : ∀ a < top_e, (Finset.univ.filter (fun r : Fin m => e r = a)).card ≤ (q - 1) / 2 := by
    intro a ha_lt
    have hr_hi : q ^ (a + 1) ∣ z r_max := by
      rw [hz_decomp r_max, pow_dvd_pow_mul_iff hq (hu_not r_max)]; omega
    have hfilt_eq : Finset.univ.filter (fun r : Fin m => e r = a) =
        Finset.univ.filter (fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz_decomp r, exact_pow_dvd_iff_eq hq (hu_not r)]
    rw [hfilt_eq]
    by_contra hgt
    exact h_no_conc ⟨a, ⟨r_max, hr_hi⟩, Nat.lt_of_not_le hgt⟩
  -- At t₀ = 1 / q^(top_e + 1), every r with e r = top_e has t₀ * z r = u r / q, safe since ¬(q ∣ u r).
  let t₀ : ℝ := 1 / ((q ^ (top_e + 1) : ℕ) : ℝ)
  have ht₀_top : ∀ r : Fin m, top_e ≤ e r →
      dist ((t₀ * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (q : ℝ) := by
    intro r hge
    have heq : e r = top_e := le_antisymm (he_le r) hge
    have hrew : t₀ * (z r : ℝ) = ((1 : ℝ) / (q : ℝ)) * (u r : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hqt_pos : (0 : ℝ) < ((q ^ top_e : ℕ) : ℝ) := by positivity
      dsimp [t₀]
      rw [hz_decomp r, heq, pow_succ]
      push_cast
      field_simp [ne_of_gt hq_pos, ne_of_gt hqt_pos]
    rw [hrew]
    have hmod_ne : (1 * u r) % q ≠ 0 := by
      rw [one_mul]; intro h0; exact hu_not r (Nat.dvd_of_mod_eq_zero h0)
    have hmod_ge : 1 ≤ (1 * u r) % q := Nat.one_le_iff_ne_zero.mpr hmod_ne
    have hmod_lt : (1 * u r) % q < q := Nat.mod_lt _ (by omega)
    have hmod_le : (1 * u r) % q ≤ q - 1 := by omega
    simpa [Nat.cast_one] using
      unitAddCircle_dist_ge_of_mod_Icc (N := q) (p := q) (by omega) hq.two_le 1 (u r)
        (by nlinarith) (by nlinarith)
  obtain ⟨t, ht0, ht⟩ := hensel_lift_from_shell hq hq3 z e u hu_not hz_decomp hlevel
    t₀ (by dsimp [t₀]; positivity) ht₀_top
  refine ⟨t, ht0, fun r => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqK_r : (q : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast hqK
  exact le_trans (one_div_le_one_div_of_le hq_pos hqK_r) (ht r)

/- ### Module 3: Second-Harmonic & Unit-Seed Sieve on Reduced `m`-Tuples -/

private lemma div_pow_mod_pow_succ {p m : ℕ} (hp : 2 ≤ p) (a s : ℕ) (hs : s < p ^ m) :
    ((a * p ^ m + s) % p ^ (m + 1)) / p ^ m = a % p := by
  have hpm_pos : 0 < p ^ m := pow_pos (by omega) m
  have ha_eq : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
  have hlt : (a % p) * p ^ m + s < p ^ (m + 1) := by
    have hap : a % p ≤ p - 1 := by have := Nat.mod_lt a (by omega : 0 < p); omega
    calc
      (a % p) * p ^ m + s ≤ (p - 1) * p ^ m + s :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hap) s
      _ < (p - 1) * p ^ m + p ^ m := Nat.add_lt_add_left hs _
      _ = p ^ (m + 1) := by
        rw [pow_succ']
        cases p with
        | zero => omega
        | succ p' => simp [Nat.succ_mul]
  have hrew : a * p ^ m + s = ((a % p) * p ^ m + s) + p ^ (m + 1) * (a / p) := by
    conv_lhs => rw [ha_eq]
    rw [pow_succ']; ring
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hs, zero_add]

private theorem second_harmonic_filtering_step_gen {m p top_e lam₀ : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hm_ge : 1 ≤ top_e) (hlam₀_not : ¬ (p ∣ lam₀))
    (e u : Fin m → ℕ) (hu_not : ∀ r : Fin m, ¬ (p ∣ u r))
    (hlevel : ∀ a < top_e, (Finset.univ.filter (fun r : Fin m => e r = a)).card ≤ (p - 1) / 4) :
    ∀ t ≤ top_e, ∃ lam : ℕ, ¬ (p ∣ lam) ∧ lam % p = lam₀ % p ∧
      ∀ r : Fin m, top_e - t ≤ e r → e r < top_e →
        2 ≤ ((lam * (p ^ (e r) * u r)) % p ^ (top_e + 1)) / p ^ top_e ∧
        ((lam * (p ^ (e r) * u r)) % p ^ (top_e + 1)) / p ^ top_e ≤ p - 3 := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨lam₀, hlam₀_not, rfl, fun r hge hlt => by omega⟩
  | succ t ih =>
    intro ht_le
    obtain ⟨lam_prev, hlam_prev, hmod_prev, hprev⟩ := ih (by omega)
    let j : ℕ := top_e - (t + 1)
    have hj_lt : j < top_e := by omega
    let Sj : Finset (Fin m) := Finset.univ.filter (fun r => e r = j)
    let f_digit : Fin m → Fin p → ℕ :=
      fun r x => (((lam_prev * (1 + x.val * p ^ (top_e - j))) * (p ^ (e r) * u r)) %
        p ^ (top_e + 1)) / p ^ top_e
    have hdigit_formula : ∀ r ∈ Sj, ∀ x : Fin p,
        f_digit r x = ((((lam_prev * (p ^ j * u r)) % p ^ (top_e + 1)) / p ^ top_e) +
          x.val * (lam_prev * u r)) % p := by
      intro r hr x
      have her : e r = j := (Finset.mem_filter.mp hr).2
      dsimp [f_digit]; rw [her]
      let q₀ : ℕ := ((lam_prev * (p ^ j * u r)) % p ^ (top_e + 1)) / p ^ top_e
      let s₀ : ℕ := ((lam_prev * (p ^ j * u r)) % p ^ (top_e + 1)) % p ^ top_e
      have hs₀_lt : s₀ < p ^ top_e := Nat.mod_lt _ (pow_pos (by omega) top_e)
      have hrem_decomp : (lam_prev * (p ^ j * u r)) % p ^ (top_e + 1) = q₀ * p ^ top_e + s₀ := by
        dsimp only [q₀, s₀]; rw [mul_comm _ (p ^ top_e), Nat.div_add_mod]
      have hpow_add : p ^ (top_e - j) * p ^ j = p ^ top_e := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj_lt)]
      have hexpand : (lam_prev * (1 + x.val * p ^ (top_e - j))) * (p ^ j * u r) =
          lam_prev * (p ^ j * u r) + (x.val * (lam_prev * u r)) * p ^ top_e := by
        calc
          (lam_prev * (1 + x.val * p ^ (top_e - j))) * (p ^ j * u r)
            = lam_prev * (p ^ j * u r) + (x.val * (lam_prev * u r)) * (p ^ (top_e - j) * p ^ j) := by ring
          _ = lam_prev * (p ^ j * u r) + (x.val * (lam_prev * u r)) * p ^ top_e := by rw [hpow_add]
      have hmod_N : ((lam_prev * (1 + x.val * p ^ (top_e - j))) * (p ^ j * u r)) % p ^ (top_e + 1) =
          ((q₀ + x.val * (lam_prev * u r)) * p ^ top_e + s₀) % p ^ (top_e + 1) := by
        rw [hexpand]
        conv_lhs => rw [← Nat.div_add_mod (lam_prev * (p ^ j * u r)) (p ^ (top_e + 1)), hrem_decomp]
        have hring : p ^ (top_e + 1) * (lam_prev * (p ^ j * u r) / p ^ (top_e + 1)) +
            (q₀ * p ^ top_e + s₀) + x.val * (lam_prev * u r) * p ^ top_e =
            ((q₀ + x.val * (lam_prev * u r)) * p ^ top_e + s₀) +
            p ^ (top_e + 1) * (lam_prev * (p ^ j * u r) / p ^ (top_e + 1)) := by ring
        rw [hring, Nat.add_mul_mod_self_left]
      rw [hmod_N]
      exact div_pow_mod_pow_succ (by omega) (q₀ + x.val * (lam_prev * u r)) s₀ hs₀_lt
    let badFor : Fin m → Finset (Fin p) :=
      fun r => Finset.univ.filter (fun x : Fin p =>
        f_digit r x = 0 ∨ f_digit r x = 1 ∨ f_digit r x = p - 2 ∨ f_digit r x = p - 1)
    have hbad_card : ∀ r ∈ Sj, (badFor r).card ≤ 4 := by
      intro r hr
      have hb_not : ¬ (p ∣ lam_prev * u r) := fun hdvd =>
        (hp.dvd_mul.mp hdvd).elim hlam_prev (hu_not r)
      let g : Fin p → ℕ :=
        fun x => ((((lam_prev * (p ^ j * u r)) % p ^ (top_e + 1)) / p ^ top_e) +
          x.val * (lam_prev * u r)) % p
      have hg_inj : Function.Injective g := add_mul_mod_inj hp hb_not
      let F0 := Finset.univ.filter (fun x : Fin p => g x = 0)
      let F1 := Finset.univ.filter (fun x : Fin p => g x = 1)
      let F2 := Finset.univ.filter (fun x : Fin p => g x = p - 2)
      let F3 := Finset.univ.filter (fun x : Fin p => g x = p - 1)
      have hsub : badFor r ⊆ (F0 ∪ F1) ∪ (F2 ∪ F3) := by
        intro x hx; rw [Finset.mem_filter] at hx; rw [hdigit_formula r hr x] at hx
        rcases hx.2 with h0 | h1 | h2 | h3
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h3⟩))
      calc
        (badFor r).card ≤ ((F0 ∪ F1) ∪ (F2 ∪ F3)).card := Finset.card_le_card hsub
        _ ≤ (F0 ∪ F1).card + (F2 ∪ F3).card := Finset.card_union_le _ _
        _ ≤ (F0.card + F1.card) + (F2.card + F3.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ (1 + 1) + (1 + 1) := Nat.add_le_add
            (Nat.add_le_add (card_filter_eq_le_one _ hg_inj 0) (card_filter_eq_le_one _ hg_inj 1))
            (Nat.add_le_add (card_filter_eq_le_one _ hg_inj (p - 2)) (card_filter_eq_le_one _ hg_inj (p - 1)))
        _ = 4 := rfl
    let allBad : Finset (Fin p) := Sj.biUnion badFor
    have hallBad_lt : allBad.card < p := by
      calc
        allBad.card ≤ ∑ r ∈ Sj, (badFor r).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Sj, 4 := Finset.sum_le_sum hbad_card
        _ = 4 * Sj.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 * ((p - 1) / 4) := Nat.mul_le_mul_left 4 (hlevel j hj_lt)
        _ ≤ p - 1 := Nat.mul_div_le (p - 1) 4
        _ < p := by omega
    have hexists_good : (Finset.univ \ allBad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_fin] at hcard; omega
    obtain ⟨x₀, hx₀⟩ := hexists_good
    have hx₀_not_bad : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
    let lam : ℕ := lam_prev * (1 + x₀.val * p ^ (top_e - j))
    have hlam_mod : lam % p = lam₀ % p := by
      dsimp [lam]
      have hpow_split : p ^ (top_e - j) = p * p ^ (top_e - j - 1) := by
        conv_lhs => rw [show top_e - j = (top_e - j - 1) + 1 by omega, pow_succ']
      have hexp_p : lam_prev * (1 + x₀.val * p ^ (top_e - j)) =
          lam_prev + p * (lam_prev * x₀.val * p ^ (top_e - j - 1)) := by
        rw [hpow_split]; ring
      rw [hexp_p, Nat.add_mul_mod_self_left, hmod_prev]
    have hlam_not : ¬ (p ∣ lam) := by
      intro hdvd
      have h0 : lam % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [hlam_mod] at h0
      exact hlam₀_not (Nat.dvd_of_mod_eq_zero h0)
    refine ⟨lam, hlam_not, hlam_mod, fun r hge hlt => ?_⟩
    rcases eq_or_lt_of_le hge with her_eq | her_gt
    · have hr_mem : r ∈ Sj := Finset.mem_filter.mpr ⟨Finset.mem_univ r, her_eq.symm⟩
      have hx_not_r : x₀ ∉ badFor r := fun h => hx₀_not_bad (Finset.mem_biUnion.mpr ⟨r, hr_mem, h⟩)
      have hnot_or : ¬ (f_digit r x₀ = 0 ∨ f_digit r x₀ = 1 ∨ f_digit r x₀ = p - 2 ∨ f_digit r x₀ = p - 1) :=
        fun hor => hx_not_r (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hor⟩)
      have hlt_p : f_digit r x₀ < p := by
        dsimp [f_digit]
        have hlt_N := Nat.mod_lt ((lam_prev * (1 + x₀.val * p ^ (top_e - j))) * (p ^ (e r) * u r))
          (pow_pos (by omega : 0 < p) (top_e + 1))
        rw [pow_succ] at hlt_N; exact Nat.div_lt_of_lt_mul hlt_N
      change 2 ≤ f_digit r x₀ ∧ f_digit r x₀ ≤ p - 3; omega
    · have hmod_same : (lam * (p ^ (e r) * u r)) % p ^ (top_e + 1) =
          (lam_prev * (p ^ (e r) * u r)) % p ^ (top_e + 1) := by
        dsimp [lam]
        have he_split : top_e - j + e r = (top_e + 1) + (e r - (j + 1)) := by omega
        have hexp : (lam_prev * (1 + x₀.val * p ^ (top_e - j))) * (p ^ (e r) * u r) =
            lam_prev * (p ^ (e r) * u r) +
            p ^ (top_e + 1) * (lam_prev * x₀.val * u r * p ^ (e r - (j + 1))) := by
          calc
            (lam_prev * (1 + x₀.val * p ^ (top_e - j))) * (p ^ (e r) * u r)
              = lam_prev * (p ^ (e r) * u r) +
                (lam_prev * x₀.val * u r) * (p ^ (top_e - j) * p ^ (e r)) := by ring
            _ = lam_prev * (p ^ (e r) * u r) +
                (lam_prev * x₀.val * u r) * p ^ ((top_e + 1) + (e r - (j + 1))) := by
                  rw [← pow_add, he_split]
            _ = lam_prev * (p ^ (e r) * u r) +
                p ^ (top_e + 1) * (lam_prev * x₀.val * u r * p ^ (e r - (j + 1))) := by
                  rw [pow_add]; ring
        rw [hexp, Nat.add_mul_mod_self_left]
      rw [hmod_same]; exact hprev r (by omega) hlt

private theorem second_harmonic_padic_sieve_gen {m k p : ℕ} (hm : 1 ≤ m) (hk : 10 ≤ k)
    (hp : Nat.Prime p) (hpk_gt : k + 1 < p) (hp_ub : p ≤ 2 * k + 1)
    (z : Fin m → ℕ) (hz : ∀ r : Fin m, 0 < z r) (hdvd_p : ∃ r : Fin m, p ∣ z r)
    (h_no_conc : ¬ ((∃ a : ℕ, 1 ≤ a ∧ (∀ r : Fin m, ¬ (p ^ (a + 1) ∣ z r)) ∧
        (p - 3) / 2 < (Finset.univ.filter (fun r : Fin m => p ^ a ∣ z r)).card) ∨
      (∃ a : ℕ, (∃ r_hi : Fin m, p ^ (a + 1) ∣ z r_hi) ∧
        (p - 1) / 4 < (Finset.univ.filter (fun r : Fin m => p ^ a ∣ z r ∧ ¬ (p ^ (a + 1) ∣ z r))).card))) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  have hp5 : 5 ≤ p := by omega
  have hex := fun r => exists_pow_mul_not_dvd hp.two_le (z r) (hz r)
  let e : Fin m → ℕ := fun r => Classical.choose (hex r)
  let u : Fin m → ℕ := fun r => Classical.choose (Classical.choose_spec (hex r))
  have hu_spec : ∀ r, 0 < u r ∧ ¬ (p ∣ u r) ∧ z r = p ^ (e r) * u r :=
    fun r => Classical.choose_spec (Classical.choose_spec (hex r))
  have hu_not : ∀ r, ¬ (p ∣ u r) := fun r => (hu_spec r).2.1
  have hz_decomp : ∀ r, z r = p ^ (e r) * u r := fun r => (hu_spec r).2.2
  let top_e : ℕ := Finset.univ.sup e
  have he_le : ∀ r, e r ≤ top_e := fun r => Finset.le_sup (Finset.mem_univ r)
  have hm_ge : 1 ≤ top_e := by
    obtain ⟨r₀, hr₀⟩ := hdvd_p
    have he_pos : 1 ≤ e r₀ := by
      rcases Nat.eq_zero_or_pos (e r₀) with h0 | hpos
      · exfalso; rw [hz_decomp r₀, h0, pow_zero, one_mul] at hr₀; exact hu_not r₀ hr₀
      · exact hpos
    exact le_trans he_pos (he_le r₀)
  obtain ⟨r_max, _, hr_max⟩ := Finset.exists_max_image Finset.univ e ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have he_max : e r_max = top_e :=
    le_antisymm (he_le r_max) (Finset.sup_le fun r _ => hr_max r (Finset.mem_univ r))
  have hm_top_not : ∀ r : Fin m, ¬ (p ^ (top_e + 1) ∣ z r) := by
    intro r hdvd
    rw [hz_decomp r, pow_dvd_pow_mul_iff hp (hu_not r)] at hdvd
    have := he_le r; omega
  let Sm : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => e r = top_e)
  have hSm_eq : Sm = Finset.univ.filter (fun r : Fin m => p ^ top_e ∣ z r) := by
    ext r; simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hz_decomp r, pow_dvd_pow_mul_iff hp (hu_not r)]
    have := he_le r; omega
  have hSm_card : Sm.card ≤ (p - 3) / 2 := by
    rw [hSm_eq]; by_contra hgt
    exact h_no_conc (Or.inl ⟨top_e, hm_ge, hm_top_not, Nat.lt_of_not_le hgt⟩)
  have hlevel : ∀ a < top_e, (Finset.univ.filter (fun r : Fin m => e r = a)).card ≤ (p - 1) / 4 := by
    intro a ha_lt
    have hr_hi : p ^ (a + 1) ∣ z r_max := by
      rw [hz_decomp r_max, pow_dvd_pow_mul_iff hp (hu_not r_max)]; omega
    have hfilt_eq : Finset.univ.filter (fun r : Fin m => e r = a) =
        Finset.univ.filter (fun r : Fin m => p ^ a ∣ z r ∧ ¬ (p ^ (a + 1) ∣ z r)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hz_decomp r, exact_pow_dvd_iff_eq hp (hu_not r)]
    rw [hfilt_eq]; by_contra hgt
    exact h_no_conc (Or.inr ⟨a, ⟨r_max, hr_hi⟩, Nat.lt_of_not_le hgt⟩)
  let zeroFin : Fin p := ⟨0, by omega⟩
  let unitsFin : Finset (Fin p) := Finset.univ.erase zeroFin
  have hunits_card : unitsFin.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_fin]
  let badTop : Fin m → Finset (Fin p) :=
    fun r => unitsFin.filter (fun x => (x.val * u r) % p = 1 ∨ (x.val * u r) % p = p - 1)
  have hbadTop_card : ∀ r ∈ Sm, (badTop r).card ≤ 2 := by
    intro r _
    let g : Fin p → ℕ := fun x => (0 + x.val * u r) % p
    have hg_inj : Function.Injective g := add_mul_mod_inj hp (hu_not r)
    have hsub : badTop r ⊆
        (Finset.univ.filter (fun x => g x = 1)) ∪ (Finset.univ.filter (fun x => g x = p - 1)) := by
      intro x hx; rw [Finset.mem_filter] at hx
      have hgx : g x = (x.val * u r) % p := by dsimp [g]; rw [zero_add]
      rcases hx.2 with h1 | hp1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx.trans h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx.trans hp1⟩)
    calc
      (badTop r).card ≤ ((Finset.univ.filter (fun x => g x = 1)) ∪
          (Finset.univ.filter (fun x => g x = p - 1))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun x => g x = 1)).card +
          (Finset.univ.filter (fun x => g x = p - 1)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (card_filter_eq_le_one _ hg_inj 1)
          (card_filter_eq_le_one _ hg_inj (p - 1))
      _ = 2 := rfl
  let allBadTop : Finset (Fin p) := Sm.biUnion badTop
  have hallBadTop_lt : allBadTop.card < unitsFin.card := by
    rw [hunits_card]
    calc
      allBadTop.card ≤ ∑ r ∈ Sm, (badTop r).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Sm, 2 := Finset.sum_le_sum hbadTop_card
      _ = 2 * Sm.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * ((p - 3) / 2) := Nat.mul_le_mul_left 2 hSm_card
      _ ≤ p - 3 := Nat.mul_div_le (p - 3) 2
      _ < p - 1 := by omega
  have hex_top : (unitsFin \ allBadTop).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨x_top, hx_top⟩ := hex_top
  have hx_in_units : x_top ∈ unitsFin := (Finset.mem_sdiff.mp hx_top).1
  have hx_not_badTop : x_top ∉ allBadTop := (Finset.mem_sdiff.mp hx_top).2
  have hx_pos : 1 ≤ x_top.val := by
    have hne : x_top ≠ zeroFin := (Finset.mem_erase.mp hx_in_units).1
    have hv_ne : x_top.val ≠ 0 := fun hv => hne (Fin.ext hv)
    omega
  let lam₀ : ℕ := x_top.val
  have hlam₀_not : ¬ (p ∣ lam₀) := by
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; have := x_top.isLt; omega
  obtain ⟨lam, hlam_not, hlam_mod, hstep⟩ :=
    second_harmonic_filtering_step_gen hp hp5 hm_ge hlam₀_not e u hu_not hlevel top_e le_rfl
  let N : ℕ := p ^ (top_e + 1)
  have hN_pos : 0 < N := pow_pos (by omega) (top_e + 1)
  have hN_eq : N = p * p ^ top_e := pow_succ' p top_e
  have hpm_pos : 0 < p ^ top_e := pow_pos (by omega) top_e
  refine ⟨(lam : ℝ) / (N : ℝ), by positivity, fun r => ?_⟩
  rcases lt_or_eq_of_le (he_le r) with hlt | heq
  · obtain ⟨hq_lo, hq_hi⟩ := hstep r (by omega) hlt
    rw [← hz_decomp r] at hq_lo hq_hi
    let q_r : ℕ := ((lam * z r) % N) / p ^ top_e
    let s_r : ℕ := ((lam * z r) % N) % p ^ top_e
    have hs_lt : s_r < p ^ top_e := Nat.mod_lt _ hpm_pos
    have hrem_eq : (lam * z r) % N = p ^ top_e * q_r + s_r :=
      (Nat.div_add_mod ((lam * z r) % N) (p ^ top_e)).symm
    have hlo : N ≤ (k + 1) * ((lam * z r) % N) := by
      rw [hrem_eq, hN_eq]
      have hmul : 2 * p ^ top_e ≤ p ^ top_e * q_r := by
        rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hq_lo
      nlinarith
    have hhi : (k + 1) * ((lam * z r) % N) ≤ (k + 1 - 1) * N := by
      rw [Nat.add_sub_cancel, hrem_eq, hN_eq]
      have hmul : p ^ top_e * q_r ≤ p ^ top_e * (p - 3) := Nat.mul_le_mul_left _ hq_hi
      have hsub : p - 2 = (p - 3) + 1 := by omega
      have hlt_p2 : p ^ top_e * (p - 3) + s_r < p ^ top_e * (p - 2) := by
        rw [hsub, Nat.mul_add, Nat.mul_one]; omega
      have hle_p2 : p ^ top_e * q_r + s_r ≤ p ^ top_e * (p - 2) := by omega
      have hkp : (k + 1) * (p - 2) ≤ k * p := by
        have hp_ge2 : 2 ≤ p := by omega
        zify [hp_ge2] at hp_ub ⊢; nlinarith
      calc
        (k + 1) * (p ^ top_e * q_r + s_r) ≤ (k + 1) * (p ^ top_e * (p - 2)) :=
          Nat.mul_le_mul_left _ hle_p2
        _ = ((k + 1) * (p - 2)) * p ^ top_e := by ring
        _ ≤ (k * p) * p ^ top_e := Nat.mul_le_mul_right _ hkp
        _ = k * (p * p ^ top_e) := by ring
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (z r) hlo hhi
  · have hr_Sm : r ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩
    have hx_not_r : x_top ∉ badTop r := fun h => hx_not_badTop (Finset.mem_biUnion.mpr ⟨r, hr_Sm, h⟩)
    have htop_mod_eq : (lam * u r) % p = (lam₀ * u r) % p := by
      rw [Nat.mul_mod, hlam_mod, ← Nat.mul_mod]
    have hprod_not : ¬ (p ∣ lam * u r) := fun hdvd =>
      (hp.dvd_mul.mp hdvd).elim hlam_not (hu_not r)
    let r_u : ℕ := (lam * u r) % p
    have hru_ne0 : r_u ≠ 0 := fun h0 => hprod_not (Nat.dvd_of_mod_eq_zero h0)
    have hru_not_1_p1 : ¬ (r_u = 1 ∨ r_u = p - 1) := by
      intro hor; rw [show r_u = (lam * u r) % p from rfl, htop_mod_eq] at hor
      exact hx_not_r (Finset.mem_filter.mpr ⟨hx_in_units, hor⟩)
    have hru_lt : r_u < p := Nat.mod_lt _ (by omega)
    have hru_lo : 2 ≤ r_u := by omega
    have hru_hi : r_u ≤ p - 2 := by omega
    have hzr : z r = p ^ top_e * u r := by rw [hz_decomp r, heq]
    have hmod_eq : (lam * z r) % N = r_u * p ^ top_e := by
      dsimp [N]; rw [hzr]
      have hdiv := (Nat.div_add_mod (lam * u r) p).symm
      have hrew : lam * (p ^ top_e * u r) = r_u * p ^ top_e + p ^ (top_e + 1) * ((lam * u r) / p) := by
        calc lam * (p ^ top_e * u r) = (lam * u r) * p ^ top_e := by ring
          _ = (p * ((lam * u r) / p) + r_u) * p ^ top_e := by rw [← hdiv]
          _ = r_u * p ^ top_e + p ^ (top_e + 1) * ((lam * u r) / p) := by rw [pow_succ']; ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hru_lt hpm_pos
    have hlo : N ≤ (k + 1) * ((lam * z r) % N) := by
      rw [hmod_eq, hN_eq]
      have hmul : 2 * p ^ top_e ≤ r_u * p ^ top_e := Nat.mul_le_mul_right _ hru_lo
      nlinarith
    have hhi : (k + 1) * ((lam * z r) % N) ≤ (k + 1 - 1) * N := by
      rw [Nat.add_sub_cancel, hmod_eq, hN_eq]
      have hkp : (k + 1) * (p - 2) ≤ k * p := by
        have hp_ge2 : 2 ≤ p := by omega
        zify [hp_ge2] at hp_ub ⊢; nlinarith
      calc
        (k + 1) * (r_u * p ^ top_e) ≤ (k + 1) * ((p - 2) * p ^ top_e) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hru_hi)
        _ = ((k + 1) * (p - 2)) * p ^ top_e := by ring
        _ ≤ (k * p) * p ^ top_e := Nat.mul_le_mul_right _ hkp
        _ = k * (p * p ^ top_e) := by ring
    exact unitAddCircle_dist_ge_of_mod_Icc hN_pos (by omega) lam (z r) hlo hhi

private theorem large_prime_unit_sieve {m k q : ℕ} (hq : Nat.Prime q)
    (hq_lo : 2 * m + 2 ≤ q) (hq_ub : q ≤ 2 * k + 1)
    (z : Fin m → ℕ) (hndvd : ∀ r : Fin m, ¬ (q ∣ z r)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let zeroFin : Fin q := ⟨0, by omega⟩
  let unitsFin : Finset (Fin q) := Finset.univ.erase zeroFin
  have hunits_card : unitsFin.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ zeroFin), Finset.card_fin]
  let badFor : Fin m → Finset (Fin q) :=
    fun r => unitsFin.filter (fun x => (x.val * z r) % q = 1 ∨ (x.val * z r) % q = q - 1)
  have hbad_card : ∀ r ∈ (Finset.univ : Finset (Fin m)), (badFor r).card ≤ 2 := by
    intro r _
    let g : Fin q → ℕ := fun x => (0 + x.val * z r) % q
    have hg_inj : Function.Injective g := add_mul_mod_inj hq (hndvd r)
    have hsub : badFor r ⊆
        (Finset.univ.filter (fun x => g x = 1)) ∪ (Finset.univ.filter (fun x => g x = q - 1)) := by
      intro x hx; rw [Finset.mem_filter] at hx
      have hgx : g x = (x.val * z r) % q := by dsimp [g]; rw [zero_add]
      rcases hx.2 with h1 | hq1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx.trans h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx.trans hq1⟩)
    calc
      (badFor r).card ≤ ((Finset.univ.filter (fun x => g x = 1)) ∪
          (Finset.univ.filter (fun x => g x = q - 1))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun x => g x = 1)).card +
          (Finset.univ.filter (fun x => g x = q - 1)).card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (card_filter_eq_le_one _ hg_inj 1)
          (card_filter_eq_le_one _ hg_inj (q - 1))
      _ = 2 := rfl
  let allBad : Finset (Fin q) := Finset.univ.biUnion badFor
  have hallBad_lt : allBad.card < unitsFin.card := by
    rw [hunits_card]
    calc
      allBad.card ≤ ∑ r ∈ (Finset.univ : Finset (Fin m)), (badFor r).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)), 2 := Finset.sum_le_sum hbad_card
      _ = 2 * m := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
      _ < q - 1 := by omega
  have hex : (unitsFin \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨x₀, hx₀⟩ := hex
  have hx_units : x₀ ∈ unitsFin := (Finset.mem_sdiff.mp hx₀).1
  have hx_not_bad : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
  have hx_ne0 : x₀.val ≠ 0 := fun hv => (Finset.mem_erase.mp hx_units).1 (Fin.ext hv)
  have hx_not_dvd : ¬ (q ∣ x₀.val) := by
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; have := x₀.isLt; omega
  refine ⟨(x₀.val : ℝ) / (q : ℝ), by positivity, fun r => ?_⟩
  have hx_not_r : x₀ ∉ badFor r :=
    fun h => hx_not_bad (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
  have hprod_not : ¬ (q ∣ x₀.val * z r) :=
    fun hdvd => (hq.dvd_mul.mp hdvd).elim hx_not_dvd (hndvd r)
  let rem : ℕ := (x₀.val * z r) % q
  have hrem_ne0 : rem ≠ 0 := fun h0 => hprod_not (Nat.dvd_of_mod_eq_zero h0)
  have hrem_not : ¬ (rem = 1 ∨ rem = q - 1) :=
    fun hor => hx_not_r (Finset.mem_filter.mpr ⟨hx_units, hor⟩)
  have hrem_lt : rem < q := Nat.mod_lt _ (by omega)
  have hrem_lo : 2 ≤ rem := by omega
  have hrem_hi : rem ≤ q - 2 := by omega
  have hlo : q ≤ (k + 1) * rem := by
    have : 2 ≤ k + 1 := by omega
    nlinarith
  have hhi : (k + 1) * rem ≤ (k + 1 - 1) * q := by
    rw [Nat.add_sub_cancel]
    have hq_ge2 : 2 ≤ q := by omega
    have hkq : (k + 1) * (q - 2) ≤ k * q := by
      zify [hq_ge2] at hq_ub ⊢; nlinarith
    exact le_trans (Nat.mul_le_mul_left (k + 1) hrem_hi) hkq
  exact unitAddCircle_dist_ge_of_mod_Icc (by omega) (by omega) x₀.val (z r) hlo hhi

/- ### Module 4: Giant-Shell `(q, c)`-Thinning Sieve -/

private theorem giant_shell_thinning_sieve {m k q c : ℕ} (hk : 10 ≤ k) (hp : Nat.Prime (k + 1))
    (hq2 : 2 ≤ q) (hq_not : ¬ ((k + 1) ∣ q)) (hc1 : 1 ≤ c) (_hcq : c < q)
    (z : Fin m → ℕ)
    (hV : ∀ r : Fin m, (k + 1) ∣ z r →
      q ≤ (k + 1) * ((c * (z r / (k + 1))) % q) ∧
      (k + 1) * ((c * (z r / (k + 1))) % q) ≤ k * q)
    (hU : (Finset.univ.filter (fun r : Fin m =>
      ¬ ((k + 1) ∣ z r) ∧ ¬ (q ∣ c * z r))).card ≤ k / 2 - 1) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ r : Fin m, dist ((t * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  let p : ℕ := k + 1
  have hp3 : 3 ≤ p := by omega
  have hk_even : 2 * (k / 2) = k := by
    have hnot2 : ¬ (2 ∣ k + 1) := by
      intro hd2; rcases hp.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
    omega
  let B₀ : Finset (Fin p) := Finset.univ.filter (fun x : Fin p => (c + x.val * q) % p = 0)
  have hB₀_card : B₀.card ≤ 1 :=
    card_filter_eq_le_one _ (add_mul_mod_inj hp hq_not) 0
  let U_nd : Finset (Fin m) :=
    Finset.univ.filter (fun r : Fin m => ¬ (p ∣ z r) ∧ ¬ (q ∣ c * z r))
  let badU : Fin m → Finset (Fin p) := fun r =>
    Finset.univ.filter (fun x : Fin p =>
      ¬ (dist (((((c * z r : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)) +
        ((x.val * z r : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ)))
  have hbadU_card : ∀ r ∈ U_nd, (badU r).card ≤ 2 := by
    intro r hr
    have hr_not : ¬ (p ∣ z r) := (Finset.mem_filter.mp hr).2.1
    exact card_bad_shifts_le_two hp hp3 (((c * z r : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)) (z r) hr_not
  let allBad : Finset (Fin p) := B₀ ∪ U_nd.biUnion badU
  have hallBad_lt : allBad.card < p := by
    calc
      allBad.card ≤ B₀.card + (U_nd.biUnion badU).card := Finset.card_union_le _ _
      _ ≤ 1 + ∑ r ∈ U_nd, (badU r).card := Nat.add_le_add hB₀_card Finset.card_biUnion_le
      _ ≤ 1 + ∑ _ ∈ U_nd, 2 := Nat.add_le_add le_rfl (Finset.sum_le_sum hbadU_card)
      _ = 1 + 2 * U_nd.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 1 + 2 * (k / 2 - 1) := Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2 hU)
      _ < p := by dsimp [p]; omega
  have hex : (Finset.univ \ allBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_fin] at hcard; omega
  obtain ⟨x₀, hx₀⟩ := hex
  have hx₀_not : x₀ ∉ allBad := (Finset.mem_sdiff.mp hx₀).2
  have hx₀_not_B₀ : x₀ ∉ B₀ := fun h => hx₀_not (Finset.mem_union_left _ h)
  have hx₀_not_U : x₀ ∉ U_nd.biUnion badU := fun h => hx₀_not (Finset.mem_union_right _ h)
  let t : ℝ := ((q * x₀.val + c : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)
  refine ⟨t, by dsimp [t]; positivity, fun r => ?_⟩
  by_cases hdvd_p : p ∣ z r
  · -- Upper multiple in V: p ∣ z r, so t * z r = (c / q) * (z r / p) + integer.
    let v : ℕ := z r / p
    have hzv : z r = p * v := (Nat.mul_div_cancel' hdvd_p).symm
    have hrew : t * (z r : ℝ) = ((c : ℝ) / (q : ℝ)) * (v : ℝ) + ((x₀.val * v : ℕ) : ℝ) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      dsimp [t]
      rw [hzv]
      push_cast
      field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
      ring
    rw [hrew, unitAddCircle_add_natCast]
    obtain ⟨hlo, hhi⟩ := hV r hdvd_p
    have hhi' : p * ((c * v) % q) ≤ (p - 1) * q := by
      change (k + 1) * ((c * (z r / (k + 1))) % q) ≤ (k + 1 - 1) * q
      rw [Nat.add_sub_cancel]
      exact hhi
    exact unitAddCircle_dist_ge_of_mod_Icc (by omega) (by omega) c v hlo hhi'
  · by_cases hdvd_q : q ∣ c * z r
    · -- Divisible element in U: c * z r = q * b_r, so t * z r = (x₀ * z r + b_r) / p.
      obtain ⟨b_r, hbr⟩ := hdvd_q
      have hmul_eq : (q * x₀.val + c) * z r = q * (x₀.val * z r + b_r) := by
        calc (q * x₀.val + c) * z r = q * (x₀.val * z r) + c * z r := by ring
          _ = q * (x₀.val * z r) + q * b_r := by rw [hbr]
          _ = q * (x₀.val * z r + b_r) := by ring
      have hrew : t * (z r : ℝ) = (((1 : ℕ) : ℝ) / (p : ℝ)) * ((x₀.val * z r + b_r : ℕ) : ℝ) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        have hmul_r : ((q * x₀.val + c : ℕ) : ℝ) * (z r : ℝ) =
            (q : ℝ) * ((x₀.val * z r + b_r : ℕ) : ℝ) := by exact_mod_cast hmul_eq
        dsimp [t]
        push_cast at hmul_r ⊢
        field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
        linarith
      rw [hrew]
      have hnot_dvd_sum : ¬ (p ∣ 1 * (x₀.val * z r + b_r)) := by
        rw [one_mul]; intro hdvd_sum
        have hdvd_qsum : p ∣ q * (x₀.val * z r + b_r) := dvd_mul_of_dvd_right hdvd_sum q
        rw [← hmul_eq] at hdvd_qsum
        rcases hp.dvd_mul.mp hdvd_qsum with hqc | hzr
        · have hmod0 : (c + x₀.val * q) % p = 0 := by
            rw [show c + x₀.val * q = q * x₀.val + c by ring]
            exact Nat.mod_eq_zero_of_dvd hqc
          exact hx₀_not_B₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hmod0⟩)
        · exact hdvd_p hzr
      have hmod_ne : (1 * (x₀.val * z r + b_r)) % p ≠ 0 :=
        fun h0 => hnot_dvd_sum (Nat.dvd_of_mod_eq_zero h0)
      have hmod_ge : 1 ≤ (1 * (x₀.val * z r + b_r)) % p := Nat.one_le_iff_ne_zero.mpr hmod_ne
      have hmod_lt : (1 * (x₀.val * z r + b_r)) % p < p := Nat.mod_lt _ (by omega)
      have hmod_le : (1 * (x₀.val * z r + b_r)) % p ≤ p - 1 := by omega
      exact unitAddCircle_dist_ge_of_mod_Icc (N := p) (p := p) (by omega) (by omega) 1
        (x₀.val * z r + b_r) (by nlinarith) (by nlinarith)
    · -- Non-divisible element in U_nd: protected directly by x₀ ∉ badU r.
      have hr_U : r ∈ U_nd := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdvd_p, hdvd_q⟩
      have hx₀_r : x₀ ∉ badU r := fun h => hx₀_not_U (Finset.mem_biUnion.mpr ⟨r, hr_U, h⟩)
      have hgood : dist (((((c * z r : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)) +
          ((x₀.val * z r : ℕ) : ℝ) / (p : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
        by_contra hnot
        exact hx₀_r (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hnot⟩)
      have hrew : t * (z r : ℝ) =
          (((c * z r : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)) + ((x₀.val * z r : ℕ) : ℝ) / (p : ℝ) := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        dsimp [t]
        push_cast
        field_simp [ne_of_gt hq_pos, ne_of_gt hp_pos]
        ring
      rwa [hrew]

end

end ReductionProofs

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1.H2 := by
  intro h1 h2 h3 k hk10 hp_k1 w hw_pos hw_mono hw_gcd hw_sub h_sdiv hM_ge h_conc _ _ _ hsum_le
  obtain ⟨j, hj1, ⟨i_hi, hi_hi⟩, hLj_ge⟩ := h_conc
  let p : ℕ := k + 1
  have hp2 : 2 ≤ p := by omega
  have hp3 : 3 ≤ p := by omega
  have hk_even : 2 * (k / 2) = k := by
    have hnot2 : ¬ (2 ∣ k + 1) := by
      intro hd2; rcases hp_k1.eq_one_or_self_of_dvd 2 hd2 with h | h <;> omega
    omega
  -- Step 1: p-adic valuation decomposition of w and shell bounds.
  have hex := fun i => exists_pow_mul_not_dvd hp2 (w i) (hw_pos i)
  let e : Fin k → ℕ := fun i => Classical.choose (hex i)
  let u : Fin k → ℕ := fun i => Classical.choose (Classical.choose_spec (hex i))
  have hu_spec : ∀ i, 0 < u i ∧ ¬ (p ∣ u i) ∧ w i = p ^ (e i) * u i :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex i))
  have hu_not : ∀ i, ¬ (p ∣ u i) := fun i => (hu_spec i).2.1
  have hw_decomp : ∀ i, w i = p ^ (e i) * u i := fun i => (hu_spec i).2.2
  let S₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => ¬ (p ∣ w i))
  have hS₀_ge2 : 2 ≤ S₀.card := card_not_dvd_ge_two (by omega) hp2 w hw_sub
  let Lj : Finset (Fin k) := Finset.univ.filter (fun i : Fin k =>
    p ^ j ∣ w i ∧ ¬ (p ^ (j + 1) ∣ w i))
  have hLj_ge' : k / 2 + 1 ≤ Lj.card := hLj_ge
  let S_hi : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p ^ (j + 1) ∣ w i)
  let S_ge_j : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => p ^ j ∣ w i)
  have hi_hi_mem : i_hi ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ i_hi, hi_hi⟩
  have hS_hi_ge1 : 1 ≤ S_hi.card := Finset.one_le_card.mpr ⟨i_hi, hi_hi_mem⟩
  have hdisj_Lj_hi : Disjoint Lj S_hi := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.mp hi1).2.2 (Finset.mem_filter.mp hi2).2
  have hunion_ge_j : Lj ∪ S_hi = S_ge_j := by
    ext i; simp only [Lj, S_hi, S_ge_j, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact dvd_trans (Nat.pow_dvd_pow p (by omega : j ≤ j + 1)) h2
    · intro h1
      by_cases h2 : p ^ (j + 1) ∣ w i
      · exact Or.inr h2
      · exact Or.inl ⟨h1, h2⟩
  have hcard_ge_j_split : S_ge_j.card = Lj.card + S_hi.card := by
    rw [← hunion_ge_j, Finset.card_union_of_disjoint hdisj_Lj_hi]
  have hdisj_ge_j_S₀ : Disjoint S_ge_j S₀ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hdvd_pj : p ^ j ∣ w i := (Finset.mem_filter.mp hi1).2
    have hdvd_p : p ∣ w i := dvd_trans (dvd_pow_self p (by omega)) hdvd_pj
    exact (Finset.mem_filter.mp hi2).2 hdvd_p
  have hsum_le_k : S_ge_j.card + S₀.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj_ge_j_S₀]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_fin])
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, S_ge_j.card = m := ⟨S_ge_j.card, rfl⟩
  have hm_lo : k / 2 + 2 ≤ m := by omega
  have hm_hi : m ≤ k - 2 := by omega
  have hm_pos : 1 ≤ m := by omega
  have hlevel : ∀ r < j, (Finset.univ.filter (fun i : Fin k => e i = r)).card ≤ (p - 1) / 2 := by
    intro r hr_lt
    let Sr : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => e i = r)
    have hdisj_Sr : Disjoint Sr S_ge_j := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have her : e i = r := (Finset.mem_filter.mp hi1).2
      have hge : j ≤ e i :=
        (pow_dvd_pow_mul_iff hp_k1 (hu_not i)).mp (by rw [← hw_decomp i]; exact (Finset.mem_filter.mp hi2).2)
      omega
    have hSr_sum : Sr.card + m ≤ k := by
      rw [← hm_def, ← Finset.card_union_of_disjoint hdisj_Sr]
      exact (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_fin])
    change Sr.card ≤ (p - 1) / 2
    dsimp [p]; omega
  -- Step 2: Construct primitive ordered m-tuple z : Fin m -> N on S_{>= j}.
  let emb : Fin m ↪o Fin k := S_ge_j.orderEmbOfFin hm_def
  have hemb_mem : ∀ r : Fin m, emb r ∈ S_ge_j := fun r => S_ge_j.orderEmbOfFin_mem hm_def r
  have hemb_dvd : ∀ r : Fin m, p ^ j ∣ w (emb r) := fun r => (Finset.mem_filter.mp (hemb_mem r)).2
  let z₀ : Fin m → ℕ := fun r => w (emb r) / p ^ j
  have hz₀_eq : ∀ r : Fin m, p ^ j * z₀ r = w (emb r) :=
    fun r => Nat.mul_div_cancel' (hemb_dvd r)
  have hz₀_pos : ∀ r : Fin m, 0 < z₀ r := by
    intro r
    have hw_r : 0 < w (emb r) := hw_pos (emb r)
    rcases Nat.eq_zero_or_pos (z₀ r) with h0 | hpos
    · exfalso; rw [← hz₀_eq r, h0, mul_zero] at hw_r; omega
    · exact hpos
  let g : ℕ := Finset.univ.gcd z₀
  have hg_dvd : ∀ r : Fin m, g ∣ z₀ r := fun r => Finset.gcd_dvd (Finset.mem_univ r)
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · exfalso
      have hz00 : z₀ ⟨0, hm_pos⟩ = 0 := by
        have hd0 : g ∣ z₀ ⟨0, hm_pos⟩ := hg_dvd ⟨0, hm_pos⟩
        rw [h0] at hd0
        exact zero_dvd_iff.mp hd0
      have := hz₀_pos ⟨0, hm_pos⟩; omega
    · exact hpos
  let z : Fin m → ℕ := fun r => z₀ r / g
  have hgz_eq : ∀ r : Fin m, g * z r = z₀ r := fun r => Nat.mul_div_cancel' (hg_dvd r)
  have hw_emb_eq : ∀ r : Fin m, w (emb r) = (p ^ j * g) * z r := by
    intro r; rw [mul_assoc, hgz_eq r, hz₀_eq r]
  have hz_pos : ∀ r : Fin m, 0 < z r := by
    intro r
    have hz0r := hz₀_pos r
    rcases Nat.eq_zero_or_pos (z r) with h0 | hpos
    · exfalso; rw [← hgz_eq r, h0, mul_zero] at hz0r; omega
    · exact hpos
  have hz_mono : StrictMono z := by
    intro r₁ r₂ hlt
    have hw_lt : w (emb r₁) < w (emb r₂) := hw_mono (emb.strictMono hlt)
    rw [hw_emb_eq r₁, hw_emb_eq r₂] at hw_lt
    exact (Nat.mul_lt_mul_left (Nat.mul_pos (pow_pos (by omega) j) hg_pos)).mp hw_lt
  have hz_gcd : Finset.univ.gcd z = 1 := by
    let d : ℕ := Finset.univ.gcd z
    have hd_all : ∀ r : Fin m, g * d ∣ z₀ r := by
      intro r
      rw [← hgz_eq r]
      exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd (Finset.mem_univ r))
    have hgd_dvd : g * d ∣ g := Finset.dvd_gcd (fun r _ => hd_all r)
    have hd1 : d ∣ 1 := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hgd_dvd)
    exact Nat.eq_one_of_dvd_one hd1
  -- Show ¬(p ∣ g) via any element of Lj.
  have hLj_nonempty : Lj.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i_lj, hi_lj⟩ := hLj_nonempty
  have hi_lj_ge : i_lj ∈ S_ge_j := by
    rw [← hunion_ge_j]; exact Finset.mem_union_left _ hi_lj
  have hrange_emb : Set.range emb = (S_ge_j : Set (Fin k)) := S_ge_j.range_orderEmbOfFin hm_def
  have hex_r_lj : ∃ r : Fin m, emb r = i_lj := by
    have : i_lj ∈ Set.range emb := by rw [hrange_emb]; exact hi_lj_ge
    exact this
  obtain ⟨r_lj, hr_lj⟩ := hex_r_lj
  have hg_not_p : ¬ (p ∣ g) := by
    intro hp_g
    have hdvd_z0 : p ∣ z₀ r_lj := dvd_trans hp_g (hg_dvd r_lj)
    have hdvd_w : p ^ (j + 1) ∣ w i_lj := by
      rw [← hr_lj, ← hz₀_eq r_lj, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ j) hdvd_z0
    exact (Finset.mem_filter.mp hi_lj).2.2 hdvd_w
  -- Exact correspondence of ¬(p ∣ z r) with Lj, and (p ∣ z r) with S_hi.
  let U_z : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => ¬ (p ∣ z r))
  let V_z : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => p ∣ z r)
  have hUz_map : U_z.map emb.toEmbedding = Lj := by
    ext i
    simp only [U_z, Lj, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
       RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨r, hr_not_p, rfl⟩
      refine ⟨hemb_dvd r, ?_⟩
      intro hdvd_j1
      rw [hw_emb_eq r, pow_succ, mul_assoc] at hdvd_j1
      have hp_gz : p ∣ g * z r :=
        (Nat.mul_dvd_mul_iff_left (pow_pos (by omega) j)).mp hdvd_j1
      exact (hp_k1.dvd_mul.mp hp_gz).elim hg_not_p hr_not_p
    · rintro ⟨hdvd_j, hnot_j1⟩
      have hi_mem : i ∈ Set.range emb := by
        rw [hrange_emb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdvd_j⟩
      obtain ⟨r, rfl⟩ := hi_mem
      refine ⟨r, ?_, rfl⟩
      intro hp_zr
      apply hnot_j1
      rw [hw_emb_eq r, pow_succ, mul_assoc]
      exact Nat.mul_dvd_mul_left (p ^ j) (dvd_mul_of_dvd_right hp_zr g)
  have hUz_card : U_z.card = Lj.card := by
    rw [← hUz_map, Finset.card_map]
  have hUz_sdiff : Finset.univ \ V_z = U_z := by
    ext r; simp [U_z, V_z]
  have hUV_sum : U_z.card + V_z.card = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V_z)
    rwa [hUz_sdiff, Finset.card_fin] at h
  have hVz_card : V_z.card = S_hi.card := by omega
  have hUz_ge : k / 2 + 1 ≤ U_z.card := by rw [hUz_card]; exact hLj_ge
  have hVz_ge1 : 1 ≤ V_z.card := by rw [hVz_card]; exact hS_hi_ge1
  have hVz_le : V_z.card ≤ k / 2 - 3 := by omega
  -- Subset-GCD sum bound on z.
  have hz_sum_le : p * (∑ T ∈ (Finset.univ : Finset (Fin m)).powerset.erase ∅, T.gcd z) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) := by
    let P_m : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powerset.erase ∅
    let P_k : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powerset.erase ∅
    let f_set : Finset (Fin m) → Finset (Fin k) := fun T => T.map emb.toEmbedding
    have hf_inj : Function.Injective f_set := Finset.map_injective emb.toEmbedding
    have himg_sub : P_m.image f_set ⊆ P_k := by
      intro S hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      have hT_ne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      simp [f_set, hT_ne]
    have hterm_le : ∀ T ∈ P_m, p * T.gcd z ≤ (f_set T).gcd w := by
      intro T hT
      have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1
      obtain ⟨r₀, hr₀⟩ := hT_ne
      have hr₀_map : emb r₀ ∈ f_set T := Finset.mem_map.mpr ⟨r₀, hr₀, rfl⟩
      have hgw_pos : 0 < (f_set T).gcd w := by
        rcases Nat.eq_zero_or_pos ((f_set T).gcd w) with h0 | hpos
        · exfalso
          have hd0 : 0 ∣ w (emb r₀) := h0 ▸ Finset.gcd_dvd hr₀_map
          have hw0 : w (emb r₀) = 0 := zero_dvd_iff.mp hd0
          have := hw_pos (emb r₀); omega
        · exact hpos
      have hdvd_gw : (p ^ j * g) * T.gcd z ∣ (f_set T).gcd w := by
        refine Finset.dvd_gcd (fun i hi => ?_)
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
        change (p ^ j * g) * T.gcd z ∣ w (emb r)
        rw [hw_emb_eq r]
        exact Nat.mul_dvd_mul_left (p ^ j * g) (Finset.gcd_dvd hr)
      have hp_le_pjg : p ≤ p ^ j * g := by
        calc p = p ^ 1 * 1 := by simp
          _ ≤ p ^ j * g := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hj1) hg_pos
      exact le_trans (Nat.mul_le_mul_right (T.gcd z) hp_le_pjg) (Nat.le_of_dvd hgw_pos hdvd_gw)
    calc
      p * ∑ T ∈ P_m, T.gcd z = ∑ T ∈ P_m, p * T.gcd z := Finset.mul_sum _ _ _
      _ ≤ ∑ T ∈ P_m, (f_set T).gcd w := Finset.sum_le_sum hterm_le
      _ = ∑ S ∈ P_m.image f_set, S.gcd w :=
          (Finset.sum_image (fun a _ b _ h => hf_inj h)).symm
      _ ≤ ∑ S ∈ P_k, S.gcd w := Finset.sum_le_sum_of_subset himg_sub
      _ ≤ (Nat.choose (k + 1) 2) ^ (k - 1) := hsum_le
  -- Step 3: Lifting principle from z to w.
  suffices h_sol_z : ∃ τ : ℝ, τ ≥ 0 ∧
      ∀ r : Fin m, dist ((τ * (z r : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ) by
    obtain ⟨τ, hτ0, hτ⟩ := h_sol_z
    let t₀ : ℝ := τ / (((p ^ j * g : ℕ) : ℝ))
    have ht₀_nonneg : 0 ≤ t₀ := by dsimp [t₀]; positivity
    have ht₀_top : ∀ i : Fin k, j ≤ e i →
        dist ((t₀ * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (p : ℝ) := by
      intro i hge
      have hdvd_i : p ^ j ∣ w i := by
        rw [hw_decomp i, pow_dvd_pow_mul_iff hp_k1 (hu_not i)]; exact hge
      have hi_mem : i ∈ Set.range emb := by
        rw [hrange_emb]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdvd_i⟩
      obtain ⟨r, rfl⟩ := hi_mem
      have hrew : t₀ * (w (emb r) : ℝ) = τ * (z r : ℝ) := by
        have hpjg_pos : (0 : ℝ) < (((p ^ j * g : ℕ) : ℝ)) := by
          exact_mod_cast Nat.mul_pos (pow_pos (by omega) j) hg_pos
        dsimp [t₀]
        rw [hw_emb_eq r]
        push_cast
        field_simp [ne_of_gt hpjg_pos]
      rw [hrew]
      exact hτ r
    exact hensel_lift_from_shell hp_k1 hp3 w e u hu_not hw_decomp hlevel t₀ ht₀_nonneg ht₀_top
  -- Step 4: Apply unconditional sieves directly to z before dispatching to H1, H2, H3.
  by_cases hz_sdiv : ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ r : Fin m, d ∣ z r
  · by_cases hz_c1 : ∀ q : ℕ, Nat.Prime q → 3 ≤ q → q ≤ k →
        ∃ a : ℕ, (∃ r_hi : Fin m, q ^ (a + 1) ∣ z r_hi) ∧
          (q - 1) / 2 < (Finset.univ.filter (fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r))).card
    · by_cases hz_lprime : ∀ q : ℕ, Nat.Prime q → 2 * m + 2 ≤ q → q ≤ 2 * k + 1 → ∃ r : Fin m, q ∣ z r
      · by_cases hz_c2 : ∀ q : ℕ, Nat.Prime q → k + 1 < q → q ≤ 2 * k + 1 → (∃ r : Fin m, q ∣ z r) →
            (∃ a : ℕ, 1 ≤ a ∧ (∀ r : Fin m, ¬ (q ^ (a + 1) ∣ z r)) ∧
              (q - 3) / 2 < (Finset.univ.filter (fun r : Fin m => q ^ a ∣ z r)).card) ∨
            (∃ a : ℕ, (∃ r_hi : Fin m, q ^ (a + 1) ∣ z r_hi) ∧
              (q - 1) / 4 < (Finset.univ.filter (fun r : Fin m => q ^ a ∣ z r ∧ ¬ (q ^ (a + 1) ∣ z r))).card)
        · by_cases hz_thin : ∀ q c : ℕ, 2 ≤ q → ¬ ((k + 1) ∣ q) → 1 ≤ c → c < q →
              (∀ r : Fin m, (k + 1) ∣ z r →
                q ≤ (k + 1) * ((c * (z r / (k + 1))) % q) ∧
                (k + 1) * ((c * (z r / (k + 1))) % q) ≤ k * q) →
              k / 2 ≤ (Finset.univ.filter (fun r : Fin m => ¬ ((k + 1) ∣ z r) ∧ ¬ (q ∣ c * z r))).card
          · -- Dispatch across m = 7 (H1), m in {8, 9} (H2), and m >= 10 (H3).
            rcases le_or_gt m 7 with hm7 | hm_gt7
            · have hm_eq7 : m = 7 := by omega
              have hk_eq10 : k = 10 := by omega
              subst hk_eq10
              subst hm_eq7
              have hUz_eq6 : (Finset.univ.filter (fun r : Fin 7 => ¬ (11 ∣ z r))).card = 6 := by
                change U_z.card = 6; omega
              have hVz_eq1 : (Finset.univ.filter (fun r : Fin 7 => 11 ∣ z r)).card = 1 := by
                change V_z.card = 1; omega
              have hd17 : ∃ r : Fin 7, 17 ∣ z r := hz_lprime 17 (by decide) (by omega) (by omega)
              have hd19 : ∃ r : Fin 7, 19 ∣ z r := hz_lprime 19 (by decide) (by omega) (by omega)
              have hsum10 : 11 * (∑ T ∈ (Finset.univ : Finset (Fin 7)).powerset.erase ∅, T.gcd z) ≤ 55 ^ 9 := by
                have hc55 : Nat.choose 11 2 = 55 := by decide
                dsimp [p] at hz_sum_le
                rwa [hc55] at hz_sum_le
              obtain ⟨τ, hτ0, hτ⟩ := h1 z hz_pos hz_mono hz_gcd hz_sdiv hUz_eq6 hVz_eq1
                hd17 hd19 hz_c1 hz_thin hsum10
              refine ⟨τ, hτ0, fun r => ?_⟩
              have h11 : ((10 + 1 : ℕ) : ℝ) = (11 : ℝ) := by norm_num
              rw [h11]
              exact hτ r
            · rcases le_or_gt m 9 with hm9 | hm_gt9
              · have hk_le12 : k ≤ 12 := by
                  have hk_le14 : k ≤ 14 := by omega
                  by_contra hgt12
                  have hk14 : k = 14 := by omega
                  rw [hk14] at hp_k1
                  exact absurd hp_k1 (by decide)
                exact h2 k m hk10 hk_le12 hp_k1 (by omega) hm9 hm_hi z hz_pos hz_mono hz_gcd
                  hz_sdiv hUz_ge hVz_ge1 hVz_le hz_c1 hz_lprime hz_thin hz_sum_le
              · exact h3 k m (by omega) hp_k1 (by omega) hm_hi z hz_pos hz_mono hz_gcd
                  hz_sdiv hUz_ge hVz_ge1 hVz_le hz_c1 hz_lprime hz_c2 hz_thin hz_sum_le
          · simp only [not_forall] at hz_thin
            obtain ⟨q, c, hq2, hq_not, hc1, hcq, hV_ok, hU_lt⟩ := hz_thin
            exact giant_shell_thinning_sieve hk10 hp_k1 hq2 hq_not hc1 hcq z hV_ok (by omega)
        · simp only [not_forall] at hz_c2
          obtain ⟨q, hq, hqk_gt, hq_ub, hdvd_q, hno⟩ := hz_c2
          exact second_harmonic_padic_sieve_gen hm_pos hk10 hq hqk_gt hq_ub z hz_pos hdvd_q hno
      · simp only [not_forall, not_exists] at hz_lprime
        obtain ⟨q, hq, hq_lo, hq_ub, hndvd⟩ := hz_lprime
        exact large_prime_unit_sieve hq hq_lo hq_ub z hndvd
    · simp only [not_forall] at hz_c1
      obtain ⟨q, hq, hq3, hqk, hno⟩ := hz_c1
      exact first_harmonic_padic_sieve_gen hm_pos hq hq3 (by omega) z hz_pos (hz_sdiv q hq.two_le (by omega)) hno
  · simp only [not_forall, not_exists] at hz_sdiv
    obtain ⟨d, hd2, hdk, hndvd⟩ := hz_sdiv
    exact lrc_small_divisor_sieve_gen hd2 hdk z hndvd

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1
