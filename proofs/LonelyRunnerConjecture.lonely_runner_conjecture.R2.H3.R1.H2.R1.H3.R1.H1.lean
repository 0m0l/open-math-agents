import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H3_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H3.R1.lean by @Pampasgras (circle distance, one and two speeds, zonotope merge; now for real separations)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1.lean by @Pampasgras (product bound)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4.lean by @huurou (idea of the ratio symmetry: branch on the first ratio of two residues in a fixed order)

/-
For 5 <= r <= 9 positive integer speeds there is a time with separation 1/(r+2). The proof does not use the four extra hypotheses.

1. Ladder. Separations 1/3 (1 and 2 speeds) > 6/25 (3) > 49/250 (4) > 4/25 (5) > 69/500 (6) > 3/25 (7) > 21/200 (8) > 1/11 (9).
   If the subset gcd sum of K coprime speeds exceeds l^(K-1), two directions of a zonotope merge and K-1 speeds suffice, at the loss
   1/(2l) (Malikiosis, Santos, Schymura). Otherwise the product of the speeds is at most (l^(K-1)/K)^K.
2. Sieve. For each prime p in the list of level K, either p divides a speed or some time s/p or s/(2p) is good. All these primes, and the
   prime powers up to 1/separation, then divide the product, which exceeds the bound.
3. Search. In discrete logarithms mod p a speed is bad at the times of a translate of one fixed set, so step 2 asks for covers of Z/h
   (h = (p-1)/2) by K translates. The kernel runs the search: one product of packed words gives all kill counts of a node, some speed must
   kill at least the average number of open times, and the ratio symmetry fixes the first two speeds. The few covers that exist have a good
   time s/(2p), s odd, for every choice of parities that is not all even.
-/

noncomputable section

namespace LW
open Finset

open Finset

theorem unitAddCircle_dist_neg (x : ℝ) :
    dist ((-x : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, dist_zero_right, QuotientAddGroup.mk_neg, norm_neg]

theorem unitAddCircle_dist_abs_single (x : ℝ) :
    dist ((|x| : ℝ) : UnitAddCircle) 0 = dist (x : UnitAddCircle) 0 := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, unitAddCircle_dist_neg]

theorem unitAddCircle_dist_eq_abs_of_lt_half {x : ℝ} (hx : |x| < 1 / 2) :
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

theorem unitAddCircle_int_cast_eq_zero (z : ℤ) :
    (((z : ℝ) : UnitAddCircle)) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

theorem unitAddCircle_dist_ge_of_Icc (x δ : ℝ) (k : ℤ)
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

theorem unitAddCircle_dist_ge_of_Icc_zero (x δ : ℝ)
    (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) :
    dist (x : UnitAddCircle) 0 ≥ δ := by
  refine unitAddCircle_dist_ge_of_Icc x δ 0 ?_ ?_
  · simp [h1]
  · simp [h2]

theorem exists_subinterval_dist_ge (A B δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hLδ : L + 2 * δ ≤ 1) (hBA : 2 * L + 2 * δ ≤ B - A) :
    ∃ C D : ℝ, ∃ m : ℤ,
      A ≤ C ∧ D ≤ B ∧ D - C = L ∧ (m : ℝ) + δ ≤ C ∧ D ≤ (m : ℝ) + 1 - δ := by
  set k : ℤ := ⌊A⌋
  have hk1 : (k : ℝ) ≤ A := Int.floor_le A
  have hk2 : A < (k : ℝ) + 1 := Int.lt_floor_add_one A
  rcases le_or_gt A ((k : ℝ) + δ) with hA1 | hA1
  · refine ⟨(k : ℝ) + δ, (k : ℝ) + δ + L, k, hA1, ?_, by ring, le_rfl, ?_⟩
    · linarith
    · linarith
  · rcases le_or_gt (A + L) ((k : ℝ) + 1 - δ) with hA2 | hA2
    · refine ⟨A, A + L, k, le_rfl, ?_, by ring, hA1.le, hA2⟩
      linarith
    · refine ⟨(k : ℝ) + 1 + δ, (k : ℝ) + 1 + δ + L, k + 1, ?_, ?_, by ring, ?_, ?_⟩
      · linarith
      · linarith
      · push_cast; linarith
      · push_cast; linarith

theorem lrc_pos_one (v : Fin 1 → ℝ) (hv : ∀ i : Fin 1, 0 < v i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 1, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((1 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  refine ⟨1 / (2 * v 0), by positivity, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi]
  have hmul : 1 / (2 * v 0) * v 0 = (1 : ℝ) / 2 := by field_simp [ne_of_gt hv0]
  rw [hmul]
  have hcast : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rw [hcast]
  exact unitAddCircle_dist_ge_of_Icc_zero (1 / 2) (1 / 2) (by norm_num) (by norm_num)

theorem lrc_pos_two (v : Fin 2 → ℝ) (hv : ∀ i : Fin 2, 0 < v i) (hmono : StrictMono v) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 2, dist ((t * v i : ℝ) : UnitAddCircle) 0 ≥ 1 / ((2 + 1 : ℕ) : ℝ) := by
  have hv0 : 0 < v 0 := hv 0
  have hv1 : 0 < v 1 := hv 1
  have hv01 : v 0 < v 1 := hmono (by decide)
  have hcast : (1 : ℝ) / ((2 + 1 : ℕ) : ℝ) = 1 / 3 := by norm_num
  rw [hcast]
  rcases lt_or_ge (v 1) (2 * v 0) with hlt | hge
  · refine ⟨1 / (3 * v 0), by positivity, fun i => ?_⟩
    fin_cases i
    · change dist ((1 / (3 * v 0) * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have hmul : 1 / (3 * v 0) * v 0 = (1 : ℝ) / 3 := by field_simp [ne_of_gt hv0]
      rw [hmul]
      exact unitAddCircle_dist_ge_of_Icc_zero (1 / 3) (1 / 3) (by norm_num) (by norm_num)
    · change dist ((1 / (3 * v 0) * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h_eq : 1 / (3 * v 0) * v 1 = v 1 / (3 * v 0) := one_div_mul_eq_div (3 * v 0) (v 1)
      rw [h_eq]
      have hlo : (1 : ℝ) / 3 ≤ v 1 / (3 * v 0) := by rw [le_div_iff₀ (by positivity)]; linarith
      have hhi : v 1 / (3 * v 0) ≤ 1 - 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
  · have hlen : 2 * (0 : ℝ) + 2 * (1 / 3 : ℝ) ≤
        (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) := by
      have hsub : (2 * v 1) / (3 * v 0) - v 1 / (3 * v 0) = v 1 / (3 * v 0) := by ring
      rw [hsub, le_div_iff₀ (by positivity)]
      linarith
    obtain ⟨C, D, m, hAC, hDB, hDC, hm1, hm2⟩ :=
      exists_subinterval_dist_ge (v 1 / (3 * v 0)) ((2 * v 1) / (3 * v 0)) (1 / 3) 0
        (by norm_num) le_rfl (by norm_num) hlen
    have hCD : C = D := by linarith
    refine ⟨C / v 1, le_div_iff₀ hv1 |>.mpr (by linarith [show (0 : ℝ) ≤ v 1 / (3 * v 0) by positivity]), fun i => ?_⟩
    fin_cases i
    · change dist ((C / v 1 * v 0 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      have h1 : v 1 ≤ C * (3 * v 0) := (div_le_iff₀ (by positivity)).mp hAC
      have h2 : C * (3 * v 0) ≤ 2 * v 1 := (le_div_iff₀ (by positivity)).mp (hCD.symm ▸ hDB)
      rw [div_mul_eq_mul_div C (v 1) (v 0)]
      have hlo : (1 : ℝ) / 3 ≤ (C * v 0) / v 1 := by rw [le_div_iff₀ hv1]; linarith
      have hhi : (C * v 0) / v 1 ≤ 1 - 1 / 3 := by rw [div_le_iff₀ hv1]; linarith
      exact unitAddCircle_dist_ge_of_Icc_zero _ (1 / 3) hlo hhi
    · change dist ((C / v 1 * v 1 : ℝ) : UnitAddCircle) 0 ≥ 1 / 3
      rw [div_mul_cancel₀ C (ne_of_gt hv1)]
      exact unitAddCircle_dist_ge_of_Icc C (1 / 3) m hm1 (hCD ▸ hm2)

theorem lrc_nat_gcd_reduction_gen (m : ℕ) (δ : ℝ) (hm : 1 ≤ m) (w : Fin m → ℕ)
    (hw_pos : ∀ i : Fin m, 0 < w i) (hw_mono : StrictMono w)
    (h_prim : ∀ (w' : Fin m → ℕ), (∀ i : Fin m, 0 < w' i) → StrictMono w' →
      Finset.univ.gcd w' = 1 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin m, dist ((t * (w' i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin m, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ := by
  let g : ℕ := Finset.univ.gcd w
  have i0_mem : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hg_ne : g ≠ 0 := fun hg0 =>
    Nat.ne_of_gt (hw_pos ⟨0, by omega⟩) ((Finset.gcd_eq_zero_iff.mp hg0) _ i0_mem)
  let w' : Fin m → ℕ := fun i => w i / g
  have hw_mul : ∀ i : Fin m, g * w' i = w i :=
    fun i => Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw'_pos : ∀ i : Fin m, 0 < w' i := by
    intro i
    rcases Nat.eq_zero_or_pos (w' i) with hw'0 | hpos
    · exfalso; exact Nat.ne_of_gt (hw_pos i) (by rw [← hw_mul i, hw'0, mul_zero])
    · exact hpos
  have hw'_mono : StrictMono w' := fun i j hij =>
    lt_of_mul_lt_mul_left' (by rw [hw_mul i, hw_mul j]; exact hw_mono hij)
  have hw'_gcd : Finset.univ.gcd w' = 1 := by
    apply Nat.dvd_one.mp
    have hdvd_g : g * Finset.univ.gcd w' ∣ g * 1 := by
      rw [mul_one]; refine Finset.dvd_gcd fun i hi => ?_
      rw [← hw_mul i]; exact mul_dvd_mul_left g (Finset.gcd_dvd hi)
    exact (mul_dvd_mul_iff_left hg_ne).mp hdvd_g
  obtain ⟨t', ht'0, ht'⟩ := h_prim w' hw'_pos hw'_mono hw'_gcd
  refine ⟨t' / (g : ℝ), by positivity, fun i => ?_⟩
  have hwi_cast : (w i : ℝ) = (g : ℝ) * (w' i : ℝ) := by exact_mod_cast (hw_mul i).symm
  have h_scale : t' / (g : ℝ) * (w i : ℝ) = t' * (w' i : ℝ) := by
    rw [hwi_cast]; field_simp [Nat.cast_ne_zero.mpr hg_ne]
  rw [h_scale]; exact ht' i

theorem mss_gcd_eq_nat_gcd (a b : ℕ) : GCDMonoid.gcd a b = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (GCDMonoid.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)
  · exact GCDMonoid.dvd_gcd (Nat.gcd_dvd_left a b) (GCDMonoid.gcd_dvd_right a b)

theorem finset_gcd_bezout {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ) :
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

theorem exists_short_nonproportional_vec_gen {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ_pos : 0 < ℓ)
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

theorem exists_merged_speeds {k : ℕ} (hk : 3 ≤ k) {w : Fin k → ℕ}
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

theorem mss_gcd_sum_reduction_gen (k ℓ : ℕ) (δ₁ δ : ℝ) (hk : 3 ≤ k)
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

theorem amgm_nat (m : ℕ) (hm : 0 < m) (w : Fin m → ℕ) :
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

theorem sum_le_gcd_sum_gen {m : ℕ} (w : Fin m → ℕ) :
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

/-- Every `m` distinct positive speeds have a time with separation `δ`. -/
def LR (m : ℕ) (δ : ℝ) : Prop :=
  ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → StrictMono u →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i, dist ((t * (u i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ δ

theorem LR.mono {m : ℕ} {δ δ' : ℝ} (h : LR m δ) (hd : δ' ≤ δ) : LR m δ' := fun u h1 h2 => by
  obtain ⟨t, h3, h4⟩ := h u h1 h2
  exact ⟨t, h3, fun i => hd.trans (h4 i)⟩

/-- `p` divides one of the `K` speeds, or a time with denominator `N` has separation `n / d`. -/
def POK (K n d p : ℕ) : Prop :=
  ∀ y : Fin K → ℕ, (∀ i, ¬ p ∣ y i) → (∃ i, ¬ 2 ∣ y i) →
    ∃ N s, 0 < N ∧ ∀ i, n * N ≤ d * (s * y i % N) ∧ d * (s * y i % N) ≤ (d - n) * N

theorem dist_of_mod {N s y n d : ℕ} (hN : 0 < N) (hd : 0 < d) (hnd : n ≤ d)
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

theorem list_prod_dvd {X : ℕ} : ∀ l : List ℕ, l.Pairwise Nat.Coprime → (∀ q ∈ l, q ∣ X) → l.prod ∣ X
  | [], _, _ => by simp
  | a :: l, h, hd => by
    rw [List.prod_cons]
    have h' := List.pairwise_cons.mp h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_list_prod_right_iff.mpr h'.1)
      (hd a (by simp)) (list_prod_dvd l h'.2 fun q hq => hd q (List.mem_cons_of_mem _ hq))

/-- One step of the ladder: zonotope merge, prime sieves, product bound. -/
theorem step {K n d ℓ : ℕ} {δ₁ : ℝ} (hK : 3 ≤ K) (hn : 0 < n) (hnd : n ≤ d) (hℓ : 2 ≤ ℓ)
    (hgap : (n : ℝ) / d + 1 / (2 * (ℓ : ℝ)) ≤ δ₁)
    (hprev : ∀ m, 1 ≤ m → m < K → LR m δ₁) (Q Ps : List ℕ)
    (hQ : ∀ q ∈ Q, 2 ≤ q ∧ n * q ≤ d) (hP : ∀ p ∈ Ps, POK K n d p)
    (hco : (Q ++ Ps).Pairwise Nat.Coprime)
    (hbig : (ℓ ^ (K - 1)) ^ K < K ^ K * (Q ++ Ps).prod) : LR K ((n : ℝ) / d) := by
  intro u hu hmono
  have hd : 0 < d := by omega
  refine lrc_nat_gcd_reduction_gen K _ (by omega) u hu hmono ?_
  intro w hw hwm hg
  rcases Nat.lt_or_ge (ℓ ^ (K - 1)) (∑ S ∈ (Finset.univ : Finset (Fin K)).powerset.erase ∅, S.gcd w) with hs | hs
  · exact mss_gcd_sum_reduction_gen K ℓ δ₁ _ hK hℓ hgap w hw hwm hg hs hprev
  by_contra hno
  have key : ∀ N s, 0 < N → ¬ ∀ i, n * N ≤ d * (s * w i % N) ∧ d * (s * w i % N) ≤ (d - n) * N := by
    intro N s hN h
    exact hno ⟨(s : ℝ) / N, by positivity, fun i => dist_of_mod hN hd hnd (h i).1 (h i).2⟩
  have hodd : ∃ i, ¬ 2 ∣ w i := by
    by_contra h
    push Not at h
    have : 2 ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => h i
    rw [hg] at this; omega
  have hdiv : ∀ q ∈ Q ++ Ps, q ∣ ∏ i, w i := by
    intro q hq
    suffices h : ∃ i, q ∣ w i by
      obtain ⟨i, hi⟩ := h
      exact hi.trans (Finset.dvd_prod_of_mem w (Finset.mem_univ i))
    by_contra h
    push Not at h
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨h2, h3⟩ := hQ q hq
      refine key q 1 (by omega) fun i => ?_
      rw [Nat.one_mul]
      have h4 : w i % q ≠ 0 := fun h0 => h i (Nat.dvd_of_mod_eq_zero h0)
      have h5 := Nat.mod_lt (w i) (show 0 < q by omega)
      constructor
      · exact h3.trans (Nat.le_mul_of_pos_right d (by omega))
      · obtain ⟨c, rfl⟩ : ∃ c, d = n + c := ⟨d - n, by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have h6 : w i % (q' + 1) ≤ q' := by omega
        have h7 : (n + c) * (w i % (q' + 1)) ≤ (n + c) * q' := Nat.mul_le_mul_left _ h6
        rw [Nat.add_sub_cancel_left]
        nlinarith
    · obtain ⟨N, s, hN, hs⟩ := hP q hq w h hodd
      exact key N s hN hs
  have h1 := Nat.le_of_dvd (Finset.prod_pos fun i _ => hw i) (list_prod_dvd _ hco hdiv)
  have h2 := amgm_nat K (by omega) w
  have h3 : (∑ i, w i) ^ K ≤ (ℓ ^ (K - 1)) ^ K := Nat.pow_le_pow_left ((sum_le_gcd_sum_gen w).trans hs) K
  have h4 := Nat.mul_le_mul_left (K ^ K) h1
  omega

theorem LR_one : LR 1 (1 / 3) := fun u hu _ => by
  obtain ⟨t, h1, h2⟩ := lrc_pos_one (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu i))
  exact ⟨t, h1, fun i => le_trans (by norm_num) (h2 i)⟩

theorem LR_two : LR 2 (1 / 3) := fun u hu hm => by
  obtain ⟨t, h1, h2⟩ := lrc_pos_two (fun i => (u i : ℝ)) (fun i => Nat.cast_pos.mpr (hu i))
    (fun i j hij => Nat.cast_lt.mpr (hm hij))
  exact ⟨t, h1, fun i => le_trans (by norm_num) (h2 i)⟩



/-! ### Packed 8-bit lanes -/

/-- `n` lanes of eight bits, lane `i` holding `f i`. -/
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 256 ^ i

/-- A set of indices below `n` as 0/1 lanes. -/
def enc (n : ℕ) (S : ℕ → Bool) : ℕ := pk n fun i => (S i).toNat

theorem pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = pk n f + f n * 256 ^ n :=
  Finset.sum_range_succ _ _

theorem pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : pk n f = pk n g :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n fun i => f i + g i := by
  simp only [pk, ← Finset.sum_add_distrib, Nat.add_mul]

theorem pk_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) : pk n f < 256 ^ n := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    rw [pk_succ, pow_succ]
    nlinarith [Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ h2)]

theorem pow256 (n : ℕ) : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- Bits of packed lanes; anything above the lanes does not matter. -/
theorem pk_testBit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 256) (q : ℕ) {i r : ℕ} (hi : i < n)
    (hr : r < 8) : (pk n f + 256 ^ n * q).testBit (8 * i + r) = (f i).testBit r := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    have e : pk (n + 1) f + 256 ^ (n + 1) * q = pk n f + 256 ^ n * (f n + 256 * q) := by
      rw [pk_succ, pow_succ]; ring
    rw [e]
    rcases Nat.lt_or_ge i n with h | h
    · exact ih (fun a ha => hf a (by omega)) _ h
    · obtain rfl : i = n := by omega
      rw [Nat.add_comm, pow256,
        Nat.testBit_two_pow_mul_add _ (by rw [← pow256]; exact pk_lt fun a ha => hf a (by omega)),
        if_neg (by omega), Nat.add_sub_cancel_left, show f i + 256 * q = 2 ^ 8 * q + f i by ring,
        Nat.testBit_two_pow_mul_add _ (hf i (by omega)), if_pos hr]

theorem toNat_lt (b : Bool) : b.toNat < 256 := by cases b <;> decide

theorem toNat_testBit (b : Bool) (r : ℕ) : b.toNat.testBit r = (decide (r = 0) && b) := by
  cases b
  · simp
  · change (1 : ℕ).testBit r = _
    rw [Bool.and_true, Bool.eq_iff_iff, Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]

theorem enc_lt (n : ℕ) (S : ℕ → Bool) : enc n S < 256 ^ n := pk_lt fun _ _ => toNat_lt _

theorem enc_testBit (n : ℕ) (S : ℕ → Bool) (m : ℕ) :
    (enc n S).testBit m = (decide (m % 8 = 0) && decide (m / 8 < n) && S (m / 8)) := by
  rcases Nat.lt_or_ge (m / 8) n with h | h
  · have := pk_testBit (f := fun i => (S i).toNat) (fun _ _ => toNat_lt _) 0 h
      (Nat.mod_lt m (by norm_num : 0 < 8))
    rw [Nat.mul_zero, Nat.add_zero, Nat.div_add_mod] at this
    unfold enc
    rw [this, toNat_testBit]; simp [h]
  · rw [Nat.testBit_lt_two_pow]
    · simp [Nat.not_lt.mpr h]
    · refine lt_of_lt_of_le (enc_lt n S) ?_
      rw [pow256]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem enc_bit {n : ℕ} (S : ℕ → Bool) {i : ℕ} (hi : i < n) : (enc n S).testBit (8 * i) = S i := by
  rw [enc_testBit, show 8 * i % 8 = 0 by omega, show 8 * i / 8 = i by omega]; simp [hi]

theorem enc_congr {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, S i = T i) : enc n S = enc n T :=
  pk_congr fun i hi => by rw [h i hi]

/-- Masking a set with any number only reads the lowest bit of each lane. -/
theorem enc_and (n : ℕ) (S : ℕ → Bool) (X : ℕ) :
    enc n S &&& X = enc n fun i => S i && X.testBit (8 * i) := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and, enc_testBit, enc_testBit]
  by_cases h : m % 8 = 0
  · rw [show 8 * (m / 8) = m by omega, Bool.and_assoc]
  · simp [h]

theorem enc_xor (n : ℕ) (S T : ℕ → Bool) : enc n S ^^^ enc n T = enc n fun i => S i ^^ T i := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, enc_testBit]
  cases decide (m % 8 = 0) <;> cases decide (m / 8 < n) <;> simp

theorem enc_eq_zero {n : ℕ} {S : ℕ → Bool} : enc n S = 0 ↔ ∀ i < n, S i = false := by
  constructor
  · intro h i hi
    rw [← enc_bit S hi, h, Nat.zero_testBit]
  · intro h
    rw [enc_congr (T := fun _ => false) h]; simp [enc, pk]

/-- Removing a subset is subtraction. -/
theorem enc_sub {n : ℕ} {S T : ℕ → Bool} (h : ∀ i < n, T i = true → S i = true) :
    enc n S - enc n T = enc n fun i => S i && !T i := by
  have : enc n S = (enc n fun i => S i && !T i) + enc n T := by
    unfold enc; rw [pk_add]
    refine pk_congr fun i hi => ?_
    have := h i hi
    cases hS : S i <;> cases hT : T i <;> simp_all
  omega

theorem enc_single {n b : ℕ} (hb : b < n) : enc n (fun i => decide (i = b)) = 256 ^ b := by
  unfold enc pk
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

theorem enc_sub_single {n : ℕ} {S : ℕ → Bool} {b : ℕ} (hb : b < n) (hS : S b = true) :
    enc n S - 256 ^ b = enc n fun i => S i && !decide (i = b) := by
  rw [← enc_single hb]
  exact enc_sub fun i _ hi => by rw [of_decide_eq_true hi]; exact hS

theorem enc_card {n : ℕ} (hn : n < 255) (S : ℕ → Bool) :
    enc n S % 255 = ((Finset.range n).filter fun i => S i = true).card := by
  have h1 : enc n S ≡ ∑ i ∈ Finset.range n, (S i).toNat [MOD 255] := by
    unfold enc pk
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine Nat.ModEq.add (ih (by omega)) ?_
      have : 256 ^ n ≡ 1 ^ n [MOD 255] := Nat.ModEq.pow n (by decide)
      simpa using this.mul_left (S n).toNat
  have h2 : ∑ i ∈ Finset.range n, (S i).toNat = ((Finset.range n).filter fun i => S i = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by cases S i <;> rfl
  rw [h1, h2]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (by simp)) hn)

/-- `gcd` with `256 ^ n` finds the least element of a nonempty set. -/
theorem enc_low {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) :
    ∃ b < n, S b = true ∧ (∀ i < b, S i = false) ∧ Nat.gcd (enc n S) (256 ^ n) = 256 ^ b := by
  have hex : ∃ b, b < n ∧ S b = true := by
    by_contra hc
    apply h
    rw [enc_eq_zero]
    intro i hi
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩
  classical
  let b := Nat.find hex
  obtain ⟨hb, hS⟩ := Nat.find_spec hex
  have hmin : ∀ i < b, S i = false := by
    intro i hi
    by_contra hS'
    exact Nat.find_min hex hi ⟨lt_trans hi hb, by simpa using hS'⟩
  refine ⟨b, hb, hS, hmin, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, enc n S = 256 ^ b * (1 + 2 * u) := by
    have key : ∀ m, b < m → ∃ u, enc m S = 256 ^ b * (1 + 2 * u) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        refine ⟨0, ?_⟩
        unfold enc
        rw [Nat.succ_eq_add_one, pk_succ]
        have : pk b (fun i => (S i).toNat) = 0 := by
          have := enc_eq_zero (n := b) (S := S) |>.mpr hmin
          exact this
        rw [this, show S b = true from hS]; simp
      | succ m hm ih =>
        obtain ⟨u, hu⟩ := ih
        have hm' : b < m := hm
        refine ⟨u + (S m).toNat * 256 ^ (m - b - 1) * 128, ?_⟩
        have e : 256 ^ m = 256 ^ b * (256 ^ (m - b - 1) * 256) := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        have : enc (m + 1) S = enc m S + (S m).toNat * 256 ^ m := pk_succ _ _
        rw [this, hu, e]; ring
    exact key n hb
  have e : 256 ^ n = 256 ^ b * 256 ^ (n - b) := by rw [← pow_add]; congr 1; omega
  rw [hu, e, Nat.gcd_mul_left]
  have : Nat.Coprime (1 + 2 * u) (256 ^ (n - b)) := by
    rw [pow256]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ⟨u, by ring⟩)
  rw [this.gcd_eq_one, Nat.mul_one]

/-- One period of a two-period word, read after a shift: `γ ((j + n - i) % n)` in lane `j`. -/
theorem shift_bit {n : ℕ} (γ : ℕ → Bool) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((enc (2 * n) (fun k => γ (k % n)) * 256 ^ i) >>> (8 * n)).testBit (8 * j) =
      γ ((j + n - i) % n) := by
  rw [Nat.testBit_shiftRight, pow256, Nat.mul_comm, Nat.testBit_two_pow_mul]
  rw [show 8 * n + 8 * j - 8 * i = 8 * (j + n - i) by omega, enc_bit _ (by omega)]
  simp; omega

/-- Lanes of a product of two packed words: a convolution, up to multiples of the top. -/
theorem enc_mul (n m : ℕ) (U B : ℕ → Bool) (hnm : n ≤ m) : ∃ q, enc n U * enc m B =
    pk m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) +
      256 ^ m * q := by
  induction n with
  | zero => exact ⟨0, by simp [enc, pk]⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    have hstep : ∃ q', 256 ^ n * enc m B =
        pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) + 256 ^ m * q' := by
      refine ⟨pk n (fun i => (B (m - n + i)).toNat), ?_⟩
      have e1 : enc m B = pk (m - n) (fun i => (B i).toNat) +
          256 ^ (m - n) * pk n (fun i => (B (m - n + i)).toNat) := by
        unfold enc pk
        conv_lhs => rw [show m = m - n + n by omega, Finset.sum_range_add]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      have e2 : pk m (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0) =
          256 ^ n * pk (m - n) (fun i => (B i).toNat) := by
        unfold pk
        conv_lhs => rw [show m = n + (m - n) by omega, Finset.sum_range_add]
        rw [Finset.sum_eq_zero, Nat.zero_add, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          beta_reduce
          rw [pow_add, show n + i - n = i by omega]
          cases B i <;> simp
        · intro i hi
          have := Finset.mem_range.mp hi
          beta_reduce
          rw [if_neg (by omega), Nat.zero_mul]
      rw [e2, e1, Nat.mul_add, ← Nat.mul_assoc, ← pow_add, show n + (m - n) = m by omega]
    obtain ⟨q', hq'⟩ := hstep
    have e : enc (n + 1) U = enc n U + (U n).toNat * 256 ^ n := pk_succ _ _
    cases hU : U n
    · refine ⟨q, ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      rw [hq]; congr 1
      refine pk_congr fun k _ => ?_
      rw [Finset.range_add_one, Finset.filter_insert, if_neg (by simp [hU])]
    · refine ⟨q + q', ?_⟩
      rw [e, hU]
      simp only [Bool.toNat_true, Nat.one_mul]
      rw [Nat.add_mul, hq, hq', Nat.mul_add]
      have := pk_add m (fun k => ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card)
        (fun k => if n ≤ k ∧ B (k - n) = true then 1 else 0)
      have e3 : pk m (fun k => ((Finset.range (n + 1)).filter
          fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card) = pk m (fun k =>
          ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ B (k - j) = true).card +
            (if n ≤ k ∧ B (k - n) = true then 1 else 0)) := by
        refine pk_congr fun k _ => ?_
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hk : n ≤ k ∧ B (k - n) = true
        · rw [if_pos ⟨hU, hk⟩, if_pos hk, Finset.card_insert_of_notMem (by simp)]
        · rw [if_neg (fun h => hk h.2), if_neg hk, Nat.add_zero]
      rw [e3, ← this]; ring

/-! ### The cover search

Index `i` stands for the residues `±g^i` mod `p = 2h + 1`. Speed `i` is bad at time `j` iff `β ((i + h - j) % h)`, so every row is a
cyclic shift of one word, and one product of packed words holds all kill counts. The big words are passed on unevaluated: the kernel
caches their values, and hashes a literal only by its low 64 bits. The order of the differences (ratio symmetry) is due to @huurou. -/

def fc {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ x)

/-- `m` mod `N` is closer than `n / d` to a multiple of `N` -/
def bd (n d N m : Nat) : Bool :=
  Bool.not (Bool.and (Nat.ble (Nat.mul n N) (Nat.mul d m)) (Nat.ble (Nat.mul d m) (Nat.mul (Nat.sub d n) N)))

/-- times mod `p` -/
def bA (n d p g k : Nat) : Bool := bd n d p (Nat.mod (Nat.pow g k) p)

/-- odd times mod `2p`, for a speed of parity `e` -/
def bB (n d p g : Nat) (e : Bool) (k : Nat) : Bool :=
  (fun m => bd n d (Nat.mul 2 p) (Bool.rec (motive := fun _ => Nat) (Nat.add m p) m (Nat.beq (Nat.mod m 2) (Bool.toNat e))))
    (Nat.mod (Nat.pow g k) p)

/-- packed set, built by a loop -/
def mkE (n : Nat) (f : Nat → Bool) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (Nat.mul (Bool.toNat (f k)) (Nat.pow 256 k))) n

/-- two periods of a row -/
def per (h : Nat) (f : Nat → Bool) : Nat := mkE (Nat.mul 2 h) fun k => f (Nat.mod k h)

/-- two periods of the reflected complement -/
def per' (h : Nat) (f : Nat → Bool) : Nat :=
  mkE (Nat.mul 2 h) fun k => Bool.not (f (Nat.mod (Nat.sub h (Nat.mod k h)) h))

/-- the search: `r` elements of `A` are still to be chosen, `U` holds the open times -/
def srch (leaf : List Nat → Bool) (B2 G C R P O O1 s s7 : Nat) (r : Nat) : Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool)
    (fun U _ acc => Nat.rec (motive := fun _ => Bool) (leaf acc) (fun _ _ => true) U)
    (fun r ih U A acc =>
      (fun H => Nat.rec (motive := fun _ => Bool)
        (Nat.ble 1 U)
        (fun _ _ => (fun (ih : Nat → Nat → List Nat → Bool) (U A H : Nat) (acc : List Nat) =>
          Nat.rec (motive := fun _ => Bool) false (fun _ _ =>
            (fun b => (fun c =>
              Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
                (fun _ _ _ _ c => Nat.beq c 0)
                (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
                  (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
                      (lp ih acc U (Nat.sub A b) (Nat.sub c b))
                      (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
                        (List.cons b acc))) (Nat.gcd c P)) c)
                (Nat.mod c 255) ih acc U A c)
              (Bool.rec (motive := fun _ => Nat) (Nat.land A (Nat.shiftRight (Nat.mul B2 b) s)) H (Nat.beq b P)))
            (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
              (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
                (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P))
              (Nat.div (Nat.sub (Nat.mod H 255) 5) 2) U (Nat.shiftRight (Nat.mul A R) s) 1)) U) ih U A H acc)
        H)
      (Nat.land A (Nat.shiftRight (Nat.add (Nat.mul U B2)
        (Nat.mul (Nat.sub 128 (Nat.div (Nat.add (Nat.mod U 255) r) (Nat.succ r))) O)) s7))) r

/-- times that are good for all listed speeds, whatever their parity -/
def suf (F E0 E1 s : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) F
    (fun b _ ih => Nat.land (Nat.land ih (Nat.shiftRight (Nat.mul E0 b) s)) (Nat.shiftRight (Nat.mul E1 b) s)) l

/-- for every choice of parities some time of `T` is good -/
def lft (F E0 E1 s : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun T => Nat.ble 1 T)
    (fun b l ih T => Nat.rec (motive := fun _ => Bool)
      (Bool.and (ih (Nat.land T (Nat.shiftRight (Nat.mul E0 b) s))) (ih (Nat.land T (Nat.shiftRight (Nat.mul E1 b) s))))
      (fun _ _ => true) (Nat.land T (suf F E0 E1 s (List.cons b l)))) l

/-- the same for parities that are not all even -/
def lfo (F E0 E1 s : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun b l ih T => Bool.and (lft F E0 E1 s l (Nat.land T (Nat.shiftRight (Nat.mul E1 b) s)))
      (ih (Nat.land T (Nat.shiftRight (Nat.mul E0 b) s)))) l

/-- remove the difference `d` -/
def rm (C j : Nat) : Nat := Nat.xor C (Nat.land C (Nat.pow 256 j))
def nxt (h C d : Nat) : Nat := rm (rm (rm (rm C d) (Nat.add h d)) (Nat.sub h d)) (Nat.sub (Nat.mul 2 h) d)

/-- all covers that contain `0` and `d` and use only the differences left in `C` -/
def cls (leaf : List Nat → Bool) (B2 G R P F s h K C d : Nat) : Bool :=
  srch leaf B2 G C R P (Nat.mul F P) F s (Nat.add s 7) K
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul G (Nat.pow 256 0)) s)) (Nat.shiftRight (Nat.mul G (Nat.pow 256 d)) s))
    (Nat.land (Nat.land F (Nat.shiftRight (Nat.mul C (Nat.pow 256 0)) s)) (Nat.shiftRight (Nat.mul C (Nat.pow 256 d)) s))
    (List.cons (Nat.pow 256 d) (List.cons (Nat.pow 256 0) List.nil))

def walk (leaf : List Nat → Bool) (B2 G R P F s h K : Nat) (ds : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun d _ ih C => Bool.rec (motive := fun _ => Bool) false (ih (nxt h C d)) (cls leaf B2 G R P F s h K C d)) ds

/-- the classes of the differences number `a, ..., a + m - 1` of `ds`, for `K + 2` speeds -/
def chk (n d p g h K : Nat) (ds : List Nat) (a m : Nat) : Bool :=
  fc (Nat.pow 256 h) fun P => fc (mkE h fun _ => true) fun F => fc (per h (bA n d p g)) fun B2 =>
  fc (per' h (bA n d p g)) fun G => fc (per h fun k => Bool.not (Nat.beq k 0)) fun C =>
  walk (fun l => lfo F (per' h (bB n d p g false)) (per' h (bB n d p g true)) (Nat.mul 8 h) l F)
    B2 G (Nat.sub (Nat.mul F (Nat.succ P)) G) P F (Nat.mul 8 h) h K ((ds.drop a).take m) ((ds.take a).foldl (nxt h) C)

/-- `p = 2h + 1`, the powers of `g` reach all residues up to sign, and the bad set is neither large nor everything -/
def gok (n d p g h : Nat) : Bool :=
  Nat.beq p (Nat.add (Nat.mul 2 h) 1) && Nat.beq (Nat.mod (Nat.pow g h) p) (Nat.sub p 1) && Nat.blt h 255 &&
  Nat.beq (Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 ((fun m => Nat.min m (Nat.sub p m)) (Nat.mod (Nat.pow g k) p)))) h)
    (Nat.sub (Nat.pow 2 (Nat.add h 1)) 2) &&
  Nat.ble (Nat.mod (mkE h (bA n d p g)) 255) 127 && Bool.not (Nat.beq (Nat.mod (mkE h (bA n d p g)) 255) h)
/-! #### Soundness -/

theorem fc_eq {α : Type} (x : Nat) (f : Nat → α) : fc x f = f x := rfl

theorem mkE_eq (n : Nat) (f : Nat → Bool) : mkE n f = enc n f := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (· + (f n).toNat * 256 ^ n) ih).trans (pk_succ n _).symm

theorem per_eq (h : ℕ) (f : ℕ → Bool) : per h f = enc (2 * h) fun k => f (k % h) := mkE_eq _ _

theorem per'_eq (h : ℕ) (f : ℕ → Bool) : per' h f = enc (2 * h) fun k => !f ((h - k % h) % h) := mkE_eq _ _

theorem nr0 {α : Type} (a b : α) (x : ℕ) :
    (Nat.rec (motive := fun _ => α) a (fun _ _ => b) x : α) = if x = 0 then a else b := by cases x <;> rfl

theorem br {α : Type} (a b : α) (x : Bool) :
    (Bool.rec (motive := fun _ => α) a b x : α) = if x = true then b else a := by cases x <;> rfl

theorem beq0 (x : Nat) : Nat.beq x 0 = decide (x = 0) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

/-- How many elements `j` of `U` satisfy `β ((i + n - j) % n)`. -/
def killCount (n : ℕ) (β : ℕ → Bool) (U : ℕ → Bool) (i : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => U j = true ∧ β ((i + n - j) % n) = true).card

theorem testBit_seven {z : ℕ} (hz : z < 256) : z.testBit 7 = decide (128 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; norm_num; omega

/-- a shifted copy of the bad set is no larger than the bad set -/
theorem conv_le {n : ℕ} (β U : ℕ → Bool) (k : ℕ) :
    ((Finset.range n).filter fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card ≤
      ((Finset.range n).filter fun j => β j = true).card := by
  refine Finset.card_le_card_of_injOn (fun j => (k - j) % n) ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    have hn : 0 < n := by have := Finset.mem_range.mp hj'.1; omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), hj'.2.2.2⟩)
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have a1 := Finset.mem_range.mp ha'.1
    have b1 := Finset.mem_range.mp hb'.1
    have a2 := ha'.2.2.1
    have b2 := hb'.2.2.1
    have h : (k - a) % n = (k - b) % n := hab
    have h1 := Nat.div_add_mod (k - a) n
    have h2 := Nat.div_add_mod (k - b) n
    rw [h] at h1
    generalize (k - b) % n = r at h1 h2
    generalize (k - a) / n = q1 at h1
    generalize (k - b) / n = q2 at h2
    rcases Nat.lt_trichotomy q1 q2 with hq | hq | hq
    · have : n * (q1 + 1) ≤ n * q2 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega
    · subst hq; omega
    · have : n * (q2 + 1) ≤ n * q1 := Nat.mul_le_mul_left n hq
      rw [Nat.mul_add] at this; omega

/-- One multiplication and one addition compare all kill counts with `c`. -/
theorem cand_bit {n : ℕ} (β U : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (c : ℕ) {i : ℕ} (hi : i < n) :
    ((enc n U * enc (2 * n) (fun k => β (k % n)) +
      (128 - c) * (enc n (fun _ => true) * 256 ^ n)) >>> (8 * n + 7)).testBit (8 * i) =
      decide (c ≤ killCount n β U i) := by
  obtain ⟨q, hq⟩ := enc_mul n (2 * n) U (fun k => β (k % n)) (by omega)
  set t : ℕ → ℕ := fun k => ((Finset.range n).filter
    fun j => U j = true ∧ j ≤ k ∧ β ((k - j) % n) = true).card with ht
  have ht_le : ∀ k, t k ≤ 127 := fun k => (conv_le β U k).trans hβ
  have e1 : (128 - c) * (enc n (fun _ => true) * 256 ^ n) =
      pk (2 * n) (fun k => if n ≤ k then 128 - c else 0) := by
    have h0 : ∑ k ∈ Finset.range n, (if n ≤ k then 128 - c else 0) * 256 ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_range.mp hk
      rw [if_neg (by omega), Nat.zero_mul]
    unfold enc pk
    rw [show 2 * n = n + n by omega, Finset.sum_range_add, h0, Nat.zero_add,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [if_pos (by omega), pow_add, Bool.toNat_true]; ring
  have e2 : t (i + n) = killCount n β U i := by
    simp only [ht, killCount]
    congr 1
    refine Finset.filter_congr fun j hj => ?_
    have := Finset.mem_range.mp hj
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by omega, h.2⟩
  rw [hq, e1, Nat.add_right_comm, pk_add, Nat.testBit_shiftRight,
    show 8 * n + 7 + 8 * i = 8 * (i + n) + 7 by omega,
    pk_testBit _ q (by omega) (by omega)]
  · rw [if_pos (by omega)]
    change (t (i + n) + (128 - c)).testBit 7 = _
    have := ht_le (i + n)
    rw [testBit_seven (by omega), e2]
    rw [e2] at this
    congr 1
    apply propext
    omega
  · intro k _
    have := ht_le k
    change t k + (if n ≤ k then 128 - c else 0) < 256
    split <;> omega

/-- `M` lies in the set `V` of indices below `n` -/
def Sub (n : ℕ) (M : List ℕ) (V : ℕ → Bool) : Prop := ∀ y ∈ M, y < n ∧ V y = true

theorem flip_mod {n i j : ℕ} (hi : i < n) (hj : j < n) : (n - (j + n - i) % n) % n = (i + n - j) % n := by
  rcases Nat.lt_or_ge j i with h | h
  · rw [Nat.mod_eq_of_lt (show j + n - i < n by omega), show n - (j + n - i) = i - j by omega,
      show i + n - j = (i - j) + n by omega, Nat.add_mod_right]
  · rw [show j + n - i = (j - i) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show j - i < n by omega),
      show n - (j - i) = i + n - j by omega]

/-- one row of a reflected complement -/
theorem row' {n : ℕ} (β U : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n U &&& ((per' n β * 256 ^ x) >>> (8 * n)) = enc n fun j => U j && !β ((x + n - j) % n) := by
  rw [enc_and, per'_eq]
  refine enc_congr fun j hj => ?_
  rw [shift_bit (fun k => !β ((n - k) % n)) hx hj, flip_mod hx hj]

theorem row {n : ℕ} (ν V : ℕ → Bool) {x : ℕ} (hx : x < n) :
    enc n V &&& ((enc (2 * n) (fun k => ν (k % n)) * 256 ^ x) >>> (8 * n)) =
      enc n fun j => V j && ν ((j + n - x) % n) := by
  rw [enc_and]
  exact enc_congr fun j hj => by rw [shift_bit ν hx hj]

/-- the loop over the candidates, with the child as a function -/
def loopF (P : ℕ) (child : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => Nat.beq c 0
  | f + 1, A, c => if c = 0 then true else
      if child (Nat.gcd c P) A = true then loopF P child f (A - Nat.gcd c P) (c - Nat.gcd c P) else false

theorem loopF_eq (G C P s : ℕ) (ih : ℕ → ℕ → List ℕ → Bool) (acc : List ℕ) (U : ℕ) (f : ℕ) : ∀ A c,
    (Nat.rec (motive := fun _ => (Nat → Nat → List Nat → Bool) → List Nat → Nat → Nat → Nat → Bool)
      (fun _ _ _ _ c => Nat.beq c 0)
      (fun _ lp ih acc U A c => Nat.rec (motive := fun _ => Bool) true
        (fun _ _ => (fun b => Bool.rec (motive := fun _ => Bool) false
            (lp ih acc U (Nat.sub A b) (Nat.sub c b))
            (ih (Nat.land U (Nat.shiftRight (Nat.mul G b) s)) (Nat.land A (Nat.shiftRight (Nat.mul C b) s))
              (List.cons b acc))) (Nat.gcd c P)) c) f ih acc U A c : Bool) =
      loopF P (fun b A => ih (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc)) f A c := by
  induction f with
  | zero => intro A c; rfl
  | succ f IH =>
    intro A c
    rw [loopF, ← IH, ← br, ← nr0]; rfl

theorem loop_spec {n : ℕ} (child : Nat → Nat → Bool) (M : List ℕ) (fuel : ℕ) :
    ∀ C V : ℕ → Bool, (∀ i < n, C i = true → V i = true) → Sub n M V →
      loopF (256 ^ n) child fuel (enc n V) (enc n C) = true →
      (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) ∨ ∀ y ∈ M, C y = false := by
  induction fuel with
  | zero =>
    intro C V _ hM h
    right
    have h' : Nat.beq (enc n C) 0 = true := h
    rw [Nat.beq_eq, enc_eq_zero] at h'
    exact fun y hy => h' y (hM y hy).1
  | succ f ih =>
    intro C V hCV hM h
    by_cases h0 : enc n C = 0
    · right
      rw [enc_eq_zero] at h0
      exact fun y hy => h0 y (hM y hy).1
    · obtain ⟨b, hb, hCb, _, hg⟩ := enc_low h0
      rw [loopF, if_neg h0, hg] at h
      split at h
      · rename_i hc
        by_cases hbM : b ∈ M
        · exact Or.inl ⟨b, hbM, V, hc, hM⟩
        · rw [enc_sub_single hb hCb, enc_sub_single hb (hCV b hb hCb)] at h
          have hne : ∀ y ∈ M, y ≠ b := fun y hy e => hbM (e ▸ hy)
          rcases ih _ _ (fun i hi hC => by
              simp only [Bool.and_eq_true] at hC ⊢; exact ⟨hCV i hi hC.1, hC.2⟩)
            (fun y hy => ⟨(hM y hy).1, by simp [(hM y hy).2, hne y hy]⟩) h with h3 | h3
          · exact Or.inl h3
          · right
            intro y hy
            have := h3 y hy
            simpa [hne y hy] using this
      · exact absurd h (by decide)

def pickF (P O1 U T : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => P
  | f + 1, m => if Nat.beq (Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P) P = true then pickF P O1 U T f (m + 2)
      else Nat.gcd (U ^^^ (U &&& ((T + (127 - m) * O1) >>> 7))) P

theorem pickF_eq (P O1 U T f : ℕ) : ∀ m,
    (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => P)
      (fun _ pk U T m => (fun b => Bool.rec (motive := fun _ => Nat) b (pk U T (Nat.add m 2)) (Nat.beq b P))
        (Nat.gcd (Nat.xor U (Nat.land U (Nat.shiftRight (Nat.add T (Nat.mul (Nat.sub 127 m) O1)) 7))) P)) f U T m : ℕ) =
      pickF P O1 U T f m := by
  induction f with
  | zero => intro m; rfl
  | succ f IH =>
    intro m
    rw [pickF, ← IH, ← br]; rfl

theorem pick_spec {n : ℕ} (O1 T : ℕ) (U : ℕ → Bool) (fuel : ℕ) : ∀ m,
    pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ n ∨
      ∃ b < n, U b = true ∧ pickF (256 ^ n) O1 (enc n U) T fuel m = 256 ^ b := by
  induction fuel with
  | zero => intro m; exact Or.inl rfl
  | succ f ih =>
    intro m
    rw [pickF]
    split
    · exact ih _
    · rename_i hne
      rw [Nat.beq_eq] at hne
      rw [enc_and, enc_xor] at hne ⊢
      have h0 : enc n (fun i => U i ^^ (U i && ((T + (127 - m) * O1) >>> 7).testBit (8 * i))) ≠ 0 := by
        intro h0; rw [h0, Nat.gcd_zero_left] at hne; exact hne rfl
      obtain ⟨b, hb, hSb, _, hg⟩ := enc_low h0
      refine Or.inr ⟨b, hb, ?_, hg⟩
      cases hU : U b
      · rw [hU] at hSb; exact absurd hSb (by simp)
      · rfl

/-- some member of `M` kills at least the average number of open times -/
theorem heavy {n : ℕ} (β U : ℕ → Bool) (M : List ℕ)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ((Finset.range n).filter fun j => U j = true).card ≤ (M.map (killCount n β U)).sum := by
  induction M generalizing U with
  | nil =>
    rw [Finset.card_eq_zero.mpr]
    · exact Nat.zero_le _
    · rw [Finset.filter_eq_empty_iff]
      intro j hj hU
      obtain ⟨x, hx, _⟩ := hcov j (Finset.mem_range.mp hj) hU
      exact absurd hx (List.not_mem_nil)
  | cons a M ih =>
    let U' : ℕ → Bool := fun j => U j && !β ((a + n - j) % n)
    have h1 := ih U' (by
      intro j hj hU
      simp only [U', Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj hU.1
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.2] at hb; exact absurd hb (by decide)
      · exact ⟨x, hx, hb⟩)
    have h2 : (M.map (killCount n β U')).sum ≤ (M.map (killCount n β U)).sum := by
      refine List.sum_le_sum fun x _ => Finset.card_le_card fun j hj => ?_
      simp only [Finset.mem_filter, U', Bool.and_eq_true] at hj ⊢
      exact ⟨hj.1, hj.2.1.1, hj.2.2⟩
    have h3 : ((Finset.range n).filter fun j => U j = true).card ≤
        killCount n β U a + ((Finset.range n).filter fun j => U' j = true).card := by
      unfold killCount
      refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_filter, U', Bool.and_eq_true, Bool.not_eq_true'] at hj ⊢
      cases hb : β ((a + n - j) % n)
      · exact Or.inr ⟨hj.1, hj.2, rfl⟩
      · exact Or.inl ⟨hj.1, hj.2, rfl⟩
    rw [List.map_cons, List.sum_cons]
    omega

theorem heavy_ex {n : ℕ} (β U : ℕ → Bool) (M : List ℕ) (r : ℕ) (hr : M.length ≤ r + 1)
    (hU : 0 < ((Finset.range n).filter fun j => U j = true).card)
    (hcov : ∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) :
    ∃ x ∈ M, (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) ≤ killCount n β U x := by
  by_contra hc
  have h1 := heavy β U M hcov
  set N := ((Finset.range n).filter fun j => U j = true).card with hN
  set c := (N + r) / (r + 1) with hcdef
  have hc1 : 1 ≤ c := (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have h2 : ∀ L : List ℕ, (∀ x ∈ L, killCount n β U x ≤ c - 1) → (L.map (killCount n β U)).sum ≤ L.length * (c - 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have h3 := hL a (List.mem_cons_self ..)
      have h4 := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h3 := h2 M (fun x hx => by
    by_contra h
    exact hc ⟨x, hx, by omega⟩)
  have h4 : (r + 1) * c ≤ N + r := Nat.mul_div_le _ _
  have h5 : M.length * (c - 1) ≤ (r + 1) * (c - 1) := Nat.mul_le_mul_right _ hr
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [hc', Nat.add_sub_cancel] at h5 h3
  rw [hc', Nat.mul_add] at h4
  omega

/-- the search with named loops -/
theorem srch_succ (leaf : List ℕ → Bool) (B2 G C R P O O1 s s7 r U A : ℕ) (acc : List ℕ) :
    srch leaf B2 G C R P O O1 s s7 (r + 1) U A acc =
      if (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) = 0 then Nat.ble 1 U else
      if U = 0 then false else
        loopF P (fun b A => srch leaf B2 G C R P O O1 s s7 r (U &&& ((G * b) >>> s)) (A &&& ((C * b) >>> s)) (b :: acc))
          ((if Nat.beq (pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) P = true
            then (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) else
            A &&& ((B2 * pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) >>> s)) % 255)
          A
          (if Nat.beq (pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) P = true
            then (A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) else
            A &&& ((B2 * pickF P O1 U ((A * R) >>> s) (((A &&& ((U * B2 + (128 - (U % 255 + r) / (r + 1)) * O) >>> s7)) % 255 - 5) / 2) 1) >>> s)) := by
  rw [← loopF_eq, ← br, ← pickF_eq, ← nr0, ← nr0]
  rfl

theorem srch_spec {n : ℕ} (hn : n < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range n).filter fun j => β j = true).card ≤ 127)
    (R2 : ℕ) (leaf : List ℕ → Bool) (r : ℕ) :
    ∀ (U V : ℕ → Bool) (A M : List ℕ), (∀ i ∈ A, i < n) →
      srch leaf (enc (2 * n) fun k => β (k % n)) (per' n β) (enc (2 * n) fun k => ν (k % n)) R2 (256 ^ n)
        (enc n (fun _ => true) * 256 ^ n) (enc n fun _ => true) (8 * n) (8 * n + 7) r (enc n U) (enc n V)
        (A.map fun i => 256 ^ i) = true →
      M.length ≤ r → Sub n M V → (∀ j < n, U j = true → ∃ x ∈ M, β ((x + n - j) % n) = true) →
      (∀ x ∈ M, ∀ y ∈ M.erase x, ν ((y + n - x) % n) = true) →
      M.length = r ∧ ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  induction r with
  | zero =>
    intro U V A M hA h hM _ hcov _
    have hM0 : M = [] := List.length_eq_zero_iff.mp (by omega)
    subst hM0
    refine ⟨rfl, A, by rw [List.append_nil], ?_⟩
    have hU : enc n U = 0 := by
      rw [enc_eq_zero]
      intro j hj
      by_contra hU
      obtain ⟨x, hx, _⟩ := hcov j hj (by simpa using hU)
      exact absurd hx List.not_mem_nil
    have h' : (Nat.rec (motive := fun _ => Bool) (leaf (A.map fun i => 256 ^ i)) (fun _ _ => true) (enc n U) : Bool) = true := h
    rw [nr0, if_pos hU] at h'
    exact h'
  | succ r ih =>
    intro U V A M hA h hlen hMV hcov hν
    set B2 := enc (2 * n) fun k => β (k % n) with hB2
    set N2 := enc (2 * n) fun k => ν (k % n) with hN2
    set O1 := enc n (fun _ => true) with hO1
    have hcard : enc n U % 255 = ((Finset.range n).filter fun j => U j = true).card := enc_card hn U
    rw [srch_succ, hcard] at h
    set c := (((Finset.range n).filter fun j => U j = true).card + r) / (r + 1) with hc
    set Cs : ℕ → Bool := fun i => V i && decide (c ≤ killCount n β U i) with hCs
    have hcand : enc n V &&& ((enc n U * B2 + (128 - c) * (O1 * 256 ^ n)) >>> (8 * n + 7)) = enc n Cs := by
      rw [enc_and]
      exact enc_congr fun i hi => by rw [cand_bit β U hβ c hi]
    rw [hcand] at h
    set child : ℕ → ℕ → Bool := fun b W => srch leaf B2 (per' n β) N2 R2 (256 ^ n) (O1 * 256 ^ n) O1 (8 * n) (8 * n + 7) r
      (enc n U &&& ((per' n β * b) >>> (8 * n))) (W &&& ((N2 * b) >>> (8 * n))) (b :: A.map fun i => 256 ^ i) with hchild
    have hUpos : enc n U ≠ 0 := by
      intro h0
      rw [h0] at h
      split at h
      · exact absurd h (by decide)
      · rw [if_pos rfl] at h; exact absurd h (by decide)
    have hpos : 0 < ((Finset.range n).filter fun j => U j = true).card := by
      rw [Finset.card_pos]
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      exact hUpos (enc_eq_zero.mpr fun j hj => by simpa using hne (Finset.mem_range.mpr hj))
    -- a successful child for some member of `M` is enough
    have fin : (∃ x ∈ M, ∃ V1, child (256 ^ x) (enc n V1) = true ∧ Sub n M V1) →
        M.length = r + 1 ∧ ∃ L : List ℕ, L.Perm (A ++ M) ∧ leaf (L.map fun i => 256 ^ i) = true := by
      rintro ⟨x, hx, V1, h1, h2⟩
      have hxn := (hMV x hx).1
      rw [hchild] at h1
      beta_reduce at h1
      rw [row' β U hxn, hN2, row ν V1 hxn] at h1
      have hl : (M.erase x).length + 1 = M.length := by
        rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
      obtain ⟨hlen', L, hL, hl'⟩ := ih _ _ (x :: A) (M.erase x)
        (fun i hi => by rcases List.mem_cons.mp hi with rfl | hi; exacts [hxn, hA i hi]) h1
        (by omega)
        (fun y hy => by
          have hy' := List.mem_of_mem_erase hy
          refine ⟨(h2 y hy').1, ?_⟩
          rw [(h2 y hy').2, hν x hx y hy]; rfl)
        (fun j hj hU => by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
          obtain ⟨y, hy, hb⟩ := hcov j hj hU.1
          refine ⟨y, (List.mem_erase_of_ne ?_).mpr hy, hb⟩
          rintro rfl
          rw [hU.2] at hb; exact absurd hb (by decide))
        (fun a ha b hb => hν a (List.mem_of_mem_erase ha) b (by
          rw [List.erase_comm] at hb; exact List.mem_of_mem_erase hb))
      refine ⟨by omega, L, hL.trans ?_, hl'⟩
      rw [List.cons_append]
      exact List.perm_middle.symm.trans (List.Perm.append_left A (List.perm_cons_erase hx).symm)
    obtain ⟨x0, hx0, hheavy⟩ := heavy_ex β U M r hlen hpos hcov
    have hx0C : Cs x0 = true := by
      simp only [hCs, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(hMV x0 hx0).2, hheavy⟩
    have hne : enc n Cs ≠ 0 := by
      intro h0
      rw [enc_eq_zero] at h0
      rw [h0 x0 (hMV x0 hx0).1] at hx0C; exact absurd hx0C (by decide)
    have hCV : ∀ i < n, Cs i = true → V i = true := by
      intro i _ hi; simp only [hCs, Bool.and_eq_true] at hi; exact hi.1
    rw [if_neg hne, if_neg hUpos] at h
    rcases pick_spec O1 ((enc n V * R2) >>> (8 * n)) U ((enc n Cs % 255 - 5) / 2) 1 with h3 | ⟨b, hbn, hUb, h3⟩
    · rw [h3, if_pos (Nat.beq_refl _)] at h
      rcases loop_spec child M _ _ V hCV hMV h with h4 | h4
      · exact fin h4
      · rw [h4 x0 hx0] at hx0C; exact absurd hx0C (by decide)
    · have hbP : (256 : ℕ) ^ b ≠ 256 ^ n := fun e => absurd (Nat.pow_right_injective (by norm_num : 2 ≤ 256) e) (by omega)
      rw [h3, if_neg (by rw [Nat.beq_eq]; exact hbP)] at h
      have e : enc n V &&& ((B2 * 256 ^ b) >>> (8 * n)) = enc n fun i => V i && β ((i + n - b) % n) := row β V hbn
      rw [e] at h
      rcases loop_spec child M _ _ V (fun i _ hi => by simp only [Bool.and_eq_true] at hi; exact hi.1) hMV h with h4 | h4
      · exact fin h4
      · obtain ⟨y, hy, hby⟩ := hcov b hbn hUb
        have := h4 y hy
        rw [(hMV y hy).2, hby] at this; exact absurd this (by decide)
theorem enc_ne {n : ℕ} {S : ℕ → Bool} (h : enc n S ≠ 0) : ∃ j < n, S j = true := by
  by_contra hc
  exact h (enc_eq_zero.mpr fun i hi => by
    by_contra hS
    exact hc ⟨i, hi, by simpa using hS⟩)

theorem suf_eq {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) :
    suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) =
      enc n fun j => l.all fun i => !b false ((i + n - j) % n) && !b true ((i + n - j) % n) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) ((a :: l).map fun i => 256 ^ i) =
        (suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) &&&
          ((per' n (b false) * 256 ^ a) >>> (8 * n))) &&& ((per' n (b true) * 256 ^ a) >>> (8 * n)) := rfl
    have ha := hl a (by simp)
    rw [e, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), row' _ _ ha, row' _ _ ha]
    refine enc_congr fun j _ => ?_
    rw [List.all_cons]
    cases b false ((a + n - j) % n) <;> cases b true ((a + n - j) % n) <;> simp

theorem lft_spec {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ T : ℕ → Bool,
    lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) (enc n T) = true →
    ∀ e : ℕ → Bool, ∃ j < n, T j = true ∧ ∀ i ∈ l, b (e i) ((i + n - j) % n) = false := by
  induction l with
  | nil =>
    intro T h e
    have h' : Nat.ble 1 (enc n T) = true := h
    obtain ⟨j, hj, hT⟩ := enc_ne (n := n) (S := T) (by have := Nat.le_of_ble_eq_true h'; omega)
    exact ⟨j, hj, hT, by simp⟩
  | cons a l ih =>
    intro T h e
    have ha := hl a (by simp)
    have h' : (Nat.rec (motive := fun _ => Bool)
        (Bool.and (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b false) * 256 ^ a) >>> (8 * n))))
          (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b true) * 256 ^ a) >>> (8 * n)))))
        (fun _ _ => true) (enc n T &&& suf (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n)
          ((a :: l).map fun i => 256 ^ i)) : Bool) = true := h
    rw [nr0, suf_eq b (a :: l) hl, enc_and] at h'
    split at h'
    · rw [row' _ _ ha, row' _ _ ha] at h'
      obtain ⟨h0, h1⟩ := (Bool.and_eq_true_iff (x := lft _ _ _ _ _ _)).mp h'
      have key : ∀ q : Bool, e a = q →
          lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n fun j => T j && !b q ((a + n - j) % n)) = true →
          ∃ j < n, T j = true ∧ ∀ i ∈ a :: l, b (e i) ((i + n - j) % n) = false := by
        intro q hq hk
        obtain ⟨j, hj, hT, hi⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _ hk e
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
        refine ⟨j, hj, hT.1, fun i hi' => ?_⟩
        rcases List.mem_cons.mp hi' with rfl | hi'
        · rw [hq]; exact hT.2
        · exact hi i hi'
      cases hq : e a
      · exact key false hq h0
      · exact key true hq h1
    · rename_i hne
      obtain ⟨j, hj, hS⟩ := enc_ne hne
      rw [enc_bit _ hj] at hS
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hS
      refine ⟨j, hj, hS.1, fun i hi => ?_⟩
      cases e i
      · exact (hS.2 i hi).1
      · exact (hS.2 i hi).2

theorem lfo_spec {n : ℕ} (b : Bool → ℕ → Bool) (l : List ℕ) (hl : ∀ i ∈ l, i < n) : ∀ T : ℕ → Bool,
    lfo (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i) (enc n T) = true →
    ∀ e : ℕ → Bool, (∃ i ∈ l, e i = true) → ∃ j < n, T j = true ∧ ∀ i ∈ l, b (e i) ((i + n - j) % n) = false := by
  induction l with
  | nil => intro T _ e he; obtain ⟨i, hi, _⟩ := he; exact absurd hi List.not_mem_nil
  | cons a l ih =>
    intro T h e he
    have ha := hl a (by simp)
    have hl' : ∀ i ∈ l, i < n := fun i hi => hl i (List.mem_cons_of_mem _ hi)
    have h' : Bool.and (lft (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b true) * 256 ^ a) >>> (8 * n))))
          (lfo (enc n fun _ => true) (per' n (b false)) (per' n (b true)) (8 * n) (l.map fun i => 256 ^ i)
            (enc n T &&& ((per' n (b false) * 256 ^ a) >>> (8 * n)))) = true := h
    rw [row' _ _ ha, row' _ _ ha] at h'
    obtain ⟨h1, h0⟩ := (Bool.and_eq_true_iff (x := lft _ _ _ _ _ _)).mp h'
    have fin : ∀ q : Bool, e a = q → (∃ j < n, (T j && !b q ((a + n - j) % n)) = true ∧
        ∀ i ∈ l, b (e i) ((i + n - j) % n) = false) →
        ∃ j < n, T j = true ∧ ∀ i ∈ a :: l, b (e i) ((i + n - j) % n) = false := by
      rintro q hq ⟨j, hj, hT, hi⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
      refine ⟨j, hj, hT.1, fun i hi' => ?_⟩
      rcases List.mem_cons.mp hi' with rfl | hi'
      · rw [hq]; exact hT.2
      · exact hi i hi'
    cases hq : e a
    · refine fin false hq (ih hl' _ h0 e ?_)
      obtain ⟨i, hi, hei⟩ := he
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hq] at hei; exact absurd hei (by decide)
      · exact ⟨i, hi, hei⟩
    · exact fin true hq (lft_spec b l hl' _ h1 e)

/-! ### Ratio classes -/

theorem rm_eq (m : ℕ) (S : ℕ → Bool) (j : ℕ) : rm (enc m S) j = enc m fun k => S k && !decide (k = j) := by
  change enc m S ^^^ (enc m S &&& 256 ^ j) = _
  rw [enc_and, enc_xor]
  refine enc_congr fun k _ => ?_
  rw [pow256, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h; simp
  · rw [decide_eq_false h, decide_eq_false (by omega)]; simp

theorem nxt_eq {h d : ℕ} (hd : 1 ≤ d) (hdh : d < h) (ν : ℕ → Bool) :
    nxt h (enc (2 * h) fun k => ν (k % h)) d =
      enc (2 * h) fun k => (fun i => ν i && !decide (i = d) && !decide (i = h - d)) (k % h) := by
  change rm (rm (rm (rm _ d) (h + d)) (h - d)) (2 * h - d) = _
  rw [rm_eq, rm_eq, rm_eq, rm_eq]
  refine enc_congr fun k hk => ?_
  have hm : k % h = k ∨ k % h = k - h ∧ h ≤ k := by
    rcases Nat.lt_or_ge k h with h1 | h1
    · exact Or.inl (Nat.mod_eq_of_lt h1)
    · right; rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
  have hlt := Nat.mod_lt k (show 0 < h by omega)
  beta_reduce
  generalize k % h = i at *
  cases ν i
  · simp
  · rw [Bool.eq_iff_iff]
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

/-- both differences of `i` and `j` are still allowed -/
def Ap (h : ℕ) (ν : ℕ → Bool) (i j : ℕ) : Prop := ν ((j + h - i) % h) = true ∧ ν ((i + h - j) % h) = true

theorem Ap.symm {h : ℕ} {ν : ℕ → Bool} {i j : ℕ} (H : Ap h ν i j) : Ap h ν j i := ⟨H.2, H.1⟩

theorem exists_pair {R : ℕ → ℕ → Prop} : ∀ l : List ℕ, ¬ l.Pairwise R →
    ∃ a b rest, l.Perm (a :: b :: rest) ∧ ¬ R a b
  | [], h => absurd List.Pairwise.nil h
  | x :: l, h => by
    by_cases hx : ∀ y ∈ l, R x y
    · obtain ⟨a, b, rest, hp, hR⟩ := exists_pair l fun hl => h (List.pairwise_cons.mpr ⟨hx, hl⟩)
      refine ⟨a, b, x :: rest, ?_, hR⟩
      exact (hp.cons x).trans ((List.Perm.swap a x _).trans ((List.Perm.swap b x _).cons a))
    · push Not at hx
      obtain ⟨y, hy, hR⟩ := hx
      exact ⟨x, y, l.erase y, (List.perm_cons_erase hy).cons x, hR⟩

/-- Differences mod `h` do not change under a translation mod `h`. -/
theorem shift_diff {h i j c : ℕ} (hi : i < h) (hj : j < h) :
    ((j + c) % h + h - (i + c) % h) % h = (j + h - i) % h := by
  have h0 : 0 < h := by omega
  have a1 := Nat.mod_lt (j + c) h0
  have a2 := Nat.mod_lt (i + c) h0
  have e : (j + c) % h + h - (i + c) % h + (i + c) ≡ j + h - i + (i + c) [MOD h] := by
    have b1 : (j + c) % h + h - (i + c) % h + (i + c) =
        (j + c) % h + h * (1 + (i + c) / h) := by
      have := Nat.div_add_mod (i + c) h
      rw [Nat.mul_add]; omega
    have b2 : j + h - i + (i + c) = j + c + h * 1 := by omega
    rw [b1, b2]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod]
  exact Nat.ModEq.add_right_cancel' _ e

theorem diff_cases {h a b : ℕ} (ha : a < h) (hb : b < h) :
    (a = b ∧ (b + h - a) % h = 0 ∧ (a + h - b) % h = 0) ∨
      (a < b ∧ (b + h - a) % h = b - a ∧ (a + h - b) % h = h - (b - a)) ∨
      (b < a ∧ (b + h - a) % h = h - (a - b) ∧ (a + h - b) % h = a - b) := by
  have key : ∀ x y, x < y → y < h → (y + h - x) % h = y - x ∧ (x + h - y) % h = h - (y - x) := by
    intro x y hxy hy
    rw [show y + h - x = y - x + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact Or.inr (Or.inl ⟨hab, key a b hab hb⟩)
  · subst hab
    left
    rw [show a + h - a = h by omega, Nat.mod_self]; exact ⟨rfl, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨hab, (key b a hab ha).2, (key b a hab ha).1⟩)

/-- the result of the search for a cover `l` -/
def Out (h K : ℕ) (leaf : List ℕ → Bool) (l : List ℕ) : Prop :=
  l.length = K + 2 ∧ ∃ (c : ℕ) (L : List ℕ), L.Perm (l.map fun i => (i + c) % h) ∧ leaf (L.map fun i => 256 ^ i) = true

theorem cls_spec {h : ℕ} (hh : h < 255) (β ν : ℕ → Bool) (hβ : ((Finset.range h).filter fun j => β j = true).card ≤ 127)
    (R : ℕ) (leaf : List ℕ → Bool) (K d : ℕ) (hd : d < h)
    (hc : cls leaf (enc (2 * h) fun k => β (k % h)) (per' h β) R (256 ^ h) (enc h fun _ => true) (8 * h) h K
      (enc (2 * h) fun k => ν (k % h)) d = true)
    (rest : List ℕ) (hlen : rest.length ≤ K) (hlt : ∀ i ∈ rest, i < h)
    (hpw : (0 :: d :: rest).Pairwise (Ap h ν))
    (hcov : ∀ j < h, ∃ x ∈ 0 :: d :: rest, β ((x + h - j) % h) = true) :
    rest.length = K ∧ ∃ L : List ℕ, L.Perm (0 :: d :: rest) ∧ leaf (L.map fun i => 256 ^ i) = true := by
  have h0 : 0 < h := by omega
  have hc' : srch leaf (enc (2 * h) fun k => β (k % h)) (per' h β) (enc (2 * h) fun k => ν (k % h)) R (256 ^ h)
      (enc h (fun _ => true) * 256 ^ h) (enc h fun _ => true) (8 * h) (8 * h + 7) K
      ((enc h (fun _ => true) &&& ((per' h β * 256 ^ 0) >>> (8 * h))) &&& ((per' h β * 256 ^ d) >>> (8 * h)))
      ((enc h (fun _ => true) &&& ((enc (2 * h) (fun k => ν (k % h)) * 256 ^ 0) >>> (8 * h))) &&&
        ((enc (2 * h) (fun k => ν (k % h)) * 256 ^ d) >>> (8 * h)))
      ([d, 0].map fun i => 256 ^ i) = true := hc
  rw [row' _ _ h0, row' _ _ hd, row _ _ h0, row _ _ hd] at hc'
  have p1 := List.pairwise_cons.mp hpw
  have p2 := List.pairwise_cons.mp p1.2
  obtain ⟨h1, L, hL, hl⟩ := srch_spec hh β ν hβ R leaf K _ _ [d, 0] rest
    (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega) hc' hlen
    (fun y hy => ⟨hlt y hy, by
      simp only [Bool.true_and, Bool.and_eq_true]
      exact ⟨(p1.1 y (List.mem_cons_of_mem _ hy)).1, (p2.1 y hy).1⟩⟩)
    (fun j hj hU => by
      simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hU
      obtain ⟨x, hx, hb⟩ := hcov j hj
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hU.1] at hb; exact absurd hb (by decide)
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [hU.2] at hb; exact absurd hb (by decide)
        · exact ⟨x, hx, hb⟩)
    (fun x hx y hy => by
      have := ((List.perm_cons_erase hx).pairwise_iff Ap.symm).mp p2.2
      exact ((List.pairwise_cons.mp this).1 y hy).1)
  refine ⟨h1, L, hL.trans ?_, hl⟩
  exact List.Perm.swap 0 d rest

theorem walk_cons (leaf : List ℕ → Bool) (B2 G R P F s h K d : ℕ) (ds : List ℕ) (C : ℕ) :
    walk leaf B2 G R P F s h K (d :: ds) C = true ↔
      cls leaf B2 G R P F s h K C d = true ∧ walk leaf B2 G R P F s h K ds (nxt h C d) = true := by
  have e : walk leaf B2 G R P F s h K (d :: ds) C = (Bool.rec (motive := fun _ => Bool) false
    (walk leaf B2 G R P F s h K ds (nxt h C d)) (cls leaf B2 G R P F s h K C d) : Bool) := rfl
  rw [e, br]
  split <;> simp_all

theorem walk_append (leaf : List ℕ → Bool) (B2 G R P F s h K : ℕ) (l1 l2 : List ℕ) : ∀ C : ℕ,
    walk leaf B2 G R P F s h K (l1 ++ l2) C = true ↔
      walk leaf B2 G R P F s h K l1 C = true ∧ walk leaf B2 G R P F s h K l2 (l1.foldl (nxt h) C) = true := by
  induction l1 with
  | nil => intro C; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | cons d l1 ih => intro C; rw [List.cons_append, walk_cons, walk_cons, ih, List.foldl_cons, and_assoc]

theorem walk_spec {h : ℕ} (hh : h < 255) (β : ℕ → Bool) (hβ : ((Finset.range h).filter fun j => β j = true).card ≤ 127)
    (R : ℕ) (leaf : List ℕ → Bool) (K : ℕ) (l : List ℕ) (hlen : l.length ≤ K + 2) (h2 : 2 ≤ l.length) (hlt : ∀ i ∈ l, i < h)
    (hcov : ∀ j < h, ∃ x ∈ l, β ((x + h - j) % h) = true) (ds : List ℕ) :
    ∀ ν : ℕ → Bool, (∀ d ∈ ds, 1 ≤ d ∧ d < h) → (∀ i < h, ν i = true → 1 ≤ i ∧ (i ∈ ds ∨ h - i ∈ ds)) →
      l.Pairwise (Ap h ν) →
      walk leaf (enc (2 * h) fun k => β (k % h)) (per' h β) R (256 ^ h) (enc h fun _ => true) (8 * h) h K ds
        (enc (2 * h) fun k => ν (k % h)) = true → Out h K leaf l := by
  have h0 : 0 < h := by
    match l, h2 with
    | a :: _, _ => have := hlt a (by simp); omega
  induction ds with
  | nil =>
    intro ν _ hall hpw _
    exfalso
    match l, h2 with
    | a :: b :: rest, _ =>
      have := ((List.pairwise_cons.mp hpw).1 b (by simp)).1
      have := (hall _ (Nat.mod_lt _ h0) this).2
      simp at this
  | cons d ds ih =>
    intro ν hds hall hpw hw
    obtain ⟨hd1, hdh⟩ := hds d (by simp)
    rw [walk_cons, nxt_eq hd1 hdh] at hw
    set ν' : ℕ → Bool := fun i => ν i && !decide (i = d) && !decide (i = h - d) with hν'
    by_cases hp : l.Pairwise (Ap h ν')
    · refine ih ν' (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (fun i hi hν => ?_) hp hw.2
      simp only [hν', Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hν
      obtain ⟨h1, h3⟩ := hall i hi hν.1.1
      refine ⟨h1, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl ((List.mem_cons.mp h3).resolve_left hν.1.2)
      · exact Or.inr ((List.mem_cons.mp h3).resolve_left (by omega))
    · obtain ⟨a, b, rest, hpm, hab⟩ := exists_pair l hp
      have hA : Ap h ν a b := (List.pairwise_cons.mp ((hpm.pairwise_iff Ap.symm).mp hpw)).1 b (by simp)
      have ha : a < h := hlt a (hpm.mem_iff.mpr (by simp))
      have hb : b < h := hlt b (hpm.mem_iff.mpr (by simp))
      -- one class: a pair with difference `d`
      have one : ∀ a b : ℕ, a < h → l.Perm (a :: b :: rest) → (b + h - a) % h = d → Out h K leaf l := by
        intro a b ha hpm hdiff
        have hmem : ∀ i ∈ a :: b :: rest, i < h := fun i hi => hlt i (hpm.mem_iff.mpr hi)
        let s : ℕ → ℕ := fun i => (i + (h - a)) % h
        have hsa : s a = 0 := by simp only [s]; rw [Nat.add_sub_cancel' ha.le, Nat.mod_self]
        have hsb : s b = d := by simp only [s]; rw [← hdiff]; congr 1; omega
        have hmap : (a :: b :: rest).map s = 0 :: d :: rest.map s := by
          rw [List.map_cons, List.map_cons, hsa, hsb]
        have hl' : rest.length + 2 = l.length := by rw [hpm.length_eq]; rfl
        obtain ⟨e1, L, hL, hleaf⟩ := cls_spec hh β ν hβ R leaf K d hdh hw.1 (rest.map s)
          (by rw [List.length_map]; omega)
          (by intro i hi; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; exact Nat.mod_lt _ h0)
          (by
            rw [← hmap, List.pairwise_map]
            refine ((hpm.pairwise_iff Ap.symm).mp hpw).imp_of_mem fun {i j} hi hj hij => ?_
            unfold Ap at *
            rw [shift_diff (hmem i hi) (hmem j hj), shift_diff (hmem j hj) (hmem i hi)]
            exact hij)
          (by
            intro j hj
            obtain ⟨x, hx, hbx⟩ := hcov ((j + a) % h) (Nat.mod_lt _ h0)
            refine ⟨s x, ?_, ?_⟩
            · rw [← hmap]; exact List.mem_map_of_mem (hpm.mem_iff.mp hx)
            · have hxh := hlt x hx
              have e : (s x + h - j) % h = (x + h - (j + a) % h) % h := by
                have e2 := shift_diff (h := h) (i := (j + a) % h) (j := x) (c := h - a) (Nat.mod_lt _ h0) hxh
                have e3 : ((j + a) % h + (h - a)) % h = j := by
                  rw [Nat.mod_add_mod, show j + a + (h - a) = j + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
                rw [e3] at e2; exact e2
              rw [e]; exact hbx)
        rw [List.length_map] at e1
        refine ⟨by omega, h - a, L, hL.trans ?_, hleaf⟩
        rw [← hmap]; exact (hpm.map s).symm
      have hor : (b + h - a) % h = d ∨ (a + h - b) % h = d := by
        by_contra hne
        push Not at hne
        apply hab
        have a1 := hall _ (Nat.mod_lt _ h0) hA.1
        have a2 := hall _ (Nat.mod_lt _ h0) hA.2
        have := diff_cases ha hb
        constructor
        · simp only [hν', hA.1, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
        · simp only [hν', hA.2, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          omega
      rcases hor with h1 | h1
      · exact one a b ha hpm h1
      · exact one b a hb (hpm.trans (List.Perm.swap b a rest)) h1

/-! ### From speeds to indices -/

theorem mask_spec (f : ℕ → ℕ) (n r : ℕ) :
    (Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 (f k))) n : ℕ).testBit r = true →
      ∃ k < n, f k = r := by
  induction n with
  | zero => intro h; exact absurd h (by simp)
  | succ n ih =>
    intro h
    have h' : ((Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.lor ih (Nat.pow 2 (f k))) n : ℕ) ||| 2 ^ f n).testBit r = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h'
    rcases h' with h' | h'
    · obtain ⟨k, hk, hr⟩ := ih h'; exact ⟨k, by omega, hr⟩
    · exact ⟨n, by omega, h'⟩

theorem mask_full {m r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ m) : (2 ^ (m + 1) - 2).testBit r = true := by
  have : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by rw [pow_succ]; omega
  rw [this]
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_two_pow_sub_one]
  simpa using h2

theorem bd_symm {n d N a b : ℕ} (hnd : n ≤ d) (h : a + b = N) : bd n d N a = bd n d N b := by
  have key : ∀ a b, a + b = N → (n * N ≤ d * a ↔ d * b ≤ (d - n) * N) := by
    intro a b hab
    obtain ⟨c, rfl⟩ : ∃ c, d = n + c := ⟨d - n, by omega⟩
    rw [Nat.add_sub_cancel_left, ← hab]
    constructor <;> intro h <;> nlinarith
  have e : ∀ x, bd n d N x = !(decide (n * N ≤ d * x) && decide (d * x ≤ (d - n) * N)) := by
    intro x
    unfold bd
    congr 1
    rw [Bool.eq_iff_iff]
    change ((Nat.ble (n * N) (d * x)) && (Nat.ble (d * x) ((d - n) * N))) = true ↔ _
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  rw [e, e, decide_eq_decide.mpr (key a b h), decide_eq_decide.mpr (key b a (by omega)).symm, Bool.and_comm]

theorem bd_false {n d N x : ℕ} (h : bd n d N x = false) : n * N ≤ d * x ∧ d * x ≤ (d - n) * N := by
  unfold bd at h
  have h' : Bool.and (Nat.ble (n * N) (d * x)) (Nat.ble (d * x) ((d - n) * N)) = true := by
    cases hq : Bool.and (Nat.ble (n * N) (d * x)) (Nat.ble (d * x) ((d - n) * N))
    · rw [show Bool.and (Nat.ble (Nat.mul n N) (Nat.mul d x)) (Nat.ble (Nat.mul d x) (Nat.mul (Nat.sub d n) N)) = false from hq] at h
      exact absurd h (by decide)
    · rfl
  have h2 := (Bool.and_eq_true_iff (x := Nat.ble (n * N) (d * x))).mp h'
  exact ⟨Nat.le_of_ble_eq_true h2.1, Nat.le_of_ble_eq_true h2.2⟩

/-- equal up to sign mod `p` -/
def Sg (p a b : ℕ) : Prop := a % p = b % p ∨ (a + b) % p = 0

theorem Sg.mul {p a b : ℕ} (h : Sg p a b) (c : ℕ) : Sg p (c * a) (c * b) := by
  rcases h with h | h
  · left; rw [Nat.mul_mod, h, ← Nat.mul_mod]
  · right; rw [← Nat.mul_add, Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod]

theorem Sg.trans {p a b c : ℕ} (h1 : Sg p a b) (h2 : Sg p b c) : Sg p a c := by
  unfold Sg at *
  simp only [← Nat.dvd_iff_mod_eq_zero] at *
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; rw [h1, h2]
  · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact h2
  · right; rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← h2, ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact h1
  · left
    have : a + b ≡ b + c [MOD p] := ((Nat.modEq_zero_iff_dvd).mpr h1).trans ((Nat.modEq_zero_iff_dvd).mpr h2).symm
    rw [Nat.add_comm b c] at this
    exact Nat.ModEq.add_right_cancel' b this

structure Gok (n d p g h : ℕ) : Prop where
  hp : p = 2 * h + 1
  hg : g ^ h % p = p - 1
  hh : h < 255
  hs : ∀ r, 1 ≤ r → r ≤ h → ∃ k < h, min (g ^ k % p) (p - g ^ k % p) = r
  hb : ((Finset.range h).filter fun j => bA n d p g j = true).card ≤ 127
  hne : ∃ k < h, bA n d p g k = false

theorem gok_spec {n d p g h : ℕ} (H : gok n d p g h = true) : Gok n d p g h := by
  unfold gok at H
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := H
  have h3' : h < 255 := by simpa [Nat.blt_eq] using h3
  have hc := enc_card h3' (bA n d p g)
  rw [mkE_eq] at h5 h6
  have h5' : enc h (bA n d p g) % 255 ≤ 127 := Nat.le_of_ble_eq_true h5
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, h3', ?_, by rw [← hc]; exact h5', ?_⟩
  · intro r hr1 hr2
    have e := Nat.eq_of_beq_eq_true h4
    have hb := mask_full hr1 hr2
    rw [show (2 ^ (h + 1) - 2 : ℕ) = Nat.sub (Nat.pow 2 (Nat.add h 1)) 2 from rfl, ← e] at hb
    exact mask_spec (fun k => min (g ^ k % p) (p - g ^ k % p)) h r hb
  · by_contra hall
    push Not at hall
    have : ((Finset.range h).filter fun j => bA n d p g j = true) = Finset.range h :=
      Finset.filter_true_of_mem fun j hj => by simpa using hall j (Finset.mem_range.mp hj)
    rw [this, Finset.card_range] at hc
    have h6' : Nat.beq (enc h (bA n d p g) % 255) h = false := by
      rw [Bool.not_eq_true'] at h6; exact h6
    rw [hc] at h6'
    simp [Nat.beq_eq] at h6'

/-- the finished walk over all differences, for `K + 2` speeds -/
def Wk (n d p g h K : ℕ) (ds : List ℕ) : Prop :=
  walk (fun l => lfo (enc h fun _ => true) (per' h (bB n d p g false)) (per' h (bB n d p g true)) (8 * h) l (enc h fun _ => true))
    (enc (2 * h) fun k => bA n d p g (k % h)) (per' h (bA n d p g))
    (enc h (fun _ => true) * (256 ^ h + 1) - per' h (bA n d p g)) (256 ^ h) (enc h fun _ => true) (8 * h) h K ds
    (enc (2 * h) fun k => (fun i => !Nat.beq i 0) (k % h)) = true

theorem Wk.start (n d p g h K : ℕ) (ds : List ℕ) : Wk n d p g h K (ds.take 0) := rfl

theorem Wk.next {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (m : ℕ) (h1 : Wk n d p g h K (ds.take a))
    (h2 : chk n d p g h K ds a m = true) : Wk n d p g h K (ds.take (a + m)) := by
  unfold Wk at *
  rw [List.take_add, walk_append]
  refine ⟨h1, ?_⟩
  unfold chk at h2
  simp only [fc_eq] at h2
  rw [mkE_eq, per_eq, per_eq] at h2
  exact h2

/-- `ds` holds every difference up to `h / 2` -/
def dok (h : ℕ) (ds : List ℕ) : Bool :=
  (ds.all fun d => Nat.ble 1 d && Nat.blt d h) &&
    Nat.beq (ds.foldr (fun d m => Nat.lor m (Nat.pow 2 d)) 0) (Nat.sub (Nat.pow 2 (Nat.add (Nat.div h 2) 1)) 2)

theorem dok_spec {h : ℕ} {ds : List ℕ} (H : dok h ds = true) :
    (∀ d ∈ ds, 1 ≤ d ∧ d < h) ∧ ∀ i, 1 ≤ i → i ≤ h / 2 → i ∈ ds := by
  unfold dok at H
  rw [Bool.and_eq_true] at H
  refine ⟨fun d hd => ?_, fun i h1 h2 => ?_⟩
  · have := List.all_eq_true.mp H.1 d hd
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, by simpa [Nat.blt_eq] using this.2⟩
  · have hb := mask_full h1 h2
    have e := Nat.eq_of_beq_eq_true H.2
    rw [show (2 ^ (h / 2 + 1) - 2 : ℕ) = Nat.sub (Nat.pow 2 (Nat.add (Nat.div h 2) 1)) 2 from rfl, ← e] at hb
    clear e H
    induction ds with
    | nil => exact absurd hb (by simp)
    | cons d ds ih =>
      have hb' : ((ds.foldr (fun d m => Nat.lor m (Nat.pow 2 d)) 0) ||| 2 ^ d).testBit i = true := hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb'
      rcases hb' with hb' | hb'
      · exact List.mem_cons_of_mem _ (ih hb')
      · rw [hb']; exact List.mem_cons_self ..

/-- A finished search: `p` divides one of `K + 2` speeds, or there is a good time. -/
theorem pok {n d p g h K : ℕ} {ds : List ℕ} (hnd : n ≤ d) (hG : gok n d p g h = true) (hD : dok h ds = true)
    (hW : Wk n d p g h K ds) : POK (K + 2) n d p := by
  obtain ⟨hp, hgh, hh, hs, hb, k0, hk0, hbk0⟩ := gok_spec hG
  obtain ⟨hd1, hd2⟩ := dok_spec hD
  intro y hy hodd
  have h0 : 0 < h := by omega
  have hpp : 0 < p := by omega
  -- indices of the speeds
  have hidx : ∀ i, ∃ x < h, Sg p (y i) (g ^ x) := by
    intro i
    have hne : y i % p ≠ 0 := fun e => hy i (Nat.dvd_of_mod_eq_zero e)
    have hlt := Nat.mod_lt (y i) hpp
    obtain ⟨k, hk, he⟩ := hs (min (y i % p) (p - y i % p)) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hlt' := Nat.mod_lt (g ^ k) hpp
    unfold Sg
    rw [Nat.add_mod]
    by_cases hc : y i % p = g ^ k % p
    · exact Or.inl hc
    · right
      rw [show y i % p + g ^ k % p = p by omega, Nat.mod_self]
  choose x hxh hx using hidx
  -- exponents may be reduced mod `h`
  have hred : ∀ a < h, ∀ t < h, Sg p (g ^ (a + t)) (g ^ ((a + t) % h)) := by
    intro a ha t ht
    rcases Nat.lt_or_ge (a + t) h with hlt | hge
    · left; rw [Nat.mod_eq_of_lt hlt]
    · right
      obtain ⟨r, hr⟩ : ∃ r, a + t = h + r := ⟨a + t - h, by omega⟩
      rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt (show r < h by omega), pow_add,
        show g ^ h * g ^ r + g ^ r = (g ^ h + 1) * g ^ r by ring, Nat.mul_mod, Nat.add_mod, hgh,
        Nat.mod_eq_of_lt (show 1 < p by omega), Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
  have hsg : ∀ i, ∀ t < h, Sg p (g ^ t * y i) (g ^ ((x i + t) % h)) := fun i t ht =>
    ((hx i).mul (g ^ t)).trans (by rw [← pow_add, Nat.add_comm t]; exact hred _ (hxh i) t ht)
  by_cases hcov : ∀ t < h, ∃ i, bA n d p g ((x i + t) % h) = true
  swap
  · -- a time mod `p`
    push Not at hcov
    obtain ⟨t, ht, hgood⟩ := hcov
    refine ⟨p, g ^ t, hpp, fun i => ?_⟩
    have hbi : bd n d p (g ^ ((x i + t) % h) % p) = false := by
      exact Bool.eq_false_of_not_eq_true (hgood i)
    apply bd_false
    rcases hsg i t ht with e | e
    · rw [e]; exact hbi
    · have a1 := Nat.mod_lt (g ^ t * y i) hpp
      have a2 := Nat.mod_lt (g ^ ((x i + t) % h)) hpp
      rw [Nat.add_mod] at e
      rcases Nat.eq_zero_or_pos (g ^ t * y i % p + g ^ ((x i + t) % h) % p) with e0 | e0
      · rw [show g ^ t * y i % p = g ^ ((x i + t) % h) % p by omega]; exact hbi
      · have e1 : g ^ t * y i % p + g ^ ((x i + t) % h) % p = p := by
          rcases Nat.lt_or_ge (g ^ t * y i % p + g ^ ((x i + t) % h) % p) p with hl | hl
          · rw [Nat.mod_eq_of_lt hl] at e; omega
          · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e; omega
        rw [bd_symm hnd e1]; exact hbi
  -- the indices cover all times: use an odd time mod `2p`
  let l : List ℕ := (Finset.univ.image x).toList
  have hmem : ∀ a, a ∈ l ↔ ∃ i, x i = a := by intro a; simp [l]
  have hnd' : l.Nodup := Finset.nodup_toList _
  have hlen : l.length ≤ K + 2 := by
    simp only [l, Finset.length_toList]
    exact Finset.card_image_le.trans (by simp)
  have hlt : ∀ a ∈ l, a < h := by intro a ha; obtain ⟨i, rfl⟩ := (hmem a).mp ha; exact hxh i
  have hcov' : ∀ j < h, ∃ a ∈ l, bA n d p g ((a + h - j) % h) = true := by
    intro j hj
    obtain ⟨i, hi⟩ := hcov ((h - j) % h) (Nat.mod_lt _ h0)
    refine ⟨x i, (hmem _).mpr ⟨i, rfl⟩, ?_⟩
    rw [Nat.add_mod_mod, ← Nat.add_sub_assoc (by omega)] at hi; exact hi
  have h2 : 2 ≤ l.length := by
    by_contra hlt2
    have : ∃ a < h, ∀ b ∈ l, b = a := by
      rcases hl : l with _ | ⟨a, l'⟩
      · exact ⟨0, h0, by simp⟩
      · have : l' = [] := by
          rw [hl, List.length_cons] at hlt2
          exact List.length_eq_zero_iff.mp (by omega)
        subst this
        exact ⟨a, hlt a (by rw [hl]; simp), by simp⟩
    obtain ⟨a, ha, hall⟩ := this
    obtain ⟨i, hi⟩ := hcov ((k0 + h - a) % h) (Nat.mod_lt _ h0)
    rw [hall (x i) ((hmem _).mpr ⟨i, rfl⟩), Nat.add_mod_mod, show a + (k0 + h - a) = k0 + h by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hk0, hbk0] at hi
    exact absurd hi (by decide)
  obtain ⟨hK, c, L, hL, hleaf⟩ := walk_spec hh (bA n d p g) hb _ _ K l hlen h2 hlt hcov' ds (fun i => !Nat.beq i 0) hd1
    (fun i hi hν => by
      have hi0 : i ≠ 0 := by rintro rfl; exact absurd hν (by decide)
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge (h / 2) i with hc | hc
      · exact Or.inr (hd2 _ (by omega) (by omega))
      · exact Or.inl (hd2 _ (by omega) hc))
    (by
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hnd'
      have := diff_cases (hlt a ha) (hlt b hb)
      have ha' := hlt a ha
      have hb' := hlt b hb
      constructor
      · simp only [beq0, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      · simp only [beq0, Bool.not_eq_true', decide_eq_false_iff_not]; omega) hW
  have hinj : Function.Injective x := by
    have hcard : (Finset.univ.image x).card = (Finset.univ : Finset (Fin (K + 2))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact (Finset.length_toList _).symm.trans hK
    exact fun i j hij => Finset.card_image_iff.mp hcard (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  -- parities, moved along with the translation by `c`
  let e : ℕ → Bool := fun a => decide (∃ i, (x i + c) % h = a ∧ y i % 2 = 1)
  have hshift : ∀ i j, (x i + c) % h = (x j + c) % h → i = j := by
    intro i j hij
    have : x i ≡ x j [MOD h] := Nat.ModEq.add_right_cancel' c hij
    exact hinj (by rwa [Nat.ModEq, Nat.mod_eq_of_lt (hxh i), Nat.mod_eq_of_lt (hxh j)] at this)
  have he : ∀ i, e ((x i + c) % h) = decide (y i % 2 = 1) := by
    intro i
    simp only [e]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨j, hj, hjy⟩; rwa [hshift j i hj] at hjy
    · exact fun hi => ⟨i, rfl, hi⟩
  have hLmem : ∀ i, (x i + c) % h ∈ L := fun i =>
    hL.mem_iff.mpr (List.mem_map_of_mem (f := fun a => (a + c) % h) ((hmem _).mpr ⟨i, rfl⟩))
  obtain ⟨j, hj, _, hgood⟩ := lfo_spec (bB n d p g) L
    (by intro a ha; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (hL.mem_iff.mp ha); exact Nat.mod_lt _ h0) (fun _ => true) hleaf e
    (by
      obtain ⟨i, hi⟩ := hodd
      exact ⟨_, hLmem i, by rw [he i, decide_eq_true_eq]; omega⟩)
  -- the time `t` in the old coordinates
  obtain ⟨t, ht, hti⟩ : ∃ t < h, ∀ i, ((x i + c) % h + h - j) % h = (x i + t) % h := by
    refine ⟨(c + (h - j)) % h, Nat.mod_lt _ h0, fun i => ?_⟩
    rw [Nat.add_sub_assoc hj.le, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  let m0 := g ^ t % p
  let s := if m0 % 2 = 1 then m0 else m0 + p
  have hs2 : s % 2 = 1 := by simp only [s]; split <;> omega
  have hsp : s % p = g ^ t % p := by
    simp only [s, m0]; split
    · exact Nat.mod_mod _ _
    · rw [Nat.add_mod_right, Nat.mod_mod]
  refine ⟨2 * p, s, by omega, fun i => ?_⟩
  have hbi := hgood _ (hLmem i)
  rw [he i, hti i] at hbi
  apply bd_false
  have hsy : Sg p (s * y i) (g ^ ((x i + t) % h)) := by
    have : Sg p (s * y i) (g ^ t * y i) := by left; rw [Nat.mul_mod, hsp, ← Nat.mul_mod]
    exact this.trans (hsg i t ht)
  have hmlt := Nat.mod_lt (g ^ ((x i + t) % h)) hpp
  have hzlt := Nat.mod_lt (s * y i) (show 0 < 2 * p by omega)
  have hz2 : s * y i % (2 * p) % 2 = y i % 2 := by
    rw [Nat.mod_mul_right_mod, Nat.mul_mod, hs2, Nat.one_mul, Nat.mod_mod]
  have hzp : s * y i % (2 * p) % p = s * y i % p := Nat.mod_mul_left_mod _ _ _
  have hbi' : bd n d (2 * p) (if Nat.beq (g ^ ((x i + t) % h) % p % 2) (Bool.toNat (decide (y i % 2 = 1))) = true
      then g ^ ((x i + t) % h) % p else g ^ ((x i + t) % h) % p + p) = false := by
    rw [← br]; exact hbi
  have ebeq : (Nat.beq (g ^ ((x i + t) % h) % p % 2) (Bool.toNat (decide (y i % 2 = 1))) = true) ↔
      g ^ ((x i + t) % h) % p % 2 = y i % 2 := by
    rw [Nat.beq_eq]
    rcases Nat.mod_two_eq_zero_or_one (y i) with h1 | h1 <;> simp [h1]
  simp only [ebeq] at hbi'
  have hsy' : s * y i % p = g ^ ((x i + t) % h) % p ∨ s * y i % p + g ^ ((x i + t) % h) % p = 0 ∨
      s * y i % p + g ^ ((x i + t) % h) % p = p := by
    rcases hsy with e1 | e1
    · exact Or.inl e1
    · right
      have a1 := Nat.mod_lt (s * y i) hpp
      rw [Nat.add_mod] at e1
      rcases Nat.lt_or_ge (s * y i % p + g ^ ((x i + t) % h) % p) p with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at e1; exact Or.inl e1
      · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at e1; right; omega
  rw [← hzp] at hsy'
  generalize s * y i % (2 * p) = z at *
  generalize g ^ ((x i + t) % h) % p = m at *
  have hzz : z % p = z ∧ z < p ∨ z % p = z - p ∧ p ≤ z := by
    rcases Nat.lt_or_ge z p with hl | hl
    · exact Or.inl ⟨Nat.mod_eq_of_lt hl, hl⟩
    · right; rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hl⟩
  split at hbi'
  · by_cases hzm : z = m
    · rw [hzm]; exact hbi'
    · rw [bd_symm (b := m) hnd (by omega)]; exact hbi'
  · by_cases hzm : z = m + p
    · rw [hzm]; exact hbi'
    · rw [bd_symm (b := m + p) hnd (by omega)]; exact hbi'

/-! ### The finite checks -/

theorem Wk.done {n d p g h K : ℕ} {ds : List ℕ} {a : ℕ} (h1 : Wk n d p g h K (ds.take a)) (h2 : ds.length ≤ a) :
    Wk n d p g h K ds := by rwa [List.take_of_length_le h2] at h1

def ds3_29 : List ℕ := [2, 3, 4, 5, 7, 1, 6]
def ds3_37 : List ℕ := [8, 2, 3, 4, 7, 1, 5, 6, 9]
def ds4_41 : List ℕ := [8, 2, 3, 4, 5, 9, 10, 1, 6, 7]
def ds4_61 : List ℕ := [2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1]
def ds4_71 : List ℕ := [12, 7, 9, 10, 11, 15, 16, 17, 1, 2, 4, 5, 8, 13, 14, 3, 6]
def ds4_97 : List ℕ := [20, 1, 2, 4, 9, 11, 12, 13, 15, 16, 21, 22, 23, 3, 5, 6, 7, 10, 17, 18, 19, 8, 24, 14]
def ds4_107 : List ℕ := [2, 12, 16, 17, 3, 4, 5, 6, 7, 9, 11, 13, 19, 20, 25, 26, 8, 10, 14, 15, 21, 22, 23, 24, 18, 1]
def ds5_31 : List ℕ := [5, 7, 1, 2, 4, 6, 3]
def ds5_37 : List ℕ := [9, 2, 4, 5, 6, 7, 8, 1, 3]
def ds5_61 : List ℕ := [8, 2, 4, 7, 9, 13, 14, 15, 3, 5, 6, 10, 11, 12, 1]
def ds5_67 : List ℕ := [2, 7, 8, 14, 15, 3, 4, 5, 6, 9, 10, 11, 12, 13, 16, 1]
def ds5_73 : List ℕ := [1, 14, 16, 2, 4, 6, 7, 9, 10, 11, 13, 15, 17, 3, 5, 12, 18, 8]
def ds5_79 : List ℕ := [16, 5, 6, 7, 8, 9, 10, 11, 13, 17, 19, 1, 2, 3, 12, 14, 15, 18, 4]
def ds5_83 : List ℕ := [3, 2, 7, 11, 12, 18, 1, 5, 6, 8, 13, 15, 16, 17, 19, 20, 4, 10, 14, 9]
def ds5_97 : List ℕ := [11, 20, 1, 3, 4, 6, 7, 8, 14, 16, 19, 21, 22, 24, 2, 9, 12, 13, 15, 17, 18, 23, 5, 10]
def ds5_103 : List ℕ := [4, 2, 5, 11, 19, 21, 22, 24, 25, 1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 20, 16, 18, 23]
def ds5_109 : List ℕ := [22, 1, 6, 25, 2, 4, 5, 7, 8, 10, 12, 13, 15, 18, 19, 20, 21, 23, 24, 26, 9, 11, 14, 16, 17, 27, 3]
def ds6_71 : List ℕ := [4, 6, 9, 14, 1, 2, 5, 7, 10, 13, 16, 17, 3, 11, 12, 15, 8]
def ds6_79 : List ℕ := [5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 1, 2, 3, 12, 13, 4]
def ds6_97 : List ℕ := [3, 8, 9, 23, 1, 2, 7, 13, 15, 16, 18, 19, 20, 21, 4, 5, 6, 10, 11, 12, 17, 22, 24, 14]
def ds6_101 : List ℕ := [4, 10, 11, 17, 20, 3, 5, 6, 7, 8, 9, 12, 14, 15, 18, 19, 24, 1, 2, 13, 16, 22, 23, 25, 21]
def ds6_107 : List ℕ := [1, 3, 10, 5, 7, 11, 16, 18, 19, 20, 23, 24, 25, 2, 4, 6, 8, 12, 13, 14, 15, 17, 21, 22, 26, 9]
def ds6_113 : List ℕ := [5, 1, 8, 10, 17, 19, 21, 23, 25, 26, 2, 3, 6, 7, 11, 12, 14, 15, 16, 20, 22, 24, 27, 28, 9, 13, 18, 4]
def ds6_127 : List ℕ := [1, 15, 23, 30, 2, 4, 5, 6, 8, 11, 12, 13, 17, 20, 21, 22, 24, 27, 3, 7, 10, 14, 16, 19, 25, 26, 28, 29, 31, 9, 18]
def ds6_137 : List ℕ := [3, 6, 7, 11, 25, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 34, 4, 5, 8, 12, 13, 14, 17, 18, 31, 1, 2, 9, 28, 30, 10]
def ds6_139 : List ℕ := [3, 11, 16, 10, 12, 18, 25, 26, 30, 1, 6, 8, 17, 20, 21, 22, 23, 24, 27, 28, 29, 31, 32, 33, 34, 2, 4, 7, 9, 13, 14, 19, 15, 5]
def ds6_149 : List ℕ := [16, 8, 25, 28, 29, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 20, 21, 22, 26, 27, 30, 31, 32, 33, 34, 35, 36, 1, 2, 9, 10, 18, 19, 23, 24, 37, 17]
def ds6_151 : List ℕ := [28, 1, 9, 11, 13, 14, 19, 21, 23, 24, 2, 3, 6, 7, 12, 15, 16, 17, 20, 25, 27, 29, 31, 32, 33, 37, 4, 5, 8, 18, 22, 26, 30, 34, 35, 36, 10]
def ds6_157 : List ℕ := [11, 1, 16, 26, 39, 3, 5, 7, 9, 12, 13, 17, 20, 22, 24, 27, 28, 29, 30, 32, 34, 35, 36, 37, 2, 6, 8, 10, 14, 18, 21, 25, 31, 38, 4, 19, 23, 33, 15]
def ds6_163 : List ℕ := [39, 28, 30, 4, 5, 10, 12, 14, 16, 19, 21, 22, 24, 34, 36, 37, 3, 7, 11, 13, 15, 17, 18, 20, 23, 25, 26, 27, 29, 31, 32, 33, 35, 1, 6, 8, 9, 38, 40, 2]
def ds6_167 : List ℕ := [25, 7, 24, 26, 3, 13, 14, 15, 21, 27, 4, 5, 8, 9, 11, 16, 17, 18, 19, 20, 23, 30, 34, 35, 36, 1, 2, 6, 22, 28, 29, 32, 33, 37, 38, 39, 40, 41, 10, 12, 31]
def ds6_173 : List ℕ := [38, 13, 16, 43, 2, 3, 4, 12, 14, 15, 19, 28, 32, 37, 5, 6, 7, 8, 10, 17, 21, 23, 24, 25, 26, 27, 31, 36, 39, 40, 41, 1, 9, 11, 18, 20, 22, 30, 33, 34, 35, 42, 29]
def ds6_179 : List ℕ := [17, 33, 36, 2, 7, 23, 35, 44, 5, 6, 8, 9, 11, 12, 14, 18, 20, 22, 26, 27, 28, 29, 30, 32, 34, 39, 40, 42, 43, 1, 3, 4, 10, 13, 15, 19, 24, 25, 31, 38, 21, 37, 41, 16]
def ds7_97 : List ℕ := [1, 8, 3, 4, 5, 6, 7, 9, 11, 13, 14, 15, 17, 21, 23, 24, 10, 12, 16, 18, 19, 20, 22, 2]
def ds7_103 : List ℕ := [4, 11, 1, 3, 8, 9, 13, 16, 18, 19, 21, 23, 2, 6, 10, 14, 15, 17, 20, 22, 24, 25, 5, 12, 7]
def ds7_107 : List ℕ := [14, 21, 1, 2, 3, 4, 6, 9, 10, 11, 13, 15, 19, 20, 22, 5, 7, 8, 16, 17, 24, 25, 26, 12, 23, 18]
def ds7_113 : List ℕ := [16, 5, 7, 9, 11, 12, 18, 19, 20, 24, 28, 2, 3, 6, 8, 10, 13, 15, 17, 21, 22, 25, 26, 1, 14, 23, 27, 4]
def ds7_127 : List ℕ := [5, 26, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 23, 24, 25, 29, 30, 1, 2, 3, 15, 21, 28, 4, 31, 27]
def ds7_131 : List ℕ := [1, 19, 23, 32, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 25, 26, 27, 28, 29, 30, 31, 3, 5, 6, 7, 17, 2, 24, 22]
def ds7_137 : List ℕ := [11, 26, 3, 4, 5, 6, 7, 8, 13, 16, 18, 21, 25, 27, 28, 30, 31, 32, 2, 12, 14, 15, 17, 19, 20, 22, 23, 24, 29, 33, 34, 1, 9, 10]
def ds7_139 : List ℕ := [9, 14, 22, 1, 2, 4, 7, 10, 11, 12, 15, 19, 20, 24, 27, 28, 29, 30, 32, 3, 5, 6, 13, 16, 18, 21, 23, 26, 31, 33, 34, 17, 25, 8]
def ds7_149 : List ℕ := [6, 5, 7, 14, 17, 21, 29, 30, 2, 3, 4, 8, 9, 10, 11, 15, 16, 18, 19, 20, 22, 28, 31, 32, 33, 34, 36, 37, 23, 24, 25, 27, 35, 12, 13, 26, 1]
def ds7_151 : List ℕ := [34, 6, 9, 20, 22, 23, 26, 31, 37, 1, 2, 4, 5, 7, 8, 10, 13, 14, 15, 17, 18, 19, 21, 25, 29, 30, 32, 33, 36, 3, 11, 16, 27, 12, 24, 28, 35]
def ds7_157 : List ℕ := [30, 33, 1, 4, 9, 12, 13, 15, 23, 27, 28, 29, 31, 2, 5, 6, 8, 10, 11, 16, 19, 20, 21, 22, 24, 25, 26, 36, 37, 38, 39, 7, 14, 17, 18, 34, 32, 35, 3]
def ds7_163 : List ℕ := [1, 9, 12, 22, 31, 33, 3, 4, 6, 7, 8, 11, 13, 14, 16, 17, 18, 19, 20, 24, 26, 27, 29, 30, 32, 36, 37, 39, 40, 2, 15, 21, 23, 25, 34, 35, 5, 28, 38, 10]
def ds7_167 : List ℕ := [4, 25, 35, 1, 2, 7, 10, 11, 13, 16, 17, 20, 22, 23, 24, 26, 27, 29, 32, 34, 41, 3, 5, 8, 9, 14, 15, 18, 19, 21, 28, 30, 33, 36, 40, 6, 12, 37, 38, 39, 31]
def ds7_173 : List ℕ := [9, 3, 8, 20, 28, 4, 5, 7, 10, 12, 15, 16, 17, 18, 19, 21, 24, 30, 34, 35, 36, 37, 38, 39, 42, 43, 2, 6, 11, 13, 14, 22, 23, 25, 29, 31, 33, 41, 26, 27, 32, 40, 1]
def ds7_179 : List ℕ := [31, 42, 43, 2, 3, 7, 9, 10, 18, 21, 24, 26, 27, 28, 30, 36, 37, 40, 41, 1, 4, 5, 8, 11, 12, 13, 14, 15, 16, 17, 20, 22, 23, 29, 32, 34, 35, 38, 44, 39, 19, 25, 33, 6]
def ds7_181 : List ℕ := [1, 15, 33, 3, 5, 7, 10, 13, 14, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 35, 38, 44, 2, 6, 9, 11, 12, 16, 17, 21, 31, 32, 34, 36, 39, 40, 41, 42, 43, 8, 45, 4, 25, 37, 29]
def ds7_191 : List ℕ := [15, 38, 3, 12, 25, 33, 34, 2, 4, 6, 7, 8, 9, 10, 14, 16, 17, 18, 19, 20, 28, 29, 30, 31, 35, 39, 40, 41, 44, 1, 5, 11, 13, 23, 24, 26, 27, 32, 42, 43, 45, 46, 21, 36, 37, 47, 22]
def ds7_193 : List ℕ := [8, 46, 11, 15, 18, 21, 25, 30, 47, 48, 2, 6, 9, 13, 16, 19, 20, 22, 23, 28, 29, 31, 32, 35, 38, 40, 41, 42, 44, 45, 3, 4, 5, 7, 12, 14, 17, 27, 33, 34, 37, 39, 43, 1, 24, 26, 36, 10]
def ds7_197 : List ℕ := [14, 36, 18, 19, 20, 23, 31, 32, 39, 40, 46, 49, 3, 4, 5, 8, 9, 21, 24, 25, 26, 27, 29, 30, 33, 34, 35, 37, 38, 42, 43, 45, 47, 48, 2, 7, 10, 11, 16, 17, 22, 28, 41, 44, 1, 6, 12, 15, 13]
def ds7_199 : List ℕ := [5, 8, 14, 17, 18, 29, 30, 46, 2, 4, 6, 7, 15, 20, 21, 28, 31, 33, 34, 36, 37, 40, 47, 49, 9, 10, 11, 19, 22, 23, 24, 25, 26, 27, 35, 38, 39, 41, 42, 44, 48, 1, 12, 32, 43, 45, 3, 16, 13]
def ds7_211 : List ℕ := [16, 4, 35, 2, 3, 6, 9, 10, 11, 12, 13, 21, 29, 31, 32, 34, 37, 39, 45, 48, 51, 52, 1, 5, 8, 15, 17, 18, 20, 22, 24, 25, 26, 27, 28, 30, 36, 38, 40, 41, 43, 44, 47, 49, 50, 7, 14, 33, 46, 23, 42, 19]
def ds7_223 : List ℕ := [21, 3, 9, 39, 44, 2, 5, 13, 16, 17, 20, 24, 31, 35, 37, 42, 43, 53, 54, 6, 10, 12, 15, 22, 23, 25, 27, 28, 29, 30, 32, 33, 34, 36, 38, 40, 46, 47, 48, 49, 50, 51, 55, 1, 4, 7, 11, 14, 19, 41, 45, 52, 8, 26, 18]
def ds7_227 : List ℕ := [24, 19, 22, 14, 26, 28, 34, 36, 39, 41, 51, 1, 2, 3, 5, 6, 10, 11, 13, 18, 20, 21, 23, 25, 27, 29, 32, 33, 35, 37, 40, 44, 48, 49, 52, 54, 55, 56, 8, 9, 12, 16, 17, 30, 31, 42, 43, 45, 46, 47, 50, 4, 7, 15, 53, 38]
def ds7_229 : List ℕ := [23, 13, 57, 12, 14, 20, 21, 22, 25, 41, 46, 52, 55, 1, 3, 4, 6, 7, 8, 10, 11, 15, 16, 17, 24, 29, 31, 33, 34, 35, 38, 39, 40, 42, 43, 44, 47, 48, 51, 53, 2, 5, 9, 18, 19, 26, 27, 28, 30, 36, 49, 54, 56, 50, 32, 37, 45]
def ds8_109 : List ℕ := [5, 6, 9, 13, 18, 20, 2, 3, 4, 7, 8, 10, 12, 16, 17, 19, 21, 22, 23, 24, 27, 1, 11, 14, 25, 26, 15]
def ds8_113 : List ℕ := [7, 10, 12, 14, 16, 19, 20, 1, 2, 3, 5, 6, 8, 9, 11, 13, 15, 17, 18, 21, 24, 25, 28, 22, 23, 26, 27, 4]
def ds8_127 : List ℕ := [1, 9, 19, 6, 8, 10, 12, 14, 15, 17, 22, 24, 25, 26, 28, 30, 31, 2, 3, 4, 7, 11, 13, 16, 20, 21, 27, 29, 5, 23, 18]
def ds8_131 : List ℕ := [1, 8, 10, 17, 32, 4, 5, 7, 11, 12, 13, 14, 15, 19, 23, 26, 28, 29, 30, 6, 9, 16, 18, 20, 21, 25, 27, 31, 2, 3, 24, 22]
def ds8_137 : List ℕ := [30, 2, 3, 6, 7, 8, 11, 12, 13, 22, 26, 28, 29, 32, 34, 4, 5, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 27, 31, 33, 1, 9, 10]
def ds8_139 : List ℕ := [15, 1, 3, 4, 6, 9, 11, 14, 16, 17, 18, 20, 22, 24, 26, 31, 8, 10, 12, 13, 19, 21, 23, 25, 27, 28, 29, 30, 32, 33, 34, 2, 7, 5]
def ds8_149 : List ℕ := [3, 4, 6, 7, 9, 10, 14, 19, 24, 25, 26, 27, 37, 2, 5, 8, 11, 15, 16, 17, 18, 20, 21, 22, 23, 28, 29, 30, 31, 32, 33, 35, 36, 34, 12, 13, 1]
def ds8_151 : List ℕ := [3, 15, 2, 5, 9, 13, 17, 18, 19, 23, 24, 31, 33, 34, 1, 4, 7, 8, 10, 11, 12, 21, 22, 25, 26, 27, 28, 29, 30, 32, 35, 37, 6, 14, 16, 36, 20]
def ds8_157 : List ℕ := [1, 10, 12, 19, 21, 24, 27, 28, 35, 39, 2, 3, 5, 6, 7, 8, 11, 13, 14, 15, 17, 20, 22, 23, 29, 30, 31, 33, 36, 37, 38, 4, 16, 18, 26, 32, 25, 34, 9]
def ds8_163 : List ℕ := [2, 3, 12, 32, 36, 6, 10, 11, 14, 15, 16, 19, 20, 21, 23, 24, 25, 28, 29, 30, 31, 34, 35, 39, 40, 7, 8, 9, 13, 17, 18, 22, 26, 27, 33, 37, 38, 1, 5, 4]
def ds8_167 : List ℕ := [5, 21, 22, 32, 35, 37, 1, 4, 6, 7, 9, 10, 13, 15, 17, 18, 19, 23, 24, 25, 26, 27, 30, 33, 34, 36, 38, 39, 2, 3, 8, 12, 14, 16, 20, 28, 31, 41, 11, 29, 40]
def ds8_173 : List ℕ := [1, 20, 29, 2, 6, 8, 9, 10, 11, 13, 15, 16, 18, 25, 26, 28, 30, 31, 32, 33, 34, 36, 39, 4, 5, 7, 12, 14, 17, 21, 23, 24, 27, 35, 37, 38, 40, 41, 42, 43, 3, 22, 19]
def ds8_179 : List ℕ := [3, 7, 8, 26, 4, 5, 9, 12, 13, 16, 20, 22, 23, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 2, 6, 10, 11, 14, 15, 17, 21, 24, 25, 27, 43, 44, 18, 19, 1]
def ds8_181 : List ℕ := [4, 15, 23, 31, 32, 33, 45, 2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 17, 24, 25, 26, 29, 30, 37, 39, 40, 41, 42, 44, 1, 9, 18, 20, 21, 22, 27, 28, 34, 36, 38, 43, 8, 16, 35, 19]
def ds8_191 : List ℕ := [4, 24, 38, 9, 12, 17, 25, 26, 30, 36, 45, 1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 27, 28, 32, 34, 35, 37, 42, 43, 44, 46, 47, 21, 23, 29, 31, 39, 40, 8, 41, 33]
def ds8_193 : List ℕ := [6, 8, 26, 5, 10, 17, 20, 22, 24, 31, 36, 44, 1, 2, 3, 4, 7, 11, 13, 14, 15, 18, 19, 21, 23, 25, 29, 30, 32, 33, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 9, 16, 27, 28, 35, 12, 46, 34]
def ds8_197 : List ℕ := [27, 33, 38, 2, 7, 8, 13, 15, 16, 26, 36, 37, 39, 42, 44, 47, 1, 3, 4, 5, 6, 12, 14, 17, 18, 19, 23, 24, 25, 28, 29, 30, 32, 34, 35, 40, 41, 43, 46, 48, 49, 9, 10, 21, 22, 45, 20, 31, 11]
def ds8_199 : List ℕ := [5, 18, 21, 39, 12, 15, 19, 22, 23, 25, 28, 29, 31, 32, 35, 47, 1, 2, 4, 6, 7, 8, 9, 11, 14, 17, 20, 24, 27, 30, 33, 34, 36, 37, 38, 40, 41, 44, 45, 46, 48, 49, 10, 26, 42, 43, 3, 16, 13]
def ds8_211 : List ℕ := [39, 9, 13, 23, 24, 32, 40, 2, 3, 5, 11, 12, 17, 18, 19, 20, 25, 26, 27, 29, 31, 33, 34, 35, 36, 37, 38, 41, 42, 46, 47, 48, 49, 51, 4, 7, 10, 15, 16, 28, 30, 43, 44, 45, 50, 52, 6, 8, 14, 1, 21, 22]
def ds8_223 : List ℕ := [36, 10, 17, 22, 39, 51, 1, 2, 3, 4, 6, 11, 15, 23, 27, 28, 30, 31, 35, 40, 41, 42, 43, 46, 48, 49, 50, 52, 54, 8, 9, 14, 16, 18, 19, 21, 24, 26, 29, 33, 34, 37, 38, 44, 45, 47, 53, 55, 13, 20, 25, 32, 5, 7, 12]
def ds8_227 : List ℕ := [37, 3, 16, 17, 23, 33, 34, 2, 7, 8, 9, 11, 14, 15, 21, 22, 24, 25, 26, 29, 30, 36, 41, 42, 43, 46, 47, 48, 49, 52, 55, 1, 4, 5, 12, 13, 18, 19, 20, 27, 28, 31, 32, 35, 38, 39, 45, 51, 53, 54, 56, 6, 44, 10, 40, 50]
def ds8_229 : List ℕ := [33, 8, 12, 23, 40, 43, 47, 2, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 19, 22, 26, 29, 30, 34, 35, 37, 38, 39, 46, 48, 49, 52, 53, 57, 1, 3, 5, 9, 20, 21, 24, 25, 28, 32, 41, 42, 44, 45, 50, 54, 55, 56, 36, 51, 4, 31, 27]
def ds8_233 : List ℕ := [2, 20, 30, 46, 5, 11, 12, 14, 17, 18, 19, 21, 26, 27, 33, 37, 38, 42, 43, 45, 47, 48, 49, 50, 51, 54, 55, 56, 58, 3, 4, 6, 8, 10, 13, 15, 16, 24, 28, 31, 34, 35, 36, 39, 40, 44, 53, 57, 1, 22, 25, 29, 41, 52, 7, 9, 23, 32]
def ds8_239 : List ℕ := [43, 45, 54, 58, 6, 7, 11, 21, 25, 26, 39, 41, 42, 46, 47, 49, 57, 1, 2, 3, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 23, 24, 27, 28, 29, 32, 37, 38, 40, 44, 50, 51, 55, 56, 59, 4, 5, 22, 30, 33, 34, 35, 36, 48, 52, 53, 13, 31, 18]
def ds8_241 : List ℕ := [23, 27, 30, 17, 22, 26, 28, 29, 33, 36, 37, 40, 42, 43, 44, 51, 53, 55, 60, 1, 2, 3, 4, 5, 8, 10, 11, 12, 15, 18, 19, 21, 24, 31, 32, 35, 38, 39, 41, 46, 47, 48, 49, 52, 54, 57, 58, 59, 6, 7, 9, 13, 16, 20, 45, 25, 34, 14, 56, 50]
def ds8_251 : List ℕ := [2, 13, 45, 1, 17, 18, 32, 36, 47, 48, 51, 60, 62, 3, 5, 6, 7, 8, 9, 11, 12, 19, 20, 21, 22, 23, 26, 27, 28, 33, 34, 35, 37, 38, 40, 42, 43, 49, 50, 52, 56, 58, 59, 61, 4, 10, 24, 25, 29, 30, 41, 44, 46, 53, 54, 55, 57, 14, 39, 16, 31, 15]
def ds8_257 : List ℕ := [1, 6, 17, 48, 4, 7, 9, 10, 19, 22, 24, 28, 31, 33, 40, 45, 61, 64, 5, 8, 11, 12, 15, 18, 20, 21, 23, 25, 26, 27, 34, 36, 37, 38, 39, 42, 43, 44, 47, 50, 51, 53, 54, 55, 57, 58, 63, 2, 14, 29, 30, 32, 35, 41, 46, 49, 56, 59, 60, 62, 52, 3, 13, 16]
def ds8_263 : List ℕ := [30, 53, 62, 6, 7, 17, 19, 22, 32, 33, 35, 42, 1, 4, 5, 8, 9, 11, 12, 14, 15, 20, 21, 24, 31, 37, 39, 43, 44, 45, 49, 51, 54, 55, 57, 58, 59, 60, 63, 64, 65, 2, 3, 16, 25, 26, 27, 28, 29, 34, 38, 40, 41, 46, 47, 48, 50, 61, 10, 13, 18, 36, 52, 56, 23]
def ds8_269 : List ℕ := [21, 1, 8, 28, 34, 40, 59, 65, 3, 10, 16, 18, 19, 20, 23, 25, 26, 30, 32, 36, 38, 44, 45, 51, 52, 57, 58, 61, 62, 63, 66, 4, 5, 6, 9, 11, 12, 13, 15, 17, 22, 24, 27, 29, 31, 33, 35, 37, 39, 42, 43, 46, 47, 50, 53, 54, 56, 60, 64, 67, 14, 49, 55, 2, 41, 48, 7]
def ds8_271 : List ℕ := [57, 1, 7, 12, 17, 59, 60, 2, 3, 9, 13, 16, 21, 23, 25, 27, 29, 31, 33, 34, 35, 36, 39, 40, 41, 45, 46, 47, 49, 52, 53, 55, 64, 65, 67, 4, 5, 6, 8, 10, 14, 15, 20, 22, 24, 26, 28, 42, 43, 44, 48, 50, 51, 54, 58, 61, 62, 63, 66, 11, 30, 32, 38, 56, 18, 37, 19]
def ds8_281 : List ℕ := [24, 6, 14, 65, 66, 2, 3, 5, 11, 13, 18, 19, 23, 25, 26, 31, 32, 33, 37, 38, 39, 43, 44, 45, 46, 54, 58, 59, 64, 4, 9, 10, 12, 15, 17, 20, 21, 27, 28, 29, 30, 34, 35, 36, 40, 42, 47, 48, 50, 52, 53, 55, 56, 60, 61, 62, 68, 70, 7, 16, 22, 41, 51, 63, 67, 69, 1, 49, 57, 8]
def ds8_283 : List ℕ := [45, 1, 8, 11, 13, 14, 28, 4, 5, 10, 16, 19, 24, 26, 31, 35, 36, 39, 46, 47, 51, 52, 54, 58, 60, 61, 67, 68, 2, 3, 6, 9, 12, 17, 18, 20, 21, 25, 27, 29, 32, 33, 34, 38, 40, 41, 42, 43, 44, 48, 53, 56, 57, 59, 63, 65, 66, 69, 70, 23, 30, 37, 49, 50, 55, 62, 64, 7, 22, 15]
def ds9_97 : List ℕ := [19, 20, 22, 24, 1, 3, 5, 6, 8, 9, 11, 13, 15, 16, 17, 18, 21, 23, 4, 7, 10, 12, 14, 2]
def ds9_103 : List ℕ := [12, 2, 3, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 1, 4, 5, 6, 23, 10, 24, 14]
def ds9_107 : List ℕ := [5, 3, 4, 6, 7, 8, 10, 11, 12, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 2, 9, 13, 15, 16, 17, 1]
def ds9_109 : List ℕ := [17, 27, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 16, 18, 19, 20, 21, 22, 23, 26, 4, 11, 14, 24, 10, 25, 15]
def ds9_127 : List ℕ := [1, 3, 7, 9, 17, 19, 21, 22, 24, 26, 28, 31, 2, 4, 6, 8, 10, 11, 12, 13, 14, 15, 16, 20, 25, 27, 29, 30, 5, 23, 18]
def ds9_131 : List ℕ := [3, 4, 8, 13, 14, 15, 18, 22, 24, 27, 28, 29, 30, 31, 2, 5, 9, 10, 11, 12, 16, 17, 19, 20, 21, 23, 25, 26, 32, 6, 7, 1]
def ds9_137 : List ℕ := [2, 5, 8, 17, 18, 22, 23, 26, 27, 29, 30, 32, 3, 4, 6, 7, 11, 12, 13, 14, 15, 16, 24, 25, 28, 31, 33, 34, 19, 20, 21, 1, 9, 10]
def ds9_139 : List ℕ := [3, 5, 6, 14, 22, 23, 24, 26, 27, 28, 30, 31, 34, 2, 4, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 21, 29, 32, 1, 16, 33, 17, 25, 8]
def ds9_149 : List ℕ := [1, 3, 5, 8, 14, 19, 26, 35, 36, 4, 6, 7, 9, 10, 11, 13, 17, 18, 20, 22, 23, 24, 25, 28, 30, 32, 34, 37, 12, 15, 16, 21, 27, 29, 2, 33, 31]
def ds9_151 : List ℕ := [1, 3, 9, 14, 19, 21, 23, 25, 30, 31, 4, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 24, 26, 27, 29, 32, 34, 36, 5, 13, 20, 22, 28, 37, 2, 33, 35]
def ds9_157 : List ℕ := [8, 14, 23, 29, 33, 1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 20, 21, 27, 31, 32, 35, 36, 38, 39, 2, 22, 24, 25, 28, 30, 34, 37, 4, 19, 26, 15]
def ds9_163 : List ℕ := [2, 6, 10, 12, 13, 17, 33, 3, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 34, 36, 37, 40, 7, 8, 9, 11, 27, 28, 35, 38, 39, 1, 5, 4]
def ds9_167 : List ℕ := [1, 9, 31, 36, 39, 4, 7, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 26, 29, 33, 34, 35, 41, 2, 5, 6, 8, 18, 20, 24, 27, 28, 30, 32, 37, 38, 16, 40, 22, 25, 3]
def ds9_173 : List ℕ := [1, 8, 11, 12, 18, 42, 2, 3, 5, 6, 15, 17, 21, 24, 25, 26, 27, 30, 31, 33, 34, 35, 38, 39, 40, 4, 7, 10, 13, 14, 16, 19, 22, 23, 28, 32, 36, 37, 41, 43, 9, 20, 29]
def ds9_179 : List ℕ := [33, 39, 44, 4, 5, 7, 8, 10, 11, 14, 16, 17, 18, 20, 22, 30, 31, 32, 35, 38, 41, 42, 1, 2, 3, 9, 15, 21, 23, 24, 26, 27, 29, 34, 36, 40, 43, 12, 13, 28, 37, 19, 25, 6]
def ds9_181 : List ℕ := [3, 14, 31, 1, 5, 7, 9, 11, 12, 15, 20, 21, 23, 27, 28, 29, 32, 33, 37, 39, 41, 43, 44, 45, 6, 8, 10, 13, 16, 19, 22, 24, 25, 26, 30, 36, 40, 42, 2, 4, 18, 34, 35, 38, 17]
def ds9_191 : List ℕ := [1, 2, 42, 8, 9, 12, 15, 16, 19, 20, 26, 30, 32, 36, 37, 40, 43, 46, 3, 5, 6, 10, 11, 13, 18, 22, 24, 25, 29, 31, 33, 34, 35, 38, 41, 45, 47, 4, 7, 14, 17, 27, 28, 39, 21, 23, 44]
def ds9_193 : List ℕ := [24, 35, 38, 4, 6, 7, 8, 10, 15, 18, 19, 20, 21, 22, 26, 27, 36, 47, 48, 1, 2, 3, 5, 9, 13, 14, 17, 23, 25, 29, 30, 31, 32, 33, 37, 39, 41, 43, 44, 11, 16, 28, 40, 42, 45, 12, 46, 34]
def ds9_197 : List ℕ := [2, 6, 11, 7, 10, 14, 15, 16, 21, 23, 24, 29, 33, 34, 35, 36, 37, 38, 39, 41, 42, 3, 4, 5, 8, 9, 17, 19, 20, 22, 28, 30, 32, 40, 43, 44, 45, 46, 47, 48, 18, 25, 26, 27, 31, 49, 1, 12, 13]
def ds9_199 : List ℕ := [43, 5, 11, 18, 19, 21, 23, 24, 27, 31, 32, 39, 40, 1, 2, 4, 6, 9, 12, 14, 15, 17, 22, 25, 28, 29, 30, 34, 35, 36, 37, 38, 41, 45, 46, 47, 48, 49, 7, 8, 10, 20, 26, 33, 42, 44, 3, 16, 13]
def ds9_211 : List ℕ := [28, 4, 16, 18, 24, 25, 26, 27, 40, 43, 1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 20, 30, 31, 32, 33, 38, 39, 41, 45, 46, 47, 48, 49, 50, 51, 8, 17, 19, 21, 22, 23, 29, 34, 35, 36, 37, 52, 15, 2, 42, 44]
def ds9_223 : List ℕ := [2, 10, 13, 27, 31, 36, 39, 46, 51, 55, 8, 9, 14, 16, 17, 18, 20, 21, 22, 25, 28, 30, 32, 33, 34, 35, 37, 40, 43, 44, 49, 50, 52, 1, 3, 4, 6, 11, 15, 23, 26, 38, 41, 42, 45, 47, 48, 53, 54, 19, 24, 29, 5, 7, 12]
def ds9_227 : List ℕ := [3, 5, 12, 21, 22, 26, 30, 39, 40, 41, 43, 6, 7, 8, 13, 14, 16, 17, 18, 19, 20, 23, 25, 27, 28, 29, 31, 32, 36, 37, 38, 47, 49, 50, 54, 55, 4, 9, 10, 11, 15, 24, 33, 34, 35, 42, 48, 51, 53, 56, 2, 44, 52, 45, 46, 1]
def ds9_229 : List ℕ := [1, 4, 7, 9, 15, 17, 22, 25, 37, 45, 47, 5, 12, 16, 19, 20, 23, 24, 26, 27, 28, 29, 31, 34, 35, 36, 38, 39, 41, 42, 48, 49, 50, 51, 53, 55, 56, 2, 8, 10, 11, 13, 14, 18, 21, 30, 32, 33, 44, 52, 54, 57, 6, 40, 43, 46, 3]
def ds9_233 : List ℕ := [7, 18, 24, 26, 47, 3, 4, 5, 12, 14, 15, 20, 22, 27, 28, 30, 31, 32, 35, 36, 37, 38, 40, 41, 43, 46, 48, 49, 51, 56, 57, 1, 2, 6, 9, 10, 11, 13, 17, 19, 21, 23, 25, 33, 34, 39, 44, 50, 52, 54, 58, 16, 29, 42, 55, 45, 53, 8]
def ds9_239 : List ℕ := [3, 12, 39, 45, 51, 2, 4, 5, 8, 10, 13, 14, 16, 17, 18, 19, 21, 22, 25, 27, 31, 32, 33, 34, 40, 42, 43, 44, 46, 48, 49, 50, 52, 55, 57, 58, 1, 7, 11, 20, 23, 28, 29, 35, 36, 37, 38, 41, 47, 53, 54, 56, 59, 24, 26, 30, 6, 9, 15]
def ds9_241 : List ℕ := [4, 6, 28, 30, 32, 1, 5, 9, 11, 12, 13, 14, 15, 16, 21, 23, 24, 25, 29, 31, 33, 34, 35, 37, 43, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 59, 3, 7, 19, 22, 26, 27, 36, 38, 39, 40, 41, 42, 44, 52, 58, 60, 17, 18, 20, 2, 8, 10]
def ds9_251 : List ℕ := [2, 12, 24, 30, 35, 3, 7, 8, 13, 16, 17, 21, 23, 25, 31, 32, 34, 38, 41, 42, 44, 50, 52, 53, 54, 57, 58, 61, 1, 5, 9, 11, 15, 18, 19, 22, 26, 27, 28, 29, 33, 36, 39, 40, 43, 45, 46, 47, 48, 49, 51, 55, 56, 59, 60, 62, 14, 20, 37, 4, 6, 10]
def ds9_257 : List ℕ := [6, 10, 45, 48, 53, 1, 2, 4, 9, 11, 14, 17, 18, 19, 25, 26, 33, 41, 56, 5, 7, 12, 21, 22, 23, 24, 27, 28, 30, 31, 34, 36, 37, 38, 39, 40, 42, 43, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 61, 63, 64, 8, 15, 20, 29, 32, 35, 44, 46, 47, 62, 3, 13, 16]
def ds9_263 : List ℕ := [4, 6, 19, 41, 62, 2, 3, 7, 14, 16, 22, 24, 26, 30, 31, 33, 40, 42, 53, 54, 58, 63, 1, 5, 8, 9, 12, 13, 15, 17, 18, 20, 21, 25, 27, 32, 34, 35, 36, 37, 39, 43, 44, 45, 47, 48, 49, 50, 51, 55, 57, 59, 60, 64, 65, 10, 11, 28, 29, 38, 46, 61, 52, 56, 23]
def ds9_269 : List ℕ := [11, 45, 52, 1, 4, 8, 15, 21, 35, 38, 40, 42, 54, 57, 62, 64, 2, 3, 5, 6, 9, 10, 12, 13, 16, 17, 18, 23, 24, 25, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 43, 44, 46, 47, 50, 51, 53, 58, 59, 60, 61, 63, 65, 67, 19, 20, 22, 26, 49, 56, 66, 14, 27, 55, 41, 48, 7]
def ds9_271 : List ℕ := [18, 27, 35, 12, 22, 36, 38, 39, 44, 50, 51, 52, 54, 55, 56, 60, 65, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 19, 20, 21, 23, 24, 28, 29, 31, 33, 37, 40, 41, 45, 46, 47, 48, 49, 53, 57, 58, 59, 61, 63, 64, 66, 67, 15, 16, 30, 32, 42, 62, 25, 34, 43, 9, 26, 17]
def ds9_277 : List ℕ := [10, 38, 47, 4, 13, 21, 22, 23, 24, 27, 28, 64, 3, 6, 11, 12, 15, 16, 19, 25, 29, 30, 33, 35, 36, 39, 40, 42, 43, 44, 45, 46, 52, 53, 55, 56, 57, 58, 59, 60, 62, 65, 66, 67, 69, 1, 2, 5, 7, 8, 14, 17, 20, 26, 31, 34, 37, 48, 49, 51, 54, 61, 63, 18, 32, 68, 41, 50, 9]
def ds9_281 : List ℕ := [6, 46, 50, 11, 13, 14, 16, 17, 22, 41, 47, 66, 1, 8, 9, 12, 15, 18, 20, 21, 23, 24, 26, 28, 29, 32, 37, 38, 40, 42, 43, 44, 45, 48, 51, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 69, 70, 2, 4, 5, 7, 10, 19, 25, 27, 30, 31, 34, 35, 54, 56, 68, 33, 36, 39, 3, 49, 52]
def ds9_283 : List ℕ := [14, 29, 65, 2, 6, 9, 13, 21, 28, 32, 35, 44, 45, 52, 66, 69, 1, 3, 4, 8, 10, 11, 16, 18, 25, 26, 27, 33, 36, 39, 41, 42, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 63, 64, 70, 5, 12, 17, 19, 20, 24, 31, 34, 38, 40, 43, 46, 55, 61, 62, 67, 68, 23, 30, 37, 7, 22, 15]
def ds9_293 : List ℕ := [21, 22, 28, 3, 5, 8, 29, 35, 46, 56, 65, 66, 67, 4, 6, 12, 15, 17, 18, 19, 20, 23, 30, 31, 32, 33, 34, 36, 39, 40, 41, 42, 45, 47, 55, 58, 63, 64, 68, 69, 72, 73, 7, 14, 16, 24, 25, 26, 27, 37, 38, 43, 44, 48, 51, 52, 53, 54, 57, 59, 61, 62, 70, 71, 2, 9, 13, 49, 50, 60, 10, 11, 1]
def ds9_307 : List ℕ := [29, 9, 13, 25, 32, 36, 37, 58, 62, 63, 74, 75, 3, 6, 10, 11, 15, 16, 17, 20, 22, 27, 28, 34, 35, 40, 44, 48, 51, 52, 55, 56, 57, 60, 68, 70, 73, 76, 1, 2, 4, 5, 7, 8, 14, 18, 23, 26, 30, 38, 39, 41, 42, 43, 46, 47, 49, 50, 53, 59, 61, 64, 65, 66, 67, 71, 72, 19, 21, 24, 31, 54, 69, 33, 45, 12]
def ds9_311 : List ℕ := [63, 4, 18, 57, 66, 70, 1, 6, 8, 10, 15, 16, 24, 30, 31, 37, 40, 42, 43, 45, 52, 54, 59, 64, 65, 68, 69, 72, 76, 77, 3, 5, 11, 12, 14, 17, 19, 20, 21, 23, 25, 26, 28, 29, 32, 33, 34, 36, 38, 39, 41, 46, 47, 48, 49, 50, 51, 55, 56, 60, 61, 62, 67, 71, 74, 2, 7, 27, 58, 73, 35, 44, 53, 75, 9, 13, 22]
def ds9_313 : List ℕ := [61, 32, 54, 66, 74, 1, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 18, 24, 26, 27, 29, 31, 33, 35, 36, 40, 42, 43, 45, 46, 52, 57, 73, 76, 77, 2, 5, 9, 12, 17, 19, 20, 21, 23, 25, 30, 39, 41, 48, 49, 51, 55, 56, 58, 59, 62, 63, 64, 65, 67, 68, 70, 71, 75, 34, 37, 47, 53, 69, 72, 78, 28, 44, 50, 60, 16, 38, 22]
def ds9_317 : List ℕ := [72, 3, 5, 23, 24, 70, 4, 7, 13, 14, 15, 17, 19, 22, 25, 27, 28, 29, 31, 32, 36, 37, 38, 41, 46, 48, 49, 50, 54, 56, 57, 62, 66, 71, 76, 6, 8, 11, 12, 16, 18, 20, 21, 26, 30, 33, 35, 39, 42, 43, 44, 45, 47, 52, 53, 55, 58, 59, 60, 61, 63, 64, 73, 74, 75, 77, 78, 9, 10, 34, 40, 51, 65, 79, 2, 69, 67, 68, 1]
def ds9_337 : List ℕ := [24, 37, 50, 52, 60, 1, 3, 4, 6, 9, 14, 20, 22, 29, 32, 39, 40, 41, 44, 49, 84, 5, 7, 11, 12, 13, 15, 17, 18, 21, 23, 25, 27, 30, 31, 33, 35, 36, 38, 43, 46, 47, 48, 51, 54, 55, 56, 57, 58, 59, 63, 65, 66, 67, 68, 69, 70, 74, 75, 76, 77, 82, 83, 19, 28, 45, 53, 61, 62, 64, 71, 72, 73, 78, 79, 81, 2, 10, 16, 42, 80, 26, 34, 8]
def ds9_347 : List ℕ := [22, 36, 63, 71, 82, 1, 2, 14, 32, 42, 54, 56, 79, 86, 4, 5, 6, 7, 9, 12, 13, 15, 16, 18, 21, 23, 25, 26, 28, 29, 30, 37, 39, 40, 41, 43, 45, 46, 47, 48, 49, 53, 57, 59, 60, 61, 62, 65, 66, 67, 69, 73, 74, 76, 80, 81, 83, 8, 10, 17, 19, 20, 24, 27, 31, 35, 38, 44, 51, 64, 68, 70, 72, 75, 78, 3, 11, 34, 50, 52, 58, 77, 84, 33, 55, 85]
def ds9_349 : List ℕ := [20, 33, 39, 49, 81, 1, 5, 9, 11, 12, 18, 22, 25, 41, 65, 79, 3, 4, 6, 7, 8, 15, 17, 19, 28, 32, 34, 35, 37, 38, 42, 45, 46, 47, 48, 50, 51, 52, 55, 58, 60, 62, 63, 64, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 83, 85, 86, 2, 21, 24, 27, 29, 31, 40, 53, 54, 56, 57, 59, 61, 66, 67, 70, 80, 82, 84, 87, 14, 16, 26, 30, 36, 43, 44, 10, 23, 13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- the smaller checks, in one theorem: it is elaborated next to the definitions below -/
theorem S2 :
  ((((((((chk 1 11 163 3 81 7 ds9_163 0 1 = true) ∧
  ((chk 1 11 167 10 83 7 ds9_167 1 1 = true) ∧
  (chk 1 11 229 7 114 7 ds9_229 1 1 = true))) ∧
  (((chk 1 11 191 19 95 7 ds9_191 1 1 = true) ∧
  (chk 1 11 167 10 83 7 ds9_167 2 7 = true)) ∧
  ((chk 1 11 307 14 153 7 ds9_307 7 13 = true) ∧
  (chk 131 1250 179 2 89 6 ds8_179 0 13 = true)))) ∧
  ((((chk 131 1250 271 6 135 6 ds8_271 1 2 = true) ∧
  (chk 131 1250 263 19 131 6 ds8_263 3 62 = true)) ∧
  ((chk 131 1250 269 7 134 6 ds8_269 4 10 = true) ∧
  (chk 1 11 293 2 146 7 ds9_293 6 11 = true))) ∧
  (((chk 1 11 257 7 128 7 ds9_257 4 4 = true) ∧
  (chk 1 11 191 19 95 7 ds9_191 2 5 = true)) ∧
  ((chk 131 1250 241 13 120 6 ds8_241 3 12 = true) ∧
  (chk 131 1250 251 6 125 6 ds8_251 0 1 = true))))) ∧
  (((((chk 1 11 317 2 158 7 ds9_317 7 8 = true) ∧
  (chk 1 11 313 21 156 7 ds9_313 4 1 = true)) ∧
  ((chk 1 11 233 5 116 7 ds9_233 4 7 = true) ∧
  (chk 1 11 251 11 125 7 ds9_251 3 4 = true))) ∧
  (((chk 1 11 337 19 168 7 ds9_337 4 1 = true) ∧
  (chk 131 1250 157 18 78 6 ds8_157 0 5 = true)) ∧
  ((chk 131 1250 263 19 131 6 ds8_263 1 2 = true) ∧
  (chk 1 11 193 5 96 7 ds9_193 2 46 = true)))) ∧
  ((((chk 131 1250 281 11 140 6 ds8_281 4 8 = true) ∧
  (chk 131 1250 191 29 95 6 ds8_191 1 5 = true)) ∧
  ((chk 1 11 311 17 155 7 ds9_311 6 3 = true) ∧
  (chk 1 11 347 7 173 7 ds9_347 9 6 = true))) ∧
  (((chk 131 1250 239 19 119 6 ds8_239 0 1 = true) ∧
  (chk 1 11 199 34 99 7 ds9_199 3 46 = true)) ∧
  ((chk 1 11 263 19 131 7 ds9_263 3 3 = true) ∧
  (chk 1 11 349 7 174 7 ds9_349 6 2 = true)))))) ∧
  (((((chk 131 1250 199 34 99 6 ds8_199 0 4 = true) ∧
  ((chk 1 11 227 2 113 7 ds9_227 3 3 = true) ∧
  (chk 131 1250 241 13 120 6 ds8_241 1 2 = true))) ∧
  (((chk 131 1250 283 18 141 6 ds8_283 1 2 = true) ∧
  (chk 1 11 211 29 105 7 ds9_211 2 1 = true)) ∧
  ((chk 131 1250 167 5 83 6 ds8_167 0 41 = true) ∧
  (chk 1 11 151 15 75 7 ds9_151 0 1 = true)))) ∧
  ((((chk 1 11 347 7 173 7 ds9_347 7 2 = true) ∧
  (chk 1 11 349 7 174 7 ds9_349 4 1 = true)) ∧
  ((chk 1 11 317 2 158 7 ds9_317 5 2 = true) ∧
  (chk 1 11 337 19 168 7 ds9_337 8 5 = true))) ∧
  (((chk 1 11 283 18 141 7 ds9_283 2 1 = true) ∧
  (chk 1 11 257 7 128 7 ds9_257 2 1 = true)) ∧
  ((chk 1 11 283 18 141 7 ds9_283 4 2 = true) ∧
  (chk 1 11 313 21 156 7 ds9_313 6 2 = true))))) ∧
  (((((chk 1 11 211 29 105 7 ds9_211 3 3 = true) ∧
  (chk 1 11 293 2 146 7 ds9_293 4 2 = true)) ∧
  ((chk 131 1250 283 18 141 6 ds8_283 3 5 = true) ∧
  (chk 131 1250 239 19 119 6 ds8_239 2 3 = true))) ∧
  (((chk 131 1250 223 5 111 6 ds8_223 1 3 = true) ∧
  (chk 131 1250 163 3 81 6 ds8_163 0 2 = true)) ∧
  ((chk 131 1250 193 5 96 6 ds8_193 1 47 = true) ∧
  (chk 1 11 281 15 140 7 ds9_281 6 64 = true)))) ∧
  ((((chk 131 1250 271 6 135 6 ds8_271 3 4 = true) ∧
  (chk 1 11 313 21 156 7 ds9_313 8 5 = true)) ∧
  ((chk 1 11 103 12 51 7 ds9_103 0 25 = true) ∧
  (chk 1 11 337 19 168 7 ds9_337 6 2 = true))) ∧
  (((chk 1 11 271 15 135 7 ds9_271 6 61 = true) ∧
  (chk 1 11 229 7 114 7 ds9_229 3 54 = true)) ∧
  ((chk 131 1250 211 3 105 6 ds8_211 0 1 = true) ∧
  (chk 131 1250 257 7 128 6 ds8_257 1 3 = true))))))) ∧
  ((((((chk 131 1250 181 21 90 6 ds8_181 0 45 = true) ∧
  ((chk 1 11 181 23 90 7 ds9_181 2 43 = true) ∧
  (chk 1 11 193 5 96 7 ds9_193 1 1 = true))) ∧
  (((chk 1 11 127 7 63 7 ds9_127 0 2 = true) ∧
  (chk 131 1250 281 11 140 6 ds8_281 0 1 = true)) ∧
  ((chk 131 1250 233 10 116 6 ds8_233 1 2 = true) ∧
  (chk 1 11 349 7 174 7 ds9_349 8 3 = true)))) ∧
  ((((chk 131 1250 251 6 125 6 ds8_251 2 3 = true) ∧
  (chk 131 1250 269 7 134 6 ds8_269 2 2 = true)) ∧
  ((chk 1 11 263 19 131 7 ds9_263 2 1 = true) ∧
  (chk 1 11 311 17 155 7 ds9_311 9 68 = true))) ∧
  (((chk 1 11 239 14 119 7 ds9_239 2 2 = true) ∧
  (chk 1 11 269 7 134 7 ds9_269 4 2 = true)) ∧
  ((chk 131 1250 227 13 113 6 ds8_227 0 2 = true) ∧
  (chk 1 11 277 5 138 7 ds9_277 3 1 = true))))) ∧
  (((((chk 1 11 197 3 98 7 ds9_197 1 2 = true) ∧
  (chk 131 1250 241 13 120 6 ds8_241 0 1 = true)) ∧
  ((chk 131 1250 271 6 135 6 ds8_271 0 1 = true) ∧
  (chk 1 11 173 8 86 7 ds9_173 1 2 = true))) ∧
  (((chk 1 11 149 10 74 7 ds9_149 1 36 = true) ∧
  (chk 131 1250 173 7 86 6 ds8_173 1 42 = true)) ∧
  ((chk 1 11 307 14 153 7 ds9_307 3 1 = true) ∧
  (chk 1 11 311 17 155 7 ds9_311 4 1 = true)))) ∧
  ((((chk 1 11 283 18 141 7 ds9_283 6 64 = true) ∧
  (chk 1 11 239 14 119 7 ds9_239 4 55 = true)) ∧
  ((chk 1 11 277 5 138 7 ds9_277 5 2 = true) ∧
  (chk 131 1250 211 3 105 6 ds8_211 1 2 = true))) ∧
  (((chk 131 1250 233 10 116 6 ds8_233 3 55 = true) ∧
  (chk 1 11 223 5 111 7 ds9_223 3 2 = true)) ∧
  ((chk 1 11 281 15 140 7 ds9_281 4 2 = true) ∧
  (chk 131 1250 229 23 114 6 ds8_229 0 2 = true)))))) ∧
  (((((chk 131 1250 197 5 98 6 ds8_197 0 2 = true) ∧
  ((chk 1 11 317 2 158 7 ds9_317 3 1 = true) ∧
  (chk 1 11 311 17 155 7 ds9_311 5 1 = true))) ∧
  (((chk 131 1250 233 10 116 6 ds8_233 0 1 = true) ∧
  (chk 1 11 241 31 120 7 ds9_241 4 56 = true)) ∧
  ((chk 1 11 179 11 89 7 ds9_179 2 42 = true) ∧
  (chk 1 11 241 31 120 7 ds9_241 2 2 = true)))) ∧
  ((((chk 131 1250 283 18 141 6 ds8_283 0 1 = true) ∧
  (chk 1 11 233 5 116 7 ds9_233 3 1 = true)) ∧
  ((chk 1 11 223 5 111 7 ds9_223 2 1 = true) ∧
  (chk 1 11 293 2 146 7 ds9_293 3 1 = true))) ∧
  (((chk 131 1250 281 11 140 6 ds8_281 2 2 = true) ∧
  (chk 1 11 307 14 153 7 ds9_307 5 2 = true)) ∧
  ((chk 1 11 131 2 65 7 ds9_131 0 32 = true) ∧
  (chk 131 1250 227 13 113 6 ds8_227 2 54 = true))))) ∧
  (((((chk 131 1250 191 29 95 6 ds8_191 0 1 = true) ∧
  (chk 131 1250 263 19 131 6 ds8_263 0 1 = true)) ∧
  ((chk 1 11 271 15 135 7 ds9_271 4 2 = true) ∧
  (chk 131 1250 137 3 68 6 ds8_137 0 34 = true))) ∧
  (((chk 1 11 139 12 69 7 ds9_139 1 33 = true) ∧
  (chk 1 11 227 2 113 7 ds9_227 2 1 = true)) ∧
  ((chk 1 11 281 15 140 7 ds9_281 3 1 = true) ∧
  (chk 1 11 163 3 81 7 ds9_163 1 39 = true)))) ∧
  ((((chk 131 1250 223 5 111 6 ds8_223 0 1 = true) ∧
  (chk 1 11 277 5 138 7 ds9_277 7 62 = true)) ∧
  ((chk 1 11 349 7 174 7 ds9_349 11 76 = true) ∧
  (chk 1 11 229 7 114 7 ds9_229 2 1 = true))) ∧
  (((chk 131 1250 149 2 74 6 ds8_149 0 37 = true) ∧
  (chk 1 11 337 19 168 7 ds9_337 5 1 = true)) ∧
  ((chk 1 11 307 14 153 7 ds9_307 4 1 = true) ∧
  (chk 1 11 137 3 68 7 ds9_137 1 33 = true)))))))) ∧
  (((((((chk 1 11 199 34 99 7 ds9_199 2 1 = true) ∧
  ((chk 131 1250 173 7 86 6 ds8_173 0 1 = true) ∧
  (chk 1 11 317 2 158 7 ds9_317 4 1 = true))) ∧
  (((chk 131 1250 239 19 119 6 ds8_239 1 1 = true) ∧
  (chk 1 11 251 11 125 7 ds9_251 2 1 = true)) ∧
  ((chk 1 11 269 7 134 7 ds9_269 6 61 = true) ∧
  (chk 1 11 269 7 134 7 ds9_269 3 1 = true)))) ∧
  ((((chk 131 1250 193 5 96 6 ds8_193 0 1 = true) ∧
  (chk 1 11 257 7 128 7 ds9_257 3 1 = true)) ∧
  ((chk 1 11 347 7 173 7 ds9_347 5 1 = true) ∧
  (chk 1 11 151 15 75 7 ds9_151 1 36 = true))) ∧
  (((chk 131 1250 257 7 128 6 ds8_257 0 1 = true) ∧
  (chk 1 11 271 15 135 7 ds9_271 3 1 = true)) ∧
  ((chk 131 1250 229 23 114 6 ds8_229 2 55 = true) ∧
  (chk 1 11 157 5 78 7 ds9_157 2 37 = true))))) ∧
  (((((chk 131 1250 151 12 75 6 ds8_151 0 37 = true) ∧
  (chk 131 1250 269 7 134 6 ds8_269 1 1 = true)) ∧
  ((chk 1 11 349 7 174 7 ds9_349 5 1 = true) ∧
  (chk 131 1250 139 18 69 6 ds8_139 0 34 = true))) ∧
  (((chk 131 1250 211 3 105 6 ds8_211 3 49 = true) ∧
  (chk 131 1250 127 7 63 6 ds8_127 0 31 = true)) ∧
  ((chk 131 1250 251 6 125 6 ds8_251 1 1 = true) ∧
  (chk 131 1250 257 7 128 6 ds8_257 4 60 = true)))) ∧
  ((((chk 131 1250 251 6 125 6 ds8_251 5 57 = true) ∧
  (chk 1 11 283 18 141 7 ds9_283 3 1 = true)) ∧
  ((chk 1 11 277 5 138 7 ds9_277 4 1 = true) ∧
  (chk 1 11 107 2 53 7 ds9_107 0 26 = true))) ∧
  (((chk 1 11 313 21 156 7 ds9_313 5 1 = true) ∧
  (chk 131 1250 281 11 140 6 ds8_281 1 1 = true)) ∧
  ((chk 1 11 263 19 131 7 ds9_263 6 59 = true) ∧
  (chk 1 11 157 5 78 7 ds9_157 1 1 = true)))))) ∧
  (((((chk 1 11 109 14 54 7 ds9_109 0 27 = true) ∧
  ((chk 1 11 223 5 111 7 ds9_223 5 50 = true) ∧
  (chk 121 1000 227 8 113 5 ds7_227 0 56 = true))) ∧
  (((chk 131 1250 197 5 98 6 ds8_197 2 47 = true) ∧
  (chk 131 1250 271 6 135 6 ds8_271 7 60 = true)) ∧
  ((chk 1 11 347 7 173 7 ds9_347 6 1 = true) ∧
  (chk 131 1250 239 19 119 6 ds8_239 5 54 = true)))) ∧
  ((((chk 121 1000 229 28 114 5 ds7_229 0 57 = true) ∧
  (chk 131 1250 131 8 65 6 ds8_131 0 32 = true)) ∧
  ((chk 121 1000 199 34 99 5 ds7_199 0 49 = true) ∧
  (chk 1 11 97 7 48 7 ds9_97 0 24 = true))) ∧
  (((chk 1 11 337 19 168 7 ds9_337 13 71 = true) ∧
  (chk 121 1000 191 21 95 5 ds7_191 0 47 = true)) ∧
  ((chk 121 1000 211 17 105 5 ds7_211 0 52 = true) ∧
  (chk 131 1250 223 5 111 6 ds8_223 4 51 = true))))) ∧
  (((((chk 121 1000 193 10 96 5 ds7_193 0 48 = true) ∧
  (chk 131 1250 283 18 141 6 ds8_283 8 62 = true)) ∧
  ((chk 121 1000 223 10 111 5 ds7_223 0 55 = true) ∧
  (chk 131 1250 109 10 54 6 ds8_109 0 27 = true))) ∧
  (((chk 1 11 347 7 173 7 ds9_347 15 71 = true) ∧
  (chk 1 11 173 8 86 7 ds9_173 3 40 = true)) ∧
  ((chk 1 11 197 3 98 7 ds9_197 3 46 = true) ∧
  (chk 121 1000 167 15 83 5 ds7_167 0 41 = true)))) ∧
  ((((chk 121 1000 197 3 98 5 ds7_197 0 49 = true) ∧
  (chk 121 1000 149 2 74 5 ds7_149 0 37 = true)) ∧
  ((chk 1 11 313 21 156 7 ds9_313 13 65 = true) ∧
  (chk 131 1250 163 3 81 6 ds8_163 2 38 = true))) ∧
  (((chk 1 11 257 7 128 7 ds9_257 8 56 = true) ∧
  (chk 1 11 227 2 113 7 ds9_227 6 50 = true)) ∧
  ((chk 121 1000 179 11 89 5 ds7_179 0 44 = true) ∧
  (chk 121 1000 151 14 75 5 ds7_151 0 37 = true))))))) ∧
  ((((((chk 131 1250 113 10 56 6 ds8_113 0 28 = true) ∧
  ((chk 121 1000 181 24 90 5 ds7_181 0 45 = true) ∧
  (chk 1 11 251 11 125 7 ds9_251 7 55 = true))) ∧
  (((chk 1 11 211 29 105 7 ds9_211 6 46 = true) ∧
  (chk 121 1000 173 2 86 5 ds7_173 0 43 = true)) ∧
  ((chk 121 1000 163 7 81 5 ds7_163 0 40 = true) ∧
  (chk 121 1000 157 21 78 5 ds7_157 0 39 = true)))) ∧
  ((((chk 121 1000 127 14 63 5 ds7_127 0 31 = true) ∧
  (chk 121 1000 137 3 68 5 ds7_137 0 34 = true)) ∧
  ((chk 131 1250 199 34 99 6 ds8_199 4 45 = true) ∧
  (chk 1 11 317 2 158 7 ds9_317 15 64 = true))) ∧
  (((chk 1 11 127 7 63 7 ds9_127 2 29 = true) ∧
  (chk 131 1250 281 11 140 6 ds8_281 12 58 = true)) ∧
  ((chk 121 1000 139 12 69 5 ds7_139 0 34 = true) ∧
  (chk 121 1000 131 8 65 5 ds7_131 0 32 = true))))) ∧
  (((((chk 121 1000 113 10 56 5 ds7_113 0 28 = true) ∧
  (chk 121 1000 103 5 51 5 ds7_103 0 25 = true)) ∧
  ((chk 131 1250 191 29 95 6 ds8_191 6 41 = true) ∧
  (chk 121 1000 107 8 53 5 ds7_107 0 26 = true))) ∧
  (((chk 131 1250 269 7 134 6 ds8_269 14 53 = true) ∧
  (chk 121 1000 97 7 48 5 ds7_97 0 24 = true)) ∧
  ((chk 277 2000 167 15 83 4 ds6_167 0 41 = true) ∧
  (chk 1 11 191 19 95 7 ds9_191 7 40 = true)))) ∧
  ((((chk 1 11 233 5 116 7 ds9_233 11 47 = true) ∧
  (chk 277 2000 179 10 89 4 ds6_179 0 44 = true)) ∧
  ((chk 277 2000 163 18 81 4 ds6_163 0 40 = true) ∧
  (chk 1 11 293 2 146 7 ds9_293 17 56 = true))) ∧
  (((chk 277 2000 139 18 69 4 ds6_139 0 34 = true) ∧
  (chk 277 2000 173 8 86 4 ds6_173 0 43 = true)) ∧
  ((chk 277 2000 157 5 78 4 ds6_157 0 39 = true) ∧
  (chk 277 2000 149 3 74 4 ds6_149 0 37 = true)))))) ∧
  (((((chk 131 1250 157 18 78 6 ds8_157 5 34 = true) ∧
  ((chk 277 2000 151 7 75 4 ds6_151 0 37 = true) ∧
  (chk 277 2000 137 3 68 4 ds6_137 0 34 = true))) ∧
  (((chk 1 11 307 14 153 7 ds9_307 20 56 = true) ∧
  (chk 277 2000 127 6 63 4 ds6_127 0 31 = true)) ∧
  ((chk 131 1250 241 13 120 6 ds8_241 15 45 = true) ∧
  (chk 277 2000 113 12 56 4 ds6_113 0 28 = true)))) ∧
  ((((chk 277 2000 97 15 48 4 ds6_97 0 24 = true) ∧
  (chk 277 2000 107 5 53 4 ds6_107 0 26 = true)) ∧
  ((chk 277 2000 101 3 50 4 ds6_101 0 25 = true) ∧
  (chk 277 2000 79 3 39 4 ds6_79 0 19 = true))) ∧
  (((chk 1 11 167 10 83 7 ds9_167 9 32 = true) ∧
  (chk 277 2000 71 21 35 4 ds6_71 0 17 = true)) ∧
  ((chk 161 1000 103 20 51 3 ds5_103 0 25 = true) ∧
  (chk 161 1000 109 18 54 3 ds5_109 0 27 = true))))) ∧
  (((((chk 131 1250 179 2 89 6 ds8_179 13 31 = true) ∧
  (chk 161 1000 97 10 48 3 ds5_97 0 24 = true)) ∧
  ((chk 161 1000 83 14 41 3 ds5_83 0 20 = true) ∧
  (chk 161 1000 79 3 39 3 ds5_79 0 19 = true))) ∧
  (((chk 161 1000 73 5 36 3 ds5_73 0 18 = true) ∧
  (chk 161 1000 67 2 33 3 ds5_67 0 16 = true)) ∧
  ((chk 161 1000 61 2 30 3 ds5_61 0 15 = true) ∧
  (chk 161 1000 37 2 18 3 ds5_37 0 9 = true)))) ∧
  ((((chk 39 200 97 5 48 2 ds4_97 0 24 = true) ∧
  (chk 39 200 107 2 53 2 ds4_107 0 26 = true)) ∧
  ((chk 39 200 61 2 30 2 ds4_61 0 15 = true) ∧
  (chk 39 200 71 7 35 2 ds4_71 0 17 = true))) ∧
  (((chk 161 1000 31 11 15 3 ds5_31 0 7 = true) ∧
  (chk 39 200 41 6 20 2 ds4_41 0 10 = true)) ∧
  ((chk 6 25 37 2 18 1 ds3_37 0 9 = true) ∧
  (chk 6 25 29 2 14 1 ds3_29 0 7 = true))))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩,
  ⟨⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩,
  ⟨⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩,
  ⟨⟨(by decide +kernel),
  (by decide +kernel)⟩,
  ⟨(by decide +kernel),
  (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c8_269_0 : PLift (chk 131 1250 269 7 134 6 ds8_269 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_137_0 : PLift (chk 1 11 137 3 68 7 ds9_137 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_139_0 : PLift (chk 1 11 139 12 69 7 ds9_139 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_149_0 : PLift (chk 1 11 149 10 74 7 ds9_149 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_157_0 : PLift (chk 1 11 157 5 78 7 ds9_157 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_167_0 : PLift (chk 1 11 167 10 83 7 ds9_167 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_173_0 : PLift (chk 1 11 173 8 86 7 ds9_173 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_179_0 : PLift (chk 1 11 179 11 89 7 ds9_179 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_179_1 : PLift (chk 1 11 179 11 89 7 ds9_179 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_181_0 : PLift (chk 1 11 181 23 90 7 ds9_181 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_181_1 : PLift (chk 1 11 181 23 90 7 ds9_181 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_191_0 : PLift (chk 1 11 191 19 95 7 ds9_191 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_193_0 : PLift (chk 1 11 193 5 96 7 ds9_193 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_197_0 : PLift (chk 1 11 197 3 98 7 ds9_197 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_199_0 : PLift (chk 1 11 199 34 99 7 ds9_199 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_199_1 : PLift (chk 1 11 199 34 99 7 ds9_199 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_211_0 : PLift (chk 1 11 211 29 105 7 ds9_211 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_211_1 : PLift (chk 1 11 211 29 105 7 ds9_211 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_223_0 : PLift (chk 1 11 223 5 111 7 ds9_223 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_223_1 : PLift (chk 1 11 223 5 111 7 ds9_223 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_227_0 : PLift (chk 1 11 227 2 113 7 ds9_227 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_227_1 : PLift (chk 1 11 227 2 113 7 ds9_227 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_229_0 : PLift (chk 1 11 229 7 114 7 ds9_229 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_233_0 : PLift (chk 1 11 233 5 116 7 ds9_233 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_233_1 : PLift (chk 1 11 233 5 116 7 ds9_233 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_233_2 : PLift (chk 1 11 233 5 116 7 ds9_233 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_239_0 : PLift (chk 1 11 239 14 119 7 ds9_239 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_239_1 : PLift (chk 1 11 239 14 119 7 ds9_239 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_241_0 : PLift (chk 1 11 241 31 120 7 ds9_241 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_241_1 : PLift (chk 1 11 241 31 120 7 ds9_241 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_251_0 : PLift (chk 1 11 251 11 125 7 ds9_251 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_251_1 : PLift (chk 1 11 251 11 125 7 ds9_251 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_257_0 : PLift (chk 1 11 257 7 128 7 ds9_257 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_257_1 : PLift (chk 1 11 257 7 128 7 ds9_257 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_263_0 : PLift (chk 1 11 263 19 131 7 ds9_263 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_263_1 : PLift (chk 1 11 263 19 131 7 ds9_263 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_269_0 : PLift (chk 1 11 269 7 134 7 ds9_269 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_269_1 : PLift (chk 1 11 269 7 134 7 ds9_269 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_269_2 : PLift (chk 1 11 269 7 134 7 ds9_269 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_271_0 : PLift (chk 1 11 271 15 135 7 ds9_271 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_271_1 : PLift (chk 1 11 271 15 135 7 ds9_271 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_271_2 : PLift (chk 1 11 271 15 135 7 ds9_271 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_277_0 : PLift (chk 1 11 277 5 138 7 ds9_277 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_277_1 : PLift (chk 1 11 277 5 138 7 ds9_277 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_277_2 : PLift (chk 1 11 277 5 138 7 ds9_277 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_281_0 : PLift (chk 1 11 281 15 140 7 ds9_281 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_281_1 : PLift (chk 1 11 281 15 140 7 ds9_281 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_281_2 : PLift (chk 1 11 281 15 140 7 ds9_281 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_283_0 : PLift (chk 1 11 283 18 141 7 ds9_283 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_283_1 : PLift (chk 1 11 283 18 141 7 ds9_283 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_293_0 : PLift (chk 1 11 293 2 146 7 ds9_293 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_293_1 : PLift (chk 1 11 293 2 146 7 ds9_293 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_293_2 : PLift (chk 1 11 293 2 146 7 ds9_293 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_307_0 : PLift (chk 1 11 307 14 153 7 ds9_307 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_307_1 : PLift (chk 1 11 307 14 153 7 ds9_307 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_307_2 : PLift (chk 1 11 307 14 153 7 ds9_307 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_311_0 : PLift (chk 1 11 311 17 155 7 ds9_311 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_311_1 : PLift (chk 1 11 311 17 155 7 ds9_311 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_311_2 : PLift (chk 1 11 311 17 155 7 ds9_311 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_311_3 : PLift (chk 1 11 311 17 155 7 ds9_311 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_313_0 : PLift (chk 1 11 313 21 156 7 ds9_313 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_313_1 : PLift (chk 1 11 313 21 156 7 ds9_313 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_313_2 : PLift (chk 1 11 313 21 156 7 ds9_313 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_313_3 : PLift (chk 1 11 313 21 156 7 ds9_313 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_317_0 : PLift (chk 1 11 317 2 158 7 ds9_317 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_317_1 : PLift (chk 1 11 317 2 158 7 ds9_317 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_317_2 : PLift (chk 1 11 317 2 158 7 ds9_317 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_337_0 : PLift (chk 1 11 337 19 168 7 ds9_337 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_337_1 : PLift (chk 1 11 337 19 168 7 ds9_337 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_337_2 : PLift (chk 1 11 337 19 168 7 ds9_337 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_337_3 : PLift (chk 1 11 337 19 168 7 ds9_337 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_347_0 : PLift (chk 1 11 347 7 173 7 ds9_347 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_347_1 : PLift (chk 1 11 347 7 173 7 ds9_347 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_347_2 : PLift (chk 1 11 347 7 173 7 ds9_347 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_347_3 : PLift (chk 1 11 347 7 173 7 ds9_347 3 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_347_4 : PLift (chk 1 11 347 7 173 7 ds9_347 4 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_349_0 : PLift (chk 1 11 349 7 174 7 ds9_349 0 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_349_1 : PLift (chk 1 11 349 7 174 7 ds9_349 1 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_349_2 : PLift (chk 1 11 349 7 174 7 ds9_349 2 1 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9_349_3 : PLift (chk 1 11 349 7 174 7 ds9_349 3 1 = true) := ⟨by decide +kernel⟩
def g3_29 : PLift (gok 6 25 29 2 14 = true ∧ dok 14 ds3_29 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p3_29 : POK 3 6 25 29 :=
  pok (n := 6) (d := 25) (p := 29) (g := 2) (h := 14) (K := 1) (ds := ds3_29) (by decide) g3_29.down.1 g3_29.down.2
    (Wk.done (Wk.next 7 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.2.2.2) (by decide))

def g3_37 : PLift (gok 6 25 37 2 18 = true ∧ dok 18 ds3_37 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p3_37 : POK 3 6 25 37 :=
  pok (n := 6) (d := 25) (p := 37) (g := 2) (h := 18) (K := 1) (ds := ds3_37) (by decide) g3_37.down.1 g3_37.down.2
    (Wk.done (Wk.next 9 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.2.2.1) (by decide))

def g4_41 : PLift (gok 39 200 41 6 20 = true ∧ dok 20 ds4_41 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_41 : POK 4 39 200 41 :=
  pok (n := 39) (d := 200) (p := 41) (g := 6) (h := 20) (K := 2) (ds := ds4_41) (by decide) g4_41.down.1 g4_41.down.2
    (Wk.done (Wk.next 10 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.2.1.2) (by decide))

def g4_61 : PLift (gok 39 200 61 2 30 = true ∧ dok 30 ds4_61 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_61 : POK 4 39 200 61 :=
  pok (n := 39) (d := 200) (p := 61) (g := 2) (h := 30) (K := 2) (ds := ds4_61) (by decide) g4_61.down.1 g4_61.down.2
    (Wk.done (Wk.next 15 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.1.2.1) (by decide))

def g4_71 : PLift (gok 39 200 71 7 35 = true ∧ dok 35 ds4_71 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_71 : POK 4 39 200 71 :=
  pok (n := 39) (d := 200) (p := 71) (g := 7) (h := 35) (K := 2) (ds := ds4_71) (by decide) g4_71.down.1 g4_71.down.2
    (Wk.done (Wk.next 17 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.1.2.2) (by decide))

def g4_97 : PLift (gok 39 200 97 5 48 = true ∧ dok 48 ds4_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_97 : POK 4 39 200 97 :=
  pok (n := 39) (d := 200) (p := 97) (g := 5) (h := 48) (K := 2) (ds := ds4_97) (by decide) g4_97.down.1 g4_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.1.1.1) (by decide))

def g4_107 : PLift (gok 39 200 107 2 53 = true ∧ dok 53 ds4_107 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p4_107 : POK 4 39 200 107 :=
  pok (n := 39) (d := 200) (p := 107) (g := 2) (h := 53) (K := 2) (ds := ds4_107) (by decide) g4_107.down.1 g4_107.down.2
    (Wk.done (Wk.next 26 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.1.1.2) (by decide))

def g5_31 : PLift (gok 161 1000 31 11 15 = true ∧ dok 15 ds5_31 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_31 : POK 5 161 1000 31 :=
  pok (n := 161) (d := 1000) (p := 31) (g := 11) (h := 15) (K := 3) (ds := ds5_31) (by decide) g5_31.down.1 g5_31.down.2
    (Wk.done (Wk.next 7 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.2.2.1.1) (by decide))

def g5_37 : PLift (gok 161 1000 37 2 18 = true ∧ dok 18 ds5_37 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_37 : POK 5 161 1000 37 :=
  pok (n := 161) (d := 1000) (p := 37) (g := 2) (h := 18) (K := 3) (ds := ds5_37) (by decide) g5_37.down.1 g5_37.down.2
    (Wk.done (Wk.next 9 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.2.2.2) (by decide))

def g5_61 : PLift (gok 161 1000 61 2 30 = true ∧ dok 30 ds5_61 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_61 : POK 5 161 1000 61 :=
  pok (n := 161) (d := 1000) (p := 61) (g := 2) (h := 30) (K := 3) (ds := ds5_61) (by decide) g5_61.down.1 g5_61.down.2
    (Wk.done (Wk.next 15 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.2.2.1) (by decide))

def g5_67 : PLift (gok 161 1000 67 2 33 = true ∧ dok 33 ds5_67 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_67 : POK 5 161 1000 67 :=
  pok (n := 161) (d := 1000) (p := 67) (g := 2) (h := 33) (K := 3) (ds := ds5_67) (by decide) g5_67.down.1 g5_67.down.2
    (Wk.done (Wk.next 16 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.2.1.2) (by decide))

def g5_73 : PLift (gok 161 1000 73 5 36 = true ∧ dok 36 ds5_73 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_73 : POK 5 161 1000 73 :=
  pok (n := 161) (d := 1000) (p := 73) (g := 5) (h := 36) (K := 3) (ds := ds5_73) (by decide) g5_73.down.1 g5_73.down.2
    (Wk.done (Wk.next 18 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.2.1.1) (by decide))

def g5_79 : PLift (gok 161 1000 79 3 39 = true ∧ dok 39 ds5_79 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_79 : POK 5 161 1000 79 :=
  pok (n := 161) (d := 1000) (p := 79) (g := 3) (h := 39) (K := 3) (ds := ds5_79) (by decide) g5_79.down.1 g5_79.down.2
    (Wk.done (Wk.next 19 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.1.2.2) (by decide))

def g5_83 : PLift (gok 161 1000 83 14 41 = true ∧ dok 41 ds5_83 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_83 : POK 5 161 1000 83 :=
  pok (n := 161) (d := 1000) (p := 83) (g := 14) (h := 41) (K := 3) (ds := ds5_83) (by decide) g5_83.down.1 g5_83.down.2
    (Wk.done (Wk.next 20 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.1.2.1) (by decide))

def g5_97 : PLift (gok 161 1000 97 10 48 = true ∧ dok 48 ds5_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_97 : POK 5 161 1000 97 :=
  pok (n := 161) (d := 1000) (p := 97) (g := 10) (h := 48) (K := 3) (ds := ds5_97) (by decide) g5_97.down.1 g5_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.2.1.1.1.2) (by decide))

def g5_103 : PLift (gok 161 1000 103 20 51 = true ∧ dok 51 ds5_103 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_103 : POK 5 161 1000 103 :=
  pok (n := 161) (d := 1000) (p := 103) (g := 20) (h := 51) (K := 3) (ds := ds5_103) (by decide) g5_103.down.1 g5_103.down.2
    (Wk.done (Wk.next 25 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.2.2.1) (by decide))

def g5_109 : PLift (gok 161 1000 109 18 54 = true ∧ dok 54 ds5_109 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p5_109 : POK 5 161 1000 109 :=
  pok (n := 161) (d := 1000) (p := 109) (g := 18) (h := 54) (K := 3) (ds := ds5_109) (by decide) g5_109.down.1 g5_109.down.2
    (Wk.done (Wk.next 27 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.2.2.2) (by decide))

def g6_71 : PLift (gok 277 2000 71 21 35 = true ∧ dok 35 ds6_71 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_71 : POK 6 277 2000 71 :=
  pok (n := 277) (d := 2000) (p := 71) (g := 21) (h := 35) (K := 4) (ds := ds6_71) (by decide) g6_71.down.1 g6_71.down.2
    (Wk.done (Wk.next 17 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.2.1.2) (by decide))

def g6_79 : PLift (gok 277 2000 79 3 39 = true ∧ dok 39 ds6_79 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_79 : POK 6 277 2000 79 :=
  pok (n := 277) (d := 2000) (p := 79) (g := 3) (h := 39) (K := 4) (ds := ds6_79) (by decide) g6_79.down.1 g6_79.down.2
    (Wk.done (Wk.next 19 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.1.2.2) (by decide))

def g6_97 : PLift (gok 277 2000 97 15 48 = true ∧ dok 48 ds6_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_97 : POK 6 277 2000 97 :=
  pok (n := 277) (d := 2000) (p := 97) (g := 15) (h := 48) (K := 4) (ds := ds6_97) (by decide) g6_97.down.1 g6_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.1.1.1) (by decide))

def g6_101 : PLift (gok 277 2000 101 3 50 = true ∧ dok 50 ds6_101 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_101 : POK 6 277 2000 101 :=
  pok (n := 277) (d := 2000) (p := 101) (g := 3) (h := 50) (K := 4) (ds := ds6_101) (by decide) g6_101.down.1 g6_101.down.2
    (Wk.done (Wk.next 25 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.1.2.1) (by decide))

def g6_107 : PLift (gok 277 2000 107 5 53 = true ∧ dok 53 ds6_107 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_107 : POK 6 277 2000 107 :=
  pok (n := 277) (d := 2000) (p := 107) (g := 5) (h := 53) (K := 4) (ds := ds6_107) (by decide) g6_107.down.1 g6_107.down.2
    (Wk.done (Wk.next 26 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.2.1.1.2) (by decide))

def g6_113 : PLift (gok 277 2000 113 12 56 = true ∧ dok 56 ds6_113 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_113 : POK 6 277 2000 113 :=
  pok (n := 277) (d := 2000) (p := 113) (g := 12) (h := 56) (K := 4) (ds := ds6_113) (by decide) g6_113.down.1 g6_113.down.2
    (Wk.done (Wk.next 28 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.1.2.2.2) (by decide))

def g6_127 : PLift (gok 277 2000 127 6 63 = true ∧ dok 63 ds6_127 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_127 : POK 6 277 2000 127 :=
  pok (n := 277) (d := 2000) (p := 127) (g := 6) (h := 63) (K := 4) (ds := ds6_127) (by decide) g6_127.down.1 g6_127.down.2
    (Wk.done (Wk.next 31 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.1.2.1.2) (by decide))

def g6_137 : PLift (gok 277 2000 137 3 68 = true ∧ dok 68 ds6_137 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_137 : POK 6 277 2000 137 :=
  pok (n := 277) (d := 2000) (p := 137) (g := 3) (h := 68) (K := 4) (ds := ds6_137) (by decide) g6_137.down.1 g6_137.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.1.1.2.2) (by decide))

def g6_139 : PLift (gok 277 2000 139 18 69 = true ∧ dok 69 ds6_139 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_139 : POK 6 277 2000 139 :=
  pok (n := 277) (d := 2000) (p := 139) (g := 18) (h := 69) (K := 4) (ds := ds6_139) (by decide) g6_139.down.1 g6_139.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.2.2.1.1) (by decide))

def g6_149 : PLift (gok 277 2000 149 3 74 = true ∧ dok 74 ds6_149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_149 : POK 6 277 2000 149 :=
  pok (n := 277) (d := 2000) (p := 149) (g := 3) (h := 74) (K := 4) (ds := ds6_149) (by decide) g6_149.down.1 g6_149.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.2.2.2.2) (by decide))

def g6_151 : PLift (gok 277 2000 151 7 75 = true ∧ dok 75 ds6_151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_151 : POK 6 277 2000 151 :=
  pok (n := 277) (d := 2000) (p := 151) (g := 7) (h := 75) (K := 4) (ds := ds6_151) (by decide) g6_151.down.1 g6_151.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) S2.2.2.2.1.1.1.2.1) (by decide))

def g6_157 : PLift (gok 277 2000 157 5 78 = true ∧ dok 78 ds6_157 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_157 : POK 6 277 2000 157 :=
  pok (n := 277) (d := 2000) (p := 157) (g := 5) (h := 78) (K := 4) (ds := ds6_157) (by decide) g6_157.down.1 g6_157.down.2
    (Wk.done (Wk.next 39 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.2.2.2.1) (by decide))

def g6_163 : PLift (gok 277 2000 163 18 81 = true ∧ dok 81 ds6_163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_163 : POK 6 277 2000 163 :=
  pok (n := 277) (d := 2000) (p := 163) (g := 18) (h := 81) (K := 4) (ds := ds6_163) (by decide) g6_163.down.1 g6_163.down.2
    (Wk.done (Wk.next 40 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.2.1.2.1) (by decide))

def g6_167 : PLift (gok 277 2000 167 15 83 = true ∧ dok 83 ds6_167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_167 : POK 6 277 2000 167 :=
  pok (n := 277) (d := 2000) (p := 167) (g := 15) (h := 83) (K := 4) (ds := ds6_167) (by decide) g6_167.down.1 g6_167.down.2
    (Wk.done (Wk.next 41 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.1.2.2.1) (by decide))

def g6_173 : PLift (gok 277 2000 173 8 86 = true ∧ dok 86 ds6_173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_173 : POK 6 277 2000 173 :=
  pok (n := 277) (d := 2000) (p := 173) (g := 8) (h := 86) (K := 4) (ds := ds6_173) (by decide) g6_173.down.1 g6_173.down.2
    (Wk.done (Wk.next 43 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.2.2.1.2) (by decide))

def g6_179 : PLift (gok 277 2000 179 10 89 = true ∧ dok 89 ds6_179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p6_179 : POK 6 277 2000 179 :=
  pok (n := 277) (d := 2000) (p := 179) (g := 10) (h := 89) (K := 4) (ds := ds6_179) (by decide) g6_179.down.1 g6_179.down.2
    (Wk.done (Wk.next 44 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.2.1.1.2) (by decide))

def g7_97 : PLift (gok 121 1000 97 7 48 = true ∧ dok 48 ds7_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_97 : POK 7 121 1000 97 :=
  pok (n := 121) (d := 1000) (p := 97) (g := 7) (h := 48) (K := 5) (ds := ds7_97) (by decide) g7_97.down.1 g7_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.1.2.1.2) (by decide))

def g7_103 : PLift (gok 121 1000 103 5 51 = true ∧ dok 51 ds7_103 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_103 : POK 7 121 1000 103 :=
  pok (n := 121) (d := 1000) (p := 103) (g := 5) (h := 51) (K := 5) (ds := ds7_103) (by decide) g7_103.down.1 g7_103.down.2
    (Wk.done (Wk.next 25 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.1.1.1.2) (by decide))

def g7_107 : PLift (gok 121 1000 107 8 53 = true ∧ dok 53 ds7_107 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_107 : POK 7 121 1000 107 :=
  pok (n := 121) (d := 1000) (p := 107) (g := 8) (h := 53) (K := 5) (ds := ds7_107) (by decide) g7_107.down.1 g7_107.down.2
    (Wk.done (Wk.next 26 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.1.1.2.2) (by decide))

def g7_113 : PLift (gok 121 1000 113 10 56 = true ∧ dok 56 ds7_113 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_113 : POK 7 121 1000 113 :=
  pok (n := 121) (d := 1000) (p := 113) (g := 10) (h := 56) (K := 5) (ds := ds7_113) (by decide) g7_113.down.1 g7_113.down.2
    (Wk.done (Wk.next 28 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.2.1.1.1.1) (by decide))

def g7_127 : PLift (gok 121 1000 127 14 63 = true ∧ dok 63 ds7_127 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_127 : POK 7 121 1000 127 :=
  pok (n := 121) (d := 1000) (p := 127) (g := 14) (h := 63) (K := 5) (ds := ds7_127) (by decide) g7_127.down.1 g7_127.down.2
    (Wk.done (Wk.next 31 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.2.1.1.1) (by decide))

def g7_131 : PLift (gok 121 1000 131 8 65 = true ∧ dok 65 ds7_131 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_131 : POK 7 121 1000 131 :=
  pok (n := 121) (d := 1000) (p := 131) (g := 8) (h := 65) (K := 5) (ds := ds7_131) (by decide) g7_131.down.1 g7_131.down.2
    (Wk.done (Wk.next 32 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.2.2.2.2) (by decide))

def g7_137 : PLift (gok 121 1000 137 3 68 = true ∧ dok 68 ds7_137 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_137 : POK 7 121 1000 137 :=
  pok (n := 121) (d := 1000) (p := 137) (g := 3) (h := 68) (K := 5) (ds := ds7_137) (by decide) g7_137.down.1 g7_137.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.2.1.1.2) (by decide))

def g7_139 : PLift (gok 121 1000 139 12 69 = true ∧ dok 69 ds7_139 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_139 : POK 7 121 1000 139 :=
  pok (n := 121) (d := 1000) (p := 139) (g := 12) (h := 69) (K := 5) (ds := ds7_139) (by decide) g7_139.down.1 g7_139.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.2.2.2.1) (by decide))

def g7_149 : PLift (gok 121 1000 149 2 74 = true ∧ dok 74 ds7_149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_149 : POK 7 121 1000 149 :=
  pok (n := 121) (d := 1000) (p := 149) (g := 2) (h := 74) (K := 5) (ds := ds7_149) (by decide) g7_149.down.1 g7_149.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.2.1.1.2) (by decide))

def g7_151 : PLift (gok 121 1000 151 14 75 = true ∧ dok 75 ds7_151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_151 : POK 7 121 1000 151 :=
  pok (n := 121) (d := 1000) (p := 151) (g := 14) (h := 75) (K := 5) (ds := ds7_151) (by decide) g7_151.down.1 g7_151.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.2.2.2.2) (by decide))

def g7_157 : PLift (gok 121 1000 157 21 78 = true ∧ dok 78 ds7_157 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_157 : POK 7 121 1000 157 :=
  pok (n := 121) (d := 1000) (p := 157) (g := 21) (h := 78) (K := 5) (ds := ds7_157) (by decide) g7_157.down.1 g7_157.down.2
    (Wk.done (Wk.next 39 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.1.2.2.2) (by decide))

def g7_163 : PLift (gok 121 1000 163 7 81 = true ∧ dok 81 ds7_163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_163 : POK 7 121 1000 163 :=
  pok (n := 121) (d := 1000) (p := 163) (g := 7) (h := 81) (K := 5) (ds := ds7_163) (by decide) g7_163.down.1 g7_163.down.2
    (Wk.done (Wk.next 40 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.1.2.2.1) (by decide))

def g7_167 : PLift (gok 121 1000 167 15 83 = true ∧ dok 83 ds7_167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_167 : POK 7 121 1000 167 :=
  pok (n := 121) (d := 1000) (p := 167) (g := 15) (h := 83) (K := 5) (ds := ds7_167) (by decide) g7_167.down.1 g7_167.down.2
    (Wk.done (Wk.next 41 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.1.2.2.2) (by decide))

def g7_173 : PLift (gok 121 1000 173 2 86 = true ∧ dok 86 ds7_173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_173 : POK 7 121 1000 173 :=
  pok (n := 121) (d := 1000) (p := 173) (g := 2) (h := 86) (K := 5) (ds := ds7_173) (by decide) g7_173.down.1 g7_173.down.2
    (Wk.done (Wk.next 43 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.1.2.1.2) (by decide))

def g7_179 : PLift (gok 121 1000 179 11 89 = true ∧ dok 89 ds7_179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_179 : POK 7 121 1000 179 :=
  pok (n := 121) (d := 1000) (p := 179) (g := 11) (h := 89) (K := 5) (ds := ds7_179) (by decide) g7_179.down.1 g7_179.down.2
    (Wk.done (Wk.next 44 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.2.2.2.1) (by decide))

def g7_181 : PLift (gok 121 1000 181 24 90 = true ∧ dok 90 ds7_181 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_181 : POK 7 121 1000 181 :=
  pok (n := 121) (d := 1000) (p := 181) (g := 24) (h := 90) (K := 5) (ds := ds7_181) (by decide) g7_181.down.1 g7_181.down.2
    (Wk.done (Wk.next 45 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.1.1.2.1) (by decide))

def g7_191 : PLift (gok 121 1000 191 21 95 = true ∧ dok 95 ds7_191 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_191 : POK 7 121 1000 191 :=
  pok (n := 121) (d := 1000) (p := 191) (g := 21) (h := 95) (K := 5) (ds := ds7_191) (by decide) g7_191.down.1 g7_191.down.2
    (Wk.done (Wk.next 47 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.2.2.1.2) (by decide))

def g7_193 : PLift (gok 121 1000 193 10 96 = true ∧ dok 96 ds7_193 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_193 : POK 7 121 1000 193 :=
  pok (n := 121) (d := 1000) (p := 193) (g := 10) (h := 96) (K := 5) (ds := ds7_193) (by decide) g7_193.down.1 g7_193.down.2
    (Wk.done (Wk.next 48 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.1.1.1.1) (by decide))

def g7_197 : PLift (gok 121 1000 197 3 98 = true ∧ dok 98 ds7_197 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_197 : POK 7 121 1000 197 :=
  pok (n := 121) (d := 1000) (p := 197) (g := 3) (h := 98) (K := 5) (ds := ds7_197) (by decide) g7_197.down.1 g7_197.down.2
    (Wk.done (Wk.next 49 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.2.1.1.1) (by decide))

def g7_199 : PLift (gok 121 1000 199 34 99 = true ∧ dok 99 ds7_199 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_199 : POK 7 121 1000 199 :=
  pok (n := 121) (d := 1000) (p := 199) (g := 34) (h := 99) (K := 5) (ds := ds7_199) (by decide) g7_199.down.1 g7_199.down.2
    (Wk.done (Wk.next 49 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.2.1.2.1) (by decide))

def g7_211 : PLift (gok 121 1000 211 17 105 = true ∧ dok 105 ds7_211 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_211 : POK 7 121 1000 211 :=
  pok (n := 121) (d := 1000) (p := 211) (g := 17) (h := 105) (K := 5) (ds := ds7_211) (by decide) g7_211.down.1 g7_211.down.2
    (Wk.done (Wk.next 52 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.2.2.2.1) (by decide))

def g7_223 : PLift (gok 121 1000 223 10 111 = true ∧ dok 111 ds7_223 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_223 : POK 7 121 1000 223 :=
  pok (n := 121) (d := 1000) (p := 223) (g := 10) (h := 111) (K := 5) (ds := ds7_223) (by decide) g7_223.down.1 g7_223.down.2
    (Wk.done (Wk.next 55 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.1.1.2.1) (by decide))

def g7_227 : PLift (gok 121 1000 227 8 113 = true ∧ dok 113 ds7_227 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_227 : POK 7 121 1000 227 :=
  pok (n := 121) (d := 1000) (p := 227) (g := 8) (h := 113) (K := 5) (ds := ds7_227) (by decide) g7_227.down.1 g7_227.down.2
    (Wk.done (Wk.next 56 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.1.1.2.2) (by decide))

def g7_229 : PLift (gok 121 1000 229 28 114 = true ∧ dok 114 ds7_229 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p7_229 : POK 7 121 1000 229 :=
  pok (n := 121) (d := 1000) (p := 229) (g := 28) (h := 114) (K := 5) (ds := ds7_229) (by decide) g7_229.down.1 g7_229.down.2
    (Wk.done (Wk.next 57 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.2.1.1.1) (by decide))

def g8_109 : PLift (gok 131 1250 109 10 54 = true ∧ dok 54 ds8_109 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_109 : POK 8 131 1250 109 :=
  pok (n := 131) (d := 1250) (p := 109) (g := 10) (h := 54) (K := 6) (ds := ds8_109) (by decide) g8_109.down.1 g8_109.down.2
    (Wk.done (Wk.next 27 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.2.1.1.2.2) (by decide))

def g8_113 : PLift (gok 131 1250 113 10 56 = true ∧ dok 56 ds8_113 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_113 : POK 8 131 1250 113 :=
  pok (n := 131) (d := 1250) (p := 113) (g := 10) (h := 56) (K := 6) (ds := ds8_113) (by decide) g8_113.down.1 g8_113.down.2
    (Wk.done (Wk.next 28 (Wk.start _ _ _ _ _ _ _) S2.2.2.1.1.1.1.1) (by decide))

def g8_127 : PLift (gok 131 1250 127 7 63 = true ∧ dok 63 ds8_127 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_127 : POK 8 131 1250 127 :=
  pok (n := 131) (d := 1250) (p := 127) (g := 7) (h := 63) (K := 6) (ds := ds8_127) (by decide) g8_127.down.1 g8_127.down.2
    (Wk.done (Wk.next 31 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.2.1.2.1.2) (by decide))

def g8_131 : PLift (gok 131 1250 131 8 65 = true ∧ dok 65 ds8_131 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_131 : POK 8 131 1250 131 :=
  pok (n := 131) (d := 1250) (p := 131) (g := 8) (h := 65) (K := 6) (ds := ds8_131) (by decide) g8_131.down.1 g8_131.down.2
    (Wk.done (Wk.next 32 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.2.1.1.2) (by decide))

def g8_137 : PLift (gok 131 1250 137 3 68 = true ∧ dok 68 ds8_137 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_137 : POK 8 131 1250 137 :=
  pok (n := 131) (d := 1250) (p := 137) (g := 3) (h := 68) (K := 6) (ds := ds8_137) (by decide) g8_137.down.1 g8_137.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.2.1.1.2.2) (by decide))

def g8_139 : PLift (gok 131 1250 139 18 69 = true ∧ dok 69 ds8_139 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_139 : POK 8 131 1250 139 :=
  pok (n := 131) (d := 1250) (p := 139) (g := 18) (h := 69) (K := 6) (ds := ds8_139) (by decide) g8_139.down.1 g8_139.down.2
    (Wk.done (Wk.next 34 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.2.1.1.2.2) (by decide))

def g8_149 : PLift (gok 131 1250 149 2 74 = true ∧ dok 74 ds8_149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_149 : POK 8 131 1250 149 :=
  pok (n := 131) (d := 1250) (p := 149) (g := 2) (h := 74) (K := 6) (ds := ds8_149) (by decide) g8_149.down.1 g8_149.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.2.2.2.1.1) (by decide))

def g8_151 : PLift (gok 131 1250 151 12 75 = true ∧ dok 75 ds8_151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_151 : POK 8 131 1250 151 :=
  pok (n := 131) (d := 1250) (p := 151) (g := 12) (h := 75) (K := 6) (ds := ds8_151) (by decide) g8_151.down.1 g8_151.down.2
    (Wk.done (Wk.next 37 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.2.1.1.1.1) (by decide))

def g8_157 : PLift (gok 131 1250 157 18 78 = true ∧ dok 78 ds8_157 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_157 : POK 8 131 1250 157 :=
  pok (n := 131) (d := 1250) (p := 157) (g := 18) (h := 78) (K := 6) (ds := ds8_157) (by decide) g8_157.down.1 g8_157.down.2
    (Wk.done ((Wk.next 5 (Wk.start _ _ _ _ _ _ _) S2.1.1.1.2.1.2.1.2).next 34 S2.2.2.2.1.1.1.1) (by decide))

def g8_163 : PLift (gok 131 1250 163 3 81 = true ∧ dok 81 ds8_163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_163 : POK 8 131 1250 163 :=
  pok (n := 131) (d := 1250) (p := 163) (g := 3) (h := 81) (K := 6) (ds := ds8_163) (by decide) g8_163.down.1 g8_163.down.2
    (Wk.done ((Wk.next 2 (Wk.start _ _ _ _ _ _ _) S2.1.1.2.2.1.2.1.2).next 38 S2.2.1.2.2.2.1.2.2) (by decide))

def g8_167 : PLift (gok 131 1250 167 5 83 = true ∧ dok 83 ds8_167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_167 : POK 8 131 1250 167 :=
  pok (n := 131) (d := 1250) (p := 167) (g := 5) (h := 83) (K := 6) (ds := ds8_167) (by decide) g8_167.down.1 g8_167.down.2
    (Wk.done (Wk.next 41 (Wk.start _ _ _ _ _ _ _) S2.1.1.2.1.1.2.2.1) (by decide))

def g8_173 : PLift (gok 131 1250 173 7 86 = true ∧ dok 86 ds8_173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_173 : POK 8 131 1250 173 :=
  pok (n := 131) (d := 1250) (p := 173) (g := 7) (h := 86) (K := 6) (ds := ds8_173) (by decide) g8_173.down.1 g8_173.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.1.1.1.2.1).next 42 S2.1.2.1.2.1.2.1.2) (by decide))

def g8_179 : PLift (gok 131 1250 179 2 89 = true ∧ dok 89 ds8_179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_179 : POK 8 131 1250 179 :=
  pok (n := 131) (d := 1250) (p := 179) (g := 2) (h := 89) (K := 6) (ds := ds8_179) (by decide) g8_179.down.1 g8_179.down.2
    (Wk.done ((Wk.next 13 (Wk.start _ _ _ _ _ _ _) S2.1.1.1.1.1.2.2.2).next 31 S2.2.2.2.2.1.1.1.1) (by decide))

def g8_181 : PLift (gok 131 1250 181 21 90 = true ∧ dok 90 ds8_181 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_181 : POK 8 131 1250 181 :=
  pok (n := 131) (d := 1250) (p := 181) (g := 21) (h := 90) (K := 6) (ds := ds8_181) (by decide) g8_181.down.1 g8_181.down.2
    (Wk.done (Wk.next 45 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.1.1.1.1) (by decide))

def g8_191 : PLift (gok 131 1250 191 29 95 = true ∧ dok 95 ds8_191 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_191 : POK 8 131 1250 191 :=
  pok (n := 131) (d := 1250) (p := 191) (g := 29) (h := 95) (K := 6) (ds := ds8_191) (by decide) g8_191.down.1 g8_191.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.2.1.1.1.1).next 5 S2.1.1.1.2.2.1.1.2).next 41 S2.2.2.1.2.1.1.2.1) (by decide))

def g8_193 : PLift (gok 131 1250 193 5 96 = true ∧ dok 96 ds8_193 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_193 : POK 8 131 1250 193 :=
  pok (n := 131) (d := 1250) (p := 193) (g := 5) (h := 96) (K := 6) (ds := ds8_193) (by decide) g8_193.down.1 g8_193.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.1.2.1.1.1).next 47 S2.1.1.2.2.1.2.2.1) (by decide))

def g8_197 : PLift (gok 131 1250 197 5 98 = true ∧ dok 98 ds8_197 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_197 : POK 8 131 1250 197 :=
  pok (n := 131) (d := 1250) (p := 197) (g := 5) (h := 98) (K := 6) (ds := ds8_197) (by decide) g8_197.down.1 g8_197.down.2
    (Wk.done ((Wk.next 2 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.1.1.1.1).next 47 S2.2.1.2.1.1.2.1.1) (by decide))

def g8_199 : PLift (gok 131 1250 199 34 99 = true ∧ dok 99 ds8_199 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_199 : POK 8 131 1250 199 :=
  pok (n := 131) (d := 1250) (p := 199) (g := 34) (h := 99) (K := 6) (ds := ds8_199) (by decide) g8_199.down.1 g8_199.down.2
    (Wk.done ((Wk.next 4 (Wk.start _ _ _ _ _ _ _) S2.1.1.2.1.1.1.1).next 45 S2.2.2.1.1.2.1.2.1) (by decide))

def g8_211 : PLift (gok 131 1250 211 3 105 = true ∧ dok 105 ds8_211 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_211 : POK 8 131 1250 211 :=
  pok (n := 131) (d := 1250) (p := 211) (g := 3) (h := 105) (K := 6) (ds := ds8_211) (by decide) g8_211.down.1 g8_211.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.1.2.2.2.2.2.1).next 2 S2.1.2.1.2.2.1.2.2).next 49 S2.2.1.1.2.1.2.1.1) (by decide))

def g8_223 : PLift (gok 131 1250 223 5 111 = true ∧ dok 111 ds8_223 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_223 : POK 8 131 1250 223 :=
  pok (n := 131) (d := 1250) (p := 223) (g := 5) (h := 111) (K := 6) (ds := ds8_223) (by decide) g8_223.down.1 g8_223.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.2.2.1.1.1).next 3 S2.1.1.2.2.1.2.1.1).next 51 S2.2.1.2.1.2.2.2.2) (by decide))

def g8_227 : PLift (gok 131 1250 227 13 113 = true ∧ dok 113 ds8_227 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_227 : POK 8 131 1250 227 :=
  pok (n := 131) (d := 1250) (p := 227) (g := 13) (h := 113) (K := 6) (ds := ds8_227) (by decide) g8_227.down.1 g8_227.down.2
    (Wk.done ((Wk.next 2 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.1.2.2.2.1).next 54 S2.1.2.2.1.2.2.2.2) (by decide))

def g8_229 : PLift (gok 131 1250 229 23 114 = true ∧ dok 114 ds8_229 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_229 : POK 8 131 1250 229 :=
  pok (n := 131) (d := 1250) (p := 229) (g := 23) (h := 114) (K := 6) (ds := ds8_229) (by decide) g8_229.down.1 g8_229.down.2
    (Wk.done ((Wk.next 2 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.2.2.2.2.2).next 55 S2.2.1.1.1.2.2.2.1) (by decide))

def g8_233 : PLift (gok 131 1250 233 10 116 = true ∧ dok 116 ds8_233 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_233 : POK 8 131 1250 233 :=
  pok (n := 131) (d := 1250) (p := 233) (g := 10) (h := 116) (K := 6) (ds := ds8_233) (by decide) g8_233.down.1 g8_233.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.1.1.2.1.1).next 2 S2.1.2.1.1.1.2.2.1).next 55 S2.1.2.1.2.2.2.1.1) (by decide))

def g8_239 : PLift (gok 131 1250 239 19 119 = true ∧ dok 119 ds8_239 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_239 : POK 8 131 1250 239 :=
  pok (n := 131) (d := 1250) (p := 239) (g := 19) (h := 119) (K := 6) (ds := ds8_239) (by decide) g8_239.down.1 g8_239.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.1.1.2.2.2.1.1).next 1 S2.2.1.1.1.1.2.1.1).next 3 S2.1.1.2.2.1.1.2.2).next 54 S2.2.1.2.1.1.2.2.2) (by decide))

def g8_241 : PLift (gok 131 1250 241 13 120 = true ∧ dok 120 ds8_241 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_241 : POK 8 131 1250 241 :=
  pok (n := 131) (d := 1250) (p := 241) (g := 13) (h := 120) (K := 6) (ds := ds8_241) (by decide) g8_241.down.1 g8_241.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.2.1.1.1.2).next 2 S2.1.1.2.1.1.1.2.2).next 12 S2.1.1.1.1.2.2.2.1).next 45 S2.2.2.2.1.1.2.2.1) (by decide))

def g8_251 : PLift (gok 131 1250 251 6 125 = true ∧ dok 125 ds8_251 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_251 : POK 8 131 1250 251 :=
  pok (n := 131) (d := 1250) (p := 251) (g := 6) (h := 125) (K := 6) (ds := ds8_251) (by decide) g8_251.down.1 g8_251.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.1.1.1.2.2.2.2).next 1 S2.2.1.1.2.1.2.2.1).next 3 S2.1.2.1.1.2.1.1.1).next 57 S2.2.1.1.2.2.1.1.1) (by decide))

def g8_257 : PLift (gok 131 1250 257 7 128 = true ∧ dok 128 ds8_257 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_257 : POK 8 131 1250 257 :=
  pok (n := 131) (d := 1250) (p := 257) (g := 7) (h := 128) (K := 6) (ds := ds8_257) (by decide) g8_257.down.1 g8_257.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.1.2.2.1.1).next 3 S2.1.1.2.2.2.2.2.2).next 60 S2.2.1.1.2.1.2.2.2) (by decide))

def g8_263 : PLift (gok 131 1250 263 19 131 = true ∧ dok 131 ds8_263 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_263 : POK 8 131 1250 263 :=
  pok (n := 131) (d := 1250) (p := 263) (g := 19) (h := 131) (K := 6) (ds := ds8_263) (by decide) g8_263.down.1 g8_263.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.2.1.1.1.2).next 2 S2.1.1.1.2.1.2.2.1).next 62 S2.1.1.1.1.2.1.1.2) (by decide))

def g8_269 : PLift (gok 131 1250 269 7 134 = true ∧ dok 134 ds8_269 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_269 : POK 8 131 1250 269 :=
  pok (n := 131) (d := 1250) (p := 269) (g := 7) (h := 134) (K := 6) (ds := ds8_269) (by decide) g8_269.down.1 g8_269.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c8_269_0.down).next 1 S2.2.1.1.2.1.1.1.2).next 2 S2.1.2.1.1.2.1.1.2).next 10 S2.1.1.1.1.2.1.2.1).next 53 S2.2.2.1.2.1.2.1.1) (by decide))

def g8_271 : PLift (gok 131 1250 271 6 135 = true ∧ dok 135 ds8_271 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_271 : POK 8 131 1250 271 :=
  pok (n := 131) (d := 1250) (p := 271) (g := 6) (h := 135) (K := 6) (ds := ds8_271) (by decide) g8_271.down.1 g8_271.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.2.1.1.2.1).next 2 S2.1.1.1.1.2.1.1.1).next 4 S2.1.1.2.2.2.1.1.1).next 60 S2.2.1.2.1.1.2.1.2) (by decide))

def g8_281 : PLift (gok 131 1250 281 11 140 = true ∧ dok 140 ds8_281 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_281 : POK 8 131 1250 281 :=
  pok (n := 131) (d := 1250) (p := 281) (g := 11) (h := 140) (K := 6) (ds := ds8_281) (by decide) g8_281.down.1 g8_281.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.1.1.2.1.2).next 1 S2.2.1.1.2.2.2.1.2).next 2 S2.1.2.2.1.2.2.1.1).next 8 S2.1.1.1.2.2.1.1.1).next 58 S2.2.2.1.1.2.2.1.2) (by decide))

def g8_283 : PLift (gok 131 1250 283 18 141 = true ∧ dok 141 ds8_283 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p8_283 : POK 8 131 1250 283 :=
  pok (n := 131) (d := 1250) (p := 283) (g := 18) (h := 141) (K := 6) (ds := ds8_283) (by decide) g8_283.down.1 g8_283.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.1.2.1.1.1).next 2 S2.1.1.2.1.1.2.1.1).next 5 S2.1.1.2.2.1.1.2.1).next 62 S2.2.1.2.2.1.1.1.2) (by decide))

def g9_97 : PLift (gok 1 11 97 7 48 = true ∧ dok 48 ds9_97 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_97 : POK 9 1 11 97 :=
  pok (n := 1) (d := 11) (p := 97) (g := 7) (h := 48) (K := 7) (ds := ds9_97) (by decide) g9_97.down.1 g9_97.down.2
    (Wk.done (Wk.next 24 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.2.1.2.2) (by decide))

def g9_103 : PLift (gok 1 11 103 12 51 = true ∧ dok 51 ds9_103 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_103 : POK 9 1 11 103 :=
  pok (n := 1) (d := 11) (p := 103) (g := 12) (h := 51) (K := 7) (ds := ds9_103) (by decide) g9_103.down.1 g9_103.down.2
    (Wk.done (Wk.next 25 (Wk.start _ _ _ _ _ _ _) S2.1.1.2.2.2.1.2.1) (by decide))

def g9_107 : PLift (gok 1 11 107 2 53 = true ∧ dok 53 ds9_107 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_107 : POK 9 1 11 107 :=
  pok (n := 1) (d := 11) (p := 107) (g := 2) (h := 53) (K := 7) (ds := ds9_107) (by decide) g9_107.down.1 g9_107.down.2
    (Wk.done (Wk.next 26 (Wk.start _ _ _ _ _ _ _) S2.2.1.1.2.2.1.2.2) (by decide))

def g9_109 : PLift (gok 1 11 109 14 54 = true ∧ dok 54 ds9_109 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_109 : POK 9 1 11 109 :=
  pok (n := 1) (d := 11) (p := 109) (g := 14) (h := 54) (K := 7) (ds := ds9_109) (by decide) g9_109.down.1 g9_109.down.2
    (Wk.done (Wk.next 27 (Wk.start _ _ _ _ _ _ _) S2.2.1.2.1.1.1.1) (by decide))

def g9_127 : PLift (gok 1 11 127 7 63 = true ∧ dok 63 ds9_127 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_127 : POK 9 1 11 127 :=
  pok (n := 1) (d := 11) (p := 127) (g := 7) (h := 63) (K := 7) (ds := ds9_127) (by decide) g9_127.down.1 g9_127.down.2
    (Wk.done ((Wk.next 2 (Wk.start _ _ _ _ _ _ _) S2.1.2.1.1.1.2.1.1).next 29 S2.2.2.1.1.2.2.1.1) (by decide))

def g9_131 : PLift (gok 1 11 131 2 65 = true ∧ dok 65 ds9_131 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_131 : POK 9 1 11 131 :=
  pok (n := 1) (d := 11) (p := 131) (g := 2) (h := 65) (K := 7) (ds := ds9_131) (by decide) g9_131.down.1 g9_131.down.2
    (Wk.done (Wk.next 32 (Wk.start _ _ _ _ _ _ _) S2.1.2.2.1.2.2.2.1) (by decide))

def g9_137 : PLift (gok 1 11 137 3 68 = true ∧ dok 68 ds9_137 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_137 : POK 9 1 11 137 :=
  pok (n := 1) (d := 11) (p := 137) (g := 3) (h := 68) (K := 7) (ds := ds9_137) (by decide) g9_137.down.1 g9_137.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_137_0.down).next 33 S2.1.2.2.2.2.2.2.2) (by decide))

def g9_139 : PLift (gok 1 11 139 12 69 = true ∧ dok 69 ds9_139 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_139 : POK 9 1 11 139 :=
  pok (n := 1) (d := 11) (p := 139) (g := 12) (h := 69) (K := 7) (ds := ds9_139) (by decide) g9_139.down.1 g9_139.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_139_0.down).next 33 S2.1.2.2.2.1.2.1.1) (by decide))

def g9_149 : PLift (gok 1 11 149 10 74 = true ∧ dok 74 ds9_149 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_149 : POK 9 1 11 149 :=
  pok (n := 1) (d := 11) (p := 149) (g := 10) (h := 74) (K := 7) (ds := ds9_149) (by decide) g9_149.down.1 g9_149.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_149_0.down).next 36 S2.1.2.1.2.1.2.1.1) (by decide))

def g9_151 : PLift (gok 1 11 151 15 75 = true ∧ dok 75 ds9_151 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_151 : POK 9 1 11 151 :=
  pok (n := 1) (d := 11) (p := 151) (g := 15) (h := 75) (K := 7) (ds := ds9_151) (by decide) g9_151.down.1 g9_151.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.1.2.1.1.2.2.2).next 36 S2.2.1.1.1.2.1.2.2) (by decide))

def g9_157 : PLift (gok 1 11 157 5 78 = true ∧ dok 78 ds9_157 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_157 : POK 9 1 11 157 :=
  pok (n := 1) (d := 11) (p := 157) (g := 5) (h := 78) (K := 7) (ds := ds9_157) (by decide) g9_157.down.1 g9_157.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_157_0.down).next 1 S2.2.1.1.2.2.2.2.2).next 37 S2.2.1.1.1.2.2.2.2) (by decide))

def g9_163 : PLift (gok 1 11 163 3 81 = true ∧ dok 81 ds9_163 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_163 : POK 9 1 11 163 :=
  pok (n := 1) (d := 11) (p := 163) (g := 3) (h := 81) (K := 7) (ds := ds9_163) (by decide) g9_163.down.1 g9_163.down.2
    (Wk.done ((Wk.next 1 (Wk.start _ _ _ _ _ _ _) S2.1.1.1.1.1.1.1).next 39 S2.1.2.2.2.1.2.2.2) (by decide))

def g9_167 : PLift (gok 1 11 167 10 83 = true ∧ dok 83 ds9_167 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_167 : POK 9 1 11 167 :=
  pok (n := 1) (d := 11) (p := 167) (g := 10) (h := 83) (K := 7) (ds := ds9_167) (by decide) g9_167.down.1 g9_167.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_167_0.down).next 1 S2.1.1.1.1.1.1.2.1).next 7 S2.1.1.1.1.1.2.1.2).next 32 S2.2.2.2.1.2.2.1.1) (by decide))

def g9_173 : PLift (gok 1 11 173 8 86 = true ∧ dok 86 ds9_173 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_173 : POK 9 1 11 173 :=
  pok (n := 1) (d := 11) (p := 173) (g := 8) (h := 86) (K := 7) (ds := ds9_173) (by decide) g9_173.down.1 g9_173.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_173_0.down).next 2 S2.1.2.1.2.1.1.2.2).next 40 S2.2.1.2.2.1.2.1.2) (by decide))

def g9_179 : PLift (gok 1 11 179 11 89 = true ∧ dok 89 ds9_179 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_179 : POK 9 1 11 179 :=
  pok (n := 1) (d := 11) (p := 179) (g := 11) (h := 89) (K := 7) (ds := ds9_179) (by decide) g9_179.down.1 g9_179.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_179_0.down).next 1 c9_179_1.down).next 42 S2.1.2.2.1.1.2.2.1) (by decide))

def g9_181 : PLift (gok 1 11 181 23 90 = true ∧ dok 90 ds9_181 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_181 : POK 9 1 11 181 :=
  pok (n := 1) (d := 11) (p := 181) (g := 23) (h := 90) (K := 7) (ds := ds9_181) (by decide) g9_181.down.1 g9_181.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_181_0.down).next 1 c9_181_1.down).next 43 S2.1.2.1.1.1.1.2.1) (by decide))

def g9_191 : PLift (gok 1 11 191 19 95 = true ∧ dok 95 ds9_191 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_191 : POK 9 1 11 191 :=
  pok (n := 1) (d := 11) (p := 191) (g := 19) (h := 95) (K := 7) (ds := ds9_191) (by decide) g9_191.down.1 g9_191.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_191_0.down).next 1 S2.1.1.1.1.1.2.1.1).next 5 S2.1.1.1.1.2.2.1.2).next 40 S2.2.2.1.2.1.2.2.2) (by decide))

def g9_193 : PLift (gok 1 11 193 5 96 = true ∧ dok 96 ds9_193 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_193 : POK 9 1 11 193 :=
  pok (n := 1) (d := 11) (p := 193) (g := 5) (h := 96) (K := 7) (ds := ds9_193) (by decide) g9_193.down.1 g9_193.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_193_0.down).next 1 S2.1.2.1.1.1.1.2.2).next 46 S2.1.1.1.2.1.2.2.2) (by decide))

def g9_197 : PLift (gok 1 11 197 3 98 = true ∧ dok 98 ds9_197 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_197 : POK 9 1 11 197 :=
  pok (n := 1) (d := 11) (p := 197) (g := 3) (h := 98) (K := 7) (ds := ds9_197) (by decide) g9_197.down.1 g9_197.down.2
    (Wk.done (((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_197_0.down).next 2 S2.1.2.1.2.1.1.1.1).next 46 S2.2.1.2.2.1.2.2.1) (by decide))

def g9_199 : PLift (gok 1 11 199 34 99 = true ∧ dok 99 ds9_199 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_199 : POK 9 1 11 199 :=
  pok (n := 1) (d := 11) (p := 199) (g := 34) (h := 99) (K := 7) (ds := ds9_199) (by decide) g9_199.down.1 g9_199.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_199_0.down).next 1 c9_199_1.down).next 1 S2.2.1.1.1.1.1.1).next 46 S2.1.1.1.2.2.2.1.2) (by decide))

def g9_211 : PLift (gok 1 11 211 29 105 = true ∧ dok 105 ds9_211 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_211 : POK 9 1 11 211 :=
  pok (n := 1) (d := 11) (p := 211) (g := 29) (h := 105) (K := 7) (ds := ds9_211) (by decide) g9_211.down.1 g9_211.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_211_0.down).next 1 c9_211_1.down).next 1 S2.1.1.2.1.1.2.1.2).next 3 S2.1.1.2.2.1.1.1.1).next 46 S2.2.2.1.1.1.2.1.1) (by decide))

def g9_223 : PLift (gok 1 11 223 5 111 = true ∧ dok 111 ds9_223 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_223 : POK 9 1 11 223 :=
  pok (n := 1) (d := 11) (p := 223) (g := 5) (h := 111) (K := 7) (ds := ds9_223) (by decide) g9_223.down.1 g9_223.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_223_0.down).next 1 c9_223_1.down).next 1 S2.1.2.2.1.2.1.2.1).next 2 S2.1.2.1.2.2.2.1.2).next 50 S2.2.1.2.1.1.1.2.1) (by decide))

def g9_227 : PLift (gok 1 11 227 2 113 = true ∧ dok 113 ds9_227 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_227 : POK 9 1 11 227 :=
  pok (n := 1) (d := 11) (p := 227) (g := 2) (h := 113) (K := 7) (ds := ds9_227) (by decide) g9_227.down.1 g9_227.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_227_0.down).next 1 c9_227_1.down).next 1 S2.1.2.2.2.1.2.1.2).next 3 S2.1.1.2.1.1.1.2.1).next 50 S2.2.1.2.2.2.2.1.2) (by decide))

def g9_229 : PLift (gok 1 11 229 7 114 = true ∧ dok 114 ds9_229 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_229 : POK 9 1 11 229 :=
  pok (n := 1) (d := 11) (p := 229) (g := 7) (h := 114) (K := 7) (ds := ds9_229) (by decide) g9_229.down.1 g9_229.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_229_0.down).next 1 S2.1.1.1.1.1.1.2.2).next 1 S2.1.2.2.2.2.1.2.2).next 54 S2.1.1.2.2.2.2.1.2) (by decide))

def g9_233 : PLift (gok 1 11 233 5 116 = true ∧ dok 116 ds9_233 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_233 : POK 9 1 11 233 :=
  pok (n := 1) (d := 11) (p := 233) (g := 5) (h := 116) (K := 7) (ds := ds9_233) (by decide) g9_233.down.1 g9_233.down.2
    (Wk.done ((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_233_0.down).next 1 c9_233_1.down).next 1 c9_233_2.down).next 1 S2.1.2.2.1.2.1.1.2).next 7 S2.1.1.1.2.1.1.2.1).next 47 S2.2.2.1.2.2.1.1.1) (by decide))

def g9_239 : PLift (gok 1 11 239 14 119 = true ∧ dok 119 ds9_239 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_239 : POK 9 1 11 239 :=
  pok (n := 1) (d := 11) (p := 239) (g := 14) (h := 119) (K := 7) (ds := ds9_239) (by decide) g9_239.down.1 g9_239.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_239_0.down).next 1 c9_239_1.down).next 2 S2.1.2.1.1.2.2.1.1).next 55 S2.1.2.1.2.2.1.1.2) (by decide))

def g9_241 : PLift (gok 1 11 241 31 120 = true ∧ dok 120 ds9_241 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_241 : POK 9 1 11 241 :=
  pok (n := 1) (d := 11) (p := 241) (g := 31) (h := 120) (K := 7) (ds := ds9_241) (by decide) g9_241.down.1 g9_241.down.2
    (Wk.done ((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_241_0.down).next 1 c9_241_1.down).next 2 S2.1.2.2.1.1.2.2.2).next 56 S2.1.2.2.1.1.2.1.2) (by decide))

def g9_251 : PLift (gok 1 11 251 11 125 = true ∧ dok 125 ds9_251 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_251 : POK 9 1 11 251 :=
  pok (n := 1) (d := 11) (p := 251) (g := 11) (h := 125) (K := 7) (ds := ds9_251) (by decide) g9_251.down.1 g9_251.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_251_0.down).next 1 c9_251_1.down).next 1 S2.2.1.1.1.1.2.1.2).next 4 S2.1.1.1.2.1.1.2.2).next 55 S2.2.2.1.1.1.1.2.2) (by decide))

def g9_257 : PLift (gok 1 11 257 7 128 = true ∧ dok 128 ds9_257 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_257 : POK 9 1 11 257 :=
  pok (n := 1) (d := 11) (p := 257) (g := 7) (h := 128) (K := 7) (ds := ds9_257) (by decide) g9_257.down.1 g9_257.down.2
    (Wk.done ((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_257_0.down).next 1 c9_257_1.down).next 1 S2.1.1.2.1.2.2.1.2).next 1 S2.2.1.1.1.2.1.1.2).next 4 S2.1.1.1.1.2.2.1.1).next 56 S2.2.1.2.2.2.2.1.1) (by decide))

def g9_263 : PLift (gok 1 11 263 19 131 = true ∧ dok 131 ds9_263 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_263 : POK 9 1 11 263 :=
  pok (n := 1) (d := 11) (p := 263) (g := 19) (h := 131) (K := 7) (ds := ds9_263) (by decide) g9_263.down.1 g9_263.down.2
    (Wk.done (((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_263_0.down).next 1 c9_263_1.down).next 1 S2.1.2.1.1.2.1.2.1).next 3 S2.1.1.1.2.2.2.2.1).next 59 S2.2.1.1.2.2.2.2.1) (by decide))

def g9_269 : PLift (gok 1 11 269 7 134 = true ∧ dok 134 ds9_269 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_269 : POK 9 1 11 269 :=
  pok (n := 1) (d := 11) (p := 269) (g := 7) (h := 134) (K := 7) (ds := ds9_269) (by decide) g9_269.down.1 g9_269.down.2
    (Wk.done ((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_269_0.down).next 1 c9_269_1.down).next 1 c9_269_2.down).next 1 S2.2.1.1.1.1.2.2.2).next 2 S2.1.2.1.1.2.2.1.2).next 61 S2.2.1.1.1.1.2.2.1) (by decide))

def g9_271 : PLift (gok 1 11 271 15 135 = true ∧ dok 135 ds9_271 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_271 : POK 9 1 11 271 :=
  pok (n := 1) (d := 11) (p := 271) (g := 15) (h := 135) (K := 7) (ds := ds9_271) (by decide) g9_271.down.1 g9_271.down.2
    (Wk.done ((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_271_0.down).next 1 c9_271_1.down).next 1 c9_271_2.down).next 1 S2.2.1.1.1.2.2.1.2).next 2 S2.1.2.2.2.1.1.2.1).next 61 S2.1.1.2.2.2.2.1.1) (by decide))

def g9_277 : PLift (gok 1 11 277 5 138 = true ∧ dok 138 ds9_277 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_277 : POK 9 1 11 277 :=
  pok (n := 1) (d := 11) (p := 277) (g := 5) (h := 138) (K := 7) (ds := ds9_277) (by decide) g9_277.down.1 g9_277.down.2
    (Wk.done (((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_277_0.down).next 1 c9_277_1.down).next 1 c9_277_2.down).next 1 S2.1.2.1.1.2.2.2.2).next 1 S2.2.1.1.2.2.1.2.1).next 2 S2.1.2.1.2.2.1.2.1).next 62 S2.1.2.2.2.2.1.1.2) (by decide))

def g9_281 : PLift (gok 1 11 281 15 140 = true ∧ dok 140 ds9_281 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_281 : POK 9 1 11 281 :=
  pok (n := 1) (d := 11) (p := 281) (g := 15) (h := 140) (K := 7) (ds := ds9_281) (by decide) g9_281.down.1 g9_281.down.2
    (Wk.done ((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_281_0.down).next 1 c9_281_1.down).next 1 c9_281_2.down).next 1 S2.1.2.2.2.1.2.2.1).next 2 S2.1.2.1.2.2.2.2.1).next 64 S2.1.1.2.2.1.2.2.2) (by decide))

def g9_283 : PLift (gok 1 11 283 18 141 = true ∧ dok 141 ds9_283 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_283 : POK 9 1 11 283 :=
  pok (n := 1) (d := 11) (p := 283) (g := 18) (h := 141) (K := 7) (ds := ds9_283) (by decide) g9_283.down.1 g9_283.down.2
    (Wk.done ((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_283_0.down).next 1 c9_283_1.down).next 1 S2.1.1.2.1.2.2.1.1).next 1 S2.2.1.1.2.2.1.1.2).next 2 S2.1.1.2.1.2.2.2.1).next 64 S2.1.2.1.2.2.1.1.1) (by decide))

def g9_293 : PLift (gok 1 11 293 2 146 = true ∧ dok 146 ds9_293 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_293 : POK 9 1 11 293 :=
  pok (n := 1) (d := 11) (p := 293) (g := 2) (h := 146) (K := 7) (ds := ds9_293) (by decide) g9_293.down.1 g9_293.down.2
    (Wk.done (((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_293_0.down).next 1 c9_293_1.down).next 1 c9_293_2.down).next 1 S2.1.2.2.1.2.1.2.2).next 2 S2.1.1.2.2.1.1.1.2).next 11 S2.1.1.1.1.2.1.2.2).next 56 S2.2.2.1.2.2.1.2.2) (by decide))

def g9_307 : PLift (gok 1 11 307 14 153 = true ∧ dok 153 ds9_307 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_307 : POK 9 1 11 307 :=
  pok (n := 1) (d := 11) (p := 307) (g := 14) (h := 153) (K := 7) (ds := ds9_307) (by decide) g9_307.down.1 g9_307.down.2
    (Wk.done ((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_307_0.down).next 1 c9_307_1.down).next 1 c9_307_2.down).next 1 S2.1.2.1.2.1.2.2.1).next 1 S2.1.2.2.2.2.2.2.1).next 2 S2.1.2.2.1.2.2.1.2).next 13 S2.1.1.1.1.1.2.2.1).next 56 S2.2.2.2.1.1.2.1.1) (by decide))

def g9_311 : PLift (gok 1 11 311 17 155 = true ∧ dok 155 ds9_311 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_311 : POK 9 1 11 311 :=
  pok (n := 1) (d := 11) (p := 311) (g := 17) (h := 155) (K := 7) (ds := ds9_311) (by decide) g9_311.down.1 g9_311.down.2
    (Wk.done ((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_311_0.down).next 1 c9_311_1.down).next 1 c9_311_2.down).next 1 c9_311_3.down).next 1 S2.1.2.1.2.1.2.2.2).next 1 S2.1.2.2.1.1.1.2.2).next 3 S2.1.1.1.2.2.1.2.1).next 68 S2.1.2.1.1.2.1.2.2) (by decide))

def g9_313 : PLift (gok 1 11 313 21 156 = true ∧ dok 156 ds9_313 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_313 : POK 9 1 11 313 :=
  pok (n := 1) (d := 11) (p := 313) (g := 21) (h := 156) (K := 7) (ds := ds9_313) (by decide) g9_313.down.1 g9_313.down.2
    (Wk.done (((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_313_0.down).next 1 c9_313_1.down).next 1 c9_313_2.down).next 1 c9_313_3.down).next 1 S2.1.1.1.2.1.1.1.2).next 1 S2.2.1.1.2.2.2.1.1).next 2 S2.1.1.2.1.2.2.2.2).next 5 S2.1.1.2.2.2.1.1.2).next 65 S2.2.1.2.2.2.1.2.1) (by decide))

def g9_317 : PLift (gok 1 11 317 2 158 = true ∧ dok 158 ds9_317 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_317 : POK 9 1 11 317 :=
  pok (n := 1) (d := 11) (p := 317) (g := 2) (h := 158) (K := 7) (ds := ds9_317) (by decide) g9_317.down.1 g9_317.down.2
    (Wk.done ((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_317_0.down).next 1 c9_317_1.down).next 1 c9_317_2.down).next 1 S2.1.2.2.1.1.1.2.1).next 1 S2.2.1.1.1.1.1.2.2).next 2 S2.1.1.2.1.2.1.2.1).next 8 S2.1.1.1.2.1.1.1.1).next 64 S2.2.2.1.1.2.1.2.2) (by decide))

def g9_337 : PLift (gok 1 11 337 19 168 = true ∧ dok 168 ds9_337 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_337 : POK 9 1 11 337 :=
  pok (n := 1) (d := 11) (p := 337) (g := 19) (h := 168) (K := 7) (ds := ds9_337) (by decide) g9_337.down.1 g9_337.down.2
    (Wk.done (((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_337_0.down).next 1 c9_337_1.down).next 1 c9_337_2.down).next 1 c9_337_3.down).next 1 S2.1.1.1.2.1.2.1.1).next 1 S2.1.2.2.2.2.2.1.2).next 2 S2.1.1.2.2.2.1.2.2).next 5 S2.1.1.2.1.2.1.2.2).next 71 S2.2.1.2.1.2.2.1.1) (by decide))

def g9_347 : PLift (gok 1 11 347 7 173 = true ∧ dok 173 ds9_347 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_347 : POK 9 1 11 347 :=
  pok (n := 1) (d := 11) (p := 347) (g := 7) (h := 173) (K := 7) (ds := ds9_347) (by decide) g9_347.down.1 g9_347.down.2
    (Wk.done ((((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_347_0.down).next 1 c9_347_1.down).next 1 c9_347_2.down).next 1 c9_347_3.down).next 1 c9_347_4.down).next 1 S2.2.1.1.1.2.1.2.1).next 1 S2.2.1.2.1.1.2.2.1).next 2 S2.1.1.2.1.2.1.1.1).next 6 S2.1.1.1.2.2.1.2.2).next 71 S2.2.1.2.2.1.2.1.1) (by decide))

def g9_349 : PLift (gok 1 11 349 7 174 = true ∧ dok 174 ds9_349 = true) := ⟨by decide +kernel, by decide +kernel⟩
theorem p9_349 : POK 9 1 11 349 :=
  pok (n := 1) (d := 11) (p := 349) (g := 7) (h := 174) (K := 7) (ds := ds9_349) (by decide) g9_349.down.1 g9_349.down.2
    (Wk.done (((((((((Wk.next 1 (Wk.start _ _ _ _ _ _ _) c9_349_0.down).next 1 c9_349_1.down).next 1 c9_349_2.down).next 1 c9_349_3.down).next 1 S2.1.1.2.1.2.1.1.2).next 1 S2.2.1.1.2.1.1.2.1).next 2 S2.1.1.1.2.2.2.2.2).next 3 S2.1.2.1.1.1.2.2.2).next 76 S2.1.2.2.2.2.1.2.1) (by decide))

theorem L3 : LR 3 (((6 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) := by
  refine step (ℓ := 6) (δ₁ := 1 / 3) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3]
    [29, 37] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact p3_29
    · exact p3_37

theorem L4 : LR 4 (((39 : ℕ) : ℝ) / ((200 : ℕ) : ℝ)) := by
  refine step (ℓ := 12) (δ₁ := 6 / 25) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3, 5]
    [41, 61, 71, 97, 107] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact p4_41
    · exact p4_61
    · exact p4_71
    · exact p4_97
    · exact p4_107

theorem L5 : LR 5 (((161 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) := by
  refine step (ℓ := 15) (δ₁ := 39 / 200) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3, 5]
    [31, 37, 61, 67, 73, 79, 83, 97, 103, 109] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p5_31
    · exact p5_37
    · exact p5_61
    · exact p5_67
    · exact p5_73
    · exact p5_79
    · exact p5_83
    · exact p5_97
    · exact p5_103
    · exact p5_109

theorem L6 : LR 6 (((277 : ℕ) : ℝ) / ((2000 : ℕ) : ℝ)) := by
  refine step (ℓ := 23) (δ₁ := 161 / 1000) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [4, 3, 5, 7]
    [71, 79, 97, 101, 107, 113, 127, 137, 139, 149, 151, 157, 163, 167, 173, 179] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p6_71
    · exact p6_79
    · exact p6_97
    · exact p6_101
    · exact p6_107
    · exact p6_113
    · exact p6_127
    · exact p6_137
    · exact p6_139
    · exact p6_149
    · exact p6_151
    · exact p6_157
    · exact p6_163
    · exact p6_167
    · exact p6_173
    · exact p6_179

theorem L7 : LR 7 (((121 : ℕ) : ℝ) / ((1000 : ℕ) : ℝ)) := by
  refine step (ℓ := 29) (δ₁ := 277 / 2000) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [8, 3, 5, 7]
    [97, 103, 107, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
    · exact L6.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p7_97
    · exact p7_103
    · exact p7_107
    · exact p7_113
    · exact p7_127
    · exact p7_131
    · exact p7_137
    · exact p7_139
    · exact p7_149
    · exact p7_151
    · exact p7_157
    · exact p7_163
    · exact p7_167
    · exact p7_173
    · exact p7_179
    · exact p7_181
    · exact p7_191
    · exact p7_193
    · exact p7_197
    · exact p7_199
    · exact p7_211
    · exact p7_223
    · exact p7_227
    · exact p7_229

theorem L8 : LR 8 (((131 : ℕ) : ℝ) / ((1250 : ℕ) : ℝ)) := by
  refine step (ℓ := 31) (δ₁ := 121 / 1000) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [8, 9, 5, 7]
    [109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 281, 283] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
    · exact L6.mono (by norm_num)
    · exact L7.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p8_109
    · exact p8_113
    · exact p8_127
    · exact p8_131
    · exact p8_137
    · exact p8_139
    · exact p8_149
    · exact p8_151
    · exact p8_157
    · exact p8_163
    · exact p8_167
    · exact p8_173
    · exact p8_179
    · exact p8_181
    · exact p8_191
    · exact p8_193
    · exact p8_197
    · exact p8_199
    · exact p8_211
    · exact p8_223
    · exact p8_227
    · exact p8_229
    · exact p8_233
    · exact p8_239
    · exact p8_241
    · exact p8_251
    · exact p8_257
    · exact p8_263
    · exact p8_269
    · exact p8_271
    · exact p8_281
    · exact p8_283

theorem L9 : LR 9 (((1 : ℕ) : ℝ) / ((11 : ℕ) : ℝ)) := by
  refine step (ℓ := 36) (δ₁ := 131 / 1250) (by decide) (by decide) (by decide) (by decide) (by norm_num) ?_ [8, 9, 5, 7, 11]
    [97, 103, 107, 109, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 337, 347, 349] (by decide) ?_ (by decide +kernel) (by decide +kernel)
  · intro m h1 h2
    interval_cases m
    · exact LR_one.mono (by norm_num)
    · exact LR_two.mono (by norm_num)
    · exact L3.mono (by norm_num)
    · exact L4.mono (by norm_num)
    · exact L5.mono (by norm_num)
    · exact L6.mono (by norm_num)
    · exact L7.mono (by norm_num)
    · exact L8.mono (by norm_num)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p9_97
    · exact p9_103
    · exact p9_107
    · exact p9_109
    · exact p9_127
    · exact p9_131
    · exact p9_137
    · exact p9_139
    · exact p9_149
    · exact p9_151
    · exact p9_157
    · exact p9_163
    · exact p9_167
    · exact p9_173
    · exact p9_179
    · exact p9_181
    · exact p9_191
    · exact p9_193
    · exact p9_197
    · exact p9_199
    · exact p9_211
    · exact p9_223
    · exact p9_227
    · exact p9_229
    · exact p9_233
    · exact p9_239
    · exact p9_241
    · exact p9_251
    · exact p9_257
    · exact p9_263
    · exact p9_269
    · exact p9_271
    · exact p9_277
    · exact p9_281
    · exact p9_283
    · exact p9_293
    · exact p9_307
    · exact p9_311
    · exact p9_313
    · exact p9_317
    · exact p9_337
    · exact p9_347
    · exact p9_349

end LW

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro r h5 h9 u hu hm _ _ _ _
  interval_cases r
  · exact LW.L5.mono (by norm_num) u hu hm
  · exact LW.L6.mono (by norm_num) u hu hm
  · exact LW.L7.mono (by norm_num) u hu hm
  · exact LW.L8.mono (by norm_num) u hu hm
  · exact LW.L9.mono (by norm_num) u hu hm
