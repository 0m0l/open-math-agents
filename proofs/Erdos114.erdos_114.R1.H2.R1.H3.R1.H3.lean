import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
import Mathlib

/-!
Proof of Erdos114.erdos_114.R1.H2.R1.H3.R1.H3 (Critical-Point Confinement via Polynomial Rouche)

We prove `OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H3` (Step 4 of Proposition `prop:finite-line`
in Teng Zhang, arXiv:2611.12830): comparing `G'` against `n * B_a` on the circle `‖z‖ = r`,
where `B_a(z) = z ^ (k - 1) * ∏ i, (z - a * ξ i)` has all `n - 1` roots strictly inside `‖w‖ < r`.
-/

namespace OMA.Erdos114R1H3R1H3

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal Real

/- Section 1: Elementary Symmetric Polynomials and Maclaurin Root-Mean Bound -/

private lemma esymm_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    0 ≤ ∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i :=
  Finset.sum_nonneg fun _ ht =>
    Finset.prod_nonneg fun i hi => ha i ((Finset.mem_powersetCard.mp ht).1 hi)

private lemma esymm_insert_succ_ring {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → R) {i : ι} (hi : i ∉ s) (k : ℕ) :
    (∑ t ∈ (insert i s).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (∑ t ∈ s.powersetCard (k + 1), ∏ l ∈ t, a l) +
        a i * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hnot : i ∉ u := fun h => hi ((Finset.mem_powersetCard.mp hu1).1 h)
    rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
    exact hnot (Finset.mem_insert_self i t)
  rw [Finset.powersetCard_succ_insert hi, show k.succ = k + 1 from rfl,
    Finset.sum_union hdisj, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hit : i ∉ t := fun h => hi ((Finset.mem_powersetCard.mp ht).1 h)
    exact Finset.prod_insert hit
  · intro t₁ ht₁ t₂ ht₂ heq
    have hit₁ : i ∉ t₁ := fun h => hi ((Finset.mem_powersetCard.mp ht₁).1 h)
    have hit₂ : i ∉ t₂ := fun h => hi ((Finset.mem_powersetCard.mp ht₂).1 h)
    have h1 := congrArg (fun u : Finset ι => u.erase i) heq
    simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h1

private lemma esymm_erase_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      (((s.card - k : ℕ) : ℝ)) * ∑ t ∈ s.powersetCard k, ∏ l ∈ t, a l := by
  have h1 : ∀ i ∈ s,
      (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ t ∈ s.powersetCard k, if i ∉ t then ∏ l ∈ t, a l else 0 := by
    intro i _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext t
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
      exact ⟨fun ⟨⟨hts, hit⟩, hc⟩ => ⟨⟨hts, hc⟩, hit⟩,
             fun ⟨⟨hts, hc⟩, hit⟩ => ⟨⟨hts, hit⟩, hc⟩⟩
    · intros; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
  have hfil : s.filter (fun i => i ∉ t) = s \ t := by ext i; simp [Finset.mem_sdiff]
  have hsub : (∑ x ∈ s, if x ∉ t then ∏ l ∈ t, a l else 0) =
      ((s \ t).card : ℝ) * ∏ l ∈ t, a l := by
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]
  rw [hsub, Finset.card_sdiff, Finset.inter_eq_left.mpr hts, htc]

private lemma esymm_weighted_erase_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, a i * ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ((k + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l := by
  have h1 : ∀ i ∈ s,
      a i * (∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l) =
      ∑ u ∈ s.powersetCard (k + 1), if i ∈ u then ∏ l ∈ u, a l else 0 := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ => insert i t) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp ht
      have hit : i ∉ t := (Finset.subset_erase.mp hts).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hi (Finset.subset_erase.mp hts).1,
        by rw [Finset.card_insert_of_notMem hit, htc]⟩, Finset.mem_insert_self i t⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hit₁ : i ∉ t₁ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₁).1).2
      have hit₂ : i ∉ t₂ := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht₂).1).2
      have h' := congrArg (fun u : Finset ι => u.erase i) heq
      simpa [Finset.erase_insert hit₁, Finset.erase_insert hit₂] using h'
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hu
      obtain ⟨⟨hus, huc⟩, hiu⟩ := hu
      refine ⟨u.erase i, ?_, Finset.insert_erase hiu⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase i hus, by rw [Finset.card_erase_of_mem hiu, huc]; omega⟩
    · intro t ht
      have hit : i ∉ t := (Finset.subset_erase.mp (Finset.mem_powersetCard.mp ht).1).2
      rw [Finset.prod_insert hit]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  obtain ⟨hus, huc⟩ := Finset.mem_powersetCard.mp hu
  have hsub : (∑ i ∈ s, if i ∈ u then ∏ l ∈ u, a l else 0) =
      (u.card : ℝ) * ∏ l ∈ u, a l := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hus,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsub, huc]

private lemma esymm_erase_diff {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    (∑ t ∈ (s.erase i).powersetCard (k + 1), ∏ l ∈ t, a l) -
      (∑ t ∈ (s.erase j).powersetCard (k + 1), ∏ l ∈ t, a l) =
      (a j - a i) * ∑ t ∈ ((s.erase i).erase j).powersetCard k, ∏ l ∈ t, a l := by
  have hji : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have hij' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have h1 := esymm_insert_succ_ring ((s.erase i).erase j) a (Finset.notMem_erase j (s.erase i)) k
  have h2 := esymm_insert_succ_ring ((s.erase j).erase i) a (Finset.notMem_erase i (s.erase j)) k
  rw [Finset.insert_erase hji] at h1
  rw [Finset.insert_erase hij', Finset.erase_right_comm] at h2
  linear_combination h1 - h2

private lemma esymm_mean_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) (hk : k ≤ s.card) :
    (∑ t ∈ s.powersetCard k, ∏ i ∈ t, a i) ≤
      (s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ s.card := by omega
    have hkR : (k : ℝ) ≤ s.card := Nat.cast_le.mpr hk'
    have hi := ih hk'
    let e : ι → ℝ := fun i => ∑ t ∈ (s.erase i).powersetCard k, ∏ l ∈ t, a l
    have hp : ∀ i ∈ s, ∀ j ∈ s, (a i - a j) * (e i - e j) ≤ 0 := by
      intro i his j hjs
      by_cases hij : i = j
      · subst hij; simp
      · cases k with
        | zero => simp [e]
        | succ k' =>
          dsimp only [e]
          rw [esymm_erase_diff s a his hjs hij k']
          have hnn := esymm_nonneg ((s.erase i).erase j) a
            (fun l hl => ha l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))) k'
          nlinarith [mul_nonneg (sq_nonneg (a i - a j)) hnn]
    have hsum_pair : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) * (e i - e j)) ≤ 0 :=
      Finset.sum_nonpos fun i his => Finset.sum_nonpos fun j hjs => hp i his j hjs
    have hexpand : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) * (e i - e j)) =
        2 * (s.card : ℝ) * (∑ i ∈ s, a i * e i) - 2 * (∑ i ∈ s, a i) * (∑ i ∈ s, e i) := by
      have hsub : ∀ i ∈ s, (∑ j ∈ s, (a i - a j) * (e i - e j)) =
          (s.card : ℝ) * (a i * e i) - a i * (∑ j ∈ s, e j) -
            e i * (∑ j ∈ s, a j) + (∑ j ∈ s, a j * e j) := by
        intro i _
        have hlin : ∀ j : ι, (a i - a j) * (e i - e j) =
            a i * e i - a i * e j - e i * a j + a j * e j := fun _ => by ring
        simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
      ring
    have hcheb : (s.card : ℝ) * (∑ i ∈ s, a i * e i) ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, e i) := by
      linarith
    dsimp only [e] at hcheb
    rw [esymm_weighted_erase_sum, esymm_erase_sum] at hcheb
    have hsub_cast : (((s.card - k : ℕ) : ℝ)) = (s.card : ℝ) - k := Nat.cast_sub hk'
    rw [hsub_cast] at hcheb
    have hchoose : ((k : ℝ) + 1) * (s.card.choose (k + 1) : ℝ) =
        ((s.card : ℝ) - k) * (s.card.choose k : ℝ) := by
      have hc := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq s.card k)
      push_cast [Nat.cast_sub hk'] at hc
      linarith
    have hstep : (s.card : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ u ∈ s.powersetCard (k + 1), ∏ l ∈ u, a l) ≤
        ((s.card : ℝ) - k) * (∑ i ∈ s, a i) *
          ((s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k) := by
      have hnn : 0 ≤ ((s.card : ℝ) - k) * (∑ i ∈ s, a i) :=
        mul_nonneg (by linarith) hS
      have hm := mul_le_mul_of_nonneg_left hi hnn
      linarith
    have hrhs : ((s.card : ℝ) - k) * (∑ i ∈ s, a i) *
        ((s.card.choose k : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k) =
        (s.card : ℝ) * ((k : ℝ) + 1) *
          ((s.card.choose (k + 1) : ℝ) * ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ (k + 1)) := by
      rw [pow_succ]
      have h1 : (s.card : ℝ) * ((k : ℝ) + 1) *
          ((s.card.choose (k + 1) : ℝ) * (((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k *
            ((∑ i ∈ s, a i) / (s.card : ℝ)))) =
          (((k : ℝ) + 1) * (s.card.choose (k + 1) : ℝ)) * (∑ i ∈ s, a i) *
            ((∑ i ∈ s, a i) / (s.card : ℝ)) ^ k := by field_simp
      rw [h1, hchoose]; ring
    have hpos : 0 < (s.card : ℝ) * ((k : ℝ) + 1) := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    push_cast at hstep
    nlinarith

private lemma monic_coeff_eq_powersetCard {m : ℕ} (p : ℂ[X]) (hp : p.Monic) (_hdeg : p.natDegree = m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots) (j : ℕ) (hj : j ≤ m) :
    p.coeff (m - j) = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, (-ξ i) := by
  have hfac : p = ∏ i : Fin m, (X - C (ξ i)) := by
    have hs := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp
    rw [← hξ, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] at hs
    exact hs
  rw [hfac]
  have hexp : (∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-ξ i) + X)) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        C (∏ i ∈ t, (-ξ i)) * X ^ (m - t.card) := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    have hcard : ((Finset.univ : Finset (Fin m)) \ t).card = m - t.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [← map_prod C, Finset.prod_const, hcard]
  have hrew : (∏ i : Fin m, (X - C (ξ i))) =
      ∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-ξ i) + X) := by
    apply Finset.prod_congr rfl
    intro i _; rw [map_neg, sub_eq_add_neg, add_comm]
  rw [hrew, hexp, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_powersetCard]
    have htle : t.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ t
    omega
  · intros; rfl

private lemma monic_coeff_root_mean_bound {m : ℕ} (hm : 0 < m) (p : ℂ[X]) (hp : p.Monic)
    (hdeg : p.natDegree = m) (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = p.roots)
    (j : ℕ) (hj : j ≤ m) :
    ‖p.coeff (m - j)‖ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j := by
  rw [monic_coeff_eq_powersetCard p hp hdeg ξ hξ j hj]
  have hs : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  calc ‖∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, (-ξ i)‖
      ≤ ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ‖∏ i ∈ t, (-ξ i)‖ := norm_sum_le _ _
    _ = ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, ‖ξ i‖ := by
        apply Finset.sum_congr rfl
        intro t _; rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => norm_neg (ξ i)
    _ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j := by
        simpa [Fintype.card_fin] using
          esymm_mean_bound (Finset.univ : Finset (Fin m)) hs (fun i => ‖ξ i‖)
            (fun i _ => norm_nonneg _) j (by simpa [Fintype.card_fin] using hj)

/- Section 2: Polynomial Rouche Theorem -/

/-- Logarithmic derivative circle integral of a complex polynomial `P` with no roots on `sphere 0 r`
equals `2 * π * I * (count of roots of P in ball 0 r)`. -/
private lemma poly_log_deriv_circleIntegral {r : ℝ} (hr : 0 < r) (P : ℂ[X])
    (hne : ∀ z ∈ Metric.sphere (0 : ℂ) r, P.eval z ≠ 0) :
    (∮ z in C((0 : ℂ), r), P.derivative.eval z / P.eval z) =
      (2 * Real.pi * Complex.I) * ((P.roots.filter (fun w => ‖w‖ < r)).card : ℂ) := by
  have hP0 : P ≠ 0 := by
    intro h0
    have hmem : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
      simp [Complex.norm_real, abs_of_pos hr]
    exact hne (r : ℂ) hmem (by simp [h0])
  have hsp : P = C P.leadingCoeff * (P.roots.map fun a => X - C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlogderiv : ∀ z : ℂ, P.eval z ≠ 0 →
      P.derivative.eval z / P.eval z = (P.roots.map fun a => (z - a)⁻¹).sum := by
    intro z hz
    have haux : ∀ s : Multiset ℂ, (∀ a ∈ s, z ≠ a) →
        (s.map fun a => X - C a).prod.derivative.eval z / (s.map fun a => X - C a).prod.eval z =
        (s.map fun a => (z - a)⁻¹).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne_s
        have hza : z - a ≠ 0 := sub_ne_zero.mpr (hne_s a (Multiset.mem_cons_self a s))
        have hprod_ne : (s.map fun b => X - C b).prod.eval z ≠ 0 := by
          rw [Polynomial.eval_multiset_prod]
          intro h0
          rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
          obtain ⟨p, hp, hp0⟩ := h0
          obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hp
          simp only [eval_sub, eval_X, eval_C] at hp0
          exact hne_s b (Multiset.mem_cons_of_mem hb) (sub_eq_zero.mp hp0)
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          one_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
          Multiset.map_cons, Multiset.sum_cons, ← ih (fun b hb => hne_s b (Multiset.mem_cons_of_mem hb))]
        field_simp [hza, hprod_ne]
    have hne_roots : ∀ a ∈ P.roots, z ≠ a := by
      intro a ha hza; subst hza
      exact hz ((Polynomial.mem_roots hP0).mp ha)
    conv_lhs => rw [hsp]
    rw [Polynomial.derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C,
      mul_div_mul_left _ _ hlead_ne]
    exact haux P.roots hne_roots
  have hcongr : (∮ z in C((0 : ℂ), r), P.derivative.eval z / P.eval z) =
      ∮ z in C((0 : ℂ), r), (P.roots.map fun a => (z - a)⁻¹).sum := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    exact hlogderiv z (hne z hz)
  rw [hcongr]
  have hint_term : ∀ a ∈ P.roots,
      CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 r ∧
      (∮ z in C((0 : ℂ), r), (z - a)⁻¹) = if ‖a‖ < r then 2 * Real.pi * Complex.I else 0 := by
    intro a ha
    have ha_ne_r : ‖a‖ ≠ r := by
      intro heq
      have ha_sph : a ∈ Metric.sphere (0 : ℂ) r := by simp [heq]
      exact hne a ha_sph ((Polynomial.mem_roots hP0).mp ha)
    have hci : CircleIntegrable (fun z : ℂ => (z - a)⁻¹) 0 r := by
      have hcont : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (Metric.sphere (0 : ℂ) r) :=
        (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by
          intro h0
          have hza : z = a := sub_eq_zero.mp h0
          rw [hza] at hz
          exact ha_ne_r (by simpa [Metric.mem_sphere] using hz)
      exact hcont.circleIntegrable hr.le
    refine ⟨hci, ?_⟩
    rcases lt_or_gt_of_ne ha_ne_r with hlt | hgt
    · rw [if_pos hlt]
      exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball] using hlt)
    · rw [if_neg (not_lt.mpr hgt.le)]
      have hdiff : DiffContOnCl ℂ (fun z : ℂ => (z - a)⁻¹) (Metric.ball 0 r) := by
        have hcl : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.closedBall 0 r := Metric.closure_ball_subset_closedBall
        refine DifferentiableOn.diffContOnCl ?_
        intro z hz
        have hza : z - a ≠ 0 := by
          intro h0
          have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hcl hz
          have : z = a := sub_eq_zero.mp h0
          rw [this] at hz_le; linarith
        exact ((differentiableAt_id.sub (differentiableAt_const a)).inv hza).differentiableWithinAt
      exact hdiff.circleIntegral_eq_zero hr.le
  have hci_sum : ∀ t : Multiset ℂ, (∀ b ∈ t, b ∈ P.roots) →
      CircleIntegrable (fun z : ℂ => (t.map fun b => (z - b)⁻¹).sum) 0 r := by
    intro t
    induction t using Multiset.induction_on with
    | empty => intro _; simp [circleIntegrable_const]
    | cons b t iht =>
      intro ht
      have hb := (hint_term b (ht b (Multiset.mem_cons_self b t))).1
      have hts := iht (fun c hc => ht c (Multiset.mem_cons_of_mem hc))
      have heq : (fun z : ℂ => ((b ::ₘ t).map fun c => (z - c)⁻¹).sum) =
          (fun z : ℂ => (z - b)⁻¹) + (fun z : ℂ => (t.map fun c => (z - c)⁻¹).sum) := by
        ext z; simp [Multiset.map_cons, Multiset.sum_cons]
      rw [heq]; exact hb.add hts
  have hsum_int : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∈ P.roots) →
      (∮ z in C((0 : ℂ), r), (s.map fun a => (z - a)⁻¹).sum) =
        (2 * Real.pi * Complex.I) * ((s.filter (fun w => ‖w‖ < r)).card : ℂ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.filter_zero, Multiset.card_zero,
        Nat.cast_zero, mul_zero]
      simp [circleIntegral]
    | cons a s ih =>
      intro hs
      have ha := hint_term a (hs a (Multiset.mem_cons_self a s))
      have hs_ci := hci_sum s (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      have heq_fn : (fun z : ℂ => ((a ::ₘ s).map fun b => (z - b)⁻¹).sum) =
          (fun z => (z - a)⁻¹ + (s.map fun b => (z - b)⁻¹).sum) := by
        ext z; simp [Multiset.map_cons, Multiset.sum_cons]
      rw [heq_fn, circleIntegral.integral_add ha.1 hs_ci, ha.2,
        ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)), Multiset.filter_cons]
      split_ifs with hlt
      · simp [Multiset.card_cons]; ring
      · simp
  exact hsum_int P.roots (fun _ h => h)

/-- Polynomial Rouche theorem: if `‖P_T(z)‖ < ‖P_Q(z)‖` for all `z ∈ sphere 0 r` (`r > 0`),
then `P_Q + P_T` and `P_Q` have the same number of roots (with multiplicity) in `ball 0 r`. -/
private lemma poly_rouche_roots_card_eq {r : ℝ} (hr : 0 < r) (P_Q P_T : ℂ[X])
    (hdom : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖P_T.eval z‖ < ‖P_Q.eval z‖) :
    ((P_Q + P_T).roots.filter (fun w => ‖w‖ < r)).card =
      (P_Q.roots.filter (fun w => ‖w‖ < r)).card := by
  let P : ℝ → ℂ[X] := fun t => P_Q + C (t : ℂ) * P_T
  have hP_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : ℂ) r, (P t).eval z ≠ 0 := by
    intro t ht z hz
    have hlt := hdom z hz
    have htri : ‖P_Q.eval z‖ - ‖(t : ℂ) * P_T.eval z‖ ≤ ‖(P t).eval z‖ := by
      have : (P t).eval z = P_Q.eval z + (t : ℂ) * P_T.eval z := by simp [P]
      rw [this]
      calc ‖P_Q.eval z‖ - ‖(t : ℂ) * P_T.eval z‖
          = ‖P_Q.eval z‖ - ‖-((t : ℂ) * P_T.eval z)‖ := by rw [norm_neg]
        _ ≤ ‖P_Q.eval z - (-((t : ℂ) * P_T.eval z))‖ := norm_sub_norm_le _ _
        _ = ‖P_Q.eval z + (t : ℂ) * P_T.eval z‖ := by rw [sub_neg_eq_add]
    have ht_le : ‖(t : ℂ) * P_T.eval z‖ ≤ ‖P_T.eval z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hpos : 0 < ‖(P t).eval z‖ := by linarith
    exact norm_pos_iff.mp hpos
  let I : ℝ → ℂ := fun t =>
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C((0 : ℂ), r), (P t).derivative.eval z / (P t).eval z)
  have hI_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      I t = (((P t).roots.filter (fun w => ‖w‖ < r)).card : ℂ) := by
    intro t ht
    dsimp only [I]
    rw [poly_log_deriv_circleIntegral hr (P t) (hP_ne t ht)]
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_pos.ne', Complex.I_ne_zero]
    field_simp [h2piI]
  have hI_cont : ContinuousOn I (Set.Icc (0 : ℝ) 1) := by
    have hcont_joint : ContinuousOn (fun p : ℝ × ℂ => (P p.1).derivative.eval p.2 / (P p.1).eval p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) r) := by
      have hc1 : Continuous (fun p : ℝ × ℂ => (P p.1).derivative.eval p.2) := by
        have : (fun p : ℝ × ℂ => (P p.1).derivative.eval p.2) =
            fun p => P_Q.derivative.eval p.2 + (p.1 : ℂ) * P_T.derivative.eval p.2 := by
          ext p; simp [P]
        rw [this]
        exact (P_Q.derivative.continuous.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul (P_T.derivative.continuous.comp continuous_snd))
      have hc2 : Continuous (fun p : ℝ × ℂ => (P p.1).eval p.2) := by
        have : (fun p : ℝ × ℂ => (P p.1).eval p.2) =
            fun p => P_Q.eval p.2 + (p.1 : ℂ) * P_T.eval p.2 := by
          ext p; simp [P]
        rw [this]
        exact (P_Q.continuous.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul (P_T.continuous.comp continuous_snd))
      exact hc1.continuousOn.div hc2.continuousOn fun p hp => hP_ne p.1 hp.1 p.2 hp.2
    have hK_sph : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
    have hK_prod : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) r) :=
      isCompact_Icc.prod hK_sph
    have huc := hK_prod.uniformContinuousOn_of_continuous hcont_joint
    refine ContinuousOn.mul continuousOn_const fun t₀ ht₀ => ?_
    rw [Metric.continuousWithinAt_iff]
    have htend : Tendsto (fun t => ∮ z in C((0 : ℂ), r), (P t).derivative.eval z / (P t).eval z)
        (𝓝[Set.Icc (0 : ℝ) 1] t₀)
        (𝓝 (∮ z in C((0 : ℂ), r), (P t₀).derivative.eval z / (P t₀).eval z)) := by
      have hunif : TendstoUniformlyOn
          (fun t z => (P t).derivative.eval z / (P t).eval z)
          (fun z => (P t₀).derivative.eval z / (P t₀).eval z)
          (𝓝[Set.Icc (0 : ℝ) 1] t₀) (Metric.sphere (0 : ℂ) r) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨δ, hδpos, fun t ht_dist ht_mem z hz => ?_⟩
        have hpd : dist (t₀, z) (t, z) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
          exact ht_dist
        exact hδ (t₀, z) ⟨ht₀, hz⟩ (t, z) ⟨ht_mem, hz⟩ hpd
      have hca : ∀ᶠ t in 𝓝[Set.Icc (0 : ℝ) 1] t₀,
          ContinuousOn (fun z => (P t).derivative.eval z / (P t).eval z) (Metric.sphere (0 : ℂ) r) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hcont_joint.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨ht, hz⟩
      exact hunif.tendsto_circleIntegral_of_continuousOn hr.le hca
    exact Metric.continuousWithinAt_iff.mp htend
  have hI_const : I 1 = I 0 := by
    have hdiscr : ∀ t ∈ Set.Icc (0 : ℝ) 1, I t = I 0 ∨ 1 ≤ ‖I t - I 0‖ := by
      intro t ht
      rw [hI_eq t ht, hI_eq 0 ⟨le_rfl, zero_le_one⟩]
      by_cases heq : ((P t).roots.filter (fun w => ‖w‖ < r)).card =
          ((P 0).roots.filter (fun w => ‖w‖ < r)).card
      · exact Or.inl (by rw [heq])
      · right
        set a := ((P t).roots.filter (fun w => ‖w‖ < r)).card
        set b := ((P 0).roots.filter (fun w => ‖w‖ < r)).card
        have hdiff : ‖(a : ℂ) - (b : ℂ)‖ = |(a : ℝ) - (b : ℝ)| := by
          rw [show (a : ℂ) - (b : ℂ) = (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
        rw [hdiff]
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
    let f : Set.Icc (0 : ℝ) 1 → ℂ := fun t => I t.1
    have hf_cont : Continuous f := hI_cont.domRestrict
    have hU_open : IsOpen {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} :=
      isOpen_lt ((hf_cont.sub continuous_const).norm) continuous_const
    have hU_closed : IsClosed {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ ≤ 1 / 2} :=
      isClosed_le ((hf_cont.sub continuous_const).norm) continuous_const
    have hU_eq : {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} =
        {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ ≤ 1 / 2} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      rcases hdiscr t.1 t.2 with heq | hge
      · simp [f, heq]
      · constructor <;> intro h <;> linarith
    have hclopen : IsClopen {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} :=
      ⟨hU_eq ▸ hU_closed, hU_open⟩
    have hconn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hne : ({t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2}).Nonempty :=
      ⟨⟨0, le_rfl, zero_le_one⟩, by simp [f]⟩
    have hall := hclopen.eq_univ hne
    have h1_mem : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈
        {t : Set.Icc (0 : ℝ) 1 | ‖f t - I 0‖ < 1 / 2} := by rw [hall]; trivial
    rcases hdiscr 1 ⟨zero_le_one, le_rfl⟩ with heq | hge
    · exact heq
    · exfalso; exact absurd h1_mem (by simp [f]; linarith)
  rw [hI_eq 1 ⟨zero_le_one, le_rfl⟩, hI_eq 0 ⟨le_rfl, zero_le_one⟩] at hI_const
  have hcard_eq : ((P 1).roots.filter (fun w => ‖w‖ < r)).card =
      ((P 0).roots.filter (fun w => ‖w‖ < r)).card := by exact_mod_cast hI_const
  have hP1 : P 1 = P_Q + P_T := by simp [P]
  have hP0 : P 0 = P_Q := by simp [P]
  rw [hP1, hP0] at hcard_eq
  exact hcard_eq

/- Section 3: Algebraic Identities for `P`, `G_high'`, and `B_a` -/

private lemma desc_choose_nat_id {n k j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : j ≤ n - k) :
    n * (n - 1).choose j * (n - j).descFactorial k =
      (n - j) * (n - k).choose j * n.descFactorial k := by
  let m := n - k
  have h1 : n.descFactorial k * m.factorial = n.factorial := by
    rw [mul_comm]; exact Nat.factorial_mul_descFactorial hkn
  have h2 : (n - j).descFactorial k * (m - j).factorial = (n - j).factorial := by
    have hkj : k ≤ n - j := by omega
    have hsub : n - j - k = m - j := by omega
    rw [← hsub, mul_comm]
    exact Nat.factorial_mul_descFactorial hkj
  have h3 : (n - 1).choose j * j.factorial * (n - 1 - j).factorial = (n - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h4 : m.choose j * j.factorial * (m - j).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have h5 : n * (n - 1).factorial = n.factorial := by
    cases n with
    | zero => omega
    | succ n' => simpa using (Nat.factorial_succ n').symm
  have h6 : (n - j) * (n - 1 - j).factorial = (n - j).factorial := by
    have hpos : 1 ≤ n - j := by omega
    have hsub : n - 1 - j = (n - j) - 1 := by omega
    rw [hsub]
    cases h : n - j with
    | zero => omega
    | succ d => simpa using (Nat.factorial_succ d).symm
  have hpos_fac : 0 < j.factorial * (m - j).factorial * (n - 1 - j).factorial * m.factorial := by
    positivity
  apply Nat.eq_of_mul_eq_mul_right hpos_fac
  calc n * (n - 1).choose j * (n - j).descFactorial k *
        (j.factorial * (m - j).factorial * (n - 1 - j).factorial * m.factorial)
      = (n * ((n - 1).choose j * j.factorial * (n - 1 - j).factorial)) *
        ((n - j).descFactorial k * (m - j).factorial) * m.factorial := by ring
    _ = (n * (n - 1).factorial) * (n - j).factorial * m.factorial := by rw [h3, h2]
    _ = n.factorial * (n - j).factorial * m.factorial := by rw [h5]
    _ = (n - j).factorial * m.factorial * n.factorial := by ring
    _ = ((n - j) * (n - 1 - j).factorial) * (m.choose j * j.factorial * (m - j).factorial) *
        (n.descFactorial k * m.factorial) := by rw [h6, h4, h1]
    _ = (n - j) * m.choose j * n.descFactorial k *
        (j.factorial * (m - j).factorial * (n - 1 - j).factorial * m.factorial) := by ring

private lemma iter_deriv_monic {n k : ℕ} (hkn : k ≤ n) (G : ℂ[X]) (hG_monic : G.Monic)
    (hG_deg : G.natDegree = n) :
    let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
    P.Monic ∧ P.natDegree = n - k := by
  intro P
  have hdesc_ne : (n.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne'
  have hcoeff_P : ∀ j : ℕ, P.coeff j =
      (n.descFactorial k : ℂ)⁻¹ * (G.coeff (j + k) * ((j + k).descFactorial k : ℂ)) := by
    intro j
    simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, mul_comm]
  have hG_top : G.coeff n = 1 := by rw [← hG_deg]; exact hG_monic.coeff_natDegree
  have hcoeff_top : P.coeff (n - k) = 1 := by
    rw [hcoeff_P (n - k), Nat.sub_add_cancel hkn, hG_top, one_mul, inv_mul_cancel₀ hdesc_ne]
  have hdeg_le : P.natDegree ≤ n - k := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hcoeff_P j]
    have hgt : G.natDegree < j + k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, mul_zero]
  have hdeg_ge : n - k ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
  have hdeg : P.natDegree = n - k := le_antisymm hdeg_le hdeg_ge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_top]

private lemma Ba_eq_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (P : ℂ[X]) (hP_monic : P.Monic)
    (hP_deg : P.natDegree = n - k) (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (a : ℝ) :
    X ^ (k - 1) * ∏ i : Fin (n - k), (X - C ((a : ℂ) * ξ i)) =
      ∑ j ∈ range (n - k + 1), C (P.coeff (n - k - j) * (a : ℂ) ^ j) * X ^ (n - 1 - j) := by
  let m := n - k
  have hexp : (∏ i ∈ (Finset.univ : Finset (Fin m)), (X - C ((a : ℂ) * ξ i))) =
      ∑ t ∈ (Finset.univ : Finset (Fin m)).powerset,
        C (∏ i ∈ t, (-((a : ℂ) * ξ i))) * X ^ (m - t.card) := by
    have hrew : (∏ i ∈ (Finset.univ : Finset (Fin m)), (X - C ((a : ℂ) * ξ i))) =
        ∏ i ∈ (Finset.univ : Finset (Fin m)), (C (-((a : ℂ) * ξ i)) + X) := by
      apply Finset.prod_congr rfl
      intro i _; rw [map_neg, sub_eq_add_neg, add_comm]
    rw [hrew, Finset.prod_add]
    apply Finset.sum_congr rfl
    intro t _
    have hcard : ((Finset.univ : Finset (Fin m)) \ t).card = m - t.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [← map_prod C, Finset.prod_const, hcard]
  have hprod_sum : (∏ i : Fin m, (X - C ((a : ℂ) * ξ i))) =
      ∑ j ∈ range (m + 1), C (P.coeff (m - j) * (a : ℂ) ^ j) * X ^ (m - j) := by
    rw [hexp]
    have hfiber : ∀ t ∈ (Finset.univ : Finset (Fin m)).powerset, t.card ∈ range (m + 1) := by
      intro t _
      rw [Finset.mem_range]
      have : t.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ t
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hfiber]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfil : ((Finset.univ : Finset (Fin m)).powerset.filter (fun t => t.card = j)) =
        (Finset.univ : Finset (Fin m)).powersetCard j := by
      ext t; simp [Finset.mem_powersetCard]
    rw [hfil, monic_coeff_eq_powersetCard P hP_monic hP_deg ξ hξ j hjm]
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
        C (∏ i ∈ t, (-((a : ℂ) * ξ i))) * X ^ (m - t.card) =
          C ((∏ i ∈ t, (-ξ i)) * (a : ℂ) ^ j) * X ^ (m - j) := by
      intro t ht
      have htc : t.card = j := (Finset.mem_powersetCard.mp ht).2
      rw [htc]
      congr 2
      have : (∏ i ∈ t, (-((a : ℂ) * ξ i))) = (∏ i ∈ t, (-ξ i)) * (∏ _i ∈ t, (a : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; ring
      rw [this, Finset.prod_const, htc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum C, Finset.sum_mul]
  rw [hprod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp_eq : k - 1 + (m - j) = n - 1 - j := by omega
  calc X ^ (k - 1) * (C (P.coeff (m - j) * (a : ℂ) ^ j) * X ^ (m - j))
      = C (P.coeff (m - j) * (a : ℂ) ^ j) * (X ^ (k - 1) * X ^ (m - j)) := by ring
    _ = C (P.coeff (m - j) * (a : ℂ) ^ j) * X ^ (n - 1 - j) := by rw [← pow_add, hexp_eq]

private lemma a_pow_mul_choose_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {a : ℝ} (ha : 0 < a)
    (ham : a * ((n - k : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ)) :
    ∀ j : ℕ, j ≤ n - k → a ^ j * ((n - k).choose j : ℝ) ≤ ((n - 1).choose j : ℝ) := by
  let m := n - k
  have hm_le : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ n - 1 by omega)
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j ≤ m := by omega
    have hj_lt : j < m := by omega
    have hstep_a : a * ((m : ℝ) - j) ≤ ((n - 1 : ℕ) : ℝ) - j := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hmj_nn : (0 : ℝ) ≤ (m : ℝ) - j := by
        have : (j : ℝ) ≤ m := Nat.cast_le.mpr hjm
        linarith
      nlinarith
    have hch1 : ((j : ℝ) + 1) * (m.choose (j + 1) : ℝ) = ((m : ℝ) - j) * (m.choose j : ℝ) := by
      have hc := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq m j)
      push_cast [Nat.cast_sub hjm] at hc
      linarith
    have hch2 : ((j : ℝ) + 1) * ((n - 1).choose (j + 1) : ℝ) =
        (((n - 1 : ℕ) : ℝ) - j) * ((n - 1).choose j : ℝ) := by
      have hjn : j ≤ n - 1 := by omega
      have hc := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq (n - 1) j)
      push_cast [Nat.cast_sub hjn] at hc
      linarith
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    have hlhs : ((j : ℝ) + 1) * (a ^ (j + 1) * (m.choose (j + 1) : ℝ)) =
        (a * ((m : ℝ) - j)) * (a ^ j * (m.choose j : ℝ)) := by
      rw [pow_succ]; linear_combination a ^ (j + 1) * hch1
    rw [hlhs, hch2]
    have hnn1 : 0 ≤ a ^ j * (m.choose j : ℝ) := by positivity
    have hnn2 : 0 ≤ ((n - 1 : ℕ) : ℝ) - j := by
      have : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ n - 1 by omega)
      linarith
    exact mul_le_mul hstep_a (ih hjm) hnn1 hnn2

/- Section 4: Lower Bound on `‖B_a(z)‖` on `‖z‖ = r` -/

private lemma Ba_prod_norm_lower {m : ℕ} (ξ : Fin m → ℂ) (hsum0 : ∑ i : Fin m, ξ i = 0)
    {r a A S D : ℝ} (hr : 0 < r) (ha : 0 < a) (hA : 0 < A) (hAS : A ≤ S) (hD : 0 ≤ D)
    (haA : a * A < r) (haD : a * D < r)
    (hξA : ∀ i : Fin m, ‖ξ i‖ ≤ A)
    (hmom : ∀ q : ℕ, 2 ≤ q → (∑ i : Fin m, ‖ξ i‖ ^ q) ≤ A ^ q + (S - A) * D ^ (q - 1))
    {z : ℂ} (hz : ‖z‖ = r) :
    (1 - a * A / r) * Real.exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) ≤
      ∏ i : Fin m, ‖(1 : ℂ) - (a : ℂ) * ξ i / z‖ := by
  let u : Fin m → ℂ := fun i => (a : ℂ) * ξ i / z
  have hu_norm : ∀ i : Fin m, ‖u i‖ = a / r * ‖ξ i‖ := by
    intro i
    dsimp only [u]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hz]
    ring
  have hw1_pos : 0 < a * A / r := by positivity
  have hw1_lt : a * A / r < 1 := (div_lt_one hr).mpr haA
  have hw2_nn : 0 ≤ a * D / r := by positivity
  have hw2_lt : a * D / r < 1 := (div_lt_one hr).mpr haD
  have hu_lt1 : ∀ i : Fin m, ‖u i‖ < 1 := by
    intro i
    rw [hu_norm i]
    calc a / r * ‖ξ i‖ ≤ a / r * A := mul_le_mul_of_nonneg_left (hξA i) (by positivity)
      _ = a * A / r := by ring
      _ < 1 := hw1_lt
  have h1sub_ne : ∀ i : Fin m, (1 : ℂ) - u i ≠ 0 := by
    intro i h0
    have heq : u i = 1 := (sub_eq_zero.mp h0).symm
    have h1 := hu_lt1 i
    rw [heq, norm_one] at h1
    exact lt_irrefl 1 h1
  have hprod_exp : (∏ i : Fin m, ‖(1 : ℂ) - u i‖) =
      Real.exp (∑ i : Fin m, (Complex.log (1 - u i)).re) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Complex.norm_exp, Complex.exp_log (h1sub_ne i)]
  rw [hprod_exp]
  have hhasSum_c : HasSum (fun q : ℕ => ∑ i : Fin m, (u i) ^ (q + 1) / ((q + 1 : ℕ) : ℂ))
      (∑ i : Fin m, -Complex.log (1 - u i)) := by
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasSum (fun q : ℕ => (u i) ^ (q + 1) / ((q + 1 : ℕ) : ℂ)) (-Complex.log (1 - u i)) := by
      intro i _
      simpa [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' (hu_lt1 i)
    exact hasSum_sum hi
  have hhasSum_re : HasSum (fun q : ℕ => (∑ i : Fin m, (u i) ^ (q + 1) / ((q + 1 : ℕ) : ℂ)).re)
      (∑ i : Fin m, -(Complex.log (1 - u i)).re) := by
    have hre := Complex.reCLM.hasSum hhasSum_c
    simpa [map_sum] using hre
  have hq0 : (∑ i : Fin m, (u i) ^ (0 + 1) / ((0 + 1 : ℕ) : ℂ)).re = 0 := by
    have hsum_u : (∑ i : Fin m, u i) = 0 := by
      have : (∑ i : Fin m, u i) = ((a : ℂ) / z) * ∑ i : Fin m, ξ i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; dsimp only [u]; ring
      rw [this, hsum0, mul_zero]
    simp [hsum_u]
  have hhasSum_shift : HasSum
      (fun k : ℕ => (∑ i : Fin m, (u i) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)).re)
      (∑ i : Fin m, -(Complex.log (1 - u i)).re) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hhasSum_re
    rw [Finset.sum_range_one, hq0, sub_zero] at hs
    exact hs
  let w₁ : ℝ := a * A / r
  let w₂ : ℝ := a * D / r
  let C₂ : ℝ := (S - A) * D * (a / r) ^ 2 / 2
  have hhasSum_w1 : HasSum (fun k : ℕ => w₁ ^ (k + 2) / ((k + 2 : ℕ) : ℝ))
      (-Real.log (1 - w₁) - w₁) := by
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := w₁) (by rw [abs_of_pos hw1_pos]; exact hw1_lt)
    have h2 := (hasSum_nat_add_iff' 1).mpr h1
    rw [Finset.sum_range_one] at h2
    have hval : -Real.log (1 - w₁) - w₁ ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) = -Real.log (1 - w₁) - w₁ := by
      simp
    rw [hval] at h2
    refine h2.congr_fun fun k => ?_
    push_cast; ring
  have hhasSum_w2 : HasSum (fun k : ℕ => C₂ * w₂ ^ k) (C₂ * (1 - w₂)⁻¹) :=
    (hasSum_geometric_of_lt_one hw2_nn hw2_lt).mul_left C₂
  have hhasSum_rhs : HasSum
      (fun k : ℕ => w₁ ^ (k + 2) / ((k + 2 : ℕ) : ℝ) + C₂ * w₂ ^ k)
      (-Real.log (1 - w₁) - w₁ + C₂ * (1 - w₂)⁻¹) :=
    hhasSum_w1.add hhasSum_w2
  have hterm_le : ∀ k : ℕ,
      (∑ i : Fin m, (u i) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)).re ≤
        w₁ ^ (k + 2) / ((k + 2 : ℕ) : ℝ) + C₂ * w₂ ^ k := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hk_ge2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
    calc (∑ i : Fin m, (u i) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)).re
        ≤ ‖∑ i : Fin m, (u i) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)‖ := Complex.re_le_norm _
      _ ≤ ∑ i : Fin m, ‖(u i) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)‖ := norm_sum_le _ _
      _ = (a / r) ^ (k + 2) * (∑ i : Fin m, ‖ξ i‖ ^ (k + 2)) / ((k + 2 : ℕ) : ℝ) := by
          have h1 : ∀ i : Fin m, ‖(u i) ^ (k + 2) / ((k + 2 : ℕ) : ℂ)‖ =
              (a / r) ^ (k + 2) * ‖ξ i‖ ^ (k + 2) / ((k + 2 : ℕ) : ℝ) := by
            intro i
            rw [norm_div, norm_pow, hu_norm i, mul_pow, Complex.norm_natCast]
          simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ (a / r) ^ (k + 2) * (A ^ (k + 2) + (S - A) * D ^ (k + 1)) / ((k + 2 : ℕ) : ℝ) := by
          have hm2 : (∑ i : Fin m, ‖ξ i‖ ^ (k + 2)) ≤ A ^ (k + 2) + (S - A) * D ^ (k + 1) := by
            simpa using hmom (k + 2) (by omega)
          gcongr
      _ = w₁ ^ (k + 2) / ((k + 2 : ℕ) : ℝ) +
            ((S - A) * D * (a / r) ^ 2 * w₂ ^ k) / ((k + 2 : ℕ) : ℝ) := by
          dsimp only [w₁, w₂]
          have h1 : (a / r) ^ (k + 2) * A ^ (k + 2) = (a * A / r) ^ (k + 2) := by
            rw [← mul_pow]; congr 1; ring
          have h2 : (a / r) ^ (k + 2) * ((S - A) * D ^ (k + 1)) =
              (S - A) * D * (a / r) ^ 2 * (a * D / r) ^ k := by
            have hp1 : (a / r) ^ (k + 2) = (a / r) ^ 2 * (a / r) ^ k := by rw [← pow_add, add_comm]
            have hp2 : D ^ (k + 1) = D * D ^ k := by rw [pow_succ']
            rw [hp1, hp2, show (a * D / r) ^ k = (a / r) ^ k * D ^ k by
              rw [← mul_pow]; congr 1; ring]
            ring
          rw [mul_add, h1, h2, add_div]
      _ ≤ w₁ ^ (k + 2) / ((k + 2 : ℕ) : ℝ) + C₂ * w₂ ^ k := by
          have hnn : 0 ≤ (S - A) * D * (a / r) ^ 2 * w₂ ^ k := by
            have : 0 ≤ S - A := sub_nonneg.mpr hAS
            positivity
          have hdiv : ((S - A) * D * (a / r) ^ 2 * w₂ ^ k) / ((k + 2 : ℕ) : ℝ) ≤
              ((S - A) * D * (a / r) ^ 2 * w₂ ^ k) / 2 :=
            div_le_div_of_nonneg_left hnn (by norm_num) hk_ge2
          have hC2 : ((S - A) * D * (a / r) ^ 2 * w₂ ^ k) / 2 = C₂ * w₂ ^ k := by
            dsimp only [C₂]; ring
          linarith
  have hsum_le : (∑ i : Fin m, -(Complex.log (1 - u i)).re) ≤
      -Real.log (1 - w₁) - w₁ + C₂ * (1 - w₂)⁻¹ :=
    hasSum_le hterm_le hhasSum_shift hhasSum_rhs
  have hC2_eq : C₂ * (1 - w₂)⁻¹ = (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r)) := by
    have h1w2 : 1 - a * D / r ≠ 0 := by linarith
    dsimp only [C₂, w₂]
    field_simp [h1w2]
  have hlog_ge : Real.log (1 - w₁) + (w₁ - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) ≤
      ∑ i : Fin m, (Complex.log (1 - u i)).re := by
    rw [Finset.sum_neg_distrib] at hsum_le
    linarith [hsum_le, hC2_eq]
  have h1w1_pos : 0 < 1 - w₁ := by linarith
  calc (1 - a * A / r) * Real.exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r)))
      = Real.exp (Real.log (1 - w₁)) *
          Real.exp (w₁ - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r))) := by
          rw [Real.exp_log h1w1_pos]
    _ = Real.exp (Real.log (1 - w₁) +
          (w₁ - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r)))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (∑ i : Fin m, (Complex.log (1 - u i)).re) := Real.exp_le_exp.mpr hlog_ge

/- Section 5: Main Theorem `OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H3` -/

private lemma sum_Icc_five_eq {N : ℕ} (hN : 4 ≤ N) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 5 N, f j) = (∑ j ∈ range (N + 1), f j) - ∑ j ∈ range 5, f j := by
  have hsub : range 5 ⊆ range (N + 1) := Finset.range_mono (by omega)
  have hsdiff : range (N + 1) \ range 5 = Finset.Icc 5 N := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]

end OMA.Erdos114R1H3R1H3

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H3 := by
  open Polynomial Complex Metric Finset Real OMA.Erdos114R1H3R1H3 in
  intro n k hn28 _hn255 hk7 hkn G hG_monic hG_deg hG_cent ξ hξ r a A S D V₀ Z g
    hr ha hA hAS hD haA haD hZ ham hξA hξS hmom hg hZ_le hV0 hQ' ζ hζ
  let m := n - k
  have hm21 : 21 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hk1 : 1 ≤ k := by omega
  have hkn' : k ≤ n := by omega
  have hm_le_n1 : m ≤ n - 1 := by omega
  let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have ⟨hP_monic, hP_deg⟩ := iter_deriv_monic hkn' G hG_monic hG_deg
  have hP_cent : P.coeff (m - 1) = 0 := by
    have hidx : m - 1 + k = n - 1 := by omega
    simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, hidx, hG_cent]
  have hsum_ξ0 : ∑ i : Fin m, ξ i = 0 := by
    have h1 := monic_coeff_eq_powersetCard P hP_monic hP_deg ξ hξ 1 (by omega)
    rw [hP_cent, Finset.powersetCard_one, Finset.sum_map] at h1
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.sum_neg_distrib] at h1
    exact neg_eq_zero.mp h1.symm
  let G_high : ℂ[X] := ∑ j ∈ range (m + 1), C (G.coeff (n - j)) * X ^ (n - j)
  let Q : ℂ[X] := G - G_high
  let B_a : ℂ[X] := X ^ (k - 1) * ∏ i : Fin m, (X - C ((a : ℂ) * ξ i))
  have hG_high_deriv : G_high.derivative =
      ∑ j ∈ range (m + 1),
        C ((n : ℂ) * (((n - 1).choose j : ℂ) / (m.choose j : ℂ)) * P.coeff (m - j)) *
          X ^ (n - 1 - j) := by
    dsimp only [G_high]
    rw [map_sum Polynomial.derivative]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hnj_pos : 1 ≤ n - j := by omega
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hexp : n - j - 1 = n - 1 - j := by omega
    rw [hexp, ← mul_assoc, ← map_mul C]
    congr 1
    congr 1
    have hPcoeff : P.coeff (m - j) =
        (n.descFactorial k : ℂ)⁻¹ * (G.coeff (n - j) * ((n - j).descFactorial k : ℂ)) := by
      have hidx : m - j + k = n - j := by omega
      simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_iterate_derivative, hidx, mul_comm]
    have hndesc_ne : (n.descFactorial k : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr hkn').ne'
    have hnjdesc_ne : ((n - j).descFactorial k : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show k ≤ n - j by omega)).ne'
    have hmch_ne : (m.choose j : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hjm).ne'
    have hnat : ((n * (n - 1).choose j * (n - j).descFactorial k : ℕ) : ℂ) =
        (((n - j) * m.choose j * n.descFactorial k : ℕ) : ℂ) := by
      exact_mod_cast desc_choose_nat_id hk1 hkn' hjm
    push_cast at hnat
    rw [hPcoeff]
    field_simp [hndesc_ne, hnjdesc_ne, hmch_ne]
    linear_combination -G.coeff (n - j) * hnat
  have hBa_sum : C (n : ℂ) * B_a =
      ∑ j ∈ range (m + 1), C ((n : ℂ) * (a : ℂ) ^ j * P.coeff (m - j)) * X ^ (n - 1 - j) := by
    dsimp only [B_a]
    rw [Ba_eq_sum hk1 hkn' P hP_monic hP_deg ξ hξ a, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← map_mul C]
    congr 2; ring
  let q : ℝ := S / (m : ℝ) / r
  let U : ℝ :=
    (∑ j ∈ Icc (2 : ℕ) 4, g j / r ^ j * |(((n - 1).choose j : ℝ) / (m.choose j : ℝ)) - a ^ j|) +
    ((1 + q) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j) -
    ((1 + a * q) ^ m - ∑ j ∈ range 5, (m.choose j : ℝ) * (a * q) ^ j)
  have hhigh_diff : ∀ z : ℂ, ‖z‖ = r →
      ‖(G_high.derivative - C (n : ℂ) * B_a).eval z‖ ≤ (n : ℝ) * r ^ (n - 1) * U := by
    intro z hz
    have heval : (G_high.derivative - C (n : ℂ) * B_a).eval z =
        (n : ℂ) * ∑ j ∈ Icc 2 m,
          ((((n - 1).choose j : ℂ) / (m.choose j : ℂ) - (a : ℂ) ^ j) * P.coeff (m - j)) *
            z ^ (n - 1 - j) := by
      rw [eval_sub, hG_high_deriv, hBa_sum, eval_finsetSum, eval_finsetSum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hterm_all : ∀ j ∈ range (m + 1),
          (C ((n : ℂ) * (((n - 1).choose j : ℂ) / (m.choose j : ℂ)) * P.coeff (m - j)) *
            X ^ (n - 1 - j)).eval z -
          (C ((n : ℂ) * (a : ℂ) ^ j * P.coeff (m - j)) * X ^ (n - 1 - j)).eval z =
          (n : ℂ) * (((((n - 1).choose j : ℂ) / (m.choose j : ℂ) - (a : ℂ) ^ j) *
            P.coeff (m - j)) * z ^ (n - 1 - j)) := by
        intro j _
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        ring
      rw [Finset.sum_congr rfl hterm_all]
      symm
      apply Finset.sum_subset
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]; omega
      · intro j hj hnot
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc] at hnot
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · simp
        · simp [hP_cent]
    rw [heval, norm_mul, Complex.norm_natCast]
    have hnorm_sum : ‖∑ j ∈ Icc 2 m,
          ((((n - 1).choose j : ℂ) / (m.choose j : ℂ) - (a : ℂ) ^ j) * P.coeff (m - j)) *
            z ^ (n - 1 - j)‖ ≤ r ^ (n - 1) * U := by
      have htri := norm_sum_le (Icc 2 m) (fun j =>
        ((((n - 1).choose j : ℂ) / (m.choose j : ℂ) - (a : ℂ) ^ j) * P.coeff (m - j)) *
          z ^ (n - 1 - j))
      have hterm_norm : ∀ j ∈ Icc 2 m,
          ‖((((n - 1).choose j : ℂ) / (m.choose j : ℂ) - (a : ℂ) ^ j) * P.coeff (m - j)) *
            z ^ (n - 1 - j)‖ =
          r ^ (n - 1) * (‖P.coeff (m - j)‖ / r ^ j *
            |(((n - 1).choose j : ℝ) / (m.choose j : ℝ)) - a ^ j|) := by
        intro j hj
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        have hj_le : j ≤ n - 1 := by omega
        rw [norm_mul, norm_mul, norm_pow, hz]
        have hreal : ((((n - 1).choose j : ℂ) / (m.choose j : ℂ) - (a : ℂ) ^ j)) =
            (((((n - 1).choose j : ℝ) / (m.choose j : ℝ) - a ^ j : ℝ) : ℂ)) := by
          push_cast; rfl
        rw [hreal, Complex.norm_real, Real.norm_eq_abs]
        have hrpow : r ^ (n - 1 - j) = r ^ (n - 1) / r ^ j := by
          have hrne : r ^ j ≠ 0 := pow_ne_zero j hr.ne'
          rw [eq_div_iff hrne, ← pow_add, Nat.sub_add_cancel hj_le]
        rw [hrpow]; ring
      rw [Finset.sum_congr rfl hterm_norm, ← Finset.mul_sum] at htri
      refine htri.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr.le _))
      have hsplit : Icc 2 m = Icc 2 4 ∪ Icc 5 m := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Icc 2 4) (Icc 5 m) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlow : (∑ j ∈ Icc 2 4,
            ‖P.coeff (m - j)‖ / r ^ j * |(((n - 1).choose j : ℝ) / (m.choose j : ℝ)) - a ^ j|) ≤
          ∑ j ∈ Icc 2 4,
            g j / r ^ j * |(((n - 1).choose j : ℝ) / (m.choose j : ℝ)) - a ^ j| := by
        apply Finset.sum_le_sum
        intro j hj
        have hgj := hg j hj
        have hrj : 0 ≤ r ^ j := pow_nonneg hr.le j
        gcongr
      have htail : (∑ j ∈ Icc 5 m,
            ‖P.coeff (m - j)‖ / r ^ j * |(((n - 1).choose j : ℝ) / (m.choose j : ℝ)) - a ^ j|) ≤
          ((1 + q) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j) -
          ((1 + a * q) ^ m - ∑ j ∈ range 5, (m.choose j : ℝ) * (a * q) ^ j) := by
        have hterm5 : ∀ j ∈ Icc 5 m,
            ‖P.coeff (m - j)‖ / r ^ j * |(((n - 1).choose j : ℝ) / (m.choose j : ℝ)) - a ^ j| ≤
              ((n - 1).choose j : ℝ) * q ^ j - (m.choose j : ℝ) * (a * q) ^ j := by
          intro j hj
          have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
          have hmch_pos : (0 : ℝ) < (m.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjm)
          have hdiff_nn : 0 ≤ ((n - 1).choose j : ℝ) / (m.choose j : ℝ) - a ^ j := by
            have hle := a_pow_mul_choose_le hk1 hkn' ha ham j hjm
            have hdiv : a ^ j ≤ ((n - 1).choose j : ℝ) / (m.choose j : ℝ) :=
              (le_div_iff₀ hmch_pos).mpr hle
            linarith
          rw [abs_of_nonneg hdiff_nn]
          have hmac := monic_coeff_root_mean_bound hm_pos P hP_monic hP_deg ξ hξ j hjm
          have hS_le : ((∑ i : Fin m, ‖ξ i‖) / (m : ℝ)) ^ j ≤ (S / (m : ℝ)) ^ j := by
            have hnn : 0 ≤ ∑ i : Fin m, ‖ξ i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
            gcongr
          have hP_le : ‖P.coeff (m - j)‖ ≤ (m.choose j : ℝ) * (S / (m : ℝ)) ^ j :=
            hmac.trans (mul_le_mul_of_nonneg_left hS_le hmch_pos.le)
          have hdiv_le : ‖P.coeff (m - j)‖ / r ^ j ≤ (m.choose j : ℝ) * q ^ j := by
            have hqpow : (S / (m : ℝ)) ^ j / r ^ j = q ^ j := by dsimp only [q]; rw [← div_pow]
            rw [← hqpow, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right hP_le (pow_nonneg hr.le j)
          calc ‖P.coeff (m - j)‖ / r ^ j * (((n - 1).choose j : ℝ) / (m.choose j : ℝ) - a ^ j)
              ≤ ((m.choose j : ℝ) * q ^ j) * (((n - 1).choose j : ℝ) / (m.choose j : ℝ) - a ^ j) :=
                mul_le_mul_of_nonneg_right hdiv_le hdiff_nn
            _ = ((n - 1).choose j : ℝ) * q ^ j - (m.choose j : ℝ) * (a * q) ^ j := by
                rw [mul_pow]; field_simp [hmch_pos.ne']
        have hsum5 := Finset.sum_le_sum hterm5
        rw [Finset.sum_sub_distrib] at hsum5
        have hq_nn : 0 ≤ q := by
          have hS_nn : 0 ≤ S := by linarith
          positivity
        have hfirst : (∑ j ∈ Icc 5 m, ((n - 1).choose j : ℝ) * q ^ j) ≤
            (1 + q) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j := by
          have hsub : Icc 5 m ⊆ Icc 5 (n - 1) := Finset.Icc_subset_Icc_right hm_le_n1
          calc (∑ j ∈ Icc 5 m, ((n - 1).choose j : ℝ) * q ^ j)
              ≤ ∑ j ∈ Icc 5 (n - 1), ((n - 1).choose j : ℝ) * q ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
            _ = (∑ j ∈ range ((n - 1) + 1), ((n - 1).choose j : ℝ) * q ^ j) -
                ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j :=
                sum_Icc_five_eq (by omega) (fun j => ((n - 1).choose j : ℝ) * q ^ j)
            _ = (1 + q) ^ (n - 1) - ∑ j ∈ range 5, ((n - 1).choose j : ℝ) * q ^ j := by
                congr 1
                rw [add_comm (1 : ℝ) q, add_pow]
                apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
        have hsecond : (∑ j ∈ Icc 5 m, (m.choose j : ℝ) * (a * q) ^ j) =
            (1 + a * q) ^ m - ∑ j ∈ range 5, (m.choose j : ℝ) * (a * q) ^ j := by
          rw [sum_Icc_five_eq (by omega) (fun j => (m.choose j : ℝ) * (a * q) ^ j)]
          congr 1
          rw [add_comm (1 : ℝ) (a * q), add_pow]
          apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
        linarith
      dsimp only [U]
      linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hnorm_sum (Nat.cast_nonneg n)
  let L : ℝ := (1 - a * A / r) *
    Real.exp (a * A / r - (S - A) * D * (a / r) ^ 2 / (2 * (1 - a * D / r)))
  have hBa_lower : ∀ z : ℂ, ‖z‖ = r →
      (n : ℝ) * r ^ (n - 1) * L ≤ ‖(C (n : ℂ) * B_a).eval z‖ := by
    intro z hz
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz; linarith
    have heval : (C (n : ℂ) * B_a).eval z =
        (n : ℂ) * z ^ (n - 1) * ∏ i : Fin m, ((1 : ℂ) - (a : ℂ) * ξ i / z) := by
      dsimp only [B_a]
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_prod, eval_sub]
      have hfac : ∀ i : Fin m, z - (a : ℂ) * ξ i = z * ((1 : ℂ) - (a : ℂ) * ξ i / z) := by
        intro i; field_simp [hz_ne]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hexp : k - 1 + m = n - 1 := by omega
      calc (n : ℂ) * (z ^ (k - 1) * (z ^ m * ∏ i : Fin m, ((1 : ℂ) - (a : ℂ) * ξ i / z)))
          = (n : ℂ) * ((z ^ (k - 1) * z ^ m) * ∏ i : Fin m, ((1 : ℂ) - (a : ℂ) * ξ i / z)) := by ring
        _ = (n : ℂ) * z ^ (n - 1) * ∏ i : Fin m, ((1 : ℂ) - (a : ℂ) * ξ i / z) := by
            rw [← pow_add, hexp]; ring
    rw [heval, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, hz, norm_prod]
    exact mul_le_mul_of_nonneg_left
      (Ba_prod_norm_lower ξ hsum_ξ0 hr ha hA hAS hD haA haD hξA hmom hz)
      (by positivity)
  let P_Q : ℂ[X] := C (n : ℂ) * B_a
  let P_T : ℂ[X] := G.derivative - P_Q
  have hdom : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖P_T.eval z‖ < ‖P_Q.eval z‖ := by
    intro z hz
    have hzr : ‖z‖ = r := by simpa [Metric.mem_sphere] using hz
    have hsplit_PT : P_T = (G_high.derivative - P_Q) + Q.derivative := by
      dsimp only [P_T, Q]
      have hGd : G.derivative = G_high.derivative + (G - G_high).derivative := by
        rw [Polynomial.derivative_sub]; ring
      rw [hGd]; ring
    have hPT_le : ‖P_T.eval z‖ ≤ ‖(G_high.derivative - P_Q).eval z‖ + ‖Q.derivative.eval z‖ := by
      rw [hsplit_PT, eval_add]
      exact norm_add_le _ _
    have h1 := hhigh_diff z hzr
    have h2 : ‖Q.derivative.eval z‖ ≤ V₀ := hQ' z hzr.le
    have h3 := hBa_lower z hzr
    have hnr_nn : 0 ≤ (n : ℝ) * r ^ (n - 1) := by positivity
    have hZL : (n : ℝ) * r ^ (n - 1) * Z ≤ (n : ℝ) * r ^ (n - 1) * (L - U) :=
      mul_le_mul_of_nonneg_left hZ_le hnr_nn
    linarith
  have hrouche := poly_rouche_roots_card_eq hr P_Q P_T hdom
  have hPQ_add_PT : P_Q + P_T = G.derivative := by dsimp only [P_T]; ring
  rw [hPQ_add_PT] at hrouche
  have hBa_monic : B_a.Monic := by
    dsimp only [B_a]
    exact (Polynomial.monic_X_pow (k - 1)).mul
      (Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _)
  have hBa_deg : B_a.natDegree = n - 1 := by
    dsimp only [B_a]
    have hprod_monic : (∏ i : Fin m, (X - C ((a : ℂ) * ξ i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow (k - 1)).ne_zero hprod_monic.ne_zero,
      Polynomial.natDegree_X_pow,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPQ_roots : P_Q.roots = B_a.roots := Polynomial.roots_C_mul B_a hnC_ne
  have hPQ_roots_card : P_Q.roots.card = n - 1 := by
    rw [hPQ_roots, ← (IsAlgClosed.splits B_a).natDegree_eq_card_roots, hBa_deg]
  have hPQ_all_in : ∀ w ∈ P_Q.roots, ‖w‖ < r := by
    intro w hw
    rw [hPQ_roots, Polynomial.mem_roots hBa_monic.ne_zero] at hw
    dsimp only [B_a] at hw
    rw [Polynomial.IsRoot, eval_mul, eval_pow, eval_X, eval_prod, mul_eq_zero] at hw
    rcases hw with hw0 | hwp
    · have : w = 0 := eq_zero_of_pow_eq_zero hw0
      rw [this, norm_zero]; exact hr
    · rw [Finset.prod_eq_zero_iff] at hwp
      obtain ⟨i, _, hi⟩ := hwp
      simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hξA i) ha.le) haA
  have hPQ_filter : P_Q.roots.filter (fun w => ‖w‖ < r) = P_Q.roots :=
    Multiset.filter_eq_self.mpr hPQ_all_in
  have hG_top : G.coeff n = 1 := by rw [← hG_deg]; exact hG_monic.coeff_natDegree
  have hGd_coeff_top : G.derivative.coeff (n - 1) = (n : ℂ) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n), hG_top, one_mul]
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hGd_ne : G.derivative ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℂ[X] => p.coeff (n - 1)) h0
    rw [hGd_coeff_top, Polynomial.coeff_zero] at hc
    exact hnC_ne hc
  have hGd_deg : G.derivative.natDegree = n - 1 := by
    have hle : G.derivative.natDegree ≤ n - 1 := by
      rw [← hG_deg]; exact Polynomial.natDegree_derivative_le G
    have hge : n - 1 ≤ G.derivative.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hGd_coeff_top]; exact hnC_ne)
    exact le_antisymm hle hge
  have hGd_roots_card : G.derivative.roots.card = n - 1 := by
    rw [← (IsAlgClosed.splits G.derivative).natDegree_eq_card_roots, hGd_deg]
  have hfilter_eq : G.derivative.roots.filter (fun w => ‖w‖ < r) = G.derivative.roots := by
    apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
    rw [hrouche, hPQ_filter, hPQ_roots_card, hGd_roots_card]
  have hζ_mem : ζ ∈ G.derivative.roots := (Polynomial.mem_roots hGd_ne).mpr hζ
  rw [← hfilter_eq, Multiset.mem_filter] at hζ_mem
  exact hζ_mem.2
