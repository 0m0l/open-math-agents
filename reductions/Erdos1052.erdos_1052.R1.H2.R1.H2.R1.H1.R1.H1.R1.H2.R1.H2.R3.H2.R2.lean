import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3
import Mathlib

/-!
In the thin 3967 branch, a repeated source for 7933 forces some repeated
prime below 10^11. The path and smooth-product arguments adapt the methods
of Dugongue and mattdorman in PR #42729. The parent reduction is PR #44671.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

private theorem one_le_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

-- prod (1 + c * a) is at most 1 + c * (prod (1 + a) - 1) for 0 ≤ c ≤ 1 and nonnegative a.
private theorem prod_one_add_mul_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ) (c : ℚ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + c * a i) ≤ 1 + c * (∏ i ∈ s, (1 + a i) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hQ := one_le_prod_one_add s a (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have h0 : 0 ≤ 1 + c * a b := by nlinarith
    calc (1 + c * a b) * ∏ i ∈ s, (1 + c * a i) ≤ (1 + c * a b) * (1 + c * (∏ i ∈ s, (1 + a i) - 1)) :=
          mul_le_mul_of_nonneg_left ih' h0
      _ ≤ 1 + c * ((1 + a b) * ∏ i ∈ s, (1 + a i) - 1) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc0 hab) (by linarith : (0 : ℚ) ≤ ∏ i ∈ s, (1 + a i) - 1))
            (by linarith : (0 : ℚ) ≤ 1 - c)]

-- A finite geometric sum with ratio 1/z is at most z/(z-1).
private theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
private theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

private theorem kk_bound {N Z : Finset ℕ} (hZ : Z ⊆ N) (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097) :
    ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ 1 + 1 / (2097 * 2100) := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (2100 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 8400 * (4 / (z : ℚ)) = 1 / 2100 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 8400 * (4 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 4 / (z : ℚ)) (1 / 8400) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

-- Admissibility gives the product of 1 + 4/z over N.
private theorem adm_hY {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097 := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · norm_num
  have hc : (1 : ℚ) ≤ N.card := by exact_mod_cast Finset.card_pos.mpr hne
  refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hΛ
  have hq : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
  have hz0 : (0 : ℚ) < z := by linarith
  rw [le_div_iff₀ (by linarith)]
  have hw : (z : ℚ) * (1 / (z : ℚ)) = 1 := by field_simp
  have e : (1 + 4 / (z : ℚ)) * ((z : ℚ) - 2 - N.card) =
      (z : ℚ) + 2 - N.card - 4 * (2 + N.card) * (1 / (z : ℚ)) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ 4 * (2 + (N.card : ℚ)) * (1 / (z : ℚ)) := by positivity
  linarith

private theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (_ : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring

private theorem nleaf3 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤
      (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod
    (g := fun u : ℕ => 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U
    (fun u : ℕ => (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤
      ∏ u ∈ U, (1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤
      1 - ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

private theorem xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤
      4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

private def smallRoots : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}

private theorem small_mersenne {q k : ℕ} (hq : q.Prime) (eq : q + 1 = 2 ^ k)
    (hi : q < 8388607) : q ∈ smallRoots := by
  have small : k < 23 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 2 > 0) h
    norm_num at hpow
    omega
  have qeq : q = 2 ^ k - 1 := by omega
  have qtwo := hq.two_le
  interval_cases k
  · norm_num at qeq; omega
  · norm_num at qeq; omega
  · rw [qeq]; norm_num [smallRoots]
  · rw [qeq]; norm_num [smallRoots]
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · rw [qeq]; norm_num [smallRoots]
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · rw [qeq]; norm_num [smallRoots]
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · have d : 7 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 7 d
    norm_num at qeq; omega
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · have d : 23 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 23 d
    norm_num at qeq; omega
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · rw [qeq]; norm_num [smallRoots]
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · have d : 7 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 7 d
    norm_num at qeq; omega
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · rw [qeq]; norm_num [smallRoots]
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · rw [qeq]; norm_num [smallRoots]
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega
  · have d : 7 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 7 d
    norm_num at qeq; omega
  · have d : 3 ∣ q := by rw [qeq]; norm_num
    have bad := hq.eq_one_or_self_of_dvd 3 d
    norm_num at qeq; omega

private theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ)
    (hLp : ∀ q ∈ L, q.Prime) (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hroot : ∀ q ∈ smallRoots, 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ smallRoots, β q) * (2097152 / 2097151) := by
  let M := L.filter (fun q => q < 8388607)
  let T := L.filter (fun q => ¬ q < 8388607)
  have ms : M ⊆ smallRoots := by
    intro q hq
    obtain ⟨hq, hsmall⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := hLm q hq
    exact small_mersenne (hLp q hq) hk hsmall
  have mpos : ∀ q ∈ M, 0 ≤ β q := fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  have tm : ∀ q ∈ T, q ∈ L ∧ 8388607 ≤ q := fun q hq =>
    ⟨(Finset.mem_filter.mp hq).1, le_of_not_gt (Finset.mem_filter.mp hq).2⟩
  have tpos : ∀ q ∈ T, 0 ≤ β q := fun q hq => (hLβ q (tm q hq).1).1.le
  have mprod := Finset.prod_le_prod_of_subset_of_one_le (f := β) ms mpos
    (fun q hq _ => hroot q hq)
  have tailPow (q : ℕ) (hq : q ∈ T) (r : ℕ) (hr : r ∈ T) (hlt : q < r) :
      2 * q + 1 ≤ r := by
    obtain ⟨k, hk⟩ := hLm q (tm q hq).1
    obtain ⟨j, hj⟩ := hLm r (tm r hr).1
    have kl : k < j := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 2 > 0) h
      omega
    have := Nat.pow_le_pow_right (by decide : 2 > 0) (show k + 1 ≤ j by omega)
    rw [pow_succ] at this
    omega
  have tprod : ∏ q ∈ T, β q ≤ 2097152 / 2097151 := by
    refine (Finset.prod_le_prod tpos (fun q hq => (hLβ q (tm q hq).1).2)).trans ?_
    have h := tail_bound T.card T 8388607 rfl (by norm_num) (fun q hq => (tm q hq).2) tailPow
    norm_num at h ⊢
    exact h
  have rootPos : 0 ≤ ∏ q ∈ smallRoots, β q :=
    Finset.prod_nonneg fun q hq => (zero_le_one.trans (hroot q hq))
  have sum := mul_le_mul mprod tprod (Finset.prod_nonneg tpos) rootPos
  have eqprod := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8388607) β
  change (∏ q ∈ M, β q) * (∏ q ∈ T, β q) = _ at eqprod
  rw [eqprod] at sum
  exact sum

private theorem masterU {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hroot : ∀ q ∈ smallRoots, 1 ≤ β q)
    (hfin : 281474976710657 / 281474976710656 * ((∏ q ∈ smallRoots, β q) * (2097152 / 2097151)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      ((∏ q ∈ smallRoots, β q) * (2097152 / 2097151)) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) hroot
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        (((∏ q ∈ smallRoots, β q) * (2097152 / 2097151))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 281474976710657 / 281474976710656 := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 281474976710657 / 281474976710656 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 281474976710657 / 281474976710656 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        (((∏ q ∈ smallRoots, β q) * (2097152 / 2097151)))) =
      281474976710657 / 281474976710656 * ((∏ q ∈ smallRoots, β q) * (2097152 / 2097151)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

private theorem repeated_product {N : Finset ℕ}
    (large : ∀ z ∈ N, 100000000000 ≤ z)
    (spacing : ∀ z ∈ N, N.card + 3 ≤ z)
    (admissible : ∏ z ∈ N, ((z : ℚ) + 1) / (z - 2 - (N.card : ℚ)) ≤ 2101 / 2097) :
    ∏ z ∈ N, (z : ℚ) / (z - 1) ≤ 1 + 1 / 5000000 := by
  have largeQ (z : ℕ) (hz : z ∈ N) : (100000000000 : ℚ) ≤ z := by exact_mod_cast large z hz
  have positive (z : ℕ) (hz : z ∈ N) : (0 : ℚ) < z - 1 := by linarith [largeQ z hz]
  have repr (z : ℕ) (hz : z ∈ N) : (z : ℚ) / (z - 1) = 1 + 1 / (z - 1) := by
    field_simp [(positive z hz).ne']
    <;> ring
  by_cases small : N.card ≤ 10000
  · have sum_le : ∑ z ∈ N, 1 / ((z : ℚ) - 1) ≤ 10000 / 99999999999 := by
      calc
        _ ≤ ∑ z ∈ N, (1 : ℚ) / 99999999999 := Finset.sum_le_sum fun z hz =>
          one_div_le_one_div_of_le (by norm_num) (by linarith [largeQ z hz])
        _ ≤ 10000 / 99999999999 := by
          have hcard : (N.card : ℚ) ≤ 10000 := by exact_mod_cast small
          simp only [Finset.sum_const, nsmul_eq_mul]
          linarith
    have base := one_sub_sum_mul_prod_le N (fun z => 1 / ((z : ℚ) - 1))
      (fun z hz => (one_div_pos.mpr (positive z hz)).le)
    have eq : ∏ z ∈ N, (z : ℚ) / (z - 1) =
        ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) := Finset.prod_congr rfl repr
    rw [eq]
    have pos : (0 : ℚ) ≤ ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) :=
      Finset.prod_nonneg fun z hz => by
        linarith [(one_div_pos.mpr (positive z hz)).le]
    have cmp := mul_le_mul_of_nonneg_right
      (show (1 : ℚ) - 10000 / 99999999999 ≤ 1 - ∑ z ∈ N, 1 / ((z : ℚ) - 1) by linarith)
      pos
    calc
      _ ≤ 1 / (1 - 10000 / 99999999999) :=
        (le_div_iff₀' (by norm_num)).mpr (cmp.trans base)
      _ ≤ _ := by norm_num
  · let y : ℕ → ℚ := fun z => ((z : ℚ) + 1) / (z - 2 - (N.card : ℚ)) - 1
    have s10003 : (10003 : ℚ) ≤ (N.card : ℚ) + 3 := by exact_mod_cast (by omega : 10003 ≤ N.card + 3)
    have den (z : ℕ) (hz : z ∈ N) : (0 : ℚ) < z - 2 - (N.card : ℚ) := by
      have h : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast spacing z hz
      linarith
    have yr (z : ℕ) (hz : z ∈ N) : y z = ((N.card : ℚ) + 3) / (z - 2 - (N.card : ℚ)) := by
      dsimp [y]
      field_simp [(den z hz).ne']
      <;> ring
    have yp (z : ℕ) (hz : z ∈ N) : 0 ≤ y z := by
      rw [yr z hz]
      exact div_nonneg (by positivity) (den z hz).le
    have compare :
        (∏ z ∈ N, (z : ℚ) / (z - 1)) ≤ ∏ z ∈ N, (1 + 1 / 10003 * y z) := by
      refine Finset.prod_le_prod (fun z hz => div_nonneg (by positivity) (positive z hz).le)
        (fun z hz => ?_)
      rw [repr z hz, yr z hz, ← mul_div_assoc]
      have h0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
      have hden : (z : ℚ) - 2 - (N.card : ℚ) ≤ z - 1 := by linarith
      have hscale : (1 : ℚ) ≤ 1 / 10003 * ((N.card : ℚ) + 3) := by linarith
      exact add_le_add_right ((one_div_le_one_div_of_le (den z hz) hden).trans
        (div_le_div_of_nonneg_right hscale (den z hz).le)) 1
    have massive := prod_one_add_mul_le N y (1 / 10003) (by norm_num) (by norm_num) yp
    have eq : ∏ z ∈ N, (1 + y z) = ∏ z ∈ N, ((z : ℚ) + 1) / (z - 2 - (N.card : ℚ)) := by
      refine Finset.prod_congr rfl fun z _ => ?_
      dsimp [y]
      ring
    rw [eq] at massive
    have h := compare.trans massive
    linarith

private theorem smooth_mass {N U : Finset ℕ} (pr : ∀ z ∈ N, z.Prime)
    (large : ∀ z ∈ N, 100000000000 ≤ z) (spacing : ∀ z ∈ N, N.card + 3 ≤ z)
    (admissible : ∏ z ∈ N, ((z : ℚ) + 1) / (z - 2 - (N.card : ℚ)) ≤ 2101 / 2097)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      1 / 3000000 := by
  have ulo : ∀ u ∈ U, 100000000000 ≤ u := fun u hu =>
    (large _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h1U : 1 ∉ U := fun hm => (hU 1 hm).2.1 rfl
  have sumRecip := smooth_recip N pr (insert 1 U) (fun u um => by
    rcases Finset.mem_insert.mp um with rfl | um
    · exact ⟨one_ne_zero, fun _ hp hd => (hp.not_dvd_one hd).elim⟩
    · exact ⟨(hU u um).1, (hU u um).2.2⟩)
  rw [Finset.sum_insert h1U] at sumRecip
  simp only [Nat.cast_one, div_one] at sumRecip
  have h := sumRecip.trans (repeated_product large spacing admissible)
  have mass : ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 5000000 := by linarith
  have weighted : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      ∑ u ∈ U, (400000000000 / 299999999996) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have h := xw_le (c := 100000000000) (by norm_num) (ulo u hu)
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at weighted
  exact weighted.trans ((mul_le_mul_of_nonneg_left mass (by norm_num)).trans (by norm_num))

private def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 7933}

private def spent : Finset ℕ := {3, 5, 7, 19, 31, 3967, 7933}

private def rows : List ℕ := [1, 223, 607, 19423, 155383, 131071, 524287, 1048573]

private def cutoff (c : ℕ) : ℕ := if c = 1 then 9000 else 4000000

private def successors (c : ℕ) : Finset ℕ :=
  if c = 607 then {19423} else if c = 19423 then {155383}
  else if c = 524287 then {1048573} else ∅

private def divisor (p : ℕ) : ℕ :=
  if p = 7135 then 5 else
  if p = 28543 then 17 else
  if p = 38845 then 5 else
  if p = 77695 then 5 else
  if p = 99457 then 271 else
  if p = 114175 then 5 else
  if p = 262141 then 11 else
  if p = 270721 then 11 else
  if p = 310765 then 5 else
  if p = 310783 then 11 else
  if p = 397831 then 7 else
  if p = 456703 then 13 else
  if p = 621535 then 5 else
  if p = 736897 then 7 else
  if p = 1048567 then 13 else
  if p = 1082887 then 13 else
  if p = 1243063 then 89 else
  if p = 1243135 then 5 else
  if p = 1591327 then 73 else
  if p = 1826815 then 5 else
  if p = 2097145 then 5 else
  if p = 2486143 then 11 else
  if p = 2947591 then 89 else
  1

private def classified (c t : ℕ) : Prop :=
  let p := 2 * c * t - 1
  p < cutoff c → 5057 ≤ p → p % 3 = 1 → p ≠ 8191 →
    p ∈ successors c ∨ (1 < divisor p ∧ divisor p < p ∧ divisor p ∣ p)

private instance (c t : ℕ) : Decidable (classified c t) := by
  unfold classified
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem checked_rows :
    ∀ c ∈ rows, ∀ a ∈ List.range 14, ∀ b ∈ List.range 2, ∀ d ∈ List.range 2,
    classified c (2 ^ a * 223 ^ b * 607 ^ d) := by decide +kernel

private theorem row_properties {c : ℕ} (hc : c ∈ rows) (h1 : c ≠ 1) :
    Odd c ∧ 223 ≤ c ∧ ∀ q ∈ core, ¬ c ∣ q + 1 := by
  have all : ∀ c ∈ rows, c ≠ 1 → Odd c ∧ 223 ≤ c ∧ ∀ q ∈ core, ¬ c ∣ q + 1 := by
    decide +kernel
  exact all c hc h1

private theorem support_shape {t : ℕ} (h0 : t ≠ 0) (small : t < 9000)
    (h : ∀ r ∈ t.primeFactors, r ∈ ({2, 223, 607} : Finset ℕ)) :
    ∃ a ∈ List.range 14, ∃ b ∈ List.range 2, ∃ c ∈ List.range 2,
      t = 2 ^ a * 223 ^ b * 607 ^ c := by
  have exp_lt {p e : ℕ} (hp : p.Prime) (high : t < p ^ e) : t.factorization p < e := by
    by_contra! ht
    exact high.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ((hp.pow_dvd_iff_le_factorization h0).mpr ht))
  refine ⟨_, List.mem_range.mpr (exp_lt (p := 2) (e := 14) (by norm_num) (small.trans (by norm_num))),
    _, List.mem_range.mpr (exp_lt (p := 223) (e := 2) (by norm_num) (small.trans (by norm_num))),
    _, List.mem_range.mpr (exp_lt (p := 607) (e := 2) (by norm_num) (small.trans (by norm_num))), ?_⟩
  have total := Nat.prod_factorization_pow_eq_self h0
  rw [Finsupp.prod, Nat.support_factorization] at total
  have extend : (∏ p ∈ t.primeFactors, p ^ t.factorization p) =
      ∏ p ∈ ({2, 223, 607} : Finset ℕ), p ^ t.factorization p := by
    refine Finset.prod_subset (fun r rm => h r rm) fun p _ pm => ?_
    have z : t.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using pm)
    rw [z, pow_zero]
  rw [extend, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at total
  simpa only [mul_assoc] using total.symm

private theorem table_result {c t p : ℕ} (hc : c ∈ rows) (t0 : t ≠ 0) (small : t < 9000)
    (fac : ∀ r ∈ t.primeFactors, r ∈ ({2, 223, 607} : Finset ℕ))
    (eq : p + 1 = 2 * c * t) (lo : 5057 ≤ p) (hi : p < cutoff c)
    (mod3 : p % 3 = 1) (no8191 : p ≠ 8191) (pr : p.Prime) : p ∈ successors c := by
  obtain ⟨a, ha, b, hb, d, hd, hshape⟩ := support_shape t0 small fac
  have check := checked_rows c hc a ha b hb d hd
  rw [← hshape] at check
  unfold classified at check
  have pEq : 2 * c * t - 1 = p := by omega
  simp only [pEq] at check
  rcases check hi lo mod3 no8191 with yes | ⟨hdiv, hbound, hdvd⟩
  · exact yes
  · have impossible := pr.eq_one_or_self_of_dvd _ hdvd
    omega

private theorem odd_factor_shape {K K' m : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (large : ∀ z ∈ N, 100000000000 ≤ z)
    (ban : ∀ p ∈ P, p ∉ core → ∀ q ∈ spent, ¬ q ∣ p + 1)
    {p t : ℕ} (small_core : ∀ r ∈ P, r ≤ t → r ∈ core)
    (hp : p ∈ P) (po : p ∉ core) (small : t < 9000) (td : t ∣ p + 1) :
    ∀ r ∈ t.primeFactors, r ∈ ({2, 223, 607} : Finset ℕ) := by
  intro r rm
  by_cases r2 : r = 2
  · simp [r2]
  have rp := Nat.prime_of_mem_primeFactors rm
  have rd := Nat.dvd_of_mem_primeFactors rm
  have rle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp rm).2.2) rd
  have rsmall := rle.trans_lt small
  have rn : r ∉ N := fun hz => (large r hz).not_gt (by omega)
  have rP := (facts hP hK E).1 r rp r2 rn p hp (rd.trans td)
  have rc := small_core r rP rle
  have notSpent : r ∉ spent := fun h => ban p hp po r h (rd.trans td)
  have remaining : ∀ q ∈ core, q ∉ spent → q = 223 ∨ q = 607 := by decide +kernel
  rcases remaining r rc notSpent with rfl | rfl <;> simp

private theorem simple_mod3 {p : ℕ} (hp : p.Prime) (hlo : 5057 ≤ p)
    (notDvd : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have h0 : p % 3 ≠ 0 := fun hz => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have h2 : p % 3 ≠ 2 := fun h2 => notDvd (by omega)
  omega

private theorem cutoff_core {K K' m : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (large : ∀ z ∈ N, 100000000000 ≤ z)
    (gap : ∀ p ∈ P, p ∉ core → 5057 ≤ p)
    (ban : ∀ p ∈ P, p ∉ core → ∀ q ∈ spent, ¬ q ∣ p + 1)
    (missing : 8191 ∉ P) : ∀ p ∈ P, p < 9000 → p ∈ core := by
  intro p hp hi
  by_contra ho
  have p2 : 2 ∣ p + 1 := by
    rcases (hP p hp).1.eq_two_or_odd with eq | oddp
    · exact ((hP p hp).2 eq).elim
    · omega
  obtain ⟨t, ht⟩ := p2
  have small : t < 9000 := by omega
  have t0 : t ≠ 0 := by omega
  have fac := odd_factor_shape hP hK E large ban (t := t) (fun r hr hle => by
    by_contra hrnot
    have := gap r hr hrnot
    omega) hp ho small (by rw [ht]; exact dvd_mul_left ..)
  have mod3 := simple_mod3 (hP p hp).1 (gap p hp ho) (ban p hp ho 3 (by decide))
  have result := table_result (p := p) (c := 1) (by simp [rows]) t0 small fac
    (by simpa using ht) (gap p hp ho) hi mod3 (fun eq => missing (eq ▸ hp)) (hP p hp).1
  simpa [successors] using result

private theorem low_successor {K K' m : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (large : ∀ z ∈ N, 100000000000 ≤ z)
    (gap : ∀ p ∈ P, p ∉ core → 5057 ≤ p)
    (ban : ∀ p ∈ P, p ∉ core → ∀ q ∈ spent, ¬ q ∣ p + 1)
    (missing : 8191 ∉ P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ rows) (h1 : c ≠ 1)
    (hd : c ∣ p + 1) : 4000000 ≤ p ∨ p ∈ successors c := by
  by_cases hi : 4000000 ≤ p
  · exact Or.inl hi
  right
  obtain ⟨odd, clo, noCore⟩ := row_properties hc h1
  have ho : p ∉ core := fun hc => noCore p hc hd
  have p2 : 2 ∣ p + 1 := by
    rcases (hP p hp).1.eq_two_or_odd with eq | oddp
    · exact ((hP p hp).2 eq).elim
    · omega
  obtain ⟨t, ht⟩ := (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd p2 hd
  have small : t < 9000 := by
    by_contra! h
    have mul := Nat.mul_le_mul (by omega : 446 ≤ 2 * c) h
    omega
  have t0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have fac := odd_factor_shape hP hK E large ban (t := t)
    (fun r hr hle => cutoff_core hP hK E large gap ban missing r hr (hle.trans_lt small))
    hp ho small (by rw [ht]; exact dvd_mul_left ..)
  have mod3 := simple_mod3 (hP p hp).1 (gap p hp ho) (ban p hp ho 3 (by decide))
  exact table_result hc t0 small fac ht (gap p hp ho) (by simpa [cutoff, h1] using hi)
    mod3 (fun eq => missing (eq ▸ hp)) (hP p hp).1

private theorem supplied_setup {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n)
    (sup : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      7933 ∣ 1 + q ^ n.factorization q) :
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) ∧ K ≤ K' ∧
      ((K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      7933 ∣ K' ∧ (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrN
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrN ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance h h2 hs
  rw [hfac] at E
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
      z.Prime ∧ z ∈ S ∧ 2 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    have hzp := Nat.prime_of_mem_primeFactors hzpf
    exact ⟨hzp, hzN, (hzp.pow_dvd_iff_le_factorization hn0).mp ((hS z).mp hzN).2.2⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z →
      c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z : ℕ) : ℚ) ≤
      ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) ^ 2 := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hz2 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
      rw [div_le_iff₀ (by linarith)]
      have h1 : 1 ≤ (z : ℚ) ^ n.factorization z / (z : ℚ) ^ 2 := by
        rw [le_div_iff₀ hz2]
        linarith
      have e : (1 + 1 / (z : ℚ) ^ 2) * (z : ℚ) ^ n.factorization z =
          (z : ℚ) ^ n.factorization z + (z : ℚ) ^ n.factorization z / (z : ℚ) ^ 2 := by ring
      rw [e]
      linarith
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  obtain ⟨q, hq, q2, qe, qd⟩ := sup
  have qp := Nat.prime_of_mem_primeFactors hq
  have qN := (hS q).mpr ⟨qp, q2, (qp.pow_dvd_iff_le_factorization hn0).mpr qe⟩
  have qmem : q ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨q2, hq⟩, qN⟩
  have ksup := qd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) qmem)
  refine ⟨_, _, _, hP, hK, hK1, hratio, E, ksup, fun q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq2, hqp, hqn, _⟩, hqN⟩
    exact ⟨hqp, hq2, hqn, hqN⟩
  · rintro ⟨hqp, hq2, hqn, hqN⟩
    exact ⟨⟨hq2, hqp, hqn, hn0⟩, hqN⟩

private def weight (p : ℕ) : ℚ :=
  if p = 3 then (4 / 3) * ((6 / 5) * ((20 / 19) * ((608 / 607) * ((19424 / 19423) * ((155384 / 155383) * (4000001 / 3999999)))))) else
  if p = 5 then (6 / 5) * ((20 / 19) * ((608 / 607) * ((19424 / 19423) * ((155384 / 155383) * (4000001 / 3999999))))) else
  if p = 7 then (8 / 7) * ((224 / 223) * (4000001 / 3999999)) else
  if p = 19 then (20 / 19) * ((608 / 607) * ((19424 / 19423) * ((155384 / 155383) * (4000001 / 3999999)))) else
  if p = 31 then (32 / 31) * ((3968 / 3967) * ((7934 / 7933))) else
  if p = 3967 then (3968 / 3967) * ((7934 / 7933)) else
  if p = 7933 then (7934 / 7933) else
  if p = 127 then 1 else
  if p = 8191 then 1 else
  if p = 223 then (224 / 223) * (4000001 / 3999999) else
  if p = 131071 then (131072 / 131071) * (4000001 / 3999999) else
  if p = 155383 then (155384 / 155383) * (4000001 / 3999999) else
  if p = 1048573 then (1048574 / 1048573) * (4000001 / 3999999) else
  if p = 607 then (608 / 607) * ((19424 / 19423) * ((155384 / 155383) * (4000001 / 3999999))) else
  if p = 19423 then (19424 / 19423) * ((155384 / 155383) * (4000001 / 3999999)) else
  if p = 524287 then (524288 / 524287) * ((1048574 / 1048573) * (4000001 / 3999999)) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem weight_range {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h127 : 127 ∉ P) (h8191 : 8191 ∉ P) {p : ℕ} (hp : p ∈ P) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases ep3 : p = 3
  · subst p; norm_num [weight]
  by_cases ep5 : p = 5
  · subst p; norm_num [weight]
  by_cases ep7 : p = 7
  · subst p; norm_num [weight]
  by_cases ep19 : p = 19
  · subst p; norm_num [weight]
  by_cases ep31 : p = 31
  · subst p; norm_num [weight]
  by_cases ep3967 : p = 3967
  · subst p; norm_num [weight]
  by_cases ep7933 : p = 7933
  · subst p; norm_num [weight]
  by_cases ep127 : p = 127
  · subst p; exact absurd hp h127
  by_cases ep8191 : p = 8191
  · subst p; exact absurd hp h8191
  by_cases ep223 : p = 223
  · subst p; norm_num [weight]
  by_cases ep131071 : p = 131071
  · subst p; norm_num [weight]
  by_cases ep155383 : p = 155383
  · subst p; norm_num [weight]
  by_cases ep1048573 : p = 1048573
  · subst p; norm_num [weight]
  by_cases ep607 : p = 607
  · subst p; norm_num [weight]
  by_cases ep19423 : p = 19423
  · subst p; norm_num [weight]
  by_cases ep524287 : p = 524287
  · subst p; norm_num [weight]
  simp only [weight, ep3, ep5, ep7, ep19, ep31, ep3967, ep7933, ep127, ep8191, ep223, ep131071, ep155383, ep1048573, ep607, ep19423, ep524287, if_false]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem weighted_step {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h127 : 127 ∉ P) (h8191 : 8191 ∉ P)
    (test : ∀ {p c : ℕ}, p ∈ P → c ∈ rows → c ≠ 1 → c ∣ p + 1 →
      4000000 ≤ p ∨ p ∈ successors c)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223) (T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607)
    (T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967) (T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933)
    (T7933 : ∀ p ∈ P, ¬ 7933 ∣ p + 1)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p + 1)
    (different : weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have haveRange := fun p hp => weight_range hP h127 h8191 (p := p) hp
  by_cases ec3 : c = 3
  · subst c
    obtain rfl := T3 p hp hd
    norm_num [weight]
  by_cases ec5 : c = 5
  · subst c
    obtain rfl := T5 p hp hd
    norm_num [weight]
  by_cases ec7 : c = 7
  · subst c
    obtain rfl := T7 p hp hd
    norm_num [weight]
  by_cases ec19 : c = 19
  · subst c
    obtain rfl := T19 p hp hd
    norm_num [weight]
  by_cases ec31 : c = 31
  · subst c
    obtain rfl := T31 p hp hd
    norm_num [weight]
  by_cases ec3967 : c = 3967
  · subst c
    obtain rfl := T3967 p hp hd
    norm_num [weight]
  by_cases ec7933 : c = 7933
  · subst c
    exact (T7933 p hp hd).elim
  by_cases ec127 : c = 127
  · subst c
    exact absurd hc h127
  by_cases ec8191 : c = 8191
  · subst c
    exact absurd hc h8191
  by_cases ec223 : c = 223
  · subst c
    rcases test (c := 223) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · simp [successors] at h
  by_cases ec131071 : c = 131071
  · subst c
    rcases test (c := 131071) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · simp [successors] at h
  by_cases ec155383 : c = 155383
  · subst c
    rcases test (c := 155383) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · simp [successors] at h
  by_cases ec1048573 : c = 1048573
  · subst c
    rcases test (c := 1048573) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · simp [successors] at h
  by_cases ec607 : c = 607
  · subst c
    rcases test (c := 607) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · have ep : p = 19423 := by simpa [successors] using h
      subst p; norm_num [weight]
  by_cases ec19423 : c = 19423
  · subst c
    rcases test (c := 19423) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · have ep : p = 155383 := by simpa [successors] using h
      subst p; norm_num [weight]
  by_cases ec524287 : c = 524287
  · subst c
    rcases test (c := 524287) hp (by simp [rows]) (by norm_num) hd with h | h
    · exact step_ge (t := 4000000) (by norm_num) h (haveRange p hp).2 (by norm_num [weight])
    · have ep : p = 1048573 := by simpa [successors] using h
      subst p; norm_num [weight]
  exact (different (by simp [weight, ec3, ec5, ec7, ec19, ec31, ec3967, ec7933, ec127, ec8191, ec223, ec131071, ec155383, ec1048573, ec607, ec19423, ec524287])).elim

private theorem kernel_below {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (sizes : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (adm : ∏ z ∈ S, ((z : ℚ) + 1) / (z - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    (divs : ∀ p ∈ core, p ∣ n)
    (gapN : ∀ q, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967)
    (ha : 48 ≤ padicValNat 2 n) (no8191 : ¬ 8191 ∣ n)
    (sup : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      7933 ∣ 1 + q ^ n.factorization q) : ∃ p ∈ S, p < 100000000000 := by
  by_contra! large
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by norm_num : 1 ≤ 48).trans ha)
  have low : ∀ z ∈ S, 2100 ≤ z := fun z hz => (by norm_num : 2100 ≤ 100000000000).trans (large z hz)
  have hN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((rep z).mp hz).1, sizes z hz⟩
  obtain ⟨K, K', P, hP, hK, _, hKr0, E, supplied, hmem⟩ := supplied_setup hn rep h2 sup
  have hKr := hKr0.trans (kk_bound (N := S) (Z := S) subset_rfl low (adm_hY hN adm))
  have outside {p : ℕ} (hp : p < 100000000000) : p ∉ S := fun pm => (large p pm).not_gt hp
  have base : core ⊆ P := by
    intro p hp
    have numeric : p.Prime ∧ p ≠ 2 ∧ p < 100000000000 := by
      simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact (hmem p).mpr ⟨numeric.1, numeric.2.1, divs p hp, outside numeric.2.2⟩
  have gap : ∀ p ∈ P, p ∉ core → 5057 ≤ p := by
    intro p hp ho
    by_contra! h
    obtain ⟨pr, p2, pd, _⟩ := (hmem p).mp hp
    rcases gapN p pr pd h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p2 rfl
    all_goals simp [core] at ho
  have h127 : 127 ∉ P := fun hp =>
    (by norm_num : ¬ (5057 : ℕ) ≤ 127) (gap 127 hp (by simp [core]))
  have h8191 : 8191 ∉ P := fun hp => no8191 ((hmem 8191).mp hp).2.2.1
  obtain ⟨_, _, unique, _, _, _, _, noSecond⟩ := facts hP hK E
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    unique 3 (by norm_num) (by norm_num) (outside (p := 3) (by norm_num))
      p hp 5 (base (by simp [core])) hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    unique 5 (by norm_num) (by norm_num) (outside (p := 5) (by norm_num))
      p hp 19 (base (by simp [core])) hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    unique 7 (by norm_num) (by norm_num) (outside (p := 7) (by norm_num))
      p hp 223 (base (by simp [core])) hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    unique 19 (by norm_num) (by norm_num) (outside (p := 19) (by norm_num))
      p hp 607 (base (by simp [core])) hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 3967 := fun p hp hd =>
    unique 31 (by norm_num) (by norm_num) (outside (p := 31) (by norm_num))
      p hp 3967 (base (by simp [core])) hd (by norm_num)
  have T3967 : ∀ p ∈ P, 3967 ∣ p + 1 → p = 7933 := fun p hp hd =>
    unique 3967 (by norm_num) (by norm_num) (outside (p := 3967) (by norm_num))
      p hp 7933 (base (by simp [core])) hd (by norm_num)
  have T7933 : ∀ p ∈ P, ¬ 7933 ∣ p + 1 :=
    noSecond 7933 (by norm_num) (by norm_num) (outside (p := 7933) (by norm_num)) supplied
  have ban : ∀ p ∈ P, p ∉ core → ∀ q ∈ spent, ¬ q ∣ p + 1 := by
    intro p hp po q qmem hd
    simp only [spent, Finset.mem_insert, Finset.mem_singleton] at qmem
    rcases qmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact po ((T3 p hp hd).symm ▸ (by simp [core] : 5 ∈ core))
    · exact po ((T5 p hp hd).symm ▸ (by simp [core] : 19 ∈ core))
    · exact po ((T7 p hp hd).symm ▸ (by simp [core] : 223 ∈ core))
    · exact po ((T19 p hp hd).symm ▸ (by simp [core] : 607 ∈ core))
    · exact po ((T31 p hp hd).symm ▸ (by simp [core] : 3967 ∈ core))
    · exact po ((T3967 p hp hd).symm ▸ (by simp [core] : 7933 ∈ core))
    · exact T7933 p hp hd
  have test {p c : ℕ} (hp : p ∈ P) (hc : c ∈ rows) (h1 : c ≠ 1) (hd : c ∣ p + 1) :=
    low_successor hP hK E large gap ban h8191 hp hc h1 hd
  refine masterU hP hN hK hKr low (1 / 3000000) (by norm_num)
    (fun U hu => smooth_mass (N := S) (U := U) (fun z hz => (hN z hz).1) large
      (fun z hz => (sizes z hz).2) adm hu)
    E ha T3 weight (fun p hp => weight_range hP h127 h8191 (p := p) hp) ?_ ?_ ?_
  · intro p hp c hc hd _ dif
    exact weighted_step hP h127 h8191 test T3 T5 T7 T19 T31 T3967 T7933 hp hc hd dif
  · intro q qmem
    simp only [smallRoots, Finset.mem_insert, Finset.mem_singleton] at qmem
    rcases qmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · norm_num [smallRoots, Finset.prod_insert, weight]

/-- The least repeated prime is below one million. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ¬ 4 ∣ n.factorization q ∧ 7933 ∣ 1 + q^n.factorization q) →
    (∃ r ∈ S, r < 1000000) → padicValNat 2 n ≤ A

/-- An intermediate repeated prime is present and none is below one million. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ¬ 8191 ∣ n → 7933 ∣ n →
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ¬ 4 ∣ n.factorization q ∧ 7933 ∣ 1 + q^n.factorization q) →
    (∀ r ∈ S, 1000000 ≤ r) → (∃ r ∈ S, r < 100000000000) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn ns S rep sizes adm h4 h3 h5 h7 h19 hN h16 h64 h31 gap h223 h607 h3967 hlo thin no8191 h7933 supplier
  have divs : ∀ p ∈ core, p ∣ n := by
    intro p hp
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h7933
  have sup : ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      7933 ∣ 1 + q ^ n.factorization q := by
    obtain ⟨q, hq, h2, hr, _, hd⟩ := supplier
    exact ⟨q, hq, h2, hr, hd⟩
  have bound := kernel_below hn rep sizes adm divs gap hlo no8191 sup
  by_cases small : ∃ p ∈ S, p < 1000000
  · exact (ha n hn ns S rep sizes adm h4 h3 h5 h7 h19 hN h16 h64 h31 gap h223 h607 h3967 hlo
      thin no8191 h7933 supplier small).trans (le_max_left _ _)
  · have large : ∀ p ∈ S, 1000000 ≤ p := fun p hp => le_of_not_gt fun h => small ⟨p, hp, h⟩
    exact (hb n hn ns S rep sizes adm h4 h3 h5 h7 h19 hN h16 h64 h31 gap h223 h607 h3967 hlo
      thin no8191 h7933 supplier large bound).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R2
