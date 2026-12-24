-- Credit: @MBimrose
-- Formalizes the proof of Wenjie Fang, arXiv:2207.12906 (https://arxiv.org/abs/2207.12906)
import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/- Proof of the odd-weird box H4 via a second-order AM-GM tail bound. -/

open Finset ArithmeticFunction

namespace BoxH4

def prodPow (slots : List (Nat × Nat)) : Nat :=
  (slots.map fun x => x.1 ^ x.2).prod

def geomProd (slots : List (Nat × Nat)) : Nat :=
  (slots.map fun x => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i).prod

lemma prime_not_dvd_prod {p : Nat} (hp : p.Prime) :
    ∀ {L : List (Nat × Nat)}, (∀ x ∈ L, x.1.Prime) →
      (∀ x ∈ L, x.1 ≠ p) →
      (L.map fun x => x.1 ^ x.2).prod ≠ 0 →
      ¬ p ∣ (L.map fun x => x.1 ^ x.2).prod := by
  intro L hprime hne hpos
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  | cons a t ih =>
    intro hdvd
    rw [List.map_cons, List.prod_cons] at hdvd
    have hpa : a.1.Prime := hprime a (by simp)
    have hpa_ne : a.1 ≠ p := hne a (by simp)
    have hnot : ¬ p ∣ a.1 ^ a.2 := by
      intro h
      have h1 : p ∣ a.1 := hp.dvd_of_dvd_pow h
      exact hpa_ne ((Nat.prime_dvd_prime_iff_eq hp hpa).mp h1).symm
    have htprime : ∀ x ∈ t, x.1.Prime := by intro x hx; exact hprime x (by simp [hx])
    have htne : ∀ x ∈ t, x.1 ≠ p := by intro x hx; exact hne x (by simp [hx])
    have htpos : (t.map fun x => x.1 ^ x.2).prod ≠ 0 := by
      intro h0
      apply hpos
      simp [List.prod_cons, h0]
    have hrest : ¬ p ∣ (t.map fun x => x.1 ^ x.2).prod := ih htprime htne htpos
    exact (hp.dvd_mul.mp hdvd).elim hnot hrest

lemma map_pow_prod_ne_zero (L : List (Nat × Nat))
    (h : ∀ x ∈ L, x.1.Prime) : (L.map fun x => x.1 ^ x.2).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (pow_ne_zero _ (h a (by simp)).ne_zero)
      (ih (fun x hx => h x (by simp [hx])))

lemma sigma_prod_pow_list (L : List (Nat × Nat))
    (hprime : ∀ x ∈ L, x.1.Prime)
    (hnd : (L.map Prod.fst).Nodup) :
    ArithmeticFunction.sigma 1 (prodPow L) = geomProd L := by
  induction L with
  | nil => simp [prodPow, geomProd]
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    have hp : p.Prime := hprime (p,e) (by simp)
    have hrestprime : ∀ x ∈ t, x.1.Prime := by
      intro x hx; exact hprime x (by simp [hx])
    have hrestnd : (t.map Prod.fst).Nodup := by
      simpa using (List.nodup_cons.mp hnd).2
    have hpnotmem : p ∉ t.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hne : ∀ x ∈ t, x.1 ≠ p := by
      intro x hx hxp
      apply hpnotmem
      rw [← hxp]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have htpos : (t.map fun x => x.1 ^ x.2).prod ≠ 0 :=
      map_pow_prod_ne_zero t hrestprime
    have hnotdvd : ¬ p ∣ (t.map fun x => x.1 ^ x.2).prod :=
      prime_not_dvd_prod hp hrestprime hne htpos
    have hcop : Nat.Coprime (p ^ e) (t.map fun x => x.1 ^ x.2).prod := by
      have hpcop : Nat.Coprime p (t.map fun x => x.1 ^ x.2).prod :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr hnotdvd
      rcases e with _ | e
      · simp
      · rw [Nat.coprime_pow_left_iff (Nat.succ_pos e)]
        exact hpcop
    calc
      ArithmeticFunction.sigma 1 (prodPow ((p, e) :: t)) =
          ArithmeticFunction.sigma 1 ((p ^ e) * (t.map fun x => x.1 ^ x.2).prod) := by
            simp [prodPow, List.map_cons, List.prod_cons]
      _ = ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 (t.map fun x => x.1 ^ x.2).prod := by
            rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
      _ = (∑ i ∈ Finset.range (e + 1), p ^ i) * geomProd t := by
            have ih' : ArithmeticFunction.sigma 1 ((t.map fun x => x.1 ^ x.2).prod) = geomProd t := by
              simpa [prodPow] using ih hrestprime hrestnd
            rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ih']
      _ = geomProd ((p, e) :: t) := by
            simp [geomProd, List.map_cons, List.prod_cons]

private lemma geom_tail (l : List Nat) :
    (l.map (fun p : Nat => ((p,1) : Nat×Nat)) |>.map (fun x : Nat×Nat =>
      ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i)).prod =
    (l.map (fun p : Nat => p + 1)).prod := by
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [Finset.sum_range_succ]
  omega

private lemma prod_powersetCard_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℝ) :
    (∏ t ∈ s.powersetCard 1, ∏ x ∈ t, a x) = ∏ x ∈ s, a x := by
  classical
  rw [Finset.powersetCard_one]
  simp

private lemma sum_powersetCard_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℝ) :
    (∑ t ∈ s.powersetCard 1, ∏ x ∈ t, a x) = ∑ x ∈ s, a x := by
  classical
  rw [Finset.powersetCard_one]
  simp

private lemma prod_powersetCard_two {α : Type*} [DecidableEq α] (s : Finset α) (a : α → ℝ) :
    (∏ t ∈ s.powersetCard 2, ∏ x ∈ t, a x) = (∏ x ∈ s, a x) ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp)]
      simp
  | insert y s hy ih =>
      have hpc := Finset.powersetCard_succ_insert (s:=s) (x:=y) hy 1
      norm_num at hpc
      rw [hpc]
      have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (fun t => insert y t)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        rcases ht2 with ⟨u, hu, rfl⟩
        have hts : insert y u ⊆ s := (Finset.mem_powersetCard.mp ht1).1
        exact hy (hts (Finset.mem_insert_self y u))
      rw [Finset.prod_union hdisj]
      rw [ih]
      have hinj : Set.InjOn (fun t : Finset α => insert y t) (s.powersetCard 1 : Set (Finset α)) := by
        intro u hu v hv huv
        have huy : y ∉ u := by
          intro hyu
          have hus : u ⊆ s := (Finset.mem_powersetCard.mp hu).1
          exact hy (hus hyu)
        have hvy : y ∉ v := by
          intro hyv
          have hvs : v ⊆ s := (Finset.mem_powersetCard.mp hv).1
          exact hy (hvs hyv)
        have := congrArg (fun z : Finset α => z.erase y) huv
        simpa [Finset.erase_insert huy, Finset.erase_insert hvy] using this
      rw [Finset.prod_image (fun u hu v hv huv => hinj hu hv huv)]
      have hprod_insert : ∀ t ∈ s.powersetCard 1,
          (∏ x ∈ insert y t, a x) = a y * (∏ x ∈ t, a x) := by
        intro t ht
        have hyt : y ∉ t := by
          intro hyu
          have hts : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
          exact hy (hts hyu)
        rw [Finset.prod_insert hyt]
      rw [Finset.prod_congr rfl hprod_insert]
      rw [Finset.prod_mul_distrib]
      rw [Finset.prod_const]
      have hcard1 : (s.powersetCard 1).card = s.card := by
        rw [Finset.card_powersetCard]; simp
      rw [hcard1]
      rw [prod_powersetCard_one s a]
      by_cases hs0 : s.card = 0
      · have hs : s = ∅ := Finset.card_eq_zero.mp hs0
        subst s
        simp
      · have hpos : 0 < s.card := Nat.pos_of_ne_zero hs0
        rw [Finset.prod_insert hy]
        have hcardins : (insert y s).card = s.card + 1 := Finset.card_insert_of_notMem hy
        rw [hcardins, Nat.add_sub_cancel, mul_pow]
        have hpow : (∏ x ∈ s, a x) ^ (s.card - 1) * (∏ x ∈ s, a x)
            = (∏ x ∈ s, a x) ^ s.card := by
          rw [← pow_succ, Nat.sub_add_cancel hpos]
        calc
          (∏ x ∈ s, a x) ^ (s.card - 1) * (a y ^ s.card * ∏ x ∈ s, a x)
              = a y ^ s.card * ((∏ x ∈ s, a x) ^ (s.card - 1) * (∏ x ∈ s, a x)) := by ring
          _ = a y ^ s.card * (∏ x ∈ s, a x) ^ s.card := by rw [hpow]

private lemma one_add_sum_add_pairs_le_prod (s : Finset Nat) (a : Nat → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hcard : s.card = 7) :
    1 + (∑ x ∈ s, a x) + (∑ t ∈ s.powersetCard 2, ∏ x ∈ t, a x)
      ≤ ∏ x ∈ s, (1 + a x) := by
  classical
  rw [Finset.prod_one_add, Finset.sum_powerset]
  let F : Nat → ℝ := fun j => ∑ t ∈ s.powersetCard j, ∏ x ∈ t, a x
  have hFnonneg : ∀ j, 0 ≤ F j := by
    intro j
    dsimp [F]
    exact Finset.sum_nonneg fun t ht =>
      Finset.prod_nonneg fun x hx => ha x ((Finset.mem_powersetCard.mp ht).1 hx)
  have hF0 : F 0 = 1 := by
    dsimp [F]
    rw [Finset.powersetCard_zero]
    simp
  have hF1 : F 1 = ∑ x ∈ s, a x := by
    dsimp [F]
    exact sum_powersetCard_one s a
  have hF2 : F 2 = ∑ t ∈ s.powersetCard 2, ∏ x ∈ t, a x := by dsimp [F]
  have hsub : ({0, 1, 2} : Finset Nat) ⊆ Finset.range (s.card + 1) := by
    intro j hj
    rw [hcard]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := F) hsub
    (fun j hj hjn => hFnonneg j)
  have hS : ∑ j ∈ ({0, 1, 2} : Finset Nat), F j = F 0 + F 1 + F 2 := by
    simp
    ring
  rw [hS, hF0, hF1, hF2] at hle
  simpa [F, hcard] using hle

private lemma tail_ratio_lower (l : List Nat) (hlen : l.length = 7)
    (hnd : l.Nodup) (hpos : ∀ p ∈ l, 0 < p)
    (hcap : (l.prod : ℝ) < (505/4 : ℝ)^7) :
    (1 : ℝ) + 7/(505/4 : ℝ) + 21/(505/4 : ℝ)^2
      < ((l.map (fun p : Nat => p + 1)).prod : ℝ) / (l.prod : ℝ) := by
  classical
  let s : Finset Nat := l.toFinset
  have hcard : s.card = 7 := by
    dsimp [s]
    exact (List.toFinset_card_of_nodup hnd).trans hlen
  have hPnat : (∏ x ∈ s, x) = l.prod := by
    dsimp [s]
    simpa using List.prod_toFinset (f := id) hnd
  have hQnat : (∏ x ∈ s, (x+1)) = (l.map (fun p => p+1)).prod := by
    dsimp [s]
    simpa using List.prod_toFinset (f := fun x : Nat => x+1) hnd
  have hP : (∏ x ∈ s, (x : ℝ)) = (l.prod : ℝ) := by
    rw [← hPnat]
    push_cast
    rfl
  have hQ : (∏ x ∈ s, ((x : ℝ) + 1)) = ((l.map (fun p : Nat => p + 1)).prod : ℝ) := by
    rw [← hQnat]
    push_cast
    rfl
  have hxpos : ∀ x ∈ s, 0 < (x : ℝ) := by
    intro x hx
    exact_mod_cast hpos x (by
      dsimp [s] at hx
      exact List.mem_toFinset.mp hx)
  have hPpos : 0 < ∏ x ∈ s, (x : ℝ) :=
    Finset.prod_pos fun x hx => hxpos x hx
  have hPcap : (∏ x ∈ s, (x : ℝ)) < (505/4 : ℝ)^7 := by
    rw [hP]; exact hcap
  let a : Nat → ℝ := fun x => (x : ℝ)⁻¹
  have ha_pos : ∀ x ∈ s, 0 < a x := by
    intro x hx
    dsimp [a]
    exact inv_pos.mpr (hxpos x hx)
  have ha_nonneg : ∀ x ∈ s, 0 ≤ a x := fun x hx => (ha_pos x hx).le
  have hApos : 0 < ∏ x ∈ s, a x :=
    Finset.prod_pos fun x hx => ha_pos x hx
  have hprod_a : (∏ x ∈ s, a x) = ((∏ x ∈ s, (x : ℝ)))⁻¹ := by
    dsimp [a]
    rw [Finset.prod_inv_distrib]
  have hprod_gt : (((505/4 : ℝ)⁻¹)^7) < ∏ x ∈ s, a x := by
    rw [hprod_a, inv_pow]
    exact (inv_lt_inv₀ (by positivity) hPpos).mpr hPcap
  have hTinv_pos : (0 : ℝ) < (505/4 : ℝ)⁻¹ := by positivity
  have hgeom1 := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) a
    (fun _ _ => by positivity) (by simp [hcard]) ha_nonneg
  have hgeom1' : (∏ x ∈ s, a x) ^ ((7 : ℝ)⁻¹) ≤ (∑ x ∈ s, a x) / 7 := by
    have h := hgeom1
    simp only [one_mul] at h
    have hprod_rpow : (∏ x ∈ s, a x ^ (1 : ℝ)) = ∏ x ∈ s, a x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Real.rpow_one]
    have hsum_w : (∑ x ∈ s, (1 : ℝ)) = (7 : ℝ) := by
      simp [hcard]
    rw [hprod_rpow, hsum_w] at h
    exact h
  have hroot1 : ((505/4 : ℝ)⁻¹) < (∏ x ∈ s, a x) ^ ((7 : ℝ)⁻¹) := by
    have h := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ ((505/4 : ℝ)⁻¹)^7)
      hprod_gt (show (0 : ℝ) < ((7 : ℝ)⁻¹) by norm_num)
    convert h using 1
    rw [← Real.rpow_natCast ((505/4 : ℝ)⁻¹) 7]
    rw [← Real.rpow_mul (le_of_lt hTinv_pos)]
    norm_num
  have he1 : 7 * ((505/4 : ℝ)⁻¹) < ∑ x ∈ s, a x := by
    have h7le : (7 : ℝ) * ((∏ x ∈ s, a x) ^ ((7 : ℝ)⁻¹)) ≤ ∑ x ∈ s, a x := by
      have h := mul_le_mul_of_nonneg_left hgeom1' (by norm_num : (0 : ℝ) ≤ 7)
      have hsimp : (7 : ℝ) * ((∑ x ∈ s, a x) / 7) = ∑ x ∈ s, a x := by ring
      linarith
    have h7lt : (7 : ℝ) * ((505/4 : ℝ)⁻¹) < 7 * ((∏ x ∈ s, a x) ^ ((7 : ℝ)⁻¹)) := by
      exact mul_lt_mul_of_pos_left hroot1 (by norm_num)
    exact lt_of_lt_of_le h7lt h7le
  -- e2 via AMGM over pair subsets
  let P2 : Finset (Finset Nat) := s.powersetCard 2
  let z : Finset Nat → ℝ := fun t => ∏ x ∈ t, a x
  have hz_nonneg : ∀ t ∈ P2, 0 ≤ z t := by
    intro t ht
    exact Finset.prod_nonneg fun x hx => ha_nonneg x ((Finset.mem_powersetCard.mp ht).1 hx)
  have hcardP2 : P2.card = 21 := by
    dsimp [P2]
    rw [Finset.card_powersetCard, hcard]
    decide
  have hcardP2pos : (0 : ℝ) < (P2.card : ℝ) := by rw [hcardP2]; norm_num
  have hgeom2 := Real.geom_mean_le_arith_mean P2 (fun _ => (1 : ℝ)) z
    (fun _ _ => by positivity) (by simp [hcardP2]) hz_nonneg
  have hpairprod : (∏ t ∈ P2, z t) = (∏ x ∈ s, a x) ^ 6 := by
    dsimp [P2, z]
    rw [prod_powersetCard_two s a, hcard]
  have hprod6 : ((∏ x ∈ s, a x) ^ 6) > (((505/4 : ℝ)⁻¹)^7)^6 := by
    exact pow_lt_pow_left₀ hprod_gt (by positivity) (by norm_num)
  have hbasepow : (((505/4 : ℝ)⁻¹)^2)^21 < (∏ x ∈ s, a x) ^ 6 := by
    convert hprod6 using 1; ring_nf
  have hroot2 : (((505/4 : ℝ)⁻¹)^2) < ((∏ x ∈ s, a x) ^ 6) ^ ((21 : ℝ)⁻¹) := by
    have h := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ (((505/4 : ℝ)⁻¹)^2)^21)
      hbasepow (show (0 : ℝ) < ((21 : ℝ)⁻¹) by norm_num)
    convert h using 1
    rw [← Real.rpow_natCast (((505/4 : ℝ)⁻¹)^2) 21]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ ((505/4 : ℝ)⁻¹)^2)]
    norm_num
  have hgeom2' : ((∏ x ∈ s, a x) ^ 6) ^ ((21 : ℝ)⁻¹) ≤ (∑ t ∈ P2, z t) / 21 := by
    have h := hgeom2
    simp only [one_mul] at h
    have hprod_rpow : (∏ t ∈ P2, z t ^ (1 : ℝ)) = ∏ t ∈ P2, z t := by
      refine Finset.prod_congr rfl fun t ht => ?_
      rw [Real.rpow_one]
    have hsum_w : (∑ t ∈ P2, (1 : ℝ)) = (21 : ℝ) := by
      simp [hcardP2]
    rw [hprod_rpow, hsum_w, hpairprod] at h
    exact h
  have he2 : 21 * (((505/4 : ℝ)⁻¹)^2) < ∑ t ∈ P2, z t := by
    have hmul := mul_le_mul_of_nonneg_left hgeom2' (by positivity : (0 : ℝ) ≤ 21)
    have h21 : 21 * (((505/4 : ℝ)⁻¹)^2) < 21 * ((∏ x ∈ s, a x) ^ 6) ^ ((21 : ℝ)⁻¹) := by
      nlinarith
    nlinarith
  have hmain := one_add_sum_add_pairs_le_prod s a ha_nonneg hcard
  have hstrict : (1 : ℝ) + 7 * ((505/4 : ℝ)⁻¹) + 21 * (((505/4 : ℝ)⁻¹)^2)
      < 1 + (∑ x ∈ s, a x) + (∑ t ∈ P2, z t) := by
    nlinarith
  have hfinal : (1 : ℝ) + 7 * ((505/4 : ℝ)⁻¹) + 21 * (((505/4 : ℝ)⁻¹)^2)
      < ∏ x ∈ s, (1 + a x) := lt_of_lt_of_le hstrict hmain
  have hQoverP : (∏ x ∈ s, (1 + a x)) =
      (∏ x ∈ s, ((x : ℝ) + 1)) / (∏ x ∈ s, (x : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro x hx
    have hxne : (x : ℝ) ≠ 0 := ne_of_gt (hxpos x hx)
    dsimp [a]
    field_simp [hxne]
  rw [← hP, ← hQ]
  have hfinal' : (1 : ℝ) + 7 * ((505/4 : ℝ)⁻¹) + 21 * (((505/4 : ℝ)⁻¹)^2)
      < (∏ x ∈ s, ((x : ℝ) + 1)) / (∏ x ∈ s, (x : ℝ)) := by
    rw [← hQoverP]
    exact hfinal
  have hconst : (1 : ℝ) + 7 * ((505/4 : ℝ)⁻¹) + 21 * (((505/4 : ℝ)⁻¹)^2)
      = 1 + 7/(505/4 : ℝ) + 21/(505/4 : ℝ)^2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hconst] at hfinal'
  exact hfinal'

end BoxH4

open BoxH4

namespace BoxH4


private lemma prod_pow_pos (L : List (Nat × Nat))
    (h : ∀ x ∈ L, Nat.Prime x.1) : 0 < (L.map fun x => x.1 ^ x.2).prod := by
  apply List.prod_pos
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  exact pow_pos (h x hx).pos _

private def locked (s : Nat × Nat × Bool) (x : Nat × Nat) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma forall₂_fsts {slots : List (Nat × Nat × Bool)} {xs : List (Nat × Nat)}
    (h : List.Forall₂ locked slots xs) :
    slots.map Prod.fst = xs.map Prod.fst := by
  induction h with
  | nil => simp
  | cons hst htail ih =>
    rcases hst with ⟨_, hpeq, _, _⟩
    simp [hpeq, ih]

private lemma forall₂_prod_dvd {slots : List (Nat × Nat × Bool)} {xs : List (Nat × Nat)}
    (h : List.Forall₂ locked slots xs) :
    (slots.map fun s => s.1 ^ s.2.1).prod ∣ (xs.map fun x => x.1 ^ x.2).prod := by
  induction h with
  | nil => simp
  | cons hst htail ih =>
    rcases hst with ⟨_, hpeq, hle, _⟩
    simp only [List.map_cons, List.prod_cons]
    rw [hpeq]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hle) ih

private lemma tail_facts (ys : List (Nat × Nat)) (cut : Nat)
    (h : ys.foldr (fun x (rest : Nat → Prop) p =>
      p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ => True) cut) :
    (∀ p ∈ ys.map Prod.fst, cut ≤ p ∧ 2 < p ∧ Nat.Prime p ∧ 0 < p) ∧
    (ys.map Prod.fst).prod ∣ (ys.map fun x => x.1 ^ x.2).prod := by
  induction ys generalizing cut with
  | nil => simp
  | cons a ys ih =>
    rcases a with ⟨p, e⟩
    simp only [List.foldr_cons] at h
    obtain ⟨hcut, h2, hpr, _, he, htail⟩ := h
    obtain ⟨hinfo, hdvd⟩ := ih (p + 2) htail
    constructor
    · intro q hq
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact ⟨hcut, h2, hpr, hpr.pos⟩
      · obtain ⟨h1, h2', h3, h4⟩ := hinfo q hmem
        exact ⟨by omega, h2', h3, h4⟩
    · simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_dvd_mul (dvd_pow_self p he.ne') hdvd

end BoxH4

open BoxH4


theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4
  intro fitsBox closed xs ys data order
  obtain ⟨hx, hy, hlen⟩ := data
  let slotData : List (Nat × Nat × Bool) :=
    [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,2,false)]
  have hx' : List.Forall₂ locked slotData xs := hx
  have hpref : (slotData.map fun s => s.1 ^ s.2.1).prod ∣
      (xs.map fun x => x.1 ^ x.2).prod := forall₂_prod_dvd hx'
  have hpref_val : (slotData.map fun s => s.1 ^ s.2.1).prod = 1959945 := by
    norm_num [slotData]
  have hD0dvd : 1959945 ∣ (xs.map fun x => x.1 ^ x.2).prod := by
    rw [← hpref_val]; exact hpref
  obtain ⟨htail_info, htail_dvd⟩ := tail_facts ys 25 hy
  let l : List Nat := ys.map Prod.fst
  have hlenl : l.length = 7 := by simpa [l] using hlen
  have hposl : ∀ p ∈ l, 0 < p := fun p hp => (htail_info p hp).2.2.2
  have hprimel : ∀ p ∈ l, Nat.Prime p := fun p hp => (htail_info p hp).2.2.1
  have hsort : l.Pairwise (· < ·) :=
    (List.pairwise_map (f := Prod.fst)).mpr
      (order.2.sublist (List.sublist_append_right xs ys))
  have hndl : l.Nodup := hsort.imp (fun h => ne_of_lt h)
  intro n cap weird hprim
  have hn_eq : n = (xs.map fun x => x.1 ^ x.2).prod *
      (ys.map fun x => x.1 ^ x.2).prod := by
    unfold n
    rw [List.map_append, List.prod_append]
  have hnpos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos
      (prod_pow_pos xs (fun x hx => order.1 x (List.mem_append_left ys hx)))
      (prod_pow_pos ys (fun x hx => order.1 x (List.mem_append_right xs hx)))
  have hD0l_dvd : 1959945 * l.prod ∣ n := by
    rw [hn_eq]
    exact Nat.mul_dvd_mul hD0dvd htail_dvd
  have hLpos : 0 < l.prod := List.prod_pos (fun p hp => hposl p hp)
  have hD0l_le : 1959945 * l.prod ≤ n := Nat.le_of_dvd hnpos hD0l_dvd
  have hD0l_lt : 1959945 * l.prod < 10^21 := lt_of_le_of_lt hD0l_le cap
  have hLbound : (l.prod : ℝ) < (505/4 : ℝ)^7 := by
    have hDLreal : (1959945 : ℝ) * (l.prod : ℝ) < (10 : ℝ)^21 := by
      exact_mod_cast hD0l_lt
    have hbig : (10 : ℝ)^21 < (1959945 : ℝ) * (505/4 : ℝ)^7 := by norm_num
    nlinarith
  have hratio : (1 : ℝ) + 7/(505/4 : ℝ) + 21/(505/4 : ℝ)^2 <
      ((l.map (fun p : Nat => p + 1)).prod : ℝ) / (l.prod : ℝ) :=
    tail_ratio_lower l hlenl hndl hposl hLbound
  let Q : Nat := (l.map (fun p : Nat => p + 1)).prod
  let d : Nat := 85215 * l.prod
  have hBdvd : 85215 ∣ (xs.map fun x => x.1 ^ x.2).prod :=
    dvd_trans (by decide) hD0dvd
  have hd_dvd : d ∣ n := by
    rw [hn_eq]
    exact Nat.mul_dvd_mul hBdvd htail_dvd
  have hd_lt : d < n := by
    have hlt : d < 1959945 * l.prod := by
      unfold d
      exact Nat.mul_lt_mul_of_pos_right (by norm_num) hLpos
    omega
  have hd_mem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩
  let baseSlots : List (Nat × Nat) := [(3,1),(5,1),(13,1),(19,1),(23,1)]
  let tailSlots : List (Nat × Nat) := l.map (fun p => (p,1))
  let allSlots : List (Nat × Nat) := baseSlots ++ tailSlots
  have hprod_d : prodPow allSlots = d := by
    simp [prodPow, allSlots, baseSlots, tailSlots, d, List.map_map, Function.comp_def]
    ring
  have hprime_all : ∀ x ∈ allSlots, x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp [baseSlots] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hprimel p hp
  have hnd_all : (allSlots.map Prod.fst).Nodup := by
    have hxs : slotData.map Prod.fst = xs.map Prod.fst := forall₂_fsts hx'
    have hmap : allSlots.map Prod.fst = (xs ++ ys).map Prod.fst := by
      calc
        allSlots.map Prod.fst = baseSlots.map Prod.fst ++ tailSlots.map Prod.fst := by
          simp [allSlots, List.map_append]
        _ = slotData.map Prod.fst ++ ys.map Prod.fst := by
          simp [baseSlots, tailSlots, slotData, l]
        _ = xs.map Prod.fst ++ ys.map Prod.fst := by rw [hxs]
        _ = (xs ++ ys).map Prod.fst := by rw [List.map_append]
    rw [hmap]
    have hpair : ((xs ++ ys).map Prod.fst).Pairwise (· < ·) :=
      (List.pairwise_map (f := Prod.fst)).mpr order.2
    exact hpair.imp (fun h => ne_of_lt h)
  have hsig_d : ArithmeticFunction.sigma 1 d = 161280 * Q := by
    have hsig := sigma_prod_pow_list allSlots hprime_all hnd_all
    have hgeom : geomProd allSlots = 161280 * Q := by
      have hb : geomProd baseSlots = 161280 := by
        norm_num [geomProd, baseSlots, Finset.sum_range_succ]
      have ht : geomProd tailSlots = Q := by
        dsimp [geomProd, tailSlots, Q]
        exact geom_tail l
      rw [show allSlots = baseSlots ++ tailSlots from rfl]
      simp only [geomProd, List.map_append, List.prod_append]
      rw [show (List.map (fun x : Nat × Nat => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i) baseSlots).prod = geomProd baseSlots from rfl,
        show (List.map (fun x : Nat × Nat => ∑ i ∈ Finset.range (x.2 + 1), x.1 ^ i) tailSlots).prod = geomProd tailSlots from rfl,
        hb, ht]
    rw [← hprod_d, ← hgeom]
    exact hsig
  have hlposR : (0 : ℝ) < (l.prod : ℝ) := by exact_mod_cast hLpos
  have hratio' : ((1 : ℝ) + 7/(505/4 : ℝ) + 21/(505/4 : ℝ)^2) * (l.prod : ℝ) < (Q : ℝ) := by
    have := (lt_div_iff₀ hlposR).mp hratio
    simpa [Q, mul_comm] using this
  have hconst_gt : (170430/161280 : ℝ) <
      (1 : ℝ) + 7/(505/4 : ℝ) + 21/(505/4 : ℝ)^2 := by norm_num
  have hfactor : (170430/161280 : ℝ) * (l.prod : ℝ) < (Q : ℝ) :=
    lt_trans (mul_lt_mul_of_pos_right hconst_gt hlposR) hratio'
  have hsig_gt : (2 * d : ℝ) < (ArithmeticFunction.sigma 1 d : ℝ) := by
    have hdcast : (d : ℝ) = 85215 * (l.prod : ℝ) := by simp [d]
    rw [hsig_d, hdcast, Nat.cast_mul, Nat.cast_ofNat]
    have hmul := mul_lt_mul_of_pos_left hfactor (by norm_num : (0 : ℝ) < 161280)
    have hleft : (161280 : ℝ) * ((170430/161280 : ℝ) * (l.prod : ℝ))
        = 170430 * (l.prod : ℝ) := by
      field_simp
    have hright : (161280 : ℝ) * (Q : ℝ) = 161280 * (Q : ℝ) := rfl
    have h2d : (2 : ℝ) * (85215 * (l.prod : ℝ)) = 170430 * (l.prod : ℝ) := by ring
    rw [h2d]
    linarith
  have hsig_gt_nat : 2 * d < ArithmeticFunction.sigma 1 d := by
    exact_mod_cast hsig_gt
  have hab : Nat.Abundant d := by
    unfold Nat.Abundant
    have hsigsum : ArithmeticFunction.sigma 1 d = ∑ i ∈ d.divisors, i :=
      ArithmeticFunction.sigma_one_apply d
    rw [hsigsum] at hsig_gt_nat
    have hsplit := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  have hdef : d.Deficient := hprim d hd_mem
  unfold Nat.Deficient at hdef
  unfold Nat.Abundant at hab
  omega
