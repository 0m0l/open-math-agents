import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2
import Mathlib

open Finset Filter Real
open scoped Topology

private lemma primeLogBudget (T : ℕ) (hT : 1 < T) :
    ∑ p ∈ (range (T+1)).filter Nat.Prime, Real.log (p : ℝ) / p ≤ 2 * Real.log (T : ℝ) := by
  let S := (range (T+1)).filter Nat.Prime
  let n := T.factorial
  have hn : n ≠ 0 := Nat.factorial_ne_zero _
  have tpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ T := by
    intro p hp
    have hh := mem_filter.mp hp
    exact ⟨hh.2, Nat.lt_succ_iff.mp (mem_range.mp hh.1)⟩
  have subset : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp0, hpT⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hp0, Nat.dvd_factorial hp0.pos hpT, hn⟩
  have budget : ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
    have e : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
      Nat.prod_factorization_pow_eq_self hn
    have e' : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by exact_mod_cast e
    rw [← e', Real.log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero))]
    simp_rw [Real.log_pow]
    refine sum_le_sum_of_subset_of_nonneg subset ?_
    intro p hp _
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)
  have hfac : Real.log (n : ℝ) ≤ T * Real.log (T : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos T) (by exact_mod_cast Nat.factorial_le_pow T)
  have term : ∀ p ∈ S, Real.log (p : ℝ) / p * ((T : ℝ) / 2) ≤
      (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    obtain ⟨hp0, hpT⟩ := hs p hp
    have qpos : 1 ≤ T / p := Nat.div_pos hpT hp0.pos
    have hm := Nat.div_add_mod T p
    have hr := Nat.mod_lt T hp0.pos
    have hq : T ≤ 2 * p * (T / p) := by
      nlinarith [Nat.mul_le_mul_left p qpos]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0.one_lt.le
    have hf : T / p ≤ n.factorization p := by
      have hl := Nat.factorization_factorial hp0 (Nat.lt_succ_self (Nat.log p T))
      change _ ≤ T.factorial.factorization p
      rw [hl]
      have hm1 : 1 ∈ Ico 1 ((Nat.log p T).succ) := by
        have : 1 ≤ Nat.log p T := (Nat.le_log_iff_pow_le hp0.one_lt (by omega)).2 (by simpa using hpT)
        exact mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa only [pow_one] using (single_le_sum (f := fun i : ℕ => T / p ^ i) (fun _ _ => Nat.zero_le _) hm1)
    have hqR : (T : ℝ) / 2 / p ≤ (↑(T / p) : ℝ) := by
      apply (div_le_iff₀ hpR).2
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      have h := (show (T : ℝ) ≤ 2 * p * (↑(T / p) : ℝ) by exact_mod_cast hq)
      nlinarith
    have hfR : (↑(T / p) : ℝ) ≤ (n.factorization p : ℝ) := by exact_mod_cast hf
    have h' := mul_le_mul_of_nonneg_right (hqR.trans hfR) (Real.log_nonneg hp1)
    calc
      _ = ((T : ℝ) / 2 / p) * Real.log (p : ℝ) := by ring
      _ ≤ _ := h'
  have hsum := sum_le_sum term
  rw [← sum_mul] at hsum
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (T : ℝ) / 2)
  calc
    _ ≤ Real.log (n : ℝ) := hsum.trans budget
    _ ≤ T * Real.log (T : ℝ) := hfac
    _ = 2 * Real.log (T : ℝ) * ((T : ℝ) / 2) := by ring

private lemma expWeight (e : ℝ) (he : 0 < e) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ r : ℕ, D ≤ r → (r : ℝ) * (3/4 : ℝ) ^ (r-1) ≤ e := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 3/4) (by norm_num)
  have ht : Tendsto (fun r : ℕ => (r : ℝ) * (3/4 : ℝ)^r) atTop (𝓝 0) := by
    simpa only [pow_one] using hs.tendsto_atTop_zero
  obtain ⟨D, hD⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show (0 : ℝ) < e * (3/4) by positivity)))
  refine ⟨max 1 D, le_max_left .., fun r hr => ?_⟩
  have h1 : 1 ≤ r := (le_max_left 1 D).trans hr
  have h := hD r ((le_max_right 1 D).trans hr)
  change (r : ℝ) * (3/4 : ℝ)^r < e * (3/4) at h
  have hpow : (3/4 : ℝ)^r = (3/4 : ℝ)^(r-1) * (3/4) := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  rw [hpow, ← mul_assoc] at h
  linarith

private lemma scaleLog {p T : ℕ} (hp : 1 < p) (hT : 1 < T)
    (hr : 1 ≤ Nat.log p T) : Real.log (T : ℝ) ≤ 2 * (Nat.log p T : ℝ) * Real.log (p : ℝ) := by
  have ht := Nat.lt_pow_succ_log_self hp T
  have h := Real.log_le_log (by exact_mod_cast (show 0 < T by omega))
    (show (T : ℝ) ≤ (p : ℝ) ^ (Nat.log p T).succ by exact_mod_cast ht.le)
  rw [Real.log_pow, Nat.cast_succ] at h
  have hp0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.le)
  have hrR : (1 : ℝ) ≤ Nat.log p T := by exact_mod_cast hr
  nlinarith


private noncomputable def residues (p i s : ℕ) : Finset ℕ := by
  classical
  exact (range (p ^ (s+1))).filter fun x => x % p = i ∧ ∀ j ∈ Icc 1 (s+1), 2 * (x % p^j) < p^j

private lemma mem_residues {p i s x : ℕ} :
    x ∈ residues p i s ↔ x < p^(s+1) ∧ x % p = i ∧ ∀ j ∈ Icc 1 (s+1), 2*(x % p^j) < p^j := by
  classical
  simp only [residues, mem_filter, mem_range]

private lemma digitBound (p i s : ℕ) (hp : 0 < p) :
    (residues p i s).card ≤ (p/2+1)^s := by
  induction s with
  | zero =>
    simp only [pow_zero]
    have h : residues p i 0 ⊆ {i} := by
      intro x hx
      obtain ⟨hx0, hxi, _⟩ := mem_residues.mp hx
      rw [pow_one] at hx0
      rw [Nat.mod_eq_of_lt hx0] at hxi
      simpa using hxi
    simpa using card_le_card h
  | succ s ih =>
    let q := p^(s+1)
    have qpos : 0 < q := pow_pos hp _
    have hq : p^(s+1+1) = q*p := pow_succ _ _
    have hcard : (residues p i (s+1)).card ≤ ((residues p i s) ×ˢ range (p/2+1)).card := by
      apply card_le_card_of_injOn (fun x => (x % q, x / q))
      · intro x hx
        obtain ⟨hxu, hxi, hall⟩ := mem_residues.mp hx
        apply mem_product.mpr
        constructor
        · apply mem_residues.mpr
          refine ⟨Nat.mod_lt x qpos, ?_, ?_⟩
          · have hdiv : p ∣ q := by
              dsimp only [q]
              rw [pow_succ]
              exact dvd_mul_left _ _
            rw [Nat.mod_mod_of_dvd _ hdiv, hxi]
          · intro j hj
            have hj' := mem_Icc.mp hj
            have hd : p^j ∣ q := pow_dvd_pow _ hj'.2
            rw [Nat.mod_mod_of_dvd _ hd]
            exact hall j (mem_Icc.mpr ⟨hj'.1, by omega⟩)
        · have hb := hall (s+1+1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [Nat.mod_eq_of_lt hxu, hq] at hb
          have hl := Nat.mul_div_le x q
          have hmul : q * (2 * (x/q)) < q * p := by
            calc
              _ = 2 * (q * (x/q)) := by ring
              _ ≤ 2*x := Nat.mul_le_mul_left 2 hl
              _ < _ := hb
          have hh := Nat.lt_of_mul_lt_mul_left hmul
          apply mem_range.mpr
          change x/q < p/2+1
          omega
      · intro x _ y _ h
        have ha := congrArg Prod.fst h
        have hb := congrArg Prod.snd h
        change x%q = y%q at ha
        change x/q = y/q at hb
        calc
          x = q*(x/q) + x%q := (Nat.div_add_mod _ _).symm
          _ = q*(y/q) + y%q := by rw [ha,hb]
          _ = y := Nat.div_add_mod _ _
    rw [card_product, card_range] at hcard
    rw [pow_succ]
    exact hcard.trans (Nat.mul_le_mul_right _ ih)

private def nb (M t : ℕ) : ℕ := M*(t+1)-1

private lemma nb_pos {M t : ℕ} (hM : 0 < M) : 0 < M*(t+1) := by positivity

private lemma nb_ge {M t : ℕ} : M ≤ nb M t + 1 := by
  have h := Nat.mul_le_mul_left M (show 1 ≤ t+1 by omega)
  simp only [mul_one] at h
  dsimp only [nb]
  omega

private lemma nb_succ {M t : ℕ} (hM : 0 < M) : nb M t + 1 = M*(t+1) := by
  have h := nb_pos (t:=t) hM
  dsimp only [nb]
  omega

private noncomputable def exceptional (T M p i : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter fun t => p ∣ nb M t - i ∧
    ∀ j ∈ Ico 1 (2 * nb M t + 1), 2*(nb M t % p^j) < p^j

private lemma mem_exceptional {T M p i t : ℕ} : t ∈ exceptional T M p i ↔
    t < T ∧ p ∣ nb M t - i ∧ ∀ j ∈ Ico 1 (2 * nb M t + 1), 2*(nb M t % p^j) < p^j := by
  classical
  simp only [exceptional, mem_filter, mem_range]

private lemma exceptionCount {T M p i s : ℕ} (hp : 1 < p) (cop : (p^(s+1)).Coprime M)
    (hi : i < M) (hip : i < p) :
    (exceptional T M p i).card ≤ (T / (p^(s+1)) + 1) * (p/2+1)^s := by
  let q := p^(s+1)
  have qpos : 0 < q := pow_pos (by omega) _
  have hiM : 0 < M := by omega
  have hcard : (exceptional T M p i).card ≤ ((range (T/q+1)) ×ˢ residues p i s).card := by
    apply card_le_card_of_injOn (fun t => (t/q, nb M t % q))
    · intro t h
      obtain ⟨ht, hdvd, hall⟩ := mem_exceptional.mp h
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht.le)), ?_⟩
      apply mem_residues.mpr
      refine ⟨Nat.mod_lt _ qpos, ?_, ?_⟩
      · have hni : i ≤ nb M t := by have := nb_ge (M:=M) (t:=t); omega
        have hmod : i ≡ nb M t [MOD p] := (Nat.modEq_iff_dvd' hni).2 hdvd
        have pd : p ∣ q := by
          dsimp only [q]
          rw [pow_succ]
          exact dvd_mul_left _ _
        rw [Nat.mod_mod_of_dvd _ pd, ← hmod, Nat.mod_eq_of_lt hip]
      · intro j hj
        obtain ⟨hj0,hj1⟩ := mem_Icc.mp hj
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hj1 : p^j ∣ q)]
        by_cases h : j < 2 * nb M t + 1
        · exact hall j (mem_Ico.mpr ⟨hj0,h⟩)
        · have hjlarge : 2 * nb M t ≤ j := by omega
          exact lt_of_le_of_lt ((Nat.mul_le_mul_left 2 (Nat.mod_le _ _)).trans hjlarge)
            (Nat.lt_pow_self hp)
    · intro x _ y _ h
      have hb := congrArg Prod.fst h
      have hr : nb M x ≡ nb M y [MOD q] := congrArg Prod.snd h
      have ha := hr.add_right (c := 1)
      rw [nb_succ hiM, nb_succ hiM] at ha
      have hz := Nat.ModEq.cancel_left_of_coprime cop ha
      have hm : x ≡ y [MOD q] := Nat.ModEq.add_right_cancel' 1 hz
      change x/q = y/q at hb
      change x%q = y%q at hm
      calc
        x = q*(x/q) + x%q := (Nat.div_add_mod _ _).symm
        _ = q*(y/q) + y%q := by rw [hb,hm]
        _ = y := Nat.div_add_mod _ _
  rw [card_product, card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_left _ (digitBound p i s (by omega)))

private lemma divFloorBound {T q : ℕ} (hq : 0 < q) (hqT : q ≤ T) :
    (T : ℝ) / (2 * q) ≤ (↑(T/q) : ℝ) := by
  have hdiv : 1 ≤ T/q := Nat.div_pos hqT hq
  have hm := Nat.mul_le_mul_left q hdiv
  have h := Nat.lt_mul_div_succ T hq
  have h' : T ≤ (T/q) * (2*q) := by nlinarith only [hm, h]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * q)).2
  exact_mod_cast h'

private lemma halfPowBound {T q : ℕ} (hq : 0 < q) (hqT : q ≤ T) :
    ((T/q : ℕ) : ℝ) + 1 ≤ 2*(T : ℝ)/q := by
  have hdiv : 1 ≤ T/q := Nat.div_pos hqT hq
  have h := Nat.mul_div_le T q
  have he : (T/q+1) * q ≤ 2*T := by nlinarith only [Nat.mul_le_mul_left q hdiv,h]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < q)).2
  exact_mod_cast he

private lemma perPair {T M p i D : ℕ} {e : ℝ} (hT : 1 < T) (hp : 3 ≤ p)
    (hD : 1 ≤ D) (he : ∀ r : ℕ, D ≤ r → (r : ℝ) * (3/4 : ℝ) ^ (r-1) ≤ e)
    (hcut : p^D ≤ T) (hi : i < M) (hip : i < p) (cop : p.Coprime M) :
    ((exceptional T M p i).card : ℝ) * Real.log (T : ℝ) ≤
      (4 * T * e) * (Real.log (p : ℝ) / p) := by
  let r := Nat.log p T
  let s := r-1
  have hr : D ≤ r := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hcut
  have hrs : s+1 = r := Nat.sub_add_cancel (hD.trans hr)
  have hp0 : 0 < p := by omega
  have qpos : 0 < p^r := pow_pos hp0 _
  have hqT : p^r ≤ T := Nat.pow_log_le_self _ (by omega)
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT.le)
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hcast : ((p/2+1 : ℕ) : ℝ) ≤ (3/4 : ℝ) * p := by
    have hb : 4*(p/2+1) ≤ 3*p := by omega
    have hbR : 4 * (↑(p/2+1 : ℕ) : ℝ) ≤ 3*(p : ℝ) := by exact_mod_cast hb
    linarith
  have hdigit : ((p/2+1 : ℕ) : ℝ)^s ≤ ((3/4 : ℝ)*p)^s :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hcast _
  have ex := exceptionCount (s := s) (T := T) (by omega : 1 < p) (cop.pow_left _) hi hip
  rw [hrs] at ex
  have exR : ((exceptional T M p i).card : ℝ) ≤ ((↑(T/p^r : ℕ) : ℝ)+1) * ((p/2+1 : ℕ) : ℝ)^s := by
    exact_mod_cast ex
  have hfrac : (2*(T : ℝ)/((p : ℝ)^r))*(((3/4 : ℝ)*p)^s) =
      (2*(T : ℝ)/p)*((3/4 : ℝ)^s) := by
    rw [← hrs, pow_succ, mul_pow]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
    field_simp [hpR]
  have hex : ((exceptional T M p i).card : ℝ) ≤ (2*(T : ℝ)/p)*((3/4 : ℝ)^s) := by
    refine exR.trans ?_
    rw [← hfrac]
    have hfloor := halfPowBound qpos hqT
    push_cast only [Nat.cast_pow] at hfloor
    exact mul_le_mul hfloor hdigit (by positivity) (by positivity)
  change _ ≤ (4 * T * e) * (Real.log (p : ℝ) / p)
  have hscale : Real.log (T : ℝ) ≤ 2*(r : ℝ)*Real.log (p : ℝ) := scaleLog (by omega) hT (hD.trans hr)
  calc
    _ ≤ ((2*(T : ℝ)/p)*((3/4 : ℝ)^s))*Real.log (T : ℝ) := mul_le_mul_of_nonneg_right hex hlogT
    _ ≤ ((2*(T : ℝ)/p)*((3/4 : ℝ)^s))*(2*(r : ℝ)*Real.log (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = ((r : ℝ)*((3/4 : ℝ)^s)) * (4*(T : ℝ)*(Real.log (p : ℝ)/p)) := by ring
    _ ≤ e * (4*(T : ℝ)*(Real.log (p : ℝ)/p)) := mul_le_mul_of_nonneg_right (he r hr) (by positivity)
    _ = _ := by ring

private lemma rareWindows (k B : ℕ) (hB : 2*(k+1) ≤ B) :
    ∃ d L : ℕ, ∀ T ≥ L,
      let M := B.factorial ^ 2
      ∃ E : Finset ℕ, E.card ≤ (k+1)*(T/B) ∧
        ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          let n := M*(t+1)-1
          p^d ≤ 2*M*T → p ∣ n-i →
            (∀ j ∈ Ico 1 (2*n+1), 2*(n%p^j)<p^j) → t ∈ E := by
  classical
  let M := B.factorial ^ 2
  let e : ℝ := 1/(16*B)
  have hBpos : 0 < B := by omega
  have hepos : 0 < e := by dsimp [e]; positivity
  have hM : k < M := by
    have hm := Nat.self_le_factorial B
    have h := Nat.le_pow (a := B.factorial) (by decide : 0 < 2)
    exact (show k < B by omega).trans_le (hm.trans h)
  obtain ⟨D,hD,he⟩ := expWeight e hepos
  refine ⟨2*D, 2*M+B+2, fun T hT => ?_⟩
  change ∃ E : Finset ℕ, E.card ≤ (k+1)*(T/B) ∧ _
  have hT1 : 1 < T := by omega
  have hT2 : 2*M ≤ T := by omega
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT1)
  let S := (range (T+1)).filter Nat.Prime
  let P := S.filter fun p => B < p ∧ p^D ≤ T
  let bad (i : ℕ) := P.biUnion (fun p => exceptional T M p i)
  let E := (range (k+1)).biUnion bad
  refine ⟨E, ?_, ?_⟩
  · rw [← card_range (k+1)]
    apply card_biUnion_le_card_mul
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hsum : ∑ p ∈ P, ((exceptional T M p i).card : ℝ) * Real.log (T : ℝ) ≤
        ∑ p ∈ P, (4*(T : ℝ)*e)*(Real.log (p : ℝ)/p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp0,hbp,hpw⟩ := mem_filter.mp hp
      have prime := (mem_filter.mp hp0).2
      have cop0 : p.Coprime B.factorial := prime.coprime_iff_not_dvd.mpr
        (fun hd => (not_le_of_gt hbp) (prime.dvd_factorial.mp hd))
      exact perPair hT1 (by omega) hD he hpw (hi'.trans_lt hM) (by omega) (cop0.pow_right _)
    have hbudget : ∑ p ∈ P, Real.log (p : ℝ)/p ≤ 2*Real.log (T : ℝ) := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans (primeLogBudget T hT1)
      intro p hp _
      have hp0 := (mem_filter.mp hp).2
      have hR : (1 : ℝ) ≤ p := by exact_mod_cast hp0.one_lt.le
      positivity
    have hfloor := divFloorBound hBpos (show B ≤ T by omega)
    have hscale : 8*(T : ℝ)*e ≤ (↑(T/B) : ℝ) := by
      convert hfloor using 1
      dsimp only [e]
      ring
    have hsum' : (∑ p ∈ P, ((exceptional T M p i).card : ℝ)) ≤ (↑(T/B) : ℝ) := by
      apply le_of_mul_le_mul_right _ hlogT
      rw [← sum_mul, ← mul_sum] at hsum
      calc
        _ ≤ (4*(T : ℝ)*e) * (∑ p ∈ P, Real.log (p : ℝ)/p) := hsum
        _ ≤ (4*(T : ℝ)*e) * (2*Real.log (T : ℝ)) := mul_le_mul_of_nonneg_left hbudget (by positivity)
        _ = (8*(T : ℝ)*e)*Real.log (T : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hscale hlogT.le
    exact card_biUnion_le.trans (by exact_mod_cast hsum')
  · intro t ht i hi p pp hpB n hcut hdvd hall
    change p^(2*D) ≤ 2*M*T at hcut
    have hpd : p^D ≤ T := by
      have hh := hcut.trans (Nat.mul_le_mul_right T hT2)
      rw [Nat.mul_comm 2 D, pow_mul, ← pow_two] at hh
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
    have hpT : p ≤ T := (Nat.le_pow (by omega : 0 < D)).trans hpd
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩,hpB,hpd⟩
    · exact mem_exceptional.mpr ⟨ht,hdvd,hall⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2.H2 := rareWindows
