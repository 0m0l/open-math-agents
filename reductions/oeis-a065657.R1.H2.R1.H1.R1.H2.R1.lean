import OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1

/-! Two comparisons bound the ratio when five and seven divide the argument
and eleven does not. The five-prime case has a finite gap certificate. -/
namespace OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a065657 Finset

private theorem golden_bounds : (1618033988 / 1000000000 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < 1618033989 / 1000000000 := by
  have hlo : (2236067976 / 1000000000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (2236067978 / 1000000000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

set_option maxRecDepth 4096 in
private theorem totient_fine : (98845053 : ℕ).totient = 61089600 := by
  rw [show (98845053 : ℕ) = 3 * (23 * (53 * (151 * 179))) by decide,
    Nat.totient_mul (by decide : (3 : ℕ).Coprime (23 * (53 * (151 * 179)))),
    Nat.totient_mul (by decide : (23 : ℕ).Coprime (53 * (151 * 179))),
    Nat.totient_mul (by decide : (53 : ℕ).Coprime (151 * 179)),
    Nat.totient_mul (by decide : (151 : ℕ).Coprime 179),
    Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 23),
    Nat.totient_prime (by decide : Nat.Prime 53),
    Nat.totient_prime (by decide : Nat.Prime 151),
    Nat.totient_prime (by decide +kernel : Nat.Prime 179)]

set_option maxRecDepth 4096 in
private theorem totient_coarse : (656121 : ℕ).totient = 405504 := by
  rw [show (656121 : ℕ) = 3 * (23 * (37 * 257)) by decide,
    Nat.totient_mul (by decide : (3 : ℕ).Coprime (23 * (37 * 257))),
    Nat.totient_mul (by decide : (23 : ℕ).Coprime (37 * 257)),
    Nat.totient_mul (by decide : (37 : ℕ).Coprime 257),
    Nat.totient_prime (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 23),
    Nat.totient_prime (by decide : Nat.Prime 37),
    Nat.totient_prime (by decide +kernel : Nat.Prime 257)]

private theorem digit_lift {x r : ℕ} (hx : 0 < x) (hr : 0 < r) (hcap : x < 10^r) :
    ∃ t : ℕ, 10^(r-1) ≤ x * 3^t ∧ x * 3^t < 10^r := by
  have hex : ∃ t : ℕ, 10^(r-1) ≤ x * 3^t := by
    have grow (t : ℕ) : t ≤ 3^t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ)^t := by positivity
        rw [pow_succ]
        omega
    let t := 10^(r-1)
    have hmul := Nat.mul_le_mul_right (3^t) (show 1 ≤ x by omega)
    rw [one_mul] at hmul
    exact ⟨t, (grow t).trans hmul⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero => simpa [he] using hcap
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : x * 3^j < 10^(r-1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      x * 3^(j+1) = 3 * (x * 3^j) := by rw [pow_succ]; ring
      _ < 3 * 10^(r-1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10^(r-1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10^r := by
        calc
          _ = 10^(r-1+1) := by rw [pow_succ, Nat.mul_comm]
          _ = _ := congrArg (fun t : ℕ => 10^t) (by omega)

private theorem totient_scale {x : ℕ} (h3 : 3 ∣ x) (t : ℕ) :
    (x * 3^t).totient = x.totient * 3^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hd : 3 ∣ x * 3^t := dvd_mul_of_dvd_left h3 _
    calc
      (x * 3^(t+1)).totient = (3*(x*3^t)).totient := by congr 1; rw [pow_succ]; ring
      _ = 3 * (x*3^t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = x.totient * 3^(t+1) := by rw [ih, pow_succ]; ring

private theorem bounds_from_comparison {x r n : ℕ} (hx : 0 < x) (h3 : 3 ∣ x)
    (hr : 0 < r) (hcap : x < 10^r) (hn : n ∈ M r) (hphi : Real.goldenRatio ≤ (x : ℝ)/x.totient) :
    2*Real.goldenRatio - (x : ℝ)/x.totient ≤ (n : ℝ)/n.totient ∧
      (n : ℝ)/n.totient ≤ (x : ℝ)/x.totient := by
  obtain ⟨t, hLo, hHi⟩ := digit_lift hx hr hcap
  have he : OMA.S_oeis_a065657.dist (x*3^t) = (x : ℝ)/x.totient - Real.goldenRatio := by
    unfold OMA.S_oeis_a065657.dist
    rw [totient_scale h3]
    push_cast
    have h : ((x : ℝ)*3^t) / ((x.totient : ℝ)*3^t) = (x : ℝ)/x.totient :=
      mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))
    rw [h, abs_of_nonneg (sub_nonneg.mpr hphi)]
  have h := hn.2.2 (x * 3^t) hLo hHi
  rw [he] at h
  unfold OMA.S_oeis_a065657.dist at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor <;> linarith

private theorem narrow_ratio {r n : ℕ} (hr : 8 ≤ r) (hn : n ∈ M r) :
    (161803392 / 100000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ 161803406 / 100000000 := by
  have hCap : 98845053 < (10 : ℕ)^r := (by decide : 98845053 < (10 : ℕ)^8).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr)
  have hPhi : Real.goldenRatio ≤ ((98845053 : ℕ) : ℝ)/((98845053 : ℕ).totient : ℝ) := by
    rw [totient_fine]
    linarith [golden_bounds.2]
  obtain ⟨hLo,hHi⟩ := bounds_from_comparison (by decide : 0 < (98845053 : ℕ)) (by decide)
    (by omega) hCap hn hPhi
  rw [totient_fine] at hLo hHi
  have hR : (161803392 / 100000000 : ℝ) ≤ (n : ℝ) / n.totient ∧
      (n : ℝ) / n.totient ≤ 161803406 / 100000000 := by
    constructor <;> linarith [hLo,hHi,golden_bounds.1]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.2

private theorem coarse_ratio {r n : ℕ} (hr : 6 ≤ r) (hn : n ∈ M r) :
    (161802967 / 100000000 : ℚ) ≤ (n : ℚ) / n.totient ∧
      (n : ℚ) / n.totient ≤ 161803830 / 100000000 := by
  have hCap : 656121 < (10 : ℕ)^r := (by decide : 656121 < (10 : ℕ)^6).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr)
  have hPhi : Real.goldenRatio ≤ ((656121 : ℕ) : ℝ)/((656121 : ℕ).totient : ℝ) := by
    rw [totient_coarse]
    linarith [golden_bounds.2]
  obtain ⟨hLo,hHi⟩ := bounds_from_comparison (by decide : 0 < (656121 : ℕ)) (by decide)
    (by omega) hCap hn hPhi
  rw [totient_coarse] at hLo hHi
  have hR : (161802967 / 100000000 : ℝ) ≤ (n : ℝ) / n.totient ∧
      (n : ℝ) / n.totient ≤ 161803830 / 100000000 := by
    constructor <;> linarith [hLo,hHi,golden_bounds.1]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hR.2

private def factor (p : ℕ) : ℚ := p / ((p : ℚ) - 1)

private theorem factor_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold factor
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem factor_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    factor q ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpqQ : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold factor
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith only [hpqQ])

private theorem factor_add_inv {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℚ) + 1 / p ≤ factor p := by
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have he : factor p = 1 + 1 / ((p : ℚ)-1) := by
    unfold factor
    field_simp [show (p : ℚ) - 1 ≠ 0 by linarith] <;> ring
  rw [he]
  have hInv := one_div_le_one_div_of_le (by linarith : 0 < (p : ℚ)-1)
    (by linarith : (p : ℚ)-1 ≤ p)
  linarith only [hInv]

private theorem ratio_euler {n : ℕ} (hn : 0 < n) :
    (n : ℚ) / n.totient = ∏ p ∈ n.primeFactors, factor p := by
  have ht : (0 : ℚ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hProd : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    exact Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hcast : (∏ p ∈ n.primeFactors, ((p : ℚ)-1)) =
      (↑(∏ p ∈ n.primeFactors, (p-1)) : ℚ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
  simp only [factor, Finset.prod_div_distrib]
  rw [hcast, ← Nat.cast_prod]
  apply (div_eq_div_iff ht.ne' (by exact_mod_cast hProd.ne')).mpr
  exact_mod_cast (Nat.totient_mul_prod_primeFactors n).symm.trans (mul_comm _ _)

private def low (fine : Bool) : ℚ := if fine then 161803392/100000000 else 161802967/100000000
private def high (fine : Bool) : ℚ := if fine then 161803406/100000000 else 161803830/100000000
private def baseline : ℚ := 35/24
private def pair (p q : ℕ) : ℚ := baseline * factor p * factor q
private def triple (p q u : ℕ) : ℚ := pair p q * factor u

private theorem pair_nonneg {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) : 0 ≤ pair p q :=
  mul_nonneg (mul_nonneg (by norm_num [baseline]) (zero_le_one.trans (factor_ge_one hp)))
    (zero_le_one.trans (factor_ge_one hq))

private theorem triple_antitone {p q u a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hp : a ≤ p) (hq : b ≤ q) (hu : c ≤ u) : triple p q u ≤ triple a b c := by
  have hA := factor_antitone ha hp
  have hB := factor_antitone hb hq
  have hC := factor_antitone hc hu
  have h0 : 0 ≤ baseline := by norm_num [baseline]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hA h0) hB
      (zero_le_one.trans (factor_ge_one (hb.trans hq)))
      (mul_nonneg h0 (zero_le_one.trans (factor_ge_one ha))))
    hC (zero_le_one.trans (factor_ge_one (hc.trans hu))) (pair_nonneg ha hb)

private def cut (p q : ℕ) : ℕ :=
  let c := 161803399 * 24 * (p-1) * (q-1)
  c / (c - 100000000 * 35 * p * q)

private def misses (fine : Bool) (p q u : ℕ) : Prop :=
  ¬ (u.Prime ∧ low fine ≤ triple p q u ∧ triple p q u ≤ high fine)

private instance (fine : Bool) (p q u : ℕ) : Decidable (misses fine p q u) := by
  unfold misses
  infer_instance

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem verified_intervals (fine : Bool) (ip : Fin 17) :
    ∀ iq : Fin 76,
      let p := ip.val+13
      let q := iq.val+13
      p.Prime → q.Prime → p < q →
      high fine < pair p q ∨
      (let c := cut p q
       6 ≤ c ∧ high fine < triple p q (c-4) ∧ triple p q (c+4) < low fine ∧
       ∀ j : Fin 7, misses fine p q (c-3+j.val)) ∨
      (fine = false ∧ high fine < triple p q 2600) := by
  cases fine <;> fin_cases ip <;> decide +kernel

private theorem five_certificate (fine : Bool) {p q u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (h13 : 13 ≤ p) (hpq : p < q) (hqu : q < u)
    (hLo : low fine ≤ triple p q u) (hHi : triple p q u ≤ high fine) :
    fine = false ∧ 2600 < u := by
  have hP : p < 30 := by
    by_contra! h
    have hc : triple 30 30 30 < low fine := by cases fine <;> norm_num [triple,pair,baseline,low,factor]
    exact ((hLo.trans (triple_antitone (by decide : 2 ≤ 30) (by decide) (by decide)
      h (by omega) (by omega))).trans_lt hc).false
  have hQ : q < 89 := by
    by_contra! h
    have hc : triple 13 89 89 < low fine := by cases fine <;> norm_num [triple,pair,baseline,low,factor]
    exact ((hLo.trans (triple_antitone (by decide : 2 ≤ 13) (by decide : 2 ≤ 89) (by decide)
      h13 h (by omega))).trans_lt hc).false
  let ip : Fin 17 := ⟨p-13,by omega⟩
  let iq : Fin 76 := ⟨q-13,by omega⟩
  have hIp : ip.val+13 = p := by dsimp [ip]; omega
  have hIq : iq.val+13 = q := by dsimp [iq]; omega
  have hp' : (ip.val+13).Prime := by rwa [hIp]
  have hq' : (iq.val+13).Prime := by rwa [hIq]
  have hpq' : ip.val+13 < iq.val+13 := by rwa [hIp,hIq]
  have h := verified_intervals fine ip iq hp' hq' hpq'
  rw [hIp,hIq] at h
  rcases h with hbad | hgap | ⟨hFine,hBig⟩
  · have hb := le_mul_of_one_le_right (pair_nonneg hp.two_le hq.two_le) (factor_ge_one hu.two_le)
    exact (hbad.trans_le (hb.trans hHi)).false.elim
  · obtain ⟨hc,hleft,hright,hmid⟩ := hgap
    by_cases hsmall : u ≤ cut p q-4
    · have hM := mul_le_mul_of_nonneg_left (factor_antitone hu.two_le hsmall) (pair_nonneg hp.two_le hq.two_le)
      exact (hleft.trans_le (hM.trans hHi)).false.elim
    by_cases hlarge : cut p q+4 ≤ u
    · have hM := mul_le_mul_of_nonneg_left (factor_antitone (by omega : 2 ≤ cut p q+4) hlarge)
        (pair_nonneg hp.two_le hq.two_le)
      exact ((hLo.trans hM).trans_lt hright).false.elim
    let j : Fin 7 := ⟨u-(cut p q-3), by omega⟩
    have hj : cut p q-3+j.val = u := by dsimp [j]; omega
    have hfalse := hmid j
    rw [hj] at hfalse
    exact (hfalse ⟨hu,hLo,hHi⟩).elim
  · refine ⟨hFine, ?_⟩
    by_contra! ht
    have hM := mul_le_mul_of_nonneg_left (factor_antitone hu.two_le ht) (pair_nonneg hp.two_le hq.two_le)
    exact (hBig.trans_le (hM.trans hHi)).false

private def base : Finset ℕ := {5,7}

private theorem base_subset {n : ℕ} (hn : 0 < n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    base ⊆ n.primeFactors := by
  intro p hp
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact (by decide : Nat.Prime 5).mem_primeFactors h5 hn.ne'
  · exact (by decide : Nat.Prime 7).mem_primeFactors h7 hn.ne'

private theorem rest_lower {n q : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) (h11 : ¬ 11 ∣ n)
    (hq : q ∈ n.primeFactors \ base) : q.Prime ∧ 13 ≤ q := by
  obtain ⟨hm,hout⟩ := Finset.mem_sdiff.mp hq
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  refine ⟨hp,?_⟩
  by_contra! h
  have hSmall : ∀ i : Fin 13, i.val.Prime →
      i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=11 := by decide
  rcases hSmall ⟨q,h⟩ hp with hq2 | hq3 | hq5 | hq7 | hq11
  · exact h2 (hq2 ▸ hd)
  · exact h3 (hq3 ▸ hd)
  · change q = 5 at hq5
    exact hout (by simp [base,hq5])
  · change q = 7 at hq7
    exact hout (by simp [base,hq7])
  · exact h11 (hq11 ▸ hd)

private theorem base_prod {T : Type} [CommMonoid T] (f : ℕ → T) :
    (∏ q ∈ base, f q) = f 5 * f 7 := by
  unfold base
  rw [Finset.prod_pair (by decide : (5 : ℕ) ≠ 7)]

private theorem ratio_rest {n : ℕ} (hn : 0 < n) (hs : base ⊆ n.primeFactors) :
    (n : ℚ)/n.totient = baseline * ∏ q ∈ n.primeFactors \ base, factor q := by
  have hb : factor 5 * factor 7 = baseline := by norm_num [factor,baseline]
  rw [ratio_euler hn, ← Finset.prod_sdiff hs, base_prod, hb, mul_comm]

private theorem radical_rest {n : ℕ} (hn : 0 < n) (hbase : base ⊆ n.primeFactors) :
    35 * ∏ q ∈ n.primeFactors \ base, q ≤ n := by
  have hBaseN : (∏ q ∈ base, q) = 35 := (base_prod (fun q => q)).trans rfl
  have hProd : (∏ q ∈ n.primeFactors, q) = 35 * ∏ q ∈ n.primeFactors \ base, q := by
    rw [← Finset.prod_sdiff hbase, hBaseN, mul_comm]
  rw [← hProd]
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private theorem listed_three {l : List ℕ} (h : l.length = 3) : ∃ p q u : ℕ, l = [p,q,u] := by
  rcases l with _ | ⟨p,l⟩
  · simp at h
  rcases l with _ | ⟨q,l⟩
  · simp at h
  rcases l with _ | ⟨u,l⟩
  · simp at h
  have hnil : l = [] := List.length_eq_zero_iff.mp
    (by simp only [List.length_cons] at h; omega)
  subst l
  exact ⟨p,q,u,rfl⟩

private theorem sorted_three (S : Finset ℕ) (hSize : S.card = 3) :
    ∃ p q u : ℕ, p < q ∧ q < u ∧ S = {p,q,u} := by
  let l := S.sort (· ≤ ·)
  have hLen : l.length = 3 := by rw [Finset.length_sort, hSize]
  have hSorted : l.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨S.pairwise_sort (· ≤ ·), S.sort_nodup (· ≤ ·)⟩).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hSet : l.toFinset = S := S.sort_toFinset (· ≤ ·)
  obtain ⟨p,q,u,he⟩ := listed_three hLen
  rw [he] at hSorted hSet
  have hpq : p < q := (List.pairwise_cons.mp hSorted).1 q (by simp)
  have hqu : q < u := (List.pairwise_cons.mp (List.pairwise_cons.mp hSorted).2).1 u (by simp)
  exact ⟨p,q,u,hpq,hqu,by simpa using hSet.symm⟩

private theorem ordered_three_subset {s : Finset ℕ} (hs : 2 < s.card) :
    ∃ p q u : ℕ, p < q ∧ q < u ∧ ({p,q,u} : Finset ℕ) ⊆ s := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hs
  let S : Finset ℕ := {a,b,c}
  have hCard : S.card = 3 := Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  obtain ⟨p,q,u,hpq,hqu,hS⟩ := sorted_three S hCard
  refine ⟨p,q,u,hpq,hqu,?_⟩
  rw [← hS]
  intro v hv
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

private theorem triple_prod {T : Type} [CommMonoid T] (f : ℕ → T) {p q u : ℕ}
    (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) :
    (∏ v ∈ ({p,q,u} : Finset ℕ), f v) = f p * f q * f u := by
  rw [Finset.prod_insert (by simp [hpq,hpu] : p ∉ ({q,u} : Finset ℕ)),
    Finset.prod_pair hqu, mul_assoc]

private theorem fourth_mean {x y z w : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) : 256*(x*y*z*w) ≤ (x+y+z+w)^4 := by
  have hxy : 4*x*y ≤ (x+y)^2 := by nlinarith only [sq_nonneg (x-y)]
  have hzw : 4*z*w ≤ (z+w)^2 := by nlinarith only [sq_nonneg (z-w)]
  have hprod := mul_le_mul hxy hzw (by positivity : 0 ≤ 4*z*w) (sq_nonneg (x+y))
  have hsum : 4*((x+y)*(z+w)) ≤ (x+y+z+w)^2 := by
    nlinarith only [sq_nonneg ((x+y)-(z+w))]
  have hs := mul_le_mul hsum hsum (by positivity : 0 ≤ 4*((x+y)*(z+w)))
    (sq_nonneg (x+y+z+w))
  nlinarith only [hprod,hs]

private theorem four_factor_bound {a b c d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (h : baseline*(factor a*factor b*factor c*factor d) ≤ high false) :
    1679616 ≤ a*b*c*d := by
  let x : ℚ := 1/a
  let y : ℚ := 1/b
  let z : ℚ := 1/c
  let w : ℚ := 1/d
  have haQ : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have hbQ : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  have hcQ : (0 : ℚ) < c := by exact_mod_cast (by omega : 0 < c)
  have hdQ : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hExtra : 0 ≤ x*y+z*w+(x+y+x*y)*(z+w+z*w) := by positivity
  have hOne : 1+x+y+z+w ≤ (1+x)*(1+y)*(1+z)*(1+w) := by nlinarith only [hExtra]
  have hf (p : ℕ) (hp : 2 ≤ p) : 0 ≤ factor p := zero_le_one.trans (factor_ge_one hp)
  have hProduct : (1+x)*(1+y)*(1+z)*(1+w) ≤ factor a*factor b*factor c*factor d :=
    mul_le_mul (mul_le_mul
      (mul_le_mul (factor_add_inv ha) (factor_add_inv hb) (by positivity) (hf a ha))
      (factor_add_inv hc) (by positivity) (mul_nonneg (hf a ha) (hf b hb)))
      (factor_add_inv hd) (by positivity) (mul_nonneg (mul_nonneg (hf a ha) (hf b hb)) (hf c hc))
  have hScale := (mul_le_mul_of_nonneg_left (hOne.trans hProduct) (by norm_num [baseline])).trans h
  have hSum : x+y+z+w ≤ (1/9 : ℚ) := by norm_num [baseline,high] at hScale; linarith only [hScale]
  have hPow := (fourth_mean hx hy hz hw).trans (pow_le_pow_left₀ (by positivity) hSum 4)
  have hRepr : x*y*z*w = 1/((a : ℚ)*b*c*d) := by
    dsimp [x,y,z,w]
    field_simp [haQ.ne',hbQ.ne',hcQ.ne',hdQ.ne'] <;> ring
  rw [hRepr, ← mul_div_assoc, mul_one] at hPow
  have hMul := (div_le_iff₀ (by positivity : 0 < (a : ℚ)*b*c*d)).mp hPow
  have he : (1679616 : ℚ) ≤ (a : ℚ)*b*c*d := by norm_num at hMul; linarith only [hMul]
  exact_mod_cast he

private theorem large_radical {n : ℕ} (hn : 0 < n) (hBase : base ⊆ n.primeFactors)
    (hCard : 6 ≤ n.primeFactors.card) (hUpper : (n : ℚ)/n.totient ≤ high false) :
    58786560 ≤ n := by
  let rest := n.primeFactors \ base
  have hRest : 3 < rest.card := by
    dsimp [rest]
    rw [Finset.card_sdiff_of_subset hBase, show base.card = 2 by decide]
    omega
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := Finset.three_lt_card_iff.mp hRest
  let S : Finset ℕ := {a,b,c,d}
  have hSub : S ⊆ rest := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hSelect {T : Type} [CommMonoid T] (f : ℕ → T) :
      (∏ q ∈ S, f q) = f a*f b*f c*f d := by
    unfold S
    rw [Finset.prod_insert (by simp [hab,hac,had] : a ∉ ({b,c,d} : Finset ℕ)),
      triple_prod f hbc hbd hcd]
    ac_rfl
  have hPrime (p : ℕ) (hp : p ∈ rest) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).two_le
  have hSubset : (∏ q ∈ S, factor q) ≤ ∏ q ∈ rest, factor q :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun p hp => zero_le_one.trans (factor_ge_one (hPrime p (hSub hp))))
      (fun p hp _ => factor_ge_one (hPrime p hp))
  rw [hSelect] at hSubset
  have hf := (mul_le_mul_of_nonneg_left hSubset (by norm_num [baseline])).trans
    ((ratio_rest hn hBase).symm.trans_le hUpper)
  have he := four_factor_bound (hPrime a ha) (hPrime b hb) (hPrime c hc) (hPrime d hd) hf
  have hRad : a*b*c*d ≤ ∏ q ∈ rest, q := by
    rw [← hSelect (fun q => q)]
    exact Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun _ _ => Nat.zero_le _) (fun q hq _ => (hPrime q hq).trans' (by decide))
  exact (Nat.mul_le_mul_left 35 (he.trans hRad)).trans (radical_rest hn hBase)

/-- Exactly six primes, with five and seven in the support and eleven absent. -/
def H1 : Prop := ∀ r : ℕ, 8 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → n.primeFactors.card = 6 → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n →
  58786560 ≤ n → 3 ∣ n

/-- At least seven primes, with five and seven in the support and eleven absent. -/
def H2 : Prop := ∀ r : ℕ, 8 ≤ r → ∀ n ∈ M r,
  ¬ 2 ∣ n → 7 ≤ n.primeFactors.card → 5 ∣ n → 7 ∣ n → ¬ 11 ∣ n →
  58786560 ≤ n → 3 ∣ n

theorem main : H1 → H2 → OMA.R_oeis_a065657_R1_H2_R1_H1_R1.H2 := by
  intro hSix hMany r _ n hn h2 hCard h5 h7 h11
  by_contra h3
  have hnPos : 0 < n := (pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hn.1
  have hBase := base_subset hnPos h5 h7
  let rest := n.primeFactors \ base
  have hSize : rest.card = n.primeFactors.card-2 := by
    change (n.primeFactors \ base).card = n.primeFactors.card-2
    rw [Finset.card_sdiff_of_subset hBase, show base.card = 2 by decide]
  obtain ⟨p,q,u,hpq,hqu,hSub⟩ := ordered_three_subset (show 2 < rest.card by omega)
  have hmP : p ∈ rest := hSub (by simp)
  have hmQ : q ∈ rest := hSub (by simp)
  have hmU : u ∈ rest := hSub (by simp)
  obtain ⟨hpP,hp⟩ := rest_lower h2 h3 h11 hmP
  obtain ⟨hqP,hq⟩ := rest_lower h2 h3 h11 hmQ
  obtain ⟨huP,hu⟩ := rest_lower h2 h3 h11 hmU
  have hq17 : 17 ≤ q := by
    by_contra! h
    have hq14 : 14 ≤ q := by omega
    interval_cases q <;> norm_num at hqP
  have hu19 : 19 ≤ u := by
    by_contra! h
    have he : u=18 := by omega
    exact (by decide : ¬ (18 : ℕ).Prime) (he ▸ huP)
  have hRad : 35*(p*q*u) ≤ n := by
    have hpqr : p*q*u ≤ ∏ v ∈ rest, v := by
      rw [← triple_prod (fun v => v) hpq.ne (hpq.trans hqu).ne hqu.ne]
      exact Finset.prod_le_prod_of_subset_of_one_le hSub (fun _ _ => Nat.zero_le _)
        (fun v hv _ => (rest_lower h2 h3 h11 hv).1.one_lt.le)
    exact (Nat.mul_le_mul_left 35 hpqr).trans (radical_rest hnPos hBase)
  have hSmallBound : 146965 ≤ n :=
    (Nat.mul_le_mul_left 35 (Nat.mul_le_mul (Nat.mul_le_mul hp hq17) hu19)).trans hRad
  have hr6 : 6 ≤ r := by
    by_contra! h
    have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 5 by omega)
    have hLt := hn.2.1
    norm_num at hPow
    omega
  have ⟨hLo,hHi⟩ := coarse_ratio hr6 hn
  by_cases hExact : n.primeFactors.card = 5
  · have hSet : ({p,q,u} : Finset ℕ) = rest :=
      Finset.eq_of_subset_of_card_le hSub (by
        have hTriple : ({p,q,u} : Finset ℕ).card = 3 :=
          Finset.card_eq_three.mpr ⟨p,q,u,hpq.ne,(hpq.trans hqu).ne,hqu.ne,rfl⟩
        omega)
    have hRatio : (n : ℚ)/n.totient = triple p q u := by
      have h := ratio_rest hnPos hBase
      change (n : ℚ)/n.totient = baseline * ∏ v ∈ rest, factor v at h
      rw [← hSet, triple_prod factor hpq.ne (hpq.trans hqu).ne hqu.ne] at h
      unfold triple pair
      linear_combination h
    by_cases hr8 : 8 ≤ r
    · obtain ⟨hL,hU⟩ := narrow_ratio hr8 hn
      rw [hRatio] at hL hU
      have hF := five_certificate true hpP hqP huP hp hpq hqu hL hU
      cases hF.1
    · rw [hRatio] at hLo hHi
      have hU := (five_certificate false hpP hqP huP hp hpq hqu hLo hHi).2
      have hMin : 15384915 ≤ n :=
        (Nat.mul_le_mul_left 35 (Nat.mul_le_mul (Nat.mul_le_mul hp hq) (by omega : 2601 ≤ u))).trans hRad
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 7 by omega)
      have hLt := hn.2.1
      norm_num at hPow
      omega
  · have hBig := large_radical hnPos hBase (by omega) hHi
    have hr8 : 8 ≤ r := by
      by_contra! h
      have hPow := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show r ≤ 7 by omega)
      have hLt := hn.2.1
      norm_num at hPow
      omega
    by_cases h : n.primeFactors.card = 6
    · exact h3 (hSix r hr8 n hn h2 h h5 h7 h11 hBig)
    · exact h3 (hMany r hr8 n hn h2 (by omega) h5 h7 h11 hBig)

end OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H2_R1
