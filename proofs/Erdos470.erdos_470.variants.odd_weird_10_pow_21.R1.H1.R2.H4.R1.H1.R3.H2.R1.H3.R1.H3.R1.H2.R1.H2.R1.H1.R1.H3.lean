import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Proof of H3 of reduction
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1`:
  - Conjunct 1: `closes [(3, 2, false), (13, 1, false), (17, 1, false)] 25 7 (10 ^ 21)`
  - Conjunct 2: `closes [(3, 3, false), (13, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 31 5 (10 ^ 21)`

Both are 10-prime branches closed by abundancy bounds, bitmask DP + greedy `Covers`,
`mul_lift_iter` + `lift_prime_pow`, `4 | sigma(n)` via the 9-prime prefix, and
certified `decide +kernel` scans ruling out `9 nmid sigma(n)` with small `E`.
-/

namespace OMA.Erdos470_H3_10p

open ArithmeticFunction Finset

private abbrev LIM : ℕ := 1000000000000000000000

/- ### Part 1: Basic powSum, sigma, abundant/deficient/pseudoperfect lemmas -/

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sum_range (p e : ℕ) :
    powSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powSum]
  | succ k ih =>
    rw [powSum, ih, Finset.sum_mul, Finset.sum_range_succ' (n := k + 1)]
    simp only [pow_zero]
    congr 1

private lemma sigma_one_apply_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, powSum_eq_sum_range]
  simp

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  cases e <;> simp [powSum]

private lemma powSum_add_pow (p k : ℕ) :
    powSum p (k + 1) = powSum p k + p ^ (k + 1) := by
  rw [powSum_eq_sum_range, powSum_eq_sum_range, Finset.sum_range_succ]

private lemma pow_le_powSum (p e : ℕ) : p ^ e ≤ powSum p e := by
  rw [powSum_eq_sum_range]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma powSum_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    powSum p e * (p - 1) < p * p ^ e := by
  induction e with
  | zero => simp [powSum]; omega
  | succ k ih =>
    rw [powSum]
    have h1 : (powSum p k * p + 1) * (p - 1) = powSum p k * (p - 1) * p + (p - 1) := by ring
    have h2 : powSum p k * (p - 1) + 1 ≤ p * p ^ k := ih
    have h3 : (powSum p k * (p - 1) + 1) * p ≤ p * p ^ k * p := Nat.mul_le_mul_right p h2
    have h4 : p * p ^ (k + 1) = p * p ^ k * p := by ring
    have h5 : (powSum p k * (p - 1) + 1) * p = powSum p k * (p - 1) * p + p := by ring
    omega

private lemma powSum_ratio_le {p e q : ℕ} (hp : p.Prime) (hq2 : 2 ≤ q) (hqp : q ≤ p) :
    powSum p e * (q - 1) ≤ p ^ e * q := by
  have hlt := powSum_mul_pred_lt p e hp.two_le
  have hcross : (q - 1) * p ≤ (p - 1) * q := by
    have h1 : (q - 1) * p + p = q * p := by cases q with | zero => omega | succ q' => simp; ring
    have h2 : (p - 1) * q + q = p * q := by cases p with | zero => have := hp.two_le; omega | succ p' => simp; ring
    nlinarith
  have h1 : powSum p e * (q - 1) * p ≤ p ^ e * q * p := by
    calc powSum p e * (q - 1) * p = powSum p e * ((q - 1) * p) := by ring
      _ ≤ powSum p e * ((p - 1) * q) := Nat.mul_le_mul_left _ hcross
      _ = (powSum p e * (p - 1)) * q := by ring
      _ ≤ (p * p ^ e) * q := Nat.mul_le_mul_right q (le_of_lt hlt)
      _ = p ^ e * q * p := by ring
  exact Nat.le_of_mul_le_mul_right h1 hp.pos

private lemma even_powSum_of_odd {p e : ℕ} (hp : Odd p) (he : Odd e) : 2 ∣ powSum p e := by
  rcases he with ⟨k, rfl⟩
  induction k with
  | zero =>
    change 2 ∣ (1 * p + 1)
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have heq : powSum p (2 * (k + 1) + 1) = powSum p (2 * k + 1) * (p * p) + (p + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, powSum, powSum]
      ring
    rw [heq]
    rcases ih with ⟨a, ha⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨a * ((2 * m + 1) * (2 * m + 1)) + (m + 1), by rw [ha]; ring⟩

private lemma sigma_eq_properDivisors_add_self {n : ℕ} (hn0 : n ≠ 0) :
    sigma 1 n = n.properDivisors.sum id + n := by
  have hnm : n ∉ n.properDivisors := by simp [Nat.mem_properDivisors]
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hn0, Finset.sum_insert hnm]
  simp [add_comm]

private lemma abundant_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := by rintro rfl; simp at ha
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma deficient_sigma {n : ℕ} (hn0 : n ≠ 0) (hd : n.Deficient) : sigma 1 n < 2 * n := by
  rw [Nat.Deficient] at hd
  rw [sigma_eq_properDivisors_add_self hn0]
  simp only [id_eq]; omega

private lemma pseudoperfect_of_divisor_sum {n : ℕ} (ha : n.Abundant)
    (hElt : sigma 1 n - 2 * n < n)
    (T : Finset ℕ) (hTsub : T ⊆ n.divisors) (hTsum : T.sum id = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  have hn0 : n ≠ 0 := by rw [Nat.Abundant] at ha; rintro rfl; simp at ha
  have hab : 2 * n < sigma 1 n := abundant_sigma ha
  have hsum_pd : n.properDivisors.sum id = sigma 1 n - n := by
    have h := sigma_eq_properDivisors_add_self hn0; omega
  have hTpd : T ⊆ n.properDivisors := by
    intro d hd
    have hd_mem := Nat.mem_divisors.mp (hTsub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨hd_mem.1, ?_⟩
    have hle : d ≤ T.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    omega
  refine ⟨Nat.pos_of_ne_zero hn0, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hadd : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id :=
    Finset.sum_sdiff hTpd
  simp only [id_eq] at hadd hsum_pd hTsum ⊢
  omega

/- ### Part 2: Generic bitmask DP, greedy covering, ResCovers, and lifting -/

private def ssBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := ssBits ds
    b ||| (b <<< d)

private lemma ssBits_sound : ∀ (ds : List ℕ), ds.Nodup →
    ∀ t, (ssBits ds).testBit t = true →
      ∃ T ⊆ ds.toFinset, T.sum id = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k =>
        have hlt : 1 < 2 ^ (k + 1) := by
          have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [ssBits, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt] at ht
        simp at ht
    subst ht0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [ssBits, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · rcases ssBits_sound ds hnd.2 t h1 with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (by intro x hx; simp [hx]), hTsum⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases ssBits_sound ds hnd.2 (t - d) h2.2 with ⟨T, hTsub, hTsum⟩
      have hd_not : d ∉ T := fun hdT => hnd.1 (List.mem_toFinset.mp (hTsub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
      · rw [Finset.sum_insert hd_not, id_eq, hTsum]
        omega

private def CoversList (ds : List ℕ) (L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ ds.toFinset, T.sum id = t

private def Covers (a L U : ℕ) : Prop :=
  ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ a.divisors, T.sum id = t

private def greedyCheck (L : ℕ) : ℕ → List ℕ → ℕ → Bool
  | U, [], target => U == target
  | U, d :: ds, target =>
    decide (d ≤ U - L + 1) && greedyCheck L (U + d) ds target

private lemma greedyCheck_sound {L : ℕ} :
    ∀ (rest acc : List ℕ) (U target : ℕ),
      L ≤ U →
      (∀ d ∈ rest, d ∉ acc) → rest.Nodup →
      CoversList acc L U →
      greedyCheck L U rest target = true →
      CoversList (acc ++ rest) L target
  | [], acc, U, target, _, _, _, hcov, hchk => by
    simp only [greedyCheck, beq_iff_eq] at hchk
    subst hchk
    simpa using hcov
  | d :: ds, acc, U, target, hLU, hdisj, hnd, hcov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [greedyCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ acc := hdisj d (by simp)
    have hcov' : CoversList (d :: acc) L (U + d) := by
      intro t hL hU
      by_cases hle : t ≤ U
      · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
        exact ⟨T, hTsub.trans (by intro x hx; simp [List.mem_toFinset.mp hx]), hTsum⟩
      · rcases hcov (t - d) (by omega) (by omega) with ⟨T, hTsub, hTsum⟩
        have hd_not_T : d ∉ T := fun hm => hd_not (List.mem_toFinset.mp (hTsub hm))
        refine ⟨insert d T, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_toFinset.mp (hTsub hx'))
        · rw [Finset.sum_insert hd_not_T, id_eq, hTsum]; omega
    have hdisj' : ∀ x ∈ ds, x ∉ d :: acc := by
      intro x hx hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hm
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hm
    have hres := greedyCheck_sound ds (d :: acc) (U + d) target (by omega) hdisj' hnd.2 hcov' hchk.2
    intro t hL hU
    rcases hres t hL hU with ⟨T, hTsub, hTsum⟩
    refine ⟨T, hTsub.trans ?_, hTsum⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with (rfl | hx1) | hx2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hx1
    · exact Or.inr (Or.inr hx2)

private def checkRangeBits (ds : List ℕ) (L U : ℕ) : Bool :=
  let b := ssBits ds
  (List.range (U + 1)).all fun t => if L ≤ t then b.testBit t else true

private lemma covers_of_init_greedy {M L U0 target : ℕ} {dInit dRest : List ℕ}
    (hM0 : M ≠ 0) (hLU : L ≤ U0)
    (hnd1 : dInit.Nodup) (hnd2 : dRest.Nodup)
    (hdisj : ∀ d ∈ dRest, d ∉ dInit)
    (hdvd : ∀ d ∈ dInit ++ dRest, d ∣ M)
    (hchk1 : checkRangeBits dInit L U0 = true)
    (hchk2 : greedyCheck L U0 dRest target = true) :
    Covers M L target := by
  have hcov1 : CoversList dInit L U0 := by
    intro t hL hU
    have h1 := List.all_eq_true.mp hchk1 t (List.mem_range.mpr (Nat.lt_succ_of_le hU))
    simp only [hL, ↓reduceIte] at h1
    exact ssBits_sound dInit hnd1 t h1
  have hcovAll := greedyCheck_sound dRest dInit U0 target hLU hdisj hnd2 hcov1 hchk2
  intro t hL hU
  rcases hcovAll t hL hU with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def checkSmallMod4 (ds : List ℕ) (L : ℕ) : Bool :=
  let b := ssBits ds
  (List.range L).all fun t =>
    if t % 4 == 2 && (t == 2 || t == 6) then true
    else if t % 4 == 2 then b.testBit t
    else true

private lemma small_mod4_of_check {M L t : ℕ} {ds : List ℕ}
    (hM0 : M ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ M)
    (hchk : checkSmallMod4 ds L = true)
    (ht : t < L) (hmod : t % 4 = 2) (hne2 : t ≠ 2) (hne6 : t ≠ 6) :
    ∃ T ⊆ M.divisors, T.sum id = t := by
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  have hcond1 : (t % 4 == 2 && (t == 2 || t == 6)) = false := by
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr ⟨hne2, hne6⟩
  have hcond2 : (t % 4 == 2) = true := by simp [hmod]
  rw [hcond1, hcond2] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound ds hnd t h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def ResCovers (u p R : ℕ) : Prop :=
  ∀ r < p, ∃ c ≤ R, c % p = r ∧ ∃ T ⊆ u.divisors, T.sum id = c

private lemma resCovers_mono_dvd {u v p R : ℕ} (hv0 : v ≠ 0) (hdvd : u ∣ v)
    (hrc : ResCovers u p R) : ResCovers v p R := by
  intro r hr
  rcases hrc r hr with ⟨c, hcR, hcmod, T, hTsub, hTsum⟩
  exact ⟨c, hcR, hcmod, T, hTsub.trans (Nat.divisors_subset_of_dvd hv0 hdvd), hTsum⟩

private def checkResBits (ds : List ℕ) (p R : ℕ) : Bool :=
  let b := ssBits ds
  (List.range p).all fun r =>
    (List.range (R + 1)).any fun c => c % p == r && b.testBit c

private lemma resCovers_of_check {u p R : ℕ} {ds : List ℕ}
    (hu0 : u ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ u)
    (hchk : checkResBits ds p R = true) : ResCovers u p R := by
  intro r hr
  have h1 := List.all_eq_true.mp hchk r (List.mem_range.mpr hr)
  rcases List.any_eq_true.mp h1 with ⟨c, hc_mem, hc_ok⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hc_ok
  have hc_le : c ≤ R := Nat.lt_succ_iff.mp (List.mem_range.mp hc_mem)
  rcases ssBits_sound ds hnd c hc_ok.2 with ⟨T, hTsub, hTsum⟩
  refine ⟨c, hc_le, hc_ok.1, T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hu0⟩

private lemma mul_lift_step {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    Covers (u * p ^ (k + 1)) L (p * U) := by
  have hp_pos : 0 < p := hp.pos
  have hup_ne : u * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero hu0 (pow_ne_zero _ hp.ne_zero)
  intro t hL hU
  by_cases hle : t ≤ U
  · rcases hcov t hL hle with ⟨T, hTsub, hTsum⟩
    exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hup_ne ⟨p, by ring⟩), hTsum⟩
  · push Not at hle
    rcases hrc (t % p) (Nat.mod_lt t hp_pos) with ⟨c, hcR, hcmod, T1, hT1sub, hT1sum⟩
    have hc_le : c ≤ t := by omega
    have hdvd_tc : p ∣ (t - c) := by
      have h1 : t = p * (t / p) + t % p := (Nat.div_add_mod t p).symm
      have h2 : c = p * (c / p) + c % p := (Nat.div_add_mod c p).symm
      refine ⟨t / p - c / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    set x := (t - c) / p
    have htx : c + p * x = t := by
      have hmul : p * x = t - c := Nat.mul_div_cancel' hdvd_tc; omega
    have hxL : L ≤ x := Nat.le_of_mul_le_mul_left (by omega : p * L ≤ p * x) hp_pos
    have hxU : x ≤ U := Nat.le_of_mul_le_mul_left (by omega : p * x ≤ p * U) hp_pos
    rcases hcov x hxL hxU with ⟨T2, hT2sub, hT2sum⟩
    set T2' := T2.image (p * ·)
    have hT1_sub' : T1 ⊆ (u * p ^ (k + 1)).divisors :=
      hT1sub.trans (Nat.divisors_subset_of_dvd hup_ne (dvd_mul_right u _))
    have hT2'_sub : T2' ⊆ (u * p ^ (k + 1)).divisors := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ u * p ^ k := (Nat.mem_divisors.mp (hT2sub hd)).1
      refine Nat.mem_divisors.mpr ⟨?_, hup_ne⟩
      rcases hd_dvd with ⟨q, hq⟩
      exact ⟨q, by calc u * p ^ (k + 1) = p * (u * p ^ k) := by ring
        _ = p * (d * q) := by rw [hq]
        _ = (p * d) * q := by ring⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
      have hy_dvd : p * d ∣ u := (Nat.mem_divisors.mp (hT1sub hy1)).1
      have hp_dvd_u : p ∣ u := dvd_trans (dvd_mul_right p d) hy_dvd
      have h1 : p ∣ Nat.gcd u p := Nat.dvd_gcd hp_dvd_u (dvd_refl p)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1sum]
    have hsum2 : T2'.sum id = p * x := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp_pos h)]
      simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
    rw [hsum2, htx]

private lemma mul_lift_iter {u p k L U R : ℕ} (hu0 : u ≠ 0) (hp : p.Prime)
    (hcop : u.Coprime p) (hrc : ResCovers u p R)
    (hLU : p * L + R ≤ U)
    (hcov : Covers (u * p ^ k) L U) :
    ∀ j, Covers (u * p ^ (k + j)) L (p ^ j * U) := by
  intro j
  induction j with
  | zero => simpa using hcov
  | succ j ih =>
    have hp1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    have hLU' : p * L + R ≤ p ^ j * U := le_trans hLU (Nat.le_mul_of_pos_left U hp1)
    have hstep := mul_lift_step hu0 hp hcop hrc hLU' ih
    have heq1 : u * p ^ (k + (j + 1)) = u * p ^ (k + j + 1) := by ring
    have heq2 : p ^ (j + 1) * U = p * (p ^ j * U) := by ring
    rwa [heq1, heq2]

private lemma lift_prime_pow {a p L SA : ℕ} (ha0 : a ≠ 0) (hp : p.Prime)
    (hcop : a.Coprime p) (hL1 : 1 ≤ L) (hLSA : L ≤ SA)
    (hcond : L * (p + 1) ≤ SA + 1)
    (hcov : Covers a L SA) :
    ∀ e, Covers (a * p ^ e) L (SA * powSum p e) := by
  intro e
  induction e with
  | zero => simpa [powSum] using hcov
  | succ k ih =>
    set M := SA * powSum p k
    set q := p ^ (k + 1)
    have hq_pos : 0 < q := pow_pos hp.pos _
    have hne : a * p ^ (k + 1) ≠ 0 := Nat.mul_ne_zero ha0 (pow_ne_zero _ hp.ne_zero)
    have hgoal_eq : SA * powSum p (k + 1) = M + SA * q := by rw [powSum_add_pow, mul_add]
    rw [hgoal_eq]
    have hLp : L * p ≤ SA := by
      have : L * p + L = L * (p + 1) := by ring
      omega
    have hLqL : q * L + L ≤ M + 1 := by
      cases k with
      | zero =>
        change p ^ 1 * L + L ≤ SA * powSum p 0 + 1
        simp only [pow_one, powSum, mul_one]; linarith
      | succ k' =>
        have hmul : L * p ^ (k' + 2) ≤ SA * p ^ (k' + 1) := by
          calc L * p ^ (k' + 2) = (L * p) * p ^ (k' + 1) := by ring
            _ ≤ SA * p ^ (k' + 1) := Nat.mul_le_mul_right _ hLp
        have hps_ge : p ^ (k' + 1) + 1 ≤ powSum p (k' + 1) := by
          rw [powSum_add_pow]; have := powSum_pos p k'; omega
        have hM_ge : SA * p ^ (k' + 1) + SA ≤ M := by
          calc SA * p ^ (k' + 1) + SA = SA * (p ^ (k' + 1) + 1) := by ring
            _ ≤ SA * powSum p (k' + 1) := Nat.mul_le_mul_left SA hps_ge
        have hqL : q * L = L * p ^ (k' + 2) := by dsimp [q]; ring
        omega
    have hLq : L + q ≤ M + 1 := by
      have : q ≤ q * L := Nat.le_mul_of_pos_right q hL1; omega
    intro t hL hU
    by_cases hle : t ≤ M
    · rcases ih t hL hle with ⟨T, hTsub, hTsum⟩
      exact ⟨T, hTsub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩), hTsum⟩
    · push Not at hle
      set x := min SA ((t - L) / q)
      have hx_le_SA : x ≤ SA := min_le_left _ _
      have hx_ge_L : L ≤ x := by
        apply le_min hLSA
        rw [Nat.le_div_iff_mul_le hq_pos]
        have : L * q = q * L := mul_comm L q; omega
      have hqx_le : q * x ≤ t - L := by
        have h1 : x ≤ (t - L) / q := min_le_right _ _
        calc q * x ≤ q * ((t - L) / q) := Nat.mul_le_mul_left q h1
          _ ≤ t - L := Nat.mul_div_le (t - L) q
      have hqx_ge : t - M ≤ q * x := by
        by_cases hcase : SA ≤ (t - L) / q
        · have hx_eq : x = SA := min_eq_left hcase
          rw [hx_eq]; have : q * SA = SA * q := mul_comm q SA; omega
        · push Not at hcase
          have hx_eq : x = (t - L) / q := min_eq_right (le_of_lt hcase)
          rw [hx_eq]
          have hmod := Nat.mod_lt (t - L) hq_pos
          have hdiv := Nat.div_add_mod (t - L) q
          omega
      rcases ih (t - q * x) (by omega) (by omega) with ⟨T1, hT1sub, hT1sum⟩
      rcases hcov x hx_ge_L hx_le_SA with ⟨T2, hT2sub, hT2sum⟩
      set T2' := T2.image (q * ·)
      have hT1_sub' : T1 ⊆ (a * p ^ (k + 1)).divisors :=
        hT1sub.trans (Nat.divisors_subset_of_dvd hne ⟨p, by ring⟩)
      have hT2'_sub : T2' ⊆ (a * p ^ (k + 1)).divisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
        have hd_dvd : d ∣ a := (Nat.mem_divisors.mp (hT2sub hd)).1
        refine Nat.mem_divisors.mpr ⟨?_, hne⟩
        rcases hd_dvd with ⟨r, hr⟩
        exact ⟨r, by calc a * p ^ (k + 1) = (d * r) * q := by rw [hr]
          _ = (q * d) * r := by ring⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨d, _, rfl⟩
        have hy_dvd : q * d ∣ a * p ^ k := (Nat.mem_divisors.mp (hT1sub hy1)).1
        have hq_dvd : p ^ (k + 1) ∣ a * p ^ k := dvd_trans (dvd_mul_right q d) hy_dvd
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have hp_dvd_a : p ∣ a := by
          rcases hq_dvd with ⟨r, hr⟩
          have hr' : p ^ k * a = p ^ k * (p * r) := by
            calc p ^ k * a = a * p ^ k := mul_comm _ _
              _ = p ^ (k + 1) * r := hr
              _ = p ^ k * (p * r) := by ring
          exact ⟨r, Nat.eq_of_mul_eq_mul_left hpk_pos hr'⟩
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd hp_dvd_a (dvd_refl p)
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub' hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum]
      have hsum2 : T2'.sum id = q * x := by
        rw [Finset.sum_image (fun u _ v _ h => Nat.eq_of_mul_eq_mul_left hq_pos h)]
        simp only [id_eq] at hT2sum ⊢; rw [← Finset.mul_sum, hT2sum]
      rw [hsum2]; omega

/- ### Part 3: Generic 4 | sigma(n), prime list check, and certified v_3 <= 1 checkers -/

private lemma four_dvd_sigma
    {e1 e2 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hp4_odd : Odd p4) (hp4_ge : 23 ≤ p4) (he4 : 1 ≤ e4)
    (hp5_odd : Odd p5) (hp5_ge : 29 ≤ p5) (he5 : 1 ≤ e5)
    (hp6_odd : Odd p6) (hp6_ge : 31 ≤ p6) (he6 : 1 ≤ e6)
    (hp7_odd : Odd p7) (hp7_ge : 37 ≤ p7) (he7 : 1 ≤ e7)
    (hp8_odd : Odd p8) (hp8_ge : 41 ≤ p8) (he8 : 1 ≤ e8)
    (hp9_odd : Odd p9) (hp9_ge : 43 ≤ p9) (he9 : 1 ≤ e9)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM) :
    4 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
        powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
  have heven_ge2 : ∀ e, 1 ≤ e → ¬ Odd e → 2 ≤ e := by
    intro e he hno
    rw [Nat.not_odd_iff_even] at hno
    rcases hno with ⟨k, rfl⟩; omega
  have h3_ge : 9 ≤ 3 ^ e1 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) he1)
  have hsq : ∀ (p q e : ℕ), 1 ≤ q → q ≤ p → 2 ≤ e → q * q ≤ p ^ e := by
    intro p q e hq1 hqp he
    calc q * q = q ^ 2 := (sq q).symm
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have h1p : ∀ (p q e : ℕ), 1 ≤ q → q ≤ p → 1 ≤ e → q ≤ p ^ e := by
    intro p q e hq1 hqp he
    calc q ≤ p := hqp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  by_contra hnot4
  set s1 := powSum 3 e1
  set s2 := powSum 13 e2
  set s3 := powSum 17 e3
  set s4 := powSum p4 e4
  set s5 := powSum p5 e5
  set s6 := powSum p6 e6
  set s7 := powSum p7 e7
  set s8 := powSum p8 e8
  set s9 := powSum p9 e9
  have hnot_prod : ∀ {a b c : ℕ}, s1 * s2 * s3 * s4 * s5 * s6 * s7 * s8 * s9 = c * a * b →
      2 ∣ a → ¬ 2 ∣ b := by
    intro a b c heq ha hb
    apply hnot4
    rw [heq]
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩
    exact ⟨c * x * y, by ring⟩
  have ndvd_mul_l : ∀ {a b : ℕ}, ¬ 2 ∣ a * b → ¬ 2 ∣ a := fun h ha => h (dvd_mul_of_dvd_left ha _)
  have ndvd_mul_r : ∀ {a b : ℕ}, ¬ 2 ∣ a * b → ¬ 2 ∣ b := fun h hb => h (dvd_mul_of_dvd_right hb _)
  have g_of : ∀ {p e : ℕ}, Odd p → 1 ≤ e → ¬ 2 ∣ powSum p e → 2 ≤ e := fun hp he h =>
    heven_ge2 _ he fun ho => h (even_powSum_of_odd hp ho)
  have kill7 : ∀ (a2 a3 a4 a5 a6 a7 a8 a9 : ℕ),
      a2 ≤ 13 ^ e2 → a3 ≤ 17 ^ e3 → a4 ≤ p4 ^ e4 → a5 ≤ p5 ^ e5 →
      a6 ≤ p6 ^ e6 → a7 ≤ p7 ^ e7 → a8 ≤ p8 ^ e8 → a9 ≤ p9 ^ e9 →
      LIM ≤ 9 * a2 * a3 * a4 * a5 * a6 * a7 * a8 * a9 → False := by
    intro a2 a3 a4 a5 a6 a7 a8 a9 h2 h3 h4 h5 h6 h7 h8 h9 hbig
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3_ge h2) h3) h4) h5) h6) h7) h8) h9
    omega
  by_cases h2 : 2 ∣ s2
  · have hr := hnot_prod (a := s2) (b := s3 * s4 * s5 * s6 * s7 * s8 * s9) (c := s1) (by ring) h2
    have g3' := g_of (by decide) he3 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))))
    have g4' := g_of hp4_odd he4 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))))
    have g5' := g_of hp5_odd he5 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))))
    have g6' := g_of hp6_odd he6 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
    have g7' := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
    have g8' := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
    have g9' := g_of hp9_odd he9 (ndvd_mul_r hr)
    exact kill7 13 (17*17) (23*23) (29*29) (31*31) (37*37) (41*41) (43*43)
      (h1p 13 13 e2 (by decide) (le_refl _) he2) (hsq 17 17 e3 (by decide) (le_refl _) g3')
      (hsq p4 23 e4 (by decide) hp4_ge g4') (hsq p5 29 e5 (by decide) hp5_ge g5')
      (hsq p6 31 e6 (by decide) hp6_ge g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
      (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
  · have g2' := g_of (by decide) he2 h2
    by_cases h3 : 2 ∣ s3
    · have hr := hnot_prod (a := s3) (b := s4 * s5 * s6 * s7 * s8 * s9) (c := s1 * s2) (by ring) h3
      have g4' := g_of hp4_odd he4 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))))
      have g5' := g_of hp5_odd he5 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))))
      have g6' := g_of hp6_odd he6 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
      have g7' := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
      have g8' := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
      have g9' := g_of hp9_odd he9 (ndvd_mul_r hr)
      exact kill7 (13*13) 17 (23*23) (29*29) (31*31) (37*37) (41*41) (43*43)
        (hsq 13 13 e2 (by decide) (le_refl _) g2') (h1p 17 17 e3 (by decide) (le_refl _) he3)
        (hsq p4 23 e4 (by decide) hp4_ge g4') (hsq p5 29 e5 (by decide) hp5_ge g5')
        (hsq p6 31 e6 (by decide) hp6_ge g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
        (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
    · have g3' := g_of (by decide) he3 h3
      by_cases h4 : 2 ∣ s4
      · have hr := hnot_prod (a := s4) (b := s5 * s6 * s7 * s8 * s9) (c := s1 * s2 * s3) (by ring) h4
        have g5' := g_of hp5_odd he5 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
        have g6' := g_of hp6_odd he6 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr))))
        have g7' := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
        have g8' := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
        have g9' := g_of hp9_odd he9 (ndvd_mul_r hr)
        exact kill7 (13*13) (17*17) 23 (29*29) (31*31) (37*37) (41*41) (43*43)
          (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
          (h1p p4 23 e4 (by decide) hp4_ge he4) (hsq p5 29 e5 (by decide) hp5_ge g5')
          (hsq p6 31 e6 (by decide) hp6_ge g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
          (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
      · have g4' := g_of hp4_odd he4 h4
        by_cases h5 : 2 ∣ s5
        · have hr := hnot_prod (a := s5) (b := s6 * s7 * s8 * s9) (c := s1 * s2 * s3 * s4) (by ring) h5
          have g6' := g_of hp6_odd he6 (ndvd_mul_l (ndvd_mul_l (ndvd_mul_l hr)))
          have g7' := g_of hp7_odd he7 (ndvd_mul_r (ndvd_mul_l (ndvd_mul_l hr)))
          have g8' := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
          have g9' := g_of hp9_odd he9 (ndvd_mul_r hr)
          exact kill7 (13*13) (17*17) (23*23) 29 (31*31) (37*37) (41*41) (43*43)
            (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
            (hsq p4 23 e4 (by decide) hp4_ge g4') (h1p p5 29 e5 (by decide) hp5_ge he5)
            (hsq p6 31 e6 (by decide) hp6_ge g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
            (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
        · have g5' := g_of hp5_odd he5 h5
          by_cases h6 : 2 ∣ s6
          · have hr := hnot_prod (a := s6) (b := s7 * s8 * s9) (c := s1 * s2 * s3 * s4 * s5) (by ring) h6
            have g7' := g_of hp7_odd he7 (ndvd_mul_l (ndvd_mul_l hr))
            have g8' := g_of hp8_odd he8 (ndvd_mul_r (ndvd_mul_l hr))
            have g9' := g_of hp9_odd he9 (ndvd_mul_r hr)
            exact kill7 (13*13) (17*17) (23*23) (29*29) 31 (37*37) (41*41) (43*43)
              (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
              (hsq p4 23 e4 (by decide) hp4_ge g4') (hsq p5 29 e5 (by decide) hp5_ge g5')
              (h1p p6 31 e6 (by decide) hp6_ge he6) (hsq p7 37 e7 (by decide) hp7_ge g7')
              (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
          · have g6' := g_of hp6_odd he6 h6
            by_cases h7 : 2 ∣ s7
            · have hr := hnot_prod (a := s7) (b := s8 * s9) (c := s1 * s2 * s3 * s4 * s5 * s6) (by ring) h7
              have g8' := g_of hp8_odd he8 (ndvd_mul_l hr)
              have g9' := g_of hp9_odd he9 (ndvd_mul_r hr)
              exact kill7 (13*13) (17*17) (23*23) (29*29) (31*31) 37 (41*41) (43*43)
                (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
                (hsq p4 23 e4 (by decide) hp4_ge g4') (hsq p5 29 e5 (by decide) hp5_ge g5')
                (hsq p6 31 e6 (by decide) hp6_ge g6') (h1p p7 37 e7 (by decide) hp7_ge he7)
                (hsq p8 41 e8 (by decide) hp8_ge g8') (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
            · have g7' := g_of hp7_odd he7 h7
              by_cases h8 : 2 ∣ s8
              · have hr := hnot_prod (a := s8) (b := s9) (c := s1 * s2 * s3 * s4 * s5 * s6 * s7) (by ring) h8
                have g9' := g_of hp9_odd he9 hr
                exact kill7 (13*13) (17*17) (23*23) (29*29) (31*31) (37*37) 41 (43*43)
                  (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
                  (hsq p4 23 e4 (by decide) hp4_ge g4') (hsq p5 29 e5 (by decide) hp5_ge g5')
                  (hsq p6 31 e6 (by decide) hp6_ge g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
                  (h1p p8 41 e8 (by decide) hp8_ge he8) (hsq p9 43 e9 (by decide) hp9_ge g9') (by decide)
              · have g8' := g_of hp8_odd he8 h8
                exact kill7 (13*13) (17*17) (23*23) (29*29) (31*31) (37*37) (41*41) 43
                  (hsq 13 13 e2 (by decide) (le_refl _) g2') (hsq 17 17 e3 (by decide) (le_refl _) g3')
                  (hsq p4 23 e4 (by decide) hp4_ge g4') (hsq p5 29 e5 (by decide) hp5_ge g5')
                  (hsq p6 31 e6 (by decide) hp6_ge g6') (hsq p7 37 e7 (by decide) hp7_ge g7')
                  (hsq p8 41 e8 (by decide) hp8_ge g8') (h1p p9 43 e9 (by decide) hp9_ge he9) (by decide)

private def checkPrimeList (ps : List ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi + 1)).all fun p =>
    if lo ≤ p then
      ps.contains p || (List.range p).any (fun d => 2 ≤ d && p % d == 0)
    else true

private lemma mem_of_checkPrimeList {ps : List ℕ} {lo hi p : ℕ}
    (hchk : checkPrimeList ps lo hi = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi) : p ∈ ps := by
  have h1 := List.all_eq_true.mp hchk p (List.mem_range.mpr (Nat.lt_succ_of_le hhi))
  simp only [hlo, ↓reduceIte, Bool.or_eq_true] at h1
  rcases h1 with hmem | hcomp
  · exact List.mem_of_elem_eq_true hmem
  · rcases List.any_eq_true.mp hcomp with ⟨d, hd_lt, hd_ok⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_ok
    have hd_lt' : d < p := List.mem_range.mp hd_lt
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_ok.2
    rcases hp.eq_one_or_self_of_dvd d hd_dvd with h | h <;> omega

private def checkE9 (L M sM p9 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, p9e, s9 =>
    if LIM ≤ M * p9e then true
    else
      let n := M * p9e
      let sn := sM * s9
      (sn ≤ 2 * n || L ≤ sn - 2 * n) &&
      checkE9 L M sM p9 k (p9e * p9) (s9 * p9 + 1)

private def checkP9Loop (L M sM delta : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, p9 =>
    if LIM ≤ M * (p9 * p9) || sM ≤ delta * (p9 - 1) then true
    else checkE9 L M sM p9 8 (p9 * p9) (p9 * p9 + p9 + 1) && checkP9Loop L M sM delta k (p9 + 2)

private def checkM (L M sM p8 : ℕ) : Bool :=
  if 2 * M ≤ sM then true
  else
    let delta := 2 * M - sM
    if sM ≤ delta * (p8 + 1) then true
    else (L ≤ delta && L ≤ sM % delta) && checkP9Loop L M sM delta 200 (p8 + 2)

private def checkPrimePow (p remMin curM curS : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ curM * pe * remMin then true
    else
      (if (curS * se) % 9 == 0 then true else f (curM * pe) (curS * se)) &&
      checkPrimePow p remMin curM curS f k (pe * p) (se * p + 1)

private lemma checkE9_sound {L M sM p9 : ℕ} (hp9 : 1 ≤ p9) :
    ∀ k e0,
      checkE9 L M sM p9 k (p9 ^ e0) (powSum p9 e0) = true →
      ∀ e, e0 ≤ e → M * p9 ^ e < LIM → 2 * (M * p9 ^ e) < sM * powSum p9 e →
        L ≤ sM * powSum p9 e - 2 * (M * p9 ^ e)
  | 0, _, h => by simp [checkE9] at h
  | k + 1, e0, h => by
    intro e he hlt hab
    simp only [checkE9] at h
    by_cases hstop : LIM ≤ M * p9 ^ e0
    · have hpow : p9 ^ e0 ≤ p9 ^ e := Nat.pow_le_pow_right hp9 he
      have : M * p9 ^ e0 ≤ M * p9 ^ e := Nat.mul_le_mul_left M hpow
      omega
    · rw [if_neg hstop] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      by_cases heq : e = e0
      · subst heq
        rcases h.1 with hle | hL
        · omega
        · exact hL
      · have h2 : checkE9 L M sM p9 k (p9 ^ (e0 + 1)) (powSum p9 (e0 + 1)) = true := by
          simpa [pow_succ, powSum] using h.2
        exact checkE9_sound hp9 k (e0 + 1) h2 e (by omega) hlt hab

private lemma checkP9Loop_sound {L M sM delta : ℕ} (hdef : sM < 2 * M) (hdelta : delta = 2 * M - sM) :
    ∀ k p0, Odd p0 → 2 ≤ p0 →
      checkP9Loop L M sM delta k p0 = true →
      ∀ p9 e9, p9.Prime → Odd p9 → p0 ≤ p9 → 2 ≤ e9 →
        M * p9 ^ e9 < LIM → 2 * (M * p9 ^ e9) < sM * powSum p9 e9 →
        L ≤ sM * powSum p9 e9 - 2 * (M * p9 ^ e9)
  | 0, _, _, _, h => by simp [checkP9Loop] at h
  | k + 1, p0, hp0_odd, hp0_2, h => by
    intro p9 e9 hp9 hp9_odd hp0_le he9 hlt hab
    simp only [checkP9Loop] at h
    by_cases hstop : LIM ≤ M * (p0 * p0) ∨ sM ≤ delta * (p0 - 1)
    · rcases hstop with hbig | hsmall
      · have h1 : p0 * p0 ≤ p9 ^ e9 := by
          calc p0 * p0 = p0 ^ 2 := (sq p0).symm
            _ ≤ p9 ^ 2 := Nat.pow_le_pow_left hp0_le 2
            _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hp9.pos he9
        have : M * (p0 * p0) ≤ M * p9 ^ e9 := Nat.mul_le_mul_left M h1
        omega
      · have hsp : sM * p0 ≤ 2 * M * (p0 - 1) := by
          have : sM * (p0 - 1) + delta * (p0 - 1) = 2 * M * (p0 - 1) := by
            rw [← add_mul, hdelta, Nat.add_sub_of_le (le_of_lt hdef)]
          have : sM * (p0 - 1) + sM = sM * p0 := by
            cases p0 with | zero => omega | succ m => simp [Nat.mul_succ]
          omega
        have hr9 := powSum_ratio_le (e := e9) hp9 hp0_2 hp0_le
        have hcontra : sM * powSum p9 e9 * (p0 - 1) ≤ 2 * (M * p9 ^ e9) * (p0 - 1) := by
          calc sM * powSum p9 e9 * (p0 - 1) = sM * (powSum p9 e9 * (p0 - 1)) := by ring
            _ ≤ sM * (p9 ^ e9 * p0) := Nat.mul_le_mul_left sM hr9
            _ = (sM * p0) * p9 ^ e9 := by ring
            _ ≤ (2 * M * (p0 - 1)) * p9 ^ e9 := Nat.mul_le_mul_right _ hsp
            _ = 2 * (M * p9 ^ e9) * (p0 - 1) := by ring
        have := Nat.le_of_mul_le_mul_right hcontra (by omega)
        omega
    · have hstop_b : (decide (LIM ≤ M * (p0 * p0)) || decide (sM ≤ delta * (p0 - 1))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact not_or.mp hstop
      rw [hstop_b] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : p9 = p0
      · subst heq
        have he9_chk : checkE9 L M sM p9 8 (p9 ^ 2) (powSum p9 2) = true := by
          have hps2 : powSum p9 2 = p9 * p9 + p9 + 1 := by simp [powSum]; ring
          simpa [sq, hps2] using h.1
        exact checkE9_sound hp9.pos 8 2 he9_chk e9 he9 hlt hab
      · have hp02_le : p0 + 2 ≤ p9 := by
          rcases hp0_odd with ⟨a, rfl⟩
          rcases hp9_odd with ⟨b, rfl⟩
          omega
        have hp02_odd : Odd (p0 + 2) := by rcases hp0_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
        exact checkP9Loop_sound hdef hdelta k (p0 + 2) hp02_odd (by omega) h.2 p9 e9 hp9 hp9_odd hp02_le he9 hlt hab

private lemma checkM_sound {L M sM p8 p9 e9 : ℕ}
    (hchk : checkM L M sM p8 = true)
    (hdef : sM < 2 * M) (hp8_odd : Odd p8) (hp9 : p9.Prime) (hp9_odd : Odd p9)
    (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hlt : M * p9 ^ e9 < LIM) (hab : 2 * (M * p9 ^ e9) < sM * powSum p9 e9) :
    L ≤ sM * powSum p9 e9 - 2 * (M * p9 ^ e9) := by
  simp only [checkM] at hchk
  have hnot1 : ¬ 2 * M ≤ sM := by omega
  rw [if_neg hnot1] at hchk
  set delta := 2 * M - sM
  by_cases hsmall : sM ≤ delta * (p8 + 1)
  · have hsp : sM * (p8 + 2) ≤ 2 * M * (p8 + 1) := by
      have : sM * (p8 + 1) + delta * (p8 + 1) = 2 * M * (p8 + 1) := by
        rw [← add_mul]; dsimp [delta]; rw [Nat.add_sub_of_le (le_of_lt hdef)]
      have : sM * (p8 + 1) + sM = sM * (p8 + 2) := by ring
      omega
    have hr9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p8 + 2) h89
    have hcontra : sM * powSum p9 e9 * (p8 + 1) ≤ 2 * (M * p9 ^ e9) * (p8 + 1) := by
      calc sM * powSum p9 e9 * (p8 + 1) = sM * (powSum p9 e9 * ((p8 + 2) - 1)) := by simp; ring
        _ ≤ sM * (p9 ^ e9 * (p8 + 2)) := Nat.mul_le_mul_left sM hr9
        _ = (sM * (p8 + 2)) * p9 ^ e9 := by ring
        _ ≤ (2 * M * (p8 + 1)) * p9 ^ e9 := Nat.mul_le_mul_right _ hsp
        _ = 2 * (M * p9 ^ e9) * (p8 + 1) := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (by omega)
    omega
  · rw [if_neg hsmall] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases he1 : e9 = 1
    · subst he1
      have hps1 : powSum p9 1 = p9 + 1 := by simp [powSum]
      rw [hps1, pow_one] at hab ⊢
      set E := sM * (p9 + 1) - 2 * (M * p9)
      have hEq : sM = E + delta * p9 := by
        have h1 : delta * p9 + sM * p9 = 2 * (M * p9) := by
          have : (delta + sM) * p9 = (2 * M) * p9 := by dsimp [delta]; rw [Nat.sub_add_cancel (le_of_lt hdef)]
          linarith
        have h2 : sM * (p9 + 1) = sM * p9 + sM := by ring
        omega
      by_contra! hltL
      have hmod : sM % delta = E := by
        rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hp82_odd : Odd (p8 + 2) := by rcases hp8_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
      exact checkP9Loop_sound hdef rfl 200 (p8 + 2) hp82_odd (by omega) hchk.2 p9 e9 hp9 hp9_odd h89 (by omega) hlt hab

private lemma checkPrimePow_sound {p remMin curM curS : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) :
    ∀ k e0,
      checkPrimePow p remMin curM curS f k (p ^ e0) (powSum p e0) = true →
      ∀ e, e0 ≤ e → curM * p ^ e * remMin < LIM → (curS * powSum p e) % 9 ≠ 0 →
        f (curM * p ^ e) (curS * powSum p e) = true
  | 0, _, h => by simp [checkPrimePow] at h
  | k + 1, e0, h => by
    intro e he hlt h9
    simp only [checkPrimePow] at h
    by_cases hstop : LIM ≤ curM * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp he
      have : curM * p ^ e0 * remMin ≤ curM * p ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left curM hpow)
      omega
    · rw [if_neg hstop] at h
      simp only [Bool.and_eq_true] at h
      by_cases heq : e = e0
      · subst heq
        have h9b : ((curS * powSum p e) % 9 == 0) = false := by simp [h9]
        have h1 := h.1
        rw [h9b] at h1
        simpa using h1
      · have h2 : checkPrimePow p remMin curM curS f k (p ^ (e0 + 1)) (powSum p (e0 + 1)) = true := by
          simpa [pow_succ, powSum] using h.2
        exact checkPrimePow_sound hp k (e0 + 1) h2 e (by omega) hlt h9

/- ### Part 4: Generic sigma expansion and abundancy impossibility helpers -/

private lemma cop_of_prime_ne {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) : q.Coprime r :=
  hq.coprime_iff_not_dvd.mpr fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)


/- ### Part 4: Extra helpers for 10-prime sigma, ratios, deficient scanner, and mod-4-2 gaps -/

private def checkSmallMod4_47 (ds : List ℕ) (L : ℕ) : Bool :=
  let b := ssBits ds
  (List.range L).all fun t =>
    if t % 4 == 2 && (t == 2 || t == 6 || t == 38 || t == 46) then true
    else if t % 4 == 2 then b.testBit t
    else true

private lemma small_mod4_47_of_check {M L t : ℕ} {ds : List ℕ}
    (hM0 : M ≠ 0) (hnd : ds.Nodup) (hdvd : ∀ d ∈ ds, d ∣ M)
    (hchk : checkSmallMod4_47 ds L = true)
    (ht : t < L) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne38 : t ≠ 38) (hne46 : t ≠ 46) :
    ∃ T ⊆ M.divisors, T.sum id = t := by
  have h1 := List.all_eq_true.mp hchk t (List.mem_range.mpr ht)
  have hcond1 : (t % 4 == 2 && (t == 2 || t == 6 || t == 38 || t == 46)) = false := by
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact Or.inr ⟨⟨⟨hne2, hne6⟩, hne38⟩, hne46⟩
  have hcond2 : (t % 4 == 2) = true := by simp [hmod]
  rw [hcond1, hcond2] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  rcases ssBits_sound ds hnd t h1 with ⟨T, hTsub, hTsum⟩
  refine ⟨T, ?_, hTsum⟩
  intro d hd
  exact Nat.mem_divisors.mpr ⟨hdvd d (List.mem_toFinset.mp (hTsub hd)), hM0⟩

private def notSmallDiv (p : ℕ) : Bool :=
  ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all fun d => p ≤ d || p % d != 0

private lemma notSmallDiv_of_prime {p : ℕ} (hp : p.Prime) : notSmallDiv p = true := by
  rw [notSmallDiv, List.all_eq_true]
  intro d hd
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases hle : p ≤ d
  · exact Or.inl hle
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def checkPrimePowDef (p remMin curM curS : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, pe, se =>
    if LIM ≤ curM * pe * remMin then true
    else
      (if (curS * se) % 9 == 0 || 2 * (curM * pe) ≤ curS * se then true else f (curM * pe) (curS * se)) &&
      checkPrimePowDef p remMin curM curS f k (pe * p) (se * p + 1)

private lemma checkPrimePowDef_sound {p remMin curM curS : ℕ} {f : ℕ → ℕ → Bool}
    (hp : 1 ≤ p) :
    ∀ k e0,
      checkPrimePowDef p remMin curM curS f k (p ^ e0) (powSum p e0) = true →
      ∀ e, e0 ≤ e → curM * p ^ e * remMin < LIM → (curS * powSum p e) % 9 ≠ 0 →
        curS * powSum p e < 2 * (curM * p ^ e) →
        f (curM * p ^ e) (curS * powSum p e) = true
  | 0, _, h => by simp [checkPrimePowDef] at h
  | k + 1, e0, h => by
    intro e he hlt h9 hdef
    simp only [checkPrimePowDef] at h
    by_cases hstop : LIM ≤ curM * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp he
      have : curM * p ^ e0 * remMin ≤ curM * p ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left curM hpow)
      omega
    · rw [if_neg hstop] at h
      simp only [Bool.and_eq_true] at h
      by_cases heq : e = e0
      · subst heq
        have hcond : ((curS * powSum p e) % 9 == 0 || decide (2 * (curM * p ^ e) ≤ curS * powSum p e)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          exact ⟨h9, by omega⟩
        have h1 := h.1
        rw [hcond] at h1
        simpa using h1
      · have h2 : checkPrimePowDef p remMin curM curS f k (p ^ (e0 + 1)) (powSum p (e0 + 1)) = true := by
          simpa [pow_succ, powSum] using h.2
        exact checkPrimePowDef_sound hp k (e0 + 1) h2 e (by omega) hlt h9 hdef

private def checkP9Scan (L m8 s8 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, p9 =>
    if LIM ≤ m8 * p9 * (p9 + 2) || s8 * p9 * (p9 + 2) ≤ 2 * m8 * (p9 - 1) * (p9 + 1) then true
    else
      (if notSmallDiv p9 then
        checkPrimePowDef p9 (p9 + 2) m8 s8 (fun M sM => checkM L M sM p9) 8 p9 (p9 + 1)
       else true) &&
      checkP9Scan L m8 s8 k (p9 + 2)

private lemma checkP9Scan_sound {L m8 s8 : ℕ} :
    ∀ k p0, Odd p0 → 2 ≤ p0 →
      checkP9Scan L m8 s8 k p0 = true →
      ∀ p9 e9 p10 e10, p9.Prime → Odd p9 → p0 ≤ p9 → 1 ≤ e9 →
        p10.Prime → Odd p10 → p9 + 2 ≤ p10 → 1 ≤ e10 →
        s8 * powSum p9 e9 < 2 * (m8 * p9 ^ e9) →
        (s8 * powSum p9 e9) % 9 ≠ 0 →
        m8 * p9 ^ e9 * p10 ^ e10 < LIM →
        2 * (m8 * p9 ^ e9 * p10 ^ e10) < s8 * powSum p9 e9 * powSum p10 e10 →
        L ≤ s8 * powSum p9 e9 * powSum p10 e10 - 2 * (m8 * p9 ^ e9 * p10 ^ e10)
  | 0, _, _, _, h => by simp [checkP9Scan] at h
  | k + 1, p0, hp0_odd, hp0_2, h => by
    intro p9 e9 p10 e10 hp9 hp9_odd hp0_le he9 hp10 hp10_odd h910 he10 hdef9 h9 hlt hab
    simp only [checkP9Scan] at h
    by_cases hstop : LIM ≤ m8 * p0 * (p0 + 2) ∨ s8 * p0 * (p0 + 2) ≤ 2 * m8 * (p0 - 1) * (p0 + 1)
    · rcases hstop with hbig | hsmall
      · have h9l : p0 ≤ p9 ^ e9 := le_trans hp0_le (by simpa using Nat.pow_le_pow_right hp9.pos he9)
        have h10l : p0 + 2 ≤ p10 ^ e10 := le_trans (by omega : p0 + 2 ≤ p10) (by simpa using Nat.pow_le_pow_right hp10.pos he10)
        have : m8 * p0 * (p0 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := by
          calc m8 * p0 * (p0 + 2) ≤ m8 * p9 ^ e9 * (p0 + 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m8 h9l)
            _ ≤ m8 * p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul_left _ h10l
        omega
      · have r9 := powSum_ratio_le (e := e9) hp9 hp0_2 hp0_le
        have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p0 + 2) (by omega)
        have hc := Nat.mul_le_mul r9 r10
        have hcontra : (s8 * powSum p9 e9 * powSum p10 e10) * ((p0 - 1) * (p0 + 1)) ≤
            (2 * (m8 * p9 ^ e9 * p10 ^ e10)) * ((p0 - 1) * (p0 + 1)) := by
          calc _ = s8 * ((powSum p9 e9 * (p0 - 1)) * (powSum p10 e10 * ((p0 + 2) - 1))) := by simp; ring
            _ ≤ s8 * ((p9 ^ e9 * p0) * (p10 ^ e10 * (p0 + 2))) := Nat.mul_le_mul_left s8 hc
            _ = (s8 * p0 * (p0 + 2)) * (p9 ^ e9 * p10 ^ e10) := by ring
            _ ≤ (2 * m8 * (p0 - 1) * (p0 + 1)) * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hsmall
            _ = _ := by ring
        have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (by omega) (by omega))
        omega
    · have hstop_b : (decide (LIM ≤ m8 * p0 * (p0 + 2)) ||
          decide (s8 * p0 * (p0 + 2) ≤ 2 * m8 * (p0 - 1) * (p0 + 1))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact not_or.mp hstop
      rw [hstop_b] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      by_cases heq : p9 = p0
      · subst heq
        have h1 := h.1
        rw [notSmallDiv_of_prime hp9] at h1
        simp only [↓reduceIte] at h1
        have hchkM := checkPrimePowDef_sound hp9.pos 8 1 (by simpa [powSum] using h1) e9 he9
          (by have h10l : p9 + 2 ≤ p10 ^ e10 := le_trans h910 (by simpa using Nat.pow_le_pow_right hp10.pos he10)
              calc m8 * p9 ^ e9 * (p9 + 2) ≤ m8 * p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul_left _ h10l
                _ < LIM := hlt)
          h9 hdef9
        exact checkM_sound hchkM hdef9 hp9_odd hp10 hp10_odd h910 he10 hlt hab
      · have hp02_le : p0 + 2 ≤ p9 := by
          rcases hp0_odd with ⟨a, rfl⟩; rcases hp9_odd with ⟨b, rfl⟩; omega
        have hp02_odd : Odd (p0 + 2) := by rcases hp0_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
        exact checkP9Scan_sound k (p0 + 2) hp02_odd (by omega) h.2 p9 e9 p10 e10
          hp9 hp9_odd hp02_le he9 hp10 hp10_odd h910 he10 hdef9 h9 hlt hab

private lemma def_of_mul_def {a sa b sb : ℕ} (hb : b ≤ sb) (h : sa * sb < 2 * (a * b)) :
    sa < 2 * a := by
  by_contra! hge
  have : 2 * (a * b) ≤ sa * sb := by
    calc 2 * (a * b) = (2 * a) * b := by ring
      _ ≤ sa * sb := Nat.mul_le_mul hge hb
  omega

private lemma sigma_ten_primes {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (h67 : p6 < p7) (h78 : p7 < p8) (h89 : p8 < p9) (h910 : p9 < p10) :
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 ∧
    sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 := by
  have cp : ∀ {q r eq er : ℕ}, q.Prime → r.Prime → q < r → (q ^ eq).Coprime (r ^ er) :=
    fun hq hr hlt => ((cop_of_prime_ne hq hr (by omega)).pow_left _).pow_right _
  have c12 : (p1 ^ e1).Coprime (p2 ^ e2) := cp hp1 hp2 h12
  have c123 : (p1 ^ e1 * p2 ^ e2).Coprime (p3 ^ e3) :=
    (cp hp1 hp3 (by omega)).mul_left (cp hp2 hp3 h23)
  have c1234 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).Coprime (p4 ^ e4) :=
    ((cp hp1 hp4 (by omega)).mul_left (cp hp2 hp4 (by omega))).mul_left (cp hp3 hp4 h34)
  have c12345 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Coprime (p5 ^ e5) :=
    (((cp hp1 hp5 (by omega)).mul_left (cp hp2 hp5 (by omega))).mul_left (cp hp3 hp5 (by omega))).mul_left
      (cp hp4 hp5 h45)
  have c123456 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Coprime (p6 ^ e6) :=
    ((((cp hp1 hp6 (by omega)).mul_left (cp hp2 hp6 (by omega))).mul_left (cp hp3 hp6 (by omega))).mul_left
      (cp hp4 hp6 (by omega))).mul_left (cp hp5 hp6 h56)
  have c1234567 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Coprime (p7 ^ e7) :=
    (((((cp hp1 hp7 (by omega)).mul_left (cp hp2 hp7 (by omega))).mul_left (cp hp3 hp7 (by omega))).mul_left
      (cp hp4 hp7 (by omega))).mul_left (cp hp5 hp7 (by omega))).mul_left (cp hp6 hp7 h67)
  have c12345678 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).Coprime (p8 ^ e8) :=
    ((((((cp hp1 hp8 (by omega)).mul_left (cp hp2 hp8 (by omega))).mul_left (cp hp3 hp8 (by omega))).mul_left
      (cp hp4 hp8 (by omega))).mul_left (cp hp5 hp8 (by omega))).mul_left (cp hp6 hp8 (by omega))).mul_left
      (cp hp7 hp8 h78)
  have c123456789 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8).Coprime (p9 ^ e9) :=
    (((((((cp hp1 hp9 (by omega)).mul_left (cp hp2 hp9 (by omega))).mul_left (cp hp3 hp9 (by omega))).mul_left
      (cp hp4 hp9 (by omega))).mul_left (cp hp5 hp9 (by omega))).mul_left (cp hp6 hp9 (by omega))).mul_left
      (cp hp7 hp9 (by omega))).mul_left (cp hp8 hp9 h89)
  have c10 : (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9).Coprime (p10 ^ e10) :=
    ((((((((cp hp1 hp10 (by omega)).mul_left (cp hp2 hp10 (by omega))).mul_left (cp hp3 hp10 (by omega))).mul_left
      (cp hp4 hp10 (by omega))).mul_left (cp hp5 hp10 (by omega))).mul_left (cp hp6 hp10 (by omega))).mul_left
      (cp hp7 hp10 (by omega))).mul_left (cp hp8 hp10 (by omega))).mul_left (cp hp9 hp10 h910)
  have hM : sigma 1 (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) =
      powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
      powSum p7 e7 * powSum p8 e8 * powSum p9 e9 := by
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime c123456789,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c12345678,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c1234567,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c123456,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c12345,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c1234,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c123,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime c12,
      sigma_one_apply_prime_pow hp1, sigma_one_apply_prime_pow hp2, sigma_one_apply_prime_pow hp3,
      sigma_one_apply_prime_pow hp4, sigma_one_apply_prime_pow hp5, sigma_one_apply_prime_pow hp6,
      sigma_one_apply_prime_pow hp7, sigma_one_apply_prime_pow hp8, sigma_one_apply_prime_pow hp9]
  refine ⟨hM, ?_⟩
  rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime c10, hM,
    sigma_one_apply_prime_pow hp10]

private lemma ten_ratio_le
    {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp6 : p6.Prime) (hp7 : p7.Prime) (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hq1 : 2 ≤ q1) (h1 : q1 ≤ p1) (hq2 : 2 ≤ q2) (h2 : q2 ≤ p2) (hq3 : 2 ≤ q3) (h3 : q3 ≤ p3)
    (hq4 : 2 ≤ q4) (h4 : q4 ≤ p4) (hq5 : 2 ≤ q5) (h5 : q5 ≤ p5) (hq6 : 2 ≤ q6) (h6 : q6 ≤ p6)
    (hq7 : 2 ≤ q7) (h7 : q7 ≤ p7) (hq8 : 2 ≤ q8) (h8 : q8 ≤ p8) (hq9 : 2 ≤ q9) (h9 : q9 ≤ p9)
    (hq10 : 2 ≤ q10) (h10 : q10 ≤ p10) :
    (powSum p1 e1 * powSum p2 e2 * powSum p3 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
     powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
    ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1)) ≤
    (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
    (q1 * q2 * q3 * q4 * q5 * q6 * q7 * q8 * q9 * q10) := by
  have r1 := powSum_ratio_le (e := e1) hp1 hq1 h1
  have r2 := powSum_ratio_le (e := e2) hp2 hq2 h2
  have r3 := powSum_ratio_le (e := e3) hp3 hq3 h3
  have r4 := powSum_ratio_le (e := e4) hp4 hq4 h4
  have r5 := powSum_ratio_le (e := e5) hp5 hq5 h5
  have r6 := powSum_ratio_le (e := e6) hp6 hq6 h6
  have r7 := powSum_ratio_le (e := e7) hp7 hq7 h7
  have r8 := powSum_ratio_le (e := e8) hp8 hq8 h8
  have r9 := powSum_ratio_le (e := e9) hp9 hq9 h9
  have r10 := powSum_ratio_le (e := e10) hp10 hq10 h10
  have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4) r5) r6) r7) r8) r9) r10
  calc _ = powSum p1 e1 * (q1 - 1) * (powSum p2 e2 * (q2 - 1)) * (powSum p3 e3 * (q3 - 1)) *
      (powSum p4 e4 * (q4 - 1)) * (powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1)) *
      (powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1)) *
      (powSum p10 e10 * (q10 - 1)) := by ring
    _ ≤ p1 ^ e1 * q1 * (p2 ^ e2 * q2) * (p3 ^ e3 * q3) * (p4 ^ e4 * q4) * (p5 ^ e5 * q5) *
      (p6 ^ e6 * q6) * (p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9) * (p10 ^ e10 * q10) := hc
    _ = _ := by ring

private lemma nine_ratio_e1_2_le
    {e2 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 q4 q5 q6 q7 q8 q9 q10 : ℕ}
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp8 : p8.Prime) (hp9 : p9.Prime) (hp10 : p10.Prime)
    (hq4 : 2 ≤ q4) (h4 : q4 ≤ p4) (hq5 : 2 ≤ q5) (h5 : q5 ≤ p5) (hq6 : 2 ≤ q6) (h6 : q6 ≤ p6)
    (hq7 : 2 ≤ q7) (h7 : q7 ≤ p7) (hq8 : 2 ≤ q8) (h8 : q8 ≤ p8) (hq9 : 2 ≤ q9) (h9 : q9 ≤ p9)
    (hq10 : 2 ≤ q10) (h10 : q10 ≤ p10) :
    (powSum 3 2 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 *
     powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
    (9 * 12 * 16 * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) * (q8 - 1) * (q9 - 1) * (q10 - 1)) ≤
    (3 ^ 2 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) *
    (13 * 13 * 17 * q4 * q5 * q6 * q7 * q8 * q9 * q10) := by
  have r2 := powSum_ratio_le (e := e2) (by decide : Nat.Prime 13) (by decide) (le_refl 13)
  have r3 := powSum_ratio_le (e := e3) (by decide : Nat.Prime 17) (by decide) (le_refl 17)
  have r4 := powSum_ratio_le (e := e4) hp4 hq4 h4
  have r5 := powSum_ratio_le (e := e5) hp5 hq5 h5
  have r6 := powSum_ratio_le (e := e6) hp6 hq6 h6
  have r7 := powSum_ratio_le (e := e7) hp7 hq7 h7
  have r8 := powSum_ratio_le (e := e8) hp8 hq8 h8
  have r9 := powSum_ratio_le (e := e9) hp9 hq9 h9
  have r10 := powSum_ratio_le (e := e10) hp10 hq10 h10
  have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4) r5) r6) r7) r8) r9) r10
  have hps32 : powSum 3 2 = 13 := by decide
  rw [hps32]
  calc _ = (13 * 9) * (powSum 13 e2 * (13 - 1) * (powSum 17 e3 * (17 - 1)) *
      (powSum p4 e4 * (q4 - 1)) * (powSum p5 e5 * (q5 - 1)) * (powSum p6 e6 * (q6 - 1)) *
      (powSum p7 e7 * (q7 - 1)) * (powSum p8 e8 * (q8 - 1)) * (powSum p9 e9 * (q9 - 1)) *
      (powSum p10 e10 * (q10 - 1))) := by ring
    _ ≤ (13 * 9) * (13 ^ e2 * 13 * (17 ^ e3 * 17) * (p4 ^ e4 * q4) * (p5 ^ e5 * q5) *
      (p6 ^ e6 * q6) * (p7 ^ e7 * q7) * (p8 ^ e8 * q8) * (p9 ^ e9 * q9) * (p10 ^ e10 * q10)) :=
        Nat.mul_le_mul_left _ hc
    _ = _ := by ring

private lemma contra_of_ratio {P S A B : ℕ} (hab : 2 * P < S)
    (hle : S * B ≤ P * A) (hAB : A ≤ 2 * B) (hB : 0 < B) : False := by
  have hcontra : S * B ≤ (2 * P) * B := by
    calc S * B ≤ P * A := hle
      _ ≤ P * (2 * B) := Nat.mul_le_mul_left P hAB
      _ = (2 * P) * B := by ring
  have := Nat.le_of_mul_le_mul_right hcontra hB
  omega

private lemma bound10_of_ratio {P S A B k : ℕ} (hP : 0 < P)
    (hle : S * B ≤ P * A) (hAB : 10 * A < k * B) : 10 * S < k * P := by
  have hlt : 10 * S * B < k * P * B := by
    calc 10 * S * B = 10 * (S * B) := by ring
      _ ≤ 10 * (P * A) := Nat.mul_le_mul_left 10 hle
      _ = P * (10 * A) := by ring
      _ < P * (k * B) := Nat.mul_lt_mul_of_pos_left hAB hP
      _ = k * P * B := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

/- ### Part 5: Conjunct 1 (3^>=2 * 13 * 17, next=25, rem=7) -/

private def d29_init : List ℕ := [1, 3, 9, 13, 17, 27, 29, 39, 51, 87, 117]
private def d29_rest : List ℕ :=
  [153, 221, 261, 351, 377, 459, 493, 663, 783, 1131, 1479, 1989, 3393, 4437, 5967, 6409,
   10179, 13311, 19227, 57681]

private def d31_init : List ℕ := [1, 3, 9, 13, 17, 27, 31, 39, 51, 93, 117]
private def d31_rest : List ℕ :=
  [153, 221, 279, 351, 403, 459, 527, 663, 837, 1209, 1581, 1989, 3627, 4743, 5967, 6851,
   10881, 14229, 20553, 61659]

private def d37_init : List ℕ := [1, 3, 9, 13, 17, 27, 37, 39, 51, 111, 117]
private def d37_rest : List ℕ :=
  [153, 221, 333, 351, 459, 481, 629, 663, 999, 1443, 1887, 1989, 4329, 5661, 5967, 8177,
   12987, 16983, 24531, 73593]

private lemma cov_B29 : Covers 173043 47 129321 := by
  have h := covers_of_init_greedy (M := 173043) (L := 36) (dInit := d29_init) (dRest := d29_rest)
    (U0 := 357) (target := 129321) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fun t ht1 ht2 => h t (by omega) ht2

private lemma cov_B31 : Covers 184977 47 137536 :=
  covers_of_init_greedy (dInit := d31_init) (dRest := d31_rest) (U0 := 354)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma cov_B37 : Covers 220779 47 162225 := by
  have h := covers_of_init_greedy (M := 220779) (L := 36) (dInit := d37_init) (dRest := d37_rest)
    (U0 := 389) (target := 162225) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fun t ht1 ht2 => h t (by omega) ht2

private lemma small_B29 {t : ℕ} (ht : t < 47) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne38 : t ≠ 38) (hne46 : t ≠ 46) :
    ∃ T ⊆ (173043 : ℕ).divisors, T.sum id = t :=
  small_mod4_47_of_check (ds := d29_init) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ht hmod hne2 hne6 hne38 hne46

private lemma small_B31 {t : ℕ} (ht : t < 47) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne38 : t ≠ 38) (hne46 : t ≠ 46) :
    ∃ T ⊆ (184977 : ℕ).divisors, T.sum id = t :=
  small_mod4_47_of_check (ds := d31_init) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ht hmod hne2 hne6 hne38 hne46

private lemma small_B37 {t : ℕ} (ht : t < 47) (hmod : t % 4 = 2)
    (hne2 : t ≠ 2) (hne6 : t ≠ 6) (hne38 : t ≠ 38) (hne46 : t ≠ 46) :
    ∃ T ⊆ (220779 : ℕ).divisors, T.sum id = t :=
  small_mod4_47_of_check (ds := d37_init) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ht hmod hne2 hne6 hne38 hne46

private lemma rc_3_317 : ResCovers (13 * 17) 3 120 :=
  resCovers_of_check (ds := [1, 13]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rc_13_317 : ResCovers (27 * 17) 13 120 :=
  resCovers_of_check (ds := [1, 3, 9, 17, 27]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rc_17_317 : ResCovers (27 * 13) 17 120 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 27]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rc_29_317 : ResCovers (27 * 13 * 17) 29 120 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 27, 39]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rc_31_317 : ResCovers (27 * 13 * 17) 31 120 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 27, 39]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rc_37_317 : ResCovers (27 * 13 * 17) 37 120 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 27, 39]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma lift_base_4 {p4 U0 e1 e2 e3 e4 : ℕ}
    (hp4 : p4.Prime) (hp4_20 : 20 ≤ p4) (hp4_40 : p4 ≤ 40)
    (hU0_lo : 129321 ≤ U0) (hrat0 : 73 * (27 * 13 * 17 * p4) ≤ 100 * U0)
    (hcov_init : Covers (27 * 13 * 17 * p4) 47 U0)
    (hrc4 : ResCovers (27 * 13 * 17) p4 120)
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) :
    let a4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4
    let SA4 := p4 ^ (e4 - 1) * (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * U0)))
    Covers a4 47 SA4 ∧ 129321 ≤ SA4 ∧ 73 * a4 ≤ 100 * SA4 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp4_ne0 : p4 ≠ 0 := hp4.ne_zero
  have hcov0 : Covers ((13 * 17 * p4) * 3 ^ 3) 47 U0 := by convert hcov_init using 1; ring
  have hcop1 : (13 * 17 * p4).Coprime 3 :=
    ((by decide : Nat.Coprime 13 3).mul_left (by decide)).mul_left (cop_of_prime_ne hp4 hp3 (by omega))
  have hrc1 : ResCovers (13 * 17 * p4) 3 120 :=
    resCovers_mono_dvd (by positivity) ⟨p4, by ring⟩ rc_3_317
  have hcov1 : Covers (3 ^ e1 * 13 * 17 * p4) 47 (3 ^ (e1 - 3) * U0) := by
    have h := mul_lift_iter (by positivity) hp3 hcop1 hrc1 (by omega) hcov0 (e1 - 3)
    have h3e : 3 + (e1 - 3) = e1 := by omega
    rw [h3e] at h; convert h using 1; ring
  set U1 := 3 ^ (e1 - 3) * U0
  have hU1 : 129321 ≤ U1 := le_trans hU0_lo (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have h3d : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
    _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num⟩
  have hcop2 : (3 ^ e1 * 17 * p4).Coprime 13 :=
    (((cop_of_prime_ne hp3 hp13 (by decide)).pow_left e1).mul_left (by decide)).mul_left
      (cop_of_prime_ne hp4 hp13 (by omega))
  have hrc2 : ResCovers (3 ^ e1 * 17 * p4) 13 120 := by
    rcases h3d with ⟨q, hq⟩; exact resCovers_mono_dvd (by positivity) ⟨q * p4, by rw [hq]; ring⟩ rc_13_317
  have hcov2 : Covers (3 ^ e1 * 13 ^ e2 * 17 * p4) 47 (13 ^ (e2 - 1) * U1) := by
    have hcov1' : Covers ((3 ^ e1 * 17 * p4) * 13 ^ 1) 47 U1 := by convert hcov1 using 1; ring
    have h := mul_lift_iter (by positivity) hp13 hcop2 hrc2 (by omega) hcov1' (e2 - 1)
    have h1e : 1 + (e2 - 1) = e2 := by omega
    rw [h1e] at h; convert h using 1; ring
  set U2 := 13 ^ (e2 - 1) * U1
  have hU2 : 129321 ≤ U2 := le_trans hU1 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
  have hcop3 : (3 ^ e1 * 13 ^ e2 * p4).Coprime 17 :=
    (((cop_of_prime_ne hp3 hp17 (by decide)).pow_left e1).mul_left
      ((cop_of_prime_ne hp13 hp17 (by decide)).pow_left e2)).mul_left
      (cop_of_prime_ne hp4 hp17 (by omega))
  have hrc3 : ResCovers (3 ^ e1 * 13 ^ e2 * p4) 17 120 := by
    rcases h3d with ⟨q1, hq1⟩; rcases h13d with ⟨q2, hq2⟩
    exact resCovers_mono_dvd (by positivity) ⟨q1 * q2 * p4, by rw [hq1, hq2]; ring⟩ rc_17_317
  have hcov3 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4) 47 (17 ^ (e3 - 1) * U2) := by
    have hcov2' : Covers ((3 ^ e1 * 13 ^ e2 * p4) * 17 ^ 1) 47 U2 := by convert hcov2 using 1; ring
    have h := mul_lift_iter (by positivity) hp17 hcop3 hrc3 (by omega) hcov2' (e3 - 1)
    have h1e : 1 + (e3 - 1) = e3 := by omega
    rw [h1e] at h; convert h using 1; ring
  set U3 := 17 ^ (e3 - 1) * U2
  have hU3 : 129321 ≤ U3 := le_trans hU2 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have h17d : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
  have hcop4 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3).Coprime p4 :=
    (((cop_of_prime_ne hp3 hp4 (by omega)).pow_left e1).mul_left
      ((cop_of_prime_ne hp13 hp4 (by omega)).pow_left e2)).mul_left
      ((cop_of_prime_ne hp17 hp4 (by omega)).pow_left e3)
  have hrc4' : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3) p4 120 := by
    rcases h3d with ⟨q1, hq1⟩; rcases h13d with ⟨q2, hq2⟩; rcases h17d with ⟨q3, hq3⟩
    exact resCovers_mono_dvd (by positivity) ⟨q1 * q2 * q3, by rw [hq1, hq2, hq3]; ring⟩ hrc4
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4) 47 (p4 ^ (e4 - 1) * U3) := by
    have hcov3' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3) * p4 ^ 1) 47 U3 := by convert hcov3 using 1; ring
    have h := mul_lift_iter (by positivity) hp4 hcop4 hrc4' (by omega) hcov3' (e4 - 1)
    have h1e : 1 + (e4 - 1) = e4 := by omega
    rw [h1e] at h; exact h
  have hU4 : 129321 ≤ p4 ^ (e4 - 1) * U3 := le_trans hU3 (Nat.le_mul_of_pos_left _ (pow_pos hp4.pos _))
  have hrat : 73 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4) ≤ 100 * (p4 ^ (e4 - 1) * U3) := by
    have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num
    have h13p : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
      _ = 13 * 13 ^ (e2 - 1) := by ring
    have h17p : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by calc 17 ^ e3 = 17 ^ (1 + (e3 - 1)) := by congr 1; omega
      _ = 17 * 17 ^ (e3 - 1) := by ring
    have hp4p : p4 ^ e4 = p4 * p4 ^ (e4 - 1) := by calc p4 ^ e4 = p4 ^ (1 + (e4 - 1)) := by congr 1; omega
      _ = p4 * p4 ^ (e4 - 1) := by ring
    calc 73 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4)
        = (73 * (27 * 13 * 17 * p4)) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * p4 ^ (e4 - 1)) := by
          rw [h3p, h13p, h17p, hp4p]; ring
      _ ≤ (100 * U0) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * p4 ^ (e4 - 1)) :=
          Nat.mul_le_mul_right _ hrat0
      _ = 100 * (p4 ^ (e4 - 1) * U3) := by dsimp [U3, U2, U1]; ring
  exact ⟨hcov4, hU4, hrat⟩

private lemma p10_lift_cond_C1 {a9 SA9 p10 : ℕ}
    (ha9_lo : 16446277878381 ≤ a9) (hSA9_ratio : 73 * a9 ≤ 100 * SA9) (ha9_p10 : a9 * p10 < LIM) :
    47 * (p10 + 1) ≤ SA9 + 1 := by
  have h1 : 100 * a9 * (47 * (p10 + 1)) = 4700 * (a9 * p10) + 4700 * a9 := by ring
  have h2 : 73 * a9 * a9 ≤ 100 * a9 * SA9 := by
    calc 73 * a9 * a9 = a9 * (73 * a9) := by ring
      _ ≤ a9 * (100 * SA9) := Nat.mul_le_mul_left a9 hSA9_ratio
      _ = 100 * a9 * SA9 := by ring
  have hstep1 : 1200578285121813 ≤ 73 * a9 := by omega
  have hstep2 : 4700 * LIM ≤ 1200578285117113 * a9 := by
    calc 4700 * LIM ≤ 1200578285117113 * 16446277878381 := by decide
      _ ≤ 1200578285117113 * a9 := Nat.mul_le_mul_left _ ha9_lo
  have h3 : 4700 * LIM + 4700 * a9 ≤ 73 * a9 * a9 := by
    calc 4700 * LIM + 4700 * a9 ≤ 1200578285117113 * a9 + 4700 * a9 := Nat.add_le_add_right hstep2 _
      _ = 1200578285121813 * a9 := by ring
      _ ≤ (73 * a9) * a9 := Nat.mul_le_mul_right a9 hstep1
  have hmul_le : 100 * a9 * (47 * (p10 + 1)) ≤ 100 * a9 * SA9 := by
    calc 100 * a9 * (47 * (p10 + 1)) = 4700 * (a9 * p10) + 4700 * a9 := h1
      _ ≤ 4700 * LIM + 4700 * a9 := Nat.add_le_add_right (Nat.mul_le_mul_left 4700 (le_of_lt ha9_p10)) _
      _ ≤ 73 * a9 * a9 := h3
      _ ≤ 100 * a9 * SA9 := h2
  have hle := Nat.le_of_mul_le_mul_left hmul_le (by omega : 0 < 100 * a9)
  omega

private def c1_p4 : List ℕ := [29, 31, 37]
private def c1_p5 : List ℕ := [31, 37, 41, 43, 47]
private def c1_p6 : List ℕ := [37, 41, 43, 47, 53, 59]
private def c1_p7 : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73]
private def c1_p8 : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private lemma chk_c1_p5 : checkPrimeList c1_p5 31 49 = true := by decide +kernel
private lemma chk_c1_p6 : checkPrimeList c1_p6 37 59 = true := by decide +kernel
private lemma chk_c1_p7 : checkPrimeList c1_p7 41 74 = true := by decide +kernel
private lemma chk_c1_p8 : checkPrimeList c1_p8 43 109 = true := by decide +kernel

private def checkC1_p8 (curM curS p7 : ℕ) : Bool :=
  c1_p8.all fun p8 =>
    if p8 < p7 + 2 then true
    else if curS * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * curM * (p8 - 1) * (p8 + 1) * (p8 + 3) then true
    else checkPrimePowDef p8 ((p8 + 2) * (p8 + 4)) curM curS (fun m8 s8 => checkP9Scan 47 m8 s8 100 (p8 + 2)) 8 p8 (p8 + 1)

private def checkC1_p7 (curM curS p6 : ℕ) : Bool :=
  c1_p7.all fun p7 =>
    if p7 < p6 + 2 then true
    else if curS * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤
        2 * curM * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) then true
    else checkPrimePowDef p7 ((p7 + 2) * (p7 + 4) * (p7 + 6)) curM curS (fun m7 s7 => checkC1_p8 m7 s7 p7) 8 p7 (p7 + 1)

private def checkC1_p6 (curM curS p5 : ℕ) : Bool :=
  c1_p6.all fun p6 =>
    if p6 < p5 + 2 then true
    else if curS * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
        2 * curM * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7) then true
    else checkPrimePowDef p6 ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) curM curS (fun m6 s6 => checkC1_p7 m6 s6 p6) 8 p6 (p6 + 1)

private def checkC1_p5 (curM curS p4 : ℕ) : Bool :=
  c1_p5.all fun p5 =>
    if p5 < p4 + 2 then true
    else if curS * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ≤
        2 * curM * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9) then true
    else checkPrimePowDef p5 ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) curM curS
      (fun m5 s5 => checkC1_p6 m5 s5 p5) 8 p5 (p5 + 1)

private def checkC1_p4 (curM curS : ℕ) : Bool :=
  c1_p4.all fun p4 =>
    if curS * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6) * (p4 + 8) * (p4 + 10) * (p4 + 12) ≤
        2 * curM * (p4 - 1) * (p4 + 1) * (p4 + 3) * (p4 + 5) * (p4 + 7) * (p4 + 9) * (p4 + 11) then true
    else checkPrimePowDef p4 ((p4 + 2) * (p4 + 4) * (p4 + 6) * (p4 + 8) * (p4 + 10) * (p4 + 12)) curM curS
      (fun m4 s4 => checkC1_p5 m4 s4 p4) 8 p4 (p4 + 1)

private def checkAll_C1 : Bool :=
  checkPrimePowDef 3 (13 * 17 * 29 * 31 * 37 * 41 * 43 * 47 * 53) 1 1 (fun m1 s1 =>
    checkPrimePowDef 13 (17 * 29 * 31 * 37 * 41 * 43 * 47 * 53) m1 s1 (fun m2 s2 =>
      checkPrimePowDef 17 (29 * 31 * 37 * 41 * 43 * 47 * 53) m2 s2 checkC1_p4 8 17 18)
    10 13 14)
  20 27 40

private lemma checkAll_C1_ok : checkAll_C1 = true := by decide +kernel

private lemma v3_C1 {e1 e2 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hp4 : p4.Prime) (hp4_cases : p4 = 29 ∨ p4 = 31 ∨ p4 = 37) (he4 : 1 ≤ e4)
    (hp5 : p5.Prime) (hp5_lo : 31 ≤ p5) (h45 : p4 + 2 ≤ p5) (hp5_hi : p5 ≤ 49) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_lo : 37 ≤ p6) (h56 : p5 + 2 ≤ p6) (hp6_hi : p6 ≤ 59) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_lo : 41 ≤ p7) (h67 : p6 + 2 ≤ p7) (hp7_hi : p7 ≤ 74) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_lo : 43 ≤ p8) (h78 : p7 + 2 ≤ p8) (hp8_hi : p8 ≤ 109) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_lo : 47 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_lo : 53 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hM_def : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 *
              powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
              2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 *
           powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot9 : ¬ 9 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 *
                  powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :
    47 ≤ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 *
         powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
         2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have not9_of_dvd : ∀ a b, ¬ 9 ∣ a * b → a % 9 ≠ 0 := fun a b h hm =>
    h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) b)
  have hpow_ge : ∀ (q e a : ℕ), 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    le_trans ha (by simpa using Nat.pow_le_pow_right (by omega) he)
  have hp4_lo : 29 ≤ p4 := by rcases hp4_cases with rfl | rfl | rfl <;> decide
  have h13l := hpow_ge 13 e2 13 (by decide) (le_refl _) he2
  have h17l := hpow_ge 17 e3 17 (by decide) (le_refl _) he3
  have h4l := hpow_ge p4 e4 29 (by decide) hp4_lo he4
  have h5l := hpow_ge p5 e5 31 (by decide) hp5_lo he5
  have h6l := hpow_ge p6 e6 37 (by decide) hp6_lo he6
  have h7l := hpow_ge p7 e7 41 (by decide) hp7_lo he7
  have h8l := hpow_ge p8 e8 43 (by decide) hp8_lo he8
  have h9l := hpow_ge p9 e9 47 (by decide) hp9_lo he9
  have h10l := hpow_ge p10 e10 53 (by decide) hp10_lo he10
  have hd8 : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 *
      powSum p6 e6 * powSum p7 e7 * powSum p8 e8 <
      2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) :=
    def_of_mul_def (pow_le_powSum p9 e9) hM_def
  have hd7 := def_of_mul_def (pow_le_powSum p8 e8) hd8
  have hd6 := def_of_mul_def (pow_le_powSum p7 e7) hd7
  have hd5 := def_of_mul_def (pow_le_powSum p6 e6) hd6
  have hd4 := def_of_mul_def (pow_le_powSum p5 e5) hd5
  have hd3 := def_of_mul_def (pow_le_powSum p4 e4) hd4
  have hd2 := def_of_mul_def (pow_le_powSum 17 e3) hd3
  have hd1 := def_of_mul_def (pow_le_powSum 13 e2) hd2
  have h27 : (27 : ℕ) = 3 ^ 3 := by decide
  have h40 : (40 : ℕ) = powSum 3 3 := by decide
  have hs1 := checkPrimePowDef_sound (p := 3) (by decide) 20 3 (by rw [← h27, ← h40]; exact checkAll_C1_ok) e1 he1
    (by have : 13 * 17 * 29 * 31 * 37 * 41 * 43 * 47 * 53 ≤
          13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 1 * 3 ^ e1 * (13 * 17 * 29 * 31 * 37 * 41 * 43 * 47 * 53)
            ≤ 3 ^ e1 * (13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
              rw [one_mul]; exact Nat.mul_le_mul_left _ this
          _ = _ := by ring
          _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 13 e2 * powSum 17 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
      (by intro h; apply hnot9; convert h using 1; ring))
    (by simpa [one_mul] using hd1)
  simp only [one_mul] at hs1
  have hs2 := checkPrimePowDef_sound (p := 13) (by decide) 10 1 (by simpa [powSum] using hs1) e2 he2
    (by have : 17 * 29 * 31 * 37 * 41 * 43 * 47 * 53 ≤
          17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 ^ e1 * 13 ^ e2 * (17 * 29 * 31 * 37 * 41 * 43 * 47 * 53)
            ≤ 3 ^ e1 * 13 ^ e2 * (17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
          _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 17 e3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
      (by intro h; apply hnot9; convert h using 1; ring))
    hd2
  set m3 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3
  set s3 := powSum 3 e1 * powSum 13 e2 * powSum 17 e3
  have hs3 : checkC1_p4 m3 s3 = true :=
    checkPrimePowDef_sound (p := 17) (by decide) 8 1 (by simpa [powSum] using hs2) e3 he3
      (by have : 29 * 31 * 37 * 41 * 43 * 47 * 53 ≤
            p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m3 * (29 * 31 * 37 * 41 * 43 * 47 * 53)
              ≤ m3 * (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m3]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s3]; ring))
      hd3
  have hp4_mem : p4 ∈ c1_p4 := by rcases hp4_cases with rfl | rfl | rfl <;> simp [c1_p4]
  have hp4_chk := List.all_eq_true.mp hs3 p4 hp4_mem
  have hnc4 : ¬ s3 * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6) * (p4 + 8) * (p4 + 10) * (p4 + 12) ≤
      2 * m3 * (p4 - 1) * (p4 + 1) * (p4 + 3) * (p4 + 5) * (p4 + 7) * (p4 + 9) * (p4 + 11) := by
    intro hle
    have r4 := powSum_ratio_le (e := e4) hp4 (by omega) (le_refl p4)
    have r5 := powSum_ratio_le (e := e5) hp5 (by omega) h45
    have r6 := powSum_ratio_le (e := e6) hp6 (by omega : 2 ≤ p4 + 4) (by omega)
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ p4 + 6) (by omega)
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ p4 + 8) (by omega)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p4 + 10) (by omega)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p4 + 12) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r4 r5) r6) r7) r8) r9) r10
    have hcontra : (s3 * powSum p4 e4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
        ((p4 - 1) * (p4 + 1) * (p4 + 3) * (p4 + 5) * (p4 + 7) * (p4 + 9) * (p4 + 11)) ≤
        (2 * (m3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) *
        ((p4 - 1) * (p4 + 1) * (p4 + 3) * (p4 + 5) * (p4 + 7) * (p4 + 9) * (p4 + 11)) := by
      calc _ = s3 * ((((((powSum p4 e4 * (p4 - 1)) * (powSum p5 e5 * ((p4 + 2) - 1))) *
            (powSum p6 e6 * ((p4 + 4) - 1))) * (powSum p7 e7 * ((p4 + 6) - 1))) *
            (powSum p8 e8 * ((p4 + 8) - 1))) * (powSum p9 e9 * ((p4 + 10) - 1)) *
            (powSum p10 e10 * ((p4 + 12) - 1))) := by simp; ring
        _ ≤ s3 * ((((((p4 ^ e4 * p4) * (p5 ^ e5 * (p4 + 2))) * (p6 ^ e6 * (p4 + 4))) *
            (p7 ^ e7 * (p4 + 6))) * (p8 ^ e8 * (p4 + 8))) * (p9 ^ e9 * (p4 + 10)) *
            (p10 ^ e10 * (p4 + 12))) := Nat.mul_le_mul_left s3 hc
        _ = (s3 * p4 * (p4 + 2) * (p4 + 4) * (p4 + 6) * (p4 + 8) * (p4 + 10) * (p4 + 12)) *
            (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m3 * (p4 - 1) * (p4 + 1) * (p4 + 3) * (p4 + 5) * (p4 + 7) * (p4 + 9) * (p4 + 11)) *
            (p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    omega
  rw [if_neg hnc4] at hp4_chk
  set m4 := m3 * p4 ^ e4
  set s4 := s3 * powSum p4 e4
  have hs4 : checkC1_p5 m4 s4 p4 = true :=
    checkPrimePowDef_sound hp4.pos 8 1 (by simpa [powSum] using hp4_chk) e4 he4
      (by have h5p := hpow_ge p5 e5 (p4 + 2) (by omega) h45 he5
          have h6p := hpow_ge p6 e6 (p4 + 4) (by omega) (by omega) he6
          have h7p := hpow_ge p7 e7 (p4 + 6) (by omega) (by omega) he7
          have h8p := hpow_ge p8 e8 (p4 + 8) (by omega) (by omega) he8
          have h9p := hpow_ge p9 e9 (p4 + 10) (by omega) (by omega) he9
          have h10p := hpow_ge p10 e10 (p4 + 12) (by omega) (by omega) he10
          have : (p4 + 2) * (p4 + 4) * (p4 + 6) * (p4 + 8) * (p4 + 10) * (p4 + 12) ≤
              p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m4 * ((p4 + 2) * (p4 + 4) * (p4 + 6) * (p4 + 8) * (p4 + 10) * (p4 + 12))
              ≤ m4 * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m4, m3]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s4, s3]; ring))
      hd4
  have hp5_chk := List.all_eq_true.mp hs4 p5 (mem_of_checkPrimeList chk_c1_p5 hp5 hp5_lo hp5_hi)
  rw [if_neg (by omega : ¬ p5 < p4 + 2)] at hp5_chk
  have hnc5 : ¬ s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ≤
      2 * m4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9) := by
    intro hle
    have r5 := powSum_ratio_le (e := e5) hp5 (by omega) (le_refl p5)
    have r6 := powSum_ratio_le (e := e6) hp6 (by omega) h56
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega : 2 ≤ p5 + 4) (by omega)
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ p5 + 6) (by omega)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p5 + 8) (by omega)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p5 + 10) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r5 r6) r7) r8) r9) r10
    have hcontra : (s4 * powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
        ((p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9)) ≤
        (2 * (m4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) *
        ((p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9)) := by
      calc _ = s4 * (((((powSum p5 e5 * (p5 - 1)) * (powSum p6 e6 * ((p5 + 2) - 1))) *
            (powSum p7 e7 * ((p5 + 4) - 1))) * (powSum p8 e8 * ((p5 + 6) - 1))) *
            (powSum p9 e9 * ((p5 + 8) - 1)) * (powSum p10 e10 * ((p5 + 10) - 1))) := by simp; ring
        _ ≤ s4 * (((((p5 ^ e5 * p5) * (p6 ^ e6 * (p5 + 2))) * (p7 ^ e7 * (p5 + 4))) *
            (p8 ^ e8 * (p5 + 6))) * (p9 ^ e9 * (p5 + 8)) * (p10 ^ e10 * (p5 + 10))) := Nat.mul_le_mul_left s4 hc
        _ = (s4 * p5 * (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10)) *
            (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m4 * (p5 - 1) * (p5 + 1) * (p5 + 3) * (p5 + 5) * (p5 + 7) * (p5 + 9)) *
            (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    omega
  rw [if_neg hnc5] at hp5_chk
  set m5 := m4 * p5 ^ e5
  set s5 := s4 * powSum p5 e5
  have hs5 : checkC1_p6 m5 s5 p5 = true :=
    checkPrimePowDef_sound hp5.pos 8 1 (by simpa [powSum] using hp5_chk) e5 he5
      (by have h6p := hpow_ge p6 e6 (p5 + 2) (by omega) h56 he6
          have h7p := hpow_ge p7 e7 (p5 + 4) (by omega) (by omega) he7
          have h8p := hpow_ge p8 e8 (p5 + 6) (by omega) (by omega) he8
          have h9p := hpow_ge p9 e9 (p5 + 8) (by omega) (by omega) he9
          have h10p := hpow_ge p10 e10 (p5 + 10) (by omega) (by omega) he10
          have : (p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10) ≤
              p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m5 * ((p5 + 2) * (p5 + 4) * (p5 + 6) * (p5 + 8) * (p5 + 10))
              ≤ m5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m5, m4, m3]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s5, s4, s3]; ring))
      hd5
  have hp6_chk := List.all_eq_true.mp hs5 p6 (mem_of_checkPrimeList chk_c1_p6 hp6 hp6_lo hp6_hi)
  rw [if_neg (by omega : ¬ p6 < p5 + 2)] at hp6_chk
  have hnc6 : ¬ s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
      2 * m5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7) := by
    intro hle
    have r6 := powSum_ratio_le (e := e6) hp6 (by omega) (le_refl p6)
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega) h67
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ p6 + 4) (by omega)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p6 + 6) (by omega)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p6 + 8) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r6 r7) r8) r9) r10
    have hcontra : (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
        ((p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) ≤
        (2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) *
        ((p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) := by
      calc _ = s5 * ((((powSum p6 e6 * (p6 - 1)) * (powSum p7 e7 * ((p6 + 2) - 1))) *
            (powSum p8 e8 * ((p6 + 4) - 1))) * (powSum p9 e9 * ((p6 + 6) - 1)) *
            (powSum p10 e10 * ((p6 + 8) - 1))) := by simp; ring
        _ ≤ s5 * ((((p6 ^ e6 * p6) * (p7 ^ e7 * (p6 + 2))) * (p8 ^ e8 * (p6 + 4))) *
            (p9 ^ e9 * (p6 + 6)) * (p10 ^ e10 * (p6 + 8))) := Nat.mul_le_mul_left s5 hc
        _ = (s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) *
            (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) *
            (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega))
    omega
  rw [if_neg hnc6] at hp6_chk
  set m6 := m5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  have hs6 : checkC1_p7 m6 s6 p6 = true :=
    checkPrimePowDef_sound hp6.pos 8 1 (by simpa [powSum] using hp6_chk) e6 he6
      (by have h7p := hpow_ge p7 e7 (p6 + 2) (by omega) h67 he7
          have h8p := hpow_ge p8 e8 (p6 + 4) (by omega) (by omega) he8
          have h9p := hpow_ge p9 e9 (p6 + 6) (by omega) (by omega) he9
          have h10p := hpow_ge p10 e10 (p6 + 8) (by omega) (by omega) he10
          have : (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))
              ≤ m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m6, m5, m4, m3]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s6, s5, s4, s3]; ring))
      hd6
  have hp7_chk := List.all_eq_true.mp hs6 p7 (mem_of_checkPrimeList chk_c1_p7 hp7 hp7_lo hp7_hi)
  rw [if_neg (by omega : ¬ p7 < p6 + 2)] at hp7_chk
  have hnc7 : ¬ s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤
      2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) := by
    intro hle
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega) (le_refl p7)
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega) h78
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p7 + 4) (by omega)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p7 + 6) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9) r10
    have hcontra : (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
        ((p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) ≤
        (2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) := by
      calc _ = s6 * (((powSum p7 e7 * (p7 - 1)) * (powSum p8 e8 * ((p7 + 2) - 1))) *
            (powSum p9 e9 * ((p7 + 4) - 1)) * (powSum p10 e10 * ((p7 + 6) - 1))) := by simp; ring
        _ ≤ s6 * (((p7 ^ e7 * p7) * (p8 ^ e8 * (p7 + 2))) * (p9 ^ e9 * (p7 + 4)) * (p10 ^ e10 * (p7 + 6))) :=
            Nat.mul_le_mul_left s6 hc
        _ = (s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    omega
  rw [if_neg hnc7] at hp7_chk
  set m7 := m6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hs7 : checkC1_p8 m7 s7 p7 = true :=
    checkPrimePowDef_sound hp7.pos 8 1 (by simpa [powSum] using hp7_chk) e7 he7
      (by have h8p := hpow_ge p8 e8 (p7 + 2) (by omega) h78 he8
          have h9p := hpow_ge p9 e9 (p7 + 4) (by omega) (by omega) he9
          have h10p := hpow_ge p10 e10 (p7 + 6) (by omega) (by omega) he10
          have : (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) ≤ m7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m7, m6, m5, m4, m3]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s7, s6, s5, s4, s3]; ring))
      hd7
  have hp8_chk := List.all_eq_true.mp hs7 p8 (mem_of_checkPrimeList chk_c1_p8 hp8 hp8_lo hp8_hi)
  rw [if_neg (by omega : ¬ p8 < p7 + 2)] at hp8_chk
  have hnc8 : ¬ s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * m7 * (p8 - 1) * (p8 + 1) * (p8 + 3) := by
    intro hle
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega) (le_refl p8)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega) h89
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p8 + 4) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul r8 r9) r10
    have hcontra : (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * ((p8 - 1) * (p8 + 1) * (p8 + 3)) ≤
        (2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((p8 - 1) * (p8 + 1) * (p8 + 3)) := by
      calc _ = s7 * (((powSum p8 e8 * (p8 - 1)) * (powSum p9 e9 * ((p8 + 2) - 1))) * (powSum p10 e10 * ((p8 + 4) - 1))) := by simp; ring
        _ ≤ s7 * (((p8 ^ e8 * p8) * (p9 ^ e9 * (p8 + 2))) * (p10 ^ e10 * (p8 + 4))) := Nat.mul_le_mul_left s7 hc
        _ = (s7 * p8 * (p8 + 2) * (p8 + 4)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m7 * (p8 - 1) * (p8 + 1) * (p8 + 3)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    omega
  rw [if_neg hnc8] at hp8_chk
  set m8 := m7 * p8 ^ e8
  set s8 := s7 * powSum p8 e8
  have hs8 : checkP9Scan 47 m8 s8 100 (p8 + 2) = true :=
    checkPrimePowDef_sound hp8.pos 8 1 (by simpa [powSum] using hp8_chk) e8 he8
      (by have h9p := hpow_ge p9 e9 (p8 + 2) (by omega) h89 he9
          have h10p := hpow_ge p10 e10 (p8 + 4) (by omega) (by omega) he10
          have : (p8 + 2) * (p8 + 4) ≤ p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul h9p h10p
          calc m8 * ((p8 + 2) * (p8 + 4)) ≤ m8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m8, m7, m6, m5, m4, m3]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s8, s7, s6, s5, s4, s3]; ring))
      hd8
  have hp82_odd : Odd (p8 + 2) := by rcases hp8_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
  exact checkP9Scan_sound 100 (p8 + 2) hp82_odd (by omega) hs8 p9 e9 p10 e10
    hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hM_def (not9_of_dvd _ (powSum p10 e10) hnot9) hn_lt hab

private lemma solve_C1 {e1 e2 e3 p4 e4 p5 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he1 : 2 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (hp4 : p4.Prime) (hp4_odd : Odd p4) (he4 : 1 ≤ e4) (hp4_25 : 25 ≤ p4)
    (hp5 : p5.Prime) (hp5_odd : Odd p5) (he5 : 1 ≤ e5) (h45_2 : p4 + 2 ≤ p5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 1 ≤ e6) (h56_2 : p5 + 2 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 1 ≤ e7) (h67_2 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (he8 : 1 ≤ e8) (h78_2 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (he9 : 1 ≤ e9) (h89_2 : p8 + 2 ≤ p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (he10 : 1 ≤ e10) (h910_2 : p9 + 2 ≤ p10)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hdef : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    False := by
  have hp4_lo : 29 ≤ p4 := by
    have h25 : p4 ≠ 25 := fun h => by subst h; norm_num at hp4
    have h27 : p4 ≠ 27 := fun h => by subst h; norm_num at hp4
    rcases hp4_odd with ⟨k, hk⟩; omega
  have hp5_lo : 31 ≤ p5 := by omega
  have hp6_lo : 37 ≤ p6 := by
    have h33 : p6 ≠ 33 := fun h => by subst h; norm_num at hp6
    have h35 : p6 ≠ 35 := fun h => by subst h; norm_num at hp6
    rcases hp6_odd with ⟨k, hk⟩; omega
  have hp7_lo : 41 ≤ p7 := by
    have h39 : p7 ≠ 39 := fun h => by subst h; norm_num at hp7
    rcases hp7_odd with ⟨k, hk⟩; omega
  have hp8_lo : 43 ≤ p8 := by omega
  have hp9_lo : 47 ≤ p9 := by
    have h45 : p9 ≠ 45 := fun h => by subst h; norm_num at hp9
    rcases hp9_odd with ⟨k, hk⟩; omega
  have hp10_lo : 53 ≤ p10 := by
    have h49 : p10 ≠ 49 := fun h => by subst h; norm_num at hp10
    have h51 : p10 ≠ 51 := fun h => by subst h; norm_num at hp10
    rcases hp10_odd with ⟨k, hk⟩; omega
  set n := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have ⟨hsig_M, hsig_n⟩ := sigma_ten_primes (p1 := 3) (p2 := 13) (p3 := 17)
    (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
    (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  rw [hsig_n] at hab_s
  have he1_ge3 : 3 ≤ e1 := by
    by_contra hlt
    have he2eq : e1 = 2 := by omega
    subst he2eq
    have hle := nine_ratio_e1_2_le (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7)
      (e8 := e8) (e9 := e9) (e10 := e10) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) hp4_lo (by decide) hp5_lo (by decide) hp6_lo (by decide) hp7_lo
      (by decide) hp8_lo (by decide) hp9_lo (by decide) hp10_lo
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp4_hi : p4 ≤ 40 := by
    by_contra! hgt
    have h4_41 : 41 ≤ p4 := by omega
    have h5_43 : 43 ≤ p5 := by omega
    have h6_47 : 47 ≤ p6 := by
      have h45 : p6 ≠ 45 := fun h => by subst h; norm_num at hp6
      rcases hp6_odd with ⟨k, hk⟩; omega
    have h7_53 : 53 ≤ p7 := by
      have h49 : p7 ≠ 49 := fun h => by subst h; norm_num at hp7
      have h51 : p7 ≠ 51 := fun h => by subst h; norm_num at hp7
      rcases hp7_odd with ⟨k, hk⟩; omega
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17)
      (by decide) h4_41 (by decide) h5_43 (by decide) h6_47 (by decide) h7_53
      (by decide) (by omega : 55 ≤ p8) (by decide) (by omega : 57 ≤ p9) (by decide) (by omega : 59 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp4_cases : p4 = 29 ∨ p4 = 31 ∨ p4 = 37 := by
    have h33 : p4 ≠ 33 := fun h => by subst h; norm_num at hp4
    have h35 : p4 ≠ 35 := fun h => by subst h; norm_num at hp4
    have h39 : p4 ≠ 39 := fun h => by subst h; norm_num at hp4
    rcases hp4_odd with ⟨k, hk⟩; omega
  have hp5_hi : p5 ≤ 49 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp4_lo
      (by decide) (by omega : 50 ≤ p5) (by decide) (by omega : 52 ≤ p6) (by decide) (by omega : 54 ≤ p7)
      (by decide) (by omega : 56 ≤ p8) (by decide) (by omega : 58 ≤ p9) (by decide) (by omega : 60 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp6_hi : p6 ≤ 59 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp4_lo
      (by decide) hp5_lo (by decide) (by omega : 60 ≤ p6) (by decide) (by omega : 62 ≤ p7)
      (by decide) (by omega : 64 ≤ p8) (by decide) (by omega : 66 ≤ p9) (by decide) (by omega : 68 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp7_hi : p7 ≤ 74 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp4_lo
      (by decide) hp5_lo (by decide) hp6_lo (by decide) (by omega : 75 ≤ p7)
      (by decide) (by omega : 77 ≤ p8) (by decide) (by omega : 79 ≤ p9) (by decide) (by omega : 81 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp8_hi : p8 ≤ 109 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp4_lo
      (by decide) hp5_lo (by decide) hp6_lo (by decide) hp7_lo
      (by decide) (by omega : 110 ≤ p8) (by decide) (by omega : 112 ≤ p9) (by decide) (by omega : 114 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp9_hi : p9 ≤ 569 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp4_lo
      (by decide) hp5_lo (by decide) hp6_lo (by decide) hp7_lo (by decide) hp8_lo
      (by decide) (by omega : 570 ≤ p9) (by decide) (by omega : 572 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hn_pos : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos hp4.pos e4)) (pow_pos hp5.pos e5)) (pow_pos hp6.pos e6))
      (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)) (pow_pos hp10.pos e10)
  have h10 : 10 * sigma 1 n < 21 * n := by
    rw [hsig_n]
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) hp4 hp5 hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) hp4_lo
      (by decide) hp5_lo (by decide) hp6_lo (by decide) hp7_lo (by decide) hp8_lo
      (by decide) hp9_lo (by decide) hp10_lo
    exact bound10_of_ratio hn_pos hle (by decide)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  have hE_10 : 10 * E < n := by dsimp [E]; omega
  have hpp : n.Pseudoperfect := by
    by_cases hE_big : 47 ≤ E
    · set a4 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4
      have hbase : ∃ SA4, Covers a4 47 SA4 ∧ 129321 ≤ SA4 ∧ 73 * a4 ≤ 100 * SA4 := by
        rcases hp4_cases with rfl | rfl | rfl
        · exact ⟨_, lift_base_4 (U0 := 129321) (by decide) (by decide) (by decide) (by decide) (by decide) cov_B29 rc_29_317 he1_ge3 he2 he3 he4⟩
        · exact ⟨_, lift_base_4 (U0 := 137536) (by decide) (by decide) (by decide) (by decide) (by decide) cov_B31 rc_31_317 he1_ge3 he2 he3 he4⟩
        · exact ⟨_, lift_base_4 (U0 := 162225) (by decide) (by decide) (by decide) (by decide) (by decide) cov_B37 rc_37_317 he1_ge3 he2 he3 he4⟩
      rcases hbase with ⟨SA4, hcov4, hSA4_ge, hSA4_rat⟩
      have ha4_ne : a4 ≠ 0 := by
        dsimp [a4]; exact Nat.mul_ne_zero (by positivity) (pow_ne_zero e4 hp4.ne_zero)
      have hcop_a4 : ∀ p : ℕ, p.Prime → p4 < p → a4.Coprime p := fun p hp hlt =>
        (((cop_of_prime_ne (by decide) hp (by omega)).pow_left e1).mul_left
          ((cop_of_prime_ne (by decide) hp (by omega)).pow_left e2)).mul_left
          ((cop_of_prime_ne (by decide) hp (by omega)).pow_left e3) |>.mul_left
          ((cop_of_prime_ne hp4 hp (by omega)).pow_left e4)
      have hcov5 := lift_prime_pow ha4_ne hp5 (hcop_a4 p5 hp5 (by omega)) (by decide) (by omega) (by omega) hcov4 e5
      set a5 := a4 * p5 ^ e5; set SA5 := SA4 * powSum p5 e5
      have hSA5_ge : 129321 ≤ SA5 := le_trans hSA4_ge (Nat.le_mul_of_pos_right _ (powSum_pos p5 e5))
      have ha5_ne : a5 ≠ 0 := Nat.mul_ne_zero ha4_ne (pow_ne_zero e5 hp5.ne_zero)
      have hcop6 : a5.Coprime p6 := (hcop_a4 p6 hp6 (by omega)).mul_left ((cop_of_prime_ne hp5 hp6 (by omega)).pow_left e5)
      have hcov6 := lift_prime_pow ha5_ne hp6 hcop6 (by decide) (by omega) (by omega) hcov5 e6
      set a6 := a5 * p6 ^ e6; set SA6 := SA5 * powSum p6 e6
      have hSA6_ge : 129321 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right _ (powSum_pos p6 e6))
      have ha6_ne : a6 ≠ 0 := Nat.mul_ne_zero ha5_ne (pow_ne_zero e6 hp6.ne_zero)
      have hcop7 : a6.Coprime p7 := ((hcop_a4 p7 hp7 (by omega)).mul_left
        ((cop_of_prime_ne hp5 hp7 (by omega)).pow_left e5)).mul_left ((cop_of_prime_ne hp6 hp7 (by omega)).pow_left e6)
      have hcov7 := lift_prime_pow ha6_ne hp7 hcop7 (by decide) (by omega) (by omega) hcov6 e7
      set a7 := a6 * p7 ^ e7; set SA7 := SA6 * powSum p7 e7
      have hSA7_ge : 129321 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right _ (powSum_pos p7 e7))
      have ha7_ne : a7 ≠ 0 := Nat.mul_ne_zero ha6_ne (pow_ne_zero e7 hp7.ne_zero)
      have hcop8 : a7.Coprime p8 := (((hcop_a4 p8 hp8 (by omega)).mul_left
        ((cop_of_prime_ne hp5 hp8 (by omega)).pow_left e5)).mul_left
        ((cop_of_prime_ne hp6 hp8 (by omega)).pow_left e6)).mul_left ((cop_of_prime_ne hp7 hp8 (by omega)).pow_left e7)
      have hcov8 := lift_prime_pow ha7_ne hp8 hcop8 (by decide) (by omega) (by omega) hcov7 e8
      set a8 := a7 * p8 ^ e8; set SA8 := SA7 * powSum p8 e8
      have hSA8_ge : 129321 ≤ SA8 := le_trans hSA7_ge (Nat.le_mul_of_pos_right _ (powSum_pos p8 e8))
      have ha8_ne : a8 ≠ 0 := Nat.mul_ne_zero ha7_ne (pow_ne_zero e8 hp8.ne_zero)
      have hcop9 : a8.Coprime p9 := ((((hcop_a4 p9 hp9 (by omega)).mul_left
        ((cop_of_prime_ne hp5 hp9 (by omega)).pow_left e5)).mul_left
        ((cop_of_prime_ne hp6 hp9 (by omega)).pow_left e6)).mul_left
        ((cop_of_prime_ne hp7 hp9 (by omega)).pow_left e7)).mul_left ((cop_of_prime_ne hp8 hp9 (by omega)).pow_left e8)
      have hcov9 := lift_prime_pow ha8_ne hp9 hcop9 (by decide) (by omega) (by omega) hcov8 e9
      set a9 := a8 * p9 ^ e9; set SA9 := SA8 * powSum p9 e9
      have ha9_ne : a9 ≠ 0 := Nat.mul_ne_zero ha8_ne (pow_ne_zero e9 hp9.ne_zero)
      have hcop10 : a9.Coprime p10 := (((((hcop_a4 p10 hp10 (by omega)).mul_left
        ((cop_of_prime_ne hp5 hp10 (by omega)).pow_left e5)).mul_left
        ((cop_of_prime_ne hp6 hp10 (by omega)).pow_left e6)).mul_left
        ((cop_of_prime_ne hp7 hp10 (by omega)).pow_left e7)).mul_left
        ((cop_of_prime_ne hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_of_prime_ne hp9 hp10 (by omega)).pow_left e9)
      have hSA9_rat : 73 * a9 ≤ 100 * SA9 := by
        calc 73 * a9 = (73 * a4) * (p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) := by dsimp [a9, a8, a7, a6, a5]; ring
          _ ≤ (100 * SA4) * (powSum p5 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9) :=
              Nat.mul_le_mul hSA4_rat (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (pow_le_powSum p5 e5) (pow_le_powSum p6 e6)) (pow_le_powSum p7 e7)) (pow_le_powSum p8 e8)) (pow_le_powSum p9 e9))
          _ = 100 * SA9 := by dsimp [SA9, SA8, SA7, SA6, SA5]; ring
      have ha9_lo : 16446277878381 ≤ a9 := by
        have h3l : 27 ≤ 3 ^ e1 := by calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1_ge3
        have h13l : 13 ≤ 13 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he2
        have h17l : 17 ≤ 17 ^ e3 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) he3
        have h4l : 29 ≤ p4 ^ e4 := le_trans hp4_lo (by simpa using Nat.pow_le_pow_right hp4.pos he4)
        have h5l : 31 ≤ p5 ^ e5 := le_trans hp5_lo (by simpa using Nat.pow_le_pow_right hp5.pos he5)
        have h6l : 37 ≤ p6 ^ e6 := le_trans hp6_lo (by simpa using Nat.pow_le_pow_right hp6.pos he6)
        have h7l : 41 ≤ p7 ^ e7 := le_trans hp7_lo (by simpa using Nat.pow_le_pow_right hp7.pos he7)
        have h8l : 43 ≤ p8 ^ e8 := le_trans hp8_lo (by simpa using Nat.pow_le_pow_right hp8.pos he8)
        have h9l : 47 ≤ p9 ^ e9 := le_trans hp9_lo (by simpa using Nat.pow_le_pow_right hp9.pos he9)
        calc 16446277878381 = 27 * 13 * 17 * 29 * 31 * 37 * 41 * 43 * 47 := by decide
          _ ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 := by gcongr
          _ = a9 := by dsimp [a9, a8, a7, a6, a5, a4]
      have ha9_p10 : a9 * p10 < LIM := by
        have hp10l : p10 ≤ p10 ^ e10 := by simpa using Nat.pow_le_pow_right hp10.pos he10
        calc a9 * p10 ≤ a9 * p10 ^ e10 := Nat.mul_le_mul_left a9 hp10l
          _ = n := by dsimp [n, a9, a8, a7, a6, a5, a4]
          _ < LIM := hn_lt
      have h10cond : 47 * (p10 + 1) ≤ SA9 + 1 := p10_lift_cond_C1 ha9_lo hSA9_rat ha9_p10
      have hcov10 : Covers n 47 (SA9 * powSum p10 e10) :=
        lift_prime_pow ha9_ne hp10 hcop10 (by decide) (by omega) h10cond hcov9 e10
      have hSA10_rat : 73 * n ≤ 100 * (SA9 * powSum p10 e10) := by
        calc 73 * n = (73 * a9) * p10 ^ e10 := by dsimp [n, a9, a8, a7, a6, a5, a4]; ring
          _ ≤ (100 * SA9) * powSum p10 e10 := Nat.mul_le_mul hSA9_rat (pow_le_powSum p10 e10)
          _ = 100 * (SA9 * powSum p10 e10) := by ring
      have hE_le : E ≤ SA9 * powSum p10 e10 := by omega
      rcases hcov10 E hE_big hE_le with ⟨T, hT, hTs⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT hTs
    · have hE_lt : E < 47 := Nat.lt_of_not_ge hE_big
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]
        have hlt9 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM := by
          have hp10l : 1 ≤ p10 ^ e10 := Nat.one_le_pow _ _ hp10.pos
          calc _ = (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 1 := by ring
            _ ≤ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * p10 ^ e10 :=
                Nat.mul_le_mul_left _ hp10l
            _ < LIM := hn_lt
        exact dvd_mul_of_dvd_left
          (four_dvd_sigma he1 he2 he3 hp4_odd (by omega) he4 hp5_odd (by omega) he5
            hp6_odd (by omega) he6 hp7_odd (by omega) he7 hp8_odd (by omega) he8 hp9_odd (by omega) he9 hlt9) _
      have hn_odd : Odd n := by
        have h1 : Odd (3 ^ e1 * 13 ^ e2 * 17 ^ e3) :=
          ((by decide : Odd 3).pow.mul (by decide : Odd 13).pow).mul (by decide : Odd 17).pow
        exact ((((((h1.mul hp4_odd.pow).mul hp5_odd.pow).mul hp6_odd.pow).mul hp7_odd.pow).mul
          hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
      have hE_mod4 : E % 4 = 2 := by
        have hab_n2 : 2 * n < sigma 1 n := abundant_sigma hab_n
        rcases hn_odd with ⟨k, hk⟩; rcases h4_sig with ⟨q, hq⟩; dsimp [E]; omega
      by_cases hgap : E = 2 ∨ E = 6 ∨ E = 38 ∨ E = 46
      · have h9_n : 9 ∣ n := by
          have h3_9 : 9 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 2), by calc 3 ^ e1 = 3 ^ (2 + (e1 - 2)) := by congr 1; omega
            _ = 9 * 3 ^ (e1 - 2) := by rw [pow_add]; norm_num⟩
          rcases h3_9 with ⟨q, hq⟩
          exact ⟨q * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by
            dsimp [n]; rw [hq]; ring⟩
        have hnot9 : ¬ 9 ∣ sigma 1 n := fun h9s => by
          rcases Nat.dvd_sub h9s (dvd_mul_of_dvd_right h9_n 2) with ⟨k, hk⟩
          rcases hgap with h2 | h6 | h38 | h46 <;> omega
        set M := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
        have hM_ne : M ≠ 0 := by
          dsimp [M]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
            (by positivity) (pow_ne_zero e4 hp4.ne_zero)) (pow_ne_zero e5 hp5.ne_zero))
            (pow_ne_zero e6 hp6.ne_zero)) (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)) (pow_ne_zero e9 hp9.ne_zero)
        have hM_pd : M ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          refine ⟨⟨p10 ^ e10, by dsimp [n, M]⟩, lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM_ne) ?_⟩
          exact lt_of_lt_of_le (by decide : 1 < 53) (le_trans hp10_lo (by simpa using Nat.pow_le_pow_right hp10.pos he10))
        have hM_def_s := deficient_sigma hM_ne (hdef M hM_pd)
        rw [hsig_M] at hM_def_s; rw [hsig_n] at hnot9
        have hge47 := v3_C1 he1_ge3 he2 he3 hp4 hp4_cases he4 hp5 hp5_lo h45_2 hp5_hi he5
          hp6 hp6_lo h56_2 hp6_hi he6 hp7 hp7_lo h67_2 hp7_hi he7 hp8 hp8_odd hp8_lo h78_2 hp8_hi he8
          hp9 hp9_odd hp9_lo h89_2 he9 hp10 hp10_odd hp10_lo h910_2 he10 hM_def_s hn_lt hab_s hnot9
        have : 47 ≤ E := by dsimp [E]; rw [hsig_n]; exact hge47
        omega
      · push Not at hgap
        have hM_dvd : 27 * 13 * 17 * p4 ∣ n := by
          have h3d : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
            _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num⟩
          rcases h3d with ⟨q1, hq1⟩; rcases dvd_pow_self 13 (by omega : e2 ≠ 0) with ⟨q2, hq2⟩
          rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨q3, hq3⟩
          rcases dvd_pow_self p4 (by omega : e4 ≠ 0) with ⟨q4, hq4⟩
          exact ⟨q1 * q2 * q3 * q4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by
            dsimp [n]; rw [hq1, hq2, hq3, hq4]; ring⟩
        have hT_ex : ∃ T ⊆ (27 * 13 * 17 * p4).divisors, T.sum id = E := by
          rcases hp4_cases with rfl | rfl | rfl
          · exact small_B29 hE_lt hE_mod4 hgap.1 hgap.2.1 hgap.2.2.1 hgap.2.2.2
          · exact small_B31 hE_lt hE_mod4 hgap.1 hgap.2.1 hgap.2.2.1 hgap.2.2.2
          · exact small_B37 hE_lt hE_mod4 hgap.1 hgap.2.1 hgap.2.2.1 hgap.2.2.2
        rcases hT_ex with ⟨T, hT, hTs⟩
        exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T
          (hT.trans (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hn_pos) hM_dvd)) hTs
  exact hnot_pp hpp

/- ### Part 6: Conjunct 2 (3^>=3 * 13 * 17 * 23 * 29, next=31, rem=5) -/

private def dC2_init : List ℕ := [1, 3, 9, 13, 17, 23, 27, 29, 39, 51, 69]
private def dC2_rest : List ℕ :=
  [87, 117, 153, 207, 221, 261, 299, 351, 377, 391, 459, 493, 621, 663, 667, 783, 897, 1131, 1173,
   1479, 1989, 2001, 2691, 3393, 3519, 4437, 5083, 5967, 6003, 6409, 8073, 8671, 10179, 10557,
   11339, 13311, 15249, 18009, 19227, 26013, 34017, 45747, 57681, 78039, 102051, 137241, 147407,
   173043, 234117, 306153, 442221, 1326663]

private lemma cov_MC2 : Covers 3979989 20 3277591 :=
  covers_of_init_greedy (dInit := dC2_init) (dRest := dC2_rest) (U0 := 261)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma small_MC2 {t : ℕ} (ht : t < 20) (hmod : t % 4 = 2) (hne2 : t ≠ 2) (hne6 : t ≠ 6) :
    ∃ T ⊆ (3979989 : ℕ).divisors, T.sum id = t :=
  small_mod4_of_check (ds := dC2_init) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ht hmod hne2 hne6

private lemma rcC2_3 : ResCovers (13 * 17 * 23 * 29) 3 100 :=
  resCovers_of_check (ds := [1, 13]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rcC2_13 : ResCovers (27 * 17 * 23 * 29) 13 100 :=
  resCovers_of_check (ds := [1, 3, 9, 17, 23]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rcC2_17 : ResCovers (27 * 13 * 23 * 29) 17 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 23]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rcC2_23 : ResCovers (27 * 13 * 17 * 29) 23 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 27]) (by decide) (by decide) (by decide) (by decide +kernel)
private lemma rcC2_29 : ResCovers (27 * 13 * 17 * 23) 29 100 :=
  resCovers_of_check (ds := [1, 3, 9, 13, 17, 23]) (by decide) (by decide) (by decide) (by decide +kernel)

private lemma lift_baseC2 {e1 e2 e3 e4 e5 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) :
    let a5 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5
    let SA5 := 29 ^ (e5 - 1) * (23 ^ (e4 - 1) * (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 3277591))))
    Covers a5 20 SA5 ∧ 3277591 ≤ SA5 ∧ 82 * a5 ≤ 100 * SA5 := by
  have hp3 : Nat.Prime 3 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  have hM_eq : (3979989 : ℕ) = (13 * 17 * 23 * 29) * 3 ^ 3 := by decide
  have hcov0 : Covers ((13 * 17 * 23 * 29) * 3 ^ 3) 20 3277591 := by rw [← hM_eq]; exact cov_MC2
  have hcov1 : Covers (3 ^ e1 * 13 * 17 * 23 * 29) 20 (3 ^ (e1 - 3) * 3277591) := by
    have h := mul_lift_iter (by decide) hp3 (by decide) rcC2_3 (by decide) hcov0 (e1 - 3)
    have h3e : 3 + (e1 - 3) = e1 := by omega
    rw [h3e] at h; convert h using 1; ring
  set U1 := 3 ^ (e1 - 3) * 3277591
  have hU1 : 3277591 ≤ U1 := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  have h3d : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
    _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num⟩
  have hcop2 : (3 ^ e1 * 17 * 23 * 29).Coprime 13 :=
    ((((cop_of_prime_ne hp3 hp13 (by decide)).pow_left e1).mul_left (by decide)).mul_left (by decide)).mul_left (by decide)
  have hrc2 : ResCovers (3 ^ e1 * 17 * 23 * 29) 13 100 := by
    rcases h3d with ⟨q, hq⟩; exact resCovers_mono_dvd (by positivity) ⟨q, by rw [hq]; ring⟩ rcC2_13
  have hcov2 : Covers (3 ^ e1 * 13 ^ e2 * 17 * 23 * 29) 20 (13 ^ (e2 - 1) * U1) := by
    have hcov1' : Covers ((3 ^ e1 * 17 * 23 * 29) * 13 ^ 1) 20 U1 := by convert hcov1 using 1; ring
    have h := mul_lift_iter (by positivity) hp13 hcop2 hrc2 (by omega) hcov1' (e2 - 1)
    have h1e : 1 + (e2 - 1) = e2 := by omega
    rw [h1e] at h; convert h using 1; ring
  set U2 := 13 ^ (e2 - 1) * U1
  have hU2 : 3277591 ≤ U2 := le_trans hU1 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have h13d : 13 ∣ 13 ^ e2 := dvd_pow_self 13 (by omega)
  have hcop3 : (3 ^ e1 * 13 ^ e2 * 23 * 29).Coprime 17 :=
    ((((cop_of_prime_ne hp3 hp17 (by decide)).pow_left e1).mul_left
      ((cop_of_prime_ne hp13 hp17 (by decide)).pow_left e2)).mul_left (by decide)).mul_left (by decide)
  have hrc3 : ResCovers (3 ^ e1 * 13 ^ e2 * 23 * 29) 17 100 := by
    rcases h3d with ⟨q1, hq1⟩; rcases h13d with ⟨q2, hq2⟩
    exact resCovers_mono_dvd (by positivity) ⟨q1 * q2, by rw [hq1, hq2]; ring⟩ rcC2_17
  have hcov3 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 * 29) 20 (17 ^ (e3 - 1) * U2) := by
    have hcov2' : Covers ((3 ^ e1 * 13 ^ e2 * 23 * 29) * 17 ^ 1) 20 U2 := by convert hcov2 using 1; ring
    have h := mul_lift_iter (by positivity) hp17 hcop3 hrc3 (by omega) hcov2' (e3 - 1)
    have h1e : 1 + (e3 - 1) = e3 := by omega
    rw [h1e] at h; convert h using 1; ring
  set U3 := 17 ^ (e3 - 1) * U2
  have hU3 : 3277591 ≤ U3 := le_trans hU2 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have h17d : 17 ∣ 17 ^ e3 := dvd_pow_self 17 (by omega)
  have hcop4 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29).Coprime 23 :=
    ((((cop_of_prime_ne hp3 hp23 (by decide)).pow_left e1).mul_left
      ((cop_of_prime_ne hp13 hp23 (by decide)).pow_left e2)).mul_left
      ((cop_of_prime_ne hp17 hp23 (by decide)).pow_left e3)).mul_left (by decide)
  have hrc4 : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29) 23 100 := by
    rcases h3d with ⟨q1, hq1⟩; rcases h13d with ⟨q2, hq2⟩; rcases h17d with ⟨q3, hq3⟩
    exact resCovers_mono_dvd (by positivity) ⟨q1 * q2 * q3, by rw [hq1, hq2, hq3]; ring⟩ rcC2_23
  have hcov4 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29) 20 (23 ^ (e4 - 1) * U3) := by
    have hcov3' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 29) * 23 ^ 1) 20 U3 := by convert hcov3 using 1; ring
    have h := mul_lift_iter (by positivity) hp23 hcop4 hrc4 (by omega) hcov3' (e4 - 1)
    have h1e : 1 + (e4 - 1) = e4 := by omega
    rw [h1e] at h; convert h using 1; ring
  set U4 := 23 ^ (e4 - 1) * U3
  have hU4 : 3277591 ≤ U4 := le_trans hU3 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have h23d : 23 ∣ 23 ^ e4 := dvd_pow_self 23 (by omega)
  have hcop5 : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4).Coprime 29 :=
    ((((cop_of_prime_ne hp3 hp29 (by decide)).pow_left e1).mul_left
      ((cop_of_prime_ne hp13 hp29 (by decide)).pow_left e2)).mul_left
      ((cop_of_prime_ne hp17 hp29 (by decide)).pow_left e3)).mul_left
      ((cop_of_prime_ne hp23 hp29 (by decide)).pow_left e4)
  have hrc5 : ResCovers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4) 29 100 := by
    rcases h3d with ⟨q1, hq1⟩; rcases h13d with ⟨q2, hq2⟩
    rcases h17d with ⟨q3, hq3⟩; rcases h23d with ⟨q4, hq4⟩
    exact resCovers_mono_dvd (by positivity) ⟨q1 * q2 * q3 * q4, by rw [hq1, hq2, hq3, hq4]; ring⟩ rcC2_29
  have hcov5 : Covers (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5) 20 (29 ^ (e5 - 1) * U4) := by
    have hcov4' : Covers ((3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4) * 29 ^ 1) 20 U4 := by convert hcov4 using 1; ring
    have h := mul_lift_iter (by positivity) hp29 hcop5 hrc5 (by omega) hcov4' (e5 - 1)
    have h1e : 1 + (e5 - 1) = e5 := by omega
    rw [h1e] at h; exact h
  have hU5 : 3277591 ≤ 29 ^ (e5 - 1) * U4 := le_trans hU4 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hrat : 82 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5) ≤ 100 * (29 ^ (e5 - 1) * U4) := by
    have h3p : 3 ^ e1 = 27 * 3 ^ (e1 - 3) := by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
      _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num
    have h13p : 13 ^ e2 = 13 * 13 ^ (e2 - 1) := by calc 13 ^ e2 = 13 ^ (1 + (e2 - 1)) := by congr 1; omega
      _ = 13 * 13 ^ (e2 - 1) := by ring
    have h17p : 17 ^ e3 = 17 * 17 ^ (e3 - 1) := by calc 17 ^ e3 = 17 ^ (1 + (e3 - 1)) := by congr 1; omega
      _ = 17 * 17 ^ (e3 - 1) := by ring
    have h23p : 23 ^ e4 = 23 * 23 ^ (e4 - 1) := by calc 23 ^ e4 = 23 ^ (1 + (e4 - 1)) := by congr 1; omega
      _ = 23 * 23 ^ (e4 - 1) := by ring
    have h29p : 29 ^ e5 = 29 * 29 ^ (e5 - 1) := by calc 29 ^ e5 = 29 ^ (1 + (e5 - 1)) := by congr 1; omega
      _ = 29 * 29 ^ (e5 - 1) := by ring
    have hnum : 82 * 3979989 ≤ 100 * 3277591 := by decide
    calc 82 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5)
        = (82 * 3979989) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) * 29 ^ (e5 - 1)) := by
          rw [h3p, h13p, h17p, h23p, h29p]; ring
      _ ≤ (100 * 3277591) * (3 ^ (e1 - 3) * 13 ^ (e2 - 1) * 17 ^ (e3 - 1) * 23 ^ (e4 - 1) * 29 ^ (e5 - 1)) :=
          Nat.mul_le_mul_right _ hnum
      _ = 100 * (29 ^ (e5 - 1) * U4) := by dsimp [U4, U3, U2, U1]; ring
  exact ⟨hcov5, hU5, hrat⟩

private lemma p9_lift_cond_C2 {a8 SA8 p9 : ℕ}
    (ha8_lo : 187166942703 ≤ a8) (hSA8_ratio : 82 * a8 ≤ 100 * SA8) (ha8_p9sq : a8 * p9 * p9 < LIM) :
    20 * (p9 + 1) ≤ SA8 + 1 := by
  have hp9_le : p9 ≤ 1000000 := by
    by_contra! hgt
    have hbig : LIM ≤ a8 * p9 * p9 := by
      calc LIM ≤ 187166942703 * 1000000 * 1000000 := by decide
        _ ≤ a8 * p9 * p9 := by gcongr
    omega
  omega

private lemma p10_lift_cond_C2 {a9 SA9 p10 : ℕ}
    (ha9_lo : 8048178536229 ≤ a9) (hSA9_ratio : 82 * a9 ≤ 100 * SA9) (ha9_p10 : a9 * p10 < LIM) :
    20 * (p10 + 1) ≤ SA9 + 1 := by
  have h1 : 100 * a9 * (20 * (p10 + 1)) = 2000 * (a9 * p10) + 2000 * a9 := by ring
  have h2 : 82 * a9 * a9 ≤ 100 * a9 * SA9 := by
    calc 82 * a9 * a9 = a9 * (82 * a9) := by ring
      _ ≤ a9 * (100 * SA9) := Nat.mul_le_mul_left a9 hSA9_ratio
      _ = 100 * a9 * SA9 := by ring
  have hstep1 : 659950639970778 ≤ 82 * a9 := by omega
  have hstep2 : 2000 * LIM ≤ 659950639968778 * a9 := by
    calc 2000 * LIM ≤ 659950639968778 * 8048178536229 := by decide
      _ ≤ 659950639968778 * a9 := Nat.mul_le_mul_left _ ha9_lo
  have h3 : 2000 * LIM + 2000 * a9 ≤ 82 * a9 * a9 := by
    calc 2000 * LIM + 2000 * a9 ≤ 659950639968778 * a9 + 2000 * a9 := Nat.add_le_add_right hstep2 _
      _ = 659950639970778 * a9 := by ring
      _ ≤ (82 * a9) * a9 := Nat.mul_le_mul_right a9 hstep1
  have hmul_le : 100 * a9 * (20 * (p10 + 1)) ≤ 100 * a9 * SA9 := by
    calc 100 * a9 * (20 * (p10 + 1)) = 2000 * (a9 * p10) + 2000 * a9 := h1
      _ ≤ 2000 * LIM + 2000 * a9 := Nat.add_le_add_right (Nat.mul_le_mul_left 2000 (le_of_lt ha9_p10)) _
      _ ≤ 82 * a9 * a9 := h3
      _ ≤ 100 * a9 * SA9 := h2
  have hle := Nat.le_of_mul_le_mul_left hmul_le (by omega : 0 < 100 * a9)
  omega

private def c2_p6 : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67]
private def c2_p7 : List ℕ := [37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
private def c2_p8 : List ℕ :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
   149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
   367, 373, 379, 383, 389, 397, 401, 409]

private lemma chk_c2_p6 : checkPrimeList c2_p6 31 70 = true := by decide +kernel
private lemma chk_c2_p7 : checkPrimeList c2_p7 37 112 = true := by decide +kernel
private lemma chk_c2_p8 : checkPrimeList c2_p8 41 410 = true := by decide +kernel

private def checkC2_p8 (curM curS p7 : ℕ) : Bool :=
  c2_p8.all fun p8 =>
    if p8 < p7 + 2 then true
    else if curS * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * curM * (p8 - 1) * (p8 + 1) * (p8 + 3) then true
    else checkPrimePowDef p8 ((p8 + 2) * (p8 + 4)) curM curS (fun m8 s8 => checkP9Scan 20 m8 s8 550 (p8 + 2)) 8 p8 (p8 + 1)

private def checkC2_p7 (curM curS p6 : ℕ) : Bool :=
  c2_p7.all fun p7 =>
    if p7 < p6 + 2 then true
    else if curS * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤
        2 * curM * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) then true
    else checkPrimePowDef p7 ((p7 + 2) * (p7 + 4) * (p7 + 6)) curM curS (fun m7 s7 => checkC2_p8 m7 s7 p7) 8 p7 (p7 + 1)

private def checkC2_p6 (curM curS : ℕ) : Bool :=
  c2_p6.all fun p6 =>
    if curS * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
        2 * curM * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7) then true
    else checkPrimePowDef p6 ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) curM curS (fun m6 s6 => checkC2_p7 m6 s6 p6) 8 p6 (p6 + 1)

private def checkAll_C2 : Bool :=
  checkPrimePowDef 3 (13 * 17 * 23 * 29 * 31 * 37 * 41 * 43 * 47) 1 1 (fun m1 s1 =>
    checkPrimePowDef 13 (17 * 23 * 29 * 31 * 37 * 41 * 43 * 47) m1 s1 (fun m2 s2 =>
      checkPrimePowDef 17 (23 * 29 * 31 * 37 * 41 * 43 * 47) m2 s2 (fun m3 s3 =>
        checkPrimePowDef 23 (29 * 31 * 37 * 41 * 43 * 47) m3 s3 (fun m4 s4 =>
          checkPrimePowDef 29 (31 * 37 * 41 * 43 * 47) m4 s4 checkC2_p6 8 29 30)
        8 23 24)
      8 17 18)
    10 13 14)
  20 27 40

private lemma checkAll_C2_ok : checkAll_C2 = true := by decide +kernel

private lemma v3_C2 {e1 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_lo : 31 ≤ p6) (hp6_hi : p6 ≤ 70) (he6 : 1 ≤ e6)
    (hp7 : p7.Prime) (hp7_lo : 37 ≤ p7) (h67 : p6 + 2 ≤ p7) (hp7_hi : p7 ≤ 112) (he7 : 1 ≤ e7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (hp8_lo : 41 ≤ p8) (h78 : p7 + 2 ≤ p8) (hp8_hi : p8 ≤ 410) (he8 : 1 ≤ e8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (hp9_lo : 43 ≤ p9) (h89 : p8 + 2 ≤ p9) (he9 : 1 ≤ e9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (hp10_lo : 47 ≤ p10) (h910 : p9 + 2 ≤ p10) (he10 : 1 ≤ e10)
    (hM_def : powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 *
              powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 <
              2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9))
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hab : 2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) <
           powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 *
           powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
    (hnot9 : ¬ 9 ∣ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 *
                  powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) :
    20 ≤ powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 *
         powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10 -
         2 * (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
  have not9_of_dvd : ∀ a b, ¬ 9 ∣ a * b → a % 9 ≠ 0 := fun a b h hm =>
    h (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) b)
  have hpow_ge : ∀ (q e a : ℕ), 1 ≤ a → a ≤ q → 1 ≤ e → a ≤ q ^ e := fun q e a ha1 ha he =>
    le_trans ha (by simpa using Nat.pow_le_pow_right (by omega) he)
  have h13l := hpow_ge 13 e2 13 (by decide) (le_refl _) he2
  have h17l := hpow_ge 17 e3 17 (by decide) (le_refl _) he3
  have h23l := hpow_ge 23 e4 23 (by decide) (le_refl _) he4
  have h29l := hpow_ge 29 e5 29 (by decide) (le_refl _) he5
  have h6l := hpow_ge p6 e6 31 (by decide) hp6_lo he6
  have h7l := hpow_ge p7 e7 37 (by decide) hp7_lo he7
  have h8l := hpow_ge p8 e8 41 (by decide) hp8_lo he8
  have h9l := hpow_ge p9 e9 43 (by decide) hp9_lo he9
  have h10l := hpow_ge p10 e10 47 (by decide) hp10_lo he10
  have hd8 := def_of_mul_def (pow_le_powSum p9 e9) hM_def
  have hd7 := def_of_mul_def (pow_le_powSum p8 e8) hd8
  have hd6 := def_of_mul_def (pow_le_powSum p7 e7) hd7
  have hd5 := def_of_mul_def (pow_le_powSum p6 e6) hd6
  have hd4 := def_of_mul_def (pow_le_powSum 29 e5) hd5
  have hd3 := def_of_mul_def (pow_le_powSum 23 e4) hd4
  have hd2 := def_of_mul_def (pow_le_powSum 17 e3) hd3
  have hd1 := def_of_mul_def (pow_le_powSum 13 e2) hd2
  have h27 : (27 : ℕ) = 3 ^ 3 := by decide
  have h40 : (40 : ℕ) = powSum 3 3 := by decide
  have hs1 := checkPrimePowDef_sound (p := 3) (by decide) 20 3 (by rw [← h27, ← h40]; exact checkAll_C2_ok) e1 he1
    (by have : 13 * 17 * 23 * 29 * 31 * 37 * 41 * 43 * 47 ≤
          13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 1 * 3 ^ e1 * (13 * 17 * 23 * 29 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 ^ e1 * (13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by
              rw [one_mul]; exact Nat.mul_le_mul_left _ this
          _ = _ := by ring
          _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
      (by intro h; apply hnot9; convert h using 1; ring))
    (by simpa [one_mul] using hd1)
  simp only [one_mul] at hs1
  have hs2 := checkPrimePowDef_sound (p := 13) (by decide) 10 1 (by simpa [powSum] using hs1) e2 he2
    (by have : 17 * 23 * 29 * 31 * 37 * 41 * 43 * 47 ≤
          17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 ^ e1 * 13 ^ e2 * (17 * 23 * 29 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 ^ e1 * 13 ^ e2 * (17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
          _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 17 e3 * powSum 23 e4 * powSum 29 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
      (by intro h; apply hnot9; convert h using 1; ring))
    hd2
  have hs3 := checkPrimePowDef_sound (p := 17) (by decide) 8 1 (by simpa [powSum] using hs2) e3 he3
    (by have : 23 * 29 * 31 * 37 * 41 * 43 * 47 ≤
          23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (23 * 29 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * (23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
          _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 23 e4 * powSum 29 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
      (by intro h; apply hnot9; convert h using 1; ring))
    hd3
  have hs4 := checkPrimePowDef_sound (p := 23) (by decide) 8 1 (by simpa [powSum] using hs3) e4 he4
    (by have : 29 * 31 * 37 * 41 * 43 * 47 ≤
          29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
        calc 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * (29 * 31 * 37 * 41 * 43 * 47)
            ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * (29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
          _ < LIM := hn_lt)
    (not9_of_dvd _ (powSum 29 e5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
      (by intro h; apply hnot9; convert h using 1; ring))
    hd4
  set m5 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5
  set s5 := powSum 3 e1 * powSum 13 e2 * powSum 17 e3 * powSum 23 e4 * powSum 29 e5
  have hs5 : checkC2_p6 m5 s5 = true :=
    checkPrimePowDef_sound (p := 29) (by decide) 8 1 (by simpa [powSum] using hs4) e5 he5
      (by have : 31 * 37 * 41 * 43 * 47 ≤ p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m5 * (31 * 37 * 41 * 43 * 47) ≤ m5 * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m5]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s5]; ring))
      hd5
  have hp6_chk := List.all_eq_true.mp hs5 p6 (mem_of_checkPrimeList chk_c2_p6 hp6 hp6_lo hp6_hi)
  have hnc6 : ¬ s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤
      2 * m5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7) := by
    intro hle
    have r6 := powSum_ratio_le (e := e6) hp6 (by omega) (le_refl p6)
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega) h67
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega : 2 ≤ p6 + 4) (by omega)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p6 + 6) (by omega)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p6 + 8) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r6 r7) r8) r9) r10
    have hcontra : (s5 * powSum p6 e6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
        ((p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) ≤
        (2 * (m5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) *
        ((p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) := by
      calc _ = s5 * ((((powSum p6 e6 * (p6 - 1)) * (powSum p7 e7 * ((p6 + 2) - 1))) *
            (powSum p8 e8 * ((p6 + 4) - 1))) * (powSum p9 e9 * ((p6 + 6) - 1)) *
            (powSum p10 e10 * ((p6 + 8) - 1))) := by simp; ring
        _ ≤ s5 * ((((p6 ^ e6 * p6) * (p7 ^ e7 * (p6 + 2))) * (p8 ^ e8 * (p6 + 4))) *
            (p9 ^ e9 * (p6 + 6)) * (p10 ^ e10 * (p6 + 8))) := Nat.mul_le_mul_left s5 hc
        _ = (s5 * p6 * (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8)) *
            (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m5 * (p6 - 1) * (p6 + 1) * (p6 + 3) * (p6 + 5) * (p6 + 7)) *
            (p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega))
    omega
  rw [if_neg hnc6] at hp6_chk
  set m6 := m5 * p6 ^ e6
  set s6 := s5 * powSum p6 e6
  have hs6 : checkC2_p7 m6 s6 p6 = true :=
    checkPrimePowDef_sound hp6.pos 8 1 (by simpa [powSum] using hp6_chk) e6 he6
      (by have h7p := hpow_ge p7 e7 (p6 + 2) (by omega) h67 he7
          have h8p := hpow_ge p8 e8 (p6 + 4) (by omega) (by omega) he8
          have h9p := hpow_ge p9 e9 (p6 + 6) (by omega) (by omega) he9
          have h10p := hpow_ge p10 e10 (p6 + 8) (by omega) (by omega) he10
          have : (p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8) ≤ p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m6 * ((p6 + 2) * (p6 + 4) * (p6 + 6) * (p6 + 8))
              ≤ m6 * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m6, m5]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s6, s5]; ring))
      hd6
  have hp7_chk := List.all_eq_true.mp hs6 p7 (mem_of_checkPrimeList chk_c2_p7 hp7 hp7_lo hp7_hi)
  rw [if_neg (by omega : ¬ p7 < p6 + 2)] at hp7_chk
  have hnc7 : ¬ s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6) ≤
      2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5) := by
    intro hle
    have r7 := powSum_ratio_le (e := e7) hp7 (by omega) (le_refl p7)
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega) h78
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega : 2 ≤ p7 + 4) (by omega)
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p7 + 6) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r7 r8) r9) r10
    have hcontra : (s6 * powSum p7 e7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) *
        ((p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) ≤
        (2 * (m6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) := by
      calc _ = s6 * (((powSum p7 e7 * (p7 - 1)) * (powSum p8 e8 * ((p7 + 2) - 1))) *
            (powSum p9 e9 * ((p7 + 4) - 1)) * (powSum p10 e10 * ((p7 + 6) - 1))) := by simp; ring
        _ ≤ s6 * (((p7 ^ e7 * p7) * (p8 ^ e8 * (p7 + 2))) * (p9 ^ e9 * (p7 + 4)) * (p10 ^ e10 * (p7 + 6))) :=
            Nat.mul_le_mul_left s6 hc
        _ = (s6 * p7 * (p7 + 2) * (p7 + 4) * (p7 + 6)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m6 * (p7 - 1) * (p7 + 1) * (p7 + 3) * (p7 + 5)) * (p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10) :=
            Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
    omega
  rw [if_neg hnc7] at hp7_chk
  set m7 := m6 * p7 ^ e7
  set s7 := s6 * powSum p7 e7
  have hs7 : checkC2_p8 m7 s7 p7 = true :=
    checkPrimePowDef_sound hp7.pos 8 1 (by simpa [powSum] using hp7_chk) e7 he7
      (by have h8p := hpow_ge p8 e8 (p7 + 2) (by omega) h78 he8
          have h9p := hpow_ge p9 e9 (p7 + 4) (by omega) (by omega) he9
          have h10p := hpow_ge p10 e10 (p7 + 6) (by omega) (by omega) he10
          have : (p7 + 2) * (p7 + 4) * (p7 + 6) ≤ p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by gcongr
          calc m7 * ((p7 + 2) * (p7 + 4) * (p7 + 6)) ≤ m7 * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m7, m6, m5]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p8 e8 * powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s7, s6, s5]; ring))
      hd7
  have hp8_chk := List.all_eq_true.mp hs7 p8 (mem_of_checkPrimeList chk_c2_p8 hp8 hp8_lo hp8_hi)
  rw [if_neg (by omega : ¬ p8 < p7 + 2)] at hp8_chk
  have hnc8 : ¬ s7 * p8 * (p8 + 2) * (p8 + 4) ≤ 2 * m7 * (p8 - 1) * (p8 + 1) * (p8 + 3) := by
    intro hle
    have r8 := powSum_ratio_le (e := e8) hp8 (by omega) (le_refl p8)
    have r9 := powSum_ratio_le (e := e9) hp9 (by omega) h89
    have r10 := powSum_ratio_le (e := e10) hp10 (by omega : 2 ≤ p8 + 4) (by omega)
    have hc := Nat.mul_le_mul (Nat.mul_le_mul r8 r9) r10
    have hcontra : (s7 * powSum p8 e8 * powSum p9 e9 * powSum p10 e10) * ((p8 - 1) * (p8 + 1) * (p8 + 3)) ≤
        (2 * (m7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10)) * ((p8 - 1) * (p8 + 1) * (p8 + 3)) := by
      calc _ = s7 * (((powSum p8 e8 * (p8 - 1)) * (powSum p9 e9 * ((p8 + 2) - 1))) * (powSum p10 e10 * ((p8 + 4) - 1))) := by simp; ring
        _ ≤ s7 * (((p8 ^ e8 * p8) * (p9 ^ e9 * (p8 + 2))) * (p10 ^ e10 * (p8 + 4))) := Nat.mul_le_mul_left s7 hc
        _ = (s7 * p8 * (p8 + 2) * (p8 + 4)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := by ring
        _ ≤ (2 * m7 * (p8 - 1) * (p8 + 1) * (p8 + 3)) * (p8 ^ e8 * p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_right _ hle
        _ = _ := by ring
    have := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    omega
  rw [if_neg hnc8] at hp8_chk
  set m8 := m7 * p8 ^ e8
  set s8 := s7 * powSum p8 e8
  have hs8 : checkP9Scan 20 m8 s8 550 (p8 + 2) = true :=
    checkPrimePowDef_sound hp8.pos 8 1 (by simpa [powSum] using hp8_chk) e8 he8
      (by have h9p := hpow_ge p9 e9 (p8 + 2) (by omega) h89 he9
          have h10p := hpow_ge p10 e10 (p8 + 4) (by omega) (by omega) he10
          have : (p8 + 2) * (p8 + 4) ≤ p9 ^ e9 * p10 ^ e10 := Nat.mul_le_mul h9p h10p
          calc m8 * ((p8 + 2) * (p8 + 4)) ≤ m8 * (p9 ^ e9 * p10 ^ e10) := Nat.mul_le_mul_left _ this
            _ = _ := by dsimp [m8, m7, m6, m5]; ring
            _ < LIM := hn_lt)
      (not9_of_dvd _ (powSum p9 e9 * powSum p10 e10)
        (by intro h; apply hnot9; convert h using 1; dsimp [s8, s7, s6, s5]; ring))
      hd8
  have hp82_odd : Odd (p8 + 2) := by rcases hp8_odd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩
  exact checkP9Scan_sound 550 (p8 + 2) hp82_odd (by omega) hs8 p9 e9 p10 e10
    hp9 hp9_odd h89 he9 hp10 hp10_odd h910 he10 hM_def (not9_of_dvd _ (powSum p10 e10) hnot9) hn_lt hab

private lemma solve_C2 {e1 e2 e3 e4 e5 p6 e6 p7 e7 p8 e8 p9 e9 p10 e10 : ℕ}
    (he1 : 3 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp6 : p6.Prime) (hp6_odd : Odd p6) (he6 : 1 ≤ e6) (hp6_lo : 31 ≤ p6)
    (hp7 : p7.Prime) (hp7_odd : Odd p7) (he7 : 1 ≤ e7) (h67_2 : p6 + 2 ≤ p7)
    (hp8 : p8.Prime) (hp8_odd : Odd p8) (he8 : 1 ≤ e8) (h78_2 : p7 + 2 ≤ p8)
    (hp9 : p9.Prime) (hp9_odd : Odd p9) (he9 : 1 ≤ e9) (h89_2 : p8 + 2 ≤ p9)
    (hp10 : p10.Prime) (hp10_odd : Odd p10) (he10 : 1 ≤ e10) (h910_2 : p9 + 2 ≤ p10)
    (hn_lt : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 < LIM)
    (hweird : (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).Weird)
    (hdef : ∀ d ∈ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10).properDivisors, d.Deficient) :
    False := by
  have hp7_lo : 37 ≤ p7 := by
    have h33 : p7 ≠ 33 := fun h => by subst h; norm_num at hp7
    have h35 : p7 ≠ 35 := fun h => by subst h; norm_num at hp7
    rcases hp7_odd with ⟨k, hk⟩; omega
  have hp8_lo : 41 ≤ p8 := by
    have h39 : p8 ≠ 39 := fun h => by subst h; norm_num at hp8
    rcases hp8_odd with ⟨k, hk⟩; omega
  have hp9_lo : 43 ≤ p9 := by omega
  have hp10_lo : 47 ≤ p10 := by
    have h45 : p10 ≠ 45 := fun h => by subst h; norm_num at hp10
    rcases hp10_odd with ⟨k, hk⟩; omega
  set n := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10
  rcases hweird with ⟨hab_n, hnot_pp⟩
  have ⟨hsig_M, hsig_n⟩ := sigma_ten_primes (p1 := 3) (p2 := 13) (p3 := 17) (p4 := 23) (p5 := 29)
    (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6) (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
    (by decide) (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hab_s : 2 * n < sigma 1 n := abundant_sigma hab_n
  rw [hsig_n] at hab_s
  have hp6_hi : p6 ≤ 70 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) (le_refl 29) (by decide) (by omega : 71 ≤ p6) (by decide) (by omega : 73 ≤ p7)
      (by decide) (by omega : 75 ≤ p8) (by decide) (by omega : 77 ≤ p9) (by decide) (by omega : 79 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp7_hi : p7 ≤ 112 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) (le_refl 29) (by decide) hp6_lo (by decide) (by omega : 113 ≤ p7)
      (by decide) (by omega : 115 ≤ p8) (by decide) (by omega : 117 ≤ p9) (by decide) (by omega : 119 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hp8_hi : p8 ≤ 410 := by
    by_contra! hgt
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) (le_refl 29) (by decide) hp6_lo (by decide) hp7_lo
      (by decide) (by omega : 411 ≤ p8) (by decide) (by omega : 413 ≤ p9) (by decide) (by omega : 415 ≤ p10)
    exact contra_of_ratio hab_s hle (by decide) (by decide)
  have hn_pos : 0 < n := by
    dsimp [n]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e1) (pow_pos (by decide) e2)) (pow_pos (by decide) e3))
      (pow_pos (by decide) e4)) (pow_pos (by decide) e5)) (pow_pos hp6.pos e6))
      (pow_pos hp7.pos e7)) (pow_pos hp8.pos e8)) (pow_pos hp9.pos e9)) (pow_pos hp10.pos e10)
  have h10 : 10 * sigma 1 n < 22 * n := by
    rw [hsig_n]
    have hle := ten_ratio_le (e1 := e1) (e2 := e2) (e3 := e3) (e4 := e4) (e5 := e5) (e6 := e6)
      (e7 := e7) (e8 := e8) (e9 := e9) (e10 := e10)
      (by decide) (by decide) (by decide) (by decide) (by decide) hp6 hp7 hp8 hp9 hp10
      (by decide) (le_refl 3) (by decide) (le_refl 13) (by decide) (le_refl 17) (by decide) (le_refl 23)
      (by decide) (le_refl 29) (by decide) hp6_lo (by decide) hp7_lo (by decide) hp8_lo
      (by decide) hp9_lo (by decide) hp10_lo
    exact bound10_of_ratio hn_pos hle (by decide)
  set E := sigma 1 n - 2 * n
  have hE_lt_n : E < n := by dsimp [E]; omega
  have hE_5 : 5 * E < n := by dsimp [E]; omega
  have hpp : n.Pseudoperfect := by
    by_cases hE_big : 20 ≤ E
    · set a5 := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5
      set SA5 := 29 ^ (e5 - 1) * (23 ^ (e4 - 1) * (17 ^ (e3 - 1) * (13 ^ (e2 - 1) * (3 ^ (e1 - 3) * 3277591))))
      have ⟨hcov5, hSA5_ge, hSA5_rat⟩ := lift_baseC2 he1 he2 he3 he4 he5
      have ha5_ne : a5 ≠ 0 := by dsimp [a5]; positivity
      have hcop_a5 : ∀ p : ℕ, p.Prime → 30 < p → a5.Coprime p := fun p hp h30 =>
        ((((cop_of_prime_ne (by decide) hp (by omega)).pow_left e1).mul_left
          ((cop_of_prime_ne (by decide) hp (by omega)).pow_left e2)).mul_left
          ((cop_of_prime_ne (by decide) hp (by omega)).pow_left e3)).mul_left
          ((cop_of_prime_ne (by decide) hp (by omega)).pow_left e4) |>.mul_left
          ((cop_of_prime_ne (by decide) hp (by omega)).pow_left e5)
      have hcov6 := lift_prime_pow ha5_ne hp6 (hcop_a5 p6 hp6 (by omega)) (by decide) (by omega) (by omega) hcov5 e6
      set a6 := a5 * p6 ^ e6; set SA6 := SA5 * powSum p6 e6
      have hSA6_ge : 3277591 ≤ SA6 := le_trans hSA5_ge (Nat.le_mul_of_pos_right _ (powSum_pos p6 e6))
      have ha6_ne : a6 ≠ 0 := Nat.mul_ne_zero ha5_ne (pow_ne_zero e6 hp6.ne_zero)
      have hcop7 : a6.Coprime p7 := (hcop_a5 p7 hp7 (by omega)).mul_left ((cop_of_prime_ne hp6 hp7 (by omega)).pow_left e6)
      have hcov7 := lift_prime_pow ha6_ne hp7 hcop7 (by decide) (by omega) (by omega) hcov6 e7
      set a7 := a6 * p7 ^ e7; set SA7 := SA6 * powSum p7 e7
      have hSA7_ge : 3277591 ≤ SA7 := le_trans hSA6_ge (Nat.le_mul_of_pos_right _ (powSum_pos p7 e7))
      have ha7_ne : a7 ≠ 0 := Nat.mul_ne_zero ha6_ne (pow_ne_zero e7 hp7.ne_zero)
      have hcop8 : a7.Coprime p8 := ((hcop_a5 p8 hp8 (by omega)).mul_left
        ((cop_of_prime_ne hp6 hp8 (by omega)).pow_left e6)).mul_left ((cop_of_prime_ne hp7 hp8 (by omega)).pow_left e7)
      have hcov8 := lift_prime_pow ha7_ne hp8 hcop8 (by decide) (by omega) (by omega) hcov7 e8
      set a8 := a7 * p8 ^ e8; set SA8 := SA7 * powSum p8 e8
      have ha8_ne : a8 ≠ 0 := Nat.mul_ne_zero ha7_ne (pow_ne_zero e8 hp8.ne_zero)
      have hcop9 : a8.Coprime p9 := (((hcop_a5 p9 hp9 (by omega)).mul_left
        ((cop_of_prime_ne hp6 hp9 (by omega)).pow_left e6)).mul_left
        ((cop_of_prime_ne hp7 hp9 (by omega)).pow_left e7)).mul_left ((cop_of_prime_ne hp8 hp9 (by omega)).pow_left e8)
      have hSA8_rat : 82 * a8 ≤ 100 * SA8 := by
        calc 82 * a8 = (82 * a5) * (p6 ^ e6 * p7 ^ e7 * p8 ^ e8) := by dsimp [a8, a7, a6]; ring
          _ ≤ (100 * SA5) * (powSum p6 e6 * powSum p7 e7 * powSum p8 e8) :=
              Nat.mul_le_mul hSA5_rat (Nat.mul_le_mul (Nat.mul_le_mul
                (pow_le_powSum p6 e6) (pow_le_powSum p7 e7)) (pow_le_powSum p8 e8))
          _ = 100 * SA8 := by dsimp [SA8, SA7, SA6]; ring
      have ha8_lo : 187166942703 ≤ a8 := by
        have h3l : 27 ≤ 3 ^ e1 := by calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ e1 := Nat.pow_le_pow_right (by decide) he1
        have h13l : 13 ≤ 13 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he2
        have h17l : 17 ≤ 17 ^ e3 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) he3
        have h23l : 23 ≤ 23 ^ e4 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he4
        have h29l : 29 ≤ 29 ^ e5 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he5
        have h6l : 31 ≤ p6 ^ e6 := le_trans hp6_lo (by simpa using Nat.pow_le_pow_right hp6.pos he6)
        have h7l : 37 ≤ p7 ^ e7 := le_trans hp7_lo (by simpa using Nat.pow_le_pow_right hp7.pos he7)
        have h8l : 41 ≤ p8 ^ e8 := le_trans hp8_lo (by simpa using Nat.pow_le_pow_right hp8.pos he8)
        calc 187166942703 = 27 * 13 * 17 * 23 * 29 * 31 * 37 * 41 := by decide
          _ ≤ 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by gcongr
          _ = a8 := by dsimp [a8, a7, a6, a5]
      have ha8_p9sq : a8 * p9 * p9 < LIM := by
        have hp9l : p9 ≤ p9 ^ e9 := by simpa using Nat.pow_le_pow_right hp9.pos he9
        have hp10l : p9 ≤ p10 ^ e10 := le_trans (by omega : p9 ≤ p10) (by simpa using Nat.pow_le_pow_right hp10.pos he10)
        calc a8 * p9 * p9 ≤ a8 * p9 ^ e9 * p10 ^ e10 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left a8 hp9l) hp10l
          _ = n := by dsimp [n, a8, a7, a6, a5]
          _ < LIM := hn_lt
      have h9cond : 20 * (p9 + 1) ≤ SA8 + 1 := p9_lift_cond_C2 ha8_lo hSA8_rat ha8_p9sq
      have hcov9 := lift_prime_pow ha8_ne hp9 hcop9 (by decide) (by omega) h9cond hcov8 e9
      set a9 := a8 * p9 ^ e9; set SA9 := SA8 * powSum p9 e9
      have ha9_ne : a9 ≠ 0 := Nat.mul_ne_zero ha8_ne (pow_ne_zero e9 hp9.ne_zero)
      have hcop10 : a9.Coprime p10 := ((((hcop_a5 p10 hp10 (by omega)).mul_left
        ((cop_of_prime_ne hp6 hp10 (by omega)).pow_left e6)).mul_left
        ((cop_of_prime_ne hp7 hp10 (by omega)).pow_left e7)).mul_left
        ((cop_of_prime_ne hp8 hp10 (by omega)).pow_left e8)).mul_left ((cop_of_prime_ne hp9 hp10 (by omega)).pow_left e9)
      have hSA9_rat : 82 * a9 ≤ 100 * SA9 := by
        calc 82 * a9 = (82 * a8) * p9 ^ e9 := by dsimp [a9]; ring
          _ ≤ (100 * SA8) * powSum p9 e9 := Nat.mul_le_mul hSA8_rat (pow_le_powSum p9 e9)
          _ = 100 * SA9 := by dsimp [SA9]; ring
      have ha9_lo : 8048178536229 ≤ a9 := by
        have h9l : 43 ≤ p9 ^ e9 := le_trans hp9_lo (by simpa using Nat.pow_le_pow_right hp9.pos he9)
        calc 8048178536229 = 187166942703 * 43 := by decide
          _ ≤ a8 * p9 ^ e9 := Nat.mul_le_mul ha8_lo h9l
      have ha9_p10 : a9 * p10 < LIM := by
        have hp10l : p10 ≤ p10 ^ e10 := by simpa using Nat.pow_le_pow_right hp10.pos he10
        calc a9 * p10 ≤ a9 * p10 ^ e10 := Nat.mul_le_mul_left a9 hp10l
          _ = n := by dsimp [n, a9, a8, a7, a6, a5]
          _ < LIM := hn_lt
      have h10cond : 20 * (p10 + 1) ≤ SA9 + 1 := p10_lift_cond_C2 ha9_lo hSA9_rat ha9_p10
      have hcov10 : Covers n 20 (SA9 * powSum p10 e10) :=
        lift_prime_pow ha9_ne hp10 hcop10 (by decide) (by omega) h10cond hcov9 e10
      have hSA10_rat : 82 * n ≤ 100 * (SA9 * powSum p10 e10) := by
        calc 82 * n = (82 * a9) * p10 ^ e10 := by dsimp [n, a9, a8, a7, a6, a5]; ring
          _ ≤ (100 * SA9) * powSum p10 e10 := Nat.mul_le_mul hSA9_rat (pow_le_powSum p10 e10)
          _ = 100 * (SA9 * powSum p10 e10) := by ring
      have hE_le : E ≤ SA9 * powSum p10 e10 := by omega
      rcases hcov10 E hE_big hE_le with ⟨T, hT, hTs⟩
      exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T hT hTs
    · have hE_lt : E < 20 := Nat.lt_of_not_ge hE_big
      have h4_sig : 4 ∣ sigma 1 n := by
        rw [hsig_n]
        have hlt9 : 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 < LIM := by
          have hp10l : 1 ≤ p10 ^ e10 := Nat.one_le_pow _ _ hp10.pos
          calc _ = (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * 1 := by ring
            _ ≤ (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9) * p10 ^ e10 :=
                Nat.mul_le_mul_left _ hp10l
            _ < LIM := hn_lt
        exact dvd_mul_of_dvd_left
          (four_dvd_sigma (by omega) he2 he3 (by decide) (le_refl 23) he4 (by decide) (le_refl 29) he5
            hp6_odd (by omega) he6 hp7_odd (by omega) he7 hp8_odd (by omega) he8 hp9_odd (by omega) he9 hlt9) _
      have hn_odd : Odd n := by
        have h1 : Odd (3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5) :=
          ((((by decide : Odd 3).pow.mul (by decide : Odd 13).pow).mul (by decide : Odd 17).pow).mul
            (by decide : Odd 23).pow).mul (by decide : Odd 29).pow
        exact ((((h1.mul hp6_odd.pow).mul hp7_odd.pow).mul hp8_odd.pow).mul hp9_odd.pow).mul hp10_odd.pow
      have hE_mod4 : E % 4 = 2 := by
        have hab_n2 : 2 * n < sigma 1 n := abundant_sigma hab_n
        rcases hn_odd with ⟨k, hk⟩; rcases h4_sig with ⟨q, hq⟩; dsimp [E]; omega
      by_cases h26 : E = 2 ∨ E = 6
      · have h9_n : 9 ∣ n := by
          have h3_9 : 9 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 2), by calc 3 ^ e1 = 3 ^ (2 + (e1 - 2)) := by congr 1; omega
            _ = 9 * 3 ^ (e1 - 2) := by rw [pow_add]; norm_num⟩
          rcases h3_9 with ⟨q, hq⟩
          exact ⟨q * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by
            dsimp [n]; rw [hq]; ring⟩
        have hnot9 : ¬ 9 ∣ sigma 1 n := fun h9s => by
          rcases Nat.dvd_sub h9s (dvd_mul_of_dvd_right h9_n 2) with ⟨k, hk⟩
          rcases h26 with h2 | h6 <;> omega
        set M := 3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9
        have hM_ne : M ≠ 0 := by
          dsimp [M]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity)
            (pow_ne_zero e6 hp6.ne_zero)) (pow_ne_zero e7 hp7.ne_zero)) (pow_ne_zero e8 hp8.ne_zero)) (pow_ne_zero e9 hp9.ne_zero)
        have hM_pd : M ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          refine ⟨⟨p10 ^ e10, by dsimp [n, M]⟩, lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hM_ne) ?_⟩
          exact lt_of_lt_of_le (by decide : 1 < 47) (le_trans hp10_lo (by simpa using Nat.pow_le_pow_right hp10.pos he10))
        have hM_def_s := deficient_sigma hM_ne (hdef M hM_pd)
        rw [hsig_M] at hM_def_s; rw [hsig_n] at hnot9
        have hge20 := v3_C2 he1 he2 he3 he4 he5 hp6 hp6_lo hp6_hi he6 hp7 hp7_lo h67_2 hp7_hi he7
          hp8 hp8_odd hp8_lo h78_2 hp8_hi he8 hp9 hp9_odd hp9_lo h89_2 he9 hp10 hp10_odd hp10_lo h910_2 he10
          hM_def_s hn_lt hab_s hnot9
        have : 20 ≤ E := by dsimp [E]; rw [hsig_n]; exact hge20
        omega
      · push Not at h26
        have hM_dvd : 3979989 ∣ n := by
          have h3d : 27 ∣ 3 ^ e1 := ⟨3 ^ (e1 - 3), by calc 3 ^ e1 = 3 ^ (3 + (e1 - 3)) := by congr 1; omega
            _ = 27 * 3 ^ (e1 - 3) := by rw [pow_add]; norm_num⟩
          rcases h3d with ⟨q1, hq1⟩; rcases dvd_pow_self 13 (by omega : e2 ≠ 0) with ⟨q2, hq2⟩
          rcases dvd_pow_self 17 (by omega : e3 ≠ 0) with ⟨q3, hq3⟩
          rcases dvd_pow_self 23 (by omega : e4 ≠ 0) with ⟨q4, hq4⟩
          rcases dvd_pow_self 29 (by omega : e5 ≠ 0) with ⟨q5, hq5⟩
          exact ⟨q1 * q2 * q3 * q4 * q5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10, by
            dsimp [n]; rw [hq1, hq2, hq3, hq4, hq5]; ring⟩
        rcases small_MC2 hE_lt hE_mod4 h26.1 h26.2 with ⟨T, hT, hTs⟩
        exact pseudoperfect_of_divisor_sum hab_n hE_lt_n T
          (hT.trans (Nat.divisors_subset_of_dvd (Nat.ne_of_gt hn_pos) hM_dvd)) hTs
  exact hnot_pp hpp

/- ### Part 7: Unpack both closes hypotheses -/

private theorem main_solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  refine ⟨?_, ?_⟩
  · intro xs ys ⟨hfor, hfold, hlen⟩ _ n hn_lt hweird hdef
    dsimp only [n] at hn_lt hweird hdef
    have hxl : xs.length = 3 := hfor.length_eq.symm
    rcases xs with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | _⟩⟩⟩ <;> simp at hxl
    cases hfor with
    | cons hx1 hfor =>
      cases hfor with
      | cons hx2 hfor =>
        cases hfor with
        | cons hx3 hfor =>
          cases hfor with
          | nil =>
            rcases ys with _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | ⟨⟨p9, e9⟩, _ | ⟨⟨p10, e10⟩, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
              simp at hlen
            rcases hx1 with ⟨_, hp1_eq, he1, _⟩
            rcases hx2 with ⟨_, hp2_eq, he2, _⟩
            rcases hx3 with ⟨_, hp3_eq, he3, _⟩
            dsimp only at hp1_eq hp2_eq hp3_eq he1 he2 he3
            subst hp1_eq; subst hp2_eq; subst hp3_eq
            simp only [List.foldr_cons, List.foldr_nil] at hfold
            rcases hfold with ⟨hp4_25, _, hp4, hp4_odd, he4, h45_2, _, hp5, hp5_odd, he5,
              h56_2, _, hp6, hp6_odd, he6, h67_2, _, hp7, hp7_odd, he7, h78_2, _, hp8, hp8_odd, he8,
              h89_2, _, hp9, hp9_odd, he9, h910_2, _, hp10, hp10_odd, he10, _⟩
            simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil] at hn_lt hweird hdef
            have hprod :
                3 ^ e1 * (13 ^ e2 * (17 ^ e3 * (p4 ^ e4 * (p5 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * (p9 ^ e9 * (p10 ^ e10 * 1))))))))) =
                3 ^ e1 * 13 ^ e2 * 17 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
            rw [hprod] at hn_lt hweird hdef
            exact solve_C1 he1 he2 he3 hp4 hp4_odd he4 hp4_25 hp5 hp5_odd he5 h45_2 hp6 hp6_odd he6 h56_2
              hp7 hp7_odd he7 h67_2 hp8 hp8_odd he8 h78_2 hp9 hp9_odd he9 h89_2 hp10 hp10_odd he10 h910_2 hn_lt hweird hdef
  · intro xs ys ⟨hfor, hfold, hlen⟩ _ n hn_lt hweird hdef
    dsimp only [n] at hn_lt hweird hdef
    have hxl : xs.length = 5 := hfor.length_eq.symm
    rcases xs with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hxl
    cases hfor with
    | cons hx1 hfor =>
      cases hfor with
      | cons hx2 hfor =>
        cases hfor with
        | cons hx3 hfor =>
          cases hfor with
          | cons hx4 hfor =>
            cases hfor with
            | cons hx5 hfor =>
              cases hfor with
              | nil =>
                rcases ys with _ | ⟨⟨p6, e6⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p8, e8⟩, _ | ⟨⟨p9, e9⟩, _ | ⟨⟨p10, e10⟩, _ | _⟩⟩⟩⟩⟩ <;>
                  simp at hlen
                rcases hx1 with ⟨_, hp1_eq, he1, _⟩
                rcases hx2 with ⟨_, hp2_eq, he2, _⟩
                rcases hx3 with ⟨_, hp3_eq, he3, _⟩
                rcases hx4 with ⟨_, hp4_eq, he4, _⟩
                rcases hx5 with ⟨_, hp5_eq, he5, _⟩
                dsimp only at hp1_eq hp2_eq hp3_eq hp4_eq hp5_eq he1 he2 he3 he4 he5
                subst hp1_eq; subst hp2_eq; subst hp3_eq; subst hp4_eq; subst hp5_eq
                simp only [List.foldr_cons, List.foldr_nil] at hfold
                rcases hfold with ⟨hp6_lo, _, hp6, hp6_odd, he6, h67_2, _, hp7, hp7_odd, he7,
                  h78_2, _, hp8, hp8_odd, he8, h89_2, _, hp9, hp9_odd, he9, h910_2, _, hp10, hp10_odd, he10, _⟩
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil] at hn_lt hweird hdef
                have hprod :
                    3 ^ e1 * (13 ^ e2 * (17 ^ e3 * (23 ^ e4 * (29 ^ e5 * (p6 ^ e6 * (p7 ^ e7 * (p8 ^ e8 * (p9 ^ e9 * (p10 ^ e10 * 1))))))))) =
                    3 ^ e1 * 13 ^ e2 * 17 ^ e3 * 23 ^ e4 * 29 ^ e5 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * p9 ^ e9 * p10 ^ e10 := by ring
                rw [hprod] at hn_lt hweird hdef
                exact solve_C2 he1 he2 he3 he4 he5 hp6 hp6_odd he6 hp6_lo hp7 hp7_odd he7 h67_2
                  hp8 hp8_odd he8 h78_2 hp9 hp9_odd he9 h89_2 hp10 hp10_odd he10 h910_2 hn_lt hweird hdef

end OMA.Erdos470_H3_10p

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA.Erdos470_H3_10p.main_solution
