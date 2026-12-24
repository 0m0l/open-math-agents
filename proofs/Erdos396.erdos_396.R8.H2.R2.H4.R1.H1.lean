import OMAReductions.R_Erdos396_erdos_396_R8_H2_R2_H4_R1

/-! Small-prime carry failures on logarithmic prime bands.

Adapted from main, Apache-2.0:
   reductions/Erdos396.erdos_396.R2.H2.R4.H2.R3.lean and
   proofs/Erdos396.erdos_396.R2.H2.R4.H2.R3.H1.lean. -/

open Finset
open scoped Classical

private lemma digitCount (p k : ℕ) (hp : 0 < p) (d : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x < p ^ (d + 1) ∧ x % p ≤ k ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (x % p ^ j) < p ^ j) :
    S.card ≤ (k + 1) * (p / 2 + 1) ^ d := by
  classical
  induction d generalizing S with
  | zero =>
    simp only [pow_zero, mul_one]
    apply (card_le_card (t := range (k + 1)) ?_).trans_eq (card_range _)
    intro x hx
    obtain ⟨hlt, hlo, _⟩ := hs x hx
    simp only [zero_add, pow_one] at hlt
    rw [Nat.mod_eq_of_lt hlt] at hlo
    exact mem_range.mpr (by omega)
  | succ d ih =>
    let q := p ^ (d + 1)
    have hq : 0 < q := pow_pos hp _
    let R := S.image fun x => x % q
    have hnest (x j : ℕ) (hj : j ≤ d + 1) :
        x % q % p ^ j = x % p ^ j :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)
    have hR := ih R (by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
      · have h := hnest x 1 (by omega)
        simp only [pow_one] at h
        rw [h]
        exact (hs x hx).2.1
      · intro j hj hj'
        rw [hnest x j hj']
        exact (hs x hx).2.2 j hj (by omega))
    have hc := card_le_card_of_injOn (s := S) (t := R ×ˢ range (p / 2 + 1))
      (fun x => (x % q, x / q)) (by
        intro x hx
        refine mem_product.mpr ⟨mem_image_of_mem _ hx, mem_range.mpr ?_⟩
        obtain ⟨hlt, _, hall⟩ := hs x hx
        have h := hall _ (by omega) le_rfl
        rw [Nat.mod_eq_of_lt hlt, pow_succ p (d + 1)] at h
        change 2 * x < q * p at h
        have hle := Nat.div_mul_le_self x q
        by_contra! hn
        have hh : p ≤ 2 * (x / q) := by omega
        nlinarith [Nat.mul_le_mul_left q hh]) (by
          intro x hx y hy he
          have ha := congrArg Prod.fst he
          have hb := congrArg Prod.snd he
          dsimp at ha hb
          simpa [ha, hb] using (Nat.div_add_mod x q).symm.trans (by
            rw [ha, hb, Nat.div_add_mod]))
    rw [card_product, card_range] at hc
    rw [pow_succ, ← mul_assoc]
    exact hc.trans (Nat.mul_le_mul_right _ hR)

private lemma localEstimate :
  ∀ k M T p d : ℕ, 0 < M → p.Prime → 2 < p → p.Coprime M →
    p ^ (d + 1) ≤ T →
    let F := (range T).filter fun t =>
      let n := M * (t + 1) - 1
      n % p ≤ k ∧ ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (n % p ^ j) < p ^ j
    (F.card : ℚ) ≤ 2 * (k + 1) * T * (2 / 3 : ℚ) ^ d / p := by
  classical
  intro k M T p d hM hp hpk hcop hT F
  let q := p ^ (d + 1)
  let n := fun t : ℕ => M * (t + 1) - 1
  let R := F.image fun t => n t % q
  have hq : 0 < q := pow_pos hp.pos _
  have hc := digitCount p k hp.pos d R (by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨_, hlo, hall⟩ := mem_filter.mp ht
    refine ⟨Nat.mod_lt _ hq, ?_, ?_⟩
    · rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : d + 1 ≠ 0))]
    · intro j hj hj'
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj')]
      exact hall j hj hj')
  have hcount := card_le_card_of_injOn (s := F) (t := range (T / q + 1) ×ˢ R)
    (fun t => (t / q, n t % q)) (by
      intro t ht
      have hlt := mem_range.mp (mem_filter.mp ht).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hlt.le)), mem_image_of_mem _ ht⟩) (by
      intro x hx y hy he
      have ha := congrArg Prod.fst he
      have hb : n x ≡ n y [MOD q] := congrArg Prod.snd he
      have addBack (t : ℕ) : n t + 1 = M * (t + 1) := by
        exact Nat.sub_add_cancel (Nat.mul_pos hM (Nat.succ_pos t))
      have hh := hb.add_right 1
      rw [addBack, addBack] at hh
      have hm := (Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (d + 1)) hh).add_right_cancel' 1
      change x % q = y % q at hm
      change x / q = y / q at ha
      calc
        x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
        _ = y := by rw [ha, hm, Nat.div_add_mod])
  rw [card_product, card_range] at hcount
  have hblocks : (T / q + 1) * q ≤ 2 * T := by
    have := Nat.div_mul_le_self T q
    change q ≤ T at hT
    rw [add_mul, one_mul]
    omega
  have hnat := (Nat.mul_le_mul_right q (hcount.trans (Nat.mul_le_mul_left _ hc)))
  have hbound : F.card * q ≤ 2 * T * ((k + 1) * (p / 2 + 1) ^ d) := by
    calc
      _ ≤ _ := hnat
      _ = ((T / q + 1) * q) * ((k + 1) * (p / 2 + 1) ^ d) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hblocks
  have hratio : 3 * (p / 2 + 1) ≤ 2 * p := by
    by_cases h : p = 4
    · subst p
      norm_num at hp
    · omega
  have hbase : ((p / 2 + 1 : ℕ) : ℚ) ≤ (2 / 3 : ℚ) * p := by
    have h : (3 : ℚ) * ↑(p / 2 + 1 : ℕ) ≤ 2 * p := by exact_mod_cast hratio
    linarith
  have hQ : (F.card : ℚ) * (p : ℚ) ^ (d + 1) ≤
      2 * T * ((k + 1) * ((p / 2 + 1 : ℕ) : ℚ) ^ d) := by
    dsimp [q] at hbound
    exact_mod_cast hbound
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp.pos
  apply (le_div_iff₀ hpQ).2
  apply (mul_le_mul_iff_left₀ (pow_pos hpQ d)).mp
  calc
    _ = (F.card : ℚ) * (p : ℚ) ^ (d + 1) := by ring
    _ ≤ _ := hQ
    _ ≤ 2 * T * ((k + 1) * (((2 / 3 : ℚ) * p) ^ d)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

private lemma primeBand_reciprocal (P : Finset ℕ) (T d : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2)) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ 2 := by
  by_cases hne : P.Nonempty
  · let z := P.max' hne
    have hz : z ∈ P := P.max'_mem hne
    have hzpos : 0 < z := (hP z hz).1.pos
    have hpz (p : ℕ) (hp : p ∈ P) : p ≤ z := P.le_max' p hp
    have hsquare (p : ℕ) (hp : p ∈ P) : z < p * p := by
      by_contra! hle
      have hpow := Nat.pow_le_pow_left hle (d + 1)
      rw [← pow_two, ← pow_mul] at hpow
      have hupper : p ^ (d + 2) ≤ p ^ (2 * (d + 1)) :=
        pow_le_pow_right' (hP p hp).1.one_lt.le (by omega)
      exact (hP p hp).2.2.not_ge (hupper.trans (hpow.trans (hP z hz).2.1))
    let multiples (p : ℕ) := (Icc 1 (z / p)).image (fun u => p * u)
    have hcard (p : ℕ) (hp : p ∈ P) : (multiples p).card = z / p := by
      dsimp only [multiples]
      rw [card_image_of_injective _ (fun _ _ h =>
        Nat.eq_of_mul_eq_mul_left (hP p hp).1.pos h)]
      simp
    have hdisj : (P : Set ℕ).PairwiseDisjoint multiples := by
      intro p hp q hq hpq
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, heq⟩ := mem_image.mp hy
      have hxpos : 0 < p * u := Nat.mul_pos (hP p hp).1.pos (mem_Icc.mp hu).1
      have hxz : p * u ≤ z :=
        (Nat.mul_le_mul_left p (mem_Icc.mp hu).2).trans (Nat.mul_div_le z p)
      have hdvd : p * q ∣ p * u :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
          (dvd_mul_right p u) (heq ▸ dvd_mul_right q v)
      have hle := (Nat.le_of_dvd hxpos hdvd).trans hxz
      rcases le_total p q with h | h
      · exact (hsquare p hp).not_ge ((Nat.mul_le_mul_left p h).trans hle)
      · exact (hsquare q hq).not_ge ((Nat.mul_le_mul_right q h).trans hle)
    have hsubset : P.biUnion multiples ⊆ Icc 1 z := by
      intro x hx
      obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨Nat.mul_pos (hP p hp).1.pos (mem_Icc.mp hu).1,
        (Nat.mul_le_mul_left p (mem_Icc.mp hu).2).trans (Nat.mul_div_le z p)⟩
    have hcounts : (∑ p ∈ P, z / p) ≤ z := by
      calc
        _ = ∑ p ∈ P, (multiples p).card := sum_congr rfl fun p hp => (hcard p hp).symm
        _ = (P.biUnion multiples).card := (card_biUnion hdisj).symm
        _ ≤ z := by simpa using card_le_card hsubset
    have hfloor (p : ℕ) (hp : p ∈ P) : (1 : ℚ) / p ≤ 2 * (z / p : ℕ) / z := by
      have hppos : 0 < p := (hP p hp).1.pos
      have hq : 1 ≤ z / p := (Nat.le_div_iff_mul_le hppos).2 (by simpa using hpz p hp)
      have hrem := Nat.mod_lt z hppos
      have hsplit := Nat.div_add_mod z p
      have hmul := Nat.mul_le_mul_left p hq
      have hn : z ≤ 2 * (z / p) * p := by
        rw [mul_assoc, mul_comm (z / p)]
        omega
      have hpQ : (0 : ℚ) < p := by exact_mod_cast hppos
      have hzQ : (0 : ℚ) < z := by exact_mod_cast hzpos
      apply (div_le_div_iff₀ hpQ hzQ).2
      simpa using (show (z : ℚ) ≤ 2 * (z / p : ℕ) * p by exact_mod_cast hn)
    calc
      _ ≤ ∑ p ∈ P, (2 * (z / p : ℕ) / z : ℚ) := sum_le_sum hfloor
      _ = 2 * (↑(∑ p ∈ P, z / p) : ℚ) / z := by
        rw [Nat.cast_sum, mul_sum, sum_div]
      _ ≤ 2 := by
        have hzQ : (0 : ℚ) < z := by exact_mod_cast hzpos
        apply (div_le_iff₀ hzQ).2
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcounts) (by norm_num)
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R2_H4_R1.H1 := by
  classical
  intro k B M A hB hk hM hSmooth hA
  let K : ℚ := 12 * (k + 1) * A
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hK) (by norm_num : (2 / 3 : ℚ) < 1)
  let r := s + 1
  have hr : 1 ≤ r := by omega
  have hsmall : (2 / 3 : ℚ) ^ r * K < 1 := by
    apply (lt_div_iff₀ hK).mp
    calc (2 / 3 : ℚ) ^ r ≤ (2 / 3 : ℚ) ^ s := by
           dsimp [r]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : 0 ≤ (2 / 3 : ℚ)) s]
         _ < _ := hs
  refine ⟨r + 1, by omega, ?_⟩
  intro T hTpos
  let P (d : ℕ) := (range (T + 1)).filter fun p =>
    p.Prime ∧ B < p ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2)
  let F (d p : ℕ) := (range T).filter fun t =>
    let n := M * (t + 1) - 1
    n % p ≤ k ∧ ∀ j : ℕ, 2 ≤ j → j ≤ d + 1 → 2 * (n % p ^ j) < p ^ j
  let bad := (Ico r T).biUnion fun d => (P d).biUnion (F d)
  let C : ℚ := 2 * (k + 1) * T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hband (d : ℕ) : (((P d).biUnion (F d)).card : ℚ) ≤
      2 * (C * (2 / 3 : ℚ) ^ d) := by
    have hpdata (p : ℕ) (hp : p ∈ P d) :
        p.Prime ∧ B < p ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2) :=
      (mem_filter.mp hp).2
    have hrec := primeBand_reciprocal (P d) T d fun p hp =>
      ⟨(hpdata p hp).1, (hpdata p hp).2.2⟩
    calc
      _ ≤ ↑(∑ p ∈ P d, (F d p).card) := by exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ P d, ((F d p).card : ℚ) := by norm_cast
      _ ≤ ∑ p ∈ P d, (C * (2 / 3 : ℚ) ^ d * (1 / p)) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpPrime, hpB, hpT, _⟩ := hpdata p hp
        have hcop := hpPrime.coprime_iff_not_dvd.mpr fun hd =>
          hpB.not_ge (hSmooth p hpPrime hd)
        simpa [C, F, div_eq_mul_inv] using localEstimate k M T p d (by omega)
          hpPrime (by omega) hcop hpT
      _ = C * (2 / 3 : ℚ) ^ d * ∑ p ∈ P d, (1 / (p : ℚ)) := by rw [mul_sum]
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hrec (mul_nonneg hC (by positivity))
  have hbad : (bad.card : ℚ) ≤ 12 * (k + 1) * T * (2 / 3 : ℚ) ^ r := by
    have hgeo := geom_sum_Ico_le_of_lt_one (m := r) (n := T)
      (by norm_num : (0 : ℚ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℚ) < 1)
    calc
      _ ≤ ↑(∑ d ∈ Ico r T, ((P d).biUnion (F d)).card) := by
        exact_mod_cast (card_biUnion_le (s := Ico r T) (t := fun d => (P d).biUnion (F d)))
      _ = ∑ d ∈ Ico r T, (((P d).biUnion (F d)).card : ℚ) := by norm_cast
      _ ≤ ∑ d ∈ Ico r T, (2 * (C * (2 / 3 : ℚ) ^ d)) := sum_le_sum fun d _ => hband d
      _ = 2 * C * ∑ d ∈ Ico r T, (2 / 3 : ℚ) ^ d := by simp only [mul_sum, mul_assoc]
      _ ≤ 2 * C * ((2 / 3 : ℚ) ^ r / (1 - 2 / 3)) :=
        mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = _ := by dsimp [C]; ring
  refine ⟨bad, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg A : 0 ≤ (A : ℚ))
    have h' := mul_lt_mul_of_pos_right hsmall (Nat.cast_pos.mpr hTpos : (0 : ℚ) < T)
    dsimp [K] at h'
    exact_mod_cast (show (A : ℚ) * bad.card < T by linarith)
  · intro t ht htBad p hp hpB hperiod n hd
    have hkn : k ≤ n := by
      have hmt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      dsimp [n]
      omega
    rw [Nat.descFactorial_eq_prod_range] at hd
    obtain ⟨i, hi, q, hq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    have hik : i ≤ k := by simpa using mem_range.mp hi
    have hn : n % p ≤ k := by
      have heq : n = i + p*q := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact hik
    have hlog := Nat.pow_log_le_self p hTpos.ne'
    have hlogNext := Nat.lt_pow_succ_log_self hp.one_lt T
    have hrlog := Nat.le_log_of_pow_le hp.one_lt hperiod
    let d := Nat.log p T - 1
    have hdlog : d + 1 = Nat.log p T := by dsimp [d]; omega
    have hdlogNext : d + 2 = (Nat.log p T).succ := by omega
    have hdT : d < T := by
      have := (Nat.lt_pow_self (n := Nat.log p T) hp.one_lt).trans_le hlog
      omega
    have hpT : p ≤ T := (Nat.le_self_pow (by omega : r + 1 ≠ 0) p).trans hperiod
    have hpP : p ∈ P d := mem_filter.mpr
      ⟨mem_range.mpr (by omega), hp, hpB, hdlog ▸ hlog, hdlogNext ▸ hlogNext⟩
    by_contra hno
    apply htBad
    refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨by omega, hdT⟩, ?_⟩
    refine mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr ⟨mem_range.mpr ht, hn, ?_⟩⟩
    intro j hj _
    apply lt_of_not_ge
    intro hc
    exact hno ⟨j, mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le hp.one_lt
      (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n _)))⟩, hc⟩
