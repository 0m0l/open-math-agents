import OMAReductions.R_oeis_a247034_R1

-- Step oeis-a247034.R1.H1: hypothesis H1 of reduction oeis-a247034.R1
-- Credit: @shanyao114

namespace A247034H1

open OMA.S_oeis_a247034

lemma blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt]

lemma beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  simp

lemma abundancy_lt_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    abundancy x < abundancy y ↔
      ArithmeticFunction.sigma 1 x * y < ArithmeticFunction.sigma 1 y * x := by
  unfold abundancy
  have hx' : (0 : ℚ) < x := Nat.cast_pos.mpr hx
  have hy' : (0 : ℚ) < y := Nat.cast_pos.mpr hy
  rw [div_lt_div_iff₀ hx' hy']
  norm_cast

def primes101 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def covers (lo hi : ℕ) : List ℕ → Prop
  | [] => ∀ q < hi, lo ≤ q → ¬ q.Prime
  | p :: ps => p.Prime ∧ lo ≤ p ∧ (∀ q < p, lo ≤ q → ¬ q.Prime) ∧ covers (p + 1) hi ps

lemma not_beq_iff (a b : ℕ) : (!Nat.beq a b) = true ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [Bool.not_false, true_iff]
    intro hab
    have ht := (beq_iff a b).mpr hab
    rw [h] at ht
    cases ht
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    intro hne
    exact hne ((beq_iff a b).mp h)

def noDiv (q : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => !Nat.beq (Nat.mod q (d + 2)) 0 && noDiv q (d + 1)

lemma noDiv_iff (q : ℕ) : ∀ m, noDiv q m = true ↔ ∀ d, 2 ≤ d → d ≤ m → ¬ d ∣ q
  | 0 => by simp only [noDiv, true_iff]; intro d _ _; omega
  | 1 => by simp only [noDiv, true_iff]; intro d _ _; omega
  | d + 2 => by
    simp only [noDiv, Bool.and_eq_true, not_beq_iff]
    rw [noDiv_iff q (d + 1)]
    constructor
    · rintro ⟨h1, h2⟩ x hx1 hx2
      rcases Nat.lt_or_eq_of_le hx2 with hlt | rfl
      · exact h2 x hx1 (by omega)
      · exact fun hd => h1 (Nat.mod_eq_zero_of_dvd hd)
    · intro h
      refine ⟨fun hm => h (d + 2) (by omega) le_rfl (Nat.dvd_of_mod_eq_zero hm),
        fun x hx1 hx2 => h x hx1 (by omega)⟩

def isPrimeB (q : ℕ) : Bool :=
  Nat.blt 1 q && noDiv q (q - 1)

lemma isPrimeB_iff (q : ℕ) : isPrimeB q = true ↔ q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, blt_iff, noDiv_iff]
  constructor
  · rintro ⟨h1, hnd⟩
    have hmp : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : q.minFac ∣ q := Nat.minFac_dvd q
    have hle : q.minFac ≤ q := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ q.minFac := hmp.two_le
    have heq : q.minFac = q := by
      by_contra hne
      exact hnd q.minFac h2 (by omega) hdvd
    rwa [← heq]
  · intro hp
    refine ⟨hp.one_lt, fun d hd2 hdl hd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega

def noPrimeIn (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if Nat.ble lo k then !isPrimeB k && noPrimeIn lo k else true

lemma noPrimeIn_sound (lo : ℕ) : ∀ hi, noPrimeIn lo hi = true → ∀ q < hi, lo ≤ q → ¬ q.Prime
  | 0, _, q, hq, _ => by omega
  | k + 1, h, q, hq, hlo => by
    unfold noPrimeIn at h
    have hble : Nat.ble lo k = true := by
      have : lo ≤ k := by omega
      simpa using this
    simp only [hble, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · exact noPrimeIn_sound lo k h.2 q hlt hlo
    · intro hp
      have h2 := (isPrimeB_iff q).mpr hp
      have h1 := h.1
      rw [h2] at h1
      cases h1

def coversB (lo hi : ℕ) : List ℕ → Bool
  | [] => noPrimeIn lo hi
  | p :: ps => isPrimeB p && (Nat.ble lo p && (noPrimeIn lo p && coversB (p + 1) hi ps))

lemma coversB_sound : ∀ (lo hi : ℕ) (ps : List ℕ), coversB lo hi ps = true → covers lo hi ps
  | lo, hi, [], h => noPrimeIn_sound lo hi h
  | lo, hi, p :: ps, h => by
    simp only [coversB, Bool.and_eq_true] at h
    rcases h with ⟨hpr, hle, hno, hrest⟩
    exact ⟨(isPrimeB_iff p).mp hpr, by simpa using hle,
      noPrimeIn_sound lo p hno, coversB_sound (p + 1) hi ps hrest⟩

lemma covers_primes101 : covers 2 103 primes101 :=
  coversB_sound 2 103 primes101 (by decide +kernel)

def peel (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, r, _, s => (r, s)
  | fuel + 1, r, pw, s =>
    if Nat.beq (Nat.mod r p) 0 then
      let pw' := Nat.mul pw p
      peel p fuel (Nat.div r p) pw' (Nat.add s pw')
    else (r, s)

lemma peel_spec {p : ℕ} (hp : p.Prime) :
    ∀ (fuel r k : ℕ), 0 < r → r < 2 ^ fuel →
      0 < (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ∧
      (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ≤ r ∧
      ¬ p ∣ (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ∧
      ∃ a, r = p ^ a * (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).1 ∧
        (peel p fuel r (p ^ k) (∑ i ∈ Finset.range (k + 1), p ^ i)).2 =
          ∑ i ∈ Finset.range (k + a + 1), p ^ i
  | 0, r, k, hr, hlt => by simp at hlt; omega
  | fuel + 1, r, k, hr, hlt => by
    unfold peel
    by_cases h : Nat.beq (Nat.mod r p) 0 = true
    · simp only [h, ↓reduceIte]
      have hmod : r % p = 0 := (beq_iff _ _).mp h
      have hdvd : p ∣ r := Nat.dvd_of_mod_eq_zero hmod
      have hp2 : 2 ≤ p := hp.two_le
      have hdiv_pos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd hr hdvd) (by omega)
      have hdiv_lt : r / p < 2 ^ fuel := by
        have h1 : 2 * (r / p) ≤ p * (r / p) := Nat.mul_le_mul_right _ hp2
        have h2 : p * (r / p) = r := Nat.mul_div_cancel' hdvd
        have h3 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hdiv : Nat.div r p = r / p := rfl
      have hpow : Nat.mul (p ^ k) p = p ^ (k + 1) := by change p ^ k * p = p ^ (k + 1); ring
      have hsum : Nat.add (∑ i ∈ Finset.range (k + 1), p ^ i) (p ^ (k + 1)) =
          ∑ i ∈ Finset.range (k + 1 + 1), p ^ i :=
        (Finset.sum_range_succ (fun i => p ^ i) (k + 1)).symm
      rw [hdiv, hpow, hsum]
      obtain ⟨hpos, hle, hnd, a, ha, hs⟩ := peel_spec hp fuel (r / p) (k + 1) hdiv_pos hdiv_lt
      refine ⟨hpos, le_trans hle (Nat.div_le_self r p), hnd, a + 1, ?_, ?_⟩
      · calc r = p * (r / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ a * _) := by rw [ha]
          _ = p ^ (a + 1) * _ := by ring
      · rw [hs]; congr 2; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hmod : r % p ≠ 0 := fun hm => h ((beq_iff _ _).mpr hm)
      refine ⟨hr, le_rfl, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), 0, by simp, by simp⟩

lemma peel_sigma {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hlt : r < 2 ^ 14) :
    0 < (peel p 14 r 1 1).1 ∧ (peel p 14 r 1 1).1 ≤ r ∧ (peel p 14 r 1 1).1 ∣ r ∧
      ¬ p ∣ (peel p 14 r 1 1).1 ∧
      ArithmeticFunction.sigma 1 r = (peel p 14 r 1 1).2 * ArithmeticFunction.sigma 1 (peel p 14 r 1 1).1 := by
  have hspec := peel_spec hp 14 r 0 hr hlt
  simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton] at hspec
  obtain ⟨hpos, hle, hnd, a, ha, hs⟩ := hspec
  refine ⟨hpos, hle, ⟨p ^ a, ha.trans (mul_comm _ _)⟩, hnd, ?_⟩
  have hcop : Nat.Coprime (p ^ a) (peel p 14 r 1 1).1 :=
    (hp.coprime_iff_not_dvd.mpr hnd).pow_left a
  calc ArithmeticFunction.sigma 1 r
      = ArithmeticFunction.sigma 1 (p ^ a * (peel p 14 r 1 1).1) :=
        congrArg (ArithmeticFunction.sigma 1) ha
    _ = ArithmeticFunction.sigma 1 (p ^ a) * ArithmeticFunction.sigma 1 (peel p 14 r 1 1).1 :=
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    _ = (peel p 14 r 1 1).2 * ArithmeticFunction.sigma 1 (peel p 14 r 1 1).1 := by
        rw [ArithmeticFunction.sigma_apply_prime_pow hp, hs]
        simp

lemma prime_of_no_small_prime {r B : ℕ} (hr1 : 1 < r) (hrB : r < B * B)
    (hnd : ∀ q, q.Prime → q < B → ¬ q ∣ r) : r.Prime := by
  by_contra hnp
  have hmp : r.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : r.minFac * r.minFac ≤ r := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hlt : r.minFac < B := by nlinarith
  exact hnd r.minFac hmp hlt (Nat.minFac_dvd r)

lemma sigma_end {r B acc : ℕ} (hr : 0 < r) (hrB : r < B * B)
    (hnd : ∀ q, q.Prime → q < B → ¬ q ∣ r) :
    (if Nat.blt 1 r then Nat.mul acc (Nat.add r 1) else acc) =
      acc * ArithmeticFunction.sigma 1 r := by
  by_cases h1 : 1 < r
  · have hb : Nat.blt 1 r = true := (blt_iff 1 r).mpr h1
    simp only [hb, ↓reduceIte]
    have hp : r.Prime := prime_of_no_small_prime h1 hrB hnd
    have hsig : ArithmeticFunction.sigma 1 r = r + 1 := by
      have := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
      simp [Finset.sum_range_succ] at this
      omega
    change acc * (r + 1) = acc * ArithmeticFunction.sigma 1 r
    rw [hsig]
  · have hr1 : r = 1 := by omega
    subst hr1
    simp [Nat.blt, ArithmeticFunction.sigma_apply]

def sigmaLoop : List ℕ → ℕ → ℕ → ℕ
  | [], r, acc => if Nat.blt 1 r then Nat.mul acc (Nat.add r 1) else acc
  | p :: ps, r, acc =>
    if Nat.blt r (Nat.mul p p) then
      if Nat.blt 1 r then Nat.mul acc (Nat.add r 1) else acc
    else if Nat.beq (Nat.mod r p) 0 then
      match peel p 14 r 1 1 with
      | (r', s') => sigmaLoop ps r' (Nat.mul acc s')
    else
      sigmaLoop ps r acc

lemma sigmaLoop_eq : ∀ (ps : List ℕ) (lo hi r acc : ℕ),
    covers lo hi ps → 0 < r → r < hi * hi → r < 2 ^ 14 →
    (∀ q, q.Prime → q < lo → ¬ q ∣ r) →
    sigmaLoop ps r acc = acc * ArithmeticFunction.sigma 1 r
  | [], lo, hi, r, acc, hc, hr, hrhi, _, hnd => by
    unfold sigmaLoop
    refine sigma_end hr hrhi (fun q hqp hqhi => ?_)
    by_cases hql : q < lo
    · exact hnd q hqp hql
    · exact False.elim (hc q hqhi (by omega) hqp)
  | p :: ps, lo, hi, r, acc, hc, hr, hrhi, hr2, hnd => by
    obtain ⟨hp, hlo, hgap, hc'⟩ := hc
    have hnd_p : ∀ q, q.Prime → q < p → ¬ q ∣ r := by
      intro q hqp hqp_lt
      by_cases hql : q < lo
      · exact hnd q hqp hql
      · exact False.elim (hgap q hqp_lt (by omega) hqp)
    unfold sigmaLoop
    by_cases hlt : Nat.blt r (Nat.mul p p) = true
    · simp only [hlt, ↓reduceIte]
      have hrp : r < p * p := (blt_iff _ _).mp hlt
      exact sigma_end hr hrp hnd_p
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : Nat.beq (Nat.mod r p) 0 = true
      · simp only [hd, ↓reduceIte]
        have hpeel := peel_sigma hp hr hr2
        rcases hres : peel p 14 r 1 1 with ⟨r', s'⟩
        simp only [hres] at hpeel
        obtain ⟨hpos, hle, hdvd, hndp, hsig⟩ := hpeel
        have hnd' : ∀ q, q.Prime → q < p + 1 → ¬ q ∣ r' := by
          intro q hqp hqlt hq
          by_cases hqp' : q < p
          · exact hnd_p q hqp hqp' (dvd_trans hq hdvd)
          · have : q = p := by omega
            subst this; exact hndp hq
        have hih := sigmaLoop_eq ps (p + 1) hi r' (Nat.mul acc s') hc' hpos
          (by omega) (by omega) hnd'
        rw [hih, hsig]
        change acc * s' * _ = _
        ring
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hndp : ¬ p ∣ r := fun h => hd ((beq_iff _ _).mpr (Nat.mod_eq_zero_of_dvd h))
        have hnd' : ∀ q, q.Prime → q < p + 1 → ¬ q ∣ r := by
          intro q hqp hqlt
          by_cases hqp' : q < p
          · exact hnd_p q hqp hqp'
          · have : q = p := by omega
            subst this; exact hndp
        exact sigmaLoop_eq ps (p + 1) hi r acc hc' hr hrhi hr2 hnd'

def sigmaFast (m : ℕ) : ℕ := sigmaLoop primes101 m 1

lemma sigmaFast_eq {m : ℕ} (hm : 0 < m) (hM : m ≤ 10440) :
    sigmaFast m = ArithmeticFunction.sigma 1 m := by
  have h := sigmaLoop_eq primes101 2 103 m 1 covers_primes101 hm (by omega) (by omega)
    (fun q hqp hq2 => by have := hqp.two_le; omega)
  simpa [sigmaFast] using h

def buildSig : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    match sigmaFast (k + 1) with
    | 0 => (k + 1, 0) :: buildSig k
    | s + 1 => (k + 1, s + 1) :: buildSig k

def sigList : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => (k + 1, ArithmeticFunction.sigma 1 (k + 1)) :: sigList k

lemma buildSig_eq : ∀ k ≤ 10440, buildSig k = sigList k
  | 0, _ => rfl
  | k + 1, hk => by
    have hsf : sigmaFast (k + 1) = ArithmeticFunction.sigma 1 (k + 1) :=
      sigmaFast_eq (Nat.succ_pos k) hk
    have hih : buildSig k = sigList k := buildSig_eq k (by omega)
    unfold buildSig sigList
    rw [hih]
    cases hs : sigmaFast (k + 1) <;> simp [← hs, hsf]

def countGt (x sx : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (y, sy) :: rest, acc =>
    if Nat.blt (Nat.mul sx y) (Nat.mul sy x) then
      countGt x sx rest (Nat.add acc 1)
    else
      countGt x sx rest acc

lemma countGt_sigList (x : ℕ) (hx : 0 < x) :
    ∀ (m acc : ℕ),
      countGt x (ArithmeticFunction.sigma 1 x) (sigList m) acc =
        acc + ((Finset.Ico 1 (m + 1)).filter (fun y => abundancy x < abundancy y)).card
  | 0, acc => by simp [sigList, countGt]
  | m + 1, acc => by
    simp only [sigList, countGt]
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    have hiff : Nat.blt (Nat.mul (ArithmeticFunction.sigma 1 x) (m + 1))
        (Nat.mul (ArithmeticFunction.sigma 1 (m + 1)) x) = true ↔
        abundancy x < abundancy (m + 1) := by
      rw [blt_iff, abundancy_lt_iff hx (Nat.succ_pos m)]
      rfl
    rw [hIco]
    by_cases h : abundancy x < abundancy (m + 1)
    · have hb : Nat.blt (Nat.mul (ArithmeticFunction.sigma 1 x) (m + 1))
          (Nat.mul (ArithmeticFunction.sigma 1 (m + 1)) x) = true := hiff.mpr h
      simp only [hb, ↓reduceIte, Finset.filter_insert, h]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1)]
      rw [countGt_sigList x hx m (Nat.add acc 1)]
      change acc + 1 + _ = _
      omega
    · have hb : Nat.blt (Nat.mul (ArithmeticFunction.sigma 1 x) (m + 1))
          (Nat.mul (ArithmeticFunction.sigma 1 (m + 1)) x) = false :=
        Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.filter_insert, h]
      rw [countGt_sigList x hx m acc]

def checkDesc : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | _, [] => false
  | (x, n) :: ws, (y, sy) :: rest =>
    if Nat.beq x y then
      if Nat.beq (countGt x sy rest 0) n then
        checkDesc ws rest
      else false
    else
      checkDesc ((x, n) :: ws) rest

lemma checkDesc_sound : ∀ (m : ℕ) (ws : List (ℕ × ℕ)),
    checkDesc ws (sigList m) = true →
    ∀ p ∈ ws, 1 ≤ p.1 ∧ count p.1 = p.2
  | 0, [], _, _, hp => by cases hp
  | 0, _ :: _, h, _, _ => by simp [sigList, checkDesc] at h
  | m + 1, [], _, _, hp => by cases hp
  | m + 1, (x, n) :: ws, h, p, hp => by
    simp only [sigList, checkDesc] at h
    by_cases hxy : Nat.beq x (m + 1) = true
    · simp only [hxy, ↓reduceIte] at h
      have hx : x = m + 1 := (beq_iff x (m + 1)).mp hxy
      split at h
      · rename_i hcnt
        have hc : countGt x (ArithmeticFunction.sigma 1 (m + 1)) (sigList m) 0 = n :=
          (beq_iff _ _).mp hcnt
        rcases List.mem_cons.mp hp with rfl | hmem
        · subst hx
          refine ⟨Nat.succ_pos m, ?_⟩
          have hgt := countGt_sigList (m + 1) (Nat.succ_pos m) m 0
          rw [hc, zero_add] at hgt
          exact hgt.symm
        · exact checkDesc_sound m ws h p hmem
      · contradiction
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      exact checkDesc_sound m ((x, n) :: ws) h p hp

def wsDesc : List (ℕ × ℕ) :=
  [(10440, 46), (4896, 90), (1944, 68), (1392, 72), (1170, 40), (1040, 84), (980, 91),
   (804, 98), (800, 75), (744, 52), (728, 96), (616, 74), (558, 83), (520, 50), (368, 86),
   (352, 61), (350, 62), (310, 97), (296, 82), (260, 34), (250, 76), (244, 92), (234, 26),
   (224, 30), (222, 48), (220, 28), (212, 79), (198, 20), (196, 42), (190, 55), (188, 70),
   (182, 58), (178, 100), (171, 94), (165, 63), (154, 47), (148, 53), (146, 80), (142, 78),
   (136, 33), (132, 8), (129, 85), (125, 89), (121, 93), (119, 88), (118, 64), (111, 73),
   (101, 99), (97, 95), (95, 67), (94, 49), (93, 60), (91, 66), (89, 87), (87, 56),
   (83, 81), (82, 43), (79, 77), (77, 54), (76, 25), (74, 38), (73, 71), (71, 69),
   (70, 13), (69, 44), (67, 65), (62, 31), (61, 59), (59, 57), (57, 36), (55, 37),
   (53, 51), (52, 14), (51, 32), (47, 45), (46, 23), (44, 12), (43, 41), (41, 39),
   (39, 24), (38, 18), (37, 35), (35, 22), (33, 19), (32, 7), (31, 29), (29, 27),
   (25, 16), (23, 21), (21, 10), (19, 17), (17, 15), (15, 6), (13, 11), (11, 9),
   (10, 2), (9, 4), (7, 5), (5, 3), (3, 1), (1, 0)]

def hasN (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => Nat.beq p.2 n || hasN n ps

def coversN : ℕ → Bool
  | 0 => true
  | k + 1 => hasN k wsDesc && coversN k

lemma hasN_sound (n : ℕ) : ∀ ws, hasN n ws = true → ∃ p ∈ ws, p.2 = n
  | [], h => by simp [hasN] at h
  | p :: ps, h => by
    simp only [hasN, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨p, List.mem_cons.mpr (Or.inl rfl), (beq_iff _ _).mp h1⟩
    · obtain ⟨q, hq, hqn⟩ := hasN_sound n ps h2
      exact ⟨q, List.mem_cons.mpr (Or.inr hq), hqn⟩

lemma coversN_sound : ∀ k, coversN k = true → ∀ n < k, ∃ p ∈ wsDesc, p.2 = n
  | 0, _, n, hn => by omega
  | k + 1, h, n, hn => by
    simp only [coversN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact coversN_sound k h.2 n hlt
    · exact hasN_sound n wsDesc h.1

lemma wsDesc_ok : checkDesc wsDesc (buildSig 10440) = true := by
  decide +kernel

lemma wsDesc_covers : ∀ n < 101, ∃ p ∈ wsDesc, p.2 = n :=
  coversN_sound 101 (by decide +kernel)

end A247034H1

theorem OMA.solution : OMA.R_oeis_a247034_R1.H1 := by
  intro n hn
  obtain ⟨p, hp, hpeq⟩ := A247034H1.wsDesc_covers n (Nat.lt_succ_of_le hn)
  have hchk : A247034H1.checkDesc A247034H1.wsDesc (A247034H1.sigList 10440) = true := by
    rw [← A247034H1.buildSig_eq 10440 le_rfl]
    exact A247034H1.wsDesc_ok
  have ⟨h1, h2⟩ := A247034H1.checkDesc_sound 10440 A247034H1.wsDesc hchk p hp
  exact ⟨p.1, h1, h2.trans hpeq⟩
