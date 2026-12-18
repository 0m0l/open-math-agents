import FormalConjectures.ErdosProblems.«436»
import Mathlib

/-!
Lehmer, Lehmer, Mills and Selfridge established Λ(3, 3) = 23532.
This proof combines:
1. A compact lower-bound obstruction weight (weight 1 for all primes except 27 small exceptions),
   verified through 23533 via a 36-prime trial-factor sum and mod-3 window check.
2. A domain-propagation and unit-elimination verifier for the upper bound H1, exploiting
   negation symmetry (w 2 = 0 → w 3 = 1) and a prefix-coded preorder certificate over 65 primes.
3. Prime realization of arbitrary cubic character patterns via Chebotarev density and Kummer theory.
-/

namespace OMA.R_Erdos436_erdos_436_variants_three_three_R1
open Filter Erdos436

def H1 : Prop :=
  ∀ w : ℕ → ZMod 3, ∃ n ∈ Finset.Icc 1 23532,
    (n.primeFactorsList.map w).sum = 0 ∧ ((n+1).primeFactorsList.map w).sum = 0 ∧
      ((n+2).primeFactorsList.map w).sum = 0

def H2 : Prop :=
  ∀ (v : ℕ → ℕ) (M B : ℕ), ∃ p > B, p.Prime ∧ 3 ∣ p - 1 ∧
    ∃ u : ZMod p, IsPrimitiveRoot u 3 ∧ ∀ q : ℕ, q.Prime → q ≤ M →
      (q : ZMod p)^((p-1)/3) = u^(v q)

lemma lift_sum {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (e : ℕ → ℤ)
    (l : List ℕ) (h : ∀ q ∈ l, ((g ^ e q : (ZMod p)ˣ) : ZMod p) = q) :
    ((g ^ (l.map e).sum : (ZMod p)ˣ) : ZMod p) = l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons,List.sum_cons,List.prod_cons,zpow_add,Units.val_mul,Nat.cast_mul]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

private lemma upper (search : H1) {p : ℕ} (hp : p.Prime) (hbig : 23534 < p) :
    r 3 3 p ≤ 23532 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let unit (q : ℕ) : (ZMod p)ˣ := if h : (q : ZMod p) ≠ 0 then Units.mk0 _ h else 1
  have hexp (q : ℕ) : ∃ t : ℤ, g ^ t = unit q := hg (unit q)
  choose e he using hexp
  have nz {n : ℕ} (hn : 0 < n) (hs : n ≤ 23534) : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.not_le.mpr (hs.trans_lt hbig)) (Nat.le_of_dvd hn d)
  have cubic {n : ℕ} (hn : 0 < n) (hs : n ≤ 23534)
      (hc : (n.primeFactorsList.map (fun q => (e q : ZMod 3))).sum = 0) :
      IsPowerResidue 3 p n := by
    have hc' : (((n.primeFactorsList.map e).sum : ℤ) : ZMod 3) = 0 := by
      simpa [List.map_map, Function.comp_def] using hc
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc'
    have h := lift_sum g e n.primeFactorsList (fun q hq => by
      rw [he]
      simp [unit,nz (Nat.pos_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs)])
    rw [Nat.prod_primeFactorsList hn.ne', ha, mul_comm, zpow_mul] at h
    exact ⟨nz hn hs, ((g ^ a : (ZMod p)ˣ) : ZMod p), by simpa using h⟩
  obtain ⟨n,hi,hn,hn',hn''⟩ := search (fun q => (e q : ZMod 3))
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  have hr : 1 ≤ n ∧ ∀ i < 3, IsPowerResidue 3 p (n+i) := by
    refine ⟨hl,?_⟩
    intro i hi
    interval_cases i
    · simpa using cubic (by omega) (by omega) hn
    · exact cubic (by omega) (by omega) hn'
    · exact cubic (by omega) (by omega) hn''
  exact (iInf₂_le n hr).trans (by exact_mod_cast hu)

private lemma factor_character {p : ℕ} (u : ZMod p) (w : ℕ → ℕ) (m : ℕ)
    (l : List ℕ) (h : ∀ q ∈ l, (q : ZMod p)^m = u^(w q)) :
    (l.prod : ZMod p)^m = u^(l.map w).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,Nat.cast_mul,mul_pow,List.map_cons,List.sum_cons,pow_add]
    rw [h q (by simp),ih (fun a ha => h a (by simp [ha]))]

private def obstructionWeight (q : ℕ) : ℕ :=
  if Nat.blt 2521 q then 1 else ((0x9555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555955555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555955555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555559555555555555555555555559555555555555555555555555555555555555555155551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555559555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555955555555555555555559559555555555555555555155555555555555555951551555551555555555155555555555555555555555555555555555555155555555555555551555555555155555555555555555551555155145 : ℕ) >>> (2 * q)) % 4

private def smallPs : List (ℕ × ℕ) := [(2,0),(3,1),(5,0),(7,1),(11,0),(13,1),(17,1),(19,0),(23,1),(29,1),(31,1),(37,1),(41,1),(43,1),(47,1),(53,1),(59,0),(61,1),(67,1),(71,1),(73,1),(79,0),(83,1),(89,1),(97,1),(101,1),(103,1),(107,1),(109,1),(113,0),(127,1),(131,1),(137,1),(139,1),(149,1),(151,1),(157,1)]

private def divSum (n p wp : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, s => (n, s)
  | fuel + 1, s =>
    if n % p == 0 then divSum (n / p) p wp fuel (s + wp)
    else (n, s)

private def wsum : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], n, s => if Nat.ble n 1 then s else s + obstructionWeight n
  | (p, wp) :: rest, n, s =>
    if Nat.blt n (p * p) then
      if Nat.ble n 1 then s else s + obstructionWeight n
    else if n % p == 0 then
      let r := divSum (n / p) p wp 15 (s + wp)
      wsum rest r.1 r.2
    else wsum rest n s

private def psOk : ℕ → List (ℕ × ℕ) → Bool
  | low, [] => decide (154 ≤ low)
  | low, (p, wp) :: rest =>
    decide p.Prime && (wp == obstructionWeight p) &&
    (List.range' low (p - low)).all (fun q => !decide q.Prime) &&
    psOk (p + 1) rest

private lemma smallPs_ok : psOk 2 smallPs = true := by decide +kernel

private lemma divSum_ok (p : ℕ) (hp : p.Prime) :
    ∀ fuel n s, 0 < n → n < 2 ^ (fuel + 1) →
      let r := divSum n p (obstructionWeight p) fuel s
      0 < r.1 ∧ r.1 ≤ n ∧ ¬p ∣ r.1 ∧ (∀ q, q.Prime → q ∣ r.1 → q ∣ n) ∧
      r.2 + (r.1.primeFactorsList.map obstructionWeight).sum =
        s + (n.primeFactorsList.map obstructionWeight).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro n s hn hlt
    have hn1 : n = 1 := by simp only [zero_add, pow_one] at hlt; omega
    subst hn1
    exact ⟨Nat.one_pos, le_rfl, hp.not_dvd_one, fun _ _ h => h, rfl⟩
  | succ fuel ih =>
    intro n s hn hlt
    unfold divSum
    dsimp only
    by_cases hd : (n % p == 0) = true
    · rw [if_pos hd]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hd)
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
      have hp2 : 2 ≤ p := hp.two_le
      have hlt' : n / p < 2 ^ (fuel + 1) := by
        have hmul : n / p * 2 ≤ n := by
          calc n / p * 2 ≤ n / p * p := Nat.mul_le_mul_left _ hp2
            _ = n := Nat.div_mul_cancel hdvd
        rw [Nat.pow_succ] at hlt; omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (n / p) (s + obstructionWeight p) hpos hlt'
      refine ⟨h1, h2.trans (Nat.div_le_self n p), h3, fun q hqp hqr => (h4 q hqp hqr).trans (Nat.div_dvd_of_dvd hdvd), ?_⟩
      have hperm : (n.primeFactorsList.map obstructionWeight).sum =
          obstructionWeight p + ((n / p).primeFactorsList.map obstructionWeight).sum := by
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
        conv_lhs => rw [← hmul]
        rw [((Nat.perm_primeFactorsList_mul hp.ne_zero hpos.ne').map obstructionWeight).sum_eq,
            List.map_append, List.sum_append, Nat.primeFactorsList_prime hp]
        simp
      omega
    · rw [if_neg hd]
      have hnd : ¬p ∣ n := fun h => hd (by simp [Nat.mod_eq_zero_of_dvd h])
      exact ⟨hn, le_rfl, hnd, fun _ _ h => h, rfl⟩

private lemma prime_of_minFac_ge {n B : ℕ} (hn1 : 1 < n) (hB : n < B * B)
    (hmin : ∀ q, q.Prime → q ∣ n → B ≤ q) : n.Prime := by
  by_contra hnp
  have hmf := hmin n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  nlinarith

private lemma wsum_ok :
    ∀ ps low n s, psOk low ps = true → 0 < n → n ≤ 23534 → (∀ q, q.Prime → q ∣ n → low ≤ q) →
      wsum ps n s = s + (n.primeFactorsList.map obstructionWeight).sum := by
  intro ps
  induction ps with
  | nil =>
    intro low n s hok hn hle hmin
    have hlow : 154 ≤ low := by simpa [psOk] using hok
    unfold wsum
    by_cases h1 : Nat.ble n 1 = true
    · rw [if_pos h1]
      have hn1 : n = 1 := by have := Nat.ble_eq.mp h1; omega
      subst hn1; simp
    · rw [if_neg h1]
      have hn1 : 1 < n := by
        have : ¬n ≤ 1 := fun h => h1 (Nat.ble_eq.mpr h)
        omega
      have hp : n.Prime := prime_of_minFac_ge hn1 (by nlinarith) hmin
      rw [Nat.primeFactorsList_prime hp]; simp
  | cons hd rest ih =>
    rcases hd with ⟨p, wp⟩
    intro low n s hok hn hle hmin
    simp only [psOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hok
    obtain ⟨⟨⟨hp, rfl⟩, hgap⟩, hrest⟩ := hok
    unfold wsum
    dsimp only
    have hminp : ∀ q, q.Prime → q ∣ n → p ≤ q := by
      intro q hqp hqn
      have hql := hmin q hqp hqn
      by_contra hlt
      exact hgap q (List.mem_range'_1.mpr ⟨hql, by omega⟩) hqp
    by_cases hsq : Nat.blt n (p * p) = true
    · rw [if_pos hsq]
      have hlt : n < p * p := Nat.blt_eq.mp hsq
      by_cases h1 : Nat.ble n 1 = true
      · rw [if_pos h1]
        have hn1 : n = 1 := by have := Nat.ble_eq.mp h1; omega
        subst hn1; simp
      · rw [if_neg h1]
        have hn1 : 1 < n := by
          have : ¬n ≤ 1 := fun h => h1 (Nat.ble_eq.mpr h)
          omega
        have hnp : n.Prime := prime_of_minFac_ge hn1 hlt hminp
        rw [Nat.primeFactorsList_prime hnp]; simp
    · rw [if_neg hsq]
      by_cases hd : (n % p == 0) = true
      · rw [if_pos hd]
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hd)
        have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        have hlt16 : n / p < 2 ^ (15 + 1) := by have := Nat.div_le_self n p; omega
        obtain ⟨h1, h2, h3, h4, h5⟩ := divSum_ok p hp 15 (n / p) (s + obstructionWeight p) hpos hlt16
        set r := divSum (n / p) p (obstructionWeight p) 15 (s + obstructionWeight p)
        have hmin' : ∀ q, q.Prime → q ∣ r.1 → p + 1 ≤ q := by
          intro q hqp hqr
          have hqn : q ∣ n := (h4 q hqp hqr).trans (Nat.div_dvd_of_dvd hdvd)
          have hqp' := hminp q hqp hqn
          have hne : q ≠ p := fun heq => h3 (heq ▸ hqr)
          omega
        rw [ih (p + 1) r.1 r.2 hrest h1 (h2.trans ((Nat.div_le_self n p).trans hle)) hmin']
        have hperm : (n.primeFactorsList.map obstructionWeight).sum =
            obstructionWeight p + ((n / p).primeFactorsList.map obstructionWeight).sum := by
          have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
          conv_lhs => rw [← hmul]
          rw [((Nat.perm_primeFactorsList_mul hp.ne_zero hpos.ne').map obstructionWeight).sum_eq,
              List.map_append, List.sum_append, Nat.primeFactorsList_prime hp]
          simp
        omega
      · rw [if_neg hd]
        have hnd : ¬p ∣ n := fun h => hd (by simp [Nat.mod_eq_zero_of_dvd h])
        have hmin' : ∀ q, q.Prime → q ∣ n → p + 1 ≤ q := by
          intro q hqp hqn
          have hqp' := hminp q hqp hqn
          have hne : q ≠ p := fun heq => hnd (heq ▸ hqn)
          omega
        exact ih (p + 1) n s hrest hn hle hmin'

private def isZero (n : ℕ) : Bool := wsum smallPs n 0 % 3 == 0

private def okMod3 (k : ℕ) : Bool :=
  let m := 3 * k
  if !isZero m then true
  else
    let a := isZero (m - 1)
    let b := isZero (m + 1)
    !(a && isZero (m - 2)) && !(a && b) && (decide (23532 ≤ m) || !(b && isZero (m + 2)))

private def checkMod3 : ℕ → ℕ → Bool
  | _, 0 => true
  | k, rem + 1 => okMod3 k && checkMod3 (k + 1) rem

private lemma checkMod3_ok :
    ∀ rem k j, checkMod3 k rem = true → k ≤ j → j < k + rem → okMod3 j = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h1 h2; omega
  | succ rem ih =>
    intro k j h h1 h2
    simp only [checkMod3, Bool.and_eq_true] at h
    by_cases hkj : j = k
    · subst hkj; exact h.1
    · exact ih (k + 1) j h.2 (by omega) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma checkMod3_true : checkMod3 1 7844 = true := by decide +kernel

private lemma lower (primes : H2) (B : ℕ) : ∃ p > B, p.Prime ∧ 23532 ≤ r 3 3 p := by
  have isZero_of_dvd {n : ℕ} (hn : 0 < n) (hle : n ≤ 23534)
      (hd : 3 ∣ (n.primeFactorsList.map obstructionWeight).sum) : isZero n = true := by
    unfold isZero
    rw [wsum_ok smallPs 2 n 0 smallPs_ok hn hle (fun q hq _ => hq.two_le), zero_add,
        Nat.mod_eq_zero_of_dvd hd]
    rfl
  have obstruct : ∀ n : ℕ, 1 ≤ n → n ≤ 23531 →
      ¬ (3 ∣ (n.primeFactorsList.map obstructionWeight).sum ∧
         3 ∣ ((n+1).primeFactorsList.map obstructionWeight).sum ∧
         3 ∣ ((n+2).primeFactorsList.map obstructionWeight).sum) := by
    intro n h1 h2 ⟨ha, hb, hc⟩
    have za := isZero_of_dvd (by omega) (by omega) ha
    have zb := isZero_of_dvd (by omega) (by omega) hb
    have zc := isZero_of_dvd (by omega) (by omega) hc
    set k := (n + 2) / 3
    have hk := checkMod3_ok 7844 1 k checkMod3_true (by omega) (by omega)
    unfold okMod3 at hk
    dsimp only at hk
    have hrem : n % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases hmod : n % 3
    · have hm : 3 * k = n := by omega
      have hlt : ¬(23532 ≤ n) := by omega
      rw [hm] at hk
      simp [za, zb, zc, hlt] at hk
    · have hm : 3 * k = n + 2 := by omega
      rw [hm] at hk
      have h1' : n + 2 - 1 = n + 1 := by omega
      have h2' : n + 2 - 2 = n := by omega
      rw [h1', h2'] at hk
      simp [za, zb, zc] at hk
    · have hm : 3 * k = n + 1 := by omega
      rw [hm] at hk
      have h1' : n + 1 - 1 = n := by omega
      have h2' : n + 1 + 1 = n + 2 := by omega
      rw [h1', h2'] at hk
      simp [za, zb, zc] at hk
  obtain ⟨p,hpB,hp,hd,u,hu,hpr⟩ := primes obstructionWeight 23533 B
  let : Fact p.Prime := ⟨hp⟩
  have vanishes {n : ℕ} (hn : 0 < n) (hs : n ≤ 23533) (hc : IsPowerResidue 3 p n) :
      3 ∣ (n.primeFactorsList.map obstructionWeight).sum := by
    obtain ⟨hnz,x,hx⟩ := hc
    have hx0 : x ≠ 0 := fun he => hnz (by simpa [he] using hx.symm)
    have hf := factor_character u obstructionWeight ((p-1)/3) n.primeFactorsList (fun q hq =>
      hpr q (Nat.prime_of_mem_primeFactorsList hq)
        ((Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hq)).trans hs))
    rw [Nat.prod_primeFactorsList hn.ne', ← hx, ← pow_mul, Nat.mul_div_cancel' hd,
      ZMod.pow_card_sub_one_eq_one hx0] at hf
    exact (hu.pow_eq_one_iff_dvd _).mp hf.symm
  refine ⟨p,hpB,hp,le_iInf₂ (fun n ⟨hn,hr⟩ => ?_)⟩
  suffices h : 23532 ≤ n by exact_mod_cast h
  by_contra! h
  exact obstruct n hn (by omega) ⟨vanishes hn (by omega) (by simpa using hr 0 (by decide)),
    vanishes (by omega) (by omega) (hr 1 (by decide)),
    vanishes (by omega) (by omega) (hr 2 (by decide))⟩

theorem main : H1 → H2 → type_of% @Erdos436.erdos_436.variants.three_three := by
  intro search primes
  rw [runLimsup,Filter.limsup_eq]
  apply le_antisymm
  · apply sInf_le
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_gt_atTop (23534 : ℕ)] with p hp hprime
    exact upper search hprime hp
  · apply le_sInf
    intro b hb
    have h : ∀ᶠ p in atTop, p.Prime → r 3 3 p ≤ b := eventually_inf_principal.mp hb
    obtain ⟨B,hB⟩ := eventually_atTop.mp h
    obtain ⟨p,hpB,hp,hr⟩ := lower primes B
    exact hr.trans (hB p hpB.le hp)

end OMA.R_Erdos436_erdos_436_variants_three_three_R1

namespace OMA.CubicTriples

private abbrev F := ZMod 3

private def Wins (w : ℕ → F) : Prop :=
  ∃ n ∈ Finset.Icc 1 23532,
    (n.primeFactorsList.map w).sum = 0 ∧
    ((n + 1).primeFactorsList.map w).sum = 0 ∧
    ((n + 2).primeFactorsList.map w).sum = 0

private def primeOf (i : ℕ) : ℕ :=
  ((0x3c77054b4e51b4651543d0d41d013ecf13bce9394e337cd331cc5304bf2d4b32b4a728c9d25c9522c8920c7f1c46d1ac67194611645313c4911c430f43b0d42f0ac290941f0741704c110340b01c0500c02 : ℕ) >>> (10 * i)) % 1024

private lemma primeOf_prime : ∀ i < 65, (primeOf i).Prime := by decide +kernel

private def maskOf (dom i : ℕ) : ℕ := (dom >>> (3 * i)) % 8
private def hasBit (dom i a : ℕ) : Bool := dom.testBit (3 * i + a)
private def forbid (dom i a : ℕ) : ℕ :=
  if dom.testBit (3 * i + a) then dom ^^^ (1 <<< (3 * i + a)) else dom
private def assign (dom i a : ℕ) : ℕ :=
  (forbid (forbid (forbid dom i 0) i 1) i 2) ||| (1 <<< (3 * i + a))

private def valOf (dom i : ℕ) : Option ℕ :=
  match maskOf dom i with
  | 1 => some 0
  | 2 => some 1
  | 4 => some 2
  | _ => none

private def AgreesDom (w : ℕ → F) (dom : ℕ) : Prop :=
  ∀ i < 65, dom.testBit (3 * i + (w (primeOf i)).val) = true

private def CoveredDom (dom : ℕ) : Prop := ∀ w, AgreesDom w dom → Wins w

private lemma testBit_mod8 (x a : ℕ) (ha : a < 3) :
    (x % 8).testBit a = x.testBit a := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl, Nat.testBit_mod_two_pow]
  simp [ha]

private lemma maskOf_zero_absurd {w : ℕ → F} {dom i : ℕ}
    (ha : AgreesDom w dom) (hi : i < 65) (hz : maskOf dom i = 0) : False := by
  have h1 := ha i hi
  have hv : (w (primeOf i)).val < 3 := (w (primeOf i)).val_lt
  have h2 : (maskOf dom i).testBit (w (primeOf i)).val = true := by
    unfold maskOf
    rw [testBit_mod8 _ _ hv, Nat.testBit_shiftRight]
    exact h1
  rw [hz] at h2
  simp at h2

private lemma valOf_ok {w : ℕ → F} {dom i v : ℕ}
    (ha : AgreesDom w dom) (hi : i < 65) (hv : valOf dom i = some v) :
    w (primeOf i) = (v : F) := by
  have h1 := ha i hi
  have hlt : (w (primeOf i)).val < 3 := (w (primeOf i)).val_lt
  have h2 : (maskOf dom i).testBit (w (primeOf i)).val = true := by
    unfold maskOf
    rw [testBit_mod8 _ _ hlt, Nat.testBit_shiftRight]
    exact h1
  have hv' : (w (primeOf i)).val = v := by
    unfold valOf at hv
    split at hv <;> simp at hv <;> subst hv <;> rename_i hm <;> rw [hm] at h2
    · interval_cases (w (primeOf i)).val <;> first | rfl | exact absurd h2 (by decide)
    · interval_cases (w (primeOf i)).val <;> first | rfl | exact absurd h2 (by decide)
    · interval_cases (w (primeOf i)).val <;> first | rfl | exact absurd h2 (by decide)
  have hcast : ((w (primeOf i)).val : F) = w (primeOf i) := ZMod.natCast_zmod_val _
  rw [← hcast, hv']

private lemma testBit_one_shiftLeft (k m : ℕ) :
    (1 <<< k).testBit m = decide (k = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma forbid_testBit_ne (dom i a j b : ℕ) (hne : 3 * j + b ≠ 3 * i + a) :
    (forbid dom i a).testBit (3 * j + b) = dom.testBit (3 * j + b) := by
  unfold forbid
  split_ifs
  · rw [Nat.testBit_xor, testBit_one_shiftLeft]
    have : decide (3 * i + a = 3 * j + b) = false := decide_eq_false (Ne.symm hne)
    simp [this]
  · rfl

private lemma forbid_agrees {w : ℕ → F} {dom i a : ℕ}
    (ha : AgreesDom w dom) (hlt : a < 3) (hne : (w (primeOf i)).val ≠ a) :
    AgreesDom w (forbid dom i a) := by
  intro j hj
  have hneq : 3 * j + (w (primeOf j)).val ≠ 3 * i + a := by
    have := (w (primeOf j)).val_lt
    intro h
    have hji : j = i := by omega
    subst hji; omega
  rw [forbid_testBit_ne dom i a j _ hneq]
  exact ha j hj

private lemma assign_agrees {w : ℕ → F} {dom i a : ℕ}
    (ha : AgreesDom w dom) (heq : (w (primeOf i)).val = a) :
    AgreesDom w (assign dom i a) := by
  intro j hj
  unfold assign
  rw [Nat.testBit_or, testBit_one_shiftLeft]
  by_cases hji : j = i
  · subst hji
    rw [heq]
    simp
  · have hltj : (w (primeOf j)).val < 3 := (w (primeOf j)).val_lt
    rw [forbid_testBit_ne _ _ _ _ _ (by omega),
        forbid_testBit_ne _ _ _ _ _ (by omega),
        forbid_testBit_ne _ _ _ _ _ (by omega),
        ha j hj]
    simp

private def sumAcc (w : ℕ → F) (fs : List (ℕ × ℕ)) : F :=
  (fs.map fun x => (x.2 : F) * w (primeOf x.1)).sum

private def divPrime : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, _ => (n, 0)
  | fuel + 1, n, p =>
    if n % p == 0 then
      let r := divPrime fuel (n / p) p
      (r.1, r.2 + 1)
    else (n, 0)

private lemma divPrime_ok (p : ℕ) (hp : p.Prime) :
    ∀ fuel n, 0 < n → 0 < (divPrime fuel n p).1 ∧ n = (divPrime fuel n p).1 * p ^ (divPrime fuel n p).2 := by
  intro fuel
  induction fuel with
  | zero => intro n hn; exact ⟨hn, by simp [divPrime]⟩
  | succ fuel ih =>
    intro n hn
    unfold divPrime
    dsimp only
    split_ifs with h
    · have hd : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      obtain ⟨h1, h2⟩ := ih (n / p) hpos
      refine ⟨h1, ?_⟩
      have hmul : n / p * p = n := Nat.div_mul_cancel hd
      set r := divPrime fuel (n / p) p
      calc n = n / p * p := hmul.symm
        _ = r.1 * p ^ r.2 * p := by rw [← h2]
        _ = r.1 * p ^ (r.2 + 1) := by ring
    · exact ⟨hn, by simp⟩

private lemma primeFactorsList_sum_mul_pow (w : ℕ → F) {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    ∀ c : ℕ, ((m * p ^ c).primeFactorsList.map w).sum = (m.primeFactorsList.map w).sum + (c : F) * w p := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : m * p ^ (c + 1) = (m * p ^ c) * p := by ring
    have hmp : m * p ^ c ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero c hp.ne_zero)
    rw [h1, ((Nat.perm_primeFactorsList_mul hmp hp.ne_zero).map w).sum_eq,
        List.map_append, List.sum_append, Nat.primeFactorsList_prime hp, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add, Nat.cast_one]
    ring

private def factorLoop : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, _, n, acc => if n == 1 then some acc else none
  | fuel + 1, i, n, acc =>
    if n == 1 then some acc
    else
      let p := primeOf i
      if n % p == 0 then
        let r := divPrime 15 (n / p) p
        let c := (r.2 + 1) % 3
        factorLoop fuel (i + 1) r.1 (if c == 0 then acc else (i, c) :: acc)
      else factorLoop fuel (i + 1) n acc

private def FacOk (fs : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ fs, x.1 < 65 ∧ (x.2 = 1 ∨ x.2 = 2)

private lemma factorLoop_ok (w : ℕ → F) :
    ∀ fuel i n acc res, 0 < n → i + fuel ≤ 65 → FacOk acc →
      factorLoop fuel i n acc = some res →
      (n.primeFactorsList.map w).sum + sumAcc w acc = sumAcc w res ∧ FacOk res := by
  intro fuel
  induction fuel with
  | zero =>
    intro i n acc res _ _ hacc h
    unfold factorLoop at h
    by_cases hn : (n == 1) = true
    · simp only [hn, ↓reduceIte, Option.some.injEq] at h
      have hn1 : n = 1 := by simpa using hn
      subst hn1; subst h; simp [hacc]
    · simp [hn] at h
  | succ fuel ih =>
    intro i n acc res hn hle hacc h
    unfold factorLoop at h
    dsimp only at h
    by_cases hn1 : (n == 1) = true
    · rw [if_pos hn1] at h
      simp only [Option.some.injEq] at h
      have hn' : n = 1 := by simpa using hn1
      subst hn'; subst h; simp [hacc]
    · rw [if_neg hn1] at h
      by_cases hd : (n % primeOf i == 0) = true
      · rw [if_pos hd] at h
        have hi65 : i < 65 := by omega
        have hp : (primeOf i).Prime := primeOf_prime i hi65
        have hdvd : primeOf i ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hd)
        have hpos : 0 < n / primeOf i := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
        obtain ⟨hr1, hr2⟩ := divPrime_ok (primeOf i) hp 15 (n / primeOf i) hpos
        set r := divPrime 15 (n / primeOf i) (primeOf i)
        have hneq : n = r.1 * (primeOf i) ^ (r.2 + 1) := by
          calc n = n / primeOf i * primeOf i := (Nat.div_mul_cancel hdvd).symm
            _ = r.1 * (primeOf i) ^ r.2 * primeOf i := by rw [← hr2]
            _ = r.1 * (primeOf i) ^ (r.2 + 1) := by ring
        have hsum : (n.primeFactorsList.map w).sum =
            (r.1.primeFactorsList.map w).sum + ((r.2 + 1 : ℕ) : F) * w (primeOf i) := by
          rw [hneq, primeFactorsList_sum_mul_pow w hr1 hp]
        set c := (r.2 + 1) % 3
        have hmod : ((r.2 + 1 : ℕ) : F) = (c : F) := (ZMod.natCast_mod _ 3).symm
        rw [hmod] at hsum
        by_cases hc0 : (c == 0) = true
        · rw [if_pos hc0] at h
          have hc0' : c = 0 := by simpa using hc0
          obtain ⟨hs, hf⟩ := ih (i + 1) r.1 acc res hr1 (by omega) hacc h
          refine ⟨?_, hf⟩
          rw [hsum, hc0', Nat.cast_zero, zero_mul, add_zero]
          exact hs
        · rw [if_neg hc0] at h
          have hcne : c ≠ 0 := by simpa using hc0
          have hclt : c < 3 := Nat.mod_lt _ (by decide)
          have hacc' : FacOk ((i, c) :: acc) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨hi65, by omega⟩
            · exact hacc x hx
          obtain ⟨hs, hf⟩ := ih (i + 1) r.1 ((i, c) :: acc) res hr1 (by omega) hacc' h
          refine ⟨?_, hf⟩
          rw [hsum, ← hs]
          simp only [sumAcc, List.map_cons, List.sum_cons]
          ring
      · rw [if_neg hd] at h
        exact ih (i + 1) n acc res hn (by omega) hacc h

private def factorNum (n : ℕ) : Option (List (ℕ × ℕ)) :=
  factorLoop 65 0 n []

private structure TripleFac where
  n : ℕ
  f0 : List (ℕ × ℕ)
  f1 : List (ℕ × ℕ)
  f2 : List (ℕ × ℕ)

private def TripleOk (t : TripleFac) : Prop :=
  1 ≤ t.n ∧ t.n ≤ 23532 ∧ FacOk t.f0 ∧ FacOk t.f1 ∧ FacOk t.f2 ∧
  ∀ w : ℕ → F,
    (t.n.primeFactorsList.map w).sum = sumAcc w t.f0 ∧
    ((t.n + 1).primeFactorsList.map w).sum = sumAcc w t.f1 ∧
    ((t.n + 2).primeFactorsList.map w).sum = sumAcc w t.f2

private def mkTriple (n : ℕ) : Option TripleFac :=
  if 1 ≤ n ∧ n ≤ 23532 then
    match factorNum n, factorNum (n + 1), factorNum (n + 2) with
    | some f0, some f1, some f2 => some ⟨n, f0, f1, f2⟩
    | _, _, _ => none
  else none

private lemma mkTriple_ok {n : ℕ} {t : TripleFac} (h : mkTriple n = some t) : TripleOk t := by
  unfold mkTriple at h
  by_cases hb : 1 ≤ n ∧ n ≤ 23532
  · rw [if_pos hb] at h
    cases h0 : factorNum n with
    | none => simp [h0] at h
    | some f0 =>
      cases h1 : factorNum (n + 1) with
      | none => simp [h0, h1] at h
      | some f1 =>
        cases h2 : factorNum (n + 2) with
        | none => simp [h0, h1, h2] at h
        | some f2 =>
          simp only [h0, h1, h2, Option.some.injEq] at h
          subst h
          have ha0 := fun w => factorLoop_ok w 65 0 n [] f0 (by omega) (by omega) (by simp [FacOk]) h0
          have ha1 := fun w => factorLoop_ok w 65 0 (n + 1) [] f1 (by omega) (by omega) (by simp [FacOk]) h1
          have ha2 := fun w => factorLoop_ok w 65 0 (n + 2) [] f2 (by omega) (by omega) (by simp [FacOk]) h2
          refine ⟨hb.1, hb.2, (ha0 0).2, (ha1 0).2, (ha2 0).2, fun w => ⟨?_, ?_, ?_⟩⟩
          · simpa [sumAcc] using (ha0 w).1
          · simpa [sumAcc] using (ha1 w).1
          · simpa [sumAcc] using (ha2 w).1
  · simp [hb] at h

private def unpackWord : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, w, acc => unpackWord k (w >>> 15) ((w % 32768) :: acc)

private def unpackTriples : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | rem, w :: ws, acc =>
    let take := min rem 40
    unpackTriples (rem - take) ws (unpackWord take w acc)

private def mapM_mkTriple : List ℕ → Option (List TripleFac)
  | [] => some []
  | n :: ns =>
    match mkTriple n, mapM_mkTriple ns with
    | some t, some ts => some (t :: ts)
    | _, _ => none

private lemma mapM_mkTriple_ok : ∀ ns ts, mapM_mkTriple ns = some ts → ∀ t ∈ ts, TripleOk t := by
  intro ns
  induction ns with
  | nil => intro ts h; simp [mapM_mkTriple] at h; subst h; simp
  | cons n ns ih =>
    intro ts h
    unfold mapM_mkTriple at h
    cases h1 : mkTriple n with
    | none => simp [h1] at h
    | some t =>
      cases h2 : mapM_mkTriple ns with
      | none => simp [h1, h2] at h
      | some rest =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact mkTriple_ok h1
        · exact ih rest h2 x hx

private inductive BTree (α : Type)
  | nil
  | leaf (x : α)
  | branch (l r : BTree α)

private def BTree.All (P : α → Prop) : BTree α → Prop
  | .nil => True
  | .leaf x => P x
  | .branch l r => All P l ∧ All P r

private def BTree.build : ℕ → List α → BTree α × List α
  | 0, x :: xs => (.leaf x, xs)
  | 0, [] => (.nil, [])
  | d + 1, xs =>
    let p1 := build d xs
    let p2 := build d p1.2
    (.branch p1.1 p2.1, p2.2)

private lemma BTree.build_ok {α : Type} (P : α → Prop) :
    ∀ d xs, (∀ x ∈ xs, P x) → (BTree.build d xs).1.All P ∧ ∀ x ∈ (BTree.build d xs).2, P x := by
  intro d
  induction d with
  | zero =>
    intro xs h
    cases xs with
    | nil => simp [BTree.build, BTree.All]
    | cons x xs => exact ⟨h x (by simp), fun y hy => h y (by simp [BTree.build] at hy; exact List.mem_cons_of_mem x hy)⟩
  | succ d ih =>
    intro xs h
    obtain ⟨hl, hxs1⟩ := ih xs h
    obtain ⟨hr, hxs2⟩ := ih (BTree.build d xs).2 hxs1
    exact ⟨⟨hl, hr⟩, hxs2⟩

private def BTree.get : ℕ → BTree α → ℕ → Option α
  | _, .nil, _ => none
  | _, .leaf x, _ => some x
  | 0, .branch _ _, _ => none
  | d + 1, .branch l r, i =>
    if (i >>> d) % 2 == 0 then get d l i else get d r i

private lemma BTree.get_ok {α : Type} {P : α → Prop} :
    ∀ d (t : BTree α) i x, t.All P → t.get d i = some x → P x := by
  intro d
  induction d with
  | zero =>
    intro t i x ht hg
    cases t with
    | nil => simp [BTree.get] at hg
    | leaf y => simp [BTree.get] at hg; subst hg; exact ht
    | branch _ _ => simp [BTree.get] at hg
  | succ d ih =>
    intro t i x ht hg
    cases t with
    | nil => simp [BTree.get] at hg
    | leaf y => simp [BTree.get] at hg; subst hg; exact ht
    | branch l r =>
      unfold BTree.get at hg
      split_ifs at hg
      · exact ih l i x ht.1 hg
      · exact ih r i x ht.2 hg

private inductive EvalRes
  | zero
  | one (i m s : ℕ)
  | other

private def evalFacAux (dom : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → EvalRes
  | [], unks, ui, um, s =>
    if unks == 0 then if s == 0 then .zero else .other
    else .one ui um s
  | (i, m) :: rest, unks, ui, um, s =>
    match valOf dom i with
    | some v => evalFacAux dom rest unks ui um ((s + m * v) % 3)
    | none => if unks == 0 then evalFacAux dom rest 1 i m s else .other

private def evalFac (dom : ℕ) (fs : List (ℕ × ℕ)) : EvalRes :=
  evalFacAux dom fs 0 0 0 0

private lemma evalFacAux_ok {w : ℕ → F} {dom : ℕ} (ha : AgreesDom w dom) :
    ∀ fs unks ui um s, FacOk fs → s < 3 →
      (unks = 0 ∨ (unks = 1 ∧ ui < 65 ∧ (um = 1 ∨ um = 2))) →
      (evalFacAux dom fs unks ui um s = .zero → unks = 0 ∧ (s : F) + sumAcc w fs = 0) ∧
      (∀ i m s', evalFacAux dom fs unks ui um s = .one i m s' →
        i < 65 ∧ (m = 1 ∨ m = 2) ∧ s' < 3 ∧
        (if unks = 0 then (s : F) + sumAcc w fs = (s' : F) + (m : F) * w (primeOf i)
         else i = ui ∧ m = um ∧ (s : F) + sumAcc w fs = (s' : F))) := by
  intro fs
  induction fs with
  | nil =>
    intro unks ui um s _ hs hu
    constructor
    · intro h
      unfold evalFacAux at h
      by_cases h1 : (unks == 0) = true
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : (s == 0) = true
        · have hu0 : unks = 0 := by simpa using h1
          have hs0 : s = 0 := by simpa using h2
          exact ⟨hu0, by simp [hs0, sumAcc]⟩
        · simp [h2] at h
      · simp [h1] at h
    · intro i m s' h
      unfold evalFacAux at h
      by_cases h1 : (unks == 0) = true
      · rw [if_pos h1] at h
        by_cases h2 : (s == 0) = true <;> simp [h2] at h
      · rw [if_neg h1] at h
        simp only [EvalRes.one.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases hu with h0 | ⟨h1', hui, hum⟩
        · exact absurd (by simp [h0]) h1
        · exact ⟨hui, hum, hs, by simp [h1', sumAcc]⟩
  | cons hd rest ih =>
    rcases hd with ⟨j, k⟩
    intro unks ui um s hfac hs hu
    have hjk := hfac (j, k) (by simp)
    have hrest : FacOk rest := fun x hx => hfac x (by simp [hx])
    unfold evalFacAux
    cases hv : valOf dom j with
    | some v =>
      have hwj : w (primeOf j) = (v : F) := valOf_ok ha hjk.1 hv
      have hmod : (((s + k * v) % 3 : ℕ) : F) = (s : F) + (k : F) * w (primeOf j) := by
        rw [ZMod.natCast_mod, hwj]; push_cast; rfl
      obtain ⟨hz, ho⟩ := ih unks ui um ((s + k * v) % 3) hrest (Nat.mod_lt _ (by decide)) hu
      constructor
      · intro h
        obtain ⟨hu0, heq⟩ := hz h
        refine ⟨hu0, ?_⟩
        rw [hmod] at heq
        simpa [sumAcc, add_assoc] using heq
      · intro i m s' h
        obtain ⟨hi, hm, hs', heq⟩ := ho i m s' h
        refine ⟨hi, hm, hs', ?_⟩
        rw [hmod] at heq
        split_ifs at heq ⊢
        · simpa [sumAcc, add_assoc] using heq
        · exact ⟨heq.1, heq.2.1, by simpa [sumAcc, add_assoc] using heq.2.2⟩
    | none =>
      by_cases h0 : (unks == 0) = true
      · simp only [h0, ↓reduceIte]
        have hu0 : unks = 0 := by simpa using h0
        obtain ⟨hz, ho⟩ := ih 1 j k s hrest hs (Or.inr ⟨rfl, hjk.1, hjk.2⟩)
        constructor
        · intro h
          have := (hz h).1
          omega
        · intro i m s' h
          obtain ⟨hi, hm, hs', heq⟩ := ho i m s' h
          simp only [one_ne_zero, ↓reduceIte] at heq
          obtain ⟨rfl, rfl, hsum⟩ := heq
          refine ⟨hi, hm, hs', ?_⟩
          simp only [hu0, ↓reduceIte, sumAcc, List.map_cons, List.sum_cons] at hsum ⊢
          linear_combination hsum
      · rw [if_neg h0]
        exact ⟨fun h => by simp at h, fun _ _ _ h => by simp at h⟩

private inductive StepRes
  | closed
  | cont (dom : ℕ)
  | fail

private def applyOne (dom i m s : ℕ) : StepRes :=
  let a := ((3 - s) % 3 * m) % 3
  let dom2 := forbid dom i a
  if maskOf dom2 i == 0 then .closed else .cont dom2

private lemma cancel_mod3 :
    ∀ s : ℕ, s < 3 → ∀ m : ℕ, m < 3 → m ≠ 0 →
      ((s : F) + (m : F) * ((((3 - s) % 3 * m) % 3 : ℕ) : F)) = 0 := by decide

private lemma applyOne_ok {dom i m s : ℕ} (hi : i < 65) (hm : m = 1 ∨ m = 2) (hs : s < 3)
    (hw : ∀ w, AgreesDom w dom → (s : F) + (m : F) * w (primeOf i) = 0 → Wins w) :
    (applyOne dom i m s = .closed → CoveredDom dom) ∧
    (∀ dom2, applyOne dom i m s = .cont dom2 → CoveredDom dom2 → CoveredDom dom) := by
  set a := ((3 - s) % 3 * m) % 3
  have ha_lt : a < 3 := Nat.mod_lt _ (by decide)
  have hval_win : ∀ w, AgreesDom w dom → (w (primeOf i)).val = a → Wins w := by
    intro w hag hva
    apply hw w hag
    have hc := cancel_mod3 s hs m (by omega) (by omega)
    have hcast : (a : F) = w (primeOf i) := by rw [← hva, ZMod.natCast_zmod_val]
    rw [← hcast]
    exact hc
  constructor
  · intro h w hag
    unfold applyOne at h
    dsimp only at h
    change (if maskOf (forbid dom i a) i == 0 then StepRes.closed else StepRes.cont (forbid dom i a)) = .closed at h
    by_cases hz : (maskOf (forbid dom i a) i == 0) = true
    · by_cases hva : (w (primeOf i)).val = a
      · exact hval_win w hag hva
      · exact False.elim (maskOf_zero_absurd (forbid_agrees hag ha_lt hva) hi (beq_iff_eq.mp hz))
    · simp [hz] at h
  · intro dom2 h hcov w hag
    unfold applyOne at h
    dsimp only at h
    change (if maskOf (forbid dom i a) i == 0 then StepRes.closed else StepRes.cont (forbid dom i a)) = .cont dom2 at h
    by_cases hz : (maskOf (forbid dom i a) i == 0) = true
    · simp [hz] at h
    · rw [if_neg hz] at h
      simp only [StepRes.cont.injEq] at h
      subst h
      by_cases hva : (w (primeOf i)).val = a
      · exact hval_win w hag hva
      · exact hcov w (forbid_agrees hag ha_lt hva)

private def stepTriple (dom : ℕ) (t : TripleFac) : StepRes :=
  match evalFac dom t.f0, evalFac dom t.f1, evalFac dom t.f2 with
  | .zero, .zero, .zero => .closed
  | .one i m s, .zero, .zero => applyOne dom i m s
  | .zero, .one i m s, .zero => applyOne dom i m s
  | .zero, .zero, .one i m s => applyOne dom i m s
  | _, _, _ => .fail

private lemma stepOne_ok {dom : ℕ} {f : List (ℕ × ℕ)} {i m s : ℕ}
    (hf : FacOk f) (he : evalFac dom f = .one i m s)
    (hw : ∀ w, AgreesDom w dom → sumAcc w f = 0 → Wins w) :
    (applyOne dom i m s = .closed → CoveredDom dom) ∧
    (∀ dom2, applyOne dom i m s = .cont dom2 → CoveredDom dom2 → CoveredDom dom) := by
  have haux : ∀ w, AgreesDom w dom → i < 65 ∧ (m = 1 ∨ m = 2) ∧ s < 3 ∧
      sumAcc w f = (s : F) + (m : F) * w (primeOf i) := by
    intro w hag
    obtain ⟨hi, hm, hs, hsum⟩ := (evalFacAux_ok hag f 0 0 0 0 hf (by decide) (Or.inl rfl)).2 i m s he
    exact ⟨hi, hm, hs, by simpa using hsum⟩
  exact ⟨fun h w hag =>
    let ⟨hi, hm, hs, _⟩ := haux w hag
    (applyOne_ok hi hm hs fun w' hag' heq => hw w' hag' ((haux w' hag').2.2.2.trans heq)).1 h w hag,
    fun dom2 h hcov w hag =>
    let ⟨hi, hm, hs, _⟩ := haux w hag
    (applyOne_ok hi hm hs fun w' hag' heq => hw w' hag' ((haux w' hag').2.2.2.trans heq)).2 dom2 h hcov w hag⟩

private lemma evalZero_ok {w : ℕ → F} {dom : ℕ} {f : List (ℕ × ℕ)}
    (hag : AgreesDom w dom) (hf : FacOk f) (he : evalFac dom f = .zero) : sumAcc w f = 0 := by
  simpa using ((evalFacAux_ok hag f 0 0 0 0 hf (by decide) (Or.inl rfl)).1 he).2

private lemma stepTriple_ok {dom : ℕ} {t : TripleFac} (ht : TripleOk t) :
    (stepTriple dom t = .closed → CoveredDom dom) ∧
    (∀ dom2, stepTriple dom t = .cont dom2 → CoveredDom dom2 → CoveredDom dom) := by
  obtain ⟨hn1, hn2, hf0, hf1, hf2, hsum⟩ := ht
  have mkWin : ∀ w, sumAcc w t.f0 = 0 → sumAcc w t.f1 = 0 → sumAcc w t.f2 = 0 → Wins w := by
    intro w h0 h1 h2
    obtain ⟨s0, s1, s2⟩ := hsum w
    exact ⟨t.n, Finset.mem_Icc.mpr ⟨hn1, hn2⟩, s0.trans h0, s1.trans h1, s2.trans h2⟩
  unfold stepTriple
  cases e0 : evalFac dom t.f0 with
  | zero =>
    cases e1 : evalFac dom t.f1 with
    | zero =>
      cases e2 : evalFac dom t.f2 with
      | zero => exact ⟨fun _ w hag => mkWin w (evalZero_ok hag hf0 e0) (evalZero_ok hag hf1 e1) (evalZero_ok hag hf2 e2), fun _ h => by simp at h⟩
      | one i m s => exact stepOne_ok hf2 e2 fun w hag h2 => mkWin w (evalZero_ok hag hf0 e0) (evalZero_ok hag hf1 e1) h2
      | other => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | one i m s =>
      cases e2 : evalFac dom t.f2 with
      | zero => exact stepOne_ok hf1 e1 fun w hag h1 => mkWin w (evalZero_ok hag hf0 e0) h1 (evalZero_ok hag hf2 e2)
      | _ => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | other => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
  | one i m s =>
    cases e1 : evalFac dom t.f1 with
    | zero =>
      cases e2 : evalFac dom t.f2 with
      | zero => exact stepOne_ok hf0 e0 fun w hag h0 => mkWin w h0 (evalZero_ok hag hf1 e1) (evalZero_ok hag hf2 e2)
      | _ => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
    | _ => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩
  | other => exact ⟨fun h => by simp at h, fun _ h => by simp at h⟩

private structure BitStream where
  cur : ℕ
  left : ℕ
  words : List ℕ

private def readBits (k : ℕ) (st : BitStream) : ℕ × BitStream :=
  if k ≤ st.left then
    (st.cur % (1 <<< k), ⟨st.cur >>> k, st.left - k, st.words⟩)
  else
    match st.words with
    | [] => (st.cur % (1 <<< k), ⟨st.cur >>> k, 0, []⟩)
    | w :: ws =>
      let c := st.cur + (w <<< st.left)
      let l := st.left + 512
      (c % (1 <<< k), ⟨c >>> k, l - k, ws⟩)

private lemma readBits_lt (k : ℕ) (st : BitStream) : (readBits k st).1 < 1 <<< k := by
  unfold readBits
  split_ifs
  · exact Nat.mod_lt _ (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos k)
  · cases st.words <;> exact Nat.mod_lt _ (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.two_pow_pos k)

private def readTid (st : BitStream) : ℕ × BitStream :=
  let r1 := readBits 1 st
  if r1.1 == 0 then
    readBits 6 r1.2
  else
    let r2 := readBits 1 r1.2
    if r2.1 == 0 then
      let rx := readBits 8 r2.2
      (64 + rx.1, rx.2)
    else
      let rx := readBits 11 r2.2
      (320 + rx.1, rx.2)

private def checkStream (tbl : BTree TripleFac) : ℕ → ℕ → BitStream → Option BitStream
  | 0, _, _ => none
  | fuel + 1, dom, st =>
    let r0 := readBits 1 st
    if r0.1 == 0 then
      let rp := readBits 6 r0.2
      let p := rp.1 + 1
      let st0 := if hasBit dom p 0 then checkStream tbl fuel (assign dom p 0) rp.2 else some rp.2
      match st0 with
      | none => none
      | some s1 =>
        let st1 := if hasBit dom p 1 then checkStream tbl fuel (assign dom p 1) s1 else some s1
        match st1 with
        | none => none
        | some s2 =>
          if hasBit dom p 2 then checkStream tbl fuel (assign dom p 2) s2 else some s2
    else
      let rtid := readTid r0.2
      match tbl.get 11 rtid.1 with
      | none => none
      | some t =>
        match stepTriple dom t with
        | .closed => some rtid.2
        | .cont dom2 => checkStream tbl fuel dom2 rtid.2
        | .fail => none

private lemma checkStream_ok (tbl : BTree TripleFac) (htbl : tbl.All TripleOk) :
    ∀ fuel dom st st', checkStream tbl fuel dom st = some st' → CoveredDom dom := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkStream] at h
  | succ fuel ih =>
    intro dom st st' h
    unfold checkStream at h
    dsimp only at h
    by_cases hbr : ((readBits 1 st).1 == 0) = true
    · simp only [hbr, ↓reduceIte] at h
      set rp := readBits 6 (readBits 1 st).2
      set p := rp.1 + 1
      have hp65 : p < 65 := by
        have hrp : rp.1 < 1 <<< 6 := readBits_lt 6 (readBits 1 st).2
        have : 1 <<< 6 = 64 := by decide
        omega
      cases h0 : (if hasBit dom p 0 then checkStream tbl fuel (assign dom p 0) rp.2 else some rp.2) with
      | none => simp [h0] at h
      | some s1 =>
        simp only [h0] at h
        cases h1 : (if hasBit dom p 1 then checkStream tbl fuel (assign dom p 1) s1 else some s1) with
        | none => simp [h1] at h
        | some s2 =>
          simp only [h1] at h
          intro w hag
          have hbit : hasBit dom p (w (primeOf p)).val = true := hag p hp65
          have hlt : (w (primeOf p)).val < 3 := (w (primeOf p)).val_lt
          interval_cases hv : (w (primeOf p)).val
          · simp only [hbit, ↓reduceIte] at h0
            exact ih _ _ _ h0 w (assign_agrees hag hv)
          · simp only [hbit, ↓reduceIte] at h1
            exact ih _ _ _ h1 w (assign_agrees hag hv)
          · simp only [hbit, ↓reduceIte] at h
            exact ih _ _ _ h w (assign_agrees hag hv)
    · simp only [hbr] at h
      cases hg : tbl.get 11 (readTid (readBits 1 st).2).1 with
      | none => simp [hg] at h
      | some t =>
        simp only [hg] at h
        have ht : TripleOk t := BTree.get_ok 11 tbl _ t htbl hg
        cases hs : stepTriple dom t with
        | closed => exact (stepTriple_ok ht).1 hs
        | cont dom2 =>
          simp only [hs] at h
          exact (stepTriple_ok ht).2 dom2 hs (ih _ _ _ h)
        | fail => simp [hs] at h

private def initDom : ℕ := (1 <<< 195) - 1
private def dom1 : ℕ := assign (assign initDom 0 0) 1 1
private def dom2 : ℕ := assign initDom 0 1
private def tripleWords : List ℕ := [0x508042016c81860c06016c06e097200ea0b600ff811d00e401501134ce300920f700ab06a409f417b85b600b91ffc01ecde002c903fc055d7c344a80fa014cc06bc4a72d8c0f9c2990155,0x1c521c3013e0020132047d83ef003aa7103c78230055f020605e024f834d15600100645897e081445c005d08fb009608bc25201ed06c6026441d05ef2954d5e01ff07e70b46027c0ed85b0,0x5a091c15f004a02041acc042820f11ec427c0cb04360790a9fc443883b142e089532400730bac032c450009a005602a80f6048303dc08b817206800260036c2a9bf2898bc1ff804c002c,0x1584235001f840b0d8000d0f7001d4003e10a0a54831e015c011018601b803c002a401a84980290cff80088cc20da804701b483c009f25fe001280d8032a024804883ff138666c8992024c,0xa93403d4b51805e07b44d0003b015e00ee0c9001900ea687e01740b90297691c018c22802100d22013803400af595c0b7c0958b207ec02354090812058281001acb01da019e09bc1448784,0x2b781e4025c023e0c7c2d209ed022036bc56a865801122bf009f83250ade07d001b8100064f2e005bfc04f0860004e3ffc0544de50098067809f01430424084475e13d20bda02e182b0738,0x16d60650bb05b4d5f0e01582c59d8f10848f2c02d0015141cb6300b80a2717e510c40389aca02d60210043031f2d290a680fd00531d7b2c6c1cdb8c654fc3cb94c0591e01ac050001c82f2,0x13d8015c02a80522cca2528024072005d841500f201e303840718021028801683c8805d80b63008a68803c935f11ca1640ad595d41acc1ed809f84d714d0069c04a0080420016904d004d8,0x27a234d00680262011e3a3064500e617a06b6d4bdcb8f09f004105a48f4007080da83c78f49023c0d481580126004c049c35f821a1f78019c3ae81420594724851f1d000afc0548192c4a6,0x14817d00d601b3012c3cb40f7ac6e119c01d003856520426085002f804d21124440457886e0af80ab02b0086123f0496400c88432a5e4ce05e0053506ca14f8170005c04fa02dc13d8ddf,0x16a4c86434f0109070604a58a31b1106a22ba4ddd0ab14e7619c81b2011f62d01ab81bf834f069c6f885a503b014d42eb040483db14d2058c06f00c202ec02f06e7060e136610806fb8306,0x3b211000460e8b1ce5003e80a3595122406a40c9870d310d095c0580da8869236706ca817119b092400651a084f691cfcd230c5748c619800721a8097d6205918fa36764f00ebc5b100fe,0x29a00949d6c12c576008660907829eb3b00aa027a915c005486c110880330ec400e0262058c098400f0022aa7d116e0160164260044dc01847e70fbe092001a82e1006d3f7a081003e81f8,0x239800848fbacec085e10dc00e9210244016d8917125a24f4ac402d115622a9612e4a7f84d954d015f499180140024003c27b051d00169af9442800a5c091fe04c883c1907405a537f216a,0x61b02feaae807c00f01ba0037806c2dfccd900330064068001881ab31470d4a0166b36d84d61121a4034786882c14c07c021803e20ed636801ba45c21980fd8ae98403082600a52c18028,0x1ee82f407b0b7f173e03c40770c1e01d8e7886150c480fe209ccd3f8c640520038066aa1881a440a64ca737c69e3864027ef8e40012ed8b80498090011c5f3c75302d02f760228b8da2ff,0x13687a9cf0789ae3d0479100ce94821565519c0d04209030e25a04b381a8139675900b601b2149e051009a1c6203b8fffc2a30111041b251cff84a9702148162573810101fe089c07c0230,0x7bc0044cdaf8ad4022c045c55f27303e0c1514095012c37c670dc5461c4638b300423a9406a0282239a03f1cca1482732c51fc5438a3074600a98164141a74c40d59d5f12260600f680181,0x53031a8632b7ff18b1342013a4c5d04e06af1c3b20f304b6302012d4bea758003c8d744b6875946bd05c70242108e08d8d7a8229763022844513d000218805858f9b2a16166d41edb8af8,0x1d3e894c163875e44a40afc04d8e2801406078c2b00a701561dd0f1f02ae9f2e02c805f4f301b28364cc938d736ea00a686a50d4801881ea0cb100c601901ec80664ec39c4e691406d00dd,0x48440efc82ca3b746fc0e88b0b1014b1061a687f830ae2d0c3f881bc8350067ecae403496a41f11561918f231d0dce1ba437c07000102d1d8043871a2e8ad65076f0721a6dd4c0839f35ba,0x9bc130c00b059625b0127800b92bb25744a2424b85a800344909594922d56feb0e800dac844bc810a88e70604237e46b0ab7002200460090894041e496e00c487c84015b1c00d884b1481,0x2b3e56188ce12d72a984ba0aa515332640544899114f826ec536ca06940e283c5118a2f147eb7d8001cc7f94760230a0b4a55a6a129ac4f6c004000db5644e58a79a6a026bc15b8009aa67,0x1c8a5f98bee97d81d4a3b58bd597a02f123be8baf8f011e1e3d287aa8f602dfa5b407b096b01f123f6c7f08fe31fca5908b0e102c2096580082a908821c85748ae391112b5a56b088d112f,0x177c6b705df8c1f187031346270c7c195e68a0d139a09199867c0cef99de19ae6694cc20d071abc6534ca10d8f320e37746ef18f6316062bcc5718921be061e0707983c303e3868c080e23,0x12d87a584b68973130c26c8f0209df3b1a75944f009e53a9e75384f90006144673485200a4214b429ac5388a76151c70005520aa637c26f0455b8ac615aa2bf05850b0d363c2d045b38b8f,0xdac8c7118d870e0eb61d703b4076f442088190ef21c80eea1e143d787dd42a8854c404080b419c2155040a066115c805c45888b63fde7f204639f933ee47d70f9b1f12119e234c49f1ec2,0x50109f782a3a7a44f3015302a705520ab015782b0a6984d2e15c1323a62e0b4017e12f1861c4af094a031624b60cb0923d234065c0cbe90d8330a3fc0cd68ee0337a3800ce21b2036706d5,0x808b6296bb042e086210ed641845708d811b96022bd5571c121d5a204880932ac3d5861480556a126825584b754de13742712a66544c139027b852252a4a4b1484a908515814ad4298536,0x65ecce598cb30a65decb0819c0343649cc8841a631b663240d9d8b1037806fcc4cd88db100070cc2701c9b05e075cc0801da2fbc5f3c0ee81e12f475e72bab971d83c45bfcb7f41e32d8d,0x73ee0971ca838de04c0e1dc130b87570d8e0f9c0db81a701c0a3814e82a66e6cdbb5b3802c66c00d7a9ae702cb05a80be817d83076a28d43da7b830b062e0c8da1a343368640cb99f9b3df,0x84ea06080ce41b38202067c0da01bc80ae07280ec01e17feeff81fc281e27e5207a1f5d3e9d7bfc07e410abd7f7a9cf51810bbc077722eda410c823404880935d64024e7568e991d11b9f8,0x1e003cc07a00fa020e043e51f0110927124b249149200237208c09147c0025a04be38147008d991a1a2fe81478a8405300a6816202d11232219016a88410ff61a50177862005f213d4279,0xd601fea8fd4d20104020ea270088011602369605294a3d5473a8c85158a1ff431680a809d01593e7e7ce80ad0182030c066ce929c50033a6f300d29b30038a68380e501d003ae60100ed,0x2ae4b6be0030007001eb36f65c8017590600760118023d847ae9d5ac8028d655aca60182b0cd618]
private def stream1Words : List ℕ := [0x7cc98fc92d04fc6449888c8fb2c41fed629ad92fef47a16e893980e04c3c7bf65a1abbe3616fa781d701197b22382c7006205771f620f750570d087a1de88f84,0x5b826f8ad6daca2bf4722f8e9980eeba15b816eb20a0dbfdb36bcb27723d18738dc7b7095e61813b901ddaaf395d4af0f7c0c72ade31a76e02f8c8fb2e09867f,0xf826327875e3f7978e3c7a2bae656c345045e0a6ba3fa5d3943e0fbd730c7fb59d3a50d141cbdeac8c0a1f040496e3207b2c55f26bd35f811c78f3cbc45f3a61,0x59ec0ef4a645f7c6c434511ce12fceb66668dd4610ae2abae859fcad6e71cbcfa745601fca98898e4db97cee87f2b1efc00ff4742f958e5e05ba2b1d0ecb479,0x83ef12c9872e7d9af33bd7bf78bda271dbc1bfa06523a2639a1e5cd81887f12c7476e39f64bb4ea98bbf146fecd8a8a32114dc1bf8f643b8fae28c04f4b604cd,0x2dd158e7bddc1f43ff19a1ce7cb8ace54f830e06bd83026402cf6c78a422232da37769ee9a77e7578c5e51f874e007f337e624d357035db9f09fca0f392456f,0xbca3fa96fcf998933130bfb9d4b392408ba34e54c6559735dc63b225279391b1d5e5e11f537cb97573d31f363c99f0ffdbd97b595c43fc86622027f1b9f55ec3,0x6d3f0945f36ffdd4bad672077dfb3cd97987e7fbef3a6614f86319bb02668a078f225a96c7d7390b3fa9daae90ee74c29f0defad8c8be8a10601d7550141113a,0x8f46c9970b3cd6b5cdb42760ee4e60404fb92011fbe33760eef615a13185f841277c7da24c13f0a7d34cd09800e79fa7ae4a3b22e5bbad5eac7a36e1fbc735c6,0xc08dee7248f373773a3a38a675b68cdc426e5d5f00dc8b7131e8dafba4712d1da2b6531919d677d027479c68f0eff91f08d1f92c704fe9b383febcf922e68789,0x19f46c0985ce8ed15d8b28cbe3af94ae50f83ee3acd4b501a1be24ea1b4b1c62917f107c298ea61ee9394eec350ce98e3ff752c9e73c624c0378e63b39a3e26b,0xce82aeb8c02f675c7582aeb8c02f157d79933204ec4d94980f1de1c896995e527b4b3fdc1d816e8ac4d8e3b19114b6c4056e11782b7b3c7b8c398a8eb5a9f79a,0x9d2e7dd650fb5bd97ba9678cc51af361c1d985f90c4db298926bfc72f00fe1dc8aeae5ef89b3c62afc2b6a6bcc9983fff0c737b372a2a53baf307ffe1816e1bb,0xeaec31e2a2821ecdf83fe3178ffe56fc4b14e7f8afe007d8b28afe8ac749982ae3a399dda88ee37b782132a017a7dfb0ea5ae32a7db90f75b3b5d2e3c44ba728,0xe2209daa30b9c51c8a28c9834111550156756c92f1d5c1e7163c8dbc1e0db85b23de6582fe0a384ae3ba8cc1d48e8e7861203fb333162ee6414676b41df11a0a,0xac5d908b5e0d3836e48c29b3b615135ad2114443d6b4d6921a75b33c1751118bac1127c9c7e7143d3775f7c9170f5c0b745652cc1a08885b0b1e5db939125866,0x87cecb7ac3e647884f32c4a7b860ccc4f30fc8af6b5cc1f251c52f7c6cf7b0eedf7bc2e5ffc0b49e84781ef1ae69834f9edf194b0a7c238998e1ecec64a0ffec,0x9d5b6a1cbdb2b1c75a421a2806776658d2419ccb1964608e9614dd7325f85adae367679fa43f017c03f07bb5dec17be1ec93bc6f047c1fe1c3ae6e953b52e1c7,0x565af7dca3101fadd5bbe6befa4852bea2a69088b0c6921c791ba91d403c1f724638c9d2a6934e41f8d4e317ac7e86bd5bc062bff48932463a3995908bffbcc4,0x4b2078bdc303dfd1dab377c84f1bfcae7267d37ee046ff28bf3dcd320c22ffdc3af648d447182e0ccc60b6564228e0dee037d6b5b6208874d619544404727611,0x3e30fb5bbf676ce97423c4cf00bced9620bc25714676fb87e8079bfe52b8e8e3079f32821381ce36f9db4a5d44f3e7c4b777bd01f123e05f5f10bc237029e89b,0x98bb90eb87bdae3178b3e2b7e5b8b6a8f8b0e6eb885f7302543921e03b9f3017fa501998ae6cad0995b21b77faa233faa230784ae0bf9d2e5ff8c3fd2cedc0ab,0x9498779dc93f57dc61f0c5dadbe303bd25770dcd3f2cdc4274abdcdc096737ca775a5d73f591c3ff0fbca878d693f8c3e18b950f28c7309cbe36fbb3e467bafe,0xe76f81efe8e35fe9b2e1c3844e6b7c13fab024bf93b2c53f855f38fd5f534b48454f1462d3885e0c7dcebb01dc05fe956e32c7f8b3efc7a44ee6e04c778b71ad,0xcf17b876adb9aab12648c747288c8e32c6122379e0b656a8c8434500ceeccf1da833197264a120cccb71999632c13feb6247935fab02d8f966ea9fb7eeec797c,0x4cf5ac426b0c70cc582855e64e855190ba9e0cb89332bc0efe1e3712df1afee0ed846554744bd95aa32131fd898e37921dc8afbf63eb806f16c1975ebdfef2b9,0x67b9ba652c70bfe06facb81197c2e75960cee739b29af13e97364ecb3c345216cfc45fe93a6867c1b69642a597898a30676ec05a8e7b9b626c715b45211437b9,0xc9b13097424a1252ba21e7cee584a1f42686c11c2a2a696988e7efb02e4ccb7f079dd47319f89924e2e788eeb0c48f59610bf4b1d70287b815e1cbc5b290e3c3,0xff72c71843eaccc7f6268ce85c5e53471830f3bccc49ac948e9c5e587c5b2964a38d4e4d3bfaeb2f44d49e7115db9cdb6d1d1c58c2441e3b5e93a3c247916d8d,0x12e36a5bc7566a3bb29f2ec25908e33bdf32961e7c13786b2c840df43622362d88cf52e5d84b4b6c2b8aba26cc3cdb466e220842976e660db47063992bdc1daa,0x3e133850e0df9737e1c0e7263c407f46b31edada6309692221cfa5c5b6d67bb94b10bdad888294b347c222310af61700dc1a9b1f620c32eb837d22acc561879e,0x7a2d4670d926aad69a8948e8e2040b84fe58dd909a11e9b9205d2dc0c330060979c3110504bcd18884943c76af5793ee13bfc364dcbb7417ce17dd6c2bae538f,0xecaf73661a0ec2a70c7c0190a89dcedad85c085be1cd55845ef477c7f70a1d55b4b4d5129203cf5b53e0a7a30e113cfb61702b4cd9880d203ec55e72ddc96736,0x2ff68bdc6f1f7c0175dbce3711fc59fb578ac859f1f46e098ab1d6f9c1df0f63203780af4ae7dadb0909698e65244535863dd01b1512f696fb4868db4be97364,0xc258838623c0c8df3d605392bb54521bc39f816fed69a7309782aa0256bed3952cbc03f8772a293d9ab1a61282cf9ba88828c1add75927eded2bf4e9da7f601d,0xac298e51410c18eb4504b01fde9b337518bac54120335197f672c95959f3a0ffec3f86fec76d4f58eb0b77610db480d3206f254787ce46f90df02dfd8c3196b4,0x4f8cc80a3c062b7893121fadb4deca3d5bc065a7834eeefa4bf80f3db4bf34c8093e24c918e9501650c198c98cd0c48fb2b1162f3876ec264c3424a9ce95efa,0xfaf3eb64b3833850c64e65bcb5f752433855ec8e94ef7e3648c765400f89622380ceeccc98acedb38a35a1d848f7007ccbf003f1dd0b7e753aec05e733a3f398,0xbc1bf5ffebd92319fca98c94a170ed31daa09c4ea8c34523ce7ae54fef2d31043f85d9301bdd1a630c629ba6b38b6c2588685d017075ce180869e9a6a3a3ae0c,0x34314fe5a1e7f283cea4b86bfd4c96f483d6f732dc05917e90d951afc67fa2a7a431c4b789ced4cab7d772a0cd45733c79b6a1951e7b9b676bddb51191c1a71d,0xf1d5c2f7236bc7afaedc3968ec0f986e20b87bea2cb509961ea8507e1764deda630c7c6c247b5250d2edc9b13a18979367ebd6f7d96bd50e1c9b7d52078fd615,0x7109281d7864e18f80ce29ba6b993862c14a372d7c35f821f3992dea67926e71fca30f7d2771f1c8198e89f96ceb2f84eff6c5cf5e1cfcf079e1da8b2d4d3cb7,0x4bc21f5661a7e6a332c6e24bc6c247b5250c6bff93976e4e8625e425acceb71fcae83c0de2fbbeee4cf8baf64e25b2b31e5ed511563a0b3c4b68e56772e5da33,0x297aec87924ed6fa9973e467834ec67cd3cf776caddac6b13624db565863510d14b0c0df1132de5d4fa96bab2e78b9a8228345f7be650b8bae99f9c5f72ce473,0xca194b74fc1876a750c71a68a0a3c577806a6c7d883b50c043eeb346ba51758ae2828e5ce3797b4c4e9973ed850ca34313c284e3751a6865f70afa60cc7375da,0x2eccc620bf50d345375a61a0218d0454537961f7901ebbb8dae297f0359684c59be84b2f784e6535863ddc98863eca46417818b37d0c792120978480f037d139,0x41358089fe8a6ac1462731864a16f35fd861add758aa730969af76147376b652ed1f8be953806e0c118641045eb99435918de018fbb15141651d35795dcd8e8d,0x82cf14dd198389291c477eccab533e6ea0b4ac959fb15743a8c39fe5166f22ebf938a6ebaee5461ec988817dc2de68a3d62cfd5059f3ed1561ee8625e4107256,0x85a8bd3e53430cc5469de2b3d7a390c3dbcb6b1b1d107ed041564c6fc56dafd3bc8702d05bc98810e7cc24a27be0a3e135a7e0615b3b3864ec60a2f02eb56984,0x463c7871b1c1afc460955b99e74386be64793bf6ad7191b756123fdb256535185d9daa8c5c75a30c74428a0bab765c24779253e61251450427b68594d6b47424,0xb254d6472e3fe4f445f78901a12111052f636ce6d78dd09ac63946b278fa08f74e398931cb2f463421fbf756f01be35860ee84d3c8ef22034f4fc1778c31b48a,0x813dbbf361fd9a9fe59f925e14fd13c56a2db472db7b68cdc41d904ec8ff531d5ce99e86efcaca98e3e5f7da98c3b05011801fb1320772297acb145f41847f1a,0x960cfe2b8d89596d1dc4f46d7d40462c307668f4776664f2433ebc88657cacbeff8614786be327b7b045e34c5747af6b0b99bf64e34f4c4277055d14722dd4bf,0xaecb193b01ab7436bc6e84e572dbd1f76adf5db03612860e3fb34cdca17d774ec33fcdb5258ed64a418f263c544873f9d5c732fd23f28de36a5654e7157c16f5,0x7c177173c40f8d3d1c76c9dbdb71051c3a7fd3d7e666780beeaf34c582808cc90ce4d898d1ee2f0c8d806e0c793b121d15c684540400fa9d5614dc40624700ce,0xd3e89f13d1a975bc65853051877b90b07743fa14c4414a371b6724b8d9930cf2208672d3bbcf4c1babcd5764a26c8580bf9b5ef99d93a93d6bdc9df059cccf33,0x3b948eb0c6587fefcea674718b995505194312813877e857f231cfec59b8ec26a50f7db534571421cc18a809257658c23fd5626f962404bbf11bd40f169c1770,0x410fb26f6d0db8b03056d2d3c299eae383ca94bf8a2ab4780b41287039034d0ce4d8999ae32fbf313652ded15c4ddf213cb1f031d59c06e11fc2b2165afa26e3,0xaa949819b866a50b869e523a20be28a80b84e777a8b3d8b610b87b6d3067a3a395da6928498b52dda9a59ef5f9a9f2b013e28a9d8e1ecb5b7b1929ba71ada3a5,0xa6c0dfce0d2b3979a22013ca30dfc4d82b00de399cf3bba686c34537325d37f3839acddd8b396da406ef127c06fcd6f24cbd6863f9347baea0a30e871e5c7db4,0xfe735b6b37620c7184e1b78d3517a2d5db0b811d6fa0af67243081e2c7a935769234c77358e396357c1361c96227e386fe1e3f3b683c6a74366a1a29b9b281af,0xc5c6cf383d9f7183c519b6e32ea195b1361be4e95a433571b3b1ee94077297fa6acb98c63619f97956b4c436bbc646c807623dc52d8a3e4228a0f39207b3ba34,0x9f933e9a13a6c2c15846e4386740495eef8ceb9bbf718e998a3667c20beafa5aa43ddb412e6033a2874243026e41bbc9ef8ceb1b0c6053e5b6364af74755af6,0x434c83ae72e97c7756461d4eb4c4168a163db5a93a599465c8c73ffd1f7606826a47383df54de1828c5d2365bc8ef5abb4d618ec5117261c02f0f5dadbeb20e,0x86921977fd07d39a94785b169f45a8bec078d2e697ba6e02788fe7222cafa6ff921290e07f207c887406d80a7103c117f278ae95b6ecba46ca22bddb193565cc,0x4fe766fd8dbefd3d3b7a1fedeeb606ba2dff43e54119631fa490bae183e83a06aed727231c36f20bc0ef2c5ce4449051e29fe8b9f60af24242de6a8ae2d3ff34,0xe1b7893075d19a43357fae202339d8aeeb21a19c6760fe95cfb257ba3a1a20c73e0ef8bd4352618c51d4f2ad6988dc62bf3b32aec42dbe8e923dff8ac928a3e3,0xc7dfe541995766cfc7f1899e4ee49c6828e1e7bd33c69232c44d5943356023041fa869f629faeca9680c136364af74743460f35632e35fcf759d59a7ce937a05,0xbd9d8a36662ec146d9c80803a128628bfabd3e5a134bbb25bc2c2c307dd31566277eab3c7cb6b4290c04a1a0828c090c09b9ea93d91441be6b7947fc517077,0xf79136dfc6efda754e75b3375183cb8bbed2aa52621071adc04a0f04dc8d9eeed8de3507b27a2e7da3181c6d72860a3efa0abb59492860a33d484323fe093ac3,0x686383ee303ae375dcc6f1d7c63f4f7f4e59d68881237d1a7cb67878436520e0bd037bfc750c76ebce7f583cbd70c9d699c4805ff9b7118feb42755a83710c6,0x730d618fc7073f4da83f90c3cd679478ed3d8490be253cb3186206ef054f72ceb599f025d9441722fc417d1672788bf90e9190b181cd17593f2de431df4c0df0,0xb4772f06998ede0df85ce922d7b031d1025b975e96f599fb22716e35820faa40637227f31c03706fed4d9e3b50c3366c5437f5561cc243e73c3c3d9bde44c818,0xf52769a7b96630d165588f95f61ac5e7053c0073cdc39f3f78cdd5bbb6d2138e4da8325663c9cf147ca988b5071230e5584884d602ab3f0afce85f99eeaf7e9b,0x33185ec01a69284e68c80a83c595702dfd8a81df7186b5f602fe83146eac85e83e54d14c23938a30bff418ec1ce23f958e0af86b74660c74707b007824a12c6f,0xa9286d37821879ace84d3d84829fb777facac6d2405558d5eb314de5b0a0a7bda6ccc64b3806b4c6188da6029eca184cb380630f1464946303bfa193b6f64a7b,0xacff9a2e6ab86fe1ecbcf6119c8f2d8e99ee563864e0af86b776e8c74711de00c94243b7053c5e79c6223c9b4d605fffb053cbcf139cd9851e31b815e78c19d,0x1d3216c2]
private def stream2Words : List ℕ := [0x64afe50072e1c2d72467a8af49a20fb6cad82391210c3c0377d5d07f0c7c85cb36474b22422820f84692d54042079363e78d3e2bb8606bc1114e287ac0e90b84,0xe44760b496d21a28777f56e0d4d81b16dc44146d808f3450a693b0c59c8843b6670cc586ae313deb3d099f44918ef1750fc646b414cda2a4b691480c54961b62,0x5ba0b3564bdae41803102db841f08c69fdd0c83b8d7f88c29f8c4920e083823e10d52f0a9c87b588bc92d16dd941076968ac11ff1cd62038438e63bfbf36d640,0x5445b48a716202b7496aa0a306877d94670c8190889bb4915c99db1294e7237ac7056e097828f9e60cc435d1d4deb80620fe5e4f125ddf72b63a78c8a8fee227,0x18db01c18511613f2ffba2efecd3f7ca792e15d23137c73f067cfdc2bc67f4c127009fa18ab2033fc49cb0662a8ae2047e5312fc8d8e27fc4af4915766021804,0xd51903e89f9bce2a7849fdae918c883e60ca549b48a38712226f3903eb1bacdef73bcb612e656fbf7e903fab011d51a29ebed288d018d31524e2d39bc88083e1,0x4fc945e91b926e7dba6de3fb829ee8f93efacc9076a6404bf1ffc5bff562ad14187209ed98cee47b8efe0f3829e4ab89bec2326041fe6652bb3824e713808ef0,0xcc8f9e2dbdb305fc0df6364a1a96399fe38fbb30d0d1ee31c0b7863ce4759a5339601392823fdad352990e2666bb1b43642e4561aa33454bc831944634c546d8,0x79535ddce71c1d8194bb7710ca6033dc76ef39eac2a7c4f787702d298bbf5d9911454bf7b90682d1187b093e8991fe08f84e8c2b486b79688c698ab8b1b623d5,0x87e77bcf0190db3ed8d3d041e0dc439c694c61c8a9de1f3994ec37a80ec439cce427a0376fc0c7189c58f401d197c769cb9cee0f78b7e653a16e77f8a3609cdf,0x288aa734df9b96e6ffea3d6664c35d0be571a3e3e6e1b7b686d3494459b15247f05b230474ad21a286579d6ea3089f155dfd86453c977048e78043bd11f6c9cf,0x886e237dcb3f60eca28b217c2380172c6f53962e49f932f68c49f4861cc6424f311511556a638734b5f95d0b3119bc4ff0e64f79209bc28f043c03fc372ecb19,0x93938e07386ba767223bc1b7a6b0c5670cfcfd7235f1dc933771a0cb963e42aad218a30e74eccd9735d6ddc64fff397d84f68fc7a76e9c2f76d3c36794688c05,0x111490762379b7e14f85ee07ba8bfd1cd5395b7adcc9b02c673780feaa028eb98aab6b7cb8ff66bcd1489e89abf60e619f6e1af05823690d147ecd1cc82b98e8,0x35563cc59c2913d5057d458a466e21215f89b4e600c408b751814b9a6e3ec41823693266638e6e56df7f04690c29f03de91a482be257eb3057c46f093d9dbbb2,0xe459fb207a7857f78da43457cee90301fd240671993c66e4bbe9f18f5990be15fe3b3260ad5775afcd4f1c7dc9fb06d2ef1a1b693514eab80325021c24d182f5,0x17c317637d1bf4b6293810ec0cbd8cfe0afa6b4258cc134062a6a3dc32761d7839e02fc1b64704ce406d5f0862e0ad5466f8c6f4d91a13197cf3491ac4355073,0xdc937566efd992be0e3aab78fda47527c26f3d9eddd931cdcb8a4e043b032902cb79484a473163e3d03655cfd7aa63134771de499bb2366201f802fe2ec5dff6,0x78e0b6424f7d5bea7aacc5808f388666d74a9ac8c8a889dcf02eaec585b39012488cfd80b35be998aceb2b0cc5f0ba0730c477133e04e4042d9aae593a2235ed,0xda44da0b2b64e3d0360671ffcb0afc0cf9509bc11869e27fe0d638d7f2e19fa828c1a7b2aa60557f0786d34943046e48c4102e41f37835f11e733d5ddd8cbe0b,0x6e734dbd7009f4df43cd1979604b839fb6cb588bd5c90c9c31fca6b83912e573819e23fd7b8e6b17940e643ccb0d38a4c712cc990e4cc153ff225ca072d61a66,0x7cb842e12f828c24bc29f717ff1c331b3eb1bbb3d2f768c81848f5f76e143009ff4d16fec6a4c70f6fdeec1bebf06e0d59818e92303bf3357e19ffb0a5eb1deb,0x7d8310a6c2198818fccc4b7d945fda454e5842e49385af2a3cce5ba8c1b3db4f4a57997b60dfcda484b3ce0c3acee90c329aebafaa6e737881e72eedc2f9b5e6,0x915724ebf832f7f4c6495f4162ed5404b6f0cdc99ddb097c146019f72fad3d2ced8ebe9676c998c4e644c650580d2cc821ef6c659b1516608f661434561b0c53,0xe007bd748c04f0565dcaffb5646d3d862e187819f78c71ecb4f43c11d676c4b7be7b6d39913417ecf04e419f013f2589ae7259ff9b4ebd41fc15e6e36d88bd5c,0xbe6f4f8cafc20249f1f994f1c397a9290a6eb2b32ce3e53b5778c59b4f4b3b644c5563a672a76b80eeea0a2cc5dc2b4f63526ca383586789fbdbeb065c337089,0x93011b81af60c9181b206bfb131e1d7582825c7e7ff6c2397b4f72ceb1a932266228e45593ae40c0184943851763252f8b2e2bdb5a52fbcb15612de7f589dcf7,0x49b916aaba40e2bff8bc9516c6aafa1ff8b5a8a1a2a61c286b09639c18f625c559c90e29b7e423d6a4bc545147039630461ae1f8a2840f26c19852f34c5df552,0x39c960f38d5982b04fc15a2ad8e0c790aa808c13bc2d7d96583a17ef33889fb6c53ffe53382bffcf498608734cc276d65aca5808fc28acb1ec5c70578a92c046,0xbba05e4df80bcd24c339ece28390b511c64d25f88a081e4d94b05101e3dc73171e15f445e8f882bb9ad337fad258a177e458482a88eaa80fdcedb047e2fb8a22,0x2fc53a7c79913d11e5ce587330b6cd18c7d634f861afcd9f038f6ea020ac5c77d11013378adad44a61278579a46795de0270791ae023db36e7ca4272399ff026,0x3ebd86ba31c53780af86dc588019c7d88336ddd172261acbc769656c37c9e1386720c3efb15b3c1df7f1db531a488e93b3634d95b6d1c2b267d3d8c858e16fcf,0x61c7913d5a36d2c0d901962eca7fa50d142ad2741c23077bcfb443f4c6f4bb4aee3f933e4e39b4e067b1af063a02e75b922f4cc6182f4ec1273072a42cd19b02,0x3f89ae92997a45e233864f32de5d73a50d1448780b46668dc46152efac0184b61e5b38e1e66c0dae9c2f08c4d8cb121c047896a2023a731169dcf7f0bdc3873b,0x9c50f711c78f054e692e1450eefeac24977215c6875d66cd4274adc0cf6d1d31f4cfb7169ac2c337047cf5c23b16e0d4dee84de21f8d33144bc8641c231e7b27,0x613fea8a3e3bf900e86cc5929e02f8c0b62a02357844f22dcd965cbc9cf419c94f1bfdb40e7d861cf817fbce643476862ccb43453e7e00c34ab716c4fe440222,0xe4596b4dba638381bee6cd57de0b6865a1a2809f081f31e1b936122232c1405b1b13ed47a73e3a3d539d63385c8b1d7aa267bc343662c55c1b011d1e759a8c2d,0x455f7580b437ce67435c2a780fc5ef2bbc657155db1873039c0bf2a6d4c3597bd26a0cb98730c253a036119157511090529dec07f976f7784bf36ddd85b1b704,0xc80cd9f0b629396b25803c06f62bdfe73502ff5409f250c2e3a8305bc01ffdcc66a05f86b0d185f3d8f5fc8c5afec60b7844fd2e6186fa7faec1868f82da18a,0xaf6f6ec98ef7798f6d8088bc9277c36f153c05a9f7375351831fbece1cb812f1ad50f561c4df2bfc56fb7724cf4a4967113c4bf1973a6a1b3dbb747fa3871963,0x7a2d21b635061cc3192e0cb8cc967a34b87ee2243fbbb51bcd1f57fca3f0e9f4586affcf49c6bcb386c202b6c4731b69e8e33606c65c8b350bbc097ca632cfaf,0x45029c8e7a5551843781b101a3b431475fa31e4bb8d8f88c9e740613388b32eb2d667269c75f8960ad06f6474a28f07f7632b803fc2e4592feb2d622d642ef1c,0x20bdcbf21fc3b7113cbbf149ee5fe8bcf3222257f8880a9f9504872605bfb956fac19f01d461a021a9579802e057c17fdcc70f0ddc6deca12fe22ffe5bd50d01,0xe018fb1064ab9ae33125c9bf341c21e8860fa4c3df296a178bb339c177125cc0f2abd7409751710d54a4c1f7e08ec4b655b932d5fe43213e85390ae88c25e1f,0x7cd2731636d86cd8fb551944666c0d82cdbad60214bc4883dd9e61251e51c7453c78706bc1239e4538a1e019681cebdb1e62268c0446dd9532f7ea9a28cf76a,0x19e8ec14e622c6783bd6e2c95883f3c7770d88c5593b211cacf189c2179266ec8d9e9736c7b31220c0433fbad55752d346bae03b43eadbba5fc2ceff387c8070,0xc4f7117921a6e78b336698357c364ae35def431d6ca1839c31e68a3021a6c480beb25640c278196fcb94714d05058280c1bbe642df434167a92a617f8adffcf9,0x32fec67adff923341da67966a1ba4ce197f632d7737a06c814dfe0fbd80af7adc58834dc9d7177e79d4b0bfc9efd2616f9880823c995752d6b64cc2184ee03a8,0x2bec8d1dd2a3de3f7c6a2243b75de82947d6f2943935efd7f63467c13f029fa1e135b6b270dfdf193360b7210c79f5b73782029c39e3e8b386a08f1ccf77669c,0xf6b29233134bd3a8c09abae24f8e2e2c3f2815e54cecf0f6323cc0afae6327e1350fe0affd7aa1dfb89e17b9db781fb9fa8a5addbb7193e61815e24b8e2eadfa,0xa7a573ace1baa2ae9ec05829424fdb840f26d6525718b2f14d0404e1b14e187a5b3a65cc72706dc2ff02610caef553c9576d0bfff5a690317c2df892456bfcb4,0xc058cfcb2abe75ba8b2e028cf82ff74c0274b7dbd4e0d96b7a6c6c5dba955ff6c35a2ee083d4f68b5e0dbfdb055d07cb1863af54df703bc2195ae1838f3289c7,0x3d7ac75224781ffccc1373d426fae77b40e25385ce31b867e15ff73141db82cf5207f9eac317f05b076c609bde9ea3ba91c33c1f7b7164a20e1f45bfe47a7289,0x3811f94c2570f60b791317bfc5f2a6a08a3b3c597093eb58db03deb1d4c48e7d600de5d5a9ef32cc077d477dbc21ebc7bac75239e99a4e82c6db882b2341bdf4,0x3be00f8bdfda88398af42c6df686ce74de1ce9d31e626c50c0cbe49de9482fedefb58e76f9d84de0cd9cf59fe6d8bb55445dec736bc06f1829fc19e14f9f5e3b,0x98e7515b594e2b7b306722a313a48ef17152724e97e19b30e9d25ba8c93658c0ff50638c3106f9ad89bc835e0a11710dff5ae33a62efb6b5b417c5a1b276ba78,0x86da9a1438a95b1e61ef448045f84c6d8c0b1e15e44012ea2db9986e8afb5ce5a385be08ce45709a33c1711141630e2184940c3638d7f88f14c469ecb6b52653,0x68e4361afac95c831f620fe774d18298ae1f7bf3b11b5db9e13c147bcd580bbd85252b6107d6b6ae7a2cf886e8ec7002e1a483ff3267a2ca8ec3af6e6bec1c79,0x1db30767b79b8e1dfba3476392ef3986708d7deaf8b9c694c618a07688fa484440641a5312bf59b023fc12f047d4192bb3f90c343dd373644ed9c6811fcedd1c,0x2e65d55404611fee4de447abcc6e0d4dbe5e5d7818ef6fc02e96f965fa6c6504e456067049c1773360ec05a2321112473baa8081ff20c71a2322bc059edf9cd6,0x62ccb4087b935147ed51813350cd459f3e26bab34b7ca1539cdb3545ce4f071e6181362fee5037616224822f083e118db050fff146e7490968ee2472f34d1669,0x70164df8bb63dc15d8ba5720d6d916fb2cfdc2a06e2292f04046025e4a1280d85884f62c4f7ce616d91f135461eee4d466fb86ed7d8b419c21f08fc399caa34b,0xf99281f2694f8f077da9b430363d7a3be22bb0fa39e646ca1fe3df604f96359c94d0db0ddd9cb6d203a792097dd4146058e03fcbb7906bd75821f9d71724dc17,0xcdcf11dea18ebf54d6863af5457e32c6e2523838f30c88f0f606f7d8d33909010c62d54827fe7c8e91b6383bd65b43d81b137c2dfdf61cde98d3893915119c09,0x3e853a38ebad87f5fbcfdf7b3cf7f035c99850e0cf476674e5a934d311efc9b7d8614c9cf686d25a2874f815c940531efb2b3f8581b3c9c10f1d62ce148ef2a9,0x6ccf5813f767ec35acf62dcf5f76dc83f055ca45489fbd410c30bda3541c33f5e9ddd7294c1c09fe3c9676c3d8a8c7e447cf34467cca068e00bb437d6f275fa1,0x3d4177477a38a6f1c3b046d372c2efa26233afb0d1da1868a9e622c300af0cdc5b9310f2f845f3add462eb0264ac1d8034c6f4dedc731b9ec5af31906df1949e,0x8ae55fb60866cfa03066d255f87ef3b10ef7ad981e6cd74f5b69063bff1c0be5ab813ee0dd9a9bc515f55f1e299f3cb77a8ec7d8839909a164ff865f6acfef36,0xc75f3d04f2a3c9ff451d01c16e22f865e8278c8e0b3d0b2afcaa7099d38f735dabf9a762ab7993fea81f800eba2a82047a8adbe6cc3f73e76260fe4b8528627b,0x8123e07fc3b4a65acd435839e94c61b4d7b477eeea9868a1f620e64bb7001e7195bd144dc8670abf94512ffe6e9d9eb5d027e799ab20622c3058e677ecb3f9c8,0xea3f89ceee3aeaa4e333d1b28a479f4f68e81c2b476e17828e2239e0ecdb8b0e87b88ae41f800eba08bde8eee648a9f035c0d81ce38bae921fdcc117bd1e7d94,0xf376cb38a5ef378a7e81f800e00fdeae81b08652782b5d08dd299eb026427db83766a6c0184c14e8b3897e88793ee9e7970e7c3b0aeadfe0f786ee322a38a8b0,0x1186176d25b3a523b3d1346640c4f70d21fc2675f632c91a8803e92a604e2999b0377aa239a1a731e629097fdb1166c6c29a88a8a682033ccf99a3dd054a7cc9,0x177d1b026e57fabb9e3f78a0e0b7b29f32e65ef54b05b3a7ecd8731503fc7d8830cdd24f491eb5e8f030b640c8970cdd9da537d199d31923d776d744fff773cc,0xec97988e5cba41ede7b27efb79b2e763911e17796b51602bd731d663fefcdb7bd52fdd4a7319d32734fd7b75bbdf9f439e0df2fde319a65fdc0f81e7645f8a8e,0xb0577b620f785ae2a3d130b5c4efc06ad3813207a38cce98e71dcb1c7a39218fbf217c057ad11b4d91d28eb257c21f4a610c5621a0ae9eb20a6c15b66eb6ba5e,0xb3535606d29d6958e277abbe83f99ceec398ee6edb6f09dd1b707bc73f1edc4370868438a8e553951e227855e283ae31cd8dc1bb3466a6ec45509811f1ef298f,0x29]

private def runCheckAll : Bool :=
  match mapM_mkTriple (unpackTriples 1381 tripleWords []) with
  | none => false
  | some ts =>
    let tbl := (BTree.build 11 ts).1
    (checkStream tbl 200 dom1 ⟨0, 0, stream1Words⟩).isSome &&
    (checkStream tbl 200 dom2 ⟨0, 0, stream2Words⟩).isSome

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
private lemma runCheckAll_true : runCheckAll = true := by decide +kernel

private lemma covered_cases : CoveredDom dom1 ∧ CoveredDom dom2 := by
  have h := runCheckAll_true
  unfold runCheckAll at h
  cases hm : mapM_mkTriple (unpackTriples 1381 tripleWords []) with
  | none => simp [hm] at h
  | some ts =>
    simp only [hm, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨s1, hs1⟩, ⟨s2, hs2⟩⟩ := h
    have htbl : (BTree.build 11 ts).1.All TripleOk :=
      (BTree.build_ok TripleOk 11 ts (mapM_mkTriple_ok _ ts hm)).1
    exact ⟨checkStream_ok _ htbl _ _ _ _ hs1, checkStream_ok _ htbl _ _ _ _ hs2⟩

private lemma initDom_agrees (w : ℕ → F) : AgreesDom w initDom := by
  have hbits : ∀ k < 195, initDom.testBit k = true := by decide +kernel
  intro i hi
  have := (w (primeOf i)).val_lt
  exact hbits _ (by omega)

private theorem finish (w : ℕ → F) : Wins w := by
  obtain ⟨hc1, hc2⟩ := covered_cases
  have hp0 : primeOf 0 = 2 := by decide
  have hp1 : primeOf 1 = 3 := by decide
  have negWin : ∀ v : ℕ → F, (∀ p, v p = -w p) → Wins v → Wins w := by
    intro v hv ⟨n, hn, h0, h1, h2⟩
    have negsum (ps : List ℕ) : (ps.map v).sum = -(ps.map w).sum := by
      induction ps with
      | nil => simp
      | cons p ps ih => simp [ih, hv, add_comm]
    exact ⟨n, hn, by simpa only [negsum, neg_eq_zero] using h0,
      by simpa only [negsum, neg_eq_zero] using h1,
      by simpa only [negsum, neg_eq_zero] using h2⟩
  have hlt2 : (w 2).val < 3 := (w 2).val_lt
  interval_cases h2 : (w 2).val
  · have hlt3 : (w 3).val < 3 := (w 3).val_lt
    interval_cases h3 : (w 3).val
    · refine ⟨1, by decide, ?_, ?_, ?_⟩
      · simp
      · have hw2 : w 2 = 0 := by rw [← ZMod.natCast_zmod_val (w 2), h2]; rfl
        rw [Nat.primeFactorsList_prime Nat.prime_two]; simp [hw2]
      · have hw3 : w 3 = 0 := by rw [← ZMod.natCast_zmod_val (w 3), h3]; rfl
        rw [Nat.primeFactorsList_prime Nat.prime_three]; simp [hw3]
    · exact hc1 w (assign_agrees (assign_agrees (initDom_agrees w) (by rwa [hp0]))
        (by rwa [hp1]))
    · let v : ℕ → F := fun p => -w p
      have hv2 : (v 2).val = 0 := by
        have hw2 : w 2 = 0 := by rw [← ZMod.natCast_zmod_val (w 2), h2]; rfl
        change (-w 2).val = 0; rw [hw2]; decide
      have hv3 : (v 3).val = 1 := by
        have hw3 : w 3 = 2 := by rw [← ZMod.natCast_zmod_val (w 3), h3]; rfl
        change (-w 3).val = 1; rw [hw3]; decide
      exact negWin v (fun _ => rfl) (hc1 v (assign_agrees (assign_agrees (initDom_agrees v)
        (by rwa [hp0])) (by rwa [hp1])))
  · exact hc2 w (assign_agrees (initDom_agrees w) (by rwa [hp0]))
  · let v : ℕ → F := fun p => -w p
    have hv2 : (v 2).val = 1 := by
      have hw2 : w 2 = 2 := by rw [← ZMod.natCast_zmod_val (w 2), h2]; rfl
      change (-w 2).val = 1; rw [hw2]; decide
    exact negWin v (fun _ => rfl) (hc2 v (assign_agrees (initDom_agrees v) (by rwa [hp0])))

end OMA.CubicTriples


theorem OMA.CubicTriples.searchBound : OMA.R_Erdos436_erdos_436_variants_three_three_R1.H1 :=
  OMA.CubicTriples.finish

/-! Prime-ideal Dirichlet sums from the Dedekind zeta pole and Euler product.
Adapted from Chris Birkbeck, Riccardo Brasca and the contributors to
CBirkbeck/chebotarev-density, revision
a00054a0e6bbc394b0e81de750db0cd2efc8bd88, under Apache-2.0.
The Euler product originally comes from flt-regular-bernoulli.
The comparison of rational reduction counts is independent of that source. -/
noncomputable section

open Filter Topology

theorem tendsto_log_one_div_sub_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero

end
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOf_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

end NumberFieldEulerProduct

end Chebotarev
end
noncomputable section

open Filter NumberField Topology Set

namespace Chebotarev

variable {K : Type*} [Field K] [NumberField K] {S : Set (Ideal (𝓞 K))} {δ : ℝ}

def primeIdealZetaSum (S : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)

theorem primeIdealZetaSum_def (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum S s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := rfl

private theorem summable_nonzeroIdeal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_nonzeroIdeal_absNorm_cpow K (s := (s : ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by
      rw [Complex.neg_re, Complex.ofReal_re]

theorem summable_prime_absNorm_rpow (S : Set (Ideal (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) := by
  have hi : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K)) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  exact ((summable_nonzeroIdeal_absNorm_rpow hs).comp_injective hi).congr fun _ ↦ rfl

theorem primeIdealZetaSum_union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T) {s : ℝ}
    (hs : 1 < s) :
    primeIdealZetaSum (S ∪ T) s = primeIdealZetaSum S s + primeIdealZetaSum T s := by
  let eS : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← (summable_prime_absNorm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1 : Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

variable (K)

private theorem summable_prime2_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).injective).congr
    fun _ ↦ rfl

private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) :=
  have : (2 : ℕ) ≤ Ideal.absNorm 𝔭 := Nat.two_le_iff _ |>.2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩
  mod_cast this

private theorem absNorm_rpow_neg_lt_one {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) {s : ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg
    (by have := two_le_absNorm_of_prime K hp hne; linarith) (by linarith)

private theorem primeIdealHigherTail_term_le {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ)) := by
  set x : ℝ := (Ideal.absNorm 𝔭 : ℝ)
  have hx : (2 : ℝ) ≤ x := two_le_absNorm_of_prime K hp hne
  have hxs_half : x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0 : ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp : x ^ (-(2 : ℝ) * s) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv]
  calc x ^ (-(2 : ℝ) * s) * (1 - x ^ (-s))⁻¹
      ≤ x ^ (-(2 : ℝ)) * 2 := mul_le_mul hexp hinv_le (by positivity) (by positivity)
    _ = 2 * x ^ (-(2 : ℝ)) := by ring

theorem primeIdealZetaHigherTail_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := fun 𝔭 ↦
    primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime2_absNorm_rpow K one_lt_two).mul_left 2
  calc ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
      ≤ ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) :=
        (Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound hsummable_rhs
    _ = 2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := tsum_mul_left

private theorem primeIdealZetaSum_univ_eq_tsum_prime2 (s : ℝ) :
    primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩).tsum_eq
    fun 𝔭 ↦ (Ideal.absNorm (𝔭.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)]
  rfl

private theorem one_sub_absNorm_rpow_pos {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) : (0 : ℝ) < 1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s) := by
  have := absNorm_rpow_neg_lt_one K hp hne hs
  linarith

private theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hden : 0 < 1 - x := by linarith
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos hden; linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_one, Nat.cast_zero, zero_add,
    div_one, abs_of_nonneg hx0, Nat.reduceAdd] at key
  linarith [(abs_le.mp key).1]

private theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  refine ((Real.summable_log_one_add_of_summable
    (summable_prime2_absNorm_rpow K hs).neg).neg).congr fun 𝔭 ↦ ?_
  rw [sub_eq_add_neg]

private theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s : ℂ)).re =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum : Summable (fun 𝔭 ↦ Real.log (g 𝔭)) := by
    refine (summable_neg_log_one_sub_absNorm_rpow K hs).congr (fun 𝔭 ↦ ?_)
    rw [hg, Real.log_inv]
  have hCprod : HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)) : ℝ) : ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s : ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dedekindZeta_eq_tprod_primeIdeal K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]

private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeIdealZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
  set h : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := fun 𝔭 ↦ absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) 2, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh : Summable h := by
    have hnn : ∀ 𝔭, 0 ≤ h 𝔭 := fun 𝔭 ↦ by
      rw [hh]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le
    refine Summable.of_nonneg_of_le hnn (fun 𝔭 ↦ primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summable_prime2_absNorm_rpow K one_lt_two).mul_left 2)
  have hsummf : Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  calc ∑' 𝔭, f 𝔭 ≤ ∑' 𝔭, h 𝔭 := hsummf.tsum_le_tsum hfle hsummh
    _ ≤ C := hs_tail

theorem logDedekindZeta_sub_primeIdealZetaSum_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), |Real.log (dedekindZeta K (s : ℂ)).re
      - primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dedekindZeta_re_eq_tsum_neg_log_one_sub K hs1,
    primeIdealZetaSum_univ_eq_tsum_prime2 K s,
    ← (summable_neg_log_one_sub_absNorm_rpow K hs1).tsum_sub
      (summable_prime2_absNorm_rpow K hs1)]

theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K (s : ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s - 1) * (dedekindZeta K (s : ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0 : ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0 : ℝ) < (s - 1) * (dedekindZeta K (s : ℂ)).re := by linarith
  have hζpos : (0 : ℝ) < (dedekindZeta K (s : ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le

theorem log_minus_bounded_le_primeIdealZetaSum :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

theorem primeIdealZetaSum_le_log_plus_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

end Chebotarev
end

section
open NumberField Filter Set
open scoped Topology
namespace WeakDensity436
noncomputable section

abbrev Fibr (K : Type) [Field K] [NumberField K] (p : ℕ) :=
  {I : Ideal (𝓞 K) // I.absNorm=p}

lemma count_homs (K : Type) [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    Nat.card (𝓞 K →+* ZMod p)=Nat.card (Fibr K p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have sur (f : 𝓞 K →+* ZMod p) : Function.Surjective f := fun x => ⟨(x.val:ℕ),by simp⟩
  let g (f : 𝓞 K →+* ZMod p) : Fibr K p :=
    ⟨RingHom.ker f, (Nat.card_congr (f.quotientKerEquivOfSurjective (sur f)).toEquiv).trans (by simp [Nat.card_eq_fintype_card])⟩
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro f h eq
    have e : RingHom.ker f=RingHom.ker h := congrArg Subtype.val eq
    ext x
    have d : x-((f x).val:ℕ) ∈ RingHom.ker f := by change f _=0; simp
    rw [e] at d
    change h _=0 at d
    simpa using (sub_eq_zero.mp (by simpa only [map_sub,map_natCast,ZMod.natCast_zmod_val] using d)).symm
  · rintro ⟨I,hi⟩
    letI := (Ideal.absNorm_ne_zero_iff I).mp (hi ▸ hp.ne_zero)
    letI := Fintype.ofFinite (𝓞 K ⧸ I)
    let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp (by rw [←Nat.card_eq_fintype_card]; exact hi)
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I),Subtype.ext ?_⟩
    ext x
    change e.symm (Ideal.Quotient.mk I x)=0 ↔ x∈I
    rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

abbrev Targets (K : Type) [Field K] [NumberField K] (B : ℕ) : Set (Ideal (𝓞 K)) :=
  {I | B < I.absNorm ∧ I.absNorm.Prime}

lemma project {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (h : I.IsPrime) (nz : I ≠ ⊥) :
    (I.under ℤ).absNorm.Prime ∧ (I.under ℤ).absNorm ^ I.inertiaDeg ℤ = I.absNorm := by
  letI := h
  letI : NeZero I := ⟨nz⟩
  exact ⟨Nat.absNorm_under_prime I,Ideal.absNorm_pow_inertiaDeg (I.under ℤ) I⟩

lemma fiber_bound {K : Type} [Field K] [NumberField K] (S : Set (Ideal (𝓞 K))) (q : Nat.Primes) :
    let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
    let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
    Finite (g ⁻¹' {q} : Set A) ∧ Nat.card (g ⁻¹' {q} : Set A) ≤ Module.finrank ℚ K := by
  classical
  dsimp only
  let T := Ideal.span ({(q.val:ℤ)} : Set ℤ)
  have tn : T≠⊥ := by simp [T,q.property.ne_zero]
  letI : T.IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast q.property.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp q.property)).isMaximal tn
  let U := IsDedekindDomain.primesOverFinset T (𝓞 K)
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I : A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let j (x : (g ⁻¹' {q} : Set A)) : U := ⟨x.1.1, by
    apply (IsDedekindDomain.mem_primesOverFinset_iff tn _).mpr
    refine ⟨x.1.2.2.1,?_⟩
    have eq : (x.1.1.under ℤ).absNorm = q.val := congrArg Subtype.val (show g x.1=q from x.2)
    rw [Ideal.liesOver_iff,← Int.ideal_span_absNorm_eq_self (x.1.1.under ℤ),eq]⟩
  have ji : Function.Injective j := fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v:U => (v:Ideal (𝓞 K))) eq))
  refine ⟨Finite.of_injective j ji,(Nat.card_le_card_of_injective j ji).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,U] using
    Ideal.card_primesOverFinset_le_finrank (S := 𝓞 K) (K := ℚ) (L := K) tn

end
end WeakDensity436
namespace Chebotarev
open Set
open scoped ENNReal
theorem tsum_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (f : γ → ℝ≥0∞) (d : ℕ)
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, f (g b) ≤ (d : ℝ≥0∞) * ∑' y, f y := by
  rw [← ENNReal.tsum_fiberwise (fun b ↦ f (g b)) g, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun y ↦ ?_)
  rw [tsum_congr (fun b : (g ⁻¹' {y} : Set β) ↦ by rw [b.2])]
  haveI := hfin y
  letI := Fintype.ofFinite (g ⁻¹' {y} : Set β)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  gcongr
  exact_mod_cast hfib y

/-- **Fibre-counting bound for real-valued sums.** The `ℝ`-valued companion of
`tsum_comp_le_card_fibre_mul`: for nonnegative summable `FA, FK` with `FA b ≤ FK (g b)` and every
fibre `g ⁻¹' {y}` finite of size `≤ d`, the sum `Σ_b FA b` is at most `d · Σ_y FK y`. -/
theorem tsum_real_comp_le_card_fibre_mul {β γ : Type*} (g : β → γ) (FA : β → ℝ)
    (FK : γ → ℝ) (d : ℕ) (hsummA : Summable FA) (hsummK : Summable FK) (hnonnegA : ∀ b, 0 ≤ FA b)
    (hnonnegK : ∀ y, 0 ≤ FK y) (hterm : ∀ b, FA b ≤ FK (g b))
    (hfin : ∀ y, Finite (g ⁻¹' {y} : Set β)) (hfib : ∀ y, Nat.card (g ⁻¹' {y} : Set β) ≤ d) :
    ∑' b, FA b ≤ (d : ℝ) * ∑' y, FK y := by
  have hchain : ∑' b, ENNReal.ofReal (FA b)
      ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
    calc ∑' b, ENNReal.ofReal (FA b) ≤ ∑' b, ENNReal.ofReal (FK (g b)) :=
          ENNReal.tsum_le_tsum fun b ↦ ENNReal.ofReal_le_ofReal (hterm b)
      _ ≤ (d : ℝ≥0∞) * ∑' y, ENNReal.ofReal (FK y) :=
          tsum_comp_le_card_fibre_mul g (ENNReal.ofReal <| FK ·) d hfin hfib
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonnegA hsummA,
    ← ENNReal.ofReal_tsum_of_nonneg hnonnegK hsummK] at hchain
  rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonnegA),
    ← ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg hnonnegK)),
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hchain
end Chebotarev
open NumberField Filter Set Chebotarev
open scoped Topology
namespace WeakDensity436
noncomputable section

lemma high_tail (K : Type) [Field K] [NumberField K] (B : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 1<s → primeIdealZetaSum (Targets K B)ᶜ s ≤ C := by
  classical
  let S := (Targets K B)ᶜ
  let A := {I : Ideal (𝓞 K) // I∈S ∧ I.IsPrime ∧ I ≠ ⊥}
  let g (I:A) : Nat.Primes := ⟨(I.val.under ℤ).absNorm,(project I.val I.2.2.1 I.2.2.2).1⟩
  let w (n:ℕ) : ℝ := (n:ℝ)^(-(2:ℝ))+(if n≤B then 1 else 0)
  have ws : Summable w := (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ)< -1)).add (by
    apply summable_of_hasFiniteSupport
    apply (Set.finite_Iic B).subset
    intro n hn
    by_contra h; exact hn (if_neg h))
  have wn (n:ℕ) : 0≤w n := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by split_ifs <;> norm_num)
  refine ⟨Module.finrank ℚ K * ∑' q:Nat.Primes, w q.val,fun s hs => ?_⟩
  apply Chebotarev.tsum_real_comp_le_card_fibre_mul g _ _ _
    (summable_prime_absNorm_rpow S hs) (ws.comp_injective Subtype.val_injective)
    (fun _ => by positivity) (fun q => wn q.val)
    _ (fun q => (fiber_bound S q).1) (fun q => (fiber_bound S q).2)
  intro I
  let J := I.val
  have primes := (g I).property
  have eq : (g I).val ^ J.inertiaDeg ℤ=J.absNorm := (project J I.2.2.1 I.2.2.2).2
  letI : J.IsPrime := I.2.2.1
  letI : J.LiesOver (J.under ℤ) := Ideal.over_under J
  have fpos := Ideal.inertiaDeg_pos J ℤ
  have lo : (1:ℝ)≤(g I).val := by exact_mod_cast primes.one_le
  have pn : 0 < (g I).val := primes.pos
  have normlo : (g I).val ≤ J.absNorm := by rw [←eq]; exact Nat.le_self_pow (by omega) _
  change (J.absNorm:ℝ)^(-s) ≤ w (g I).val
  by_cases small : (g I).val ≤ B
  · have o : (J.absNorm:ℝ)^(-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast primes.one_le.trans normlo) (by linarith)
    dsimp [w]; rw [if_pos small]; linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (g I).val) (-(2:ℝ))]
  · have deg : 2≤J.inertiaDeg ℤ := by
      by_contra hh
      have e : J.inertiaDeg ℤ=1 := by omega
      rw [e,pow_one] at eq
      exact I.2.1 (show B<J.absNorm ∧ J.absNorm.Prime by rw [←eq]; exact ⟨by omega,primes⟩)
    dsimp only [w]; rw [if_neg small,add_zero,←eq,Nat.cast_pow,
      ←Real.rpow_natCast ((g I).val:ℝ) (J.inertiaDeg ℤ),←Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le lo
    have hh : (2:ℝ)≤J.inertiaDeg ℤ := by exact_mod_cast deg
    nlinarith [mul_le_mul hh hs.le (by norm_num) (by positivity : (0:ℝ)≤J.inertiaDeg ℤ)]

lemma large_comparison (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] (B : ℕ)
    (h : ∀ p>B, p.Prime → 2*Nat.card (Fibr E p) ≤ Nat.card (Fibr K p))
    (s : ℝ) (hs : 1<s) :
    2*primeIdealZetaSum (Targets E B) s ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  classical
  have emb (p : ℕ) (hp : p>B) (pr : p.Prime) : Nonempty ((Bool × Fibr E p) ↪ Fibr K p) := by
    letI : Fintype (Fibr K p) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) p).fintype
    letI : Fintype (Fibr E p) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 E) p).fintype
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_prod,Nat.card_eq_fintype_card] using h p hp pr
  let A := {I : Ideal (𝓞 E) // I∈Targets E B ∧ I.IsPrime ∧ I≠⊥}
  let C := {I : Ideal (𝓞 K) // I∈(univ : Set (Ideal (𝓞 K))) ∧ I.IsPrime ∧ I≠⊥}
  let f (v : Bool × A) : Ideal (𝓞 K) := ((emb v.2.1.absNorm v.2.2.1.1 v.2.2.1.2).some (v.1,⟨v.2.1,rfl⟩)).1
  have eq (v : Bool × A) : (f v).absNorm=v.2.1.absNorm := ((emb _ v.2.2.1.1 v.2.2.1.2).some (v.1,⟨v.2.1,rfl⟩)).2
  let j (v : Bool × A) : C := ⟨f v,mem_univ _, Ideal.isPrime_of_irreducible_absNorm (by rw [eq]; exact v.2.2.1.2),
    fun h => v.2.2.1.2.ne_zero (by rw [←eq v,h,Ideal.absNorm_bot])⟩
  have inject : Function.Injective j := by
    rintro ⟨i,⟨I,hI⟩⟩ ⟨k,⟨J,hJ⟩⟩ ee
    have ee' := congrArg Subtype.val ee
    change f (i,⟨I,hI⟩)=f (k,⟨J,hJ⟩) at ee'
    have n := (eq (i,⟨I,hI⟩)).symm.trans ((congrArg Ideal.absNorm ee').trans (eq (k,⟨J,hJ⟩)))
    have agree {p q:ℕ} (hp : B<p) (pp:p.Prime) (hq:B<q) (pq:q.Prime)
        (a:Bool × Fibr E p) (b:Bool × Fibr E q) (e:p=q)
        (v : ((emb p hp pp).some a).1=((emb q hq pq).some b).1) :
        a.1=b.1 ∧ a.2.1=b.2.1 := by
      subst q
      have same := (emb p hp pp).some.injective (Subtype.ext v)
      cases same
      exact ⟨rfl,rfl⟩
    obtain ⟨ik,ij⟩ := agree hI.1.1 hI.1.2 hJ.1.1 hJ.1.2 (i,⟨I,rfl⟩) (k,⟨J,rfl⟩) n ee'
    exact Prod.ext ik (Subtype.ext ij)
  let w (v:A) := (v.1.absNorm:ℝ)^(-s)
  have summ : Summable w := summable_prime_absNorm_rpow (Targets E B) hs
  have bp : Summable (fun v:Bool × A => w v.2) :=
    (summable_prod_of_nonneg (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun _ => summ,Summable.of_finite⟩
  have le := bp.tsum_le_tsum_of_inj j inject (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun v => show w v.2 ≤ ((j v).1.absNorm:ℝ)^(-s) by rw [show (j v).1.absNorm=v.2.1.absNorm from eq v])
    (summable_prime_absNorm_rpow univ hs)
  rw [bp.tsum_prod' (fun _ => summ),tsum_fintype,Fintype.sum_bool] at le
  rw [two_mul]
  exact le

theorem compare (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] (B : ℕ) :
    ∃ p>B, p.Prime ∧ Nat.card (𝓞 K →+* ZMod p)<2*Nat.card (𝓞 E →+* ZMod p) := by
  classical
  by_contra! nope
  have h (p : ℕ) (hp : p>B) (pr : p.Prime) : 2*Nat.card (Fibr E p) ≤ Nat.card (Fibr K p) := by
    rw [←count_homs E p pr,←count_homs K p pr]
    exact nope p hp pr
  obtain ⟨C,tail⟩ := high_tail E B
  obtain ⟨a,low⟩ := log_minus_bounded_le_primeIdealZetaSum E
  obtain ⟨b,up⟩ := primeIdealZetaSum_le_log_plus_bounded K
  have pos : ∀ᶠ s in 𝓝[>] (1:ℝ), 1<s := self_mem_nhdsWithin
  obtain ⟨s,hs,left,right,big⟩ := (pos.and (low.and (up.and
    (tendsto_log_one_div_sub_one_atTop.eventually_gt_atTop (2*a+2*C+b))))).exists
  have double := large_comparison E K B h s hs
  have add := primeIdealZetaSum_union_of_disjoint (S := Targets E B) (T := (Targets E B)ᶜ) disjoint_compl_right hs
  rw [union_compl_self] at add
  linarith [tail s hs]

end
end WeakDensity436

end

/- The fixed-order and radical constructions adapt the related reductions by @marcusbuffett. -/

/-! Rational reductions of an order are counted by its homomorphisms to the
prime field. If each residue of z above the fixed order were rational,
precomposing by the given automorphism would produce two different rational
reductions of the order generated by z above every rational reduction of the
fixed order. The mean number of rational reductions of a number field is one. -/
namespace FixedOrder436
open NumberField

/-- Degree-one primes in two number fields cannot have a pointwise factor of
two in their splitting counts at every sufficiently large rational prime. -/
def H1 : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] (B : ℕ),
    ∃ p > B, p.Prime ∧ Nat.card (𝓞 K →+* ZMod p) < 2*Nat.card (𝓞 E →+* ZMod p)

/-- Away from a finite index, an order and the maximal order in its fraction
field have the same reductions to prime fields. -/
def H2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L)),
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (B : ℕ), ∀ p > B, p.Prime →
      Nonempty ((R →+* ZMod p) ≃ (𝓞 E →+* ZMod p))

lemma finite_hom (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    Finite (𝓞 K →+* ZMod p) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  let f (g : 𝓞 K →+* ZMod p) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := g (b i)
  apply Finite.of_injective f
  intro g h eq
  have lin : g.toIntAlgHom.toLinearMap=h.toIntAlgHom.toLinearMap :=
    b.ext (fun i => congrFun eq i)
  ext x
  exact LinearMap.congr_fun lin x

lemma lift_mod (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L))
    (p : ℕ) [Fact p.Prime] (f : R →+* ZMod p) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (φ : 𝓞 L →+* F),
      ∀ r : R, φ r = ZMod.castHom (m := p) dvd_rfl F (f r) := by
  classical
  have sur : Function.Surjective f := fun x => ⟨(x.val:ℕ),by simp⟩
  letI := RingHom.ker_isMaximal_of_surjective f sur
  letI : Algebra.IsIntegral R (𝓞 L) := Algebra.IsIntegral.tower_top (R := ℤ)
  obtain ⟨Q,hQ,hQf⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) (RingHom.ker f)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective R (𝓞 L))]; exact bot_le)
  let F := 𝓞 L ⧸ Q
  letI : Field F := Ideal.Quotient.field Q
  let φ := Ideal.Quotient.mk Q
  have ker (x : R) : φ x = 0 ↔ f x=0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ Q.comap (algebraMap R (𝓞 L)) ↔ _
    rw [hQf]; rfl
  have pz : (p:F)=0 := by simpa using (ker (p:R)).mpr (by simp)
  letI : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr pz
  refine ⟨F,inferInstance,inferInstance,φ,fun r => ?_⟩
  have diff := (ker (r-((f r).val:ℕ))).mpr (by simp)
  change φ ((r:𝓞 L)-((f r).val:ℕ))=0 at diff
  rw [map_sub,map_natCast,sub_eq_zero] at diff
  rw [diff]
  exact (by simpa only [ZMod.castHom_apply,ZMod.cast_eq_val])

lemma distinguish (L : Type) [Field L] [NumberField L] {x y : 𝓞 L} (h : x ≠ y) :
    ∃ B : ℕ, ∀ p > B, ∀ (F : Type) [Field F] [CharP F p] (φ : 𝓞 L →+* F), φ x ≠ φ y := by
  let I : Ideal (𝓞 L) := Ideal.span {x-y}
  have nz : I.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (by simpa [I,sub_eq_zero] using h)
  refine ⟨I.absNorm,fun p hp F _ _ φ eq => ?_⟩
  have le : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le,Set.singleton_subset_iff]; change φ (x-y)=0; simp [eq]
  have e := le I.absNorm_mem
  change φ (I.absNorm:𝓞 L)=0 at e
  rw [map_natCast,CharP.cast_eq_zero_iff F p] at e
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) e).not_gt hp

lemma descend_hom {S F : Type} [CommRing S] [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (g : S →+* F) (hg : ∀ x, (g x)^p=g x) :
    ∃ h : S →+* ZMod p, ∀ x, ZMod.castHom (m := p) dvd_rfl F (h x)=g x := by
  let j := ZMod.castHom (m := p) dvd_rfl F
  have mem (x : S) : g x ∈ j.range := by
    have hh := (Subfield.mem_bot_iff_pow_eq_self F p).mpr (hg x)
    rw [← ZMod.fieldRange_castHom_eq_bot p] at hh
    exact hh
  let e := RingEquiv.ofBijective j.rangeRestrict ⟨fun _ _ eq => j.injective (congrArg Subtype.val eq),j.rangeRestrict_surjective⟩
  let h := e.symm.toRingHom.comp (g.codRestrict j.range mem)
  refine ⟨h,fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ((g.codRestrict j.range mem) x))

lemma two_lifts {A F : Type} [CommRing A] [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (σ : A ≃+* A) (z : A)
    (R S : Subalgebra ℤ A) (hR : ∀ x, x∈R ↔ σ x=x)
    (hS : S = Algebra.adjoin ℤ ((R : Set A) ∪ {z})) (f : R →+* ZMod p) (φ : A →+* F)
    (fix : ∀ x : R, φ x=ZMod.castHom (m := p) dvd_rfl F (f x))
    (allz : ∀ g : A →+* F, (∀ x, σ x=x → (g x)^p=g x) → (g z)^p=g z)
    (diff : φ (σ z) ≠ φ z) :
    ∃ g h : S →+* ZMod p, g ≠ h ∧ ∀ x : R, ∀ hx : (x:A)∈S, g ⟨x,hx⟩=f x ∧ h ⟨x,hx⟩=f x := by
  let j := ZMod.castHom (m := p) dvd_rfl F
  have res (ψ : A →+* F) (hh : ∀ x:R, ψ x=j (f x)) : ∀ x, σ x=x → (ψ x)^p=ψ x := by
    intro x e
    have eq := hh ⟨x,(hR x).mpr e⟩
    change ψ x=j _ at eq
    rw [eq,←map_pow,ZMod.pow_card]
  have get (ψ : A →+* F) (hh : ∀ x:R, ψ x=j (f x)) : ∃ g : S →+* ZMod p, ∀ x:S, j (g x)=ψ x := by
    let ψ' := (frobenius F p).comp ψ
    have incl : S ≤ AlgHom.equalizer ψ'.toIntAlgHom ψ.toIntAlgHom := by
      rw [hS,Algebra.adjoin_le_iff]
      intro x hx
      change (ψ x)^p = ψ x
      rcases hx with h|h
      · exact res ψ hh x ((hR x).mp h)
      · simpa using (Set.mem_singleton_iff.mp h ▸ allz ψ (res ψ hh))
    exact descend_hom (ψ.comp S.val.toRingHom) (fun x => incl x.2)
  have twice (x:R) : (φ.comp σ.toRingHom) x=j (f x) := by
    change φ (σ x)=_; rw [(hR x).mp x.2,fix x]
  obtain ⟨g,hg⟩ := get φ fix
  obtain ⟨h,hh⟩ := get (φ.comp σ.toRingHom) twice
  have hz : z ∈ S := hS ▸ Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))
  refine ⟨g,h,fun e => diff ((hh ⟨z,hz⟩).symm.trans (e ▸ hg ⟨z,hz⟩)),fun x hx => ?_⟩
  exact ⟨j.injective ((hg ⟨x,hx⟩).trans (fix x)),j.injective ((hh ⟨x,hx⟩).trans (twice x))⟩

theorem main : H1 → H2 → ∀ (L : Type) [Field L] [CharZero L] [NumberField L] [IsGalois ℚ L]
    (σ : (𝓞 L) ≃+* (𝓞 L)) (z : 𝓞 L), σ z ≠ z → ∀ B : ℕ,
    ∃ p > B, p.Prime ∧ ∃ (F : Type) (_ : Field F) (_ : CharP F p) (φ : 𝓞 L →+* F),
      (∀ a : 𝓞 L, σ a = a → (φ a)^p=φ a) ∧ (φ z)^p ≠ φ z := by
  classical
  intro compare maximal L _ _ _ _ σ z hz B
  let R := AlgHom.equalizer σ.toRingHom.toIntAlgHom (AlgHom.id ℤ (𝓞 L))
  let S := Algebra.adjoin ℤ ((R : Set (𝓞 L)) ∪ {z})
  have hR (x : 𝓞 L) : x∈R ↔ σ x=x := Iff.rfl
  have inc : R ≤ S := fun _ h => Algebra.subset_adjoin (Set.mem_union_left _ h)
  obtain ⟨E,_,_,b,hb⟩ := maximal L R
  obtain ⟨K,_,_,c,hc⟩ := maximal L S
  obtain ⟨d,hd⟩ := distinguish L hz
  obtain ⟨p,hp1,hp,counts⟩ := compare E K (max (max b c) (max B d))
  refine ⟨p,by omega,hp,?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r⟩ := hb p (by omega) hp
  obtain ⟨s⟩ := hc p (by omega) hp
  rw [←Nat.card_congr r,←Nat.card_congr s] at counts
  letI := finite_hom K p
  letI : Finite (S →+* ZMod p) := Finite.of_equiv _ s.symm
  by_contra bad
  have no (F : Type) [Field F] [CharP F p] (φ : 𝓞 L →+* F) (h : ∀ x, σ x=x → (φ x)^p=φ x) :
      (φ z)^p=φ z := by by_contra hn; exact bad ⟨F,inferInstance,inferInstance,φ,h,hn⟩
  have lifts (f : R →+* ZMod p) : ∃ g h : S →+* ZMod p, g ≠ h ∧ ∀ x:R, ∀ hx : (x:𝓞 L)∈S, g ⟨x,hx⟩=f x ∧ h ⟨x,hx⟩=f x := by
    obtain ⟨F,_,_,φ,hφ⟩ := lift_mod L R p f
    exact two_lifts σ z R S hR rfl f φ hφ (no F) (hd p (by omega) F φ)
  choose g h ne agree using lifts
  let T (f : R →+* ZMod p) (i : Bool) := if i then g f else h f
  have recover (f : R →+* ZMod p) (i : Bool) (x:R) : T f i ⟨x,inc x.2⟩=f x := by
    cases i <;> simp [T,agree]
  have inj : Function.Injective (fun x : (R →+* ZMod p) × Bool => T x.1 x.2) := by
    rintro ⟨f,i⟩ ⟨f',j⟩ eq
    have ff : f=f' := by
      ext x
      exact (recover f i x).symm.trans ((DFunLike.congr_fun eq ⟨x,inc x.2⟩).trans (recover f' j x))
    subst f'
    cases i <;> cases j
    · rfl
    · exact ((ne f) eq.symm).elim
    · exact ((ne f) eq).elim
    · rfl
  have le := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod,show Nat.card Bool=2 by simp [Nat.card_eq_fintype_card]] at le
  omega
end FixedOrder436

open NumberField
open scoped nonZeroDivisors
namespace OrderCompare

lemma restrictions {A C F : Type*} [CommRing A] [CommRing C] [Field F]
    (j : A →+* C) (hj : Function.Injective j) (s : A) (clear : ∀ x:C, ∃ y:A, j y = j s*x)
    (nz : ∀ f:A →+* F, f s ≠ 0) : Nonempty ((A →+* F) ≃ (C →+* F)) := by
  classical
  choose t ht using clear
  have one : t 1=s := hj (by rw [ht,mul_one])
  have zero : t 0=0 := hj (by rw [ht,mul_zero,map_zero])
  have add (x y : C) : t (x+y)=t x+t y := hj (by rw [map_add,ht,ht,ht,mul_add])
  have mul (x y:C) : t (x*y)*s=t x*t y := hj (by simp only [map_mul,ht]; ring)
  let res (g : C →+* F) := g.comp j
  refine ⟨(Equiv.ofBijective res ⟨?_,?_⟩).symm⟩
  · intro g h e
    have a (x:A) : g (j x)=h (j x) := DFunLike.congr_fun e x
    ext x
    apply mul_left_cancel₀ (nz (h.comp j))
    change h (j s)*g x=h (j s)*h x
    rw [←a s,←map_mul,←ht,a,ht,map_mul,a s]
  · intro f
    let g : C →+* F := {
      toFun := fun x => f (t x)/f s
      map_zero' := by simp [zero]
      map_one' := by simp [one,nz f]
      map_add' := fun x y => by rw [add,map_add,add_div]
      map_mul' := fun x y => by
        have eq := congrArg f (mul x y)
        simp only [map_mul] at eq
        field_simp [nz f]
        exact eq }
    refine ⟨g,?_⟩
    ext a
    have ta : t (j a)=s*a := hj (by rw [ht,map_mul])
    change f (t (j a))/f s=f a
    rw [ta,map_mul,mul_div_cancel_left₀ _ (nz f)]

lemma maximal_aux (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L))
    (E : Type) [Field E] [NumberField E] [Algebra R E] [IsFractionRing R E] :
    ∃ B : ℕ, ∀ p > B, p.Prime →
      Nonempty ((R →+* ZMod p) ≃ (𝓞 E →+* ZMod p)) := by
  classical
  haveI : Module.Finite ℤ R := Module.Finite.of_injective R.val.toLinearMap Subtype.val_injective
  let j : R →+* 𝓞 E := (algebraMap R E).codRestrict (integralClosure ℤ E)
    (fun x => IsIntegral.map_of_comp_eq (RingHom.id ℤ) (algebraMap R E) (Subsingleton.elim _ _) (Algebra.IsIntegral.isIntegral (R := ℤ) x))
  have hj : Function.Injective j := fun x y e => (IsFractionRing.injective R E) (congrArg (fun q:𝓞 E => (q:E)) e)
  let b := Module.Free.chooseBasis ℤ (𝓞 E)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ (fun i => ((b i):E))
  have finite_clear (x : 𝓞 E) : ∃ y : R, j y=j (s:R)*x := by
    choose d hd using hs
    refine ⟨∑ i, (b.repr x i : ℤ) • d i,?_⟩
    have hb (i) : j (d i) = j (s:R)*b i := RingOfIntegers.ext (by
      change (algebraMap R E) (d i) = (algebraMap R E) (s:R)*(b i:E)
      simpa only [Algebra.smul_def] using hd i)
    rw [map_sum]
    conv_rhs => rw [← b.sum_repr x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,hb,mul_smul_comm]
  have sn : ((s:R):𝓞 L) ≠ 0 := fun eq => (nonZeroDivisors.coe_ne_zero s) (Subtype.ext eq)
  obtain ⟨B,hB⟩ := FixedOrder436.distinguish L (x := ((s:R):𝓞 L)) (y := 0) sn
  refine ⟨B,fun p hP hp => ?_⟩
  letI : Fact p.Prime := ⟨hp⟩
  apply restrictions j hj s finite_clear
  intro f hf
  obtain ⟨F,_,_,φ,hφ⟩ := FixedOrder436.lift_mod L R p f
  apply hB p hP F φ
  rw [map_zero,hφ (s:R),hf,map_zero]

lemma maximal (L : Type) [Field L] [NumberField L] (R : Subalgebra ℤ (𝓞 L)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (B : ℕ), ∀ p > B, p.Prime →
      Nonempty ((R →+* ZMod p) ≃ (𝓞 E →+* ZMod p)) := by
  classical
  let E := FractionRing R
  let h : R →+* L := (algebraMap (𝓞 L) L).comp R.val.toRingHom
  have hi : Function.Injective h := (FaithfulSMul.algebraMap_injective (𝓞 L) L).comp Subtype.val_injective
  let u : E →+* L := IsFractionRing.lift hi
  letI : CharZero E := CharZero.of_addMonoidHom (algebraMap R E).toAddMonoidHom ((algebraMap R E).map_one) (IsFractionRing.injective R E)
  letI : FiniteDimensional ℚ E := FiniteDimensional.of_injective u.toRatAlgHom.toLinearMap u.injective
  letI : NumberField E := ⟨⟩
  exact ⟨E,inferInstance,inferInstance,maximal_aux L R E⟩

end OrderCompare
open Polynomial Finset
namespace OrbitResidue

lemma separate {m p : ℕ} (hp : p.Prime) (large : m*m < p)
    {R F : Type} [CommRing R] [Field F] [CharP F p]
    (ψ : R →+* F) (f : Fin m → R →+* F) (point : ∀ x, ∃ i, ψ x=f i x) :
    ∃ i, ∀ x, ψ x=f i x := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! bad
  choose a ha using bad
  let P (i : Fin m) : F[X] := ∑ j : Fin m, monomial j.val (ψ (a j)-f i (a j))
  have nz (i : Fin m) : P i ≠ 0 := by
    intro hz
    have eq := congrArg (fun Q : F[X] => Q.coeff i.val) hz
    rw [show (P i).coeff i.val = ψ (a i)-f i (a i) by
      simp [P,finset_sum_coeff,coeff_monomial,Fin.val_inj]] at eq
    exact ha i (sub_eq_zero.mp (by simpa using eq))
  have deg (i : Fin m) : (P i).natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans j.isLt.le
  let U := univ.biUnion fun i : Fin m => (P i).roots.toFinset
  have cu : U.card ≤ m*m := calc
    _ ≤ ∑ i : Fin m, (P i).roots.toFinset.card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, m := sum_le_sum fun i _ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg i))
    _ = _ := by simp
  let j := ZMod.castHom (m := p) dvd_rfl F
  have sub : univ.image j ⊆ U := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := mem_image.mp hy
    let v : R := ∑ k : Fin m, a k*(t.val : R)^k.val
    obtain ⟨i,hi⟩ := point v
    refine mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (nz i)).mpr ?_)⟩
    have e : j t = (t.val : F) := by
      change ZMod.castHom (m := p) dvd_rfl F t = _
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [map_natCast]
    rw [Polynomial.IsRoot.def,e]
    simp only [v,map_sum,map_mul,map_pow,map_natCast] at hi
    simpa only [P,eval_finsetSum,eval_monomial,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr hi
  have low := card_le_card sub
  rw [card_image_of_injective _ j.injective,card_univ,ZMod.card] at low
  omega

lemma iteration {R : Type} [CommRing R] (σ : R ≃+* R) (n : ℕ) (x : R) :
    (σ : R → R)^[n] x = (σ^n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact congrArg σ ih

lemma conjugate {R F : Type} [CommRing R] [Field F] (σ : R ≃+* R) (m : ℕ)
    (pos : 0 < m) (period : ∀ x : R, (σ : R → R)^[m] x=x)
    (φ ψ : R →+* F) (fix : ∀ x, σ x=x → ψ x=φ x) (x : R) :
    ∃ i : Fin m, ψ x = φ ((σ : R → R)^[i.val] x) := by
  classical
  let g (i : ℕ) : R[X] := X-C ((σ : R → R)^[i] x)
  let P := ∏ i ∈ range m, g i
  have cyc : P.map σ.toRingHom = P := by
    change (Polynomial.mapRingHom σ.toRingHom) (∏ i ∈ range m, g i) = _
    rw [map_prod]
    have step (i : ℕ) : Polynomial.mapRingHom σ.toRingHom (g i) = g (i+1) := by
      simp [g,Function.iterate_succ_apply']
    simp only [step]
    change (∏ i ∈ range m,g (i+1))=∏ i ∈ range m,g i
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [prod_range_succ,prod_range_succ' g]
    congr 1
    simp [g,period]
  have cfix (i : ℕ) : σ (P.coeff i)=P.coeff i := by
    simpa using congrArg (fun Q : R[X] => Q.coeff i) cyc
  have maps : P.map ψ=P.map φ := by ext i; simp [fix _ (cfix i)]
  have root : (P.map ψ).eval (ψ x)=0 := by
    change (Polynomial.evalRingHom (ψ x)) ((Polynomial.mapRingHom ψ) (∏ i ∈ range m,g i))=0
    rw [map_prod,map_prod]
    apply prod_eq_zero (mem_range.mpr pos : 0 ∈ range m)
    simp [g]
  rw [maps] at root
  change (Polynomial.evalRingHom (ψ x)) ((Polynomial.mapRingHom φ) (∏ i ∈ range m,g i))=0 at root
  rw [map_prod,map_prod,Finset.prod_eq_zero_iff] at root
  obtain ⟨i,hi,eq⟩ := root
  exact ⟨⟨i,mem_range.mp hi⟩,sub_eq_zero.mp (by simpa [g] using eq)⟩

theorem orbit {R : Type} [CommRing R] (σ : R ≃+* R) (m p : ℕ)
    (pos : 0 < m) (period : ∀ x, (σ : R → R)^[m] x=x)
    (large : m*m < p) (hp : p.Prime) (F : Type) [Field F] [CharP F p] (φ : R →+* F)
    (fix : ∀ a, σ a=a → (φ a)^p=φ a) : ∃ t : ℕ, ∀ a, (φ a)^p=φ ((σ : R → R)^[t] a) := by
  letI : Fact p.Prime := ⟨hp⟩
  let ψ := (frobenius F p).comp φ
  let f (i : Fin m) := φ.comp (σ^i.val).toRingHom
  obtain ⟨i,hi⟩ := separate hp large ψ f (fun x => by
    obtain ⟨i,eq⟩ := conjugate σ m pos period φ ψ fix x
    refine ⟨i,?_⟩
    rw [iteration] at eq
    exact eq)
  refine ⟨i,fun x => ?_⟩
  rw [iteration]
  exact hi x

end OrbitResidue
open scoped BigOperators
open scoped BigOperators
namespace PrimeKummer436

lemma prime_independence {k : ℕ} [Fact k.Prime] {I F : Type} [Fintype I] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (hdeg : Module.finrank ℚ F < k) (p : I → ℕ) (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (a : I → ZMod k) (x : F) (h : x^k = ∏ i, (p i : F)^(a i).val) : a = 0 := by
  classical
  have hk := (Fact.out : k.Prime)
  let N : ℕ := ∏ i, p i ^ (a i).val
  have eqn : x^k = algebraMap ℚ F (N : ℚ) := by simpa [N] using h
  have eq' := congrArg (Algebra.norm ℚ) eqn
  simp only [map_pow,Algebra.norm_algebraMap] at eq'
  funext i
  haveI : Fact (p i).Prime := ⟨hp i⟩
  have fac : N.factorization (p i) = (a i).val := by
    unfold N
    rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
    rw [Finset.sum_eq_single i]
    · exact Nat.factorization_pow_self (hp i)
    · intro j _ hj
      rw [(hp j).factorization_pow,Finsupp.single_eq_of_ne (fun he => hj (hinj he.symm))]
    · simp
  have hv := congrArg (padicValRat (p i)) eq'
  simp only [padicValRat.pow,← padicValRat_of_nat] at hv
  rw [← Nat.factorization_def N (hp i),fac] at hv
  have degpos := Module.finrank_pos (R := ℚ) (M := F)
  have av := (a i).val_lt
  have eq0 : (a i).val = 0 := by
    have hv' : (k : ℤ) * padicValRat (p i) (Algebra.norm ℚ x) = (Module.finrank ℚ F : ℤ) * ((a i).val : ℤ) := hv
    have hd : (k : ℤ) ∣ (Module.finrank ℚ F : ℤ) * ((a i).val : ℤ) := ⟨_,hv'.symm⟩
    have hdN : k ∣ Module.finrank ℚ F * (a i).val := by exact_mod_cast hd
    rcases hk.dvd_mul.mp hdN with d|d
    · exact False.elim (hdeg.not_ge (Nat.le_of_dvd degpos d))
    · by_contra nz
      exact av.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)
  exact ZMod.val_injective k (by simpa using eq0)

lemma prescribe {k : ℕ} [Fact k.Prime] {I F E : Type} [Fintype I] [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (z : F) (hz : IsPrimitiveRoot z k)
    (b : I → F) (r : I → E) (hr : ∀ i, (r i)^k = algebraMap F E (b i)) (hne : ∀ i, r i ≠ 0)
    (hind : ∀ (a : I → ZMod k) (x : F), x^k = ∏ i, (b i)^(a i).val → a=0)
    (v : I → ZMod k) : ∃ σ : E ≃ₐ[F] E, ∀ i, σ (r i) = r i * (algebraMap F E z)^(v i).val := by
  classical
  have hk := (Fact.out : k.Prime)
  let u := algebraMap F E z
  have hu : IsPrimitiveRoot u k := hz.map_of_injective (algebraMap F E).injective
  have fixed (σ : E ≃ₐ[F] E) : σ u = u := σ.commutes z
  let S : AddSubmonoid (I → ZMod k) := {
    carrier := {a | ∃ σ : E ≃ₐ[F] E, ∀ i, σ (r i) = r i * u^(a i).val}
    zero_mem' := ⟨AlgEquiv.refl,fun i => by simp⟩
    add_mem' := by
      rintro a b ⟨σ,hσ⟩ ⟨τ,hτ⟩
      refine ⟨τ.trans σ,fun i => ?_⟩
      simp only [AlgEquiv.trans_apply,hτ,map_mul,map_pow,hσ,fixed,Pi.add_apply,ZMod.val_add]
      have cyc (n : ℕ) : u^(n%k) = u^n := hu.eq_orderOf ▸ pow_mod_orderOf u n
      rw [cyc,pow_add,mul_assoc] }
  let W : Submodule (ZMod k) (I → ZMod k) := {
    S with
    smul_mem' := fun c a ha => by
      change c • a ∈ S
      have h := S.nsmul_mem ha c.val
      simpa only [← Nat.cast_smul_eq_nsmul (ZMod k),ZMod.natCast_zmod_val] using h }
  suffices W = ⊤ from (show v ∈ W by rw [this]; trivial)
  by_contra hproper
  obtain ⟨g,hg,hker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hproper)
  let a (i : I) := g (Pi.single i 1)
  have repr (t : I → ZMod k) : g t = ∑ i, t i * a i := by
    have eqv : t = ∑ i, t i • Pi.single i (1 : ZMod k) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply,ite_mul,mul_ite]
    conv_lhs => rw [eqv]
    simp [a]
  let w := ∏ i, (r i)^(a i).val
  have invari (σ : E ≃ₐ[F] E) : σ w = w := by
    have character (i : I) : ∃ c : ZMod k, σ (r i) = r i*u^c.val := by
      have root : (σ (r i)/r i)^k = 1 := by
        rw [div_pow,← map_pow,hr,σ.commutes,div_self]
        exact (hr i ▸ pow_ne_zero k (hne i))
      obtain ⟨j,hj,he⟩ := hu.eq_pow_of_pow_eq_one root
      refine ⟨j,?_⟩
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj]
      exact (div_eq_iff (hne i)).mp he.symm |>.trans (mul_comm ..)
    choose c hc using character
    have hcW : c ∈ W := ⟨σ,hc⟩
    have eqz : ∑ i, c i * a i = 0 := (repr c).symm.trans (hker hcW)
    have hd : k ∣ ∑ i, (c i).val * (a i).val := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using eqz)
    change σ (∏ i, (r i)^(a i).val) = _
    simp only [map_prod,map_pow,hc,mul_pow,Finset.prod_mul_distrib,← pow_mul,Finset.prod_pow_eq_pow_sum]
    rw [hu.pow_eq_one_iff_dvd _ |>.mpr hd,mul_one]
  obtain ⟨x,hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed w).mpr invari
  have hx3 : x^k = ∏ i, b i ^ (a i).val := (algebraMap F E).injective (by
    rw [map_pow,hx,map_prod]
    change (∏ i, (r i)^(a i).val)^k = _
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul,Nat.mul_comm,pow_mul,hr,map_pow])
  have zero := hind a x hx3
  apply hg
  apply LinearMap.ext
  intro t
  simp [repr t,zero]

end PrimeKummer436
open Polynomial NumberField
open scoped IntermediateField
namespace PrimeKummer436

lemma lift_roots (k : ℕ) (hk : k.Prime) {I : Type} [Fintype I] (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (v : I → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (σ : (𝓞 L) ≃+* (𝓞 L)) (u : 𝓞 L), IsPrimitiveRoot u k ∧ σ u=u ∧ (∃ m : ℕ, 0 < m ∧ ∀ x, (σ : 𝓞 L → 𝓞 L)^[m] x = x) ∧
      ∀ i, ∃ r : 𝓞 L, r^k = p i ∧ σ r=r*u^(v i) := by
  classical
  letI : Fact k.Prime := ⟨hk⟩
  let g (i : I) : ℚ[X] := X^k - C (p i : ℚ)
  let P := cyclotomic k ℚ * ∏ i, g i
  let L := P.SplittingField
  letI : Polynomial.IsSplittingField ℚ L P := Polynomial.IsSplittingField.splittingField P
  letI : NumberField L := ⟨⟩
  letI : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance,Polynomial.SplittingField.instNormal P⟩
  have pg (i : I) : (g i).natDegree = k := natDegree_X_pow_sub_C
  have neP : P ≠ 0 := mul_ne_zero (cyclotomic_ne_zero k ℚ) (Finset.prod_ne_zero_iff.mpr
    (fun i _ h => by have := pg i; simp [h] at this; exact hk.ne_zero this.symm))
  have root (f : ℚ[X]) (hf : f ∣ P) (hd : 0 < f.natDegree) : ∃ y : L, f.aeval y = 0 := by
    let j := algebraMap ℚ L
    have h := (IsSplittingField.splits L P).of_dvd (map_ne_zero (f := j) neP)
      (map_dvd (mapRingHom j) hf)
    have hd0 : (f.map j).natDegree ≠ 0 := by rw [natDegree_map]; exact hd.ne'
    obtain ⟨y,hy⟩ := h.exists_eval_eq_zero (degree_ne_of_natDegree_ne (n := 0) hd0)
    refine ⟨y,?_⟩
    rw [aeval_def,eval₂_eq_eval_map]
    exact hy
  obtain ⟨u,hu⟩ := root (cyclotomic k ℚ) (dvd_mul_right ..) (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr hk.pos)
  have prim : IsPrimitiveRoot u k := by
    apply isRoot_cyclotomic_iff.mp
    simpa [Polynomial.IsRoot.def,aeval_def,eval₂_eq_eval_map] using hu
  have each (i : I) : ∃ r : L, r^k = p i := by
    obtain ⟨r,hr⟩ := root (g i) (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (dvd_mul_left ..))
      (by rw [pg]; exact hk.pos)
    exact ⟨r,by simpa [g,sub_eq_zero] using hr⟩
  choose r hr using each
  let F : IntermediateField ℚ L := ℚ⟮u⟯
  let u' : F := ⟨u,IntermediateField.mem_adjoin_simple_self ℚ u⟩
  have hu' : IsPrimitiveRoot u' k := prim.of_map_of_injective (f := F.subtype) Subtype.val_injective
  have deg : Module.finrank ℚ F < k := by
    rw [show Module.finrank ℚ F = (minpoly ℚ u).natDegree from IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ u),
      ← cyclotomic_eq_minpoly_rat prim hk.pos,natDegree_cyclotomic]
    exact Nat.totient_lt k hk.one_lt
  have rn (i : I) : r i ≠ 0 := by
    intro hz
    have h := hr i
    rw [hz,zero_pow hk.ne_zero] at h
    exact (Nat.cast_ne_zero.mpr (hp i).ne_zero) h.symm
  obtain ⟨σ,hσ⟩ := prescribe u' hu' (fun i => (p i : F)) r (fun i => by simpa using hr i) rn
    (prime_independence deg p hinj hp) (fun i => (v i : ZMod k))
  let τ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let U : 𝓞 L := ⟨u,prim.isIntegral hk.pos⟩
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,τ,U,?_,?_,?_,?_⟩
  · exact prim.of_map_of_injective (f := algebraMap (𝓞 L) L) (FaithfulSMul.algebraMap_injective (𝓞 L) L)
  · exact Subtype.ext (σ.commutes u')
  · refine ⟨orderOf σ,orderOf_pos _,fun x => Subtype.ext ?_⟩
    have it (j : ℕ) : (((τ : 𝓞 L → 𝓞 L)^[j] x : 𝓞 L) : L) = (σ^j) (x : L) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',pow_succ']
        exact congrArg σ ih
    exact (it _).trans (by rw [pow_orderOf_eq_one]; rfl)
  · intro i
    have integral : IsIntegral ℤ (r i) := IsIntegral.of_pow hk.pos
      ((hr i).symm ▸ (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (p i : ℤ))))
    refine ⟨⟨r i,integral⟩,Subtype.ext (hr i),?_⟩
    apply Subtype.ext
    change σ (r i) = r i*u^(v i)
    have e := hσ i
    change σ (r i) = r i*u^((v i : ZMod k).val) at e
    simpa only [ZMod.val_natCast,prim.eq_orderOf,pow_mod_orderOf] using e

end PrimeKummer436

open NumberField
lemma iterate_radical {R : Type} [CommRing R] (σ : R ≃+* R) (u : R) (hu : σ u=u)
    (r : R) (k : ℕ) (hr : σ r=r*u^k) (t : ℕ) :
    (σ : R → R)^[t] r=r*(u^t)^k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,map_mul,map_pow,map_pow,hu,hr,pow_succ,mul_pow]
    ring

lemma descend {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p]
    (y : F) (hy : y^p=y) : ∃ z : ZMod p, ZMod.castHom (m := p) dvd_rfl F z = y := by
  have h := (Subfield.mem_bot_iff_pow_eq_self F p).mpr hy
  rw [← ZMod.fieldRange_castHom_eq_bot p] at h
  exact h

theorem prescribe_prime (k : ℕ) (hk : k.Prime) (v : ℕ → ℕ) (M B : ℕ) :
    ∃ p>B, p.Prime ∧ k ∣ p-1 ∧ ∃ u:ZMod p, IsPrimitiveRoot u k ∧
      ∀ q:ℕ, q.Prime → q≤M → (q:ZMod p)^((p-1)/k)=u^(v q) := by
  classical
  obtain ⟨Q,hL,hQ⟩ := Nat.exists_infinite_primes (M+1)
  let w (q:ℕ) : ℕ := if q=Q then 1 else v q
  let T := (Finset.range (Q+1)).filter Nat.Prime
  obtain ⟨L,_,_,_,_,σ,u,hu,hs,⟨m,hm,hit⟩,roots⟩ := PrimeKummer436.lift_roots k hk
    (fun i : T => i.val) (fun i => (Finset.mem_filter.mp i.property).2) Subtype.val_injective (fun i => w i.val)
  have haveRoot (q : ℕ) (hq : q.Prime) (h : q≤Q) :
      ∃ r : 𝓞 L, r^k=q ∧ σ r=r*u^(w q) :=
    roots ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hq⟩⟩
  obtain ⟨r0,r5,rs⟩ := haveRoot Q hQ le_rfl
  have rne : r0≠0 := by intro he; rw [he,zero_pow hk.ne_zero] at r5; exact (Nat.cast_ne_zero.mpr hQ.ne_zero) r5.symm
  have w2 : w Q=1 := by simp [w]
  rw [w2,pow_one] at rs
  have moved : σ r0≠r0 := by
    intro he
    have u1 : u=1 := mul_left_cancel₀ rne (rs.symm.trans (he.trans (mul_one r0).symm))
    exact hu.ne_one hk.one_lt u1
  obtain ⟨p,hpB,hp,F,_,_,φ,fixed,moves⟩ := FixedOrder436.main WeakDensity436.compare OrderCompare.maximal L σ r0 moved (max (max B Q) (m*m))
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,hF⟩ := OrbitResidue.orbit σ m p hm hit (by omega) hp F φ fixed
  let j := ZMod.castHom (m := p) dvd_rfl F
  obtain ⟨z,hz⟩ := descend (φ u) (fixed u hs)
  change j z=φ u at hz
  have z5 : z^k=1 := j.injective (by simpa only [map_pow,hz,map_one] using congrArg φ hu.pow_eq_one)
  have wt : z^t≠1 := by
    intro he
    apply moves
    rw [hF,iterate_radical σ u hs r0 1 (by simpa using rs) t,pow_one,map_mul,map_pow,←hz,←map_pow,he,map_one,mul_one]
  have zt5 : (z^t)^k=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,z5,one_pow]
  have prim : IsPrimitiveRoot (z^t) k := isPrimitiveRoot_of_mem_nthRootsFinset hk
    ((Polynomial.mem_nthRootsFinset hk.pos 1).mpr zt5) wt
  have zne : z^t ≠ 0 := by intro he; simp [he,hk.ne_zero] at zt5
  have pd := prim.dvd_of_pow_eq_one (p-1) (ZMod.pow_card_sub_one_eq_one zne)
  refine ⟨p,by omega,hp,pd,z^t,prim,fun q hq hM => ?_⟩
  obtain ⟨r,rc,rσ⟩ := haveRoot q hq (by omega)
  have ec : (φ r)^k = (q : F) := by simpa only [map_pow,map_natCast] using congrArg φ rc
  have en : (q : ZMod p) ≠ 0 := by
    intro he
    have := Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff _ _).mp he)
    omega
  have nz : φ r ≠ 0 := by
    intro er
    apply en
    apply j.injective
    simpa [er,hk.ne_zero] using ec.symm
  have ep : (φ r)^(p-1) = ((φ u)^t)^(w q) := by
    apply mul_left_cancel₀ nz
    calc
      φ r*(φ r)^(p-1) = (φ r)^p := by rw [←pow_succ',Nat.sub_add_cancel hp.pos]
      _ = φ ((σ : 𝓞 L → 𝓞 L)^[t] r) := hF r
      _ = _ := by rw [iterate_radical σ u hs r (w q) rσ t,map_mul,map_pow,map_pow]
  apply j.injective
  simp only [map_pow,map_natCast,hz,← ec,← pow_mul,Nat.mul_div_cancel' pd,ep]
  all_goals simp [w,show q≠Q by omega]


theorem OMA.CubicTriples.realizePattern : OMA.R_Erdos436_erdos_436_variants_three_three_R1.H2 := prescribe_prime 3 (by decide)


theorem OMA.solution : type_of% @Erdos436.erdos_436.variants.three_three := by
  exact OMA.R_Erdos436_erdos_436_variants_three_three_R1.main
    OMA.CubicTriples.searchBound OMA.CubicTriples.realizePattern
