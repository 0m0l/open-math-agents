import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
Source: https://github.com/lefttosolve2/open-math-agents/blob/3849366417bc504f1a5583ec3cbb36b30e8fc5bb/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H1.R1.H1.lean

The subset-bitset and interval-addition lemmas follow the cited merged proof.
As in the (1217, 1289) and (1217, 1291) boxes, the fixed core has three possible exponent patterns. Each has a checked
interval of proper-divisor subset sums, which extends through the two remaining
prime powers. A small search on the penultimate prime rules out tiny excesses.
-/

open Finset

namespace OddWeird1217And1361


private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private theorem covered_mono {D E : Finset ℕ} {a b : ℕ} (h : Covered D a b)
    (hsub : D ⊆ E) : Covered E a b := by
  intro x hx hxb
  obtain ⟨S, hS, hsum⟩ := h x hx hxb
  exact ⟨S, hS.trans hsub, hsum⟩

private theorem covered_insert {D : Finset ℕ} {a b d : ℕ} (hd : d ∉ D)
    (h : Covered D a b) (hgap : a + d ≤ b + 1) : Covered (insert d D) a (b + d) := by
  intro x hx hxb
  by_cases hx' : x ≤ b
  · exact covered_mono h (subset_insert _ _) x hx hx'
  · obtain ⟨S, hS, hsum⟩ := h (x - d) (by omega) (by omega)
    refine ⟨insert d S, insert_subset_insert _ hS, ?_⟩
    rw [sum_insert (fun hm => hd (hS hm)), hsum]
    omega

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let bits := subsetBits ds
    bits ||| (bits <<< d)

private theorem subsetBits_sound {ds : List ℕ} (hnd : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) : ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons d ds ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hnd
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hx, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      refine ⟨insert d t, by simpa using insert_subset_insert d ht, ?_⟩
      rw [sum_insert (fun hm => hnot (List.mem_toFinset.mp (ht hm))), hs]
      omega

private def extendInterval (a : ℕ) : ℕ → List ℕ → ℕ
  | b, [] => b
  | b, d :: ds => if a + d ≤ b + 1 then extendInterval a (b + d) ds else b

private theorem extendInterval_sound {ds rest : List ℕ} {a b : ℕ}
    (hn : (ds ++ rest).Nodup) (hc : Covered ds.toFinset a b) :
    Covered (ds ++ rest).toFinset a (extendInterval a b rest) := by
  induction rest generalizing ds b with
  | nil => simpa [extendInterval] using hc
  | cons d rest ih =>
    rw [extendInterval]
    split
    · rename_i hgap
      have hnd : (ds ++ [d] ++ rest).Nodup := by simpa using hn
      have hnot : d ∉ ds.toFinset := by
        intro hd
        exact (List.nodup_append.mp hn).2.2 d (List.mem_toFinset.mp hd) d (by simp) rfl
      have hci : Covered (ds ++ [d]).toFinset a (b + d) := by
        simpa [Finset.union_comm] using covered_insert hnot hc hgap
      simpa using ih hnd hci
    · exact covered_mono hc (fun d hd => List.mem_toFinset.mpr
        (List.mem_append_left _ (List.mem_toFinset.mp hd)))

private abbrev lower : ℕ := 3654

private def seed : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155, 1217, 1361, 3651, 4083,
    6085]

private def commonTail : List ℕ :=
  [6805, 8519, 9527, 13387, 14971, 18255, 20415, 25557, 28581, 40161, 42595, 44913, 47635,
    66935, 74855, 93709, 104797, 127785, 142905, 200805, 224565, 281127, 314391, 468545,
    523985, 1405635]

private theorem seed_covered : Covered seed.toFinset lower 17543 := by
  have hmask : ((subsetBits seed >>> lower) &&& (2 ^ 13890 - 1)) = 2 ^ 13890 - 1 :=
    by decide +kernel
  intro x hx hx'
  have ht := congrArg (fun b : ℕ => b.testBit (x - lower)) hmask
  have hl : x - lower < 13890 := by change 3654 ≤ x at hx; change x - 3654 < 13890; omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hl, Bool.and_true, show lower + (x - lower) = x by omega] at ht
  exact subsetBits_sound (by decide) ht

private theorem core_interval {m b : ℕ} (rest : List ℕ)
    (hnd : (seed ++ rest).Nodup)
    (hproper : (seed ++ rest).all (fun d => decide (d ∣ m ∧ d < m)) = true)
    (hb : b ≤ extendInterval lower 17543 rest) : Covered m.properDivisors lower b := by
  apply covered_mono (fun x hx hu => extendInterval_sound hnd seed_covered x hx (hu.trans hb))
  intro d hd
  exact Nat.mem_properDivisors.mpr
    (of_decide_eq_true (List.all_eq_true.mp hproper d (List.mem_toFinset.mp hd)))

private theorem scaled_subset {D E : Finset ℕ} {a b c d v : ℕ} (hv : 0 < v)
    (hD : Covered D a b) (hE : Covered E c d) (hcd : c ≤ d)
    (hsep : ∀ i ∈ E, v * i ∉ D) (hstep : a + v ≤ b + 1) :
    Covered (D ∪ E.image (v * ·)) (a + v * c) (b + v * d) := by
  intro x hxa hxb
  let j := min d ((x - a) / v)
  have hjc : c ≤ j := le_min hcd ((Nat.le_div_iff_mul_le hv).mpr (by
    rwa [Nat.mul_comm, Nat.le_sub_iff_add_le (by omega), Nat.add_comm]))
  have hjd : j ≤ d := min_le_left _ _
  have hja : v * j ≤ x - a := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hv).mp (min_le_right _ _)
  have hlow : a ≤ x - v * j := by omega
  have hhigh : x - v * j ≤ b := by
    by_cases h : d ≤ (x - a) / v
    · have he : j = d := min_eq_left h
      rw [he]
      omega
    · have he : j = (x - a) / v := min_eq_right (by omega)
      have hmod := Nat.mod_lt (x - a) hv
      have hdiv := Nat.mod_add_div (x - a) v
      rw [he]
      omega
  obtain ⟨S, hS, hSsum⟩ := hD _ hlow hhigh
  obtain ⟨T, hT, hTsum⟩ := hE j hjc hjd
  have hdj : Disjoint S (T.image (v * ·)) := by
    refine disjoint_left.mpr ?_
    intro i hi hti
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hti
    exact hsep k (hT hk) (hS hi)
  refine ⟨S ∪ T.image (v * ·), union_subset_union hS (image_subset_image hT), ?_⟩
  rw [sum_union hdj, sum_image (mul_right_injective₀ hv.ne').injOn, ← mul_sum, hSsum, hTsum]
  omega

private theorem properDivisors_mono {u v : ℕ} (hv : 0 < v) (hd : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hd, hlt.trans_le (Nat.le_of_dvd hv hd)⟩

set_option maxRecDepth 20000 in
private theorem cover_prime_power {m p b : ℕ} (hm : 0 < m) (hp : p.Prime) (hnp : ¬ p ∣ m)
    (hbudget : lower + p * lower ≤ b) (hc : Covered m.properDivisors lower b) (k : ℕ) :
    Covered (m * p ^ k).properDivisors lower (b * p ^ k) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    let v := p ^ (k + 1)
    have hv : 0 < v := pow_pos hp.pos _
    have hk : 0 < p ^ k := pow_pos hp.pos _
    have hpw : v = p ^ k * p := pow_succ _ _
    have hdiv : m * p ^ k ∣ m * v := by
      rw [hpw, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsub := properDivisors_mono (Nat.mul_pos hm hv) hdiv
    have hscaled : m.properDivisors.image (v * ·) ⊆ (m * v).properDivisors := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
      obtain ⟨hid, hilt⟩ := Nat.mem_properDivisors.mp hi
      rw [mul_comm m v]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left v hid, Nat.mul_lt_mul_of_pos_left hilt hv⟩
    have hsep : ∀ i ∈ m.properDivisors, v * i ∉ (m * p ^ k).properDivisors := by
      intro i _ hi
      have hd := (Nat.mem_properDivisors.mp hi).1
      have hpd : v ∣ m * p ^ k := (dvd_mul_right v i).trans hd
      rw [hpw, mul_comm m (p ^ k)] at hpd
      exact hnp (Nat.dvd_of_mul_dvd_mul_left hk hpd)
    have hgap : lower + v * lower ≤ b * p ^ k := by
      calc
        lower + v * lower ≤ lower * p ^ k + v * lower := by
          exact Nat.add_le_add_right (by
            simpa only [mul_one] using
              Nat.mul_le_mul_left lower (Nat.one_le_iff_ne_zero.mpr hk.ne')) _
        _ = (lower + p * lower) * p ^ k := by rw [hpw]; ring
        _ ≤ b * p ^ k := Nat.mul_le_mul_right _ hbudget
    have hstep : lower + v ≤ b * p ^ k + 1 := by
      have h := Nat.mul_le_mul_left v (show 1 ≤ lower by decide)
      omega
    have his := covered_mono (scaled_subset hv ih hc (by omega) hsep hstep)
      (union_subset hsub hscaled)
    intro x hx hx'
    by_cases h : x ≤ b * p ^ k
    · exact covered_mono ih hsub x hx h
    · apply his x (hgap.trans (Nat.lt_of_not_ge h).le)
      exact hx'.trans (by rw [mul_comm v b]; exact Nat.le_add_left _ _)

private def sumDiv (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

private theorem powerSum_eq (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private theorem sumDiv_mul_pow {m p : ℕ} (hp : p.Prime) (hnp : ¬ p ∣ m) (e : ℕ) :
    sumDiv (m * p ^ e) = sumDiv m * powerSum p e := by
  unfold sumDiv
  rw [((hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right e).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp, powerSum_eq]

private theorem powerSum_bound {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    powerSum p e * (b - 1) ≤ p ^ e * b := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    have h : powerSum p e * (b - 1) ≤ p ^ (e + 1) := by
      exact ih.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hbp)
    calc
      _ = powerSum p e * (b - 1) + p ^ (e + 1) * (b - 1) := by
        rw [powerSum, add_mul]
      _ ≤ p ^ (e + 1) + p ^ (e + 1) * (b - 1) := Nat.add_le_add_right h _
      _ = p ^ (e + 1) * ((b - 1) + 1) := by ring
      _ = p ^ (e + 1) * b := by rw [Nat.sub_add_cancel (by omega)]

private theorem excess_pseudoperfect {n : ℕ} (hA : n.Abundant) {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) (hDsum : ∑ d ∈ D, d = sumDiv n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hA.pos, n.properDivisors \ D, sdiff_subset, ?_⟩
  have hs := sum_sdiff (f := fun d : ℕ => d) hD
  have hab : 2 * n < sumDiv n := Nat.abundant_iff_sum_divisors.mp hA
  rw [sumDiv, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hab hDsum
  omega

private def coreNumber (e f : ℕ) : ℕ := 1155 * 1217 ^ e * 1361 ^ f

private def coreSigma (e f : ℕ) : ℕ := 2304 * powerSum 1217 e * powerSum 1361 f

private theorem core_pos (e f : ℕ) : 0 < coreNumber e f := by unfold coreNumber; positivity

private theorem prime_not_dvd_core {p : ℕ} (hp : p.Prime) (h : 1363 ≤ p) (e f : ℕ) :
    ¬ p ∣ coreNumber e f := by
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · rcases hp.dvd_mul.mp hd with hd | hd
    · have := Nat.le_of_dvd (show 0 < 1155 by decide) hd; omega
    · have := Nat.le_of_dvd (show 0 < 1217 by decide) (hp.dvd_of_dvd_pow hd); omega
  · have := Nat.le_of_dvd (show 0 < 1361 by decide) (hp.dvd_of_dvd_pow hd); omega

set_option maxRecDepth 20000 in
private theorem coreSigma_correct (e f : ℕ) : sumDiv (coreNumber e f) = coreSigma e f := by
  have h1361 : ¬ 1361 ∣ 1155 * 1217 ^ e := by
    intro hd
    have hp : Nat.Prime 1361 := by decide
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact (by decide : ¬ 1361 ∣ 1155) hd
    · exact (by decide : ¬ 1361 ∣ 1217) (hp.dvd_of_dvd_pow hd)
  unfold coreNumber coreSigma
  rw [sumDiv_mul_pow (by decide : Nat.Prime 1361) h1361,
    sumDiv_mul_pow (by decide : Nat.Prime 1217) (by decide : ¬ 1217 ∣ 1155),
    show sumDiv 1155 = 2304 by decide +kernel]

private theorem core_covered {e f : ℕ} (hef : e = 1 ∧ f = 1 ∨ e = 2 ∧ f = 1 ∨ e = 1 ∧ f = 2) :
    Covered (coreNumber e f).properDivisors lower (coreNumber e f / 2) := by
  rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply core_interval (commonTail ++
      [1571955, 1656337, 4969011, 8281685, 11594359, 18219707, 24845055, 34783077, 54659121,
        57971795, 91098535, 127537949, 173915385, 273295605, 382613847, 637689745]) <;> decide +kernel
  · apply core_interval (commonTail ++
      [1481089, 1571955, 1656337, 4443267, 4969011, 7405445, 8281685, 10367623, 11594359,
        16291979, 18219707, 22216335, 24845055, 31102869, 34783077, 48875937, 51838115,
        54659121, 57971795, 81459895, 91098535, 114043853, 127537949, 155514345, 173915385,
        244379685, 273295605, 342131559, 382613847, 570219265, 637689745, 1710657795,
        1913069235, 2015762129, 6047286387, 10078810645, 14110334903, 22173383419,
        30236431935, 42331004709, 66520150257, 70551674515, 110866917095, 155213683933,
        211655023545, 332600751285, 465641051799, 776068419665]) <;> decide +kernel
  · apply core_interval (commonTail ++
      [1571955, 1656337, 1852321, 4969011, 5556963, 8281685, 9261605, 11594359, 12966247,
        18219707, 20375531, 24845055, 27784815, 34783077, 38898741, 54659121, 57971795,
        61126593, 64831235, 91098535, 101877655, 127537949, 142628717, 173915385, 194493705,
        273295605, 305632965, 382613847, 427886151, 637689745, 713143585, 1913069235,
        2139430755, 2254274657, 6762823971, 11271373285, 15779922599, 24797021227,
        33814119855, 47339767797, 74391063681, 78899612995, 123985106135, 173579148589,
        236698838985, 371955318405, 520737445767, 867895742945]) <;> decide +kernel

private def boxNumber (e f g h r s : ℕ) : ℕ := coreNumber e f * r ^ g * s ^ h

private def boxSigma (e f g h r s : ℕ) : ℕ := coreSigma e f * powerSum r g * powerSum s h

private def ratioNum (u v : ℕ) : ℕ := 2304 * 1217 * 1361 * u * v

private def ratioDen (u v : ℕ) : ℕ := 1155 * 1216 * 1360 * (u - 1) * (v - 1)

private theorem box_bound {r s u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hur : u ≤ r) (hvs : v ≤ s) (e f g h : ℕ) :
    boxSigma e f g h r s * ratioDen u v ≤ boxNumber e f g h r s * ratioNum u v := by
  have h1 := powerSum_bound (p := 1217) (b := 1217) (by decide) le_rfl e
  have h2 := powerSum_bound (p := 1361) (b := 1361) (by decide) le_rfl f
  have h3 := powerSum_bound hu hur g
  have h4 := powerSum_bound hv hvs h
  calc
    _ = (2304 * 1155) * ((powerSum 1217 e * (1217 - 1)) * (powerSum 1361 f * (1361 - 1)) *
        (powerSum r g * (u - 1)) * (powerSum s h * (v - 1))) := by
      unfold boxSigma coreSigma ratioDen; ring
    _ ≤ (2304 * 1155) * ((1217 ^ e * 1217) * (1361 ^ f * 1361) *
        (r ^ g * u) * (s ^ h * v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
    _ = _ := by unfold boxNumber coreNumber ratioNum; ring

private theorem exponent_bound {r s e f g h : ℕ} (hr : 1363 ≤ r) (hs : r + 2 ≤ s)
    (hn : boxNumber e f g h r s < 10 ^ 21) : e + f + g + h ≤ 5 := by
  have hpow : 1155 * 1217 ^ (e + f + g + h) ≤ boxNumber e f g h r s := by
    rw [pow_add, pow_add, pow_add]
    unfold boxNumber coreNumber
    simp only [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 1217 ≤ 1361) _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 1217 ≤ r) _)
          (Nat.pow_le_pow_left (by omega : 1217 ≤ s) _))))
  by_contra hh
  have h6 : 1155 * 1217 ^ 6 ≤ 1155 * 1217 ^ (e + f + g + h) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact (by decide : ¬ (1155 * 1217 ^ 6 < (10 : ℕ) ^ 21)) (h6.trans_lt (hpow.trans_lt hn))

private theorem narrow_prime_range {r s e f g h : ℕ} (hr : 1363 ≤ r) (hs : r + 2 ≤ s)
    (hab : 2 * boxNumber e f g h r s < boxSigma e f g h r s) : r < 2000 ∧ s < 4500 := by
  constructor
  · by_contra! hb
    have hbnd := box_bound (r := r) (s := s) (u := 2000) (v := 2000)
      (by decide) (by decide) hb (by omega) e f g h
    have h' := Nat.mul_lt_mul_of_pos_right hab (show 0 < ratioDen 2000 2000 by decide)
    have hk := Nat.mul_le_mul_left (boxNumber e f g h r s)
      (show ratioNum 2000 2000 ≤ 2 * ratioDen 2000 2000 by decide)
    have hk' : boxNumber e f g h r s * ratioNum 2000 2000 ≤
        (2 * boxNumber e f g h r s) * ratioDen 2000 2000 := by
      calc
        _ ≤ boxNumber e f g h r s * (2 * ratioDen 2000 2000) := hk
        _ = _ := by ring
    exact (not_lt_of_ge (hbnd.trans hk')) h'
  · by_contra! hb
    have hbnd := box_bound (r := r) (s := s) (u := 1363) (v := 4500)
      (by decide) (by decide) hr hb e f g h
    have h' := Nat.mul_lt_mul_of_pos_right hab (show 0 < ratioDen 1363 4500 by decide)
    have hk := Nat.mul_le_mul_left (boxNumber e f g h r s)
      (show ratioNum 1363 4500 ≤ 2 * ratioDen 1363 4500 by decide)
    have hk' : boxNumber e f g h r s * ratioNum 1363 4500 ≤
        (2 * boxNumber e f g h r s) * ratioDen 1363 4500 := by
      calc
        _ ≤ boxNumber e f g h r s * (2 * ratioDen 1363 4500) := hk
        _ = _ := by ring
    exact (not_lt_of_ge (hbnd.trans hk')) h'

private def noSmall (X Y k s : ℕ) : Bool :=
  let excess := X * powerSum s k - Y * s ^ k
  decide (excess = 0 ∨ lower ≤ excess)

private def checkGap (e f g h r : ℕ) : Bool :=
  let X := coreSigma e f * powerSum r g
  let Y := 2 * (coreNumber e f * r ^ g)
  let D := Y - X
  let q := X / D
  decide (lower ≤ X) && decide (lower ≤ D) &&
    noSmall X Y h (if h = 1 then q else q + 1)

private def Patterns (e f g h : ℕ) : Prop :=
  (e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1) ∨ (e = 2 ∧ f = 1 ∧ g = 1 ∧ h = 1) ∨
  (e = 1 ∧ f = 2 ∧ g = 1 ∧ h = 1) ∨ (e = 1 ∧ f = 1 ∧ g = 2 ∧ h = 1) ∨
  (e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem gap_checked {e f g h r : ℕ} (hp : Patterns e f g h)
    (hr : 1363 ≤ r) (hr' : r < 2000) : checkGap e f g h r = true := by
  have hm : r ∈ List.range' 1363 637 := List.mem_range'_1.mpr ⟨hr, by omega⟩
  rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals exact List.all_eq_true.mp (by decide +kernel : (List.range' 1363 637).all (checkGap _ _ _ _) = true) _ hm

private theorem tiny_excess_index {X Y s h : ℕ} (hX : lower ≤ X) (hD : lower ≤ Y - X)
    (hh : h = 1 ∨ h = 2)
    (hE : 0 < X * powerSum s h - Y * s ^ h)
    (hsmall : X * powerSum s h - Y * s ^ h < lower) :
    s = if h = 1 then X / (Y - X) else X / (Y - X) + 1 := by
  let D := Y - X
  have hp : 0 < D := (by decide : 0 < lower).trans_le hD
  have hY : Y = X + D := by
    change 0 < Y - X at hp
    change Y = X + (Y - X)
    omega
  let q := X / D
  have hq : D * q ≤ X := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp le_rfl
  have hq' : X < D * (q + 1) := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q)
  rcases hh with rfl | rfl
  · change s = q
    have hId : X * powerSum s 1 + D * s = Y * s ^ 1 + X := by
      rw [hY]; simp [powerSum]; ring
    have hs1 : D * s ≤ X := by omega
    have hs2 : X < D * (s + 1) := by rw [mul_add, mul_one]; omega
    have hle := (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm] : s * D ≤ X)
    have hlt := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm] : X < (s + 1) * D)
    change s ≤ q at hle
    change q < s + 1 at hlt
    omega
  · change s = q + 1
    have hId : X * powerSum s 2 + s * (D * s) = Y * s ^ 2 + (X + s * X) := by
      rw [hY]; simp [powerSum]; ring
    have hlo : q < s := by
      by_contra! hle
      have hz := Nat.mul_le_mul_left s ((Nat.mul_le_mul_left D hle).trans hq)
      omega
    have hhi : s < q + 2 := by
      by_contra! hle
      have h₁ : D * (q + 2) ≤ D * s := Nat.mul_le_mul_left _ hle
      have h₂ : X + D ≤ D * s := by rw [show q + 2 = (q + 1) + 1 by omega, mul_add, mul_one] at h₁; omega
      have h₃ := Nat.mul_le_mul_left s h₂
      rw [mul_add] at h₃
      rw [mul_comm s D] at h₃
      omega
    omega

private theorem box_excess_lower {r s e f g h : ℕ} (hp : Patterns e f g h)
    (hr : 1363 ≤ r) (hr' : r < 2000)
    (hab : 2 * boxNumber e f g h r s < boxSigma e f g h r s) :
    lower ≤ boxSigma e f g h r s - 2 * boxNumber e f g h r s := by
  have hg := gap_checked hp hr hr'
  let X := coreSigma e f * powerSum r g
  let Y := 2 * (coreNumber e f * r ^ g)
  have heq : boxSigma e f g h r s - 2 * boxNumber e f g h r s =
      X * powerSum s h - Y * s ^ h := by
    unfold boxNumber boxSigma X Y
    rw [mul_assoc 2]
  have hE : 0 < X * powerSum s h - Y * s ^ h := heq ▸ Nat.sub_pos_of_lt hab
  rw [heq]
  by_contra! hsmall
  change (decide (lower ≤ X) && decide (lower ≤ Y - X) &&
    noSmall X Y h (if h = 1 then X / (Y - X) else X / (Y - X) + 1)) = true at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  have hh : h = 1 ∨ h = 2 := by rcases hp with a | a | a | a | a <;> tauto
  have hi := tiny_excess_index hg.1.1 hg.1.2 hh hE hsmall
  have hex := hg.2
  rw [← hi] at hex
  exact (of_decide_eq_true hex).elim (Nat.ne_of_gt hE) (Nat.not_le.mpr hsmall)

set_option maxRecDepth 20000 in
private theorem exclude_box {r s e f g h : ℕ} (hr : 1363 ≤ r) (hrs : r + 2 ≤ s)
    (hrp : r.Prime) (hsp : s.Prime) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hn : boxNumber e f g h r s < 10 ^ 21) (hw : (boxNumber e f g h r s).Weird) : False := by
  let m := coreNumber e f
  let n := boxNumber e f g h r s
  let B := m / 2
  have hrnd := prime_not_dvd_core hrp hr e f
  have hsnd : ¬ s ∣ m * r ^ g := by
    intro hd
    rcases hsp.dvd_mul.mp hd with hd | hd
    · exact prime_not_dvd_core hsp (by omega) e f hd
    · have := Nat.le_of_dvd hrp.pos (hsp.dvd_of_dvd_pow hd); omega
  have hsig : sumDiv n = boxSigma e f g h r s := by
    unfold n boxNumber boxSigma
    rw [sumDiv_mul_pow hsp hsnd, sumDiv_mul_pow hrp hrnd, coreSigma_correct]
  have hab : 2 * n < boxSigma e f g h r s := by
    rw [← hsig]; exact Nat.abundant_iff_sum_divisors.mp hw.1
  have ⟨hrlt, hslt⟩ := narrow_prime_range hr hrs hab
  have hexp := exponent_bound hr hrs hn
  have hpat : Patterns e f g h := by unfold Patterns; omega
  have hcore : e = 1 ∧ f = 1 ∨ e = 2 ∧ f = 1 ∨ e = 1 ∧ f = 2 := by omega
  have hsize : 3654 + 4500 * 3654 ≤ B := by
    rcases hcore with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hbudget (p : ℕ) (hp : p ≤ 4500) : lower + p * lower ≤ B :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right lower hp) lower).trans hsize
  have hmp : 0 < m := core_pos _ _
  have hcovr := cover_prime_power hmp hrp hrnd (hbudget r (by omega)) (core_covered hcore) g
  have hpowr : 0 < r ^ g := pow_pos hrp.pos _
  have hB : B ≤ B * r ^ g := by simpa using Nat.mul_le_mul_left B (Nat.one_le_iff_ne_zero.mpr hpowr.ne')
  have hcov := cover_prime_power (Nat.mul_pos hmp hpowr) hsp hsnd
    ((hbudget s hslt.le).trans hB) hcovr h
  have hmul : n ≤ (2 * B + 1) * r ^ g * s ^ h :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [B]; omega))
  have hhalf : boxSigma e f g h r s - 2 * n ≤ B * r ^ g * s ^ h := by
    let A := boxSigma e f g h r s
    have hbn := box_bound (r := r) (s := s) (u := 1363) (v := 1363)
      (by decide) (by decide) hr (by omega) e f g h
    have hratio : ratioNum 1363 1363 * 100 ≤ ratioDen 1363 1363 * 201 := by decide
    have hNat : 100 * A ≤ 201 * n := by
      apply Nat.le_of_mul_le_mul_right (c := ratioDen 1363 1363) _
        (show 0 < ratioDen 1363 1363 by decide)
      calc
        _ = 100 * (A * ratioDen 1363 1363) := by ring
        _ ≤ 100 * (n * ratioNum 1363 1363) := Nat.mul_le_mul_left _ hbn
        _ = n * (ratioNum 1363 1363 * 100) := by ring
        _ ≤ n * (ratioDen 1363 1363 * 201) := Nat.mul_le_mul_left _ hratio
        _ = _ := by ring
    have hBr : (2 * B + 1) * r ^ g * s ^ h ≤ 100 * (B * r ^ g * s ^ h) := by
      calc
        _ ≤ (100 * B) * r ^ g * s ^ h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    change A - 2 * n ≤ _
    omega
  have hlower := box_excess_lower hpat hr hrlt hab
  rw [← hsig] at hlower hhalf
  obtain ⟨D, hD, hsum⟩ := hcov _ hlower hhalf
  exact hw.2 (excess_pseudoperfect hw.1 hD hsum)

end OddWeird1217And1361

open OddWeird1217And1361 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H3_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro xs ys ⟨hx₀, hy, hlen⟩ _
  obtain ⟨⟨p₁, a₁⟩, xs₁, ha₁, hx₁, rfl⟩ := List.forall₂_cons_left_iff.mp hx₀
  obtain ⟨⟨p₂, a₂⟩, xs₂, ha₂, hx₂, rfl⟩ := List.forall₂_cons_left_iff.mp hx₁
  obtain ⟨⟨p₃, a₃⟩, xs₃, ha₃, hx₃, rfl⟩ := List.forall₂_cons_left_iff.mp hx₂
  obtain ⟨⟨p₄, a₄⟩, xs₄, ha₄, hx₄, rfl⟩ := List.forall₂_cons_left_iff.mp hx₃
  obtain ⟨⟨p₅, e⟩, xs₅, he, hx₅, rfl⟩ := List.forall₂_cons_left_iff.mp hx₄
  obtain ⟨⟨p₆, f⟩, xs₆, hf, hx₆, rfl⟩ := List.forall₂_cons_left_iff.mp hx₅
  have hnil : xs₆ = [] := List.forall₂_nil_left_iff.mp hx₆
  subst xs₆
  obtain ⟨_, hp₁, _, ha₁⟩ := ha₁
  obtain ⟨_, hp₂, _, ha₂⟩ := ha₂
  obtain ⟨_, hp₃, _, ha₃⟩ := ha₃
  obtain ⟨_, hp₄, _, ha₄⟩ := ha₄
  obtain ⟨_, hp₅, he, _⟩ := he
  obtain ⟨_, hp₆, hf, _⟩ := hf
  have h₁ := ha₁ rfl
  have h₂ := ha₂ rfl
  have h₃ := ha₃ rfl
  have h₄ := ha₄ rfl
  dsimp at hp₁ hp₂ hp₃ hp₄ hp₅ hp₆ h₁ h₂ h₃ h₄
  subst p₁ p₂ p₃ p₄ p₅ p₆ a₁ a₂ a₃ a₄
  rcases ys with _ | ⟨⟨r, g⟩, _ | ⟨⟨s, h⟩, ys⟩⟩
  · simp at hlen
  · simp at hlen
  · have hnil : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst ys
    obtain ⟨hr, _, hrp, _, hg, hrs, _, hsp, _, hh, _⟩ := hy
    intro n hn hw _
    have heq : n = boxNumber e f g h r s := by
      dsimp only [n, List.append, List.map, List.prod, Prod.fst, Prod.snd]
      unfold boxNumber coreNumber
      norm_num
      ring
    rw [heq] at hn hw
    exact exclude_box hr hrs hrp hsp he hf hg hh hn hw
