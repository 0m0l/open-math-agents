import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

/-!
Eliminate the support containing 3, 5, 7 and 11. The certificate for the
proper divisors of 1155 is extended symbolically in the penultimate prime,
and a single divisor involving the last prime bridges the final interval.
The residual hypotheses retain the support bounds from the existing R1.
The bitset reflection step follows the six-prime 13 argument by @zianyan233.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R2

open ArithmeticFunction Finset
open scoped BigOperators

private lemma sigma_mul_coprime {a b : ℕ} (h : a.Coprime b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_pos {m : ℕ} (hm : 0 < m) : 0 < sigma 1 m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma sigma_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_geom {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ e * p := by
  have hpred : p - 1 + 1 = p := by have := hp.two_le; omega
  induction e with
  | zero => simp [hpred]
  | succ e ih =>
    rw [sigma_succ hp, pow_succ]
    have h1 := congrArg (fun x : ℕ => x * p) ih
    nlinarith only [h1, hpred]

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_succ hp 0
  simpa only [zero_add, pow_one, pow_zero, sigma_one_apply, Nat.divisors_one,
    Finset.sum_singleton, one_mul] using h

private lemma sigma_core : sigma 1 1155 = 2304 := by
  change sigma 1 (3 * 5 * 7 * 11) = 2304
  rw [sigma_mul_coprime (show (3 * 5 * 7 : ℕ).Coprime 11 by decide),
    sigma_mul_coprime (show (3 * 5 : ℕ).Coprime 7 by decide),
    sigma_mul_coprime (show (3 : ℕ).Coprime 5 by decide),
    sigma_prime (by decide : Nat.Prime 3), sigma_prime (by decide : Nat.Prime 5),
    sigma_prime (by decide : Nat.Prime 7), sigma_prime (by decide : Nat.Prime 11)]

private lemma sigma_core_sq {r k : ℕ} (hr : r.Prime)
    (hc : (r ^ 2).Coprime k) :
    sigma 1 (r ^ 2 * k) = (r ^ 2 + r + 1) * sigma 1 k := by
  rw [sigma_mul_coprime hc, sigma_one_apply_prime_pow hr]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  ring

private lemma coprime_core {p : ℕ} (hp : p.Prime) (h : 11 < p) :
    p.Coprime 1155 := by
  have cp (r : ℕ) (hr : 0 < r) (hpr : r < p) : p.Coprime r :=
    (hp.coprime_iff_not_dvd).mpr (fun hd => (Nat.le_of_dvd hr hd).not_gt hpr)
  change p.Coprime (3 * 5 * 7 * 11)
  exact ((cp 3 (by decide) (by omega)).mul_right
    ((cp 5 (by decide) (by omega)))).mul_right (cp 7 (by decide) (by omega))
    |>.mul_right (cp 11 (by decide) h)

private lemma primitive_def {n d : ℕ} (hprim : ∀ x ∈ n.properDivisors, x.Deficient)
    (hd : d ∣ n) (h : d < n) : sigma 1 d < 2 * d := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hh : ∑ i ∈ d.properDivisors, i < d := hprim d (Nat.mem_properDivisors.mpr ⟨hd, h⟩)
  omega

private lemma abundant_sig {n : ℕ} (ha : n.Abundant) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp ha

private lemma of_excess {n : ℕ} (ha : n.Abundant) {T : Finset ℕ}
    (hT : T ⊆ n.properDivisors) (hs : ∑ d ∈ T, d = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨ha.pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hsig := Nat.abundant_iff_sum_divisors.mp ha
  rw [sigma_one_apply] at hs
  omega

private def coreDivs : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let b := mask ds; b ||| (b <<< d)

private lemma subset_of_bit :
    ∀ {ds : List ℕ} {x : ℕ}, ds.Nodup → (mask ds).testBit x = true →
      ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = x
  | [], x, _, hb => by
    simp only [mask, Nat.testBit_one_eq_true_iff_self_eq_zero] at hb
    subst x
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, hb => by
    obtain ⟨hd, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [mask, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · obtain ⟨T, hT, hs⟩ := subset_of_bit hnd' hb
      exact ⟨T, hT.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hs⟩
    · rw [Nat.testBit_shiftLeft] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨hxd, hb⟩ := hb
      obtain ⟨T, hT, hs⟩ := subset_of_bit hnd' hb
      have hdT : d ∉ T := fun h => hd (List.mem_toFinset.mp (hT h))
      refine ⟨insert d T, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d hT
      · rw [Finset.sum_insert hdT, hs]; omega

private def Band (D : Finset ℕ) : Prop :=
  ∀ x, 3 ≤ x → x + 3 ≤ ∑ d ∈ D, d → ∃ T ⊆ D, ∑ d ∈ T, d = x

private lemma core_nd : coreDivs.Nodup := by decide

private lemma core_sum : ∑ d ∈ coreDivs.toFinset, d = 1149 := by
  change coreDivs.toFinset.sum id = 1149
  rw [List.sum_toFinset id core_nd]
  decide

private lemma core_mem {d : ℕ} (hd : d ∈ coreDivs.toFinset) :
    d ∣ 1155 ∧ d < 1155 := by
  have h : ∀ d ∈ coreDivs, 1155 % d == 0 && decide (d < 1155) = true := by
    decide
  have hb := h d (List.mem_toFinset.mp hd)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  exact ⟨Nat.dvd_of_mod_eq_zero hb.1, hb.2⟩

private lemma core_band : Band coreDivs.toFinset := by
  intro x hx hsum
  rw [core_sum] at hsum
  let b := (1 <<< 1144) - 1
  have ht : ((mask coreDivs >>> 3) &&& b) = b := by decide
  have he := congrArg (fun a : ℕ => a.testBit (x - 3)) ht
  have hi : x - 3 < 1144 := by omega
  simp only [b, Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true] at he
  rw [show 3 + (x - 3) = x by omega] at he
  exact subset_of_bit core_nd he

private lemma band_insert {D : Finset ℕ} {d : ℕ} (hd : d ∉ D) (hD : Band D)
    (hstep : d + 5 ≤ ∑ x ∈ D, x) : Band (insert d D) := by
  intro x hx hxs
  rw [Finset.sum_insert hd] at hxs
  by_cases h : x + 3 ≤ ∑ y ∈ D, y
  · obtain ⟨T, hT, hs⟩ := hD x hx h
    exact ⟨T, hT.trans (Finset.subset_insert d _), hs⟩
  · obtain ⟨T, hT, hs⟩ := hD (x - d) (by omega) (by omega)
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    rw [Finset.sum_insert (fun ht => hd (hT ht)), hs]
    omega

private def steps : ℕ → List ℕ → Bool
  | _, [] => true
  | acc, d :: ds => decide (d ≤ acc + 2) && steps (acc + d) ds

private lemma scaledSteps {t : ℕ} (ht : 0 < t) :
    ∀ {ds : List ℕ} {acc : ℕ} {D : Finset ℕ},
      ds.Nodup → (∀ d ∈ ds, t * d ∉ D) → steps acc ds = true →
      5 + t * (acc + 2) ≤ ∑ x ∈ D, x → Band D →
      Band (D ∪ ds.toFinset.image (t * ·))
  | [], _, _, _, _, _, _, h => by simpa using h
  | d :: ds, acc, D, hnd, hdis, hs, hbound, hD => by
    obtain ⟨hd, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [steps, Bool.and_eq_true, decide_eq_true_eq] at hs
    have htd := hdis d (by simp)
    have hstep : t * d + 5 ≤ ∑ x ∈ D, x := by
      have h := Nat.mul_le_mul_left t hs.1
      omega
    have hdis' : ∀ x ∈ ds, t * x ∉ insert (t * d) D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with he | hm
      · exact hd ((Nat.eq_of_mul_eq_mul_left ht he) ▸ hx)
      · exact hdis x (by simp [hx]) hm
    have hbound' : 5 + t * ((acc + d) + 2) ≤ ∑ x ∈ insert (t * d) D, x := by
      rw [Finset.sum_insert htd, show acc + d + 2 = d + (acc + 2) by omega, Nat.mul_add]
      omega
    have h := scaledSteps ht hnd' hdis' hs.2 hbound' (band_insert htd hD hstep)
    simpa only [List.toFinset_cons, Finset.image_insert, Finset.union_insert, Finset.insert_union]
      using h

private lemma scaled_sum {D : Finset ℕ} {t : ℕ} (ht : 0 < t) :
    ∑ d ∈ D.image (t * ·), d = t * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left ht h), Finset.mul_sum]

private lemma layer_band {D : Finset ℕ} {m t : ℕ} (ht : 0 < t)
    (hm : m ∉ D) (hfree : ∀ d ∈ coreDivs.toFinset, t * d ∉ insert m D)
    (hb : Band D) (htstep : t + 5 ≤ ∑ d ∈ D, d)
    (hmstep : m + 5 ≤ (∑ d ∈ D, d) + t)
    (hscale : 5 + 2 * t ≤ (∑ d ∈ D, d) + m) :
    Band (insert m D ∪ coreDivs.toFinset.image (t * ·)) := by
  let E := insert m (insert t D)
  have htf := hfree 1 (by decide)
  rw [mul_one] at htf
  have htD : t ∉ D := fun h => htf (Finset.mem_insert_of_mem h)
  have htm : t ≠ m := fun e => htf (Finset.mem_insert.mpr (Or.inl e))
  have hmf : m ∉ insert t D := by
    simp [htm.symm, hm]
  have hBE : Band E := by
    apply band_insert hmf (band_insert htD hb htstep)
    rw [Finset.sum_insert htD]; omega
  have hbound : 5 + t * (1 + 2) ≤ ∑ d ∈ E, d := by
    dsimp only [E]
    rw [Finset.sum_insert hmf, Finset.sum_insert htD]
    omega
  have hmore : Band (E ∪ (coreDivs.drop 1).toFinset.image (t * ·)) := by
    apply scaledSteps ht (acc := 1) (by decide) _ (by decide) hbound hBE
    intro d hd hmd
    rcases Finset.mem_insert.mp hmd with he | hmd
    · exact hfree d (List.mem_toFinset.mpr (List.mem_of_mem_drop hd))
        (Finset.mem_insert.mpr (Or.inl he))
    rcases Finset.mem_insert.mp hmd with he | hmd
    · have he' := Nat.eq_of_mul_eq_mul_left ht (he.trans (mul_one t).symm)
      exact (by decide : 1 ∉ coreDivs.drop 1) (he' ▸ hd)
    · exact hfree d (List.mem_toFinset.mpr (List.mem_of_mem_drop hd))
        (Finset.mem_insert_of_mem hmd)
  have hE : E ∪ (coreDivs.drop 1).toFinset.image (t * ·) =
      insert m D ∪ coreDivs.toFinset.image (t * ·) := by
    have himage : coreDivs.toFinset.image (t * ·) =
        insert t ((coreDivs.drop 1).toFinset.image (t * ·)) := by
      calc
        _ = (1 :: coreDivs.drop 1).toFinset.image (t * ·) := rfl
        _ = _ := by rw [List.toFinset_cons, Finset.image_insert, mul_one]
    rw [himage]
    calc
      _ = insert t (insert m D) ∪ (coreDivs.drop 1).toFinset.image (t * ·) :=
        congrArg (fun F : Finset ℕ => F ∪ (coreDivs.drop 1).toFinset.image (t * ·))
          (Finset.insert_comm m t D)
      _ = _ := Finset.insert_union_comm _ _ _
  rwa [hE] at hmore

private lemma core_power_band {p : ℕ} (hp : p.Prime) (hpmin : 389 ≤ p)
    (hpmax : p ≤ 769) (a : ℕ) :
    ∃ D : Finset ℕ, D ⊆ (1155 * p ^ a).properDivisors ∧ Band D ∧
      (∑ d ∈ D, d) + 1155 * p ^ a = sigma 1 (1155 * p ^ a) := by
  have hc := coprime_core hp (by omega)
  have hs (i : ℕ) : sigma 1 (1155 * p ^ i) = 2304 * sigma 1 (p ^ i) := by
    rw [sigma_mul_coprime (hc.symm.pow_right i), sigma_core]
  induction a with
  | zero =>
    refine ⟨coreDivs.toFinset, ?_, core_band, ?_⟩
    · rw [pow_zero, mul_one]
      intro d hd
      exact Nat.mem_properDivisors.mpr (core_mem hd)
    · rw [pow_zero, mul_one, core_sum, sigma_core]
  | succ a ih =>
    obtain ⟨D, hD, hB, hDS⟩ := ih
    let m := 1155 * p ^ a
    let t := p ^ (a + 1)
    have ht : 0 < t := pow_pos hp.pos _
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
    have htp : t = p ^ a * p := pow_succ _ _
    have hmn : m * p = 1155 * t := by rw [htp]; dsimp [m]; ring
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hmp : m < m * p := by
      calc m = m * 1 := by simp
        _ < m * p := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
    have htndvd : ¬ t ∣ m := by
      intro hd
      rw [htp, show m = p ^ a * 1155 by simp [m, mul_comm]] at hd
      exact (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)
    have hmD : m ∉ D := fun hd => (Nat.mem_properDivisors.mp (hD hd)).2.false
    have hfree : ∀ d ∈ coreDivs.toFinset, t * d ∉ insert m D := by
      intro d _ h
      have hdiv : t * d ∣ m := by
        rcases Finset.mem_insert.mp h with h | h
        · exact h ▸ dvd_rfl
        · exact (Nat.mem_properDivisors.mp (hD h)).1
      exact htndvd ((dvd_mul_right t d).trans hdiv)
    have hlower : 1149 * p ^ a ≤ ∑ d ∈ D, d := by
      have hsig : p ^ a ≤ sigma 1 (p ^ a) := by
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hmul := Nat.mul_le_mul_left 2304 hsig
      rw [hs] at hDS
      nlinarith only [hmul, hDS]
    have hlo := Nat.mul_le_mul_left (p ^ a) hpmin
    have hhi := Nat.mul_le_mul_left (p ^ a) hpmax
    have hbudget : t + 5 ≤ ∑ d ∈ D, d ∧
        m + 5 ≤ (∑ d ∈ D, d) + t ∧ 5 + 2 * t ≤ (∑ d ∈ D, d) + m := by
      rw [htp]
      dsimp [m]
      constructor
      · nlinarith only [hlower, hhi, hpa]
      · constructor
        · nlinarith only [hlower, hlo, hpa]
        · nlinarith only [hlower, hhi, hpa]
    let E := insert m D ∪ coreDivs.toFinset.image (t * ·)
    refine ⟨E, ?_, layer_band ht hmD hfree hB hbudget.1 hbudget.2.1 hbudget.2.2, ?_⟩
    · intro x hx
      change x ∈ insert m D ∪ coreDivs.toFinset.image (t * ·) at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have h : x ∣ m ∧ x ≤ m := by
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨dvd_rfl, le_rfl⟩
          · have h := Nat.mem_properDivisors.mp (hD hx)
            exact ⟨h.1, h.2.le⟩
        rw [show 1155 * p ^ (a + 1) = m * p from hmn.symm]
        exact Nat.mem_properDivisors.mpr ⟨h.1.trans (dvd_mul_right m p), h.2.trans_lt hmp⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hc := core_mem hd
        rw [show 1155 * p ^ (a + 1) = t * 1155 by rw [mul_comm]]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_left _ hc.1, Nat.mul_lt_mul_of_pos_left hc.2 ht⟩
    · have hdis : Disjoint (insert m D) (coreDivs.toFinset.image (t * ·)) := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        exact hfree d hd hx
      simp only [E, Finset.sum_union hdis, Finset.sum_insert hmD, scaled_sum ht, core_sum]
      rw [hs, sigma_succ hp]
      have hσ := hDS
      rw [hs] at hσ
      dsimp only [m, t]
      rw [pow_succ]
      have hgeom := congrArg (fun x : ℕ => 2304 * x) (sigma_geom hp a)
      have hpred := congrArg (fun x : ℕ => sigma 1 (p ^ a) * x)
        (show p - 1 + 1 = p by have := hp.two_le; omega)
      nlinarith only [hσ, hgeom, hpred]

private lemma tail_ratio {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hcop : m.Coprime q) {b : ℕ} (ha : (m * q ^ b).Abundant) :
    2 * m * (q - 1) < sigma 1 m * q := by
  have h := abundant_sig ha
  rw [sigma_mul_coprime (hcop.pow_right b)] at h
  have h1 := Nat.mul_lt_mul_of_pos_right h (Nat.sub_pos_of_lt hq.one_lt)
  have h2 : sigma 1 (q ^ b) * (q - 1) < q ^ b * q := by
    have := sigma_geom hq b
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ b)
  calc
    2 * m * (q - 1) * q ^ b = 2 * (m * q ^ b) * (q - 1) := by ring
    _ < sigma 1 m * sigma 1 (q ^ b) * (q - 1) := h1
    _ = sigma 1 m * (sigma 1 (q ^ b) * (q - 1)) := by ring
    _ < sigma 1 m * (q ^ b * q) := Nat.mul_lt_mul_of_pos_left h2 (sigma_pos hm)
    _ = sigma 1 m * q * q ^ b := by ring

private lemma core_bounds {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 < p) (hpq : p < q)
    (ha : (1155 * p ^ (a + 1) * q ^ (b + 1)).Abundant)
    (hprim : ∀ d ∈ (1155 * p ^ (a + 1) * q ^ (b + 1)).properDivisors, d.Deficient) :
    389 ≤ p ∧ p ≤ 769 ∧ q < 100 * p := by
  let t := p ^ (a + 1)
  let m := 1155 * t
  have ht : 0 < t := pow_pos hp.pos _
  have hm : 0 < m := by dsimp [m]; positivity
  have hqexp : 1 < q ^ (b + 1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_right q (Nat.one_le_pow b q hq.pos)
    simp only [one_mul] at h
    exact hq.one_lt.trans_le h
  have hcopPQ := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hcop : m.Coprime q :=
    ((coprime_core hq (hp11.trans hpq)).symm).mul_left (hcopPQ.pow_left (a + 1))
  have hsplit : sigma 1 m = 2304 * sigma 1 t := by
    dsimp only [m, t]
    rw [sigma_mul_coprime ((coprime_core hp hp11).symm.pow_right (a + 1)), sigma_core]
  change (m * q ^ (b + 1)).Abundant at ha
  change ∀ d ∈ (m * q ^ (b + 1)).properDivisors, d.Deficient at hprim
  have hmlt : m < m * q ^ (b + 1) := by
    have h := Nat.mul_lt_mul_of_pos_left hqexp hm
    simpa using h
  have hdef := primitive_def hprim (dvd_mul_right m _) hmlt
  have hpre_dvd : 1155 * p ∣ m := by
    dsimp only [m, t]
    rw [pow_succ]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)
  have hpre := primitive_def hprim (hpre_dvd.trans (dvd_mul_right m _))
    ((Nat.le_of_dvd hm hpre_dvd).trans_lt hmlt)
  rw [sigma_mul_coprime (coprime_core hp hp11).symm, sigma_core,
    sigma_prime hp] at hpre
  have h385 : 385 ≤ p := by omega
  have h389 : 389 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hp
  have hrat := tail_ratio hm hq hcop ha
  have hmono : q * (p - 1) ≤ p * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one, mul_comm q p]
    exact Nat.sub_le_sub_left hpq.le _
  have hratp : 2 * m * (p - 1) < sigma 1 m * p := by
    apply Nat.lt_of_mul_lt_mul_right (a := q)
    calc
      2 * m * (p - 1) * q = (2 * m) * (q * (p - 1)) := by ring
      _ ≤ (2 * m) * (p * (q - 1)) := Nat.mul_le_mul_left _ hmono
      _ = (2 * m * (q - 1)) * p := by ring
      _ < (sigma 1 m * q) * p := Nat.mul_lt_mul_of_pos_right hrat hp.pos
      _ = sigma 1 m * p * q := by ring
  have hgeom : sigma 1 m * (p - 1) + 2304 = 2304 * t * p := by
    rw [hsplit]
    have h := congrArg (fun x : ℕ => 2304 * x) (sigma_geom hp (a + 1))
    dsimp only [t]
    nlinarith only [h]
  have hpoly : 2310 * (p - 1) ^ 2 < 2304 * p ^ 2 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hratp (Nat.sub_pos_of_lt hp.one_lt)
    have h2 := congrArg (fun x : ℕ => x * p) hgeom
    apply Nat.lt_of_mul_lt_mul_right (a := t)
    dsimp only [m] at h1
    nlinarith only [h1, h2, hp.pos]
  have h769 : p ≤ 769 := by
    by_contra! h
    have hpZ : (770 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (show 770 ≤ p by omega)
    have hnon := mul_nonneg (le_trans (by decide : (0 : ℤ) ≤ 770) hpZ) (sub_nonneg.mpr hpZ)
    zify [show 1 ≤ p by omega] at hpoly
    nlinarith only [hnon, hpoly]
  let g := 2 * m - sigma 1 m
  have hgm : g + sigma 1 m = 2 * m := Nat.sub_add_cancel hdef.le
  have hgap : 24 * t ≤ g * (p - 1) := by
    have hsum := congrArg (fun x : ℕ => x * (p - 1)) hgm
    have ht' := Nat.mul_le_mul_left t (show 388 ≤ p - 1 by omega)
    have hpred := congrArg (fun x : ℕ => t * x) (show p - 1 + 1 = p by omega)
    dsimp only [m] at hsum
    nlinarith only [hsum, hgeom, ht', hpred]
  have hqg : q * g < 2 * m := by
    have h1 := congrArg (fun x : ℕ => q * x) hgm
    have h2 := congrArg (fun x : ℕ => (2 * m) * x) (show q - 1 + 1 = q by have := hq.two_le; omega)
    nlinarith only [hrat, h1, h2]
  have hqsmall : 24 * q < 2310 * (p - 1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := t)
    have h1 := Nat.mul_le_mul_left q hgap
    have h2 := Nat.mul_lt_mul_of_pos_right hqg (Nat.sub_pos_of_lt hp.one_lt)
    dsimp only [m] at h2
    nlinarith only [h1, h2]
  exact ⟨h389, h769, by omega⟩

private lemma finish_core {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp11 : 11 < p) (hpq : p < q)
    (ha : (1155 * p ^ (a + 1) * q ^ (b + 1)).Abundant)
    (hprim : ∀ d ∈ (1155 * p ^ (a + 1) * q ^ (b + 1)).properDivisors, d.Deficient) :
    (1155 * p ^ (a + 1) * q ^ (b + 1)).Pseudoperfect := by
  obtain ⟨hpmin, hpmax, hqmax⟩ := core_bounds hp hq hp11 hpq ha hprim
  let t := p ^ (a + 1)
  let m := 1155 * t
  let n := m * q ^ (b + 1)
  let z := sigma 1 n - 2 * n
  let k := q * (7 * p ^ a)
  change n.Abundant at ha
  change ∀ d ∈ n.properDivisors, d.Deficient at hprim
  change n.Pseudoperfect
  have ht : 6 ≤ t := by
    have h := Nat.mul_le_mul_right p (Nat.one_le_pow a p hp.pos)
    dsimp only [t]
    rw [pow_succ]
    simp only [one_mul] at h
    omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hcop : m.Coprime q :=
    ((coprime_core hq (hp11.trans hpq)).symm).mul_left
      (((Nat.coprime_primes hp hq).mpr hpq.ne).pow_left (a + 1))
  have h311 (e : ℕ) : sigma 1 (m * q ^ e) = sigma 1 m * sigma 1 (q ^ e) :=
    sigma_mul_coprime (hcop.pow_right e)
  obtain ⟨D, hD, hband, hsum⟩ := core_power_band hp hpmin hpmax (a + 1)
  change D ⊆ m.properDivisors at hD
  change (∑ d ∈ D, d) + m = sigma 1 m at hsum
  have hsm : sigma 1 m = 2304 * sigma 1 t := by
    dsimp only [m, t]
    rw [sigma_mul_coprime ((coprime_core hp hp11).symm.pow_right (a + 1)), sigma_core]
  have hS : 1149 * t ≤ ∑ d ∈ D, d := by
    have hself : t ≤ sigma 1 t := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    have h := Nat.mul_le_mul_left 2304 hself
    rw [hsm] at hsum
    dsimp only [m] at hsum
    omega
  let v := m * q ^ b
  have hvn : n = v * q := by
    change m * q ^ (b + 1) = m * q ^ b * q
    exact (congrArg (fun x : ℕ => m * x) (pow_succ q b)).trans
      (mul_assoc m (q ^ b) q).symm
  have hv_pos : 0 < v := Nat.mul_pos hm (pow_pos hq.pos _)
  have hv_lt : v < n := by
    rw [hvn]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hv_pos
  have hv_def := primitive_def hprim (by rw [hvn]; exact dvd_mul_right v q) hv_lt
  have hsig_n : sigma 1 n = sigma 1 v * q + sigma 1 m := by
    dsimp only [n, v]
    rw [h311, h311, sigma_succ hq]
    ring
  have hz_hi : z + 3 ≤ sigma 1 m := by
    have hzpos := abundant_sig ha
    have h1 := Nat.mul_le_mul_right q (show sigma 1 v + 1 ≤ 2 * v by omega)
    have hq3 : 3 ≤ q := by omega
    have hineq : sigma 1 n + q ≤ 2 * n + sigma 1 m := by
      rw [hsig_n, hvn]
      nlinarith only [h1]
    dsimp only [z]
    omega
  have hz_lo : 3 ≤ z := by
    have h₁ : 6 ∣ sigma 1 n := by
      dsimp only [n]
      rw [h311, hsm]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 2304) _) _
    have h₂ : 6 ∣ 2 * n := by
      change 6 ∣ 2 * ((1155 * t) * q ^ (b + 1))
      rw [← mul_assoc, ← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 2 * 1155) _) _
    have hdiv : 6 ∣ z := Nat.dvd_sub h₁ h₂
    have hpos : 0 < z := Nat.sub_pos_of_lt (abundant_sig ha)
    exact (by decide : 3 ≤ 6).trans (Nat.le_of_dvd hpos hdiv)
  have hklow : 7 * t ≤ k := by
    dsimp only [k, t]
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (7 * p ^ a) hpq.le
    nlinarith only [h]
  have hkhi : k ≤ 700 * t := by
    dsimp only [k, t]
    rw [pow_succ]
    have h := Nat.mul_le_mul_right (7 * p ^ a) hqmax.le
    nlinarith only [h]
  have hkD : k ∉ D := by
    intro h
    have hqm : q ∣ m :=
      (dvd_mul_right q _).trans (Nat.mem_properDivisors.mp (hD h)).1
    exact (hq.coprime_iff_not_dvd.mp hcop.symm) hqm
  have hkm : k < m := by dsimp only [m]; omega
  have hstep : k + 5 ≤ ∑ d ∈ D, d := by omega
  have hcross : m + 6 ≤ (∑ d ∈ D, d) + k := by dsimp only [m]; omega
  have hqpow : q ∣ q ^ (b + 1) := by rw [pow_succ]; exact dvd_mul_left q _
  have h7pow : 7 * p ^ a ∣ m := by
    dsimp only [m, t]
    rw [pow_succ]
    exact mul_dvd_mul (by decide : 7 ∣ 1155) (dvd_mul_right _ p)
  have hkn : k ∣ n := by
    dsimp only [k, n]
    rw [mul_comm q]
    exact mul_dvd_mul h7pow hqpow
  have hmn : m < n := (Nat.le_of_dvd hv_pos (dvd_mul_right m _)).trans_lt hv_lt
  have hmN : m ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_mul_right m _, hmn⟩
  have hkN : k ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hkn, hkm.trans hmn⟩
  have hDN : D ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (hD hd)
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right m _), hlt.trans hmn⟩
  by_cases hlo : z + 3 ≤ (∑ d ∈ D, d) + k
  · have hinter := band_insert hkD hband hstep
    obtain ⟨T, hT, hts⟩ := hinter z hz_lo (by rw [Finset.sum_insert hkD]; omega)
    apply of_excess ha (hT.trans _) hts
    exact Finset.insert_subset_iff.mpr ⟨hkN, hDN⟩
  · obtain ⟨T, hT, hts⟩ := hband (z - m) (by omega) (by omega)
    have hmT : m ∉ T := fun h => (Nat.mem_properDivisors.mp (hD (hT h))).2.false
    apply of_excess ha (T := insert m T)
      (Finset.insert_subset_iff.mpr ⟨hmN, hT.trans hDN⟩)
    rw [Finset.sum_insert hmT, hts]
    omega

private lemma core_primes :
    (1155 : ℕ).primeFactors = ({3, 5, 7, 11} : Finset ℕ) := by
  change (3 * 5 * 7 * 11 : ℕ).primeFactors = _
  rw [Nat.primeFactors_mul (by decide : (3 * 5 * 7 : ℕ) ≠ 0) (by decide : (11 : ℕ) ≠ 0),
    Nat.primeFactors_mul (by decide : (3 * 5 : ℕ) ≠ 0) (by decide : (7 : ℕ) ≠ 0),
    Nat.primeFactors_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 5).primeFactors,
    (by decide : Nat.Prime 7).primeFactors, (by decide : Nat.Prime 11).primeFactors]
  ext d
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

private lemma larger_core {r : ℕ} (hr : r ∈ (1155 : ℕ).primeFactors) :
    2 * (1155 * r) ≤ sigma 1 (1155 * r) := by
  rw [core_primes] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h
  · subst r
    change 2 * (3 ^ 2 * 385) ≤ sigma 1 (3 ^ 2 * 385)
    rw [sigma_core_sq (by decide) (by decide), show sigma 1 385 = 576 by decide]
    decide
  · subst r
    change 2 * (5 ^ 2 * 231) ≤ sigma 1 (5 ^ 2 * 231)
    rw [sigma_core_sq (by decide) (by decide), show sigma 1 231 = 384 by decide]
    decide
  · subst r
    change 2 * (7 ^ 2 * 165) ≤ sigma 1 (7 ^ 2 * 165)
    rw [sigma_core_sq (by decide) (by decide), show sigma 1 165 = 288 by decide]
    decide
  · subst r
    change 2 * (11 ^ 2 * 105) ≤ sigma 1 (11 ^ 2 * 105)
    rw [sigma_core_sq (by decide) (by decide), show sigma 1 105 = 192 by decide]
    decide

private lemma factor_core {n : ℕ} (hn : n ≠ 0) (ho : Odd n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcard : n.primeFactors.card = 6) (hcore : 1155 ∣ n) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 11 < p ∧ p < q ∧
      n = 1155 * p ^ (a + 1) * q ^ (b + 1) := by
  obtain ⟨w, hw⟩ := hcore
  have hw0 : w ≠ 0 := by
    intro hz
    apply hn
    simp [hw, hz]
  have hd : Disjoint (1155 : ℕ).primeFactors w.primeFactors := by
    refine Finset.disjoint_left.mpr ?_
    intro r hr hrw
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hdiv : 1155 * r ∣ n := by
      rw [hw]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_primeFactors hrw)
    have hne : 1155 * r ≠ n := by
      intro he
      have hset : (1155 * r).primeFactors = (1155 : ℕ).primeFactors := by
        rw [Nat.primeFactors_mul (by decide) hpr.ne_zero, hpr.primeFactors]
        exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hr)
      rw [← he, hset, core_primes] at hcard
      exact (by decide : ({3, 5, 7, 11} : Finset ℕ).card ≠ 6) hcard
    exact (larger_core hr).not_gt (primitive_def hprim hdiv ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv).lt_of_ne hne))
  have hc4 : (1155 : ℕ).primeFactors.card = 4 := by rw [core_primes]; decide
  have hwc : w.primeFactors.card = 2 := by
    rw [hw, Nat.primeFactors_mul (by decide) hw0, Finset.card_union_of_disjoint hd, hc4] at hcard
    omega
  have not_even : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)
  have hlarge (r : ℕ) (hr : r ∈ w.primeFactors) : 11 < r := by
    have hnr : ¬ r ∈ ({3, 5, 7, 11} : Finset ℕ) := fun h => Finset.disjoint_left.mp hd (core_primes.symm ▸ h) hr
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hrd : r ∣ n := by rw [hw]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _
    have hr2 : r ≠ 2 := fun he => not_even (he ▸ hrd)
    have htwo := hpr.two_le
    by_contra! h
    interval_cases r <;> first | exact hr2 rfl | exact hnr (by decide) | norm_num at hpr
  have hordered {p q : ℕ} (hpq : p < q) (hwset : w.primeFactors = {p, q}) :
      ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ 11 < p ∧ p < q ∧
        n = 1155 * p ^ (a + 1) * q ^ (b + 1) := by
    have hpw : p ∈ w.primeFactors := by rw [hwset]; simp
    have hqw : q ∈ w.primeFactors := by rw [hwset]; simp
    have hp := Nat.prime_of_mem_primeFactors hpw
    have hq := Nat.prime_of_mem_primeFactors hqw
    have ha := hp.factorization_pos_of_dvd hw0 (Nat.dvd_of_mem_primeFactors hpw)
    have hb := hq.factorization_pos_of_dvd hw0 (Nat.dvd_of_mem_primeFactors hqw)
    have hwprod := Nat.prod_primeFactors_pow_factorization hw0
    rw [hwset, Finset.prod_insert (by simpa using hpq.ne), Finset.prod_singleton] at hwprod
    refine ⟨p, q, w.factorization p - 1, w.factorization q - 1, hp, hq, hlarge p hpw, hpq, ?_⟩
    rw [show w.factorization p - 1 + 1 = w.factorization p by omega,
      show w.factorization q - 1 + 1 = w.factorization q by omega]
    calc
      n = 1155 * w := hw
      _ = 1155 * (p ^ w.factorization p * q ^ w.factorization q) :=
        congrArg (fun x : ℕ => 1155 * x) hwprod
      _ = _ := by ring
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hwc
  rcases lt_or_gt_of_ne hpq with h | h
  · exact hordered h he
  · exact hordered h (he.trans (Finset.pair_comm _ _))

private lemma close_core_branch {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcard : n.primeFactors.card = 6) (hcore : 1155 ∣ n) : n.Pseudoperfect := by
  obtain ⟨p, q, a, b, hp, hq, hp11, hpq, rfl⟩ := factor_core ha.pos.ne' ho hprim hcard hcore
  exact finish_core hp hq hp11 hpq ha hprim

-- Prime support classification from the existing R1 reduction.
private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  unfold ceiling
  exact div_nonneg (by positivity) (sub_nonneg.mpr h)

private theorem ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have ppos : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have qpos : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have pq : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr qpos) (sub_pos.mpr ppos)]
  nlinarith only [pq]

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have ppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos ppos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem tailIndex_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private theorem tailBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (tailIndex_nonneg n ps) (ceiling_nonneg hb.1)

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      ((n.primeFactors.sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have castProduct : (n : ℚ) =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]
  rw [← castProduct]

private theorem exceedsTailBound {n : ℕ} (ha : n.Abundant) {ps bs : List ℕ}
    (hs : n.primeFactors.sort = 3 :: ps)
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) {a : ℚ}
    (h3 : powerIndex 3 (n.factorization 3) ≤ a) :
    2 < a * (bs.map ceiling).prod := by
  have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_cons, List.prod_cons] at hi
  exact hi.trans_le (mul_le_mul h3 (tailBound n h)
    (tailIndex_nonneg n ps) ((powerIndex_nonneg 3 _).trans h3))

private theorem oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) :
    p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private theorem prime_ge_17 {p : ℕ} (hp : p.Prime) (h : 15 ≤ p) : 17 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem prime_ge_23 {p : ℕ} (hp : p.Prime) (h : 21 ≤ p) : 23 ≤ p := by
  by_contra! h'
  interval_cases p <;> norm_num at hp

private theorem supportCases {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : 3 ∣ n) (hc : n.primeFactors.card = 6) :
    (5 ∣ n ∧ (n.factorization 3 = 1 → ∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n)) ∨
    (¬ 5 ∣ n ∧ 7 ∣ n ∧ (n.factorization 3 = 1 → 11 ∣ n)) ∨
    (¬ 5 ∣ n ∧ ¬ 7 ∣ n ∧ 11 ∣ n ∧ 2 ≤ n.factorization 3) := by
  have mem {p : ℕ} (hp : p ∈ n.primeFactors.sort) : p.Prime ∧ p ∣ n ∧ Odd p := by
    have hmem : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hmem
    exact ⟨Nat.prime_of_mem_primeFactors hmem, hd, ho.of_dvd_nat hd⟩
  have inSort {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.pos.ne'⟩)
  have hlen : n.primeFactors.sort.length = 6 := by simpa using hc
  obtain ⟨p, ps, hpList, hpLen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨q, qs, hqList, hqLen⟩ := List.length_eq_succ_iff.mp hpLen
  obtain ⟨r, rs, hrList, hrLen⟩ := List.length_eq_succ_iff.mp hqLen
  obtain ⟨s, ss, hsList, hsLen⟩ := List.length_eq_succ_iff.mp hrLen
  obtain ⟨t, ts, htList, htLen⟩ := List.length_eq_succ_iff.mp hsLen
  obtain ⟨u, us, huList, huLen⟩ := List.length_eq_succ_iff.mp htLen
  have hs : n.primeFactors.sort = [p, q, r, s, t, u] := by
    rw [← hpList, ← hqList, ← hrList, ← hsList, ← htList, ← huList,
      List.length_eq_zero_iff.mp huLen]
  have hp := mem (p := p) (by simp [hs])
  have hq := mem (p := q) (by simp [hs])
  have hr := mem (p := r) (by simp [hs])
  have hsp := mem (p := s) (by simp [hs])
  have ht := mem (p := t) (by simp [hs])
  have hu := mem (p := u) (by simp [hs])
  have hsort := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hs] at hsort
  have pmin : 3 ≤ p := by
    have := hp.1.two_le
    obtain ⟨a, ha⟩ := hp.2.2
    omega
  have hhead : p = 3 := by
    have hmem := inSort Nat.prime_three h3
    by_contra hne
    have htail : 3 ∈ [q, r, s, t, u] := by simpa [hs, Ne.symm hne] using hmem
    exact (not_lt_of_ge pmin) ((List.pairwise_cons.mp hsort).1 3 htail)
  subst p
  have hq5 := oddGap (by decide : Odd 3) hq.2.2 ((List.pairwise_cons.mp hsort).1 q (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hqr := oddGap hq.2.2 hr.2.2 ((List.pairwise_cons.mp hsort).1 r (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hrs := oddGap hr.2.2 hsp.2.2 ((List.pairwise_cons.mp hsort).1 s (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have hst := oddGap hsp.2.2 ht.2.2 ((List.pairwise_cons.mp hsort).1 t (by simp))
  have hsort := (List.pairwise_cons.mp hsort).2
  have htu := oddGap ht.2.2 hu.2.2 ((List.pairwise_cons.mp hsort).1 u (by simp))
  have hval : 0 < n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3
  have oneIndex (h : n.factorization 3 = 1) : powerIndex 3 (n.factorization 3) ≤ 4 / 3 := by
    norm_num [h, powerIndex, Finset.sum_range_succ]
  by_cases h5 : q = 5
  · subst q
    left
    refine ⟨hq.2.1, fun hval1 => ⟨r, ?_, hr.2.1⟩⟩
    have hr7 : 7 ≤ r := by omega
    have hr23 : r < 23 := by
      by_contra! hlarge
      have h := exceedsTailBound ha hs
        (bs := [5, 23, 25, 27, 29]) (by
          refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
          all_goals constructor <;> omega) (oneIndex hval1)
      norm_num [ceiling] at h
    interval_cases r <;> first | decide | (norm_num at hr)
  have hno5 : ¬ 5 ∣ n := by
    intro hd
    have hm := inSort (by decide : Nat.Prime 5) hd
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  right
  by_cases h7 : q = 7
  · subst q
    left
    refine ⟨hno5, hq.2.1, fun hval1 => ?_⟩
    have hr11 : 11 ≤ r := by
      by_contra! h'
      have : 9 ≤ r := by omega
      interval_cases r <;> norm_num at hr
    have hr13 : r < 13 := by
      by_contra! h'
      have h17 := prime_ge_17 hsp.1 (by omega)
      have h23 := prime_ge_23 hu.1 (by omega)
      have h := exceedsTailBound ha hs
        (bs := [7, 13, 17, 19, 23]) (by
          refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
          all_goals constructor <;> omega) (oneIndex hval1)
      norm_num [ceiling] at h
    have heq : r = 11 := by
      obtain ⟨a, ha⟩ := hr.2.2
      omega
    simpa [heq] using hr.2.1
  have hq11 : 11 ≤ q := by
    obtain ⟨a, ha⟩ := hq.2.2
    have h9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hq.1)
    omega
  have hq13 : q < 13 := by
    by_contra! h'
    have h17 := prime_ge_17 hr.1 (by omega)
    have h23 := prime_ge_23 ht.1 (by omega)
    have h := exceedsTailBound ha hs
      (bs := [13, 17, 19, 23, 25]) (by
        refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
        all_goals constructor <;> omega)
      (powerIndex_le_ceiling (show 2 ≤ 3 by decide) _)
    norm_num [ceiling] at h
  have hqe : q = 11 := by
    obtain ⟨a, ha⟩ := hq.2.2
    omega
  subst q
  have hno7 : ¬ 7 ∣ n := by
    intro hd
    have hm := inSort (by decide : Nat.Prime 7) hd
    simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  right
  refine ⟨hno5, hno7, hq.2.1, ?_⟩
  by_contra! h'
  have he : n.factorization 3 = 1 := by omega
  have h := exceedsTailBound ha hs
    (bs := [11, 13, 15, 17, 19]) (by
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
      all_goals constructor <;> omega) (oneIndex he)
  norm_num [ceiling] at h

private lemma core_of_divisibility {n : ℕ}
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) : 1155 ∣ n := by
  change 3 * 5 * 7 * 11 ∣ n
  exact (by decide : (3 * 5 * 7 : ℕ).Coprime 11).mul_dvd_of_dvd_of_dvd
    ((by decide : (3 * 5 : ℕ).Coprime 7).mul_dvd_of_dvd_of_dvd
      ((by decide : (3 : ℕ).Coprime 5).mul_dvd_of_dvd_of_dvd h3 h5) h7) h11

private lemma seven_exp {n : ℕ} (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 6)
    (h3 : 2 ≤ n.factorization 3) (h5 : 5 ∣ n) (h7 : 7 ∣ n) :
    n.factorization 3 = 2 := by
  by_contra h
  have h27 : 27 ∣ n :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) ha.pos.ne').mpr (by omega)
  have h945 : 945 ∣ n :=
    (by decide : Nat.Coprime 27 35).mul_dvd_of_dvd_of_dvd h27
      ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7)
  have hc' : (945 : ℕ).primeFactors.card = 3 := by
    change (3 ^ 3 * 5 * 7 : ℕ).primeFactors.card = 3
    rw [Nat.primeFactors_mul (by decide : (3 ^ 3 * 5 : ℕ) ≠ 0) (by decide : (7 : ℕ) ≠ 0),
      Nat.primeFactors_mul (by decide : (3 ^ 3 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      Nat.primeFactors_prime_pow (by decide : (3 : ℕ) ≠ 0) Nat.prime_three,
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    decide
  have hl : 945 < n := lt_of_le_of_ne (Nat.le_of_dvd ha.pos h945)
    (fun e => by rw [← e, hc'] at hc; omega)
  have hs : 2 * 945 ≤ sigma 1 945 := by
    change 2 * (3 ^ 3 * 5 * 7) ≤ sigma 1 (3 ^ 3 * 5 * 7)
    rw [sigma_mul_coprime (by decide : (3 ^ 3 * 5 : ℕ).Coprime 7),
      sigma_mul_coprime (by decide : (3 ^ 3 : ℕ).Coprime 5),
      sigma_prime (by decide : Nat.Prime 5), sigma_prime (by decide : Nat.Prime 7),
      sigma_one_apply_prime_pow Nat.prime_three]
    norm_num [Finset.sum_range_succ]
  exact hs.not_gt (primitive_def hprim h945 hl)

private lemma small_excess {n : ℕ} (ha : n.Abundant) (h3 : 3 ∣ n) (h5 : 5 ∣ n)
    (hc : n.primeFactors.card = 6)
    (hex : sigma 1 n - 2 * n ∈ ({6, 18} : Finset ℕ)) : n.Pseudoperfect := by
  have hd : 15 ∣ n := (by decide : (3 : ℕ).Coprime 5).mul_dvd_of_dvd_of_dvd h3 h5
  have hc' : (15 : ℕ).primeFactors.card = 2 := by
    change (3 * 5 : ℕ).primeFactors.card = 2
    rw [Nat.primeFactors_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      Nat.prime_three.primeFactors, (by decide : Nat.Prime 5).primeFactors]
    decide
  have hl : 15 < n := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd)
    (fun e => by rw [← e, hc'] at hc; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hex
  rcases hex with h | h
  · apply of_excess ha (T := ({1, 5} : Finset ℕ))
    · intro d hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨h5, by omega⟩
    · rw [h]
      decide
  · apply of_excess ha (T := ({3, 15} : Finset ℕ))
    · intro d hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨h3, by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨hd, hl⟩
    · rw [h]
      decide

/-- The exponent of three is one and five occurs, outside the closed core and small excesses. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → n.factorization 3 = 1 → 5 ∣ n →
    (∃ p ∈ ({7, 11, 13, 17, 19} : Finset ℕ), p ∣ n) → (7 ∣ n → ¬ 11 ∣ n) →
    sigma 1 n - 2 * n ∉ ({6, 18} : Finset ℕ) → n.Pseudoperfect

/-- Five occurs and the exponent of three is at least two. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → 5 ∣ n →
    (7 ∣ n → n.factorization 3 = 2 ∧ ¬ 11 ∣ n) → n.Pseudoperfect

/-- Seven is the second prime. -/
def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
    (n.factorization 3 = 1 → 11 ∣ n) → n.Pseudoperfect

/-- Eleven is the second prime. -/
def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 2 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    11 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hn ho ha hprim hthree hcard
  by_cases hcore : 1155 ∣ n
  · exact close_core_branch ho ha hprim hcard hcore
  rcases supportCases ho ha hthree hcard with ⟨h5, hsmall⟩ |
    ⟨hn5, h7, h11⟩ | ⟨hn5, hn7, h11, he⟩
  · have hrestrict (h7 : 7 ∣ n) (h11 : 11 ∣ n) : False :=
      hcore (core_of_divisibility hthree h5 h7 h11)
    by_cases he : n.factorization 3 = 1
    · by_cases hs : sigma 1 n - 2 * n ∈ ({6, 18} : Finset ℕ)
      · exact small_excess ha hthree h5 hcard hs
      · exact h1 n hn ho ha hprim hcard he h5 (hsmall he) hrestrict hs
    · have hpos := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' hthree
      have he2 : 2 ≤ n.factorization 3 := by omega
      exact h2 n hn ho ha hprim hcard he2 h5
        (fun h7 => ⟨seven_exp ha hprim hcard he2 h5 h7, hrestrict h7⟩)
  · exact h3 n hn ho ha hprim hcard hthree hn5 h7 h11
  · exact h4 n hn ho ha hprim hcard he hn5 hn7 h11

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R2
