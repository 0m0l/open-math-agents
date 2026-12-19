import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @j-k01

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3

/-!
The 65537-component can receive at most four copies in total from 2 and the
other repeated odd prime. The remaining simple-prime contributions either
include a supplier accounting for at least one 129th of the deficit, or
come from at least 130 different suppliers. In the branch with exponent
at least 8192, the first alternative gives a supplier with 64 copies.

The finite computation and the uniform partner valuation are from desk note
#378641. The lifting-layer and supplier identities are adapted from
@yuka30240, with earlier work by @Pixelstorm44 and @Rexarrior. The exact
valuation balance is adapted from @proxical. The parent and two-prime
reductions are due to @jaredsaintaubin and @kennedygraham67-sketch.
-/

namespace FullPartnerTable

private theorem square_spec (m x k : ℕ) :
    Nat.rec (x % m) (fun _ t : ℕ => t ^ 2 % m) k = x ^ (2 ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (Nat.rec (x % m) (fun _ t : ℕ => t ^ 2 % m) k) ^ 2 % m = _
    rw [ih, Nat.pow_succ 2 k, Nat.pow_mul]
    exact (Nat.pow_mod _ _ _).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
private theorem batches (b : ℕ) (hb : b < 32) :
    let M := 65537 ^ 3
    let lift := fun x : ℕ => Nat.rec (x % M) (fun _ t : ℕ => t ^ 2 % M) 16 * x % M
    let block := fun i : ℕ => (List.range 256).all fun j =>
      let r := 1 + 256 * i + j
      decide (r = 1 ∨ 36442224 ≤ lift (lift r))
    (List.range 8).all (fun k => block (8*b+k)) = true := by
  interval_cases b <;> as_aux_lemma => decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem gap {r : ℕ} (hlo : 2 ≤ r) (hhi : r < 65537) :
    36442224 ≤ r ^ (65537 ^ 2) % (65537 ^ 3) := by
  let M := 65537 ^ 3
  let lift := fun x : ℕ => Nat.rec (x % M) (fun _ t : ℕ => t ^ 2 % M) 16 * x % M
  let block := fun i : ℕ => (List.range 256).all fun j =>
    let z := 1 + 256 * i + j
    decide (z = 1 ∨ 36442224 ≤ lift (lift z))
  have once (x : ℕ) : lift x = x ^ 65537 % M := calc
    _ = x ^ 65536 * x % M := by
      simp only [lift, square_spec, show 2 ^ 16 = 65536 by decide, Nat.mod_mul_mod]
    _ = _ := congrArg (· % M) (Nat.pow_succ x 65536).symm
  have twice : lift (lift r) = r ^ (65537 ^ 2) % M := by
    rw [once, once, ← Nat.pow_mod, ← Nat.pow_mul, sq 65537]
  let i := (r - 1) / 256
  let j := (r - 1) % 256
  have hi : i < 256 := by dsimp [i]; omega
  have hj : j < 256 := Nat.mod_lt _ (by decide)
  have hb := batches (i / 8) (by omega)
  change (List.range 8).all (fun k => block (8*(i/8)+k)) = true at hb
  have hblock := List.all_eq_true.mp hb (i%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change block (8*(i/8)+i%8) = true at hblock
  rw [Nat.div_add_mod] at hblock
  have cell := List.all_eq_true.mp hblock j (List.mem_range.mpr hj)
  change decide (1 + 256*i + j = 1 ∨ 36442224 ≤ lift (lift (1 + 256*i + j))) = true at cell
  have recover : 1 + 256*i+j = r := by
    have t := Nat.div_add_mod (r-1) 256
    dsimp [i,j]
    omega
  rw [recover, twice] at cell
  exact (of_decide_eq_true cell).resolve_left (by omega)
end FullPartnerTable

namespace FullPartnerLift

theorem lift_congruence {y r : ℕ} (hr : r ≤ y) (res : r ≡ y [MOD 65537]) (hu : ¬ 65537 ∣ y) :
    r ^ (65537 ^ 2) ≡ y ^ (65537 ^ 2) [MOD 65537 ^ 3] := by
  by_cases eqr : r = y
  · rw [eqr]
  have lt : r < y := lt_of_le_of_ne hr eqr
  have hd : 65537 ∣ y - r := res.dvd'
  have hone : 1 ≤ padicValNat 65537 (y - r) :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.sub_ne_zero_of_lt lt)).mp (by simpa using hd)
  let : Fact (Nat.Prime 65537) := ⟨by norm_num1⟩
  have hp2 : padicValNat 65537 (65537 ^ 2) = 2 := by decide +kernel
  have hlift := padicValNat.pow_sub_pow (p := 65537) (⟨32768, rfl⟩ : Odd 65537)
    lt hd hu (n := 65537 ^ 2) (by decide)
  have lt' := Nat.pow_lt_pow_left lt (by decide : (65537 : ℕ) ^ 2 ≠ 0)
  apply (Nat.modEq_iff_dvd' lt'.le).mpr
  apply (Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.sub_ne_zero_of_lt lt')).mpr
  rw [hlift, hp2]
  omega

theorem fixed_by_power {y : ℕ} (hy : 1 < y) (hf : 65537 ^ 3 ∣ y ^ 65536 - 1) :
    y ^ (65537 ^ 2) ≡ y [MOD 65537 ^ 3] := by
  have seed : 1 ≡ y ^ 65536 [MOD 65537 ^ 3] :=
    (Nat.modEq_iff_dvd' (Nat.one_lt_pow (n := 65536) (by decide) hy).le).mpr hf
  have t := ((seed.pow 65538).mul_right y).symm
  simpa only [one_pow, one_mul, ← Nat.pow_mul, ← Nat.pow_succ,
    show Nat.succ (65536 * 65538) = 65537 ^ 2 by decide] using t

private theorem power_residue_one {r k m : ℕ} (hr : r = 1) (hm : 1 < m) :
    r ^ k % m = 1 := by
  subst r
  simp only [one_pow, Nat.mod_eq_of_lt hm]

theorem valuation_le_two
    (gap : ∀ {r : ℕ}, 2 ≤ r → r < 65537 → 36442224 ≤ r ^ (65537 ^ 2) % (65537 ^ 3))
    {y : ℕ} (hy : 1 < y) (size : y < 36442224) (hu : ¬ 65537 ∣ y) :
    padicValNat 65537 (y ^ 65536 - 1) ≤ 2 := by
  by_contra! h
  have nz := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (n := 65536) (by decide) hy)
  have hf : 65537 ^ 3 ∣ y ^ 65536 - 1 :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide) nz).mpr (by omega)
  let r := y % 65537
  have hr : r < 65537 := Nat.mod_lt _ (by decide)
  have hr0 : r ≠ 0 := fun hz => hu (Nat.dvd_of_mod_eq_zero hz)
  have t := (lift_congruence (Nat.mod_le y 65537) (Nat.mod_modEq y 65537) hu).trans (fixed_by_power hy hf)
  have ym : y < 65537 ^ 3 := size.trans (by decide)
  change r ^ (65537 ^ 2) % (65537 ^ 3) = y % (65537 ^ 3) at t
  rw [Nat.mod_eq_of_lt ym] at t
  by_cases hr1 : r = 1
  · have left := power_residue_one (k := 65537 ^ 2) hr1 (by decide : 1 < 65537 ^ 3)
    exact (Nat.ne_of_lt hy) (left.symm.trans t)
  · have lo : 2 ≤ r := by omega
    have bound := gap lo hr
    rw [t] at bound
    omega
end FullPartnerLift

namespace FullPartnerBound

theorem all_partners {y : ℕ} (hy : y.Prime) (hd : y ≠ 65537) (hs : y < 17000000) :
    padicValNat 65537 (y ^ 65536 - 1) ≤ 2 := by
  have hu : ¬ 65537 ∣ y := by
    intro h
    rcases (Nat.dvd_prime hy).mp h with h1 | h2
    · omega
    · exact hd h2.symm
  exact FullPartnerLift.valuation_le_two FullPartnerTable.gap hy.one_lt (lt_trans hs (by decide)) hu

end FullPartnerBound

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem layer_prime {r x : ℕ} (hr : r.Prime) (hr3 : r % 3 = 2) (hrbig : 5 < r)
    (hx : x % 3 = 1) (hd : r ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ q % 3 = 2 ∧ q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have oddr := hr.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x + 1 ∣ x ^ r + 1 by
    simpa using oddr.nat_add_dvd_pow_add_pow x 1)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hxr : ¬ r ∣ x := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have hv := padicValNat.pow_add_pow oddr hd hxr oddr
  simp only [one_pow, ht, padicValNat.mul (Nat.succ_ne_zero x) ht0,
    padicValNat.self hr.one_lt, Nat.add_left_cancel_iff] at hv
  obtain ⟨s, hs⟩ := (dvd_iff_padicValNat_ne_zero (p := r) ht0).mpr (by omega)
  have hxpow : x ^ r % 3 = 1 := by
    simpa only [Nat.ModEq, one_pow, show 1 % 3 = 1 by decide] using (show x ≡ 1 [MOD 3] from hx).pow r
  have hs3 : s % 3 = 2 := by
    have eqn := congrArg (· % 3) ht
    change (x ^ r + 1) % 3 = ((x + 1) * t) % 3 at eqn
    rw [Nat.add_mod (x ^ r), hxpow, Nat.mul_mod (x + 1), Nat.add_mod x, hx, hs,
      Nat.mul_mod r, hr3] at eqn
    norm_num at eqn
    omega
  obtain ⟨q, hq, hqs, hq3⟩ := exists_prime_mod3 s hs3
  let : Fact q.Prime := ⟨hq⟩
  have hqr : q ≠ r := by
    rintro rfl
    have hh : q ^ 2 ∣ t := by rw [hs, pow_two]; exact Nat.mul_dvd_mul_left q hqs
    have := (padicValNat_dvd_iff_le ht0).mp hh
    omega
  have hqt : q ∣ t := hqs.trans (hs ▸ dvd_mul_left s r)
  have hqbig : q ∣ x ^ r + 1 := hqt.trans (ht ▸ dvd_mul_left t (x + 1))
  have geom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [oddr.neg_pow] at g
    have eqn : (x : ℤ) ^ r + 1 = (x + 1) * t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ) + 1 ≠ 0 by positivity)
    linear_combination g - eqn
  have hne : -(x : ZMod q) ≠ 1 := by
    intro he
    have g := congrArg (Int.castRingHom (ZMod q)) geom
    simp [he] at g
    exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hqt))))
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqbig
  push_cast at hz
  have hpow : (-(x : ZMod q)) ^ r = 1 := by rw [oddr.neg_pow]; linear_combination -hz
  have horder : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hz0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow hr.ne_zero] at hpow
  have hdiv : r ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hz0
  have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hdiv
  refine ⟨q, hq, by omega, hq3, hqbig, ?_⟩
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hzero
  exact hne (by linear_combination -hzero)

/-- The prime found at stage j+1 did not divide any previous stage. -/
theorem count_layers {b r k : ℕ} {T : Finset ℕ} (hr : r.Prime) (hr3 : r % 3 = 2)
    (hrbig : 5 < r) (hb : b % 3 = 1) (hd : r ∣ b + 1)
    (capture : ∀ q : ℕ, q.Prime → r < q → q % 3 = 2 → q ∣ b ^ (r ^ k) + 1 → q ∈ T) :
    k ≤ T.card := by
  classical
  have oddr := hr.odd_of_ne_two (by omega)
  let X (j : ℕ) := b ^ (r ^ j)
  have chain {i j : ℕ} (h : i ≤ j) : X i + 1 ∣ X j + 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [X, pow_add r, pow_mul, one_pow] using
      (oddr.pow (n := d)).nat_add_dvd_pow_add_pow (X i) 1
  have growing (j : ℕ) (hj : j < k) :
      (T.filter fun q => q ∣ X j + 1) ⊂ (T.filter fun q => q ∣ X (j+1) + 1) := by
    have dx : r ∣ X j + 1 := hd.trans (by simpa [X] using chain (i := 0) (Nat.zero_le j))
    have cx : X j % 3 = 1 := by
      simpa only [X, Nat.ModEq, one_pow, show 1 % 3 = 1 by decide] using (show b ≡ 1 [MOD 3] from hb).pow (r ^ j)
    obtain ⟨q, qp, qr, q3, qbig, qsmall⟩ := layer_prime hr hr3 hrbig cx dx
    have qnext : q ∣ X (j+1) + 1 := by simpa only [X, pow_succ r j, pow_mul] using qbig
    have qt := capture q qp qr q3 (qnext.trans (chain hj))
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨zt, zd⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨zt, zd.trans (chain (Nat.le_succ j))⟩
    · intro h
      have qj : q ∈ T.filter (fun z => z ∣ X j + 1) := h ▸ Finset.mem_filter.mpr ⟨qt, qnext⟩
      exact qsmall (Finset.mem_filter.mp qj).2
  have bound (j : ℕ) (hj : j ≤ k) : j ≤ (T.filter fun q => q ∣ X j + 1).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact (ih (by omega)).trans_lt (Finset.card_lt_card (growing j hj))
  exact (bound k le_rfl).trans (Finset.card_filter_le _ _)

private theorem prime_F : Nat.Prime 65537 := by norm_num

private theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have := mt (pp.pow_dvd_iff_le_factorization hn).mpr hsq
  omega

/-- The component of 5 already supplies the sole factor 3 on the right. -/
private theorem three_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    · simpa only [Finset.mem_singleton.mp ht] using hm
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hne, exponent_one hn.2.ne' hm hs5, pow_one, prod_eq_two_mul hn] at hprod
  have both : 3 * 3 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : 3 ∣ 1 + p ^ n.factorization p)
      (by decide : 3 ∣ 1 + 5)).trans hprod
  exact h3 ((by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left both)

/-- A prime contributes to the lifting part of the 65537-adic valuation only
as many times as there are distinct large repeated primes in its component. -/
theorem lifting_budget {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (sat : ∀ u ∈ n.primeFactors, u ≠ 5 → ¬ 3 ∣ u ^ n.factorization u + 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hd : 65537 ∣ p ^ n.factorization p + 1) :
    padicValNat 65537 (n.factorization p) ≤
      (((S.erase 65537).erase p).filter fun q =>
        65537 < q ∧ q % 3 = 2 ∧ q ∣ p ^ n.factorization p + 1).card := by
  classical
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  let e := n.factorization p
  let k := padicValNat 65537 e
  obtain ⟨m, hm⟩ : 65537 ^ k ∣ e := pow_padicValNat_dvd
  let b := p ^ m
  have ex : b ^ (65537 ^ k) = p ^ n.factorization p := by
    rw [← pow_mul, Nat.mul_comm m, ← hm]
  have hbF : 65537 ∣ b + 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ 65537).mpr hd
    rw [← ex] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h ⊢
    simpa only [ZMod.pow_card_pow] using h
  have oddF : Odd 65537 := by decide
  have db : b + 1 ∣ p ^ n.factorization p + 1 := by
    rw [← ex]
    simpa only [one_pow] using (oddF.pow (n := k)).nat_add_dvd_pow_add_pow b 1
  have pp := Nat.prime_of_mem_primeFactors hp
  have hb3 : b % 3 = 1 := by
    have h1 : ¬ 3 ∣ b := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)).symm
    have h2 : ¬ 3 ∣ b + 1 := fun h => (sat p hp hp5) (h.trans db)
    omega
  apply count_layers prime_F (by decide) (by decide) hb3 hbF
  intro q qp hbig hq3 hqd
  rw [ex] at hqd
  have q2 : q ≠ 2 := by omega
  have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    (hqd.trans (component_dvd hn hp))
  have qm := Nat.mem_primeFactors.mpr ⟨qp, qn, hn.2.ne'⟩
  have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have qne : q ≠ p := by
    rintro rfl
    exact qp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self q ep.ne')).mp hqd)
  have hsq : q ^ 2 ∣ n := by
    by_contra hs
    have hs' := sat q qm (by omega)
    rw [exponent_one hn.2.ne' qm hs, pow_one] at hs'
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨qne, Finset.mem_erase.mpr
    ⟨by omega, (hS q).mpr ⟨qp, q2, hsq⟩⟩⟩, hbig, hq3, hqd⟩

private theorem budget_le_erase {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (sat : ∀ u ∈ n.primeFactors, u ≠ 5 → ¬ 3 ∣ u ^ n.factorization u + 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hd : 65537 ∣ p ^ n.factorization p + 1) :
    padicValNat 65537 (n.factorization p) ≤ ((S.erase 65537).erase p).card :=
  (lifting_budget hn hS sat hp hp3 hp5 hd).trans (Finset.card_filter_le _ _)

/-- Remove the lifting contribution of the exponent from a supplier's
valuation. The remaining term depends only on its residue modulo powers of r. -/
theorem supplier_valuation {r p e : ℕ} (rp : r.Prime) (hr : 2 < r) (hp : 1 < p)
    (he : 0 < e) (hd : r ∣ p ^ e + 1) :
    padicValNat r (p ^ e + 1) =
      padicValNat r (p ^ (r - 1) - 1) + padicValNat r e := by
  let : Fact r.Prime := ⟨rp⟩
  have hodd := rp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hrk : r - 1 = 2 * k := by omega
  have hk0 : k ≠ 0 := by omega
  have py : 1 < p ^ e := Nat.one_lt_pow he.ne' hp
  have pf : 1 < p ^ (r - 1) := Nat.one_lt_pow (by omega) hp
  have hneg := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hneg
  have nz : (p : ZMod r) ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at hneg
  have flt : r ∣ p ^ (r - 1) - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [Nat.cast_sub pf.le, Nat.cast_pow, Nat.cast_one, ZMod.pow_card_sub_one_eq_one nz, sub_self]
  have cp : ¬ r ∣ p := fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  have diff : (p ^ e) ^ 2 - 1 = (p ^ e + 1) * (p ^ e - 1) := by
    simpa using Nat.pow_two_sub_pow_two (p ^ e) 1
  have nodiv : ¬ r ∣ p ^ e - 1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr h
    rw [Nat.cast_sub py.le, Nat.cast_pow, Nat.cast_one] at z
    have two : (2 : ZMod r) = 0 := by linear_combination hneg - z
    have d : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using two)
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) d)
  have h₁ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega)) pf flt
    (fun h => cp (rp.dvd_of_dvd_pow h)) he.ne'
  have h₂ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega))
    (show 1 < (p ^ e) ^ 2 from Nat.one_lt_pow (by decide) py)
    (show r ∣ (p ^ e) ^ 2 - 1 by rw [diff]; exact dvd_mul_of_dvd_left hd _)
    (fun h => cp (rp.dvd_of_dvd_pow (rp.dvd_of_dvd_pow h))) hk0
  have nk : ¬ r ∣ k := fun h => by have := Nat.le_of_dvd (by omega : 0 < k) h; omega
  rw [one_pow] at h₁ h₂
  rw [diff, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd nodiv,
    padicValNat.eq_zero_of_not_dvd nk, add_zero, add_zero] at h₂
  rw [← pow_mul] at h₁
  rw [← pow_mul, ← pow_mul] at h₂
  rw [show (r - 1) * e = e * (2 * k) by rw [hrk, Nat.mul_comm]] at h₁
  simpa only [Nat.mul_assoc] using h₂.symm.trans h₁

private theorem seed_valuation {m : ℕ} (hm : m % 32 = 16) :
    (1 + 2 ^ m).factorization 65537 = 1 + padicValNat 65537 m := by
  have hF : Nat.Prime 65537 := by norm_num
  let : Fact (Nat.Prime 65537) := ⟨hF⟩
  obtain ⟨u, hu⟩ : ∃ u, m = 16 * (2 * u + 1) := ⟨m / 32, by omega⟩
  have huOdd : Odd (2 * u + 1) := ⟨u, rfl⟩
  have hlte := padicValNat.pow_add_pow (p := 65537) (x := (2 : ℕ) ^ 16) (y := 1)
    (by decide : Odd 65537) (by decide) (by decide) huOdd
  rw [one_pow, show (2 : ℕ) ^ 16 + 1 = 65537 by decide, padicValNat_self] at hlte
  rw [Nat.factorization_def _ hF, hu, pow_mul, Nat.add_comm 1, hlte,
    padicValNat.mul (by decide : 16 ≠ 0) (by omega),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬65537 ∣ 16), zero_add]

theorem valuation_balance {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hm : padicValNat 2 n % 32 = 16) :
    n.factorization 65537 = 1 + padicValNat 65537 (padicValNat 2 n) +
      (∑ q ∈ n.primeFactors.erase 2 \ S, (q + 1).factorization 65537) +
      ∑ q ∈ S, (1 + q ^ n.factorization q).factorization 65537 := by
  classical
  let f (p : ℕ) := (1 + p ^ n.factorization p).factorization 65537
  have hfull : (∑ p ∈ n.primeFactors, f p) = n.factorization 65537 := by
    have h := congrArg (fun t : ℕ => t.factorization 65537)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 65537 =
      (2 * n).factorization 65537 at h
    have nz (p : ℕ) (_ : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ≠ 0 := by omega
    rw [Nat.factorization_prod nz, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 65537 ∣ 2), zero_add] at h
    exact h
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr, hne, hsq⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨hpr, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn.2.ne'⟩⟩
  have simple (q : ℕ) (hq : q ∈ n.primeFactors.erase 2 \ S) :
      f q = (q + 1).factorization 65537 := by
    obtain ⟨hqodd, hqS⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hne, hqn⟩ := Finset.mem_erase.mp hqodd
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hqn
    have hlo := hpr.factorization_pos_of_dvd hn.2.ne' hd
    have hhi : ¬ 2 ≤ n.factorization q := fun h =>
      hqS ((hS _).mpr ⟨hpr, hne, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    simp [f, show n.factorization q = 1 by omega, Nat.add_comm]
  have hone := Finset.sum_congr rfl simple
  have hrest := Finset.sum_sdiff (f := f) hsub
  have htwo := Finset.sum_erase_add _ f hmem
  have hseed : f 2 = 1 + padicValNat 65537 (padicValNat 2 n) := by
    dsimp [f]
    rw [Nat.factorization_def n Nat.prime_two, seed_valuation hm]
  change n.factorization 65537 = _ + ∑ q ∈ S, f q
  rw [← hfull, ← htwo, ← hrest, hone, hseed]
  ac_rfl

private theorem supply_budget {n y : ℕ} {S : Finset ℕ} (perf : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h5 : 5 ∣ n) (phase : padicValNat 2 n % 32 = 16) (h16 : 65537 ^ 16 ∣ n)
    (hy : y ∈ S) (hd : y ≠ 65537) (shape : S = {65537,y}) (yl : 40423 ≤ y) (yu : y < 17000000) :
    n.factorization 65537 ≤ 4 + ∑ q ∈ ((n.primeFactors.erase 2 \ S).filter (fun q => 65537 ∣ q+1)), (q+1).factorization 65537 := by
  classical
  subst S
  obtain ⟨yp, _, ysq⟩ := (hS y).mp hy
  have yn := (dvd_pow_self y (by decide : 2 ≠ 0)).trans ysq
  have ym := Nat.mem_primeFactors.mpr ⟨yp, yn, perf.2.ne'⟩
  have two : 2 ∣ n := by
    by_contra h
    rw [padicValNat.eq_zero_of_not_dvd h] at phase
    omega
  have tm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two, perf.2.ne'⟩
  have small (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (pbound : p < 40423) : ¬ p^2 ∣ n := by
    intro hs
    have hin := (hS p).mpr ⟨pp,p2,hs⟩
    rcases Finset.mem_insert.mp hin with eqP | eqY
    · exact (ne_of_lt (pbound.trans (by decide : 40423 < 65537))) eqP
    · exact (ne_of_lt (pbound.trans_le yl)) (Finset.mem_singleton.mp eqY)
  have sat (u : ℕ) (hu : u ∈ n.primeFactors) (hne : u ≠ 5) : ¬ 3 ∣ u ^ n.factorization u + 1 :=
    three_saturated perf (small 3 (by decide) (by decide) (by decide)) h5
      (small 5 (by decide) (by decide) (by decide)) hu hne
  have eraseF : (({65537,y} : Finset ℕ).erase 65537) ⊆ ({y} : Finset ℕ) := by
    intro q hq
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hq
    exact (Finset.mem_insert.mp mem).resolve_left ne
  have rootDvd : 65537 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm]
    by_contra h
    have seed := seed_valuation phase
    rw [Nat.factorization_eq_zero_of_not_dvd h] at seed
    clear * - seed
    omega
  have rootRaw := budget_le_erase perf hS sat tm (by decide) (by decide) rootDvd
  have rootSub : ((({65537,y} : Finset ℕ).erase 65537).erase 2) ⊆ ({y} : Finset ℕ) :=
    fun _ h => eraseF (Finset.mem_erase.mp h).2
  have root : padicValNat 65537 (padicValNat 2 n) ≤ 1 := by
    rw [← Nat.factorization_def n Nat.prime_two]
    simpa only [Finset.card_singleton] using rootRaw.trans (Finset.card_le_card rootSub)
  have partner : (1 + y ^ n.factorization y).factorization 65537 ≤ 2 := by
    rw [Nat.factorization_def _ prime_F, Nat.add_comm]
    by_cases h : 65537 ∣ y ^ n.factorization y + 1
    · have raw := budget_le_erase perf hS sat ym (by clear * - yl; omega) (by clear * - yl; omega) h
      have emptySub : ((({65537,y} : Finset ℕ).erase 65537).erase y) ⊆ (∅ : Finset ℕ) := by
        intro q hq
        obtain ⟨hne, rest⟩ := Finset.mem_erase.mp hq
        exact False.elim (hne (Finset.mem_singleton.mp (eraseF rest)))
      have zero : padicValNat 65537 (n.factorization y) = 0 := by
        simpa using raw.trans (Finset.card_le_card emptySub)
      rw [supplier_valuation prime_F (by decide) yp.one_lt (yp.factorization_pos_of_dvd perf.2.ne' yn) h,
        zero, Nat.add_zero]
      exact FullPartnerBound.all_partners yp hd yu
    · rw [padicValNat.eq_zero_of_not_dvd h]
      decide
  have epos : 16 ≤ n.factorization 65537 := (prime_F.pow_dvd_iff_le_factorization perf.2.ne').mp h16
  have self : (1 + 65537 ^ n.factorization 65537).factorization 65537 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [Nat.add_comm]
    intro dd
    exact prime_F.not_dvd_one
      ((Nat.dvd_add_right (dvd_pow_self 65537 (by clear * - epos; omega : n.factorization 65537 ≠ 0))).mp dd)
  have budget := valuation_balance perf two hS phase
  rw [Finset.sum_pair hd.symm, self, zero_add] at budget
  have fs : (∑ q ∈ ((n.primeFactors.erase 2 \ ({65537,y} : Finset ℕ)).filter (fun q => 65537 ∣ q+1)), (q+1).factorization 65537) =
      ∑ q ∈ n.primeFactors.erase 2 \ {65537,y}, (q+1).factorization 65537 :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro q hq hout
      exact Nat.factorization_eq_zero_of_not_dvd (fun dvd => hout (Finset.mem_filter.mpr ⟨hq,dvd⟩)))
  rw [fs]
  clear * - budget root partner
  omega

private theorem supplier_cases (D : Finset ℕ) (w : ℕ → ℕ) {e : ℕ} (he : 4 < e)
    (upper : e ≤ 4 + ∑ q ∈ D, w q) :
    (∃ q ∈ D, e ≤ 4 + 129*w q) ∨ (130 ≤ D.card ∧ ∀ q ∈ D, 4 + 129*w q < e) := by
  classical
  by_cases large : ∃ q ∈ D, e ≤ 4 + 129*w q
  · exact Or.inl large
  right
  have tight (q : ℕ) (hq : q ∈ D) : 4 + 129*w q < e :=
    lt_of_not_ge (fun h => large ⟨q,hq,h⟩)
  have nonempty : D.Nonempty := by
    by_contra h
    have empty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [empty, Finset.sum_empty, Nat.add_zero] at upper
    omega
  obtain ⟨q,hq,top⟩ := Finset.exists_max_image D w nonempty
  have bound : (∑ p ∈ D, w p) ≤ D.card * w q := calc
    _ ≤ ∑ _p ∈ D, w q := Finset.sum_le_sum top
    _ = _ := by simp
  refine ⟨?_, tight⟩
  by_contra! few
  have b := Nat.mul_le_mul_right (w q) (show D.card ≤ 129 by omega)
  have c := tight q hq
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    ∀ y ∈ S, y ≠ 65537 → S = {65537,y} →
    40423 ≤ y → y < 17000000 → (y % 3 = 2 → y < 8500000) →
    4 ∣ n.factorization y → y ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000 ≤ y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ), p+1=m*y) →
    let D := (n.primeFactors.erase 2 \ S).filter (fun q => 65537 ∣ q+1)
    let e := n.factorization 65537
    e ≤ 4 + ∑ q ∈ D, (q+1).factorization 65537 →
    (∃ q ∈ D, e ≤ 4 + 129 * (q+1).factorization 65537) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    padicValNat 2 n % 32 = 16 →
    65537 ^ 16 ∣ n → (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    (∀ d ∈ ([3,7,17,31,41,43] : List ℕ), ¬ d ∣ padicValNat 2 n / 16) →
    (∏ z ∈ S.erase 65537, (1 + 5 / (z : ℚ))) ≤ 5001/5000 / (1 + 5/(65537:ℚ)) →
    ∀ y ∈ S, y ≠ 65537 → S = {65537,y} →
    40423 ≤ y → y < 17000000 → (y % 3 = 2 → y < 8500000) →
    4 ∣ n.factorization y → y ∉ ([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863] : List ℕ) →
    (350000 ≤ y → ∃ p ∈ n.primeFactors, ∃ m ∈ ([2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ), p+1=m*y) →
    let D := (n.primeFactors.erase 2 \ S).filter (fun q => 65537 ∣ q+1)
    let e := n.factorization 65537
    e ≤ 4 + ∑ q ∈ D, (q+1).factorization 65537 →
    130 ≤ D.card →
    (∀ q ∈ D, 4 + 129 * (q+1).factorization 65537 < e) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A, one⟩ ⟨B, many⟩
  refine ⟨max A B, ?_⟩
  intro n perf ns S reps room cap divis4 has3 has5 has7 has19 extn divis16 mask has31 has223 has607 has3967 lower mass lowerS no8191 has7933 has19423 pgap phase power phaseF avoid tail y ymem diff form yl yu y3 e4 excluded source
  have budget := supply_budget perf reps has5 phase power ymem diff form yl yu
  have epos := (prime_F.pow_dvd_iff_le_factorization perf.2.ne').mp power
  obtain big | ⟨count, small⟩ := supplier_cases (((n.primeFactors.erase 2 \ S).filter (fun q => 65537 ∣ q+1)))
    (fun q => (q+1).factorization 65537) (lt_of_lt_of_le (by decide : 4 < 16) epos) budget
  · exact (one n perf ns S reps room cap has3 has5 has7 has19 extn has31 has223 has607 has3967 lower mass lowerS no8191 has7933 has19423 pgap phase power phaseF avoid tail y ymem diff form yl yu y3 e4 excluded source budget big).trans (Nat.le_max_left _ _)
  · exact (many n perf ns S reps room cap has3 has5 has7 has19 extn has31 has223 has607 has3967 lower mass lowerS no8191 has7933 has19423 pgap phase power phaseF avoid tail y ymem diff form yl yu y3 e4 excluded source budget count small).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3
