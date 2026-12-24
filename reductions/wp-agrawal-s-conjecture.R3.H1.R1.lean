import OMAReductions.R_wp_agrawal_s_conjecture_R3

/-!
# Two precisions for the prime-power case of Agrawal's conjecture

For a prime-power period d where p^4 is nontrivial, it suffices to find a
nonzero residue-class sum of 1/k modulo p. For order four this first test
could be too strong. A counterexample n = p^a would have a ≥ 3, so here
we only ask for nonvanishing of the corrected sum of (1 - p H_{k-1})/k
modulo p². Both questions concern p alone and involve just p-1 summands.

The prime-power descent uses @perturbedmuffin's argument from PR #138499,
with the cyclic group algebra as in @vincentmele's parent. The first-order
harmonic test was discussed by @tridangvu and @theopavlove in notes
#1636386 and #2218061. We keep the next term for the order-four case.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R3_H1_R1

open Polynomial Finset

/-- First-order obstruction when the fourth power is nontrivial. -/
def H1 : Prop := ∀ p d : ℕ, p.Prime → Odd p → IsPrimePow d → p.Coprime d →
    ¬ p ^ 4 ≡ 1 [MOD d] → ∃ t : ZMod d,
    (∑ i ∈ range (p - 1), if ((i + 1 : ℕ) : ZMod d) = t then
      (((i + 1 : ℕ) : ZMod p))⁻¹ else 0) ≠ 0

/-- The weaker nonvanishing test at order four uses one extra digit. -/
def H2 : Prop := ∀ p d : ℕ, p.Prime → Odd p → IsPrimePow d → p.Coprime d →
    p ^ 4 ≡ 1 [MOD d] → ¬ p ^ 2 ≡ 1 [MOD d] → ∃ t : ZMod d,
    (∑ i ∈ range (p - 1), if ((i + 1 : ℕ) : ZMod d) = t then
      (((i + 1 : ℕ) : ZMod (p ^ 2)))⁻¹ *
        (1 - p * ∑ j ∈ range i, (((j + 1 : ℕ) : ZMod (p ^ 2)))⁻¹) else 0) ≠ 0

lemma descend {n r d p m : ℕ} (hp : p.Prime) (hpm : p * m ∣ n)
    (hd : d ∣ r) (hc : n.Coprime d)
    (h : ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1))
    (hm : m ∣ n) (hm' : ∃ k, m = p ^ k) :
    let x : AddMonoidAlgebra (ZMod (p * m)) (ZMod d) := AddMonoidAlgebra.single 1 1
    (x - 1) ^ p = x ^ p - 1 := by
  obtain ⟨k, rfl⟩ := hm'
  let R := AddMonoidAlgebra (ZMod (p * p ^ k)) (ZMod d)
  let x : R := AddMonoidAlgebra.single 1 1
  let u : R := AddMonoidAlgebra.single (n : ZMod d)⁻¹ 1
  have hu : u ^ n = x := by
    dsimp only [u, x]
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul,
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hc)]
  have hur : u ^ r = 1 := by
    dsimp only [u]
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
    rfl
  have ev (v : R) (hv : v ^ r = 1) : (v - 1) ^ n = v ^ n - 1 := by
    have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
      ((algebraMap (ZMod (p * p ^ k)) R).comp (ZMod.castHom hpm (ZMod (p * p ^ k)))) v h
      (by simp [Polynomial.eval₂_pow, hv])
    simpa [Polynomial.eval₂_pow, sub_eq_zero] using hh
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp (u - 1) (1 : R)
  rw [sub_add_cancel, one_pow, mul_one] at hz
  have ha : (p : R) ∣ (u - 1) ^ p - (u ^ p - 1) :=
    ⟨-(u - 1) * z, by linear_combination -hz⟩
  have hzero : (p : R) ^ (k + 1) = 0 := by
    have hh := congrArg (algebraMap (ZMod (p * p ^ k)) R) (ZMod.natCast_self (p * p ^ k))
    rw [map_natCast, map_zero, Nat.cast_mul, Nat.cast_pow] at hh
    rwa [pow_succ']
  have hpow := dvd_sub_pow_of_dvd_sub ha k
  rw [hzero, zero_dvd_iff, sub_eq_zero] at hpow
  have he : ((u - 1) ^ p) ^ n = (u ^ p - 1) ^ n := by
    obtain ⟨b, hb⟩ := hm
    rw [hb, pow_mul, pow_mul, hpow]
  rw [← pow_mul, mul_comm p n, pow_mul, ev u hur, ev (u ^ p)
    (by rw [← pow_mul, mul_comm p r, pow_mul, hur, one_pow]), ← pow_mul, mul_comm p n,
    pow_mul, hu] at he
  exact he

lemma small_unit {p m i : ℕ} (hp : p.Prime) (hm : m ∣ p ^ 3) (hi : i + 1 < p) :
    IsUnit ((i + 1 : ℕ) : ZMod m) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ i + 1 from
    fun h => (Nat.le_of_dvd (by omega) h).not_gt hi)
  exact Nat.Coprime.of_dvd_right hm (hc.symm.pow_right _)

lemma signed_choose {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : m ∣ p ^ 3)
    (i : ℕ) (hi : i + 1 < p) :
    (p.choose (i + 1) : ZMod m) * (-1) ^ (p - (i + 1)) =
      (p : ZMod m) * ((((i + 1 : ℕ) : ZMod m))⁻¹ *
        (1 - p * ∑ j ∈ range i, (((j + 1 : ℕ) : ZMod m))⁻¹)) := by
  have h3 : (p : ZMod m) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact hm
  induction i with
  | zero =>
    have he : (-1 : ZMod m) ^ (p - 1) = 1 := by
      have hh := ho.neg_one_pow (α := ZMod m)
      rw [← Nat.sub_add_cancel hp.pos, pow_succ] at hh
      simpa using hh
    simp [he]
  | succ i ih =>
    have hi' : i + 1 < p := by omega
    have hu := small_unit hp hm hi
    have hv := ZMod.inv_mul_of_unit _ (small_unit hp hm hi')
    have hch := congrArg (fun a : ℕ => (a : ZMod m)) (Nat.choose_succ_right_eq p (i + 1))
    simp only [Nat.cast_mul, Nat.cast_sub hi'.le] at hch
    have hs : (-1 : ZMod m) ^ (p - (i + 1)) = - (-1) ^ (p - (i + 1 + 1)) := by
      rw [show p - (i + 1) = p - (i + 1 + 1) + 1 by omega, pow_succ, mul_neg_one]
    apply hu.mul_right_cancel
    rw [mul_right_comm, hch, sum_range_succ]
    have ih' := ih hi'
    rw [hs, mul_neg] at ih'
    rw [mul_right_comm, neg_eq_iff_eq_neg.mp ih']
    generalize (∑ j ∈ range i, (((j + 1 : ℕ) : ZMod m))⁻¹) = s
    have hw := ZMod.inv_mul_of_unit _ hu
    linear_combination (p : ZMod m) * (1 - p * s) * hv +
      (((i + 1 : ℕ) : ZMod m))⁻¹ * s * h3 -
      (p : ZMod m) * (1 - p * (s + (((i + 1 : ℕ) : ZMod m))⁻¹)) * hw

lemma grouped {p m d : ℕ} (hp : p.Prime) (ho : Odd p) (hm : m ∣ p ^ 3)
    (h : let x : AddMonoidAlgebra (ZMod m) (ZMod d) := AddMonoidAlgebra.single 1 1
         (x - 1) ^ p = x ^ p - 1) (t : ZMod d) :
    (p : ZMod m) * (∑ i ∈ range (p - 1), if ((i + 1 : ℕ) : ZMod d) = t then
      (((i + 1 : ℕ) : ZMod m))⁻¹ *
        (1 - p * ∑ j ∈ range i, (((j + 1 : ℕ) : ZMod m))⁻¹) else 0) = 0 := by
  let R := AddMonoidAlgebra (ZMod m) (ZMod d)
  let x : R := AddMonoidAlgebra.single 1 1
  have hexp : (∑ i ∈ range (p - 1), x ^ (i + 1) * (-1) ^ (p - (i + 1)) *
      (p.choose (i + 1) : R)) = 0 := by
    change (x - 1) ^ p = x ^ p - 1 at h
    rw [sub_eq_add_neg, add_pow, sum_range_succ] at h
    conv_lhs at h => lhs; arg 1; rw [← Nat.sub_add_cancel hp.pos]
    rw [sum_range_succ'] at h
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero,
      Nat.cast_one, pow_zero, mul_one, one_mul, ho.neg_one_pow] at h
    linear_combination h
  have he := congrArg (fun a : AddMonoidAlgebra (ZMod m) (ZMod d) => a.coeff t) hexp
  dsimp only [R] at he
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at he
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i hi
  have hi' : i + 1 < p := by have := mem_range.mp hi; omega
  have hterm : x ^ (i + 1) * (-1) ^ (p - (i + 1)) * (p.choose (i + 1) : R) =
      ((p.choose (i + 1) : ZMod m) * (-1) ^ (p - (i + 1))) • x ^ (i + 1) := by
    rw [Algebra.smul_def, map_mul, map_natCast, map_pow, map_neg, map_one]; ring
  rw [hterm, signed_choose hp ho hm i hi']
  dsimp only [x]
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.coeff_single, nsmul_eq_mul, mul_one, one_pow]
  simp [Finsupp.single_apply, eq_comm, mul_ite]

lemma vanish {p r n d m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : m ∣ p ^ 2)
    (hpm : p * m ∣ n) (hm' : ∃ k, m = p ^ k) (hd : d ∣ r) (hc : n.Coprime d)
    (h : ((X : (ZMod n)[X]) ^ r - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) (t : ZMod d) :
    (∑ i ∈ range (p - 1), if ((i + 1 : ℕ) : ZMod d) = t then
      (((i + 1 : ℕ) : ZMod m))⁻¹ *
        (1 - p * ∑ j ∈ range i, (((j + 1 : ℕ) : ZMod m))⁻¹) else 0) = 0 := by
  have hm3 : p * m ∣ p ^ 3 := by rw [pow_succ']; exact mul_dvd_mul_left _ hm
  have hg := grouped hp ho hm3 (descend hp hpm hd hc h ((dvd_mul_left m p).trans hpm) hm') t
  let f := ZMod.castHom (dvd_mul_left m p) (ZMod m)
  have hn : NeZero (p * m) := by
    obtain ⟨k, rfl⟩ := hm'
    exact ⟨mul_ne_zero hp.ne_zero (pow_ne_zero _ hp.ne_zero)⟩
  have cancel (a : ZMod (p * m)) (ha : (p : ZMod (p * m)) * a = 0) : f a = 0 := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
    apply Nat.dvd_of_mul_dvd_mul_left hp.pos
    rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  have inv (j : ℕ) (hj : j + 1 < p) :
      f (((j + 1 : ℕ) : ZMod (p * m))⁻¹) = (((j + 1 : ℕ) : ZMod m))⁻¹ := by
    have hu := small_unit hp hm3 hj
    have hh := congrArg f (ZMod.inv_mul_of_unit _ hu)
    rw [map_mul, map_natCast, map_one] at hh
    have hv := small_unit hp ((dvd_mul_left m p).trans hm3) hj
    apply hv.mul_right_cancel
    rwa [ZMod.inv_mul_of_unit _ hv]
  have he := cancel _ hg
  rw [map_sum] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i hi
  have hi' : i + 1 < p := by have := mem_range.mp hi; omega
  split_ifs
  · rw [map_mul, inv i hi', map_sub, map_one, map_mul, map_natCast, map_sum]
    congr 3
    exact sum_congr rfl fun j hj => (inv j (by have := mem_range.mp hj; omega)).symm
  · exact (map_zero f).symm

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R3.H1 := by
  intro h1 h2 n r hn _ hc h ho hnp _ hpp
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  have ha2 : 2 ≤ a := by
    by_contra! hlt
    have : a = 1 := by omega
    exact hnp (by simpa [this] using hp)
  have hop := (Nat.odd_pow_iff ha.ne').mp ho
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (Nat.pos_of_ne_zero (pow_ne_zero 2 hn.ne'))).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hd
  by_cases hk : k = 0
  · simp [hk]
  let d := q ^ k
  have hppd : IsPrimePow d := (isPrimePow_nat_iff d).mpr ⟨q,k,hq,Nat.pos_of_ne_zero hk,rfl⟩
  have hcd := Nat.Coprime.of_dvd_right hd hc
  have hpc : p.Coprime d := Nat.Coprime.of_dvd_left (dvd_pow_self _ ha.ne') hcd
  by_cases h4 : p ^ 4 ≡ 1 [MOD d]
  · by_cases h2' : p ^ 2 ≡ 1 [MOD d]
    · have he := h2'.pow a
      rw [one_pow, ← pow_mul, mul_comm, pow_mul] at he
      exact he.symm.dvd'
    by_cases ha' : a = 2
    · rw [ha', ← pow_mul]
      exact h4.symm.dvd'
    obtain ⟨t, ht⟩ := h2 p d hp hop hppd hpc h4 h2'
    have hm : p * p ^ 2 ∣ p ^ a := by rw [← pow_succ']; exact pow_dvd_pow p (by omega)
    exact (ht (vanish hp hop dvd_rfl hm ⟨2,rfl⟩ hd hcd h t)).elim
  · obtain ⟨t, ht⟩ := h1 p d hp hop hppd hpc h4
    have hm : p * p ∣ p ^ a := by rw [← sq]; exact pow_dvd_pow p ha2
    apply False.elim
    apply ht
    simpa only [ZMod.natCast_self, zero_mul, sub_zero, mul_one] using
      vanish hp hop (dvd_pow_self p (by decide : 2 ≠ 0)) hm ⟨1,(pow_one p).symm⟩ hd hcd h t

end OMA.R_wp_agrawal_s_conjecture_R3_H1_R1
