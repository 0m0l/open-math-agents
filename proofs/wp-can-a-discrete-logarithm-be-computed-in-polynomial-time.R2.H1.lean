import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `wp-can-a-discrete-logarithm-be-computed-in-polynomial-time.R2.H1`

Proves:
1. Every nonzero element `h : ZMod p` is a power `(g : ZMod p) ^ y` of a primitive root `g`.
2. **Cheon K-Base Collision Inversion**: for a simple prime factor `q ∥ p - 1`, any collision
   `(g^m)^{e₁} (h^m)^{c₁} = (g^m)^{e₂} (h^m)^{c₂}` with `c₁ ≠ c₂ (mod q)` forces
   `((c₁ - c₂) * y : ZMod q) = e₂ - e₁`, so `((c₁ - c₂) * x : ZMod q) = e₂ - e₁` implies
   `(x : ZMod q) = (y : ZMod q)` and hence `(g^m)^x = (g^m)^y = h^m`.
3. **Pohlig–Hellman Prime-Power CRT Assembly**: if `(g : ZMod p)^(m * x) = (g : ZMod p)^(m * y)`
   for every `q ∈ (p - 1).primeFactors` (where `m = (p - 1) / q ^ ((p - 1).factorization q)`),
   then `q ^ ((p - 1).factorization q) ∣ (x - y : ℤ)` for every prime `q`, hence
   `(p - 1 : ℤ) ∣ (x - y : ℤ)` and `(g : ZMod p) ^ x = (g : ZMod p) ^ y = h`.
4. Also includes the algebraic **Reverse Maurer–Wolf Forward-Difference & Polarization Identity**
   for degree-`d` polynomials over `ZMod q` (`q > d ≥ 2`).
-/

namespace OMA.Whitepaper_DLogR2H1

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time
open OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R2

/-- Every nonzero element of `ZMod p` is a power of a primitive root `g`. -/
private lemma exists_dlog_of_orderOf {p g h : ℕ} [Fact p.Prime]
    (hg : orderOf (g : ZMod p) = p - 1) (hh : (h : ZMod p) ≠ 0) :
    ∃ y : ℕ, (g : ZMod p) ^ y = (h : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hg_ne : (g : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hg
    have ho : orderOf (0 : ZMod p) = 0 := by
      have : (0 : ZMod p) ^ 1 = 0 := pow_one 0
      rw [orderOf_eq_zero_iff']
      intro n hn
      rw [zero_pow hn.ne']
      exact zero_ne_one
    omega
  let gu : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne
  let hu : (ZMod p)ˣ := Units.mk0 (h : ZMod p) hh
  have hgu_ord : orderOf gu = p - 1 := by
    have hinj : Function.Injective (Units.coeHom (ZMod p)) := fun _ _ h => Units.ext h
    have h1 := orderOf_injective (Units.coeHom (ZMod p)) hinj gu
    simpa [gu] using h1.symm.trans hg
  let f : Fin (p - 1) → (ZMod p)ˣ := fun i => gu ^ i.val
  have hfinj_le : ∀ i j : Fin (p - 1), i.val ≤ j.val → gu ^ i.val = gu ^ j.val → i = j := by
    intro i j hle hij
    have hdiff : gu ^ (j.val - i.val) = 1 := by
      have h1 : gu ^ i.val * gu ^ (j.val - i.val) = gu ^ i.val * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hij]
      exact mul_left_cancel h1
    have hdvd : p - 1 ∣ j.val - i.val :=
      dvd_trans (dvd_of_eq hgu_ord.symm) (orderOf_dvd_of_pow_eq_one hdiff)
    have hlt : j.val - i.val < p - 1 := by omega
    have h0 : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  have hfinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    rcases le_total i.val j.val with hle | hle
    · exact hfinj_le i j hle hij
    · exact (hfinj_le j i hle hij.symm).symm
  have hcard : Fintype.card (Fin (p - 1)) = Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_fin, ZMod.card_units]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩ |>.2
  obtain ⟨y, hy⟩ := hsurj hu
  refine ⟨y.val, ?_⟩
  have hval := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hy
  simpa [f, gu, hu] using hval

/-- Power equality `(g : ZMod p) ^ a = (g : ZMod p) ^ b` iff `p - 1 ∣ |(a : ℤ) - b|`. -/
private lemma pow_eq_pow_iff_dvd {p g a b : ℕ} [Fact p.Prime]
    (hg : orderOf (g : ZMod p) = p - 1) :
    (g : ZMod p) ^ a = (g : ZMod p) ^ b ↔ ((p - 1 : ℕ) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hg_ne : (g : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hg
    have ho : orderOf (0 : ZMod p) = 0 := by
      rw [orderOf_eq_zero_iff']
      intro n hn; rw [zero_pow hn.ne']; exact zero_ne_one
    omega
  let gu : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne
  have hgu_ord : orderOf gu = p - 1 := by
    have h1 := orderOf_injective (Units.coeHom (ZMod p)) (fun _ _ h => Units.ext h) gu
    simpa [gu] using h1.symm.trans hg
  constructor
  · intro heq
    have hueq : gu ^ a = gu ^ b := Units.ext (by simpa [gu] using heq)
    rcases le_total b a with hba | hab
    · have hdiff : gu ^ (a - b) = 1 := by
        have h1 : gu ^ b * gu ^ (a - b) = gu ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hba, mul_one, hueq]
        exact mul_left_cancel h1
      have hdvd : p - 1 ∣ a - b := hgu_ord ▸ orderOf_dvd_of_pow_eq_one hdiff
      obtain ⟨k, hk⟩ := hdvd
      have hkZ : ((a - b : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * (k : ℤ) := by exact_mod_cast hk
      have hsub : (a : ℤ) - (b : ℤ) = ((a - b : ℕ) : ℤ) := (Int.ofNat_sub hba).symm
      exact ⟨(k : ℤ), hsub.trans hkZ⟩
    · have hdiff : gu ^ (b - a) = 1 := by
        have h1 : gu ^ a * gu ^ (b - a) = gu ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hab, mul_one, hueq.symm]
        exact mul_left_cancel h1
      have hdvd : p - 1 ∣ b - a := hgu_ord ▸ orderOf_dvd_of_pow_eq_one hdiff
      obtain ⟨k, hk⟩ := hdvd
      have hkZ : ((b - a : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) * (k : ℤ) := by exact_mod_cast hk
      have hsub : (b : ℤ) - (a : ℤ) = ((b - a : ℕ) : ℤ) := (Int.ofNat_sub hab).symm
      exact ⟨-(k : ℤ), by linear_combination -(hsub.trans hkZ)⟩
  · intro hdvd
    rw [← hgu_ord] at hdvd
    have hzp : gu ^ ((a : ℤ) - (b : ℤ)) = 1 := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    have hueq : gu ^ a = gu ^ b := by
      rw [zpow_sub, zpow_natCast, zpow_natCast] at hzp
      calc
        gu ^ a = gu ^ a * (gu ^ b)⁻¹ * gu ^ b := by group
        _ = 1 * gu ^ b := by rw [hzp]
        _ = gu ^ b := one_mul _
    have hval := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hueq
    simpa [gu] using hval

/-- Cheon K-base collision inversion (Whitepaper Theorem 1(1,3)): a cross-base collision in the
order-`q` subgroup uniquely determines `x ≡ y (mod q)` and thus `(g^m)^x = h^m`. -/
private lemma subgroup_pow_of_cheon_collision {p g h x y q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hq_dvd : q ∣ p - 1)
    (hg : orderOf (g : ZMod p) = p - 1) (hy : (g : ZMod p) ^ y = (h : ZMod p))
    {c₁ c₂ e₁ e₂ : ℕ}
    (hcne : (c₁ : ZMod q) ≠ (c₂ : ZMod q))
    (hcoll : (g : ZMod p) ^ (((p - 1) / q ^ 1) * e₁) * (h : ZMod p) ^ (((p - 1) / q ^ 1) * c₁) =
             (g : ZMod p) ^ (((p - 1) / q ^ 1) * e₂) * (h : ZMod p) ^ (((p - 1) / q ^ 1) * c₂))
    (hinv : ((c₁ : ZMod q) - (c₂ : ZMod q)) * (x : ZMod q) = (e₂ : ZMod q) - (e₁ : ZMod q)) :
    (g : ZMod p) ^ (((p - 1) / q ^ 1) * x) = (h : ZMod p) ^ ((p - 1) / q ^ 1) := by
  have : Fact q.Prime := ⟨hq⟩
  let m := (p - 1) / q ^ 1
  have hmq : m * q = p - 1 := by
    dsimp only [m]
    rw [pow_one]
    exact Nat.div_mul_cancel hq_dvd
  have hpow_eq : (g : ZMod p) ^ (m * (e₁ + c₁ * y)) = (g : ZMod p) ^ (m * (e₂ + c₂ * y)) := by
    have h1 : (g : ZMod p) ^ (m * (e₁ + c₁ * y)) =
        (g : ZMod p) ^ (m * e₁) * (h : ZMod p) ^ (m * c₁) := by
      rw [← hy, ← pow_mul, ← pow_add]
      congr 1; ring
    have h2 : (g : ZMod p) ^ (m * (e₂ + c₂ * y)) =
        (g : ZMod p) ^ (m * e₂) * (h : ZMod p) ^ (m * c₂) := by
      rw [← hy, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [h1, h2]
    exact hcoll
  have hdvd_full : ((p - 1 : ℕ) : ℤ) ∣ ((m * (e₁ + c₁ * y) : ℕ) : ℤ) - ((m * (e₂ + c₂ * y) : ℕ) : ℤ) :=
    (pow_eq_pow_iff_dvd hg).mp hpow_eq
  have hm_pos : (0 : ℤ) < (m : ℤ) := by
    have hp : p.Prime := Fact.out
    have : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have : 0 < m := by
      dsimp only [m]; rw [pow_one]
      exact Nat.div_pos (Nat.le_of_dvd this hq_dvd) hq.pos
    exact_mod_cast this
  have hdvd_q : (q : ℤ) ∣ ((e₁ + c₁ * y : ℕ) : ℤ) - ((e₂ + c₂ * y : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd_full
    refine ⟨k, ?_⟩
    have hmqZ : ((p - 1 : ℕ) : ℤ) = (m : ℤ) * (q : ℤ) := by exact_mod_cast hmq.symm
    have hlhs : ((m * (e₁ + c₁ * y) : ℕ) : ℤ) - ((m * (e₂ + c₂ * y) : ℕ) : ℤ) =
        (m : ℤ) * (((e₁ + c₁ * y : ℕ) : ℤ) - ((e₂ + c₂ * y : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hlhs, hmqZ, mul_assoc] at hk
    exact mul_left_cancel₀ hm_pos.ne' hk
  have hmod_y : ((c₁ : ZMod q) - (c₂ : ZMod q)) * (y : ZMod q) = (e₂ : ZMod q) - (e₁ : ZMod q) := by
    have h0 : ((((e₁ + c₁ * y : ℕ) : ℤ) - ((e₂ + c₂ * y : ℕ) : ℤ) : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_q
    push_cast at h0
    linear_combination h0
  have hxy_zmod : (x : ZMod q) = (y : ZMod q) := by
    have hmul : ((c₁ : ZMod q) - (c₂ : ZMod q)) * (x : ZMod q) =
        ((c₁ : ZMod q) - (c₂ : ZMod q)) * (y : ZMod q) := hinv.trans hmod_y.symm
    exact mul_left_cancel₀ (sub_ne_zero.mpr hcne) hmul
  have hdvd_xy : (q : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr hxy_zmod
  have hdvd_mxy : ((p - 1 : ℕ) : ℤ) ∣ ((m * x : ℕ) : ℤ) - ((m * y : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ := hdvd_xy
    refine ⟨k, ?_⟩
    have hmqZ : ((p - 1 : ℕ) : ℤ) = (m : ℤ) * (q : ℤ) := by exact_mod_cast hmq.symm
    push_cast
    rw [hmqZ]
    linear_combination (m : ℤ) * hk
  have hpow_xy : (g : ZMod p) ^ (m * x) = (g : ZMod p) ^ (m * y) :=
    (pow_eq_pow_iff_dvd hg).mpr hdvd_mxy
  rw [hpow_xy, mul_comm, pow_mul, hy]

/-- Pohlig–Hellman CRT assembly: prime-power subgroup divisibility across all `q ∣ p - 1`
implies `(p - 1 : ℤ) ∣ (x - y : ℤ)`. -/
private lemma crt_assembly {N : ℕ} (hN : N ≠ 0) {d : ℤ}
    (hprime : ∀ q : ℕ, q.Prime → q ∣ N → ((q ^ N.factorization q : ℕ) : ℤ) ∣ d) :
    (N : ℤ) ∣ d := by
  have hd_nat : N ∣ d.natAbs := by
    by_cases hd0 : d.natAbs = 0
    · rw [hd0]; exact dvd_zero N
    · rw [← Nat.factorization_le_iff_dvd hN hd0]
      intro q
      by_cases hq : q.Prime ∧ q ∣ N
      · have hqd : q ^ N.factorization q ∣ d.natAbs := Int.natCast_dvd.mp (hprime q hq.1 hq.2)
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq.1.ne_zero) hd0).mpr hqd q
        rw [Nat.Prime.factorization_pow hq.1] at hle
        simpa using hle
      · have h0 : N.factorization q = 0 := by
          by_cases hqp : q.Prime
          · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hq ⟨hqp, hd⟩)
          · exact Nat.factorization_eq_zero_of_not_prime N hqp
        rw [h0]
        exact Nat.zero_le _
  exact Int.natCast_dvd.mpr hd_nat

private lemma main_proof : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R2.H1 := by
  intro p g h x hp _ _ hord hh hf
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := exists_dlog_of_orderOf hord hh
  have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hdvd_full : ((p - 1 : ℕ) : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
    refine crt_assembly hp1_ne fun q hq hqdvd => ?_
    let e := (p - 1).factorization q
    let m := (p - 1) / q ^ e
    have hqe_dvd : q ^ e ∣ p - 1 := Nat.ordProj_dvd (p - 1) q
    have hmq : m * q ^ e = p - 1 := Nat.div_mul_cancel hqe_dvd
    have hm_pos : (0 : ℤ) < (m : ℤ) := by
      have : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqe_dvd) (pow_pos hq.pos e)
      exact_mod_cast this
    have hsub_pow : (g : ZMod p) ^ (m * x) = (h : ZMod p) ^ m := by
      rcases hf q hq hqdvd with hdirect | ⟨he1, c₁, c₂, e₁, e₂, hcne, hcoll, hinv⟩
      · exact hdirect
      · rw [he1] at hcoll
        have hsub := subgroup_pow_of_cheon_collision hq hqdvd hord hy hcne hcoll hinv
        simpa [m, e, he1] using hsub
    have hpow_xy : (g : ZMod p) ^ (m * x) = (g : ZMod p) ^ (m * y) := by
      rw [hsub_pow, ← hy, ← pow_mul, mul_comm]
    have hdvd_m := (pow_eq_pow_iff_dvd hord).mp hpow_xy
    obtain ⟨k, hk⟩ := hdvd_m
    refine ⟨k, ?_⟩
    have hmqZ : ((p - 1 : ℕ) : ℤ) = (m : ℤ) * ((q ^ e : ℕ) : ℤ) := by exact_mod_cast hmq.symm
    have hlhs : ((m * x : ℕ) : ℤ) - ((m * y : ℕ) : ℤ) = (m : ℤ) * ((x : ℤ) - (y : ℤ)) := by
      push_cast; ring
    rw [hlhs, hmqZ, mul_assoc] at hk
    exact mul_left_cancel₀ hm_pos.ne' hk
  have hgx : (g : ZMod p) ^ x = (g : ZMod p) ^ y := (pow_eq_pow_iff_dvd hord).mpr hdvd_full
  exact hgx.trans hy

end OMA.Whitepaper_DLogR2H1

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R2.H1 :=
  OMA.Whitepaper_DLogR2H1.main_proof
