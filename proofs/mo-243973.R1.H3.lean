import OMAReductions.R_mo_243973_R1
import Mathlib

namespace OMA.M243973H3

open OMA.S_mo_243973
open scoped Polynomial

/-- A subring `W ⊆ K` with residue field `k` and uniformizer `ϖ` such that every nonzero
element of `K` factors as `ϖ^n * u` for some `n : ℤ` and unit `u` of `W`. -/
private structure UniformizerDVR (K k : Type) [Field K] [Field k] where
  W : Subring K
  π : W →+* k
  ϖ : W
  res : IsResidueMap W π
  ϖ_ne_zero : (ϖ : K) ≠ 0
  π_ϖ : π ϖ = 0
  decomp : ∀ x : K, x ≠ 0 → ∃ (n : ℤ) (u : W), IsUnit u ∧ x = (ϖ : K) ^ n * (u : K)

private lemma unit_inv_mem {K : Type} [Field K] {W : Subring K} {u : W} (hu : IsUnit u) :
    (u : K)⁻¹ ∈ W := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hmul : (u : K) * (v : K) = 1 := congrArg (fun z : W => (z : K)) hv
  rw [inv_eq_of_mul_eq_one_right hmul]
  exact v.property

private lemma UniformizerDVR.nonneg_of_mem {K k : Type} [Field K] [Field k]
    (D : UniformizerDVR K k) {x : K} (hx : x ∈ D.W) {n : ℤ} {u : D.W}
    (hu : IsUnit u) (hfac : x = (D.ϖ : K) ^ n * (u : K)) : 0 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hm : 0 < (-n).toNat := by omega
  have heq : (D.ϖ : K) ^ (-n).toNat * x = (u : K) := by
    rw [hfac, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ D.ϖ_ne_zero]
    have hsum : ((-n).toNat : ℤ) + n = 0 := by omega
    rw [hsum, zpow_zero, one_mul]
  have hsub : D.ϖ ^ (-n).toNat * ⟨x, hx⟩ = u := by
    apply Subtype.ext
    simpa using heq
  have hzero : D.π u = 0 := by
    rw [← hsub, map_mul, map_pow, D.π_ϖ, zero_pow hm.ne', zero_mul]
  exact (hu.map D.π).ne_zero hzero

private lemma UniformizerDVR.isValSubring {K k : Type} [Field K] [Field k]
    (D : UniformizerDVR K k) : IsValSubring D.W := by
  intro x
  by_cases hx : x = 0
  · exact Or.inl (hx.symm ▸ D.W.zero_mem)
  · obtain ⟨n, u, hu, hfac⟩ := D.decomp x hx
    by_cases hn : 0 ≤ n
    · left
      rw [hfac]
      have hpow : (D.ϖ : K) ^ n = ((D.ϖ ^ n.toNat : D.W) : K) := by
        rw [Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hn]
      rw [hpow]
      exact D.W.mul_mem (D.ϖ ^ n.toNat).property u.property
    · right
      push Not at hn
      have hinv : x⁻¹ = (D.ϖ : K) ^ (-n) * (u : K)⁻¹ := by
        rw [hfac, mul_inv, zpow_neg]
      rw [hinv]
      have hpow : (D.ϖ : K) ^ (-n) = ((D.ϖ ^ (-n).toNat : D.W) : K) := by
        rw [Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [hpow]
      exact D.W.mul_mem (D.ϖ ^ (-n).toNat).property (unit_inv_mem hu)

private lemma UniformizerDVR.hasDim1 {K k : Type} [Field K] [Field k]
    (D : UniformizerDVR K k) : HasDim1 D.W := by
  let M : Ideal D.W := RingHom.ker D.π
  have hMprime : M.IsPrime := RingHom.ker_isPrime D.π
  have hϖM : D.ϖ ∈ M := RingHom.mem_ker.mpr D.π_ϖ
  have hϖ0 : D.ϖ ≠ 0 := fun h => D.ϖ_ne_zero (congrArg (fun z : D.W => (z : K)) h)
  have hbotM : (⊥ : Ideal D.W) < M :=
    lt_of_le_of_ne bot_le (fun h => hϖ0 (Ideal.mem_bot.mp (h.symm ▸ hϖM)))
  refine ⟨M, hMprime, hbotM, ?_⟩
  intro P hP
  by_cases hPbot : P = ⊥
  · exact Or.inl hPbot
  right
  have hPM : P ≤ M := by
    intro x hx
    rw [RingHom.mem_ker, D.res.2]
    intro hu
    exact hP.ne_top (P.eq_top_of_isUnit_mem hx hu)
  have hϖP : D.ϖ ∈ P := by
    obtain ⟨y, hyP, hybot⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hPbot)
    have hy0 : (y : K) ≠ 0 := fun h => hybot (Ideal.mem_bot.mpr (Subtype.ext h))
    obtain ⟨n, u, hu, hfac⟩ := D.decomp (y : K) hy0
    have hn0 : 0 ≤ n := D.nonneg_of_mem y.property hu hfac
    have hn_pos : 0 < n := by
      rcases lt_or_eq_of_le hn0 with hlt | rfl
      · exact hlt
      · exfalso
        have hyu : y = u := Subtype.ext (by simpa using hfac)
        exact hP.ne_top (P.eq_top_of_isUnit_mem (hyu ▸ hyP) hu)
    have hyeq : y = D.ϖ ^ n.toNat * u := by
      apply Subtype.ext
      simpa [Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hn0] using hfac
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hpowP : D.ϖ ^ n.toNat ∈ P := by
      have : D.ϖ ^ n.toNat = y * v := by
        rw [hyeq, mul_assoc, hv, mul_one]
      rw [this]
      exact P.mul_mem_right v hyP
    exact hP.mem_of_pow_mem n.toNat hpowP
  apply le_antisymm hPM
  intro x hxM
  by_cases hx0 : (x : K) = 0
  · have : x = 0 := Subtype.ext hx0
    exact this.symm ▸ P.zero_mem
  · obtain ⟨n, u, hu, hfac⟩ := D.decomp (x : K) hx0
    have hn0 : 0 ≤ n := D.nonneg_of_mem x.property hu hfac
    have hn_pos : 0 < n := by
      rcases lt_or_eq_of_le hn0 with hlt | rfl
      · exact hlt
      · exfalso
        have hxu : x = u := Subtype.ext (by simpa using hfac)
        exact (hu.map D.π).ne_zero (hxu ▸ RingHom.mem_ker.mp hxM)
    have hxeq : x = D.ϖ * (D.ϖ ^ (n.toNat - 1) * u) := by
      apply Subtype.ext
      have hsucc : n.toNat = (n.toNat - 1) + 1 := by omega
      have h1 : (D.ϖ : K) ^ n = (D.ϖ : K) * (D.ϖ : K) ^ (n.toNat - 1) := by
        conv_lhs => rw [← Int.toNat_of_nonneg hn0, zpow_natCast, hsucc, pow_succ']
      change (x : K) = (D.ϖ : K) * ((D.ϖ : K) ^ (n.toNat - 1) * (u : K))
      rw [hfac, h1, mul_assoc]
    rw [hxeq]
    exact P.mul_mem_right _ hϖP

/-! ### Step 0: The p-adic DVR on `ℚ` -/

private lemma rat_den_dvd_of_eq_div {r : ℚ} {z : ℤ} {d : ℕ} (hd : d ≠ 0)
    (h : r = (z : ℚ) / (d : ℚ)) : r.den ∣ d := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hdenQ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have h1 : (r.num : ℚ) / (r.den : ℚ) = (z : ℚ) / (d : ℚ) := by
    rw [Rat.num_div_den, h]
  have h2 : (r.num : ℚ) * (d : ℚ) = (z : ℚ) * (r.den : ℚ) :=
    (div_eq_div_iff hdenQ hdQ).mp h1
  have h3 : r.num * (d : ℤ) = z * (r.den : ℤ) := by exact_mod_cast h2
  have hdvd : (r.den : ℤ) ∣ r.num * (d : ℤ) := ⟨z, by linarith⟩
  have hcop : IsCoprime (r.den : ℤ) r.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    change r.num.natAbs.gcd (r.den : ℤ).natAbs = 1
    simpa [Int.natAbs_natCast] using r.reduced
  have hdvd' : (r.den : ℤ) ∣ (d : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  exact Int.ofNat_dvd.mp hdvd'

private lemma padic_pi_eq_of_eq_div (p : ℕ) [Fact p.Prime] (q : padicSubring p)
    {n : ℤ} {d : ℕ} (hd : ¬ p ∣ d) (h : (q : ℚ) = (n : ℚ) / (d : ℚ)) :
    ((q : ℚ).num : ZMod p) / ((q : ℚ).den : ZMod p) = (n : ZMod p) / (d : ZMod p) := by
  have hd0 : d ≠ 0 := fun h0 => hd (h0.symm ▸ dvd_zero p)
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hdenQ : ((q : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q : ℚ).den_nz
  have h1 : ((q : ℚ).num : ℚ) / ((q : ℚ).den : ℚ) = (n : ℚ) / (d : ℚ) := by
    rw [Rat.num_div_den, h]
  have h2 : ((q : ℚ).num : ℚ) * (d : ℚ) = (n : ℚ) * ((q : ℚ).den : ℚ) :=
    (div_eq_div_iff hdenQ hdQ).mp h1
  have h3 : (q : ℚ).num * (d : ℤ) = n * ((q : ℚ).den : ℤ) := by exact_mod_cast h2
  have h4 : ((q : ℚ).num : ZMod p) * (d : ZMod p) = (n : ZMod p) * ((q : ℚ).den : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) h3
    simpa using this
  have hdenZ : ((q : ℚ).den : ZMod p) ≠ 0 := by
    intro hz
    exact q.property ((ZMod.natCast_eq_zero_iff (q : ℚ).den p).mp hz)
  have hdZ : (d : ZMod p) ≠ 0 := by
    intro hz
    exact hd ((ZMod.natCast_eq_zero_iff d p).mp hz)
  exact (div_eq_div_iff hdenZ hdZ).mpr h4

private def padicPi (p : ℕ) [Fact p.Prime] : padicSubring p →+* ZMod p where
  toFun q := ((q : ℚ).num : ZMod p) / ((q : ℚ).den : ZMod p)
  map_one' := by simp
  map_zero' := by simp
  map_mul' a b := by
    have hp : p.Prime := Fact.out
    have hd : ¬ p ∣ (a : ℚ).den * (b : ℚ).den := fun h =>
      (hp.dvd_mul.mp h).elim a.property b.property
    have heq : ((a * b : padicSubring p) : ℚ) =
        (((a : ℚ).num * (b : ℚ).num : ℤ) : ℚ) / (((a : ℚ).den * (b : ℚ).den : ℕ) : ℚ) := by
      change (a : ℚ) * (b : ℚ) = _
      conv_lhs => rw [← Rat.num_div_den (a : ℚ), ← Rat.num_div_den (b : ℚ)]
      push_cast
      ring
    rw [padic_pi_eq_of_eq_div p (a * b) hd heq]
    push_cast
    ring
  map_add' a b := by
    have hp : p.Prime := Fact.out
    have hd : ¬ p ∣ (a : ℚ).den * (b : ℚ).den := fun h =>
      (hp.dvd_mul.mp h).elim a.property b.property
    have ha0 : ((a : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a : ℚ).den_nz
    have hb0 : ((b : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (b : ℚ).den_nz
    have heq : ((a + b : padicSubring p) : ℚ) =
        (((a : ℚ).num * ((b : ℚ).den : ℤ) + (b : ℚ).num * ((a : ℚ).den : ℤ) : ℤ) : ℚ) /
          (((a : ℚ).den * (b : ℚ).den : ℕ) : ℚ) := by
      change (a : ℚ) + (b : ℚ) = _
      conv_lhs => rw [← Rat.num_div_den (a : ℚ), ← Rat.num_div_den (b : ℚ)]
      push_cast
      rw [div_add_div _ _ ha0 hb0]
      ring
    rw [padic_pi_eq_of_eq_div p (a + b) hd heq]
    have haZ : ((a : ℚ).den : ZMod p) ≠ 0 :=
      fun hz => a.property ((ZMod.natCast_eq_zero_iff _ p).mp hz)
    have hbZ : ((b : ℚ).den : ZMod p) ≠ 0 :=
      fun hz => b.property ((ZMod.natCast_eq_zero_iff _ p).mp hz)
    push_cast
    rw [div_add_div _ _ haZ hbZ]
    ring

private lemma int_sign_sq_eq_one {z : ℤ} (hz : z ≠ 0) :
    (z.sign : ℚ) * (z.sign : ℚ) = 1 := by
  have hZ : z.sign * z.sign = 1 := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · rw [Int.sign_eq_one_of_pos h]; norm_num
  exact_mod_cast hZ

private lemma int_cast_eq_sign_mul_natAbs (z : ℤ) :
    (z : ℚ) = (z.sign : ℚ) * (z.natAbs : ℚ) := by
  have h : z = z.sign * (z.natAbs : ℤ) := (Int.sign_mul_natAbs z).symm
  have := congrArg (Int.cast : ℤ → ℚ) h
  simpa using this

private noncomputable def padicDVR (p : ℕ) [Fact p.Prime] : UniformizerDVR ℚ (ZMod p) where
  W := padicSubring p
  π := padicPi p
  ϖ := ⟨(p : ℚ), by
    change ¬ p ∣ ((p : ℚ)).den
    rw [Rat.den_natCast]
    exact (Fact.out : p.Prime).not_dvd_one⟩
  res := by
    have hp : p.Prime := Fact.out
    constructor
    · intro c
      let n : ℕ := c.val
      have hc : (n : ℚ) ∈ padicSubring p := by
        change ¬ p ∣ (n : ℚ).den
        rw [Rat.den_natCast]
        exact hp.not_dvd_one
      refine ⟨⟨(n : ℚ), hc⟩, ?_⟩
      change ((n : ℚ).num : ZMod p) / ((n : ℚ).den : ZMod p) = c
      rw [Rat.num_natCast, Rat.den_natCast]
      simp [n]
    · intro q
      constructor
      · intro h hu
        exact (hu.map (padicPi p)).ne_zero h
      · intro hnu
        by_contra hne
        have hnumZ : ((q : ℚ).num : ZMod p) ≠ 0 := by
          intro hz
          exact hne (by change ((q : ℚ).num : ZMod p) / ((q : ℚ).den : ZMod p) = 0; simp [hz])
        have hndvdZ : ¬ (p : ℤ) ∣ (q : ℚ).num := fun h =>
          hnumZ ((ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℚ).num p).mpr h)
        have hndvdN : ¬ p ∣ (q : ℚ).num.natAbs := fun h =>
          hndvdZ (Int.natCast_dvd.mpr h)
        have hnum0 : (q : ℚ).num ≠ 0 := fun h => hndvdZ (h.symm ▸ dvd_zero _)
        have hnat0 : (q : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
        have hq0 : (q : ℚ) ≠ 0 := Rat.num_ne_zero.mp hnum0
        have hinv_eq : (q : ℚ)⁻¹ =
            ((((q : ℚ).num.sign * ((q : ℚ).den : ℤ)) : ℤ) : ℚ) /
              (((q : ℚ).num.natAbs : ℕ) : ℚ) := by
          have hsign : ((q : ℚ).num.sign : ℚ) * ((q : ℚ).num.sign : ℚ) = 1 :=
            int_sign_sq_eq_one hnum0
          have hnum_eq : ((q : ℚ).num : ℚ) =
              ((q : ℚ).num.sign : ℚ) * ((q : ℚ).num.natAbs : ℚ) :=
            int_cast_eq_sign_mul_natAbs (q : ℚ).num
          have hnatQ : ((q : ℚ).num.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnat0
          have hsQ : ((q : ℚ).num.sign : ℚ) ≠ 0 := by
            intro hs
            rw [hs, mul_zero] at hsign
            exact zero_ne_one hsign
          conv_lhs => rw [← Rat.num_div_den (q : ℚ), inv_div, hnum_eq]
          push_cast
          rw [div_eq_div_iff (mul_ne_zero hsQ hnatQ) hnatQ]
          calc
            ((q : ℚ).den : ℚ) * ((q : ℚ).num.natAbs : ℚ)
                = ((q : ℚ).den : ℚ) * ((q : ℚ).num.natAbs : ℚ) * 1 := (mul_one _).symm
            _ = ((q : ℚ).den : ℚ) * ((q : ℚ).num.natAbs : ℚ) *
                  (((q : ℚ).num.sign : ℚ) * ((q : ℚ).num.sign : ℚ)) := by rw [hsign]
            _ = ((q : ℚ).num.sign : ℚ) * ((q : ℚ).den : ℚ) *
                  (((q : ℚ).num.sign : ℚ) * ((q : ℚ).num.natAbs : ℚ)) := by ring
        have hinv_mem : (q : ℚ)⁻¹ ∈ padicSubring p := fun hdvd =>
          hndvdN (dvd_trans hdvd (rat_den_dvd_of_eq_div hnat0 hinv_eq))
        exact hnu (isUnit_iff_exists_inv.mpr ⟨⟨(q : ℚ)⁻¹, hinv_mem⟩,
          Subtype.ext (mul_inv_cancel₀ hq0)⟩)
  ϖ_ne_zero := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  π_ϖ := by
    change ((p : ℚ).num : ZMod p) / ((p : ℚ).den : ZMod p) = 0
    simp
  decomp := by
    have hp : p.Prime := Fact.out
    intro q hq
    have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hnat0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
    have hden0 : q.den ≠ 0 := q.den_nz
    let a := q.num.natAbs.factorization p
    let m := ordCompl[p] q.num.natAbs
    let b := q.den.factorization p
    let d := ordCompl[p] q.den
    have hm_mul : p ^ a * m = q.num.natAbs := Nat.ordProj_mul_ordCompl_eq_self q.num.natAbs p
    have hd_mul : p ^ b * d = q.den := Nat.ordProj_mul_ordCompl_eq_self q.den p
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hnat0
    have hpd : ¬ p ∣ d := Nat.not_dvd_ordCompl hp hden0
    have hm0 : m ≠ 0 := fun h => hpm (h.symm ▸ dvd_zero p)
    have hd0 : d ≠ 0 := fun h => hpd (h.symm ▸ dvd_zero p)
    let uQ : ℚ := (((q.num.sign * (m : ℤ)) : ℤ) : ℚ) / (d : ℚ)
    let vQ : ℚ := (((q.num.sign * (d : ℤ)) : ℤ) : ℚ) / (m : ℚ)
    have hu_mem : uQ ∈ padicSubring p := fun hdvd =>
      hpd (dvd_trans hdvd (rat_den_dvd_of_eq_div hd0 rfl))
    have hv_mem : vQ ∈ padicSubring p := fun hdvd =>
      hpm (dvd_trans hdvd (rat_den_dvd_of_eq_div hm0 rfl))
    have hsign : (q.num.sign : ℚ) * (q.num.sign : ℚ) = 1 := int_sign_sq_eq_one hnum0
    have huv : uQ * vQ = 1 := by
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      simp only [uQ, vQ]
      push_cast
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hdQ hmQ)]
      calc
        (q.num.sign : ℚ) * (m : ℚ) * ((q.num.sign : ℚ) * (d : ℚ))
            = ((q.num.sign : ℚ) * (q.num.sign : ℚ)) * ((d : ℚ) * (m : ℚ)) := by ring
        _ = (d : ℚ) * (m : ℚ) := by rw [hsign, one_mul]
    refine ⟨(a : ℤ) - (b : ℤ), ⟨uQ, hu_mem⟩,
      isUnit_iff_exists_inv.mpr ⟨⟨vQ, hv_mem⟩, Subtype.ext huv⟩, ?_⟩
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hnum_eq : (q.num : ℚ) = (q.num.sign : ℚ) * ((p : ℚ) ^ a * (m : ℚ)) := by
      rw [int_cast_eq_sign_mul_natAbs q.num, ← hm_mul]
      push_cast
      rfl
    have hden_eq : (q.den : ℚ) = (p : ℚ) ^ b * (d : ℚ) := by
      rw [← hd_mul]
      push_cast
      rfl
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hpbQ : (p : ℚ) ^ b ≠ 0 := pow_ne_zero b hpQ
    change q = (p : ℚ) ^ ((a : ℤ) - (b : ℤ)) * uQ
    rw [← Rat.num_div_den q, hnum_eq, hden_eq, zpow_sub₀ hpQ, zpow_natCast, zpow_natCast]
    simp only [uQ]
    push_cast
    field_simp [hpbQ, hdQ]

/-! ### Step 1: One-variable Gauss DVR extension functor -/

section GaussStep

variable {K k : Type} [Field K] [Field k] (D : UniformizerDVR K k)

private noncomputable def gaussIncl : D.W[X] →+* K[X] :=
  Polynomial.mapRingHom D.W.subtype

private noncomputable def gaussRed : D.W[X] →+* k[X] :=
  Polynomial.mapRingHom D.π

private noncomputable def gaussEmb : D.W[X] →+* RatFunc K :=
  (algebraMap K[X] (RatFunc K)).comp (gaussIncl D)

private noncomputable def gaussRedRF : D.W[X] →+* RatFunc k :=
  (algebraMap k[X] (RatFunc k)).comp (gaussRed D)

private lemma gaussIncl_injective : Function.Injective (gaussIncl D) :=
  Polynomial.map_injective D.W.subtype Subtype.val_injective

private lemma gaussEmb_injective : Function.Injective (gaussEmb D) :=
  (IsFractionRing.injective K[X] (RatFunc K)).comp (gaussIncl_injective D)

private lemma gaussRed_surjective : Function.Surjective (gaussRed D) :=
  Polynomial.map_surjective D.π D.res.1

private lemma gaussEmb_ne_zero_of_red_ne_zero {b : D.W[X]} (hb : gaussRed D b ≠ 0) :
    gaussEmb D b ≠ 0 := by
  intro h
  have hb0 : b = 0 := gaussEmb_injective D (h.trans (map_zero _).symm)
  exact hb (by rw [hb0, map_zero])

private lemma gaussRedRF_ne_zero_of_red_ne_zero {b : D.W[X]} (hb : gaussRed D b ≠ 0) :
    gaussRedRF D b ≠ 0 :=
  (map_ne_zero_iff (algebraMap k[X] (RatFunc k))
    (IsFractionRing.injective k[X] (RatFunc k))).mpr hb

private lemma gaussEmb_C (c : D.W) :
    gaussEmb D (Polynomial.C c) = algebraMap K (RatFunc K) (c : K) := by
  change algebraMap K[X] (RatFunc K) (Polynomial.map D.W.subtype (Polynomial.C c)) = _
  rw [Polynomial.map_C]
  exact RatFunc.algebraMap_C (c : K)

private lemma gaussRedRF_C (c : D.W) :
    gaussRedRF D (Polynomial.C c) = algebraMap k (RatFunc k) (D.π c) := by
  change algebraMap k[X] (RatFunc k) (Polynomial.map D.π (Polynomial.C c)) = _
  rw [Polynomial.map_C]
  exact RatFunc.algebraMap_C (D.π c)

private lemma poly_primitive_decomp (f : K[X]) (hf : f ≠ 0) :
    ∃ (n : ℤ) (f₀ : D.W[X]), gaussRed D f₀ ≠ 0 ∧
      f = Polynomial.C ((D.ϖ : K) ^ n) * gaussIncl D f₀ := by
  classical
  have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
  let val : ℕ → ℤ := fun i =>
    if h : f.coeff i ≠ 0 then (D.decomp (f.coeff i) h).choose else 0
  let n : ℤ := f.support.inf' hne val
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne val
  let g : K[X] := Polynomial.C ((D.ϖ : K) ^ (-n)) * f
  have hg_mem : ∀ i, g.coeff i ∈ D.W := by
    intro i
    rw [Polynomial.coeff_C_mul]
    by_cases hci : f.coeff i = 0
    · rw [hci, mul_zero]
      exact D.W.zero_mem
    · have hi_mem : i ∈ f.support := Polynomial.mem_support_iff.mpr hci
      have hn_le : n ≤ val i := Finset.inf'_le val hi_mem
      have hspec := (D.decomp (f.coeff i) hci).choose_spec
      obtain ⟨u, hu, hfac⟩ := hspec
      have hval_eq : val i = (D.decomp (f.coeff i) hci).choose := dif_pos hci
      have hdiff : 0 ≤ val i - n := sub_nonneg.mpr hn_le
      have hmul : (D.ϖ : K) ^ (-n) * f.coeff i =
          (D.ϖ : K) ^ (val i - n) * (u : K) := by
        rw [hfac, ← hval_eq, ← mul_assoc, ← zpow_add₀ D.ϖ_ne_zero]
        congr 2
        omega
      rw [hmul]
      have hpow : (D.ϖ : K) ^ (val i - n) = ((D.ϖ ^ (val i - n).toNat : D.W) : K) := by
        rw [Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hdiff]
      rw [hpow]
      exact D.W.mul_mem (D.ϖ ^ (val i - n).toNat).property u.property
  let f₀ : D.W[X] := ∑ i ∈ g.support, Polynomial.monomial i ⟨g.coeff i, hg_mem i⟩
  have hf₀_coeff : ∀ i, (f₀.coeff i : K) = g.coeff i := by
    intro i
    have hc : f₀.coeff i = if i ∈ g.support then ⟨g.coeff i, hg_mem i⟩ else 0 := by
      simp [f₀, Polynomial.coeff_monomial]
    rw [hc]
    split_ifs with h
    · rfl
    · exact (Polynomial.notMem_support_iff.mp h).symm
  have hmap : gaussIncl D f₀ = g := by
    ext i
    change (Polynomial.map D.W.subtype f₀).coeff i = g.coeff i
    rw [Polynomial.coeff_map]
    exact hf₀_coeff i
  have hred_ne : gaussRed D f₀ ≠ 0 := by
    have hci₀ : f.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
    obtain ⟨u₀, hu₀, hfac₀⟩ := (D.decomp (f.coeff i₀) hci₀).choose_spec
    have hval₀ : (D.decomp (f.coeff i₀) hci₀).choose = n :=
      (dif_pos hci₀).symm.trans hi₀_eq.symm
    have hg₀ : g.coeff i₀ = (u₀ : K) := by
      rw [Polynomial.coeff_C_mul, hfac₀, hval₀, ← mul_assoc, ← zpow_add₀ D.ϖ_ne_zero,
        neg_add_cancel, zpow_zero, one_mul]
    have hf₀_i₀ : f₀.coeff i₀ = u₀ := Subtype.ext ((hf₀_coeff i₀).trans hg₀)
    intro hzero
    have hcoeff0 : (gaussRed D f₀).coeff i₀ = 0 := by rw [hzero]; rfl
    change (Polynomial.map D.π f₀).coeff i₀ = 0 at hcoeff0
    rw [Polynomial.coeff_map, hf₀_i₀] at hcoeff0
    exact (hu₀.map D.π).ne_zero hcoeff0
  refine ⟨n, f₀, hred_ne, ?_⟩
  rw [hmap]
  simp only [g, ← mul_assoc, ← Polynomial.C_mul, ← zpow_add₀ D.ϖ_ne_zero,
    add_neg_cancel, zpow_zero, map_one, one_mul]

private noncomputable def gaussSubring : Subring (RatFunc K) where
  carrier := {x : RatFunc K | ∃ (a b : D.W[X]), gaussRed D b ≠ 0 ∧
    x = gaussEmb D a / gaussEmb D b}
  mul_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb₁ hb₂
    · rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb₁ hb₂
    · have he₁ := gaussEmb_ne_zero_of_red_ne_zero D hb₁
      have he₂ := gaussEmb_ne_zero_of_red_ne_zero D hb₂
      rw [div_add_div _ _ he₁ he₂, map_add, map_mul, map_mul, map_mul,
        mul_comm (gaussEmb D b₁)]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, rfl⟩
    refine ⟨-a, b, hb, ?_⟩
    rw [map_neg, neg_div]

private lemma gaussPi_well_defined {a₁ b₁ a₂ b₂ : D.W[X]}
    (hb₁ : gaussRed D b₁ ≠ 0) (hb₂ : gaussRed D b₂ ≠ 0)
    (heq : gaussEmb D a₁ / gaussEmb D b₁ = gaussEmb D a₂ / gaussEmb D b₂) :
    gaussRedRF D a₁ / gaussRedRF D b₁ = gaussRedRF D a₂ / gaussRedRF D b₂ := by
  have he₁ := gaussEmb_ne_zero_of_red_ne_zero D hb₁
  have he₂ := gaussEmb_ne_zero_of_red_ne_zero D hb₂
  have hmulE : gaussEmb D (a₁ * b₂) = gaussEmb D (a₂ * b₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff he₁ he₂).mp heq
  have hmulP : a₁ * b₂ = a₂ * b₁ := gaussEmb_injective D hmulE
  have hmulR : gaussRedRF D a₁ * gaussRedRF D b₂ = gaussRedRF D a₂ * gaussRedRF D b₁ := by
    have := congrArg (gaussRedRF D) hmulP
    simpa only [map_mul] using this
  have hr₁ := gaussRedRF_ne_zero_of_red_ne_zero D hb₁
  have hr₂ := gaussRedRF_ne_zero_of_red_ne_zero D hb₂
  exact (div_eq_div_iff hr₁ hr₂).mpr hmulR

private noncomputable def gaussPiFun (x : gaussSubring D) : RatFunc k :=
  have hx : ∃ (a b : D.W[X]), gaussRed D b ≠ 0 ∧ (x : RatFunc K) = gaussEmb D a / gaussEmb D b :=
    x.property
  gaussRedRF D hx.choose / gaussRedRF D hx.choose_spec.choose

private lemma gaussPiFun_eq (x : gaussSubring D) {a b : D.W[X]}
    (hb : gaussRed D b ≠ 0) (hx : (x : RatFunc K) = gaussEmb D a / gaussEmb D b) :
    gaussPiFun D x = gaussRedRF D a / gaussRedRF D b := by
  have hmem : ∃ (a b : D.W[X]), gaussRed D b ≠ 0 ∧ (x : RatFunc K) = gaussEmb D a / gaussEmb D b :=
    x.property
  have hspec := hmem.choose_spec.choose_spec
  exact gaussPi_well_defined D hspec.1 hb (hspec.2.symm.trans hx)

private noncomputable def gaussPi : gaussSubring D →+* RatFunc k where
  toFun := gaussPiFun D
  map_one' := by
    rw [gaussPiFun_eq D 1 (a := 1) (b := 1) (by simp) (by simp)]
    simp
  map_zero' := by
    rw [gaussPiFun_eq D 0 (a := 0) (b := 1) (by simp) (by simp)]
    simp
  map_mul' x y := by
    obtain ⟨a₁, b₁, hb₁, hx⟩ := x.property
    obtain ⟨a₂, b₂, hb₂, hy⟩ := y.property
    have hb : gaussRed D (b₁ * b₂) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hb₁ hb₂
    have hxy : ((x * y : gaussSubring D) : RatFunc K) =
        gaussEmb D (a₁ * a₂) / gaussEmb D (b₁ * b₂) := by
      change (x : RatFunc K) * (y : RatFunc K) = _
      rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
    rw [gaussPiFun_eq D (x * y) hb hxy, gaussPiFun_eq D x hb₁ hx, gaussPiFun_eq D y hb₂ hy,
      map_mul, map_mul, div_mul_div_comm]
  map_add' x y := by
    obtain ⟨a₁, b₁, hb₁, hx⟩ := x.property
    obtain ⟨a₂, b₂, hb₂, hy⟩ := y.property
    have hb : gaussRed D (b₁ * b₂) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hb₁ hb₂
    have he₁ := gaussEmb_ne_zero_of_red_ne_zero D hb₁
    have he₂ := gaussEmb_ne_zero_of_red_ne_zero D hb₂
    have hr₁ := gaussRedRF_ne_zero_of_red_ne_zero D hb₁
    have hr₂ := gaussRedRF_ne_zero_of_red_ne_zero D hb₂
    have hxy : ((x + y : gaussSubring D) : RatFunc K) =
        gaussEmb D (a₁ * b₂ + a₂ * b₁) / gaussEmb D (b₁ * b₂) := by
      change (x : RatFunc K) + (y : RatFunc K) = _
      rw [hx, hy, div_add_div _ _ he₁ he₂, map_add, map_mul, map_mul, map_mul,
        mul_comm (gaussEmb D b₁)]
    rw [gaussPiFun_eq D (x + y) hb hxy, gaussPiFun_eq D x hb₁ hx, gaussPiFun_eq D y hb₂ hy,
      div_add_div _ _ hr₁ hr₂, map_add, map_mul, map_mul, map_mul]
    ring

private lemma gaussPi_apply (x : gaussSubring D) {a b : D.W[X]}
    (hb : gaussRed D b ≠ 0) (hx : (x : RatFunc K) = gaussEmb D a / gaussEmb D b) :
    gaussPi D x = gaussRedRF D a / gaussRedRF D b :=
  gaussPiFun_eq D x hb hx

private lemma const_mem_gaussSubring (c : D.W) :
    algebraMap K (RatFunc K) (c : K) ∈ gaussSubring D :=
  ⟨Polynomial.C c, 1, by simp, by simp [gaussEmb_C]⟩

private lemma gaussPi_const (c : D.W) (hc : algebraMap K (RatFunc K) (c : K) ∈ gaussSubring D) :
    gaussPi D ⟨algebraMap K (RatFunc K) (c : K), hc⟩ = algebraMap k (RatFunc k) (D.π c) := by
  rw [gaussPi_apply D ⟨_, hc⟩ (a := Polynomial.C c) (b := 1) (by simp) (by simp [gaussEmb_C])]
  simp [gaussRedRF_C]

private noncomputable def gaussDVR : UniformizerDVR (RatFunc K) (RatFunc k) where
  W := gaussSubring D
  π := gaussPi D
  ϖ := ⟨algebraMap K (RatFunc K) (D.ϖ : K), const_mem_gaussSubring D D.ϖ⟩
  res := by
    constructor
    · intro y
      obtain ⟨a, ha⟩ := gaussRed_surjective D y.num
      obtain ⟨b, hb⟩ := gaussRed_surjective D y.denom
      have hb_ne : gaussRed D b ≠ 0 := hb.symm ▸ RatFunc.denom_ne_zero y
      refine ⟨⟨gaussEmb D a / gaussEmb D b, ⟨a, b, hb_ne, rfl⟩⟩, ?_⟩
      rw [gaussPi_apply D _ hb_ne rfl]
      change algebraMap k[X] (RatFunc k) (gaussRed D a) /
          algebraMap k[X] (RatFunc k) (gaussRed D b) = y
      rw [ha, hb, RatFunc.num_div_denom]
    · intro x
      constructor
      · intro h hu
        exact (hu.map (gaussPi D)).ne_zero h
      · intro hnu
        by_contra hne
        obtain ⟨a, b, hb, hx⟩ := x.property
        have hpi : gaussRedRF D a / gaussRedRF D b ≠ 0 := by
          rwa [← gaussPi_apply D x hb hx]
        have ha_ne : gaussRed D a ≠ 0 := by
          intro ha0
          apply hpi
          change algebraMap k[X] (RatFunc k) (gaussRed D a) / _ = 0
          rw [ha0, map_zero, zero_div]
        have he_a := gaussEmb_ne_zero_of_red_ne_zero D ha_ne
        have he_b := gaussEmb_ne_zero_of_red_ne_zero D hb
        refine hnu (isUnit_iff_exists_inv.mpr ⟨⟨gaussEmb D b / gaussEmb D a, ⟨b, a, ha_ne, rfl⟩⟩, ?_⟩)
        apply Subtype.ext
        change (x : RatFunc K) * (gaussEmb D b / gaussEmb D a) = 1
        rw [hx, div_mul_div_comm, mul_comm (gaussEmb D a), div_self (mul_ne_zero he_b he_a)]
  ϖ_ne_zero := (map_ne_zero_iff (algebraMap K (RatFunc K)) (RingHom.injective _)).mpr D.ϖ_ne_zero
  π_ϖ := by
    rw [gaussPi_const D D.ϖ, D.π_ϖ, map_zero]
  decomp := by
    intro x hx
    have hd_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
    have hn_ne : x.num ≠ 0 := by
      intro h0
      apply hx
      rw [← RatFunc.num_div_denom x, h0, map_zero, zero_div]
    obtain ⟨a, f₀, hf₀, hnum⟩ := poly_primitive_decomp D x.num hn_ne
    obtain ⟨b, g₀, hg₀, hden⟩ := poly_primitive_decomp D x.denom hd_ne
    have he_f := gaussEmb_ne_zero_of_red_ne_zero D hf₀
    have he_g := gaussEmb_ne_zero_of_red_ne_zero D hg₀
    let u : gaussSubring D := ⟨gaussEmb D f₀ / gaussEmb D g₀, ⟨f₀, g₀, hg₀, rfl⟩⟩
    let v : gaussSubring D := ⟨gaussEmb D g₀ / gaussEmb D f₀, ⟨g₀, f₀, hf₀, rfl⟩⟩
    have hu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v, by
      apply Subtype.ext
      change (gaussEmb D f₀ / gaussEmb D g₀) * (gaussEmb D g₀ / gaussEmb D f₀) = 1
      rw [div_mul_div_comm, mul_comm (gaussEmb D f₀), div_self (mul_ne_zero he_g he_f)]⟩
    refine ⟨a - b, u, hu, ?_⟩
    have hϖ : algebraMap K (RatFunc K) (D.ϖ : K) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K (RatFunc K)) (RingHom.injective _)).mpr D.ϖ_ne_zero
    change x = (algebraMap K (RatFunc K) (D.ϖ : K)) ^ (a - b) * (gaussEmb D f₀ / gaussEmb D g₀)
    rw [← RatFunc.num_div_denom x, hnum, hden, map_mul, map_mul,
      RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_zpow₀, map_zpow₀]
    change (algebraMap K (RatFunc K) (D.ϖ : K) ^ a * gaussEmb D f₀) /
        (algebraMap K (RatFunc K) (D.ϖ : K) ^ b * gaussEmb D g₀) = _
    rw [zpow_sub₀ hϖ]
    have hϖb : algebraMap K (RatFunc K) (D.ϖ : K) ^ b ≠ 0 := zpow_ne_zero b hϖ
    field_simp [hϖb, he_g]

private lemma gaussSubring_comap :
    (gaussSubring D).comap (algebraMap K (RatFunc K)) = D.W := by
  ext c
  constructor
  · intro hc
    change algebraMap K (RatFunc K) c ∈ gaussSubring D at hc
    by_cases hc0 : c = 0
    · exact hc0.symm ▸ D.W.zero_mem
    · obtain ⟨n, u, hu, hfac⟩ := D.decomp c hc0
      let u' : gaussSubring D :=
        ⟨algebraMap K (RatFunc K) (u : K), const_mem_gaussSubring D u⟩
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      let v' : gaussSubring D :=
        ⟨algebraMap K (RatFunc K) (v : K), const_mem_gaussSubring D v⟩
      have hu' : IsUnit u' := isUnit_iff_exists_inv.mpr ⟨v', by
        apply Subtype.ext
        change algebraMap K (RatFunc K) (u : K) * algebraMap K (RatFunc K) (v : K) = 1
        rw [← map_mul]
        have : (u : K) * (v : K) = 1 := congrArg (fun z : D.W => (z : K)) hv
        rw [this, map_one]⟩
      have hfac' : algebraMap K (RatFunc K) c =
          ((gaussDVR D).ϖ : RatFunc K) ^ n * (u' : RatFunc K) := by
        change algebraMap K (RatFunc K) c =
          (algebraMap K (RatFunc K) (D.ϖ : K)) ^ n * algebraMap K (RatFunc K) (u : K)
        rw [hfac, map_mul, map_zpow₀]
      have hn0 : 0 ≤ n := (gaussDVR D).nonneg_of_mem hc hu' hfac'
      rw [hfac]
      have hpow : (D.ϖ : K) ^ n = ((D.ϖ ^ n.toNat : D.W) : K) := by
        rw [Subring.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hn0]
      rw [hpow]
      exact D.W.mul_mem (D.ϖ ^ n.toNat).property u.property
  · intro hc
    exact const_mem_gaussSubring D ⟨c, hc⟩

end GaussStep

end OMA.M243973H3

theorem OMA.solution : OMA.R_mo_243973_R1.H3 := by
  intro p _
  let D₀ := OMA.M243973H3.padicDVR p
  let D₁ := OMA.M243973H3.gaussDVR D₀
  let D₂ := OMA.M243973H3.gaussDVR D₁
  let f₁ : ℚ →+* RatFunc ℚ :=
    @algebraMap ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
  let f₂ : RatFunc ℚ →+* RatFunc (RatFunc ℚ) :=
    algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))
  have hconst : OMA.S_mo_243973.constEmbedQ = f₂.comp f₁ := Subsingleton.elim _ _
  have hcomap₁ : D₁.W.comap f₁ = OMA.S_mo_243973.padicSubring p :=
    OMA.M243973H3.gaussSubring_comap D₀
  have hcomap₂ : D₂.W.comap f₂ = D₁.W :=
    OMA.M243973H3.gaussSubring_comap D₁
  have hcomap : D₂.W.comap OMA.S_mo_243973.constEmbedQ = OMA.S_mo_243973.padicSubring p := by
    rw [hconst, ← Subring.comap_comap, hcomap₂, hcomap₁]
  refine ⟨D₂.W, D₂.isValSubring, D₂.hasDim1, hcomap, D₂.π, D₂.res, ?_⟩
  intro q hq hv
  have hq₁ : f₁ q ∈ D₁.W := by
    change q ∈ D₁.W.comap f₁
    rwa [hcomap₁]
  have hv' : f₂ (f₁ q) ∈ D₂.W := by
    rwa [← RingHom.comp_apply, ← hconst]
  have hsub : (⟨OMA.S_mo_243973.constEmbedQ q, hv⟩ : D₂.W) = ⟨f₂ (f₁ q), hv'⟩ :=
    Subtype.ext (congrArg (fun g : ℚ →+* RatFunc (RatFunc ℚ) => g q) hconst)
  rw [hsub]
  have h1 := OMA.M243973H3.gaussPi_const D₁ ⟨f₁ q, hq₁⟩ hv'
  have h2 := OMA.M243973H3.gaussPi_const D₀ ⟨q, hq⟩ hq₁
  exact h1.trans (congrArg (algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p)))) h2)
