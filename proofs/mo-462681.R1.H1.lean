import OMAReductions.R_mo_462681_R1
import Mathlib

-- Step mo-462681.R1.H1: hypothesis H1 of reduction mo-462681.R1
-- Credit: @minimumnz
-- Complete proof of the Nagel (1922) / Duke-Friedlander-Iwaniec (1995) / Toth (2000)
-- small-root theorem for irreducible integer quadratic congruences mod primes.


namespace Wave92Nagel

open BigOperators

-- Part 1: Non-splitting arithmetic progression via Quadratic Reciprocity and Dirichlet divergence

lemma coprime_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : Nat.Coprime b m) :
    Nat.Coprime a m := by
  have hrec1 : Nat.gcd a m = Nat.gcd m (a % m) := by
    rw [Nat.gcd_comm a m, Nat.gcd_rec m a, Nat.gcd_comm]
  have hrec2 : Nat.gcd b m = Nat.gcd m (b % m) := by
    rw [Nat.gcd_comm b m, Nat.gcd_rec m b, Nat.gcd_comm]
  unfold Nat.Coprime at hb ⊢
  rw [hrec1, show a % m = b % m from h, ← hrec2]
  exact hb

lemma exists_unit_nonsquare_zmod (r : ℕ) (hr : r.Prime) (hodd : Odd r) :
    ∃ g : ℕ, 1 ≤ g ∧ g < r ∧ jacobiSym (g : ℤ) r = -1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  let sqMap : (ZMod r)ˣ → (ZMod r)ˣ := fun u => u * u
  have hnot_inj : ¬ Function.Injective sqMap := by
    intro hinj
    have h1 : sqMap (-1) = sqMap 1 := by simp [sqMap]
    have heq : (-1 : (ZMod r)ˣ) = 1 := hinj h1
    have hval := congrArg (fun u : (ZMod r)ˣ => (u : ZMod r)) heq
    have htwo : (2 : ZMod r) = 0 := by
      change (-1 : ZMod r) = 1 at hval
      linear_combination -hval
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using htwo)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hnot_surj : ¬ Function.Surjective sqMap :=
    fun hsurj => hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨u, hu⟩ := hnot_surj
  have hnsq : ¬ IsSquare ((u : ZMod r) : ZMod r) := by
    rintro ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hz
      exact Units.ne_zero u hz
    let zu : (ZMod r)ˣ := Units.mk0 z hz_ne
    exact hu zu (Units.ext (by simpa [sqMap, zu] using hz.symm))
  let g : ℕ := (u : ZMod r).val
  have hg_lt : g < r := (u : ZMod r).val_lt
  have hg_cast : ((g : ℤ) : ZMod r) = (u : ZMod r) := by
    dsimp only [g]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have hcast0 : ((g : ℤ) : ZMod r) = 0 := by simp [hg0]
    exact Units.ne_zero u (hg_cast.symm.trans hcast0)
  have hleg : legendreSym r (g : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    rwa [hg_cast]
  rw [jacobiSym.legendreSym.to_jacobiSym] at hleg
  exact ⟨g, hg_pos, hg_lt, hleg⟩

lemma oddPart_spec (n : ℕ) (hn : 0 < n) :
    ∃ e U : ℕ, n = 2 ^ e * U ∧ Odd U ∧ 0 < U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := padicValNat 2 n
  have hdvd : 2 ^ e ∣ n := pow_padicValNat_dvd
  let U := n / 2 ^ e
  have hmul : 2 ^ e * U = n := Nat.mul_div_cancel' hdvd
  have hU_pos : 0 < U := by
    apply Nat.pos_of_ne_zero
    intro hU0
    rw [hU0, mul_zero] at hmul
    omega
  have hU_odd : Odd U := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2dvd : 2 ∣ U := by omega
    obtain ⟨w, hw⟩ := h2dvd
    have hpow_dvd : 2 ^ (e + 1) ∣ n := ⟨w, by rw [← hmul, hw]; ring⟩
    have hle : e + 1 ≤ padicValNat 2 n :=
      (padicValNat_dvd_iff_le (by omega)).mp hpow_dvd
    change e + 1 ≤ e at hle
    omega
  exact ⟨e, U, hmul.symm, hU_odd, hU_pos⟩

lemma jacobiSym_eq_one_of_mod_one {d q : ℕ} (hd_odd : Odd d) (hq_odd : Odd q)
    (hq_half_even : Even (q / 2)) (hmod : q ≡ 1 [MOD d]) :
    jacobiSym (d : ℤ) q = 1 := by
  rw [jacobiSym.quadratic_reciprocity hd_odd hq_odd]
  rcases hq_half_even with ⟨t, ht⟩
  have hsign : (-1 : ℤ) ^ (d / 2 * (q / 2)) = 1 := by
    rw [ht, show d / 2 * (t + t) = 2 * (d / 2 * t) by ring, pow_mul]
    simp
  rw [hsign, one_mul, jacobiSym.mod_left]
  by_cases hd1 : d = 1
  · subst hd1; simp
  · have hd_gt1 : 1 < d := by
      rcases hd_odd with ⟨k, hk⟩
      omega
    have hq_mod : (q : ℤ) % (d : ℤ) = 1 := by
      have hnat : q % d = 1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hd_gt1] at hmod
        exact hmod
      exact_mod_cast hnat
    rw [hq_mod]
    simp

lemma jacobiSym_sq_unit {s : ℤ} {q : ℕ} (hcop : IsCoprime s (q : ℤ)) :
    jacobiSym (s ^ 2) q = 1 := by
  rw [sq, jacobiSym.mul_left, ← sq]
  have hgcd : s.gcd (q : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  exact jacobiSym.sq_one hgcd

lemma exists_nonsplit_progression (b c : ℤ) (hdisc : ∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c) :
    ∃ (M : ℕ) (a : ZMod M), 0 < M ∧ IsUnit a ∧
      ∀ q : ℕ, q.Prime → (q : ZMod M) = a →
        2 < q ∧ ∀ x : ℤ, ¬ ((q : ℤ) ∣ x ^ 2 + b * x + c) := by
  set Δ : ℤ := b ^ 2 - 4 * c
  have hΔ_ne : Δ ≠ 0 := fun h0 => hdisc 0 (by simp [Δ, h0])
  have habs_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
  obtain ⟨d0, s, hd0_pos, hs_pos, hsd0, hsqf⟩ := Nat.sq_mul_squarefree_of_pos habs_pos
  obtain ⟨e2, U, hU_eq, hU_odd, hU_pos⟩ := oddPart_spec Δ.natAbs habs_pos
  let M : ℕ := 8 * U
  have hM_pos : 0 < M := by positivity
  have hcop_8U : Nat.Coprime 8 U := by
    have hcop2 : Nat.Coprime 2 U := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 => by rw [Nat.odd_iff] at hU_odd; omega)
    exact hcop2.pow_left 3
  suffices hex : ∃ A : ℕ, Nat.Coprime A M ∧
      ∀ q : ℕ, q.Prime → q ≡ A [MOD M] → 2 < q ∧ jacobiSym Δ q = -1 by
    obtain ⟨A, hA_cop, hA_prop⟩ := hex
    have : NeZero M := ⟨ne_of_gt hM_pos⟩
    let a : ZMod M := (A : ZMod M)
    have ha_unit : IsUnit a := (ZMod.isUnit_iff_coprime A M).mpr hA_cop
    refine ⟨M, a, hM_pos, ha_unit, fun q hq hqa => ?_⟩
    have hq_mod : q ≡ A [MOD M] := (ZMod.natCast_eq_natCast_iff q A M).mp hqa
    obtain ⟨hq2, hjac⟩ := hA_prop q hq hq_mod
    refine ⟨hq2, fun x hdvd => ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    have h4dvd : (q : ℤ) ∣ (2 * x + b) ^ 2 - Δ := by
      have hid : (2 * x + b) ^ 2 - Δ = 4 * (x ^ 2 + b * x + c) := by
        dsimp only [Δ]; ring
      rw [hid]
      exact dvd_mul_of_dvd_right hdvd 4
    have hsq_mod : ((2 * x + b : ℤ) : ZMod q) ^ 2 = (Δ : ZMod q) := by
      have h0 : (((2 * x + b) ^ 2 - Δ : ℤ) : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h4dvd
      rw [Int.cast_sub, Int.cast_pow] at h0
      exact sub_eq_zero.mp h0
    have hisSq : IsSquare (Δ : ZMod q) :=
      ⟨((2 * x + b : ℤ) : ZMod q), by rw [← sq, hsq_mod]⟩
    have hleg : legendreSym q Δ = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact hjac
    exact ((legendreSym.eq_neg_one_iff q).mp hleg) hisSq
  have hbase_q : ∀ {A q : ℕ}, Nat.Coprime A M → q.Prime → q ≡ A [MOD M] →
      2 < q ∧ Odd q ∧ IsCoprime (s : ℤ) (q : ℤ) := by
    intro A q hAcop hq hqA
    have hqM_cop : Nat.Coprime q M := coprime_of_modEq hqA hAcop
    have hq2_ne : q ≠ 2 := by
      intro h2
      subst h2
      have : 2 ∣ Nat.gcd 2 M := Nat.dvd_gcd (dvd_refl 2) ⟨4 * U, by dsimp [M]; ring⟩
      rw [hqM_cop.gcd_eq_one] at this
      omega
    have hq_gt2 : 2 < q := lt_of_le_of_ne hq.two_le hq2_ne.symm
    have hq_odd : Odd q := hq.odd_of_ne_two hq2_ne
    have hqs_cop : Nat.Coprime s q := by
      apply Nat.coprime_of_dvd'
      intro p hp hps hpq
      have hp_eq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp hpq).symm
      subst hp_eq
      have hp_abs : p ∣ Δ.natAbs := by
        rw [← hsd0]
        exact dvd_mul_of_dvd_left (dvd_trans hps (dvd_pow_self s (by omega))) d0
      rw [hU_eq] at hp_abs
      have hp2_cop : Nat.Coprime p (2 ^ e2) :=
        (hp.coprime_iff_not_dvd.mpr (fun h => by
          have hp2 : 2 = p := (Nat.prime_two.dvd_iff_eq hp.ne_one).mp h
          exact hq2_ne hp2.symm)).pow_right e2
      have hpU : p ∣ U := hp2_cop.dvd_of_dvd_mul_left hp_abs
      have hpM : p ∣ M := dvd_mul_of_dvd_right hpU 8
      have h1 : p ∣ Nat.gcd p M := Nat.dvd_gcd (dvd_refl p) hpM
      rwa [hqM_cop.gcd_eq_one] at h1
    exact ⟨hq_gt2, hq_odd, Int.isCoprime_iff_nat_coprime.mpr hqs_cop⟩
  by_cases hd01 : d0 = 1
  · have hΔ_neg : Δ = -((s : ℤ) ^ 2) := by
      have habs_eq : (Δ.natAbs : ℤ) = (s : ℤ) ^ 2 := by
        have : s ^ 2 = Δ.natAbs := by simpa [hd01] using hsd0
        exact_mod_cast this.symm
      rcases Int.natAbs_eq Δ with hpos | hneg
      · exfalso
        exact hdisc (s : ℤ) (hpos.trans habs_eq).symm
      · rw [hneg, habs_eq]
    obtain ⟨A, hA8, hAU⟩ := Nat.chineseRemainder hcop_8U 3 1
    have hAcop8 : Nat.Coprime A 8 := coprime_of_modEq hA8 (by decide)
    have hAcopU : Nat.Coprime A U := coprime_of_modEq hAU (Nat.coprime_one_left U)
    have hAcopM : Nat.Coprime A M := hAcop8.mul_right hAcopU
    refine ⟨A, hAcopM, fun q hq hqA => ?_⟩
    obtain ⟨hq2, hq_odd, hqs⟩ := hbase_q hAcopM hq hqA
    refine ⟨hq2, ?_⟩
    have hq8 : q % 8 = 3 := by
      have h1 : q ≡ A [MOD 8] := hqA.of_dvd ⟨U, rfl⟩
      simpa [Nat.ModEq] using h1.trans hA8
    have hq4 : q % 4 = 3 := by omega
    rw [hΔ_neg, show -((s : ℤ) ^ 2) = (-1 : ℤ) * ((s : ℤ) ^ 2) by ring,
      jacobiSym.mul_left, jacobiSym_sq_unit hqs, mul_one,
      jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4]
    decide
  · by_cases h2d0 : 2 ∣ d0
    · obtain ⟨d1, rfl⟩ := h2d0
      have hd1_odd : Odd d1 := by
        rw [Nat.odd_iff]
        by_contra hev
        have h2 : 2 ∣ d1 := by omega
        obtain ⟨k, rfl⟩ := h2
        have h4 : 2 * 2 ∣ 2 * (2 * k) := ⟨k, by ring⟩
        have hu := hsqf 2 h4
        have : 2 = 1 := Nat.isUnit_iff.mp hu
        omega
      have hd1_dvd_U : d1 ∣ U := by
        have hd1_abs : d1 ∣ Δ.natAbs := by
          rw [← hsd0]
          exact ⟨s ^ 2 * 2, by ring⟩
        rw [hU_eq] at hd1_abs
        have hcop : Nat.Coprime d1 (2 ^ e2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rw [Nat.odd_iff] at hd1_odd; omega)).symm.pow_right e2
        exact hcop.dvd_of_dvd_mul_left hd1_abs
      obtain ⟨A, hA8, hAU⟩ := Nat.chineseRemainder hcop_8U 5 1
      have hAcop8 : Nat.Coprime A 8 := coprime_of_modEq hA8 (by decide)
      have hAcopU : Nat.Coprime A U := coprime_of_modEq hAU (Nat.coprime_one_left U)
      have hAcopM : Nat.Coprime A M := hAcop8.mul_right hAcopU
      refine ⟨A, hAcopM, fun q hq hqA => ?_⟩
      obtain ⟨hq2, hq_odd, hqs⟩ := hbase_q hAcopM hq hqA
      refine ⟨hq2, ?_⟩
      have hq8 : q % 8 = 5 := by
        have h1 : q ≡ A [MOD 8] := hqA.of_dvd ⟨U, rfl⟩
        simpa [Nat.ModEq] using h1.trans hA8
      have hq4 : q % 4 = 1 := by omega
      have hq_half_even : Even (q / 2) := ⟨(q / 8) * 2 + 1, by omega⟩
      have hqd1 : q ≡ 1 [MOD d1] :=
        (hqA.of_dvd (dvd_mul_of_dvd_right hd1_dvd_U 8)).trans (hAU.of_dvd hd1_dvd_U)
      have hjac_d1 : jacobiSym (d1 : ℤ) q = 1 :=
        jacobiSym_eq_one_of_mod_one hd1_odd hq_odd hq_half_even hqd1
      have hjac_2 : jacobiSym 2 q = -1 := by
        rw [jacobiSym.at_two hq_odd, ZMod.χ₈_nat_mod_eight, hq8]
        decide
      have hjac_neg1 : jacobiSym (-1) q = 1 := by
        rw [jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4]
        decide
      have habs_val : (Δ.natAbs : ℤ) = (s : ℤ) ^ 2 * 2 * (d1 : ℤ) := by
        rw [← hsd0]
        push_cast
        ring
      rcases Int.natAbs_eq Δ with hpos | hneg
      · rw [hpos, habs_val, jacobiSym.mul_left, jacobiSym.mul_left,
          jacobiSym_sq_unit hqs, hjac_2, hjac_d1]
        norm_num
      · rw [hneg, habs_val, show -((s : ℤ) ^ 2 * 2 * (d1 : ℤ)) =
          (-1 : ℤ) * ((s : ℤ) ^ 2 * 2 * (d1 : ℤ)) by ring,
          jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
          hjac_neg1, jacobiSym_sq_unit hqs, hjac_2, hjac_d1]
        norm_num
    · have hd0_gt1 : 1 < d0 := by omega
      have hd0_odd : Odd d0 := by rw [Nat.odd_iff]; omega
      let r0 : ℕ := d0.minFac
      have hr0_prime : r0.Prime := Nat.minFac_prime (by omega)
      have hr0_dvd_d0 : r0 ∣ d0 := Nat.minFac_dvd d0
      have hr0_odd : Odd r0 := by
        rcases hr0_dvd_d0 with ⟨k, hk⟩
        rw [Nat.odd_iff]
        by_contra hev
        have h2r : 2 ∣ r0 := by omega
        have h2d : 2 ∣ d0 := hk ▸ dvd_mul_of_dvd_left h2r k
        rw [Nat.odd_iff] at hd0_odd
        omega
      let d1 : ℕ := d0 / r0
      have hd0_split : r0 * d1 = d0 := Nat.mul_div_cancel' hr0_dvd_d0
      have hd1_odd : Odd d1 := by
        rw [Nat.odd_iff]
        by_contra hev
        have h2 : 2 ∣ d1 := by omega
        have h2d : 2 ∣ d0 := hd0_split ▸ dvd_mul_of_dvd_right h2 r0
        rw [Nat.odd_iff] at hd0_odd
        omega
      have hr0_ndvd_d1 : ¬ (r0 ∣ d1) := by
        intro hdvd
        obtain ⟨k, hk⟩ := hdvd
        have hsq : r0 * r0 ∣ d0 := ⟨k, by rw [← hd0_split, hk]; ring⟩
        have hu := hsqf r0 hsq
        exact hr0_prime.not_isUnit hu
      have hr0_dvd_U : r0 ∣ U := by
        have hr0_abs : r0 ∣ Δ.natAbs := by
          rw [← hsd0, ← hd0_split]
          exact ⟨s ^ 2 * d1, by ring⟩
        rw [hU_eq] at hr0_abs
        have hcop : Nat.Coprime r0 (2 ^ e2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rw [Nat.odd_iff] at hr0_odd; omega)).symm.pow_right e2
        exact hcop.dvd_of_dvd_mul_left hr0_abs
      have : Fact r0.Prime := ⟨hr0_prime⟩
      let f0 : ℕ := padicValNat r0 U
      have hf0_pos : 1 ≤ f0 := by
        have : r0 ^ 1 ∣ U := by simpa using hr0_dvd_U
        exact (padicValNat_dvd_iff_le (by omega)).mp this
      have hrf_dvd_U : r0 ^ f0 ∣ U := pow_padicValNat_dvd
      let W : ℕ := U / r0 ^ f0
      have hU_split : r0 ^ f0 * W = U := Nat.mul_div_cancel' hrf_dvd_U
      have hr0_ndvd_W : ¬ (r0 ∣ W) := by
        intro hdvd
        obtain ⟨k, hw⟩ := hdvd
        have hpow : r0 ^ (f0 + 1) ∣ U := ⟨k, by rw [← hU_split, hw]; ring⟩
        have hle : f0 + 1 ≤ padicValNat r0 U := (padicValNat_dvd_iff_le (by omega)).mp hpow
        change f0 + 1 ≤ f0 at hle
        omega
      have hcop_rf_W : Nat.Coprime (r0 ^ f0) W :=
        (hr0_prime.coprime_iff_not_dvd.mpr hr0_ndvd_W).pow_left f0
      have hd1_dvd_W : d1 ∣ W := by
        have hd1_abs : d1 ∣ Δ.natAbs := by
          rw [← hsd0, ← hd0_split]
          exact ⟨s ^ 2 * r0, by ring⟩
        rw [hU_eq] at hd1_abs
        have hcop2 : Nat.Coprime d1 (2 ^ e2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rw [Nat.odd_iff] at hd1_odd; omega)).symm.pow_right e2
        have hd1_U : d1 ∣ U := hcop2.dvd_of_dvd_mul_left hd1_abs
        rw [← hU_split] at hd1_U
        have hcop_r : Nat.Coprime d1 (r0 ^ f0) :=
          (hr0_prime.coprime_iff_not_dvd.mpr hr0_ndvd_d1).symm.pow_right f0
        exact hcop_r.dvd_of_dvd_mul_left hd1_U
      obtain ⟨g, hg1, hg_lt, hg_jac⟩ := exists_unit_nonsquare_zmod r0 hr0_prime hr0_odd
      obtain ⟨B, hBrf, hBW⟩ := Nat.chineseRemainder hcop_rf_W g 1
      have hg_cop_rf : Nat.Coprime g (r0 ^ f0) :=
        ((hr0_prime.coprime_iff_not_dvd.mpr (fun h => by
          have := Nat.le_of_dvd (by omega) h; omega)).symm).pow_right f0
      have hB_cop_rf : Nat.Coprime B (r0 ^ f0) := coprime_of_modEq hBrf hg_cop_rf
      have hB_cop_W : Nat.Coprime B W := coprime_of_modEq hBW (Nat.coprime_one_left W)
      have hB_cop_U : Nat.Coprime B U := by
        rw [← hU_split]
        exact hB_cop_rf.mul_right hB_cop_W
      obtain ⟨A, hA8, hAU⟩ := Nat.chineseRemainder hcop_8U 1 B
      have hAcop8 : Nat.Coprime A 8 := coprime_of_modEq hA8 (by decide)
      have hAcopU : Nat.Coprime A U := coprime_of_modEq hAU hB_cop_U
      have hAcopM : Nat.Coprime A M := hAcop8.mul_right hAcopU
      refine ⟨A, hAcopM, fun q hq hqA => ?_⟩
      obtain ⟨hq2, hq_odd, hqs⟩ := hbase_q hAcopM hq hqA
      refine ⟨hq2, ?_⟩
      have hq8 : q % 8 = 1 := by
        have h1 : q ≡ A [MOD 8] := hqA.of_dvd ⟨U, rfl⟩
        simpa [Nat.ModEq] using h1.trans hA8
      have hq4 : q % 4 = 1 := by omega
      have hq_half_even : Even (q / 2) := ⟨(q / 8) * 2, by omega⟩
      have hqU : q ≡ B [MOD U] := (hqA.of_dvd (dvd_mul_left U 8)).trans hAU
      have hqr0 : q ≡ g [MOD r0] := by
        have hr0_rf : r0 ∣ r0 ^ f0 := dvd_pow_self r0 (by omega)
        have hr0_U : r0 ∣ U := hU_split ▸ dvd_mul_of_dvd_left hr0_rf W
        exact (hqU.of_dvd hr0_U).trans (hBrf.of_dvd hr0_rf)
      have hqd1 : q ≡ 1 [MOD d1] := by
        have hd1_U : d1 ∣ U := hU_split ▸ dvd_mul_of_dvd_right hd1_dvd_W (r0 ^ f0)
        exact (hqU.of_dvd hd1_U).trans (hBW.of_dvd hd1_dvd_W)
      have hjac_d1 : jacobiSym (d1 : ℤ) q = 1 :=
        jacobiSym_eq_one_of_mod_one hd1_odd hq_odd hq_half_even hqd1
      have hjac_r0 : jacobiSym (r0 : ℤ) q = -1 := by
        rw [jacobiSym.quadratic_reciprocity hr0_odd hq_odd]
        rcases hq_half_even with ⟨t, ht⟩
        have hsign : (-1 : ℤ) ^ (r0 / 2 * (q / 2)) = 1 := by
          rw [ht, show r0 / 2 * (t + t) = 2 * (r0 / 2 * t) by ring, pow_mul]
          simp
        rw [hsign, one_mul, jacobiSym.mod_left]
        have hmod_z : (q : ℤ) % (r0 : ℤ) = (g : ℤ) := by
          have hnat : q % r0 = g := by
            rw [Nat.ModEq, Nat.mod_eq_of_lt hg_lt] at hqr0
            exact hqr0
          exact_mod_cast hnat
        rw [hmod_z]
        exact hg_jac
      have hjac_neg1 : jacobiSym (-1) q = 1 := by
        rw [jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_mod_four, hq4]
        decide
      have habs_val : (Δ.natAbs : ℤ) = (s : ℤ) ^ 2 * (r0 : ℤ) * (d1 : ℤ) := by
        have h0 : s ^ 2 * (r0 * d1) = Δ.natAbs := by rw [hd0_split]; exact hsd0
        rw [← h0]
        push_cast
        ring
      rcases Int.natAbs_eq Δ with hpos | hneg
      · rw [hpos, habs_val, jacobiSym.mul_left, jacobiSym.mul_left,
          jacobiSym_sq_unit hqs, hjac_r0, hjac_d1]
        norm_num
      · rw [hneg, habs_val, show -((s : ℤ) ^ 2 * (r0 : ℤ) * (d1 : ℤ)) =
          (-1 : ℤ) * ((s : ℤ) ^ 2 * (r0 : ℤ) * (d1 : ℤ)) by ring,
          jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
          hjac_neg1, jacobiSym_sq_unit hqs, hjac_r0, hjac_d1]
        norm_num

lemma exists_large_nonsplit_prime_sum (b c : ℤ)
    (hdisc : ∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c) (T : ℝ) :
    ∃ B : Finset ℕ,
      (∀ q ∈ B, q.Prime ∧ 2 < q ∧ ∀ x : ℤ, ¬ ((q : ℤ) ∣ x ^ 2 + b * x + c)) ∧
      T ≤ ∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ) := by
  classical
  obtain ⟨M, a, hM_pos, ha_unit, ha_prop⟩ := exists_nonsplit_progression b c hdisc
  have : NeZero M := ⟨ne_of_gt hM_pos⟩
  let f : ℕ → ℝ := fun n =>
    (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := by
    intro n
    dsimp only [f]
    split_ifs with hp
    · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (Nat.cast_nonneg n)
    · simp
  have hnot_sum : ¬ Summable f :=
    ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha_unit
  have htend : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, f n) Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf_nn).mp hnot_sum
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend T).exists
  let B : Finset ℕ := (Finset.range N).filter (fun q => q.Prime ∧ (q : ZMod M) = a)
  refine ⟨B, ?_, ?_⟩
  · intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq_prime, hqa⟩
    obtain ⟨hq2, hndvd⟩ := ha_prop q hq_prime hqa
    exact ⟨hq_prime, hq2, hndvd⟩
  · have hsum_eq : ∑ n ∈ Finset.range N, f n = ∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ) := by
      dsimp only [B]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      dsimp only [f, ArithmeticFunction.vonMangoldt.residueClass]
      by_cases hp : n.Prime
      · by_cases hna : (n : ZMod M) = a
        · simp [hp, hna, Set.indicator_of_mem, ArithmeticFunction.vonMangoldt_apply_prime hp]
        · simp [hp, hna, Set.indicator_of_notMem]
      · simp [hp]
    rwa [← hsum_eq]


-- Part 2: Unramified arithmetic progression, congruence root counting, and Nagel valuation balance

lemma exists_not_four_dvd_quad (b c : ℤ) :
    ∃ x4 : ℕ, x4 ≤ 2 ∧ ¬ ((4 : ℤ) ∣ (x4 : ℤ) ^ 2 + b * (x4 : ℤ) + c) := by
  by_contra h
  push Not at h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  rcases h0 with ⟨q0, hq0⟩
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  have hdiff : (4 : ℤ) * (q2 - 2 * q1 + q0) = 2 := by
    have : ((2 : ℕ) : ℤ) ^ 2 + b * ((2 : ℕ) : ℤ) + c -
        2 * (((1 : ℕ) : ℤ) ^ 2 + b * ((1 : ℕ) : ℤ) + c) +
        (((0 : ℕ) : ℤ) ^ 2 + b * ((0 : ℕ) : ℤ) + c) = 2 := by
      push_cast
      ring
    linarith
  omega

lemma exists_unramified_ap (b c : ℤ) (hΔ_ne : b ^ 2 - 4 * c ≠ 0)
    (hoddPart : ∀ n : ℕ, 0 < n → ∃ e U : ℕ, n = 2 ^ e * U ∧ Odd U ∧ 0 < U) :
    ∃ (D m0 : ℕ), 4 ≤ D ∧
      (∀ k : ℕ, ¬ ((4 : ℤ) ∣ ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c)) ∧
      (∀ k p : ℕ, p.Prime → Odd p →
        ((p : ℤ) ∣ b ^ 2 - 4 * c ∨ p ∣ D) →
          ¬ ((p : ℤ) ∣ ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c)) := by
  set Δ : ℤ := b ^ 2 - 4 * c
  obtain ⟨e2, U, hU_eq, hU_odd, hU_pos⟩ := hoddPart Δ.natAbs (Int.natAbs_pos.mpr hΔ_ne)
  let D : ℕ := 4 * U
  have hD4 : 4 ≤ D := by dsimp [D]; omega
  have hcop_4U : Nat.Coprime 4 U := by
    have h2U : Nat.Coprime 2 U := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h2 => by rw [Nat.odd_iff] at hU_odd; omega)
    exact h2U.pow_left 2
  obtain ⟨x4, _, hx4⟩ := exists_not_four_dvd_quad b c
  rcases hU_odd with ⟨t, ht⟩
  let z0 : ℤ := ((t + 1 : ℤ) * (1 - b)) % (U : ℤ)
  have hz0_nn : 0 ≤ z0 :=
    Int.emod_nonneg _ (by exact_mod_cast ne_of_gt hU_pos)
  let u0 : ℕ := z0.toNat
  have hu0_cast : (u0 : ℤ) = z0 := Int.toNat_of_nonneg hz0_nn
  have hu0_mod : (U : ℤ) ∣ 2 * (u0 : ℤ) + b - 1 := by
    rw [hu0_cast]
    have hdvd_diff : (U : ℤ) ∣ z0 - (t + 1 : ℤ) * (1 - b) :=
      Int.dvd_of_emod_eq_zero (by dsimp only [z0]; rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
    rcases hdvd_diff with ⟨q, hq⟩
    refine ⟨2 * q + (1 - b), ?_⟩
    have hU_cast : (U : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
    linear_combination 2 * hq - (1 - b) * hU_cast
  have hU_odd' : Odd U := ⟨t, ht⟩
  obtain ⟨m0, hm0_4, hm0_U⟩ := Nat.chineseRemainder hcop_4U x4 u0
  refine ⟨D, m0, hD4, ?_, ?_⟩
  · intro k hdvd4
    have h4_sub : (4 : ℤ) ∣ ((D * k + m0 : ℕ) : ℤ) - (x4 : ℤ) := by
      have hm_mod : (D * k + m0) % 4 = x4 % 4 := by
        have h1 : (4 * U * k + m0) % 4 = m0 % 4 := by
          rw [show 4 * U * k + m0 = m0 + 4 * (U * k) by ring, Nat.add_mul_mod_self_left]
        exact h1.trans hm0_4
      exact Int.ModEq.dvd (by exact_mod_cast hm_mod.symm)
    have h4_qdiff : (4 : ℤ) ∣
        (((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c) -
          ((x4 : ℤ) ^ 2 + b * (x4 : ℤ) + c) := by
      have hid : (((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c) -
          ((x4 : ℤ) ^ 2 + b * (x4 : ℤ) + c) =
        (((D * k + m0 : ℕ) : ℤ) - (x4 : ℤ)) * (((D * k + m0 : ℕ) : ℤ) + (x4 : ℤ) + b) := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left h4_sub _
    exact hx4 (by
      have := dvd_sub hdvd4 h4_qdiff
      rwa [sub_sub_cancel] at this)
  · intro k p hp hp_odd hp_or hdvd_p
    have hp_U : p ∣ U := by
      rcases hp_or with hp_Δ | hp_D
      · have hp_abs : p ∣ Δ.natAbs := by
          have h1 : (p : ℤ).natAbs ∣ Δ.natAbs := Int.natAbs_dvd_natAbs.mpr hp_Δ
          simpa using h1
        rw [hU_eq] at hp_abs
        have hcop2 : Nat.Coprime p (2 ^ e2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rw [Nat.odd_iff] at hp_odd; omega)).symm.pow_right e2
        exact hcop2.dvd_of_dvd_mul_left hp_abs
      · have hcop4 : Nat.Coprime p 4 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rw [Nat.odd_iff] at hp_odd; omega)).symm.pow_right 2
        exact hcop4.dvd_of_dvd_mul_left hp_D
    have hp_Δ : (p : ℤ) ∣ Δ := by
      have hp_abs : p ∣ Δ.natAbs := by
        rw [hU_eq]
        exact dvd_mul_of_dvd_right hp_U (2 ^ e2)
      exact Int.natCast_dvd.mpr hp_abs
    have hU_sub : (U : ℤ) ∣ ((D * k + m0 : ℕ) : ℤ) - (u0 : ℤ) := by
      have hm_mod : (D * k + m0) % U = u0 % U := by
        have h1 : (4 * U * k + m0) % U = m0 % U := by
          rw [show 4 * U * k + m0 = m0 + U * (4 * k) by ring, Nat.add_mul_mod_self_left]
        exact h1.trans hm0_U
      exact Int.ModEq.dvd (by exact_mod_cast hm_mod.symm)
    have hp_y1 : (p : ℤ) ∣ 2 * ((D * k + m0 : ℕ) : ℤ) + b - 1 := by
      have hU_y1 : (U : ℤ) ∣ 2 * ((D * k + m0 : ℕ) : ℤ) + b - 1 := by
        have hid : 2 * ((D * k + m0 : ℕ) : ℤ) + b - 1 =
            2 * (((D * k + m0 : ℕ) : ℤ) - (u0 : ℤ)) + (2 * (u0 : ℤ) + b - 1) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_right hU_sub 2) hu0_mod
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hp_U) hU_y1
    set y : ℤ := 2 * ((D * k + m0 : ℕ) : ℤ) + b
    have hp_ysq : (p : ℤ) ∣ y ^ 2 - 1 := by
      have hid : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
      rw [hid]
      exact dvd_mul_of_dvd_left hp_y1 (y + 1)
    have hp_4f : (p : ℤ) ∣ y ^ 2 - Δ := by
      have hid : y ^ 2 - Δ = 4 * (((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c) := by
        dsimp only [y, Δ]; ring
      rw [hid]
      exact dvd_mul_of_dvd_right hdvd_p 4
    have hp_1 : (p : ℤ) ∣ 1 := by
      have h2 := dvd_add hp_4f hp_Δ
      have hy2 : y ^ 2 - Δ + Δ = y ^ 2 := by ring
      rw [hy2] at h2
      have h3 := dvd_sub h2 hp_ysq
      have h1_eq : y ^ 2 - (y ^ 2 - 1) = 1 := by ring
      rwa [h1_eq] at h3
    have hp_nat1 : p ∣ 1 := by exact_mod_cast hp_1
    exact hp.not_dvd_one hp_nat1

lemma at_most_two_mod_pow {b c : ℤ} {D m0 p j : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hj : 1 ≤ j)
    (hndvd_Δ : ¬ ((p : ℤ) ∣ b ^ 2 - 4 * c)) (hndvd_D : ¬ (p ∣ D))
    {k1 k2 k3 : ℕ}
    (h1 : (p ^ j : ℤ) ∣ ((D * k1 + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k1 + m0 : ℕ) : ℤ) + c)
    (h2 : (p ^ j : ℤ) ∣ ((D * k2 + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k2 + m0 : ℕ) : ℤ) + c)
    (h3 : (p ^ j : ℤ) ∣ ((D * k3 + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k3 + m0 : ℕ) : ℤ) + c) :
    k1 % p ^ j = k2 % p ^ j ∨ k1 % p ^ j = k3 % p ^ j ∨ k2 % p ^ j = k3 % p ^ j := by
  set Δ : ℤ := b ^ 2 - 4 * c
  let y : ℕ → ℤ := fun k => 2 * ((D * k + m0 : ℕ) : ℤ) + b
  have hy_dvd : ∀ {k : ℕ},
      ((p ^ j : ℤ) ∣ ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c) →
        (p ^ j : ℤ) ∣ (y k) ^ 2 - Δ := by
    intro k hk
    have hid : (y k) ^ 2 - Δ =
        4 * (((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c) := by
      dsimp only [y, Δ]; ring
    rw [hid]
    exact dvd_mul_of_dvd_right hk 4
  have hd1 := hy_dvd h1
  have hd2 := hy_dvd h2
  have hd3 := hy_dvd h3
  have hp_dvd_pj : (p : ℤ) ∣ (p ^ j : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega)
  have hp_ndvd_y1 : ¬ ((p : ℤ) ∣ y k1) := by
    intro hpy
    have hpy2 : (p : ℤ) ∣ (y k1) ^ 2 := by
      rw [sq]; exact dvd_mul_of_dvd_left hpy (y k1)
    have hp_y2Δ : (p : ℤ) ∣ (y k1) ^ 2 - Δ := dvd_trans hp_dvd_pj hd1
    have hpΔ : (p : ℤ) ∣ Δ := by
      have hsub := dvd_sub hpy2 hp_y2Δ
      rwa [sub_sub_cancel] at hsub
    exact hndvd_Δ hpΔ
  have hp_ndvd_2 : ¬ (p ∣ 2) := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hcop_pj_2D : Nat.Coprime (p ^ j) (2 * D) := by
    have hc2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hp_ndvd_2
    have hcD : Nat.Coprime p D := hp.coprime_iff_not_dvd.mpr hndvd_D
    exact (hc2.mul_right hcD).pow_left j
  have hmod_of_diff : ∀ {u v : ℕ}, (p ^ j : ℤ) ∣ y u - y v → u % p ^ j = v % p ^ j := by
    intro u v hdiff
    have hid : (y u - y v).natAbs = (2 * D) * (Int.natAbs ((u : ℤ) - (v : ℤ))) := by
      have hz : y u - y v = ((2 * D : ℕ) : ℤ) * ((u : ℤ) - (v : ℤ)) := by
        dsimp only [y]; push_cast; ring
      rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
    have hnat_dvd : p ^ j ∣ (y u - y v).natAbs := by
      have h0 : ((p ^ j : ℕ) : ℤ) ∣ y u - y v := by simpa using hdiff
      exact Int.natCast_dvd.mp h0
    rw [hid] at hnat_dvd
    have hpj_uv : p ^ j ∣ Int.natAbs ((u : ℤ) - (v : ℤ)) :=
      hcop_pj_2D.dvd_of_dvd_mul_left hnat_dvd
    have hz_uv : ((p ^ j : ℕ) : ℤ) ∣ (u : ℤ) - (v : ℤ) := Int.natCast_dvd.mpr hpj_uv
    have hmeq : (u : ℤ) ≡ (v : ℤ) [ZMOD (p ^ j : ℕ)] := Int.modEq_iff_dvd.mpr (by
      rcases hz_uv with ⟨q, hq⟩
      exact ⟨-q, by linarith⟩)
    exact Int.natCast_modEq_iff.mp hmeq
  have hsplit_root : ∀ {w : ℕ}, (p ^ j : ℤ) ∣ (y w) ^ 2 - Δ →
      ((p ^ j : ℤ) ∣ y k1 - y w) ∨ ((p ^ j : ℤ) ∣ y k1 + y w) := by
    intro w hdw
    have hprod : (p ^ j : ℤ) ∣ (y k1 - y w) * (y k1 + y w) := by
      have hid : (y k1 - y w) * (y k1 + y w) = ((y k1) ^ 2 - Δ) - ((y w) ^ 2 - Δ) := by ring
      rw [hid]
      exact dvd_sub hd1 hdw
    let A := (y k1 - y w).natAbs
    let B := (y k1 + y w).natAbs
    have hprod_nat : p ^ j ∣ A * B := by
      have h0 : ((p ^ j : ℕ) : ℤ) ∣ (y k1 - y w) * (y k1 + y w) := by simpa using hprod
      have h1 := Int.natCast_dvd.mp h0
      rwa [Int.natAbs_mul] at h1
    by_cases hpA : p ∣ A
    · left
      have hp_not_B : ¬ (p ∣ B) := by
        intro hpB
        have hpA_z : (p : ℤ) ∣ y k1 - y w := Int.natCast_dvd.mpr hpA
        have hpB_z : (p : ℤ) ∣ y k1 + y w := Int.natCast_dvd.mpr hpB
        have hp_2y1 : (p : ℤ) ∣ 2 * y k1 := by
          have hid : 2 * y k1 = (y k1 - y w) + (y k1 + y w) := by ring
          rw [hid]; exact dvd_add hpA_z hpB_z
        have hp_2y1_nat : p ∣ 2 * (y k1).natAbs := by
          have h0 := Int.natCast_dvd.mp hp_2y1
          rwa [Int.natAbs_mul] at h0
        have hcop2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hp_ndvd_2
        have hp_y1_nat : p ∣ (y k1).natAbs := hcop2.dvd_of_dvd_mul_left hp_2y1_nat
        exact hp_ndvd_y1 (Int.natCast_dvd.mpr hp_y1_nat)
      have hcop_pj_B : Nat.Coprime (p ^ j) B :=
        (hp.coprime_iff_not_dvd.mpr hp_not_B).pow_left j
      have hpj_A : p ^ j ∣ A := hcop_pj_B.dvd_of_dvd_mul_right hprod_nat
      have hz : ((p ^ j : ℕ) : ℤ) ∣ y k1 - y w := Int.natCast_dvd.mpr hpj_A
      simpa using hz
    · right
      have hcop_pj_A : Nat.Coprime (p ^ j) A :=
        (hp.coprime_iff_not_dvd.mpr hpA).pow_left j
      have hpj_B : p ^ j ∣ B := hcop_pj_A.dvd_of_dvd_mul_left hprod_nat
      have hz : ((p ^ j : ℕ) : ℤ) ∣ y k1 + y w := Int.natCast_dvd.mpr hpj_B
      simpa using hz
  rcases hsplit_root hd2 with h12_sub | h12_add
  · exact Or.inl (hmod_of_diff h12_sub)
  · rcases hsplit_root hd3 with h13_sub | h13_add
    · exact Or.inr (Or.inl (hmod_of_diff h13_sub))
    · right; right
      apply hmod_of_diff
      have hid : y k2 - y k3 = (y k1 + y k2) - (y k1 + y k3) := by ring
      rw [hid]
      exact dvd_sub h12_add h13_add

lemma card_hits_mod_pow_le {b c : ℤ} {D m0 K0 N p j : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hj : 1 ≤ j)
    (hndvd_Δ : ¬ ((p : ℤ) ∣ b ^ 2 - 4 * c)) (hndvd_D : ¬ (p ∣ D))
    (G : ℕ → ℕ)
    (hG_eq : ∀ k ∈ Finset.Icc K0 N,
      (G k : ℤ) = ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c) :
    ((Finset.Icc K0 N).filter (fun k => p ^ j ∣ G k)).card ≤ 2 * (N / p ^ j) + 2 := by
  classical
  let S := (Finset.Icc K0 N).filter (fun k => p ^ j ∣ G k)
  have hpj_pos : 0 < p ^ j := Nat.pow_pos hp.pos
  have hpart : S.card =
      ∑ q ∈ Finset.range (N / p ^ j + 1), (S.filter (fun k => k / p ^ j = q)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hk => ⟨k / p ^ j, ?_, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
      have hkN : k ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hkN)
    · intro q1 _ q2 _ hne
      refine Finset.disjoint_left.mpr (fun k hk1 hk2 => hne ?_)
      rw [← (Finset.mem_filter.mp hk1).2, ← (Finset.mem_filter.mp hk2).2]
  have hfiber_le : ∀ q ∈ Finset.range (N / p ^ j + 1),
      (S.filter (fun k => k / p ^ j = q)).card ≤ 2 := by
    intro q _
    by_contra hgt
    have h2lt : 2 < (S.filter (fun k => k / p ^ j = q)).card := by omega
    obtain ⟨k1, hk1, k2, hk2, k3, hk3, hne12, hne13, hne23⟩ := Finset.two_lt_card.mp h2lt
    have hdvd_z : ∀ {k : ℕ}, k ∈ S.filter (fun k => k / p ^ j = q) →
        (p ^ j : ℤ) ∣ ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c := by
      intro k hk
      have hkS := (Finset.mem_filter.mp hk).1
      have hkI := (Finset.mem_filter.mp hkS).1
      have hkD := (Finset.mem_filter.mp hkS).2
      have hz : ((p ^ j : ℕ) : ℤ) ∣ (G k : ℤ) := Int.natCast_dvd_natCast.mpr hkD
      rw [hG_eq k hkI] at hz
      simpa using hz
    have hq1 : k1 / p ^ j = q := (Finset.mem_filter.mp hk1).2
    have hq2 : k2 / p ^ j = q := (Finset.mem_filter.mp hk2).2
    have hq3 : k3 / p ^ j = q := (Finset.mem_filter.mp hk3).2
    have heq_of_mod : ∀ {u v : ℕ}, u / p ^ j = q → v / p ^ j = q →
        u % p ^ j = v % p ^ j → u = v := by
      intro u v hu hv hrem
      rw [← Nat.div_add_mod u (p ^ j), ← Nat.div_add_mod v (p ^ j), hu, hv, hrem]
    rcases at_most_two_mod_pow hp hp2 hj hndvd_Δ hndvd_D
        (hdvd_z hk1) (hdvd_z hk2) (hdvd_z hk3) with hm12 | hm13 | hm23
    · exact hne12 (heq_of_mod hq1 hq2 hm12)
    · exact hne13 (heq_of_mod hq1 hq3 hm13)
    · exact hne23 (heq_of_mod hq2 hq3 hm23)
  rw [hpart]
  calc ∑ q ∈ Finset.range (N / p ^ j + 1), (S.filter (fun k => k / p ^ j = q)).card
      ≤ ∑ _q ∈ Finset.range (N / p ^ j + 1), 2 := Finset.sum_le_sum hfiber_le
    _ = 2 * (N / p ^ j) + 2 := by
        simp [Finset.sum_const]
        omega

lemma log_nat_eq_sum_primeFactors (m : ℕ) (hm : m ≠ 0) :
    Real.log (m : ℝ) =
      ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hprod]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast ne_of_gt (Nat.pow_pos hp_prime.pos)

lemma factorization_prod_eq_sum_hits {K0 N M p : ℕ} (hp : p.Prime)
    (G : ℕ → ℕ) (hG_pos : ∀ k ∈ Finset.Icc K0 N, 0 < G k)
    (hG_le : ∀ k ∈ Finset.Icc K0 N, G k ≤ M) :
    (∏ k ∈ Finset.Icc K0 N, G k).factorization p =
      ∑ j ∈ Finset.Icc 1 (Nat.log p M),
        ((Finset.Icc K0 N).filter (fun k => p ^ j ∣ G k)).card := by
  classical
  have hne : ∀ k ∈ Finset.Icc K0 N, G k ≠ 0 := fun k hk => ne_of_gt (hG_pos k hk)
  have hfp := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_prod hne)
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hfp
  rw [hfp]
  let J := Nat.log p M
  have hterm : ∀ k ∈ Finset.Icc K0 N,
      (G k).factorization p =
        ∑ j ∈ Finset.Icc 1 J, (if p ^ j ∣ G k then 1 else 0) := by
    intro k hk
    let v := (G k).factorization p
    have hv_le : v ≤ J := by
      have hdvd : p ^ v ∣ G k := (hp.pow_dvd_iff_le_factorization (hne k hk)).mpr (le_refl v)
      have hpow_le : p ^ v ≤ M := le_trans (Nat.le_of_dvd (hG_pos k hk) hdvd) (hG_le k hk)
      exact Nat.le_log_of_pow_le hp.one_lt hpow_le
    have hiff : ∀ j : ℕ, (p ^ j ∣ G k) ↔ j ≤ v :=
      fun j => hp.pow_dvd_iff_le_factorization (hne k hk)
    simp_rw [hiff]
    have hsub : (Finset.Icc 1 J).filter (fun j => j ≤ v) = Finset.Icc 1 v := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hsub, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

lemma six_sqrt_mul_log_le_self {N : ℕ} (hN : 331776 ≤ N) :
    6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hN_nn (by norm_num)
  have hlog4 : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have h24_pow : (24 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (24 : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) := by
      have : 24 ^ 4 ≤ N := by norm_num; exact hN
      exact_mod_cast this
    have h2 : ((24 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_natCast (24 : ℝ) 4, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
  calc 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)
      ≤ 6 * Real.sqrt (N : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog4 (by positivity)
    _ = 24 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hsqrt]; ring
    _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right h24_pow (by positivity)
    _ = (N : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        norm_num

lemma quad_ap_bounds (b c : ℤ) {D m0 K0 N k : ℕ}
    (hD4 : 4 ≤ D) (hK0_def : K0 = D * (b.natAbs + c.natAbs + m0 + 2) + 1)
    (hk_lo : K0 ≤ k) (hk_hi : k ≤ N) :
    (k : ℤ) ^ 2 ≤ ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c ∧
      ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c ≤
        ((8 * D ^ 2 * N ^ 2 : ℕ) : ℤ) := by
  set x : ℤ := ((D * k + m0 : ℕ) : ℤ)
  have h4K0 : 4 * (b.natAbs + c.natAbs + m0 + 2) + 1 ≤ K0 := by
    rw [hK0_def]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hD4) 1
  have hk_gt_nat : b.natAbs + c.natAbs + m0 + 2 < k := by omega
  have hk_gt : (b.natAbs : ℤ) + (c.natAbs : ℤ) + (m0 : ℤ) + 2 < (k : ℤ) := by
    exact_mod_cast hk_gt_nat
  have hx_ge_4k : 4 * (k : ℤ) ≤ x := by
    have hnat : 4 * k ≤ D * k + m0 := by
      have := Nat.mul_le_mul_right k hD4
      omega
    have hz : ((4 * k : ℕ) : ℤ) ≤ x := Nat.cast_le.mpr hnat
    push_cast at hz
    exact hz
  have hx_le_2DN : x ≤ 2 * (D : ℤ) * (N : ℤ) := by
    have hm0_le : m0 ≤ D * N := by
      have h1 : m0 ≤ N := by omega
      calc m0 ≤ N := h1
        _ = 1 * N := (one_mul N).symm
        _ ≤ D * N := Nat.mul_le_mul_right N (by omega)
    have hDk : D * k ≤ D * N := Nat.mul_le_mul_left D hk_hi
    have hnat : D * k + m0 ≤ 2 * D * N := by
      calc D * k + m0 ≤ D * N + D * N := Nat.add_le_add hDk hm0_le
        _ = 2 * D * N := by ring
    have hz : x ≤ ((2 * D * N : ℕ) : ℤ) := Nat.cast_le.mpr hnat
    push_cast at hz
    exact hz
  have hx_pos : 1 ≤ x := by
    have : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hb1 : -(b.natAbs : ℤ) ≤ b := by
    have := neg_abs_le b; rwa [← Int.natCast_natAbs] at this
  have hb2 : b ≤ (b.natAbs : ℤ) := by
    have := le_abs_self b; rwa [← Int.natCast_natAbs] at this
  have hc1 : -(c.natAbs : ℤ) ≤ c := by
    have := neg_abs_le c; rwa [← Int.natCast_natAbs] at this
  have hc2 : c ≤ (c.natAbs : ℤ) := by
    have := le_abs_self c; rwa [← Int.natCast_natAbs] at this
  have hbx_lo : -((k : ℤ) * x) ≤ b * x + c := by
    have h1 : -(b.natAbs : ℤ) * x ≤ b * x := mul_le_mul_of_nonneg_right hb1 (by linarith)
    have h2 : -(c.natAbs : ℤ) * x ≤ -(c.natAbs : ℤ) * 1 :=
      mul_le_mul_of_nonpos_left hx_pos (neg_nonpos.mpr (Nat.cast_nonneg _))
    have h3 : ((b.natAbs : ℤ) + (c.natAbs : ℤ)) * x ≤ (k : ℤ) * x :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hbx_hi : b * x + c ≤ (k : ℤ) * x := by
    have h1 : b * x ≤ (b.natAbs : ℤ) * x := mul_le_mul_of_nonneg_right hb2 (by linarith)
    have h2 : (c.natAbs : ℤ) * 1 ≤ (c.natAbs : ℤ) * x :=
      mul_le_mul_of_nonneg_left hx_pos (Nat.cast_nonneg _)
    have h3 : ((b.natAbs : ℤ) + (c.natAbs : ℤ)) * x ≤ (k : ℤ) * x :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hkx_le : 4 * ((k : ℤ) * x) ≤ x ^ 2 := by
    have h1 : (4 * (k : ℤ)) * x ≤ x * x :=
      mul_le_mul_of_nonneg_right hx_ge_4k (by linarith)
    linarith [show (4 * (k : ℤ)) * x = 4 * ((k : ℤ) * x) by ring,
      show x * x = x ^ 2 by ring]
  have hkx_nn : 0 ≤ (k : ℤ) * x := mul_nonneg (Nat.cast_nonneg k) (by linarith)
  have hksq_le : 16 * (k : ℤ) ^ 2 ≤ x ^ 2 := by
    have h1 : (4 * (k : ℤ)) * (4 * (k : ℤ)) ≤ x * x :=
      mul_le_mul hx_ge_4k hx_ge_4k (by positivity) (by linarith)
    linarith [show (4 * (k : ℤ)) * (4 * (k : ℤ)) = 16 * (k : ℤ) ^ 2 by ring,
      show x * x = x ^ 2 by ring]
  have hxsq_le : x ^ 2 ≤ 4 * (D : ℤ) ^ 2 * (N : ℤ) ^ 2 := by
    have h1 : x * x ≤ (2 * (D : ℤ) * (N : ℤ)) * (2 * (D : ℤ) * (N : ℤ)) :=
      mul_le_mul hx_le_2DN hx_le_2DN (by linarith) (by positivity)
    linarith [show (2 * (D : ℤ) * (N : ℤ)) * (2 * (D : ℤ) * (N : ℤ)) =
      4 * (D : ℤ) ^ 2 * (N : ℤ) ^ 2 by ring, show x * x = x ^ 2 by ring]
  constructor
  · linarith [sq_nonneg (k : ℤ)]
  · push_cast
    linarith [sq_nonneg x]

lemma nagel_quadratic_small_roots
    (hoddPart : ∀ n : ℕ, 0 < n → ∃ e U : ℕ, n = 2 ^ e * U ∧ Odd U ∧ 0 < U)
    (hlargeSum : ∀ (b c : ℤ), (∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c) → ∀ T : ℝ,
      ∃ B : Finset ℕ,
        (∀ q ∈ B, q.Prime ∧ 2 < q ∧ ∀ x : ℤ, ¬ ((q : ℤ) ∣ x ^ 2 + b * x + c)) ∧
        T ≤ ∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ)) :
    ∀ (b c : ℤ), (∀ k : ℤ, k ^ 2 ≠ b ^ 2 - 4 * c) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        Set.Infinite {p : ℕ | p.Prime ∧
          ∃ r : ZMod p, r ^ 2 + (b : ZMod p) * r + (c : ZMod p) = 0 ∧
            (r.val : ℝ) < ε * (p : ℝ)} := by
  classical
  intro b c hdisc ε hε0 _
  rw [Set.infinite_iff_exists_gt]
  intro P0
  by_contra hno
  push Not at hno
  have hΔ_ne : b ^ 2 - 4 * c ≠ 0 := fun h0 => hdisc 0 (by simp [h0])
  obtain ⟨D, m0, hD4, hno4, hunram⟩ := exists_unramified_ap b c hΔ_ne hoddPart
  obtain ⟨K0, hK0_def⟩ : ∃ K0 : ℕ, K0 = D * (b.natAbs + c.natAbs + m0 + 2) + 1 := ⟨_, rfl⟩
  have hK0_pos : 1 ≤ K0 := by rw [hK0_def]; omega
  obtain ⟨L, hL_gt_P0, hL_eps⟩ : ∃ L : ℕ, P0 < L ∧ 2 * (D : ℝ) < ε * (L : ℝ) := by
    let L0 : ℕ := max (P0 + 1) (Nat.ceil ((2 * (D : ℝ)) / ε) + 1)
    refine ⟨L0, lt_of_lt_of_le (Nat.lt_succ_self P0) (le_max_left _ _), ?_⟩
    have h1 : (2 * (D : ℝ)) / ε ≤ (Nat.ceil ((2 * (D : ℝ)) / ε) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil ((2 * (D : ℝ)) / ε) + 1 : ℕ) : ℝ) ≤ (L0 : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2
    have h3 : (2 * (D : ℝ)) / ε < (L0 : ℝ) := by linarith
    have h4 := mul_lt_mul_of_pos_left h3 hε0
    rwa [mul_div_cancel₀ _ (ne_of_gt hε0)] at h4
  let T : ℝ := Real.log 2 + 12 * Real.log 4 + 4 * (L : ℝ) * Real.log 4 + 2
  obtain ⟨B, hB_prop, hB_sum⟩ := hlargeSum b c hdisc T
  let C_const : ℝ :=
    2 * Real.log (((K0 - 1).factorial : ℕ) : ℝ) + 2 * ∑ q ∈ B, Real.log (q : ℝ)
  obtain ⟨N, hN_gt_K0, hN_gt_8D2, hN_gt_B, hN_331776, hC_lt_N⟩ :
      ∃ N : ℕ, K0 < N ∧ 8 * D ^ 2 < N ∧ (∀ q ∈ B, q < N) ∧
        331776 ≤ N ∧ C_const < (N : ℝ) := by
    let N0 : ℕ :=
      max (max (K0 + 1) (8 * D ^ 2 + 1))
        (max (B.sup id + 1) (max 331776 (Nat.ceil |C_const| + 1)))
    refine ⟨N0,
      lt_of_lt_of_le (Nat.lt_succ_self K0) (le_trans (le_max_left _ _) (le_max_left _ _)),
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_left _ _)),
      fun q hq => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hq))
        (le_trans (le_max_left _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
    have h1 : C_const ≤ |C_const| := le_abs_self C_const
    have h2 : |C_const| ≤ (Nat.ceil |C_const| : ℝ) := Nat.le_ceil |C_const|
    have h3 : ((Nat.ceil |C_const| + 1 : ℕ) : ℝ) ≤ (N0 : ℝ) :=
      Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    push_cast at h3
    linarith
  let gZ : ℕ → ℤ := fun k => ((D * k + m0 : ℕ) : ℤ) ^ 2 + b * ((D * k + m0 : ℕ) : ℤ) + c
  let G : ℕ → ℕ := fun k => (gZ k).natAbs
  have hgZ_bounds : ∀ k ∈ Finset.Icc K0 N,
      (k : ℤ) ^ 2 ≤ gZ k ∧ gZ k ≤ ((8 * D ^ 2 * N ^ 2 : ℕ) : ℤ) := fun k hk =>
    quad_ap_bounds b c hD4 hK0_def (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hG_eq : ∀ k ∈ Finset.Icc K0 N, (G k : ℤ) = gZ k := by
    intro k hk
    have hpos : 0 ≤ gZ k := le_trans (sq_nonneg _) (hgZ_bounds k hk).1
    exact Int.natAbs_of_nonneg hpos
  have hG_sq : ∀ k ∈ Finset.Icc K0 N, k ^ 2 ≤ G k := by
    intro k hk
    have hz : ((k ^ 2 : ℕ) : ℤ) ≤ (G k : ℤ) := by
      rw [hG_eq k hk]; push_cast; exact (hgZ_bounds k hk).1
    exact_mod_cast hz
  have hG_pos : ∀ k ∈ Finset.Icc K0 N, 0 < G k := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hK0_pos (Finset.mem_Icc.mp hk).1
    exact lt_of_lt_of_le (by positivity : 0 < k ^ 2) (hG_sq k hk)
  let M_ub : ℕ := 8 * D ^ 2 * N ^ 2
  have hG_le : ∀ k ∈ Finset.Icc K0 N, G k ≤ M_ub := by
    intro k hk
    have hz : (G k : ℤ) ≤ (M_ub : ℤ) := by
      rw [hG_eq k hk]; exact (hgZ_bounds k hk).2
    exact_mod_cast hz
  let QN : ℕ := ∏ k ∈ Finset.Icc K0 N, G k
  have hQN_pos : 0 < QN := Finset.prod_pos (fun k hk => hG_pos k hk)
  have hQN_ne : QN ≠ 0 := ne_of_gt hQN_pos
  -- Step A: Lower bound on Real.log QN via factorial
  have hlog_QN_lb :
      2 * Real.log ((N.factorial : ℕ) : ℝ) - 2 * Real.log (((K0 - 1).factorial : ℕ) : ℝ) ≤
        Real.log (QN : ℝ) := by
    have hfact_split : (K0 - 1).factorial * ∏ k ∈ Finset.Icc K0 N, k = N.factorial := by
      have hsub : ∀ n : ℕ, K0 - 1 ≤ n →
          (K0 - 1).factorial * ∏ k ∈ Finset.Icc K0 n, k = n.factorial := by
        intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        induction m with
        | zero =>
          have hempty : Finset.Icc K0 (K0 - 1) = ∅ :=
            Finset.Icc_eq_empty (by omega)
          simp [hempty]
        | succ j ih =>
          have hstep : K0 ≤ j + (K0 - 1) + 1 := by omega
          have hIcc : Finset.Icc K0 (j + (K0 - 1) + 1) =
              insert (j + (K0 - 1) + 1) (Finset.Icc K0 (j + (K0 - 1))) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnotmem : j + (K0 - 1) + 1 ∉ Finset.Icc K0 (j + (K0 - 1)) := by
            simp only [Finset.mem_Icc]; omega
          rw [show j + 1 + (K0 - 1) = j + (K0 - 1) + 1 by omega, hIcc,
            Finset.prod_insert hnotmem, ← mul_assoc, mul_comm (K0 - 1).factorial _,
            mul_assoc, ih (by omega), Nat.factorial_succ]
      exact hsub N (by omega)
    have hprod_le : (N.factorial : ℝ) ^ 2 ≤ (((K0 - 1).factorial : ℝ) ^ 2) * (QN : ℝ) := by
      have hnat : N.factorial ^ 2 ≤ (K0 - 1).factorial ^ 2 * QN := by
        rw [← hfact_split, mul_pow]
        apply Nat.mul_le_mul_left
        rw [← Finset.prod_pow]
        exact Finset.prod_le_prod' (fun k hk => hG_sq k hk)
      exact_mod_cast hnat
    have hN_fac_pos : (0 : ℝ) < (N.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hK_fac_pos : (0 : ℝ) < ((K0 - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (K0 - 1))
    have hlog_le := Real.log_le_log (sq_pos_of_pos hN_fac_pos) hprod_le
    rw [Real.log_pow, Real.log_mul (ne_of_gt (sq_pos_of_pos hK_fac_pos))
      (Nat.cast_ne_zero.mpr hQN_ne), Real.log_pow] at hlog_le
    push_cast at hlog_le ⊢
    linarith
  -- Step B: Every prime factor p of QN satisfies p ≤ L * N and p ∉ B
  have hpf_props : ∀ p ∈ QN.primeFactors,
      p.Prime ∧ p ≤ L * N ∧ p ∉ B ∧
        (2 < p → ¬ ((p : ℤ) ∣ b ^ 2 - 4 * c) ∧ ¬ (p ∣ D)) := by
    intro p hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_QN : p ∣ QN := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨k, hk_mem, hp_dvd_Gk⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd_QN
    have hp_dvd_gZ : (p : ℤ) ∣ gZ k := by
      rw [← hG_eq k hk_mem]
      exact Int.natCast_dvd_natCast.mpr hp_dvd_Gk
    have hp_not_B : p ∉ B := by
      intro hpB
      exact (hB_prop p hpB).2.2 ((D * k + m0 : ℕ) : ℤ) hp_dvd_gZ
    have hp_le_LN : p ≤ L * N := by
      by_contra hgt
      have hLN_lt : L * N < p := by omega
      have hp_gt_P0 : P0 < p := by
        have hN1 : 1 ≤ N := by omega
        calc P0 < L := hL_gt_P0
          _ = L * 1 := (mul_one L).symm
          _ ≤ L * N := Nat.mul_le_mul_left L hN1
          _ < p := hLN_lt
      have hm_le_2DN : D * k + m0 ≤ 2 * D * N := by
        have hk_hi := (Finset.mem_Icc.mp hk_mem).2
        have h4K0 : 4 * (b.natAbs + c.natAbs + m0 + 2) + 1 ≤ K0 := by
          rw [hK0_def]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hD4) 1
        have hm0_lt_K0 : m0 < K0 := by omega
        have hK0_le_DN : K0 ≤ D * N := by nlinarith
        have hDk : D * k ≤ D * N := Nat.mul_le_mul_left D hk_hi
        nlinarith
      have hm_lt_eps_p : ((D * k + m0 : ℕ) : ℝ) < ε * (p : ℝ) := by
        have h1 : ((D * k + m0 : ℕ) : ℝ) ≤ 2 * (D : ℝ) * (N : ℝ) := by
          exact_mod_cast hm_le_2DN
        have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have h2 : 2 * (D : ℝ) * (N : ℝ) < ε * (L : ℝ) * (N : ℝ) :=
          mul_lt_mul_of_pos_right hL_eps hN_pos_r
        have h3 : ε * (L : ℝ) * (N : ℝ) < ε * (p : ℝ) := by
          have hLN_r : (L : ℝ) * (N : ℝ) < (p : ℝ) := by exact_mod_cast hLN_lt
          calc ε * (L : ℝ) * (N : ℝ) = ε * ((L : ℝ) * (N : ℝ)) := by ring
            _ < ε * (p : ℝ) := mul_lt_mul_of_pos_left hLN_r hε0
        linarith
      have hm_lt_p : D * k + m0 < p := by
        have h1 : ((D * k + m0 : ℕ) : ℝ) < (p : ℝ) := by
          have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
          nlinarith [show ε < 1 by linarith]
        exact_mod_cast h1
      let r : ZMod p := ((D * k + m0 : ℕ) : ZMod p)
      have hr_val : r.val = D * k + m0 := ZMod.val_natCast_of_lt hm_lt_p
      have hr_root : r ^ 2 + (b : ZMod p) * r + (c : ZMod p) = 0 := by
        have hz0 : ((gZ k : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (gZ k) p).mpr hp_dvd_gZ
        dsimp only [gZ, r] at hz0 ⊢
        simpa using hz0
      have hle_P0 : p ≤ P0 := hno p ⟨hp_prime, r, hr_root, by rwa [hr_val]⟩
      omega
    refine ⟨hp_prime, hp_le_LN, hp_not_B, fun hp2 => ?_⟩
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    exact ⟨fun hΔ => hunram k p hp_prime hp_odd (Or.inl hΔ) hp_dvd_gZ,
      fun hD => hunram k p hp_prime hp_odd (Or.inr hD) hp_dvd_gZ⟩
  -- Step C: Upper bound on factorization of QN at 2, odd p ≤ N, and N < p ≤ L * N
  have hv2_le : (QN.factorization 2 : ℝ) * Real.log (2 : ℝ) ≤ (N : ℝ) * Real.log 2 := by
    have hne : ∀ k ∈ Finset.Icc K0 N, G k ≠ 0 := fun k hk => ne_of_gt (hG_pos k hk)
    have hfp := congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_prod hne)
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at hfp
    have hle1 : ∀ k ∈ Finset.Icc K0 N, (G k).factorization 2 ≤ 1 := by
      intro k hk
      by_contra hgt
      have h2le : 2 ≤ (G k).factorization 2 := by omega
      have h4dvd : 2 ^ 2 ∣ G k :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (hne k hk)).mpr h2le
      have h4z : (4 : ℤ) ∣ gZ k := by
        rw [← hG_eq k hk]
        exact_mod_cast h4dvd
      exact hno4 k h4z
    have hsum_le : QN.factorization 2 ≤ N := by
      dsimp only [QN]
      rw [hfp]
      calc ∑ k ∈ Finset.Icc K0 N, (G k).factorization 2
          ≤ ∑ _k ∈ Finset.Icc K0 N, 1 := Finset.sum_le_sum hle1
        _ = (Finset.Icc K0 N).card := by simp
        _ ≤ N := by rw [Nat.card_Icc]; omega
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum_le) hlog2_nn
  have hM_lt_N3 : M_ub < N ^ 3 := by
    dsimp only [M_ub]
    have : 8 * D ^ 2 * N ^ 2 < N * N ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hN_gt_8D2 (by positivity : 0 < N ^ 2)
    simpa [pow_succ'] using this
  have hlog_M_le : Real.log (M_ub : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hM_pos : (0 : ℝ) < (M_ub : ℝ) := by
      dsimp only [M_ub]; positivity
    have hlt_r : (M_ub : ℝ) ≤ ((N : ℝ) ^ (3 : ℕ)) := by
      exact_mod_cast le_of_lt hM_lt_N3
    have h1 := Real.log_le_log hM_pos hlt_r
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hv_odd_small : ∀ p ∈ QN.primeFactors, 2 < p → p ≤ N →
      (QN.factorization p : ℝ) * Real.log (p : ℝ) ≤
        2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) +
          6 * Real.log (N : ℝ) := by
    intro p hp_mem hp2 hpN
    obtain ⟨hp_prime, _, _, hunr_p⟩ := hpf_props p hp_mem
    obtain ⟨hndvd_Δ, hndvd_D⟩ := hunr_p hp2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hfac_eq := factorization_prod_eq_sum_hits (M := M_ub) hp_prime G hG_pos hG_le
    let J := Nat.log p M_ub
    have hN_le_M : N ≤ M_ub := by
      dsimp only [M_ub]
      have h1 : 1 ≤ 8 * D ^ 2 * N := by
        have : 1 ≤ N := by omega
        nlinarith [hD4]
      nlinarith
    have hlog_lt : Nat.log p N < J + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right hN_le_M)
    have hleg := padicValNat_factorial (p := p) (n := N) (b := J + 1) hlog_lt
    rw [← Nat.factorization_def N.factorial hp_prime] at hleg
    have hIcc_Ico : Finset.Icc 1 J = Finset.Ico 1 (J + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have hv_nat : QN.factorization p ≤ 2 * N.factorial.factorization p + 2 * J := by
      dsimp only [QN]
      rw [hfac_eq]
      calc ∑ j ∈ Finset.Icc 1 J, ((Finset.Icc K0 N).filter (fun k => p ^ j ∣ G k)).card
          ≤ ∑ j ∈ Finset.Icc 1 J, (2 * (N / p ^ j) + 2) := by
            apply Finset.sum_le_sum
            intro j hj
            exact card_hits_mod_pow_le hp_prime hp2 (Finset.mem_Icc.mp hj).1
              hndvd_Δ hndvd_D G hG_eq
        _ = 2 * (∑ j ∈ Finset.Ico 1 (J + 1), N / p ^ j) + ∑ _j ∈ Finset.Icc 1 J, 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hIcc_Ico]
        _ ≤ 2 * N.factorial.factorization p + 2 * J := by
            rw [← hleg, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            omega
    have hJ_log : (J : ℝ) * Real.log (p : ℝ) ≤ Real.log (M_ub : ℝ) := by
      have hM_ne : M_ub ≠ 0 := by dsimp [M_ub]; positivity
      have hpow_le : (p : ℝ) ^ J ≤ (M_ub : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self p hM_ne
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
      have h1 := Real.log_le_log (pow_pos hp_pos_r J) hpow_le
      rwa [Real.log_pow] at h1
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv_nat) hlogp_nn
    push_cast at hmul
    linarith
  have hv_odd_med : ∀ p ∈ QN.primeFactors, N < p →
      (QN.factorization p : ℝ) * Real.log (p : ℝ) ≤ 4 * Real.log (p : ℝ) := by
    intro p hp_mem hp_gt_N
    obtain ⟨hp_prime, _, _, hunr_p⟩ := hpf_props p hp_mem
    have hp2 : 2 < p := by omega
    obtain ⟨hndvd_Δ, hndvd_D⟩ := hunr_p hp2
    have hfac_eq := factorization_prod_eq_sum_hits (M := M_ub) hp_prime G hG_pos hG_le
    let J := Nat.log p M_ub
    have hJ_le2 : J ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ J := by omega
      have hM_ne : M_ub ≠ 0 := by dsimp [M_ub]; positivity
      have hpow_le : p ^ 3 ≤ M_ub :=
        le_trans (Nat.pow_le_pow_right hp_prime.pos h3) (Nat.pow_log_le_self p hM_ne)
      have hN3_lt : N ^ 3 < p ^ 3 := Nat.pow_lt_pow_left hp_gt_N (by omega)
      omega
    have hv_nat : QN.factorization p ≤ 4 := by
      dsimp only [QN]
      rw [hfac_eq]
      calc ∑ j ∈ Finset.Icc 1 J, ((Finset.Icc K0 N).filter (fun k => p ^ j ∣ G k)).card
          ≤ ∑ j ∈ Finset.Icc 1 J, (2 * (N / p ^ j) + 2) := by
            apply Finset.sum_le_sum
            intro j hj
            exact card_hits_mod_pow_le hp_prime hp2 (Finset.mem_Icc.mp hj).1
              hndvd_Δ hndvd_D G hG_eq
        _ = ∑ _j ∈ Finset.Icc 1 J, 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hN_lt_pj : N < p ^ j :=
              lt_of_lt_of_le hp_gt_N (Nat.le_self_pow (by omega) p)
            simp [Nat.div_eq_zero_iff.mpr (Or.inr hN_lt_pj)]
        _ ≤ 4 := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            omega
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv_nat) hlogp_nn
  -- Step D: Assemble the global upper bound on Real.log QN
  let S_small := QN.primeFactors.filter (fun p => 2 < p ∧ p ≤ N)
  let S_med := QN.primeFactors.filter (fun p => N < p)
  have hlog_QN_split :
      Real.log (QN : ℝ) ≤
        (N : ℝ) * Real.log 2 +
          (∑ p ∈ S_small, (QN.factorization p : ℝ) * Real.log (p : ℝ)) +
          (∑ p ∈ S_med, (QN.factorization p : ℝ) * Real.log (p : ℝ)) := by
    rw [log_nat_eq_sum_primeFactors QN hQN_ne]
    have hpart_pf : QN.primeFactors ⊆ insert 2 (S_small ∪ S_med) := by
      intro p hp_mem
      have hp_prime := (hpf_props p hp_mem).1
      have hp2_le := hp_prime.two_le
      by_cases hp2 : p = 2
      · simp [hp2]
      · by_cases hpN : p ≤ N
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hp_mem, by omega, hpN⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp_mem, by omega⟩))
    have hterm_nn : ∀ p : ℕ, p ∉ QN.primeFactors →
        0 ≤ (QN.factorization p : ℝ) * Real.log (p : ℝ) := by
      intro p _
      by_cases hp0 : p = 0
      · subst hp0; simp
      · have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
        positivity
    have hle_ins := Finset.sum_le_sum_of_subset_of_nonneg hpart_pf (fun p _ hp => hterm_nn p hp)
    have h2_not_in : 2 ∉ S_small ∪ S_med := by
      simp only [Finset.mem_union, Finset.mem_filter, S_small, S_med]
      omega
    have hdisj : Disjoint S_small S_med := by
      refine Finset.disjoint_left.mpr (fun p h1 h2 => ?_)
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    rw [Finset.sum_insert h2_not_in, Finset.sum_union hdisj] at hle_ins
    push_cast at hle_ins
    linarith [hv2_le]
  -- Bound S_med sum via Chebyshev.theta (L * N)
  have hS_med_le :
      (∑ p ∈ S_med, (QN.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        4 * (L : ℝ) * Real.log 4 * (N : ℝ) := by
    have hsub : S_med ⊆ Nat.primesLE (L * N) := by
      intro p hp_mem
      have hpf := (Finset.mem_filter.mp hp_mem).1
      obtain ⟨hp_prime, hp_le, _, _⟩ := hpf_props p hpf
      exact Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩
    calc ∑ p ∈ S_med, (QN.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ S_med, 4 * Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp_mem
          have hpf := (Finset.mem_filter.mp hp_mem).1
          have hgt := (Finset.mem_filter.mp hp_mem).2
          exact hv_odd_med p hpf hgt
      _ = 4 * ∑ p ∈ S_med, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ∑ p ∈ Nat.primesLE (L * N), Real.log (p : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)
          have hp_pr := (Nat.mem_primesLE.mp hp).2
          exact Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
      _ = 4 * Chebyshev.theta ((L * N : ℕ) : ℝ) := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
      _ ≤ 4 * (Real.log 4 * ((L * N : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ = 4 * (L : ℝ) * Real.log 4 * (N : ℝ) := by push_cast; ring
  -- Bound S_small sum via 2 * log(N!) - 2 * sum_{q in B} v_q(N!) log q + 6 * pi(N) * log N
  have hS_small_le :
      (∑ p ∈ S_small, (QN.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        2 * Real.log ((N.factorial : ℕ) : ℝ) -
          2 * (N : ℝ) * (∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ)) +
          2 * (∑ q ∈ B, Real.log (q : ℝ)) +
          12 * Real.log 4 * (N : ℝ) + (N : ℝ) := by
    have hS_sub_diff : S_small ⊆ N.factorial.primeFactors \ B := by
      intro p hp_mem
      rcases Finset.mem_filter.mp hp_mem with ⟨hpf, _, hpN⟩
      obtain ⟨hp_prime, _, hp_not_B, _⟩ := hpf_props p hpf
      refine Finset.mem_sdiff.mpr ⟨?_, hp_not_B⟩
      exact hp_prime.mem_primeFactors (Nat.dvd_factorial hp_prime.pos hpN)
        (ne_of_gt (Nat.factorial_pos N))
    have hB_sub_fac : B ⊆ N.factorial.primeFactors := by
      intro q hq
      have hq_prime := (hB_prop q hq).1
      have hqN : q ≤ N := le_of_lt (hN_gt_B q hq)
      exact hq_prime.mem_primeFactors (Nat.dvd_factorial hq_prime.pos hqN)
        (ne_of_gt (Nat.factorial_pos N))
    have hS_sub_pr : S_small ⊆ Nat.primesLE N := by
      intro p hp_mem
      rcases Finset.mem_filter.mp hp_mem with ⟨hpf, _, hpN⟩
      exact Nat.mem_primesLE.mpr ⟨hpN, (hpf_props p hpf).1⟩
    have hcard_S : (S_small.card : ℝ) ≤ (N.primeCounting : ℝ) := by
      have hnat : S_small.card ≤ N.primeCounting := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        exact Finset.card_le_card hS_sub_pr
      exact_mod_cast hnat
    have h6pi_le : 6 * (S_small.card : ℝ) * Real.log (N : ℝ) ≤
        12 * Real.log 4 * (N : ℝ) + (N : ℝ) := by
      have hN1_lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_lt
      have hpi := Chebyshev.pi_le_log4_mul_div hN1_lt
      rw [Nat.floor_natCast] at hpi
      have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 :=
        Real.log_sqrt (Nat.cast_nonneg N)
      rw [hlog_sqrt] at hpi
      have h1 : 6 * (S_small.card : ℝ) * Real.log (N : ℝ) ≤
          6 * (N.primeCounting : ℝ) * Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_S (by norm_num : (0:ℝ) ≤ 6))
          (le_of_lt hlogN_pos)
        exact this
      have h2 : 6 * (N.primeCounting : ℝ) * Real.log (N : ℝ) ≤
          6 * (Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) + Real.sqrt (N : ℝ)) *
            Real.log (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpi (by norm_num : (0 : ℝ) ≤ 6)
        exact mul_le_mul_of_nonneg_right this (le_of_lt hlogN_pos)
      have h3 :
          6 * (Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) + Real.sqrt (N : ℝ)) *
            Real.log (N : ℝ) =
          12 * Real.log 4 * (N : ℝ) + 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlogN_pos
        field_simp [hne]
        ring
      linarith [six_sqrt_mul_log_le_self hN_331776]
    have hfac_sum :
        (∑ p ∈ S_small, 2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)) ≤
          2 * Real.log ((N.factorial : ℕ) : ℝ) -
            2 * ∑ q ∈ B, (N.factorial.factorization q : ℝ) * Real.log (q : ℝ) := by
      have hterm_nn : ∀ p ∈ N.factorial.primeFactors \ B, p ∉ S_small →
          0 ≤ 2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
        intro p hp _
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
        have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
        positivity
      have hle_sdiff := Finset.sum_le_sum_of_subset_of_nonneg hS_sub_diff hterm_nn
      have hsplit_B := Finset.sum_sdiff hB_sub_fac
        (f := fun p => 2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ))
      have htot_eq :
          (∑ p ∈ N.factorial.primeFactors,
            2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)) =
          2 * Real.log ((N.factorial : ℕ) : ℝ) := by
        rw [log_nat_eq_sum_primeFactors N.factorial (ne_of_gt (Nat.factorial_pos N)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => by ring)
      have hmul_B :
          (∑ q ∈ B, 2 * (N.factorial.factorization q : ℝ) * Real.log (q : ℝ)) =
            2 * ∑ q ∈ B, (N.factorial.factorization q : ℝ) * Real.log (q : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    have hB_fac_lb :
        (N : ℝ) * (∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ)) - (∑ q ∈ B, Real.log (q : ℝ)) ≤
          ∑ q ∈ B, (N.factorial.factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro q hq
      have hq_prime := (hB_prop q hq).1
      have hqN : q ≤ N := le_of_lt (hN_gt_B q hq)
      have : Fact q.Prime := ⟨hq_prime⟩
      have h1_mem : 1 ∈ Finset.Ico 1 (Nat.log q N + 1) := by
        simp only [Finset.mem_Ico]
        have : 1 ≤ Nat.log q N := Nat.le_log_of_pow_le hq_prime.one_lt (by simpa using hqN)
        omega
      have hv_ge_div : N / q ≤ N.factorial.factorization q := by
        rw [Nat.factorization_def N.factorial hq_prime,
          padicValNat_factorial (Nat.lt_succ_self (Nat.log q N))]
        have h1 : N / q ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (Nat.log q N + 1), N / q ^ i :=
          Finset.single_le_sum (f := fun i => N / q ^ i) (fun _ _ => Nat.zero_le _) h1_mem
        simpa using h1
      have hdiv_real : (N : ℝ) / (q : ℝ) - 1 ≤ ((N / q : ℕ) : ℝ) := by
        have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
        rw [sub_le_iff_le_add, div_le_iff₀ hq_pos_r]
        have hnat : N < (N / q + 1) * q := by
          have hrem : N % q < q := Nat.mod_lt N hq_prime.pos
          have hdm := Nat.div_add_mod N q
          nlinarith
        have hr : (N : ℝ) ≤ (((N / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
          exact_mod_cast le_of_lt hnat
        exact hr
      have hge_r : (N : ℝ) / (q : ℝ) - 1 ≤ (N.factorial.factorization q : ℝ) :=
        le_trans hdiv_real (Nat.cast_le.mpr hv_ge_div)
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hq_prime.one_le)
      calc (N : ℝ) * (Real.log (q : ℝ) / (q : ℝ)) - Real.log (q : ℝ)
          = ((N : ℝ) / (q : ℝ) - 1) * Real.log (q : ℝ) := by ring
        _ ≤ (N.factorial.factorization q : ℝ) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_right hge_r hlogq_nn
    calc ∑ p ∈ S_small, (QN.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ S_small,
            (2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) +
              6 * Real.log (N : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp_mem
          rcases Finset.mem_filter.mp hp_mem with ⟨hpf, hp2, hpN⟩
          exact hv_odd_small p hpf hp2 hpN
      _ = (∑ p ∈ S_small, 2 * (N.factorial.factorization p : ℝ) * Real.log (p : ℝ)) +
            6 * (S_small.card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 2 * Real.log ((N.factorial : ℕ) : ℝ) -
            2 * (N : ℝ) * (∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ)) +
            2 * (∑ q ∈ B, Real.log (q : ℝ)) +
            12 * Real.log 4 * (N : ℝ) + (N : ℝ) := by
          linarith
  -- Step E: Combine lower and upper bounds on Real.log QN for final contradiction
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTB_mul : 2 * (N : ℝ) * T ≤ 2 * (N : ℝ) * (∑ q ∈ B, Real.log (q : ℝ) / (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hB_sum (by positivity)
  have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hLlog4_nn : 0 ≤ (L : ℝ) * Real.log 4 * (N : ℝ) := by positivity
  dsimp only [T, C_const] at hTB_mul hC_lt_N
  linarith [hlog_QN_lb, hlog_QN_split, hS_small_le, hS_med_le, hTB_mul, hC_lt_N,
    mul_nonneg hlog2_nn (le_of_lt hN_pos_r), mul_nonneg hlog4_nn (le_of_lt hN_pos_r),
    hLlog4_nn]

end Wave92Nagel

theorem OMA.solution : OMA.R_mo_462681_R1.H1 :=
  Wave92Nagel.nagel_quadratic_small_roots
    Wave92Nagel.oddPart_spec
    Wave92Nagel.exists_large_nonsplit_prime_sum
