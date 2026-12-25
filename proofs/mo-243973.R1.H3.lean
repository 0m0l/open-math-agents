import OMAReductions.R_mo_243973_R1

-- Step mo-243973.R1.H3: hypothesis H3 of reduction mo-243973.R1
-- Credit: @mauricerobert2004-sys

namespace OMA.P_mo_243973_R1_H3

open OMA.S_mo_243973

/-- A subring `V` of a field `K` with a uniformizer `ϖ`: every nonzero element of `K`
    factors as `ϖ ^ k * u` with `k : ℤ` and `u` a unit of `V`. -/
private structure HasUniformizer {K : Type*} [Field K] (V : Subring K) (ϖ : K) : Prop where
  mem : ϖ ∈ V
  ne_zero : ϖ ≠ 0
  inv_not_mem : ϖ⁻¹ ∉ V
  decomp : ∀ x : K, x ≠ 0 → ∃ (k : ℤ) (u : K), u ≠ 0 ∧ u ∈ V ∧ u⁻¹ ∈ V ∧ x = ϖ ^ k * u

private lemma pow_mem_of_nonneg {K : Type*} [Field K] {V : Subring K} {ϖ : K}
    (h : HasUniformizer V ϖ) {k : ℤ} (hk : 0 ≤ k) : ϖ ^ k ∈ V := by
  lift k to ℕ using hk
  rw [zpow_natCast]
  exact V.pow_mem h.mem k

private lemma mem_iff_nonneg {K : Type*} [Field K] {V : Subring K} {ϖ : K}
    (h : HasUniformizer V ϖ) {k : ℤ} {u : K} (hu0 : u ≠ 0) (hu : u ∈ V) (hui : u⁻¹ ∈ V) :
    ϖ ^ k * u ∈ V ↔ 0 ≤ k := by
  constructor
  · intro hmem
    by_contra hk
    push Not at hk
    have hpk : ϖ ^ k ∈ V := by
      have heq : ϖ ^ k = (ϖ ^ k * u) * u⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hu0, mul_one]
      rw [heq]
      exact V.mul_mem hmem hui
    have h1 : 0 ≤ -k - 1 := by omega
    have hpm : ϖ ^ (-k - 1) ∈ V := pow_mem_of_nonneg h h1
    have hinv : ϖ⁻¹ ∈ V := by
      have heq : ϖ⁻¹ = ϖ ^ k * ϖ ^ (-k - 1) := by
        rw [← zpow_add₀ h.ne_zero]
        have : k + (-k - 1) = -1 := by ring
        rw [this, zpow_neg_one]
      rw [heq]
      exact V.mul_mem hpk hpm
    exact h.inv_not_mem hinv
  · intro hk
    exact V.mul_mem (pow_mem_of_nonneg h hk) hu

private lemma isValSubring_of_uniformizer {K : Type*} [Field K] {V : Subring K} {ϖ : K}
    (h : HasUniformizer V ϖ) : IsValSubring V := by
  intro x
  by_cases hx : x = 0
  · exact Or.inl (hx.symm ▸ V.zero_mem)
  · obtain ⟨k, u, _, hu, hui, rfl⟩ := h.decomp x hx
    rcases le_or_gt 0 k with hk | hk
    · exact Or.inl (V.mul_mem (pow_mem_of_nonneg h hk) hu)
    · right
      have hnk : 0 ≤ -k := by omega
      have heq : (ϖ ^ k * u)⁻¹ = ϖ ^ (-k) * u⁻¹ := by
        rw [mul_inv, zpow_neg, mul_comm]
      rw [heq]
      exact V.mul_mem (pow_mem_of_nonneg h hnk) hui

private lemma uniformizer_not_isUnit {K : Type*} [Field K] {V : Subring K} {ϖ : K}
    (h : HasUniformizer V ϖ) : ¬ IsUnit (⟨ϖ, h.mem⟩ : V) := by
  intro hu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have hmul : ϖ * (y : K) = 1 := congrArg (fun z : V => (z : K)) hy
  have hinv : ϖ⁻¹ = (y : K) := inv_eq_of_mul_eq_one_right hmul
  exact h.inv_not_mem (hinv ▸ y.2)

private lemma not_isUnit_iff_dvd_uniformizer {K : Type*} [Field K] {V : Subring K} {ϖ : K}
    (h : HasUniformizer V ϖ) (x : V) :
    ¬ IsUnit x ↔ ∃ y : V, x = ⟨ϖ, h.mem⟩ * y := by
  constructor
  · intro hnu
    by_cases hx : (x : K) = 0
    · refine ⟨0, Subtype.ext ?_⟩
      simp [hx]
    · obtain ⟨k, u, hu0, hu, hui, hxu⟩ := h.decomp (x : K) hx
      have hk : 0 ≤ k := (mem_iff_nonneg h hu0 hu hui).mp (hxu ▸ x.2)
      by_cases hk0 : k = 0
      · exfalso
        apply hnu
        rw [hk0, zpow_zero, one_mul] at hxu
        exact isUnit_iff_exists_inv.mpr
          ⟨⟨u⁻¹, hui⟩, Subtype.ext (by change (x : K) * u⁻¹ = 1; rw [hxu, mul_inv_cancel₀ hu0])⟩
      · have hk1 : 0 ≤ k - 1 := by omega
        refine ⟨⟨ϖ ^ (k - 1) * u, V.mul_mem (pow_mem_of_nonneg h hk1) hu⟩, Subtype.ext ?_⟩
        change (x : K) = ϖ * (ϖ ^ (k - 1) * u)
        rw [hxu, ← mul_assoc]
        congr 1
        have heq : ϖ * ϖ ^ (k - 1) = ϖ ^ (1 + (k - 1)) := by
          rw [zpow_add₀ h.ne_zero, zpow_one]
        rw [heq]
        congr 1
        omega
  · rintro ⟨y, rfl⟩ hu
    exact uniformizer_not_isUnit h (isUnit_of_mul_isUnit_left hu)

private lemma hasDim1_of_uniformizer {K : Type*} [Field K] {V : Subring K} {ϖ : K}
    (h : HasUniformizer V ϖ) : HasDim1 V := by
  let w : V := ⟨ϖ, h.mem⟩
  let P₁ : Ideal V := Ideal.span {w}
  have hmemP₁ : ∀ x : V, x ∈ P₁ ↔ ¬ IsUnit x := by
    intro x
    rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right, not_isUnit_iff_dvd_uniformizer h]
  have hP₁_prime : P₁.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : V) ∈ P₁ := htop.symm ▸ Submodule.mem_top
      exact (hmemP₁ 1).mp h1 isUnit_one
    · intro a b hab
      by_contra hnot
      push Not at hnot
      have ha : IsUnit a := Classical.not_not.mp (mt (hmemP₁ a).mpr hnot.1)
      have hb : IsUnit b := Classical.not_not.mp (mt (hmemP₁ b).mpr hnot.2)
      exact (hmemP₁ (a * b)).mp hab (ha.mul hb)
  have hlt : (⊥ : Ideal V) < P₁ := by
    apply bot_lt_iff_ne_bot.mpr
    intro hbot
    have hw : w ∈ P₁ := Ideal.mem_span_singleton_self w
    rw [hbot, Ideal.mem_bot] at hw
    exact h.ne_zero (congrArg (fun z : V => (z : K)) hw)
  refine ⟨P₁, hP₁_prime, hlt, ?_⟩
  intro P hP
  by_cases hbot : P = ⊥
  · exact Or.inl hbot
  · right
    apply le_antisymm
    · intro x hx
      rw [hmemP₁]
      intro hu
      exact hP.ne_top (P.eq_top_of_isUnit_mem hx hu)
    · rw [Ideal.span_singleton_le_iff_mem]
      obtain ⟨x, hxP, hxbot⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hbot)
      have hx0 : (x : K) ≠ 0 := fun e => hxbot (Ideal.mem_bot.mpr (Subtype.ext e))
      obtain ⟨k, u, hu0, hu, hui, hxu⟩ := h.decomp (x : K) hx0
      have hk : 0 ≤ k := (mem_iff_nonneg h hu0 hu hui).mp (hxu ▸ x.2)
      lift k to ℕ using hk
      have hwk : w ^ k = x * ⟨u⁻¹, hui⟩ := by
        apply Subtype.ext
        change ϖ ^ k = (x : K) * u⁻¹
        rw [hxu, zpow_natCast, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
      have hwkP : w ^ k ∈ P := hwk ▸ P.mul_mem_right ⟨u⁻¹, hui⟩ hxP
      exact hP.mem_of_pow_mem k hwkP

private lemma isResidueMap_of_uniformizer {K F : Type*} [Field K] [Field F]
    {V : Subring K} {ϖ : K} (h : HasUniformizer V ϖ) (π : V →+* F)
    (hsurj : Function.Surjective π) (hϖ0 : π ⟨ϖ, h.mem⟩ = 0) :
    IsResidueMap V π := by
  refine ⟨hsurj, fun x => ⟨?_, ?_⟩⟩
  · intro hx hu
    exact (hu.map π).ne_zero hx
  · intro hnu
    obtain ⟨y, rfl⟩ := (not_isUnit_iff_dvd_uniformizer h x).mp hnu
    rw [map_mul, hϖ0, zero_mul]

/-- Extract the exact power of a prime `p` dividing a nonzero natural number `n`. -/
private lemma nat_factor_prime (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ (k m : ℕ), ¬ p ∣ m ∧ n = p ^ k * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hdiv : p ∣ n
    · obtain ⟨n', rfl⟩ := hdiv
      have hn'0 : n' ≠ 0 := right_ne_zero_of_mul hn
      have hlt : n' < p * n' := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn'0) hp.one_lt
      obtain ⟨k, m, hm, rfl⟩ := ih n' hlt hn'0
      refine ⟨k + 1, m, hm, ?_⟩
      rw [pow_succ']
      ring
    · exact ⟨0, n, hdiv, by simp⟩

/-- If `q = a / b` in `ℚ` with `b ≠ 0`, then `q.den ∣ b`. -/
private lemma rat_den_dvd_of_eq_div {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (hq : q = (a : ℚ) / (b : ℚ)) : q.den ∣ b := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) :=
    (Rat.num_div_den q).trans hq
  have h2 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hdQ hbQ).mp h1
  have h3 : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    exact_mod_cast h2
  have h4 : (q.den : ℤ) ∣ q.num * (b : ℤ) := ⟨a, by linarith⟩
  have h5 : q.den ∣ q.num.natAbs * b := by
    have := Int.natAbs_dvd_natAbs.mpr h4
    simpa [Int.natAbs_mul] using this
  exact q.reduced.symm.dvd_of_dvd_mul_left h5

/-- Base DVR on `ℚ`: `padicSubring p` has uniformizer `p` and explicit residue map to `ZMod p`. -/
private lemma padic_dvr (p : ℕ) [Fact p.Prime] :
    HasUniformizer (padicSubring p) (p : ℚ) ∧
    ∃ π₀ : padicSubring p →+* ZMod p,
      IsResidueMap (padicSubring p) π₀ ∧
      ∀ (q : ℚ) (hq : q ∈ padicSubring p),
        π₀ ⟨q, hq⟩ = (q.num : ZMod p) / (q.den : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hU : HasUniformizer (padicSubring p) (p : ℚ) := by
    refine ⟨?_, hp0, ?_, ?_⟩
    · change ¬ p ∣ ((p : ℚ)).den
      rw [Rat.den_natCast]
      exact hp.not_dvd_one
    · intro hmem
      set q : ℚ := (p : ℚ)⁻¹
      have hmul : (p : ℚ) * q = 1 := mul_inv_cancel₀ hp0
      have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h1 : (p : ℚ) * (q.num : ℚ) = (q.den : ℚ) := by
        have := congrArg (· * (q.den : ℚ)) hmul
        simpa [mul_assoc, Rat.num_div_den, div_mul_cancel₀ _ hdQ] using this
      have h2 : (p : ℤ) * q.num = (q.den : ℤ) := by exact_mod_cast h1
      have h3 : p ∣ q.den := by
        have := Int.natAbs_dvd_natAbs.mpr (⟨q.num, h2.symm⟩ : (p : ℤ) ∣ (q.den : ℤ))
        simpa using this
      exact hmem h3
    · intro q hq0
      have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq0)
      obtain ⟨a, m, hm, hnum_eq⟩ := nat_factor_prime p hp q.num.natAbs hnum0
      obtain ⟨b, n, hn, hden_eq⟩ := nat_factor_prime p hp q.den q.den_nz
      have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
      have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
      let s : ℤ := if 0 ≤ q.num then (m : ℤ) else -(m : ℤ)
      have hs_abs : s.natAbs = m := by
        by_cases h : 0 ≤ q.num <;> simp [s, h]
      have hs0 : s ≠ 0 := fun h => hm0 (by rw [← hs_abs, h]; rfl)
      have hqnum : (q.num : ℚ) = (p : ℚ) ^ a * (s : ℚ) := by
        have hnat : (q.num.natAbs : ℚ) = (p : ℚ) ^ a * (m : ℚ) := by exact_mod_cast hnum_eq
        by_cases h : 0 ≤ q.num
        · have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg h
          have h2 : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
            simpa using (congrArg (Int.cast (R := ℚ)) h1).symm
          simp [s, h, h2, hnat]
        · push Not at h
          have h1 : (q.num.natAbs : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos (le_of_lt h)
          have h2 : (q.num : ℚ) = -(q.num.natAbs : ℚ) := by
            have h3 : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
              simpa using congrArg (Int.cast (R := ℚ)) h1
            linarith
          simp [s, not_le.mpr h, h2, hnat, mul_neg]
      have hqden : (q.den : ℚ) = (p : ℚ) ^ b * (n : ℚ) := by exact_mod_cast hden_eq
      let u : ℚ := (s : ℚ) / (n : ℚ)
      have hu0 : u ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hs0) (Nat.cast_ne_zero.mpr hn0)
      have hu : u ∈ padicSubring p := by
        intro hdiv
        exact hn (dvd_trans hdiv (rat_den_dvd_of_eq_div hn0 rfl))
      have hui : u⁻¹ ∈ padicSubring p := by
        intro hdiv
        by_cases hsign : 0 ≤ q.num
        · have hinv_eq : u⁻¹ = ((n : ℤ) : ℚ) / (m : ℚ) := by
            simp [u, s, hsign, inv_div]
          exact hm (dvd_trans hdiv (rat_den_dvd_of_eq_div hm0 hinv_eq))
        · have hinv_eq : u⁻¹ = ((-(n : ℤ)) : ℚ) / (m : ℚ) := by
            simp [u, s, hsign, inv_div, neg_div]
          exact hm (dvd_trans hdiv (rat_den_dvd_of_eq_div hm0 hinv_eq))
      refine ⟨(a : ℤ) - (b : ℤ), u, hu0, hu, hui, ?_⟩
      rw [← Rat.num_div_den q, hqnum, hqden, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
      change (p : ℚ) ^ a * (s : ℚ) / ((p : ℚ) ^ b * (n : ℚ)) =
        (p : ℚ) ^ a / (p : ℚ) ^ b * ((s : ℚ) / (n : ℚ))
      ring
  have hcast_ne : ∀ (b : ℕ), ¬ p ∣ b → (b : ZMod p) ≠ 0 := by
    intro b hb h0
    exact hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hformula : ∀ (q : ℚ) (hq : q ∈ padicSubring p) (a : ℤ) (b : ℕ) (hb : ¬ p ∣ b),
      q = (a : ℚ) / (b : ℚ) →
      (q.num : ZMod p) / (q.den : ZMod p) = (a : ZMod p) / (b : ZMod p) := by
    intro q hq a b hb heq
    have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
    have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) :=
      (Rat.num_div_den q).trans heq
    have h2 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hdQ hbQ).mp h1
    have h3 : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast h2
    have h4 : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) h3
      simpa using this
    exact (div_eq_div_iff (hcast_ne q.den hq) (hcast_ne b hb)).mpr h4
  let π₀ : padicSubring p →+* ZMod p := {
    toFun := fun q => (q.1.num : ZMod p) / (q.1.den : ZMod p)
    map_one' := by simp
    map_zero' := by simp
    map_mul' := by
      intro x y
      have hxy : ¬ p ∣ x.1.den * y.1.den := fun h =>
        (hp.dvd_mul.mp h).elim x.2 y.2
      have heq : (x * y : padicSubring p).1 =
          ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
        calc (x * y : padicSubring p).1
            = x.1 * y.1 := rfl
          _ = ((x.1.num : ℚ) / (x.1.den : ℚ)) * ((y.1.num : ℚ) / (y.1.den : ℚ)) := by
              rw [Rat.num_div_den x.1, Rat.num_div_den y.1]
          _ = ((x.1.num * y.1.num : ℤ) : ℚ) / ((x.1.den * y.1.den : ℕ) : ℚ) := by
              push_cast; ring
      rw [hformula (x * y).1 (x * y).2 _ _ hxy heq]
      push_cast
      ring
    map_add' := by
      intro x y
      have hxy : ¬ p ∣ x.1.den * y.1.den := fun h =>
        (hp.dvd_mul.mp h).elim x.2 y.2
      have hxQ : (x.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.1.den_nz
      have hyQ : (y.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.1.den_nz
      have heq : (x + y : padicSubring p).1 =
          ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
            ((x.1.den * y.1.den : ℕ) : ℚ) := by
        calc (x + y : padicSubring p).1
            = x.1 + y.1 := rfl
          _ = ((x.1.num : ℚ) / (x.1.den : ℚ)) + ((y.1.num : ℚ) / (y.1.den : ℚ)) := by
              rw [Rat.num_div_den x.1, Rat.num_div_den y.1]
          _ = ((x.1.num * (y.1.den : ℤ) + y.1.num * (x.1.den : ℤ) : ℤ) : ℚ) /
                ((x.1.den * y.1.den : ℕ) : ℚ) := by
              rw [div_add_div _ _ hxQ hyQ]; push_cast; ring
      rw [hformula (x + y).1 (x + y).2 _ _ hxy heq]
      have hxZ : (x.1.den : ZMod p) ≠ 0 := hcast_ne x.1.den x.2
      have hyZ : (y.1.den : ZMod p) ≠ 0 := hcast_ne y.1.den y.2
      rw [div_add_div _ _ hxZ hyZ]
      push_cast
      ring
  }
  have hsurj : Function.Surjective π₀ := by
    intro z
    have hmem : (z.val : ℚ) ∈ padicSubring p := by
      change ¬ p ∣ ((z.val : ℚ)).den
      rw [Rat.den_natCast]
      exact hp.not_dvd_one
    refine ⟨⟨(z.val : ℚ), hmem⟩, ?_⟩
    change (((z.val : ℚ).num : ZMod p) / ((z.val : ℚ).den : ZMod p)) = z
    rw [Rat.num_natCast, Rat.den_natCast]
    simp
  have hp_ker : π₀ ⟨(p : ℚ), hU.mem⟩ = 0 := by
    change (((p : ℚ).num : ZMod p) / ((p : ℚ).den : ZMod p)) = 0
    rw [Rat.num_natCast, Rat.den_natCast]
    simp
  exact ⟨hU, π₀, isResidueMap_of_uniformizer hU π₀ hsurj hp_ker, fun _ _ => rfl⟩

/-- One-variable Gauss DVR lift from `(K, V, ϖ, π : V →+* F)` to `RatFunc K`
    with residue field `RatFunc F`. -/
private lemma gauss_dvr_lift {K F : Type*} [Field K] [Field F]
    (V : Subring K) (ϖ : K) (π : V →+* F)
    (hU : HasUniformizer V ϖ) (hπ : IsResidueMap V π) :
    ∃ (V' : Subring (RatFunc K)),
      HasUniformizer V' (algebraMap K (RatFunc K) ϖ) ∧
      V'.comap (algebraMap K (RatFunc K)) = V ∧
      ∃ (π' : V' →+* RatFunc F),
        IsResidueMap V' π' ∧
        ∀ (c : K) (hc : c ∈ V) (hc' : algebraMap K (RatFunc K) c ∈ V'),
          π' ⟨algebraMap K (RatFunc K) c, hc'⟩ = algebraMap F (RatFunc F) (π ⟨c, hc⟩) := by
  classical
  let ι : Polynomial V →+* Polynomial K := Polynomial.mapRingHom V.subtype
  let ρ : Polynomial V →+* Polynomial F := Polynomial.mapRingHom π
  let A : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
  let B : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hι_inj : Function.Injective ι := Polynomial.map_injective V.subtype Subtype.val_injective
  have hA_inj : Function.Injective A := IsFractionRing.injective (Polynomial K) (RatFunc K)
  have hB_inj : Function.Injective B := IsFractionRing.injective (Polynomial F) (RatFunc F)
  have hρ_surj : Function.Surjective ρ := Polynomial.map_surjective π hπ.1
  have hA_ne : ∀ {Q : Polynomial V}, ρ Q ≠ 0 → A (ι Q) ≠ 0 := by
    intro Q hQ h0
    have h1 : ι Q = 0 := hA_inj (h0.trans (map_zero A).symm)
    have h2 : Q = 0 := hι_inj (h1.trans (map_zero ι).symm)
    exact hQ (h2.symm ▸ map_zero ρ)
  have hB_ne : ∀ {Q : Polynomial V}, ρ Q ≠ 0 → B (ρ Q) ≠ 0 := by
    intro Q hQ h0
    exact hQ (hB_inj (h0.trans (map_zero B).symm))
  let V' : Subring (RatFunc K) := {
    carrier := {x : RatFunc K | ∃ (P Q : Polynomial V), ρ Q ≠ 0 ∧ x = A (ι P) / A (ι Q)}
    mul_mem' := by
      rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
      refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
      · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      · rw [map_mul, map_mul, map_mul, map_mul, div_mul_div_comm]
    one_mem' := ⟨1, 1, by simp [ρ], by simp [ι, A]⟩
    add_mem' := by
      rintro a b ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
      refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, ?_⟩
      · rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      · rw [div_add_div _ _ (hA_ne hQ₁) (hA_ne hQ₂)]
        simp only [map_add, map_mul]
        ring
    zero_mem' := ⟨0, 1, by simp [ρ], by simp [ι, A]⟩
    neg_mem' := by
      rintro a ⟨P, Q, hQ, rfl⟩
      refine ⟨-P, Q, hQ, ?_⟩
      rw [map_neg, map_neg, neg_div]
  }
  have hconst_eq : ∀ c : K, algebraMap K (RatFunc K) c = A (Polynomial.C c) := by
    intro c
    simpa only [Polynomial.C_eq_algebraMap, map_one, div_one, A] using
      (RatFunc.algebraMap_apply (K := K) c)
  have hconstF_eq : ∀ c : F, algebraMap F (RatFunc F) c = B (Polynomial.C c) := by
    intro c
    simpa only [Polynomial.C_eq_algebraMap, map_one, div_one, B] using
      (RatFunc.algebraMap_apply (K := F) c)
  have hconst_mem : ∀ (c : K), c ∈ V → algebraMap K (RatFunc K) c ∈ V' := by
    intro c hc
    refine ⟨Polynomial.C ⟨c, hc⟩, 1, by simp [ρ], ?_⟩
    rw [hconst_eq c]
    simp [ι, A]
  -- Gauss factorization of any nonzero polynomial over K
  have poly_factor : ∀ (f : Polynomial K), f ≠ 0 →
      ∃ (k : ℤ) (P : Polynomial V), ρ P ≠ 0 ∧ f = Polynomial.C (ϖ ^ k) * ι P := by
    intro f hf
    have hsupp : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
    let exp_fn : ℕ → ℤ := fun i =>
      if hi : f.coeff i ≠ 0 then (hU.decomp (f.coeff i) hi).choose else 0
    have hexp_spec : ∀ i (hi : f.coeff i ≠ 0),
        ∃ u : K, u ≠ 0 ∧ u ∈ V ∧ u⁻¹ ∈ V ∧ f.coeff i = ϖ ^ (exp_fn i) * u := by
      intro i hi
      simpa [exp_fn, hi] using (hU.decomp (f.coeff i) hi).choose_spec
    let S : Finset ℤ := f.support.image exp_fn
    have hS : S.Nonempty := hsupp.image exp_fn
    let k : ℤ := S.min' hS
    have hk_le : ∀ i ∈ f.support, k ≤ exp_fn i := by
      intro i hi
      exact Finset.min'_le S (exp_fn i) (Finset.mem_image_of_mem exp_fn hi)
    have hk_mem : k ∈ S := Finset.min'_mem S hS
    obtain ⟨i₀, hi₀_supp, hi₀_eq⟩ := Finset.mem_image.mp hk_mem
    have hcoeff_mem : ∀ i : ℕ, ϖ ^ (-k) * f.coeff i ∈ V := by
      intro i
      by_cases hi : f.coeff i = 0
      · rw [hi, mul_zero]; exact V.zero_mem
      · have hi_supp : i ∈ f.support := Polynomial.mem_support_iff.mpr hi
        obtain ⟨u, _, hu, _, hcu⟩ := hexp_spec i hi
        have hdiff : 0 ≤ exp_fn i - k := by linarith [hk_le i hi_supp]
        have heq : ϖ ^ (-k) * f.coeff i = ϖ ^ (exp_fn i - k) * u := by
          rw [hcu, ← mul_assoc, ← zpow_add₀ hU.ne_zero]
          congr 2
          ring
        rw [heq]
        exact V.mul_mem (pow_mem_of_nonneg hU hdiff) hu
    let P : Polynomial V :=
      ∑ i ∈ f.support, Polynomial.monomial i ⟨ϖ ^ (-k) * f.coeff i, hcoeff_mem i⟩
    have hP_coeff : ∀ j : ℕ, (P.coeff j : K) = ϖ ^ (-k) * f.coeff j := by
      intro j
      change ((∑ i ∈ f.support,
        Polynomial.monomial i (⟨ϖ ^ (-k) * f.coeff i, hcoeff_mem i⟩ : V)).coeff j : K) = _
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hj : j ∈ f.support
      · simp [hj]
      · have hj0 : f.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        simp [hj, hj0]
    have hιP : f = Polynomial.C (ϖ ^ k) * ι P := by
      ext j
      rw [Polynomial.coeff_C_mul]
      change f.coeff j = ϖ ^ k * (Polynomial.map V.subtype P).coeff j
      rw [Polynomial.coeff_map]
      change f.coeff j = ϖ ^ k * (P.coeff j : K)
      rw [hP_coeff j, ← mul_assoc, ← zpow_add₀ hU.ne_zero, add_neg_cancel, zpow_zero, one_mul]
    have hρP : ρ P ≠ 0 := by
      intro h0
      have hi₀_ne : f.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀_supp
      obtain ⟨u₀, hu₀0, hu₀, hu₀i, hcu₀⟩ := hexp_spec i₀ hi₀_ne
      have hval : (P.coeff i₀ : K) = u₀ := by
        rw [hP_coeff i₀, hcu₀, hi₀_eq, ← mul_assoc, ← zpow_add₀ hU.ne_zero,
          neg_add_cancel, zpow_zero, one_mul]
      have hunit : IsUnit (P.coeff i₀) := by
        exact isUnit_iff_exists_inv.mpr ⟨⟨u₀⁻¹, hu₀i⟩, Subtype.ext (by
          change (P.coeff i₀ : K) * u₀⁻¹ = 1
          rw [hval, mul_inv_cancel₀ hu₀0])⟩
      have hcoeff0 : (ρ P).coeff i₀ = 0 := by rw [h0]; simp
      have hπ0 : π (P.coeff i₀) = 0 := by
        simpa [ρ, Polynomial.coeff_map] using hcoeff0
      exact (hπ.2 (P.coeff i₀)).mp hπ0 hunit
    exact ⟨k, P, hρP, hιP⟩
  let ϖ' : RatFunc K := algebraMap K (RatFunc K) ϖ
  have hϖ'_ne : ϖ' ≠ 0 := (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hU.ne_zero
  have hU' : HasUniformizer V' ϖ' := by
    refine ⟨hconst_mem ϖ hU.mem, hϖ'_ne, ?_, ?_⟩
    · rintro ⟨P, Q, hQ, heq⟩
      have h1 : ϖ' * A (ι P) = A (ι Q) := by
        have h := (eq_div_iff (hA_ne hQ)).mp heq
        have h' := congrArg (ϖ' * ·) h
        rw [← mul_assoc, mul_inv_cancel₀ hϖ'_ne, one_mul] at h'
        exact h'.symm
      have h2 : A (ι (Polynomial.C ⟨ϖ, hU.mem⟩ * P)) = A (ι Q) := by
        rw [map_mul, map_mul, ← h1]
        congr 1
        change A (ι (Polynomial.C ⟨ϖ, hU.mem⟩)) = algebraMap K (RatFunc K) ϖ
        rw [hconst_eq ϖ]
        simp [ι]
      have h3 : Polynomial.C ⟨ϖ, hU.mem⟩ * P = Q := hι_inj (hA_inj h2)
      have h4 : ρ Q = 0 := by
        rw [← h3, map_mul]
        have hϖ_ker : π ⟨ϖ, hU.mem⟩ = 0 := (hπ.2 ⟨ϖ, hU.mem⟩).mpr (uniformizer_not_isUnit hU)
        have hC0 : ρ (Polynomial.C ⟨ϖ, hU.mem⟩) = 0 := by
          change Polynomial.map π (Polynomial.C ⟨ϖ, hU.mem⟩) = 0
          rw [Polynomial.map_C, hϖ_ker, map_zero]
        rw [hC0, zero_mul]
      exact hQ h4
    · intro x hx
      have hnum0 : x.num ≠ 0 := by
        intro h
        apply hx
        rw [← RatFunc.num_div_denom x, h, map_zero, zero_div]
      have hden0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
      obtain ⟨k₁, P, hP, hnum_eq⟩ := poly_factor x.num hnum0
      obtain ⟨k₂, Q, hQ, hden_eq⟩ := poly_factor x.denom hden0
      let u : RatFunc K := A (ι P) / A (ι Q)
      have hu0 : u ≠ 0 := div_ne_zero (hA_ne hP) (hA_ne hQ)
      have hu : u ∈ V' := ⟨P, Q, hQ, rfl⟩
      have hui : u⁻¹ ∈ V' := ⟨Q, P, hP, by simp [u]⟩
      refine ⟨k₁ - k₂, u, hu0, hu, hui, ?_⟩
      rw [← RatFunc.num_div_denom x, hnum_eq, hden_eq]
      change (A (Polynomial.C (ϖ ^ k₁) * ι P)) / (A (Polynomial.C (ϖ ^ k₂) * ι Q)) =
        ϖ' ^ (k₁ - k₂) * (A (ι P) / A (ι Q))
      rw [map_mul, map_mul, ← hconst_eq (ϖ ^ k₁), ← hconst_eq (ϖ ^ k₂),
        map_zpow₀, map_zpow₀, zpow_sub₀ hϖ'_ne]
      ring
  have hcomap : V'.comap (algebraMap K (RatFunc K)) = V := by
    ext c
    constructor
    · intro hc'
      by_contra hc
      have hc0 : c ≠ 0 := fun h => hc (h.symm ▸ V.zero_mem)
      obtain ⟨k, u, hu0, hu, hui, rfl⟩ := hU.decomp c hc0
      have hk_neg : ¬ 0 ≤ k := mt (mem_iff_nonneg hU hu0 hu hui).mpr hc
      have hcu : algebraMap K (RatFunc K) (ϖ ^ k * u) =
          ϖ' ^ k * algebraMap K (RatFunc K) u := by
        rw [map_mul, map_zpow₀]
      have hmem' : ϖ' ^ k * algebraMap K (RatFunc K) u ∈ V' := by
        rw [← hcu]
        exact hc'
      have hu'_ne : algebraMap K (RatFunc K) u ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hu0
      have hu'_inv : (algebraMap K (RatFunc K) u)⁻¹ ∈ V' := by
        rw [← map_inv₀]
        exact hconst_mem u⁻¹ hui
      exact hk_neg ((mem_iff_nonneg hU' hu'_ne (hconst_mem u hu) hu'_inv).mp hmem')
    · intro hc
      exact hconst_mem c hc
  -- Residue map π' : V' →+* RatFunc F
  let π'_fun : V' → RatFunc F := fun x =>
    let P := x.2.choose
    let Q := x.2.choose_spec.choose
    B (ρ P) / B (ρ Q)
  have hπ'_spec : ∀ (x : V') (P Q : Polynomial V) (hQ : ρ Q ≠ 0),
      (x : RatFunc K) = A (ι P) / A (ι Q) → π'_fun x = B (ρ P) / B (ρ Q) := by
    intro x P Q hQ hx
    let P₀ := x.2.choose
    let Q₀ := x.2.choose_spec.choose
    have hspec : ρ Q₀ ≠ 0 ∧ (x : RatFunc K) = A (ι P₀) / A (ι Q₀) :=
      x.2.choose_spec.choose_spec
    have heq : A (ι P₀) / A (ι Q₀) = A (ι P) / A (ι Q) := hspec.2.symm.trans hx
    have hcross : A (ι P₀) * A (ι Q) = A (ι P) * A (ι Q₀) :=
      (div_eq_div_iff (hA_ne hspec.1) (hA_ne hQ)).mp heq
    have hpoly : P₀ * Q = P * Q₀ := by
      apply hι_inj
      apply hA_inj
      simpa only [map_mul] using hcross
    have hF : B (ρ P₀) * B (ρ Q) = B (ρ P) * B (ρ Q₀) := by
      have := congrArg (fun t => B (ρ t)) hpoly
      simpa only [map_mul] using this
    exact (div_eq_div_iff (hB_ne hspec.1) (hB_ne hQ)).mpr hF
  let π' : V' →+* RatFunc F := {
    toFun := π'_fun
    map_one' := by
      rw [hπ'_spec 1 1 1 (by simp [ρ]) (by simp [ι, A])]
      simp [ρ, B]
    map_zero' := by
      rw [hπ'_spec 0 0 1 (by simp [ρ]) (by simp [ι, A])]
      simp [ρ, B]
    map_mul' := by
      intro x y
      obtain ⟨P₁, Q₁, hQ₁, hx⟩ := x.2
      obtain ⟨P₂, Q₂, hQ₂, hy⟩ := y.2
      have hQ₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      have hxy : ((x * y : V') : RatFunc K) = A (ι (P₁ * P₂)) / A (ι (Q₁ * Q₂)) := by
        change (x : RatFunc K) * (y : RatFunc K) = _
        rw [hx, hy, map_mul, map_mul, map_mul, map_mul, div_mul_div_comm]
      rw [hπ'_spec (x * y) (P₁ * P₂) (Q₁ * Q₂) hQ₁₂ hxy,
        hπ'_spec x P₁ Q₁ hQ₁ hx, hπ'_spec y P₂ Q₂ hQ₂ hy]
      simp only [map_mul, div_mul_div_comm]
    map_add' := by
      intro x y
      obtain ⟨P₁, Q₁, hQ₁, hx⟩ := x.2
      obtain ⟨P₂, Q₂, hQ₂, hy⟩ := y.2
      have hQ₁₂ : ρ (Q₁ * Q₂) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ₁ hQ₂
      have hxy : ((x + y : V') : RatFunc K) =
          A (ι (P₁ * Q₂ + P₂ * Q₁)) / A (ι (Q₁ * Q₂)) := by
        change (x : RatFunc K) + (y : RatFunc K) = _
        rw [hx, hy, div_add_div _ _ (hA_ne hQ₁) (hA_ne hQ₂)]
        simp only [map_add, map_mul]
        ring
      rw [hπ'_spec (x + y) (P₁ * Q₂ + P₂ * Q₁) (Q₁ * Q₂) hQ₁₂ hxy,
        hπ'_spec x P₁ Q₁ hQ₁ hx, hπ'_spec y P₂ Q₂ hQ₂ hy,
        div_add_div _ _ (hB_ne hQ₁) (hB_ne hQ₂)]
      simp only [map_add, map_mul]
      ring
  }
  have hconst_π' : ∀ (c : K) (hc : c ∈ V) (hc' : algebraMap K (RatFunc K) c ∈ V'),
      π' ⟨algebraMap K (RatFunc K) c, hc'⟩ = algebraMap F (RatFunc F) (π ⟨c, hc⟩) := by
    intro c hc hc'
    have heq : (⟨algebraMap K (RatFunc K) c, hc'⟩ : V').1 =
        A (ι (Polynomial.C ⟨c, hc⟩)) / A (ι 1) := by
      change algebraMap K (RatFunc K) c = _
      rw [hconst_eq c]
      simp [ι, A]
    rw [show π' ⟨algebraMap K (RatFunc K) c, hc'⟩ = π'_fun ⟨algebraMap K (RatFunc K) c, hc'⟩ from rfl,
      hπ'_spec ⟨algebraMap K (RatFunc K) c, hc'⟩ (Polynomial.C ⟨c, hc⟩) 1 (by simp [ρ]) heq,
      hconstF_eq]
    simp [ρ, B]
  have hsurj' : Function.Surjective π' := by
    intro y
    obtain ⟨P, hP⟩ := hρ_surj y.num
    obtain ⟨Q, hQ⟩ := hρ_surj y.denom
    have hQne : ρ Q ≠ 0 := hQ.symm ▸ RatFunc.denom_ne_zero y
    refine ⟨⟨A (ι P) / A (ι Q), P, Q, hQne, rfl⟩, ?_⟩
    rw [show π' ⟨A (ι P) / A (ι Q), P, Q, hQne, rfl⟩ =
      π'_fun ⟨A (ι P) / A (ι Q), P, Q, hQne, rfl⟩ from rfl,
      hπ'_spec ⟨A (ι P) / A (ι Q), P, Q, hQne, rfl⟩ P Q hQne rfl, hP, hQ]
    exact RatFunc.num_div_denom y
  have hϖ'_ker : π' ⟨ϖ', hU'.mem⟩ = 0 := by
    rw [hconst_π' ϖ hU.mem hU'.mem, (hπ.2 ⟨ϖ, hU.mem⟩).mpr (uniformizer_not_isUnit hU), map_zero]
  exact ⟨V', hU', hcomap, π', isResidueMap_of_uniformizer hU' π' hsurj' hϖ'_ker, hconst_π'⟩

end OMA.P_mo_243973_R1_H3

theorem OMA.solution : OMA.R_mo_243973_R1.H3 := by
  intro p _
  obtain ⟨hU₀, π₀, hπ₀, hπ₀_eq⟩ := OMA.P_mo_243973_R1_H3.padic_dvr p
  obtain ⟨V₁, hU₁, hcomap₁, π₁, hπ₁, hconst₁⟩ :=
    OMA.P_mo_243973_R1_H3.gauss_dvr_lift (OMA.S_mo_243973.padicSubring p) (p : ℚ) π₀ hU₀ hπ₀
  obtain ⟨V₂, hU₂, hcomap₂, π₂, hπ₂, hconst₂⟩ :=
    OMA.P_mo_243973_R1_H3.gauss_dvr_lift V₁ (algebraMap ℚ (RatFunc ℚ) (p : ℚ)) π₁ hU₁ hπ₁
  refine ⟨V₂, OMA.P_mo_243973_R1_H3.isValSubring_of_uniformizer hU₂,
    OMA.P_mo_243973_R1_H3.hasDim1_of_uniformizer hU₂, ?_, π₂, hπ₂, ?_⟩
  · change (V₂.comap (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)))).comap
      (algebraMap ℚ (RatFunc ℚ)) = OMA.S_mo_243973.padicSubring p
    rw [hcomap₂, hcomap₁]
  · intro q hq hv
    have hq₁ : algebraMap ℚ (RatFunc ℚ) q ∈ V₁ := by
      change q ∈ V₁.comap (algebraMap ℚ (RatFunc ℚ))
      rwa [hcomap₁]
    change π₂ ⟨algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ)) (algebraMap ℚ (RatFunc ℚ) q), hv⟩ = _
    rw [hconst₂ (algebraMap ℚ (RatFunc ℚ) q) hq₁ hv, hconst₁ q hq hq₁, hπ₀_eq q hq]
