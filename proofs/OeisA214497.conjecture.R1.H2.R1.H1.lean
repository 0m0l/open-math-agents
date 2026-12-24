import OMAReductions.R_OeisA214497_conjecture_R1_H2_R1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

-- Step OeisA214497.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA214497.conjecture.R1.H2.R1
-- Credit: @csjune (thanks @whyqqe note #1003199 for the 336315 * 2^1152 midpoint)

private def modPowFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, _, 0, acc => acc % m
  | fuel + 1, b, e, acc =>
      modPowFuel m fuel ((b * b) % m) (e / 2)
        (if e % 2 = 1 then (acc * b) % m else acc % m)

private def iterSqMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % m
  | n + 1, x => iterSqMod m n ((x * x) % m)

private def qmul (D m : ℕ) (p₁ p₂ : ℕ × ℕ) : ℕ × ℕ :=
  ((p₁.1 * p₂.1 + D * p₁.2 * p₂.2) % m, (p₁.1 * p₂.2 + p₁.2 * p₂.1) % m)

private def qpowFuel (D m : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => (acc.1 % m, acc.2 % m)
  | fuel + 1, _, 0, acc => (acc.1 % m, acc.2 % m)
  | fuel + 1, b, e, acc =>
      qpowFuel D m fuel (qmul D m b b) (e / 2)
        (if e % 2 = 1 then qmul D m acc b else (acc.1 % m, acc.2 % m))

private def qiterSq (D m : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, x => (x.1 % m, x.2 % m)
  | n + 1, x => qiterSq D m n (qmul D m x x)

private lemma zmod_nat_mod {q m : ℕ} (hqm : q ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod q) = (x : ZMod q) := by
  have h1 : x % m ≡ x [MOD m] := Nat.mod_modEq x m
  have h2 : x % m ≡ x [MOD q] := h1.of_dvd hqm
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h2

private lemma modPowFuel_zmod {q m : ℕ} (hqm : q ∣ m) :
    ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
      ((modPowFuel m fuel b e acc : ℕ) : ZMod q) = (acc : ZMod q) * (b : ZMod q) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [modPowFuel, zmod_nat_mod hqm]
  | succ fuel ih =>
    intro b e acc he
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp [modPowFuel, zmod_nat_mod hqm]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ'] at he
        omega
      have he_eq : modPowFuel m (fuel + 1) b e acc =
          modPowFuel m fuel ((b * b) % m) (e / 2)
            (if e % 2 = 1 then (acc * b) % m else acc % m) := by
        cases e with
        | zero => omega
        | succ e' => rfl
      rw [he_eq, ih _ _ _ hhalf, zmod_nat_mod hqm]
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · have he2 : e = 2 * (e / 2) := by omega
        simp only [h0, zero_ne_one, ↓reduceIte, zmod_nat_mod hqm]
        push_cast
        conv_rhs => rw [he2, mul_comm 2 (e / 2), pow_mul]
        ring
      · have he2 : e = 2 * (e / 2) + 1 := by omega
        simp only [h1, ↓reduceIte, zmod_nat_mod hqm]
        push_cast
        conv_rhs => rw [he2, pow_add, pow_one, mul_comm 2 (e / 2), pow_mul]
        ring

private lemma iterSqMod_zmod {q m : ℕ} (hqm : q ∣ m) :
    ∀ n x : ℕ, ((iterSqMod m n x : ℕ) : ZMod q) = (x : ZMod q) ^ (2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [iterSqMod, zmod_nat_mod hqm]
  | succ n ih =>
    intro x
    simp only [iterSqMod]
    rw [ih, zmod_nat_mod hqm]
    push_cast
    rw [← sq, ← pow_mul, Nat.pow_succ']

private lemma proth_prime (u B a : ℕ)
    (hu : 0 < u) (hB2 : 2 ≤ B) (huB : u ≤ 2 ^ B) (hu20 : u < 2 ^ 20)
    (hcert : iterSqMod (u * 2 ^ B + 1) (B - 1) (modPowFuel (u * 2 ^ B + 1) 20 a u 1) = u * 2 ^ B) :
    Nat.Prime (u * 2 ^ B + 1) := by
  set H := u * 2 ^ B + 1
  have hB1 : 1 ≤ B := by omega
  have h2B_pos : 0 < 2 ^ B := pow_pos (by decide) B
  have hH_gt1 : 1 < H := by
    have : 1 ≤ u * 2 ^ B := Nat.mul_pos hu h2B_pos
    omega
  by_contra hnot
  set q := H.minFac
  have hq : q.Prime := Nat.minFac_prime hH_gt1.ne'
  have hqdvd : q ∣ H := Nat.minFac_dvd H
  have hq2 : 2 < q := by
    refine hq.two_le.lt_of_ne' ?_
    intro hq2_eq
    have h2dvd : 2 ∣ H := hq2_eq ▸ hqdvd
    have h2pow : 2 ∣ 2 ^ B := dvd_pow_self 2 (by omega)
    have h2mul : 2 ∣ u * 2 ^ B := dvd_mul_of_dvd_right h2pow u
    have h2one : 2 ∣ 1 := (Nat.dvd_add_right h2mul).1 h2dvd
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hHq : (H : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff H q).2 hqdvd
  have huBq : ((u * 2 ^ B : ℕ) : ZMod q) = -1 := by
    have : ((u * 2 ^ B + 1 : ℕ) : ZMod q) = 0 := hHq
    rw [Nat.cast_add, Nat.cast_one] at this
    exact eq_neg_of_add_eq_zero_left this
  have hcertq := congrArg (fun n : ℕ => (n : ZMod q)) hcert
  rw [iterSqMod_zmod hqdvd, modPowFuel_zmod hqdvd _ _ _ _ hu20, Nat.cast_one, one_mul, huBq] at hcertq
  set ζ : ZMod q := (a : ZMod q) ^ u
  have hpow_half : ζ ^ (2 ^ (B - 1)) = -1 := hcertq
  have hpow_full : ζ ^ (2 ^ B) = 1 := by
    calc ζ ^ (2 ^ B) = ζ ^ (2 ^ (B - 1 + 1)) := by rw [Nat.sub_add_cancel hB1]
      _ = (ζ ^ (2 ^ (B - 1))) ^ 2 := by rw [Nat.pow_succ, pow_mul]
      _ = (-1 : ZMod q) ^ 2 := by rw [hpow_half]
      _ = 1 := by ring
  let ζu : (ZMod q)ˣ := Units.ofPowEqOne ζ (2 ^ B) hpow_full h2B_pos.ne'
  have hζu_coe : (ζu : ZMod q) = ζ := rfl
  have hord : orderOf ζu = 2 ^ B := by
    rw [← Nat.sub_add_cancel hB1]
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
    · intro hdvd
      have hp1 : ζu ^ (2 ^ (B - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.1 hdvd
      have hp1' : ζ ^ (2 ^ (B - 1)) = 1 := by
        have := congrArg (Units.coeHom (ZMod q)) hp1
        simpa [hζu_coe] using this
      rw [hpow_half] at hp1'
      have h2zero : ((2 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_ofNat]
        linear_combination -hp1'
      rw [ZMod.natCast_eq_zero_iff] at h2zero
      have := Nat.le_of_dvd (by decide) h2zero
      omega
    · apply orderOf_dvd_iff_pow_eq_one.2
      ext
      push_cast
      simpa [hζu_coe, Nat.sub_add_cancel hB1] using hpow_full
  have hdvd_card : 2 ^ B ∣ q - 1 := by
    have hc : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    rw [← hord, ← hc]
    exact orderOf_dvd_card
  have h2B_le : 2 ^ B ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hdvd_card
  have hq_ge : 2 ^ B + 1 ≤ q := by omega
  have hsq : H < q ^ 2 := by
    have hHdef : H = u * 2 ^ B + 1 := rfl
    have hq_le : u * 2 ^ B + 1 ≤ 2 ^ B * 2 ^ B + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ huB) 1
    rw [hHdef]
    nlinarith
  have hmin_le : q ^ 2 ≤ H := Nat.minFac_sq_le_self hH_gt1.le hnot
  omega

private lemma evalK_mod {q m : ℕ} (hqm : q ∣ m) (K : Type*) [Field K] [CharP K q] (s : K)
    (p : ℕ × ℕ) : ((p.1 % m : ℕ) : K) + ((p.2 % m : ℕ) : K) * s = (p.1 : K) + (p.2 : K) * s := by
  have hmod : ∀ x : ℕ, ((x % m : ℕ) : K) = (x : K) := by
    intro x
    obtain ⟨k, hk⟩ := hqm
    have hx : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
    have hq0 : (q : K) = 0 := CharP.cast_eq_zero K q
    have hm0 : (m : K) = 0 := by rw [hk]; push_cast; rw [hq0, zero_mul]
    have hxK := congrArg (fun t : ℕ => (t : K)) hx
    push_cast at hxK
    rw [hm0, zero_mul, zero_add] at hxK
    exact hxK.symm
  rw [hmod, hmod]

private lemma qmul_eval {D q m : ℕ} (hqm : q ∣ m) (K : Type*) [Field K] [CharP K q]
    (s : K) (hs : s ^ 2 = (D : K)) (p₁ p₂ : ℕ × ℕ) :
    ((qmul D m p₁ p₂).1 : K) + ((qmul D m p₁ p₂).2 : K) * s =
      ((p₁.1 : K) + (p₁.2 : K) * s) * ((p₂.1 : K) + (p₂.2 : K) * s) := by
  dsimp [qmul]
  rw [evalK_mod hqm K s (_, _)]
  push_cast
  calc ((p₁.1 : K) * (p₂.1 : K) + (D : K) * (p₁.2 : K) * (p₂.2 : K)) +
        ((p₁.1 : K) * (p₂.2 : K) + (p₁.2 : K) * (p₂.1 : K)) * s
      = ((p₁.1 : K) * (p₂.1 : K) + (p₁.2 : K) * (p₂.2 : K) * s ^ 2) +
          ((p₁.1 : K) * (p₂.2 : K) + (p₁.2 : K) * (p₂.1 : K)) * s := by rw [hs]; ring
    _ = ((p₁.1 : K) + (p₁.2 : K) * s) * ((p₂.1 : K) + (p₂.2 : K) * s) := by ring

private lemma qpowFuel_eval {D q m : ℕ} (hqm : q ∣ m) (K : Type*) [Field K] [CharP K q]
    (s : K) (hs : s ^ 2 = (D : K)) :
    ∀ fuel : ℕ, ∀ b : ℕ × ℕ, ∀ e : ℕ, ∀ acc : ℕ × ℕ, e < 2 ^ fuel →
      ((qpowFuel D m fuel b e acc).1 : K) + ((qpowFuel D m fuel b e acc).2 : K) * s =
        ((acc.1 : K) + (acc.2 : K) * s) * ((b.1 : K) + (b.2 : K) * s) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by simpa using he
    subst he0
    dsimp [qpowFuel]
    rw [evalK_mod hqm K s acc]
    simp
  | succ fuel ih =>
    intro b e acc he
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · change ((acc.1 % m : ℕ) : K) + ((acc.2 % m : ℕ) : K) * s = _
      rw [evalK_mod hqm K s acc]
      simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ'] at he
        omega
      have he_eq : qpowFuel D m (fuel + 1) b e acc =
          qpowFuel D m fuel (qmul D m b b) (e / 2)
            (if e % 2 = 1 then qmul D m acc b else (acc.1 % m, acc.2 % m)) := by
        cases e with
        | zero => omega
        | succ e' => rfl
      have hsq : ((b.1 : K) + (b.2 : K) * s) * ((b.1 : K) + (b.2 : K) * s) =
          ((b.1 : K) + (b.2 : K) * s) ^ 2 := (sq _).symm
      rw [he_eq, ih _ _ _ hhalf, qmul_eval hqm K s hs, hsq, ← pow_mul]
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · have he2 : e = 2 * (e / 2) := by omega
        simp only [h0, zero_ne_one, ↓reduceIte, evalK_mod hqm K s acc]
        conv_rhs => rw [he2]
      · have he2 : e = 2 * (e / 2) + 1 := by omega
        simp only [h1, ↓reduceIte, qmul_eval hqm K s hs]
        conv_rhs => rw [he2, pow_add, pow_one]
        ring

private lemma qiterSq_eval {D q m : ℕ} (hqm : q ∣ m) (K : Type*) [Field K] [CharP K q]
    (s : K) (hs : s ^ 2 = (D : K)) :
    ∀ n : ℕ, ∀ x : ℕ × ℕ,
      ((qiterSq D m n x).1 : K) + ((qiterSq D m n x).2 : K) * s =
        ((x.1 : K) + (x.2 : K) * s) ^ (2 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro x
    dsimp [qiterSq]
    rw [evalK_mod hqm K s x]
    simp
  | succ n ih =>
    intro x
    simp only [qiterSq]
    rw [ih, qmul_eval hqm K s hs]
    rw [← sq, ← pow_mul, Nat.pow_succ']

private lemma riesel_prime (u B t : ℕ)
    (hu : 0 < u) (hB2 : 2 ≤ B) (huB : u ≤ 2 ^ B - 3) (hu20 : u < 2 ^ 20) (ht2 : 2 ≤ t)
    (hcert : qiterSq (t ^ 2 - 1) (u * 2 ^ B - 1) (B - 1)
      (qpowFuel (t ^ 2 - 1) (u * 2 ^ B - 1) 20 (t % (u * 2 ^ B - 1), 1) u (1, 0)) =
      (u * 2 ^ B - 2, 0)) :
    Nat.Prime (u * 2 ^ B - 1) := by
  set L := u * 2 ^ B - 1
  set D := t ^ 2 - 1
  have hB1 : 1 ≤ B := by omega
  have hB4 : 4 ≤ 2 ^ B := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB2
  have hL_gt1 : 1 < L := by
    have : 4 ≤ u * 2 ^ B := by nlinarith
    omega
  by_contra hnot
  set q := L.minFac
  have hq : q.Prime := Nat.minFac_prime hL_gt1.ne'
  have hqdvd : q ∣ L := Nat.minFac_dvd L
  have hq2 : 2 < q := by
    refine hq.two_le.lt_of_ne' ?_
    intro hq2_eq
    have h2dvd : 2 ∣ L := hq2_eq ▸ hqdvd
    have h2pow : 2 ∣ 2 ^ B := dvd_pow_self 2 (by omega)
    have h2mul : 2 ∣ u * 2 ^ B := dvd_mul_of_dvd_right h2pow u
    have hLeq : u * 2 ^ B = L + 1 := by
      have : 1 ≤ u * 2 ^ B := by nlinarith
      omega
    have h2one : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).1 (hLeq ▸ h2mul)
    omega
  have : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  have hqK : (q : K) = 0 := by
    have : (q : K) = algebraMap (ZMod q) K (q : ZMod q) := (map_natCast (algebraMap (ZMod q) K) q).symm
    rw [this, ZMod.natCast_self, map_zero]
  have : CharP K q := (CharP.charP_iff_prime_eq_zero hq).2 hqK
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D : K) (by decide : 0 < 2)
  have hLq : (L : K) = 0 := by
    obtain ⟨k, hk⟩ := hqdvd
    rw [hk, Nat.cast_mul, hqK, zero_mul]
  have hL1 : ((u * 2 ^ B - 2 : ℕ) : K) = -1 := by
    have heq : (u * 2 ^ B - 2) + 1 = L := by
      have : 2 ≤ u * 2 ^ B := by nlinarith
      omega
    have hK := congrArg (fun n : ℕ => (n : K)) heq
    push_cast at hK
    rw [hLq] at hK
    exact eq_neg_of_add_eq_zero_left hK
  have hcertK := congrArg (fun p : ℕ × ℕ => (p.1 : K) + (p.2 : K) * s) hcert
  dsimp at hcertK
  rw [qiterSq_eval hqdvd K s hs, qpowFuel_eval hqdvd K s hs _ _ _ _ hu20] at hcertK
  have ht_mod : ((t % L : ℕ) : K) + ((1 : ℕ) : K) * s = (t : K) + s := by
    have h := evalK_mod hqdvd K s (t, 1)
    dsimp only at h
    rw [Nat.mod_eq_of_lt hL_gt1] at h
    calc ((t % L : ℕ) : K) + ((1 : ℕ) : K) * s
        = (t : K) + ((1 : ℕ) : K) * s := h
      _ = (t : K) + s := by simp
  have h10 : ((1 : ℕ) : K) + ((0 : ℕ) : K) * s = 1 := by simp
  rw [ht_mod, h10, one_mul, hL1, Nat.cast_zero, zero_mul, add_zero] at hcertK
  set ω : K := (t : K) + s
  set ωb : K := (t : K) - s
  have hωωb : ω * ωb = 1 := by
    have hD : (D : K) + 1 = (t : K) ^ 2 := by
      have hd : D + 1 = t ^ 2 := by
        have : 1 ≤ t ^ 2 := by nlinarith
        omega
      have := congrArg (fun n : ℕ => (n : K)) hd
      push_cast at this
      exact this
    calc ω * ωb = (t : K) ^ 2 - s ^ 2 := by dsimp [ω, ωb]; ring
      _ = (t : K) ^ 2 - (D : K) := by rw [hs]
      _ = 1 := by rw [← hD]; ring
  set ζ : K := ω ^ u
  have hpow_half : ζ ^ (2 ^ (B - 1)) = -1 := hcertK
  have hpow_full : ζ ^ (2 ^ B) = 1 := by
    calc ζ ^ (2 ^ B) = ζ ^ (2 ^ (B - 1 + 1)) := by rw [Nat.sub_add_cancel hB1]
      _ = (ζ ^ (2 ^ (B - 1))) ^ 2 := by rw [Nat.pow_succ, pow_mul]
      _ = (-1 : K) ^ 2 := by rw [hpow_half]
      _ = 1 := by ring
  let ζu : Kˣ := Units.ofPowEqOne ζ (2 ^ B) hpow_full (pow_pos (by decide) B).ne'
  have hζu_coe : (ζu : K) = ζ := rfl
  have hord : orderOf ζu = 2 ^ B := by
    rw [← Nat.sub_add_cancel hB1]
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
    · intro hdvd
      have hp1 : ζu ^ (2 ^ (B - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.1 hdvd
      have hp1' : ζ ^ (2 ^ (B - 1)) = 1 := by
        have := congrArg (Units.coeHom K) hp1
        simpa [hζu_coe] using this
      rw [hpow_half] at hp1'
      have h2K : (2 : K) = 0 := by linear_combination -hp1'
      have h2q : ((2 : ℕ) : ZMod q) = 0 := by
        apply (algebraMap (ZMod q) K).injective
        rw [map_natCast, map_zero, Nat.cast_ofNat]
        exact h2K
      rw [ZMod.natCast_eq_zero_iff] at h2q
      have := Nat.le_of_dvd (by decide) h2q
      omega
    · apply orderOf_dvd_iff_pow_eq_one.2
      ext
      push_cast
      simpa [hζu_coe, Nat.sub_add_cancel hB1] using hpow_full
  have htq : (t : K) ^ q = (t : K) := by
    calc (t : K) ^ q = (algebraMap (ZMod q) K (t : ZMod q)) ^ q := by simp
      _ = algebraMap (ZMod q) K ((t : ZMod q) ^ q) := (map_pow _ _ _).symm
      _ = algebraMap (ZMod q) K (t : ZMod q) := by rw [ZMod.pow_card]
      _ = (t : K) := by simp
  have hDq : (D : K) ^ q = (D : K) := by
    calc (D : K) ^ q = (algebraMap (ZMod q) K (D : ZMod q)) ^ q := by simp
      _ = algebraMap (ZMod q) K ((D : ZMod q) ^ q) := (map_pow _ _ _).symm
      _ = algebraMap (ZMod q) K (D : ZMod q) := by rw [ZMod.pow_card]
      _ = (D : K) := by simp
  have hsqq : (s ^ q) ^ 2 = s ^ 2 := by
    calc (s ^ q) ^ 2 = (s ^ 2) ^ q := by ring
      _ = (D : K) ^ q := by rw [hs]
      _ = (D : K) := hDq
      _ = s ^ 2 := hs.symm
  have h2B_dvd : 2 ^ B ∣ q - 1 ∨ 2 ^ B ∣ q + 1 := by
    have hωq : ω ^ q = (t : K) + s ^ q := by
      dsimp [ω]
      rw [add_pow_char (t : K) s q, htq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsqq with hsp | hsm
    · left
      have hωq1 : ω ^ (q - 1 + 1) = ω := by
        rw [Nat.sub_add_cancel hq.one_lt.le, hωq, hsp]
      have hωqm1 : ω ^ (q - 1) = 1 := by
        calc ω ^ (q - 1) = ω ^ (q - 1) * (ω * ωb) := by rw [hωωb, mul_one]
          _ = ω ^ (q - 1 + 1) * ωb := by rw [pow_succ]; ring
          _ = ω * ωb := by rw [hωq1]
          _ = 1 := hωωb
      have hζq : ζu ^ (q - 1) = 1 := by
        ext
        push_cast
        rw [hζu_coe]
        dsimp [ζ]
        rw [← pow_mul, mul_comm u (q - 1), pow_mul, hωqm1, one_pow]
      exact hord ▸ orderOf_dvd_iff_pow_eq_one.2 hζq
    · right
      have hωqp1 : ω ^ (q + 1) = 1 := by
        calc ω ^ (q + 1) = ω ^ q * ω := by rw [pow_succ]
          _ = ((t : K) - s) * ω := by rw [hωq, hsm]; ring
          _ = ω * ωb := by dsimp [ω, ωb]; ring
          _ = 1 := hωωb
      have hζq : ζu ^ (q + 1) = 1 := by
        ext
        push_cast
        rw [hζu_coe]
        dsimp [ζ]
        rw [← pow_mul, mul_comm u (q + 1), pow_mul, hωqp1, one_pow]
      exact hord ▸ orderOf_dvd_iff_pow_eq_one.2 hζq
  have hq_ge : 2 ^ B - 1 ≤ q := by
    rcases h2B_dvd with h | h
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h
      omega
    · have := Nat.le_of_dvd (by omega) h
      omega
  have hsq_lt : L < q ^ 2 := by
    have h1 : 1 ≤ 2 ^ B := by omega
    have h2 : 1 ≤ u * 2 ^ B := by nlinarith
    have hle1 : (2 ^ B - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
    have hle2 : L < (2 ^ B - 1) ^ 2 := by
      have hLdef : L = u * 2 ^ B - 1 := rfl
      rw [hLdef]
      zify [h1, h2]
      have huB_z : (u : ℤ) ≤ (2 ^ B : ℤ) - 3 := by
        have := huB
        zify [show 3 ≤ 2 ^ B by omega] at this
        exact this
      nlinarith
    omega
  have hmin_le : q ^ 2 ≤ L := Nat.minFac_sq_le_self hL_gt1.le hnot
  omega

private lemma list_find?_isSome {α : Type} (p : α → Bool) (xs : List α) :
    (xs.find? p).isSome = true ↔ ∃ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [List.find?]
  | cons a xs ih =>
    cases h : p a with
    | false =>
      simp only [List.find?, h]
      rw [ih]
      constructor
      · rintro ⟨x, hx, hp⟩
        exact ⟨x, List.mem_cons_of_mem a hx, hp⟩
      · rintro ⟨x, hx, hp⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [h] at hp
        · exact ⟨x, hx, hp⟩
    | true =>
      simp [List.find?, h]

private lemma cover_interval (A B u a t : ℕ)
    (hu : 0 < u) (hB2 : 2 ≤ B) (huB : u ≤ 2 ^ B - 3) (hu20 : u < 2 ^ 20)
    (ht2 : 2 ≤ t) (hbound : u * 2 ^ B ≤ 6 ^ A)
    (hproth : iterSqMod (u * 2 ^ B + 1) (B - 1) (modPowFuel (u * 2 ^ B + 1) 20 a u 1) = u * 2 ^ B)
    (hriesel : qiterSq (t ^ 2 - 1) (u * 2 ^ B - 1) (B - 1)
      (qpowFuel (t ^ 2 - 1) (u * 2 ^ B - 1) 20 (t % (u * 2 ^ B - 1), 1) u (1, 0)) =
      (u * 2 ^ B - 2, 0)) :
    ∀ n : ℕ, A ≤ n → n ≤ B → (OeisA214497.a n).isSome := by
  have hH : Nat.Prime (u * 2 ^ B + 1) :=
    proth_prime u B a hu hB2 (le_trans huB (Nat.sub_le _ _)) hu20 hproth
  have hL : Nat.Prime (u * 2 ^ B - 1) :=
    riesel_prime u B t hu hB2 huB hu20 ht2 hriesel
  intro n hnA hnB
  let m := u * 2 ^ (B - n)
  have hm0 : 0 < m := Nat.mul_pos hu (pow_pos (by decide) _)
  have hpow : m * 2 ^ n = u * 2 ^ B := by
    dsimp [m]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hnB]
  have h6 : 6 ^ A ≤ 6 ^ n := Nat.pow_le_pow_right (by decide) hnA
  have h6eq : 6 ^ n = 3 ^ n * 2 ^ n := by
    rw [← Nat.mul_pow]
  have hm3 : m ≤ 3 ^ n :=
    Nat.le_of_mul_le_mul_right
      (calc m * 2 ^ n = u * 2 ^ B := hpow
        _ ≤ 6 ^ A := hbound
        _ ≤ 6 ^ n := h6
        _ = 3 ^ n * 2 ^ n := h6eq)
      (pow_pos (by decide) n)
  change (OeisA214497.a n).isSome = true
  unfold OeisA214497.a
  rw [list_find?_isSome]
  refine ⟨3 ^ n - m, List.mem_range.mpr ?_, ?_⟩
  · have h3 : 0 < 3 ^ n := pow_pos (by decide) n
    omega
  · simp [Nat.sub_sub_self hm3, hpow, hL, hH]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA214497_conjecture_R1_H2_R1.H1 := by
  have c1 : ∀ n : ℕ, 12 ≤ n → n ≤ 22 → (OeisA214497.a n).isSome :=
    cover_interval 12 22 33 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 : ∀ n : ℕ, 23 ≤ n → n ≤ 48 → (OeisA214497.a n).isSome :=
    cover_interval 23 48 177 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 : ∀ n : ℕ, 49 ≤ n → n ≤ 113 → (OeisA214497.a n).isSome :=
    cover_interval 49 113 11145 7 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c4 : ∀ n : ℕ, 114 ≤ n → n ≤ 282 → (OeisA214497.a n).isSome :=
    cover_interval 114 282 165 7 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c5 : ∀ n : ℕ, 283 ≤ n → n ≤ 714 → (OeisA214497.a n).isSome :=
    cover_interval 283 714 35817 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c6 : ∀ n : ℕ, 715 ≤ n → n ≤ 1152 → (OeisA214497.a n).isSome :=
    cover_interval 715 1152 336315 13 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  intro n hn11 hn1152
  rcases le_or_gt n 22 with h | h
  · exact c1 n hn11 h
  · rcases le_or_gt n 48 with h2 | h2
    · exact c2 n h h2
    · rcases le_or_gt n 113 with h3 | h3
      · exact c3 n h2 h3
      · rcases le_or_gt n 282 with h4 | h4
        · exact c4 n h3 h4
        · rcases le_or_gt n 714 with h5 | h5
          · exact c5 n h4 h5
          · exact c6 n h5 hn1152
