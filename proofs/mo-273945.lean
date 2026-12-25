import OMAStatements.S_mo_273945

open OMA.S_mo_273945

/-! ### Basic helpers for `IsConjDomain`, `sumRange`, `sumRangeV` -/

private lemma conj_zero {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj) :
    conj 0 = 0 := by
  have h := hC.2.2.1 0 0
  rw [add_zero] at h
  have h2 : conj 0 + conj 0 - conj 0 = conj 0 - conj 0 := congrArg (· - conj 0) h.symm
  simpa using h2

private lemma conj_neg {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj) (x : C) :
    conj (-x) = -conj x := by
  have h := hC.2.2.1 x (-x)
  rw [add_neg_cancel, conj_zero hC] at h
  have h2 := congrArg (-conj x + ·) h.symm
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

private lemma conj_pow {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj)
    (x : C) : ∀ n : Nat, conj (x ^ n) = (conj x) ^ n
  | 0 => by simp [hC.2.2.2.2.1]
  | n + 1 => by
    rw [pow_succ, pow_succ, hC.2.2.2.1, conj_pow hC x n]

private lemma conj_sumRange {C : Type} [CommRing C] {conj : C → C} (hC : IsConjDomain C conj)
    (f : Nat → C) : ∀ n : Nat, conj (sumRange n f) = sumRange n (fun i => conj (f i))
  | 0 => conj_zero hC
  | n + 1 => by
    simp only [sumRange, hC.2.2.1, conj_sumRange hC f n]

private lemma sumRange_congr {C : Type} [CommRing C] (f g : Nat → C) :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → sumRange n f = sumRange n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumRange]
    rw [sumRange_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumRange_add {C : Type} [CommRing C] (f g : Nat → C) :
    ∀ n : Nat, sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumRange n g), add_assoc]

private lemma sumRange_zero {C : Type} [CommRing C] :
    ∀ n : Nat, sumRange n (fun _ => (0 : C)) = 0
  | 0 => rfl
  | n + 1 => by simp [sumRange, sumRange_zero n]

private lemma sumRange_const {C : Type} [CommRing C] (c : C) :
    ∀ n : Nat, sumRange n (fun _ => c) = (n : C) * c
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_const c n, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private lemma mul_sumRange {C : Type} [CommRing C] (c : C) (f : Nat → C) :
    ∀ n : Nat, c * sumRange n f = sumRange n (fun i => c * f i)
  | 0 => by simp [sumRange]
  | n + 1 => by simp [sumRange, mul_add, mul_sumRange c f n]

private lemma sumRange_mul {C : Type} [CommRing C] (f : Nat → C) (c : C) (n : Nat) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  rw [mul_comm, mul_sumRange]
  exact sumRange_congr _ _ n (fun i _ => mul_comm c (f i))

private lemma sumRange_swap {C : Type} [CommRing C] (f : Nat → Nat → C) (m : Nat) :
    ∀ n : Nat, sumRange n (fun i => sumRange m (fun j => f i j)) =
      sumRange m (fun j => sumRange n (fun i => f i j))
  | 0 => by simp [sumRange, sumRange_zero]
  | n + 1 => by
    simp only [sumRange, sumRange_swap f m n, ← sumRange_add]

private lemma sumRange_split_at {C : Type} [CommRing C] (f : Nat → C) :
    ∀ (n k : Nat), k < n →
      sumRange n f = f k + sumRange n (fun i => if i = k then 0 else f i)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    simp only [sumRange]
    by_cases hkn : k = n
    · subst hkn
      have hrest : sumRange k (fun i => if i = k then 0 else f i) = sumRange k f :=
        sumRange_congr _ _ k (fun i hi => if_neg (Nat.ne_of_lt hi))
      simp [hrest, add_comm]
    · have hk' : k < n := by omega
      rw [sumRange_split_at f n k hk', if_neg (Ne.symm hkn), add_assoc]

private lemma sumRange_bij {C : Type} [CommRing C] (n : Nat) (σ τ : Nat → Nat) (f : Nat → C)
    (hσ : ∀ i, i < n → σ i < n) (hτ : ∀ i, i < n → τ i < n)
    (hστ : ∀ i, i < n → σ (τ i) = i) (hτσ : ∀ i, i < n → τ (σ i) = i) :
    sumRange n (fun i => f (σ i)) = sumRange n f := by
  -- Prove by strong induction on the number of nonzero terms, or directly via
  -- `sumRange m (fun i => f (σ i))`? Simpler: generalize to any `m ≤ n` with a
  -- mask `P : Nat → Bool`!
  suffices h : ∀ (k : Nat) (P : Nat → Bool),
      (∀ i, i < n → P i = true → i < k) →
      sumRange n (fun i => if P (σ i) then f (σ i) else 0) =
      sumRange n (fun i => if P i then f i else 0) by
    have h1 := h n (fun _ => true) (fun i hi _ => hi)
    simpa using h1
  intro k
  induction k with
  | zero =>
    intro P hP
    have h1 : sumRange n (fun i => if P (σ i) then f (σ i) else 0) = sumRange n (fun _ => 0) :=
      sumRange_congr _ _ n (fun i hi => by
        cases hps : P (σ i) with
        | false => rfl
        | true => exact absurd (hP (σ i) (hσ i hi) hps) (Nat.not_lt_zero _))
    have h2 : sumRange n (fun i => if P i then f i else 0) = sumRange n (fun _ => 0) :=
      sumRange_congr _ _ n (fun i hi => by
        cases hp : P i with
        | false => rfl
        | true => exact absurd (hP i hi hp) (Nat.not_lt_zero _))
    rw [h1, h2]
  | succ k ih =>
    intro P hP
    by_cases hkn : k < n
    · let P' : Nat → Bool := fun i => if i = k then false else P i
      have hP' : ∀ i, i < n → P' i = true → i < k := by
        intro i hi hpi
        dsimp [P'] at hpi
        by_cases hik : i = k
        · simp [hik] at hpi
        · simp [hik] at hpi
          have := hP i hi hpi; omega
      have hih := ih P' hP'
      have hL : sumRange n (fun i => if P (σ i) then f (σ i) else 0) =
          (if P k then f k else 0) + sumRange n (fun i => if P' (σ i) then f (σ i) else 0) := by
        rw [sumRange_split_at _ n (τ k) (hτ k hkn), hστ k hkn]
        congr 1
        apply sumRange_congr
        intro i hi
        by_cases hit : i = τ k
        · subst hit; simp [P', hστ k hkn]
        · have hne : σ i ≠ k := fun heq => hit (by rw [← hτσ i hi, heq])
          simp [hit, P', hne]
      have hR : sumRange n (fun i => if P i then f i else 0) =
          (if P k then f k else 0) + sumRange n (fun i => if P' i then f i else 0) := by
        rw [sumRange_split_at _ n k hkn]
        congr 1
        apply sumRange_congr
        intro i _
        by_cases hik : i = k
        · simp [hik, P']
        · simp [hik, P']
      rw [hL, hR, hih]
    · apply ih P
      intro i hi hpi
      have := hP i hi hpi; omega

/-! ### Prime modular arithmetic (self-contained in `Nat`) -/

private lemma prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hd := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | h2
      · exact h1
      · exfalso; apply ha; rw [← h2]; exact Nat.gcd_dvd_right p a
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop) h

private lemma bezout_nat : ∀ (b a : Nat), ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      exact ⟨1, 0, by simp⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      rcases ih (a % b) hlt b with ⟨x, y, hxy⟩
      refine ⟨y, x - (a / b : Nat) * y, ?_⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have := Nat.div_add_mod a b
        omega
      rw [hgcd, hxy, hdiv]
      rw [Int.sub_mul, Int.mul_sub]
      have hcomm : (b : Int) * (((a / b : Nat) : Int) * y) = (b : Int) * ((a / b : Nat) : Int) * y :=
        (Int.mul_assoc _ _ _).symm
      omega

private lemma exists_mod_inv {p a : Nat} (hp : IsPrimeNat p) (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ b : Nat, 1 ≤ b ∧ b < p ∧ (a * b) % p = 1 := by
  have hcop : Nat.gcd a p = 1 := by
    have hd := Nat.gcd_dvd_right a p
    rcases hp.2 _ hd with h1 | h2
    · exact h1
    · have hda := Nat.gcd_dvd_left a p
      rw [h2] at hda
      have hle := Nat.le_of_dvd (by omega) hda
      omega
  rcases bezout_nat p a with ⟨x, y, hbez⟩
  rw [hcop] at hbez
  let b : Nat := (x % (p : Int)).toNat
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  have hb_mod : (b : Int) = x % (p : Int) := by
    dsimp [b]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hb_lt : b < p := by
    have hlt := Int.emod_lt_of_pos x hp_pos
    omega
  have hmul : ((a * b : Nat) : Int) % (p : Int) = 1 := by
    have hcast : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := Int.natCast_mul a b
    rw [hcast, hb_mod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a : Int) * x = 1 - (p : Int) * y := by omega
    rw [h1]
    have hp1 : (1 : Int) < (p : Int) := by have := hp.1; omega
    have h2 : (1 - (p : Int) * y) % (p : Int) = 1 % (p : Int) := by
      simp
    rw [h2, Int.emod_eq_of_lt (by omega) hp1]
  have hmul_nat : (a * b) % p = 1 := by
    have : (((a * b) % p : Nat) : Int) = 1 := by
      rw [Int.natCast_emod]; exact hmul
    omega
  have hb1 : 1 ≤ b := by
    by_cases hb0 : b = 0
    · rw [hb0] at hmul_nat; simp at hmul_nat
    · omega
  exact ⟨b, hb1, hb_lt, hmul_nat⟩

/-! ### Part 1: Gauss sum identities -/

private lemma pow_mod_eq {C : Type} [CommRing C] {conj : C → C} {p : Nat} {ζ : C}
    (_hp : IsPrimeNat p) (hζ : IsPrimitiveRootP conj p ζ) (a : Nat) :
    ζ ^ (a % p) = ζ ^ a := by
  have hdiv : p * (a / p) + a % p = a := Nat.div_add_mod a p
  calc ζ ^ (a % p) = 1 * ζ ^ (a % p) := (one_mul _).symm
    _ = (ζ ^ p) ^ (a / p) * ζ ^ (a % p) := by rw [hζ.1, one_pow]
    _ = ζ ^ (p * (a / p) + a % p) := by rw [pow_add, pow_mul]
    _ = ζ ^ a := by rw [hdiv]

private lemma char_mod_eq {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hχ : IsPrimitiveCharP conj p χ) (a : Nat) :
    χ (a % p) = χ a := by
  have hadd : ∀ q r : Nat, χ (r + p * q) = χ r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hχ.1, ih]
  have hdiv : a % p + p * (a / p) = a := by
    rw [Nat.add_comm]; exact Nat.div_add_mod a p
  calc χ (a % p) = χ (a % p + p * (a / p)) := (hadd (a / p) (a % p)).symm
    _ = χ a := by rw [hdiv]

private lemma geom_sum_root {C : Type} [CommRing C] {conj : C → C} {p : Nat} {ζ : C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj) (hζ : IsPrimitiveRootP conj p ζ) (k : Nat) :
    sumRange p (fun a => ζ ^ (k * a)) = if p ∣ k then (p : C) else 0 := by
  by_cases hpk : p ∣ k
  · rw [if_pos hpk]
    rcases hpk with ⟨m, rfl⟩
    have h1 : sumRange p (fun a => ζ ^ (p * m * a)) = sumRange p (fun _ => (1 : C)) :=
      sumRange_congr _ _ p (fun a _ => by
        rw [Nat.mul_assoc, pow_mul, hζ.1, one_pow])
    rw [h1, sumRange_const, mul_one]
  · rw [if_neg hpk]
    have hzk : ζ ^ k ≠ 1 := by
      rw [← pow_mod_eq hp hζ k]
      have hpos : 1 ≤ k % p := by
        have hne : k % p ≠ 0 := fun h0 => hpk (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hlt : k % p < p := Nat.mod_lt k (by have := hp.1; omega)
      exact hζ.2.2 (k % p) hpos hlt
    have htele : ∀ n : Nat, (ζ ^ k - 1) * sumRange n (fun a => ζ ^ (k * a)) = ζ ^ (k * n) - 1 := by
      intro n
      induction n with
      | zero => simp [sumRange]
      | succ n ih =>
        simp only [sumRange, mul_add, ih]
        rw [sub_mul, one_mul, ← pow_add, Nat.mul_succ, Nat.add_comm (k * n) k]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_comm (ζ ^ (k * n) + -1),
            add_assoc, ← add_assoc (-ζ ^ (k * n)), neg_add_cancel, zero_add]
    have h0 := htele p
    rw [Nat.mul_comm k p, pow_mul, hζ.1, one_pow, sub_self] at h0
    rcases hC.2.1 _ _ h0 with h1 | h2
    · exfalso; apply hzk
      have := congrArg (· + 1) h1
      simpa using this
    · exact h2

private lemma sumRange_char_zero {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj) (hχ : IsPrimitiveCharP conj p χ) :
    sumRange p χ = 0 := by
  rcases hχ.2.2.2.2.2 with ⟨c, hc1, hcp, hcne⟩
  rcases exists_mod_inv hp hc1 hcp with ⟨d, hd1, hdp, hcd⟩
  have hmul : χ c * sumRange p χ = sumRange p χ := by
    rw [mul_sumRange]
    have h1 : sumRange p (fun i => χ c * χ i) = sumRange p (fun i => χ ((c * i) % p)) :=
      sumRange_congr _ _ p (fun i _ => by rw [char_mod_eq hχ, hχ.2.2.2.1])
    rw [h1]
    exact sumRange_bij p (fun i => (c * i) % p) (fun i => (d * i) % p) χ
      (fun i _ => Nat.mod_lt _ (by have := hp.1; omega))
      (fun i _ => Nat.mod_lt _ (by have := hp.1; omega))
      (fun i hi => by
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod (c * d), hcd, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _),
            Nat.mod_eq_of_lt hi])
      (fun i hi => by
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_comm d c, Nat.mul_mod (c * d), hcd, Nat.one_mul,
            Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_eq_of_lt hi])
  have h0 : (χ c - 1) * sumRange p χ = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  rcases hC.2.1 _ _ h0 with h1 | h2
  · exfalso; apply hcne
    have := congrArg (· + 1) h1
    simpa using this
  · exact h2

private lemma conj_zeta_eq {C : Type} [CommRing C] {conj : C → C} {p : Nat} {ζ : C}
    (hp : IsPrimeNat p) (hζ : IsPrimitiveRootP conj p ζ) :
    conj ζ = ζ ^ (p - 1) := by
  have hp1 : p - 1 + 1 = p := by have := hp.1; omega
  calc conj ζ = conj ζ * 1 := (mul_one _).symm
    _ = conj ζ * (ζ * ζ ^ (p - 1)) := by rw [← pow_succ', hp1, hζ.1]
    _ = (ζ * conj ζ) * ζ ^ (p - 1) := by rw [← mul_assoc, mul_comm (conj ζ) ζ]
    _ = ζ ^ (p - 1) := by rw [hζ.2.1, one_mul]

private lemma gaussSum_norm_sq {C : Type} [CommRing C] {conj : C → C} {p : Nat} {χ : Nat → C} {ζ : C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj) (hζ : IsPrimitiveRootP conj p ζ)
    (hχ : IsPrimitiveCharP conj p χ) :
    gaussSum p χ ζ * conj (gaussSum p χ ζ) = (p : C) := by
  have hcz : conj ζ = ζ ^ (p - 1) := conj_zeta_eq hp hζ
  rw [gaussSum, conj_sumRange hC, mul_sumRange]
  have hstep1 : sumRange p (fun b => sumRange p (fun a => χ a * ζ ^ a) * conj (χ b * ζ ^ b)) =
      sumRange p (fun b => if b = 0 then 0 else
        sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * b))) := by
    apply sumRange_congr
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      rw [if_pos rfl, hχ.2.1, zero_mul, conj_zero hC, mul_zero]
    · rw [if_neg hb0]
      have hb1 : 1 ≤ b := by omega
      rcases exists_mod_inv hp hb1 hb with ⟨d, hd1, hdp, hbd⟩
      rw [sumRange_mul]
      have hbij := sumRange_bij p (fun t => (b * t) % p) (fun a => (d * a) % p)
        (fun a => χ a * ζ ^ a * conj (χ b * ζ ^ b))
        (fun _ _ => Nat.mod_lt _ (by have := hp.1; omega))
        (fun _ _ => Nat.mod_lt _ (by have := hp.1; omega))
        (fun a ha => by
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (b * d), hbd, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _),
              Nat.mod_eq_of_lt ha])
        (fun t ht => by
          rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_comm d b, Nat.mul_mod (b * d), hbd, Nat.one_mul,
              Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_eq_of_lt ht])
      rw [← hbij]
      apply sumRange_congr
      intro t _
      rw [char_mod_eq hχ, hχ.2.2.2.1, pow_mod_eq hp hζ, hC.2.2.2.1, conj_pow hC, hcz, ← pow_mul]
      have hχb : χ b * conj (χ b) = 1 := hχ.2.2.2.2.1 b hb1 hb
      have hexp : ζ ^ (b * t) * ζ ^ ((p - 1) * b) = ζ ^ ((t + p - 1) * b) := by
        rw [← pow_add]
        congr 1
        have := hp.1
        have : t * b + (p - 1) * b = (t + (p - 1)) * b := (Nat.add_mul t (p - 1) b).symm
        have htp : t + (p - 1) = t + p - 1 := by omega
        rw [Nat.mul_comm b t, this, htp]
      have h2 : ∀ x y z w : C, (x * y) * (z * w) = (x * z) * (y * w) := fun x y z w => by
        rw [mul_assoc, ← mul_assoc y, mul_comm y z, mul_assoc, ← mul_assoc]
      calc χ b * χ t * ζ ^ (b * t) * (conj (χ b) * ζ ^ ((p - 1) * b))
          = (χ b * χ t * conj (χ b)) * (ζ ^ (b * t) * ζ ^ ((p - 1) * b)) := h2 _ _ _ _
        _ = χ t * (χ b * conj (χ b)) * (ζ ^ (b * t) * ζ ^ ((p - 1) * b)) := by
            rw [mul_comm (χ b) (χ t), mul_assoc (χ t)]
        _ = χ t * ζ ^ ((t + p - 1) * b) := by rw [hχb, mul_one, hexp]
  rw [hstep1]
  have hstep2 : sumRange p (fun b => if b = 0 then 0 else sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * b))) =
      sumRange p (fun t => χ t * (sumRange p (fun b => ζ ^ ((t + p - 1) * b)) - 1)) := by
    have hsplit : sumRange p (fun b => if b = 0 then 0 else sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * b))) =
        sumRange p (fun b => sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * b))) -
        sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * 0)) := by
      have hppos : 0 < p := by have := hp.1; omega
      have h0 := sumRange_split_at (fun b => sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * b))) p 0 hppos
      rw [h0, sub_eq_add_neg, add_comm (sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * 0))),
          add_assoc, add_neg_cancel, add_zero]
    rw [hsplit, sumRange_swap]
    have hsub : ∀ n (f g : Nat → C), sumRange n (fun t => f t - g t) = sumRange n f - sumRange n g := by
      intro n f g
      induction n with
      | zero => simp [sumRange]
      | succ n ih =>
        simp only [sumRange]
        rw [ih, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_rev,
            add_comm (-g n) (-sumRange n g), add_assoc, add_assoc]
        congr 1
        rw [← add_assoc, add_comm (-sumRange n g), add_assoc]
    have h0 : sumRange p (fun t => χ t * ζ ^ ((t + p - 1) * 0)) = sumRange p (fun t => χ t * 1) :=
      sumRange_congr _ _ p (fun t _ => by simp)
    rw [h0, ← hsub]
    apply sumRange_congr
    intro t _
    rw [mul_sub, mul_sumRange]
  rw [hstep2]
  have hp1lt : 1 < p := by have := hp.1; omega
  rw [sumRange_split_at _ p 1 hp1lt]
  have ht1 : χ 1 * (sumRange p (fun b => ζ ^ ((1 + p - 1) * b)) - 1) = (p : C) - 1 := by
    have h1 : 1 + p - 1 = p := by have := hp.1; omega
    rw [hχ.2.2.1, one_mul, h1, geom_sum_root hp hC hζ p, if_pos (Nat.dvd_refl p)]
  have hrest : sumRange p (fun t => if t = 1 then 0 else χ t * (sumRange p (fun b => ζ ^ ((t + p - 1) * b)) - 1)) =
      sumRange p (fun t => if t = 1 then 0 else -χ t) := by
    apply sumRange_congr
    intro t ht
    by_cases ht1' : t = 1
    · rw [if_pos ht1', if_pos ht1']
    · rw [if_neg ht1', if_neg ht1']
      have hndvd : ¬ (p ∣ t + p - 1) := by
        intro hdvd
        by_cases ht0 : t = 0
        · subst ht0
          have hle := Nat.le_of_dvd (by have := hp.1; omega) hdvd
          omega
        · have h1 : t + p - 1 = p + (t - 1) := by omega
          rw [h1] at hdvd
          have hd2 : p ∣ t - 1 := (Nat.dvd_add_right (Nat.dvd_refl p)).mp hdvd
          have hle := Nat.le_of_dvd (by omega) hd2
          omega
      rw [geom_sum_root hp hC hζ (t + p - 1), if_neg hndvd, zero_sub, mul_neg, mul_one]
  rw [ht1, hrest]
  have hsum_neg : sumRange p (fun t => if t = 1 then 0 else -χ t) = 1 := by
    have h0 := sumRange_split_at (fun t => -χ t) p 1 hp1lt
    have htot : sumRange p (fun t => -χ t) = 0 := by
      have hneg : ∀ n (f : Nat → C), sumRange n (fun t => -f t) = -sumRange n f := by
        intro n f
        induction n with
        | zero => simp [sumRange]
        | succ n ih => simp [sumRange, ih, neg_add_rev, add_comm]
      rw [hneg, sumRange_char_zero hp hC hχ, neg_zero]
    rw [htot, hχ.2.2.1] at h0
    have := congrArg (· + 1) h0.symm
    simpa [add_comm] using this
  rw [hsum_neg, sub_add_cancel]

private lemma gaussSum_mul_conj_char {C : Type} [CommRing C] {conj : C → C} {p : Nat}
    {χ : Nat → C} {ζ : C}
    (hp : IsPrimeNat p) (hC : IsConjDomain C conj) (hζ : IsPrimitiveRootP conj p ζ)
    (hχ : IsPrimitiveCharP conj p χ) :
    gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ = χ (p - 1) * (p : C) := by
  have hcz : conj ζ = ζ ^ (p - 1) := conj_zeta_eq hp hζ
  have hp1 : 1 ≤ p - 1 := by have := hp.1; omega
  have hp2 : p - 1 < p := by have := hp.1; omega
  have hpm1_sq : ((p - 1) * (p - 1)) % p = 1 := by
    have h : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      have hp2' := hp.1
      rcases (⟨p - 2, by omega⟩ : ∃ q, p = q + 2) with ⟨q, rfl⟩
      simp only [Nat.add_sub_cancel]
      have : q + 2 - 1 = q + 1 := by omega
      rw [this]
      simp [Nat.add_mul, Nat.mul_add]
      omega
    rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.1; omega)]
  have hrel : conj (gaussSum p χ ζ) = conj (χ (p - 1)) * gaussSum p (fun a => conj (χ a)) ζ := by
    rw [gaussSum, gaussSum, conj_sumRange hC, mul_sumRange]
    have hbij := sumRange_bij p (fun c => ((p - 1) * c) % p) (fun c => ((p - 1) * c) % p)
      (fun b => conj (χ b * ζ ^ b))
      (fun _ _ => Nat.mod_lt _ (by have := hp.1; omega))
      (fun _ _ => Nat.mod_lt _ (by have := hp.1; omega))
      (fun c hc => by
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod ((p - 1) * (p - 1)), hpm1_sq, Nat.one_mul,
            Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_eq_of_lt hc])
      (fun c hc => by
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod, ← Nat.mul_assoc,
            Nat.mul_mod ((p - 1) * (p - 1)), hpm1_sq, Nat.one_mul,
            Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.mod_eq_of_lt hc])
    rw [← hbij]
    apply sumRange_congr
    intro c _
    have hzc : ζ ^ ((p - 1) * ((p - 1) * c % p)) = ζ ^ c := by
      rw [← pow_mod_eq hp hζ, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod,
          ← Nat.mul_assoc, Nat.mul_mod ((p - 1) * (p - 1)), hpm1_sq, Nat.one_mul,
          Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), pow_mod_eq hp hζ]
    rw [hC.2.2.2.1, char_mod_eq hχ, hχ.2.2.2.1, hC.2.2.2.1, conj_pow hC, hcz, ← pow_mul,
        hzc, mul_assoc]
  have hnorm := gaussSum_norm_sq hp hC hζ hχ
  have h1 := congrArg (χ (p - 1) * ·) hnorm
  rw [hrel] at h1
  have hχpm1 : χ (p - 1) * conj (χ (p - 1)) = 1 := hχ.2.2.2.2.1 (p - 1) hp1 hp2
  calc gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ
      = (χ (p - 1) * conj (χ (p - 1))) * (gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ) := by
        rw [hχpm1, one_mul]
    _ = χ (p - 1) * (gaussSum p χ ζ * (conj (χ (p - 1)) * gaussSum p (fun a => conj (χ a)) ζ)) := by
        rw [mul_assoc (χ (p - 1)), ← mul_assoc (conj (χ (p - 1))),
            mul_comm (conj (χ (p - 1))) (gaussSum p χ ζ), mul_assoc (gaussSum p χ ζ)]
    _ = χ (p - 1) * (p : C) := h1

/-! ### Part 2: `lam_p * conj lam_p = 1` -/

private lemma slash_sumRangeV {V : Type} [AddCommGroup V]
    (slash : V → Mat2 → V) (hadd : ∀ v w M, slash (v + w) M = slash v M + slash w M)
    (f : Nat → V) (M : Mat2) :
    ∀ n : Nat, slash (sumRangeV n f) M = sumRangeV n (fun i => slash (f i) M)
  | 0 => by
    have h0 := hadd 0 0 M
    rw [add_zero] at h0
    have h1 := congrArg (· - slash 0 M) h0.symm
    simpa [sumRangeV] using h1
  | n + 1 => by
    simp only [sumRangeV, hadd, slash_sumRangeV slash hadd f M n]

private lemma coeff1_sumRangeV {C V : Type} [CommRing C] [AddCommGroup V]
    (coeff1 : V → C) (hadd : ∀ v w, coeff1 (v + w) = coeff1 v + coeff1 w)
    (f : Nat → V) :
    ∀ n : Nat, coeff1 (sumRangeV n f) = sumRange n (fun i => coeff1 (f i))
  | 0 => by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    have h1 := congrArg (· - coeff1 0) h0.symm
    simpa [sumRangeV, sumRange] using h1
  | n + 1 => by
    simp only [sumRangeV, sumRange, hadd, coeff1_sumRangeV coeff1 hadd f n]

theorem OMA.solution : type_of% @OMA.S_mo_273945.main := by
  intro C V _ _ conj p k χ ζ p_wt a_p lam_p smul slash rho coeff1 f hp hC hζ hχ hnf
  rcases hnf with ⟨hk, hpwt_sq, hpwt_conj, hsmul_mul, hslash_add, hslash_smul, hslash_mul,
    hfricke_sq, hrho_smul, hrho_inv, hrho_fricke, hcoeff_add, hcoeff_smul, hgamma0,
    hcoeff_f, hcoeff_rhof, hUp, hWp, hWp_zero, hcoeff_shift⟩
  -- Part 1: Gauss sum identities
  have hg1 : gaussSum p χ ζ * conj (gaussSum p χ ζ) = (p : C) :=
    gaussSum_norm_sq hp hC hζ hχ
  have hg2 : gaussSum p χ ζ * gaussSum p (fun a => conj (χ a)) ζ = χ (p - 1) * (p : C) :=
    gaussSum_mul_conj_char hp hC hζ hχ
  -- Part 2: `lam_p * conj lam_p = 1`
  have hχpm1_sq : χ (p - 1) * χ (p - 1) = 1 := by
    rw [← hχ.2.2.2.1, ← char_mod_eq hχ]
    have h : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      have hp2' := hp.1
      rcases (⟨p - 2, by omega⟩ : ∃ q, p = q + 2) with ⟨q, rfl⟩
      simp only [Nat.add_sub_cancel]
      have : q + 2 - 1 = q + 1 := by omega
      rw [this]
      simp [Nat.add_mul, Nat.mul_add]
      omega
    rw [h, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := hp.1; omega), hχ.2.2.1]
  have hlam_norm : lam_p * conj lam_p = 1 := by
    have h1 : smul (χ (p - 1)) (slash (rho f) (frickeMat p)) = smul (conj lam_p) f := by
      have hr := congrArg rho hWp
      rw [hrho_fricke, hrho_smul, hrho_inv] at hr
      exact hr
    have h2 : smul (χ (p - 1)) f = smul lam_p (slash (rho f) (frickeMat p)) := by
      have hs := congrArg (fun v => slash v (frickeMat p)) hWp
      rw [hslash_mul, hfricke_sq, hslash_smul] at hs
      exact hs
    have h3 := congrArg (smul (χ (p - 1))) h2
    rw [← hsmul_mul, hχpm1_sq, ← hsmul_mul, mul_comm (χ (p - 1)) lam_p, hsmul_mul, h1,
        ← hsmul_mul] at h3
    have h4 := congrArg coeff1 h3
    rw [hcoeff_smul, hcoeff_smul, hcoeff_f, mul_one, mul_one] at h4
    exact h4.symm
  -- Part 3: `a_p * lam_p = p_wt * χ (p - 1) * gaussSum p χ ζ`
  have hap_lam : a_p * lam_p = p_wt * χ (p - 1) * gaussSum p χ ζ := by
    have h1 := congrArg (fun v => coeff1 (slash v (frickeMat p))) hUp
    have hR : coeff1 (slash (smul a_p f) (frickeMat p)) = a_p * lam_p := by
      rw [hslash_smul, hWp, ← hsmul_mul, hcoeff_smul, hcoeff_rhof, mul_one]
    have hL : coeff1 (slash (smul p_wt (sumRangeV p (fun b => slash f (1, (b : Int), 0, (p : Int))))) (frickeMat p)) =
        p_wt * sumRange p (fun b => coeff1 (slash f (matMul (1, (b : Int), 0, (p : Int)) (frickeMat p)))) := by
      rw [hslash_smul, hcoeff_smul, slash_sumRangeV slash hslash_add, coeff1_sumRangeV coeff1 hcoeff_add]
      congr 1
      apply sumRange_congr
      intro b _
      rw [hslash_mul]
    rw [hL, hR] at h1
    -- Evaluate each term of the sum over `b = 0..p-1`
    have hsum_eq : sumRange p (fun b => coeff1 (slash f (matMul (1, (b : Int), 0, (p : Int)) (frickeMat p)))) =
        χ (p - 1) * gaussSum p χ ζ := by
      let invP : Nat → Nat := fun x =>
        if h : 1 ≤ x ∧ x < p then Classical.choose (exists_mod_inv hp h.1 h.2) else 0
      have hinv_spec : ∀ x, 1 ≤ x → x < p →
          1 ≤ invP x ∧ invP x < p ∧ (x * invP x) % p = 1 := by
        intro x hx1 hxp
        dsimp [invP]
        rw [dif_pos ⟨hx1, hxp⟩]
        exact Classical.choose_spec (exists_mod_inv hp hx1 hxp)
      have hterm : ∀ b, b < p →
          coeff1 (slash f (matMul (1, (b : Int), 0, (p : Int)) (frickeMat p))) =
            if b = 0 then 0 else χ (invP b) * ζ ^ (p - invP b) := by
        intro b hb
        by_cases hb0 : b = 0
        · subst hb0
          rw [if_pos rfl]
          have hmat : matMul (1, ((0 : Nat) : Int), 0, (p : Int)) (frickeMat p) =
              matMul (frickeMat p) ((p : Int), 0, 0, 1) := by
            simp [matMul, frickeMat]
          rw [hmat, ← hslash_mul f (frickeMat p)]
          exact hWp_zero
        · rw [if_neg hb0]
          have hb1 : 1 ≤ b := by omega
          let u := invP b
          have hu_spec := hinv_spec b hb1 hb
          have hu1 : 1 ≤ u := hu_spec.1
          have hup : u < p := hu_spec.2.1
          have hbu : (b * u) % p = 1 := hu_spec.2.2
          let v : Int := (((b * u) / p : Nat) : Int)
          have hdet : (b : Int) * (u : Int) - v * (p : Int) = 1 := by
            have hdiv : p * ((b * u) / p) + (b * u) % p = b * u := Nat.div_add_mod (b * u) p
            rw [hbu] at hdiv
            have hdiv' : ((p * ((b * u) / p) + 1 : Nat) : Int) = ((b * u : Nat) : Int) :=
              congrArg (fun n : Nat => (n : Int)) hdiv
            rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.mul_comm (p : Int)] at hdiv'
            rw [← hdiv', Int.add_comm, Int.add_sub_cancel]; rfl
          have hmat : matMul (1, (b : Int), 0, (p : Int)) (frickeMat p) =
              matMul ((b : Int), v, (p : Int), (u : Int)) ((p : Int), -(u : Int), 0, (p : Int)) := by
            simp only [matMul, frickeMat, Prod.mk.injEq]
            refine ⟨by omega, ?_, by omega, ?_⟩
            · rw [Int.mul_neg (b : Int)]; omega
            · rw [Int.mul_neg (p : Int), Int.mul_comm (u : Int) (p : Int), Int.add_left_neg]
              omega
          rw [hmat, ← hslash_mul, hgamma0 (b : Int) v (p : Int) (u : Int) hdet ⟨1, (Int.mul_one _).symm⟩,
              hslash_smul, hcoeff_smul, hcoeff_shift (u : Int), hcoeff_f, mul_one]
          have humod : ((u : Int) % (p : Int)).toNat = u := by
            rw [Int.emod_eq_of_lt (by omega) (by omega)]
            rfl
          rw [humod, Nat.mod_eq_of_lt (by omega)]
      have hinv_uniq : ∀ x y z, 1 ≤ x → x < p → y < p → z < p →
          (x * y) % p = 1 → (x * z) % p = 1 → y = z := by
        intro x y z _ _ hyp hzp hy hz
        have h1 : (y * (x * z)) % p = y := by
          rw [Nat.mul_mod, hz, Nat.mul_one, Nat.mod_eq_of_lt hyp, Nat.mod_eq_of_lt hyp]
        have h2 : (z * (x * y)) % p = z := by
          rw [Nat.mul_mod, hy, Nat.mul_one, Nat.mod_eq_of_lt hzp, Nat.mod_eq_of_lt hzp]
        have heq : y * (x * z) = z * (x * y) := by
          rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc, Nat.mul_comm y z,
              ← Nat.mul_assoc, Nat.mul_comm x z, Nat.mul_assoc]
        rw [heq, h2] at h1
        exact h1.symm
      let σ : Nat → Nat := fun b => if b = 0 then 0 else p - invP b
      let τ : Nat → Nat := fun a => if a = 0 then 0 else invP (p - a)
      have hσ_lt : ∀ b, b < p → σ b < p := by
        intro b hb
        dsimp [σ]
        by_cases hb0 : b = 0
        · rw [if_pos hb0]; have := hp.1; omega
        · rw [if_neg hb0]
          have := (hinv_spec b (by omega) hb).1
          omega
      have hτ_lt : ∀ a, a < p → τ a < p := by
        intro a ha
        dsimp [τ]
        by_cases ha0 : a = 0
        · rw [if_pos ha0]; have := hp.1; omega
        · rw [if_neg ha0]
          exact (hinv_spec (p - a) (by omega) (by omega)).2.1
      have hστ : ∀ a, a < p → σ (τ a) = a := by
        intro a ha
        dsimp [σ, τ]
        by_cases ha0 : a = 0
        · simp [ha0]
        · rw [if_neg ha0]
          have hs := hinv_spec (p - a) (by omega) (by omega)
          rw [if_neg (by omega)]
          have hs2 := hinv_spec (invP (p - a)) hs.1 hs.2.1
          have heq : invP (invP (p - a)) = p - a :=
            hinv_uniq (invP (p - a)) _ (p - a) hs.1 hs.2.1 hs2.2.1 (by omega) hs2.2.2
              (by rw [Nat.mul_comm]; exact hs.2.2)
          rw [heq]; omega
      have hτσ : ∀ b, b < p → τ (σ b) = b := by
        intro b hb
        dsimp [σ, τ]
        by_cases hb0 : b = 0
        · simp [hb0]
        · rw [if_neg hb0]
          have hs := hinv_spec b (by omega) hb
          rw [if_neg (by omega)]
          have hsub : p - (p - invP b) = invP b := by omega
          rw [hsub]
          have hs2 := hinv_spec (invP b) hs.1 hs.2.1
          exact hinv_uniq (invP b) _ b hs.1 hs.2.1 hs2.2.1 hb hs2.2.2
            (by rw [Nat.mul_comm]; exact hs.2.2)
      rw [gaussSum, mul_sumRange]
      rw [← sumRange_bij p σ τ (fun a => χ (p - 1) * (χ a * ζ ^ a)) hσ_lt hτ_lt hστ hτσ]
      apply sumRange_congr
      intro b hb
      rw [hterm b hb]
      by_cases hb0 : b = 0
      · subst hb0
        simp [σ, hχ.2.1]
      · rw [if_neg hb0]
        have hb1 : 1 ≤ b := by omega
        have hσb : σ b = p - invP b := if_neg hb0
        rw [hσb, ← mul_assoc, ← hχ.2.2.2.1]
        congr 1
        have hup : invP b < p := (hinv_spec b hb1 hb).2.1
        have h1 : (p - 1) * (p - invP b) % p = invP b := by
          have hmul : (p - 1) * (p - invP b) = p * (p - 1 - invP b) + invP b := by
            have := hp.1
            rcases (⟨p - invP b - 1, by omega⟩ : ∃ r, p - invP b = r + 1) with ⟨r, hr⟩
            have hp1' : p - 1 = invP b + r := by omega
            have hp_eq : p = invP b + r + 1 := by omega
            have hsub : p - 1 - invP b = r := by omega
            rw [hsub, hr, hp1']
            have hmul2 : (invP b + r) * (r + 1) = (invP b + r + 1) * r + invP b := by
              simp [Nat.add_mul, Nat.mul_add]; omega
            rw [hmul2, ← hp_eq]
          rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hup]
        exact (char_mod_eq hχ ((p - 1) * (p - invP b))).symm.trans (congrArg χ h1) |>.symm
    rw [hsum_eq, ← mul_assoc] at h1
    exact h1.symm
  -- Part 3b: `a_p = p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ`
  have hap_eq : a_p = p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ := by
    have h1 := congrArg (· * conj lam_p) hap_lam
    rw [mul_assoc a_p, hlam_norm, mul_one] at h1
    rw [h1, mul_assoc (p_wt * χ (p - 1)), mul_comm (gaussSum p χ ζ), ← mul_assoc]
  -- Part 4: `a_p * conj a_p = (p : C) ^ (k - 1)`
  have hap_norm : a_p * conj a_p = (p : C) ^ (k - 1) := by
    have hχpm1 : χ (p - 1) * conj (χ (p - 1)) = 1 :=
      hχ.2.2.2.2.1 (p - 1) (by have := hp.1; omega) (by have := hp.1; omega)
    have hconj_ap : conj a_p = p_wt * conj (χ (p - 1)) * lam_p * conj (gaussSum p χ ζ) := by
      rw [hap_eq, hC.2.2.2.1, hC.2.2.2.1, hC.2.2.2.1, hpwt_conj, hC.2.2.2.2.2]
    calc a_p * conj a_p
        = (p_wt * χ (p - 1) * conj lam_p * gaussSum p χ ζ) *
            (p_wt * conj (χ (p - 1)) * lam_p * conj (gaussSum p χ ζ)) := by
          rw [hconj_ap, ← hap_eq]
      _ = (p_wt * p_wt) * (χ (p - 1) * conj (χ (p - 1))) * (lam_p * conj lam_p) *
            (gaussSum p χ ζ * conj (gaussSum p χ ζ)) := by
          have h2 : ∀ x y z w : C, (x * y) * (z * w) = (x * z) * (y * w) := fun x y z w => by
            rw [mul_assoc, ← mul_assoc y, mul_comm y z, mul_assoc, ← mul_assoc]
          rw [mul_assoc (p_wt * χ (p - 1)), mul_assoc (p_wt * conj (χ (p - 1))),
              h2, h2 p_wt (χ (p - 1)), h2 (conj lam_p) (gaussSum p χ ζ),
              mul_comm (conj lam_p) lam_p, ← mul_assoc]
      _ = p_wt * p_wt * (p : C) := by
          rw [hχpm1, hlam_norm, hg1, mul_one, mul_one]
      _ = (p : C) ^ (k - 1) := hpwt_sq
  exact ⟨hg1, hg2, hlam_norm, hap_lam, hap_eq, hap_norm⟩
