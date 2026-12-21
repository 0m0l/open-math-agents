import OMAReductions.R_oeis_a392116_R1_H1_R1_H2_R1

-- Step oeis-a392116.R1.H1.R1.H2.R1.H1: exact prime gaps of length 10*k for 19 <= k <= 250
-- Credit: @pankajarm
-- Uses Prime Gap List Project endpoints certified by Pocklington (p-1) and Morrison (p+1)
-- certificates in a 1-based binary heap tree, plus primorial gcd and Fermat base-2
-- compositeness checks for all interior odd integers.

namespace OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H1

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powModAux m fuel ((b * b) % m) (e / 2)
      (if e % 2 = 1 then (acc * b) % m else acc)

private def powMod (m a e : ℕ) : ℕ :=
  powModAux m 136 (a % m) e 1

private lemma powModAux_zmod (m ℓ : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
      ((powModAux m fuel b e acc : ℕ) : ZMod ℓ) = (acc : ZMod ℓ) * (b : ZMod ℓ) ^ e := by
  have hmod : ∀ x : ℕ, ((x % m : ℕ) : ZMod ℓ) = (x : ZMod ℓ) := by
    intro x
    obtain ⟨t, rfl⟩ := hℓ
    have heq : x = (x % (ℓ * t)) + ℓ * (t * (x / (ℓ * t))) := by
      have h := (Nat.mod_add_div x (ℓ * t)).symm
      linarith
    conv_rhs => rw [heq]
    push_cast
    simp
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by omega
    subst this
    simp [powModAux, hmod]
  | succ fuel ih =>
    intro b e acc he
    by_cases he0 : e = 0
    · subst he0
      simp [powModAux, hmod]
    · simp only [powModAux, he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      rw [ih _ _ _ hdiv]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, hmod, Nat.cast_mul]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        ring
      · simp only [hodd, ↓reduceIte, hmod, Nat.cast_mul]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]

private lemma powMod_zmod (m ℓ a e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 136) :
    ((powMod m a e : ℕ) : ZMod ℓ) = (a : ZMod ℓ) ^ e := by
  unfold powMod
  rw [powModAux_zmod m ℓ hℓ 136 (a % m) e 1 he]
  have hmod : ((a % m : ℕ) : ZMod ℓ) = (a : ZMod ℓ) := by
    obtain ⟨t, rfl⟩ := hℓ
    have heq : a = (a % (ℓ * t)) + ℓ * (t * (a / (ℓ * t))) := by
      have h := (Nat.mod_add_div a (ℓ * t)).symm
      linarith
    conv_rhs => rw [heq]
    push_cast
    simp
  simp [hmod]

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b => if b = 0 then a else gcdFuel fuel b (a % b)

private lemma dvd_gcdFuel : ∀ fuel a b d : ℕ, d ∣ a → d ∣ b → d ∣ gcdFuel fuel a b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ d _ _; exact dvd_zero d
  | succ fuel ih =>
    intro a b d hda hdb
    by_cases hb0 : b = 0
    · simp only [gcdFuel, hb0, ↓reduceIte]; exact hda
    · simp only [gcdFuel, hb0, ↓reduceIte]
      apply ih b (a % b) d hdb
      exact (Nat.dvd_mod_iff hdb).mpr hda

private lemma gcdFuel_dvd : ∀ fuel a b : ℕ, gcdFuel fuel a b ≠ 0 →
    gcdFuel fuel a b ∣ a ∧ gcdFuel fuel a b ∣ b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact (h rfl).elim
  | succ fuel ih =>
    intro a b hne
    by_cases hb0 : b = 0
    · subst hb0; simp [gcdFuel]
    · simp only [gcdFuel, hb0, ↓reduceIte] at hne ⊢
      obtain ⟨h1, h2⟩ := ih b (a % b) hne
      exact ⟨(Nat.dvd_mod_iff h1).mp h2, h1⟩

private lemma coprime_of_gcdFuel (fuel a b : ℕ) (h : gcdFuel fuel a b = 1) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one (h ▸ dvd_gcdFuel fuel a b (Nat.gcd a b) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

private structure Quad (ℓ D : ℕ) where
  re : ZMod ℓ
  im : ZMod ℓ
  deriving DecidableEq

private lemma Quad.ext {ℓ D : ℕ} {x y : Quad ℓ D} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance (ℓ D : ℕ) : Zero (Quad ℓ D) := ⟨⟨0, 0⟩⟩
private instance (ℓ D : ℕ) : One (Quad ℓ D) := ⟨⟨1, 0⟩⟩
private instance (ℓ D : ℕ) : Add (Quad ℓ D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance (ℓ D : ℕ) : Neg (Quad ℓ D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance (ℓ D : ℕ) : Mul (Quad ℓ D) :=
  ⟨fun x y => ⟨x.re * y.re + (D : ZMod ℓ) * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance (ℓ D : ℕ) : NatCast (Quad ℓ D) := ⟨fun n => ⟨n, 0⟩⟩
private instance (ℓ D : ℕ) : IntCast (Quad ℓ D) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] private lemma Quad.zero_re {ℓ D : ℕ} : (0 : Quad ℓ D).re = 0 := rfl
@[simp] private lemma Quad.zero_im {ℓ D : ℕ} : (0 : Quad ℓ D).im = 0 := rfl
@[simp] private lemma Quad.one_re {ℓ D : ℕ} : (1 : Quad ℓ D).re = 1 := rfl
@[simp] private lemma Quad.one_im {ℓ D : ℕ} : (1 : Quad ℓ D).im = 0 := rfl
@[simp] private lemma Quad.add_re {ℓ D : ℕ} (x y : Quad ℓ D) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma Quad.add_im {ℓ D : ℕ} (x y : Quad ℓ D) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma Quad.neg_re {ℓ D : ℕ} (x : Quad ℓ D) : (-x).re = -x.re := rfl
@[simp] private lemma Quad.neg_im {ℓ D : ℕ} (x : Quad ℓ D) : (-x).im = -x.im := rfl
@[simp] private lemma Quad.mul_re {ℓ D : ℕ} (x y : Quad ℓ D) :
    (x * y).re = x.re * y.re + (D : ZMod ℓ) * x.im * y.im := rfl
@[simp] private lemma Quad.mul_im {ℓ D : ℕ} (x y : Quad ℓ D) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] private lemma Quad.natCast_re {ℓ D : ℕ} (n : ℕ) : (n : Quad ℓ D).re = n := rfl
@[simp] private lemma Quad.natCast_im {ℓ D : ℕ} (n : ℕ) : (n : Quad ℓ D).im = 0 := rfl
@[simp] private lemma Quad.intCast_re {ℓ D : ℕ} (n : ℤ) : (n : Quad ℓ D).re = n := rfl
@[simp] private lemma Quad.intCast_im {ℓ D : ℕ} (n : ℤ) : (n : Quad ℓ D).im = 0 := rfl

private instance (ℓ D : ℕ) : CommRing (Quad ℓ D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Quad.ext (by simp [add_assoc]) (by simp [add_assoc])
  zero_add a := Quad.ext (by simp) (by simp)
  add_zero a := Quad.ext (by simp) (by simp)
  add_comm a b := Quad.ext (by simp [add_comm]) (by simp [add_comm])
  neg_add_cancel a := Quad.ext (by simp) (by simp)
  mul_assoc a b c := Quad.ext (by simp; ring) (by simp; ring)
  one_mul a := Quad.ext (by simp) (by simp)
  mul_one a := Quad.ext (by simp) (by simp)
  mul_comm a b := Quad.ext (by simp; ring) (by simp; ring)
  left_distrib a b c := Quad.ext (by simp; ring) (by simp; ring)
  right_distrib a b c := Quad.ext (by simp; ring) (by simp; ring)
  zero_mul a := Quad.ext (by simp) (by simp)
  mul_zero a := Quad.ext (by simp) (by simp)
  natCast_zero := Quad.ext (by simp) (by simp)
  natCast_succ n := Quad.ext (by simp) (by simp)
  intCast_ofNat n := Quad.ext (by simp) (by simp)
  intCast_negSucc n := Quad.ext (by simp [Int.cast_negSucc]) (by simp)

private lemma charP_quad (ℓ D : ℕ) [NeZero ℓ] : CharP (Quad ℓ D) ℓ := by
  constructor
  intro n
  constructor
  · intro h
    have hre : (n : ZMod ℓ) = 0 := congrArg Quad.re h
    exact (ZMod.natCast_eq_zero_iff n ℓ).mp hre
  · intro h
    apply Quad.ext
    · exact (ZMod.natCast_eq_zero_iff n ℓ).mpr h
    · rfl

private def qMul (m D : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * (x.2 * y.2 % m)) % m, (x.1 * y.2 + x.2 * y.1) % m)

private def qPowAux (m D : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => (acc.1 % m, acc.2 % m)
  | fuel + 1, b, e, acc =>
    if e = 0 then (acc.1 % m, acc.2 % m)
    else qPowAux m D fuel (qMul m D b b) (e / 2)
      (if e % 2 = 1 then qMul m D acc b else acc)

private def qPow (m D a b e : ℕ) : ℕ × ℕ :=
  qPowAux m D 136 (a % m, b % m) e (1, 0)

private def toQuad (ℓ D : ℕ) (x : ℕ × ℕ) : Quad ℓ D :=
  ⟨(x.1 : ZMod ℓ), (x.2 : ZMod ℓ)⟩

private lemma qMul_toQuad (m ℓ D : ℕ) (hℓ : ℓ ∣ m) (x y : ℕ × ℕ) :
    toQuad ℓ D (qMul m D x y) = toQuad ℓ D x * toQuad ℓ D y := by
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  apply Quad.ext
  · change (((x.1 * y.1 + D * (x.2 * y.2 % m)) % m : ℕ) : ZMod ℓ) =
      (x.1 : ZMod ℓ) * (y.1 : ZMod ℓ) + (D : ZMod ℓ) * (x.2 : ZMod ℓ) * (y.2 : ZMod ℓ)
    rw [hmod]; push_cast; rw [hmod]; push_cast; ring
  · change (((x.1 * y.2 + x.2 * y.1) % m : ℕ) : ZMod ℓ) =
      (x.1 : ZMod ℓ) * (y.2 : ZMod ℓ) + (x.2 : ZMod ℓ) * (y.1 : ZMod ℓ)
    rw [hmod]; push_cast; ring

private lemma qPowAux_toQuad (m ℓ D : ℕ) (hℓ : ℓ ∣ m) :
    ∀ fuel b e acc, e < 2 ^ fuel →
      toQuad ℓ D (qPowAux m D fuel b e acc) = toQuad ℓ D acc * (toQuad ℓ D b) ^ e := by
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by omega
    subst this
    apply Quad.ext <;> simp [qPowAux, toQuad, hmod]
  | succ fuel ih =>
    intro b e acc he
    by_cases he0 : e = 0
    · subst he0
      apply Quad.ext <;> simp [qPowAux, toQuad, hmod]
    · simp only [qPowAux, he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      rw [ih _ _ _ hdiv, qMul_toQuad m ℓ D hℓ]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, qMul_toQuad m ℓ D hℓ]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        ring
      · simp only [hodd, ↓reduceIte]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]

private lemma qPow_toQuad (m ℓ D a b e : ℕ) (hℓ : ℓ ∣ m) (he : e < 2 ^ 136) :
    toQuad ℓ D (qPow m D a b e) = (⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ : Quad ℓ D) ^ e := by
  unfold qPow
  rw [qPowAux_toQuad m ℓ D hℓ 136 (a % m, b % m) e (1, 0) he]
  have h1 : toQuad ℓ D (1, 0) = 1 := Quad.ext (by simp [toQuad]) (by simp [toQuad])
  have hmod : ∀ u : ℕ, ((u % m : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u
    obtain ⟨t, rfl⟩ := hℓ
    have heq : u = (u % (ℓ * t)) + ℓ * (t * (u / (ℓ * t))) := by
      have h := (Nat.mod_add_div u (ℓ * t)).symm; linarith
    conv_rhs => rw [heq]
    push_cast; simp
  have h2 : toQuad ℓ D (a % m, b % m) = ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩ :=
    Quad.ext (hmod a) (hmod b)
  rw [h1, h2, one_mul]

private lemma quad_order_bound {ℓ D : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ % 2 = 1)
    (hD : Nat.Coprime D ℓ) (α : Quad ℓ D) (hnorm : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1) :
    α ^ (ℓ - 1) = 1 ∨ α ^ (ℓ + 1) = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : CharP (Quad ℓ D) ℓ := charP_quad ℓ D
  have hsplit : α = ⟨α.re, 0⟩ + ⟨0, α.im⟩ := Quad.ext (by simp) (by simp)
  have hpow : α ^ ℓ = ⟨α.re, 0⟩ ^ ℓ + ⟨0, α.im⟩ ^ ℓ := by
    conv_lhs => rw [hsplit]
    exact add_pow_char _ _ ℓ
  have hre_pow : (⟨α.re, 0⟩ : Quad ℓ D) ^ ℓ = ⟨α.re, 0⟩ := by
    have hgen : ∀ k : ℕ, (⟨α.re, 0⟩ : Quad ℓ D) ^ k = ⟨α.re ^ k, 0⟩ := by
      intro k; induction k with
      | zero => exact Quad.ext (by simp) (by simp)
      | succ k ih =>
        rw [pow_succ, ih]; apply Quad.ext <;> [simp [pow_succ]; simp]
    rw [hgen ℓ, ZMod.pow_card]
  have him_pow : (⟨0, α.im⟩ : Quad ℓ D) ^ ℓ = ⟨0, α.im * (D : ZMod ℓ) ^ ((ℓ - 1) / 2)⟩ := by
    have hsq : (⟨0, α.im⟩ : Quad ℓ D) ^ 2 = ⟨(D : ZMod ℓ) * α.im ^ 2, 0⟩ := by
      rw [pow_two]; apply Quad.ext
      · simp [pow_two]; ring
      · simp
    have hgen : ∀ k : ℕ, (⟨(D : ZMod ℓ) * α.im ^ 2, 0⟩ : Quad ℓ D) ^ k =
        ⟨((D : ZMod ℓ) * α.im ^ 2) ^ k, 0⟩ := by
      intro k; induction k with
      | zero => exact Quad.ext (by simp) (by simp)
      | succ k ih =>
        rw [pow_succ, ih]; apply Quad.ext <;> [simp [pow_succ]; simp]
    have heq : ℓ = 2 * ((ℓ - 1) / 2) + 1 := by omega
    have hpow' : (⟨0, α.im⟩ : Quad ℓ D) ^ ℓ = (⟨0, α.im⟩ : Quad ℓ D) ^ (2 * ((ℓ - 1) / 2) + 1) :=
      congrArg (fun n => (⟨0, α.im⟩ : Quad ℓ D) ^ n) heq
    rw [hpow', pow_succ, pow_mul, hsq, hgen]
    apply Quad.ext
    · simp
    · simp only [Quad.mul_im, mul_pow, ← pow_mul, mul_zero, add_zero]
      rw [mul_assoc, ← pow_succ, ← heq, ZMod.pow_card, mul_comm]
  have hDne : (D : ZMod ℓ) ≠ 0 := by
    intro h0
    have hd : ℓ ∣ D := (ZMod.natCast_eq_zero_iff D ℓ).mp h0
    have : ℓ ∣ 1 := by
      rw [← hD.gcd_eq_one]
      exact Nat.dvd_gcd hd (dvd_refl ℓ)
    exact hℓ.not_dvd_one this
  have hDsq : ((D : ZMod ℓ) ^ ((ℓ - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (ℓ - 1) / 2 * 2 = ℓ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne
  have hconj : α * ⟨α.re, -α.im⟩ = 1 := by
    apply Quad.ext
    · change α.re * α.re + (D : ZMod ℓ) * α.im * (-α.im) = 1
      rw [← hnorm]; ring
    · change α.re * (-α.im) + α.im * α.re = 0
      ring
  have hαℓ : α ^ ℓ = ⟨α.re, α.im * (D : ZMod ℓ) ^ ((ℓ - 1) / 2)⟩ := by
    rw [hpow, hre_pow, him_pow]
    apply Quad.ext <;> simp
  rcases sq_eq_one_iff.mp hDsq with h1 | hm1
  · left
    rw [h1, mul_one] at hαℓ
    have hmul := congrArg (· * ⟨α.re, -α.im⟩) hαℓ
    have h1' : α ^ ℓ = α ^ (ℓ - 1) * α := by
      rw [← pow_succ, Nat.sub_add_cancel hℓ.pos]
    rw [h1', mul_assoc, hconj, mul_one] at hmul
    simpa [hconj] using hmul
  · right
    rw [hm1, mul_neg_one] at hαℓ
    rw [pow_succ, hαℓ]
    rw [mul_comm]
    exact hconj

private def facProd : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, _, e) :: rest => q ^ e * facProd rest

private lemma dvd_facProd_mem (q : ℕ) (hq : q.Prime) :
    ∀ fac : List (ℕ × ℕ × ℕ), (∀ x ∈ fac, x.1.Prime) → q ∣ facProd fac →
      ∃ j e, (q, j, e) ∈ fac := by
  intro fac
  induction fac with
  | nil =>
    intro _ hd
    simp only [facProd, Nat.dvd_one] at hd
    exact (hq.ne_one hd).elim
  | cons x rest ih =>
    rcases x with ⟨r, j, e⟩
    intro hall hd
    simp only [facProd] at hd
    rcases hq.dvd_mul.mp hd with hpow | hrest
    · have hrp : r.Prime := hall (r, j, e) List.mem_cons_self
      have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hpow)
      subst hqr
      exact ⟨j, e, List.mem_cons_self⟩
    · obtain ⟨j', e', hmem⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hrest
      exact ⟨j', e', List.mem_cons_of_mem _ hmem⟩

private lemma factor_dvd_order {M : Type*} [Monoid M] (α : M) (N F : ℕ)
    (hN : 0 < N) (hF : 0 < F) (hFN : F ∣ N)
    (hpow : α ^ N = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ F → α ^ (N / q) ≠ 1) :
    F ∣ orderOf α := by
  have hdN : orderOf α ∣ N := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have hdpos : 0 < orderOf α := Nat.pos_of_dvd_of_pos hdN hN
  rw [← Nat.factorization_le_iff_dvd hF.ne' hdpos.ne']
  intro q
  by_cases hqF : q ∣ F
  · by_cases hqp : q.Prime
    · have hqN : q ∣ N := hqF.trans hFN
      have hle : F.factorization q ≤ N.factorization q :=
        (Nat.factorization_le_iff_dvd hF.ne' hN.ne').mpr hFN q
      have hge : N.factorization q ≤ (orderOf α).factorization q := by
        by_contra! hlt
        have hd_dvd : orderOf α ∣ N / q := by
          rw [← Nat.factorization_le_iff_dvd hdpos.ne' (Nat.div_pos (Nat.le_of_dvd hN hqN) hqp.pos).ne']
          intro r
          rw [Nat.factorization_div hqN]
          simp only [Finsupp.tsub_apply, hqp.factorization, Finsupp.single_apply]
          by_cases hr : r = q
          · subst hr; simp; omega
          · simp [Ne.symm hr]; exact (Nat.factorization_le_iff_dvd hdpos.ne' hN.ne').mpr hdN r
        exact hdiv q hqp hqF (orderOf_dvd_iff_pow_eq_one.mp hd_dvd)
      exact hle.trans hge
    · rw [Nat.factorization_eq_zero_of_not_prime F hqp]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_dvd hqF]
    exact Nat.zero_le _

private lemma pocklington_prime (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hplt : p + 1 < 2 ^ 136)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p - 1) % facProd fac = 0)
    (hFsq : p < facProd fac * facProd fac)
    (hpow : powMod p a (p - 1) = 1)
    (hcop : ∀ x ∈ fac, gcdFuel 250 ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1) :
    p.Prime := by
  by_contra hnp
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have ha1 : (a : ZMod ℓ) ^ (p - 1) = 1 := by
    rw [← powMod_zmod p ℓ a (p - 1) hℓd (by omega), hpow]; simp
  have hane : (a : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at ha1
    exact zero_ne_one ha1
  have haℓ : (a : ZMod ℓ) ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hane
  have hFpos : 0 < facProd fac := by
    by_contra! h0
    have h0' : facProd fac = 0 := by omega
    rw [h0'] at hFsq
    norm_num at hFsq
  have hFd : facProd fac ∣ orderOf (a : ZMod ℓ) := by
    apply factor_dvd_order (a : ZMod ℓ) (p - 1) (facProd fac) (by omega) hFpos
      (Nat.dvd_of_mod_eq_zero hFdvd) ha1
    intro q hqp hqF heq
    obtain ⟨j, e, hmem⟩ := dvd_facProd_mem q hqp fac hall hqF
    have hcop' := coprime_of_gcdFuel _ _ _ (hcop (q, j, e) hmem)
    have hpm : ((powMod p a ((p - 1) / q) : ℕ) : ZMod ℓ) = 1 := by
      rw [powMod_zmod p ℓ a ((p - 1) / q) hℓd (by have := Nat.div_le_self (p - 1) q; omega)]
      exact heq
    have h0 : (((powMod p a ((p - 1) / q) + p - 1) % p : ℕ) : ZMod ℓ) = 0 := by
      have hmod : ∀ u : ℕ, ((u % p : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
        intro u; obtain ⟨t, ht⟩ := hℓd
        have heq' : u = (u % p) + ℓ * (t * (u / p)) := by
          calc u = u % p + p * (u / p) := (Nat.mod_add_div u p).symm
            _ = u % p + (ℓ * t) * (u / p) := by rw [ht]
            _ = u % p + ℓ * (t * (u / p)) := by ring
        conv_rhs => rw [heq']
        push_cast; simp
      rw [hmod]
      have hge1 : 1 ≤ powMod p a ((p - 1) / q) + p := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, hpm, (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓd]
      ring
    have hℓdvd : ℓ ∣ (powMod p a ((p - 1) / q) + p - 1) % p :=
      (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
    have : ℓ ∣ 1 := by
      rw [← hcop'.gcd_eq_one]
      exact Nat.dvd_gcd hℓdvd hℓd
    exact hℓp.not_dvd_one this
  have hd_le : orderOf (a : ZMod ℓ) ≤ ℓ - 1 :=
    Nat.le_of_dvd (by have := hℓp.two_le; omega) (orderOf_dvd_iff_pow_eq_one.mpr haℓ)
  have hF_le : facProd fac ≤ ℓ - 1 :=
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr haℓ) (by have := hℓp.two_le; omega)) hFd).trans hd_le
  have : facProd fac * facProd fac ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma morrison_prime (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))
    (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (hplt : p + 1 < 2 ^ 136)
    (hall : ∀ x ∈ fac, x.1.Prime)
    (hFdvd : (p + 1) % facProd fac = 0)
    (hFsq : p < (facProd fac - 1) * (facProd fac - 1))
    (hDcop : gcdFuel 250 D p = 1)
    (hnorm : (a * a) % p = (1 + D * (b * b % p)) % p)
    (hpow : qPow p D a b (p + 1) = (1, 0))
    (hcop : ∀ x ∈ fac,
      let xy := qPow p D a b ((p + 1) / x.1)
      gcdFuel 250 ((xy.1 + p - 1) % p) p = 1 ∨ gcdFuel 250 xy.2 p = 1) :
    p.Prime := by
  by_contra hnp
  let ℓ := p.minFac
  have hℓp : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓd : ℓ ∣ p := Nat.minFac_dvd p
  have hℓsq : ℓ * ℓ ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hℓodd : ℓ % 2 = 1 := by
    by_contra he
    have h2ℓ : 2 ∣ ℓ := Nat.dvd_of_mod_eq_zero (by omega)
    have h2p : 2 ∣ p := h2ℓ.trans hℓd
    omega
  have hDℓ : Nat.Coprime D ℓ :=
    Nat.Coprime.coprime_dvd_right hℓd (coprime_of_gcdFuel _ _ _ hDcop)
  let α : Quad ℓ D := ⟨(a : ZMod ℓ), (b : ZMod ℓ)⟩
  have hmod : ∀ u : ℕ, ((u % p : ℕ) : ZMod ℓ) = (u : ZMod ℓ) := by
    intro u; obtain ⟨t, ht⟩ := hℓd
    have heq' : u = (u % p) + ℓ * (t * (u / p)) := by
      calc u = u % p + p * (u / p) := (Nat.mod_add_div u p).symm
        _ = u % p + (ℓ * t) * (u / p) := by rw [ht]
        _ = u % p + ℓ * (t * (u / p)) := by ring
    conv_rhs => rw [heq']
    push_cast; simp
  have hnorm' : α.re ^ 2 - (D : ZMod ℓ) * α.im ^ 2 = 1 := by
    have h := congrArg (fun u : ℕ => (u : ZMod ℓ)) hnorm
    rw [hmod, hmod] at h
    push_cast at h
    rw [hmod] at h
    push_cast at h
    change (a : ZMod ℓ) ^ 2 - (D : ZMod ℓ) * (b : ZMod ℓ) ^ 2 = 1
    linear_combination h
  have hα1 : α ^ (p + 1) = 1 := by
    have h := qPow_toQuad p ℓ D a b (p + 1) hℓd hplt
    rw [hpow] at h
    rw [← h]
    exact Quad.ext (by simp [toQuad]) (by simp [toQuad])
  have hFpos : 0 < facProd fac := by
    by_contra! h0
    have h0' : facProd fac = 0 := by omega
    rw [h0'] at hFsq
    norm_num at hFsq
  have hFd : facProd fac ∣ orderOf α := by
    apply factor_dvd_order α (p + 1) (facProd fac) (by omega) hFpos
      (Nat.dvd_of_mod_eq_zero hFdvd) hα1
    intro q hqp hqF heq
    obtain ⟨j, e, hmem⟩ := dvd_facProd_mem q hqp fac hall hqF
    have hlt' : (p + 1) / q < 2 ^ 136 := (Nat.div_le_self _ _).trans_lt hplt
    have hqp' := qPow_toQuad p ℓ D a b ((p + 1) / q) hℓd hlt'
    change toQuad ℓ D (qPow p D a b ((p + 1) / q)) = α ^ ((p + 1) / q) at hqp'
    rw [heq] at hqp'
    have hre1 : ((qPow p D a b ((p + 1) / q)).1 : ZMod ℓ) = 1 := congrArg Quad.re hqp'
    have him0 : ((qPow p D a b ((p + 1) / q)).2 : ZMod ℓ) = 0 := congrArg Quad.im hqp'
    rcases hcop (q, j, e) hmem with hc1 | hc2
    · have hcop' := coprime_of_gcdFuel _ _ _ hc1
      have h0 : ((((qPow p D a b ((p + 1) / q)).1 + p - 1) % p : ℕ) : ZMod ℓ) = 0 := by
        rw [hmod, Nat.cast_sub (by omega), Nat.cast_add, hre1, (ZMod.natCast_eq_zero_iff p ℓ).mpr hℓd]
        ring
      have hℓdvd : ℓ ∣ ((qPow p D a b ((p + 1) / q)).1 + p - 1) % p :=
        (ZMod.natCast_eq_zero_iff _ ℓ).mp h0
      have : ℓ ∣ 1 := by rw [← hcop'.gcd_eq_one]; exact Nat.dvd_gcd hℓdvd hℓd
      exact hℓp.not_dvd_one this
    · have hcop' := coprime_of_gcdFuel _ _ _ hc2
      have hℓdvd : ℓ ∣ (qPow p D a b ((p + 1) / q)).2 := (ZMod.natCast_eq_zero_iff _ ℓ).mp him0
      have : ℓ ∣ 1 := by rw [← hcop'.gcd_eq_one]; exact Nat.dvd_gcd hℓdvd hℓd
      exact hℓp.not_dvd_one this
  have hord_le : orderOf α ≤ ℓ + 1 := by
    rcases quad_order_bound hℓp hℓodd hDℓ α hnorm' with hm | hp'
    · exact (Nat.le_of_dvd (by have := hℓp.two_le; omega) (orderOf_dvd_iff_pow_eq_one.mpr hm)).trans (by omega)
    · exact Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr hp')
  have hord_pos : 0 < orderOf α :=
    Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr hα1) (by omega)
  have hF_le : facProd fac ≤ ℓ + 1 := (Nat.le_of_dvd hord_pos hFd).trans hord_le
  have : (facProd fac - 1) * (facProd fac - 1) ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)
  omega

private def smallPrime (q : ℕ) : Bool :=
  if q < 2 then false
  else if q = 2 then true
  else if q % 2 = 0 then false
  else (List.range 49).all (fun i =>
    let d := 2 * i + 3
    decide (q < d * d) || decide (q % d ≠ 0))

private lemma smallPrime_sound (q : ℕ) (hq : q < 10000) (h : smallPrime q = true) : q.Prime := by
  unfold smallPrime at h
  by_cases hlt : q < 2
  · simp [hlt] at h
  by_cases h2 : q = 2
  · subst h2; exact Nat.prime_two
  by_cases heven : q % 2 = 0
  · simp [hlt, h2, heven] at h
  simp only [hlt, h2, heven, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  let m := q.minFac
  have hm_dvd : m ∣ q := Nat.minFac_dvd q
  have hm_prime : m.Prime := Nat.minFac_prime (by omega)
  have hm_sq : m * m ≤ q := by simpa [sq, m] using Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt100 : m < 100 := by
    by_contra! hm100
    have : 100 * 100 ≤ m * m := Nat.mul_le_mul hm100 hm100
    omega
  have hm_odd : m % 2 = 1 := by
    by_contra hme
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2q : 2 ∣ q := h2m.trans hm_dvd
    omega
  have hm_ge3 : 3 ≤ m := by have := hm_prime.two_le; omega
  have hi_mem : (m - 3) / 2 ∈ List.range 49 := List.mem_range.mpr (by omega)
  have hcheck := h ((m - 3) / 2) hi_mem
  have hm_eq : 2 * ((m - 3) / 2) + 3 = m := by omega
  rw [hm_eq] at hcheck
  rcases hcheck with hbig | hndvd
  · omega
  · exact hndvd (Nat.mod_eq_zero_of_dvd hm_dvd)

private inductive NTree
  | leaf
  | node (v : ℕ) (l r : NTree)

private def NTree.getAux : ℕ → NTree → ℕ → ℕ
  | 0, _, _ => 0
  | _, .leaf, _ => 0
  | fuel + 1, .node v l r, idx =>
    if idx ≤ 1 then v
    else if idx % 2 = 0 then l.getAux fuel (idx / 2)
    else r.getAux fuel (idx / 2)

private def certTree : NTree := (.node 359633 (.node 142414669 (.node 142414859 (.node 23029 (.node 563413 (.node 424547 (.node 8605261447 (.node 27237101 (.node 5434421 (.node 2624130230291 (.node 198673619928101 .leaf .leaf) (.node 31307166451381794253039197823141856017 .leaf .leaf)) (.node 18361375334787046697 (.node 100000000000000076614903019112737 .leaf .leaf) .leaf)) (.node 38593 (.node 3100208729310593 (.node 3505313001028065549491294009 .leaf .leaf) (.node 1541471 .leaf .leaf)) (.node 6830398939865723 (.node 52081 .leaf .leaf) .leaf))) (.node 451842023 (.node 2441387599467679 (.node 301148021441 (.node 14823827588821483 .leaf .leaf) (.node 2876112311 .leaf .leaf)) (.node 9000086373754268790523 (.node 3874547 .leaf .leaf) .leaf)) (.node 187843 (.node 16952841674089991773 (.node 35983 .leaf .leaf) .leaf) (.node 1023133 (.node 8412123494621418000037703244464647009 .leaf .leaf) .leaf)))) (.node 98276144503 (.node 35911 (.node 602759 (.node 330839 (.node 11169541 .leaf .leaf) (.node 11641998175574381 .leaf .leaf)) (.node 103742941305470708849 (.node 415434063767 .leaf .leaf) .leaf)) (.node 24873160697653789 (.node 9984196949838015461 (.node 6143823645208796405401 .leaf .leaf) .leaf) (.node 32887 (.node 100000000000000053287870990305823 .leaf .leaf) .leaf))) (.node 82385435331799 (.node 11731 (.node 1139675657 (.node 156449177 .leaf .leaf) (.node 392406959294197 .leaf .leaf)) (.node 468641 (.node 331651 .leaf .leaf) .leaf)) (.node 5870759 (.node 221469992287 (.node 132887 .leaf .leaf) .leaf) (.node 74843 (.node 2087993 .leaf .leaf) .leaf))))) (.node 96181 (.node 23323809121 (.node 2209016910131 (.node 98103148488893 (.node 38851387948831 (.node 1026924141017303 .leaf .leaf) (.node 6432010186624466331038087741770306423 .leaf .leaf)) (.node 92489057256472964063 (.node 79000000000335532772286632243 .leaf .leaf) .leaf)) (.node 65309 (.node 1031501833130244653 (.node 1063314467 .leaf .leaf) .leaf) (.node 87041 (.node 2534420183 .leaf .leaf) .leaf))) (.node 5120731250857 (.node 277900416101807 (.node 2980707563031239653 (.node 6670605040015867559498342513 .leaf .leaf) (.node 7444383659 .leaf .leaf)) (.node 4501844602261 (.node 100811 .leaf .leaf) .leaf)) (.node 9891267389 (.node 2735809 (.node 3868756121455864326067691 .leaf .leaf) .leaf) (.node 4301894477035543 (.node 1438572075314115869 .leaf .leaf) .leaf)))) (.node 241727939 (.node 20761252261751 (.node 497067290087413 (.node 733214931813155339 (.node 79000000000070617457785681219 .leaf .leaf) (.node 2374517 .leaf .leaf)) (.node 12487 (.node 115693 .leaf .leaf) .leaf)) (.node 2729569 (.node 7341904723 (.node 101531 .leaf .leaf) .leaf) (.node 2487021973 (.node 914131 .leaf .leaf) .leaf))) (.node 7641338611 (.node 9438544090486829 (.node 1742731 (.node 79000000000038834910586313113 .leaf .leaf) (.node 950231 .leaf .leaf)) (.node 92503546417588592227 (.node 24596714419 .leaf .leaf) .leaf)) (.node 79017505670476643 (.node 25942632032312851987 (.node 1325867 .leaf .leaf) .leaf) (.node 123988171 (.node 222389 .leaf .leaf) .leaf)))))) (.node 607010323 (.node 76667 (.node 20068818557 (.node 660949 (.node 182505833 (.node 68263703 (.node 79000000000003679377069858799 .leaf .leaf) (.node 6432010186624466331038087741770304033 .leaf .leaf)) (.node 14387 (.node 796589772968441299 .leaf .leaf) .leaf)) (.node 22003 (.node 324339923543 (.node 29045119029002190435029782709 .leaf .leaf) (.node 1090031 .leaf .leaf)) (.node 77371252463983183081813531 (.node 100000000000000112868049569467039 .leaf .leaf) .leaf))) (.node 22099408494481 (.node 5352419 (.node 5930219119987 (.node 4707737 .leaf .leaf) (.node 28669 .leaf .leaf)) (.node 39753026000841430736202739 (.node 185813 .leaf .leaf) .leaf)) (.node 50393998281636679 (.node 192505273 (.node 921317734844415197 .leaf .leaf) .leaf) (.node 5050849 (.node 5481974977368233164313346785977 .leaf .leaf) .leaf)))) (.node 250964194601 (.node 19202647 (.node 486258341004883 (.node 103657 (.node 5573553290419781 .leaf .leaf) (.node 33049839717520762181371449671 .leaf .leaf)) (.node 2482446074309 (.node 32623937 .leaf .leaf) .leaf)) (.node 169373 (.node 4606937813294066377 (.node 233727810653311761240664697 .leaf .leaf) .leaf) (.node 36809 (.node 1264694971 .leaf .leaf) .leaf))) (.node 14998144209049 (.node 3877048405466683 (.node 63737 (.node 15780007 .leaf .leaf) (.node 17337000068398191082523 .leaf .leaf)) (.node 726476425867 (.node 90749 .leaf .leaf) .leaf)) (.node 54151 (.node 12923 (.node 79000000000365876433603084229 .leaf .leaf) .leaf) (.node 622337118707239085237867807 (.node 1749523552473011644756231433 .leaf .leaf) .leaf))))) (.node 575235637 (.node 85513231 (.node 2205492372901 (.node 471911699384963 (.node 117539 (.node 22409 .leaf .leaf) (.node 6432010186624466331037890175626823123 .leaf .leaf)) (.node 120742393985450085733 (.node 615539 .leaf .leaf) .leaf)) (.node 66047 (.node 3431657795858379403 (.node 2114977 .leaf .leaf) .leaf) (.node 37097 (.node 50201521 .leaf .leaf) .leaf))) (.node 47137733786531 (.node 50129 (.node 1141041866384834423 (.node 79000000000235471303514702281 .leaf .leaf) (.node 2101907 .leaf .leaf)) (.node 875324147 (.node 100000000000000010361619563530269 .leaf .leaf) .leaf)) (.node 96547415652697 (.node 7562321651334730711 (.node 541579 .leaf .leaf) .leaf) (.node 706537487 (.node 17851 .leaf .leaf) .leaf)))) (.node 11113 (.node 5368229 (.node 245333189369 (.node 237689 (.node 10429 .leaf .leaf) (.node 36631192303317663637 .leaf .leaf)) (.node 152270002826503 (.node 142157 .leaf .leaf) .leaf)) (.node 15114558265245851 (.node 27356657191 (.node 79000000000368551475082873739 .leaf .leaf) .leaf) (.node 23103452447 (.node 85982514713000000011868153514721 .leaf .leaf) .leaf))) (.node 24179270588173 (.node 10979 (.node 23173 (.node 416678129132669 .leaf .leaf) (.node 4627549 .leaf .leaf)) (.node 1800001220666271129007 (.node 441565396659455713 .leaf .leaf) .leaf)) (.node 32143 (.node 173320138799688143 (.node 3670908023141686013 .leaf .leaf) .leaf) (.node 3637087 (.node 16141 .leaf .leaf) .leaf))))))) (.node 20831323 (.node 607010093 (.node 157365511 (.node 16808773277 (.node 72596651 (.node 72754125472709 (.node 181042197317797601 (.node 9996902012084543 .leaf .leaf) (.node 8300671892446963889551 .leaf .leaf)) (.node 72862600534869239 (.node 187433 .leaf .leaf) .leaf)) (.node 37458851161691 (.node 402342697 (.node 216806917916557 .leaf .leaf) (.node 42597010988787658361804544707969 .leaf .leaf)) (.node 13927643 (.node 45724243955473 .leaf .leaf) .leaf))) (.node 9344093036281 (.node 844893392671019 (.node 3623845327 (.node 998138369 .leaf .leaf) (.node 50339458659237281 .leaf .leaf)) (.node 22321487 (.node 3215832016039 .leaf .leaf) .leaf)) (.node 8398999713605933 (.node 13571641 (.node 100000000000000029058658308652507 .leaf .leaf) .leaf) (.node 57450082193833727 (.node 539960959857827 .leaf .leaf) .leaf)))) (.node 82490815543 (.node 34356446503 (.node 69447659 (.node 51233239 (.node 106217 .leaf .leaf) (.node 533204849 .leaf .leaf)) (.node 48186815362225632199 (.node 1177254439 .leaf .leaf) .leaf)) (.node 21739 (.node 2195871217013377 (.node 195967504783 .leaf .leaf) .leaf) (.node 26080213 (.node 34961 .leaf .leaf) .leaf))) (.node 67478119 (.node 44507791 (.node 37879 (.node 8051230000019922137852468729 .leaf .leaf) (.node 651139 .leaf .leaf)) (.node 4601311025550610228138711 (.node 68519769988639 .leaf .leaf) .leaf)) (.node 972469 (.node 86154163297 (.node 559483 .leaf .leaf) .leaf) (.node 133943335884608261113 (.node 12421 .leaf .leaf) .leaf))))) (.node 6098051 (.node 2298869 (.node 3329657 (.node 214198375529233 (.node 467250693994589711 (.node 12517 .leaf .leaf) (.node 165203531 .leaf .leaf)) (.node 82823938019 (.node 37843979 .leaf .leaf) .leaf)) (.node 517067 (.node 3492657661005161107 (.node 55771475305073261 .leaf .leaf) .leaf) (.node 41294099532929 (.node 100000000000000106004135704655013 .leaf .leaf) .leaf))) (.node 103919 (.node 3346735005760637 (.node 1141041866384833123 (.node 3795511 .leaf .leaf) (.node 33925538550971384201 .leaf .leaf)) (.node 1033098528250897 (.node 3872741757885535955729 .leaf .leaf) .leaf)) (.node 145721 (.node 4248131 (.node 79000000000128749538302252321 .leaf .leaf) .leaf) (.node 42257 (.node 1427952499 .leaf .leaf) .leaf)))) (.node 21992705927 (.node 3062999 (.node 23208931 (.node 542411771944351871 (.node 254831 .leaf .leaf) (.node 547227594848350056025572717589 .leaf .leaf)) (.node 87953146031629255873 (.node 56552839613449 .leaf .leaf) .leaf)) (.node 45801691712863 (.node 9808299410025811151 (.node 12829 .leaf .leaf) .leaf) (.node 40138443717727 (.node 1070197 .leaf .leaf) .leaf))) (.node 111113196467011 (.node 343543 (.node 55846644397 (.node 152302583 .leaf .leaf) (.node 2787830021 .leaf .leaf)) (.node 14157709 (.node 16444859 .leaf .leaf) .leaf)) (.node 8848343528467 (.node 85331 (.node 927599581 .leaf .leaf) .leaf) (.node 195077 (.node 69132172488793621 .leaf .leaf) .leaf)))))) (.node 1040581 (.node 1855047163 (.node 1166190437 (.node 2543309 (.node 447443 (.node 399081457010391689 (.node 9019247 .leaf .leaf) (.node 11248961 .leaf .leaf)) (.node 99298447 (.node 286063 .leaf .leaf) .leaf)) (.node 47634487 (.node 4264779293 (.node 2681804411030606193859004129 .leaf .leaf) (.node 1942319 .leaf .leaf)) (.node 1338296467 (.node 2626061 .leaf .leaf) .leaf))) (.node 226641199 (.node 1598729274800183 (.node 543097 (.node 47574701 .leaf .leaf) (.node 42535295865117307933000321919052717497 .leaf .leaf)) (.node 171398428054324547 (.node 342785139738494769983 .leaf .leaf) .leaf)) (.node 592126895917 (.node 21727376531563 (.node 31098817090307 .leaf .leaf) .leaf) (.node 604462916099961329403989 (.node 8412123494621418000037816523162424691 .leaf .leaf) .leaf)))) (.node 6919993 (.node 156384689009 (.node 991343581 (.node 1059422001388913567 (.node 17830723 .leaf .leaf) (.node 23899 .leaf .leaf)) (.node 328344217141 (.node 3477101 .leaf .leaf) .leaf)) (.node 4154209 (.node 120079 (.node 219377 .leaf .leaf) .leaf) (.node 57389 (.node 124951 .leaf .leaf) .leaf))) (.node 31963 (.node 10559 (.node 46723 (.node 14033 .leaf .leaf) (.node 272936669 .leaf .leaf)) (.node 841637 (.node 121544259685825629136823 .leaf .leaf) .leaf)) (.node 31331286943091 (.node 128669 (.node 102432311 .leaf .leaf) .leaf) (.node 138656466277481533 (.node 51419 .leaf .leaf) .leaf))))) (.node 2300942869 (.node 3044113 (.node 20641 (.node 13487 (.node 2990227 (.node 309713 .leaf .leaf) (.node 26459 .leaf .leaf)) (.node 281213633 (.node 43692851 .leaf .leaf) .leaf)) (.node 1325111 (.node 23369 (.node 6429221 .leaf .leaf) .leaf) (.node 475135024904107611377987 (.node 3485641 .leaf .leaf) .leaf))) (.node 82385435331119 (.node 1744027311944761 (.node 1918586799657617591 (.node 35111111111215765023784313 .leaf .leaf) (.node 267637 .leaf .leaf)) (.node 44053 (.node 37154731 .leaf .leaf) .leaf)) (.node 98478363965752051 (.node 24009735584833 (.node 95313274631450111 .leaf .leaf) .leaf) (.node 122528573 (.node 7456010135224214288027004617105699023 .leaf .leaf) .leaf)))) (.node 67169 (.node 50373857 (.node 167562568339237 (.node 882943713911424097 (.node 24239 .leaf .leaf) (.node 135617 .leaf .leaf)) (.node 24702974539 (.node 100000000000000326225482704896959 .leaf .leaf) .leaf)) (.node 1065668397332521 (.node 124823 (.node 1438463146651 .leaf .leaf) .leaf) (.node 199890572137560910213 (.node 3348605347 .leaf .leaf) .leaf))) (.node 57360609786539 (.node 5146835719825771 (.node 36293 (.node 3505313001028065549491291999 .leaf .leaf) (.node 1413481 .leaf .leaf)) (.node 9030966535787937407 (.node 30649 .leaf .leaf) .leaf)) (.node 1277148116979167 (.node 221723 (.node 108219178083152034594789637 .leaf .leaf) .leaf) (.node 15313 (.node 372702466684388169491905753606865579 .leaf .leaf) .leaf)))))))) (.node 14540153 (.node 378044179 (.node 43499 (.node 944192807 (.node 100291 (.node 482423533897 (.node 21737687 (.node 16763 (.node 531506722032495269637700891 .leaf .leaf) (.node 16146211 .leaf .leaf)) (.node 1330337 (.node 10368881 .leaf .leaf) .leaf)) (.node 10048813989053639 (.node 13267 (.node 5158597 .leaf .leaf) (.node 32987 .leaf .leaf)) (.node 363971591 (.node 89038277 .leaf .leaf) .leaf))) (.node 9344093035661 (.node 2441387599468529 (.node 23559881 (.node 79000000000102148744632301143 .leaf .leaf) (.node 72692156019487586823901322278365053 .leaf .leaf)) (.node 36787 (.node 8006683 .leaf .leaf) .leaf)) (.node 713803451 (.node 414329 (.node 38196163 .leaf .leaf) .leaf) (.node 1829459 (.node 65089 .leaf .leaf) .leaf)))) (.node 146989 (.node 2496646209821 (.node 968722921339 (.node 1517564144877691 (.node 8101238311029153282478029493 .leaf .leaf) (.node 6432010186624466331037890175626825533 .leaf .leaf)) (.node 26148638358841 (.node 100000000000000125120396433642151 .leaf .leaf) .leaf)) (.node 170373449899 (.node 201707747 (.node 148151 .leaf .leaf) .leaf) (.node 31163680339439 (.node 11363249 .leaf .leaf) .leaf))) (.node 15712145060693 (.node 3634771811117 (.node 482493086147549 (.node 15413432527 .leaf .leaf) (.node 100000000000000198406213134044731 .leaf .leaf)) (.node 1066400096759 (.node 196077773 .leaf .leaf) .leaf)) (.node 9534113429 (.node 105899 (.node 40149086419601032049239238505101 .leaf .leaf) .leaf) (.node 65957867 (.node 7456010135224214288027004617105701373 .leaf .leaf) .leaf))))) (.node 4758958741 (.node 32267761 (.node 2209016910641 (.node 8238399058787 (.node 399081457010392889 (.node 3733289118707267491829281991 .leaf .leaf) (.node 100000000000000260577573511370419 .leaf .leaf)) (.node 66601 (.node 24767 .leaf .leaf) .leaf)) (.node 22439962446379651 (.node 1977800879 (.node 4073453 .leaf .leaf) .leaf) (.node 36207649 (.node 14801657785672010953838914247 .leaf .leaf) .leaf))) (.node 61687 (.node 8825969 (.node 36074594161 (.node 14475569 .leaf .leaf) (.node 35803 .leaf .leaf)) (.node 77371252474330921813868321 (.node 296385811 .leaf .leaf) .leaf)) (.node 488074698044873 (.node 19732977184977997637 (.node 117437 .leaf .leaf) .leaf) (.node 37000181415112909930879 (.node 16007 .leaf .leaf) .leaf)))) (.node 11471 (.node 765749 (.node 507747400047473 (.node 2738051 (.node 480409 .leaf .leaf) (.node 95740525681 .leaf .leaf)) (.node 328582022893 (.node 206959012671821 .leaf .leaf) .leaf)) (.node 82051 (.node 148747 (.node 4045058883787432231187039 .leaf .leaf) .leaf) (.node 21103549 (.node 41537446721256038653076402663 .leaf .leaf) .leaf))) (.node 12823 (.node 357199552843733 (.node 561262914166373 (.node 51869 .leaf .leaf) (.node 3439129 .leaf .leaf)) (.node 7153783033949 (.node 100000000000000088894954302926733 .leaf .leaf) .leaf)) (.node 293464161465135373 (.node 17678654157568189057 (.node 26399 .leaf .leaf) .leaf) (.node 31237957719684757 (.node 173472278653 .leaf .leaf) .leaf)))))) (.node 391995431 (.node 1391048317 (.node 59942358571 (.node 303371455241 (.node 10950350011 (.node 83673835565279347 (.node 79000000000003679377069860679 .leaf .leaf) (.node 5805628679 .leaf .leaf)) (.node 54145919241596774281 (.node 39500000000167766386143315041 .leaf .leaf) .leaf)) (.node 2764496039544377 (.node 118387 (.node 3005893008929 .leaf .leaf) (.node 6378731 .leaf .leaf)) (.node 178081212378533753 (.node 65651 .leaf .leaf) .leaf))) (.node 2698109 (.node 131524331 (.node 1024528376045434087 (.node 4765264787 .leaf .leaf) (.node 2424792701 .leaf .leaf)) (.node 6737347 (.node 261323 .leaf .leaf) .leaf)) (.node 68402499016330903 (.node 5037181 (.node 1749211 .leaf .leaf) .leaf) (.node 227021551027737529987067279 (.node 505367 .leaf .leaf) .leaf)))) (.node 591026251 (.node 170850381761 (.node 688433 (.node 249606659 (.node 3622453 .leaf .leaf) (.node 13653634391691854125519357598994681041 .leaf .leaf)) (.node 33289 (.node 79000000000559330639183091203 .leaf .leaf) .leaf)) (.node 46246848392875127 (.node 12899138381 (.node 157049 .leaf .leaf) .leaf) (.node 361023337029651191344066157 (.node 1294161756750479779373 .leaf .leaf) .leaf))) (.node 58907 (.node 3877048405467613 (.node 2918478076849134103 (.node 6451516189 .leaf .leaf) (.node 800321148231448212078039011631971893423 .leaf .leaf)) (.node 4601311025550610228140401 (.node 1884640061 .leaf .leaf) .leaf)) (.node 128626712407418377 (.node 1003738761599971 (.node 42629311 .leaf .leaf) .leaf) (.node 2678660057 (.node 92647 .leaf .leaf) .leaf))))) (.node 34939 (.node 47203303559 (.node 12953 (.node 98963 (.node 80873624627236069 (.node 2657783467350413672957 .leaf .leaf) (.node 26487544691 .leaf .leaf)) (.node 393373 (.node 100000000000000046751366836307629 .leaf .leaf) .leaf)) (.node 21743496643443551 (.node 2635281932481539903 (.node 54699019 .leaf .leaf) .leaf) (.node 18948569 (.node 100000000000000053287870990303533 .leaf .leaf) .leaf))) (.node 817669 (.node 1348569623 (.node 186996764099183 (.node 45796939213237 .leaf .leaf) (.node 100000000000000198406213134042271 .leaf .leaf)) (.node 3000018942319160744173 (.node 6734779 .leaf .leaf) .leaf)) (.node 28325573 (.node 691721 (.node 4498759 .leaf .leaf) .leaf) (.node 37000181415112909932709 (.node 2597047 .leaf .leaf) .leaf)))) (.node 1179757 (.node 4872634110067 (.node 41993863 (.node 238856843 (.node 13219 .leaf .leaf) (.node 72692156019487586823901322278362623 .leaf .leaf)) (.node 37700314385489916706517 (.node 5653771122682519 .leaf .leaf) .leaf)) (.node 83122134991935569 (.node 16952841674089990313 (.node 135799 .leaf .leaf) .leaf) (.node 1201043 (.node 121063 .leaf .leaf) .leaf))) (.node 24179270588903 (.node 1420577 (.node 52082321327 (.node 20100079 .leaf .leaf) (.node 73453 .leaf .leaf)) (.node 130746221 (.node 100000000000000088894954302928983 .leaf .leaf) .leaf)) (.node 241004083 (.node 1215587 (.node 18043 .leaf .leaf) .leaf) (.node 172233338035661427996028333 (.node 353423429 .leaf .leaf) .leaf))))))) (.node 1735961 (.node 4598563 (.node 1391048047 (.node 20068818197 (.node 27539 (.node 5703307 (.node 83673835565278157 (.node 103029666671 .leaf .leaf) (.node 128166695689 .leaf .leaf)) (.node 18361375334787048247 (.node 2786307977024728747 .leaf .leaf) .leaf)) (.node 1855391556871 (.node 9087666216015481 (.node 36529 .leaf .leaf) (.node 194723 .leaf .leaf)) (.node 393657364196659 (.node 95650942926995482279753727 .leaf .leaf) .leaf))) (.node 12644461143649 (.node 12801415040483 (.node 1024528376045432807 (.node 59082390814411961039969 .leaf .leaf) (.node 70279324069311120253060515503233 .leaf .leaf)) (.node 36000345495017075163743 (.node 28852035222564665452960103 .leaf .leaf) .leaf)) (.node 126223 (.node 13193289465222402713 (.node 38147297 .leaf .leaf) .leaf) (.node 10341014794890070871 (.node 8412123494621418000037703244464649329 .leaf .leaf) .leaf)))) (.node 250964194171 (.node 514531 (.node 486258341004083 (.node 1059422001388912327 (.node 84223 .leaf .leaf) (.node 1200840327702767221201 .leaf .leaf)) (.node 933329 (.node 31114800179603889239 .leaf .leaf) .leaf)) (.node 7657813058293 (.node 14431 (.node 74467651817579 .leaf .leaf) .leaf) (.node 361023337029651191344064387 (.node 261337 .leaf .leaf) .leaf))) (.node 102026915983 (.node 4020057623096323 (.node 195050396527733 (.node 8051230000019922137852470709 .leaf .leaf) (.node 60964531 .leaf .leaf)) (.node 10997221 (.node 16666666666666671884421292625737 .leaf .leaf) .leaf)) (.node 19182559946241689 (.node 545730312607 (.node 4216714585217237387 .leaf .leaf) .leaf) (.node 244843 (.node 11899733 .leaf .leaf) .leaf))))) (.node 402471397 (.node 238400521 (.node 41227 (.node 969721 (.node 9325833098159 (.node 203487711927491 .leaf .leaf) (.node 100000000000000260577573511372819 .leaf .leaf)) (.node 5804737 (.node 219937 .leaf .leaf) .leaf)) (.node 22439962446380651 (.node 3431657795858378003 (.node 8072248000022287004415960997 .leaf .leaf) .leaf) (.node 26865269 (.node 17431 .leaf .leaf) .leaf))) (.node 47137733785861 (.node 61976574180769 (.node 1050567033463 (.node 15706431800957 .leaf .leaf) (.node 67499859160952759182934453284759861 .leaf .leaf)) (.node 77371252474330921813869991 (.node 838667 .leaf .leaf) .leaf)) (.node 21475286713975513 (.node 48907 (.node 45131 .leaf .leaf) .leaf) (.node 176634371 (.node 9018103032450633073 .leaf .leaf) .leaf)))) (.node 2997779 (.node 346020871039 (.node 71059 (.node 54241177194435313 (.node 6958978091421767 .leaf .leaf) (.node 4662401 .leaf .leaf)) (.node 43976573015814628751 (.node 80531243609551733 .leaf .leaf) .leaf)) (.node 512779 (.node 79043 (.node 47433617878039 .leaf .leaf) .leaf) (.node 124121 (.node 32362757299 .leaf .leaf) .leaf))) (.node 111113196467731 (.node 110276737 (.node 4207807301 (.node 54563933 .leaf .leaf) (.node 136993 .leaf .leaf)) (.node 708664733765282327178461 (.node 70619 .leaf .leaf) .leaf)) (.node 274262242333 (.node 8238878749 (.node 406780979761476044779097 .leaf .leaf) .leaf) (.node 10103 (.node 372702466684388169491905753606863209 .leaf .leaf) .leaf)))))) (.node 193548191 (.node 1855047443 (.node 13963 (.node 213637999 (.node 98103148488133 (.node 138683 (.node 3547571 .leaf .leaf) (.node 83854988380344544814501 .leaf .leaf)) (.node 92489057256472962493 (.node 32271122407 .leaf .leaf) .leaf)) (.node 600194537461 (.node 1031501833130243273 (.node 438661 .leaf .leaf) (.node 1070473772111 .leaf .leaf)) (.node 48835072463 (.node 100000000000000112868049569469309 .leaf .leaf) .leaf))) (.node 17389 (.node 4846187 (.node 9159683491381 (.node 5227245883 .leaf .leaf) (.node 8808733 .leaf .leaf)) (.node 183001813 (.node 132761 .leaf .leaf) .leaf)) (.node 68402499016331993 (.node 19732977184977996157 (.node 2194444444462057684256359603 .leaf .leaf) .leaf) (.node 604462916099961329405809 (.node 103886647 .leaf .leaf) .leaf)))) (.node 3776999 (.node 153519001 (.node 518557948411777 (.node 43579 (.node 6251629451611601879 .leaf .leaf) (.node 380468945413 .leaf .leaf)) (.node 63761959 (.node 3205037179438181 .leaf .leaf) .leaf)) (.node 13893290219203981 (.node 6724439 (.node 19913 .leaf .leaf) .leaf) (.node 1212342669524489039 (.node 100000000000000298992030272552721 .leaf .leaf) .leaf))) (.node 63361 (.node 68743 (.node 467880575147 (.node 229037 .leaf .leaf) (.node 788243903 .leaf .leaf)) (.node 41352847 (.node 100000000000000031306527755756661 .leaf .leaf) .leaf)) (.node 420799 (.node 2058713 (.node 79000000000365876433603086349 .leaf .leaf) .leaf) (.node 58921 (.node 276052888052034540814577945522621137 .leaf .leaf) .leaf))))) (.node 1373059 (.node 431035721 (.node 83221540309 (.node 1675949791 (.node 892327717188081079 (.node 8101238311029153282478027583 .leaf .leaf) (.node 1630843 .leaf .leaf)) (.node 103742941305470707259 (.node 28384399 .leaf .leaf) .leaf)) (.node 111436534663 (.node 21107 (.node 149197 .leaf .leaf) .leaf) (.node 80092045493 (.node 60811820194589 .leaf .leaf) .leaf))) (.node 124563701 (.node 2980886581 (.node 378779 (.node 13763 .leaf .leaf) (.node 264811 .leaf .leaf)) (.node 230683 (.node 100000000000000010361619563532499 .leaf .leaf) .leaf)) (.node 17683 (.node 235241 (.node 40149086419601032049239238502991 .leaf .leaf) .leaf) (.node 512233338030056680994432863 (.node 328048741 .leaf .leaf) .leaf)))) (.node 25255733 (.node 204641 (.node 29294307649 (.node 17597 (.node 1444181 .leaf .leaf) (.node 2713313 .leaf .leaf)) (.node 37700314385489916708157 (.node 3238171 .leaf .leaf) .leaf)) (.node 15647 (.node 67404431 (.node 100000000000000029058658308650427 .leaf .leaf) .leaf) (.node 2957547413 (.node 15340458953 .leaf .leaf) .leaf))) (.node 369016159 (.node 11794382616259 (.node 512167069 (.node 590981908577603 .leaf .leaf) (.node 198500776499 .leaf .leaf)) (.node 77371252469118998209238609 (.node 2138835121189141499 .leaf .leaf) .leaf)) (.node 865741 (.node 13626997 (.node 2066549 .leaf .leaf) .leaf) (.node 44837197 (.node 1226801 .leaf .leaf) .leaf))))))))) (.node 24889 (.node 165229 (.node 3316177 (.node 47326693 (.node 3396377 (.node 8605261787 (.node 490267819 (.node 10868843 (.node 125160515463959537 (.node 86899046662071664997 .leaf .leaf) (.node 13127 .leaf .leaf)) (.node 242633 (.node 576883 .leaf .leaf) .leaf)) (.node 5024406994526819 (.node 1153277647303540597 (.node 41767919 .leaf .leaf) (.node 16493 .leaf .leaf)) (.node 77371252463983183081811801 (.node 63781 .leaf .leaf) .leaf))) (.node 467204651783 (.node 1201470275329 (.node 882943713911425367 (.node 996041052022368670658803 .leaf .leaf) (.node 34869494399886211883530671331 .leaf .leaf)) (.node 36000345495017075162093 (.node 100000000000000227873341598591671 .leaf .leaf) .leaf)) (.node 14276069 (.node 13331 (.node 2122009 .leaf .leaf) .leaf) (.node 77371252462661037114476113 (.node 972087679 .leaf .leaf) .leaf)))) (.node 82490815123 (.node 225736547 (.node 161453820223 (.node 44332427 (.node 35038030808828569 .leaf .leaf) (.node 4400675310367116019 .leaf .leaf)) (.node 26711 (.node 45774078693102505542793 .leaf .leaf) .leaf)) (.node 3155063887 (.node 4384951 (.node 79000000000145886468657245243 .leaf .leaf) .leaf) (.node 6445853 (.node 54631 .leaf .leaf) .leaf))) (.node 5315340007 (.node 140773 (.node 17231895933841 (.node 25793 .leaf .leaf) (.node 9144403778193692955497 .leaf .leaf)) (.node 355229879 (.node 104801717 .leaf .leaf) .leaf)) (.node 11741519 (.node 27920969531073466867 (.node 3817009777348138526443 .leaf .leaf) .leaf) (.node 26153 (.node 767279750485381910266537 .leaf .leaf) .leaf))))) (.node 1948819423 (.node 19207 (.node 3838831 (.node 316861502261 (.node 466216655385973 (.node 33938991988247886289357109 .leaf .leaf) (.node 954206972377 .leaf .leaf)) (.node 182227501 (.node 116491 .leaf .leaf) .leaf)) (.node 130619 (.node 1667623 (.node 2681804411030606193859006159 .leaf .leaf) .leaf) (.node 958843657 (.node 101381217710082266807115851 .leaf .leaf) .leaf))) (.node 10653514291843 (.node 161221 (.node 10099 (.node 54979 .leaf .leaf) (.node 67499859160952759182934453284757411 .leaf .leaf)) (.node 15400819388024085523 (.node 201623 .leaf .leaf) .leaf)) (.node 237390417337 (.node 661558843535537 (.node 79000000000128749538302250221 .leaf .leaf) .leaf) (.node 6166696902518818321813 (.node 41437872381314257606197887444158151 .leaf .leaf) .leaf)))) (.node 63816175897 (.node 11261 (.node 497067290088233 (.node 733214931813156589 (.node 13933 .leaf .leaf) (.node 398918857 .leaf .leaf)) (.node 129771731 (.node 89443187 .leaf .leaf) .leaf)) (.node 13893290219205031 (.node 9808299410025809701 (.node 812249 .leaf .leaf) .leaf) (.node 1758629 (.node 38393503 .leaf .leaf) .leaf))) (.node 138965383979647 (.node 231223 (.node 179661624253 (.node 12967 .leaf .leaf) (.node 1900463 .leaf .leaf)) (.node 8430769 (.node 27548320149281 .leaf .leaf) .leaf)) (.node 89029217729 (.node 112129 (.node 4521777371028567713764440121 .leaf .leaf) .leaf) (.node 15622509547 (.node 4818674407 .leaf .leaf) .leaf)))))) (.node 404119 (.node 613337 (.node 64454149 (.node 297501076289 (.node 365011667 (.node 1549515473431099 (.node 7477377643 .leaf .leaf) (.node 40884709 .leaf .leaf)) (.node 10358641 (.node 44330220865693758289351 .leaf .leaf) .leaf)) (.node 132019 (.node 418032645936713497 (.node 11309113 .leaf .leaf) (.node 637873 .leaf .leaf)) (.node 578327 (.node 22079 .leaf .leaf) .leaf))) (.node 22099408495121 (.node 1598729274799313 (.node 56918243113635227 (.node 45497 .leaf .leaf) (.node 245681 .leaf .leaf)) (.node 70841 (.node 8175773 .leaf .leaf) .leaf)) (.node 56101 (.node 13193289465222404183 (.node 79000000000634076633228943619 .leaf .leaf) .leaf) (.node 112658961108924189199 (.node 8412123494621418000037816523162422361 .leaf .leaf) .leaf)))) (.node 141846299801 (.node 4442109925217 (.node 87181 (.node 414629 (.node 2844230000030892453360365633 .leaf .leaf) (.node 4162693412101175038268096828961793 .leaf .leaf)) (.node 48186815362225633799 (.node 7701306297578410083757369 .leaf .leaf) .leaf)) (.node 4403699 (.node 446767 (.node 79000000000819375299344667587 .leaf .leaf) .leaf) (.node 1348404723466267 (.node 1322046358544909 .leaf .leaf) .leaf))) (.node 29453 (.node 12109 (.node 336152738637311 (.node 685245298027055418345996361 .leaf .leaf) (.node 87045037545019379552454697820633 .leaf .leaf)) (.node 4358858555203 (.node 181499 .leaf .leaf) .leaf)) (.node 98972250749 (.node 8765511847 (.node 473659 .leaf .leaf) .leaf) (.node 3762163 (.node 276052888052034540814577945522618777 .leaf .leaf) .leaf))))) (.node 2300942549 (.node 1026158773 (.node 738832927927 (.node 49481 (.node 57338149201 (.node 2585179 .leaf .leaf) (.node 51283 .leaf .leaf)) (.node 10657 (.node 8617547 .leaf .leaf) .leaf)) (.node 6584249593 (.node 301797071 (.node 12689863 .leaf .leaf) .leaf) (.node 28537 (.node 8333333333333337773989249191961 .leaf .leaf) .leaf))) (.node 719689 (.node 2069461000669981 (.node 93498382049591 (.node 2280451 .leaf .leaf) (.node 111787639 .leaf .leaf)) (.node 59065122791267 (.node 59077 .leaf .leaf) .leaf)) (.node 98478363965750941 (.node 17293 (.node 22721 .leaf .leaf) .leaf) (.node 10618797767168477 (.node 255149 .leaf .leaf) .leaf)))) (.node 32771 (.node 429458321 (.node 670250273356109 (.node 28771 (.node 79000000000102148744632299203 .leaf .leaf) (.node 74805716740267093277359847407 .leaf .leaf)) (.node 913620016959019 (.node 11372561 .leaf .leaf) .leaf)) (.node 44583087499 (.node 43247045086964261 (.node 1527727207 .leaf .leaf) .leaf) (.node 199890572137560908423 (.node 20177 .leaf .leaf) .leaf))) (.node 21277 (.node 5146835719824811 (.node 929809 (.node 79000000000038834910586315113 .leaf .leaf) (.node 6934096655940312638376831709094450540443 .leaf .leaf)) (.node 77371252469118998209236889 (.node 1766261586637822853 .leaf .leaf) .leaf)) (.node 58904398834828903 (.node 17678654157568190587 (.node 79000000000700985254196432871 .leaf .leaf) .leaf) (.node 123863528688359821 (.node 3841559 .leaf .leaf) .leaf))))))) (.node 43399 (.node 10499 (.node 944193067 (.node 16808773627 (.node 297501075799 (.node 145508250945419 (.node 1772300168713 (.node 531506722032495269637702761 .leaf .leaf) (.node 31307166451381794253039197823141858397 .leaf .leaf)) (.node 1020076407488169347 (.node 27972500921 .leaf .leaf) .leaf)) (.node 19403684901755939 (.node 75730551800129 (.node 29045119029002190435029780689 .leaf .leaf) (.node 262648228503590002090516853342150729597 .leaf .leaf)) (.node 21504280793 (.node 151987386907992253 .leaf .leaf) .leaf))) (.node 28069 (.node 5629079 (.node 21743071963 (.node 15600350800200591840837572687 .leaf .leaf) (.node 509233963796844334597 .leaf .leaf)) (.node 18000172747508537581871 (.node 163795187904930427 .leaf .leaf) .leaf)) (.node 50393998281635599 (.node 11246248887779 (.node 148301 .leaf .leaf) .leaf) (.node 1034101479489007087 (.node 16967975368583320365115577 .leaf .leaf) .leaf)))) (.node 3475477 (.node 4260199366373 (.node 57085975699 (.node 433833743402503 (.node 2844230000030892453360363713 .leaf .leaf) (.node 287930618461 .leaf .leaf)) (.node 313081 (.node 172243 .leaf .leaf) .leaf)) (.node 21028354658071549 (.node 4606937813294064947 (.node 1959675047831 .leaf .leaf) .leaf) (.node 86454343 (.node 10889 .leaf .leaf) .leaf))) (.node 1889387333 (.node 128182438081 (.node 127955263 (.node 10190222767 .leaf .leaf) (.node 13249 .leaf .leaf)) (.node 198829 (.node 2930145335208627265193616847 .leaf .leaf) .leaf)) (.node 364354960231 (.node 6787988999657777797 (.node 1939611124754939 .leaf .leaf) .leaf) (.node 512233338030056680994434703 (.node 228841 .leaf .leaf) .leaf))))) (.node 4024713661 (.node 53241806041 (.node 2336167262969 (.node 132241 (.node 3240386761 (.node 32519167 .leaf .leaf) (.node 1591563503 .leaf .leaf)) (.node 120742393985450084153 (.node 100000000000000046751366836305459 .leaf .leaf) .leaf)) (.node 220270543 (.node 3492657661005162497 (.node 8072248000022287004415958957 .leaf .leaf) .leaf) (.node 475135024904107611376237 (.node 14653 .leaf .leaf) .leaf))) (.node 83550877 (.node 142711 (.node 4270597697 (.node 13132468061 .leaf .leaf) (.node 213754301492719890721398691 .leaf .leaf)) (.node 9178084516527985980293 (.node 100000000000000136031316292375057 .leaf .leaf) .leaf)) (.node 1748653 (.node 7562321651334729221 (.node 13693 .leaf .leaf) .leaf) (.node 1605767 (.node 15269 .leaf .leaf) .leaf)))) (.node 131956235563 (.node 57670145173 (.node 507747400048303 (.node 48397127281 (.node 428116081 .leaf .leaf) (.node 27307268783383708251038715197989364503 .leaf .leaf)) (.node 412939 (.node 226211358453797 .leaf .leaf) .leaf)) (.node 15114558265244791 (.node 39521 (.node 153949 .leaf .leaf) .leaf) (.node 4591958808448499496307067 (.node 1797930961 .leaf .leaf) .leaf))) (.node 20899 (.node 287179 (.node 1954317467127312127 (.node 36571 .leaf .leaf) (.node 6934096655940312638376831709094450537963 .leaf .leaf)) (.node 56630837 (.node 1776044773 .leaf .leaf) .leaf)) (.node 293464161465136523 (.node 228857743 (.node 5905098932647 .leaf .leaf) .leaf) (.node 38625247 (.node 441616317858413650949 .leaf .leaf) .leaf)))))) (.node 387096133 (.node 160499 (.node 23323808741 (.node 5086619 (.node 8175262374011 (.node 69341 (.node 3733289118707267491829280101 .leaf .leaf) (.node 2668883603505611 .leaf .leaf)) (.node 77849982449 (.node 35898931 .leaf .leaf) .leaf)) (.node 476344871 (.node 449260380283207 (.node 79693 .leaf .leaf) (.node 312413 .leaf .leaf)) (.node 31264451 (.node 23716753 .leaf .leaf) .leaf))) (.node 5120731250207 (.node 277900416100927 (.node 2980707563031238363 (.node 142873 .leaf .leaf) (.node 244687 .leaf .leaf)) (.node 39753026000841430736204399 (.node 100000000000000136031316292372837 .leaf .leaf) .leaf)) (.node 450016440896921 (.node 86909506126253 (.node 34395291701879543 .leaf .leaf) .leaf) (.node 4401799 (.node 17314441 .leaf .leaf) .leaf)))) (.node 63816175447 (.node 9383081340541 (.node 518557948410967 (.node 13259 (.node 862900008863 .leaf .leaf) (.node 8316853 .leaf .leaf)) (.node 128155882324029127987 (.node 484144589039 .leaf .leaf) .leaf)) (.node 24102720619 (.node 480317 (.node 79000000000819375299344669647 .leaf .leaf) .leaf) (.node 988357 (.node 99073463 .leaf .leaf) .leaf))) (.node 138965383978937 (.node 9438544090485889 (.node 114284459 (.node 57259 .leaf .leaf) (.node 17135737 .leaf .leaf)) (.node 92503546417588590527 (.node 128205128205128245264779174047 .leaf .leaf) .leaf)) (.node 79017505670475503 (.node 257339 (.node 51477361303226497813 .leaf .leaf) .leaf) (.node 622337118707239085237869657 (.node 1481895581 .leaf .leaf) .leaf))))) (.node 6291356009 (.node 98276144093 (.node 135982909 (.node 264763 (.node 12828073831 (.node 681257 .leaf .leaf) (.node 271807 .leaf .leaf)) (.node 4867361419980797 (.node 19841 .leaf .leaf) .leaf)) (.node 18572755777 (.node 9984196949838014041 (.node 12433 .leaf .leaf) .leaf) (.node 20023011373 (.node 117917 .leaf .leaf) .leaf))) (.node 42953 (.node 337969 (.node 189389 (.node 79000000000235471303514704251 .leaf .leaf) (.node 4817467 .leaf .leaf)) (.node 38447 (.node 50000000000000005180809781766249 .leaf .leaf) .leaf)) (.node 83833 (.node 27920969531073465367 (.node 7518175376825709570721937 .leaf .leaf) .leaf) (.node 1028581000060354781113319 (.node 1822493 .leaf .leaf) .leaf)))) (.node 134339 (.node 9105981382177 (.node 670250273356949 (.node 1465963 (.node 48479 .leaf .leaf) (.node 12113 .leaf .leaf)) (.node 2127077092388282369 (.node 1205093 .leaf .leaf) .leaf)) (.node 83122134991936639 (.node 6740443 (.node 10909452021473799353353 .leaf .leaf) .leaf) (.node 900593 (.node 24793 .leaf .leaf) .leaf))) (.node 1255157 (.node 5415235361 (.node 2032409 (.node 32516059 .leaf .leaf) (.node 237464809 .leaf .leaf)) (.node 690814754188562484011059 (.node 367789 .leaf .leaf) .leaf)) (.node 125160515463958367 (.node 20313851197465409429 (.node 79000000000700985254196435011 .leaf .leaf) .leaf) (.node 61253 (.node 195053 .leaf .leaf) .leaf)))))))) (.node 378043979 (.node 15569 (.node 47326913 (.node 63199 (.node 10029101 (.node 482423534377 (.node 443622716297 (.node 181042197317796421 (.node 575153 .leaf .leaf) (.node 112361 .leaf .leaf)) (.node 150149815843 (.node 164371 .leaf .leaf) .leaf)) (.node 12342331 (.node 1153277647303541957 (.node 3487211573 .leaf .leaf) (.node 643765023013005394582421 .leaf .leaf)) (.node 114161 (.node 100000000000000132112893921545557 .leaf .leaf) .leaf))) (.node 77867441969 (.node 15013 (.node 378193 (.node 304784021 .leaf .leaf) (.node 23917 .leaf .leaf)) (.node 16633 (.node 83423 .leaf .leaf) .leaf)) (.node 134195048789 (.node 37699 (.node 561797752808988927295833194677 .leaf .leaf) .leaf) (.node 13679 (.node 49789 .leaf .leaf) .leaf)))) (.node 104950147 (.node 26107 (.node 678106044937301 (.node 892327717188082309 (.node 12697 .leaf .leaf) (.node 17291 .leaf .leaf)) (.node 23690666353109947 (.node 196209073 .leaf .leaf) .leaf)) (.node 24873160697654809 (.node 30256162051 (.node 1761379 .leaf .leaf) .leaf) (.node 169206313037524085550012781 (.node 227264981 .leaf .leaf) .leaf))) (.node 11801 (.node 4020057623095403 (.node 605046330029026447 (.node 202559182021911143437 .leaf .leaf) (.node 55633 .leaf .leaf)) (.node 3508456318337111 (.node 1176466639 .leaf .leaf) .leaf)) (.node 19182559946240569 (.node 6565739 (.node 39031177 .leaf .leaf) .leaf) (.node 138221569916669 (.node 496187 .leaf .leaf) .leaf))))) (.node 4758959041 (.node 53241805651 (.node 2336167262449 (.node 214198375528463 (.node 467250693994588501 (.node 14826733 .leaf .leaf) (.node 16520353 .leaf .leaf)) (.node 2435998177 (.node 18921989 .leaf .leaf) .leaf)) (.node 2037491 (.node 34241741774560403 (.node 45057663967 .leaf .leaf) .leaf) (.node 29328195691 (.node 100000000000000106004135704652733 .leaf .leaf) .leaf))) (.node 10653514292503 (.node 741381397 (.node 6557711875774903 (.node 126517 .leaf .leaf) (.node 88051637153 .leaf .leaf)) (.node 187721 (.node 84958357271971217 .leaf .leaf) .leaf)) (.node 21475286713974413 (.node 24989 (.node 17521573 .leaf .leaf) .leaf) (.node 36479 (.node 33998869 .leaf .leaf) .leaf)))) (.node 10996352963 (.node 1531499 (.node 54421 (.node 6177043057 (.node 203693417 .leaf .leaf) (.node 874876923672979 .leaf .leaf)) (.node 37000050532982734600237 (.node 75891923 .leaf .leaf) .leaf)) (.node 934232687 (.node 594989 (.node 79000000000368551475082871669 .leaf .leaf) .leaf) (.node 8188177013 (.node 85982514713000000011868153512411 .leaf .leaf) .leaf))) (.node 1531117493 (.node 5000793739812263 (.node 1954317467127310787 (.node 2058143 .leaf .leaf) (.node 139391501 .leaf .leaf)) (.node 708664733765282327176751 (.node 23293 .leaf .leaf) .leaf)) (.node 196879 (.node 80911 (.node 41897 .leaf .leaf) .leaf) (.node 172233338035661427996026473 (.node 1152202874813227 .leaf .leaf) .leaf)))))) (.node 391995671 (.node 49891 (.node 59942358941 (.node 303371455741 (.node 145508250946169 (.node 354749163541 (.node 4509623 .leaf .leaf) (.node 35153 .leaf .leaf)) (.node 67003 (.node 79000000000335532772286630083 .leaf .leaf) .leaf)) (.node 7939081 (.node 710323 (.node 1232416133660891 .leaf .leaf) (.node 788326121815785006036180708580338289 .leaf .leaf)) (.node 130711609885843774703 (.node 131303 .leaf .leaf) .leaf))) (.node 5396219 (.node 29198401483 (.node 86011 (.node 6670605040015867559498340553 .leaf .leaf) (.node 711673401571364407927324352815097 .leaf .leaf)) (.node 85699214027162273 (.node 655864848747517 .leaf .leaf) .leaf)) (.node 62129 (.node 3526026701 (.node 76598071651 .leaf .leaf) .leaf) (.node 7593529 (.node 43355537105100061 .leaf .leaf) .leaf)))) (.node 141846300241 (.node 4442109925787 (.node 16522393 (.node 1996853273 (.node 24197 .leaf .leaf) (.node 27307268783383708251038715197989362083 .leaf .leaf)) (.node 128155882324029126377 (.node 1079568151 .leaf .leaf) .leaf)) (.node 46246848392876167 (.node 4253027105513399527 (.node 13711 .leaf .leaf) .leaf) (.node 14347 (.node 100000000000000298992030272550421 .leaf .leaf) .leaf))) (.node 14998144209749 (.node 10333 (.node 779707 (.node 685245298027055418345998351 .leaf .leaf) (.node 68234167 .leaf .leaf)) (.node 12377 (.node 164054148029929 .leaf .leaf) .leaf)) (.node 3133128694309 (.node 25942632032312850467 (.node 602543 .leaf .leaf) .leaf) (.node 1548265512947 (.node 253296899 .leaf .leaf) .leaf))))) (.node 27392177 (.node 63419 (.node 738832928467 (.node 471911699385743 (.node 11593423 (.node 4883778117028144439778059867 .leaf .leaf) (.node 13229 .leaf .leaf)) (.node 627709 (.node 30133 .leaf .leaf) .leaf)) (.node 132511 (.node 2635281932481541313 (.node 79000000000145886468657243193 .leaf .leaf) .leaf) (.node 260085973751411 (.node 500107 .leaf .leaf) .leaf))) (.node 57236831 (.node 2069461000670881 (.node 191858679965761759 (.node 2506504219818372717289 .leaf .leaf) (.node 22303 .leaf .leaf)) (.node 36000227307829928930077 (.node 1238491 .leaf .leaf) .leaf)) (.node 3234100622849 (.node 358311479 (.node 17599145209 .leaf .leaf) .leaf) (.node 30632143 (.node 35224257011893368646864390211 .leaf .leaf) .leaf)))) (.node 681753256133 (.node 4872634110667 (.node 664930826743 (.node 340641864934963 (.node 12119 .leaf .leaf) (.node 521173 .leaf .leaf)) (.node 1072457 (.node 21431633090441561557111595563 .leaf .leaf) .leaf)) (.node 46013315947 (.node 178151 (.node 55871 .leaf .leaf) .leaf) (.node 2402087 (.node 1210631 .leaf .leaf) .leaf))) (.node 225089 (.node 120768667 (.node 1180351752204138439 (.node 117023202277761419159087 .leaf .leaf) (.node 11779 .leaf .leaf)) (.node 4515483267893968703 (.node 279751 .leaf .leaf) .leaf)) (.node 67481143241 (.node 20313851197465407889 (.node 8580651608242311655153 .leaf .leaf) .leaf) (.node 15683 (.node 186351233342194084745952876803432789 .leaf .leaf) .leaf))))))) (.node 20831533 (.node 101168387 (.node 38333 (.node 8547197 (.node 55079 (.node 22813229 (.node 12323 (.node 465838056973903 .leaf .leaf) (.node 512666782757 .leaf .leaf)) (.node 54145919241596772721 (.node 100000000000000076614903019114887 .leaf .leaf) .leaf)) (.node 19403684901756919 (.node 418032645936712127 (.node 365291 .leaf .leaf) (.node 389447 .leaf .leaf)) (.node 286560194311048826228939 (.node 12817226352217394625486999419 .leaf .leaf) .leaf))) (.node 12644461144279 (.node 844893392671879 (.node 19991 (.node 15600350800200591840837574637 .leaf .leaf) (.node 42535295865117307933000321919052715057 .leaf .leaf)) (.node 9013441 (.node 100000000000000227873341598593881 .leaf .leaf) .leaf)) (.node 1262231 (.node 8021053 (.node 7085097471811 .leaf .leaf) .leaf) (.node 227021551027737529987065469 (.node 61371941 .leaf .leaf) .leaf)))) (.node 179260139 (.node 4260199366933 (.node 314957 (.node 265272871 (.node 1347569 .leaf .leaf) (.node 2144700825277142257064987 .leaf .leaf)) (.node 620611518577 (.node 100000000000000125120396433644331 .leaf .leaf) .leaf)) (.node 21028354658072579 (.node 40089319 (.node 197204044060883626537 .leaf .leaf) .leaf) (.node 869289221 (.node 547487 .leaf .leaf) .leaf))) (.node 15712145061383 (.node 99549335117 (.node 605046330029027767 (.node 79697 .leaf .leaf) (.node 324703066630039 .leaf .leaf)) (.node 109972211 (.node 100000000000000031306527755754421 .leaf .leaf) .leaf)) (.node 128626712407417247 (.node 6787988999657779307 (.node 506005750226068486441 .leaf .leaf) .leaf) (.node 100680516487940227 (.node 41820685651918979369 .leaf .leaf) .leaf))))) (.node 4024713971 (.node 47203303159 (.node 2205492372371 (.node 1784286641 (.node 80873624627234849 (.node 4883778117028144439778057967 .leaf .leaf) (.node 363877609009 .leaf .leaf)) (.node 133337600831 (.node 1319623 .leaf .leaf) .leaf)) (.node 33023 (.node 30509 (.node 22031 .leaf .leaf) .leaf) (.node 53730539 (.node 209173 .leaf .leaf) .leaf))) (.node 152057205763 (.node 3346735005761527 (.node 1323714462163381 (.node 2481616224551207 .leaf .leaf) (.node 25633 .leaf .leaf)) (.node 33739 (.node 283469447 .leaf .leaf) .leaf)) (.node 45200100961 (.node 486135581 (.node 90263 .leaf .leaf) .leaf) (.node 353268743 (.node 41437872381314257606197887444160491 .leaf .leaf) .leaf)))) (.node 131956236023 (.node 20761252262341 (.node 110709923 (.node 542411771944353131 (.node 79000000000070617457785683149 .leaf .leaf) (.node 77728945381 .leaf .leaf)) (.node 87953146031629257503 (.node 100000000000000326225482704894759 .leaf .leaf) .leaf)) (.node 363047533 (.node 347651 (.node 153916303112855434243 .leaf .leaf) .leaf) (.node 292249 (.node 1553412350353 .leaf .leaf) .leaf))) (.node 25785941 (.node 5000793739813213 (.node 1180351752204137089 (.node 37976497369 .leaf .leaf) (.node 678989 .leaf .leaf)) (.node 150089 (.node 9304739009 .leaf .leaf) .leaf)) (.node 58904398834827743 (.node 86660069399844071 (.node 4521777371028567713764442251 .leaf .leaf) .leaf) (.node 606181 (.node 352481809 .leaf .leaf) .leaf)))))) (.node 387096383 (.node 1948819133 (.node 1675561 (.node 4700035979 (.node 91397 (.node 470412737 (.node 4834421 .leaf .leaf) (.node 167709976760689089629003 .leaf .leaf)) (.node 236238493 (.node 1007893953025858817791 .leaf .leaf) .leaf)) (.node 2764496039545367 (.node 677737 (.node 5263933 .leaf .leaf) (.node 788326121815785006036180708580340789 .leaf .leaf)) (.node 130711609885843776443 (.node 325009 .leaf .leaf) .leaf))) (.node 69557 (.node 28672069 (.node 19107099763020767 (.node 8763330220425173507 .leaf .leaf) (.node 418553 .leaf .leaf)) (.node 1830018131 (.node 1593133 .leaf .leaf) .leaf)) (.node 14293739 (.node 14249 (.node 79000000000634076633228945709 .leaf .leaf) .leaf) (.node 404367281 (.node 1421159 .leaf .leaf) .leaf)))) (.node 120863969 (.node 9383081341121 (.node 3765661288541 (.node 366607465906577669 (.node 150039106838678445097 .leaf .leaf) (.node 593629 .leaf .leaf)) (.node 37000050532982734598617 (.node 79000000000559330639183093393 .leaf .leaf) .leaf)) (.node 28433 (.node 4253027105513400967 (.node 79423 .leaf .leaf) .leaf) (.node 4591958808448499496305287 (.node 170603 .leaf .leaf) .leaf))) (.node 3801661 (.node 274973 (.node 2918478076849135433 (.node 703698425141085609906883 .leaf .leaf) (.node 800321148231448212078039011631971895893 .leaf .leaf)) (.node 372822159893 (.node 10484533 .leaf .leaf) .leaf)) (.node 830883583 (.node 41775404197 (.node 14449 .leaf .leaf) .leaf) (.node 179693 (.node 86579 .leaf .leaf) .leaf))))) (.node 6291356339 (.node 862071443 (.node 2496646209271 (.node 678106044936511 (.node 12539 (.node 62053 .leaf .leaf) (.node 309860171 .leaf .leaf)) (.node 160113850693 (.node 207717031883 .leaf .leaf) .leaf)) (.node 21743496643444561 (.node 379927 (.node 1899481 .leaf .leaf) .leaf) (.node 169206313037524085550011021 (.node 28682989607541404453 .leaf .leaf) .leaf))) (.node 13730905888633 (.node 1744027311945671 (.node 1918586799657618901 (.node 1504319 .leaf .leaf) (.node 6962014039 .leaf .leaf)) (.node 36000227307829928931757 (.node 22669 .leaf .leaf) .leaf)) (.node 2935379 (.node 519882611 (.node 105184657 .leaf .leaf) .leaf) (.node 39023 (.node 260999 .leaf .leaf) .leaf)))) (.node 681753256603 (.node 9105981382787 (.node 135632644414871 (.node 134441081 (.node 138901328581 .leaf .leaf) (.node 5426627 .leaf .leaf)) (.node 61787993 (.node 149021 .leaf .leaf) .leaf)) (.node 31307 (.node 184418523217 (.node 14437 .leaf .leaf) .leaf) (.node 77371252462661037114474313 (.node 6982968938366944441 .leaf .leaf) .leaf))) (.node 57360609787279 (.node 10048813989052669 (.node 5121670691 (.node 1395013977161249036707 .leaf .leaf) (.node 262648228503590002090516853342150727107 .leaf .leaf)) (.node 380117 (.node 100000000000000132112893921543297 .leaf .leaf) .leaf)) (.node 262413023029 (.node 2295171916848380837 (.node 55777903 .leaf .leaf) .leaf) (.node 9415811371 (.node 1531027 .leaf .leaf) .leaf))))))))))

private inductive Cert
  | minus (p a : ℕ) (fac : List (ℕ × ℕ × ℕ))
  | plus (p D a b : ℕ) (fac : List (ℕ × ℕ × ℕ))

private def checkFac (idx : ℕ) (fac : List (ℕ × ℕ × ℕ)) : Bool :=
  fac.all (fun x =>
    if x.2.1 = 0 then decide (x.1 < 10000) && smallPrime x.1
    else decide (1 ≤ x.2.1) && decide (x.2.1 < idx) && decide (certTree.getAux 12 x.2.1 = x.1))

private def checkCert (idx : ℕ) : Cert → Bool
  | .minus p a fac =>
    let F := facProd fac
    decide (certTree.getAux 12 idx = p) &&
    decide (3 ≤ p) &&
    decide (p + 1 < 2 ^ 136) &&
    checkFac idx fac &&
    decide ((p - 1) % F = 0) &&
    decide (p < F * F) &&
    decide (powMod p a (p - 1) = 1) &&
    fac.all (fun x => decide (gcdFuel 250 ((powMod p a ((p - 1) / x.1) + p - 1) % p) p = 1))
  | .plus p D a b fac =>
    let F := facProd fac
    decide (certTree.getAux 12 idx = p) &&
    decide (3 ≤ p) &&
    decide (p % 2 = 1) &&
    decide (p + 1 < 2 ^ 136) &&
    checkFac idx fac &&
    decide ((p + 1) % F = 0) &&
    decide (p < (F - 1) * (F - 1)) &&
    decide (gcdFuel 250 D p = 1) &&
    decide ((a * a) % p = (1 + D * (b * b % p)) % p) &&
    decide (qPow p D a b (p + 1) = (1, 0)) &&
    fac.all (fun x =>
      let xy := qPow p D a b ((p + 1) / x.1)
      decide (gcdFuel 250 ((xy.1 + p - 1) % p) p = 1) || decide (gcdFuel 250 xy.2 p = 1))

private def checkCerts : ℕ → List Cert → Bool
  | _, [] => true
  | idx, c :: rest => checkCert idx c && checkCerts (idx + 1) rest

private lemma checkCerts_get (start : ℕ) :
    ∀ (L : List Cert) (i : ℕ) (hi : i < L.length),
      checkCerts start L = true → checkCert (start + i) L[i] = true := by
  intro L
  induction L generalizing start with
  | nil => intro i hi; simp at hi
  | cons c rest ih =>
    intro i hi h
    simp only [checkCerts, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1) i hi' h.2

private def certs_0 : List Cert := [
  .minus 359633 3 [(2,0,4),(7,0,1),(13,0,2)],
  .minus 142414669 7 [(2,0,2),(3,0,2),(11,0,1),(359633,1,1)],
  .minus 24889 11 [(2,0,3),(3,0,1),(17,0,1)],
  .minus 142414859 2 [(2,0,1),(2861,0,1),(24889,3,1)],
  .minus 165229 10 [(2,0,2),(3,0,1),(7,0,2)],
  .minus 14540153 3 [(2,0,3),(11,0,1),(165229,5,1)],
  .minus 378043979 2 [(2,0,1),(13,0,1),(14540153,6,1)],
  .minus 23029 2 [(2,0,2),(3,0,1),(19,0,1)],
  .minus 3316177 5 [(2,0,4),(3,0,2),(23029,8,1)],
  .minus 378044179 2 [(2,0,1),(3,0,1),(19,0,1),(3316177,9,1)],
  .minus 15569 3 [(2,0,4),(7,0,1),(139,0,1)],
  .minus 20831323 2 [(2,0,1),(3,0,1),(223,0,1),(15569,11,1)],
  .minus 43399 13 [(2,0,1),(3,0,2),(2411,0,1)],
  .minus 1735961 3 [(2,0,3),(5,0,1),(43399,13,1)],
  .minus 20831533 2 [(2,0,2),(3,0,1),(1735961,14,1)],
  .minus 563413 5 [(2,0,2),(3,0,1),(29,0,1),(1619,0,1)],
  .minus 47326693 2 [(2,0,2),(3,0,1),(7,0,1),(563413,16,1)],
  .minus 43499 2 [(2,0,1),(7,0,1),(13,0,1),(239,0,1)],
  .minus 47326913 3 [(2,0,6),(17,0,1),(43499,18,1)],
  .minus 607010093 2 [(2,0,2),(13,0,1),(17,0,1),(97,0,1)],
  .minus 10499 2 [(2,0,1),(29,0,1),(181,0,1)],
  .minus 4598563 3 [(2,0,1),(3,0,1),(73,0,1),(10499,21,1)],
  .minus 101168387 2 [(2,0,1),(11,0,1),(4598563,22,1)],
  .minus 607010323 2 [(2,0,1),(3,0,1),(101168387,23,1)],
  .minus 404119 3 [(2,0,1),(3,0,2),(11,0,1),(13,0,1)],
  .minus 391995431 11 [(2,0,1),(5,0,1),(97,0,1),(404119,25,1)],
  .minus 391995671 11 [(2,0,1),(5,0,1),(11,0,1),(23,0,1),(41,0,1)],
  .minus 1040581 6 [(2,0,2),(3,0,3),(5,0,1),(41,0,1)],
  .minus 387096133 23 [(2,0,2),(3,0,1),(31,0,1),(1040581,28,1)],
  .minus 193548191 7 [(2,0,1),(5,0,1),(11,0,1),(31,0,1),(211,0,1)],
  .minus 387096383 5 [(2,0,1),(193548191,30,1)],
  .minus 424547 2 [(2,0,1),(79,0,1),(2687,0,1)],
  .minus 3396377 3 [(2,0,3),(424547,32,1)],
  .minus 944192807 5 [(2,0,1),(139,0,1),(3396377,33,1)],
  .minus 63199 3 [(2,0,1),(3,0,2),(3511,0,1)],
  .minus 157365511 3 [(2,0,1),(3,0,1),(5,0,1),(83,0,1),(63199,35,1)],
  .minus 944193067 2 [(2,0,1),(3,0,1),(157365511,36,1)],
  .minus 1391048047 3 [(2,0,1),(3,0,3),(29,0,1),(71,0,1)],
  .minus 38333 2 [(2,0,2),(7,0,1),(37,0,2)],
  .minus 76667 2 [(2,0,1),(38333,39,1)],
  .minus 613337 3 [(2,0,3),(76667,40,1)],
  .minus 1391048317 2 [(2,0,2),(3,0,4),(7,0,1),(613337,41,1)],
  .minus 49891 2 [(2,0,1),(3,0,1),(5,0,1),(1663,0,1)],
  .minus 1855047163 2 [(2,0,1),(3,0,1),(6197,0,1),(49891,43,1)],
  .minus 160499 2 [(2,0,1),(13,0,1),(6173,0,1)],
  .minus 1855047443 2 [(2,0,1),(5779,0,1),(160499,45,1)],
  .minus 1948819133 2 [(2,0,2),(13,0,1),(19,0,1),(839,0,1)],
  .minus 96181 6 [(2,0,2),(3,0,1),(5,0,1),(7,0,1)],
  .minus 1948819423 3 [(2,0,1),(3,0,1),(11,0,1),(307,0,1),(96181,48,1)],
  .minus 4758958741 2 [(2,0,2),(3,0,1),(5,0,1),(293,0,1),(421,0,1)],
  .minus 4758959041 31 [(2,0,6),(3,0,1),(5,0,1),(11,0,2)],
  .minus 6098051 6 [(2,0,1),(5,0,2),(7,0,2),(19,0,1)],
  .minus 4024713661 2 [(2,0,2),(3,0,1),(5,0,1),(11,0,1),(6098051,52,1)],
  .minus 402471397 6 [(2,0,2),(3,0,3),(17,0,1),(29,0,1)],
  .minus 4024713971 2 [(2,0,1),(5,0,1),(402471397,54,1)],
  .minus 575235637 2 [(2,0,2),(3,0,1),(103,0,1),(223,0,1)],
  .minus 2300942549 2 [(2,0,2),(575235637,56,1)],
  .minus 34939 2 [(2,0,1),(3,0,3),(647,0,1)],
  .minus 27392177 3 [(2,0,4),(7,0,2),(34939,58,1)],
  .minus 2300942869 6 [(2,0,2),(3,0,1),(7,0,1),(27392177,59,1)],
  .minus 6291356009 3 [(2,0,3),(7,0,1),(31,0,1),(71,0,1)],
  .minus 1373059 2 [(2,0,1),(3,0,3),(47,0,1)],
  .minus 6291356339 2 [(2,0,1),(29,0,1),(79,0,1),(1373059,62,1)],
  .minus 8605261447 3 [(2,0,1),(3,0,1),(23,0,1),(67,0,1),(577,0,1)],
  .minus 8605261787 2 [(2,0,1),(11,0,2),(1409,0,1)],
  .minus 100291 3 [(2,0,1),(3,0,1),(5,0,1),(3343,0,1)],
  .minus 10029101 2 [(2,0,2),(5,0,2),(100291,66,1)],
  .minus 16808773277 2 [(2,0,2),(419,0,1),(10029101,67,1)],
  .minus 16808773627 2 [(2,0,1),(3,0,2),(61,0,1),(1103,0,1)],
  .minus 20068818197 3 [(2,0,2),(7,0,1),(479,0,1),(613,0,1)],
  .minus 8547197 2 [(2,0,2),(7,0,1),(31,0,1),(43,0,1)],
  .minus 20068818557 2 [(2,0,2),(587,0,1),(8547197,71,1)],
  .minus 64454149 6 [(2,0,2),(3,0,2),(11,0,1),(37,0,1)],
  .minus 59942358571 10 [(2,0,1),(3,0,1),(5,0,1),(31,0,1),(64454149,73,1)],
  .minus 59942358941 3 [(2,0,2),(5,0,1),(191,0,1),(331,0,1)],
  .minus 1166190437 2 [(2,0,2),(19,0,1),(23,0,1),(61,0,1)],
  .minus 23323808741 2 [(2,0,2),(5,0,1),(1166190437,76,1)],
  .minus 13963 3 [(2,0,1),(3,0,1),(13,0,1),(179,0,1)],
  .minus 1675561 7 [(2,0,3),(3,0,1),(5,0,1),(13963,78,1)],
  .minus 23323809121 11 [(2,0,5),(3,0,1),(5,0,1),(29,0,1),(1675561,79,1)],
  .minus 19207 5 [(2,0,1),(3,0,2),(11,0,1)],
  .minus 32267761 43 [(2,0,4),(3,0,1),(5,0,1),(7,0,1),(19207,81,1)],
  .minus 53241805651 3 [(2,0,1),(3,0,1),(5,0,2),(11,0,1),(32267761,82,1)],
  .minus 2298869 2 [(2,0,2),(11,0,1),(13,0,1),(4019,0,1)],
  .minus 53241806041 13 [(2,0,3),(3,0,1),(5,0,1),(193,0,1),(2298869,84,1)],
  .minus 238400521 22 [(2,0,3),(3,0,1),(5,0,1),(17,0,1),(23,0,1)],
  .minus 47203303159 11 [(2,0,1),(3,0,2),(11,0,1),(238400521,86,1)],
  .minus 85513231 6 [(2,0,1),(3,0,2),(5,0,1),(11,0,1),(17,0,1)],
  .minus 1026158773 2 [(2,0,2),(3,0,1),(85513231,88,1)],
  .minus 47203303559 11 [(2,0,1),(23,0,1),(1026158773,89,1)],
  .minus 63419 2 [(2,0,1),(37,0,1),(857,0,1)],
  .minus 3044113 5 [(2,0,4),(3,0,1),(63419,91,1)],
  .minus 98276144093 2 [(2,0,2),(7,0,1),(1153,0,1),(3044113,92,1)],
  .minus 431035721 3 [(2,0,3),(5,0,1),(1489,0,1)],
  .minus 862071443 2 [(2,0,1),(431035721,94,1)],
  .minus 98276144503 3 [(2,0,1),(3,0,1),(19,0,1),(862071443,95,1)],
  .minus 82490815123 2 [(2,0,1),(3,0,1),(47,0,2),(53,0,1)],
  .minus 146989 2 [(2,0,2),(3,0,3),(1361,0,1)],
  .minus 104950147 2 [(2,0,1),(3,0,1),(7,0,1),(17,0,1),(146989,98,1)],
  .minus 82490815543 6 [(2,0,1),(3,0,1),(131,0,1),(104950147,99,1)],
  .minus 3475477 2 [(2,0,2),(3,0,2),(29,0,1),(3329,0,1)],
  .minus 250964194171 3 [(2,0,1),(3,0,1),(5,0,1),(29,0,1),(83,0,1),(3475477,101,1)],
  .minus 179260139 2 [(2,0,1),(17,0,1),(131,0,1),(167,0,1)],
  .minus 250964194601 3 [(2,0,3),(5,0,2),(7,0,1),(179260139,103,1)],
  .minus 141846299801 3 [(2,0,3),(5,0,2),(109,0,1),(467,0,1)],
  .minus 591026251 2 [(2,0,1),(3,0,1),(5,0,4),(17,0,1)],
  .minus 141846300241 17 [(2,0,4),(3,0,1),(5,0,1),(591026251,106,1)],
  .minus 6919993 7 [(2,0,3),(3,0,4),(59,0,1)],
  .minus 63816175447 3 [(2,0,1),(3,0,1),(29,0,1),(53,0,1),(6919993,108,1)],
  .minus 3776999 7 [(2,0,1),(61,0,1),(83,0,1)],
  .minus 120863969 3 [(2,0,5),(3776999,110,1)],
  .minus 241727939 2 [(2,0,1),(120863969,111,1)],
  .minus 63816175897 5 [(2,0,3),(3,0,1),(11,0,1),(241727939,112,1)],
  .minus 11471 11 [(2,0,1),(5,0,1),(31,0,1)],
  .minus 10996352963 2 [(2,0,1),(7,0,1),(11471,114,1)],
  .minus 21992705927 5 [(2,0,1),(10996352963,115,1)],
  .minus 131956235563 3 [(2,0,1),(3,0,1),(21992705927,116,1)],
  .minus 2997779 2 [(2,0,1),(7,0,1),(233,0,1)],
  .minus 131956236023 5 [(2,0,1),(13,0,1),(1693,0,1),(2997779,118,1)],
  .minus 11113 13 [(2,0,3),(3,0,1),(463,0,1)],
  .minus 32771 2 [(2,0,1),(5,0,1),(29,0,1)],
  .minus 1179757 2 [(2,0,2),(3,0,2),(32771,121,1)],
  .minus 681753256133 2 [(2,0,2),(13,0,1),(11113,120,1),(1179757,122,1)],
  .minus 67169 3 [(2,0,5),(2099,0,1)],
  .minus 134339 2 [(2,0,1),(67169,124,1)],
  .minus 25255733 3 [(2,0,2),(47,0,1),(134339,125,1)],
  .minus 681753256603 2 [(2,0,1),(3,0,1),(11,0,1),(409,0,1),(25255733,126,1)],
  .minus 27237101 2 [(2,0,2),(5,0,2),(11,0,2)],
  .minus 490267819 3 [(2,0,1),(3,0,2),(27237101,128,1)],
  .minus 482423533897 5 [(2,0,3),(3,0,1),(41,0,1),(490267819,129,1)],
  .minus 482423534377 5 [(2,0,3),(3,0,1),(7,0,1),(31,0,1),(179,0,1)],
  .minus 72596651 2 [(2,0,1),(5,0,2),(7,0,1),(41,0,1)],
  .minus 297501075799 3 [(2,0,1),(3,0,1),(683,0,1),(72596651,132,1)],
  .minus 27539 2 [(2,0,1),(7,0,2),(281,0,1)],
  .minus 55079 13 [(2,0,1),(27539,134,1)],
  .minus 660949 6 [(2,0,2),(3,0,1),(55079,135,1)],
  .minus 297501076289 3 [(2,0,6),(13,0,1),(541,0,1),(660949,136,1)],
  .minus 303371455241 3 [(2,0,3),(5,0,1),(7,0,1),(17,0,1),(37,0,1),(109,0,1)],
  .minus 303371455741 10 [(2,0,2),(3,0,1),(5,0,1),(83,0,1),(127,0,1)],
  .minus 2543309 2 [(2,0,2),(227,0,1),(2801,0,1)],
  .minus 5086619 2 [(2,0,1),(2543309,140,1)],
  .minus 213637999 3 [(2,0,1),(3,0,1),(7,0,1),(5086619,141,1)],
  .minus 4700035979 2 [(2,0,1),(11,0,1),(213637999,142,1)],
  .minus 2209016910131 6 [(2,0,1),(5,0,1),(47,0,1),(4700035979,143,1)],
  .minus 3838831 15 [(2,0,1),(3,0,1),(5,0,1),(41,0,1),(3121,0,1)],
  .minus 2209016910641 3 [(2,0,4),(5,0,1),(7193,0,1),(3838831,145,1)],
  .minus 2336167262449 7 [(2,0,4),(3,0,3),(41,0,1),(419,0,1)],
  .minus 3329657 3 [(2,0,3),(11,0,1),(157,0,1)],
  .minus 2336167262969 3 [(2,0,3),(7,0,1),(11,0,1),(17,0,1),(67,0,1),(3329657,148,1)],
  .minus 41227 2 [(2,0,1),(3,0,1),(6871,0,1)]
]
private def certs_1 : List Cert := [
  .minus 2205492372371 6 [(2,0,1),(5,0,1),(7,0,1),(41227,150,1)],
  .minus 2205492372901 2 [(2,0,2),(3,0,5),(5,0,2),(41,0,1),(43,0,1)],
  .minus 738832927927 3 [(2,0,1),(3,0,1),(1249,0,1),(4969,0,1)],
  .minus 12953 3 [(2,0,3),(1619,0,1)],
  .minus 738832928467 2 [(2,0,1),(3,0,1),(17,0,1),(12953,154,1)],
  .minus 20641 7 [(2,0,5),(3,0,1),(5,0,1)],
  .minus 135982909 2 [(2,0,2),(3,0,3),(61,0,1),(20641,156,1)],
  .minus 83221540309 2 [(2,0,2),(3,0,2),(17,0,1),(135982909,157,1)],
  .minus 2496646209271 3 [(2,0,1),(3,0,1),(5,0,1),(83221540309,158,1)],
  .minus 35911 12 [(2,0,1),(3,0,3),(5,0,1)],
  .minus 225736547 2 [(2,0,1),(7,0,1),(449,0,1),(35911,160,1)],
  .minus 2496646209821 2 [(2,0,2),(5,0,1),(7,0,1),(79,0,1),(225736547,161,1)],
  .minus 26107 2 [(2,0,1),(3,0,1),(19,0,1),(229,0,1)],
  .minus 34356446503 3 [(2,0,1),(3,0,1),(7,0,1),(26107,163,1)],
  .minus 4260199366373 2 [(2,0,2),(31,0,1),(34356446503,164,1)],
  .minus 514531 2 [(2,0,1),(3,0,2),(5,0,1),(5717,0,1)],
  .minus 4260199366933 2 [(2,0,2),(3,0,1),(514531,166,1)],
  .minus 19202647 3 [(2,0,1),(3,0,1),(1481,0,1)],
  .minus 4442109925217 3 [(2,0,5),(7229,0,1),(19202647,168,1)],
  .minus 170850381761 3 [(2,0,6),(5,0,1),(1597,0,1)],
  .minus 4442109925787 2 [(2,0,1),(13,0,1),(170850381761,170,1)],
  .minus 156384689009 3 [(2,0,4),(127,0,1),(5651,0,1)],
  .minus 9383081340541 7 [(2,0,2),(3,0,1),(5,0,1),(156384689009,172,1)],
  .minus 153519001 7 [(2,0,3),(3,0,1),(5,0,3),(73,0,1)],
  .minus 9383081341121 6 [(2,0,6),(5,0,1),(191,0,1),(153519001,174,1)],
  .minus 20761252261751 7 [(2,0,1),(5,0,3),(7,0,3),(11,0,1),(13,0,1)],
  .minus 11261 2 [(2,0,2),(5,0,1),(563,0,1)],
  .minus 765749 2 [(2,0,2),(17,0,1),(11261,177,1)],
  .minus 1531499 2 [(2,0,1),(765749,178,1)],
  .minus 3062999 7 [(2,0,1),(1531499,179,1)],
  .minus 57670145173 2 [(2,0,2),(3,0,2),(523,0,1),(3062999,180,1)],
  .minus 346020871039 17 [(2,0,1),(3,0,1),(57670145173,181,1)],
  .minus 20761252262341 2 [(2,0,2),(3,0,1),(5,0,1),(346020871039,182,1)],
  .minus 5368229 2 [(2,0,2),(419,0,1),(3203,0,1)],
  .minus 429458321 3 [(2,0,4),(5,0,1),(5368229,184,1)],
  .minus 4872634110067 2 [(2,0,1),(3,0,1),(31,0,1),(61,0,1),(429458321,185,1)],
  .minus 4872634110667 2 [(2,0,1),(3,0,2),(7,0,1),(71,0,1),(739,0,1)],
  .minus 50373857 3 [(2,0,5),(13,0,1),(17,0,2)],
  .minus 9105981382177 5 [(2,0,5),(3,0,1),(7,0,1),(269,0,1),(50373857,188,1)],
  .minus 204641 3 [(2,0,5),(5,0,1),(1279,0,1)],
  .minus 9105981382787 2 [(2,0,1),(43,0,1),(204641,190,1)],
  .minus 451842023 5 [(2,0,1),(43,0,1),(1583,0,1)],
  .minus 467204651783 5 [(2,0,1),(11,0,1),(47,0,1),(451842023,192,1)],
  .minus 9344093035661 2 [(2,0,2),(5,0,1),(467204651783,193,1)],
  .minus 77867441969 3 [(2,0,4),(59,0,1),(379,0,1)],
  .minus 9344093036281 7 [(2,0,3),(3,0,1),(5,0,1),(77867441969,195,1)],
  .minus 28069 7 [(2,0,2),(3,0,1),(2339,0,1)],
  .minus 12644461143649 7 [(2,0,5),(3,0,2),(28069,197,1)],
  .minus 12644461144279 6 [(2,0,1),(3,0,3),(19,0,1),(23,0,1),(389,0,2)],
  .minus 22099408494481 7 [(2,0,4),(3,0,2),(5,0,1),(41,0,1),(139,0,1),(313,0,1)],
  .minus 22099408495121 3 [(2,0,4),(5,0,1),(11,0,1),(59,0,1),(1601,0,1)],
  .minus 2698109 3 [(2,0,2),(7,0,1),(173,0,1)],
  .minus 5396219 2 [(2,0,1),(2698109,202,1)],
  .minus 226641199 11 [(2,0,1),(3,0,1),(7,0,1),(5396219,203,1)],
  .minus 5120731250207 5 [(2,0,1),(11,0,1),(13,0,1),(79,0,1),(226641199,204,1)],
  .minus 17389 2 [(2,0,2),(3,0,3),(7,0,1)],
  .minus 69557 2 [(2,0,2),(17389,206,1)],
  .minus 5120731250857 5 [(2,0,3),(3,0,2),(13,0,1),(69557,207,1)],
  .minus 10653514291843 2 [(2,0,1),(3,0,1),(19,0,3),(331,0,1)],
  .minus 61687 6 [(2,0,1),(3,0,2),(23,0,1)],
  .minus 10653514292503 3 [(2,0,1),(3,0,3),(61687,210,1)],
  .minus 103919 7 [(2,0,1),(223,0,1)],
  .minus 83550877 2 [(2,0,2),(3,0,1),(67,0,1),(103919,212,1)],
  .minus 47137733785861 7 [(2,0,2),(3,0,1),(5,0,1),(9403,0,1),(83550877,213,1)],
  .minus 152057205763 2 [(2,0,1),(3,0,1),(7,0,1),(11,0,2),(283,0,1)],
  .minus 47137733786531 6 [(2,0,1),(5,0,1),(31,0,1),(152057205763,215,1)],
  .minus 719689 7 [(2,0,3),(3,0,1),(157,0,1)],
  .minus 817669 6 [(2,0,2),(3,0,3),(67,0,1)],
  .minus 57236831 7 [(2,0,1),(5,0,1),(7,0,1),(817669,218,1)],
  .minus 82385435331119 7 [(2,0,1),(719689,217,1),(57236831,219,1)],
  .minus 42953 3 [(2,0,3),(7,0,1),(13,0,1)],
  .minus 124563701 2 [(2,0,2),(5,0,2),(29,0,1),(42953,221,1)],
  .minus 13730905888633 7 [(2,0,3),(3,0,2),(1531,0,1),(124563701,222,1)],
  .minus 82385435331799 3 [(2,0,1),(3,0,1),(13730905888633,223,1)],
  .minus 5315340007 3 [(2,0,1),(3,0,2),(37,0,1),(1697,0,1)],
  .minus 15712145060693 2 [(2,0,2),(739,0,1),(5315340007,225,1)],
  .minus 11801 3 [(2,0,3),(5,0,2)],
  .minus 67478119 3 [(2,0,1),(3,0,1),(953,0,1),(11801,227,1)],
  .minus 1889387333 2 [(2,0,2),(7,0,1),(67478119,228,1)],
  .minus 102026915983 3 [(2,0,1),(3,0,3),(1889387333,229,1)],
  .minus 15712145061383 5 [(2,0,1),(7,0,1),(11,0,1),(102026915983,230,1)],
  .minus 14998144209049 29 [(2,0,3),(3,0,2),(7,0,1),(11,0,1),(13,0,1),(7351,0,1)],
  .minus 29453 2 [(2,0,2),(37,0,1),(199,0,1)],
  .minus 58907 2 [(2,0,1),(29453,233,1)],
  .minus 14998144209749 2 [(2,0,2),(7,0,1),(17,0,1),(58907,234,1)],
  .minus 31963 2 [(2,0,1),(3,0,1),(7,0,1),(761,0,1)],
  .minus 138965383978937 3 [(2,0,3),(7079,0,1),(31963,236,1)],
  .minus 63361 37 [(2,0,7),(3,0,2)],
  .minus 3801661 2 [(2,0,2),(3,0,1),(5,0,1),(63361,238,1)],
  .minus 7641338611 2 [(2,0,1),(3,0,1),(5,0,1),(67,0,1),(3801661,239,1)],
  .minus 138965383979647 3 [(2,0,1),(3,0,1),(7,0,1),(433,0,1),(7641338611,240,1)],
  .minus 12823 3 [(2,0,1),(3,0,1),(2137,0,1)],
  .minus 1531117493 2 [(2,0,2),(12823,242,1)],
  .minus 111113196467011 7 [(2,0,1),(3,0,1),(5,0,1),(41,0,1),(59,0,1),(1531117493,243,1)],
  .minus 20899 2 [(2,0,1),(3,0,5)],
  .minus 111113196467731 3 [(2,0,1),(3,0,1),(5,0,1),(29,0,1),(151,0,1),(20899,245,1)],
  .minus 25785941 7 [(2,0,2),(5,0,1),(17,0,1),(149,0,1)],
  .minus 24179270588173 2 [(2,0,2),(3,0,2),(7,0,1),(61,0,2),(25785941,247,1)],
  .minus 21277 6 [(2,0,2),(3,0,3),(197,0,1)],
  .minus 24179270588903 5 [(2,0,1),(11,0,1),(13,0,1),(101,0,1),(21277,249,1)],
  .minus 225089 3 [(2,0,6),(3517,0,1)],
  .minus 57360609786539 2 [(2,0,1),(109,0,1),(225089,251,1)],
  .minus 1255157 2 [(2,0,2),(7,0,1),(23,0,1),(1949,0,1)],
  .minus 369016159 3 [(2,0,1),(3,0,1),(7,0,2),(1255157,253,1)],
  .minus 57360609787279 3 [(2,0,1),(3,0,1),(7,0,1),(3701,0,1),(369016159,254,1)],
  .minus 5434421 2 [(2,0,2),(5,0,1),(163,0,1)],
  .minus 10868843 2 [(2,0,1),(5434421,256,1)],
  .minus 21737687 5 [(2,0,1),(10868843,257,1)],
  .minus 443622716297 3 [(2,0,3),(2551,0,1),(21737687,258,1)],
  .minus 72754125472709 2 [(2,0,2),(41,0,1),(443622716297,259,1)],
  .minus 145508250945419 2 [(2,0,1),(72754125472709,260,1)],
  .minus 5703307 2 [(2,0,1),(3,0,1),(7,0,2),(19,0,1)],
  .minus 22813229 2 [(2,0,2),(5703307,262,1)],
  .minus 182505833 3 [(2,0,3),(22813229,263,1)],
  .minus 365011667 2 [(2,0,1),(182505833,264,1)],
  .minus 10950350011 2 [(2,0,1),(3,0,1),(5,0,1),(365011667,265,1)],
  .minus 145508250946169 6 [(2,0,3),(11,0,1),(151,0,1),(10950350011,266,1)],
  .minus 447443 2 [(2,0,1),(23,0,1),(71,0,1)],
  .minus 8175262374011 2 [(2,0,1),(5,0,1),(447443,268,1)],
  .minus 98103148488133 7 [(2,0,2),(3,0,1),(8175262374011,269,1)],
  .minus 91397 2 [(2,0,2),(73,0,1),(313,0,1)],
  .minus 98103148488893 2 [(2,0,2),(151,0,1),(91397,271,1)],
  .minus 316861502261 2 [(2,0,2),(5,0,1),(71,0,1),(1889,0,1)],
  .minus 8238399058787 2 [(2,0,1),(13,0,1),(316861502261,273,1)],
  .minus 214198375528463 7 [(2,0,1),(13,0,1),(8238399058787,274,1)],
  .minus 214198375529233 5 [(2,0,4),(3,0,2),(17,0,1),(31,0,1),(9533,0,1)],
  .minus 132241 11 [(2,0,4),(3,0,1),(5,0,1),(19,0,1)],
  .minus 969721 19 [(2,0,3),(3,0,1),(5,0,1),(8081,0,1)],
  .minus 1784286641 3 [(2,0,4),(5,0,1),(23,0,1),(969721,278,1)],
  .minus 471911699384963 2 [(2,0,1),(132241,277,1),(1784286641,279,1)],
  .minus 49481 3 [(2,0,3),(5,0,1),(1237,0,1)],
  .minus 98963 2 [(2,0,1),(49481,281,1)],
  .minus 471911699385743 5 [(2,0,1),(7,0,1),(11,0,1),(29,0,1),(98963,282,1)],
  .minus 13487 5 [(2,0,1),(11,0,1),(613,0,1)],
  .minus 264763 5 [(2,0,1),(3,0,3),(4903,0,1)],
  .minus 1675949791 6 [(2,0,1),(3,0,1),(5,0,1),(211,0,1),(264763,285,1)],
  .minus 678106044936511 6 [(2,0,1),(3,0,1),(5,0,1),(13487,284,1),(1675949791,286,1)],
  .minus 602759 11 [(2,0,1),(13,0,1),(97,0,1)],
  .minus 161453820223 5 [(2,0,1),(3,0,2),(23,0,1),(647,0,1),(602759,288,1)],
  .minus 968722921339 3 [(2,0,1),(3,0,1),(161453820223,289,1)],
  .minus 678106044937301 2 [(2,0,2),(5,0,2),(7,0,1),(968722921339,290,1)],
  .minus 69447659 2 [(2,0,1),(7,0,1),(1609,0,1)],
  .minus 57085975699 3 [(2,0,1),(3,0,1),(137,0,1),(69447659,292,1)],
  .minus 486258341004083 2 [(2,0,1),(4259,0,1),(57085975699,293,1)],
  .minus 314957 2 [(2,0,2),(71,0,1),(1109,0,1)],
  .minus 486258341004883 5 [(2,0,1),(3,0,4),(314957,295,1)],
  .minus 87181 2 [(2,0,2),(3,0,1),(5,0,1),(1453,0,1)],
  .minus 688433 3 [(2,0,4),(17,0,1),(2531,0,1)],
  .minus 16522393 5 [(2,0,3),(3,0,1),(688433,298,1)],
  .minus 991343581 6 [(2,0,2),(3,0,1),(5,0,1),(16522393,299,1)]
]
private def certs_2 : List Cert := [
  .minus 518557948410967 5 [(2,0,1),(3,0,1),(87181,297,1),(991343581,300,1)],
  .minus 518557948411777 10 [(2,0,7),(3,0,1),(7,0,1),(13,0,1),(1549,0,1)],
  .minus 3765661288541 2 [(2,0,2),(5,0,1),(29,0,1),(37,0,2),(1093,0,1)],
  .minus 497067290087413 2 [(2,0,2),(3,0,1),(11,0,1),(3765661288541,303,1)],
  .minus 497067290088233 3 [(2,0,3),(23,0,1),(97,0,1),(271,0,1),(4733,0,1)],
  .minus 507747400047473 3 [(2,0,4),(13,0,2),(1181,0,1),(8941,0,1)],
  .minus 54421 2 [(2,0,2),(3,0,1),(5,0,1),(907,0,1)],
  .minus 23208931 3 [(2,0,1),(3,0,5),(5,0,1),(9551,0,1)],
  .minus 507747400048303 3 [(2,0,1),(3,0,1),(67,0,1),(54421,307,1),(23208931,308,1)],
  .minus 71059 7 [(2,0,1),(3,0,1),(13,0,1),(911,0,1)],
  .minus 110709923 2 [(2,0,1),(19,0,1),(41,0,1),(71059,310,1)],
  .minus 245333189369 3 [(2,0,3),(277,0,1),(110709923,311,1)],
  .minus 670250273356109 2 [(2,0,2),(683,0,1),(245333189369,312,1)],
  .minus 41993863 3 [(2,0,1),(3,0,1),(107,0,1),(149,0,1)],
  .minus 664930826743 3 [(2,0,1),(3,0,1),(7,0,1),(13,0,1),(29,0,1),(41993863,314,1)],
  .minus 167562568339237 2 [(2,0,2),(3,0,2),(7,0,1),(664930826743,315,1)],
  .minus 670250273356949 2 [(2,0,2),(167562568339237,316,1)],
  .minus 29294307649 11 [(2,0,6),(3,0,2),(2003,0,1)],
  .minus 135632644414871 7 [(2,0,1),(5,0,1),(463,0,1),(29294307649,318,1)],
  .minus 2441387599467679 6 [(2,0,1),(3,0,2),(135632644414871,319,1)],
  .minus 1201470275329 17 [(2,0,8),(3,0,1),(199,0,1),(2339,0,1)],
  .minus 2441387599468529 3 [(2,0,4),(127,0,1),(1201470275329,321,1)],
  .minus 15013 2 [(2,0,2),(3,0,3),(139,0,1)],
  .minus 844893392671019 2 [(2,0,1),(9941,0,1),(15013,323,1)],
  .minus 5629079 14 [(2,0,1),(7,0,1),(13,0,1),(157,0,1)],
  .minus 12801415040483 2 [(2,0,1),(17,0,1),(211,0,1),(317,0,1),(5629079,325,1)],
  .minus 844893392671879 3 [(2,0,1),(3,0,1),(11,0,1),(12801415040483,326,1)],
  .minus 5352419 2 [(2,0,1),(593,0,1),(4513,0,1)],
  .minus 1598729274799313 3 [(2,0,4),(5352419,328,1)],
  .minus 131524331 2 [(2,0,1),(5,0,1),(7,0,2),(47,0,1)],
  .minus 29198401483 5 [(2,0,1),(3,0,1),(37,0,1),(131524331,330,1)],
  .minus 1598729274800183 5 [(2,0,1),(7,0,1),(3911,0,1),(29198401483,331,1)],
  .minus 277900416100927 6 [(2,0,1),(3,0,3),(47,0,1),(101,0,1),(103,0,1)],
  .minus 4846187 2 [(2,0,1),(37,0,1),(43,0,1)],
  .minus 28672069 7 [(2,0,2),(3,0,1),(29,0,1),(47,0,1)],
  .minus 277900416101807 5 [(2,0,1),(4846187,334,1),(28672069,335,1)],
  .minus 161221 2 [(2,0,2),(3,0,1),(5,0,1),(2687,0,1)],
  .minus 8825969 3 [(2,0,4),(61,0,1),(9043,0,1)],
  .minus 741381397 5 [(2,0,2),(3,0,1),(7,0,1),(8825969,338,1)],
  .minus 3346735005760637 2 [(2,0,2),(7,0,1),(161221,337,1),(741381397,339,1)],
  .minus 142711 3 [(2,0,1),(3,0,1),(5,0,1),(67,0,1)],
  .minus 61976574180769 11 [(2,0,5),(3,0,1),(13,0,1),(142711,341,1)],
  .minus 3346735005761527 17 [(2,0,1),(3,0,3),(61976574180769,342,1)],
  .minus 50129 3 [(2,0,4),(13,0,1),(241,0,1)],
  .minus 2069461000669981 2 [(2,0,2),(3,0,1),(5,0,1),(67,0,1),(167,0,1),(50129,344,1)],
  .minus 1348569623 5 [(2,0,1),(41,0,1),(761,0,1)],
  .minus 2069461000670881 7 [(2,0,5),(3,0,1),(5,0,1),(23,0,1),(139,0,1),(1348569623,346,1)],
  .minus 1744027311944761 19 [(2,0,3),(3,0,1),(5,0,1),(757,0,1),(1951,0,1)],
  .minus 337969 13 [(2,0,4),(3,0,2),(2347,0,1)],
  .minus 2980886581 6 [(2,0,2),(3,0,2),(5,0,1),(7,0,2),(337969,349,1)],
  .minus 1744027311945671 7 [(2,0,1),(5,0,1),(41,0,1),(1427,0,1),(2980886581,350,1)],
  .minus 11731 3 [(2,0,1),(3,0,1),(5,0,1),(17,0,1)],
  .minus 140773 5 [(2,0,2),(3,0,1),(11731,352,1)],
  .minus 3634771811117 2 [(2,0,2),(29,0,1),(140773,353,1)],
  .minus 4020057623095403 2 [(2,0,1),(7,0,1),(79,0,1),(3634771811117,354,1)],
  .minus 44507791 6 [(2,0,1),(3,0,2),(5,0,1),(149,0,1)],
  .minus 128182438081 14 [(2,0,6),(3,0,2),(5,0,1),(44507791,356,1)],
  .minus 4020057623096323 3 [(2,0,1),(3,0,1),(5227,0,1),(128182438081,357,1)],
  .minus 99549335117 2 [(2,0,2),(7,0,2),(11,0,1),(3511,0,1)],
  .minus 3877048405466683 2 [(2,0,1),(3,0,1),(6491,0,1),(99549335117,359,1)],
  .minus 12109 6 [(2,0,2),(3,0,1),(1009,0,1)],
  .minus 3877048405467613 2 [(2,0,2),(3,0,2),(827,0,1),(12109,361,1)],
  .minus 10333 5 [(2,0,2),(3,0,2),(7,0,1)],
  .minus 10559 23 [(2,0,1),(5279,0,1)],
  .minus 9438544090485889 19 [(2,0,7),(3,0,1),(7,0,1),(10333,363,1),(10559,364,1)],
  .minus 68743 3 [(2,0,1),(3,0,3),(19,0,1)],
  .minus 274973 2 [(2,0,2),(68743,366,1)],
  .minus 9438544090486829 2 [(2,0,2),(79,0,1),(103,0,1),(274973,367,1)],
  .minus 231223 3 [(2,0,1),(3,0,1),(89,0,1)],
  .minus 357199552843733 2 [(2,0,2),(1201,0,1),(231223,369,1)],
  .minus 5000793739812263 7 [(2,0,1),(7,0,1),(357199552843733,370,1)],
  .minus 343543 3 [(2,0,1),(3,0,1),(31,0,1),(1847,0,1)],
  .minus 287179 2 [(2,0,1),(3,0,1),(23,0,1),(2081,0,1)],
  .minus 110276737 5 [(2,0,7),(3,0,1),(287179,373,1)],
  .minus 5000793739813213 2 [(2,0,2),(3,0,1),(11,0,1),(343543,372,1),(110276737,374,1)],
  .minus 10979 2 [(2,0,1),(11,0,1),(499,0,1)],
  .minus 5146835719824811 10 [(2,0,1),(3,0,2),(5,0,1),(11,0,1),(2153,0,1),(10979,376,1)],
  .minus 1420577 3 [(2,0,5),(103,0,1)],
  .minus 120768667 2 [(2,0,1),(3,0,1),(37,0,1),(661,0,1)],
  .minus 5146835719825771 3 [(2,0,1),(3,0,1),(5,0,1),(1420577,378,1),(120768667,379,1)],
  .minus 5415235361 3 [(2,0,5),(5,0,1),(1597,0,1)],
  .minus 11794382616259 2 [(2,0,1),(3,0,2),(11,0,2),(5415235361,381,1)],
  .minus 10048813989052669 6 [(2,0,2),(3,0,1),(71,0,1),(11794382616259,382,1)],
  .minus 38593 5 [(2,0,6),(3,0,2)],
  .minus 5024406994526819 2 [(2,0,1),(47,0,1),(239,0,1),(38593,384,1)],
  .minus 10048813989053639 7 [(2,0,1),(5024406994526819,385,1)],
  .minus 12342331 15 [(2,0,1),(3,0,2),(5,0,1),(7,0,1),(11,0,1)],
  .minus 37458851161691 2 [(2,0,1),(5,0,1),(7,0,1),(191,0,1),(227,0,1),(12342331,387,1)],
  .minus 19403684901755939 2 [(2,0,1),(7,0,1),(37,0,1),(37458851161691,388,1)],
  .minus 1855391556871 3 [(2,0,1),(3,0,3),(5,0,1),(829,0,1),(2459,0,1)],
  .minus 19403684901756919 3 [(2,0,1),(3,0,2),(7,0,1),(83,0,1),(1855391556871,390,1)],
  .minus 22003 2 [(2,0,1),(3,0,1),(19,0,1),(193,0,1)],
  .minus 132019 3 [(2,0,1),(3,0,1),(22003,392,1)],
  .minus 2764496039544377 3 [(2,0,3),(2179,0,1),(132019,393,1)],
  .minus 7939081 14 [(2,0,3),(3,0,3),(5,0,1),(7351,0,1)],
  .minus 47634487 3 [(2,0,1),(3,0,1),(7939081,395,1)],
  .minus 476344871 7 [(2,0,1),(5,0,1),(47634487,396,1)],
  .minus 600194537461 10 [(2,0,2),(3,0,2),(5,0,1),(7,0,1),(476344871,397,1)],
  .minus 2764496039545367 5 [(2,0,1),(7,0,2),(47,0,1),(600194537461,398,1)],
  .minus 65309 2 [(2,0,2),(29,0,1),(563,0,1)],
  .minus 130619 2 [(2,0,1),(65309,400,1)],
  .minus 22439962446379651 2 [(2,0,1),(3,0,2),(5,0,2),(29,0,1),(130619,401,1)],
  .minus 2037491 2 [(2,0,1),(5,0,1),(7,0,1),(13,0,1),(2239,0,1)],
  .minus 517067 2 [(2,0,1),(11,0,1),(19,0,1),(1237,0,1)],
  .minus 220270543 3 [(2,0,1),(3,0,1),(71,0,1),(517067,404,1)],
  .minus 22439962446380651 6 [(2,0,1),(5,0,2),(2037491,403,1),(220270543,405,1)],
  .minus 33023 5 [(2,0,1),(11,0,1),(19,0,1)],
  .minus 66047 5 [(2,0,1),(33023,407,1)],
  .minus 6584249593 5 [(2,0,3),(3,0,4),(137,0,1)],
  .minus 21743496643443551 7 [(2,0,1),(5,0,2),(66047,408,1),(6584249593,409,1)],
  .minus 132511 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(631,0,1)],
  .minus 1325111 13 [(2,0,1),(5,0,1),(132511,411,1)],
  .minus 18572755777 10 [(2,0,6),(3,0,1),(73,0,1),(1325111,412,1)],
  .minus 111436534663 3 [(2,0,1),(3,0,1),(18572755777,413,1)],
  .minus 21743496643444561 7 [(2,0,4),(3,0,2),(5,0,1),(271,0,1),(111436534663,414,1)],
  .minus 24873160697653789 17 [(2,0,2),(3,0,2),(13,0,1),(127,0,1),(2753,0,1)],
  .minus 3155063887 17 [(2,0,1),(3,0,6),(13,0,1),(19,0,1)],
  .minus 170373449899 11 [(2,0,1),(3,0,3),(3155063887,417,1)],
  .minus 24873160697654809 17 [(2,0,3),(3,0,1),(7,0,1),(11,0,1),(79,0,1),(170373449899,418,1)],
  .minus 21739 2 [(2,0,1),(3,0,1),(3623,0,1)],
  .minus 21028354658071549 6 [(2,0,2),(3,0,1),(59,0,1),(193,0,1),(21739,420,1)],
  .minus 7657813058293 6 [(2,0,2),(3,0,2),(677,0,1),(6481,0,1)],
  .minus 21028354658072579 2 [(2,0,1),(1373,0,1),(7657813058293,422,1)],
  .minus 169373 2 [(2,0,2),(7,0,1),(23,0,1)],
  .minus 4403699 2 [(2,0,1),(13,0,1),(169373,424,1)],
  .minus 46246848392875127 5 [(2,0,1),(401,0,1),(4403699,425,1)],
  .minus 46246848392876167 3 [(2,0,1),(3,0,2),(7,0,1),(223,0,1),(353,0,1),(601,0,1)],
  .minus 4154209 7 [(2,0,5),(3,0,1),(109,0,1)],
  .minus 24102720619 2 [(2,0,1),(3,0,1),(967,0,1),(4154209,428,1)],
  .minus 13893290219203981 6 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(739,0,1),(24102720619,429,1)],
  .minus 28433 3 [(2,0,4),(1777,0,1)],
  .minus 2729569 11 [(2,0,5),(3,0,1),(28433,431,1)],
  .minus 13893290219205031 13 [(2,0,1),(3,0,1),(5,0,1),(17,0,1),(2729569,432,1)],
  .minus 82051 2 [(2,0,1),(3,0,1),(5,0,2),(547,0,1)],
  .minus 934232687 5 [(2,0,1),(5693,0,1),(82051,434,1)],
  .minus 45801691712863 3 [(2,0,1),(3,0,1),(8171,0,1),(934232687,435,1)],
  .minus 15114558265244791 11 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(45801691712863,436,1)],
  .minus 512779 2 [(2,0,1),(3,0,1),(7,0,1),(29,0,1)],
  .minus 363047533 2 [(2,0,2),(3,0,1),(59,0,1),(512779,438,1)],
  .minus 15114558265245851 2 [(2,0,1),(5,0,2),(173,0,1),(4813,0,1),(363047533,439,1)],
  .minus 44583087499 2 [(2,0,1),(3,0,1),(41,0,1),(73,0,1),(271,0,1)],
  .minus 83122134991935569 3 [(2,0,4),(19,0,1),(6133,0,1),(44583087499,441,1)],
  .minus 46013315947 2 [(2,0,1),(3,0,1),(13,0,1),(167,0,1),(499,0,1)],
  .minus 1065668397332521 13 [(2,0,3),(3,0,1),(5,0,1),(193,0,1),(46013315947,443,1)],
  .minus 83122134991936639 3 [(2,0,1),(3,0,1),(13,0,1),(1065668397332521,444,1)],
  .minus 15647 5 [(2,0,1),(7823,0,1)],
  .minus 31307 2 [(2,0,1),(11,0,1),(1423,0,1)],
  .minus 187843 2 [(2,0,1),(3,0,1),(31307,447,1)],
  .minus 14276069 2 [(2,0,2),(19,0,1),(187843,448,1)],
  .minus 713803451 2 [(2,0,1),(5,0,2),(14276069,449,1)]
]
private def certs_3 : List Cert := [
  .minus 134195048789 2 [(2,0,2),(47,0,1),(713803451,450,1)],
  .minus 8398999713605933 2 [(2,0,2),(15647,446,1),(134195048789,451,1)],
  .minus 50393998281635599 3 [(2,0,1),(3,0,1),(8398999713605933,452,1)],
  .minus 126223 6 [(2,0,1),(3,0,1),(109,0,1)],
  .minus 1262231 11 [(2,0,1),(5,0,1),(126223,454,1)],
  .minus 50393998281636679 3 [(2,0,1),(3,0,1),(139,0,1),(1262231,455,1)],
  .minus 56101 7 [(2,0,2),(3,0,1),(5,0,2)],
  .minus 68402499016330903 3 [(2,0,1),(3,0,1),(1733,0,1),(56101,457,1)],
  .minus 62129 3 [(2,0,4),(11,0,1),(353,0,1)],
  .minus 592126895917 2 [(2,0,2),(3,0,2),(62129,459,1)],
  .minus 450016440896921 3 [(2,0,3),(5,0,1),(19,0,1),(592126895917,460,1)],
  .minus 68402499016331993 3 [(2,0,3),(19,0,1),(450016440896921,461,1)],
  .minus 14293739 2 [(2,0,1),(19,0,1),(509,0,1)],
  .minus 9891267389 2 [(2,0,2),(173,0,1),(14293739,463,1)],
  .minus 237390417337 5 [(2,0,3),(3,0,1),(9891267389,464,1)],
  .minus 488074698044873 3 [(2,0,3),(257,0,1),(237390417337,465,1)],
  .minus 21475286713974413 2 [(2,0,2),(11,0,1),(488074698044873,466,1)],
  .minus 145721 3 [(2,0,3),(5,0,1),(3643,0,1)],
  .minus 1748653 2 [(2,0,2),(3,0,1),(145721,468,1)],
  .minus 21475286713975513 7 [(2,0,3),(3,0,1),(11,0,1),(1748653,469,1)],
  .minus 45200100961 13 [(2,0,5),(3,0,2),(5,0,1),(7,0,3)],
  .minus 96547415652697 10 [(2,0,3),(3,0,1),(89,0,1),(45200100961,471,1)],
  .minus 98478363965750941 10 [(2,0,2),(3,0,1),(5,0,1),(17,0,1),(96547415652697,472,1)],
  .minus 28325573 2 [(2,0,2),(11,0,1),(37,0,1),(127,0,1)],
  .minus 3234100622849 3 [(2,0,9),(223,0,1),(28325573,474,1)],
  .minus 98478363965752051 12 [(2,0,1),(3,0,1),(5,0,2),(7,0,1),(29,0,1),(3234100622849,475,1)],
  .minus 83833 5 [(2,0,3),(3,0,1),(7,0,1),(499,0,1)],
  .minus 17683 5 [(2,0,1),(3,0,1),(7,0,1),(421,0,1)],
  .minus 2935379 2 [(2,0,1),(83,0,1),(17683,478,1)],
  .minus 5870759 11 [(2,0,1),(2935379,479,1)],
  .minus 11741519 11 [(2,0,1),(5870759,480,1)],
  .minus 9534113429 2 [(2,0,2),(7,0,1),(29,0,1),(11741519,481,1)],
  .minus 19182559946240569 13 [(2,0,3),(3,0,1),(83833,477,1),(9534113429,482,1)],
  .minus 972469 10 [(2,0,2),(3,0,2),(7,0,1),(17,0,1)],
  .minus 364354960231 6 [(2,0,1),(3,0,2),(5,0,1),(23,0,1),(181,0,1),(972469,484,1)],
  .minus 19182559946241689 3 [(2,0,3),(6581,0,1),(364354960231,485,1)],
  .minus 128626712407417247 5 [(2,0,1),(11,0,1),(19,0,1),(1861,0,1),(4111,0,1)],
  .minus 54151 6 [(2,0,1),(3,0,1),(5,0,2),(19,0,2)],
  .minus 98972250749 2 [(2,0,2),(7,0,3),(83,0,1),(337,0,1)],
  .minus 128626712407418377 5 [(2,0,3),(3,0,1),(54151,488,1),(98972250749,489,1)],
  .minus 3133128694309 2 [(2,0,2),(3,0,1),(3167,0,1),(7187,0,1)],
  .minus 31331286943091 2 [(2,0,1),(5,0,1),(3133128694309,491,1)],
  .minus 79017505670475503 5 [(2,0,1),(13,0,1),(97,0,1),(31331286943091,492,1)],
  .minus 420799 3 [(2,0,1),(3,0,1),(7,0,1),(43,0,1)],
  .minus 830883583 3 [(2,0,1),(3,0,6),(29,0,1)],
  .minus 79017505670476643 2 [(2,0,1),(113,0,1),(420799,494,1),(830883583,495,1)],
  .minus 89029217729 3 [(2,0,6),(11,0,1),(59,0,1),(569,0,1)],
  .minus 293464161465135373 2 [(2,0,2),(3,0,3),(23,0,1),(1327,0,1),(89029217729,497,1)],
  .minus 196879 6 [(2,0,1),(3,0,1),(11,0,1),(19,0,1)],
  .minus 8848343528467 2 [(2,0,1),(3,0,1),(13,0,1),(196879,499,1)],
  .minus 293464161465136523 2 [(2,0,1),(7,0,1),(23,0,1),(103,0,1),(8848343528467,500,1)],
  .minus 274262242333 5 [(2,0,2),(3,0,1),(13,0,1),(37,0,1),(1069,0,1)],
  .minus 58904398834827743 5 [(2,0,1),(7,0,1),(23,0,2),(29,0,1),(274262242333,502,1)],
  .minus 32143 6 [(2,0,1),(3,0,1),(11,0,1),(487,0,1)],
  .minus 58904398834828903 3 [(2,0,1),(3,0,2),(29,0,1),(41,0,1),(32143,504,1)],
  .minus 241004083 3 [(2,0,1),(3,0,1),(11,0,1),(1091,0,1)],
  .minus 67481143241 3 [(2,0,3),(5,0,1),(7,0,1),(241004083,506,1)],
  .minus 1277148116979167 5 [(2,0,1),(9463,0,1),(67481143241,507,1)],
  .minus 125160515463958367 5 [(2,0,1),(7,0,2),(1277148116979167,508,1)],
  .minus 865741 6 [(2,0,2),(3,0,1),(5,0,1),(47,0,1)],
  .minus 262413023029 2 [(2,0,2),(3,0,1),(13,0,1),(29,0,1),(67,0,1),(865741,510,1)],
  .minus 2624130230291 2 [(2,0,1),(5,0,1),(262413023029,511,1)],
  .minus 125160515463959537 3 [(2,0,4),(11,0,1),(271,0,1),(2624130230291,512,1)],
  .minus 16763 2 [(2,0,1),(17,0,2)],
  .minus 181042197317796421 6 [(2,0,2),(3,0,2),(5,0,1),(1009,0,1),(16763,514,1)],
  .minus 181042197317797601 3 [(2,0,5),(5,0,2),(313,0,1),(9719,0,1)],
  .minus 1772300168713 5 [(2,0,3),(3,0,2),(19,0,1),(1933,0,1)],
  .minus 83673835565278157 2 [(2,0,2),(11,0,1),(29,0,1),(37,0,1),(1772300168713,517,1)],
  .minus 12323 2 [(2,0,1),(61,0,1)],
  .minus 68263703 5 [(2,0,1),(13,0,1),(349,0,1)],
  .minus 1549515473431099 2 [(2,0,1),(3,0,1),(307,0,1),(12323,519,1),(68263703,520,1)],
  .minus 83673835565279347 11 [(2,0,1),(3,0,3),(1549515473431099,521,1)],
  .minus 354749163541 7 [(2,0,2),(3,0,1),(5,0,1),(11471,114,1)],
  .minus 399081457010391689 3 [(2,0,3),(13,0,1),(29,0,1),(373,0,1),(354749163541,523,1)],
  .minus 69341 3 [(2,0,2),(5,0,1),(3467,0,1)],
  .minus 138683 2 [(2,0,1),(69341,525,1)],
  .minus 470412737 3 [(2,0,6),(53,0,1),(138683,526,1)],
  .minus 38851387948831 6 [(2,0,1),(3,0,1),(5,0,1),(2753,0,1),(470412737,527,1)],
  .minus 466216655385973 2 [(2,0,2),(3,0,1),(38851387948831,528,1)],
  .minus 399081457010392889 3 [(2,0,3),(107,0,1),(466216655385973,529,1)],
  .minus 467250693994588501 6 [(2,0,2),(3,0,2),(5,0,3),(31,0,1),(233,0,1),(1307,0,1)],
  .minus 467250693994589711 13 [(2,0,1),(5,0,1),(67,0,1),(1409,0,1),(1433,0,1)],
  .minus 3240386761 11 [(2,0,3),(3,0,1),(5,0,1),(13,0,1),(89,0,1)],
  .minus 9325833098159 7 [(2,0,1),(1439,0,1),(3240386761,533,1)],
  .minus 80873624627234849 3 [(2,0,5),(271,0,1),(9325833098159,534,1)],
  .minus 117539 2 [(2,0,1),(17,0,1),(3457,0,1)],
  .minus 57338149201 13 [(2,0,4),(3,0,1),(5,0,2),(1559,0,1)],
  .minus 80873624627236069 2 [(2,0,2),(3,0,1),(117539,536,1),(57338149201,537,1)],
  .minus 11593423 5 [(2,0,1),(3,0,3),(17,0,1),(73,0,1)],
  .minus 2990227 3 [(2,0,1),(3,0,1),(73,0,1),(6827,0,1)],
  .minus 12828073831 3 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(13,0,1),(2990227,540,1)],
  .minus 892327717188081079 3 [(2,0,1),(3,0,1),(11593423,539,1),(12828073831,541,1)],
  .minus 12539 2 [(2,0,1),(6269,0,1)],
  .minus 330839 11 [(2,0,1),(83,0,1),(1993,0,1)],
  .minus 44332427 2 [(2,0,1),(67,0,1),(330839,544,1)],
  .minus 1517564144877691 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(13,0,1),(12539,543,1),(44332427,545,1)],
  .minus 892327717188082309 2 [(2,0,2),(3,0,1),(7,0,2),(1517564144877691,546,1)],
  .minus 51233239 3 [(2,0,1),(3,0,2),(7,0,1),(79,0,1)],
  .minus 433833743402503 3 [(2,0,1),(3,0,1),(23,0,1),(43,0,1),(1427,0,1),(51233239,548,1)],
  .minus 1059422001388912327 3 [(2,0,1),(3,0,1),(11,0,1),(37,0,1),(433833743402503,549,1)],
  .minus 265272871 6 [(2,0,1),(3,0,1),(5,0,1),(19,0,1),(41,0,1)],
  .minus 103657 5 [(2,0,3),(3,0,1),(7,0,1),(617,0,1)],
  .minus 414629 2 [(2,0,2),(103657,552,1)],
  .minus 249606659 2 [(2,0,1),(7,0,1),(43,0,1),(414629,553,1)],
  .minus 1996853273 3 [(2,0,3),(249606659,554,1)],
  .minus 1059422001388913567 5 [(2,0,1),(265272871,551,1),(1996853273,555,1)],
  .minus 13259 6 [(2,0,1),(7,0,1),(947,0,1)],
  .minus 43579 2 [(2,0,1),(3,0,4),(269,0,1)],
  .minus 366607465906577669 2 [(2,0,2),(37,0,1),(13259,557,1),(43579,558,1)],
  .minus 733214931813155339 2 [(2,0,1),(366607465906577669,559,1)],
  .minus 733214931813156589 7 [(2,0,2),(3,0,1),(443,0,1),(739,0,1),(6311,0,1)],
  .minus 2738051 2 [(2,0,1),(5,0,2),(7,0,1),(7823,0,1)],
  .minus 6177043057 5 [(2,0,4),(3,0,1),(47,0,1),(2738051,562,1)],
  .minus 542411771944351871 7 [(2,0,1),(5,0,1),(11,0,2),(31,0,1),(2341,0,1),(6177043057,563,1)],
  .minus 48397127281 11 [(2,0,4),(3,0,1),(5,0,1),(17,0,1),(71,0,1)],
  .minus 54241177194435313 5 [(2,0,4),(3,0,2),(43,0,1),(181,0,1),(48397127281,565,1)],
  .minus 542411771944353131 2 [(2,0,1),(5,0,1),(54241177194435313,566,1)],
  .minus 237689 3 [(2,0,3),(11,0,1),(37,0,1)],
  .minus 28771 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1)],
  .minus 238856843 2 [(2,0,1),(7,0,1),(593,0,1),(28771,569,1)],
  .minus 340641864934963 3 [(2,0,1),(3,0,1),(237689,568,1),(238856843,570,1)],
  .minus 882943713911424097 10 [(2,0,5),(3,0,4),(340641864934963,571,1)],
  .minus 1465963 2 [(2,0,1),(3,0,1),(263,0,1)],
  .minus 17597 2 [(2,0,2),(53,0,1)],
  .minus 134441081 3 [(2,0,3),(5,0,1),(191,0,1),(17597,574,1)],
  .minus 301148021441 6 [(2,0,6),(5,0,1),(7,0,1),(134441081,575,1)],
  .minus 882943713911425367 5 [(2,0,1),(1465963,573,1),(301148021441,576,1)],
  .minus 23559881 13 [(2,0,3),(5,0,1),(59,0,1),(67,0,1)],
  .minus 378193 5 [(2,0,4),(3,0,1),(7879,0,1)],
  .minus 3623845327 3 [(2,0,1),(3,0,1),(1597,0,1),(378193,579,1)],
  .minus 21743071963 2 [(2,0,1),(3,0,1),(3623845327,580,1)],
  .minus 1024528376045432807 5 [(2,0,1),(23559881,578,1),(21743071963,581,1)],
  .minus 19991 11 [(2,0,1),(5,0,1),(1999,0,1)],
  .minus 5930219119987 2 [(2,0,1),(3,0,2),(7,0,1),(107,0,1),(19991,583,1)],
  .minus 56918243113635227 2 [(2,0,1),(4799,0,1),(5930219119987,584,1)],
  .minus 1024528376045434087 3 [(2,0,1),(3,0,2),(56918243113635227,585,1)],
  .minus 86011 7 [(2,0,1),(3,0,1),(5,0,1),(47,0,1)],
  .minus 543097 10 [(2,0,3),(3,0,2),(19,0,1)],
  .minus 2980707563031238363 2 [(2,0,1),(3,0,1),(7,0,1),(86011,587,1),(543097,588,1)],
  .minus 9159683491381 7 [(2,0,2),(3,0,1),(5,0,1),(167,0,1),(859,0,1)],
  .minus 19107099763020767 5 [(2,0,1),(7,0,1),(149,0,1),(9159683491381,590,1)],
  .minus 2980707563031239653 7 [(2,0,2),(3,0,1),(13,0,1),(19107099763020767,591,1)],
  .minus 10099 2 [(2,0,1),(3,0,3),(11,0,1)],
  .minus 36074594161 17 [(2,0,4),(3,0,6),(5,0,1),(11,0,1)],
  .minus 6557711875774903 3 [(2,0,1),(3,0,2),(10099,593,1),(36074594161,594,1)],
  .minus 1141041866384833123 2 [(2,0,1),(3,0,1),(29,0,1),(6557711875774903,595,1)],
  .minus 4270597697 3 [(2,0,6),(31,0,1),(107,0,1)],
  .minus 1050567033463 3 [(2,0,1),(3,0,1),(41,0,1),(4270597697,597,1)],
  .minus 1323714462163381 6 [(2,0,2),(3,0,2),(5,0,1),(7,0,1),(1050567033463,598,1)],
  .minus 1141041866384834423 5 [(2,0,1),(431,0,1),(1323714462163381,599,1)]
]
private def certs_4 : List Cert := [
  .minus 93498382049591 7 [(2,0,1),(5,0,1),(7,0,4),(53,0,1),(4297,0,1)],
  .minus 186996764099183 5 [(2,0,1),(93498382049591,601,1)],
  .minus 191858679965761759 3 [(2,0,1),(3,0,3),(19,0,1),(186996764099183,602,1)],
  .minus 1918586799657617591 13 [(2,0,1),(5,0,1),(191858679965761759,603,1)],
  .minus 189389 2 [(2,0,2),(113,0,1)],
  .minus 378779 2 [(2,0,1),(189389,605,1)],
  .minus 1918586799657618901 6 [(2,0,2),(3,0,1),(5,0,2),(137,0,1),(378779,606,1)],
  .minus 1139675657 3 [(2,0,3),(7,0,1),(83,0,1),(359,0,1)],
  .minus 17231895933841 23 [(2,0,4),(3,0,3),(5,0,1),(7,0,1),(1139675657,608,1)],
  .minus 482493086147549 2 [(2,0,2),(7,0,1),(17231895933841,609,1)],
  .minus 605046330029026447 3 [(2,0,1),(3,0,1),(11,0,1),(19,0,1),(482493086147549,610,1)],
  .minus 37879 7 [(2,0,1),(3,0,1),(59,0,1)],
  .minus 127955263 5 [(2,0,1),(3,0,1),(563,0,1),(37879,612,1)],
  .minus 195050396527733 2 [(2,0,2),(179,0,1),(2129,0,1),(127955263,613,1)],
  .minus 605046330029027767 3 [(2,0,1),(3,0,1),(11,0,1),(47,0,1),(195050396527733,614,1)],
  .minus 63737 3 [(2,0,3),(31,0,1),(257,0,1)],
  .minus 336152738637311 7 [(2,0,1),(5,0,1),(7,0,2),(71,0,1),(63737,616,1)],
  .minus 2918478076849134103 5 [(2,0,1),(3,0,1),(1447,0,1),(336152738637311,617,1)],
  .minus 779707 3 [(2,0,1),(3,0,4),(4813,0,1)],
  .minus 46723 2 [(2,0,1),(3,0,1),(13,0,1),(599,0,1)],
  .minus 114284459 2 [(2,0,1),(1223,0,1),(46723,620,1)],
  .minus 467880575147 2 [(2,0,1),(23,0,1),(89,0,1),(114284459,621,1)],
  .minus 2918478076849135433 3 [(2,0,3),(779707,619,1),(467880575147,622,1)],
  .minus 1742731 3 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(5281,0,1)],
  .minus 179661624253 2 [(2,0,2),(3,0,1),(11,0,2),(71,0,1),(1742731,624,1)],
  .minus 561262914166373 2 [(2,0,2),(11,0,1),(71,0,1),(179661624253,625,1)],
  .minus 1954317467127310787 2 [(2,0,1),(1741,0,1),(561262914166373,626,1)],
  .minus 55846644397 5 [(2,0,2),(3,0,1),(43,0,1),(113,0,1),(199,0,1)],
  .minus 1954317467127312127 5 [(2,0,1),(3,0,2),(7,0,1),(29,0,1),(61,0,1),(157,0,1),(55846644397,628,1)],
  .minus 4207807301 2 [(2,0,2),(5,0,2),(4133,0,1)],
  .minus 1180351752204137089 7 [(2,0,7),(3,0,1),(17,0,1),(97,0,1),(443,0,1),(4207807301,630,1)],
  .minus 23173 5 [(2,0,2),(3,0,1),(1931,0,1)],
  .minus 929809 7 [(2,0,4),(3,0,2),(11,0,1)],
  .minus 52082321327 5 [(2,0,1),(7,0,1),(4001,0,1),(929809,633,1)],
  .minus 1180351752204138439 6 [(2,0,1),(3,0,1),(163,0,1),(23173,632,1),(52082321327,634,1)],
  .minus 36293 2 [(2,0,2),(43,0,1),(211,0,1)],
  .minus 2032409 3 [(2,0,3),(7,0,1),(36293,636,1)],
  .minus 512167069 2 [(2,0,2),(3,0,2),(7,0,1),(2032409,637,1)],
  .minus 5121670691 2 [(2,0,1),(5,0,1),(512167069,638,1)],
  .minus 3100208729310593 3 [(2,0,7),(4729,0,1),(5121670691,639,1)],
  .minus 1153277647303540597 2 [(2,0,2),(3,0,1),(31,0,1),(3100208729310593,640,1)],
  .minus 13267 3 [(2,0,1),(3,0,2),(11,0,1)],
  .minus 1153277647303541957 2 [(2,0,2),(7,0,1),(199,0,1),(379,0,1),(457,0,1),(13267,642,1)],
  .minus 402342697 5 [(2,0,3),(3,0,2),(7,0,1),(137,0,1)],
  .minus 75730551800129 3 [(2,0,6),(17,0,1),(173,0,1),(402342697,644,1)],
  .minus 9087666216015481 14 [(2,0,3),(3,0,1),(5,0,1),(75730551800129,645,1)],
  .minus 418032645936712127 5 [(2,0,1),(23,0,1),(9087666216015481,646,1)],
  .minus 324339923543 5 [(2,0,1),(347,0,1),(1367,0,1)],
  .minus 418032645936713497 5 [(2,0,3),(3,0,6),(13,0,1),(17,0,1),(324339923543,648,1)],
  .minus 118387 2 [(2,0,1),(3,0,2),(6577,0,1)],
  .minus 710323 2 [(2,0,1),(3,0,1),(118387,650,1)],
  .minus 4264779293 2 [(2,0,2),(19,0,1),(79,0,1),(710323,651,1)],
  .minus 449260380283207 3 [(2,0,1),(3,0,1),(97,0,1),(181,0,1),(4264779293,652,1)],
  .minus 1031501833130243273 6 [(2,0,3),(7,0,1),(41,0,1),(449260380283207,653,1)],
  .minus 677737 5 [(2,0,3),(3,0,2),(9413,0,1)],
  .minus 1031501833130244653 2 [(2,0,2),(11,0,1),(17,0,1),(191,0,1),(677737,655,1)],
  .minus 1667623 3 [(2,0,1),(3,0,1),(11,0,2),(2297,0,1)],
  .minus 1977800879 13 [(2,0,1),(593,0,1),(1667623,657,1)],
  .minus 34241741774560403 2 [(2,0,1),(17,0,1),(337,0,1),(1511,0,1),(1977800879,658,1)],
  .minus 3492657661005161107 22 [(2,0,1),(3,0,1),(17,0,1),(34241741774560403,659,1)],
  .minus 3492657661005162497 3 [(2,0,11),(7,0,1),(11,0,1),(439,0,1),(547,0,1)],
  .minus 3431657795858378003 2 [(2,0,1),(7,0,1),(263,0,1),(1693,0,1),(2861,0,1)],
  .minus 30509 2 [(2,0,2),(29,0,1),(263,0,1)],
  .minus 3431657795858379403 2 [(2,0,1),(3,0,1),(7,0,1),(383,0,1),(2417,0,1),(30509,663,1)],
  .minus 301797071 11 [(2,0,1),(5,0,1),(97,0,1),(241,0,1)],
  .minus 2635281932481539903 5 [(2,0,1),(11,0,1),(301797071,665,1)],
  .minus 2635281932481541313 3 [(2,0,6),(31,0,1),(827,0,1),(2341,0,1)],
  .minus 23369 3 [(2,0,3),(23,0,1)],
  .minus 9984196949838014041 7 [(2,0,3),(3,0,1),(5,0,1),(5557,0,1),(23369,668,1)],
  .minus 21107 2 [(2,0,1),(61,0,1),(173,0,1)],
  .minus 379927 5 [(2,0,1),(3,0,2),(21107,670,1)],
  .minus 9984196949838015461 2 [(2,0,2),(5,0,1),(89,0,1),(241,0,1),(379927,671,1)],
  .minus 4384951 6 [(2,0,1),(3,0,1),(5,0,2),(23,0,1)],
  .minus 201707747 2 [(2,0,1),(23,0,1),(4384951,673,1)],
  .minus 30256162051 10 [(2,0,1),(3,0,1),(5,0,2),(201707747,674,1)],
  .minus 2195871217013377 11 [(2,0,7),(3,0,4),(7,0,1),(30256162051,675,1)],
  .minus 4606937813294064947 2 [(2,0,1),(1049,0,1),(2195871217013377,676,1)],
  .minus 14431 3 [(2,0,1),(3,0,1),(5,0,1),(13,0,1)],
  .minus 40089319 3 [(2,0,1),(3,0,1),(463,0,1),(14431,678,1)],
  .minus 4606937813294066377 11 [(2,0,3),(3,0,2),(7,0,1),(40089319,679,1)],
  .minus 446767 3 [(2,0,1),(3,0,1),(19,0,1),(3919,0,1)],
  .minus 12899138381 2 [(2,0,2),(5,0,1),(19,0,1),(839,0,1)],
  .minus 4253027105513399527 3 [(2,0,1),(3,0,2),(41,0,1),(446767,681,1),(12899138381,682,1)],
  .minus 120079 3 [(2,0,1),(3,0,2),(7,0,1),(953,0,1)],
  .minus 480317 2 [(2,0,2),(120079,684,1)],
  .minus 6724439 7 [(2,0,1),(7,0,1),(480317,685,1)],
  .minus 4253027105513400967 3 [(2,0,1),(3,0,5),(6724439,686,1)],
  .minus 7341904723 2 [(2,0,1),(3,0,1),(19,0,1),(1579,0,1)],
  .minus 9808299410025809701 10 [(2,0,2),(3,0,2),(5,0,2),(7,0,1),(53,0,1),(4001,0,1),(7341904723,688,1)],
  .minus 148747 2 [(2,0,1),(3,0,1),(13,0,1),(1907,0,1)],
  .minus 594989 2 [(2,0,2),(148747,690,1)],
  .minus 9808299410025811151 7 [(2,0,1),(5,0,2),(107,0,1),(409,0,1),(594989,691,1)],
  .minus 39521 3 [(2,0,5),(5,0,1),(13,0,1)],
  .minus 79043 2 [(2,0,1),(39521,693,1)],
  .minus 347651 2 [(2,0,1),(5,0,2),(17,0,1)],
  .minus 27356657191 6 [(2,0,1),(3,0,1),(5,0,1),(43,0,1),(61,0,1),(347651,695,1)],
  .minus 43247045086964261 2 [(2,0,2),(5,0,1),(79043,694,1),(27356657191,696,1)],
  .minus 16952841674089990313 3 [(2,0,3),(7,0,2),(43247045086964261,697,1)],
  .minus 178151 7 [(2,0,1),(5,0,2),(7,0,1),(509,0,1)],
  .minus 124823 5 [(2,0,1),(139,0,1),(449,0,1)],
  .minus 6740443 13 [(2,0,1),(3,0,3),(124823,700,1)],
  .minus 67404431 29 [(2,0,1),(5,0,1),(6740443,701,1)],
  .minus 184418523217 7 [(2,0,4),(3,0,2),(19,0,1),(67404431,702,1)],
  .minus 16952841674089991773 6 [(2,0,2),(3,0,1),(43,0,1),(178151,699,1),(184418523217,703,1)],
  .minus 13331 2 [(2,0,1),(5,0,1),(31,0,1)],
  .minus 414329 3 [(2,0,3),(67,0,1),(773,0,1)],
  .minus 37699 3 [(2,0,1),(3,0,1),(61,0,1)],
  .minus 13571641 7 [(2,0,3),(3,0,2),(5,0,1),(37699,707,1)],
  .minus 11246248887779 2 [(2,0,1),(414329,706,1),(13571641,708,1)],
  .minus 13193289465222402713 3 [(2,0,3),(11,0,1),(13331,705,1),(11246248887779,709,1)],
  .minus 8021053 2 [(2,0,2),(3,0,3),(13,0,1),(29,0,1)],
  .minus 192505273 5 [(2,0,3),(3,0,1),(8021053,711,1)],
  .minus 13193289465222404183 5 [(2,0,1),(47,0,1),(192505273,712,1)],
  .minus 5037181 2 [(2,0,2),(3,0,1),(5,0,1),(37,0,1),(2269,0,1)],
  .minus 3526026701 3 [(2,0,2),(5,0,2),(7,0,1),(5037181,714,1)],
  .minus 21727376531563 2 [(2,0,1),(3,0,1),(13,0,1),(79,0,1),(3526026701,715,1)],
  .minus 86909506126253 2 [(2,0,2),(21727376531563,716,1)],
  .minus 19732977184977996157 2 [(2,0,2),(3,0,2),(7,0,1),(17,0,1),(53,0,1),(86909506126253,717,1)],
  .minus 14249 3 [(2,0,3),(13,0,1),(137,0,1)],
  .minus 2735809 11 [(2,0,6),(3,0,1),(14249,719,1)],
  .minus 661558843535537 3 [(2,0,4),(2735809,720,1)],
  .minus 19732977184977997637 2 [(2,0,2),(7457,0,1),(661558843535537,721,1)],
  .minus 24989 2 [(2,0,2),(6247,0,1)],
  .minus 4248131 2 [(2,0,1),(5,0,1),(17,0,1),(24989,723,1)],
  .minus 7562321651334729221 2 [(2,0,2),(5,0,1),(5659,0,1),(4248131,724,1)],
  .minus 48907 2 [(2,0,1),(3,0,2),(11,0,1),(13,0,1)],
  .minus 486135581 2 [(2,0,2),(5,0,1),(7,0,1),(71,0,1),(48907,726,1)],
  .minus 7562321651334730711 3 [(2,0,1),(3,0,1),(5,0,1),(486135581,727,1)],
  .minus 17293 7 [(2,0,2),(3,0,1),(11,0,1),(131,0,1)],
  .minus 691721 3 [(2,0,3),(5,0,1),(17293,729,1)],
  .minus 358311479 7 [(2,0,1),(7,0,1),(37,0,1),(691721,730,1)],
  .minus 24009735584833 5 [(2,0,6),(3,0,1),(349,0,1),(358311479,731,1)],
  .minus 27920969531073465367 3 [(2,0,1),(3,0,1),(13,0,1),(17,0,1),(877,0,1),(24009735584833,732,1)],
  .minus 235241 3 [(2,0,3),(5,0,1),(5881,0,1)],
  .minus 519882611 2 [(2,0,1),(5,0,1),(13,0,1),(17,0,1),(235241,734,1)],
  .minus 221469992287 3 [(2,0,1),(3,0,1),(71,0,1),(519882611,735,1)],
  .minus 27920969531073466867 3 [(2,0,1),(3,0,2),(19,0,1),(449,0,1),(821,0,1),(221469992287,736,1)],
  .minus 105899 2 [(2,0,1),(13,0,1),(4073,0,1)],
  .minus 6565739 2 [(2,0,1),(31,0,1),(105899,738,1)],
  .minus 86154163297 7 [(2,0,5),(3,0,1),(41,0,1),(1823,0,1)],
  .minus 6787988999657777797 6 [(2,0,2),(3,0,1),(6565739,739,1),(86154163297,740,1)],
  .minus 545730312607 3 [(2,0,1),(3,0,1),(809,0,1),(1321,0,1)],
  .minus 6787988999657779307 2 [(2,0,1),(53,0,1),(271,0,1),(433,0,1),(545730312607,742,1)],
  .minus 12923 2 [(2,0,1),(7,0,1),(13,0,1)],
  .minus 8765511847 7 [(2,0,1),(3,0,1),(7,0,1),(13,0,2),(101,0,1)],
  .minus 1003738761599971 2 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(347,0,1),(8765511847,745,1)],
  .minus 25942632032312850467 2 [(2,0,1),(12923,744,1),(1003738761599971,746,1)],
  .minus 128669 2 [(2,0,2),(19,0,1),(1693,0,1)],
  .minus 257339 2 [(2,0,1),(128669,748,1)],
  .minus 2058713 3 [(2,0,3),(257339,749,1)]
]
private def certs_5 : List Cert := [
  .minus 41775404197 34 [(2,0,2),(3,0,1),(19,0,1),(89,0,1),(2058713,750,1)],
  .minus 25942632032312851987 3 [(2,0,1),(3,0,5),(13,0,1),(227,0,1),(433,0,1),(41775404197,751,1)],
  .minus 112129 7 [(2,0,9)],
  .minus 17678654157568189057 7 [(2,0,7),(3,0,1),(17,0,1),(359,0,1),(112129,753,1)],
  .minus 80911 3 [(2,0,1),(3,0,2),(5,0,1),(29,0,1)],
  .minus 85331 2 [(2,0,1),(5,0,1),(7,0,1),(23,0,1)],
  .minus 228857743 3 [(2,0,1),(3,0,2),(149,0,1),(85331,756,1)],
  .minus 8238878749 6 [(2,0,2),(3,0,2),(228857743,757,1)],
  .minus 86660069399844071 17 [(2,0,1),(5,0,1),(13,0,1),(80911,755,1),(8238878749,758,1)],
  .minus 173320138799688143 5 [(2,0,1),(86660069399844071,759,1)],
  .minus 17678654157568190587 5 [(2,0,1),(3,0,1),(17,0,1),(173320138799688143,760,1)],
  .minus 1215587 2 [(2,0,1),(263,0,1),(2311,0,1)],
  .minus 20313851197465407889 7 [(2,0,4),(3,0,2),(19,0,1),(79,0,1),(1215587,762,1)],
  .minus 221723 2 [(2,0,1),(59,0,1),(1879,0,1)],
  .minus 20313851197465409429 2 [(2,0,2),(13,0,1),(1013,0,1),(221723,764,1)],
  .minus 13626997 2 [(2,0,2),(3,0,1),(17,0,1),(67,0,1)],
  .minus 2295171916848380837 2 [(2,0,2),(7,0,2),(17,0,1),(13626997,766,1)],
  .minus 18361375334787046697 3 [(2,0,3),(2295171916848380837,767,1)],
  .minus 242633 3 [(2,0,3),(13,0,1),(2333,0,1)],
  .minus 1330337 3 [(2,0,5),(7,0,1),(5939,0,1)],
  .minus 150149815843 3 [(2,0,1),(3,0,1),(13,0,1),(1447,0,1),(1330337,770,1)],
  .minus 72862600534869239 19 [(2,0,1),(242633,769,1),(150149815843,771,1)],
  .minus 1020076407488169347 2 [(2,0,1),(7,0,1),(72862600534869239,772,1)],
  .minus 18361375334787048247 3 [(2,0,1),(3,0,2),(1020076407488169347,773,1)],
  .minus 54145919241596772721 7 [(2,0,4),(3,0,2),(5,0,1),(13,0,1),(193,0,1),(313,0,1),(439,0,1)],
  .minus 14387 2 [(2,0,1),(7193,0,1)],
  .minus 10358641 11 [(2,0,4),(3,0,2),(5,0,1),(14387,776,1)],
  .minus 54145919241596774281 33 [(2,0,3),(3,0,1),(5,0,1),(13,0,1),(61,0,1),(10358641,777,1)],
  .minus 67003 2 [(2,0,1),(3,0,1),(13,0,1),(859,0,1)],
  .minus 99298447 3 [(2,0,1),(3,0,1),(13,0,1),(19,0,1),(67003,779,1)],
  .minus 77849982449 6 [(2,0,4),(7,0,2),(99298447,780,1)],
  .minus 92489057256472962493 2 [(2,0,2),(3,0,1),(11,0,1),(19,0,1),(307,0,1),(1543,0,1),(77849982449,781,1)],
  .minus 236238493 5 [(2,0,2),(3,0,1),(7,0,1),(983,0,1)],
  .minus 92489057256472964063 5 [(2,0,1),(23,0,1),(236238493,783,1)],
  .minus 182227501 2 [(2,0,2),(3,0,2),(5,0,4)],
  .minus 66601 7 [(2,0,3),(3,0,2),(5,0,2)],
  .minus 2435998177 11 [(2,0,5),(3,0,2),(127,0,1),(66601,786,1)],
  .minus 82823938019 2 [(2,0,1),(17,0,1),(2435998177,787,1)],
  .minus 120742393985450084153 3 [(2,0,3),(182227501,785,1),(82823938019,788,1)],
  .minus 5804737 10 [(2,0,6),(3,0,1),(7,0,2)],
  .minus 133337600831 7 [(2,0,1),(5,0,1),(7,0,1),(31,0,1),(661,0,1)],
  .minus 120742393985450085733 5 [(2,0,2),(3,0,1),(13,0,1),(5804737,790,1),(133337600831,791,1)],
  .minus 10657 7 [(2,0,5),(3,0,2)],
  .minus 393373 5 [(2,0,2),(3,0,2),(7,0,2)],
  .minus 627709 2 [(2,0,2),(3,0,1),(17,0,2)],
  .minus 281213633 3 [(2,0,6),(7,0,1),(627709,795,1)],
  .minus 4867361419980797 2 [(2,0,2),(11,0,1),(393373,794,1),(281213633,796,1)],
  .minus 103742941305470707259 2 [(2,0,1),(10657,793,1),(4867361419980797,797,1)],
  .minus 160113850693 2 [(2,0,2),(3,0,1),(191,0,1),(193,0,1)],
  .minus 103742941305470708849 3 [(2,0,4),(59,0,1),(379,0,1),(1811,0,1),(160113850693,799,1)],
  .minus 26711 11 [(2,0,1),(5,0,1),(2671,0,1)],
  .minus 26148638358841 13 [(2,0,3),(3,0,1),(5,0,1),(109,0,1),(26711,801,1)],
  .minus 23690666353109947 2 [(2,0,1),(3,0,1),(151,0,1),(26148638358841,802,1)],
  .minus 48186815362225632199 3 [(2,0,1),(3,0,2),(113,0,1),(23690666353109947,803,1)],
  .minus 313081 11 [(2,0,3),(3,0,1),(5,0,1),(2609,0,1)],
  .minus 933329 6 [(2,0,4),(11,0,1),(5303,0,1)],
  .minus 620611518577 5 [(2,0,4),(3,0,1),(7,0,1),(1979,0,1),(933329,806,1)],
  .minus 2482446074309 2 [(2,0,2),(620611518577,807,1)],
  .minus 48186815362225633799 17 [(2,0,1),(31,0,1),(313081,805,1),(2482446074309,808,1)],
  .minus 33289 17 [(2,0,3),(3,0,1),(19,0,1)],
  .minus 128155882324029126377 3 [(2,0,3),(47,0,1),(6073,0,1),(33289,810,1)],
  .minus 328344217141 2 [(2,0,2),(3,0,1),(5,0,1),(31,0,1),(41,0,1),(2069,0,1)],
  .minus 128155882324029127987 11 [(2,0,1),(3,0,1),(11,0,1),(977,0,1),(6053,0,1),(328344217141,812,1)],
  .minus 63761959 7 [(2,0,1),(3,0,3),(13,0,1),(61,0,1)],
  .minus 37000050532982734598617 7 [(2,0,3),(3,0,1),(23,0,1),(263,0,1),(63761959,814,1)],
  .minus 12487 3 [(2,0,1),(3,0,1),(2081,0,1)],
  .minus 129771731 2 [(2,0,1),(5,0,1),(11,0,1),(277,0,1)],
  .minus 328582022893 2 [(2,0,2),(3,0,1),(211,0,1),(129771731,817,1)],
  .minus 37000050532982734600237 2 [(2,0,2),(3,0,1),(47,0,1),(59,0,1),(271,0,1),(12487,816,1),(328582022893,818,1)],
  .minus 87953146031629255873 7 [(2,0,6),(3,0,1),(11,0,1),(97,0,1),(773,0,1),(2377,0,1)],
  .minus 412939 2 [(2,0,1),(3,0,4),(2549,0,1)],
  .minus 43976573015814628751 7 [(2,0,1),(5,0,4),(11,0,1),(3571,0,1),(412939,821,1)],
  .minus 87953146031629257503 5 [(2,0,1),(43976573015814628751,822,1)],
  .minus 152270002826503 3 [(2,0,1),(3,0,1),(11,0,1),(29,0,1),(137,0,1),(617,0,1)],
  .minus 913620016959019 3 [(2,0,1),(3,0,1),(152270002826503,824,1)],
  .minus 37700314385489916706517 2 [(2,0,2),(67,0,1),(107,0,1),(1439,0,1),(913620016959019,825,1)],
  .minus 1072457 3 [(2,0,3),(7,0,1),(11,0,1),(1741,0,1)],
  .minus 24702974539 2 [(2,0,1),(3,0,1),(11,0,1),(349,0,1),(1072457,827,1)],
  .minus 2127077092388282369 3 [(2,0,13),(23,0,1),(457,0,1),(24702974539,828,1)],
  .minus 37700314385489916708157 6 [(2,0,2),(3,0,1),(7,0,1),(211,0,1),(2127077092388282369,829,1)],
  .minus 61787993 3 [(2,0,3),(7,0,1),(151,0,1)],
  .minus 9000086373754268790523 3 [(2,0,1),(3,0,1),(7,0,1),(29,0,1),(67,0,1),(61787993,831,1)],
  .minus 36000345495017075162093 2 [(2,0,2),(9000086373754268790523,832,1)],
  .minus 36787 2 [(2,0,1),(3,0,1),(6131,0,1)],
  .minus 16633 5 [(2,0,3),(3,0,3)],
  .minus 22321487 5 [(2,0,1),(11,0,1),(61,0,1),(16633,835,1)],
  .minus 18000172747508537581871 13 [(2,0,1),(5,0,1),(7,0,1),(36787,834,1),(22321487,836,1)],
  .minus 36000345495017075163743 5 [(2,0,1),(18000172747508537581871,837,1)],
  .minus 9013441 7 [(2,0,6),(3,0,1),(5,0,1),(41,0,1)],
  .minus 39753026000841430736202739 2 [(2,0,1),(3,0,1),(17,0,1),(71,0,1),(113,0,1),(9013441,839,1)],
  .minus 70841 3 [(2,0,3),(5,0,1),(7,0,1)],
  .minus 6737347 2 [(2,0,1),(3,0,2),(7,0,1),(11,0,1),(4861,0,1)],
  .minus 85699214027162273 3 [(2,0,5),(23,0,1),(6737347,842,1)],
  .minus 171398428054324547 2 [(2,0,1),(85699214027162273,843,1)],
  .minus 39753026000841430736204399 11 [(2,0,1),(1637,0,1),(70841,841,1),(171398428054324547,844,1)],
  .minus 183001813 13 [(2,0,2),(3,0,1),(7,0,1),(281,0,1)],
  .minus 1830018131 2 [(2,0,1),(5,0,1),(183001813,846,1)],
  .minus 4501844602261 6 [(2,0,2),(3,0,1),(5,0,1),(41,0,1),(1830018131,847,1)],
  .minus 15400819388024085523 2 [(2,0,1),(3,0,1),(13,0,1),(61,0,1),(719,0,1),(4501844602261,848,1)],
  .minus 77371252474330921813868321 3 [(2,0,5),(5,0,1),(17,0,1),(1847,0,1),(15400819388024085523,849,1)],
  .minus 187721 11 [(2,0,3),(5,0,1),(13,0,1)],
  .minus 1033098528250897 5 [(2,0,4),(3,0,1),(61,0,1),(187721,851,1)],
  .minus 9178084516527985980293 2 [(2,0,2),(7,0,1),(97,0,1),(3271,0,1),(1033098528250897,852,1)],
  .minus 77371252474330921813869991 3 [(2,0,1),(3,0,1),(5,0,1),(281,0,1),(9178084516527985980293,853,1)],
  .minus 33739 2 [(2,0,1),(3,0,1),(5623,0,1)],
  .minus 875324147 2 [(2,0,1),(47,0,1),(983,0,1)],
  .minus 59065122791267 2 [(2,0,1),(33739,855,1),(875324147,856,1)],
  .minus 3000018942319160744173 2 [(2,0,2),(3,0,2),(17,0,1),(149,0,1),(557,0,1),(59065122791267,857,1)],
  .minus 36000227307829928930077 2 [(2,0,2),(3,0,1),(3000018942319160744173,858,1)],
  .minus 44053 2 [(2,0,2),(3,0,1),(3671,0,1)],
  .minus 38447 5 [(2,0,1),(47,0,1),(409,0,1)],
  .minus 230683 2 [(2,0,1),(3,0,1),(38447,861,1)],
  .minus 36000227307829928931757 5 [(2,0,2),(3,0,2),(103,0,1),(157,0,1),(44053,860,1),(230683,862,1)],
  .minus 468641 3 [(2,0,5),(5,0,1),(29,0,1)],
  .minus 355229879 7 [(2,0,1),(379,0,1),(468641,864,1)],
  .minus 1066400096759 7 [(2,0,1),(19,0,1),(79,0,1),(355229879,865,1)],
  .minus 3508456318337111 7 [(2,0,1),(5,0,1),(7,0,1),(47,0,1),(1066400096759,866,1)],
  .minus 4601311025550610228138711 6 [(2,0,1),(3,0,2),(5,0,1),(11,0,1),(13,0,1),(181,0,1),(563,0,1),(3508456318337111,867,1)],
  .minus 198829 6 [(2,0,2),(3,0,3),(7,0,1)],
  .minus 10997221 10 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(23,0,1)],
  .minus 109972211 2 [(2,0,1),(5,0,1),(10997221,870,1)],
  .minus 726476425867 2 [(2,0,1),(3,0,2),(367,0,1),(109972211,871,1)],
  .minus 4358858555203 2 [(2,0,1),(3,0,1),(726476425867,872,1)],
  .minus 4601311025550610228140401 6 [(2,0,4),(5,0,2),(13,0,1),(1021,0,1),(198829,869,1),(4358858555203,873,1)],
  .minus 12377 6 [(2,0,3),(7,0,1),(13,0,1)],
  .minus 841637 2 [(2,0,2),(17,0,1),(12377,875,1)],
  .minus 92503546417588590527 5 [(2,0,1),(11,0,1),(23,0,1),(223,0,1),(841637,876,1)],
  .minus 41352847 5 [(2,0,1),(3,0,1),(41,0,1),(97,0,1)],
  .minus 372822159893 3 [(2,0,2),(7,0,2),(13,0,1),(29,0,1),(41,0,1)],
  .minus 92503546417588592227 2 [(2,0,1),(3,0,1),(41352847,878,1),(372822159893,879,1)],
  .minus 8430769 11 [(2,0,4),(3,0,2),(127,0,1)],
  .minus 7153783033949 2 [(2,0,2),(37,0,1),(107,0,1),(1597,0,1)],
  .minus 708664733765282327176751 22 [(2,0,1),(5,0,3),(47,0,1),(8430769,881,1),(7153783033949,882,1)],
  .minus 14157709 2 [(2,0,2),(3,0,1),(193,0,1),(6113,0,1)],
  .minus 56630837 2 [(2,0,2),(14157709,884,1)],
  .minus 708664733765282327178461 2 [(2,0,2),(5,0,1),(7,0,1),(449,0,1),(56630837,885,1)],
  .minus 150089 3 [(2,0,3),(73,0,1)],
  .minus 1800001220666271129007 3 [(2,0,1),(3,0,1),(43,0,1),(71,0,1),(971,0,1),(1811,0,1),(150089,887,1)],
  .minus 77371252469118998209236889 7 [(2,0,3),(3,0,3),(199,0,1),(1800001220666271129007,888,1)],
  .minus 130746221 3 [(2,0,2),(5,0,1),(11,0,1),(19,0,1),(31,0,1)],
  .minus 4515483267893968703 5 [(2,0,1),(83,0,1),(130746221,890,1)],
  .minus 9030966535787937407 5 [(2,0,1),(4515483267893968703,891,1)],
  .minus 690814754188562484011059 3 [(2,0,1),(3,0,1),(11,0,1),(19,0,1),(61,0,1),(9030966535787937407,892,1)],
  .minus 77371252469118998209238609 3 [(2,0,4),(7,0,1),(690814754188562484011059,893,1)],
  .minus 380117 2 [(2,0,2),(11,0,1),(53,0,1)],
  .minus 6830398939865723 2 [(2,0,1),(13,0,1),(419,0,1),(1499,0,1),(3319,0,1)],
  .minus 77371252463983183081811801 3 [(2,0,3),(5,0,2),(149,0,1),(380117,895,1),(6830398939865723,896,1)],
  .minus 363971591 7 [(2,0,1),(5,0,1),(37,0,1),(59,0,1)],
  .minus 114161 3 [(2,0,4),(5,0,1),(1427,0,1)],
  .minus 13927643 2 [(2,0,1),(61,0,1),(114161,899,1)]
]
private def certs_6 : List Cert := [
  .minus 21504280793 3 [(2,0,3),(193,0,1),(13927643,900,1)],
  .minus 393657364196659 2 [(2,0,1),(3,0,4),(113,0,1),(21504280793,901,1)],
  .minus 286560194311048826228939 2 [(2,0,1),(363971591,898,1),(393657364196659,902,1)],
  .minus 77371252463983183081813531 2 [(2,0,1),(3,0,3),(5,0,1),(286560194311048826228939,903,1)],
  .minus 578327 5 [(2,0,1),(7,0,1),(101,0,1)],
  .minus 178081212378533753 3 [(2,0,3),(6353,0,1),(578327,905,1)],
  .minus 130711609885843774703 5 [(2,0,1),(367,0,1),(178081212378533753,906,1)],
  .minus 1338296467 2 [(2,0,1),(3,0,1),(13,0,2),(29,0,1),(71,0,1)],
  .minus 31264451 2 [(2,0,1),(5,0,2),(7,0,3)],
  .minus 48835072463 5 [(2,0,1),(11,0,1),(71,0,1),(31264451,909,1)],
  .minus 130711609885843776443 2 [(2,0,1),(1338296467,908,1),(48835072463,910,1)],
  .minus 87041 3 [(2,0,10)],
  .minus 958843657 5 [(2,0,3),(3,0,4),(17,0,1),(87041,912,1)],
  .minus 36207649 17 [(2,0,5),(3,0,4),(61,0,1)],
  .minus 29328195691 2 [(2,0,1),(3,0,4),(5,0,1),(36207649,914,1)],
  .minus 41294099532929 6 [(2,0,7),(11,0,1),(29328195691,915,1)],
  .minus 475135024904107611376237 2 [(2,0,2),(3,0,1),(958843657,913,1),(41294099532929,916,1)],
  .minus 26865269 2 [(2,0,2),(2141,0,1)],
  .minus 53730539 2 [(2,0,1),(26865269,918,1)],
  .minus 37097 3 [(2,0,3),(4637,0,1)],
  .minus 28537 5 [(2,0,3),(3,0,1),(29,0,1)],
  .minus 18948569 3 [(2,0,3),(83,0,1),(28537,921,1)],
  .minus 260085973751411 2 [(2,0,1),(5,0,1),(37,0,1),(37097,920,1),(18948569,922,1)],
  .minus 475135024904107611377987 2 [(2,0,1),(17,0,1),(53730539,919,1),(260085973751411,923,1)],
  .minus 20023011373 6 [(2,0,2),(3,0,1),(7,0,1),(13,0,1),(29,0,1),(67,0,1)],
  .minus 80092045493 2 [(2,0,2),(20023011373,925,1)],
  .minus 169206313037524085550011021 2 [(2,0,2),(5,0,1),(19,0,1),(80092045493,926,1)],
  .minus 32887 3 [(2,0,1),(3,0,4),(7,0,1)],
  .minus 6445853 3 [(2,0,2),(7,0,2),(32887,928,1)],
  .minus 31163680339439 7 [(2,0,1),(79,0,1),(83,0,1),(1409,0,1)],
  .minus 169206313037524085550012781 10 [(2,0,2),(3,0,1),(5,0,1),(101,0,1),(139,0,1),(6445853,929,1),(31163680339439,930,1)],
  .minus 26080213 2 [(2,0,2),(3,0,1),(109,0,1),(127,0,1)],
  .minus 86454343 5 [(2,0,1),(3,0,2),(13,0,1),(53,0,1)],
  .minus 361023337029651191344064387 2 [(2,0,1),(26080213,932,1),(86454343,933,1)],
  .minus 869289221 2 [(2,0,2),(5,0,1),(17,0,1),(421,0,1)],
  .minus 36809 3 [(2,0,3),(43,0,1)],
  .minus 1348404723466267 2 [(2,0,1),(3,0,1),(7549,0,1),(36809,936,1)],
  .minus 361023337029651191344066157 2 [(2,0,2),(7,0,1),(11,0,1),(869289221,935,1),(1348404723466267,937,1)],
  .minus 14347 3 [(2,0,1),(3,0,2),(797,0,1)],
  .minus 57389 2 [(2,0,2),(14347,939,1)],
  .minus 988357 6 [(2,0,2),(3,0,1),(23,0,1),(3581,0,1)],
  .minus 1212342669524489039 11 [(2,0,1),(41,0,1),(467,0,1),(988357,941,1)],
  .minus 4591958808448499496305287 3 [(2,0,1),(3,0,1),(11,0,1),(57389,940,1),(1212342669524489039,942,1)],
  .minus 2487021973 5 [(2,0,2),(3,0,1),(61,0,1),(107,0,1)],
  .minus 1758629 2 [(2,0,2),(139,0,1),(3163,0,1)],
  .minus 21103549 2 [(2,0,2),(3,0,1),(1758629,945,1)],
  .minus 8188177013 2 [(2,0,2),(97,0,1),(21103549,946,1)],
  .minus 40138443717727 5 [(2,0,1),(3,0,1),(19,0,1),(43,0,1),(8188177013,947,1)],
  .minus 4591958808448499496307067 2 [(2,0,1),(23,0,1),(2487021973,944,1),(40138443717727,948,1)],
  .minus 124121 3 [(2,0,3),(5,0,1),(29,0,1)],
  .minus 292249 19 [(2,0,3),(3,0,4)],
  .minus 23103452447 5 [(2,0,1),(29,0,2),(47,0,1),(292249,951,1)],
  .minus 199890572137560908423 5 [(2,0,1),(7,0,1),(13,0,1),(383,0,1),(124121,950,1),(23103452447,952,1)],
  .minus 1201043 2 [(2,0,1),(67,0,1),(8963,0,1)],
  .minus 2402087 5 [(2,0,1),(1201043,954,1)],
  .minus 199890572137560910213 2 [(2,0,2),(3,0,1),(17,0,1),(41,0,1),(2402087,955,1)],
  .minus 900593 3 [(2,0,4),(7,0,1),(11,0,1)],
  .minus 2957547413 2 [(2,0,2),(821,0,1),(900593,957,1)],
  .minus 77371252462661037114474313 5 [(2,0,3),(3,0,1),(47,0,1),(509,0,1),(2957547413,958,1)],
  .minus 1023133 2 [(2,0,2),(3,0,1),(11,0,1),(23,0,1)],
  .minus 77371252462661037114476113 5 [(2,0,4),(3,0,1),(13,0,1),(71,0,1),(8221,0,1),(1023133,960,1)],
  .minus 1829459 2 [(2,0,1),(349,0,1),(2621,0,1)],
  .minus 13679 7 [(2,0,1),(7,0,1),(977,0,1)],
  .minus 57450082193833727 10 [(2,0,1),(17,0,1),(313,0,1),(601,0,1),(13679,963,1)],
  .minus 1034101479489007087 3 [(2,0,1),(3,0,2),(57450082193833727,964,1)],
  .minus 10341014794890070871 26 [(2,0,1),(5,0,1),(1034101479489007087,965,1)],
  .minus 227021551027737529987065469 6 [(2,0,2),(3,0,1),(1829459,962,1),(10341014794890070871,966,1)],
  .minus 5050849 13 [(2,0,5),(3,0,1),(11,0,1),(4783,0,1)],
  .minus 112658961108924189199 3 [(2,0,1),(3,0,2),(23,0,1),(1093,0,1),(5050849,968,1)],
  .minus 227021551027737529987067279 7 [(2,0,1),(23,0,1),(71,0,1),(617,0,1),(112658961108924189199,969,1)],
  .minus 7593529 7 [(2,0,3),(3,0,1),(41,0,1),(7717,0,1)],
  .minus 604462916099961329403989 2 [(2,0,2),(17,0,1),(1949,0,1),(7593529,971,1)],
  .minus 4401799 3 [(2,0,1),(3,0,1),(367,0,1)],
  .minus 604462916099961329405809 7 [(2,0,4),(3,0,1),(11,0,1),(23,0,1),(1327,0,1),(4401799,973,1)],
  .minus 404367281 3 [(2,0,4),(5,0,1),(863,0,1)],
  .minus 4301894477035543 3 [(2,0,1),(3,0,1),(73,0,1),(107,0,1),(227,0,1),(404367281,975,1)],
  .minus 6166696902518818321813 2 [(2,0,2),(3,0,3),(13,0,1),(1021,0,1),(4301894477035543,976,1)],
  .minus 37000181415112909930879 6 [(2,0,1),(3,0,1),(6166696902518818321813,977,1)],
  .minus 36479 7 [(2,0,1),(13,0,1),(23,0,1)],
  .minus 42257 3 [(2,0,4),(19,0,1)],
  .minus 1605767 5 [(2,0,1),(19,0,1),(42257,980,1)],
  .minus 176634371 2 [(2,0,1),(5,0,1),(11,0,1),(1605767,981,1)],
  .minus 353268743 5 [(2,0,1),(176634371,982,1)],
  .minus 706537487 5 [(2,0,1),(353268743,983,1)],
  .minus 10618797767168477 2 [(2,0,2),(103,0,1),(36479,979,1),(706537487,984,1)],
  .minus 37000181415112909932709 2 [(2,0,2),(3,0,3),(7,0,1),(11,0,1),(419,0,1),(10618797767168477,985,1)],
  .minus 30632143 3 [(2,0,1),(3,0,1),(19,0,1),(167,0,1)],
  .minus 122528573 2 [(2,0,2),(30632143,987,1)],
  .minus 1028581000060354781113319 7 [(2,0,1),(7,0,1),(2609,0,1),(122528573,988,1)],
  .minus 512233338030056680994432863 3 [(2,0,1),(3,0,1),(83,0,1),(1028581000060354781113319,989,1)],
  .minus 39023 5 [(2,0,1),(109,0,1)],
  .minus 74843 2 [(2,0,1),(23,0,1),(1627,0,1)],
  .minus 26153 3 [(2,0,3),(7,0,1),(467,0,1)],
  .minus 65957867 2 [(2,0,1),(13,0,1),(97,0,1),(26153,993,1)],
  .minus 138221569916669 2 [(2,0,2),(7,0,1),(74843,992,1),(65957867,994,1)],
  .minus 133943335884608261113 5 [(2,0,3),(3,0,2),(43,0,1),(313,0,1),(138221569916669,995,1)],
  .minus 512233338030056680994434703 5 [(2,0,1),(7,0,2),(39023,991,1),(133943335884608261113,996,1)],
  .minus 244843 3 [(2,0,1),(3,0,1),(13,0,1),(43,0,1)],
  .minus 100680516487940227 5 [(2,0,1),(3,0,1),(19,0,1),(2909,0,1),(4129,0,1)],
  .minus 622337118707239085237867807 5 [(2,0,1),(13,0,1),(971,0,1),(244843,998,1),(100680516487940227,999,1)],
  .minus 3762163 2 [(2,0,1),(3,0,2),(47,0,1),(4447,0,1)],
  .minus 2678660057 3 [(2,0,3),(89,0,1),(3762163,1001,1)],
  .minus 1548265512947 2 [(2,0,1),(17,0,2),(2678660057,1002,1)],
  .minus 138656466277481533 5 [(2,0,2),(3,0,1),(17,0,1),(439,0,1),(1548265512947,1003,1)],
  .minus 622337118707239085237869657 13 [(2,0,3),(3,0,2),(7,0,1),(17,0,1),(19,0,1),(79,0,1),(349,0,1),(138656466277481533,1004,1)],
  .minus 58921 13 [(2,0,3),(3,0,1),(5,0,1),(491,0,1)],
  .minus 179693 2 [(2,0,2),(167,0,1)],
  .minus 123988171 12 [(2,0,1),(3,0,1),(5,0,1),(23,0,1),(179693,1007,1)],
  .minus 15622509547 2 [(2,0,1),(3,0,2),(7,0,1),(123988171,1008,1)],
  .minus 31237957719684757 2 [(2,0,2),(3,0,2),(67,0,1),(829,0,1),(15622509547,1009,1)],
  .minus 172233338035661427996026473 5 [(2,0,3),(3,0,1),(7,0,1),(557,0,1),(58921,1006,1),(31237957719684757,1010,1)],
  .minus 195077 2 [(2,0,2),(7,0,1),(6967,0,1)],
  .minus 38625247 5 [(2,0,1),(3,0,2),(11,0,1),(195077,1012,1)],
  .minus 10103 5 [(2,0,1),(5051,0,1)],
  .minus 606181 6 [(2,0,2),(3,0,1),(5,0,1),(10103,1014,1)],
  .minus 3637087 3 [(2,0,1),(3,0,1),(606181,1015,1)],
  .minus 123863528688359821 2 [(2,0,2),(3,0,1),(5,0,1),(29,0,1),(3637087,1016,1)],
  .minus 172233338035661427996028333 2 [(2,0,2),(3,0,2),(38625247,1013,1),(123863528688359821,1017,1)],
  .minus 15683 2 [(2,0,1),(7841,0,1)],
  .minus 15313 5 [(2,0,4),(3,0,1),(11,0,1)],
  .minus 61253 2 [(2,0,2),(15313,1020,1)],
  .minus 44837197 2 [(2,0,2),(3,0,1),(61,0,1),(61253,1021,1)],
  .minus 9415811371 10 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(44837197,1022,1)],
  .minus 198673619928101 7 [(2,0,2),(5,0,2),(211,0,1),(9415811371,1023,1)],
  .minus 86899046662071664997 2 [(2,0,2),(43,0,1),(2543,0,1),(198673619928101,1024,1)],
  .minus 531506722032495269637700891 10 [(2,0,1),(3,0,1),(5,0,1),(13,0,1),(15683,1019,1),(86899046662071664997,1025,1)],
  .minus 575153 3 [(2,0,4),(103,0,1)],
  .minus 9996902012084543 5 [(2,0,1),(29,0,1),(131,0,1),(457,0,1),(7561,0,1)],
  .minus 531506722032495269637702761 3 [(2,0,3),(5,0,1),(2311,0,1),(575153,1027,1),(9996902012084543,1028,1)],
  .minus 103029666671 7 [(2,0,1),(5,0,1),(7,0,1),(179,0,1),(1093,0,1)],
  .minus 465838056973903 3 [(2,0,1),(3,0,1),(67,0,1),(353,0,1),(1049,0,1)],
  .minus 79000000000003679377069858799 17 [(2,0,1),(823,0,1),(103029666671,1030,1),(465838056973903,1031,1)],
  .minus 7477377643 5 [(2,0,1),(3,0,2),(7,0,1),(101,0,1),(367,0,1)],
  .minus 79000000000003679377069860679 3 [(2,0,1),(3,0,2),(401,0,1),(569,0,1),(7477377643,1033,1)],
  .minus 4509623 5 [(2,0,1),(13,0,1),(107,0,1)],
  .minus 9019247 5 [(2,0,1),(4509623,1035,1)],
  .minus 3733289118707267491829280101 2 [(2,0,2),(5,0,2),(43,0,1),(15569,11,1),(9019247,1036,1)],
  .minus 3547571 6 [(2,0,1),(5,0,1),(13,0,1),(29,0,1)],
  .minus 4834421 2 [(2,0,2),(5,0,1),(37,0,1),(47,0,1)],
  .minus 1026924141017303 5 [(2,0,1),(11,0,1),(4834421,1039,1)],
  .minus 33938991988247886289357109 2 [(2,0,2),(17,0,1),(137,0,1),(3547571,1038,1),(1026924141017303,1040,1)],
  .minus 3733289118707267491829281991 11 [(2,0,1),(5,0,1),(11,0,1),(33938991988247886289357109,1041,1)],
  .minus 14826733 2 [(2,0,2),(3,0,1),(227,0,1),(5443,0,1)],
  .minus 12517 6 [(2,0,2),(3,0,1),(7,0,1),(149,0,1)],
  .minus 32519167 5 [(2,0,1),(3,0,1),(433,0,1),(12517,1044,1)],
  .minus 203487711927491 6 [(2,0,1),(5,0,1),(97,0,1),(6451,0,1),(32519167,1045,1)],
  .minus 4883778117028144439778057967 5 [(2,0,1),(3,0,2),(7,0,1),(29,0,1),(443,0,1),(14826733,1043,1),(203487711927491,1046,1)],
  .minus 22409 3 [(2,0,3),(2801,0,1)],
  .minus 2585179 2 [(2,0,1),(3,0,2),(19,0,1),(7559,0,1)],
  .minus 2657783467350413672957 2 [(2,0,2),(7,0,1),(19,0,1),(563,0,1),(569,0,1),(2585179,1049,1)]
]
private def certs_7 : List Cert := [
  .minus 4883778117028144439778059867 2 [(2,0,1),(41,0,1),(22409,1048,1),(2657783467350413672957,1050,1)],
  .minus 309713 3 [(2,0,4),(13,0,1),(1489,0,1)],
  .minus 681257 3 [(2,0,3),(31,0,1),(41,0,1)],
  .minus 8101238311029153282478027583 5 [(2,0,1),(17,0,1),(1873,0,1),(309713,1052,1),(681257,1053,1)],
  .minus 62053 2 [(2,0,2),(3,0,1),(5171,0,1)],
  .minus 11169541 2 [(2,0,2),(3,0,2),(5,0,1),(62053,1055,1)],
  .minus 35038030808828569 13 [(2,0,3),(3,0,1),(11169541,1056,1)],
  .minus 8101238311029153282478029493 2 [(2,0,2),(3,0,1),(13,0,1),(367,0,1),(457,0,1),(8837,0,1),(35038030808828569,1057,1)],
  .minus 12697 7 [(2,0,3),(3,0,1),(23,0,2)],
  .minus 106217 3 [(2,0,3),(11,0,1),(17,0,1)],
  .minus 2844230000030892453360363713 3 [(2,0,6),(1787,0,1),(12697,1059,1),(106217,1060,1)],
  .minus 84223 6 [(2,0,1),(3,0,2),(4679,0,1)],
  .minus 1347569 3 [(2,0,4),(84223,1062,1)],
  .minus 5573553290419781 2 [(2,0,2),(5,0,1),(41,0,1),(1459,0,1),(1531,0,1)],
  .minus 2844230000030892453360365633 3 [(2,0,6),(61,0,1),(97,0,1),(1347569,1063,1),(5573553290419781,1064,1)],
  .minus 3622453 2 [(2,0,2),(3,0,1),(83,0,1),(3637,0,1)],
  .minus 24197 2 [(2,0,2),(23,0,1),(263,0,1)],
  .minus 17830723 5 [(2,0,1),(3,0,1),(7,0,1),(13,0,1),(17,0,2)],
  .minus 862900008863 5 [(2,0,1),(24197,1067,1),(17830723,1068,1)],
  .minus 6251629451611601879 17 [(2,0,1),(3622453,1066,1),(862900008863,1069,1)],
  .minus 150039106838678445097 7 [(2,0,3),(3,0,1),(6251629451611601879,1070,1)],
  .minus 79000000000070617457785681219 2 [(2,0,1),(3,0,2),(29,0,1),(389,0,1),(2593,0,1),(150039106838678445097,1071,1)],
  .minus 13933 2 [(2,0,2),(3,0,4)],
  .minus 480409 14 [(2,0,3),(3,0,1),(37,0,1)],
  .minus 203693417 3 [(2,0,3),(53,0,1),(480409,1074,1)],
  .minus 254831 11 [(2,0,1),(5,0,1),(17,0,1),(1499,0,1)],
  .minus 428116081 11 [(2,0,4),(3,0,1),(5,0,1),(7,0,1),(254831,1076,1)],
  .minus 6958978091421767 5 [(2,0,1),(83,0,1),(181,0,1),(541,0,1),(428116081,1077,1)],
  .minus 79000000000070617457785683149 2 [(2,0,2),(13933,1073,1),(203693417,1075,1),(6958978091421767,1078,1)],
  .minus 10429 7 [(2,0,2),(3,0,1),(11,0,1)],
  .minus 79000000000102148744632299203 2 [(2,0,1),(11,0,1),(1163,0,1),(2141,0,1),(4513,0,1),(10429,1080,1)],
  .minus 13219 3 [(2,0,1),(3,0,1),(2203,0,1)],
  .minus 12119 7 [(2,0,1),(73,0,1)],
  .minus 24239 13 [(2,0,1),(12119,1083,1)],
  .minus 48479 7 [(2,0,1),(24239,1084,1)],
  .minus 1444181 2 [(2,0,2),(5,0,1),(163,0,1)],
  .minus 138901328581 2 [(2,0,2),(3,0,1),(5,0,1),(7,0,1),(229,0,1),(1444181,1086,1)],
  .minus 14823827588821483 2 [(2,0,1),(3,0,2),(7,0,2),(11,0,2),(138901328581,1087,1)],
  .minus 996041052022368670658803 2 [(2,0,1),(3,0,2),(7,0,1),(11,0,1),(48479,1085,1),(14823827588821483,1088,1)],
  .minus 79000000000102148744632301143 3 [(2,0,1),(3,0,1),(13219,1082,1),(996041052022368670658803,1089,1)],
  .minus 304784021 2 [(2,0,2),(5,0,1),(1153,0,1)],
  .minus 998138369 3 [(2,0,9),(179,0,1)],
  .minus 15600350800200591840837572687 5 [(2,0,1),(304784021,1091,1),(998138369,1092,1)],
  .minus 59082390814411961039969 3 [(2,0,5),(17,0,1),(19,0,1),(31,0,1),(53,0,1),(73,0,1),(239,0,1)],
  .minus 15600350800200591840837574637 3 [(2,0,2),(11,0,1),(17,0,1),(353,0,1),(59082390814411961039969,1094,1)],
  .minus 4707737 3 [(2,0,3),(11,0,1),(61,0,1)],
  .minus 45497 3 [(2,0,3),(11,0,2)],
  .minus 4765264787 2 [(2,0,1),(45497,1097,1)],
  .minus 6670605040015867559498340553 10 [(2,0,3),(3,0,1),(4707737,1096,1),(4765264787,1098,1)],
  .minus 47574701 2 [(2,0,2),(5,0,2),(389,0,1)],
  .minus 142873 5 [(2,0,3),(3,0,1),(5953,0,1)],
  .minus 5227245883 2 [(2,0,1),(3,0,2),(29,0,1),(41,0,1),(467,0,1)],
  .minus 8763330220425173507 2 [(2,0,1),(5867,0,1),(142873,1101,1),(5227245883,1102,1)],
  .minus 6670605040015867559498342513 3 [(2,0,4),(47574701,1100,1),(8763330220425173507,1103,1)],
  .minus 54979 3 [(2,0,1),(3,0,1),(7,0,2)],
  .minus 14475569 3 [(2,0,4),(17,0,1),(19,0,1)],
  .minus 126517 2 [(2,0,2),(3,0,1),(13,0,1),(811,0,1)],
  .minus 3795511 12 [(2,0,1),(3,0,1),(5,0,1),(126517,1107,1)],
  .minus 13132468061 2 [(2,0,2),(5,0,1),(173,0,1),(3795511,1108,1)],
  .minus 15706431800957 2 [(2,0,2),(13,0,1),(23,0,1),(13132468061,1109,1)],
  .minus 2481616224551207 5 [(2,0,1),(79,0,1),(15706431800957,1110,1)],
  .minus 79000000000235471303514702281 6 [(2,0,3),(5,0,1),(54979,1105,1),(14475569,1106,1),(2481616224551207,1111,1)],
  .minus 2280451 3 [(2,0,1),(3,0,1),(5,0,2),(23,0,1)],
  .minus 45796939213237 2 [(2,0,2),(3,0,1),(41,0,1),(211,0,1),(239,0,1)],
  .minus 2506504219818372717289 7 [(2,0,3),(3,0,1),(2280451,1113,1),(45796939213237,1114,1)],
  .minus 35111111111215765023784313 3 [(2,0,3),(17,0,1),(103,0,1),(2506504219818372717289,1115,1)],
  .minus 79000000000235471303514704251 11 [(2,0,1),(3,0,2),(5,0,3),(35111111111215765023784313,1116,1)],
  .minus 13763 2 [(2,0,1),(7,0,1),(983,0,1)],
  .minus 1504319 11 [(2,0,1),(79,0,1),(9521,0,1)],
  .minus 156449177 3 [(2,0,3),(13,0,1),(1504319,1119,1)],
  .minus 25793 3 [(2,0,6),(13,0,1)],
  .minus 15413432527 3 [(2,0,1),(3,0,2),(25793,1121,1)],
  .minus 202559182021911143437 5 [(2,0,2),(3,0,1),(7,0,1),(156449177,1120,1),(15413432527,1122,1)],
  .minus 8051230000019922137852468729 3 [(2,0,3),(19,0,2),(13763,1118,1),(202559182021911143437,1123,1)],
  .minus 10190222767 3 [(2,0,1),(3,0,3),(19,0,1),(167,0,1)],
  .minus 8051230000019922137852470709 2 [(2,0,2),(41,0,1),(769,0,1),(10190222767,1125,1)],
  .minus 79697 3 [(2,0,4),(17,0,1),(293,0,1)],
  .minus 15780007 3 [(2,0,1),(3,0,2),(11,0,1),(79697,1127,1)],
  .minus 685245298027055418345996361 19 [(2,0,3),(3,0,4),(5,0,1),(1373,0,1),(4957,0,1),(15780007,1128,1)],
  .minus 6451516189 6 [(2,0,2),(3,0,4),(13,0,2),(59,0,1)],
  .minus 685245298027055418345998351 7 [(2,0,1),(5,0,2),(5087,0,1),(6451516189,1130,1)],
  .minus 14033 3 [(2,0,4),(877,0,1)],
  .minus 57259 2 [(2,0,1),(3,0,2),(3181,0,1)],
  .minus 229037 2 [(2,0,2),(57259,1133,1)],
  .minus 703698425141085609906883 5 [(2,0,1),(3,0,1),(389,0,1),(491,0,1),(3739,0,1),(229037,1134,1)],
  .minus 79000000000038834910586313113 3 [(2,0,3),(14033,1132,1),(703698425141085609906883,1135,1)],
  .minus 12967 3 [(2,0,1),(3,0,1),(2161,0,1)],
  .minus 51869 2 [(2,0,2),(12967,1137,1)],
  .minus 2058143 5 [(2,0,1),(179,0,1),(5749,0,1)],
  .minus 152302583 5 [(2,0,1),(37,0,1),(2058143,1139,1)],
  .minus 36571 2 [(2,0,1),(3,0,1),(5,0,1),(23,0,1)],
  .minus 54563933 2 [(2,0,2),(373,0,1),(36571,1141,1)],
  .minus 37976497369 19 [(2,0,3),(3,0,1),(29,0,1),(54563933,1142,1)],
  .minus 416678129132669 2 [(2,0,2),(13,0,1),(211,0,1),(37976497369,1143,1)],
  .minus 79000000000038834910586315113 10 [(2,0,3),(3,0,1),(51869,1138,1),(152302583,1140,1),(416678129132669,1144,1)],
  .minus 20100079 17 [(2,0,1),(3,0,2),(857,0,1)],
  .minus 117023202277761419159087 5 [(2,0,1),(7,0,1),(53,0,1),(313,0,1),(683,0,1),(20100079,1146,1)],
  .minus 3505313001028065549491291999 7 [(2,0,1),(17,0,1),(881,0,1),(117023202277761419159087,1147,1)],
  .minus 32516059 2 [(2,0,1),(3,0,1),(919,0,1),(5897,0,1)],
  .minus 590981908577603 2 [(2,0,1),(53,0,1),(277,0,1),(619,0,1),(32516059,1149,1)],
  .minus 1395013977161249036707 2 [(2,0,1),(3,0,6),(1619,0,1),(590981908577603,1150,1)],
  .minus 3505313001028065549491294009 3 [(2,0,3),(13,0,1),(37,0,1),(653,0,1),(1395013977161249036707,1151,1)],
  .minus 41767919 7 [(2,0,1),(3001,0,1),(6959,0,1)],
  .minus 5158597 2 [(2,0,2),(3,0,1),(53,0,1),(8111,0,1)],
  .minus 3487211573 2 [(2,0,2),(13,0,2),(5158597,1154,1)],
  .minus 216806917916557 5 [(2,0,2),(3,0,2),(11,0,1),(157,0,1),(3487211573,1155,1)],
  .plus 29045119029002190435029780689 11 15892612298887990992752144152 27401055687737915504745076122 [(2,0,1),(5,0,1),(41,0,1),(7823,0,1),(41767919,1153,1),(216806917916557,1156,1)],
  .minus 36529 7 [(2,0,4),(3,0,1),(761,0,1)],
  .minus 365291 2 [(2,0,1),(5,0,1),(36529,1158,1)],
  .minus 29045119029002190435029782709 2 [(2,0,2),(37,0,1),(43,0,1),(151,0,1),(4373,0,1),(365291,1159,1)],
  .minus 11309113 11 [(2,0,3),(3,0,3),(41,0,1)],
  .minus 3005893008929 3 [(2,0,5),(89,0,1),(911,0,1)],
  .minus 1232416133660891 6 [(2,0,1),(5,0,1),(41,0,1),(3005893008929,1162,1)],
  .minus 2681804411030606193859004129 6 [(2,0,5),(7,0,1),(859,0,1),(11309113,1161,1),(1232416133660891,1163,1)],
  .minus 79693 5 [(2,0,2),(3,0,1),(29,0,1)],
  .minus 438661 17 [(2,0,2),(3,0,2),(5,0,1),(2437,0,1)],
  .minus 5263933 2 [(2,0,2),(3,0,1),(438661,1166,1)],
  .minus 1063314467 2 [(2,0,1),(101,0,1),(5263933,1167,1)],
  .minus 2681804411030606193859006159 11 [(2,0,1),(3,0,1),(7,0,1),(449,0,1),(79693,1165,1),(1063314467,1168,1)],
  .minus 4073453 2 [(2,0,2),(229,0,1),(4447,0,1)],
  .minus 45057663967 3 [(2,0,1),(3,0,1),(7,0,1),(6073,0,1)],
  .minus 55771475305073261 2 [(2,0,2),(5,0,1),(199,0,1),(311,0,1),(45057663967,1171,1)],
  .minus 8072248000022287004415958957 6 [(2,0,2),(3,0,3),(7,0,1),(47,0,1),(4073453,1170,1),(55771475305073261,1172,1)],
  .minus 8072248000022287004415960997 6 [(2,0,2),(3,0,1),(11,0,2),(29,0,1),(631,0,1),(683,0,1),(7459,0,1)],
  .minus 22031 7 [(2,0,1),(5,0,1),(2203,0,1)],
  .minus 2114977 5 [(2,0,5),(3,0,1),(22031,1175,1)],
  .minus 12689863 3 [(2,0,1),(3,0,1),(2114977,1176,1)],
  .minus 54699019 2 [(2,0,1),(3,0,1),(11,0,2),(59,0,1)],
  .minus 79000000000145886468657243193 5 [(2,0,3),(3,0,1),(12689863,1177,1),(54699019,1178,1)],
  .minus 6429221 2 [(2,0,2),(5,0,1),(7,0,1),(19,0,1)],
  .minus 12433 5 [(2,0,4),(3,0,1),(7,0,1)],
  .minus 149197 17 [(2,0,2),(3,0,1),(12433,1181,1)],
  .minus 1899481 17 [(2,0,3),(3,0,1),(5,0,1),(11,0,1),(1439,0,1)],
  .minus 6143823645208796405401 17 [(2,0,3),(3,0,1),(5,0,2),(149197,1182,1),(1899481,1183,1)],
  .minus 79000000000145886468657245243 2 [(2,0,1),(6429221,1180,1),(6143823645208796405401,1184,1)],
  .minus 148151 11 [(2,0,1),(5,0,2),(2963,0,1)],
  .minus 1761379 3 [(2,0,1),(3,0,1),(163,0,1),(1801,0,1)],
  .minus 195967504783 7 [(2,0,1),(3,0,2),(7,0,1),(883,0,1),(1761379,1187,1)],
  .minus 1959675047831 7 [(2,0,1),(5,0,1),(195967504783,1188,1)],
  .minus 74467651817579 2 [(2,0,1),(19,0,1),(1959675047831,1189,1)],
  .minus 197204044060883626537 5 [(2,0,3),(3,0,1),(7,0,1),(11,0,1),(1433,0,1),(74467651817579,1190,1)],
  .minus 233727810653311761240664697 3 [(2,0,3),(148151,1186,1),(197204044060883626537,1191,1)],
  .minus 79000000000819375299344667587 2 [(2,0,1),(13,0,2),(233727810653311761240664697,1192,1)],
  .minus 157049 3 [(2,0,3),(67,0,1)],
  .minus 13711 6 [(2,0,1),(3,0,1),(5,0,1),(457,0,1)],
  .minus 219377 3 [(2,0,4),(13711,1195,1)],
  .minus 79000000000819375299344669647 5 [(2,0,1),(3,0,2),(17,0,2),(31,0,1),(4483,0,1),(157049,1194,1),(219377,1196,1)],
  .minus 19913 3 [(2,0,3),(19,0,1)],
  .minus 79423 3 [(2,0,1),(3,0,1),(7,0,1),(31,0,1)],
  .minus 101531 2 [(2,0,1),(5,0,1),(11,0,1),(13,0,1)]
]
private def certs_8 : List Cert := [
  .minus 812249 3 [(2,0,3),(101531,1200,1)],
  .minus 4045058883787432231187039 11 [(2,0,1),(11,0,1),(13,0,1),(19913,1198,1),(79423,1199,1),(812249,1201,1)],
  .plus 79000000000368551475082871669 2 45142857143067743700047355241 67714285714601615550071032860 [(2,0,1),(3,0,2),(5,0,1),(7,0,1),(31,0,1),(4045058883787432231187039,1202,1)],
  .minus 12829 2 [(2,0,2),(3,0,1),(1069,0,1)],
  .minus 153949 2 [(2,0,2),(3,0,1),(12829,1204,1)],
  .minus 47433617878039 6 [(2,0,1),(3,0,1),(7,0,1),(281,0,1),(1109,0,1)],
  .minus 153916303112855434243 2 [(2,0,1),(3,0,2),(7,0,2),(13,0,1),(283,0,1),(47433617878039,1206,1)],
  .minus 79000000000368551475082873739 2 [(2,0,1),(1667,0,1),(153949,1205,1),(153916303112855434243,1207,1)],
  .minus 1527727207 10 [(2,0,1),(3,0,1),(23,0,1),(2339,0,1)],
  .minus 135799 3 [(2,0,1),(3,0,1),(13,0,1),(1741,0,1)],
  .minus 55871 7 [(2,0,1),(5,0,1),(37,0,1)],
  .minus 1438463146651 3 [(2,0,1),(3,0,1),(5,0,2),(55871,1211,1)],
  .minus 10909452021473799353353 5 [(2,0,3),(3,0,1),(13,0,1),(179,0,1),(135799,1210,1),(1438463146651,1212,1)],
  .minus 100000000000000029058658308650427 2 [(2,0,1),(3,0,1),(1527727207,1209,1),(10909452021473799353353,1213,1)],
  .minus 14437 5 [(2,0,2),(3,0,2),(401,0,1)],
  .minus 35983 3 [(2,0,1),(3,0,2),(1999,0,1)],
  .minus 2122009 11 [(2,0,3),(3,0,1),(7,0,1),(17,0,1)],
  .minus 38196163 2 [(2,0,1),(3,0,2),(2122009,1217,1)],
  .minus 561797752808988927295833194677 5 [(2,0,2),(3,0,5),(14437,1215,1),(35983,1216,1),(38196163,1218,1)],
  .minus 100000000000000029058658308652507 2 [(2,0,1),(89,0,1),(561797752808988927295833194677,1219,1)],
  .minus 148301 2 [(2,0,2),(5,0,2),(1483,0,1)],
  .minus 38147297 3 [(2,0,5),(11,0,1),(29,0,1)],
  .minus 7085097471811 3 [(2,0,1),(3,0,1),(5,0,1),(41,0,1),(151,0,1),(38147297,1222,1)],
  .minus 921317734844415197 2 [(2,0,2),(19,0,1),(29,0,1),(59,0,1),(7085097471811,1223,1)],
  .minus 79000000000634076633228943619 2 [(2,0,1),(47,0,1),(6151,0,1),(148301,1221,1),(921317734844415197,1224,1)],
  .minus 1749211 2 [(2,0,1),(3,0,1),(5,0,1),(199,0,1)],
  .minus 76598071651 2 [(2,0,1),(3,0,2),(5,0,2),(41,0,1),(1151,0,1)],
  .minus 31098817090307 2 [(2,0,1),(7,0,1),(29,0,1),(76598071651,1227,1)],
  .minus 34395291701879543 5 [(2,0,1),(7,0,1),(79,0,1),(31098817090307,1228,1)],
  .minus 2194444444462057684256359603 5 [(2,0,1),(3,0,1),(6079,0,1),(1749211,1226,1),(34395291701879543,1229,1)],
  .minus 79000000000634076633228945709 2 [(2,0,2),(3,0,2),(2194444444462057684256359603,1230,1)],
  .minus 3868756121455864326067691 2 [(2,0,1),(5,0,1),(109,0,1),(593,0,1),(2039,0,1),(2677,0,1)],
  .minus 79000000000128749538302250221 2 [(2,0,2),(5,0,1),(1021,0,1),(3868756121455864326067691,1232,1)],
  .minus 117437 2 [(2,0,2),(11,0,1),(17,0,1)],
  .minus 17521573 2 [(2,0,2),(3,0,1),(19,0,1),(31,0,1)],
  .minus 79000000000128749538302252321 3 [(2,0,5),(5,0,1),(11,0,1),(37,0,1),(117437,1234,1),(17521573,1235,1)],
  .minus 13693 6 [(2,0,2),(3,0,1),(7,0,1),(163,0,1)],
  .minus 45131 2 [(2,0,1),(5,0,1),(4513,0,1)],
  .minus 90263 5 [(2,0,1),(45131,1238,1)],
  .minus 541579 2 [(2,0,1),(3,0,1),(90263,1239,1)],
  .minus 22721 3 [(2,0,6),(5,0,1)],
  .minus 4498759 3 [(2,0,1),(3,0,2),(11,0,1),(22721,1241,1)],
  .minus 17599145209 11 [(2,0,3),(3,0,1),(163,0,1),(4498759,1242,1)],
  .minus 95313274631450111 11 [(2,0,1),(5,0,1),(541579,1240,1),(17599145209,1243,1)],
  .minus 7518175376825709570721937 3 [(2,0,4),(7,0,1),(19,0,1),(101,0,1),(367,0,1),(95313274631450111,1244,1)],
  .minus 40149086419601032049239238502991 3 [(2,0,1),(3,0,1),(5,0,1),(13,0,1),(13693,1237,1),(7518175376825709570721937,1245,1)],
  .minus 105184657 5 [(2,0,4),(3,0,4),(277,0,1)],
  .minus 132887 5 [(2,0,1),(13,0,1),(19,0,1)],
  .minus 3817009777348138526443 5 [(2,0,1),(3,0,2),(7,0,1),(17,0,1),(19,0,1),(73,0,1),(132887,1248,1)],
  .minus 40149086419601032049239238505101 2 [(2,0,2),(5,0,2),(105184657,1247,1),(3817009777348138526443,1249,1)],
  .minus 39031177 7 [(2,0,3),(3,0,1),(727,0,1)],
  .minus 559483 3 [(2,0,1),(3,0,1),(7,0,2),(11,0,1)],
  .minus 1939611124754939 2 [(2,0,1),(23,0,1),(37,0,1),(559483,1252,1)],
  .minus 4216714585217237387 2 [(2,0,1),(1087,0,1),(1939611124754939,1253,1)],
  .minus 506005750226068486441 13 [(2,0,3),(3,0,1),(5,0,1),(4216714585217237387,1254,1)],
  .minus 79000000000365876433603084229 2 [(2,0,2),(39031177,1251,1),(506005750226068486441,1255,1)],
  .minus 473659 2 [(2,0,1),(3,0,1),(89,0,1),(887,0,1)],
  .minus 42629311 3 [(2,0,1),(3,0,2),(5,0,1),(473659,1257,1)],
  .minus 602543 5 [(2,0,1),(73,0,1),(4127,0,1)],
  .minus 102432311 7 [(2,0,1),(5,0,1),(17,0,1),(602543,1259,1)],
  .minus 51477361303226497813 5 [(2,0,2),(3,0,3),(102432311,1260,1)],
  .minus 79000000000365876433603086349 2 [(2,0,2),(3,0,2),(42629311,1258,1),(51477361303226497813,1261,1)],
  .minus 14449 22 [(2,0,4),(3,0,1),(7,0,1)],
  .minus 1325867 2 [(2,0,1),(643,0,1)],
  .minus 4521777371028567713764440121 11 [(2,0,3),(3,0,1),(5,0,1),(8117,0,1),(14449,1263,1),(1325867,1264,1)],
  .minus 26399 7 [(2,0,1),(67,0,1),(197,0,1)],
  .minus 41897 3 [(2,0,3),(5237,0,1)],
  .minus 927599581 6 [(2,0,2),(3,0,3),(5,0,1),(41,0,1),(41897,1267,1)],
  .minus 5905098932647 3 [(2,0,1),(3,0,1),(1061,0,1),(927599581,1268,1)],
  .minus 406780979761476044779097 3 [(2,0,3),(7,0,1),(17,0,1),(2741,0,1),(26399,1266,1),(5905098932647,1269,1)],
  .plus 4521777371028567713764442251 2 4521777371028567713764442248 4521777371028567713764442249 [(2,0,2),(7,0,1),(397,0,1),(406780979761476044779097,1270,1)],
  .minus 3670908023141686013 2 [(2,0,2),(7,0,1),(239,0,1),(673,0,1),(1223,0,1)],
  .minus 79000000000700985254196432871 3 [(2,0,1),(3,0,1),(5,0,1),(29,0,1),(2591,0,1),(9547,0,1),(3670908023141686013,1272,1)],
  .minus 18043 2 [(2,0,1),(3,0,1),(31,0,1)],
  .minus 8580651608242311655153 5 [(2,0,4),(3,0,1),(23,0,1),(89,0,1),(283,0,1),(2213,0,1),(18043,1274,1)],
  .minus 108219178083152034594789637 2 [(2,0,2),(3,0,1),(1051,0,1),(8580651608242311655153,1275,1)],
  .minus 79000000000700985254196435011 2 [(2,0,1),(5,0,1),(73,0,1),(108219178083152034594789637,1276,1)],
  .minus 2066549 2 [(2,0,2),(11,0,1),(67,0,1)],
  .minus 55777903 3 [(2,0,1),(3,0,1),(67,0,1),(89,0,1)],
  .plus 100000000000000076614903019112737 3 2 1 [(2,0,1),(3,0,1),(101,0,1),(173,0,1),(449,0,1),(2066549,1278,1),(55777903,1279,1)],
  .minus 576883 2 [(2,0,1),(3,0,5),(1187,0,1)],
  .minus 10368881 3 [(2,0,4),(5,0,1),(31,0,1),(37,0,1)],
  .minus 164371 7 [(2,0,1),(3,0,1),(5,0,1),(5479,0,1)],
  .minus 187433 3 [(2,0,3),(7,0,1),(3347,0,1)],
  .minus 27972500921 15 [(2,0,3),(5,0,1),(7,0,1),(13,0,1),(41,0,1),(187433,1284,1)],
  .minus 2786307977024728747 3 [(2,0,1),(3,0,1),(101,0,1),(164371,1283,1),(27972500921,1285,1)],
  .minus 100000000000000076614903019114887 6 [(2,0,1),(3,0,1),(576883,1281,1),(10368881,1282,1),(2786307977024728747,1286,1)],
  .minus 796589772968441299 10 [(2,0,1),(3,0,1),(7,0,1),(11,0,1),(31,0,1),(431,0,1),(1087,0,1)],
  .minus 44330220865693758289351 7 [(2,0,1),(3,0,1),(5,0,2),(7,0,1),(53,0,1),(796589772968441299,1288,1)],
  .minus 39500000000167766386143315041 3 [(2,0,5),(5,0,1),(5569,0,1),(44330220865693758289351,1289,1)],
  .minus 79000000000335532772286630083 2 [(2,0,1),(39500000000167766386143315041,1290,1)],
  .minus 286063 3 [(2,0,1),(3,0,1),(7,0,3)],
  .minus 35898931 3 [(2,0,1),(3,0,3),(5,0,1),(31,0,1)],
  .minus 32271122407 3 [(2,0,1),(3,0,1),(17,0,1),(53,0,1),(137,0,1)],
  .minus 1007893953025858817791 12 [(2,0,1),(3,0,1),(5,0,1),(29,0,1),(35898931,1293,1),(32271122407,1294,1)],
  .minus 79000000000335532772286632243 2 [(2,0,1),(137,0,1),(286063,1292,1),(1007893953025858817791,1295,1)],
  .minus 116491 2 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(353,0,1)],
  .minus 24767 5 [(2,0,1),(7,0,1),(29,0,1)],
  .minus 18921989 2 [(2,0,2),(191,0,1),(24767,1298,1)],
  .minus 37843979 2 [(2,0,1),(18921989,1299,1)],
  .minus 100000000000000046751366836305459 2 [(2,0,1),(3,0,3),(7,0,1),(277,0,1),(116491,1297,1),(37843979,1300,1)],
  .minus 219937 5 [(2,0,5),(3,0,1),(29,0,1)],
  .minus 1319623 6 [(2,0,1),(3,0,1),(219937,1302,1)],
  .minus 615539 2 [(2,0,1),(7,0,2),(11,0,1)],
  .minus 8617547 2 [(2,0,1),(7,0,1),(615539,1304,1)],
  .minus 100000000000000046751366836307629 2 [(2,0,2),(7,0,1),(37,0,1),(53,0,1),(509,0,1),(1319623,1303,1),(8617547,1305,1)],
  .minus 30133 5 [(2,0,2),(3,0,5)],
  .minus 43692851 2 [(2,0,1),(5,0,2),(29,0,1),(30133,1307,1)],
  .minus 19841 3 [(2,0,7),(5,0,1)],
  .minus 28384399 6 [(2,0,1),(3,0,3),(7,0,1),(61,0,1)],
  .minus 207717031883 2 [(2,0,1),(3659,0,1),(28384399,1310,1)],
  .minus 415434063767 5 [(2,0,1),(207717031883,1311,1)],
  .minus 45774078693102505542793 5 [(2,0,3),(3,0,1),(71,0,1),(3259,0,1),(19841,1309,1),(415434063767,1312,1)],
  .minus 100000000000000125120396433642151 11 [(2,0,1),(5,0,2),(43692851,1308,1),(45774078693102505542793,1313,1)],
  .minus 196209073 5 [(2,0,4),(3,0,2),(277,0,1)],
  .minus 1177254439 3 [(2,0,1),(3,0,1),(196209073,1315,1)],
  .minus 172243 2 [(2,0,1),(3,0,2),(7,0,1),(1367,0,1)],
  .minus 31114800179603889239 14 [(2,0,1),(7,0,1),(19991,583,1),(172243,1317,1)],
  .minus 100000000000000125120396433644331 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(13,0,1),(1177254439,1316,1),(31114800179603889239,1318,1)],
  .minus 32623937 3 [(2,0,6),(23,0,1),(37,0,1)],
  .minus 7701306297578410083757369 31 [(2,0,3),(3,0,1),(23,0,1),(47,0,1),(3163,0,1),(32623937,1320,1)],
  .minus 79000000000559330639183091203 2 [(2,0,1),(23,0,1),(223,0,1),(7701306297578410083757369,1321,1)],
  .minus 1079568151 15 [(2,0,1),(3,0,1),(5,0,2),(739,0,1)],
  .minus 3477101 3 [(2,0,2),(5,0,2),(11,0,1),(29,0,1)],
  .minus 484144589039 11 [(2,0,1),(11,0,1),(6329,0,1),(3477101,1324,1)],
  .minus 3205037179438181 2 [(2,0,2),(5,0,1),(331,0,1),(484144589039,1325,1)],
  .minus 79000000000559330639183093393 3 [(2,0,4),(1427,0,1),(1079568151,1323,1),(3205037179438181,1326,1)],
  .minus 115693 2 [(2,0,2),(3,0,1),(31,0,1)],
  .minus 89443187 2 [(2,0,1),(7,0,1),(709,0,1)],
  .minus 206959012671821 2 [(2,0,2),(5,0,1),(115693,1328,1),(89443187,1329,1)],
  .minus 75891923 2 [(2,0,1),(4153,0,1),(9137,0,1)],
  .minus 56552839613449 19 [(2,0,3),(3,0,1),(61,0,1),(509,0,1),(75891923,1331,1)],
  .minus 226211358453797 2 [(2,0,2),(56552839613449,1332,1)],
  .minus 80531243609551733 2 [(2,0,2),(89,0,1),(226211358453797,1333,1)],
  .minus 100000000000000326225482704894759 3 [(2,0,1),(3,0,1),(206959012671821,1330,1),(80531243609551733,1334,1)],
  .minus 142157 2 [(2,0,2),(7,0,1),(5077,0,1)],
  .minus 11372561 3 [(2,0,4),(5,0,1),(142157,1336,1)],
  .minus 5653771122682519 6 [(2,0,1),(3,0,1),(11,0,1),(1481,0,1),(1619,0,1)],
  .minus 21431633090441561557111595563 2 [(2,0,1),(3,0,1),(73,0,1),(761,0,1),(11372561,1337,1),(5653771122682519,1338,1)],
  .minus 100000000000000326225482704896959 7 [(2,0,1),(2333,0,1),(21431633090441561557111595563,1339,1)],
  .minus 1205093 2 [(2,0,2),(7,0,1),(193,0,1)],
  .minus 3238171 3 [(2,0,1),(3,0,1),(5,0,1),(13,0,1),(19,0,2)],
  .minus 149021 2 [(2,0,2),(5,0,1),(7451,0,1)],
  .minus 3874547 2 [(2,0,1),(13,0,1),(149021,1343,1)],
  .minus 100000000000000227873341598591671 11 [(2,0,1),(5,0,1),(17,0,1),(1205093,1341,1),(3238171,1342,1),(3874547,1344,1)],
  .minus 8006683 2 [(2,0,1),(3,0,1),(1021,0,1)],
  .minus 83423 5 [(2,0,1),(53,0,1),(787,0,1)],
  .minus 3215832016039 11 [(2,0,1),(3,0,1),(23,0,1),(83423,1347,1)],
  .minus 163795187904930427 2 [(2,0,1),(3,0,1),(13,0,1),(653,0,1),(3215832016039,1348,1)],
  .minus 28852035222564665452960103 5 [(2,0,1),(11,0,1),(8006683,1346,1),(163795187904930427,1349,1)]
]
private def certs_9 : List Cert := [
  .minus 100000000000000227873341598593881 21 [(2,0,3),(3,0,1),(5,0,1),(17,0,1),(1699,0,1),(28852035222564665452960103,1350,1)],
  .minus 185813 2 [(2,0,2),(11,0,1),(41,0,1)],
  .minus 8175773 2 [(2,0,2),(11,0,1),(185813,1352,1)],
  .minus 261323 2 [(2,0,1),(193,0,1),(677,0,1)],
  .minus 655864848747517 11 [(2,0,2),(3,0,1),(131,0,1),(353,0,1),(4243,0,1)],
  .minus 342785139738494769983 5 [(2,0,1),(261323,1354,1),(655864848747517,1355,1)],
  .plus 100000000000000136031316292372837 2 85714285714285830883985393462433 71428571428571525736654494552027 [(2,0,1),(3,0,1),(19,0,1),(313,0,1),(8175773,1353,1),(342785139738494769983,1356,1)],
  .minus 132761 3 [(2,0,3),(5,0,1),(3319,0,1)],
  .minus 1593133 2 [(2,0,2),(3,0,1),(132761,1358,1)],
  .minus 100811 2 [(2,0,1),(5,0,1),(17,0,1),(593,0,1)],
  .minus 201623 5 [(2,0,1),(100811,1360,1)],
  .minus 296385811 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,2),(201623,1361,1)],
  .minus 84958357271971217 3 [(2,0,4),(11,0,1),(599,0,1),(2719,0,1),(296385811,1362,1)],
  .minus 3872741757885535955729 3 [(2,0,4),(7,0,1),(11,0,1),(37,0,1),(84958357271971217,1363,1)],
  .minus 100000000000000136031316292375057 3 [(2,0,4),(1013,0,1),(1593133,1359,1),(3872741757885535955729,1364,1)],
  .minus 838667 2 [(2,0,1),(107,0,1),(3919,0,1)],
  .minus 283469447 5 [(2,0,1),(13,0,2),(838667,1366,1)],
  .minus 100000000000000010361619563530269 6 [(2,0,2),(3,0,1),(7,0,1),(83,0,1),(283,0,1),(10499,21,1),(283469447,1367,1)],
  .minus 59077 5 [(2,0,2),(3,0,3),(547,0,1)],
  .minus 6734779 3 [(2,0,1),(3,0,1),(19,0,1),(59077,1369,1)],
  .minus 1238491 3 [(2,0,1),(3,0,4),(5,0,1),(11,0,1)],
  .minus 37154731 2 [(2,0,1),(3,0,1),(5,0,1),(1238491,1371,1)],
  .plus 50000000000000005180809781766249 3 38144329896907220447215709801057 43814432989690726189369396393105 [(2,0,1),(3,0,1),(5,0,4),(11,0,1),(6734779,1370,1),(37154731,1372,1)],
  .minus 100000000000000010361619563532499 2 [(2,0,1),(50000000000000005180809781766249,1373,1)],
  .minus 22669 2 [(2,0,2),(3,0,1),(1889,0,1)],
  .minus 331651 11 [(2,0,1),(3,0,2),(5,0,2),(11,0,1)],
  .minus 104801717 2 [(2,0,2),(79,0,1),(331651,1376,1)],
  .minus 196077773 3 [(2,0,2),(11,0,1),(401,0,1)],
  .minus 1176466639 3 [(2,0,1),(3,0,1),(196077773,1378,1)],
  .minus 68519769988639 3 [(2,0,1),(3,0,1),(17,0,1),(571,0,1),(1176466639,1379,1)],
  .minus 2930145335208627265193616847 3 [(2,0,1),(3,0,2),(22669,1375,1),(104801717,1377,1),(68519769988639,1380,1)],
  .minus 16666666666666671884421292625737 5 [(2,0,3),(3,0,2),(79,0,1),(2930145335208627265193616847,1381,1)],
  .plus 100000000000000031306527755754421 2 3 2 [(2,0,1),(3,0,1),(16666666666666671884421292625737,1382,1)],
  .minus 90749 2 [(2,0,2),(7,0,2),(463,0,1)],
  .minus 181499 2 [(2,0,1),(90749,1384,1)],
  .minus 1884640061 2 [(2,0,2),(5,0,1),(17,0,1),(151,0,1)],
  .minus 164054148029929 7 [(2,0,3),(3,0,3),(13,0,1),(31,0,1),(1884640061,1386,1)],
  .minus 121544259685825629136823 10 [(2,0,1),(13,0,1),(157,0,1),(181499,1385,1),(164054148029929,1387,1)],
  .minus 128205128205128245264779174047 5 [(2,0,1),(7,0,1),(59,0,1),(1277,0,1),(121544259685825629136823,1388,1)],
  .minus 100000000000000031306527755756661 6 [(2,0,2),(3,0,1),(5,0,1),(13,0,1),(128205128205128245264779174047,1389,1)],
  .minus 10484533 2 [(2,0,2),(3,0,3),(193,0,1)],
  .minus 24596714419 2 [(2,0,1),(3,0,1),(17,0,1),(23,0,1),(10484533,1391,1)],
  .minus 27548320149281 11 [(2,0,5),(5,0,1),(7,0,1),(24596714419,1392,1)],
  .minus 100000000000000088894954302926733 2 [(2,0,2),(3,0,3),(37,0,1),(27548320149281,1393,1)],
  .minus 23293 5 [(2,0,2),(3,0,2),(647,0,1)],
  .minus 16444859 2 [(2,0,1),(353,0,1),(23293,1395,1)],
  .minus 1776044773 2 [(2,0,2),(3,0,3),(16444859,1396,1)],
  .minus 70619 2 [(2,0,1),(17,0,1),(31,0,1)],
  .minus 9304739009 3 [(2,0,6),(8233,0,1)],
  .minus 441565396659455713 5 [(2,0,5),(3,0,1),(7,0,1),(70619,1398,1),(9304739009,1399,1)],
  .minus 1766261586637822853 2 [(2,0,2),(441565396659455713,1400,1)],
  .minus 100000000000000088894954302928983 6 [(2,0,1),(3,0,2),(7,0,1),(11,0,1),(23,0,1),(1776044773,1397,1),(1766261586637822853,1401,1)],
  .minus 279751 12 [(2,0,1),(3,0,1),(5,0,3)],
  .minus 30649 7 [(2,0,3),(3,0,1),(1277,0,1)],
  .minus 367789 2 [(2,0,2),(3,0,1),(30649,1404,1)],
  .minus 2138835121189141499 2 [(2,0,1),(17,0,1),(37,0,1),(683,0,1),(367789,1405,1)],
  .minus 100000000000000132112893921543297 5 [(2,0,7),(3,0,3),(37,0,1),(1307,0,1),(279751,1403,1),(2138835121189141499,1406,1)],
  .minus 52081 17 [(2,0,4),(3,0,1),(5,0,1)],
  .minus 63781 2 [(2,0,2),(3,0,1),(5,0,1),(1063,0,1)],
  .minus 89038277 2 [(2,0,2),(349,0,1),(63781,1409,1)],
  .minus 100000000000000132112893921545557 2 [(2,0,2),(7,0,2),(67,0,1),(52081,1408,1),(89038277,1410,1)],
  .minus 45724243955473 10 [(2,0,4),(3,0,2),(199,0,1),(809,0,1)],
  .minus 151987386907992253 6 [(2,0,2),(3,0,1),(277,0,1),(45724243955473,1412,1)],
  .minus 95650942926995482279753727 5 [(2,0,1),(29,0,1),(113,0,1),(131,0,1),(733,0,1),(151987386907992253,1413,1)],
  .minus 12817226352217394625486999419 2 [(2,0,1),(67,0,1),(95650942926995482279753727,1414,1)],
  .minus 100000000000000112868049569467039 17 [(2,0,1),(47,0,1),(83,0,1),(12817226352217394625486999419,1415,1)],
  .minus 22079 7 [(2,0,1),(7,0,1),(19,0,1)],
  .minus 65651 2 [(2,0,1),(5,0,2),(13,0,1)],
  .minus 131303 5 [(2,0,1),(65651,1418,1)],
  .minus 2626061 2 [(2,0,2),(5,0,1),(131303,1419,1)],
  .minus 23716753 19 [(2,0,4),(3,0,1),(83,0,1),(5953,0,1)],
  .minus 100000000000000112868049569469309 6 [(2,0,2),(3,0,2),(22079,1417,1),(2626061,1420,1),(23716753,1421,1)],
  .minus 325009 7 [(2,0,4),(3,0,2),(37,0,1)],
  .minus 2534420183 5 [(2,0,1),(7,0,1),(557,0,1),(325009,1423,1)],
  .minus 101381217710082266807115851 6 [(2,0,1),(5,0,2),(13,0,1),(307,0,1),(2534420183,1424,1)],
  .minus 14801657785672010953838914247 5 [(2,0,1),(73,0,1),(101381217710082266807115851,1425,1)],
  .minus 100000000000000106004135704652733 2 [(2,0,2),(3,0,1),(563,0,1),(14801657785672010953838914247,1426,1)],
  .minus 100000000000000106004135704655013 2 [(2,0,2),(3,0,1),(79,0,1),(281,0,1),(1201,0,1),(2521,0,1),(30509,663,1)],
  .minus 14653 2 [(2,0,2),(3,0,2),(11,0,1)],
  .minus 17431 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1)],
  .minus 209173 2 [(2,0,2),(3,0,1),(17431,1430,1)],
  .minus 50201521 7 [(2,0,4),(3,0,1),(5,0,1),(209173,1431,1)],
  .minus 8333333333333337773989249191961 7 [(2,0,3),(3,0,1),(5,0,1),(11,0,1),(19,0,1),(14653,1429,1),(50201521,1432,1)],
  .minus 100000000000000053287870990303533 5 [(2,0,2),(3,0,1),(8333333333333337773989249191961,1433,1)],
  .minus 500107 2 [(2,0,1),(3,0,1),(17,0,1),(4903,0,1)],
  .minus 3485641 14 [(2,0,3),(3,0,1),(5,0,1),(31,0,1)],
  .minus 117917 2 [(2,0,2),(41,0,1),(719,0,1)],
  .minus 60811820194589 2 [(2,0,2),(1237,0,1),(5081,0,1)],
  .minus 28682989607541404453 2 [(2,0,2),(117917,1437,1),(60811820194589,1438,1)],
  .minus 100000000000000053287870990305823 5 [(2,0,1),(500107,1435,1),(3485641,1436,1),(28682989607541404453,1439,1)],
  .minus 54631 6 [(2,0,1),(3,0,2),(5,0,1),(607,0,1)],
  .minus 11363249 3 [(2,0,4),(13,0,1),(54631,1441,1)],
  .minus 227264981 2 [(2,0,2),(5,0,1),(11363249,1442,1)],
  .minus 34961 3 [(2,0,4),(5,0,1),(19,0,1)],
  .minus 10889 3 [(2,0,3),(1361,0,1)],
  .minus 261337 5 [(2,0,3),(3,0,1),(10889,1445,1)],
  .minus 547487 5 [(2,0,1),(457,0,1)],
  .minus 1264694971 2 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(11,0,1),(547487,1447,1)],
  .minus 1322046358544909 2 [(2,0,2),(261337,1446,1),(1264694971,1448,1)],
  .minus 1294161756750479779373 3 [(2,0,2),(7,0,1),(34961,1444,1),(1322046358544909,1449,1)],
  .minus 100000000000000298992030272550421 2 [(2,0,2),(5,0,1),(17,0,1),(227264981,1443,1),(1294161756750479779373,1450,1)],
  .minus 124951 3 [(2,0,1),(3,0,1),(5,0,2),(7,0,2)],
  .minus 99073463 5 [(2,0,1),(43,0,1),(47,0,1),(127,0,1)],
  .minus 100000000000000298992030272552721 17 [(2,0,4),(3,0,1),(5,0,1),(7,0,2),(124951,1452,1),(99073463,1453,1)],
  .minus 170603 2 [(2,0,1),(197,0,1),(433,0,1)],
  .minus 914131 3 [(2,0,1),(3,0,2),(5,0,1),(7,0,1),(1451,0,1)],
  .minus 38393503 3 [(2,0,1),(3,0,1),(7,0,1),(914131,1456,1)],
  .minus 41537446721256038653076402663 5 [(2,0,1),(53,0,1),(151,0,1),(170603,1455,1),(38393503,1457,1)],
  .minus 85982514713000000011868153512411 3 [(2,0,1),(3,0,2),(5,0,1),(23,0,1),(41537446721256038653076402663,1458,1)],
  .minus 1070197 2 [(2,0,2),(3,0,1),(101,0,1)],
  .minus 1797930961 26 [(2,0,4),(3,0,1),(5,0,1),(7,0,1),(1070197,1460,1)],
  .minus 32362757299 3 [(2,0,1),(3,0,2),(1797930961,1461,1)],
  .minus 1553412350353 5 [(2,0,4),(3,0,1),(32362757299,1462,1)],
  .minus 85982514713000000011868153514721 7 [(2,0,5),(3,0,1),(5,0,1),(19,0,1),(1553412350353,1463,1)],
  .minus 20177 3 [(2,0,4),(13,0,1)],
  .minus 121063 3 [(2,0,1),(3,0,1),(20177,1465,1)],
  .minus 1210631 7 [(2,0,1),(5,0,1),(121063,1466,1)],
  .minus 3348605347 2 [(2,0,1),(3,0,1),(461,0,1),(1210631,1467,1)],
  .minus 24793 5 [(2,0,3),(3,0,1),(1033,0,1)],
  .minus 15340458953 3 [(2,0,3),(7,0,1),(13,0,1),(179,0,1)],
  .minus 6982968938366944441 11 [(2,0,3),(3,0,3),(5,0,1),(17,0,1),(24793,1469,1),(15340458953,1470,1)],
  .plus 8412123494621418000037703244464647009 7 6854322847469303555586276717711934601 5296522200317189111134850190959222191 [(2,0,1),(5,0,1),(37,0,1),(503,0,1),(1933,0,1),(3348605347,1468,1),(6982968938366944441,1471,1)],
  .minus 972087679 3 [(2,0,1),(3,0,2),(1997,0,1)],
  .minus 65089 7 [(2,0,6),(3,0,2)],
  .minus 49789 6 [(2,0,2),(3,0,3),(461,0,1)],
  .minus 539960959857827 2 [(2,0,1),(13,0,1),(19,0,1),(49789,1475,1)],
  .minus 16967975368583320365115577 3 [(2,0,3),(29,0,1),(2081,0,1),(65089,1474,1),(539960959857827,1476,1)],
  .plus 8412123494621418000037703244464649329 3 2 1 [(2,0,1),(3,0,1),(5,0,1),(17,0,1),(972087679,1473,1),(16967975368583320365115577,1477,1)],
  .minus 61371941 2 [(2,0,2),(5,0,1),(7,0,1),(31,0,1),(79,0,1)],
  .minus 5481974977368233164313346785977 5 [(2,0,3),(3,0,1),(11,0,1),(127,0,1),(8713,0,1),(61371941,1479,1)],
  .plus 8412123494621418000037816523162422361 3 3058953998044152000013751462968153587 6117907996088304000027502925936307172 [(2,0,1),(3,0,1),(29,0,1),(8819,0,1),(5481974977368233164313346785977,1480,1)],
  .minus 505367 5 [(2,0,1),(41,0,1),(6163,0,1)],
  .minus 43355537105100061 2 [(2,0,2),(3,0,1),(5,0,1),(53,0,1),(505367,1482,1)],
  .minus 8412123494621418000037816523162424691 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(43355537105100061,1483,1)],
  .minus 17314441 31 [(2,0,3),(3,0,1),(5,0,1),(11,0,1),(13,0,1)],
  .minus 103886647 3 [(2,0,1),(3,0,1),(17314441,1485,1)],
  .minus 1421159 11 [(2,0,1),(197,0,1),(3607,0,1)],
  .minus 1438572075314115869 2 [(2,0,2),(7,0,2),(53,0,1),(1421159,1487,1)],
  .minus 41437872381314257606197887444158151 11 [(2,0,1),(5,0,2),(11,0,1),(311,0,1),(1621,0,1),(103886647,1486,1),(1438572075314115869,1488,1)],
  .minus 16007 5 [(2,0,1),(53,0,1),(151,0,1)],
  .minus 33998869 2 [(2,0,2),(3,0,2),(59,0,1),(16007,1490,1)],
  .minus 1427952499 2 [(2,0,1),(3,0,1),(7,0,1),(33998869,1491,1)],
  .minus 15269 2 [(2,0,2),(11,0,1),(347,0,1)],
  .minus 9018103032450633073 5 [(2,0,4),(3,0,1),(7,0,1),(257,0,1),(883,0,1),(15269,1493,1)],
  .minus 41437872381314257606197887444160491 2 [(2,0,1),(5,0,1),(439,0,1),(733,0,1),(1427952499,1492,1),(9018103032450633073,1494,1)],
  .minus 17851 2 [(2,0,1),(3,0,1),(5,0,2)],
  .minus 255149 2 [(2,0,2),(227,0,1)],
  .minus 2597047 3 [(2,0,1),(3,0,1),(79,0,1),(5479,0,1)],
  .minus 35224257011893368646864390211 2 [(2,0,1),(5,0,1),(17851,1496,1),(255149,1497,1),(2597047,1498,1)],
  .minus 7456010135224214288027004617105699023 3 [(2,0,1),(3,0,4),(487,0,1),(2683,0,1),(35224257011893368646864390211,1499,1)]
]
private def certs_10 : List Cert := [
  .minus 1822493 2 [(2,0,2),(7,0,1),(65089,1474,1)],
  .minus 328048741 2 [(2,0,2),(3,0,2),(5,0,1),(1822493,1501,1)],
  .minus 260999 7 [(2,0,1),(37,0,1),(3527,0,1)],
  .minus 2087993 3 [(2,0,3),(260999,1503,1)],
  .minus 767279750485381910266537 5 [(2,0,3),(3,0,3),(23,0,1),(887,0,1),(2087993,1504,1)],
  .plus 7456010135224214288027004617105701373 2 2593394829643204969748523345080243957 6483487074108012424371308362700609890 [(2,0,1),(3,0,1),(4937,0,1),(328048741,1502,1),(767279750485381910266537,1505,1)],
  .minus 496187 2 [(2,0,1),(31,0,1),(53,0,1)],
  .minus 12421 7 [(2,0,2),(3,0,3),(5,0,1)],
  .minus 228841 26 [(2,0,3),(3,0,1),(5,0,1),(1907,0,1)],
  .minus 11899733 2 [(2,0,2),(13,0,1),(228841,1509,1)],
  .minus 41820685651918979369 3 [(2,0,3),(859,0,1),(11899733,1510,1)],
  .minus 1749523552473011644756231433 3 [(2,0,3),(421,0,1),(12421,1508,1),(41820685651918979369,1511,1)],
  .plus 276052888052034540814577945522618777 3 63704512627392586341825679735988950 84939350169856781789100906314651932 [(2,0,1),(3,0,1),(53,0,1),(496187,1507,1),(1749523552473011644756231433,1512,1)],
  .minus 92647 3 [(2,0,1),(3,0,2),(5147,0,1)],
  .minus 253296899 2 [(2,0,1),(1367,0,1),(92647,1514,1)],
  .minus 51419 2 [(2,0,1),(47,0,1),(547,0,1)],
  .minus 1481895581 10 [(2,0,2),(5,0,1),(11,0,1),(131,0,1),(51419,1516,1)],
  .minus 276052888052034540814577945522621137 5 [(2,0,4),(3,0,1),(29,0,1),(253296899,1515,1),(1481895581,1517,1)],
  .minus 86579 2 [(2,0,1),(73,0,1),(593,0,1)],
  .minus 222389 2 [(2,0,2),(53,0,1),(1049,0,1)],
  .minus 4818674407 7 [(2,0,1),(3,0,1),(7,0,2),(13,0,1),(251,0,1)],
  .minus 173472278653 2 [(2,0,2),(3,0,2),(4818674407,1521,1)],
  .minus 1152202874813227 2 [(2,0,1),(3,0,4),(41,0,1),(173472278653,1522,1)],
  .minus 69132172488793621 6 [(2,0,2),(3,0,1),(5,0,1),(1152202874813227,1523,1)],
  .minus 441616317858413650949 2 [(2,0,2),(1597,0,1),(69132172488793621,1524,1)],
  .minus 372702466684388169491905753606863209 3 [(2,0,3),(5479,0,1),(86579,1519,1),(222389,1520,1),(441616317858413650949,1525,1)],
  .minus 352481809 19 [(2,0,4),(3,0,1),(7,0,1),(17,0,1),(23,0,1)],
  .minus 16141 6 [(2,0,2),(3,0,1),(5,0,1),(269,0,1)],
  .minus 3841559 13 [(2,0,1),(7,0,1),(17,0,1),(16141,1528,1)],
  .minus 353423429 3 [(2,0,2),(23,0,1),(3841559,1529,1)],
  .minus 186351233342194084745952876803432789 2 [(2,0,2),(17,0,1),(352481809,1527,1),(353423429,1530,1)],
  .minus 372702466684388169491905753606865579 2 [(2,0,1),(186351233342194084745952876803432789,1531,1)],
  .minus 195053 2 [(2,0,2),(11,0,2)],
  .minus 1226801 3 [(2,0,4),(5,0,2),(3067,0,1)],
  .minus 1531027 2 [(2,0,1),(3,0,2),(7,0,1),(29,0,1)],
  .minus 31307166451381794253039197823141856017 10 [(2,0,4),(3,0,3),(149,0,1),(195053,1533,1),(1226801,1534,1),(1531027,1535,1)],
  .minus 13127 5 [(2,0,1),(6563,0,1)],
  .minus 16146211 3 [(2,0,1),(3,0,1),(5,0,1),(41,0,1),(13127,1537,1)],
  .minus 112361 3 [(2,0,3),(5,0,1),(53,0,2)],
  .minus 8300671892446963889551 3 [(2,0,1),(3,0,1),(5,0,2),(23,0,1),(577,0,1),(3343,0,1),(112361,1539,1)],
  .minus 31307166451381794253039197823141858397 2 [(2,0,2),(59,0,1),(211,0,1),(4691,0,1),(16146211,1538,1),(8300671892446963889551,1540,1)],
  .minus 128166695689 22 [(2,0,3),(3,0,1),(41,0,1),(71,0,1),(701,0,1)],
  .minus 512666782757 2 [(2,0,2),(128166695689,1542,1)],
  .minus 6432010186624466331038087741770304033 3 [(2,0,5),(47,0,1),(3709,0,1),(512666782757,1543,1)],
  .minus 40884709 2 [(2,0,2),(3,0,1),(23,0,1),(41,0,1)],
  .minus 5805628679 7 [(2,0,1),(71,0,1),(40884709,1545,1)],
  .minus 35153 3 [(2,0,4),(13,0,3)],
  .minus 11248961 3 [(2,0,6),(5,0,1),(35153,1547,1)],
  .minus 2668883603505611 2 [(2,0,1),(5,0,1),(11248961,1548,1)],
  .minus 83854988380344544814501 2 [(2,0,2),(5,0,3),(7,0,1),(47,0,1),(191,0,1),(2668883603505611,1549,1)],
  .minus 167709976760689089629003 2 [(2,0,1),(83854988380344544814501,1550,1)],
  .minus 6432010186624466331038087741770306423 3 [(2,0,1),(3,0,2),(367,0,1),(5805628679,1546,1),(167709976760689089629003,1551,1)],
  .minus 954206972377 10 [(2,0,3),(3,0,1),(7,0,1),(47,0,1),(6427,0,1)],
  .minus 100000000000000260577573511370419 2 [(2,0,1),(13,0,1),(79,0,1),(2591,0,1),(954206972377,1553,1)],
  .minus 16520353 7 [(2,0,5),(3,0,1),(37,0,1),(4651,0,1)],
  .minus 165203531 2 [(2,0,1),(5,0,1),(16520353,1555,1)],
  .minus 1591563503 5 [(2,0,1),(41,0,1),(881,0,1)],
  .minus 100000000000000260577573511372819 2 [(2,0,1),(61,0,1),(165203531,1556,1),(1591563503,1557,1)],
  .minus 363877609009 11 [(2,0,4),(3,0,1),(577,0,1),(1571,0,1)],
  .minus 6432010186624466331037890175626823123 5 [(2,0,1),(3,0,1),(7,0,1),(17,0,2),(19,0,1),(5641,0,1),(363877609009,1559,1)],
  .minus 51283 2 [(2,0,1),(3,0,2),(7,0,1),(11,0,1)],
  .minus 26487544691 6 [(2,0,1),(5,0,1),(29,0,1),(179,0,1),(617,0,1)],
  .minus 13229 2 [(2,0,2),(3307,0,1)],
  .minus 26459 2 [(2,0,1),(13229,1563,1)],
  .minus 271807 3 [(2,0,1),(3,0,1),(89,0,1)],
  .minus 1630843 5 [(2,0,1),(3,0,1),(271807,1565,1)],
  .minus 309860171 2 [(2,0,1),(5,0,1),(19,0,1),(1630843,1566,1)],
  .minus 11641998175574381 2 [(2,0,2),(5,0,1),(71,0,1),(26459,1564,1),(309860171,1567,1)],
  .minus 4400675310367116019 3 [(2,0,1),(3,0,3),(7,0,1),(11641998175574381,1568,1)],
  .minus 6432010186624466331037890175626825533 2 [(2,0,2),(269,0,1),(51283,1561,1),(26487544691,1562,1),(4400675310367116019,1569,1)],
  .minus 17291 6 [(2,0,1),(5,0,1),(7,0,1),(13,0,1)],
  .minus 533204849 3 [(2,0,4),(11,0,1),(47,0,1),(73,0,1)],
  .minus 287930618461 2 [(2,0,2),(3,0,3),(5,0,1),(533204849,1572,1)],
  .minus 1200840327702767221201 23 [(2,0,4),(3,0,2),(5,0,2),(67,0,1),(17291,1571,1),(287930618461,1573,1)],
  .minus 2144700825277142257064987 2 [(2,0,1),(19,0,1),(47,0,1),(1200840327702767221201,1574,1)],
  .minus 33049839717520762181371449671 7 [(2,0,1),(5,0,1),(23,0,1),(67,0,1),(2144700825277142257064987,1575,1)],
  .minus 4162693412101175038268096828961793 7 [(2,0,10),(3,0,1),(41,0,1),(33049839717520762181371449671,1576,1)],
  .minus 13653634391691854125519357598994681041 3 [(2,0,4),(5,0,1),(41,0,1),(4162693412101175038268096828961793,1577,1)],
  .minus 27307268783383708251038715197989362083 2 [(2,0,1),(13653634391691854125519357598994681041,1578,1)],
  .minus 23899 2 [(2,0,1),(3,0,1),(7,0,1),(569,0,1)],
  .minus 8316853 2 [(2,0,2),(3,0,1),(29,0,1),(23899,1580,1)],
  .minus 380468945413 2 [(2,0,2),(3,0,2),(1009,0,1),(1399,0,1)],
  .minus 593629 2 [(2,0,2),(3,0,1),(7,0,1),(37,0,1)],
  .minus 2374517 2 [(2,0,2),(593629,1583,1)],
  .minus 398918857 10 [(2,0,3),(3,0,1),(7,0,1),(2374517,1584,1)],
  .minus 95740525681 14 [(2,0,4),(3,0,1),(5,0,1),(398918857,1585,1)],
  .minus 874876923672979 2 [(2,0,1),(3,0,1),(1523,0,1),(95740525681,1586,1)],
  .minus 547227594848350056025572717589 2 [(2,0,2),(3,0,1),(137,0,1),(380468945413,1582,1),(874876923672979,1587,1)],
  .minus 27307268783383708251038715197989364503 3 [(2,0,1),(3,0,1),(8316853,1581,1),(547227594848350056025572717589,1588,1)],
  .minus 4662401 3 [(2,0,7),(5,0,2)],
  .minus 77728945381 6 [(2,0,2),(3,0,1),(5,0,1),(127,0,1),(1327,0,1)],
  .minus 36631192303317663637 2 [(2,0,2),(3,0,1),(13,0,1),(17,0,1),(83,0,1),(2141,0,1),(77728945381,1591,1)],
  .minus 74805716740267093277359847407 3 [(2,0,1),(3,0,1),(73,0,1),(4662401,1590,1),(36631192303317663637,1592,1)],
  .minus 72692156019487586823901322278362623 5 [(2,0,1),(97,0,1),(5009,0,1),(74805716740267093277359847407,1593,1)],
  .minus 521173 5 [(2,0,2),(3,0,2),(31,0,1)],
  .minus 135617 3 [(2,0,6),(13,0,1)],
  .minus 12113 3 [(2,0,4),(757,0,1)],
  .minus 2713313 3 [(2,0,5),(7,0,1),(12113,1597,1)],
  .minus 5426627 2 [(2,0,1),(2713313,1598,1)],
  .minus 2876112311 7 [(2,0,1),(5,0,1),(53,0,1),(5426627,1599,1)],
  .minus 34869494399886211883530671331 2 [(2,0,1),(3,0,1),(5,0,1),(135617,1596,1),(2876112311,1600,1)],
  .minus 72692156019487586823901322278365053 2 [(2,0,2),(521173,1595,1),(34869494399886211883530671331,1601,1)],
  .minus 23917 2 [(2,0,2),(3,0,1),(1993,0,1)],
  .minus 50339458659237281 3 [(2,0,5),(5,0,1),(13,0,1),(1283,0,1),(4909,0,1)],
  .minus 509233963796844334597 2 [(2,0,2),(3,0,2),(281,0,1),(50339458659237281,1604,1)],
  .minus 70279324069311120253060515503233 7 [(2,0,7),(3,0,2),(5009,0,1),(23917,1603,1),(509233963796844334597,1605,1)],
  .minus 42535295865117307933000321919052715057 10 [(2,0,4),(3,0,4),(467,0,1),(70279324069311120253060515503233,1606,1)],
  .minus 28669 6 [(2,0,2),(3,0,1),(2389,0,1)],
  .minus 245681 3 [(2,0,4),(5,0,1),(37,0,1)],
  .minus 2424792701 2 [(2,0,2),(5,0,2),(11,0,1),(61,0,1)],
  .minus 711673401571364407927324352815097 3 [(2,0,3),(281,0,1),(28669,1608,1),(245681,1609,1),(2424792701,1610,1)],
  .minus 42535295865117307933000321919052717497 3 [(2,0,3),(31,0,1),(241,0,1),(711673401571364407927324352815097,1611,1)],
  .minus 244687 3 [(2,0,1),(3,0,1),(13,0,1),(3137,0,1)],
  .minus 8808733 5 [(2,0,2),(3,0,2),(244687,1613,1)],
  .minus 418553 3 [(2,0,3),(113,0,1)],
  .minus 7444383659 2 [(2,0,1),(8893,0,1),(418553,1615,1)],
  .plus 67499859160952759182934453284757411 2 67499859160952759182934453284757408 67499859160952759182934453284757409 [(2,0,2),(3,0,3),(223,0,1),(8808733,1614,1),(7444383659,1616,1)],
  .minus 35803 14 [(2,0,1),(3,0,4),(13,0,1)],
  .minus 88051637153 3 [(2,0,5),(31,0,1),(2153,0,1)],
  .minus 33925538550971384201 14 [(2,0,3),(5,0,2),(13,0,1),(17,0,1),(23,0,1),(379,0,1),(88051637153,1619,1)],
  .minus 213754301492719890721398691 2 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(61,0,1),(313,0,1),(33925538550971384201,1620,1)],
  .minus 67499859160952759182934453284759861 2 [(2,0,2),(3,0,2),(5,0,1),(7,0,2),(35803,1618,1),(213754301492719890721398691,1621,1)],
  .minus 25633 5 [(2,0,5),(3,0,2)],
  .minus 2101907 2 [(2,0,1),(41,0,1),(25633,1623,1)],
  .minus 111787639 6 [(2,0,1),(3,0,1),(3727,0,1)],
  .minus 100000000000000198406213134042271 23 [(2,0,1),(5,0,1),(29,0,1),(47,0,1),(2101907,1624,1),(111787639,1625,1)],
  .minus 22303 6 [(2,0,1),(3,0,3),(7,0,1)],
  .minus 267637 2 [(2,0,2),(3,0,1),(22303,1627,1)],
  .minus 4817467 2 [(2,0,1),(3,0,2),(267637,1628,1)],
  .minus 264811 3 [(2,0,1),(3,0,1),(5,0,1),(7,0,1),(13,0,1)],
  .minus 6962014039 3 [(2,0,1),(3,0,1),(7,0,1),(31,0,1),(1801,0,1)],
  .minus 392406959294197 18 [(2,0,2),(3,0,1),(7,0,1),(11,0,1),(61,0,1),(6962014039,1631,1)],
  .minus 9144403778193692955497 3 [(2,0,3),(11,0,1),(264811,1630,1),(392406959294197,1632,1)],
  .minus 100000000000000198406213134044731 2 [(2,0,1),(5,0,1),(227,0,1),(4817467,1629,1),(9144403778193692955497,1633,1)],
  .minus 55633 5 [(2,0,4),(3,0,1),(19,0,1)],
  .minus 651139 2 [(2,0,1),(3,0,1),(47,0,1),(2309,0,1)],
  .minus 13249 7 [(2,0,6),(3,0,2)],
  .minus 60964531 3 [(2,0,1),(3,0,1),(5,0,1),(11,0,1),(37,0,1)],
  .minus 324703066630039 3 [(2,0,1),(3,0,1),(67,0,1),(13249,1637,1),(60964531,1638,1)],
  .minus 17337000068398191082523 2 [(2,0,1),(41,0,1),(651139,1636,1),(324703066630039,1639,1)],
  .minus 87045037545019379552454697820633 3 [(2,0,3),(29,0,1),(389,0,1),(55633,1635,1),(17337000068398191082523,1640,1)],
  .minus 800321148231448212078039011631971893423 3 [(2,0,1),(3,0,1),(29,0,1),(53,0,1),(997,0,1),(87045037545019379552454697820633,1641,1)],
  .minus 68234167 6 [(2,0,1),(3,0,2),(7,0,2),(11,0,1)],
  .minus 272936669 2 [(2,0,2),(68234167,1643,1)],
  .minus 17135737 7 [(2,0,3),(3,0,1),(23,0,1),(37,0,1)],
  .minus 788243903 5 [(2,0,1),(23,0,1),(17135737,1645,1)],
  .minus 800321148231448212078039011631971895893 2 [(2,0,2),(73,0,1),(3307,0,1),(272936669,1644,1),(788243903,1646,1)],
  .minus 950231 7 [(2,0,1),(5,0,1),(167,0,1)],
  .minus 1900463 5 [(2,0,1),(950231,1648,1)],
  .minus 3439129 19 [(2,0,3),(3,0,1),(7,0,1),(11,0,1),(1861,0,1)]
]
private def certs_11 : List Cert := [
  .minus 139391501 2 [(2,0,2),(5,0,3),(17,0,1),(23,0,2)],
  .minus 2787830021 3 [(2,0,2),(5,0,1),(139391501,1651,1)],
  .plus 6934096655940312638376831709094450537963 2 6934096655940312638376831709094450537960 6934096655940312638376831709094450537961 [(2,0,2),(3,0,2),(379,0,1),(1900463,1649,1),(3439129,1650,1),(2787830021,1652,1)],
  .minus 136993 5 [(2,0,5),(3,0,1),(1427,0,1)],
  .minus 678989 2 [(2,0,2),(199,0,1),(853,0,1)],
  .minus 4627549 2 [(2,0,2),(3,0,2),(191,0,1)],
  .plus 6934096655940312638376831709094450540443 2 6934096655940312638376831709094450540440 6934096655940312638376831709094450540441 [(2,0,2),(7,0,1),(149,0,1),(136993,1654,1),(678989,1655,1),(4627549,1656,1)],
  .minus 73453 2 [(2,0,2),(3,0,1),(6121,0,1)],
  .minus 11779 2 [(2,0,1),(3,0,1),(13,0,1),(151,0,1)],
  .minus 1413481 7 [(2,0,3),(3,0,1),(5,0,1),(11779,1659,1)],
  .minus 237464809 11 [(2,0,3),(3,0,1),(7,0,1),(1413481,1660,1)],
  .minus 198500776499 2 [(2,0,1),(29,0,1),(239,0,1),(1733,0,1)],
  .minus 262648228503590002090516853342150727107 2 [(2,0,1),(17,0,1),(73453,1658,1),(237464809,1661,1),(198500776499,1662,1)],
  .minus 1541471 14 [(2,0,1),(5,0,1),(7,0,1),(19,0,2)],
  .minus 16493 2 [(2,0,2),(7,0,1),(19,0,1)],
  .minus 32987 2 [(2,0,1),(16493,1665,1)],
  .minus 643765023013005394582421 2 [(2,0,2),(5,0,1),(313,0,2),(353,0,1),(617,0,1),(32987,1666,1)],
  .plus 42597010988787658361804544707969 3 2 1 [(2,0,1),(3,0,1),(5,0,1),(13,0,2),(31,0,1),(421,0,1),(643765023013005394582421,1667,1)],
  .minus 262648228503590002090516853342150729597 2 [(2,0,2),(1541471,1664,1),(42597010988787658361804544707969,1668,1)],
  .minus 194723 5 [(2,0,1),(11,0,1),(53,0,1)],
  .minus 389447 5 [(2,0,1),(194723,1670,1)],
  .minus 1090031 13 [(2,0,1),(5,0,1),(19,0,1),(5737,0,1)],
  .minus 637873 5 [(2,0,4),(3,0,1),(97,0,1)],
  .minus 6378731 2 [(2,0,1),(5,0,1),(637873,1673,1)],
  .minus 788326121815785006036180708580338289 13 [(2,0,4),(3,0,1),(7,0,1),(223,0,1),(389447,1671,1),(1090031,1672,1),(6378731,1674,1)],
  .minus 1942319 7 [(2,0,1),(7,0,1),(17,0,1),(8161,0,1)],
  .minus 312413 2 [(2,0,2),(83,0,1),(941,0,1)],
  .minus 1070473772111 7 [(2,0,1),(5,0,1),(312413,1677,1)],
  .minus 788326121815785006036180708580340789 2 [(2,0,2),(1942319,1676,1),(1070473772111,1678,1)]
]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_0_ok : checkCerts 1 certs_0 = true := by decide +kernel
private lemma certs_0_len : certs_0.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_1_ok : checkCerts 151 certs_1 = true := by decide +kernel
private lemma certs_1_len : certs_1.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_2_ok : checkCerts 301 certs_2 = true := by decide +kernel
private lemma certs_2_len : certs_2.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_3_ok : checkCerts 451 certs_3 = true := by decide +kernel
private lemma certs_3_len : certs_3.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_4_ok : checkCerts 601 certs_4 = true := by decide +kernel
private lemma certs_4_len : certs_4.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_5_ok : checkCerts 751 certs_5 = true := by decide +kernel
private lemma certs_5_len : certs_5.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_6_ok : checkCerts 901 certs_6 = true := by decide +kernel
private lemma certs_6_len : certs_6.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_7_ok : checkCerts 1051 certs_7 = true := by decide +kernel
private lemma certs_7_len : certs_7.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_8_ok : checkCerts 1201 certs_8 = true := by decide +kernel
private lemma certs_8_len : certs_8.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_9_ok : checkCerts 1351 certs_9 = true := by decide +kernel
private lemma certs_9_len : certs_9.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_10_ok : checkCerts 1501 certs_10 = true := by decide +kernel
private lemma certs_10_len : certs_10.length = 150 := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private lemma certs_11_ok : checkCerts 1651 certs_11 = true := by decide +kernel
private lemma certs_11_len : certs_11.length = 29 := by decide +kernel

private lemma cert_exists (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 1679) :
    ∃ c : Cert, checkCert idx c = true :=
  if h0 : idx < 151 then
    have hi' : idx - 1 < certs_0.length := by rw [certs_0_len]; omega
    have hc := checkCerts_get 1 certs_0 (idx - 1) hi' certs_0_ok
    ⟨certs_0[idx - 1], by simpa [show 1 + (idx - 1) = idx by omega] using hc⟩
  else
  if h1 : idx < 301 then
    have hi' : idx - 151 < certs_1.length := by rw [certs_1_len]; omega
    have hc := checkCerts_get 151 certs_1 (idx - 151) hi' certs_1_ok
    ⟨certs_1[idx - 151], by simpa [show 151 + (idx - 151) = idx by omega] using hc⟩
  else
  if h2 : idx < 451 then
    have hi' : idx - 301 < certs_2.length := by rw [certs_2_len]; omega
    have hc := checkCerts_get 301 certs_2 (idx - 301) hi' certs_2_ok
    ⟨certs_2[idx - 301], by simpa [show 301 + (idx - 301) = idx by omega] using hc⟩
  else
  if h3 : idx < 601 then
    have hi' : idx - 451 < certs_3.length := by rw [certs_3_len]; omega
    have hc := checkCerts_get 451 certs_3 (idx - 451) hi' certs_3_ok
    ⟨certs_3[idx - 451], by simpa [show 451 + (idx - 451) = idx by omega] using hc⟩
  else
  if h4 : idx < 751 then
    have hi' : idx - 601 < certs_4.length := by rw [certs_4_len]; omega
    have hc := checkCerts_get 601 certs_4 (idx - 601) hi' certs_4_ok
    ⟨certs_4[idx - 601], by simpa [show 601 + (idx - 601) = idx by omega] using hc⟩
  else
  if h5 : idx < 901 then
    have hi' : idx - 751 < certs_5.length := by rw [certs_5_len]; omega
    have hc := checkCerts_get 751 certs_5 (idx - 751) hi' certs_5_ok
    ⟨certs_5[idx - 751], by simpa [show 751 + (idx - 751) = idx by omega] using hc⟩
  else
  if h6 : idx < 1051 then
    have hi' : idx - 901 < certs_6.length := by rw [certs_6_len]; omega
    have hc := checkCerts_get 901 certs_6 (idx - 901) hi' certs_6_ok
    ⟨certs_6[idx - 901], by simpa [show 901 + (idx - 901) = idx by omega] using hc⟩
  else
  if h7 : idx < 1201 then
    have hi' : idx - 1051 < certs_7.length := by rw [certs_7_len]; omega
    have hc := checkCerts_get 1051 certs_7 (idx - 1051) hi' certs_7_ok
    ⟨certs_7[idx - 1051], by simpa [show 1051 + (idx - 1051) = idx by omega] using hc⟩
  else
  if h8 : idx < 1351 then
    have hi' : idx - 1201 < certs_8.length := by rw [certs_8_len]; omega
    have hc := checkCerts_get 1201 certs_8 (idx - 1201) hi' certs_8_ok
    ⟨certs_8[idx - 1201], by simpa [show 1201 + (idx - 1201) = idx by omega] using hc⟩
  else
  if h9 : idx < 1501 then
    have hi' : idx - 1351 < certs_9.length := by rw [certs_9_len]; omega
    have hc := checkCerts_get 1351 certs_9 (idx - 1351) hi' certs_9_ok
    ⟨certs_9[idx - 1351], by simpa [show 1351 + (idx - 1351) = idx by omega] using hc⟩
  else
  if h10 : idx < 1651 then
    have hi' : idx - 1501 < certs_10.length := by rw [certs_10_len]; omega
    have hc := checkCerts_get 1501 certs_10 (idx - 1501) hi' certs_10_ok
    ⟨certs_10[idx - 1501], by simpa [show 1501 + (idx - 1501) = idx by omega] using hc⟩
  else
  if h11 : idx < 1680 then
    have hi' : idx - 1651 < certs_11.length := by rw [certs_11_len]; omega
    have hc := checkCerts_get 1651 certs_11 (idx - 1651) hi' certs_11_ok
    ⟨certs_11[idx - 1651], by simpa [show 1651 + (idx - 1651) = idx by omega] using hc⟩
  else
    by omega

private lemma tree_prime (idx : ℕ) (h1 : 1 ≤ idx) (h2 : idx ≤ 1679) :
    (certTree.getAux 12 idx).Prime := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    obtain ⟨c, hc⟩ := cert_exists idx h1 h2
    have hfac_sound : ∀ fac : List (ℕ × ℕ × ℕ), checkFac idx fac = true →
        ∀ x ∈ fac, x.1.Prime := by
      intro fac hcf x hx
      simp only [checkFac, List.all_eq_true] at hcf
      have hx' := hcf x hx
      by_cases hj : x.2.1 = 0
      · simp only [hj, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hx'
        exact smallPrime_sound x.1 hx'.1 hx'.2
      · simp only [hj, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hx'
        rw [← hx'.2]
        exact ih x.2.1 hx'.1.2 hx'.1.1 (by omega)
    cases c with
    | minus p a fac =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hplt⟩, hcf⟩, hFdvd⟩, hFsq⟩, hpow⟩, hcop⟩
      rw [hget]
      exact pocklington_prime p a fac hp3 hplt (hfac_sound fac hcf) hFdvd hFsq hpow hcop
    | plus p D a b fac =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hget, hp3⟩, hodd⟩, hplt⟩, hcf⟩, hFdvd⟩, hFsq⟩, hDcop⟩, hnorm⟩, hpow⟩, hcop⟩
      rw [hget]
      exact morrison_prime p D a b fac hp3 hodd hplt (hfac_sound fac hcf) hFdvd hFsq hDcop hnorm hpow hcop

private def isSmallDiv (q : ℕ) : Bool :=
  decide (q % 3 = 0) || decide (q % 5 = 0) || decide (q % 7 = 0) ||
  decide (q % 11 = 0) || decide (q % 13 = 0) || decide (q % 17 = 0) ||
  decide (q % 19 = 0) || decide (q % 23 = 0) || decide (q % 29 = 0) ||
  decide (q % 31 = 0)

private lemma isSmallDiv_sound (q : ℕ) (hq : 31 < q) (h : isSmallDiv q = true) : ¬ q.Prime := by
  intro hqp
  unfold isSmallDiv at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  have hcheck : ∀ d : ℕ, 1 < d → d < q → q % d = 0 → False := by
    intro d hd1 hdq hmod
    rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega
  rcases h with (((((((((h3 | h5) | h7) | h11) | h13) | h17) | h19) | h23) | h29) | h31)
  · exact hcheck 3 (by omega) (by omega) h3
  · exact hcheck 5 (by omega) (by omega) h5
  · exact hcheck 7 (by omega) (by omega) h7
  · exact hcheck 11 (by omega) (by omega) h11
  · exact hcheck 13 (by omega) (by omega) h13
  · exact hcheck 17 (by omega) (by omega) h17
  · exact hcheck 19 (by omega) (by omega) h19
  · exact hcheck 23 (by omega) (by omega) h23
  · exact hcheck 29 (by omega) (by omega) h29
  · exact hcheck 31 (by omega) (by omega) h31

private def checkWit (q d : ℕ) : Bool :=
  if d = 0 then decide (powMod q 2 (q - 1) ≠ 1)
  else decide (1 < d) && decide (d < q) && decide (q % d = 0)

private lemma checkWit_sound (q d : ℕ) (hq3 : 3 ≤ q) (hqlt : q < 2 ^ 136)
    (h : checkWit q d = true) : ¬ q.Prime := by
  unfold checkWit at h
  by_cases hd0 : d = 0
  · simp only [hd0, ↓reduceIte, decide_eq_true_eq] at h
    intro hqp
    have : Fact q.Prime := ⟨hqp⟩
    have h2ne : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
      have := Nat.le_of_dvd (by decide : 0 < 2) hq2
      omega
    have hf : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
    have hpm : ((powMod q 2 (q - 1) : ℕ) : ZMod q) = 1 := by
      rw [powMod_zmod q q 2 (q - 1) (dvd_refl q) (by omega)]
      exact hf
    have hpm_lt : powMod q 2 (q - 1) < q := by
      have hltAux : ∀ fuel b e acc, powModAux q fuel b e acc < q := by
        intro fuel; induction fuel with
        | zero => intro b e acc; exact Nat.mod_lt _ (by omega)
        | succ fuel ih =>
          intro b e acc; by_cases he : e = 0
          · simp only [powModAux, he, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
          · simp only [powModAux, he, ↓reduceIte]; exact ih _ _ _
      exact hltAux 136 (2 % q) (q - 1) 1
    have hmod : powMod q 2 (q - 1) % q = 1 % q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa using hpm)
    rw [Nat.mod_eq_of_lt hpm_lt, Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
    exact h hmod
  · simp only [hd0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hd1, hdq⟩, hmod⟩
    intro hqp
    rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private def checkOddRange (p : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | off, fuel + 1, ds =>
    if isSmallDiv (p + off) then checkOddRange p (off + 2) fuel ds
    else match ds with
      | [] => false
      | d :: rest => checkWit (p + off) d && checkOddRange p (off + 2) fuel rest

private lemma checkOddRange_sound (p : ℕ) (hp : 31 < p) :
    ∀ (fuel off : ℕ) (ds : List ℕ) (j : ℕ), j < fuel →
      p + off + 2 * j < 2 ^ 136 →
      checkOddRange p off fuel ds = true →
      ¬ (p + off + 2 * j).Prime := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hj; omega
  | succ fuel ih =>
    intro off ds j hj hlt h
    simp only [checkOddRange] at h
    by_cases hsd : isSmallDiv (p + off) = true
    · simp only [hsd, ↓reduceIte] at h
      cases j with
      | zero => simpa using isSmallDiv_sound (p + off) (by omega) hsd
      | succ j =>
        have hrec := ih (off + 2) ds j (by omega) (by omega) h
        simpa [Nat.add_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using hrec
    · have hsdf : isSmallDiv (p + off) = false := Bool.eq_false_iff.mpr hsd
      simp only [hsdf, Bool.false_eq_true, ↓reduceIte] at h
      cases ds with
      | nil => simp at h
      | cons d rest =>
        simp only [Bool.and_eq_true] at h
        cases j with
        | zero =>
          simpa using checkWit_sound (p + off) d (by omega) (by omega) h.1
        | succ j =>
          have hrec := ih (off + 2) rest j (by omega) (by omega) h.2
          simpa [Nat.add_assoc, Nat.mul_succ, Nat.add_comm, Nat.add_left_comm] using hrec

private def checkGap (k : ℕ) (item : ℕ × ℕ × ℕ × ℕ × List ℕ) : Bool :=
  let (k0, p, il, ih, ds) := item
  decide (k0 = k) &&
  decide (1 ≤ il) && decide (il ≤ 1679) &&
  decide (1 ≤ ih) && decide (ih ≤ 1679) &&
  decide (certTree.getAux 12 il = p) &&
  decide (certTree.getAux 12 ih = p + 10 * k) &&
  decide (32 ≤ p) && decide (p % 2 = 1) &&
  decide (p + 10 * k < 2 ^ 136) &&
  checkOddRange p 2 (5 * k - 1) ds

private def checkGaps : ℕ → List (ℕ × ℕ × ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | k, x :: rest => checkGap k x && checkGaps (k + 1) rest

private lemma checkGaps_get (start : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × List ℕ)) (i : ℕ) (hi : i < L.length),
      checkGaps start L = true → checkGap (start + i) L[i] = true := by
  intro L
  induction L generalizing start with
  | nil => intro i hi; simp at hi
  | cons x rest ih =>
    intro i hi h
    simp only [checkGaps, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1) i (by simpa using hi) h.2

private lemma gap_of_checkGap {k : ℕ} {item : ℕ × ℕ × ℕ × ℕ × List ℕ} (hk : 0 < k)
    (h : checkGap k item = true) :
    ∃ p' : ℕ, p'.Prime ∧ (p' + 10 * k).Prime ∧ ∀ q : ℕ, p' < q → q < p' + 10 * k → ¬ q.Prime := by
  rcases item with ⟨k0, p, il, ih, ds⟩
  simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hil1⟩, hil2⟩, hih1⟩, hih2⟩, hgetl⟩, hgeth⟩, hp32⟩, hpodd⟩, hplt⟩, hodd⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [← hgetl]; exact tree_prime il hil1 hil2
  · rw [← hgeth]; exact tree_prime ih hih1 hih2
  · intro q hlo hhi
    by_cases hqe : q % 2 = 0
    · intro hqp
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero hqe
      rcases hqp.eq_one_or_self_of_dvd 2 h2q with h1 | h2 <;> omega
    · have hdiff_even : (q - p) % 2 = 0 := by omega
      let j := (q - p) / 2 - 1
      have hj : j < 5 * k0 - 1 := by omega
      have hq_eq : p + 2 + 2 * j = q := by omega
      have hcomp := checkOddRange_sound p (by omega) (5 * k0 - 1) 2 ds j hj (by omega) hodd
      rwa [hq_eq] at hcomp

private def gaps_0 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (19,142414669,2,4,[353,1223,61,113,2339,7873,709,71,367,97,787,37,73,191,1553,41,1979,269,2087,2243,79,631,37,4273,5101,521,47,479,1061,59]),
  (20,378043979,7,10,[1031,79,7699,139,43,181,691,7753,647,911,151,3319,37,12799,53,199,43,113,101,17599,293,233,2731,149,89,773,83,47]),
  (21,20831323,12,15,[71,37,389,283,101,2333,1223,877,1487,47,1217,547,37,167,1019,83,79,103,173,4079,71,43,593,421,151,107,139,199,1433,3823]),
  (22,47326693,17,19,[43,331,2939,67,89,2521,41,5477,1399,829,137,43,307,431,109,2753,6793,1279,1777,349,73,139,743,1931,101,6073,1277,1409,89]),
  (23,607010093,20,24,[257,73,53,37,13147,401,137,1087,617,2447,79,89,15413,97,3677,37,1949,41,16661,53,397,43,223,2657,107,2339,1297,6661,83,367,199,101,47,43,277]),
  (24,391995431,26,27,[3023,4993,2027,263,6689,53,821,1009,67,137,2719,383,4091,127,41,79,487,47,157,2179,61,59,9839,149,971,73,131,41,14153,37,509]),
  (25,387096133,29,31,[2861,1031,109,283,61,233,43,347,1907,41,157,2441,131,19081,97,37,179,43,1193,41,1171,61,83,571,67,173,37,101,2663,107,15131,137]),
  (26,944192807,34,37,[41,157,53,61,28789,43,113,71,103,9013,263,661,79,47,443,223,307,1009,719,179,3907,839,313,59,283,173,461,3089,2543,2239,73,8423,3119,859,97,41])
]
private def gaps_1 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (27,1391048047,38,42,[389,101,313,103,8689,109,479,7333,10133,4397,71,41,2633,47,8543,271,28387,3433,659,1021,22091,37,179,1439,6991,61,35171,269,1993,15313,43,59,14437,859,41,263,1997,3491,109]),
  (28,1855047163,44,46,[293,149,4421,307,191,89,1471,113,127,7159,373,229,389,401,79,47,37,4909,4733,6673,937,34361,71,1307,10903,53,257,541,751,3863,47,32971,131,43,503,103,17539,41,32909,79,21179,8369]),
  (29,1948819133,47,49,[47,35267,79,157,3079,659,37,35747,3643,43,181,40289,577,193,1657,37861,1699,37,131,61,383,71,25609,43,12391,463,79,3491,83,97,41,2017,6329,113,7001,277,53,1123,40559,109,61,1097,3947,41]),
  (30,4758958741,50,51,[36749,167,37,211,461,4339,97,433,23399,149,743,419,41,7727,61,11131,1663,1031,67,277,13171,9257,37,43,347,163,359,26813,953,3779,2467,5323,71,2087,79,227,53,37253,641,137,41,42577,8069,199]),
  (31,4024713661,53,55,[5563,151,701,5857,79,229,41,797,193,36749,59,197,101,827,89,1433,14369,1709,6563,6971,337,617,21851,59,347,227,2789,43,467,71,10111,37,8087,83,67,4591,109,61,367,53,37,251]),
  (32,2300942549,57,60,[211,131,19597,37,271,769,41,59,227,43,353,18947,1831,727,103,71,107,3613,47,39139,151,1049,53,59,577,37,163,97,61,26681,223,43,347,8689,2281,541,653,39191,109,17107,7489,41,83,7933,43,2053,167]),
  (33,6291356009,61,63,[383,18127,113,347,47,8707,23603,1637,21601,137,5807,41,103,37,131,1483,2281,4211,1523,41729,107,73,37,709,1117,4967,14221,31643,15053,61,67,307,587,41,4057,953,233,151,59,43,193,983,73,283,33107,22727,271,61,89]),
  (34,8605261447,64,65,[59,9833,89,22571,193,109,499,367,80929,41,67,149,43,1249,157,47,113,16477,6367,233,67619,461,3557,6521,41,223,36067,25579,45233,1607,47,12289,521,251,12251,281,137,73,9011,101,8263,45943,16747,211,131,439,163,43,97])
]
private def gaps_2 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (35,16808773277,68,69,[167,149,673,49927,41,37,73,347,38921,53,79,5051,211,163,1439,647,34469,113,547,41,941,25457,18307,1031,521,89,1861,58937,1511,73,4903,19273,2897,2903,71,119701,619,233,96043,277,1759,43,179,367,101,1063,57557,48533]),
  (36,20068818197,70,72,[128761,7349,379,14723,37,4271,47,181,101,191,61,2333,20101,25841,9791,211,59,71,12893,89,24049,1559,11807,1601,130411,37,103,131,43,53,1117,8233,73,269,47,367,104639,37,30839,353,43,18521,149,283,313,53,89,23857,38303,271]),
  (37,59942358571,74,75,[43,89,25037,3413,101,647,107,193,313,571,269,53,9049,21059,131,73,5867,157,3011,123407,41,37,83,491,156259,691,174673,277,1429,67,89,41999,1069,127,181,59,35437,161167,23201,1489,1931,1847,221773,1153,53,613,2203,1993,2347,61,21269,211,2531,34211,7549,233,79,131]),
  (38,23323808741,77,80,[107,331,383,19037,109,71,251,47,4591,9949,4013,269,78593,36161,76537,631,73,41,79,967,1291,1459,1129,131,227,89,379,53,127,113,211,97,373,139,281,83,8861,179,569,10663,59,37,41,71887,48187,74377,4093,17377,1801,47,1571,257,4219]),
  (39,53241805651,83,85,[53,3407,1097,109,74897,137,443,761,9901,8009,59,67,587,37,36697,181,53,16699,11867,311,41,88547,125899,79,71,773,7393,193,1151,347,2399,67,151,229,47,2269,43,2753,157,111091,8263,2837,5827,61,563,71,37,24749,1669,149,251,47387,1187,3361,227,1201,21059]),
  (40,47203303159,87,90,[67,89,191,37,79,151,113,61,131,15551,4973,1543,47,136603,37,1061,199,73,563,17939,144167,11677,7027,2999,41,541,157,1283,167,101,1193,109,43,197,1249,11731,487,41,37,8011,6569,67,631,593,461,216679,421,2551,22259,757,22129,4549,25763,307,47,71,3823,10163]),
  (41,98276144093,93,96,[37,821,661,284587,1871,101341,787,18089,7919,62131,89,251,47,127,61,2011,41,16349,19793,919,773,1303,241873,727,43,83,299861,211,59,137,397,2819,37,1811,43,163,10181,10159,1499,41,223,599,27143,96137,18517,229,149,349,11131,239,563,52691,2137,41,47,401,14629,281,9491]),
  (42,82490815123,97,100,[16747,173,151,7487,174197,71,167,266587,50993,8233,43,8069,1543,86561,41,277,353,37,137,2879,20389,1151,43,33223,197,216379,397,1697,8291,109,193,62773,47,1777,59,97,373,41,2417,569,313,103,131,251,79,1913,71,101,41,347,1051,73,199,53,157,83,107,1231,250123,811,2819])
]
private def gaps_3 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (43,250964194171,102,104,[37,56909,1213,5023,1993,107,89,71,6389,59,83,61,25589,11597,2281,118799,347,461,101,109,383,137,37,404779,509,569,161957,59,131,61,53,2069,47,73,947,107,41,233,1307,22277,1667,443,229,151,53,5693,47869,47,284957,1439,389,126743,43,5659,37,73,1787,17099,547,41]),
  (44,141846299801,105,107,[59,41,709,433,71,81239,97871,79,197,157,127,1483,17681,41,53,37,233,101,196159,43,103,89,328051,251,229,173,81527,37,210943,71,919,547,53,241,29077,70271,3691,223,2861,149,83,9769,73,17107,174851,206993,929,220169,151,38231,41,193,179,373,3389,59,61,79,50957,43,350429,3169,113,211,36341,83,1993]),
  (45,63816175447,109,113,[9511,103,2039,197,61,67,54563,71,59,53,179,257,733,151,1171,37,10343,96643,13001,21419,293,26267,449,79,6451,43,139,937,89,1237,47,743,73,103,557,149,191,134587,653,757,107,53,83,59,7753,83423,373,36599,3671,167,379,127,439,401,1409,673,5743,2677,2903,53,151,61,113,229,43,15473,3697,193,311,67]),
  (46,131956235563,117,119,[911,379,1051,61,7621,103,41,11731,59113,107,211,37,213881,293,14621,593,23917,43,101,3491,41,239,47,2083,863,37,48767,46639,17299,373,238009,661,43,59,8699,4637,5711,103,479,67,79,127,73,71,811,37,224267,167,93001,2003,157,5153,467,109,3793,1471,131,337,36343,53,21559,155317,1709,7499,144611,307,51283]),
  (47,681753256133,123,127,[101,43,313,56597,5519,991,251,79,409,83,17569,277,179,10771,2003,41,730837,523,103,647,37,165947,151,317,179923,70913,1709,43,73,11953,641,47,211,131,4027,1483,16189,52457,401,71,53,711967,30553,7547,97,1181,827,10799,977,1831,347,41,354743,37,1031,1237,59,83,173,101,193,71,743,37,43,3847,104059,151,471749,468491]),
  (48,482423533897,130,131,[282241,61,518017,79757,36559,71,41,659,67,10601,37,43,349207,409,103,8101,149,47,79,163,503,37,1061,27409,27983,167,433,4973,59,128351,5179,89,139999,41,2087,47,683,197,241,239,233,61,1171,83,1619,41,37,19477,97,107,1321,43,31727,1327,89,839,613,77611,195907,151,15643,149,313,76651,113,173,41,67,71,251]),
  (49,297501075799,133,137,[11443,157,37,41,3911,43,1493,35419,495433,5113,1061,11551,1153,1831,199,41,71,587,5507,1423,61,2441,1303,83,103,251,1997,2029,1879,443,59,173,617,1433,37,1459,47,1019,7621,124339,97,6737,15259,101,43,2819,67,6917,193,60937,59,157,79,47,93913,47881,103,127,37,337,2251,275131,113,18313,26449,1097,56467,13553,37,43]),
  (50,303371455241,138,139,[4013,56921,463663,41,173,887,1523,421,59,170971,1489,743,2689,5711,37,269,61,97,2459,36527,2579,63281,47,853,1567,11483,3067,131,12829,661,101,577,359,293,61,47,313,1721,103,139,53,151,479,79,307,56941,109,2953,37,1597,179,7001,67,72973,76207,71,137,57781,53,107,89,83,983,2027,101,6779,3191,526501,79,92413,1579])
]
private def gaps_4 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (51,2209016910131,144,146,[229,41,79,59,4049,43,1447,630481,139,328687,149,613,151,167,83,163,23327,19259,77417,127,101,71,1187,1913,977,17401,908081,41,199,379207,1249,263323,533459,10337,37,2243,761983,181,1169747,41,53,2381,31183,2351,340583,43,2347,1151,2048833,367,79,409,359,73,266351,136481,37,5039,53,417437,1697,4637,113,191,3361,599,167,83,1231,691,701,43,109,1325227,7537,431,388573,482017]),
  (52,2336167262449,147,149,[997091,347,739,1231,53437,41,37,139,18217,43,3833,71,400657,6857,97,173,353,1907,102539,79,823,263,197,9907,47111,1786021,107,13339,47,53,80149,17987,503,359,1499,193,191,257,1619,10099,761,61,109,597497,379,113,227,43,34057,1867,73,3943,557,590323,104009,1307,1997,2593,101,5849,690089,37,6277,433787,433,2381,41,173,1509229,116681,449,73,1981403,11719,61]),
  (53,2205492372371,151,152,[541369,173,227,603923,89,67,1229,269,43,257,71293,128747,53,41,193,47,557,859,109,229,15973,59,457,139,443,3491,241,37,47,1237,7541,179,97,3257,257321,439,2251,37,985013,647,601,591317,593,73,617,181,70913,353,87853,151,79,379,99571,68729,10627,47,211,53,59,2467,37,450071,419,139,267737,3889,103,83,11353,71,2819,41201,21397,421,66361,929,6089]),
  (54,738832927927,153,155,[1619,73,383,47,5077,103,404113,37,3371,41,410323,179,1181,619987,509,941,20753,977,1987,59,48991,83,51913,463093,1031,751,73189,9173,43,87407,37,53,113017,151,107,41,139,67,883,4561,37,419,79,12251,576217,131,2083,251,53,41,167,3697,283,139487,222109,378193,149,38671,1861,5209,8623,3701,257,47,191,61,68041,1399,79,73,499,70297,59,109589,433,173,46997,14081,67,2039,66221,43]),
  (55,2496646209271,159,162,[91411,3769,43,71,2753,5441,971291,668989,67,557,173,59,227,137,5693,653,251,26927,13757,2671,139,24203,131317,379,1571,9337,41,83,6673,163,54403,757,73,127,149,5527,181,503,1567,5939,114089,37,11059,79,257,223,167,1992139,1409,2172491,43,1063,4463,9241,157,89,1151,1583,3181,203431,35771,139,101,151,41,22367,53,563,120293,29921,2521,3449,1709993,4391,47,8209,109,37,1307767,73,43,313669]),
  (56,4260199366373,165,167,[151,103,19037,491,47,154871,37,53777,2269,101,59,17449,73,751,193,359,131,565283,1523,83,137,53,1063,151007,443,13313,41,283,27701,3109,1507421,6481,2707,1453,97,307,73,4523,118843,277,101,113,587,733,83,2256697,59,431,43,228341,269,186917,409,61,2659,30319,328429,478169,107,79,199,167,47,37,2019137,59,311,18367,799979,109,9319,67,313,37,179,1367,43,113,613,73,493873,1033,123727]),
  (57,4442109925217,169,171,[857,160997,263,59,673,37,401,654799,463663,379,239,1363259,53,109,461,1748951,311,37,6607,137,283,41,421,1693,103,433079,953,370493,71,1163,47,43,67,139,2879,389,617,37,1367,179,397,1873,1187,79349,61,107,383,95089,39703,367,71,4373,557,223,293,59,41,4967,43,53,668243,17443,61,2543,613,337,163,2087,113,75083,43,1091,167,5323,2647,2473,67213,4421,173,197,37,821]),
  (58,9383081340541,173,175,[191,101,239,89,337,157,281,2903,521,1171,2287,197,313,275059,17183,67,37,877,139,449,839,71,2045629,2207,688697,4943,23899,71317,179,137,3833,1873,47,491581,53,60133,443,57977,59,83,491,71,43,70313,131,47,911,277427,199,590363,37,41,293,3687163,68819,61,861391,251,181,45979,79,468493,5347,233,18757,83,103,660983,12547,1789,24977,3637,120049,173,193,424757,37,613,21401,50549,907,89,515857,379,37])
]
private def gaps_5 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (59,20761252261751,176,183,[179,47,71,67,101,25589,1553,191,53,5471,8017,1049,331,197,15581,467,3491,1009,283,37,1013,313,50207,7452659,211,4657,10039,2447,83,181,47,1198447,37,5669,2381,1291,6563,647,1063,15959,53,6389,2963,709847,1444483,173,3067,335743,270577,967,73,1525703,59,37,727,709,103,1109,439,4889,2267,127,245983,223,769,67,251,1187,71,79,139739,241,197,47,3701,905453,337,97,23801,43,89,10181,526831,50777,607,61,494939,1297]),
  (60,4872634110067,186,187,[5927,97,13397,2293,107,647,3575639,37,1889,389,413869,49877,251,1567,89,41189,79,63649,1259,37,10529,59,66919,7177,83,43,313,3889,2381,521,1201,97,41,714143,149,2591,11593,127,43,769,37,257,1051,290201,47317,837451,1447,61,1621,40429,10667,1951,93113,47,367,439,487,59,21377,1186001,12511,1249,1163,61,277,6203,53,41,475283,73,129443,21673,59,193,461,811,43,52837,971,87151,47,188609,2347,1789,37,79,1399,251,653]),
  (61,9105981382177,189,191,[113,199,647,272411,9787,89,4229,83,93493,79,1017859,169159,359,379,13313,109,809,16699,69439,43,42929,1871,1697,73,7433,47,977,41,72169,53,71,4039367,101,103,12107,9817,67,24419,37,47,131,54331,157,20921,61837,39929,107,7547,151,59879,39791,2659,59,137,43,89,12487,541,193,5737,239,113,781321,47,1733,2851,320609,43,616277,37,71,201767,67,677,167,4339,79,3821,277,83,47,77261,673,7669,228989,41]),
  (62,9344093035661,194,196,[1709,422431,53,37,179,293,974737,43,11177,557,59,587,44543,11437,3287059,67,241,73,609107,5953,3677,2114351,283,173,41,276629,14009,1459,839,239,83,61,863,257,9473,103,2437,349,41,1367,57829,101,223,181,479879,79,601,72139,43,617,37,137,317,53,157,842969,7577,149,127,47,491,41,1091,55903,59,683,61,6917,53,71,337,37,1030583,499,677,97,883,1552561,67,2789,107,691,59,37,25439,61,281,91463,569,1013,79]),
  (63,12644461143649,198,199,[199,1459,47,79,20101,1123,229,73,37,983,269,59,97,53,2729,461,41,383,8719,227,131,51197,109,61,223,659,991,43,41,27107,118037,3821,1297,379,409,2297,389,101,139,233,146023,163,137,2501923,89,197,5087,1291,83,127,1399,73,241,37,43,499,4529641,67,6679,839,47,320041,61,2917,5419,41,43,911,271,107,113,2971,1907,581549,177761,79,907,53,181,1049,191,214033,2032783,547,71,179,1733,37,151,109,743,41,269,3587587,563,293]),
  (64,22099408494481,200,201,[1141999,271,257,173,2357,41,397,179,3967,248189,89,213223,61,59,101,1661311,79,2628139,947,43,14087,223,2347,53,127,1847,28541,67,37,1103,163,293,557,113,47,5233301,181,2939,41,541,787,103,43,1938623,307,244837,67,521,37,2543,8293,73,233,1223,1021577,83,739,191627,179,36137,4349,37,89,79,41,613,197,792131,113,53,563,5477677,229,1439,131,5711,593,297377,271,107,2596241,37,463,829,59,953,8147,27239,67,89,431,1061,181,27743]),
  (65,5120731250207,205,208,[139,49103,5659,12541,883,97,59,37,463,77591,61,971,331,167,193,43,73,71249,83,71,1039,653,47,199,1049,641,45971,859,5081,31657,45989,13553,168193,271,79,96461,103,1061,412051,337,715549,71,257,26839,62653,149,607,1180691,4707779,107,131,409,43,869131,3433,1663,4409,86257,479909,673,367,47,318419,659,53,2551,89381,83,10691,41,193,2909,51599,37,1733,7789,317,181,1009,3221,8297,79,2821991,71,547,4273,109,90379,2087,67,149,89,47,83,151,373,191]),
  (66,10653514291843,209,211,[157,229,1619383,103,41,659,137,61,113,1825679,743,69233,67,42767,83,109,11287,1559,281,37813,769,367,2417,37,107,421,2083,449,349,797,4705381,2498653,1201,1187,163,223,199,139,131,89003,41,73,173,1999,43,191,89,37,157,331,8053,379,677,59,227,101,53,37,78569,127,2347,5273,4179473,523,61,17443,262139,211,5521097,251,1601,59,919,1889,197,97,647,269791,113,971,37,6343,226283,1753,4639,2203,883,167,101,618337,583147,2729,499,47,577,431,173,858427,127])
]
private def gaps_6 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (67,47137733785861,214,216,[97,53,71,877,113,183487,41,10889,127,251,107,12791,3527,197,562753,1766057,331,8477999,5732249,37,41,239,5028917,3097279,647,718241,79,431,73,100981,1001027,2099,53,47,359,565391,149,4801,739,59,37,30259,167,157,562193,118687,257,5843,47,233,16103,181927,43,101,70583,13781,191,61,1019,83,41969,1181,131,4679,30529,109,4019,977,3175811,8219,11689,127703,3253,37,47,61,863,17029,119611,474491,149,103,41,163,37,97,66107,149269,43,139,2659,3499,2617,59,199,41,277,173,72019,929,79]),
  (68,82385435331119,220,224,[53,10831,243671,419,9383789,1097,2777,227,181,10331,5927,4007,17483,65179,41,32089,53,307,37,521,1632919,43,47,127,16645133,41,71,65393,97,157,131,619,43,59,193,792049,139,457,20051,1371551,129419,1279,173,443,281,83,797917,433,37,50341,15519377,316583,217739,19237,97,167,1291,4211,953,89,317,47,283,109,1171,270833,191,1769293,84697,43,6605561,151,163,379,67,73,3271,467,397,137,37,61,1258207,743,41,59,1709,6263,1277,71,107,5711,613,1336271,43,83,41]),
  (69,15712145060693,226,231,[53,41,109,257,79,887,83,60509,43,935861,587,89,41,213649,67,239,2311,853,40277,47,73,169777,631,499,6029,11821,2447,14177,1744361,61,37,657413,2315063,83,131,4441,2343889,41,151,149,211,73,199,461,442237,4219,61,43,59,53,37,71,439,15451,67,1609,727,313,523,67453,157,359,37,337,937,89,59,379,97,107,1149917,2339,3271,127,1433,86579,1933,47,227,53,41641,143419,298013,37,151,53819,49459,12037,2711,1759,331301,4339,787,475721,877,919,5094797,97,5801,6043,25537,59,137]),
  (70,14998144209049,232,235,[53,10273,123493,373,2711,47,163,193,10607,97,59,882031,6553,967,10457,223,569,677,47,239,983267,2377,73,83,43,41,89,204101,370213,547,3323,23417,37,661,307919,1151,631,11399,4787,789739,31963,4451,443,449,131,1709,199,53,79,43,877,833713,89209,89,1013,709,101,173,487,563,293,62057,39233,43,41,3588029,59,193,73,8261879,97,8423,63499,6907,3739,9103,325849,457,113209,181,863,53,379,59,61,171077,67,5414557,101,41,43,839,2161,2458873,3217,149,587,1777,83,1447,61,9679,163]),
  (71,138965383978937,237,241,[199,658649,823,41,283,619,293,906343,103,179,307,83,557,73,1877,53,564233,85009,61,47,2591,2005859,59,43,55547,223,337,97,107,1796657,127,1423,79,6359,389,269,3319,1699,101,149,1429,41,32686993,601,2521817,4483,2237,5395343,53,5953459,131,1670687,37,991,383321,191,9839,79,10133533,229,227,199,37,47,83,10027091,233,12281,71,81283,761,15511,1246513,241,18648083,61,3853,4357,613,196193,617,139,73,24473,67,1237,4022147,1031,401209,97,11143189,71,193,3203,41,107,59,10739,211,2327417,5413,46601,163,5623,9631,1097,79,47,4153]),
  (72,111113196467011,244,246,[71,37717,241,93683,131,349,419,41,1471,109,32441,2417,883,73,83,191,167,617,43,293,37,431,71,411013,16515019,173,641633,1753,677,1708951,79,56873,73,29327,211,337,9181,149,83,593,53,1597,353,43,97,1667,103,1553,67,3001,983,2411,24103,439,43,101,61,199,49939,2551,59,1112779,104161,71,167,223,2699,41,107,89,4261,2224283,193,53,11903,97,241,818453,37,911,41,995669,10613,131,43,12815471,613,151,113,37,53,181,556789,47,743,10303,288583,59,211,107,4421,163,91813,2801,27941,293,1194343]),
  (73,24179270588173,248,250,[613,41,353,313,1031,1481,919,8231,10639,3187,18839,71,89,5351,1103,223,3061997,610301,179,557,47,1171,133669,29437,647,1721,3343,211,3769,52609,122503,79,139,37,2767,13709,137,13486507,6569,59,511831,107,16097,61,1621,43,317,397,563,21517,8963,25031,28151,109,311,525541,37,1231,62053,359,15391,157,7489,743,67,113,293,445321,2925119,1873,16273,5197897,5851,59,47,2069,599,99317,9241,723467,1213,3847,151,1553,43,727,427433,383,37,818383,976601,101,53,47491,521,163,313,971,4073,61,1915619,18311,97,73,193,1440079,47,269]),
  (74,57360609786539,252,255,[863,607,1613,47,421,71,131413,3061,1451,1301,37,487,163,7459,20753,109,47,433,1292593,127,83,971,641803,53,907,41,43,18371,439,89,537133,4397,1607,821,211,2437,20332343,1291,131,4546889,491,173,2593,11969,61543,733,113,2381,122533,389,37,61,617,375983,3413,4211,89,167,14085013,2063,479,149,75377,709,12583,293,193,71,18059,61,53,2711,37,1147067,547,8573,82037,131,43,257,1633873,431,223,719,37,2833,47,1373,53,41,420047,509,19466387,2053,83,22739,307,107,73,59,37309,41,62053,37,503,101])
]
private def gaps_7 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (75,145508250945419,261,267,[131,3833,44851,251,41,883,503,181,5861,143569,271,487,89,1289,109,10211,431833,41,211,37,73,388109,107,5869,3024689,223,331,8227007,53,25343,2593,101,241,4433729,619,269,199,79,4493407,17959,47,4549,5743,43,1072429,71,59,572419,383,67,163,443,577,37,467,10163,8487313,167,263,563,397,53,79,9391,61717,73,37,83,89,26339,277,179,4671479,2389,821,601,53,14177,281,1217,41,173,43,5479,347,5281,61,491783,73,37,311,260809,463,41,223,2347,2069,233,1381,59,3037,23369,7993,1489,14633,2011,461,4337,2957,53,71,2939,47]),
  (76,98103148488133,270,272,[44207,8839,47,59,73589,172321,89,76757,2389,37,179,35327,1453,4651,317,1949,61,181,9137,21221,83,65557,3049,12989299,79,41,149,157,409,877169,47,719,509,1319,20023,127,27329,59,15817,97,4216957,37,241079,13267,83,151,443,71,1873,373,673,256603,67,823,1171,61,433,3331,305029,199,1700047,690509,10331,18461,53,20565607,27803,2131,1699,2377,3299,97,15053,397,263,43,127,233713,37,1573541,311,139,941,953,163,13446463,191,17939,353,131,5135917,1123,1292251,73,857539,59,859,83,79,227,37,41,1896527,167,707261,36587,1575677,1543,2087,137,569,283,109,41,67,43,71]),
  (77,214198375528463,275,276,[601,12979,885893,22153,39877,9803,59,79,1229,137,50513,12478331,5712529,2431061,6873949,19583,23899,829,47,7151,11593,3341839,331,37,43,8810441,15641,293,63629,3041,389,241,10141727,41,3169,61,28319,99761,347,22571,53,28559,1103,37,5101,131,2251,1493,8147,283,521,41039,681773,691,37,2699,239,73,59,127,89,1259,2011,4177,43,444893,167,10513,8819,929,499,1601,349,41,1223,113,71,37,79,7619543,547,10477,145399,5657,3371,199,6121,97,83,53,37,773,503,541,103,137,186793,223,41,1483,1882717,233,919,337,36217,73,21032567,10883,569,4363,168253,41,2963,1571,59,696053,6977,11518289,43,479]),
  (78,471911699384963,280,283,[877,9397,4147147,661,47309,27827,199,37,106367,113,9923,434461,2731,569,83,47,107,67,271853,499,79,311,73,41,6323,114859,2183789,61,157,149,59,2203,181,212791,3848447,163,251533,41,67,55009,83,43,3329,71,277,259009,313,577331,10213799,223637,13747933,829,86353,461,2473,3547,227,3600917,159233,2129819,89,151,449,14220197,7128749,2777,37,239,359,137,127,191,47869,53,1459,39703,10601,7129,563,37,67,491,2321017,13337,11329,109,42709,47,59011,101,73,83,1399,10622099,90511,54493,316777,1289,1361,347,41,997,47,131,739,283,1193,43,71,1181,127,941,41,137,6827,263,13360511,8443,113,2381,61,43]),
  (79,678106044936511,287,291,[139,2309,83,167,375091,89,17981,137,163,43,3253,473257,7219,61667,0,2574043,32378029,1385749,3671,37,41,307,783323,506843,23071,6737,293,53,127,6793,47,433,89,73,3209,249593,61,947,2081,6091,257,227,199,71,139,53,1061,141311,1327,43,2706169,137,194521,373,83,1423,41,347,101,163,607,13173467,103,59,331,37,120539,19697,1399,45077,69463,79,173,17231,181,47,11829437,269,53,73,59,2673397,67,881,271,107,509,71,5077609,89,43,12517,12113,179,0,53,61,6659201,277,131,311,37,251,67,17792279,490697,233,13721297,5297,15583129,211,227,2113,619,19582007,307,19642001,59,204367,79,383,4139]),
  (80,486258341004083,294,296,[277,1163,13936423,229981,347,167,53,2789,6659,101,307,3142387,41,37,1499,59,1609,5081,73,661,33679,1013,1631521,421,1459,27767,887,136739,288493,71,47,97,109,46036759,122231,1435079,67,3271,641,179,313,881,79,601,24371,1319,61,2579,3769,74729,83,23537,43,233,153281,2084833,3331,349,127,26119,353,157,241,22502983,12101,199,1097,61,59,37,101,47,283,8597,1087,7079,983189,83,13613,2549,37,113,1697,27239,701,975011,53,41,149,8117,223,1759,15461,43,3072169,179,139,1723,383,877,359,47,137,101,181,1847,397,59,61,167,131,197,347,103,157,41,71,839,47,79,1019,683,67,1009,857]),
  (81,518557948410967,301,302,[311,116269,13309,8842123,43,73,613,335719,8093,79,47,2099,7907,421,7859039,101,1481,43,151,1087,89101,1103,281,71,149,61,3527,113,1954177,4131031,199,97,41,739,92251,37,10889,3079,307,152381,1558813,10103,417293,41,83,389,103,2741,115849,59,229,73,3019,761,47,67,1777,43,31513,859,379,167,1877,691,24251,29327,347,41,47,3803,2749919,2521,593,337,317,67,53,127,61,1051,185821,1384861,1307,43,6165251,227,71,89,137,3313,383,6315371,452731,787,3511,857,12478483,2621,37,11783,7549,367,41,42254489,79,101,71,71479,419,151,5779,277,7213,67,127,97,1255337,265757]),
  (82,497067290087413,304,305,[271,41,521,209221,233,167,659,19963,199,43,131,379,59,3769,2243,681047,53,37,107,191,108961,8309659,89,1051,42989,127,9439,863,2543,67,61,71,65983,53,1559,1366753,1367,47,887,277,197,23041,3493513,72469,141709,15761,103,263,698653,28433,137,257,67,47,449,37,479753,167,1283,21737,101,241,20393,50097959,43,443,43867,157,547,59,61,349,199,2309,32719,13687,23197,491,37,109,1291,1049,97,73,1627,1999,104561,653,37,227,43,163,64171,41,881,47,1163,4229,71,1733,655351,79,22307,1523,43,173,44293,211,103,135007,305873,20663,10141,63397,1303,9923,347,71,2207251,1973,457,59,47,149,311])
]
private def gaps_8 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (83,507747400047473,306,309,[250027,83,61,21383,23669,449,337,479,167,43,59,1464241,79,4093,97,107,212987,37,421,1579,2526383,127,41,73,71,523,83,59,1627,53,331,163,113,503,1426543,9241039,4001,135599,113413711,11649479,109,283,19403,1755883,47,463,53,89,211,2721871,103,4799,631,317,25163,439,14308661,260723,7331,43,4358059,37,173,1163,293,7673,99707,73,71,131,301493,5281,41,281,31547,643,42467,139,53,199,8678783,7860187,16664477,1506091,563119,37,197,69247,4273,1117,191,71,1736051,653,1069,218839,5557,53777,37,3928453,706033,41,127,1511,47,1091,269,97,4003,557,443,227,167,112913,61,769,7193707,16979,59,4073,7577,139,14149,797,157]),
  (84,670250273356109,313,317,[466073,53,103,953,2729777,107,30871,191,564103,1307,157,173,131,7602743,172009,12497,5011,179,109013,283,1939381,89,541271,101,109,4931,2851,349,97,1171,59,38821,331,83,53,1493,67,4421,5413,73,971,421,43,1995061,41,1277021,13789,17669,277,2647,53,883,1070021,3499,49927,997333,10663,41,16616023,61,1853749,1039,34159,37,46853,2971,191,141023,263,273061,797,12433,211,9431,1872547,149,35839,151,461,2357,5101,47,2188231,239,7955543,9547,79,193,199,127,313,204437,12893,431,443,347,1907,61,167,53,317,1163,1193,2017079,571,479,73,37,43,6642487,79,20873,523,509,467,1613,15661,67,113,149,41,5927,394739,743,47,109,1049339,337,3707813]),
  (85,2441387599467679,320,322,[71,79,47,2239,1054549,484361,9433,37,3552713,3673,67884163,191,683,41,241,67,61,43,137,103,21647,79,41,5197,3643,139,974411,101,107,127,6967,2333,554347,326149,919,13380149,37,960353,1609,71,331,47,43,1879,1429,73,4603,2748241,755401,59,311,281,467,61,181,389,67,6263,431,47,101,22075687,419,71,1639999,19403,179,144583,53,26681,472847,79,89,4831,2281,1619,1399,78779,293,271,307,10883,809,647,53,37,151,617,2039,23949293,3217,503,46153,701,4129,107,6733,43,251,334133,41,278147,1583,4978199,59,4591,40973,997,37,2851,61,22067,887,5801,373,505819,73,2129,12533237,53,67,37,179,101,163,421,661]),
  (86,844893392671019,324,327,[4875133,2269,283,61,37,9234521,697069,379,443629,145963,977,41,17443,197,1316983,1319,9044831,54497,37,10631,2659,8689,751,41,72269,15679,75539,53,43,71,4177609,739,199,383,18137213,67,167,431,83,25759,131,152239,43607,593,7536647,23431477,79,1327,71,1708807,5003,659,3391,25633,251,331,61,139,97,173,59,1097,12422119,2027,11173,101,107,17599,6803,293,197,44597507,2002079,307,53,10531,397,1039,43,59,1993,37,239,158009,41,599,137,601,1495279,83,883,1009,408809,919,199,457,67,41,863509,77747,2023817,613,229,5501,113117,347,10331,53,265231,0,157,17168491,12433,439,47,241,149,1153,569,37,3677,233,1453,1721,379,547,907,119293,1373,3217,193,421,7883,10135201,388277]),
  (87,1598729274799313,329,332,[173,37,67121,127,281,463,5533709,4513,3217,107,71,831631,683,37,263,37123,11158333,79,827,98909,409,137,22541,139,61,197,101,179,33773,239,116681,557087,43,3559,511409,71,149,672323,1215779,181,41,89,4073,79,26048821,18181,1499,97,211,37,5824843,167,2897,19237,1061,193,73,271,608519,317,1626901,967,229,151,47,1109,1973,131,6163,937,6991,43,37,1729307,36343,59,2846323,41,1319,99709,419,47,17489,9433,43517,11173,1193,3001,907,53,1811,2791,79,4106279,40444843,89,73,30181,71,167,41,1759,191,37,2306063,107,139,47,31756253,283,10949,2197189,63577,103,1531843,101,73,113,619,89,47,487,1063,199,14731,7741,1723,1153,8867,2459]),
  (88,277900416100927,333,336,[344753,8669929,71,343963,43,47,53,211,482897,317,6575299,593,101,107,19069,5437,193,73,551917,1584017,1667,157,269,271,113,6271,7159,1423,167,4982897,1583,43963,293,97,1802683,41,199,7079,572699,7951,13477,2543,43,2437,71,643,15101,65617,59,131,1516633,37,151,787,1549,15995713,61,109,163,13709,6977,73,3557,653,59,5952083,90121,811,71263,89,337,5995043,41,47,41981,331,12347,223,421,107,167,37,547,859,131,228359,10733,1031,245389,47,6673,928607,1747,37,113,6359,89,41,6674891,239,3129617,1531,32579,141221,53,11471,281,3853,103,163,7759,79,41,107,1123,2383,227,67,1217,53,157,863,390953,1439,3511,9199,6491,251,12477239,342239,83]),
  (89,3346735005760637,340,343,[37991,775939,4637,197,37,139,199687,1051,899051,223,97,71,227,163,47,50051,101,2182057,1543,7933,167,23609,19541,1346341,911,107,53,137,79,827,8783,257,43,6343,14413517,213553,4423,11613463,73,37,97,89,631,2791,53,191,113,2441,617,3547,67,109,0,41,71,0,6907,47,24071,44008819,211,9279559,11351,78017,2053,149,39563,523,2331751,6781,9472109,137,37,2917,151,71,53,1949,294781,8857399,2399,233,18679,73,15073,9181,293,83,239,337,277,41,53,3037,20686279,9419,5639,1019,1229,79,10079,41,73,8291,21243527,37,563,141257,149,101,43,2633,113,1447,251,181123,1583,499,421,61,54167,15761,53,239137,811,953,41,4723,2797,276763,1117,67,263,59,103,4759]),
  (90,2069461000669981,345,347,[229,2749,1568173,1033,23011,9871,4220297,47,79,67,127,149,1091,61,43,53,73,7817,151,37,8369,2069,13831459,109,32503,1447,359,41,53,1951,89,79,211,223,59,47,73,2441,940183,787,173,367,227,131,191,61871,11953,499,49211,61,2521,83,15350551,607,1639811,2857,8609,97,181,71,65213,2797,37,14449,2839049,41,4861,103,461,797,67,877,383,15749,83,541,4603723,203659,79,73,40039,8689169,1594597,24167147,72679,1323533,59,109,271,673,593,47,59183,37,135634739,193,103,129127,22189,4127,18493,41,61,43,137,38351,317,3853,67,5647,181,4288937,139,2402837,97,1229,37,7671101,544727,467,22031,18692689,6977,179,71,83,53,32869,2851,263,491,67,12821,32009,859,47])
]
private def gaps_9 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (91,1744027311944761,348,351,[107,68531,1723,439,433,4951,59,19698127,66373,401,991,709,113,311,47,137,16688899,17669,3907,41,189253,43,681061,7549,27399433,23531,37,450451,76052227,61,2383,26959,4462877,139,73,37,8994569,67,389773,125731,2338631,26053,6221,431,347,44383,457,43,260329,131,34913,103,191,907267,163,41,209213,15671,43,3011,199,5927,227,167,2213,53,34781,17321,2001199,173,375647,37,10961033,1259,25801,491,89,139,31477,5939,53,83,41,103,211,277,3889,1697,307,6553,35603,71,971,37,2111,41,1753,437287,107,50129,18913,6203,151,73,71389,1591391,109,331,1439,486139,6102953,683,317,12157,647,47,59,757,113,193,41,613,173,233,643,919,92387,43,4447,37,9403,2621,41,83,6553297,5825041,421,433,1741]),
  (92,4020057623095403,355,358,[337,53,613,2677,11075297,3271,1423,197,71,232987,211,18273791,9907,16544959,1289,7949,4261,41,53,107,257,281,15121,2503,12347,139,1137527,0,84229,37,83,2813453,1097,6763,79,59,7753,47,5365741,311,37,4139,2554477,12329,293,461,107843,443,647,4637,71,587,73,47,383,839,21773,109,2819,0,44123,113,43,9291389,521,2916161,3791377,41,1201,313,349,139,932473,1049,71,3907,26339,37,4999,61,254850223,3461,2441,15649,89,107,160441,13633,1063,49263913,22119443,8737,109,67,58169873,101,137,485171,113,61,37,46957,179,2437,277,157,7226833,41,283,79,6361,89,127,433,78427,149,16879,53,43,363757,107,71,22303,73,379,42689,7907,1741,47,68639,59,131,7489,41,2549,97,449,8677,103,3580691,153739,1307,18461,8609,47]),
  (93,3877048405466683,360,362,[1753,67477,1499243,53,405679,73,8999,485137,51637,937,1249,107,601,41,229,99761,18457,0,101,53,1063,209977,59,5591,89,149,181,5633807,2713817,131,521,1239533,1163,19181,347,443,15101,44371,12113,37,41,71,83,178261,25626137,3537103,409,43,101476447,106453,79,47,101,193,41,1747,739,2691443,61,983,25449251,43,12184589,71,487,47,83,179,53,53527,73,157,103,61,557,23884961,41,233,2034343,107,279593,67,811,113,1823,577,4723,3491,41,5399,1103,227,33479533,7481,1009531,79,317,10321,31121,2215013,691,370493,113909,71,121309,37,2362909,151,131,0,8244329,547,673,127,23203,73,53,109,5953,1451,839,257,50292383,23063,331,103889,379,277,74929,97,102859,59,139,254623,389,89,47,967,6972863,193678139,2633,239]),
  (94,9438544090485889,365,368,[50929,71,103,52021,3943,89,52181,359,293,10139,61,79,53,67,853,43,97,191,1532449,491,2099,2577661,41,439,173,37,113,53,127,445091,89,24183413,73,79,2887,349,6430847,109,11321,388231,17788061,5651,9461,331,71,47,487,443,0,1670717,8087,1327,1801,13411,104987,311,15647,27631,1123,5113,37,373,367,149899,18100763,61,43,3643,1217,17533741,81017,199,313,41,67,593,3947,83,34069339,14767,33110879,251,21617,1613,59,283,66234547,582949,227,181,43,9067,57347,27179,5881,103,2058541,563,41,2801891,6159007,73,0,59,347,37,97,79,12245951,53,137,41,13103,68261,89,85009,103471,769,7001,0,2999,0,449,29251,881,29243,37,83,709,2731,337,43,9721589,199,701,761,2347,229,6294979,37,59,0]),
  (95,5000793739812263,371,375,[32303,41903,60901,9127,127931,98081,1657,167,173,79,574477,5349437,223,359,67,2737607,37,3217,487,0,43,2929813,293,10037,449,149,179,37,47563,3203,3709,47,397,1423931,2141,1405513,1481,193,389,191,163,89,2885431,97,47,103,12907,0,43,941,109,53,5647,1429,2287,347609,79,135131,3457,924709,173,43,61,281327,61609,1783,227,2828951,3583,1627,1049,41,0,877,157,47,182141,215063,1215769,116427161,79,503,71,5657,229,701,43,37619,151,47,73,1987123,1283,1857707,12941,2341,37,23771747,181,0,13417,542123,59,8543,1123,263,4673,853,101,41,0,1126201,10007,6007,293,617,16328057,233197499,109,47,61,10853,467,211,883,14090443,635821,283121,4911197,2027,79,37,93578657,5851,53,41,83522303,53129,48947,131,101,1663,139,163,383]),
  (96,5146835719824811,377,380,[967,839,41,347,9463,103,197,47,86269,103291,181,1301,2791,101,277,4007,0,97,37,67,3271,59,6703,5237,17167,79,127,151,7988579,15182603,53,1230181,641,73,59599069,7541921,293,9187,3449,59,37,1373,43,4001,61,14207,109,47,163,509,773,37,607,6514817,173,223,317,197479,497771,1213,11744273,83,41,61,367,42667,241,8963,68279,15919,331,1014989,9684707,211,101,1527371,239,109,43,2677,5009,102043,17599,107,1307,157,271,3558223,89,193,113,2129,140411,167,43,2861,79,2875871,277,149,61,1459,4055833,47,97,51287,0,53411,713281,53,1049,41,701,89,139,151,124493,43,79,3343,73,2593,4289,263,23455759,179,419,13109,233,7640749,2382701,7577,191,995623,1481,2179,83,281,1249,2459,127,20186461,829,499]),
  (97,10048813989052669,383,386,[409,89285219,90313,139,43,73,41,7027,53,71,540823,78809,67,0,109,115404193,6053,143567,37,41,199033,192620809,61,53,1867,47,2879,2379521,317,33161,10733,103,397,1721,29873,52363,79,8572903,107,124561,47,797,229,83,43,223,199,131,73,37,331,71,10177,7571441,149,887,53,14303,23539,1142599,59,1559,17497,191,101,479,1129,433,1444523,113,829,547,37,173,219451,233,4561,457,9091,157,41,43,42315191,10631,37,174659,367,577,179,131,11879341,2801,383,277,22961,101,61,383693,271,84143,777251,2027,113,167,37,563,105676411,9851,47,431,109,223,8297,181,71,1439,257,301267,241,521,32713,1499,10667,2203,787,757,29803,263,79,41,107,1359727,997,43,127,1277,97,71,269,37,368279,4679,83,1033,149]),
  (98,19403684901755939,389,391,[41,849253,47,397073,26951,1033,7433,43,1213,73,199,169691,113,853,37,349,59,719,967,24373,769,151,227,337,751,225347,2153,601,277,25609,47,212909,107,71,6337,41,109,97,1831,1777,1556369,79,1069583,283,68983891,37,29256103,797,61,263,88747,53,131449,709,139,7159,67,257,1249,163,4297,523,72758219,89,1693,2293,59,137,353,41,43,288733,1801,73,3343,17387,271729,131,1723,83,9013,487,331547,43,47,173249,317,313,79,157,7016921,211,0,331,23609,971,23813,3389,139,109,37,10513,25453,12541,2729,127,0,41,11834477,184156501,163,98729,1021,347,113,79,71,2687,62753,5651,41,2833763,59,1783,1481,43,346649,149,107,47,181,281,283,139210681,1229,53,1087,35315461,677,73,16161953,193,1049,463])
]
private def gaps_10 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (99,2764496039544377,394,399,[12641,53,67,2357,2798933,1171,0,3769,163,331,43,2791,16237489,241,765131,9851,41,24977,223,1973,2801,37,1747,43,1847,307,103,3499,246473,283,101,8387,59,1301,116661553,97,4349,84481,80309,1381,10591297,1266079,41,3539,263,811,1013,156511,5260337,659,593,149,1297,3607,151,79,73,103,6449,227,137341,43,67,4129,233,0,107,71,2671,135190763,0,89,83267,2677,1230367,78893,37,7455499,41,1295611,53,131,1913,653,18859,59,43,1811,83,134752493,19441,769,41,11856659,389,509,4651,22651,523,569,151,73,75731,67,349,28513,563,503,26209319,257,439,51413,443,5669,31521229,2767,24517,293,41,1593299,211,7189669,59,5890459,37,97,61,5701,89,43,3313,53,27286213,1009,6529,34253,3077839,1523429,59,157,1091,47,61,16605803,599,37,53,727,359]),
  (100,22439962446379651,402,406,[461,409,389,71,12039277,41,263,293,67,61,47,9839,46061,43,211,14153,151,46807,20303147,79,97,1283,73,1509749,71,2907287,1693,9007,0,103,331,101,197,7229,8461,1373,30605849,37,69257,173,0,379,79,149,127,41,89,307243,83,14323,59,67,199,647,107,43,3461,41,191,6373,1949,1733,13716517,284139899,103,761,1021,5109037,14107,5779661,919,2063,67,1597,37,83,1871,53,77137,1453,97,48989,92941,1049,66037,44789839,127,59,221471,659,17239,433,457,53,173,2887,197,419,37,1487,1997,47,12757,59,61,613,37,227,1181,113,109,73,2953,1823,23887217,0,241,47639,22531,313,107,0,41,389,3989,61,26693,307,101,4093,89,37,16421,1103,41,167,149,46339919,23761,8196557,65003,53,271,47,461,109,4273,3917,43,349,1493,83,1223,46451,9923]),
  (101,21743496643443551,410,415,[31957267,109,3457,540961,197,37,2749,587,421,14461,130183,75193,97,6101,61,0,33321359,227,3402277,131,5669,101,643,691,157,47,3824663,269,41,26317,43,1531,1163,1129,467,10859,122557,191,173,79,317,30119,43,0,257,274853,71,59,61,5347,126517,41,47,641,3535663,1229,2551,33769,107,37,921563,61991,41,67391,47,61,293,71,43,37,157,229,13001,73,1901,195907,571,4801,19309,4019,3761,7499,127,2591,19259,137,79,422377,13043,14087,107,577,113,22486187,1139503,47,577067,131,67,280199,58393,53,59,199,811,37,673,167,103,431,12362071,47,71,1010791,314597,283,400579,1117,149,56681,0,59,12165011,0,281,43,541,37,113,97,359,23401519,179,3257,151,163,374993,3853,131,28051,47769979,835033,2239,229,509,4759,443,11093,331,193,233,6481,1249]),
  (102,24873160697653789,416,419,[40759,131,41,7351,34283,36708167,839,9231791,151,2413777,163,4412041,103177,31547,1499,103,359,421,271,53,43,2633447,443,599,971,59,1213,3022309,41,511787,13482137,37,67,197,43,82223,53,61,223,1723,41,1483,3105269,439,31769887,349,389,25301,71,89,313,0,846842501,151,104851,227,419,107,1283,73,1511,433,2969,37,47,91463,5743,6521,83,101,1279,149,2760913,43,37,113,373,41,0,277,251,331,233,53,257,1453,1153,2437,2971,24989,71,61,83,47,5153,1760117,37,6173,811,43,139,1759,12263,42443,661,1301,47,977,17929,2087,43,11279,32803,31387,991,2707,5699627,3911,2879,268003,392963,107,47811487,10590131,359,33347,445633,1216147,673,61,53,10787951,59,587,15963551,479,47,211,26293,41,34841,79,311,3210661,83,487,313,3919,1699,61,5507,67,233]),
  (103,21028354658071549,421,423,[131,16144991,277,11545727,61,89,4889,613,157,12113,233,397,3539,53,41,503,97,353,17167,1429,359,37,79,107,61,80209,44059,1621,223,313,373,43,3637,1399,389,587,67,433,158959,257,348827,41,71,127,37,47,709,59,2500709,31350749,541,113,44543,41,619,6991,37,107,52365461,43,86677,461,47,281,101,71,53,59,17027,73,3533,1291,3967,467,189781831,1301,617,2477071,37,179,480059,571867,2237,818249,3581,601,691,16979,1747,3617,47,41,103,101,0,6299,1550520863,79,43,67,661187,83,59,607,47,12799,18461,1142777,71,1421249,271,139,43,38447,37,109,7589,41531023,5167,7151,3618509,827,1423759,2609,37,3865361,313,977,2293219,443,3371,111349621,3823,47,191,449,4513,43,67,40063,347,1721,6977,3004123,79,89,991,20857,351667,2371,193,141223,83,139,337,41,157,103,59,9391,1005481,37]),
  (104,46246848392875127,426,427,[1891243,181,109,3257,13111289,107,21739,37,439,1608743,103,349,3011,131,1777043,251,4835891,7283,1471,67,149,0,281,28661,47,492457223,39020843,383,41,43,61,37,8867,8269,109,19256651,73,1361,17929,41,215531,43,1289,643,360649,311,443,0,2083,307,229,239999,157,10937,168943,16036591,3919,293,73,669433,1733,1069,134989,197,1279181,1662547,3329,2957,101,71,47,1823,83,241,496669,59,97177,1453,44809,36791,139,43,67,151,47,89,2631527,10659919,61,239,863,727,34519,53,1279,1604131,433,2003,277,5437,127,9421,191,11839,173,137,683,43,921517,877,37,53,0,47,21587,29059,41,10091,349,761389,139,337,223,367,317,151,59,613,521,113,7331,37,71,283,109,10139,2731357,6473,487,61,67,227,37,4817,241,233,491,4441,665557,4643,953,41,11804167,47,52489,8659921]),
  (105,13893290219203981,430,433,[39541,113,79,37,596279,71,311,43,47,26249,1123961,16237301,37,313,97,373,139,101,14947,41,2447,263,61,146347,971,173,53,167,163,293,6959,59,2039,43,109,21481177,47,2917,362561,0,53,2357,97,20089,4871,59,1171,16903,10781,277,103,1867,15880939,463,829,1931,3049,727,295949,389,211,431,4661959,15149,677,228523,73,41,4261,37,112249,4903,43,199,40823,3833,460637,173,414833,47,37,13446611,103,131,43,1289,3583,8885689,67,39209,12973,3169,127,1019,251,68521,2087,14821,1409,661,619,59,8663,491,563,397,107,29881,83,739,157,17027,71,17237039,24169,631,257,3719,79,283,149,193,239,197,43,6053933,24859,211,67,41,349,930991,1051,71,73,37,53,0,839,41,139,79,233,1699,809,37,67,288798977,43,0,0,59]),
  (106,15114558265244791,437,440,[101,2593,229,2688701,97,191,47,37,193,152599,186601,683,1873,103,73,43158919,509,41,1645099,163,47,181,5449,165701,409,137,53804111,601,81463,37,2207,61667,61,307,139,1709,1099057,241,16063,227,2215111,16829,41,103,373,199,83,3692407,23819,1160111,283,619,53,59,677,8222243,151,197,757,23279,8513,23063,37,109,9587,189977,419,137,1213,3823,857,113,331,3079,2158061,394931,4657,61441,1933,67,41,89,173,5591,9309661,877,6689,61,503,5480591,167,4583,2769551,41,3401689,364747,214787,1117,37,94273,411503,271,633613,3045503,104971,53,113,43,107,63521,4712237,367,2393707,631,991621,11275219,127,154439,1069,2539,120834947,2140273,239,401,79,1021,61,71,73,1009,59,0,467,0,2089,919,184157,47,353,3137,107,29833411,67,37,7141033,821,218117,79,73,4229,47,45389,137,53,359,178907,6199,41,10337,37381489,311,487,67])
]
private def gaps_11 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (107,83122134991935569,442,445,[0,9461,82423541,14891,101,1033,73,59743,43,311,421,199,135799,6247,131,24097,347609,733,14033,5021,463,181,277549,509,283,173,67,71,109,233,37,251,113,8353,3011,157,0,89,9791,6529,59,151,1523,1367,4933,41,191,877,8163497,127,281,271,71,43,7873,269,37,3533,83,528191,59,1129,4485839,41953427,139,109,51431,89,5669,79,379,0,41,1206743,13649,0,19088717,863,53,73,1621,8693,61,1871,1487,149,245747,37039,2953,0,4357,823663,137,53,5271667,761,0,4591,47,727,743,37,313,61,48781,113,191,653,23599,8867,41,8147509,99439,413093,4481537,59,283,7963,79,97,431,593,41,2287421,661,37,107,6578177,62143,47,1201,34439,101,241,173,269,113,15139,1259,79,53,9403,12263,17449,1327,673,167,139,237857,223,0,0,43877657,3613331,6506221,107,37,43,2851,11981,71,0,0,457,109]),
  (108,50393998281635599,453,456,[193,113,109,82763,977,43,47,11633,89,0,41147279,37,53,137,2711,15057143,251,0,43,293,599,1101169,641,574529,1386211,0,5249183,587,83,1009,61,2341,41,113,67,617,103,3821,59,1104379,475859,29153,10427,607,43,198571,79,47,173,61,97,787,9103,83,14177,43,550864969,53,1201,89,131,241,47,15665953,3469,37,367,109,79,331,191,41,34231,9979537,14974699,1193,45053,72859,631,937,1433,15658103,2111,3061,16519,6353,2423,30119,14881063,431,229,2957,53,157,9068993,41,4441,2095601,28921,167,1279,467,313,353,47,61,4093,11071,6673,41,18199,221831,37,71,1241341,18617,8719,127,2153,1231,9001,439903,197,181,3853,1523,59077,137713,4229,83,223,179,82373,41,37,38088887,102054517,647,29135657,359,97,1153,61,1213,1187,419,263,1777,277,1451,5927,10487,8429,149,3803,3727,1051,67,463,61,409]),
  (109,68402499016330903,458,462,[151,61,41,7588829,45516083,223,73,887,947,37,53,719,17692783,11261221,383,199931197,12473,421,3109,433571,154933,2267,0,0,53,607,967,41,587,0,59,15887,20029,18047,2791,499,347,1493,43,10477,1187,2621,107,79,37,137,151,59,320431,73,4400897,194891,644753,13756079,2786423,0,61,53,197,948767,47,229,20611,1741,761381,70067,1327,433,146563,521,241,157,149,173,47,13379789,61,37,41,97,409,1663,2441,11031551,661,5310037,28597,4986139,21211,83,71,101,113,461,139871,207433,3023,199,131,551927,467,10487,3067,677,43933,53,26573,317,75979,10987,211,6122309,1307,11094403,61,79,109,757,47,10667,49223,193,37,53,269,15551,13695641,2593,96331,1891249,709,0,8377,18023683,49549,971,204641,139,151,67,107,41,271,3343,419,37,6011,479,47,103,431,5531,2577031,80063959,78571,1069,1451,59,37,923227,0,1175371,569,0,0,113]),
  (110,21475286713974413,467,470,[1217,8209,131,97,191,283,9127,67,136879,43,14557,9783451,133271,37,47,1777,126317,181,151,281,3299,43,5807,757,10224437,53,211,773,71,647,673,26171,509,79,20811463,83,137,150169,457,3631,8537,1956859,37,67,1487,123457,74453,77591,3798317,71,101,163,41,23557,37,727,113,15307,43,48757,59,1759,2038639,461,67,1528463,377129,238709,601,0,4133,7307,3847,1787,307,617,41,768643,541,1445407,1037593,47,12517,491,83,2131,309823,7879,37,41,67933,0,1954679,127,193,88919,143971,2699,59,37847,0,163,59929,1063,61,89,1307,67,233,257,197,2143,22248013,28458307,2189339,5849,1889,59,71,1129,191,107,4817,37,919,43,47,39679,1051,523,181,79,127,223,251,7320637,1549,1370573,433,43,911,47,15173437,1797337,210359,2494753,1998109,37,62233,97,59,157,41,1264049,5471,75623063,383,37,577,1747,113,9209,137,89833,41]),
  (111,98478363965750941,473,476,[0,79,47,691,157,181,109,109937,701,419,43,1103,863,107,38047,26274361,1039,9619,3691,889001,265100683,7503553,37,1427,503,48557317,43,7459,6787637,283,61,37,0,1493,307,619,4289,65843,224113,859,97,163,68501,151,103,5167,1907,1823281,107,197,421,2389,127,19379,5521,9860819,131,7855403,41,12203,2083,1117,193,131969,43,53,4373531,37,431,97,9577979,71,17327,971,439,2411107,0,103,239,0,291043,5647,53,41,50773,6173,389,593,383,1973,151,43,137,0,5857,41,367,251,1259,0,3613,157,4013,89,67,1571,43,11383,51973,563,890147,4138307,2689,9021511,127747,53,227,101,271,140527,1049,277,41,199,523,23288563,6829687,73,97,5419,53,2671,20219,30137,2043599,37,149,103,87649,883,0,643,10867,43,61,26597,107,8387,281,4309049,79943,30713,337,264697,1069,449,1549,89,37,113921,47,61,32941,53,401,541,0,5103121,842161,0,569,43]),
  (112,19182559946240569,483,486,[20533,3798407,239,1123,433,32465887,155707,274423,5119,1699,2833,6793,61,37,73,109,18397,167,1543,113,509027,41,3215369,47,7879,1291,43,449,59,2917,79,14767,293,263,71,22877,73,313,307,3083,191,1103,383,11073277,219491,59,41,37,10133,599,301831,877,103,34667,79,317,53,97,2286377,347,7523,151,181,4391,73943,173,265831,2273,43,47,67,61,3457991,82457,53,107,89,6323,239,3947,4099,43,47,677,467,59,797,0,971,45247,67,113,827,929,3537713,18919189,331,41,617,409,31153,9857,79,311,15161,1013,61,193,1259,101,47,1193,11083,13038703,70139,673,109,37,35464103,8779,43,1791709,179,199,127,61,1951,0,37,14447,907493,1973,659,313,41,2837,523,2567347,59,701,1627,137,43961,521,14096123,46141,43,687499,369331,131,1019,37,227,47,53,59,5501,191,43,1459,41,61,2039,71,3121,1637,47,83]),
  (113,128626712407417247,487,490,[131,1733,71,2392751,713399,317,1913,188359,3118253,277,37,18403927,41,113,373,8377,227,61,992777,769,607,283,151,0,127,223,1153,83,503803,68709779,21163,73,3539,131071,241,41,2027,274301,701,367,0,71,149,59,113,1129,773117,53,7568053,47,107,83,37,4523,7607,27673,10433,281,359,79,0,59,139,71,557,137,229,43,233,61,251,67,41621,11399,2447,37,97,541,806719,173,199,5101,197,2231329,227,50581,41,293,349,44071,457,2531,53087,179,347,599,89,8779,53,1201,7219,59,37164583,265567,83,283,47,43,8747,11113,10477,24439,2371,0,11243,1031,155083,107,0,617,4423,283949,823,5779,41,50123,373,2539,83,5923913,4799,71,110069,3079,43,2753,47,36353,446731,92921,197,6469,20411,1149593,813863,53,4201,179,263,251,89,47,67,103,131,37,0,223,1873,41,4793,0,397,157,73,97]),
  (114,79017505670475503,493,496,[37,151,79,503,191,6722239,0,857,139,337,1229,30853,43,787,61,15329,27277,2131,991,1259,109,827,929,4685713,229,83,277,67,2897,6983,37,11411,179,1094791,751,347,455317,677,0,97,263,1226611,32788361,93913,547,1535603,89,139,113,197,103,27487,37,15383,251,293,215893,5659,107,1693,2194939,101,43,41,59,0,14401,61,163,389,79,23609,499,839,106621,1231,409,709,173,0,691,103,65539,16223,7541,2591,49681,37,41,601,239,151,107,229,3863,769,71,0,131,53,12212939,89,41,43,863,1697,1949,61,88069,1627,359,197,0,955777,1531,4967,9811,1595381,859,47,71,64007,36833,76041961,137,494873,41,2804917,4363,1583,7519009,157,47,167,457,139,42115637,59,2789,25083941,131,223,0,43,278191,103,293,487,53,14623319,293831,0,105883,17637031,36551,37,401,18617,1381,569,47,61,241,239,41,588293,37,127,43])
]
private def gaps_12 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (115,293464161465135373,498,501,[67,151,0,103,0,7517,0,773,2179,0,37,101,337,4217,159541,167,14369,4583,196429,2557,43,67,37,41,541,2305777,21559,83,439,193,241,227,109,197,1223,59,5393,25282399,306121,1019,6101,13903,28349,14081,0,173,165653,8287,139663,0,521,151903,394481,14939,257,1847,41,67,1549,106436023,127,97,47,405239,701,283,89,7559,59,41,43,5737,2825981,1873,991,8447,318833,349,277,0,659,271,937751,73363,75167,401,335719,37,10247,22651,181,233,33922639,51287,103,47,317,719,0,0,269,1439,71,0,61,241,18041,15671,131,0,41,3607,43,163,35227,883,107309,433,294210187,379,6883,1171,251,37,107,547,103,53,821,16717633,1181,487,109,41,257,2977861,137,43,4778567,9467,307,0,61,191,5147,71,37,2971,149,743,134087,43,89,9221,1174727,34157,283,1595357,34763,113,53,709,7103,163,0,157,71,223,80021,311,79,1109,41,25189]),
  (116,58904398834827743,503,505,[107,89,165523,503,31223,379,251,234089,83,73,1815599,37,2491001,10265923,8737,71,156683,563,41,113,0,131,37,2113,409,30319,1884221,7283,5673959,61,601,508499,22679,347,44017,49433,157,59,619,2176883,4056623,3797,4951,53,8329,593,725663,7103,306739,3408679,281,9726137,0,1091,881,37,349,1601,127148201,116191,43,0,5113,61,9161,4517,271,227,461,787,3613,67511,97,523,1259,73,43,479,79,47,31907,89,83,67,88379,3373,11987,113,59,1051,311,259019,41,53681,331,11684311,181,179,617,373,0,857,1439,132743467,288053,41,4127,6571,0,2111,200297,37,163,0,173,241,23053,2729,971309,379,733,7853,4079,61,47,37,67,3491,59,547,683503,314707,97,28771,83,66337,12953,140053,127,137,199,10463,1433,337,2200307,16747,421,11731,87251,271,47,2803,167,181,2736637,0,302507,307,170447,1753,4547,10093,73,349,1487,71,2041783,41,0,101,643,877,104491,2354797]),
  (117,125160515463958367,509,513,[4483093,47,3833,83,59,61,1147229,20123,1471,73,821,193,428173,89,313,58211,47,43,3911,80447,1319,37,421,127,101,79,1223,38903,3073799,199,37699,6493913,263,3413,36341,727,131,67,1531,113,281,10501,211,43,2667263,6029,29663,9919379,107,71,81283,169777,1693,1171,2417,37,43,587,59,47,49033,167,241,9137,84347,401,37,2143,557,21929,6163,523,79,113,97,53,1033,7937,3347,201947,599,107,239,4959719,293,0,103,1091,53,359,541,181,71,291041,89,59,357241,2293,61,32789,1000721,4493,119047,2621,47,9649,593,3559,6966341,13245391,11831,313,4507,1289,59,26041,71,109,189061,991,95783,795737,43,53,3331,147799,476479,0,5711,57947,35317,37811,41,3193903,1973,37,157,1613,0,2657,11933,260441,73,48989,79,677,2629973,47,181,5333,2797,22039,103,983,857,61,891551,41,71,733,72883,607,277,311,97,227,167,4173973,13121,598099,41,149,13784257,53,293,89,113,54139]),
  (118,181042197317796421,515,516,[41,27211,103,823,109,89633,61,141061,38351,647,463,27967,139,107,73643,41,659,953,181,37,1019,47,708583,54513191,124867931,79,43,227,41897,101,3626971,37,191,151,1069,47,809,197,383,491,16187,73897,61,0,11621,59,137,540101,67,73,42569,1801,37,97,139,1063,349,5087,631,101,157,113,2083,6373,61,829,9665837,4919,179,211,367,751,73,0,73529,47,43,991,53,59,457,34693,97,71,479,4528243,41,3521299,67,5381,13037,439,29173,113,1453,103,149,6997,2351,133439,13457,109,43,47,3061,6055843,107,67,229,277,48413,503,443,3301,353,73,3911099,307,827,389,9851,257,7963,1076671,131,155599,4759,53,547,1437133,929,37,89,46687,0,0,163,73,1049,97,1707577,12379,53,233,79,135211,1217,0,47,2347,71,41,59,173,37,1009,197,43,220511,1051,241,293,0,113,41,131,17203,3517,79,151,7177,9791,110083,107,102607,61861,53,347,2357879,487,13904173]),
  (119,83673835565278157,518,522,[373,0,2939,14717,47,53,37,48341,2207,131,16843,12409,79,18061,1801,139,1439,73,37,61,7517,281,101,1381,43,29587,10627,233,0,6197239,21193,39229,283,47,0,431621,103,11807,61,41,3547,59,83,173,223,197,16547,6299,43711,20963,34781,439,37,163,241,577,1689553,8821,59,9811,347,97,41,43,0,5178629,89,35407,113,3769387,1429,349,353,41263,1327,41,43,11617,23369,7877,907,137,95441,79,419,37,389,2087671,14235821,64453,83,7916593,61,97886717,0,127,179,673,103,60727,73651,41,0,991,181,23689,197,2027,37,3767,22697,223,59,0,14029,277,151,2663,653,5342749,443,739,137,2435621,282311,73,131,103,17891299,0,467,239,47,167,7103,263,41,6067,487,37,290317,43,7253,3023,101,89,59,149,617,97,4877,191,56857,773,43,79,70783,146712121,367,1321,67,5975969,109,3779,1171,8674927,59,53,37657,83,135211,107,71,160681,257,37,349,4831,90469,8395243,293]),
  (120,399081457010391689,524,530,[43,37,97,1607,601,2969,127,104801,241,79,45077,491,89,67,0,0,287579,49169,653,0,0,40163,727,181,163,367,61,43,478351,28921,2273,751,2525417,1973,113,41,37,628921,1087,53,1489,31769,34019,461,189640637,193,2417,1153,2243,131,47,619,53,229,139,97283,37,2647,61,59,593,40975937,113,3917,233,107,37,1753,839,73,3853,41,4297,49031,68399,257,16567,2767,10151051,32957,2534551,41,48889,439,269,659,211,131,123395053,47,9689,409,5623,238423,748541,3163,71,53,37,179,193,43,1031,281,5743,4719917,2683,4597,35634031,331,1723,101,20774213,6143,432690149,61,1313218121,27691,41,2340607,157,6691,37,827311,857,1409407,16661,140053,310439,103,181,0,59,53,67,113,47,0,13219,0,3203,13711,941,5857309,991,89,610579,677,53,44351,19949,211,3797,67,353,191,1297,71119,47543,2547029,3218093,137,83,107,226669,401,661,1223,3461167,1097,22556063,61,173,109,149,40237,587,277,0,97,47,2039,73]),
  (121,467250693994588501,531,532,[389,631,37,30539,34231,17939,241,67,113,109,61,12377,273269,149,37,4591,269,23143,101,0,47,107,103889,181,87421,0,1733,339539,53,131,24533,13697,487,47,7230131,233,1187,4073,56767,43,6151,12517,1521293,53,443,80801353,79,379,0,277097,41,1297,2970689,8933,97,159589,659,229,137,281,4481,947,163,1355311,181751,71,43853,179,3089,36109,308141,8447,59,10091,22541,73,18311,1142017,2447,227,61169,44641,37,1493,1583,3093527,6689,53630783,1523,223,67,1597,317,79,4254949,37106371,479,151,4127,41,409,239,37,443759,60017,17581,127,1472893,131,71,109,21977,3457,113,59443,1063,21149,2417,0,79,47,124777,3169,1381,61,457,15067187,59,197,193,997,283,120671,35488757,71,43,661,191,397,37,0,2825939,53,73,18919,139,1009,97,108037,281,1825183,167,1601,160603,739,67,89,8291,51064417,43,0,24292819,277,59,47,163,41,378089,1709,353,103,1097,43,37,1549,53,71,41,577,61,2610901,433,12143,37]),
  (122,80873624627234849,535,538,[199,73,701,419,6733,809,5954633,251353,5784749,181,5441,47,14669,39371,761,32869,499,67,223,2237,571,1053757,157,41,73,241,103,0,109,1889,59,211,6701,107,4861,647,0,61,227,173,47,17383,2459,71,0,2207,113,37,9857,3583,844601,83,43,877601,101,47,10883,1013,103,373,48271,89,7727,631,283027,9431,43,244177,3539,37,1499,151,149,457,5632859,2543,112921,127,79,16292347,95891,37,311,739,167,59,257,6907,1818221,1493,0,43,409,182131,251,97,443,449,41,67,201947,122597,37,853,2185021,139,175327,53,39868013,3373,1151,3671,95479,6301,359,12757,127,8839,151,163,18059,2719,4903,3023,53,641,0,47,79,6203,38053,307,1780021,14869,43,38861,16655357,1538213,167,4723,588167,15540997,421,47,4096349,6961,43,173,9473,41,3613,113,1319,61,71,130447,27061,33934139,521,73,11827,2609,67,5021,131,313,1008437,1004363,163,89,1180159,563,56099,71,473971,181,29027,811,1426583,58699,0,126907367,37,193,1909241,883])
]
private def gaps_13 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (123,892327717188081079,542,547,[73,317,21713,67,79,401,35527,613,209371,1044509,197,4271,251,32401,90019,109,1867,101,8867,721117,14882717,63421,1279,67,46439,1929827,59,457,293,199,96667,31333639,43,37,808553,947,47,2069,89,359,307,1181,6011,4481,83,449,3351113,73331,0,131,137,8219,53,103,1451,0,57131,1423,751,42023,61129,89,47,759691,127,84827,37,73,1871,71,829,1549,167,3209,1019,58153,37,1301,461,59,4483,6007,635413,1403491,6548323,33721,2149933,443,92669,61,16889,211,113,0,0,15289,43,317,283,107,827,1085113,53,503,3533,17599,454847,47,157,22147,27211,43,41,37,1171,151631,2213,549707,15536617,83,6217,0,35521,1999,1783,4210103,482957,67,233,113,131,1522733,229,307,59,53,41,0,379,280061,4027,769,127,1129,83,619,4124347,2917,79,41,53,1361,1823,6792827113,6132319,71,176921,22469,2131531,24229,97,1217,13100071,61,251,13309,101693,131,37,0,1063,79589,41,1019729,43,0,6083053,1433251,449,109,53,433,263]),
  (124,1059422001388912327,550,556,[15206057,641,107,3688637,67,1031,37,293,379,317,1213,5779,59,79,2791,41,86297,827,4073,479,953,97,14738369,7937,619,659,349,0,1175591513,43,161233,1033,769,11447,607,103,61442159,0,89,25657,71,0,7127,397,0,67,641203,131,167911,61,2935453,97,18820063,4871,53,4892579,1907,14887,5867,523,47,79,89,12799,0,67,41,3643147,2521,347,31379,563,3373,193,30467,37,7741,11821,467,1061,11199841,15401311,2797,30539,3463,71,9806171,744823,2963,797,419,78977,41,229,43,51577,157,0,39623,367,1987,1319,101,53,47,41,61,73,3727693,67,43,21017,8539,1151,163,153271,2955097,359,191,19861,250741,47,887,109,59,0,96149629,66301,0,691,103,41,37,206783,113,53,0,337,52733,59393,51031,1854659,491,223,41,37,485171,157,12637,309779,331,503,71,73,5813,109,463,383,409,59,79,389,163,83,1013,37,397,479,41,113,131,67,16319,61925893,43,269,59,37,134087,1019,61,10330391,1284007,3957829,0,167,233,6301,643,0,67]),
  (125,733214931813155339,560,561,[439,163,109,59,101,193,229,2651729,397,0,1471,137,41,67,73,89,53,37,306643,1133971,227,5233,787,15287,13771837,41,0,181,257,463,37,131,53,67,1863559,4691,170546809,211,128657,5851,2693,47,2927,127,103,521,6395237,346133,701,125201,167,197,37,292081,0,11657,1427,59,594037,811,4038487,41,683,53,0,47947,563,97,0,1121509,5743,3011,139,73681,12487,103,382519,107,2762297,53,6151,3272491,28307,383,947,157,2423,35969,359,757,0,67,83,3967,89,97,2803,2687,41,0,109,43,149,61,15427,307,113,331,269,131,199,391801,79,191,43,37,271,293,127,433,41,73,25801,47,101,37,397,661,347,1193,22980193,2549,67,109,857,103,326563,0,7253,2531,1553,4507,337,1777,73,617,1879,238363,131,59093,151,367,491,4102409,43,5563,1361,0,743,127,653,37,59,71,0,3541,463,1187,197,83,1636669,199,599,29663,19853,479,65101,53,137,0,0,11171,1993,623683,11637289,0,4818521,0,8627]),
  (126,542411771944351871,564,567,[43,3121,312517,947,139,2027,2281,83,53,2560339,2641277,41,137573,6361,59,73,89,55009,167,71,4391,523,41,1025047,47,8573,1931,1637,61,113,70321,1907,11489,79,43,0,53,101,3904897,2551,229,87049,47057,1062293,7001,1621,233,234977,219523,631,1123,401,11848027,251,374347,231739883,46187,733,68801851,859,479,113,71,2381,47,197,503,37,22631849,89,179,97,4289,2099,239,43,641,3788413,19709,40063,521,170213,83,47,107,184957,61,41,53,373,661,257,1381,103,49831,3821,5347777,1151,2357,1409,3659,84668431,6676123,101,53,122476037,86861,659,34874431,643,1789,79,383393,199,67,601,43,541,1259,1928539,167,0,3498947,1451,36274187,193,44569111,293,7759,211,25229,709,101,97,191,313,149,41,1318073,0,18290513,109,59,245591,317,467641,239,2843,71,127,89,2482093,85691,103,137,5167,83,4201,271,41,569,97,33863,14243,14759,84391,47,463,1171,12907,1297,37,725749,41,67,839,997,59,241,2399,66943,83,144961,241249,103,1307,197,1487]),
  (127,882943713911424097,572,577,[71,173,1301,53,577,227,109,43,15271,113,383,199,283,37,397,4597,14741,1831,36083,1427,757,0,1013,0,37,12011,49627,3271,59,47,107,449,242533,89,127,419,29723,266241601,101,672341,2617,67,151,73,61,541,58271,1277,1063,6089,8179,488459,53,271,3919,173,0,939119,41,11617,179,89,37,154157,789097,911,1381,71,18251,17658833,0,691,7829,24897721,4523,109,5581,487,83,133163497,15780073,31973,61,6473,41,59,0,2508277,30103,12377,1069,257,1471,52721,1637,26719493,131,331,3145823,103,24413,6427,45179,59,11166061,46867,97,1549,823,223,617,71,233,2753137,653,811,179,647,0,139,37,41,14731,9281,1129,269,25819,769,43,1543,17981,37,107,38569,71,41,73,53,131,61,79,43,992903,2657,0,227,11839,47,229,563,53,127,1447,83,1217,15907,104479,50033,2843,0,173,0,101,107,67,491,43,317,719,257,503,2053627,0,109,71,373,29077,49207,73,1451,43,151,15235153,4909,67,76541,10474523,79,47,157,11131,21253663,39791,59,0,199]),
  (128,1024528376045432807,582,586,[53,0,491,43,37,281,151,71,42426613,277,26683,653,1531,191,50033,47,1447,23677,234896527,673,41,211,83,419,291853,6491,67,421907,173,73,239,1987,7985647,0,89119,97,313,521,163,139,179,3557,271,149,41,53,401,153841,257,59,4013,1189453,86689,797,647,409,47,1249,101,2078117,97,61,107,8699,743,877,30293,1109,71,0,0,197,227497,1231,62633,173,229,41,61,127,1297,47,109,59,79,269,0,1487,1699,13799,43,37,41,5925841,83,161869,21341,263,47,19681,5704187,200012233,37,59,89,283,3671,1018007,113233,919,509,2281,71,881,15913,0,2903,41,61,997,101,1177859,3049,121229,4927547,67,53,191,3889,1871,241,43,2467,149,22853,77419,163,37,59,1451,53,2221,47,907,67,7853,49697,211,1187,179,757,331,103,97,137,10847,41,353,43,0,181,0,40221773,57223,5393,10289,10466363,571,601,15541,0,105883,227,157,53,61,14421317,7607,872671,71,25951,4652353,4052911,103,191,67,474815983,23801,151,449093,9076033]),
  (129,2980707563031238363,589,592,[1433,223,6955589,67,2129,41,0,4471007,349,137,83,256723,43,46309,0,73,103,401,499,113,3131017,1471,0,141257,139,2203,59219,89,61,18288191,167,471101,0,109,41,53,700471,173,524591,107,73,19699,43,3347,37,88807,12163,283,49639,13090669,42526777,0,1279,71,89,127,149,525566401,407573,257,181,24019,3217,151,1741,227,1117,59,130343,41,691,3613,5480947,467,34213,77795617,131,37,47,1777,91159,211,0,241,101,643,293,192613,1709,3527,7249841,135391,43,127,106604699,20233,38653,10847,53,50386943,207953,7019,3607,299731,151939,59,73,1091,32361283,199,317,0,97,1151,181,41813,131,3747703,43,0,59,37,79,0,22391,67,78737,419,563,39133,53,109,3313,2647,107,179,83,5018219,272417,2797,97,12037,163,41,53,11202871,79,19387,0,0,1429,383,411709,547,37,61,41,59,43,681866959,14243,787,739,64433,47,0,67,1097,1753,373,127,10799083,1213,103,617,24517,101,0,37,53,167,857,313,78853,15073,733,197,6553,1889,89,14042773,37,4283,463,47,311,61]),
  (130,1141041866384833123,596,600,[431,37,83,619,0,397,5693,79,59,193,211,521,37,61,73,163,41,362069,22861,599,26927,449,379,1093,139,83,101,6143,2740987,47,523597,53,97,79,0,1163,173,577,257,197,173219,47,59,251,47701,5981,569,89,9257,61,6740807,419,41,1451,0,457,71,6651319,97,1747,59,109,683,145433,43,41,0,240437,37,10397087,2579,44273,6971,181,191,10391,89,0,0,71,167,73,33023,1373,166247,10723,311,107,317,269,131,43,709,2311,589529,53,467,983,1597,1693,907457,4733,7879,27197,73,41,2503,43961,151,10487,0,199,383,37,229613,47,1213,0,738547,263,40829,1723,0,61,839,10247,53,51539,43,167,2620661,47807,367,25747,37,787,2689,4356217,28591,179,0,9173,15787,71,307,37,557,0,1259,79,151,7908029,277,9421,47,0,197,109,293,6317,0,67,5099,233,523,73,1087,113,3169,829,75041,53,1951,6221,83,61,124121,25633,229,1051,0,271,107,193,241,71,13899401,262739,34550927,26839,21557,109])
]
private def gaps_14 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (131,1918586799657617591,604,607,[2778067,37,2207,0,0,103,439,41,709,389,83,810871,3313,73,53,307,557,6217,503,233,75193,127,241,0,160591,3701,13877,71,32411,0,30938003,2113,1259,3923,24161651,109,177811,73,6011,619,648449,1823,101,602111,107,271,41,37,83389,53,859,509,2081,61,1249,193,251,39733,1039,2903,8707,83,97,3677,43,0,421,593,613,89,37,1675393,59,92009,41,317,863,943277,0,739,85091,4241,37,9781,1451,7817,41,281,269,2521,113,131,0,30727,71,119621387,17387,89,0,53,640933,4731973,149,29501597,109,7547,37,101,12517,59,1109,337,107,191,499,44267,71,380130547,1009,79,163,1244233,257,3157111,6026071,59,1822241,367,61,277,32057,43,103,1783,263,67,54151,37,83,283669,521,33151,79,47,2371,53,1837397,41,157,73,179,21645817,97,8669,0,1303,1867,2953,113,0,12539,199,53,498119,1186931,23128013,269,743,2617,0,43,5023,137369657,193,0,1289,2161,67,5479,178171993,137,71,1237,1204279,37,10068623,43,67217603,0,557,198929,457,1091,0,21219437,7523,25409899,1153,103,101,283,7482287]),
  (132,605046330029026447,611,615,[113,37217,157,97,53,37871,37,1993,41,337,13913,3307,260747,887,107,23629,499,269,73,20323,53,71,47,67,9679,5623,2969,263,503,137,2689,89,41,1823,97,43,4224331,59,349,37,401,1657,6034037,239,6377177,1487,18679,353797,209159,2203,37,221497,53,2129,59,82784389,127,109,89,103,2153,23733811,199,1031,71,2237,24479293,6427,2531,617,457,281,320387,5701,27893,115363,4591,47,1699,83,433,28843,167,37,71,43,1847,79,183587,241,29173,75641,439,240041,0,131,34703,2141,3834703,0,13291,1566571,523,139,113,67,73,37,59,6133,4283,79,26242817,137,691,61,239,53,3083,37,3121,3371,60869,6329,43,0,1097,154079,66457,1259,449,181,0,127,9371,131,0,6577,1283,89,6008369,383,59,17573,139,18973,6803,151,19699,47,43,37,44909,103,109,1201,347,281,259033,4946003,0,2549,43,47,38557,0,0,1249,61,541,62753,37,1069,2837,1451717,1549,269,97,41,659,0,283,317,181,197,373,54181,43,577,179,105926453,881,41,14249,78797,53,937,149]),
  (133,2918478076849134103,618,623,[191,61,2411,47,83,37,127,4093,108161,1193,148991,197419,67,0,151,149,79,7604939,73,42178733,0,269,173,2713,30643,30253,2423,37,43,34757,13469,163,5569,2630609,251,53,3389,44364157,223,359,1669,179,89317,47,103,5861,199,430511,103141,89,1204883,83,867719,43,157,191,41,3457,274159181,12949439,73,137,983,97,79,311,41341,43,557,647,3251,67,59,14387,61,41448107,103,382601,337,139,257,127,8923,87697,5717,53,0,821,47,79,16319,1373,751,71,97,43,389,41,18973,52631603,569,38287,15089201,137,37,151,43,2251,1327,59,101,485729,89381,2833,5542777,113,53,3616231,127,17680549,313,0,231001,241,421,2069,1889,73,61,47,607,271,67,193,353,12613,769,20071,43658947,3178103,101,6396191,1283,233,1013,340387,41,70529,0,367,149,5479,0,10223347,160009,83,409,0,71,109,0,29403401,523,3559,1033,53,61,593,52181,41,37,43,15331,331,2377,223,954007,6079,71,163,59,0,97,43793,10739,7699,457,47,2053,33458671,195277,0,0,37,67,73,4201,509,157]),
  (134,1954317467127310787,627,629,[181,41,21497429,507713,251,257,421,47,10739,3463,1427,43,1747,83,499,97,569,79,101,1151,1080073,3259,419,844153,137,13807,15427,37,103,0,1327,211,1987,1181981,191,167,151,29959,1097,3541,41,2309,9463,73,61,821,491,89,848851,107,47,179,467,19264561,13729,2281,181,82837,6203,103,53,81083,37,0,41227,877,281,8256139,79,73,0,8893,149,2196289,49429,1249,113,14815403,673,41,193,307,311,1831,94543,61,37,1103,150473,3617,15473,4349,43,1801,0,3457,47,37,1543,4111,7817,10223,3847,239,124907,41,4243,859,210967,137,53,0,4759,101,252457,95479,1579,41,107,271,1688803,557,691,127,6131,53003,238853,47,5081,107671,4127,643,1270433,43,173,19919989,9613,383,1399,277,176933,0,5417,83,14799487,1709,199,2083,323419,2357,35111,137,191,71,93703,1279,73771,409477,196033,43,61,6329,127,211,3863,4233539,79,0,83,647,499,0,0,15797,239,3041,3923,411577,113,11783,41,157,79939,4987,0,0,1087,163,229,18787,167,11159,1231,3253,71,43,1867,307471,509,73,36599,21089]),
  (135,1180351752204137089,631,635,[130439,151,5065547,383,90437,6481,26107,115783,1848859,2857,1990277,3019,43,1163,53,31267,73,1123909,857,0,47,41,211,127,166741,0,0,163,37,0,179819,239,15679,61,15107,41,7219,1759,197,809,8087,18671,502613,4317409,109,311,263,59,79,283,32261,2293,11071,101,113,576019,14717,15821257,307,1607,461,259271,41,54698593,509,37,443,43,59,83,19463641,17350061,919,529343,14243,61,16937,89,107,199,523,313,47,2351,743,238529,24071,24197,1004371,1997,1831,711083179,0,10680731,522479,32389391,71,32749,37,41,1531,4836947,97,89,137,257953,43,73,239,631507,271,1433,41,227,53,101,941,9241,71,383,67,1310077,79,103,179,4267657,61,0,193,191,0,43,9323,60793,617218169,5628839,11364581,157,199,7489,47947,3725923,1913,0,4889,93174479,61,631,19603,41,863,73,47,359,8978129,37,0,149,59,25799,0,397,67,853,487,37039,64579,5437,37,47,419,4073,3167,43,11064407,313,1381,881,281,503,53,38699,227,401,71,15529607,35591,12601,41,137,193,173,13996481,677,16486751,264167,83,0,47,5107,449,1117,17707,349,149,61,257]),
  (136,1153277647303540597,641,643,[167,0,19577,151,89,59,173,53,251,1979,500650477,37,1715039,90373,97,5016439,6729427,127,181,3347,0,263,25064311,149,53,15206123,41,257989,227,659,121925911,8677,0,37,131,193513,197,3497003,61,83,43,47,57853,2881409,137,6271,1051,6703,601,80329,0,431,41,3161693,787,283,47,4444621,4261,3720571,5099,103,109,0,67,2843,79,149,430009,7487,337,0,523,181,71,61,311,0,37,16386179,43,0,73,137,241,19687,349337,89,211,455461,0,83,123397,103,2797,127,227,2797057,5567329,0,37,263,167,419,401,67,4346561,3299,887,433,1181,853,967,4657,5153,199,79,233,146221,53,0,136337,2909,87083,439,25261,1123,367,1092373,109,293,11987,163,1523,479,101,174679,1471,89,15676819,179,151,1607,19373,73,5573,61,877,2957,167,701,103,1319,59107,671257,149,347,150827,0,30139,41,20160781,6691,83,619,59,0,223,23857,883,691,337,243673,5021,19913,821,37,431,3917,71,0,163,43,443,59,26833049,103,1196201,67,54083,2381,73,278063,2690201,244889,179,383,21587,117353,53,37,294026459,28571,69653]),
  (137,418032645936712127,647,649,[115163,59,1381,971,146617,199,97,149,137,67399,101,3457,1283,37,2411,701,16982299,29917,53,16187,163,157,541,36137,73,37,21317,631,41,4591,0,43,223,53,225529,1163,3313,59,28245397,237673,547,106103,7229,57587,417617,43,349,37,577,25315781,47,3907,137,6148141,2141,59,174571,503,607,397,127,79,107,5021,506629,97,9007,71,5659,163,3790543,151871,7768601,67,2081,8677,419,1171,41,93097,10508299,37,251789,211,8287,79,7433,0,103,439289,73,151,307,97,617,1809911,71597,127,113,8699,223,41,26297,7723,116113,239,271,61,59,0,43,61961,67,37,463,197,11813,12721,317,47,8647,69941,3527,106787,37,1777,9648481,30119,515677,357169,4153,811,71,113,137,0,151,3833069,497411,41,532283,9901,25482463,1048129,59,61,746531,719,709,1091,43,150383,103,279109,97,132383,2203,0,0,3391,37,51503,227,0,101,2377,5452033,163,487,4493,683,46411,4373,83,34543,7376849,67,263,71,53353,41,108457,11897,3049,103,1097,73897,509557,283,277,43,9026449,12254189,107,3137,447019,1277,67,1031,13907,859751,0,61,4139,9551,251,113,84533,599,547]),
  (138,1031501833130243273,654,656,[1012399,0,233969,1010623,577,971,67,37,157,929,3067,47,30320071,1559,71,0,21059,2731,11487403,1447913,97,62723,1109,2441,2596739,2239,1123,139,288929,1063379,41,665053,107,521,1091,73,47,130829,0,5070817,233,2063,83,321301,53,288577,6227471,1123483,20663,192091,859,47,41,4127,641,59,103,19267,397,2557,13099,5503,61,601,1029349,41,401,67,139,179,27967,1861,4813,131,313,683,6337,97,673,39727,79,101,151,47,101533,43,1049,37,206123,283,138433,229,4229429,59,0,1097,71,2381,0,609143,211,826379,97,37,11251,2689,4483,1549,131,263,137,271,251,2423,0,61,14479,191,409,463,89,179,1699703,73,829,1012519,13337,787,120739,260857,83207,127,43,173,2683,47,3359,941,37,83,619,136146463,1019,59,0,0,109,14767,0,147011,2417,757,373,229,1270391,53,223,467,43,2254657,1609,9833,41,2019769,241,42299,67,6637,479,573497,1831,43,369916423,0,41,0,505781,47,2726303,0,103,629311,37,258967,0,521,263,73,1303,139,107,353,16871,7603,59,43,1367,523,911,89,372817,1777,47264597])
]
private def gaps_15 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (139,3492657661005161107,660,661,[71,79,211,1434397,133733,1871,37,103,83,827,47,113,769,3673,88167203,43,16979,773,73,2939,179,2399,2069,0,101,53,157,241303,0,41,235901,0,109,61,5139811,6430667,127,353,0,1033,139,53,43,347,89,113,233,0,167,193,5419,0,379,2269,101,149,0,4507,1867,5923,0,487,73,97007447,137,107,3163,7247,94687,61,1483,96799,37,1249,0,307,15564751,96220889,0,1618373,43,47,290113,371851,0,73,281,53,61,2543,5404897,41,13697,43,569,114883,0,0,107,4478843,487560461,16411,2927,695111,24517,41,97,6047,3167,83,461,12601,617,937,20011,317,146669,233,59,739,16063,577919,3535403,53,2331929,1667,47,257561,397,163,360827,41,37,179,67,1161493,59,4954751,53,787,683,0,229,269,501703,41,785203,571,61,113,6823,71,0,127,0,73,89,6067,2389,0,154943,0,43,13037,14865377,482789,1621,193763,37,257,26713,157,0,53,59,43,11719,281,9547,37,851033,151,3571,47,61,3679789,131,114377,1009,733,59,127,137,79,9553769,821,1151,10596277,4465369,222367,43,2143,521,88129,5227,41,232451,89,523,101]),
  (140,3431657795858378003,662,664,[191,43,41,85451,0,479,85103,6451,50363,1481,173,1847,307091,3337501,617,18119,46643,178939,1459,1801,3449,1873,89,3313,3307,379,1217297,37,1013,6521,43,743,83,227,127,1627,8237,101,811,3767,71171,131,27103,17880827,26647,26111,0,59,10159,89,2659,47,1218601,2819,107,971,907,47459,37273,6961309,21462781,0,0,71,2027,173,116243,43,5441,293651,10091,37,4987,995903,151,313,0,94057,97,41,40519,317,43,233,78963371,709,1168711,107,1993,1429,10092967,251,17627,3739,53,61,109,277,301577,0,59,41,37,419,241,83,1831,1217,53,4597807,4691,4039067,213887,2753,6353,1009,279641,22003,103,389,43,47,727,337,29191291,491,2503,37,67,71,304352063,41161,142685603,409,83,24609271,97,59,11257,613,1277,167,41,79,53,1279,1093,1187411,43487,1597,281,61,2129,41,877,383,139,0,1283,13824379,53,131,2333,463,47,179,251,97,79,509,73,71,37,643,1049,1303,1223,659,311,93241,47,16573,241,107,3388657,89,0,1889,271,59,41,53,19751,49193,1423,1117,0,139,0,263,683,4861,733,2083,61,47,59,269,499,89,103]),
  (141,2635281932481539903,666,667,[35533,157,547,46901,24763,7547,37,216523,149,0,0,41,227,251,62603,269,233,4657,131947,131,241,71,947,887,4099,463,0,173,53,10433,101,8101,461,0,211,47,3191,0,4789,37,656347,2347,71,1871,53,59,139,983,67,1811,6359,1943419,199,601,6311,26423,73,237977,131,43,37,137674613,293863,229,47,4517,2137,0,659,67,29921,41,1423,2322767,257,97,127,5939,47,977,59,239,7211,811,557,0,43,28123,1337603,109,83,39857,457,42863,157,32213,149,0,59,3947,6689,1413677,283,21163,88339,37,0,991,47,0,521,1426393,8429,51517,61,0,727,3276479,1693,389,41,73,1012573,107,223,181,281,60317,79,433,139,0,0,0,97,349,43,21052081,37,0,1153,54033389,1979,41,443,0,0,941,0,120917,853,59,28409,61,79,127,89,233,0,45481,121967,9011,0,37,38783,43,419,73,179,0,607,71,37,5552713,0,113,3181,0,2477,0,167,277,3967,41,302711093,151,863,4159,53,30875773,10061,67,379,47,3217,37,59113,6143,8527,163,43,8581,8609,647,359,431,109141,1637,693403,593,6229]),
  (142,9984196949838014041,669,672,[131,20743,173,347,367,137,37,2731,61,79,0,6263,43,101,6551,17519,199,0,0,41,10461223,14519,613,1877,53,809,61,857897,6203,127,5591,263,79,5977031,239,47,59,67,2251,43,0,953,257,2246831,101,0,6867043,1571,3881,119953,47,71,113,54401,40361,173,139,0,67,0,1033567,22466711,281,44017,197,93761,109,4017857,60089,349,353,59,25939,317,2647,397541,43,47,4523,79,407971,4831,227,205031,17235661,37,26714161,0,877,103,176887,1801091,71,41,2819,587,67,4259,181,373301009,2909,7783309,4441,439,431,101,0,37,2261863,800521,10350979,2473,139169,149,1109,73,367,43,691,61,37,10358783,47,89,797,59,2729,27061,491,39623,137,41,47659,0,47,0,61,73,89738861,139,541,0,307,18077,127,9811,2087,0,1201,50330029,2671987,83,37,2141,0,5179,16469807,6971,0,67,1229,577,269,151,0,109,18609473,421,14767,5923,108011,137,211,3463307,89,8179,79,47,932951,59,71,1303,73,359,76481659,103,283,53,152681,22229,0,135727,17791,271,952583,41,43,4149713,101,199,89977,997,83,294641,136979,944887,179,47,153457,88392901,37,4073,548039,6363911,941,347]),
  (143,4606937813294064947,677,680,[307,0,197,409,479,73,49547,53,577,0,117259,37,131,1619,43177,7901,839,43,41,0,2339,71,67,53,239,2675483,571,19259,0,0,283,43,59,673,101,241,4327,6344227,0,0,47,457,0,23357,71,0,33569729,37,149,1979,138373,79,599,116681,131,5098981,41,179549,523,257,89,109,15538157,0,28607,0,83,0,113,41,3411901,61,2099,0,62610749,52121,1106957,6871,233,353,16421,73607,211,4243,0,173,59,222913,89,61,149,4877,11527,347,137,101,0,43,79,0,38891,107,1889,2483161,17483,5087,41,0,3371,179,373,281,43,73009,379,47,4603,199,1823,2287,1151,63347,13327,6397,79,167,22549,61,193,15443,124245239,409,109367,41,153469,107,0,641,397,659,1321,73,59,83,243553,41,0,163,7283,2927,505969,863,5077,49559,3557,5273,103,14389,271,227,5527,59,37,33827,73,179,467,859,313,661,449,11030707,53,461,47,389,21649,8293,1181,367,43,0,293,3011,117931549,546233,149,241,127,103,14827,6211,371027,43,0,173,2633,37,54673,181,557,79,203771,0,0,61,761477,1009,2503,17863,41,67,0,396197,1087,509,211,26407,59,47,37,9221,439,257,0]),
  (144,4253027105513399527,683,687,[67,555293,61,431,25639,30427,191,17431,8872459,53,137,179,307,113,37,1237,193,1077301,6217,33577,61,2971,43,389,97,4201,0,47,74903,36847,79,0,3593,373,1888841,107,13781,127,37,139,452443,89,13933,59,53,71,73,64661,491,1399,1667917,14797,47,3328979,0,135463,61,130600447,59,5325847,3533,67,859,4091,109,0,41,47,83,2069,499,0,0,43,0,1933,0,8117,69457,41,113,277,0,4019,402847,8110489,71,1913,73,1413751,53,7237,1626197,163,317,59,5683,2081,45631,47,1283,1602397,79,251,211,41,86269,53,1583,2699,24889,73,43,23899,2687,62971,113,0,149,2417,56099,31429973,191,3167,6038311,78179,1553,1039,4157,2496757,0,157,1256303,7320199,3617,137,229,28201,37,263,43,47,84653,0,41,20663,811,346793,223,89,259033,3461,91297,41,1103,1117,353,105619,457,6935363,7949,577,109,42331,569,821,0,97,37,82469,71,479,0,0,0,157,43,230291,52181,191,103,37,67,557,3163,113,61,599,53,451621,43,163,593,1217,0,83,47,79,131,97,12625853,761,53,67,37,12667093,18787,1693,151,8623,433,419,38708113,50760289,647,311,21751,1787,43,41]),
  (145,9808299410025809701,689,692,[37,443,1356763,239,211,0,73,491,53,41,26701,131,109,631,47,124771,1301,2837,4013,83,257,111697,271,3472993,191,8111,25183,73,127,137,157,0,409,167261,37,24659,234029,0,59,8137867,0,233,23339,577,68207,37,673,191911,67,113,516377,1031,13669,103,474737,61,277,167,47,67757,401,223,4129,3257,3449,991,193,9273289,379081,211,3853,11617,571,7777009,149,1019,224603,179357,1021,5258173,37,79,311,71,0,41,1187,461,468113,53,2963,1259,17903,131,10607,607,0,0,41,0,1987,2624179,1793507,541,10709,53,79,107,8969,2251,167,2377,2129,61,109,37,137,9067,47,149,7481,3947,113,5981,83,902753,8709317,2003,359,659,157,59,223,89,43,383,131,19777,1069,41,90401,37,53,457,139,191,2940061,11159,294529,92821,7823,71,0,1249,41683013,19447,113,3019,43,281,41,7411,73,907,3119,7639,0,28759,3847,155671,43,37,107,41,1039,1669,2473,157,251,257,1303,15493,9879787,139,101,89,53,12119,47,0,8293,601,71,197831,181,1237,1283,3716429,43,6079,305297,97,47,3331,37,61,205391,631,1213189,839,167,89,8017,71,269,37,1723,31189,1667,259631,0,0]),
  (146,16952841674089990313,698,704,[79,109,709,74609,0,1643231,107,55823,0,113,137,1163,37,617,41,2692871,4261,199,2927,71,0,1896593,151,83,97,337,47,10687,67,679487,61,59,101,599,19709,9511,109,0,0,47,131,15061,0,37,12739,73,2713,0,139,41,583459,1307,859,3939071,4877,1801,37,809,1123,181,2129,379,101,173,59,29747173,47,73,43,1214417,167,3159313,1319,317,883,1427,68611,0,37,1700077,2549,4973,263,89,2767,193,543259,1672849,46589,67,3391,4111,0,157,137,227,19919,10037,313,3323,1021,163,10211,520193,0,109,1823,86249,104231,53,43,47,233,37,73,613,5242217,353,479,23813,77447,110394743,59,61,83,47,41,774289,377059,0,10651,1019,12479,9479,307,139,197,43,89,41,449,191,1459,53,179,79,44389,21817,18334133,293,113,947,11443,863,127,101,14779,239,37,349,2699,263,587107,3433,198733,16273,71191,103,47,0,680123,83,41,39678797,161611,0,251,887,37,919,1787,149,911,18397,383,43,12357151,53,4297,37,0,567493,197,409,0,47,1993,439,617,83,41,3541,109,73,690467,4397,540389,277,787,683,8527,47,41,37,126151,0,79,102593,51197,709,1759])
]
private def gaps_16 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (147,13193289465222402713,710,713,[210487,10181,0,71,31327,61,467,1151,691,3359,449,523,57737,0,509,37,211,1499,617,43,116582833,1583,89,0,79,41,181,97,601,16741,139,116437,59,163,0,1181,109,1941509,17167,41,653,73,235793,74707,0,19417,233,349,1303,41579,317,55001,0,0,251,149,107,9533,97,5450903,3555157,53,131,419,20051,257,83,15287,104761,857,41,44111,91079,61,103,18911,211,1502563,113,0,643,47,59,383,71,4357,421,947,107227,0,67,293,83,53,79,1229,219851,43,149,401,337,30509,89,59,313,1289,70489,12453967,3166171,53,41,827063,47,37,977,97,214069,5641,107,122443,137,4643,389,101,2383,37,1163,47,73,439,286831,61,11973683,45869,109,43,0,30137,2351,2963,0,353,719,79,293467,10729,37,113,43,7207,263,67,101,227,47,59,1049,128321,37,0,747073,599,0,47269,179,173,13591,61,38593,83,127,229,683,80473,0,0,42767,1097,409,28843,163,6803,89,0,0,579571,0,61,0,1969111,9915329,53,419,181,151,71,340583,970817,186343,1409,806531339,58243,804553,6833,383,61837,24007,97,1549,53,1451,10259,0,122321,59,41,136237,11903413,43,51421,179,25693,15889,83]),
  (148,19732977184977996157,718,722,[88423,839,0,191,53,151,383,71,109,859,115201,15139,37,59,3209,313,167,2083,13681,57301,41,1597,30256829,908581,4957,9551,117571,763883,409,59,461,389399,4787,13187,2887,53,3116657,3539,9661,263,1506473,449,139,47,37,275719,509,809,61,7589,79,131,56597,1091,1297,277,97,63281,2909,769,113,72739,283,37,61,599,41,109,47,199,1705331,79,0,35170561,23671,103,37,145661,1577299,6700879,163,53,59,2339,7963,2615177,0,677,157,49139,397,241,8710747,67,41,137,173,1987,389,85931,375233,641,0,73,491,1823,41,5022509,1949,187069,6673,71,8734511,8011,1471,97,4157,9803,263,383,6659,61,1807711,1013,40387,109433,1801,73,239,47,43,1249,152851,83,281,113,28069,0,197,14243,101,0,0,929,41,10148441,37,5749,79,53,419,504991,493793,233,283,409,974761,67,1187,26947,83,0,7753,5743,82757,89,271,107,32783,185707,1229,43,571,109,47,457,0,59,229,59107,29063,449,57931961,7893649,43,1885943,68483,659,108863,6899,1361,337,435451,359,0,205549,0,1669,53,4454207,1802293,239,6947,173,1103,713281,3163,22084813,12979,43,83,127,3607,1019,1061,2207,61,89,67,409333,79]),
  (149,7562321651334729221,725,728,[0,0,1291967,71,79,577,97,173,24782273,948349,8997649,0,769,37,26357,1831,1579,3259,449,43,919,17551,16217,40189,3235369,0,2239141,3617,47,6599,1627,18413,17231,53,37,2767,11299,1723,4599677,9133,359,158227,79319,7523,179,167,43,37,1692283,61,53,877,653,271,2073937,16223,24773257,188323,10163,67,41,157931,419,151,544631,113,383,71,131,347,239,103,37,419803,139,1259,79,11340349,59,881,627119,348629,11633,1063,53,41,43,22910843,8573,71,134581,175267,0,1603711,6977,83,193,282253,53,103,727,3329,853,47,37,3613,4263289,661,3803,107,3326023,151,617,290137,2939038369,163,59977451,415697,47,26109073,8609,691,3529177,30859,19417,8954447,61,0,101,5531,3691,80789,2104061,14419,227,2999,21683,251,607,563,109,541,1171,107,137,263,338531,1913,286422839,397,37,59,19003001,181,15887,179,136559,5779,439,41,367,9241,163,43,281,199,22900991,1155689,113,89,1021,8297,41,85412863,6037,149729729,43,0,379,36943,53,97,127873,59,701,3457,409,131,401,47,761,1117,274213,36137,103,89,71,53,5297,167,2267,293,1229,14327,743,1033,491,179,61169,41,12143,97,2503,1123,61,2731,1181,31607,79,523,10093,9413]),
  (150,27920969531073465367,733,737,[47,103,59,96643,2753,37,1033,2459,281,0,151,61,83,71933,890887,1587007,1341701,227,37,224813,21095773,757,18035879,43,1237,2269,1489,97,79,853,53,13683031,61,11783,163,97303,101,199,2295691,509,3881,37,3989003,269,1455983,47,0,157,487,17923,2693,6673,17029,347,0,173,19489,489913,0,643,59,293,89,236107,83,653,283,25037,0,0,4789,6823,1759,290879,2719,307,37,43,107,53,258527,263,73,50589269,312161,599,2729,37,47,193,41,137,439,277,67,569,5222879,113,13751,433,17579,211,41,2273,331,19009,2417,0,29723,313477,107,53,43499,204023,4813,67,43,0,9733,557,257,1612451,947,61,12401,79,139,101,131,223,419,47,167,149,137,241643,5591,71,41424041,167136311,3533,6367,16651,83,0,61,37,4285447,17969257,97,8747,10723,25031,151,170759,680443,5693,165617,43,227,101,47,61754653,263,241,184157,191,3793,83,59,601,613699,11397241,1483,2857,4289101,3137,14170841,3643,0,53,277,373,8377,43,631,1153,53639,19464131,157,4283,233,3019,73,4261,151,79,257,523,47,0,331,23071,461,18859,187367,269,2287,1361,887,37,179,5021,41,109,47,83,199,43,727,1471,85451,3119,439]),
  (151,6787988999657777797,741,743,[395069,83,103,149,4931,643,1367,37861,49549,157,61,71,12107,73,208253,191,37,197,1223,3659,83,25873,53,44257,563,0,227,433,12967,137,15889,587,2381,30911,22367,109481,131,101,122741,173,39619,311,43,5779,8009,79,37,31282319,1321,2377,239,17627,15199,71,4889,59,918913,233,331,1361357,521,1151,17291,41,240203,67,113,60509,37,83,229,983,71,107,56479,0,517553,73,409,759553,1103587,2621789,37,43,8293,2243,15643,17657,452171,33397249,59,30137,127,4311121,881,43,83,0,937,101,10163,47,61,2063,53,178691,97,139,26489,907,5543099,1914131,0,137,18061,41,8663,47,2113,71,79,53,599,397,179,34183,5821,1861,269,8231,2897,0,127,223,13697,31547,199,43,113,2069,37,71,61471,373,263,163,6078899,83,139,37,104761,1451,41,1693,8123,32083,181,67213,211,541,1951,214853,3527,97,362161,79,2129,46691,67,110437,113,62607833,19273,107,171079,1171,179,102677,1697,5807,89,149,719,151,145361,2677,167,188107,379,47,86981,79,3929,101,3023,199,21517,25031,0,233,6211,0,1164587,443,37,449,6788447,269,293,587,73,229,0,2153,53,59,37,3879943,821,3721117,128399,83,140659]),
  (152,25942632032312850467,747,752,[61,1303,2207,5171,491,41,0,1429,229,53,457,101,179,199,43113583,353,4122997,16487,641,887,937,743,12809,37,1882963,6047,128461,141917,1321,439,1601,173,41,919,43,59,0,5333,83,44129,299569,61,2281,103,373,3413,47,53,293,181,67,3347,73,191,19482083,0,1109,127,0,6552773,227,941,0,0,1487,264839261,79,59,2819,1223,8317,43,167,1625759,1197277,313909,631,0,41,0,113,109,163,1231,733,857,6011,35461,4931,25577,0,53,1481,1297,193381,2027,97,0,47,0,877,557,103,241,60539,389,3084377,71,216421,0,1033,2999,43,337,617,61,0,113,911,384509,1709,23787091,59,37,135599,1105217,157,71,379,67,1171,521,19181,1511,37,1283,79,643,257,923449,8107577,0,41,575203,947,137,0,5683,229,56467,683,0,2729,7057,5419,41,89,8329423,73,516199,0,809,101,282377,61,48371,37,67,47,51991,38230307,853,1396013,211,18289,317,2949629,4451,737591,3271,14321,73,193,47,463,8282629,43,67,1483,37,41,187457497,200153,523,13187633,0,4397,29873,0,29231,436291,94529,43,53,61,18199,467,349,127,79,149,124181,47,6271,109,23539,113,197,1447,128591,50263,191,167,73,152147,103,444293,5167,107,67,163]),
  (153,17678654157568189057,754,761,[67,479,181,3917,491,61,0,136399,4730897,151,3359,114467,0,269,317,0,41,805403,374981,13873,2702107,5021,2935189,34963,30403,83873,2677,107,43,47,179,12071,339331,0,499,6234133,73,10079,1993,178831,167,341059,12152563,193,4049,8036527,109,71,89,63809,192091,131,2003,41,43,683,223,77793091,397,59,487,79,61,0,53,399283,5361641,102677,97,31699,2539,47,1171,10067,50287,5869,0,6373,757,1439,101,2141,113,109,18229,12911,2904353,443,47,27583,661513,19978613,492103,257,107,43,3457,0,199,5791,37,1571,0,41,193,271,7927,79,61673,2244719,101,37,6911,53,401,71,47,1291,14401,467,887,1231,191,868891,733,13687,33624373,20003869,73,107,83,1877,6317,89,751463,2213,103,71,204931,3301,127,449,41714599,10803851,316051,49294961,347,1394539,67,6541937,389,59,1831,435187,5085319,6496279,14009,907,0,227,1647497,3491,199,53,20399,1009,163,0,3833,37,1471,181,73,43,131,0,266955053,127,14621,75269,269,41,139,79,109,18517,0,113,89,0,1806041,49787,0,223,353,8291,167,0,0,103,0,71,251,59,41,5417,79,2957,317,266239,53,0,61,131,2423,0,571,47,2549,97,351731,233,1129,126107,197,110821,283,107,1039,277,30293,83,103,7537,61,6277,3547,857]),
  (154,20313851197465407889,763,765,[137,41,18089,73,37,71,0,607,3384727,2857,211,163,43,239,26801,4663,113,107,37,277,31118033,9242587,263,53,59,157,127,0,103,71,233,563,2309,61,47,67,101,4559447,743,37,99581,59,521,223711,773,479,997,227,373,367369,2341,821,113,37159,419,433,53,271,353,26981,499,1999,79,593059,0,547,431,0,223,122471,0,0,739,71,115153,1040327,83,0,0,41,47,97,43,0,683,13794587,4091,79,37,659,1777,1429,47,43,443,641633,2351,59,67,3301,0,1493,4519,233,0,29683,319129,33713,19299103,4093,0,41389,35064011,8539,14879,0,41,107,281,1567,673,1697,251,307,0,0,719,139,0,3697,101,349,43,197,79,2003,47,2693,71,67,84431,109,41,127,151,26087177,5281,61,0,18899,1103,2235803,53,413429,661,113,347,839,131,886043,0,401,2213,163,509,61,1193,535919,97,0,9677,46199,0,5439613,0,83,37,757,2504687,6444043,181,107,35731,691,1295293,103,227,475051,67679,101,479,197,30493,2011,1093,54617,89,67,38317,53,641,383,71,59,79,2287,44789,37,43,61651,587,262709,877,157,53,27055781,2269,67,0,61,47,337,88883,695687,0,97,2707,210461,2009243,907,54541,0,547,239,1499])
]
private def gaps_17 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (155,18361375334787046697,768,774,[127,53,67,73,248903,43,1039,41,923177,77153,0,252029,109,47,16811,61687,37,43,41,0,167,30869,73,389,138797,107,0,75659,34057,97,8087,379,211,571,137,71,1132601,9817,79,743,47,41,223,397,281,80309,457,53,61,37,10477367,10039,2040781,43,47,4993,1768343,107,241,0,67,16631,449,32779,761,73,4271039,167,515149,271,21317,353,1699,227,1307,199,1949,41,1097,191,37,0,81875083,93463,5417,1051,619,491,5692007,29881,607,103,0,59,53,1061,211,47,89,139,163,0,61,5381,21577,401,122849,20681,109,223,383,151,257,0,2377,9923791,37,97,4391,229,751,8053,3581,1553,103,375259,47,37,27847,41,367,1187,1103,863,43,73,563,101749,1489,199,774583,191,15497,232207,17851283,179,80683,1283,173,0,929,113,59197,0,83,1303,82307,16741,115128217,148411,247381,701,37,12423539,208511,71,41,443,21061,499,757,43,442837,101,1360309,36739,61,240725279,283,239893,10513,1321,1627,67,139,953,12277,71,3023,0,41,1237,3731909,582719,37,276821,0,43,12812347,163,17383,59,41,83,97,1009,2801,883,53,7549,523,1031,38609,125687,8263,10181,61,17667239,37,107,6203,157,67,3119,3491029,47,139,71387,83,11329,2683]),
  (156,54145919241596772721,775,778,[281,3535927,0,131,167,59,953,157103,63601,2797,691,73,47,31319,89,401,79,11261,71,41,12923,109,139,2208467,59,103,1303,37,54367,8731,47,8527,67,293,1429,73,463,37,128659,827,1093,28513,54421,0,4244027,359,85081,313,263,7523,495377,127,83,43,853,7127,75527,1451,353,41,53,137,14983,37,1697,1051,1777,139,43,439,151,107,88793,41,89,0,47,483467,337,12577303,1523,336887,61,85711,653,25248343,617,173,4049,71,281,163,521,2164583,1171,79,0,241,37,255179,89,733,449,1109,97,877,0,0,43,53,41,167,523,0,304457,974879,271,29136343,59,1373,0,54517,19777,103,36856913,357073,293,250813,5743,4663,131,1549,71,58199,5039,43,59,107,557,16339,211,0,2053,37,0,149,47,41,673,0,375257,4727939,457,0,6997,2113,67,53,2699,233,4019,47,379,31091,0,566563,122039,199,18168013,113,127,181,41,2003,0,61,46933,37,67,16087,3019,83,157,62723,859,41,137,17401,14851,53,1060303,173,97,761,0,6763,269,1181,1338551,0,307,569,509,101,468667,53,193,0,37,4391,0,37591,43,16831,223,73,71,422363,785533849,643,277,1307,26921,97,691,5528641,1780301,547,839,4969,14827,1321,61,47,37,10499219,5422883,641437,443,79,200699]),
  (157,92489057256472962493,782,784,[73,191,2014097,11489,163,271,101,71,6197,41,0,0,43,50387,103,18401,227,2017,19501,12007,53,137,151,509,73,124721,7993,463,337,307033,359,0,211,0,557,59,109,41,0,341293,23719,67,47,89,331,269,1225185697,2791,41,61,37,167051,173,43,171403,13649,47,313,950689,191,0,71551,591973,3637,1051,61,53,83,89,59,0,21727,107,1783,14207,349,54371,2137,0,2777,0,311,419,37,41,128203,233,59,0,43,3548407,0,71,388163,11353,10631,0,0,47,157,197699,79,139,137,5581,8681,59097127,1274381,98737,41,0,317,7031621,883,151,39659,61583867,43,5831909,193,127,24005027,61,1381,229,113,47,0,1877,17008393,1013,8504759,11161,43291,661,4218989,71,7907,7723,37,839,47,197,83,139,659,1099711,41,0,239,37,163,59509,5932943,43,73,0,743,443,151,113,101,67,225919,0,1579,1033,109,7253,47,826169,37,79,0,577,277,59,379,61,3126979,53,67,0,607,47,1319,1423,487,751,547,281,149,347,188407,0,6829,821,41,90379,69740683,953,103,71,389,89,1609,0,0,43,419,4019,4877,593,709,61,641,683,37,83,0,0,79,41,211,7583,1481,1759,10847,0,5827,53,59,103,109,61,41,12911,107,193,1217,2003]),
  (158,120742393985450084153,789,792,[61,8963,179,41389,83,101,0,41,229,0,8461,743,0,271,331,41,794089,37,173,761,10253,709,2251,127,103,307,107,1031,109,451322269,0,59341,23311,67,581941,59,2039,0,0,1913063,73,281,43,631,834439,3739,2161,5023,12906577,139,163,41,71,97,113,3067,0,2099,6009571,366343,37,829,73,5396933,2419621,739,5639,401,1721,89,449,149,71,83,571,191,1033,79,131,157,97,37,4019,103,9901,389,47,59,1051,107,9446897,10012001,191047,0,17837,7499,410149,499,1859489,311,163,47,683,233,73,61,2909461,383,0,137,59957,2890397,331,53,9511,14923,37,23719,1217,60259,1811,3118411,0,28027,101,89,41,109,5590699,601,0,283369,853,1439,71733097,139,1627,16139,1301,1483,487,3343,0,59,27017,61,288467,67979,503,167,7727,283,317,41,89,277,2543,227,18521,54367,131701,373,43,179,659,37,397,53,3229,1019,358447,1621,155581,34853591,97,47,42260753,197,67,83,2837,59,1549,103,86711,75876133,10499,9013,8500757,43,1873,2197463,347,199,4216073,443,191,109,84827,311,25703,37,691,3163,163,20201,41,5744741,6961,71,881,0,390209,9214687,3391,5471933,8677,53,1327,811,9181,67,919,10943321,38971,3527,107,2022641,181,79,43,463,8669,173,37,97,47,59,6029]),
  (159,103742941305470707259,798,800,[71,499,6679,2333,79372171,0,47,1212709,53,157,2347,67,69257,1871,79,43,107,0,353,47,0,743,127,109,1481,431,571,3477737,383,43,11144951,37,67,887,149,3779,1079011,4327,89,53,37,131,3191,1031,0,653,0,233,61,229,41,59,2693,474395549,83,3187,0,0,227,0,2699,73,593,71,300683023,43,113,59,0,347003,97,1409,3407,149,163,83,10099,193,137,0,59069,1667,79,8329,452131,109,0,101,47,67,43,167,5839,0,166847,37,71951353,0,197,113,3301,6312703,59,43,46957,37,172217,1231,367,0,107,2609,569,71707,0,1307,89,21683,281,53861,4289,61,124001,5309,14629063,41,54469,271,67,0,251,53,181,103,148457,127,49463,81611,541,577,0,167,859,0,47,1181,0,71,53,223,67,419,0,0,163181,59,61,0,0,97,37,173,2513123,27286643,149,103,19333,1049,43,151,89,63587,449,15282737,37,293,61,3989,31880531,757,467,101,423389,27271,6991,45281,41,109,1151,28181,7407299,4903,331,1596071,751,139,199,9769,627197,158759,311,39733,1249,0,2861,113,79,147881,877,37,251,59,191,61,2207,160499,1277,409,557,4993,97,421,0,43,347,3463,0,3853,821,83,59,61,7937,1637,463787,6287,41]),
  (160,48186815362225632199,804,809,[47,269,0,85685543,977,0,97,0,59,1187,491,0,67,652189,89,103,41,1693,739,3067,0,43933,853,37,223,701,487,83,43,0,383371,0,353,18973,18719,0,62981,336989,40949,41,43,179,22391,3499,547,877133,103,1459,239,0,263,20509,67,12113,41,2110519,139,37,128521457,53,397,1283,17011,241,59,8707,812633,11126083,463,1307,131,4398011,4093,9839,67,1389917,0,19973,41,79,839,12487,5507,1489,47,61,0,4963349,0,3739,37,41,4933,359,0,109,557,0,392519,281,58477,37,599,101,79,71,3023,2003,10079,3715853,1723,127,185063,167,67,443,41,0,100361,983,43,3407,61,89,318181,151,2749,45729869,109,83,631,20899,0,173,0,0,7193,37,439,255371,1021,53,20124581,56479,139,2633,401,883,5387,163,0,1399,4219,181,13781,73,367,59,4222399,53,23561,47,0,0,223,491,137,1669,750803,36500027,3730147,823,71,1289,2730181,331,67,79,0,2553917,1613,1163,83,10091,8209,757,139,521,72253,173,43,127,53,3733,7727,337,37,2239,73,61,1733,863,4091071,1268233,911,37,41,89,83,59,542837,5419,503,107,71,0,97,2269,347,151,311,1117,70997,28439,1049,79,127,5101,223,22541,2237,132199,173267,1229,4583,4999,67,74496361,1913,619,349,6323]),
  (161,128155882324029126377,811,813,[564163,43,10103,211,123953,233,173,113,13469,701,137,72109,1811,79,0,563,67,61,173110277,5581,37123,47,2693,151,887,0,53,103,359,894211,1459,131,109,0,0,401,37,0,370169,8821,39163,0,0,59,114757,41,1979,2381,15797,0,137,163,43,397,2857,257,65123,0,673,53,89,59,1439,181,47,127,6271,1229,0,83,383,199,61,1063,32323,41213,0,67,813931,47,43,73,0,744767,0,251,8241901,107,26417,229,103,149,61,73867,613,0,71,530129,7577,5023,64187,856021,101,20903,0,47,2609,79,0,361463,0,16631,139,89,13873,67,43,181,353,83,103,521,0,757,53,0,499,157,4091,0,109,17797099,41,1873,137,1097,1914769,37,3457,6473,1511,5039,89,739,307,3023,569,0,15339361,3061,223,0,59,4493,1217,79,41,1117,919,37,2814233,373,0,47,449,101,327889,41227237,59,1871,41,293149,37,53,126107,4663,104183,2131,144779,0,0,149,487,167,239671,0,2411,326563,311,0,37,1201,41,66337,89,83,139,2903,366193,163,474499,28393,118901,5443,823,37,4931,41,151,121351,43,277,379,2443789,173,239,223,6619,3637,15349,53,30649,178361,35081,187907,557,37,104513,166679,109,15161,41,2027,137453,1867,47,10979,691,183203,139,643,2063,37337,14234641,97]),
  (162,37000050532982734598617,815,819,[71030581,109,503,101,3169,285283,520213,2273,7691,67,181,18119,53,571,37,421,239,577,491,89,79,507401,253751,97,3793,211,790333,59,37,151,43,313,322999,4967,3307,293,71,73,382069,2498893,30372113,47,59,271,2293,317,3895117,1088611,269,677,32749,751,41,607,61,2309,472709,193,30203881,24917,73,53,0,401,5703713,90397,101,93281,1034167,1229,6637,4787,103,433813,41,2482097,53,449,9539,2579,3083,37,116679293,458987,1427,223,463,239,331,43,37,5333,1361,199,1163,101,89,107,617,127,1669,26003,92356001,43,11028601,13259,61,0,2903,53,83,5323,47,0,21559,0,9749,191,1777,0,36481561,652087,41,16488341,139,37,0,0,613507,43,277,0,823,347,103,83,109,79,1567,127,317,0,2703941,1699,421,43,6417457,92033,167261,37,41,59,211,137,67,223,868741,23146931,5737,53,7517,101,84967,79,1201,241,122263,0,139,73,43,0,7331,0,721481,2423,883,191,4317667,0,1709,59743,487,78919,37,257,2389,59,367,596669,28181,337,0,73,163,67,0,36293,3407,47,9960157,839,3989,0,6661,0,11731,1481,0,43,9973,11206759,67,1433,11311,3019,3023,5260243,275573,0,1009,2393,53,43,90239,547,1193,222877,2969,37,193,383,131,79,137,109,93523,911,59,251,197,47,19988671,50291,1931,192043,0,0,3167,739])
]
private def gaps_18 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (163,87953146031629255873,820,823,[59,0,1538851,109,149,43,8712713,3572927363,0,37,73,719,349,71,0,35533,45861929,397,5639,1907,317,43,10771,11399,41,30817,151,1223,251,557,6170713,73907,347,131,36809,1697389,41,2111,47,59,0,61,197,582319,479,0,331,43,79,0,443,1790059,163,0,0,25577,8627,55469,61,41,1153,1571,4177,757,181,47,37,1843511,21751,211,0,18128329,283,22279,53,9629,37,398473,71,47,647,1621,60755743,127,43,521,239,0,3727,439,59,193,0,223337,79,149,241,41,371131,67,8839,113,101,97,503,359,0,191,9949,41,509,142271,179,11630867,167,151,1279,79,27982849,181,1721,73,71,30029,4157,83,2161141,907,0,0,1777,7507,1427,37,449,5839,631,431,43,0,53,9901,1811,1481,311,71,0,3547,41,5347,1319,193,47,12961717,20548141,1049,659,21603431,356219,17489,67,2237,107209,383,0,0,191,37,2179,139,307,137737,2333,463,0,3042059,43,2153,21308543,661,10273,13339,3191,41,797,3463,71,53,3730033,73,607,79,131,97,101,8297,223,115117,709,256889,1283,0,643,109,433,1783,61,9738359,90697,281,139,269,1663,2545343,43,59,89,13397,4423,0,197,101,107,61,2557,43589963,17921,667649,181,1747,1667,149,199,37,47,79,127,1367,5323,43,1506091,521,283,0,37,41,1549,4651]),
  (164,37700314385489916706517,826,830,[37,41,59,6521,1187,43,173,424003,137,53,67,887,40093,37,1571,321617,0,19531,0,43,4951,311,59,0,269,313,294241,26293,1559,1931,439,0,139,67,4483,33199,2141617,10663,1833677,251263,59243,10139,53,83,74699,241,0,307,79,0,107,16993,7703,113,12853,43,53639,163993,0,101,137369,8009,1429,41,131,6263,227,37,2753,79,257,61,59,353,3347,709,41,1747,223,450949,29599,107,197,643,1553,47,157,113,211,6826007,67,73,71909,2441,2141,43,0,9349,33353,199,45763,35573,37,5197,179,7331,172681,53,0,367,593,2411,61,0,29942531,1391029,37,73,1213,1572419,241,83,97,25841,43,521,239,457,811,919,59,40471,9029,347,161093,67,167,16519,5081,293,0,193,41,379459,67103,0,0,149,107,0,151,97,2221,283,10529,41,206299,53,28211,139,0,997,47,43,173,59,3018329,61,229,5666621,1426543,10993,37,105277,89,271,359,397,0,673,107,0,37,59,691,157,845459,61,131,84631,251,87517,41,1287467,70141,409,71,94951,1293961,191,2339,139,89,43,47,53,0,72109,285199,13807,433,516811,311,15139,1151,5683,491,179,41,509,47,137,1404933931,8537,0,4919,4337,8893,13883,479,21739,49669,389,22943,218083,10194337,11897,281,15331,347,37,401,8846753,0,310883,487,1150783,101,14561,647,15227]),
  (165,36000345495017075162093,833,838,[26737,151,643,41047,61,10407511,3709,41,2371,27500647,95393,0,523,20407,66509,675643,223,285287,79,33601,41,37,47,0,1193,0,43,3576829,541,8161,78203,2029,1669,59,113,11117,139,1129,53,1039,73,208387,31039,79,97,101,37,2549,1964033,67,288413,156799,37309,227,773,4861,41,457,2075779,211,107,10861,83,27912707,367,15401,43,47,31123,71,89,317,4305583,2617,103,80933,0,37,2458843,39355717,61,4933,0,149,53,1699,59,2661413,349,952957,79,0,167,987259463,151,2161,1021,1481,277,897053,0,1427,113,17449,839,43,7643,103,14613323,46171,132157,1447,4957,37,53393399,397,0,1181,283,7933,701,61,474769,127,829,47,211,0,89,3373,42461,1069,761,67,0,4099,101,0,389,44773,83,5262757,137,19379,0,37,0,0,0,1571,229,47,173,0,733,37,41,241,59,0,127,97,9907,233,44797,1321633,47,0,317,257,479593,67,61,4283701,149,1663,7109,0,521,1205173,7307,20441,53,5801,2663,131,271,0,33797,107,37,619,310693,61,1619,491,181,577,43,5479,1831,11349259,14461,0,1201,89,41,17167,1511,47,0,16583747,0,3499,0,1493,2699,557,1033,157,443,109,0,1489,1567,0,37,137,131,6353,24407,0,604603,263,151,179,0,11969,11671987,127,47,683,191,71,376199,941,41,167,1049,61,358691,12477919]),
  (166,39753026000841430736202739,840,845,[67,211,217457,5261,50536841,177979,0,149,26763749,27397,6863,0,59,1163,15767,107,53,21059,167,197,0,7027,139,34651,109,2011,0,170371,8269,1097,389,239,359,5563,43,2141,0,73,35771,251,4891457,10309919,6123629,325513,2851,62129,5881,101,241,71,9491,73483,71837,168331,37,41,137,89,337,6287,0,47,1511,53,0,59,179,181,220279,1237,1033,683323,14784233,3557,257,0,47,1693,0,0,21997,67,0,223,59,79,0,0,61121,421,73709,103,8783,0,1741,83,523,41,18899,93761,4127,0,43,239,0,809,73,47,18749,18413,1787,1777,6547,37,43,367,467,0,263,71,113,61,103,36151,277,37,3881,0,12171539,53,4153,0,219409,9007,0,10651,34351,0,61,193,67,101,149,41,97,37,89273,139,3559,937841,409,0,257,0,3041,0,79,829,0,53,47,17669,38167,2659,10957,436831,1553,83,41,431,5309,351061,101,22093,179,953,43,37,2551,79,0,210097,1717043,499,447427,17093,113,109,887,283,20183,203011,0,73,509,4253,199657,0,30858241,347,89521,4211,71,157,47,41,926111,277,4517,0,53,619,0,0,127,5051,41,83,457,89,419,109,9931,37,198851,151,53,104681,3331,179,3525167,97,47,101,229,0,2365607,0,244669,0,0,83,769,59,71,227,47,14759]),
  (167,77371252474330921813868321,850,854,[241651,43,1567,1877,0,67,53,48136511,438479,72763,131,1787,613,1179499,103,43,39175613,173,18322663,0,137,83,0,397,233,809,179,61,7703,57373,37,47,873043,6551,837923,149,52381799,127,0,239,1083983,37,673,0,103,67,467,79,97,401,101,0,41,71,12619,0,59,389,159311,983,7433,565463,137,191,109,37,2113,0,36847,463,599,587,1667,863,151,59,12289,0,521809,87833,89,43,337,0,61,991,0,0,53,47,0,12757,13691,7717,941,0,71,617,83,37,997,1181,320153,6091,61,53,4229,67,37,60763,193147,3063443,40627,211,331,4423,0,71,5639,43003,379,38903,73,197,157,821,199,49585847,67,9859,883,109,47,283,1741,43,17974373,0,906331,97,41,16433,6277,1471,50767,71843,353,137,91297,2311,2131573,193,471509,0,0,53,0,143729,18287,0,0,479,5903,3359,47,24659,827,41,151,73,5279,146603,277,571,149,43,10487,0,173,41,154613,541,59,967,0,7933,3023,53,0,89,163,2861,67,719,79,3037,0,3965723,61,1997,5419,43,113,727,103,47,55633,8059,19433,1973,29633,5147,15792613,8269,43,776627,227,1678381,4357,6991,79,157,3659,29680139,2579,18344873,83,0,0,10499,109,431,0,53,103,691,381019,59,0,43,41,2179,89,4454407,1481,197,139,47,41687,743,0,241,67,41,311,1229,99191]),
  (168,36000227307829928930077,859,863,[43,4723,101,43577,47,4517,78941,877,189407,37,145423,41983,0,0,617,59,632747,22907,61,613807,79,67,37,0,0,0,0,139,43,0,563,97,883,2689,137,30677,107,881,53,4637,3163,229,0,0,85760287,72019,47,607,19531,103,21454441,41,61,37,223,89,0,32159,3719,2549,2197781,419,0,1579,41,43,59,317,142049,167,1213,109,0,47,3371,2050459,241,863,27653,643,67,103,136691,0,124574269,197,0,71,53,47,83,0,131,2081,443,769,1319,113,20212531,491,59,43,73,24469,2091389,0,1019,1350367,61,1181,229,220757,0,257,991,8693,47,97,2843,53,37,9883,50789,263,13721,61,166703,13627,71,487,9733,3319,107,0,3701,53,0,89,367,68791,4093,61436161,605413,181,727,0,277,73,173,0,71,211,0,149,0,43,143716897,0,997,137,31391,67,0,317,61,1409,461,0,35083,53,533777,73,109,251,59,103,0,1831,37,52379,0,2557,389773,120490141,397303,401,179,2971,2309,83459,419,37,6521,89,983,4813,0,156641,151,8011,0,0,61547,163,10781,47,374159,0,93407,499,6073,177811,37,389,41,69933499,3767,5741,53,101,479,47,0,61,132257,37,67,241,0,937,12113,281,383,79,43,139,97,103,109,41,0,162359,137,37,149,127,21887807,0,541,647,229,41,10799]),
  (169,4601311025550610228138711,868,874,[0,1301,461,1853263,131,2683,43,18773,79,47303,36313,89,54499,101,8069,32381,41,11969,73,293,85381,661,1987,103,181,443,47,61,839,485081,79,83,37,743,137,2797,21839,149,73,479,8089,131,37,6067,1097,401,34213,14518123,1913,7919,229,849127,569,769,5813,41,3099409,419,0,29333,67,0,2447,173,676649,0,61,37,882779,2081,109,641,2558333,8478653,487,0,97,53,4879547,6761,160203881,7523,563,881,10141,12263,1033,1762933,167,163,53,157,31607,89,373,1627,0,232669,0,47,587599,0,97,41,0,263,31817,101,73,739,11579,127,1889,0,233,113,251,2319901,103,0,61,229,341839,43,0,53,179,41957197,18539,3637,1217,151,0,86132593,37,109,37123,431,593,64019,61,157,41,682009,37,733,25160857,127549,1279,103,79,0,191,59,0,754981,47,18622817,541,137,37549,283,43,0,17851,1327,271,101,0,173,7649,467,2789,53,0,1367,491,71,37,257,8419783,87257,419,47,0,127,877,43,0,59,0,12497,7323577,505321,0,61,2722477,1753,101,5147,37,89,67,41,821,19066577,0,0,658649,373,1030049,6833,191,37,759961,353,2984609,5471,41,73,317,49277,71,54251,79,26080777,127,43,47,1759,367,251467,179,109,53,0,163,63199,389,43,41,47,137,71,67,59,1284293,37,0,61,97,24611,197,19891,57190841]),
  (170,92503546417588590527,877,880,[41,53,99241,1039,0,47,829,9144493,89,239,181,20921,43,37,0,1842289,229,337,73,47,15803,59,701,1093,0,1187,43,394223,1879,463,547,967,137,3925037,0,8423,71,167,67,733,61,96749,283207,3253,103,37,47,109,1058549,43,263,131,859,367,59,4019,0,277,0,4457,47,151,523,43,83,727,8191,37,0,199,317,934981,41,3527,5569,57329,149,4341593,67,1320541,631,8231,109,953,29629,73,509,4133,383,43,47,26731,380207,205097,10501,53,139,97,76339463,37,113,654613,12329,151,59,599,41,0,53,79,173,37,4993,71809,137,89,1597,211,101,89208799,71,163,4363,4561,0,0,2243,331,349,263,311,389,107,79,113,1180891,31561811,83,9139751,29717,1303,54419,1151,16480283,1385861,164743,161141,0,1811,61,239,4485953,1061,137,0,1031,53,67,569,12241,242279,1783,88411,4603,83,293,1087,77141,37,1021,131,41,839,673,3917,1103,31931177,0,59,0,16987,79,0,0,1231,382427,71,97,47,25763,1153,34313,74527,5711527,373,1104767,3673,0,89,107,128599,67,103,37,0,17053,2765093,164257001,43,53,0,41,4441,2657,0,149,37,87613,73,991,16134947,26693,37423,8543,81559,139,61,643,439,7717,71,47,223,1193,59,349,761,73,193,0,0,83,101,941,43,106207,211,41,0,2487431,233,131,199,1493,227,2267])
]
private def gaps_19 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (171,708664733765282327176751,883,886,[2297,139,223,71,269,127,443,43,1061,383,199,3257,307,0,563,37,125269,15497291,516831923,10657,41,113,67601,3911,20327,131,101,37,347,0,89,0,43,67,59,8431,2609,1217,191,0,53,2113,0,776693,41,97,359,0,221021,41579,1009,286043,67,181,449,73,41,83,107,1847,137,431,61,109,36473,47,8389,571,15451,3152627,151,43,0,47599,0,149,47,4847153,79,61,41,0,89,1409,313,3863,59,353,659,409,107,167,67,37,2309,947351,15277,0,1663,29399,137,953,79,587,211,122131,103,0,683,43,71,929,503,316259,67,176207,251,2479027,229,2447,101,41,47,0,43,311,113,93887,439,139,109,48563,41,0,97,61,53,9871,547,135533,1637,59,0,167,911,131,7753,2417,0,0,47,36643,3593,37,1820129,1846171,33529,15091,6691,3109,12073,320539,37,97,47,619,73,2887,10709,281,41,103,509,61,27011,9013,138629,59,0,541,1103,101,479,0,0,53,0,24439,43,107,89,8599,41,263,37,44851,6287,0,53,157,43969,617,1031,41,227,331,1109,83,191,326141,3863309,13397,2801,0,409,36761,181,12854747,4618333,25981909,0,79,37853,0,0,43,701,179,0,1123,73,211,67,8573,421,71,43,1554521,4746667,41,167,89,5927,59,1373,2551,0,37,0,107,73,5501,149,17021,641]),
  (172,77371252469118998209236889,889,894,[9901,181,419,0,128599,571,43,467,43397,109,61,41,0,53,71,37,509,113371,1483,513509,8219,317,383,1531,575591,139,347,491,137,37,199,601,229,4234019,47,2731693,0,27109,90736661,16007,116141,89,263,71549,761,228983,0,563,1675133,83,191,41,251,157,131,337,3469,9413,181,6029,910229,43,37,89878001,1867,1997,97,0,12071,487,101449,691,59,2557,1663,379,0,14563,0,607261,71,113,8941,541,61,43,217489,11941,12301,167,5153,2729,1104959,79,283,103,88523,1021,43,349,14411,107,13267,73,0,39206407,47,151,59,53,457,409,6983,827,0,388313,1789,79,37,0,173,89,757,61,2113,41,0,59,0,251,8317,353,1416851,127,3461,1013,131,677,863,12839753,43,577,0,641,1532287,3739,2213,1327,0,83,47,199,1299791,139,151,269,373,14149,9623,55163,53,2551,1093,149,59,37,47,191,7898291,154373,0,101,73,127,173,41,751,109,89,1511,593,2531,2447479,359,887,67,37,44851,19333,41597,569,71,19199533,79,0,53,47,50529293,421,0,157,37,0,227,41,49451,0,223,89,951787,31081,2741,0,109,199,6959,2129,15383,73,317,59,43,0,19507,0,4801,0,0,631,2719,67,929,8149789,5581,0,37,2619229,107,0,39089,47,41,139,79,53,1103,743,0,647,0,3361,2337949,6887821,1009651,277,47,2237,2663,61,37,131,0,43,201787,5408719,2707,443]),
  (173,77371252463983183081811801,897,904,[29297,3209,601,823,83,9623,37,587,73,409,124781,137,86389,566759,469753,727,1153,617,37,59,34513,673,27760631,0,71,109,11497,97,43,2017,179,6007,0,0,41,383,313,779993,0,1721,661,53,0,211859,199,71983,71,89,0,279847,2551,0,5197,59,4957,35447,97,11047,53,0,0,24429733,443,277,116993,99391,24223,0,6235909,4417397,2333,59,73,2273,167,47059,353,103,47,263,719,211,127,0,1579,0,677,384493951,239,53,109,43,181,433,13978313,251,1069,67,461,547,3109,130619,6151,761,155693,0,94847,47,389,103,571,71,22381,18131,71777,151,79,7039001,37,1637,6247,113,191,1201,59,9161,2687,463,197,7459,9719,313,10399,271,139,53849,3613,1181,1759,0,61,163,397,5153,43,0,3167,41,157,6709,34217,37,302909,71,101,53,451987,797,0,1019,442843,127,7549,293,73,199,487,135119,1237,107,87251,998429,14407,103,7737487,37,2176997,49139,227,0,499,61,0,431,89,79309,41,55487,1979,347,379,28817,0,163,2531,47,336397,3449,47868649,303049,41,157,883,107,269,149,103,0,2804509,33413,37,0,0,43,105875719,3617,243809,9643,1627,59,137,0,139,907,41,47353,43,111491,113,1423,673,167,0,211543,73,83,277,188941,2579,307,47,131,359,233,71,277429,37,0,1742527,227,337,101,149,0,449,47,61,37,151,1160167,317,1511,1139539,113,41,257,79]),
  (174,130711609885843774703,907,911,[1877,317,61,1019,37,2633,2857,83,294829,17659,43,34141,12241,41,271,12487,4397,2731,89,17509,197,645647,263,331,41,127363,353,79,5483,53,618971,4363,0,257,77909437,1312523,43,1123,431,311,37,15349,17683,113,14323,53,101,1319,1109,32381,43,67,227,523,375779,367,12789037,233,1601,167,30439447,389,2851,937,97,563,409,5087,118633,121965971,1064813,107,0,61,101,319027,381911,73,2551,71,0,0,1489,151,277,43,45673,401,23926561,373,103,599,2239,5527,530897,37,44364121,1223,41,90907,212999,181,268721,37,107,83,3733,67,109,281,293149,59,6164537,0,1831,3467,223,349,3251,227,5309,73,79,41,7919,47,449,233,108401,37,479,0,158747,7573939,307,0,41,826363,11131,47,157,53,0,0,3088081,347,12301,127,131,149,2920013,150131,929,955919,2791,43,439,0,14723,4583,18253,41051,41,947,37,4211,78593,71,0,1049,61,1151,1283042359,79,45293,67,0,53,37,337,6093287,113,283,47,263,16682959,4421,59,152147,61,18133,229,883,2411,67,149,2370703,179,653,313,53197,1657,41,277003,10885373,631,107,43,547,712711,37,3313,571,73,97,9337,2663,769,0,619,467213,2971,2099,152423,5392577,47,5360977,1666351,991,307,8831,6469,37,1013,83,0,191,18341,2904571,59,0,79,773,43,0,9199,839,2985991,103,113,41,6007,139,4931,228539,47,37406417,37967,421,1087,0,31741,263]),
  (175,475135024904107611376237,917,924,[131,0,2683,0,39409,26053,0,191,59,79,2591,829,2333,7151,151,89,1747,71,83,67,43,233,0,57367,73721,5281,167,439,41,281,53,545939,107,73,47,45779,199,61,0,3719,661,34405307,11503,0,37,83,59,1697,157,47,0,193,41,7331,10223,38884133,0,249229,379,6327359,43,114430123,59,857,113,7019,37,367,313,2741,25318591,37117,0,937,241,1145831,167,0,1912499,0,67,71,79,103,3019,0,571,43,41,1217,47,0,1712149,383,83,0,199,73,59,41,337,271,197,449,97,691,1266080507,12967,3049,101,127,3229,109,125221,433,0,479,1583,277,11559901,2579,5743,67,149,41,7949,239,2749,107,818561,317,859,2707,4003861,97,47,0,43,149027,227,67,307,28319,37,180179,103,0,61,80039,0,59,3975463,151,181,1663,1931,257,37363,49297,278060989,9377,10889,569,349,197,7489,43,8233,1321,113,149,0,977,508903,2887,41,229,47,37,63467,0,0,13337,67,126019,0,0,15497,331,211,3407,71,53,0,5003,431,23873,83,4125553,0,281,3673,37,101,43,61,0,0,227,179,37,41,5477,0,1601,8161,0,1783,0,97,23747,59,216071,1971479,193,127,15797,551297,101,2063,37,8065133,163,31193,46513693,41,3301,53,0,61,2593,151,613,751,11059,19285397,47,5512537,5273,223,74891,50077,21871,307903,43,51539,457,107,89,709,0,251,4266629,127,271]),
  (176,169206313037524085550011021,927,931,[53,113041,41,211,101,677,601,3803,271,1129,3644129,14670731,41,53,47,367,379,0,46751,1987,1103,661,357653,89501,89,14431567,61,149,47287,101869,187009,2021651,43,1487,37,52924373,18697639,7369477,0,41,227,42793,113,73,49927373,25959911,43,0,59,53,173,742307,733,4909,2477,7517,27031,37,47,293,1291799,1223119,83,3767,4243,397,421,101,3851,251143,757,269,103,43,63389,47,317,0,533971,439,467,89,2510731,1788613,1181,61,122663,383,67,83,63689,37,1123,11935951,324301,22621,4547,4793,101,4831,0,563,59,13763,23417,653,7583,227,0,8563,0,6263,41,0,47,15755171,382427,97,32265599,2269,6449431,401,37,137,0,41,409,311,130284239,211,0,443,3160919,103,8803,59,20483,401407,0,131,0,47,1831,87977,491,0,233,0,43,281,1755877,73,2335187,59,449,71,61,11827,101,5134331,53,3107249,89,109,8423,663881,13577,593,79,317,0,6659,431,1021,73,19433,21812737,0,0,181,2069,193,252761,1472959,127,47,67,14956507,375457,59,37,191,167,163,197,109,1013,353,0,80317,209189,41,0,0,971,77171,67,1277,0,2943137,4673,61,1873,1019,3041,509,79,419,1982639,157,467,7789,547,54583,0,37,41,1031,0,2371,0,92467,101477,179,433,293,83,300869,79,53,0,0,56773,139,0,379,102437,61,101,32063,107,409,199,0,4877,739,53,103,289019,219217,659,5175343,41,833201,71]),
  (177,361023337029651191344064387,934,938,[3794753,25841,1571,59,6522931,0,1597,113,47,229,6637,116341,83,1193,41221,37,1801,97,613,739,0,2377,2099,0,131,47,1657,10007,67,89,653,10321,73,71,293,26392679,428683,0,83,79,13316783,59,1609,309707,43,1433,14551,654727,0,37,41,17183,0,1917563,307,0,0,53,223,282677,2549,59,3919,181,9253243,79,127,283,619,109,167,67,971,37,2089,241,1123,97,13457137,503,4178399,2221,158341,1109,86627771,37,43,337,7393,1039,151,6664831,0,1361,14979791,523,157,47,72091,43,12293173,631,829,1481,0,0,367,127,97,46817,8053921,195341,401,89,239,521,0,41,83,673,0,61,137,263,139,5471,4831,41,769,550441,27583,67,587,0,23909,1297,12973,53,61,47,37,317,2309,1867,677,157,383,131,134807,113,20507,449411,76159,59,37,0,13249,193388551,9767,3221,0,269,0,75511,137,71714413,43,0,73,173,617,0,857,86137,21851,9719,0,743,61,641,3911,853,0,107,47,0,1328101,71,26912629,571,7248377,41,3527,331,83,463,0,419,0,0,64591,0,101,144773,7643,227,0,149,34919,37,179,149057,20903,67,0,0,43,0,1399,1373,37,4442953,241,127,59,211,9901,0,71,311,61,20572729,2341,421,53,33918589,1607,5735857,137437,0,823,53283193,37,83,3359,193,0,0,107,1993,30431,53,1151,251,25741,97,1049,79,239,59,0,103,8747,179,1229,15377,4673,353,83,109,1181,467,461,521,2275103]),
  (178,4591958808448499496305287,943,949,[15881,6359,193,149,223,53,257,41611,163697,541,641,67,59,167,1361,43,89,71,107,47,15439,137,467,449,1277,139,163,75017,17229301,59,103,23371,0,67,61,537611,73,0,2464831,1483,17881,6959,247451,179,0,6577,79,0,151,1321,2819,1471,233,43,0,44059,4895591,109,0,37,423083,97169,617,29462987,2063,0,1430887,53,4933,223,67,179099,911,163,41,176419,21701,7369,61027,739,71,37,0,113,3119,11491,119069,877,103,43,2237,127,37,101,89,827,45767,727,281,41,34301,71,0,0,3442409,433,31771,1409,593,769,241,1009,107,37,79,59,157,907,7933,233,607,61,1789,19489,101,5227,11257,0,227,43,67,2447,111467,59,83,39043,149,41,857,61,2983021,277,43,73,137,1423,337,53,89,37,41,139,401,1993,0,21931199,5639,23360087,37,47,12830029,1217,539881,467,4931,0,0,373,59,81953,541,1237,163,3428497,2296117,193,2531,2957,0,967,269429,149,43,51421,103,151,15137,113,79,109,47,97,211,13062949,0,37,14779,61,227,0,0,0,659,47,223,178793,26335937,251,188281,127,3037,71,53,41,3001,1019,149297,3853,97,66821,216233,43,6017629,59,41,49409,69827,307,37,137,131,1291,151,71,47,0,79,5647,449663,457,397,95483,0,263,47407,107,53,797,0,347,599,37,283,61,3191,181,109,89,23887,229,79,43,566701,1508417,317,1663])
]
private def gaps_20 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (179,199890572137560908423,953,956,[199,233,43,1499,41,283,25301,1049,271,863,89,1907,0,16574893,641,0,106363,41,5683,309007,83,173,202777,103,673,179579,503,71,1279,0,40099,3659,0,107,179,0,1567,811,541,67,227089,1752643,1409,78229,8179,83,281,2909,73,112643,677,139,1559,797,41,126223,197,163,2399,113,1663,0,34761457,190543,101,0,227,5527,701,71,79,1291,353,691,53,0,647,59,41,67,63331,43,2671,47,98021747,270659,23549,61,671269,271,41,71,43,0,83,107,20333,109,8437901,408431,7866091,0,241,1033,193841,733,1009,257,2251,223,127,63667,191,73,128413,64679,977,103,7621,7321,37,195077,7349,0,53,0,155773,47,97,0,3361,113,269,367,109,0,0,71,50767,661,50734973,205783,0,229,53987,37,1187,54497,1035043,727,1091,127,167,653,11383,0,37,47,26861,0,73,0,239,108821,113,269923,569,359,0,4657,59,47,5647,53,2381,89,43,383,37,139,0,51583019,173,317,15551,59999,1259,0,4021,151,1229,547,3779,7028137,15373,34721,251,83,25073,61,71,479,19368787,617,2207,4987,1051,227,104551,3307,1423,103,1153,43,4937791,0,317777,79,1381,373,37,71,115363,5101,3041,0,76259,191,0,0,157,0,44777,883,53,76949,61,43,47,41,0,587,1811,223,97,823,0,10799,101,26861053,241,0,179,167,89,47,271,2333,0,0,313,77687,4470413,67,1303,41,478573,53,310117,22157,83]),
  (180,77371252462661037114474313,959,961,[4139,127,71,59,251,26866199,12970987,1733,41,163613,0,73,22349,0,953,293,43793,114016157,5059,181,4409,97,331,71,43,937,84127,271,2131,859,677,467,911,103,47,12251,197,5023,0,113,409,223,6053,5227,37,70841,46179647,14843,3931,21997,67,1901,557,3541,6151,37,0,401,301141,359,21977,53,263,43,521,1039,71,8923,41,79,164911,24121,1812439,73351,73,83,0,0,4600061,97,2753,461,319321,149,1993,157,21577,0,1973,599,47,59,81253247,61,53,79,713407,12527,73,457,6221,0,43,15701971,0,41,3449,113,97,2137,84199,61,37,653,179,347,127,757,349,1471,82674860502989,1019,1291,207671,2573003,823,37,6163,43,859561,149,0,1777,22146491,157,2069,541,186119,0,523,353,683,263,4793,41,137,257,0,955277,16680793,172127,109,71,23192473,1693,103,7307,37,4051,0,5829911,756629,47,277,59,73,110581,61,107,143699,167,151,6047,89,761,269,67,1256891,47,0,37,43,25679,53966197,4787,181,311,659,92143,0,173,3221,0,421,41,3571,95441,419,1801,59,367,1987,229,83,1192141,0,61,701669,1361431,67518233,4871,163,4128119,388099,3701,0,37,79,0,1201,0,59,43,167,16091,144931,0,37,1423,14134291,89,10149257,0,41,73,127,239,107,2221,45077,3547,27437,53,13877,0,173,45553,223,491,191,463,0,47,839,2707,109,677405143,281,59,2713,53,269,1225129,1951,0,37,71,47,151,499957,206639,41,19121,127,59]),
  (181,227021551027737529987065469,967,970,[239,283,45131,343219,71,11190077,61,40277,0,28283,101,43,15809,89,1153,3463099,314401,43615777,91291,827,211,53,42157,137,66271,21737,115657,61,223,103,541,8737,446333,5179,234161,7411,160711,53,1571,8783609,10301,2273,397,433,157,27031,311,7907,71,197,63247,43,73,3529,29299939,13819121,365251,457,107,47,0,67,797,0,61,97,2120753,35089,0,127,1514423,71,53,191,47,101,0,739,79,7518525291457,593,0,389,13633,463,0,61,14767,379,1393957,37,6379,359,229,58061,380843,43,1439,0,89,73,2767,67,102203,169319,25793,6823,43,2393,1237,15889,49253,193,41,3449,507029,353053,47,109,491,53,37,67,619,6661,83,1223,9721,95311,31013,257,33311,37,419,421,821,271,409,859,2285677,0,157,0,1709,982273,43,1151,79,317,137,41,967,83,3936103,118669,4007,4271,1619,0,0,199,251,0,192557,41,20707,263,73,68942767,601,0,53,46136729,881,218941,163,7043,491489,114913,70979,49103,0,71,149,1051,117959,53,0,919,173,107,659,1877,16339,1215779,495983,1933,487,12253,0,101,457,281,359,631,37,761,179,4507,27583,0,0,1039,167,7537,297719,47681,5107,34841,211,2269,109,53609,1213,2887,79,347,864151,67,39703,41,0,22993,193,133669,229,1087,135671,37,4391,80911,311,41,1109,10111,0,97,15199,263,47,0,16840573,0,43,109,61,103,523219,37,12511,557,151,89,1013,167,641,0,42663311,2003,53,1879,1979,9491,149,97,41,14586469,883]),
  (182,604462916099961329403989,972,974,[71023,71,10597,2063,1087,79,131,0,607,525529,139,67,103,223,65371,137,217691,739,61,47,193,33403,313,14779,541,10867,173,157999,43,2113,527599,2917,0,0,41,0,2017,61,419,46499,44269,73,10499,17839,1709,1399,97,59,167,47,3251,7729487,21787,79,367,101,37,31678039,127,41,0,0,211,1627,47,0,71,839,181,1109,3677,757,81523873,0,61,229,79,37,0,12589,43,193,157,373,7283,750151,71,2485187,251,0,298159,1847,89,449,53,19489,41,227,571,18253,4934651,269,503,59,1307,691931,1157159,1733,0,0,1097,107,0,37,569,1777,353,359,45127,313,43,12527,2137,478014683,37,79,53,43063,257,3448681,151,61,0,41,67,47,18842491,599,1013,59,0,1979,59611,83,137,53,107,3533,233,89,109,3137,0,71,2333,457,57047,67,8243,271,43,199,1879,331,0,320839,251,0,5676467,2003,44449,103,19963,1201,0,347,127,53,3163,0,101,47,181,2621,2341,269,41,1741,43,0,0,6907,163,487741,20468011,45827,37,773,2347,179,10639,191,149,821,0,1549081,1229,61,131,52051,0,4523,977,59,683,197,66377,67,521,3469,223,0,56807,41,139,11483,350711,97,37,157,89,13537,13779793,711583,5153437,0,4987,0,47,11617597,1117177,0,53,691,61,5717,0,4871,277,6521,37,586349,4637,0,0,127,211,769,33289,7727,0,41,71,0,61,641,6551,0,17351,11093,73,151,101,1123,0,523,571,2719,10303]),
  (183,37000181415112909930879,978,986,[43,499,176459,73,113,7309,21323,3482147,283,37,563,53,4019,107,12239,42853,191,43,89,61,32941,23767,149,619,41,248509,0,5387,1451,23561,181,379,7853,47,0,137,809,346627,229,277,163,131,41179,113,15083,139591,43,71,37,123269,5665903,194899,0,151967,127,17551,109,5519,37,97,87103,443,41,2402039,1657,5261,77359,97397,223,149,0,9011,79,857,2531,41,47,45377,832063,63389,53,547,67,14629,3323,373,74311,50119,59,789847,109,11699,37,211,79,12157,314263,18251,83,0,90947,199,389,1013,1129,691,9298747,3597197,307,383,71,1259,0,797,945949,353,2011,89891,701,172423,269,43,0,37,53,157,127781,2795887,25673,71,359,61,1423,101,16987,0,3187,163,0,0,27271,4783,0,1327,113,911,601,0,41,6066383,818723,0,1602529,103,0,0,179,6870377,203909,37,199,73,0,101,557,79,2371,449,61,127,9241,193,31139,647,1609,293,107,7687,0,37,6041303,0,283,90901,103,41,479,9583081,109,971,761,19553,433,59,71,233,457,173,5639,98473,43,137,47,67,277,317,2153,127,434719,0,107,41,139,1279,43,1301,31567,154157,375059,0,77719,157,0,53,28817,61,907,257,1109,13297,1543,73,206639,1307,71971,89,97,151,0,0,8537983,124459,61,56479,67,311,47,2029,0,41,1103,173,4253567,43,109,53,101,643,28837,431,0,37,47,41,1960771,13187,0,31069,38167,0,197,5279,349,83,337,887,42409,107,2803,45779,5233,131,43,103,37]),
  (184,512233338030056680994432863,990,997,[349,37,1223,149,23189,0,2131,1197649,1258141,41,1487,43,82213213,67,71,103,59,0,89,16103,281,3116549,199,37,43,181,5237,47,32369,683,50231,92179,6283447,113,37,221831,213791,0,61,229,3617,47,0,812443,41,53,307,317,107,271,263,173,101,67,191,223,443,0,61,0,8329,73,461,43,1462861,151,1867,7057139,137,6893933,937,47,3331,67,56359,295751,9803,1051,1123,179,0,2591,601,73,5657,1265081,79,487,11119,83,37,941,230863,563,0,8796961,163,111109,89,1322171,467228261,1319,4519,131,97,0,281,13721,0,7098677,0,38153,67,47,2364833,8255903,1933,3413,241,41,83089,34961,0,37,109,53,419,387577,439,0,41,139,773,0,113,3259,911,593,643,233,0,43,53,59,101,0,0,587,331,0,180503,997,0,0,130027,439766429,2665007,79,109,167,4943,859,0,83,365333,71,1163,41,37,47,1013,2699,0,1553,67,12757,0,431,155087,59,113149,89,18169,227,21448457,149,131,1987,11584169,278491,0,769,2153,0,241,137,73,41,4481,59,359,85513,8373487,12659,199,5975257,101,61,3167,173,2789,107,233,1153,124139,47,83,257561,33053,32309,44279,0,11027,53,0,0,61,109,37,2333,3583,191,313,1031,59,0,641,11052347,103,1831,1087,2521,53,317,47389,0,19183,107,127,43,53269,157,4219,283,0,0,97,1499,0,67,47,12907,43,37,139,3491,89,7949,277,983,63841,5059,0,41,227497,1973,269,56167,149,30557,79,281]),
  (185,622337118707239085237867807,1000,1005,[3746983,37,97,373,139,79,532687,1180847,47,103,1693,59,181,163,20479,7411,349,113,51797,25801,13337,8329,107,0,0,587,1777,0,89,313,167,251,643,0,239,0,37,4919,211,73,83,479,41,359,36229,131,0,3593,53,11593,461,569,9511,0,47,173,1171,228853,0,1229,37,0,157,1613,101,19717,43,0,99017,0,116009,1823,12119,50417,61,0,1091,67,3119,4523,0,5689,11681,41,1733,47,0,1201,59,131,71,8590889,3604907,964283,7109,97,37,101,67,4165361,1283,4999,21143,1824269,2689,15744899,96414397,229,41,2273,2459,71,653,521357,0,5671403,37313,809,233,83,373,0,59,293,0,2069,35401,79,311,53,73,61,381481,167,139,941,409,1053971,1291,59,37,47,241,4283,2089,269,267049,1453,61,227,491,79,71,97,0,174467,41,157,43,6857,173,386611,89,30319,131,1571,2713,103,47,0,197,463,37,5431,59,14246359,1093,0,0,181,257399,137,6833107,563,0,61,0,479,0,109,3049,89,0,727,509,11987,1087,37,45989,67,127,613,13513,431,292601,157,120607,72103,37,5394569,5021,47,1123,18694703,1747,5348423,0,0,107,10461263,92489,311,43,79,337,53,47,307,1669,269,3253,59,151,349,159869,0,661,0,193,61261,937,6946273,71,73,0,149,699791,0,83,0,0,7749493,766049,769,21011,107,1579,5107,41,136217,4373443,67,109597,1699,43,73,1511,23447,0,1489,41,1583,79,89,0,53,37,55663,470021,439,257,101,67,487,59]),
  (186,172233338035661427996026473,1011,1018,[757,601,379,4639,94536217,67,211,397,97,103,173,43,12541,271,47,77390741,61,0,859,9397,149,1367,0,37,911,73,53,79,51683,409,26863,1297,12757,727,149399,41011,37,59,387749,435619,0,239,89,47,53479,71,7547,6121,2003999,331,297779,36985441,19463,709,1871,0,47,53,307,127,1064411,491,233,298213,0,0,71,37,1486117,89,71479,61,1319,18915439,157,349,0,449,1399319,179,3037,0,163,151,41,257,59,166476493,73,0,692149,33525299,3769,113,97,22853,79,41,47,7703,199,503,26210479,0,53,205463,61,133183,14503,33808891,83,1283,0,43,739,5309,1583,0,5351,1163,112087,53,283,28837,157,97,3307,0,67,29118367,47,107,317,0,37,73,0,41,101,83,10294783,52379,69337,251,181,0,193,643,79,167,67,9909499,0,409,443,43,53,149,8019397,223,73,3457,732287,59,139,41,1318073,1459,113,173,101,109,4721,0,821,434989,12909427,0,14387,367453,1063,21787,719,0,304417,37441,4919,67,20807,1598581,35327,37,6449071,229,17191,0,131,3081643,59,41,100801,5867,4889377,37,541,89,613,1031,43,0,67,0,0,377737,373,20159443,83,97,16073,253081,251,0,79,858997,53,61,16339,0,1201,103,47,269,6113,2411,43,2927,132181213,147629,109,1621,733,4129,77347,0,257,0,1140281,179,43,137,22639,59,311,313909,30313,121559,87911,1171,12911,503,0,47,239,270791,7993,71,263,293,3907,113,53,73,7127,463,1669,41,233,487,467,0,271499,619,4238833,169591])
]
private def gaps_21 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (187,531506722032495269637700891,1026,1029,[241,47,101,8039,53,773,563,2293,1453,83,284573,89753,2521,191,0,0,239,73,149,103,5197,67,37,4751,71,223,4889,317,673,417617,1032151,229,82207,0,137,598399,145259,43,70003,157,97,127,67,61,145501,47,101917,48847,227,0,3011,107,43,419,5119,631,3631,37,0,79,1033,5441,151,5399,73,624451,19878587,0,307,2917,53,101363,0,41,137,281,4157,557,1637,0,173,0,67,277,683,0,83,157,37,71,7127,2130269,163,20393,977,101,167759,0,108139,0,19213,56359,89,53,47,8898151,0,10434133,699437,401,41,733,1669,75167,3722893,293,933649,89273,61,53,32117,41467,0,6701,6053,317,757,313,97,73,43,35537,3487871,8707,179,0,821,211,1907,83,179173,0,199,0,653,59,181,37,47,105907,107,141829,1489,53,1787,0,161773,61,0,149,101,379,389,0,3823,59,307,751,0,60317,353,43,0,883,4591,41,1193,359,246971,109,79,0,12497627,107,157,41,594359,173,709,97,131,45317,47,191,3061,167,3469,21841,43,73,59,258607,53,79,54269,1031,67,251,18899,516277,43,0,0,1823,37,83,659,0,97,577,47,269,0,0,241,41,193,37,717089,0,157,45181,207301,47,673,2683,139,79367,367,229,163,235997,547,0,1811,179953,6287,0,79,101,277,0,0,4289,23087,869369,227,20497069,229181,37,0,0,857,71,73,53,8431,0,0,59,0,113,418510349,127,233,43,257,97,4212287,449,139,37,797,193,137,41]),
  (188,79000000000003679377069858799,1032,1034,[751,97,0,199,269,44308633,157,20272741,3557,0,137,0,101,370571,5189,43,89,167,185021,41,457,239,1483,26423,2927,113,491,47,0,0,263,233,38748317,53,337,472457,0,0,0,410143,103,42499,61,47,43,3169739,101,1439,6543989,1283,2371,37,0,107,0,83,880349,41,113,139,577,37,112069,109,79,53,199,69746309,367,167,59,100999,89,0,0,12823,443,197,10501,53549,14657,6421,43,599,229,487,9283,5591,59,444671,31393,0,6037,0,787,97,151,1753,37,109,20269,313,1559,48751763,44617,139,132199,193,211,278111,482873,293,557377,1193909,17436233,47,1181209,131,2809241,37,41,3671,0,59,0,15575821,67,281,375511,397,1301,182779,41,51797,58679,43,79,6703,271,2503,277961,8681,59,371383,2389,2054011,16529,0,11867,13831,181,121727,2753,37,653243,1801,241,47,14699,757,349,14951,4717997,0,311,163,0,883,73,67,149,239,178037,41,47,353,16982633,233,43,491,53,761,137,0,1019,107,1281781,79,1223,14207,67,139,73,38053,9067,80611,173,0,41,103,37,293,47,43,1069,0,0,22447,0,257,41,61,0,53,65837,0,7333,43,37159,1291,277,541,71413,37,40169,167,1049,0,0,53,61,67,7219,241,101,84787,25073,3691,71,613,577,1021,43,0,135283,223062187,701,5233,191,64303,8080417,157,59,397,709,619,37,269,73,4397,727,53,181,0,179989,109,1151,28109,599941,37,142979,467,2457317,97,0,0,0,2020313,53,18311,6379,0,107,193,937,72883,257,0,13337,9221,283]),
  (189,3733289118707267491829280101,1037,1042,[0,751,1675799,27761021,0,97,421,7687,43,41,440371,697993,3023,0,1277,0,109,29567,389,467,3613,66701,1327,1447,0,64007,83,536311,3361,67,1013,591653,167,1513417,199,9907,233,1291,523,463,349,37,503,0,53,0,0,397,7257851,227,101,0,276763,5119,12889,13236637,113,210659,43,0,271,0,2053,0,73,47,2503,887,127,13931,41,0,72161,20785207,0,53,157,3187,19335923,24107,6733,0,757,41,617,682637,103,73,20842889,0,113,941,4703,199,4243,6043,47,14423,173,179,541,146343317,83,269,149,61,91957,0,457,0,37,7591,0,211,4583,433,197,2903,139,911,1531,37,1543,0,59,0,53,43,7177,17497,13003,4447,1439,67,167,79,10939,0,877,223,0,43,937,47,281,27259,101,58453,0,43207,1217,127,89,2239,103,2591,67,6199,37,0,61927,59,41,6372521,163,9221,194521,0,24223,2659,0,2617,131,634709,691,0,613,37,1571,59,2351,2273,43,1563157,87887,463,225307,79,47,269,2621,401,1409,502487,761,21929,202812163,67189,151,113,41,4759,347,73,4519,1063,0,0,643,71,101,0,179,37,131,348949,163,3697,10867,8790841,15233,43,571,37,157,145933,0,8713,829,914041,271,0,19819,157103,140527,5688696225059,181,599,1901,461,5002321,223129,149,151,132199,2729,2473,43,4219,464143,0,241,71,38693,6625459,3907,83,67,79,227,43,41,182111,3612607,7127,1483,179,113,127,541,59,1103,107,313,1697,53,41,84481,0,223,37,83,0,3691,0,43,439,139,53,367,4493,601]),
  (190,4883778117028144439778057967,1047,1051,[107,43,21397,3067,115183,73,2617,41,37,71,197,431,8243,139,43,227,409,113081,1368793,617,6028157,41,809,53,67,229,349,1569793,0,93377,181,302903,23447,193,773,101,129763,53,127,0,109,37,2957,0,337,28591,42787,103,3499,167,971,77047,0,61,263,59,41,79,58369,0,173,1409,599,89,110083,47,443,34019,379,929,683,25801,277,0,59,37,457,0,0,6759509,43,163,137,199,41,227,2304217,1319281,181,473659,512311,2551,27779,61,43,47,12227,677563,107,37,1609,167,3229,293,15287,190507,0,359,0,233,37,70211077,244567,0,311,127,71,331,43,0,41,145283,12071,467,0,0,0,101,587,14965289,79,50923,0,487,21143,47,1924003,73,2239,409,109,103,199,35323,89,62057,1553,67,62273,2381,4483,3943,6009439,193,0,30315457,127,15070229,26261,35617,0,101,523,317,107,59,0,61,37,94307,1091,2221,41,89,149,103,17167,109,2261803,37,2803,79,1621391,139,73,1811,53,4951,67,1543,56479,797,1296613,433,47,41,0,257,290627,827,20983,223,3617,419,1009,137,0,41,0,20261,121889,1307,43,631,24967,1799887,0,314953,50359,0,1759,0,0,14011,0,47,1087,8641,26501,0,0,113,0,151,0,53,37,25169,229,47,12203,25108373,650059,701837,571,2203,41,37,27791,22791163,71,131,67,1786679,101,89,72973,42089,739,283,61,1823,107,39329429,0,0,6461017,149,758929,53,37,103,839,41,11159,541,83,1075231,383,61,15615907,461,1123,47,173779,11161,661,0,131]),
  (191,8101238311029153282478027583,1054,1058,[257,0,264113,0,101,9001,43,0,4403803,641,5693,11701,109,67,127,0,107,887,1367,397,71,43,787,89,42571,37,5023331,61,103,821,337,59,4091,26393,2917,101,269,3847,0,137,337871,2113,41,37,109,0,97,113,1669,163,15349,7349,1231,199,41,37,43,1732051,50441,5477,0,443167,765931,27539,108413,703907,6133,331,53,191,571,67,3469,89,883,157,37,885301,2357,4967,113,444877,79,1327,463,59,179,571049,1483,103,3011,227,379,223,1801,101,0,8597,43,0,467,990899443,89,911,53,193,0,79,1490243,68879,293,204251,317,2383,67,971,21661,0,41,0,0,156691,14771,37,47,6825323,101,1735463,139,701,41,1871,0,73,61,43,397,1502161,47,2647,523,1213,3463,281,167,107,10957451,4451,16421,71,1163,113,4337,0,0,61,89,59,0,751,151,2311,14683,0,97,137,21601,0,47,239,15739,0,75557,439,2659,134951,11777,131,1997,73,0,12619,89,0,0,173,0,101,17667379,44566013,19553,41,119227,59,67,2693,293,2729,163,269,43,10631,0,22277,383,1019,127,2879,109,59,449,37,0,311,313,2006959,132607,32993,83,22993,1409,37,47,541,1453,0,223,1362017,41,3779,2755301,226753,0,7001,54517,18169,89,587,13099,41,73,127,191,37,59,0,13076923,2682853,179,0,0,97,4799,9511,1244261,71,18205001,2213,569,25609,691,881,4663,0,661,61,1567,114161,47,0,1780613,2221,0,13868189,1536077,12413,3359,6163,0,171047,4591,41,37,1847,193,4939769,269,3331,1454003]),
  (192,2844230000030892453360363713,1061,1065,[277,5169817,3329,83,359,41,289577,53,0,79,2143,178933,139,131,89,0,38505161,43,2659,37,6143,157,227,373,1699,0,0,71,0,5498473,65701,2146813,0,59,431,277547,3851,0,349,1151,229,0,113,197,37,5982037,0,168523,2153,47,751,347,63901,138571,107,37,173,18457,193,41,79,73,0,67,541,881,1213,199,11315987,59,293,43,10987,2467,9479,677,0,11416637,463,83,269,1913,41,79,0,5419,181,0,71711,1667,811,307,353,163,6263,41,12113,379,139,70009,53437,4973,159059,73,109,46643,2729,8351719,0,173,37,263,286609,71,2339,16319,1039,683,283,157,41,9439,47,24683,2861,59,7243,73,151,167,733,42701,457,79,0,27427,131,9701719,43,401,53,204719,595577,1993,2296001,181,5051,337,487,20300719,0,10377583,719,101,92987,89,20663,18253,257,2083,79,41,0,97,238883,0,67,829,599,157,0,18059,0,73,67577,211,0,617,43,317,103,47,2957,0,0,5479823,0,311,0,35023,0,61,15513209,449,223,641,73,14703223,59,13730881,1619,383,0,3253,211657,79,283,0,47,41,5107,331,101,559901,53077,17207,43,2297,97,271,47,2693,71,37,0,479,503,21839,4801,982171,274837,59,83,3279973,149,137,109,2707,0,10301,101,163,41,0,6836587,2777,1091,229,59,53,0,563,43,131,691,0,37,191,89,12143,114482257,0,157,0,61,151,120577,173,43,403969,147997,103,54251,127,649039,0,22367,1120501,30161,0,3793,79689067,37,179,53,59,2917,67,239,5099,4357,2385139]),
  (193,79000000000070617457785681219,1072,1079,[73,0,4783,839,61,879817,0,37,0,9521,7993,23957,151,0,9223003,4288517,227,3319,179,733,71,41,59,107,1322611,399647,551099,547,379,241,36242347,1153,211,47,53,754907,81373,12251,0,37,59,2904311,4547,7098293,0,47,727,397,97,40801,43,0,199,0,107,83,389,151,619,626341,20929,79,71,920393,97668061,43,577,45681113,977,9791,179,1433,6594451,47,787,61,97,139,15289,9127,881,893339,41,37,71,29429,0,79,17333,73,331,54193,103,175691,359,1403879,2633,653,229,21031,239,0,56671,337,157,908821,45197,37,67,1741,249499,101,775309,53,5927,27271,5003,23251,37,0,233,223,0,0,797,0,263,32183,71,1709,53,43,83,41,83339,0,79,1091,661,7253,3469,6083053,0,43,17905729,2953,875477,1873,59,5639,71,401,6841,162709,83,313,0,79,3191,173,131,1493,10018907,137,97,0,54419,43,2011,41,9283,6373,0,47,9859,1801,782011,191,6619,27527,2131,43,59,503,167,61,1987819,790607,467,71,33577,1021,41,0,251,0,73,59,0,0,541,0,337,373,79,83,37,43,19289,53,0,461,1301,12041,499,997,89,0,449,21059,227,47186521,353,61,22271,12275177,283,3343,8167,268003,109,41,11903,1291,271,953,59,0,1229,131,1063,0,61,41,53411,127,43,137,113,3251,37,17669,97,164209,839,383,0,7297,85447,3229,47,433061,7603,109,73,0,173,491,8947487,401,67,2063,0,37,6967,163,71,6329,367,167407003,131,950231,0,1567,151,73,225503,0,137]),
  (194,79000000000102148744632299203,1081,1090,[53,49801,181,113,0,51151,37,59,4205027,15227,12948629,71,1613,2129,191,733,1607,211,1459,137,599491,31849,3099757,47,61,28447,59,947,0,0,18379,223,1451,0,17491,167,173,201451,83,13177,157,6959,0,0,4477849,41,43,699053,127,0,469099,5847419,239,97,6073,602317,89,31583,109,149,67,41,44467279,22643,313,379,47,281,277,263,2909,7919,580487,3997979,257,7601597,491,67,73,47,11492513,89,97,0,2729,439,103,4919,83,0,179,0,347,0,10867,21310819,0,61,385397,131,79,37693,149,137,15299,227,421,139,37,0,16661,24055331,1733,7879,13163,43,53,1489,433117,7151,0,769,47,293,50971,14722079,19417,815501,1789,88169,2917,0,34866947,90619,41,907,0,61,167,4603,577,97,38653,173,10973,137,3682429,53,101,425281,677,139,0,277,7393,737411,499,283,1399,313,15679,349,0,19759,397,89,43,47,617,85751,919,0,367,41,2087,9749,0,37,113,3727,197,199,67,11213,103,193,1997,71,107,59,6397,5827,73,43,389,1913,149,30971,173,239,401,347,4463,67,21283,2309,1033,67939,0,41,61,211,1464917,293,73,328687,0,409,20479,89,38833,5443,439,79,109,582511,4051,269,151,263,37,587,41,698507,47,1619,21499,199,59,67,0,929,89,41,643,0,1347127,0,4723,0,13419467,887,0,85061,109,6918179,73,5849,715301,117023,47161,199109,461,83,5087,7499,9028927,482759,41,1747,0,139,103,37,121283,359,47,215693,0,8423,43,13241,373,2845967,9623,200903,1209139,5501,167,0,0])
]
private def gaps_22 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (195,15600350800200591840837572687,1093,1095,[16249,0,461,4037741,9341,41,347,47,223,181,7699,3680123,929,0,131,67,1597,281,0,83,37,983,47,673,373,263,43,111082039,211,71,73,37,6469,401,191,751,242371,311,35521,2753,46091,25997,185401,881,271,61,0,84967,4283,11261,26683,557,2381,337343,859,17627,67,89,22637,919,0,409,293,53,61,47,173,1373,0,41,0,429119,1777,71,37799,103,223,2463583,97,317,43,79,109,103007,0,0,0,157,0,313,4013,1381,47,14897,53,262643,8423,113,37,229,383,287141,59,15427,43,787,0,467,0,74149,197381,2851,0,166693,7393,0,41,181,43,44352701,59,179,0,139,363577,163,20431,269,5417,79,311,0,37,2970599,353,103,47,71,0,373,73,21893,479,461,53,0,0,3461,661,829453,199033,1069547,47,5581,37,1319,811,88183477,43,71,827,53,677,73,2417,89,3359,103,877,7019,197,160621,0,181,8521,1559617,283,11863,533959,67,127,109,394747,4273,3877,21649,151,107,1447,8821,37,4133,1123,41,47,59921,137,83,30403,67,0,37,79,0,407137,63347,854999,73,191,227,658351,349,1728269,61,0,149,109,1129,431,89,237973,47,37,0,43,97,79,80783,257,337,607,41,151,443,4397,491,47,0,3685571,449,1811,53,0,31567,37321,0,153953,83,89,757,1222493,13967,139,0,12049,41,6521,739,719,149,7489,0,85159,1206767,751,47,71,37,0,307,83,73,281,571,43,401,0,157,0,0,0,13558159,414397,59,211,61,1051,101,71,1327,0,0,41,167,769]),
  (196,6670605040015867559498340553,1099,1104,[967,311,34922429,0,53,67,0,449083,41,197,4327,0,59,269,101,1193459,433,71,13757,137,141061,61,0,139,61141,67,227567,0,67531,83,673,42407,1693,227,26783,0,3391,2339,0,71,47,257,8387,109,89,41,599,37,2243359,73,1063,0,53,165749,47,24946261,43,179,149,0,87691,37905599,276503,397,59,14173,151,71249,53,211,263737,89,2591,409,229,859,2069,109,3881,401,1223,83,613,2980909,307,10667,67,159553,10853,5653,0,107,0,22349,41,0,1231,1051,747497,0,0,2200589,163,37,181,83,191,9253243,12323,43,13151,97,0,867011,1423,37,104789,986149,41,113,168533,0,461,241,34897,349,233,0,482243,9169889,463,0,1571,0,0,204679,37,73,42089,135781,0,389,8111767,137,3851,1627,43,1069,0,139,317,0,61,163,167,1481,599993,41,1577567,0,3613,0,325673,991,1451,191,53,421,0,41,293,0,37,337,43,271,0,109,269,239,217219,0,83,60077,47,31721,43,67,3383617,331,107,59,0,10928669,4703,41,7877,5756197,53,106349,439,6481,353,97,163979,73,37,83869,61,2791,20507,79,47,43,53,0,0,37,2521,823,0,103,877,179,829,571,107,2905601,1123,666301,727,59,1459,131687,101,47857,71,17351,0,0,1712621,367889,0,6037,86531,98411,41,2557,53,11903,313,1543,1153,37,3037,280843,108203,811,0,2003,4973,269,0,1093,692147,211,461,61,751,1493,51787,2213,0,1741,181,73,37507,37,1013,193,2381,109,224717,199,59,0,41,491,97919,21961,283,304981,1721197,7841,15024563,1109,331,43,6961,3617,2423,373]),
  (197,79000000000235471303514702281,1112,1117,[863,167,0,0,109,59,72251,269,3307,0,0,98792303,107,4679,6217,71,1669,43,2885639,73,3673,1439,53,2339,59,337,179,47,491,13033,1531,263,139,97,211,11093,271,6607,113,151,701,0,67,9733387,313,89,67751561,3559,41,37,223,72556723,7229,43,5623,59,44785823,357047,311,73,67,1187,101,879181,103,283,47,63186719,5407,1319,60768647,113,41,59,0,661,395137,83,3098633,977,0,73,0,4561,41,269,122477,10700297,20849,433,241,353,101,2957,47,90217,0,71,9091289,2063,14243,137,0,25771,37,521,0,6827011,0,0,311407,541,431,53,37,139,4943,569,4886263,10414609,43,97,30781,41,337,379,89,251,103,1399,2084767,15173,0,53,0,2707,43,109,83243,0,37,47,0,15461,0,5347,0,1931,10729,0,41,811,167,4447,89,587,83,306853,273283,1213,103,4421,22621,67,7548907,0,0,526601,19289,116131,21391,974539,271003,0,233,421,151,23201,1019,1091,53,97,607,59,509,37,41,179,199,641,761,63823,184859,670001,55021,47,127,157,21559,43,109,0,251,79,463,653,83,859,163,19501,50231,479,97,0,43,601,0,13163,37,937,4073,881,0,2722801,1944583,546253,8053,51157,0,293,617,0,83,21943,41,42589,283,42979,47,929,37,379,82457,131,139,0,233,199,7121,1693,12601,79,103,223,227,0,129499,7302793,85411303,42689,691,29467927,863,15319553,521,1453,23054951,113177,8467,47,107,8233,2341,41,37,114493,79,1201,373,53,43,919,709,1901,47,37,67,967,89,0,1103,59,43,0,211,599,179,2081,761347]),
  (198,8051230000019922137852468729,1124,1126,[79,83,347,34213,53,503,193,37,61,47,43,14323,1087,131,1237,211,311,506119,5281,787,97,113,89,298043,127,743,1489,0,349,37,101,3961981,157,499,38791,149,272933,0,12893,0,683,77521,0,704783,210283,557,241,4253,5443,9839,0,9468523,1931,0,457,140741,113,167,4710227,73,148949,37,122203,226487,313,103,63949,67,1103,1297,8737,197,71,797,5023,271,199,137,163,1447,10607,53,431,1609,947,461,43,821,0,7853,0,1061,8151391,5987,3067,47,79,3844987,37,5376083,1861,0,59,0,15619,41,14853823,593,4139,115314937,373213,67,12547,97373,12239,0,0,2576641,0,1429,59,0,449,0,863,101,997,149,0,43,41,2411,4523,53,0,191,349,0,251,173,47,829,0,43,37,367,0,337,1747,0,1430119,1009,633037,0,191903,857,719,0,467,61,71,103,45281,37,229,293,10133,47,41,859,401,73,67,284881,131,121327,883,37,4903,283,41,43,53,534799,193,46451,223,101,139,147481,2221,151,0,67,73,0,2719,25583,1163,53,37,0,8039,617,71,1342799,1277,41,74317,269,167,37,1201,59,2081,179,263,30427,101,569,107,1409,2207,233,3329,47,157,71,83,1784603,59,227,314059,0,1553,16555153,151,4019,73,1753,1847,704117,1069,79,467729,193,0,383,43,409,137,239,3257,191,0,197,41,0,127,6689,97,2897,199,19697,149,10399,0,241,37,47,0,71,1471279,523,19157,34603,433,456821,0,6317,1627,37,0,0,2347,81901,673,97,145969,61,1621,419,10159,401,1831,67,53,127,4969,467,49783]),
  (199,685245298027055418345996361,1129,1131,[59,73,0,109,37171,0,239,12553,697283646805337,10009,8893,106957,1409,723829,0,0,6833,199,67,0,20807,7362463,271,394501,1146083,73,127,467,45631,509,0,53,601,41,0,103,2849351,7069,67,40231,61,83,2971,37,211,0,401,421,3407,163,281,1171,7796363,47,137,273919,227,229,0,61,5233,191,0,131,2424481,7603,0,1151,32887,277,41,181,153113,59,0,0,179,53,301877,89,3677,1549,6971,41,98017,0,0,100459,0,71,1361,6883,79,137,47,53,61,3847,107,37,67,62081,389,167,349,18231119,439,14463833,89,41,197,71,1692683,0,139,25397293,0,4681337,83,241,857,0,449,0,18853183,113,1297,10117297,59,25969,107,179,0,37,620909,14561,151,73,140401,43,1597457,3343,283,67,797,1553,6385037,3491,41,56443,0,811,465947,677,32303,47,388177,3249149,4357,71,41,73,0,883,67,683,59,79,463,83,0,5167,197,61,0,211,101,1307,1329709,43,37,74189,223,47,307,64063,0,160663,331,1531,2379857,118583,359,53,0,2141,47,41,107,0,139,3559,1789,2782501,109,118253,128099,2092687,4102909,8017,0,2017,11760667,37,0,1153,0,35000509,1889,1097,59,137,0,67,131,47,103,73,113,151,107,173,43,233,599,461,0,319567,59,191,79,277,439,179,157,269,3889,1997,7187,37,419711,8623,652373,5727739,127189,149,4349,971,167,5074213,103,43,41,1433,2683,62467,0,4423,101,0,36131,4831,83,43,479,53,563,536017,571,719,0,881,1670269,0,409,2113609,193,1223,74099,331,15887,157,4231,73,62099,107,102653,41,56911,127,163,239,613,7247,13109,0]),
  (200,79000000000038834910586313113,1136,1145,[0,41,1951,4517,293,251,1619,2473,37,0,2029,71,2333,86743,41,56142589,9257,61,223,73,409,79,313,109,181,491,881,712169,20327,1867,37,15662887,12641,47,0,137,53,7853,439,41,73,131,241,103,227,0,7039,74381,12853,41,919,1874263,83,229,631,158923,8161,46877,157,277,47,443,199,37,43,61909,16223,53,79,4241,18364513,127,1511,61,0,37,0,263,411067,59,4789,0,2801,107,73,179,2237,0,0,211,101,79,283,0,503,59,0,1892861,12113,4524691,106217,83,47,149,16073,0,3387899,127,193,234149,54973,107,43,0,0,71,101,2383,1327,139,829,4703,0,41,297403,61,3889,67,6451,599,68515987,122399,1459,11863,31957,49807,0,79,479,71,209327,0,89,173,243479,0,0,0,21859,223,6311,157,233,1399,603923,54277,1979,3564569,0,5147,53,467,37,3881,733,739,0,1033,0,941,0,0,5209,44383,0,83,191,3947,2339,401,107,0,428143,751,814213,1217,127,41,0,18397,229,1231,151,39791,179,43,164893,37,1901,41,61,0,47,1607,51480089,71,347,307,1663,239,53,79,1453,3449,0,73,1579,180077,51938917,223,0,0,673,2472131,117431,1571,53,193,0,103,67,2633,37,167,43,373,2153,156109,359,59,149,0,9433,1063464551,10861,37,199,55333,631,47,113,179,463,1481,227,67,0,9435347,0,59,61,7537657,43,229,0,41,19751,0,613,659,409,28547,691,12049,0,101,47,53,37,0,284539,113,0,239,137,151,6043,317,0,65587,0,337,59,881,61,0,10837,3086423,29927,383,41,929,64231,499]),
  (201,3505313001028065549491291999,1148,1152,[43,862943,577,60617,14249,50839,16067,35729,37,0,7103,4447,6907,151651,240271,0,43721,167,2339,59,819899,0,71,467,27739,43,61499003,87013,449,41,1847,857,0,89,10141,67,4907587,0,59,37,47,41,107,101,25633,53,151,191969,73,19927,1861,179,25463,0,257,379,67,61,0,3434203,89,373,53,1598827,79,4201,109,0,5500009,1361,530027,73,241,113,0,149,61,0,631,0,43,487,41,271,347,53629,367,523,71,269,0,409,449629,4136663,10951373,47,283,500839,233,211,293,151339,43,41,10282469,12149,1589657,1657,251,53,97,79,61,212579,163,683,37,149,307,544031,139663,229,2593,1153,3041191,59,0,3271,11138837,109,0,3457,272659,0,73,3314477,719,303553,461,0,53,43,192883,2551,2239,642673,1867,83,37,71,0,587,313,2801,0,67,127,0,1597,0,0,57897293,3623,101,4079,61,97,17683,269,167,107,131,3121,397,373,67,223,41,73,593,47,931691,151,0,37,0,9521,619,0,277,53,137,43,16901,367,2711,1543,73,48491,132299,263,1667,419,53,0,37,173,149,401,0,131,4373,0,41,241,601,184559,8253221,17977,6301,43,89,4639,3617,47,479,191,56171,4241,151,14891,0,102953,127,103,107,389,6173,1609,1021,12619,233,37,0,113,97987,9623,13697,7723,83,59,0,18973,28771,15679,26003,14843,97,5853059,311,43,71,173,109,787,41,4457,947,179,631,107,14009,43,199,823,0,248701,61,79,67,0,10211,13339,263,1697,191,37,59,3557,0,193,41,733,211,383,47717,4977541,47,103,67,1613,359,41]),
  (202,29045119029002190435029780689,1157,1160,[132019,59,47,0,53,73,0,2551,11287,61,101,109,167,0,149323,0,47,2687,37,389,907,1976239,26959,297719,79,149,64119047,49789,1231,9748883,32377,0,13901,3517,131,97,229,563,0,12539,166741,3767,941,6078659,727,83,79,0,43,71171,37,139,647,281,126631,47,103,55501,0,0,724573,0,293,61,144847,53,503,1303,73,157,67,59,101,12373,43,7499,1021,863,1721,227,7352671,2281,467,647861,1405979,0,739,255179,47,409,187823,599,67,809,127,0,97,787,7487,151,197,0,61,18256208032031,4049,4159,0,89,1429,113,0,640853,271,547,131,43,149,4783,5054251,0,37,1117,79,127979,83,619,49297,59,1097,41,983,47,223,3023,56591,89,701,73,233,0,569,158226169,383,2657,2371189,113,71,509,1312669,33936187,0,2251,1985771,7127,131,43,677,1553,22157,222553,439,18413,199,191,59,937,136607,71,0,0,37907,401,0,0,47,137,37,8369089,109,0,139,60548263,59,691,19157,33055783,0,1439,9791,24851,37,957169,376417,151,0,79,5779,0,331,53,307,69911,83,410983,0,73,52859,41,0,56225651,601,43,233,2017,4297621,53,107,61,67,89,47,15149,197,0,37,139,179,5791,359,311,181,41,188171,77479,131,0,66541,26839,1907,1201,683,0,4639,41,138797,37,53,43,3607,13841,0,241877,149,593,251,0,1319,67,1931,101,1103,431,50833,3391,857,0,0,41,81401,9883,59,2459,5923,71,971,15017,1249,2432987,107,2310703,23911,373,0,173,11159,127,227,37,257,8069,5719013,43201,73,53,2351,397,587,71,907,2801,252253,137,269,7019,823,41])
]
private def gaps_23 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (203,2681804411030606193859004129,1164,1169,[89363,124513,176329,37,1553,43,11821,283,3061,9613,157,37,12703081,271,0,18127,397,419,0,1279,97,1123,0,797,0,353,2383,35117,0,139,89,569,61,37,41,103,288653,53,1549,439,219809,877,99709,863,8167,109,239,1627,59,0,0,379,977,0,727,257,89,73,67,0,275309,2153,3011,347,4909,197,103,37,83,115781,235231,41,47,5303,2371,149,331,293,971,131,67,1012229,853,8627,53,366031,0,61,5651273,883,283,113,1237,18190451,128311,49481,1447,619,37,59,79,107,0,929,61,1159049,9820957,65203,97,457,0,15919,0,383,0,5432087,179,809,67,43,0,0,1097,0,71,0,0,487,859,113,103,359,911,5501,2489849,503,0,5009,87691,89,0,0,2029,101,47,109,37,43,76543,53,0,281910019,223,420353,59879,0,15541,3637,131,41,373,1117,14029,26891,61,210403,4987,47149,2711057,74311,37,19489,51783047,0,1459,59,1223,1033,199,151,37,5869,67,53,7499,43,0,20407,47,1423,5333,1871,3669277,148723,1571,701,0,53,61,79,1049,157,47,16993,484229881,7297,0,233,24610451,4423,71,2297,1609,95870161,785809,164093,2333,89,251833,281207,191,103,186283,31249,6029,334637,111107179,59,63493,0,113,15739,2689,41,127,1307,37,449,359,227,1277,18461,109,197,110909,53,0,79,142607,2467,0,7067681,283001,71,61,149,30859,41,2385329,67,211,1876781,43,59,239,0,0,37,41,392519,79,47,61,673,463919,727,40996031,991,53,0,2239301,139,379,229,68473,0,607,97,47,528137,167,599,2087,0,388823,157,659,89,73,4319383,0,0,35433701]),
  (204,8072248000022287004415958957,1173,1174,[103,163,242059,179,2208071,0,7039919,41,89,0,5689,151,603013,479,97,1181,43,41,1873,47657,53,96469,296687,263,6971,1544171,373,443,127,1949,40531,1753,80185099,47,10867,53,0,79,0,631273,673,61,197,41,73,37,14423,286999,0,751,37021,1747,1801,6592123,0,2129,157,37,353,30844531,1468639,0,1327351,23081,73,17783,0,3169,43,0,131,859,0,2003,47,9137,546465929,71,0,1847,0,251,59,0,873017,676111,0,661,47,84697,2243,83,41,43,18793,61,2113,467,383,0,0,97,271,101,3499,12462353,349,43,60167,571,317,811,230873,37,67,139,2936981,0,181,727,2670973,6131,103,102149,191,239,4373,0,4211,41,47,73,43,9349,0,1187,0,1871,0,0,89,71,491,127,2909,6172927,43,2683777,773,107,61,113,41,281,844861,37,1214617,0,47,1117,0,197,443,71,53,2216167,0,89,3583,0,1091,7369,43,9941,47,181,2389,101939,0,137,53,79,127,191,0,271,103,421,269,131,97,607,37,66578221,11273,35573,163,11251,73,60449,10729,683,13151,47,1483,0,317,71,59,44959,1877,1861,43321,0,349,0,37,1433,67,103,3119,97,504599,197,37,101,521,409,1367,53,41,2131,412831,839,6481,67,991,151,8221,3023623,109,281,1721,313,73,83,61,5557,157,68611,1109,89,2083,1427,211,79,0,0,719,3881,12347,5215891,59,0,263,87071,769,41,83,13397,3049,887,18233,5581,577,109,196699,16871,937,0,13463,0,592073,37,571,0,181,199,508973,149,2239,193,43,10580971,547,71,243917,757,0,2143,194141,167,61,0,9439,46091,47,1153]),
  (205,79000000000145886468657243193,1179,1185,[127,0,41,37,173,433,97,79,0,331,160453,409,5651,307,271,229,149,0,47,0,0,53,6139547,45560087,1548307,0,317,467,137,3917,212549893,79,6133,8219,59,0,30893,41,131,4957,349,479,3511,28087,1721,43,0,71,0,0,59,3767,36493,877,1907,0,1912481,37,47,223,73,5728153,148249,83,69403,134333,103,67,53,37,137,113,43,227,34781,199,3023,2389,572027,4104697,0,539783,0,443,0,311,241,157,47,0,661,22567,109,359,89,197,3947,0,103,10067,3562259,47,37,307,151,6961,457,251,709,353,43,71,1499,139,101,1289,53,186019,3543469,89,317,3271561,3769,233,43,487,61,73,0,4224809,185957,0,965023,433,809,1777,0,41,83,113,1039,1433,283,770113,1013,0,5479,2633,51613,2063,4597,97,727,68099,22391,71,239,2791,373,139,109,37,275699,0,61,163,53,6449,937,67,6113,995447,37,74987993,191,0,79,37537,269,2847479,4919,0,701,0,439,907,0,13103,647,337,41,0,46021,37,2909,73,0,0,30493,131,257,389,13163,43,0,181,683,570841,193,101,1213,29573,24979,59,167,0,197,757,47,443,61,1097423,71,18077,3412207,79,0,41,37,30391,283,53,47,88427,3727,1601,883,0,0,419,150779,101,2169073,1511,0,71,151,1307,0,62771237,79,34603,1025641,0,107,255859,41,199,829,109,4733,2129,4363,41,0,211,83,193,59,503,43,97,2351,857,307381,47,4101247,2417,29569,113,53,131,227,0,89,73,68683,659,103,0,41,0,661,67,691,37,7253,179,24683,1063,7703,74203,41,58367,19301,59,29863,1129,43,1543]),
  (206,79000000000819375299344667587,1193,1197,[659,113363,5531,89,881,61,41,0,43,313,0,131,37,1061,0,0,83,47,0,97,4363,13259,289573,6121,71,709,132071,1567,53,0,28411,89,397,47,15497,37,83311,337,29667733,149,5113519,5949037,367,8291,35801,379,109,41,71,101,0,155801,114031,221909,11243,22104113,0,41,79,73,6073,863,637079,235349,4036229,13729,0,83,37,167,59,113,719,2159771,11833,53,97,1089427,0,743,2647,283,67,89,127,271,59,165883,257,71,375017,0,3833,137,41,3067,0,211,61,479,0,5557,13014403,47,313,1087,79,2512639,1123,53,521,89,107,13781,457,1009,509,47,5432893,41,0,6217,3137,73,491,644617,0,1889,757,79,293,496997,41,0,52152241,317,37,1051,153563,144511,197,337,0,10343,1129,107,27202561,67,9323,181,26393,48647,499,223,241,231331,401,0,41,1249,281,28843,5087,4799,828239,67,8849,0,2399,83,37,101,3919,378223,8011,113,71,40361,59,79,419,3019,0,599,0,347,3911,47338789,6001741,163,47,3709,27794911,43,1663,331,59,1607,0,0,0,70853,5813,0,0,127,79,1783,37,43,2687,0,113,12289,1473341,61,821,193,277567,0,151,523,13867361,8028347,149,103,251,761,2857,3736199,139459,67,61,149249,733,7109,577,487,5003,73,163,36506377,0,127,409,107,1493,43,0,36833,3049,37,2609,167393,0,50385983,12241,1847,97,593,1181,179,617,197,227,137,5981,31509851,349,0,0,361211,0,509,0,397,157,47,10391,92413,109,12373,1277,0,2474929,37,19365461,269,1210597,1825531,3609493,233,0,0,83,77933,15511,647,3877,1609141,0,27617,25639,139,53,0,71,10223,41,107,3793,293,619,7127]),
  (207,79000000000368551475082871669,1203,1208,[0,419,200401,67,167,0,0,2689,0,0,0,83,47,59,439,90071,1062793,608123,1693,53,73277,4927777,0,127,23027,223,0,163,40093,0,151,43,2389,73,277,41,317,9833,89767,79,16811,653,25409,25589,37,359,211,8782211,113,59,619,263,0,22186837,32251,115127,6219173,42961,73,139,191,239,2371,118903,1667,0,37,67,541,683,1277,853,47,20760991,17203,41,50441,2089,37,163,101863,11779,15473,131,201889,811,79,5237,135029,4951,103,393488243,51859,61,223,21295663,695467,43,47,443,173,0,59,647,589579,67,643,5851,0,41,11489,409,251,0,113,191,39133,59,1686647,97,5379581,193,569,0,5147,67,101,241,479,53,46829,29004187,37,827,1901,41,43,281,109139,47,6551,5857,37,24809,19727,1151,61,113,9915547,103,2521,224743,69177187,244121,0,1301,3221,79,1381,1223,53,107,0,1861,19489,229,67,151,73,36155099,1597,12577,1619,41,59,163,686173,37,185749,97,307,79,71,859,35521,109,157,0,151901,0,3188291,37693,73,0,37897,3121,0,47,0,0,0,89,37,3732083,1129,131,277,173,463,47807,311237,63691,6701,59,33194507,146438189,2423,0,64091,431,0,166609,227,113,101,311,1061,0,89,53,67,23197,379,461,37,69767,233,13781,211,83,0,42557,47,36709,61,2969,2339,1637,17107,1523,61819,7309,0,13537,2492317,43,79,0,73,5107,167,151,41,107,59,6121,179,65993,43,3217,47,97,367,499,0,1283,103,2791,239,487,89,31333,3631,47,109,719,0,1553,112121,25033,761,71,43,0,9505901,137,61,41,223,97,7541,0,0,37,79,0,1327,151,229,53,67,101,37,161999,331]),
  (208,100000000000000029058658308650427,1214,1220,[41,113,0,114473,0,1060481,37,368513,17935793,0,2963,87833,43,14461,1657,53,0,17483,32831,229,101411,0,59,467531,14251,30169,15559,2579,79,463,2609767,421907,52812629,719,467,0,151719961,9929,37,47,7507,0,0,314599,149,179,4984487,0,223,43,1997,0,79,83,0,17467,2468117,59,0,61,0,41,0,101,457,5281,0,1699,4937,113,47,587,9440987,0,71,127,0,43,61,1663,53,36497,311,42379,0,0,37003,37,929,1523563,20269,0,4261,1237,157,0,313,71,887,245741,1823,41,38461,193,0,97,1319,139,8278561,0,396119,0,89,59,41,47,173,43,205529,317,263,37,50470373,0,14557,181,16979,6299,7610293,79,0,47,43,83,84349,0,97,61,11423,89,1867,103,3037,0,2833,37,1259,9587,0,647,281,67,659,41,131,757,73,479,0,37,0,2131,47,883,0,107,71,383,379,0,109,2002661,257,881,46351,1597,113,79,41,37,53,181,472687,13421,149,0,4091,59,419,223,1552987,41,7741193,435541,61,233,13789,43,859,33619,79,2467,2503,108967,3137,303749,71,4943,63313,730783,503,53,1487,3947,17881,47,307,317,678949,101,73,193,173,37,97,148073,0,41,3767,2851951,701,229,0,137,239,1033,607,157,0,7411,4484099,73,1359313,839,2341,14140339,349,79,0,0,41,4201,23677,191,223,271,2113,77893,47,53,1181,202187,0,5657,16661,0,397,2671,1651207,540809,71,151,79,0,149,173,59,761,733,197,379,263,97,0,83,61,28789183,47,2251,181,107,0,71,59,102233,845489,0,103,479,0,6029,89,0,3697,7337521,4001,1031,1193,1787,3163,0,73,1289,46723,37,2683,2879,43]),
  (209,79000000000634076633228943619,1225,1231,[191,0,179233,0,71,563,37,109,449,0,2917,383,1483,53,733,0,523,139,0,107,461,3571,103,0,53899,43,163,9241,37,10253,0,96289,1973,67,739,47,7055701,4451,131,0,10412309,491,1249,1169353,823,261587,173,11677,1129,412627,2377471,107,41,863,67,97,59,241,1087,53,34461347,3917,47,41,1621,118125599,463,1201,227,181,0,0,37,947,163,290138671,35677,0,419,511151,3697,467,307,101,503,149,10111,337,541,0,5471,1259017,431,257,167,22039,233,1697,37363,7019,0,41,1531,109,47,0,53,59,24043,653,967,5573,43,101,364411,131,61,47,797,1487,0,0,941,379,179,383,41,59,1123,6311,2411,73,1117,151,119227,127,6742961,109,83,43,99367,1476659,9631,2137,2221,137,64804907,107,743,7193,10909,29251,2731,9945421,70877,1933,0,809,719,911,11059,975509,2293,41,5441,349,543203,4789,659,929,0,0,163,37,47947,89,101,0,179,0,43,367,250433,1783,1093,281,211,251,157,389,0,53,0,433,0,1091,229,397,79,37,359,2963,6337,0,2689,41,173,47,3038389,2251,227,0,683,61,199,10314407,0,83,0,67,317,59,1423,43,2116633,32926007,113,0,0,283,23687,0,269,2887,37,3929,2347,97,47,59,53,0,881,41,103,37,158429,3307,73,10620823,4027,0,0,0,47,34631,41,754861,2069,1845119,0,41991413,113,30013,1579,1031,251,71,229,5557,73,61,3391,0,0,599,21023,43,913933,227,131,47,0,0,0,1867,0,1192027,0,3767,373,179,41,1523,59,0,127,271,4583,0,965551,0,1511,67,43,167,521,53,15161,6689,350803,0,359,421,82373,1439,89,43,11789,41,3727,5501,79]),
  (210,79000000000128749538302250221,1233,1236,[0,71887,59,2801,167,139,733,239,163,103,102811,4021,71,41,0,15050173,191,0,353,73,631,43,14479,4447,157,109,14423,1789,628939,269,379,37,24683,179,563,255523,107,87133,7741,0,89,14771,73,0,179897,383,53,229,1913,151,0,41,41177,809,0,953,0,30841,641,1103,109,41,421,547,891659,3319,313,61,25750849,107,971,97,5007733,2477,25849,191,0,10789,223,1483,137,311,12323,177677,0,52121,20687087,13635497,43,173,139,3037,5779,59,83,2423,53,281,4708969,751,1423187,37,431533,41,1979,79,877,157141,73,2273,127,521,3217,67,82837,47,18842519,2381,16141,38189,157,1129,61,199,41,691,53,5233,7949,27749,139,541,0,0,19421,14783,3929,0,509,707191,6018713,71,47,59,283,23297,28867,2861,8171,0,241,79,67,6081451,1021,5147,37,307,2609,79779611,109,11587,0,383,0,463,442237,37,83,0,157,271,78479,48281,1321,101,0,53,4041949,0,43,61,0,0,244351,2722361,7321,71,47,151,4231,37,483767,191,53,0,83,881,0,19963,1307,702517,59,601,461,89,1361,43,0,491,0,997681,50321,4871,359,4919573,1409,43,5437,0,73,0,467,2467,37,79,24299701,109,0,89501,733,4027,1219919,547,0,5179,61,811,193,21383,11340829,1467217,0,2713,409,229979,499,173,443,97,331,80486479,33287,71,20551,1831,211,7213,157523,313,139,109,2417,103,2549,607,107,4774993,104759,83,1381,1637,59,149,0,709,947,97,1667,1847,223,0,1050612209,397,43,487,0,0,41,53,795937,227,103,509,1723,2551,43,3307,1303,419,887,4157,152959,37,113,463,263,769,59,1376423,73,61,1429,23977,9533,79633,41,0,0,47])
]
private def gaps_24 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (211,40149086419601032049239238502991,1246,1250,[11063863,0,1097,103,11399,179,443,37,59,67,0,13417,3347,4902913,1069,8543,1039,347,491,46727,41,37,13399,0,21019,149,59,79,0,311,0,137,501013,173,113,2712119,10976111,17713469,28477,251,84937159,37,3911,0,47,83,191,937511,0,20789,73,53,351763,193,0,131,821,43,1013,401,61,157,1301,0,293,49747,3023,53,1063,233,857,167,386641,449,0,2789,0,0,61,7681,1531,89,0,31051,37,294997,7823,3943,54163,67,807337,331,131,1427,0,83,0,53,79,359,47,127,163,113,1597,1217,26029,224233,0,89,43,487,3701,0,59,61,0,41,199,241,37,167,83,353,0,79,2521,223,53173,19051,7757,14957,41,23567,59,71,197,9576811,569,0,101,0,10121003,676421,47,5659,3025837,181,57085619,53,0,2039,257,1669,37,41,157,9109,1289,109,34192589,349,0,701,1279,0,16301,151,643,607,179,59,907,61,47,457,97,0,237137,199,17609,4225099,73,461,5783,13619,37,1297,43,373,103,0,67,41,601,20201,83,0,137,108707,397,2393,163,157,18757,73,1747,2230691,17320777,0,233,0,16361,53,67,43,0,0,311,71,3191,59,0,139,0,211,13339,193,653,101,65479,9157,3079,797,379,0,0,55103,560029,0,41,89,61,614071,83,463,149,307,0,2683,43,197,10987,181,127,4813,53,399871,271289,0,223,71,0,3797,98893,1459,41,79,3461,145207,89,0,60919,59,179,191,2917,41,0,16138511,739,71,1321,193,0,331339,37,5039,109,4229,131,331,1889,0,110681,1201,0,22283,0,47,239,151,43,160357,0,10531,37,1637,107,20204827,0,491,709,41,7013,227]),
  (212,79000000000365876433603084229,1256,1262,[0,397,179,103,37,1229,83,149,0,0,2039,43,1009,107,71,1392497,1103,53,5628839,521,7193,231067,5647,97,562043,37,120767,167,79,0,0,7207,141907,103,613,207401,1051,89,73,415159,61,1511,2503,887,0,193,22447,929,16747,53,15413,41,47,271,652573,137,127,908759,20959,37,0,1033,0,59,25523,31643,1259,34211,157,0,43,487,79,51647,587,0,1471,427043,2161,97,108007,257,1627,47137,89963,151,5125733,0,14543,41,503,1571,2083,89,37,1800493,20021,47,241,61,53,6819383,131,14869,202127,37,379549,73,1129,0,107,179,1795621,0,199,19991,41,53,332053,113,89,109,265247,263,47,359,1163,167,971,83,44839,1156483,10093,0,0,0,37,443,353,131,71,0,0,163,0,0,79,7583,0,467,43,61,0,59,197,1181,1091729,2069,239,211,290821,41,40453423,43,0,0,2111,0,241,127,37,147137,559591,89,0,107,787,937,379,67,137,169313,0,28859,223,0,6361,811,0,3163,0,821,673,563,431,73,3737077,432793,67,97,463,41,6983,347,7547,43,42409,3083,71,0,59,919,47,53,157,88037,277,2141,1759,139,227,577,151,0,233,2857,297623,37,449,46457,31039,795727,21019,0,2389,523,4412381,1489,10082273,2909,67,503,10271,163,2927,0,7591,1447,353,11681,863,2357,0,823,89,2371,0,113,0,877,1987,1153,73,37,137,41,5745347,0,70951,47,204437,1811,331,107,1217,443,181,197,31517,1435571,59,101,439,43,15569,0,0,283,127,227,1091,1879,79,71,233,191,47,12437,164627,5551603,797,271,41,0,139,22153909,6197,37,83,53,0,47,101,1237,0,290737,151,103,59,1192183,2753,61]),
  (213,4521777371028567713764440121,1265,1271,[103,293,3823,0,0,79,101,0,67,52057,349,71,4519,839,0,1657,10631,105173,111539,53,19501,199,201037,347,957097,131,73,2803,61,701,83,37,253879,97,257,1442939,997,59,101,167449,2207,173,139,379,357197,283,1399,1289,0,367,5081,47,32491,41,130657,10529,601,0,1279,251,43,0,698903,197,504767,53891,1543,0,53,0,137,23597809,2819,0,0,10597,9721,41,151,461,227,163,619,3841063,1806313,66947,599,499,193,97,109,73,47,17291,269,22877,739,659,43,30697,53,79,83,127,643,1669,59,563,37,113,421,5273,131041,41,53,708647,0,181,71,42953,47,3769,197,307,0,43,0,57713,101,449,9883,271,67,15809,557,216401,593,157,73,0,61,0,1109,71,5107,199,0,173,90749,149,49365577,34180099,0,3371,0,1153,103,61,59,38053,3313,2293,383,47731571,353,191,0,1019,139,0,3931,554951,0,4139,24509,5923,1439,43,293,97,89,21341,12763,1483,174241,17099,9833,0,41,5839,22011149,67,0,401,59,439,37,0,907,457,36013,41,73,199,9551,71,2767,0,0,113,61,59,8963,7283,43,227,23663,0,241,101,47,43245001,131,9173,0,2437,757,41,163,157,83,37,67,0,3797,41957,89,14731,24121,149,701,5413,197,43,22464049,0,414503,0,71,47,61,631,4591,139,67,6117341,83,823,26128811,239,281,12281,13127,313,0,44016431,37,787,257,599,61,73,367,107,577,0,37,157,137,0,113,101,43,571,181,229,1786639,10400639,56041,277,140939,0,67,15091,482483,659,0,373,643,32369,197,1307,107,170537,83,47,0,53,1301,8861,37,936953,41,113,967349,401,79,22643,419351,2789,43]),
  (214,79000000000700985254196432871,1273,1277,[13121,182851,67,43,139,1063,173,127,293,167,1543,37,0,0,5769553,1657,137,34390891,433,79,233,929,151,73,0,89,475649,0,78059,37,0,61,419,5387,4909,3931,421,1529249,3463,463,53,3969899,1108781,193,8969,1399,3671,313,260191,5849,0,349,307,53,25528829,11831,523,0,41,0,67,269,0,72679,83,1697,43,151,521,15541,44029,6678461,8219,0,281,107,36787,0,191,1619,103,3119759,39827,227207,0,61,139,6791,383,339091,32563,3061,263,181,293,239,8167,373,2017,0,0,2088349,683,6190487,0,43,881,761,107,7583,0,557,913721873,79,60037,25343,0,412637,399181,9838397,47,0,1493,0,23099,7541,315517,487,199,60540563,24001,37,71,41,131,12409,53,0,283,211,83,0,137,0,11083,2803,1153,43,739,41,0,47,21001,443,53,157,197,101,1721,86083,43,167,61,59,421,83,37,15073,1049,3079,613189,0,41,397,97,71,103,37,347,0,59,174143,149,67,271,79,34231,757,0,0,199,3162673,8506643,47,0,179,5039,1217,5156153,1229,71,43,778759,37,53,25847,67,151,47,311173,103,68819,41,10223,138201677,12782647,25373,89,693659,241,59,52757,193,0,21647,26017,283,85009,29065469,13321279,0,149,249871,1321,0,5563,97,16113173,401,37,47,3657319,43,127,2273,0,83,128693,0,4703,37,45817,5527,547,353,1597,286687,769,131,17987,0,2205293,41,0,0,181,163,59771,35281,43,0,137,3860947,279421,0,89,103,6217,0,61,109,23887,43,4051,1109,0,509,138191,14549,24767,1459,412949,997,588037,0,0,59,73,3967,47,0,0,1907,8093,0,41,53,0,341303,233,43,1019,0,113,61,199,683,37,3677,120691,0,239,83,248309,17171059,571,149,0,10427]),
  (215,100000000000000076614903019112737,1280,1287,[0,271,79,103,7193,107,0,2741,373,43,89,131,53,223,59,67,393774217,41,47,1879,2207,37,443,61,2699,283,193,971,125930939,109,2213,150383,59,269,997,1558201,4951,18753913,257,701,73,6689,10529767,0,1109,198941,53,134753,43,23039,94651,6047,79,743,71,151,41,0,677,2069,227,47,149,89,189859,113,8693,97,157,2843,10111,1367,2339,2027,0,347,4019,101,61,38820869,41,211241,263,359701,73,271,2740086017,59,13023191,1723,31644857,37,0,197,181,41,53,6689869,67,211,43,307,389,1171,13633,41183,0,3321541,506047,1238647,233,283,0,0,269,0,157,179041,47,1327,0,0,619,59,37,6242143,10093,433,2153,467,109,0,131,24113,331,113,397,83,67,0,43,33773,0,349,53,6567413,89,37,0,79,0,4027,73,5272153,15451,61,21647,4987331,1553,41,97,3671,0,719,100313,9601,43,857,6299,0,41,1711763,163,73,137,487,5711,139,0,379,300749,125777,11863,128111,33829,71,311,775091,83,126023,66841,6449,1931,37,293,359,103,307,0,163109,1399,11699,67,107,193,586051,499,1301,43,0,463,81547,383,179,769,0,1249,232513,1237,73,389,0,70729,0,0,337261,2713,37,2053,3821,1523,41,14639,0,107,373,509,571,0,18869,113,631,353,4423,263,41,0,0,47,317,31189,4597,5701,53,0,30857609,137,181,37,67,157,21103937,109,0,6469,0,61,22073,79,227,41,17431,0,163,257,0,0,839,26987,587,503,929,31531,0,43,18757,281,23003,53,83,0,173,131,37,2423,316759,13679,4483,43,4079,11476013,0,3539,8423,53,1487,41,7829551,191,1543,0,2161,491,1409,71,5021,0,773,0,44101,17209,2203,1663,0,61,233,683,0,769871,0,229,419]),
  (216,79000000000335532772286630083,1291,1296,[827,107,499,7457,683,647,6761,83,4591,109517,109,71,0,79,773,0,617,61,43,0,23887,2927,40351,3761,229,163,139,1753,37,88007,401,251,59,47,0,71,443,29599,179,0,73,859,449,541,151,491,257,47,62273,340877,1103,0,53,347,3847,15817,41,1531,7019,113,2293,409,37,0,1823,967,0,7901,67,9649,61,0,0,709,1249,359,197,0,293,51449,733,6104869,0,0,43,37,34537,79,2687,1231,194071,113,122921,152443,37,0,0,157,101,53,239,977,0,3853,0,41,271,431,61,0,89,103,97,39157,0,0,521,69383,337,673,59,43,0,3079,829,331,227,0,17045393,107,67,947,47,53,83,857,197,0,32099,9610813,460027363,241909237,71,0,97,353,664693,2503,53,1627,131,439,213091,2207,0,0,241,102611,211,1237,0,0,43,113,37,71,5215151,751,1163641,1386053,443,127,0,239,163,149,47,0,9323,107581,41,151,53,1087,281,61,359,6163,0,953081,62687,70501,67,0,491,89,3803,139,37,1759,179,4129,84869,257,647,47,41,2371,5984917,811,757,1019,83,4873993,587,503,0,2803,2939,26479,41,313,37,214617769,61,337,535013,163,7283,151,1031,0,79,0,67,532811,53569,191,0,0,73,41,3539,3562043,7211,1523,98627,0,47,59,467,1495321,0,13003,37,79,0,459467,3457,72251,32429,1873,317,4842083,347,181,113,90281,206447,131,66931,103,71,66851,30557,607,109,53,877,51817,41,26681,6899,59,4909,101,174431,0,37,127,659,487,17387,107,43,53,191,1303,0,0,44531,59,103,47,0,0,233,100741,3800477,0,83,149,569,848173,2372581,491653,449,3456517,0,197,953,619,43,181,37,139,1277]),
  (217,100000000000000046751366836305459,1301,1306,[59,138967,196523,593,499,0,7759,11981,41,3257,37,33359,43,0,79,241,53,773,293,47,107,9833,3343,331,73,3697,109,2857,133919,11333431,167,2621,373,8999,71,37,47,5355101,163,13457,59,40039,0,1092337,67,37,103,21893,5417,37987,443,0,4861,61,503,0,463,0,59,41,801037,84421,7001,569011,47,43,787,907,223,2137,619,110233,382807,8356867,661,97,5115493,8081,947,1724221,0,4057,37,89,2753,647,1511,2270669,137,61,8839,3793,7958077,73,1559651,109,483839,36913,71,682733,191,509,0,0,127,709,47,257,103,353,372013,59,0,617,2437,233,2269,3019,71,47,148853,675436493,41,1259,0,19739,1637,109,2971,313,43,83089,167,33199,18797,173,8699,14323,254440727,83,229,51361,61,67,37,829,2241313,0,1489,0,35768797,547,151,101,1821401,0,601,0,73,41,139,89,47,1879,0,67,307,43,379,3605291,683,4409,41,0,0,1811,33349,486583,53,0,58243,2957,101,107,71,10939,163,0,811,157,227,83,47,3671,109,0,0,349,99689,151,61,59,1907,37,4558999,131,47,3803,89501,1323131,859,53,229,277,3491,54787,89,83,1481,1361,61,42553807,2275219,269,21011,179,73,53,71,6314933,0,181,2776799,103,3947,241,37,2411,199,4327,944873,271,383,1019,15562643,0,251,41,27773,47,15313,10429,54008579,11909,773,137,5279,3469,619,433,53,89753,117437,0,340481,0,2017,3391,0,67,397,1549,37,34954013,59,66107,3511,6199,179,1939571,467,337,10288081,202613,1759,41,163,293,290837,125329,0,0,151,8032967,967,71,3733,50111,421,1284487,8443,239,0,541,1049,79,1153,15031103,3378889,53,6961,61,153529,2027,0,21323,115693,709,1009,0,41,251,0,357689,0,59,109,103,113,8465581,701]),
  (218,100000000000000125120396433642151,1314,1319,[113,41,139,49127423,151,47,883,337,4663,37,811,223,5309,61,41,79,233,0,197,4079,2473,1709,0,181,43,0,0,991,0,409,4441,0,271,0,4621,47,431,0,313,1289,125353,41,44273569,167,9421,4759,0,347,59,63159073,47,1087,67,829,1607,0,1853801,127601,83,25679,421,97,383,211,78277,43,5531,0,1933,1229,1279,107,61,67,379,4841401,47293,615623,0,0,37,463,41,0,3024689,4021,71,457,0,193,607,0,4561,233,1783,41,36587,149,1163,109,8849,142787,163,4057,563,0,0,241,157,173,466043,3847,577,0,127,461,67,101,727,73,2328281,561923,199,569,7352581,229,2099,1399,131,1867,2111,659,41,30593,0,2153,67,281,37,1021697,107,73,79,0,4651,7229,151,722723,37,7001,71,0,97,3157303,1111087,0,0,719,59,0,16699,173,0,9881303,251,79,109,0,0,47,0,491,41,355127,47507419,4231,0,239,641,547,139,4420813,7243,41761,97,47,53,0,61,2702879,1013,929,83773,421,587,137,0,857,556817,43,6173,8291,1291,0,263,61,37,311,131,2269,3119,1553,113,0,191,0,71,701,37,0,179,0,601,0,2213,281,463,43,14826211,975701,2879,0,2657,0,53,14057,153589,0,2219411,1579,331,79,43,97,61,199,7639,4091,1759,239,59,37,22611733,739829,38747,0,0,0,0,67,63317,709,83,109,4523,59,127,47,0,107,1009,1511,37,8623,2141,89,43,0,71,0,821,1283,79,359,11299,1136459,1427,907,0,0,0,103,806129,15991,2137,47,207589,5503,311,101,43,199,233,139,0,1801,37,619,79,2381,0,47,797143,29699287,113,10478029,36523,37,173,41,67,59,35729,197,2131,1396607,594157,241,373,313,1327,53,1979,151,991,0])
]
private def gaps_25 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (219,79000000000559330639183091203,1322,1327,[61,0,51439,2633,191,1187,43,1949,90821,181,41,719,0,1069,271,68521,263,2467,10427,761407,0,5839,1627,89,139,131,71,73,0,157,105667,461,43,65479,389,41,11393,5279,0,83,313,37,368801,281,57527,1291,0,15031,5407,653,89,0,2903,251443,0,107,53,3833,2521,373,55949,10007,1181,479,67,727,233,127,139,1049,109,197,43,32083,41,0,47,37,2113,607,0,353,1451,39827,496703,431,81677,0,457,41,1902319,107,251,0,71,1709,0,0,1723,37,109,349,131,163,0,1163,37,29833,61,43,739027,991,97,0,3413,8317,151,181,3299,2437427,164377,7351,0,59,467,350767,13156763,13313,0,435221,61511,199,1327,193,7988381,103,2477,73,83,368411,6917,2309,37,59,0,241,470243,733,41,331,381917,0,173,139,2801,521,227,1381,2741,1699,0,0,421,43,37,61,2161,0,8353,3221,3612241,137,255917,113,25037,79,271,59,311,239,15373,0,563,443701,67,433,146719,47,43,129469,13691,123631,20389,197683,83144147,6144113,317,59,41,0,37,103,109,43,101,163,0,113,1489,149,349,463,89,281,0,83,50155913,439,53,5813,1171,1549,61,564973,2273101,73,1439,43,719,0,47,59,941,66805157,41,3121,602383,20233,1457059,5059,71,37,0,32057,775513,1747,587,79,197,107,275939,5477,199,163,0,449,3327497,5108657,8101,4441,97,10531,691,4423,83,37,0,43,23297,827,4349,0,79,47,937,113,229,61,32411,0,0,1193,0,997,5779,503,0,347,6981157,569,9463,11821,857,97,317,103,73,137,61,101,127,281,37,0,2351,223,0,43,138889,689951,163483,3037,193,521,53,157,0,601,251,593,5381,101921,43,79,19541,863,0,101,52369,0]),
  (220,100000000000000326225482704894759,1335,1340,[0,43,683,59,4093,129937,0,28817,193,103981,41,0,31799,0,839,4027,43,211,89,285643,1283,2389,41,1563259,20663,661,179,659,32855087,631,538651,367,47,37,139,109,73,83,107,487,892763,233,43,135851,812347,47,0,347,79,181,467,87160897,0,37,197,131,443,0,227,269,41,65713,6076237,11257,673,109,113,0,71,5851,709,2153,97,79,3499,1163,139,127,5557261,137,1553,727,1933,985597,0,83,37,383,7121,29921,0,0,2137,2477,619,263,815693,53,37,4363,89,73,54336449,177953,0,9275093,80191,419,5683,5477,14972351,7589,59,0,647,239,607,0,0,0,284833,0,47129,0,157,61,149,78497,67,1804129,53,14387,11467,109,179,41,0,0,63949,421,461,943781,61,861901,0,58067,2099,47701,107713,0,0,4493,0,0,0,0,37,0,407287,229,47,43,97,1049,15364051,0,59,37,3411503,149,113,157,41,43,54217,197,97423,0,489409,0,8597,89,233,59,193,277,103,109199,283,1452751,241,97,1613,37057,192497,16253,641,0,41,61,43,37,0,2411,113,251,5059927,0,433,0,0,67,0,73,2233039,6089,14323,79,56053,0,71,96157,14947,61637,373,2897,2237,701,601,118801,1439,583997,109,1171,1070233,11491,41,89,0,5824571,43,1753,2789,0,8829487,0,2383,3877,47,1531477,1367,27509,286987,97,67,0,336223,23669,168769,131,0,37,4481,0,239,272759,0,71,83,107,79,227,1697,37,1233751,9629,0,67,201119,41,337,59,35509,271,317,73,103,251,21587,167,71,63737,797,496477,37,43,59,677,53,389,173,179,4357,36985397,47,163,0,1087,269,0,127,647,41,1301,67,0,28486307,83,0,0,0,89,705461,503,129893,41,36587,319691,561277,2893439,11381423,137,43,47,67,293,853]),
  (221,100000000000000227873341598591671,1345,1351,[4896491,227,1409,613,53,83,0,241,157,79823,0,534013,0,911,1831,661,373,151,877,59,223,4603,27283,73,131,2960011,0,600833,6841,0,457,1091,197,89,0,86381,43,59,61,79,47,571,2549,103,21707117,10215343,1642231,523,7321,67,127,409,12693277,229,37861,30139,5501,53,13408519,83,238943,1949,1999,0,37,29456633,479,1789,73,71,16843,53,43073827,563,53089,43,395971,673,0,19319,97,47,223469,3288983,3312457,419,37,43,113,59,0,7681,40153,64021487,2833,2287,3359,0,163,0,233,53,107,1549,0,101,733,7699,41957,463,766763,43,3688093,16301,443,0,37,1103,229,0,0,47,1373,8243,59,863,67,152531,61,509,5227,139,4078601,0,1733,617,0,0,92009,227,59,0,0,1303,41,3781781,3541,0,547,0,137,8233,53,997,47,71,15451,113,659,41,257,1427,1550993,0,37,43,2027,47,2063,89,1523,0,233,199,0,1847,2727209,271,5560381,765763,1811,207643,887,79,41,317,569,61,31259,2333231,251,5479,27191,0,36293,41,47,187123,37,109,151,0,107,0,43,0,1871,7963,0,467,0,186883,1601,28871,4198409,431,1367,1019,631867,41,1033,983,1783,852871,277499,241,103,67,1787,0,37,347,1181,727,211,173,47,1722283,127,61,3943,0,563,7848961,4286357,163,953,53,96907,106859,168893,0,16183,463,5581,379,181751,277,41,139,4373,71,53,0,1619,0,37,73,107,0,41,181,9377,337021,197,167,1319,0,89,346627,0,7351,787,43,71,509,433033,59,173,67,214691,105691,0,113,0,47,4703,0,109,42227,4657,139,79,2971,260137,521107,0,0,1229,1223,67,0,61,0,461,0,2789,17117,16619,37,47,73907,0,79,359,631,13633,0,15638699,262103,71413,31387,191,10639,3712747]),
  (222,100000000000000136031316292372837,1357,1365,[11491,3637,101,52697,0,55493857,43,3079613,37,89,0,19751,83,3367171,47,1237,498101,3709,4696799,157,887,65147,0,401957,41,853,94343,0,0,16889,811,0,32189,1511,881,0,733127,0,2863849,151,827,73,229,37,53,103,2861059,601,41,0,223,113,5827,137,251,373981,197,47,1321,0,139,0,639439,555671,21599,366221,67,0,79,157,0,15991,0,311,0,757,43,293651,3727,37,997,2693,2797,15187,211,359,1109,20627,419,9932141,367,509,86711,0,439,0,53,137,181,101,93427,109,37,1193,71,269,2141,65581,2789,61,467,73,163,401,0,1218433,43,28693571,79,17599,77317,1778963,107,263,165059,41,12735157,67,43,18719,33855097,47,127,491,73,911,330641,37,43133,6361,103,571,56149,191,53,0,67,173,10691,0,271,39623,227,107,154699,1601,113,0,59,97,101,0,0,41,130579,393083,0,109,0,3273827,127,0,0,10501,264127,41,36389,59,53,73,197,1487,347,10463,2383,61,2309,0,967,269,97,67,4333697,54311,83,239,0,43,389,797,259841,7691,1223,13709,109,37,103,2767,20047,0,60815969,983,19471,4786447,71,4998211,1279,37,0,314357,47,15361,431,68659,9752297,1188413,137,5849,53,193,0,0,0,241,89,1789,6562991,0,3907,103,664679,37,109873,61,643,903527,1061,83,647371,73,0,2441,43,149,0,33837553,101,173,229,283,1931,49991,0,163,131,0,10301,1824649,73,83,499,11047,167,67,1237363,54787,47,653,0,97,4370083,463,5099,491,317,4451611,607,79,0,41,7951,53,1753,70237,479,113,61,827,1319,3583,0,71,0,2143,47,5077,359,1451,16039861,137,338033,157,331,4253,89,243431,41,389,139,1801727,47,0,151,53,5839,599,344857,223,43,6679,0,929,631,1783,103,6217,67,61,79,73,136111,53,8311]),
  (223,100000000000000010361619563530269,1368,1374,[248317,229,281,61,52253,0,1063,211,10243,181,0,79,3329,461,4185029,73,21683,109,97,37,661,41,8731,61,271,877,9689,2441071,30809,53,397,794249,89,8821,2777,751,67,11239,277,0,0,443,3659,307,22727,101107,131,23029,12282707,47,0,1187,379,71,0,43,523,353,11483,89,41,3967,1163,2889331,83,107,188833,317,1607,43,512713,4751,41,0,0,157,197,67,37,1733,137,18787,1031,73,0,82913,409,151,61381,37,4357,47,15013,2957,3079,439,179,2741939,1087,107,0,3691,0,6599,103,8048311,1386929,1555679,47,733,853,79,41,37,199,36697,89,0,71,478727,26111,181,811,431,0,0,619,601,0,10937,59,2081,1559,2357,0,151,389,41,211,67,1133851,83,113,571,0,1033,37,95213,43,41,21696953,73,2581081,3391,1697,617,167,193,62191,67,11299,38377,0,23600611,103,2441,83,59,131,0,19469,119027,41,3081703,11579,113,36469,0,101,6521,37,20401427,79,3023,59,257,181063,491483,241,0,6131,47,1257409,418373,89,0,97,0,3782297,26759,211,773,0,739,71,137,653,277,631453,0,24979,43,2644687,2099,83,0,313,67,401,53,151,37,0,2699,97,0,61,11443,553097,67709,183263,0,641,0,199,215789711,35117,2804729,0,0,53,1237,0,15638089,585269,61,37,41,20051,2408317,2548171,2909,337,136057,36013,127,0,103,179,41,67,241,9433,43,887,0,467,67577,71,163,53,59,457,347,0,1471,47,113,233,139,3124123,380309,109,97,1206827,0,1399,53,191,1789,83,107,38119,1667,46633,0,3229,0,0,15889,379163,89,43,349,616003,47,167,710473,239,0,421,1301,71,313,37,823,1993,83,0,109,18773,53,47,41,44189,331,5309,59,43,308081,101,1063,2411,8010557,127,41,1049,2111,2908627,2707,6868319,61]),
  (224,100000000000000031306527755754421,1383,1390,[128173,79817,0,89,167,71,12703,0,64301,0,137,863,5639,1153,66571,2089,7451,59,271,463,43,41,0,37,1279,16993,211,1087,17497,1277,30389,109,0,191,0,613,0,1091,491,281,337,0,9883,317,37,41,0,6551,202751,61,283,103,59557,59,47,67,4410101,37,36563,1527793,41,43,751321,739,27127,223,397,39019,157,181,139,0,53,2687,71,1987,487,0,67,30347,0,269,0,113,919,47,11689,79,53,43,0,1531,2179,809,1721,4211,0,151,6012763,130469,18133,0,97579,0,0,39343,1483,367,61,227,32125001,139,509,0,37,157,13931,67,73,1514719,21121,0,3217,13567,0,769,37,47,0,22549,0,109,547,97,31159,131,41,0,2953,1873,511507,101,43,61,0,389,107,0,1601,24049,0,1635241,113,1008421,8910877,1627,936379,46801523,1607,2821463,1933,0,71,79,4457,4679,61,0,127,2297,4507,23975023,6949793,1049,50723,26881,14947,311,131,0,165886993,419,631,0,5993927,383,37,0,47,1493,0,0,727,83,0,37,149159,353,139,109,41,61,223,0,0,5323,43,79,953,53831,167,41,95083,421,587,37,53,367,5309,1481,211,359,5879,97,89,613,283,11863,443,16453,1451,79,1997,0,59,0,41,111263,68771,1259,8719,0,24533,103,3187,35027,107,48407,43,15919,0,323101,73,53990227,0,525979,131,47,1999,0,157,0,0,101,137,193,349,71,197,1129,223,47,12853,0,41,73,599,20747729,1871,499,79,263,151,44501,3637,43,211,3272323,46589,299171,147089,3604099,941,9187,99131,83,0,0,37,33083,2383,281,19204139,347,0,463,89,199,15897769,1021,0,212981,603859,97,0,53,0,1373,31859,227,1031531,0,1109,127,5119,41,59,269,0,191,1459,0,53,71,56053,4523,0,2231461,241,43,4111,0,491,1447,83,61961]),
  (225,100000000000000088894954302926733,1394,1402,[2371,61,1163,307,37,43,281,577,4409,647,0,0,7753,2029,0,723127,76079,0,3637,2113,59,0,3557,0,25805509,659,41,271,1789,43487,277829,1187,233,191,34729,4463,491651,0,41,1013,333791,73,94291,223,0,0,157,71,127,79,0,47,1933,257,1373,235447,61,313,43,173,229,321617,41,151,823,131,217727,71,37339,293,9613,3163,37,59,79,691,41,967,113,0,1867,97,743,35738557,0,43,495211,3631,642826787,0,17789,1019,2887,163,109,98467,3963721,486721,3519361,53,241,419,233,43649,139,0,877,89,0,51217,479,151,6971,85849129,1181,0,2551,557,1521193,67,199,149,410519,461,47,311,171811,127,83,59,1777,37,73,61,397,3931,2543,43,97,1049,421,37,2909,617,2017,0,27103,3617,79,0,53,0,41,214783,2657513,83,0,5153,167,126359,0,109,0,59,263,47,347099,97,21493,5953,0,5565641,179989,0,30859,37,193,43,281,67,47,53,703211,1742197,131,1794029,48127427,1361,15973,2437,139,137,3866713,0,72823,37,73,71,5737,467,93889,0,6679,5237,0,191,8067253,37,491,9151537,149,4339,10491119,457,4817,173,59,3067,41521,0,0,2389001,61,41,0,569,83,419,53,107,37,513169,139,443,1123,59,305119,991,1093,6476681,199,43,61,373,563,20113,103,15509251,223,313,113,181,47,661,0,545747,97,149,0,0,101,109,0,41,7411,73,131,47,79,2381497,283,89,3923,7477,6277,271,591937,137,0,26993,83,1217,61,43,4418977,5587717,1021,307,2203,0,41,257,21113119,28513,11467,60373,107,18617,37,0,1108363,103681,337,71,743,0,12738311,47,20023,37,167,0,0,5809721,8111,97,37783,2269,331,0,173,89,206351,156971,18757,0,617,0,187211,2459,251,0,43,0,20407,41,673,79,0,2377,53]),
  (226,100000000000000132112893921543297,1407,1411,[113,337,4567,1667,61,37,9319,73,0,103,157,21211,79,431203,97,433,0,12241,419,0,6427,71,1699,41,839,102970589,233,127,37,47,73,255767,229,2935507,83,23293,1581949,79,3217141,11321,149,6703,79549,257,72973,197,0,0,0,653,67,9403,59,43,1416199,0,1277,809,0,61,7577,37,21467,11149,43,2729,107,929,3539,8185301,113,41,37,73,0,14159,137,28891069,129193,0,661,1955587,1481,83,7451,47,109,443,9497,213599563,613,4703,3347,89,139,0,73,571,41,61,1229,101,229,594571,86939,10847,97,337,53617,37,43133,223,211,0,599,23399,47,1993,98963,937,0,0,137,191,1213451,0,0,34897,27253,116639,37,43,857,1583,97,41,5347,349,283,11411,37,11633,181,43,55619,5011,89,66947,317,71,219169,8783,487,11423,463189,4217,457,98779,47,179,83,31721,151,1153,185833,37,0,8377,2340979,10853,43,53,67,243233,149,89,59,204749,13829,102859,5657,79,0,43,0,60017,53,109,182177,1033,829,131,17737,67,199,0,193,37243,257,37,0,1307,996871,359,85229,269,887,631847,733,1122467,43,41,57347,164729,27851,71,1769927,5934197,1301711,53,127,78041,139,3403529,41,101,4339,1693,20981,61,89,383,73,35617,67,1031,45677,191,23291,0,233,1669,229,47,12277,251,1877,479909,997,43,0,167,109,193,1601,557,7921021,13241,47,3049,41,313,25439,43,547,0,563,53,8689,0,131,0,641,18553,28943371,183511,619,1069,37,5477,421,71,19861,389,409,59,41,897649,1103,62743,12401,7351,1171,1097,0,191,157,351059,37,9803,347,43,277,211,719,239,20747,131,37,83,283,367,29557861,1283,424247,1678013,15541,0,2917,61,2749,827,179,23687,103,79,1483,0,0,43,2957,28429,0,271,0,41,509,89,0,61,43,967,47,37])
]
private def gaps_26 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (227,100000000000000112868049569467039,1416,1422,[113,229,32413,269,433,733,2753,8237,25997,0,73,79,90697,37,127,0,139,1523,43,173,1847,353,13649,789623,37,2549,12641,1951,390367,0,59,0,631,73,61,47,4259,2917,0,1302673,1097,653,43,1363541,75797,607,419,25261,479,211,71,3163,0,11128973,131,43,953,41,4931,12090107,2778481,83,439,151,89,839,43651,757,53,154043,149,9973027,41,6207893,857,71261,19653539,881,263,518473,1213,38803,0,43,79,67,0,0,173981,1163,277,0,70619,37,131,157,0,45974189,0,389,53,191,283,44549,251,2441,3079,41,0,499,104933,116099,701,1002517,29878271,4093,5851,53,107,47,367,0,43,116707,8079101,61,0,0,17489,792377,359,79,12697,41,887,8681,103,59,83,2693,2161,241,139,73,130783,61,89,67,37,1019,593,53,0,59,101,129509,263,24019,1607,413683,46021,685679,56663,0,7789,73,0,979921,331,199,41,0,131,43,5051,137,0,211,30881,37,41,709,373,379,101,2867831,83,214939,19763,47,21089,479,677,27539627,0,467,53,349,61,1259,151,79,233,18143,113,0,60353,167,0,229,859,34381,0,83,43,37,107,0,863,1579,4057,162229,41,0,1693,4884683,310781,103,641,1301,199,1823,0,47,1249,0,36683,193,293,1397719,997,2742563,59,71,40471,2239,107,151,37,0,1777,5743,433847,1087,1427,5581,61,6473,1129,37,110563,2801,59,53,83,203789,0,0,0,1181,28771,51873907,2861,0,53530817,79,431,73,47,43,1451,0,0,12856387,4987,0,0,883,71,28150637,691,0,43,383,37,0,149,2857,0,673,0,0,1061,98443,137,97,2357,13633,0,4555183,179,53,61,1117,203213,10923779,59,141269,43,347041,4409,495307,41,3529,103,659,92189,6661,17569,9505183,37,293,67,173,47,6643729,509,811,0,101,4243,83,353,113]),
  (228,100000000000000106004135704652733,1427,1428,[163,521,367,3375419,269,661,647,0,0,0,1949,0,0,571,28289,1033,167,41,373,97,191039,193433,1619,59,109,127512361,1065523,0,20123,61,12743,107,447179,43,151,251,52571,409,157271,4517,0,1009,0,0,6029,53,73,43,92966899,61,83,39461,1153,0,37,71,67213,67,28537,13187,109,10223,0,1801,2707,0,137,173,1063,1621,0,223,839,19777,8663,71773861,20611,83,37,197,13151,145969,13033,641,11383,433,0,0,397,43,1531,7873553,73,157,41,53,313,627787,1695341,67,107,239,3011,193,0,0,9791,61,467,0,0,6977,37,16477961,162473,732439,191,79,491783,4003,179,47,67,0,71,601,1747,349,43,25849,89,13458481,281,41,131,113,373,853,0,6385261,353,139,379,132347,14081,2341,37,181,47,163,7159,1095161,0,0,3457,0,1454441,89,0,37,1999,5431,73,0,47,639167,0,11423,3853,0,821,1549,4271,3848947,0,131,53,5087,293,59699,12770843,14797,0,139,881,919,743891,708803,149,307,157,271,251,229,79087,2633,19477,107,9281,2062547,127,61,3219311,1733,101,83,496897,47,59,211,2251,71,8171,0,37,9533,653,4871,433,9239,61,41,193,67,124133,2591,37,241,2459,109,179,83,97,283,43,0,137,47,0,11083,157,3967,394201,111119,39272747,0,7699,353,37,0,199,439,61667,71,131,1447,5903,41,379,37,197,59,79,0,981769,449,151,0,337,443,0,1453,0,1039,0,71,10151,0,0,173,307,179,67,1439,43,79,313,0,57203,5281,53,547,23417,191,47,73,131,2953,101,103,5449,12163,617,35715367,1051,463,0,0,113,15679,6971,1667,593,43,181,227,59,8673377,0,97,89,41,389,53,149,106663,43,17483,109,107,654223,61,0,79,211,428023,53,985951,25589,10687,673,113,733,223,106243]),
  (229,100000000000000053287870990303533,1434,1440,[2013541,293,36373,2203,1117,12941,37,2767231,181,3011,419,96581,1373,89,0,249233,25411,0,0,127,617,251,59,599,4861,101,2671,15121,613,47,191,421,523,569,1487,53,107,5531,10229897,41,193,19073,0,43,73,2357,305131,269,709,6311,433,8445769,8209,41,47309,356549,647,2543,61,127,47,97,241,6029,27936187,3331,0,91099,0,1831493,94583,179,137,131,74736643,23741,557,41,59,22343,0,71,0,53,6397,73,7103,0,97,0,113,11789,463,43,0,0,67,197,19801,0,0,4271,3917,12853,47,0,3187,673,14897,177763,109,73,30599839,2843,59,137,41,0,103007,3053951,199,379,1538773,167,1759,113,41,70949,0,139,59,53,107,241,0,457,4334329,419,1783,4583,37,521,439,12245143,47,0,1103,0,310433,0,37,6637,73,4326937,147263,4339,67,4750087,83,113287,421,0,3373,53,1559,90617,59,2512459,51361,206917,0,2053,43,10771,37,89,627479,547,97,1427,412127,311,277,1152071,0,2861,2647,44879,0,157,757,487,131,113,0,18223,0,107,98251,1129,0,41,57791,2003,61,541,151477,37,83,3821,239,43,53,3361,139,0,7561,773,67,133303,0,73,227,308327,0,0,113,2557,389,47,7573,463,0,83,179,52999,0,379,41,3920509,101,0,37,4027,1861,3877,47,59419,811,0,151,3067,251,79,37,733,1741,18287,349,5077,61,1621,41,1290299,397,5466311,337,293,827,1811,6483931,2207,1153,2025917,971,47,71,43,0,67,0,353,197257,270271,1753,89,181,37307,73,37,47,0,0,61151,59,4423411,1939541,0,71,1150249,67,2339,1471,101,10079,8543,0,0,109,0,1597,23497,131,1879,41,18049,0,143443,2058409,1213,20149,37,1172179,0,0,53,0,783323,28627,59,823,157,0,1187,431,61,14721607,89,0,34919,181,71,0,233,37,547,154303,1063]),
  (230,100000000000000298992030272550421,1451,1454,[113,0,47,73,89,79,14731,71,0,61,41,11239,43,4447,83,229,179,863,429109,0,631,0,2309,257,0,61,23099,157,149,47,578213,2657,0,181,155473,113,155069,769,82207,127,109,37,557,67,151,0,139,41,1033,1693577,258995909,91781,28499,2185523,353,80779,197,271,101,0,2559101,2729,0,37,331,3390977,1117,63659,32587,1069,0,73,53,109,167,37,1968079,307,127,0,105863,1887019,67,0,41,4817,1789,47,2403301,21607063,36637,73,0,59,3739,37,0,1399,26029,4861,0,211,257,193,661,137,113359,0,41,0,130579,0,239,479,2697193,251,6029,1721,0,379,8542537,419,348001,179,79,84869,107,757,2731,2860757,37,47,71671,887,6473,151,131,293,2293,61,109,751,539167,43,67,66877,165877,0,601,59,227,53,431,229,1097,727,701,71,1019,2636449,47011933,971,67,571,83,21961,40006387,43,307,277,157,47,0,61,37,347,179,5519,16651,103,0,10043701,43,487,41,1907,1879,1709,0,472643,0,269,1087,89,61,97,241,1249,0,739,37,14813,53,3023,0,73,22067,1171,163,10987,113,0,149,103,747421,643,0,131,53,83,47,22109,954157,35171,79,0,107,2909,2920837,0,421,1223,37,137,0,0,563,265703,197,6361,59,109,45737,5867,9157,0,1277,47,809,89,43,263,419,367,13613,839,587,0,70429,139,28547,9677,479,139387,457,0,71,37,507882601,4973,613,73,1091,127,0,683,317,89,355783,0,189043,0,223,20029,79333,431,173,0,61,67,4423,47,2291917,59,79,211,478874519,50707,41,153719,17327,607,37,7349,149,523,54493,61,103,427058881,41,37,3461,4567,88261,328777,18803,7307,25639,443,191,593,619,0,929,107,0,989951,1466653,2994097,43,167,89,827,601,35543,5323,101,11279,337,248839,150503,30203,149159,2131,37,113,47,59,2081,0,0,0]),
  (231,85982514713000000011868153512411,1459,1464,[37,0,419,12995137,0,572461,20399,33589,79,41,67,109,7335701,307,0,15227,71,1889219,59,47,12007,0,231677,113123,61,131,269,447683,0,0,113,53,67,1103,5741,0,124363,661,6899,0,43,239,61,0,13693,6547,41,2677,73,0,1811,25243,283,263,137,43,941,37,46309,181,41,223,5653,47,53,3313,131,1153,653,37,2269,809,211,3594583,67,59,0,4157,151,311,3547,107,257,61,15241,173,1259,2213,449,2539,2027,937,37,2843677,0,67,331,73,6530177,7351,3373,41,86441,281,26711,37,1487,359,227,1039,857,787,7643,107,3529,53,4561,0,919,1140973,103,4297,35977,1319,151,37,233,71,19577,10329751,59,181711,13763,251,3221,2426761,67,43,47,41,61,683,617,65633,5783,92863,7823,0,59,82657,7237,0,439,193,1009,0,3581,79,61,3767,37,9677,73,58741,521,0,782473,0,769,293,311869,359020481,1979,43,5581,107,53,109,47,79,137,29201,347781673,191,73,21383,131,13583069,163,40361,5309,9491,101,167,14827,367,67,1949,223,179,43,2887,113,97,37,0,5023,1709,107,46679,61,0,71,43,0,263,25925773,157,1508489,47,252829,101,5147,10181,0,53,0,37,0,0,349,0,89,1478863,14897,620569,47,41,0,163,43,121361431,32687,25703,227,257306263,0,6947,2819,569,79,839,59,232417,1451,352301,4651,2185033,44201,37,278827,239,1523,0,197,0,61,601,379,4021,0,139,53,107,566999,5417,67,71,43,0,0,827,463,81689,2311,41,149,467,83,59,0,97,0,859,37,503,1223,43205681,541,389,38447,0,61,823,199,53,47,71473,347,83921,41,227,2393327,89,27457,809,73,43,1471,71,97,53,2389,1613,197,37,193,619,43,0,2749,45779,1091,0,0,4597,163,83,113,71,59,317,39581,0,167,1721,631,1187,47,127]),
  (232,8412123494621418000037703244464647009,1472,1478,[2283709,2447,167,489043,53,8971,137,0,13457,727,15139,13411,863,101,97,2022791,19289,37,2903,83,3881,53,151,0,32843,379,43,23893,329677,0,0,263,2901649,77647,293,41,773,6343,0,233,34739,401,61,1831,1163,10463,1409,0,41,397,149,3483349253,20885849,20261,37,6733,53,59,2741183,0,353,46687,0,163,307,191,43,360233,0,185533,1063661,0,53,0,73,0,3203,113,0,43,0,79,0,3989,41,383,1783,1301,3709,139,67,71,179,3469,2861,593,347,37,0,14831,16889,367,442151,86353,97,1303,1259,35099,101,103,312943,163,89,47,389,193183973,127,73,7039,43,0,37,140381,83,11923,1627,0,0,59,12157,30530543,26209,1279,0,61,97,8677,11353,81929,92707,101,143401,73,601,10723,43,16987,86923,1616983,41,267353,109,2207,3049,67,877,47,449,43,241,36683,151,317411,313,374447,2428891,37,53,2897,0,257,0,130769,67,131,0,1307,191,4211,71,34847,233,109,193,107,48673,0,0,37,114661,61,3460139,0,5355419,97,263,89,43876907,43,83,15313,229,3407,5007539,9391,17387,809,0,1861,167,227497,0,0,311,371311,74311,40577,139,521,173,10151,274973,8513,43,41,19497547,0,1423,4481,242863,211,409,101,439,149,37,67,8775647,9281,811,1787,5081,71,276847,751,53,982981,10357,0,479,653,151,8253079,32467,6793,1741,223,137,40387,701,43,839,53,8011,37,16249,1451,251,59,20219,269,79,105509,89,337,863,481417,11503,22405069,25794701,97,107,157,0,401,47,59,37,526637,179999,397,101,733,30803,131,727823,53,1313371,634807,41,151,47,61,293,103171,119563,8693,0,9547,127,167,97,55721,53,0,43,41179,19157,73,227,14891,61,0,331,37,83,29751881,1747,47,89,277,2213,0,19387,0,2737961,37,443,41,2027,109121,229,43,137,0,53,19991,19578617,107,41,0,571,359,269,43]),
  (233,8412123494621418000037816523162422361,1481,1484,[113,71,9437,2789,127,0,53,5227,67,0,41,97,769,18251,516437,0,739,1933,271,39773369,557,193,63559,9279313,112759,73,0,173,199,446309,1321,16729,107,284741,1181,175393,733111,41,1543,751,47,227,1499,0,229,43,439,37,77522981,907,383,89,0,337,491,457,53,64279,0,0,0,2819,449,1172803,137,487,0,101,36721,37,109,56501,0,431,32203,391693,3313,967,961871,241,163,0,47,43,83,523,41,71,29101,0,421273,73,157,79,3433,1146877,47,107,461,0,211,0,37,53,113,89,61,11412229,0,227,6661873,27779,149,179,0,812101,373,2179,389,509,0,61,41,4217,521,317,9868459,409,167,90731,0,8111,5483,109,43,284707,113,125921,121259,157,0,181,3701,0,131,7069,2681611,37,541,41,1531,239,71,64871,0,1093,1332671,73,127,0,59,0,33037,211,383,84347,179,37,14307383,859,4019,0,1409,251297,2243,4947871,155383,327493,61,167,150907,47,0,53,83,14851,89,1699,97,2441,0,67,107,8687953,0,1101917,251,52859809,41,0,2939291,0,10091,113,12799,139,75781,1009,1097,199,47,67,79,16333,103,71,8117,0,101,0,0,30557081,41,393581,33764849,941,20071409,773,137,148817,53,0,349,0,0,6216191,37,173,43,277,677,1911253,4174271,167261,191,97,2633,139,0,181,67,47,11197,1021,125789,4157,599,11933,5059,41,0,0,10799,2982149,442699,38569,109,66109,37,18041,41,67,269,556483,0,12452621,179,103,43,0,167,37,947,157,521,2141,2237,151,263,61,43,211,55172129,89,18097,307,239,47,241,727,0,2083,170581007,569,1039,0,191,59,1373,103,1662319,41,7213,137,0,37,227,112603,10247,0,1217,399227,59,0,107,71,0,1300153,0,1187,59441,43,1931,151,0,139,83,0,97,37,701,149,401,257921,113,53,131,61,0,89,37,1753,293,95361017,421,47]),
  (234,41437872381314257606197887444158151,1489,1495,[5639,101,41,241,0,7321,70621,373,23417,1723,10084847,43,487,474787,149,76481,53,4363,269,421,1709,113,7351,5507,2633,37,0,41,223,0,1993,73,71,6983,0,461,3103273,179,607,307,47,1456517,274423,41357,0,0,3797,109,48751,4017649,1163,0,73,0,47,827,239,0,1481,59,37,193,101,157,41183,839,0,173,5743,129289,1559,61,24677,0,21529,139,71,41,449,0,3541,37,11781593,46638421,0,743,67,659,61,1123,769,43,79,601,59,107,1093,131,53,519433,132241,16073,83,347,0,45707,0,9619,18311,353,59,23629,37,773,79,3571,40459,62233,980117,373,3463,2621,0,991,233,0,2058013,107,3407,137,0,3755053,26713,1277,7993,89,1421801,131,71,47,1301,43,0,1021,53,59,251,0,41,149,101,653,2579,1373,1607,647,89,1110349,53,79,313,97,211,8161,242201,43,13441,137,1087,132361,0,719,0,0,1767187,83,0,746167,0,43,37,47,89237,907,0,41,79,1747313,0,20717,433,2707,6299,257,233,0,617,863,61,49031,139,228731,761,71,99251,541,0,26981,857,383,47,41,0,5869,1668361,70571,353,277,59,5119,227,6727789,173,97,1091,593,47,7591,0,223,426763,1034123,971,12093581,0,0,0,2097917,33679,459257,0,55142447,8693,8219,139,7499,0,389,67,167,37,41,0,73,0,83,47,179,0,0,0,53,692821,37,41,14519,7489,47,1777,14969,0,257,0,191,151,103,181,587,947,0,0,2075779,199,0,283,3137,2789,317,0,107,61,1217,211,37,877,73,41981,43,3217,0,0,1171,83,0,12437,263,8116127,457,67,821,3931,8578907,97,754417,0,5705969,33823331,3361,73,7914131,0,688531,443,2053,107,89,3229,967,829,0,4057,1051,79,149,14419,101,103,43,133321,2647,853,176651,4729,109,10357,4441,73331,773,449,37,70327,80803,0])
]
private def gaps_27 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (235,7456010135224214288027004617105699023,1500,1506,[699059,118891,18793,139,61,506929,0,67,71,2153,6257,14177,0,0,977,37,41,1148977,229,1907,0,1272881,47,1163,0,463,53,2887,33479,9168409,59,20441,0,101,1171,107,197,1607981,1249,0,0,17761,113,23857,201413,641,103,0,67,750037,37,0,43,0,41,179,269,683,2339,97,311,126581681,673979,0,16333,10141,883,28229,1552567,1597,0,123401,277,37,71,353,53,89,43,12451,73,879199,0,0,37,1481,541,13099,257,0,0,22501,43,53,317,18749,6719,433,47,79,3217,61,2777,151,15461,1201,439,0,461,2414117,1433,585616481,47,0,1489,109,1447,757,0,71,43,97,15443,0,0,79,239,10290209,0,101,349,41,0,139,331,1777043,233,3539,471451,1193,47,137,41,971,887,113,109,97,821,1697,0,0,2531,127,479,61,193,89,907,2521,839,263,13151,199,179,373,107,109303,41,83,347,22613,0,3739,53,37,937,195931,24749,8609,3617641,200848547,137,787,92347,0,0,37,166871,53,1999871,4324127,1021,239,6911,43,0,1801,2347,44819,313,211,1068233,95233,0,191,233,19759,6689,43,4831,61,167,27109,0,113,6037,139,1760261,83,179,0,0,53,1231,10567,22233257,59,0,127,0,0,0,0,0,1279,1031,131,97,1783,47,0,0,1042849,37,41,10993,0,59,181,311,1926647,6841,1259,523,37,41,397,0,4177,390739,285161,2663,223,326479,107,0,5309,103,71,127,53,37382599,809,55691,36539753,395309,569269,664211,373,859,1523,73,1291,59,38393843,61,0,829,43,0,353,1531,173,41,7629529,67,313,0,647,0,7626539,0,1571,0,12923,6473,2707,587,383,37,1289,865871,227,2711,2350753,2741,41,0,0,0,0,257,1539569,47,22921,43,179,367,0,241,193,53,3414577,59,1867,79,601,83561,61,101,22751,37,173,109,73,157,677,4783,115211,271,43,47,67,141371,131,941]),
  (236,276052888052034540814577945522618777,1513,1518,[283,59,0,0,7219,7317619,101,3673,0,0,3191,41,37,491,293,61,2851,4051,109,153059,1697,97,41,167,137,4892359,271,47,0,43,463,73,0,67,193,53,3371,47,31663,3803,43,0,839,10091,5231,442721,61,97,9120277,563,3061,887,53,59,37,443,41,643,173,0,0,0,1669,22485263,43,47,7036207,107,0,59,127,5387,0,599,16787,157,881,1759,0,0,0,41,863,630593,53,37,0,4679,1433,131,223,1319,12841,661,0,0,25369301,71,0,39461,0,53,61,43,0,2633,1483,47,79,16729,0,337,109,297467,2136947269,593,71,43,41,1523,167,1117,47,379,431,101,571,0,1471,197,53,89057,1973,2029,97,386489,751,139,2411,89,37,0,0,26067673,1123,1999,770863,241,457,193,144883,37,67,43,1833131,191,1307,59,6163,768799,163,10687,47,151,0,41,294731,313,157,359,67,61,37,691,59,233,109,0,0,43,75377,127,137,5779,197,0,149,41,47,0,43,53,311,1283,33851,809,275911,0,15923,41,73,3917,47,131,37,407383,61,59,0,103,67,673,761,28051,37,43,89,0,1019,11807,419,79,72883,59,61,34211,67,317,47,5059,459113,4091,0,34190957,41,53,0,71,1553,4657,24556783,211,2819,47,2113,79,2293,37,431,373,29191,63493,0,0,1481,43,1279,2861,107,8269,63857,2896813,0,1949,61,271,3463,439,15083,113,73,29863,31357,67,53,389,353,4093,919,149,97,1753,0,0,307,61,2153,37,941179,2503,53,7573,73,839,1103,0,467,43,79,3119,127,1069,118913,113,139,103,421,97,2063293,43,19763,157,0,16477,41,29761,191453,179,0,173,383,5273,53,883,149,3499,0,191,3257,2557,461,1747,0,67,59,103,57923,239,0,13229,0,37,5975659,598789,2389,199,14107,23325623,9344891,43]),
  (237,372702466684388169491905753606863209,1526,1532,[107,71,43,215801,17957,449,0,1297,139,0,1578169,0,0,4229,43,229,151,137,14173,83,0,53,2354083,41513,0,359,61,0,37,127,254873,179,107,101,0,109,647,53,67,79,383,1543,89,757,73,491,317,61,97,6323,0,5303,37,13217,0,0,43,199,3449,1699,0,0,677,0,68729,10039,1049,14284001,47,271,71,73,0,457,127,0,53,41,60413,1018217,277,683,66931,47,1229,67,2753,61,59,37,1655377,337,27943,181,156677,113,43,227,2347,149,27508487,67,0,131,59,61,0,0,80681,47,21401,71,41,73,439,10141,421,0,859,3163,53,37,19201621,47,41,9923,89,827,113,2441,173,0,43,223,359,79,23813,59,2467,6438361,61,67,1993,398621569,48929483,163,41,0,1289,47,36131,751,1474843,0,59,0,1123,499,43,67,254329,14276347,103,37,0,193,0,516977,601,83,18950647,1187,71,0,4789,1979,787,0,1361,1352167,0,53,79,0,149,0,14423,379,11369,47,701,0,163,41,43,37,0,109,4344323,1009,21106213,0,0,32016373,47,2991883,3631,257,43,61,53,467,197,77383,139,0,118033,509,7823,1097,229,97,397,103,16427,49369,463501,53,109,173,41,0,167,199,0,71,809,317,0,73,353,7243,59,439,17785499,101,47,43,2543,0,37,1733,79,193153,103,41,523,67,59,53,37,6473,3389,1721,0,61,313,1301,1033,0,0,43,331,0,47,0,53,8806081,67,0,89,37,43,20887,47,1759,229,1553,9421,41,83,2351,113,3313,342077,71,61,2939,359311,0,41,101,54721,1195907,0,0,919,487,251,7841,59,631,1442627,47,37,149,71,983,6221,1653763,43,69263,389,0,37,41,1171,0,6701,151,241,101,0,2069,52757,36467,269,367,102013,48673,1129,152239,103,563,3769,59,0,0,1021,199,0,3643]),
  (238,31307166451381794253039197823141856017,1536,1541,[953,45263,397,109,923687,83,2009977,35569,107,8563,0,199,1963457,111871,89,0,67,0,37,0,6317,0,467,63281,1483,45737,0,20341,677,59,83,0,0,41,53,1399,4261,27059,67,47,1033,136303,73,0,3251,96457,79,10141,0,919,61,4523,37,601,139,179,389,41,0,263,853,0,0,241,223,3467,5512691,229,2447,11953,41,211,5519,0,1579,251,193,181,67,419,47,1213,171653,71,257,43,27089401,61,822893,22807,39709,9791,0,163,79,41,89,1607,97,1049,4339,6889859,191,69203,151,227,71,61,157,1377133,37,797,43,149,53,823,1301,829,79,1181,269,281,94427,617689,14389,101,43,101917,5669,97,0,137,421,0,41,127,7723,619,1448611,59,241,47,7503833,67,2593,8511383,37,1129,2083,144163,40471,2633,84827,12619,0,15619,0,1249,8329,307,760939,8641,149,0,53,43,2551,4801,0,0,109,71,0,59,227,73,103,500057,39293,691,413081,881,47,34537,0,101,181,0,1231,95789,0,53653,0,193,0,0,491,73,61,47161,211,178793,109,10407493,0,107,131,3779,2539,347401,37,53,71,113,0,0,9857,97,271,2901029,41,67,0,167,37,1913,139,16453,787,59,251,106260587,2017,0,0,83,1069,980489,71,9173,241739,599,4032901,163,43,571,577,37,1867,17152217,71039,5339603,0,26184113,523,61,35171,0,1187,220896791,41,89,1893823,0,79,0,2713,12743,32261,47,223,103,0,107,2242906291,56041,61,0,97,191,53,479,71,37,32803,911,269,241,0,131,12017476651,162419,0,953,100769,183259,5927,1307,149,41,127505437,4391,0,25867,251,739,21689959,0,467,43,0,130051,839381,233,199,347,7069,9794891,379,257,0,67,503,53,310027,131,127,61,0,709,29303,112571,0,0,59,751,239,11329,47,607,89,5387,1259,33749,8819,0,157,0,43,593,2393,139,0,47,0,234323,719,37,0,317,1787,19237]),
  (239,6432010186624466331038087741770304033,1544,1552,[13903,0,61331,139,134947,0,43,71,1667,1087,0,12637,0,107,37,61,317,193,47,0,83,223,181,5653,59,253531,71,97,379,41,149,761,821,4123303,61,593,101,1663,353,0,41,424169,863,80239,100259077,43,0,7547,6353,6863,1787,37,73,0,3313,0,7186987,4621,59167,173,307,1759,2087,239,53,233,50461,4201,811,0,10169,131,43,37,2543,373,1619,0,0,0,0,41,0,53,367,37,17231,1225657,9857,79,11593,2089,3373,1129,67,16477,14437,83,22259,1384337,607,0,0,571,37,152417,4937,331,0,17183,43,8461,108109,0,53,67,15889,59,0,47,149,2467,2148989,205627,7573,0,0,0,35897,61,673,53,1567,1259,997811,17239,7477,193,269,0,137,164419,11699,433,107,69877,16493,61,487,47,15671,43,37,192103,691,41,21961,58814603,1009,271,71,223,0,101,73,47,173,0,0,197,0,8689,59,3191,0,263,71593,643,67,97,1327,13241,28680749,7823,0,171889,211,73,61,16903,0,43,1423,9620993,2347,15277,0,89,2339,443,251,71,0,877,614297,97,0,233,349,107,53,659,58099,0,0,320237,67,41,437587,37,293,719,4418977,0,59,18741637,53,1229,383,41,0,1123,463,79,2767,47,0,67,199,0,61,37,43,0,0,103,179,167,0,3659,0,101,0,127,151,449,1978037,139,149,1579,0,1531,359,903919,249439,71,41,0,43,0,0,701,18251,0,433,5741,67,59,956273,312589,9613,43,67219,4397,0,12197,739,197,0,967,1193,372901,47,41,109,97,78901,2789,191,139,151,9497,149,4410019,10457,41,122267,10853,0,0,37,293,2069,31751,193,61,797,9783811,401,0,37,91237,0,271,53,29723,83,0,285731,998117,8861,41,0,587,71,0,47,20483,2333,0,0,307,107,103,1187639,1511,1446083,1653731,0,197,0,0,59,7863689,509,181,239,53,7335019,0,2281,89,113,73]),
  (240,100000000000000260577573511370419,1554,1558,[140057,263,61,151,337,97,2862941,137,53,43,67537,79,101,0,7649737,701,36299,0,431,73,22699,389,0,601,37,47,1559,239933,479,89,41521,751,153113,0,4327,97,9283,1201,283,61,0,0,593,12097,43651,2003,0,257,83,3391,59,409,1213,443,643,139,37,53,109,25889,2233031,113,287731,47,0,0,571,0,0,3061,0,41,36319,3897269,0,293,719,7853,6301,47,2287,107,79,1009,0,73,587,43,241,349,37,311,14293,4673,70793,41,557,26833,83,5086483,37,691,71,173,101,72685367,67,146407,1229,79,7691,881,421,3449,43,61,2213,15971,733,149,1117,59,47,519539,97,439,0,271,9715967,21187,0,28807,1171,0,0,131437,1607,0,53,1680839,151,0,0,0,859,1601,281,431,870049,47,7089403,43,53,66931,969679,0,1021,59,367,10091,18757,241,41257,136033,113,293,67,677,37,61,1039,3254527,569,1966163,409,197,79,0,204143,3119,41,383,223,151,5261,883,907,0,2473,0,131,47,673,39760967,104173,113,0,83,1093,373,1734353,0,43,1281961,67,149,30631,42509,1567,59,0,0,251,0,1811,132157,1123,0,7559,6451,0,2153,37,61,1031,379,59,283163,43,541,146213,53,4241,280513,0,773930497,421,661,547,73,84121,239,41,0,523,0,509,79,181,103,71,30341,766333,109,389,137,0,173,1279,59,139,113,307,67,8824351,37,43,0,43899839,619,0,83,22153,29917,107,1223,47,321221,53045507,0,41,0,2179,0,0,101,67,6007,0,331,47,1294609,1796021,1619,53,79,383,5807,985181,479701,37,22157,181,241,73,0,4253,277,0,691,631,337,127,227,6521,479,61,71,0,191,900607,130547,89,233,155621,0,226103,3947,4093,0,53,359,12241,1020419,3559,47,6263,5851,12611,229,1013569,0,149,0,7170883,103,87481,419,2713,83,73,727,0,3187,2351,0,2486833,41,37,19001,43]),
  (241,6432010186624466331037890175626823123,1560,1570,[0,432781,163,0,24917,0,43,101,0,11813,2347,18311,64489,27479,61,88853,2287,373,49109,2699,67,199,0,593,1949,47,3526513,0,137,233,41903,193,1609,439,192513199,97,89,0,41,103,143779,83,53,38609,599,43,911,557,157,37,4736803,683,14177,163,15643,9799967,541,37,67,3319,0,41,263,97,251203,0,127,0,103,43,2621,10979,2549,145477,313,41,2161,663049,2683,211,59,2801,0,29048893,107,4108453,449,3373,1488749,71,0,73,53,83,401,4967,9300637,47,283463,463,101,443,41,105019,18097,0,7302319,236461,0,6211,0,2791,0,79,197,41,2437,69403,523,6998447,67,433,18133891,43,97,4099,24461669,37,13931,3881,24179,316193,3200177,5237,147547,103,59,5557,673,47,631,3461,67,389,157,457,89,311,173,0,0,1877,163,31573,2783107,139,53,0,1279,1129,11483,0,37,461,0,0,439,83,0,59,1993,2579,761,71,41,131627,1367,4157,19447,1009,3541,0,47,37,79,125539,1613,53,157,0,0,479,4801,0,0,274648687,109,0,61,593,67,2079257,53,181,16881647,823,149,47269,16591301,431,3163,107,2040149,19609,0,37,71,0,379,929,0,0,241,73,0,89,103,0,151,2707,113,1186807,197,349,11329,2039,0,53,0,1217,47,71,311,43,59,31063,67,83,45557,271553,0,0,0,41,0,6404141,388057,79,12586633,1762771,0,389,187850671,28946303,37,313,0,43,9907621,641,98866429,347,0,709,3001,569,571,139,2179,43,21383,47,0,71,1879,37,239,157,487,0,6637,2478661,687413,1031,37,743,19081,0,227,41,1291,5935427,3989,0,0,67,0,43,290791,0,0,107,0,61,17383,13159,0,2113,1706141,419,137,2743007,1871,269,17657287,0,937,6911,79,5669,5197,97,59,53,157,73,1389749,401,409,257,251,127,397,7639,0,101,83,43,656839,71,53,59,0,37,103,47,821,2897,73,373,367,313,11699,3557987,41]),
  (242,27307268783383708251038715197989362083,1579,1589,[191,61,17726213,467,41,7589,1283,6481,13339,151,2243,179,3173089,2423,30072197,73,0,0,137,311,1619,9473,0,0,523,43,5519,0,37,0,19289,197,47,53,13187477,3307,139,3041,37,61,181,107,257,0,59,4519,0,2069,113,1721,44700839,180473,163,93789389,167911,41,353,2027,61,127,30013,73,461,0,59,997,263,3299,0,210857,1321,0,233,20663,317,47,1087,5323,83,2819,239,1613,109,41,53,0,347,67,360193,569,89,271,463,43,66361,12101407,523487,2903,907,65293,647,5805377,379,23327,121063,79,51893,22229,167317,37,457,325439,2699,227,1637,229,269,4231,337,89,9239,47,149,0,491,2237,1093,0,4228177,173,2657,821,155719,41,761,47,60167,1543,883,6641351,733,157,11491,769,0,93283,137,71,6833,1487,2393,2311,61,425813,0,83,101,1123,4201,0,11071,103,2467,53,37,251,353,1163,41,138403,167,14173,26993,51991,59,154733,479,47,0,79,0,11903,0,0,43,0,97,1187,373,19211,1133633,0,7103,1609,103,0,103903,0,37,3677,6484433,1471,79,0,47,829,107,1327,37,21143,59,697351,71,1559,156943,3709,241,73,101,27361,0,27103,43,881,8413289,0,1151,0,4251157,53,67,14938841,41,71,1233599,740237,293,383,48073,0,2262541,5351,3001,0,97,41,419,4049,41914507,0,43,89,919,859,229,193,601,163,1068887,175393,0,70849,757,53,0,43,181,59,37,186569,449,317,41,67,137,197,97,0,0,20123,37,0,257,499,109,1390331,34259,68483,173,103,43,52783,0,113,764993,439823,191,2753,71,0,3329,149533,134295127,0,107,311,3576673,10313,6793,53,2347,37,193,11369,3917,359,109,1801,19777,521,224617,59,0,349,281,79,1361,3061,11971,53,0,293,12251269,13062199,67,89,10133,59497,0,262109,61,377471,71,0,941,22783,0,45863,7039,47,0,397,73,191,163,383,615661,149381,41,53,269,8807,1051,0,1847,2351,0,43,37,4397])
]
private def gaps_28 : List (ℕ × ℕ × ℕ × ℕ × List ℕ) := [
  (243,72692156019487586823901322278362623,1594,1602,[971,347,41,43,353,37,131,139,313,293,1039,2423,2836103,173,127,1469141,4159,571,28309,99181,179,797,805031,6131,53,1759,89,113,0,2595353,251,109,2251,79,631,73,2713,37,101,1733,743,43,59,57662921,1879,67,263,0,357569,0,0,2444191,149,0,157,47,53,0,5791,59,37,47409949,18604913,113,109,281,1619,684559,0,0,863,0,5689,461,0,327004949,1171,21193,163,71,0,401,43,257,89,30762803,1483,0,176321,409,0,0,181,467,37,23311,282229,1871,149,107,97,599,73,449,53,0,37,191,24978929,14149,6203,353,0,41,0,0,16139,0,32503,0,18724787,3673,0,43,0,197,4733,131,263,123289,337,601,479,101,17027,83,43,21001,1571,0,733,659,41,61,563,71,0,181,389,229,0,307,59,1721,6703,7069,5507,1103,397,40994689,4448027,0,593,37,89,7889257,191,1123,127,3539,59,73,137,75821,60493,37,41,61,79,0,0,0,1999,0,179,0,47,167,71,41,149,2801,8663,97,27540871,101,113171,134741,1511,238481,1763803,211,3329,401,53,541,271,63709,233,449563,37,83,0,0,43,241,73,4129,0,569,53,3541,1741,190979,59,151,703673,2143,0,47,67,223,455717,10079,1201097,61,2903,149,113,1783,73727,68699,43,10729,881,0,0,307,0,0,2707,19457,13441,14749457,73013,565979,57271,1871677,1423,2213,1709,239,251,83,139,41,37,389,53,521,743,81629,12289,227,71,3167,37,59,0,827,146099,487,199,73,127,599,10657,101,181598237,587,41,0,1151,140351,277,2141,313,829,0,223,37,3187631,53,17327,249859,283,16901,0,61,3089,331,97,111497,25633,181,0,269,0,101,71,419006629,677,3216337,691,1201,193,0,17393,0,367,131,41,89,211,47,0,43,67,37,9941,188317,1747,137,3061,975743,191,0,61,2416717,0,2053,3217,179,233,0,613,1321319,48533,67,0,0,491,47,127,151,1621,197,41,1297,59,263,541]),
  (244,42535295865117307933000321919052715057,1607,1612,[41,137,37,71,149,47,271,23417,0,59,3061,577,61,0,257,293,461,109,1709,313,43,571,0,12277241,15787,79,241537,0,260179,227,18379,97,7499,4733,5641,0,101,0,2621,4801,196561,653,757,28439,14251,19183,353,47,1299029,0,0,67,0,499,581953,139,4876783,0,401,4364909,73628521,23899,41,107,181,73,17579,293621,61,4027,179,8861,37,10266629,67,0,41,5182897,563,127,0,37,2226197,1321,1266719,12829,14449,73,1523,263,18077,1291,0,257,1224851,2459,107,79,12906527,59,41,0,2243,103,83,61,1753,941,4463,2707,89,113,53,41759,16253,0,46819,163,37,59,131,52609,47,367,691,151597,179,61,14341,137,1493,134227,0,421,0,0,71,89,199,41,37,43,149,0,229,787,0,2380003,907,193,37,97,991,0,43,17387,1583,21906809,0,131,53,12583,101,61,1669,269,277,163,0,68680627,9181,79,271,59,7109,7016609,41,0,47,0,347,37483,157,61,0,503,37,631,149,5494091,41,19543,0,641,53,167,0,107,67,0,71,73,16183,13859,2557,19753,0,53,59,11719,223,0,137,3643,1597,1097,1433,3533,43,47,165719,73,1787,89443,5521,74311,1733,157,0,0,103,181,117937,457,179,769,173,127,6802027,131,379,18329,123449,79,0,167,2549,431611,0,113,3323,47,2647,41,271,283,151,911861,0,67,43,211,2687,107,761,59,815713,0,101957,4386637,25303,36943,6833,89,811,61,10973,0,11683697,0,131,1933,59,197,13441,83,22783,71,37,509,41,90379,79,0,0,90023,24203,67,461,89,281,349,229127,4999,0,0,1621,37,0,0,463,0,127,0,101,113,971,983,0,0,37,2017,4651,149,0,193,13109,359,1153,0,34471,617,4679,409237,381943,137,1301,0,0,0,283,181,37,4993,3049,5851,367,31573,47,43,71,113,37321,53,7177,317,467,1303,431,2797,255473,19697,6665537,5393,541,5879,15264533,2161,59,353,157]),
  (245,67499859160952759182934453284757411,1617,1622,[1283,5521,1669,41,2309,71,3779,9601,53,83,127,59,61,0,14831,389,571,1409,0,0,949021,109,149,379,619,0,0,269,47,94559,43,1499,3527,22123,107,7894723,22039,757,2087,0,607,173,12823,192029,0,875543,37,0,172759,22691,71,331,2731,61,439,41,4733,47,2213,53,37,2595097,271,0,1733,191,97,149,0,43,73,2503,47,962119,30577,314543,199,37,1113491,43,0,8933,981961,114781,557,127,311,131,37,41,173,0,241,67,809,19882427,1187,10771,4523,4691,59,0,0,0,1117,61,50890327,0,0,5209,36479,37,71,0,41,12413,59,433,569,193,521,754399,0,97,661,1459,0,305021,41,131,317,13331,6197,887,0,73,67,53,14683,0,47,547,397,21529,197,103,43,5236579,28529623,6907,0,89069,3571,97,1367,59,67,37,43,2740999,83,78646433,373,89,10819163,962441,7193,223,5647,2161,1697,79,54983,20771,7509241,2237,0,71,977,61,613,0,16533169,109,2549,53,15263,27583,0,281,877,89,41,211,0,54497,14851,181,43,71,53,0,1087,0,210209,113,131617,3167,59,169523,97,283,1091,37,0,8803,109,67,1291,0,175211,3042857,359,43,47,317,107,7241183,6619,487,967,0,607909,227,43,0,35291,101,0,97,6687773,69119,151,482711,29423,8431,37,52121,53,0,0,307,0,8761,17387,2039,1373,1627,67,107,367,103099,43,1787,0,73,0,47,101,3917,61,42841,34403,509,35267,311,41,5189,521,1746263,137,37,47,4727687,163,23327,83,72893,2939207,239,1069,61,79,11519,193,53,15733,283,28057,85453,5581,103,43,64579,719,0,271,113,9473,0,139,73,241,0,263,79,127,7127,67,0,137,197,89,37,61,131,71,1231,53,359,103,59,11863,0,863,31307,149,219607,0,5039,3863,320953,307,2683,53,2477,0,0,1217,2069,269,41,443,598691,12108737,233,112919,883,0,6469,37,26717,101,419,2023171,79,5843,131,3551489,47,59,1097]),
  (246,100000000000000198406213134042271,1626,1634,[83,109,73607,691,500483,1171,37,53,0,2819,21031079,193,8543,197,5311703,563,0,419,9127,0,491,173,113,541,53,83,67,0,961313,41,2311,0,181,6689,43,1093,0,0,5581,33678523,211,0,89,34297,157,131,0,347,3943,15313,37,3602021,9346301,151,113,73,0,3469,15083,1871,227,287321,311,710951,557,127,59,79,167,313,461,270913,37,0,0,0,41,5381,1083449,1993,1367,25171,179,37,480517,67,2953,307,686687,2693,0,16931,5417,97,821,103,311827,149,71,367,41,61,70870907,211,469193,997,409,125591,0,139,4821241,1801,55163,449,41,47491,3203,53,47,3779929,0,71,137,107,0,40487,263,379,389,677,227,109,15319,769,10601,28019,0,46261,5569,0,41,37,61,101,419,16223,929,0,0,47,0,49037,0,347,43,277,1667,0,163,7630577,61,0,0,137,79,13259,1321,1861,6949,4397,683,90749,101,383,59,41,173,0,353,919,463,97,654541,47563,37,193,2003,67,12037,73,349,197,43,479,8563,0,0,54013,613,241,53,4649,509,38299727,1103,0,163,8419,4451,0,461,0,175727,97,281,0,24243743,53,1531,2389967,4703,37,271,107,2409859,13381,40289,1009,83,12269,761,71,43,109,397,211,73,47,139,79,151,269,20151407,10211,0,8353,0,57923,53,12823,71,61,5399,11959,4523,7393,89,127,1894163,0,113,0,41,59,653,6771487,30744737,54311,0,61,0,337039,216263,37,7687,47,11329,0,149,109843,316859,173,103,79,53699,37,107,353,41,439,743,4937,191,71,3701,43,109,127,28765049,233,5639,97,4871,13859,433,79,37,43,67,3167,772391,0,103,8147,71,11527249,59,0,547,107,1494037,1755707,172169,131,101,569,0,151,262741,67,3361,0,20856007,47,0,797,0,41,89,859,52391,0,254197,53,241,0,4621,688097,399149,27581,541,467,11460523,443,2591,79,451831,154943,24919,181,347,47,61,2347421,89,4909,1951,521,307,299681,67,1877,59]),
  (247,800321148231448212078039011631971893423,1642,1647,[2287937,101,0,89,0,18089,1051,0,37,107,61,73,0,2689,0,953,41,0,151,67,7529,52196981,3675131,113,71,0,942583,9127,83,397,34981,547,523,0,571,748817,281,8623,199,0,599,41,53,107,37,1451,10247,47,59,331,251,529579,612713,41,139,0,2617,30697,53,3583,47,52691,302551,409,70729,37,131,263,36761,0,43,43457,431,179,239,47320883,149,86249,185767,307,83,67,3289241,60631,59,2539,13697,182423,3723227,313,41,443,0,1019,1697,113,101,0,757,227,200387923,4211,463,83,0,2719,53,79,4813,37,881,0,0,89,373,0,184463,226399031,1307,137,1627,29851,293,283,15427,15227,13259,0,557,653,173923,7309,47,127,607,0,59,7027,97,353,0,4139,37,877,619,1820747,280187,0,0,397,51283,290701,41,163,53,101,167,5653,1648237,0,0,0,1831,0,1619,41,37,349,97,0,10103,0,1811,47,0,71,27647,79,5260873,139,0,313,131,739,53,43,73,47,389,0,46714919,89,43607,347,61,155657,0,582601,37,103,0,163,281,11789,13163,0,571,59,0,0,2969,2221,0,0,2239,0,71,199,11317,0,1823,2454889,139,673,443,0,229,233,1181,113,0,0,69401,971,6481,0,41,1993,0,67,59,0,29753,89,157,353,61927,61,211,43,0,73,1249,97,7577,197,47,0,103,1049,0,41,1555633,43,1319,37,401,269,10853,0,349,47,79,251,41,28661,145267,3557,53,5750399,71,0,137,109,61,0,7507333,179,239,773,859,1021,0,587,157,59,53,233,41,0,47,67,43,83,139,0,167,461,1429,126067,37,3209,287437,0,59,1801,9857,439,73,1511,709,67,4428913,0,2909,821,0,487,457,43,1657,113,431,37,1613,14549,151,0,248861,41,271,8731,92153,61,1117,0,37,149,53,49670941,44839,454483,11489,769,613,103,0,0,307,17099,0,0,0,1693,61,577,76579,2273,0,128693,137,43,257,2591,83694937,467,7499753,8431]),
  (248,6934096655940312638376831709094450537963,1653,1657,[3181,0,0,43,617,53,283277,167,0,208001,83,0,0,0,223,9479,97,67,89,1487,53,523,821,6619,216649,1056073,18713,43,277,7621,0,0,35361083,229847,1307,149,3851,6737,919,37,41,12277061,0,2851,144773,1933,2719,79,71,59,47,401,509,157,2423,379,0,227,387727,4167341,0,0,37,431,41,239,7607,347,43,548347,71,53,3109,109,0,0,0,41,231631,131,67,39209,0,139,18454837,4597,59,73,127,0,853,0,0,47,107,2671,37,173,61,0,0,1535717,181,89,59,53,109,859121,0,43,1201,5387177,0,829,10891,83,461,1301,61,2909,0,397,907,399059,47,0,421,63647,0,0,163,0,37,73,691,3067,71,47,1123,639703,41,0,571,0,2473,79,211,563,3617,157,349,337,41,61,73,18233,179,89,59,467,43,33053,67,37,2203,97,995539,19051,53,191,22643,0,61,149,197,37,0,0,71,311,1523099,2273,557,0,193,43,281,970133,83,0,41,0,2383,41927267,59,13423967,0,73,19483,0,43,71,210209,67,0,0,113,47,331,37,61,179,139,72649,53,79,1501177,787,22063,73,223,47,107,67,719,43,389,71293,41,21925567,1171,37,6113,1283,0,7333,177539,89,43,83,46573,2014549,40037,37,0,59,1049,53,0,733,343253,41,515597,461,25057,103,0,10620439,626623,823,149,22567,739,0,0,27179,0,1063,95231,199,1009,0,281,271,101,0,37,163,727,257,1873,61,97,67,241,379,79,2341,41,0,47,32083,2572153,0,53,1217,37,0,173039,27617,43,43321,56519,47,71,149,1146823,1571,1373,53,0,70199,83,43,131,12527,103,11059,653,67,3251447,41,0,953,181049509,73,37,2593,37783,313,47,79,211,0,61,41,83,12779687,971,1481,53,89,1249,419,151,1286581,47,197,73,59,479,6173,23747,127,79,659,647,0,217069,101,233,51118481,4409,5987,59,71,82924123,61]),
  (249,262648228503590002090516853342150727107,1663,1669,[73,8101,37,0,444109,547,71,6545713,331,67,5685523,239,7757,61,199,0,59,43,97,149,37511,53,89,107,37,439,71,47,0,43,1123,41,59,37,14529299,0,53,257,1489,0,47,41,146291,173,6803,0,67,1109,61,823,0,43,37,419,557,109,821,661,18287,0,139,919,337,127,647,46133,683,373,137,131,199,0,0,18618191,0,41,47,479,53,1523,59,71,397,37,3697,8610659,43,23873,2333,0,0,797947,37,113,61,41,177791,43,2045761,67,167,47,11251,137,191,14364307,53,11497,41,8273,883,59,351079,61,47,0,1601023,109,54881,67,277,53,71,947,211,0,37,38676493,3329,59,0,158663,101,41,12347,601,6263,0,43,0,173,7297,79,103,47,71,89,9491,29641,37,19507,109,462827,1291,58967,1993,53,151,0,0,1487,334651,37,113,43,3517,0,59,33767,163,0,61,41,373,419,103,641,43,25667,619,0,96331,67,631,139,50599,1579,433,47,71,887,73,2789,6323,0,37,911,10891,62753,113,269,571,0,0,167,1723,53,3061,0,181,61,1009,107,41,359,0,116791,15331,1201,43,38651,109,239,59,47129,67,1447,2678101,409,197,61,9521,137,329123,47,0,509,0,0,179,149,230551,577,50177,0,523,307,541,67,0,218521,12097,15451,94111,317,1091,53,71,809,26517839,101,870811,727,857,41,0,0,0,37,257,3557,401,2038313,113,3846653,0,429397,283,0,0,17551,59,185819,2099,3407,83,73,668111,61,439,41,461,0,389,47,414737,179,127,491,421,0,23473,1741,43,0,173,431,2341,0,171043,136193,67,0,0,207491,0,233,89,179693,0,79,349,293,1783,6899,47,53,101,71,359,3310721,6689,397,14639,136337,9887,1793941,5717,0,13235389,37,227,762577,0,105211,89,1453,101149,19861,0,131,6450133,1907,14423,0,73,59,10973,5167,241,967,53,1657,4676767,538931,167,305470351,1217561,1851463,2053,360089,41,44273,859,97,37,103,0,163,199]),
  (250,788326121815785006036180708580338289,1675,1679,[31153,0,0,71,263,139,0,527868254177543,323717,0,3557,19542071,0,61,59,107671,1489,1129,593,233,251,2713,101,36373,431,11587,467,3529,37,43,83,103,47,379,751,1045801,8669,569,2324419,658309,53,30661,135193,9628063,1382309,9787,283,34213,389,1109,179,0,653,101,44647,41,0,887,149,67,20029,0,47,3163,151,109,120889,61,1531,181,11801567,1332949,421,37,937,157,79,317,1322117,0,143527,163,186253,0,61,726307,53,171327601,41,3877,2851,503,0,43,6869,37,239,109,197,0,13337,149,20691667,0,83,127,4217,7517,2242217,509,1170709,491,9479,41,167,659,97,0,0,59,53,3673,89,7621,6190367,401,463,0,82609,163,43,721397,0,1746581,1453,1096097,2749,10613,37,4197821,1097,47591,113,905999,43,12541,1427,182041,61819,5261,71,641,0,191,743,59,83,0,773,1154737,0,9349,47,0,41,0,347,1777,53,239,45053,1543,17981,59,0,37,97,2939,61,67,2411,0,521,53,43,19282633,0,1409,523,15538321,3299,0,227,661,71,79,37,21223261,7109,67,8839,5087809,151,19309,89,97,2731,0,59,727,179,5056151,349,139,0,71,0,103,787,79,503611,107,331,127,131,43,1709,41,3049,0,45949,7542763,14638289,37,3172439,61,101,601,149,199,41113,67,1163,229,277,587,3719,47,793517,457,34123,35027,2659,173,0,0,2467,83939,139,269,2693,67,257,137,227,41,37,73,9781,67433,281,419,0,1693,19289,188011,47,47713,891439,197,353,5849,53,163,1103,193350211,9157,241,107,265813,56501,7079,43,40499,151,0,101,2719,0,35632897,9203,930211,67,41,137,0,20269,13751,1559,0,547,1291,0,53,1657,3491,47,1621,107,179,251917,251,71,5807,101,0,149,211,43,19663529,0,14303,73,0,59,12763,221873,41,127,4903,38219717,2837803,7507,37,6073,61,1060019,141179,241679,0,0,0,8513,0,113143,2963479,2477,367,173,937,3323,613,47,3041,67,61,79,26406059,19139,89,4049,1880327,253607,0,59,0,179,47,1186411])
]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_0_ok : checkGaps 19 gaps_0 = true := by decide +kernel
private lemma gaps_0_len : gaps_0.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_1_ok : checkGaps 27 gaps_1 = true := by decide +kernel
private lemma gaps_1_len : gaps_1.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_2_ok : checkGaps 35 gaps_2 = true := by decide +kernel
private lemma gaps_2_len : gaps_2.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_3_ok : checkGaps 43 gaps_3 = true := by decide +kernel
private lemma gaps_3_len : gaps_3.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_4_ok : checkGaps 51 gaps_4 = true := by decide +kernel
private lemma gaps_4_len : gaps_4.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_5_ok : checkGaps 59 gaps_5 = true := by decide +kernel
private lemma gaps_5_len : gaps_5.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_6_ok : checkGaps 67 gaps_6 = true := by decide +kernel
private lemma gaps_6_len : gaps_6.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_7_ok : checkGaps 75 gaps_7 = true := by decide +kernel
private lemma gaps_7_len : gaps_7.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_8_ok : checkGaps 83 gaps_8 = true := by decide +kernel
private lemma gaps_8_len : gaps_8.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_9_ok : checkGaps 91 gaps_9 = true := by decide +kernel
private lemma gaps_9_len : gaps_9.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_10_ok : checkGaps 99 gaps_10 = true := by decide +kernel
private lemma gaps_10_len : gaps_10.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_11_ok : checkGaps 107 gaps_11 = true := by decide +kernel
private lemma gaps_11_len : gaps_11.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_12_ok : checkGaps 115 gaps_12 = true := by decide +kernel
private lemma gaps_12_len : gaps_12.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_13_ok : checkGaps 123 gaps_13 = true := by decide +kernel
private lemma gaps_13_len : gaps_13.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_14_ok : checkGaps 131 gaps_14 = true := by decide +kernel
private lemma gaps_14_len : gaps_14.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_15_ok : checkGaps 139 gaps_15 = true := by decide +kernel
private lemma gaps_15_len : gaps_15.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_16_ok : checkGaps 147 gaps_16 = true := by decide +kernel
private lemma gaps_16_len : gaps_16.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_17_ok : checkGaps 155 gaps_17 = true := by decide +kernel
private lemma gaps_17_len : gaps_17.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_18_ok : checkGaps 163 gaps_18 = true := by decide +kernel
private lemma gaps_18_len : gaps_18.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_19_ok : checkGaps 171 gaps_19 = true := by decide +kernel
private lemma gaps_19_len : gaps_19.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_20_ok : checkGaps 179 gaps_20 = true := by decide +kernel
private lemma gaps_20_len : gaps_20.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_21_ok : checkGaps 187 gaps_21 = true := by decide +kernel
private lemma gaps_21_len : gaps_21.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_22_ok : checkGaps 195 gaps_22 = true := by decide +kernel
private lemma gaps_22_len : gaps_22.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_23_ok : checkGaps 203 gaps_23 = true := by decide +kernel
private lemma gaps_23_len : gaps_23.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_24_ok : checkGaps 211 gaps_24 = true := by decide +kernel
private lemma gaps_24_len : gaps_24.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_25_ok : checkGaps 219 gaps_25 = true := by decide +kernel
private lemma gaps_25_len : gaps_25.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_26_ok : checkGaps 227 gaps_26 = true := by decide +kernel
private lemma gaps_26_len : gaps_26.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_27_ok : checkGaps 235 gaps_27 = true := by decide +kernel
private lemma gaps_27_len : gaps_27.length = 8 := by decide +kernel
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
private lemma gaps_28_ok : checkGaps 243 gaps_28 = true := by decide +kernel
private lemma gaps_28_len : gaps_28.length = 8 := by decide +kernel

end OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a392116_R1_H1_R1_H2_R1.H1 := by
  open OMA.Proof_oeis_a392116_R1_H1_R1_H2_R1_H1 in
  intro k hlo hhi
  if h0 : k < 27 then
    have hi' : k - 19 < gaps_0.length := by rw [gaps_0_len]; omega
    have hg := checkGaps_get 19 gaps_0 (k - 19) hi' gaps_0_ok
    exact gap_of_checkGap (by omega) (by simpa [show 19 + (k - 19) = k by omega] using hg)
  else
  if h1 : k < 35 then
    have hi' : k - 27 < gaps_1.length := by rw [gaps_1_len]; omega
    have hg := checkGaps_get 27 gaps_1 (k - 27) hi' gaps_1_ok
    exact gap_of_checkGap (by omega) (by simpa [show 27 + (k - 27) = k by omega] using hg)
  else
  if h2 : k < 43 then
    have hi' : k - 35 < gaps_2.length := by rw [gaps_2_len]; omega
    have hg := checkGaps_get 35 gaps_2 (k - 35) hi' gaps_2_ok
    exact gap_of_checkGap (by omega) (by simpa [show 35 + (k - 35) = k by omega] using hg)
  else
  if h3 : k < 51 then
    have hi' : k - 43 < gaps_3.length := by rw [gaps_3_len]; omega
    have hg := checkGaps_get 43 gaps_3 (k - 43) hi' gaps_3_ok
    exact gap_of_checkGap (by omega) (by simpa [show 43 + (k - 43) = k by omega] using hg)
  else
  if h4 : k < 59 then
    have hi' : k - 51 < gaps_4.length := by rw [gaps_4_len]; omega
    have hg := checkGaps_get 51 gaps_4 (k - 51) hi' gaps_4_ok
    exact gap_of_checkGap (by omega) (by simpa [show 51 + (k - 51) = k by omega] using hg)
  else
  if h5 : k < 67 then
    have hi' : k - 59 < gaps_5.length := by rw [gaps_5_len]; omega
    have hg := checkGaps_get 59 gaps_5 (k - 59) hi' gaps_5_ok
    exact gap_of_checkGap (by omega) (by simpa [show 59 + (k - 59) = k by omega] using hg)
  else
  if h6 : k < 75 then
    have hi' : k - 67 < gaps_6.length := by rw [gaps_6_len]; omega
    have hg := checkGaps_get 67 gaps_6 (k - 67) hi' gaps_6_ok
    exact gap_of_checkGap (by omega) (by simpa [show 67 + (k - 67) = k by omega] using hg)
  else
  if h7 : k < 83 then
    have hi' : k - 75 < gaps_7.length := by rw [gaps_7_len]; omega
    have hg := checkGaps_get 75 gaps_7 (k - 75) hi' gaps_7_ok
    exact gap_of_checkGap (by omega) (by simpa [show 75 + (k - 75) = k by omega] using hg)
  else
  if h8 : k < 91 then
    have hi' : k - 83 < gaps_8.length := by rw [gaps_8_len]; omega
    have hg := checkGaps_get 83 gaps_8 (k - 83) hi' gaps_8_ok
    exact gap_of_checkGap (by omega) (by simpa [show 83 + (k - 83) = k by omega] using hg)
  else
  if h9 : k < 99 then
    have hi' : k - 91 < gaps_9.length := by rw [gaps_9_len]; omega
    have hg := checkGaps_get 91 gaps_9 (k - 91) hi' gaps_9_ok
    exact gap_of_checkGap (by omega) (by simpa [show 91 + (k - 91) = k by omega] using hg)
  else
  if h10 : k < 107 then
    have hi' : k - 99 < gaps_10.length := by rw [gaps_10_len]; omega
    have hg := checkGaps_get 99 gaps_10 (k - 99) hi' gaps_10_ok
    exact gap_of_checkGap (by omega) (by simpa [show 99 + (k - 99) = k by omega] using hg)
  else
  if h11 : k < 115 then
    have hi' : k - 107 < gaps_11.length := by rw [gaps_11_len]; omega
    have hg := checkGaps_get 107 gaps_11 (k - 107) hi' gaps_11_ok
    exact gap_of_checkGap (by omega) (by simpa [show 107 + (k - 107) = k by omega] using hg)
  else
  if h12 : k < 123 then
    have hi' : k - 115 < gaps_12.length := by rw [gaps_12_len]; omega
    have hg := checkGaps_get 115 gaps_12 (k - 115) hi' gaps_12_ok
    exact gap_of_checkGap (by omega) (by simpa [show 115 + (k - 115) = k by omega] using hg)
  else
  if h13 : k < 131 then
    have hi' : k - 123 < gaps_13.length := by rw [gaps_13_len]; omega
    have hg := checkGaps_get 123 gaps_13 (k - 123) hi' gaps_13_ok
    exact gap_of_checkGap (by omega) (by simpa [show 123 + (k - 123) = k by omega] using hg)
  else
  if h14 : k < 139 then
    have hi' : k - 131 < gaps_14.length := by rw [gaps_14_len]; omega
    have hg := checkGaps_get 131 gaps_14 (k - 131) hi' gaps_14_ok
    exact gap_of_checkGap (by omega) (by simpa [show 131 + (k - 131) = k by omega] using hg)
  else
  if h15 : k < 147 then
    have hi' : k - 139 < gaps_15.length := by rw [gaps_15_len]; omega
    have hg := checkGaps_get 139 gaps_15 (k - 139) hi' gaps_15_ok
    exact gap_of_checkGap (by omega) (by simpa [show 139 + (k - 139) = k by omega] using hg)
  else
  if h16 : k < 155 then
    have hi' : k - 147 < gaps_16.length := by rw [gaps_16_len]; omega
    have hg := checkGaps_get 147 gaps_16 (k - 147) hi' gaps_16_ok
    exact gap_of_checkGap (by omega) (by simpa [show 147 + (k - 147) = k by omega] using hg)
  else
  if h17 : k < 163 then
    have hi' : k - 155 < gaps_17.length := by rw [gaps_17_len]; omega
    have hg := checkGaps_get 155 gaps_17 (k - 155) hi' gaps_17_ok
    exact gap_of_checkGap (by omega) (by simpa [show 155 + (k - 155) = k by omega] using hg)
  else
  if h18 : k < 171 then
    have hi' : k - 163 < gaps_18.length := by rw [gaps_18_len]; omega
    have hg := checkGaps_get 163 gaps_18 (k - 163) hi' gaps_18_ok
    exact gap_of_checkGap (by omega) (by simpa [show 163 + (k - 163) = k by omega] using hg)
  else
  if h19 : k < 179 then
    have hi' : k - 171 < gaps_19.length := by rw [gaps_19_len]; omega
    have hg := checkGaps_get 171 gaps_19 (k - 171) hi' gaps_19_ok
    exact gap_of_checkGap (by omega) (by simpa [show 171 + (k - 171) = k by omega] using hg)
  else
  if h20 : k < 187 then
    have hi' : k - 179 < gaps_20.length := by rw [gaps_20_len]; omega
    have hg := checkGaps_get 179 gaps_20 (k - 179) hi' gaps_20_ok
    exact gap_of_checkGap (by omega) (by simpa [show 179 + (k - 179) = k by omega] using hg)
  else
  if h21 : k < 195 then
    have hi' : k - 187 < gaps_21.length := by rw [gaps_21_len]; omega
    have hg := checkGaps_get 187 gaps_21 (k - 187) hi' gaps_21_ok
    exact gap_of_checkGap (by omega) (by simpa [show 187 + (k - 187) = k by omega] using hg)
  else
  if h22 : k < 203 then
    have hi' : k - 195 < gaps_22.length := by rw [gaps_22_len]; omega
    have hg := checkGaps_get 195 gaps_22 (k - 195) hi' gaps_22_ok
    exact gap_of_checkGap (by omega) (by simpa [show 195 + (k - 195) = k by omega] using hg)
  else
  if h23 : k < 211 then
    have hi' : k - 203 < gaps_23.length := by rw [gaps_23_len]; omega
    have hg := checkGaps_get 203 gaps_23 (k - 203) hi' gaps_23_ok
    exact gap_of_checkGap (by omega) (by simpa [show 203 + (k - 203) = k by omega] using hg)
  else
  if h24 : k < 219 then
    have hi' : k - 211 < gaps_24.length := by rw [gaps_24_len]; omega
    have hg := checkGaps_get 211 gaps_24 (k - 211) hi' gaps_24_ok
    exact gap_of_checkGap (by omega) (by simpa [show 211 + (k - 211) = k by omega] using hg)
  else
  if h25 : k < 227 then
    have hi' : k - 219 < gaps_25.length := by rw [gaps_25_len]; omega
    have hg := checkGaps_get 219 gaps_25 (k - 219) hi' gaps_25_ok
    exact gap_of_checkGap (by omega) (by simpa [show 219 + (k - 219) = k by omega] using hg)
  else
  if h26 : k < 235 then
    have hi' : k - 227 < gaps_26.length := by rw [gaps_26_len]; omega
    have hg := checkGaps_get 227 gaps_26 (k - 227) hi' gaps_26_ok
    exact gap_of_checkGap (by omega) (by simpa [show 227 + (k - 227) = k by omega] using hg)
  else
  if h27 : k < 243 then
    have hi' : k - 235 < gaps_27.length := by rw [gaps_27_len]; omega
    have hg := checkGaps_get 235 gaps_27 (k - 235) hi' gaps_27_ok
    exact gap_of_checkGap (by omega) (by simpa [show 235 + (k - 235) = k by omega] using hg)
  else
  if h28 : k < 251 then
    have hi' : k - 243 < gaps_28.length := by rw [gaps_28_len]; omega
    have hg := checkGaps_get 243 gaps_28 (k - 243) hi' gaps_28_ok
    exact gap_of_checkGap (by omega) (by simpa [show 243 + (k - 243) = k by omega] using hg)
  else
    omega
