import OMAStatements.S_mo_275360
import Mathlib

namespace OMA.P_mo_275360
open OMA.S_mo_275360

/-- Euler exponent at level `k` -/
def E (p k : ℕ) : ℕ := Nat.totient (p ^ k)

theorem Epos {p : ℕ} (hp : p.Prime) (k : ℕ) : 0 < E p k :=
  Nat.totient_pos.2 (pow_pos hp.pos k)

theorem Edvd (p k : ℕ) : E p k ∣ E p (k + 1) :=
  Nat.totient_dvd_of_dvd (pow_dvd_pow p (Nat.le_succ k))

/-- canonical natural representative of an integer modulo `n` -/
def ex (n : ℕ) (j : ℤ) : ℕ := (j % (n : ℤ)).toNat

theorem ex_modEq {n : ℕ} (hn : 0 < n) (j : ℤ) : ((ex n j : ℕ) : ℤ) ≡ j [ZMOD (n : ℤ)] := by
  unfold ex
  rw [Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))]
  exact Int.mod_modEq j n

theorem pow_congr_le {x q e a b : ℕ} (hx : x ^ e ≡ 1 [MOD q]) (hab : a ≤ b)
    (h : a ≡ b [MOD e]) : x ^ a ≡ x ^ b [MOD q] := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hab).1 h
  have hb : b = a + e * t := by omega
  rw [hb, pow_add, pow_mul]
  have h1 : (x ^ e) ^ t ≡ 1 [MOD q] := by
    have h0 := hx.pow t
    rwa [one_pow] at h0
  have h2 := (h1.mul_left (x ^ a)).symm
  rw [mul_one] at h2
  exact h2

theorem pow_congr {x q e a b : ℕ} (hx : x ^ e ≡ 1 [MOD q])
    (h : (a : ℤ) ≡ b [ZMOD (e : ℤ)]) : x ^ a % q = x ^ b % q := by
  have h' : a ≡ b [MOD e] := Int.natCast_modEq_iff.1 h
  rcases le_total a b with hab | hab
  · exact pow_congr_le hx hab h'
  · exact (pow_congr_le hx hab h'.symm).symm

theorem inv_unique (q c c' g : ℕ) (hc : c < q) (hc' : c' < q)
    (h : (c * g) % q = 1 % q) (h' : (c' * g) % q = 1 % q) : c = c' := by
  have e1 : c ≡ c * (c' * g) [MOD q] := by
    have h0 := (Nat.ModEq.mul_left c (show c' * g ≡ 1 [MOD q] from h')).symm
    rwa [mul_one] at h0
  have e2 : c * (c' * g) ≡ c' [MOD q] := by
    have h0 := Nat.ModEq.mul_left c' (show c * g ≡ 1 [MOD q] from h)
    rw [mul_one] at h0
    rw [show c * (c' * g) = c' * (c * g) by ring]
    exact h0
  exact (e1.trans e2).eq_of_lt_of_lt hc hc'

section units
variable {p : ℕ}

theorem punit_ext (u v : PadicUnit p) (h : ∀ k, u.digit k = v.digit k) : u = v := by
  obtain ⟨d, _, _, _⟩ := u
  obtain ⟨d', _, _, _⟩ := v
  have e : d = d' := funext h
  subst e; rfl

theorem rat_ext (x y : PadicRatNz p) (hv : x.val = y.val)
    (hd : ∀ k, x.unit.digit k = y.unit.digit k) : x = y := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  have e1 : a = b := hv
  have e2 : u = v := punit_ext u v hd
  rw [e1, e2]

theorem digit_mod_p (u : PadicUnit p) : ∀ k, u.digit (k + 1) % p = u.digit 1 := by
  intro k
  induction k with
  | zero => exact Nat.mod_eq_of_lt (by have h := u.lt 1; rwa [pow_one] at h)
  | succ k ih =>
    have h := u.compat (k + 1)
    calc u.digit (k + 1 + 1) % p = u.digit (k + 1 + 1) % p ^ (k + 1) % p :=
          (Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero k))).symm
      _ = u.digit (k + 1) % p := by rw [h]
      _ = u.digit 1 := ih

theorem coprime_digit (u : PadicUnit p) (k : ℕ) : Nat.Coprime (u.digit k) (p ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    apply Nat.Coprime.pow_right
    have h := digit_mod_p u k
    have hc := u.coprime
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h]
    exact hc

theorem euler (u : PadicUnit p) (k : ℕ) : u.digit k ^ E p k ≡ 1 [MOD p ^ k] :=
  Nat.ModEq.pow_totient (coprime_digit u k)

theorem dg_congr (u : PadicUnit p) (k : ℕ) {a b : ℕ} (h : (a : ℤ) ≡ b [ZMOD (E p k : ℤ)]) :
    u.digit k ^ a % p ^ k = u.digit k ^ b % p ^ k :=
  pow_congr (euler u k) h

theorem Pc (hp : p.Prime) (u : PadicUnit p) (k : ℕ) {j j' : ℤ}
    (h : j ≡ j' [ZMOD (E p k : ℤ)]) :
    u.digit k ^ ex (E p k) j % p ^ k = u.digit k ^ ex (E p k) j' % p ^ k :=
  dg_congr u k (((ex_modEq (Epos hp k) j).trans h).trans (ex_modEq (Epos hp k) j').symm)

theorem P1 (u : PadicUnit p) (k : ℕ) : u.digit k ^ ex (E p k) 0 % p ^ k = 1 % p ^ k := by
  simp [ex]

theorem P2 (hp : p.Prime) (u : PadicUnit p) (k : ℕ) (a b : ℤ) :
    u.digit k ^ ex (E p k) (a + b) % p ^ k =
      (u.digit k ^ ex (E p k) a % p ^ k * (u.digit k ^ ex (E p k) b % p ^ k)) % p ^ k := by
  rw [← Nat.mul_mod, ← pow_add]
  apply dg_congr
  push_cast
  exact (ex_modEq (Epos hp k) (a + b)).trans
    ((ex_modEq (Epos hp k) a).add (ex_modEq (Epos hp k) b)).symm

theorem P3 (hp : p.Prime) (u : PadicUnit p) (k : ℕ) :
    u.digit k ^ ex (E p k) 1 % p ^ k = u.digit k := by
  have h := dg_congr u k (a := ex (E p k) 1) (b := 1)
    (by simpa using ex_modEq (Epos hp k) 1)
  rw [h, pow_one]
  exact Nat.mod_eq_of_lt (u.lt k)

/-- power of a unit by a compatible family of exponents -/
def upowS (hp : p.Prime) (u : PadicUnit p) (j : ℕ → ℤ)
    (h : ∀ k, j (k + 1) ≡ j k [ZMOD (E p k : ℤ)]) : PadicUnit p where
  digit k := u.digit k ^ ex (E p k) (j k) % p ^ k
  lt k := Nat.mod_lt _ (pow_pos hp.pos k)
  compat k := by
    show u.digit (k + 1) ^ ex (E p (k + 1)) (j (k + 1)) % p ^ (k + 1) % p ^ k =
      u.digit k ^ ex (E p k) (j k) % p ^ k
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ k)), Nat.pow_mod (u.digit (k + 1)),
      u.compat k]
    apply dg_congr
    have h1 := ex_modEq (Epos hp (k + 1)) (j (k + 1))
    have h2 : ((ex (E p (k + 1)) (j (k + 1)) : ℕ) : ℤ) ≡ j (k + 1) [ZMOD (E p k : ℤ)] :=
      Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (Edvd p k)) h1
    exact (h2.trans (h k)).trans (ex_modEq (Epos hp k) (j k)).symm
  coprime := by
    show Nat.Coprime (u.digit 1 ^ ex (E p 1) (j 1) % p ^ 1) p
    rw [Nat.pow_one, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact Nat.Coprime.pow_left _ u.coprime

open Classical in
/-- total version of `upowS` -/
noncomputable def upow (hp : p.Prime) (u : PadicUnit p) (j : ℕ → ℤ) : PadicUnit p :=
  if h : ∀ k, j (k + 1) ≡ j k [ZMOD (E p k : ℤ)] then upowS hp u j h else u

theorem upow_digit (hp : p.Prime) (u : PadicUnit p) (j : ℕ → ℤ)
    (h : ∀ k, j (k + 1) ≡ j k [ZMOD (E p k : ℤ)]) (k : ℕ) :
    (upow hp u j).digit k = u.digit k ^ ex (E p k) (j k) % p ^ k := by
  unfold upow
  rw [dif_pos h]
  rfl

end units

/-! ### multiples in `ZHat` and the Frobenius -/

/-- natural multiples -/
def zsm (x : ZHat) : ℕ → ZHat
  | 0 => zhatZero
  | n + 1 => zhatAdd (zsm x n) x

theorem zsm_val (x : ZHat) (n m : ℕ) (hm : 0 < m) :
    (zsm x n).val m hm = (n * x.val m hm) % m := by
  induction n with
  | zero => show (0 : ℕ) = _; simp
  | succ n ih =>
    show ((zsm x n).val m hm + x.val m hm) % m = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem frob_val (n : ℕ) (hn : 0 < n) : frobGeom.val n hn = n - 1 := by
  have h : ((n : ℤ) - 1 + (-1) * n) % n = n - 1 := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  have h' : (-1 : ℤ) % (n : ℤ) = n - 1 := by
    rw [← h]; congr 1; ring
  show ((-1 : ℤ) % (n : ℤ)).toNat = n - 1
  rw [h']; omega

section chars
variable {p : ℕ} {hp : p.Prime}

theorem chi_zsm_val (χ : ContUnramChar p hp) (x : ZHat) (n : ℕ) :
    (χ.toFun (zsm x n)).val = n * (χ.toFun x).val := by
  induction n with
  | zero =>
    show (χ.toFun zhatZero).val = _
    rw [χ.map_zero]; show (0 : ℤ) = _; simp
  | succ n ih =>
    show (χ.toFun (zhatAdd (zsm x n) x)).val = _
    rw [χ.map_add]
    show (χ.toFun (zsm x n)).val + (χ.toFun x).val = _
    rw [ih]; push_cast; ring

theorem chi_zsm_digit (χ : ContUnramChar p hp) (x : ZHat) (n k : ℕ) :
    (χ.toFun (zsm x n)).unit.digit k = (χ.toFun x).unit.digit k ^ n % p ^ k := by
  induction n with
  | zero =>
    show (χ.toFun zhatZero).unit.digit k = _
    rw [χ.map_zero]; show 1 % p ^ k = _; simp
  | succ n ih =>
    show (χ.toFun (zhatAdd (zsm x n) x)).unit.digit k = _
    rw [χ.map_add]
    show ((χ.toFun (zsm x n)).unit.digit k * (χ.toFun x).unit.digit k) % p ^ k = _
    rw [ih, Nat.mod_mul_mod, pow_succ]

theorem frob_val0 (χ : ContUnramChar p hp) : (χ.toFun frobGeom).val = 0 := by
  obtain ⟨m, hm, h⟩ := χ.cont 0
  have h1 := (h (zsm frobGeom m) (by rw [zsm_val]; exact Nat.mul_mod_right _ _)).1
  rw [chi_zsm_val] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exfalso; have : (m : ℤ) ≠ 0 := by omega
    exact this h2
  · exact h2

theorem U (χ : ContUnramChar p hp) (k : ℕ) : ∃ m, 0 < m ∧ ∀ M (hM : 0 < M), m ∣ M →
    ∀ z : ZHat, (χ.toFun z).val = 0 ∧
      ((χ.toFun z).unit.digit k * (χ.toFun frobGeom).unit.digit k ^ z.val M hM) % p ^ k =
        1 % p ^ k := by
  obtain ⟨m, hm, h⟩ := χ.cont k
  refine ⟨m, hm, fun M hM hdiv z => ?_⟩
  have hyM : (zhatAdd z (zsm frobGeom (z.val M hM))).val M hM = 0 := by
    show (z.val M hM + (zsm frobGeom (z.val M hM)).val M hM) % M = 0
    rw [zsm_val, frob_val, Nat.add_mod_mod]
    have hM1 : M = (M - 1) + 1 := by omega
    have e : z.val M hM + z.val M hM * (M - 1) = z.val M hM * M := by
      calc z.val M hM + z.val M hM * (M - 1) = z.val M hM * ((M - 1) + 1) := by ring
        _ = z.val M hM * M := by rw [← hM1]
    rw [e]; exact Nat.mul_mod_left _ _
  have hym : (zhatAdd z (zsm frobGeom (z.val M hM))).val m hm = 0 := by
    rw [← ZHat.compat _ m M hm hM hdiv, hyM]; exact Nat.zero_mod _
  obtain ⟨hv, hd⟩ := h _ hym
  rw [χ.map_add] at hv hd
  have hv' : (χ.toFun z).val + (χ.toFun (zsm frobGeom (z.val M hM))).val = 0 := hv
  rw [chi_zsm_val, frob_val0 χ, mul_zero, add_zero] at hv'
  have hd' : ((χ.toFun z).unit.digit k *
      (χ.toFun (zsm frobGeom (z.val M hM))).unit.digit k) % p ^ k = 1 % p ^ k := hd
  rw [chi_zsm_digit, Nat.mul_mod_mod] at hd'
  exact ⟨hv', hd'⟩

end chars

/-! ### the continuous character attached to a unit -/

section construct
variable {p : ℕ}

theorem jz_compat (hp : p.Prime) (z : ZHat) : ∀ k,
    -((z.val (E p (k + 1)) (Epos hp (k + 1)) : ℕ) : ℤ) ≡
      -((z.val (E p k) (Epos hp k) : ℕ) : ℤ) [ZMOD (E p k : ℤ)] := by
  intro k
  have h := z.compat (E p k) (E p (k + 1)) (Epos hp k) (Epos hp (k + 1)) (Edvd p k)
  apply Int.ModEq.neg
  rw [← h, Int.natCast_emod]
  exact (Int.mod_modEq _ _).symm

/-- `z ↦ u ^ (-z)` -/
noncomputable def chiFun (hp : p.Prime) (u : PadicUnit p) (z : ZHat) : PadicRatNz p :=
  ⟨0, upow hp u (fun k => -((z.val (E p k) (Epos hp k) : ℕ) : ℤ))⟩

theorem chiFun_digit (hp : p.Prime) (u : PadicUnit p) (z : ZHat) (k : ℕ) :
    (chiFun hp u z).unit.digit k =
      u.digit k ^ ex (E p k) (-((z.val (E p k) (Epos hp k) : ℕ) : ℤ)) % p ^ k :=
  upow_digit hp u _ (jz_compat hp z) k

/-- the character `unr(u)` -/
noncomputable def chiU (hp : p.Prime) (u : PadicUnit p) : ContUnramChar p hp where
  toFun := chiFun hp u
  map_zero := by
    apply rat_ext
    · rfl
    · intro k
      rw [chiFun_digit]
      show u.digit k ^ ex (E p k) (-((0 : ℕ) : ℤ)) % p ^ k = 1 % p ^ k
      simp [ex]
  map_add x y := by
    apply rat_ext
    · show (0 : ℤ) = 0 + 0
      simp
    · intro k
      show (chiFun hp u (zhatAdd x y)).unit.digit k =
        ((chiFun hp u x).unit.digit k * (chiFun hp u y).unit.digit k) % p ^ k
      rw [chiFun_digit, chiFun_digit, chiFun_digit, ← P2 hp]
      apply Pc hp
      show -(((x.val (E p k) (Epos hp k) + y.val (E p k) (Epos hp k)) % E p k : ℕ) : ℤ) ≡
        -((x.val (E p k) (Epos hp k) : ℕ) : ℤ) + -((y.val (E p k) (Epos hp k) : ℕ) : ℤ)
          [ZMOD (E p k : ℤ)]
      rw [Int.natCast_emod, ← neg_add]
      apply Int.ModEq.neg
      push_cast
      exact Int.mod_modEq _ _
  cont k := by
    refine ⟨E p k, Epos hp k, fun x hx => ⟨rfl, ?_⟩⟩
    rw [chiFun_digit, hx]
    simp [ex]

theorem chiU_frob (hp : p.Prime) (u : PadicUnit p) : (chiU hp u).toFun frobGeom = ⟨0, u⟩ := by
  apply rat_ext
  · rfl
  · intro k
    show (chiFun hp u frobGeom).unit.digit k = u.digit k
    rw [chiFun_digit, frob_val]
    refine (Pc hp u k (j' := 1) ?_).trans (P3 hp u k)
    have hE := Epos hp k
    rw [Int.modEq_iff_dvd]
    refine ⟨1, ?_⟩
    have : ((E p k - 1 : ℕ) : ℤ) = (E p k : ℤ) - 1 := by omega
    rw [this]; ring

theorem cont_unique (hp : p.Prime) (u : PadicUnit p) (χ' : ContUnramChar p hp)
    (h : χ'.toFun frobGeom = ⟨0, u⟩) (z : ZHat) : χ'.toFun z = (chiU hp u).toFun z := by
  apply rat_ext
  · obtain ⟨m, hm, H⟩ := U χ' 0
    rw [(H m hm (dvd_refl m) z).1]; rfl
  · intro k
    obtain ⟨m, hm, H⟩ := U χ' k
    obtain ⟨m', hm', H'⟩ := U (chiU hp u) k
    have hM : 0 < m * m' := Nat.mul_pos hm hm'
    obtain ⟨_, h1⟩ := H (m * m') hM (dvd_mul_right _ _) z
    obtain ⟨_, h2⟩ := H' (m * m') hM (dvd_mul_left _ _) z
    rw [h] at h1
    rw [chiU_frob] at h2
    exact inv_unique _ _ _ _ (PadicUnit.lt _ k) (PadicUnit.lt _ k) h1 h2

/-! ### Weil characters -/

/-- `n ↦ x ^ (-n)` -/
noncomputable def weilFun (hp : p.Prime) (x : PadicRatNz p) (n : ℤ) : PadicRatNz p :=
  ⟨-n * x.val, upow hp x.unit (fun _ => -n)⟩

theorem weilFun_digit (hp : p.Prime) (x : PadicRatNz p) (n : ℤ) (k : ℕ) :
    (weilFun hp x n).unit.digit k = x.unit.digit k ^ ex (E p k) (-n) % p ^ k :=
  upow_digit hp x.unit _ (fun _ => Int.ModEq.refl _) k

theorem weil_zero (hp : p.Prime) (x : PadicRatNz p) : weilFun hp x 0 = padicRatOne hp := by
  apply rat_ext
  · show -(0 : ℤ) * x.val = 0
    simp
  · intro k
    rw [weilFun_digit]
    show x.unit.digit k ^ ex (E p k) (-0) % p ^ k = 1 % p ^ k
    simp [ex]

theorem weil_add (hp : p.Prime) (x : PadicRatNz p) (a b : ℤ) :
    weilFun hp x (a + b) = padicRatMul hp (weilFun hp x a) (weilFun hp x b) := by
  apply rat_ext
  · show -(a + b) * x.val = -a * x.val + -b * x.val
    ring
  · intro k
    show (weilFun hp x (a + b)).unit.digit k =
      ((weilFun hp x a).unit.digit k * (weilFun hp x b).unit.digit k) % p ^ k
    rw [weilFun_digit, weilFun_digit, weilFun_digit, show -(a + b) = -a + -b by ring]
    exact P2 hp _ k _ _

theorem weil_neg_one (hp : p.Prime) (x : PadicRatNz p) : weilFun hp x (-1) = x := by
  apply rat_ext
  · show -(-1 : ℤ) * x.val = x.val
    ring
  · intro k
    rw [weilFun_digit, show -(-1 : ℤ) = 1 by norm_num]
    exact P3 hp _ k

/-- the Weil character with `χ(-1) = x` -/
noncomputable def weilChar (hp : p.Prime) (x : PadicRatNz p) : WeilUnramChar p hp where
  toFun := weilFun hp x
  map_zero := weil_zero hp x
  map_add := weil_add hp x

theorem hom_val (f : ℤ → ℤ) (hf : ∀ a b, f (a + b) = f a + f b) (n : ℤ) :
    f n = -n * f (-1) := by
  have h0 : f 0 = 0 := by have h := hf 0 0; rw [add_zero] at h; linarith
  have h1 : f 1 = -f (-1) := by
    have h := hf 1 (-1); rw [show (1 : ℤ) + -1 = 0 by norm_num, h0] at h; linarith
  refine Int.induction_on n ?_ ?_ ?_
  · rw [h0]; ring
  · intro i ih; rw [hf, ih, h1]; ring
  · intro i ih
    rw [show -(i : ℤ) - 1 = -i + -1 by ring, hf, ih]; ring

theorem hom_digit (q : ℕ) (g G : ℤ → ℕ) (hg : ∀ a b, g (a + b) = (g a * g b) % q)
    (hG : ∀ a b, G (a + b) = (G a * G b) % q) (g0 : g 0 = 1 % q) (G0 : G 0 = 1 % q)
    (gl : ∀ n, g n < q) (Gl : ∀ n, G n < q) (hm1 : g (-1) = G (-1)) (n : ℤ) : g n = G n := by
  have h1 : g 1 = G 1 := by
    apply inv_unique q (g 1) (G 1) (g (-1)) (gl 1) (Gl 1)
    · rw [← hg, show (1 : ℤ) + -1 = 0 by norm_num, g0]
    · rw [hm1, ← hG, show (1 : ℤ) + -1 = 0 by norm_num, G0]
  refine Int.induction_on n ?_ ?_ ?_
  · rw [g0, G0]
  · intro i ih; rw [hg, hG, ih, h1]
  · intro i ih
    rw [show -(i : ℤ) - 1 = -i + -1 by ring, hg, hG, ih, hm1]

theorem weil_unique (hp : p.Prime) (x : PadicRatNz p) (χW : WeilUnramChar p hp)
    (hx : χW.toFun (-1) = x) (n : ℤ) : χW.toFun n = weilFun hp x n := by
  apply rat_ext
  · have h := hom_val (fun n => (χW.toFun n).val)
      (fun a b => by show (χW.toFun (a + b)).val = _; rw [χW.map_add]; rfl) n
    show (χW.toFun n).val = -n * x.val
    rw [← hx]; exact h
  · intro k
    refine hom_digit (p ^ k) (fun n => (χW.toFun n).unit.digit k)
      (fun n => (weilFun hp x n).unit.digit k) ?_ ?_ ?_ ?_ ?_ ?_ ?_ n
    · intro a b; show (χW.toFun (a + b)).unit.digit k = _; rw [χW.map_add]; rfl
    · intro a b; show (weilFun hp x (a + b)).unit.digit k = _; rw [weil_add]; rfl
    · show (χW.toFun 0).unit.digit k = _; rw [χW.map_zero]; rfl
    · show (weilFun hp x 0).unit.digit k = _; rw [weil_zero]; rfl
    · intro n; exact PadicUnit.lt _ k
    · intro n; exact PadicUnit.lt _ k
    · show (χW.toFun (-1)).unit.digit k = (weilFun hp x (-1)).unit.digit k
      rw [hx, weil_neg_one]

theorem extend (hp : p.Prime) (x : PadicRatNz p) (h0 : x.val = 0) (n : ℤ) :
    (chiU hp x.unit).toFun (zhatIntCast n) = weilFun hp x n := by
  apply rat_ext
  · show (0 : ℤ) = -n * x.val
    rw [h0]; ring
  · intro k
    show (chiFun hp x.unit (zhatIntCast n)).unit.digit k = _
    rw [chiFun_digit, weilFun_digit]
    apply Pc hp
    show -(((n % (E p k : ℤ)).toNat : ℕ) : ℤ) ≡ -n [ZMOD (E p k : ℤ)]
    have hE := Epos hp k
    rw [Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))]
    exact (Int.mod_modEq n _).neg

end construct

end OMA.P_mo_275360

open OMA.S_mo_275360 OMA.P_mo_275360 in
/-- Characters are powers of the Frobenius image: unit powers are built digitwise with Euler exponents, and continuity plus density of the Frobenius multiples forces valuation zero and uniqueness. -/
theorem OMA.solution : type_of% @OMA.S_mo_275360.main := by
  refine ⟨fun p hp => ⟨fun χ => frob_val0 χ, fun u => ⟨chiU hp u, chiU_frob hp u,
      fun χ' h z => cont_unique hp u χ' h z⟩⟩,
    fun p hp x => ⟨⟨weilChar hp x, weil_neg_one hp x,
      fun χW' h n => weil_unique hp x χW' h n⟩, fun χW hx => ⟨?_, ?_⟩⟩,
    fun p hp => ⟨⟨weilChar hp _, weil_neg_one hp _⟩, ?_⟩⟩
  · rintro ⟨χ, hχ⟩
    have h1 := frob_val0 χ
    have e : χ.toFun frobGeom = x := (hχ (-1)).trans hx
    rw [e] at h1; exact h1
  · intro h0
    refine ⟨chiU hp x.unit, fun n => ?_⟩
    rw [weil_unique hp x χW hx n]
    exact extend hp x h0 n
  · rintro ⟨χ, h⟩
    have h1 := frob_val0 χ
    rw [h] at h1
    exact absurd h1 (by norm_num)
