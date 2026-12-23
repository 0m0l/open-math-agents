import Mathlib.Data.Nat.Prime.Basic

namespace OMA.S_mo_275360

/-- The profinite completion `ℤ̂ = lim_{n ≥ 1} ℤ / nℤ`, modeling the unramified
Galois group `Gal(K^unr / K) ≅ Gal(𝔽̄_q / 𝔽_q)` of a non-archimedean local field. -/
structure ZHat where
  val : (n : ℕ) → 0 < n → ℕ
  lt : ∀ n hn, val n hn < n
  compat : ∀ m n hm hn, m ∣ n → val n hn % m = val m hm

/-- Zero element of `ℤ̂`. -/
def zhatZero : ZHat where
  val _ _ := 0
  lt _ hn := hn
  compat _ _ _ _ _ := Nat.zero_mod _

/-- Addition in `ℤ̂`, defined componentwise modulo every `n > 0`. -/
def zhatAdd (x y : ZHat) : ZHat where
  val n hn := (x.val n hn + y.val n hn) % n
  lt n hn := Nat.mod_lt _ hn
  compat m n hm hn hdiv := by
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod, x.compat m n hm hn hdiv,
      y.compat m n hm hn hdiv]

/-- Canonical embedding `ℤ → ℤ̂`, sending `1` to the arithmetic Frobenius. -/
def zhatIntCast (k : ℤ) : ZHat where
  val n _ := (k % (n : ℤ)).toNat
  lt n hn := by
    have hnZ : (0 : ℤ) < (n : ℤ) := by omega
    have h1 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
    have h2 : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k hnZ
    omega
  compat m n hm hn hdiv := by
    obtain ⟨q, rfl⟩ := hdiv
    have h1 : 0 ≤ k % ((m * q : ℕ) : ℤ) := Int.emod_nonneg k (by omega)
    have h2 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by omega)
    have hmod : (k % ((m * q : ℕ) : ℤ)) % (m : ℤ) = k % (m : ℤ) := by
      have hcast : ((m * q : ℕ) : ℤ) = (m : ℤ) * (q : ℤ) := Int.natCast_mul m q
      rw [hcast, Int.emod_emod_of_dvd k ⟨(q : ℤ), rfl⟩]
    have htoNat : (((k % ((m * q : ℕ) : ℤ)).toNat % m : ℕ) : ℤ) =
        (k % ((m * q : ℕ) : ℤ)) % (m : ℤ) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg h1]
    omega

/-- The geometric Frobenius `Frob_geom = -1 ∈ ℤ̂`, inverse to the arithmetic Frobenius. -/
def frobGeom : ZHat :=
  zhatIntCast (-1)

/-- The group of `p`-adic units `ℤ_p^× = lim_{k ≥ 0} (ℤ / p^k ℤ)^×`. -/
structure PadicUnit (p : ℕ) where
  digit : ℕ → ℕ
  lt : ∀ k, digit k < p ^ k
  compat : ∀ k, digit (k + 1) % p ^ k = digit k
  coprime : Nat.Coprime (digit 1) p

/-- Multiplicative identity `1 ∈ ℤ_p^×`. -/
def padicUnitOne {p : ℕ} (hp : p.Prime) : PadicUnit p where
  digit k := 1 % p ^ k
  lt k := Nat.mod_lt 1 (Nat.pow_pos hp.pos)
  compat k := Nat.mod_mod_of_dvd 1 (Nat.pow_dvd_pow p (Nat.le_succ k))
  coprime := by
    have h1 : 1 % p ^ 1 = 1 := by
      rw [Nat.pow_one]
      exact Nat.mod_eq_of_lt hp.one_lt
    rw [h1]
    exact Nat.coprime_one_left p

/-- Multiplication in `ℤ_p^×`, defined componentwise modulo every `p^k`. -/
def padicUnitMul {p : ℕ} (hp : p.Prime) (u v : PadicUnit p) : PadicUnit p where
  digit k := (u.digit k * v.digit k) % p ^ k
  lt k := Nat.mod_lt _ (Nat.pow_pos hp.pos)
  compat k := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (Nat.le_succ k)), Nat.mul_mod,
      u.compat k, v.compat k]
  coprime := by
    rw [Nat.pow_one, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact u.coprime.mul_left v.coprime

/-- The multiplicative group `ℚ_p^× ≅ ℤ × ℤ_p^×`, decomposed into `p`-adic valuation
and `p`-adic unit part. -/
structure PadicRatNz (p : ℕ) where
  val : ℤ
  unit : PadicUnit p

/-- Multiplicative identity `1 = p^0 · 1 ∈ ℚ_p^×`. -/
def padicRatOne {p : ℕ} (hp : p.Prime) : PadicRatNz p :=
  ⟨0, padicUnitOne hp⟩

/-- Multiplication in `ℚ_p^×`. -/
def padicRatMul {p : ℕ} (hp : p.Prime) (x y : PadicRatNz p) : PadicRatNz p :=
  ⟨x.val + y.val, padicUnitMul hp x.unit y.unit⟩

/-- A continuous unramified `p`-adic Galois character `χ : ℤ̂ → ℚ_p^×`, where continuity
means every basic open neighborhood `U_k = { (0, u) | u ≡ 1 (mod p^k) }` of `1 ∈ ℚ_p^×`
contains the image of some open subgroup `m ℤ̂` of `ℤ̂`. -/
structure ContUnramChar (p : ℕ) (hp : p.Prime) where
  toFun : ZHat → PadicRatNz p
  map_zero : toFun zhatZero = padicRatOne hp
  map_add : ∀ x y, toFun (zhatAdd x y) = padicRatMul hp (toFun x) (toFun y)
  cont : ∀ k : ℕ, ∃ m : ℕ, ∃ hm : 0 < m, ∀ x : ZHat,
    x.val m hm = 0 → (toFun x).val = 0 ∧ (toFun x).unit.digit k = 1 % p ^ k

/-- An unramified character on the Weil group quotient `W_K / I_K ≅ ℤ` with values in `ℚ_p^×`. -/
structure WeilUnramChar (p : ℕ) (hp : p.Prime) where
  toFun : ℤ → PadicRatNz p
  map_zero : toFun 0 = padicRatOne hp
  map_add : ∀ a b, toFun (a + b) = padicRatMul hp (toFun a) (toFun b)

/-- Main theorem for `mo-275360` (*unramified character*):
For every prime `p`:
1. Every continuous unramified `p`-adic Galois character `χ : ℤ̂ → ℚ_p^×` sends the
   geometric Frobenius `frobGeom` to a `p`-adic unit (`val = 0`), and every `u ∈ ℤ_p^×`
   determines a unique continuous unramified character `unr(u)` with `unr(u)(frobGeom) = u`.
2. Every `x ∈ ℚ_p^×` determines a unique unramified Weil character `χ_W : ℤ → ℚ_p^×`
   with `χ_W(-1) = x`, and `χ_W` extends to a continuous Galois character `ℤ̂ → ℚ_p^×`
   if and only if `x.val = 0`.
3. In particular, the uniformizer `p = (1, 1) ∈ ℚ_p^×` defines a Weil character that
   admits no continuous extension to `ℤ̂`. -/
theorem main :
    (∀ (p : ℕ) (hp : p.Prime),
      (∀ χ : ContUnramChar p hp, (χ.toFun frobGeom).val = 0) ∧
      (∀ u : PadicUnit p,
        ∃ χ : ContUnramChar p hp,
          χ.toFun frobGeom = ⟨0, u⟩ ∧
          ∀ χ' : ContUnramChar p hp,
            χ'.toFun frobGeom = ⟨0, u⟩ → ∀ z : ZHat, χ'.toFun z = χ.toFun z)) ∧
    (∀ (p : ℕ) (hp : p.Prime) (x : PadicRatNz p),
      (∃ χW : WeilUnramChar p hp,
        χW.toFun (-1) = x ∧
        ∀ χW' : WeilUnramChar p hp,
          χW'.toFun (-1) = x → ∀ n : ℤ, χW'.toFun n = χW.toFun n) ∧
      (∀ χW : WeilUnramChar p hp, χW.toFun (-1) = x →
        ((∃ χ : ContUnramChar p hp, ∀ n : ℤ, χ.toFun (zhatIntCast n) = χW.toFun n) ↔
          x.val = 0))) ∧
    (∀ (p : ℕ) (hp : p.Prime),
      (∃ χW : WeilUnramChar p hp, χW.toFun (-1) = ⟨1, padicUnitOne hp⟩) ∧
      ¬ ∃ χ : ContUnramChar p hp, χ.toFun frobGeom = ⟨1, padicUnitOne hp⟩) := by
  sorry

end OMA.S_mo_275360
