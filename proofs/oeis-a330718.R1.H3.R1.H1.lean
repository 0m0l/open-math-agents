import OMAReductions.R_oeis_a330718_R1_H3_R1
import Mathlib

/-!
# Proof of oeis-a330718.R1.H3.R1.H1

We classify all positive integers `n` for which `3`, `19`, or `53` divides the reduced
numerator `a n` of `S n = ∑ k ∈ Icc 1 n, (2^k - 2) / k`.

For any odd prime `p`, splitting `S (p * m + r) - S m / p` into multiples and non-multiples
of `p` and expanding `(2^(p - 1))^j - 1` via the binomial theorem shows that
`S (p * m + r) - S m / p` is `p`-integral and satisfies a closed-form congruence modulo `p`.
Consequently, `p ∣ a n` implies `p ∣ a (n / p)` whenever `p ≤ n`, so the set of multiples
forms a finite prefix-closed tree in base `p`. We verify the exact prefix sets up to
`8504` (for `p = 3`), `379` (for `p = 19`), and `2861` (for `p = 53`) using shifted modular
sums in `Nat`, and eliminate all children of the maximal leaves `8504`, `361`, and `2809`
via the modulo-`p` step congruence.
-/

namespace OMA.P_oeis_a330718_R1_H3_R1_H1

open Finset OMA.S_oeis_a330718

private def S (n : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 n, ((2 : ℚ) ^ k - 2) / (k : ℚ)

private def IsPInt (p : ℕ) (x : ℚ) : Prop :=
  ¬ p ∣ x.den

private def ModEqP (M : ℕ) (x : ℚ) (r : ℕ) : Prop :=
  (M : ℤ) ∣ x.num - (r : ℤ) * (x.den : ℤ)

private lemma isPInt_int (p : ℕ) (hp : p.Prime) (z : ℤ) : IsPInt p (z : ℚ) := by
  unfold IsPInt
  simpa using hp.not_dvd_one

private lemma isPInt_nat (p : ℕ) (hp : p.Prime) (n : ℕ) : IsPInt p (n : ℚ) := by
  simpa using isPInt_int p hp n

private lemma isPInt_zero (p : ℕ) (hp : p.Prime) : IsPInt p 0 := by
  simpa using isPInt_int p hp 0

private lemma isPInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x + y) := by
  intro hd
  have hmul : p ∣ x.den * y.den := dvd_trans hd (Rat.add_den_dvd x y)
  rcases hp.dvd_mul.mp hmul with h | h
  · exact hx h
  · exact hy h

private lemma isPInt_neg {p : ℕ} {x : ℚ} (hx : IsPInt p x) : IsPInt p (-x) := by
  simpa [IsPInt] using hx

private lemma isPInt_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact isPInt_add hp hx (isPInt_neg hy)

private lemma isPInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : IsPInt p x) (hy : IsPInt p y) : IsPInt p (x * y) := by
  intro hd
  have hmul : p ∣ x.den * y.den := dvd_trans hd (Rat.mul_den_dvd x y)
  rcases hp.dvd_mul.mp hmul with h | h
  · exact hx h
  · exact hy h

private lemma isPInt_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt p (f i)) : IsPInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isPInt_zero p hp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact isPInt_add hp (hf i (mem_insert_self i t))
      (ih (fun j hj => hf j (mem_insert_of_mem hj)))

private lemma rat_div_den_dvd (a : ℤ) (b : ℕ) (_hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have heq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by
    rw [Rat.divInt_eq_div]
    simp
  rw [heq]
  exact_mod_cast Rat.den_dvd a b

private lemma isPInt_div_nat {p : ℕ} (a : ℤ) {b : ℕ} (hb : ¬ p ∣ b) :
    IsPInt p ((a : ℚ) / (b : ℚ)) := by
  intro hd
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  exact hb (dvd_trans hd (rat_div_den_dvd a b hb0))

private lemma rat_eq_cross (x y : ℚ) (h : x = y) :
    x.num * (y.den : ℤ) = y.num * (x.den : ℤ) := by
  rw [h]

private lemma rat_add_cross (x y : ℚ) :
    (x + y).num * ((x.den : ℤ) * (y.den : ℤ)) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by
  have h1 : ((x + y).num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) =
      (((x.num : ℚ) * (y.den : ℚ) + (y.num : ℚ) * (x.den : ℚ)) * ((x + y).den : ℚ)) := by
    have hx : (x.num : ℚ) = x * (x.den : ℚ) := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * (y.den : ℚ) := (Rat.mul_den_eq_num y).symm
    have hxy : ((x + y).num : ℚ) = (x + y) * ((x + y).den : ℚ) := (Rat.mul_den_eq_num (x + y)).symm
    rw [hx, hy, hxy]
    ring
  exact_mod_cast h1

private lemma rat_div_nat_cross (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    ((a : ℚ) / (b : ℚ)).num * (b : ℤ) = a * (((a : ℚ) / (b : ℚ)).den : ℤ) := by
  have hq : (((a : ℚ) / (b : ℚ)).num : ℚ) * (b : ℚ) =
      (a : ℚ) * (((a : ℚ) / (b : ℚ)).den : ℚ) := by
    rw [← Rat.mul_den_eq_num]
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp [hb']
  exact_mod_cast hq

private lemma coprime_pow_of_not_dvd {p t u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) :
    Nat.Coprime (p ^ t) u :=
  (hp.coprime_iff_not_dvd.mpr hu).pow_left t

private lemma int_dvd_of_mul_coprime {M u : ℕ} {z : ℤ}
    (hcop : Nat.Coprime M u) (hd : (M : ℤ) ∣ z * (u : ℤ)) : (M : ℤ) ∣ z := by
  have hcopZ : IsCoprime (M : ℤ) (u : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  exact hcopZ.dvd_of_dvd_mul_right hd

private lemma modEqP_mod {M : ℕ} {x : ℚ} {r : ℕ} (h : ModEqP M x r) :
    ModEqP M x (r % M) := by
  unfold ModEqP at h ⊢
  have hmod : (M : ℤ) ∣ (r : ℤ) - ((r % M : ℕ) : ℤ) := by
    refine ⟨(r / M : ℕ), ?_⟩
    have := Nat.div_add_mod r M
    omega
  have heq : x.num - ((r % M : ℕ) : ℤ) * (x.den : ℤ) =
      (x.num - (r : ℤ) * (x.den : ℤ)) + ((r : ℤ) - ((r % M : ℕ) : ℤ)) * (x.den : ℤ) := by ring
  rw [heq]
  exact dvd_add h (dvd_mul_of_dvd_left hmod _)

private lemma modEqP_of_mod_eq {M : ℕ} {x : ℚ} {r₁ r₂ : ℕ}
    (h : ModEqP M x r₁) (he : r₁ % M = r₂ % M) : ModEqP M x r₂ := by
  have h1 := modEqP_mod h
  rw [he] at h1
  unfold ModEqP at h1 ⊢
  have hmod : (M : ℤ) ∣ (r₂ : ℤ) - ((r₂ % M : ℕ) : ℤ) := by
    refine ⟨(r₂ / M : ℕ), ?_⟩
    have := Nat.div_add_mod r₂ M
    omega
  have heq : x.num - (r₂ : ℤ) * (x.den : ℤ) =
      (x.num - ((r₂ % M : ℕ) : ℤ) * (x.den : ℤ)) - ((r₂ : ℤ) - ((r₂ % M : ℕ) : ℤ)) * (x.den : ℤ) := by
    ring
  rw [heq]
  exact dvd_sub h1 (dvd_mul_of_dvd_left hmod _)

private lemma modEqP_zero (M : ℕ) : ModEqP M 0 0 := by
  simp [ModEqP]

private lemma modEqP_int (M : ℕ) (a : ℤ) (r : ℕ) (h : (M : ℤ) ∣ a - (r : ℤ)) :
    ModEqP M (a : ℚ) r := by
  simpa [ModEqP] using h

private lemma modEqP_add {p t : ℕ} (hp : p.Prime) {x y : ℚ} {r₁ r₂ : ℕ}
    (hx : IsPInt p x) (hy : IsPInt p y)
    (h1 : ModEqP (p ^ t) x r₁) (h2 : ModEqP (p ^ t) y r₂) :
    ModEqP (p ^ t) (x + y) ((r₁ + r₂) % p ^ t) := by
  apply modEqP_mod
  unfold ModEqP at h1 h2 ⊢
  have hcop : Nat.Coprime (p ^ t) (x.den * y.den) :=
    coprime_pow_of_not_dvd hp (fun hd => (hp.dvd_mul.mp hd).elim hx hy)
  apply int_dvd_of_mul_coprime hcop
  have hcross := rat_add_cross x y
  have heq : ((x + y).num - ((r₁ + r₂ : ℕ) : ℤ) * ((x + y).den : ℤ)) *
      ((x.den * y.den : ℕ) : ℤ) =
      (x.num - (r₁ : ℤ) * (x.den : ℤ)) * (y.den : ℤ) * ((x + y).den : ℤ) +
      (y.num - (r₂ : ℤ) * (y.den : ℤ)) * (x.den : ℤ) * ((x + y).den : ℤ) := by
    push_cast
    linear_combination hcross
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _)

private lemma modEqP_sum {ι : Type*} {p t : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℚ) (g : ι → ℕ)
    (hint : ∀ i ∈ s, IsPInt p (f i))
    (hmod : ∀ i ∈ s, ModEqP (p ^ t) (f i) (g i)) :
    ModEqP (p ^ t) (∑ i ∈ s, f i) ((∑ i ∈ s, g i) % p ^ t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using modEqP_zero (p ^ t)
  | insert i t' hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := modEqP_add hp (hint i (mem_insert_self i t'))
      (isPInt_sum hp t' f (fun j hj => hint j (mem_insert_of_mem hj)))
      (hmod i (mem_insert_self i t'))
      (ih (fun j hj => hint j (mem_insert_of_mem hj)) (fun j hj => hmod j (mem_insert_of_mem hj)))
    refine modEqP_of_mod_eq h1 ?_
    simp [Nat.add_mod]

private lemma modEqP_div_nat {p t : ℕ} (hp : p.Prime) (a : ℤ) {u inv r : ℕ}
    (hu : ¬ p ∣ u) (hinv : (u * inv) % p ^ t = 1 % p ^ t)
    (ha : (p ^ t : ℤ) ∣ a - (r : ℤ)) :
    ModEqP (p ^ t) ((a : ℚ) / (u : ℚ)) ((r * inv) % p ^ t) := by
  apply modEqP_mod
  unfold ModEqP
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  have hcop : Nat.Coprime (p ^ t) u := coprime_pow_of_not_dvd hp hu
  apply int_dvd_of_mul_coprime hcop
  have hcross := rat_div_nat_cross a hu0
  have hinvZ : ((p ^ t : ℕ) : ℤ) ∣ (u : ℤ) * (inv : ℤ) - 1 := by
    have h1 : ((u * inv) % p ^ t : ℤ) = (1 % p ^ t : ℤ) := by exact_mod_cast hinv
    have h2 : ((p ^ t : ℕ) : ℤ) ∣ ((u * inv : ℕ) : ℤ) - (((u * inv) % p ^ t : ℕ) : ℤ) := by
      refine ⟨((u * inv) / p ^ t : ℕ), ?_⟩
      have hdm : ((p ^ t : ℕ) : ℤ) * (((u * inv) / p ^ t : ℕ) : ℤ) +
          (((u * inv) % p ^ t : ℕ) : ℤ) = ((u * inv : ℕ) : ℤ) := by
        exact_mod_cast Nat.div_add_mod (u * inv) (p ^ t)
      linarith
    have h3 : ((p ^ t : ℕ) : ℤ) ∣ (1 : ℤ) - ((1 % p ^ t : ℕ) : ℤ) := by
      refine ⟨(1 / p ^ t : ℕ), ?_⟩
      have hdm : ((p ^ t : ℕ) : ℤ) * ((1 / p ^ t : ℕ) : ℤ) +
          ((1 % p ^ t : ℕ) : ℤ) = (1 : ℤ) := by
        exact_mod_cast Nat.div_add_mod 1 (p ^ t)
      linarith
    have heq : (u : ℤ) * (inv : ℤ) - 1 =
        (((u * inv : ℕ) : ℤ) - (((u * inv) % p ^ t : ℕ) : ℤ)) -
        ((1 : ℤ) - ((1 % p ^ t : ℕ) : ℤ)) := by
      push_cast
      linarith
    rw [heq]
    exact dvd_sub h2 h3
  have heq : (((a : ℚ) / (u : ℚ)).num - ((r * inv : ℕ) : ℤ) * (((a : ℚ) / (u : ℚ)).den : ℤ)) *
      (u : ℤ) =
      (a - (r : ℤ)) * (((a : ℚ) / (u : ℚ)).den : ℤ) -
      (r : ℤ) * (((a : ℚ) / (u : ℚ)).den : ℤ) * ((u : ℤ) * (inv : ℤ) - 1) := by
    push_cast
    linear_combination hcross
  rw [heq]
  have hpt : ((p ^ t : ℕ) : ℤ) = (p : ℤ) ^ t := by push_cast; rfl
  rw [hpt] at hinvZ ⊢
  exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hinvZ _)

private lemma modEqP_mul_nat_of_isPInt {p t : ℕ} (hp : p.Prime) {x : ℚ} {c r : ℕ}
    (hint : IsPInt p x) (hx : ModEqP (p ^ t) x r) :
    ModEqP (p ^ t) ((c : ℚ) * x) ((c * r) % p ^ t) := by
  apply modEqP_mod
  unfold ModEqP at hx ⊢
  have hcop : Nat.Coprime (p ^ t) x.den := coprime_pow_of_not_dvd hp hint
  apply int_dvd_of_mul_coprime hcop
  have hcross : (((c : ℚ) * x).num : ℤ) * (x.den : ℤ) =
      (c : ℤ) * x.num * (((c : ℚ) * x).den : ℤ) := by
    have hq : ((((c : ℚ) * x).num : ℚ)) * (x.den : ℚ) =
        (c : ℚ) * (x.num : ℚ) * (((c : ℚ) * x).den : ℚ) := by
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
      ring
    exact_mod_cast hq
  have heq : (((c : ℚ) * x).num - ((c * r : ℕ) : ℤ) * (((c : ℚ) * x).den : ℤ)) * (x.den : ℤ) =
      (c : ℤ) * (((c : ℚ) * x).den : ℤ) * (x.num - (r : ℤ) * (x.den : ℤ)) := by
    push_cast
    linear_combination hcross
  rw [heq]
  exact dvd_mul_of_dvd_right hx _

private lemma dvd_num_iff_of_modEqP_pow {p E : ℕ} (hp : p.Prime) {x : ℚ} {r : ℕ}
    (hint : IsPInt p ((p : ℚ) ^ E * x))
    (hmod : ModEqP (p ^ (E + 2)) ((p : ℚ) ^ E * x) r) :
    (p : ℤ) ∣ x.num ↔ p ^ (E + 1) ∣ r := by
  let y : ℚ := (p : ℚ) ^ E * x
  have hy_cross : y.num * (x.den : ℤ) = (p : ℤ) ^ E * x.num * (y.den : ℤ) := by
    have hq : (y.num : ℚ) * (x.den : ℚ) = (p : ℚ) ^ E * (x.num : ℚ) * (y.den : ℚ) := by
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
      simp only [y]
      ring
    exact_mod_cast hq
  have hmod1 : ((p ^ (E + 1) : ℕ) : ℤ) ∣ y.num - (r : ℤ) * (y.den : ℤ) := by
    have hdiv : ((p ^ (E + 1) : ℕ) : ℤ) ∣ ((p ^ (E + 2) : ℕ) : ℤ) := by
      exact_mod_cast (pow_dvd_pow p (by omega : E + 1 ≤ E + 2))
    exact dvd_trans hdiv hmod
  have hcop_yden : Nat.Coprime (p ^ (E + 1)) y.den := coprime_pow_of_not_dvd hp hint
  have hpe_iff : ((p ^ (E + 1) : ℕ) : ℤ) ∣ y.num ↔ p ^ (E + 1) ∣ r := by
    constructor
    · intro hyn
      have h1 : ((p ^ (E + 1) : ℕ) : ℤ) ∣ (r : ℤ) * (y.den : ℤ) := by
        have := dvd_sub hyn hmod1
        simpa using this
      have h2 := int_dvd_of_mul_coprime hcop_yden h1
      exact_mod_cast h2
    · intro hr
      have hrZ : ((p ^ (E + 1) : ℕ) : ℤ) ∣ (r : ℤ) * (y.den : ℤ) :=
        dvd_mul_of_dvd_left (by exact_mod_cast hr) _
      have := dvd_add hmod1 hrZ
      simpa using this
  rw [← hpe_iff]
  constructor
  · intro hpx
    have hxden : ¬ p ∣ x.den := by
      intro hd
      have hpn : p ∣ x.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hpx
      have hg := Nat.dvd_gcd hpn hd
      rw [x.reduced] at hg
      exact hp.not_dvd_one hg
    have hcop_xden : Nat.Coprime (p ^ (E + 1)) x.den := coprime_pow_of_not_dvd hp hxden
    apply int_dvd_of_mul_coprime hcop_xden
    rw [hy_cross]
    obtain ⟨q, hq⟩ := hpx
    refine ⟨q * (y.den : ℤ), ?_⟩
    rw [hq]
    push_cast
    rw [pow_succ]
    ring
  · intro hyn
    have h1 : (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ E * x.num * (y.den : ℤ) := by
      rw [← hy_cross]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hyn) _
    have h2 : (p : ℤ) ^ E * (p : ℤ) ∣ (p : ℤ) ^ E * (x.num * (y.den : ℤ)) := by
      simpa [pow_succ, mul_assoc] using h1
    have hpE0 : (p : ℤ) ^ E ≠ 0 := pow_ne_zero E (by exact_mod_cast hp.ne_zero)
    have h3 : (p : ℤ) ∣ x.num * (y.den : ℤ) := (mul_dvd_mul_iff_left hpE0).mp h2
    exact int_dvd_of_mul_coprime (hp.coprime_iff_not_dvd.mpr hint) h3

private lemma div_p_of_modEqP_pow {p E : ℕ} (hp : p.Prime) {x : ℚ} {r : ℕ}
    (hint : IsPInt p ((p : ℚ) ^ E * x))
    (hmod : ModEqP (p ^ (E + 2)) ((p : ℚ) ^ E * x) r)
    (hdvd : p ^ (E + 1) ∣ r) :
    IsPInt p (x / (p : ℚ)) ∧ ModEqP p (x / (p : ℚ)) (r / p ^ (E + 1)) := by
  let y : ℚ := (p : ℚ) ^ E * x
  let z : ℚ := x / (p : ℚ)
  have hyz : y = (p : ℚ) ^ (E + 1) * z := by
    simp only [y, z, pow_succ]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp [hp0]
  have hcross : y.num * (z.den : ℤ) = (p : ℤ) ^ (E + 1) * z.num * (y.den : ℤ) := by
    have hq : (y.num : ℚ) * (z.den : ℚ) = (p : ℚ) ^ (E + 1) * (z.num : ℚ) * (y.den : ℚ) := by
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num, hyz]
      ring
    exact_mod_cast hq
  have hmodZ : (p : ℤ) ^ (E + 2) ∣ y.num - (r : ℤ) * (y.den : ℤ) := by
    simpa [ModEqP, y] using hmod
  have hyn : (p : ℤ) ^ (E + 1) ∣ y.num := by
    have hmod1 : (p : ℤ) ^ (E + 1) ∣ y.num - (r : ℤ) * (y.den : ℤ) := by
      have hdiv : (p : ℤ) ^ (E + 1) ∣ (p : ℤ) ^ (E + 2) :=
        pow_dvd_pow (p : ℤ) (by omega)
      exact dvd_trans hdiv hmodZ
    have hrZ : (p : ℤ) ^ (E + 1) ∣ (r : ℤ) * (y.den : ℤ) :=
      dvd_mul_of_dvd_left (by exact_mod_cast hdvd) _
    have := dvd_add hmod1 hrZ
    simpa using this
  obtain ⟨u, hu⟩ := hyn
  have hzint : IsPInt p z := by
    intro hpd
    have hpE0 : (p : ℤ) ^ (E + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    have hu_eq : u * (z.den : ℤ) = z.num * (y.den : ℤ) := by
      apply mul_left_cancel₀ hpE0
      calc
        (p : ℤ) ^ (E + 1) * (u * (z.den : ℤ)) = y.num * (z.den : ℤ) := by rw [← mul_assoc, ← hu]
        _ = (p : ℤ) ^ (E + 1) * (z.num * (y.den : ℤ)) := by rw [hcross]; ring
    have h1 : (p : ℤ) ∣ z.num * (y.den : ℤ) := by
      rw [← hu_eq]
      exact dvd_mul_of_dvd_right (by exact_mod_cast hpd) _
    have hzn : (p : ℤ) ∣ z.num := int_dvd_of_mul_coprime (hp.coprime_iff_not_dvd.mpr hint) h1
    have hg := Nat.dvd_gcd (show p ∣ z.num.natAbs by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hzn) hpd
    rw [z.reduced] at hg
    exact hp.not_dvd_one hg
  refine ⟨hzint, ?_⟩
  unfold ModEqP
  have hq : r = p ^ (E + 1) * (r / p ^ (E + 1)) := (Nat.mul_div_cancel' hdvd).symm
  have h1 : (p : ℤ) ^ (E + 2) ∣
      (p : ℤ) ^ (E + 1) * ((y.den : ℤ) * (z.num - ((r / p ^ (E + 1) : ℕ) : ℤ) * (z.den : ℤ))) := by
    have heq : (p : ℤ) ^ (E + 1) * ((y.den : ℤ) * (z.num - ((r / p ^ (E + 1) : ℕ) : ℤ) * (z.den : ℤ))) =
        (y.num - (r : ℤ) * (y.den : ℤ)) * (z.den : ℤ) := by
      have hqZ : (r : ℤ) = (p : ℤ) ^ (E + 1) * ((r / p ^ (E + 1) : ℕ) : ℤ) := by
        exact_mod_cast hq
      linear_combination -hcross + (y.den : ℤ) * (z.den : ℤ) * hqZ
    rw [heq]
    exact dvd_mul_of_dvd_left hmodZ _
  have hpE0 : (p : ℤ) ^ (E + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h2 : (p : ℤ) ∣ (y.den : ℤ) * (z.num - ((r / p ^ (E + 1) : ℕ) : ℤ) * (z.den : ℤ)) := by
    rw [pow_succ] at h1
    exact (mul_dvd_mul_iff_left hpE0).mp h1
  rw [mul_comm] at h2
  exact int_dvd_of_mul_coprime (hp.coprime_iff_not_dvd.mpr hint) h2

private lemma dvd_num_iff_of_modEqP {p : ℕ} (hp : p.Prime) {x : ℚ} {r : ℕ}
    (hint : IsPInt p x) (hmod : ModEqP p x r) :
    (p : ℤ) ∣ x.num ↔ p ∣ r := by
  unfold ModEqP at hmod
  constructor
  · intro hxn
    have h1 : (p : ℤ) ∣ (r : ℤ) * (x.den : ℤ) := by
      have := dvd_sub hxn hmod
      simpa using this
    exact_mod_cast int_dvd_of_mul_coprime (hp.coprime_iff_not_dvd.mpr hint) h1
  · intro hr
    have hrZ : (p : ℤ) ∣ (r : ℤ) * (x.den : ℤ) :=
      dvd_mul_of_dvd_left (by exact_mod_cast hr) _
    have := dvd_add hmod hrZ
    simpa using this

private lemma isPInt_of_dvd_num {p : ℕ} (hp : p.Prime) {x : ℚ} (hd : (p : ℤ) ∣ x.num) :
    IsPInt p x := by
  intro hpd
  have hpn : p ∣ x.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  have hg := Nat.dvd_gcd hpn hpd
  rw [x.reduced] at hg
  exact hp.not_dvd_one hg

private lemma dvd_num_of_isPInt_div {p : ℕ} (hp : p.Prime) {x : ℚ}
    (h : IsPInt p (x / (p : ℚ))) : (p : ℤ) ∣ x.num := by
  let z : ℚ := x / (p : ℚ)
  have hcross : x.num * (z.den : ℤ) = (p : ℤ) * z.num * (x.den : ℤ) := by
    have hq : (x.num : ℚ) * (z.den : ℚ) = (p : ℚ) * (z.num : ℚ) * (x.den : ℚ) := by
      rw [← Rat.mul_den_eq_num, ← Rat.mul_den_eq_num]
      simp only [z]
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hp0]
    exact_mod_cast hq
  have h1 : (p : ℤ) ∣ x.num * (z.den : ℤ) := by
    rw [hcross]
    exact ⟨z.num * (x.den : ℤ), by ring⟩
  exact int_dvd_of_mul_coprime (hp.coprime_iff_not_dvd.mpr h) h1

-- Splitting S (p * m + r) - S m / p and modulo-p congruence

private lemma sum_Icc_split_mul (p m r : ℕ) (hp : 0 < p) (hr : r < p) (f : ℕ → ℚ) :
    ∑ k ∈ Icc 1 (p * m + r), f k =
      (∑ j ∈ Icc 1 m, f (p * j)) +
      (∑ t ∈ range m, ∑ s ∈ Icc 1 (p - 1), f (p * t + s)) +
      (∑ s ∈ Icc 1 r, f (p * m + s)) := by
  induction m generalizing r with
  | zero =>
    simp
  | succ m ih =>
    have hstep : ∑ k ∈ Icc 1 (p * (m + 1) + r), f k =
        (∑ k ∈ Icc 1 (p * m), f k) +
        (∑ s ∈ Icc 1 (p - 1), f (p * m + s)) +
        f (p * (m + 1)) +
        (∑ s ∈ Icc 1 r, f (p * (m + 1) + s)) := by
      have hm1 : ∑ k ∈ Icc 1 (p * (m + 1) + r), f k =
          (∑ k ∈ Icc 1 (p * (m + 1)), f k) + ∑ k ∈ Icc (p * (m + 1) + 1) (p * (m + 1) + r), f k := by
        rw [← Finset.sum_union]
        · congr 1
          ext k
          simp only [mem_union, mem_Icc]
          omega
        · rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [mem_Icc] at hk1 hk2
          omega
      have hm2 : ∑ k ∈ Icc 1 (p * (m + 1)), f k =
          (∑ k ∈ Icc 1 (p * (m + 1) - 1), f k) + f (p * (m + 1)) := by
        have hpos : 1 ≤ p * (m + 1) := by nlinarith
        have heq : Icc 1 (p * (m + 1)) = insert (p * (m + 1)) (Icc 1 (p * (m + 1) - 1)) := by
          ext k
          simp only [mem_Icc, mem_insert]
          omega
        rw [heq, Finset.sum_insert]
        · ring
        · simp only [mem_Icc]
          omega
      have hm3 : ∑ k ∈ Icc 1 (p * (m + 1) - 1), f k =
          (∑ k ∈ Icc 1 (p * m), f k) + ∑ k ∈ Icc (p * m + 1) (p * (m + 1) - 1), f k := by
        rw [← Finset.sum_union]
        · congr 1
          ext k
          simp only [mem_union, mem_Icc]
          have : p * (m + 1) = p * m + p := by ring
          omega
        · rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [mem_Icc] at hk1 hk2
          omega
      have hshift1 : ∑ k ∈ Icc (p * m + 1) (p * (m + 1) - 1), f k =
          ∑ s ∈ Icc 1 (p - 1), f (p * m + s) := by
        refine Finset.sum_bij (fun k _ => k - p * m) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [mem_Icc] at hk ⊢
          have : p * (m + 1) = p * m + p := by ring
          omega
        · intro a ha b hb hab
          simp only [mem_Icc] at ha hb
          omega
        · intro s hs
          simp only [mem_Icc] at hs
          refine ⟨p * m + s, ?_, by omega⟩
          simp only [mem_Icc]
          have : p * (m + 1) = p * m + p := by ring
          omega
        · intro k hk
          simp only [mem_Icc] at hk
          congr 1
          omega
      have hshift2 : ∑ k ∈ Icc (p * (m + 1) + 1) (p * (m + 1) + r), f k =
          ∑ s ∈ Icc 1 r, f (p * (m + 1) + s) := by
        refine Finset.sum_bij (fun k _ => k - p * (m + 1)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [mem_Icc] at hk ⊢
          omega
        · intro a ha b hb hab
          simp only [mem_Icc] at ha hb
          omega
        · intro s hs
          simp only [mem_Icc] at hs
          exact ⟨p * (m + 1) + s, by simp only [mem_Icc]; omega, by omega⟩
        · intro k hk
          simp only [mem_Icc] at hk
          congr 1
          omega
      rw [hm1, hm2, hm3, hshift1, hshift2]
    have ih0 := ih 0 hp
    simp only [add_zero, Icc_eq_empty_of_lt (by omega : 0 < 1), sum_empty] at ih0
    have hmul_succ : ∑ j ∈ Icc 1 (m + 1), f (p * j) =
        (∑ j ∈ Icc 1 m, f (p * j)) + f (p * (m + 1)) := by
      have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp)]
      ring
    rw [hstep, ih0, hmul_succ, Finset.sum_range_succ]
    ring

private lemma S_sub_div_eq (p m r : ℕ) (hp : 0 < p) (hr : r < p) :
    S (p * m + r) - S m / (p : ℚ) =
      (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ)) +
      (∑ t ∈ range m, ∑ s ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ)) +
      (∑ s ∈ Icc 1 r, ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ)) := by
  unfold S
  rw [sum_Icc_split_mul p m r hp hr (fun k => ((2 : ℚ) ^ k - 2) / (k : ℚ))]
  rw [Finset.sum_div]
  have hdiff :
      (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ (p * j) - 2) / ((p * j : ℕ) : ℚ)) -
      (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ j - 2) / (j : ℚ) / (p : ℚ)) =
      ∑ j ∈ Icc 1 m, ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  linear_combination hdiff

private lemma pow_ge_add_two {p v : ℕ} (hp : 3 ≤ p) (hv : 1 ≤ v) : v + 2 ≤ p ^ v := by
  induction v with
  | zero => omega
  | succ v ih =>
    cases v with
    | zero =>
      simp
      omega
    | succ v =>
      have h1 := ih (by omega)
      rw [pow_succ]
      nlinarith

private lemma prime_pow_div_isPInt_modZero {p i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hi : 2 ≤ i) :
    IsPInt p (((p : ℚ) ^ (i - 1)) / (i : ℚ)) ∧
    ModEqP p (((p : ℚ) ^ (i - 1)) / (i : ℚ)) 0 := by
  have hi0 : i ≠ 0 := by omega
  obtain ⟨v, u, hu, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0 p hp.ne_one
  have hv_le : v + 2 ≤ i := by
    by_cases hv0 : v = 0
    · omega
    · have h1 : v + 2 ≤ p ^ v := pow_ge_add_two hp3 (by omega)
      have hu1 : 1 ≤ u := by
        by_contra! h
        have hu0 : u = 0 := by omega
        rw [hu0, mul_zero] at heq
        exact hi0 heq
      have h2 : p ^ v ≤ p ^ v * u := Nat.le_mul_of_pos_right _ hu1
      omega
  have hq : ((p : ℚ) ^ (i - 1)) / (i : ℚ) =
      (((p ^ (i - 1 - v) : ℕ) : ℤ) : ℚ) / (u : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hu0 : (u : ℚ) ≠ 0 := by
      have : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
      exact_mod_cast this
    have hiq : (i : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast heq
    have hpow : (p : ℚ) ^ (i - 1) = (p : ℚ) ^ (i - 1 - v) * (p : ℚ) ^ v := by
      rw [← pow_add]
      congr 1
      omega
    rw [hiq, hpow]
    push_cast
    field_simp [hp0, hu0]
  rw [hq]
  refine ⟨isPInt_div_nat _ hu, ?_⟩
  have hdvd : (p : ℤ) ∣ ((p ^ (i - 1 - v) : ℕ) : ℤ) := by
    exact_mod_cast (dvd_pow_self p (by omega : i - 1 - v ≠ 0))
  unfold ModEqP
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  apply int_dvd_of_mul_coprime (hp.coprime_iff_not_dvd.mpr hu)
  have hcross := rat_div_nat_cross ((p ^ (i - 1 - v) : ℕ) : ℤ) hu0
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  rw [hcross]
  exact dvd_mul_of_dvd_left hdvd _

private lemma fermat_two_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ 2 ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have h2le : 2 ≤ p := hp.two_le
    omega
  have hpow : ((2 : ℕ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hpow, sub_self]

private lemma term1_isPInt_modEqP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) (hj : 1 ≤ j) :
    let qP := (2 ^ (p - 1) - 1) / p
    IsPInt p (((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ)) ∧
    ModEqP p (((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ))
      ((2 ^ j * qP) % p) := by
  intro qP
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hfdvd : p ∣ 2 ^ (p - 1) - 1 := fermat_two_dvd p hp hp2
  have h2p1 : (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * (qP : ℚ) := by
    have hnat : 2 ^ (p - 1) = 1 + p * qP := by
      have h1 : p * qP = 2 ^ (p - 1) - 1 := Nat.mul_div_cancel' hfdvd
      have h2 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
      omega
    exact_mod_cast hnat
  have hpow_eq : (2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j =
      (2 : ℚ) ^ j * ((1 + (p : ℚ) * (qP : ℚ)) ^ j - 1) := by
    rw [← h2p1, ← pow_mul, mul_sub, mul_one, ← pow_add]
    congr 2
    have h1 : 1 ≤ p := by omega
    calc
      p * j = (p - 1 + 1) * j := by congr 1; omega
      _ = j + (p - 1) * j := by ring
  have hbinom : (1 + (p : ℚ) * (qP : ℚ)) ^ j - 1 =
      (p : ℚ) * (j : ℚ) * (qP : ℚ) +
      ∑ i ∈ Icc 2 j, ((j.choose i : ℕ) : ℚ) * ((p : ℚ) * (qP : ℚ)) ^ i := by
    rw [add_comm (1 : ℚ), add_pow]
    have hsplit : ∑ i ∈ range (j + 1), ((p : ℚ) * (qP : ℚ)) ^ i * (1 : ℚ) ^ (j - i) * (j.choose i) =
        ∑ i ∈ range (j + 1), ((j.choose i : ℕ) : ℚ) * ((p : ℚ) * (qP : ℚ)) ^ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_pow, mul_one, mul_comm]
    rw [hsplit]
    have h01 : range (j + 1) = insert 0 (insert 1 (Icc 2 j)) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp [Nat.choose_zero_right, Nat.choose_one_right]
    ring
  have hterm_eq : ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ) =
      (((2 ^ j * qP : ℕ) : ℤ) : ℚ) +
      ∑ i ∈ Icc 2 j, (((2 ^ j * (j - 1).choose (i - 1) * qP ^ i : ℕ) : ℚ) *
        (((p : ℚ) ^ (i - 1)) / (i : ℚ))) := by
    rw [hpow_eq, hbinom, mul_add, add_div, Finset.mul_sum, Finset.sum_div]
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hfirst : (2 : ℚ) ^ j * ((p : ℚ) * (j : ℚ) * (qP : ℚ)) / ((p * j : ℕ) : ℚ) =
        (((2 ^ j * qP : ℕ) : ℤ) : ℚ) := by
      push_cast
      field_simp [hp0, hj0]
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi2 : 2 ≤ i := (mem_Icc.mp hi).1
    have hij : i ≤ j := (mem_Icc.mp hi).2
    have hchoose : i * j.choose i = j * (j - 1).choose (i - 1) := by
      have h := Nat.add_one_mul_choose_eq (j - 1) (i - 1)
      have hj' : j - 1 + 1 = j := by omega
      have hi' : i - 1 + 1 = i := by omega
      rw [hj', hi'] at h
      linarith
    have hchooseQ : (i : ℚ) * (j.choose i : ℚ) = (j : ℚ) * ((j - 1).choose (i - 1) : ℚ) := by
      exact_mod_cast hchoose
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    have hpi : (p : ℚ) ^ i = (p : ℚ) * (p : ℚ) ^ (i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [mul_pow, hpi]
    push_cast
    field_simp [hp0, hj0, hi0]
    linear_combination (qP : ℚ) ^ i * hchooseQ
  rw [hterm_eq]
  have hrest_int : IsPInt p
      (∑ i ∈ Icc 2 j, ((2 ^ j * (j - 1).choose (i - 1) * qP ^ i : ℕ) : ℚ) *
        (((p : ℚ) ^ (i - 1)) / (i : ℚ))) := by
    refine isPInt_sum hp _ _ fun i hi => ?_
    have h := (prime_pow_div_isPInt_modZero hp hp3 (mem_Icc.mp hi).1).1
    exact isPInt_mul hp (isPInt_nat p hp _) h
  have hrest_mod : ModEqP p
      (∑ i ∈ Icc 2 j, ((2 ^ j * (j - 1).choose (i - 1) * qP ^ i : ℕ) : ℚ) *
        (((p : ℚ) ^ (i - 1)) / (i : ℚ))) 0 := by
    have h := modEqP_sum (p := p) (t := 1) hp (Icc 2 j)
      (fun i => ((2 ^ j * (j - 1).choose (i - 1) * qP ^ i : ℕ) : ℚ) *
        (((p : ℚ) ^ (i - 1)) / (i : ℚ)))
      (fun _ => 0)
      (fun i hi => isPInt_mul hp (isPInt_nat p hp _)
        (prime_pow_div_isPInt_modZero hp hp3 (mem_Icc.mp hi).1).1)
      (fun i hi => by
        have hm := prime_pow_div_isPInt_modZero hp hp3 (mem_Icc.mp hi).1
        have hmul := modEqP_mul_nat_of_isPInt (p := p) (t := 1) hp
          (c := 2 ^ j * (j - 1).choose (i - 1) * qP ^ i) hm.1 (by simpa using hm.2)
        simpa using hmul)
    simpa using h
  refine ⟨isPInt_add hp (isPInt_int p hp _) hrest_int, ?_⟩
  have h1 := modEqP_add (p := p) (t := 1) hp (isPInt_int p hp _) hrest_int
    (by rw [pow_one]; exact modEqP_int p ((2 ^ j * qP : ℕ) : ℤ) (2 ^ j * qP) (by simp))
    (by rw [pow_one]; exact hrest_mod)
  simpa using h1

private lemma isPInt_S_sub_div {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m r : ℕ) (hr : r < p) :
    IsPInt p (S (p * m + r) - S m / (p : ℚ)) := by
  rw [S_sub_div_eq p m r hp.pos hr]
  refine isPInt_add hp (isPInt_add hp ?_ ?_) ?_
  · refine isPInt_sum hp _ _ fun j hj => (term1_isPInt_modEqP hp hp2 j (mem_Icc.mp hj).1).1
  · refine isPInt_sum hp _ _ fun t _ => isPInt_sum hp _ _ fun s hs => ?_
    have hs1 := (mem_Icc.mp hs).1
    have hs2 := (mem_Icc.mp hs).2
    have hnd : ¬ p ∣ p * t + s := by
      rw [Nat.dvd_add_right (dvd_mul_right p t)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hcast : ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ) =
        ((((2 : ℤ) ^ (p * t + s) - 2 : ℤ) : ℚ)) / ((p * t + s : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact isPInt_div_nat _ hnd
  · refine isPInt_sum hp _ _ fun s hs => ?_
    have hs1 := (mem_Icc.mp hs).1
    have hs2 := (mem_Icc.mp hs).2
    have hnd : ¬ p ∣ p * m + s := by
      rw [Nat.dvd_add_right (dvd_mul_right p m)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hcast : ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ) =
        ((((2 : ℤ) ^ (p * m + s) - 2 : ℤ) : ℚ)) / ((p * m + s : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact isPInt_div_nat _ hnd

/-- Prefix-tree theorem: for any odd prime `p` and `p ≤ n`, `p ∣ a n` forces `p ∣ a (n / p)`. -/
private lemma dvd_a_div {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {n : ℕ}
    (hd : (p : ℤ) ∣ a n) : (p : ℤ) ∣ a (n / p) := by
  have hsn : IsPInt p (S n) := isPInt_of_dvd_num hp hd
  have hstep : IsPInt p (S n - S (n / p) / (p : ℚ)) := by
    have hdecomp := isPInt_S_sub_div hp hp2 (n / p) (n % p) (Nat.mod_lt n hp.pos)
    rwa [Nat.div_add_mod] at hdecomp
  have hdiv : IsPInt p (S (n / p) / (p : ℚ)) := by
    have heq : S (n / p) / (p : ℚ) = S n - (S n - S (n / p) / (p : ℚ)) := by ring
    rw [heq]
    exact isPInt_sub hp hsn hstep
  exact dvd_num_of_isPInt_div hp hdiv

private def powMod (a e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e' + 1 =>
    if e' % 2 = 0 then (a * powMod a e' m) % m
    else
      let h := powMod a ((e' + 1) / 2) m
      (h * h) % m

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [powMod]
    | succ e' =>
      unfold powMod
      split_ifs with hpar
      · rw [ih e' (by omega), pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hlt : (e' + 1) / 2 < e' + 1 := Nat.div_lt_self (by omega) (by decide)
        rw [ih ((e' + 1) / 2) hlt]
        have heven : (e' + 1) / 2 + (e' + 1) / 2 = e' + 1 := by omega
        calc
          (a ^ ((e' + 1) / 2) % m * (a ^ ((e' + 1) / 2) % m)) % m
            = (a ^ ((e' + 1) / 2) * a ^ ((e' + 1) / 2)) % m := by rw [← Nat.mul_mod]
          _ = a ^ ((e' + 1) / 2 + (e' + 1) / 2) % m := by rw [pow_add]
          _ = a ^ (e' + 1) % m := by rw [heven]

private def invP (p s : ℕ) : ℕ := powMod s (p - 2) p

private lemma mul_invP_mod {p s : ℕ} (hp : p.Prime) (hs : ¬ p ∣ s) :
    (s * invP p s) % p = 1 % p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold invP
  rw [powMod_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
  rw [show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
  have hsne : (s : ZMod p) ≠ 0 := fun h0 => hs ((ZMod.natCast_eq_zero_iff s p).mp h0)
  have hpow : (s : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hsne
  have hz : ((s ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hpow
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz

private lemma pow_two_mod_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    2 ^ k % p = 2 ^ (k % (p - 1)) % p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hfdvd : p ∣ 2 ^ (p - 1) - 1 := fermat_two_dvd p hp hp2
  have h2mod : 2 ^ (p - 1) % p = 1 % p := by
    have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    obtain ⟨q, hq⟩ := hfdvd
    have hnat : 2 ^ (p - 1) = p * q + 1 := by omega
    rw [hnat, Nat.mul_add_mod]
  have hpow : ∀ t : ℕ, (2 ^ (p - 1)) ^ t % p = 1 % p := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, Nat.mul_mod, ih, h2mod, ← Nat.mul_mod, one_mul]
  conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
  rw [pow_add, pow_mul, Nat.mul_mod, hpow, ← Nat.mul_mod, one_mul]

private lemma pow_two_mul_add_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m s : ℕ) :
    2 ^ (p * m + s) % p = 2 ^ ((m + s) % (p - 1)) % p := by
  rw [pow_two_mod_eq hp hp2 (p * m + s), pow_two_mod_eq hp hp2 ((m + s) % (p - 1))]
  congr 2
  rw [Nat.mod_mod]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have heq : p * m + s = (p - 1) * m + (m + s) := by
    calc
      p * m + s = (p - 1 + 1) * m + s := by congr 2; omega
      _ = (p - 1) * m + (m + s) := by ring
  rw [heq, Nat.mul_add_mod]

private def AP (p : ℕ) : ℕ :=
  (∑ s ∈ Icc 1 (p - 1), (2 ^ s % p) * invP p s) % p

private def BP (p : ℕ) : ℕ :=
  (∑ s ∈ Icc 1 (p - 1), invP p s) % p

private def tailSum (p m r : ℕ) : ℕ :=
  (∑ s ∈ Icc 1 r, ((2 ^ ((m + s) % (p - 1)) + p - 2) % p) * invP p s) % p

private lemma int_sub_two_mod {p k : ℕ} (hp : 2 ≤ p) :
    (p : ℤ) ∣ ((2 : ℤ) ^ k - 2) - (((2 ^ k % p + p - 2) % p : ℕ) : ℤ) := by
  have h1 : (p : ℤ) ∣ (2 : ℤ) ^ k - ((2 ^ k % p : ℕ) : ℤ) := by
    refine ⟨(2 ^ k / p : ℕ), ?_⟩
    have hdm : (p : ℤ) * ((2 ^ k / p : ℕ) : ℤ) + ((2 ^ k % p : ℕ) : ℤ) = (2 : ℤ) ^ k := by
      exact_mod_cast Nat.div_add_mod (2 ^ k) p
    linarith
  have h2 : (p : ℤ) ∣ (((2 ^ k % p + p - 2 : ℕ) : ℤ)) - (((2 ^ k % p + p - 2) % p : ℕ) : ℤ) := by
    refine ⟨((2 ^ k % p + p - 2) / p : ℕ), ?_⟩
    have hdm : (p : ℤ) * (((2 ^ k % p + p - 2) / p : ℕ) : ℤ) +
        (((2 ^ k % p + p - 2) % p : ℕ) : ℤ) = ((2 ^ k % p + p - 2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_add_mod (2 ^ k % p + p - 2) p
    linarith
  have h3 : ((2 ^ k % p + p - 2 : ℕ) : ℤ) = ((2 ^ k % p : ℕ) : ℤ) + (p : ℤ) - 2 := by
    omega
  have heq : ((2 : ℤ) ^ k - 2) - (((2 ^ k % p + p - 2) % p : ℕ) : ℤ) =
      ((2 : ℤ) ^ k - ((2 ^ k % p : ℕ) : ℤ)) +
      (((2 ^ k % p + p - 2 : ℕ) : ℤ) - (((2 ^ k % p + p - 2) % p : ℕ) : ℤ)) - (p : ℤ) := by
    linarith
  rw [heq]
  exact dvd_sub (dvd_add h1 h2) (dvd_refl _)

private lemma modEqP_S_step {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hAB : (AP p + 2 * ((2 ^ (p - 1) - 1) / p)) % p = 0)
    (hB : BP p = 0)
    (m r : ℕ) (hr : r < p) :
    ModEqP p (S (p * m + r) - S m / (p : ℚ)) (tailSum p m r) := by
  rw [S_sub_div_eq p m r hp.pos hr]
  set qP := (2 ^ (p - 1) - 1) / p
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hT1_int : IsPInt p
      (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ)) :=
    isPInt_sum hp _ _ fun j hj => (term1_isPInt_modEqP hp hp2 j (mem_Icc.mp hj).1).1
  have hT1_mod : ModEqP p
      (∑ j ∈ Icc 1 m, ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ))
      ((∑ j ∈ Icc 1 m, 2 ^ j * qP) % p) := by
    have h := modEqP_sum (p := p) (t := 1) hp (Icc 1 m)
      (fun j => ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ))
      (fun j => (2 ^ j * qP) % p)
      (fun j hj => (term1_isPInt_modEqP hp hp2 j (mem_Icc.mp hj).1).1)
      (fun j hj => by simpa using (term1_isPInt_modEqP hp hp2 j (mem_Icc.mp hj).1).2)
    refine modEqP_of_mod_eq (by simpa using h) ?_
    rw [Nat.mod_mod, Nat.mod_mod]
    have hZ : (((∑ j ∈ Icc 1 m, (2 ^ j * qP) % p : ℕ) : ZMod p)) =
        (((∑ j ∈ Icc 1 m, 2 ^ j * qP : ℕ) : ZMod p)) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ZMod.natCast_mod]
      push_cast
      rfl
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hZ
  have hT2_int : IsPInt p
      (∑ t ∈ range m, ∑ s ∈ Icc 1 (p - 1),
        ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ)) := by
    refine isPInt_sum hp _ _ fun t _ => isPInt_sum hp _ _ fun s hs => ?_
    have hnd : ¬ p ∣ p * t + s := by
      rw [Nat.dvd_add_right (dvd_mul_right p t)]
      exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
    have hcast : ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ) =
        ((((2 : ℤ) ^ (p * t + s) - 2 : ℤ) : ℚ)) / ((p * t + s : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact isPInt_div_nat _ hnd
  have hT2_inner : ∀ t : ℕ, ModEqP p
      (∑ s ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ))
      ((2 ^ t * AP p) % p) := by
    intro t
    have hsum := modEqP_sum (p := p) (t := 1) hp (Icc 1 (p - 1))
      (fun s => ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ))
      (fun s => (((2 ^ (p * t + s) % p + p - 2) % p) * invP p s) % p)
      (fun s hs => by
        have hnd : ¬ p ∣ p * t + s := by
          rw [Nat.dvd_add_right (dvd_mul_right p t)]
          exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
        have hcast : ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ) =
            ((((2 : ℤ) ^ (p * t + s) - 2 : ℤ) : ℚ)) / ((p * t + s : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        exact isPInt_div_nat _ hnd)
      (fun s hs => by
        have hs1 := (mem_Icc.mp hs).1
        have hs2 := (mem_Icc.mp hs).2
        have hnds : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs1 (by omega)
        have hnd : ¬ p ∣ p * t + s := by
          rw [Nat.dvd_add_right (dvd_mul_right p t)]
          exact hnds
        have hinv : ((p * t + s) * invP p s) % p = 1 % p := by
          rw [add_mul, mul_assoc, Nat.mul_add_mod]
          exact mul_invP_mod hp hnds
        have hcast : ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ) =
            ((((2 : ℤ) ^ (p * t + s) - 2 : ℤ) : ℚ)) / ((p * t + s : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        have hdm := modEqP_div_nat (p := p) (t := 1) hp ((2 : ℤ) ^ (p * t + s) - 2)
          hnd (by rw [pow_one]; exact hinv) (by rw [pow_one]; exact int_sub_two_mod (k := p * t + s) hp.two_le)
        simpa [pow_one] using hdm)
    refine modEqP_of_mod_eq (by simpa using hsum) ?_
    have hZ : (((∑ s ∈ Icc 1 (p - 1),
        (((2 ^ (p * t + s) % p + p - 2) % p) * invP p s) % p) : ℕ) : ZMod p) =
        (((2 ^ t * AP p : ℕ) : ZMod p)) := by
      push_cast [AP]
      rw [ZMod.natCast_mod]
      push_cast
      have hterm : ∀ s ∈ Icc 1 (p - 1),
          (((((2 ^ (p * t + s) % p + p - 2) % p) * invP p s) % p : ℕ) : ZMod p) =
          (2 : ZMod p) ^ t * (((2 ^ s % p : ℕ) : ZMod p) * (invP p s : ZMod p)) -
          2 * (invP p s : ZMod p) := by
        intro s _
        rw [ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_mod]
        have hsub : ((2 ^ (p * t + s) % p + p - 2 : ℕ) : ZMod p) =
            ((2 ^ (p * t + s) % p : ℕ) : ZMod p) - 2 := by
          have hge : 2 ≤ 2 ^ (p * t + s) % p + p := by omega
          rw [Nat.cast_sub hge, Nat.cast_add, ZMod.natCast_self, add_zero]
          simp
        rw [hsub, ZMod.natCast_mod, ZMod.natCast_mod]
        have h2pt : ((2 ^ (p * t + s) : ℕ) : ZMod p) = (2 : ZMod p) ^ t * (2 : ZMod p) ^ s := by
          have : Fact p.Prime := ⟨hp⟩
          have h2p : (2 : ZMod p) ^ p = 2 := by simp [ZMod.pow_card]
          push_cast
          rw [pow_add, pow_mul, h2p]
        rw [h2pt]
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hB0 : (∑ s ∈ Icc 1 (p - 1), (invP p s : ZMod p)) = 0 := by
        have hcast : (∑ s ∈ Icc 1 (p - 1), (invP p s : ZMod p)) = ((BP p : ℕ) : ZMod p) := by
          unfold BP
          rw [ZMod.natCast_mod]
          push_cast
          rfl
        rw [hcast, hB, Nat.cast_zero]
      rw [hB0, mul_zero, sub_zero]
    have hZ' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hZ
    simpa [Nat.mod_mod] using hZ'
  have hT2_mod : ModEqP p
      (∑ t ∈ range m, ∑ s ∈ Icc 1 (p - 1),
        ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ))
      ((∑ t ∈ range m, 2 ^ t * AP p) % p) := by
    have h := modEqP_sum (p := p) (t := 1) hp (range m)
      (fun t => ∑ s ∈ Icc 1 (p - 1), ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ))
      (fun t => (2 ^ t * AP p) % p)
      (fun t _ => isPInt_sum hp _ _ fun s hs => by
        have hnd : ¬ p ∣ p * t + s := by
          rw [Nat.dvd_add_right (dvd_mul_right p t)]
          exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
        have hcast : ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ) =
            ((((2 : ℤ) ^ (p * t + s) - 2 : ℤ) : ℚ)) / ((p * t + s : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        exact isPInt_div_nat _ hnd)
      (fun t _ => by simpa using hT2_inner t)
    refine modEqP_of_mod_eq (by simpa using h) ?_
    rw [Nat.mod_mod, Nat.mod_mod]
    have hZ : (((∑ t ∈ range m, (2 ^ t * AP p) % p : ℕ) : ZMod p)) =
        (((∑ t ∈ range m, 2 ^ t * AP p : ℕ) : ZMod p)) := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [ZMod.natCast_mod]
      push_cast
      rfl
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hZ
  have hT12_zero : ((∑ j ∈ Icc 1 m, 2 ^ j * qP) % p + (∑ t ∈ range m, 2 ^ t * AP p) % p) % p = 0 := by
    have hshift : ∑ j ∈ Icc 1 m, 2 ^ j * qP = ∑ t ∈ range m, 2 ^ t * (2 * qP) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
      · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
      · intro t ht; simp only [mem_range] at ht
        exact ⟨t + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro j hj
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        have hpow : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        rw [hpow]
        ring
    rw [← Nat.add_mod, hshift, ← Finset.sum_add_distrib]
    have hfact : ∑ t ∈ range m, (2 ^ t * (2 * qP) + 2 ^ t * AP p) =
        (∑ t ∈ range m, 2 ^ t) * (AP p + 2 * qP) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfact, Nat.mul_mod, hAB, mul_zero, Nat.zero_mod]
  have hT12_mod : ModEqP p
      ((∑ j ∈ Icc 1 m, ((2 : ℚ) ^ (p * j) - (2 : ℚ) ^ j) / ((p * j : ℕ) : ℚ)) +
       (∑ t ∈ range m, ∑ s ∈ Icc 1 (p - 1),
         ((2 : ℚ) ^ (p * t + s) - 2) / ((p * t + s : ℕ) : ℚ))) 0 := by
    have h := modEqP_add (p := p) (t := 1) hp hT1_int hT2_int
      (by simpa using hT1_mod) (by simpa using hT2_mod)
    rw [pow_one, hT12_zero] at h
    exact h
  have hT3_int : IsPInt p
      (∑ s ∈ Icc 1 r, ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ)) := by
    refine isPInt_sum hp _ _ fun s hs => ?_
    have hnd : ¬ p ∣ p * m + s := by
      rw [Nat.dvd_add_right (dvd_mul_right p m)]
      exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
    have hcast : ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ) =
        ((((2 : ℤ) ^ (p * m + s) - 2 : ℤ) : ℚ)) / ((p * m + s : ℕ) : ℚ) := by push_cast; rfl
    rw [hcast]
    exact isPInt_div_nat _ hnd
  have hT3_mod : ModEqP p
      (∑ s ∈ Icc 1 r, ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ))
      (tailSum p m r) := by
    have h := modEqP_sum (p := p) (t := 1) hp (Icc 1 r)
      (fun s => ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ))
      (fun s => (((2 ^ ((m + s) % (p - 1)) + p - 2) % p) * invP p s) % p)
      (fun s hs => by
        have hnd : ¬ p ∣ p * m + s := by
          rw [Nat.dvd_add_right (dvd_mul_right p m)]
          exact Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
        have hcast : ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ) =
            ((((2 : ℤ) ^ (p * m + s) - 2 : ℤ) : ℚ)) / ((p * m + s : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        exact isPInt_div_nat _ hnd)
      (fun s hs => by
        have hs1 := (mem_Icc.mp hs).1
        have hs2 := (mem_Icc.mp hs).2
        have hnds : ¬ p ∣ s := Nat.not_dvd_of_pos_of_lt hs1 (by omega)
        have hnd : ¬ p ∣ p * m + s := by
          rw [Nat.dvd_add_right (dvd_mul_right p m)]
          exact hnds
        have hinv : ((p * m + s) * invP p s) % p = 1 % p := by
          rw [add_mul, mul_assoc, Nat.mul_add_mod]
          exact mul_invP_mod hp hnds
        have hpow := pow_two_mul_add_mod hp hp2 m s
        have h2div : (p : ℤ) ∣ ((2 : ℤ) ^ (p * m + s) - 2) -
            (((2 ^ ((m + s) % (p - 1)) + p - 2) % p : ℕ) : ℤ) := by
          have hbase := int_sub_two_mod (p := p) (k := p * m + s) hp.two_le
          have hsame : (2 ^ (p * m + s) % p + p - 2) % p =
              (2 ^ ((m + s) % (p - 1)) + p - 2) % p := by
            rw [hpow]
            have hge1 : 2 ≤ 2 ^ ((m + s) % (p - 1)) % p + p := by omega
            have hge2 : 2 ≤ 2 ^ ((m + s) % (p - 1)) + p := Nat.le_add_left_of_le hp.two_le
            have hZ : (((2 ^ ((m + s) % (p - 1)) % p + p - 2 : ℕ) : ZMod p)) =
                (((2 ^ ((m + s) % (p - 1)) + p - 2 : ℕ) : ZMod p)) := by
              rw [Nat.cast_sub hge1, Nat.cast_sub hge2, Nat.cast_add, Nat.cast_add,
                ZMod.natCast_mod]
            exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hZ
          rwa [hsame] at hbase
        have hcast : ((2 : ℚ) ^ (p * m + s) - 2) / ((p * m + s : ℕ) : ℚ) =
            ((((2 : ℤ) ^ (p * m + s) - 2 : ℤ) : ℚ)) / ((p * m + s : ℕ) : ℚ) := by push_cast; rfl
        rw [hcast]
        have hdm := modEqP_div_nat (p := p) (t := 1) hp ((2 : ℤ) ^ (p * m + s) - 2)
          hnd (by rw [pow_one]; exact hinv) (by rw [pow_one]; exact h2div)
        simpa [pow_one] using hdm)
    refine modEqP_of_mod_eq (by simpa using h) ?_
    unfold tailSum
    rw [Nat.mod_mod, Nat.mod_mod]
    have hZ : (((∑ s ∈ Icc 1 r,
        ((2 ^ ((m + s) % (p - 1)) + p - 2) * invP p s) % p : ℕ) : ZMod p)) =
        (((∑ s ∈ Icc 1 r,
          ((2 ^ ((m + s) % (p - 1)) + p - 2) % p) * invP p s : ℕ) : ZMod p)) := by
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ZMod.natCast_mod]
      push_cast
      rw [ZMod.natCast_mod]
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hZ
  have htot := modEqP_add (p := p) (t := 1) hp (isPInt_add hp hT1_int hT2_int) hT3_int
    (by simpa using hT12_mod) (by simpa using hT3_mod)
  simpa [tailSum] using htot

-- Fast verified prefix-sum checker in Nat

private def splitP (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, e, u => (e, u)
  | fuel + 1, e, u =>
    if u % p = 0 then splitP p fuel (e + 1) (u / p) else (e, u)

private lemma splitP_spec (p fuel e u : ℕ) :
    let res := splitP p fuel e u
    p ^ e * u = p ^ res.1 * res.2 ∧ res.1 ≤ e + fuel := by
  induction fuel generalizing e u with
  | zero =>
    simp [splitP]
  | succ fuel ih =>
    unfold splitP
    split_ifs with h0
    · obtain ⟨h1, h2⟩ := ih (e + 1) (u / p)
      have hdiv : p * (u / p) = u := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      refine ⟨?_, by omega⟩
      rw [← h1, pow_succ, mul_assoc, hdiv]
    · exact ⟨rfl, by omega⟩

private def newtonStep (M u x : ℕ) : ℕ :=
  (x * (M + 2 - (u * x) % M)) % M

private def inv3 (u : ℕ) : ℕ :=
  let M := 59049
  let x0 := u % 3
  let x1 := newtonStep M u x0
  let x2 := newtonStep M u x1
  let x3 := newtonStep M u x2
  newtonStep M u x3

private def inv19 (u : ℕ) : ℕ :=
  let M := 130321
  let x0 := powMod u 17 19
  let x1 := newtonStep M u x0
  newtonStep M u x1

private def inv53 (u : ℕ) : ℕ :=
  let M := 7890481
  let x0 := powMod u 51 53
  let x1 := newtonStep M u x0
  newtonStep M u x1

private structure CheckState where
  k : ℕ
  pow2 : ℕ
  acc : ℕ
  ok : Bool

private def stepCheck (p E M pE1 : ℕ) (inv : ℕ → ℕ) (targets : List ℕ)
    (probeK probeQ : ℕ) (st : CheckState) : CheckState :=
  if !st.ok then st
  else
    let k' := st.k + 1
    let pow2' := (2 * st.pow2) % M
    let sp := splitP p E 0 k'
    let e := sp.1
    let u := sp.2
    let invU := inv (u % M)
    let uOk := (u % p != 0) && ((u * invU) % M == 1)
    let numM := (pow2' + M - 2) % M
    let term := (p ^ (E - e) * numM % M * invU) % M
    let acc' := (st.acc + term) % M
    let hitOk := (acc' % pE1 == 0) == targets.elem k'
    let probeOk := if k' == probeK then (acc' / pE1 == probeQ) else true
    ⟨k', pow2', acc', uOk && hitOk && probeOk⟩

private def iterSteps (f : CheckState → CheckState) : ℕ → CheckState → CheckState
  | 0, st => st
  | n + 1, st => iterSteps f n (f st)

private def checkChain (f : CheckState → CheckState) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (k0, p0, a0) :: (k1, p1, a1) :: rest =>
    if k0 ≤ k1 then
      let st := iterSteps f (k1 - k0) ⟨k0, p0, a0, true⟩
      st.ok && (st.k == k1) && (st.pow2 == p1) && (st.acc == a1) &&
        checkChain f ((k1, p1, a1) :: rest)
    else false

private def runCheck (p E M pE1 : ℕ) (inv : ℕ → ℕ) (targets : List ℕ)
    (probeK probeQ : ℕ) (cps : List (ℕ × ℕ × ℕ)) : Bool :=
  let f := stepCheck p E M pE1 inv targets probeK probeQ
  checkChain f cps

private def StateInv (p E : ℕ) (targets : List ℕ) (probeK probeQ : ℕ) (st : CheckState) : Prop :=
  st.ok = true →
    st.pow2 = 2 ^ st.k % p ^ (E + 2) ∧
    IsPInt p ((p : ℚ) ^ E * S st.k) ∧
    ModEqP (p ^ (E + 2)) ((p : ℚ) ^ E * S st.k) st.acc ∧
    (∀ n, 1 ≤ n → n ≤ st.k → ((p : ℤ) ∣ a n ↔ n ∈ targets)) ∧
    (probeK ≤ st.k → probeK ∈ targets →
      IsPInt p (S probeK / (p : ℚ)) ∧ ModEqP p (S probeK / (p : ℚ)) probeQ)

private lemma stateInv_step {p E : ℕ} (hp : p.Prime) (inv : ℕ → ℕ)
    (targets : List ℕ) (probeK probeQ : ℕ) (st : CheckState)
    (hinv : StateInv p E targets probeK probeQ st) :
    StateInv p E targets probeK probeQ
      (stepCheck p E (p ^ (E + 2)) (p ^ (E + 1)) inv targets probeK probeQ st) := by
  intro hok'
  unfold stepCheck at hok' ⊢
  cases hok : st.ok
  · simp [hok] at hok'
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
    obtain ⟨hpow2, hint, hmod, hrange, hprobe⟩ := hinv hok
    set M := p ^ (E + 2)
    set pE1 := p ^ (E + 1)
    set k' := st.k + 1
    set pow2' := (2 * st.pow2) % M
    set sp := splitP p E 0 k'
    set e := sp.1
    set u := sp.2
    set invU := inv (u % M)
    set numM := (pow2' + M - 2) % M
    set term := (p ^ (E - e) * numM % M * invU) % M
    set acc' := (st.acc + term) % M
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok'
    rcases hok' with ⟨⟨⟨hu_mod, hinvU⟩, hhit⟩, hpr⟩
    have hM2 : 2 ≤ M := by
      have hp2 : 2 ≤ p := hp.two_le
      calc
        2 ≤ p ^ 1 := by simpa using hp2
        _ ≤ p ^ (E + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    have hpow2' : pow2' = 2 ^ k' % M := by
      dsimp only [pow2', k']
      rw [hpow2, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hsp := splitP_spec p E 0 k'
    simp only [pow_zero, one_mul, zero_add] at hsp
    have hk_eq : k' = p ^ e * u := hsp.1
    have he_le : e ≤ E := hsp.2
    have hndu : ¬ p ∣ u := fun hd => hu_mod (Nat.mod_eq_zero_of_dvd hd)
    have hS_succ : S k' = S st.k + ((2 : ℚ) ^ k' - 2) / (k' : ℚ) := by
      unfold S
      have heq : Icc 1 k' = insert k' (Icc 1 st.k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [heq, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      ring
    have hterm_eq : (p : ℚ) ^ E * (((2 : ℚ) ^ k' - 2) / (k' : ℚ)) =
        ((((p ^ (E - e) : ℕ) : ℤ) * ((2 : ℤ) ^ k' - 2) : ℤ) : ℚ) / (u : ℚ) := by
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hu0 : (u : ℚ) ≠ 0 := by
        have : u ≠ 0 := fun h => hndu (h ▸ dvd_zero p)
        exact_mod_cast this
      have hkq : (k' : ℚ) = (p : ℚ) ^ e * (u : ℚ) := by exact_mod_cast hk_eq
      have hpe : (p : ℚ) ^ E = (p : ℚ) ^ (E - e) * (p : ℚ) ^ e := by
        rw [← pow_add]; congr 1; omega
      rw [hkq, hpe]
      push_cast
      field_simp [hp0, hu0]
    have hterm_int : IsPInt p ((p : ℚ) ^ E * (((2 : ℚ) ^ k' - 2) / (k' : ℚ))) := by
      rw [hterm_eq]
      exact isPInt_div_nat _ hndu
    have hterm_mod : ModEqP M ((p : ℚ) ^ E * (((2 : ℚ) ^ k' - 2) / (k' : ℚ))) term := by
      rw [hterm_eq]
      have hnum_dvd : (M : ℤ) ∣ ((2 : ℤ) ^ k' - 2) - (numM : ℤ) := by
        have h1 : (M : ℤ) ∣ (2 : ℤ) ^ k' - (pow2' : ℤ) := by
          rw [hpow2']
          refine ⟨(2 ^ k' / M : ℕ), ?_⟩
          have hdm : (M : ℤ) * ((2 ^ k' / M : ℕ) : ℤ) + ((2 ^ k' % M : ℕ) : ℤ) = (2 : ℤ) ^ k' := by
            exact_mod_cast Nat.div_add_mod (2 ^ k') M
          linarith
        have h2 : (M : ℤ) ∣ ((pow2' + M - 2 : ℕ) : ℤ) - (numM : ℤ) := by
          refine ⟨((pow2' + M - 2) / M : ℕ), ?_⟩
          have hdm : (M : ℤ) * (((pow2' + M - 2) / M : ℕ) : ℤ) + (numM : ℤ) =
              ((pow2' + M - 2 : ℕ) : ℤ) := by
            exact_mod_cast Nat.div_add_mod (pow2' + M - 2) M
          linarith
        have h3 : ((pow2' + M - 2 : ℕ) : ℤ) = (pow2' : ℤ) + (M : ℤ) - 2 := by omega
        have heq : ((2 : ℤ) ^ k' - 2) - (numM : ℤ) =
            ((2 : ℤ) ^ k' - (pow2' : ℤ)) + (((pow2' + M - 2 : ℕ) : ℤ) - (numM : ℤ)) - (M : ℤ) := by
          linarith
        rw [heq]
        exact dvd_sub (dvd_add h1 h2) (dvd_refl _)
      have hprod_dvd : (M : ℤ) ∣ (((p ^ (E - e) : ℕ) : ℤ) * ((2 : ℤ) ^ k' - 2)) -
          ((p ^ (E - e) * numM % M : ℕ) : ℤ) := by
        have h1 : (M : ℤ) ∣ ((p ^ (E - e) : ℕ) : ℤ) * (((2 : ℤ) ^ k' - 2) - (numM : ℤ)) :=
          dvd_mul_of_dvd_right hnum_dvd _
        have h2 : (M : ℤ) ∣ ((p ^ (E - e) * numM : ℕ) : ℤ) - ((p ^ (E - e) * numM % M : ℕ) : ℤ) := by
          refine ⟨((p ^ (E - e) * numM) / M : ℕ), ?_⟩
          have := Nat.div_add_mod (p ^ (E - e) * numM) M
          omega
        have heq : (((p ^ (E - e) : ℕ) : ℤ) * ((2 : ℤ) ^ k' - 2)) -
            ((p ^ (E - e) * numM % M : ℕ) : ℤ) =
            ((p ^ (E - e) : ℕ) : ℤ) * (((2 : ℤ) ^ k' - 2) - (numM : ℤ)) +
            (((p ^ (E - e) * numM : ℕ) : ℤ) - ((p ^ (E - e) * numM % M : ℕ) : ℤ)) := by
          push_cast
          ring
        rw [heq]
        exact dvd_add h1 h2
      have hinv1 : (u * invU) % M = 1 % M := by
        rw [hinvU, Nat.mod_eq_of_lt (by omega : 1 < M)]
      exact modEqP_div_nat (p := p) (t := E + 2) hp _ hndu hinv1 hprod_dvd
    have hint' : IsPInt p ((p : ℚ) ^ E * S k') := by
      rw [hS_succ, mul_add]
      exact isPInt_add hp hint hterm_int
    have hmod' : ModEqP M ((p : ℚ) ^ E * S k') acc' := by
      rw [hS_succ, mul_add]
      exact modEqP_add (p := p) (t := E + 2) hp hint hterm_int hmod hterm_mod
    have hk_iff : (p : ℤ) ∣ a k' ↔ k' ∈ targets := by
      change (p : ℤ) ∣ (S k').num ↔ k' ∈ targets
      rw [dvd_num_iff_of_modEqP_pow hp hint' hmod']
      have h1 : pE1 ∣ acc' ↔ (acc' % pE1 == 0) = true := by
        simp [Nat.dvd_iff_mod_eq_zero]
      rw [h1, hhit, List.elem_eq_mem, decide_eq_true_iff]
    refine ⟨hpow2', hint', hmod', ?_, ?_⟩
    · intro n hn1 hnk
      by_cases hne : n = k'
      · subst hne; exact hk_iff
      · exact hrange n hn1 (by omega)
    · intro hpk hmem
      by_cases heq : k' = probeK
      · subst heq
        simp only [↓reduceIte, beq_iff_eq] at hpr
        have hdvd : pE1 ∣ acc' := by
          have : (acc' % pE1 == 0) = true := by
            rw [hhit, List.elem_eq_mem, decide_eq_true_iff]
            exact hmem
          exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp this)
        have hdp := div_p_of_modEqP_pow hp hint' hmod' hdvd
        rwa [hpr] at hdp
      · exact hprobe (by omega) hmem

private lemma stateInv_iterSteps {p E : ℕ} (hp : p.Prime) (inv : ℕ → ℕ)
    (targets : List ℕ) (probeK probeQ n : ℕ) (st : CheckState)
    (hinv : StateInv p E targets probeK probeQ st) :
    let f := stepCheck p E (p ^ (E + 2)) (p ^ (E + 1)) inv targets probeK probeQ
    StateInv p E targets probeK probeQ (iterSteps f n st) := by
  induction n generalizing st with
  | zero => exact hinv
  | succ n ih => exact ih _ (stateInv_step hp inv targets probeK probeQ st hinv)

private lemma checkChain_sound {p E : ℕ} (hp : p.Prime) (inv : ℕ → ℕ)
    (targets : List ℕ) (probeK probeQ : ℕ)
    (k0 p0 a0 : ℕ) (rest : List (ℕ × ℕ × ℕ))
    (hstart : StateInv p E targets probeK probeQ ⟨k0, p0, a0, true⟩)
    (hok : checkChain (stepCheck p E (p ^ (E + 2)) (p ^ (E + 1)) inv targets probeK probeQ)
      ((k0, p0, a0) :: rest) = true) :
    let last := ((k0, p0, a0) :: rest).getLast (List.cons_ne_nil _ _)
    StateInv p E targets probeK probeQ ⟨last.1, last.2.1, last.2.2, true⟩ := by
  induction rest generalizing k0 p0 a0 with
  | nil =>
    exact hstart
  | cons nxt tl ih =>
    rcases nxt with ⟨k1, p1, a1⟩
    unfold checkChain at hok
    split_ifs at hok with hle
    · simp only [Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨⟨hst_ok, hst_k⟩, hst_p⟩, hst_a⟩, hrest⟩
      set f := stepCheck p E (p ^ (E + 2)) (p ^ (E + 1)) inv targets probeK probeQ
      have hst_inv : StateInv p E targets probeK probeQ
          (iterSteps f (k1 - k0) ⟨k0, p0, a0, true⟩) :=
        stateInv_iterSteps hp inv targets probeK probeQ (k1 - k0) ⟨k0, p0, a0, true⟩ hstart
      have hst_eq : iterSteps f (k1 - k0) ⟨k0, p0, a0, true⟩ = ⟨k1, p1, a1, true⟩ := by
        cases h : iterSteps f (k1 - k0) ⟨k0, p0, a0, true⟩
        simp only [h] at hst_ok hst_k hst_p hst_a
        subst hst_ok; subst hst_k; subst hst_p; subst hst_a
        rfl
      rw [hst_eq] at hst_inv
      have hres := ih k1 p1 a1 hst_inv hrest
      simpa using hres

private lemma runCheck_sound {p E : ℕ} (hp : p.Prime) (inv : ℕ → ℕ)
    (targets : List ℕ) (probeK probeQ N : ℕ)
    (rest : List (ℕ × ℕ × ℕ))
    (hlast : (((0, 1, 0) :: rest).getLast (List.cons_ne_nil _ _)).1 = N)
    (hprobe_pos : 1 ≤ probeK)
    (hok : runCheck p E (p ^ (E + 2)) (p ^ (E + 1)) inv targets probeK probeQ ((0, 1, 0) :: rest) = true) :
    (∀ n, 1 ≤ n → n ≤ N → ((p : ℤ) ∣ a n ↔ n ∈ targets)) ∧
    (probeK ≤ N → probeK ∈ targets →
      IsPInt p (S probeK / (p : ℚ)) ∧ ModEqP p (S probeK / (p : ℚ)) probeQ) := by
  have h0 : StateInv p E targets probeK probeQ ⟨0, 1, 0, true⟩ := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [pow_zero]
      have hM2 : 1 < p ^ (E + 2) := by
        calc
          1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (E + 2) := Nat.pow_le_pow_right hp.pos (by omega)
      exact (Nat.mod_eq_of_lt hM2).symm
    · simp [S, isPInt_zero p hp]
    · simp [S, modEqP_zero]
    · intro n hn1 hn0; dsimp at hn0; omega
    · intro hle _; dsimp at hle; omega
  have hfin := checkChain_sound hp inv targets probeK probeQ 0 1 0 rest h0 hok
  obtain ⟨_, _, _, hrange, hprobe⟩ := hfin rfl
  dsimp only at hrange hprobe
  rw [hlast] at hrange hprobe
  exact ⟨hrange, hprobe⟩

private lemma classify_prime {p E : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (inv : ℕ → ℕ)
    (targets : List ℕ) (probeK probeQ N : ℕ) (rest : List (ℕ × ℕ × ℕ))
    (hlast : (((0, 1, 0) :: rest).getLast (List.cons_ne_nil _ _)).1 = N)
    (hpN : p ≤ N)
    (hprobe_pos : 1 ≤ probeK)
    (hprobe_mem : probeK ∈ targets)
    (hprobe_le : probeK ≤ N)
    (hmax : ∀ x ∈ targets, x ≤ N)
    (honly : ∀ x ∈ targets, (N + 1) / p ≤ x → x = probeK)
    (hAB : (AP p + 2 * ((2 ^ (p - 1) - 1) / p)) % p = 0)
    (hB : BP p = 0)
    (hcheck : runCheck p E (p ^ (E + 2)) (p ^ (E + 1)) inv targets probeK probeQ ((0, 1, 0) :: rest) = true)
    (hchildren : ∀ r : Fin p, (probeQ + tailSum p probeK r.val) % p ≠ 0) :
    ∀ n : ℕ, 0 < n → ((p : ℤ) ∣ a n ↔ n ∈ targets) := by
  obtain ⟨hrange, hprobe_fn⟩ :=
    runCheck_sound hp inv targets probeK probeQ N rest hlast hprobe_pos hcheck
  obtain ⟨hprobe_int, hprobe_mod⟩ := hprobe_fn hprobe_le hprobe_mem
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hle : n ≤ N
    · exact hrange n hn hle
    · have hgt : N + 1 ≤ n := by omega
      have hnotmem : n ∉ targets := fun hm => absurd (hmax n hm) (by omega)
      rw [iff_false_right hnotmem]
      intro hdvd
      have hm_lt : n / p < n := Nat.div_lt_self hn hp.one_lt
      have hm_dvd : (p : ℤ) ∣ a (n / p) := dvd_a_div hp hp2 hdvd
      have hm_pos : 0 < n / p := Nat.div_pos (by omega) hp.pos
      have hm_mem : n / p ∈ targets := (ih (n / p) hm_lt hm_pos).mp hm_dvd
      have hm_ge : (N + 1) / p ≤ n / p := Nat.div_le_div_right hgt
      have hm_eq : n / p = probeK := honly (n / p) hm_mem hm_ge
      have hstep := modEqP_S_step hp hp2 hAB hB probeK (n % p) (Nat.mod_lt n hp.pos)
      have hstep_int := isPInt_S_sub_div hp hp2 probeK (n % p) (Nat.mod_lt n hp.pos)
      have hadd := modEqP_add (p := p) (t := 1) hp hprobe_int hstep_int
        (by simpa using hprobe_mod) (by simpa using hstep)
      have hSn_eq : S probeK / (p : ℚ) + (S (p * probeK + n % p) - S probeK / (p : ℚ)) = S n := by
        have hn_eq : p * probeK + n % p = n := by
          rw [← hm_eq, Nat.div_add_mod]
        rw [hn_eq]
        ring
      rw [hSn_eq, pow_one] at hadd
      have hSn_int : IsPInt p (S n) := by
        rw [← hSn_eq]
        exact isPInt_add hp hprobe_int hstep_int
      have h0 : p ∣ (probeQ + tailSum p probeK (n % p)) % p :=
        (dvd_num_iff_of_modEqP hp hSn_int hadd).mp hdvd
      have hmod0 : (probeQ + tailSum p probeK (n % p)) % p = 0 := by
        have hlt := Nat.mod_lt (probeQ + tailSum p probeK (n % p)) hp.pos
        exact Nat.eq_zero_of_dvd_of_lt h0 hlt
      exact hchildren ⟨n % p, Nat.mod_lt n hp.pos⟩ hmod0

def L3 : List ℕ :=
  [1, 3, 10, 11, 32, 34, 35, 98, 104, 106, 107, 314, 321, 944, 2834, 8504]

def L19 : List ℕ := [1, 19, 361]

def L53 : List ℕ := [1, 53, 2809]

private def cp3Rest : List (ℕ × ℕ × ℕ) := [
  (200, 57649, 21222), (400, 11383, 5508), (600, 7030, 46440),
  (800, 19183, 45765), (1000, 11095, 50841), (1200, 55936, 41202), (1400, 47623, 33669),
  (1600, 53170, 53955), (1800, 22789, 35163), (2000, 40909, 19881), (2200, 4930, 48141),
  (2400, 6733, 54621), (2600, 21640, 25272), (2800, 55186, 19440), (3000, 34741, 16947),
  (3200, 18976, 36144), (3400, 5650, 6660), (3600, 2566, 53100), (3800, 9589, 48591),
  (4000, 38572, 4014), (4200, 29035, 30906), (4400, 35761, 32646), (4600, 8152, 46821),
  (4800, 42706, 37668), (5000, 28237, 38748), (5200, 31030, 29163), (5400, 18064, 11721),
  (5600, 42421, 46146), (5800, 13894, 2082), (6000, 34570, 45993), (6200, 22180, 18858),
  (6400, 7774, 46830), (6600, 40465, 35730), (6800, 36040, 57762), (7000, 30895, 468),
  (7200, 29917, 18207), (7400, 40990, 21681), (7600, 9628, 3942), (7800, 43021, 47790),
  (8000, 580, 20169), (8200, 14686, 11448), (8400, 47701, 45846), (8504, 45562, 19683)
]

private def cp19Rest : List (ℕ × ℕ × ℕ) := [
  (200, 101787, 104196), (379, 62683, 71117)
]

private def cp53Rest : List (ℕ × ℕ × ℕ) := [
  (200, 3838254, 6820411), (400, 2941112, 1647770), (600, 5212811, 2739411),
  (800, 2738269, 4092501), (1000, 3907440, 4684087), (1200, 2244301, 7123253), (1400, 1373134, 5303233),
  (1600, 6065048, 954583), (1800, 3337664, 532385), (2000, 6618600, 5585776), (2200, 6697002, 7425406),
  (2400, 6322732, 5172906), (2600, 3969012, 2433336), (2800, 3423158, 4184403), (2861, 7679013, 4210691)
]

private lemma check_3 :
    runCheck 3 8 (3 ^ (8 + 2)) (3 ^ (8 + 1)) inv3 L3 8504 1 ((0, 1, 0) :: cp3Rest) = true := by
  decide +kernel

private lemma check_19 :
    runCheck 19 2 (19 ^ (2 + 2)) (19 ^ (2 + 1)) inv19 L19 361 6 ((0, 1, 0) :: cp19Rest) = true := by
  decide +kernel

private lemma check_53 :
    runCheck 53 2 (53 ^ (2 + 2)) (53 ^ (2 + 1)) inv53 L53 2809 35 ((0, 1, 0) :: cp53Rest) = true := by
  decide +kernel

lemma classify_3 : ∀ n : ℕ, 0 < n → ((3 : ℤ) ∣ a n ↔ n ∈ L3) :=
  classify_prime (p := 3) (E := 8) (by decide) (by decide) inv3 L3 8504 1 8504 cp3Rest
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    check_3 (by decide +kernel)

lemma classify_19 : ∀ n : ℕ, 0 < n → ((19 : ℤ) ∣ a n ↔ n ∈ L19) :=
  classify_prime (p := 19) (E := 2) (by decide) (by decide) inv19 L19 361 6 379 cp19Rest
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    check_19 (by decide +kernel)

lemma classify_53 : ∀ n : ℕ, 0 < n → ((53 : ℤ) ∣ a n ↔ n ∈ L53) :=
  classify_prime (p := 53) (E := 2) (by decide) (by decide) inv53 L53 2809 35 2861 cp53Rest
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    check_53 (by decide +kernel)

end OMA.P_oeis_a330718_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a330718_R1_H3_R1.H1 := by
  intro n hn
  exact ⟨OMA.P_oeis_a330718_R1_H3_R1_H1.classify_3 n hn,
    OMA.P_oeis_a330718_R1_H3_R1_H1.classify_19 n hn,
    OMA.P_oeis_a330718_R1_H3_R1_H1.classify_53 n hn⟩
