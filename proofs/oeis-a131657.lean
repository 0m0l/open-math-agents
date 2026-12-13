import OMAStatements.S_oeis_a131657

open scoped BigOperators
open PowerSeries

namespace OeisA131657Disproof

/-!
# Disproof of `OMA.S_oeis_a131657.main`

In `OMA.S_oeis_a131657`, `B n` is defined with `harmonic (n * j)` (without `- harmonic j`),
while `Xi 7 = 1 / 140` gives `7! * Xi 7 = 36`. We prove `Integral 7 54` (`54 = 2 * 3^3 > 36`)
using Dwork's Lemma and Dwork's theory of `p`-adic formal congruences (following Krattenthaler
and Rivoal, *Duke Math. J.* 2010 / *Séminaires et Congrès* 2011), contradicting
`IsGreatest {b | 0 < b ∧ Integral 7 b} 36`.
-/

/-! ## Section 1: `p`-adic integrality (`PMul`) in `ℚ` -/

/-- `PMul p e q` means `q ∈ p^e · ℤ_{(p)}`. -/
def PMul (p : ℕ) (e : ℤ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ p ∣ b ∧ q = (a : ℚ) * (p : ℚ) ^ e / (b : ℚ)

lemma PMul_zero (p : ℕ) (e : ℤ) (hp : p.Prime) : PMul p e 0 :=
  ⟨0, 1, one_ne_zero, by simpa using hp.not_dvd_one, by simp⟩

lemma PMul_neg {p : ℕ} {e : ℤ} {q : ℚ} (h : PMul p e q) : PMul p e (-q) := by
  rcases h with ⟨a, b, hb0, hpb, rfl⟩
  exact ⟨-a, b, hb0, hpb, by push_cast; ring⟩

lemma PMul_add {p : ℕ} {e : ℤ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PMul p e q₁) (h₂ : PMul p e q₂) : PMul p e (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpb₁ h
    · exact hpb₂ h
  · have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
    have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
    push_cast
    field_simp [hb₁', hb₂']

lemma PMul_sub {p : ℕ} {e : ℤ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PMul p e q₁) (h₂ : PMul p e q₂) : PMul p e (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact PMul_add hp h₁ (PMul_neg h₂)

lemma PMul_mul {p : ℕ} {e₁ e₂ : ℤ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PMul p e₁ q₁) (h₂ : PMul p e₂ q₂) : PMul p (e₁ + e₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpb₁ h
    · exact hpb₂ h
  · have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    rw [zpow_add₀ hp0]
    ring

lemma PMul_mono {p : ℕ} {e₁ e₂ : ℤ} {q : ℚ} (hp : p.Prime) (hle : e₁ ≤ e₂)
    (h : PMul p e₂ q) : PMul p e₁ q := by
  rcases h with ⟨a, b, hb0, hpb, rfl⟩
  obtain ⟨k, hk⟩ := Int.exists_add_of_le hle
  refine ⟨a * (p : ℤ) ^ k, b, hb0, hpb, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [hk, zpow_add₀ hp0, zpow_natCast]
  push_cast
  ring

lemma PMul_sum {ι : Type*} {p : ℕ} {e : ℤ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PMul p e (f i)) : PMul p e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PMul_zero p e hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact PMul_add hp (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma PMul_intCast (p : ℕ) (hp : p.Prime) (z : ℤ) : PMul p 0 (z : ℚ) :=
  ⟨z, 1, one_ne_zero, by simpa using hp.not_dvd_one, by simp⟩

lemma PMul_natCast (p : ℕ) (hp : p.Prime) (n : ℕ) : PMul p 0 (n : ℚ) := by
  simpa using PMul_intCast p hp (n : ℤ)

lemma PMul_one (p : ℕ) (hp : p.Prime) : PMul p 0 1 := by
  simpa using PMul_natCast p hp 1

lemma PMul_mul_p_iff {p : ℕ} {e : ℤ} {q : ℚ} (hp : p.Prime) :
    PMul p (e + 1) ((p : ℚ) * q) ↔ PMul p e q := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · rintro ⟨a, b, hb0, hpb, hq⟩
    refine ⟨a, b, hb0, hpb, ?_⟩
    rw [zpow_add₀ hp0, zpow_one] at hq
    have : (p : ℚ) * q = (p : ℚ) * ((a : ℚ) * (p : ℚ) ^ e / (b : ℚ)) := by
      rw [hq]; ring
    exact mul_left_cancel₀ hp0 this
  · rintro ⟨a, b, hb0, hpb, rfl⟩
    refine ⟨a, b, hb0, hpb, ?_⟩
    rw [zpow_add₀ hp0, zpow_one]
    ring

lemma PMul_div_p_iff {p : ℕ} {e : ℤ} {q : ℚ} (hp : p.Prime) :
    PMul p (e - 1) (q / (p : ℚ)) ↔ PMul p e q := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1 : e - 1 + 1 = e := sub_add_cancel e 1
  have h2 : (p : ℚ) * (q / (p : ℚ)) = q := mul_div_cancel₀ q hp0
  rw [← PMul_mul_p_iff (e := e - 1) hp, h1, h2]

lemma PMul_div_nat_of_not_dvd {p : ℕ} {e : ℤ} {q : ℚ} {d : ℕ} (hp : p.Prime)
    (hq : PMul p e q) (hd0 : d ≠ 0) (hpd : ¬ p ∣ d) : PMul p e (q / (d : ℚ)) := by
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a, b * d, mul_ne_zero hb0 hd0, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hpb h
    · exact hpd h
  · push_cast; ring

lemma PMul_of_dvd_nat {p n k : ℕ} (hp : p.Prime) (hdvd : p ^ k ∣ n) :
    PMul p (k : ℤ) (n : ℚ) := by
  rcases hdvd with ⟨m, rfl⟩
  refine ⟨m, 1, one_ne_zero, by simpa using hp.not_dvd_one, ?_⟩
  push_cast
  rw [zpow_natCast]
  ring

lemma PMul_of_padicValNat {p n : ℕ} (hp : p.Prime) :
    PMul p (padicValNat p n : ℤ) (n : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  exact PMul_of_dvd_nat hp (pow_padicValNat_dvd)

lemma PMul_inv_of_padicValNat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    PMul p (-(padicValNat p n : ℤ)) ((n : ℚ)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p n
  have hdvd : p ^ v ∣ n := pow_padicValNat_dvd
  rcases hdvd with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    intro h; rw [h, mul_zero] at hm; exact hn hm
  have hpm : ¬ p ∣ m := by
    intro hpm
    have h1 : p ^ (v + 1) ∣ n := by
      rcases hpm with ⟨t, rfl⟩
      exact ⟨t, by rw [hm, pow_succ]; ring⟩
    have h2 : v + 1 ≤ v := (padicValNat_dvd_iff_le hn).mp h1
    omega
  refine ⟨1, m, hm0, hpm, ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hn' : (n : ℚ) = (p : ℚ) ^ v * (m : ℚ) := by exact_mod_cast hm
  rw [hn', zpow_neg, zpow_natCast]
  push_cast
  field_simp [hp0, hm']

lemma PMul_div_of_padicValNat {p n : ℕ} {e : ℤ} {q : ℚ} (hp : p.Prime) (hn : n ≠ 0)
    (hq : PMul p e q) : PMul p (e - padicValNat p n) (q / (n : ℚ)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact PMul_mul hp hq (PMul_inv_of_padicValNat hp hn)

lemma PMul_int_div_of_dvd {p : ℕ} {a b : ℤ} {k : ℕ} (hp : p.Prime)
    (h : ((p : ℤ) ^ k) ∣ a - b) : PMul p (k : ℤ) ((a : ℚ) - (b : ℚ)) := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, 1, one_ne_zero, by simpa using hp.not_dvd_one, ?_⟩
  have ht' : (a : ℚ) - (b : ℚ) = (p : ℚ) ^ k * (t : ℚ) := by exact_mod_cast ht
  rw [ht', zpow_natCast]
  ring

lemma PMul_of_ZMod_eq_zero {p : ℕ} {a : ℤ} {b : ℕ} (_hp : p.Prime)
    (hb0 : b ≠ 0) (hpb : ¬ p ∣ b) (h0 : (a : ZMod p) = 0) :
    PMul p 1 ((a : ℚ) / (b : ℚ)) := by
  have hpa : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0
  rcases hpa with ⟨c, rfl⟩
  refine ⟨c, b, hb0, hpb, ?_⟩
  push_cast; rw [zpow_one]; ring

/-- Mapping a `p`-adically integral rational to `ZMod p`. -/
noncomputable def toZMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

lemma rat_mul_eq_of_div_eq {q : ℚ} {a : ℤ} {b : ℕ} (hb0 : b ≠ 0)
    (hq : q = (a : ℚ) / (b : ℚ)) : q.num * (b : ℤ) = a * (q.den : ℤ) := by
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hd' : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [Rat.num_div_den q, hq]
  have h2 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := (div_eq_div_iff hd' hb').mp h1
  exact_mod_cast h2

lemma toZMod_eq_of_PMul {p : ℕ} {q : ℚ} {a : ℤ} {b : ℕ} (hp : p.Prime)
    (hb0 : b ≠ 0) (hpb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    toZMod p q = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := rat_mul_eq_of_div_eq hb0 hq
  have hpd : ¬ p ∣ q.den := by
    intro hpd
    have h1 : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hmul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) a
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h1 with hnum | hb'
    · have hnum' : p ∣ q.num.natAbs := Int.natCast_dvd.mp hnum
      exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum' hpd)
    · exact hpb (Int.natCast_dvd_natCast.mp hb')
  have hbZ : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hdZ : (q.den : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff q.den p).mp h)
  have hZ : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (fun x : ℤ => (x : ZMod p)) hmul
    simpa using this
  unfold toZMod
  rw [mul_inv_eq_iff_eq_mul₀ hdZ, mul_assoc, mul_comm ((b : ZMod p))⁻¹, ← mul_assoc,
      ← hZ, mul_assoc, mul_inv_cancel₀ hbZ, mul_one]

lemma PMul_one_iff_toZMod_eq_zero {p : ℕ} {q : ℚ} (hp : p.Prime) (hq : PMul p 0 q) :
    PMul p 1 q ↔ toZMod p q = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  rw [zpow_zero, mul_one]
  have htz : toZMod p ((a : ℚ) / (b : ℚ)) = (a : ZMod p) * ((b : ZMod p))⁻¹ :=
    toZMod_eq_of_PMul hp hb0 hpb rfl
  have hbZ : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  rw [htz, mul_eq_zero, _root_.inv_eq_zero]
  constructor
  · rintro ⟨a', b', hb'0, hpb', heq⟩
    left
    have hmul : a * (b' : ℤ) = a' * (p : ℤ) * (b : ℤ) := by
      have hb1 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
      have hb2 : (b' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb'0
      rw [zpow_one] at heq
      have h2 : (a : ℚ) * (b' : ℚ) = (a' : ℚ) * (p : ℚ) * (b : ℚ) := by
        have := (div_eq_div_iff hb1 hb2).mp heq; linarith
      exact_mod_cast h2
    have hZ : (a : ZMod p) * (b' : ZMod p) = 0 := by
      have := congrArg (fun x : ℤ => (x : ZMod p)) hmul
      push_cast at this
      simpa using this
    have hb'Z : (b' : ZMod p) ≠ 0 := fun h => hpb' ((ZMod.natCast_eq_zero_iff b' p).mp h)
    exact (mul_eq_zero.mp hZ).resolve_right hb'Z
  · intro h
    exact PMul_of_ZMod_eq_zero hp hb0 hpb (h.resolve_right hbZ)

lemma toZMod_add {p : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PMul p 0 q₁) (h₂ : PMul p 0 q₂) :
    toZMod p (q₁ + q₂) = toZMod p q₁ + toZMod p q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  simp only [zpow_zero, mul_one]
  rw [toZMod_eq_of_PMul hp hb₁ hpb₁ rfl, toZMod_eq_of_PMul hp hb₂ hpb₂ rfl]
  have hb₁' : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have hb₂' : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  have hadd : (a₁ : ℚ) / (b₁ : ℚ) + (a₂ : ℚ) / (b₂ : ℚ) =
      ((a₁ * b₂ + a₂ * b₁ : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
    push_cast; field_simp [hb₁', hb₂']
  have hpb12 : ¬ p ∣ b₁ * b₂ := fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂
  rw [toZMod_eq_of_PMul hp (mul_ne_zero hb₁ hb₂) hpb12 hadd]
  have hb₁Z : (b₁ : ZMod p) ≠ 0 := fun h => hpb₁ ((ZMod.natCast_eq_zero_iff b₁ p).mp h)
  have hb₂Z : (b₂ : ZMod p) ≠ 0 := fun h => hpb₂ ((ZMod.natCast_eq_zero_iff b₂ p).mp h)
  push_cast
  field_simp [hb₁Z, hb₂Z]

lemma toZMod_mul {p : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PMul p 0 q₁) (h₂ : PMul p 0 q₂) :
    toZMod p (q₁ * q₂) = toZMod p q₁ * toZMod p q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  simp only [zpow_zero, mul_one]
  rw [toZMod_eq_of_PMul hp hb₁ hpb₁ rfl, toZMod_eq_of_PMul hp hb₂ hpb₂ rfl]
  have hmul : (a₁ : ℚ) / (b₁ : ℚ) * ((a₂ : ℚ) / (b₂ : ℚ)) =
      ((a₁ * a₂ : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
    push_cast; ring
  have hpb12 : ¬ p ∣ b₁ * b₂ := fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂
  rw [toZMod_eq_of_PMul hp (mul_ne_zero hb₁ hb₂) hpb12 hmul]
  push_cast
  rw [mul_inv]
  ring

lemma toZMod_zero (p : ℕ) : toZMod p 0 = 0 := by simp [toZMod]

lemma toZMod_one (p : ℕ) : toZMod p 1 = 1 := by simp [toZMod]

lemma toZMod_sum {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PMul p 0 (f i)) :
    toZMod p (∑ i ∈ s, f i) = ∑ i ∈ s, toZMod p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toZMod_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
        toZMod_add hp (hf i (Finset.mem_insert_self i s))
          (PMul_sum hp s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma exists_int_of_forall_prime_PMul {q : ℚ} (h : ∀ p : ℕ, p.Prime → PMul p 0 q) :
    ∃ z : ℤ, q = (z : ℚ) := by
  by_cases hden : q.den = 1
  · refine ⟨q.num, ?_⟩
    rw [← Rat.num_div_den q, hden]
    simp
  · exfalso
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hden
    rcases h p hp with ⟨a, b, hb0, hpb, hq⟩
    rw [zpow_zero, mul_one] at hq
    have hmul : q.num * (b : ℤ) = a * (q.den : ℤ) := rat_mul_eq_of_div_eq hb0 hq
    have h1 : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hmul]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) a
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h1 with hnum | hb'
    · have hnum' : p ∣ q.num.natAbs := Int.natCast_dvd.mp hnum
      exact hp.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum' hpd)
    · exact hpb (Int.natCast_dvd_natCast.mp hb')

/-! ## Section 2: Formal power series `frob`, `expPS`, and Dieudonné–Dwork Lemma -/

lemma coeff_mul_range (F G : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (F * G) =
      ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i F * PowerSeries.coeff (m - i) G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j G)]

/-- Frobenius substitution `F(z) ↦ F(z^p)`. -/
noncomputable def frob (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if p ∣ m then PowerSeries.coeff (m / p) F else 0

lemma coeff_frob (p : ℕ) (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (frob p F) = if p ∣ m then PowerSeries.coeff (m / p) F else 0 := by
  simp [frob]

lemma frob_add (p : ℕ) (F G : PowerSeries ℚ) : frob p (F + G) = frob p F + frob p G := by
  ext m
  simp only [coeff_frob, map_add]
  split_ifs <;> simp

lemma frob_sub (p : ℕ) (F G : PowerSeries ℚ) : frob p (F - G) = frob p F - frob p G := by
  ext m
  simp only [coeff_frob, map_sub]
  split_ifs <;> simp

lemma frob_C (p : ℕ) (hp : 0 < p) (c : ℚ) : frob p (PowerSeries.C c) = PowerSeries.C c := by
  ext m
  cases m with
  | zero => simp [coeff_frob]
  | succ m =>
    simp only [coeff_frob, PowerSeries.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with h hdiv
    · rcases h with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
      rw [hk, Nat.mul_div_cancel_left k hp] at hdiv
      exact absurd hdiv hk0
    · rfl
    · rfl

lemma frob_mul (p : ℕ) (hp : 0 < p) (F G : PowerSeries ℚ) :
    frob p (F * G) = frob p F * frob p G := by
  ext m
  rw [coeff_frob, coeff_mul_range (frob p F) (frob p G)]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    rw [if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k hp, coeff_mul_range]
    symm
    have hsplit : ∑ i ∈ Finset.range (p * k + 1),
        PowerSeries.coeff i (frob p F) * PowerSeries.coeff (p * k - i) (frob p G) =
        ∑ i ∈ (Finset.range (p * k + 1)).filter (fun i => p ∣ i),
        PowerSeries.coeff i (frob p F) * PowerSeries.coeff (p * k - i) (frob p G) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : p ∣ i
      · rw [if_pos hi]
      · rw [if_neg hi, coeff_frob, if_neg hi, zero_mul]
    rw [hsplit]
    refine Finset.sum_nbij (fun i => i / p) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_range]
      rcases hi.2 with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hp]
      have : j ≤ k := by nlinarith
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
      rcases hi₁.2 with ⟨j₁, rfl⟩
      rcases hi₂.2 with ⟨j₂, rfl⟩
      dsimp only at heq
      rw [Nat.mul_div_cancel_left j₁ hp, Nat.mul_div_cancel_left j₂ hp] at heq
      rw [heq]
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by nlinarith, ⟨j, rfl⟩⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rcases hi.2 with ⟨j, rfl⟩
      have hsub : p * k - p * j = p * (k - j) := (Nat.mul_sub_left_distrib p k j).symm
      rw [coeff_frob, coeff_frob, if_pos ⟨j, rfl⟩, hsub, if_pos ⟨k - j, rfl⟩,
          Nat.mul_div_cancel_left j hp, Nat.mul_div_cancel_left (k - j) hp]
  · rw [if_neg hpm]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_frob, coeff_frob]
    by_cases hpi : p ∣ i
    · have hpmi : ¬ p ∣ m - i := by
        intro h
        have := dvd_add hpi h
        rw [Nat.add_sub_of_le him] at this
        exact hpm this
      rw [if_pos hpi, if_neg hpmi, mul_zero]
    · rw [if_neg hpi, zero_mul]

lemma frob_pow (p : ℕ) (hp : 0 < p) (F : PowerSeries ℚ) (n : ℕ) :
    frob p (F ^ n) = (frob p F) ^ n := by
  induction n with
  | zero => simpa using frob_C p hp 1
  | succ n ih => rw [pow_succ, pow_succ, frob_mul p hp, ih]

/-- Formal exponential `exp(Q)` for a power series `Q` with `coeff 0 Q = 0`. -/
noncomputable def expPS (Q : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (Q ^ k) / (k.factorial : ℚ)

lemma coeff_pow_eq_zero_of_lt {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0)
    {m k : ℕ} (hmk : m < k) : PowerSeries.coeff m (Q ^ k) = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_eq_zero
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hj : m - i = 0
    · rw [hj, hQ, mul_zero]
    · have hik : i < k := by omega
      rw [ih hik, zero_mul]

lemma coeff_expPS_eq_sum {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0)
    {m N : ℕ} (hN : m ≤ N) :
    PowerSeries.coeff m (expPS Q) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff m (Q ^ k) / (k.factorial : ℚ) := by
  simp only [expPS, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k hk hkm => ?_
  simp only [Finset.mem_range] at hk hkm
  rw [coeff_pow_eq_zero_of_lt hQ (by omega), zero_div]

lemma coeff_zero_expPS (Q : PowerSeries ℚ) : PowerSeries.coeff 0 (expPS Q) = 1 := by
  simp [expPS]

lemma coeff_natCast_mul_PS (n : ℕ) (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m ((n : PowerSeries ℚ) * F) = (n : ℚ) * PowerSeries.coeff m F := by
  have : (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) := by simp
  rw [this, PowerSeries.coeff_C_mul]

lemma expPS_add {Q₁ Q₂ : PowerSeries ℚ}
    (h₁ : PowerSeries.coeff 0 Q₁ = 0) (h₂ : PowerSeries.coeff 0 Q₂ = 0) :
    expPS (Q₁ + Q₂) = expPS Q₁ * expPS Q₂ := by
  ext m
  rw [coeff_mul_range]
  conv_lhs => simp only [expPS, PowerSeries.coeff_mk]
  have hLHS : ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m ((Q₁ + Q₂) ^ k) / (k.factorial : ℚ) =
      ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1),
        PowerSeries.coeff m (Q₁ ^ a * Q₂ ^ (k - a)) / ((a.factorial : ℚ) * ((k - a).factorial : ℚ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hch : (k.choose a : ℚ) * (a.factorial : ℚ) * ((k - a).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hak
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have ha0 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hka0 : ((k - a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
    rw [mul_comm (Q₁ ^ a * Q₂ ^ (k - a)) (k.choose a : PowerSeries ℚ), coeff_natCast_mul_PS]
    field_simp [hk0, ha0, hka0]
    rw [← hch]; ring
  rw [hLHS]
  have hRHS : ∑ i ∈ Finset.range (m + 1),
      PowerSeries.coeff i (expPS Q₁) * PowerSeries.coeff (m - i) (expPS Q₂) =
      ∑ i ∈ Finset.range (m + 1),
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (PowerSeries.coeff i (Q₁ ^ a) / (a.factorial : ℚ)) *
          (PowerSeries.coeff (m - i) (Q₂ ^ b) / (b.factorial : ℚ)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_expPS_eq_sum h₁ him, coeff_expPS_eq_sum h₂ (Nat.sub_le m i)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [hRHS, Finset.sum_comm]
  have hswap : ∀ a ∈ Finset.range (m + 1),
      ∑ i ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        (PowerSeries.coeff i (Q₁ ^ a) / (a.factorial : ℚ)) *
        (PowerSeries.coeff (m - i) (Q₂ ^ b) / (b.factorial : ℚ)) =
      ∑ b ∈ Finset.range (m + 1),
        PowerSeries.coeff m (Q₁ ^ a * Q₂ ^ b) / ((a.factorial : ℚ) * (b.factorial : ℚ)) := by
    intro a _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coeff_mul_range, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl hswap]
  have hzero : ∀ a b : ℕ, m < a + b → PowerSeries.coeff m (Q₁ ^ a * Q₂ ^ b) = 0 := by
    intro a b hab
    rw [coeff_mul_range]
    apply Finset.sum_eq_zero
    intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hia : i < a
    · rw [coeff_pow_eq_zero_of_lt h₁ hia, zero_mul]
    · have hjb : m - i < b := by omega
      rw [coeff_pow_eq_zero_of_lt h₂ hjb, mul_zero]
  symm
  calc ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
        PowerSeries.coeff m (Q₁ ^ a * Q₂ ^ b) / ((a.factorial : ℚ) * (b.factorial : ℚ))
      = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
        PowerSeries.coeff m (Q₁ ^ a * Q₂ ^ b) / ((a.factorial : ℚ) * (b.factorial : ℚ)) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun b hb hba => ?_).symm
        simp only [Finset.mem_range] at ha hb hba
        rw [hzero a b (by omega), zero_div]
    _ = ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1),
        PowerSeries.coeff m (Q₁ ^ a * Q₂ ^ (k - a)) / ((a.factorial : ℚ) * ((k - a).factorial : ℚ)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij (fun p => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · rintro ⟨a, b⟩ h
          simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨h1, rfl⟩
          congr 1; omega
        · rintro ⟨k, a⟩ h
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at h
          refine ⟨⟨a, k - a⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
        · rintro ⟨a, b⟩ _; dsimp only; rw [Nat.add_sub_cancel_left]

lemma expPS_nsmul {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0) (n : ℕ) :
    expPS ((n : PowerSeries ℚ) * Q) = (expPS Q) ^ n := by
  induction n with
  | zero =>
    ext m
    cases m with
    | zero => simp [expPS]
    | succ m =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, expPS, PowerSeries.coeff_mk,
                 PowerSeries.coeff_one]
      rw [if_neg (Nat.succ_ne_zero m)]
      apply Finset.sum_eq_zero
      intro k _
      cases k with
      | zero => simp [PowerSeries.coeff_one]
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  | succ n ih =>
    have hnQ : PowerSeries.coeff 0 ((n : PowerSeries ℚ) * Q) = 0 := by
      rw [coeff_natCast_mul_PS, hQ, mul_zero]
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, expPS_add hnQ hQ, ih]

lemma frob_expPS (p : ℕ) (hp : 0 < p) {Q : PowerSeries ℚ} (hQ : PowerSeries.coeff 0 Q = 0) :
    frob p (expPS Q) = expPS (frob p Q) := by
  ext m
  rw [coeff_frob]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    rw [if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k hp]
    rw [coeff_expPS_eq_sum hQ (le_mul_of_one_le_left (Nat.zero_le k) hp)]
    simp only [expPS, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← frob_pow p hp Q j, coeff_frob, if_pos ⟨k, rfl⟩, Nat.mul_div_cancel_left k hp]
  · rw [if_neg hpm]
    simp only [expPS, PowerSeries.coeff_mk]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [← frob_pow p hp Q j, coeff_frob, if_neg hpm, zero_div]

lemma lt_pow_succ_of_prime {p n : ℕ} (hp : p.Prime) : n < p ^ (n + 1) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
  have h3 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
  omega

/-- `v_p(k!) < k` for every prime `p` and `k ≥ 1`. -/
lemma padicValNat_factorial_lt {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p k.factorial < k := by
  have : Fact p.Prime := ⟨hp⟩
  have hinv : ∀ b : ℕ,
      (∑ i ∈ Finset.Ico 1 (b + 1), k / p ^ i) * (p - 1) +
        (if k < p ^ b then 1 else k / p ^ b) ≤ k := by
    intro b
    induction b with
    | zero =>
      simp only [pow_zero, Finset.Ico_self, Finset.sum_empty, zero_mul, zero_add, Nat.div_one]
      rw [if_neg (by omega)]
    | succ b ih =>
      rw [Finset.sum_Ico_succ_top (Nat.succ_pos b), add_mul]
      simp only [Nat.succ_eq_add_one, zero_add] at *
      by_cases hb1 : k < p ^ b
      · have hb2 : k < p ^ (b + 1) := lt_of_lt_of_le hb1 (Nat.pow_le_pow_right hp.pos (Nat.le_succ b))
        rw [if_pos hb1] at ih
        rw [if_pos hb2, Nat.div_eq_of_lt hb2, zero_mul, add_zero]
        exact ih
      · rw [if_neg hb1] at ih
        by_cases hb2 : k < p ^ (b + 1)
        · rw [if_pos hb2, Nat.div_eq_of_lt hb2, zero_mul, add_zero]
          have hge1 : 1 ≤ k / p ^ b := Nat.div_pos (not_lt.mp hb1) (pow_pos hp.pos b)
          omega
        · rw [if_neg hb2]
          have hdiv : k / p ^ (b + 1) * (p - 1) + k / p ^ (b + 1) ≤ k / p ^ b := by
            have hp1 : 1 ≤ p := hp.pos
            have hmul : k / p ^ (b + 1) * (p - 1) + k / p ^ (b + 1) = k / p ^ (b + 1) * p := by
              zify [hp1]; ring
            rw [hmul, pow_succ, ← Nat.div_div_eq_div_mul]
            exact Nat.div_mul_le_self (k / p ^ b) p
          omega
  have hlt_pow : k < p ^ (k + 1) := lt_pow_succ_of_prime hp
  have hlog : Nat.log p k < k + 1 := Nat.log_lt_of_lt_pow (by omega) hlt_pow
  have hfac := padicValNat_factorial (p := p) (n := k) (b := k + 1) hlog
  have hbound := hinv (k + 1)
  rw [if_pos hlt_pow] at hbound
  have hle_sum : ∑ i ∈ Finset.Ico 1 (k + 1), k / p ^ i ≤ ∑ i ∈ Finset.Ico 1 (k + 2), k / p ^ i :=
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (Nat.le_succ _))
  have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hmul_le : (∑ i ∈ Finset.Ico 1 (k + 1), k / p ^ i) * (p - 1) + 1 ≤ k := by
    nlinarith
  rw [hfac]
  nlinarith

lemma PMul_expPS_of_PMul_one {p : ℕ} (hp : p.Prime) {H : PowerSeries ℚ}
    (hH1 : ∀ m, PMul p 1 (PowerSeries.coeff m H)) :
    ∀ m, 1 ≤ m → PMul p 1 (PowerSeries.coeff m (expPS H)) := by
  have hpow : ∀ (k m : ℕ), PMul p (k : ℤ) (PowerSeries.coeff m (H ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs
      · exact PMul_one p hp
      · exact PMul_zero p 0 hp
    | succ k ih =>
      intro m
      rw [pow_succ, coeff_mul_range]
      refine PMul_sum hp _ _ fun i _ => ?_
      have h := PMul_mul hp (ih i) (hH1 (m - i))
      simpa [Nat.cast_succ] using h
  intro m hm
  simp only [expPS, PowerSeries.coeff_mk]
  refine PMul_sum hp _ _ fun k _ => ?_
  cases k with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), zero_div]
    exact PMul_zero p 1 hp
  | succ k =>
    have hlt := padicValNat_factorial_lt hp (Nat.succ_pos k)
    have h1 : PMul p (((k + 1 : ℕ) : ℤ) - (padicValNat p (k + 1).factorial : ℤ))
        (PowerSeries.coeff m (H ^ (k + 1)) / ((k + 1).factorial : ℚ)) :=
      PMul_div_of_padicValNat hp (Nat.factorial_ne_zero (k + 1)) (hpow (k + 1) m)
    exact PMul_mono hp (by simp only [Nat.succ_eq_add_one] at hlt; omega) h1

/-- Polynomial truncation of a power series at `< m`. -/
noncomputable def truncPS (S : PowerSeries ℚ) (m : ℕ) : PowerSeries ℚ :=
  ∑ j ∈ Finset.range m, PowerSeries.C (PowerSeries.coeff j S) * PowerSeries.X ^ j

lemma coeff_truncPS (S : PowerSeries ℚ) (m k : ℕ) :
    PowerSeries.coeff k (truncPS S m) = if k < m then PowerSeries.coeff k S else 0 := by
  simp only [truncPS, map_sum, PowerSeries.coeff_C_mul_X_pow]
  by_cases hkm : k < m
  · rw [if_pos hkm, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact absurd (Finset.mem_range.mpr hkm) hk
  · rw [if_neg hkm]
    apply Finset.sum_eq_zero
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    rw [if_neg (by omega)]

lemma coeff_pow_eq_of_coeff_eq_le {F G : PowerSeries ℚ} {m : ℕ}
    (h : ∀ k ≤ m, PowerSeries.coeff k F = PowerSeries.coeff k G) (n : ℕ) :
    ∀ k ≤ m, PowerSeries.coeff k (F ^ n) = PowerSeries.coeff k (G ^ n) := by
  induction n with
  | zero => intro k _; simp
  | succ n ih =>
    intro k hk
    rw [pow_succ, pow_succ, coeff_mul_range, coeff_mul_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ih i (le_trans hik hk), h (k - i) (le_trans (Nat.sub_le k i) hk)]

/-- Dieudonné–Dwork Lemma (1-variable): if `S(0) = 1`, `R ∈ 1 + p z ℤ_{(p)}[[z]]`,
    and `S(z^p) = S(z)^p * R(z)`, then `S ∈ ℤ_{(p)}[[z]]`. -/
lemma dwork_lemma {p : ℕ} (hp : p.Prime) {S R : PowerSeries ℚ}
    (hS0 : PowerSeries.coeff 0 S = 1)
    (hR0 : PowerSeries.coeff 0 R = 1)
    (hR1 : ∀ m, 1 ≤ m → PMul p 1 (PowerSeries.coeff m R))
    (hEq : frob p S = S ^ p * R) :
    ∀ m : ℕ, PMul p 0 (PowerSeries.coeff m S) := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [hS0]; exact PMul_one p hp
    | succ m' =>
      set m := m' + 1
      have hm1 : 1 ≤ m := Nat.succ_pos m'
      set T := truncPS S m
      have hT_int : ∀ k, PMul p 0 (PowerSeries.coeff k T) := by
        intro k
        rw [coeff_truncPS]
        split_ifs with hk
        · exact ih k hk
        · exact PMul_zero p 0 hp
      have hT_pow_int : ∀ n k, PMul p 0 (PowerSeries.coeff k (T ^ n)) := by
        intro n
        induction n with
        | zero =>
          intro k; rw [pow_zero, PowerSeries.coeff_one]
          split_ifs
          · exact PMul_one p hp
          · exact PMul_zero p 0 hp
        | succ n ihn =>
          intro k
          rw [pow_succ, coeff_mul_range]
          refine PMul_sum hp _ _ fun i _ => ?_
          simpa using PMul_mul hp (ihn i) (hT_int (k - i))
      set U := T + PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m
      have hSU : ∀ k ≤ m, PowerSeries.coeff k S = PowerSeries.coeff k U := by
        intro k hk
        simp only [U, map_add, PowerSeries.coeff_C_mul_X_pow]
        rw [coeff_truncPS]
        by_cases hkm : k < m
        · rw [if_pos hkm, if_neg (by omega), add_zero]
        · have hkeq : k = m := by omega
          rw [if_neg hkm, if_pos hkeq, zero_add, hkeq]
      have hST_lt : ∀ k < m, PowerSeries.coeff k S = PowerSeries.coeff k T := by
        intro k hk; rw [coeff_truncPS, if_pos hk]
      have hSp_eq : PowerSeries.coeff m (S ^ p) =
          PowerSeries.coeff m (T ^ p) + (p : ℚ) * PowerSeries.coeff m S := by
        rw [coeff_pow_eq_of_coeff_eq_le hSU p m le_rfl]
        simp only [U]
        rw [add_pow, map_sum]
        have hsurv : ∑ k ∈ Finset.range (p + 1),
            PowerSeries.coeff m (T ^ k * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ (p - k) *
              (p.choose k : PowerSeries ℚ)) =
            PowerSeries.coeff m (T ^ p * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ 0 *
              (p.choose p : PowerSeries ℚ)) +
            PowerSeries.coeff m (T ^ (p - 1) * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ 1 *
              (p.choose (p - 1) : PowerSeries ℚ)) := by
          have hp_mem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
          have hp1_mem : p - 1 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by have := hp.two_le; omega)
          have hne : p ≠ p - 1 := by have := hp.two_le; omega
          rw [← Finset.add_sum_erase _ _ hp_mem]
          have hp1_mem' : p - 1 ∈ (Finset.range (p + 1)).erase p := Finset.mem_erase.mpr ⟨hne.symm, hp1_mem⟩
          rw [← Finset.add_sum_erase _ _ hp1_mem', ← add_assoc]
          have hzero : ∑ k ∈ ((Finset.range (p + 1)).erase p).erase (p - 1),
              PowerSeries.coeff m (T ^ k * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ (p - k) *
                (p.choose k : PowerSeries ℚ)) = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            simp only [Finset.mem_erase, Finset.mem_range] at hk
            have hpk : 2 ≤ p - k := by omega
            have hpow : (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ (p - k) =
                PowerSeries.C ((PowerSeries.coeff m S) ^ (p - k)) * PowerSeries.X ^ (m * (p - k)) := by
              rw [mul_pow, ← map_pow, ← pow_mul]
            have hre : T ^ k * (PowerSeries.C ((PowerSeries.coeff m S) ^ (p - k)) * PowerSeries.X ^ (m * (p - k))) *
                (p.choose k : PowerSeries ℚ) =
                PowerSeries.C ((PowerSeries.coeff m S) ^ (p - k)) *
                  (PowerSeries.X ^ (m * (p - k)) * (T ^ k * (p.choose k : PowerSeries ℚ))) := by ring
            rw [hpow, hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
            have hlt : m < m * (p - k) := by nlinarith
            rw [if_neg (not_le.mpr hlt), mul_zero]
          rw [hzero, add_zero]
          have hp0 : p - p = 0 := Nat.sub_self p
          have hp1 : p - (p - 1) = 1 := by have := hp.two_le; omega
          rw [hp0, hp1]
        rw [hsurv]
        congr 1
        · simp
        · have hch : p.choose (p - 1) = p := by
            have := hp.two_le
            rw [← Nat.choose_symm (by omega : p - 1 ≤ p), Nat.sub_sub_self (by omega : 1 ≤ p),
                Nat.choose_one_right]
          have hre : T ^ (p - 1) * (PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m) ^ 1 *
              (p.choose (p - 1) : PowerSeries ℚ) =
              PowerSeries.C (PowerSeries.coeff m S) *
                (PowerSeries.X ^ m * ((p : PowerSeries ℚ) * T ^ (p - 1))) := by
            rw [pow_one, hch]; ring
          rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
              Nat.sub_self, coeff_natCast_mul_PS]
          have hT0 : PowerSeries.coeff 0 (T ^ (p - 1)) = 1 := by
            have : PowerSeries.coeff 0 T = 1 := by rw [coeff_truncPS, if_pos (by omega : 0 < m), hS0]
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
                ← PowerSeries.coeff_zero_eq_constantCoeff, this, one_pow]
          rw [hT0]; ring
      have hTp_mod : PMul p 1 (PowerSeries.coeff m (T ^ p) - PowerSeries.coeff m (frob p S)) := by
        have hfrob_int : PMul p 0 (PowerSeries.coeff m (frob p S)) := by
          rw [coeff_frob]
          split_ifs with hpm
          · exact ih (m / p) (Nat.div_lt_self hm1 hp.one_lt)
          · exact PMul_zero p 0 hp
        rw [PMul_one_iff_toZMod_eq_zero hp (PMul_sub hp (hT_pow_int p m) hfrob_int)]
        let Tmod : Polynomial (ZMod p) :=
          ∑ j ∈ Finset.range m, Polynomial.C (toZMod p (PowerSeries.coeff j S)) * Polynomial.X ^ j
        have hTmod_coeff : ∀ k, Tmod.coeff k = toZMod p (PowerSeries.coeff k T) := by
          intro k
          simp only [Tmod, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
          rw [coeff_truncPS]
          by_cases hkm : k < m
          · rw [if_pos hkm, Finset.sum_eq_single k]
            · simp
            · intro j _ hjk; simp [hjk.symm]
            · intro hk; exact absurd (Finset.mem_range.mpr hkm) hk
          · rw [if_neg hkm, toZMod_zero]
            apply Finset.sum_eq_zero
            intro j hj
            have hjm : j < m := Finset.mem_range.mp hj
            rw [if_neg (by omega)]
        have hTmod_pow : ∀ n k, (Tmod ^ n).coeff k = toZMod p (PowerSeries.coeff k (T ^ n)) := by
          intro n
          induction n with
          | zero =>
            intro k; rw [pow_zero, pow_zero, Polynomial.coeff_one, PowerSeries.coeff_one]
            split_ifs <;> simp [toZMod_one, toZMod_zero]
          | succ n ihn =>
            intro k
            rw [pow_succ, pow_succ, Polynomial.coeff_mul, coeff_mul_range,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j => (Tmod ^ n).coeff i * Tmod.coeff j),
                toZMod_sum hp]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [toZMod_mul hp (hT_pow_int n i) (hT_int (k - i)), ihn i, hTmod_coeff (k - i)]
            · intro i _; simpa using PMul_mul hp (hT_pow_int n i) (hT_int (k - i))
        have hTmod_p : (Tmod ^ p).coeff m = toZMod p (PowerSeries.coeff m (frob p S)) := by
          have hfp : Tmod ^ p =
              ∑ j ∈ Finset.range m,
                Polynomial.C (toZMod p (PowerSeries.coeff j S)) * Polynomial.X ^ (p * j) := by
            simp only [Tmod]
            have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod p)),
                (∑ j ∈ s, f j) ^ p = ∑ j ∈ s, (f j) ^ p := by
              intro s f
              induction s using Finset.induction_on with
              | empty => simp [hp.ne_zero]
              | @insert j s hj ih =>
                rw [Finset.sum_insert hj, Finset.sum_insert hj, add_pow_char, ih]
            rw [hsum_pow]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm j p]
          rw [hfp, Polynomial.finsetSum_coeff, coeff_frob]
          simp only [Polynomial.coeff_C_mul_X_pow]
          by_cases hpm : p ∣ m
          · rw [if_pos hpm]
            have hdiv_lt : m / p < m := Nat.div_lt_self hm1 hp.one_lt
            rw [Finset.sum_eq_single (m / p)]
            · rw [if_pos (Nat.mul_div_cancel' hpm).symm]
            · intro j _ hjne
              rw [if_neg]
              intro heq
              apply hjne
              have : m / p = j := by rw [heq, Nat.mul_div_cancel_left j hp.pos]
              exact this.symm
            · intro hmem; exact absurd (Finset.mem_range.mpr hdiv_lt) hmem
          · rw [if_neg hpm, toZMod_zero]
            apply Finset.sum_eq_zero
            intro j _
            rw [if_neg]
            intro heq
            exact hpm ⟨j, heq⟩
        rw [sub_eq_add_neg, toZMod_add hp (hT_pow_int p m) (PMul_neg hfrob_int)]
        have hneg : toZMod p (-PowerSeries.coeff m (frob p S)) = -toZMod p (PowerSeries.coeff m (frob p S)) := by
          have := toZMod_add hp hfrob_int (PMul_neg hfrob_int)
          rw [add_neg_cancel, toZMod_zero] at this
          exact eq_neg_of_add_eq_zero_right this.symm
        rw [hneg, ← hTmod_pow p m, hTmod_p, add_neg_cancel]
      have hEq_m : PowerSeries.coeff m (frob p S) - PowerSeries.coeff m (S ^ p) =
          ∑ k ∈ Finset.range m, PowerSeries.coeff k (S ^ p) * PowerSeries.coeff (m - k) R := by
        have h1 := congrArg (PowerSeries.coeff m) hEq
        rw [coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hR0, mul_one] at h1
        linarith
      have htail : PMul p 1 (PowerSeries.coeff m (frob p S) - PowerSeries.coeff m (S ^ p)) := by
        rw [hEq_m]
        refine PMul_sum hp _ _ fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hSp_k : PowerSeries.coeff k (S ^ p) = PowerSeries.coeff k (T ^ p) :=
          coeff_pow_eq_of_coeff_eq_le (fun j hj => hST_lt j (lt_of_le_of_lt hj hkm)) p k le_rfl
        rw [hSp_k]
        simpa using PMul_mul hp (hT_pow_int p k) (hR1 (m - k) (by omega))
      have hcomb : (p : ℚ) * PowerSeries.coeff m S =
          -(PowerSeries.coeff m (frob p S) - PowerSeries.coeff m (S ^ p)) -
          (PowerSeries.coeff m (T ^ p) - PowerSeries.coeff m (frob p S)) := by
        rw [hSp_eq]; ring
      have hpm : PMul p 1 ((p : ℚ) * PowerSeries.coeff m S) := by
        rw [hcomb]
        exact PMul_sub hp (PMul_neg htail) hTp_mod
      exact (PMul_mul_p_iff (e := 0) hp).mp (by simpa using hpm)

lemma invOfUnit_PMul {p : ℕ} (hp : p.Prime) {F : PowerSeries ℚ}
    (hF0 : PowerSeries.coeff 0 F = 1)
    (hF_int : ∀ m, PMul p 0 (PowerSeries.coeff m F)) :
    ∀ m, PMul p 0 (PowerSeries.coeff m (PowerSeries.invOfUnit F 1)) := by
  have hmul : F * PowerSeries.invOfUnit F 1 = 1 := by
    have hunit : PowerSeries.constantCoeff F = (1 : ℚˣ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hF0]; rfl
    exact PowerSeries.mul_invOfUnit F 1 hunit
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hmul
      rw [coeff_mul_range] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
                 hF0, one_mul, PowerSeries.coeff_one] at h0
      rw [h0]; exact PMul_one p hp
    | succ m' =>
      set m := m' + 1
      have hm := congrArg (PowerSeries.coeff m) hmul
      rw [coeff_mul_range, Finset.sum_range_succ', Nat.sub_zero, hF0, one_mul, PowerSeries.coeff_one,
          if_neg (Nat.succ_ne_zero m')] at hm
      have hsolve : PowerSeries.coeff m (PowerSeries.invOfUnit F 1) =
          -(∑ k ∈ Finset.range m,
            PowerSeries.coeff (k + 1) F * PowerSeries.coeff (m - (k + 1)) (PowerSeries.invOfUnit F 1)) := by
        linarith
      rw [hsolve]
      apply PMul_neg
      refine PMul_sum hp _ _ fun k hk => ?_
      have hkm : k < m := Finset.mem_range.mp hk
      simpa using PMul_mul hp (hF_int (k + 1)) (ih (m - (k + 1)) (by omega))

lemma PMul_mul_PS {p : ℕ} {e₁ e₂ : ℤ} (hp : p.Prime) {F G : PowerSeries ℚ}
    (hF : ∀ m, PMul p e₁ (PowerSeries.coeff m F))
    (hG : ∀ m, PMul p e₂ (PowerSeries.coeff m G)) :
    ∀ m, PMul p (e₁ + e₂) (PowerSeries.coeff m (F * G)) := by
  intro m
  rw [coeff_mul_range]
  exact PMul_sum hp _ _ fun i _ => PMul_mul hp (hF i) (hG (m - i))

/-- Reduction of `Integral n b` to the `p`-adic congruence on `A n * frob p (B n) - p * frob p (A n) * B n`. -/
lemma integral_of_wronskian {n b : ℕ} (hb : b ≠ 0)
    (hA0 : PowerSeries.coeff 0 (OMA.S_oeis_a131657.A n) = 1)
    (hB0 : PowerSeries.coeff 0 (OMA.S_oeis_a131657.B n) = 0)
    (hA_int : ∀ p, p.Prime → ∀ m, PMul p 0 (PowerSeries.coeff m (OMA.S_oeis_a131657.A n)))
    (hW : ∀ p, p.Prime → ∀ m,
      PMul p (1 + (padicValNat p b : ℤ))
        (PowerSeries.coeff m
          (OMA.S_oeis_a131657.A n * frob p (OMA.S_oeis_a131657.B n) -
           PowerSeries.C (p : ℚ) * frob p (OMA.S_oeis_a131657.A n) * OMA.S_oeis_a131657.B n))) :
    OMA.S_oeis_a131657.Integral n b := by
  intro m
  apply exists_int_of_forall_prime_PMul
  intro p hp
  set F := OMA.S_oeis_a131657.A n
  set G := OMA.S_oeis_a131657.B n
  set Q := OMA.S_oeis_a131657.q n b
  have hQ0 : PowerSeries.coeff 0 Q = 0 := by
    simp only [Q, OMA.S_oeis_a131657.q, PowerSeries.coeff_C_mul]
    rw [coeff_mul_range, Finset.sum_range_one, Nat.sub_zero]
    change (b : ℚ)⁻¹ * (PowerSeries.coeff 0 G * PowerSeries.coeff 0 (PowerSeries.invOfUnit F 1)) = 0
    rw [hB0, zero_mul, mul_zero]
  have hInvF : F * PowerSeries.invOfUnit F 1 = 1 := by
    have hunit : PowerSeries.constantCoeff F = (1 : ℚˣ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA0]; rfl
    exact PowerSeries.mul_invOfUnit F 1 hunit
  have hInvF_frob : frob p F * frob p (PowerSeries.invOfUnit F 1) = 1 := by
    rw [← frob_mul p hp.pos, hInvF, ← map_one PowerSeries.C, frob_C p hp.pos, map_one]
  set H := frob p Q - PowerSeries.C (p : ℚ) * Q
  have hH0 : PowerSeries.coeff 0 H = 0 := by
    simp only [H, map_sub, coeff_frob, PowerSeries.coeff_C_mul, hQ0, dvd_zero, if_pos,
               Nat.zero_div, mul_zero, sub_self]
  have hH_eq : H = PowerSeries.C ((b : ℚ)⁻¹) *
      (PowerSeries.invOfUnit F 1 * frob p (PowerSeries.invOfUnit F 1) *
        (F * frob p G - PowerSeries.C (p : ℚ) * frob p F * G)) := by
    have hQdef : Q = PowerSeries.C ((b : ℚ)⁻¹) * (G * PowerSeries.invOfUnit F 1) := rfl
    have hfQ : frob p Q = PowerSeries.C ((b : ℚ)⁻¹) * (frob p G * frob p (PowerSeries.invOfUnit F 1)) := by
      rw [hQdef, frob_mul p hp.pos, frob_C p hp.pos, frob_mul p hp.pos]
    rw [show H = frob p Q - PowerSeries.C (p : ℚ) * Q from rfl, hfQ, hQdef]
    calc PowerSeries.C ((b : ℚ)⁻¹) * (frob p G * frob p (PowerSeries.invOfUnit F 1)) -
          PowerSeries.C (p : ℚ) * (PowerSeries.C ((b : ℚ)⁻¹) * (G * PowerSeries.invOfUnit F 1))
        = PowerSeries.C ((b : ℚ)⁻¹) *
            ((F * PowerSeries.invOfUnit F 1) * (frob p G * frob p (PowerSeries.invOfUnit F 1)) -
             PowerSeries.C (p : ℚ) * ((frob p F * frob p (PowerSeries.invOfUnit F 1)) * (G * PowerSeries.invOfUnit F 1))) := by
          rw [hInvF, hInvF_frob, one_mul, one_mul]; ring
      _ = PowerSeries.C ((b : ℚ)⁻¹) *
            (PowerSeries.invOfUnit F 1 * frob p (PowerSeries.invOfUnit F 1) *
              (F * frob p G - PowerSeries.C (p : ℚ) * frob p F * G)) := by ring
  have hInv_int : ∀ k, PMul p 0 (PowerSeries.coeff k (PowerSeries.invOfUnit F 1)) :=
    invOfUnit_PMul hp hA0 (hA_int p hp)
  have hfInv_int : ∀ k, PMul p 0 (PowerSeries.coeff k (frob p (PowerSeries.invOfUnit F 1))) := by
    intro k; rw [coeff_frob]; split_ifs
    · exact hInv_int (k / p)
    · exact PMul_zero p 0 hp
  have hH1 : ∀ k, PMul p 1 (PowerSeries.coeff k H) := by
    intro k
    rw [hH_eq, PowerSeries.coeff_C_mul]
    have h1 := PMul_mul_PS hp (PMul_mul_PS hp hInv_int hfInv_int) (hW p hp) k
    have h2 := PMul_mul hp (PMul_inv_of_padicValNat hp hb) h1
    refine PMul_mono hp ?_ h2
    omega
  have hS_eq : frob p (expPS Q) = (expPS Q) ^ p * expPS H := by
    rw [frob_expPS p hp.pos hQ0, ← expPS_nsmul hQ0 p,
        ← expPS_add (by rw [coeff_natCast_mul_PS, hQ0, mul_zero]) hH0]
    congr 1
    have hCp : (p : PowerSeries ℚ) = PowerSeries.C (p : ℚ) := by simp
    rw [hCp]; simp [H]
  have hS_int := dwork_lemma hp (coeff_zero_expPS Q) (coeff_zero_expPS H)
    (PMul_expPS_of_PMul_one hp hH1) hS_eq m
  simpa [expPS, OMA.S_oeis_a131657.expCoeff, Q] using hS_int

/-! ## Section 3: Basic properties of `a m = (7m)! / (m!)^7` -/

/-- `a m = (7m)! / (m!)^7` as a natural number. -/
def a (m : ℕ) : ℕ := (7 * m).factorial / (m.factorial ^ 7)

lemma fact_pow_seven_dvd (m : ℕ) : m.factorial ^ 7 ∣ (7 * m).factorial := by
  have h : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hch : (k * m).factorial * m.factorial ∣ ((k + 1) * m).factorial := by
        have := Nat.factorial_mul_factorial_dvd_factorial (show k * m ≤ (k + 1) * m by nlinarith)
        have hsub : (k + 1) * m - k * m = m := by rw [add_mul, one_mul]; omega
        rwa [hsub] at this
      rw [pow_succ]
      exact dvd_trans (mul_dvd_mul_right ih m.factorial) hch
  exact h 7

lemma a_mul_fact (m : ℕ) : a m * m.factorial ^ 7 = (7 * m).factorial :=
  Nat.div_mul_cancel (fact_pow_seven_dvd m)

lemma a_pos (m : ℕ) : 0 < a m := by
  have h := a_mul_fact m
  have h1 : 0 < (7 * m).factorial := Nat.factorial_pos _
  rcases Nat.eq_zero_or_pos (a m) with h0 | hpos
  · rw [h0, zero_mul] at h; omega
  · exact hpos

lemma a_ne_zero (m : ℕ) : a m ≠ 0 := (a_pos m).ne'

lemma a_zero : a 0 = 1 := by simp [a]

lemma a_cast (m : ℕ) :
    (a m : ℚ) = ((7 * m).factorial : ℚ) / ((m.factorial : ℚ) ^ 7) := by
  have h : (a m : ℚ) * ((m.factorial : ℚ) ^ 7) = ((7 * m).factorial : ℚ) := by
    exact_mod_cast a_mul_fact m
  have hne : (m.factorial : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  exact eq_div_of_mul_eq hne h

/-- Legendre's formula for `a m`: `v_p(a m) = ∑_{e ∈ Ico 1 b} (⌊7m/p^e⌋ - 7⌊m/p^e⌋)`. -/
lemma padicValNat_a_eq_sum {p m b : ℕ} (hp : p.Prime) (hb : 7 * m < p ^ b) (hb1 : 1 ≤ b) :
    padicValNat p (a m) = ∑ e ∈ Finset.Ico 1 b, (7 * m / p ^ e - 7 * (m / p ^ e)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : padicValNat p (a m) + 7 * padicValNat p m.factorial = padicValNat p (7 * m).factorial := by
    have h := congrArg (padicValNat p) (a_mul_fact m)
    rw [padicValNat.mul (a_ne_zero m) (pow_ne_zero 7 (Nat.factorial_ne_zero m)),
        padicValNat.pow (a := m.factorial) 7] at h
    exact h
  have hlog7 : Nat.log p (7 * m) < b := by
    by_cases hm : m = 0
    · subst hm; simp; omega
    · exact Nat.log_lt_of_lt_pow (by omega) hb
  have hlog1 : Nat.log p m < b := by
    by_cases hm : m = 0
    · subst hm; simp; omega
    · exact Nat.log_lt_of_lt_pow hm (by omega)
  have hfac7 := padicValNat_factorial (p := p) (n := 7 * m) (b := b) hlog7
  have hfac1 := padicValNat_factorial (p := p) (n := m) (b := b) hlog1
  have hle : ∀ e ∈ Finset.Ico 1 b, 7 * (m / p ^ e) ≤ 7 * m / p ^ e := by
    intro e _
    exact (Nat.le_div_iff_mul_le (pow_pos hp.pos e)).mpr (by
      calc 7 * (m / p ^ e) * p ^ e = 7 * (m / p ^ e * p ^ e) := by ring
        _ ≤ 7 * m := Nat.mul_le_mul_left 7 (Nat.div_mul_le_self m (p ^ e)))
  have hsum : ∑ e ∈ Finset.Ico 1 b, (7 * m / p ^ e - 7 * (m / p ^ e)) +
      7 * ∑ e ∈ Finset.Ico 1 b, (m / p ^ e) =
      ∑ e ∈ Finset.Ico 1 b, (7 * m / p ^ e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => Nat.sub_add_cancel (hle e he)
  omega

/-- `v_p(a (p * m)) = v_p(a m)`. -/
lemma padicValNat_a_mul_p {p m : ℕ} (hp : p.Prime) :
    padicValNat p (a (p * m)) = padicValNat p (a m) := by
  set b := 7 * m + 1
  have hb : 7 * m < p ^ b := lt_pow_succ_of_prime hp
  have hb' : 7 * (p * m) < p ^ (b + 1) := by
    rw [pow_succ]
    calc 7 * (p * m) = 7 * m * p := by ring
      _ < p ^ b * p := Nat.mul_lt_mul_of_pos_right hb hp.pos
  rw [padicValNat_a_eq_sum hp hb' (by omega), padicValNat_a_eq_sum hp hb (by omega)]
  have hshift : Finset.Ico 1 (b + 1) = insert 1 ((Finset.Ico 1 b).image (· + 1)) := by
    ext e
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      by_cases he : e = 1
      · left; exact he
      · right; refine ⟨e - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨x, ⟨hx1, hx2⟩, rfl⟩)
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
  rw [hshift, Finset.sum_insert (by simp), Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega)]
  have h0 : 7 * (p * m) / p ^ 1 - 7 * (p * m / p ^ 1) = 0 := by
    rw [pow_one, mul_left_comm, Nat.mul_div_cancel_left (7 * m) hp.pos,
        Nat.mul_div_cancel_left m hp.pos, Nat.sub_self]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pow_succ', mul_left_comm 7 p m, Nat.mul_div_mul_left (7 * m) (p ^ e) hp.pos,
      Nat.mul_div_mul_left m (p ^ e) hp.pos]

lemma padicValNat_a_mul_pow {p m s : ℕ} (hp : p.Prime) :
    padicValNat p (a (m * p ^ s)) = padicValNat p (a m) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (m * p ^ s) p, padicValNat_a_mul_p hp, ih]

/-- `7! = 5040 ∣ a m` for all `m ≥ 1` (Krattenthaler–Rivoal Lemma 4). -/
lemma factorial_seven_dvd_a {m : ℕ} (hm : 1 ≤ m) : 5040 ∣ a m := by
  have h : ∀ N : ℕ, N.factorial * m.factorial ^ N ∣ (N * m).factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : (N * m).factorial * (m - 1).factorial ∣ (N * m + (m - 1)).factorial := by
        have := Nat.factorial_mul_factorial_dvd_factorial (show N * m ≤ N * m + (m - 1) by omega)
        have hsub : N * m + (m - 1) - N * m = m - 1 := by omega
        rwa [hsub] at this
      have h2 : (N + 1) * m * ((N * m).factorial * (m - 1).factorial) ∣
          (N + 1) * m * (N * m + (m - 1)).factorial :=
        mul_dvd_mul_left ((N + 1) * m) h1
      have hLHS : (N + 1) * m * ((N * m).factorial * (m - 1).factorial) =
          (N + 1) * (N * m).factorial * m.factorial := by
        have hmfac : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
        calc (N + 1) * m * ((N * m).factorial * (m - 1).factorial)
            = (N + 1) * (N * m).factorial * (m * (m - 1).factorial) := by ring
          _ = (N + 1) * (N * m).factorial * m.factorial := by rw [hmfac]
      have hRHS : (N + 1) * m * (N * m + (m - 1)).factorial = ((N + 1) * m).factorial := by
        have heq : N * m + (m - 1) + 1 = (N + 1) * m := by
          rw [add_mul, one_mul]; omega
        rw [← heq, Nat.factorial_succ]
      rw [hLHS, hRHS] at h2
      have h3 : (N + 1).factorial * m.factorial ^ (N + 1) ∣ (N + 1) * (N * m).factorial * m.factorial := by
        rw [Nat.factorial_succ, pow_succ]
        have := mul_dvd_mul_left (N + 1) (mul_dvd_mul_right ih m.factorial)
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      exact dvd_trans h3 h2
  have h7 := h 7
  have h5040 : (7 : ℕ).factorial = 5040 := by decide
  rw [h5040, ← a_mul_fact m] at h7
  exact (mul_dvd_mul_iff_right (pow_ne_zero 7 (Nat.factorial_ne_zero m))).mp h7

lemma padicValNat_a_two_ge {m : ℕ} (hm : 1 ≤ m) : 4 ≤ padicValNat 2 (a m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le (a_ne_zero m)).mp (dvd_trans (by decide : 2 ^ 4 ∣ 5040) (factorial_seven_dvd_a hm))

lemma padicValNat_a_three_ge {m : ℕ} (hm : 1 ≤ m) : 2 ≤ padicValNat 3 (a m) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (padicValNat_dvd_iff_le (a_ne_zero m)).mp (dvd_trans (by decide : 3 ^ 2 ∣ 5040) (factorial_seven_dvd_a hm))

/-! ## Section 4: `pFreeProd` and Dwork's congruence conditions for `a m` -/

/-- Product of all integers in `{1, ..., n}` not divisible by `p`. -/
def pFreeProd (p n : ℕ) : ℕ :=
  ∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ∣ k), k

lemma pFreeProd_not_dvd {p n : ℕ} (hp : p.Prime) : ¬ p ∣ pFreeProd p n := by
  unfold pFreeProd
  intro hdvd
  have h1 : ∃ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ∣ k), p ∣ k :=
    hp.prime.dvd_finsetProd_iff _ |>.mp hdvd
  rcases h1 with ⟨k, hk, hpk⟩
  exact (Finset.mem_filter.mp hk).2 hpk

lemma pFreeProd_pos (p n : ℕ) : 0 < pFreeProd p n := by
  unfold pFreeProd
  apply Finset.prod_pos
  intro k hk
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1

lemma pFreeProd_ne_zero (p n : ℕ) : pFreeProd p n ≠ 0 := (pFreeProd_pos p n).ne'

lemma factorial_mul_p {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p * n).factorial = p ^ n * n.factorial * pFreeProd p (p * n) := by
  induction n with
  | zero => simp [pFreeProd]
  | succ n ih =>
    have hsplit : (p * (n + 1)).factorial =
        (p * n).factorial * ∏ k ∈ Finset.Icc (p * n + 1) (p * (n + 1)), k := by
      have h : ∀ m : ℕ, (p * n + m).factorial =
          (p * n).factorial * ∏ k ∈ Finset.Icc (p * n + 1) (p * n + m), k := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h1 : p * n + (m + 1) = (p * n + m) + 1 := by omega
          rw [h1, Nat.factorial_succ, ihm]
          have hIcc : Finset.Icc (p * n + 1) (p * n + m + 1) =
              insert (p * n + m + 1) (Finset.Icc (p * n + 1) (p * n + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
          ring
      simpa [mul_add] using h p
    have hmul_p : p * (n + 1) = p * n + p := by ring
    have hlast : Finset.Icc (p * n + 1) (p * (n + 1)) =
        insert (p * (n + 1)) (Finset.Icc (p * n + 1) (p * n + (p - 1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hp.pos; omega
    have hnotmem : p * (n + 1) ∉ Finset.Icc (p * n + 1) (p * n + (p - 1)) := by
      simp only [Finset.mem_Icc]; have := hp.pos; omega
    have hprod_pfree : pFreeProd p (p * (n + 1)) =
        pFreeProd p (p * n) * ∏ k ∈ Finset.Icc (p * n + 1) (p * n + (p - 1)), k := by
      unfold pFreeProd
      have hunion : (Finset.Icc 1 (p * (n + 1))).filter (fun k => ¬ p ∣ k) =
          (Finset.Icc 1 (p * n)).filter (fun k => ¬ p ∣ k) ∪
          Finset.Icc (p * n + 1) (p * n + (p - 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        constructor
        · intro ⟨⟨h1, h2⟩, hpx⟩
          by_cases hx : x ≤ p * n
          · left; exact ⟨⟨h1, hx⟩, hpx⟩
          · right
            have hne : x ≠ p * (n + 1) := by intro heq; exact hpx ⟨n + 1, heq⟩
            have := hp.pos; omega
        · rintro (⟨⟨h1, h2⟩, hpx⟩ | ⟨h1, h2⟩)
          · exact ⟨⟨h1, by omega⟩, hpx⟩
          · refine ⟨⟨by omega, by have := hp.pos; omega⟩, ?_⟩
            intro ⟨q, hq⟩
            have hq1 : n < q := by
              by_contra hle; push Not at hle
              have : p * q ≤ p * n := Nat.mul_le_mul_left p hle
              omega
            have hq2 : q < n + 1 := by
              by_contra hge; push Not at hge
              have : p * (n + 1) ≤ p * q := Nat.mul_le_mul_left p hge
              have := hp.pos; omega
            omega
      have hdisj : Disjoint ((Finset.Icc 1 (p * n)).filter (fun k => ¬ p ∣ k))
          (Finset.Icc (p * n + 1) (p * n + (p - 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
        have := (Finset.mem_Icc.mp hx2).1
        omega
      rw [hunion, Finset.prod_union hdisj]
    rw [hsplit, hlast, Finset.prod_insert hnotmem, ih, hprod_pfree, pow_succ, Nat.factorial_succ]
    ring

/-- Ratio `a(p*k) / a(k)` in terms of `pFreeProd`. -/
lemma a_mul_p_div_a {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (a (p * k) : ℚ) / (a k : ℚ) =
      (pFreeProd p (7 * (p * k)) : ℚ) / ((pFreeProd p (p * k) : ℚ) ^ 7) := by
  have h1 : (a (p * k) : ℚ) * ((p * k).factorial : ℚ) ^ 7 = ((7 * (p * k)).factorial : ℚ) := by
    exact_mod_cast a_mul_fact (p * k)
  have h2 : (a k : ℚ) * (k.factorial : ℚ) ^ 7 = ((7 * k).factorial : ℚ) := by
    exact_mod_cast a_mul_fact k
  have hf1 : ((p * k).factorial : ℚ) = (p : ℚ) ^ k * (k.factorial : ℚ) * (pFreeProd p (p * k) : ℚ) := by
    exact_mod_cast factorial_mul_p hp k
  have hf7 : ((7 * (p * k)).factorial : ℚ) =
      (p : ℚ) ^ (7 * k) * ((7 * k).factorial : ℚ) * (pFreeProd p (7 * (p * k)) : ℚ) := by
    have hmul : 7 * (p * k) = p * (7 * k) := by ring
    rw [hmul]
    exact_mod_cast factorial_mul_p hp (7 * k)
  have ha_ne : (a k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero k)
  have hpf_ne : (pFreeProd p (p * k) : ℚ) ^ 7 ≠ 0 :=
    pow_ne_zero 7 (Nat.cast_ne_zero.mpr (pFreeProd_ne_zero p (p * k)))
  have hpk_ne : ((p * k).factorial : ℚ) ^ 7 ≠ 0 :=
    pow_ne_zero 7 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p * k)))
  have h7k_ne : ((7 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (7 * k))
  have hk_ne : (k.factorial : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hp_ne : (p : ℚ) ^ (7 * k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [div_eq_div_iff ha_ne hpf_ne]
  have hcalc : (a (p * k) : ℚ) * (pFreeProd p (p * k) : ℚ) ^ 7 * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7) =
      (pFreeProd p (7 * (p * k)) : ℚ) * (a k : ℚ) * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7) := by
    calc (a (p * k) : ℚ) * (pFreeProd p (p * k) : ℚ) ^ 7 * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7)
        = (a (p * k) : ℚ) * ((p : ℚ) ^ k * (k.factorial : ℚ) * (pFreeProd p (p * k) : ℚ)) ^ 7 := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ = (a (p * k) : ℚ) * ((p * k).factorial : ℚ) ^ 7 := by rw [← hf1]
      _ = ((7 * (p * k)).factorial : ℚ) := h1
      _ = (p : ℚ) ^ (7 * k) * ((7 * k).factorial : ℚ) * (pFreeProd p (7 * (p * k)) : ℚ) := hf7
      _ = (p : ℚ) ^ (7 * k) * ((a k : ℚ) * (k.factorial : ℚ) ^ 7) * (pFreeProd p (7 * (p * k)) : ℚ) := by
          rw [← h2]
      _ = (pFreeProd p (7 * (p * k)) : ℚ) * (a k : ℚ) * ((p : ℚ) ^ (7 * k) * (k.factorial : ℚ) ^ 7) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hp_ne hk_ne) hcalc

/-- Product of units in a full block of length `p^e` mod `p^e` is invariant under shifts. -/
lemma pFreeProd_shift_mod {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (N m : ℕ) :
    (pFreeProd p (N + m * p ^ e) : ZMod (p ^ e)) =
      (pFreeProd p N : ZMod (p ^ e)) * (pFreeProd p (p ^ e) : ZMod (p ^ e)) ^ m := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hp_dvd_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : N + (m + 1) * p ^ e = (N + m * p ^ e) + p ^ e := by ring
    set M := N + m * p ^ e
    have hsplit : pFreeProd p (M + p ^ e) =
        pFreeProd p M * ∏ k ∈ (Finset.Icc (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k), k := by
      unfold pFreeProd
      have hunion : (Finset.Icc 1 (M + p ^ e)).filter (fun k => ¬ p ∣ k) =
          (Finset.Icc 1 M).filter (fun k => ¬ p ∣ k) ∪
          (Finset.Icc (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 M).filter (fun k => ¬ p ∣ k))
          ((Finset.Icc (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2).1).1
        omega
      rw [hunion, Finset.prod_union hdisj]
    have hblock : ((∏ k ∈ (Finset.Icc (M + 1) (M + p ^ e)).filter (fun k => ¬ p ∣ k), k : ℕ) : ZMod (p ^ e)) =
        (pFreeProd p (p ^ e) : ZMod (p ^ e)) := by
      unfold pFreeProd
      rw [Nat.cast_prod, Nat.cast_prod]
      refine Finset.prod_nbij (fun k : ℕ => k % p ^ e) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        have hndvd : ¬ p ∣ k % p ^ e := fun h => hk.2 ((Nat.dvd_mod_iff hp_dvd_pe).mp h)
        have hpos : 0 < k % p ^ e := by
          rcases Nat.eq_zero_or_pos (k % p ^ e) with h0 | hpos
          · rw [h0] at hndvd; exact absurd (dvd_zero p) hndvd
          · exact hpos
        exact ⟨⟨hpos, (Nat.mod_lt k hpe_pos).le⟩, hndvd⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdiff : p ^ e ∣ k₂ - k₁ := (Nat.modEq_iff_dvd' hlt.le).mp heq
          have := Nat.le_of_dvd (by omega) hdiff; omega
        · have hdiff : p ^ e ∣ k₁ - k₂ := (Nat.modEq_iff_dvd' hgt.le).mp heq.symm
          have := Nat.le_of_dvd (by omega) hdiff; omega
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha
        have ha_lt : a < p ^ e := by
          rcases lt_or_eq_of_le ha.1.2 with hlt | rfl
          · exact hlt
          · exact absurd hp_dvd_pe ha.2
        set r := (a + p ^ e - (M + 1) % p ^ e) % p ^ e
        have hr : r < p ^ e := Nat.mod_lt _ hpe_pos
        have hmod_eq : (M + 1 + r) % p ^ e = a := by
          have h2 : (M + 1) % p ^ e < p ^ e := Nat.mod_lt _ hpe_pos
          have h3 : (M + 1) % p ^ e + (a + p ^ e - (M + 1) % p ^ e) = a + p ^ e := by omega
          calc (M + 1 + r) % p ^ e
              = ((M + 1) % p ^ e + r % p ^ e) % p ^ e := Nat.add_mod _ _ _
            _ = ((M + 1) % p ^ e + (a + p ^ e - (M + 1) % p ^ e) % p ^ e) % p ^ e := by
                simp only [r, Nat.mod_mod]
            _ = (((M + 1) % p ^ e) % p ^ e + (a + p ^ e - (M + 1) % p ^ e) % p ^ e) % p ^ e := by
                rw [Nat.mod_mod]
            _ = ((M + 1) % p ^ e + (a + p ^ e - (M + 1) % p ^ e)) % p ^ e := (Nat.add_mod _ _ _).symm
            _ = (a + p ^ e) % p ^ e := by rw [h3]
            _ = a := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha_lt]
        refine ⟨M + 1 + r, ?_, hmod_eq⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
        intro hpk
        have : p ∣ (M + 1 + r) % p ^ e := (Nat.dvd_mod_iff hp_dvd_pe).mpr hpk
        rw [hmod_eq] at this
        exact ha.2 this
      · intro k _
        exact (ZMod.natCast_mod k (p ^ e)).symm
    rw [hadd, hsplit, Nat.cast_mul, ih, hblock, pow_succ]
    ring

/-- Krattenthaler–Rivoal Lemma 9 (for `N = 7`):
    `a(p*u + n*p^{s+1}) / a(u + n*p^s) ≡ a(p*u) / a(u) (mod p^{s+1})`. -/
lemma dwork_lemma9 {p : ℕ} (hp : p.Prime) (u n s : ℕ) :
    PMul p (s + 1 : ℤ)
      ((a (p * u + n * p ^ (s + 1)) : ℚ) / (a (u + n * p ^ s) : ℚ) -
       (a (p * u) : ℚ) / (a u : ℚ)) := by
  have heq : p * u + n * p ^ (s + 1) = p * (u + n * p ^ s) := by rw [pow_succ']; ring
  rw [heq, a_mul_p_div_a hp (u + n * p ^ s), a_mul_p_div_a hp u]
  set N1 := pFreeProd p (7 * (p * (u + n * p ^ s)))
  set D1 := pFreeProd p (p * (u + n * p ^ s))
  set N2 := pFreeProd p (7 * (p * u))
  set D2 := pFreeProd p (p * u)
  have hD1_ne : D1 ≠ 0 := pFreeProd_ne_zero _ _
  have hD2_ne : D2 ≠ 0 := pFreeProd_ne_zero _ _
  have hD1_ndvd : ¬ p ∣ D1 := pFreeProd_not_dvd hp
  have hD2_ndvd : ¬ p ∣ D2 := pFreeProd_not_dvd hp
  have hdiff : (N1 : ℚ) / (D1 : ℚ) ^ 7 - (N2 : ℚ) / (D2 : ℚ) ^ 7 =
      (((N1 * D2 ^ 7 : ℕ) : ℚ) - ((N2 * D1 ^ 7 : ℕ) : ℚ)) / ((D1 ^ 7 * D2 ^ 7 : ℕ) : ℚ) := by
    have hd1 : (D1 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr hD1_ne)
    have hd2 : (D2 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr hD2_ne)
    push_cast
    field_simp [hd1, hd2]
  rw [hdiff]
  apply PMul_div_nat_of_not_dvd hp
  · -- Show p^(s+1) ∣ (N1 * D2^7 : ℤ) - (N2 * D1^7 : ℤ)
    have hmod : ((N1 * D2 ^ 7 : ℕ) : ZMod (p ^ (s + 1))) = ((N2 * D1 ^ 7 : ℕ) : ZMod (p ^ (s + 1))) := by
      have hN1 : (N1 : ZMod (p ^ (s + 1))) =
          (N2 : ZMod (p ^ (s + 1))) * (pFreeProd p (p ^ (s + 1)) : ZMod (p ^ (s + 1))) ^ (7 * n) := by
        have h1 : 7 * (p * (u + n * p ^ s)) = 7 * (p * u) + (7 * n) * p ^ (s + 1) := by
          rw [pow_succ']; ring
        simp only [N1, N2, h1]
        exact pFreeProd_shift_mod hp (Nat.succ_pos s) (7 * (p * u)) (7 * n)
      have hD1 : (D1 : ZMod (p ^ (s + 1))) =
          (D2 : ZMod (p ^ (s + 1))) * (pFreeProd p (p ^ (s + 1)) : ZMod (p ^ (s + 1))) ^ n := by
        have h1 : p * (u + n * p ^ s) = p * u + n * p ^ (s + 1) := by rw [pow_succ']; ring
        simp only [D1, D2, h1]
        exact pFreeProd_shift_mod hp (Nat.succ_pos s) (p * u) n
      push_cast
      rw [hN1, hD1, mul_pow, ← pow_mul, mul_comm n 7]
      ring
    set z : ℤ := ((N1 * D2 ^ 7 : ℕ) : ℤ) - ((N2 * D1 ^ 7 : ℕ) : ℤ)
    have hsub0 : (z : ZMod (p ^ (s + 1))) = 0 := by
      simp only [z, Int.cast_sub, Int.cast_natCast, hmod, sub_self]
    have hdvd : ((p : ℤ) ^ (s + 1)) ∣ z := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ (s + 1))).mp hsub0
      simpa using this
    simpa [Nat.cast_add, Nat.cast_one] using PMul_int_div_of_dvd hp hdvd
  · exact mul_ne_zero (pow_ne_zero 7 hD1_ne) (pow_ne_zero 7 hD2_ne)
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hD1_ndvd (hp.dvd_of_dvd_pow h)
    · exact hD2_ndvd (hp.dvd_of_dvd_pow h)

/-- Helper: `(a (v + N) : ℚ) / (a N : ℚ)` as a ratio of falling factorials. -/
lemma a_add_div_a (v N : ℕ) :
    (a (v + N) : ℚ) / (a N : ℚ) =
      (∏ i ∈ Finset.Icc 1 (7 * v), ((7 * N + i : ℕ) : ℚ)) /
      (∏ i ∈ Finset.Icc 1 v, ((N + i : ℕ) : ℚ)) ^ 7 := by
  have hfac_shift : ∀ (A B : ℕ), ((A + B).factorial : ℚ) =
      (A.factorial : ℚ) * ∏ i ∈ Finset.Icc 1 B, ((A + i : ℕ) : ℚ) := by
    intro A B
    induction B with
    | zero => simp
    | succ B ih =>
      have hIcc : Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, hIcc,
          Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast; ring
  have hnum : ((7 * (v + N)).factorial : ℚ) =
      ((7 * N).factorial : ℚ) * ∏ i ∈ Finset.Icc 1 (7 * v), ((7 * N + i : ℕ) : ℚ) := by
    have : 7 * (v + N) = 7 * N + 7 * v := by ring
    rw [this]; exact hfac_shift (7 * N) (7 * v)
  have hden : ((v + N).factorial : ℚ) =
      (N.factorial : ℚ) * ∏ i ∈ Finset.Icc 1 v, ((N + i : ℕ) : ℚ) := by
    rw [add_comm]; exact hfac_shift N v
  rw [a_cast (v + N), a_cast N, hnum, hden, mul_pow]
  have h7N : ((7 * N).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN : (N.factorial : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hpv : (∏ i ∈ Finset.Icc 1 v, ((N + i : ℕ) : ℚ)) ^ 7 ≠ 0 := by
    apply pow_ne_zero 7
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have := (Finset.mem_Icc.mp hi).1
    exact Nat.cast_ne_zero.mpr (by omega)
  field_simp [h7N, hN, hpv]

/-- Krattenthaler–Rivoal Lemma 7 (for `N = 7`):
    for `v < p`, `a(v + p*u + n*p^{s+1}) / a(p*u + n*p^{s+1}) ≡ a(v + p*u) / a(p*u) (mod p^{s+1})`. -/
lemma dwork_lemma7 {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : v < p) (u n s : ℕ) :
    PMul p (s + 1 : ℤ)
      ((a (v + p * u + n * p ^ (s + 1)) : ℚ) / (a (p * u + n * p ^ (s + 1)) : ℚ) -
       (a (v + p * u) : ℚ) / (a (p * u) : ℚ)) := by
  have heq : v + p * u + n * p ^ (s + 1) = v + (p * u + n * p ^ (s + 1)) := by ring
  rw [heq, a_add_div_a v (p * u + n * p ^ (s + 1)), a_add_div_a v (p * u)]
  set N1 := ∏ i ∈ Finset.Icc 1 (7 * v), (7 * (p * u + n * p ^ (s + 1)) + i)
  set D1 := ∏ i ∈ Finset.Icc 1 v, (p * u + n * p ^ (s + 1) + i)
  set N2 := ∏ i ∈ Finset.Icc 1 (7 * v), (7 * (p * u) + i)
  set D2 := ∏ i ∈ Finset.Icc 1 v, (p * u + i)
  have hD_ndvd : ∀ (M : ℕ), ¬ p ∣ ∏ i ∈ Finset.Icc 1 v, (p * M + i) := by
    intro M hdvd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨i, hi, hpi⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ v := (Finset.mem_Icc.mp hi).2
    have hpi' : p ∣ i := (Nat.dvd_add_right ⟨M, rfl⟩).mp hpi
    have := Nat.le_of_dvd (by omega) hpi'
    omega
  have hD1_ndvd : ¬ p ∣ D1 := by
    have : D1 = ∏ i ∈ Finset.Icc 1 v, (p * (u + n * p ^ s) + i) := by
      refine Finset.prod_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [this]; exact hD_ndvd _
  have hD2_ndvd : ¬ p ∣ D2 := hD_ndvd u
  have hD1_ne : D1 ≠ 0 := by intro h; rw [h] at hD1_ndvd; exact hD1_ndvd (dvd_zero p)
  have hD2_ne : D2 ≠ 0 := by intro h; rw [h] at hD2_ndvd; exact hD2_ndvd (dvd_zero p)
  have hcast : (∏ i ∈ Finset.Icc 1 (7 * v), ((7 * (p * u + n * p ^ (s + 1)) + i : ℕ) : ℚ)) /
        (∏ i ∈ Finset.Icc 1 v, ((p * u + n * p ^ (s + 1) + i : ℕ) : ℚ)) ^ 7 -
      (∏ i ∈ Finset.Icc 1 (7 * v), ((7 * (p * u) + i : ℕ) : ℚ)) /
        (∏ i ∈ Finset.Icc 1 v, ((p * u + i : ℕ) : ℚ)) ^ 7 =
      (((N1 * D2 ^ 7 : ℕ) : ℚ) - ((N2 * D1 ^ 7 : ℕ) : ℚ)) / ((D1 ^ 7 * D2 ^ 7 : ℕ) : ℚ) := by
    have h1 : (N1 : ℚ) = ∏ i ∈ Finset.Icc 1 (7 * v), ((7 * (p * u + n * p ^ (s + 1)) + i : ℕ) : ℚ) := by
      simp [N1]
    have h2 : (D1 : ℚ) = ∏ i ∈ Finset.Icc 1 v, ((p * u + n * p ^ (s + 1) + i : ℕ) : ℚ) := by
      simp [D1]
    have h3 : (N2 : ℚ) = ∏ i ∈ Finset.Icc 1 (7 * v), ((7 * (p * u) + i : ℕ) : ℚ) := by
      simp [N2]
    have h4 : (D2 : ℚ) = ∏ i ∈ Finset.Icc 1 v, ((p * u + i : ℕ) : ℚ) := by
      simp [D2]
    rw [← h1, ← h2, ← h3, ← h4]
    have hd1 : (D1 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr hD1_ne)
    have hd2 : (D2 : ℚ) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr hD2_ne)
    push_cast; field_simp [hd1, hd2]
  rw [hcast]
  apply PMul_div_nat_of_not_dvd hp
  · have hN_mod : (N1 : ZMod (p ^ (s + 1))) = (N2 : ZMod (p ^ (s + 1))) := by
      simp only [N1, N2, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : 7 * (p * u + n * p ^ (s + 1)) + i = (7 * (p * u) + i) + 7 * n * p ^ (s + 1) := by ring
      rw [h1]; push_cast
      have hz : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (s + 1))) = 0 := ZMod.natCast_self _
      push_cast at hz; rw [hz]; ring
    have hD_mod : (D1 : ZMod (p ^ (s + 1))) = (D2 : ZMod (p ^ (s + 1))) := by
      simp only [D1, D2, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : p * u + n * p ^ (s + 1) + i = (p * u + i) + n * p ^ (s + 1) := by ring
      rw [h1]; push_cast
      have hz : ((p ^ (s + 1) : ℕ) : ZMod (p ^ (s + 1))) = 0 := ZMod.natCast_self _
      push_cast at hz; rw [hz]; ring
    set z : ℤ := ((N1 * D2 ^ 7 : ℕ) : ℤ) - ((N2 * D1 ^ 7 : ℕ) : ℤ)
    have hsub0 : (z : ZMod (p ^ (s + 1))) = 0 := by
      simp only [z, Int.cast_sub, Int.cast_natCast]
      push_cast
      rw [hN_mod, hD_mod, sub_self]
    have hdvd : ((p : ℤ) ^ (s + 1)) ∣ z := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ (s + 1))).mp hsub0
      simpa using this
    simpa [Nat.cast_add, Nat.cast_one] using PMul_int_div_of_dvd hp hdvd
  · exact mul_ne_zero (pow_ne_zero 7 hD1_ne) (pow_ne_zero 7 hD2_ne)
  · intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact hD1_ndvd (hp.dvd_of_dvd_pow h)
    · exact hD2_ndvd (hp.dvd_of_dvd_pow h)

/-- Also `a(v + p*u) / a(p*u) ∈ ℤ_{(p)}` for `v < p`. -/
lemma a_add_v_div_a_PMul {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : v < p) (u : ℕ) :
    PMul p 0 ((a (v + p * u) : ℚ) / (a (p * u) : ℚ)) := by
  rw [a_add_div_a v (p * u)]
  set N := ∏ i ∈ Finset.Icc 1 (7 * v), (7 * (p * u) + i)
  set D := ∏ i ∈ Finset.Icc 1 v, (p * u + i)
  have hD_ndvd : ¬ p ∣ D := by
    intro hdvd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨i, hi, hpi⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi2 : i ≤ v := (Finset.mem_Icc.mp hi).2
    have hpi' : p ∣ i := (Nat.dvd_add_right ⟨u, rfl⟩).mp hpi
    have := Nat.le_of_dvd (by omega) hpi'
    omega
  have hD_ne : D ≠ 0 := by intro h; rw [h] at hD_ndvd; exact hD_ndvd (dvd_zero p)
  have h1 : (∏ i ∈ Finset.Icc 1 (7 * v), ((7 * (p * u) + i : ℕ) : ℚ)) /
      (∏ i ∈ Finset.Icc 1 v, ((p * u + i : ℕ) : ℚ)) ^ 7 = (N : ℚ) / ((D ^ 7 : ℕ) : ℚ) := by
    simp [N, D]
  rw [h1]
  exact PMul_div_nat_of_not_dvd hp (PMul_natCast p hp N) (pow_ne_zero 7 hD_ne)
    (fun h => hD_ndvd (hp.dvd_of_dvd_pow h))

/-- Krattenthaler–Rivoal Lemma 10: for `u < p^s`, `v_p(a(u)) + v_p(a(n)) ≤ v_p(a(u + n*p^s))`. -/
lemma padicValNat_a_add_mul_pow {p s u n : ℕ} (hp : p.Prime) (hu : u < p ^ s) :
    padicValNat p (a u) + padicValNat p (a n) ≤ padicValNat p (a (u + n * p ^ s)) := by
  have : Fact p.Prime := ⟨hp⟩
  -- Identity: a(u + n*p^s) * C(u + n*p^s, u)^7 = C(7*(u + n*p^s), 7*u) * a(u) * a(n*p^s)
  have hchoose_pos : 0 < (u + n * p ^ s).choose u := Nat.choose_pos (by omega)
  have hchoose7_pos : 0 < (7 * (u + n * p ^ s)).choose (7 * u) := Nat.choose_pos (by omega)
  have hid : a (u + n * p ^ s) * ((u + n * p ^ s).choose u) ^ 7 =
      (7 * (u + n * p ^ s)).choose (7 * u) * a u * a (n * p ^ s) := by
    have hmul : a (u + n * p ^ s) * ((u + n * p ^ s).choose u) ^ 7 *
        (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7) =
        (7 * (u + n * p ^ s)).choose (7 * u) * a u * a (n * p ^ s) *
        (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7) := by
      have hc1 : (u + n * p ^ s).choose u * u.factorial * (n * p ^ s).factorial =
          (u + n * p ^ s).factorial := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial (show u ≤ u + n * p ^ s by omega)
      have hc7 : (7 * (u + n * p ^ s)).choose (7 * u) * (7 * u).factorial * (7 * (n * p ^ s)).factorial =
          (7 * (u + n * p ^ s)).factorial := by
        have hsub : 7 * (u + n * p ^ s) - 7 * u = 7 * (n * p ^ s) := by omega
        simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (show 7 * u ≤ 7 * (u + n * p ^ s) by omega)
      calc a (u + n * p ^ s) * ((u + n * p ^ s).choose u) ^ 7 * (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7)
          = a (u + n * p ^ s) * ((u + n * p ^ s).choose u * u.factorial * (n * p ^ s).factorial) ^ 7 := by ring
        _ = a (u + n * p ^ s) * (u + n * p ^ s).factorial ^ 7 := by rw [hc1]
        _ = (7 * (u + n * p ^ s)).factorial := a_mul_fact _
        _ = (7 * (u + n * p ^ s)).choose (7 * u) * (7 * u).factorial * (7 * (n * p ^ s)).factorial := hc7.symm
        _ = (7 * (u + n * p ^ s)).choose (7 * u) * (a u * u.factorial ^ 7) *
            (a (n * p ^ s) * (n * p ^ s).factorial ^ 7) := by rw [← a_mul_fact u, ← a_mul_fact (n * p ^ s)]
        _ = (7 * (u + n * p ^ s)).choose (7 * u) * a u * a (n * p ^ s) *
            (u.factorial ^ 7 * (n * p ^ s).factorial ^ 7) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (mul_pos (pow_pos (Nat.factorial_pos u) 7) (pow_pos (Nat.factorial_pos (n * p ^ s)) 7)) hmul
  -- Show padicValNat p ((u + n * p^s).choose u) = 0
  have hval_c : padicValNat p ((u + n * p ^ s).choose u) = 0 := by
    have hc1 : (u + n * p ^ s).choose u * u.factorial * (n * p ^ s).factorial =
        (u + n * p ^ s).factorial := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial (show u ≤ u + n * p ^ s by omega)
    have h1 := congrArg (padicValNat p) hc1
    rw [padicValNat.mul (mul_ne_zero hchoose_pos.ne' (Nat.factorial_ne_zero u)) (Nat.factorial_ne_zero _),
        padicValNat.mul hchoose_pos.ne' (Nat.factorial_ne_zero u)] at h1
    set b := u + n * p ^ s + 1
    have hlt : u + n * p ^ s < p ^ b := lt_pow_succ_of_prime hp
    have hlog1 : Nat.log p (u + n * p ^ s) < b := by
      by_cases h0 : u + n * p ^ s = 0
      · rw [h0]; simp; omega
      · exact Nat.log_lt_of_lt_pow h0 hlt
    have hlog2 : Nat.log p u < b := by
      by_cases h0 : u = 0
      · rw [h0]; simp; omega
      · exact Nat.log_lt_of_lt_pow h0 (by omega)
    have hlog3 : Nat.log p (n * p ^ s) < b := by
      by_cases h0 : n * p ^ s = 0
      · rw [h0]; simp; omega
      · exact Nat.log_lt_of_lt_pow h0 (by omega)
    rw [padicValNat_factorial hlog1, padicValNat_factorial hlog2, padicValNat_factorial hlog3] at h1
    have hsum_eq : ∑ i ∈ Finset.Ico 1 b, (u + n * p ^ s) / p ^ i =
        ∑ i ∈ Finset.Ico 1 b, u / p ^ i + ∑ i ∈ Finset.Ico 1 b, (n * p ^ s) / p ^ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases his : i ≤ s
      · have hdvd : p ^ i ∣ n * p ^ s := dvd_mul_of_dvd_right (pow_dvd_pow p his) n
        exact Nat.add_div_of_dvd_left hdvd
      · have hsi : s < i := by omega
        have hlt_u : u < p ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right hp.pos hsi.le)
        rw [Nat.div_eq_of_lt hlt_u, zero_add]
        have hpe : p ^ i = p ^ s * p ^ (i - s) := by rw [← pow_add, Nat.add_sub_of_le hsi.le]
        rw [hpe, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (pow_pos hp.pos s), Nat.div_eq_of_lt hu, zero_add,
            Nat.mul_div_cancel _ (pow_pos hp.pos s)]
    omega
  have hval := congrArg (padicValNat p) hid
  rw [padicValNat.mul (a_ne_zero _) (pow_ne_zero 7 hchoose_pos.ne'),
      padicValNat.pow (a := (u + n * p ^ s).choose u) 7, hval_c, mul_zero, add_zero,
      padicValNat.mul (mul_ne_zero hchoose7_pos.ne' (a_ne_zero u)) (a_ne_zero _),
      padicValNat.mul hchoose7_pos.ne' (a_ne_zero u), padicValNat_a_mul_pow hp] at hval
  omega

/-- Dwork's Condition (iii) for `a m` (Krattenthaler–Rivoal Section 8, p. 24–25):
    `a(v + p*u + n*p^{s+1}) / a(v + p*u) - a(u + n*p^s) / a(u) ∈ p^{s+1} * (a(n) / a(v + p*u)) * ℤ_{(p)}`. -/
lemma dwork_cond_iii {p : ℕ} (hp : p.Prime) {v u s : ℕ} (hv : v < p) (hu : u < p ^ s) (n : ℕ) :
    PMul p ((s + 1 : ℤ) + (padicValNat p (a n) : ℤ) - (padicValNat p (a (v + p * u)) : ℤ))
      ((a (v + p * u + n * p ^ (s + 1)) : ℚ) / (a (v + p * u) : ℚ) -
       (a (u + n * p ^ s) : ℚ) / (a u : ℚ)) := by
  set a1 := (a (v + p * u + n * p ^ (s + 1)) : ℚ)
  set a2 := (a (p * u + n * p ^ (s + 1)) : ℚ)
  set a3 := (a (u + n * p ^ s) : ℚ)
  set b1 := (a (v + p * u) : ℚ)
  set b2 := (a (p * u) : ℚ)
  set b3 := (a u : ℚ)
  have ha2 : a2 ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero _)
  have ha3 : a3 ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero _)
  have hb1 : b1 ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero _)
  have hb2 : b2 ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero _)
  have hb3 : b3 ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero _)
  -- Exact algebraic identity:
  -- a1/b1 - a3/b3 = (a3/b1) * [ (a1/a2 - b1/b2) * (a2/a3) + (b1/b2) * (a2/a3 - b2/b3) ]
  have hid : a1 / b1 - a3 / b3 =
      (a3 / b1) * ((a1 / a2 - b1 / b2) * (a2 / a3) + (b1 / b2) * (a2 / a3 - b2 / b3)) := by
    field_simp [ha2, ha3, hb1, hb2, hb3]; ring
  rw [hid]
  have hE1 : PMul p (s + 1 : ℤ) (a1 / a2 - b1 / b2) := dwork_lemma7 hp hv u n s
  have hE2 : PMul p (s + 1 : ℤ) (a2 / a3 - b2 / b3) := dwork_lemma9 hp u n s
  have hb1b2 : PMul p 0 (b1 / b2) := a_add_v_div_a_PMul hp hv u
  have ha2a3 : PMul p 0 (a2 / a3) := by
    have h1 : p * u + n * p ^ (s + 1) = p * (u + n * p ^ s) := by rw [pow_succ']; ring
    have hv_eq : padicValNat p (a (p * u + n * p ^ (s + 1))) = padicValNat p (a (u + n * p ^ s)) := by
      rw [h1, padicValNat_a_mul_p hp]
    have h2 := PMul_div_of_padicValNat hp (a_ne_zero (u + n * p ^ s))
      (PMul_of_padicValNat hp (n := a (p * u + n * p ^ (s + 1))))
    exact PMul_mono hp (by omega) h2
  have hbracket : PMul p (s + 1 : ℤ)
      ((a1 / a2 - b1 / b2) * (a2 / a3) + (b1 / b2) * (a2 / a3 - b2 / b3)) := by
    apply PMul_add hp
    · simpa using PMul_mul hp hE1 ha2a3
    · simpa using PMul_mul hp hb1b2 hE2
  have ha3b1 : PMul p ((padicValNat p (a n) : ℤ) - (padicValNat p (a (v + p * u)) : ℤ)) (a3 / b1) := by
    have hv_le : padicValNat p (a n) ≤ padicValNat p (a (u + n * p ^ s)) := by
      have := padicValNat_a_add_mul_pow hp hu (n := n); omega
    have h2 := PMul_div_of_padicValNat hp (a_ne_zero (v + p * u))
      (PMul_of_padicValNat hp (n := a (u + n * p ^ s)))
    exact PMul_mono hp (by omega) h2
  have hprod := PMul_mul hp ha3b1 hbracket
  exact PMul_mono hp (by omega) hprod

/-! ## Section 5: Dwork's Formal Congruences Theorem (1-variable) -/

/-- `U p v k K = a(v + p*(K - k)) * a(k) - a(v + p*k) * a(K - k)` for `0 ≤ K` and `k ≤ K`, else `0`. -/
def U (p v : ℕ) (k : ℕ) (K : ℤ) : ℚ :=
  if _h : 0 ≤ K ∧ (k : ℤ) ≤ K then
    (a (v + p * (K.toNat - k)) : ℚ) * (a k : ℚ) -
    (a (v + p * k) : ℚ) * (a (K.toNat - k) : ℚ)
  else 0

/-- Block sum `H p v m K s = ∑_{k ∈ [m*p^s, (m+1)*p^s)} U p v k K`. -/
def H (p v : ℕ) (m : ℕ) (K : ℤ) (s : ℕ) : ℚ :=
  ∑ k ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), U p v k K

lemma U_eq_zero_of_neg (p v k : ℕ) {K : ℤ} (hK : K < 0) : U p v k K = 0 := by
  unfold U; rw [dif_neg (by omega)]

lemma U_eq_zero_of_gt (p v k : ℕ) {K : ℤ} (hK : K < k) : U p v k K = 0 := by
  unfold U; rw [dif_neg (by omega)]

lemma U_symm (p v : ℕ) {K : ℕ} {k : ℕ} (hk : k ≤ K) :
    U p v (K - k) (K : ℤ) = -U p v k (K : ℤ) := by
  unfold U
  rw [dif_pos ⟨Int.natCast_nonneg K, by omega⟩, dif_pos ⟨Int.natCast_nonneg K, by omega⟩]
  simp only [Int.toNat_natCast, Nat.sub_sub_self hk]
  ring

lemma H_eq_zero_of_neg (p v m : ℕ) {K : ℤ} (hK : K < 0) (s : ℕ) : H p v m K s = 0 := by
  unfold H
  apply Finset.sum_eq_zero
  intro k _; exact U_eq_zero_of_neg p v k hK

lemma H_zero (p v m : ℕ) (K : ℤ) : H p v m K 0 = U p v m K := by
  unfold H
  simp only [pow_zero, mul_one]
  have : Finset.Ico m (m + 1) = {m} := by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [this, Finset.sum_singleton]

lemma H_sum_eq_zero (p v s : ℕ) (_hp : 0 < p) {K : ℕ} {M : ℕ} (hM : K < M * p ^ s) :
    ∑ m ∈ Finset.range M, H p v m (K : ℤ) s = 0 := by
  unfold H
  have hpart : ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), U p v k (K : ℤ) =
      ∑ k ∈ Finset.range (M * p ^ s), U p v k (K : ℤ) := by
    clear hM
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hunion : Finset.range ((M + 1) * p ^ s) =
          Finset.range (M * p ^ s) ∪ Finset.Ico (M * p ^ s) ((M + 1) * p ^ s) := by
        have hle : M * p ^ s ≤ (M + 1) * p ^ s := Nat.mul_le_mul_right _ (Nat.le_succ M)
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (M * p ^ s)) (Finset.Ico (M * p ^ s) ((M + 1) * p ^ s)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
      rw [hunion, Finset.sum_union hdisj]
  rw [hpart]
  have hcut : ∑ k ∈ Finset.range (M * p ^ s), U p v k (K : ℤ) =
      ∑ k ∈ Finset.range (K + 1), U p v k (K : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn => ?_
    simp only [Finset.mem_range] at hk hkn
    exact U_eq_zero_of_gt p v k (by omega)
  rw [hcut]
  have hrev : ∑ k ∈ Finset.range (K + 1), U p v k (K : ℤ) =
      ∑ k ∈ Finset.range (K + 1), U p v (K - k) (K : ℤ) := by
    refine Finset.sum_nbij (fun k => K - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      dsimp only at heq; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨K - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro k hk
      simp only [Finset.mem_range] at hk
      congr 1; omega
  have hneg : ∑ k ∈ Finset.range (K + 1), U p v (K - k) (K : ℤ) =
      -(∑ k ∈ Finset.range (K + 1), U p v k (K : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact U_symm p v (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  linarith

lemma H_succ (p v u : ℕ) (K : ℤ) (t : ℕ) :
    H p v u K (t + 1) = ∑ i ∈ Finset.range p, H p v (i + p * u) K t := by
  unfold H
  have hgen : ∀ r : ℕ,
      ∑ i ∈ Finset.range r, ∑ k ∈ Finset.Ico ((i + p * u) * p ^ t) ((i + p * u + 1) * p ^ t), U p v k K =
      ∑ k ∈ Finset.Ico (u * p ^ (t + 1)) ((u * p + r) * p ^ t), U p v k K := by
    intro r
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      have : u * p ^ (t + 1) = u * p * p ^ t := by rw [pow_succ']; ring
      rw [this, Finset.Ico_self, Finset.sum_empty]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have heq1 : (r + p * u) * p ^ t = (u * p + r) * p ^ t := by ring
      have heq2 : (r + p * u + 1) * p ^ t = (u * p + (r + 1)) * p ^ t := by ring
      rw [heq1, heq2]
      have hunion : Finset.Ico (u * p ^ (t + 1)) ((u * p + (r + 1)) * p ^ t) =
          Finset.Ico (u * p ^ (t + 1)) ((u * p + r) * p ^ t) ∪
          Finset.Ico ((u * p + r) * p ^ t) ((u * p + (r + 1)) * p ^ t) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]
        have h1 : u * p ^ (t + 1) ≤ (u * p + r) * p ^ t := by
          have : u * p ^ (t + 1) = (u * p) * p ^ t := by rw [pow_succ']; ring
          rw [this]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        have h2 : (u * p + r) * p ^ t ≤ (u * p + (r + 1)) * p ^ t :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      have hdisj : Disjoint (Finset.Ico (u * p ^ (t + 1)) ((u * p + r) * p ^ t))
          (Finset.Ico ((u * p + r) * p ^ t) ((u * p + (r + 1)) * p ^ t)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_Ico] at hx1 hx2; omega
      rw [hunion, Finset.sum_union hdisj]
  rw [hgen p]
  congr 1
  have : (u * p + p) * p ^ t = (u + 1) * p ^ (t + 1) := by rw [pow_succ']; ring
  rw [this]

/-- Assertion A1 (Section 7 of Krattenthaler–Rivoal): `U p v k K ∈ p * a(k) * ℤ_{(p)}`. -/
lemma dwork_A1 {p v : ℕ} (hp : p.Prime) (hv : v < p) (k : ℕ) (K : ℤ) :
    PMul p (1 + (padicValNat p (a k) : ℤ)) (U p v k K) := by
  unfold U
  split_ifs with h
  · set j := K.toNat - k
    have h1 := dwork_cond_iii hp hv (show 0 < p ^ 0 by simp) k
    have h2 := dwork_cond_iii hp hv (show 0 < p ^ 0 by simp) j
    simp only [pow_zero, mul_zero, add_zero, pow_one, mul_one, a_zero, Nat.cast_one, div_one,
               zero_add] at h1 h2
    have hav : (a v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero v)
    have hid : (a (v + p * j) : ℚ) * (a k : ℚ) - (a (v + p * k) : ℚ) * (a j : ℚ) =
        (a k : ℚ) * (a v : ℚ) * ((a (v + p * j) : ℚ) / (a v : ℚ) - (a j : ℚ)) -
        (a j : ℚ) * (a v : ℚ) * ((a (v + p * k) : ℚ) / (a v : ℚ) - (a k : ℚ)) := by
      field_simp [hav]; ring
    rw [hid]
    apply PMul_sub hp
    · rw [mul_comm j p] at h2
      have ht := PMul_mul hp (PMul_mul hp (PMul_of_padicValNat hp (n := a k)) (PMul_of_padicValNat hp (n := a v))) h2
      have hle : (1 : ℤ) + (padicValNat p (a k) : ℤ) ≤
          (padicValNat p (a k) : ℤ) + (padicValNat p (a v) : ℤ) +
          ((0 : ℕ) + 1 + (padicValNat p (a j) : ℤ) - (padicValNat p (a v) : ℤ)) := by omega
      exact PMul_mono hp hle ht
    · rw [mul_comm k p] at h1
      have ht := PMul_mul hp (PMul_mul hp (PMul_of_padicValNat hp (n := a j)) (PMul_of_padicValNat hp (n := a v))) h1
      have hle : (1 : ℤ) + (padicValNat p (a k) : ℤ) ≤
          (padicValNat p (a j) : ℤ) + (padicValNat p (a v) : ℤ) +
          ((0 : ℕ) + 1 + (padicValNat p (a k) : ℤ) - (padicValNat p (a v) : ℤ)) := by omega
      exact PMul_mono hp hle ht
  · exact PMul_zero p _ hp

/-- Assertion A2 (Section 7 of Krattenthaler–Rivoal):
    `U(k + m*p^s, K + m*p^s) - (a(k + m*p^s)/a(k)) * U(k, K) ∈ p^{s+1} * a(m) * ℤ_{(p)}`. -/
lemma dwork_A2 {p v s : ℕ} (hp : p.Prime) (hv : v < p) {k : ℕ} (hk : k < p ^ s) (m : ℕ) (K : ℤ) :
    PMul p ((s + 1 : ℤ) + (padicValNat p (a m) : ℤ))
      (U p v (k + m * p ^ s) (K + (m * p ^ s : ℕ)) -
       (a (k + m * p ^ s) : ℚ) / (a k : ℚ) * U p v k K) := by
  by_cases hK : 0 ≤ K ∧ (k : ℤ) ≤ K
  · have hK' : 0 ≤ K + (m * p ^ s : ℕ) ∧ ((k + m * p ^ s : ℕ) : ℤ) ≤ K + (m * p ^ s : ℕ) := by
      have hmps : (0 : ℤ) ≤ ((m * p ^ s : ℕ) : ℤ) := Int.natCast_nonneg _
      rw [Nat.cast_add]; omega
    unfold U
    rw [dif_pos hK', dif_pos hK]
    have hsub : (K + (m * p ^ s : ℕ)).toNat - (k + m * p ^ s) = K.toNat - k := by
      have hK0 : K = (K.toNat : ℤ) := (Int.toNat_of_nonneg hK.1).symm
      have hsum : (K + (m * p ^ s : ℕ)).toNat = K.toNat + m * p ^ s := by omega
      omega
    rw [hsub]
    set j := K.toNat - k
    have hak : (a k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero k)
    have hav : (a (v + p * k) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero (v + p * k))
    have hidx : v + p * (k + m * p ^ s) = v + p * k + m * p ^ (s + 1) := by rw [pow_succ']; ring
    rw [hidx]
    have hid : (a (v + p * j) : ℚ) * (a (k + m * p ^ s) : ℚ) -
          (a (v + p * k + m * p ^ (s + 1)) : ℚ) * (a j : ℚ) -
          (a (k + m * p ^ s) : ℚ) / (a k : ℚ) *
            ((a (v + p * j) : ℚ) * (a k : ℚ) - (a (v + p * k) : ℚ) * (a j : ℚ)) =
        -(a j : ℚ) * (a (v + p * k) : ℚ) *
          ((a (v + p * k + m * p ^ (s + 1)) : ℚ) / (a (v + p * k) : ℚ) -
           (a (k + m * p ^ s) : ℚ) / (a k : ℚ)) := by
      field_simp [hak, hav]; ring
    rw [hid]
    have h3 := dwork_cond_iii hp hv hk m
    have ht := PMul_mul hp (PMul_neg (PMul_mul hp (PMul_natCast p hp (a j))
      (PMul_of_padicValNat hp (n := a (v + p * k))))) h3
    rw [← neg_mul] at ht
    exact PMul_mono hp (by linarith) ht
  · have hK' : ¬ (0 ≤ K + (m * p ^ s : ℕ) ∧ ((k + m * p ^ s : ℕ) : ℤ) ≤ K + (m * p ^ s : ℕ)) := by
      push_cast; omega
    unfold U
    rw [dif_neg hK', dif_neg hK, mul_zero, sub_zero]
    exact PMul_zero p _ hp

/-- Dwork's Formal Congruences Theorem (Theorem 1 of Krattenthaler–Rivoal):
    `H p v m K s ∈ p^{s+1} * a(m) * ℤ_{(p)}` for all `s, m : ℕ` and `K : ℤ`. -/
theorem dwork_block_congr {p v : ℕ} (hp : p.Prime) (hv : v < p) :
    ∀ (s : ℕ) (m : ℕ) (K : ℤ),
      PMul p ((s + 1 : ℤ) + (padicValNat p (a m) : ℤ)) (H p v m K s) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih_s =>
    cases s with
    | zero =>
      intro m K
      rw [H_zero]
      simpa using dwork_A1 hp hv m K
    | succ s' =>
      set s := s' + 1
      -- First prove β_{t, s} by induction on t ≤ s
      have hbeta : ∀ t ≤ s, ∀ (m : ℕ) (K : ℤ),
          PMul p ((s + 1 : ℤ) + (padicValNat p (a m) : ℤ))
            (H p v m (K + (m * p ^ s : ℕ)) s -
              ∑ k ∈ Finset.range (p ^ (s - t)),
                (a (k + m * p ^ (s - t)) : ℚ) / (a k : ℚ) * H p v k K t) := by
        intro t ht
        induction t with
        | zero =>
          intro m K
          simp only [Nat.sub_zero]
          have hH : H p v m (K + (m * p ^ s : ℕ)) s =
              ∑ k ∈ Finset.range (p ^ s), U p v (k + m * p ^ s) (K + (m * p ^ s : ℕ)) := by
            unfold H
            refine Finset.sum_nbij (fun k => k - m * p ^ s) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              simp only [Finset.mem_range]
              have : (m + 1) * p ^ s = m * p ^ s + p ^ s := by ring
              omega
            · intro k₁ hk₁ k₂ hk₂ heq
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
              dsimp only at heq; omega
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_range] at hk
              have hmp : (m + 1) * p ^ s = m * p ^ s + p ^ s := by ring
              refine ⟨k + m * p ^ s, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega,
                      by dsimp only; omega⟩
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              congr 1; omega
          rw [hH, ← Finset.sum_sub_distrib]
          refine PMul_sum hp _ _ fun k hk => ?_
          rw [H_zero]
          exact dwork_A2 hp hv (Finset.mem_range.mp hk) m K
        | succ t ih_t =>
          intro m K
          have hts : t < s := by omega
          have hbt := ih_t hts.le m K
          -- Split range (p^(s - t)) into i < p and u < p^(s - (t + 1))
          have hpow_eq : p ^ (s - t) = p * p ^ (s - (t + 1)) := by
            have : s - t = (s - (t + 1)) + 1 := by omega
            rw [this, pow_succ']
          have hsplit : ∑ k ∈ Finset.range (p ^ (s - t)),
              (a (k + m * p ^ (s - t)) : ℚ) / (a k : ℚ) * H p v k K t =
              ∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                ∑ i ∈ Finset.range p,
                  (a (i + p * u + m * p ^ (s - t)) : ℚ) / (a (i + p * u) : ℚ) *
                    H p v (i + p * u) K t := by
            rw [Finset.sum_comm, ← Finset.sum_product']
            refine Finset.sum_nbij (fun k => (k % p, k / p)) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_range] at hk
              simp only [Finset.mem_product, Finset.mem_range]
              exact ⟨Nat.mod_lt k hp.pos, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm, ← hpow_eq]; exact hk)⟩
            · intro k₁ _ k₂ _ heq
              dsimp only at heq
              simp only [Prod.mk.injEq] at heq
              have h1 := Nat.div_add_mod k₁ p
              have h2 := Nat.div_add_mod k₂ p
              rw [heq.1, heq.2] at h1
              omega
            · rintro ⟨i, u⟩ hiu
              simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hiu
              refine ⟨i + p * u, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_range]
                rw [hpow_eq]; nlinarith
              · simp only [Prod.mk.injEq]
                exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hiu.1],
                       by rw [Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hiu.1, zero_add]⟩
            · intro k _
              have hk : k % p + p * (k / p) = k := by rw [add_comm, Nat.div_add_mod]
              rw [hk]
          -- Define X := H(m, K + m*p^s, s) - ∑ u, (a(u + m*p^(s-t-1))/a(u)) * H(u, K, t+1)
          have hX : H p v m (K + (m * p ^ s : ℕ)) s -
              ∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                (a (u + m * p ^ (s - (t + 1))) : ℚ) / (a u : ℚ) * H p v u K (t + 1) =
              (H p v m (K + (m * p ^ s : ℕ)) s -
                ∑ k ∈ Finset.range (p ^ (s - t)),
                  (a (k + m * p ^ (s - t)) : ℚ) / (a k : ℚ) * H p v k K t) +
              ∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                ∑ i ∈ Finset.range p,
                  ((a (i + p * u + m * p ^ (s - t)) : ℚ) / (a (i + p * u) : ℚ) -
                   (a (u + m * p ^ (s - (t + 1))) : ℚ) / (a u : ℚ)) * H p v (i + p * u) K t := by
            rw [hsplit]
            have hstep : ∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                (a (u + m * p ^ (s - (t + 1))) : ℚ) / (a u : ℚ) * H p v u K (t + 1) =
                ∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                  ∑ i ∈ Finset.range p,
                    (a (u + m * p ^ (s - (t + 1))) : ℚ) / (a u : ℚ) * H p v (i + p * u) K t := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [H_succ p v u K t, Finset.mul_sum]
            rw [hstep]
            have hdiff : ∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                ∑ i ∈ Finset.range p,
                  ((a (i + p * u + m * p ^ (s - t)) : ℚ) / (a (i + p * u) : ℚ) -
                   (a (u + m * p ^ (s - (t + 1))) : ℚ) / (a u : ℚ)) * H p v (i + p * u) K t =
                (∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                  ∑ i ∈ Finset.range p,
                    (a (i + p * u + m * p ^ (s - t)) : ℚ) / (a (i + p * u) : ℚ) * H p v (i + p * u) K t) -
                (∑ u ∈ Finset.range (p ^ (s - (t + 1))),
                  ∑ i ∈ Finset.range p,
                    (a (u + m * p ^ (s - (t + 1))) : ℚ) / (a u : ℚ) * H p v (i + p * u) K t) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hdiff]; ring
          rw [hX]
          apply PMul_add hp hbt
          refine PMul_sum hp _ _ fun u hu => PMul_sum hp _ _ fun i hi => ?_
          have hu' : u < p ^ (s - (t + 1)) := Finset.mem_range.mp hu
          have hi' : i < p := Finset.mem_range.mp hi
          have hst : s - t = (s - (t + 1)) + 1 := by omega
          have hcond := dwork_cond_iii hp hi' hu' m
          rw [← hst] at hcond
          have hIH := ih_s t hts (i + p * u) K
          have hprod := PMul_mul hp hcond hIH
          exact PMul_mono hp (by omega) hprod
      -- Specialize β_{s, s}: H(m, K + m*p^s, s) - a(m) * H(0, K, s) ∈ p^{s+1} * a(m) * ℤ_{(p)}
      have hbeta_ss : ∀ (m : ℕ) (K : ℤ),
          PMul p ((s + 1 : ℤ) + (padicValNat p (a m) : ℤ))
            (H p v m (K + (m * p ^ s : ℕ)) s - (a m : ℚ) * H p v 0 K s) := by
        intro m K
        have h := hbeta s le_rfl m K
        simpa [Nat.sub_self, pow_zero, Finset.range_one, a_zero] using h
      -- Prove γ_K: ∀ K : ℤ, PMul p (s + 1) (H p v 0 K s)
      have hgamma_nat : ∀ (N : ℕ), PMul p (s + 1 : ℤ) (H p v 0 (N : ℤ) s) := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ihN =>
          have hM : N < (N + 1) * p ^ s := by
            have h1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
            calc N < N + 1 := Nat.lt_succ_self N
              _ = (N + 1) * 1 := (mul_one _).symm
              _ ≤ (N + 1) * p ^ s := Nat.mul_le_mul_left _ h1
          have hsum0 := H_sum_eq_zero p v s hp.pos hM
          rw [Finset.sum_range_succ'] at hsum0
          have hsolve : H p v 0 (N : ℤ) s =
              -(∑ m ∈ Finset.range N, H p v (m + 1) (N : ℤ) s) := by linarith
          rw [hsolve]
          apply PMul_neg
          refine PMul_sum hp _ _ fun m _ => ?_
          set m1 := m + 1
          set K' : ℤ := (N : ℤ) - (m1 * p ^ s : ℕ)
          have h1 := hbeta_ss m1 K'
          have hK'add : K' + (m1 * p ^ s : ℕ) = (N : ℤ) := by simp [K']
          rw [hK'add] at h1
          have hgamma_K' : PMul p (s + 1 : ℤ) (H p v 0 K' s) := by
            by_cases hneg : K' < 0
            · rw [H_eq_zero_of_neg p v 0 hneg s]; exact PMul_zero p _ hp
            · have hpos : 1 ≤ m1 * p ^ s :=
                Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.succ_ne_zero m) (pow_ne_zero s hp.ne_zero))
              have hlt : K'.toNat < N := by omega
              have hcast : K' = (K'.toNat : ℤ) := (Int.toNat_of_nonneg (not_lt.mp hneg)).symm
              rw [hcast]
              exact ihN K'.toNat hlt
          have h2 := PMul_mul hp (PMul_natCast p hp (a m1)) hgamma_K'
          have h3 := PMul_add hp (PMul_mono (e₁ := (s + 1 : ℤ)) hp (by linarith) h1)
            (PMul_mono (e₁ := (s + 1 : ℤ)) hp (by linarith) h2)
          simpa using h3
      have hgamma : ∀ (K : ℤ), PMul p (s + 1 : ℤ) (H p v 0 K s) := by
        intro K
        by_cases hK0 : K < 0
        · rw [H_eq_zero_of_neg p v 0 hK0 s]; exact PMul_zero p _ hp
        · rw [← Int.toNat_of_nonneg (not_lt.mp hK0)]
          exact hgamma_nat K.toNat
      -- Finally deduce α_s for all m, K!
      intro m K
      set K' : ℤ := K - (m * p ^ s : ℕ)
      have h1 := hbeta_ss m K'
      have hK'add : K' + (m * p ^ s : ℕ) = K := by simp [K']
      rw [hK'add] at h1
      have h2 := PMul_mul hp (PMul_of_padicValNat hp (n := a m)) (hgamma K')
      have h3 := PMul_add hp h1 (PMul_mono hp (by omega) h2)
      simpa using h3

/-! ## Section 6: Combinatorial Lemma & Harmonic Valuation Lemmas -/

/-- Dwork's combinatorial summation identity (Lemma 5 of Krattenthaler–Rivoal, 1-variable). -/
lemma dwork_comb_lemma {p : ℕ} (hp : 0 < p) (Z W : ℕ → ℚ) (r : ℕ) :
    ∑ k ∈ Finset.range (p ^ r), Z k * W k =
      Z 0 * (∑ k ∈ Finset.range (p ^ r), W k) +
      ∑ s ∈ Finset.range r, ∑ m ∈ Finset.range (p ^ (r - s)),
        (Z (m * p ^ s) - Z ((m / p) * p ^ (s + 1))) *
          (∑ k ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), W k) := by
  induction r generalizing Z W with
  | zero =>
    simp
  | succ r ih =>
    -- Split ∑_{k < p^{r+1}} Z k * W k = ∑_{k < p^{r+1}} (Z k - Z((k/p)*p)) * W k + ∑_{k < p^{r+1}} Z((k/p)*p) * W k
    have hsplit : ∑ k ∈ Finset.range (p ^ (r + 1)), Z k * W k =
        (∑ k ∈ Finset.range (p ^ (r + 1)), (Z k - Z ((k / p) * p)) * W k) +
        (∑ k ∈ Finset.range (p ^ (r + 1)), Z ((k / p) * p) * W k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    -- Group second sum by q = k / p < p^r
    let Z' : ℕ → ℚ := fun q => Z (q * p)
    let W' : ℕ → ℚ := fun q => ∑ k ∈ Finset.Ico (q * p) ((q + 1) * p), W k
    have hgroup : ∑ k ∈ Finset.range (p ^ (r + 1)), Z ((k / p) * p) * W k =
        ∑ q ∈ Finset.range (p ^ r), Z' q * W' q := by
      have h1 : ∑ q ∈ Finset.range (p ^ r), Z' q * W' q =
          ∑ q ∈ Finset.range (p ^ r), ∑ k ∈ Finset.Ico (q * p) ((q + 1) * p), Z ((k / p) * p) * W k := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have hq : k / p = q := by
          have hlo : q ≤ k / p := (Nat.le_div_iff_mul_le hp).mpr hk.1
          have hhi : k / p < q + 1 := (Nat.div_lt_iff_lt_mul hp).mpr hk.2
          omega
        simp only [Z', hq]
      rw [h1]
      symm
      have hpart : ∀ M : ℕ,
          ∑ q ∈ Finset.range M, ∑ k ∈ Finset.Ico (q * p) ((q + 1) * p), Z ((k / p) * p) * W k =
          ∑ k ∈ Finset.range (M * p), Z ((k / p) * p) * W k := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ, ihM]
          have hunion : Finset.range ((M + 1) * p) =
              Finset.range (M * p) ∪ Finset.Ico (M * p) ((M + 1) * p) := by
            have hle : M * p ≤ (M + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ M)
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range (M * p)) (Finset.Ico (M * p) ((M + 1) * p)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
          rw [hunion, Finset.sum_union hdisj]
      simpa [pow_succ] using hpart (p ^ r)
    have hW'_sum : ∀ (a b : ℕ),
        ∑ q ∈ Finset.Ico a b, W' q = ∑ k ∈ Finset.Ico (a * p) (b * p), W k := by
      intro a b
      by_cases hab : a ≤ b
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => simp
        | succ d ihd =>
          have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ihd]
          have hunion : Finset.Ico (a * p) ((a + (d + 1)) * p) =
              Finset.Ico (a * p) ((a + d) * p) ∪ Finset.Ico ((a + d) * p) ((a + d + 1) * p) := by
            have h1 : a * p ≤ (a + d) * p := Nat.mul_le_mul_right p (Nat.le_add_right a d)
            have h2 : (a + d) * p ≤ (a + d + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ _)
            have h3 : a + (d + 1) = a + d + 1 := by omega
            rw [h3]; ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico (a * p) ((a + d) * p))
              (Finset.Ico ((a + d) * p) ((a + d + 1) * p)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_Ico] at hx1 hx2; omega
          rw [hunion, Finset.sum_union hdisj, add_comm]
      · have h1 : Finset.Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
        have h2 : Finset.Ico (a * p) (b * p) = ∅ := by
          apply Finset.Ico_eq_empty
          intro hlt
          have := Nat.lt_of_mul_lt_mul_right hlt
          omega
        rw [h1, h2, Finset.sum_empty, Finset.sum_empty]
    have hW'_range : ∑ q ∈ Finset.range (p ^ r), W' q = ∑ k ∈ Finset.range (p ^ (r + 1)), W k := by
      have hr1 : Finset.range (p ^ r) = Finset.Ico 0 (p ^ r) := by ext x; simp
      have hr2 : Finset.range (p ^ (r + 1)) = Finset.Ico 0 (p ^ (r + 1)) := by ext x; simp
      rw [hr1, hr2, hW'_sum, zero_mul, ← pow_succ]
    rw [hsplit, hgroup, ih Z' W', hW'_range]
    rw [Finset.sum_range_succ']
    have h0 : ∑ m ∈ Finset.range (p ^ (r + 1 - 0)),
        (Z (m * p ^ 0) - Z ((m / p) * p ^ (0 + 1))) *
          (∑ k ∈ Finset.Ico (m * p ^ 0) ((m + 1) * p ^ 0), W k) =
        ∑ k ∈ Finset.range (p ^ (r + 1)), (Z k - Z ((k / p) * p)) * W k := by
      simp only [Nat.sub_zero, pow_zero, mul_one, zero_add, pow_one]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : Finset.Ico m (m + 1) = {m} := by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [this, Finset.sum_singleton]
    have hrest : ∑ s ∈ Finset.range r, ∑ m ∈ Finset.range (p ^ (r - s)),
        (Z' (m * p ^ s) - Z' ((m / p) * p ^ (s + 1))) *
          (∑ q ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), W' q) =
        ∑ s ∈ Finset.range r, ∑ m ∈ Finset.range (p ^ (r + 1 - (s + 1))),
          (Z (m * p ^ (s + 1)) - Z ((m / p) * p ^ (s + 1 + 1))) *
            (∑ k ∈ Finset.Ico (m * p ^ (s + 1)) ((m + 1) * p ^ (s + 1)), W k) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsub : r + 1 - (s + 1) = r - s := by omega
      rw [hsub]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hW'_sum]
      simp only [Z', mul_assoc, ← pow_succ]
    rw [h0, hrest]
    simp only [Z', zero_mul]
    ring

/-- Target exponent `eVal p = v_p(54)` (`eVal 2 = 1`, `eVal 3 = 3`, `eVal p = 0` for `p ≥ 5`). -/
def eVal (p : ℕ) : ℕ := if p = 2 then 1 else if p = 3 then 3 else 0

lemma padicValNat_54_eq_eVal {p : ℕ} (hp : p.Prime) : padicValNat p 54 = eVal p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold eVal
  split_ifs with h2 h3
  · subst h2
    have h1 : 54 = 2 ^ 1 * 27 := by norm_num
    rw [h1, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 27)]
  · subst h3
    have h1 : 54 = 3 ^ 3 * 2 := by norm_num
    rw [h1, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  · apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have h54 : 54 = 2 * 3 ^ 3 := by norm_num
    rw [h54] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))

/-- Core Legendre inequality: for `r < p`, `7*k*p < u ≤ 7*(k*p + r)`, and `1 ≤ e ≤ v_p(u)`,
    the `e`-th Legendre term of `a(k*p + r)` is at least `1`. -/
lemma legendre_term_ge_one {p k r u e : ℕ} (hp : p.Prime) (hr : r < p)
    (hu1 : 7 * k * p < u) (hu2 : u ≤ 7 * (k * p + r)) (he1 : 1 ≤ e) (he2 : p ^ e ∣ u) :
    1 ≤ 7 * (k * p + r) / p ^ e - 7 * ((k * p + r) / p ^ e) := by
  rcases he2 with ⟨w, hw⟩
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_split : p ^ e = p * p ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hdiv_kp : (k * p + r) / p ^ e = k / p ^ (e - 1) := by
    rw [hpe_split, ← Nat.div_div_eq_div_mul, mul_comm k p, Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt hr, add_zero]
  have hlt : 7 * ((k * p + r) / p ^ e) < w := by
    rw [hdiv_kp]
    have h1 : 7 * (k / p ^ (e - 1)) * p ^ e ≤ 7 * k * p := by
      calc 7 * (k / p ^ (e - 1)) * p ^ e
          = 7 * (k / p ^ (e - 1) * p ^ (e - 1)) * p := by rw [hpe_split]; ring
        _ ≤ 7 * k * p := by
          have := Nat.div_mul_le_self k (p ^ (e - 1))
          exact Nat.mul_le_mul_right p (Nat.mul_le_mul_left 7 this)
    have h2 : 7 * (k / p ^ (e - 1)) * p ^ e < w * p ^ e := by
      rw [mul_comm w (p ^ e), ← hw]; omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hle : w ≤ 7 * (k * p + r) / p ^ e :=
    (Nat.le_div_iff_mul_le hpe_pos).mpr (by rw [mul_comm w (p ^ e), ← hw]; exact hu2)
  omega

/-- General valuation bound: `v_p(u) ≤ v_p(a(k*p + r))` for `r < p` and `7*k*p < u ≤ 7*(k*p + r)`. -/
lemma padicValNat_a_ge_of_u {p k r u : ℕ} (hp : p.Prime) (hr : r < p)
    (hu1 : 7 * k * p < u) (hu2 : u ≤ 7 * (k * p + r)) :
    padicValNat p u ≤ padicValNat p (a (k * p + r)) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p u
  set b := 7 * (k * p + r) + 1
  have hb : 7 * (k * p + r) < p ^ b := lt_pow_succ_of_prime hp
  rw [padicValNat_a_eq_sum hp hb (by omega)]
  have hv_lt : v < b := by
    have h1 : p ^ v ≤ u := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : v < p ^ v := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le v)
    omega
  have hsub : Finset.Ico 1 (v + 1) ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (by omega)
  calc v = ∑ _e ∈ Finset.Ico 1 (v + 1), 1 := by simp
    _ ≤ ∑ e ∈ Finset.Ico 1 (v + 1), (7 * (k * p + r) / p ^ e - 7 * ((k * p + r) / p ^ e)) := by
      refine Finset.sum_le_sum fun e he => ?_
      simp only [Finset.mem_Ico] at he
      exact legendre_term_ge_one hp hr hu1 hu2 he.1 (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)
    _ ≤ ∑ e ∈ Finset.Ico 1 b, (7 * (k * p + r) / p ^ e - 7 * ((k * p + r) / p ^ e)) :=
      Finset.sum_le_sum_of_subset hsub

/-- Extra `2`-adic valuation for `r = 1`: `v_2(14k + u) + 2 ≤ v_2(a(2k + 1))` for `1 ≤ u ≤ 7`. -/
lemma padicValNat_a_two_tail {k u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 7) :
    padicValNat 2 (14 * k + u) + 2 ≤ padicValNat 2 (a (k * 2 + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 (14 * k + u)
  set b := 7 * (k * 2 + 1) + 1
  have hb : 7 * (k * 2 + 1) < 2 ^ b := lt_pow_succ_of_prime Nat.prime_two
  rw [padicValNat_a_eq_sum Nat.prime_two hb (by omega)]
  have he1_val : 7 * (k * 2 + 1) / 2 ^ 1 - 7 * ((k * 2 + 1) / 2 ^ 1) = 3 := by omega
  by_cases hv0 : v = 0
  · rw [hv0, zero_add]
    have hmem : 1 ∈ Finset.Ico 1 b := by simp only [Finset.mem_Ico]; omega
    have hle := Finset.single_le_sum (f := fun e => 7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e))
      (fun _ _ => Nat.zero_le _) hmem
    omega
  · have hv_lt : v < b := by
      have h1 : 2 ^ v ≤ 14 * k + u := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : v < 2 ^ v := Nat.lt_two_pow_self
      omega
    have hsub : Finset.Ico 1 (v + 1) ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (by omega)
    have hsplit : Finset.Ico 1 (v + 1) = insert 1 (Finset.Ico 2 (v + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum1 : v + 2 = 3 + ∑ _e ∈ Finset.Ico 2 (v + 1), 1 := by simp; omega
    calc v + 2 = 3 + ∑ _e ∈ Finset.Ico 2 (v + 1), 1 := hsum1
      _ ≤ (7 * (k * 2 + 1) / 2 ^ 1 - 7 * ((k * 2 + 1) / 2 ^ 1)) +
          ∑ e ∈ Finset.Ico 2 (v + 1), (7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e)) := by
        rw [he1_val]
        refine Nat.add_le_add_left (Finset.sum_le_sum fun e he => ?_) 3
        simp only [Finset.mem_Ico] at he
        exact legendre_term_ge_one (k := k) (r := 1) (u := 14 * k + u) Nat.prime_two (by omega)
          (by omega) (by omega) (by omega)
          (dvd_trans (pow_dvd_pow 2 (by omega)) pow_padicValNat_dvd)
      _ = ∑ e ∈ Finset.Ico 1 (v + 1), (7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e)) := by
        rw [hsplit, Finset.sum_insert (by simp)]
      _ ≤ ∑ e ∈ Finset.Ico 1 b, (7 * (k * 2 + 1) / 2 ^ e - 7 * ((k * 2 + 1) / 2 ^ e)) :=
        Finset.sum_le_sum_of_subset hsub

/-- Extra `3`-adic valuation for `r = 2`: `v_3(21k + u) + 3 ≤ v_3(a(3k + 2))` for `1 ≤ u ≤ 14`. -/
lemma padicValNat_a_three_r2 {k u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ 14) :
    padicValNat 3 (21 * k + u) + 3 ≤ padicValNat 3 (a (k * 3 + 2)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set v := padicValNat 3 (21 * k + u)
  set b := 7 * (k * 3 + 2) + 1
  have hb : 7 * (k * 3 + 2) < 3 ^ b := lt_pow_succ_of_prime Nat.prime_three
  rw [padicValNat_a_eq_sum Nat.prime_three hb (by omega)]
  have he1_val : 7 * (k * 3 + 2) / 3 ^ 1 - 7 * ((k * 3 + 2) / 3 ^ 1) = 4 := by omega
  by_cases hv0 : v = 0
  · rw [hv0, zero_add]
    have hmem : 1 ∈ Finset.Ico 1 b := by simp only [Finset.mem_Ico]; omega
    have hle := Finset.single_le_sum (f := fun e => 7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e))
      (fun _ _ => Nat.zero_le _) hmem
    omega
  · have hv_lt : v < b := by
      have h1 : 3 ^ v ≤ 21 * k + u := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : v < 3 ^ v := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) v)
      omega
    have hsub : Finset.Ico 1 (v + 1) ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (by omega)
    have hsplit : Finset.Ico 1 (v + 1) = insert 1 (Finset.Ico 2 (v + 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum1 : v + 3 = 4 + ∑ _e ∈ Finset.Ico 2 (v + 1), 1 := by simp; omega
    calc v + 3 = 4 + ∑ _e ∈ Finset.Ico 2 (v + 1), 1 := hsum1
      _ ≤ (7 * (k * 3 + 2) / 3 ^ 1 - 7 * ((k * 3 + 2) / 3 ^ 1)) +
          ∑ e ∈ Finset.Ico 2 (v + 1), (7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e)) := by
        rw [he1_val]
        refine Nat.add_le_add_left (Finset.sum_le_sum fun e he => ?_) 4
        simp only [Finset.mem_Ico] at he
        exact legendre_term_ge_one (k := k) (r := 2) (u := 21 * k + u) Nat.prime_three (by omega)
          (by omega) (by omega) (by omega)
          (dvd_trans (pow_dvd_pow 3 (by omega)) pow_padicValNat_dvd)
      _ = ∑ e ∈ Finset.Ico 1 (v + 1), (7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e)) := by
        rw [hsplit, Finset.sum_insert (by simp)]
      _ ≤ ∑ e ∈ Finset.Ico 1 b, (7 * (k * 3 + 2) / 3 ^ e - 7 * ((k * 3 + 2) / 3 ^ e)) :=
        Finset.sum_le_sum_of_subset hsub

/-- Extra `3`-adic valuation for `r = 1, k ≥ 1`: `v_3(21k + u) + 3 ≤ v_3(a(3k + 1))` for `1 ≤ u ≤ 7`. -/
lemma padicValNat_a_three_r1 {k u : ℕ} (hk : 1 ≤ k) (hu1 : 1 ≤ u) (hu2 : u ≤ 7) :
    padicValNat 3 (21 * k + u) + 3 ≤ padicValNat 3 (a (k * 3 + 1)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set v := padicValNat 3 (21 * k + u)
  -- First show 4 ≤ v_3(a(3k + 1)) via 2 + v_3(a k) ≤ v_3(a(3k + 1))
  have hge4 : 4 ≤ padicValNat 3 (a (k * 3 + 1)) := by
    set b := 7 * k + 1
    have hb : 7 * k < 3 ^ b := lt_pow_succ_of_prime Nat.prime_three
    have hb' : 7 * (k * 3 + 1) < 3 ^ (b + 2) := by
      have h1 : 3 ^ (b + 2) = 3 ^ b * 9 := by rw [pow_add]; norm_num
      omega
    rw [padicValNat_a_eq_sum Nat.prime_three hb' (by omega)]
    have hshift : Finset.Ico 1 (b + 1) ⊆ Finset.Ico 1 (b + 2) := Finset.Ico_subset_Ico_right (by omega)
    have hpart : Finset.Ico 1 (b + 1) = insert 1 ((Finset.Ico 1 b).image (· + 1)) := by
      ext e; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases he : e = 1
        · left; exact he
        · right; exact ⟨e - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨x, ⟨hx1, hx2⟩, rfl⟩) <;> omega
    have hge_k : 2 + padicValNat 3 (a k) ≤
        ∑ e ∈ Finset.Ico 1 (b + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) := by
      rw [hpart, Finset.sum_insert (by simp), Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega),
          padicValNat_a_eq_sum Nat.prime_three hb (by omega)]
      have he1 : 7 * (k * 3 + 1) / 3 ^ 1 - 7 * ((k * 3 + 1) / 3 ^ 1) = 2 := by omega
      rw [he1]
      refine Nat.add_le_add_left (Finset.sum_le_sum fun e he => ?_) 2
      have hdiv1 : (k * 3 + 1) / 3 ^ (e + 1) = k / 3 ^ e := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm k 3, Nat.mul_add_div (by omega : 0 < 3),
            Nat.div_eq_of_lt (by omega : 1 < 3), add_zero]
      have hdiv7 : 7 * k / 3 ^ e ≤ 7 * (k * 3 + 1) / 3 ^ (e + 1) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : 7 * k ≤ 7 * (k * 3 + 1) / 3 := by omega
        exact Nat.div_le_div_right this
      rw [hdiv1]; omega
    have hk2 : 2 ≤ padicValNat 3 (a k) := padicValNat_a_three_ge hk
    have hsub := Finset.sum_le_sum_of_subset (f := fun e => 7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) hshift
    omega
  by_cases hv1 : v ≤ 1
  · omega
  · -- v ≥ 2, so 9 ∣ 21*k + u, which forces k % 3 ≠ 0!
    have hdvd9 : 9 ∣ 21 * k + u := dvd_trans (by have := pow_dvd_pow 3 (show 2 ≤ v by omega); simpa using this) pow_padicValNat_dvd
    have hk3 : k % 3 ≠ 0 := by
      intro h0
      have h9k : 9 ∣ 21 * k := by
        rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
        exact ⟨7 * t, by ring⟩
      have h9u : 9 ∣ u := (Nat.dvd_add_right h9k).mp hdvd9
      have := Nat.le_of_dvd (by omega) h9u
      omega
    set b := 7 * (k * 3 + 1) + 1
    have hb : 7 * (k * 3 + 1) < 3 ^ b := lt_pow_succ_of_prime Nat.prime_three
    rw [padicValNat_a_eq_sum Nat.prime_three hb (by omega)]
    have hv_lt : v < b := by
      have h1 : 3 ^ v ≤ 21 * k + u := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : v < 3 ^ v := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) v)
      omega
    have he1 : 7 * (k * 3 + 1) / 3 ^ 1 - 7 * ((k * 3 + 1) / 3 ^ 1) = 2 := by omega
    have he2 : 3 ≤ 7 * (k * 3 + 1) / 3 ^ 2 - 7 * ((k * 3 + 1) / 3 ^ 2) := by
      have : k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h <;> omega
    have hsub : Finset.Ico 1 (v + 1) ⊆ Finset.Ico 1 b := Finset.Ico_subset_Ico_right (by omega)
    have hsplit1 : Finset.Ico 1 (v + 1) = insert 1 (insert 2 (Finset.Ico 3 (v + 1))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum1 : v + 3 = 2 + 3 + ∑ _e ∈ Finset.Ico 3 (v + 1), 1 := by simp; omega
    calc v + 3 = 2 + 3 + ∑ _e ∈ Finset.Ico 3 (v + 1), 1 := hsum1
      _ ≤ (7 * (k * 3 + 1) / 3 ^ 1 - 7 * ((k * 3 + 1) / 3 ^ 1)) +
          ((7 * (k * 3 + 1) / 3 ^ 2 - 7 * ((k * 3 + 1) / 3 ^ 2)) +
           ∑ e ∈ Finset.Ico 3 (v + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e))) := by
        rw [he1]
        have htail : ∑ _e ∈ Finset.Ico 3 (v + 1), 1 ≤
            ∑ e ∈ Finset.Ico 3 (v + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) := by
          refine Finset.sum_le_sum fun e he => ?_
          simp only [Finset.mem_Ico] at he
          exact legendre_term_ge_one (k := k) (r := 1) (u := 21 * k + u) Nat.prime_three (by omega)
            (by omega) (by omega) (by omega)
            (dvd_trans (pow_dvd_pow 3 (by omega)) pow_padicValNat_dvd)
        omega
      _ = ∑ e ∈ Finset.Ico 1 (v + 1), (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) := by
        rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      _ ≤ ∑ e ∈ Finset.Ico 1 b, (7 * (k * 3 + 1) / 3 ^ e - 7 * ((k * 3 + 1) / 3 ^ e)) :=
        Finset.sum_le_sum_of_subset hsub

/-- Unified Tail Lemma: for every prime `p`, `k : ℕ`, and `1 ≤ r < p`,
    `a(k*p + r) * ∑_{u=1}^{7r} 1/(7*k*p + u) ∈ p^{eVal p} ℤ_{(p)}`. -/
lemma tail_PMul {p k r : ℕ} (hp : p.Prime) (hr1 : 1 ≤ r) (hr2 : r < p) :
    PMul p (eVal p : ℤ)
      ((a (k * p + r) : ℚ) * ∑ u ∈ Finset.Icc 1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hr : r = 1 := by omega
    subst hr
    rw [Finset.mul_sum]
    refine PMul_sum Nat.prime_two _ _ fun u hu => ?_
    simp only [Finset.mem_Icc] at hu
    have h1 := PMul_mul Nat.prime_two (PMul_of_padicValNat Nat.prime_two (n := a (k * 2 + 1)))
      (PMul_inv_of_padicValNat Nat.prime_two (n := 7 * k * 2 + u) (by omega))
    have h2 : padicValNat 2 (14 * k + u) + 2 ≤ padicValNat 2 (a (k * 2 + 1)) :=
      padicValNat_a_two_tail hu.1 hu.2
    have heq : 7 * k * 2 + u = 14 * k + u := by ring
    rw [← heq] at h2
    exact PMul_mono Nat.prime_two (by simp [eVal]; omega) h1
  · by_cases hp3 : p = 3
    · subst hp3
      have hr : r = 1 ∨ r = 2 := by omega
      rcases hr with rfl | rfl
      · by_cases hk0 : k = 0
        · subst hk0
          have hval : (a (0 * 3 + 1) : ℚ) * ∑ u ∈ Finset.Icc 1 (7 * 1), ((7 * 0 * 3 + u : ℕ) : ℚ)⁻¹ =
              (13068 : ℕ) := by
            norm_num [a, Finset.sum_Icc_succ_top]
          rw [hval]
          exact PMul_mono Nat.prime_three (by simp [eVal])
            (PMul_of_dvd_nat Nat.prime_three (by decide : 3 ^ 3 ∣ 13068))
        · rw [Finset.mul_sum]
          refine PMul_sum Nat.prime_three _ _ fun u hu => ?_
          simp only [Finset.mem_Icc] at hu
          have h1 := PMul_mul Nat.prime_three (PMul_of_padicValNat Nat.prime_three (n := a (k * 3 + 1)))
            (PMul_inv_of_padicValNat Nat.prime_three (n := 7 * k * 3 + u) (by omega))
          have h2 := padicValNat_a_three_r1 (by omega : 1 ≤ k) hu.1 hu.2
          have heq : 7 * k * 3 + u = 21 * k + u := by ring
          rw [← heq] at h2
          exact PMul_mono Nat.prime_three (by simp [eVal]; omega) h1
      · rw [Finset.mul_sum]
        refine PMul_sum Nat.prime_three _ _ fun u hu => ?_
        simp only [Finset.mem_Icc] at hu
        have h1 := PMul_mul Nat.prime_three (PMul_of_padicValNat Nat.prime_three (n := a (k * 3 + 2)))
          (PMul_inv_of_padicValNat Nat.prime_three (n := 7 * k * 3 + u) (by omega))
        have h2 := padicValNat_a_three_r2 (k := k) hu.1 hu.2
        have heq : 7 * k * 3 + u = 21 * k + u := by ring
        rw [← heq] at h2
        exact PMul_mono Nat.prime_three (by simp [eVal]; omega) h1
    · have hev : eVal p = 0 := by simp [eVal, hp2, hp3]
      rw [hev, Nat.cast_zero, Finset.mul_sum]
      refine PMul_sum hp _ _ fun u hu => ?_
      simp only [Finset.mem_Icc] at hu
      have h1 := PMul_mul hp (PMul_of_padicValNat hp (n := a (k * p + r)))
        (PMul_inv_of_padicValNat hp (n := 7 * k * p + u) (by omega))
      have h2 := padicValNat_a_ge_of_u (k := k) (r := r) (u := 7 * k * p + u) hp hr2 (by omega) (by nlinarith)
      exact PMul_mono hp (by omega) h1

/-- Helper: difference of harmonic numbers as an `Icc` sum. -/
lemma harmonic_sub_eq_sum {M N : ℕ} (hMN : M ≤ N) :
    harmonic N - harmonic M = ∑ u ∈ Finset.Icc 1 (N - M), ((M + u : ℕ) : ℚ)⁻¹ := by
  have hharm : ∀ K : ℕ, harmonic K = ∑ u ∈ Finset.Icc 1 K, (u : ℚ)⁻¹ := by
    intro K
    induction K with
    | zero => simp [harmonic]
    | succ K ih =>
      rw [harmonic_succ, ih]
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hharm N, hharm M]
  have hunion : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Icc (M + 1) N := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_nbij (fun x => x - M) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
    dsimp only at heq; omega
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_Icc] at hu
    refine ⟨M + u, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    congr 1; exact_mod_cast (Nat.add_sub_of_le (by omega : M ≤ x)).symm

/-- Harmonic Lemma B: for every prime `p`, `s, m : ℕ`,
    `a(m) * (H_{7*m*p^s} - H_{7*(m/p)*p^{s+1}}) ∈ p^{eVal p - s} ℤ_{(p)}`. -/
lemma harmonic_block_PMul {p : ℕ} (hp : p.Prime) (s m : ℕ) :
    PMul p ((eVal p : ℤ) - (s : ℤ))
      ((a m : ℚ) * (harmonic (7 * m * p ^ s) - harmonic (7 * (m / p) * p ^ (s + 1)))) := by
  set k := m / p
  set r := m % p
  have hm_eq : m = k * p + r := by rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < p := Nat.mod_lt m hp.pos
  by_cases hr0 : r = 0
  · have h1 : 7 * m * p ^ s = 7 * k * p ^ (s + 1) := by rw [hm_eq, hr0, add_zero, pow_succ']; ring
    rw [h1, sub_self, mul_zero]
    exact PMul_zero p _ hp
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hle : 7 * k * p ^ (s + 1) ≤ 7 * m * p ^ s := by
      rw [hm_eq, pow_succ']; nlinarith [pow_pos hp.pos s]
    have hsub_eq : 7 * m * p ^ s - 7 * k * p ^ (s + 1) = 7 * r * p ^ s := by
      have : 7 * m * p ^ s = 7 * k * p ^ (s + 1) + 7 * r * p ^ s := by rw [hm_eq, pow_succ']; ring
      omega
    rw [harmonic_sub_eq_sum hle, hsub_eq]
    -- Split sum into p^s ∣ ε and ¬ p^s ∣ ε
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ε => p ^ s ∣ ε), mul_add]
    apply PMul_add hp
    · -- Part 1: p^s ∣ ε, write ε = u * p^s
      have hpart1 : ∑ ε ∈ (Finset.Icc 1 (7 * r * p ^ s)).filter (fun ε => p ^ s ∣ ε),
          ((7 * k * p ^ (s + 1) + ε : ℕ) : ℚ)⁻¹ =
          ((p : ℚ) ^ s)⁻¹ * ∑ u ∈ Finset.Icc 1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun ε => ε / p ^ s) ?_ ?_ ?_ ?_
        · intro ε hε
          simp only [Finset.mem_filter, Finset.mem_Icc] at hε ⊢
          rcases hε.2 with ⟨u, rfl⟩
          rw [Nat.mul_div_cancel_left u (pow_pos hp.pos s)]
          have hu1 : 1 ≤ u := by
            by_contra h0; have : u = 0 := by omega
            rw [this, mul_zero] at hε; omega
          have hu2 : u ≤ 7 * r := by
            have := hε.1.2
            have : p ^ s * u ≤ p ^ s * (7 * r) := by linarith
            exact Nat.le_of_mul_le_mul_left this (pow_pos hp.pos s)
          exact ⟨hu1, hu2⟩
        · intro ε₁ hε₁ ε₂ hε₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hε₁ hε₂
          rcases hε₁.2 with ⟨u₁, rfl⟩
          rcases hε₂.2 with ⟨u₂, rfl⟩
          dsimp only at heq
          rw [Nat.mul_div_cancel_left u₁ (pow_pos hp.pos s),
              Nat.mul_div_cancel_left u₂ (pow_pos hp.pos s)] at heq
          rw [heq]
        · intro u hu
          simp only [Finset.mem_coe, Finset.mem_Icc] at hu
          refine ⟨p ^ s * u, ?_, by dsimp only; exact Nat.mul_div_cancel_left u (pow_pos hp.pos s)⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          have hps : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
          exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨u, rfl⟩⟩
        · intro ε hε
          simp only [Finset.mem_filter, Finset.mem_Icc] at hε
          rcases hε.2 with ⟨u, rfl⟩
          rw [Nat.mul_div_cancel_left u (pow_pos hp.pos s)]
          have hfactor : 7 * k * p ^ (s + 1) + p ^ s * u = p ^ s * (7 * k * p + u) := by
            rw [pow_succ']; ring
          rw [hfactor, Nat.cast_mul, Nat.cast_pow, mul_inv]
      rw [hpart1, ← mul_assoc, mul_comm (a m : ℚ), mul_assoc, hm_eq]
      have hps_inv : PMul p (-(s : ℤ)) (((p : ℚ) ^ s)⁻¹) := by
        refine ⟨1, 1, one_ne_zero, by simpa using hp.not_dvd_one, ?_⟩
        rw [zpow_neg, zpow_natCast]; simp
      have ht := PMul_mul hp hps_inv (tail_PMul (k := k) hp hr1 hr_lt)
      exact PMul_mono hp (by omega) ht
    · -- Part 2: ¬ p^s ∣ ε, so v_p(7*k*p^(s+1) + ε) < s
      rw [Finset.mul_sum]
      refine PMul_sum hp _ _ fun ε hε => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hε
      have : Fact p.Prime := ⟨hp⟩
      have hv_lt : padicValNat p (7 * k * p ^ (s + 1) + ε) < s := by
        by_contra hge
        push Not at hge
        have hdvd1 : p ^ s ∣ 7 * k * p ^ (s + 1) + ε :=
          dvd_trans (pow_dvd_pow p hge) pow_padicValNat_dvd
        have hdvd2 : p ^ s ∣ 7 * k * p ^ (s + 1) :=
          dvd_mul_of_dvd_right (pow_dvd_pow p (Nat.le_succ s)) _
        exact hε.2 ((Nat.dvd_add_right hdvd2).mp hdvd1)
      have hm1 : 1 ≤ m := by rw [hm_eq]; omega
      have hva : eVal p ≤ padicValNat p (a m) + 1 := by
        unfold eVal
        split_ifs with h2 h3
        · subst h2; have := padicValNat_a_two_ge hm1; omega
        · subst h3; have := padicValNat_a_three_ge hm1; omega
        · omega
      have h1 := PMul_mul hp (PMul_of_padicValNat hp (n := a m))
        (PMul_inv_of_padicValNat hp (n := 7 * k * p ^ (s + 1) + ε) (by omega))
      exact PMul_mono hp (by omega) h1

/-- `p`-free harmonic sum `H_{N}^{(p)}`. -/
def harmonicPFree (p N : ℕ) : ℚ :=
  ∑ u ∈ (Finset.Icc 1 N).filter (fun u => ¬ p ∣ u), (u : ℚ)⁻¹

lemma harmonic_eq_pFree_add (p N : ℕ) (hp : 0 < p) :
    harmonic N = harmonicPFree p N + (p : ℚ)⁻¹ * harmonic (N / p) := by
  have hharm : ∀ K : ℕ, harmonic K = ∑ u ∈ Finset.Icc 1 K, (u : ℚ)⁻¹ := by
    intro K
    induction K with
    | zero => simp [harmonic]
    | succ K ih =>
      rw [harmonic_succ, ih]
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hharm N, hharm (N / p), harmonicPFree,
      ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun u => ¬ p ∣ u)]
  congr 1
  simp only [not_not, Finset.mul_sum]
  refine Finset.sum_nbij (fun u => u / p) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    rcases hu.2 with ⟨v, rfl⟩
    rw [Nat.mul_div_cancel_left v hp]
    have hv1 : 1 ≤ v := by
      by_contra h0; have : v = 0 := by omega
      rw [this, mul_zero] at hu; omega
    have hv2 : v ≤ N / p := (Nat.le_div_iff_mul_le hp).mpr (by linarith [hu.1.2])
    exact ⟨hv1, hv2⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
    rcases hu₁.2 with ⟨v₁, rfl⟩
    rcases hu₂.2 with ⟨v₂, rfl⟩
    dsimp only at heq
    rw [Nat.mul_div_cancel_left v₁ hp, Nat.mul_div_cancel_left v₂ hp] at heq
    rw [heq]
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_Icc] at hv
    refine ⟨p * v, ?_, by dsimp only; exact Nat.mul_div_cancel_left v hp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    have hv2 : p * v ≤ N := by
      have := (Nat.le_div_iff_mul_le hp).mp hv.2
      linarith
    exact ⟨⟨by nlinarith, hv2⟩, ⟨v, rfl⟩⟩
  · intro u hu
    simp only [Finset.mem_filter] at hu
    rcases hu.2 with ⟨v, rfl⟩
    rw [Nat.mul_div_cancel_left v hp, Nat.cast_mul, mul_inv]

lemma harmonicPFree_PMul_zero {p N : ℕ} (hp : p.Prime) :
    PMul p 0 (harmonicPFree p N) := by
  unfold harmonicPFree
  refine PMul_sum hp _ _ fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu
  have : ((u : ℚ)⁻¹) = (1 : ℚ) / (u : ℚ) := by ring
  rw [this]
  exact PMul_div_nat_of_not_dvd hp (PMul_one p hp) (by omega) hu.2

/-- For `p = 3`, `H_{3*N}^{(3)} ∈ 3 ℤ_{(3)}` (by pairing `3t+1` and `3t+2`). -/
lemma harmonicPFree_three_PMul_one (N : ℕ) : PMul 3 1 (harmonicPFree 3 (3 * N)) := by
  induction N with
  | zero => simp [harmonicPFree]; exact PMul_zero 3 1 Nat.prime_three
  | succ N ih =>
    unfold harmonicPFree at ih ⊢
    have hset : (Finset.Icc 1 (3 * (N + 1))).filter (fun u => ¬ 3 ∣ u) =
        insert (3 * N + 2) (insert (3 * N + 1) ((Finset.Icc 1 (3 * N)).filter (fun u => ¬ 3 ∣ u))) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]
    have hpair : ((3 * N + 2 : ℕ) : ℚ)⁻¹ + ((3 * N + 1 : ℕ) : ℚ)⁻¹ =
        ((3 * (2 * N + 1) : ℕ) : ℚ) / (((3 * N + 1) * (3 * N + 2) : ℕ) : ℚ) := by
      have h1 : ((3 * N + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((3 * N + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [h1, h2]; ring
    rw [← add_assoc, hpair]
    apply PMul_add Nat.prime_three _ ih
    refine PMul_div_nat_of_not_dvd Nat.prime_three
      (PMul_of_dvd_nat (k := 1) Nat.prime_three ⟨2 * N + 1, by ring⟩)
      (mul_ne_zero (by omega) (by omega)) ?_
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with ⟨t, ht⟩ | ⟨t, ht⟩ <;> omega

/-! ## Section 7: Wronskian congruence, `Integral 7 54`, and main disproof -/

lemma coeff_A7 (j : ℕ) : PowerSeries.coeff j (OMA.S_oeis_a131657.A 7) = (a j : ℚ) := by
  simp [OMA.S_oeis_a131657.A, a_cast]

lemma coeff_B7 (j : ℕ) :
    PowerSeries.coeff j (OMA.S_oeis_a131657.B 7) = (a j : ℚ) * harmonic (7 * j) := by
  simp [OMA.S_oeis_a131657.B, a_cast]

lemma wronskian_PMul_7_54 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    PMul p (1 + (padicValNat p 54 : ℤ))
      (PowerSeries.coeff n
        (OMA.S_oeis_a131657.A 7 * frob p (OMA.S_oeis_a131657.B 7) -
         PowerSeries.C (p : ℚ) * frob p (OMA.S_oeis_a131657.A 7) * OMA.S_oeis_a131657.B 7)) := by
  rw [padicValNat_54_eq_eVal hp]
  set K := n / p
  set r := n % p
  have hn_eq : n = r + p * K := by rw [add_comm, Nat.div_add_mod]
  have hr_lt : r < p := Nat.mod_lt n hp.pos
  -- Compute coeff n explicitly as ∑ k ∈ range (K + 1), a(r + p*k) * a(K - k) * (H_{7*(K - k)} - p * H_{7*(r + p*k)})
  have hcoeff : PowerSeries.coeff n
      (OMA.S_oeis_a131657.A 7 * frob p (OMA.S_oeis_a131657.B 7) -
       PowerSeries.C (p : ℚ) * frob p (OMA.S_oeis_a131657.A 7) * OMA.S_oeis_a131657.B 7) =
      ∑ k ∈ Finset.range (K + 1),
        (a (r + p * k) : ℚ) * (a (K - k) : ℚ) *
          (harmonic (7 * (K - k)) - (p : ℚ) * harmonic (7 * (r + p * k))) := by
    rw [map_sub, mul_assoc (PowerSeries.C (p : ℚ)), PowerSeries.coeff_C_mul,
        coeff_mul_range, coeff_mul_range]
    have hterm1 : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (OMA.S_oeis_a131657.A 7) *
          PowerSeries.coeff (n - i) (frob p (OMA.S_oeis_a131657.B 7)) =
        ∑ k ∈ Finset.range (K + 1),
          (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * harmonic (7 * (K - k)) := by
      have hfilt : ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (OMA.S_oeis_a131657.A 7) *
            PowerSeries.coeff (n - i) (frob p (OMA.S_oeis_a131657.B 7)) =
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => p ∣ n - i),
            PowerSeries.coeff i (OMA.S_oeis_a131657.A 7) *
              PowerSeries.coeff (n - i) (frob p (OMA.S_oeis_a131657.B 7)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : p ∣ n - i
        · rw [if_pos h]
        · rw [if_neg h, coeff_frob, if_neg h, mul_zero]
      rw [hfilt]
      refine Finset.sum_nbij (fun i => K - (n - i) / p) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        have : K - (n - i) / p ≤ K := Nat.sub_le _ _
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        dsimp only at heq
        rcases hi₁.2 with ⟨j₁, hj₁⟩
        rcases hi₂.2 with ⟨j₂, hj₂⟩
        rw [hj₁, hj₂, Nat.mul_div_cancel_left j₁ hp.pos, Nat.mul_div_cancel_left j₂ hp.pos] at heq
        have hj1_le : j₁ ≤ K := by
          have : p * j₁ ≤ n := by omega
          exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
        have hj2_le : j₂ ≤ K := by
          have : p * j₂ ≤ n := by omega
          exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
        have hj_eq : j₁ = j₂ := by omega
        have hi1_le : i₁ ≤ n := by omega
        have hi2_le : i₂ ≤ n := by omega
        rw [hj_eq] at hj₁; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        have hpk_le : p * k ≤ p * K := Nat.mul_le_mul_left p (by omega)
        have hsub : n - (r + p * k) = p * (K - k) := by
          have : p * (K - k) + (r + p * k) = n := by
            rw [hn_eq, Nat.mul_sub_left_distrib]; omega
          omega
        refine ⟨r + p * k, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          exact ⟨by rw [hn_eq]; omega, ⟨K - k, hsub⟩⟩
        · dsimp only
          rw [hsub, Nat.mul_div_cancel_left (K - k) hp.pos]
          omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi.2 with ⟨j, hj⟩
        have hj_le : j ≤ K := by
          have : p * j ≤ n := by omega
          exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
        have hpj_le : p * j ≤ p * K := Nat.mul_le_mul_left p hj_le
        have hi_eq : i = r + p * (K - j) := by
          have : p * j + (r + p * (K - j)) = n := by
            rw [hn_eq, Nat.mul_sub_left_distrib]; omega
          omega
        rw [hj, coeff_frob, if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left j hp.pos,
            Nat.sub_sub_self hj_le, ← hi_eq, coeff_A7, coeff_B7]
        ring
    have hterm2 : ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (frob p (OMA.S_oeis_a131657.A 7)) *
          PowerSeries.coeff (n - i) (OMA.S_oeis_a131657.B 7) =
        ∑ k ∈ Finset.range (K + 1),
          (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * harmonic (7 * (r + p * k)) := by
      have hfilt : ∑ i ∈ Finset.range (n + 1),
          PowerSeries.coeff i (frob p (OMA.S_oeis_a131657.A 7)) *
            PowerSeries.coeff (n - i) (OMA.S_oeis_a131657.B 7) =
          ∑ i ∈ (Finset.range (n + 1)).filter (fun i => p ∣ i),
            PowerSeries.coeff i (frob p (OMA.S_oeis_a131657.A 7)) *
              PowerSeries.coeff (n - i) (OMA.S_oeis_a131657.B 7) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : p ∣ i
        · rw [if_pos h]
        · rw [if_neg h, coeff_frob, if_neg h, zero_mul]
      rw [hfilt]
      refine Finset.sum_nbij (fun i => K - i / p) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        have : K - i / p ≤ K := Nat.sub_le _ _
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        dsimp only at heq
        rcases hi₁.2 with ⟨j₁, rfl⟩
        rcases hi₂.2 with ⟨j₂, rfl⟩
        rw [Nat.mul_div_cancel_left j₁ hp.pos, Nat.mul_div_cancel_left j₂ hp.pos] at heq
        have hj1_le : j₁ ≤ K := by nlinarith
        have hj2_le : j₂ ≤ K := by nlinarith
        have : j₁ = j₂ := by omega
        rw [this]
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨p * (K - k), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
          have : p * (K - k) ≤ p * K := Nat.mul_le_mul_left p (Nat.sub_le K k)
          exact ⟨by rw [hn_eq]; omega, ⟨K - k, rfl⟩⟩
        · dsimp only
          rw [Nat.mul_div_cancel_left (K - k) hp.pos]
          omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi.2 with ⟨j, rfl⟩
        have hj_le : j ≤ K := by
          have : p * j ≤ n := by omega
          exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
        have hpj_le : p * j ≤ p * K := Nat.mul_le_mul_left p hj_le
        have hsub : n - p * j = r + p * (K - j) := by
          have : p * j + (r + p * (K - j)) = n := by
            rw [hn_eq, Nat.mul_sub_left_distrib]; omega
          omega
        rw [coeff_frob, if_pos ⟨j, rfl⟩, Nat.mul_div_cancel_left j hp.pos,
            Nat.sub_sub_self hj_le, hsub, coeff_A7, coeff_B7]
        ring
    rw [hterm1, hterm2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcoeff]
  -- Split into Part 1 (harmonic reduction) and Part 2 (Dwork block sum)
  have hsplit : ∑ k ∈ Finset.range (K + 1),
      (a (r + p * k) : ℚ) * (a (K - k) : ℚ) *
        (harmonic (7 * (K - k)) - (p : ℚ) * harmonic (7 * (r + p * k))) =
      (∑ k ∈ Finset.range (K + 1),
        (a (r + p * k) : ℚ) * (a (K - k) : ℚ) *
          (harmonic (7 * k) - (p : ℚ) * harmonic (7 * (r + p * k)))) +
      (∑ k ∈ Finset.range (K + 1),
        (a (r + p * k) : ℚ) * (a (K - k) : ℚ) *
          (harmonic (7 * (K - k)) - harmonic (7 * k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  apply PMul_add hp
  · -- Part 1: term-by-term PMul p (1 + eVal p)
    refine PMul_sum hp _ _ fun k _ => ?_
    have hhp : (p : ℚ) * harmonic (7 * (r + p * k)) - harmonic (7 * k) =
        (p : ℚ) * (harmonicPFree p (7 * k * p) +
          ∑ u ∈ Finset.Icc 1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹) := by
      have hle : 7 * k * p ≤ 7 * (r + p * k) := by nlinarith
      have hsub : 7 * (r + p * k) - 7 * k * p = 7 * r := by
        have : 7 * (r + p * k) = 7 * k * p + 7 * r := by ring
        omega
      have h1 : harmonic (7 * (r + p * k)) =
          harmonic (7 * k * p) + ∑ u ∈ Finset.Icc 1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹ := by
        have := harmonic_sub_eq_sum hle
        rw [hsub] at this; linarith
      have h2 := harmonic_eq_pFree_add p (7 * k * p) hp.pos
      rw [Nat.mul_div_cancel (7 * k) hp.pos] at h2
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [h1, h2]
      field_simp [hp0]; ring
    have hre : (a (r + p * k) : ℚ) * (a (K - k) : ℚ) *
        (harmonic (7 * k) - (p : ℚ) * harmonic (7 * (r + p * k))) =
        -(p : ℚ) * ((a (K - k) : ℚ) *
          ((a (r + p * k) : ℚ) * harmonicPFree p (7 * k * p) +
           (a (r + p * k) : ℚ) * ∑ u ∈ Finset.Icc 1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹)) := by
      have : harmonic (7 * k) - (p : ℚ) * harmonic (7 * (r + p * k)) =
          -((p : ℚ) * harmonic (7 * (r + p * k)) - harmonic (7 * k)) := by ring
      rw [this, hhp]; ring
    rw [hre, neg_mul]
    apply PMul_neg
    rw [add_comm 1 (eVal p : ℤ), PMul_mul_p_iff hp]
    have hA : PMul p (eVal p : ℤ) ((a (r + p * k) : ℚ) * harmonicPFree p (7 * k * p)) := by
      by_cases hk0 : k = 0
      · subst hk0; simp [harmonicPFree]; exact PMul_zero p _ hp
      · have hpos : 1 ≤ r + p * k := by
          have : 1 ≤ p * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hk0)
          omega
        by_cases hp2 : p = 2
        · subst hp2
          have h1 := PMul_mul Nat.prime_two (PMul_of_padicValNat Nat.prime_two (n := a (r + 2 * k)))
            (harmonicPFree_PMul_zero Nat.prime_two (N := 7 * k * 2))
          have h2 := padicValNat_a_two_ge hpos
          exact PMul_mono (e₁ := (eVal 2 : ℤ)) Nat.prime_two (by simp [eVal]; omega) h1
        · by_cases hp3 : p = 3
          · subst hp3
            have h1 := PMul_mul Nat.prime_three (PMul_of_padicValNat Nat.prime_three (n := a (r + 3 * k)))
              (show PMul 3 1 (harmonicPFree 3 (7 * k * 3)) from by
                rw [mul_comm (7 * k) 3]; exact harmonicPFree_three_PMul_one (7 * k))
            have h2 := padicValNat_a_three_ge hpos
            exact PMul_mono (e₁ := (eVal 3 : ℤ)) Nat.prime_three (by simp [eVal]; omega) h1
          · have hev : eVal p = 0 := by simp [eVal, hp2, hp3]
            rw [hev, Nat.cast_zero]
            simpa using PMul_mul hp (PMul_natCast p hp (a (r + p * k)))
              (harmonicPFree_PMul_zero hp (N := 7 * k * p))
    have hB : PMul p (eVal p : ℤ)
        ((a (r + p * k) : ℚ) * ∑ u ∈ Finset.Icc 1 (7 * r), ((7 * k * p + u : ℕ) : ℚ)⁻¹) := by
      by_cases hr0 : r = 0
      · rw [hr0]; simp; exact PMul_zero p _ hp
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have hcomm : r + p * k = k * p + r := by ring
        rw [hcomm]
        exact tail_PMul hp hr1 hr_lt
    simpa using PMul_mul hp (PMul_natCast p hp (a (K - k))) (PMul_add hp hA hB)
  · -- Part 2: rewrite as ∑ k < p^R, H_{7k} * U p r k K and apply dwork_comb_lemma + dwork_block_congr + harmonic_block_PMul
    have hU_sum : ∑ k ∈ Finset.range (K + 1),
        (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * (harmonic (7 * (K - k)) - harmonic (7 * k)) =
        ∑ k ∈ Finset.range (K + 1), harmonic (7 * k) * U p r k (K : ℤ) := by
      have h1 : ∑ k ∈ Finset.range (K + 1),
          (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * harmonic (7 * (K - k)) =
          ∑ k ∈ Finset.range (K + 1),
          (a (r + p * (K - k)) : ℚ) * (a k : ℚ) * harmonic (7 * k) := by
        refine Finset.sum_nbij (fun k => K - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
          dsimp only at heq; omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨K - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          have hkk : K - (K - k) = k := by omega
          rw [hkk]
      have h2 : ∑ k ∈ Finset.range (K + 1),
          (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * (harmonic (7 * (K - k)) - harmonic (7 * k)) =
          (∑ k ∈ Finset.range (K + 1), (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * harmonic (7 * (K - k))) -
          (∑ k ∈ Finset.range (K + 1), (a (r + p * k) : ℚ) * (a (K - k) : ℚ) * harmonic (7 * k)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h2, h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold U
      rw [dif_pos ⟨Int.natCast_nonneg K, by omega⟩, Int.toNat_natCast]
      ring
    rw [hU_sum]
    set R := K + 1
    have hKR : K < p ^ R := lt_pow_succ_of_prime hp
    have hext : ∑ k ∈ Finset.range (K + 1), harmonic (7 * k) * U p r k (K : ℤ) =
        ∑ k ∈ Finset.range (p ^ R), harmonic (7 * k) * U p r k (K : ℤ) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkn => ?_
      simp only [Finset.mem_range] at hk hkn
      rw [U_eq_zero_of_gt p r k (by omega), mul_zero]
    rw [hext, dwork_comb_lemma hp.pos (fun k => harmonic (7 * k)) (fun k => U p r k (K : ℤ)) R]
    simp only [mul_zero, harmonic_zero, zero_mul, zero_add]
    refine PMul_sum hp _ _ fun s _ => PMul_sum hp _ _ fun m _ => ?_
    have hblock : PMul p ((s + 1 : ℤ) + (padicValNat p (a m) : ℤ))
        (∑ k ∈ Finset.Ico (m * p ^ s) ((m + 1) * p ^ s), U p r k (K : ℤ)) :=
      dwork_block_congr hp hr_lt s m (K : ℤ)
    have hharm := harmonic_block_PMul hp s m
    have hharm_div : PMul p ((eVal p : ℤ) - (s : ℤ) - (padicValNat p (a m) : ℤ))
        (harmonic (7 * (m * p ^ s)) - harmonic (7 * ((m / p) * p ^ (s + 1)))) := by
      have ha_ne : (a m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (a_ne_zero m)
      have h1 := PMul_div_of_padicValNat hp (a_ne_zero m) hharm
      have h2 : (a m : ℚ) * (harmonic (7 * m * p ^ s) - harmonic (7 * (m / p) * p ^ (s + 1))) / (a m : ℚ) =
          harmonic (7 * (m * p ^ s)) - harmonic (7 * ((m / p) * p ^ (s + 1))) := by
        rw [mul_div_cancel_left₀ _ ha_ne, mul_assoc, mul_assoc]
      rwa [h2] at h1
    have hprod := PMul_mul hp hharm_div hblock
    exact PMul_mono hp (by omega) hprod

theorem integral_7_54 : OMA.S_oeis_a131657.Integral 7 54 := by
  apply integral_of_wronskian (by norm_num : (54 : ℕ) ≠ 0)
  · simp [OMA.S_oeis_a131657.A]
  · simp [OMA.S_oeis_a131657.B]
  · intro p hp m
    rw [coeff_A7]
    exact PMul_natCast p hp (a m)
  · intro p hp m
    exact wronskian_PMul_7_54 hp m

end OeisA131657Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131657.main) := by
  intro h
  obtain ⟨k, hk_eq, hk_max⟩ := h 7 (by omega)
  have hxi : OMA.S_oeis_a131657.Xi 7 = 1 / 140 := by
    simp [OMA.S_oeis_a131657.Xi]
  rw [hxi] at hk_eq
  have hk36 : k = 36 := by
    have : (k : ℚ) = 36 := by
      rw [hk_eq]
      norm_num [Nat.factorial]
    exact_mod_cast this
  have h54 : 54 ≤ k := hk_max.2 ⟨by omega, OeisA131657Disproof.integral_7_54⟩
  omega

