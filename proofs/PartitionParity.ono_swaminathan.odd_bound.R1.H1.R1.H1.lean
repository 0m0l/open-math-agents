import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1
import Mathlib

/-!
# Integrality of the Twisted Borcherds Product Recurrence (Ono-Swaminathan Proposition 7)

We prove `OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1.H1`: for every squarefree
natural number `D > 1` with `D % 24 = 23`, there exist integral formal power series
`A, B : PowerSeries ℤ` with `A(0) = 1`, `B(0) = 0` satisfying the coupled logarithmic-derivative
recurrence for `Φ(q) = A(q) + ω B(q)` in `ℤ[ω][[q]]`, where `ω² - ω + (D + 1)/4 = 0`.

The construction works algebraically inside `L = CyclotomicField D ℚ`:
1. Using the primitive `D`-th root of unity `ζ`, the quadratic Gauss sum
   `g = ∑ r : ZMod D, jacobiSym r D * ζ^r` satisfies the twist identity
   `∑ r, jacobiSym r D * ζ^(k*r) = jacobiSym k D * g` and `g^2 = -D`.
2. Setting `ω = (1 + g) / 2`, every algebraic integer `u ∈ L` fixed by all `σ ∈ Gal(L/ℚ)` with
   `σ g = g` lies in `ℤ[ω] ⊂ L`.
3. Consequently the cyclotomic half-products `F_+(X) = ∏_{(r|D)=1} (1 - ζ^r X)` and
   `F_-(X) = ∏_{(r|D)=-1} (1 - ζ^r X)` lie in `ℤ[ω][[X]]` with constant term `1`.
4. The formal infinite product `Φ(q) = ∏_{m ≥ 1} (F_-(q^m) F_+(q^m)⁻¹)^{c(m)}` lies in
   `ℤ[ω][[q]]` and satisfies `q Φ'(q) = Φ(q) · g · ∑_{j ≥ 1} C(j) q^j`, whose coordinates in
   the `ℤ`-basis `{1, ω}` give `A` and `B`.
-/

namespace TwistedBorcherdsIntegrality

open scoped BigOperators Classical

/- Section 1: Formal Euler Derivative, Logarithmic Derivatives, and X^m Shifts -/

section FormalPowerSeries

variable {R : Type*} [CommRing R]

noncomputable def eulerDeriv (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (n : R) * PowerSeries.coeff n f

lemma coeff_eulerDeriv (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (eulerDeriv f) = (n : R) * PowerSeries.coeff n f := by
  simp [eulerDeriv]

lemma eulerDeriv_one : eulerDeriv (1 : PowerSeries R) = 0 := by
  ext n
  cases n with
  | zero => simp [coeff_eulerDeriv]
  | succ n => simp [coeff_eulerDeriv, PowerSeries.coeff_one]

lemma eulerDeriv_mul (f g : PowerSeries R) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  ext n
  simp only [coeff_eulerDeriv, map_add, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hcast : (n : R) = (p.1 : R) + (p.2 : R) := by rw [← hsum, Nat.cast_add]
  rw [hcast]
  ring

def HasLogDeriv (f h : PowerSeries R) : Prop :=
  eulerDeriv f = f * h

lemma hasLogDeriv_one : HasLogDeriv (1 : PowerSeries R) 0 := by
  simp [HasLogDeriv, eulerDeriv_one]

lemma hasLogDeriv_mul {f₁ f₂ h₁ h₂ : PowerSeries R}
    (hf₁ : HasLogDeriv f₁ h₁) (hf₂ : HasLogDeriv f₂ h₂) :
    HasLogDeriv (f₁ * f₂) (h₁ + h₂) := by
  unfold HasLogDeriv at *
  rw [eulerDeriv_mul, hf₁, hf₂]
  ring

lemma hasLogDeriv_pow {f h : PowerSeries R} (hf : HasLogDeriv f h) (k : ℕ) :
    HasLogDeriv (f ^ k) ((k : R) • h) := by
  induction k with
  | zero =>
    simpa [HasLogDeriv] using hasLogDeriv_one (R := R)
  | succ k ih =>
    rw [pow_succ]
    have hmul := hasLogDeriv_mul ih hf
    have heq : (k : R) • h + h = ((k + 1 : ℕ) : R) • h := by
      ext n
      simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rwa [heq] at hmul

lemma hasLogDeriv_inv {f g h : PowerSeries R} (hfg : f * g = 1) (hf : HasLogDeriv f h) :
    HasLogDeriv g (-h) := by
  unfold HasLogDeriv at *
  have h0 : eulerDeriv (f * g) = 0 := by rw [hfg, eulerDeriv_one]
  rw [eulerDeriv_mul, hf] at h0
  have h1 : g * (f * h * g + f * eulerDeriv g) = 0 := by rw [h0, mul_zero]
  have hgf : g * f = 1 := by rw [mul_comm, hfg]
  have h2 : g * (f * h * g) = h * g := by
    calc
      g * (f * h * g) = (g * f) * (h * g) := by ring
      _ = h * g := by rw [hgf, one_mul]
  have h3 : g * (f * eulerDeriv g) = eulerDeriv g := by
    calc
      g * (f * eulerDeriv g) = (g * f) * eulerDeriv g := by ring
      _ = eulerDeriv g := by rw [hgf, one_mul]
  rw [mul_add, h2, h3] at h1
  calc
    eulerDeriv g = -(h * g) := eq_neg_of_add_eq_zero_right h1
    _ = g * (-h) := by ring

lemma hasLogDeriv_prod {ι : Type*} (s : Finset ι) (f h : ι → PowerSeries R)
    (hf : ∀ i ∈ s, HasLogDeriv (f i) (h i)) :
    HasLogDeriv (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasLogDeriv_one (R := R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasLogDeriv_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

noncomputable def linFactor (m : ℕ) (α : R) : PowerSeries R :=
  PowerSeries.mk fun n => if n = 0 then 1 else if n = m then -α else 0

noncomputable def logLinFactor (m : ℕ) (α : R) : PowerSeries R :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ m ∣ n then -((m : R) * α ^ (n / m)) else 0

lemma constantCoeff_linFactor {m : ℕ} (α : R) :
    PowerSeries.constantCoeff (linFactor m α) = 1 := by
  simp [linFactor]

lemma map_linFactor {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (α : R) :
    PowerSeries.map φ (linFactor m α) = linFactor m (φ α) := by
  ext n
  simp only [PowerSeries.coeff_map, linFactor, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma hasLogDeriv_linFactor {m : ℕ} (hm : 0 < m) (α : R) :
    HasLogDeriv (linFactor m α) (logLinFactor m α) := by
  unfold HasLogDeriv
  ext n
  rw [coeff_eulerDeriv, PowerSeries.coeff_mul]
  have hsum :
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (linFactor m α) * PowerSeries.coeff p.2 (logLinFactor m α) =
      PowerSeries.coeff n (logLinFactor m α) +
        if m ≤ n then (-α) * PowerSeries.coeff (n - m) (logLinFactor m α) else 0 := by
    have h0mem : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    have hsplit :
        ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          p ≠ (0, n) → p ≠ (m, n - m) →
            PowerSeries.coeff p.1 (linFactor m α) * PowerSeries.coeff p.2 (logLinFactor m α) = 0 := by
      intro p hp hp0 hpm
      have hp1 : p.1 ≠ 0 := by
        intro h0
        apply hp0
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        ext <;> dsimp <;> omega
      have hp2 : p.1 ≠ m := by
        intro h1
        apply hpm
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        ext <;> dsimp <;> omega
      simp [linFactor, hp1, hp2]
    by_cases hmn : m ≤ n
    · have hmmem : (m, n - m) ∈ Finset.HasAntidiagonal.antidiagonal n := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      have hne : (0, n) ≠ (m, n - m) := by
        intro h
        have := congrArg Prod.fst h
        dsimp at this
        omega
      rw [Finset.sum_eq_add (0, n) (m, n - m) hne
          (fun p hp hne' => hsplit p hp hne'.1 hne'.2)
          (fun h => (h h0mem).elim) (fun h => (h hmmem).elim)]
      simp [linFactor, hm.ne', hmn]
    · rw [Finset.sum_eq_single (0, n)]
      · simp [linFactor, hmn]
      · intro p hp hp0
        apply hsplit p hp hp0
        intro hpm
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have h1 : p.1 = m := congrArg Prod.fst hpm
        omega
      · intro h
        exact (h h0mem).elim
  rw [hsum]
  by_cases hn0 : n = 0
  · subst hn0
    have hnm : ¬ m ≤ 0 := by omega
    simp [linFactor, logLinFactor, hnm]
  · by_cases hnm : n = m
    · subst hnm
      simp [linFactor, logLinFactor, hm.ne', Nat.div_self hm]
    · by_cases hmn : m ≤ n
      · have hsub_ne : n - m ≠ 0 := by omega
        have hdiv_iff : m ∣ n - m ↔ m ∣ n := by
          constructor
          · intro h
            have h1 := Nat.dvd_add h (dvd_refl m)
            rwa [Nat.sub_add_cancel hmn] at h1
          · intro h
            exact Nat.dvd_sub h (dvd_refl m)
        by_cases hdvd : m ∣ n
        · have hdvd' : m ∣ n - m := hdiv_iff.mpr hdvd
          have hq : n / m = (n - m) / m + 1 := by
            rcases hdvd with ⟨k, rfl⟩
            have hk : 1 ≤ k := by
              by_contra hk0
              have : k = 0 := by omega
              subst this; simp at hn0
            have hsub : m * k - m = m * (k - 1) := by
              cases k with
              | zero => omega
              | succ k' => simp [Nat.mul_succ]
            rw [hsub, Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm]
            omega
          simp only [linFactor, logLinFactor, PowerSeries.coeff_mk, hn0, hnm, hmn, hdvd, hdvd',
            hsub_ne, ↓reduceIte, ne_eq, not_false_eq_true, and_self, mul_zero]
          rw [hq, pow_succ]
          ring
        · have hdvd' : ¬ m ∣ n - m := fun h => hdvd (hdiv_iff.mp h)
          simp [linFactor, logLinFactor, hn0, hnm, hmn, hdvd, hdvd']
      · have hdvd : ¬ m ∣ n := by
          intro h
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h
          omega
        simp [linFactor, logLinFactor, hn0, hnm, hmn, hdvd]

noncomputable def shiftPow (m : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if m ∣ n then PowerSeries.coeff (n / m) f else 0

lemma coeff_shiftPow (m : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (shiftPow m f) = if m ∣ n then PowerSeries.coeff (n / m) f else 0 := by
  simp [shiftPow]

lemma constantCoeff_shiftPow (m : ℕ) (f : PowerSeries R) :
    PowerSeries.constantCoeff (shiftPow m f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_shiftPow]
  simp

lemma shiftPow_one {m : ℕ} (hm : 0 < m) : shiftPow m (1 : PowerSeries R) = 1 := by
  ext n
  rw [coeff_shiftPow]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [show PowerSeries.coeff n (1 : PowerSeries R) = 0 by simp [PowerSeries.coeff_one, hn]]
    split_ifs with h
    · have hdiv0 : n / m ≠ 0 := by
        rcases h with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left _ hm]
        intro hk
        subst hk
        simp at hn
      simp [PowerSeries.coeff_one, hdiv0]
    · rfl

lemma shiftPow_mul {m : ℕ} (hm : 0 < m) (f g : PowerSeries R) :
    shiftPow m (f * g) = shiftPow m f * shiftPow m g := by
  ext n
  rw [coeff_shiftPow]
  rw [PowerSeries.coeff_mul n (shiftPow m f) (shiftPow m g)]
  by_cases hdvd : m ∣ n
  · rw [if_pos hdvd, PowerSeries.coeff_mul]
    rcases hdvd with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left _ hm]
    let emb : ℕ × ℕ → ℕ × ℕ := fun p => (m * p.1, m * p.2)
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : m * p₁.1 = m * p₂.1 := congrArg Prod.fst h
      have h2 : m * p₁.2 = m * p₂.2 := congrArg Prod.snd h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm h1) (Nat.eq_of_mul_eq_mul_left hm h2)
    have hsub : (Finset.HasAntidiagonal.antidiagonal q).image emb ⊆
        Finset.HasAntidiagonal.antidiagonal (m * q) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr ⊢
      dsimp [emb]
      rw [← Nat.mul_add, hr]
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [emb]
      rw [coeff_shiftPow, coeff_shiftPow, if_pos (dvd_mul_right m r.1),
        if_pos (dvd_mul_right m r.2), Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm]
    · intro p hp hpnot
      rw [coeff_shiftPow, coeff_shiftPow]
      by_cases h1 : m ∣ p.1
      · by_cases h2 : m ∣ p.2
        · exfalso
          apply hpnot
          rcases h1 with ⟨a, ha⟩
          rcases h2 with ⟨b, hb⟩
          refine Finset.mem_image.mpr ⟨(a, b), ?_, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
            have : m * (a + b) = m * q := by linarith
            exact Nat.eq_of_mul_eq_mul_left hm this
          · exact Prod.ext ha.symm hb.symm
        · simp [h2]
      · simp [h1]
  · rw [if_neg hdvd]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [coeff_shiftPow, coeff_shiftPow]
    by_cases h1 : m ∣ p.1
    · have h2 : ¬ m ∣ p.2 := by
        intro h2
        apply hdvd
        have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← hsum]
        exact Nat.dvd_add h1 h2
      simp [h2]
    · simp [h1]

lemma shiftPow_prod {ι : Type*} {m : ℕ} (hm : 0 < m) (s : Finset ι) (f : ι → PowerSeries R) :
    shiftPow m (∏ i ∈ s, f i) = ∏ i ∈ s, shiftPow m (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using shiftPow_one (R := R) hm
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, shiftPow_mul hm, ih]

lemma shiftPow_map {S : Type*} [CommRing S] (φ : R →+* S) (m : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (shiftPow m f) = shiftPow m (PowerSeries.map φ f) := by
  ext n
  simp only [PowerSeries.coeff_map, coeff_shiftPow]
  split_ifs <;> simp

lemma shiftPow_linFactor_one {m : ℕ} (hm : 0 < m) (α : R) :
    shiftPow m (linFactor 1 α) = linFactor m α := by
  ext n
  rw [coeff_shiftPow]
  by_cases hn0 : n = 0
  · subst hn0; simp [linFactor]
  · by_cases hnm : n = m
    · subst hnm; simp [linFactor, hm.ne', Nat.div_self hm]
    · simp only [linFactor, PowerSeries.coeff_mk, hn0, hnm, ↓reduceIte]
      split_ifs with hdvd hdiv0 hdiv1
      · rcases hdvd with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left _ hm] at hdiv0
        subst hdiv0
        simp at hn0
      · rcases hdvd with ⟨k, rfl⟩
        rw [Nat.mul_div_cancel_left _ hm] at hdiv1
        subst hdiv1
        simp at hnm
      · rfl
      · rfl

lemma coeff_mul_of_unit_tail {f g : PowerSeries R} {N : ℕ}
    (hg0 : PowerSeries.coeff 0 g = 1)
    (hg : ∀ k, 0 < k → k ≤ N → PowerSeries.coeff k g = 0) :
    ∀ n ≤ N, PowerSeries.coeff n (f * g) = PowerSeries.coeff n f := by
  intro n hn
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [hg0, mul_one]
  · intro p hp hne
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : 0 < p.2 := by
      by_contra h0
      apply hne
      ext <;> dsimp <;> omega
    rw [hg p.2 hp2 (by omega), mul_zero]
  · intro h
    exact (h (by simp)).elim

lemma coeff_pow_of_unit_tail {g : PowerSeries R} {N : ℕ}
    (hg0 : PowerSeries.coeff 0 g = 1)
    (hg : ∀ k, 0 < k → k ≤ N → PowerSeries.coeff k g = 0) (r : ℕ) :
    PowerSeries.coeff 0 (g ^ r) = 1 ∧
      ∀ k, 0 < k → k ≤ N → PowerSeries.coeff k (g ^ r) = 0 := by
  induction r with
  | zero =>
    refine ⟨by simp, fun k hk _ => ?_⟩
    simp [PowerSeries.coeff_one, hk.ne']
  | succ r ih =>
    rw [pow_succ]
    refine ⟨?_, fun k hk hkN => ?_⟩
    · rw [coeff_mul_of_unit_tail hg0 hg 0 (Nat.zero_le N), ih.1]
    · rw [coeff_mul_of_unit_tail hg0 hg k hkN, ih.2 k hk hkN]

end FormalPowerSeries

/- Section 2: Quadratic Gauss Sum in CyclotomicField D ℚ -/

section GaussAndCyclotomic

lemma sum_jacobiSym_prime_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, jacobiSym (x.val : ℤ) p = 0 := by
  have hp : p.Prime := Fact.out
  have hneg1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    have h2le := hp.two_le
    omega
  have hnotinj : ¬ Function.Injective (fun x : (ZMod p)ˣ => x ^ 2) := by
    intro hinj
    have hsq : (-1 : (ZMod p)ˣ) ^ 2 = (1 : (ZMod p)ˣ) ^ 2 := by simp
    have heq := hinj hsq
    exact hneg1 (congrArg Units.val heq)
  have hnotsurj : ¬ Function.Surjective (fun x : (ZMod p)ˣ => x ^ 2) :=
    fun hsurj => hnotinj (Finite.injective_iff_surjective.mpr hsurj)
  simp only [Function.Surjective, not_forall] at hnotsurj
  obtain ⟨u, hu⟩ := hnotsurj
  have hnonsq : ¬ IsSquare (u : ZMod p) := by
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hy
      exact u.ne_zero hy
    exact hu ⟨Units.mk0 y hy0, by ext; simpa [pow_two] using hy.symm⟩
  have hleg : legendreSym p (u.val.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    simpa [ZMod.natCast_zmod_val] using hnonsq
  have hjac : jacobiSym (u.val.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, hleg]
  set S : ℤ := ∑ x : ZMod p, jacobiSym (x.val : ℤ) p
  have hS : S = -S := by
    have hreindex : S = ∑ x : ZMod p, jacobiSym ((MulAction.toPerm u x).val : ℤ) p := by
      simpa [S] using
        (Equiv.sum_comp (MulAction.toPerm u) (fun x : ZMod p => jacobiSym (x.val : ℤ) p)).symm
    have hterm : ∀ x : ZMod p,
        jacobiSym ((MulAction.toPerm u x).val : ℤ) p = - jacobiSym (x.val : ℤ) p := by
      intro x
      change jacobiSym ((u.val * x).val : ℤ) p = - jacobiSym (x.val : ℤ) p
      have hmod : ((u.val * x).val : ℤ) % (p : ℤ) = ((u.val.val : ℤ) * (x.val : ℤ)) % (p : ℤ) := by
        rw [ZMod.val_mul]
        norm_cast
        exact Nat.mod_mod _ _
      rw [jacobiSym.mod_left _ p, hmod, ← jacobiSym.mod_left _ p, jacobiSym.mul_left, hjac,
        neg_one_mul]
    calc
      S = ∑ x : ZMod p, jacobiSym ((MulAction.toPerm u x).val : ℤ) p := hreindex
      _ = ∑ x : ZMod p, -jacobiSym (x.val : ℤ) p := Finset.sum_congr rfl fun x _ => hterm x
      _ = -S := by rw [Finset.sum_neg_distrib]
  omega

lemma exists_twisted_borcherds_pair_aux (D : ℕ) (hD_gt : 1 < D) (hD_sq : Squarefree D)
    (hD24 : D % 24 = 23) (c : ℕ → ℕ)
    (L : Type) [Field L] [CharZero L] [Algebra ℚ L] [IsCyclotomicExtension {D} ℚ L] :
    let w : ℤ := ((D + 1) / 4 : ℕ)
    let C (j : ℕ) : ℤ := ∑ m ∈ j.divisors, (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D * (c m : ℤ)
    ∃ A B : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 ∧
      PowerSeries.constantCoeff B = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n A =
          ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j) ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n B =
          ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j) := by
  intro w C
  have hD_pos : 0 < D := by omega
  have hD_ne : D ≠ 0 := by omega
  have : NeZero D := ⟨hD_ne⟩
  have hD_odd : Odd D := ⟨D / 2, by omega⟩
  have hD_mod4 : D % 4 = 3 := by omega
  have hw_eq : 4 * w = (D : ℤ) + 1 := by
    dsimp [w]
    omega
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {D} ℚ L
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {D} ℚ L
  let ζ : L := IsCyclotomicExtension.zeta D ℚ L
  have hζ : IsPrimitiveRoot ζ D := IsCyclotomicExtension.zeta_spec D ℚ L
  have hirr : Irreducible (Polynomial.cyclotomic D ℚ) := Polynomial.cyclotomic.irreducible_rat hD_pos
  let autEquiv : (L ≃ₐ[ℚ] L) ≃* (ZMod D)ˣ := IsCyclotomicExtension.autEquivPow L hirr
  let zpowMod : ZMod D → L := fun r => ζ ^ r.val
  have hzpow_pow : ∀ k : ℕ, ζ ^ k = zpowMod (k : ZMod D) := by
    intro k
    dsimp [zpowMod]
    rw [ZMod.val_natCast, ← Nat.div_add_mod k D, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    simp
  have hzpow_zero : zpowMod 0 = 1 := by simp [zpowMod]
  have hzpow_add : ∀ a b : ZMod D, zpowMod (a + b) = zpowMod a * zpowMod b := by
    intro a b
    have h1 : (a + b : ZMod D) = ((a.val + b.val : ℕ) : ZMod D) := by
      simp
    rw [h1, ← hzpow_pow (a.val + b.val), pow_add]
  have hzpow_natMul : ∀ (k : ℕ) (r : ZMod D), zpowMod ((k : ZMod D) * r) = (zpowMod r) ^ k := by
    intro k r
    have h1 : ((k : ZMod D) * r) = ((k * r.val : ℕ) : ZMod D) := by
      simp
    rw [h1, ← hzpow_pow (k * r.val), mul_comm, pow_mul]
  have hzpow_aut : ∀ (σ : L ≃ₐ[ℚ] L) (r : ZMod D),
      σ (zpowMod r) = zpowMod ((autEquiv σ : ZMod D) * r) := by
    intro σ r
    dsimp [zpowMod]
    rw [map_pow]
    have hspec : σ ζ = ζ ^ ((autEquiv σ : ZMod D).val) := by
      have hk := hζ.autToPow_spec ℚ σ
      have hval : (autEquiv σ : ZMod D) = (hζ.autToPow ℚ σ : ZMod D) := rfl
      rw [hval]
      exact hk.symm
    rw [hspec, ← pow_mul, hzpow_pow]
    congr 1
    simp
  let chi : ZMod D → ℤ := fun r => jacobiSym (r.val : ℤ) D
  have hchi_nat : ∀ k : ℕ, chi (k : ZMod D) = jacobiSym (k : ℤ) D := by
    intro k
    dsimp [chi]
    rw [ZMod.val_natCast, jacobiSym.mod_left (k : ℤ) D]
    norm_cast
  have hchi_mul : ∀ a b : ZMod D, chi (a * b) = chi a * chi b := by
    intro a b
    dsimp [chi]
    rw [ZMod.val_mul]
    have hmod : ((a.val * b.val % D : ℕ) : ℤ) = ((a.val : ℤ) * (b.val : ℤ)) % (D : ℤ) := by
      norm_cast
    rw [hmod, ← jacobiSym.mod_left _ D, jacobiSym.mul_left]
  have hchi_one : chi 1 = 1 := by
    simpa using hchi_nat 1
  have hchi_neg_one : chi (-1) = -1 := by
    have hneg : ((-1 : ZMod D).val : ℤ) % (D : ℤ) = (-1 : ℤ) % (D : ℤ) := by
      have hv : (-1 : ZMod D).val = D - 1 := by
        rcases Nat.exists_eq_succ_of_ne_zero hD_ne with ⟨m, rfl⟩
        simp [ZMod.val_neg_one]
      rw [hv]
      have h1 : ((D - 1 : ℕ) : ℤ) = (D : ℤ) + (-1) := by omega
      rw [h1, Int.add_emod_left]
    dsimp [chi]
    rw [jacobiSym.mod_left _ D, hneg, ← jacobiSym.mod_left _ D, jacobiSym.at_neg_one hD_odd]
    have hD4 : (D : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, hD_mod4]
      decide
    rw [hD4]
    decide
  have hchi_neg : ∀ r : ZMod D, chi (-r) = -chi r := by
    intro r
    rw [← neg_one_mul, hchi_mul, hchi_neg_one, neg_one_mul]
  have hchi_unit : ∀ u : (ZMod D)ˣ, chi u = 1 ∨ chi u = -1 := by
    intro u
    have hcop : Nat.Coprime (u : ZMod D).val D := ZMod.val_coe_unit_coprime u
    have hgcd : ((u : ZMod D).val : ℤ).gcd D = 1 := by exact_mod_cast hcop
    exact jacobiSym.eq_one_or_neg_one hgcd
  have hchi_unit_inv : ∀ u : (ZMod D)ˣ, chi (u⁻¹ : (ZMod D)ˣ) = chi u := by
    intro u
    have hmul : chi (u : ZMod D) * chi (u⁻¹ : (ZMod D)ˣ) = 1 := by
      rw [← hchi_mul]
      simpa using hchi_one
    rcases hchi_unit u with h1 | h1 <;> rw [h1] at hmul ⊢ <;> omega
  let g : L := ∑ r : ZMod D, (chi r : L) * zpowMod r
  have hgauss_twist : ∀ k : ℕ,
      ∑ r : ZMod D, (chi r : L) * zpowMod ((k : ZMod D) * r) =
        (jacobiSym (k : ℤ) D : L) * g := by
    intro k
    by_cases hcop : Nat.Coprime k D
    · let u : (ZMod D)ˣ := ZMod.unitOfCoprime k hcop
      have hu : (u : ZMod D) = (k : ZMod D) := by simp [u]
      have hreindex :=
        (Equiv.sum_comp (MulAction.toPerm (u⁻¹ : (ZMod D)ˣ))
          (fun r : ZMod D => (chi r : L) * zpowMod ((k : ZMod D) * r))).symm
      rw [hreindex]
      have hterm : ∀ r : ZMod D,
          (chi ((MulAction.toPerm (u⁻¹ : (ZMod D)ˣ)) r) : L) *
            zpowMod ((k : ZMod D) * ((MulAction.toPerm (u⁻¹ : (ZMod D)ˣ)) r)) =
            (jacobiSym (k : ℤ) D : L) * ((chi r : L) * zpowMod r) := by
        intro r
        change (chi ((u⁻¹ : (ZMod D)ˣ).val * r) : L) *
            zpowMod ((k : ZMod D) * ((u⁻¹ : (ZMod D)ˣ).val * r)) = _
        have hmulz : (k : ZMod D) * ((u⁻¹ : (ZMod D)ˣ).val * r) = r := by
          rw [← hu, ← mul_assoc]
          have : (u : ZMod D) * (u⁻¹ : (ZMod D)ˣ).val = 1 := by
            exact_mod_cast Units.mul_inv u
          rw [this, one_mul]
        rw [hmulz, hchi_mul, hchi_unit_inv u, hu, hchi_nat k, Int.cast_mul, mul_assoc]
      simp_rw [hterm]
      rw [← Finset.mul_sum]
    · have hjac0 : jacobiSym (k : ℤ) D = 0 := by
        rw [jacobiSym.eq_zero_iff_not_coprime]
        intro h
        apply hcop
        exact_mod_cast h
      rw [hjac0, Int.cast_zero, zero_mul]
      have hgcd_ne1 : Nat.gcd k D ≠ 1 := hcop
      let p : ℕ := (Nat.gcd k D).minFac
      have hp_prime : p.Prime := Nat.minFac_prime hgcd_ne1
      have hp_dvd_gcd : p ∣ Nat.gcd k D := Nat.minFac_dvd _
      have hp_dvd_k : p ∣ k := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left k D)
      have hp_dvd_D : p ∣ D := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right k D)
      have hp_ne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd_D
        omega
      rcases hp_dvd_D with ⟨D', hD'⟩
      have hcop_pD' : Nat.Coprime p D' := by
        rw [hp_prime.coprime_iff_not_dvd]
        intro hdvd
        have hp2 : p * p ∣ D := by
          rcases hdvd with ⟨q, rfl⟩
          exact ⟨q, by linarith⟩
        exact hp_prime.ne_one (Nat.isUnit_iff.mp (hD_sq p hp2))
      have hD'_ne0 : D' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hD'
        exact hD_ne hD'
      have : Fact p.Prime := ⟨hp_prime⟩
      have : NeZero D' := ⟨hD'_ne0⟩
      let eD : ZMod D ≃+* ZMod (p * D') := ZMod.ringEquivCongr hD'
      let eCRT : ZMod (p * D') ≃+* ZMod p × ZMod D' := ZMod.chineseRemainder hcop_pD'
      let e : ZMod D ≃+* ZMod p × ZMod D' := eD.trans eCRT
      have hreindex :=
        (Equiv.sum_comp e.symm.toEquiv
          (fun r : ZMod D => (chi r : L) * zpowMod ((k : ZMod D) * r))).symm
      rw [hreindex, Fintype.sum_prod_type]
      have hconst_zpow : ∀ (x : ZMod p) (y : ZMod D'),
          (k : ZMod D) * e.symm (x, y) = (k : ZMod D) * e.symm (0, y) := by
        intro x y
        apply e.injective
        have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).mpr hp_dvd_k
        rw [map_mul, map_mul, map_natCast, e.apply_symm_apply, e.apply_symm_apply]
        ext
        · simp [hk0]
        · simp
      have hchi_split : ∀ (x : ZMod p) (y : ZMod D'),
          chi (e.symm (x, y)) = jacobiSym (x.val : ℤ) p * jacobiSym (y.val : ℤ) D' := by
        intro x y
        set r := e.symm (x, y)
        have her : e r = (x, y) := e.apply_symm_apply (x, y)
        have hr_cast : (r.val : ZMod D) = r := ZMod.natCast_zmod_val r
        have he_nat : e (r.val : ZMod D) = ((r.val : ZMod p), (r.val : ZMod D')) := by
          rw [map_natCast]
          rfl
        rw [hr_cast, her] at he_nat
        have hx_eq : (r.val : ZMod p) = x := (Prod.mk.inj he_nat).1.symm
        have hy_eq : (r.val : ZMod D') = y := (Prod.mk.inj he_nat).2.symm
        have hsplit : ∀ m : ℕ, jacobiSym (m : ℤ) D = jacobiSym (m : ℤ) p * jacobiSym (m : ℤ) D' := by
          intro m
          rw [hD']
          exact jacobiSym.mul_right' _ hp_prime.ne_zero hD'_ne0
        change jacobiSym (r.val : ℤ) D = _
        rw [hsplit r.val]
        congr 1
        · have hmod : (r.val : ℤ) % (p : ℤ) = (x.val : ℤ) % (p : ℤ) := by
            have := congrArg ZMod.val hx_eq
            rw [ZMod.val_natCast] at this
            have h1 : (r.val % p : ℕ) = x.val % p := by
              rw [this, Nat.mod_eq_of_lt x.val_lt]
            exact_mod_cast h1
          rw [jacobiSym.mod_left _ p, hmod, ← jacobiSym.mod_left _ p]
        · have hmod : (r.val : ℤ) % (D' : ℤ) = (y.val : ℤ) % (D' : ℤ) := by
            have := congrArg ZMod.val hy_eq
            rw [ZMod.val_natCast] at this
            have h1 : (r.val % D' : ℕ) = y.val % D' := by
              rw [this, Nat.mod_eq_of_lt y.val_lt]
            exact_mod_cast h1
          rw [jacobiSym.mod_left _ D', hmod, ← jacobiSym.mod_left _ D']
      have hfactor :
          ∑ x : ZMod p, ∑ y : ZMod D',
            (chi (e.symm (x, y)) : L) * zpowMod ((k : ZMod D) * e.symm (x, y)) =
          (∑ x : ZMod p, (jacobiSym (x.val : ℤ) p : L)) *
            (∑ y : ZMod D', (jacobiSym (y.val : ℤ) D' : L) * zpowMod ((k : ZMod D) * e.symm (0, y))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hconst_zpow x y, hchi_split x y, Int.cast_mul]
        ring
      change ∑ x : ZMod p, ∑ y : ZMod D',
        (chi (e.symm (x, y)) : L) * zpowMod ((k : ZMod D) * e.symm (x, y)) = 0
      rw [hfactor]
      have hzero : (∑ x : ZMod p, (jacobiSym (x.val : ℤ) p : L)) = 0 := by
        have hz := congrArg (Int.castRingHom L) (sum_jacobiSym_prime_eq_zero (p := p) hp_ne2)
        simpa only [map_sum, map_zero, Int.coe_castRingHom] using hz
      rw [hzero, zero_mul]
  have hgauss_sq : g ^ 2 = -(D : L) := by
    let S : L := ∑ k : ZMod D, (∑ r : ZMod D, (chi r : L) * zpowMod (k * r)) * zpowMod (-k)
    have hS1 : S = -g ^ 2 := by
      have hinner : ∀ k : ZMod D,
          (∑ r : ZMod D, (chi r : L) * zpowMod (k * r)) = (chi k : L) * g := by
        intro k
        have hk : (k.val : ZMod D) = k := ZMod.natCast_zmod_val k
        have ht := hgauss_twist k.val
        simpa [hk, chi] using ht
      have h1 : S = g * ∑ k : ZMod D, (chi k : L) * zpowMod (-k) := by
        dsimp [S]
        simp_rw [hinner]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hneg : ∑ k : ZMod D, (chi k : L) * zpowMod (-k) = -g := by
        have hre :=
          (Equiv.sum_comp (Equiv.neg (ZMod D)) (fun k : ZMod D => (chi k : L) * zpowMod (-k))).symm
        rw [hre]
        dsimp [g]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (chi (-k) : L) * zpowMod (-(-k)) = -((chi k : L) * zpowMod k)
        rw [neg_neg, hchi_neg, Int.cast_neg, neg_mul]
      rw [h1, hneg]
      ring
    have hS2 : S = (D : L) := by
      have hswap : S = ∑ r : ZMod D, (chi r : L) * ∑ k : ZMod D, zpowMod (k * (r - 1)) := by
        have hdist : S = ∑ k : ZMod D, ∑ r : ZMod D, ((chi r : L) * zpowMod (k * r)) * zpowMod (-k) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        rw [hdist, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, ← hzpow_add]
        congr 2
        ring
      rw [hswap, Finset.sum_eq_single (1 : ZMod D)]
      · simp [hchi_one, hzpow_zero, ZMod.card]
      · intro r _ hr1
        have hsub_ne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
        set u : L := zpowMod (r - 1)
        have hu_ne1 : u ≠ 1 := by
          dsimp [u, zpowMod]
          have hne0 : (r - 1).val ≠ 0 := fun h0 =>
            hsub_ne ((ZMod.val_eq_zero _).mp h0)
          exact hζ.pow_ne_one_of_pos_of_lt hne0 (ZMod.val_lt (r - 1))
        have hgeom : ∑ k : ZMod D, zpowMod (k * (r - 1)) = 0 := by
          set T : L := ∑ k : ZMod D, zpowMod (k * (r - 1))
          have huT : u * T = T := by
            dsimp [T]
            rw [Finset.mul_sum]
            have hshift : ∀ k : ZMod D, u * zpowMod (k * (r - 1)) = zpowMod ((k + 1) * (r - 1)) := by
              intro k
              dsimp [u]
              rw [← hzpow_add]
              congr 1
              ring
            simp_rw [hshift]
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod D)) (fun k : ZMod D => zpowMod (k * (r - 1)))
          have hmul0 : (u - 1) * T = 0 := by linear_combination huT
          exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hu_ne1)
        rw [hgeom, mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    linear_combination -(hS1.symm.trans hS2)
  have hg_ne0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hgauss_sq
    have hD0 : (D : L) = 0 := by linear_combination hgauss_sq
    exact hD_ne (Nat.cast_eq_zero.mp hD0)
  have hgalois_g : ∀ σ : L ≃ₐ[ℚ] L, σ g = (chi (autEquiv σ : ZMod D) : L) * g := by
    intro σ
    dsimp [g]
    rw [map_sum]
    have hterm : ∀ r : ZMod D,
        σ ((chi r : L) * zpowMod r) =
          (chi r : L) * zpowMod (((autEquiv σ : ZMod D).val : ZMod D) * r) := by
      intro r
      rw [map_mul, map_intCast, hzpow_aut, ZMod.natCast_zmod_val]
    simp_rw [hterm]
    rw [hgauss_twist (autEquiv σ : ZMod D).val]
  let ω : L := (1 + g) / 2
  have h2ω : 2 * ω - 1 = g := by
    dsimp [ω]; ring
  have hω_sq : ω ^ 2 = ω - (w : L) := by
    have h4w : (4 : L) * (w : L) = (D : L) + 1 := by exact_mod_cast hw_eq
    dsimp [ω]
    linear_combination (hgauss_sq + h4w) / 4
  have hω_lin : ∀ a b : ℚ, (a : L) + (b : L) * ω = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at hab
      exact ⟨hab, rfl⟩
    · exfalso
      have hbL : (b : L) ≠ 0 := Rat.cast_ne_zero.mpr hb
      have hg_rat : g = (((-2 * a - b) / b : ℚ) : L) := by
        have h1 : (b : L) * g = -2 * (a : L) - (b : L) := by
          have h2 : (2 : L) * ((a : L) + (b : L) * ω) = 0 := by rw [hab, mul_zero]
          linear_combination h2 - (b : L) * h2ω
        push_cast
        rw [eq_div_iff hbL]
        linear_combination h1
      have hsq_rat : (((-2 * a - b) / b : ℚ) ^ 2 : L) = (-(D : ℚ) : L) := by
        have h1 : (((-2 * a - b) / b : ℚ) : L) ^ 2 = -(D : L) := by
          rw [← hg_rat, hgauss_sq]
        simpa using h1
      have hq : ((-2 * a - b) / b : ℚ) ^ 2 = -(D : ℚ) := by
        exact_mod_cast hsq_rat
      have hnonneg : (0 : ℚ) ≤ ((-2 * a - b) / b : ℚ) ^ 2 := sq_nonneg _
      have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
      linarith
  have hinZOmega : ∀ u : L, IsIntegral ℤ u →
      (∀ σ : L ≃ₐ[ℚ] L, σ g = g → σ u = u) →
      ∃ a b : ℤ, u = (a : L) + (b : L) * ω := by
    intro u hint hfix
    let τ : L ≃ₐ[ℚ] L := autEquiv.symm (-1 : (ZMod D)ˣ)
    have hτg : τ g = -g := by
      rw [hgalois_g τ]
      have h1 : (autEquiv τ : ZMod D) = (-1 : ZMod D) := by
        have : autEquiv τ = (-1 : (ZMod D)ˣ) := autEquiv.apply_symm_apply _
        rw [this]
        simp
      rw [h1, hchi_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hτinv : τ⁻¹ g = -g := by
      change τ.symm g = -g
      apply τ.injective
      rw [τ.apply_symm_apply, map_neg, hτg, neg_neg]
    let v : L := τ u
    have hτv : τ v = u := by
      dsimp [v]
      have h1 : (τ * τ) g = g := by
        change τ (τ g) = g
        rw [hτg, map_neg, hτg, neg_neg]
      exact hfix (τ * τ) h1
    have hσ_cases : ∀ σ : L ≃ₐ[ℚ] L, (σ g = g ∧ σ u = u ∧ σ v = v) ∨ (σ g = -g ∧ σ u = v ∧ σ v = u) := by
      intro σ
      rcases hchi_unit (autEquiv σ) with h1 | h1
      · left
        have hσg : σ g = g := by rw [hgalois_g σ, h1, Int.cast_one, one_mul]
        have hσu : σ u = u := hfix σ hσg
        have hconj : (τ⁻¹ * σ * τ) g = g := by
          change τ⁻¹ (σ (τ g)) = g
          rw [hτg, map_neg, hσg, map_neg, hτinv, neg_neg]
        have hσv : σ v = v := by
          have h2 := hfix (τ⁻¹ * σ * τ) hconj
          change τ.symm (σ (τ u)) = u at h2
          have h3 := congrArg τ h2
          simpa [v] using h3
        exact ⟨hσg, hσu, hσv⟩
      · right
        have hσg : σ g = -g := by rw [hgalois_g σ, h1, Int.cast_neg, Int.cast_one, neg_one_mul]
        have h1' : (τ⁻¹ * σ) g = g := by
          change τ⁻¹ (σ g) = g
          rw [hσg, map_neg, hτinv, neg_neg]
        have hσu : σ u = v := by
          have h2 := hfix (τ⁻¹ * σ) h1'
          change τ.symm (σ u) = u at h2
          have h3 := congrArg τ h2
          simpa [v] using h3
        have h2' : (σ * τ) g = g := by
          change σ (τ g) = g
          rw [hτg, map_neg, hσg, neg_neg]
        have hσv : σ v = u := hfix (σ * τ) h2'
        exact ⟨hσg, hσu, hσv⟩
    have hfix_sum : ∀ σ : L ≃ₐ[ℚ] L, σ (u + v) = u + v := by
      intro σ
      rw [map_add]
      rcases hσ_cases σ with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ <;> rw [hu, hv]
      ring
    have hfix_mul : ∀ σ : L ≃ₐ[ℚ] L, σ (u * v) = u * v := by
      intro σ
      rw [map_mul]
      rcases hσ_cases σ with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ <;> rw [hu, hv]
      ring
    have hfix_diff : ∀ σ : L ≃ₐ[ℚ] L, σ ((u - v) / g) = (u - v) / g := by
      intro σ
      rw [map_div₀, map_sub]
      rcases hσ_cases σ with ⟨hg', hu, hv⟩ | ⟨hg', hu, hv⟩
      · rw [hg', hu, hv]
      · rw [hg', hu, hv, div_neg, ← neg_div, neg_sub]
    have hbot_sum : u + v ∈ (⊥ : IntermediateField ℚ L) :=
      (IsGalois.mem_bot_iff_fixed (u + v)).mpr hfix_sum
    have hbot_mul : u * v ∈ (⊥ : IntermediateField ℚ L) :=
      (IsGalois.mem_bot_iff_fixed (u * v)).mpr hfix_mul
    have hbot_diff : (u - v) / g ∈ (⊥ : IntermediateField ℚ L) :=
      (IsGalois.mem_bot_iff_fixed ((u - v) / g)).mpr hfix_diff
    obtain ⟨q1, hq1⟩ := IntermediateField.mem_bot.mp hbot_sum
    obtain ⟨q2, hq2⟩ := IntermediateField.mem_bot.mp hbot_mul
    obtain ⟨q3, hq3⟩ := IntermediateField.mem_bot.mp hbot_diff
    have hint_v : IsIntegral ℤ v := hint.map (τ.toAlgHom.restrictScalars ℤ)
    have hint_sum : IsIntegral ℤ (u + v) := hint.add hint_v
    have hint_mul : IsIntegral ℤ (u * v) := hint.mul hint_v
    have hint_q1 : IsIntegral ℤ q1 := by
      rw [← hq1] at hint_sum
      exact (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp hint_sum
    have hint_q2 : IsIntegral ℤ q2 := by
      rw [← hq2] at hint_mul
      exact (isIntegral_algebraMap_iff (algebraMap ℚ L).injective).mp hint_mul
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q1
    obtain ⟨c0, hc0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q2
    have hq1_eq : (a : L) = u + v := by
      rw [← ha] at hq1
      simpa using hq1
    have hq2_eq : (c0 : L) = u * v := by
      rw [← hc0] at hq2
      simpa using hq2
    have hq3_eq : (q3 : L) * g = u - v := by
      have h1 : (q3 : L) = (u - v) / g := by simpa using hq3
      rw [h1, div_mul_cancel₀ _ hg_ne0]
    have hrelL : (4 : L) * (c0 : L) = (a : L) ^ 2 + (D : L) * (q3 : L) ^ 2 := by
      have h1 : (a : L) ^ 2 - ((q3 : L) * g) ^ 2 = 4 * (c0 : L) := by
        rw [hq1_eq, hq2_eq, hq3_eq]; ring
      linear_combination -h1 - (q3 : L) ^ 2 * hgauss_sq
    have hrelQ : (4 : ℚ) * (c0 : ℚ) = (a : ℚ) ^ 2 + (D : ℚ) * q3 ^ 2 := by
      apply Rat.cast_injective (α := L)
      push_cast
      exact hrelL
    have hq3_den1 : q3.den = 1 := by
      have hden_ne : (q3.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q3.den_nz
      have hmulQ : (4 * (c0 : ℚ) - (a : ℚ) ^ 2) * (q3.den : ℚ) ^ 2 = (D : ℚ) * (q3.num : ℚ) ^ 2 := by
        have hq3_div : q3 = (q3.num : ℚ) / (q3.den : ℚ) := (Rat.num_div_den q3).symm
        rw [hq3_div] at hrelQ
        field_simp [hden_ne] at hrelQ ⊢
        linarith
      have hmulZ : (4 * c0 - a ^ 2) * (q3.den : ℤ) ^ 2 = (D : ℤ) * q3.num ^ 2 := by
        exact_mod_cast hmulQ
      have hdvdZ : (q3.den : ℤ) ^ 2 ∣ (D : ℤ) * q3.num ^ 2 := ⟨4 * c0 - a ^ 2, by linarith⟩
      have hdvdN : q3.den ^ 2 ∣ D * q3.num.natAbs ^ 2 := by
        have h1 : ((q3.den ^ 2 : ℕ) : ℤ) ∣ ((D * q3.num.natAbs ^ 2 : ℕ) : ℤ) := by
          simpa [sq_abs] using hdvdZ
        exact Int.ofNat_dvd.mp h1
      have hcopN : Nat.Coprime (q3.den ^ 2) (q3.num.natAbs ^ 2) :=
        (q3.reduced.symm.pow_left 2).pow_right 2
      have hden2_dvd : q3.den * q3.den ∣ D := by
        simpa [pow_two] using hcopN.dvd_of_dvd_mul_right hdvdN
      exact Nat.isUnit_iff.mp (hD_sq q3.den hden2_dvd)
    let b : ℤ := q3.num
    have hq3_b : q3 = (b : ℚ) := by
      rw [← Rat.num_div_den q3, hq3_den1]
      simp [b]
    have hrelZ : 4 * c0 = a ^ 2 + (D : ℤ) * b ^ 2 := by
      rw [hq3_b] at hrelQ
      exact_mod_cast hrelQ
    have hpar : (a - b) % 2 = 0 := by
      rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
        rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
      · omega
      · rw [hk, hm] at hrelZ
        have hdiv4 : (D : ℤ) = 4 * (c0 - k ^ 2 - (D : ℤ) * (m ^ 2 + m)) := by linarith
        omega
      · rw [hk, hm] at hrelZ
        have hdiv4 : (1 : ℤ) = 4 * (c0 - k ^ 2 - k - (D : ℤ) * m ^ 2) := by linarith
        omega
      · omega
    let a' : ℤ := (a - b) / 2
    have ha'_eq : 2 * a' = a - b := by omega
    refine ⟨a', b, ?_⟩
    have hu_eq : 2 * u = (a : L) + (b : L) * g := by
      have h1 : (b : L) * g = u - v := by simpa [hq3_b] using hq3_eq
      linear_combination -hq1_eq - h1
    have ha'_cast : (2 : L) * (a' : L) = (a : L) - (b : L) := by
      have h := congrArg (Int.cast (R := L)) ha'_eq
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sub] at h
      exact h
    linear_combination (hu_eq - ha'_cast - (b : L) * h2ω) / 2
  let ZOmega : Subring L :=
    { carrier := {x : L | ∃ a b : ℤ, x = (a : L) + (b : L) * ω}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      neg_mem' := by
        rintro x ⟨a, b, rfl⟩
        exact ⟨-a, -b, by push_cast; ring⟩
      mul_mem' := by
        rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - w * b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, ?_⟩
        calc
          ((a₁ : L) + (b₁ : L) * ω) * ((a₂ : L) + (b₂ : L) * ω)
              = (a₁ : L) * (a₂ : L) + ((a₁ : L) * (b₂ : L) + (b₁ : L) * (a₂ : L)) * ω +
                  (b₁ : L) * (b₂ : L) * ω ^ 2 := by ring
          _ = (a₁ : L) * (a₂ : L) + ((a₁ : L) * (b₂ : L) + (b₁ : L) * (a₂ : L)) * ω +
                  (b₁ : L) * (b₂ : L) * (ω - (w : L)) := by rw [hω_sq]
          _ = ((a₁ * a₂ - w * b₁ * b₂ : ℤ) : L) + ((a₁ * b₂ + b₁ * a₂ + b₁ * b₂ : ℤ) : L) * ω := by
            simp only [Int.cast_add, Int.cast_sub, Int.cast_mul]
            ring }
  let S_pos : Finset (ZMod D) := Finset.univ.filter fun r => chi r = 1
  let S_neg : Finset (ZMod D) := Finset.univ.filter fun r => chi r = -1
  let FpL : PowerSeries L := ∏ r ∈ S_pos, linFactor 1 (zpowMod r)
  let FmL : PowerSeries L := ∏ r ∈ S_neg, linFactor 1 (zpowMod r)
  have hprod_int : ∀ (s : Finset (ZMod D)),
      ∀ n : ℕ, IsIntegral ℤ (PowerSeries.coeff n (∏ r ∈ s, linFactor 1 (zpowMod r))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n
      simp only [Finset.prod_empty, PowerSeries.coeff_one]
      split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      refine IsIntegral.sum _ fun p _ => IsIntegral.mul ?_ (ih p.2)
      simp only [linFactor, PowerSeries.coeff_mk]
      split_ifs
      · exact isIntegral_one
      · refine IsIntegral.neg ?_
        have hpow : (zpowMod a) ^ D = 1 := by
          dsimp [zpowMod]
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        exact ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C 1 hD_ne, by simp [hpow]⟩
      · exact isIntegral_zero
  have hprod_fix : ∀ (sgn : ℤ) (σ : L ≃ₐ[ℚ] L), σ g = g →
      PowerSeries.map σ.toRingHom
        (∏ r ∈ Finset.univ.filter (fun r : ZMod D => chi r = sgn), linFactor 1 (zpowMod r)) =
      ∏ r ∈ Finset.univ.filter (fun r : ZMod D => chi r = sgn), linFactor 1 (zpowMod r) := by
    intro sgn σ hσg
    have hchi_σ : chi (autEquiv σ : ZMod D) = 1 := by
      have h1 := hgalois_g σ
      rw [hσg] at h1
      have h2 : ((chi (autEquiv σ : ZMod D) : L) - 1) * g = 0 := by linear_combination h1.symm
      have h3 : (chi (autEquiv σ : ZMod D) : L) = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hg_ne0)
      exact_mod_cast h3
    rw [map_prod]
    simp_rw [map_linFactor]
    have hz_hom : ∀ r : ZMod D, σ.toRingHom (zpowMod r) = zpowMod ((autEquiv σ : ZMod D) * r) :=
      fun r => hzpow_aut σ r
    simp_rw [hz_hom]
    refine Finset.prod_bij (fun r _ => (autEquiv σ : ZMod D) * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hchi_mul, hchi_σ, one_mul, hr]
    · intro r₁ _ r₂ _ h
      have h1 := congrArg ((autEquiv σ)⁻¹.val * ·) h
      simpa [← mul_assoc] using h1
    · intro r hr
      refine ⟨(autEquiv σ)⁻¹.val * r, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hchi_mul, hchi_unit_inv, hchi_σ, one_mul, hr]
    · intro r _; rfl
  have hFp_mem : ∀ n : ℕ, PowerSeries.coeff n FpL ∈ ZOmega := by
    intro n
    apply hinZOmega _ (hprod_int S_pos n)
    intro σ hσg
    have hmap := congrArg (PowerSeries.coeff n) (hprod_fix 1 σ hσg)
    rw [PowerSeries.coeff_map] at hmap
    exact hmap
  have hFm_mem : ∀ n : ℕ, PowerSeries.coeff n FmL ∈ ZOmega := by
    intro n
    apply hinZOmega _ (hprod_int S_neg n)
    intro σ hσg
    have hmap := congrArg (PowerSeries.coeff n) (hprod_fix (-1) σ hσg)
    rw [PowerSeries.coeff_map] at hmap
    exact hmap
  let FpZ : PowerSeries ZOmega := PowerSeries.mk fun n => ⟨PowerSeries.coeff n FpL, hFp_mem n⟩
  let FmZ : PowerSeries ZOmega := PowerSeries.mk fun n => ⟨PowerSeries.coeff n FmL, hFm_mem n⟩
  have hFp_map : PowerSeries.map ZOmega.subtype FpZ = FpL := by
    ext n; simp [FpZ]
  have hFm_map : PowerSeries.map ZOmega.subtype FmZ = FmL := by
    ext n; simp [FmZ]
  have hFpZ_c0 : PowerSeries.constantCoeff FpZ = 1 := by
    apply Subtype.ext
    have h1 : (PowerSeries.constantCoeff FpZ).val = PowerSeries.constantCoeff FpL := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [FpZ]
    rw [h1]
    dsimp [FpL]
    rw [map_prod]
    exact Finset.prod_eq_one fun r _ => constantCoeff_linFactor _
  have hFmZ_c0 : PowerSeries.constantCoeff FmZ = 1 := by
    apply Subtype.ext
    have h1 : (PowerSeries.constantCoeff FmZ).val = PowerSeries.constantCoeff FmL := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [FmZ]
    rw [h1]
    dsimp [FmL]
    rw [map_prod]
    exact Finset.prod_eq_one fun r _ => constantCoeff_linFactor _
  have hFpZ_unit : IsUnit FpZ := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hFpZ_c0]; exact isUnit_one)
  let FpZ_inv : PowerSeries ZOmega := hFpZ_unit.unit.inv
  have hFpZ_mul_inv : FpZ * FpZ_inv = 1 := hFpZ_unit.unit.val_inv
  have hFpZ_inv_c0 : PowerSeries.constantCoeff FpZ_inv = 1 := by
    have h := congrArg PowerSeries.constantCoeff hFpZ_mul_inv
    rw [map_mul, map_one, hFpZ_c0, one_mul] at h
    exact h
  let QZ : PowerSeries ZOmega := FmZ * FpZ_inv
  have hQZ_c0 : PowerSeries.constantCoeff QZ = 1 := by
    dsimp [QZ]
    rw [map_mul, hFmZ_c0, hFpZ_inv_c0, one_mul]
  let PhiN : ℕ → PowerSeries ZOmega := fun N =>
    ∏ m ∈ Finset.Icc 1 N, (shiftPow m QZ) ^ c m
  have hPhiN_stable : ∀ N M n : ℕ, N ≤ M → n ≤ N →
      PowerSeries.coeff n (PhiN M) = PowerSeries.coeff n (PhiN N) := by
    intro N M n hNM hnN
    induction M, hNM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp
      dsimp [PhiN]
      rw [hsplit, Finset.prod_insert hnotmem, mul_comm]
      have htail0 : PowerSeries.coeff 0 (shiftPow (M + 1) QZ) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_shiftPow, hQZ_c0]
      have htail : ∀ k, 0 < k → k ≤ N → PowerSeries.coeff k (shiftPow (M + 1) QZ) = 0 := by
        intro k hk hkN
        rw [coeff_shiftPow, if_neg]
        intro hdvd
        have := Nat.le_of_dvd hk hdvd
        omega
      have hpow_tail := coeff_pow_of_unit_tail htail0 htail (c (M + 1))
      rw [coeff_mul_of_unit_tail hpow_tail.1 hpow_tail.2 n hnN]
      exact ih
  let Phi : PowerSeries ZOmega := PowerSeries.mk fun n => PowerSeries.coeff n (PhiN n)
  have hPhi_eq : ∀ N n : ℕ, n ≤ N → PowerSeries.coeff n Phi = PowerSeries.coeff n (PhiN N) := by
    intro N n hnN
    simp only [Phi, PowerSeries.coeff_mk]
    exact (hPhiN_stable n N n hnN le_rfl).symm
  have hPhi_c0 : PowerSeries.constantCoeff Phi = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hPhi_eq 0 0 le_rfl]
    simp [PhiN]
  have hPhiN_log : ∀ N : ℕ,
      HasLogDeriv (PowerSeries.map ZOmega.subtype (PhiN N))
        (∑ m ∈ Finset.Icc 1 N,
          ((c m : ℕ) : L) •
            ((∑ r ∈ S_neg, logLinFactor m (zpowMod r)) -
             (∑ r ∈ S_pos, logLinFactor m (zpowMod r)))) := by
    intro N
    dsimp [PhiN]
    rw [map_prod]
    refine hasLogDeriv_prod _ _ _ fun m hm => ?_
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    rw [map_pow]
    refine hasLogDeriv_pow ?_ (c m)
    rw [shiftPow_map]
    dsimp [QZ]
    rw [map_mul, shiftPow_mul hm_pos, hFm_map]
    have hFm_shift : HasLogDeriv (shiftPow m FmL) (∑ r ∈ S_neg, logLinFactor m (zpowMod r)) := by
      dsimp [FmL]
      rw [shiftPow_prod hm_pos]
      simp_rw [shiftPow_linFactor_one hm_pos]
      exact hasLogDeriv_prod S_neg _ _ fun r _ => hasLogDeriv_linFactor hm_pos (zpowMod r)
    have hFp_shift : HasLogDeriv (shiftPow m FpL) (∑ r ∈ S_pos, logLinFactor m (zpowMod r)) := by
      dsimp [FpL]
      rw [shiftPow_prod hm_pos]
      simp_rw [shiftPow_linFactor_one hm_pos]
      exact hasLogDeriv_prod S_pos _ _ fun r _ => hasLogDeriv_linFactor hm_pos (zpowMod r)
    have hmul1 : shiftPow m FpL * shiftPow m (PowerSeries.map ZOmega.subtype FpZ_inv) = 1 := by
      rw [← hFp_map, ← shiftPow_mul hm_pos, ← map_mul, hFpZ_mul_inv, map_one, shiftPow_one hm_pos]
    have hFp_inv_shift := hasLogDeriv_inv hmul1 hFp_shift
    simpa [sub_eq_add_neg] using hasLogDeriv_mul hFm_shift hFp_inv_shift
  have hPhi_rec : ∀ n : ℕ, 1 ≤ n →
      (n : L) * (PowerSeries.coeff n Phi).val =
        ∑ j ∈ Finset.Icc 1 n, (PowerSeries.coeff (n - j) Phi).val * (g * (C j : L)) := by
    intro n hn
    set HN : PowerSeries L :=
      ∑ m ∈ Finset.Icc 1 n,
        ((c m : ℕ) : L) •
          ((∑ r ∈ S_neg, logLinFactor m (zpowMod r)) -
           (∑ r ∈ S_pos, logLinFactor m (zpowMod r)))
    have hlog := congrArg (PowerSeries.coeff n) (hPhiN_log n)
    rw [coeff_eulerDeriv, PowerSeries.coeff_map, PowerSeries.coeff_mul] at hlog
    rw [hPhi_eq n n le_rfl]
    change (n : L) * ZOmega.subtype (PowerSeries.coeff n (PhiN n)) = _
    rw [hlog]
    have hH0 : PowerSeries.coeff 0 HN = 0 := by
      dsimp [HN]
      rw [map_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      simp [logLinFactor]
    have hHj : ∀ j : ℕ, 1 ≤ j → j ≤ n → PowerSeries.coeff j HN = g * (C j : L) := by
      intro j hj1 hjn
      have hj0 : j ≠ 0 := by omega
      dsimp [HN]
      rw [map_sum]
      have hterm : ∀ m ∈ Finset.Icc 1 n,
          PowerSeries.coeff j
            (((c m : ℕ) : L) •
              ((∑ r ∈ S_neg, logLinFactor m (zpowMod r)) -
               (∑ r ∈ S_pos, logLinFactor m (zpowMod r)))) =
          if m ∣ j then
            (c m : L) * (m : L) * ((jacobiSym ((j / m : ℕ) : ℤ) D : L) * g)
          else 0 := by
        intro m _
        rw [PowerSeries.coeff_smul, smul_eq_mul, map_sub, map_sum, map_sum]
        by_cases hdvd : m ∣ j
        · rw [if_pos hdvd]
          have hneg_sum : ∑ r ∈ S_neg, PowerSeries.coeff j (logLinFactor m (zpowMod r)) =
              -(m : L) * ∑ r ∈ S_neg, zpowMod (((j / m : ℕ) : ZMod D) * r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [logLinFactor, hj0, hdvd, hzpow_natMul]
          have hpos_sum : ∑ r ∈ S_pos, PowerSeries.coeff j (logLinFactor m (zpowMod r)) =
              -(m : L) * ∑ r ∈ S_pos, zpowMod (((j / m : ℕ) : ZMod D) * r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [logLinFactor, hj0, hdvd, hzpow_natMul]
          rw [hneg_sum, hpos_sum]
          have hsplit_chi :
              ∑ r ∈ S_pos, zpowMod (((j / m : ℕ) : ZMod D) * r) -
              ∑ r ∈ S_neg, zpowMod (((j / m : ℕ) : ZMod D) * r) =
              ∑ r : ZMod D, (chi r : L) * zpowMod (((j / m : ℕ) : ZMod D) * r) := by
            have hdisj : Disjoint S_pos S_neg := by
              rw [Finset.disjoint_left]
              intro r hr1 hr2
              simp only [S_pos, S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
              omega
            have hsub : S_pos ∪ S_neg ⊆ Finset.univ := Finset.subset_univ _
            symm
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
              congr 1
              · refine Finset.sum_congr rfl fun r hr => ?_
                have h1 : chi r = 1 := (Finset.mem_filter.mp hr).2
                rw [h1, Int.cast_one, one_mul]
              · refine Finset.sum_congr rfl fun r hr => ?_
                have h1 : chi r = -1 := (Finset.mem_filter.mp hr).2
                rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul]
            · intro r _ hrnot
              have hnot1 : chi r ≠ 1 := fun h => hrnot (Finset.mem_union_left _ (by simp [S_pos, h]))
              have hnotm1 : chi r ≠ -1 := fun h => hrnot (Finset.mem_union_right _ (by simp [S_neg, h]))
              have h0 : chi r = 0 := by
                rcases jacobiSym.trichotomy (r.val : ℤ) D with h | h | h
                · exact h
                · exact (hnot1 h).elim
                · exact (hnotm1 h).elim
              simp [h0]
          have hdiff :
              -(m : L) * ∑ r ∈ S_neg, zpowMod (((j / m : ℕ) : ZMod D) * r) -
              -(m : L) * ∑ r ∈ S_pos, zpowMod (((j / m : ℕ) : ZMod D) * r) =
              (m : L) * (∑ r ∈ S_pos, zpowMod (((j / m : ℕ) : ZMod D) * r) -
                ∑ r ∈ S_neg, zpowMod (((j / m : ℕ) : ZMod D) * r)) := by ring
          rw [hdiff, hsplit_chi, hgauss_twist (j / m)]
          ring
        · rw [if_neg hdvd]
          have h0 : ∀ r : ZMod D, PowerSeries.coeff j (logLinFactor m (zpowMod r)) = 0 := by
            intro r
            simp [logLinFactor, hdvd]
          simp [h0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 n).filter (fun m => m ∣ j) = j.divisors := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hdvd⟩
          exact ⟨hdvd, hj0⟩
        · rintro ⟨hdvd, _⟩
          have hmpos : 1 ≤ m := Nat.pos_of_dvd_of_pos hdvd (by omega)
          have hmle : m ≤ j := Nat.le_of_dvd (by omega) hdvd
          exact ⟨⟨hmpos, by omega⟩, hdvd⟩
      rw [hfilt]
      dsimp [C]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hreidx :
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.map ZOmega.subtype (PhiN n)) *
            PowerSeries.coeff p.2 HN =
        ∑ j ∈ Finset.Icc 1 n, (PowerSeries.coeff (n - j) Phi).val * (g * (C j : L)) := by
      have h1 :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
            PowerSeries.coeff p.1 (PowerSeries.map ZOmega.subtype (PhiN n)) *
              PowerSeries.coeff p.2 HN =
          ∑ j ∈ Finset.range (n + 1),
            PowerSeries.coeff (n - j) (PowerSeries.map ZOmega.subtype (PhiN n)) *
              PowerSeries.coeff j HN := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_range] at hi₁ hi₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          rw [Finset.mem_range] at hi
          have hsub : n - (n - i) = i := by omega
          simp [hsub]
      rw [h1]
      have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), hH0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      rw [PowerSeries.coeff_map, ← hPhi_eq n (n - j) (by omega), hHj j hj1 hjn]
      rfl
    exact hreidx
  have hdecomp : ∀ n : ℕ, ∃ a b : ℤ, (PowerSeries.coeff n Phi).val = (a : L) + (b : L) * ω :=
    fun n => (PowerSeries.coeff n Phi).property
  let aCoeff : ℕ → ℤ := fun n => Classical.choose (hdecomp n)
  let bCoeff : ℕ → ℤ := fun n => Classical.choose (Classical.choose_spec (hdecomp n))
  have hPhi_ab : ∀ n : ℕ, (PowerSeries.coeff n Phi).val = (aCoeff n : L) + (bCoeff n : L) * ω :=
    fun n => Classical.choose_spec (Classical.choose_spec (hdecomp n))
  have huniq : ∀ x₁ y₁ x₂ y₂ : ℤ,
      (x₁ : L) + (y₁ : L) * ω = (x₂ : L) + (y₂ : L) * ω → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ h
    have h0 : (((x₁ - x₂ : ℤ) : ℚ) : L) + (((y₁ - y₂ : ℤ) : ℚ) : L) * ω = 0 := by
      push_cast
      linear_combination h
    obtain ⟨hx, hy⟩ := hω_lin (x₁ - x₂ : ℤ) (y₁ - y₂ : ℤ) h0
    have hx' : x₁ - x₂ = 0 := by exact_mod_cast hx
    have hy' : y₁ - y₂ = 0 := by exact_mod_cast hy
    exact ⟨by omega, by omega⟩
  let A : PowerSeries ℤ := PowerSeries.mk aCoeff
  let B : PowerSeries ℤ := PowerSeries.mk bCoeff
  have hA0_B0 : aCoeff 0 = 1 ∧ bCoeff 0 = 0 := by
    apply huniq (aCoeff 0) (bCoeff 0) 1 0
    rw [← hPhi_ab 0, PowerSeries.coeff_zero_eq_constantCoeff, hPhi_c0]
    simp
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [A] using hA0_B0.1
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [B] using hA0_B0.2
  · intro n hn
    have hrec := hPhi_rec n hn
    rw [hPhi_ab n] at hrec
    have hlhs : (n : L) * ((aCoeff n : L) + (bCoeff n : L) * ω) =
        (((n : ℤ) * aCoeff n : ℤ) : L) + (((n : ℤ) * bCoeff n : ℤ) : L) * ω := by
      push_cast; ring
    have hrhs :
        ∑ j ∈ Finset.Icc 1 n, (PowerSeries.coeff (n - j) Phi).val * (g * (C j : L)) =
        ((∑ j ∈ Finset.Icc 1 n, (-aCoeff (n - j) - 2 * w * bCoeff (n - j)) * C j : ℤ) : L) +
        ((∑ j ∈ Finset.Icc 1 n, (2 * aCoeff (n - j) + bCoeff (n - j)) * C j : ℤ) : L) * ω := by
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPhi_ab (n - j), ← h2ω]
      calc
        ((aCoeff (n - j) : L) + (bCoeff (n - j) : L) * ω) * ((2 * ω - 1) * (C j : L))
            = (-(aCoeff (n - j) : L) + (2 * (aCoeff (n - j) : L) - (bCoeff (n - j) : L)) * ω +
                2 * (bCoeff (n - j) : L) * ω ^ 2) * (C j : L) := by ring
        _ = (-(aCoeff (n - j) : L) + (2 * (aCoeff (n - j) : L) - (bCoeff (n - j) : L)) * ω +
                2 * (bCoeff (n - j) : L) * (ω - (w : L))) * (C j : L) := by rw [hω_sq]
        _ = ((-(aCoeff (n - j) : L) - 2 * (w : L) * (bCoeff (n - j) : L)) * (C j : L) +
              (2 * (aCoeff (n - j) : L) + (bCoeff (n - j) : L)) * (C j : L) * ω) := by ring
    rw [hlhs, hrhs] at hrec
    have hpair := huniq _ _ _ _ hrec
    simpa [A, B] using hpair.1
  · intro n hn
    have hrec := hPhi_rec n hn
    rw [hPhi_ab n] at hrec
    have hlhs : (n : L) * ((aCoeff n : L) + (bCoeff n : L) * ω) =
        (((n : ℤ) * aCoeff n : ℤ) : L) + (((n : ℤ) * bCoeff n : ℤ) : L) * ω := by
      push_cast; ring
    have hrhs :
        ∑ j ∈ Finset.Icc 1 n, (PowerSeries.coeff (n - j) Phi).val * (g * (C j : L)) =
        ((∑ j ∈ Finset.Icc 1 n, (-aCoeff (n - j) - 2 * w * bCoeff (n - j)) * C j : ℤ) : L) +
        ((∑ j ∈ Finset.Icc 1 n, (2 * aCoeff (n - j) + bCoeff (n - j)) * C j : ℤ) : L) * ω := by
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_ofNat]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hPhi_ab (n - j), ← h2ω]
      calc
        ((aCoeff (n - j) : L) + (bCoeff (n - j) : L) * ω) * ((2 * ω - 1) * (C j : L))
            = (-(aCoeff (n - j) : L) + (2 * (aCoeff (n - j) : L) - (bCoeff (n - j) : L)) * ω +
                2 * (bCoeff (n - j) : L) * ω ^ 2) * (C j : L) := by ring
        _ = (-(aCoeff (n - j) : L) + (2 * (aCoeff (n - j) : L) - (bCoeff (n - j) : L)) * ω +
                2 * (bCoeff (n - j) : L) * (ω - (w : L))) * (C j : L) := by rw [hω_sq]
        _ = ((-(aCoeff (n - j) : L) - 2 * (w : L) * (bCoeff (n - j) : L)) * (C j : L) +
              (2 * (aCoeff (n - j) : L) + (bCoeff (n - j) : L)) * (C j : L) * ω) := by ring
    rw [hlhs, hrhs] at hrec
    have hpair := huniq _ _ _ _ hrec
    simpa [A, B] using hpair.2

lemma exists_twisted_borcherds_pair (D : ℕ) (hD_gt : 1 < D) (hD_sq : Squarefree D)
    (hD24 : D % 24 = 23) (c : ℕ → ℕ) :
    let w : ℤ := ((D + 1) / 4 : ℕ)
    let C (j : ℕ) : ℤ := ∑ m ∈ j.divisors, (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D * (c m : ℤ)
    ∃ A B : PowerSeries ℤ,
      PowerSeries.constantCoeff A = 1 ∧
      PowerSeries.constantCoeff B = 0 ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n A =
          ∑ j ∈ Finset.Icc 1 n,
            (-PowerSeries.coeff (n - j) A - 2 * w * PowerSeries.coeff (n - j) B) * C j) ∧
      (∀ n : ℕ, 1 ≤ n →
        (n : ℤ) * PowerSeries.coeff n B =
          ∑ j ∈ Finset.Icc 1 n,
            (2 * PowerSeries.coeff (n - j) A + PowerSeries.coeff (n - j) B) * C j) := by
  have hD_ne : D ≠ 0 := by omega
  have : NeZero D := ⟨hD_ne⟩
  have : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  exact exists_twisted_borcherds_pair_aux D hD_gt hD_sq hD24 c (CyclotomicField D ℚ)

end GaussAndCyclotomic

end TwistedBorcherdsIntegrality

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H1_R1.H1 := by
  intro D hD_gt hD_sq hD24
  let c : ℕ → ℕ := fun m => if m.Coprime 6 then Nat.partitionNumber ((D * m ^ 2 + 1) / 24) else 0
  obtain ⟨A, B, hA0, hB0, hArec, hBrec⟩ :=
    TwistedBorcherdsIntegrality.exists_twisted_borcherds_pair D hD_gt hD_sq hD24 c
  have hC_eq : ∀ j : ℕ,
      (∑ m ∈ j.divisors, (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D * (c m : ℤ)) =
      ∑ m ∈ j.divisors,
        if m.Coprime 6 then
          (m : ℤ) * jacobiSym ((j / m : ℕ) : ℤ) D *
            (Nat.partitionNumber ((D * m ^ 2 + 1) / 24) : ℤ)
        else 0 := by
    intro j
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [c]
    split_ifs <;> simp
  refine ⟨A, B, hA0, hB0, ?_, ?_⟩
  · intro n hn
    simpa only [hC_eq] using hArec n hn
  · intro n hn
    simpa only [hC_eq] using hBrec n hn
