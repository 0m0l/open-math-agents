import OMAStatements.S_mo_254603
import Mathlib

open PowerSeries OMA.S_mo_254603

private lemma coeff_monomial_mul' {A : Type} [CommRing A] (m k : ℕ) (a : A) (g : PowerSeries A) :
    PowerSeries.coeff k (PowerSeries.monomial m a * g) =
      if m ≤ k then a * PowerSeries.coeff (k - m) g else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hmk : m ≤ k
  · rw [if_pos hmk, Finset.sum_eq_single (m, k - m)]
    · simp [PowerSeries.coeff_monomial]
    · intro x hx hne
      have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : x.1 ≠ m := fun h1 => hne (Prod.ext h1 (by omega))
      simp [PowerSeries.coeff_monomial, h1]
    · intro h
      have hmem : (m, k - m) ∈ Finset.HasAntidiagonal.antidiagonal k := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
      exact absurd hmem h
  · rw [if_neg hmk, Finset.sum_eq_zero]
    intro x hx
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 : x.1 ≠ m := by omega
    simp [PowerSeries.coeff_monomial, h1]

/-- Key identity: for a power series f and n >= 1, adding c * X^n shifts coeff n (f^e)
by e * (constantCoeff f)^(e-1) * c, and leaves all coeffs < n unchanged. -/
private lemma coeff_pow_add_monomial {A : Type} [CommRing A] (f : PowerSeries A)
    (e n : ℕ) (he : 1 ≤ e) (hn : 1 ≤ n) (c : A) :
    (∀ k < n, PowerSeries.coeff k ((f + PowerSeries.monomial n c) ^ e) =
        PowerSeries.coeff k (f ^ e)) ∧
    PowerSeries.coeff n ((f + PowerSeries.monomial n c) ^ e) =
        PowerSeries.coeff n (f ^ e) + (e : A) * (PowerSeries.constantCoeff f) ^ (e - 1) * c := by
  have hexp : (f + PowerSeries.monomial n c) ^ e =
      ∑ i ∈ Finset.range (e + 1),
        (PowerSeries.monomial n c) ^ i * f ^ (e - i) * ((e.choose i : ℕ) : PowerSeries A) := by
    rw [add_comm, add_pow]
  rw [hexp]
  have hterm_lt : ∀ k < n, ∀ i ∈ Finset.range (e + 1),
      i ≠ 0 → PowerSeries.coeff k
        ((PowerSeries.monomial n c) ^ i * f ^ (e - i) * ((e.choose i : ℕ) : PowerSeries A)) = 0 := by
    intro k hk i _ hi
    have hpow : (PowerSeries.monomial n c : PowerSeries A) ^ i = PowerSeries.monomial (i * n) (c ^ i) := by
      rw [PowerSeries.monomial_pow, mul_comm]
    rw [hpow, mul_assoc, coeff_monomial_mul', if_neg (by
      have := Nat.mul_le_mul_right n (Nat.pos_of_ne_zero hi)
      omega)]
  constructor
  · intro k hk
    rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro i hi hne; exact hterm_lt k hk i hi hne
    · intro h; simp at h
  · rw [map_sum]
    have hsum_split :
        ∑ i ∈ Finset.range (e + 1), PowerSeries.coeff n
          ((PowerSeries.monomial n c) ^ i * f ^ (e - i) * ((e.choose i : ℕ) : PowerSeries A)) =
        PowerSeries.coeff n
          ((PowerSeries.monomial n c) ^ 0 * f ^ (e - 0) * ((e.choose 0 : ℕ) : PowerSeries A)) +
        PowerSeries.coeff n
          ((PowerSeries.monomial n c) ^ 1 * f ^ (e - 1) * ((e.choose 1 : ℕ) : PowerSeries A)) := by
      have h0 : 0 ∈ Finset.range (e + 1) := by simp
      have h1 : 1 ∈ Finset.range (e + 1) := by simp; omega
      have hne01 : (0 : ℕ) ≠ 1 := by decide
      rw [← Finset.sum_erase_add _ _ h0, ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne01.symm, h1⟩)]
      have hrest : ∑ i ∈ (Finset.range (e + 1)).erase 0 |>.erase 1,
          PowerSeries.coeff n
            ((PowerSeries.monomial n c) ^ i * f ^ (e - i) * ((e.choose i : ℕ) : PowerSeries A)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hge2 : 2 ≤ i := by omega
        have hpow : (PowerSeries.monomial n c : PowerSeries A) ^ i = PowerSeries.monomial (i * n) (c ^ i) := by
          rw [PowerSeries.monomial_pow, mul_comm]
        rw [hpow, mul_assoc, coeff_monomial_mul', if_neg (by nlinarith)]
      rw [hrest, zero_add, add_comm]
    rw [hsum_split]
    congr 1
    · simp
    · simp only [Nat.choose_one_right, pow_one]
      rw [mul_assoc, coeff_monomial_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_natCast]
      ring

private lemma coeff_pow_eq_of_lt {A : Type} [CommRing A] (f g : PowerSeries A)
    (e n : ℕ) (h : ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    ∀ k < n, PowerSeries.coeff k (f ^ e) = PowerSeries.coeff k (g ^ e) := by
  induction e with
  | zero => intro k _; simp
  | succ e ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

/-- Uniqueness of e-th root with constant term 1 when e is a unit in A. -/
private lemma eth_root_unique {A : Type} [CommRing A] (e : ℕ) (he : 1 ≤ e) (hu : IsUnit (e : A))
    (w1 w2 : PowerSeries A) (hc1 : PowerSeries.constantCoeff w1 = 1)
    (hc2 : PowerSeries.constantCoeff w2 = 1) (hpow : w1 ^ e = w2 ^ e) :
    w1 = w2 := by
  have hall : ∀ n : ℕ, PowerSeries.coeff n w1 = PowerSeries.coeff n w2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc1, hc2]
      · have hn1 : 1 ≤ n := by omega
        -- Write w1 = w2 + (coeff n w1 - coeff n w2) * X^n + higher terms
        let d : A := PowerSeries.coeff n w1 - PowerSeries.coeff n w2
        let trunc : PowerSeries A := w2 + PowerSeries.monomial n d
        have hagree : ∀ k < n + 1, PowerSeries.coeff k w1 = PowerSeries.coeff k trunc := by
          intro k hk
          by_cases hkn : k = n
          · subst hkn
            simp [trunc, d]
          · have hlt : k < n := by omega
            simp [trunc, PowerSeries.coeff_monomial, if_neg hkn, ih k hlt]
        have hce : PowerSeries.coeff n (w1 ^ e) = PowerSeries.coeff n (trunc ^ e) :=
          coeff_pow_eq_of_lt w1 trunc e (n + 1) hagree n (by omega)
        have hshift : PowerSeries.coeff n (trunc ^ e) =
            PowerSeries.coeff n (w2 ^ e) + (e : A) * d := by
          have := (coeff_pow_add_monomial w2 e n he hn1 d).2
          rwa [hc2, one_pow, mul_one] at this
        have hed : (e : A) * d = 0 := by
          have h : PowerSeries.coeff n (w2 ^ e) = PowerSeries.coeff n (w2 ^ e) + (e : A) * d :=
            (congrArg (PowerSeries.coeff n) hpow.symm).trans (hce.trans hshift)
          linear_combination -h
        obtain ⟨u, hu'⟩ := hu
        have hd0 : d = 0 := by
          have := congrArg (fun a : A => ((u⁻¹ : Aˣ) : A) * a) hed
          rw [← hu'] at this
          simpa [← mul_assoc] using this
        exact sub_eq_zero.mp hd0
  ext n; exact hall n

theorem OMA.solution : type_of% @OMA.S_mo_254603.main := by
  have hexists : ∀ (A : Type) [CommRing A] (e : ℕ), 1 ≤ e → IsUnit (e : A) →
      ∀ v : PowerSeries A, PowerSeries.constantCoeff v = 1 →
      ∃ w : PowerSeries A, PowerSeries.constantCoeff w = 1 ∧ w ^ e = v := by
    intro A _ e he hu v hv
    obtain ⟨eu, heu⟩ := hu
    let invE : A := (eu⁻¹ : Aˣ)
    have hinvE : (e : A) * invE = 1 := by
      rw [← heu]; exact Units.mul_inv eu
    -- Recursive construction of partial sums w_n matching v mod X^{n+1}
    let step : ℕ → PowerSeries A → PowerSeries A := fun n f =>
      let c := invE * (PowerSeries.coeff (n + 1) v - PowerSeries.coeff (n + 1) (f ^ e))
      f + PowerSeries.monomial (n + 1) c
    let wSeq : ℕ → PowerSeries A := Nat.rec 1 step
    have hconst : ∀ n : ℕ, PowerSeries.constantCoeff (wSeq n) = 1 := by
      intro n
      induction n with
      | zero => simp [wSeq]
      | succ n ih =>
        change PowerSeries.constantCoeff (wSeq n + PowerSeries.monomial (n + 1) _) = 1
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.coeff_monomial,
          if_neg (by omega), add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, ih]
    have hmatch : ∀ n : ℕ, ∀ k ≤ n, PowerSeries.coeff k (wSeq n ^ e) = PowerSeries.coeff k v := by
      intro n
      induction n with
      | zero =>
        intro k hk
        have : k = 0 := by omega
        subst this
        simp [wSeq, PowerSeries.coeff_zero_eq_constantCoeff_apply, hv]
      | succ n ih =>
        intro k hk
        have hs := coeff_pow_add_monomial (wSeq n) e (n + 1) he (by omega)
          (invE * (PowerSeries.coeff (n + 1) v - PowerSeries.coeff (n + 1) (wSeq n ^ e)))
        by_cases hkn : k = n + 1
        · subst hkn
          change PowerSeries.coeff (n + 1) (step n (wSeq n) ^ e) = PowerSeries.coeff (n + 1) v
          rw [hs.2, hconst n, one_pow, mul_one]
          have : (e : A) * (invE * (PowerSeries.coeff (n + 1) v - PowerSeries.coeff (n + 1) (wSeq n ^ e))) =
              PowerSeries.coeff (n + 1) v - PowerSeries.coeff (n + 1) (wSeq n ^ e) := by
            rw [← mul_assoc, hinvE, one_mul]
          rw [this]; ring
        · change PowerSeries.coeff k (step n (wSeq n) ^ e) = PowerSeries.coeff k v
          rw [hs.1 k (by omega)]
          exact ih k (by omega)
    have hstab : ∀ n m : ℕ, n ≤ m → ∀ k ≤ n, PowerSeries.coeff k (wSeq m) = PowerSeries.coeff k (wSeq n) := by
      intro n m hnm
      induction m with
      | zero =>
        have : n = 0 := by omega
        subst this; intro _ _; rfl
      | succ m ih =>
        intro k hk
        by_cases heq : n = m + 1
        · subst heq; rfl
        · have hle : n ≤ m := by omega
          change PowerSeries.coeff k (wSeq m + PowerSeries.monomial (m + 1) _) = PowerSeries.coeff k (wSeq n)
          rw [map_add, PowerSeries.coeff_monomial, if_neg (by omega), add_zero]
          exact ih hle k hk
    let w : PowerSeries A := PowerSeries.mk fun n => PowerSeries.coeff n (wSeq n)
    have hw_const : PowerSeries.constantCoeff w = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.coeff 0 (PowerSeries.mk _) = 1
      rw [PowerSeries.coeff_mk]
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply (wSeq 0)).trans (hconst 0)
    have hw_pow : w ^ e = v := by
      ext n
      have hagree : ∀ k < n + 1, PowerSeries.coeff k w = PowerSeries.coeff k (wSeq n) := by
        intro k hk
        change PowerSeries.coeff k (PowerSeries.mk _) = _
        rw [PowerSeries.coeff_mk]
        exact (hstab k n (by omega) k le_rfl).symm
      rw [coeff_pow_eq_of_lt w (wSeq n) e (n + 1) hagree n (by omega)]
      exact hmatch n n le_rfl
    exact ⟨w, hw_const, hw_pow⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ e he hu v hv
    obtain ⟨w, hcw, hpw⟩ := hexists A e he hu v hv
    exact ⟨w, ⟨hcw, hpw⟩, fun w' ⟨hcw', hpw'⟩ =>
      eth_root_unique e he hu w' w hcw' hcw (hpw'.trans hpw.symm)⟩
  · intro A _ e u0 v t s he hu hv hrel
    obtain ⟨w, hcw, hpw⟩ := hexists A e he hu v hv
    refine ⟨s * w, ?_, w, hcw, rfl⟩
    rw [mul_pow, hpw]
    calc PowerSeries.C (u0 : A) * (s ^ e * v) = PowerSeries.C (u0 : A) * v * s ^ e := by ring
      _ = t := hrel
  · intro A _ e w1 w2 he hu hc1 hc2 hp
    exact eth_root_unique e he hu w1 w2 hc1 hc2 hp
  · rintro ⟨w, hw⟩
    have hc := congrArg (PowerSeries.coeff 1) hw
    rw [pow_two, PowerSeries.coeff_mul] at hc
    have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (1 : ℕ),
        PowerSeries.coeff x.1 w * PowerSeries.coeff x.2 w = 0 := by
      have hset : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by
        ext ⟨a, b⟩
        simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [hset, Finset.sum_pair (by decide)]
      have hchar : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
      exact hchar _ _
    rw [hsum] at hc
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X] at hc
  · intro M e hM he hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hMunit : IsUnit ((M : ℤ) : Localization.Away (M : ℤ)) := by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (M : ℤ)) (M : ℤ)
    have hprod : ((e : ℕ) : Localization.Away (M : ℤ)) * ((q : ℕ) : Localization.Away (M : ℤ)) =
        ((M : ℤ) : Localization.Away (M : ℤ)) := by
      have : (M : ℤ) = (e : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [this]; push_cast; rfl
    exact isUnit_of_mul_isUnit_left (hprod ▸ hMunit)
