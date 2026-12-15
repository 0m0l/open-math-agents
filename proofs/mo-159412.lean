import OMAStatements.S_mo_159412
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.AtPrime.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159412.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprime : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have : (Ideal.span {(2 : ℤ)}).IsPrime := hprime
  rcases hmain 2 with ⟨e⟩
  -- Step 1: (Localization.AtPrime (Ideal.span {(2 : ℤ)}))ˣ is countable
  have hcount_loc : Countable (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
    let P := (Ideal.span {(2 : ℤ)}).primeCompl
    have hsurj : Function.Surjective
        (fun p : ℤ × P => IsLocalization.mk' (Localization.AtPrime (Ideal.span {(2 : ℤ)})) p.1 p.2) := by
      intro x
      rcases IsLocalization.mk'_surjective P x with ⟨⟨a, s⟩, h⟩
      exact ⟨⟨a, s⟩, h⟩
    exact hsurj.countable
  have hcount_units : Countable (Localization.AtPrime (Ideal.span {(2 : ℤ)}))ˣ :=
    Function.Injective.countable (f := Units.val) (fun _ _ h => Units.ext h)
  have hcount_padic_units : Countable (ℤ_[2])ˣ :=
    e.symm.injective.countable
  -- Step 2: Construct an injection (ℕ → Bool) → (ℤ_[2])ˣ
  let s : (ℕ → Bool) → ℕ → ℤ := fun f n =>
    1 + ∑ k ∈ Finset.range n, (if f k then (2 : ℤ) ^ (k + 1) else 0)
  have hs_dvd : ∀ (f : ℕ → Bool) (m n : ℕ), n ≤ m → ((2 : ℤ) ^ (n + 1)) ∣ (s f m - s f n) := by
    intro f m n hnm
    have hsub : s f m - s f n =
        ∑ k ∈ Finset.Ico n m, (if f k then (2 : ℤ) ^ (k + 1) else 0) := by
      dsimp only [s]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_Ico_eq_sub _ hnm]
    rw [hsub]
    apply Finset.dvd_sum
    intro k hk
    split_ifs
    · have hkn : n + 1 ≤ k + 1 := Nat.add_le_add_right (Finset.mem_Ico.mp hk).1 1
      exact pow_dvd_pow (2 : ℤ) hkn
    · exact dvd_zero _
  have hs_cauchy : ∀ f : ℕ → Bool, IsCauSeq (padicNorm 2) (fun n => (s f n : ℚ)) := by
    intro f ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : ((2 : ℚ)⁻¹) < 1)
    refine ⟨N, fun m hm => ?_⟩
    have hdvd : ((2 : ℤ) ^ (N + 1)) ∣ (s f m - s f N) := hs_dvd f m N hm
    rcases hdvd with ⟨c, hc⟩
    have hq : (s f m : ℚ) - (s f N : ℚ) = ((2 : ℤ) ^ (N + 1) : ℚ) * (c : ℚ) := by
      exact_mod_cast hc
    rw [hq, padicNorm.mul]
    have hnorm_c : padicNorm 2 (c : ℚ) ≤ 1 := padicNorm.of_int c
    have h2p : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
      simpa using padicNorm.padicNorm_p (p := 2)
    have hnorm_pow : ∀ m : ℕ, padicNorm 2 ((2 : ℚ) ^ m) = ((2 : ℚ)⁻¹) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, padicNorm.mul, ihm, h2p]
    calc padicNorm 2 ((2 : ℤ) ^ (N + 1) : ℚ) * padicNorm 2 (c : ℚ)
        ≤ ((2 : ℚ)⁻¹) ^ (N + 1) * 1 := by
          have hcast : ((2 : ℤ) ^ (N + 1) : ℚ) = (2 : ℚ) ^ (N + 1) := by push_cast; rfl
          rw [hcast, hnorm_pow (N + 1)]
          exact mul_le_mul_of_nonneg_left hnorm_c (by positivity)
      _ = ((2 : ℚ)⁻¹) ^ N * (2 : ℚ)⁻¹ := by rw [mul_one, pow_succ]
      _ ≤ ((2 : ℚ)⁻¹) ^ N * 1 := by
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ < ε := by simpa using hN
  let u : (ℕ → Bool) → ℤ_[2] := fun f => PadicInt.ofIntSeq (s f) (hs_cauchy f)
  have hu_mod : ∀ (f : ℕ → Bool) (n : ℕ),
      PadicInt.toZModPow n (u f) = (s f n : ZMod (2 ^ n)) := by
    intro f n
    have hstep : ∀ i : ℕ, ((2 : ℤ) ^ i) ∣ (s f (i + 1) - s f i) := fun i =>
      dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ i)) (hs_dvd f (i + 1) i (Nat.le_succ i))
    simpa [u] using PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (s f) 2 hstep n
  have hu_unit : ∀ f : ℕ → Bool, IsUnit (u f) := by
    intro f
    have h1 : PadicInt.toZModPow 1 (u f) = 1 := by
      have hm := hu_mod f 1
      have hs1 : (s f 1 : ZMod (2 ^ 1)) = 1 := by
        dsimp only [s]
        rw [Finset.sum_range_one]
        cases f 0 <;> rfl
      exact hm.trans hs1
    have hnot : ¬ ((2 : ℤ_[2]) ∣ u f) := by
      intro hdvd
      rcases hdvd with ⟨c, hc⟩
      have hm := congrArg (PadicInt.toZModPow 1) hc
      rw [h1, map_mul] at hm
      have h2zero : PadicInt.toZModPow 1 (2 : ℤ_[2]) = 0 := by
        change PadicInt.toZModPow 1 ((2 : ℕ) : ℤ_[2]) = 0
        rw [map_natCast]
        rfl
      rw [h2zero, zero_mul] at hm
      exact one_ne_zero hm
    have hnorm : ‖u f‖ = 1 := by
      by_contra hne
      have hlt : ‖u f‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne
      have hdvd : (2 : ℤ_[2]) ∣ u f := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      exact hnot hdvd
    exact PadicInt.isUnit_iff.mpr hnorm
  let uUnit : (ℕ → Bool) → (ℤ_[2])ˣ := fun f => (hu_unit f).unit
  have hu_inj : Function.Injective uUnit := by
    intro f g hfg
    have hueq : u f = u g := congrArg Units.val hfg
    by_contra hne
    have hex : ∃ k : ℕ, f k ≠ g k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    classical
    let k := Nat.find hex
    have hk_ne : f k ≠ g k := Nat.find_spec hex
    have hk_lt : ∀ j < k, f j = g j := fun j hj => by
      by_contra hfj
      exact Nat.find_min hex hj hfj
    have hsum_eq : ∑ j ∈ Finset.range k, (if f j then (2 : ℤ) ^ (j + 1) else 0) =
        ∑ j ∈ Finset.range k, (if g j then (2 : ℤ) ^ (j + 1) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hk_lt j (Finset.mem_range.mp hj)]
    have hmod := congrArg (PadicInt.toZModPow (k + 2)) hueq
    rw [hu_mod f (k + 2), hu_mod g (k + 2)] at hmod
    have hsub_zero : ((s f (k + 2) - s g (k + 2) : ℤ) : ZMod (2 ^ (k + 2))) = 0 := by
      push_cast
      rw [hmod, sub_self]
    have hdvd2 : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (s f (k + 2) - s g (k + 2)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub_zero
    have hfstep : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (s f (k + 2) - s f (k + 1)) := by
      simpa using hs_dvd f (k + 2) (k + 1) (Nat.le_succ _)
    have hgstep : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (s g (k + 2) - s g (k + 1)) := by
      simpa using hs_dvd g (k + 2) (k + 1) (Nat.le_succ _)
    have hdvd : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (s f (k + 1) - s g (k + 1)) := by
      have heq : s f (k + 1) - s g (k + 1) =
          (s f (k + 2) - s g (k + 2)) - (s f (k + 2) - s f (k + 1)) + (s g (k + 2) - s g (k + 1)) := by
        ring
      rw [heq]
      exact dvd_add (dvd_sub hdvd2 hfstep) hgstep
    have hdiff : s f (k + 1) - s g (k + 1) =
        (if f k then (2 : ℤ) ^ (k + 1) else 0) - (if g k then (2 : ℤ) ^ (k + 1) else 0) := by
      dsimp only [s]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq]
      ring
    rw [hdiff] at hdvd
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := by positivity
    cases hfk : f k <;> cases hgk : g k
    · exact hk_ne (by rw [hfk, hgk])
    · simp only [hfk, hgk, Bool.false_eq_true, ↓reduceIte, zero_sub, dvd_neg] at hdvd
      have hle : ((2 ^ (k + 2) : ℕ) : ℤ) ≤ (2 : ℤ) ^ (k + 1) := Int.le_of_dvd hpos hdvd
      have hlt : (2 : ℤ) ^ (k + 1) < ((2 ^ (k + 2) : ℕ) : ℤ) := by
        push_cast
        have hstep : (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 1) * 2 := pow_succ (2 : ℤ) (k + 1)
        linarith
      linarith
    · simp only [hfk, hgk, Bool.false_eq_true, ↓reduceIte, sub_zero] at hdvd
      have hle : ((2 ^ (k + 2) : ℕ) : ℤ) ≤ (2 : ℤ) ^ (k + 1) := Int.le_of_dvd hpos hdvd
      have hlt : (2 : ℤ) ^ (k + 1) < ((2 ^ (k + 2) : ℕ) : ℤ) := by
        push_cast
        have hstep : (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 1) * 2 := pow_succ (2 : ℤ) (k + 1)
        linarith
      linarith
    · exact hk_ne (by rw [hfk, hgk])
  -- Step 3: Cantor diagonal contradiction
  have hcount_fun : Countable (ℕ → Bool) := hu_inj.countable
  obtain ⟨ι, hι⟩ := exists_injective_nat (ℕ → Bool)
  classical
  let diag : ℕ → Bool := fun n =>
    if h : ∃ f : ℕ → Bool, ι f = n then !(Classical.choose h n) else false
  have hdiag_spec : diag (ι diag) = !(diag (ι diag)) := by
    have hex : ∃ f : ℕ → Bool, ι f = ι diag := ⟨diag, rfl⟩
    conv_lhs => simp only [diag]
    rw [dif_pos hex]
    have hch : Classical.choose hex = diag := hι (Classical.choose_spec hex)
    rw [hch]
  cases hval : diag (ι diag) <;> simp [hval] at hdiag_spec
