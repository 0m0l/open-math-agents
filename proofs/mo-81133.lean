import OMAStatements.S_mo_81133

open OMA.S_mo_81133

namespace OMA.P_mo_81133

section BasicDVR

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private lemma maxIdeal_eq_span_two (h2 : Irreducible (2 : O)) :
    IsLocalRing.maximalIdeal O = Ideal.span {(2 : O)} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer (2 : O)).mp h2

private lemma residue_eq_zero_iff_dvd (h2 : Irreducible (2 : O)) (x : O) :
    IsLocalRing.residue O x = 0 ↔ (2 : O) ∣ x := by
  rw [IsLocalRing.residue_eq_zero_iff, maxIdeal_eq_span_two h2, Ideal.mem_span_singleton]

private lemma residue_eq_iff_dvd_sub (h2 : Irreducible (2 : O)) (x y : O) :
    IsLocalRing.residue O x = IsLocalRing.residue O y ↔ (2 : O) ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_dvd h2]

private lemma isUnit_of_not_dvd (h2 : Irreducible (2 : O)) {x : O} (hx : ¬ (2 : O) ∣ x) :
    IsUnit x := by
  rw [← IsLocalRing.notMem_maximalIdeal, maxIdeal_eq_span_two h2, Ideal.mem_span_singleton]
  exact hx

private lemma isUnit_one_add_two_mul (h2 : Irreducible (2 : O)) (w : O) :
    IsUnit (1 + 2 * w) := by
  apply isUnit_of_not_dvd h2
  intro h
  have h1 : (2 : O) ∣ 1 := by
    have := dvd_sub h (dvd_mul_right (2 : O) w)
    simpa using this
  exact h2.not_isUnit (isUnit_of_dvd_one h1)

private lemma charP_residueField (h2 : Irreducible (2 : O)) :
    CharP (IsLocalRing.ResidueField O) 2 := by
  have h0 : ((2 : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    have hres : IsLocalRing.residue O (2 : O) = 0 := (residue_eq_zero_iff_dvd h2 2).mpr dvd_rfl
    rw [Nat.cast_ofNat, ← map_ofNat (IsLocalRing.residue O) 2]
    exact hres
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h0

private lemma frobenius_surjective_residueField (h2 : Irreducible (2 : O))
    [Finite (IsLocalRing.ResidueField O)] (y : IsLocalRing.ResidueField O) :
    ∃ x : IsLocalRing.ResidueField O, x ^ 2 = y := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  have hinj : Function.Injective (fun x : IsLocalRing.ResidueField O => x ^ 2) := by
    intro a b hab
    dsimp only at hab
    have hsq : (a - b) ^ 2 = 0 := by
      rw [CharTwo.sub_eq_add, add_pow_char a b 2, hab, CharTwo.add_self_eq_zero]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  exact Finite.injective_iff_surjective.mp hinj y

private lemma exists_sq_residue_eq (h2 : Irreducible (2 : O))
    [Finite (IsLocalRing.ResidueField O)] (a : O) :
    ∃ x : O, IsLocalRing.residue O (x ^ 2) = IsLocalRing.residue O a := by
  obtain ⟨y, hy⟩ := frobenius_surjective_residueField h2 (IsLocalRing.residue O a)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, by simpa [map_pow] using hy⟩

private lemma residue_two_eq_zero (h2 : Irreducible (2 : O)) :
    IsLocalRing.residue O 2 = 0 :=
  (residue_eq_zero_iff_dvd h2 2).mpr dvd_rfl

private lemma residue_add_self (h2 : Irreducible (2 : O)) (x : IsLocalRing.ResidueField O) :
    x + x = 0 := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  exact CharTwo.add_self_eq_zero x

private lemma residue_neg (h2 : Irreducible (2 : O)) (x : IsLocalRing.ResidueField O) :
    -x = x := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  exact CharTwo.neg_eq x

private lemma residue_sub (h2 : Irreducible (2 : O)) (x y : IsLocalRing.ResidueField O) :
    x - y = x + y := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  exact CharTwo.sub_eq_add x y

end BasicDVR

section TraceArtinSchreier

variable (k : Type*) [Field k] [Finite k] [CharP k 2] [Algebra (ZMod 2) k]

omit [CharP k 2] in
private lemma trace_sq_eq (x : k) :
    Algebra.trace (ZMod 2) k (x ^ 2) = Algebra.trace (ZMod 2) k x := by
  haveI : Fintype k := Fintype.ofFinite k
  haveI : FiniteDimensional (ZMod 2) k := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (ZMod 2) k := Algebra.IsAlgebraic.of_finite (ZMod 2) k
  let e : k ≃ₐ[ZMod 2] k := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) k
  have he : e x = x ^ 2 := by
    change x ^ Fintype.card (ZMod 2) = x ^ 2
    simp
  rw [← he]
  exact Algebra.trace_eq_of_algEquiv e x

private lemma trace_sq_add_self (x : k) :
    Algebra.trace (ZMod 2) k (x ^ 2 + x) = 0 := by
  rw [map_add, trace_sq_eq]
  exact CharTwo.add_self_eq_zero _

private lemma trace_eq_zero_iff_exists_sq_add (c : k) :
    Algebra.trace (ZMod 2) k c = 0 ↔ ∃ t : k, t ^ 2 + t = c := by
  constructor
  · intro hc
    have : Fintype k := Fintype.ofFinite k
    have : FiniteDimensional (ZMod 2) k := Module.Finite.of_finite
    let P : k →ₗ[ZMod 2] k :=
      { toFun := fun t => t ^ 2 + t
        map_add' := fun x y => by
          have hsq : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_char x y 2
          rw [hsq]
          ring
        map_smul' := fun r x => by
          have hr : r ^ 2 = r := by revert r; decide
          simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, ← map_pow, hr, mul_add] }
    have hker : LinearMap.ker P = Submodule.span (ZMod 2) {(1 : k)} := by
      ext t
      simp only [LinearMap.mem_ker, Submodule.mem_span_singleton, Algebra.smul_def, mul_one]
      change t ^ 2 + t = 0 ↔ ∃ a : ZMod 2, algebraMap (ZMod 2) k a = t
      constructor
      · intro ht
        have hfac : t * (t + 1) = 0 := by
          calc t * (t + 1) = t ^ 2 + t := by ring
            _ = 0 := ht
        rcases mul_eq_zero.mp hfac with rfl | h1
        · exact ⟨0, map_zero _⟩
        · refine ⟨1, ?_⟩
          rw [map_one]
          have : t = -1 := eq_neg_of_add_eq_zero_left h1
          rw [this, CharTwo.neg_eq]
      · rintro ⟨a, rfl⟩
        have ha : a = 0 ∨ a = 1 := by revert a; decide
        rcases ha with rfl | rfl
        · simp
        · simp [CharTwo.add_self_eq_zero]
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker P) = 1 := by
      rw [hker, finrank_span_singleton (one_ne_zero : (1 : k) ≠ 0)]
    have hle : LinearMap.range P ≤ LinearMap.ker (Algebra.trace (ZMod 2) k) := by
      rintro y ⟨t, rfl⟩
      exact trace_sq_add_self k t
    have htr_surj : Function.Surjective (Algebra.trace (ZMod 2) k) :=
      Algebra.trace_surjective (ZMod 2) k
    have htr_range : LinearMap.range (Algebra.trace (ZMod 2) k) = ⊤ :=
      LinearMap.range_eq_top.mpr htr_surj
    have htr_range_dim : Module.finrank (ZMod 2) (LinearMap.range (Algebra.trace (ZMod 2) k)) = 1 := by
      rw [htr_range, finrank_top, Module.finrank_self]
    have h1 := LinearMap.finrank_range_add_finrank_ker P
    have h2 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod 2) k)
    have heq_dim : Module.finrank (ZMod 2) (LinearMap.range P) =
        Module.finrank (ZMod 2) (LinearMap.ker (Algebra.trace (ZMod 2) k)) := by
      omega
    have heq_sub : LinearMap.range P = LinearMap.ker (Algebra.trace (ZMod 2) k) :=
      Submodule.eq_of_le_of_finrank_eq hle heq_dim
    have hmem : c ∈ LinearMap.range P := by
      rw [heq_sub]
      exact hc
    exact hmem
  · rintro ⟨t, rfl⟩
    exact trace_sq_add_self k t

end TraceArtinSchreier

section HenselSq

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

private def henselStep (p : O × O × O) (n : ℕ) : O × O × O :=
  let z := p.1
  let e := p.2.1
  let d := p.2.2
  (z + 2 ^ (n + 2) * d, e + 2 ^ (n + 1) * d, -(e * d + 2 ^ n * d ^ 2))

private def henselSeq (d : O) : ℕ → O × O × O
  | 0 => (1, 0, d)
  | n + 1 => henselStep (henselSeq d n) n

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
private lemma henselSeq_spec (d : O) (n : ℕ) :
    (henselSeq d n).1 = 1 + 2 * (henselSeq d n).2.1 ∧
    1 + 8 * d - (henselSeq d n).1 ^ 2 = 2 ^ (n + 3) * (henselSeq d n).2.2 := by
  induction n with
  | zero =>
    refine ⟨by simp [henselSeq], ?_⟩
    simp only [henselSeq, zero_add]
    ring
  | succ n ih =>
    rcases ih with ⟨hz, hsq⟩
    simp only [henselSeq, henselStep]
    constructor
    · rw [hz]
      ring
    · calc
        1 + 8 * d - ((henselSeq d n).1 + 2 ^ (n + 2) * (henselSeq d n).2.2) ^ 2
            = (1 + 8 * d - (henselSeq d n).1 ^ 2) -
              2 * (henselSeq d n).1 * (2 ^ (n + 2) * (henselSeq d n).2.2) -
              (2 ^ (n + 2) * (henselSeq d n).2.2) ^ 2 := by ring
        _ = 2 ^ (n + 3) * (henselSeq d n).2.2 -
            2 * (1 + 2 * (henselSeq d n).2.1) * (2 ^ (n + 2) * (henselSeq d n).2.2) -
            (2 ^ (n + 2) * (henselSeq d n).2.2) ^ 2 := by rw [hsq, hz]
        _ = 2 ^ (n + 1 + 3) * -((henselSeq d n).2.1 * (henselSeq d n).2.2 +
            2 ^ n * (henselSeq d n).2.2 ^ 2) := by ring

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
private lemma smodEq_iff_pow_two_dvd (h2 : Irreducible (2 : O)) (n : ℕ) (x y : O) :
    x ≡ y [SMOD (IsLocalRing.maximalIdeal O ^ n • ⊤ : Submodule O O)] ↔ (2 : O) ^ n ∣ (x - y) := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, maxIdeal_eq_span_two h2,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private lemma exists_sq_eq_one_add_eight_mul (h2 : Irreducible (2 : O)) (d : O) :
    ∃ z : O, z ^ 2 = 1 + 8 * d := by
  let f : ℕ → O := fun n => (henselSeq d n).1
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (IsLocalRing.maximalIdeal O ^ m • ⊤ : Submodule O O)] := by
    intro m n hmn
    rw [smodEq_iff_pow_two_dvd h2]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (2 : O) ^ m ∣ (f (m + k) - f (m + k + 1)) := by
        have : f (m + k) - f (m + k + 1) = -(2 ^ (m + k + 2) * (henselSeq d (m + k)).2.2) := by
          simp [f, henselSeq, henselStep]
        rw [this, dvd_neg]
        refine dvd_mul_of_dvd_left ?_ _
        exact pow_dvd_pow 2 (by omega)
      have hsum : f m - f (m + (k + 1)) = (f m - f (m + k)) + (f (m + k) - f (m + k + 1)) := by
        rw [← Nat.add_assoc]
        ring
      rw [hsum]
      exact dvd_add (ih (Nat.le_add_right m k)) hstep
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' f hcauchy
  refine ⟨L, ?_⟩
  rw [← sub_eq_zero]
  apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal O)
  intro n
  rw [smodEq_iff_pow_two_dvd h2, sub_zero]
  have hLn : (2 : O) ^ n ∣ (f n - L) := (smodEq_iff_pow_two_dvd h2 n (f n) L).mp (hL n)
  have hfn : (2 : O) ^ n ∣ (1 + 8 * d - (f n) ^ 2) := by
    have := (henselSeq_spec d n).2
    change 1 + 8 * d - (f n) ^ 2 = 2 ^ (n + 3) * (henselSeq d n).2.2 at this
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have hid : L ^ 2 - (1 + 8 * d) = -(f n - L) * (f n + L) - (1 + 8 * d - (f n) ^ 2) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr hLn) _) hfn

end HenselSq

section UnramifiedDecomp

variable {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (IsLocalRing.ResidueField O)]
  [Field F] [Algebra O F] [IsFractionRing O F]

omit [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] in
private lemma algebraMap_two_ne_zero (h2 : Irreducible (2 : O)) : (2 : F) ≠ 0 := by
  intro h0
  exact h2.ne_zero (IsFractionRing.injective O F (by rw [map_ofNat, map_zero]; exact h0))

private lemma exists_unramifiedDecomp (h2 : Irreducible (2 : O)) (a : F) (ha : a ≠ 0) :
    ∃ m : ℤ, ∃ u : Oˣ, ∃ r w x₀ s : O, IsUnramifiedDecomp O F a m u r w x₀ s := by
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := O) a
  have hy0 : (y : O) ≠ 0 := nonZeroDivisors.ne_zero hy
  have hx0 : x ≠ 0 := by
    intro h0
    apply ha
    rw [← hxy, h0, map_zero, zero_div]
  obtain ⟨i, u₁, hu₁⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 h2
  obtain ⟨j, u₂, hu₂⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 h2
  let m : ℤ := (i : ℤ) - (j : ℤ)
  let u : Oˣ := u₁⁻¹ * u₂
  have h2F : (2 : F) ≠ 0 := algebraMap_two_ne_zero (O := O) (F := F) h2
  have ha_eq : a = (2 : F) ^ m * algebraMap O F (u : O) := by
    have hxF : algebraMap O F x * algebraMap O F (u₁ : O) = (2 : F) ^ i := by
      have := congrArg (algebraMap O F) hu₁
      simpa [map_mul, map_pow, map_ofNat] using this
    have hyF : algebraMap O F y * algebraMap O F (u₂ : O) = (2 : F) ^ j := by
      have := congrArg (algebraMap O F) hu₂
      simpa [map_mul, map_pow, map_ofNat] using this
    have hu₁F : algebraMap O F (u₁ : O) ≠ 0 := by
      intro h0
      exact u₁.ne_zero (IsFractionRing.injective O F (by rw [map_zero]; exact h0))
    have hu₂F : algebraMap O F (u₂ : O) ≠ 0 := by
      intro h0
      exact u₂.ne_zero (IsFractionRing.injective O F (by rw [map_zero]; exact h0))
    have huF : algebraMap O F (u : O) = algebraMap O F (u₂ : O) / algebraMap O F (u₁ : O) := by
      rw [eq_div_iff hu₁F, ← map_mul]
      congr 1
      change (u₁⁻¹ * u₂ : Oˣ).val * u₁.val = u₂.val
      rw [← Units.val_mul, mul_assoc, mul_comm u₂ u₁, ← mul_assoc, inv_mul_cancel, one_mul]
    have hxF' : algebraMap O F x = (2 : F) ^ i / algebraMap O F (u₁ : O) :=
      eq_div_of_mul_eq hu₁F hxF
    have hyF' : algebraMap O F y = (2 : F) ^ j / algebraMap O F (u₂ : O) :=
      eq_div_of_mul_eq hu₂F hyF
    rw [← hxy, hxF', hyF', huF, zpow_sub₀ h2F, zpow_natCast, zpow_natCast]
    field_simp [h2F, hu₁F, hu₂F]
  obtain ⟨r, hr_res⟩ := exists_sq_residue_eq h2 (u : O)
  have hr_unit : IsUnit r := by
    apply isUnit_of_not_dvd h2
    intro hdvd
    have hr0 : IsLocalRing.residue O r = 0 := (residue_eq_zero_iff_dvd h2 r).mpr hdvd
    have hu0 : IsLocalRing.residue O (u : O) = 0 := by
      rw [← hr_res, map_pow, hr0, zero_pow two_ne_zero]
    have hu_dvd : (2 : O) ∣ (u : O) := (residue_eq_zero_iff_dvd h2 _).mp hu0
    exact h2.not_isUnit (isUnit_of_dvd_unit hu_dvd u.isUnit)
  obtain ⟨t, ht⟩ := (residue_eq_iff_dvd_sub h2 (u : O) (r ^ 2)).mp hr_res.symm
  obtain ⟨ru, rfl⟩ := hr_unit
  let w : O := (ru⁻¹ : Oˣ) ^ 2 * t
  have hu_decomp : (u : O) = (ru : O) ^ 2 * (1 + 2 * w) := by
    have hsub : (u : O) = (ru : O) ^ 2 + 2 * t := by linear_combination ht
    rw [hsub]
    dsimp [w]
    have hmul : (ru : O) ^ 2 * ((ru⁻¹ : Oˣ) : O) ^ 2 = 1 := by
      rw [← mul_pow]
      simp
    calc (ru : O) ^ 2 + 2 * t = (ru : O) ^ 2 + 2 * (1 * t) := by ring
      _ = (ru : O) ^ 2 + 2 * (((ru : O) ^ 2 * ((ru⁻¹ : Oˣ) : O) ^ 2) * t) := by rw [hmul]
      _ = (ru : O) ^ 2 * (1 + 2 * (((ru⁻¹ : Oˣ) : O) ^ 2 * t)) := by ring
  obtain ⟨x₀, hx₀_res⟩ := exists_sq_residue_eq h2 w
  have hx₀w_dvd : (2 : O) ∣ (x₀ ^ 2 + w) := by
    rw [← residue_eq_zero_iff_dvd h2, map_add, hx₀_res]
    exact residue_add_self h2 _
  obtain ⟨s, hs⟩ := hx₀w_dvd
  exact ⟨m, u, ru, w, x₀, s, ha_eq, ru.isUnit, hr_res, hu_decomp, hx₀_res, hs⟩

end UnramifiedDecomp

section HilbertSymbolCases

private def HasSol (F : Type*) [Field F] (a b : F) : Prop :=
  ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2

private lemma hilbertSymbol_eq_ite {F : Type*} [Field F] {a b : F} {P : Prop} [Decidable P]
    (h : HasSol F a b ↔ P) :
    hilbertSymbol F a b = if P then 1 else -1 := by
  unfold hilbertSymbol
  by_cases hP : P
  · have hS : HasSol F a b := h.mpr hP
    simp [hP, show ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 from hS]
  · have hS : ¬ HasSol F a b := fun hs => hP (h.mp hs)
    simp [hP, show ¬ ∃ x y z : F, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 from hS]

private lemma hasSol_symm {F : Type*} [Field F] (a b : F) :
    HasSol F a b ↔ HasSol F b a := by
  constructor <;> rintro ⟨x, y, z, hne, heq⟩
  · exact ⟨y, x, z, by tauto, by linear_combination heq⟩
  · exact ⟨y, x, z, by tauto, by linear_combination heq⟩

private lemma hasSol_mul_sq_left {F : Type*} [Field F] {a b c : F} (hc : c ≠ 0) :
    HasSol F (a * c ^ 2) b ↔ HasSol F a b := by
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨c * x, y, z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · left; exact mul_ne_zero hc hx
      · right; left; exact hy
      · right; right; exact hz
    · linear_combination heq
  · rintro ⟨x, y, z, hne, heq⟩
    refine ⟨x / c, y, z, ?_, ?_⟩
    · rcases hne with hx | hy | hz
      · left; exact div_ne_zero hx hc
      · right; left; exact hy
      · right; right; exact hz
    · have : a * c ^ 2 * (x / c) ^ 2 = a * x ^ 2 := by field_simp [hc]
      rw [this]
      exact heq

private lemma hasSol_mul_sq_right {F : Type*} [Field F] {a b c : F} (hc : c ≠ 0) :
    HasSol F a (b * c ^ 2) ↔ HasSol F a b := by
  rw [hasSol_symm, hasSol_mul_sq_left hc, hasSol_symm]

variable {O F : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Finite (IsLocalRing.ResidueField O)]
  [Field F] [Algebra O F] [IsFractionRing O F]

omit [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Finite (IsLocalRing.ResidueField O)] in
private lemma prim_descend (h2 : Irreducible (2 : O)) (a b : O) :
    ∀ n : ℕ, ∀ x y z : O,
      (¬ (2 : O) ^ (n + 1) ∣ x ∨ ¬ (2 : O) ^ (n + 1) ∣ y ∨ ¬ (2 : O) ^ (n + 1) ∣ z) →
      a * x ^ 2 + b * y ^ 2 = z ^ 2 →
      ∃ x' y' z' : O, (¬ (2 : O) ∣ x' ∨ ¬ (2 : O) ∣ y' ∨ ¬ (2 : O) ∣ z') ∧
        a * x' ^ 2 + b * y' ^ 2 = z' ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro x y z hnd heq
    exact ⟨x, y, z, by simpa using hnd, heq⟩
  | succ n ih =>
    intro x y z hnd heq
    by_cases hp : ¬ (2 : O) ∣ x ∨ ¬ (2 : O) ∣ y ∨ ¬ (2 : O) ∣ z
    · exact ⟨x, y, z, hp, heq⟩
    · push Not at hp
      obtain ⟨⟨x₁, rfl⟩, ⟨y₁, rfl⟩, ⟨z₁, rfl⟩⟩ := hp
      have heq1 : a * x₁ ^ 2 + b * y₁ ^ 2 = z₁ ^ 2 := by
        have h4 : (2 : O) ^ 2 * (a * x₁ ^ 2 + b * y₁ ^ 2) = (2 : O) ^ 2 * z₁ ^ 2 := by
          linear_combination heq
        exact mul_left_cancel₀ (pow_ne_zero 2 h2.ne_zero) h4
      have hnd1 : ¬ (2 : O) ^ (n + 1) ∣ x₁ ∨ ¬ (2 : O) ^ (n + 1) ∣ y₁ ∨ ¬ (2 : O) ^ (n + 1) ∣ z₁ := by
        have aux : ∀ w : O, ¬ (2 : O) ^ (n + 1 + 1) ∣ (2 * w) → ¬ (2 : O) ^ (n + 1) ∣ w := by
          intro w hnw hw
          apply hnw
          obtain ⟨q, rfl⟩ := hw
          exact ⟨q, by ring⟩
        rcases hnd with h | h | h
        · left; exact aux x₁ h
        · right; left; exact aux y₁ h
        · right; right; exact aux z₁ h
      exact ih x₁ y₁ z₁ hnd1 heq1

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)] in
private lemma not_pow_dvd_of_ne_zero (h2 : Irreducible (2 : O)) {x : O} (hx : x ≠ 0) :
    ∃ n : ℕ, ¬ (2 : O) ^ (n + 1) ∣ x := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx h2
  refine ⟨n, fun hdvd => ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (2 : O) ^ n * 1 = (2 : O) ^ n * (2 * (q * (u : O))) := by
    calc (2 : O) ^ n * 1 = (2 : O) ^ n := mul_one _
      _ = x * (u : O) := hu.symm
      _ = ((2 : O) ^ (n + 1) * q) * (u : O) := by rw [hq]
      _ = (2 : O) ^ n * (2 * (q * (u : O))) := by ring
  have h2one : (1 : O) = 2 * (q * (u : O)) := mul_left_cancel₀ (pow_ne_zero n h2.ne_zero) h1
  exact h2.not_isUnit (isUnit_of_dvd_one ⟨q * (u : O), h2one⟩)

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)] in
private lemma hasSol_iff_primitive (h2 : Irreducible (2 : O)) (a b : O) :
    HasSol F (algebraMap O F a) (algebraMap O F b) ↔
      ∃ x y z : O, (¬ (2 : O) ∣ x ∨ ¬ (2 : O) ∣ y ∨ ¬ (2 : O) ∣ z) ∧
        a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  constructor
  · rintro ⟨x, y, z, hne, heq⟩
    obtain ⟨x₁, dx, hdx, hxeq⟩ := IsFractionRing.div_surjective (A := O) x
    obtain ⟨y₁, dy, hdy, hyeq⟩ := IsFractionRing.div_surjective (A := O) y
    obtain ⟨z₁, dz, hdz, hzeq⟩ := IsFractionRing.div_surjective (A := O) z
    have hdx0 : (dx : O) ≠ 0 := nonZeroDivisors.ne_zero hdx
    have hdy0 : (dy : O) ≠ 0 := nonZeroDivisors.ne_zero hdy
    have hdz0 : (dz : O) ≠ 0 := nonZeroDivisors.ne_zero hdz
    have hdxF : algebraMap O F dx ≠ 0 := fun h => hdx0 (IsFractionRing.injective O F (by simpa using h))
    have hdyF : algebraMap O F dy ≠ 0 := fun h => hdy0 (IsFractionRing.injective O F (by simpa using h))
    have hdzF : algebraMap O F dz ≠ 0 := fun h => hdz0 (IsFractionRing.injective O F (by simpa using h))
    let X : O := x₁ * dy * dz
    let Y : O := y₁ * dx * dz
    let Z : O := z₁ * dx * dy
    have heqO : a * X ^ 2 + b * Y ^ 2 = Z ^ 2 := by
      apply IsFractionRing.injective O F
      simp only [map_add, map_mul, map_pow, X, Y, Z]
      rw [← hxeq, ← hyeq, ← hzeq] at heq
      have hmul := congrArg (· * (algebraMap O F dx * algebraMap O F dy * algebraMap O F dz) ^ 2) heq
      have hL : (algebraMap O F a * (algebraMap O F x₁ / algebraMap O F dx) ^ 2 +
          algebraMap O F b * (algebraMap O F y₁ / algebraMap O F dy) ^ 2) *
          (algebraMap O F dx * algebraMap O F dy * algebraMap O F dz) ^ 2 =
          algebraMap O F a * (algebraMap O F x₁ * algebraMap O F dy * algebraMap O F dz) ^ 2 +
          algebraMap O F b * (algebraMap O F y₁ * algebraMap O F dx * algebraMap O F dz) ^ 2 := by
        field_simp [hdxF, hdyF, hdzF]
      have hR : (algebraMap O F z₁ / algebraMap O F dz) ^ 2 *
          (algebraMap O F dx * algebraMap O F dy * algebraMap O F dz) ^ 2 =
          (algebraMap O F z₁ * algebraMap O F dx * algebraMap O F dy) ^ 2 := by
        field_simp [hdxF, hdyF, hdzF]
      rw [hL, hR] at hmul
      exact hmul
    have hneO : X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0 := by
      rcases hne with hx | hy | hz
      · left
        have hx1 : x₁ ≠ 0 := by
          intro h0; apply hx; rw [← hxeq, h0, map_zero, zero_div]
        exact mul_ne_zero (mul_ne_zero hx1 hdy0) hdz0
      · right; left
        have hy1 : y₁ ≠ 0 := by
          intro h0; apply hy; rw [← hyeq, h0, map_zero, zero_div]
        exact mul_ne_zero (mul_ne_zero hy1 hdx0) hdz0
      · right; right
        have hz1 : z₁ ≠ 0 := by
          intro h0; apply hz; rw [← hzeq, h0, map_zero, zero_div]
        exact mul_ne_zero (mul_ne_zero hz1 hdx0) hdy0
    rcases hneO with hX | hY | hZ
    · obtain ⟨n, hn⟩ := not_pow_dvd_of_ne_zero h2 hX
      exact prim_descend h2 a b n X Y Z (Or.inl hn) heqO
    · obtain ⟨n, hn⟩ := not_pow_dvd_of_ne_zero h2 hY
      exact prim_descend h2 a b n X Y Z (Or.inr (Or.inl hn)) heqO
    · obtain ⟨n, hn⟩ := not_pow_dvd_of_ne_zero h2 hZ
      exact prim_descend h2 a b n X Y Z (Or.inr (Or.inr hn)) heqO
  · rintro ⟨x, y, z, hnd, heq⟩
    refine ⟨algebraMap O F x, algebraMap O F y, algebraMap O F z, ?_, ?_⟩
    · rcases hnd with hx | hy | hz
      · left; intro h; exact hx (by have := IsFractionRing.injective O F (by simpa using h); rw [this]; exact dvd_zero 2)
      · right; left; intro h; exact hy (by have := IsFractionRing.injective O F (by simpa using h); rw [this]; exact dvd_zero 2)
      · right; right; intro h; exact hz (by have := IsFractionRing.injective O F (by simpa using h); rw [this]; exact dvd_zero 2)
    · have := congrArg (algebraMap O F) heq
      simpa [map_add, map_mul, map_pow] using this

private lemma case_00 (h2 : Irreducible (2 : O))
    [Algebra (ZMod 2) (IsLocalRing.ResidueField O)] (w_u w_v : O) :
    HasSol F (algebraMap O F (1 + 2 * w_u)) (algebraMap O F (1 + 2 * w_v)) ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  rw [hasSol_iff_primitive h2, trace_eq_zero_iff_exists_sq_add]
  constructor
  · rintro ⟨x, y, z, hprim, heq⟩
    have hz_mod : IsLocalRing.residue O (z - (x + y)) = 0 := by
      have hsq : IsLocalRing.residue O (z - (x + y)) ^ 2 = 0 := by
        have hres := congrArg (IsLocalRing.residue O) heq
        simp only [map_add, map_mul, map_pow, map_one, residue_two_eq_zero h2, zero_mul,
          add_zero, one_mul] at hres
        rw [map_sub, map_add, residue_sub h2, add_pow_char _ _ 2, add_pow_char _ _ 2, ← hres]
        exact residue_add_self h2 _
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨t, ht⟩ := (residue_eq_zero_iff_dvd h2 _).mp hz_mod
    have hz_eq : z = x + y + 2 * t := by linear_combination ht
    have hdiv2 : w_u * x ^ 2 + w_v * y ^ 2 = x * y + 2 * t * (x + y) + 2 * t ^ 2 := by
      apply mul_left_cancel₀ h2.ne_zero
      linear_combination heq + (by rw [hz_eq]; ring : z ^ 2 - (x + y + 2 * t) ^ 2 = 0)
    have hmod2 : IsLocalRing.residue O w_u * IsLocalRing.residue O x ^ 2 +
        IsLocalRing.residue O w_v * IsLocalRing.residue O y ^ 2 =
        IsLocalRing.residue O x * IsLocalRing.residue O y := by
      have := congrArg (IsLocalRing.residue O) hdiv2
      simpa [map_add, map_mul, map_pow, residue_two_eq_zero h2] using this
    by_cases hx : IsLocalRing.residue O x = 0
    · by_cases hy : IsLocalRing.residue O y = 0
      · exfalso
        have hxd : (2 : O) ∣ x := (residue_eq_zero_iff_dvd h2 x).mp hx
        have hyd : (2 : O) ∣ y := (residue_eq_zero_iff_dvd h2 y).mp hy
        have hzd : (2 : O) ∣ z := by
          rw [hz_eq]
          exact dvd_add (dvd_add hxd hyd) (dvd_mul_right 2 t)
        tauto
      · rw [hx, zero_pow two_ne_zero, mul_zero, zero_add, zero_mul] at hmod2
        have hwv : IsLocalRing.residue O w_v = 0 :=
          (mul_eq_zero.mp hmod2).resolve_right (pow_ne_zero 2 hy)
        exact ⟨0, by simp [hwv]⟩
    · by_cases hy : IsLocalRing.residue O y = 0
      · rw [hy, zero_pow two_ne_zero, mul_zero, add_zero, mul_zero] at hmod2
        have hwu : IsLocalRing.residue O w_u = 0 :=
          (mul_eq_zero.mp hmod2).resolve_right (pow_ne_zero 2 hx)
        exact ⟨0, by simp [hwu]⟩
      · by_cases hwu : IsLocalRing.residue O w_u = 0
        · exact ⟨0, by simp [hwu]⟩
        · refine ⟨IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y, ?_⟩
          have hmul := congrArg (· * (IsLocalRing.residue O w_u / IsLocalRing.residue O y ^ 2)) hmod2
          have hy2 : IsLocalRing.residue O y ^ 2 ≠ 0 := pow_ne_zero 2 hy
          have h1 : (IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y) ^ 2 +
              IsLocalRing.residue O w_u * IsLocalRing.residue O w_v =
              IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y := by
            have hL : (IsLocalRing.residue O w_u * IsLocalRing.residue O x ^ 2 +
                IsLocalRing.residue O w_v * IsLocalRing.residue O y ^ 2) *
                (IsLocalRing.residue O w_u / IsLocalRing.residue O y ^ 2) =
                (IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y) ^ 2 +
                IsLocalRing.residue O w_u * IsLocalRing.residue O w_v := by
              field_simp [hy]
            have hR : IsLocalRing.residue O x * IsLocalRing.residue O y *
                (IsLocalRing.residue O w_u / IsLocalRing.residue O y ^ 2) =
                IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y := by
              field_simp [hy]
            rw [hL, hR] at hmul
            exact hmul
          have hadd := congrArg (· + (IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y) ^ 2) h1
          have h2eq : (IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y) ^ 2 +
              IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y =
              IsLocalRing.residue O w_u * IsLocalRing.residue O w_v := by
            have := congrArg (· + IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y) h1
            -- in char 2, A + B = C implies A + C = B
            have hzero := residue_add_self h2 (IsLocalRing.residue O w_u * IsLocalRing.residue O x / IsLocalRing.residue O y)
            have hzero2 := residue_add_self h2 (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v)
            linear_combination h1 + hzero - hzero2
          exact h2eq
  · rintro ⟨T, hT⟩
    by_cases hwu : IsLocalRing.residue O w_u = 0
    · obtain ⟨w', hw'⟩ := (residue_eq_zero_iff_dvd h2 w_u).mp hwu
      obtain ⟨y₁, hy₁⟩ := exists_sq_residue_eq h2 w'
      have hdvd : (2 : O) ∣ (w' + y₁ ^ 2) := by
        rw [← residue_eq_zero_iff_dvd h2, map_add, hy₁]
        exact residue_add_self h2 _
      obtain ⟨q, hq⟩ := hdvd
      have h8 : (1 + 2 * w_u) * 1 ^ 2 + (1 + 2 * w_v) * (2 * y₁) ^ 2 =
          1 + 8 * (q + w_v * y₁ ^ 2) := by
        rw [hw']
        linear_combination 4 * hq
      obtain ⟨z, hz⟩ := exists_sq_eq_one_add_eight_mul h2 (q + w_v * y₁ ^ 2)
      refine ⟨1, 2 * y₁, z, Or.inl (fun h => h2.not_isUnit (isUnit_of_dvd_one h)), ?_⟩
      rw [h8, hz]
    · obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (T / IsLocalRing.residue O w_u)
      have hmod2 : IsLocalRing.residue O (w_u * x ^ 2 + w_v - x) = 0 := by
        simp only [map_add, map_sub, map_mul, map_pow, hx]
        rw [residue_sub h2]
        have h1 : IsLocalRing.residue O w_u * (T / IsLocalRing.residue O w_u) ^ 2 +
            IsLocalRing.residue O w_v + T / IsLocalRing.residue O w_u =
            (T ^ 2 + T + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) /
              IsLocalRing.residue O w_u := by
          field_simp [hwu]
          ring
        rw [h1, hT, residue_add_self h2, zero_div]
      obtain ⟨c, hc⟩ := (residue_eq_zero_iff_dvd h2 _).mp hmod2
      let X : O := x + 2 * c
      let Z : O := X + 1
      have hdiff : Z ^ 2 - (1 + 2 * w_u) * X ^ 2 =
          (1 + 2 * w_v) - 8 * (w_u * (x * c + c ^ 2)) := by
        dsimp [Z, X]
        linear_combination -2 * hc
      obtain ⟨bu, hbu⟩ := isUnit_one_add_two_mul h2 w_v
      let d : O := -((bu⁻¹ : Oˣ) : O) * (w_u * (x * c + c ^ 2))
      obtain ⟨Y, hY⟩ := exists_sq_eq_one_add_eight_mul h2 d
      have hsol : (1 + 2 * w_u) * X ^ 2 + (1 + 2 * w_v) * Y ^ 2 = Z ^ 2 := by
        have hmul : (1 + 2 * w_v) * d = -(w_u * (x * c + c ^ 2)) := by
          dsimp [d]
          rw [← hbu]
          have : (bu : O) * ((bu⁻¹ : Oˣ) : O) = 1 := by simp
          linear_combination -(w_u * (x * c + c ^ 2)) * this
        rw [hY]
        linear_combination -hdiff + 8 * hmul
      have hY_ndvd : ¬ (2 : O) ∣ Y := by
        intro h2Y
        have h1 : (2 : O) ∣ (1 + 8 * d) := by
          rw [← hY]
          exact dvd_pow h2Y two_ne_zero
        have h2one : (2 : O) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (⟨4, by ring⟩ : (2 : O) ∣ 8) d)
          simpa using this
        exact h2.not_isUnit (isUnit_of_dvd_one h2one)
      exact ⟨X, Y, Z, Or.inr (Or.inl hY_ndvd), hsol⟩

private lemma case_10 (h2 : Irreducible (2 : O))
    [Algebra (ZMod 2) (IsLocalRing.ResidueField O)] (w_u w_v x_v s_v : O)
    (hx_v : x_v ^ 2 + w_v = 2 * s_v) :
    HasSol F (algebraMap O F (2 * (1 + 2 * w_u))) (algebraMap O F (1 + 2 * w_v)) ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  have hxv_res : IsLocalRing.residue O x_v ^ 2 = IsLocalRing.residue O w_v := by
    have h := congrArg (IsLocalRing.residue O) hx_v
    simp only [map_add, map_pow, map_mul, residue_two_eq_zero h2, zero_mul] at h
    have h0 := residue_add_self h2 (IsLocalRing.residue O w_v)
    linear_combination h - h0
  rw [hasSol_iff_primitive h2, trace_eq_zero_iff_exists_sq_add]
  constructor
  · rintro ⟨x, y, z, hprim, heq⟩
    have hz_mod : IsLocalRing.residue O (z - y) = 0 := by
      have hsq : IsLocalRing.residue O (z - y) ^ 2 = 0 := by
        have hres := congrArg (IsLocalRing.residue O) heq
        simp only [map_add, map_mul, map_pow, map_one, residue_two_eq_zero h2, zero_mul,
          zero_add, add_zero, one_mul] at hres
        rw [map_sub, residue_sub h2, add_pow_char _ _ 2, ← hres]
        exact residue_add_self h2 _
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨t, ht⟩ := (residue_eq_zero_iff_dvd h2 _).mp hz_mod
    have hz_eq : z = y + 2 * t := by linear_combination ht
    have hdiv2 : x ^ 2 + 2 * w_u * x ^ 2 + w_v * y ^ 2 = 2 * y * t + 2 * t ^ 2 := by
      apply mul_left_cancel₀ h2.ne_zero
      linear_combination heq + (by rw [hz_eq]; ring : z ^ 2 - (y + 2 * t) ^ 2 = 0)
    have hx_mod : IsLocalRing.residue O (x - x_v * y) = 0 := by
      have hsq : IsLocalRing.residue O (x - x_v * y) ^ 2 = 0 := by
        have hres := congrArg (IsLocalRing.residue O) hdiv2
        simp only [map_add, map_mul, map_pow, residue_two_eq_zero h2, zero_mul, add_zero] at hres
        rw [map_sub, map_mul, residue_sub h2, add_pow_char _ _ 2, mul_pow, hxv_res]
        exact hres
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨r, hr⟩ := (residue_eq_zero_iff_dvd h2 _).mp hx_mod
    have hx_eq : x = x_v * y + 2 * r := by linear_combination hr
    have hy_ne : IsLocalRing.residue O y ≠ 0 := by
      intro hy0
      have hyd : (2 : O) ∣ y := (residue_eq_zero_iff_dvd h2 y).mp hy0
      have hzd : (2 : O) ∣ z := by rw [hz_eq]; exact dvd_add hyd (dvd_mul_right 2 t)
      have hxd : (2 : O) ∣ x := by rw [hx_eq]; exact dvd_add (dvd_mul_of_dvd_right hyd x_v) (dvd_mul_right 2 r)
      tauto
    have hdiv4 : s_v * y ^ 2 + 2 * x_v * y * r + 2 * r ^ 2 + w_u * x ^ 2 = y * t + t ^ 2 := by
      apply mul_left_cancel₀ h2.ne_zero
      linear_combination hdiv2 - y ^ 2 * hx_v -
        (by rw [hx_eq]; ring : x ^ 2 - (x_v * y + 2 * r) ^ 2 = 0)
    have hmod2 : IsLocalRing.residue O s_v * IsLocalRing.residue O y ^ 2 +
        IsLocalRing.residue O w_u * IsLocalRing.residue O x ^ 2 =
        IsLocalRing.residue O y * IsLocalRing.residue O t + IsLocalRing.residue O t ^ 2 := by
      have := congrArg (IsLocalRing.residue O) hdiv4
      simpa [map_add, map_mul, map_pow, residue_two_eq_zero h2] using this
    have hx_res : IsLocalRing.residue O x = IsLocalRing.residue O x_v * IsLocalRing.residue O y := by
      have := congrArg (IsLocalRing.residue O) hx_eq
      simpa [map_add, map_mul, residue_two_eq_zero h2] using this
    rw [hx_res, mul_pow, hxv_res] at hmod2
    refine ⟨IsLocalRing.residue O t / IsLocalRing.residue O y, ?_⟩
    have hmul := congrArg (· / IsLocalRing.residue O y ^ 2) hmod2
    have hL : (IsLocalRing.residue O s_v * IsLocalRing.residue O y ^ 2 +
        IsLocalRing.residue O w_u * (IsLocalRing.residue O w_v * IsLocalRing.residue O y ^ 2)) /
        IsLocalRing.residue O y ^ 2 =
        IsLocalRing.residue O s_v + IsLocalRing.residue O w_u * IsLocalRing.residue O w_v := by
      field_simp [hy_ne]
    have hR : (IsLocalRing.residue O y * IsLocalRing.residue O t + IsLocalRing.residue O t ^ 2) /
        IsLocalRing.residue O y ^ 2 =
        (IsLocalRing.residue O t / IsLocalRing.residue O y) ^ 2 +
        IsLocalRing.residue O t / IsLocalRing.residue O y := by
      field_simp [hy_ne]
      ring
    rw [hL, hR] at hmul
    exact hmul.symm
  · rintro ⟨T, hT⟩
    obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective T
    have hmod : IsLocalRing.residue O (s_v + w_u * x_v ^ 2 - t - t ^ 2) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, ht, hxv_res]
      rw [residue_sub h2, residue_sub h2, ← hT]
      have h1 := residue_add_self h2 (T ^ 2)
      have h2' := residue_add_self h2 T
      linear_combination h1 + h2'
    obtain ⟨q, hq⟩ := (residue_eq_zero_iff_dvd h2 _).mp hmod
    have h8 : 2 * (1 + 2 * w_u) * x_v ^ 2 + (1 + 2 * w_v) * 1 ^ 2 =
        (1 + 2 * t) ^ 2 + 8 * q := by
      linear_combination 2 * hx_v + 4 * hq
    obtain ⟨zu, hzu⟩ := isUnit_one_add_two_mul h2 t
    let d : O := ((zu⁻¹ : Oˣ) : O) ^ 2 * q
    obtain ⟨z', hz'⟩ := exists_sq_eq_one_add_eight_mul h2 d
    have hsol : 2 * (1 + 2 * w_u) * x_v ^ 2 + (1 + 2 * w_v) * 1 ^ 2 = ((1 + 2 * t) * z') ^ 2 := by
      have hmul : (1 + 2 * t) ^ 2 * d = q := by
        dsimp [d]
        rw [← hzu]
        have : (zu : O) * ((zu⁻¹ : Oˣ) : O) = 1 := by simp
        calc (zu : O) ^ 2 * (((zu⁻¹ : Oˣ) : O) ^ 2 * q)
            = ((zu : O) * ((zu⁻¹ : Oˣ) : O)) ^ 2 * q := by ring
          _ = q := by rw [this, one_pow, one_mul]
      rw [mul_pow, hz', h8]
      linear_combination -8 * hmul
    exact ⟨x_v, 1, (1 + 2 * t) * z', Or.inr (Or.inl (fun h => h2.not_isUnit (isUnit_of_dvd_one h))), hsol⟩

private lemma case_11 (h2 : Irreducible (2 : O))
    [Algebra (ZMod 2) (IsLocalRing.ResidueField O)] (w_u x_u s_u w_v x_v s_v : O)
    (hx_u : x_u ^ 2 + w_u = 2 * s_u) (hx_v : x_v ^ 2 + w_v = 2 * s_v) :
    HasSol F (algebraMap O F (2 * (1 + 2 * w_u))) (algebraMap O F (2 * (1 + 2 * w_v))) ↔
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O s_u +
          IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) = 0 := by
  have : CharP (IsLocalRing.ResidueField O) 2 := charP_residueField h2
  have hxu_res : IsLocalRing.residue O x_u ^ 2 = IsLocalRing.residue O w_u := by
    have h := congrArg (IsLocalRing.residue O) hx_u
    simp only [map_add, map_pow, map_mul, residue_two_eq_zero h2, zero_mul] at h
    have h0 := residue_add_self h2 (IsLocalRing.residue O w_u)
    linear_combination h - h0
  have hxv_res : IsLocalRing.residue O x_v ^ 2 = IsLocalRing.residue O w_v := by
    have h := congrArg (IsLocalRing.residue O) hx_v
    simp only [map_add, map_pow, map_mul, residue_two_eq_zero h2, zero_mul] at h
    have h0 := residue_add_self h2 (IsLocalRing.residue O w_v)
    linear_combination h - h0
  -- Trace equality between the target expression and the shifted Artin-Schreier RHS
  let c₀ : IsLocalRing.ResidueField O :=
    IsLocalRing.residue O s_u + IsLocalRing.residue O s_v +
    IsLocalRing.residue O w_u + IsLocalRing.residue O w_v +
    IsLocalRing.residue O x_u + IsLocalRing.residue O x_v +
    IsLocalRing.residue O x_u * IsLocalRing.residue O x_v
  have htr_eq : Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O) c₀ =
      Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O s_v + IsLocalRing.residue O s_u +
          IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) := by
    have hc₀ : c₀ = (IsLocalRing.residue O s_v + IsLocalRing.residue O s_u) +
        (IsLocalRing.residue O x_u ^ 2 + IsLocalRing.residue O x_u) +
        (IsLocalRing.residue O x_v ^ 2 + IsLocalRing.residue O x_v) +
        IsLocalRing.residue O x_u * IsLocalRing.residue O x_v := by
      dsimp [c₀]
      rw [hxu_res, hxv_res]
      ring
    rw [hc₀, map_add, map_add, map_add, trace_sq_add_self, trace_sq_add_self, add_zero, add_zero]
    rw [map_add, map_add, map_add]
    have hprod : Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O x_u * IsLocalRing.residue O x_v) =
        Algebra.trace (ZMod 2) (IsLocalRing.ResidueField O)
        (IsLocalRing.residue O w_u * IsLocalRing.residue O w_v) := by
      rw [← trace_sq_eq, mul_pow, hxu_res, hxv_res]
    rw [hprod]
  rw [hasSol_iff_primitive h2, ← htr_eq, trace_eq_zero_iff_exists_sq_add]
  constructor
  · rintro ⟨x, y, z, hprim, heq⟩
    have hz_dvd : (2 : O) ∣ z := by
      rw [← residue_eq_zero_iff_dvd h2]
      have hsq : IsLocalRing.residue O z ^ 2 = 0 := by
        have := congrArg (IsLocalRing.residue O) heq
        simpa [map_add, map_mul, map_pow, residue_two_eq_zero h2] using this.symm
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨z₁, rfl⟩ := hz_dvd
    have heq1 : (1 + 2 * w_u) * x ^ 2 + (1 + 2 * w_v) * y ^ 2 = 2 * z₁ ^ 2 := by
      apply mul_left_cancel₀ h2.ne_zero
      linear_combination heq
    have hx_mod : IsLocalRing.residue O (x - y) = 0 := by
      have hsq : IsLocalRing.residue O (x - y) ^ 2 = 0 := by
        have hres := congrArg (IsLocalRing.residue O) heq1
        simp only [map_add, map_mul, map_pow, map_one, residue_two_eq_zero h2, zero_mul,
          add_zero, one_mul] at hres
        rw [map_sub, residue_sub h2, add_pow_char _ _ 2]
        exact hres
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨r, hr⟩ := (residue_eq_zero_iff_dvd h2 _).mp hx_mod
    have hx_eq : x = y + 2 * r := by linear_combination hr
    have hy_ne : IsLocalRing.residue O y ≠ 0 := by
      intro hy0
      have hyd : (2 : O) ∣ y := (residue_eq_zero_iff_dvd h2 y).mp hy0
      have hxd : (2 : O) ∣ x := by rw [hx_eq]; exact dvd_add hyd (dvd_mul_right 2 r)
      have hzd : (2 : O) ∣ (2 * z₁) := dvd_mul_right 2 z₁
      tauto
    have heq2 : (1 + w_u + w_v) * y ^ 2 + 2 * (1 + 2 * w_u) * (y * r + r ^ 2) = z₁ ^ 2 := by
      apply mul_left_cancel₀ h2.ne_zero
      linear_combination heq1 - (1 + 2 * w_u) * (by rw [hx_eq]; ring : x ^ 2 - (y + 2 * r) ^ 2 = 0)
    have hz1_mod : IsLocalRing.residue O (z₁ - (1 + x_u + x_v) * y) = 0 := by
      have hsq : IsLocalRing.residue O (z₁ - (1 + x_u + x_v) * y) ^ 2 = 0 := by
        have hres := congrArg (IsLocalRing.residue O) heq2
        simp only [map_add, map_mul, map_pow, map_one, residue_two_eq_zero h2, zero_mul,
          add_zero] at hres
        rw [map_sub, map_mul, map_add, map_add, map_one, residue_sub h2, add_pow_char _ _ 2,
          mul_pow, add_pow_char _ _ 2, add_pow_char _ _ 2,
          one_pow, hxu_res, hxv_res, ← hres]
        exact residue_add_self h2 _
      exact eq_zero_of_pow_eq_zero hsq
    obtain ⟨t, ht⟩ := (residue_eq_zero_iff_dvd h2 _).mp hz1_mod
    have hz1_eq : z₁ = (1 + x_u + x_v) * y + 2 * t := by linear_combination ht
    have heq3 : (1 + 2 * w_u) * (y * r + r ^ 2) =
        (s_u + s_v - w_u - w_v + x_u + x_v + x_u * x_v) * y ^ 2 +
        2 * (1 + x_u + x_v) * y * t + 2 * t ^ 2 := by
      apply mul_left_cancel₀ h2.ne_zero
      linear_combination heq2 + y ^ 2 * hx_u + y ^ 2 * hx_v +
        (by rw [hz1_eq]; ring : z₁ ^ 2 - ((1 + x_u + x_v) * y + 2 * t) ^ 2 = 0)
    have hmod2 : IsLocalRing.residue O y * IsLocalRing.residue O r + IsLocalRing.residue O r ^ 2 =
        c₀ * IsLocalRing.residue O y ^ 2 := by
      have hres := congrArg (IsLocalRing.residue O) heq3
      simp only [map_add, map_sub, map_mul, map_pow, map_one, residue_two_eq_zero h2, zero_mul,
        add_zero, one_mul] at hres
      rw [hres]
      dsimp [c₀]
      rw [residue_sub h2, residue_sub h2]
    refine ⟨IsLocalRing.residue O r / IsLocalRing.residue O y, ?_⟩
    have hmul := congrArg (· / IsLocalRing.residue O y ^ 2) hmod2
    have hL : (IsLocalRing.residue O y * IsLocalRing.residue O r + IsLocalRing.residue O r ^ 2) /
        IsLocalRing.residue O y ^ 2 =
        (IsLocalRing.residue O r / IsLocalRing.residue O y) ^ 2 +
        IsLocalRing.residue O r / IsLocalRing.residue O y := by
      field_simp [hy_ne]
      ring
    have hR : c₀ * IsLocalRing.residue O y ^ 2 / IsLocalRing.residue O y ^ 2 = c₀ := by
      field_simp [hy_ne]
    rw [hL, hR] at hmul
    exact hmul
  · rintro ⟨T, hT⟩
    obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective T
    let X : O := 1 + 2 * r
    let Z₁ : O := 1 + x_u + x_v
    have hmod : IsLocalRing.residue O
        (r + r ^ 2 + w_u + w_v - s_u - s_v - x_u - x_v - x_u * x_v + 2 * w_u * (r + r ^ 2)) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, residue_two_eq_zero h2, zero_mul, add_zero, hr]
      rw [residue_sub h2, residue_sub h2, residue_sub h2, residue_sub h2, residue_sub h2]
      have h0 := residue_add_self h2 c₀
      dsimp [c₀] at h0 hT
      linear_combination hT + h0
    obtain ⟨q, hq⟩ := (residue_eq_zero_iff_dvd h2 _).mp hmod
    have h8 : 2 * Z₁ ^ 2 - (1 + 2 * w_u) * X ^ 2 = (1 + 2 * w_v) - 8 * q := by
      dsimp [X, Z₁]
      linear_combination 2 * hx_u + 2 * hx_v - 4 * hq
    obtain ⟨vu, hvu⟩ := isUnit_one_add_two_mul h2 w_v
    let d : O := -((vu⁻¹ : Oˣ) : O) * q
    obtain ⟨Y, hY⟩ := exists_sq_eq_one_add_eight_mul h2 d
    have hsol1 : (1 + 2 * w_u) * X ^ 2 + (1 + 2 * w_v) * Y ^ 2 = 2 * Z₁ ^ 2 := by
      have hmul : (1 + 2 * w_v) * d = -q := by
        dsimp [d]
        rw [← hvu]
        have : (vu : O) * ((vu⁻¹ : Oˣ) : O) = 1 := by simp
        linear_combination -q * this
      rw [hY]
      linear_combination -h8 + 8 * hmul
    have hsol : 2 * (1 + 2 * w_u) * X ^ 2 + 2 * (1 + 2 * w_v) * Y ^ 2 = (2 * Z₁) ^ 2 := by
      linear_combination 2 * hsol1
    have hX_ndvd : ¬ (2 : O) ∣ X := by
      intro h2X
      have h2one : (2 : O) ∣ 1 := by
        have := dvd_sub h2X (dvd_mul_right 2 r)
        simpa [X] using this
      exact h2.not_isUnit (isUnit_of_dvd_one h2one)
    exact ⟨X, Y, 2 * Z₁, Or.inl hX_ndvd, hsol⟩

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
private lemma reduce_decomp (h2 : Irreducible (2 : O))
    {a : F} {m : ℤ} {u : Oˣ} {r w x₀ s : O}
    (hd : IsUnramifiedDecomp O F a m u r w x₀ s) :
    (m % 2 = 0 ∧ ∃ c : F, c ≠ 0 ∧ a = algebraMap O F (1 + 2 * w) * c ^ 2) ∨
    (m % 2 = 1 ∧ ∃ c : F, c ≠ 0 ∧ a = algebraMap O F (2 * (1 + 2 * w)) * c ^ 2) := by
  rcases hd with ⟨ha, hr_u, _, hu_eq, _, _⟩
  have h2F : (2 : F) ≠ 0 := algebraMap_two_ne_zero (O := O) (F := F) h2
  have hrF : algebraMap O F r ≠ 0 := by
    intro h0
    have hr0 : r = 0 := IsFractionRing.injective O F (by simpa using h0)
    exact hr_u.ne_zero hr0
  have huF : algebraMap O F (u : O) = algebraMap O F (1 + 2 * w) * (algebraMap O F r) ^ 2 := by
    rw [hu_eq, map_mul, map_pow, mul_comm]
  rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1
  · left
    set k : ℤ := m / 2
    refine ⟨hm0, (2 : F) ^ k * algebraMap O F r, mul_ne_zero (zpow_ne_zero _ h2F) hrF, ?_⟩
    have hm : m = 2 * k := by omega
    rw [ha, huF, hm, mul_comm 2 k, zpow_mul, zpow_two, mul_pow]
    ring
  · right
    set k : ℤ := m / 2
    refine ⟨hm1, (2 : F) ^ k * algebraMap O F r, mul_ne_zero (zpow_ne_zero _ h2F) hrF, ?_⟩
    have hm : m = 2 * k + 1 := by omega
    rw [ha, huF, hm, zpow_add₀ h2F, zpow_one, mul_comm 2 k, zpow_mul, zpow_two,
      map_mul, map_ofNat, mul_pow]
    ring

private lemma zmod2_cast_of_emod_zero {m : ℤ} (hm : m % 2 = 0) : (m : ZMod 2) = 0 := by
  have h : m = 2 * (m / 2) := by omega
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h, Int.cast_mul, Int.cast_ofNat, h2, zero_mul]

private lemma zmod2_cast_of_emod_one {m : ℤ} (hm : m % 2 = 1) : (m : ZMod 2) = 1 := by
  have h : m = 2 * (m / 2) + 1 := by omega
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h2, zero_mul, zero_add]

end HilbertSymbolCases

end OMA.P_mo_81133

theorem OMA.solution : type_of% @OMA.S_mo_81133.main := by
  intro O F _ _ _ _ _ h2 _ _ _
  refine ⟨fun a ha => OMA.P_mo_81133.exists_unramifiedDecomp h2 a ha, ?_⟩
  intro _ a b m n u v r_u w_u x_u s_u r_v w_v x_v s_v hdu hdv
  apply OMA.P_mo_81133.hilbertSymbol_eq_ite
  have hx_u : x_u ^ 2 + w_u = 2 * s_u := hdu.2.2.2.2.2
  have hx_v : x_v ^ 2 + w_v = 2 * s_v := hdv.2.2.2.2.2
  rcases OMA.P_mo_81133.reduce_decomp h2 hdu with ⟨hm0, cu, hcu, ha_eq⟩ | ⟨hm1, cu, hcu, ha_eq⟩ <;>
  rcases OMA.P_mo_81133.reduce_decomp h2 hdv with ⟨hn0, cv, hcv, hb_eq⟩ | ⟨hn1, cv, hcv, hb_eq⟩
  · rw [ha_eq, hb_eq, OMA.P_mo_81133.hasSol_mul_sq_left hcu, OMA.P_mo_81133.hasSol_mul_sq_right hcv,
      OMA.P_mo_81133.zmod2_cast_of_emod_zero hm0, OMA.P_mo_81133.zmod2_cast_of_emod_zero hn0,
      zero_smul, zero_smul, add_zero, zero_add]
    exact OMA.P_mo_81133.case_00 h2 w_u w_v
  · rw [ha_eq, hb_eq, OMA.P_mo_81133.hasSol_mul_sq_left hcu, OMA.P_mo_81133.hasSol_mul_sq_right hcv,
      OMA.P_mo_81133.zmod2_cast_of_emod_zero hm0, OMA.P_mo_81133.zmod2_cast_of_emod_one hn1,
      zero_smul, one_smul, zero_add, OMA.P_mo_81133.hasSol_symm,
      mul_comm (IsLocalRing.residue O w_u)]
    exact OMA.P_mo_81133.case_10 h2 w_v w_u x_u s_u hx_u
  · rw [ha_eq, hb_eq, OMA.P_mo_81133.hasSol_mul_sq_left hcu, OMA.P_mo_81133.hasSol_mul_sq_right hcv,
      OMA.P_mo_81133.zmod2_cast_of_emod_one hm1, OMA.P_mo_81133.zmod2_cast_of_emod_zero hn0,
      one_smul, zero_smul, add_zero]
    exact OMA.P_mo_81133.case_10 h2 w_u w_v x_v s_v hx_v
  · rw [ha_eq, hb_eq, OMA.P_mo_81133.hasSol_mul_sq_left hcu, OMA.P_mo_81133.hasSol_mul_sq_right hcv,
      OMA.P_mo_81133.zmod2_cast_of_emod_one hm1, OMA.P_mo_81133.zmod2_cast_of_emod_one hn1,
      one_smul, one_smul]
    exact OMA.P_mo_81133.case_11 h2 w_u x_u s_u w_v x_v s_v hx_u hx_v
