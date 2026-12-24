import OMAStatements.S_mo_451899

/-!
# Zeta functions of finite schemes over a prime field

Proves that a finite-dimensional commutative algebra `A` over `𝔽_p` has finitely many closed
points, expresses the `𝔽_{p^n}`-point count as `∑_{deg x ∣ n} deg x` by partitioning embeddings
into `AlgebraicClosure (ZMod p)` along their maximal kernels, proves that the local product
satisfies the logarithmic-derivative recurrence uniquely characterizing `IsZetaSeries`, and shows
that the zeta series reduces to `1 / (1 - T)` precisely when `A` modulo its nilradical is
isomorphic to `ZMod p`. The second conjunct is Mathlib's Euler product for `riemannZeta`.
-/

namespace OMA.S_mo_451899.Proof

open scoped BigOperators

section AlgebraHelpers

lemma finite_of_finiteDimensional {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A] : Finite A := by
  let b := Module.finBasis (ZMod p) A
  exact Finite.of_equiv _ b.repr.toEquiv.symm

lemma isMaximal_of_isPrime_of_finite {A : Type*} [CommRing A] [Finite A] {P : Ideal A}
    (hP : P.IsPrime) : P.IsMaximal := by
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  have : Finite (A ⧸ P) := Quotient.finite _
  let hfield : IsField (A ⧸ P) :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := by
        intro a ha
        have hinj : Function.Injective (fun x : A ⧸ P => a * x) :=
          mul_right_injective₀ ha
        obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj 1
        exact ⟨b, by simpa [mul_comm] using hb⟩ }
  exact Ideal.Quotient.maximal_of_isField P hfield

lemma pow_pow_eq_self_iff_dvd {p : ℕ} [Fact p.Prime] (d n : ℕ) (hd : 0 < d) (hn : 0 < n) :
    p ^ d - 1 ∣ p ^ n - 1 ↔ d ∣ n := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  constructor
  · intro hdvd
    set r := n % d
    set q := n / d
    have hnd : n = d * q + r := (Nat.div_add_mod n d).symm
    have hrd : r < d := Nat.mod_lt n hd
    have hmod : p ^ n ≡ p ^ r [MOD p ^ d - 1] := by
      rw [hnd, pow_add, pow_mul]
      have hp1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
      have hcon : p ^ d ≡ 1 [MOD p ^ d - 1] := by
        rw [Nat.modEq_iff_dvd]
        exact ⟨-1, by omega⟩
      simpa [one_pow, one_mul] using (hcon.pow q).mul_right (p ^ r)
    have hdvd_r : p ^ d - 1 ∣ p ^ r - 1 := by
      have hsub : p ^ d - 1 ∣ p ^ n - p ^ r := by
        rcases le_or_gt (p ^ r) (p ^ n) with hle | hlt
        · exact (Nat.modEq_iff_dvd' hle).1 hmod.symm
        · exact absurd hlt (not_lt_of_ge (Nat.pow_le_pow_right (by omega) (by omega)))
      have hsplit : p ^ n - 1 = (p ^ n - p ^ r) + (p ^ r - 1) := by
        have hle : p ^ r ≤ p ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        have hr1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
        omega
      rw [hsplit] at hdvd
      exact (Nat.dvd_add_right hsub).1 hdvd
    have hlt_pr : p ^ r - 1 < p ^ d - 1 :=
      Nat.sub_lt_sub_right (Nat.one_le_pow _ _ (by omega)) (Nat.pow_lt_pow_right hp hrd)
    have hzero : p ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_r hlt_pr
    have hpr1 : p ^ r = 1 := by
      have hr1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
      omega
    have hr0 : r = 0 := by
      by_contra hrne
      have : 1 < p ^ r := one_lt_pow₀ hp (by omega)
      omega
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨k, rfl⟩
    clear hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, pow_add]
      have h1 : 1 ≤ p ^ (d * k) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
      have hsplit : p ^ (d * k) * p ^ d - 1 =
          p ^ (d * k) * (p ^ d - 1) + (p ^ (d * k) - 1) := by
        calc
          p ^ (d * k) * p ^ d - 1 = p ^ (d * k) * ((p ^ d - 1) + 1) - 1 := by
            rw [Nat.sub_add_cancel h2]
          _ = p ^ (d * k) * (p ^ d - 1) + p ^ (d * k) - 1 := by ring_nf
          _ = p ^ (d * k) * (p ^ d - 1) + (p ^ (d * k) - 1) := by omega
      rw [hsplit]
      exact Nat.dvd_add (dvd_mul_left _ _) ih

lemma field_pow_eq_self_iff_dvd {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] [Finite F] {n : ℕ} (hn : 0 < n) :
    (∀ y : F, y ^ (p ^ n) = y) ↔ Module.finrank (ZMod p) F ∣ n := by
  classical
  let : Fintype F := Fintype.ofFinite F
  set d := Module.finrank (ZMod p) F
  have hfiniteMod : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have hd : 0 < d := Module.finrank_pos
  have hcardF_fin : Fintype.card F = p ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card]
  have hcardUnits : Fintype.card Fˣ = p ^ d - 1 := by
    rw [Fintype.card_units, hcardF_fin]
  constructor
  · intro hall
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf u = p ^ d - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, hcardUnits]
    have hun : (u : F) ^ (p ^ n) = (u : F) := hall (u : F)
    have hp1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hu1 : u ^ (p ^ n - 1) = 1 := by
      apply Units.ext
      have hmul : (u : F) * (u : F) ^ (p ^ n - 1) = (u : F) * 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hp1, hun, mul_one]
      exact mul_left_cancel₀ u.ne_zero hmul
    have hdvd : p ^ d - 1 ∣ p ^ n - 1 := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.2 hu1
    exact (pow_pow_eq_self_iff_dvd d n hd hn).1 hdvd
  · rintro ⟨k, rfl⟩ y
    have hy_d : ∀ z : F, z ^ (p ^ d) = z := by
      intro z
      by_cases hz : z = 0
      · subst hz
        rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
      · let u : Fˣ := Units.mk0 z hz
        have hu1 : u ^ (p ^ d - 1) = 1 := by
          rw [← hcardUnits]
          exact pow_card_eq_one
        have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        calc
          z ^ (p ^ d) = (u : F) ^ (p ^ d - 1 + 1) := by
            rw [Nat.sub_add_cancel hpd1]
            simp [u]
          _ = (u : F) ^ (p ^ d - 1) * (u : F) := pow_succ _ _
          _ = z := by
            rw [← Units.val_pow_eq_pow_val, hu1, Units.val_one, one_mul]
            simp [u]
    have hk : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp at hn
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hn hk
    induction m with
    | zero => simpa using hy_d y
    | succ m ih =>
      rw [mul_add, mul_one, pow_add, pow_mul, ih, hy_d y]

lemma card_algHom_to_algebraicClosure {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] [Finite F] :
    Nat.card (F →ₐ[ZMod p] AlgebraicClosure (ZMod p)) = Module.finrank (ZMod p) F := by
  have : Module.Finite (ZMod p) F := Module.Finite.of_finite
  have : Algebra.IsSeparable (ZMod p) F := inferInstance
  have : IsAlgClosed (AlgebraicClosure (ZMod p)) := AlgebraicClosure.isAlgClosed _
  rw [Nat.card_eq_fintype_card]
  exact AlgHom.card (ZMod p) F (AlgebraicClosure (ZMod p))

lemma rationalPointCount_eq_sum_closedPoints {p : ℕ} [Fact p.Prime] (A : Type*) [CommRing A]
    [Algebra (ZMod p) A] [FiniteDimensional (ZMod p) A] {n : ℕ} (hn : 0 < n) :
    rationalPointCount p A n =
      ∑ᶠ x : ClosedPoint A, if pointDegree p x ∣ n then pointDegree p x else 0 := by
  have : Finite A := finite_of_finiteDimensional (p := p) (A := A)
  have : Finite (Ideal A) := Finite.of_injective (fun I : Ideal A => (I : Set A)) SetLike.coe_injective
  have : Finite (ClosedPoint A) := Subtype.finite
  let : Fintype (ClosedPoint A) := Fintype.ofFinite _
  let Target := {f : A →ₐ[ZMod p] AlgebraicClosure (ZMod p) // ∀ a : A, f a ^ (p ^ n) = f a}
  let kerPt : Target → ClosedPoint A := fun f =>
    ⟨RingHom.ker f.1.toRingHom,
      isMaximal_of_isPrime_of_finite (RingHom.ker_isPrime f.1.toRingHom)⟩
  let fiberEquiv (x : ClosedPoint A) :
      {f : Target // kerPt f = x} ≃
        {g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
          ∀ y : A ⧸ x.val, g y ^ (p ^ n) = g y} :=
    { toFun := fun ⟨f, hf⟩ =>
        have hle : ∀ a ∈ x.val, f.1 a = 0 := fun a ha => by
          change a ∈ RingHom.ker f.1.toRingHom
          have : (kerPt f).val = x.val := congrArg Subtype.val hf
          rwa [← this] at ha
        ⟨Ideal.Quotient.liftₐ x.val f.1 hle, fun y => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change (f.1 a) ^ (p ^ n) = f.1 a
          exact f.2 a⟩
      invFun := fun g =>
        have hxMax : x.val.IsMaximal := x.prop
        let : Field (A ⧸ x.val) := Ideal.Quotient.field x.val
        have hker : RingHom.ker (g.1.comp (Ideal.Quotient.mkₐ (ZMod p) x.val)).toRingHom = x.val := by
          ext a
          simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
            Ideal.Quotient.mkₐ_eq_mk]
          constructor
          · intro ha
            have ha0 : Ideal.Quotient.mk x.val a = 0 :=
              g.1.toRingHom.injective (by simpa using ha)
            exact (Ideal.Quotient.eq_zero_iff_mem).1 ha0
          · intro ha
            rw [(Ideal.Quotient.eq_zero_iff_mem).2 ha, map_zero]
        ⟨⟨g.1.comp (Ideal.Quotient.mkₐ (ZMod p) x.val), fun a => g.2 (Ideal.Quotient.mk x.val a)⟩,
          Subtype.ext hker⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext a
        rfl
      right_inv := fun g => by
        ext y
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl }
  have eTotal :
      Target ≃
        Σ x : ClosedPoint A,
          {g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
            ∀ y : A ⧸ x.val, g y ^ (p ^ n) = g y} :=
    (Equiv.sigmaFiberEquiv kerPt).symm.trans (Equiv.sigmaCongrRight fiberEquiv)
  have hfiberCard :
      ∀ x : ClosedPoint A,
        Nat.card {g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
            ∀ y : A ⧸ x.val, g y ^ (p ^ n) = g y} =
          if pointDegree p x ∣ n then pointDegree p x else 0 := by
    intro x
    have hxMax : x.val.IsMaximal := x.prop
    let : Field (A ⧸ x.val) := Ideal.Quotient.field x.val
    have hfinQ : Finite (A ⧸ x.val) := Quotient.finite _
    by_cases hdvd : pointDegree p x ∣ n
    · rw [if_pos hdvd]
      have hall : ∀ y : A ⧸ x.val, y ^ (p ^ n) = y :=
        (field_pow_eq_self_iff_dvd (p := p) (F := A ⧸ x.val) hn).2 hdvd
      have eSub :
          {g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
              ∀ y : A ⧸ x.val, g y ^ (p ^ n) = g y} ≃
            ((A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p)) :=
        { toFun := Subtype.val
          invFun := fun g => ⟨g, fun y => by rw [← map_pow, hall y]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr eSub, card_algHom_to_algebraicClosure]
      rfl
    · rw [if_neg hdvd]
      have hnot : ¬ ∀ y : A ⧸ x.val, y ^ (p ^ n) = y := by
        rwa [field_pow_eq_self_iff_dvd (p := p) (F := A ⧸ x.val) hn]
      push Not at hnot
      obtain ⟨y0, hy0⟩ := hnot
      have : IsEmpty {g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
          ∀ y : A ⧸ x.val, g y ^ (p ^ n) = g y} := by
        refine ⟨fun ⟨g, hg⟩ => hy0 ?_⟩
        apply g.toRingHom.injective
        rw [map_pow]
        exact hg y0
      simp
  have hfiniteFiber :
      ∀ x : ClosedPoint A,
        Finite {g : (A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p) //
          ∀ y : A ⧸ x.val, g y ^ (p ^ n) = g y} := by
    intro x
    have hxMax : x.val.IsMaximal := x.prop
    let : Field (A ⧸ x.val) := Ideal.Quotient.field x.val
    have hfinQ : Finite (A ⧸ x.val) := Quotient.finite _
    have hcard_pos :
        Nat.card ((A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p)) ≠ 0 := by
      rw [card_algHom_to_algebraicClosure]
      have hfinModQ : Module.Finite (ZMod p) (A ⧸ x.val) := Module.Finite.of_finite
      exact (Module.finrank_pos (R := ZMod p) (M := A ⧸ x.val)).ne'
    have hfinHom : Finite ((A ⧸ x.val) →ₐ[ZMod p] AlgebraicClosure (ZMod p)) :=
      Nat.finite_of_card_ne_zero hcard_pos
    exact Subtype.finite
  change Nat.card Target = _
  rw [Nat.card_congr eTotal, Nat.card_sigma, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun x _ => hfiberCard x

end AlgebraHelpers

section PowerSeriesHelpers

noncomputable def derivSeries (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (n + 1 : ℚ) * PowerSeries.coeff (n + 1) f

lemma coeff_derivSeries (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (derivSeries f) = (n + 1 : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [derivSeries]

lemma derivSeries_mul (f g : PowerSeries ℚ) :
    derivSeries (f * g) = derivSeries f * g + f * derivSeries g := by
  ext n
  rw [map_add, coeff_derivSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (derivSeries f) * PowerSeries.coeff j g),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j (derivSeries g))]
  simp only [coeff_derivSeries]
  rw [Finset.mul_sum]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℚ) * PowerSeries.coeff (k + 1) f) * PowerSeries.coeff (n - k) g =
        ∑ m ∈ Finset.range (n + 2),
          (m : ℚ) * (PowerSeries.coeff m f * PowerSeries.coeff (n + 1 - m) g) := by
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    push_cast
    ring
  have h2 :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k f * (((n - k : ℕ) : ℚ) + 1) * PowerSeries.coeff (n - k + 1) g =
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1 - k : ℕ) : ℚ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by
    symm
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub1 : n - k + 1 = n + 1 - k := by omega
    rw [hsub1]
    push_cast [Nat.le_succ_of_le hk_le, hk_le]
    ring
  have h2'' :
      ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k f * ((↑(n - k) + 1) * PowerSeries.coeff (n - k + 1) g) =
        ∑ k ∈ Finset.range (n + 2),
          ((n + 1 - k : ℕ) : ℚ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by
    simpa [mul_assoc] using h2
  rw [h1, h2'', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hadd : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = (n + 1 : ℚ) := by
    exact_mod_cast Nat.add_sub_cancel' hk_le
  rw [← add_mul, hadd]

lemma derivSeries_one : derivSeries 1 = 0 := by
  ext n
  rw [coeff_derivSeries, map_zero, PowerSeries.coeff_one]
  simp

noncomputable def logDerivPoint (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if d ∣ j + 1 then (d : ℚ) else 0

lemma derivSeries_geometricSeries {d : ℕ} (hd : 0 < d) :
    derivSeries (geometricSeries d) = logDerivPoint d * geometricSeries d := by
  ext n
  rw [coeff_derivSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (logDerivPoint d) * PowerSeries.coeff j (geometricSeries d))]
  simp only [geometricSeries, logDerivPoint, PowerSeries.coeff_mk]
  by_cases hdvd : d ∣ n + 1
  · obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := by omega
      subst this
      omega
    have hLHS : (n + 1 : ℚ) * (if d ∣ n + 1 then (1 : ℚ) else 0) = (d * q : ℚ) := by
      have hq' : (n + 1 : ℚ) = (d * q : ℚ) := by exact_mod_cast hq
      rw [if_pos ⟨q, hq⟩, mul_one, hq']
    rw [hLHS]
    have hterm :
        ∀ j ∈ Finset.range (n + 1),
          (if d ∣ j + 1 then (d : ℚ) else 0) * (if d ∣ n - j then (1 : ℚ) else 0) =
            if d ∣ j + 1 then (d : ℚ) else 0 := by
      intro j hj
      have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      by_cases hjd : d ∣ j + 1
      · have hnd : d ∣ n - j := by
          have hadd : (j + 1) + (n - j) = d * q := by omega
          exact (Nat.dvd_add_right hjd).1 (hadd ▸ dvd_mul_right d q)
        simp [hjd, hnd]
      · simp [hjd]
    rw [Finset.sum_congr rfl hterm]
    have hcount :
        (∑ j ∈ Finset.range (n + 1), if d ∣ j + 1 then (d : ℚ) else 0) =
          (((Finset.range (n + 1)).filter (fun j => d ∣ j + 1)).card : ℚ) * (d : ℚ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hcount]
    have hfilter :
        (Finset.range (n + 1)).filter (fun j => d ∣ j + 1) =
          (Finset.Icc 1 q).image (fun m => d * m - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨hj, ⟨m, hm⟩⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this
          omega
        have hmq : m ≤ q := by nlinarith
        exact ⟨m, ⟨hm1, hmq⟩, by omega⟩
      · rintro ⟨m, ⟨hm1, hmq⟩, rfl⟩
        have hdm1 : 1 ≤ d * m := Nat.mul_pos hd hm1
        have hdm_le : d * m ≤ d * q := Nat.mul_le_mul_left d hmq
        refine ⟨by omega, ⟨m, by omega⟩⟩
    have hinj : Set.InjOn (fun m => d * m - 1) ↑(Finset.Icc 1 q) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have hda : 1 ≤ d * a := Nat.mul_pos hd ha.1
      have hdb : 1 ≤ d * b := Nat.mul_pos hd hb.1
      have hmul : d * a = d * b := by omega
      exact mul_left_cancel₀ hd.ne' hmul
    rw [hfilter, Finset.card_image_of_injOn hinj, Nat.card_Icc]
    have hq_sub : q + 1 - 1 = q := by omega
    rw [hq_sub]
    ring
  · have hLHS : (n + 1 : ℚ) * (if d ∣ n + 1 then (1 : ℚ) else 0) = 0 := by
      rw [if_neg hdvd, mul_zero]
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases hjd : d ∣ j + 1
    · have hnd : ¬ d ∣ n - j := by
        intro hnd
        apply hdvd
        have hadd : (j + 1) + (n - j) = n + 1 := by omega
        rw [← hadd]
        exact Nat.dvd_add hjd hnd
      simp [hnd]
    · simp [hjd]

lemma coeff_zero_mul (f g : PowerSeries ℚ) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]
  simp

lemma derivSeries_prod_geometricSeries {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (d : ι → ℕ) (hd : ∀ x ∈ s, 0 < d x) :
    PowerSeries.coeff 0 (∏ x ∈ s, geometricSeries (d x)) = 1 ∧
      derivSeries (∏ x ∈ s, geometricSeries (d x)) =
        (∑ x ∈ s, logDerivPoint (d x)) * (∏ x ∈ s, geometricSeries (d x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [derivSeries_one]
  | @insert a s has ih =>
    have hda : 0 < d a := hd a (Finset.mem_insert_self a s)
    have hds : ∀ x ∈ s, 0 < d x := fun x hx => hd x (Finset.mem_insert_of_mem hx)
    obtain ⟨ih0, ihd⟩ := ih hds
    rw [Finset.prod_insert has, Finset.sum_insert has]
    constructor
    · rw [coeff_zero_mul, ih0, mul_one]
      simp [geometricSeries]
    · rw [derivSeries_mul, derivSeries_geometricSeries hda, ihd]
      ring

lemma coeff_mul_X_eq (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * PowerSeries.X) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j PowerSeries.X)]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hterm :
        ∀ j ∈ Finset.range (m + 2),
          PowerSeries.coeff j f * PowerSeries.coeff (m + 1 - j) (PowerSeries.X : PowerSeries ℚ) =
            if j = m then PowerSeries.coeff m f else 0 := by
      intro j hj
      have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [PowerSeries.coeff_X]
      by_cases hjm : j = m
      · subst hjm
        simp
      · have hne : m + 1 - j ≠ 1 := by omega
        simp [hjm, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

lemma geometricSeries_one_mul_one_sub_X :
    geometricSeries 1 * (1 - PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_eq]
  cases n with
  | zero => simp [geometricSeries]
  | succ n => simp [geometricSeries]

end PowerSeriesHelpers

end OMA.S_mo_451899.Proof

open OMA.S_mo_451899 OMA.S_mo_451899.Proof

theorem OMA.solution : type_of% @OMA.S_mo_451899.main := by
  constructor
  · intro p _ A _ _ _
    have : Finite A := finite_of_finiteDimensional (p := p) (A := A)
    have : Finite (Ideal A) :=
      Finite.of_injective (fun I : Ideal A => (I : Set A)) SetLike.coe_injective
    have : Finite (ClosedPoint A) := Subtype.finite
    let : Fintype (ClosedPoint A) := Fintype.ofFinite _
    have hdeg_pos : ∀ x : ClosedPoint A, 0 < pointDegree p x := by
      intro x
      have hxMax : x.val.IsMaximal := x.prop
      let : Field (A ⧸ x.val) := Ideal.Quotient.field x.val
      have : Finite (A ⧸ x.val) := Quotient.finite _
      have : Module.Finite (ZMod p) (A ⧸ x.val) := Module.Finite.of_finite
      exact Module.finrank_pos
    have hcount :
        ∀ n : ℕ, 0 < n →
          rationalPointCount p A n =
            ∑ᶠ x : ClosedPoint A, if pointDegree p x ∣ n then pointDegree p x else 0 :=
      fun n hn => rationalPointCount_eq_sum_closedPoints (p := p) A hn
    let L : PowerSeries ℚ := PowerSeries.mk fun j => (rationalPointCount p A (j + 1) : ℚ)
    have hL_eq : L = ∑ x : ClosedPoint A, logDerivPoint (pointDegree p x) := by
      ext j
      rw [map_sum]
      simp only [L, logDerivPoint, PowerSeries.coeff_mk]
      rw [hcount (j + 1) (Nat.succ_pos j), finsum_eq_sum_of_fintype, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have hprod_eq :
        closedPointProduct p A = ∏ x : ClosedPoint A, geometricSeries (pointDegree p x) := by
      unfold closedPointProduct
      exact finprod_eq_prod_of_fintype _
    have hprod_deriv :
        PowerSeries.coeff 0 (closedPointProduct p A) = 1 ∧
          derivSeries (closedPointProduct p A) = L * closedPointProduct p A := by
      rw [hprod_eq, hL_eq]
      exact derivSeries_prod_geometricSeries Finset.univ (fun x => pointDegree p x)
        (fun x _ => hdeg_pos x)
    have isZeta_iff_deriv :
        ∀ Z : PowerSeries ℚ,
          IsZetaSeries p A Z ↔ PowerSeries.coeff 0 Z = 1 ∧ derivSeries Z = L * Z := by
      intro Z
      constructor
      · rintro ⟨h0, hrec⟩
        refine ⟨h0, ?_⟩
        ext n
        rw [coeff_derivSeries, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i L * PowerSeries.coeff j Z),
          hrec n]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [L]
      · rintro ⟨h0, hderiv⟩
        refine ⟨h0, fun n => ?_⟩
        have hcoeff := congrArg (PowerSeries.coeff n) hderiv
        rw [coeff_derivSeries, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j => PowerSeries.coeff i L * PowerSeries.coeff j Z)] at hcoeff
        rw [hcoeff]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [L]
    have hprod_zeta : IsZetaSeries p A (closedPointProduct p A) :=
      (isZeta_iff_deriv (closedPointProduct p A)).2 hprod_deriv
    have hzeta_iff :
        ∀ Z : PowerSeries ℚ, IsZetaSeries p A Z ↔ Z = closedPointProduct p A := by
      intro Z
      constructor
      · intro hZ
        ext n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          cases n with
          | zero => rw [hZ.1, hprod_zeta.1]
          | succ m =>
            have h1 := hZ.2 m
            have h2 := hprod_zeta.2 m
            have hsum_eq :
                ∑ j ∈ Finset.range (m + 1),
                    (rationalPointCount p A (j + 1) : ℚ) * PowerSeries.coeff (m - j) Z =
                  ∑ j ∈ Finset.range (m + 1),
                    (rationalPointCount p A (j + 1) : ℚ) *
                      PowerSeries.coeff (m - j) (closedPointProduct p A) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [ih (m - j) (by omega)]
            rw [hsum_eq, ← h2] at h1
            have hm0 : (m + 1 : ℚ) ≠ 0 := by positivity
            exact mul_left_cancel₀ hm0 h1
      · rintro rfl
        exact hprod_zeta
    refine ⟨inferInstance, hcount, hzeta_iff, ?_⟩
    constructor
    · intro hprod1
      have hderiv1 : derivSeries (geometricSeries 1) = L * geometricSeries 1 := by
        simpa [hprod1] using hprod_deriv.2
      have hgeo1 : derivSeries (geometricSeries 1) = logDerivPoint 1 * geometricSeries 1 :=
        derivSeries_geometricSeries (by decide)
      have hmul : L * geometricSeries 1 = logDerivPoint 1 * geometricSeries 1 :=
        hderiv1.symm.trans hgeo1
      have hL1 : L = logDerivPoint 1 := by
        have h := congrArg (fun S => S * (1 - PowerSeries.X)) hmul
        simpa [mul_assoc, geometricSeries_one_mul_one_sub_X] using h
      have hrat1 : ∀ m : ℕ, rationalPointCount p A (m + 1) = 1 := by
        intro m
        have hc := congrArg (PowerSeries.coeff m) hL1
        simp only [L, logDerivPoint, PowerSeries.coeff_mk, one_dvd, ↓reduceIte] at hc
        exact_mod_cast hc
      have hdeg1 : ∀ x : ClosedPoint A, pointDegree p x = 1 := by
        intro x
        set d := pointDegree p x
        have hd : 0 < d := hdeg_pos x
        obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
        have hr := hrat1 m
        rw [← hm, hcount d hd, finsum_eq_sum_of_fintype] at hr
        have hle : (if pointDegree p x ∣ d then pointDegree p x else 0) ≤ 1 := by
          rw [← hr]
          exact Finset.single_le_sum
            (f := fun y : ClosedPoint A => if pointDegree p y ∣ d then pointDegree p y else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        rw [if_pos dvd_rfl] at hle
        change d ≤ 1 at hle
        omega
      have hcard1 : Fintype.card (ClosedPoint A) = 1 := by
        have hr := hrat1 0
        rw [hcount 1 (by decide), finsum_eq_sum_of_fintype] at hr
        have hsum :
            (∑ x : ClosedPoint A, if pointDegree p x ∣ 1 then pointDegree p x else 0) =
              ∑ _x : ClosedPoint A, 1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hdeg1 x]
          simp
        rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hr
        exact hr
      obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.1 hcard1
      have hrad : (⊥ : Ideal A).radical = x₀.val := by
        apply le_antisymm
        · intro a ha
          obtain ⟨k, hk⟩ := (Ideal.mem_radical_iff).1 ha
          have hk0 : a ^ k = 0 := Ideal.mem_bot.1 hk
          exact x₀.prop.isPrime.mem_of_pow_mem k (hk0 ▸ x₀.val.zero_mem)
        · intro a ha
          rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
          intro P ⟨_, hP⟩
          have hPmax : P.IsMaximal := isMaximal_of_isPrime_of_finite hP
          have hPeq : (⟨P, hPmax⟩ : ClosedPoint A) = x₀ := hx₀ ⟨P, hPmax⟩
          have hPv : P = x₀.val := congrArg Subtype.val hPeq
          simpa [hPv] using ha
      have hfinrank1 : Module.finrank (ZMod p) (A ⧸ (⊥ : Ideal A).radical) = 1 := by
        rw [hrad]
        exact hdeg1 x₀
      let Q := A ⧸ (⊥ : Ideal A).radical
      have hQ_nontriv : Nontrivial Q := by
        dsimp only [Q]
        rw [hrad]
        exact Ideal.Quotient.nontrivial_iff.2 x₀.prop.ne_top
      have hQ_fin : Finite Q := Quotient.finite _
      let : Fintype Q := Fintype.ofFinite Q
      have hQ_card : Fintype.card Q = Fintype.card (ZMod p) := by
        have hfinModQ : Module.Finite (ZMod p) Q := Module.Finite.of_finite
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := Q), hfinrank1, pow_one]
      let φ : ZMod p →ₐ[ZMod p] Q := Algebra.ofId (ZMod p) Q
      have hinj : Function.Injective φ := φ.toRingHom.injective
      have hbij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hQ_card.symm⟩
      exact ⟨(AlgEquiv.ofBijective φ hbij).symm⟩
    · rintro ⟨e⟩
      let I : Ideal A := (⊥ : Ideal A).radical
      have hI_field : IsField (A ⧸ I) :=
        { exists_pair_ne := ⟨e.symm 0, e.symm 1, fun h => zero_ne_one (e.symm.injective h)⟩
          mul_comm := mul_comm
          mul_inv_cancel := by
            intro a ha
            have hea : e a ≠ 0 := fun h => ha (e.injective (h.trans (map_zero e).symm))
            refine ⟨e.symm (e a)⁻¹, ?_⟩
            apply e.injective
            rw [map_mul, e.apply_symm_apply, mul_inv_cancel₀ hea, map_one] }
      have hI_max : I.IsMaximal := Ideal.Quotient.maximal_of_isField I hI_field
      let x₀ : ClosedPoint A := ⟨I, hI_max⟩
      have hx₀ : ∀ y : ClosedPoint A, y = x₀ := by
        intro y
        have hle : I ≤ y.val := by
          intro a ha
          obtain ⟨k, hk⟩ := (Ideal.mem_radical_iff).1 ha
          have hk0 : a ^ k = 0 := Ideal.mem_bot.1 hk
          exact y.prop.isPrime.mem_of_pow_mem k (hk0 ▸ y.val.zero_mem)
        exact Subtype.ext (hI_max.eq_of_le y.prop.ne_top hle).symm
      have hdeg_x₀ : pointDegree p x₀ = 1 := by
        unfold pointDegree
        exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod p))
      rw [hprod_eq, Finset.prod_eq_single x₀ (fun y _ hy => absurd (hx₀ y) hy)
        (fun h => absurd (Finset.mem_univ x₀) h), hdeg_x₀]
  · intro s hs
    simpa using riemannZeta_eulerProduct_hasProd hs
