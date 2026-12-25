import OMAStatements.S_mo_116469
import Mathlib

open OMA.S_mo_116469

namespace OMA116469

universe u

lemma decompose_mul_vanish {k A : Type u} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {a b : A} {d₁ d₂ : ℕ}
    (ha : ∀ p < d₁, DirectSum.decompose 𝒜 a p = 0)
    (hb : ∀ q < d₂, DirectSum.decompose 𝒜 b q = 0) :
    ∀ j < d₁ + d₂, DirectSum.decompose 𝒜 (a * b) j = 0 := by
  intro j hj
  classical
  have hsa : a = ∑ p ∈ (DirectSum.decompose 𝒜 a).support, (DirectSum.decompose 𝒜 a p : A) :=
    (DirectSum.sum_support_decompose 𝒜 a).symm
  have hsb : b = ∑ q ∈ (DirectSum.decompose 𝒜 b).support, (DirectSum.decompose 𝒜 b q : A) :=
    (DirectSum.sum_support_decompose 𝒜 b).symm
  rw [hsa, hsb, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [DirectSum.decompose_sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [DirectSum.decompose_sum, DirectSum.sum_apply]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hp_ge : d₁ ≤ p := by
    by_contra hlt; exact (DFinsupp.mem_support_iff.mp hp) (ha p (by omega))
  have hq_ge : d₂ ≤ q := by
    by_contra hlt; exact (DFinsupp.mem_support_iff.mp hq) (hb q (by omega))
  have hmem : (DirectSum.decompose 𝒜 a p : A) * (DirectSum.decompose 𝒜 b q : A) ∈ 𝒜 (p + q) :=
    SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a p).2 (DirectSum.decompose 𝒜 b q).2
  exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hmem (by omega))

lemma part1 (k A : Type u) [Field k] [Ring A] [Nontrivial A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (h0 : 𝒜 0 = Submodule.span k {1}) :
    (∀ i : ℕ, tailIdeal 𝒜 (i + 1) ≤ tailIdeal 𝒜 i) ∧
    (∀ i : ℕ, tailIdeal_mul_right_spec 𝒜 i) ∧
    (∀ r i : ℕ, ∀ a ∈ 𝒜 r, ∀ b ∈ tailIdeal 𝒜 i,
      a * b ∈ tailIdeal 𝒜 (r + i) ∧ b * a ∈ tailIdeal 𝒜 (r + i)) ∧
    Nonempty ((A ⧸ tailIdeal 𝒜 1) ≃ₗ[k] k) := by
  refine ⟨fun i a ha j hj => ha j (Nat.lt_succ_of_lt hj), ?_, ?_, ?_⟩
  · intro i a ha r
    have h := decompose_mul_vanish 𝒜 (b := r) ha (fun _ h => absurd h (Nat.not_lt_zero _))
    intro j hj; exact h j (by omega)
  · intro r i a ha b hb
    have hda : ∀ p < r, DirectSum.decompose 𝒜 a p = 0 := fun p hp =>
      Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 ha (by omega))
    constructor
    · exact decompose_mul_vanish 𝒜 hda hb
    · intro j hj; exact decompose_mul_vanish 𝒜 hb hda j (by omega)
  · -- `A ⧸ tailIdeal 𝒜 1 ≃ₗ[k] k` via `DirectSum.decompose 𝒜 a 0 ∈ 𝒜 0 = span k {1}`.
    have h1_ne : (1 : A) ≠ 0 := one_ne_zero
    let e0 : k ≃ₗ[k] 𝒜 0 :=
      LinearEquiv.ofBijective
        ({ toFun := fun c => ⟨c • (1 : A), (𝒜 0).smul_mem c (SetLike.one_mem_graded 𝒜)⟩
           map_add' := fun a b => Subtype.ext (add_smul a b 1)
           map_smul' := fun c a => Subtype.ext (mul_smul c a 1) } : k →ₗ[k] 𝒜 0)
        ⟨fun a b h => smul_left_injective k h1_ne (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by rw [h0, Submodule.mem_span_singleton] at hx; obtain ⟨c, rfl⟩ := hx; exact ⟨c, rfl⟩⟩
    let p0 : A →ₗ[k] k :=
      e0.symm.toLinearMap.comp
        ({ toFun := fun a => DirectSum.decompose 𝒜 a 0
           map_add' := fun a b => by rw [DirectSum.decompose_add]; rfl
           map_smul' := fun c a => by rw [DirectSum.decompose_smul]; rfl } : A →ₗ[k] 𝒜 0)
    have hp0_ker : ∀ a : A, p0 a = 0 ↔ a ∈ tailIdeal 𝒜 1 := fun a => by
      constructor
      · intro h j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact e0.symm.injective (by simpa [p0] using h)
      · intro ha
        have h0' : DirectSum.decompose 𝒜 a 0 = 0 := ha 0 (by omega)
        change e0.symm (DirectSum.decompose 𝒜 a 0) = 0
        rw [h0', map_zero]
    let qMap : (A ⧸ tailIdeal 𝒜 1) →ₗ[k] k :=
      (tailIdeal 𝒜 1).restrictScalars k |>.liftQ p0 fun a ha => (hp0_ker a).mpr ha
    have hq_bij : Function.Bijective qMap := by
      constructor
      · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro q hq
        induction q using Submodule.Quotient.induction_on with
        | H a =>
          exact (Submodule.Quotient.mk_eq_zero _).mpr ((hp0_ker a).mp hq)
      · intro c
        refine ⟨Submodule.Quotient.mk (c • (1 : A)), ?_⟩
        change e0.symm (DirectSum.decompose 𝒜 (c • (1 : A)) 0) = c
        rw [show DirectSum.decompose 𝒜 (c • (1 : A)) 0 =
            ⟨c • (1 : A), (𝒜 0).smul_mem c (SetLike.one_mem_graded 𝒜)⟩ from
          Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 ((𝒜 0).smul_mem c (SetLike.one_mem_graded 𝒜)))]
        exact e0.symm_apply_apply c
    exact ⟨LinearEquiv.ofBijective qMap hq_bij⟩

lemma part2 (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (M : Type u) [AddCommGroup M] [Module A M] :
    (∀ i : ℕ, ∃ e : ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) ≃+ annSubmod 𝒜 M i,
      (∀ f, (e f).1 = f (Submodule.Quotient.mk 1)) ∧
      (∀ m (a : A), e.symm m (Submodule.Quotient.mk a) = a • m.1)) ∧
    ∃ e : torsionSubmod 𝒜 M ≃ ColimHom 𝒜 M,
      (∀ m : torsionSubmod 𝒜 M, ∃ (i : ℕ) (f : (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M),
        e m = Quotient.mk (colimSetoid 𝒜 M) ⟨i, f⟩ ∧ f (Submodule.Quotient.mk 1) = m.1) ∧
      (∀ (i : ℕ) (f : (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M),
        (e.symm (Quotient.mk (colimSetoid 𝒜 M) ⟨i, f⟩)).1 = f (Submodule.Quotient.mk 1)) := by
  have hterm : ∀ i : ℕ, ∃ e : ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) ≃+ annSubmod 𝒜 M i,
      (∀ f, (e f).1 = f (Submodule.Quotient.mk 1)) ∧
      (∀ m (a : A), e.symm m (Submodule.Quotient.mk a) = a • m.1) := by
    intro i
    let toM : ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) → annSubmod 𝒜 M i :=
      fun f => ⟨f (Submodule.Quotient.mk 1), fun a ha => by
        rw [← map_smul, show a • (Submodule.Quotient.mk 1 : A ⧸ tailIdeal 𝒜 i) =
            Submodule.Quotient.mk a by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one],
          (Submodule.Quotient.mk_eq_zero _).mpr ha, map_zero]⟩
    let fromM : annSubmod 𝒜 M i → ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) :=
      fun m => (tailIdeal 𝒜 i).liftQ (LinearMap.toSpanSingleton A M m.1) fun a ha => m.2 a ha
    let e : ((A ⧸ tailIdeal 𝒜 i) →ₗ[A] M) ≃+ annSubmod 𝒜 M i :=
      { toFun := toM
        invFun := fromM
        left_inv := fun f => by
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H a =>
            change a • f (Submodule.Quotient.mk 1) = f (Submodule.Quotient.mk a)
            rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        right_inv := fun m => Subtype.ext (one_smul A m.1)
        map_add' := fun f g => Subtype.ext rfl }
    exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩
  let toHom (i : ℕ) (m : M) (hm : ∀ a ∈ tailIdeal 𝒜 i, a • m = 0) :
      (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M :=
    (tailIdeal 𝒜 i).liftQ (LinearMap.toSpanSingleton A M m) fun a ha => hm a ha
  let toColim : torsionSubmod 𝒜 M → ColimHom 𝒜 M := fun m =>
    Quotient.mk (colimSetoid 𝒜 M) ⟨m.2.choose, toHom m.2.choose m.1 m.2.choose_spec⟩
  let fromColim : ColimHom 𝒜 M → torsionSubmod 𝒜 M :=
    Quotient.lift
      (fun x : Σ i : ℕ, (A ⧸ tailIdeal 𝒜 i) →ₗ[A] M =>
        ⟨x.2 (Submodule.Quotient.mk 1), ⟨x.1, fun a ha => by
          rw [← map_smul, show a • (Submodule.Quotient.mk 1 : A ⧸ tailIdeal 𝒜 x.1) =
              Submodule.Quotient.mk a by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one],
            (Submodule.Quotient.mk_eq_zero _).mpr ha, map_zero]⟩⟩)
      (by
        rintro ⟨i, f⟩ ⟨j, g⟩ ⟨m, h1, h2, heq⟩
        apply Subtype.ext
        exact congrArg (fun φ : (A ⧸ tailIdeal 𝒜 m) →ₗ[A] M => φ (Submodule.Quotient.mk 1)) heq)
  let e : torsionSubmod 𝒜 M ≃ ColimHom 𝒜 M :=
    { toFun := toColim
      invFun := fromColim
      left_inv := fun m => Subtype.ext (one_smul A m.1)
      right_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          rcases x with ⟨i, f⟩
          apply Quotient.sound
          let m := fromColim (Quotient.mk (colimSetoid 𝒜 M) ⟨i, f⟩)
          refine ⟨max m.2.choose i, le_max_left _ _, le_max_right _ _, ?_⟩
          apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H a =>
            change a • f (Submodule.Quotient.mk 1) = f (Submodule.Quotient.mk a)
            rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] }
  refine ⟨hterm, e, fun m => ⟨m.2.choose, toHom m.2.choose m.1 m.2.choose_spec, rfl, one_smul A m.1⟩,
    fun _ _ => rfl⟩

lemma part3 (k A : Type u) [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    (K M N : Type u) [AddCommGroup K] [Module A K] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (ι : K →ₗ[A] M) (π : M →ₗ[A] N)
    (hι : Function.Injective ι) (hex : LinearMap.ker π = LinearMap.range ι) :
    ∃ (ι' : torsionSubmod 𝒜 K →ₗ[A] torsionSubmod 𝒜 M)
      (π' : torsionSubmod 𝒜 M →ₗ[A] torsionSubmod 𝒜 N),
      (∀ x, (ι' x).1 = ι x.1) ∧ (∀ y, (π' y).1 = π y.1) ∧
      Function.Injective ι' ∧ LinearMap.ker π' = LinearMap.range ι' := by
  let ι' : torsionSubmod 𝒜 K →ₗ[A] torsionSubmod 𝒜 M :=
    { toFun := fun x => ⟨ι x.1, by
        obtain ⟨i, hi⟩ := x.2
        exact ⟨i, fun a ha => by rw [← map_smul, hi a ha, map_zero]⟩⟩
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul ι r x.1) }
  let π' : torsionSubmod 𝒜 M →ₗ[A] torsionSubmod 𝒜 N :=
    { toFun := fun y => ⟨π y.1, by
        obtain ⟨i, hi⟩ := y.2
        exact ⟨i, fun a ha => by rw [← map_smul, hi a ha, map_zero]⟩⟩
      map_add' := fun x y => Subtype.ext (map_add π x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul π r x.1) }
  refine ⟨ι', π', fun _ => rfl, fun _ => rfl,
    fun a b h => Subtype.ext (hι (congrArg Subtype.val h)), ?_⟩
  ext ⟨m, hm⟩
  constructor
  · intro hker
    have hπm : π m = 0 := congrArg Subtype.val hker
    have hrange : m ∈ LinearMap.range ι := hex ▸ hπm
    obtain ⟨x, hx⟩ := hrange
    have hx_tor : x ∈ torsionSubmod 𝒜 K := by
      obtain ⟨i, hi⟩ := hm
      refine ⟨i, fun a ha => hι ?_⟩
      rw [map_smul, hx, hi a ha, map_zero]
    exact ⟨⟨x, hx_tor⟩, Subtype.ext hx⟩
  · rintro ⟨⟨x, _⟩, hx⟩
    apply Subtype.ext
    change π m = 0
    have hm_eq : ι x = m := congrArg Subtype.val hx
    rw [← hm_eq]
    exact LinearMap.mem_ker.mp (hex.symm ▸ (⟨x, rfl⟩ : ι x ∈ LinearMap.range ι))

lemma part4 (k : Type u) [Field k]
    (𝒜 : ℕ → Submodule k (Polynomial k)) [GradedAlgebra 𝒜]
    (h𝒜 : ∀ n : ℕ, 𝒜 n = polyDegSub k n) :
    torsionSubmod 𝒜 (Polynomial k) = ⊥ ∧
    ∀ n : ℕ, torsionSubmod 𝒜 (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ n}) = ⊤ := by
  have hXi_mem : ∀ i : ℕ, (Polynomial.X : Polynomial k) ^ i ∈ tailIdeal 𝒜 i := fun i j hj => by
    have hmem : (Polynomial.X : Polynomial k) ^ i ∈ 𝒜 i := by
      rw [h𝒜 i]; intro m hm; simp [Polynomial.coeff_X_pow, hm]
    exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hmem (by omega))
  constructor
  · rw [eq_bot_iff]; intro p ⟨i, hi⟩
    have := hi (Polynomial.X ^ i) (hXi_mem i)
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero i Polynomial.X_ne_zero)
  · intro n
    rw [eq_top_iff]; intro q _
    refine ⟨n, fun a ha => ?_⟩
    have hdiv : (Polynomial.X : Polynomial k) ^ n ∣ a := by
      have hvan : ∀ j < n, a.coeff j = 0 := fun j hj => by
        classical
        have hdecomp := (DirectSum.sum_support_decompose 𝒜 a).symm
        rw [hdecomp, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_ge : n ≤ r := by
          by_contra hlt; exact (DFinsupp.mem_support_iff.mp hr) (ha r (by omega))
        have hmem : (DirectSum.decompose 𝒜 a r : Polynomial k) ∈ polyDegSub k r :=
          h𝒜 r ▸ (DirectSum.decompose 𝒜 a r).2
        exact hmem j (by omega)
      exact Polynomial.X_pow_dvd_iff.mpr hvan
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right p _ (Ideal.mem_span_singleton.mpr hdiv)

end OMA116469

theorem OMA.solution : type_of% @OMA.S_mo_116469.main :=
  ⟨OMA116469.part1, OMA116469.part2, OMA116469.part3, OMA116469.part4⟩
