import OMAStatements.S_mo_378109
import Mathlib
-- Credit: @pankajarm

namespace OMA.X378109

open OMA.S_mo_378109

section Schanuel

variable {R : Type} [CommRing R] {F : Type} [AddCommGroup F] [Module R F]
  {E₁ E₀ E₁' E₀' : Type}
  [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₀] [Module R E₀]
  [AddCommGroup E₁'] [Module R E₁'] [AddCommGroup E₀'] [Module R E₀']

/-- the fibre product of the two resolutions -/
def pb (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀') :
    Submodule R (E₀ × E₀') :=
  LinearMap.ker (r₁.p.comp (LinearMap.fst R E₀ E₀') - r₂.p.comp (LinearMap.snd R E₀ E₀'))

theorem mem_pb (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀')
    (x : E₀ × E₀') : x ∈ pb r₁ r₂ ↔ r₁.p x.1 = r₂.p x.2 := by
  simp [pb, sub_eq_zero]

theorem pi_zero (r : ExactTwoTermMod R F E₁ E₀) (z : E₁) : r.p (r.i z) = 0 := by
  have : r.i z ∈ LinearMap.ker r.p := r.exact ▸ LinearMap.mem_range_self r.i z
  exact this

/-- the map from `E₀ × E₁'` into the fibre product -/
noncomputable def toPb (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀')
    (s : E₀ →ₗ[R] E₀') (hs : r₂.p.comp s = r₁.p) : (E₀ × E₁') →ₗ[R] pb r₁ r₂ :=
  LinearMap.codRestrict (pb r₁ r₂)
    (LinearMap.prod (LinearMap.fst R E₀ E₁')
      (s.comp (LinearMap.fst R E₀ E₁') + r₂.i.comp (LinearMap.snd R E₀ E₁')))
    (fun x => by
      rw [mem_pb]
      show r₁.p x.1 = r₂.p (s x.1 + r₂.i x.2)
      rw [map_add, pi_zero, add_zero, ← LinearMap.comp_apply r₂.p s, hs])

theorem toPb_val (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀')
    (s : E₀ →ₗ[R] E₀') (hs : r₂.p.comp s = r₁.p) (x : E₀ × E₁') :
    (toPb r₁ r₂ s hs x).val = (x.1, s x.1 + r₂.i x.2) := rfl

theorem toPb_bij (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀')
    (s : E₀ →ₗ[R] E₀') (hs : r₂.p.comp s = r₁.p) : Function.Bijective (toPb r₁ r₂ s hs) := by
  constructor
  · rintro ⟨x, z⟩ ⟨x', z'⟩ h
    have h' := congrArg Subtype.val h
    rw [toPb_val, toPb_val, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    simp only at h1 h2
    subst h1
    have : z = z' := r₂.i_inj (add_left_cancel h2)
    rw [this]
  · rintro ⟨⟨x, y⟩, hxy⟩
    rw [mem_pb] at hxy
    have hk : y - s x ∈ LinearMap.ker r₂.p := by
      simp only [LinearMap.mem_ker, map_sub]
      rw [← LinearMap.comp_apply r₂.p s, hs]
      simp [hxy]
    rw [← r₂.exact] at hk
    obtain ⟨z, hz⟩ := hk
    refine ⟨(x, z), ?_⟩
    apply Subtype.ext
    rw [toPb_val]
    simp [hz]

/-- the swap of fibre products -/
def swapPb (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀') :
    pb r₁ r₂ →ₗ[R] pb r₂ r₁ :=
  LinearMap.codRestrict (pb r₂ r₁)
    ((LinearEquiv.prodComm R E₀ E₀').toLinearMap.comp (pb r₁ r₂).subtype)
    (fun x => by
      rw [mem_pb]
      have := (mem_pb r₁ r₂ x.1).1 x.2
      simpa using this.symm)

theorem swapPb_bij (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀') :
    Function.Bijective (swapPb r₁ r₂) := by
  constructor
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ he
    have := congrArg Subtype.val he
    simp [swapPb] at this
    obtain ⟨h1, h2⟩ := this
    subst h1; subst h2; rfl
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨⟨(b, a), ?_⟩, ?_⟩
    · rw [mem_pb] at h ⊢; exact h.symm
    · apply Subtype.ext; simp [swapPb]

theorem schanuel (r₁ : ExactTwoTermMod R F E₁ E₀) (r₂ : ExactTwoTermMod R F E₁' E₀') :
    Nonempty ((E₀ × E₁') ≃ₗ[R] (E₀' × E₁)) := by
  obtain ⟨s, hs⟩ := r₁.proj E₀' r₂.p r₂.p_surj
  obtain ⟨s', hs'⟩ := r₂.proj E₀ r₁.p r₁.p_surj
  exact ⟨(LinearEquiv.ofBijective _ (toPb_bij r₁ r₂ s hs)).trans
    ((LinearEquiv.ofBijective _ (swapPb_bij r₁ r₂)).trans
      (LinearEquiv.ofBijective _ (toPb_bij r₂ r₁ s' hs')).symm)⟩

end Schanuel

section Cech

variable {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {T : I → Type} [∀ i, CommRing (T i)]
    {T₂ : I → I → Type} [∀ i j, CommRing (T₂ i j)]
    {T₃ : I → I → I → Type} [∀ i j k, CommRing (T₃ i j k)]

theorem lbc_ext {C : CechRingSystem I R R₂ R₃} (L₁ L₂ : LineBundleCocycle C)
    (h : ∀ i j, (L₁.val i j : R₂ i j) = L₂.val i j) : L₁ = L₂ := by
  obtain ⟨v₁, c₁⟩ := L₁
  obtain ⟨v₂, c₂⟩ := L₂
  have : v₁ = v₂ := funext fun i => funext fun j => Units.ext (h i j)
  subst this
  rfl

theorem part4 (C : CechRingSystem I R R₂ R₃) (D : CechRingSystem I S S₂ S₃)
    (φ : CechRingHom C D) (res : TwoTermResolution C) :
    kmClass (resPullback φ res) = (picPullback φ (kmDet res), kmRank res) := by
  refine Prod.ext ?_ rfl
  show picClass _ = picClass _
  congr 1
  apply lbc_ext
  intro i j
  change ((vbPullback φ res.E₀).g i j).det * ((vbPullback φ res.E₁).gInv i j).det =
    φ.f₂ i j ((res.E₀.g i j).det * (res.E₁.gInv i j).det)
  rw [map_mul, RingHom.map_det, RingHom.map_det]
  rfl

theorem part5 (C : CechRingSystem I R R₂ R₃) (D : CechRingSystem I S S₂ S₃)
    (E : CechRingSystem I T T₂ T₃) (φ : CechRingHom C D) (ψ : CechRingHom D E)
    (L : PicGroup C) (res : TwoTermResolution C) :
      picPullback (CechRingHom.id C) L = L ∧
      picPullback (CechRingHom.comp ψ φ) L = picPullback ψ (picPullback φ L) ∧
      kmClass (resPullback (CechRingHom.id C) res) = kmClass res ∧
      kmClass (resPullback (CechRingHom.comp ψ φ) res) =
        kmClass (resPullback ψ (resPullback φ res)) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · induction L using Quotient.ind with
    | _ ℓ => exact congrArg picClass (lbc_ext _ _ fun i j => rfl)
  · induction L using Quotient.ind with
    | _ ℓ => exact congrArg picClass (lbc_ext _ _ fun i j => rfl)


theorem cg_two {G : Type} [CommGroup G] (x y a b a' b' : G) (h : x * (a * b') = a' * b * y) :
    x * (a * b⁻¹) = a' * b'⁻¹ * y := by
  apply Additive.ofMul.injective
  have h' := congrArg Additive.ofMul h
  simp only [ofMul_mul, ofMul_inv] at h' ⊢
  rw [← sub_eq_zero] at h' ⊢
  convert h' using 1
  abel

theorem cg_three {G : Type} [CommGroup G] (x0 y0 x1 y1 a b a' a'' b' b'' : G)
    (h0 : x0 * a = a' * a'' * y0) (h1 : x1 * b = b' * b'' * y1) :
    x0 * x1⁻¹ * (a * b⁻¹) = a' * b'⁻¹ * (a'' * b''⁻¹) * (y0 * y1⁻¹) := by
  apply Additive.ofMul.injective
  have h0' := congrArg Additive.ofMul h0
  have h1' := congrArg Additive.ofMul h1
  simp only [ofMul_mul, ofMul_inv] at h0' h1' ⊢
  rw [← sub_eq_zero] at h0' h1' ⊢
  have := congrArg₂ (· - ·) h0' h1'
  simp only [sub_zero] at this
  convert this using 1
  abel

theorem iso_rank {C : CechRingSystem I R R₂ R₃} (E F : VectorBundle C) (iso : VBIso E F) :
    E.rank = F.rank := by
  obtain ⟨i, hi⟩ := C.nonempty_nontrivial
  let e : (Fin E.rank → R i) ≃ₗ[R i] (Fin F.rank → R i) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (iso.toHom.mat i)) (Matrix.toLin' (iso.invHom.mat i))
      (by rw [← Matrix.toLin'_mul, iso.right_inv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, iso.left_inv, Matrix.toLin'_one])
  have := e.finrank_eq
  simpa using this

theorem iso_det {C : CechRingSystem I R R₂ R₃} (E F : VectorBundle C) (iso : VBIso E F) :
    LineBundleEquiv (vbDetCocycle E) (vbDetCocycle F) := by
  have hr := iso_rank E F iso
  obtain ⟨rE, gE, gIE, h1, h2, cE⟩ := E
  obtain ⟨rF, gF, gIF, h1', h2', cF⟩ := F
  simp only at hr
  subst hr
  refine ⟨fun i => ⟨(iso.toHom.mat i).det, (iso.invHom.mat i).det, ?_, ?_⟩, fun i j => ?_⟩
  · rw [← Matrix.det_mul, iso.right_inv, Matrix.det_one]
  · rw [← Matrix.det_mul, iso.left_inv, Matrix.det_one]
  · apply Units.ext
    have hc := congrArg Matrix.det (iso.toHom.compat i j)
    rw [Matrix.det_mul, Matrix.det_mul] at hc
    change C.resL i j (iso.toHom.mat i).det * (gE i j).det =
      (gF i j).det * C.resR i j (iso.toHom.mat j).det
    rw [RingHom.map_det, RingHom.map_det]
    exact hc

theorem det_sum_val {C : CechRingSystem I R R₂ R₃} (E F : VectorBundle C) (i j : I) :
    (vbDetCocycle (vbDirectSum E F)).val i j =
      (vbDetCocycle E).val i j * (vbDetCocycle F).val i j := by
  apply Units.ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j))).det = (E.g i j).det * (F.g i j).det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem det_ext_val {C : CechRingSystem I R R₂ R₃} (E' E'' : VectorBundle C)
    (ext : ∀ i j, Matrix (Fin E'.rank) (Fin E''.rank) (R₂ i j)) (hc) (i j : I) :
    (vbDetCocycle (vbExtension E' E'' ext hc)).val i j =
      (vbDetCocycle E').val i j * (vbDetCocycle E'').val i j := by
  apply Units.ext
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E'.g i j) (ext i j) 0 (E''.g i j))).det = (E'.g i j).det * (E''.g i j).det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem part2 (C : CechRingSystem I R R₂ R₃) (res₁ res₂ : TwoTermResolution C)
    (h : SchanuelRelated res₁ res₂) : kmClass res₁ = kmClass res₂ := by
  obtain ⟨iso⟩ := h
  have hr := iso_rank _ _ iso
  obtain ⟨u, hu⟩ := iso_det _ _ iso
  refine Prod.ext ?_ ?_
  · apply Quotient.sound
    refine ⟨u, fun i j => ?_⟩
    have := hu i j
    rw [det_sum_val, det_sum_val] at this
    exact cg_two _ _ _ _ _ _ this
  · change (res₁.E₀.rank : ℤ) - res₁.E₁.rank = (res₂.E₀.rank : ℤ) - res₂.E₁.rank
    change res₁.E₀.rank + res₂.E₁.rank = res₂.E₀.rank + res₁.E₁.rank at hr
    omega

theorem part3 (C : CechRingSystem I R R₂ R₃) (res' res₀ res'' : TwoTermResolution C)
    (h : ResShortExact res' res₀ res'') :
    kmDet res₀ = picMul (kmDet res') (kmDet res'') ∧
        kmRank res₀ = kmRank res' + kmRank res'' := by
  have hr1 := iso_rank _ _ h.iso₁
  have hr0 := iso_rank _ _ h.iso₀
  obtain ⟨u, hu⟩ := iso_det _ _ h.iso₀
  obtain ⟨v, hv⟩ := iso_det _ _ h.iso₁
  refine ⟨?_, ?_⟩
  · apply Quotient.sound
    refine ⟨fun i => u i * (v i)⁻¹, fun i j => ?_⟩
    have h0 := hu i j
    have h1 := hv i j
    rw [det_ext_val] at h0 h1
    simp only [map_mul, map_inv]
    exact cg_three _ _ _ _ _ _ _ _ _ _ h0 h1
  · change res₀.E₀.rank = res'.E₀.rank + res''.E₀.rank at hr0
    change res₀.E₁.rank = res'.E₁.rank + res''.E₁.rank at hr1
    unfold kmRank
    rw [hr0, hr1]
    push_cast
    ring

/-- line bundle as a rank one vector bundle -/
def lineVB {C : CechRingSystem I R R₂ R₃} (ℓ : LineBundleCocycle C) : VectorBundle C where
  rank := 1
  g i j := Matrix.of fun _ _ => (ℓ.val i j : R₂ i j)
  gInv i j := Matrix.of fun _ _ => ((ℓ.val i j)⁻¹ : (R₂ i j)ˣ)
  g_mul_gInv i j := by
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  gInv_mul_g i j := by
    ext a b; fin_cases a; fin_cases b; simp [Matrix.mul_apply]
  cocycle i j k := by
    ext a b; fin_cases a; fin_cases b
    have := congrArg Units.val (ℓ.cocycle i j k)
    simpa [Matrix.mul_apply] using this

/-- trivial vector bundle -/
def trivVB (C : CechRingSystem I R R₂ R₃) (n : ℕ) : VectorBundle C where
  rank := n
  g _ _ := 1
  gInv _ _ := 1
  g_mul_gInv _ _ := mul_one 1
  gInv_mul_g _ _ := mul_one 1
  cocycle i j k := by simp

/-- zero morphism of vector bundles -/
def zeroHom' {C : CechRingSystem I R R₂ R₃} (E F : VectorBundle C) : VBHom E F where
  mat _ := 0
  compat i j := by simp

theorem part6 (C : CechRingSystem I R R₂ R₃) (L : PicGroup C) (n : ℤ) :
      ∃ res : TwoTermResolution C,
        kmClass res = (L, n) ∧ (0 ≤ n → res.E₁.rank ≤ res.E₀.rank) := by
  induction L using Quotient.ind with
  | _ ℓ =>
    let E₀ := vbDirectSum (lineVB ℓ) (trivVB C n.toNat)
    let E₁ := trivVB C (1 + (-n).toNat)
    refine ⟨⟨E₁, E₀, zeroHom' E₁ E₀⟩, Prod.ext ?_ ?_, fun hn => ?_⟩
    · apply Quotient.sound
      refine ⟨fun _ => 1, fun i j => ?_⟩
      apply Units.ext
      change C.resL i j 1 * (((E₀.g i j).det * (E₁.gInv i j).det)) =
        (ℓ.val i j : R₂ i j) * C.resR i j 1
      rw [map_one, map_one, one_mul, mul_one]
      change (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((lineVB ℓ).g i j) 0 0 ((trivVB C n.toNat).g i j))).det *
          (1 : Matrix (Fin (1 + (-n).toNat)) (Fin (1 + (-n).toNat)) (R₂ i j)).det = _
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
      have d1 : ((lineVB ℓ).g i j).det = (ℓ.val i j : R₂ i j) := by
        change (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (ℓ.val i j : R₂ i j)).det = _
        simp [Matrix.det_unique]
      have d2 : ∀ m, ((trivVB C m).g i j).det = 1 := fun m => Matrix.det_one
      have d3 : ∀ m, ((trivVB C m).gInv i j).det = 1 := fun m => Matrix.det_one
      have d3' := d3 (1 + (-n).toNat)
      rw [d1, d2, mul_one]
      exact (congrArg _ d3').trans (mul_one _)
    · change ((1 + n.toNat : ℕ) : ℤ) - ((1 + (-n).toNat : ℕ) : ℤ) = n
      omega
    · change 1 + (-n).toNat ≤ 1 + n.toNat
      omega

end Cech

end OMA.X378109

theorem OMA.solution : type_of% @OMA.S_mo_378109.main :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r₁ r₂ => OMA.X378109.schanuel r₁ r₂,
   fun C r₁ r₂ h => OMA.X378109.part2 C r₁ r₂ h,
   fun C r' r₀ r'' h => OMA.X378109.part3 C r' r₀ r'' h,
   fun C D φ res => OMA.X378109.part4 C D φ res,
   fun C D E φ ψ L res => OMA.X378109.part5 C D E φ ψ L res,
   fun C L n => OMA.X378109.part6 C L n⟩
