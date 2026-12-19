import OMAStatements.S_mo_293277

open OMA.S_mo_293277

namespace OMA.P_mo_293277

universe u

section SemisimpleHelpers

private lemma isSemisimpleModule_of_subsingleton {R : Type u} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M] :
    IsSemisimpleModule R M := by
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  exact Subsingleton.elim _ _

private lemma isSemisimpleModule_prod {R : Type u} [CommRing R]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [IsSemisimpleModule R M₁] [IsSemisimpleModule R M₂] :
    IsSemisimpleModule R (M₁ × M₂) := by
  have h1 : IsSemisimpleModule R (LinearMap.range (LinearMap.inl R M₁ M₂)) :=
    IsSemisimpleModule.range (LinearMap.inl R M₁ M₂)
  have h2 : IsSemisimpleModule R (LinearMap.range (LinearMap.inr R M₁ M₂)) :=
    IsSemisimpleModule.range (LinearMap.inr R M₁ M₂)
  have hsup : IsSemisimpleModule R
      (LinearMap.range (LinearMap.inl R M₁ M₂) ⊔ LinearMap.range (LinearMap.inr R M₁ M₂) :
        Submodule R (M₁ × M₂)) :=
    IsSemisimpleModule.sup h1 h2
  have htop : (LinearMap.range (LinearMap.inl R M₁ M₂) ⊔
      LinearMap.range (LinearMap.inr R M₁ M₂) : Submodule R (M₁ × M₂)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, y⟩ _
    have hx : (x, (0 : M₂)) ∈ LinearMap.range (LinearMap.inl R M₁ M₂) := ⟨x, rfl⟩
    have hy : ((0 : M₁), y) ∈ LinearMap.range (LinearMap.inr R M₁ M₂) := ⟨y, rfl⟩
    have hxy := Submodule.add_mem_sup hx hy
    simpa using hxy
  exact IsSemisimpleModule.congr
    ((Submodule.topEquiv (R := R) (M := M₁ × M₂)).symm.trans (LinearEquiv.ofEq _ _ htop.symm))

private lemma isSemisimpleModule_fin_quotient {R : Type u} [CommRing R]
    (m : Ideal R) [m.IsMaximal] : ∀ b : ℕ, IsSemisimpleModule R (Fin b → R ⧸ m)
  | 0 => isSemisimpleModule_of_subsingleton
  | b + 1 => by
    have h1 : IsSimpleModule R (R ⧸ m) := by
      rw [isSimpleModule_iff_isCoatom]
      exact Ideal.isMaximal_def.mp inferInstance
    have h2 : IsSemisimpleModule R (Fin b → R ⧸ m) := isSemisimpleModule_fin_quotient m b
    have h3 : IsSemisimpleModule R ((R ⧸ m) × (Fin b → R ⧸ m)) := isSemisimpleModule_prod
    let e : (Fin (b + 1) → R ⧸ m) ≃ₗ[R] (R ⧸ m) × (Fin b → R ⧸ m) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by
          ext
          · simp
          · simp
        map_add' := fun f g => by ext <;> simp
        map_smul' := fun r f => by ext <;> simp }
    exact IsSemisimpleModule.congr e

end SemisimpleHelpers

section Direction1

/-- Over a local ring `A` with maximal ideal `𝔪`, the kernel of any surjective `A`-linear map
from `Fin n → A` to a module `Q` annihilated by `𝔪` is isomorphic to `(Fin a → A) × (Fin b → 𝔪)`. -/
private lemma ker_surjective_of_maximalIdeal_smul_eq_zero
    {A : Type u} [CommRing A] [IsLocalRing A]
    {Q : Type u} [AddCommGroup Q] [Module A Q]
    (n : ℕ) (g : (Fin n → A) →ₗ[A] Q) (hg : Function.Surjective g)
    (hQ : ∀ x ∈ IsLocalRing.maximalIdeal A, ∀ q : Q, x • q = 0) :
    ∃ a b : ℕ, Nonempty (LinearMap.ker g ≃ₗ[A]
      (Fin a → A) × (Fin b → IsLocalRing.maximalIdeal A)) := by
  classical
  let 𝔪 := IsLocalRing.maximalIdeal A
  let k := A ⧸ 𝔪
  have : 𝔪.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  letI : Field k := Ideal.Quotient.field 𝔪
  letI : Module k Q :=
    { smul := fun r q => Quotient.liftOn' r (fun a => a • q) fun a₁ a₂ h => by
        change a₁ • q = a₂ • q
        have hmem : a₁ - a₂ ∈ 𝔪 := Ideal.Quotient.eq.mp (Quotient.sound h)
        have h0 : (a₁ - a₂) • q = 0 := hQ (a₁ - a₂) hmem q
        rw [sub_smul, sub_eq_zero] at h0
        exact h0
      one_smul := fun q => one_smul A q
      mul_smul := fun r s q => by
        refine Quotient.inductionOn₂' r s fun a b => ?_
        exact mul_smul a b q
      smul_zero := fun r => by
        refine Quotient.inductionOn' r fun a => ?_
        exact smul_zero a
      smul_add := fun r q₁ q₂ => by
        refine Quotient.inductionOn' r fun a => ?_
        exact smul_add a q₁ q₂
      add_smul := fun r s q => by
        refine Quotient.inductionOn₂' r s fun a b => ?_
        exact add_smul a b q
      zero_smul := fun q => zero_smul A q }
  have hsmul_mk : ∀ (a : A) (q : Q), (Ideal.Quotient.mk 𝔪 a : k) • q = a • q :=
    fun _ _ => rfl
  let qmap : (Fin n → A) →ₗ[A] (Fin n → k) :=
    { toFun := fun v i => Ideal.Quotient.mk 𝔪 (v i)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun r v => by ext i; simp [Algebra.smul_def] }
  have hqmap_surj : Function.Surjective qmap := by
    intro w
    choose f hf using fun i => Ideal.Quotient.mk_surjective (w i)
    exact ⟨f, funext hf⟩
  have hqmap_ker : ∀ v₁ v₂ : Fin n → A, qmap v₁ = qmap v₂ → g v₁ = g v₂ := by
    intro v₁ v₂ h
    have hv : ∀ i, v₁ i - v₂ i ∈ 𝔪 := fun i => by
      have hi : Ideal.Quotient.mk 𝔪 (v₁ i) = Ideal.Quotient.mk 𝔪 (v₂ i) := congrFun h i
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hi
      exact hi
    rw [← sub_eq_zero, ← map_sub]
    have hdecomp : v₁ - v₂ = ∑ i : Fin n, (v₁ i - v₂ i) • Pi.single i (1 : A) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    exact hQ _ (hv i) _
  let gbar : (Fin n → k) →ₗ[k] Q :=
    { toFun := fun w => g (Classical.choose (hqmap_surj w))
      map_add' := fun w₁ w₂ => by
        rw [← map_add]
        apply hqmap_ker
        rw [Classical.choose_spec (hqmap_surj (w₁ + w₂)), map_add,
          Classical.choose_spec (hqmap_surj w₁), Classical.choose_spec (hqmap_surj w₂)]
      map_smul' := fun r w => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.id_apply]
        rw [hsmul_mk, ← map_smul]
        apply hqmap_ker
        simp only [map_smul, Classical.choose_spec (hqmap_surj _)]
        ext i
        simp only [qmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Algebra.smul_def]
        rfl }
  have hgbar_q : ∀ v : Fin n → A, gbar (qmap v) = g v := fun v =>
    hqmap_ker _ _ (Classical.choose_spec (hqmap_surj (qmap v)))
  have hgbar_surj : Function.Surjective gbar := fun y => by
    obtain ⟨v, rfl⟩ := hg y
    exact ⟨qmap v, hgbar_q v⟩
  haveI : FiniteDimensional k (LinearMap.ker gbar) := inferInstance
  haveI : FiniteDimensional k Q := Module.Finite.of_surjective gbar hgbar_surj
  let a := Module.finrank k (LinearMap.ker gbar)
  let b := Module.finrank k Q
  let bu : Module.Basis (Fin a) k (LinearMap.ker gbar) := Module.finBasis k (LinearMap.ker gbar)
  let bv : Module.Basis (Fin b) k Q := Module.finBasis k Q
  choose vbar hvbar using fun j : Fin b => hgbar_surj (bv j)
  let btot_vec : Fin a ⊕ Fin b → (Fin n → k) :=
    Sum.elim (fun i => (bu i : Fin n → k)) vbar
  have hli : LinearIndependent k btot_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    have hgv : ∑ j : Fin b, c (Sum.inr j) • bv j = 0 := by
      have h0 := congrArg gbar hc
      rw [map_zero, map_add, map_sum, map_sum] at h0
      simp only [btot_vec, Sum.elim_inl, Sum.elim_inr] at h0
      have h1 : ∑ i : Fin a, gbar (c (Sum.inl i) • (bu i : Fin n → k)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [map_smul, LinearMap.mem_ker.mp (bu i).2, smul_zero]
      rw [h1, zero_add] at h0
      simpa only [map_smul, hvbar] using h0
    have hc_r : ∀ j : Fin b, c (Sum.inr j) = 0 :=
      (Fintype.linearIndependent_iff.mp bv.linearIndependent) _ hgv
    have hgu : ∑ i : Fin a, c (Sum.inl i) • (bu i : Fin n → k) = 0 := by
      have h2 : ∑ j : Fin b, c (Sum.inr j) • vbar j = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hc_r j, zero_smul]
      simpa [btot_vec, h2] using hc
    have hgu' : ∑ i : Fin a, c (Sum.inl i) • bu i = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hgu
    have hc_l : ∀ i : Fin a, c (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.mp bu.linearIndependent) _ hgu'
    intro x
    cases x with
    | inl i => exact hc_l i
    | inr j => exact hc_r j
  have hsp : ⊤ ≤ Submodule.span k (Set.range btot_vec) := by
    intro w _
    let cv := bv.repr (gbar w)
    have hmem : w - ∑ j : Fin b, cv j • vbar j ∈ LinearMap.ker gbar := by
      rw [LinearMap.mem_ker, map_sub, map_sum]
      simp only [map_smul, hvbar]
      rw [show (∑ j : Fin b, cv j • bv j) = gbar w by exact bv.sum_repr (gbar w), sub_self]
    let cu := bu.repr ⟨w - ∑ j : Fin b, cv j • vbar j, hmem⟩
    have hdecomp : w = ∑ i : Fin a, cu i • (bu i : Fin n → k) + ∑ j : Fin b, cv j • vbar j := by
      have h1 : ∑ i : Fin a, cu i • bu i = ⟨w - ∑ j : Fin b, cv j • vbar j, hmem⟩ :=
        bu.sum_repr _
      have h2 := congrArg Subtype.val h1
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      rw [h2, sub_add_cancel]
    rw [hdecomp]
    apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    · apply Submodule.sum_mem
      intro j _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
  let btot : Module.Basis (Fin a ⊕ Fin b) k (Fin n → k) := Module.Basis.mk hli hsp
  have hcard : Fintype.card (Fin a ⊕ Fin b) = Fintype.card (Fin n) := by
    have h1 := Module.finrank_eq_card_basis btot
    have h2 := Module.finrank_fin_fun k (n := n)
    rw [Fintype.card_fin]
    omega
  let eIdx : Fin a ⊕ Fin b ≃ Fin n := Fintype.equivOfCardEq hcard
  choose u hu using fun i : Fin a => hqmap_surj (bu i : Fin n → k)
  choose v hv using fun j : Fin b => hqmap_surj (vbar j)
  let liftVec : Fin a ⊕ Fin b → (Fin n → A) := Sum.elim u v
  have hliftVec : ∀ x : Fin a ⊕ Fin b, qmap (liftVec x) = btot x := by
    intro x
    cases x with
    | inl i =>
      simpa [btot, btot_vec, liftVec] using hu i
    | inr j =>
      simpa [btot, btot_vec, liftVec] using hv j
  let T : Matrix (Fin n) (Fin n) A := Matrix.of fun r c => liftVec (eIdx.symm c) r
  let Tk : Matrix (Fin n) (Fin n) k := T.map (Ideal.Quotient.mk 𝔪)
  have hTk_mulVec : ∀ w : Fin n → k, Tk.mulVec w = ∑ c : Fin n, w c • btot (eIdx.symm c) := by
    intro w
    ext r
    simp only [Tk, T, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro c _
    have hrc : Ideal.Quotient.mk 𝔪 (liftVec (eIdx.symm c) r) = btot (eIdx.symm c) r :=
      congrFun (hliftVec (eIdx.symm c)) r
    rw [hrc, mul_comm]
  have hTk_inj : Function.Injective (Matrix.mulVecLin Tk) := by
    intro w₁ w₂ h
    have h0 : Matrix.mulVecLin Tk (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
    have h1 : ∑ c : Fin n, (w₁ - w₂) c • btot (eIdx.symm c) = 0 := by
      simpa only [Matrix.mulVecLin_apply, hTk_mulVec] using h0
    have h2 : ∑ x : Fin a ⊕ Fin b, (w₁ - w₂) (eIdx x) • btot x = 0 := by
      have hcomp := Equiv.sum_comp eIdx (fun c => (w₁ - w₂) c • btot (eIdx.symm c))
      simpa only [Equiv.symm_apply_apply] using hcomp.trans h1
    have h3 := (Fintype.linearIndependent_iff.mp btot.linearIndependent) _ h2
    ext c
    have hc := h3 (eIdx.symm c)
    simp only [Equiv.apply_symm_apply, Pi.sub_apply, sub_eq_zero] at hc
    exact hc
  have hTk_det_ne : Tk.det ≠ 0 := by
    intro hdet
    obtain ⟨w, hw0, hTw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hw0 (hTk_inj (by simpa [Matrix.mulVecLin_apply] using hTw))
  have hT_det_unit : IsUnit T.det := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    apply hTk_det_ne
    change ((Ideal.Quotient.mk 𝔪).mapMatrix T).det = 0
    rw [← RingHom.map_det]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hT_det_unit
  let eT : (Fin n → A) ≃ₗ[A] (Fin n → A) :=
    LinearEquiv.ofBijective (Matrix.toLin' T)
      ((Module.End.isUnit_iff _).mp
        ((Matrix.toLinAlgEquiv' (R := A) (n := Fin n)).toRingEquiv.toRingHom.isUnit_map hT_unit))
  let eSplit : ((Fin a → A) × (Fin b → A)) ≃ₗ[A] (Fin n → A) :=
    { toFun := fun p c => Sum.elim p.1 p.2 (eIdx.symm c)
      invFun := fun w => (fun i => w (eIdx (Sum.inl i)), fun j => w (eIdx (Sum.inr j)))
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun w => by
        ext c
        dsimp
        cases hx : eIdx.symm c with
        | inl i =>
          have : eIdx (Sum.inl i) = c := by rw [← hx, Equiv.apply_symm_apply]
          simp [this]
        | inr j =>
          have : eIdx (Sum.inr j) = c := by rw [← hx, Equiv.apply_symm_apply]
          simp [this]
      map_add' := fun p₁ p₂ => by
        ext c
        dsimp
        cases eIdx.symm c <;> simp
      map_smul' := fun r p => by
        ext c
        dsimp
        cases eIdx.symm c <;> simp }
  let Φ : ((Fin a → A) × (Fin b → A)) ≃ₗ[A] (Fin n → A) := eSplit.trans eT
  have hΦ_apply : ∀ p : (Fin a → A) × (Fin b → A),
      Φ p = ∑ i : Fin a, p.1 i • u i + ∑ j : Fin b, p.2 j • v j := by
    intro ⟨x, y⟩
    ext r
    change (T.mulVec (eSplit (x, y))) r = _
    simp only [T, Matrix.mulVec, dotProduct, Matrix.of_apply, eSplit, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp [liftVec, mul_comm]
    · apply Finset.sum_congr rfl
      intro j _
      simp [liftVec, mul_comm]
  have hgΦ : ∀ p : (Fin a → A) × (Fin b → A),
      g (Φ p) = ∑ j : Fin b, (Ideal.Quotient.mk 𝔪 (p.2 j) : k) • bv j := by
    intro ⟨x, y⟩
    rw [← hgbar_q, hΦ_apply, map_add, map_sum, map_sum]
    have hq_smul : ∀ (c : A) (w : Fin n → A), qmap (c • w) = (Ideal.Quotient.mk 𝔪 c : k) • qmap w := by
      intro c w
      ext r
      simp [qmap, Algebra.smul_def]
    simp only [hq_smul, hu, hv, map_add, map_sum, map_smul]
    have h1 : ∑ i : Fin a, (Ideal.Quotient.mk 𝔪 (x i) : k) • gbar (bu i : Fin n → k) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [LinearMap.mem_ker.mp (bu i).2, smul_zero]
    rw [h1, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [hvbar j]
  have hker_iff : ∀ p : (Fin a → A) × (Fin b → A),
      Φ p ∈ LinearMap.ker g ↔ ∀ j : Fin b, p.2 j ∈ 𝔪 := by
    intro p
    rw [LinearMap.mem_ker, hgΦ]
    constructor
    · intro h j
      have h0 := (Fintype.linearIndependent_iff.mp bv.linearIndependent) _ h j
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    · intro h
      apply Finset.sum_eq_zero
      intro j _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h j), zero_smul]
  refine ⟨a, b, ⟨?_⟩⟩
  refine
    { toFun := fun z =>
        ((Φ.symm z.1).1, fun j => ⟨(Φ.symm z.1).2 j, (hker_iff (Φ.symm z.1)).mp (by simp [z.2]) j⟩)
      invFun := fun p =>
        ⟨Φ (p.1, fun j => (p.2 j : A)), (hker_iff (p.1, fun j => (p.2 j : A))).mpr (fun j => (p.2 j).2)⟩
      left_inv := fun z => by
        apply Subtype.ext
        simp
      right_inv := fun ⟨x, y⟩ => by
        ext i <;> simp
      map_add' := fun z₁ z₂ => by
        ext i <;> simp
      map_smul' := fun r z => by
        ext i <;> simp }

private lemma mk'_smul_mk_atPrime {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] (m : Ideal R) [m.IsPrime] (r : R) (q : M) (s t : m.primeCompl) :
    IsLocalization.mk' (Localization.AtPrime m) r s • LocalizedModule.mk q t =
      LocalizedModule.mk (r • q) (s * t) := by
  rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]

private lemma mk_add_mk_one {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] (m : Ideal R) [m.IsPrime] (x y : M) :
    LocalizedModule.mk (x + y) (1 : m.primeCompl) =
      LocalizedModule.mk x (1 : m.primeCompl) + LocalizedModule.mk y (1 : m.primeCompl) := by
  rw [LocalizedModule.mk_add_mk, mul_one, one_smul, one_smul]

/-- In a semisimple `R`-module `Q`, every element of the maximal ideal of `R_m` annihilates `Q_m`. -/
private lemma maximalIdeal_smul_localized_semisimple
    {R : Type u} [CommRing R] {Q : Type u} [AddCommGroup Q] [Module R Q]
    [IsSemisimpleModule R Q] (m : Ideal R) [m.IsMaximal] :
    ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m),
      ∀ z : LocalizedModule.AtPrime m Q, x • z = 0 := by
  have hgen : ∀ (r : R), r ∈ m → ∀ (q : Q),
      LocalizedModule.mk (r • q) (1 : m.primeCompl) = 0 := by
    intro r hr
    let N : Submodule R Q :=
      { carrier := { q : Q | LocalizedModule.mk (r • q) (1 : m.primeCompl) = 0 }
        add_mem' := fun {x y} hx hy => by
          change LocalizedModule.mk (r • (x + y)) (1 : m.primeCompl) = 0
          rw [smul_add, mk_add_mk_one, hx, hy, add_zero]
        zero_mem' := by
          change LocalizedModule.mk (r • (0 : Q)) (1 : m.primeCompl) = 0
          simp
        smul_mem' := fun c x hx => by
          change LocalizedModule.mk (r • (c • x)) (1 : m.primeCompl) = 0
          rw [smul_comm]
          have h1 : LocalizedModule.mk (c • (r • x)) (1 : m.primeCompl) =
              algebraMap R (Localization.AtPrime m) c • LocalizedModule.mk (r • x) (1 : m.primeCompl) := by
            rw [← IsLocalization.mk'_one (M := m.primeCompl) (Localization.AtPrime m) c,
              mk'_smul_mk_atPrime, one_mul]
          rw [h1, hx, smul_zero] }
    have htop : (⊤ : Submodule R Q) ≤ N := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top (R := R) (M := Q)]
      refine sSup_le ?_
      rintro S hS q hq
      have : IsSimpleModule R S := hS
      let I := Module.annihilator R S
      have hImax : I.IsMaximal := IsSimpleModule.annihilator_isMaximal
      by_cases hIm : I = m
      · have hrI : r ∈ I := hIm ▸ hr
        have h0 : r • (⟨q, hq⟩ : S) = 0 := Module.mem_annihilator.mp hrI ⟨q, hq⟩
        have h0' : r • q = 0 := congrArg Subtype.val h0
        change LocalizedModule.mk (r • q) (1 : m.primeCompl) = 0
        rw [h0', LocalizedModule.zero_mk]
      · have hnotle : ¬ I ≤ m := fun hle => hIm (hImax.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hle)
        rw [SetLike.not_le_iff_exists] at hnotle
        obtain ⟨u, huI, hum⟩ := hnotle
        have hu0 : u • (⟨q, hq⟩ : S) = 0 := Module.mem_annihilator.mp huI ⟨q, hq⟩
        have hu0' : u • q = 0 := congrArg Subtype.val hu0
        change LocalizedModule.mkLinearMap m.primeCompl Q (r • q) = 0
        rw [IsLocalizedModule.eq_zero_iff m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl Q)]
        refine ⟨⟨u, hum⟩, ?_⟩
        change u • (r • q) = 0
        rw [smul_comm, hu0', smul_zero]
    intro q
    exact htop trivial
  intro x hx z
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
  have hr : r ∈ m := (IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime m) m r s).mp hx
  refine LocalizedModule.induction_on (fun q t => ?_) z
  change IsLocalization.mk' (Localization.AtPrime m) r s • LocalizedModule.mk q t = 0
  rw [mk'_smul_mk_atPrime]
  have h1 : LocalizedModule.mk (r • q) (s * t) =
      IsLocalization.mk' (Localization.AtPrime m) 1 (s * t) •
        LocalizedModule.mk (r • q) (1 : m.primeCompl) := by
    rw [mk'_smul_mk_atPrime, one_smul, mul_one]
  rw [h1, hgen r hr q, smul_zero]

private theorem direction_backward
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    (h : EmbedsInProjectiveWithSemisimpleCokernel R M) :
    IsLocallyFreePlusMaximal R M := by
  classical
  rcases h with ⟨P, hPG, hPM, hPfin, hPproj, f, hf_inj, hQss⟩
  letI := hPG
  letI := hPM
  haveI := hPfin
  haveI := hPproj
  haveI := hQss
  intro m hm
  let A := Localization.AtPrime m
  let Q := P ⧸ LinearMap.range f
  let π : P →ₗ[R] Q := Submodule.mkQ (LinearMap.range f)
  have hex : Function.Exact f π := by
    rw [LinearMap.exact_iff]
    exact Submodule.ker_mkQ (LinearMap.range f)
  let f_m := LocalizedModule.map m.primeCompl f
  let π_m := LocalizedModule.map m.primeCompl π
  have hf_m_inj : Function.Injective f_m := LocalizedModule.map_injective m.primeCompl f hf_inj
  have hπ_m_surj : Function.Surjective π_m :=
    LocalizedModule.map_surjective m.primeCompl π (Submodule.mkQ_surjective _)
  have hex_m : Function.Exact f_m π_m := by
    have h1 := LocalizedModule.map_exact m.primeCompl f π hex
    exact h1
  have hker_eq : LinearMap.ker π_m = LinearMap.range f_m := by
    ext x
    exact hex_m x
  let eM_ker : LocalizedModule.AtPrime m M ≃ₗ[A] LinearMap.ker π_m :=
    (LinearEquiv.ofInjective f_m hf_m_inj).trans (LinearEquiv.ofEq _ _ hker_eq.symm)
  haveI : Module.Finite A (LocalizedModule.AtPrime m P) :=
    Module.Finite.of_isLocalizedModule m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl P)
  haveI : Module.Flat A (LocalizedModule.AtPrime m P) := inferInstance
  haveI : Module.Free A (LocalizedModule.AtPrime m P) := Module.free_of_flat_of_isLocalRing
  let n := Module.finrank A (LocalizedModule.AtPrime m P)
  let eP : LocalizedModule.AtPrime m P ≃ₗ[A] (Fin n → A) :=
    (Module.finBasis A (LocalizedModule.AtPrime m P)).equivFun
  let g : (Fin n → A) →ₗ[A] LocalizedModule.AtPrime m Q := π_m.comp eP.symm.toLinearMap
  have hg_surj : Function.Surjective g := hπ_m_surj.comp eP.symm.surjective
  have hQ_ann : ∀ x ∈ IsLocalRing.maximalIdeal A, ∀ z : LocalizedModule.AtPrime m Q, x • z = 0 :=
    maximalIdeal_smul_localized_semisimple m
  obtain ⟨a, b, ⟨eKer⟩⟩ := ker_surjective_of_maximalIdeal_smul_eq_zero n g hg_surj hQ_ann
  let eKer2 : LinearMap.ker π_m ≃ₗ[A] LinearMap.ker g :=
    { toFun := fun z => ⟨eP z.1, by simp [g, LinearMap.mem_ker.mp z.2]⟩
      invFun := fun z => ⟨eP.symm z.1, by
        rw [LinearMap.mem_ker]
        exact LinearMap.mem_ker.mp z.2⟩
      left_inv := fun z => by apply Subtype.ext; simp
      right_inv := fun z => by apply Subtype.ext; simp
      map_add' := fun z₁ z₂ => by apply Subtype.ext; simp
      map_smul' := fun r z => by apply Subtype.ext; simp }
  exact ⟨a, b, ⟨(eM_ker.trans eKer2).trans eKer⟩⟩

end Direction1

section Direction2

open TensorProduct

/-- If `p < m` (with `p` prime, `m` maximal), then base change of `m R_m` to `R_p` is isomorphic
to `R_p`. -/
private lemma baseChange_maximalIdeal_equiv
    {R : Type u} [CommRing R] {p m : Ideal R} [p.IsPrime] [m.IsMaximal]
    (hpm : p < m) :
    letI : Algebra (Localization.AtPrime m) (Localization.AtPrime p) :=
      IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime m)
        (Localization.AtPrime p) m.primeCompl p.primeCompl (fun _ hx hxp => hx (hpm.le hxp))
    Nonempty (Localization.AtPrime p ⊗[Localization.AtPrime m]
        IsLocalRing.maximalIdeal (Localization.AtPrime m) ≃ₗ[Localization.AtPrime p]
        Localization.AtPrime p) := by
  let R_m := Localization.AtPrime m
  let R_p := Localization.AtPrime p
  letI : Algebra R_m R_p :=
    IsLocalization.localizationAlgebraOfSubmonoidLe R_m R_p m.primeCompl p.primeCompl
      (fun _ hx hxp => hx (hpm.le hxp))
  haveI : IsScalarTower R R_m R_p :=
    IsLocalization.localization_isScalarTower_of_submonoid_le ..
  obtain ⟨x, hxm, hxp⟩ := SetLike.exists_of_lt hpm
  let 𝔪 := IsLocalRing.maximalIdeal R_m
  let xm : 𝔪 := ⟨algebraMap R R_m x,
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R_m m x).mpr hxm⟩
  let u : R_pˣ := (IsLocalization.map_units R_p (⟨x, hxp⟩ : p.primeCompl)).unit
  have hu : (u : R_p) = algebraMap R_m R_p (xm : R_m) := by
    change algebraMap R R_p x = algebraMap R_m R_p (algebraMap R R_m x)
    exact IsScalarTower.algebraMap_apply R R_m R_p x
  let toFun : R_p ⊗[R_m] 𝔪 →ₗ[R_p] R_p :=
    AlgebraTensorModule.lift
      { toFun := fun r =>
          { toFun := fun y => r * algebraMap R_m R_p (y : R_m)
            map_add' := fun y₁ y₂ => by simp [mul_add]
            map_smul' := fun c y => by
              simp only [RingHom.id_apply, SetLike.val_smul, smul_eq_mul, map_mul,
                Algebra.smul_def]
              ring }
        map_add' := fun r₁ r₂ => by ext y; simp [add_mul]
        map_smul' := fun c r => by ext y; simp [smul_eq_mul, mul_assoc] }
  let invFun : R_p →ₗ[R_p] R_p ⊗[R_m] 𝔪 :=
    { toFun := fun r => (r * (↑u⁻¹ : R_p)) ⊗ₜ[R_m] xm
      map_add' := fun r₁ r₂ => by rw [add_mul, add_tmul]
      map_smul' := fun c r => by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact (smul_tmul' c (r * (↑u⁻¹ : R_p)) xm).symm }
  refine ⟨LinearEquiv.ofLinearMap toFun invFun ?_ ?_⟩
  · apply LinearMap.ext
    intro r
    change toFun ((r * (↑u⁻¹ : R_p)) ⊗ₜ[R_m] xm) = r
    dsimp only [toFun]
    rw [AlgebraTensorModule.lift_apply, lift.tmul]
    change r * (↑u⁻¹ : R_p) * algebraMap R_m R_p (xm : R_m) = r
    rw [← hu, mul_assoc, u.inv_mul, mul_one]
  · apply LinearMap.restrictScalars_injective R_m
    apply TensorProduct.ext'
    intro r y
    simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.id_apply, invFun,
      toFun, LinearMap.coe_mk, AddHom.coe_mk, AlgebraTensorModule.lift_apply, lift.tmul]
    have hcomm : (y : R_m) • xm = (xm : R_m) • y := by
      apply Subtype.ext
      simp only [SetLike.val_smul, smul_eq_mul]
      exact mul_comm _ _
    calc
      (r * algebraMap R_m R_p (y : R_m) * (↑u⁻¹ : R_p)) ⊗ₜ[R_m] xm
          = (algebraMap R_m R_p (y : R_m) * (r * (↑u⁻¹ : R_p))) ⊗ₜ[R_m] xm := by congr 1; ring
      _ = (r * (↑u⁻¹ : R_p)) ⊗ₜ[R_m] ((y : R_m) • xm) := by
            rw [← Algebra.smul_def, smul_tmul]
      _ = (r * (↑u⁻¹ : R_p)) ⊗ₜ[R_m] ((xm : R_m) • y) := by rw [hcomm]
      _ = (algebraMap R_m R_p (xm : R_m) * (r * (↑u⁻¹ : R_p))) ⊗ₜ[R_m] y := by
            rw [← smul_tmul, Algebra.smul_def]
      _ = (r * ((↑u⁻¹ : R_p) * (u : R_p))) ⊗ₜ[R_m] y := by rw [← hu]; congr 1; ring
      _ = r ⊗ₜ[R_m] y := by rw [u.inv_mul, mul_one]

/-- Every non-maximal prime ideal lies in `Module.freeLocus R M`. -/
private lemma mem_freeLocus_of_not_isMaximal
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (hM : IsLocallyFreePlusMaximal R M) (p : PrimeSpectrum R)
    (hnotmax : ¬ p.asIdeal.IsMaximal) :
    p ∈ Module.freeLocus R M := by
  obtain ⟨m, hm, hpm_le⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  have hpm : p.asIdeal < m := lt_of_le_of_ne hpm_le (fun heq => hnotmax (heq ▸ hm))
  haveI := hm
  obtain ⟨a, b, ⟨e⟩⟩ := hM m
  let R_m := Localization.AtPrime m
  let R_p := Localization.AtPrime p.asIdeal
  letI : Algebra R_m R_p :=
    IsLocalization.localizationAlgebraOfSubmonoidLe R_m R_p m.primeCompl p.asIdeal.primeCompl
      (fun _ hx hxp => hx (hpm_le hxp))
  haveI : IsScalarTower R R_m R_p :=
    IsLocalization.localization_isScalarTower_of_submonoid_le ..
  have hM_p : R_p ⊗[R_m] LocalizedModule.AtPrime m M ≃ₗ[R_p] R_p ⊗[R] M := by
    let e1 : R_m ⊗[R] M ≃ₗ[R_m] LocalizedModule.AtPrime m M :=
      (IsLocalizedModule.isBaseChange m.primeCompl R_m (LocalizedModule.mkLinearMap m.primeCompl M)).equiv
    exact (AlgebraTensorModule.congr (LinearEquiv.refl R_p R_p) e1.symm).trans
      (AlgebraTensorModule.cancelBaseChange R R_m R_p R_p M)
  have h_e : R_p ⊗[R_m] LocalizedModule.AtPrime m M ≃ₗ[R_p]
      (R_p ⊗[R_m] (Fin a → R_m)) × (R_p ⊗[R_m] (Fin b → IsLocalRing.maximalIdeal R_m)) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl R_p R_p) e).trans
      (TensorProduct.prodRight R_m R_p R_p _ _)
  obtain ⟨e_max⟩ := baseChange_maximalIdeal_equiv hpm
  have h1 : R_p ⊗[R_m] (Fin a → R_m) ≃ₗ[R_p] (Fin a → R_p) :=
    (TensorProduct.piRight R_m R_p R_p (fun _ : Fin a => R_m)).trans
      (LinearEquiv.piCongrRight fun _ => AlgebraTensorModule.rid R_m R_p R_p)
  have h2 : R_p ⊗[R_m] (Fin b → IsLocalRing.maximalIdeal R_m) ≃ₗ[R_p] (Fin b → R_p) :=
    (TensorProduct.piRight R_m R_p R_p (fun _ : Fin b => IsLocalRing.maximalIdeal R_m)).trans
      (LinearEquiv.piCongrRight fun _ => e_max)
  have htot : R_p ⊗[R] M ≃ₗ[R_p] (Fin a → R_p) × (Fin b → R_p) :=
    hM_p.symm.trans (h_e.trans (LinearEquiv.prodCongr h1 h2))
  rw [Module.mem_freeLocus_iff_tensor p R_p]
  exact Module.Free.of_equiv htot.symm

/-- Over a Noetherian ring, a finitely generated module satisfying `IsLocallyFreePlusMaximal`
is locally free at all but finitely many maximal ideals. -/
private lemma exists_finset_bad_maximals
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsLocallyFreePlusMaximal R M) :
    ∃ S : Finset (Ideal R), ∀ (m : Ideal R) [m.IsMaximal],
      m ∉ S → Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m M) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have hclosed : IsClosed (Module.freeLocus R M)ᶜ := (Module.isOpen_freeLocus (R := R) (M := M)).isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hsub : { p : Ideal R | ∃ hp : p.IsPrime, ⟨p, hp⟩ ∉ Module.freeLocus R M } ⊆ I.minimalPrimes := by
    rintro p ⟨hp, hnotfree⟩
    have hmem : (⟨p, hp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus (I : Set R) := by
      rw [← hI]
      exact hnotfree
    have hIp : I ≤ p := hmem
    refine ⟨⟨hp, hIp⟩, ?_⟩
    rintro q ⟨hq, hIq⟩ hqp
    have hq_notfree : (⟨q, hq⟩ : PrimeSpectrum R) ∉ Module.freeLocus R M := by
      change (⟨q, hq⟩ : PrimeSpectrum R) ∈ (Module.freeLocus R M)ᶜ
      rw [hI]
      exact hIq
    have hq_max : q.IsMaximal := by
      by_contra hnm
      exact hq_notfree (mem_freeLocus_of_not_isMaximal hM ⟨q, hq⟩ hnm)
    exact (hq_max.eq_of_le hp.ne_top hqp).ge
  have hfin : { p : Ideal R | ∃ hp : p.IsPrime, ⟨p, hp⟩ ∉ Module.freeLocus R M }.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).subset hsub
  refine ⟨hfin.toFinset, ?_⟩
  intro m hm hmS
  by_contra hnotfree
  apply hmS
  rw [Set.Finite.mem_toFinset]
  exact ⟨hm.isPrime, hnotfree⟩

/-- Pushout step: eliminate the non-free part of `M` at one maximal ideal `m`, without changing
localizations at any other maximal ideal `n ≠ m`. -/
private lemma pushout_at_maximal
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (m : Ideal R) [m.IsMaximal]
    (a b : ℕ)
    (e : LocalizedModule.AtPrime m M ≃ₗ[Localization.AtPrime m]
      (Fin a → Localization.AtPrime m) ×
      (Fin b → IsLocalRing.maximalIdeal (Localization.AtPrime m))) :
    ∃ (P₁ : Type u) (_ : AddCommGroup P₁) (_ : Module R P₁),
      Module.Finite R P₁ ∧
      ∃ j₁ : M →ₗ[R] P₁, Function.Injective j₁ ∧
        Nonempty ((P₁ ⧸ LinearMap.range j₁) ≃ₗ[R] (Fin b → R ⧸ m)) ∧
        Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m P₁) ∧
        ∀ (n : Ideal R) [n.IsMaximal], n ≠ m →
          Nonempty (LocalizedModule.AtPrime n M ≃ₗ[Localization.AtPrime n]
            LocalizedModule.AtPrime n P₁) := by
  classical
  let R_m := Localization.AtPrime m
  let 𝔪 := IsLocalRing.maximalIdeal R_m
  -- Canonical localization map `(Fin b → m) →ₗ[R] (Fin b → 𝔪)`
  let toMax : (Fin b → m) →ₗ[R] (Fin b → 𝔪) :=
    { toFun := fun z j => ⟨algebraMap R R_m (z j : R),
        (IsLocalization.AtPrime.to_map_mem_maximal_iff R_m m (z j : R)).mpr (z j).2⟩
      map_add' := fun z₁ z₂ => by ext j; simp
      map_smul' := fun r z => by ext j; simp [Algebra.smul_def] }
  have htoMax_units : ∀ s : m.primeCompl,
      IsUnit (algebraMap R (Module.End R (Fin b → 𝔪)) (s : R)) := fun s =>
    (Module.End.isUnit_iff _).mpr <| by
      have hu : IsUnit (algebraMap R R_m s) := IsLocalization.map_units R_m s
      constructor
      · intro x y hxy
        ext j
        have hj := congrArg (fun f => (f j : R_m)) hxy
        change ((s : R) • (x j : R_m)) = ((s : R) • (y j : R_m)) at hj
        rw [Algebra.smul_def, Algebra.smul_def] at hj
        exact hu.mul_left_cancel hj
      · intro y
        refine ⟨fun j => ⟨↑hu.unit⁻¹ * (y j : R_m), Ideal.mul_mem_left 𝔪 _ (y j).2⟩, ?_⟩
        ext j
        change (s : R) • (↑hu.unit⁻¹ * (y j : R_m)) = (y j : R_m)
        rw [Algebra.smul_def, ← mul_assoc,
          show algebraMap R R_m (s : R) * (↑hu.unit⁻¹ : R_m) = 1 from hu.unit.mul_inv,
          one_mul]
  let toMaxLoc : LocalizedModule.AtPrime m (Fin b → m) →ₗ[R_m] (Fin b → 𝔪) :=
    (IsLocalizedModule.lift m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl (Fin b → m))
      toMax htoMax_units).extendScalarsOfIsLocalization m.primeCompl R_m
  let ι : (Fin b → 𝔪) →ₗ[R_m] LocalizedModule.AtPrime m M :=
    e.symm.toLinearMap.comp (LinearMap.inr R_m (Fin a → R_m) (Fin b → 𝔪))
  let targetMap : LocalizedModule.AtPrime m (Fin b → m) →ₗ[R_m] LocalizedModule.AtPrime m M :=
    ι.comp toMaxLoc
  have : Module.Finite R (Fin b → m) := inferInstance
  have : Module.FinitePresentation R (Fin b → m) :=
    Module.finitePresentation_of_finite R (Fin b → m)
  obtain ⟨⟨ψ, s⟩, hψ⟩ :=
    IsLocalizedModule.mk'_surjective m.primeCompl
      (LocalizedModule.map m.primeCompl (M := (Fin b → m)) (N := M)) targetMap
  dsimp only [Function.uncurry_apply_pair] at hψ
  -- `hψ` says `mk' (map m.primeCompl) ψ s = targetMap`, hence `map m.primeCompl ψ = s • targetMap`
  have hψ_eq : LocalizedModule.map m.primeCompl ψ = (s : R) • targetMap := by
    have h1 := IsLocalizedModule.mk'_cancel'
      (LocalizedModule.map m.primeCompl (M := (Fin b → m)) (N := M)) ψ s
    rw [hψ] at h1
    exact h1.symm
  have hψ_apply : ∀ z : Fin b → m,
      LocalizedModule.mk (ψ z) (1 : m.primeCompl) =
        (algebraMap R R_m (s : R)) • ι (toMax z) := by
    intro z
    have h1 := LinearMap.congr_fun hψ_eq (LocalizedModule.mk z (1 : m.primeCompl))
    rw [LocalizedModule.map_mk] at h1
    rw [h1]
    change (s : R) • ι (toMaxLoc (LocalizedModule.mk z (1 : m.primeCompl))) = _
    have h2 : toMaxLoc (LocalizedModule.mk z (1 : m.primeCompl)) = toMax z := by
      change IsLocalizedModule.lift m.primeCompl
        (LocalizedModule.mkLinearMap m.primeCompl (Fin b → m)) toMax htoMax_units
        (LocalizedModule.mkLinearMap m.primeCompl (Fin b → m) z) = toMax z
      exact IsLocalizedModule.lift_apply m.primeCompl
        (LocalizedModule.mkLinearMap m.primeCompl (Fin b → m)) toMax htoMax_units z
    rw [h2]
    exact (algebraMap_smul R_m (s : R) _).symm
  -- Define pushout `P₁ = (M × (Fin b → R)) ⧸ range δ`
  let δ : (Fin b → m) →ₗ[R] M × (Fin b → R) :=
    { toFun := fun z => (ψ z, fun j => -(z j : R))
      map_add' := fun z₁ z₂ => by
        apply Prod.ext
        · simp
        · ext j; simp [add_comm]
      map_smul' := fun r z => by
        apply Prod.ext
        · simp
        · ext j; simp }
  let K : Submodule R (M × (Fin b → R)) := LinearMap.range δ
  let P₁ := (M × (Fin b → R)) ⧸ K
  let j₁ : M →ₗ[R] P₁ := (Submodule.mkQ K).comp (LinearMap.inl R M (Fin b → R))
  have hj₁_inj : Function.Injective j₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change Submodule.Quotient.mk (x, (0 : Fin b → R)) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨z, hz⟩ := hx
    have hz2 : (fun j => -(z j : R)) = 0 := congrArg Prod.snd hz
    have hz0 : z = 0 := by
      ext j
      have hj := congrFun hz2 j
      exact neg_eq_zero.mp hj
    have hx0 : ψ z = x := congrArg Prod.fst hz
    rw [hz0, map_zero] at hx0
    exact hx0.symm
  -- Cokernel `P₁ ⧸ range j₁ ≃ₗ[R] (Fin b → R ⧸ m)`
  let q₀ : M × (Fin b → R) →ₗ[R] (Fin b → R ⧸ m) :=
    { toFun := fun p j => Ideal.Quotient.mk m (p.2 j)
      map_add' := fun p₁ p₂ => by ext j; simp
      map_smul' := fun r p => by ext j; simp [Algebra.smul_def] }
  have hK_le : K ≤ LinearMap.ker q₀ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    ext j
    simp [q₀, δ, Ideal.Quotient.eq_zero_iff_mem, (z j).2]
  let qbar : P₁ →ₗ[R] (Fin b → R ⧸ m) := Submodule.liftQ K q₀ hK_le
  have hqbar_surj : Function.Surjective qbar := by
    intro y
    choose r hr using fun j => Ideal.Quotient.mk_surjective (y j)
    refine ⟨Submodule.Quotient.mk (0, r), ?_⟩
    ext j
    exact hr j
  have hqbar_ker : LinearMap.ker qbar = LinearMap.range j₁ := by
    ext z
    refine Submodule.Quotient.induction_on K z fun ⟨x, y⟩ => ?_
    constructor
    · intro hz
      have hy : ∀ j, y j ∈ m := fun j =>
        Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (LinearMap.mem_ker.mp hz) j)
      let y' : Fin b → m := fun j => ⟨y j, hy j⟩
      refine ⟨x + ψ y', ?_⟩
      change Submodule.Quotient.mk (x + ψ y', (0 : Fin b → R)) = Submodule.Quotient.mk (x, y)
      rw [Submodule.Quotient.eq]
      refine ⟨y', ?_⟩
      ext
      · simp [δ]
      · simp [δ, y']
    · rintro ⟨x', hx'⟩
      rw [LinearMap.mem_ker, ← hx']
      ext j
      change Ideal.Quotient.mk m (0 : R) = 0
      simp
  let eCoker : (P₁ ⧸ LinearMap.range j₁) ≃ₗ[R] (Fin b → R ⧸ m) :=
    (Submodule.quotEquivOfEq (LinearMap.range j₁) (LinearMap.ker qbar) hqbar_ker.symm).trans
      (qbar.quotKerEquivOfSurjective hqbar_surj)
  -- Exact sequence `0 → M →[j₁] P₁ →[qbar] (Fin b → R ⧸ m) → 0` gives isomorphism at `n ≠ m`
  have hex : Function.Exact j₁ qbar := by
    rw [LinearMap.exact_iff]
    exact hqbar_ker
  have hother : ∀ (n : Ideal R) [n.IsMaximal], n ≠ m →
      Nonempty (LocalizedModule.AtPrime n M ≃ₗ[Localization.AtPrime n]
        LocalizedModule.AtPrime n P₁) := by
    intro n hn hnm
    have hnotle : ¬ m ≤ n := fun hle => hnm (Ideal.IsMaximal.eq_of_le inferInstance hn.ne_top hle).symm
    rw [SetLike.not_le_iff_exists] at hnotle
    obtain ⟨u, hum, hun⟩ := hnotle
    have hQzero : Subsingleton (LocalizedModule.AtPrime n (Fin b → R ⧸ m)) := by
      refine ⟨fun z₁ z₂ => ?_⟩
      have h0 : ∀ z : LocalizedModule.AtPrime n (Fin b → R ⧸ m), z = 0 := by
        intro z
        refine LocalizedModule.induction_on (fun w t => ?_) z
        have h1 : LocalizedModule.mk w t =
            IsLocalization.mk' (Localization.AtPrime n) 1 t •
              LocalizedModule.mk w (1 : n.primeCompl) := by
          rw [mk'_smul_mk_atPrime, one_smul, mul_one]
        rw [h1]
        have h2 : LocalizedModule.mkLinearMap n.primeCompl (Fin b → R ⧸ m) w = 0 := by
          rw [IsLocalizedModule.eq_zero_iff n.primeCompl (LocalizedModule.mkLinearMap n.primeCompl _)]
          refine ⟨⟨u, hun⟩, ?_⟩
          ext j
          change (u : R) • w j = 0
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w j)
          rw [← hr]
          change Ideal.Quotient.mk m (u * r) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r m hum)
        change IsLocalization.mk' (Localization.AtPrime n) 1 t •
          LocalizedModule.mkLinearMap n.primeCompl (Fin b → R ⧸ m) w = 0
        rw [h2, smul_zero]
      rw [h0 z₁, h0 z₂]
    let j₁_n := LocalizedModule.map n.primeCompl j₁
    have hinj : Function.Injective j₁_n := LocalizedModule.map_injective n.primeCompl j₁ hj₁_inj
    have hsurj : Function.Surjective j₁_n := by
      intro z
      have hex_n := LocalizedModule.map_exact n.primeCompl j₁ qbar hex
      have hq0 : LocalizedModule.map n.primeCompl qbar z = 0 := Subsingleton.elim _ _
      exact (hex_n z).mp hq0
    exact ⟨LinearEquiv.ofBijective j₁_n ⟨hinj, hsurj⟩⟩
  -- Prove `(P₁)_m` is free of rank `a + b` via explicit isomorphism `Θ` and inverse `Ψ`
  let su : R_mˣ := (IsLocalization.map_units R_m s).unit
  let s_inv : R_m := ↑su⁻¹
  have hs_inv_mul : s_inv * algebraMap R R_m (s : R) = 1 := su.inv_mul
  let Θ₀ : M × (Fin b → R) →ₗ[R] (Fin a → R_m) × (Fin b → R_m) :=
    { toFun := fun p =>
        ((e (LocalizedModule.mk p.1 (1 : m.primeCompl))).1,
         fun j => s_inv * ((e (LocalizedModule.mk p.1 (1 : m.primeCompl))).2 j : R_m) +
           algebraMap R R_m (p.2 j))
      map_add' := fun p₁ p₂ => by
        have hadd : LocalizedModule.mk (p₁.1 + p₂.1) (1 : m.primeCompl) =
            LocalizedModule.mk p₁.1 1 + LocalizedModule.mk p₂.1 1 := mk_add_mk_one m p₁.1 p₂.1
        apply Prod.ext
        · ext j
          simp only [Prod.fst_add, Pi.add_apply, hadd, map_add]
        · ext j
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hadd, map_add, Submodule.coe_add,
            mul_add]
          ring
      map_smul' := fun r p => by
        have hsm : LocalizedModule.mk (r • p.1) (1 : m.primeCompl) =
            algebraMap R R_m r • LocalizedModule.mk p.1 1 := by
          rw [← IsLocalization.mk'_one (M := m.primeCompl) R_m r, mk'_smul_mk_atPrime, one_mul]
        apply Prod.ext
        · ext j
          simp only [Prod.smul_fst, RingHom.id_apply, Pi.smul_apply, hsm, map_smul,
            Algebra.smul_def, smul_eq_mul]
          rfl
        · ext j
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply, hsm, map_smul,
            SetLike.val_smul, smul_eq_mul, map_mul, Algebra.smul_def]
          change s_inv * (algebraMap R R_m r * ((e (LocalizedModule.mk p.1 1)).2 j : R_m)) +
              algebraMap R R_m r * algebraMap R R_m (p.2 j) =
            algebraMap R R_m r * (s_inv * ((e (LocalizedModule.mk p.1 1)).2 j : R_m) +
              algebraMap R R_m (p.2 j))
          ring }
  have hK_le_Θ₀ : K ≤ LinearMap.ker Θ₀ := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    have heψ : e (LocalizedModule.mk (ψ z) (1 : m.primeCompl)) =
        (0, algebraMap R R_m (s : R) • toMax z) := by
      rw [hψ_apply z, map_smul]
      simp [ι]
    apply Prod.ext
    · ext j
      change (e (LocalizedModule.mk (ψ z) 1)).1 j = 0
      rw [heψ]
      rfl
    · ext j
      change s_inv * ((e (LocalizedModule.mk (ψ z) 1)).2 j : R_m) +
        algebraMap R R_m (-(z j : R)) = 0
      rw [heψ]
      simp only [Pi.smul_apply, SetLike.val_smul, smul_eq_mul, map_neg, toMax,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← mul_assoc, hs_inv_mul, one_mul, add_neg_cancel]
  let Θ₁ : P₁ →ₗ[R] (Fin a → R_m) × (Fin b → R_m) := Submodule.liftQ K Θ₀ hK_le_Θ₀
  have hΘ_units : ∀ t : m.primeCompl,
      IsUnit (algebraMap R (Module.End R ((Fin a → R_m) × (Fin b → R_m))) (t : R)) := by
    intro t
    have ht : IsUnit (algebraMap R R_m t) := IsLocalization.map_units R_m t
    rw [Module.End.isUnit_iff]
    constructor
    · intro p₁ p₂ h
      apply Prod.ext
      · ext j
        have hj := congrArg (fun p => p.1 j) h
        simp only [Module.algebraMap_end_apply, Prod.smul_fst, Pi.smul_apply, Algebra.smul_def] at hj
        exact ht.mul_left_cancel hj
      · ext j
        have hj := congrArg (fun p => p.2 j) h
        simp only [Module.algebraMap_end_apply, Prod.smul_snd, Pi.smul_apply, Algebra.smul_def] at hj
        exact ht.mul_left_cancel hj
    · intro p
      refine ⟨(fun j => ↑ht.unit⁻¹ * p.1 j, fun j => ↑ht.unit⁻¹ * p.2 j), ?_⟩
      apply Prod.ext
      · ext j
        dsimp only [Module.algebraMap_end_apply, Prod.smul_fst, Pi.smul_apply]
        rw [Algebra.smul_def, ← mul_assoc,
          show algebraMap R R_m (t : R) * (↑ht.unit⁻¹ : R_m) = 1 from ht.unit.mul_inv, one_mul]
      · ext j
        dsimp only [Module.algebraMap_end_apply, Prod.smul_snd, Pi.smul_apply]
        rw [Algebra.smul_def, ← mul_assoc,
          show algebraMap R R_m (t : R) * (↑ht.unit⁻¹ : R_m) = 1 from ht.unit.mul_inv, one_mul]
  let Θ : LocalizedModule.AtPrime m P₁ →ₗ[R_m] (Fin a → R_m) × (Fin b → R_m) :=
    (IsLocalizedModule.lift m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl P₁)
      Θ₁ hΘ_units).extendScalarsOfIsLocalization m.primeCompl R_m
  have hΘ_mk : ∀ p : M × (Fin b → R),
      Θ (LocalizedModule.mk (Submodule.Quotient.mk p : P₁) (1 : m.primeCompl)) = Θ₀ p := fun p => by
    change IsLocalizedModule.lift m.primeCompl (LocalizedModule.mkLinearMap m.primeCompl P₁)
      Θ₁ hΘ_units (LocalizedModule.mkLinearMap m.primeCompl P₁ (Submodule.Quotient.mk p)) = Θ₀ p
    rw [IsLocalizedModule.lift_apply]
    rfl
  let j₁_m : LocalizedModule.AtPrime m M →ₗ[R_m] LocalizedModule.AtPrime m P₁ :=
    LocalizedModule.map m.primeCompl j₁
  let basisImg : Fin b → LocalizedModule.AtPrime m P₁ :=
    fun j => LocalizedModule.mk (Submodule.Quotient.mk ((0 : M), Pi.single j (1 : R)) : P₁) (1 : m.primeCompl)
  let Ψ : (Fin a → R_m) × (Fin b → R_m) →ₗ[R_m] LocalizedModule.AtPrime m P₁ :=
    { toFun := fun p => j₁_m (e.symm (p.1, 0)) + ∑ j : Fin b, p.2 j • basisImg j
      map_add' := fun p₁ p₂ => by
        have h1 : (p₁.1 + p₂.1, (0 : Fin b → 𝔪)) = (p₁.1, 0) + (p₂.1, 0) := by ext <;> simp
        rw [Prod.fst_add, Prod.snd_add, h1, map_add, map_add]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p => by
        have h1 : (r • p.1, (0 : Fin b → 𝔪)) = r • (p.1, 0) := by ext <;> simp
        rw [Prod.smul_fst, Prod.smul_snd, h1, map_smul, map_smul, RingHom.id_apply, smul_add,
          Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hΘ_j₁ : ∀ x : LocalizedModule.AtPrime m M,
      Θ (j₁_m x) = ((e x).1, fun j => s_inv * ((e x).2 j : R_m)) := by
    intro x
    refine LocalizedModule.induction_on (fun x₀ t => ?_) x
    have hx : LocalizedModule.mk x₀ t =
        IsLocalization.mk' R_m 1 t • LocalizedModule.mk x₀ (1 : m.primeCompl) := by
      rw [mk'_smul_mk_atPrime, one_smul, mul_one]
    rw [hx, map_smul, map_smul, map_smul]
    have h1 : Θ (j₁_m (LocalizedModule.mk x₀ (1 : m.primeCompl))) =
        Θ₀ (x₀, 0) := by
      rw [LocalizedModule.map_mk]
      exact hΘ_mk (x₀, 0)
    rw [h1]
    apply Prod.ext
    · rfl
    · ext j
      simp only [Θ₀, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, map_zero, add_zero,
        Prod.smul_snd, Pi.smul_apply, SetLike.val_smul, smul_eq_mul]
      ring
  have hΘ_basisImg : ∀ j : Fin b, Θ (basisImg j) = (0, Pi.single j (1 : R_m)) := by
    intro j
    rw [hΘ_mk]
    apply Prod.ext
    · ext k; simp [Θ₀]
    · ext k
      simp only [Θ₀, LinearMap.coe_mk, AddHom.coe_mk, LocalizedModule.zero_mk, map_zero,
        Prod.snd_zero, Pi.zero_apply, Submodule.coe_zero, mul_zero, zero_add]
      by_cases hjk : k = j
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
  have hΘΨ : Θ.comp Ψ = LinearMap.id := by
    apply LinearMap.ext
    intro ⟨u, v⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      map_add, map_sum, map_smul, hΘ_j₁, hΘ_basisImg]
    apply Prod.ext
    · ext k; simp [Prod.fst_sum]
    · ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hΨΘ : Ψ.comp Θ = LinearMap.id := by
    apply LinearMap.ext
    intro z
    refine LocalizedModule.induction_on (fun p₁ t => ?_) z
    have hz : LocalizedModule.mk p₁ t =
        IsLocalization.mk' R_m 1 t • LocalizedModule.mk p₁ (1 : m.primeCompl) := by
      rw [mk'_smul_mk_atPrime, one_smul, mul_one]
    rw [hz, map_smul, map_smul]
    congr 1
    refine Submodule.Quotient.induction_on K p₁ fun ⟨x, y⟩ => ?_
    change Ψ (Θ (LocalizedModule.mk (Submodule.Quotient.mk (x, y) : P₁) (1 : m.primeCompl))) =
      LocalizedModule.mk (Submodule.Quotient.mk (x, y) : P₁) (1 : m.primeCompl)
    rw [hΘ_mk]
    -- Split `(x, y) = (x, 0) + (0, y)`
    have hsplit : LocalizedModule.mk (Submodule.Quotient.mk (x, y) : P₁) (1 : m.primeCompl) =
        j₁_m (LocalizedModule.mk x (1 : m.primeCompl)) +
        ∑ j : Fin b, algebraMap R R_m (y j) • basisImg j := by
      have hy_eq : (x, y) = (x, (0 : Fin b → R)) + ∑ j : Fin b, y j • ((0 : M), Pi.single j (1 : R)) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · ext k; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      have hq : (Submodule.Quotient.mk (x, y) : P₁) =
          j₁ x + ∑ j : Fin b, y j • (Submodule.Quotient.mk ((0 : M), Pi.single j (1 : R)) : P₁) := by
        change Submodule.mkQ K (x, y) = _
        rw [hy_eq, map_add, map_sum]
        simp only [map_smul]
        rfl
      rw [hq]
      have hmk_sum : ∀ (S : Finset (Fin b)) (g : Fin b → P₁),
          LocalizedModule.mk (∑ j ∈ S, g j) (1 : m.primeCompl) =
            ∑ j ∈ S, LocalizedModule.mk (g j) (1 : m.primeCompl) := by
        intro S g
        induction S using Finset.induction with
        | empty => simp
        | insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, mk_add_mk_one]
      rw [mk_add_mk_one, hmk_sum]
      congr 1
      · rw [LocalizedModule.map_mk]
      · apply Finset.sum_congr rfl
        intro j _
        change LocalizedModule.mk (y j • _) 1 = algebraMap R R_m (y j) • LocalizedModule.mk _ 1
        rw [← IsLocalization.mk'_one (M := m.primeCompl) R_m (y j), mk'_smul_mk_atPrime, one_mul]
    rw [hsplit]
    -- Now compare `Ψ (Θ₀ (x, y))` with `j₁_m (mk x 1) + ∑ algebraMap (y j) • basisImg j`
    change j₁_m (e.symm ((e (LocalizedModule.mk x 1)).1, 0)) +
        ∑ j : Fin b, (s_inv * ((e (LocalizedModule.mk x 1)).2 j : R_m) + algebraMap R R_m (y j)) • basisImg j =
      j₁_m (LocalizedModule.mk x 1) + ∑ j : Fin b, algebraMap R R_m (y j) • basisImg j
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← add_assoc]
    congr 1
    -- Need `j₁_m (e.symm (u, 0)) + ∑ (s_inv * w j) • basisImg j = j₁_m (mk x 1)`
    set u := (e (LocalizedModule.mk x (1 : m.primeCompl))).1
    set w := (e (LocalizedModule.mk x (1 : m.primeCompl))).2
    have hdecomp_x : LocalizedModule.mk x (1 : m.primeCompl) = e.symm (u, 0) + ι w := by
      have h1 : e (LocalizedModule.mk x (1 : m.primeCompl)) = (u, 0) + (0, w) := by
        apply Prod.ext <;> simp [u, w]
      calc
        LocalizedModule.mk x (1 : m.primeCompl) = e.symm (e (LocalizedModule.mk x (1 : m.primeCompl))) :=
          (e.symm_apply_apply _).symm
        _ = e.symm ((u, 0) + (0, w)) := by rw [h1]
        _ = e.symm (u, 0) + ι w := by rw [map_add]; rfl
    rw [hdecomp_x, map_add]
    congr 1
    -- Need `∑ j, (s_inv * (w j : R_m)) • basisImg j = j₁_m (ι w)`
    -- Multiply both sides by the unit `algebraMap R R_m s`!
    suffices hmul : algebraMap R R_m (s : R) • ∑ j : Fin b, (s_inv * (w j : R_m)) • basisImg j =
        algebraMap R R_m (s : R) • j₁_m (ι w) by
      have hinv := congrArg (s_inv • ·) hmul
      simpa only [smul_smul, hs_inv_mul, one_smul] using hinv
    rw [Finset.smul_sum]
    have hlhs : ∑ j : Fin b, algebraMap R R_m (s : R) • (s_inv * (w j : R_m)) • basisImg j =
        ∑ j : Fin b, (w j : R_m) • basisImg j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul, ← mul_assoc, mul_comm (algebraMap R R_m s) s_inv, hs_inv_mul, one_mul]
    rw [hlhs]
    -- Write each `w j ∈ 𝔪` as `mk' R_m (r j) (t j)` with `r j ∈ m`, `t j ∈ m.primeCompl`
    have hsingle : ∀ j : Fin b, ∀ z : 𝔪,
        (z : R_m) • basisImg j = algebraMap R R_m (s : R) • j₁_m (ι (Pi.single j z)) := by
      intro j z
      obtain ⟨r, t, hrt⟩ := IsLocalization.exists_mk'_eq m.primeCompl (z : R_m)
      have hr : r ∈ m := (IsLocalization.AtPrime.mk'_mem_maximal_iff R_m m r t).mp (hrt ▸ z.2)
      let t_inv : R_m := ↑(IsLocalization.map_units R_m t).unit⁻¹
      have hz_eq : z = t_inv • ⟨algebraMap R R_m r,
          (IsLocalization.AtPrime.to_map_mem_maximal_iff R_m m r).mpr hr⟩ := by
        apply Subtype.ext
        change (z : R_m) = t_inv * algebraMap R R_m r
        rw [← hrt, IsLocalization.mk'_eq_mul_mk'_one, mul_comm]
        congr 1
        have htu : IsUnit (algebraMap R R_m (t : R)) := IsLocalization.map_units R_m t
        apply htu.mul_left_cancel
        rw [IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one, IsLocalization.mk'_self,
          show (algebraMap R R_m (t : R)) * t_inv = 1 from htu.unit.mul_inv]
      let z₀ : Fin b → m := Pi.single j ⟨r, hr⟩
      have htoMax : toMax z₀ = Pi.single j ⟨algebraMap R R_m r,
          (IsLocalization.AtPrime.to_map_mem_maximal_iff R_m m r).mpr hr⟩ := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [toMax, z₀]
        · simp [toMax, z₀, Pi.single_eq_of_ne hkj]
      have hbase : algebraMap R R_m r • basisImg j =
          algebraMap R R_m (s : R) • j₁_m (ι (toMax z₀)) := by
        rw [← map_smul, ← hψ_apply z₀, LocalizedModule.map_mk]
        change algebraMap R R_m r • LocalizedModule.mk _ (1 : m.primeCompl) =
          LocalizedModule.mk (j₁ (ψ z₀)) (1 : m.primeCompl)
        rw [← IsLocalization.mk'_one (M := m.primeCompl) R_m r, mk'_smul_mk_atPrime, one_mul]
        congr 1
        rw [← Submodule.Quotient.mk_smul]
        change Submodule.Quotient.mk (r • ((0 : M), Pi.single j (1 : R))) =
          Submodule.Quotient.mk (ψ z₀, (0 : Fin b → R))
        rw [Submodule.Quotient.eq]
        refine ⟨-z₀, ?_⟩
        apply Prod.ext
        · simp [δ]
        · ext k
          simp [δ, z₀, Pi.single_apply]
          split_ifs with hkj <;> simp
      have hpi : Pi.single j z = t_inv • toMax z₀ := by
        rw [htoMax]
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [hz_eq]
        · simp [Pi.single_eq_of_ne hkj]
      rw [hpi, map_smul, map_smul, smul_comm (algebraMap R R_m s) t_inv, ← hbase]
      have hz_val : (z : R_m) = t_inv * algebraMap R R_m r := congrArg Subtype.val hz_eq
      rw [hz_val, mul_smul]
    have hw_sum : w = ∑ j : Fin b, Pi.single j (w j) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw_sum, map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact hsingle j (w j)
  let eP₁ : LocalizedModule.AtPrime m P₁ ≃ₗ[R_m] (Fin a → R_m) × (Fin b → R_m) :=
    LinearEquiv.ofLinear Θ Ψ hΘΨ hΨΘ
  have hP₁_free : Module.Free R_m (LocalizedModule.AtPrime m P₁) :=
    Module.Free.of_equiv eP₁.symm
  exact ⟨P₁, inferInstance, inferInstance, inferInstance, j₁, hj₁_inj, ⟨eCoker⟩, hP₁_free, hother⟩

/-- Splitting of an exact sequence `0 → Q₁ → E → Q₂ → 0` when `x • Q₁ = 0`, `y • Q₂ = 0`,
and `x + y = 1`. -/
private lemma exact_splits_of_coprime_annihilator
    {R : Type u} [CommRing R]
    {Q₁ E Q₂ : Type u} [AddCommGroup Q₁] [Module R Q₁]
    [AddCommGroup E] [Module R E] [AddCommGroup Q₂] [Module R Q₂]
    (α : Q₁ →ₗ[R] E) (β : E →ₗ[R] Q₂)
    (hα : Function.Injective α) (hβ : Function.Surjective β) (hex : Function.Exact α β)
    (x y : R) (hxy : x + y = 1)
    (hx : ∀ q₁ : Q₁, x • q₁ = 0) (hy : ∀ q₂ : Q₂, y • q₂ = 0) :
    Nonempty (E ≃ₗ[R] Q₁ × Q₂) := by
  have hex' : LinearMap.ker β = LinearMap.range α := LinearMap.exact_iff.mp hex
  have hy_mem : ∀ e : E, y • e ∈ LinearMap.range α := by
    intro e
    rw [← hex', LinearMap.mem_ker, map_smul, hy]
  have hx_range : ∀ e ∈ LinearMap.range α, x • e = 0 := by
    rintro _ ⟨q₁, rfl⟩
    rw [← map_smul, hx, map_zero]
  let σ : Q₂ →ₗ[R] E :=
    { toFun := fun q₂ => x • Classical.choose (hβ q₂)
      map_add' := fun a b => by
        rw [← smul_add, ← sub_eq_zero, ← smul_sub]
        apply hx_range
        rw [← hex', LinearMap.mem_ker]
        simp [Classical.choose_spec (hβ _)]
      map_smul' := fun r a => by
        simp only [RingHom.id_apply]
        rw [smul_comm r x, ← sub_eq_zero, ← smul_sub]
        apply hx_range
        rw [← hex', LinearMap.mem_ker]
        simp [Classical.choose_spec (hβ _)] }
  have hβσ : ∀ q₂ : Q₂, β (σ q₂) = q₂ := by
    intro q₂
    change β (x • Classical.choose (hβ q₂)) = q₂
    rw [map_smul, Classical.choose_spec (hβ q₂)]
    have h1 : x • q₂ + y • q₂ = q₂ := by rw [← add_smul, hxy, one_smul]
    rw [hy q₂, add_zero] at h1
    exact h1
  let ρ : E →ₗ[R] Q₁ :=
    { toFun := fun e => Classical.choose (hy_mem e)
      map_add' := fun e₁ e₂ => by
        apply hα
        rw [map_add, Classical.choose_spec (hy_mem _), Classical.choose_spec (hy_mem _),
          Classical.choose_spec (hy_mem _), smul_add]
      map_smul' := fun r e => by
        apply hα
        simp only [RingHom.id_apply]
        rw [map_smul, Classical.choose_spec (hy_mem _), Classical.choose_spec (hy_mem _),
          smul_comm] }
  have hαρ : ∀ e : E, α (ρ e) = y • e := fun e => Classical.choose_spec (hy_mem e)
  refine ⟨{
    toFun := fun e => (ρ e, β e)
    invFun := fun p => α p.1 + σ p.2
    left_inv := fun e => by
      dsimp only
      have h1 : α (ρ e) = y • e := hαρ e
      have h2 : σ (β e) = x • e := by
        change x • Classical.choose (hβ (β e)) = x • e
        rw [← sub_eq_zero, ← smul_sub]
        apply hx_range
        rw [← hex', LinearMap.mem_ker]
        simp [Classical.choose_spec (hβ _)]
      rw [h1, h2, ← add_smul, add_comm y x, hxy, one_smul]
    right_inv := fun ⟨q₁, q₂⟩ => by
      apply Prod.ext
      · dsimp only
        apply hα
        rw [hαρ, smul_add]
        have h1 : y • α q₁ = α q₁ := by
          have hxy1 : x • α q₁ + y • α q₁ = α q₁ := by rw [← add_smul, hxy, one_smul]
          rw [hx_range _ ⟨q₁, rfl⟩, zero_add] at hxy1
          exact hxy1
        have h2 : y • σ q₂ = 0 := by
          change y • (x • Classical.choose (hβ q₂)) = 0
          rw [smul_comm]
          exact hx_range _ (hy_mem _)
        rw [h1, h2, add_zero]
      · dsimp only
        have hβα : β (α q₁) = 0 := LinearMap.mem_ker.mp (hex'.symm ▸ ⟨q₁, rfl⟩)
        rw [map_add, hβα, zero_add, hβσ]
    map_add' := fun e₁ e₂ => by ext <;> simp
    map_smul' := fun r e => by ext <;> simp }⟩

/-- Induction on the number of maximal ideals where `M` is not locally free. -/
private lemma embeds_induction
    {R : Type u} [CommRing R] [IsNoetherianRing R] :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      IsLocallyFreePlusMaximal R M →
      ∀ S : Finset (Ideal R), S.card ≤ k →
        (∀ (m : Ideal R) [m.IsMaximal], m ∉ S →
          Module.Free (Localization.AtPrime m) (LocalizedModule.AtPrime m M)) →
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
        Module.Finite R P ∧ Module.Projective R P ∧
        ∃ (f : M →ₗ[R] P) (I : Ideal R),
          Function.Injective f ∧
          IsSemisimpleModule R (P ⧸ LinearMap.range f) ∧
          (∀ (n : Ideal R), n.IsMaximal → I ≤ n → n ∈ S) ∧
          (∀ r ∈ I, ∀ q : P ⧸ LinearMap.range f, r • q = 0) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ _ S hcard hfree
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS
    haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    have hproj : Module.Projective R M :=
      Module.projective_of_localization_maximal fun I hI => by
        haveI := hI
        haveI := hfree I (Finset.notMem_empty I)
        exact Module.Projective.of_free
    haveI : Subsingleton (M ⧸ LinearMap.range (LinearMap.id (R := R) (M := M))) := by
      rw [LinearMap.range_id]
      infer_instance
    refine ⟨M, inferInstance, inferInstance, inferInstance, hproj, LinearMap.id, ⊤,
      Function.injective_id, isSemisimpleModule_of_subsingleton, ?_, ?_⟩
    · intro n hn htop
      exact absurd (top_le_iff.mp htop) hn.ne_top
    · intro r _ q
      exact Subsingleton.elim _ _
  | succ k ih =>
    classical
    intro M _ _ _ hM S hcard hfree
    by_cases hSempty : S = ∅
    · exact ih M hM S (by simp [hSempty]) hfree
    · obtain ⟨m, hmS⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
      let S' := S.erase m
      have hcard' : S'.card ≤ k := by
        change (S.erase m).card ≤ k
        rw [Finset.card_erase_of_mem hmS]
        omega
      by_cases hm : m.IsMaximal
      · haveI := hm
        obtain ⟨a, b, ⟨e⟩⟩ := hM m
        obtain ⟨P₁, hP₁G, hP₁M, hP₁fin, j₁, hj₁_inj, ⟨eCoker₁⟩, hP₁_free_m, hP₁_other⟩ :=
          pushout_at_maximal m a b e
        letI := hP₁G
        letI := hP₁M
        haveI := hP₁fin
        have hP₁_loc : IsLocallyFreePlusMaximal R P₁ := by
          intro n hn
          by_cases hnm : n = m
          · subst hnm
            haveI : Module.Free (Localization.AtPrime n) (LocalizedModule.AtPrime n P₁) := hP₁_free_m
            haveI : Module.Finite (Localization.AtPrime n) (LocalizedModule.AtPrime n P₁) :=
              Module.Finite.of_isLocalizedModule n.primeCompl
                (LocalizedModule.mkLinearMap n.primeCompl P₁)
            let d := Module.finrank (Localization.AtPrime n) (LocalizedModule.AtPrime n P₁)
            let ed : LocalizedModule.AtPrime n P₁ ≃ₗ[Localization.AtPrime n]
                (Fin d → Localization.AtPrime n) :=
              (Module.finBasis (Localization.AtPrime n) (LocalizedModule.AtPrime n P₁)).equivFun
            let ez : (Fin d → Localization.AtPrime n) ≃ₗ[Localization.AtPrime n]
                (Fin d → Localization.AtPrime n) ×
                (Fin 0 → IsLocalRing.maximalIdeal (Localization.AtPrime n)) :=
              { toFun := fun v => (v, Fin.elim0)
                invFun := Prod.fst
                left_inv := fun _ => rfl
                right_inv := fun ⟨v, w⟩ => by
                  ext
                  · rfl
                  · exact Fin.elim0 ‹_›
                map_add' := fun _ _ => by ext <;> [rfl; exact Fin.elim0 ‹_›]
                map_smul' := fun _ _ => by ext <;> [rfl; exact Fin.elim0 ‹_›] }
            exact ⟨d, 0, ⟨ed.trans ez⟩⟩
          · obtain ⟨e_n⟩ := hP₁_other n hnm
            obtain ⟨a', b', ⟨eM_n⟩⟩ := hM n
            exact ⟨a', b', ⟨e_n.symm.trans eM_n⟩⟩
        have hP₁_free : ∀ (n : Ideal R) [n.IsMaximal], n ∉ S' →
            Module.Free (Localization.AtPrime n) (LocalizedModule.AtPrime n P₁) := by
          intro n hn hnS'
          by_cases hnm : n = m
          · subst hnm; exact hP₁_free_m
          · have hnS : n ∉ S := fun h => hnS' (Finset.mem_erase.mpr ⟨hnm, h⟩)
            haveI := hfree n hnS
            obtain ⟨e_n⟩ := hP₁_other n hnm
            exact Module.Free.of_equiv e_n
        obtain ⟨P, hPG, hPM, hPfin, hPproj, f₂, I', hf₂_inj, hQ₂ss, hI'_supp, hI'_ann⟩ :=
          ih P₁ hP₁_loc S' hcard' hP₁_free
        letI := hPG
        letI := hPM
        haveI := hPfin
        haveI := hPproj
        haveI := hQ₂ss
        let f := f₂.comp j₁
        have hf_inj : Function.Injective f := hf₂_inj.comp hj₁_inj
        -- Short exact sequence `0 → P₁ ⧸ range j₁ → P ⧸ range f → P ⧸ range f₂ → 0`
        let α : (P₁ ⧸ LinearMap.range j₁) →ₗ[R] (P ⧸ LinearMap.range f) :=
          Submodule.mapQ (LinearMap.range j₁) (LinearMap.range f) f₂ (by
            rintro _ ⟨x, rfl⟩
            exact ⟨x, rfl⟩)
        let β : (P ⧸ LinearMap.range f) →ₗ[R] (P ⧸ LinearMap.range f₂) :=
          Submodule.factor (by
            rintro _ ⟨x, rfl⟩
            exact ⟨j₁ x, rfl⟩)
        have hα_inj : Function.Injective α := by
          rw [injective_iff_map_eq_zero]
          intro z
          refine Submodule.Quotient.induction_on _ z fun p₁ hp₁ => ?_
          change Submodule.Quotient.mk (f₂ p₁) = 0 at hp₁
          rw [Submodule.Quotient.mk_eq_zero] at hp₁ ⊢
          obtain ⟨x, hx⟩ := hp₁
          exact ⟨x, hf₂_inj hx⟩
        have hβ_surj : Function.Surjective β := Submodule.factor_surjective _
        have hex_Q : Function.Exact α β := by
          intro z
          refine Submodule.Quotient.induction_on _ z fun p => ?_
          constructor
          · intro hp
            change Submodule.Quotient.mk p = 0 at hp
            rw [Submodule.Quotient.mk_eq_zero] at hp
            obtain ⟨p₁, rfl⟩ := hp
            exact ⟨Submodule.Quotient.mk p₁, rfl⟩
          · rintro ⟨w, hw⟩
            refine Submodule.Quotient.induction_on _ w (fun p₁ hp₁ => ?_) hw
            change Submodule.Quotient.mk (f₂ p₁) = Submodule.Quotient.mk p at hp₁
            rw [← hp₁]
            change Submodule.Quotient.mk (f₂ p₁) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨p₁, rfl⟩
        -- Coprimality `m ⊔ I' = ⊤`
        have hnotle : ¬ I' ≤ m := fun hle => by
          have hmS' := hI'_supp m hm hle
          exact (Finset.notMem_erase m S) hmS'
        have hcop : m ⊔ I' = ⊤ := by
          by_contra hne
          exact hnotle (le_sup_right.trans (hm.eq_of_le hne le_sup_left).symm.le)
        have h1mem : (1 : R) ∈ m ⊔ I' := hcop ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1mem
        obtain ⟨x, hxm, y, hyI', hxy⟩ := h1mem
        have hx_ann : ∀ q₁ : P₁ ⧸ LinearMap.range j₁, x • q₁ = 0 := by
          intro q₁
          apply eCoker₁.injective
          rw [map_smul, map_zero]
          ext j
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (eCoker₁ q₁ j)
          change x • eCoker₁ q₁ j = 0
          rw [← hr]
          change Ideal.Quotient.mk m (x * r) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r m hxm)
        have hy_ann : ∀ q₂ : P ⧸ LinearMap.range f₂, y • q₂ = 0 := hI'_ann y hyI'
        obtain ⟨eQ⟩ := exact_splits_of_coprime_annihilator α β hα_inj hβ_surj hex_Q x y hxy hx_ann hy_ann
        have : IsSemisimpleModule R (Fin b → R ⧸ m) := isSemisimpleModule_fin_quotient m b
        have : IsSemisimpleModule R (P₁ ⧸ LinearMap.range j₁) := IsSemisimpleModule.congr eCoker₁
        have : IsSemisimpleModule R ((P₁ ⧸ LinearMap.range j₁) × (P ⧸ LinearMap.range f₂)) :=
          isSemisimpleModule_prod
        have hQss : IsSemisimpleModule R (P ⧸ LinearMap.range f) :=
          IsSemisimpleModule.congr eQ
        refine ⟨P, hPG, hPM, hPfin, hPproj, f, m * I', hf_inj, hQss, ?_, ?_⟩
        · intro n hn hle
          rcases hn.isPrime.mul_le.mp hle with hmn | hI'n
          · rw [← hm.eq_of_le hn.ne_top hmn]
            exact hmS
          · exact Finset.erase_subset m S (hI'_supp n hn hI'n)
        · intro r hr q
          apply eQ.injective
          rw [map_smul, map_zero]
          apply Prod.ext
          · dsimp only [Prod.smul_fst, Prod.fst_zero]
            have hrm : r ∈ m := Ideal.mul_le_left hr
            apply eCoker₁.injective
            rw [map_smul, map_zero]
            ext j
            obtain ⟨r', hr'⟩ := Ideal.Quotient.mk_surjective (eCoker₁ (eQ q).1 j)
            change r • eCoker₁ (eQ q).1 j = 0
            rw [← hr']
            change Ideal.Quotient.mk m (r * r') = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r' m hrm)
          · exact hI'_ann r (Ideal.mul_le_right hr) (eQ q).2
      · -- `m` is not maximal: drop it from `S`
        have hfree' : ∀ (n : Ideal R) [n.IsMaximal], n ∉ S' →
            Module.Free (Localization.AtPrime n) (LocalizedModule.AtPrime n M) := by
          intro n hn hnS'
          apply hfree n
          intro hnS
          apply hnS'
          exact Finset.mem_erase.mpr ⟨fun heq => hm (heq ▸ hn), hnS⟩
        obtain ⟨P, hPG, hPM, hPfin, hPproj, f, I, hf_inj, hQss, hI_supp, hI_ann⟩ :=
          ih M hM S' hcard' hfree'
        exact ⟨P, hPG, hPM, hPfin, hPproj, f, I, hf_inj, hQss,
          fun n hn hle => Finset.erase_subset m S (hI_supp n hn hle), hI_ann⟩

private theorem direction_forward
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsLocallyFreePlusMaximal R M) :
    EmbedsInProjectiveWithSemisimpleCokernel R M := by
  obtain ⟨S, hS⟩ := exists_finset_bad_maximals hM
  obtain ⟨P, hPG, hPM, hPfin, hPproj, f, _, hf_inj, hQss, _, _⟩ :=
    embeds_induction S.card M hM S le_rfl hS
  exact ⟨P, hPG, hPM, hPfin, hPproj, f, hf_inj, hQss⟩

end Direction2

end OMA.P_mo_293277

theorem OMA.solution : type_of% @OMA.S_mo_293277.main := by
  intro R _ _ M _ _ _
  exact ⟨OMA.P_mo_293277.direction_forward, OMA.P_mo_293277.direction_backward⟩
