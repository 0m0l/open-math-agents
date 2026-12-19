import OMAStatements.S_mo_302509

/-!
# Proof of OMA.S_mo_302509.main

Proves all three extension properties for modules of finiteness type `FP_n` over an arbitrary
unital associative ring `R`:
1. `IsFP R n M` and `IsFP R (m + 1) M''` implies `IsFP R (min n m) M'`.
2. `IsFP R n M'` and `IsFP R m M''` implies `IsFP R (min n m) M`.
3. `IsFP R n M'` and `IsFP R m M` implies `IsFP R (min (n + 1) m) M''`.

The proof establishes invariance under isomorphism, downward monotonicity (`m ≤ n → IsFP R n → IsFP R m`),
`IsFP` for subsingletons and finitely generated projectives, and Schanuel's lemma via the fiber
product `W = { (p₀, p₁) | f₀ p₀ = f₁ p₁ }`. It then runs a simultaneous induction on `k` over:
- `B(k)`: extension closure `IsFP R k M' → IsFP R k M'' → IsFP R k M` (Horseshoe Lemma),
- `D(k)`: quotient closure `IsFP R k M' → IsFP R (k + 1) M → IsFP R (k + 1) M''` (kernel SES),
- `A(k)`: presentation independence `IsFP R (k + 1) M → IsFP R k (ker f)` for any FG projective `f ↠ M`,
- `C(k)`: kernel closure `IsFP R k M → IsFP R (k + 1) M'' → IsFP R k M'`.
-/

namespace OMA.P_mo_302509

open OMA.S_mo_302509

private lemma isFP_iso_of_equiv {R : Type} [Ring R] :
    ∀ (n : ℕ) {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [Module R M₁] [Module R M₂]
      (φ : M₁ → M₂), Function.Bijective φ →
      (∀ x y, φ (x + y) = φ x + φ y) → (∀ (c : R) x, φ (c • x) = c • φ x) →
      IsFP R n M₁ → IsFP R n M₂
  | 0, M₁, M₂, _, _, _, _, φ, hbij, hadd, hsmul, ⟨P, _, _, hfin, hproj, f, hf⟩ => by
    let φL : M₁ →ₗ[R] M₂ := { toFun := φ, map_add' := hadd, map_smul' := hsmul }
    exact ⟨P, inferInstance, inferInstance, hfin, hproj, φL ∘ₗ f, hbij.surjective.comp hf⟩
  | n + 1, M₁, M₂, _, _, _, _, φ, hbij, hadd, hsmul, ⟨P, _, _, hfin, hproj, f, hf, hker⟩ => by
    let φL : M₁ →ₗ[R] M₂ := { toFun := φ, map_add' := hadd, map_smul' := hsmul }
    refine ⟨P, inferInstance, inferInstance, hfin, hproj, φL ∘ₗ f, hbij.surjective.comp hf, ?_⟩
    have hkeq : LinearMap.ker (φL ∘ₗ f) = LinearMap.ker f := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply]
      constructor
      · intro hx
        exact hbij.injective (by change φL (f x) = φL 0; rw [hx, map_zero])
      · intro hx
        change φ (f x) = 0
        rw [hx]
        exact map_zero φL
    let eker : LinearMap.ker f ≃ₗ[R] LinearMap.ker (φL ∘ₗ f) :=
      LinearEquiv.ofEq _ _ hkeq.symm
    exact isFP_iso_of_equiv n eker eker.bijective (fun a b => map_add eker a b)
      (fun c a => map_smul eker c a) hker

private lemma isFP_mono {R : Type} [Ring R] :
    ∀ {m n : ℕ}, m ≤ n → ∀ {M : Type} [AddCommGroup M] [Module R M],
      IsFP R n M → IsFP R m M
  | 0, 0, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, ⟨P, _, _, hfin, hproj, f, hf, _⟩ =>
    ⟨P, inferInstance, inferInstance, hfin, hproj, f, hf⟩
  | _ + 1, _ + 1, hmn, _, _, _, ⟨P, _, _, hfin, hproj, f, hf, hker⟩ =>
    ⟨P, inferInstance, inferInstance, hfin, hproj, f, hf,
      isFP_mono (Nat.le_of_succ_le_succ hmn) hker⟩

private lemma isFP_of_subsingleton {R : Type} [Ring R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Subsingleton M], IsFP R n M
  | 0, M, _, _, _ => by
    refine ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0, ?_⟩
    intro _
    exact ⟨0, Subsingleton.elim _ _⟩
  | n + 1, M, _, _, _ => by
    refine ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance, 0, ?_, ?_⟩
    · intro _
      exact ⟨0, Subsingleton.elim _ _⟩
    · have : Subsingleton (LinearMap.ker (0 : (Fin 0 → R) →ₗ[R] M)) := inferInstance
      exact isFP_of_subsingleton n _

private lemma isFP_of_projective_finite {R : Type} [Ring R]
    (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (n : ℕ) : IsFP R n P := by
  cases n with
  | zero => exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, LinearMap.id, Function.surjective_id⟩
  | succ n =>
    refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, LinearMap.id,
      Function.surjective_id, ?_⟩
    have hker : LinearMap.ker (LinearMap.id : P →ₗ[R] P) = ⊥ := LinearMap.ker_id
    have : Subsingleton (LinearMap.ker (LinearMap.id : P →ₗ[R] P)) := by
      rw [hker]
      infer_instance
    exact isFP_of_subsingleton n _

private lemma isFP_zero_of_surj {R : Type} [Ring R] {M M'' : Type}
    [AddCommGroup M] [AddCommGroup M''] [Module R M] [Module R M'']
    (g : M →ₗ[R] M'') (hg : Function.Surjective g) :
    IsFP R 0 M → IsFP R 0 M'' := by
  rintro ⟨P, _, _, hfin, hproj, π, hπ⟩
  exact ⟨P, inferInstance, inferInstance, hfin, hproj, g ∘ₗ π, hg.comp hπ⟩

private lemma schanuel {R : Type} [Ring R] {M P₀ P₁ : Type}
    [AddCommGroup M] [AddCommGroup P₀] [AddCommGroup P₁]
    [Module R M] [Module R P₀] [Module R P₁]
    [Module.Projective R P₀] [Module.Projective R P₁]
    (f₀ : P₀ →ₗ[R] M) (hf₀ : Function.Surjective f₀)
    (f₁ : P₁ →ₗ[R] M) (hf₁ : Function.Surjective f₁) :
    ∃ (φ : LinearMap.ker f₀ × P₁ → LinearMap.ker f₁ × P₀),
      Function.Bijective φ ∧ (∀ x y, φ (x + y) = φ x + φ y) ∧
      (∀ (c : R) x, φ (c • x) = c • φ x) := by
  rcases Module.projective_lifting_property f₁ f₀ hf₁ with ⟨u, hu⟩
  rcases Module.projective_lifting_property f₀ f₁ hf₀ with ⟨v, hv⟩
  let W : Type := { x : P₀ × P₁ // f₀ x.1 = f₁ x.2 }
  let to₀ : W → LinearMap.ker f₀ × P₁ := fun x =>
    (⟨x.1.1 - v x.1.2, by
      rw [LinearMap.mem_ker, map_sub]
      have hvx := LinearMap.congr_fun hv x.1.2
      simp only [LinearMap.coe_comp, Function.comp_apply] at hvx
      rw [hvx, x.2, sub_self]⟩, x.1.2)
  let inv₀ : LinearMap.ker f₀ × P₁ → W := fun y =>
    ⟨(y.1.1 + v y.2, y.2), by
      rw [map_add]
      have h0 : f₀ y.1.1 = 0 := LinearMap.mem_ker.mp y.1.2
      have hvy := LinearMap.congr_fun hv y.2
      simp only [LinearMap.coe_comp, Function.comp_apply] at hvy
      rw [h0, zero_add, hvy]⟩
  let to₁ : W → LinearMap.ker f₁ × P₀ := fun x =>
    (⟨x.1.2 - u x.1.1, by
      rw [LinearMap.mem_ker, map_sub]
      have hux := LinearMap.congr_fun hu x.1.1
      simp only [LinearMap.coe_comp, Function.comp_apply] at hux
      rw [hux, x.2, sub_self]⟩, x.1.1)
  let inv₁ : LinearMap.ker f₁ × P₀ → W := fun y =>
    ⟨(y.2, y.1.1 + u y.2), by
      rw [map_add]
      have h1 : f₁ y.1.1 = 0 := LinearMap.mem_ker.mp y.1.2
      have huy := LinearMap.congr_fun hu y.2
      simp only [LinearMap.coe_comp, Function.comp_apply] at huy
      rw [h1, zero_add, huy]⟩
  let φ : LinearMap.ker f₀ × P₁ → LinearMap.ker f₁ × P₀ := fun y => to₁ (inv₀ y)
  let ψ : LinearMap.ker f₁ × P₀ → LinearMap.ker f₀ × P₁ := fun y => to₀ (inv₁ y)
  have hleft : Function.LeftInverse ψ φ := fun y => by
    apply Prod.ext
    · apply Subtype.ext
      dsimp [φ, ψ, to₀, inv₀, to₁, inv₁]
      simp [sub_add_cancel]
    · dsimp [φ, ψ, to₀, inv₀, to₁, inv₁]
      simp
  have hright : Function.RightInverse ψ φ := fun y => by
    apply Prod.ext
    · apply Subtype.ext
      dsimp [φ, ψ, to₀, inv₀, to₁, inv₁]
      simp [sub_add_cancel]
    · dsimp [φ, ψ, to₀, inv₀, to₁, inv₁]
      simp
  refine ⟨φ, ⟨hleft.injective, hright.surjective⟩, ?_, ?_⟩
  · intro x y
    apply Prod.ext
    · apply Subtype.ext
      dsimp [φ, to₁, inv₀]
      simp only [map_add, sub_eq_add_neg]
      abel
    · dsimp [φ, to₁, inv₀]
      simp only [map_add]
      abel
  · intro c x
    apply Prod.ext
    · apply Subtype.ext
      dsimp [φ, to₁, inv₀]
      simp only [map_add, map_smul, smul_sub, smul_add]
    · dsimp [φ, to₁, inv₀]
      simp only [map_smul, smul_add]

private lemma horseshoe_setup {R : Type} [Ring R]
    {M' M M'' P' P'' : Type}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M''] [AddCommGroup P'] [AddCommGroup P'']
    [Module R M'] [Module R M] [Module R M''] [Module R P'] [Module R P'']
    [Module.Projective R P'']
    (f : M' →ₗ[R] M) (hf : Function.Injective f)
    (g : M →ₗ[R] M'') (hg : Function.Surjective g) (hex : LinearMap.range f = LinearMap.ker g)
    (π' : P' →ₗ[R] M') (hπ' : Function.Surjective π')
    (π'' : P'' →ₗ[R] M'') (hπ'' : Function.Surjective π'') :
    ∃ (π : P' × P'' →ₗ[R] M) (ι : LinearMap.ker π' →ₗ[R] LinearMap.ker π)
      (ρ : LinearMap.ker π →ₗ[R] LinearMap.ker π''),
      Function.Surjective π ∧ Function.Injective ι ∧ Function.Surjective ρ ∧
      LinearMap.range ι = LinearMap.ker ρ := by
  rcases Module.projective_lifting_property g π'' hg with ⟨σ, hσ⟩
  let π : P' × P'' →ₗ[R] M :=
    { toFun := fun x => f (π' x.1) + σ x.2
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul] }
  have hπ_surj : Function.Surjective π := by
    intro m
    rcases hπ'' (g m) with ⟨p'', hp''⟩
    have hker : m - σ p'' ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub]
      have hgp : g (σ p'') = π'' p'' := LinearMap.congr_fun hσ p''
      rw [hgp, hp'', sub_self]
    rw [← hex] at hker
    rcases hker with ⟨m', hm'⟩
    rcases hπ' m' with ⟨p', hp'⟩
    refine ⟨(p', p''), ?_⟩
    simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hp', hm']
    abel
  let ι : LinearMap.ker π' →ₗ[R] LinearMap.ker π :=
    { toFun := fun x => ⟨(x.1, 0), by
        rw [LinearMap.mem_ker]
        have hx : π' x.1 = 0 := LinearMap.mem_ker.mp x.2
        simp [π, hx]⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    ext
    exact congr_arg (fun z => z.1.1) hxy
  let ρ : LinearMap.ker π →ₗ[R] LinearMap.ker π'' :=
    { toFun := fun x => ⟨x.1.2, by
        rw [LinearMap.mem_ker]
        have hx : f (π' x.1.1) + σ x.1.2 = 0 := LinearMap.mem_ker.mp x.2
        have hgfx : g (f (π' x.1.1)) = 0 := by
          rw [← LinearMap.mem_ker, ← hex]
          exact LinearMap.mem_range_self f _
        have hgp : g (σ x.1.2) = π'' x.1.2 := LinearMap.congr_fun hσ x.1.2
        have := congr_arg g hx
        rw [map_add, map_zero, hgfx, zero_add, hgp] at this
        exact this⟩
      map_add' := fun x y => by ext; rfl
      map_smul' := fun c x => by ext; rfl }
  have hρ_surj : Function.Surjective ρ := by
    rintro ⟨p'', hp''⟩
    have hσker : σ p'' ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker]
      have hgp : g (σ p'') = π'' p'' := LinearMap.congr_fun hσ p''
      rw [hgp]
      exact LinearMap.mem_ker.mp hp''
    rw [← hex] at hσker
    rcases hσker with ⟨m', hm'⟩
    rcases hπ' (-m') with ⟨p', hp'⟩
    refine ⟨⟨(p', p''), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      simp [π, hp', hm']
    · ext; rfl
  have hex_ker : LinearMap.range ι = LinearMap.ker ρ := by
    ext ⟨⟨p', p''⟩, hp⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ι, ρ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, hx⟩
      have h2 := congr_arg (fun z => z.1.2) hx
      ext
      exact h2.symm
    · intro hp''0
      have hp''_eq : p'' = 0 := congr_arg Subtype.val hp''0
      have hfp : f (π' p') = 0 := by
        have hx := LinearMap.mem_ker.mp hp
        simp [π, hp''_eq] at hx
        exact hx
      have hp'_ker : p' ∈ LinearMap.ker π' := by
        rw [LinearMap.mem_ker]
        exact hf (by simpa using hfp)
      refine ⟨⟨p', hp'_ker⟩, ?_⟩
      ext <;> simp [hp''_eq]
  exact ⟨π, ι, ρ, hπ_surj, hι_inj, hρ_surj, hex_ker⟩

private lemma kernel_ses_setup {R : Type} [Ring R]
    {M' M M'' P : Type}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M''] [AddCommGroup P]
    [Module R M'] [Module R M] [Module R M''] [Module R P]
    (f : M' →ₗ[R] M) (hf : Function.Injective f)
    (g : M →ₗ[R] M'') (hg : Function.Surjective g) (hex : LinearMap.range f = LinearMap.ker g)
    (π : P →ₗ[R] M) (hπ : Function.Surjective π) :
    let π'' := g ∘ₗ π
    ∃ (ι : LinearMap.ker π →ₗ[R] LinearMap.ker π'') (ρ : LinearMap.ker π'' →ₗ[R] M'),
      Function.Surjective π'' ∧ Function.Injective ι ∧ Function.Surjective ρ ∧
      LinearMap.range ι = LinearMap.ker ρ := by
  intro π''
  let e : M' ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hπ''_surj : Function.Surjective π'' := hg.comp hπ
  let ι : LinearMap.ker π →ₗ[R] LinearMap.ker π'' :=
    { toFun := fun x => ⟨x.1, by
        rw [LinearMap.mem_ker]
        have hx : π x.1 = 0 := LinearMap.mem_ker.mp x.2
        simp [π'', hx]⟩
      map_add' := fun x y => by ext; rfl
      map_smul' := fun c x => by ext; rfl }
  have hι_inj : Function.Injective ι := fun x y hxy => by
    ext; exact congr_arg (fun z => z.1) hxy
  have hmem : ∀ x : LinearMap.ker π'', π x.1 ∈ LinearMap.range f := fun x => by
    rw [hex, LinearMap.mem_ker]
    exact LinearMap.mem_ker.mp x.2
  let ρ : LinearMap.ker π'' →ₗ[R] M' :=
    { toFun := fun x => e.symm ⟨π x.1, hmem x⟩
      map_add' := fun x y => by
        apply hf
        have h1 : f (e.symm ⟨π (x + y).1, hmem (x + y)⟩) = π (x + y).1 :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨π (x + y).1, hmem (x + y)⟩)
        have h2 : f (e.symm ⟨π x.1, hmem x⟩) = π x.1 :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨π x.1, hmem x⟩)
        have h3 : f (e.symm ⟨π y.1, hmem y⟩) = π y.1 :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨π y.1, hmem y⟩)
        change f (e.symm ⟨π (x + y).1, hmem (x + y)⟩) =
          f (e.symm ⟨π x.1, hmem x⟩ + e.symm ⟨π y.1, hmem y⟩)
        rw [h1, map_add, AddSubmonoid.coe_add, map_add, h2, h3]
      map_smul' := fun c x => by
        apply hf
        have h1 : f (e.symm ⟨π (c • x).1, hmem (c • x)⟩) = π (c • x).1 :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨π (c • x).1, hmem (c • x)⟩)
        have h2 : f (e.symm ⟨π x.1, hmem x⟩) = π x.1 :=
          congr_arg Subtype.val (e.apply_symm_apply ⟨π x.1, hmem x⟩)
        change f (e.symm ⟨π (c • x).1, hmem (c • x)⟩) = f (c • e.symm ⟨π x.1, hmem x⟩)
        rw [h1, SetLike.val_smul, map_smul, map_smul, h2] }
  have hρ_surj : Function.Surjective ρ := by
    intro m'
    rcases hπ (f m') with ⟨p, hp⟩
    have hp'' : p ∈ LinearMap.ker π'' := by
      rw [LinearMap.mem_ker]
      simp only [π'', LinearMap.coe_comp, Function.comp_apply, hp]
      rw [← LinearMap.mem_ker, ← hex]
      exact LinearMap.mem_range_self f m'
    refine ⟨⟨p, hp''⟩, ?_⟩
    apply hf
    have hfe : ∀ z : LinearMap.ker π'', f (ρ z) = π z.1 := fun z =>
      congr_arg Subtype.val (e.apply_symm_apply ⟨π z.1, hmem z⟩)
    rw [hfe ⟨p, hp''⟩, hp]
  have hex_ker : LinearMap.range ι = LinearMap.ker ρ := by
    ext ⟨p, hp''⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, ι]
    have hfe : f (ρ ⟨p, hp''⟩) = π p :=
      congr_arg Subtype.val (e.apply_symm_apply ⟨π p, hmem ⟨p, hp''⟩⟩)
    constructor
    · rintro ⟨x, hx⟩
      have hx' : x.1 = p := congr_arg Subtype.val hx
      apply hf
      rw [hfe, map_zero, ← hx']
      exact LinearMap.mem_ker.mp x.2
    · intro hρ0
      have hp0 : π p = 0 := by
        rw [← hfe, hρ0, map_zero]
      exact ⟨⟨p, LinearMap.mem_ker.mpr hp0⟩, rfl⟩
  exact ⟨ι, ρ, hπ''_surj, hι_inj, hρ_surj, hex_ker⟩

private lemma split_prod_ses (R A B : Type)
    [Ring R] [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] :
    let ι : A →ₗ[R] B × A := LinearMap.inr R B A
    let ρ : B × A →ₗ[R] B := LinearMap.fst R B A
    Function.Injective ι ∧ Function.Surjective ρ ∧ LinearMap.range ι = LinearMap.ker ρ := by
  refine ⟨LinearMap.inr_injective, Prod.fst_surjective, ?_⟩
  ext ⟨b, a⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.inr_apply, LinearMap.fst_apply]
  constructor
  · rintro ⟨a', ha'⟩
    exact (congr_arg Prod.fst ha').symm
  · intro hb0
    exact ⟨a, Prod.ext hb0.symm rfl⟩

private lemma induction_step_bundle (R : Type) [Ring R] :
    ∀ k : ℕ,
      (∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R k M' → IsFP R k M'' → IsFP R k M) ∧
      (∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R k M' → IsFP R (k + 1) M → IsFP R (k + 1) M'') ∧
      (∀ (M P : Type) [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P]
        [Module.Finite R P] [Module.Projective R P]
        (f : P →ₗ[R] M), Function.Surjective f → IsFP R (k + 1) M → IsFP R k (LinearMap.ker f)) ∧
      (∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R k M → IsFP R (k + 1) M'' → IsFP R k M')
  | 0 => by
    have hB0 : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R 0 M' → IsFP R 0 M'' → IsFP R 0 M := by
      intro M' M M'' _ _ _ _ _ _ f g hf hg hex ⟨P', _, _, hfin', hproj', π', hπ'⟩
        ⟨P'', _, _, hfin'', hproj'', π'', hπ''⟩
      rcases horseshoe_setup f hf g hg hex π' hπ' π'' hπ'' with
        ⟨π, _, _, hπ, _, _, _⟩
      exact ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance, π, hπ⟩
    have hD0 : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R 0 M' → IsFP R 1 M → IsFP R 1 M'' := by
      intro M' M M'' _ _ _ _ _ _ f g hf hg hex hM' ⟨P, _, _, hfin, hproj, π, hπ, hker⟩
      rcases kernel_ses_setup f hf g hg hex π hπ with ⟨ι, ρ, hπ''_surj, hι, hρ, hex'⟩
      refine ⟨P, inferInstance, inferInstance, hfin, hproj, g ∘ₗ π, hπ''_surj, ?_⟩
      exact hB0 _ _ _ ι ρ hι hρ hex' hker hM'
    have hA0 : ∀ (M P : Type) [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P]
        [Module.Finite R P] [Module.Projective R P]
        (f : P →ₗ[R] M), Function.Surjective f → IsFP R 1 M → IsFP R 0 (LinearMap.ker f) := by
      intro M P₁ _ _ _ _ _ _ f₁ hf₁ ⟨P₀, _, _, hfin₀, hproj₀, f₀, hf₀, hker₀⟩
      rcases schanuel f₀ hf₀ f₁ hf₁ with ⟨φ, hbij, hadd, hsmul⟩
      have hP₁ : IsFP R 0 P₁ := isFP_of_projective_finite P₁ 0
      have hprod₀ : IsFP R 0 (LinearMap.ker f₀ × P₁) := by
        exact hB0 _ _ _ (LinearMap.inl R (LinearMap.ker f₀) P₁)
          (LinearMap.snd R (LinearMap.ker f₀) P₁)
          LinearMap.inl_injective Prod.snd_surjective (by
            ext ⟨a, b⟩
            simp [LinearMap.mem_range, LinearMap.mem_ker, eq_comm])
          hker₀ hP₁
      have hprod₁ : IsFP R 0 (LinearMap.ker f₁ × P₀) :=
        isFP_iso_of_equiv 0 φ hbij hadd hsmul hprod₀
      exact isFP_zero_of_surj (LinearMap.fst R (LinearMap.ker f₁) P₀) Prod.fst_surjective hprod₁
    have hC0 : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R 0 M → IsFP R 1 M'' → IsFP R 0 M' := by
      intro M' M M'' _ _ _ _ _ _ f g hf hg hex ⟨P, _, _, hfin, hproj, π, hπ⟩ hM''
      rcases kernel_ses_setup f hf g hg hex π hπ with ⟨ι, ρ, hπ''_surj, hι, hρ, hex'⟩
      have hK'' : IsFP R 0 (LinearMap.ker (g ∘ₗ π)) := hA0 M'' P (g ∘ₗ π) hπ''_surj hM''
      exact isFP_zero_of_surj ρ hρ hK''
    exact ⟨hB0, hD0, hA0, hC0⟩
  | k + 1 => by
    have ih := induction_step_bundle R k
    rcases ih with ⟨hBk, hDk, hAk, hCk⟩
    have hBk1 : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R (k + 1) M' → IsFP R (k + 1) M'' → IsFP R (k + 1) M := by
      intro M' M M'' _ _ _ _ _ _ f g hf hg hex
        ⟨P', _, _, hfin', hproj', π', hπ', hker'⟩
        ⟨P'', _, _, hfin'', hproj'', π'', hπ'', hker''⟩
      rcases horseshoe_setup f hf g hg hex π' hπ' π'' hπ'' with
        ⟨π, ι, ρ, hπ, hι, hρ, hex'⟩
      refine ⟨P' × P'', inferInstance, inferInstance, inferInstance, inferInstance, π, hπ, ?_⟩
      exact hBk _ _ _ ι ρ hι hρ hex' hker' hker''
    have hDk1 : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R (k + 1) M' → IsFP R (k + 2) M → IsFP R (k + 2) M'' := by
      intro M' M M'' _ _ _ _ _ _ f g hf hg hex hM' ⟨P, _, _, hfin, hproj, π, hπ, hker⟩
      rcases kernel_ses_setup f hf g hg hex π hπ with ⟨ι, ρ, hπ''_surj, hι, hρ, hex'⟩
      refine ⟨P, inferInstance, inferInstance, hfin, hproj, g ∘ₗ π, hπ''_surj, ?_⟩
      exact hBk1 _ _ _ ι ρ hι hρ hex' hker hM'
    have hAk1 : ∀ (M P : Type) [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P]
        [Module.Finite R P] [Module.Projective R P]
        (f : P →ₗ[R] M), Function.Surjective f → IsFP R (k + 2) M → IsFP R (k + 1) (LinearMap.ker f) := by
      intro M P₁ _ _ _ _ _ _ f₁ hf₁ ⟨P₀, _, _, hfin₀, hproj₀, f₀, hf₀, hker₀⟩
      rcases schanuel f₀ hf₀ f₁ hf₁ with ⟨φ, hbij, hadd, hsmul⟩
      have hP₁ : IsFP R (k + 1) P₁ := isFP_of_projective_finite P₁ (k + 1)
      have hprod₀ : IsFP R (k + 1) (LinearMap.ker f₀ × P₁) := by
        exact hBk1 _ _ _ (LinearMap.inl R (LinearMap.ker f₀) P₁)
          (LinearMap.snd R (LinearMap.ker f₀) P₁)
          LinearMap.inl_injective Prod.snd_surjective (by
            ext ⟨a, b⟩
            simp [LinearMap.mem_range, LinearMap.mem_ker, eq_comm])
          hker₀ hP₁
      have hprod₁ : IsFP R (k + 1) (LinearMap.ker f₁ × P₀) :=
        isFP_iso_of_equiv (k + 1) φ hbij hadd hsmul hprod₀
      have hs := split_prod_ses R P₀ (LinearMap.ker f₁)
      have hP₀ : IsFP R k P₀ := isFP_of_projective_finite P₀ k
      exact hDk _ _ _ (LinearMap.inr R (LinearMap.ker f₁) P₀)
        (LinearMap.fst R (LinearMap.ker f₁) P₀) hs.1 hs.2.1 hs.2.2 hP₀ hprod₁
    have hCk1 : ∀ (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
        [Module R M'] [Module R M] [Module R M'']
        (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
        Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
        IsFP R (k + 1) M → IsFP R (k + 2) M'' → IsFP R (k + 1) M' := by
      intro M' M M'' _ _ _ _ _ _ f g hf hg hex ⟨P, _, _, hfin, hproj, π, hπ, hker⟩ hM''
      rcases kernel_ses_setup f hf g hg hex π hπ with ⟨ι, ρ, hπ''_surj, hι, hρ, hex'⟩
      have hK'' : IsFP R (k + 1) (LinearMap.ker (g ∘ₗ π)) := hAk1 M'' P (g ∘ₗ π) hπ''_surj hM''
      exact hDk _ _ _ ι ρ hι hρ hex' hker hK''
    exact ⟨hBk1, hDk1, hAk1, hCk1⟩

theorem main :
    ∀ (R : Type) [Ring R]
      (M' M M'' : Type) [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M'']
      [Module R M'] [Module R M] [Module R M'']
      (f : M' →ₗ[R] M) (g : M →ₗ[R] M''),
      Function.Injective f →
      Function.Surjective g →
      LinearMap.range f = LinearMap.ker g →
      (∀ n m : ℕ, IsFP R n M → IsFP R (m + 1) M'' → IsFP R (min n m) M') ∧
      (∀ n m : ℕ, IsFP R n M' → IsFP R m M'' → IsFP R (min n m) M) ∧
      (∀ n m : ℕ, IsFP R n M' → IsFP R m M → IsFP R (min (n + 1) m) M'') := by
  intro R _ M' M M'' _ _ _ _ _ _ f g hf hg hex
  refine ⟨?_, ?_, ?_⟩
  · intro n m hM hM''
    let r := min n m
    have hMr : IsFP R r M := isFP_mono (Nat.min_le_left n m) hM
    have hM''r : IsFP R (r + 1) M'' :=
      isFP_mono (Nat.succ_le_succ (Nat.min_le_right n m)) hM''
    exact (induction_step_bundle R r).2.2.2 M' M M'' f g hf hg hex hMr hM''r
  · intro n m hM' hM''
    let r := min n m
    have hM'r : IsFP R r M' := isFP_mono (Nat.min_le_left n m) hM'
    have hM''r : IsFP R r M'' := isFP_mono (Nat.min_le_right n m) hM''
    exact (induction_step_bundle R r).1 M' M M'' f g hf hg hex hM'r hM''r
  · intro n m hM' hM
    cases m with
    | zero =>
      simp only [Nat.min_zero]
      exact isFP_zero_of_surj g hg hM
    | succ m =>
      let r := min n m
      have hr : min (n + 1) (m + 1) = r + 1 := by omega
      rw [hr]
      have hM'r : IsFP R r M' := isFP_mono (Nat.min_le_left n m) hM'
      have hMr : IsFP R (r + 1) M :=
        isFP_mono (Nat.succ_le_succ (Nat.min_le_right n m)) hM
      exact (induction_step_bundle R r).2.1 M' M M'' f g hf hg hex hM'r hMr

end OMA.P_mo_302509

theorem OMA.solution : type_of% @OMA.S_mo_302509.main :=
  OMA.P_mo_302509.main
