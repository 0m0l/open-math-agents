import Mathlib

/-!
# Symmetric pair parabolic decompositions, Lie algebra splitting, and modular character triviality

Source: https://arxiv.org/abs/2503.11988 (Section 2, twisted conjugation observations,
Lemma `lem stable decomp`, Lie algebra core of Lemma `lm adm open vs split`, and
Lemma `lm ex mod`(2) in `intertwiningrev2.tex`).

Statement: Let `F` be a field, `G` a group equipped with an involution `θ : G →* G`
(`θ (θ g) = g`), `H = G^θ = {g ∈ G | θ g = g}`, and `X = G^{θ,-} = {x ∈ G | θ x = x⁻¹}`.
Define twisted conjugation `g · x = g x θ(g)⁻¹` and twisted involution
`θ_x(a) = x θ(a) x⁻¹` (and `θ_g = θ_{g · 1} = Ad(g) ∘ θ ∘ Ad(g)⁻¹`).

1. (Twisted conjugation & involutions) `θ_x` is a group involution for every `x ∈ X`,
   `θ_{g · x} = Ad(g) ∘ θ_x ∘ Ad(g)⁻¹`, `A^{θ_g} = A ∩ g H g⁻¹` (in particular `G^{θ_g} = g H g⁻¹`),
   and `g ↦ g · 1` induces a bijection `G ⧸ H ≃ {x ∈ X | ∃ g, g · 1 = x}`.
2. (Lemma `lem stable decomp`) For any `x ∈ X`, any `θ_x`-stable subgroup `P ≤ G` admitting a
   unique factorization `P = M V` with `M ≤ P` a `θ_x`-stable subgroup and `V ≤ P` a `θ_x`-stable
   subgroup, we have `P^{θ_x} = M^{θ_x} V^{θ_x}`; moreover, if `P ∩ θ_x(P) = M` (`θ_x`-split),
   then `V^{θ_x} = {1}` and `P^{θ_x} = M^{θ_x}`.
3. (Lie algebra core of Lemma `lm adm open vs split`) On any finite-dimensional `F`-vector space
   `𝔤` with an `F`-linear involution `dθ` (`dθ ∘ dθ = id`), if `𝔪, 𝔳, 𝔭 ≤ 𝔤` satisfy
   `IsCompl 𝔪 𝔳`, `𝔭 = 𝔪 ⊔ 𝔳`, `dθ(𝔪) = 𝔪`, and `finrank F 𝔤 = finrank F 𝔪 + 2 * finrank F 𝔳`,
   then `𝔭 ⊔ dθ(𝔭) = ⊤ ↔ 𝔭 ⊓ dθ(𝔭) = 𝔪`, and either implies `iSupIndep ![𝔳, 𝔪, dθ(𝔳)]`.
4. (Lemma `lm ex mod`(2)) For any subgroup `G ≤ GL_n(F)` with `𝔤 ≤ M_n(F)` stable under
   `Ad(g)(X) = g X g⁻¹` and `dθ` an `F`-linear involution of `𝔤` intertwining `Ad` with `θ`
   (`dθ(Ad g X) = Ad(θ g)(dθ X)`), any `x ∈ X ∩ G` with `dθ_x = Ad(x) ∘ dθ` and
   `𝔤 = 𝔳 ⊕ 𝔪 ⊕ dθ_x(𝔳)`, and any `θ_x`-stable subgroup `A ≤ G` stabilizing `𝔳`, acting
   trivially on `𝔪`, and satisfying `det(Ad(a)|_𝔤) = 1`:
   for every nonnegative multiplicative absolute value `abs : F →*₀ ℝ`, the modular character
   `δ_P(a) = abs (det (Ad(a)|_𝔳))` satisfies `δ_P(θ_x a) = (δ_P a)⁻¹` for all `a ∈ A`, and
   `δ_P(a) = 1` for all `a ∈ A^{θ_x}`.
5. (Unimodularity of `Ad` on `GL_n(F)` and standard opposite-parabolic instantiation)
   For every `g ∈ GL_n(F)`, `det(Ad(g) : M_n(F) → M_n(F)) = 1`. Consequently, for the
   involution `θ(g) = (gᵀ)⁻¹` (`dθ(X) = -Xᵀ`) and any `r ≤ n`, the block upper-triangular
   parabolic `P_r` with Levi `M_r` and unipotent radical `V_r` is `θ`-split (`P_r ∩ θ(P_r) = M_r`),
   `𝔭_r ⊔ dθ(𝔭_r) = ⊤`, `𝔭_r ⊓ dθ(𝔭_r) = 𝔪_r`, and for every `a ∈ A_{M_r}` (block scalars
   `diag(λ I_r, μ I_{n-r})`), `δ_{P_r}(θ a) = (δ_{P_r} a)⁻¹`, and `δ_{P_r}(a) = 1` if `θ a = a`.

Conventions mapped to Mathlib:
- `gᵀ` uses `open scoped Matrix`.
- `GL_n(F)` is `Matrix.GeneralLinearGroup (Fin n) F`.
- `IsCompl 𝔪 𝔳` encodes `𝔭 = 𝔪 ⊕ 𝔳` (`𝔪 ⊓ 𝔳 = ⊥` and `𝔪 ⊔ 𝔳 = 𝔭`).
- Not stated: Bruhat-Tits buildings, Cartan involutions over `ℝ`, Haar measure unimodularity
  on `p`-adic groups, and analytic continuation of local intertwining periods.

Credit: @yhay81
-/

open scoped Matrix

namespace OMA.S_arxiv_2503_11988

/-- The fixed-point subgroup `A^θ = {a ∈ A | θ a = a}`. -/
def fixedSub {G : Type} [Group G] (θ : G →* G) (A : Set G) : Set G :=
  {a ∈ A | θ a = a}

/-- The anti-fixed set `X = {x ∈ G | θ x = x⁻¹}`. -/
def antiFixed {G : Type} [Group G] (θ : G →* G) : Set G :=
  {x : G | θ x = x⁻¹}

/-- Twisted conjugation `g · x = g x (θ g)⁻¹`. -/
def twistConj {G : Type} [Group G] (θ : G →* G) (g x : G) : G :=
  g * x * (θ g)⁻¹

/-- Twisted involution `θ_x(a) = x θ(a) x⁻¹` (an automorphism when `x ∈ antiFixed θ`). -/
def twistInv {G : Type} [Group G] (θ : G →* G) (x : G) : G →* G where
  toFun a := x * θ a * x⁻¹
  map_one' := by simp
  map_mul' a b := by rw [map_mul]; group

/-- Adjoint linear action `Ad(g)(X) = g X g⁻¹` on `n × n` matrices over `F`. -/
def matAd {n : ℕ} {F : Type} [Field F] (g : Matrix.GeneralLinearGroup (Fin n) F) :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun X := g.val * X * g⁻¹.val
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- The transpose-inverse involution `θ(g) = (gᵀ)⁻¹` on `GL_n(F)`. -/
def transInvGL (n : ℕ) (F : Type) [Field F] :
    Matrix.GeneralLinearGroup (Fin n) F →* Matrix.GeneralLinearGroup (Fin n) F where
  toFun g :=
    ⟨g⁻¹.valᵀ, g.valᵀ,
      by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one]⟩
  map_one' := by apply Units.ext; simp
  map_mul' a b := by
    apply Units.ext
    change ((a * b)⁻¹.val)ᵀ = a⁻¹.valᵀ * b⁻¹.valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

/-- Its differential `dθ(X) = -Xᵀ` on `M_n(F)`. -/
def negTransposeLM (n : ℕ) (F : Type) [Field F] :
    Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun X := -Xᵀ
  map_add' X Y := by simp [add_comm]
  map_smul' c X := by simp

/-- Block index predicate for the standard `(r, n - r)` upper-triangular parabolic. -/
def isBlockUpper {n : ℕ} (r : ℕ) {F : Type} [Field F] (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, r ≤ i.val → j.val < r → X i j = 0

/-- Block index predicate for the standard `(r, n - r)` Levi factor. -/
def isBlockDiag {n : ℕ} (r : ℕ) {F : Type} [Field F] (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, (i.val < r ↔ r ≤ j.val) → X i j = 0

/-- Block index predicate for the standard `(r, n - r)` unipotent radical Lie algebra. -/
def isBlockStrictUpper {n : ℕ} (r : ℕ) {F : Type} [Field F] (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, ¬(i.val < r ∧ r ≤ j.val) → X i j = 0

/-- Main theorem combining Section 2 twisted conjugation, Lemma `lem stable decomp`,
the Lie algebra equivalence in Lemma `lm adm open vs split`, Lemma `lm ex mod`(2),
and the explicit `GL_n(F)` standard parabolic instantiation. -/
theorem main :
    (∀ (G : Type) [Group G] (θ : G →* G) (hθ : ∀ g : G, θ (θ g) = g),
      let H : Subgroup G :=
        { carrier := fixedSub θ Set.univ
          mul_mem' := fun {a b} ha hb => ⟨trivial, by rw [map_mul, ha.2, hb.2]⟩
          one_mem' := ⟨trivial, map_one θ⟩
          inv_mem' := fun {a} ha => ⟨trivial, by rw [map_inv, ha.2]⟩ }
      (∀ x ∈ antiFixed θ, ∀ a : G, twistInv θ x (twistInv θ x a) = a) ∧
      (∀ g : G, ∀ x ∈ antiFixed θ, twistConj θ g x ∈ antiFixed θ) ∧
      (∀ g : G, ∀ x ∈ antiFixed θ, ∀ a : G,
        twistInv θ (twistConj θ g x) a = g * twistInv θ x (g⁻¹ * a * g) * g⁻¹) ∧
      (∀ (g : G) (A : Set G),
        fixedSub (twistInv θ (twistConj θ g 1)) A = A ∩ ((fun h => g * h * g⁻¹) '' (H : Set G))) ∧
      (∃ e : (G ⧸ H) ≃ {x : G // ∃ g : G, twistConj θ g 1 = x},
        ∀ g : G, (e (QuotientGroup.mk g)).val = twistConj θ g 1) ∧
      (∀ (x : G) (_ : x ∈ antiFixed θ) (P M V : Subgroup G),
        M ≤ P → V ≤ P →
        (∀ a ∈ P, twistInv θ x a ∈ P) →
        (∀ m ∈ M, twistInv θ x m ∈ M) →
        (∀ v ∈ V, twistInv θ x v ∈ V) →
        (∀ m₁ ∈ M, ∀ v₁ ∈ V, ∀ m₂ ∈ M, ∀ v₂ ∈ V, m₁ * v₁ = m₂ * v₂ → m₁ = m₂ ∧ v₁ = v₂) →
        (∀ p ∈ P, ∃ m ∈ M, ∃ v ∈ V, p = m * v) →
        fixedSub (twistInv θ x) (P : Set G) =
          {p : G | ∃ m ∈ fixedSub (twistInv θ x) (M : Set G),
            ∃ v ∈ fixedSub (twistInv θ x) (V : Set G), p = m * v} ∧
        ((∀ p ∈ P, twistInv θ x p ∈ P → p ∈ M) →
          fixedSub (twistInv θ x) (V : Set G) = {1} ∧
          fixedSub (twistInv θ x) (P : Set G) = fixedSub (twistInv θ x) (M : Set G)))) ∧
    (∀ (F : Type) [Field F] (𝔤 : Type) [AddCommGroup 𝔤] [Module F 𝔤] [FiniteDimensional F 𝔤]
      (dθ : 𝔤 →ₗ[F] 𝔤),
      (∀ v : 𝔤, dθ (dθ v) = v) →
      ∀ (𝔪 𝔳 𝔭 : Submodule F 𝔤),
        𝔪 ⊓ 𝔳 = ⊥ → 𝔪 ⊔ 𝔳 = 𝔭 →
        Submodule.map dθ 𝔪 = 𝔪 →
        Module.finrank F 𝔤 = Module.finrank F 𝔪 + 2 * Module.finrank F 𝔳 →
        ((𝔭 ⊔ Submodule.map dθ 𝔭 = ⊤ ↔ 𝔭 ⊓ Submodule.map dθ 𝔭 = 𝔪) ∧
          (𝔭 ⊔ Submodule.map dθ 𝔭 = ⊤ →
            𝔳 ⊔ 𝔪 ⊔ Submodule.map dθ 𝔳 = ⊤ ∧
            Disjoint 𝔳 𝔪 ∧ Disjoint (𝔳 ⊔ 𝔪) (Submodule.map dθ 𝔳)))) ∧
    (∀ (n : ℕ) (F : Type) [Field F]
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) F))
      (θ : G →* G) (hθ : ∀ g : G, θ (θ g) = g)
      (𝔤 : Submodule F (Matrix (Fin n) (Fin n) F))
      (h𝔤_ad : ∀ g : G, ∀ X ∈ 𝔤, matAd g.val X ∈ 𝔤)
      (dθ : 𝔤 →ₗ[F] 𝔤)
      (hdθ_inv : ∀ v : 𝔤, dθ (dθ v) = v)
      (hdθ_int : ∀ (g : G) (v : 𝔤),
        (dθ ⟨matAd g.val v.val, h𝔤_ad g v.val v.property⟩).val =
          matAd (θ g).val (dθ v).val)
      (x : G), x ∈ antiFixed θ →
      let dθx : 𝔤 →ₗ[F] 𝔤 :=
        { toFun := fun v =>
            ⟨matAd x.val (dθ v).val, h𝔤_ad x _ (dθ v).property⟩
          map_add' := fun u v => by
            apply Subtype.ext
            change matAd x.val (dθ (u + v)).val =
              matAd x.val (dθ u).val + matAd x.val (dθ v).val
            rw [map_add, Submodule.coe_add, map_add]
          map_smul' := fun c u => by
            apply Subtype.ext
            change matAd x.val (dθ (c • u)).val = c • matAd x.val (dθ u).val
            rw [map_smul, Submodule.coe_smul_of_tower, map_smul] }
      ∀ (𝔪 𝔳 : Submodule F 𝔤),
        𝔳 ⊔ 𝔪 ⊔ Submodule.map dθx 𝔳 = ⊤ →
        Disjoint 𝔳 𝔪 → Disjoint (𝔳 ⊔ 𝔪) (Submodule.map dθx 𝔳) →
        ∀ (A : Subgroup G)
          (hAst : ∀ a ∈ A, twistInv θ x a ∈ A)
          (h𝔳st : ∀ a ∈ A, ∀ v ∈ 𝔳, ⟨matAd a.val v.val, h𝔤_ad a v.val v.property⟩ ∈ 𝔳),
          (∀ a ∈ A, ∀ v ∈ 𝔪, matAd a.val v.val = v.val) →
          (∀ a ∈ A,
            LinearMap.det
              ({ toFun := fun v : 𝔤 => ⟨matAd a.val v.val, h𝔤_ad a v.val v.property⟩
                 map_add' := fun u v => Subtype.ext (map_add _ _ _)
                 map_smul' := fun c u => Subtype.ext (map_smul _ _ _) } : 𝔤 →ₗ[F] 𝔤) = 1) →
          ∀ (abs : F →*₀ ℝ) (_ : ∀ t : F, 0 ≤ abs t),
            let δ (a : G) (ha : a ∈ A) : ℝ :=
              abs (LinearMap.det (M := 𝔳)
                ({ toFun := fun v : 𝔳 =>
                     ⟨⟨matAd a.val v.val.val, h𝔤_ad a v.val.val v.val.property⟩,
                       h𝔳st a ha v.val v.property⟩
                   map_add' := fun u v => Subtype.ext (Subtype.ext (map_add _ _ _))
                   map_smul' := fun c u => Subtype.ext (Subtype.ext (map_smul _ _ _)) } : 𝔳 →ₗ[F] 𝔳))
            (∀ (a : G) (ha : a ∈ A), δ (twistInv θ x a) (hAst a ha) = (δ a ha)⁻¹) ∧
            (∀ (a : G) (ha : a ∈ A), twistInv θ x a = a → δ a ha = 1)) ∧
    (∀ (n : ℕ) (F : Type) [Field F],
      (∀ g : Matrix.GeneralLinearGroup (Fin n) F, LinearMap.det (matAd g) = 1) ∧
      (∀ r : ℕ, r ≤ n →
        let θ := transInvGL n F
        let dθ := negTransposeLM n F
        let P : Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
          { carrier := {g | isBlockUpper r g.val}
            one_mem' := fun i j hi hj => Matrix.one_apply_ne (by intro h; subst h; omega)
            mul_mem' := fun {a b} ha hb i j hi hj => by
              change ∑ k : Fin n, a.val i k * b.val k j = 0
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hk : k.val < r
              · rw [ha i k hi hk, zero_mul]
              · rw [hb k j (by omega) hj, mul_zero]
            inv_mem' := fun {a} ha i j hi hj => by
              let S : Submodule F (Fin n → F) :=
                { carrier := {v | ∀ k : Fin n, r ≤ k.val → v k = 0}
                  add_mem' := fun hu hv k hk => by simp [hu k hk, hv k hk]
                  zero_mem' := fun _ _ => rfl
                  smul_mem' := fun c u hu k hk => by simp [hu k hk] }
              have hmaps : ∀ v ∈ S, Matrix.mulVec a.val v ∈ S := fun v hv k hk => by
                change ∑ l : Fin n, a.val k l * v l = 0
                refine Finset.sum_eq_zero fun l _ => ?_
                by_cases hl : l.val < r
                · rw [ha k l hk hl, zero_mul]
                · rw [hv l (by omega), mul_zero]
              let fS : S →ₗ[F] S :=
                { toFun := fun v => ⟨Matrix.mulVec a.val v.val, hmaps v.val v.property⟩
                  map_add' := fun u v => Subtype.ext (Matrix.mulVec_add a.val u.val v.val)
                  map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul a.val c u.val) }
              have hinj : Function.Injective fS := by
                intro u v huv
                apply Subtype.ext
                have hmv : Matrix.mulVec a.val u.val = Matrix.mulVec a.val v.val :=
                  congrArg Subtype.val huv
                have := congrArg (Matrix.mulVec a⁻¹.val) hmv
                simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
              have hsurj : Function.Surjective fS := LinearMap.injective_iff_surjective.mp hinj
              have hej : Pi.single j (1 : F) ∈ S := fun k hk => by
                simp [Pi.single_apply, show k ≠ j by intro h; subst h; omega]
              obtain ⟨w, hw⟩ := hsurj ⟨Pi.single j 1, hej⟩
              have hval : Matrix.mulVec a⁻¹.val (Pi.single j 1) = w.val := by
                have := congrArg (Matrix.mulVec a⁻¹.val) (congrArg Subtype.val hw)
                exact (by simpa [fS, Matrix.mulVec_mulVec, ← Units.val_mul] using this :
                  w.val = Matrix.mulVec a⁻¹.val (Pi.single j 1)).symm
              have hentry : a⁻¹.val i j = w.val i := by
                have := congrFun hval i
                simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
              rw [hentry, w.property i hi] }
        let M : Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
          { carrier := {g | isBlockDiag r g.val}
            one_mem' := fun i j h => Matrix.one_apply_ne (by intro he; subst he; omega)
            mul_mem' := fun {a b} ha hb i j h => by
              change ∑ k : Fin n, a.val i k * b.val k j = 0
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hki : i.val < r ↔ r ≤ k.val
              · rw [ha i k hki, zero_mul]
              · rw [hb k j (by omega), mul_zero]
            inv_mem' := fun {a} ha i j h => by
              have hdiag_inv : ∀ (S_pred : Fin n → Prop) [DecidablePred S_pred],
                  (∀ x y : Fin n, S_pred x → ¬ S_pred y → a.val x y = 0) →
                  S_pred i → ¬ S_pred j → a⁻¹.val i j = 0 := by
                intro S_pred _ hzero hi hj
                let S : Submodule F (Fin n → F) :=
                  { carrier := {v | ∀ k : Fin n, S_pred k → v k = 0}
                    add_mem' := fun hu hv k hk => by simp [hu k hk, hv k hk]
                    zero_mem' := fun _ _ => rfl
                    smul_mem' := fun c u hu k hk => by simp [hu k hk] }
                have hmaps : ∀ v ∈ S, Matrix.mulVec a.val v ∈ S := fun v hv k hk => by
                  change ∑ l : Fin n, a.val k l * v l = 0
                  refine Finset.sum_eq_zero fun l _ => ?_
                  by_cases hl : S_pred l
                  · rw [hv l hl, mul_zero]
                  · rw [hzero k l hk hl, zero_mul]
                let fS : S →ₗ[F] S :=
                  { toFun := fun v => ⟨Matrix.mulVec a.val v.val, hmaps v.val v.property⟩
                    map_add' := fun u v => Subtype.ext (Matrix.mulVec_add a.val u.val v.val)
                    map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul a.val c u.val) }
                have hinj : Function.Injective fS := by
                  intro u v huv
                  apply Subtype.ext
                  have hmv := congrArg (Matrix.mulVec a⁻¹.val) (congrArg Subtype.val huv)
                  simpa [fS, Matrix.mulVec_mulVec, ← Units.val_mul] using hmv
                obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hinj
                  ⟨Pi.single j 1, fun k hk => by simp [Pi.single_apply, show k ≠ j by intro he; subst he; exact hj hk]⟩
                have hval : Matrix.mulVec a⁻¹.val (Pi.single j 1) = w.val := by
                  have := congrArg (Matrix.mulVec a⁻¹.val) (congrArg Subtype.val hw)
                  exact (by simpa [fS, Matrix.mulVec_mulVec, ← Units.val_mul] using this :
                    w.val = Matrix.mulVec a⁻¹.val (Pi.single j 1)).symm
                have hentry : a⁻¹.val i j = w.val i := by
                  have := congrFun hval i
                  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
                rw [hentry, w.property i hi]
              by_cases hi : i.val < r
              · exact hdiag_inv (fun x => x.val < r) (fun x y hx hy => ha x y (by omega)) hi (by omega)
              · exact hdiag_inv (fun x => r ≤ x.val) (fun x y hx hy => ha x y (by omega)) (by omega) (by omega) }
        let 𝔭 : Submodule F (Matrix (Fin n) (Fin n) F) :=
          { carrier := {X | isBlockUpper r X}
            add_mem' := fun hX hY i j hi hj => by simp [hX i j hi hj, hY i j hi hj]
            zero_mem' := fun _ _ _ _ => rfl
            smul_mem' := fun c X hX i j hi hj => by simp [hX i j hi hj] }
        let 𝔪 : Submodule F (Matrix (Fin n) (Fin n) F) :=
          { carrier := {X | isBlockDiag r X}
            add_mem' := fun hX hY i j h => by simp [hX i j h, hY i j h]
            zero_mem' := fun _ _ _ => rfl
            smul_mem' := fun c X hX i j h => by simp [hX i j h] }
        let 𝔳 : Submodule F (Matrix (Fin n) (Fin n) F) :=
          { carrier := {X | isBlockStrictUpper r X}
            add_mem' := fun hX hY i j h => by simp [hX i j h, hY i j h]
            zero_mem' := fun _ _ _ => rfl
            smul_mem' := fun c X hX i j h => by simp [hX i j h] }
        (∀ g ∈ P, θ g ∈ P → g ∈ M) ∧
        (𝔭 ⊔ Submodule.map dθ 𝔭 = ⊤ ∧ 𝔭 ⊓ Submodule.map dθ 𝔭 = 𝔪) ∧
        (∀ (lam mu : Fˣ) (abs : F →*₀ ℝ) (_ : ∀ t : F, 0 ≤ abs t),
          let a : Matrix.GeneralLinearGroup (Fin n) F :=
            ⟨Matrix.diagonal (fun i => if i.val < r then (lam : F) else (mu : F)),
             Matrix.diagonal (fun i => if i.val < r then ((lam⁻¹ : Fˣ) : F) else ((mu⁻¹ : Fˣ) : F)),
             by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> simp,
             by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> simp⟩
          let δ (g : Matrix.GeneralLinearGroup (Fin n) F)
              (hg : ∀ X ∈ 𝔳, matAd g X ∈ 𝔳) : ℝ :=
            abs (LinearMap.det
              ({ toFun := fun X : 𝔳 => ⟨matAd g X.val, hg X.val X.property⟩
                 map_add' := fun X Y => Subtype.ext (map_add _ _ _)
                 map_smul' := fun c X => Subtype.ext (map_smul _ _ _) } : 𝔳 →ₗ[F] 𝔳))
          ∀ (ha : ∀ X ∈ 𝔳, matAd a X ∈ 𝔳) (hθa : ∀ X ∈ 𝔳, matAd (θ a) X ∈ 𝔳),
            δ (θ a) hθa = (δ a ha)⁻¹ ∧
            (θ a = a → δ a ha = 1)))) := by
  sorry

end OMA.S_arxiv_2503_11988
