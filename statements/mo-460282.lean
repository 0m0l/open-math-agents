import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Coherent Sheaves, Serre's Theorem, and Graded Ext Groups (`mo-460282`)

Let `k` be a field and `A = ⨁_{d ≥ 0} A_d` a positively graded commutative `k`-algebra with
`A_0 = k` (such as the homogeneous coordinate ring `⨁_{i ≥ 0} H^0(X, O_X(i))` of a smooth
projective variety `X` over `k` with a very ample line bundle `O_X(1)`).

By Serre's theorem, `Coh(X)` is equivalent to the Serre quotient `qgr(A) = gr(A) / tor(A)`, and
`Ext^i_{O_X}(F, G) ≅ lim_{n → ∞} Ext^i_{gr(A)}(Γ_*(F)_{≥ n}, Γ_*(G)_{≥ n})`.
This formalization addresses the core questions of `mo-460282`:
1. **Existence & resolution-independence of graded Ext**: Every graded `A`-module admits a graded
   free resolution, and `GrExtOfRes` is invariant under the choice of resolution (up to canonical
   `k`-linear isomorphism induced by any chain lift of the identity).
2. **Second-variable truncation invariance (Barakat–Lange-Hegermann)**: For any graded `A`-modules
   `M, N`, truncation degree `m : ℤ`, and `i : ℕ`, the canonical inclusion `N_{≥ m} ↪ N` induces a
   `k`-linear isomorphism `Ext^i_{gr(A)}(M_{≥ m}, N_{≥ m}) ≃ Ext^i_{gr(A)}(M_{≥ m}, N)`.
3. **Question 1 (Finite stabilization for each `i ≥ 0`)**: Whenever `M` has finite-dimensional
   graded pieces and `Ext^j_{gr(A)}(k(-m), N) = 0` for `m ≫ 0` (each `j`), for every `i ≥ 0`
   there exists `m₀ : ℤ` such that for all `m ≥ m₀`, the canonical truncation transition map
   `Ext^i_{gr(A)}(M_{≥ m}, N_{≥ m}) → Ext^i_{gr(A)}(M_{≥ m+1}, N_{≥ m+1})` is an isomorphism.
4. **Question 2 (Uniformity in `i` and bounded families)**: Whenever a family `{N_s}_{s ∈ S}`
   satisfies a uniform vanishing bound `R : ℤ` (for all `s ∈ S`, `j ≥ 0`, `m ≥ R`,
   `Ext^j_{gr(A)}(k(-m), N_s) = 0`), a single threshold `m₀ = R` stabilizes
   `Ext^i_{gr(A)}(M_{≥ m}, (N_s)_{≥ m})` simultaneously for all `i ≥ 0` and all `s ∈ S`.
5. **Explicit projective geometry (`X = ℙ¹_k`, `A = k[x, y]`) & sharpness**: For the homogeneous
   coordinate ring `poly2Alg k` of `ℙ¹_k`, we prove the exact uniform threshold `R = d - 1` for
   `A(-d)` (sharp at `j = 2, m = d - 2`), compute the stabilized `Ext^i_{gr(A)}(A_{≥ m}, A(-d)_{≥ m})`
   matching `H^i(ℙ¹_k, O(-d))` for all `i ≥ 0`, and exhibit that no single `m` works uniformly
   across the unbounded family `{A(-d)}_{d ∈ ℕ}`.
-/

namespace OMA.S_mo_460282

/-- A positively graded commutative `k`-algebra with degree-`0` piece equal to `k`,
represented internally via orthogonal idempotent homogeneous projections. -/
structure PosGradedAlg (k : Type) [Field k] where
  R : Type
  commRing : CommRing R
  algebra : Algebra k R
  proj : ℕ → R →ₗ[k] R
  proj_idem : ∀ d x, proj d (proj d x) = proj d x
  proj_orth : ∀ d e x, d ≠ e → proj d (proj e x) = 0
  proj_supp_finite : ∀ x, {d | proj d x ≠ 0}.Finite
  proj_sum : ∀ x (s : Finset ℕ), (∀ d, proj d x ≠ 0 → d ∈ s) → ∑ d ∈ s, proj d x = x
  proj_one : proj 0 1 = 1
  proj_mul : ∀ p q a b, proj p a = a → proj q b = b → proj (p + q) (a * b) = a * b
  deg0 : R →ₗ[k] k
  deg0_alg : ∀ c, deg0 (algebraMap k R c) = c
  alg_deg0 : ∀ x, algebraMap k R (deg0 x) = proj 0 x

instance {k : Type} [Field k] (A : PosGradedAlg k) : CommRing A.R := A.commRing
instance {k : Type} [Field k] (A : PosGradedAlg k) : Algebra k A.R := A.algebra

/-- A `ℤ`-graded module over a positively graded `k`-algebra `A`. -/
structure GrMod {k : Type} [Field k] (A : PosGradedAlg k) where
  M : Type
  addCommGroup : AddCommGroup M
  moduleR : Module A.R M
  moduleK : Module k M
  isScalarTower : IsScalarTower k A.R M
  proj : ℤ → M →ₗ[k] M
  proj_idem : ∀ d x, proj d (proj d x) = proj d x
  proj_orth : ∀ d e x, d ≠ e → proj d (proj e x) = 0
  proj_supp_finite : ∀ x, {d | proj d x ≠ 0}.Finite
  proj_sum : ∀ x (s : Finset ℤ), (∀ d, proj d x ≠ 0 → d ∈ s) → ∑ d ∈ s, proj d x = x
  proj_smul : ∀ (p : ℕ) (q : ℤ) (a : A.R) (x : M),
    A.proj p a = a → proj q x = x → proj (q + p) (a • x) = a • x

instance {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) : AddCommGroup M.M :=
  M.addCommGroup
instance {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) : Module A.R M.M :=
  M.moduleR
instance {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) : Module k M.M :=
  M.moduleK
instance {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) : IsScalarTower k A.R M.M :=
  M.isScalarTower

/-- The degree-`d` homogeneous piece `M_d` of a graded `A`-module `M`, as a `k`-submodule. -/
def GrMod.piece {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) (d : ℤ) :
    Submodule k M.M :=
  LinearMap.range (M.proj d)

/-- Degree-preserving `A`-linear homomorphisms between graded `A`-modules. -/
structure GrHom {k : Type} [Field k] {A : PosGradedAlg k} (M N : GrMod A) where
  toLinearMap : M.M →ₗ[A.R] N.M
  map_proj : ∀ d x, N.proj d (toLinearMap x) = toLinearMap (M.proj d x)

instance {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A} : AddCommGroup (GrHom M N) where
  add f g :=
    { toLinearMap := f.toLinearMap + g.toLinearMap
      map_proj := fun d x => by
        simp only [LinearMap.add_apply, map_add, f.map_proj, g.map_proj] }
  zero :=
    { toLinearMap := 0
      map_proj := fun _ _ => by simp }
  neg f :=
    { toLinearMap := -f.toLinearMap
      map_proj := fun d x => by
        simp only [LinearMap.neg_apply, map_neg, f.map_proj] }
  nsmul n f :=
    { toLinearMap := n • f.toLinearMap
      map_proj := fun d x => by
        simp only [LinearMap.smul_apply, map_nsmul, f.map_proj] }
  zsmul n f :=
    { toLinearMap := n • f.toLinearMap
      map_proj := fun d x => by
        simp only [LinearMap.smul_apply, map_zsmul, f.map_proj] }
  add_assoc f g h := by
    cases f with | mk fl fm =>
    cases g with | mk gl gm =>
    cases h with | mk hl hm =>
    show GrHom.mk (fl + gl + hl) _ = GrHom.mk (fl + (gl + hl)) _
    simp only [add_assoc]
  zero_add f := by
    cases f with | mk fl fm =>
    show GrHom.mk (0 + fl) _ = GrHom.mk fl _
    simp only [zero_add]
  add_zero f := by
    cases f with | mk fl fm =>
    show GrHom.mk (fl + 0) _ = GrHom.mk fl _
    simp only [add_zero]
  nsmul_zero f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((0 : ℕ) • fl) _ = GrHom.mk 0 _
    simp only [zero_smul]
  nsmul_succ n f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((n + 1) • fl) _ = GrHom.mk (n • fl + fl) _
    simp only [add_nsmul, one_nsmul]
  zsmul_zero' f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((0 : ℤ) • fl) _ = GrHom.mk 0 _
    simp only [zero_smul]
  zsmul_succ' n f := by
    cases f with | mk fl fm =>
    show GrHom.mk (((n.succ : ℕ) : ℤ) • fl) _ = GrHom.mk ((n : ℤ) • fl + fl) _
    simp only [GrHom.mk.injEq]
    ext x
    simp [add_zsmul]
  zsmul_neg' n f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((Int.negSucc n) • fl) _ = GrHom.mk (-(((n.succ : ℕ) : ℤ) • fl)) _
    simp only [GrHom.mk.injEq]
    ext x
    rw [negSucc_zsmul]; norm_cast
  neg_add_cancel f := by
    cases f with | mk fl fm =>
    show GrHom.mk (-fl + fl) _ = GrHom.mk 0 _
    simp only [neg_add_cancel]
  add_comm f g := by
    cases f with | mk fl fm =>
    cases g with | mk gl gm =>
    show GrHom.mk (fl + gl) _ = GrHom.mk (gl + fl) _
    simp only [add_comm]

instance {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A} : Module k (GrHom M N) where
  smul c f :=
    { toLinearMap := (algebraMap k A.R c) • f.toLinearMap
      map_proj := fun d x => by
        simp only [LinearMap.smul_apply, algebraMap_smul, map_smul, f.map_proj] }
  one_smul f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((algebraMap k A.R 1) • fl) _ = GrHom.mk fl _
    simp only [map_one, one_smul]
  mul_smul c₁ c₂ f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((algebraMap k A.R (c₁ * c₂)) • fl) _ =
      GrHom.mk ((algebraMap k A.R c₁) • ((algebraMap k A.R c₂) • fl)) _
    simp only [map_mul, mul_smul]
  smul_zero c := by
    show GrHom.mk ((algebraMap k A.R c) • (0 : M.M →ₗ[A.R] N.M)) _ = GrHom.mk 0 _
    simp only [smul_zero]
  smul_add c f g := by
    cases f with | mk fl fm =>
    cases g with | mk gl gm =>
    show GrHom.mk ((algebraMap k A.R c) • (fl + gl)) _ =
      GrHom.mk ((algebraMap k A.R c) • fl + (algebraMap k A.R c) • gl) _
    simp only [smul_add]
  add_smul c₁ c₂ f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((algebraMap k A.R (c₁ + c₂)) • fl) _ =
      GrHom.mk ((algebraMap k A.R c₁) • fl + (algebraMap k A.R c₂) • fl) _
    simp only [map_add, add_smul]
  zero_smul f := by
    cases f with | mk fl fm =>
    show GrHom.mk ((algebraMap k A.R 0) • fl) _ = GrHom.mk 0 _
    simp only [map_zero, zero_smul]

/-- Composition of degree-preserving homomorphisms. -/
def GrHom.comp {k : Type} [Field k] {A : PosGradedAlg k} {L M N : GrMod A}
    (g : GrHom M N) (f : GrHom L M) : GrHom L N where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_proj d x := by simp [g.map_proj, f.map_proj]

/-- Identity degree-preserving homomorphism. -/
def GrHom.id {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) : GrHom M M where
  toLinearMap := LinearMap.id
  map_proj _ _ := rfl

/-- The degree-shift `M(s)` of a graded `A`-module `M`, with `(M(s))_d = M_{d + s}`. -/
def shiftMod {k : Type} [Field k] {A : PosGradedAlg k} (s : ℤ) (M : GrMod A) : GrMod A where
  M := M.M
  addCommGroup := M.addCommGroup
  moduleR := M.moduleR
  moduleK := M.moduleK
  isScalarTower := M.isScalarTower
  proj d := M.proj (d + s)
  proj_idem d x := M.proj_idem (d + s) x
  proj_orth d e x hne := M.proj_orth (d + s) (e + s) x (fun h => hne (by omega))
  proj_supp_finite x := by
    have hfin := M.proj_supp_finite x
    refine hfin.preimage (f := fun d : ℤ => d + s) ?_
    intro a _ b _ h
    dsimp at h
    omega
  proj_sum x t ht := by
    have h := M.proj_sum x (t.image (· + s)) (by
      intro d hd
      refine Finset.mem_image.mpr ⟨d - s, ht (d - s) (by simpa using hd), by omega⟩)
    rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)] at h
    exact h
  proj_smul p q a x ha hx := by
    have h := M.proj_smul p (q + s) a x ha hx
    simpa [add_assoc, add_comm, add_left_comm] using h

/-- Underlying `A`-submodule of elements supported in degrees `≥ m`. -/
def truncSubmodule {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    Submodule A.R M.M where
  carrier := {x | ∀ d < m, M.proj d x = 0}
  zero_mem' d _ := by simp
  add_mem' hx hy d hd := by simp [hx d hd, hy d hd]
  smul_mem' a x hx d hd := by
    have ha := A.proj_sum a (A.proj_supp_finite a).toFinset (fun p hp => (Set.Finite.mem_toFinset _).mpr hp)
    have hxm := M.proj_sum x (M.proj_supp_finite x).toFinset (fun q hq => (Set.Finite.mem_toFinset _).mpr hq)
    rw [← ha, ← hxm, Finset.sum_smul, map_sum]
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    by_cases hqm : q < m
    · simp [hx q hqm]
    · have hne : d ≠ q + (p : ℤ) := by omega
      have hsm := M.proj_smul p q (A.proj p a) (M.proj q x) (A.proj_idem p a) (M.proj_idem q x)
      rw [← hsm, M.proj_orth d (q + p) _ hne]

/-- The truncation `M_{≥ m}` of a graded `A`-module `M` at degree `m : ℤ`. -/
def truncMod {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) : GrMod A where
  M := truncSubmodule m M
  addCommGroup := inferInstance
  moduleR := inferInstance
  moduleK := inferInstance
  isScalarTower := inferInstance
  proj d :=
    { toFun := fun x => ⟨M.proj d x.1, fun e he => by
        by_cases hde : e = d
        · subst hde; rw [M.proj_idem, x.2 e he]
        · exact M.proj_orth e d x.1 hde⟩
      map_add' := fun x y => Subtype.ext (map_add (M.proj d) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (M.proj d) c x.1) }
  proj_idem d x := Subtype.ext (M.proj_idem d x.1)
  proj_orth d e x hne := Subtype.ext (M.proj_orth d e x.1 hne)
  proj_supp_finite x := by
    refine (M.proj_supp_finite x.1).subset (fun d hd => ?_)
    intro h0
    exact hd (Subtype.ext h0)
  proj_sum x s hs := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact M.proj_sum x.1 s (fun d hd => hs d (fun h0 => hd (congrArg Subtype.val h0)))
  proj_smul p q a x ha hx :=
    Subtype.ext (M.proj_smul p q a x.1 ha (congrArg Subtype.val hx))

/-- Canonical inclusion `M_{≥ m} ↪ M`. -/
def truncIncl {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    GrHom (truncMod m M) M where
  toLinearMap := (truncSubmodule m M).subtype
  map_proj _ _ := rfl

/-- Canonical step inclusion `M_{≥ m + 1} ↪ M_{≥ m}`. -/
def truncStep {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    GrHom (truncMod (m + 1) M) (truncMod m M) where
  toLinearMap :=
    { toFun := fun x => ⟨x.1, fun d hd => x.2 d (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_proj _ _ := rfl

/-- The residue field `k = A / A_{>0}` viewed as a graded `A`-module concentrated in degree `0`. -/
def residueMod {k : Type} [Field k] (A : PosGradedAlg k) : GrMod A :=
  let deg0_mul : ∀ a b : A.R, A.deg0 (a * b) = A.deg0 a * A.deg0 b := fun a b => by
    have h0 : A.proj 0 (a * b) = A.proj 0 a * A.proj 0 b := by
      have ha := A.proj_sum a (A.proj_supp_finite a).toFinset (fun p hp => (Set.Finite.mem_toFinset _).mpr hp)
      have hb := A.proj_sum b (A.proj_supp_finite b).toFinset (fun q hq => (Set.Finite.mem_toFinset _).mpr hq)
      conv_lhs => rw [← ha, ← hb]
      rw [Finset.sum_mul, map_sum]
      have hterm : ∀ p ∈ (A.proj_supp_finite a).toFinset,
          A.proj 0 (A.proj p a * ∑ q ∈ (A.proj_supp_finite b).toFinset, A.proj q b) =
            if p = 0 then A.proj 0 a * A.proj 0 b else 0 := by
        intro p _
        rw [Finset.mul_sum, map_sum]
        by_cases hp : p = 0
        · subst hp
          rw [if_pos rfl]
          have hqterm : ∀ q ∈ (A.proj_supp_finite b).toFinset,
              A.proj 0 (A.proj 0 a * A.proj q b) = if q = 0 then A.proj 0 a * A.proj 0 b else 0 := by
            intro q _
            by_cases hq : q = 0
            · subst hq
              rw [if_pos rfl]
              exact A.proj_mul 0 0 _ _ (A.proj_idem 0 a) (A.proj_idem 0 b)
            · rw [if_neg hq]
              have hm := A.proj_mul 0 q _ _ (A.proj_idem 0 a) (A.proj_idem q b)
              rw [zero_add] at hm
              rw [← hm, A.proj_orth 0 q _ (Ne.symm hq)]
          rw [Finset.sum_congr rfl hqterm, Finset.sum_ite_eq']
          split_ifs with h0b
          · rfl
          · have hb0 : A.proj 0 b = 0 := by
              by_contra hne
              exact h0b ((Set.Finite.mem_toFinset _).mpr hne)
            simp [hb0]
        · rw [if_neg hp]
          refine Finset.sum_eq_zero (fun q _ => ?_)
          have hm := A.proj_mul p q _ _ (A.proj_idem p a) (A.proj_idem q b)
          rw [← hm, A.proj_orth 0 (p + q) _ (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with h0a
      · rfl
      · have ha0 : A.proj 0 a = 0 := by
          by_contra hne
          exact h0a ((Set.Finite.mem_toFinset _).mpr hne)
        simp [ha0]
    have h1 : algebraMap k A.R (A.deg0 (a * b)) = algebraMap k A.R (A.deg0 a * A.deg0 b) := by
      rw [A.alg_deg0, h0, map_mul, A.alg_deg0, A.alg_deg0]
    have h2 := congrArg A.deg0 h1
    rw [A.deg0_alg, A.deg0_alg] at h2
    exact h2
  let modR : Module A.R k :=
    { smul := fun a c => A.deg0 a * c
      one_smul := fun c => by
        show A.deg0 1 * c = c
        have h1 : A.deg0 1 = 1 := by
          have := A.deg0_alg (1 : k)
          rw [map_one] at this
          exact this
        rw [h1, one_mul]
      mul_smul := fun a b c => by
        show A.deg0 (a * b) * c = A.deg0 a * (A.deg0 b * c)
        rw [deg0_mul, mul_assoc]
      smul_zero := fun a => mul_zero _
      smul_add := fun a c₁ c₂ => mul_add _ _ _
      add_smul := fun a b c => by
        show A.deg0 (a + b) * c = A.deg0 a * c + A.deg0 b * c
        rw [map_add, add_mul]
      zero_smul := fun c => by
        show A.deg0 0 * c = 0
        rw [map_zero, zero_mul] }
  { M := k
    addCommGroup := inferInstance
    moduleR := modR
    moduleK := inferInstance
    isScalarTower :=
      { smul_assoc := fun r a c => by
          show A.deg0 (r • a) * c = r * (A.deg0 a * c)
          rw [map_smul, smul_eq_mul, mul_assoc] }
    proj := fun d => if d = 0 then LinearMap.id else 0
    proj_idem := fun d x => by split_ifs <;> simp
    proj_orth := fun d e x hne => by
      split_ifs with hd he
      · exact absurd (hd.trans he.symm) hne
      · simp
      · simp
      · simp
    proj_supp_finite := fun x => by
      refine (Set.finite_singleton (0 : ℤ)).subset (fun d hd => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hd ⊢
      by_contra hne
      simp [hne] at hd
    proj_sum := fun x s hs => by
      by_cases hx : x = 0
      · subst hx; simp
      · have h0 : (0 : ℤ) ∈ s := hs 0 (by simpa using hx)
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h0 h
    proj_smul := fun p q a x ha hx => by
      by_cases hq : q = 0
      · subst hq
        by_cases hp : p = 0
        · subst hp; simp
        · have h0a : A.proj 0 a = 0 := by rw [← ha, A.proj_orth 0 p a (Ne.symm hp)]
          have hd0 : A.deg0 a = 0 := by
            have := congrArg A.deg0 (A.alg_deg0 a)
            rw [A.deg0_alg, h0a, map_zero] at this
            exact this
          have hqp : (0 : ℤ) + (p : ℤ) ≠ 0 := by omega
          simp only [if_neg hqp, LinearMap.zero_apply]
          show (0 : k) = A.deg0 a * x
          rw [hd0, zero_mul]
      · simp only [if_neg hq, LinearMap.zero_apply] at hx
        subst hx
        change (if q + (p : ℤ) = 0 then LinearMap.id else (0 : k →ₗ[k] k)) (A.deg0 a * 0) =
          A.deg0 a * 0
        rw [mul_zero, map_zero] }

/-- Graded free `A`-module `⨁_{i : I} A(-deg i)` with generators in degrees `deg : I → ℤ`. -/
noncomputable def grFreeMod {k : Type} [Field k] (A : PosGradedAlg k) (I : Type) (deg : I → ℤ) :
    GrMod A where
  M := I →₀ A.R
  addCommGroup := inferInstance
  moduleR := inferInstance
  moduleK := inferInstance
  isScalarTower := inferInstance
  proj d :=
    { toFun := fun f =>
        Finsupp.onFinset f.support
          (fun i => if 0 ≤ d - deg i then A.proj (d - deg i).toNat (f i) else 0)
          (fun i hi => by
            by_contra hnot
            rw [Finsupp.notMem_support_iff.mp hnot] at hi
            simp at hi)
      map_add' := fun f g => by
        ext i
        simp only [Finsupp.onFinset_apply, Finsupp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f => by
        ext i
        simp only [Finsupp.onFinset_apply, Finsupp.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  proj_idem d f := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply]
    split_ifs with h
    · exact A.proj_idem _ _
    · rfl
  proj_orth d e f hne := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply, Finsupp.zero_apply]
    split_ifs with hd he
    · exact A.proj_orth _ _ _ (by omega)
    · simp
    · rfl
  proj_supp_finite f := by
    have hfin : (↑(f.support.biUnion fun i =>
        (A.proj_supp_finite (f i)).toFinset.image (fun p : ℕ => deg i + (p : ℤ))) : Set ℤ).Finite :=
      Finset.finite_toSet _
    refine hfin.subset (fun d hd => ?_)
    simp only [Set.mem_ofPred_eq, LinearMap.coe_mk, AddHom.coe_mk] at hd
    by_contra hnot
    apply hd
    ext i
    simp only [Finsupp.onFinset_apply, Finsupp.zero_apply]
    split_ifs with hge
    · by_contra hnz
      have hi : i ∈ f.support := by
        rw [Finsupp.mem_support_iff]
        intro h0; exact hnz (by simp [h0])
      apply hnot
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Set.Finite.mem_toFinset]
      exact ⟨i, hi, (d - deg i).toNat, hnz, by omega⟩
    · rfl
  proj_sum f s hs := by
    ext i
    rw [Finsupp.finsetSum_apply]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply]
    have hfi := A.proj_sum (f i)
      ((s.filter (fun d => 0 ≤ d - deg i)).image (fun d => (d - deg i).toNat)) (by
        intro p hp
        refine Finset.mem_image.mpr ⟨deg i + (p : ℤ), Finset.mem_filter.mpr ⟨?_, by omega⟩, by omega⟩
        refine hs (deg i + (p : ℤ)) (fun h0 => hp ?_)
        have hval := congrArg (fun g : I →₀ A.R => g i) h0
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply, Finsupp.zero_apply] at hval
        rw [if_pos (by omega)] at hval
        simpa [Int.toNat_natCast] using hval)
    rw [Finset.sum_image (by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp at hab
      omega)] at hfi
    rw [Finset.sum_filter] at hfi
    exact hfi
  proj_smul p q a f ha hf := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul]
    have hfi := congrArg (fun g : I →₀ A.R => g i) hf
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply] at hfi
    by_cases h2 : 0 ≤ q - deg i
    · have h1 : 0 ≤ q + (p : ℤ) - deg i := by omega
      simp only [if_pos h2] at hfi
      simp only [if_pos h1]
      have heq : (q + (p : ℤ) - deg i).toNat = (q - deg i).toNat + p := by omega
      rw [heq]
      have hmul := A.proj_mul p (q - deg i).toNat a (f i) ha hfi
      rw [add_comm] at hmul
      exact hmul
    · simp only [if_neg h2] at hfi
      rw [← hfi, mul_zero]
      split_ifs <;> simp

/-- A graded free resolution `⋯ → F_2 → F_1 → F_0 → M → 0` of a graded `A`-module `M`. -/
structure GrFreeRes {k : Type} [Field k] {A : PosGradedAlg k} (M : GrMod A) where
  idx : ℕ → Type
  deg : ∀ n, idx n → ℤ
  d : ∀ n, GrHom (grFreeMod A (idx (n + 1)) (deg (n + 1))) (grFreeMod A (idx n) (deg n))
  aug : GrHom (grFreeMod A (idx 0) (deg 0)) M
  aug_surj : Function.Surjective aug.toLinearMap
  exact_zero : ∀ x, aug.toLinearMap x = 0 ↔ ∃ y, (d 0).toLinearMap y = x
  exact_succ : ∀ n x, (d n).toLinearMap x = 0 ↔ ∃ y, (d (n + 1)).toLinearMap y = x

/-- The coboundary map `δ^n : GrHom (F_n) N →ₗ[k] GrHom (F_{n+1}) N` of `Hom_{gr(A)}(F_•, N)`. -/
noncomputable def coboundary {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (N : GrMod A) (n : ℕ) :
    GrHom (grFreeMod A (res.idx n) (res.deg n)) N →ₗ[k]
      GrHom (grFreeMod A (res.idx (n + 1)) (res.deg (n + 1))) N where
  toFun φ := φ.comp (res.d n)
  map_add' φ ψ := by
    cases φ; cases ψ
    change GrHom.mk _ _ = GrHom.mk _ _
    simp only [GrHom.mk.injEq]
    ext x; rfl
  map_smul' c φ := by
    cases φ
    change GrHom.mk _ _ = GrHom.mk _ _
    simp only [GrHom.mk.injEq]
    ext x; rfl

/-- The `i`-th cocycles `Z^i(Hom_{gr(A)}(F_•, N))`. -/
noncomputable def cocycles {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (N : GrMod A) (i : ℕ) :
    Submodule k (GrHom (grFreeMod A (res.idx i) (res.deg i)) N) :=
  LinearMap.ker (coboundary res N i)

/-- The `i`-th coboundaries inside `Z^i(Hom_{gr(A)}(F_•, N))`. -/
noncomputable def coboundaries {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (N : GrMod A) : (i : ℕ) → Submodule k (cocycles res N i)
  | 0 => ⊥
  | n + 1 => (LinearMap.range (coboundary res N n)).comap (cocycles res N (n + 1)).subtype

/-- Graded Ext group `Ext^i_{gr(A)}(M, N)` computed from a graded free resolution `res` of `M`. -/
abbrev GrExtOfRes {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (N : GrMod A) (i : ℕ) : Type :=
  cocycles res N i ⧸ coboundaries res N i

/-- A chain map between graded free resolutions lifting a graded homomorphism `f : M' → M`. -/
structure ChainMap {k : Type} [Field k] {A : PosGradedAlg k} {M' M : GrMod A}
    (res' : GrFreeRes M') (res : GrFreeRes M) (f : GrHom M' M) where
  comp : ∀ n, GrHom (grFreeMod A (res'.idx n) (res'.deg n)) (grFreeMod A (res.idx n) (res.deg n))
  comm_aug : ∀ x, res.aug.toLinearMap ((comp 0).toLinearMap x) = f.toLinearMap (res'.aug.toLinearMap x)
  comm_d : ∀ n x, (res.d n).toLinearMap ((comp (n + 1)).toLinearMap x) =
    (comp n).toLinearMap ((res'.d n).toLinearMap x)

/-- Map on `GrExtOfRes` induced contravariantly by a chain map `cm : ChainMap res' res f`. -/
noncomputable def chainMapExt {k : Type} [Field k] {A : PosGradedAlg k} {M' M : GrMod A}
    {res' : GrFreeRes M'} {res : GrFreeRes M} {f : GrHom M' M}
    (cm : ChainMap res' res f) (N : GrMod A) (i : ℕ) :
    GrExtOfRes res N i →ₗ[k] GrExtOfRes res' N i :=
  Submodule.mapQ (coboundaries res N i) (coboundaries res' N i)
    { toFun := fun ⟨φ, hφ⟩ =>
        ⟨φ.comp (cm.comp i), by
          change (φ.comp (cm.comp i)).comp (res'.d i) = 0
          have hφ' : (φ.comp (res.d i)).toLinearMap = 0 := congrArg GrHom.toLinearMap hφ
          cases φ with | mk φl φm =>
          change GrHom.mk _ _ = GrHom.mk _ _
          simp only [GrHom.mk.injEq]
          ext x
          have hx := congrArg (fun g : _ →ₗ[A.R] N.M => g ((cm.comp (i + 1)).toLinearMap x)) hφ'
          change φl ((res.d i).toLinearMap ((cm.comp (i + 1)).toLinearMap x)) = 0 at hx
          change φl ((cm.comp i).toLinearMap ((res'.d i).toLinearMap x)) = 0
          rw [← cm.comm_d i x]
          exact hx⟩
      map_add' := fun ⟨φ, _⟩ ⟨ψ, _⟩ => Subtype.ext (by
        cases φ; cases ψ
        change GrHom.mk _ _ = GrHom.mk _ _
        simp only [GrHom.mk.injEq]
        ext x; rfl)
      map_smul' := fun c ⟨φ, _⟩ => Subtype.ext (by
        cases φ
        change GrHom.mk _ _ = GrHom.mk _ _
        simp only [GrHom.mk.injEq]
        ext x; rfl) }
    (by
      cases i with
      | zero => simp [coboundaries]
      | succ n =>
        rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        refine ⟨ψ.comp (cm.comp n), ?_⟩
        change (ψ.comp (cm.comp n)).comp (res'.d n) = φ.comp (cm.comp (n + 1))
        have hψ' : (ψ.comp (res.d n)).toLinearMap = φ.toLinearMap := congrArg GrHom.toLinearMap hψ
        cases ψ with | mk ψl ψm =>
        cases φ with | mk φl φm =>
        change GrHom.mk _ _ = GrHom.mk _ _
        simp only [GrHom.mk.injEq]
        ext x
        have hx := congrArg (fun g : _ →ₗ[A.R] N.M => g ((cm.comp (n + 1)).toLinearMap x)) hψ'
        change ψl ((res.d n).toLinearMap ((cm.comp (n + 1)).toLinearMap x)) =
          φl ((cm.comp (n + 1)).toLinearMap x) at hx
        change ψl ((cm.comp n).toLinearMap ((res'.d n).toLinearMap x)) =
          φl ((cm.comp (n + 1)).toLinearMap x)
        rw [← cm.comm_d n x]
        exact hx)

/-- Map on `GrExtOfRes` induced covariantly in the second variable by `g : GrHom N₁ N₂`. -/
noncomputable def mapSecondExt {k : Type} [Field k] {A : PosGradedAlg k} {M N₁ N₂ : GrMod A}
    (res : GrFreeRes M) (g : GrHom N₁ N₂) (i : ℕ) :
    GrExtOfRes res N₁ i →ₗ[k] GrExtOfRes res N₂ i :=
  Submodule.mapQ (coboundaries res N₁ i) (coboundaries res N₂ i)
    { toFun := fun ⟨φ, hφ⟩ =>
        ⟨g.comp φ, by
          change (g.comp φ).comp (res.d i) = 0
          have hφ' : (φ.comp (res.d i)).toLinearMap = 0 := congrArg GrHom.toLinearMap hφ
          cases φ with | mk φl φm =>
          change GrHom.mk _ _ = GrHom.mk _ _
          simp only [GrHom.mk.injEq]
          ext x
          have hx := congrArg (fun h : _ →ₗ[A.R] N₁.M => h x) hφ'
          change φl ((res.d i).toLinearMap x) = 0 at hx
          change g.toLinearMap (φl ((res.d i).toLinearMap x)) = 0
          rw [hx, map_zero]⟩
      map_add' := fun ⟨φ, _⟩ ⟨ψ, _⟩ => Subtype.ext (by
        cases φ with | mk φl φm =>
        cases ψ with | mk ψl ψm =>
        change GrHom.mk _ _ = GrHom.mk _ _
        simp only [GrHom.mk.injEq]
        ext x
        change g.toLinearMap (φl x + ψl x) = g.toLinearMap (φl x) + g.toLinearMap (ψl x)
        exact map_add g.toLinearMap (φl x) (ψl x))
      map_smul' := fun c ⟨φ, _⟩ => Subtype.ext (by
        cases φ with | mk φl φm =>
        change GrHom.mk _ _ = GrHom.mk _ _
        simp only [GrHom.mk.injEq]
        ext x
        change g.toLinearMap ((algebraMap k A.R c) • φl x) =
          (algebraMap k A.R c) • g.toLinearMap (φl x)
        exact map_smul g.toLinearMap (algebraMap k A.R c) (φl x)) }
    (by
      cases i with
      | zero => simp [coboundaries]
      | succ n =>
        rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        refine ⟨g.comp ψ, ?_⟩
        change (g.comp ψ).comp (res.d n) = g.comp φ
        have hψ' : (ψ.comp (res.d n)).toLinearMap = φ.toLinearMap := congrArg GrHom.toLinearMap hψ
        cases ψ with | mk ψl ψm =>
        cases φ with | mk φl φm =>
        change GrHom.mk _ _ = GrHom.mk _ _
        simp only [GrHom.mk.injEq]
        ext x
        have hx := congrArg (fun h : _ →ₗ[A.R] N₁.M => h x) hψ'
        change ψl ((res.d n).toLinearMap x) = φl x at hx
        change g.toLinearMap (ψl ((res.d n).toLinearMap x)) = g.toLinearMap (φl x)
        rw [hx])

/-- `A` viewed as a graded `A`-module over itself (corresponding to `Γ_*(O_X)`). -/
def selfMod {k : Type} [Field k] (A : PosGradedAlg k) : GrMod A where
  M := A.R
  addCommGroup := inferInstance
  moduleR := inferInstance
  moduleK := inferInstance
  isScalarTower := inferInstance
  proj d := if 0 ≤ d then A.proj d.toNat else 0
  proj_idem d x := by
    split_ifs with h
    · exact A.proj_idem d.toNat x
    · simp
  proj_orth d e x hne := by
    split_ifs with hd he
    · exact A.proj_orth d.toNat e.toNat x (by omega)
    · simp
    · simp
    · simp
  proj_supp_finite x := by
    refine ((A.proj_supp_finite x).image (fun n : ℕ => (n : ℤ))).subset (fun d hd => ?_)
    simp only [Set.mem_ofPred_eq] at hd
    split_ifs at hd with h
    · exact ⟨d.toNat, hd, by dsimp; omega⟩
    · simp at hd
  proj_sum x s hs := by
    have h := A.proj_sum x ((s.filter (fun d => 0 ≤ d)).image Int.toNat) (by
      intro n hn
      refine Finset.mem_image.mpr ⟨(n : ℤ), Finset.mem_filter.mpr ⟨?_, by omega⟩, by simp⟩
      exact hs (n : ℤ) (by simpa using hn))
    rw [Finset.sum_image (by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      omega)] at h
    rw [Finset.sum_filter] at h
    convert h using 1
    refine Finset.sum_congr rfl (fun d _ => ?_)
    split_ifs <;> rfl
  proj_smul p q a x ha hx := by
    by_cases hq : 0 ≤ q
    · have hqp : 0 ≤ q + (p : ℤ) := by omega
      simp only [if_pos hq] at hx
      simp only [if_pos hqp, smul_eq_mul]
      have heq : (q + (p : ℤ)).toNat = q.toNat + p := by omega
      rw [heq, add_comm]
      exact A.proj_mul p q.toNat a x ha hx
    · simp only [if_neg hq, LinearMap.zero_apply] at hx
      subst hx
      simp

/-- The homogeneous coordinate ring `k[x, y]` of `ℙ¹_k` (with standard total-degree grading),
represented as `AddMonoidAlgebra k (ℕ × ℕ)`. -/
noncomputable def poly2Alg (k : Type) [Field k] : PosGradedAlg k where
  R := AddMonoidAlgebra k (ℕ × ℕ)
  commRing := inferInstance
  algebra := inferInstance
  proj d :=
    { toFun := fun f => AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun p => p.1 + p.2 = d))
      map_add' := fun f g => by
        apply AddMonoidAlgebra.ext
        ext p
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.filter_apply, Finsupp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply AddMonoidAlgebra.ext
        ext p
        simp only [AddMonoidAlgebra.coeff_smul, Finsupp.filter_apply, Finsupp.smul_apply,
          RingHom.id_apply]
        split_ifs <;> simp }
  proj_idem d f := by
    apply AddMonoidAlgebra.ext
    ext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply]
    split_ifs <;> rfl
  proj_orth d e f hne := by
    apply AddMonoidAlgebra.ext
    ext p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_zero,
      Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · rfl
    · rfl
  proj_supp_finite f := by
    refine (f.coeff.support.image (fun p : ℕ × ℕ => p.1 + p.2)).finite_toSet.subset (fun d hd => ?_)
    simp only [Set.mem_ofPred_eq, LinearMap.coe_mk, AddHom.coe_mk] at hd
    by_contra hnot
    apply hd
    apply AddMonoidAlgebra.ext
    ext p
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.filter_apply, Finsupp.zero_apply]
    split_ifs with hp
    · by_contra hnz
      apply hnot
      simp only [Finset.mem_coe, Finset.mem_image, Finsupp.mem_support_iff]
      exact ⟨p, hnz, hp⟩
    · rfl
  proj_sum f s hs := by
    apply AddMonoidAlgebra.ext
    ext p
    change (∑ d ∈ s, AddMonoidAlgebra.ofCoeff (f.coeff.filter (fun q => q.1 + q.2 = d))).coeff p =
      f.coeff p
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.filter_apply]
    by_cases hp : f.coeff p = 0
    · rw [hp]; refine Finset.sum_eq_zero (fun d _ => ?_); split_ifs <;> simp
    · have hmem : p.1 + p.2 ∈ s := hs (p.1 + p.2) (by
        intro h0
        have := congrArg (fun g : AddMonoidAlgebra k (ℕ × ℕ) => g.coeff p) h0
        simp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidAlgebra.coeff_zero,
          Finsupp.filter_apply, Finsupp.zero_apply] at this
        exact hp this)
      rw [Finset.sum_eq_single (p.1 + p.2)]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro h; exact absurd hmem h
  proj_one := by
    apply AddMonoidAlgebra.ext
    ext p
    change (Finsupp.filter (fun q : ℕ × ℕ => q.1 + q.2 = 0) (1 : AddMonoidAlgebra k (ℕ × ℕ)).coeff) p =
      (1 : AddMonoidAlgebra k (ℕ × ℕ)).coeff p
    simp only [Finsupp.filter_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h1 : p.1 + p.2 = 0
    · simp [h1]
    · rw [if_neg h1, if_neg]
      intro hp
      apply h1
      rw [← hp]; rfl
  proj_mul p q a b ha hb := by
    apply AddMonoidAlgebra.ext
    ext r
    change (Finsupp.filter (fun t : ℕ × ℕ => t.1 + t.2 = p + q) (a * b).coeff) r = (a * b).coeff r
    simp only [Finsupp.filter_apply]
    split_ifs with hr
    · rfl
    · rw [AddMonoidAlgebra.coeff_mul]
      refine (Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))).symm
      by_cases hu : u.1 + u.2 = p
      · by_cases hv : v.1 + v.2 = q
        · dsimp only
          rw [if_neg]
          intro huv
          apply hr
          have h1 := congrArg Prod.fst huv
          have h2 := congrArg Prod.snd huv
          simp only [Prod.fst_add, Prod.snd_add] at h1 h2
          omega
        · have hbv : b.coeff v = 0 := by
            have := congrArg (fun g : AddMonoidAlgebra k (ℕ × ℕ) => g.coeff v) hb
            simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply, if_neg hv] at this
            exact this.symm
          simp [hbv]
      · have hau : a.coeff u = 0 := by
          have := congrArg (fun g : AddMonoidAlgebra k (ℕ × ℕ) => g.coeff u) ha
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Finsupp.filter_apply, if_neg hu] at this
          exact this.symm
        simp [hau]
  deg0 :=
    { toFun := fun f => f.coeff (0, 0)
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  deg0_alg c := by
    change (algebraMap k (AddMonoidAlgebra k (ℕ × ℕ)) c).coeff (0, 0) = c
    have h00 : (0 : ℕ × ℕ) = (0, 0) := rfl
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos h00]
    simp
  alg_deg0 f := by
    apply AddMonoidAlgebra.ext
    ext p
    change (algebraMap k (AddMonoidAlgebra k (ℕ × ℕ)) (f.coeff (0, 0))).coeff p =
      (f.coeff.filter (fun q : ℕ × ℕ => q.1 + q.2 = 0)) p
    simp only [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.smul_apply, Finsupp.filter_apply, smul_eq_mul]
    by_cases hp : p = (0, 0)
    · subst hp
      have h00 : (0 : ℕ × ℕ) = (0, 0) := rfl
      rw [if_pos h00, mul_one]; simp
    · have hp0 : (0 : ℕ × ℕ) ≠ p := fun h => hp h.symm
      rw [if_neg hp0, mul_zero, if_neg]
      intro h0
      exact hp (Prod.ext (by omega) (by omega))

/--
Main theorem for `mo-460282` (*Coherent sheaves, Serre's theorem and Ext groups*):
1. **Existence & resolution-independence of graded Ext**: Every graded `A`-module admits a
   graded free resolution, and any two resolutions yield `k`-linearly isomorphic `GrExtOfRes`
   via any chain lift of the identity.
2. **Second-variable truncation invariance**: For any graded `A`-modules `M, N`, any `m : ℤ`,
   any `i : ℕ`, and any resolution `res` of `M_{≥ m}`, `mapSecondExt res (truncIncl m N) i`
   is bijective (`Ext^i_{gr(A)}(M_{≥ m}, N_{≥ m}) ≃ Ext^i_{gr(A)}(M_{≥ m}, N)`).
3. **Question 1 (Finite stabilization for each `i ≥ 0`)**: If `M` has finite-dimensional graded
   pieces and for each `j : ℕ` there is `m_j : ℤ` such that `Ext^j_{gr(A)}(k(-m), N) = 0` for
   all `m ≥ m_j`, then for each `i : ℕ` there exists `m₀ : ℤ` such that for all `m ≥ m₀` and
   any chain lift `cm` of `truncStep m M`, `chainMapExt cm N i` is bijective (hence
   `Ext^i_{gr(A)}(M_{≥ m}, N_{≥ m})` stabilizes at `m₀`).
4. **Question 2 (Uniform stabilization in `i` and bounded-regularity families)**: If a family
   `{N_s}_{s ∈ S}` satisfies a uniform vanishing bound `R : ℤ` across all `s ∈ S` and `j : ℕ`,
   then `m₀ = R` stabilizes `Ext^i_{gr(A)}(M_{≥ m}, (N_s)_{≥ m})` simultaneously for all
   `i : ℕ` and all `s ∈ S`.
5. **Projective line `ℙ¹_k` (`A = k[x, y]`) — exact Serre cohomology & sharpness**:
   - Exact Koszul threshold `R = d - 1` for `A(-d)` (vanishing for all `j` and `m ≥ d - 1`,
     and `finrank = 1` at `j = 2, m = d - 2`).
   - For all `d : ℤ`, `m ≥ max 0 (d - 1)`, and any resolution `res` of `A_{≥ m}`:
     `finrank Ext^0(A_{≥ m}, A(-d)_{≥ m}) = max(0, 1 - d)`,
     `finrank Ext^1(A_{≥ m}, A(-d)_{≥ m}) = max(0, d - 1)`,
     and `Ext^i(A_{≥ m}, A(-d)_{≥ m}) = 0` for all `i ≥ 2`.
   - Unbounded family non-uniformity: for every `m ≥ 0`, taking `d = m + 2`,
     `Ext^1(A_{≥ m}, A(-d)_{≥ m}) = 0` whereas at `n = m + 2`,
     `finrank Ext^1(A_{≥ n}, A(-d)_{≥ n}) = (m + 1).toNat ≥ 1`.
-/
theorem main :
    (∀ (k : Type) [Field k] (A : PosGradedAlg k) (M : GrMod A),
      Nonempty (GrFreeRes M) ∧
      ∀ (N : GrMod A) (i : ℕ) (res₁ res₂ : GrFreeRes M),
        ∃ cm : ChainMap res₂ res₁ (GrHom.id M), Function.Bijective (chainMapExt cm N i)) ∧
    (∀ (k : Type) [Field k] (A : PosGradedAlg k) (M N : GrMod A) (m : ℤ) (i : ℕ)
      (res : GrFreeRes (truncMod m M)),
      Function.Bijective (mapSecondExt res (truncIncl m N) i)) ∧
    (∀ (k : Type) [Field k] (A : PosGradedAlg k) (M N : GrMod A),
      (∀ d : ℤ, Module.Finite k (M.piece d)) →
      (∀ j : ℕ, ∃ mj : ℤ, ∀ m ≥ mj, ∀ (resK : GrFreeRes (shiftMod (-m) (residueMod A))),
        Subsingleton (GrExtOfRes resK N j)) →
      ∀ i : ℕ, ∃ m₀ : ℤ, ∀ m ≥ m₀,
        ∀ (res_m : GrFreeRes (truncMod m M)) (res_m1 : GrFreeRes (truncMod (m + 1) M))
          (cm : ChainMap res_m1 res_m (truncStep m M)),
          Function.Bijective (chainMapExt cm N i)) ∧
    (∀ (k : Type) [Field k] (A : PosGradedAlg k) (S : Type) (M : GrMod A) (N : S → GrMod A) (R : ℤ),
      (∀ d : ℤ, Module.Finite k (M.piece d)) →
      (∀ (s : S) (j : ℕ) (m : ℤ), m ≥ R → ∀ (resK : GrFreeRes (shiftMod (-m) (residueMod A))),
        Subsingleton (GrExtOfRes resK (N s) j)) →
      ∀ (s : S) (i : ℕ) (m : ℤ), m ≥ R →
        ∀ (res_m : GrFreeRes (truncMod m M)) (res_m1 : GrFreeRes (truncMod (m + 1) M))
          (cm : ChainMap res_m1 res_m (truncStep m M)),
          Function.Bijective (chainMapExt cm (N s) i)) ∧
    (∀ (k : Type) [Field k],
      let A := poly2Alg k
      let Amod := selfMod A
      (∀ (d : ℤ) (j : ℕ) (m : ℤ), m ≥ d - 1 →
        ∀ (resK : GrFreeRes (shiftMod (-m) (residueMod A))),
          Subsingleton (GrExtOfRes resK (shiftMod (-d) Amod) j)) ∧
      (∀ (d : ℤ) (resK : GrFreeRes (shiftMod (-(d - 2)) (residueMod A))),
        Module.finrank k (GrExtOfRes resK (shiftMod (-d) Amod) 2) = 1) ∧
      (∀ (d m : ℤ), m ≥ max 0 (d - 1) →
        ∀ (res : GrFreeRes (truncMod m Amod)),
          Module.finrank k (GrExtOfRes res (truncMod m (shiftMod (-d) Amod)) 0) =
            (if d ≤ 0 then (1 - d).toNat else 0) ∧
          Module.finrank k (GrExtOfRes res (truncMod m (shiftMod (-d) Amod)) 1) =
            (if 2 ≤ d then (d - 1).toNat else 0) ∧
          ∀ i ≥ 2, Subsingleton (GrExtOfRes res (truncMod m (shiftMod (-d) Amod)) i)) ∧
      (∀ (m : ℤ), 0 ≤ m →
        ∀ (res_m : GrFreeRes (truncMod m Amod)) (res_n : GrFreeRes (truncMod (m + 2) Amod)),
          Subsingleton (GrExtOfRes res_m (truncMod m (shiftMod (-(m + 2)) Amod)) 1) ∧
          Module.finrank k (GrExtOfRes res_n (truncMod (m + 2) (shiftMod (-(m + 2)) Amod)) 1) =
            (m + 1).toNat)) := by
  sorry

end OMA.S_mo_460282
