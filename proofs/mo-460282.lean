import OMAStatements.S_mo_460282
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

open OMA.S_mo_460282

namespace OMA.P_mo_460282

/-! ### Part 1: Basic graded module lemmas, canonical free resolutions, and comparison theorem -/

private theorem grHom_ext {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A}
    {f g : GrHom M N} (h : ∀ x, f.toLinearMap x = g.toLinearMap x) : f = g := by
  cases f; cases g
  simp only [GrHom.mk.injEq]
  ext x
  exact h x

private theorem grHom_sub_apply {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A}
    (f g : GrHom M N) (x : M.M) :
    (f - g).toLinearMap x = f.toLinearMap x - g.toLinearMap x := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

private theorem grHom_comp_assoc {k : Type} [Field k] {A : PosGradedAlg k}
    {K L M N : GrMod A} (h : GrHom M N) (g : GrHom L M) (f : GrHom K L) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  grHom_ext (fun _ => rfl)

private theorem grHom_comp_id {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A}
    (f : GrHom M N) : f.comp (GrHom.id M) = f :=
  grHom_ext (fun _ => rfl)

private theorem grHom_comp_add {k : Type} [Field k] {A : PosGradedAlg k} {L M N : GrMod A}
    (g : GrHom M N) (f₁ f₂ : GrHom L M) : g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ :=
  grHom_ext (fun x => map_add g.toLinearMap (f₁.toLinearMap x) (f₂.toLinearMap x))

private theorem grHom_comp_sub {k : Type} [Field k] {A : PosGradedAlg k} {L M N : GrMod A}
    (g : GrHom M N) (f₁ f₂ : GrHom L M) : g.comp (f₁ - f₂) = g.comp f₁ - g.comp f₂ :=
  grHom_ext (fun x => by
    change g.toLinearMap ((f₁ - f₂).toLinearMap x) = (g.comp f₁ - g.comp f₂).toLinearMap x
    rw [grHom_sub_apply, grHom_sub_apply]
    exact map_sub g.toLinearMap (f₁.toLinearMap x) (f₂.toLinearMap x))

private noncomputable def grFreeSingle {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} (i : I) (a : A.R) : (grFreeMod A I deg).M :=
  Finsupp.single i a

private noncomputable def grFreeToFinsupp {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} (x : (grFreeMod A I deg).M) : I →₀ A.R := x

private theorem grFree_ext {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} {x y : (grFreeMod A I deg).M}
    (h : ∀ i, grFreeToFinsupp x i = grFreeToFinsupp y i) : x = y :=
  Finsupp.ext h

private theorem grFree_smul_single {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} (a : A.R) (i : I) :
    a • grFreeSingle (A := A) (deg := deg) i 1 = grFreeSingle (A := A) (deg := deg) i a := by
  apply grFree_ext
  intro j
  change a * Finsupp.single i (1 : A.R) j = Finsupp.single i a j
  by_cases hij : i = j
  · subst hij; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_of_ne (Ne.symm hij), mul_zero]

private theorem grFree_proj_single {k : Type} [Field k] (A : PosGradedAlg k)
    (I : Type) (deg : I → ℤ) (d : ℤ) (i : I) (a : A.R) :
    (grFreeMod A I deg).proj d (grFreeSingle i a) =
      if 0 ≤ d - deg i then grFreeSingle i (A.proj (d - deg i).toNat a) else 0 := by
  by_cases hge : 0 ≤ d - deg i
  · rw [if_pos hge]
    apply grFree_ext
    intro j
    change (if 0 ≤ d - deg j then A.proj (d - deg j).toNat (Finsupp.single i a j) else 0) =
      Finsupp.single i (A.proj (d - deg i).toNat a) j
    by_cases hji : i = j
    · subst hji
      rw [if_pos hge, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hji), Finsupp.single_eq_of_ne (Ne.symm hji)]
      split_ifs <;> simp
  · rw [if_neg hge]
    apply grFree_ext
    intro j
    change (if 0 ≤ d - deg j then A.proj (d - deg j).toNat (Finsupp.single i a j) else 0) = 0
    by_cases hji : i = j
    · subst hji; rw [if_neg hge]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hji)]; split_ifs <;> simp

private theorem grFree_proj_single_one {k : Type} [Field k] (A : PosGradedAlg k)
    (I : Type) (deg : I → ℤ) (i : I) :
    (grFreeMod A I deg).proj (deg i) (grFreeSingle i (1 : A.R)) = grFreeSingle i 1 := by
  rw [grFree_proj_single]
  simp [A.proj_one]

/-- Universal property of `grFreeMod A I deg`: any family of homogeneous elements of degrees `deg i`
extends uniquely to a degree-preserving `A`-linear map. -/
private noncomputable def grFreeLift {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} {M : GrMod A}
    (φ : I → M.M) (hφ : ∀ i, M.proj (deg i) (φ i) = φ i) :
    GrHom (grFreeMod A I deg) M where
  toLinearMap :=
    { toFun := fun x => Finsupp.linearCombination A.R φ x
      map_add' := fun x y => map_add (Finsupp.linearCombination A.R φ) x y
      map_smul' := fun a x => map_smul (Finsupp.linearCombination A.R φ) a x }
  map_proj d x := by
    change M.proj d (Finsupp.linearCombination A.R φ x) =
      Finsupp.linearCombination A.R φ ((grFreeMod A I deg).proj d x)
    induction x using Finsupp.induction_linear with
    | zero =>
      change M.proj d (Finsupp.linearCombination A.R φ 0) =
        Finsupp.linearCombination A.R φ ((grFreeMod A I deg).proj d 0)
      rw [map_zero, map_zero, map_zero]; exact (map_zero (Finsupp.linearCombination A.R φ)).symm
    | add f g hf hg =>
      have hadd1 : Finsupp.linearCombination A.R φ (f + g) =
          Finsupp.linearCombination A.R φ f + Finsupp.linearCombination A.R φ g :=
        map_add _ f g
      have hadd2 : (grFreeMod A I deg).proj d (f + g : (grFreeMod A I deg).M) =
          (grFreeMod A I deg).proj d f + (grFreeMod A I deg).proj d g :=
        map_add ((grFreeMod A I deg).proj d) f g
      rw [hadd1, map_add, hf, hg]
      change Finsupp.linearCombination A.R φ ((grFreeMod A I deg).proj d f) +
          Finsupp.linearCombination A.R φ ((grFreeMod A I deg).proj d g) =
        Finsupp.linearCombination A.R φ ((grFreeMod A I deg).proj d (f + g : (grFreeMod A I deg).M))
      rw [hadd2]
      exact (map_add (Finsupp.linearCombination A.R φ) _ _).symm
    | single i a =>
      have hps : (grFreeMod A I deg).proj d (grFreeSingle (A := A) (deg := deg) i a) =
          if 0 ≤ d - deg i then grFreeSingle (A := A) (deg := deg) i (A.proj (d - deg i).toNat a) else 0 :=
        grFree_proj_single A I deg d i a
      change M.proj d (Finsupp.linearCombination A.R φ (Finsupp.single i a)) =
        Finsupp.linearCombination A.R φ ((grFreeMod A I deg).proj d (grFreeSingle i a))
      rw [hps]
      have ha := A.proj_sum a (A.proj_supp_finite a).toFinset
        (fun p hp => (Set.Finite.mem_toFinset _).mpr hp)
      rw [Finsupp.linearCombination_single]
      conv_lhs => rw [← ha, Finset.sum_smul, map_sum]
      have hterm : ∀ p ∈ (A.proj_supp_finite a).toFinset,
          M.proj d (A.proj p a • φ i) =
            if d = deg i + (p : ℤ) then A.proj p a • φ i else 0 := by
        intro p _
        have hsm := M.proj_smul p (deg i) (A.proj p a) (φ i) (A.proj_idem p a) (hφ i)
        by_cases hp : d = deg i + (p : ℤ)
        · subst hp; rw [if_pos rfl, hsm]
        · rw [if_neg hp, ← hsm, M.proj_orth d (deg i + (p : ℤ)) _ hp]
      rw [Finset.sum_congr rfl hterm]
      by_cases hge : 0 ≤ d - deg i
      · rw [if_pos hge]
        change (∑ p ∈ (A.proj_supp_finite a).toFinset,
          if d = deg i + (p : ℤ) then A.proj p a • φ i else 0) =
          Finsupp.linearCombination A.R φ (Finsupp.single i (A.proj (d - deg i).toNat a))
        rw [Finsupp.linearCombination_single]
        have heq : ∀ p ∈ (A.proj_supp_finite a).toFinset,
            (if d = deg i + (p : ℤ) then A.proj p a • φ i else 0) =
              if p = (d - deg i).toNat then A.proj p a • φ i else 0 := by
          intro p _
          have hiff : d = deg i + (p : ℤ) ↔ p = (d - deg i).toNat := by omega
          simp [hiff]
        rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · have h0 : A.proj (d - deg i).toNat a = 0 := by
            by_contra hnz
            exact hmem ((Set.Finite.mem_toFinset _).mpr hnz)
          simp [h0]
      · rw [if_neg hge]
        change (∑ p ∈ (A.proj_supp_finite a).toFinset,
          if d = deg i + (p : ℤ) then A.proj p a • φ i else 0) =
          Finsupp.linearCombination A.R φ 0
        rw [map_zero]
        refine Finset.sum_eq_zero (fun p _ => ?_)
        rw [if_neg (by omega)]

private theorem grFreeLift_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} {M : GrMod A}
    (φ : I → M.M) (hφ : ∀ i, M.proj (deg i) (φ i) = φ i) (i : I) :
    (grFreeLift φ hφ).toLinearMap (grFreeSingle i 1) = φ i := by
  change Finsupp.linearCombination A.R φ (Finsupp.single i 1) = φ i
  rw [Finsupp.linearCombination_single, one_smul]

private theorem grFreeHom_ext {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} {M : GrMod A}
    {f g : GrHom (grFreeMod A I deg) M}
    (h : ∀ i, f.toLinearMap (grFreeSingle i 1) = g.toLinearMap (grFreeSingle i 1)) :
    f = g := by
  apply grHom_ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero =>
    change f.toLinearMap 0 = g.toLinearMap 0
    rw [map_zero, map_zero]
  | add u v hu hv =>
    let u' : (grFreeMod A I deg).M := u
    let v' : (grFreeMod A I deg).M := v
    change f.toLinearMap (u' + v') = g.toLinearMap (u' + v')
    rw [map_add, map_add, hu, hv]
  | single i a =>
    change f.toLinearMap (grFreeSingle i a) = g.toLinearMap (grFreeSingle i a)
    rw [← grFree_smul_single a i, map_smul, map_smul, h i]

/-- The graded kernel of a degree-preserving homomorphism. -/
private def grKer {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A}
    (f : GrHom M N) : GrMod A where
  M := LinearMap.ker f.toLinearMap
  addCommGroup := inferInstance
  moduleR := inferInstance
  moduleK := inferInstance
  isScalarTower := inferInstance
  proj d :=
    { toFun := fun x => ⟨M.proj d x.1, by
        rw [LinearMap.mem_ker, ← f.map_proj, LinearMap.mem_ker.mp x.2, map_zero]⟩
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

private def grKerIncl {k : Type} [Field k] {A : PosGradedAlg k} {M N : GrMod A}
    (f : GrHom M N) : GrHom (grKer f) M where
  toLinearMap := (LinearMap.ker f.toLinearMap).subtype
  map_proj _ _ := rfl

/-- Canonical surjection from a graded free module onto `M`, using only degrees `d` satisfying `P d`. -/
private noncomputable def canonCover {k : Type} [Field k] {A : PosGradedAlg k}
    (P : ℤ → Prop) (M : GrMod A) :
    GrHom (grFreeMod A (Σ d : {d : ℤ // P d}, M.piece d.1) (fun p => p.1.1)) M :=
  grFreeLift (fun p => p.2.1) (fun p => by
    rcases p.2.2 with ⟨y, hy⟩
    rw [← hy, M.proj_idem])

private theorem canonCover_surj {k : Type} [Field k] {A : PosGradedAlg k}
    (P : ℤ → Prop) (M : GrMod A) (hM : ∀ d x, ¬P d → M.proj d x = 0) :
    Function.Surjective (canonCover P M).toLinearMap := by
  intro x
  let s := (M.proj_supp_finite x).toFinset
  have hsum := M.proj_sum x s (fun d hd => (Set.Finite.mem_toFinset _).mpr hd)
  classical
  let term : ℤ → (grFreeMod A (Σ d : {d : ℤ // P d}, M.piece d.1) (fun p => p.1.1)).M :=
    fun d => if hP : P d then
      let q : M.piece d := ⟨M.proj d x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩
      let p : Σ d' : {d' : ℤ // P d'}, M.piece d'.1 := ⟨⟨d, hP⟩, q⟩
      grFreeSingle (A := A) (I := Σ d' : {d' : ℤ // P d'}, M.piece d'.1) (deg := fun r => r.1.1) p (1 : A.R)
    else 0
  refine ⟨∑ d ∈ s, term d, ?_⟩
  rw [map_sum]
  conv_rhs => rw [← hsum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  dsimp only [term]
  by_cases hP : P d
  · rw [dif_pos hP]
    exact grFreeLift_single_one _ _ (⟨⟨d, hP⟩, ⟨M.proj d x, LinearMap.mem_range.mpr ⟨x, rfl⟩⟩⟩ : Σ d' : {d' : ℤ // P d'}, M.piece d'.1)
  · rw [dif_neg hP, map_zero, hM d x hP]

private noncomputable def canonSyzygy {k : Type} [Field k] {A : PosGradedAlg k}
    (P : ℤ → Prop) (M : GrMod A) : ℕ → GrMod A
  | 0 => M
  | n + 1 => grKer (canonCover P (canonSyzygy P M n))

private theorem canonSyzygy_supp {k : Type} [Field k] {A : PosGradedAlg k}
    (P : ℤ → Prop) (M : GrMod A) (hM : ∀ d x, ¬P d → M.proj d x = 0)
    (hP_up : ∀ d (p : ℕ), P d → P (d + (p : ℤ))) :
    ∀ n d (x : (canonSyzygy P M n).M), ¬P d → (canonSyzygy P M n).proj d x = 0 := by
  intro n
  cases n with
  | zero => exact hM
  | succ n =>
    intro d x hnd
    apply Subtype.ext
    apply grFree_ext
    intro i
    change (if 0 ≤ d - i.1.1 then A.proj (d - i.1.1).toNat (grFreeToFinsupp x.1 i) else 0) = 0
    split_ifs with hge
    · exfalso
      apply hnd
      have h1 : d = i.1.1 + ((d - i.1.1).toNat : ℤ) := by omega
      rw [h1]
      exact hP_up i.1.1 (d - i.1.1).toNat i.1.2
    · rfl

private noncomputable def canonResOfPred {k : Type} [Field k] {A : PosGradedAlg k}
    (P : ℤ → Prop) (M : GrMod A) (hM : ∀ d x, ¬P d → M.proj d x = 0)
    (hP_up : ∀ d (p : ℕ), P d → P (d + (p : ℤ))) : GrFreeRes M where
  idx n := Σ d : {d : ℤ // P d}, (canonSyzygy P M n).piece d.1
  deg _ p := p.1.1
  d n := (grKerIncl (canonCover P (canonSyzygy P M n))).comp
    (canonCover P (canonSyzygy P M (n + 1)))
  aug := canonCover P M
  aug_surj := canonCover_surj P M hM
  exact_zero x := by
    constructor
    · intro hx
      have hsurj := canonCover_surj P (canonSyzygy P M 1) (canonSyzygy_supp P M hM hP_up 1)
      rcases hsurj ⟨x, hx⟩ with ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact ((canonCover P (canonSyzygy P M 1)).toLinearMap y).2
  exact_succ n x := by
    constructor
    · intro hx
      have hx' : (canonCover P (canonSyzygy P M (n + 1))).toLinearMap x = 0 := by
        apply Subtype.ext
        exact hx
      have hsurj := canonCover_surj P (canonSyzygy P M (n + 2))
        (canonSyzygy_supp P M hM hP_up (n + 2))
      rcases hsurj ⟨x, hx'⟩ with ⟨y, hy⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      have h0 : (canonCover P (canonSyzygy P M (n + 1))).toLinearMap
          ((grKerIncl (canonCover P (canonSyzygy P M (n + 1)))).toLinearMap
            ((canonCover P (canonSyzygy P M (n + 2))).toLinearMap y)) = 0 :=
        ((canonCover P (canonSyzygy P M (n + 2))).toLinearMap y).2
      exact congrArg Subtype.val h0

/-- Canonical graded free resolution of any graded `A`-module `M`. -/
private noncomputable def canonRes {k : Type} [Field k] {A : PosGradedAlg k}
    (M : GrMod A) : GrFreeRes M :=
  canonResOfPred (fun _ => True) M (fun _ _ h => absurd trivial h) (fun _ _ _ => trivial)

/-- Canonical graded free resolution of `truncMod m M` with all generators in degrees `≥ m`. -/
private noncomputable def truncCanonRes {k : Type} [Field k] {A : PosGradedAlg k}
    (m : ℤ) (M : GrMod A) : GrFreeRes (truncMod m M) :=
  canonResOfPred (fun d => m ≤ d) (truncMod m M)
    (fun d x hnd => Subtype.ext (x.2 d (by omega)))
    (fun d p hd => by omega)

private theorem grFreeRes_aug_comp_d0 {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (y : (grFreeMod A (res.idx 1) (res.deg 1)).M) :
    res.aug.toLinearMap ((res.d 0).toLinearMap y) = 0 :=
  (res.exact_zero ((res.d 0).toLinearMap y)).mpr ⟨y, rfl⟩

private theorem grFreeRes_d_comp_d {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (n : ℕ) (y : (grFreeMod A (res.idx (n + 2)) (res.deg (n + 2))).M) :
    (res.d n).toLinearMap ((res.d (n + 1)).toLinearMap y) = 0 :=
  (res.exact_succ n ((res.d (n + 1)).toLinearMap y)).mpr ⟨y, rfl⟩

private theorem lift_homog_range {k : Type} [Field k] {A : PosGradedAlg k} {L M : GrMod A}
    (p : GrHom L M) (d : ℤ) (y : M.M) (hy : M.proj d y = y)
    (hr : ∃ x : L.M, p.toLinearMap x = y) :
    ∃ x : L.M, L.proj d x = x ∧ p.toLinearMap x = y := by
  rcases hr with ⟨x, hx⟩
  refine ⟨L.proj d x, L.proj_idem d x, ?_⟩
  rw [← p.map_proj, hx, hy]

private noncomputable def liftFreeMap {k : Type} [Field k] {A : PosGradedAlg k}
    {I : Type} {deg : I → ℤ} {L M : GrMod A}
    (p : GrHom L M) (g : GrHom (grFreeMod A I deg) M)
    (h : ∀ x, ∃ y, p.toLinearMap y = g.toLinearMap x) :
    { c : GrHom (grFreeMod A I deg) L // p.comp c = g } := by
  have hex : ∀ i : I, ∃ y : L.M, L.proj (deg i) y = y ∧
      p.toLinearMap y = g.toLinearMap (grFreeSingle i 1) := fun i =>
    lift_homog_range p (deg i) (g.toLinearMap (grFreeSingle i 1))
      (by rw [g.map_proj, grFree_proj_single_one]) (h (grFreeSingle i 1))
  refine ⟨grFreeLift (fun i => Classical.choose (hex i))
    (fun i => (Classical.choose_spec (hex i)).1), ?_⟩
  apply grFreeHom_ext
  intro i
  change p.toLinearMap ((grFreeLift _ _).toLinearMap (grFreeSingle i 1)) =
    g.toLinearMap (grFreeSingle i 1)
  rw [grFreeLift_single_one]
  exact (Classical.choose_spec (hex i)).2

private structure PartialChainMap {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} (res' : GrFreeRes M') (res : GrFreeRes M) (f : GrHom M' M) (n : ℕ) where
  comp : ∀ m, m ≤ n → GrHom (grFreeMod A (res'.idx m) (res'.deg m)) (grFreeMod A (res.idx m) (res.deg m))
  comm_aug : res.aug.comp (comp 0 (Nat.zero_le n)) = f.comp res'.aug
  comm_d : ∀ m (hm : m + 1 ≤ n), (res.d m).comp (comp (m + 1) hm) =
    (comp m (Nat.le_of_succ_le hm)).comp (res'.d m)

private noncomputable def stepPartialChainMap {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} (res' : GrFreeRes M') (res : GrFreeRes M) (f : GrHom M' M)
    (n : ℕ) (prev : PartialChainMap res' res f n) : PartialChainMap res' res f (n + 1) :=
  let cnext := liftFreeMap (res.d n) ((prev.comp n le_rfl).comp (res'.d n)) (fun x => by
    cases n with
    | zero =>
      apply (res.exact_zero _).mp
      have h0 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d 0).toLinearMap x)) prev.comm_aug
      change res.aug.toLinearMap ((prev.comp 0 le_rfl).toLinearMap ((res'.d 0).toLinearMap x)) =
        f.toLinearMap (res'.aug.toLinearMap ((res'.d 0).toLinearMap x)) at h0
      change res.aug.toLinearMap ((prev.comp 0 le_rfl).toLinearMap ((res'.d 0).toLinearMap x)) = 0
      rw [h0, grFreeRes_aug_comp_d0, map_zero]
    | succ m =>
      apply (res.exact_succ m _).mp
      have hm := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d (m + 1)).toLinearMap x))
        (prev.comm_d m le_rfl)
      change (res.d m).toLinearMap ((prev.comp (m + 1) le_rfl).toLinearMap ((res'.d (m + 1)).toLinearMap x)) =
        (prev.comp m (Nat.le_succ m)).toLinearMap
          ((res'.d m).toLinearMap ((res'.d (m + 1)).toLinearMap x)) at hm
      change (res.d m).toLinearMap ((prev.comp (m + 1) le_rfl).toLinearMap ((res'.d (m + 1)).toLinearMap x)) = 0
      rw [hm, grFreeRes_d_comp_d, map_zero])
  { comp := fun m hm =>
      if hle : m ≤ n then prev.comp m hle
      else
        have heq : n + 1 = m := by omega
        heq ▸ cnext.1
    comm_aug := by
      simp only [Nat.zero_le, dite_true]
      exact prev.comm_aug
    comm_d := fun m hm => by
      by_cases hle : m + 1 ≤ n
      · have hle' : m ≤ n := Nat.le_of_succ_le hle
        simp only [hle, hle', dite_true]
        exact prev.comm_d m hle
      · have heq : m = n := by omega
        cases heq
        simp only [Nat.not_succ_le_self, dite_false, le_refl, dite_true]
        exact cnext.2 }

private noncomputable def buildPartialChainMap {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} (res' : GrFreeRes M') (res : GrFreeRes M) (f : GrHom M' M) :
    (n : ℕ) → PartialChainMap res' res f n
  | 0 =>
    let c0 := liftFreeMap res.aug (f.comp res'.aug)
      (fun x => res.aug_surj (f.toLinearMap (res'.aug.toLinearMap x)))
    { comp := fun m hm => by
        cases m with
        | zero => exact c0.1
        | succ _ => omega
      comm_aug := c0.2
      comm_d := fun _ hm => by omega }
  | n + 1 => stepPartialChainMap res' res f n (buildPartialChainMap res' res f n)

private theorem buildPartialChainMap_agree {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} (res' : GrFreeRes M') (res : GrFreeRes M) (f : GrHom M' M)
    (n : ℕ) :
    (buildPartialChainMap res' res f (n + 1)).comp n (Nat.le_succ n) =
      (buildPartialChainMap res' res f n).comp n le_rfl := by
  change (if hle : n ≤ n then (buildPartialChainMap res' res f n).comp n hle else _) = _
  simp only [le_refl, dite_true]

/-- Comparison Theorem: any `f : GrHom M' M` lifts to a `ChainMap res' res f`. -/
private noncomputable def liftChainMap {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} (res' : GrFreeRes M') (res : GrFreeRes M) (f : GrHom M' M) :
    ChainMap res' res f where
  comp n := (buildPartialChainMap res' res f n).comp n le_rfl
  comm_aug x :=
    congrArg (fun g : GrHom _ _ => g.toLinearMap x) (buildPartialChainMap res' res f 0).comm_aug
  comm_d n x := by
    have h := (buildPartialChainMap res' res f (n + 1)).comm_d n le_rfl
    rw [buildPartialChainMap_agree] at h
    exact congrArg (fun g : GrHom _ _ => g.toLinearMap x) h

private structure PartialHomotopy {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} {res' : GrFreeRes M'} {res : GrFreeRes M} {f : GrHom M' M}
    (cm₁ cm₂ : ChainMap res' res f) (n : ℕ) where
  s : ∀ m, m ≤ n → GrHom (grFreeMod A (res'.idx m) (res'.deg m))
    (grFreeMod A (res.idx (m + 1)) (res.deg (m + 1)))
  h0 : (res.d 0).comp (s 0 (Nat.zero_le n)) = cm₁.comp 0 - cm₂.comp 0
  hsucc : ∀ m (hm : m + 1 ≤ n),
    (res.d (m + 1)).comp (s (m + 1) hm) =
      (cm₁.comp (m + 1) - cm₂.comp (m + 1)) - (s m (Nat.le_of_succ_le hm)).comp (res'.d m)

private noncomputable def stepPartialHomotopy {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} {res' : GrFreeRes M'} {res : GrFreeRes M} {f : GrHom M' M}
    (cm₁ cm₂ : ChainMap res' res f) (n : ℕ) (prev : PartialHomotopy cm₁ cm₂ n) :
    PartialHomotopy cm₁ cm₂ (n + 1) :=
  let snext := liftFreeMap (res.d (n + 1))
    ((cm₁.comp (n + 1) - cm₂.comp (n + 1)) - (prev.s n le_rfl).comp (res'.d n))
    (fun x => by
      apply (res.exact_succ n _).mp
      rw [grHom_sub_apply, grHom_sub_apply, map_sub, map_sub, cm₁.comm_d n x, cm₂.comm_d n x]
      cases n with
      | zero =>
        have hs0 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d 0).toLinearMap x)) prev.h0
        change (res.d 0).toLinearMap ((prev.s 0 le_rfl).toLinearMap ((res'.d 0).toLinearMap x)) =
          (cm₁.comp 0 - cm₂.comp 0).toLinearMap ((res'.d 0).toLinearMap x) at hs0
        rw [grHom_sub_apply] at hs0
        change (cm₁.comp 0).toLinearMap ((res'.d 0).toLinearMap x) -
          (cm₂.comp 0).toLinearMap ((res'.d 0).toLinearMap x) -
          (res.d 0).toLinearMap ((prev.s 0 le_rfl).toLinearMap ((res'.d 0).toLinearMap x)) = 0
        rw [hs0, sub_self]
      | succ m =>
        have hsm := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d (m + 1)).toLinearMap x))
          (prev.hsucc m le_rfl)
        change (res.d (m + 1)).toLinearMap
          ((prev.s (m + 1) le_rfl).toLinearMap ((res'.d (m + 1)).toLinearMap x)) =
          ((cm₁.comp (m + 1) - cm₂.comp (m + 1)) -
            (prev.s m (Nat.le_succ m)).comp (res'.d m)).toLinearMap ((res'.d (m + 1)).toLinearMap x) at hsm
        rw [grHom_sub_apply, grHom_sub_apply] at hsm
        have hdd : ((prev.s m (Nat.le_succ m)).comp (res'.d m)).toLinearMap
            ((res'.d (m + 1)).toLinearMap x) = 0 := by
          change (prev.s m (Nat.le_succ m)).toLinearMap ((res'.d m).toLinearMap ((res'.d (m + 1)).toLinearMap x)) = 0
          rw [grFreeRes_d_comp_d, map_zero]
        rw [hdd, sub_zero] at hsm
        change (cm₁.comp (m + 1)).toLinearMap ((res'.d (m + 1)).toLinearMap x) -
          (cm₂.comp (m + 1)).toLinearMap ((res'.d (m + 1)).toLinearMap x) -
          (res.d (m + 1)).toLinearMap
            ((prev.s (m + 1) le_rfl).toLinearMap ((res'.d (m + 1)).toLinearMap x)) = 0
        rw [hsm, sub_self])
  { s := fun m hm =>
      if hle : m ≤ n then prev.s m hle
      else
        have heq : n + 1 = m := by omega
        heq ▸ snext.1
    h0 := by
      simp only [Nat.zero_le, dite_true]
      exact prev.h0
    hsucc := fun m hm => by
      by_cases hle : m + 1 ≤ n
      · have hle' : m ≤ n := Nat.le_of_succ_le hle
        simp only [hle, hle', dite_true]
        exact prev.hsucc m hle
      · have heq : m = n := by omega
        cases heq
        simp only [Nat.not_succ_le_self, dite_false, le_refl, dite_true]
        exact snext.2 }

private noncomputable def buildPartialHomotopy {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} {res' : GrFreeRes M'} {res : GrFreeRes M} {f : GrHom M' M}
    (cm₁ cm₂ : ChainMap res' res f) :
    (n : ℕ) → PartialHomotopy cm₁ cm₂ n
  | 0 =>
    let s0 := liftFreeMap (res.d 0) (cm₁.comp 0 - cm₂.comp 0) (fun x => by
      apply (res.exact_zero _).mp
      rw [grHom_sub_apply, map_sub, cm₁.comm_aug, cm₂.comm_aug, sub_self])
    { s := fun m hm => by
        cases m with
        | zero => exact s0.1
        | succ _ => omega
      h0 := s0.2
      hsucc := fun _ hm => by omega }
  | n + 1 => stepPartialHomotopy cm₁ cm₂ n (buildPartialHomotopy cm₁ cm₂ n)

/-- Any two chain maps lifting the same `f : GrHom M' M` induce the same map on `GrExtOfRes`. -/
private theorem chainMapExt_eq_of_same_map {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M : GrMod A} {res' : GrFreeRes M'} {res : GrFreeRes M} {f : GrHom M' M}
    (cm₁ cm₂ : ChainMap res' res f) (N : GrMod A) (i : ℕ) :
    chainMapExt cm₁ N i = chainMapExt cm₂ N i := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | _ φ =>
  rcases φ with ⟨φ, hφ⟩
  change Submodule.Quotient.mk (⟨φ.comp (cm₁.comp i), _⟩ : cocycles res' N i) =
    Submodule.Quotient.mk (⟨φ.comp (cm₂.comp i), _⟩ : cocycles res' N i)
  rw [Submodule.Quotient.eq]
  have hφ0 : φ.comp (res.d i) = 0 := hφ
  cases i with
  | zero =>
    simp only [coboundaries, Submodule.mem_bot]
    apply Subtype.ext
    change φ.comp (cm₁.comp 0) - φ.comp (cm₂.comp 0) = 0
    rw [← grHom_comp_sub, ← (buildPartialHomotopy cm₁ cm₂ 0).h0, ← grHom_comp_assoc, hφ0]
    exact grHom_ext (fun _ => rfl)
  | succ n =>
    let H := buildPartialHomotopy cm₁ cm₂ (n + 1)
    refine ⟨φ.comp (H.s n (Nat.le_succ n)), ?_⟩
    change (φ.comp (H.s n (Nat.le_succ n))).comp (res'.d n) =
      φ.comp (cm₁.comp (n + 1)) - φ.comp (cm₂.comp (n + 1))
    have hsub : cm₁.comp (n + 1) - cm₂.comp (n + 1) =
        (res.d (n + 1)).comp (H.s (n + 1) le_rfl) +
          (H.s n (Nat.le_succ n)).comp (res'.d n) := by
      rw [H.hsucc n le_rfl, sub_add_cancel]
    rw [← grHom_comp_sub, hsub, grHom_comp_add, ← grHom_comp_assoc, hφ0]
    exact grHom_ext (fun x => by
      change φ.toLinearMap ((H.s n (Nat.le_succ n)).toLinearMap ((res'.d n).toLinearMap x)) =
        0 + φ.toLinearMap ((H.s n (Nat.le_succ n)).toLinearMap ((res'.d n).toLinearMap x))
      rw [zero_add])

private noncomputable def chainMapId {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) : ChainMap res res (GrHom.id M) where
  comp _ := GrHom.id _
  comm_aug _ := rfl
  comm_d _ _ := rfl

private noncomputable def chainMapComp {k : Type} [Field k] {A : PosGradedAlg k} {L M N : GrMod A}
    {resL : GrFreeRes L} {resM : GrFreeRes M} {resN : GrFreeRes N}
    {g : GrHom M N} {f : GrHom L M}
    (cmg : ChainMap resM resN g) (cmf : ChainMap resL resM f) :
    ChainMap resL resN (g.comp f) where
  comp n := (cmg.comp n).comp (cmf.comp n)
  comm_aug x := by
    change resN.aug.toLinearMap ((cmg.comp 0).toLinearMap ((cmf.comp 0).toLinearMap x)) =
      g.toLinearMap (f.toLinearMap (resL.aug.toLinearMap x))
    rw [cmg.comm_aug, cmf.comm_aug]
  comm_d n x := by
    change (resN.d n).toLinearMap ((cmg.comp (n + 1)).toLinearMap ((cmf.comp (n + 1)).toLinearMap x)) =
      (cmg.comp n).toLinearMap ((cmf.comp n).toLinearMap ((resL.d n).toLinearMap x))
    rw [cmg.comm_d, cmf.comm_d]

private theorem chainMapExt_id {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res : GrFreeRes M) (N : GrMod A) (i : ℕ) :
    chainMapExt (chainMapId res) N i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | _ φ =>
  rcases φ with ⟨φ, hφ⟩
  change Submodule.Quotient.mk (⟨φ.comp (GrHom.id _), _⟩ : cocycles res N i) =
    Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles res N i)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (grHom_comp_id φ))

private theorem chainMapExt_comp {k : Type} [Field k] {A : PosGradedAlg k} {L M N : GrMod A}
    {resL : GrFreeRes L} {resM : GrFreeRes M} {resN : GrFreeRes N}
    {g : GrHom M N} {f : GrHom L M}
    (cmg : ChainMap resM resN g) (cmf : ChainMap resL resM f) (P : GrMod A) (i : ℕ) :
    chainMapExt (chainMapComp cmg cmf) P i =
      (chainMapExt cmf P i).comp (chainMapExt cmg P i) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | _ φ =>
  rcases φ with ⟨φ, hφ⟩
  change Submodule.Quotient.mk (⟨φ.comp ((cmg.comp i).comp (cmf.comp i)), _⟩ : cocycles resL P i) =
    Submodule.Quotient.mk (⟨(φ.comp (cmg.comp i)).comp (cmf.comp i), _⟩ : cocycles resL P i)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (grHom_comp_assoc φ (cmg.comp i) (cmf.comp i)).symm)

/-- Every chain lift of `GrHom.id M` induces a bijection on `GrExtOfRes`. -/
private theorem chainMapExt_bijective_of_id {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    {res₁ res₂ : GrFreeRes M} (cm : ChainMap res₂ res₁ (GrHom.id M)) (N : GrMod A) (i : ℕ) :
    Function.Bijective (chainMapExt cm N i) := by
  let cm' : ChainMap res₁ res₂ (GrHom.id M) := liftChainMap res₁ res₂ (GrHom.id M)
  have h12 : (chainMapExt cm' N i).comp (chainMapExt cm N i) = LinearMap.id := by
    rw [← chainMapExt_comp]
    let cm12' : ChainMap res₁ res₁ (GrHom.id M) :=
      { comp := (chainMapComp cm cm').comp
        comm_aug := (chainMapComp cm cm').comm_aug
        comm_d := (chainMapComp cm cm').comm_d }
    have hcm : chainMapExt (chainMapComp cm cm') N i = chainMapExt cm12' N i := by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with | _ φ => rfl
    rw [hcm, chainMapExt_eq_of_same_map cm12' (chainMapId res₁) N i, chainMapExt_id]
  have h21 : (chainMapExt cm N i).comp (chainMapExt cm' N i) = LinearMap.id := by
    rw [← chainMapExt_comp]
    let cm21' : ChainMap res₂ res₂ (GrHom.id M) :=
      { comp := (chainMapComp cm' cm).comp
        comm_aug := (chainMapComp cm' cm).comm_aug
        comm_d := (chainMapComp cm' cm).comm_d }
    have hcm : chainMapExt (chainMapComp cm' cm) N i = chainMapExt cm21' N i := by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with | _ φ => rfl
    rw [hcm, chainMapExt_eq_of_same_map cm21' (chainMapId res₂) N i, chainMapExt_id]
  exact ⟨Function.LeftInverse.injective (fun x => by
      have := congrArg (fun l : _ →ₗ[k] _ => l x) h12; exact this),
    Function.RightInverse.surjective (fun x => by
      have := congrArg (fun l : _ →ₗ[k] _ => l x) h21; exact this)⟩

/-- Resolution independence as a `k`-linear equivalence. -/
private noncomputable def grExtEquivOfRes {k : Type} [Field k] {A : PosGradedAlg k} {M : GrMod A}
    (res₁ res₂ : GrFreeRes M) (N : GrMod A) (i : ℕ) :
    GrExtOfRes res₁ N i ≃ₗ[k] GrExtOfRes res₂ N i :=
  LinearEquiv.ofBijective (chainMapExt (liftChainMap res₂ res₁ (GrHom.id M)) N i)
    (chainMapExt_bijective_of_id _ N i)

/-! ### Part 2: Second-variable truncation invariance (`Ext^i(M_{≥ m}, N_{≥ m}) ≃ Ext^i(M_{≥ m}, N)`) -/

private theorem mapSecondExt_natural {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M N₁ N₂ : GrMod A} {res' : GrFreeRes M'} {res : GrFreeRes M} {f : GrHom M' M}
    (cm : ChainMap res' res f) (g : GrHom N₁ N₂) (i : ℕ) :
    (chainMapExt cm N₂ i).comp (mapSecondExt res g i) =
      (mapSecondExt res' g i).comp (chainMapExt cm N₁ i) := by
  apply LinearMap.ext
  intro x
  induction x using Submodule.Quotient.induction_on with | _ φ =>
  rcases φ with ⟨φ, hφ⟩
  change Submodule.Quotient.mk (⟨(g.comp φ).comp (cm.comp i), _⟩ : cocycles res' N₂ i) =
    Submodule.Quotient.mk (⟨g.comp (φ.comp (cm.comp i)), _⟩ : cocycles res' N₂ i)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (grHom_comp_assoc g φ (cm.comp i)))

private theorem part2_second_trunc {k : Type} [Field k] (A : PosGradedAlg k)
    (M N : GrMod A) (m : ℤ) (i : ℕ) (res : GrFreeRes (truncMod m M)) :
    Function.Bijective (mapSecondExt res (truncIncl m N) i) := by
  let cres := truncCanonRes m M
  let cm : ChainMap cres res (GrHom.id (truncMod m M)) :=
    liftChainMap cres res (GrHom.id (truncMod m M))
  have hcm1 : Function.Bijective (chainMapExt cm (truncMod m N) i) :=
    chainMapExt_bijective_of_id cm (truncMod m N) i
  have hcm2 : Function.Bijective (chainMapExt cm N i) :=
    chainMapExt_bijective_of_id cm N i
  have hnat := mapSecondExt_natural cm (truncIncl m N) i
  have hbij_cres : Function.Bijective (mapSecondExt cres (truncIncl m N) i) := by
    have hdeg_ge : ∀ n (j : cres.idx n), m ≤ cres.deg n j := fun n j => j.1.2
    have hlift_hom : ∀ n (φ : GrHom (grFreeMod A (cres.idx n) (cres.deg n)) N),
        ∃ ψ : GrHom (grFreeMod A (cres.idx n) (cres.deg n)) (truncMod m N),
          (truncIncl m N).comp ψ = φ := by
      intro n φ
      have hmem : ∀ x, ∀ d < m, N.proj d (φ.toLinearMap x) = 0 := by
        intro x d hd
        rw [φ.map_proj]
        have hx0 : (grFreeMod A (cres.idx n) (cres.deg n)).proj d x = 0 := by
          apply grFree_ext
          intro j
          change (if 0 ≤ d - cres.deg n j then A.proj (d - cres.deg n j).toNat (grFreeToFinsupp x j) else 0) = 0
          have hlt : ¬(0 ≤ d - cres.deg n j) := by
            have := hdeg_ge n j; omega
          rw [if_neg hlt]
        rw [hx0, map_zero]
      let ψ : GrHom (grFreeMod A (cres.idx n) (cres.deg n)) (truncMod m N) :=
        { toLinearMap :=
            { toFun := fun x => ⟨φ.toLinearMap x, hmem x⟩
              map_add' := fun x y => Subtype.ext (map_add φ.toLinearMap x y)
              map_smul' := fun a x => Subtype.ext (map_smul φ.toLinearMap a x) }
          map_proj := fun d x => Subtype.ext (φ.map_proj d x) }
      exact ⟨ψ, grHom_ext (fun _ => rfl)⟩
    have hinj_hom : ∀ n {ψ₁ ψ₂ : GrHom (grFreeMod A (cres.idx n) (cres.deg n)) (truncMod m N)},
        (truncIncl m N).comp ψ₁ = (truncIncl m N).comp ψ₂ → ψ₁ = ψ₂ := by
      intro n ψ₁ ψ₂ heq
      apply grHom_ext
      intro x
      apply Subtype.ext
      exact congrArg (fun g : GrHom _ _ => g.toLinearMap x) heq
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with | _ φ =>
      induction y using Submodule.Quotient.induction_on with | _ ψ =>
      change Submodule.Quotient.mk (⟨(truncIncl m N).comp φ.1, _⟩ : cocycles cres N i) =
        Submodule.Quotient.mk (⟨(truncIncl m N).comp ψ.1, _⟩ : cocycles cres N i) at hxy
      rw [Submodule.Quotient.eq] at hxy ⊢
      cases i with
      | zero =>
        simp only [coboundaries, Submodule.mem_bot] at hxy ⊢
        apply Subtype.ext
        have h0 : (truncIncl m N).comp (φ.1 - ψ.1) = 0 := by
          rw [grHom_comp_sub]
          exact congrArg Subtype.val hxy
        exact hinj_hom 0 (h0.trans (grHom_ext (fun _ => (map_zero (truncIncl m N).toLinearMap).symm)))
      | succ n =>
        rcases hxy with ⟨η, hη⟩
        rcases hlift_hom n η with ⟨η', rfl⟩
        refine ⟨η', ?_⟩
        apply hinj_hom (n + 1)
        change (truncIncl m N).comp (η'.comp (cres.d n)) = (truncIncl m N).comp (φ.1 - ψ.1)
        rw [← grHom_comp_assoc, grHom_comp_sub]
        exact hη
    · intro y
      induction y using Submodule.Quotient.induction_on with | _ φ =>
      rcases hlift_hom i φ.1 with ⟨ψ, hψ⟩
      have hψ_coc : ψ ∈ cocycles cres (truncMod m N) i := by
        apply hinj_hom (i + 1)
        change (truncIncl m N).comp (ψ.comp (cres.d i)) = (truncIncl m N).comp 0
        rw [← grHom_comp_assoc, hψ]
        have h0 : φ.1.comp (cres.d i) = 0 := φ.2
        rw [h0]
        exact grHom_ext (fun _ => (map_zero (truncIncl m N).toLinearMap).symm)
      refine ⟨Submodule.Quotient.mk ⟨ψ, hψ_coc⟩, ?_⟩
      change Submodule.Quotient.mk (⟨(truncIncl m N).comp ψ, _⟩ : cocycles cres N i) =
        Submodule.Quotient.mk φ
      congr 1
      exact Subtype.ext hψ
  constructor
  · intro x y hxy
    apply hcm1.1
    apply hbij_cres.1
    have hx := congrArg (fun l : _ →ₗ[k] _ => l x) hnat
    have hy := congrArg (fun l : _ →ₗ[k] _ => l y) hnat
    simp only [LinearMap.coe_comp, Function.comp_apply] at hx hy
    rw [← hx, ← hy, hxy]
  · intro z
    rcases hbij_cres.2 (chainMapExt cm N i z) with ⟨w, hw⟩
    rcases hcm1.2 w with ⟨x, rfl⟩
    refine ⟨x, hcm2.1 ?_⟩
    have hx := congrArg (fun l : _ →ₗ[k] _ => l x) hnat
    simp only [LinearMap.coe_comp, Function.comp_apply] at hx
    rw [hx, hw]



/-! ### Parts 3 & 4: Degree-piece quotient, Horseshoe Lemma, and stabilization (Questions 1 & 2) -/

private theorem deg0_mul_eq {k : Type} [Field k] (A : PosGradedAlg k) (a b : A.R) :
    A.deg0 (a * b) = A.deg0 a * A.deg0 b := by
  let oneR : (residueMod A).M := (1 : k)
  have h := mul_smul a b oneR
  change A.deg0 (a * b) * (1 : k) = A.deg0 a * (A.deg0 b * 1) at h
  simpa using h

private theorem deg0_one_eq {k : Type} [Field k] (A : PosGradedAlg k) :
    A.deg0 1 = 1 := by
  have h := A.deg0_alg (1 : k)
  rw [map_one] at h
  exact h

private theorem deg0_of_pos_proj {k : Type} [Field k] (A : PosGradedAlg k)
    (p : ℕ) (hp : p ≠ 0) (a : A.R) (ha : A.proj p a = a) :
    A.deg0 a = 0 := by
  have h0a : A.proj 0 a = 0 := by rw [← ha, A.proj_orth 0 p a (Ne.symm hp)]
  have h := congrArg A.deg0 (A.alg_deg0 a)
  rw [A.deg0_alg, h0a, map_zero] at h
  exact h

/-- The degree-`m` homogeneous piece `M_m` viewed as a graded `A`-module concentrated in degree `m`
with trivial `A_{>0}`-action (`M_{≥ m} / M_{≥ m+1}`). -/
private def degPieceMod {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    GrMod A :=
  let modR : Module A.R (M.piece m) :=
    { smul := fun a x => (A.deg0 a) • x
      one_smul := fun x => by
        change (A.deg0 1) • x = x
        rw [deg0_one_eq, one_smul]
      mul_smul := fun a b x => by
        change (A.deg0 (a * b)) • x = (A.deg0 a) • ((A.deg0 b) • x)
        rw [deg0_mul_eq, mul_smul]
      smul_zero := fun a => smul_zero (A.deg0 a)
      smul_add := fun a x y => smul_add (A.deg0 a) x y
      add_smul := fun a b x => by
        change (A.deg0 (a + b)) • x = (A.deg0 a) • x + (A.deg0 b) • x
        rw [map_add, add_smul]
      zero_smul := fun x => by
        change (A.deg0 0) • x = 0
        rw [map_zero, zero_smul] }
  { M := M.piece m
    addCommGroup := inferInstance
    moduleR := modR
    moduleK := inferInstance
    isScalarTower :=
      { smul_assoc := fun r a x => by
          change (A.deg0 (r • a)) • x = r • ((A.deg0 a) • x)
          rw [map_smul, smul_eq_mul, mul_smul] }
    proj := fun d => if d = m then LinearMap.id else 0
    proj_idem := fun d x => by split_ifs <;> simp
    proj_orth := fun d e x hne => by
      split_ifs with hd he
      · exact absurd (hd.trans he.symm) hne
      · simp
      · simp
      · simp
    proj_supp_finite := fun x => by
      refine (Set.finite_singleton m).subset (fun d hd => ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hd ⊢
      by_contra hne
      simp [hne] at hd
    proj_sum := fun x s hs => by
      by_cases hx : x = 0
      · subst hx; simp
      · have hm : m ∈ s := hs m (by simpa using hx)
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd hm h
    proj_smul := fun p q a x ha hx => by
      by_cases hq : q = m
      · rw [hq]
        by_cases hp : p = 0
        · subst hp; simp
        · have hd0 := deg0_of_pos_proj A p hp a ha
          have hqp : m + (p : ℤ) ≠ m := by omega
          simp only [if_neg hqp, LinearMap.zero_apply]
          change (0 : M.piece m) = (A.deg0 a) • x
          rw [hd0, zero_smul]
      · simp only [if_neg hq, LinearMap.zero_apply] at hx
        subst hx
        change (if q + (p : ℤ) = m then LinearMap.id else (0 : M.piece m →ₗ[k] M.piece m))
          ((A.deg0 a) • (0 : M.piece m)) = (A.deg0 a) • (0 : M.piece m)
        rw [smul_zero, map_zero] }

/-- Canonical projection `M_{≥ m} → M_m` onto the degree-`m` quotient. -/
private def truncQuot {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    GrHom (truncMod m M) (degPieceMod m M) where
  toLinearMap :=
    { toFun := fun x => ⟨M.proj m x.1, LinearMap.mem_range.mpr ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add (M.proj m) x.1 y.1)
      map_smul' := fun a x => by
        apply Subtype.ext
        let xv : M.M := x.1
        change M.proj m (a • xv) = A.deg0 a • M.proj m xv
        have ha := A.proj_sum a (A.proj_supp_finite a).toFinset
          (fun p hp => (Set.Finite.mem_toFinset _).mpr hp)
        have hx := M.proj_sum xv (M.proj_supp_finite xv).toFinset
          (fun q hq => (Set.Finite.mem_toFinset _).mpr hq)
        conv_lhs => rw [← ha, ← hx, Finset.sum_smul, map_sum]
        have hterm : ∀ p ∈ (A.proj_supp_finite a).toFinset,
            M.proj m (A.proj p a • ∑ q ∈ (M.proj_supp_finite xv).toFinset, M.proj q xv) =
              if p = 0 then A.proj 0 a • M.proj m xv else 0 := by
          intro p _
          rw [Finset.smul_sum, map_sum]
          by_cases hp : p = 0
          · subst hp
            rw [if_pos rfl]
            have hqterm : ∀ q ∈ (M.proj_supp_finite xv).toFinset,
                M.proj m (A.proj 0 a • M.proj q xv) =
                  if q = m then A.proj 0 a • M.proj m xv else 0 := by
              intro q _
              have hsm := M.proj_smul 0 q (A.proj 0 a) (M.proj q xv) (A.proj_idem 0 a) (M.proj_idem q xv)
              by_cases hqm : q = m
              · subst hqm; rw [if_pos rfl]; simpa using hsm
              · rw [if_neg hqm, ← hsm, M.proj_orth m (q + (0 : ℕ)) _ (by omega)]
            rw [Finset.sum_congr rfl hqterm, Finset.sum_ite_eq']
            split_ifs with hmem
            · rfl
            · have hm0 : M.proj m xv = 0 := by
                by_contra hnz; exact hmem ((Set.Finite.mem_toFinset _).mpr hnz)
              simp [hm0]
          · rw [if_neg hp]
            refine Finset.sum_eq_zero (fun q _ => ?_)
            by_cases hqm : q < m
            · simp [xv, x.2 q hqm]
            · have hsm := M.proj_smul p q (A.proj p a) (M.proj q xv) (A.proj_idem p a) (M.proj_idem q xv)
              rw [← hsm, M.proj_orth m (q + (p : ℤ)) _ (by omega)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have h0eq : A.proj 0 a • M.proj m xv = A.deg0 a • M.proj m xv := by
          rw [← A.alg_deg0, algebraMap_smul]
        split_ifs with h0a
        · exact h0eq
        · have ha0 : A.proj 0 a = 0 := by
            by_contra hnz; exact h0a ((Set.Finite.mem_toFinset _).mpr hnz)
          rw [← h0eq, ha0, zero_smul] }
  map_proj d x := by
    apply Subtype.ext
    change ((if d = m then LinearMap.id else (0 : M.piece m →ₗ[k] M.piece m))
      ⟨M.proj m x.1, _⟩ : M.piece m).1 = M.proj m (M.proj d x.1)
    by_cases hdm : d = m
    · subst hdm; simp [M.proj_idem]
    · simp [if_neg hdm, M.proj_orth m d x.1 (Ne.symm hdm)]

private theorem truncStep_inj {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    Function.Injective (truncStep m M).toLinearMap := fun _ _ h =>
  Subtype.ext (congrArg (fun z : (truncMod m M).M => z.1) h)

private theorem truncQuot_surj {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A) :
    Function.Surjective (truncQuot m M).toLinearMap := by
  rintro ⟨y, ⟨z, rfl⟩⟩
  refine ⟨⟨M.proj m z, fun d hd => M.proj_orth d m z (by omega)⟩, ?_⟩
  apply Subtype.ext
  exact M.proj_idem m z

private theorem trunc_ses_exact {k : Type} [Field k] {A : PosGradedAlg k} (m : ℤ) (M : GrMod A)
    (x : (truncMod m M).M) :
    (truncQuot m M).toLinearMap x = 0 ↔ ∃ y, (truncStep m M).toLinearMap y = x := by
  constructor
  · intro hx
    have hxm : M.proj m x.1 = 0 := congrArg Subtype.val hx
    refine ⟨⟨x.1, fun d hd => ?_⟩, Subtype.ext rfl⟩
    by_cases hdm : d = m
    · subst hdm; exact hxm
    · exact x.2 d (by omega)
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    exact y.2 m (by omega)

/-- Direct-sum resolution of `degPieceMod m M` from a basis of `M.piece m` and a resolution `resK`
of `shiftMod (-m) (residueMod A)`. -/
private noncomputable def finSumProjCoord {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j : Fin r) :
    GrHom (grFreeMod A (Fin r × resK.idx n) (fun p => resK.deg n p.2))
      (grFreeMod A (resK.idx n) (resK.deg n)) :=
  grFreeLift (fun p => if p.1 = j then grFreeSingle p.2 (1 : A.R) else 0) (fun p => by
    split_ifs
    · exact grFree_proj_single_one A _ _ p.2
    · simp)

private noncomputable def finSumInjCoord {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j : Fin r) :
    GrHom (grFreeMod A (resK.idx n) (resK.deg n))
      (grFreeMod A (Fin r × resK.idx n) (fun p => resK.deg n p.2)) :=
  grFreeLift (fun u => grFreeSingle (j, u) (1 : A.R)) (fun u => grFree_proj_single_one A _ _ (j, u))

private theorem finSumProjCoord_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j : Fin r) (p : Fin r × resK.idx n) :
    (finSumProjCoord r resK n j).toLinearMap (grFreeSingle p 1) =
      if p.1 = j then grFreeSingle p.2 (1 : A.R) else 0 :=
  grFreeLift_single_one _ _ p

private theorem finSumInjCoord_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j : Fin r) (u : resK.idx n) :
    (finSumInjCoord r resK n j).toLinearMap (grFreeSingle u 1) = grFreeSingle (j, u) (1 : A.R) :=
  grFreeLift_single_one _ _ u

private theorem finSumProj_comp_inj {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j j' : Fin r) (z : (grFreeMod A (resK.idx n) (resK.deg n)).M) :
    (finSumProjCoord r resK n j).toLinearMap ((finSumInjCoord r resK n j').toLinearMap z) =
      if j' = j then z else 0 := by
  have h1 : (finSumProjCoord r resK n j).comp (finSumInjCoord r resK n j') =
      if j' = j then GrHom.id _ else 0 := by
    apply grFreeHom_ext; intro u
    change (finSumProjCoord r resK n j).toLinearMap ((finSumInjCoord r resK n j').toLinearMap (grFreeSingle u 1)) = _
    rw [finSumInjCoord_single_one, finSumProjCoord_single_one]
    split_ifs <;> rfl
  have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap z) h1
  split_ifs at h2 ⊢ <;> exact h2

private theorem finSumDecomp {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ)
    (z : (grFreeMod A (Fin r × resK.idx n) (fun p => resK.deg n p.2)).M) :
    ∑ j : Fin r, (finSumInjCoord r resK n j).toLinearMap ((finSumProjCoord r resK n j).toLinearMap z) = z := by
  have hsum : (∑ j : Fin r, (finSumInjCoord r resK n j).comp (finSumProjCoord r resK n j)) = GrHom.id _ := by
    apply grFreeHom_ext; intro p
    have h1 : (∑ j : Fin r, (finSumInjCoord r resK n j).comp (finSumProjCoord r resK n j)).toLinearMap (grFreeSingle p 1) =
        ∑ j : Fin r, (finSumInjCoord r resK n j).toLinearMap ((finSumProjCoord r resK n j).toLinearMap (grFreeSingle p 1)) := by
      induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change ((finSumInjCoord r resK n a).comp (finSumProjCoord r resK n a)).toLinearMap (grFreeSingle p 1) +
          (∑ j ∈ s, (finSumInjCoord r resK n j).comp (finSumProjCoord r resK n j)).toLinearMap (grFreeSingle p 1) = _
        rw [ih]; rfl
    rw [h1, Finset.sum_eq_single p.1]
    · rw [finSumProjCoord_single_one, if_pos rfl, finSumInjCoord_single_one]; rfl
    · intro j _ hj; rw [finSumProjCoord_single_one, if_neg (Ne.symm hj), map_zero]
    · intro h; exact absurd (Finset.mem_univ p.1) h
  have h2 : (∑ j : Fin r, (finSumInjCoord r resK n j).comp (finSumProjCoord r resK n j)).toLinearMap z =
      ∑ j : Fin r, (finSumInjCoord r resK n j).toLinearMap ((finSumProjCoord r resK n j).toLinearMap z) := by
    clear hsum
    induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change ((finSumInjCoord r resK n a).comp (finSumProjCoord r resK n a)).toLinearMap z +
        (∑ j ∈ s, (finSumInjCoord r resK n j).comp (finSumProjCoord r resK n j)).toLinearMap z = _
      rw [ih]; rfl
  rw [← h2, hsum]; rfl

private noncomputable def finSumD {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) :
    GrHom (grFreeMod A (Fin r × resK.idx (n + 1)) (fun p => resK.deg (n + 1) p.2))
      (grFreeMod A (Fin r × resK.idx n) (fun p => resK.deg n p.2)) :=
  grFreeLift (fun p => (finSumInjCoord r resK n p.1).toLinearMap ((resK.d n).toLinearMap (grFreeSingle p.2 1)))
    (fun p => by rw [(finSumInjCoord r resK n p.1).map_proj, (resK.d n).map_proj, grFree_proj_single_one])

private theorem finSumD_comp_inj {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j : Fin r) :
    (finSumD r resK n).comp (finSumInjCoord r resK (n + 1) j) =
      (finSumInjCoord r resK n j).comp (resK.d n) := by
  apply grFreeHom_ext; intro u
  change (finSumD r resK n).toLinearMap ((finSumInjCoord r resK (n + 1) j).toLinearMap (grFreeSingle u 1)) =
    (finSumInjCoord r resK n j).toLinearMap ((resK.d n).toLinearMap (grFreeSingle u 1))
  rw [finSumInjCoord_single_one]
  exact grFreeLift_single_one _ _ (j, u)

private theorem finSumProj_comp_d {k : Type} [Field k] {A : PosGradedAlg k}
    (r : ℕ) {M' : GrMod A} (resK : GrFreeRes M') (n : ℕ) (j : Fin r) :
    (finSumProjCoord r resK n j).comp (finSumD r resK n) =
      (resK.d n).comp (finSumProjCoord r resK (n + 1) j) := by
  apply grFreeHom_ext; intro p
  change (finSumProjCoord r resK n j).toLinearMap ((finSumD r resK n).toLinearMap (grFreeSingle p 1)) =
    (resK.d n).toLinearMap ((finSumProjCoord r resK (n + 1) j).toLinearMap (grFreeSingle p 1))
  have hd : (finSumD r resK n).toLinearMap (grFreeSingle p 1) =
      (finSumInjCoord r resK n p.1).toLinearMap ((resK.d n).toLinearMap (grFreeSingle p.2 1)) :=
    grFreeLift_single_one _ _ p
  rw [hd, finSumProjCoord_single_one, finSumProj_comp_inj]
  split_ifs <;> simp

private noncomputable def finSumResOfPiece {k : Type} [Field k] {A : PosGradedAlg k}
    (m : ℤ) (M : GrMod A) [Module.Finite k (M.piece m)]
    (resK : GrFreeRes (shiftMod (-m) (residueMod A))) :
    GrFreeRes (degPieceMod m M) :=
  let b := Module.finBasis k (M.piece m)
  let toK : (shiftMod (-m) (residueMod A)).M → k := fun z => z
  let fromK : k → (shiftMod (-m) (residueMod A)).M := fun z => z
  let toPiece : (degPieceMod m M).M →ₗ[k] M.piece m := LinearMap.id
  have haug_homog : ∀ p : Fin (Module.finrank k (M.piece m)) × resK.idx 0,
      (degPieceMod m M).proj (resK.deg 0 p.2) (toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) • b p.1) =
        toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) • b p.1 := by
    intro p
    change (if resK.deg 0 p.2 = m then LinearMap.id else (0 : M.piece m →ₗ[k] M.piece m))
      (toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) • b p.1) = _
    by_cases hdm : resK.deg 0 p.2 = m
    · rw [if_pos hdm]; rfl
    · rw [if_neg hdm, LinearMap.zero_apply]
      have h0 : resK.aug.toLinearMap (grFreeSingle p.2 1) = 0 := by
        have h1 := resK.aug.map_proj (resK.deg 0 p.2) (grFreeSingle p.2 1)
        rw [grFree_proj_single_one] at h1
        rw [← h1]
        change (if resK.deg 0 p.2 + (-m) = 0 then LinearMap.id else (0 : k →ₗ[k] k)) _ = 0
        rw [if_neg (by omega)]; rfl
      have h0' : toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) = 0 := h0
      rw [h0', zero_smul]
  let augQ : GrHom (grFreeMod A (Fin (Module.finrank k (M.piece m)) × resK.idx 0) (fun p => resK.deg 0 p.2))
      (degPieceMod m M) :=
    grFreeLift (fun p => toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) • b p.1) haug_homog
  have haugQ_single : ∀ p, augQ.toLinearMap (grFreeSingle p 1) =
      toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) • b p.1 :=
    grFreeLift_single_one _ _
  { idx := fun n => Fin (Module.finrank k (M.piece m)) × resK.idx n
    deg := fun n p => resK.deg n p.2
    d := fun n => finSumD (Module.finrank k (M.piece m)) resK n
    aug := augQ
    aug_surj := by
      intro x
      have hsurj := fun j : Fin (Module.finrank k (M.piece m)) => resK.aug_surj (fromK (b.repr (toPiece x) j))
      refine ⟨∑ j : Fin (Module.finrank k (M.piece m)),
        (finSumInjCoord (Module.finrank k (M.piece m)) resK 0 j).toLinearMap (Classical.choose (hsurj j)), ?_⟩
      rw [map_sum]
      conv_rhs => change toPiece x; rw [← b.sum_repr (toPiece x)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hcomp : ∀ y : (grFreeMod A (resK.idx 0) (resK.deg 0)).M,
          toPiece (augQ.toLinearMap ((finSumInjCoord (Module.finrank k (M.piece m)) resK 0 j).toLinearMap y)) =
            toK (resK.aug.toLinearMap y) • b j := by
        intro y
        induction y using Finsupp.induction_linear with
        | zero =>
          change toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap 0)) =
            toK (resK.aug.toLinearMap 0) • b j
          rw [map_zero, map_zero, map_zero, map_zero]
          change (0 : M.piece m) = (0 : k) • b j
          rw [zero_smul]
        | add u v hu hv =>
          let u' : (grFreeMod A (resK.idx 0) (resK.deg 0)).M := u
          let v' : (grFreeMod A (resK.idx 0) (resK.deg 0)).M := v
          change toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap (u' + v'))) =
            toK (resK.aug.toLinearMap (u' + v')) • b j
          rw [map_add, map_add, map_add, map_add]
          change toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap u')) +
              toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap v')) =
            (toK (resK.aug.toLinearMap u') + toK (resK.aug.toLinearMap v')) • b j
          rw [add_smul, hu, hv]
        | single u a =>
          change toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap (grFreeSingle u a))) =
            toK (resK.aug.toLinearMap (grFreeSingle u a)) • b j
          rw [← grFree_smul_single a u, map_smul (finSumInjCoord _ resK 0 j).toLinearMap,
            map_smul augQ.toLinearMap, map_smul resK.aug.toLinearMap]
          change (A.deg0 a) • toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap (grFreeSingle u 1))) =
            (A.deg0 a * toK (resK.aug.toLinearMap (grFreeSingle u 1))) • b j
          rw [finSumInjCoord_single_one, haugQ_single, mul_smul]
          rfl
      change toPiece (augQ.toLinearMap ((finSumInjCoord _ resK 0 j).toLinearMap (Classical.choose (hsurj j)))) = _
      rw [hcomp, Classical.choose_spec (hsurj j)]
    exact_zero := by
      intro x
      have hproj_aug : ∀ j : Fin (Module.finrank k (M.piece m)),
          b.repr (toPiece (augQ.toLinearMap x)) j =
            toK (resK.aug.toLinearMap ((finSumProjCoord (Module.finrank k (M.piece m)) resK 0 j).toLinearMap x)) := by
        intro j
        induction x using Finsupp.induction_linear with
        | zero =>
          change b.repr (toPiece (augQ.toLinearMap 0)) j =
            toK (resK.aug.toLinearMap ((finSumProjCoord _ resK 0 j).toLinearMap 0))
          rw [map_zero, map_zero, map_zero, map_zero, map_zero]; rfl
        | add u v hu hv =>
          let u' : (grFreeMod A (Fin (Module.finrank k (M.piece m)) × resK.idx 0) (fun p => resK.deg 0 p.2)).M := u
          let v' : (grFreeMod A (Fin (Module.finrank k (M.piece m)) × resK.idx 0) (fun p => resK.deg 0 p.2)).M := v
          change b.repr (toPiece (augQ.toLinearMap (u' + v'))) j =
            toK (resK.aug.toLinearMap ((finSumProjCoord _ resK 0 j).toLinearMap (u' + v')))
          rw [map_add, map_add, map_add, map_add, map_add, Finsupp.add_apply]
          change b.repr (toPiece (augQ.toLinearMap u')) j + b.repr (toPiece (augQ.toLinearMap v')) j =
            toK (resK.aug.toLinearMap ((finSumProjCoord _ resK 0 j).toLinearMap u')) +
              toK (resK.aug.toLinearMap ((finSumProjCoord _ resK 0 j).toLinearMap v'))
          rw [hu, hv]
        | single p a =>
          change b.repr (toPiece (augQ.toLinearMap (grFreeSingle p a))) j =
            toK (resK.aug.toLinearMap ((finSumProjCoord _ resK 0 j).toLinearMap (grFreeSingle p a)))
          rw [← grFree_smul_single a p, map_smul augQ.toLinearMap,
            map_smul (finSumProjCoord _ resK 0 j).toLinearMap, map_smul resK.aug.toLinearMap,
            haugQ_single, finSumProjCoord_single_one]
          change b.repr (A.deg0 a • (toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) • b p.1)) j =
            A.deg0 a * toK (resK.aug.toLinearMap (if p.1 = j then grFreeSingle p.2 1 else 0))
          rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, b.repr_self,
            Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
          split_ifs with hpj
          · simp
          · rw [map_zero]
            change A.deg0 a * (toK (resK.aug.toLinearMap (grFreeSingle p.2 1)) * 0) = A.deg0 a * 0
            rw [mul_zero]
      constructor
      · intro hx
        have hxj : ∀ j : Fin (Module.finrank k (M.piece m)),
            ∃ yj, (resK.d 0).toLinearMap yj = (finSumProjCoord (Module.finrank k (M.piece m)) resK 0 j).toLinearMap x := by
          intro j
          apply (resK.exact_zero _).mp
          have h1 := hproj_aug j
          rw [hx, map_zero, map_zero, Finsupp.zero_apply] at h1
          exact h1.symm
        refine ⟨∑ j : Fin (Module.finrank k (M.piece m)),
          (finSumInjCoord (Module.finrank k (M.piece m)) resK 1 j).toLinearMap (Classical.choose (hxj j)), ?_⟩
        conv_rhs => rw [← finSumDecomp (Module.finrank k (M.piece m)) resK 0 x]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hcomm := congrArg (fun g : GrHom _ _ => g.toLinearMap (Classical.choose (hxj j)))
          (finSumD_comp_inj (Module.finrank k (M.piece m)) resK 0 j)
        change (finSumD _ resK 0).toLinearMap ((finSumInjCoord _ resK 1 j).toLinearMap (Classical.choose (hxj j))) =
          (finSumInjCoord _ resK 0 j).toLinearMap ((resK.d 0).toLinearMap (Classical.choose (hxj j))) at hcomm
        rw [hcomm, Classical.choose_spec (hxj j)]
      · rintro ⟨y, rfl⟩
        apply b.repr.injective
        ext j
        change b.repr (toPiece (augQ.toLinearMap ((finSumD _ resK 0).toLinearMap y))) j = b.repr (0 : M.piece m) j
        rw [map_zero, Finsupp.zero_apply]
        rw [hproj_aug j]
        have hcomm := congrArg (fun g : GrHom _ _ => g.toLinearMap y)
          (finSumProj_comp_d (Module.finrank k (M.piece m)) resK 0 j)
        change (finSumProjCoord _ resK 0 j).toLinearMap ((finSumD _ resK 0).toLinearMap y) =
          (resK.d 0).toLinearMap ((finSumProjCoord _ resK 1 j).toLinearMap y) at hcomm
        rw [hcomm, grFreeRes_aug_comp_d0]
        rfl
    exact_succ := by
      intro n x
      constructor
      · intro hx
        have hxj : ∀ j : Fin (Module.finrank k (M.piece m)),
            ∃ yj, (resK.d (n + 1)).toLinearMap yj =
              (finSumProjCoord (Module.finrank k (M.piece m)) resK (n + 1) j).toLinearMap x := by
          intro j
          apply (resK.exact_succ n _).mp
          have hcomm := congrArg (fun g : GrHom _ _ => g.toLinearMap x)
            (finSumProj_comp_d (Module.finrank k (M.piece m)) resK n j)
          change (finSumProjCoord _ resK n j).toLinearMap ((finSumD _ resK n).toLinearMap x) =
            (resK.d n).toLinearMap ((finSumProjCoord _ resK (n + 1) j).toLinearMap x) at hcomm
          rw [← hcomm, hx, map_zero]
        refine ⟨∑ j : Fin (Module.finrank k (M.piece m)),
          (finSumInjCoord (Module.finrank k (M.piece m)) resK (n + 2) j).toLinearMap (Classical.choose (hxj j)), ?_⟩
        conv_rhs => rw [← finSumDecomp (Module.finrank k (M.piece m)) resK (n + 1) x]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hcomm := congrArg (fun g : GrHom _ _ => g.toLinearMap (Classical.choose (hxj j)))
          (finSumD_comp_inj (Module.finrank k (M.piece m)) resK (n + 1) j)
        change (finSumD _ resK (n + 1)).toLinearMap ((finSumInjCoord _ resK (n + 2) j).toLinearMap (Classical.choose (hxj j))) =
          (finSumInjCoord _ resK (n + 1) j).toLinearMap ((resK.d (n + 1)).toLinearMap (Classical.choose (hxj j))) at hcomm
        rw [hcomm, Classical.choose_spec (hxj j)]
      · rintro ⟨y, rfl⟩
        rw [← finSumDecomp (Module.finrank k (M.piece m)) resK n
          ((finSumD (Module.finrank k (M.piece m)) resK n).toLinearMap
            ((finSumD (Module.finrank k (M.piece m)) resK (n + 1)).toLinearMap y))]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((finSumD _ resK (n + 1)).toLinearMap y))
          (finSumProj_comp_d (Module.finrank k (M.piece m)) resK n j)
        have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap y)
          (finSumProj_comp_d (Module.finrank k (M.piece m)) resK (n + 1) j)
        change (finSumProjCoord _ resK n j).toLinearMap ((finSumD _ resK n).toLinearMap ((finSumD _ resK (n + 1)).toLinearMap y)) =
          (resK.d n).toLinearMap ((finSumProjCoord _ resK (n + 1) j).toLinearMap ((finSumD _ resK (n + 1)).toLinearMap y)) at h1
        change (finSumProjCoord _ resK (n + 1) j).toLinearMap ((finSumD _ resK (n + 1)).toLinearMap y) =
          (resK.d (n + 1)).toLinearMap ((finSumProjCoord _ resK (n + 2) j).toLinearMap y) at h2
        rw [h1, h2, grFreeRes_d_comp_d, map_zero] }

/-- If `Ext^q(k(-m), N) = 0`, then `Ext^q(M_m, N) = 0` for any finite-dimensional `M_m`. -/
private theorem finSumResOfPiece_ext_subsingleton {k : Type} [Field k] {A : PosGradedAlg k}
    (m : ℤ) (M N : GrMod A) [Module.Finite k (M.piece m)]
    (resK : GrFreeRes (shiftMod (-m) (residueMod A))) (q : ℕ)
    (hvan : Subsingleton (GrExtOfRes resK N q)) :
    Subsingleton (GrExtOfRes (finSumResOfPiece m M resK) N q) := by
  let r := Module.finrank k (M.piece m)
  refine Subsingleton.intro (fun x y => ?_)
  suffices hzero : ∀ z : GrExtOfRes (finSumResOfPiece m M resK) N q, z = 0 by rw [hzero x, hzero y]
  intro z
  induction z using Submodule.Quotient.induction_on with | _ φ =>
  rcases φ with ⟨φ, hφ⟩
  let φ' : GrHom (grFreeMod A (Fin r × resK.idx q) (fun p => resK.deg q p.2)) N := φ
  have hφ_coc : ∀ j : Fin r, φ'.comp (finSumInjCoord r resK q j) ∈ cocycles resK N q := by
    intro j
    change (φ'.comp (finSumInjCoord r resK q j)).comp (resK.d q) = 0
    rw [grHom_comp_assoc, ← finSumD_comp_inj r resK q j, ← grHom_comp_assoc]
    have h0 : φ'.comp (finSumD r resK q) = 0 := hφ
    rw [h0]
    exact grHom_ext (fun _ => rfl)
  change Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles (finSumResOfPiece m M resK) N q) = Submodule.Quotient.mk 0
  rw [Submodule.Quotient.eq, sub_zero]
  cases q with
  | zero =>
    simp only [coboundaries, Submodule.mem_bot]
    apply Subtype.ext
    apply grFreeHom_ext
    rintro ⟨j, u⟩
    have hj0 : (Submodule.Quotient.mk (⟨φ'.comp (finSumInjCoord r resK 0 j), hφ_coc j⟩ : cocycles resK N 0) : GrExtOfRes resK N 0) =
        Submodule.Quotient.mk 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.eq, sub_zero] at hj0
    simp only [coboundaries, Submodule.mem_bot] at hj0
    have hj0' : φ'.comp (finSumInjCoord r resK 0 j) = 0 := congrArg Subtype.val hj0
    have hval := congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle u 1)) hj0'
    change φ'.toLinearMap ((finSumInjCoord r resK 0 j).toLinearMap (grFreeSingle u 1)) = 0 at hval
    rw [finSumInjCoord_single_one] at hval
    exact hval
  | succ n =>
    have hcob : ∀ j : Fin r, ∃ ψj : GrHom (grFreeMod A (resK.idx n) (resK.deg n)) N,
        ψj.comp (resK.d n) = φ'.comp (finSumInjCoord r resK (n + 1) j) := by
      intro j
      have hj0 : (Submodule.Quotient.mk (⟨φ'.comp (finSumInjCoord r resK (n + 1) j), hφ_coc j⟩ : cocycles resK N (n + 1)) : GrExtOfRes resK N (n + 1)) =
          Submodule.Quotient.mk 0 := Subsingleton.elim _ _
      rw [Submodule.Quotient.eq, sub_zero] at hj0
      rcases hj0 with ⟨ψj, hψj⟩
      exact ⟨ψj, hψj⟩
    let ψ : GrHom (grFreeMod A (Fin r × resK.idx n) (fun p => resK.deg n p.2)) N :=
      grFreeLift (fun p => (Classical.choose (hcob p.1)).toLinearMap (grFreeSingle p.2 1))
        (fun p => by
          rw [(Classical.choose (hcob p.1)).map_proj, grFree_proj_single_one])
    have hψ_single : ∀ p, ψ.toLinearMap (grFreeSingle p 1) =
        (Classical.choose (hcob p.1)).toLinearMap (grFreeSingle p.2 1) :=
      grFreeLift_single_one _ _
    refine ⟨ψ, ?_⟩
    apply grFreeHom_ext
    rintro ⟨j, u⟩
    have hψj : ψ.comp (finSumInjCoord r resK n j) = Classical.choose (hcob j) := by
      apply grFreeHom_ext; intro v
      change ψ.toLinearMap ((finSumInjCoord r resK n j).toLinearMap (grFreeSingle v 1)) =
        (Classical.choose (hcob j)).toLinearMap (grFreeSingle v 1)
      rw [finSumInjCoord_single_one, hψ_single]
    have h1 : (ψ.comp (finSumD r resK n)).comp (finSumInjCoord r resK (n + 1) j) =
        φ'.comp (finSumInjCoord r resK (n + 1) j) := by
      rw [grHom_comp_assoc, finSumD_comp_inj r resK n j, ← grHom_comp_assoc, hψj]
      exact Classical.choose_spec (hcob j)
    have hval := congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle u 1)) h1
    change (ψ.comp (finSumD r resK n)).toLinearMap ((finSumInjCoord r resK (n + 1) j).toLinearMap (grFreeSingle u 1)) =
      φ'.toLinearMap ((finSumInjCoord r resK (n + 1) j).toLinearMap (grFreeSingle u 1)) at hval
    rw [finSumInjCoord_single_one] at hval
    exact hval

/-- Direct-sum embeddings and projections for `grFreeMod A (I ⊕ J) (Sum.elim dI dJ)`. -/
private noncomputable def grFreeInl {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    GrHom (grFreeMod A I dI) (grFreeMod A (I ⊕ J) (Sum.elim dI dJ)) :=
  grFreeLift (fun i => grFreeSingle (Sum.inl i) (1 : A.R))
    (fun i => grFree_proj_single_one A _ _ (Sum.inl i))

private noncomputable def grFreeInr {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    GrHom (grFreeMod A J dJ) (grFreeMod A (I ⊕ J) (Sum.elim dI dJ)) :=
  grFreeLift (fun j => grFreeSingle (Sum.inr j) (1 : A.R))
    (fun j => grFree_proj_single_one A _ _ (Sum.inr j))

private noncomputable def grFreePrl {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    GrHom (grFreeMod A (I ⊕ J) (Sum.elim dI dJ)) (grFreeMod A I dI) :=
  grFreeLift (Sum.elim (fun i => grFreeSingle i (1 : A.R)) (fun _ => 0)) (fun p => by
    cases p with
    | inl i => exact grFree_proj_single_one A _ _ i
    | inr _ => simp)

private noncomputable def grFreePrr {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    GrHom (grFreeMod A (I ⊕ J) (Sum.elim dI dJ)) (grFreeMod A J dJ) :=
  grFreeLift (Sum.elim (fun _ => 0) (fun j => grFreeSingle j (1 : A.R))) (fun p => by
    cases p with
    | inl _ => simp
    | inr j => exact grFree_proj_single_one A _ _ j)

private theorem grFreeInl_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) (i : I) :
    (grFreeInl (A := A) I J dI dJ).toLinearMap (grFreeSingle i 1) = grFreeSingle (Sum.inl i) (1 : A.R) :=
  grFreeLift_single_one _ _ i

private theorem grFreeInr_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) (j : J) :
    (grFreeInr (A := A) I J dI dJ).toLinearMap (grFreeSingle j 1) = grFreeSingle (Sum.inr j) (1 : A.R) :=
  grFreeLift_single_one _ _ j

private theorem grFreePrl_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) (p : I ⊕ J) :
    (grFreePrl (A := A) I J dI dJ).toLinearMap (grFreeSingle p 1) =
      Sum.elim (fun i => grFreeSingle i (1 : A.R)) (fun _ => 0) p :=
  grFreeLift_single_one _ _ p

private theorem grFreePrr_single_one {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) (p : I ⊕ J) :
    (grFreePrr (A := A) I J dI dJ).toLinearMap (grFreeSingle p 1) =
      Sum.elim (fun _ => 0) (fun j => grFreeSingle j (1 : A.R)) p :=
  grFreeLift_single_one _ _ p

private theorem grFree_prl_inl {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    (grFreePrl (A := A) I J dI dJ).comp (grFreeInl I J dI dJ) = GrHom.id _ := by
  apply grFreeHom_ext; intro i
  change (grFreePrl I J dI dJ).toLinearMap ((grFreeInl I J dI dJ).toLinearMap (grFreeSingle i 1)) =
    grFreeSingle i 1
  rw [grFreeInl_single_one, grFreePrl_single_one]; rfl

private theorem grFree_prr_inr {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    (grFreePrr (A := A) I J dI dJ).comp (grFreeInr I J dI dJ) = GrHom.id _ := by
  apply grFreeHom_ext; intro j
  change (grFreePrr I J dI dJ).toLinearMap ((grFreeInr I J dI dJ).toLinearMap (grFreeSingle j 1)) =
    grFreeSingle j 1
  rw [grFreeInr_single_one, grFreePrr_single_one]; rfl

private theorem grFree_prl_inr {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    (grFreePrl (A := A) I J dI dJ).comp (grFreeInr I J dI dJ) = 0 := by
  apply grFreeHom_ext; intro j
  change (grFreePrl I J dI dJ).toLinearMap ((grFreeInr I J dI dJ).toLinearMap (grFreeSingle j 1)) = 0
  rw [grFreeInr_single_one, grFreePrl_single_one]; rfl

private theorem grFree_prr_inl {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    (grFreePrr (A := A) I J dI dJ).comp (grFreeInl I J dI dJ) = 0 := by
  apply grFreeHom_ext; intro i
  change (grFreePrr I J dI dJ).toLinearMap ((grFreeInl I J dI dJ).toLinearMap (grFreeSingle i 1)) = 0
  rw [grFreeInl_single_one, grFreePrr_single_one]; rfl

private theorem grFree_split_id {k : Type} [Field k] {A : PosGradedAlg k}
    (I J : Type) (dI : I → ℤ) (dJ : J → ℤ) :
    (grFreeInl (A := A) I J dI dJ).comp (grFreePrl I J dI dJ) +
      (grFreeInr I J dI dJ).comp (grFreePrr I J dI dJ) = GrHom.id _ := by
  apply grFreeHom_ext; rintro (i | j)
  · change (grFreeInl I J dI dJ).toLinearMap ((grFreePrl I J dI dJ).toLinearMap (grFreeSingle (Sum.inl i) 1)) +
      (grFreeInr I J dI dJ).toLinearMap ((grFreePrr I J dI dJ).toLinearMap (grFreeSingle (Sum.inl i) 1)) =
      grFreeSingle (Sum.inl i) 1
    rw [grFreePrl_single_one, grFreePrr_single_one]
    change (grFreeInl I J dI dJ).toLinearMap (grFreeSingle i 1) + (grFreeInr I J dI dJ).toLinearMap 0 = _
    rw [grFreeInl_single_one, map_zero, add_zero]
  · change (grFreeInl I J dI dJ).toLinearMap ((grFreePrl I J dI dJ).toLinearMap (grFreeSingle (Sum.inr j) 1)) +
      (grFreeInr I J dI dJ).toLinearMap ((grFreePrr I J dI dJ).toLinearMap (grFreeSingle (Sum.inr j) 1)) =
      grFreeSingle (Sum.inr j) 1
    rw [grFreePrl_single_one, grFreePrr_single_one]
    change (grFreeInl I J dI dJ).toLinearMap 0 + (grFreeInr I J dI dJ).toLinearMap (grFreeSingle j 1) = _
    rw [grFreeInr_single_one, map_zero, zero_add]

/-- Partial data for the Horseshoe Lemma upper-triangular off-diagonal maps `τ_n : F''_{n+1} → F'_n`. -/
private structure PartialHorseshoe {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} (ι : GrHom M' M) (res' : GrFreeRes M') (res'' : GrFreeRes M'')
    (σ0 : GrHom (grFreeMod A (res''.idx 0) (res''.deg 0)) M) (n : ℕ) where
  τ : ∀ m, m ≤ n → GrHom (grFreeMod A (res''.idx (m + 1)) (res''.deg (m + 1)))
    (grFreeMod A (res'.idx m) (res'.deg m))
  h0 : (ι.comp res'.aug).comp (τ 0 (Nat.zero_le n)) = -(σ0.comp (res''.d 0))
  hsucc : ∀ m (hm : m + 1 ≤ n),
    (res'.d m).comp (τ (m + 1) hm) = -((τ m (Nat.le_of_succ_le hm)).comp (res''.d (m + 1)))

private noncomputable def stepPartialHorseshoe {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} (hι_inj : Function.Injective ι.toLinearMap)
    (res' : GrFreeRes M') (res'' : GrFreeRes M'')
    (σ0 : GrHom (grFreeMod A (res''.idx 0) (res''.deg 0)) M)
    (n : ℕ) (prev : PartialHorseshoe ι res' res'' σ0 n) :
    PartialHorseshoe ι res' res'' σ0 (n + 1) :=
  let τnext := liftFreeMap (res'.d n) (-((prev.τ n le_rfl).comp (res''.d (n + 1)))) (fun x => by
    cases n with
    | zero =>
      apply (res'.exact_zero _).mp
      apply hι_inj
      rw [map_zero]
      have h0 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res''.d 1).toLinearMap x)) prev.h0
      change ι.toLinearMap (res'.aug.toLinearMap ((prev.τ 0 le_rfl).toLinearMap ((res''.d 1).toLinearMap x))) =
        -(σ0.toLinearMap ((res''.d 0).toLinearMap ((res''.d 1).toLinearMap x))) at h0
      rw [grFreeRes_d_comp_d, map_zero, neg_zero] at h0
      change ι.toLinearMap (res'.aug.toLinearMap (-((prev.τ 0 le_rfl).toLinearMap ((res''.d 1).toLinearMap x)))) = 0
      rw [map_neg, map_neg, h0, neg_zero]
    | succ m =>
      apply (res'.exact_succ m _).mp
      have hm := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res''.d (m + 2)).toLinearMap x))
        (prev.hsucc m le_rfl)
      change (res'.d m).toLinearMap ((prev.τ (m + 1) le_rfl).toLinearMap ((res''.d (m + 2)).toLinearMap x)) =
        -((prev.τ m (Nat.le_succ m)).toLinearMap ((res''.d (m + 1)).toLinearMap ((res''.d (m + 2)).toLinearMap x))) at hm
      rw [grFreeRes_d_comp_d, map_zero, neg_zero] at hm
      change (res'.d m).toLinearMap (-((prev.τ (m + 1) le_rfl).toLinearMap ((res''.d (m + 2)).toLinearMap x))) = 0
      rw [map_neg, hm, neg_zero])
  { τ := fun m hm =>
      if hle : m ≤ n then prev.τ m hle
      else
        have heq : n + 1 = m := by omega
        heq ▸ τnext.1
    h0 := by simp only [Nat.zero_le, dite_true]; exact prev.h0
    hsucc := fun m hm => by
      by_cases hle : m + 1 ≤ n
      · have hle' : m ≤ n := Nat.le_of_succ_le hle
        simp only [hle, hle', dite_true]; exact prev.hsucc m hle
      · have heq : m = n := by omega
        cases heq
        simp only [Nat.not_succ_le_self, dite_false, le_refl, dite_true]
        exact τnext.2 }

private noncomputable def buildPartialHorseshoe {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    (hι_inj : Function.Injective ι.toLinearMap)
    (h_exact : ∀ x, π.toLinearMap x = 0 ↔ ∃ y, ι.toLinearMap y = x)
    (res' : GrFreeRes M') (res'' : GrFreeRes M'')
    (σ0 : GrHom (grFreeMod A (res''.idx 0) (res''.deg 0)) M)
    (hσ0 : π.comp σ0 = res''.aug) :
    (n : ℕ) → PartialHorseshoe ι res' res'' σ0 n
  | 0 =>
    let τ0 := liftFreeMap (ι.comp res'.aug) (-(σ0.comp (res''.d 0))) (fun x => by
      have hker : π.toLinearMap (-(σ0.toLinearMap ((res''.d 0).toLinearMap x))) = 0 := by
        rw [map_neg]
        have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res''.d 0).toLinearMap x)) hσ0
        change π.toLinearMap (σ0.toLinearMap ((res''.d 0).toLinearMap x)) =
          res''.aug.toLinearMap ((res''.d 0).toLinearMap x) at h1
        rw [h1, grFreeRes_aug_comp_d0, neg_zero]
      rcases (h_exact _).mp hker with ⟨y, hy⟩
      rcases res'.aug_surj y with ⟨z, hz⟩
      exact ⟨z, by change ι.toLinearMap (res'.aug.toLinearMap z) = _; rw [hz, hy]; rfl⟩)
    { τ := fun m hm => by
        cases m with
        | zero => exact τ0.1
        | succ _ => omega
      h0 := τ0.2
      hsucc := fun _ hm => by omega }
  | n + 1 => stepPartialHorseshoe hι_inj res' res'' σ0 n
      (buildPartialHorseshoe hι_inj h_exact res' res'' σ0 hσ0 n)

/-- Bundled Horseshoe data (`σ0` and `τ_n`) for a short exact sequence `0 → M' → M → M'' → 0`. -/
private structure HorseshoeData {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} (ι : GrHom M' M) (π : GrHom M M'')
    (res' : GrFreeRes M') (res'' : GrFreeRes M'') where
  σ0 : GrHom (grFreeMod A (res''.idx 0) (res''.deg 0)) M
  hσ0 : π.comp σ0 = res''.aug
  τ : ∀ n, GrHom (grFreeMod A (res''.idx (n + 1)) (res''.deg (n + 1)))
    (grFreeMod A (res'.idx n) (res'.deg n))
  hτ0 : (ι.comp res'.aug).comp (τ 0) = -(σ0.comp (res''.d 0))
  hτsucc : ∀ n, (res'.d n).comp (τ (n + 1)) = -((τ n).comp (res''.d (n + 1)))

private noncomputable def mkHorseshoeData {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    (hι_inj : Function.Injective ι.toLinearMap)
    (hπ_surj : Function.Surjective π.toLinearMap)
    (h_exact : ∀ x, π.toLinearMap x = 0 ↔ ∃ y, ι.toLinearMap y = x)
    (res' : GrFreeRes M') (res'' : GrFreeRes M'') :
    HorseshoeData ι π res' res'' :=
  let σ0Pair := liftFreeMap π res''.aug (fun x => hπ_surj (res''.aug.toLinearMap x))
  let ph := buildPartialHorseshoe hι_inj h_exact res' res'' σ0Pair.1 σ0Pair.2
  { σ0 := σ0Pair.1
    hσ0 := σ0Pair.2
    τ := fun n => (ph n).τ n le_rfl
    hτ0 := (ph 0).h0
    hτsucc := fun n => by
      have h := (ph (n + 1)).hsucc n le_rfl
      have hagree : (ph (n + 1)).τ n (Nat.le_succ n) = (ph n).τ n le_rfl := by
        change (if hle : n ≤ n then (ph n).τ n hle else _) = (ph n).τ n le_rfl
        simp only [le_refl, dite_true]
      rw [hagree] at h
      exact h }

private noncomputable def horseshoeD {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') (n : ℕ) :
    GrHom (grFreeMod A (res'.idx (n + 1) ⊕ res''.idx (n + 1)) (Sum.elim (res'.deg (n + 1)) (res''.deg (n + 1))))
      (grFreeMod A (res'.idx n ⊕ res''.idx n) (Sum.elim (res'.deg n) (res''.deg n))) :=
  ((grFreeInl _ _ (res'.deg n) (res''.deg n)).comp (res'.d n)).comp (grFreePrl _ _ (res'.deg (n + 1)) (res''.deg (n + 1))) +
    (((grFreeInl _ _ (res'.deg n) (res''.deg n)).comp (hd.τ n)) +
      (grFreeInr _ _ (res'.deg n) (res''.deg n)).comp (res''.d n)).comp (grFreePrr _ _ (res'.deg (n + 1)) (res''.deg (n + 1)))

private theorem horseshoeD_inl {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') (n : ℕ) :
    (horseshoeD hd n).comp (grFreeInl _ _ (res'.deg (n + 1)) (res''.deg (n + 1))) =
      (grFreeInl _ _ (res'.deg n) (res''.deg n)).comp (res'.d n) := by
  apply grFreeHom_ext; intro u
  change (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap ((grFreePrl _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap (grFreeSingle u 1)))) +
    (((grFreeInl _ _ _ _).comp (hd.τ n)) + (grFreeInr _ _ _ _).comp (res''.d n)).toLinearMap
      ((grFreePrr _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap (grFreeSingle u 1))) =
    (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1))
  rw [grFreeInl_single_one, grFreePrl_single_one, grFreePrr_single_one]
  change (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1)) +
    (((grFreeInl _ _ _ _).comp (hd.τ n)) + (grFreeInr _ _ _ _).comp (res''.d n)).toLinearMap 0 = _
  rw [map_zero, add_zero]

private theorem horseshoeD_inr {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') (n : ℕ) :
    (horseshoeD hd n).comp (grFreeInr _ _ (res'.deg (n + 1)) (res''.deg (n + 1))) =
      (grFreeInl _ _ (res'.deg n) (res''.deg n)).comp (hd.τ n) +
        (grFreeInr _ _ (res'.deg n) (res''.deg n)).comp (res''.d n) := by
  apply grFreeHom_ext; intro u
  change (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap ((grFreePrl _ _ _ _).toLinearMap ((grFreeInr _ _ _ _).toLinearMap (grFreeSingle u 1)))) +
    (((grFreeInl _ _ _ _).comp (hd.τ n)) + (grFreeInr _ _ _ _).comp (res''.d n)).toLinearMap
      ((grFreePrr _ _ _ _).toLinearMap ((grFreeInr _ _ _ _).toLinearMap (grFreeSingle u 1))) = _
  rw [grFreeInr_single_one, grFreePrl_single_one, grFreePrr_single_one]
  change (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap 0) +
    (((grFreeInl _ _ _ _).comp (hd.τ n)) + (grFreeInr _ _ _ _).comp (res''.d n)).toLinearMap (grFreeSingle u 1) = _
  rw [map_zero, map_zero, zero_add]

private theorem horseshoePrR_d {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') (n : ℕ) :
    (grFreePrr _ _ (res'.deg n) (res''.deg n)).comp (horseshoeD hd n) =
      (res''.d n).comp (grFreePrr _ _ (res'.deg (n + 1)) (res''.deg (n + 1))) := by
  apply grFreeHom_ext; rintro (u | v)
  · have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle u 1)) (horseshoeD_inl hd n)
    change (horseshoeD hd n).toLinearMap ((grFreeInl _ _ _ _).toLinearMap (grFreeSingle u 1)) =
      (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1)) at h1
    rw [grFreeInl_single_one] at h1
    have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1)))
      (grFree_prr_inl (A := A) _ _ (res'.deg n) (res''.deg n))
    change (grFreePrr _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1))) = 0 at h2
    change (grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap (grFreeSingle (Sum.inl u) 1)) =
      (res''.d n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap (grFreeSingle (Sum.inl u) 1))
    rw [h1, h2, grFreePrr_single_one]
    change 0 = (res''.d n).toLinearMap 0
    rw [map_zero]
  · have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle v 1)) (horseshoeD_inr hd n)
    change (horseshoeD hd n).toLinearMap ((grFreeInr _ _ _ _).toLinearMap (grFreeSingle v 1)) =
      (grFreeInl _ _ _ _).toLinearMap ((hd.τ n).toLinearMap (grFreeSingle v 1)) +
      (grFreeInr _ _ _ _).toLinearMap ((res''.d n).toLinearMap (grFreeSingle v 1)) at h1
    rw [grFreeInr_single_one] at h1
    have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((hd.τ n).toLinearMap (grFreeSingle v 1)))
      (grFree_prr_inl (A := A) _ _ (res'.deg n) (res''.deg n))
    have h3 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res''.d n).toLinearMap (grFreeSingle v 1)))
      (grFree_prr_inr (A := A) _ _ (res'.deg n) (res''.deg n))
    change (grFreePrr _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap ((hd.τ n).toLinearMap (grFreeSingle v 1))) = 0 at h2
    change (grFreePrr _ _ _ _).toLinearMap ((grFreeInr _ _ _ _).toLinearMap ((res''.d n).toLinearMap (grFreeSingle v 1))) =
      (res''.d n).toLinearMap (grFreeSingle v 1) at h3
    change (grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap (grFreeSingle (Sum.inr v) 1)) =
      (res''.d n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap (grFreeSingle (Sum.inr v) 1))
    rw [h1, map_add, h2, h3, zero_add, grFreePrr_single_one]; rfl

private theorem horseshoePrL_d {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') (n : ℕ) :
    (grFreePrl _ _ (res'.deg n) (res''.deg n)).comp (horseshoeD hd n) =
      (res'.d n).comp (grFreePrl _ _ (res'.deg (n + 1)) (res''.deg (n + 1))) +
        (hd.τ n).comp (grFreePrr _ _ (res'.deg (n + 1)) (res''.deg (n + 1))) := by
  apply grFreeHom_ext; rintro (u | v)
  · have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle u 1)) (horseshoeD_inl hd n)
    change (horseshoeD hd n).toLinearMap ((grFreeInl _ _ _ _).toLinearMap (grFreeSingle u 1)) =
      (grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1)) at h1
    rw [grFreeInl_single_one] at h1
    have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1)))
      (grFree_prl_inl (A := A) _ _ (res'.deg n) (res''.deg n))
    change (grFreePrl _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap ((res'.d n).toLinearMap (grFreeSingle u 1))) =
      (res'.d n).toLinearMap (grFreeSingle u 1) at h2
    change (grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap (grFreeSingle (Sum.inl u) 1)) =
      (res'.d n).toLinearMap ((grFreePrl _ _ _ _).toLinearMap (grFreeSingle (Sum.inl u) 1)) +
      (hd.τ n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap (grFreeSingle (Sum.inl u) 1))
    rw [h1, h2, grFreePrl_single_one, grFreePrr_single_one]
    change (res'.d n).toLinearMap (grFreeSingle u 1) = (res'.d n).toLinearMap (grFreeSingle u 1) + (hd.τ n).toLinearMap 0
    rw [map_zero, add_zero]
  · have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle v 1)) (horseshoeD_inr hd n)
    change (horseshoeD hd n).toLinearMap ((grFreeInr _ _ _ _).toLinearMap (grFreeSingle v 1)) =
      (grFreeInl _ _ _ _).toLinearMap ((hd.τ n).toLinearMap (grFreeSingle v 1)) +
      (grFreeInr _ _ _ _).toLinearMap ((res''.d n).toLinearMap (grFreeSingle v 1)) at h1
    rw [grFreeInr_single_one] at h1
    have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((hd.τ n).toLinearMap (grFreeSingle v 1)))
      (grFree_prl_inl (A := A) _ _ (res'.deg n) (res''.deg n))
    have h3 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res''.d n).toLinearMap (grFreeSingle v 1)))
      (grFree_prl_inr (A := A) _ _ (res'.deg n) (res''.deg n))
    change (grFreePrl _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap ((hd.τ n).toLinearMap (grFreeSingle v 1))) =
      (hd.τ n).toLinearMap (grFreeSingle v 1) at h2
    change (grFreePrl _ _ _ _).toLinearMap ((grFreeInr _ _ _ _).toLinearMap ((res''.d n).toLinearMap (grFreeSingle v 1))) = 0 at h3
    change (grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap (grFreeSingle (Sum.inr v) 1)) =
      (res'.d n).toLinearMap ((grFreePrl _ _ _ _).toLinearMap (grFreeSingle (Sum.inr v) 1)) +
      (hd.τ n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap (grFreeSingle (Sum.inr v) 1))
    rw [h1, map_add, h2, h3, add_zero, grFreePrl_single_one, grFreePrr_single_one]
    change (hd.τ n).toLinearMap (grFreeSingle v 1) = (res'.d n).toLinearMap 0 + (hd.τ n).toLinearMap (grFreeSingle v 1)
    rw [map_zero, zero_add]

private noncomputable def horseshoeRes {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    (hι_inj : Function.Injective ι.toLinearMap)
    (h_exact : ∀ x, π.toLinearMap x = 0 ↔ ∃ y, ι.toLinearMap y = x)
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') : GrFreeRes M :=
  let augH : GrHom (grFreeMod A (res'.idx 0 ⊕ res''.idx 0) (Sum.elim (res'.deg 0) (res''.deg 0))) M :=
    (ι.comp res'.aug).comp (grFreePrl _ _ (res'.deg 0) (res''.deg 0)) +
      hd.σ0.comp (grFreePrr _ _ (res'.deg 0) (res''.deg 0))
  { idx := fun n => res'.idx n ⊕ res''.idx n
    deg := fun n => Sum.elim (res'.deg n) (res''.deg n)
    d := horseshoeD hd
    aug := augH
    aug_surj := by
      intro x
      rcases res''.aug_surj (π.toLinearMap x) with ⟨b, hb⟩
      have hker : π.toLinearMap (x - hd.σ0.toLinearMap b) = 0 := by
        rw [map_sub]
        have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap b) hd.hσ0
        change π.toLinearMap (hd.σ0.toLinearMap b) = res''.aug.toLinearMap b at h1
        rw [h1, hb, sub_self]
      rcases (h_exact _).mp hker with ⟨y, hy⟩
      rcases res'.aug_surj y with ⟨a, ha⟩
      refine ⟨(grFreeInl _ _ (res'.deg 0) (res''.deg 0)).toLinearMap a +
        (grFreeInr _ _ (res'.deg 0) (res''.deg 0)).toLinearMap b, ?_⟩
      change ι.toLinearMap (res'.aug.toLinearMap ((grFreePrl _ _ _ _).toLinearMap
        ((grFreeInl _ _ _ _).toLinearMap a + (grFreeInr _ _ _ _).toLinearMap b))) +
        hd.σ0.toLinearMap ((grFreePrr _ _ _ _).toLinearMap
        ((grFreeInl _ _ _ _).toLinearMap a + (grFreeInr _ _ _ _).toLinearMap b)) = x
      rw [map_add (grFreePrl _ _ _ _).toLinearMap, map_add (grFreePrr _ _ _ _).toLinearMap]
      have h1 : (grFreePrl _ _ (res'.deg 0) (res''.deg 0)).toLinearMap ((grFreeInl _ _ _ _).toLinearMap a) = a :=
        congrArg (fun g : GrHom _ _ => g.toLinearMap a) (grFree_prl_inl (A := A) _ _ _ _)
      have h2 : (grFreePrl _ _ (res'.deg 0) (res''.deg 0)).toLinearMap ((grFreeInr _ _ _ _).toLinearMap b) = 0 :=
        congrArg (fun g : GrHom _ _ => g.toLinearMap b) (grFree_prl_inr (A := A) _ _ _ _)
      have h3 : (grFreePrr _ _ (res'.deg 0) (res''.deg 0)).toLinearMap ((grFreeInl _ _ _ _).toLinearMap a) = 0 :=
        congrArg (fun g : GrHom _ _ => g.toLinearMap a) (grFree_prr_inl (A := A) _ _ _ _)
      have h4 : (grFreePrr _ _ (res'.deg 0) (res''.deg 0)).toLinearMap ((grFreeInr _ _ _ _).toLinearMap b) = b :=
        congrArg (fun g : GrHom _ _ => g.toLinearMap b) (grFree_prr_inr (A := A) _ _ _ _)
      rw [h1, h2, h3, h4, add_zero, zero_add, ha, hy, sub_add_cancel]
    exact_zero := by
      intro x
      constructor
      · intro hx
        have hπx : res''.aug.toLinearMap ((grFreePrr _ _ (res'.deg 0) (res''.deg 0)).toLinearMap x) = 0 := by
          have h1 : π.toLinearMap (augH.toLinearMap x) = 0 := by rw [hx, map_zero]
          change π.toLinearMap (ι.toLinearMap (res'.aug.toLinearMap ((grFreePrl _ _ _ _).toLinearMap x)) +
            hd.σ0.toLinearMap ((grFreePrr _ _ _ _).toLinearMap x)) = 0 at h1
          rw [map_add, (h_exact _).mpr ⟨_, rfl⟩, zero_add] at h1
          have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((grFreePrr _ _ _ _).toLinearMap x)) hd.hσ0
          change π.toLinearMap (hd.σ0.toLinearMap ((grFreePrr _ _ _ _).toLinearMap x)) =
            res''.aug.toLinearMap ((grFreePrr _ _ _ _).toLinearMap x) at h2
          rw [← h2]; exact h1
        rcases (res''.exact_zero _).mp hπx with ⟨b, hb⟩
        have hker' : res'.aug.toLinearMap ((grFreePrl _ _ (res'.deg 0) (res''.deg 0)).toLinearMap x - (hd.τ 0).toLinearMap b) = 0 := by
          apply hι_inj
          rw [map_zero, map_sub, map_sub]
          have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap b) hd.hτ0
          change ι.toLinearMap (res'.aug.toLinearMap ((hd.τ 0).toLinearMap b)) =
            -(hd.σ0.toLinearMap ((res''.d 0).toLinearMap b)) at h1
          rw [h1, hb, sub_neg_eq_add]
          exact hx
        rcases (res'.exact_zero _).mp hker' with ⟨a, ha⟩
        refine ⟨(grFreeInl _ _ (res'.deg 1) (res''.deg 1)).toLinearMap a +
          (grFreeInr _ _ (res'.deg 1) (res''.deg 1)).toLinearMap b, ?_⟩
        rw [map_add]
        have hL := congrArg (fun g : GrHom _ _ => g.toLinearMap a) (horseshoeD_inl hd 0)
        have hR := congrArg (fun g : GrHom _ _ => g.toLinearMap b) (horseshoeD_inr hd 0)
        change (horseshoeD hd 0).toLinearMap ((grFreeInl _ _ _ _).toLinearMap a) =
          (grFreeInl _ _ _ _).toLinearMap ((res'.d 0).toLinearMap a) at hL
        change (horseshoeD hd 0).toLinearMap ((grFreeInr _ _ _ _).toLinearMap b) =
          (grFreeInl _ _ _ _).toLinearMap ((hd.τ 0).toLinearMap b) +
          (grFreeInr _ _ _ _).toLinearMap ((res''.d 0).toLinearMap b) at hR
        have hsplit := congrArg (fun g : GrHom _ _ => g.toLinearMap x)
          (grFree_split_id (A := A) _ _ (res'.deg 0) (res''.deg 0))
        change (grFreeInl _ _ _ _).toLinearMap ((grFreePrl _ _ _ _).toLinearMap x) +
          (grFreeInr _ _ _ _).toLinearMap ((grFreePrr _ _ _ _).toLinearMap x) = x at hsplit
        rw [hL, hR, ha, hb, ← add_assoc, ← map_add, sub_add_cancel, hsplit]
      · rintro ⟨y, rfl⟩
        change ι.toLinearMap (res'.aug.toLinearMap ((grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd 0).toLinearMap y))) +
          hd.σ0.toLinearMap ((grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd 0).toLinearMap y)) = 0
        have hL := congrArg (fun g : GrHom _ _ => g.toLinearMap y) (horseshoePrL_d hd 0)
        have hR := congrArg (fun g : GrHom _ _ => g.toLinearMap y) (horseshoePrR_d hd 0)
        change (grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd 0).toLinearMap y) =
          (res'.d 0).toLinearMap ((grFreePrl _ _ _ _).toLinearMap y) +
          (hd.τ 0).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y) at hL
        change (grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd 0).toLinearMap y) =
          (res''.d 0).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y) at hR
        rw [hL, hR, map_add, grFreeRes_aug_comp_d0, zero_add]
        have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((grFreePrr _ _ _ _).toLinearMap y)) hd.hτ0
        change ι.toLinearMap (res'.aug.toLinearMap ((hd.τ 0).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y))) =
          -(hd.σ0.toLinearMap ((res''.d 0).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y))) at h1
        rw [h1, neg_add_cancel]
    exact_succ := by
      intro n x
      constructor
      · intro hx
        have hrx : (res''.d n).toLinearMap ((grFreePrr _ _ (res'.deg (n + 1)) (res''.deg (n + 1))).toLinearMap x) = 0 := by
          have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap x) (horseshoePrR_d hd n)
          change (grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap x) =
            (res''.d n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap x) at h1
          rw [← h1, hx, map_zero]
        rcases (res''.exact_succ n _).mp hrx with ⟨b, hb⟩
        have hlx : (res'.d n).toLinearMap ((grFreePrl _ _ (res'.deg (n + 1)) (res''.deg (n + 1))).toLinearMap x - (hd.τ (n + 1)).toLinearMap b) = 0 := by
          rw [map_sub]
          have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap b) (hd.hτsucc n)
          change (res'.d n).toLinearMap ((hd.τ (n + 1)).toLinearMap b) =
            -((hd.τ n).toLinearMap ((res''.d (n + 1)).toLinearMap b)) at h1
          rw [h1, hb, sub_neg_eq_add]
          have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap x) (horseshoePrL_d hd n)
          change (grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap x) =
            (res'.d n).toLinearMap ((grFreePrl _ _ _ _).toLinearMap x) +
            (hd.τ n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap x) at h2
          rw [← h2, hx, map_zero]
        rcases (res'.exact_succ n _).mp hlx with ⟨a, ha⟩
        refine ⟨(grFreeInl _ _ (res'.deg (n + 2)) (res''.deg (n + 2))).toLinearMap a +
          (grFreeInr _ _ (res'.deg (n + 2)) (res''.deg (n + 2))).toLinearMap b, ?_⟩
        rw [map_add]
        have hL := congrArg (fun g : GrHom _ _ => g.toLinearMap a) (horseshoeD_inl hd (n + 1))
        have hR := congrArg (fun g : GrHom _ _ => g.toLinearMap b) (horseshoeD_inr hd (n + 1))
        change (horseshoeD hd (n + 1)).toLinearMap ((grFreeInl _ _ _ _).toLinearMap a) =
          (grFreeInl _ _ _ _).toLinearMap ((res'.d (n + 1)).toLinearMap a) at hL
        change (horseshoeD hd (n + 1)).toLinearMap ((grFreeInr _ _ _ _).toLinearMap b) =
          (grFreeInl _ _ _ _).toLinearMap ((hd.τ (n + 1)).toLinearMap b) +
          (grFreeInr _ _ _ _).toLinearMap ((res''.d (n + 1)).toLinearMap b) at hR
        have hsplit := congrArg (fun g : GrHom _ _ => g.toLinearMap x)
          (grFree_split_id (A := A) _ _ (res'.deg (n + 1)) (res''.deg (n + 1)))
        change (grFreeInl _ _ _ _).toLinearMap ((grFreePrl _ _ _ _).toLinearMap x) +
          (grFreeInr _ _ _ _).toLinearMap ((grFreePrr _ _ _ _).toLinearMap x) = x at hsplit
        rw [hL, hR, ha, hb, ← add_assoc, ← map_add, sub_add_cancel, hsplit]
      · rintro ⟨y, rfl⟩
        have hsplit := congrArg (fun g : GrHom _ _ => g.toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)))
          (grFree_split_id (A := A) _ _ (res'.deg n) (res''.deg n))
        change (grFreeInl _ _ _ _).toLinearMap ((grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y))) +
          (grFreeInr _ _ _ _).toLinearMap ((grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y))) =
          (horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y) at hsplit
        rw [← hsplit]
        have hR1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) (horseshoePrR_d hd n)
        have hR2 := congrArg (fun g : GrHom _ _ => g.toLinearMap y) (horseshoePrR_d hd (n + 1))
        change (grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) =
          (res''.d n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) at hR1
        change (grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y) =
          (res''.d (n + 1)).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y) at hR2
        have hR0 : (grFreePrr _ _ (res'.deg n) (res''.deg n)).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) = 0 := by
          rw [hR1, hR2, grFreeRes_d_comp_d]
        have hL1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) (horseshoePrL_d hd n)
        have hL2 := congrArg (fun g : GrHom _ _ => g.toLinearMap y) (horseshoePrL_d hd (n + 1))
        change (grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) =
          (res'.d n).toLinearMap ((grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) +
          (hd.τ n).toLinearMap ((grFreePrr _ _ _ _).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) at hL1
        change (grFreePrl _ _ _ _).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y) =
          (res'.d (n + 1)).toLinearMap ((grFreePrl _ _ _ _).toLinearMap y) +
          (hd.τ (n + 1)).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y) at hL2
        have hL0 : (grFreePrl _ _ (res'.deg n) (res''.deg n)).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap y)) = 0 := by
          rw [hL1, hL2, hR2, map_add, grFreeRes_d_comp_d, zero_add]
          have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((grFreePrr _ _ _ _).toLinearMap y)) (hd.hτsucc n)
          change (res'.d n).toLinearMap ((hd.τ (n + 1)).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y)) =
            -((hd.τ n).toLinearMap ((res''.d (n + 1)).toLinearMap ((grFreePrr _ _ _ _).toLinearMap y))) at h1
          rw [h1, neg_add_cancel]
        rw [hL0, hR0, map_zero, map_zero, add_zero] }

private noncomputable def horseshoeCm {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    (hι_inj : Function.Injective ι.toLinearMap)
    (h_exact : ∀ x, π.toLinearMap x = 0 ↔ ∃ y, ι.toLinearMap y = x)
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') :
    ChainMap res' (horseshoeRes hι_inj h_exact hd) ι :=
  { comp := fun n => grFreeInl _ _ (res'.deg n) (res''.deg n)
    comm_aug := fun x => by
      change ι.toLinearMap (res'.aug.toLinearMap ((grFreePrl _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap x))) +
        hd.σ0.toLinearMap ((grFreePrr _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap x)) =
        ι.toLinearMap (res'.aug.toLinearMap x)
      have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap x) (grFree_prl_inl (A := A) _ _ (res'.deg 0) (res''.deg 0))
      have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap x) (grFree_prr_inl (A := A) _ _ (res'.deg 0) (res''.deg 0))
      change (grFreePrl _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap x) = x at h1
      change (grFreePrr _ _ _ _).toLinearMap ((grFreeInl _ _ _ _).toLinearMap x) = 0 at h2
      rw [h1, h2, map_zero, add_zero]
    comm_d := fun n x => congrArg (fun g : GrHom _ _ => g.toLinearMap x) (horseshoeD_inl hd n) }

private theorem horseshoeCm_ext_bijective {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' N : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    (hι_inj : Function.Injective ι.toLinearMap)
    (h_exact : ∀ x, π.toLinearMap x = 0 ↔ ∃ y, ι.toLinearMap y = x)
    {res' : GrFreeRes M'} {res'' : GrFreeRes M''}
    (hd : HorseshoeData ι π res' res'') (i : ℕ)
    (hvan_i : Subsingleton (GrExtOfRes res'' N i))
    (hvan_i1 : Subsingleton (GrExtOfRes res'' N (i + 1))) :
    Function.Bijective (chainMapExt (horseshoeCm hι_inj h_exact hd) N i) := by
  let inL := fun n => grFreeInl (A := A) (res'.idx n) (res''.idx n) (res'.deg n) (res''.deg n)
  let inR := fun n => grFreeInr (A := A) (res'.idx n) (res''.idx n) (res'.deg n) (res''.deg n)
  let prL := fun n => grFreePrl (A := A) (res'.idx n) (res''.idx n) (res'.deg n) (res''.deg n)
  let prR := fun n => grFreePrr (A := A) (res'.idx n) (res''.idx n) (res'.deg n) (res''.deg n)
  have hsplit : ∀ n x, (inL n).toLinearMap ((prL n).toLinearMap x) +
      (inR n).toLinearMap ((prR n).toLinearMap x) = x := fun n x =>
    congrArg (fun g : GrHom _ _ => g.toLinearMap x) (grFree_split_id (A := A) _ _ (res'.deg n) (res''.deg n))
  constructor
  · -- Injective
    intro x y hxy
    suffices hker : ∀ z : GrExtOfRes (horseshoeRes hι_inj h_exact hd) N i,
        chainMapExt (horseshoeCm hι_inj h_exact hd) N i z = 0 → z = 0 by
      have hsub : chainMapExt (horseshoeCm hι_inj h_exact hd) N i (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      exact sub_eq_zero.mp (hker (x - y) hsub)
    intro z hz
    induction z using Submodule.Quotient.induction_on with | _ φ =>
    rcases φ with ⟨φ, hφ⟩
    let φ' : GrHom (grFreeMod A (res'.idx i ⊕ res''.idx i) (Sum.elim (res'.deg i) (res''.deg i))) N := φ
    have hφ0 : φ'.comp (horseshoeD hd i) = 0 := hφ
    cases i with
    | zero =>
      change Submodule.Quotient.mk (⟨φ'.comp (inL 0), _⟩ : cocycles res' N 0) = Submodule.Quotient.mk 0 at hz
      rw [Submodule.Quotient.eq, sub_zero] at hz
      simp only [coboundaries, Submodule.mem_bot] at hz
      have hφL : φ'.comp (inL 0) = 0 := congrArg Subtype.val hz
      have hφR_coc : φ'.comp (inR 0) ∈ cocycles res'' N 0 := by
        change (φ'.comp (inR 0)).comp (res''.d 0) = 0
        have h1 : φ'.comp ((inL 0).comp (hd.τ 0) + (inR 0).comp (res''.d 0)) = 0 := by
          rw [← horseshoeD_inr hd 0, ← grHom_comp_assoc, hφ0]; exact grHom_ext (fun _ => rfl)
        rw [grHom_comp_add, ← grHom_comp_assoc, hφL] at h1
        have h2 : (0 : GrHom _ N).comp (hd.τ 0) = 0 := grHom_ext (fun _ => rfl)
        have h1' : φ'.comp ((inR 0).comp (res''.d 0)) = 0 := by simpa only [h2, zero_add] using h1
        rw [grHom_comp_assoc]
        exact h1'
      have hφR0_q : (Submodule.Quotient.mk (⟨φ'.comp (inR 0), hφR_coc⟩ : cocycles res'' N 0) : GrExtOfRes res'' N 0) =
          Submodule.Quotient.mk 0 := Subsingleton.elim _ _
      rw [Submodule.Quotient.eq, sub_zero] at hφR0_q
      simp only [coboundaries, Submodule.mem_bot] at hφR0_q
      have hφR : φ'.comp (inR 0) = 0 := congrArg Subtype.val hφR0_q
      change Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles (horseshoeRes hι_inj h_exact hd) N 0) = Submodule.Quotient.mk 0
      rw [Submodule.Quotient.eq, sub_zero]
      simp only [coboundaries, Submodule.mem_bot]
      apply Subtype.ext
      apply grHom_ext; intro u
      let u' : (grFreeMod A (res'.idx 0 ⊕ res''.idx 0) (Sum.elim (res'.deg 0) (res''.deg 0))).M := u
      change φ'.toLinearMap u' = 0
      rw [← hsplit 0 u', map_add]
      have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((prL 0).toLinearMap u')) hφL
      have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((prR 0).toLinearMap u')) hφR
      change φ'.toLinearMap ((inL 0).toLinearMap ((prL 0).toLinearMap u')) = 0 at h1
      change φ'.toLinearMap ((inR 0).toLinearMap ((prR 0).toLinearMap u')) = 0 at h2
      rw [h1, h2, add_zero]
    | succ n =>
      change Submodule.Quotient.mk (⟨φ'.comp (inL (n + 1)), _⟩ : cocycles res' N (n + 1)) =
        Submodule.Quotient.mk 0 at hz
      rw [Submodule.Quotient.eq, sub_zero] at hz
      rcases hz with ⟨ψ', hψ'⟩
      have hψ'_eq : ψ'.comp (res'.d n) = φ'.comp (inL (n + 1)) := hψ'
      let φ1 : GrHom (grFreeMod A (res'.idx (n + 1) ⊕ res''.idx (n + 1)) (Sum.elim (res'.deg (n + 1)) (res''.deg (n + 1)))) N :=
        φ' - (ψ'.comp (prL n)).comp (horseshoeD hd n)
      have hφ1_L : φ1.comp (inL (n + 1)) = 0 := by
        apply grHom_ext; intro u
        change (φ' - (ψ'.comp (prL n)).comp (horseshoeD hd n)).toLinearMap ((inL (n + 1)).toLinearMap u) = 0
        rw [grHom_sub_apply]
        change φ'.toLinearMap ((inL (n + 1)).toLinearMap u) -
          ψ'.toLinearMap ((prL n).toLinearMap ((horseshoeD hd n).toLinearMap ((inL (n + 1)).toLinearMap u))) = 0
        have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap u) (horseshoeD_inl hd n)
        have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((res'.d n).toLinearMap u))
          (grFree_prl_inl (A := A) _ _ (res'.deg n) (res''.deg n))
        have h3 := congrArg (fun g : GrHom _ _ => g.toLinearMap u) hψ'_eq
        change (horseshoeD hd n).toLinearMap ((inL (n + 1)).toLinearMap u) = (inL n).toLinearMap ((res'.d n).toLinearMap u) at h1
        change (prL n).toLinearMap ((inL n).toLinearMap ((res'.d n).toLinearMap u)) = (res'.d n).toLinearMap u at h2
        change ψ'.toLinearMap ((res'.d n).toLinearMap u) = φ'.toLinearMap ((inL (n + 1)).toLinearMap u) at h3
        rw [h1, h2, h3, sub_self]
      have hφ1_coc : φ1.comp (horseshoeD hd (n + 1)) = 0 := by
        apply grHom_ext; intro u
        change (φ' - (ψ'.comp (prL n)).comp (horseshoeD hd n)).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap u) = 0
        rw [grHom_sub_apply]
        change (φ'.comp (horseshoeD hd (n + 1))).toLinearMap u -
          ψ'.toLinearMap ((prL n).toLinearMap ((horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap u))) = 0
        have hd2 : (horseshoeD hd n).toLinearMap ((horseshoeD hd (n + 1)).toLinearMap u) = 0 :=
          grFreeRes_d_comp_d (horseshoeRes hι_inj h_exact hd) n u
        rw [hφ0, hd2, map_zero, map_zero, sub_zero]; rfl
      have hφ1R_coc : φ1.comp (inR (n + 1)) ∈ cocycles res'' N (n + 1) := by
        change (φ1.comp (inR (n + 1))).comp (res''.d (n + 1)) = 0
        have h1 : φ1.comp ((inL (n + 1)).comp (hd.τ (n + 1)) + (inR (n + 1)).comp (res''.d (n + 1))) = 0 := by
          rw [← horseshoeD_inr hd (n + 1), ← grHom_comp_assoc, hφ1_coc]; exact grHom_ext (fun _ => rfl)
        rw [grHom_comp_add, ← grHom_comp_assoc, hφ1_L] at h1
        have h2 : (0 : GrHom _ N).comp (hd.τ (n + 1)) = 0 := grHom_ext (fun _ => rfl)
        have h1' : φ1.comp ((inR (n + 1)).comp (res''.d (n + 1))) = 0 := by simpa only [h2, zero_add] using h1
        rw [grHom_comp_assoc]
        exact h1'
      have hφ1R_q : (Submodule.Quotient.mk (⟨φ1.comp (inR (n + 1)), hφ1R_coc⟩ : cocycles res'' N (n + 1)) : GrExtOfRes res'' N (n + 1)) =
          Submodule.Quotient.mk 0 := Subsingleton.elim _ _
      rw [Submodule.Quotient.eq, sub_zero] at hφ1R_q
      rcases hφ1R_q with ⟨ψ'', hψ''⟩
      have hψ''_eq : ψ''.comp (res''.d n) = φ1.comp (inR (n + 1)) := hψ''
      change Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles (horseshoeRes hι_inj h_exact hd) N (n + 1)) = Submodule.Quotient.mk 0
      rw [Submodule.Quotient.eq, sub_zero]
      refine ⟨ψ'.comp (prL n) + ψ''.comp (prR n), ?_⟩
      apply grHom_ext; intro u
      let u' : (grFreeMod A (res'.idx (n + 1) ⊕ res''.idx (n + 1)) (Sum.elim (res'.deg (n + 1)) (res''.deg (n + 1)))).M := u
      change ψ'.toLinearMap ((prL n).toLinearMap ((horseshoeD hd n).toLinearMap u')) +
        ψ''.toLinearMap ((prR n).toLinearMap ((horseshoeD hd n).toLinearMap u')) = φ'.toLinearMap u'
      have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap u') (horseshoePrR_d hd n)
      change (prR n).toLinearMap ((horseshoeD hd n).toLinearMap u') = (res''.d n).toLinearMap ((prR (n + 1)).toLinearMap u') at h1
      rw [h1]
      have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((prR (n + 1)).toLinearMap u')) hψ''_eq
      change ψ''.toLinearMap ((res''.d n).toLinearMap ((prR (n + 1)).toLinearMap u')) =
        φ1.toLinearMap ((inR (n + 1)).toLinearMap ((prR (n + 1)).toLinearMap u')) at h2
      rw [h2]
      have h3 : φ1.toLinearMap ((inR (n + 1)).toLinearMap ((prR (n + 1)).toLinearMap u')) = φ1.toLinearMap u' := by
        conv_rhs => rw [← hsplit (n + 1) u', map_add]
        have h4 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((prL (n + 1)).toLinearMap u')) hφ1_L
        change φ1.toLinearMap ((inL (n + 1)).toLinearMap ((prL (n + 1)).toLinearMap u')) = 0 at h4
        rw [h4, zero_add]
      rw [h3]
      change ψ'.toLinearMap ((prL n).toLinearMap ((horseshoeD hd n).toLinearMap u')) +
        (φ' - (ψ'.comp (prL n)).comp (horseshoeD hd n)).toLinearMap u' = φ'.toLinearMap u'
      rw [grHom_sub_apply]
      change ψ'.toLinearMap ((prL n).toLinearMap ((horseshoeD hd n).toLinearMap u')) +
        (φ'.toLinearMap u' - ψ'.toLinearMap ((prL n).toLinearMap ((horseshoeD hd n).toLinearMap u'))) = φ'.toLinearMap u'
      abel
  · -- Surjective
    intro y
    induction y using Submodule.Quotient.induction_on with | _ α =>
    rcases α with ⟨α, hα⟩
    have hα0 : α.comp (res'.d i) = 0 := hα
    have hβ_coc : α.comp (hd.τ i) ∈ cocycles res'' N (i + 1) := by
      change (α.comp (hd.τ i)).comp (res''.d (i + 1)) = 0
      rw [grHom_comp_assoc]
      have h1 : (hd.τ i).comp (res''.d (i + 1)) = -((res'.d i).comp (hd.τ (i + 1))) := by
        rw [hd.hτsucc i, neg_neg]
      rw [h1]
      apply grHom_ext; intro u
      change α.toLinearMap (-((res'.d i).toLinearMap ((hd.τ (i + 1)).toLinearMap u))) = 0
      rw [map_neg]
      have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((hd.τ (i + 1)).toLinearMap u)) hα0
      change α.toLinearMap ((res'.d i).toLinearMap ((hd.τ (i + 1)).toLinearMap u)) = 0 at h2
      rw [h2, neg_zero]
    have hβ_q : (Submodule.Quotient.mk (⟨α.comp (hd.τ i), hβ_coc⟩ : cocycles res'' N (i + 1)) : GrExtOfRes res'' N (i + 1)) =
        Submodule.Quotient.mk 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.eq, sub_zero] at hβ_q
    rcases hβ_q with ⟨γ, hγ⟩
    have hγ_eq : γ.comp (res''.d i) = α.comp (hd.τ i) := hγ
    let φ : GrHom (grFreeMod A (res'.idx i ⊕ res''.idx i) (Sum.elim (res'.deg i) (res''.deg i))) N :=
      α.comp (prL i) - γ.comp (prR i)
    have hφ_coc : φ ∈ cocycles (horseshoeRes hι_inj h_exact hd) N i := by
      change φ.comp (horseshoeD hd i) = 0
      apply grHom_ext; intro u
      change (α.comp (prL i) - γ.comp (prR i)).toLinearMap ((horseshoeD hd i).toLinearMap u) = 0
      rw [grHom_sub_apply]
      change α.toLinearMap ((prL i).toLinearMap ((horseshoeD hd i).toLinearMap u)) -
        γ.toLinearMap ((prR i).toLinearMap ((horseshoeD hd i).toLinearMap u)) = 0
      have hL := congrArg (fun g : GrHom _ _ => g.toLinearMap u) (horseshoePrL_d hd i)
      have hR := congrArg (fun g : GrHom _ _ => g.toLinearMap u) (horseshoePrR_d hd i)
      change (prL i).toLinearMap ((horseshoeD hd i).toLinearMap u) =
        (res'.d i).toLinearMap ((prL (i + 1)).toLinearMap u) + (hd.τ i).toLinearMap ((prR (i + 1)).toLinearMap u) at hL
      change (prR i).toLinearMap ((horseshoeD hd i).toLinearMap u) = (res''.d i).toLinearMap ((prR (i + 1)).toLinearMap u) at hR
      rw [hL, hR, map_add]
      have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((prL (i + 1)).toLinearMap u)) hα0
      have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap ((prR (i + 1)).toLinearMap u)) hγ_eq
      change α.toLinearMap ((res'.d i).toLinearMap ((prL (i + 1)).toLinearMap u)) = 0 at h1
      change γ.toLinearMap ((res''.d i).toLinearMap ((prR (i + 1)).toLinearMap u)) =
        α.toLinearMap ((hd.τ i).toLinearMap ((prR (i + 1)).toLinearMap u)) at h2
      rw [h1, zero_add, h2, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨φ, hφ_coc⟩, ?_⟩
    change Submodule.Quotient.mk (⟨φ.comp (inL i), _⟩ : cocycles res' N i) =
      Submodule.Quotient.mk (⟨α, hα⟩ : cocycles res' N i)
    congr 1
    apply Subtype.ext
    apply grHom_ext; intro u
    change (α.comp (prL i) - γ.comp (prR i)).toLinearMap ((inL i).toLinearMap u) = α.toLinearMap u
    rw [grHom_sub_apply]
    change α.toLinearMap ((prL i).toLinearMap ((inL i).toLinearMap u)) -
      γ.toLinearMap ((prR i).toLinearMap ((inL i).toLinearMap u)) = α.toLinearMap u
    have h1 := congrArg (fun g : GrHom _ _ => g.toLinearMap u) (grFree_prl_inl (A := A) _ _ (res'.deg i) (res''.deg i))
    have h2 := congrArg (fun g : GrHom _ _ => g.toLinearMap u) (grFree_prr_inl (A := A) _ _ (res'.deg i) (res''.deg i))
    change (prL i).toLinearMap ((inL i).toLinearMap u) = u at h1
    change (prR i).toLinearMap ((inL i).toLinearMap u) = 0 at h2
    rw [h1, h2, map_zero, sub_zero]

/-- Horseshoe Lemma: given a short exact sequence `0 → M' →[ι] M →[π] M'' → 0` and resolutions
`res'` of `M'` and `res''` of `M''`, if `Ext^i(M'', N) = 0` and `Ext^{i+1}(M'', N) = 0`, then any
chain lift `cm` of `ι` induces a bijection `GrExtOfRes res N i → GrExtOfRes res' N i`. -/
private theorem horseshoe_ext_bijective {k : Type} [Field k] {A : PosGradedAlg k}
    {M' M M'' N : GrMod A} {ι : GrHom M' M} {π : GrHom M M''}
    (hι_inj : Function.Injective ι.toLinearMap)
    (hπ_surj : Function.Surjective π.toLinearMap)
    (h_exact : ∀ x, π.toLinearMap x = 0 ↔ ∃ y, ι.toLinearMap y = x)
    (res' : GrFreeRes M') (res : GrFreeRes M) (res'' : GrFreeRes M'')
    (cm : ChainMap res' res ι) (i : ℕ)
    (hvan_i : Subsingleton (GrExtOfRes res'' N i))
    (hvan_i1 : Subsingleton (GrExtOfRes res'' N (i + 1))) :
    Function.Bijective (chainMapExt cm N i) := by
  let hd := mkHorseshoeData hι_inj hπ_surj h_exact res' res''
  let resH := horseshoeRes hι_inj h_exact hd
  let cmH := horseshoeCm hι_inj h_exact hd
  have hbijH : Function.Bijective (chainMapExt cmH N i) :=
    horseshoeCm_ext_bijective hι_inj h_exact hd i hvan_i hvan_i1
  let cmId : ChainMap resH res (GrHom.id M) := liftChainMap resH res (GrHom.id M)
  have hbijId : Function.Bijective (chainMapExt cmId N i) :=
    chainMapExt_bijective_of_id cmId N i
  let cmComp : ChainMap res' res ι :=
    { comp := (chainMapComp cmId cmH).comp
      comm_aug := (chainMapComp cmId cmH).comm_aug
      comm_d := (chainMapComp cmId cmH).comm_d }
  have heq : chainMapExt cm N i = (chainMapExt cmH N i).comp (chainMapExt cmId N i) := by
    rw [← chainMapExt_comp]
    have h1 : chainMapExt (chainMapComp cmId cmH) N i = chainMapExt cmComp N i := by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with | _ φ => rfl
    rw [h1]
    exact chainMapExt_eq_of_same_map cm cmComp N i
  rw [heq]
  exact hbijH.comp hbijId

/-- Core stabilization step for Questions 1 & 2. -/
private theorem truncStep_bijective_of_vanish {k : Type} [Field k] {A : PosGradedAlg k}
    (M N : GrMod A) (m : ℤ) (i : ℕ) [Module.Finite k (M.piece m)]
    (hvan_i : ∀ resK : GrFreeRes (shiftMod (-m) (residueMod A)), Subsingleton (GrExtOfRes resK N i))
    (hvan_i1 : ∀ resK : GrFreeRes (shiftMod (-m) (residueMod A)), Subsingleton (GrExtOfRes resK N (i + 1)))
    (res_m : GrFreeRes (truncMod m M)) (res_m1 : GrFreeRes (truncMod (m + 1) M))
    (cm : ChainMap res_m1 res_m (truncStep m M)) :
    Function.Bijective (chainMapExt cm N i) := by
  let resK := canonRes (shiftMod (-m) (residueMod A))
  let resQ := finSumResOfPiece m M resK
  exact horseshoe_ext_bijective (truncStep_inj m M) (truncQuot_surj m M) (trunc_ses_exact m M)
    res_m1 res_m resQ cm i
    (finSumResOfPiece_ext_subsingleton m M N resK i (hvan_i resK))
    (finSumResOfPiece_ext_subsingleton m M N resK (i + 1) (hvan_i1 resK))


/-! ### Part 5: Explicit Koszul & truncated resolutions on `ℙ¹_k` (`A = k[x, y]`) -/

/-- Universal property of graded homomorphisms from a graded free module. -/
private noncomputable def grFreeHomEquiv {k : Type} [Field k] {A : PosGradedAlg k}
    (I : Type) (deg : I → ℤ) (N : GrMod A) :
    GrHom (grFreeMod A I deg) N ≃ₗ[k] (∀ i : I, N.piece (deg i)) where
  toFun φ i := ⟨φ.toLinearMap (grFreeSingle i 1), ⟨φ.toLinearMap (grFreeSingle i 1), by
    rw [φ.map_proj, grFree_proj_single_one]⟩⟩
  map_add' _ _ := by ext i; rfl
  map_smul' c φ := by
    ext i
    change (algebraMap k A.R c) • φ.toLinearMap (grFreeSingle i 1) = c • φ.toLinearMap (grFreeSingle i 1)
    exact algebraMap_smul A.R c _
  invFun v := grFreeLift (fun i => (v i).1) (fun i => by
    rcases (v i).2 with ⟨y, hy⟩
    rw [← hy, N.proj_idem])
  left_inv φ := by
    apply grFreeHom_ext; intro i
    exact grFreeLift_single_one _ _ i
  right_inv v := by
    ext i
    exact congrArg Subtype.val (Subtype.ext (grFreeLift_single_one _ _ i))

private theorem grExt_subsingleton_of_isEmpty {k : Type} [Field k] {A : PosGradedAlg k}
    {M N : GrMod A} (res : GrFreeRes M) (i : ℕ) (hE : IsEmpty (res.idx i)) :
    Subsingleton (GrExtOfRes res N i) := by
  have : IsEmpty (res.idx i) := hE
  have : Subsingleton (∀ u : res.idx i, N.piece (res.deg i u)) := inferInstance
  have : Subsingleton (GrHom (grFreeMod A (res.idx i) (res.deg i)) N) :=
    (grFreeHomEquiv (res.idx i) (res.deg i) N).injective.subsingleton
  have : Subsingleton (cocycles res N i) := inferInstance
  exact (Submodule.Quotient.mk_surjective _).subsingleton

private noncomputable def subsingletonEquivFin0 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [Subsingleton V] : V ≃ₗ[k] (Fin 0 → k) where
  toFun _ := 0
  map_add' _ _ := (add_zero 0).symm
  map_smul' _ _ := (smul_zero _).symm
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Coefficient bridge for `(poly2Alg k).R = AddMonoidAlgebra k (ℕ × ℕ)`. -/
private noncomputable def polyCoeff {k : Type} [Field k] (f : (poly2Alg k).R) : (ℕ × ℕ) →₀ k :=
  AddMonoidAlgebra.coeff f

private noncomputable def polyOfCoeff {k : Type} [Field k] (c : (ℕ × ℕ) →₀ k) : (poly2Alg k).R :=
  AddMonoidAlgebra.ofCoeff c

private def ofSelfMod {k : Type} [Field k] (f : (selfMod (poly2Alg k)).M) : (poly2Alg k).R := f
private def toSelfMod {k : Type} [Field k] (f : (poly2Alg k).R) : (selfMod (poly2Alg k)).M := f

private theorem poly_ext {k : Type} [Field k] {f g : (poly2Alg k).R}
    (h : ∀ p, polyCoeff f p = polyCoeff g p) : f = g :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private theorem polyCoeff_zero {k : Type} [Field k] (p : ℕ × ℕ) :
    polyCoeff (0 : (poly2Alg k).R) p = 0 := rfl

private theorem polyCoeff_add {k : Type} [Field k] (f g : (poly2Alg k).R) (p : ℕ × ℕ) :
    polyCoeff (f + g) p = polyCoeff f p + polyCoeff g p := by
  let f' : AddMonoidAlgebra k (ℕ × ℕ) := f
  let g' : AddMonoidAlgebra k (ℕ × ℕ) := g
  change (f' + g').coeff p = f'.coeff p + g'.coeff p
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem polyCoeff_smul {k : Type} [Field k] (c : k) (f : (poly2Alg k).R) (p : ℕ × ℕ) :
    polyCoeff (c • f) p = c * polyCoeff f p := by
  let f' : AddMonoidAlgebra k (ℕ × ℕ) := f
  change (c • f').coeff p = c * f'.coeff p
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem polyCoeff_sum {k : Type} [Field k] {ι : Type} (s : Finset ι)
    (F : ι → (poly2Alg k).R) (p : ℕ × ℕ) :
    polyCoeff (∑ i ∈ s, F i) p = ∑ i ∈ s, polyCoeff (F i) p := by
  let F' : ι → AddMonoidAlgebra k (ℕ × ℕ) := fun i => F i
  change (∑ i ∈ s, F' i).coeff p = ∑ i ∈ s, (F' i).coeff p
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

/-- Monomial generators `x`, `y`, and `x^a y^b` in `(poly2Alg k).R`. -/
private noncomputable def polyMonom {k : Type} [Field k] (a b : ℕ) : (poly2Alg k).R :=
  AddMonoidAlgebra.single (a, b) (1 : k)

private noncomputable def polyX {k : Type} [Field k] : (poly2Alg k).R := polyMonom 1 0

private noncomputable def polyY {k : Type} [Field k] : (poly2Alg k).R := polyMonom 0 1

private theorem polyCoeff_polyMonom {k : Type} [Field k] (a b : ℕ) (p : ℕ × ℕ) :
    polyCoeff (polyMonom (k := k) a b) p = if (a, b) = p then 1 else 0 := by
  change (AddMonoidAlgebra.single (a, b) (1 : k)).coeff p = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem polyMonom_mul_polyMonom {k : Type} [Field k] (a b c d : ℕ) :
    polyMonom (k := k) a b * polyMonom c d = polyMonom (a + c) (b + d) := by
  change AddMonoidAlgebra.single (a, b) (1 : k) * AddMonoidAlgebra.single (c, d) (1 : k) =
    AddMonoidAlgebra.single (a + c, b + d) (1 : k)
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

private theorem polyMonom_mul_coeff {k : Type} [Field k] (a b : ℕ) (f : (poly2Alg k).R) (p : ℕ × ℕ) :
    polyCoeff (polyMonom a b * f) p =
      if a ≤ p.1 ∧ b ≤ p.2 then polyCoeff f (p.1 - a, p.2 - b) else 0 := by
  let f' : AddMonoidAlgebra k (ℕ × ℕ) := f
  change (AddMonoidAlgebra.single (a, b) (1 : k) * f').coeff p = _
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  by_cases hle : a ≤ p.1 ∧ b ≤ p.2
  · rw [if_pos hle]
    let q : ℕ × ℕ := (p.1 - a, p.2 - b)
    have hq : (a, b) + q = p := Prod.ext (Nat.add_sub_of_le hle.1) (Nat.add_sub_of_le hle.2)
    change (∑ r ∈ f'.coeff.support, if (a, b) + r = p then 1 * f'.coeff r else 0) = f'.coeff q
    by_cases hmem : q ∈ f'.coeff.support
    · rw [Finset.sum_eq_single q]
      · rw [if_pos hq, one_mul]
      · intro r _ hr
        rw [if_neg]
        intro hEq; apply hr
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        exact Prod.ext (by dsimp only [q]; omega) (by dsimp only [q]; omega)
      · intro h; exact absurd hmem h
    · have hfz : f'.coeff q = 0 := by
        by_contra hnz; exact hmem (Finsupp.mem_support_iff.mpr hnz)
      rw [hfz]
      refine Finset.sum_eq_zero (fun r hr => ?_)
      split_ifs with hEq
      · exfalso; apply hmem
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        have : r = q := Prod.ext (by dsimp only [q]; omega) (by dsimp only [q]; omega)
        rwa [← this]
      · rfl
  · rw [if_neg hle]
    change (∑ r ∈ f'.coeff.support, if (a, b) + r = p then 1 * f'.coeff r else 0) = 0
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [if_neg]
    intro hEq; apply hle
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact ⟨by omega, by omega⟩

private theorem polyX_mul_coeff_zero {k : Type} [Field k] (f : (poly2Alg k).R) (b : ℕ) :
    polyCoeff (polyX * f) (0, b) = 0 := by
  unfold polyX; rw [polyMonom_mul_coeff]; simp

private theorem polyX_mul_coeff_succ {k : Type} [Field k] (f : (poly2Alg k).R) (a b : ℕ) :
    polyCoeff (polyX * f) (a + 1, b) = polyCoeff f (a, b) := by
  unfold polyX; rw [polyMonom_mul_coeff]; simp

private theorem polyY_mul_coeff_zero {k : Type} [Field k] (f : (poly2Alg k).R) (a : ℕ) :
    polyCoeff (polyY * f) (a, 0) = 0 := by
  unfold polyY; rw [polyMonom_mul_coeff]; simp

private theorem polyY_mul_coeff_succ {k : Type} [Field k] (f : (poly2Alg k).R) (a b : ℕ) :
    polyCoeff (polyY * f) (a, b + 1) = polyCoeff f (a, b) := by
  unfold polyY; rw [polyMonom_mul_coeff]; simp

private theorem polyMonom_mul_inj {k : Type} [Field k] (a b : ℕ) :
    Function.Injective (fun f : (poly2Alg k).R => polyMonom a b * f) := by
  intro f g h
  apply poly_ext; rintro ⟨c, d⟩
  have h1 := congrArg (fun z : (poly2Alg k).R => polyCoeff z (a + c, b + d)) h
  rw [polyMonom_mul_coeff, polyMonom_mul_coeff, if_pos ⟨Nat.le_add_right a c, Nat.le_add_right b d⟩,
    if_pos ⟨Nat.le_add_right a c, Nat.le_add_right b d⟩] at h1
  simpa using h1

private theorem polyX_mul_inj {k : Type} [Field k] :
    Function.Injective (fun f : (poly2Alg k).R => polyX * f) :=
  polyMonom_mul_inj 1 0

private theorem polyY_mul_inj {k : Type} [Field k] :
    Function.Injective (fun f : (poly2Alg k).R => polyY * f) :=
  polyMonom_mul_inj 0 1

private theorem poly_proj_coeff {k : Type} [Field k] (n : ℕ) (f : (poly2Alg k).R) (p : ℕ × ℕ) :
    polyCoeff ((poly2Alg k).proj n f) p = if p.1 + p.2 = n then polyCoeff f p else 0 := by
  change ((polyCoeff f).filter (fun q : ℕ × ℕ => q.1 + q.2 = n)) p = _
  rw [Finsupp.filter_apply]

private theorem selfMod_poly_proj_nonneg {k : Type} [Field k] (n : ℤ) (hn : 0 ≤ n) (f : (selfMod (poly2Alg k)).M) :
    (selfMod (poly2Alg k)).proj n f = toSelfMod ((poly2Alg k).proj n.toNat (ofSelfMod f)) := by
  change (if 0 ≤ n then (poly2Alg k).proj n.toNat else 0) (ofSelfMod f) = _
  rw [if_pos hn]; rfl

private theorem selfMod_poly_proj_neg {k : Type} [Field k] (n : ℤ) (hn : n < 0) (f : (selfMod (poly2Alg k)).M) :
    (selfMod (poly2Alg k)).proj n f = 0 := by
  change (if 0 ≤ n then (poly2Alg k).proj n.toNat else 0) (ofSelfMod f) = 0
  rw [if_neg (by omega)]; rfl

private theorem selfMod_poly_proj_eq_self_iff {k : Type} [Field k] (n : ℤ) (f : (poly2Alg k).R) :
    (selfMod (poly2Alg k)).proj n (toSelfMod f) = toSelfMod f ↔
      ∀ p : ℕ × ℕ, polyCoeff f p ≠ 0 → (p.1 + p.2 : ℤ) = n := by
  by_cases hn : 0 ≤ n
  · rw [selfMod_poly_proj_nonneg n hn]
    constructor
    · intro h p hp
      have h1 := congrArg (fun g => polyCoeff (ofSelfMod g) p) h
      change polyCoeff ((poly2Alg k).proj n.toNat f) p = polyCoeff f p at h1
      rw [poly_proj_coeff] at h1
      by_contra hne
      have hne' : ¬ (p.1 + p.2 = n.toNat) := by omega
      rw [if_neg hne'] at h1
      exact hp h1.symm
    · intro h
      change (poly2Alg k).proj n.toNat f = f
      apply poly_ext; intro p
      rw [poly_proj_coeff]
      split_ifs with hp
      · rfl
      · by_contra hnz
        have hdeg := h p (Ne.symm hnz)
        omega
  · rw [selfMod_poly_proj_neg n (by omega)]
    constructor
    · intro h p hp
      have h0 : f = 0 := h.symm
      rw [h0, polyCoeff_zero] at hp
      exact absurd rfl hp
    · intro h
      symm
      change f = 0
      apply poly_ext; intro p
      by_contra hnz
      have hdeg := h p hnz
      omega

private theorem polyMonom_proj {k : Type} [Field k] (a b : ℕ) :
    (poly2Alg k).proj (a + b) (polyMonom a b) = polyMonom a b := by
  apply poly_ext; intro p
  rw [poly_proj_coeff, polyCoeff_polyMonom]
  by_cases hEq : (a, b) = p
  · subst hEq; simp
  · simp [hEq]

private theorem polyX_proj {k : Type} [Field k] : (poly2Alg k).proj 1 polyX = polyX :=
  polyMonom_proj 1 0

private theorem polyY_proj {k : Type} [Field k] : (poly2Alg k).proj 1 polyY = polyY :=
  polyMonom_proj 0 1

private noncomputable def polyDivY {k : Type} [Field k] (f : (poly2Alg k).R) : (poly2Alg k).R :=
  polyOfCoeff ((polyCoeff f).comapDomain (fun p : ℕ × ℕ => (p.1, p.2 + 1)) (by
    rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [Prod.mk.injEq, Nat.succ.injEq] at h
    exact Prod.ext h.1 h.2))

private theorem polyDivY_coeff {k : Type} [Field k] (f : (poly2Alg k).R) (a b : ℕ) :
    polyCoeff (polyDivY f) (a, b) = polyCoeff f (a, b + 1) :=
  Finsupp.comapDomain_apply _ _ _ _

private theorem polyY_mul_polyDivY {k : Type} [Field k] (f : (poly2Alg k).R)
    (h0 : ∀ a, polyCoeff f (a, 0) = 0) : polyY * polyDivY f = f := by
  apply poly_ext; rintro ⟨a, b⟩
  cases b with
  | zero => rw [polyY_mul_coeff_zero, h0]
  | succ b => rw [polyY_mul_coeff_succ, polyDivY_coeff]

private theorem polyX_mul_eq_polyY_mul {k : Type} [Field k] (f g : (poly2Alg k).R)
    (h : polyX * f = polyY * g) : ∃ u : (poly2Alg k).R, f = polyY * u ∧ g = polyX * u := by
  have hf : f = polyY * polyDivY f := (polyY_mul_polyDivY f (fun a => by
    have h1 := congrArg (fun z => polyCoeff z (a + 1, 0)) h
    rw [polyX_mul_coeff_succ, polyY_mul_coeff_zero] at h1
    exact h1)).symm
  refine ⟨polyDivY f, hf, ?_⟩
  apply polyY_mul_inj
  calc polyY * g = polyX * f := h.symm
    _ = polyX * (polyY * polyDivY f) := by conv_lhs => rw [hf]
    _ = polyY * (polyX * polyDivY f) := by ring

private theorem poly_deg0_eq_zero_iff {k : Type} [Field k] (f : (poly2Alg k).R) :
    (poly2Alg k).deg0 f = 0 ↔ ∃ a b : (poly2Alg k).R, polyX * a + polyY * b = f := by
  constructor
  · intro hf0
    let a : (poly2Alg k).R := polyOfCoeff
      ((polyCoeff f).comapDomain (fun p : ℕ × ℕ => (p.1 + 1, p.2)) (by
        rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq, Nat.succ.injEq] at h
        exact Prod.ext h.1 h.2))
    let b : (poly2Alg k).R := polyOfCoeff
      (((polyCoeff f).filter (fun p : ℕ × ℕ => p.1 = 0)).comapDomain (fun p : ℕ × ℕ => (p.1, p.2 + 1)) (by
        rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq, Nat.succ.injEq] at h
        exact Prod.ext h.1 h.2))
    refine ⟨a, b, ?_⟩
    apply poly_ext; rintro ⟨c, d⟩
    rw [polyCoeff_add]
    cases c with
    | zero =>
      rw [polyX_mul_coeff_zero, zero_add]
      cases d with
      | zero =>
        rw [polyY_mul_coeff_zero]
        exact hf0.symm
      | succ d =>
        rw [polyY_mul_coeff_succ]
        exact (Finsupp.comapDomain_apply _ _ _ _).trans (by rw [Finsupp.filter_apply, if_pos rfl])
    | succ c =>
      rw [polyX_mul_coeff_succ]
      cases d with
      | zero =>
        rw [polyY_mul_coeff_zero, add_zero]
        exact Finsupp.comapDomain_apply _ _ _ _
      | succ d =>
        rw [polyY_mul_coeff_succ]
        have ha : polyCoeff a (c, d + 1) = polyCoeff f (c + 1, d + 1) := Finsupp.comapDomain_apply _ _ _ _
        have hb : polyCoeff b (c + 1, d) = 0 := by
          exact (Finsupp.comapDomain_apply _ _ _ _).trans (by rw [Finsupp.filter_apply, if_neg (Nat.succ_ne_zero c)])
        rw [ha, hb, add_zero]
  · rintro ⟨a, b, rfl⟩
    change polyCoeff (polyX * a + polyY * b) (0, 0) = 0
    rw [polyCoeff_add, polyX_mul_coeff_zero, polyY_mul_coeff_zero, add_zero]

/-- Explicit `k`-linear equivalence between degree-`n` polynomials in `k[x, y]` and `Fin (n + 1) → k`. -/
private noncomputable def polyPieceEquivNat {k : Type} [Field k] (n : ℕ) :
    (selfMod (poly2Alg k)).piece (n : ℤ) ≃ₗ[k] (Fin (n + 1) → k) where
  toFun f r := polyCoeff (ofSelfMod f.1) (n - r.1, r.1)
  map_add' _ _ := by ext r; exact polyCoeff_add _ _ _
  map_smul' _ _ := by ext r; exact polyCoeff_smul _ _ _
  invFun c := ⟨toSelfMod (∑ r : Fin (n + 1), c r • polyMonom (n - r.1) r.1),
    ⟨toSelfMod (∑ r : Fin (n + 1), c r • polyMonom (n - r.1) r.1), by
      rw [selfMod_poly_proj_nonneg (n : ℤ) (Int.natCast_nonneg n), Int.toNat_natCast]
      change (poly2Alg k).proj n (∑ r : Fin (n + 1), c r • polyMonom (n - r.1) r.1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [map_smul]
      have hdeg : n - r.1 + r.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)
      have hmp := polyMonom_proj (k := k) (n - r.1) r.1
      rw [hdeg] at hmp
      rw [hmp]⟩⟩
  left_inv f := by
    apply Subtype.ext
    change ∑ r : Fin (n + 1), polyCoeff (ofSelfMod f.1) (n - r.1, r.1) • polyMonom (n - r.1) r.1 = ofSelfMod f.1
    apply poly_ext; rintro ⟨a, b⟩
    have hfdeg : ∀ p, polyCoeff (ofSelfMod f.1) p ≠ 0 → (p.1 + p.2 : ℤ) = n := by
      rcases f.2 with ⟨g, hg⟩
      have hproj : (selfMod (poly2Alg k)).proj (n : ℤ) (toSelfMod (ofSelfMod f.1)) = toSelfMod (ofSelfMod f.1) := by
        change (selfMod (poly2Alg k)).proj (n : ℤ) f.1 = f.1
        rw [← hg, (selfMod (poly2Alg k)).proj_idem]
      exact (selfMod_poly_proj_eq_self_iff (n : ℤ) (ofSelfMod f.1)).mp hproj
    rw [polyCoeff_sum]
    by_cases hab : a + b = n
    · have hb : b < n + 1 := by omega
      rw [Finset.sum_eq_single ⟨b, hb⟩]
      · rw [polyCoeff_smul, polyCoeff_polyMonom]
        dsimp only
        have hnb : (n - b, b) = (a, b) := Prod.ext (by omega) rfl
        rw [if_pos hnb, mul_one, hnb]
      · intro r _ hr
        rw [polyCoeff_smul, polyCoeff_polyMonom, if_neg, mul_zero]
        intro hEq; apply hr; exact Fin.ext (congrArg Prod.snd hEq)
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hfz : polyCoeff (ofSelfMod f.1) (a, b) = 0 := by
        by_contra hnz; exact hab (by have := hfdeg (a, b) hnz; omega)
      rw [hfz]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [polyCoeff_smul, polyCoeff_polyMonom, if_neg, mul_zero]
      intro hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      omega
  right_inv c := by
    ext r
    change polyCoeff (∑ j : Fin (n + 1), c j • polyMonom (n - j.1) j.1) (n - r.1, r.1) = c r
    rw [polyCoeff_sum, Finset.sum_eq_single r]
    · rw [polyCoeff_smul, polyCoeff_polyMonom, if_pos rfl, mul_one]
    · intro j _ hj
      rw [polyCoeff_smul, polyCoeff_polyMonom, if_neg, mul_zero]
      intro hEq; exact hj (Fin.ext (congrArg Prod.snd hEq))
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem polyPiece_finite {k : Type} [Field k] (n : ℤ) :
    Module.Finite k ((selfMod (poly2Alg k)).piece n) := by
  by_cases hn : 0 ≤ n
  · have heq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← heq]
    exact Module.Finite.equiv (polyPieceEquivNat n.toNat).symm
  · have : Subsingleton ((selfMod (poly2Alg k)).piece n) := Subsingleton.intro (fun x y => by
      apply Subtype.ext
      rcases x.2 with ⟨gx, hgx⟩
      rcases y.2 with ⟨gy, hgy⟩
      rw [← hgx, ← hgy, selfMod_poly_proj_neg n (by omega), selfMod_poly_proj_neg n (by omega)])
    exact Module.Finite.equiv (subsingletonEquivFin0 (k := k)).symm

private theorem polyPiece_finrank {k : Type} [Field k] (n : ℤ) :
    Module.finrank k ((selfMod (poly2Alg k)).piece n) = if 0 ≤ n then n.toNat + 1 else 0 := by
  split_ifs with hn
  · have heq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    conv_lhs => rw [← heq]
    rw [(polyPieceEquivNat n.toNat).finrank_eq, Module.finrank_fin_fun]
  · have : Subsingleton ((selfMod (poly2Alg k)).piece n) := Subsingleton.intro (fun x y => by
      apply Subtype.ext
      rcases x.2 with ⟨gx, hgx⟩
      rcases y.2 with ⟨gy, hgy⟩
      rw [← hgx, ← hgy, selfMod_poly_proj_neg n (by omega), selfMod_poly_proj_neg n (by omega)])
    exact (subsingletonEquivFin0 (k := k)).finrank_eq.trans (Module.finrank_fin_fun k)

/-- Explicit Koszul resolution of `k(-m) = shiftMod (-m) (residueMod (poly2Alg k))`. -/
private abbrev koszulIdx : ℕ → Type
  | 0 => Unit
  | 1 => Bool
  | 2 => Unit
  | _ + 3 => Empty

private abbrev koszulDeg (m : ℤ) : (n : ℕ) → koszulIdx n → ℤ
  | 0, _ => m
  | 1, _ => m + 1
  | 2, _ => m + 2
  | _ + 3, _ => 0

private noncomputable def koszulD {k : Type} [Field k] (m : ℤ) :
    (n : ℕ) → GrHom (grFreeMod (poly2Alg k) (koszulIdx (n + 1)) (koszulDeg m (n + 1)))
      (grFreeMod (poly2Alg k) (koszulIdx n) (koszulDeg m n))
  | 0 =>
    grFreeLift (fun b : Bool => grFreeSingle () (if b then polyY else polyX)) (fun b => by
      rw [grFree_proj_single]
      have h1 : 0 ≤ (m + 1) - m := by omega
      have h2 : ((m + 1) - m).toNat = 1 := by omega
      rw [if_pos h1, h2]
      cases b <;> simp [polyX_proj, polyY_proj])
  | 1 =>
    grFreeLift (fun _ : Unit => grFreeSingle false (-polyY) + grFreeSingle true polyX) (fun _ => by
      rw [map_add, grFree_proj_single, grFree_proj_single]
      have h1 : 0 ≤ (m + 2) - (m + 1) := by omega
      have h2 : ((m + 2) - (m + 1)).toNat = 1 := by omega
      dsimp only [koszulDeg]
      rw [if_pos h1, if_pos h1, h2, map_neg, polyY_proj, polyX_proj])
  | _ + 2 => 0

private noncomputable def koszulAug {k : Type} [Field k] (m : ℤ) :
    GrHom (grFreeMod (poly2Alg k) (koszulIdx 0) (koszulDeg m 0))
      (shiftMod (-m) (residueMod (poly2Alg k))) :=
  grFreeLift (fun _ : Unit => (1 : k)) (fun _ => by
    change (if m + (-m) = 0 then LinearMap.id else (0 : k →ₗ[k] k)) (1 : k) = (1 : k)
    rw [if_pos (by omega)]; rfl)

private theorem koszulD0_apply {k : Type} [Field k] (m : ℤ)
    (y : (grFreeMod (poly2Alg k) (koszulIdx 1) (koszulDeg m 1)).M) :
    (koszulD m 0).toLinearMap y =
      grFreeSingle () (polyX * grFreeToFinsupp y false + polyY * grFreeToFinsupp y true) := by
  have hy : y = grFreeSingle false (grFreeToFinsupp y false) + grFreeSingle true (grFreeToFinsupp y true) := by
    apply grFree_ext; rintro (_ | _) <;>
    · change grFreeToFinsupp y _ = Finsupp.single false _ _ + Finsupp.single true _ _
      simp
  conv_lhs => rw [hy]
  rw [map_add, ← grFree_smul_single (grFreeToFinsupp y false) false,
    ← grFree_smul_single (grFreeToFinsupp y true) true, map_smul, map_smul]
  have hf0 : (koszulD (k := k) m 0).toLinearMap (grFreeSingle false 1) = grFreeSingle () polyX := by
    unfold koszulD; exact grFreeLift_single_one _ _ false
  have ht0 : (koszulD (k := k) m 0).toLinearMap (grFreeSingle true 1) = grFreeSingle () polyY := by
    unfold koszulD; exact grFreeLift_single_one _ _ true
  rw [hf0, ht0]
  apply grFree_ext; intro u; cases u
  change grFreeToFinsupp y false * Finsupp.single () polyX () +
      grFreeToFinsupp y true * Finsupp.single () polyY () =
    Finsupp.single () (polyX * grFreeToFinsupp y false + polyY * grFreeToFinsupp y true) ()
  simp only [Finsupp.single_eq_same]
  ring

private theorem koszulD1_apply {k : Type} [Field k] (m : ℤ)
    (y : (grFreeMod (poly2Alg k) (koszulIdx 2) (koszulDeg m 2)).M) :
    (koszulD m 1).toLinearMap y =
      grFreeSingle false (-polyY * grFreeToFinsupp y ()) +
        grFreeSingle true (polyX * grFreeToFinsupp y ()) := by
  have hy : y = grFreeSingle () (grFreeToFinsupp y ()) := by
    apply grFree_ext; intro u; cases u
    change grFreeToFinsupp y () = Finsupp.single () (grFreeToFinsupp y ()) ()
    simp
  conv_lhs => rw [hy]
  rw [← grFree_smul_single (grFreeToFinsupp y ()) (), map_smul]
  have h1 : (koszulD (k := k) m 1).toLinearMap (grFreeSingle () 1) =
      grFreeSingle false (-polyY) + grFreeSingle true polyX := by
    unfold koszulD; exact grFreeLift_single_one _ _ ()
  rw [h1]
  apply grFree_ext; rintro (_ | _)
  · change grFreeToFinsupp y () * (Finsupp.single false (-polyY) false + Finsupp.single true polyX false) =
      Finsupp.single false (-polyY * grFreeToFinsupp y ()) false +
        Finsupp.single true (polyX * grFreeToFinsupp y ()) false
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : false ≠ true), add_zero]
    ring
  · change grFreeToFinsupp y () * (Finsupp.single false (-polyY) true + Finsupp.single true polyX true) =
      Finsupp.single false (-polyY * grFreeToFinsupp y ()) true +
        Finsupp.single true (polyX * grFreeToFinsupp y ()) true
    simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : true ≠ false), zero_add]
    ring

private noncomputable def koszulRes {k : Type} [Field k] (m : ℤ) :
    GrFreeRes (shiftMod (-m) (residueMod (poly2Alg k))) where
  idx := koszulIdx
  deg := koszulDeg m
  d := koszulD m
  aug := koszulAug m
  aug_surj c := by
    let r : (poly2Alg k).R := algebraMap k (poly2Alg k).R c
    refine ⟨grFreeSingle () r, ?_⟩
    rw [← grFree_smul_single r (), map_smul]
    have h1 : (koszulAug (k := k) m).toLinearMap (grFreeSingle () 1) = (show (shiftMod (-m) (residueMod (poly2Alg k))).M from (1 : k)) := by
      unfold koszulAug; exact grFreeLift_single_one _ _ ()
    rw [h1]
    change (poly2Alg k).deg0 r * (1 : k) = c
    rw [mul_one]
    exact (poly2Alg k).deg0_alg c
  exact_zero x := by
    let f : (poly2Alg k).R := grFreeToFinsupp x ()
    have hx : x = grFreeSingle () f := by
      apply grFree_ext; intro u; cases u
      change f = Finsupp.single () f ()
      simp
    have haug : (koszulAug m).toLinearMap x = (poly2Alg k).deg0 f := by
      rw [hx, ← grFree_smul_single f (), map_smul]
      have h1 : (koszulAug (k := k) m).toLinearMap (grFreeSingle () 1) = (show (shiftMod (-m) (residueMod (poly2Alg k))).M from (1 : k)) := by
        unfold koszulAug; exact grFreeLift_single_one _ _ ()
      rw [h1]
      change (poly2Alg k).deg0 f * (1 : k) = (poly2Alg k).deg0 f
      rw [mul_one]
    constructor
    · intro h0
      rw [haug] at h0
      rcases (poly_deg0_eq_zero_iff f).mp h0 with ⟨a, b, hab⟩
      refine ⟨grFreeSingle false a + grFreeSingle true b, ?_⟩
      rw [koszulD0_apply, hx]
      have hfa : grFreeToFinsupp (grFreeSingle (A := poly2Alg k) (deg := koszulDeg m 1) false a +
          grFreeSingle true b) false = a := by
        change (Finsupp.single false a + Finsupp.single true b) false = a; simp
      have hfb : grFreeToFinsupp (grFreeSingle (A := poly2Alg k) (deg := koszulDeg m 1) false a +
          grFreeSingle true b) true = b := by
        change (Finsupp.single false a + Finsupp.single true b) true = b; simp
      rw [hfa, hfb, hab]
    · rintro ⟨y, rfl⟩
      rw [koszulD0_apply]
      have h1 : (koszulAug m).toLinearMap (grFreeSingle () (polyX * grFreeToFinsupp y false + polyY * grFreeToFinsupp y true)) =
          (poly2Alg k).deg0 (polyX * grFreeToFinsupp y false + polyY * grFreeToFinsupp y true) := by
        rw [← grFree_smul_single _ (), map_smul]
        have h2 : (koszulAug (k := k) m).toLinearMap (grFreeSingle () 1) = (show (shiftMod (-m) (residueMod (poly2Alg k))).M from (1 : k)) := by
          unfold koszulAug; exact grFreeLift_single_one _ _ ()
        rw [h2]
        change (poly2Alg k).deg0 _ * (1 : k) = _
        rw [mul_one]
      rw [h1]
      change (poly2Alg k).deg0 _ = (0 : k)
      exact (poly_deg0_eq_zero_iff _).mpr ⟨_, _, rfl⟩
  exact_succ n x := by
    cases n with
    | zero =>
      constructor
      · intro hx0
        rw [koszulD0_apply] at hx0
        have heq0 : polyX * grFreeToFinsupp x false + polyY * grFreeToFinsupp x true = 0 := by
          have h1 := congrArg (fun z => grFreeToFinsupp z ()) hx0
          change Finsupp.single () (polyX * grFreeToFinsupp x false + polyY * grFreeToFinsupp x true) () = 0 at h1
          simpa using h1
        have heq : polyX * grFreeToFinsupp x false = polyY * (-grFreeToFinsupp x true) := by
          rw [mul_neg]; exact eq_neg_of_add_eq_zero_left heq0
        rcases polyX_mul_eq_polyY_mul _ _ heq with ⟨u, huf, hug⟩
        refine ⟨grFreeSingle () (-u), ?_⟩
        rw [koszulD1_apply]
        have hu : grFreeToFinsupp (grFreeSingle (A := poly2Alg k) (deg := koszulDeg m 2) () (-u)) () = -u := by
          change Finsupp.single () (-u) () = -u; simp
        rw [hu]
        apply grFree_ext; rintro (_ | _)
        · change Finsupp.single false (-polyY * -u) false + Finsupp.single true (polyX * -u) false =
            grFreeToFinsupp x false
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : false ≠ true), add_zero, neg_mul_neg, huf]
        · change Finsupp.single false (-polyY * -u) true + Finsupp.single true (polyX * -u) true =
            grFreeToFinsupp x true
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : true ≠ false), zero_add, mul_neg, ← hug, neg_neg]
      · rintro ⟨y, rfl⟩
        rw [koszulD0_apply, koszulD1_apply]
        have hf : grFreeToFinsupp (grFreeSingle (A := poly2Alg k) (deg := koszulDeg m 1) false (-polyY * grFreeToFinsupp y ()) +
            grFreeSingle true (polyX * grFreeToFinsupp y ())) false = -polyY * grFreeToFinsupp y () := by
          change Finsupp.single false (-polyY * grFreeToFinsupp y ()) false + Finsupp.single true (polyX * grFreeToFinsupp y ()) false = _
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : false ≠ true), add_zero]
        have ht : grFreeToFinsupp (grFreeSingle (A := poly2Alg k) (deg := koszulDeg m 1) false (-polyY * grFreeToFinsupp y ()) +
            grFreeSingle true (polyX * grFreeToFinsupp y ())) true = polyX * grFreeToFinsupp y () := by
          change Finsupp.single false (-polyY * grFreeToFinsupp y ()) true + Finsupp.single true (polyX * grFreeToFinsupp y ()) true = _
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : true ≠ false), zero_add]
        rw [hf, ht]
        apply grFree_ext; intro u; cases u
        change Finsupp.single () (polyX * (-polyY * grFreeToFinsupp y ()) + polyY * (polyX * grFreeToFinsupp y ())) () = 0
        rw [Finsupp.single_eq_same]
        ring
    | succ n =>
      cases n with
      | zero =>
        constructor
        · intro hx0
          refine ⟨0, ?_⟩
          rw [koszulD1_apply] at hx0
          have h1 := congrArg (fun z => grFreeToFinsupp z true) hx0
          change Finsupp.single false (-polyY * grFreeToFinsupp x ()) true + Finsupp.single true (polyX * grFreeToFinsupp x ()) true = 0 at h1
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : true ≠ false), zero_add] at h1
          have hxzero : grFreeToFinsupp x () = 0 := polyX_mul_inj (by dsimp only; rw [h1, mul_zero])
          rw [map_zero]
          apply grFree_ext; intro u; cases u
          exact hxzero.symm
        · rintro ⟨y, rfl⟩
          change (koszulD m 1).toLinearMap 0 = 0
          exact map_zero _
      | succ n =>
        constructor
        · intro _
          refine ⟨0, ?_⟩
          apply grFree_ext; intro u; exact Empty.elim u
        · rintro ⟨y, rfl⟩
          change (0 : GrHom _ _).toLinearMap _ = 0; rfl

/-- Exact Koszul vanishing for `A(-d)` on `ℙ¹_k`: `Ext^j(k(-m), A(-d)) = 0` for all `j` and `m ≥ d - 1`. -/
private theorem koszul_ext_subsingleton {k : Type} [Field k] (d : ℤ) (j : ℕ) (m : ℤ)
    (hm : m ≥ d - 1) (resK : GrFreeRes (shiftMod (-m) (residueMod (poly2Alg k)))) :
    Subsingleton (GrExtOfRes resK (shiftMod (-d) (selfMod (poly2Alg k))) j) := by
  let N := shiftMod (-d) (selfMod (poly2Alg k))
  let e := grExtEquivOfRes resK (koszulRes m) N j
  suffices Subsingleton (GrExtOfRes (koszulRes m) N j) from e.injective.subsingleton
  cases j with
  | zero =>
    refine Subsingleton.intro (fun x y => ?_)
    suffices ∀ z : GrExtOfRes (koszulRes m) N 0, z = 0 by rw [this x, this y]
    intro z
    induction z using Submodule.Quotient.induction_on with | _ φ =>
    rcases φ with ⟨φ, hφ⟩
    let φ' : GrHom (grFreeMod (poly2Alg k) Unit (fun _ => m)) N := φ
    change Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles (koszulRes m) N 0) = Submodule.Quotient.mk 0
    rw [Submodule.Quotient.eq, sub_zero]
    simp only [coboundaries, Submodule.mem_bot]
    apply Subtype.ext
    apply grFreeHom_ext; intro u
    have hu : u = () := rfl
    rw [hu]
    have h0 : (φ'.comp (koszulD m 0)).toLinearMap (grFreeSingle false 1) = 0 :=
      congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle false 1)) hφ
    have hf0 : (koszulD (k := k) m 0).toLinearMap (grFreeSingle false 1) = grFreeSingle () polyX := by
      unfold koszulD; exact grFreeLift_single_one _ _ false
    change φ'.toLinearMap ((koszulD m 0).toLinearMap (grFreeSingle false 1)) = 0 at h0
    rw [hf0, ← grFree_smul_single polyX (), map_smul] at h0
    exact polyX_mul_inj (by change polyX * ofSelfMod (φ'.toLinearMap (grFreeSingle () 1)) = polyX * 0; rw [mul_zero]; exact h0)
  | succ j =>
    cases j with
    | zero =>
      refine Subsingleton.intro (fun x y => ?_)
      suffices ∀ z : GrExtOfRes (koszulRes m) N 1, z = 0 by rw [this x, this y]
      intro z
      induction z using Submodule.Quotient.induction_on with | _ φ =>
      rcases φ with ⟨φ, hφ⟩
      let φ' : GrHom (grFreeMod (poly2Alg k) Bool (fun _ => m + 1)) N := φ
      change Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles (koszulRes m) N 1) = Submodule.Quotient.mk 0
      rw [Submodule.Quotient.eq, sub_zero]
      have h0 : (φ'.comp (koszulD m 1)).toLinearMap (grFreeSingle () 1) = 0 :=
        congrArg (fun g : GrHom _ _ => g.toLinearMap (grFreeSingle () 1)) hφ
      have hd1 : (koszulD (k := k) m 1).toLinearMap (grFreeSingle () 1) =
          grFreeSingle false (-polyY) + grFreeSingle true polyX := by
        unfold koszulD; exact grFreeLift_single_one _ _ ()
      change φ'.toLinearMap ((koszulD m 1).toLinearMap (grFreeSingle () 1)) = 0 at h0
      rw [hd1, map_add, ← grFree_smul_single (-polyY) false, ← grFree_smul_single polyX true,
        map_smul, map_smul] at h0
      let g : (poly2Alg k).R := ofSelfMod (φ'.toLinearMap (grFreeSingle false 1))
      let h : (poly2Alg k).R := ofSelfMod (φ'.toLinearMap (grFreeSingle true 1))
      have heq : polyX * h = polyY * g := by
        have h0' : (-polyY) * g + polyX * h = 0 := h0
        rw [neg_mul, neg_add_eq_zero] at h0'
        exact h0'.symm
      rcases polyX_mul_eq_polyY_mul h g heq with ⟨u, hu_h, hu_g⟩
      have hu_homog : N.proj m (toSelfMod u) = toSelfMod u := by
        change (selfMod (poly2Alg k)).proj (m + (-d)) (toSelfMod u) = toSelfMod u
        rw [selfMod_poly_proj_eq_self_iff]
        intro p hp
        have hg_homog : (selfMod (poly2Alg k)).proj (m + 1 + (-d)) (toSelfMod g) = toSelfMod g := by
          have h1 := φ'.map_proj (m + 1) (grFreeSingle false 1)
          rw [grFree_proj_single_one] at h1
          exact h1
        have h1 : polyCoeff (polyX * u) (p.1 + 1, p.2) ≠ 0 := by rwa [polyX_mul_coeff_succ]
        rw [← hu_g] at h1
        have hdeg := (selfMod_poly_proj_eq_self_iff _ g).mp hg_homog (p.1 + 1, p.2) h1
        omega
      let ψ : GrHom (grFreeMod (poly2Alg k) (koszulIdx 0) (koszulDeg m 0)) N :=
        grFreeLift (fun _ : Unit => toSelfMod u) (fun _ => hu_homog)
      refine ⟨ψ, ?_⟩
      apply grFreeHom_ext; rintro (_ | _)
      · change ψ.toLinearMap ((koszulD m 0).toLinearMap (grFreeSingle false 1)) = toSelfMod g
        have hf0 : (koszulD (k := k) m 0).toLinearMap (grFreeSingle false 1) = grFreeSingle () polyX := by
          unfold koszulD; exact grFreeLift_single_one _ _ false
        rw [hf0, ← grFree_smul_single polyX (), map_smul]
        have hψ : ψ.toLinearMap (grFreeSingle () 1) = toSelfMod u := grFreeLift_single_one _ _ ()
        rw [hψ]; exact hu_g.symm
      · change ψ.toLinearMap ((koszulD m 0).toLinearMap (grFreeSingle true 1)) = toSelfMod h
        have ht0 : (koszulD (k := k) m 0).toLinearMap (grFreeSingle true 1) = grFreeSingle () polyY := by
          unfold koszulD; exact grFreeLift_single_one _ _ true
        rw [ht0, ← grFree_smul_single polyY (), map_smul]
        have hψ : ψ.toLinearMap (grFreeSingle () 1) = toSelfMod u := grFreeLift_single_one _ _ ()
        rw [hψ]; exact hu_h.symm
    | succ j =>
      cases j with
      | zero =>
        refine Subsingleton.intro (fun x y => ?_)
        suffices ∀ z : GrExtOfRes (koszulRes m) N 2, z = 0 by rw [this x, this y]
        intro z
        induction z using Submodule.Quotient.induction_on with | _ φ =>
        rcases φ with ⟨φ, hφ⟩
        let φ' : GrHom (grFreeMod (poly2Alg k) Unit (fun _ => m + 2)) N := φ
        change Submodule.Quotient.mk (⟨φ, hφ⟩ : cocycles (koszulRes m) N 2) = Submodule.Quotient.mk 0
        rw [Submodule.Quotient.eq, sub_zero]
        let f : (poly2Alg k).R := ofSelfMod (φ'.toLinearMap (grFreeSingle () 1))
        have hf_homog : (selfMod (poly2Alg k)).proj (m + 2 + (-d)) (toSelfMod f) = toSelfMod f := by
          have h1 := φ'.map_proj (m + 2) (grFreeSingle () 1)
          rw [grFree_proj_single_one] at h1
          exact h1
        have hf_deg0 : (poly2Alg k).deg0 f = 0 := by
          change polyCoeff f (0, 0) = 0
          by_contra hnz
          have hdeg := (selfMod_poly_proj_eq_self_iff _ f).mp hf_homog (0, 0) hnz
          omega
        rcases (poly_deg0_eq_zero_iff f).mp hf_deg0 with ⟨a, b, hab⟩
        have hpos1 : 0 ≤ m + 1 + (-d) := by omega
        have hpos2 : 0 ≤ m + 2 + (-d) := by omega
        let a' : (poly2Alg k).R := (poly2Alg k).proj (m + 1 + (-d)).toNat a
        let b' : (poly2Alg k).R := (poly2Alg k).proj (m + 1 + (-d)).toNat b
        have hab' : polyX * a' + polyY * b' = f := by
          have hproj : (poly2Alg k).proj (m + 2 + (-d)).toNat (polyX * a + polyY * b) = f := by
            rw [hab]
            have h1 := hf_homog
            rw [selfMod_poly_proj_nonneg _ hpos2] at h1
            exact h1
          rw [← hproj, map_add]
          congr 1
          · apply poly_ext; rintro ⟨c, e⟩
            rw [poly_proj_coeff]
            cases c with
            | zero => rw [polyX_mul_coeff_zero]; split_ifs <;> simp [polyX_mul_coeff_zero]
            | succ c =>
              rw [polyX_mul_coeff_succ, polyX_mul_coeff_succ, poly_proj_coeff]
              by_cases hdeg : c + e = (m + 1 + (-d)).toNat
              · rw [if_pos hdeg, if_pos (by omega)]
              · rw [if_neg hdeg, if_neg (by omega)]
          · apply poly_ext; rintro ⟨c, e⟩
            rw [poly_proj_coeff]
            cases e with
            | zero => rw [polyY_mul_coeff_zero]; split_ifs <;> simp [polyY_mul_coeff_zero]
            | succ e =>
              rw [polyY_mul_coeff_succ, polyY_mul_coeff_succ, poly_proj_coeff]
              by_cases hdeg : c + e = (m + 1 + (-d)).toNat
              · rw [if_pos hdeg, if_pos (by omega)]
              · rw [if_neg hdeg, if_neg (by omega)]
        let ψ : GrHom (grFreeMod (poly2Alg k) (koszulIdx 1) (koszulDeg m 1)) N :=
          grFreeLift (fun s : Bool => toSelfMod (if s then a' else -b')) (fun s => by
            cases s
            · change (selfMod (poly2Alg k)).proj (m + 1 + (-d)) (toSelfMod (-b')) = toSelfMod (-b')
              rw [selfMod_poly_proj_nonneg _ hpos1]
              change (poly2Alg k).proj (m + 1 + (-d)).toNat (-b') = -b'
              rw [map_neg, (poly2Alg k).proj_idem]
            · change (selfMod (poly2Alg k)).proj (m + 1 + (-d)) (toSelfMod a') = toSelfMod a'
              rw [selfMod_poly_proj_nonneg _ hpos1]
              exact (poly2Alg k).proj_idem _ _)
        refine ⟨ψ, ?_⟩
        apply grFreeHom_ext; intro u
        have hu : u = () := rfl
        rw [hu]
        change ψ.toLinearMap ((koszulD m 1).toLinearMap (grFreeSingle () 1)) = toSelfMod f
        have hd1 : (koszulD (k := k) m 1).toLinearMap (grFreeSingle () 1) =
            grFreeSingle false (-polyY) + grFreeSingle true polyX := by
          unfold koszulD; exact grFreeLift_single_one _ _ ()
        rw [hd1, map_add, ← grFree_smul_single (-polyY) false, ← grFree_smul_single polyX true,
          map_smul, map_smul]
        have hψf : ψ.toLinearMap (grFreeSingle false 1) = toSelfMod (-b') := grFreeLift_single_one _ _ false
        have hψt : ψ.toLinearMap (grFreeSingle true 1) = toSelfMod a' := grFreeLift_single_one _ _ true
        rw [hψf, hψt]
        have hres : (-polyY) * (-b') + polyX * a' = f := by rw [neg_mul_neg, add_comm, hab']
        exact hres
      | succ j =>
        exact grExt_subsingleton_of_isEmpty (koszulRes m) (j + 3) (by change IsEmpty Empty; infer_instance)

/-- Sharpness of the Koszul threshold: `finrank Ext^2(k(-(d-2)), A(-d)) = 1`. -/
private theorem koszul_ext2_finrank {k : Type} [Field k] (d : ℤ)
    (resK : GrFreeRes (shiftMod (-(d - 2)) (residueMod (poly2Alg k)))) :
    Module.finrank k (GrExtOfRes resK (shiftMod (-d) (selfMod (poly2Alg k))) 2) = 1 := by
  let N := shiftMod (-d) (selfMod (poly2Alg k))
  let e1 := grExtEquivOfRes resK (koszulRes (d - 2)) N 2
  rw [e1.finrank_eq]
  have hcob_bot : coboundaries (koszulRes (d - 2)) N 2 = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hψ0 : ψ = 0 := by
      apply grFreeHom_ext; intro b
      have hproj := ψ.map_proj ((koszulRes (d - 2)).deg 1 b) (grFreeSingle b 1)
      rw [grFree_proj_single_one] at hproj
      change ψ.toLinearMap (grFreeSingle b 1) = 0
      rw [← hproj]
      exact selfMod_poly_proj_neg (d - 2 + 1 + (-d)) (by omega) _
    have h1 : φ = ψ.comp (koszulD (d - 2) 1) := hψ.symm
    change φ = 0
    rw [h1, hψ0]
    exact grHom_ext (fun _ => rfl)
  have hcoc_top : cocycles (koszulRes (d - 2)) N 2 = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    change φ.comp (0 : GrHom _ _) = 0
    exact grHom_ext (fun _ => map_zero φ.toLinearMap)
  let e2 : GrExtOfRes (koszulRes (d - 2)) N 2 ≃ₗ[k] cocycles (koszulRes (d - 2)) N 2 :=
    (Submodule.quotEquivOfEq _ _ hcob_bot).trans (Submodule.quotEquivOfEqBot _ rfl)
  let e3 : cocycles (koszulRes (d - 2)) N 2 ≃ₗ[k]
      GrHom (grFreeMod (poly2Alg k) (koszulIdx 2) (koszulDeg (d - 2) 2)) N :=
    (LinearEquiv.ofEq _ _ hcoc_top).trans Submodule.topEquiv
  let e4 : GrHom (grFreeMod (poly2Alg k) (koszulIdx 2) (koszulDeg (d - 2) 2)) N ≃ₗ[k]
      (Unit → N.piece (d - 2 + 2)) :=
    grFreeHomEquiv Unit (fun _ => d - 2 + 2) N
  let e5 : (Unit → N.piece (d - 2 + 2)) ≃ₗ[k] N.piece (d - 2 + 2) :=
    LinearEquiv.funUnique Unit k _
  have hdeg0 : (d - 2 + 2) + (-d) = 0 := by omega
  let e6 : N.piece (d - 2 + 2) ≃ₗ[k] (selfMod (poly2Alg k)).piece (0 : ℤ) :=
    { toFun := fun x => ⟨x.1, by rcases x.2 with ⟨g, hg⟩; exact ⟨g, by rwa [← hdeg0]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨x.1, by rcases x.2 with ⟨g, hg⟩; exact ⟨g, by change (selfMod (poly2Alg k)).proj ((d - 2 + 2) + (-d)) g = x.1; rwa [hdeg0]⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [(e2.trans (e3.trans (e4.trans (e5.trans e6)))).finrank_eq, polyPiece_finrank]
  simp

/-- Explicit 2-term graded free resolution of `truncMod (m : ℤ) (selfMod (poly2Alg k))` for `m : ℕ`. -/
private abbrev truncPolyIdx (m : ℕ) : ℕ → Type
  | 0 => Fin (m + 1)
  | 1 => Fin m
  | _ + 2 => Empty

private abbrev truncPolyDeg (m : ℕ) : (n : ℕ) → truncPolyIdx m n → ℤ
  | 0, _ => (m : ℤ)
  | 1, _ => (m + 1 : ℤ)
  | _ + 2, _ => 0

private noncomputable def truncPolyAug {k : Type} [Field k] (m : ℕ) :
    GrHom (grFreeMod (poly2Alg k) (truncPolyIdx m 0) (truncPolyDeg m 0))
      (truncMod (m : ℤ) (selfMod (poly2Alg k))) :=
  grFreeLift (fun r : Fin (m + 1) => ⟨toSelfMod (polyMonom (m - r.1) r.1), fun d hd => by
    have hdeg : m - r.1 + r.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)
    have hproj : (selfMod (poly2Alg k)).proj (m : ℤ) (toSelfMod (polyMonom (m - r.1) r.1)) =
        toSelfMod (polyMonom (m - r.1) r.1) := by
      rw [selfMod_poly_proj_nonneg (m : ℤ) (Int.natCast_nonneg m), Int.toNat_natCast]
      have hmp := polyMonom_proj (k := k) (m - r.1) r.1
      rw [hdeg] at hmp
      exact congrArg toSelfMod hmp
    rw [← hproj, (selfMod (poly2Alg k)).proj_orth d m _ (by omega)]⟩)
    (fun r => by
      apply Subtype.ext
      have hdeg : m - r.1 + r.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)
      change (selfMod (poly2Alg k)).proj (m : ℤ) (toSelfMod (polyMonom (m - r.1) r.1)) =
        toSelfMod (polyMonom (m - r.1) r.1)
      rw [selfMod_poly_proj_nonneg (m : ℤ) (Int.natCast_nonneg m), Int.toNat_natCast]
      have hmp := polyMonom_proj (k := k) (m - r.1) r.1
      rw [hdeg] at hmp
      exact congrArg toSelfMod hmp)

private noncomputable def truncPolyD {k : Type} [Field k] (m : ℕ) :
    (n : ℕ) → GrHom (grFreeMod (poly2Alg k) (truncPolyIdx m (n + 1)) (truncPolyDeg m (n + 1)))
      (grFreeMod (poly2Alg k) (truncPolyIdx m n) (truncPolyDeg m n))
  | 0 =>
    grFreeLift (fun r : Fin m => grFreeSingle r.castSucc polyY - grFreeSingle r.succ polyX) (fun r => by
      rw [map_sub, grFree_proj_single, grFree_proj_single]
      have h1 : 0 ≤ (m + 1 : ℤ) - (m : ℤ) := by omega
      have h2 : ((m + 1 : ℤ) - (m : ℤ)).toNat = 1 := by omega
      dsimp only [truncPolyDeg]
      rw [if_pos h1, if_pos h1, h2, polyY_proj, polyX_proj])
  | _ + 1 => 0

private theorem truncPolyAug_single_one {k : Type} [Field k] (m : ℕ) (r : Fin (m + 1)) :
    ofSelfMod ((truncPolyAug (k := k) m).toLinearMap (grFreeSingle r 1)).1 = polyMonom (m - r.1) r.1 := by
  unfold truncPolyAug
  exact congrArg (fun z : (truncMod (m : ℤ) (selfMod (poly2Alg k))).M => ofSelfMod z.1)
    (grFreeLift_single_one _ _ r)

private theorem truncPolyAug_apply {k : Type} [Field k] (m : ℕ)
    (x : (grFreeMod (poly2Alg k) (truncPolyIdx m 0) (truncPolyDeg m 0)).M) :
    ofSelfMod ((truncPolyAug m).toLinearMap x).1 =
      ∑ r : Fin (m + 1), polyMonom (m - r.1) r.1 * grFreeToFinsupp x r := by
  have hx : x = ∑ r : Fin (m + 1), grFreeSingle r (grFreeToFinsupp x r) := by
    apply grFree_ext; intro j
    change grFreeToFinsupp x j = (∑ r : Fin (m + 1), Finsupp.single r (grFreeToFinsupp x r)) j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  conv_lhs => rw [hx]
  rw [map_sum]
  have hval : (∑ r : Fin (m + 1), (truncPolyAug m).toLinearMap (grFreeSingle r (grFreeToFinsupp x r))).1 =
      ∑ r : Fin (m + 1), ((truncPolyAug m).toLinearMap (grFreeSingle r (grFreeToFinsupp x r))).1 :=
    Submodule.coe_sum (truncSubmodule (m : ℤ) (selfMod (poly2Alg k))) _ _
  rw [hval]
  change (∑ r : Fin (m + 1), ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle r (grFreeToFinsupp x r))).1) = _
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← grFree_smul_single (grFreeToFinsupp x r) r, map_smul]
  have h1 : ofSelfMod ((truncPolyAug (k := k) m).toLinearMap (grFreeSingle r 1)).1 = polyMonom (m - r.1) r.1 :=
    truncPolyAug_single_one m r
  change grFreeToFinsupp x r * ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle r 1)).1 = _
  rw [h1]; exact mul_comm _ _

private theorem truncPolyD0_apply {k : Type} [Field k] (m : ℕ)
    (y : (grFreeMod (poly2Alg k) (truncPolyIdx m 1) (truncPolyDeg m 1)).M) :
    (truncPolyD m 0).toLinearMap y =
      ∑ r : Fin m, (grFreeSingle r.castSucc (polyY * grFreeToFinsupp y r) -
        grFreeSingle r.succ (polyX * grFreeToFinsupp y r)) := by
  have hy : y = ∑ r : Fin m, grFreeSingle r (grFreeToFinsupp y r) := by
    apply grFree_ext; intro j
    change grFreeToFinsupp y j = (∑ r : Fin m, Finsupp.single r (grFreeToFinsupp y r)) j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← grFree_smul_single (grFreeToFinsupp y r) r, map_smul]
  have h1 : (truncPolyD (k := k) m 0).toLinearMap (grFreeSingle r 1) =
      grFreeSingle r.castSucc polyY - grFreeSingle r.succ polyX := by
    unfold truncPolyD; exact grFreeLift_single_one _ _ r
  rw [h1]
  apply grFree_ext; intro j
  change grFreeToFinsupp y r * (Finsupp.single r.castSucc polyY j - Finsupp.single r.succ polyX j) =
    Finsupp.single r.castSucc (polyY * grFreeToFinsupp y r) j -
      Finsupp.single r.succ (polyX * grFreeToFinsupp y r) j
  simp only [Finsupp.single_apply, mul_sub]
  split_ifs <;> ring

private noncomputable def truncPolyRes {k : Type} [Field k] (m : ℕ) :
    GrFreeRes (truncMod (m : ℤ) (selfMod (poly2Alg k))) where
  idx := truncPolyIdx m
  deg := truncPolyDeg m
  d := truncPolyD m
  aug := truncPolyAug m
  aug_surj := by
    rintro ⟨f, hf⟩
    let fR : (poly2Alg k).R := ofSelfMod f
    have hf_ge : ∀ p ∈ (polyCoeff fR).support, m ≤ p.1 + p.2 := by
      intro p hp
      by_contra hlt
      have h0 : polyCoeff (ofSelfMod ((selfMod (poly2Alg k)).proj ((p.1 + p.2 : ℕ) : ℤ) f)) p = 0 := by
        rw [hf ((p.1 + p.2 : ℕ) : ℤ) (by omega)]; rfl
      rw [selfMod_poly_proj_nonneg _ (Int.natCast_nonneg _), Int.toNat_natCast] at h0
      change polyCoeff ((poly2Alg k).proj (p.1 + p.2) fR) p = 0 at h0
      rw [poly_proj_coeff, if_pos rfl] at h0
      exact (Finsupp.mem_support_iff.mp hp) h0
    let liftMonom : ℕ × ℕ → (grFreeMod (poly2Alg k) (truncPolyIdx m 0) (truncPolyDeg m 0)).M := fun p =>
      let r : ℕ := min p.2 m
      have hr : r < m + 1 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
      grFreeSingle ⟨r, hr⟩ (polyCoeff fR p • polyMonom (p.1 - (m - r)) (p.2 - r))
    refine ⟨∑ p ∈ (polyCoeff fR).support, liftMonom p, ?_⟩
    apply Subtype.ext
    rw [map_sum]
    have hval : (∑ p ∈ (polyCoeff fR).support, (truncPolyAug m).toLinearMap (liftMonom p)).1 =
        ∑ p ∈ (polyCoeff fR).support, ((truncPolyAug m).toLinearMap (liftMonom p)).1 :=
      Submodule.coe_sum (truncSubmodule (m : ℤ) (selfMod (poly2Alg k))) _ _
    rw [hval]
    change toSelfMod (∑ p ∈ (polyCoeff fR).support, ofSelfMod ((truncPolyAug m).toLinearMap (liftMonom p)).1) = toSelfMod fR
    congr 1
    apply poly_ext; intro q
    rw [polyCoeff_sum]
    have hterm : ∀ p ∈ (polyCoeff fR).support, ofSelfMod ((truncPolyAug m).toLinearMap (liftMonom p)).1 =
        polyCoeff fR p • polyMonom p.1 p.2 := by
      intro p hp
      have hge := hf_ge p hp
      dsimp only [liftMonom]
      rw [← grFree_smul_single _ _, map_smul]
      have h1 : ofSelfMod ((truncPolyAug (k := k) m).toLinearMap (grFreeSingle ⟨min p.2 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ 1)).1 =
          polyMonom (m - min p.2 m) (min p.2 m) := truncPolyAug_single_one m ⟨min p.2 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      change (polyCoeff fR p • polyMonom (p.1 - (m - min p.2 m)) (p.2 - min p.2 m)) *
        ofSelfMod ((truncPolyAug m).toLinearMap _).1 = polyCoeff fR p • polyMonom p.1 p.2
      rw [h1, smul_mul_assoc, polyMonom_mul_polyMonom]
      congr 2 <;> omega
    rw [Finset.sum_congr rfl (fun p hp => congrArg (fun g => polyCoeff g q) (hterm p hp))]
    by_cases hq : q ∈ (polyCoeff fR).support
    · rw [Finset.sum_eq_single q]
      · rw [polyCoeff_smul, polyCoeff_polyMonom, if_pos rfl, mul_one]
      · intro p _ hpq
        rw [polyCoeff_smul, polyCoeff_polyMonom, if_neg hpq, mul_zero]
      · intro h; exact absurd hq h
    · have hqz : polyCoeff fR q = 0 := by by_contra hnz; exact hq (Finsupp.mem_support_iff.mpr hnz)
      rw [hqz]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [polyCoeff_smul, polyCoeff_polyMonom, if_neg (fun (h : p = q) => hq (h ▸ hp)), mul_zero]
  exact_zero x := by
    constructor
    · intro hx0
      have hsum : ∑ r : Fin (m + 1), polyMonom (m - r.1) r.1 * grFreeToFinsupp x r = 0 := by
        rw [← truncPolyAug_apply, hx0]; rfl
      suffices hpeel : ∀ (t : ℕ) (z : (grFreeMod (poly2Alg k) (truncPolyIdx m 0) (truncPolyDeg m 0)).M),
          t ≤ m →
          (∀ r : Fin (m + 1), r.1 < m - t → grFreeToFinsupp z r = 0) →
          (∑ r : Fin (m + 1), polyMonom (m - r.1) r.1 * grFreeToFinsupp z r = 0) →
          ∃ y, (truncPolyD m 0).toLinearMap y = z by
        exact hpeel m x le_rfl (fun r hr => by omega) hsum
      intro t
      induction t with
      | zero =>
        intro z _ hzero hzsum
        refine ⟨0, ?_⟩
        rw [map_zero]
        have hlast : polyMonom 0 m * grFreeToFinsupp z ⟨m, Nat.lt_succ_self m⟩ = 0 := by
          rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩] at hzsum
          · simpa using hzsum
          · intro r _ hr
            have hne : r.1 ≠ m := fun h => hr (Fin.ext h)
            have hlt : r.1 < m - 0 := by omega
            rw [hzero r hlt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hzm : grFreeToFinsupp z ⟨m, Nat.lt_succ_self m⟩ = 0 :=
          polyMonom_mul_inj 0 m (by dsimp only; rw [hlast, mul_zero])
        apply grFree_ext; intro r
        by_cases hrm : r.1 = m
        · have : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hrm
          rw [this, hzm]; rfl
        · rw [hzero r (by omega)]; rfl
      | succ t ih =>
        intro z ht hzero hzsum
        let k0 : ℕ := m - (t + 1)
        have hk0 : k0 < m := by omega
        let rk0 : Fin m := ⟨k0, hk0⟩
        have hcoeff0 : ∀ a : ℕ, polyCoeff (grFreeToFinsupp z rk0.castSucc) (a, 0) = 0 := by
          intro a
          have h1 := congrArg (fun g => polyCoeff g (a + (m - k0), k0)) hzsum
          rw [polyCoeff_sum, polyCoeff_zero, Finset.sum_eq_single rk0.castSucc] at h1
          · rw [polyMonom_mul_coeff, if_pos ⟨Nat.le_add_left _ _, le_rfl⟩] at h1
            simpa [rk0, k0] using h1
          · intro r _ hr
            by_cases hlt : r.1 < k0
            · rw [hzero r hlt, mul_zero, polyCoeff_zero]
            · have hgt : k0 < r.1 := by
                have hne : r.1 ≠ k0 := fun h => hr (Fin.ext h)
                omega
              rw [polyMonom_mul_coeff, if_neg (by omega)]
          · intro h; exact absurd (Finset.mem_univ _) h
        let u : (poly2Alg k).R := polyDivY (grFreeToFinsupp z rk0.castSucc)
        have hu : polyY * u = grFreeToFinsupp z rk0.castSucc := polyY_mul_polyDivY _ hcoeff0
        let z' := z - (truncPolyD m 0).toLinearMap (grFreeSingle rk0 u)
        have hd_step : (truncPolyD m 0).toLinearMap (grFreeSingle rk0 u) =
            grFreeSingle rk0.castSucc (polyY * u) - grFreeSingle rk0.succ (polyX * u) := by
          rw [← grFree_smul_single u rk0, map_smul]
          have h1 : (truncPolyD (k := k) m 0).toLinearMap (grFreeSingle rk0 1) =
              grFreeSingle rk0.castSucc polyY - grFreeSingle rk0.succ polyX := by
            unfold truncPolyD; exact grFreeLift_single_one _ _ rk0
          rw [h1]
          apply grFree_ext; intro j
          change u * (Finsupp.single rk0.castSucc polyY j - Finsupp.single rk0.succ polyX j) =
            Finsupp.single rk0.castSucc (polyY * u) j - Finsupp.single rk0.succ (polyX * u) j
          simp only [Finsupp.single_apply, mul_sub]
          split_ifs <;> ring
        have hz'_zero : ∀ r : Fin (m + 1), r.1 < m - t → grFreeToFinsupp z' r = 0 := by
          intro r hr
          change grFreeToFinsupp z r - grFreeToFinsupp ((truncPolyD m 0).toLinearMap (grFreeSingle rk0 u)) r = 0
          rw [hd_step]
          change grFreeToFinsupp z r - (Finsupp.single rk0.castSucc (polyY * u) r - Finsupp.single rk0.succ (polyX * u) r) = 0
          have hne_succ : rk0.succ ≠ r := by
            intro hEq; have := congrArg Fin.val hEq; dsimp [rk0, k0] at this; omega
          rw [Finsupp.single_eq_of_ne hne_succ.symm, sub_zero]
          by_cases heq : rk0.castSucc = r
          · rw [← heq, Finsupp.single_eq_same, hu, sub_self]
          · rw [Finsupp.single_eq_of_ne (Ne.symm heq), sub_zero]
            have hlt : r.1 < k0 := by
              have hne : r.1 ≠ k0 := fun h => heq (Fin.ext h.symm)
              omega
            exact hzero r hlt
        have hz'_sum : ∑ r : Fin (m + 1), polyMonom (m - r.1) r.1 * grFreeToFinsupp z' r = 0 := by
          rw [← truncPolyAug_apply]
          change ofSelfMod ((truncPolyAug m).toLinearMap (z - (truncPolyD m 0).toLinearMap (grFreeSingle rk0 u))).1 = 0
          rw [map_sub]
          change ofSelfMod ((truncPolyAug m).toLinearMap z).1 -
            ofSelfMod ((truncPolyAug m).toLinearMap ((truncPolyD m 0).toLinearMap (grFreeSingle rk0 u))).1 = 0
          rw [truncPolyAug_apply, hzsum, zero_sub, neg_eq_zero, hd_step, map_sub]
          change ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle rk0.castSucc (polyY * u))).1 -
            ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle rk0.succ (polyX * u))).1 = 0
          rw [← grFree_smul_single (polyY * u) rk0.castSucc, ← grFree_smul_single (polyX * u) rk0.succ,
            map_smul, map_smul]
          have h1 : ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle rk0.castSucc 1)).1 =
              polyMonom (m - k0) k0 := congrArg (fun z : (truncMod (m : ℤ) (selfMod (poly2Alg k))).M => ofSelfMod z.1) (grFreeLift_single_one _ _ rk0.castSucc)
          have h2 : ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle rk0.succ 1)).1 =
              polyMonom (m - (k0 + 1)) (k0 + 1) := congrArg (fun z : (truncMod (m : ℤ) (selfMod (poly2Alg k))).M => ofSelfMod z.1) (grFreeLift_single_one _ _ rk0.succ)
          change (polyY * u) * ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle rk0.castSucc 1)).1 -
            (polyX * u) * ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle rk0.succ 1)).1 = 0
          rw [h1, h2]
          have hmul1 : polyY * u * polyMonom (m - k0) k0 = u * polyMonom (m - k0) (k0 + 1) := by
            have : polyY (k := k) * polyMonom (m - k0) k0 = polyMonom (m - k0) (k0 + 1) := by
              unfold polyY; rw [polyMonom_mul_polyMonom]; congr 1 <;> omega
            calc polyY * u * polyMonom (m - k0) k0 = u * (polyY * polyMonom (m - k0) k0) := by ring
            _ = u * polyMonom (m - k0) (k0 + 1) := by rw [this]
          have hmul2 : polyX * u * polyMonom (m - (k0 + 1)) (k0 + 1) = u * polyMonom (m - k0) (k0 + 1) := by
            have : polyX (k := k) * polyMonom (m - (k0 + 1)) (k0 + 1) = polyMonom (m - k0) (k0 + 1) := by
              unfold polyX; rw [polyMonom_mul_polyMonom]; congr 1 <;> omega
            calc polyX * u * polyMonom (m - (k0 + 1)) (k0 + 1) =
                u * (polyX * polyMonom (m - (k0 + 1)) (k0 + 1)) := by ring
            _ = u * polyMonom (m - k0) (k0 + 1) := by rw [this]
          rw [hmul1, hmul2]
          exact sub_self (toSelfMod (u * polyMonom (m - k0) (k0 + 1)))
        rcases ih z' (by omega) hz'_zero hz'_sum with ⟨y', hy'⟩
        refine ⟨y' + grFreeSingle rk0 u, ?_⟩
        rw [map_add, hy']
        exact sub_add_cancel _ _
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      rw [truncPolyD0_apply, map_sum]
      have hval : (∑ r : Fin m, (truncPolyAug m).toLinearMap
          (grFreeSingle r.castSucc (polyY * grFreeToFinsupp y r) -
            grFreeSingle r.succ (polyX * grFreeToFinsupp y r))).1 =
          ∑ r : Fin m, ((truncPolyAug m).toLinearMap
            (grFreeSingle r.castSucc (polyY * grFreeToFinsupp y r) -
              grFreeSingle r.succ (polyX * grFreeToFinsupp y r))).1 :=
        Submodule.coe_sum (truncSubmodule (m : ℤ) (selfMod (poly2Alg k))) _ _
      rw [hval]
      change toSelfMod (∑ r : Fin m, ofSelfMod ((truncPolyAug m).toLinearMap
        (grFreeSingle r.castSucc (polyY * grFreeToFinsupp y r) -
          grFreeSingle r.succ (polyX * grFreeToFinsupp y r))).1) = toSelfMod 0
      congr 1
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [map_sub, ← grFree_smul_single (polyY * grFreeToFinsupp y r) r.castSucc,
        ← grFree_smul_single (polyX * grFreeToFinsupp y r) r.succ, map_smul, map_smul]
      have h1 : ofSelfMod ((truncPolyAug (k := k) m).toLinearMap (grFreeSingle r.castSucc 1)).1 =
          polyMonom (m - r.1) r.1 := truncPolyAug_single_one m r.castSucc
      have h2 : ofSelfMod ((truncPolyAug (k := k) m).toLinearMap (grFreeSingle r.succ 1)).1 =
          polyMonom (m - (r.1 + 1)) (r.1 + 1) := truncPolyAug_single_one m r.succ
      have hmul1 : polyY * grFreeToFinsupp y r * polyMonom (m - r.1) r.1 =
          grFreeToFinsupp y r * polyMonom (m - r.1) (r.1 + 1) := by
        have : polyY (k := k) * polyMonom (m - r.1) r.1 = polyMonom (m - r.1) (r.1 + 1) := by
          unfold polyY; rw [polyMonom_mul_polyMonom]; congr 1 <;> omega
        calc polyY * grFreeToFinsupp y r * polyMonom (m - r.1) r.1 =
            grFreeToFinsupp y r * (polyY * polyMonom (m - r.1) r.1) := by ring
        _ = grFreeToFinsupp y r * polyMonom (m - r.1) (r.1 + 1) := by rw [this]
      have hmul2 : polyX * grFreeToFinsupp y r * polyMonom (m - (r.1 + 1)) (r.1 + 1) =
          grFreeToFinsupp y r * polyMonom (m - r.1) (r.1 + 1) := by
        have : polyX (k := k) * polyMonom (m - (r.1 + 1)) (r.1 + 1) = polyMonom (m - r.1) (r.1 + 1) := by
          unfold polyX; rw [polyMonom_mul_polyMonom]; congr 1 <;> omega
        calc polyX * grFreeToFinsupp y r * polyMonom (m - (r.1 + 1)) (r.1 + 1) =
            grFreeToFinsupp y r * (polyX * polyMonom (m - (r.1 + 1)) (r.1 + 1)) := by ring
        _ = grFreeToFinsupp y r * polyMonom (m - r.1) (r.1 + 1) := by rw [this]
      have hsub : (polyY * grFreeToFinsupp y r) * polyMonom (m - r.1) r.1 -
          (polyX * grFreeToFinsupp y r) * polyMonom (m - (r.1 + 1)) (r.1 + 1) = 0 := by
        rw [hmul1, hmul2, sub_self]
      change (polyY * grFreeToFinsupp y r) * ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle r.castSucc 1)).1 -
        (polyX * grFreeToFinsupp y r) * ofSelfMod ((truncPolyAug m).toLinearMap (grFreeSingle r.succ 1)).1 = 0
      rw [h1, h2]
      exact hsub
  exact_succ n x := by
    cases n with
    | zero =>
      constructor
      · intro hx0
        refine ⟨0, ?_⟩
        rw [map_zero]
        have hzero : ∀ (t : ℕ) (ht : t < m), grFreeToFinsupp x ⟨t, ht⟩ = 0 := by
          intro t
          induction t with
          | zero =>
            intro ht
            have h1 := congrArg (fun z => grFreeToFinsupp z ⟨0, Nat.zero_lt_succ m⟩) hx0
            rw [truncPolyD0_apply] at h1
            change (∑ r : Fin m, (Finsupp.single r.castSucc (polyY * grFreeToFinsupp x r) -
              Finsupp.single r.succ (polyX * grFreeToFinsupp x r) : Fin (m + 1) →₀ (poly2Alg k).R)) ⟨0, Nat.zero_lt_succ m⟩ = 0 at h1
            rw [Finsupp.finsetSum_apply] at h1
            simp only [Finsupp.sub_apply] at h1
            rw [Finset.sum_eq_single ⟨0, ht⟩] at h1
            · have h0eq : (⟨0, ht⟩ : Fin m).castSucc = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext rfl
              have hne : (⟨0, ht⟩ : Fin m).succ ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
                intro hEq; have := congrArg Fin.val hEq; simp at this
              rw [h0eq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero] at h1
              exact polyY_mul_inj (by dsimp only; rw [h1, mul_zero])
            · intro r _ hr
              have h1' : r.castSucc ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
                intro hEq; have hv : r.val = 0 := congrArg Fin.val hEq; exact hr (Fin.ext hv)
              have h2' : r.succ ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
                intro hEq; have := congrArg Fin.val hEq; simp at this
              rw [Finsupp.single_eq_of_ne h1'.symm, Finsupp.single_eq_of_ne h2'.symm, sub_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          | succ t ih =>
            intro ht
            have hprev : grFreeToFinsupp x ⟨t, Nat.lt_of_succ_lt ht⟩ = 0 := ih (Nat.lt_of_succ_lt ht)
            have h1 := congrArg (fun z => grFreeToFinsupp z ⟨t + 1, Nat.lt_succ_of_lt ht⟩) hx0
            rw [truncPolyD0_apply] at h1
            change (∑ r : Fin m, (Finsupp.single r.castSucc (polyY * grFreeToFinsupp x r) -
              Finsupp.single r.succ (polyX * grFreeToFinsupp x r) : Fin (m + 1) →₀ (poly2Alg k).R)) ⟨t + 1, Nat.lt_succ_of_lt ht⟩ = 0 at h1
            rw [Finsupp.finsetSum_apply] at h1
            simp only [Finsupp.sub_apply] at h1
            rw [Finset.sum_eq_single ⟨t + 1, ht⟩] at h1
            · have h0eq : (⟨t + 1, ht⟩ : Fin m).castSucc = ⟨t + 1, Nat.lt_succ_of_lt ht⟩ := Fin.ext rfl
              have hne : (⟨t + 1, ht⟩ : Fin m).succ ≠ ⟨t + 1, Nat.lt_succ_of_lt ht⟩ := by
                intro hEq; have := congrArg Fin.val hEq; simp at this
              rw [h0eq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero] at h1
              exact polyY_mul_inj (by dsimp only; rw [h1, mul_zero])
            · intro r _ hr
              by_cases hrt : r = ⟨t, Nat.lt_of_succ_lt ht⟩
              · subst hrt
                rw [hprev, mul_zero, mul_zero, Finsupp.single_zero, Finsupp.single_zero, sub_self]
              · have h1' : r.castSucc ≠ ⟨t + 1, Nat.lt_succ_of_lt ht⟩ := by
                  intro hEq; have hv : r.val = t + 1 := congrArg Fin.val hEq; exact hr (Fin.ext hv)
                have h2' : r.succ ≠ ⟨t + 1, Nat.lt_succ_of_lt ht⟩ := by
                  intro hEq; have hv : r.val + 1 = t + 1 := congrArg Fin.val hEq; exact hrt (Fin.ext (Nat.succ.inj hv))
                rw [Finsupp.single_eq_of_ne h1'.symm, Finsupp.single_eq_of_ne h2'.symm, sub_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        apply grFree_ext; intro r
        exact (hzero r.1 r.2).symm
      · rintro ⟨y, rfl⟩
        change (truncPolyD m 0).toLinearMap 0 = 0
        exact map_zero _
    | succ n =>
      constructor
      · intro _
        refine ⟨0, ?_⟩
        apply grFree_ext; intro u; exact Empty.elim u
      · rintro ⟨y, rfl⟩
        change (0 : GrHom _ _).toLinearMap _ = 0; rfl

/-- Helper: homogeneous product in `selfMod (poly2Alg k)`. -/
private theorem selfMod_poly_proj_mul {k : Type} [Field k] (a : ℕ) (q : ℤ)
    (f g : (poly2Alg k).R)
    (hf : (poly2Alg k).proj a f = f)
    (hg : (selfMod (poly2Alg k)).proj q (toSelfMod g) = toSelfMod g) :
    (selfMod (poly2Alg k)).proj ((a : ℤ) + q) (toSelfMod (f * g)) = toSelfMod (f * g) := by
  by_cases hq : 0 ≤ q
  · rw [selfMod_poly_proj_nonneg q hq] at hg
    have haq : 0 ≤ (a : ℤ) + q := by omega
    rw [selfMod_poly_proj_nonneg _ haq]
    have hnat : ((a : ℤ) + q).toNat = a + q.toNat := by omega
    rw [hnat]
    exact (poly2Alg k).proj_mul a q.toNat f g hf hg
  · rw [selfMod_poly_proj_neg q (by omega)] at hg
    have hg0 : g = 0 := hg.symm
    rw [hg0, mul_zero]; exact map_zero _

/-- Explicit differential `δ0 : (Fin (m+1) → A_{m-d}) →ₗ[k] (Fin m → A_{m+1-d})` for `truncPolyRes m`. -/
private noncomputable def truncPolyDelta0 {k : Type} [Field k] (d : ℤ) (m : ℕ) :
    (Fin (m + 1) → (selfMod (poly2Alg k)).piece ((m : ℤ) - d)) →ₗ[k]
      (Fin m → (selfMod (poly2Alg k)).piece ((m + 1 : ℤ) - d)) where
  toFun φ r := ⟨toSelfMod (polyY * ofSelfMod (φ r.castSucc).1 - polyX * ofSelfMod (φ r.succ).1),
    ⟨toSelfMod (polyY * ofSelfMod (φ r.castSucc).1 - polyX * ofSelfMod (φ r.succ).1), by
      have hsub := map_sub ((selfMod (poly2Alg k)).proj ((m + 1 : ℤ) - d))
        (toSelfMod (polyY * ofSelfMod (φ r.castSucc).1)) (toSelfMod (polyX * ofSelfMod (φ r.succ).1))
      refine hsub.trans ?_
      change toSelfMod _ - toSelfMod _ = toSelfMod _ - toSelfMod _
      congr 1
      · rcases (φ r.castSucc).2 with ⟨g, hg⟩
        have hhom : (selfMod (poly2Alg k)).proj ((m : ℤ) - d) (toSelfMod (ofSelfMod (φ r.castSucc).1)) =
            toSelfMod (ofSelfMod (φ r.castSucc).1) := by
          change (selfMod (poly2Alg k)).proj ((m : ℤ) - d) (φ r.castSucc).1 = (φ r.castSucc).1
          rw [← hg, (selfMod (poly2Alg k)).proj_idem]
        have hmul := selfMod_poly_proj_mul 1 ((m : ℤ) - d) polyY (ofSelfMod (φ r.castSucc).1) polyY_proj hhom
        have hdeg : (1 : ℤ) + ((m : ℤ) - d) = (m + 1 : ℤ) - d := by omega
        rwa [← hdeg]
      · rcases (φ r.succ).2 with ⟨g, hg⟩
        have hhom : (selfMod (poly2Alg k)).proj ((m : ℤ) - d) (toSelfMod (ofSelfMod (φ r.succ).1)) =
            toSelfMod (ofSelfMod (φ r.succ).1) := by
          change (selfMod (poly2Alg k)).proj ((m : ℤ) - d) (φ r.succ).1 = (φ r.succ).1
          rw [← hg, (selfMod (poly2Alg k)).proj_idem]
        have hmul := selfMod_poly_proj_mul 1 ((m : ℤ) - d) polyX (ofSelfMod (φ r.succ).1) polyX_proj hhom
        have hdeg : (1 : ℤ) + ((m : ℤ) - d) = (m + 1 : ℤ) - d := by omega
        rwa [← hdeg]⟩⟩
  map_add' φ ψ := by
    ext r
    apply congrArg toSelfMod
    have : polyY * (ofSelfMod (φ r.castSucc).1 + ofSelfMod (ψ r.castSucc).1) -
        polyX * (ofSelfMod (φ r.succ).1 + ofSelfMod (ψ r.succ).1) =
      (polyY * ofSelfMod (φ r.castSucc).1 - polyX * ofSelfMod (φ r.succ).1) +
        (polyY * ofSelfMod (ψ r.castSucc).1 - polyX * ofSelfMod (ψ r.succ).1) := by ring
    exact this
  map_smul' c φ := by
    ext r
    apply congrArg toSelfMod
    have : polyY * (c • ofSelfMod (φ r.castSucc).1) - polyX * (c • ofSelfMod (φ r.succ).1) =
      c • (polyY * ofSelfMod (φ r.castSucc).1 - polyX * ofSelfMod (φ r.succ).1) := by
      rw [mul_smul_comm, mul_smul_comm, smul_sub]
    exact this

/-- `ker (truncPolyDelta0 d m) ≃ₗ[k] A_{-d}` for all `d : ℤ` and `m : ℕ`. -/
private noncomputable def truncPolyKerEquiv {k : Type} [Field k] (d : ℤ) (m : ℕ) :
    (selfMod (poly2Alg k)).piece (-d) ≃ₗ[k] LinearMap.ker (truncPolyDelta0 (k := k) d m) :=
  LinearEquiv.ofBijective
    ({ toFun := fun g =>
        ⟨fun r => ⟨toSelfMod (polyMonom (m - r.1) r.1 * ofSelfMod g.1),
          ⟨toSelfMod (polyMonom (m - r.1) r.1 * ofSelfMod g.1), by
            rcases g.2 with ⟨h, hh⟩
            have hg : (selfMod (poly2Alg k)).proj (-d) (toSelfMod (ofSelfMod g.1)) = toSelfMod (ofSelfMod g.1) := by
              change (selfMod (poly2Alg k)).proj (-d) g.1 = g.1
              rw [← hh, (selfMod (poly2Alg k)).proj_idem]
            have hmul := selfMod_poly_proj_mul (m - r.1 + r.1) (-d)
              (polyMonom (m - r.1) r.1) (ofSelfMod g.1) (polyMonom_proj _ _) hg
            have hdeg : ((m - r.1 + r.1 : ℕ) : ℤ) + (-d) = (m : ℤ) - d := by omega
            rwa [← hdeg]⟩⟩, by
          rw [LinearMap.mem_ker]
          ext r
          change toSelfMod (polyY * (polyMonom (m - r.1) r.1 * ofSelfMod g.1) -
            polyX * (polyMonom (m - (r.1 + 1)) (r.1 + 1) * ofSelfMod g.1)) = toSelfMod 0
          apply congrArg toSelfMod
          have h1 : polyY (k := k) * polyMonom (m - r.1) r.1 = polyMonom (m - r.1) (r.1 + 1) := by
            unfold polyY; rw [polyMonom_mul_polyMonom]; congr 1 <;> omega
          have h2 : polyX (k := k) * polyMonom (m - (r.1 + 1)) (r.1 + 1) = polyMonom (m - r.1) (r.1 + 1) := by
            unfold polyX; rw [polyMonom_mul_polyMonom]; congr 1 <;> omega
          rw [← mul_assoc, h1, ← mul_assoc, h2, sub_self]⟩
       map_add' := fun g₁ g₂ => by
         apply Subtype.ext; ext r
         apply congrArg toSelfMod
         exact mul_add (polyMonom (m - r.1) r.1) (ofSelfMod g₁.1) (ofSelfMod g₂.1)
       map_smul' := fun c g => by
         apply Subtype.ext; ext r
         apply congrArg toSelfMod
         exact mul_smul_comm c (polyMonom (m - r.1) r.1) (ofSelfMod g.1) } : (selfMod (poly2Alg k)).piece (-d) →ₗ[k] LinearMap.ker (truncPolyDelta0 (k := k) d m))
    ⟨by
      intro g₁ g₂ h
      apply Subtype.ext
      have h0 : polyMonom m 0 * ofSelfMod g₁.1 = polyMonom m 0 * ofSelfMod g₂.1 := by
        have := congrArg (fun z : LinearMap.ker (truncPolyDelta0 (k := k) d m) =>
          ofSelfMod (z.1 ⟨0, Nat.zero_lt_succ m⟩).1) h
        exact this
      exact polyMonom_mul_inj m 0 h0,
    by
      rintro ⟨φ, hφ⟩
      rw [LinearMap.mem_ker] at hφ
      have hstep : ∀ r : Fin m, polyY * ofSelfMod (φ r.castSucc).1 = polyX * ofSelfMod (φ r.succ).1 := fun r => by
        have h1 := congrArg (fun z => ofSelfMod (z r).1) hφ
        exact sub_eq_zero.mp h1
      have hind : ∀ (t : ℕ) (ht : t < m + 1),
          polyMonom t 0 * ofSelfMod (φ ⟨t, ht⟩).1 = polyMonom 0 t * ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1 := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have ht' : t < m := Nat.lt_of_succ_lt_succ ht
          have h1 := ih (Nat.lt_succ_of_lt ht')
          have h2 : polyY * ofSelfMod (φ ⟨t, Nat.lt_succ_of_lt ht'⟩).1 = polyX * ofSelfMod (φ ⟨t + 1, ht⟩).1 := hstep ⟨t, ht'⟩
          calc polyMonom (t + 1) 0 * ofSelfMod (φ ⟨t + 1, ht⟩).1
              = polyMonom t 0 * (polyX * ofSelfMod (φ ⟨t + 1, ht⟩).1) := by
                rw [← mul_assoc]; unfold polyX; rw [polyMonom_mul_polyMonom]
            _ = polyMonom t 0 * (polyY * ofSelfMod (φ ⟨t, Nat.lt_succ_of_lt ht'⟩).1) := by rw [← h2]
            _ = polyY * (polyMonom t 0 * ofSelfMod (φ ⟨t, Nat.lt_succ_of_lt ht'⟩).1) := by ring
            _ = polyY * (polyMonom 0 t * ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1) := by rw [h1]
            _ = polyMonom 0 (t + 1) * ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1 := by
                rw [← mul_assoc]; unfold polyY; rw [polyMonom_mul_polyMonom]; congr 2; omega
      have htop := hind m (Nat.lt_succ_self m)
      let g : (poly2Alg k).R := polyOfCoeff
        ((polyCoeff (ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1)).comapDomain (fun p : ℕ × ℕ => (p.1 + m, p.2)) (by
          rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
          simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
          exact Prod.ext h.1 h.2))
      have hg_mul : polyMonom m 0 * g = ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1 := by
        apply poly_ext; rintro ⟨a, b⟩
        rw [polyMonom_mul_coeff]
        by_cases ha : m ≤ a
        · rw [if_pos ⟨ha, Nat.zero_le b⟩]
          exact (Finsupp.comapDomain_apply _ _ _ _).trans (congrArg _ (Prod.ext (Nat.sub_add_cancel ha) (by omega)))
        · rw [if_neg (by omega)]
          have h1 := congrArg (fun z => polyCoeff z (a, b + m)) htop
          rw [polyMonom_mul_coeff, polyMonom_mul_coeff, if_neg (by omega),
            if_pos ⟨Nat.zero_le a, Nat.le_add_left m b⟩] at h1
          simpa using h1
      have hg_homog : (selfMod (poly2Alg k)).proj (-d) (toSelfMod g) = toSelfMod g := by
        rw [selfMod_poly_proj_eq_self_iff]
        intro p hp
        have h0_homog : (selfMod (poly2Alg k)).proj ((m : ℤ) - d) (toSelfMod (ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1)) =
            toSelfMod (ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1) := by
          rcases (φ ⟨0, Nat.zero_lt_succ m⟩).2 with ⟨z, hz⟩
          change (selfMod (poly2Alg k)).proj ((m : ℤ) - d) (φ ⟨0, Nat.zero_lt_succ m⟩).1 = (φ ⟨0, Nat.zero_lt_succ m⟩).1
          rw [← hz, (selfMod (poly2Alg k)).proj_idem]
        have hnz : polyCoeff (ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1) (p.1 + m, p.2) ≠ 0 := by
          have : polyCoeff g p = polyCoeff (ofSelfMod (φ ⟨0, Nat.zero_lt_succ m⟩).1) (p.1 + m, p.2) :=
            Finsupp.comapDomain_apply _ _ _ _
          rwa [← this]
        have hdeg := (selfMod_poly_proj_eq_self_iff _ _).mp h0_homog (p.1 + m, p.2) hnz
        omega
      refine ⟨⟨toSelfMod g, ⟨toSelfMod g, hg_homog⟩⟩, ?_⟩
      apply Subtype.ext; ext r
      apply polyMonom_mul_inj r.1 0
      change polyMonom r.1 0 * (polyMonom (m - r.1) r.1 * g) = polyMonom r.1 0 * ofSelfMod (φ r).1
      rw [hind r.1 r.2, ← hg_mul, ← mul_assoc, ← mul_assoc, polyMonom_mul_polyMonom, polyMonom_mul_polyMonom]
      congr 2 <;> omega⟩

private noncomputable def shiftSelfPieceEquiv {k : Type} [Field k] (d q : ℤ) :
    (shiftMod (-d) (selfMod (poly2Alg k))).piece q ≃ₗ[k] (selfMod (poly2Alg k)).piece (q - d) where
  toFun x := ⟨x.1, by rcases x.2 with ⟨g, hg⟩; exact ⟨g, by rwa [sub_eq_add_neg]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨x.1, by
    rcases x.2 with ⟨g, hg⟩
    exact ⟨g, by change (selfMod (poly2Alg k)).proj (q + (-d)) g = x.1; rwa [← sub_eq_add_neg]⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def truncPolyEF0 {k : Type} [Field k] (d : ℤ) (mN : ℕ) :
    GrHom (grFreeMod (poly2Alg k) ((truncPolyRes (k := k) mN).idx 0) ((truncPolyRes (k := k) mN).deg 0))
      (shiftMod (-d) (selfMod (poly2Alg k))) ≃ₗ[k]
    (Fin (mN + 1) → (selfMod (poly2Alg k)).piece ((mN : ℤ) - d)) :=
  (grFreeHomEquiv ((truncPolyRes (k := k) mN).idx 0) ((truncPolyRes (k := k) mN).deg 0)
    (shiftMod (-d) (selfMod (poly2Alg k)))).trans
    (LinearEquiv.piCongrRight (fun _ => shiftSelfPieceEquiv d (mN : ℤ)))

private noncomputable def truncPolyEF1 {k : Type} [Field k] (d : ℤ) (mN : ℕ) :
    GrHom (grFreeMod (poly2Alg k) ((truncPolyRes (k := k) mN).idx 1) ((truncPolyRes (k := k) mN).deg 1))
      (shiftMod (-d) (selfMod (poly2Alg k))) ≃ₗ[k]
    (Fin mN → (selfMod (poly2Alg k)).piece ((mN + 1 : ℤ) - d)) :=
  (grFreeHomEquiv ((truncPolyRes (k := k) mN).idx 1) ((truncPolyRes (k := k) mN).deg 1)
    (shiftMod (-d) (selfMod (poly2Alg k)))).trans
    (LinearEquiv.piCongrRight (fun _ => shiftSelfPieceEquiv d (mN + 1 : ℤ)))

private theorem truncPoly_comm_cob {k : Type} [Field k] (d : ℤ) (mN : ℕ)
    (φ : GrHom (grFreeMod (poly2Alg k) ((truncPolyRes mN).idx 0) ((truncPolyRes mN).deg 0))
      (shiftMod (-d) (selfMod (poly2Alg k)))) :
    truncPolyEF1 d mN (coboundary (truncPolyRes mN) (shiftMod (-d) (selfMod (poly2Alg k))) 0 φ) =
      truncPolyDelta0 d mN (truncPolyEF0 d mN φ) := by
  ext r
  change φ.toLinearMap ((truncPolyD (k := k) mN 0).toLinearMap (grFreeSingle r 1)) =
    toSelfMod (polyY * ofSelfMod (φ.toLinearMap (grFreeSingle (I := (truncPolyRes mN).idx 0) (deg := (truncPolyRes mN).deg 0) r.castSucc 1)) -
      polyX * ofSelfMod (φ.toLinearMap (grFreeSingle (I := (truncPolyRes mN).idx 0) (deg := (truncPolyRes mN).deg 0) r.succ 1)))
  have hd0 : (truncPolyD (k := k) mN 0).toLinearMap (grFreeSingle r 1) =
      grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.castSucc polyY -
        grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.succ polyX := by
    unfold truncPolyD; exact grFreeLift_single_one _ _ r
  have hsub : φ.toLinearMap ((truncPolyD (k := k) mN 0).toLinearMap (grFreeSingle r 1)) =
      φ.toLinearMap (grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.castSucc polyY) -
        φ.toLinearMap (grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.succ polyX) := by
    rw [hd0]; exact map_sub φ.toLinearMap _ _
  have h1 : φ.toLinearMap (grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.castSucc polyY) =
      polyY (k := k) • φ.toLinearMap (grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.castSucc 1) := by
    rw [← grFree_smul_single (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) polyY r.castSucc, map_smul]
  have h2 : φ.toLinearMap (grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.succ polyX) =
      polyX (k := k) • φ.toLinearMap (grFreeSingle (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) r.succ 1) := by
    rw [← grFree_smul_single (I := (truncPolyRes (k := k) mN).idx 0) (deg := (truncPolyRes (k := k) mN).deg 0) polyX r.succ, map_smul]
  rw [hsub, h1, h2]
  rfl

private theorem truncPoly_ext0_finrank {k : Type} [Field k] (d : ℤ) (mN : ℕ) :
    Module.finrank k (GrExtOfRes (truncPolyRes mN) (shiftMod (-d) (selfMod (poly2Alg k))) 0) =
      (if d ≤ 0 then (1 - d).toNat else 0) := by
  let N := shiftMod (-d) (selfMod (poly2Alg k))
  let eF0 := truncPolyEF0 (k := k) d mN
  let eF1 := truncPolyEF1 (k := k) d mN
  let eQ : GrExtOfRes (truncPolyRes mN) N 0 ≃ₗ[k] cocycles (truncPolyRes mN) N 0 :=
    Submodule.quotEquivOfEqBot _ rfl
  let eKer : cocycles (truncPolyRes mN) N 0 ≃ₗ[k] LinearMap.ker (truncPolyDelta0 (k := k) d mN) :=
    { toFun := fun φ => ⟨eF0 φ.1, by
        rw [LinearMap.mem_ker, ← truncPoly_comm_cob]
        have h0 : coboundary (truncPolyRes mN) N 0 φ.1 = 0 := φ.2
        rw [h0, map_zero]⟩
      map_add' := fun _ _ => by apply Subtype.ext; exact map_add eF0 _ _
      map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul eF0 _ _
      invFun := fun v => ⟨eF0.symm v.1, by
        change coboundary (truncPolyRes mN) N 0 (eF0.symm v.1) = 0
        apply eF1.injective
        rw [truncPoly_comm_cob, eF0.apply_symm_apply, map_zero]
        exact v.2⟩
      left_inv := fun φ => Subtype.ext (eF0.symm_apply_apply φ.1)
      right_inv := fun v => Subtype.ext (eF0.apply_symm_apply v.1) }
  rw [(eQ.trans (eKer.trans (truncPolyKerEquiv d mN).symm)).finrank_eq, polyPiece_finrank]
  split_ifs with h1 h2
  · omega
  · omega
  · omega
  · rfl

private theorem truncPoly_ext1_finrank {k : Type} [Field k] (d : ℤ) (mN : ℕ) (hmd : d - 1 ≤ (mN : ℤ)) :
    Module.finrank k (GrExtOfRes (truncPolyRes mN) (shiftMod (-d) (selfMod (poly2Alg k))) 1) =
      (if 2 ≤ d then (d - 1).toNat else 0) := by
  let Amod := selfMod (poly2Alg k)
  let N := shiftMod (-d) Amod
  let eF0 := truncPolyEF0 (k := k) d mN
  let eF1 := truncPolyEF1 (k := k) d mN
  have hcoc1 : cocycles (truncPolyRes mN) N 1 = ⊤ := by
    rw [eq_top_iff]; intro φ _
    change φ.comp (truncPolyD mN 1) = 0
    exact grHom_ext (fun _ => map_zero φ.toLinearMap)
  have hrange : (coboundaries (truncPolyRes mN) N 1).map
      (((LinearEquiv.ofEq _ _ hcoc1).trans Submodule.topEquiv).trans eF1).toLinearMap =
      LinearMap.range (truncPolyDelta0 (k := k) d mN) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩, rfl⟩
      refine ⟨eF0 ψ, ?_⟩
      rw [← truncPoly_comm_cob]
      have h1 : coboundary (truncPolyRes mN) N 0 ψ = φ := hψ
      rw [h1]; rfl
    · rintro ⟨w, rfl⟩
      let ψ := eF0.symm w
      refine ⟨⟨coboundary (truncPolyRes mN) N 0 ψ, by
        change (coboundary (truncPolyRes mN) N 0 ψ).comp (truncPolyD mN 1) = 0
        exact grHom_ext (fun _ => map_zero (coboundary (truncPolyRes mN) N 0 ψ).toLinearMap)⟩, ⟨ψ, rfl⟩, ?_⟩
      change eF1 (coboundary (truncPolyRes mN) N 0 ψ) = truncPolyDelta0 d mN w
      rw [truncPoly_comm_cob, eF0.apply_symm_apply]
  let eTop := ((LinearEquiv.ofEq _ _ hcoc1).trans Submodule.topEquiv).trans eF1
  let eCoker : GrExtOfRes (truncPolyRes mN) N 1 ≃ₗ[k]
      (Fin mN → (selfMod (poly2Alg k)).piece ((mN + 1 : ℤ) - d)) ⧸ LinearMap.range (truncPolyDelta0 (k := k) d mN) :=
    Submodule.Quotient.equiv _ _ eTop hrange
  rw [eCoker.finrank_eq]
  have : Module.Finite k ((selfMod (poly2Alg k)).piece ((mN : ℤ) - d)) := polyPiece_finite _
  have : Module.Finite k ((selfMod (poly2Alg k)).piece ((mN + 1 : ℤ) - d)) := polyPiece_finite _
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (truncPolyDelta0 (k := k) d mN))
  have hrank := Submodule.finrank_quotient_add_finrank (LinearMap.ker (truncPolyDelta0 (k := k) d mN))
  rw [(LinearMap.quotKerEquivRange (truncPolyDelta0 (k := k) d mN)).finrank_eq] at hrank
  have hdom : Module.finrank k (Fin (mN + 1) → (selfMod (poly2Alg k)).piece ((mN : ℤ) - d)) =
      (mN + 1) * (if 0 ≤ (mN : ℤ) - d then ((mN : ℤ) - d).toNat + 1 else 0) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, polyPiece_finrank]
  have hcod : Module.finrank k (Fin mN → (selfMod (poly2Alg k)).piece ((mN + 1 : ℤ) - d)) =
      mN * (if 0 ≤ (mN + 1 : ℤ) - d then ((mN + 1 : ℤ) - d).toNat + 1 else 0) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, polyPiece_finrank]
  have hker : Module.finrank k (LinearMap.ker (truncPolyDelta0 (k := k) d mN)) =
      if 0 ≤ -d then (-d).toNat + 1 else 0 := by
    rw [← (truncPolyKerEquiv d mN).finrank_eq, polyPiece_finrank]
  rw [hdom, hker] at hrank
  rw [hcod] at hquot
  have hpos1 : 0 ≤ (mN + 1 : ℤ) - d := by omega
  rw [if_pos hpos1] at hquot
  by_cases hmd0 : 0 ≤ (mN : ℤ) - d
  · rw [if_pos hmd0] at hrank
    set a := ((mN : ℤ) - d).toNat
    have ha : (a : ℤ) = (mN : ℤ) - d := Int.toNat_of_nonneg hmd0
    have ha1 : ((mN + 1 : ℤ) - d).toNat = a + 1 := by omega
    rw [ha1] at hquot
    by_cases hd0 : 0 ≤ -d
    · rw [if_pos hd0] at hrank
      have hd_neg : ¬ (2 ≤ d) := by omega
      rw [if_neg hd_neg]
      have hrel : mN * (a + 1 + 1) + ((-d).toNat + 1) = (mN + 1) * (a + 1) := by
        have : (mN : ℤ) * (a + 1 + 1) + (-d + 1) = (mN + 1) * (a + 1) := by
          rw [ha]; ring
        zify [Int.toNat_of_nonneg hd0]; linarith
      omega
    · rw [if_neg hd0] at hrank
      by_cases hd2 : 2 ≤ d
      · rw [if_pos hd2]
        have hrel : mN * (a + 1 + 1) = (mN + 1) * (a + 1) + (d - 1).toNat := by
          have : (mN : ℤ) * (a + 1 + 1) = (mN + 1) * (a + 1) + (d - 1) := by
            rw [ha]; ring
          zify [Int.toNat_of_nonneg (show 0 ≤ d - 1 by omega)]; linarith
        omega
      · rw [if_neg hd2]
        have hd1 : d = 1 := by omega
        have hrel : mN * (a + 1 + 1) = (mN + 1) * (a + 1) := by
          have : (mN : ℤ) * (a + 1 + 1) = (mN + 1) * (a + 1) := by
            rw [ha, hd1]; ring
          exact_mod_cast this
        omega
  · rw [if_neg hmd0, mul_zero] at hrank
    have hd_eq : d = (mN : ℤ) + 1 := by omega
    have hnegd : ¬ (0 ≤ -d) := by omega
    rw [if_neg hnegd] at hrank
    have hzero_a1 : ((mN + 1 : ℤ) - d).toNat = 0 := by omega
    rw [hzero_a1] at hquot
    by_cases hd2 : 2 ≤ d
    · rw [if_pos hd2]; omega
    · rw [if_neg hd2]; omega

/-- Exact Serre cohomology dimensions on `ℙ¹_k` for `m ≥ max 0 (d - 1)`. -/
private theorem truncPoly_ext_formula {k : Type} [Field k] (d m : ℤ) (hm : m ≥ max 0 (d - 1))
    (res : GrFreeRes (truncMod m (selfMod (poly2Alg k)))) :
    Module.finrank k (GrExtOfRes res (truncMod m (shiftMod (-d) (selfMod (poly2Alg k)))) 0) =
      (if d ≤ 0 then (1 - d).toNat else 0) ∧
    Module.finrank k (GrExtOfRes res (truncMod m (shiftMod (-d) (selfMod (poly2Alg k)))) 1) =
      (if 2 ≤ d then (d - 1).toNat else 0) ∧
    ∀ i ≥ 2, Subsingleton (GrExtOfRes res (truncMod m (shiftMod (-d) (selfMod (poly2Alg k)))) i) := by
  have hm0 : 0 ≤ m := le_trans (le_max_left _ _) hm
  have hmd : d - 1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨mN, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  let Amod := selfMod (poly2Alg k)
  let N := shiftMod (-d) Amod
  have htransfer : ∀ i : ℕ,
      Nonempty (GrExtOfRes res (truncMod (mN : ℤ) N) i ≃ₗ[k] GrExtOfRes (truncPolyRes mN) N i) := by
    intro i
    let e2nd : GrExtOfRes res (truncMod (mN : ℤ) N) i ≃ₗ[k] GrExtOfRes res N i :=
      LinearEquiv.ofBijective (mapSecondExt res (truncIncl (mN : ℤ) N) i)
        (part2_second_trunc (poly2Alg k) Amod N (mN : ℤ) i res)
    exact ⟨e2nd.trans (grExtEquivOfRes res (truncPolyRes mN) N i)⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases htransfer 0 with ⟨e0⟩; rw [e0.finrank_eq, truncPoly_ext0_finrank]
  · rcases htransfer 1 with ⟨e1⟩; rw [e1.finrank_eq, truncPoly_ext1_finrank d mN hmd]
  · intro i hi
    rcases htransfer i with ⟨ei⟩
    have hE : IsEmpty ((truncPolyRes (k := k) mN).idx i) := by
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => change IsEmpty Empty; infer_instance
    have : Subsingleton (GrExtOfRes (truncPolyRes mN) N i) :=
      grExt_subsingleton_of_isEmpty (truncPolyRes mN) i hE
    exact ei.injective.subsingleton

/-- Unbounded family non-uniformity on `ℙ¹_k`: at `d = m + 2`, `Ext^1` vanishes at `m`
but has dimension `m + 1` once stabilized at `n = m + 2`. -/
private theorem truncPoly_unbounded_counterexample {k : Type} [Field k] (m : ℤ) (hm : 0 ≤ m)
    (res_m : GrFreeRes (truncMod m (selfMod (poly2Alg k))))
    (res_n : GrFreeRes (truncMod (m + 2) (selfMod (poly2Alg k)))) :
    Subsingleton (GrExtOfRes res_m (truncMod m (shiftMod (-(m + 2)) (selfMod (poly2Alg k)))) 1) ∧
    Module.finrank k (GrExtOfRes res_n (truncMod (m + 2) (shiftMod (-(m + 2)) (selfMod (poly2Alg k)))) 1) =
      (m + 1).toNat := by
  obtain ⟨mN, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  let Amod := selfMod (poly2Alg k)
  let N := shiftMod (-((mN : ℤ) + 2)) Amod
  constructor
  · let e2nd : GrExtOfRes res_m (truncMod (mN : ℤ) N) 1 ≃ₗ[k] GrExtOfRes res_m N 1 :=
      LinearEquiv.ofBijective (mapSecondExt res_m (truncIncl (mN : ℤ) N) 1)
        (part2_second_trunc (poly2Alg k) Amod N (mN : ℤ) 1 res_m)
    have hsub : Subsingleton (GrExtOfRes (truncPolyRes mN) N 1) := by
      have : Subsingleton (N.piece ((mN + 1 : ℤ))) := Subsingleton.intro (fun x y => by
        apply Subtype.ext
        rcases x.2 with ⟨gx, hgx⟩
        rcases y.2 with ⟨gy, hgy⟩
        rw [← hgx, ← hgy]
        exact (selfMod_poly_proj_neg ((mN + 1 : ℤ) + -((mN : ℤ) + 2)) (by omega) gx).trans
          (selfMod_poly_proj_neg ((mN + 1 : ℤ) + -((mN : ℤ) + 2)) (by omega) gy).symm)
      have : ∀ i : (truncPolyRes (k := k) mN).idx 1, Subsingleton (N.piece ((truncPolyRes (k := k) mN).deg 1 i)) :=
        fun _ => ‹Subsingleton (N.piece (mN + 1 : ℤ))›
      have : Subsingleton ((i : (truncPolyRes (k := k) mN).idx 1) → N.piece ((truncPolyRes (k := k) mN).deg 1 i)) := inferInstance
      have : Subsingleton (GrHom (grFreeMod (poly2Alg k) ((truncPolyRes (k := k) mN).idx 1) ((truncPolyRes (k := k) mN).deg 1)) N) :=
        (grFreeHomEquiv ((truncPolyRes (k := k) mN).idx 1) ((truncPolyRes (k := k) mN).deg 1) N).injective.subsingleton
      have : Subsingleton (cocycles (truncPolyRes mN) N 1) := inferInstance
      exact (Submodule.Quotient.mk_surjective _).subsingleton
    have hsub_res : Subsingleton (GrExtOfRes res_m N 1) :=
      (grExtEquivOfRes res_m (truncPolyRes mN) N 1).injective.subsingleton
    exact e2nd.injective.subsingleton
  · have hform := (truncPoly_ext_formula (k := k) ((mN : ℤ) + 2) ((mN : ℤ) + 2) (by omega) res_n).2.1
    rw [if_pos (by omega)] at hform
    have heq : ((mN : ℤ) + 2 - 1).toNat = ((mN : ℤ) + 1).toNat := by omega
    rw [hform, heq]

end OMA.P_mo_460282

theorem OMA.solution : type_of% @OMA.S_mo_460282.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ A M
    exact ⟨⟨OMA.P_mo_460282.canonRes M⟩, fun N i res₁ res₂ =>
      ⟨OMA.P_mo_460282.liftChainMap res₂ res₁ (OMA.S_mo_460282.GrHom.id M),
       OMA.P_mo_460282.chainMapExt_bijective_of_id _ N i⟩⟩
  · intro k _ A M N m i res
    exact OMA.P_mo_460282.part2_second_trunc A M N m i res
  · intro k _ A M N hfin hvan i
    rcases hvan i with ⟨mi, hmi⟩
    rcases hvan (i + 1) with ⟨mi1, hmi1⟩
    refine ⟨max mi mi1, fun m hm res_m res_m1 cm => ?_⟩
    have : Module.Finite k (M.piece m) := hfin m
    exact OMA.P_mo_460282.truncStep_bijective_of_vanish M N m i
      (hmi m (le_trans (le_max_left _ _) hm))
      (hmi1 m (le_trans (le_max_right _ _) hm))
      res_m res_m1 cm
  · intro k _ A S M N R hfin hvan s i m hm res_m res_m1 cm
    have : Module.Finite k (M.piece m) := hfin m
    exact OMA.P_mo_460282.truncStep_bijective_of_vanish M (N s) m i
      (hvan s i m hm) (hvan s (i + 1) m hm) res_m res_m1 cm
  · intro k _
    exact ⟨fun d j m hm resK => OMA.P_mo_460282.koszul_ext_subsingleton d j m hm resK,
      fun d resK => OMA.P_mo_460282.koszul_ext2_finrank d resK,
      fun d m hm res => OMA.P_mo_460282.truncPoly_ext_formula d m hm res,
      fun m hm res_m res_n => OMA.P_mo_460282.truncPoly_unbounded_counterexample m hm res_m res_n⟩
