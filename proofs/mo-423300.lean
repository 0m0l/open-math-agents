import OMAStatements.S_mo_423300
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Small.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Proof of MathOverflow 423300 (Bullet 2)

For any fixed set `C : Type u` of path/connected components and any family of groups
`G : C → ℕ → Type u`, and for any universe `v`, we prove that both:
1. the quotient of topological spaces in `TopCat.{v}` realizing `(C, G)` by zigzag weak homotopy
   equivalence, and
2. the quotient of Kan complexes in `SSet.{v}` realizing `(C, G)` by zigzag weak homotopy
   equivalence,
are `u`-small.

The proof uses downward Löwenheim–Skolem closures:
- For topological spaces, a transfinite chain of length `θ = (continuum.{u}).succ` extracts a
  subspace `A ⊆ X` of cardinality at most `((max κ θ) ^ 𝔠)` whose inclusion `A ↪ X` is a weak
  homotopy equivalence; regularity of `θ > 𝔠` ensures every generalized loop `I^{n+1} → A` lands
  in a single stage `A α`.
- For Kan complexes, an `ω`-step chain of subcomplexes extracts a Kan subcomplex `S ≤ X` with at
  most `κ` simplices in every dimension whose inclusion `S ↪ X` is a weak homotopy equivalence;
  finiteness of horns and of `Δ[n + 1] ⊗ Δ[1]` ensures every horn and every homotopy lifts inside
  a single finite stage.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Cardinal Topology unitInterval

namespace OMA.Proof_mo_423300

open OMA.S_mo_423300

universe u v w

/-! ### Shared cardinal helpers -/

/-- Base infinite cardinal dominating `C` and every `G c n`. -/
private noncomputable def baseCard (C : Type u) (G : C → ℕ → Type u) : Cardinal.{u} :=
  max Cardinal.aleph0
    (#C + Cardinal.sum (fun p : C × ℕ => #(G p.1 p.2)))

private lemma aleph0_le_baseCard (C : Type u) (G : C → ℕ → Type u) :
    ℵ₀ ≤ baseCard C G :=
  le_max_left _ _

private lemma mk_C_le_baseCard (C : Type u) (G : C → ℕ → Type u) :
    #C ≤ baseCard C G :=
  (le_add_right le_rfl).trans (le_max_right _ _)

private lemma mk_G_le_baseCard (C : Type u) (G : C → ℕ → Type u) (c : C) (n : ℕ) :
    #(G c n) ≤ baseCard C G :=
  (Cardinal.le_sum (fun p : C × ℕ => #(G p.1 p.2)) (c, n)).trans
    ((le_add_left le_rfl).trans (le_max_right _ _))

/-- Shorthand for `#α` lifted to `Cardinal.{max u v}`. -/
private noncomputable abbrev mkL (α : Type v) : Cardinal.{max u v} :=
  Cardinal.lift.{u, v} #α

private lemma mkL_union_le {X : Type v} {S T : Set X} {c : Cardinal.{max u v}}
    (hS : mkL.{u, v} S ≤ c) (hT : mkL.{u, v} T ≤ c) (hc : ℵ₀ ≤ c) :
    mkL.{u, v} (S ∪ T : Set X) ≤ c := by
  calc
    mkL.{u, v} (S ∪ T : Set X)
      ≤ Cardinal.lift.{u, v} (#S + #T) := Cardinal.lift_le.mpr (Cardinal.mk_union_le S T)
    _ = mkL.{u, v} S + mkL.{u, v} T := Cardinal.lift_add _ _
    _ ≤ c + c := add_le_add hS hT
    _ = c := Cardinal.add_eq_self hc

private lemma mkL_iUnion_le {X : Type v} {ι : Type v} {f : ι → Set X}
    {c : Cardinal.{max u v}} (hι : mkL.{u, v} ι ≤ c) (hf : ∀ i, mkL.{u, v} (f i) ≤ c)
    (hc : ℵ₀ ≤ c) :
    mkL.{u, v} (⋃ i, f i : Set X) ≤ c := by
  calc
    mkL.{u, v} (⋃ i, f i : Set X)
      ≤ Cardinal.lift.{u, v} (Cardinal.sum (fun i => #(f i))) :=
        Cardinal.lift_le.mpr Cardinal.mk_iUnion_le_sum_mk
    _ = Cardinal.sum (fun i => mkL.{u, v} (f i)) := Cardinal.lift_sum _
    _ ≤ Cardinal.sum (fun _ : ι => c) := Cardinal.sum_le_sum _ _ hf
    _ = mkL.{u, v} ι * c := by
        rw [Cardinal.sum_const, Cardinal.lift_id'.{v, u}, congr_fun Cardinal.lift_umax.{v, u}]
    _ ≤ c * c := mul_le_mul' hι le_rfl
    _ = c := Cardinal.mul_eq_self hc

private lemma mkL_iUnion_zero_le {X : Type v} {ι : Type 0} {f : ι → Set X}
    {c : Cardinal.{max u v}} (hι : Cardinal.lift.{max u v, 0} #ι ≤ c)
    (hf : ∀ i, mkL.{u, v} (f i) ≤ c) (hc : ℵ₀ ≤ c) :
    mkL.{u, v} (⋃ i, f i : Set X) ≤ c := by
  have heq : (⋃ i : ι, f i) = ⋃ i : ULift.{v, 0} ι, f i.down := by
    ext x
    simp
  rw [heq]
  refine mkL_iUnion_le ?_ (fun i => hf i.down) hc
  simpa [mkL, Cardinal.mk_uLift, Cardinal.lift_lift] using hι

private lemma mkL_iUnion_u_le {X : Type v} {ι : Type u} {f : ι → Set X}
    {c : Cardinal.{max u v}} (hι : Cardinal.lift.{v, u} #ι ≤ c)
    (hf : ∀ i, mkL.{u, v} (f i) ≤ c) (hc : ℵ₀ ≤ c) :
    mkL.{u, v} (⋃ i, f i : Set X) ≤ c := by
  have h1 :
      mkL.{u, v} (⋃ i : ι, f i : Set X)
        ≤ Cardinal.lift.{v, u} #ι * ⨆ i : ι, mkL.{u, v} (f i) :=
    Cardinal.mk_iUnion_le_lift f
  have h2 : (⨆ i : ι, mkL.{u, v} (f i)) ≤ c := ciSup_le' hf
  calc
    mkL.{u, v} (⋃ i : ι, f i : Set X)
      ≤ Cardinal.lift.{v, u} #ι * ⨆ i : ι, mkL.{u, v} (f i) := h1
    _ ≤ c * c := mul_le_mul' hι h2
    _ = c := Cardinal.mul_eq_self hc

private lemma mkL_sigma_le {α : Type v} {β : α → Type v} {c : Cardinal.{max u v}}
    (hα : mkL.{u, v} α ≤ c) (hβ : ∀ a, mkL.{u, v} (β a) ≤ c) (hc : ℵ₀ ≤ c) :
    mkL.{u, v} (Σ a, β a) ≤ c := by
  calc
    mkL.{u, v} (Σ a, β a)
      = Cardinal.lift.{u, v} (Cardinal.sum (fun a => #(β a))) := by
        rw [mkL, Cardinal.mk_sigma]
    _ = Cardinal.sum (fun a => mkL.{u, v} (β a)) := Cardinal.lift_sum _
    _ ≤ Cardinal.sum (fun _ : α => c) := Cardinal.sum_le_sum _ _ hβ
    _ = mkL.{u, v} α * c := by
        rw [Cardinal.sum_const, Cardinal.lift_id'.{v, u}, congr_fun Cardinal.lift_umax.{v, u}]
    _ ≤ c * c := mul_le_mul' hα le_rfl
    _ = c := Cardinal.mul_eq_self hc

private lemma mkL_prod_le {α β : Type v} {c : Cardinal.{max u v}}
    (hα : mkL.{u, v} α ≤ c) (hβ : mkL.{u, v} β ≤ c) (hc : ℵ₀ ≤ c) :
    mkL.{u, v} (α × β) ≤ c := by
  calc
    mkL.{u, v} (α × β) = mkL.{u, v} α * mkL.{u, v} β := by
      simp [mkL, Cardinal.mk_prod, Cardinal.lift_mul]
    _ ≤ c * c := mul_le_mul' hα hβ
    _ = c := Cardinal.mul_eq_self hc

private lemma mkL_subtype_le {α : Type v} {p : α → Prop} {c : Cardinal.{max u v}}
    (hα : mkL.{u, v} α ≤ c) :
    mkL.{u, v} { a : α // p a } ≤ c :=
  (Cardinal.lift_le.mpr (Cardinal.mk_subtype_le p)).trans hα

private lemma mkL_le_of_injective {α β : Type v} {f : α → β} (hf : Function.Injective f)
    {c : Cardinal.{max u v}} (hβ : mkL.{u, v} β ≤ c) :
    mkL.{u, v} α ≤ c :=
  (Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective hf)).trans hβ

private lemma mkL_range_zero_le {α : Type 0} {X : Type v} (g : α → X)
    {c : Cardinal.{max u v}} (hα : Cardinal.lift.{max u v, 0} #α ≤ c) :
    mkL.{u, v} (Set.range g) ≤ c := by
  have h0 : Cardinal.lift.{0, v} #(Set.range g) ≤ Cardinal.lift.{v, 0} #α :=
    Cardinal.mk_range_le_lift
  have h1 : mkL.{u, v} (Set.range g) ≤ Cardinal.lift.{max u v, 0} #α := by
    have := Cardinal.lift_le.{u, v}.mpr h0
    simpa [mkL, Cardinal.lift_lift] using this
  exact h1.trans hα

private lemma mkL_arrow_zero {α : Type 0} {β : Type v} :
    mkL.{u, v} (α → β) = (mkL.{u, v} β) ^ (Cardinal.lift.{max u v, 0} #α) := by
  have e : (α → β) ≃ (ULift.{v, 0} α → β) :=
    Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl β)
  simp [mkL, Cardinal.mk_congr e, Cardinal.lift_power, Cardinal.mk_uLift]

private lemma card_pow_nat_le {c : Cardinal.{w}} (hc : ℵ₀ ≤ c) :
    ∀ n : ℕ, c ^ (n : Cardinal.{w}) ≤ c
  | 0 => by
      rw [Nat.cast_zero, Cardinal.power_zero]
      exact Cardinal.one_le_aleph0.trans hc
  | n + 1 => by
      rw [Nat.cast_add, Nat.cast_one, Cardinal.power_add, Cardinal.power_one]
      exact (mul_le_mul' (card_pow_nat_le hc n) le_rfl).trans (Cardinal.mul_eq_self hc).le

private lemma mk_lift_finite_zero {α : Type 0} [Finite α] :
    Cardinal.lift.{w, 0} #α ≤ ℵ₀ := by
  simp

/-! ### Part 1: Topological spaces -/

private noncomputable def topTheta : Cardinal.{u} :=
  Order.succ Cardinal.continuum.{u}

private lemma topTheta_isRegular : (topTheta.{u}).IsRegular :=
  Cardinal.isRegular_succ Cardinal.aleph0_le_continuum

private lemma continuum_lt_topTheta : Cardinal.continuum.{u} < topTheta.{u} :=
  Order.lt_succ _

private lemma aleph0_le_topTheta : ℵ₀ ≤ topTheta.{u} :=
  Cardinal.aleph0_le_continuum.trans continuum_lt_topTheta.le

private noncomputable def topLambda (C : Type u) (G : C → ℕ → Type u) : Cardinal.{u} :=
  (max (baseCard C G) topTheta.{u}) ^ Cardinal.continuum.{u}

private lemma max_le_topLambda (C : Type u) (G : C → ℕ → Type u) :
    max (baseCard C G) topTheta.{u} ≤ topLambda C G := by
  have h1 : (1 : Cardinal.{u}) ≤ Cardinal.continuum.{u} :=
    Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum
  have h0 : (max (baseCard C G) topTheta.{u}) ^ (1 : Cardinal.{u})
      ≤ (max (baseCard C G) topTheta.{u}) ^ Cardinal.continuum.{u} :=
    Cardinal.power_le_power_left
      (Cardinal.aleph0_pos.trans_le ((aleph0_le_baseCard C G).trans (le_max_left _ _))).ne' h1
  simpa [topLambda] using h0

private lemma baseCard_le_topLambda (C : Type u) (G : C → ℕ → Type u) :
    baseCard C G ≤ topLambda C G :=
  (le_max_left _ _).trans (max_le_topLambda C G)

private lemma topTheta_le_topLambda (C : Type u) (G : C → ℕ → Type u) :
    topTheta.{u} ≤ topLambda C G :=
  (le_max_right _ _).trans (max_le_topLambda C G)

private lemma aleph0_le_topLambda (C : Type u) (G : C → ℕ → Type u) :
    ℵ₀ ≤ topLambda C G :=
  (aleph0_le_baseCard C G).trans (baseCard_le_topLambda C G)

private lemma continuum_le_topLambda (C : Type u) (G : C → ℕ → Type u) :
    Cardinal.continuum.{u} ≤ topLambda C G :=
  continuum_lt_topTheta.le.trans (topTheta_le_topLambda C G)

private lemma topLambda_power_continuum (C : Type u) (G : C → ℕ → Type u) :
    (topLambda C G) ^ Cardinal.continuum.{u} = topLambda C G := by
  rw [topLambda, ← Cardinal.power_mul, Cardinal.continuum_mul_self]

private lemma mk_unitInterval_le : #unitInterval ≤ Cardinal.continuum.{0} := by
  calc
    #unitInterval ≤ #ℝ := Cardinal.mk_subtype_le _
    _ = Cardinal.continuum.{0} := Cardinal.mk_real

private lemma continuum_power_nat_le (n : ℕ) :
    Cardinal.continuum.{0} ^ (n : Cardinal.{0}) ≤ Cardinal.continuum.{0} :=
  card_pow_nat_le Cardinal.aleph0_le_continuum n

private lemma mk_cube_le (n : ℕ) :
    #(Fin (n + 1) → unitInterval) ≤ Cardinal.continuum.{0} := by
  simp only [Cardinal.mk_arrow, Cardinal.mk_fin, Cardinal.lift_id]
  exact (Cardinal.power_le_power_right mk_unitInterval_le).trans (continuum_power_nat_le (n + 1))

private lemma mk_prod_cube_le (n : ℕ) :
    #(unitInterval × (Fin (n + 1) → unitInterval)) ≤ Cardinal.continuum.{0} := by
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact (mul_le_mul' mk_unitInterval_le (mk_cube_le n)).trans Cardinal.continuum_mul_self.le

/-- The subspace inclusion into `X` as a morphism in `TopCat.{v}`. -/
private def subspaceIncl {X : TopCat.{v}} (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Initial stage: one basepoint per path component of `X`. -/
private noncomputable def topBase (X : TopCat.{v}) : Set X :=
  Set.range (fun c : ZerothHomotopy X => (ZerothHomotopy.mk_surjective c).choose)

/-- Add one path in `X` between every pair of points in `S` joined in `X`. -/
private noncomputable def topPathClosure (X : TopCat.{v}) (S : Set X) : Set X :=
  ⋃ p : { q : S × S // Joined (q.1 : X) (q.2 : X) },
    Set.range (p.2.somePath : unitInterval → X)

/-- Add one `GenLoop` representative in `X` for every homotopy class based in `S`. -/
private noncomputable def topLoopClosure (X : TopCat.{v}) (S : Set X) : Set X :=
  ⋃ n : ℕ,
    ⋃ p : Σ (x : S), HomotopyGroup.Pi (n + 1) X x.1,
      Set.range ((@Quotient.out (GenLoop (Fin (n + 1)) X p.1.1)
        (GenLoop.Homotopic.setoid (Fin (n + 1)) p.1.1) p.2) :
        (Fin (n + 1) → unitInterval) → X)

/-- Add one relative homotopy in `X` for every pair of loops in `S` homotopic in `X`. -/
private noncomputable def topHomotopyClosure (X : TopCat.{v}) (S : Set X) : Set X :=
  ⋃ n : ℕ,
    ⋃ p :
      { q : Σ (x : S),
          GenLoop (Fin (n + 1)) S x × GenLoop (Fin (n + 1)) S x //
        GenLoop.Homotopic
          (genLoopMap (subspaceIncl S) q.1 n q.2.1)
          (genLoopMap (subspaceIncl S) q.1 n q.2.2) },
      Set.range (p.2.some : unitInterval × (Fin (n + 1) → unitInterval) → X)

/-- Single closure step for topological spaces. -/
private noncomputable def topStep (X : TopCat.{v}) (S : Set X) : Set X :=
  S ∪ topPathClosure X S ∪ topLoopClosure X S ∪ topHomotopyClosure X S

private lemma subset_topStep (X : TopCat.{v}) (S : Set X) : S ⊆ topStep X S :=
  fun _ hx => Or.inl (Or.inl (Or.inl hx))

/-- Transfinite Löwenheim–Skolem chain on `Ordinal.{u}`. -/
private noncomputable def topChain (X : TopCat.{v}) (α : Ordinal.{u}) : Set X :=
  Ordinal.limitRecOn α
    (topBase X)
    (fun _ S => topStep X S)
    (fun β _ f =>
      ⋃ i : β.ToType, f (Ordinal.typein (α := β.ToType) (· < ·) i) (Ordinal.typein_lt_self i))

private lemma topChain_zero (X : TopCat.{v}) : topChain X 0 = topBase X :=
  Ordinal.limitRecOn_zero _ _ _

private lemma topChain_add_one (X : TopCat.{v}) (α : Ordinal.{u}) :
    topChain X (α + 1) = topStep X (topChain X α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma topChain_limit (X : TopCat.{v}) (β : Ordinal.{u}) (hβ : Order.IsSuccLimit β) :
    topChain X β = ⋃ i : β.ToType, topChain X (Ordinal.typein (α := β.ToType) (· < ·) i) :=
  Ordinal.limitRecOn_limit β _ _ _ hβ

private lemma topChain_mono (X : TopCat.{v}) : Monotone (topChain.{u, v} X) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero =>
      have h0 : α = 0 := le_antisymm hαβ bot_le
      subst h0
      exact Set.Subset.rfl
  | add_one γ ih =>
      rcases eq_or_lt_of_le hαβ with rfl | hlt
      · exact Set.Subset.rfl
      · have hle : α ≤ γ := Order.lt_succ_iff.mp hlt
        rw [topChain_add_one]
        exact (ih hle).trans (subset_topStep X _)
  | limit β hβ _ =>
      rcases eq_or_lt_of_le hαβ with rfl | hlt
      · exact Set.Subset.rfl
      · rw [topChain_limit X β hβ]
        have hlt' : α < Ordinal.type (α := β.ToType) (· < ·) := by rwa [Ordinal.type_toType]
        let i : β.ToType := Ordinal.enum (α := β.ToType) (· < ·) ⟨α, hlt'⟩
        have hi : Ordinal.typein (α := β.ToType) (· < ·) i = α :=
          Ordinal.typein_enum (· < ·) hlt'
        intro x hx
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        rw [hi]
        exact hx

/-- The union of the chain up to `topTheta.ord`. -/
private noncomputable def topTotal (X : TopCat.{v}) : Set X :=
  ⋃ i : (topTheta.{u}.ord).ToType,
    topChain.{u, v} X (Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·) i)

private lemma topChain_subset_topTotal (X : TopCat.{v}) {α : Ordinal.{u}}
    (hα : α < topTheta.{u}.ord) :
    topChain.{u, v} X α ⊆ topTotal.{u, v} X := by
  have hα' : α < Ordinal.type (α := (topTheta.{u}.ord).ToType) (· < ·) := by
    rwa [Ordinal.type_toType]
  let i : (topTheta.{u}.ord).ToType :=
    Ordinal.enum (α := (topTheta.{u}.ord).ToType) (· < ·) ⟨α, hα'⟩
  have hi : Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·) i = α :=
    Ordinal.typein_enum (· < ·) hα'
  intro x hx
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [hi]
  exact hx

private lemma mkL_topStep_le {C : Type u} {G : C → ℕ → Type u} [∀ c n, Group (G c n)]
    {X : TopCat.{v}} (hX : HasTopHomotopyGroups X C G) {S : Set X}
    (hS : mkL.{u, v} S ≤ Cardinal.lift.{v, u} (topLambda C G)) :
    mkL.{u, v} (topStep X S) ≤ Cardinal.lift.{v, u} (topLambda C G) := by
  set L : Cardinal.{max u v} := Cardinal.lift.{v, u} (topLambda C G)
  have hAleph : ℵ₀ ≤ L := Cardinal.aleph0_le_lift.mpr (aleph0_le_topLambda C G)
  have hNat : Cardinal.lift.{max u v, 0} #ℕ ≤ L := by
    rw [Cardinal.mk_denumerable, Cardinal.lift_aleph0]
    exact hAleph
  have hCont : Cardinal.continuum.{max u v} ≤ L := by
    simpa [L] using Cardinal.lift_le.{v, u}.mpr (continuum_le_topLambda C G)
  have hLpow : L ^ Cardinal.continuum.{max u v} = L := by
    change (Cardinal.lift.{v, u} (topLambda C G)) ^ Cardinal.continuum.{max u v} = _
    rw [← Cardinal.lift_continuum.{v, u}, ← Cardinal.lift_power, topLambda_power_continuum]
  obtain ⟨eC, hG⟩ := hX
  have hPi_le : ∀ (x : X) (n : ℕ), mkL.{u, v} (HomotopyGroup.Pi (n + 1) X x) ≤ L := by
    intro x n
    obtain ⟨eg⟩ := hG x n
    have heq :
        mkL.{u, v} (HomotopyGroup.Pi (n + 1) X x)
          = Cardinal.lift.{v, u} #(G (eC (ZerothHomotopy.mk x)) n) :=
      Cardinal.lift_mk_eq'.mpr ⟨eg.toEquiv⟩
    rw [heq]
    exact Cardinal.lift_le.mpr
      ((mk_G_le_baseCard C G _ n).trans (baseCard_le_topLambda C G))
  have hPath : mkL.{u, v} (topPathClosure X S) ≤ L := by
    refine mkL_iUnion_le (mkL_subtype_le (mkL_prod_le hS hS hAleph)) (fun p => ?_) hAleph
    refine mkL_range_zero_le _ ?_
    exact (Cardinal.lift_le.{max u v, 0}.mpr mk_unitInterval_le).trans
      (by simpa using hCont)
  have hLoop : mkL.{u, v} (topLoopClosure X S) ≤ L := by
    refine mkL_iUnion_zero_le hNat (fun n => ?_) hAleph
    refine mkL_iUnion_le (mkL_sigma_le hS (fun x => hPi_le x.1 n) hAleph) (fun p => ?_) hAleph
    refine mkL_range_zero_le _ ?_
    exact (Cardinal.lift_le.{max u v, 0}.mpr (mk_cube_le n)).trans (by simpa using hCont)
  have hHom : mkL.{u, v} (topHomotopyClosure X S) ≤ L := by
    refine mkL_iUnion_zero_le hNat (fun n => ?_) hAleph
    have hGL : ∀ x : S, mkL.{u, v} (GenLoop (Fin (n + 1)) S x) ≤ L := by
      intro x
      refine mkL_le_of_injective (f := fun p : GenLoop (Fin (n + 1)) S x => (p : _ → S))
        DFunLike.coe_injective ?_
      rw [mkL_arrow_zero]
      have hcube : Cardinal.lift.{max u v, 0} #(Fin (n + 1) → unitInterval)
          ≤ Cardinal.continuum.{max u v} := by
        simpa using Cardinal.lift_le.{max u v, 0}.mpr (mk_cube_le n)
      calc
        (mkL.{u, v} S) ^ (Cardinal.lift.{max u v, 0} #(Fin (n + 1) → unitInterval))
          ≤ L ^ (Cardinal.lift.{max u v, 0} #(Fin (n + 1) → unitInterval)) :=
            Cardinal.power_le_power_right hS
        _ ≤ L ^ Cardinal.continuum.{max u v} :=
            Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hAleph).ne' hcube
        _ = L := hLpow
    have hIdx :
        mkL.{u, v}
          { q : Σ (x : S),
              GenLoop (Fin (n + 1)) S x × GenLoop (Fin (n + 1)) S x //
            GenLoop.Homotopic
              (genLoopMap (subspaceIncl S) q.1 n q.2.1)
              (genLoopMap (subspaceIncl S) q.1 n q.2.2) } ≤ L :=
      mkL_subtype_le (mkL_sigma_le hS (fun x => mkL_prod_le (hGL x) (hGL x) hAleph) hAleph)
    refine mkL_iUnion_le hIdx (fun p => ?_) hAleph
    refine mkL_range_zero_le _ ?_
    exact (Cardinal.lift_le.{max u v, 0}.mpr (mk_prod_cube_le n)).trans (by simpa using hCont)
  exact mkL_union_le (mkL_union_le (mkL_union_le hS hPath hAleph) hLoop hAleph) hHom hAleph

private lemma mkL_topChain_le {C : Type u} {G : C → ℕ → Type u} [∀ c n, Group (G c n)]
    {X : TopCat.{v}} (hX : HasTopHomotopyGroups X C G) :
    ∀ α : Ordinal.{u}, α < topTheta.{u}.ord →
      mkL.{u, v} (topChain.{u, v} X α) ≤ Cardinal.lift.{v, u} (topLambda C G) := by
  set L : Cardinal.{max u v} := Cardinal.lift.{v, u} (topLambda C G)
  have hAleph : ℵ₀ ≤ L := Cardinal.aleph0_le_lift.mpr (aleph0_le_topLambda C G)
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
      intro _
      rw [topChain_zero]
      obtain ⟨eC, _⟩ := hX
      have h0 : mkL.{u, v} (topBase X) ≤ mkL.{u, v} (ZerothHomotopy X) :=
        Cardinal.lift_le.mpr Cardinal.mk_range_le
      have h1 : mkL.{u, v} (ZerothHomotopy X) = Cardinal.lift.{v, u} #C :=
        Cardinal.lift_mk_eq'.mpr ⟨eC⟩
      exact h0.trans (h1.le.trans (Cardinal.lift_le.mpr
        ((mk_C_le_baseCard C G).trans (baseCard_le_topLambda C G))))
  | add_one γ ih =>
      intro hlt
      rw [topChain_add_one]
      exact mkL_topStep_le hX (ih ((Order.lt_succ γ).trans hlt))
  | limit β hβ ih =>
      intro hlt
      rw [topChain_limit X β hβ]
      have hβcard : Cardinal.lift.{v, u} #(β.ToType) ≤ L := by
        rw [Cardinal.mk_toType]
        have hlt_theta : β.card < topTheta.{u} := Cardinal.lt_ord.mp hlt
        exact Cardinal.lift_le.mpr (hlt_theta.le.trans (topTheta_le_topLambda C G))
      exact mkL_iUnion_u_le hβcard
        (fun i => ih _ (Ordinal.typein_lt_self i) ((Ordinal.typein_lt_self i).trans hlt)) hAleph

private lemma mkL_topTotal_le {C : Type u} {G : C → ℕ → Type u} [∀ c n, Group (G c n)]
    {X : TopCat.{v}} (hX : HasTopHomotopyGroups X C G) :
    mkL.{u, v} (topTotal.{u, v} X) ≤ Cardinal.lift.{v, u} (topLambda C G) := by
  set L : Cardinal.{max u v} := Cardinal.lift.{v, u} (topLambda C G)
  have hAleph : ℵ₀ ≤ L := Cardinal.aleph0_le_lift.mpr (aleph0_le_topLambda C G)
  have hI : Cardinal.lift.{v, u} #((topTheta.{u}.ord).ToType) ≤ L := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
    exact Cardinal.lift_le.mpr (topTheta_le_topLambda C G)
  exact mkL_iUnion_u_le hI
    (fun i => mkL_topChain_le hX _ (Ordinal.typein_lt_self i)) hAleph

private lemma isTopWeakEquiv_topTotal_incl (X : TopCat.{v}) :
    IsTopWeakEquiv (subspaceIncl (topTotal.{u, v} X)) := by
  have hLim : Order.IsSuccLimit topTheta.{u}.ord :=
    Cardinal.isSuccLimit_ord aleph0_le_topTheta
  constructor
  · -- Bijectivity on `ZerothHomotopy`
    constructor
    · intro a b hab
      refine ZerothHomotopy.rec (fun x => ?_) a b hab
      intro b
      refine ZerothHomotopy.rec (fun y => ?_) b
      intro hxy
      have hJ : Joined x.1 y.1 := Quotient.exact hxy
      obtain ⟨ix, hx⟩ := Set.mem_iUnion.mp x.2
      obtain ⟨iy, hy⟩ := Set.mem_iUnion.mp y.2
      set α : Ordinal.{u} :=
        max (Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·) ix)
            (Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·) iy)
      have hα : α < topTheta.{u}.ord :=
        max_lt (Ordinal.typein_lt_self ix) (Ordinal.typein_lt_self iy)
      have hxα : x.1 ∈ topChain.{u, v} X α := topChain_mono X (le_max_left _ _) hx
      have hyα : y.1 ∈ topChain.{u, v} X α := topChain_mono X (le_max_right _ _) hy
      have hα1 : α + 1 < topTheta.{u}.ord := hLim.add_one_lt hα
      have hpath : ∀ t : unitInterval, hJ.somePath t ∈ topTotal.{u, v} X := by
        intro t
        apply topChain_subset_topTotal X hα1
        rw [topChain_add_one]
        refine Or.inl (Or.inl (Or.inr ?_))
        dsimp only [topPathClosure]
        refine Set.mem_iUnion.mpr ⟨⟨(⟨x.1, hxα⟩, ⟨y.1, hyα⟩), hJ⟩, ?_⟩
        exact ⟨t, rfl⟩
      let p : Path x y :=
        { toFun := fun t => ⟨hJ.somePath t, hpath t⟩
          continuous_toFun := hJ.somePath.continuous.subtype_mk hpath
          source' := Subtype.ext hJ.somePath.source
          target' := Subtype.ext hJ.somePath.target }
      exact ZerothHomotopy.sound p
    · intro c
      have h0 : (0 : Ordinal.{u}) < topTheta.{u}.ord := topTheta_isRegular.ord_pos
      let x : X := (ZerothHomotopy.mk_surjective c).choose
      have hx : x ∈ topTotal.{u, v} X :=
        topChain_subset_topTotal X h0 (by rw [topChain_zero]; exact ⟨c, rfl⟩)
      exact ⟨ZerothHomotopy.mk ⟨x, hx⟩, (ZerothHomotopy.mk_surjective c).choose_spec⟩
  · -- Bijectivity on `HomotopyGroup.Pi (n + 1)` at every basepoint
    intro a n
    constructor
    · -- Injectivity on `π_{n+1}`
      intro u v huv
      refine Quotient.inductionOn₂ u v (fun f g hfg => ?_) huv
      have hH :
          GenLoop.Homotopic
            (genLoopMap (subspaceIncl (topTotal.{u, v} X)) a n f)
            (genLoopMap (subspaceIncl (topTotal.{u, v} X)) a n g) :=
        Quotient.exact hfg
      obtain ⟨ia, ha⟩ := Set.mem_iUnion.mp a.2
      let ordOf : (Fin (n + 1) → unitInterval) → Ordinal.{u} := fun t =>
        max (Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·) ia)
          (max
            (Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·)
              (Set.mem_iUnion.mp (f t).2).choose)
            (Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·)
              (Set.mem_iUnion.mp (g t).2).choose))
      have hord_lt : ∀ t, ordOf t < topTheta.{u}.ord := fun t =>
        max_lt (Ordinal.typein_lt_self ia)
          (max_lt (Ordinal.typein_lt_self _) (Ordinal.typein_lt_self _))
      have hCubeLt :
          Cardinal.lift.{u, 0} #(Fin (n + 1) → unitInterval)
            < (Ordinal.lift.{0, u} topTheta.{u}.ord).cof := by
        simp only [← Ordinal.lift_cof, topTheta_isRegular.cof_ord, Cardinal.lift_uzero]
        have hc : Cardinal.lift.{u, 0} #(Fin (n + 1) → unitInterval)
            ≤ Cardinal.continuum.{u} := by
          simpa using Cardinal.lift_le.{u, 0}.mpr (mk_cube_le n)
        exact hc.trans_lt continuum_lt_topTheta
      set α : Ordinal.{u} := ⨆ t, ordOf t
      have hα : α < topTheta.{u}.ord :=
        Ordinal.lift_iSup_lt_of_lt_cof hCubeLt hord_lt
      have hle_α : ∀ t, ordOf t ≤ α := fun t =>
        Ordinal.le_iSup ordOf t
      have haα : a.1 ∈ topChain.{u, v} X α :=
        topChain_mono X ((le_max_left _ _).trans (hle_α (fun _ => 0))) ha
      have hfα : ∀ t, (f t).1 ∈ topChain.{u, v} X α := fun t =>
        topChain_mono X
          (((le_max_left _ _).trans (le_max_right _ _)).trans (hle_α t))
          (Set.mem_iUnion.mp (f t).2).choose_spec
      have hgα : ∀ t, (g t).1 ∈ topChain.{u, v} X α := fun t =>
        topChain_mono X
          (((le_max_right _ _).trans (le_max_right _ _)).trans (hle_α t))
          (Set.mem_iUnion.mp (g t).2).choose_spec
      let f₀ : GenLoop (Fin (n + 1)) (topChain.{u, v} X α) ⟨a.1, haα⟩ :=
        ⟨⟨fun t => ⟨(f t).1, hfα t⟩,
          (continuous_subtype_val.comp f.1.continuous).subtype_mk hfα⟩,
         fun y hy => by
           dsimp
           exact Subtype.ext (congrArg (fun z : topTotal.{u, v} X => z.1) (f.2 y hy))⟩
      let g₀ : GenLoop (Fin (n + 1)) (topChain.{u, v} X α) ⟨a.1, haα⟩ :=
        ⟨⟨fun t => ⟨(g t).1, hgα t⟩,
          (continuous_subtype_val.comp g.1.continuous).subtype_mk hgα⟩,
         fun y hy => by
           dsimp
           exact Subtype.ext (congrArg (fun z : topTotal.{u, v} X => z.1) (g.2 y hy))⟩
      have hH₀ :
          GenLoop.Homotopic
            (genLoopMap (subspaceIncl (topChain.{u, v} X α)) ⟨a.1, haα⟩ n f₀)
            (genLoopMap (subspaceIncl (topChain.{u, v} X α)) ⟨a.1, haα⟩ n g₀) := by
        exact hH
      have hα1 : α + 1 < topTheta.{u}.ord := hLim.add_one_lt hα
      let H := hH₀.some
      have hHmem : ∀ tx : unitInterval × (Fin (n + 1) → unitInterval),
          H tx ∈ topTotal.{u, v} X := by
        intro tx
        apply topChain_subset_topTotal X hα1
        rw [topChain_add_one]
        refine Or.inr ?_
        dsimp only [topHomotopyClosure]
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        refine Set.mem_iUnion.mpr ⟨⟨⟨⟨a.1, haα⟩, (f₀, g₀)⟩, hH₀⟩, ?_⟩
        exact ⟨tx, rfl⟩
      refine Quotient.sound ⟨{
        toFun := fun tx => ⟨H tx, hHmem tx⟩
        continuous_toFun := H.continuous.subtype_mk hHmem
        map_zero_left := fun y => Subtype.ext (H.apply_zero y)
        map_one_left := fun y => Subtype.ext (H.apply_one y)
        prop' := fun t y hy => Subtype.ext (H.prop t y hy) }⟩
    · -- Surjectivity on `π_{n+1}`
      intro γ
      obtain ⟨ia, ha⟩ := Set.mem_iUnion.mp a.2
      set α : Ordinal.{u} := Ordinal.typein (α := (topTheta.{u}.ord).ToType) (· < ·) ia
      have hα1 : α + 1 < topTheta.{u}.ord := hLim.add_one_lt (Ordinal.typein_lt_self ia)
      let p : GenLoop (Fin (n + 1)) X a.1 :=
        @Quotient.out _ (GenLoop.Homotopic.setoid (Fin (n + 1)) a.1) γ
      have hp_mem : ∀ t, p t ∈ topTotal.{u, v} X := by
        intro t
        apply topChain_subset_topTotal X hα1
        rw [topChain_add_one]
        refine Or.inl (Or.inr ?_)
        dsimp only [topLoopClosure]
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        refine Set.mem_iUnion.mpr ⟨⟨⟨a.1, ha⟩, γ⟩, ?_⟩
        exact ⟨t, rfl⟩
      let p' : GenLoop (Fin (n + 1)) (topTotal.{u, v} X) a :=
        ⟨⟨fun t => ⟨p t, hp_mem t⟩, p.1.continuous.subtype_mk hp_mem⟩,
         fun y hy => Subtype.ext (p.2 y hy)⟩
      refine ⟨Quotient.mk _ p', ?_⟩
      change Quotient.mk _ (genLoopMap (subspaceIncl (topTotal.{u, v} X)) a n p') = γ
      have hpeq : genLoopMap (subspaceIncl (topTotal.{u, v} X)) a n p' = p := by
        ext t
        rfl
      rw [hpeq]
      exact Quotient.out_eq γ

/-- A homeomorphism induces a weak homotopy equivalence in `TopCat.{v}`. -/
private lemma isTopWeakEquiv_of_homeomorph {A B : TopCat.{v}} (h : A ≃ₜ B) :
    IsTopWeakEquiv (TopCat.ofHom ⟨h, h.continuous⟩ : A ⟶ B) := by
  let f : A ⟶ B := TopCat.ofHom ⟨h, h.continuous⟩
  let g : B ⟶ A := TopCat.ofHom ⟨h.symm, h.symm.continuous⟩
  constructor
  · refine Function.bijective_iff_has_inverse.mpr ⟨mapZerothHomotopy g, ?_, ?_⟩
    · intro x
      refine ZerothHomotopy.rec (fun a => ?_) x
      change ZerothHomotopy.mk (h.symm (h a)) = ZerothHomotopy.mk a
      rw [h.symm_apply_apply]
    · intro y
      refine ZerothHomotopy.rec (fun b => ?_) y
      change ZerothHomotopy.mk (h (h.symm b)) = ZerothHomotopy.mk b
      rw [h.apply_symm_apply]
  · intro x n
    let invCM : C(B, A) := ⟨h.symm, h.symm.continuous⟩
    let invLoop : GenLoop (Fin (n + 1)) B (f.hom x) → GenLoop (Fin (n + 1)) A x :=
      fun p => ⟨invCM.comp p.1, fun y hy => by
        change h.symm (p y) = x
        rw [GenLoop.boundary p y hy]
        exact h.symm_apply_apply x⟩
    let invMap : HomotopyGroup.Pi (n + 1) B (f.hom x) → HomotopyGroup.Pi (n + 1) A x :=
      Quotient.lift (fun p => Quotient.mk _ (invLoop p))
        (fun _ _ hH => Quotient.sound
          (Nonempty.map (fun H => H.compContinuousMap invCM) hH))
    refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
    · intro u
      refine Quotient.inductionOn u (fun p => ?_)
      change Quotient.mk _ (invLoop (genLoopMap f x n p)) = Quotient.mk _ p
      congr 1
      ext t
      exact h.symm_apply_apply (p t)
    · intro u
      refine Quotient.inductionOn u (fun p => ?_)
      change Quotient.mk _ (genLoopMap f x n (invLoop p)) = Quotient.mk _ p
      congr 1
      ext t
      exact h.apply_symm_apply (p t)

/-- Non-dependent `Type u` encoding of a topological space with underlying set embedded in `U`. -/
private abbrev SmallTopRep (U : Type u) : Type u :=
  Set U × Set (Set U)

private lemma small_top_quotient (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)] :
    Small.{u} (Quotient (topWeakEquivSetoid.{u, v} C G)) := by
  let U : Type u := (topLambda C G).out
  have hU : #U = topLambda C G := Cardinal.mk_out _
  have hEmb : ∀ X : TopSpaceWithHG.{u, v} C G, Nonempty (topTotal.{u, v} X.1 ↪ U) := by
    intro X
    apply Cardinal.lift_mk_le'.mp
    rw [hU]
    exact mkL_topTotal_le X.2
  let emb : ∀ X : TopSpaceWithHG.{u, v} C G, topTotal.{u, v} X.1 ↪ U :=
    fun X => (hEmb X).some
  let rep : TopSpaceWithHG.{u, v} C G → SmallTopRep U := fun X =>
    (Set.range (emb X), { V : Set U | ∃ W : Set (topTotal.{u, v} X.1), IsOpen W ∧ V = emb X '' W })
  let F : Quotient (topWeakEquivSetoid.{u, v} C G) → SmallTopRep U :=
    fun q => rep (Quotient.out q)
  refine small_of_injective (f := F) ?_
  intro q₁ q₂ hF
  set X₁ : TopSpaceWithHG.{u, v} C G := Quotient.out q₁
  set X₂ : TopSpaceWithHG.{u, v} C G := Quotient.out q₂
  have hRange : Set.range (emb X₁) = Set.range (emb X₂) := congrArg Prod.fst hF
  have hOpens :
      { V : Set U | ∃ W : Set (topTotal.{u, v} X₁.1), IsOpen W ∧ V = emb X₁ '' W } =
      { V : Set U | ∃ W : Set (topTotal.{u, v} X₂.1), IsOpen W ∧ V = emb X₂ '' W } :=
    congrArg Prod.snd hF
  let e₁ : topTotal.{u, v} X₁.1 ≃ Set.range (emb X₁) :=
    Equiv.ofInjective (emb X₁) (emb X₁).injective
  let e₂ : topTotal.{u, v} X₂.1 ≃ Set.range (emb X₂) :=
    Equiv.ofInjective (emb X₂) (emb X₂).injective
  let eqv : topTotal.{u, v} X₁.1 ≃ topTotal.{u, v} X₂.1 :=
    (e₁.trans (Equiv.setCongr hRange)).trans e₂.symm
  have hcomm : ∀ a : topTotal.{u, v} X₁.1, emb X₂ (eqv a) = emb X₁ a := by
    intro a
    change (e₂ (e₂.symm ⟨emb X₁ a, hRange ▸ ⟨a, rfl⟩⟩)).1 = emb X₁ a
    rw [Equiv.apply_symm_apply]
  have hcomm_symm : ∀ b : topTotal.{u, v} X₂.1, emb X₁ (eqv.symm b) = emb X₂ b := by
    intro b
    simpa [Equiv.apply_symm_apply] using (hcomm (eqv.symm b)).symm
  let homeo : TopCat.of (topTotal.{u, v} X₁.1) ≃ₜ TopCat.of (topTotal.{u, v} X₂.1) :=
    { toEquiv := eqv
      continuous_toFun := by
        rw [continuous_def]
        intro W₂ hW₂
        have hmem : emb X₂ '' W₂ ∈
            { V : Set U | ∃ W : Set (topTotal.{u, v} X₁.1), IsOpen W ∧ V = emb X₁ '' W } := by
          rw [hOpens]
          exact ⟨W₂, hW₂, rfl⟩
        obtain ⟨W₁, hW₁, hW⟩ := hmem
        have hpre : (eqv : topTotal.{u, v} X₁.1 → topTotal.{u, v} X₂.1) ⁻¹' W₂ = W₁ := by
          ext a
          constructor
          · intro ha
            have : emb X₁ a ∈ emb X₁ '' W₁ := by
              rw [← hW, ← hcomm a]
              exact ⟨eqv a, ha, rfl⟩
            obtain ⟨a', ha', heq⟩ := this
            rwa [← (emb X₁).injective heq]
          · intro ha
            have : emb X₂ (eqv a) ∈ emb X₂ '' W₂ := by
              rw [hcomm a, hW]
              exact ⟨a, ha, rfl⟩
            obtain ⟨b', hb', heq⟩ := this
            change eqv a ∈ W₂
            rwa [← (emb X₂).injective heq]
        change IsOpen ((eqv : topTotal.{u, v} X₁.1 → topTotal.{u, v} X₂.1) ⁻¹' W₂)
        rw [hpre]
        exact hW₁
      continuous_invFun := by
        rw [continuous_def]
        intro W₁ hW₁
        have hmem : emb X₁ '' W₁ ∈
            { V : Set U | ∃ W : Set (topTotal.{u, v} X₂.1), IsOpen W ∧ V = emb X₂ '' W } := by
          rw [← hOpens]
          exact ⟨W₁, hW₁, rfl⟩
        obtain ⟨W₂, hW₂, hW⟩ := hmem
        have hpre : (eqv.symm : topTotal.{u, v} X₂.1 → topTotal.{u, v} X₁.1) ⁻¹' W₁ = W₂ := by
          ext b
          constructor
          · intro hb
            have : emb X₂ b ∈ emb X₂ '' W₂ := by
              rw [← hW, ← hcomm_symm b]
              exact ⟨eqv.symm b, hb, rfl⟩
            obtain ⟨b', hb', heq⟩ := this
            rwa [← (emb X₂).injective heq]
          · intro hb
            have : emb X₁ (eqv.symm b) ∈ emb X₁ '' W₁ := by
              rw [hcomm_symm b, hW]
              exact ⟨b, hb, rfl⟩
            obtain ⟨a', ha', heq⟩ := this
            change eqv.symm b ∈ W₁
            rwa [← (emb X₁).injective heq]
        change IsOpen ((eqv.symm : topTotal.{u, v} X₂.1 → topTotal.{u, v} X₁.1) ⁻¹' W₁)
        rw [hpre]
        exact hW₂ }
  have hRel : TopWeaklyEquiv X₁.1 X₂.1 := by
    have h1 : TopWeaklyEquiv X₁.1 (TopCat.of (topTotal.{u, v} X₁.1)) :=
      Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ ⟨subspaceIncl _, isTopWeakEquiv_topTotal_incl X₁.1⟩)
    have h2 : TopWeaklyEquiv (TopCat.of (topTotal.{u, v} X₁.1))
        (TopCat.of (topTotal.{u, v} X₂.1)) :=
      Relation.EqvGen.rel _ _
        ⟨TopCat.ofHom ⟨homeo, homeo.continuous⟩, isTopWeakEquiv_of_homeomorph homeo⟩
    have h3 : TopWeaklyEquiv (TopCat.of (topTotal.{u, v} X₂.1)) X₂.1 :=
      Relation.EqvGen.rel _ _ ⟨subspaceIncl _, isTopWeakEquiv_topTotal_incl X₂.1⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound hRel

/-! ### Part 2: Kan complexes -/

/-- A subcomplex of `X` has at most `K` simplices in every dimension. -/
private def IsBoundedSubcomplex {X : SSet.{v}} (K : Cardinal.{max u v})
    (S : X.Subcomplex) : Prop :=
  ∀ k : ℕ, mkL.{u, v} ((S : SSet.{v}) _⦋k⦌) ≤ K

private lemma isBounded_ofSimplex {X : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    {m : ℕ} (x : X _⦋m⦌) :
    IsBoundedSubcomplex K (SSet.Subcomplex.ofSimplex x) := by
  intro k
  have hFin : Finite (⦋k⦌ ⟶ ⦋m⦌) :=
    Finite.of_injective (fun f : ⦋k⦌ ⟶ ⦋m⦌ => (f.toOrderHom : Fin (k + 1) → Fin (m + 1)))
      (fun f g h => by
        ext i
        exact congrArg Fin.val (congrFun h i))
  have hSurj : Function.Surjective
      (fun f : ⦋k⦌ ⟶ ⦋m⦌ =>
        (⟨X.map f.op x, (SSet.Subcomplex.mem_ofSimplex_obj_iff x _).mpr ⟨f, rfl⟩⟩ :
          ((SSet.Subcomplex.ofSimplex x : SSet.{v}) _⦋k⦌))) := by
    rintro ⟨y, hy⟩
    obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff x y).mp hy
    exact ⟨f, rfl⟩
  have h1 :
      Cardinal.lift.{0, v} #((SSet.Subcomplex.ofSimplex x : SSet.{v}) _⦋k⦌)
        ≤ Cardinal.lift.{v, 0} #(⦋k⦌ ⟶ ⦋m⦌) :=
    Cardinal.lift_mk_le_lift_mk_of_surjective hSurj
  have h2 : mkL.{u, v} ((SSet.Subcomplex.ofSimplex x : SSet.{v}) _⦋k⦌)
      ≤ Cardinal.lift.{max u v, 0} #(⦋k⦌ ⟶ ⦋m⦌) := by
    have := Cardinal.lift_le.{u, v}.mpr h1
    simpa [mkL, Cardinal.lift_lift] using this
  exact h2.trans ((mk_lift_finite_zero.{max u v}).trans hK)

private lemma isBounded_range_of_finite {X Y : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    [∀ k : ℕ, Finite (Y _⦋k⦌)] (h : Y ⟶ X) :
    IsBoundedSubcomplex K (SSet.Subcomplex.range h) := by
  intro k
  have h1 : mkL.{u, v} ((SSet.Subcomplex.range h : SSet.{v}) _⦋k⦌) ≤ mkL.{u, v} (Y _⦋k⦌) :=
    Cardinal.lift_le.mpr Cardinal.mk_range_le
  have h2 : mkL.{u, v} (Y _⦋k⦌) ≤ ℵ₀ := by
    simp [mkL, (Cardinal.lt_aleph0_of_finite (Y _⦋k⦌)).le]
  exact h1.trans (h2.trans hK)

private lemma isBounded_sup {X : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    {S T : X.Subcomplex} (hS : IsBoundedSubcomplex K S) (hT : IsBoundedSubcomplex K T) :
    IsBoundedSubcomplex K (S ⊔ T) :=
  fun k => mkL_union_le (hS k) (hT k) hK

private lemma isBounded_iSup {X : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    {ι : Type v} (hι : mkL.{u, v} ι ≤ K) {S : ι → X.Subcomplex}
    (hS : ∀ i, IsBoundedSubcomplex K (S i)) :
    IsBoundedSubcomplex K (⨆ i, S i) := by
  intro k
  have hobj : ((⨆ i, S i : X.Subcomplex).obj (op ⦋k⦌)) = ⋃ i, (S i).obj (op ⦋k⦌) :=
    Subfunctor.iSup_obj S (op ⦋k⦌)
  change mkL.{u, v} ((⨆ i, S i : X.Subcomplex).obj (op ⦋k⦌)) ≤ K
  rw [hobj]
  exact mkL_iUnion_le hι (fun i => hS i k) hK

private lemma isBounded_iSup_zero {X : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    {ι : Type 0} (hι : Cardinal.lift.{max u v, 0} #ι ≤ K) {S : ι → X.Subcomplex}
    (hS : ∀ i, IsBoundedSubcomplex K (S i)) :
    IsBoundedSubcomplex K (⨆ i, S i) := by
  intro k
  have hobj : ((⨆ i, S i : X.Subcomplex).obj (op ⦋k⦌)) = ⋃ i, (S i).obj (op ⦋k⦌) :=
    Subfunctor.iSup_obj S (op ⦋k⦌)
  change mkL.{u, v} ((⨆ i, S i : X.Subcomplex).obj (op ⦋k⦌)) ≤ K
  rw [hobj]
  exact mkL_iUnion_zero_le hι (fun i => hS i k) hK

/-- Postcomposition preserves `horn.IsCompatible`. -/
private lemma horn_isCompatible_comp {X Y : SSet.{v}} {n : ℕ} {i : Fin (n + 2)}
    {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X}
    (hf : SSet.horn.IsCompatible f) (g : X ⟶ Y) :
    SSet.horn.IsCompatible (fun j hj => f j hj ≫ g) := by
  cases n with
  | zero => trivial
  | succ n =>
      intro j k hj hk hjk
      rw [← Category.assoc, hf j k hj hk hjk, Category.assoc]

/-- Cancellation along a monomorphism reflects `horn.IsCompatible`. -/
private lemma horn_isCompatible_of_comp_mono {X Y : SSet.{v}} {n : ℕ} {i : Fin (n + 2)}
    {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X} {g : X ⟶ Y} [Mono g]
    (hf : SSet.horn.IsCompatible (fun j hj => f j hj ≫ g)) :
    SSet.horn.IsCompatible f := by
  cases n with
  | zero => trivial
  | succ n =>
      intro j k hj hk hjk
      rw [← cancel_mono g, Category.assoc, Category.assoc]
      exact hf j k hj hk hjk

private lemma subcomplex_const_comp_ι {X Y : SSet.{v}} (R : X.Subcomplex)
    {x : X _⦋0⦌} (hx : x ∈ R.obj (op ⦋0⦌)) :
    SSet.const (X := Y) (⟨x, hx⟩ : (R : SSet.{v}) _⦋0⦌) ≫ R.ι = SSet.const (X := Y) x := by
  ext d s
  rfl

/-- Lifting a pointed simplex into a subcomplex that contains its image and basepoint. -/
private def liftPtSimplex {X : SSet.{v}} (R : X.Subcomplex) {n : ℕ} {x : X _⦋0⦌}
    (hx : x ∈ R.obj (op ⦋0⦌)) (f : X.PtSimplex (n + 1) x)
    (hf : SSet.Subcomplex.range f.map ≤ R) :
    (R : SSet.{v}).PtSimplex (n + 1) ⟨x, hx⟩ where
  map := SSet.Subcomplex.lift f.map hf
  comm := by
    rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc]
    let xR : (R : SSet.{v}) _⦋0⦌ := ⟨x, hx⟩
    have hR : (SSet.Subcomplex.ofSimplex xR).ι = SSet.const xR :=
      SSet.Subcomplex.ofSimplex_ι xR
    rw [hR, subcomplex_const_comp_ι, SSet.comp_const, f.comm, SSet.Subcomplex.ofSimplex_ι,
      SSet.comp_const]

private lemma liftPtSimplex_comp_ι {X : SSet.{v}} (R : X.Subcomplex) {n : ℕ} {x : X _⦋0⦌}
    (hx : x ∈ R.obj (op ⦋0⦌)) (f : X.PtSimplex (n + 1) x)
    (hf : SSet.Subcomplex.range f.map ≤ R) :
    (liftPtSimplex R hx f hf).comp
        (SSet.RelativeMorphism.ofSimplex₀ R.ι ⟨x, hx⟩ x rfl)
        (SSet.comp_const _ _) = f := by
  ext : 1
  exact SSet.Subcomplex.lift_ι f.map hf

/-- Every `π₀` identification in `X` is witnessed by a bounded subcomplex `T` such that any
subcomplex `R ≥ T` already identifies the two vertices in `π₀ R`. -/
private lemma exists_pi0_witness {X : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    {x₀ x₁ : X _⦋0⦌} (h : SSet.π₀.mk (X := X) x₀ = SSet.π₀.mk x₁) :
    ∃ T : X.Subcomplex, IsBoundedSubcomplex K T ∧
      x₀ ∈ T.obj (op ⦋0⦌) ∧ x₁ ∈ T.obj (op ⦋0⦌) ∧
      ∀ (R : X.Subcomplex), T ≤ R →
        ∀ (hx₀ : x₀ ∈ R.obj (op ⦋0⦌)) (hx₁ : x₁ ∈ R.obj (op ⦋0⦌)),
        SSet.π₀.mk (X := (R : SSet.{v})) ⟨x₀, hx₀⟩ =
          SSet.π₀.mk (X := (R : SSet.{v})) ⟨x₁, hx₁⟩ := by
  have heqv : Relation.EqvGen (SSet.π₀Rel (X := X)) x₀ x₁ :=
    (SSet.π₀.mk_eq_mk_iff x₀ x₁).mp h
  clear h
  induction heqv with
  | rel a b hab =>
      obtain ⟨e⟩ := hab
      refine ⟨SSet.Subcomplex.ofSimplex e.edge, isBounded_ofSimplex hK e.edge, ?_, ?_, ?_⟩
      · exact (SSet.Subcomplex.mem_ofSimplex_obj_iff e.edge a).mpr
          ⟨SimplexCategory.δ 1, e.src_eq⟩
      · exact (SSet.Subcomplex.mem_ofSimplex_obj_iff e.edge b).mpr
          ⟨SimplexCategory.δ 0, e.tgt_eq⟩
      · intro R hR ha hb
        let eR : (R : SSet.{v}).Edge ⟨a, ha⟩ ⟨b, hb⟩ :=
          SSet.Edge.mk ⟨e.edge, hR _ (SSet.Subcomplex.mem_ofSimplex_obj e.edge)⟩
            (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
        exact SSet.π₀.sound eR
  | refl a =>
      exact ⟨SSet.Subcomplex.ofSimplex a, isBounded_ofSimplex hK a,
        SSet.Subcomplex.mem_ofSimplex_obj a, SSet.Subcomplex.mem_ofSimplex_obj a,
        fun _ _ _ _ => rfl⟩
  | symm a b _ ih =>
      obtain ⟨T, hT, ha, hb, hR⟩ := ih
      exact ⟨T, hT, hb, ha, fun R hle hb' ha' => (hR R hle ha' hb').symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨T₁, hT₁, ha₁, hb₁, hR₁⟩ := ih₁
      obtain ⟨T₂, hT₂, hb₂, hc₂, hR₂⟩ := ih₂
      refine ⟨T₁ ⊔ T₂, isBounded_sup hK hT₁ hT₂, Or.inl ha₁, Or.inr hc₂, ?_⟩
      intro R hR ha' hc'
      have hb' : b ∈ R.obj (op ⦋0⦌) := hR _ (Or.inl hb₁)
      exact (hR₁ R (le_sup_left.trans hR) ha' hb').trans
        (hR₂ R (le_sup_right.trans hR) hb' hc')

/-- Every `KanPi` identification in `X` is witnessed by a bounded subcomplex `T` such that any
subcomplex `R ≥ T` already identifies the lifted pointed simplices in `KanPi n R`. -/
private lemma exists_kanPi_witness {X : SSet.{v}} {K : Cardinal.{max u v}} (hK : ℵ₀ ≤ K)
    {n : ℕ} {x : X _⦋0⦌} {f g : X.PtSimplex (n + 1) x}
    (h : f.homotopyClass = g.homotopyClass) :
    ∃ T : X.Subcomplex, IsBoundedSubcomplex K T ∧
      x ∈ T.obj (op ⦋0⦌) ∧
      SSet.Subcomplex.range f.map ≤ T ∧
      SSet.Subcomplex.range g.map ≤ T ∧
      ∀ (R : X.Subcomplex), T ≤ R →
        ∀ (hx : x ∈ R.obj (op ⦋0⦌)) (hf : SSet.Subcomplex.range f.map ≤ R)
          (hg : SSet.Subcomplex.range g.map ≤ R),
        (liftPtSimplex R hx f hf).homotopyClass =
          (liftPtSimplex R hx g hg).homotopyClass := by
  have heqv :
      Relation.EqvGen (fun u v : X.PtSimplex (n + 1) x =>
        Nonempty (SSet.RelativeMorphism.Homotopy u v)) f g :=
    Quot.eq.mp h
  clear h
  induction heqv with
  | rel u v huv =>
      obtain ⟨H⟩ := huv
      let T : X.Subcomplex := SSet.Subcomplex.ofSimplex x ⊔ SSet.Subcomplex.range H.h
      have hru : SSet.Subcomplex.range u.map ≤ T := by
        refine le_trans ?_ le_sup_right
        rw [← H.h₀]
        rintro d _ ⟨s, rfl⟩
        exact ⟨(SSet.ι₀ (X := Δ[n + 1])).app d s, rfl⟩
      have hrv : SSet.Subcomplex.range v.map ≤ T := by
        refine le_trans ?_ le_sup_right
        rw [← H.h₁]
        rintro d _ ⟨s, rfl⟩
        exact ⟨(SSet.ι₁ (X := Δ[n + 1])).app d s, rfl⟩
      refine ⟨T, isBounded_sup hK (isBounded_ofSimplex hK x) (isBounded_range_of_finite hK H.h),
        Or.inl (SSet.Subcomplex.mem_ofSimplex_obj x), hru, hrv, ?_⟩
      intro R hR hx hu hv
      have hHle : SSet.Subcomplex.range H.h ≤ R := le_sup_right.trans hR
      let HR : SSet.RelativeMorphism.Homotopy
          (liftPtSimplex R hx u hu) (liftPtSimplex R hx v hv) :=
        { h := SSet.Subcomplex.lift H.h hHle
          h₀ := by
            rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.lift_ι,
              H.h₀, liftPtSimplex, SSet.Subcomplex.lift_ι]
          h₁ := by
            rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.lift_ι,
              H.h₁, liftPtSimplex, SSet.Subcomplex.lift_ι]
          rel := by
            rw [← cancel_mono R.ι, Category.assoc, SSet.Subcomplex.lift_ι,
              Category.assoc, Category.assoc]
            let xR : (R : SSet.{v}) _⦋0⦌ := ⟨x, hx⟩
            have hR0 : (SSet.Subcomplex.ofSimplex xR).ι = SSet.const xR :=
              SSet.Subcomplex.ofSimplex_ι xR
            rw [hR0, subcomplex_const_comp_ι, SSet.comp_const, SSet.comp_const, H.rel,
              SSet.Subcomplex.ofSimplex_ι, SSet.comp_const, SSet.comp_const] }
      exact HR.eq
  | refl u =>
      refine ⟨SSet.Subcomplex.ofSimplex x ⊔ SSet.Subcomplex.range u.map,
        isBounded_sup hK (isBounded_ofSimplex hK x)
          (by rw [SSet.Subcomplex.range_eq_ofSimplex]; exact isBounded_ofSimplex hK _),
        Or.inl (SSet.Subcomplex.mem_ofSimplex_obj x), le_sup_right, le_sup_right,
        fun _ _ _ _ _ => rfl⟩
  | symm u v _ ih =>
      obtain ⟨T, hT, hx, hu, hv, hR⟩ := ih
      exact ⟨T, hT, hx, hv, hu, fun R hle hx' hv' hu' => (hR R hle hx' hu' hv').symm⟩
  | trans u v w _ _ ih₁ ih₂ =>
      obtain ⟨T₁, hT₁, hx₁, hu₁, hv₁, hR₁⟩ := ih₁
      obtain ⟨T₂, hT₂, _, hv₂, hw₂, hR₂⟩ := ih₂
      refine ⟨T₁ ⊔ T₂, isBounded_sup hK hT₁ hT₂, Or.inl hx₁,
        hu₁.trans le_sup_left, hw₂.trans le_sup_right, ?_⟩
      intro R hR hx' hu' hw'
      have hv' : SSet.Subcomplex.range v.map ≤ R := hv₁.trans (le_sup_left.trans hR)
      exact (hR₁ R (le_sup_left.trans hR) hx' hu' hv').trans
        (hR₂ R (le_sup_right.trans hR) hx' hv' hw')

/-- Kan horn filler closure for one step. -/
private noncomputable def kanHornClosure (X : SSet.{v}) [SSet.KanComplex X]
    (S : X.Subcomplex) : X.Subcomplex :=
  ⨆ n : ℕ, ⨆ i : Fin (n + 2),
    ⨆ p : { f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ (S : SSet.{v}) //
            SSet.horn.IsCompatible f },
      SSet.Subcomplex.ofSimplex
        (SSet.yonedaEquiv (horn_isCompatible_comp p.2 S.ι).liftOfKanComplex)

/-- `π₀`-injectivity witness closure for one step. -/
private noncomputable def kanPi0Closure (X : SSet.{v}) (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K)
    (S : X.Subcomplex) : X.Subcomplex :=
  ⨆ p : { q : (S : SSet.{v}) _⦋0⦌ × (S : SSet.{v}) _⦋0⦌ //
          SSet.π₀.mk (X := X) q.1.1 = SSet.π₀.mk q.2.1 },
    (exists_pi0_witness hK p.2).choose

/-- `KanPi`-surjectivity closure for one step. -/
private noncomputable def kanPiSurjClosure (X : SSet.{v}) (S : X.Subcomplex) : X.Subcomplex :=
  ⨆ n : ℕ, ⨆ p : Σ (x : (S : SSet.{v}) _⦋0⦌), KanPi n X x.1,
    SSet.Subcomplex.ofSimplex (SSet.yonedaEquiv (Quot.mk_surjective p.2).choose.map)

/-- `KanPi`-injectivity witness closure for one step. -/
private noncomputable def kanPiInjClosure (X : SSet.{v}) (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K)
    (S : X.Subcomplex) : X.Subcomplex :=
  ⨆ n : ℕ,
    ⨆ p :
      { q : Σ (x : (S : SSet.{v}) _⦋0⦌),
            (S : SSet.{v}).PtSimplex (n + 1) x × (S : SSet.{v}).PtSimplex (n + 1) x //
        (q.2.1.comp (SSet.RelativeMorphism.ofSimplex₀ S.ι q.1 q.1.1 rfl)
            (SSet.comp_const _ _)).homotopyClass =
        (q.2.2.comp (SSet.RelativeMorphism.ofSimplex₀ S.ι q.1 q.1.1 rfl)
            (SSet.comp_const _ _)).homotopyClass },
      (exists_kanPi_witness hK p.2).choose

/-- One closure step for Kan complexes. -/
private noncomputable def kanStep (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) (S : X.Subcomplex) : X.Subcomplex :=
  S ⊔ kanHornClosure X S ⊔ kanPi0Closure X K hK S ⊔
    kanPiSurjClosure X S ⊔ kanPiInjClosure X K hK S

private lemma le_kanStep (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) (S : X.Subcomplex) :
    S ≤ kanStep X K hK S :=
  le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))

/-- Base subcomplex hitting every connected component of `X`. -/
private noncomputable def kanBase (X : SSet.{v}) : X.Subcomplex :=
  ⨆ c : SSet.π₀ X, SSet.Subcomplex.ofSimplex (SSet.π₀.mk_surjective c).choose

/-- `ω`-step Löwenheim–Skolem chain of subcomplexes. -/
private noncomputable def kanChain (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) : ℕ → X.Subcomplex
  | 0 => kanBase X
  | m + 1 => kanStep X K hK (kanChain X K hK m)

private lemma kanChain_mono (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) :
    Monotone (kanChain X K hK) :=
  monotone_nat_of_le_succ (fun m => le_kanStep X K hK (kanChain X K hK m))

/-- Total Kan subcomplex `⨆ m, kanChain m`. -/
private noncomputable def kanTotal (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) : X.Subcomplex :=
  ⨆ m : ℕ, kanChain X K hK m

private lemma mem_kanTotal_iff {X : SSet.{v}} [SSet.KanComplex X]
    {K : Cardinal.{max u v}} {hK : ℵ₀ ≤ K} {d : SimplexCategoryᵒᵖ} {x : X.obj d} :
    x ∈ (kanTotal X K hK).obj d ↔ ∃ m : ℕ, x ∈ (kanChain X K hK m).obj d := by
  rw [kanTotal, Subfunctor.iSup_obj, Set.mem_iUnion]

private lemma isBounded_kanStep {C : Type u} {G : C → ℕ → Type u} [∀ c n, Group (G c n)]
    {X : SSet.{v}} (hX : HasKanHomotopyGroups X C G)
    {S : X.Subcomplex}
    (hS : IsBoundedSubcomplex (Cardinal.lift.{v, u} (baseCard C G)) S) :
    let _ : SSet.KanComplex X := hX.1
    IsBoundedSubcomplex (Cardinal.lift.{v, u} (baseCard C G))
      (kanStep X (Cardinal.lift.{v, u} (baseCard C G))
        (Cardinal.aleph0_le_lift.mpr (aleph0_le_baseCard C G)) S) := by
  let _ : SSet.KanComplex X := hX.1
  set K : Cardinal.{max u v} := Cardinal.lift.{v, u} (baseCard C G)
  have hK : ℵ₀ ≤ K := Cardinal.aleph0_le_lift.mpr (aleph0_le_baseCard C G)
  have hNat : Cardinal.lift.{max u v, 0} #ℕ ≤ K := by
    rw [Cardinal.mk_denumerable, Cardinal.lift_aleph0]
    exact hK
  obtain ⟨_, eC, hG⟩ := hX
  have hPi_le : ∀ (x : X _⦋0⦌) (n : ℕ), mkL.{u, v} (KanPi n X x) ≤ K := by
    intro x n
    obtain ⟨eg⟩ := hG x n
    have heq : mkL.{u, v} (KanPi n X x) =
        Cardinal.lift.{v, u} #(G (eC (SSet.π₀.mk x)) n) :=
      Cardinal.lift_mk_eq'.mpr ⟨eg⟩
    rw [heq]
    exact Cardinal.lift_le.mpr (mk_G_le_baseCard C G _ n)
  have hHorn : IsBoundedSubcomplex K (kanHornClosure X S) := by
    refine isBounded_iSup_zero hK hNat (fun n => ?_)
    refine isBounded_iSup_zero hK ((mk_lift_finite_zero.{max u v}).trans hK) (fun i => ?_)
    have hIdx :
        mkL.{u, v}
          { f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ (S : SSet.{v}) //
            SSet.horn.IsCompatible f } ≤ K := by
      refine mkL_subtype_le ?_
      let inj : (∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ (S : SSet.{v})) →
          ({ j : Fin (n + 2) // j ≠ i } → (S : SSet.{v}) _⦋n⦌) :=
        fun f j => SSet.yonedaEquiv (f j.1 j.2)
      have hinj : Function.Injective inj := by
        intro f₁ f₂ h
        funext j hj
        exact SSet.yonedaEquiv.injective (congrFun h ⟨j, hj⟩)
      refine mkL_le_of_injective hinj ?_
      rw [mkL_arrow_zero]
      have hcard :
          Cardinal.lift.{max u v, 0} #{ j : Fin (n + 2) // j ≠ i } =
            ((Fintype.card { j : Fin (n + 2) // j ≠ i } : ℕ) : Cardinal.{max u v}) := by
        rw [Cardinal.mk_fintype, Cardinal.lift_natCast]
      rw [hcard]
      exact (Cardinal.power_le_power_right (hS n)).trans (card_pow_nat_le hK _)
    exact isBounded_iSup hK hIdx (fun _ => isBounded_ofSimplex hK _)
  have hPi0 : IsBoundedSubcomplex K (kanPi0Closure X K hK S) := by
    have hIdx :
        mkL.{u, v}
          { q : (S : SSet.{v}) _⦋0⦌ × (S : SSet.{v}) _⦋0⦌ //
            SSet.π₀.mk (X := X) q.1.1 = SSet.π₀.mk q.2.1 } ≤ K :=
      mkL_subtype_le (mkL_prod_le (hS 0) (hS 0) hK)
    exact isBounded_iSup hK hIdx (fun p => (exists_pi0_witness hK p.2).choose_spec.1)
  have hSurj : IsBoundedSubcomplex K (kanPiSurjClosure X S) := by
    refine isBounded_iSup_zero hK hNat (fun n => ?_)
    have hIdx : mkL.{u, v} (Σ (x : (S : SSet.{v}) _⦋0⦌), KanPi n X x.1) ≤ K :=
      mkL_sigma_le (hS 0) (fun x => hPi_le x.1 n) hK
    exact isBounded_iSup hK hIdx (fun _ => isBounded_ofSimplex hK _)
  have hInj : IsBoundedSubcomplex K (kanPiInjClosure X K hK S) := by
    refine isBounded_iSup_zero hK hNat (fun n => ?_)
    have hPt : ∀ x : (S : SSet.{v}) _⦋0⦌,
        mkL.{u, v} ((S : SSet.{v}).PtSimplex (n + 1) x) ≤ K := by
      intro x
      refine mkL_le_of_injective
        (f := fun f : (S : SSet.{v}).PtSimplex (n + 1) x => SSet.yonedaEquiv f.map) ?_ (hS (n + 1))
      intro f₁ f₂ h
      ext : 1
      exact SSet.yonedaEquiv.injective h
    have hIdx :=
      mkL_subtype_le (p := fun q :
          Σ (x : (S : SSet.{v}) _⦋0⦌),
            (S : SSet.{v}).PtSimplex (n + 1) x × (S : SSet.{v}).PtSimplex (n + 1) x =>
        (q.2.1.comp (SSet.RelativeMorphism.ofSimplex₀ S.ι q.1 q.1.1 rfl)
            (SSet.comp_const _ _)).homotopyClass =
        (q.2.2.comp (SSet.RelativeMorphism.ofSimplex₀ S.ι q.1 q.1.1 rfl)
            (SSet.comp_const _ _)).homotopyClass)
        (mkL_sigma_le (hS 0) (fun x => mkL_prod_le (hPt x) (hPt x) hK) hK)
    exact isBounded_iSup hK hIdx (fun p => (exists_kanPi_witness hK p.2).choose_spec.1)
  exact isBounded_sup hK
    (isBounded_sup hK (isBounded_sup hK (isBounded_sup hK hS hHorn) hPi0) hSurj) hInj

private lemma isBounded_kanTotal {C : Type u} {G : C → ℕ → Type u} [∀ c n, Group (G c n)]
    {X : SSet.{v}} (hX : HasKanHomotopyGroups X C G) :
    let _ : SSet.KanComplex X := hX.1
    IsBoundedSubcomplex (Cardinal.lift.{v, u} (baseCard C G))
      (kanTotal X (Cardinal.lift.{v, u} (baseCard C G))
        (Cardinal.aleph0_le_lift.mpr (aleph0_le_baseCard C G))) := by
  let _ : SSet.KanComplex X := hX.1
  set K : Cardinal.{max u v} := Cardinal.lift.{v, u} (baseCard C G)
  have hK : ℵ₀ ≤ K := Cardinal.aleph0_le_lift.mpr (aleph0_le_baseCard C G)
  have hNat : Cardinal.lift.{max u v, 0} #ℕ ≤ K := by
    rw [Cardinal.mk_denumerable, Cardinal.lift_aleph0]
    exact hK
  have hChain : ∀ m : ℕ, IsBoundedSubcomplex K (kanChain X K hK m) := by
    intro m
    induction m with
    | zero =>
        obtain ⟨_, eC, _⟩ := hX
        have hπ₀ : mkL.{u, v} (SSet.π₀ X) ≤ K := by
          have heq : mkL.{u, v} (SSet.π₀ X) = Cardinal.lift.{v, u} #C :=
            Cardinal.lift_mk_eq'.mpr ⟨eC⟩
          rw [heq]
          exact Cardinal.lift_le.mpr (mk_C_le_baseCard C G)
        exact isBounded_iSup hK hπ₀ (fun _ => isBounded_ofSimplex hK _)
    | succ m ih =>
        exact isBounded_kanStep hX ih
  exact isBounded_iSup_zero hK hNat hChain

private lemma kanComplex_kanTotal (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) :
    SSet.KanComplex (kanTotal X K hK : SSet.{v}) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  have hmem : ∀ j : { j : Fin (n + 2) // j ≠ i },
      ∃ m : ℕ, (SSet.yonedaEquiv (f j.1 j.2)).1 ∈ (kanChain X K hK m).obj (op ⦋n⦌) :=
    fun j => mem_kanTotal_iff.mp (SSet.yonedaEquiv (f j.1 j.2)).2
  let M : ℕ := Finset.univ.sup (fun j : { j : Fin (n + 2) // j ≠ i } => (hmem j).choose)
  have hleM : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      SSet.Subcomplex.range (f j hj ≫ (kanTotal X K hK).ι) ≤ kanChain X K hK M := by
    intro j hj
    rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
    have hmj : (hmem ⟨j, hj⟩).choose ≤ M :=
      Finset.le_sup (f := fun k : { k : Fin (n + 2) // k ≠ i } => (hmem k).choose)
        (Finset.mem_univ (⟨j, hj⟩ : { k : Fin (n + 2) // k ≠ i }))
    exact kanChain_mono X K hK hmj _ (hmem ⟨j, hj⟩).choose_spec
  let fM : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ (kanChain X K hK M : SSet.{v}) :=
    fun j hj => SSet.Subcomplex.lift (f j hj ≫ (kanTotal X K hK).ι) (hleM j hj)
  have hfM_comp : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
      fM j hj ≫ (kanChain X K hK M).ι = f j hj ≫ (kanTotal X K hK).ι :=
    fun j hj => SSet.Subcomplex.lift_ι _ _
  have hfM_compat : SSet.horn.IsCompatible fM := by
    refine horn_isCompatible_of_comp_mono (g := (kanChain X K hK M).ι) ?_
    have heq :
        (fun j hj => fM j hj ≫ (kanChain X K hK M).ι) =
          (fun j hj => f j hj ≫ (kanTotal X K hK).ι) := by
      funext j hj
      exact hfM_comp j hj
    rw [heq]
    exact horn_isCompatible_comp hf (kanTotal X K hK).ι
  let φ : Δ[n + 1] ⟶ X := (horn_isCompatible_comp hfM_compat (kanChain X K hK M).ι).liftOfKanComplex
  have hφ_range : SSet.Subcomplex.range φ ≤ kanTotal X K hK := by
    rw [SSet.Subcomplex.range_eq_ofSimplex]
    refine le_trans ?_ (le_iSup (kanChain X K hK) (M + 1))
    refine le_trans ?_ (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
    refine le_trans ?_ (le_iSup _ n)
    refine le_trans ?_ (le_iSup _ i)
    exact le_iSup (fun p : { f : ∀ (j : Fin (n + 2)) (_ : j ≠ i),
        Δ[n] ⟶ (kanChain X K hK M : SSet.{v}) // SSet.horn.IsCompatible f } =>
      SSet.Subcomplex.ofSimplex
        (SSet.yonedaEquiv (horn_isCompatible_comp p.2 (kanChain X K hK M).ι).liftOfKanComplex))
      ⟨fM, hfM_compat⟩
  refine ⟨SSet.Subcomplex.lift φ hφ_range, ?_⟩
  intro j hj
  rw [← cancel_mono (kanTotal X K hK).ι, Category.assoc, SSet.Subcomplex.lift_ι,
    SSet.horn.IsCompatible.δ_liftOfKanComplex _ j hj, hfM_comp j hj]

private lemma isKanWeakEquiv_kanTotal_incl (X : SSet.{v}) [SSet.KanComplex X]
    (K : Cardinal.{max u v}) (hK : ℵ₀ ≤ K) :
    IsKanWeakEquiv (kanTotal X K hK).ι := by
  constructor
  · -- Bijectivity on `π₀`
    constructor
    · intro a b hab
      refine SSet.π₀.rec (fun x => ?_) a b hab
      intro b
      refine SSet.π₀.rec (fun y => ?_) b
      intro hxy
      have hxy' : SSet.π₀.mk (X := X) x.1 = SSet.π₀.mk y.1 := hxy
      obtain ⟨mx, hx⟩ := mem_kanTotal_iff.mp x.2
      obtain ⟨my, hy⟩ := mem_kanTotal_iff.mp y.2
      let M := max mx my
      have hxM : x.1 ∈ (kanChain X K hK M).obj (op ⦋0⦌) :=
        kanChain_mono X K hK (le_max_left _ _) _ hx
      have hyM : y.1 ∈ (kanChain X K hK M).obj (op ⦋0⦌) :=
        kanChain_mono X K hK (le_max_right _ _) _ hy
      have hTle : (exists_pi0_witness hK hxy').choose ≤ kanTotal X K hK := by
        refine le_trans ?_ (le_iSup (kanChain X K hK) (M + 1))
        refine le_trans ?_ (le_sup_right.trans (le_sup_left.trans le_sup_left))
        exact le_iSup (fun p : { q : (kanChain X K hK M : SSet.{v}) _⦋0⦌ ×
            (kanChain X K hK M : SSet.{v}) _⦋0⦌ //
            SSet.π₀.mk (X := X) q.1.1 = SSet.π₀.mk q.2.1 } =>
          (exists_pi0_witness hK p.2).choose) ⟨(⟨x.1, hxM⟩, ⟨y.1, hyM⟩), hxy'⟩
      exact (exists_pi0_witness hK hxy').choose_spec.2.2.2 (kanTotal X K hK) hTle x.2 y.2
    · intro c
      let x : X _⦋0⦌ := (SSet.π₀.mk_surjective c).choose
      have hx : x ∈ (kanTotal X K hK).obj (op ⦋0⦌) := by
        have hle : SSet.Subcomplex.ofSimplex x ≤ kanTotal X K hK :=
          (le_iSup (fun d : SSet.π₀ X =>
              SSet.Subcomplex.ofSimplex (SSet.π₀.mk_surjective d).choose) c).trans
            (le_iSup (kanChain X K hK) 0)
        exact hle _ (SSet.Subcomplex.mem_ofSimplex_obj x)
      exact ⟨SSet.π₀.mk ⟨x, hx⟩, (SSet.π₀.mk_surjective c).choose_spec⟩
  · -- Bijectivity on `KanPi n` at every vertex
    intro x n
    constructor
    · -- Injectivity on `KanPi n`
      intro u v huv
      obtain ⟨f, rfl⟩ := u.eq_homotopyClass
      obtain ⟨g, rfl⟩ := v.eq_homotopyClass
      have hfg :
          (f.comp (SSet.RelativeMorphism.ofSimplex₀ (kanTotal X K hK).ι x x.1 rfl)
              (SSet.comp_const _ _)).homotopyClass =
          (g.comp (SSet.RelativeMorphism.ofSimplex₀ (kanTotal X K hK).ι x x.1 rfl)
              (SSet.comp_const _ _)).homotopyClass := huv
      obtain ⟨m₀, hx₀⟩ := mem_kanTotal_iff.mp x.2
      obtain ⟨m₁, hf₁⟩ := mem_kanTotal_iff.mp (SSet.yonedaEquiv f.map).2
      obtain ⟨m₂, hg₂⟩ := mem_kanTotal_iff.mp (SSet.yonedaEquiv g.map).2
      let M := max m₀ (max m₁ m₂)
      have hxM : x.1 ∈ (kanChain X K hK M).obj (op ⦋0⦌) :=
        kanChain_mono X K hK (le_max_left _ _) _ hx₀
      let fX : X.PtSimplex (n + 1) x.1 :=
        f.comp (SSet.RelativeMorphism.ofSimplex₀ (kanTotal X K hK).ι x x.1 rfl)
          (SSet.comp_const _ _)
      let gX : X.PtSimplex (n + 1) x.1 :=
        g.comp (SSet.RelativeMorphism.ofSimplex₀ (kanTotal X K hK).ι x x.1 rfl)
          (SSet.comp_const _ _)
      have hfM_le : SSet.Subcomplex.range fX.map ≤ kanChain X K hK M := by
        rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
        exact kanChain_mono X K hK ((le_max_left _ _).trans (le_max_right _ _)) _ hf₁
      have hgM_le : SSet.Subcomplex.range gX.map ≤ kanChain X K hK M := by
        rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.Subcomplex.ofSimplex_le_iff]
        exact kanChain_mono X K hK ((le_max_right _ _).trans (le_max_right _ _)) _ hg₂
      let fM : (kanChain X K hK M : SSet.{v}).PtSimplex (n + 1) ⟨x.1, hxM⟩ :=
        liftPtSimplex (kanChain X K hK M) hxM fX hfM_le
      let gM : (kanChain X K hK M : SSet.{v}).PtSimplex (n + 1) ⟨x.1, hxM⟩ :=
        liftPtSimplex (kanChain X K hK M) hxM gX hgM_le
      have hM_eq :
          (fM.comp (SSet.RelativeMorphism.ofSimplex₀ (kanChain X K hK M).ι ⟨x.1, hxM⟩ x.1 rfl)
              (SSet.comp_const _ _)).homotopyClass =
          (gM.comp (SSet.RelativeMorphism.ofSimplex₀ (kanChain X K hK M).ι ⟨x.1, hxM⟩ x.1 rfl)
              (SSet.comp_const _ _)).homotopyClass := by
        rw [liftPtSimplex_comp_ι, liftPtSimplex_comp_ι]
        exact hfg
      have hTle : (exists_kanPi_witness hK hM_eq).choose ≤ kanTotal X K hK := by
        refine le_trans ?_ (le_iSup (kanChain X K hK) (M + 1))
        refine le_trans ?_ le_sup_right
        refine le_trans ?_ (le_iSup _ n)
        exact le_iSup (fun p :
          { q : Σ (y : (kanChain X K hK M : SSet.{v}) _⦋0⦌),
                (kanChain X K hK M : SSet.{v}).PtSimplex (n + 1) y ×
                (kanChain X K hK M : SSet.{v}).PtSimplex (n + 1) y //
            (q.2.1.comp (SSet.RelativeMorphism.ofSimplex₀ (kanChain X K hK M).ι q.1 q.1.1 rfl)
                (SSet.comp_const _ _)).homotopyClass =
            (q.2.2.comp (SSet.RelativeMorphism.ofSimplex₀ (kanChain X K hK M).ι q.1 q.1.1 rfl)
                (SSet.comp_const _ _)).homotopyClass } =>
          (exists_kanPi_witness hK p.2).choose) ⟨⟨⟨x.1, hxM⟩, (fM, gM)⟩, hM_eq⟩
      have hfS_le : SSet.Subcomplex.range fX.map ≤ kanTotal X K hK :=
        hfM_le.trans (le_iSup (kanChain X K hK) M)
      have hgS_le : SSet.Subcomplex.range gX.map ≤ kanTotal X K hK :=
        hgM_le.trans (le_iSup (kanChain X K hK) M)
      have hlift := (exists_kanPi_witness hK hM_eq).choose_spec.2.2.2.2
        (kanTotal X K hK) hTle x.2
        (by rw [liftPtSimplex_comp_ι]; exact hfS_le)
        (by rw [liftPtSimplex_comp_ι]; exact hgS_le)
      have hf_eq : liftPtSimplex (kanTotal X K hK) x.2
          (fM.comp (SSet.RelativeMorphism.ofSimplex₀ (kanChain X K hK M).ι ⟨x.1, hxM⟩ x.1 rfl)
            (SSet.comp_const _ _))
          (by rw [liftPtSimplex_comp_ι]; exact hfS_le) = f := by
        ext : 1
        rw [← cancel_mono (kanTotal X K hK).ι, liftPtSimplex, SSet.Subcomplex.lift_ι]
        exact congrArg SSet.RelativeMorphism.map (liftPtSimplex_comp_ι _ _ _ _)
      have hg_eq : liftPtSimplex (kanTotal X K hK) x.2
          (gM.comp (SSet.RelativeMorphism.ofSimplex₀ (kanChain X K hK M).ι ⟨x.1, hxM⟩ x.1 rfl)
            (SSet.comp_const _ _))
          (by rw [liftPtSimplex_comp_ι]; exact hgS_le) = g := by
        ext : 1
        rw [← cancel_mono (kanTotal X K hK).ι, liftPtSimplex, SSet.Subcomplex.lift_ι]
        exact congrArg SSet.RelativeMorphism.map (liftPtSimplex_comp_ι _ _ _ _)
      rw [hf_eq, hg_eq] at hlift
      exact hlift
    · -- Surjectivity on `KanPi n`
      intro γ
      obtain ⟨m, hxm⟩ := mem_kanTotal_iff.mp x.2
      let f : X.PtSimplex (n + 1) x.1 := (Quot.mk_surjective γ).choose
      have hf_range : SSet.Subcomplex.range f.map ≤ kanTotal X K hK := by
        rw [SSet.Subcomplex.range_eq_ofSimplex]
        refine le_trans ?_ (le_iSup (kanChain X K hK) (m + 1))
        refine le_trans ?_ (le_sup_right.trans le_sup_left)
        refine le_trans ?_ (le_iSup _ n)
        exact le_iSup (fun p : Σ (y : (kanChain X K hK m : SSet.{v}) _⦋0⦌), KanPi n X y.1 =>
          SSet.Subcomplex.ofSimplex (SSet.yonedaEquiv (Quot.mk_surjective p.2).choose.map))
          ⟨⟨x.1, hxm⟩, γ⟩
      let fS : (kanTotal X K hK : SSet.{v}).PtSimplex (n + 1) x :=
        liftPtSimplex (kanTotal X K hK) x.2 f hf_range
      refine ⟨fS.homotopyClass, ?_⟩
      change (fS.comp (SSet.RelativeMorphism.ofSimplex₀ (kanTotal X K hK).ι x x.1 rfl)
        (SSet.comp_const _ _)).homotopyClass = γ
      have hcomp :
          fS.comp (SSet.RelativeMorphism.ofSimplex₀ (kanTotal X K hK).ι x x.1 rfl)
            (SSet.comp_const _ _) = f := by
        ext : 1
        exact SSet.Subcomplex.lift_ι f.map hf_range
      rw [hcomp]
      exact (Quot.mk_surjective γ).choose_spec

/-- An isomorphism in `SSet.{v}` induces a weak homotopy equivalence. -/
private lemma isKanWeakEquiv_of_iso {A B : SSet.{v}} (e : A ≅ B) :
    IsKanWeakEquiv e.hom := by
  constructor
  · refine Function.bijective_iff_has_inverse.mpr ⟨SSet.mapπ₀ e.inv, ?_, ?_⟩
    · intro x
      rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply]
    · intro y
      rw [← SSet.mapπ₀_comp_apply, e.inv_hom_id, SSet.mapπ₀_id_apply]
  · intro x n
    have hinv_x : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x := by
      have h := congrFun (congrArg (fun φ : A ⟶ A => (φ.app (op ⦋0⦌) : A _⦋0⦌ → A _⦋0⦌))
        e.hom_inv_id) x
      exact h
    let invRel :
        SSet.RelativeMorphism (SSet.Subcomplex.ofSimplex (e.hom.app (op ⦋0⦌) x))
          (SSet.Subcomplex.ofSimplex x)
          (SSet.const ⟨x, SSet.Subcomplex.mem_ofSimplex_obj x⟩) :=
      SSet.RelativeMorphism.ofSimplex₀ e.inv (e.hom.app (op ⦋0⦌) x) x hinv_x
    let invMap : KanPi n B (e.hom.app (op ⦋0⦌) x) → KanPi n A x :=
      fun h => h.postcomp invRel (SSet.comp_const _ _)
    refine Function.bijective_iff_has_inverse.mpr ⟨invMap, ?_, ?_⟩
    · intro u
      obtain ⟨f, rfl⟩ := u.eq_homotopyClass
      change ((f.comp (SSet.RelativeMorphism.ofSimplex₀ e.hom x _ rfl)
        (SSet.comp_const _ _)).comp invRel (SSet.comp_const _ _)).homotopyClass = f.homotopyClass
      congr 1
      ext : 1
      change (f.map ≫ e.hom) ≫ e.inv = f.map
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    · intro u
      obtain ⟨g, rfl⟩ := u.eq_homotopyClass
      change ((g.comp invRel (SSet.comp_const _ _)).comp
        (SSet.RelativeMorphism.ofSimplex₀ e.hom x _ rfl)
        (SSet.comp_const _ _)).homotopyClass = g.homotopyClass
      congr 1
      ext : 1
      change (g.map ≫ e.inv) ≫ e.hom = g.map
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Non-dependent `Type u` encoding of a simplicial set whose simplex sets embed in `U`. -/
private abbrev SmallSSetRep (U : Type u) : Type u :=
  (ℕ → Set U) × (∀ (m n : ℕ), (⦋m⦌ ⟶ ⦋n⦌) → U → U)

private lemma small_kan_quotient (C : Type u) (G : C → ℕ → Type u) [∀ c n, Group (G c n)] :
    Small.{u} (Quotient (kanWeakEquivSetoid.{u, v} C G)) := by
  classical
  let U : Type u := (baseCard C G).out
  have hU : #U = baseCard C G := Cardinal.mk_out _
  set K : Cardinal.{max u v} := Cardinal.lift.{v, u} (baseCard C G)
  have hK : ℵ₀ ≤ K := Cardinal.aleph0_le_lift.mpr (aleph0_le_baseCard C G)
  let tot : ∀ X : KanComplexWithHG.{u, v} C G, X.1.Subcomplex := fun X =>
    letI : SSet.KanComplex X.1 := X.2.1
    kanTotal X.1 K hK
  have hEmb : ∀ (X : KanComplexWithHG.{u, v} C G) (k : ℕ),
      Nonempty (((tot X : SSet.{v}) _⦋k⦌) ↪ U) := by
    intro X k
    apply Cardinal.lift_mk_le'.mp
    rw [hU]
    exact isBounded_kanTotal X.2 k
  let emb : ∀ (X : KanComplexWithHG.{u, v} C G) (k : ℕ), ((tot X : SSet.{v}) _⦋k⦌) ↪ U :=
    fun X k => (hEmb X k).some
  let rep : KanComplexWithHG.{u, v} C G → SmallSSetRep U := fun X =>
    (fun k => Set.range (emb X k),
     fun m n f u =>
       if hu : u ∈ Set.range (emb X n) then
         emb X m ((tot X : SSet.{v}).map f.op
           ((Equiv.ofInjective (emb X n) (emb X n).injective).symm ⟨u, hu⟩))
       else u)
  let F : Quotient (kanWeakEquivSetoid.{u, v} C G) → SmallSSetRep U :=
    fun q => rep (Quotient.out q)
  refine small_of_injective (f := F) ?_
  intro q₁ q₂ hF
  set X₁ : KanComplexWithHG.{u, v} C G := Quotient.out q₁
  set X₂ : KanComplexWithHG.{u, v} C G := Quotient.out q₂
  have hB : (fun k => Set.range (emb X₁ k)) = (fun k => Set.range (emb X₂ k)) :=
    congrArg Prod.fst hF
  have hδ := congrArg Prod.snd hF
  let eqvK : ∀ k : ℕ, ((tot X₁ : SSet.{v}) _⦋k⦌) ≃ ((tot X₂ : SSet.{v}) _⦋k⦌) := fun k =>
    ((Equiv.ofInjective (emb X₁ k) (emb X₁ k).injective).trans
      (Equiv.setCongr (congrFun hB k))).trans
      (Equiv.ofInjective (emb X₂ k) (emb X₂ k).injective).symm
  have hcomm : ∀ (k : ℕ) (a : (tot X₁ : SSet.{v}) _⦋k⦌),
      emb X₂ k (eqvK k a) = emb X₁ k a := by
    intro k a
    let e₂ := Equiv.ofInjective (emb X₂ k) (emb X₂ k).injective
    change (e₂ (e₂.symm ⟨emb X₁ k a, congrFun hB k ▸ ⟨a, rfl⟩⟩)).1 = emb X₁ k a
    rw [Equiv.apply_symm_apply]
  have hnat : ∀ (d₁ d₂ : SimplexCategoryᵒᵖ) (f : d₁ ⟶ d₂)
      (a : (tot X₁ : SSet.{v}).obj d₁),
      eqvK d₂.unop.len ((tot X₁ : SSet.{v}).map f a) =
        (tot X₂ : SSet.{v}).map f (eqvK d₁.unop.len a) := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f a
    apply (emb X₂ m).injective
    rw [hcomm m]
    have hmem₁ : emb X₁ n a ∈ Set.range (emb X₁ n) := ⟨a, rfl⟩
    have hmem₂ : emb X₁ n a ∈ Set.range (emb X₂ n) := congrFun hB n ▸ hmem₁
    have hfun := congrFun (congrFun (congrFun (congrFun hδ m) n) f.unop) (emb X₁ n a)
    change (if hu : emb X₁ n a ∈ Set.range (emb X₁ n) then
        emb X₁ m ((tot X₁ : SSet.{v}).map f.unop.op
          ((Equiv.ofInjective (emb X₁ n) (emb X₁ n).injective).symm ⟨emb X₁ n a, hu⟩))
      else emb X₁ n a) =
      (if hu : emb X₁ n a ∈ Set.range (emb X₂ n) then
        emb X₂ m ((tot X₂ : SSet.{v}).map f.unop.op
          ((Equiv.ofInjective (emb X₂ n) (emb X₂ n).injective).symm ⟨emb X₁ n a, hu⟩))
      else emb X₁ n a) at hfun
    rw [dif_pos hmem₁, dif_pos hmem₂] at hfun
    have hleft :
        (Equiv.ofInjective (emb X₁ n) (emb X₁ n).injective).symm ⟨emb X₁ n a, hmem₁⟩ = a := by
      apply (emb X₁ n).injective
      exact congrArg Subtype.val
        ((Equiv.ofInjective (emb X₁ n) (emb X₁ n).injective).apply_symm_apply ⟨emb X₁ n a, hmem₁⟩)
    have hright :
        (Equiv.ofInjective (emb X₂ n) (emb X₂ n).injective).symm ⟨emb X₁ n a, hmem₂⟩ =
          eqvK n a := by
      apply (emb X₂ n).injective
      rw [hcomm n]
      exact congrArg Subtype.val
        ((Equiv.ofInjective (emb X₂ n) (emb X₂ n).injective).apply_symm_apply ⟨emb X₁ n a, hmem₂⟩)
    rw [hleft, hright] at hfun
    exact hfun
  let iso : (tot X₁ : SSet.{v}) ≅ (tot X₂ : SSet.{v}) :=
    NatIso.ofComponents
      (fun d => (eqvK d.unop.len).toIso)
      (fun {d₁ d₂} f => by
        ext a
        exact hnat d₁ d₂ f a)
  have hKan₁ : SSet.KanComplex (tot X₁ : SSet.{v}) := by
    let _ : SSet.KanComplex X₁.1 := X₁.2.1
    exact kanComplex_kanTotal X₁.1 K hK
  have hKan₂ : SSet.KanComplex (tot X₂ : SSet.{v}) := by
    let _ : SSet.KanComplex X₂.1 := X₂.2.1
    exact kanComplex_kanTotal X₂.1 K hK
  have hWE₁ : IsKanWeakEquiv (tot X₁).ι := by
    let _ : SSet.KanComplex X₁.1 := X₁.2.1
    exact isKanWeakEquiv_kanTotal_incl X₁.1 K hK
  have hWE₂ : IsKanWeakEquiv (tot X₂).ι := by
    let _ : SSet.KanComplex X₂.1 := X₂.2.1
    exact isKanWeakEquiv_kanTotal_incl X₂.1 K hK
  have hRel : KanWeaklyEquiv X₁.1 X₂.1 := by
    have h1 : KanWeaklyEquiv X₁.1 (tot X₁ : SSet.{v}) :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨hKan₁, X₁.2.1, (tot X₁).ι, hWE₁⟩)
    have h2 : KanWeaklyEquiv (tot X₁ : SSet.{v}) (tot X₂ : SSet.{v}) :=
      Relation.EqvGen.rel _ _ ⟨hKan₁, hKan₂, iso.hom, isKanWeakEquiv_of_iso iso⟩
    have h3 : KanWeaklyEquiv (tot X₂ : SSet.{v}) X₂.1 :=
      Relation.EqvGen.rel _ _ ⟨hKan₂, X₂.2.1, (tot X₂).ι, hWE₂⟩
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound hRel

end OMA.Proof_mo_423300

theorem OMA.solution : type_of% @OMA.S_mo_423300.main := by
  intro C G _
  exact ⟨OMA.Proof_mo_423300.small_top_quotient C G,
    OMA.Proof_mo_423300.small_kan_quotient C G⟩
