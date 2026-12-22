import OMAStatements.S_mo_301374
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.TopCat.ToSSet

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace Slot5.MO301374

abbrev L (X : TopCat) : SSet :=
  TopCat.toSSet.obj (SSet.toTop.obj (TopCat.toSSet.obj X))

abbrev Lmap {X Y : TopCat} (f : X ⟶ Y) : L X ⟶ L Y :=
  TopCat.toSSet.map (SSet.toTop.map (TopCat.toSSet.map f))

abbrev eps (X : TopCat) : SSet.toTop.obj (TopCat.toSSet.obj X) ⟶ X :=
  sSetTopAdj.counit.app X

abbrev collapse (X : TopCat) : L X ⟶ L X :=
  TopCat.toSSet.map (eps X) ≫ sSetTopAdj.unit.app (TopCat.toSSet.obj X)

/-- Apply the counit pointwise to a singular simplex of the realization. -/
def observe (X : TopCat) (n : SimplexCategoryᵒᵖ)
    (s : (L X).obj n) (t : stdSimplex ℝ (Fin (n.unop.len + 1))) : X :=
  eps X ((TopCat.toSSetObjEquiv _ n s) t)

theorem observe_map {X Y : TopCat} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (s : (L X).obj n) (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    observe Y n ((Lmap f).app n s) t = f (observe X n s t) := by
  exact ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality f) _

/-- If the observed lower homotopy leaves the image of the given map at a source
simplex, no compatible upper homotopy exists. -/
theorem no_lift_of_escape {X Y : TopCat} (f : X ⟶ Y)
    (H : SSet.Homotopy (collapse Y) (𝟙 (L Y)))
    (n : SimplexCategoryᵒᵖ) (z : (L X ⊗ (Δ[1] : SSet)).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1)))
    (escape : observe Y n (H.h.app n ((Lmap f ▷ Δ[1]).app n z)) t ∉ Set.range f) :
    ¬ ∃ H' : SSet.Homotopy (collapse X) (𝟙 (L X)),
      H'.h ≫ Lmap f = (Lmap f ▷ Δ[1]) ≫ H.h := by
  rintro ⟨H', h⟩
  apply escape
  refine ⟨observe X n (H'.h.app n z) t, ?_⟩
  rw [← observe_map f]
  congr 1
  exact congrFun (congrArg (fun F => (F.app n : _ → _)) h) z

end Slot5.MO301374

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace Slot5.MO301374.FromContraction

universe u

abbrev Realization (B : TopCat.{u}) := SSet.toTop.obj (TopCat.toSSet.obj B)

abbrev TwiceSingular (B : TopCat.{u}) := TopCat.toSSet.obj (Realization B)

abbrev collapse (B : TopCat.{u}) : TwiceSingular B ⟶ TwiceSingular B :=
  TopCat.toSSet.map (sSetTopAdj.counit.app B) ≫ sSetTopAdj.unit.app (TopCat.toSSet.obj B)

abbrev counit (B : TopCat.{u}) : SSet.toTop.obj (TwiceSingular B) ⟶ Realization B :=
  sSetTopAdj.counit.app (Realization B)

abbrev collapseAdjoint (B : TopCat.{u}) :
    SSet.toTop.obj (TwiceSingular B) ⟶ Realization B :=
  SSet.toTop.map (collapse B) ≫ counit B

/-- Contract each adjoint endpoint to the same point and reverse the second contraction. -/
def endpointHomotopy (B : TopCat.{u}) (c : Realization B)
    (H : ContinuousMap.Homotopy (ContinuousMap.id (Realization B))
      (ContinuousMap.const (Realization B) c)) :
    TopCat.Homotopy (collapseAdjoint B) (counit B) :=
  let first := (H.compContinuousMap (collapseAdjoint B).hom).cast
    (ContinuousMap.id_comp _) (ContinuousMap.const_comp _ _)
  let second := (H.compContinuousMap (counit B).hom).cast
    (ContinuousMap.id_comp _) (ContinuousMap.const_comp _ _)
  first.trans second.symm

theorem endpointHomotopy_midpoint (B : TopCat.{u}) (c : Realization B)
    (H : ContinuousMap.Homotopy (ContinuousMap.id (Realization B))
      (ContinuousMap.const (Realization B) c)) (x : SSet.toTop.obj (TwiceSingular B)) :
    endpointHomotopy B c H
      ((⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ : unitInterval), x) = c := by
  unfold endpointHomotopy
  dsimp only
  rw [ContinuousMap.Homotopy.trans_apply, dif_pos (by norm_num)]
  have ht : (⟨2 * (1 / 2 : ℝ), by constructor <;> norm_num⟩ : unitInterval) = 1 := by
    apply Subtype.ext
    norm_num
  change H ((⟨2 * (1 / 2 : ℝ), _⟩ : unitInterval), (collapseAdjoint B).hom x) = c
  rw [ht]
  exact H.map_one_left _

/-- The resulting simplicial homotopy uses the actual singular interval and the adjunction unit. -/
def fromContraction (B : TopCat.{u}) (c : Realization B)
    (H : ContinuousMap.Homotopy (ContinuousMap.id (Realization B))
      (ContinuousMap.const (Realization B) c)) :
    SSet.Homotopy (collapse B) (𝟙 (TwiceSingular B)) where
  h := sSetTopAdj.unit.app (TwiceSingular B) ▷ (Δ[1] : SSet) ≫
    (TopCat.Homotopy.toSSet (endpointHomotopy B c H)).h
  h₀ := by
    change SSet.ι₀ ≫ _ = collapse B
    rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]
    exact (sSetTopAdj.homEquiv (TwiceSingular B) (Realization B)).apply_symm_apply (collapse B)
  h₁ := by
    change SSet.ι₁ ≫ _ = 𝟙 (TwiceSingular B)
    rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]
    exact sSetTopAdj.right_triangle_components (Realization B)
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- The barycenter of the actual topological 1-simplex. -/
def edgeMidpoint : stdSimplex ℝ (Fin 2) :=
  ⟨fun _ ↦ 1 / 2, by
    constructor
    · intro i
      norm_num
    · norm_num [Fin.sum_univ_two]⟩

/-- The product of the degenerate edge at `s` and the identity edge of the time simplex. -/
def midpointEdge (B : TopCat.{u}) (s : (TwiceSingular B).obj (op ⦋0⦌)) :
    (TwiceSingular B ⊗ (Δ[1] : SSet.{u})).obj (op ⦋1⦌) :=
  ((TwiceSingular B).σ 0 s, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))

private theorem timeEdge_eval (t : stdSimplex ℝ (Fin 2)) :
    TopCat.toSSetObjEquiv TopCat.I.{u} (op ⦋1⦌)
      (SSet.stdSimplex.toSSetObjI.app (op ⦋1⦌)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) t =
      TopCat.stdSimplexHomeomorphI.{u} t := by
  let ψ : SimplexCategory.toTop.{u}.obj ⦋1⦌ ⟶ SSet.toTop.obj (Δ[1] : SSet.{u}) :=
    ((sSetTopAdj.unit.app (Δ[1] : SSet.{u})).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).down
  have hψ : ψ = SSet.toTopSimplex.inv.app ⦋1⦌ := by
    dsimp only [ψ]
    rw [sSetTopAdj_unit_app_app_down]
    simp only [Equiv.symm_apply_apply]
    exact (congrArg (fun f ↦ SSet.toTopSimplex.inv.app ⦋1⦌ ≫ f)
      (SSet.toTop.{u}.map_id (Δ[1] : SSet.{u}))).trans (Category.comp_id _)
  change SSet.stdSimplex.toTopObjIsoI.hom (ψ.hom (ULift.up t)) = _
  rw [hψ]
  exact congrArg TopCat.stdSimplexHomeomorphI
    ((⦋1⦌.toTopHomeo).apply_symm_apply t)

/-- Evaluating the actual singular homotopy at the barycenter of the time edge gives `c`. -/
theorem fromContraction_midpoint (B : TopCat.{u}) (c : Realization B)
    (H : ContinuousMap.Homotopy (ContinuousMap.id (Realization B))
      (ContinuousMap.const (Realization B) c)) (s : (TwiceSingular B).obj (op ⦋0⦌)) :
    TopCat.toSSetObjEquiv (Realization B) (op ⦋1⦌)
      ((fromContraction B c H).h.app (op ⦋1⦌) (midpointEdge B s)) edgeMidpoint = c := by
  let X := SSet.toTop.obj (TwiceSingular B)
  let n := op ⦋1⦌
  let a := (sSetTopAdj.unit.app (TwiceSingular B)).app n ((TwiceSingular B).σ 0 s)
  let b := SSet.stdSimplex.toSSetObjI.app n (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  let p : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj TopCat.I).obj n := (a, b)
  let w := (Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I).app n p
  have htime : (TopCat.toSSetObjEquiv (X ⊗ TopCat.I) n w edgeMidpoint).2 =
      TopCat.toSSetObjEquiv TopCat.I n b edgeMidpoint := by
    have hw := congrArg
      (fun f : (TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj TopCat.I) ⟶
        TopCat.toSSet.obj TopCat.I => (f.app n : _ → _) p)
      (Functor.Monoidal.μ_snd (F := TopCat.toSSet) X TopCat.I)
    exact congrArg (fun k => TopCat.toSSetObjEquiv TopCat.I n k edgeMidpoint) hw
  change (endpointHomotopy B c H).h (TopCat.toSSetObjEquiv (X ⊗ TopCat.I) n w edgeMidpoint) = c
  rw [TopCat.Homotopy.h_hom_apply, htime, timeEdge_eval]
  exact endpointHomotopy_midpoint B c H _

end Slot5.MO301374.FromContraction

open CategoryTheory Opposite Simplicial Function

noncomputable section

namespace Slot5.MO301374.Cone

abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n+1))
abbrev I := unitInterval

/-- Barycentric coordinates of the prism map that collapses the last end to the cone tip. -/
def join (n : ℕ) : C(Simplex n × I, Simplex (n+1)) where
  toFun z :=
    ⟨Fin.cons (z.2 : ℝ) (fun i ↦ (1 - (z.2 : ℝ)) * (z.1 : Fin (n+1) → ℝ) i), by
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact z.2.2.1
        · exact mul_nonneg (sub_nonneg.mpr z.2.2.2) (z.1.2.1 j)
      · change ∑ i, Fin.cons (z.2 : ℝ) (fun j ↦
            (1 - (z.2 : ℝ)) * (z.1 : Fin (n+1) → ℝ) j) i = 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
        have one : (∑ i, z.1.1 i) = 1 := z.1.2.2
        change (z.2 : ℝ) + (1 - (z.2 : ℝ)) * (∑ i, z.1.1 i) = 1
        rw [one]
        ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_subtype_val.comp continuous_snd
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst))

@[simp] theorem join_zero_coord {n : ℕ} (z : Simplex n × I) :
    ((join n z : Simplex (n+1)) : Fin (n+2) → ℝ) 0 = z.2 := rfl

@[simp] theorem join_succ_coord {n : ℕ} (z : Simplex n × I) (i : Fin (n+1)) :
    ((join n z : Simplex (n+1)) : Fin (n+2) → ℝ) i.succ =
      (1 - (z.2 : ℝ)) * (z.1 : Fin (n+1) → ℝ) i := rfl

theorem join_surjective (n : ℕ) : Surjective (join n) := by
  intro y
  let u : ℝ := (y : Fin (n+2) → ℝ) 0
  have hu₀ : 0 ≤ u := y.2.1 0
  have hfull : u + (∑ i : Fin (n+1), y.1 i.succ) = 1 := by
    change y.1 0 + (∑ i : Fin (n+1), y.1 i.succ) = 1
    rw [← Fin.sum_univ_succ]
    exact y.2.2
  have hu₁ : u ≤ 1 := by
    have hn : (0 : ℝ) ≤ ∑ i : Fin (n+1), y.1 i.succ := Finset.sum_nonneg fun i _ ↦ y.2.1 i.succ
    linarith only [hfull, hn]
  have hsum : (∑ i : Fin (n+1), y.1 i.succ) = 1-u := by
    linarith only [hfull]
  let time : I := ⟨u, ⟨hu₀, hu₁⟩⟩
  by_cases h : u = 1
  · refine ⟨(stdSimplex.vertex 0, time), Subtype.ext (funext fun i ↦ ?_)⟩
    refine Fin.cases rfl (fun j ↦ ?_) i
    have hz : y.1 j.succ = 0 := by
      have hle : y.1 j.succ ≤
          ∑ i : Fin (n+1), y.1 i.succ :=
        Finset.single_le_sum (f := fun i : Fin (n+1) ↦ y.1 i.succ)
          (fun i _ ↦ y.2.1 i.succ) (Finset.mem_univ j)
      rw [hsum, h, sub_self] at hle
      exact le_antisymm hle (y.2.1 j.succ)
    change (1-u) * (stdSimplex.vertex (S := ℝ) (0 : Fin (n+1))).1 j = y.1 j.succ
    rw [h, sub_self, zero_mul, hz]
  · have hd : 0 < 1-u := sub_pos.mpr (lt_of_le_of_ne hu₁ h)
    let x : Simplex n := ⟨fun i ↦ y.1 i.succ / (1-u),
      ⟨fun i ↦ div_nonneg (y.2.1 i.succ) hd.le, by
        change (∑ i : Fin (n+1), y.1 i.succ / (1-u)) = 1
        simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum, mul_inv_cancel₀ hd.ne']⟩⟩
    refine ⟨(x, time), Subtype.ext (funext fun i ↦ ?_)⟩
    refine Fin.cases rfl (fun j ↦ ?_) i
    change (1-u) * (y.1 j.succ / (1-u)) = y.1 j.succ
    field_simp [hd.ne']

/-- A scalar function which vanishes at the cone tip is well defined on the coned simplex. -/
theorem scaled_eq_of_join_eq {n : ℕ} (f : Simplex n → I) {z w : Simplex n × I}
    (h : join n z = join n w) :
    (1 - (z.2 : ℝ)) * (f z.1 : ℝ) = (1 - (w.2 : ℝ)) * (f w.1 : ℝ) := by
  have ht : z.2 = w.2 := Subtype.ext
    (congrArg (fun x : Simplex (n+1) ↦ (x : Fin (n+2) → ℝ) 0) h)
  by_cases h1 : (z.2 : ℝ) = 1
  · rw [← ht, h1, sub_self, zero_mul, zero_mul]
  · have hx : z.1 = w.1 := by
      apply Subtype.ext
      funext i
      apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h1))
      have hcoord := congrArg (fun x : Simplex (n+1) ↦ x.1 i.succ) h
      change (1 - (z.2 : ℝ)) * z.1.1 i = (1 - (w.2 : ℝ)) * w.1.1 i at hcoord
      rw [← ht] at hcoord
      exact hcoord
    rw [ht, hx]


private def scale {n : ℕ} (f : C(Simplex n, I)) : C(Simplex n × I, I) where
  toFun z := ⟨(1 - (z.2 : ℝ)) * (f z.1 : ℝ), by
    have ht : 0 ≤ 1 - (z.2 : ℝ) := sub_nonneg.mpr z.2.2.2
    refine ⟨mul_nonneg ht (f z.1).2.1, ?_⟩
    calc
      (1 - (z.2 : ℝ)) * (f z.1 : ℝ) ≤ (1 - (z.2 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (f z.1).2.2 ht
      _ ≤ 1 := by simpa using z.2.2.1⟩
  continuous_toFun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).subtype_mk _

/-- The scalar-valued singular simplex obtained by coning to zero. -/
def cone {n : ℕ} (f : C(Simplex n, I)) : C(Simplex (n+1), I) :=
  (Topology.IsQuotientMap.of_surjective_continuous (join_surjective n) (join n).continuous).lift
    (scale f) fun _ _ h ↦ Subtype.ext (scaled_eq_of_join_eq f h)

theorem cone_join {n : ℕ} (f : C(Simplex n, I)) (z : Simplex n × I) :
    (cone f (join n z) : ℝ) = (1 - (z.2 : ℝ)) * (f z.1 : ℝ) := by
  let q := Topology.IsQuotientMap.of_surjective_continuous (join_surjective n) (join n).continuous
  have h := congrArg (fun g : C(Simplex n × I, I) ↦ ((g z : I) : ℝ))
    (q.lift_comp (scale f) (fun _ _ h ↦ Subtype.ext (scaled_eq_of_join_eq f h)))
  exact h

private def shift {n m : ℕ} (a : Fin (n+1) → Fin (m+1)) : Fin (n+2) → Fin (m+2) :=
  Fin.cons 0 (fun i ↦ (a i).succ)

private theorem map_join {n m : ℕ} (a : Fin (n+1) → Fin (m+1)) (x : Simplex n) (t : I) :
    stdSimplex.map (shift a) (join n (x,t)) = join m (stdSimplex.map a x,t) := by
  apply Subtype.ext
  funext i
  change (stdSimplex.map (shift a) (join n (x,t))).1 i =
    (join m (stdSimplex.map a x,t)).1 i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change FunOnFinite.linearMap ℝ ℝ (shift a) (join n (x,t)).1 0 = (t : ℝ)
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_succ]
    simp [shift, join]
  · change FunOnFinite.linearMap ℝ ℝ (shift a) (join n (x,t)).1 j.succ =
      (1 - (t : ℝ)) * FunOnFinite.linearMap ℝ ℝ a x.1 j
    rw [FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
    simp only [shift, Fin.cons_zero, Fin.cons_succ, Ne.symm (Fin.succ_ne_zero j), if_false, zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fin.succ_inj]
    change (if a k = j then (1 - (t : ℝ)) * x.1 k else 0) =
      (1 - (t : ℝ)) * (if a k = j then x.1 k else 0)
    split_ifs <;> simp

private def step {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : ⦋n+1⦌ ⟶ ⦋m+1⦌ :=
  SimplexCategory.mkHom {
    toFun := shift f.toOrderHom
    monotone' := by
      intro i j hij
      revert hij
      refine Fin.cases (fun _ ↦ Fin.zero_le _) (fun i ↦ ?_) i
      refine Fin.cases (fun hij ↦ ?_) (fun j hij ↦ ?_) j
      · have hval : i.val + 1 ≤ 0 := hij
        exact (by omega : False).elim
      · change (f.toOrderHom i).succ ≤ (f.toOrderHom j).succ
        exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))
  }

private def mapSimplex {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : C(Simplex n, Simplex m) :=
  ⟨stdSimplex.map f.toOrderHom, stdSimplex.continuous_map _⟩

private theorem cone_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (g : C(Simplex m, I)) :
    cone (g.comp (mapSimplex f)) = (cone g).comp (mapSimplex (step f)) := by
  ext w
  obtain ⟨⟨x,t⟩, rfl⟩ := join_surjective n w
  change (cone (g.comp (mapSimplex f)) (join n (x,t)) : ℝ) =
    (cone g (stdSimplex.map (shift f.toOrderHom) (join n (x,t))) : ℝ)
  rw [map_join, cone_join, cone_join]
  rfl


private abbrev singularInterval : SSet.{0} := TopCat.toSSet.obj (TopCat.of I)
abbrev Realization := SSet.toTop.obj singularInterval

private def char (X : SSet.{0}) (n : ℕ) (s : X.obj (op ⦋n⦌)) :
    C(Simplex n, SSet.toTop.obj X) :=
  TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app X).app _ s)

private theorem char_map (X : SSet.{0}) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (s : X.obj (op ⦋m⦌)) (x : Simplex n) :
    char X n (X.map f.op s) x = char X m s (mapSimplex f x) := by
  have hn := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) s
  change (sSetTopAdj.unit.app X).app _ (X.map f.op s) =
    (TopCat.toSSet.obj (SSet.toTop.obj X)).map f.op ((sSetTopAdj.unit.app X).app _ s) at hn
  dsimp [char]
  rw [hn]
  exact TopCat.toSSetObjEquiv_naturality_apply _ _ _

private def coneσ (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌)) :
    singularInterval.obj (op ⦋n+1⦌) :=
  (TopCat.toSSetObjEquiv _ _).symm (cone (TopCat.toSSetObjEquiv _ _ σ))

private theorem coneσ_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (σ : singularInterval.obj (op ⦋m⦌)) :
    coneσ n (singularInterval.map f.op σ) = singularInterval.map (step f).op (coneσ m σ) := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  dsimp [coneσ]
  ext x
  simp only [Equiv.apply_symm_apply]
  have e : TopCat.toSSetObjEquiv _ _ (singularInterval.map f.op σ) =
      (TopCat.toSSetObjEquiv _ _ σ).comp (mapSimplex f) := by
    ext z
    exact congrArg Subtype.val (TopCat.toSSetObjEquiv_naturality_apply f σ z)
  rw [e, cone_naturality]
  rfl

private def localContraction (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌)) :
    C(Simplex n, C(I, Realization)) :=
  ContinuousMap.curry ((char singularInterval (n+1) (coneσ n σ)).comp (join n))

private theorem localContraction_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (σ : singularInterval.obj (op ⦋m⦌)) (x : Simplex n) :
    localContraction n (singularInterval.map f.op σ) x =
      localContraction m σ (mapSimplex f x) := by
  ext t
  change char singularInterval (n+1) (coneσ n (singularInterval.map f.op σ)) (join n (x,t)) =
    char singularInterval (m+1) (coneσ m σ) (join m (mapSimplex f x,t))
  rw [coneσ_map, char_map]
  change char singularInterval (m+1) (coneσ m σ)
    (stdSimplex.map (shift f.toOrderHom) (join n (x,t))) = _
  rw [map_join]
  rfl

private abbrev PathSpace : TopCat.{0} := TopCat.of C(I, Realization)

private def contractionComponent (n : SimplexCategoryᵒᵖ)
    (σ : singularInterval.obj n) : (TopCat.toSSet.obj PathSpace).obj n :=
  (TopCat.toSSetObjEquiv PathSpace n).symm (localContraction n.unop.len σ)

private def contractionSSet : singularInterval ⟶ TopCat.toSSet.obj PathSpace where
  app n := TypeCat.ofHom (contractionComponent n)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply (TopCat.toSSetObjEquiv _ m).injective
    ext x : 1
    change TopCat.toSSetObjEquiv PathSpace m (contractionComponent m (singularInterval.map f σ)) x =
      TopCat.toSSetObjEquiv PathSpace m ((TopCat.toSSet.obj PathSpace).map f
        (contractionComponent n σ)) x
    unfold contractionComponent
    rw [Equiv.apply_symm_apply]
    change localContraction _ (singularInterval.map f σ) x =
      TopCat.toSSetObjEquiv _ m ((TopCat.toSSet.obj (TopCat.of C(I, Realization))).map f
        ((TopCat.toSSetObjEquiv _ n).symm (localContraction _ σ))) x
    trans localContraction n.unop.len σ (mapSimplex f.unop x)
    · exact localContraction_naturality f.unop σ x
    · symm
      have hn := TopCat.toSSetObjEquiv_naturality_apply (X := PathSpace) f.unop
        ((TopCat.toSSetObjEquiv PathSpace n).symm (localContraction n.unop.len σ)) x
      rw [Equiv.apply_symm_apply] at hn
      exact hn

/-- The canonical geometric realization map into the compact-open space of paths. -/
def contractionMap : Realization ⟶ TopCat.of C(I, Realization) :=
  (sSetTopAdj.homEquiv singularInterval PathSpace).symm contractionSSet


private def includeBase (n : ℕ) : ⦋n⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.mkHom ⟨Fin.succ, fun _ _ h ↦ Fin.succ_le_succ_iff.mpr h⟩

private def includeTip (n : ℕ) : ⦋0⦌ ⟶ ⦋n+1⦌ :=
  SimplexCategory.const _ _ 0

private theorem join_base (n : ℕ) (x : Simplex n) :
    join n (x,0) = mapSimplex (includeBase n) x := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (0 : ℝ) = FunOnFinite.linearMap ℝ ℝ Fin.succ x.1 0
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    simp
  · change (1 - (0 : ℝ)) * x.1 j = FunOnFinite.linearMap ℝ ℝ Fin.succ x.1 j.succ
    rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
    simp

private theorem join_tip (n : ℕ) (x : Simplex n) :
    join n (x,1) = mapSimplex (includeTip n) (stdSimplex.vertex (0 : Fin 1)) := by
  have h : mapSimplex (includeTip n) (stdSimplex.vertex (0 : Fin 1)) =
      stdSimplex.vertex (0 : Fin (n+2)) := by
    change stdSimplex.map _ (stdSimplex.vertex _) = _
    rw [stdSimplex.map_vertex]
    rfl
  rw [h]
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · change (1 : ℝ) = Pi.single (M := fun _ : Fin (n+2) ↦ ℝ) (0 : Fin (n+2)) 1 0
    simp
  · change (1 - (1 : ℝ)) * x.1 j = Pi.single (M := fun _ : Fin (n+2) ↦ ℝ) (0 : Fin (n+2)) 1 j.succ
    simp

private def zeroVertex : singularInterval.obj (op ⦋0⦌) :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const (Simplex 0) 0)

def zeroPoint : Realization := char singularInterval 0 zeroVertex (stdSimplex.vertex 0)

private theorem coneσ_base (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌)) :
    singularInterval.map (includeBase n).op (coneσ n σ) = σ := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext x
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  dsimp [coneσ]
  rw [Equiv.apply_symm_apply]
  change (cone (TopCat.toSSetObjEquiv _ _ σ) (mapSimplex (includeBase n) x) : ℝ) = _
  rw [← join_base, cone_join]
  norm_num

private theorem coneσ_tip (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌)) :
    singularInterval.map (includeTip n).op (coneσ n σ) = zeroVertex := by
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext x
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  dsimp [coneσ, zeroVertex]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain rfl : x = stdSimplex.vertex 0 := Subsingleton.elim _ _
  change (cone (TopCat.toSSetObjEquiv (TopCat.of I) _ σ)
    (mapSimplex (includeTip n) (stdSimplex.vertex 0)) : ℝ) = 0
  rw [← join_tip n (stdSimplex.vertex 0), cone_join]
  norm_num

private theorem localContraction_zero (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌))
    (x : Simplex n) :
    localContraction n σ x 0 = char singularInterval n σ x := by
  change char singularInterval (n+1) (coneσ n σ) (join n (x,0)) = _
  rw [join_base, ← char_map, coneσ_base]

private theorem localContraction_one (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌))
    (x : Simplex n) :
    localContraction n σ x 1 = zeroPoint := by
  change char singularInterval (n+1) (coneσ n σ) (join n (x,1)) = _
  rw [join_tip, ← char_map, coneσ_tip]
  rfl


private def evalAt (t : I) : TopCat.of C(I, Realization) ⟶ Realization :=
  TopCat.ofHom ⟨fun g ↦ g t, continuous_eval_const _⟩

private theorem contractionMap_adj :
    sSetTopAdj.homEquiv _ _ contractionMap = contractionSSet :=
  (sSetTopAdj.homEquiv singularInterval (TopCat.of C(I, Realization))).apply_symm_apply contractionSSet

private theorem eval_contractionMap (t : I) (g : Realization ⟶ Realization)
    (hg : ∀ (n : ℕ) (σ : singularInterval.obj (op ⦋n⦌)) (x : Simplex n),
      localContraction n σ x t = g (char singularInterval n σ x)) :
    contractionMap ≫ evalAt t = g := by
  apply (sSetTopAdj.homEquiv singularInterval Realization).injective
  rw [Adjunction.homEquiv_naturality_right, contractionMap_adj, Adjunction.homEquiv_unit]
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro σ
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext x : 1
  change ((TopCat.toSSetObjEquiv PathSpace n (contractionComponent n σ)) x) t =
    g (char singularInterval n.unop.len σ x)
  unfold contractionComponent
  rw [Equiv.apply_symm_apply]
  exact hg n.unop.len σ x

private theorem contractionMap_zero : contractionMap ≫ evalAt 0 = 𝟙 Realization :=
  eval_contractionMap 0 _ localContraction_zero

private theorem contractionMap_one : contractionMap ≫ evalAt 1 = TopCat.const zeroPoint :=
  eval_contractionMap 1 _ localContraction_one

/-- The realization of the singular simplicial interval contracts to its actual zero vertex. -/
def contraction : ContinuousMap.Homotopy (ContinuousMap.id Realization)
    (ContinuousMap.const Realization zeroPoint) where
  toFun tx := contractionMap tx.2 tx.1
  continuous_toFun := (ContinuousMap.uncurry contractionMap.hom).continuous.comp continuous_swap
  map_zero_left x := ConcreteCategory.congr_hom contractionMap_zero x
  map_one_left x := ConcreteCategory.congr_hom contractionMap_one x

@[simp] theorem counit_zeroPoint : sSetTopAdj.counit.app (TopCat.of I) zeroPoint = (0 : I) := by
  have h := sSetTopAdj.right_triangle_components (TopCat.of I)
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) zeroVertex
  exact congrFun (congrArg (fun s ↦ (TopCat.toSSetObjEquiv (TopCat.of I) _ s : _ → _)) hv)
    (stdSimplex.vertex 0)

end Slot5.MO301374.Cone

open CategoryTheory MonoidalCategory Opposite Simplicial

noncomputable section

namespace Slot5.MO301374.Witness

open FromContraction
open Cone (zeroPoint contraction counit_zeroPoint)

private abbrev B := TopCat.of unitInterval

/-- A nonconstant inclusion of an interval into the upper half of the target interval. -/
private def inc : B ⟶ B :=
  TopCat.ofHom {
    toFun := fun x ↦ ⟨(1 + (x : ℝ)) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact (continuous_const.add continuous_subtype_val).div_const 2
  }

private theorem zero_not_range : (0 : B) ∉ Set.range inc := by
  rintro ⟨x, hx⟩
  have hp := congrArg (fun (t : unitInterval) ↦ t.val) hx
  change (1 + (x : ℝ)) / 2 = 0 at hp
  linarith [x.2.1]

private theorem not_lift_interval : ¬ _root_.OMA.S_mo_301374.AllHomotopiesLift B := by
  intro every
  let h := fromContraction B zeroPoint contraction
  let s : (TwiceSingular B).obj (op ⦋0⦌) := TopCat.toSSetObj₀Equiv.symm zeroPoint
  let z := midpointEdge B s
  have edgeMap :
      (Lmap inc ▷ (Δ[1] : SSet)).app (op ⦋1⦌) z =
        midpointEdge B ((Lmap inc).app (op ⦋0⦌) s) := by
    change ((Lmap inc).app (op ⦋1⦌) ((TwiceSingular B).σ 0 s), _) =
      ((TwiceSingular B).σ 0 ((Lmap inc).app (op ⦋0⦌) s), _)
    rw [SSet.σ_naturality_apply]
    rfl
  have esc : observe B (op ⦋1⦌) (h.h.app _ ((Lmap inc ▷ (Δ[1] : SSet)).app _ z))
      edgeMidpoint ∉ Set.range inc := by
    rw [edgeMap]
    change sSetTopAdj.counit.app B (TopCat.toSSetObjEquiv _ _
      (h.h.app _ (midpointEdge B ((Lmap inc).app _ s))) edgeMidpoint) ∉ Set.range inc
    rw [fromContraction_midpoint, counit_zeroPoint]
    exact zero_not_range
  exact no_lift_of_escape inc h _ z edgeMidpoint esc (every B inc h)

open _root_.OMA.S_mo_301374 (twiceSingular AllHomotopiesLift)

private theorem collapse_natural {A B' : TopCat.{0}} (f : A ⟶ B') :
    twiceSingular.map f ≫ _root_.OMA.S_mo_301374.collapse B' =
      _root_.OMA.S_mo_301374.collapse A ≫ twiceSingular.map f := by
  simp only [twiceSingular, Functor.comp_map, _root_.OMA.S_mo_301374.collapse, Category.assoc]
  have he : SSet.toTop.map (TopCat.toSSet.map f) ≫ sSetTopAdj.counit.app B' =
      sSetTopAdj.counit.app A ≫ f := sSetTopAdj.counit.naturality f
  have hu : TopCat.toSSet.map f ≫ sSetTopAdj.unit.app (TopCat.toSSet.obj B') =
      sSetTopAdj.unit.app (TopCat.toSSet.obj A) ≫
        TopCat.toSSet.map (SSet.toTop.map (TopCat.toSSet.map f)) :=
    sSetTopAdj.unit.naturality (TopCat.toSSet.map f)
  rw [← Functor.map_comp_assoc, he, Functor.map_comp, Category.assoc, hu]

private def homotopyAcross {X Y : TopCat.{0}} (e : X ≅ Y)
    (H : SSet.Homotopy (_root_.OMA.S_mo_301374.collapse Y) (𝟙 (twiceSingular.obj Y))) :
    SSet.Homotopy (_root_.OMA.S_mo_301374.collapse X) (𝟙 (twiceSingular.obj X)) where
  h := (twiceSingular.map e.hom ▷ (Δ[1] : SSet)) ≫ H.h ≫ twiceSingular.map e.inv
  h₀ := by
    change SSet.ι₀ ≫ _ = _root_.OMA.S_mo_301374.collapse X
    rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀_assoc, ← Category.assoc,
      collapse_natural e.hom, Category.assoc, ← twiceSingular.map_comp,
      e.hom_inv_id, twiceSingular.map_id, Category.comp_id]
  h₁ := by
    change SSet.ι₁ ≫ _ = 𝟙 (twiceSingular.obj X)
    simp only [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁_assoc, Category.id_comp]
    rw [← twiceSingular.map_comp, e.hom_inv_id, twiceSingular.map_id]
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

private theorem lift_across_iso {X Y : TopCat.{0}} (e : X ≅ Y)
    (liftX : AllHomotopiesLift X) : AllHomotopiesLift Y := by
  intro A f H
  obtain ⟨H', h⟩ := liftX A (f ≫ e.inv) (homotopyAcross e H)
  refine ⟨H', ?_⟩
  have hinv : twiceSingular.map e.inv ≫ twiceSingular.map e.hom = 𝟙 _ := by
    rw [← twiceSingular.map_comp, e.inv_hom_id, twiceSingular.map_id]
  have he : twiceSingular.map (f ≫ e.inv) ≫ twiceSingular.map e.hom =
      twiceSingular.map f := by
    rw [twiceSingular.map_comp, Category.assoc, hinv, Category.comp_id]
  calc
    H'.h ≫ twiceSingular.map f =
      (H'.h ≫ twiceSingular.map (f ≫ e.inv)) ≫ twiceSingular.map e.hom := by
        rw [Category.assoc, he]
    _ = (twiceSingular.map f ▷ (Δ[1] : SSet)) ≫ H.h := by
      rw [h]
      change ((_ ▷ (Δ[1] : SSet)) ≫ (_ ▷ (Δ[1] : SSet)) ≫ H.h ≫ _) ≫ _ = _
      simp only [Category.assoc, hinv, Category.comp_id]
      rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, he]

theorem result : ¬ AllHomotopiesLift (SSet.toTop.obj (Δ[1] : SSet.{0})) := by
  intro h
  let e : SSet.toTop.obj (Δ[1] : SSet.{0}) ≅ B :=
    TopCat.isoOfHomeo ((SimplexCategory.toTopHomeo _).trans stdSimplexHomeomorphUnitInterval)
  exact not_lift_interval (lift_across_iso e h)

end Slot5.MO301374.Witness

theorem OMA.solution : type_of% @OMA.S_mo_301374.main :=
  Slot5.MO301374.Witness.result
