import OMAStatements.S_mo_341508

open OMA.S_mo_341508
open CategoryTheory Opposite
open scoped Simplicial ContinuousMap

namespace OMA.P_mo_341508

abbrev A : FinPointed := ⟨Pointed.of false, inferInstanceAs (Finite Bool)⟩
abbrev C := StructuredArrow A i
abbrev Q := AddCircle (1 : ℝ)
noncomputable def cut (x : C) : Option (Edge x.right.unop) := x.hom.hom.toFun true

lemma cut_eq {x y : C} (f : x ⟶ y) :
    cut y = pullEdge f.right.unop (cut x) := by
  have h := congrArg (fun g : A ⟶ i.obj y.right => g.hom.toFun true) (StructuredArrow.w f)
  exact h.symm

def ev {d : SimplexCategory} (e : Option (Edge d)) (j : Fin (d.len + 1)) : Fin 2 :=
  e.elim 0 (fun c => c.val.toOrderHom j)

lemma ev_pull {d e : SimplexCategory} (f : d ⟶ e) (c : Option (Edge e)) :
    (ev (pullEdge f c) = ev c ∘ f.toOrderHom) ∨
    (ev (pullEdge f c) = fun _ => 0) ∧ ∃ k, ev c ∘ f.toOrderHom = fun _ => k := by
  classical
  cases c with
  | none => exact Or.inl rfl
  | some c =>
    by_cases h : Function.Surjective (f ≫ c.val).toOrderHom
    · left
      simp only [pullEdge, Option.elim, dif_pos h]
      rfl
    · right
      refine ⟨by simp only [pullEdge, Option.elim, dif_neg h]; rfl, ?_⟩
      unfold Function.Surjective at h
      push_neg at h
      obtain ⟨k, hk⟩ := h
      refine ⟨(f ≫ c.val).toOrderHom 0, funext fun j => ?_⟩
      change (f ≫ c.val).toOrderHom j = _
      have h₁ := hk j
      have h₂ := hk 0
      revert h₁ h₂
      generalize (f ≫ c.val).toOrderHom j = a
      generalize (f ≫ c.val).toOrderHom 0 = b
      fin_cases k <;> fin_cases a <;> fin_cases b <;> simp

noncomputable def coords {n : ℕ} (x : ComposableArrows C n) (j : Fin (n+1)) : Fin 2 :=
    ev (cut (x.obj 0)) ((x.map (homOfLE (Fin.zero_le j))).right.unop.toOrderHom 0)

noncomputable def qmap (s : stdSimplex ℝ (Fin 2)) : Q := (s 1 : Q)

lemma continuous_qmap : Continuous qmap :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp
    ((continuous_apply 1).comp continuous_subtype_val)

lemma map_const_vertex {n : ℕ} (k : Fin 2) (s : stdSimplex ℝ (Fin (n+1))) :
    stdSimplex.map (fun _ => k) s = stdSimplex.vertex k := by
  classical
  ext j
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, stdSimplex.vertex_coe]
  by_cases h : k = j
  · subst j
    simp [stdSimplex.sum_eq_one]
  · simp [h, Ne.symm h]

lemma qmap_vertex (k : Fin 2) : qmap (stdSimplex.vertex k) = 0 := by
  fin_cases k <;> simp [qmap, AddCircle.coe_period]

lemma coords_map {d e : SimplexCategory} (f : d ⟶ e) (x : ComposableArrows C e.len) :
    let y := x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
    coords y = coords x ∘ f.toOrderHom ∨
      (coords y = fun _ => 0) ∧ ∃ k, coords x ∘ f.toOrderHom = fun _ => k := by
  let a := x.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))
  have hh := ev_pull a.right.unop (cut (x.obj 0))
  rw [← cut_eq a] at hh
  have comp_eq (j : Fin (d.len+1)) :
      x.map (homOfLE (Fin.zero_le (f.toOrderHom j))) =
        a ≫ x.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j))) := by
    rw [← Functor.map_comp]
    congr 1
  rcases hh with h | ⟨h, k, hk⟩
  · left
    funext j
    change ev (cut (x.obj (f.toOrderHom 0)))
      ((x.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le j)))).right.unop.toOrderHom 0) = _
    rw [h]
    change _ = ev (cut (x.obj 0)) ((x.map (homOfLE (Fin.zero_le (f.toOrderHom j)))).right.unop.toOrderHom 0)
    rw [comp_eq]
    rfl
  · right
    refine ⟨?_, k, ?_⟩
    · funext j
      change ev (cut (x.obj (f.toOrderHom 0))) _ = _
      rw [h]
    · funext j
      change ev (cut (x.obj 0)) ((x.map (homOfLE (Fin.zero_le (f.toOrderHom j)))).right.unop.toOrderHom 0) = _
      rw [comp_eq]
      exact congrFun hk _

noncomputable def sing : nerve C ⟶ TopCat.toSSet.obj (TopCat.of Q) where
  app d := ↾fun x => (TopCat.toSSetObjEquiv _ d).symm
      ⟨fun s => qmap (stdSimplex.map (coords x) s),
        continuous_qmap.comp (stdSimplex.continuous_map _)⟩
  naturality {d e} f := by
    ext x
    apply (TopCat.toSSetObjEquiv (TopCat.of Q) e).injective
    ext s
    simp only [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
    change qmap (stdSimplex.map (coords (x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor)) s) =
      qmap (stdSimplex.map (coords x) (stdSimplex.map f.unop.toOrderHom s))
    rw [stdSimplex.map_comp_apply]
    rcases coords_map f.unop x with h | ⟨h, k, hk⟩
    · rw [h]
    · rw [h, hk, map_const_vertex, map_const_vertex, qmap_vertex, qmap_vertex]

noncomputable abbrev X : TopCat := SSet.toTop.obj (nerve C)
noncomputable def F : X ⟶ TopCat.of Q := (sSetTopAdj.homEquiv _ _).symm sing

noncomputable def simplex {n : SimplexCategory} (x : (nerve C).obj (op n)) :
    C(stdSimplex ℝ (Fin (n.len + 1)), X) :=
  X.toSSetObjEquiv _ ((sSetTopAdj.unit.app (nerve C)).app _ x)

lemma F_simplex {n : SimplexCategory} (x : (nerve C).obj (op n)) (s : stdSimplex ℝ (Fin (n.len + 1))) :
    F (simplex x s) = qmap (stdSimplex.map (coords x) s) := by
  have h : sSetTopAdj.unit.app (nerve C) ≫ TopCat.toSSet.map F = sing := by
    exact (sSetTopAdj.homEquiv _ _).apply_symm_apply sing
  have hh := congrArg (fun z => (TopCat.toSSetObjEquiv (TopCat.of Q) (op n) (z.app (op n) x)) s) h
  change F (simplex x s) = ((TopCat.toSSetObjEquiv (TopCat.of Q) (op n)) ((TopCat.toSSetObjEquiv _ _).symm _)) s at hh
  rw [Equiv.apply_symm_apply] at hh
  exact hh

lemma simplex_naturality {n m : SimplexCategory} (f : n ⟶ m) (x : (nerve C).obj (op m))
    (s : stdSimplex ℝ (Fin (n.len + 1))) :
    simplex ((nerve C).map f.op x) s = simplex x (stdSimplex.map f.toOrderHom s) := by
  have h := (sSetTopAdj.unit.app (nerve C)).naturality f.op
  have hh := congrArg (fun z => (X.toSSetObjEquiv (op n) (z x)) s) h
  exact hh.trans (TopCat.toSSetObjEquiv_naturality_apply f _ s)

noncomputable abbrev v : C := StructuredArrow.mk (Y := op ⦋1⦌)
  ⟨⟨fun b => if b = true then some ⟨𝟙 _, fun a => ⟨a, rfl⟩⟩ else none, rfl⟩⟩
noncomputable abbrev w : C := StructuredArrow.mk (Y := op ⦋0⦌) ⟨⟨fun _ => none, rfl⟩⟩
noncomputable def arrow (k : Fin 2) : v ⟶ w :=
  StructuredArrow.homMk (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op (by
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext b
    change pullEdge (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) _ = none
    cases b
    · rfl
    · simp [v, pullEdge]
      intro h
      obtain ⟨a, ha⟩ := h (if k = 0 then 1 else 0)
      fin_cases k <;> simp at ha)

noncomputable def pt (a : C) : X := simplex (ComposableArrows.mk₀ a) (stdSimplex.vertex 0)

lemma endpoint (k j : Fin 2) :
    simplex (ComposableArrows.mk₁ (arrow k)) (stdSimplex.vertex j) =
      pt ((ComposableArrows.mk₁ (arrow k)).obj j) := by
  have h := simplex_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    (ComposableArrows.mk₁ (arrow k)) (stdSimplex.vertex 0)
  rw [stdSimplex.map_vertex] at h
  change _ = simplex (ComposableArrows.mk₁ (arrow k)) (stdSimplex.vertex j) at h
  have hx : (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (ComposableArrows.mk₁ (arrow k)) =
      ComposableArrows.mk₀ ((ComposableArrows.mk₁ (arrow k)).obj j) := ComposableArrows.ext₀ rfl
  rw [← h]
  exact congrArg (fun x => simplex (n := ⦋0⦌) x (stdSimplex.vertex 0)) hx

noncomputable def path (k : Fin 2) : Path (pt v) (pt w) where
  toFun t := simplex (ComposableArrows.mk₁ (arrow k)) (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := (simplex _).continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
    exact endpoint k 0
  target' := by
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
    exact endpoint k 1

lemma coords_zero : coords (ComposableArrows.mk₁ (arrow 0)) = fun _ => 0 := by
  funext j
  fin_cases j <;> rfl

lemma coords_one : coords (ComposableArrows.mk₁ (arrow 1)) = id := by
  funext j
  fin_cases j <;> rfl

end OMA.P_mo_341508
open OMA.P_mo_341508

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341508.main) := by
  intro h
  haveI : SimplyConnectedSpace X := (h A).1
  let P : C(unitInterval, ℝ) := ContinuousMap.const _ 0
  let R : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let M : C(ℝ, Q) := ⟨(↑), cov.continuous⟩
  have hp : (path 0 |>.map F.hom.continuous).toContinuousMap = M.comp P := by
    ext t
    change F (simplex (ComposableArrows.mk₁ (arrow 0)) _) = _
    refine (F_simplex (n := ⦋1⦌) (ComposableArrows.mk₁ (arrow 0)) _).trans ?_
    rw [coords_zero, map_const_vertex, qmap_vertex]
    rfl
  have hr : (path 1 |>.map F.hom.continuous).toContinuousMap = M.comp R := by
    ext t
    change F (simplex (ComposableArrows.mk₁ (arrow 1)) _) = _
    refine (F_simplex (n := ⦋1⦌) (ComposableArrows.mk₁ (arrow 1)) _).trans ?_
    rw [coords_one, stdSimplex.map_id_apply]
    rfl
  have hh := (SimplyConnectedSpace.paths_homotopic (path 0) (path 1)).map F.hom
  change ContinuousMap.HomotopicRel _ _ {0,1} at hh
  rw [hp, hr] at hh
  have he : ∃ t ∈ ({0,1} : Set unitInterval), P t = R t := ⟨0, Or.inl rfl, rfl⟩
  obtain ⟨H⟩ := (cov.homotopicRel_iff_comp he).mpr hh
  have heq : P 1 = R 1 := (H.eq_fst 0 (Or.inr rfl)).symm.trans (H.eq_snd 0 (Or.inr rfl))
  norm_num [P, R] at heq
