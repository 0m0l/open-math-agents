import OMAStatements.S_mo_268617

namespace OMA.S_mo_268617

section Part1Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory SSet Simplicial Opposite

/-! ### Part 1b: Strong symmetric monoidal 1-categories (`CatStabHomSet` bijection) -/

private lemma catStabHomMap_respects_rel {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (x a b : C) (m k : ℕ)
    {p q : Σ r : ℕ, iterLeft x (k + r) a ⟶ iterLeft x (m + r) b}
    (h : CatStabHomRel x a b m k p q) :
    CatStabHomRel (F.obj x) (F.obj a) (F.obj b) m k
      (catStabHomMap F x a b m k p) (catStabHomMap F x a b m k q) := by
  rcases p with ⟨r, f⟩
  rcases q with ⟨r', g⟩
  rcases h with ⟨hr, hheq⟩
  dsimp at hr hheq
  subst hr
  cases hheq
  refine ⟨rfl, heq_of_eq ?_⟩
  dsimp [catStabHomMap, iterLeftIso, iterLeft]
  rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  simp only [Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.μ_δ_assoc]
  simp only [whiskerLeft_comp]

private lemma catStabHomInv_respects_rel {C D : Type 1} [Category.{0} C] [Category.{0} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.Full] [F.Faithful] (x a b : C) (m k : ℕ)
    {p q : Σ r : ℕ, iterLeft (F.obj x) (k + r) (F.obj a) ⟶
        iterLeft (F.obj x) (m + r) (F.obj b)}
    (h : CatStabHomRel (F.obj x) (F.obj a) (F.obj b) m k p q) :
    CatStabHomRel x a b m k
      ⟨p.1, F.preimage ((iterLeftIso F x (k + p.1) a).inv ≫ p.2 ≫
        (iterLeftIso F x (m + p.1) b).hom)⟩
      ⟨q.1, F.preimage ((iterLeftIso F x (k + q.1) a).inv ≫ q.2 ≫
        (iterLeftIso F x (m + q.1) b).hom)⟩ := by
  rcases p with ⟨r, f⟩
  rcases q with ⟨r', g⟩
  rcases h with ⟨hr, hheq⟩
  dsimp at hr hheq
  subst hr
  cases hheq
  refine ⟨rfl, heq_of_eq ?_⟩
  apply F.map_injective
  rw [F.map_preimage]
  set f0 := F.preimage ((iterLeftIso F x (k + r) a).inv ≫ f ≫ (iterLeftIso F x (m + r) b).hom)
  have hmap : F.map f0 =
      (iterLeftIso F x (k + r) a).inv ≫ f ≫ (iterLeftIso F x (m + r) b).hom :=
    F.map_preimage _
  dsimp [iterLeftIso, iterLeft]
  rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  simp only [Category.assoc]
  have h2 : F.obj x ◁ (iterLeftIso F x (k + r) a).inv ≫ F.obj x ◁ f ≫
      F.obj x ◁ (iterLeftIso F x (m + r) b).hom = F.obj x ◁ F.map f0 := by
    rw [hmap]; simp only [whiskerLeft_comp]
  rw [← Category.assoc (F.obj x ◁ (iterLeftIso F x (k + r) a).inv),
    ← Category.assoc _ (F.obj x ◁ (iterLeftIso F x (m + r) b).hom),
    Category.assoc (F.obj x ◁ (iterLeftIso F x (k + r) a).inv), h2,
    Functor.LaxMonoidal.μ_natural_right, ← Category.assoc,
    Functor.Monoidal.δ_μ, Category.id_comp]

private theorem part1b_proof :
    ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D]
      [MonoidalCategory C] [SymmetricCategory C]
      [MonoidalCategory D] [SymmetricCategory D]
      (F : C ⥤ D) [F.Braided],
      F.Full ∧ F.Faithful →
      ∀ (x a b : C) (m k : ℕ),
        ∃ (φ : CatStabHomSet x a b m k →
            CatStabHomSet (F.obj x) (F.obj a) (F.obj b) m k),
          (∀ p, φ (Quot.mk _ p) = Quot.mk _ (catStabHomMap F x a b m k p)) ∧
          Function.Bijective φ := by
  intro C D _ _ _ _ _ _ F _ ⟨hFull, hFaith⟩ x a b m k
  have : F.Full := hFull
  have : F.Faithful := hFaith
  let φ : CatStabHomSet x a b m k → CatStabHomSet (F.obj x) (F.obj a) (F.obj b) m k :=
    Quot.map (catStabHomMap F x a b m k) (fun _ _ h => catStabHomMap_respects_rel F x a b m k h)
  let ψ : CatStabHomSet (F.obj x) (F.obj a) (F.obj b) m k → CatStabHomSet x a b m k :=
    Quot.map
      (fun q => ⟨q.1, F.preimage ((iterLeftIso F x (k + q.1) a).inv ≫ q.2 ≫
        (iterLeftIso F x (m + q.1) b).hom)⟩)
      (fun _ _ h => catStabHomInv_respects_rel F x a b m k h)
  refine ⟨φ, fun _ => rfl, Function.bijective_iff_has_inverse.mpr ⟨ψ, ?_, ?_⟩⟩
  · intro u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨r, f⟩
      dsimp only [φ, ψ, Quot.map, catStabHomMap]
      apply congrArg (Quot.mk _)
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply F.map_injective
      rw [F.map_preimage]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  · intro v
    induction v using Quot.ind with
    | _ q =>
      rcases q with ⟨r, g⟩
      dsimp only [φ, ψ, Quot.map, catStabHomMap]
      apply congrArg (Quot.mk _)
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [F.map_preimage]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-! ### Part 1a: Sequential colimits of quasicategories in `SSet` -/

private lemma quasicategory_colimit (D : ℕ ⥤ SSet.{0}) [∀ n : ℕ, Quasicategory (D.obj n)] :
    Quasicategory (Limits.colimit D) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨m, σ₀_m, hσ₀⟩ :=
      IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit D) σ₀
    obtain ⟨σ_m, hfill⟩ := Quasicategory.hornFilling h0 hn σ₀_m
    refine ⟨σ_m ≫ colimit.ι D m, ?_⟩
    rw [← hσ₀, hfill, Category.assoc]
    rfl

private lemma sset_hom_eq_app {A B : SSet.{0}} {f g : A ⟶ B} (h : f = g) {d : ℕ}
    (x : A _⦋d⦌) : f.app (op ⦋d⦌) x = g.app (op ⦋d⦌) x := by
  subst h; rfl

private lemma seqColim_exists_simplex (K : ℕ ⥤ SSet.{0}) {d : ℕ} (x : (colimit K) _⦋d⦌) :
    ∃ (m : ℕ) (y : (K.obj m) _⦋d⦌), (colimit.ι K m).app (op ⦋d⦌) y = x := by
  obtain ⟨m, g, hg⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit K) (SSet.yonedaEquiv.symm x)
  refine ⟨m, SSet.yonedaEquiv g, ?_⟩
  have hg' : g ≫ colimit.ι K m = SSet.yonedaEquiv.symm x := hg
  have h1 : SSet.yonedaEquiv (g ≫ colimit.ι K m) = x := by rw [hg', Equiv.apply_symm_apply]
  rw [← h1, SSet.yonedaEquiv_comp]

private lemma seqColim_eq_simplex (K : ℕ ⥤ SSet.{0}) {d : ℕ} {m n : ℕ}
    {x : (K.obj m) _⦋d⦌} {y : (K.obj n) _⦋d⦌}
    (h : (colimit.ι K m).app (op ⦋d⦌) x = (colimit.ι K n).app (op ⦋d⦌) y) :
    ∃ (r : ℕ) (hm : m ≤ r) (hn : n ≤ r),
      (K.map (homOfLE hm)).app (op ⦋d⦌) x = (K.map (homOfLE hn)).app (op ⦋d⦌) y := by
  have hhom : SSet.yonedaEquiv.symm x ≫ (colimit.cocone K).ι.app m =
      SSet.yonedaEquiv.symm y ≫ (colimit.cocone K).ι.app n := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ colimit.ι K m) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ colimit.ι K n)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, h]
  obtain ⟨r, fm, fn, hr⟩ :=
    IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit K)
      (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) hhom
  refine ⟨r, leOfHom fm, leOfHom fn, ?_⟩
  have h1 := congrArg SSet.yonedaEquiv hr
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h1
  exact h1

private lemma seqColim_eq_simplex_same (K : ℕ ⥤ SSet.{0}) {d : ℕ} {m : ℕ}
    {x y : (K.obj m) _⦋d⦌}
    (h : (colimit.ι K m).app (op ⦋d⦌) x = (colimit.ι K m).app (op ⦋d⦌) y) :
    ∃ (r : ℕ) (hm : m ≤ r),
      (K.map (homOfLE hm)).app (op ⦋d⦌) x = (K.map (homOfLE hm)).app (op ⦋d⦌) y := by
  obtain ⟨r, hm, hm', hr⟩ := seqColim_eq_simplex K h
  exact ⟨r, hm, hr⟩

private lemma colim_map_trans {K : ℕ ⥤ SSet.{0}} {m n r : ℕ} (h1 : m ≤ n) (h2 : n ≤ r)
    {d : ℕ} (x : (K.obj m) _⦋d⦌) :
    (K.map (homOfLE h2)).app (op ⦋d⦌) ((K.map (homOfLE h1)).app (op ⦋d⦌) x) =
      (K.map (homOfLE (h1.trans h2))).app (op ⦋d⦌) x := by
  have hc : homOfLE h1 ≫ homOfLE h2 = homOfLE (h1.trans h2) := rfl
  rw [← hc, K.map_comp]
  rfl

private lemma colim_ι_map {K : ℕ ⥤ SSet.{0}} {m n : ℕ} (h : m ≤ n) {d : ℕ}
    (x : (K.obj m) _⦋d⦌) :
    (colimit.ι K n).app (op ⦋d⦌) ((K.map (homOfLE h)).app (op ⦋d⦌) x) =
      (colimit.ι K m).app (op ⦋d⦌) x :=
  sset_hom_eq_app (colimit.w K (homOfLE h)) x

private lemma lift_eqvGen_π₀Rel (L : ℕ ⥤ SSet.{0}) {u v : (colimit L) _⦋0⦌}
    (hrel : Relation.EqvGen (SSet.π₀Rel (X := colimit L)) u v) :
    ∀ {m : ℕ} (u_m v_m : (L.obj m) _⦋0⦌),
      (colimit.ι L m).app (op ⦋0⦌) u_m = u →
      (colimit.ι L m).app (op ⦋0⦌) v_m = v →
      ∃ (r : ℕ) (hm : m ≤ r),
        π₀.mk ((L.map (homOfLE hm)).app (op ⦋0⦌) u_m) =
          π₀.mk ((L.map (homOfLE hm)).app (op ⦋0⦌) v_m) := by
  induction hrel with
  | rel u v h =>
    intro m u_m v_m hu hv
    rcases h with ⟨e⟩
    obtain ⟨m1, e1, he1⟩ := seqColim_exists_simplex L e.edge
    let m2 := max m m1
    have hm : m ≤ m2 := le_max_left _ _
    have hm1 : m1 ≤ m2 := le_max_right _ _
    let u2 := (L.map (homOfLE hm)).app (op ⦋0⦌) u_m
    let v2 := (L.map (homOfLE hm)).app (op ⦋0⦌) v_m
    let e2 := (L.map (homOfLE hm1)).app (op ⦋1⦌) e1
    have hsrc_colim : (colimit.ι L m2).app (op ⦋0⦌) ((L.obj m2).δ 1 e2) =
        (colimit.ι L m2).app (op ⦋0⦌) u2 := by
      have hnat := ConcreteCategory.congr_hom
        ((colimit.ι L m2).naturality (SimplexCategory.δ (1 : Fin 2)).op) e2
      change (colimit.ι L m2).app (op ⦋0⦌) ((L.obj m2).δ 1 e2) =
        (colimit L).δ 1 ((colimit.ι L m2).app (op ⦋1⦌) e2) at hnat
      rw [hnat, colim_ι_map, he1, e.src_eq, ← hu, colim_ι_map]
    have htgt_colim : (colimit.ι L m2).app (op ⦋0⦌) ((L.obj m2).δ 0 e2) =
        (colimit.ι L m2).app (op ⦋0⦌) v2 := by
      have hnat := ConcreteCategory.congr_hom
        ((colimit.ι L m2).naturality (SimplexCategory.δ (0 : Fin 2)).op) e2
      change (colimit.ι L m2).app (op ⦋0⦌) ((L.obj m2).δ 0 e2) =
        (colimit L).δ 0 ((colimit.ι L m2).app (op ⦋1⦌) e2) at hnat
      rw [hnat, colim_ι_map, he1, e.tgt_eq, ← hv, colim_ι_map]
    obtain ⟨r1, hr1, hsrc⟩ := seqColim_eq_simplex_same L hsrc_colim
    obtain ⟨r2, hr2, htgt⟩ := seqColim_eq_simplex_same L htgt_colim
    let r := max r1 r2
    have hmr : m ≤ r := hm.trans (hr1.trans (le_max_left _ _))
    have hm2r : m2 ≤ r := hr1.trans (le_max_left _ _)
    let er := (L.map (homOfLE hm2r)).app (op ⦋1⦌) e2
    have hsrc_r : (L.obj r).δ 1 er = (L.map (homOfLE hmr)).app (op ⦋0⦌) u_m := by
      have hnat := ConcreteCategory.congr_hom
        ((L.map (homOfLE hm2r)).naturality (SimplexCategory.δ (1 : Fin 2)).op) e2
      change (L.map (homOfLE hm2r)).app (op ⦋0⦌) ((L.obj m2).δ 1 e2) =
        (L.obj r).δ 1 er at hnat
      rw [← hnat, ← colim_map_trans hr1 (le_max_left r1 r2), hsrc,
        colim_map_trans hr1 (le_max_left r1 r2), colim_map_trans hm hm2r]
    have htgt_r : (L.obj r).δ 0 er = (L.map (homOfLE hmr)).app (op ⦋0⦌) v_m := by
      have hnat := ConcreteCategory.congr_hom
        ((L.map (homOfLE hm2r)).naturality (SimplexCategory.δ (0 : Fin 2)).op) e2
      change (L.map (homOfLE hm2r)).app (op ⦋0⦌) ((L.obj m2).δ 0 e2) =
        (L.obj r).δ 0 er at hnat
      rw [← hnat, ← colim_map_trans hr2 (le_max_right r1 r2), htgt,
        colim_map_trans hr2 (le_max_right r1 r2), colim_map_trans hm hm2r]
    exact ⟨r, hmr, π₀.sound (SSet.Edge.mk er hsrc_r htgt_r)⟩
  | refl u =>
    intro m u_m v_m hu hv
    obtain ⟨r, hr, heq⟩ := seqColim_eq_simplex_same L (hu.trans hv.symm)
    exact ⟨r, hr, congrArg π₀.mk heq⟩
  | symm u v _ ih =>
    intro m u_m v_m hu hv
    obtain ⟨r, hr, heq⟩ := ih v_m u_m hv hu
    exact ⟨r, hr, heq.symm⟩
  | trans u w v _ _ ih1 ih2 =>
    intro m u_m v_m hu hv
    obtain ⟨m1, w1, hw1⟩ := seqColim_exists_simplex L w
    let m2 := max m m1
    have hm : m ≤ m2 := le_max_left _ _
    have hm1 : m1 ≤ m2 := le_max_right _ _
    let u2 := (L.map (homOfLE hm)).app (op ⦋0⦌) u_m
    let w2 := (L.map (homOfLE hm1)).app (op ⦋0⦌) w1
    let v2 := (L.map (homOfLE hm)).app (op ⦋0⦌) v_m
    obtain ⟨r1, hr1, heq1⟩ := ih1 u2 w2 (by rw [colim_ι_map, hu]) (by rw [colim_ι_map, hw1])
    obtain ⟨r2, hr2, heq2⟩ := ih2 w2 v2 (by rw [colim_ι_map, hw1]) (by rw [colim_ι_map, hv])
    let r := max r1 r2
    have hmr : m ≤ r := hm.trans (hr1.trans (le_max_left _ _))
    have h1 := congrArg (SSet.mapπ₀ (L.map (homOfLE (le_max_left r1 r2)))) heq1
    have h2 := congrArg (SSet.mapπ₀ (L.map (homOfLE (le_max_right r1 r2)))) heq2
    simp only [mapπ₀_mk, colim_map_trans] at h1 h2
    have h12 := h1.trans h2
    dsimp [u2, v2] at h12
    simp only [colim_map_trans] at h12
    exact ⟨r, hmr, h12⟩

/-- Clean basepoint cast for `PtSimplex` without `Eq.ndrec` headaches. -/
private def ptSimplexCast {K : SSet.{0}} {n : ℕ} {e1 e2 : K _⦋0⦌} (h : e1 = e2)
    (s : K.PtSimplex n e1) : K.PtSimplex n e2 :=
  h ▸ s

private lemma ptSimplexCast_map {K : SSet.{0}} {n : ℕ} {e1 e2 : K _⦋0⦌} (h : e1 = e2)
    (s : K.PtSimplex n e1) : (ptSimplexCast h s).map = s.map := by
  subst h; rfl

private lemma ptSimplex_ext_eq {K : SSet.{0}} {n : ℕ} {e1 e2 : K _⦋0⦌} (h : e1 = e2)
    (s1 : K.PtSimplex n e1) (s2 : K.PtSimplex n e2) (hm : s1.map = s2.map) :
    ptSimplexCast h s1 = s2 := by
  subst h
  cases s1; cases s2
  dsimp [ptSimplexCast] at hm ⊢
  subst hm; rfl

private def kanPiCast {K : SSet.{0}} {n : ℕ} {e1 e2 : K _⦋0⦌} (h : e1 = e2) :
    KanPi n K e1 → KanPi n K e2 :=
  fun x => h ▸ x

private lemma kanPiCast_mk {K : SSet.{0}} {n : ℕ} {e1 e2 : K _⦋0⦌} (h : e1 = e2)
    (s : K.PtSimplex n e1) :
    kanPiCast h (Quot.mk _ s) = Quot.mk _ (ptSimplexCast h s) := by
  subst h; rfl

private lemma kanPiCast_eq_mk {K : SSet.{0}} {n : ℕ} {e1 e2 : K _⦋0⦌} (h : e1 = e2)
    (s1 : K.PtSimplex n e1) (s2 : K.PtSimplex n e2) (hm : s1.map = s2.map) :
    kanPiCast h (Quot.mk _ s1) = Quot.mk _ s2 := by
  subst h
  exact congrArg (Quot.mk _) (ptSimplex_ext_eq rfl s1 s2 hm)

private lemma mapPtSimplex_comp {A B C : SSet.{0}} (f : A ⟶ B) (g : B ⟶ C) {n : ℕ}
    {e : A _⦋0⦌} (s : A.PtSimplex n e) :
    mapPtSimplex g (mapPtSimplex f s) = mapPtSimplex (f ≫ g) s :=
  ptSimplex_ext_eq rfl _ _ (Category.assoc s.map f g)

private lemma mapPtSimplex_id {A : SSet.{0}} {n : ℕ} {e : A _⦋0⦌} (s : A.PtSimplex n e) :
    mapPtSimplex (𝟙 A) s = s :=
  ptSimplex_ext_eq rfl _ _ (Category.comp_id s.map)

private lemma mapKanPi_mk (n : ℕ) {A B : SSet.{0}} (f : A ⟶ B) {e : A _⦋0⦌}
    (s : A.PtSimplex n e) :
    mapKanPi n f e (Quot.mk _ s) = Quot.mk _ (mapPtSimplex f s) := rfl

private lemma mapKanPi_comp (n : ℕ) {A B C : SSet.{0}} (f : A ⟶ B) (g : B ⟶ C)
    (e : A _⦋0⦌) (x : KanPi n A e) :
    mapKanPi n g (f.app (op ⦋0⦌) e) (mapKanPi n f e x) = mapKanPi n (f ≫ g) e x := by
  induction x using Quot.ind with
  | _ s => exact congrArg (Quot.mk _) (mapPtSimplex_comp f g s)

private lemma mapKanPi_id (n : ℕ) {A : SSet.{0}} (e : A _⦋0⦌) (x : KanPi n A e) :
    mapKanPi n (𝟙 A) e x = x := by
  induction x using Quot.ind with
  | _ s => exact congrArg (Quot.mk _) (mapPtSimplex_id s)

private lemma mapKanPi_kanPiCast (n : ℕ) {A B : SSet.{0}} (f : A ⟶ B)
    {e1 e2 : A _⦋0⦌} (h : e1 = e2) (x : KanPi n A e1) :
    mapKanPi n f e2 (kanPiCast h x) =
      kanPiCast (congrArg (f.app (op ⦋0⦌)) h) (mapKanPi n f e1 x) := by
  subst h; rfl

private lemma mapKanPi_congr_hom (n : ℕ) {A B : SSet.{0}} {f g : A ⟶ B} (h : f = g)
    (e : A _⦋0⦌) (x : KanPi n A e) :
    kanPiCast (sset_hom_eq_app h e) (mapKanPi n f e x) = mapKanPi n g e x := by
  subst h; rfl

private lemma ptSimplex_comm_const {K : SSet.{0}} {n : ℕ} {e : K _⦋0⦌}
    (s : K.PtSimplex n e) : (boundary n).ι ≫ s.map = SSet.const e := by
  let e0 : (Subcomplex.ofSimplex e : SSet.{0}) _⦋0⦌ := ⟨e, Subcomplex.mem_ofSimplex_obj e⟩
  exact s.comm.trans (SSet.const_comp e0 (Subcomplex.ofSimplex e).ι)

private lemma lift_ptSimplex (K : ℕ ⥤ SSet.{0}) {n : ℕ} {m0 : ℕ} {e0 : (K.obj m0) _⦋0⦌}
    (s : (colimit K).PtSimplex n ((colimit.ι K m0).app (op ⦋0⦌) e0)) :
    ∃ (r : ℕ) (hr : m0 ≤ r) (sr : (K.obj r).PtSimplex n ((K.map (homOfLE hr)).app (op ⦋0⦌) e0)),
      (mapPtSimplex (colimit.ι K r) sr).map = s.map := by
  obtain ⟨m1, s1, hs1⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit K) s.map
  have hs1' : s1 ≫ colimit.ι K m1 = s.map := hs1
  let m2 := max m0 m1
  have hm0 : m0 ≤ m2 := le_max_left _ _
  have hm1 : m1 ≤ m2 := le_max_right _ _
  let e2 := (K.map (homOfLE hm0)).app (op ⦋0⦌) e0
  let s2 : Δ[n] ⟶ K.obj m2 := s1 ≫ K.map (homOfLE hm1)
  have hcomm_colim : ((boundary n).ι ≫ s2) ≫ (colimit.cocone K).ι.app m2 =
      (SSet.const e2 : (boundary n : SSet.{0}) ⟶ K.obj m2) ≫ (colimit.cocone K).ι.app m2 := by
    change ((boundary n).ι ≫ s1 ≫ K.map (homOfLE hm1)) ≫ colimit.ι K m2 =
      (SSet.const e2 : (boundary n : SSet.{0}) ⟶ K.obj m2) ≫ colimit.ι K m2
    rw [Category.assoc, Category.assoc, colimit.w, hs1', ptSimplex_comm_const s, SSet.const_comp]
    congr 1
    exact (colim_ι_map hm0 e0).symm
  obtain ⟨r, f1, f2, hr⟩ :=
    IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit K)
      ((boundary n).ι ≫ s2) (SSet.const e2) hcomm_colim
  have hf : f2 = f1 := Subsingleton.elim _ _
  subst f2
  have hm2r : m2 ≤ r := leOfHom f1
  have hm0r : m0 ≤ r := hm0.trans hm2r
  let er := (K.map (homOfLE hm0r)).app (op ⦋0⦌) e0
  let sr_map : Δ[n] ⟶ K.obj r := s2 ≫ K.map (homOfLE hm2r)
  have hsr_comm : (boundary n).ι ≫ sr_map =
      SSet.const (⟨er, Subcomplex.mem_ofSimplex_obj er⟩ :
        (Subcomplex.ofSimplex er : SSet.{0}) _⦋0⦌) ≫
        (Subcomplex.ofSimplex er).ι := by
    let er0 : (Subcomplex.ofSimplex er : SSet.{0}) _⦋0⦌ := ⟨er, Subcomplex.mem_ofSimplex_obj er⟩
    refine Eq.trans ?_ (SSet.const_comp er0 (Subcomplex.ofSimplex er).ι).symm
    have hfm : K.map f1 = K.map (homOfLE hm2r) := rfl
    change (boundary n).ι ≫ s2 ≫ K.map (homOfLE hm2r) = SSet.const er
    rw [← hfm, ← Category.assoc, hr, SSet.const_comp]
    congr 1
    exact colim_map_trans hm0 hm2r e0
  let sr : (K.obj r).PtSimplex n er := ⟨sr_map, hsr_comm⟩
  refine ⟨r, hm0r, sr, ?_⟩
  change (s1 ≫ K.map (homOfLE hm1) ≫ K.map (homOfLE hm2r)) ≫ colimit.ι K r = s.map
  rw [Category.assoc, Category.assoc, colimit.w, colimit.w, hs1']

private lemma lift_eqvGen_RelStruct (L : ℕ ⥤ SSet.{0}) {n : ℕ} {m0 : ℕ}
    {e0 : (L.obj m0) _⦋0⦌}
    {u v : (colimit L).PtSimplex n ((colimit.ι L m0).app (op ⦋0⦌) e0)}
    (hrel : Relation.EqvGen
      (fun f g : (colimit L).PtSimplex n ((colimit.ι L m0).app (op ⦋0⦌) e0) =>
        Nonempty (SSet.PtSimplex.RelStruct f g (Fin.last n))) u v) :
    ∀ {m : ℕ} (hm0 : m0 ≤ m)
      (um vm : (L.obj m).PtSimplex n ((L.map (homOfLE hm0)).app (op ⦋0⦌) e0)),
      (mapPtSimplex (colimit.ι L m) um).map = u.map →
      (mapPtSimplex (colimit.ι L m) vm).map = v.map →
      ∃ (r : ℕ) (hm : m ≤ r),
        (Quot.mk _ (mapPtSimplex (L.map (homOfLE hm)) um) :
          KanPi n (L.obj r) ((L.map (homOfLE hm)).app (op ⦋0⦌)
            ((L.map (homOfLE hm0)).app (op ⦋0⦌) e0))) =
        Quot.mk _ (mapPtSimplex (L.map (homOfLE hm)) vm) := by
  induction hrel with
  | rel u v h =>
    intro m hm0 um vm hu hv
    rcases h with ⟨rs⟩
    obtain ⟨m1, r1, hr1⟩ :=
      IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit L) rs.map
    have hr1' : r1 ≫ colimit.ι L m1 = rs.map := hr1
    let m2 := max m m1
    have hm : m ≤ m2 := le_max_left _ _
    have hm1 : m1 ≤ m2 := le_max_right _ _
    let em2 := (L.map (homOfLE hm)).app (op ⦋0⦌) ((L.map (homOfLE hm0)).app (op ⦋0⦌) e0)
    let um2 := mapPtSimplex (L.map (homOfLE hm)) um
    let vm2 := mapPtSimplex (L.map (homOfLE hm)) vm
    let rm2 : Δ[n + 1] ⟶ L.obj m2 := r1 ≫ L.map (homOfLE hm1)
    have hface : ∀ j : Fin (n + 2),
        ∃ (rj : ℕ) (hrj : m2 ≤ rj),
          (if j = (Fin.last n).castSucc then
            stdSimplex.δ j ≫ rm2 ≫ L.map (homOfLE hrj) = um2.map ≫ L.map (homOfLE hrj)
          else if j = (Fin.last n).succ then
            stdSimplex.δ j ≫ rm2 ≫ L.map (homOfLE hrj) = vm2.map ≫ L.map (homOfLE hrj)
          else
            stdSimplex.δ j ≫ rm2 ≫ L.map (homOfLE hrj) =
              (SSet.const em2 : Δ[n] ⟶ L.obj m2) ≫ L.map (homOfLE hrj)) := by
      intro j
      by_cases hj1 : j = (Fin.last n).castSucc
      · subst hj1
        have heq : (stdSimplex.δ (Fin.last n).castSucc ≫ rm2) ≫ (colimit.cocone L).ι.app m2 =
            um2.map ≫ (colimit.cocone L).ι.app m2 := by
          change (stdSimplex.δ (Fin.last n).castSucc ≫ r1 ≫ L.map (homOfLE hm1)) ≫ colimit.ι L m2 =
            (um.map ≫ L.map (homOfLE hm)) ≫ colimit.ι L m2
          rw [Category.assoc, Category.assoc, colimit.w, hr1', rs.δ_castSucc_map,
            Category.assoc, colimit.w, ← hu]
          rfl
        obtain ⟨rj, f1, f2, hfj⟩ :=
          IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit L) _ _ heq
        have hf : f2 = f1 := Subsingleton.elim _ _
        subst f2
        refine ⟨rj, leOfHom f1, ?_⟩
        simp only [ite_true]
        change stdSimplex.δ (Fin.last n).castSucc ≫ rm2 ≫ L.map f1 = um2.map ≫ L.map f1
        rw [← Category.assoc, hfj]
      · by_cases hj2 : j = (Fin.last n).succ
        · subst hj2
          have heq : (stdSimplex.δ (Fin.last n).succ ≫ rm2) ≫ (colimit.cocone L).ι.app m2 =
              vm2.map ≫ (colimit.cocone L).ι.app m2 := by
            change (stdSimplex.δ (Fin.last n).succ ≫ r1 ≫ L.map (homOfLE hm1)) ≫ colimit.ι L m2 =
              (vm.map ≫ L.map (homOfLE hm)) ≫ colimit.ι L m2
            rw [Category.assoc, Category.assoc, colimit.w, hr1', rs.δ_succ_map,
              Category.assoc, colimit.w, ← hv]
            rfl
          obtain ⟨rj, f1, f2, hfj⟩ :=
            IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit L) _ _ heq
          have hf : f2 = f1 := Subsingleton.elim _ _
          subst f2
          refine ⟨rj, leOfHom f1, ?_⟩
          simp only [hj1, ite_false, ite_true]
          change stdSimplex.δ (Fin.last n).succ ≫ rm2 ≫ L.map f1 = vm2.map ≫ L.map f1
          rw [← Category.assoc, hfj]
        · have hjlt : j < (Fin.last n).castSucc := by
            have hle : j ≤ (Fin.last n).succ := Fin.le_last j
            have hlt1 : j < (Fin.last n).succ := lt_of_le_of_ne hle hj2
            exact lt_of_le_of_ne (Fin.le_castSucc_iff.mpr hlt1) hj1
          have heq : (stdSimplex.δ j ≫ rm2) ≫ (colimit.cocone L).ι.app m2 =
              (SSet.const em2 : Δ[n] ⟶ L.obj m2) ≫ (colimit.cocone L).ι.app m2 := by
            change (stdSimplex.δ j ≫ r1 ≫ L.map (homOfLE hm1)) ≫ colimit.ι L m2 =
              (SSet.const em2 : Δ[n] ⟶ L.obj m2) ≫ colimit.ι L m2
            rw [Category.assoc, Category.assoc, colimit.w, hr1', rs.δ_map_of_lt j hjlt,
              SSet.const_comp]
            congr 1
            exact ((colim_ι_map hm _).trans (colim_ι_map hm0 e0)).symm
          obtain ⟨rj, f1, f2, hfj⟩ :=
            IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit L) _ _ heq
          have hf : f2 = f1 := Subsingleton.elim _ _
          subst f2
          refine ⟨rj, leOfHom f1, ?_⟩
          simp only [hj1, hj2, ite_false]
          change stdSimplex.δ j ≫ rm2 ≫ L.map f1 =
            (SSet.const em2 : Δ[n] ⟶ L.obj m2) ≫ L.map f1
          rw [← Category.assoc, hfj]
    choose rj hrj hfj using hface
    let r := max m2 (Finset.univ.sup rj)
    have hm2r : m2 ≤ r := le_max_left _ _
    have hmr : m ≤ r := hm.trans hm2r
    have hrj_le : ∀ j : Fin (n + 2), rj j ≤ r :=
      fun j => (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
    let rr_map : Δ[n + 1] ⟶ L.obj r := rm2 ≫ L.map (homOfLE hm2r)
    have hpush : ∀ (j : Fin (n + 2)),
        L.map (homOfLE (hrj j)) ≫ L.map (homOfLE (hrj_le j)) = L.map (homOfLE hm2r) := by
      intro j; rw [← L.map_comp]; rfl
    have hpush_m : L.map (homOfLE hm) ≫ L.map (homOfLE hm2r) = L.map (homOfLE hmr) := by
      rw [← L.map_comp]; rfl
    have hrel_r : SSet.PtSimplex.RelStruct
        (mapPtSimplex (L.map (homOfLE hmr)) um)
        (mapPtSimplex (L.map (homOfLE hmr)) vm) (Fin.last n) :=
      { map := rr_map
        δ_castSucc_map := by
          have h := hfj (Fin.last n).castSucc
          simp only [ite_true] at h
          have h' := congrArg (· ≫ L.map (homOfLE (hrj_le (Fin.last n).castSucc))) h
          simp only [Category.assoc, hpush] at h'
          change stdSimplex.δ (Fin.last n).castSucc ≫ rm2 ≫ L.map (homOfLE hm2r) =
            um.map ≫ L.map (homOfLE hmr)
          rw [h']
          change (um.map ≫ L.map (homOfLE hm)) ≫ L.map (homOfLE hm2r) = _
          rw [Category.assoc, hpush_m]
        δ_succ_map := by
          have h := hfj (Fin.last n).succ
          have hne : (Fin.last n).succ ≠ (Fin.last n).castSucc := by
            intro hc; have := congrArg Fin.val hc; simp at this
          simp only [hne, ite_false, ite_true] at h
          have h' := congrArg (· ≫ L.map (homOfLE (hrj_le (Fin.last n).succ))) h
          simp only [Category.assoc, hpush] at h'
          change stdSimplex.δ (Fin.last n).succ ≫ rm2 ≫ L.map (homOfLE hm2r) =
            vm.map ≫ L.map (homOfLE hmr)
          rw [h']
          change (vm.map ≫ L.map (homOfLE hm)) ≫ L.map (homOfLE hm2r) = _
          rw [Category.assoc, hpush_m]
        δ_map_of_lt := by
          intro j hj
          have hne1 : j ≠ (Fin.last n).castSucc := ne_of_lt hj
          have hne2 : j ≠ (Fin.last n).succ :=
            ne_of_lt (lt_trans hj Fin.castSucc_lt_succ)
          have h := hfj j
          simp only [hne1, hne2, ite_false] at h
          have h' := congrArg (· ≫ L.map (homOfLE (hrj_le j))) h
          simp only [Category.assoc, hpush, SSet.const_comp] at h'
          change stdSimplex.δ j ≫ rm2 ≫ L.map (homOfLE hm2r) =
            SSet.const ((L.map (homOfLE hmr)).app (op ⦋0⦌) _)
          rw [h']
          congr 1
          exact (colim_map_trans (hrj j) (hrj_le j) em2).trans (colim_map_trans hm hm2r _)
        δ_map_of_gt := by
          intro j hj
          exact absurd hj (not_lt_of_ge (Fin.le_last j)) }
    exact ⟨r, hmr, Quot.sound ⟨hrel_r⟩⟩
  | refl u =>
    intro m hm0 um vm hu hv
    have heq : um.map ≫ (colimit.cocone L).ι.app m = vm.map ≫ (colimit.cocone L).ι.app m :=
      hu.trans hv.symm
    obtain ⟨r, f1, f2, hr⟩ :=
      IsFinitelyPresentable.exists_eq_of_isColimit (colimit.isColimit L) um.map vm.map heq
    have hf : f2 = f1 := Subsingleton.elim _ _
    subst f2
    refine ⟨r, leOfHom f1, congrArg (Quot.mk _) ?_⟩
    exact ptSimplex_ext_eq rfl _ _ hr
  | symm u v _ ih =>
    intro m hm0 um vm hu hv
    obtain ⟨r, hr, heq⟩ := ih hm0 vm um hv hu
    exact ⟨r, hr, heq.symm⟩
  | trans u w v _ _ ih1 ih2 =>
    intro m hm0 um vm hu hv
    obtain ⟨m1, hm01, w1, hw1_map⟩ := lift_ptSimplex L w
    let m2 := max m m1
    have hm : m ≤ m2 := le_max_left _ _
    have hm1 : m1 ≤ m2 := le_max_right _ _
    have hm02 : m0 ≤ m2 := hm0.trans hm
    let um2 := ptSimplexCast (colim_map_trans hm0 hm e0) (mapPtSimplex (L.map (homOfLE hm)) um)
    let wm2 := ptSimplexCast (colim_map_trans hm01 hm1 e0) (mapPtSimplex (L.map (homOfLE hm1)) w1)
    let vm2 := ptSimplexCast (colim_map_trans hm0 hm e0) (mapPtSimplex (L.map (homOfLE hm)) vm)
    have hum2 : (mapPtSimplex (colimit.ι L m2) um2).map = u.map := by
      change um2.map ≫ colimit.ι L m2 = u.map
      rw [ptSimplexCast_map]; change (um.map ≫ L.map (homOfLE hm)) ≫ colimit.ι L m2 = u.map
      rw [Category.assoc, colimit.w, ← hu]; rfl
    have hwm2 : (mapPtSimplex (colimit.ι L m2) wm2).map = w.map := by
      change wm2.map ≫ colimit.ι L m2 = w.map
      rw [ptSimplexCast_map]; change (w1.map ≫ L.map (homOfLE hm1)) ≫ colimit.ι L m2 = w.map
      rw [Category.assoc, colimit.w, ← hw1_map]; rfl
    have hvm2 : (mapPtSimplex (colimit.ι L m2) vm2).map = v.map := by
      change vm2.map ≫ colimit.ι L m2 = v.map
      rw [ptSimplexCast_map]; change (vm.map ≫ L.map (homOfLE hm)) ≫ colimit.ι L m2 = v.map
      rw [Category.assoc, colimit.w, ← hv]; rfl
    obtain ⟨r1, hr1, heq1⟩ := ih1 hm02 um2 wm2 hum2 hwm2
    obtain ⟨r2, hr2, heq2⟩ := ih2 hm02 wm2 vm2 hwm2 hvm2
    let r := max r1 r2
    have h1 := congrArg (mapKanPi n (L.map (homOfLE (le_max_left r1 r2))) _) heq1
    have h2 := congrArg (mapKanPi n (L.map (homOfLE (le_max_right r1 r2))) _) heq2
    simp only [mapKanPi_mk, mapPtSimplex_comp] at h1 h2
    have hm2r : m2 ≤ r := hr1.trans (le_max_left _ _)
    have hmr : m ≤ r := hm.trans hm2r
    have h1' : L.map (homOfLE hr1) ≫ L.map (homOfLE (le_max_left r1 r2)) =
        L.map (homOfLE hm2r) := by rw [← L.map_comp]; rfl
    have h2' : L.map (homOfLE hr2) ≫ L.map (homOfLE (le_max_right r1 r2)) =
        L.map (homOfLE hm2r) := by rw [← L.map_comp]; rfl
    have h1c := congrArg (kanPiCast (sset_hom_eq_app h1' _)) h1
    have h2c := congrArg (kanPiCast (sset_hom_eq_app h2' _)) h2
    have heq_r : (Quot.mk _ (mapPtSimplex (L.map (homOfLE hm2r)) um2) :
        KanPi n (L.obj r) ((L.map (homOfLE hm2r)).app (op ⦋0⦌)
          ((L.map (homOfLE hm02)).app (op ⦋0⦌) e0))) =
        Quot.mk _ (mapPtSimplex (L.map (homOfLE hm2r)) vm2) := by
      have hu_eq := kanPiCast_eq_mk (sset_hom_eq_app h1' _)
        (mapPtSimplex (L.map (homOfLE hr1) ≫ L.map (homOfLE (le_max_left r1 r2))) um2)
        (mapPtSimplex (L.map (homOfLE hm2r)) um2) (by simp [mapPtSimplex, h1'])
      have hw1_eq := kanPiCast_eq_mk (sset_hom_eq_app h1' _)
        (mapPtSimplex (L.map (homOfLE hr1) ≫ L.map (homOfLE (le_max_left r1 r2))) wm2)
        (mapPtSimplex (L.map (homOfLE hm2r)) wm2) (by simp [mapPtSimplex, h1'])
      have hw2_eq := kanPiCast_eq_mk (sset_hom_eq_app h2' _)
        (mapPtSimplex (L.map (homOfLE hr2) ≫ L.map (homOfLE (le_max_right r1 r2))) wm2)
        (mapPtSimplex (L.map (homOfLE hm2r)) wm2) (by simp [mapPtSimplex, h2'])
      have hv_eq := kanPiCast_eq_mk (sset_hom_eq_app h2' _)
        (mapPtSimplex (L.map (homOfLE hr2) ≫ L.map (homOfLE (le_max_right r1 r2))) vm2)
        (mapPtSimplex (L.map (homOfLE hm2r)) vm2) (by simp [mapPtSimplex, h2'])
      exact (hu_eq.symm.trans (h1c.trans hw1_eq)).trans (hw2_eq.symm.trans (h2c.trans hv_eq))
    refine ⟨r, hmr, ?_⟩
    have hbase : (L.map (homOfLE hm2r)).app (op ⦋0⦌) ((L.map (homOfLE hm02)).app (op ⦋0⦌) e0) =
        (L.map (homOfLE hmr)).app (op ⦋0⦌) ((L.map (homOfLE hm0)).app (op ⦋0⦌) e0) := by
      rw [colim_map_trans hm02 hm2r, colim_map_trans hm0 hmr]
    have hres := congrArg (kanPiCast hbase) heq_r
    simp only [kanPiCast_mk] at hres
    have hcomp_m : L.map (homOfLE hm) ≫ L.map (homOfLE hm2r) = L.map (homOfLE hmr) := by
      rw [← L.map_comp]; rfl
    have hcu : ptSimplexCast hbase (mapPtSimplex (L.map (homOfLE hm2r)) um2) =
        mapPtSimplex (L.map (homOfLE hmr)) um :=
      ptSimplex_ext_eq _ _ _ (by
        change um2.map ≫ L.map (homOfLE hm2r) = um.map ≫ L.map (homOfLE hmr)
        rw [ptSimplexCast_map]; change (um.map ≫ L.map (homOfLE hm)) ≫ _ = _
        rw [Category.assoc, hcomp_m])
    have hcv : ptSimplexCast hbase (mapPtSimplex (L.map (homOfLE hm2r)) vm2) =
        mapPtSimplex (L.map (homOfLE hmr)) vm :=
      ptSimplex_ext_eq _ _ _ (by
        change vm2.map ≫ L.map (homOfLE hm2r) = vm.map ≫ L.map (homOfLE hmr)
        rw [ptSimplexCast_map]; change (vm.map ≫ L.map (homOfLE hm)) ≫ _ = _
        rw [Category.assoc, hcomp_m])
    rw [hcu, hcv] at hres
    exact hres

private lemma isWeakHomotopyEquiv_colimMap {K L : ℕ ⥤ SSet.{0}} (φ : K ⟶ L)
    (hφ : ∀ m : ℕ, IsWeakHomotopyEquiv (φ.app m)) :
    IsWeakHomotopyEquiv (Limits.colimMap φ) := by
  constructor
  · -- π₀ bijective
    constructor
    · intro x1 x2 hx
      refine π₀.rec (motive := fun x1 =>
        SSet.mapπ₀ (colimMap φ) x1 = SSet.mapπ₀ (colimMap φ) x2 → x1 = x2)
        (fun u => ?_) x1 hx
      refine π₀.rec (motive := fun x2 =>
        SSet.mapπ₀ (colimMap φ) (π₀.mk u) = SSet.mapπ₀ (colimMap φ) x2 → π₀.mk u = x2)
        (fun v => ?_) x2
      intro hx
      obtain ⟨m1, u1, hu1⟩ := seqColim_exists_simplex K u
      obtain ⟨m2, v2, hv2⟩ := seqColim_exists_simplex K v
      let m := max m1 m2
      let um := (K.map (homOfLE (le_max_left m1 m2))).app (op ⦋0⦌) u1
      let vm := (K.map (homOfLE (le_max_right m1 m2))).app (op ⦋0⦌) v2
      have hum : (colimit.ι K m).app (op ⦋0⦌) um = u := by rw [colim_ι_map, hu1]
      have hvm : (colimit.ι K m).app (op ⦋0⦌) vm = v := by rw [colim_ι_map, hv2]
      simp only [mapπ₀_mk, π₀.mk_eq_mk_iff] at hx
      have hfu : (colimit.ι L m).app (op ⦋0⦌) ((φ.app m).app (op ⦋0⦌) um) =
          (colimMap φ).app (op ⦋0⦌) u := by
        rw [← hum]
        exact (sset_hom_eq_app (ι_colimMap φ m) um).symm
      have hfv : (colimit.ι L m).app (op ⦋0⦌) ((φ.app m).app (op ⦋0⦌) vm) =
          (colimMap φ).app (op ⦋0⦌) v := by
        rw [← hvm]
        exact (sset_hom_eq_app (ι_colimMap φ m) vm).symm
      obtain ⟨r, hr, heqL⟩ := lift_eqvGen_π₀Rel L hx _ _ hfu hfv
      have hnat_u : (L.map (homOfLE hr)).app (op ⦋0⦌) ((φ.app m).app (op ⦋0⦌) um) =
          (φ.app r).app (op ⦋0⦌) ((K.map (homOfLE hr)).app (op ⦋0⦌) um) :=
        (sset_hom_eq_app (φ.naturality (homOfLE hr)) um).symm
      have hnat_v : (L.map (homOfLE hr)).app (op ⦋0⦌) ((φ.app m).app (op ⦋0⦌) vm) =
          (φ.app r).app (op ⦋0⦌) ((K.map (homOfLE hr)).app (op ⦋0⦌) vm) :=
        (sset_hom_eq_app (φ.naturality (homOfLE hr)) vm).symm
      rw [hnat_u, hnat_v, ← mapπ₀_mk (φ.app r), ← mapπ₀_mk (φ.app r)] at heqL
      have heqK := (hφ r).1.1 heqL
      have hpush := congrArg (SSet.mapπ₀ (colimit.ι K r)) heqK
      simp only [mapπ₀_mk, colim_ι_map, hum, hvm] at hpush
      exact hpush
    · intro y
      refine π₀.rec (motive := fun y => ∃ x, SSet.mapπ₀ (colimMap φ) x = y) (fun v => ?_) y
      obtain ⟨m, vm, hvm⟩ := seqColim_exists_simplex L v
      obtain ⟨xm, hxm⟩ := (hφ m).1.2 (π₀.mk vm)
      refine ⟨SSet.mapπ₀ (colimit.ι K m) xm, ?_⟩
      rw [← mapπ₀_comp_apply, ι_colimMap, mapπ₀_comp_apply, hxm, mapπ₀_mk, hvm]
  · -- KanPi (n + 1) bijective
    intro n e
    obtain ⟨m0, e0, he0⟩ := seqColim_exists_simplex K e
    subst he0
    constructor
    · intro x1 x2 hx
      induction x1 using Quot.ind with
      | _ u =>
        induction x2 using Quot.ind with
        | _ v =>
          obtain ⟨m1, hm01, u1, hu1_map⟩ := lift_ptSimplex K u
          obtain ⟨m2, hm02, v2, hv2_map⟩ := lift_ptSimplex K v
          let m := max m1 m2
          have hm1 : m1 ≤ m := le_max_left _ _
          have hm2 : m2 ≤ m := le_max_right _ _
          have hm0 : m0 ≤ m := hm01.trans hm1
          let um := ptSimplexCast (colim_map_trans hm01 hm1 e0)
            (mapPtSimplex (K.map (homOfLE hm1)) u1)
          let vm := ptSimplexCast (colim_map_trans hm02 hm2 e0)
            (mapPtSimplex (K.map (homOfLE hm2)) v2)
          have hum_map : (mapPtSimplex (colimit.ι K m) um).map = u.map := by
            change um.map ≫ colimit.ι K m = u.map
            rw [ptSimplexCast_map]; change (u1.map ≫ K.map (homOfLE hm1)) ≫ colimit.ι K m = u.map
            rw [Category.assoc, colimit.w, ← hu1_map]; rfl
          have hvm_map : (mapPtSimplex (colimit.ι K m) vm).map = v.map := by
            change vm.map ≫ colimit.ι K m = v.map
            rw [ptSimplexCast_map]; change (v2.map ≫ K.map (homOfLE hm2)) ≫ colimit.ι K m = v.map
            rw [Category.assoc, colimit.w, ← hv2_map]; rfl
          have hφe0 : (colimit.ι L m0).app (op ⦋0⦌) ((φ.app m0).app (op ⦋0⦌) e0) =
              (colimMap φ).app (op ⦋0⦌) ((colimit.ι K m0).app (op ⦋0⦌) e0) :=
            (sset_hom_eq_app (ι_colimMap φ m0) e0).symm
          have hφem : (φ.app m).app (op ⦋0⦌) ((K.map (homOfLE hm0)).app (op ⦋0⦌) e0) =
              (L.map (homOfLE hm0)).app (op ⦋0⦌) ((φ.app m0).app (op ⦋0⦌) e0) :=
            sset_hom_eq_app (φ.naturality (homOfLE hm0)) e0
          let fum := ptSimplexCast hφem (mapPtSimplex (φ.app m) um)
          let fvm := ptSimplexCast hφem (mapPtSimplex (φ.app m) vm)
          have hfum_map : (mapPtSimplex (colimit.ι L m) fum).map =
              (ptSimplexCast hφe0.symm (mapPtSimplex (colimMap φ) u)).map := by
            rw [ptSimplexCast_map]
            change fum.map ≫ colimit.ι L m = u.map ≫ colimMap φ
            rw [ptSimplexCast_map]
            change (um.map ≫ φ.app m) ≫ colimit.ι L m = u.map ≫ colimMap φ
            rw [Category.assoc, ← ι_colimMap φ m, ← Category.assoc, ← hum_map]; rfl
          have hfvm_map : (mapPtSimplex (colimit.ι L m) fvm).map =
              (ptSimplexCast hφe0.symm (mapPtSimplex (colimMap φ) v)).map := by
            rw [ptSimplexCast_map]
            change fvm.map ≫ colimit.ι L m = v.map ≫ colimMap φ
            rw [ptSimplexCast_map]
            change (vm.map ≫ φ.app m) ≫ colimit.ι L m = v.map ≫ colimMap φ
            rw [Category.assoc, ← ι_colimMap φ m, ← Category.assoc, ← hvm_map]; rfl
          have hxc := congrArg (kanPiCast hφe0.symm) hx
          simp only [mapKanPi_mk, kanPiCast_mk] at hxc
          have hx' := Quot.eq.mp hxc
          obtain ⟨r, hr, heqL⟩ := lift_eqvGen_RelStruct L hx' hm0 fum fvm hfum_map hfvm_map
          have hφer : (L.map (homOfLE hr)).app (op ⦋0⦌)
              ((L.map (homOfLE hm0)).app (op ⦋0⦌) ((φ.app m0).app (op ⦋0⦌) e0)) =
              (φ.app r).app (op ⦋0⦌)
                ((K.map (homOfLE hr)).app (op ⦋0⦌) ((K.map (homOfLE hm0)).app (op ⦋0⦌) e0)) := by
            rw [← hφem]
            exact (sset_hom_eq_app (φ.naturality (homOfLE hr)) _).symm
          have heqLc := congrArg (kanPiCast hφer) heqL
          simp only [kanPiCast_mk] at heqLc
          have hcuL : ptSimplexCast hφer (mapPtSimplex (L.map (homOfLE hr)) fum) =
              mapPtSimplex (φ.app r) (mapPtSimplex (K.map (homOfLE hr)) um) :=
            ptSimplex_ext_eq _ _ _ (by
              change fum.map ≫ L.map (homOfLE hr) = (um.map ≫ K.map (homOfLE hr)) ≫ φ.app r
              rw [ptSimplexCast_map]; change (um.map ≫ φ.app m) ≫ L.map (homOfLE hr) = _
              rw [Category.assoc, ← φ.naturality (homOfLE hr), ← Category.assoc])
          have hcvL : ptSimplexCast hφer (mapPtSimplex (L.map (homOfLE hr)) fvm) =
              mapPtSimplex (φ.app r) (mapPtSimplex (K.map (homOfLE hr)) vm) :=
            ptSimplex_ext_eq _ _ _ (by
              change fvm.map ≫ L.map (homOfLE hr) = (vm.map ≫ K.map (homOfLE hr)) ≫ φ.app r
              rw [ptSimplexCast_map]; change (vm.map ≫ φ.app m) ≫ L.map (homOfLE hr) = _
              rw [Category.assoc, ← φ.naturality (homOfLE hr), ← Category.assoc])
          rw [hcuL, hcvL, ← mapKanPi_mk (n + 1) (φ.app r), ← mapKanPi_mk (n + 1) (φ.app r)] at heqLc
          have heqK := ((hφ r).2 n _).1 heqLc
          have hpush := congrArg (mapKanPi (n + 1) (colimit.ι K r) _) heqK
          simp only [mapKanPi_mk, mapPtSimplex_comp] at hpush
          have hbaseK : (K.map (homOfLE hr) ≫ colimit.ι K r).app (op ⦋0⦌)
              ((K.map (homOfLE hm0)).app (op ⦋0⦌) e0) =
              (colimit.ι K m0).app (op ⦋0⦌) e0 :=
            (colim_ι_map hr _).trans (colim_ι_map hm0 e0)
          have hpushc := congrArg (kanPiCast hbaseK) hpush
          have hcuK := kanPiCast_eq_mk hbaseK
            (mapPtSimplex (K.map (homOfLE hr) ≫ colimit.ι K r) um) u
            (by change um.map ≫ K.map (homOfLE hr) ≫ colimit.ι K r = u.map
                rw [colimit.w, ← hum_map]; rfl)
          have hcvK := kanPiCast_eq_mk hbaseK
            (mapPtSimplex (K.map (homOfLE hr) ≫ colimit.ι K r) vm) v
            (by change vm.map ≫ K.map (homOfLE hr) ≫ colimit.ι K r = v.map
                rw [colimit.w, ← hvm_map]; rfl)
          exact hcuK.symm.trans (hpushc.trans hcvK)
    · intro y
      induction y using Quot.ind with
      | _ g =>
        have hφe0 : (colimit.ι L m0).app (op ⦋0⦌) ((φ.app m0).app (op ⦋0⦌) e0) =
            (colimMap φ).app (op ⦋0⦌) ((colimit.ι K m0).app (op ⦋0⦌) e0) :=
          (sset_hom_eq_app (ι_colimMap φ m0) e0).symm
        let g' := ptSimplexCast hφe0.symm g
        obtain ⟨r, hr, gr, hgr_map⟩ := lift_ptSimplex L g'
        have hφer : (L.map (homOfLE hr)).app (op ⦋0⦌) ((φ.app m0).app (op ⦋0⦌) e0) =
            (φ.app r).app (op ⦋0⦌) ((K.map (homOfLE hr)).app (op ⦋0⦌) e0) :=
          (sset_hom_eq_app (φ.naturality (homOfLE hr)) e0).symm
        let gr' := ptSimplexCast hφer gr
        obtain ⟨xr, hxr⟩ := ((hφ r).2 n _).2 (Quot.mk _ gr')
        refine ⟨kanPiCast (colim_ι_map hr e0) (mapKanPi (n + 1) (colimit.ι K r) _ xr), ?_⟩
        rw [mapKanPi_kanPiCast, mapKanPi_comp]
        induction xr using Quot.ind with
        | _ fr =>
          have hpush := congrArg (mapKanPi (n + 1) (colimit.ι L r) _) hxr
          simp only [mapKanPi_mk, mapPtSimplex_comp] at hpush
          have hcomp_eq : colimit.ι K r ≫ colimMap φ = φ.app r ≫ colimit.ι L r :=
            ι_colimMap φ r
          have hbase : (colimit.ι L r).app (op ⦋0⦌)
              ((φ.app r).app (op ⦋0⦌) ((K.map (homOfLE hr)).app (op ⦋0⦌) e0)) =
              (colimMap φ).app (op ⦋0⦌) ((colimit.ι K m0).app (op ⦋0⦌) e0) := by
            rw [← hφer, colim_ι_map, hφe0]
          have hpushc := congrArg (kanPiCast hbase) hpush
          have hfr_map_eq : (mapPtSimplex (colimit.ι K r ≫ colimMap φ) fr).map =
              (ptSimplexCast hbase (mapPtSimplex (φ.app r ≫ colimit.ι L r) fr)).map :=
            Eq.trans (congrArg (fr.map ≫ ·) hcomp_eq)
              (ptSimplexCast_map hbase (mapPtSimplex (φ.app r ≫ colimit.ι L r) fr)).symm
          have hfr_eq := kanPiCast_eq_mk
            (congrArg ((colimMap φ).app (op ⦋0⦌)) (colim_ι_map hr e0))
            (mapPtSimplex (colimit.ι K r ≫ colimMap φ) fr)
            (ptSimplexCast hbase (mapPtSimplex (φ.app r ≫ colimit.ι L r) fr))
            hfr_map_eq
          have hfr_eq2 := kanPiCast_eq_mk hbase
            (mapPtSimplex (φ.app r ≫ colimit.ι L r) fr)
            (ptSimplexCast hbase (mapPtSimplex (φ.app r ≫ colimit.ι L r) fr))
            (ptSimplexCast_map hbase _).symm
          have hgr_eq := kanPiCast_eq_mk hbase (mapPtSimplex (colimit.ι L r) gr') g
            (by
              change gr'.map ≫ colimit.ι L r = g.map
              rw [ptSimplexCast_map]
              have h1 := hgr_map
              rw [ptSimplexCast_map] at h1
              exact h1)
          change kanPiCast _ (Quot.mk _ (mapPtSimplex (colimit.ι K r ≫ colimMap φ) fr)) =
            Quot.mk _ g
          exact hfr_eq.trans (hfr_eq2.symm.trans (hpushc.trans hgr_eq))

private lemma mapKanPi_iso_bijective {A B : SSet.{0}} (e : A ≅ B) (n : ℕ) (a : A _⦋0⦌) :
    Function.Bijective (mapKanPi n e.hom a) := by
  have hba : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a :=
    sset_hom_eq_app e.hom_inv_id a
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y => kanPiCast hba (mapKanPi n e.inv (e.hom.app (op ⦋0⦌) a) y), ?_, ?_⟩
  · intro x
    dsimp only
    rw [mapKanPi_comp]
    have h2 := mapKanPi_congr_hom n e.hom_inv_id a x
    rw [mapKanPi_id] at h2
    exact h2
  · intro y
    dsimp only
    rw [mapKanPi_kanPiCast, mapKanPi_comp]
    have h1 := mapKanPi_congr_hom n e.inv_hom_id (e.hom.app (op ⦋0⦌) a) y
    rw [mapKanPi_id] at h1
    exact h1

private lemma isWeakHomotopyEquiv_of_iso {K₁ K₂ L₁ L₂ : SSet.{0}}
    (eK : K₁ ≅ K₂) (eL : L₁ ≅ L₂) {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂}
    (hcomm : eK.hom ≫ φ₂ = φ₁ ≫ eL.hom) (hφ₁ : IsWeakHomotopyEquiv φ₁) :
    IsWeakHomotopyEquiv φ₂ := by
  have hφ₂ : φ₂ = eK.inv ≫ φ₁ ≫ eL.hom := by
    rw [← hcomm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  subst hφ₂
  constructor
  · have hcomp : SSet.mapπ₀ (eK.inv ≫ φ₁ ≫ eL.hom) =
        SSet.mapπ₀ eL.hom ∘ SSet.mapπ₀ φ₁ ∘ SSet.mapπ₀ eK.inv := by
      funext x; simp [mapπ₀_comp_apply]
    rw [hcomp]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp hφ₁.1 ?_)
    · exact Function.bijective_iff_has_inverse.mpr ⟨SSet.mapπ₀ eL.inv,
        fun x => by rw [← mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply],
        fun x => by rw [← mapπ₀_comp_apply, Iso.inv_hom_id, mapπ₀_id_apply]⟩
    · exact Function.bijective_iff_has_inverse.mpr ⟨SSet.mapπ₀ eK.hom,
        fun x => by rw [← mapπ₀_comp_apply, Iso.inv_hom_id, mapπ₀_id_apply],
        fun x => by rw [← mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply]⟩
  · intro n e
    have hcomp : mapKanPi (n + 1) (eK.inv ≫ φ₁ ≫ eL.hom) e =
        mapKanPi (n + 1) eL.hom _ ∘ mapKanPi (n + 1) φ₁ _ ∘ mapKanPi (n + 1) eK.inv e := by
      funext x
      simp only [Function.comp_apply]
      rw [mapKanPi_comp, mapKanPi_comp]
    rw [hcomp]
    exact (mapKanPi_iso_bijective eL (n + 1) _).comp
      ((hφ₁.2 n _).comp (mapKanPi_iso_bijective eK.symm (n + 1) e))

/-! ### Helper lemmas for `shiftedHomRDiagram` (zero `by` inside `def`!) -/

private lemma shiftedHomR_map_face (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) {k1 k2 : ℕ} (f : k1 ⟶ k2) (Δ : SimplexCategoryᵒᵖ)
    (σ : RightMappingSimplex (C_diag.obj (m0 + k1))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) b0) Δ.unop.len) :
    (C_diag.obj (m0 + k2)).δ (Fin.last (Δ.unop.len + 1))
        ((C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))).app
          (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (C_diag.obj (m0 + k2)).map (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op
        ((C_diag.map (homOfLE (Nat.le_add_right m0 k2))).app (op ⦋0⦌) a0) := by
  let g := C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))
  have h1 := ((rightMappingSpaceMap g _ _).app Δ σ).2.1
  have ha : g.app (op ⦋0⦌)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) a0) =
      (C_diag.map (homOfLE (Nat.le_add_right m0 k2))).app (op ⦋0⦌) a0 :=
    colim_map_trans (Nat.le_add_right m0 k1) (Nat.add_le_add_left (leOfHom f) m0) a0
  rw [← ha]; exact h1

private lemma shiftedHomR_map_last (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) {k1 k2 : ℕ} (f : k1 ⟶ k2) (Δ : SimplexCategoryᵒᵖ)
    (σ : RightMappingSimplex (C_diag.obj (m0 + k1))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) b0) Δ.unop.len) :
    (C_diag.obj (m0 + k2)).map
        (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op
        ((C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))).app
          (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (C_diag.map (homOfLE (Nat.le_add_right m0 k2))).app (op ⦋0⦌) b0 := by
  let g := C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))
  have h1 := ((rightMappingSpaceMap g _ _).app Δ σ).2.2
  have hb : g.app (op ⦋0⦌)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) b0) =
      (C_diag.map (homOfLE (Nat.le_add_right m0 k2))).app (op ⦋0⦌) b0 :=
    colim_map_trans (Nat.le_add_right m0 k1) (Nat.add_le_add_left (leOfHom f) m0) b0
  rw [← hb]; exact h1

private def shiftedHomRMapObj (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) {k1 k2 : ℕ} (f : k1 ⟶ k2) :
    RightMappingSpace (C_diag.obj (m0 + k1))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k1))).app (op ⦋0⦌) b0) ⟶
    RightMappingSpace (C_diag.obj (m0 + k2))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k2))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k2))).app (op ⦋0⦌) b0) where
  app Δ :=
    ↾(fun (σ : RightMappingSimplex _ _ _ Δ.unop.len) =>
      (⟨(C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))).app
          (op ⦋Δ.unop.len + 1⦌) σ.1,
        ⟨shiftedHomR_map_face C_diag m0 a0 b0 f Δ σ,
         shiftedHomR_map_last C_diag m0 a0 b0 f Δ σ⟩⟩ :
        RightMappingSimplex _ _ _ Δ.unop.len))
  naturality Δ1 Δ2 h :=
    congrArg TypeCat.ofHom (funext (fun (σ : RightMappingSimplex _ _ _ Δ1.unop.len) =>
      Subtype.ext (show (C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))).app
          (op ⦋Δ2.unop.len + 1⦌) ((C_diag.obj (m0 + k1)).map (extendLast h.unop).op σ.1) =
          (C_diag.obj (m0 + k2)).map (extendLast h.unop).op
            ((C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))).app
              (op ⦋Δ1.unop.len + 1⦌) σ.1) from
        ConcreteCategory.congr_hom
          ((C_diag.map (homOfLE (Nat.add_le_add_left (leOfHom f) m0))).naturality
            (extendLast h.unop).op) σ.1)))

private lemma shiftedHomRMapObj_id (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) :
    shiftedHomRMapObj C_diag m0 a0 b0 (𝟙 k) = 𝟙 _ := by
  ext Δ σ
  apply Subtype.ext
  have hid : homOfLE (Nat.add_le_add_left (leOfHom (𝟙 k)) m0) = 𝟙 (m0 + k) := rfl
  change (C_diag.map (𝟙 (m0 + k))).app (op ⦋Δ.unop.len + 1⦌) σ.1 = σ.1
  rw [C_diag.map_id]; rfl

private lemma shiftedHomRMapObj_comp (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) {k1 k2 k3 : ℕ} (f1 : k1 ⟶ k2) (f2 : k2 ⟶ k3) :
    shiftedHomRMapObj C_diag m0 a0 b0 (f1 ≫ f2) =
      shiftedHomRMapObj C_diag m0 a0 b0 f1 ≫ shiftedHomRMapObj C_diag m0 a0 b0 f2 := by
  ext Δ σ
  apply Subtype.ext
  have hc : homOfLE (Nat.add_le_add_left (leOfHom (f1 ≫ f2)) m0) =
      homOfLE (Nat.add_le_add_left (leOfHom f1) m0) ≫
        homOfLE (Nat.add_le_add_left (leOfHom f2) m0) := rfl
  change (C_diag.map (homOfLE _)).app _ σ.1 = _
  rw [hc, C_diag.map_comp]; rfl

private def shiftedHomRDiagram (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) : ℕ ⥤ SSet.{0} where
  obj k :=
    RightMappingSpace (C_diag.obj (m0 + k))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0)
  map f := shiftedHomRMapObj C_diag m0 a0 b0 f
  map_id k := shiftedHomRMapObj_id C_diag m0 a0 b0 k
  map_comp f1 f2 := shiftedHomRMapObj_comp C_diag m0 a0 b0 f1 f2

private lemma shiftedHomRCocone_face (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) (Δ : SimplexCategoryᵒᵖ)
    (σ : RightMappingSimplex (C_diag.obj (m0 + k))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0) Δ.unop.len) :
    (colimit C_diag).δ (Fin.last (Δ.unop.len + 1))
        ((colimit.ι C_diag (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (colimit C_diag).map (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op
        ((colimit.ι C_diag m0).app (op ⦋0⦌) a0) := by
  have h1 := ((rightMappingSpaceMap (colimit.ι C_diag (m0 + k)) _ _).app Δ σ).2.1
  have ha := colim_ι_map (K := C_diag) (Nat.le_add_right m0 k) a0
  exact h1.trans (congrArg ((colimit C_diag).map (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op) ha)

private lemma shiftedHomRCocone_last (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) (Δ : SimplexCategoryᵒᵖ)
    (σ : RightMappingSimplex (C_diag.obj (m0 + k))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0) Δ.unop.len) :
    (colimit C_diag).map
        (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op
        ((colimit.ι C_diag (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (colimit.ι C_diag m0).app (op ⦋0⦌) b0 := by
  have h1 := ((rightMappingSpaceMap (colimit.ι C_diag (m0 + k)) _ _).app Δ σ).2.2
  exact h1.trans (colim_ι_map (K := C_diag) (Nat.le_add_right m0 k) b0)

private noncomputable def shiftedHomRCoconeApp (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) :
    (shiftedHomRDiagram C_diag m0 a0 b0).obj k ⟶
      RightMappingSpace (colimit C_diag)
        ((colimit.ι C_diag m0).app (op ⦋0⦌) a0)
        ((colimit.ι C_diag m0).app (op ⦋0⦌) b0) where
  app Δ :=
    ↾(fun (σ : RightMappingSimplex _ _ _ Δ.unop.len) =>
      (⟨(colimit.ι C_diag (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1,
        ⟨shiftedHomRCocone_face C_diag m0 a0 b0 k Δ σ,
         shiftedHomRCocone_last C_diag m0 a0 b0 k Δ σ⟩⟩ :
        RightMappingSimplex _ _ _ Δ.unop.len))
  naturality Δ1 Δ2 h :=
    congrArg TypeCat.ofHom (funext (fun (σ : RightMappingSimplex _ _ _ Δ1.unop.len) =>
      Subtype.ext (show (colimit.ι C_diag (m0 + k)).app (op ⦋Δ2.unop.len + 1⦌)
          ((C_diag.obj (m0 + k)).map (extendLast h.unop).op σ.1) =
          (colimit C_diag).map (extendLast h.unop).op
            ((colimit.ι C_diag (m0 + k)).app (op ⦋Δ1.unop.len + 1⦌) σ.1) from
        ConcreteCategory.congr_hom
          ((colimit.ι C_diag (m0 + k)).naturality (extendLast h.unop).op) σ.1)))

private lemma shiftedHomRCocone_nat (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) {k1 k2 : ℕ} (f : k1 ⟶ k2) :
    (shiftedHomRDiagram C_diag m0 a0 b0).map f ≫
      shiftedHomRCoconeApp C_diag m0 a0 b0 k2 =
      shiftedHomRCoconeApp C_diag m0 a0 b0 k1 := by
  ext Δ σ
  apply Subtype.ext
  exact colim_ι_map (Nat.add_le_add_left (leOfHom f) m0) σ.1

private noncomputable def shiftedHomRCocone (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) :
    Cocone (shiftedHomRDiagram C_diag m0 a0 b0) where
  pt := RightMappingSpace (colimit C_diag)
    ((colimit.ι C_diag m0).app (op ⦋0⦌) a0)
    ((colimit.ι C_diag m0).app (op ⦋0⦌) b0)
  ι :=
    { app := shiftedHomRCoconeApp C_diag m0 a0 b0
      naturality := fun _ _ f =>
        (shiftedHomRCocone_nat C_diag m0 a0 b0 f).trans (Category.comp_id _).symm }

private lemma shiftedHomRCocone_surj (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (σ : (((evaluation _ _).obj Δ).mapCocone (shiftedHomRCocone C_diag m0 a0 b0)).pt) :
    ∃ (k : ℕ) (xi : ((shiftedHomRDiagram C_diag m0 a0 b0).obj k).obj Δ),
      σ = (((evaluation _ _).obj Δ).mapCocone (shiftedHomRCocone C_diag m0 a0 b0)).ι.app k xi := by
  obtain ⟨m1, s1, hs1⟩ := seqColim_exists_simplex C_diag σ.1
  let m2 := max m0 m1
  let s2 := (C_diag.map (homOfLE (le_max_right m0 m1))).app (op ⦋Δ.unop.len + 1⦌) s1
  have hs2 : (colimit.ι C_diag m2).app (op ⦋Δ.unop.len + 1⦌) s2 = σ.1 := by
    rw [colim_ι_map, hs1]
  have hface_colim : (colimit.ι C_diag m2).app (op ⦋Δ.unop.len⦌)
      ((C_diag.obj m2).δ (Fin.last (Δ.unop.len + 1)) s2) =
      (colimit.ι C_diag m2).app (op ⦋Δ.unop.len⦌)
        ((C_diag.obj m2).map (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op
          ((C_diag.map (homOfLE (le_max_left m0 m1))).app (op ⦋0⦌) a0)) := by
    have h1 := ConcreteCategory.congr_hom
      ((colimit.ι C_diag m2).naturality (SimplexCategory.δ (Fin.last (Δ.unop.len + 1))).op) s2
    have h2 := ConcreteCategory.congr_hom
      ((colimit.ι C_diag m2).naturality (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op)
      ((C_diag.map (homOfLE (le_max_left m0 m1))).app (op ⦋0⦌) a0)
    change (colimit.ι C_diag m2).app _ ((C_diag.obj m2).δ _ s2) =
      (colimit C_diag).δ _ ((colimit.ι C_diag m2).app _ s2) at h1
    change (colimit.ι C_diag m2).app _ ((C_diag.obj m2).map _ _) =
      (colimit C_diag).map _ ((colimit.ι C_diag m2).app _ _) at h2
    rw [h1, h2, hs2, colim_ι_map, σ.2.1]
  have hv_colim : (colimit.ι C_diag m2).app (op ⦋0⦌)
      ((C_diag.obj m2).map
        (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op s2) =
      (colimit.ι C_diag m2).app (op ⦋0⦌)
        ((C_diag.map (homOfLE (le_max_left m0 m1))).app (op ⦋0⦌) b0) := by
    have h1 := ConcreteCategory.congr_hom
      ((colimit.ι C_diag m2).naturality
        (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op) s2
    change (colimit.ι C_diag m2).app _ ((C_diag.obj m2).map _ s2) =
      (colimit C_diag).map _ ((colimit.ι C_diag m2).app _ s2) at h1
    rw [h1, hs2, colim_ι_map, σ.2.2]
  obtain ⟨r1, hr1, hface⟩ := seqColim_eq_simplex_same C_diag hface_colim
  obtain ⟨r2, hr2, hv⟩ := seqColim_eq_simplex_same C_diag hv_colim
  let r := max r1 r2
  have hm2r : m2 ≤ r := hr1.trans (le_max_left _ _)
  have hm0r : m0 ≤ r := (le_max_left m0 m1).trans hm2r
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le hm0r
  have hm2k : m2 ≤ m0 + k := hk_eq ▸ hm2r
  have hr1k : r1 ≤ m0 + k := hk_eq ▸ le_max_left r1 r2
  have hr2k : r2 ≤ m0 + k := hk_eq ▸ le_max_right r1 r2
  let sk := (C_diag.map (homOfLE hm2k)).app (op ⦋Δ.unop.len + 1⦌) s2
  have hsk_face : (C_diag.obj (m0 + k)).δ (Fin.last (Δ.unop.len + 1)) sk =
      (C_diag.obj (m0 + k)).map (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op
        ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0) := by
    have h1 := ConcreteCategory.congr_hom
      ((C_diag.map (homOfLE hm2k)).naturality
        (SimplexCategory.δ (Fin.last (Δ.unop.len + 1))).op) s2
    have h2 := ConcreteCategory.congr_hom
      ((C_diag.map (homOfLE hm2k)).naturality
        (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op)
      ((C_diag.map (homOfLE (le_max_left m0 m1))).app (op ⦋0⦌) a0)
    change (C_diag.map (homOfLE hm2k)).app _ ((C_diag.obj m2).δ _ s2) =
      (C_diag.obj (m0 + k)).δ _ sk at h1
    change (C_diag.map (homOfLE hm2k)).app _ ((C_diag.obj m2).map _ _) =
      (C_diag.obj (m0 + k)).map _ ((C_diag.map (homOfLE hm2k)).app _ _) at h2
    rw [← h1, ← colim_map_trans hr1 hr1k, hface,
      colim_map_trans hr1 hr1k, h2, colim_map_trans]
  have hsk_v : (C_diag.obj (m0 + k)).map
      (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op sk =
      (C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0 := by
    have h1 := ConcreteCategory.congr_hom
      ((C_diag.map (homOfLE hm2k)).naturality
        (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op) s2
    change (C_diag.map (homOfLE hm2k)).app _ ((C_diag.obj m2).map _ s2) =
      (C_diag.obj (m0 + k)).map _ sk at h1
    rw [← h1, ← colim_map_trans hr2 hr2k, hv,
      colim_map_trans hr2 hr2k, colim_map_trans]
  refine ⟨k, ⟨sk, hsk_face, hsk_v⟩, ?_⟩
  apply Subtype.ext
  change σ.1 = (colimit.ι C_diag (m0 + k)).app _ sk
  rw [colim_ι_map, hs2]

private lemma shiftedHomRCocone_inj (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) (Δ : SimplexCategoryᵒᵖ)
    (k1 k2 : ℕ)
    (σ1 : ((shiftedHomRDiagram C_diag m0 a0 b0).obj k1).obj Δ)
    (σ2 : ((shiftedHomRDiagram C_diag m0 a0 b0).obj k2).obj Δ)
    (heq : (((evaluation _ _).obj Δ).mapCocone (shiftedHomRCocone C_diag m0 a0 b0)).ι.app k1 σ1 =
      (((evaluation _ _).obj Δ).mapCocone (shiftedHomRCocone C_diag m0 a0 b0)).ι.app k2 σ2) :
    ∃ (k : ℕ) (f1 : k1 ⟶ k) (f2 : k2 ⟶ k),
      ((shiftedHomRDiagram C_diag m0 a0 b0 ⋙ (evaluation _ _).obj Δ).map f1) σ1 =
        ((shiftedHomRDiagram C_diag m0 a0 b0 ⋙ (evaluation _ _).obj Δ).map f2) σ2 := by
  have hval := congrArg Subtype.val heq
  obtain ⟨r, hr1, hr2, hr⟩ := seqColim_eq_simplex C_diag hval
  have hm0r : m0 ≤ r := (Nat.le_add_right m0 k1).trans hr1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm0r
  have hk1 : k1 ≤ k := by omega
  have hk2 : k2 ≤ k := by omega
  refine ⟨k, homOfLE hk1, homOfLE hk2, ?_⟩
  apply Subtype.ext
  exact hr

private noncomputable def shiftedHomRCocone_isColimit (C_diag : ℕ ⥤ SSet.{0}) (m0 : ℕ)
    (a0 b0 : (C_diag.obj m0) _⦋0⦌) :
    IsColimit (shiftedHomRCocone C_diag m0 a0 b0) :=
  evaluationJointlyReflectsColimits _ (fun Δ =>
    Limits.Types.FilteredColimit.isColimitOf _ _
      (shiftedHomRCocone_surj C_diag m0 a0 b0 Δ)
      (shiftedHomRCocone_inj C_diag m0 a0 b0 Δ))

private lemma shiftedHomRMap_face {C_diag D_diag : ℕ ⥤ SSet.{0}} (α : C_diag ⟶ D_diag)
    (m0 : ℕ) (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) (Δ : SimplexCategoryᵒᵖ)
    (σ : RightMappingSimplex (C_diag.obj (m0 + k))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0) Δ.unop.len) :
    (D_diag.obj (m0 + k)).δ (Fin.last (Δ.unop.len + 1))
        ((α.app (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (D_diag.obj (m0 + k)).map (SimplexCategory.const ⦋Δ.unop.len⦌ ⦋0⦌ 0).op
        ((D_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌)
          ((α.app m0).app (op ⦋0⦌) a0)) := by
  have h1 := ((rightMappingSpaceMap (α.app (m0 + k)) _ _).app Δ σ).2.1
  have ha : (α.app (m0 + k)).app (op ⦋0⦌)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0) =
      (D_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌)
        ((α.app m0).app (op ⦋0⦌) a0) :=
    sset_hom_eq_app (α.naturality (homOfLE (Nat.le_add_right m0 k))) a0
  exact h1.trans (congrArg ((D_diag.obj (m0 + k)).map _) ha)

private lemma shiftedHomRMap_last {C_diag D_diag : ℕ ⥤ SSet.{0}} (α : C_diag ⟶ D_diag)
    (m0 : ℕ) (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) (Δ : SimplexCategoryᵒᵖ)
    (σ : RightMappingSimplex (C_diag.obj (m0 + k))
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0) Δ.unop.len) :
    (D_diag.obj (m0 + k)).map
        (SimplexCategory.const ⦋0⦌ ⦋Δ.unop.len + 1⦌ (Fin.last (Δ.unop.len + 1))).op
        ((α.app (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (D_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌)
        ((α.app m0).app (op ⦋0⦌) b0) := by
  have h1 := ((rightMappingSpaceMap (α.app (m0 + k)) _ _).app Δ σ).2.2
  have hb : (α.app (m0 + k)).app (op ⦋0⦌)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0) =
      (D_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌)
        ((α.app m0).app (op ⦋0⦌) b0) :=
    sset_hom_eq_app (α.naturality (homOfLE (Nat.le_add_right m0 k))) b0
  exact h1.trans hb

private def shiftedHomRMapApp {C_diag D_diag : ℕ ⥤ SSet.{0}} (α : C_diag ⟶ D_diag)
    (m0 : ℕ) (a0 b0 : (C_diag.obj m0) _⦋0⦌) (k : ℕ) :
    (shiftedHomRDiagram C_diag m0 a0 b0).obj k ⟶
      (shiftedHomRDiagram D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)).obj k where
  app Δ :=
    ↾(fun (σ : RightMappingSimplex _ _ _ Δ.unop.len) =>
      (⟨(α.app (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1,
        ⟨shiftedHomRMap_face α m0 a0 b0 k Δ σ,
         shiftedHomRMap_last α m0 a0 b0 k Δ σ⟩⟩ :
        RightMappingSimplex _ _ _ Δ.unop.len))
  naturality Δ1 Δ2 h :=
    congrArg TypeCat.ofHom (funext (fun (σ : RightMappingSimplex _ _ _ Δ1.unop.len) =>
      Subtype.ext (show (α.app (m0 + k)).app (op ⦋Δ2.unop.len + 1⦌)
          ((C_diag.obj (m0 + k)).map (extendLast h.unop).op σ.1) =
          (D_diag.obj (m0 + k)).map (extendLast h.unop).op
            ((α.app (m0 + k)).app (op ⦋Δ1.unop.len + 1⦌) σ.1) from
        ConcreteCategory.congr_hom
          ((α.app (m0 + k)).naturality (extendLast h.unop).op) σ.1)))

private lemma shiftedHomRMap_nat {C_diag D_diag : ℕ ⥤ SSet.{0}} (α : C_diag ⟶ D_diag)
    (m0 : ℕ) (a0 b0 : (C_diag.obj m0) _⦋0⦌) {k1 k2 : ℕ} (f : k1 ⟶ k2) :
    (shiftedHomRDiagram C_diag m0 a0 b0).map f ≫ shiftedHomRMapApp α m0 a0 b0 k2 =
      shiftedHomRMapApp α m0 a0 b0 k1 ≫
        (shiftedHomRDiagram D_diag m0
          ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)).map f := by
  ext Δ σ
  apply Subtype.ext
  exact sset_hom_eq_app (α.naturality (homOfLE (Nat.add_le_add_left (leOfHom f) m0))) σ.1

private def shiftedHomRMap {C_diag D_diag : ℕ ⥤ SSet.{0}} (α : C_diag ⟶ D_diag)
    (m0 : ℕ) (a0 b0 : (C_diag.obj m0) _⦋0⦌) :
    shiftedHomRDiagram C_diag m0 a0 b0 ⟶
      shiftedHomRDiagram D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0) where
  app := shiftedHomRMapApp α m0 a0 b0
  naturality _ _ f := shiftedHomRMap_nat α m0 a0 b0 f

private lemma eqToIso_rightMappingSpace_val {X : SSet.{0}} {a1 a2 b1 b2 : X _⦋0⦌}
    (ha : a1 = a2) (hb : b1 = b2)
    (h : RightMappingSpace X a1 b1 = RightMappingSpace X a2 b2)
    (Δ : SimplexCategoryᵒᵖ) (σ : RightMappingSimplex X a1 b1 Δ.unop.len) :
    ((eqToIso h).hom.app Δ σ).1 = σ.1 := by
  subst ha; subst hb; rfl

private theorem part1a_proof :
    ∀ (C_diag D_diag : ℕ ⥤ SSet.{0})
      [∀ n : ℕ, Quasicategory (C_diag.obj n)] [∀ n : ℕ, Quasicategory (D_diag.obj n)]
      (α : C_diag ⟶ D_diag),
      (∀ n : ℕ, IsFullyFaithfulQuasi (α.app n)) →
      Quasicategory (Limits.colimit C_diag) ∧
      Quasicategory (Limits.colimit D_diag) ∧
      IsFullyFaithfulQuasi (Limits.colimMap α) := by
  intro C_diag D_diag _ _ α hα
  refine ⟨quasicategory_colimit C_diag, quasicategory_colimit D_diag, ?_⟩
  intro a b
  obtain ⟨m1, a1, ha1⟩ := seqColim_exists_simplex C_diag a
  obtain ⟨m2, b2, hb2⟩ := seqColim_exists_simplex C_diag b
  let m0 := max m1 m2
  let a0 := (C_diag.map (homOfLE (le_max_left m1 m2))).app (op ⦋0⦌) a1
  let b0 := (C_diag.map (homOfLE (le_max_right m1 m2))).app (op ⦋0⦌) b2
  have ha0 : (colimit.ι C_diag m0).app (op ⦋0⦌) a0 = a := by rw [colim_ι_map, ha1]
  have hb0 : (colimit.ι C_diag m0).app (op ⦋0⦌) b0 = b := by rw [colim_ι_map, hb2]
  subst ha0; subst hb0
  let φ := shiftedHomRMap α m0 a0 b0
  have hφ_whe : ∀ k : ℕ, IsWeakHomotopyEquiv (φ.app k) := by
    intro k
    have ha : (α.app (m0 + k)).app (op ⦋0⦌)
        ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0) =
        (D_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌)
          ((α.app m0).app (op ⦋0⦌) a0) :=
      sset_hom_eq_app (α.naturality (homOfLE (Nat.le_add_right m0 k))) a0
    have hb : (α.app (m0 + k)).app (op ⦋0⦌)
        ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0) =
        (D_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌)
          ((α.app m0).app (op ⦋0⦌) b0) :=
      sset_hom_eq_app (α.naturality (homOfLE (Nat.le_add_right m0 k))) b0
    have hbase := hα (m0 + k)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0)
      ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0)
    let eR : RightMappingSpace (D_diag.obj (m0 + k))
        ((α.app (m0 + k)).app (op ⦋0⦌)
          ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) a0))
        ((α.app (m0 + k)).app (op ⦋0⦌)
          ((C_diag.map (homOfLE (Nat.le_add_right m0 k))).app (op ⦋0⦌) b0)) ≅
        (shiftedHomRDiagram D_diag m0
          ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)).obj k :=
      eqToIso (by dsimp [shiftedHomRDiagram]; rw [ha, hb])
    refine isWeakHomotopyEquiv_of_iso (Iso.refl _) eR ?_ hbase
    ext Δ σ
    apply Subtype.ext
    dsimp only [eR]
    exact (eqToIso_rightMappingSpace_val ha hb _ Δ
      ((rightMappingSpaceMap (α.app (m0 + k)) _ _).app Δ σ)).symm
  have hcolim_whe := isWeakHomotopyEquiv_colimMap φ hφ_whe
  let eC : colimit (shiftedHomRDiagram C_diag m0 a0 b0) ≅
      RightMappingSpace (colimit C_diag)
        ((colimit.ι C_diag m0).app (op ⦋0⦌) a0)
        ((colimit.ι C_diag m0).app (op ⦋0⦌) b0) :=
    IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (shiftedHomRDiagram C_diag m0 a0 b0))
      (shiftedHomRCocone_isColimit C_diag m0 a0 b0)
  let eD0 : colimit (shiftedHomRDiagram D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)) ≅
      RightMappingSpace (colimit D_diag)
        ((colimit.ι D_diag m0).app (op ⦋0⦌) ((α.app m0).app (op ⦋0⦌) a0))
        ((colimit.ι D_diag m0).app (op ⦋0⦌) ((α.app m0).app (op ⦋0⦌) b0)) :=
    IsColimit.coconePointUniqueUpToIso
      (colimit.isColimit (shiftedHomRDiagram D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)))
      (shiftedHomRCocone_isColimit D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0))
  have hαa : (colimit.ι D_diag m0).app (op ⦋0⦌) ((α.app m0).app (op ⦋0⦌) a0) =
      (colimMap α).app (op ⦋0⦌) ((colimit.ι C_diag m0).app (op ⦋0⦌) a0) :=
    (sset_hom_eq_app (ι_colimMap α m0) a0).symm
  have hαb : (colimit.ι D_diag m0).app (op ⦋0⦌) ((α.app m0).app (op ⦋0⦌) b0) =
      (colimMap α).app (op ⦋0⦌) ((colimit.ι C_diag m0).app (op ⦋0⦌) b0) :=
    (sset_hom_eq_app (ι_colimMap α m0) b0).symm
  let eD_eq : RightMappingSpace (colimit D_diag)
        ((colimit.ι D_diag m0).app (op ⦋0⦌) ((α.app m0).app (op ⦋0⦌) a0))
        ((colimit.ι D_diag m0).app (op ⦋0⦌) ((α.app m0).app (op ⦋0⦌) b0)) ≅
      RightMappingSpace (colimit D_diag)
        ((colimMap α).app (op ⦋0⦌) ((colimit.ι C_diag m0).app (op ⦋0⦌) a0))
        ((colimMap α).app (op ⦋0⦌) ((colimit.ι C_diag m0).app (op ⦋0⦌) b0)) :=
    eqToIso (by rw [hαa, hαb])
  let eD : colimit (shiftedHomRDiagram D_diag m0
      ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)) ≅
      RightMappingSpace (colimit D_diag)
        ((colimMap α).app (op ⦋0⦌) ((colimit.ι C_diag m0).app (op ⦋0⦌) a0))
        ((colimMap α).app (op ⦋0⦌) ((colimit.ι C_diag m0).app (op ⦋0⦌) b0)) :=
    eD0 ≪≫ eD_eq
  refine isWeakHomotopyEquiv_of_iso eC eD ?_ hcolim_whe
  apply colimit.hom_ext
  intro k
  have hcC : colimit.ι (shiftedHomRDiagram C_diag m0 a0 b0) k ≫ eC.hom =
      (shiftedHomRCocone C_diag m0 a0 b0).ι.app k :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (shiftedHomRDiagram C_diag m0 a0 b0))
      (shiftedHomRCocone_isColimit C_diag m0 a0 b0) k
  have hcD : colimit.ι (shiftedHomRDiagram D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)) k ≫ eD0.hom =
      (shiftedHomRCocone D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)).ι.app k :=
    IsColimit.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (shiftedHomRDiagram D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)))
      (shiftedHomRCocone_isColimit D_diag m0
        ((α.app m0).app (op ⦋0⦌) a0) ((α.app m0).app (op ⦋0⦌) b0)) k
  rw [← Category.assoc, hcC, ← Category.assoc, ι_colimMap]
  dsimp [eD]
  rw [Category.assoc, ← Category.assoc (colimit.ι _ k), hcD]
  ext Δ σ
  apply Subtype.ext
  have h1 : (colimMap α).app (op ⦋Δ.unop.len + 1⦌)
      ((colimit.ι C_diag (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1) =
      (colimit.ι D_diag (m0 + k)).app (op ⦋Δ.unop.len + 1⦌)
        ((α.app (m0 + k)).app (op ⦋Δ.unop.len + 1⦌) σ.1) :=
    sset_hom_eq_app (ι_colimMap α (m0 + k)) σ.1
  dsimp only [eD_eq]
  exact h1.trans (eqToIso_rightMappingSpace_val hαa hαb _ Δ
    (((shiftedHomRCocone D_diag m0 _ _).ι.app k).app Δ ((φ.app k).app Δ σ))).symm

end Part1Proof

noncomputable section Part2Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory Opposite

/-! ### Part 2.1: Generic Day convolution on presheaves over a commutative poset-monoid -/

private def DayCat (A : Type 0) [PartialOrder A] : Type 1 := Aᵒᵖ ⥤ Type 0

private local instance instCategoryDayCat (A : Type 0) [PartialOrder A] :
    Category.{0} (DayCat A) :=
  inferInstanceAs (Category.{0} (Aᵒᵖ ⥤ Type 0))

private local instance instLFPDayCat (A : Type 0) [PartialOrder A] :
    IsLocallyFinitelyPresentable.{0} (DayCat A) :=
  inferInstanceAs (IsLocallyFinitelyPresentable.{0} (Aᵒᵖ ⥤ Type 0))

private lemma day_hom_ext {A : Type 0} [PartialOrder A] {X Y : DayCat A}
    {f g : X ⟶ Y} (h : ∀ (c : Aᵒᵖ) (u : X.obj c), f.app c u = g.app c u) : f = g :=
  NatTrans.ext (funext fun c => congrArg TypeCat.ofHom (funext (h c)))

private lemma day_mul_le_mul_left {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {b1 b2 : A} (hb : b1 ≤ b2) (a : A) : a * b1 ≤ a * b2 :=
  CovariantClass.elim a hb

private lemma day_mul_le_mul {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {a1 a2 b1 b2 : A} (ha : a1 ≤ a2) (hb : b1 ≤ b2) : a1 * b1 ≤ a2 * b2 := by
  calc a1 * b1 ≤ a1 * b2 := day_mul_le_mul_left hb a1
    _ = b2 * a1 := mul_comm a1 b2
    _ ≤ b2 * a2 := day_mul_le_mul_left ha b2
    _ = a2 * b2 := mul_comm b2 a2

private lemma day_mul_le_mul_right {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {a1 a2 : A} (ha : a1 ≤ a2) (b : A) : a1 * b ≤ a2 * b :=
  day_mul_le_mul ha le_rfl

private abbrev DayPre {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) (c : A) : Type 0 :=
  Σ (a b : A), PLift (c ≤ a * b) × X.obj (op a) × Y.obj (op b)

private def DayRel {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) (c : A) (p q : DayPre X Y c) : Prop :=
  ∃ (ha : q.1 ≤ p.1) (hb : q.2.1 ≤ p.2.1),
    q.2.2.2.1 = X.map (homOfLE ha).op p.2.2.2.1 ∧
    q.2.2.2.2 = Y.map (homOfLE hb).op p.2.2.2.2

private lemma dayTensorMap_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) {c1 c2 : A} (h : c2 ≤ c1) {p q : DayPre X Y c1}
    (hr : DayRel X Y c1 p q) :
    DayRel X Y c2
      ⟨p.1, p.2.1, ⟨h.trans p.2.2.1.down⟩, p.2.2.2.1, p.2.2.2.2⟩
      ⟨q.1, q.2.1, ⟨h.trans q.2.2.1.down⟩, q.2.2.2.1, q.2.2.2.2⟩ :=
  hr

private lemma dayTensorObj_map_id {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) (c : Aᵒᵖ) :
    (↾Quot.lift
      (fun p : DayPre X Y c.unop =>
        Quot.mk (DayRel X Y c.unop)
          ⟨p.1, p.2.1, ⟨(leOfHom (𝟙 c).unop).trans p.2.2.1.down⟩, p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorMap_respects X Y (leOfHom (𝟙 c).unop) hr)) :
        Quot (DayRel X Y c.unop) ⟶ Quot (DayRel X Y c.unop)) = 𝟙 _ := by
  ext u
  induction u using Quot.ind with
  | _ p => rfl

private lemma dayTensorObj_map_comp {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) {c1 c2 c3 : Aᵒᵖ} (f : c1 ⟶ c2) (g : c2 ⟶ c3) :
    (↾Quot.lift
      (fun p : DayPre X Y c1.unop =>
        Quot.mk (DayRel X Y c3.unop)
          ⟨p.1, p.2.1, ⟨(leOfHom (f ≫ g).unop).trans p.2.2.1.down⟩, p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorMap_respects X Y (leOfHom (f ≫ g).unop) hr)) :
        Quot (DayRel X Y c1.unop) ⟶ Quot (DayRel X Y c3.unop)) =
    (↾Quot.lift
      (fun p : DayPre X Y c1.unop =>
        Quot.mk (DayRel X Y c2.unop)
          ⟨p.1, p.2.1, ⟨(leOfHom f.unop).trans p.2.2.1.down⟩, p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorMap_respects X Y (leOfHom f.unop) hr))) ≫
    (↾Quot.lift
      (fun p : DayPre X Y c2.unop =>
        Quot.mk (DayRel X Y c3.unop)
          ⟨p.1, p.2.1, ⟨(leOfHom g.unop).trans p.2.2.1.down⟩, p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorMap_respects X Y (leOfHom g.unop) hr))) := by
  ext u
  induction u using Quot.ind with
  | _ p => rfl

private def dayTensorObj {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) : DayCat A where
  obj c := Quot (DayRel X Y c.unop)
  map {c1 c2} f :=
    ↾Quot.lift
      (fun p : DayPre X Y c1.unop =>
        Quot.mk (DayRel X Y c2.unop)
          ⟨p.1, p.2.1, ⟨(leOfHom f.unop).trans p.2.2.1.down⟩, p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorMap_respects X Y (leOfHom f.unop) hr))
  map_id c := dayTensorObj_map_id X Y c
  map_comp f g := dayTensorObj_map_comp X Y f g

private lemma dayTensorHom_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    {X1 X2 Y1 Y2 : DayCat A} (f : X1 ⟶ X2) (g : Y1 ⟶ Y2) (c : A)
    {p q : DayPre X1 Y1 c} (hr : DayRel X1 Y1 c p q) :
    DayRel X2 Y2 c
      ⟨p.1, p.2.1, p.2.2.1, f.app (op p.1) p.2.2.2.1, g.app (op p.2.1) p.2.2.2.2⟩
      ⟨q.1, q.2.1, q.2.2.1, f.app (op q.1) q.2.2.2.1, g.app (op q.2.1) q.2.2.2.2⟩ := by
  rcases hr with ⟨ha, hb, hu, hv⟩
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [hu]
    exact ConcreteCategory.congr_hom (f.naturality (homOfLE ha).op) p.2.2.2.1
  · rw [hv]
    exact ConcreteCategory.congr_hom (g.naturality (homOfLE hb).op) p.2.2.2.2

private lemma dayTensorHom_nat {A : Type 0} [PartialOrder A] [CommMonoid A]
    {X1 X2 Y1 Y2 : DayCat A} (f : X1 ⟶ X2) (g : Y1 ⟶ Y2) {c1 c2 : Aᵒᵖ} (h : c1 ⟶ c2) :
    (dayTensorObj X1 Y1).map h ≫
      (↾Quot.lift
        (fun p : DayPre X1 Y1 c2.unop =>
          Quot.mk (DayRel X2 Y2 c2.unop)
            ⟨p.1, p.2.1, p.2.2.1, f.app (op p.1) p.2.2.2.1, g.app (op p.2.1) p.2.2.2.2⟩)
        (fun _ _ hr => Quot.sound (dayTensorHom_respects f g c2.unop hr))) =
    (↾Quot.lift
      (fun p : DayPre X1 Y1 c1.unop =>
        Quot.mk (DayRel X2 Y2 c1.unop)
          ⟨p.1, p.2.1, p.2.2.1, f.app (op p.1) p.2.2.2.1, g.app (op p.2.1) p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorHom_respects f g c1.unop hr))) ≫
      (dayTensorObj X2 Y2).map h := by
  ext u
  induction u using Quot.ind with
  | _ p => rfl

private def dayTensorHom {A : Type 0} [PartialOrder A] [CommMonoid A]
    {X1 X2 Y1 Y2 : DayCat A} (f : X1 ⟶ X2) (g : Y1 ⟶ Y2) :
    dayTensorObj X1 Y1 ⟶ dayTensorObj X2 Y2 where
  app c :=
    ↾Quot.lift
      (fun p : DayPre X1 Y1 c.unop =>
        Quot.mk (DayRel X2 Y2 c.unop)
          ⟨p.1, p.2.1, p.2.2.1, f.app (op p.1) p.2.2.2.1, g.app (op p.2.1) p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (dayTensorHom_respects f g c.unop hr))
  naturality _ _ h := dayTensorHom_nat f g h

private abbrev dayUnit (A : Type 0) [PartialOrder A] [CommMonoid A] : DayCat A :=
  uliftYoneda.{0}.obj (1 : A)

private lemma uliftYoneda_poset_eq {A : Type 0} [PartialOrder A] {t a : A}
    (u1 u2 : (uliftYoneda.{0}.obj t).obj (op a)) : u1 = u2 := by
  rcases u1 with ⟨f1⟩
  rcases u2 with ⟨f2⟩
  exact congrArg ULift.up (@Subsingleton.elim (a ⟶ t) inferInstance f1 f2)

private lemma dayLeftUnitor_hom_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X : DayCat A) (c : A) {p q : DayPre (dayUnit A) X c}
    (hr : DayRel (dayUnit A) X c p q) :
    X.map (homOfLE (p.2.2.1.down.trans
      ((day_mul_le_mul_right (leOfHom p.2.2.2.1.down) p.2.1).trans (one_mul p.2.1).le))).op
      p.2.2.2.2 =
    X.map (homOfLE (q.2.2.1.down.trans
      ((day_mul_le_mul_right (leOfHom q.2.2.2.1.down) q.2.1).trans (one_mul q.2.1).le))).op
      q.2.2.2.2 := by
  rcases hr with ⟨_, hb, _, hv⟩
  rw [hv]
  change X.map _ p.2.2.2.2 = (X.map _ ≫ X.map _) p.2.2.2.2
  rw [← X.map_comp]
  rfl

private lemma dayLeftUnitor_hom_nat {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X : DayCat A) {c1 c2 : Aᵒᵖ} (h : c1 ⟶ c2) :
    (dayTensorObj (dayUnit A) X).map h ≫
      (↾Quot.lift
        (fun p : DayPre (dayUnit A) X c2.unop =>
          X.map (homOfLE (p.2.2.1.down.trans
            ((day_mul_le_mul_right (leOfHom p.2.2.2.1.down) p.2.1).trans (one_mul p.2.1).le))).op
            p.2.2.2.2)
        (fun _ _ hr => dayLeftUnitor_hom_respects X c2.unop hr)) =
    (↾Quot.lift
      (fun p : DayPre (dayUnit A) X c1.unop =>
        X.map (homOfLE (p.2.2.1.down.trans
          ((day_mul_le_mul_right (leOfHom p.2.2.2.1.down) p.2.1).trans (one_mul p.2.1).le))).op
          p.2.2.2.2)
      (fun _ _ hr => dayLeftUnitor_hom_respects X c1.unop hr)) ≫ X.map h := by
  ext u
  induction u using Quot.ind with
  | _ p =>
    change X.map _ p.2.2.2.2 = (X.map _ ≫ X.map h) p.2.2.2.2
    rw [← X.map_comp]; rfl

private def dayLeftUnitorHom {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : dayTensorObj (dayUnit A) X ⟶ X where
  app c :=
    ↾Quot.lift
      (fun p : DayPre (dayUnit A) X c.unop =>
        X.map (homOfLE (p.2.2.1.down.trans
          ((day_mul_le_mul_right (leOfHom p.2.2.2.1.down) p.2.1).trans (one_mul p.2.1).le))).op
          p.2.2.2.2)
      (fun _ _ hr => dayLeftUnitor_hom_respects X c.unop hr)
  naturality _ _ h := dayLeftUnitor_hom_nat X h

private lemma dayLeftUnitorInv_nat {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {c1 c2 : Aᵒᵖ} (h : c1 ⟶ c2) :
    X.map h ≫
      (↾fun v => Quot.mk (DayRel (dayUnit A) X c2.unop)
        ⟨1, c2.unop, ⟨(one_mul c2.unop).ge⟩, ULift.up (𝟙 1), v⟩) =
    (↾fun v => Quot.mk (DayRel (dayUnit A) X c1.unop)
      ⟨1, c1.unop, ⟨(one_mul c1.unop).ge⟩, ULift.up (𝟙 1), v⟩) ≫
      (dayTensorObj (dayUnit A) X).map h := by
  ext v
  exact (Quot.sound ⟨le_rfl, leOfHom h.unop, by rfl, rfl⟩).symm

private def dayLeftUnitorInv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : X ⟶ dayTensorObj (dayUnit A) X where
  app c :=
    ↾fun v => Quot.mk (DayRel (dayUnit A) X c.unop)
      ⟨1, c.unop, ⟨(one_mul c.unop).ge⟩, ULift.up (𝟙 1), v⟩
  naturality _ _ h := dayLeftUnitorInv_nat X h

private lemma dayLeftUnitor_hom_inv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : dayLeftUnitorHom X ≫ dayLeftUnitorInv X = 𝟙 _ := by
  apply day_hom_ext; intro c u
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨a, b, ⟨h⟩, ⟨ha⟩, v⟩
    have hcb : c.unop ≤ b :=
      h.trans ((day_mul_le_mul_right (leOfHom ha) b).trans (one_mul b).le)
    have h1b : c.unop ≤ 1 * b := hcb.trans (one_mul b).ge
    let mid : DayPre (dayUnit A) X c.unop := ⟨1, b, ⟨h1b⟩, ULift.up (𝟙 1), v⟩
    have hv_id : v = X.map (homOfLE (le_rfl : b ≤ b)).op v := by
      change v = X.map (𝟙 (op b)) v; rw [X.map_id]; rfl
    have hsub1 : (ULift.up ha : (dayUnit A).obj (op a)) =
        (dayUnit A).map (homOfLE (leOfHom ha)).op (ULift.up (𝟙 (1 : A))) :=
      uliftYoneda_poset_eq _ _
    have hsub2 : (ULift.up (𝟙 (1 : A)) : (dayUnit A).obj (op 1)) =
        (dayUnit A).map (homOfLE (le_rfl : (1 : A) ≤ 1)).op (ULift.up (𝟙 (1 : A))) :=
      uliftYoneda_poset_eq _ _
    have r1 : DayRel (dayUnit A) X c.unop mid
        ⟨a, b, ⟨h⟩, ⟨ha⟩, v⟩ :=
      ⟨leOfHom ha, le_rfl, hsub1, hv_id⟩
    have r2 : DayRel (dayUnit A) X c.unop mid
        ⟨1, c.unop, ⟨(one_mul c.unop).ge⟩, ULift.up (𝟙 1), X.map (homOfLE hcb).op v⟩ :=
      ⟨le_rfl, hcb, hsub2, rfl⟩
    exact (Quot.sound r2).symm.trans (Quot.sound r1)

private lemma dayLeftUnitor_inv_hom {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : dayLeftUnitorInv X ≫ dayLeftUnitorHom X = 𝟙 _ := by
  apply day_hom_ext; intro c v
  change X.map (𝟙 c) v = v
  rw [X.map_id]; rfl

private def dayLeftUnitor {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : dayTensorObj (dayUnit A) X ≅ X :=
  ⟨dayLeftUnitorHom X, dayLeftUnitorInv X, dayLeftUnitor_hom_inv X, dayLeftUnitor_inv_hom X⟩

private lemma dayBraiding_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) (c : A) {p q : DayPre X Y c} (hr : DayRel X Y c p q) :
    DayRel Y X c
      ⟨p.2.1, p.1, ⟨p.2.2.1.down.trans (mul_comm p.1 p.2.1).le⟩, p.2.2.2.2, p.2.2.2.1⟩
      ⟨q.2.1, q.1, ⟨q.2.2.1.down.trans (mul_comm q.1 q.2.1).le⟩, q.2.2.2.2, q.2.2.2.1⟩ := by
  rcases hr with ⟨ha, hb, hu, hv⟩
  exact ⟨hb, ha, hv, hu⟩

private lemma dayBraiding_nat {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) {c1 c2 : Aᵒᵖ} (h : c1 ⟶ c2) :
    (dayTensorObj X Y).map h ≫
      (↾Quot.lift
        (fun p : DayPre X Y c2.unop =>
          Quot.mk (DayRel Y X c2.unop)
            ⟨p.2.1, p.1, ⟨p.2.2.1.down.trans (mul_comm p.1 p.2.1).le⟩, p.2.2.2.2, p.2.2.2.1⟩)
        (fun _ _ hr => Quot.sound (dayBraiding_respects X Y c2.unop hr))) =
    (↾Quot.lift
      (fun p : DayPre X Y c1.unop =>
        Quot.mk (DayRel Y X c1.unop)
          ⟨p.2.1, p.1, ⟨p.2.2.1.down.trans (mul_comm p.1 p.2.1).le⟩, p.2.2.2.2, p.2.2.2.1⟩)
      (fun _ _ hr => Quot.sound (dayBraiding_respects X Y c1.unop hr))) ≫
      (dayTensorObj Y X).map h := by
  ext u
  induction u using Quot.ind with
  | _ p => rfl

private def dayBraidingHom {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) : dayTensorObj X Y ⟶ dayTensorObj Y X where
  app c :=
    ↾Quot.lift
      (fun p : DayPre X Y c.unop =>
        Quot.mk (DayRel Y X c.unop)
          ⟨p.2.1, p.1, ⟨p.2.2.1.down.trans (mul_comm p.1 p.2.1).le⟩, p.2.2.2.2, p.2.2.2.1⟩)
      (fun _ _ hr => Quot.sound (dayBraiding_respects X Y c.unop hr))
  naturality _ _ h := dayBraiding_nat X Y h

private lemma dayBraiding_involution {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) : dayBraidingHom X Y ≫ dayBraidingHom Y X = 𝟙 _ := by
  apply day_hom_ext; intro c u
  induction u using Quot.ind with
  | _ p => rfl

private def dayBraiding {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) : dayTensorObj X Y ≅ dayTensorObj Y X :=
  ⟨dayBraidingHom X Y, dayBraidingHom Y X, dayBraiding_involution X Y, dayBraiding_involution Y X⟩

private def dayRightUnitor {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : dayTensorObj X (dayUnit A) ≅ X :=
  dayBraiding X (dayUnit A) ≪≫ dayLeftUnitor X

/-! #### Associator for Day convolution -/

private lemma dayAssocHom_inner_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X Y Z : DayCat A) (c d e : A) (h1 : c ≤ d * e) (w : Z.obj (op e))
    {p q : DayPre X Y d} (hr : DayRel X Y d p q) :
    (Quot.mk (DayRel X (dayTensorObj Y Z) c)
      ⟨p.1, p.2.1 * e,
        ⟨h1.trans ((day_mul_le_mul_right p.2.2.1.down e).trans (mul_assoc p.1 p.2.1 e).le)⟩,
        p.2.2.2.1, Quot.mk (DayRel Y Z (p.2.1 * e)) ⟨p.2.1, e, ⟨le_rfl⟩, p.2.2.2.2, w⟩⟩ :
      Quot (DayRel X (dayTensorObj Y Z) c)) =
    Quot.mk (DayRel X (dayTensorObj Y Z) c)
      ⟨q.1, q.2.1 * e,
        ⟨h1.trans ((day_mul_le_mul_right q.2.2.1.down e).trans (mul_assoc q.1 q.2.1 e).le)⟩,
        q.2.2.2.1, Quot.mk (DayRel Y Z (q.2.1 * e)) ⟨q.2.1, e, ⟨le_rfl⟩, q.2.2.2.2, w⟩⟩ := by
  rcases p with ⟨pa, pb, ⟨hp⟩, pu, pv⟩
  rcases q with ⟨qa, qb, ⟨hq⟩, qu, qv⟩
  rcases hr with ⟨ha, hb, hu, hv⟩
  dsimp only at ha hb hu hv
  have hrel2 : (Quot.mk (DayRel Y Z (qb * e)) ⟨qb, e, ⟨le_rfl⟩, qv, w⟩ :
      (dayTensorObj Y Z).obj (op (qb * e))) =
      (dayTensorObj Y Z).map (homOfLE (day_mul_le_mul_right hb e)).op
        (Quot.mk (DayRel Y Z (pb * e)) ⟨pb, e, ⟨le_rfl⟩, pv, w⟩) := by
    have hz : w = Z.map (homOfLE (le_rfl : e ≤ e)).op w := by
      change w = Z.map (𝟙 (op e)) w; rw [Z.map_id]; rfl
    exact (Quot.sound ⟨hb, le_rfl, hv, hz⟩).symm
  exact Quot.sound ⟨ha, day_mul_le_mul_right hb e, hu, hrel2⟩

private lemma dayAssocHom_outer_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X Y Z : DayCat A) (c : A)
    {p q : DayPre (dayTensorObj X Y) Z c} (hr : DayRel (dayTensorObj X Y) Z c p q) :
    Quot.lift
      (fun r : DayPre X Y p.1 =>
        Quot.mk (DayRel X (dayTensorObj Y Z) c)
          ⟨r.1, r.2.1 * p.2.1,
            ⟨p.2.2.1.down.trans ((day_mul_le_mul_right r.2.2.1.down p.2.1).trans
              (mul_assoc r.1 r.2.1 p.2.1).le)⟩,
            r.2.2.2.1,
            Quot.mk (DayRel Y Z (r.2.1 * p.2.1)) ⟨r.2.1, p.2.1, ⟨le_rfl⟩, r.2.2.2.2, p.2.2.2.2⟩⟩)
      (fun _ _ h => dayAssocHom_inner_respects X Y Z c p.1 p.2.1 p.2.2.1.down p.2.2.2.2 h)
      p.2.2.2.1 =
    Quot.lift
      (fun r : DayPre X Y q.1 =>
        Quot.mk (DayRel X (dayTensorObj Y Z) c)
          ⟨r.1, r.2.1 * q.2.1,
            ⟨q.2.2.1.down.trans ((day_mul_le_mul_right r.2.2.1.down q.2.1).trans
              (mul_assoc r.1 r.2.1 q.2.1).le)⟩,
            r.2.2.2.1,
            Quot.mk (DayRel Y Z (r.2.1 * q.2.1)) ⟨r.2.1, q.2.1, ⟨le_rfl⟩, r.2.2.2.2, q.2.2.2.2⟩⟩)
      (fun _ _ h => dayAssocHom_inner_respects X Y Z c q.1 q.2.1 q.2.2.1.down q.2.2.2.2 h)
      q.2.2.2.1 := by
  rcases p with ⟨d, e, ⟨h1⟩, u, w⟩
  rcases q with ⟨d', e', ⟨h1'⟩, u', w'⟩
  rcases hr with ⟨hd, he, hu, hw⟩
  dsimp only at hd he hu hw ⊢
  rw [hu, hw]
  induction u using Quot.ind with
  | _ r =>
    rcases r with ⟨ra, rb, ⟨hr2⟩, rx, ry⟩
    have hx : rx = X.map (homOfLE (le_rfl : ra ≤ ra)).op rx := by
      change rx = X.map (𝟙 (op ra)) rx; rw [X.map_id]; rfl
    have hy : ry = Y.map (homOfLE (le_rfl : rb ≤ rb)).op ry := by
      change ry = Y.map (𝟙 (op rb)) ry; rw [Y.map_id]; rfl
    have hrel2 : (Quot.mk (DayRel Y Z (rb * e')) ⟨rb, e', ⟨le_rfl⟩, ry, Z.map (homOfLE he).op w⟩ :
        (dayTensorObj Y Z).obj (op (rb * e'))) =
        (dayTensorObj Y Z).map (homOfLE (day_mul_le_mul_left he rb)).op
          (Quot.mk (DayRel Y Z (rb * e)) ⟨rb, e, ⟨le_rfl⟩, ry, w⟩) :=
      (Quot.sound ⟨le_rfl, he, hy, rfl⟩).symm
    exact Quot.sound ⟨le_rfl, day_mul_le_mul_left he rb, hx, hrel2⟩

private lemma dayAssocHom_nat {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) {c1 c2 : Aᵒᵖ} (f : c1 ⟶ c2) :
    (dayTensorObj (dayTensorObj X Y) Z).map f ≫
      (↾Quot.lift
        (fun p : DayPre (dayTensorObj X Y) Z c2.unop =>
          Quot.lift
            (fun r : DayPre X Y p.1 =>
              Quot.mk (DayRel X (dayTensorObj Y Z) c2.unop)
                ⟨r.1, r.2.1 * p.2.1,
                  ⟨p.2.2.1.down.trans ((day_mul_le_mul_right r.2.2.1.down p.2.1).trans
                    (mul_assoc r.1 r.2.1 p.2.1).le)⟩,
                  r.2.2.2.1,
                  Quot.mk (DayRel Y Z (r.2.1 * p.2.1))
                    ⟨r.2.1, p.2.1, ⟨le_rfl⟩, r.2.2.2.2, p.2.2.2.2⟩⟩)
            (fun _ _ h =>
              dayAssocHom_inner_respects X Y Z c2.unop p.1 p.2.1 p.2.2.1.down p.2.2.2.2 h)
            p.2.2.2.1)
        (fun _ _ h => dayAssocHom_outer_respects X Y Z c2.unop h)) =
    (↾Quot.lift
      (fun p : DayPre (dayTensorObj X Y) Z c1.unop =>
        Quot.lift
          (fun r : DayPre X Y p.1 =>
            Quot.mk (DayRel X (dayTensorObj Y Z) c1.unop)
              ⟨r.1, r.2.1 * p.2.1,
                ⟨p.2.2.1.down.trans ((day_mul_le_mul_right r.2.2.1.down p.2.1).trans
                  (mul_assoc r.1 r.2.1 p.2.1).le)⟩,
                r.2.2.2.1,
                Quot.mk (DayRel Y Z (r.2.1 * p.2.1))
                  ⟨r.2.1, p.2.1, ⟨le_rfl⟩, r.2.2.2.2, p.2.2.2.2⟩⟩)
          (fun _ _ h => dayAssocHom_inner_respects X Y Z c1.unop p.1 p.2.1 p.2.2.1.down p.2.2.2.2 h)
          p.2.2.2.1)
      (fun _ _ h => dayAssocHom_outer_respects X Y Z c1.unop h)) ≫
      (dayTensorObj X (dayTensorObj Y Z)).map f := by
  ext u
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨d, e, ⟨h1⟩, u1, w⟩
    induction u1 using Quot.ind with
    | _ r => rfl

private def dayAssocHom {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) :
    dayTensorObj (dayTensorObj X Y) Z ⟶ dayTensorObj X (dayTensorObj Y Z) where
  app c :=
    ↾Quot.lift
      (fun p : DayPre (dayTensorObj X Y) Z c.unop =>
        Quot.lift
          (fun r : DayPre X Y p.1 =>
            Quot.mk (DayRel X (dayTensorObj Y Z) c.unop)
              ⟨r.1, r.2.1 * p.2.1,
                ⟨p.2.2.1.down.trans ((day_mul_le_mul_right r.2.2.1.down p.2.1).trans
                  (mul_assoc r.1 r.2.1 p.2.1).le)⟩,
                r.2.2.2.1,
                Quot.mk (DayRel Y Z (r.2.1 * p.2.1))
                  ⟨r.2.1, p.2.1, ⟨le_rfl⟩, r.2.2.2.2, p.2.2.2.2⟩⟩)
          (fun _ _ h => dayAssocHom_inner_respects X Y Z c.unop p.1 p.2.1 p.2.2.1.down p.2.2.2.2 h)
          p.2.2.2.1)
      (fun _ _ h => dayAssocHom_outer_respects X Y Z c.unop h)
  naturality _ _ f := dayAssocHom_nat X Y Z f

private lemma dayAssocInv_inner_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X Y Z : DayCat A) (c a d : A) (h1 : c ≤ a * d) (x : X.obj (op a))
    {p q : DayPre Y Z d} (hr : DayRel Y Z d p q) :
    (Quot.mk (DayRel (dayTensorObj X Y) Z c)
      ⟨a * p.1, p.2.1,
        ⟨h1.trans ((day_mul_le_mul_left p.2.2.1.down a).trans (mul_assoc a p.1 p.2.1).ge)⟩,
        Quot.mk (DayRel X Y (a * p.1)) ⟨a, p.1, ⟨le_rfl⟩, x, p.2.2.2.1⟩, p.2.2.2.2⟩ :
      Quot (DayRel (dayTensorObj X Y) Z c)) =
    Quot.mk (DayRel (dayTensorObj X Y) Z c)
      ⟨a * q.1, q.2.1,
        ⟨h1.trans ((day_mul_le_mul_left q.2.2.1.down a).trans (mul_assoc a q.1 q.2.1).ge)⟩,
        Quot.mk (DayRel X Y (a * q.1)) ⟨a, q.1, ⟨le_rfl⟩, x, q.2.2.2.1⟩, q.2.2.2.2⟩ := by
  rcases p with ⟨pb, pe, ⟨hp⟩, py, pz⟩
  rcases q with ⟨qb, qe, ⟨hq⟩, qy, qz⟩
  rcases hr with ⟨hb, he, hy, hz⟩
  dsimp only at hb he hy hz
  have hrel1 : (Quot.mk (DayRel X Y (a * qb)) ⟨a, qb, ⟨le_rfl⟩, x, qy⟩ :
      (dayTensorObj X Y).obj (op (a * qb))) =
      (dayTensorObj X Y).map (homOfLE (day_mul_le_mul_left hb a)).op
        (Quot.mk (DayRel X Y (a * pb)) ⟨a, pb, ⟨le_rfl⟩, x, py⟩) := by
    have hx : x = X.map (homOfLE (le_rfl : a ≤ a)).op x := by
      change x = X.map (𝟙 (op a)) x; rw [X.map_id]; rfl
    exact (Quot.sound ⟨le_rfl, hb, hx, hy⟩).symm
  exact Quot.sound ⟨day_mul_le_mul_left hb a, he, hrel1, hz⟩

private lemma dayAssocInv_outer_respects {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X Y Z : DayCat A) (c : A)
    {p q : DayPre X (dayTensorObj Y Z) c} (hr : DayRel X (dayTensorObj Y Z) c p q) :
    Quot.lift
      (fun r : DayPre Y Z p.2.1 =>
        Quot.mk (DayRel (dayTensorObj X Y) Z c)
          ⟨p.1 * r.1, r.2.1,
            ⟨p.2.2.1.down.trans ((day_mul_le_mul_left r.2.2.1.down p.1).trans
              (mul_assoc p.1 r.1 r.2.1).ge)⟩,
            Quot.mk (DayRel X Y (p.1 * r.1)) ⟨p.1, r.1, ⟨le_rfl⟩, p.2.2.2.1, r.2.2.2.1⟩,
            r.2.2.2.2⟩)
      (fun _ _ h => dayAssocInv_inner_respects X Y Z c p.1 p.2.1 p.2.2.1.down p.2.2.2.1 h)
      p.2.2.2.2 =
    Quot.lift
      (fun r : DayPre Y Z q.2.1 =>
        Quot.mk (DayRel (dayTensorObj X Y) Z c)
          ⟨q.1 * r.1, r.2.1,
            ⟨q.2.2.1.down.trans ((day_mul_le_mul_left r.2.2.1.down q.1).trans
              (mul_assoc q.1 r.1 r.2.1).ge)⟩,
            Quot.mk (DayRel X Y (q.1 * r.1)) ⟨q.1, r.1, ⟨le_rfl⟩, q.2.2.2.1, r.2.2.2.1⟩,
            r.2.2.2.2⟩)
      (fun _ _ h => dayAssocInv_inner_respects X Y Z c q.1 q.2.1 q.2.2.1.down q.2.2.2.1 h)
      q.2.2.2.2 := by
  rcases p with ⟨a, d, ⟨h1⟩, x, u⟩
  rcases q with ⟨a', d', ⟨h1'⟩, x', u'⟩
  rcases hr with ⟨ha, hd, hx, hu⟩
  dsimp only at ha hd hx hu ⊢
  rw [hx, hu]
  induction u using Quot.ind with
  | _ r =>
    rcases r with ⟨rb, re, ⟨hr2⟩, ry, rz⟩
    have hy : ry = Y.map (homOfLE (le_rfl : rb ≤ rb)).op ry := by
      change ry = Y.map (𝟙 (op rb)) ry; rw [Y.map_id]; rfl
    have hz : rz = Z.map (homOfLE (le_rfl : re ≤ re)).op rz := by
      change rz = Z.map (𝟙 (op re)) rz; rw [Z.map_id]; rfl
    have hrel1 : (Quot.mk (DayRel X Y (a' * rb)) ⟨a', rb, ⟨le_rfl⟩, X.map (homOfLE ha).op x, ry⟩ :
        (dayTensorObj X Y).obj (op (a' * rb))) =
        (dayTensorObj X Y).map (homOfLE (day_mul_le_mul_right ha rb)).op
          (Quot.mk (DayRel X Y (a * rb)) ⟨a, rb, ⟨le_rfl⟩, x, ry⟩) :=
      (Quot.sound ⟨ha, le_rfl, rfl, hy⟩).symm
    exact Quot.sound ⟨day_mul_le_mul_right ha rb, le_rfl, hrel1, hz⟩

private lemma dayAssocInv_nat {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) {c1 c2 : Aᵒᵖ} (f : c1 ⟶ c2) :
    (dayTensorObj X (dayTensorObj Y Z)).map f ≫
      (↾Quot.lift
        (fun p : DayPre X (dayTensorObj Y Z) c2.unop =>
          Quot.lift
            (fun r : DayPre Y Z p.2.1 =>
              Quot.mk (DayRel (dayTensorObj X Y) Z c2.unop)
                ⟨p.1 * r.1, r.2.1,
                  ⟨p.2.2.1.down.trans ((day_mul_le_mul_left r.2.2.1.down p.1).trans
                    (mul_assoc p.1 r.1 r.2.1).ge)⟩,
                  Quot.mk (DayRel X Y (p.1 * r.1)) ⟨p.1, r.1, ⟨le_rfl⟩, p.2.2.2.1, r.2.2.2.1⟩,
                  r.2.2.2.2⟩)
            (fun _ _ h =>
              dayAssocInv_inner_respects X Y Z c2.unop p.1 p.2.1 p.2.2.1.down p.2.2.2.1 h)
            p.2.2.2.2)
        (fun _ _ h => dayAssocInv_outer_respects X Y Z c2.unop h)) =
    (↾Quot.lift
      (fun p : DayPre X (dayTensorObj Y Z) c1.unop =>
        Quot.lift
          (fun r : DayPre Y Z p.2.1 =>
            Quot.mk (DayRel (dayTensorObj X Y) Z c1.unop)
              ⟨p.1 * r.1, r.2.1,
                ⟨p.2.2.1.down.trans ((day_mul_le_mul_left r.2.2.1.down p.1).trans
                  (mul_assoc p.1 r.1 r.2.1).ge)⟩,
                Quot.mk (DayRel X Y (p.1 * r.1)) ⟨p.1, r.1, ⟨le_rfl⟩, p.2.2.2.1, r.2.2.2.1⟩,
                r.2.2.2.2⟩)
          (fun _ _ h =>
            dayAssocInv_inner_respects X Y Z c1.unop p.1 p.2.1 p.2.2.1.down p.2.2.2.1 h)
          p.2.2.2.2)
      (fun _ _ h => dayAssocInv_outer_respects X Y Z c1.unop h)) ≫
      (dayTensorObj (dayTensorObj X Y) Z).map f := by
  ext u
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨a, d, ⟨h1⟩, x, u1⟩
    induction u1 using Quot.ind with
    | _ r => rfl

private def dayAssocInv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) :
    dayTensorObj X (dayTensorObj Y Z) ⟶ dayTensorObj (dayTensorObj X Y) Z where
  app c :=
    ↾Quot.lift
      (fun p : DayPre X (dayTensorObj Y Z) c.unop =>
        Quot.lift
          (fun r : DayPre Y Z p.2.1 =>
            Quot.mk (DayRel (dayTensorObj X Y) Z c.unop)
              ⟨p.1 * r.1, r.2.1,
                ⟨p.2.2.1.down.trans ((day_mul_le_mul_left r.2.2.1.down p.1).trans
                  (mul_assoc p.1 r.1 r.2.1).ge)⟩,
                Quot.mk (DayRel X Y (p.1 * r.1)) ⟨p.1, r.1, ⟨le_rfl⟩, p.2.2.2.1, r.2.2.2.1⟩,
                r.2.2.2.2⟩)
          (fun _ _ h =>
            dayAssocInv_inner_respects X Y Z c.unop p.1 p.2.1 p.2.2.1.down p.2.2.2.1 h)
          p.2.2.2.2)
      (fun _ _ h => dayAssocInv_outer_respects X Y Z c.unop h)
  naturality _ _ f := dayAssocInv_nat X Y Z f

private lemma dayAssoc_hom_inv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) : dayAssocHom X Y Z ≫ dayAssocInv X Y Z = 𝟙 _ := by
  apply day_hom_ext; intro c u
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨d, e, ⟨h1⟩, u1, w⟩
    induction u1 using Quot.ind with
    | _ r =>
      rcases r with ⟨a, b, ⟨h2⟩, x, y⟩
      have hw : w = Z.map (homOfLE (le_rfl : e ≤ e)).op w := by
        change w = Z.map (𝟙 (op e)) w; rw [Z.map_id]; rfl
      have hrel : (Quot.mk (DayRel X Y d) ⟨a, b, ⟨h2⟩, x, y⟩ :
          (dayTensorObj X Y).obj (op d)) =
          (dayTensorObj X Y).map (homOfLE h2).op
            (Quot.mk (DayRel X Y (a * b)) ⟨a, b, ⟨le_rfl⟩, x, y⟩) := rfl
      exact Quot.sound ⟨h2, le_rfl, hrel, hw⟩

private lemma dayAssoc_inv_hom {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) : dayAssocInv X Y Z ≫ dayAssocHom X Y Z = 𝟙 _ := by
  apply day_hom_ext; intro c u
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨a, d, ⟨h1⟩, x, u1⟩
    induction u1 using Quot.ind with
    | _ r =>
      rcases r with ⟨b, e, ⟨h2⟩, y, w⟩
      have hx : x = X.map (homOfLE (le_rfl : a ≤ a)).op x := by
        change x = X.map (𝟙 (op a)) x; rw [X.map_id]; rfl
      have hrel : (Quot.mk (DayRel Y Z d) ⟨b, e, ⟨h2⟩, y, w⟩ :
          (dayTensorObj Y Z).obj (op d)) =
          (dayTensorObj Y Z).map (homOfLE h2).op
            (Quot.mk (DayRel Y Z (b * e)) ⟨b, e, ⟨le_rfl⟩, y, w⟩) := rfl
      exact Quot.sound ⟨le_rfl, h2, hx, hrel⟩

private def dayAssociator {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) :
    dayTensorObj (dayTensorObj X Y) Z ≅ dayTensorObj X (dayTensorObj Y Z) :=
  ⟨dayAssocHom X Y Z, dayAssocInv X Y Z, dayAssoc_hom_inv X Y Z, dayAssoc_inv_hom X Y Z⟩

private lemma dayTensorHom_app_mk {A : Type 0} [PartialOrder A] [CommMonoid A]
    {X1 X2 Y1 Y2 : DayCat A} (f : X1 ⟶ X2) (g : Y1 ⟶ Y2) (c : Aᵒᵖ)
    (a b : A) (h : c.unop ≤ a * b) (x : X1.obj (op a)) (y : Y1.obj (op b)) :
    (dayTensorHom f g).app c (Quot.mk (DayRel X1 Y1 c.unop) ⟨a, b, ⟨h⟩, x, y⟩) =
      Quot.mk (DayRel X2 Y2 c.unop) ⟨a, b, ⟨h⟩, f.app (op a) x, g.app (op b) y⟩ := rfl

private lemma dayBraidingHom_app_mk {A : Type 0} [PartialOrder A] [CommMonoid A]
    (X Y : DayCat A) (c : Aᵒᵖ) (a b : A) (h : c.unop ≤ a * b)
    (x : X.obj (op a)) (y : Y.obj (op b)) :
    (dayBraidingHom X Y).app c (Quot.mk (DayRel X Y c.unop) ⟨a, b, ⟨h⟩, x, y⟩) =
      Quot.mk (DayRel Y X c.unop)
        ⟨b, a, ⟨h.trans (mul_comm a b).le⟩, y, x⟩ := rfl

private lemma dayLeftUnitorHom_app_mk {A : Type 0} [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] (X : DayCat A) (c : Aᵒᵖ) (a b : A) (h : c.unop ≤ a * b)
    (e : (dayUnit A).obj (op a)) (y : X.obj (op b)) :
    (dayLeftUnitorHom X).app c (Quot.mk (DayRel (dayUnit A) X c.unop) ⟨a, b, ⟨h⟩, e, y⟩) =
      X.map (homOfLE (h.trans ((day_mul_le_mul_right (leOfHom e.down) b).trans
        (one_mul b).le))).op y := rfl

private lemma dayAssocHom_app_mk {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) (c : Aᵒᵖ) (d e : A) (h1 : c.unop ≤ d * e)
    (a b : A) (h2 : d ≤ a * b) (x : X.obj (op a)) (y : Y.obj (op b)) (w : Z.obj (op e)) :
    (dayAssocHom X Y Z).app c
      (Quot.mk (DayRel (dayTensorObj X Y) Z c.unop)
        ⟨d, e, ⟨h1⟩, Quot.mk (DayRel X Y d) ⟨a, b, ⟨h2⟩, x, y⟩, w⟩) =
      Quot.mk (DayRel X (dayTensorObj Y Z) c.unop)
        ⟨a, b * e, ⟨h1.trans ((day_mul_le_mul_right h2 e).trans (mul_assoc a b e).le)⟩, x,
          Quot.mk (DayRel Y Z (b * e)) ⟨b, e, ⟨le_rfl⟩, y, w⟩⟩ := rfl

private lemma dayAssocInv_app_mk {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) (c : Aᵒᵖ) (a d : A) (h1 : c.unop ≤ a * d)
    (b e : A) (h2 : d ≤ b * e) (x : X.obj (op a)) (y : Y.obj (op b)) (w : Z.obj (op e)) :
    (dayAssocInv X Y Z).app c
      (Quot.mk (DayRel X (dayTensorObj Y Z) c.unop)
        ⟨a, d, ⟨h1⟩, x, Quot.mk (DayRel Y Z d) ⟨b, e, ⟨h2⟩, y, w⟩⟩) =
      Quot.mk (DayRel (dayTensorObj X Y) Z c.unop)
        ⟨a * b, e, ⟨h1.trans ((day_mul_le_mul_left h2 a).trans (mul_assoc a b e).ge)⟩,
          Quot.mk (DayRel X Y (a * b)) ⟨a, b, ⟨le_rfl⟩, x, y⟩, w⟩ := rfl

private lemma dayComp_app {A : Type 0} [PartialOrder A] {X Y Z : DayCat A}
    (f : X ⟶ Y) (g : Y ⟶ Z) (c : Aᵒᵖ) (u : X.obj c) :
    (f ≫ g).app c u = g.app c (f.app c u) := rfl

private lemma dayId_app {A : Type 0} [PartialOrder A] (X : DayCat A) (c : Aᵒᵖ) (u : X.obj c) :
    (𝟙 X : X ⟶ X).app c u = u := rfl

private local instance instMonoidalDayCat (A : Type 0) [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] : MonoidalCategory (DayCat A) where
  tensorObj := dayTensorObj
  whiskerLeft X _ _ g := dayTensorHom (𝟙 X) g
  whiskerRight f Y := dayTensorHom f (𝟙 Y)
  tensorHom := dayTensorHom
  tensorUnit := dayUnit A
  associator := dayAssociator
  leftUnitor := dayLeftUnitor
  rightUnitor := dayRightUnitor
  tensorHom_def f g := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  id_tensorHom_id X Y := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  tensorHom_comp_tensorHom f1 f2 g1 g2 := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  whiskerLeft_id X Y := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  id_whiskerRight X Y := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  associator_naturality f1 f2 f3 := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨d, e, ⟨h1⟩, u1, w⟩
      induction u1 using Quot.ind with
      | _ r =>
        rcases r with ⟨a, b, ⟨h2⟩, x, y⟩
        have hL := (dayComp_app (dayTensorHom (dayTensorHom f1 f2) f3)
            (dayAssocHom _ _ _) c _).trans
          ((congrArg ((dayAssocHom _ _ _).app c)
            ((dayTensorHom_app_mk _ _ _ _ _ _ _ _).trans
              (congrArg (fun t => Quot.mk (DayRel (dayTensorObj _ _) _ c.unop)
                ⟨d, e, ⟨h1⟩, t, f3.app (op e) w⟩)
                (dayTensorHom_app_mk f1 f2 (op d) a b h2 x y)))).trans
            (dayAssocHom_app_mk _ _ _ c d e h1 a b h2 _ _ _))
        have hR := (dayComp_app (dayAssocHom _ _ _)
            (dayTensorHom f1 (dayTensorHom f2 f3)) c _).trans
          ((congrArg ((dayTensorHom f1 (dayTensorHom f2 f3)).app c)
            (dayAssocHom_app_mk _ _ _ c d e h1 a b h2 x y w)).trans
            ((dayTensorHom_app_mk _ _ _ _ _ _ _ _).trans
              (congrArg (fun t => Quot.mk (DayRel _ (dayTensorObj _ _) c.unop)
                ⟨a, b * e, ⟨h1.trans ((day_mul_le_mul_right h2 e).trans (mul_assoc a b e).le)⟩,
                  f1.app (op a) x, t⟩)
                (dayTensorHom_app_mk f2 f3 (op (b * e)) b e le_rfl y w))))
        exact hL.trans hR.symm
  leftUnitor_naturality f := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      exact (ConcreteCategory.congr_hom (f.naturality _) p.2.2.2.2).symm
  rightUnitor_naturality f := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      exact (ConcreteCategory.congr_hom (f.naturality _) p.2.2.2.1).symm
  pentagon W X Y Z := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨d1, a4, ⟨h1⟩, u1, v4⟩
      induction u1 using Quot.ind with
      | _ p2 =>
        rcases p2 with ⟨d2, a3, ⟨h2⟩, u2, v3⟩
        induction u2 using Quot.ind with
        | _ p3 =>
          rcases p3 with ⟨a1, a2, ⟨h3⟩, v1, v2⟩
          have hL1 : ((dayTensorHom (dayAssocHom W X Y) (𝟙 Z)).app c)
              (Quot.mk _ ⟨d1, a4, ⟨h1⟩, Quot.mk _ ⟨d2, a3, ⟨h2⟩,
                Quot.mk _ ⟨a1, a2, ⟨h3⟩, v1, v2⟩, v3⟩, v4⟩) =
              Quot.mk _ ⟨d1, a4, ⟨h1⟩,
                Quot.mk (DayRel W (dayTensorObj X Y) d1)
                  ⟨a1, a2 * a3, ⟨h2.trans ((day_mul_le_mul_right h3 a3).trans
                    (mul_assoc a1 a2 a3).le)⟩, v1,
                    Quot.mk (DayRel X Y (a2 * a3)) ⟨a2, a3, ⟨le_rfl⟩, v2, v3⟩⟩, v4⟩ :=
            (dayTensorHom_app_mk _ _ _ _ _ _ _ _).trans
              (congrArg (fun t => Quot.mk (DayRel (dayTensorObj W (dayTensorObj X Y)) Z c.unop)
                ⟨d1, a4, ⟨h1⟩, t, v4⟩)
                (dayAssocHom_app_mk W X Y (op d1) d2 a3 h2 a1 a2 h3 v1 v2 v3))
          have hL2 := (dayComp_app (dayTensorHom (dayAssocHom W X Y) (𝟙 Z))
              (dayAssocHom W (dayTensorObj X Y) Z ≫
                dayTensorHom (𝟙 W) (dayAssocHom X Y Z)) c _).trans
            ((congrArg _ hL1).trans
              ((dayComp_app (dayAssocHom W (dayTensorObj X Y) Z)
                (dayTensorHom (𝟙 W) (dayAssocHom X Y Z)) c _).trans
                ((congrArg _
                  (dayAssocHom_app_mk W (dayTensorObj X Y) Z c d1 a4 h1 _ _ _ _ _ _)).trans
                  ((dayTensorHom_app_mk (𝟙 W) (dayAssocHom X Y Z) c _ _ _ _ _).trans
                    (congrArg (fun t => Quot.mk (DayRel W (dayTensorObj X (dayTensorObj Y Z))
                      c.unop) ⟨a1, (a2 * a3) * a4, ⟨h1.trans ((day_mul_le_mul_right (h2.trans
                        ((day_mul_le_mul_right h3 a3).trans (mul_assoc a1 a2 a3).le)) a4).trans
                        (mul_assoc a1 (a2 * a3) a4).le)⟩, v1, t⟩)
                      (dayAssocHom_app_mk X Y Z (op ((a2 * a3) * a4)) (a2 * a3) a4 le_rfl
                        a2 a3 le_rfl v2 v3 v4))))))
          have hR := (dayComp_app (dayAssocHom (dayTensorObj W X) Y Z)
              (dayAssocHom W X (dayTensorObj Y Z)) c _).trans
            ((congrArg _
              (dayAssocHom_app_mk (dayTensorObj W X) Y Z c d1 a4 h1 d2 a3 h2 _ v3 v4)).trans
              (dayAssocHom_app_mk W X (dayTensorObj Y Z) c d2 (a3 * a4) _ a1 a2 h3 v1 v2 _))
          have hv1 : v1 = W.map (homOfLE (le_rfl : a1 ≤ a1)).op v1 := by
            change v1 = W.map (𝟙 (op a1)) v1; rw [W.map_id]; rfl
          have hcL : c.unop ≤ a1 * ((a2 * a3) * a4) :=
            h1.trans ((day_mul_le_mul_right (h2.trans ((day_mul_le_mul_right h3 a3).trans
              (mul_assoc a1 a2 a3).le)) a4).trans (mul_assoc a1 (a2 * a3) a4).le)
          have hcR : c.unop ≤ a1 * (a2 * (a3 * a4)) :=
            (h1.trans ((day_mul_le_mul_right h2 a4).trans (mul_assoc d2 a3 a4).le)).trans
              ((day_mul_le_mul_right h3 (a3 * a4)).trans (mul_assoc a1 a2 (a3 * a4)).le)
          have hmid : (Quot.mk (DayRel W (dayTensorObj X (dayTensorObj Y Z)) c.unop)
              ⟨a1, (a2 * a3) * a4, ⟨hcL⟩, v1,
                Quot.mk (DayRel X (dayTensorObj Y Z) ((a2 * a3) * a4))
                  ⟨a2, a3 * a4, ⟨(mul_assoc a2 a3 a4).le⟩, v2,
                    Quot.mk (DayRel Y Z (a3 * a4)) ⟨a3, a4, ⟨le_rfl⟩, v3, v4⟩⟩⟩ :
              (dayTensorObj W (dayTensorObj X (dayTensorObj Y Z))).obj c) =
              Quot.mk (DayRel W (dayTensorObj X (dayTensorObj Y Z)) c.unop)
                ⟨a1, a2 * (a3 * a4), ⟨hcR⟩, v1,
                  Quot.mk (DayRel X (dayTensorObj Y Z) (a2 * (a3 * a4)))
                    ⟨a2, a3 * a4, ⟨le_rfl⟩, v2,
                      Quot.mk (DayRel Y Z (a3 * a4)) ⟨a3, a4, ⟨le_rfl⟩, v3, v4⟩⟩⟩ :=
            (Quot.sound ⟨le_rfl, (mul_assoc a2 a3 a4).le, hv1, rfl⟩).symm
          exact hL2.trans (hmid.trans hR.symm)
  triangle X Y := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨d, b, ⟨h1⟩, u1, y⟩
      induction u1 using Quot.ind with
      | _ r =>
        rcases r with ⟨a, e, ⟨h2⟩, x, ⟨he⟩⟩
        have hda : d ≤ a := h2.trans ((day_mul_le_mul_left (leOfHom he) a).trans (mul_one a).le)
        have hcb : c.unop ≤ a * b := h1.trans (day_mul_le_mul_right hda b)
        have heb : e * b ≤ b := (day_mul_le_mul_right (leOfHom he) b).trans (one_mul b).le
        have hL := (dayComp_app (dayAssocHom X (dayUnit A) Y)
            (dayTensorHom (𝟙 X) (dayLeftUnitorHom Y)) c _).trans
          ((congrArg _ (dayAssocHom_app_mk X (dayUnit A) Y c d b h1 a e h2 x ⟨he⟩ y)).trans
            ((dayTensorHom_app_mk (𝟙 X) (dayLeftUnitorHom Y) c _ _ _ _ _).trans
              (congrArg (fun t => Quot.mk (DayRel X Y c.unop)
                ⟨a, e * b, ⟨h1.trans ((day_mul_le_mul_right h2 b).trans (mul_assoc a e b).le)⟩,
                  x, t⟩)
                (dayLeftUnitorHom_app_mk Y (op (e * b)) e b le_rfl ⟨he⟩ y))))
        have hR := (dayTensorHom_app_mk (dayRightUnitor X).hom (𝟙 Y) c d b h1 _ y).trans
          (congrArg (fun t => Quot.mk (DayRel X Y c.unop) ⟨d, b, ⟨h1⟩, t, y⟩)
            ((dayComp_app (dayBraidingHom X (dayUnit A)) (dayLeftUnitorHom X) (op d) _).trans
              ((congrArg _ (dayBraidingHom_app_mk X (dayUnit A) (op d) a e h2 x ⟨he⟩)).trans
                (dayLeftUnitorHom_app_mk X (op d) e a _ ⟨he⟩ x))))
        let mid : DayPre X Y c.unop := ⟨a, b, ⟨hcb⟩, x, y⟩
        have hy : y = Y.map (homOfLE (le_rfl : b ≤ b)).op y := by
          change y = Y.map (𝟙 (op b)) y; rw [Y.map_id]; rfl
        have hx : x = X.map (homOfLE (le_rfl : a ≤ a)).op x := by
          change x = X.map (𝟙 (op a)) x; rw [X.map_id]; rfl
        have r1 : DayRel X Y c.unop mid ⟨d, b, ⟨h1⟩, X.map (homOfLE hda).op x, y⟩ :=
          ⟨hda, le_rfl, rfl, hy⟩
        have r2 : DayRel X Y c.unop mid
            ⟨a, e * b, ⟨h1.trans ((day_mul_le_mul_right h2 b).trans (mul_assoc a e b).le)⟩,
              x, Y.map (homOfLE heb).op y⟩ :=
          ⟨le_rfl, heb, hx, rfl⟩
        exact hL.trans (((Quot.sound r2).symm.trans (Quot.sound r1)).trans hR.symm)

private local instance instSymmetricDayCat (A : Type 0) [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] : SymmetricCategory (DayCat A) where
  braiding := dayBraiding
  braiding_naturality_right X Y Z f := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  braiding_naturality_left f Z := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  hexagon_forward X Y Z := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨d, a3, ⟨h1⟩, u1, v3⟩
      induction u1 using Quot.ind with
      | _ r =>
        rcases r with ⟨a1, a2, ⟨h2⟩, v1, v2⟩
        have hL := (dayComp_app (dayAssocHom X Y Z)
            (dayBraidingHom X (dayTensorObj Y Z) ≫ dayAssocHom Y Z X) c _).trans
          ((congrArg _ (dayAssocHom_app_mk X Y Z c d a3 h1 a1 a2 h2 v1 v2 v3)).trans
            ((dayComp_app (dayBraidingHom X (dayTensorObj Y Z)) (dayAssocHom Y Z X) c _).trans
              ((congrArg _ (dayBraidingHom_app_mk X (dayTensorObj Y Z) c a1 (a2 * a3) _ v1 _)).trans
                (dayAssocHom_app_mk Y Z X c (a2 * a3) a1 _ a2 a3 le_rfl v2 v3 v1))))
        have hR1 : ((dayTensorHom (dayBraidingHom X Y) (𝟙 Z)).app c)
            (Quot.mk _ ⟨d, a3, ⟨h1⟩, Quot.mk _ ⟨a1, a2, ⟨h2⟩, v1, v2⟩, v3⟩) =
            Quot.mk _ ⟨d, a3, ⟨h1⟩,
              Quot.mk (DayRel Y X d) ⟨a2, a1, ⟨h2.trans (mul_comm a1 a2).le⟩, v2, v1⟩, v3⟩ :=
          (dayTensorHom_app_mk _ _ _ _ _ _ _ _).trans
            (congrArg (fun t => Quot.mk (DayRel (dayTensorObj Y X) Z c.unop) ⟨d, a3, ⟨h1⟩, t, v3⟩)
              (dayBraidingHom_app_mk X Y (op d) a1 a2 h2 v1 v2))
        have hR := (dayComp_app (dayTensorHom (dayBraidingHom X Y) (𝟙 Z))
            (dayAssocHom Y X Z ≫ dayTensorHom (𝟙 Y) (dayBraidingHom X Z)) c _).trans
          ((congrArg _ hR1).trans
            ((dayComp_app (dayAssocHom Y X Z) (dayTensorHom (𝟙 Y) (dayBraidingHom X Z)) c _).trans
              ((congrArg _ (dayAssocHom_app_mk Y X Z c d a3 h1 a2 a1 _ v2 v1 v3)).trans
                ((dayTensorHom_app_mk (𝟙 Y) (dayBraidingHom X Z) c _ _ _ _ _).trans
                  (congrArg (fun t => Quot.mk (DayRel Y (dayTensorObj Z X) c.unop)
                    ⟨a2, a1 * a3, ⟨h1.trans ((day_mul_le_mul_right (h2.trans (mul_comm a1 a2).le)
                      a3).trans (mul_assoc a2 a1 a3).le)⟩, v2, t⟩)
                    (dayBraidingHom_app_mk X Z (op (a1 * a3)) a1 a3 le_rfl v1 v3))))))
        have hv2 : v2 = Y.map (homOfLE (le_rfl : a2 ≤ a2)).op v2 := by
          change v2 = Y.map (𝟙 (op a2)) v2; rw [Y.map_id]; rfl
        have hcL : c.unop ≤ a2 * (a3 * a1) :=
          ((h1.trans ((day_mul_le_mul_right h2 a3).trans (mul_assoc a1 a2 a3).le)).trans
            (mul_comm a1 (a2 * a3)).le).trans (mul_assoc a2 a3 a1).le
        have hcR : c.unop ≤ a2 * (a1 * a3) :=
          h1.trans ((day_mul_le_mul_right (h2.trans (mul_comm a1 a2).le) a3).trans
            (mul_assoc a2 a1 a3).le)
        have hmid : (Quot.mk (DayRel Y (dayTensorObj Z X) c.unop)
            ⟨a2, a3 * a1, ⟨hcL⟩, v2,
              Quot.mk (DayRel Z X (a3 * a1)) ⟨a3, a1, ⟨le_rfl⟩, v3, v1⟩⟩ :
            (dayTensorObj Y (dayTensorObj Z X)).obj c) =
            Quot.mk (DayRel Y (dayTensorObj Z X) c.unop)
              ⟨a2, a1 * a3, ⟨hcR⟩, v2,
                Quot.mk (DayRel Z X (a1 * a3)) ⟨a3, a1, ⟨(mul_comm a1 a3).le⟩, v3, v1⟩⟩ :=
          Quot.sound ⟨le_rfl, (mul_comm a1 a3).le, hv2, rfl⟩
        exact hL.trans (hmid.trans hR.symm)
  hexagon_reverse X Y Z := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨a1, d, ⟨h1⟩, v1, u1⟩
      induction u1 using Quot.ind with
      | _ r =>
        rcases r with ⟨a2, a3, ⟨h2⟩, v2, v3⟩
        have hL := (dayComp_app (dayAssocInv X Y Z)
            (dayBraidingHom (dayTensorObj X Y) Z ≫ dayAssocInv Z X Y) c _).trans
          ((congrArg _ (dayAssocInv_app_mk X Y Z c a1 d h1 a2 a3 h2 v1 v2 v3)).trans
            ((dayComp_app (dayBraidingHom (dayTensorObj X Y) Z) (dayAssocInv Z X Y) c _).trans
              ((congrArg _ (dayBraidingHom_app_mk (dayTensorObj X Y) Z c (a1 * a2) a3 _ _ v3)).trans
                (dayAssocInv_app_mk Z X Y c a3 (a1 * a2) _ a1 a2 le_rfl v3 v1 v2))))
        have hR1 : ((dayTensorHom (𝟙 X) (dayBraidingHom Y Z)).app c)
            (Quot.mk _ ⟨a1, d, ⟨h1⟩, v1, Quot.mk _ ⟨a2, a3, ⟨h2⟩, v2, v3⟩⟩) =
            Quot.mk _ ⟨a1, d, ⟨h1⟩, v1,
              Quot.mk (DayRel Z Y d) ⟨a3, a2, ⟨h2.trans (mul_comm a2 a3).le⟩, v3, v2⟩⟩ :=
          (dayTensorHom_app_mk _ _ _ _ _ _ _ _).trans
            (congrArg (fun t => Quot.mk (DayRel X (dayTensorObj Z Y) c.unop) ⟨a1, d, ⟨h1⟩, v1, t⟩)
              (dayBraidingHom_app_mk Y Z (op d) a2 a3 h2 v2 v3))
        have hR := (dayComp_app (dayTensorHom (𝟙 X) (dayBraidingHom Y Z))
            (dayAssocInv X Z Y ≫ dayTensorHom (dayBraidingHom X Z) (𝟙 Y)) c _).trans
          ((congrArg _ hR1).trans
            ((dayComp_app (dayAssocInv X Z Y) (dayTensorHom (dayBraidingHom X Z) (𝟙 Y)) c _).trans
              ((congrArg _ (dayAssocInv_app_mk X Z Y c a1 d h1 a3 a2 _ v1 v3 v2)).trans
                ((dayTensorHom_app_mk (dayBraidingHom X Z) (𝟙 Y) c _ _ _ _ _).trans
                  (congrArg (fun t => Quot.mk (DayRel (dayTensorObj Z X) Y c.unop)
                    ⟨a1 * a3, a2, ⟨h1.trans ((day_mul_le_mul_left (h2.trans (mul_comm a2 a3).le)
                      a1).trans (mul_assoc a1 a3 a2).ge)⟩, t, v2⟩)
                    (dayBraidingHom_app_mk X Z (op (a1 * a3)) a1 a3 le_rfl v1 v3))))))
        have hv2 : v2 = Y.map (homOfLE (le_rfl : a2 ≤ a2)).op v2 := by
          change v2 = Y.map (𝟙 (op a2)) v2; rw [Y.map_id]; rfl
        have hcL : c.unop ≤ (a3 * a1) * a2 :=
          ((h1.trans ((day_mul_le_mul_left h2 a1).trans (mul_assoc a1 a2 a3).ge)).trans
            (mul_comm (a1 * a2) a3).le).trans (mul_assoc a3 a1 a2).ge
        have hcR : c.unop ≤ (a1 * a3) * a2 :=
          h1.trans ((day_mul_le_mul_left (h2.trans (mul_comm a2 a3).le) a1).trans
            (mul_assoc a1 a3 a2).ge)
        have hmid : (Quot.mk (DayRel (dayTensorObj Z X) Y c.unop)
            ⟨a3 * a1, a2, ⟨hcL⟩,
              Quot.mk (DayRel Z X (a3 * a1)) ⟨a3, a1, ⟨le_rfl⟩, v3, v1⟩, v2⟩ :
            (dayTensorObj (dayTensorObj Z X) Y).obj c) =
            Quot.mk (DayRel (dayTensorObj Z X) Y c.unop)
              ⟨a1 * a3, a2, ⟨hcR⟩,
                Quot.mk (DayRel Z X (a1 * a3)) ⟨a3, a1, ⟨(mul_comm a1 a3).le⟩, v3, v1⟩, v2⟩ :=
          Quot.sound ⟨(mul_comm a1 a3).le, le_rfl, rfl, hv2⟩
        exact hL.trans (hmid.trans hR.symm)
  symmetry X Y := dayBraiding_involution X Y

/-! #### Internal Hom & `MonoidalClosed (DayCat A)` -/

private abbrev DayIhomElem {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Z : DayCat A) (b : A) : Type 0 :=
  { φ : ∀ a : A, X.obj (op a) → Z.obj (op (a * b)) //
      ∀ {a' a : A} (h : a' ≤ a) (u : X.obj (op a)),
        φ a' (X.map (homOfLE h).op u) = Z.map (homOfLE (day_mul_le_mul_right h b)).op (φ a u) }

private lemma dayIhomObj_map_prop {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Z : DayCat A) {b1 b2 : A} (hb : b2 ≤ b1) (φ : DayIhomElem X Z b1)
    {a' a : A} (ha : a' ≤ a) (u : X.obj (op a)) :
    Z.map (homOfLE (day_mul_le_mul_left hb a')).op (φ.1 a' (X.map (homOfLE ha).op u)) =
      Z.map (homOfLE (day_mul_le_mul_right ha b2)).op
        (Z.map (homOfLE (day_mul_le_mul_left hb a)).op (φ.1 a u)) := by
  rw [φ.2 ha u]
  change (Z.map _ ≫ Z.map _) (φ.1 a u) = (Z.map _ ≫ Z.map _) (φ.1 a u)
  rw [← Z.map_comp, ← Z.map_comp]; rfl

private lemma dayIhomObj_map_id {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Z : DayCat A) (b : Aᵒᵖ) :
    (↾(fun (φ : DayIhomElem X Z b.unop) =>
      (⟨fun a u => Z.map (homOfLE (day_mul_le_mul_left (leOfHom (𝟙 b).unop) a)).op (φ.1 a u),
        fun ha u => dayIhomObj_map_prop X Z (leOfHom (𝟙 b).unop) φ ha u⟩ :
        DayIhomElem X Z b.unop)) : DayIhomElem X Z b.unop ⟶ DayIhomElem X Z b.unop) = 𝟙 _ := by
  ext φ a u
  change Z.map (𝟙 (op (a * b.unop))) (φ.1 a u) = φ.1 a u
  rw [Z.map_id]; rfl

private lemma dayIhomObj_map_comp {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Z : DayCat A) {b1 b2 b3 : Aᵒᵖ} (f : b1 ⟶ b2) (g : b2 ⟶ b3) :
    (↾(fun (φ : DayIhomElem X Z b1.unop) =>
      (⟨fun a u => Z.map (homOfLE (day_mul_le_mul_left (leOfHom (f ≫ g).unop) a)).op (φ.1 a u),
        fun ha u => dayIhomObj_map_prop X Z (leOfHom (f ≫ g).unop) φ ha u⟩ :
        DayIhomElem X Z b3.unop)) : DayIhomElem X Z b1.unop ⟶ DayIhomElem X Z b3.unop) =
    (↾(fun (φ : DayIhomElem X Z b1.unop) =>
      (⟨fun a u => Z.map (homOfLE (day_mul_le_mul_left (leOfHom f.unop) a)).op (φ.1 a u),
        fun ha u => dayIhomObj_map_prop X Z (leOfHom f.unop) φ ha u⟩ :
        DayIhomElem X Z b2.unop)) : DayIhomElem X Z b1.unop ⟶ DayIhomElem X Z b2.unop) ≫
    (↾(fun (φ : DayIhomElem X Z b2.unop) =>
      (⟨fun a u => Z.map (homOfLE (day_mul_le_mul_left (leOfHom g.unop) a)).op (φ.1 a u),
        fun ha u => dayIhomObj_map_prop X Z (leOfHom g.unop) φ ha u⟩ :
        DayIhomElem X Z b3.unop)) : DayIhomElem X Z b2.unop ⟶ DayIhomElem X Z b3.unop) := by
  ext φ a u
  change Z.map _ (φ.1 a u) = (Z.map _ ≫ Z.map _) (φ.1 a u)
  rw [← Z.map_comp]; rfl

private def dayIhomObj {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Z : DayCat A) : DayCat A where
  obj b := DayIhomElem X Z b.unop
  map {b1 _} f :=
    ↾fun (φ : DayIhomElem X Z b1.unop) =>
      ⟨fun a u => Z.map (homOfLE (day_mul_le_mul_left (leOfHom f.unop) a)).op (φ.1 a u),
        fun ha u => dayIhomObj_map_prop X Z (leOfHom f.unop) φ ha u⟩
  map_id b := dayIhomObj_map_id X Z b
  map_comp f g := dayIhomObj_map_comp X Z f g

private lemma dayIhomMap_prop {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Z1 Z2 : DayCat A} (g : Z1 ⟶ Z2) (b : A) (φ : DayIhomElem X Z1 b)
    {a' a : A} (ha : a' ≤ a) (u : X.obj (op a)) :
    g.app (op (a' * b)) (φ.1 a' (X.map (homOfLE ha).op u)) =
      Z2.map (homOfLE (day_mul_le_mul_right ha b)).op (g.app (op (a * b)) (φ.1 a u)) := by
  rw [φ.2 ha u]
  exact ConcreteCategory.congr_hom (g.naturality (homOfLE (day_mul_le_mul_right ha b)).op) (φ.1 a u)

private def dayIhomMapApp {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Z1 Z2 : DayCat A} (g : Z1 ⟶ Z2) (b : Aᵒᵖ) :
    (dayIhomObj X Z1).obj b ⟶ (dayIhomObj X Z2).obj b :=
  ↾(fun (φ : DayIhomElem X Z1 b.unop) =>
    (⟨fun a u => g.app (op (a * b.unop)) (φ.1 a u),
      fun ha u => dayIhomMap_prop X g b.unop φ ha u⟩ : DayIhomElem X Z2 b.unop))

private lemma dayIhomMap_nat {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Z1 Z2 : DayCat A} (g : Z1 ⟶ Z2) {b1 b2 : Aᵒᵖ} (f : b1 ⟶ b2) :
    (dayIhomObj X Z1).map f ≫ dayIhomMapApp X g b2 =
      dayIhomMapApp X g b1 ≫ (dayIhomObj X Z2).map f := by
  ext φ
  apply Subtype.ext
  funext a u
  exact ConcreteCategory.congr_hom
    (g.naturality (homOfLE (day_mul_le_mul_left (leOfHom f.unop) a)).op) (φ.1 a u)

private def dayIhomMap {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Z1 Z2 : DayCat A} (g : Z1 ⟶ Z2) :
    dayIhomObj X Z1 ⟶ dayIhomObj X Z2 where
  app b := dayIhomMapApp X g b
  naturality _ _ f := dayIhomMap_nat X g f

private lemma dayIhom_map_id {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Z : DayCat A) : dayIhomMap X (𝟙 Z) = 𝟙 (dayIhomObj X Z) := by
  apply day_hom_ext; intro b φ; apply Subtype.ext; funext a u; rfl

private lemma dayIhom_map_comp {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Z1 Z2 Z3 : DayCat A} (f : Z1 ⟶ Z2) (g : Z2 ⟶ Z3) :
    dayIhomMap X (f ≫ g) = dayIhomMap X f ≫ dayIhomMap X g := by
  apply day_hom_ext; intro b φ; apply Subtype.ext; funext a u; rfl

private def dayIhom {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : DayCat A ⥤ DayCat A where
  obj := dayIhomObj X
  map g := dayIhomMap X g
  map_id := dayIhom_map_id X
  map_comp := dayIhom_map_comp X

private def dayIhomVal {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Z : DayCat A} {b : A} (φ : (dayIhomObj X Z).obj (op b)) : DayIhomElem X Z b := φ

private lemma dayAdjTo_prop {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (α : dayTensorObj X Y ⟶ Z) (b : A) (v : Y.obj (op b))
    {a' a : A} (ha : a' ≤ a) (u : X.obj (op a)) :
    α.app (op (a' * b))
      (Quot.mk (DayRel X Y (a' * b)) ⟨a', b, ⟨le_rfl⟩, X.map (homOfLE ha).op u, v⟩) =
    Z.map (homOfLE (day_mul_le_mul_right ha b)).op
      (α.app (op (a * b)) (Quot.mk (DayRel X Y (a * b)) ⟨a, b, ⟨le_rfl⟩, u, v⟩)) := by
  have hnat := ConcreteCategory.congr_hom
    (α.naturality (homOfLE (day_mul_le_mul_right ha b)).op)
    (Quot.mk (DayRel X Y (a * b)) ⟨a, b, ⟨le_rfl⟩, u, v⟩)
  have hv : v = Y.map (homOfLE (le_rfl : b ≤ b)).op v := by
    change v = Y.map (𝟙 (op b)) v; rw [Y.map_id]; rfl
  have hq : (Quot.mk (DayRel X Y (a' * b)) ⟨a', b, ⟨le_rfl⟩, X.map (homOfLE ha).op u, v⟩ :
      (dayTensorObj X Y).obj (op (a' * b))) =
      (dayTensorObj X Y).map (homOfLE (day_mul_le_mul_right ha b)).op
        (Quot.mk (DayRel X Y (a * b)) ⟨a, b, ⟨le_rfl⟩, u, v⟩) :=
    (Quot.sound ⟨ha, le_rfl, rfl, hv⟩).symm
  exact (congrArg (α.app (op (a' * b))) hq).trans hnat

private def dayAdjToApp {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (α : dayTensorObj X Y ⟶ Z) (b : Aᵒᵖ) :
    Y.obj b ⟶ (dayIhomObj X Z).obj b :=
  ↾(fun v =>
    (⟨fun a u => α.app (op (a * b.unop)) (Quot.mk _ ⟨a, b.unop, ⟨le_rfl⟩, u, v⟩),
      fun ha u => dayAdjTo_prop α b.unop v ha u⟩ : DayIhomElem X Z b.unop))

private lemma dayAdjTo_nat {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (α : dayTensorObj X Y ⟶ Z) {b1 b2 : Aᵒᵖ} (hb : b1 ⟶ b2) :
    Y.map hb ≫ dayAdjToApp α b2 = dayAdjToApp α b1 ≫ (dayIhomObj X Z).map hb := by
  ext v
  apply Subtype.ext
  funext a u
  have hnat := ConcreteCategory.congr_hom
    (α.naturality (homOfLE (day_mul_le_mul_left (leOfHom hb.unop) a)).op)
    (Quot.mk (DayRel X Y (a * b1.unop)) ⟨a, b1.unop, ⟨le_rfl⟩, u, v⟩)
  have hu : u = X.map (homOfLE (le_rfl : a ≤ a)).op u := by
    change u = X.map (𝟙 (op a)) u; rw [X.map_id]; rfl
  have hq : (Quot.mk (DayRel X Y (a * b2.unop)) ⟨a, b2.unop, ⟨le_rfl⟩, u, Y.map hb v⟩ :
      (dayTensorObj X Y).obj (op (a * b2.unop))) =
      (dayTensorObj X Y).map (homOfLE (day_mul_le_mul_left (leOfHom hb.unop) a)).op
        (Quot.mk (DayRel X Y (a * b1.unop)) ⟨a, b1.unop, ⟨le_rfl⟩, u, v⟩) :=
    (Quot.sound ⟨le_rfl, leOfHom hb.unop, hu, rfl⟩).symm
  exact (congrArg (α.app (op (a * b2.unop))) hq).trans hnat

private def dayAdjTo {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (α : dayTensorObj X Y ⟶ Z) : Y ⟶ dayIhomObj X Z where
  app b := dayAdjToApp α b
  naturality _ _ hb := dayAdjTo_nat α hb

private lemma dayAdjFrom_respects {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (β : Y ⟶ dayIhomObj X Z) (c : A) {p q : DayPre X Y c}
    (hr : DayRel X Y c p q) :
    Z.map (homOfLE p.2.2.1.down).op
      ((dayIhomVal (β.app (op p.2.1) p.2.2.2.2)).1 p.1 p.2.2.2.1) =
    Z.map (homOfLE q.2.2.1.down).op
      ((dayIhomVal (β.app (op q.2.1) q.2.2.2.2)).1 q.1 q.2.2.2.1) := by
  rcases hr with ⟨ha, hb, hu, hv⟩
  rw [hu, hv]
  have h1 := ConcreteCategory.congr_hom (β.naturality (homOfLE hb).op) p.2.2.2.2
  have h2 := congrFun (congrFun (congrArg (fun x => (dayIhomVal x).1) h1) q.1)
    (X.map (homOfLE ha).op p.2.2.2.1)
  change (dayIhomVal (β.app (op q.2.1) (Y.map (homOfLE hb).op p.2.2.2.2))).1 q.1 _ =
    Z.map (homOfLE (day_mul_le_mul_left hb q.1)).op
      ((dayIhomVal (β.app (op p.2.1) p.2.2.2.2)).1 q.1 (X.map (homOfLE ha).op p.2.2.2.1)) at h2
  rw [h2, (dayIhomVal (β.app (op p.2.1) p.2.2.2.2)).2 ha p.2.2.2.1]
  change Z.map _ _ = (Z.map _ ≫ Z.map _ ≫ Z.map _) _
  rw [← Z.map_comp, ← Z.map_comp]; rfl

private lemma dayAdjFrom_nat {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (β : Y ⟶ dayIhomObj X Z) {c1 c2 : Aᵒᵖ} (h : c1 ⟶ c2) :
    (dayTensorObj X Y).map h ≫
      (↾Quot.lift
        (fun p : DayPre X Y c2.unop =>
          Z.map (homOfLE p.2.2.1.down).op
            ((dayIhomVal (β.app (op p.2.1) p.2.2.2.2)).1 p.1 p.2.2.2.1))
        (fun _ _ hr => dayAdjFrom_respects β c2.unop hr)) =
    (↾Quot.lift
      (fun p : DayPre X Y c1.unop =>
        Z.map (homOfLE p.2.2.1.down).op
          ((dayIhomVal (β.app (op p.2.1) p.2.2.2.2)).1 p.1 p.2.2.2.1))
      (fun _ _ hr => dayAdjFrom_respects β c1.unop hr)) ≫ Z.map h := by
  ext u
  induction u using Quot.ind with
  | _ p =>
    change Z.map _ _ = (Z.map _ ≫ Z.map h) _
    rw [← Z.map_comp]; rfl

private def dayAdjFrom {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (β : Y ⟶ dayIhomObj X Z) : dayTensorObj X Y ⟶ Z where
  app c :=
    ↾Quot.lift
      (fun p : DayPre X Y c.unop =>
        Z.map (homOfLE p.2.2.1.down).op
          ((dayIhomVal (β.app (op p.2.1) p.2.2.2.2)).1 p.1 p.2.2.2.1))
      (fun _ _ hr => dayAdjFrom_respects β c.unop hr)
  naturality _ _ h := dayAdjFrom_nat β h

private lemma dayAdj_left_inv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (α : dayTensorObj X Y ⟶ Z) : dayAdjFrom (dayAdjTo α) = α := by
  apply day_hom_ext; intro c u
  induction u using Quot.ind with
  | _ p =>
    rcases p with ⟨a, b, ⟨h⟩, x, y⟩
    have hnat := ConcreteCategory.congr_hom (α.naturality (homOfLE h).op)
      (Quot.mk (DayRel X Y (a * b)) ⟨a, b, ⟨le_rfl⟩, x, y⟩)
    exact hnat.symm

private lemma dayAdj_right_inv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    {X Y Z : DayCat A} (β : Y ⟶ dayIhomObj X Z) : dayAdjTo (dayAdjFrom β) = β := by
  apply day_hom_ext; intro b v
  apply Subtype.ext
  funext a u
  change Z.map (𝟙 (op (a * b.unop))) ((dayIhomVal (β.app b v)).1 a u) =
    (dayIhomVal (β.app b v)).1 a u
  rw [Z.map_id]; rfl

private def dayHomEquiv {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X Y Z : DayCat A) :
    ((tensorLeft X).obj Y ⟶ Z) ≃ (Y ⟶ (dayIhom X).obj Z) where
  toFun := dayAdjTo
  invFun := dayAdjFrom
  left_inv := dayAdj_left_inv
  right_inv := dayAdj_right_inv

private lemma dayHomEquiv_nat_left {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Y1 Y2 Z : DayCat A} (f : Y1 ⟶ Y2) (g : (tensorLeft X).obj Y2 ⟶ Z) :
    dayHomEquiv X Y1 Z ((tensorLeft X).map f ≫ g) = f ≫ dayHomEquiv X Y2 Z g := by
  apply day_hom_ext; intro b v; apply Subtype.ext; funext a u; rfl

private lemma dayHomEquiv_nat_right {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) {Y Z1 Z2 : DayCat A} (f : (tensorLeft X).obj Y ⟶ Z1) (g : Z1 ⟶ Z2) :
    dayHomEquiv X Y Z2 (f ≫ g) = dayHomEquiv X Y Z1 f ≫ (dayIhom X).map g := by
  apply day_hom_ext; intro b v; apply Subtype.ext; funext a u; rfl

private def dayTensorLeftAdj {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (X : DayCat A) : tensorLeft X ⊣ dayIhom X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := dayHomEquiv X
      homEquiv_naturality_left_symm := fun f g => by
        apply (dayHomEquiv X _ _).injective
        rw [Equiv.apply_symm_apply, dayHomEquiv_nat_left, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun f g => dayHomEquiv_nat_right X f g }

private local instance instMonoidalClosedDayCat (A : Type 0) [PartialOrder A] [CommMonoid A]
    [MulLeftMono A] : MonoidalClosed (DayCat A) where
  closed X := ⟨dayIhom X, dayTensorLeftAdj X⟩

/-! #### Cyclic permutation on an isolated representable object -/

private def dayRep {A : Type 0} [PartialOrder A] (t : A) : DayCat A :=
  uliftYoneda.{0}.obj t

private lemma cyclicPerm_isolated {A : Type 0} [PartialOrder A] [CommMonoid A] [MulLeftMono A]
    (t : A) (ht : ∀ a : A, a ≤ t ↔ a = t) :
    cyclicPerm (dayRep t) = 𝟙 _ := by
  have hsub : ∀ c : Aᵒᵖ, Subsingleton (((dayRep t ⊗ dayRep t) ⊗ dayRep t).obj c) := by
    let x : DayCat A := dayRep t
    change ∀ c : Aᵒᵖ, Subsingleton (((x ⊗ x) ⊗ x).obj c)
    intro c
    constructor
    intro u1 u2
    have hcanon : ∀ u : ((x ⊗ x) ⊗ x).obj c,
        ∃ h : c.unop ≤ (t * t) * t,
          u = Quot.mk (DayRel (dayTensorObj x x) x c.unop)
            ⟨t * t, t, ⟨h⟩,
              Quot.mk (DayRel x x (t * t)) ⟨t, t, ⟨le_rfl⟩, ULift.up (𝟙 t), ULift.up (𝟙 t)⟩,
              ULift.up (𝟙 t)⟩ := by
      intro u
      induction u using Quot.ind with
      | _ p =>
        rcases p with ⟨d, a3, ⟨h1⟩, u1, ⟨f3⟩⟩
        have ha3 : a3 = t := (ht a3).mp (leOfHom f3)
        cases ha3
        induction u1 using Quot.ind with
        | _ r =>
          rcases r with ⟨a1, a2, ⟨h2⟩, ⟨f1⟩, ⟨f2⟩⟩
          have ha1 : a1 = t := (ht a1).mp (leOfHom f1)
          have ha2 : a2 = t := (ht a2).mp (leOfHom f2)
          cases ha1; cases ha2
          have hc : c.unop ≤ (t * t) * t := h1.trans (day_mul_le_mul_right h2 t)
          refine ⟨hc, ?_⟩
          have hq : (Quot.mk (DayRel x x d) ⟨t, t, ⟨h2⟩, ULift.up f1, ULift.up f2⟩ :
              (dayTensorObj x x).obj (op d)) =
              (dayTensorObj x x).map (homOfLE h2).op
                (Quot.mk (DayRel x x (t * t)) ⟨t, t, ⟨le_rfl⟩, ULift.up (𝟙 t), ULift.up (𝟙 t)⟩) :=
            congrArg (Quot.mk _) (by
              have hf1 : (ULift.up f1 : x.obj (op t)) = ULift.up (𝟙 t) := uliftYoneda_poset_eq _ _
              have hf2 : (ULift.up f2 : x.obj (op t)) = ULift.up (𝟙 t) := uliftYoneda_poset_eq _ _
              rw [hf1, hf2])
          have hf3 : (ULift.up f3 : x.obj (op t)) =
              x.map (homOfLE (le_rfl : t ≤ t)).op (ULift.up (𝟙 t)) := uliftYoneda_poset_eq _ _
          exact (Quot.sound ⟨h2, le_rfl, hq, hf3⟩).symm
    obtain ⟨h1, hu1⟩ := hcanon u1
    obtain ⟨h2, hu2⟩ := hcanon u2
    rw [hu1, hu2]
  apply day_hom_ext; intro c u
  exact (hsub c).elim _ _

/-! ### Part 2.2: The concrete symmetric monoidal posets `PosetP` and `PosetM` -/

private inductive PosetP : Type 0 where
  | pow (n : ℕ)
  | zero
  | big

private def posetPLe (a b : PosetP) : Prop :=
  match a, b with
  | .pow m, .pow n => m = n
  | .zero, .zero => True
  | .zero, .big => True
  | .big, .big => True
  | _, _ => False

private local instance instPartialOrderPosetP : PartialOrder PosetP where
  le := posetPLe
  le_refl a := by cases a <;> trivial
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all [posetPLe]
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;> simp_all [posetPLe]

private def posetPMul (a b : PosetP) : PosetP :=
  match a, b with
  | .pow m, .pow n => .pow (m + n)
  | .pow _, .big => .big
  | .big, .pow _ => .big
  | _, _ => .zero

private local instance instCommMonoidPosetP : CommMonoid PosetP where
  mul := posetPMul
  one := .pow 0
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact congrArg PosetP.pow (Nat.add_assoc _ _ _)
  one_mul a := by
    cases a <;> first | rfl | exact congrArg PosetP.pow (Nat.zero_add _)
  mul_one a := by cases a <;> rfl
  mul_comm a b := by
    cases a <;> cases b <;>
      first | rfl | exact congrArg PosetP.pow (Nat.add_comm _ _)

private local instance instMulLeftMonoPosetP : MulLeftMono PosetP where
  elim a b c h := by
    cases a <;> cases b <;> cases c <;>
      first
      | exact False.elim h
      | trivial
      | exact h
      | (cases h; rfl)

private inductive PosetM : Type 0 where
  | pow (n : ℕ)
  | zero
  | seq (k : ℕ)

private def posetMLe (a b : PosetM) : Prop :=
  match a, b with
  | .pow m, .pow n => m = n
  | .zero, .zero => True
  | .zero, .seq _ => True
  | .seq i, .seq j => i ≤ j
  | _, _ => False

private local instance instPartialOrderPosetM : PartialOrder PosetM where
  le := posetMLe
  le_refl a := by
    cases a with
    | pow _ => rfl
    | zero => trivial
    | seq _ => exact le_rfl
  le_trans a b c h1 h2 := by
    cases a <;> cases b <;> cases c <;>
      first
      | exact False.elim h1
      | exact False.elim h2
      | trivial
      | exact Eq.trans h1 h2
      | exact le_trans h1 h2
  le_antisymm a b h1 h2 := by
    cases a <;> cases b <;>
      first
      | exact False.elim h1
      | exact False.elim h2
      | rfl
      | exact congrArg PosetM.pow h1
      | exact congrArg PosetM.seq (le_antisymm h1 h2)

private def posetMMul (a b : PosetM) : PosetM :=
  match a, b with
  | .pow m, .pow n => .pow (m + n)
  | .pow m, .seq k => if m ≤ k then .seq (k - m) else .zero
  | .seq k, .pow m => if m ≤ k then .seq (k - m) else .zero
  | _, _ => .zero

private local instance instCommMonoidPosetM : CommMonoid PosetM where
  mul := posetMMul
  one := .pow 0
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> dsimp only [HMul.hMul, Mul.mul, posetMMul] <;>
      (try split_ifs) <;> (try dsimp only [posetMMul]) <;> (try split_ifs) <;>
      first
      | rfl
      | omega
      | exact congrArg PosetM.pow (by omega)
      | exact congrArg PosetM.seq (by omega)
  one_mul a := by
    cases a with
    | pow n => exact congrArg PosetM.pow (Nat.zero_add n)
    | zero => rfl
    | seq k => simp only [HMul.hMul, Mul.mul, posetMMul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  mul_one a := by
    cases a with
    | pow _ => rfl
    | zero => rfl
    | seq k => simp only [HMul.hMul, Mul.mul, posetMMul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  mul_comm a b := by
    cases a <;> cases b <;> first | rfl | exact congrArg PosetM.pow (Nat.add_comm _ _)

private local instance instMulLeftMonoPosetM : MulLeftMono PosetM where
  elim a b c h := by
    cases a with
    | pow m =>
      cases b with
      | pow n1 =>
        cases c with
        | pow n2 => exact congrArg (m + ·) h
        | zero => exact False.elim h
        | seq _ => exact False.elim h
      | zero =>
        cases c with
        | pow _ => exact False.elim h
        | zero => trivial
        | seq k =>
          dsimp only [LE.le, instPartialOrderPosetM, posetMLe, HMul.hMul, Mul.mul,
            instCommMonoidPosetM, posetMMul]
          split_ifs <;> trivial
      | seq i =>
        cases c with
        | pow _ => exact False.elim h
        | zero => exact False.elim h
        | seq j =>
          dsimp only [LE.le, instPartialOrderPosetM, posetMLe, HMul.hMul, Mul.mul,
            instCommMonoidPosetM, posetMMul] at h ⊢
          split_ifs with h1 h2
          · exact Nat.sub_le_sub_right h m
          · exact False.elim (h2 (Nat.le_trans h1 h))
          · trivial
          · trivial
    | zero =>
      cases b <;> cases c <;> trivial
    | seq k =>
      cases b with
      | pow n1 =>
        cases c with
        | pow n2 =>
          have hn : n1 = n2 := h
          subst hn
          exact le_rfl
        | zero => exact False.elim h
        | seq _ => exact False.elim h
      | zero =>
        cases c with
        | pow _ => exact False.elim h
        | zero => trivial
        | seq _ => trivial
      | seq _ =>
        cases c with
        | pow _ => exact False.elim h
        | zero => exact False.elim h
        | seq _ => trivial

private def qPMFun (a : PosetM) : PosetP :=
  match a with
  | .pow n => .pow n
  | .zero => .zero
  | .seq _ => .big

private lemma qPM_mono : Monotone qPMFun := by
  intro a b h
  cases a <;> cases b <;>
    dsimp only [qPMFun, LE.le, instPartialOrderPosetM, instPartialOrderPosetP,
      posetMLe, posetPLe] at h ⊢
  all_goals
    first
    | exact False.elim h
    | trivial

private def qPM : PosetM →o PosetP := ⟨qPMFun, qPM_mono⟩

private lemma qPM_mul_le (a b : PosetM) : qPM (a * b) ≤ qPM a * qPM b := by
  cases a <;> cases b <;>
    dsimp only [qPM, OrderHom.coe_mk, qPMFun, LE.le, instPartialOrderPosetP, posetPLe,
      HMul.hMul, Mul.mul, instCommMonoidPosetM, instCommMonoidPosetP, posetMMul, posetPMul] <;>
    (try split_ifs) <;>
    first | rfl | trivial

private def secPMFun (p : PosetP) : PosetM :=
  match p with
  | .pow n => .pow n
  | .zero => .zero
  | .big => .seq 0

private lemma secPM_mono : Monotone secPMFun := by
  intro a b h
  cases a <;> cases b <;>
    dsimp only [secPMFun, LE.le, instPartialOrderPosetM, instPartialOrderPosetP,
      posetMLe, posetPLe] at h ⊢
  all_goals
    first
    | exact False.elim h
    | trivial
    | exact h
    | exact (le_rfl : (0 : ℕ) ≤ 0)

private lemma secPM_le (a : PosetM) : secPMFun (qPM a) ≤ a := by
  cases a with
  | pow _ => rfl
  | zero => trivial
  | seq k => exact Nat.zero_le k

private lemma qPM_secPM (p : PosetP) : qPM (secPMFun p) = p := by
  cases p <;> rfl

/-! ### Part 2.3: Fully faithful, colimit-preserving, strong symmetric monoidal `F_PM ⊣ G_PM` -/

private def F_PM : DayCat PosetP ⥤ DayCat PosetM where
  obj X := qPM.monotone.functor.op ⋙ X
  map f :=
    { app := fun m => f.app (op (qPM m.unop))
      naturality := fun _ _ h => f.naturality (qPM.monotone.functor.op.map h) }
  map_id _ := by apply day_hom_ext; intro m u; rfl
  map_comp _ _ := by apply day_hom_ext; intro m u; rfl

private abbrev SeqLim (Y : DayCat PosetM) : Type 0 :=
  { s : ∀ k : ℕ, Y.obj (op (.seq k)) //
      ∀ k : ℕ, Y.map (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op
        (s (k + 1)) = s k }

private def G_PM_obj_val (Y : DayCat PosetM) (p : PosetP) : Type 0 :=
  match p with
  | .pow n => Y.obj (op (.pow n))
  | .zero => Y.obj (op .zero)
  | .big => SeqLim Y

private lemma seqLim_zero_eq (Y : DayCat PosetM) (s : SeqLim Y) (k : ℕ) :
    Y.map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op (s.1 k) =
      Y.map (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op (s.1 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← s.2 k]
    change Y.map _ (s.1 (k + 1)) = (Y.map _ ≫ Y.map _) (s.1 (k + 1))
    rw [← Y.map_comp]; rfl

private def G_PM_obj_map (Y : DayCat PosetM) {p1 p2 : PosetP} (h : p2 ≤ p1) :
    G_PM_obj_val Y p1 → G_PM_obj_val Y p2 :=
  match p1, p2, h with
  | .pow m, .pow n, h => fun u => (show n = m from h).symm ▸ u
  | .zero, .zero, _ => id
  | .big, .zero, _ => fun s =>
      Y.map (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op (s.1 0)
  | .big, .big, _ => id

private lemma G_PM_obj_map_id (Y : DayCat PosetM) (p : PosetPᵒᵖ) :
    (↾G_PM_obj_map Y (leOfHom (𝟙 p).unop)) = 𝟙 (G_PM_obj_val Y p.unop) := by
  cases p with | op p => cases p <;> rfl

private lemma G_PM_obj_map_comp (Y : DayCat PosetM) {p1 p2 p3 : PosetPᵒᵖ}
    (f : p1 ⟶ p2) (g : p2 ⟶ p3) :
    (↾G_PM_obj_map Y (leOfHom (f ≫ g).unop)) =
      (↾G_PM_obj_map Y (leOfHom f.unop)) ≫ (↾G_PM_obj_map Y (leOfHom g.unop)) := by
  cases p1 with | op p1 =>
  cases p2 with | op p2 =>
  cases p3 with | op p3 =>
  have hf := leOfHom f.unop
  have hg := leOfHom g.unop
  cases p1 <;> cases p2 <;> cases p3 <;>
    first
    | exact False.elim hf
    | exact False.elim hg
    | (subst hf; subst hg; rfl)
    | rfl

private def G_PM_obj (Y : DayCat PosetM) : DayCat PosetP where
  obj p := G_PM_obj_val Y p.unop
  map f := ↾G_PM_obj_map Y (leOfHom f.unop)
  map_id p := G_PM_obj_map_id Y p
  map_comp f g := G_PM_obj_map_comp Y f g

private lemma G_PM_map_seq_prop {Y1 Y2 : DayCat PosetM} (g : Y1 ⟶ Y2) (s : SeqLim Y1) (k : ℕ) :
    Y2.map (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op
      (g.app (op (.seq (k + 1))) (s.1 (k + 1))) = g.app (op (.seq k)) (s.1 k) := by
  rw [← s.2 k]
  exact (ConcreteCategory.congr_hom
    (g.naturality (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op)
    (s.1 (k + 1))).symm

private def G_PM_map_app {Y1 Y2 : DayCat PosetM} (g : Y1 ⟶ Y2)
    (p : PosetP) : G_PM_obj_val Y1 p → G_PM_obj_val Y2 p :=
  match p with
  | .pow n => g.app (op (.pow n))
  | .zero => g.app (op .zero)
  | .big => fun s => ⟨fun k => g.app (op (.seq k)) (s.1 k), G_PM_map_seq_prop g s⟩

private lemma G_PM_map_nat {Y1 Y2 : DayCat PosetM} (g : Y1 ⟶ Y2) {p1 p2 : PosetPᵒᵖ}
    (f : p1 ⟶ p2) :
    (G_PM_obj Y1).map f ≫ (↾G_PM_map_app g p2.unop) =
      (↾G_PM_map_app g p1.unop) ≫ (G_PM_obj Y2).map f := by
  cases p1 with | op p1 =>
  cases p2 with | op p2 =>
  have hf := leOfHom f.unop
  cases p1 <;> cases p2 <;> simp_all [LE.le, posetPLe]
  · ext u; subst hf; rfl
  · ext u; rfl
  · ext s
    exact ConcreteCategory.congr_hom
      (g.naturality (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op) (s.1 0)
  · ext s; rfl

private def G_PM_map {Y1 Y2 : DayCat PosetM} (g : Y1 ⟶ Y2) : G_PM_obj Y1 ⟶ G_PM_obj Y2 where
  app p := ↾G_PM_map_app g p.unop
  naturality _ _ f := G_PM_map_nat g f

private lemma G_PM_map_id (Y : DayCat PosetM) : G_PM_map (𝟙 Y) = 𝟙 (G_PM_obj Y) := by
  apply day_hom_ext; intro p u; cases p with | op p => cases p <;> rfl

private lemma G_PM_map_comp {Y1 Y2 Y3 : DayCat PosetM} (f : Y1 ⟶ Y2) (g : Y2 ⟶ Y3) :
    G_PM_map (f ≫ g) = G_PM_map f ≫ G_PM_map g := by
  apply day_hom_ext; intro p u; cases p with | op p => cases p <;> rfl

private def G_PM : DayCat PosetM ⥤ DayCat PosetP where
  obj := G_PM_obj
  map := G_PM_map
  map_id := G_PM_map_id
  map_comp := G_PM_map_comp

/-! #### Adjunction `F_PM ⊣ G_PM`, full faithfulness, colimit preservation -/

private lemma adjPM_to_seq_prop {X : DayCat PosetP} {Y : DayCat PosetM}
    (α : F_PM.obj X ⟶ Y) (u : X.obj (op .big)) (k : ℕ) :
    Y.map (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op
      (α.app (op (.seq (k + 1))) u) = α.app (op (.seq k)) u := by
  have h := ConcreteCategory.congr_hom
    (α.naturality (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op) u
  have hid : (F_PM.obj X).map
      (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op u = u := by
    change X.map (𝟙 (op .big)) u = u; rw [X.map_id]; rfl
  exact h.symm.trans (congrArg (α.app (op (.seq k))) hid)

private def adjPM_to_app {X : DayCat PosetP} {Y : DayCat PosetM} (α : F_PM.obj X ⟶ Y)
    (p : PosetP) : X.obj (op p) → G_PM_obj_val Y p :=
  match p with
  | .pow n => α.app (op (.pow n))
  | .zero => α.app (op .zero)
  | .big => fun u => ⟨fun k => α.app (op (.seq k)) u, adjPM_to_seq_prop α u⟩

private lemma adjPM_to_nat {X : DayCat PosetP} {Y : DayCat PosetM} (α : F_PM.obj X ⟶ Y)
    {p1 p2 : PosetPᵒᵖ} (f : p1 ⟶ p2) :
    X.map f ≫ (↾adjPM_to_app α p2.unop) = (↾adjPM_to_app α p1.unop) ≫ (G_PM_obj Y).map f := by
  cases p1 with | op p1 =>
  cases p2 with | op p2 =>
  have hf := leOfHom f.unop
  cases p1 <;> cases p2 <;> simp_all [LE.le, posetPLe]
  · subst hf; ext u
    change α.app (op (.pow _)) (X.map (𝟙 (op (.pow _))) u) = α.app (op (.pow _)) u
    rw [X.map_id]; rfl
  · ext u
    change α.app (op .zero) (X.map (𝟙 (op .zero)) u) = α.app (op .zero) u
    rw [X.map_id]; rfl
  · ext u
    exact ConcreteCategory.congr_hom
      (α.naturality (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op) u
  · ext u; apply Subtype.ext; funext k
    have hx : X.map (𝟙 (op PosetP.big)) u = u := by rw [X.map_id]; rfl
    exact congrArg (fun (v : X.obj (op PosetP.big)) => α.app (op (PosetM.seq k)) v) hx

private def adjPM_to {X : DayCat PosetP} {Y : DayCat PosetM} (α : F_PM.obj X ⟶ Y) :
    X ⟶ G_PM.obj Y where
  app p := ↾adjPM_to_app α p.unop
  naturality _ _ f := adjPM_to_nat α f

private def adjPM_from_app {X : DayCat PosetP} {Y : DayCat PosetM} (β : X ⟶ G_PM.obj Y)
    (m : PosetM) : X.obj (op (qPM m)) → Y.obj (op m) :=
  match m with
  | .pow n => β.app (op (.pow n))
  | .zero => β.app (op .zero)
  | .seq k => fun u => (β.app (op .big) u).1 k

private lemma adjPM_from_nat {X : DayCat PosetP} {Y : DayCat PosetM} (β : X ⟶ G_PM.obj Y)
    {m1 m2 : PosetMᵒᵖ} (f : m1 ⟶ m2) :
    (F_PM.obj X).map f ≫ (↾adjPM_from_app β m2.unop) =
      (↾adjPM_from_app β m1.unop) ≫ Y.map f := by
  cases m1 with | op m1 =>
  cases m2 with | op m2 =>
  have hf := leOfHom f.unop
  cases m1 with
  | pow n1 =>
    cases m2 with
    | pow n2 =>
      have h : n2 = n1 := hf
      subst h; ext u
      change β.app _ (X.map (𝟙 _) u) = Y.map (𝟙 _) (β.app _ u)
      rw [X.map_id, Y.map_id]; rfl
    | zero => exact False.elim hf
    | seq _ => exact False.elim hf
  | zero =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero =>
      ext u
      change β.app _ (X.map (𝟙 _) u) = Y.map (𝟙 _) (β.app _ u)
      rw [X.map_id, Y.map_id]; rfl
    | seq _ => exact False.elim hf
  | seq k =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero =>
      ext u
      have hnat := ConcreteCategory.congr_hom
        (β.naturality (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op) u
      change β.app (op .zero)
          (X.map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u) =
        Y.map (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op
          ((β.app (op .big) u).1 0) at hnat
      exact hnat.trans (seqLim_zero_eq Y (β.app (op .big) u) k).symm
    | seq i =>
      ext u
      have hid : (F_PM.obj X).map f u = u := by
        change X.map (𝟙 (op .big)) u = u; rw [X.map_id]; rfl
      change (β.app (op .big) ((F_PM.obj X).map f u)).1 i = Y.map f ((β.app (op .big) u).1 k)
      rw [hid]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
      clear hf
      have hstep_all : ∀ t : ℕ, (β.app (op .big) u).1 i =
          Y.map (homOfLE (show PosetM.seq i ≤ PosetM.seq (i + t) from Nat.le_add_right i t)).op
            ((β.app (op .big) u).1 (i + t)) := by
        intro t
        induction t with
        | zero =>
          change (β.app (op .big) u).1 i = Y.map (𝟙 _) ((β.app (op .big) u).1 i)
          rw [Y.map_id]; rfl
        | succ t ih =>
          rw [ih, ← (β.app (op .big) u).2 (i + t)]
          change (Y.map _ ≫ Y.map _) _ = Y.map _ _
          rw [← Y.map_comp]; rfl
      exact hstep_all d

private def adjPM_from {X : DayCat PosetP} {Y : DayCat PosetM} (β : X ⟶ G_PM.obj Y) :
    F_PM.obj X ⟶ Y where
  app m := ↾adjPM_from_app β m.unop
  naturality _ _ f := adjPM_from_nat β f

private lemma adjPM_left_inv {X : DayCat PosetP} {Y : DayCat PosetM} (α : F_PM.obj X ⟶ Y) :
    adjPM_from (adjPM_to α) = α := by
  apply day_hom_ext; intro m u; cases m with | op m => cases m <;> rfl

private lemma adjPM_right_inv {X : DayCat PosetP} {Y : DayCat PosetM} (β : X ⟶ G_PM.obj Y) :
    adjPM_to (adjPM_from β) = β := by
  apply day_hom_ext; intro p u; cases p with | op p => cases p <;> rfl

private def adjPM_homEquiv (X : DayCat PosetP) (Y : DayCat PosetM) :
    (F_PM.obj X ⟶ Y) ≃ (X ⟶ G_PM.obj Y) :=
  ⟨adjPM_to, adjPM_from, adjPM_left_inv, adjPM_right_inv⟩

private def adj_PM : F_PM ⊣ G_PM :=
  Adjunction.mkOfHomEquiv
    { homEquiv := adjPM_homEquiv
      homEquiv_naturality_left_symm := fun f g => by
        apply day_hom_ext; intro m u; cases m with | op m => cases m <;> rfl
      homEquiv_naturality_right := fun f g => by
        apply day_hom_ext; intro p u; cases p with | op p => cases p <;> rfl }

private lemma F_PM_full_faithful : F_PM.Full ∧ F_PM.Faithful := by
  have hunit : ∀ X : DayCat PosetP, IsIso (adj_PM.unit.app X) := by
    intro X
    have hcomp : ∀ p : PosetPᵒᵖ, IsIso ((adj_PM.unit.app X).app p) := by
      rintro ⟨p⟩
      cases p with
      | pow n =>
        change IsIso (𝟙 (X.obj (op (.pow n))))
        infer_instance
      | zero =>
        change IsIso (𝟙 (X.obj (op .zero)))
        infer_instance
      | big =>
        refine (isIso_iff_bijective _).mpr ⟨?_, ?_⟩
        · intro u1 u2 h
          exact congrFun (congrArg Subtype.val h) 0
        · intro s
          refine ⟨s.1 0, ?_⟩
          apply Subtype.ext
          funext k
          induction k with
          | zero => rfl
          | succ k ih =>
            have hstep := s.2 k
            have hid : (F_PM.obj X).map
                (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op
                (s.1 (k + 1)) = s.1 (k + 1) := by
              change X.map (𝟙 (op .big)) (s.1 (k + 1)) = s.1 (k + 1); rw [X.map_id]; rfl
            rw [hid] at hstep
            exact ih.trans hstep.symm
    exact NatIso.isIso_of_isIso_app (adj_PM.unit.app X)
  have : IsIso adj_PM.unit := NatIso.isIso_of_isIso_app adj_PM.unit
  have hff := adj_PM.fullyFaithfulLOfIsIsoUnit
  exact ⟨hff.full, hff.faithful⟩

/-! #### Strong symmetric monoidal structure on `F_PM` -/

private def F_PM_ε : dayUnit PosetM ⟶ F_PM.obj (dayUnit PosetP) where
  app m :=
    ↾(fun (u : (dayUnit PosetM).obj m) =>
      (ULift.up (homOfLE (show qPM m.unop ≤ (1 : PosetP) from
        qPM_mono (leOfHom (u.down : m.unop ⟶ (1 : PosetM))))) :
        (dayUnit PosetP).obj (op (qPM m.unop))))
  naturality _ _ _ := by ext u; exact uliftYoneda_poset_eq _ _

private lemma F_PM_ε_isIso : IsIso F_PM_ε := by
  have hcomp : ∀ m : PosetMᵒᵖ, IsIso (F_PM_ε.app m) := by
    rintro ⟨m⟩
    refine (isIso_iff_bijective _).mpr
      ⟨fun u1 u2 _ => uliftYoneda_poset_eq u1 u2, fun u => ?_⟩
    cases m with
    | pow n =>
      have hn : n = 0 := leOfHom (u.down : PosetP.pow n ⟶ (1 : PosetP))
      subst hn
      exact ⟨ULift.up (homOfLE (le_rfl : PosetM.pow 0 ≤ (1 : PosetM))), uliftYoneda_poset_eq _ _⟩
    | zero => exact False.elim (leOfHom (u.down : PosetP.zero ⟶ (1 : PosetP)))
    | seq k => exact False.elim (leOfHom (u.down : PosetP.big ⟶ (1 : PosetP)))
  exact NatIso.isIso_of_isIso_app F_PM_ε

private lemma F_PM_μ_respects (X Y : DayCat PosetP) (c : PosetM)
    {p q : DayPre (F_PM.obj X) (F_PM.obj Y) c}
    (hr : DayRel (F_PM.obj X) (F_PM.obj Y) c p q) :
    DayRel X Y (qPM c)
      ⟨qPM p.1, qPM p.2.1, ⟨(qPM_mono p.2.2.1.down).trans (qPM_mul_le p.1 p.2.1)⟩,
        p.2.2.2.1, p.2.2.2.2⟩
      ⟨qPM q.1, qPM q.2.1, ⟨(qPM_mono q.2.2.1.down).trans (qPM_mul_le q.1 q.2.1)⟩,
        q.2.2.2.1, q.2.2.2.2⟩ := by
  rcases hr with ⟨ha, hb, hu, hv⟩
  exact ⟨qPM_mono ha, qPM_mono hb, hu, hv⟩

private lemma F_PM_μ_nat (X Y : DayCat PosetP) {c1 c2 : PosetMᵒᵖ} (f : c1 ⟶ c2) :
    (dayTensorObj (F_PM.obj X) (F_PM.obj Y)).map f ≫
      (↾Quot.lift
        (fun p : DayPre (F_PM.obj X) (F_PM.obj Y) c2.unop =>
          Quot.mk (DayRel X Y (qPM c2.unop))
            ⟨qPM p.1, qPM p.2.1, ⟨(qPM_mono p.2.2.1.down).trans (qPM_mul_le p.1 p.2.1)⟩,
              p.2.2.2.1, p.2.2.2.2⟩)
        (fun _ _ hr => Quot.sound (F_PM_μ_respects X Y c2.unop hr))) =
    (↾Quot.lift
      (fun p : DayPre (F_PM.obj X) (F_PM.obj Y) c1.unop =>
        Quot.mk (DayRel X Y (qPM c1.unop))
          ⟨qPM p.1, qPM p.2.1, ⟨(qPM_mono p.2.2.1.down).trans (qPM_mul_le p.1 p.2.1)⟩,
            p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (F_PM_μ_respects X Y c1.unop hr))) ≫
      (F_PM.obj (dayTensorObj X Y)).map f := by
  ext u; induction u using Quot.ind with | _ p => rfl

private def F_PM_μ (X Y : DayCat PosetP) :
    dayTensorObj (F_PM.obj X) (F_PM.obj Y) ⟶ F_PM.obj (dayTensorObj X Y) where
  app c :=
    ↾Quot.lift
      (fun p : DayPre (F_PM.obj X) (F_PM.obj Y) c.unop =>
        Quot.mk (DayRel X Y (qPM c.unop))
          ⟨qPM p.1, qPM p.2.1, ⟨(qPM_mono p.2.2.1.down).trans (qPM_mul_le p.1 p.2.1)⟩,
            p.2.2.2.1, p.2.2.2.2⟩)
      (fun _ _ hr => Quot.sound (F_PM_μ_respects X Y c.unop hr))
  naturality _ _ f := F_PM_μ_nat X Y f

private def liftPairPM (c : PosetM) (p1 p2 : PosetP) : PosetM × PosetM :=
  match c with
  | .pow _ => (secPMFun p1, secPMFun p2)
  | .zero => (secPMFun p1, secPMFun p2)
  | .seq k =>
    match p1, p2 with
    | .pow r, .big => (.pow r, .seq (r + k))
    | .big, .pow r => (.seq (r + k), .pow r)
    | _, _ => (secPMFun p1, secPMFun p2)

private lemma liftPairPM_q1 (c : PosetM) (p1 p2 : PosetP) :
    qPM (liftPairPM c p1 p2).1 = p1 := by
  cases c <;> cases p1 <;> cases p2 <;> rfl

private lemma liftPairPM_q2 (c : PosetM) (p1 p2 : PosetP) :
    qPM (liftPairPM c p1 p2).2 = p2 := by
  cases c <;> cases p1 <;> cases p2 <;> rfl

private lemma liftPairPM_le (c : PosetM) (p1 p2 : PosetP) (h : qPM c ≤ p1 * p2) :
    c ≤ (liftPairPM c p1 p2).1 * (liftPairPM c p1 p2).2 := by
  cases c with
  | pow n =>
    cases p1 <;> cases p2
    all_goals
      first
      | exact False.elim h
      | exact h
  | zero =>
    cases p1 <;> cases p2 <;>
      dsimp only [liftPairPM, secPMFun, HMul.hMul, Mul.mul, instCommMonoidPosetM, posetMMul] <;>
      (try split_ifs) <;> trivial
  | seq k =>
    cases p1 with
    | pow r =>
      cases p2 with
      | pow _ => exact False.elim h
      | zero => exact False.elim h
      | big =>
        change posetMLe (.seq k) (if r ≤ r + k then .seq (r + k - r) else .zero)
        rw [if_pos (Nat.le_add_right r k), Nat.add_sub_cancel_left]
        exact le_rfl
    | zero =>
      cases p2 <;> exact False.elim h
    | big =>
      cases p2 with
      | pow r =>
        change posetMLe (.seq k) (if r ≤ r + k then .seq (r + k - r) else .zero)
        rw [if_pos (Nat.le_add_right r k), Nat.add_sub_cancel_left]
        exact le_rfl
      | zero => exact False.elim h
      | big => exact False.elim h

private def castPosetP {Z : DayCat PosetP} {a b : PosetP} (h : a = b) (u : Z.obj (op a)) :
    Z.obj (op b) := h ▸ u

private lemma castPosetP_self {Z : DayCat PosetP} {a : PosetP} (h : a = a) (u : Z.obj (op a)) :
    castPosetP h u = u := rfl

private lemma castPosetP_map {Z : DayCat PosetP} {a b : PosetP} (h : a = b) (u : Z.obj (op a)) :
    castPosetP h u = Z.map (homOfLE h.ge).op u := by
  subst h; change u = Z.map (𝟙 (op a)) u; rw [Z.map_id]; rfl

private lemma F_PM_μ_isIso (X Y : DayCat PosetP) : IsIso (F_PM_μ X Y) := by
  have hcomp : ∀ c : PosetMᵒᵖ, IsIso ((F_PM_μ X Y).app c) := by
    rintro ⟨c⟩
    let ψ_pre : DayPre X Y (qPM c) → Quot (DayRel (F_PM.obj X) (F_PM.obj Y) c) :=
      fun p =>
        Quot.mk _ ⟨(liftPairPM c p.1 p.2.1).1, (liftPairPM c p.1 p.2.1).2,
          ⟨liftPairPM_le c p.1 p.2.1 p.2.2.1.down⟩,
          castPosetP (liftPairPM_q1 c p.1 p.2.1).symm p.2.2.2.1,
          castPosetP (liftPairPM_q2 c p.1 p.2.1).symm p.2.2.2.2⟩
    have hψ_resp : ∀ p q : DayPre X Y (qPM c), DayRel X Y (qPM c) p q → ψ_pre p = ψ_pre q := by
      intro p q hr
      rcases p with ⟨p1, p2, ⟨hp⟩, u, v⟩
      rcases q with ⟨q1, q2, ⟨hq⟩, u', v'⟩
      rcases hr with ⟨h1, h2, hu, hv⟩
      dsimp only [ψ_pre] at h1 h2 hu hv ⊢
      cases c with
      | pow n =>
        have hp12 : p1 = q1 ∧ p2 = q2 := by
          cases p1 <;> cases p2 <;> cases q1 <;> cases q2
          all_goals
            first
            | exact False.elim hp
            | exact False.elim hq
            | exact False.elim h1
            | exact False.elim h2
            | (subst h1; subst h2; exact ⟨rfl, rfl⟩)
        rcases hp12 with ⟨rfl, rfl⟩
        have hu' : u' = u := by rw [hu]; change X.map (𝟙 _) u = u; rw [X.map_id]; rfl
        have hv' : v' = v := by rw [hv]; change Y.map (𝟙 _) v = v; rw [Y.map_id]; rfl
        subst hu'; subst hv'; rfl
      | zero =>
        refine Quot.sound ⟨secPM_mono h1, secPM_mono h2, ?_, ?_⟩
        · cases p1 <;> cases q1 <;>
            first
            | exact False.elim h1
            | exact hu
        · cases p2 <;> cases q2 <;>
            first
            | exact False.elim h2
            | exact hv
      | seq k =>
        have hp12 : p1 = q1 ∧ p2 = q2 := by
          cases p1 <;> cases p2 <;> cases q1 <;> cases q2
          all_goals
            first
            | exact False.elim hp
            | exact False.elim hq
            | exact False.elim h1
            | exact False.elim h2
            | (subst h1; exact ⟨rfl, rfl⟩)
            | (subst h2; exact ⟨rfl, rfl⟩)
        rcases hp12 with ⟨rfl, rfl⟩
        have hu' : u' = u := by rw [hu]; change X.map (𝟙 _) u = u; rw [X.map_id]; rfl
        have hv' : v' = v := by rw [hv]; change Y.map (𝟙 _) v = v; rw [Y.map_id]; rfl
        subst hu'; subst hv'; rfl
    let ψ : Quot (DayRel X Y (qPM c)) → Quot (DayRel (F_PM.obj X) (F_PM.obj Y) c) :=
      Quot.lift ψ_pre hψ_resp
    refine (isIso_iff_bijective _).mpr (Function.bijective_iff_has_inverse.mpr ⟨ψ, ?_, ?_⟩)
    · intro u
      induction u using Quot.ind with
      | _ p =>
        rcases p with ⟨a, b, ⟨h⟩, x, y⟩
        dsimp only [ψ, ψ_pre, F_PM_μ]
        have hle1 : (liftPairPM c (qPM a) (qPM b)).1 ≤ a := by
          cases c with
          | pow _ => cases a with | pow _ => rfl | zero => trivial | seq _ => exact Nat.zero_le _
          | zero => cases a with | pow _ => rfl | zero => trivial | seq _ => exact Nat.zero_le _
          | seq k =>
            cases a with
            | pow _ => cases b <;> rfl
            | zero => cases b <;> trivial
            | seq s =>
              cases b with
              | pow r =>
                change r + k ≤ s
                change posetMLe (.seq k) (if r ≤ s then .seq (s - r) else .zero) at h
                by_cases hrs : r ≤ s
                · rw [if_pos hrs] at h; change k ≤ s - r at h; omega
                · rw [if_neg hrs] at h; exact False.elim h
              | zero => exact Nat.zero_le s
              | seq _ => exact Nat.zero_le s
        have hle2 : (liftPairPM c (qPM a) (qPM b)).2 ≤ b := by
          cases c with
          | pow _ => cases b with | pow _ => rfl | zero => trivial | seq _ => exact Nat.zero_le _
          | zero => cases b with | pow _ => rfl | zero => trivial | seq _ => exact Nat.zero_le _
          | seq k =>
            cases b with
            | pow _ => cases a <;> rfl
            | zero => cases a <;> trivial
            | seq s =>
              cases a with
              | pow r =>
                change r + k ≤ s
                change posetMLe (.seq k) (if r ≤ s then .seq (s - r) else .zero) at h
                by_cases hrs : r ≤ s
                · rw [if_pos hrs] at h; change k ≤ s - r at h; omega
                · rw [if_neg hrs] at h; exact False.elim h
              | zero => exact Nat.zero_le s
              | seq _ => exact Nat.zero_le s
        refine (Quot.sound ⟨hle1, hle2, ?_, ?_⟩).symm
        · exact castPosetP_map (liftPairPM_q1 c (qPM a) (qPM b)).symm x
        · exact castPosetP_map (liftPairPM_q2 c (qPM a) (qPM b)).symm y
    · intro v
      induction v using Quot.ind with
      | _ p =>
        rcases p with ⟨p1, p2, ⟨h⟩, x, y⟩
        dsimp only [ψ, ψ_pre, F_PM_μ]
        cases c <;> cases p1 <;> cases p2 <;> rfl
  exact NatIso.isIso_of_isIso_app (F_PM_μ X Y)

private lemma F_PM_μ_app_mk (X Y : DayCat PosetP) (c : PosetMᵒᵖ)
    (a b : PosetM) (h : c.unop ≤ a * b) (x : X.obj (op (qPM a))) (y : Y.obj (op (qPM b))) :
    (F_PM_μ X Y).app c (Quot.mk (DayRel (F_PM.obj X) (F_PM.obj Y) c.unop) ⟨a, b, ⟨h⟩, x, y⟩) =
      Quot.mk (DayRel X Y (qPM c.unop))
        ⟨qPM a, qPM b, ⟨(qPM_mono h).trans (qPM_mul_le a b)⟩, x, y⟩ := rfl

private def coreMonoidalFPM : F_PM.CoreMonoidal where
  εIso := @asIso _ _ _ _ F_PM_ε F_PM_ε_isIso
  μIso X Y := @asIso _ _ _ _ (F_PM_μ X Y) (F_PM_μ_isIso X Y)
  μIso_hom_natural_left f X' := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  μIso_hom_natural_right X' f := by
    apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl
  associativity X Y Z := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with
    | _ p =>
      rcases p with ⟨d, e, ⟨h1⟩, u1, w⟩
      induction u1 using Quot.ind with
      | _ r =>
        rcases r with ⟨a, b, ⟨h2⟩, x, y⟩
        have hL1 : ((dayTensorHom (F_PM_μ X Y) (𝟙 (F_PM.obj Z))).app c)
            (Quot.mk _ ⟨d, e, ⟨h1⟩, Quot.mk _ ⟨a, b, ⟨h2⟩, x, y⟩, w⟩) =
            Quot.mk _ ⟨d, e, ⟨h1⟩,
              Quot.mk (DayRel X Y (qPM d))
                ⟨qPM a, qPM b, ⟨(qPM_mono h2).trans (qPM_mul_le a b)⟩, x, y⟩, w⟩ :=
          (dayTensorHom_app_mk _ _ _ _ _ _ _ _).trans
            (congrArg (fun t => Quot.mk (DayRel (F_PM.obj (dayTensorObj X Y)) (F_PM.obj Z) c.unop)
              ⟨d, e, ⟨h1⟩, t, w⟩) (F_PM_μ_app_mk X Y (op d) a b h2 x y))
        have hL := (dayComp_app (dayTensorHom (F_PM_μ X Y) (𝟙 (F_PM.obj Z)))
            (F_PM_μ (dayTensorObj X Y) Z ≫ F_PM.map (dayAssocHom X Y Z)) c _).trans
          ((congrArg _ hL1).trans
            ((dayComp_app (F_PM_μ (dayTensorObj X Y) Z) (F_PM.map (dayAssocHom X Y Z)) c _).trans
              ((congrArg ((dayAssocHom X Y Z).app (op (qPM c.unop)))
                (F_PM_μ_app_mk (dayTensorObj X Y) Z c d e h1 _ w)).trans
                (dayAssocHom_app_mk X Y Z (op (qPM c.unop)) (qPM d) (qPM e) _
                  (qPM a) (qPM b) _ x y w))))
        have hR := (dayComp_app (dayAssocHom (F_PM.obj X) (F_PM.obj Y) (F_PM.obj Z))
            (dayTensorHom (𝟙 (F_PM.obj X)) (F_PM_μ Y Z) ≫ F_PM_μ X (dayTensorObj Y Z)) c _).trans
          ((congrArg _ (dayAssocHom_app_mk (F_PM.obj X) (F_PM.obj Y) (F_PM.obj Z)
              c d e h1 a b h2 x y w)).trans
            ((dayComp_app (dayTensorHom (𝟙 (F_PM.obj X)) (F_PM_μ Y Z))
              (F_PM_μ X (dayTensorObj Y Z)) c _).trans
              ((congrArg _ ((dayTensorHom_app_mk (𝟙 (F_PM.obj X)) (F_PM_μ Y Z) c _ _ _ _ _).trans
                (congrArg (fun t => Quot.mk (DayRel (F_PM.obj X) (F_PM.obj (dayTensorObj Y Z))
                  c.unop) ⟨a, b * e, ⟨h1.trans ((day_mul_le_mul_right h2 e).trans
                    (mul_assoc a b e).le)⟩, x, t⟩)
                  (F_PM_μ_app_mk Y Z (op (b * e)) b e le_rfl y w)))).trans
                (F_PM_μ_app_mk X (dayTensorObj Y Z) c a (b * e) _ x _))))
        have hx : x = X.map (homOfLE (le_rfl : qPM a ≤ qPM a)).op x := by
          change x = X.map (𝟙 (op (qPM a))) x; rw [X.map_id]; rfl
        have hcL : qPM c.unop ≤ qPM a * (qPM b * qPM e) :=
          ((qPM_mono h1).trans (qPM_mul_le d e)).trans
            ((day_mul_le_mul_right ((qPM_mono h2).trans (qPM_mul_le a b)) (qPM e)).trans
              (mul_assoc (qPM a) (qPM b) (qPM e)).le)
        have hcR : qPM c.unop ≤ qPM a * qPM (b * e) :=
          (qPM_mono (h1.trans ((day_mul_le_mul_right h2 e).trans (mul_assoc a b e).le))).trans
            (qPM_mul_le a (b * e))
        have hmid : (Quot.mk (DayRel X (dayTensorObj Y Z) (qPM c.unop))
            ⟨qPM a, qPM b * qPM e, ⟨hcL⟩, x,
              Quot.mk (DayRel Y Z (qPM b * qPM e)) ⟨qPM b, qPM e, ⟨le_rfl⟩, y, w⟩⟩ :
            (dayTensorObj X (dayTensorObj Y Z)).obj (op (qPM c.unop))) =
            Quot.mk (DayRel X (dayTensorObj Y Z) (qPM c.unop))
              ⟨qPM a, qPM (b * e), ⟨hcR⟩, x,
                Quot.mk (DayRel Y Z (qPM (b * e))) ⟨qPM b, qPM e, ⟨qPM_mul_le b e⟩, y, w⟩⟩ :=
          Quot.sound ⟨le_rfl, qPM_mul_le b e, hx, rfl⟩
        exact hL.trans (hmid.trans hR.symm)
  left_unitality X := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with | _ p => rfl
  right_unitality X := by
    apply day_hom_ext; intro c u
    induction u using Quot.ind with | _ p => rfl

private local instance instBraidedFPM : F_PM.Braided :=
  letI : F_PM.Monoidal := coreMonoidalFPM.toMonoidal
  { braided := fun X Y => by
      apply day_hom_ext; intro c u; induction u using Quot.ind with | _ p => rfl }

/-! ### Part 2.4: Compact symmetric `xP`, explicit canonical mate `γ_PM`, and `F_stab ⊣ G_stab` -/

private abbrev xP : DayCat PosetP := dayRep (.pow 1 : PosetP)

private lemma posetP_pow1_isolated (a : PosetP) : a ≤ .pow 1 ↔ a = .pow 1 := by
  cases a <;> simp [LE.le, posetPLe]

private lemma posetM_pow1_isolated (a : PosetM) : a ≤ .pow 1 ↔ a = .pow 1 := by
  cases a <;> simp [LE.le, posetMLe]

private lemma qPM_eq_pow1_iff (a : PosetM) : qPM a ≤ .pow 1 ↔ a = .pow 1 := by
  cases a <;> simp [qPM, qPMFun, LE.le, posetPLe]

private lemma isFP_xP : IsFinitelyPresentable.{0} xP :=
  inferInstanceAs (IsFinitelyPresentable.{0} (uliftYoneda.{0}.obj (.pow 1 : PosetP)))

private def F_PM_xP_iso : F_PM.obj xP ≅ (uliftYoneda.{0}.obj (.pow 1 : PosetM) : DayCat PosetM) :=
  NatIso.ofComponents
    (fun m => Equiv.toIso
      { toFun := fun (u : (uliftYoneda.{0}.obj (PosetP.pow 1)).obj (op (qPM m.unop))) =>
          (ULift.up (homOfLE (show m.unop ≤ PosetM.pow 1 from
            ((qPM_eq_pow1_iff m.unop).mp (leOfHom (u.down : qPM m.unop ⟶ PosetP.pow 1))).le)) :
            (uliftYoneda.{0}.obj (PosetM.pow 1)).obj m)
        invFun := fun (u : (uliftYoneda.{0}.obj (PosetM.pow 1)).obj m) =>
          (ULift.up (homOfLE (show qPM m.unop ≤ PosetP.pow 1 from
            qPM_mono (leOfHom (u.down : m.unop ⟶ PosetM.pow 1)))) :
            (uliftYoneda.{0}.obj (PosetP.pow 1)).obj (op (qPM m.unop)))
        left_inv := fun _ => uliftYoneda_poset_eq _ _
        right_inv := fun _ => uliftYoneda_poset_eq _ _ })
    (fun _ => by ext _; exact uliftYoneda_poset_eq _ _)

private lemma isFP_F_PM_xP : IsFinitelyPresentable.{0} (F_PM.obj xP) :=
  @isCardinalPresentable_of_iso _ _ _ _ F_PM_xP_iso.symm Cardinal.aleph0
    ⟨Cardinal.isRegular_aleph0⟩
    (inferInstanceAs (IsFinitelyPresentable.{0} (uliftYoneda.{0}.obj (.pow 1 : PosetM))))

/-- Pointwise evaluation equivalence for `ihom xP` on `DayCat PosetP`. -/
private def ihomP_ev (Z : DayCat PosetP) (b : PosetP) :
    ((ihom xP).obj Z).obj (op b) ≃ Z.obj (op (PosetP.pow 1 * b)) where
  toFun φ := (dayIhomVal φ).1 (PosetP.pow 1) (ULift.up (𝟙 (PosetP.pow 1)))
  invFun w :=
    ⟨fun a (f : xP.obj (op a)) =>
      ((posetP_pow1_isolated a).mp (leOfHom (f.down : a ⟶ PosetP.pow 1))).symm ▸ w,
     fun {a' a} h (f : xP.obj (op a)) => by
       have ha : a = PosetP.pow 1 :=
         (posetP_pow1_isolated a).mp (leOfHom (f.down : a ⟶ PosetP.pow 1))
       have ha' : a' = PosetP.pow 1 :=
         (posetP_pow1_isolated a').mp (h.trans (leOfHom (f.down : a ⟶ PosetP.pow 1)))
       subst ha; subst ha'
       change w = Z.map (𝟙 _) w; rw [Z.map_id]; rfl⟩
  left_inv φ := by
    apply Subtype.ext; funext a f
    have ha : a = PosetP.pow 1 :=
      (posetP_pow1_isolated a).mp (leOfHom (f.down : a ⟶ PosetP.pow 1))
    subst ha
    have hf : (f : xP.obj (op (PosetP.pow 1))) = ULift.up (𝟙 (PosetP.pow 1)) :=
      uliftYoneda_poset_eq _ _
    rw [hf]; rfl
  right_inv _ := rfl

/-- Pointwise evaluation equivalence for `ihom (F_PM.obj xP)` on `DayCat PosetM`. -/
private def ihomM_ev (W : DayCat PosetM) (m : PosetM) :
    ((ihom (F_PM.obj xP)).obj W).obj (op m) ≃ W.obj (op (PosetM.pow 1 * m)) where
  toFun φ := (dayIhomVal φ).1 (PosetM.pow 1) (ULift.up (𝟙 (PosetP.pow 1)))
  invFun w :=
    ⟨fun a (f : (F_PM.obj xP).obj (op a)) =>
      ((qPM_eq_pow1_iff a).mp (leOfHom (f.down : qPM a ⟶ PosetP.pow 1))).symm ▸ w,
     fun {a' a} h (f : (F_PM.obj xP).obj (op a)) => by
       have ha : a = PosetM.pow 1 :=
         (qPM_eq_pow1_iff a).mp (leOfHom (f.down : qPM a ⟶ PosetP.pow 1))
       have ha' : a' = PosetM.pow 1 :=
         (qPM_eq_pow1_iff a').mp ((qPM_mono h).trans (leOfHom (f.down : qPM a ⟶ PosetP.pow 1)))
       subst ha; subst ha'
       change w = W.map (𝟙 _) w; rw [W.map_id]; rfl⟩
  left_inv φ := by
    apply Subtype.ext; funext a f
    have ha : a = PosetM.pow 1 :=
      (qPM_eq_pow1_iff a).mp (leOfHom (f.down : qPM a ⟶ PosetP.pow 1))
    subst ha
    have hf : (f : (F_PM.obj xP).obj (op (PosetM.pow 1))) = ULift.up (𝟙 (PosetP.pow 1)) :=
      uliftYoneda_poset_eq _ _
    rw [hf]; rfl
  right_inv _ := rfl

/-- Canonical mate `γ_PM : ihom (F_PM.obj xP) ⋙ G_PM ≅ G_PM ⋙ ihom xP` via adjunction uniqueness. -/
private def μIso_xP : F_PM ⋙ tensorLeft (F_PM.obj xP) ≅ tensorLeft xP ⋙ F_PM :=
  NatIso.ofComponents (fun c => Functor.Monoidal.μIso F_PM xP c)
    (fun f => Functor.LaxMonoidal.μ_natural_right F_PM xP f)

private def γ_PM : ihom (F_PM.obj xP) ⋙ G_PM ≅ G_PM ⋙ ihom xP :=
  ((adj_PM.comp (ihom.adjunction (F_PM.obj xP))).ofNatIsoLeft μIso_xP).rightAdjointUniq
    ((ihom.adjunction xP).comp adj_PM)

private lemma isCanonicalMate_γ_PM : IsCanonicalMate adj_PM xP γ_PM := by
  intro d
  have h1 := NatTrans.congr_app (Adjunction.rightAdjointUniq_hom_counit
    ((adj_PM.comp (ihom.adjunction (F_PM.obj xP))).ofNatIsoLeft μIso_xP)
    ((ihom.adjunction xP).comp adj_PM)) d
  change F_PM.map (xP ◁ γ_PM.hom.app d) ≫
      (F_PM.map ((ihom.ev xP).app (G_PM.obj d)) ≫ adj_PM.counit.app d) =
    (Functor.Monoidal.μIso F_PM xP (G_PM.obj ((ihom (F_PM.obj xP)).obj d))).inv ≫
      ((F_PM.obj xP ◁ adj_PM.counit.app ((ihom (F_PM.obj xP)).obj d)) ≫
        (ihom.ev (F_PM.obj xP)).app d) at h1
  have h2 := congrArg (Functor.LaxMonoidal.μ F_PM xP (G_PM.obj ((ihom (F_PM.obj xP)).obj d)) ≫ ·) h1
  have hcancel : Functor.LaxMonoidal.μ F_PM xP (G_PM.obj ((ihom (F_PM.obj xP)).obj d)) ≫
      (Functor.Monoidal.μIso F_PM xP (G_PM.obj ((ihom (F_PM.obj xP)).obj d))).inv = 𝟙 _ := by
    rw [← Functor.Monoidal.μIso_hom, Iso.hom_inv_id]
  exact h2.trans (by rw [← Category.assoc, hcancel, Category.id_comp])

private lemma γ_PM_ev_pow (W : DayCat PosetM) (r : ℕ)
    (u : ((ihom (F_PM.obj xP) ⋙ G_PM).obj W).obj (op (.pow r))) :
    ihomP_ev (G_PM.obj W) (.pow r) ((γ_PM.hom.app W).app (op (.pow r)) u) =
      ihomM_ev W (.pow r) u := by
  have hm := ConcreteCategory.congr_hom
    (NatTrans.congr_app (isCanonicalMate_γ_PM W) (op (.pow (1 + r))))
    (Quot.mk (DayRel (F_PM.obj xP) (F_PM.obj (G_PM.obj ((ihom (F_PM.obj xP)).obj W)))
        (.pow (1 + r)))
      ⟨PosetM.pow 1, PosetM.pow r, ⟨le_rfl⟩, ULift.up (𝟙 (PosetP.pow 1)), u⟩)
  change (G_PM.obj W).map (𝟙 (op (PosetP.pow (1 + r))))
      (ihomP_ev (G_PM.obj W) (.pow r) ((γ_PM.hom.app W).app (op (.pow r)) u)) =
    W.map (𝟙 (op (PosetM.pow (1 + r)))) (ihomM_ev W (.pow r) u) at hm
  rw [(G_PM.obj W).map_id, W.map_id] at hm
  exact hm

private lemma γ_PM_ev_zero (W : DayCat PosetM)
    (u : ((ihom (F_PM.obj xP) ⋙ G_PM).obj W).obj (op .zero)) :
    ihomP_ev (G_PM.obj W) .zero ((γ_PM.hom.app W).app (op .zero) u) =
      ihomM_ev W .zero u := by
  have hm := ConcreteCategory.congr_hom
    (NatTrans.congr_app (isCanonicalMate_γ_PM W) (op .zero))
    (Quot.mk (DayRel (F_PM.obj xP) (F_PM.obj (G_PM.obj ((ihom (F_PM.obj xP)).obj W))) .zero)
      ⟨PosetM.pow 1, PosetM.zero, ⟨le_rfl⟩, ULift.up (𝟙 (PosetP.pow 1)), u⟩)
  change (G_PM.obj W).map (𝟙 (op PosetP.zero))
      (ihomP_ev (G_PM.obj W) .zero ((γ_PM.hom.app W).app (op .zero) u)) =
    W.map (𝟙 (op PosetM.zero)) (ihomM_ev W .zero u) at hm
  rw [(G_PM.obj W).map_id, W.map_id] at hm
  exact hm

private lemma γ_PM_ev_big (W : DayCat PosetM)
    (u : ((ihom (F_PM.obj xP) ⋙ G_PM).obj W).obj (op .big)) (k : ℕ) :
    (ihomP_ev (G_PM.obj W) .big ((γ_PM.hom.app W).app (op .big) u)).1 k =
      ihomM_ev W (.seq (k + 1)) (u.1 (k + 1)) := by
  have hle : PosetM.seq k ≤ PosetM.pow 1 * PosetM.seq (k + 1) := by
    dsimp only [HMul.hMul, Mul.mul, posetMMul]
    have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    simp only [h1, ↓reduceIte, Nat.add_sub_cancel]
    exact le_rfl
  have hm := ConcreteCategory.congr_hom
    (NatTrans.congr_app (isCanonicalMate_γ_PM W) (op (.seq k)))
    (Quot.mk (DayRel (F_PM.obj xP) (F_PM.obj (G_PM.obj ((ihom (F_PM.obj xP)).obj W))) (.seq k))
      ⟨PosetM.pow 1, PosetM.seq (k + 1), ⟨hle⟩, ULift.up (𝟙 (PosetP.pow 1)), u⟩)
  change ((G_PM.obj W).map (𝟙 (op PosetP.big))
      (ihomP_ev (G_PM.obj W) .big ((γ_PM.hom.app W).app (op .big) u))).1 k =
    W.map (𝟙 (op (PosetM.seq k))) (ihomM_ev W (.seq (k + 1)) (u.1 (k + 1))) at hm
  rw [(G_PM.obj W).map_id, W.map_id] at hm
  exact hm

/-! #### Key property of `D[F(x)⁻¹]_{Pr^L}`: restriction `zero ≤ seq k` is ALWAYS bijective! -/

private lemma ihomM_ev_natural {W1 W2 : DayCat PosetM} (f : W1 ⟶ W2) (m : PosetM)
    (u : ((ihom (F_PM.obj xP)).obj W1).obj (op m)) :
    ihomM_ev W2 m (((ihom (F_PM.obj xP)).map f).app (op m) u) =
      f.app (op (.pow 1 * m)) (ihomM_ev W1 m u) := rfl

private lemma ihomM_ev_map (W : DayCat PosetM) {m1 m2 : PosetM} (h : m2 ≤ m1)
    (u : ((ihom (F_PM.obj xP)).obj W).obj (op m1)) :
    ihomM_ev W m2 (((ihom (F_PM.obj xP)).obj W).map (homOfLE h).op u) =
      W.map (homOfLE (day_mul_le_mul_left h (.pow 1))).op (ihomM_ev W m1 u) := rfl

private lemma ihomP_ev_map (Z : DayCat PosetP) {p1 p2 : PosetP} (h : p2 ≤ p1)
    (u : ((ihom xP).obj Z).obj (op p1)) :
    ihomP_ev Z p2 (((ihom xP).obj Z).map (homOfLE h).op u) =
      Z.map (homOfLE (day_mul_le_mul_left h (.pow 1))).op (ihomP_ev Z p1 u) := rfl

private lemma dayIso_app_bijective {A : Type 0} [PartialOrder A] {X Y : DayCat A}
    (e : X ≅ Y) (c : Aᵒᵖ) : Function.Bijective (e.hom.app c) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨e.inv.app c,
     fun u => ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id c) u,
     fun v => ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id c) v⟩

private lemma prLStabM_seq_zero_bijective (E' : PrLStabObj (ihom (F_PM.obj xP)))
    (n k : ℕ) :
    Function.Bijective
      ((E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op) := by
  induction k generalizing n with
  | zero =>
    have hnat := (E'.equiv n).hom.naturality
      (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op
    have hbij_e0 : Function.Bijective
        (ihomM_ev (E'.obj (n + 1)) (.seq 0) ∘ (E'.equiv n).hom.app (op (.seq 0))) :=
      (ihomM_ev _ _).bijective.comp (dayIso_app_bijective (E'.equiv n) _)
    have hbij_ez : Function.Bijective
        (ihomM_ev (E'.obj (n + 1)) .zero ∘ (E'.equiv n).hom.app (op .zero)) :=
      (ihomM_ev _ _).bijective.comp (dayIso_app_bijective (E'.equiv n) _)
    have hcomm :
        (ihomM_ev (E'.obj (n + 1)) .zero ∘ (E'.equiv n).hom.app (op .zero)) ∘
          (E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op =
        ihomM_ev (E'.obj (n + 1)) (.seq 0) ∘ (E'.equiv n).hom.app (op (.seq 0)) := by
      funext u
      simp only [Function.comp_apply]
      have h1 := ConcreteCategory.congr_hom hnat u
      change ((E'.equiv n).hom.app (op .zero))
          ((E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op u) =
        ((ihom (F_PM.obj xP)).obj (E'.obj (n + 1))).map
          (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op
          ((E'.equiv n).hom.app (op (.seq 0)) u) at h1
      rw [h1, ihomM_ev_map]
      change (E'.obj (n + 1)).map (𝟙 (op .zero)) _ = _
      rw [(E'.obj (n + 1)).map_id]; rfl
    exact (Function.Bijective.of_comp_iff' hbij_ez _).mp (hcomm ▸ hbij_e0)
  | succ k ih =>
    have hnat := (E'.equiv n).hom.naturality
      (homOfLE (show PosetM.zero ≤ PosetM.seq (k + 1) from trivial)).op
    have hbij_es : Function.Bijective
        (ihomM_ev (E'.obj (n + 1)) (.seq (k + 1)) ∘ (E'.equiv n).hom.app (op (.seq (k + 1)))) :=
      (ihomM_ev _ _).bijective.comp (dayIso_app_bijective (E'.equiv n) _)
    have hbij_ez : Function.Bijective
        (ihomM_ev (E'.obj (n + 1)) .zero ∘ (E'.equiv n).hom.app (op .zero)) :=
      (ihomM_ev _ _).bijective.comp (dayIso_app_bijective (E'.equiv n) _)
    have hcomm :
        (ihomM_ev (E'.obj (n + 1)) .zero ∘ (E'.equiv n).hom.app (op .zero)) ∘
          (E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq (k + 1) from trivial)).op =
        (E'.obj (n + 1)).map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op ∘
          (ihomM_ev (E'.obj (n + 1)) (.seq (k + 1)) ∘
            (E'.equiv n).hom.app (op (.seq (k + 1)))) := by
      funext u
      simp only [Function.comp_apply]
      have h1 := ConcreteCategory.congr_hom hnat u
      change ((E'.equiv n).hom.app (op .zero))
          ((E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq (k + 1) from trivial)).op u) =
        ((ihom (F_PM.obj xP)).obj (E'.obj (n + 1))).map
          (homOfLE (show PosetM.zero ≤ PosetM.seq (k + 1) from trivial)).op
          ((E'.equiv n).hom.app (op (.seq (k + 1))) u) at h1
      rw [h1, ihomM_ev_map]; rfl
    exact (Function.Bijective.of_comp_iff' hbij_ez _).mp
      (hcomm ▸ (ih (n + 1)).comp hbij_es)

private noncomputable def prLStabM_seqZeroEquiv (E' : PrLStabObj (ihom (F_PM.obj xP)))
    (n k : ℕ) : (E'.obj n).obj (op (.seq k)) ≃ (E'.obj n).obj (op .zero) :=
  Equiv.ofBijective _ (prLStabM_seq_zero_bijective E' n k)

/-! #### Explicit left adjoint `F_stab ⊣ prLStabMapRight G_PM γ_PM` -/

private def forgetBigVal (Z : DayCat PosetP) (m : PosetM) : Type 0 :=
  match m with
  | .pow r => Z.obj (op (.pow r))
  | .zero => Z.obj (op .zero)
  | .seq _ => Z.obj (op .zero)

private def forgetBigMap (Z : DayCat PosetP) {m1 m2 : PosetM} (h : m2 ≤ m1) :
    forgetBigVal Z m1 → forgetBigVal Z m2 :=
  match m1, m2, h with
  | .pow r1, .pow r2, h => fun u => (show r2 = r1 from h).symm ▸ u
  | .zero, .zero, _ => id
  | .seq _, .zero, _ => id
  | .seq _, .seq _, _ => id

private lemma forgetBigMap_id (Z : DayCat PosetP) (m : PosetMᵒᵖ) :
    (↾forgetBigMap Z (leOfHom (𝟙 m).unop)) = 𝟙 (forgetBigVal Z m.unop) := by
  cases m with | op m => cases m <;> rfl

private lemma forgetBigMap_comp (Z : DayCat PosetP) {m1 m2 m3 : PosetMᵒᵖ}
    (f : m1 ⟶ m2) (g : m2 ⟶ m3) :
    (↾forgetBigMap Z (leOfHom (f ≫ g).unop)) =
      (↾forgetBigMap Z (leOfHom f.unop)) ≫ (↾forgetBigMap Z (leOfHom g.unop)) := by
  cases m1 with | op m1 =>
  cases m2 with | op m2 =>
  cases m3 with | op m3 =>
  have hf := leOfHom f.unop
  have hg := leOfHom g.unop
  cases m1 <;> cases m2 <;> cases m3 <;>
    first
    | exact False.elim hf
    | exact False.elim hg
    | (subst hf; subst hg; rfl)
    | rfl

private def forgetBig (Z : DayCat PosetP) : DayCat PosetM where
  obj m := forgetBigVal Z m.unop
  map f := ↾forgetBigMap Z (leOfHom f.unop)
  map_id := forgetBigMap_id Z
  map_comp := forgetBigMap_comp Z

private def forgetBigHomApp {Z1 Z2 : DayCat PosetP} (f : Z1 ⟶ Z2)
    (m : PosetM) : forgetBigVal Z1 m → forgetBigVal Z2 m :=
  match m with
  | .pow r => f.app (op (.pow r))
  | .zero => f.app (op .zero)
  | .seq _ => f.app (op .zero)

private lemma forgetBigHom_nat {Z1 Z2 : DayCat PosetP} (f : Z1 ⟶ Z2) {m1 m2 : PosetMᵒᵖ}
    (h : m1 ⟶ m2) :
    (forgetBig Z1).map h ≫ (↾forgetBigHomApp f m2.unop) =
      (↾forgetBigHomApp f m1.unop) ≫ (forgetBig Z2).map h := by
  cases m1 with | op m1 =>
  cases m2 with | op m2 =>
  have hf := leOfHom h.unop
  cases m1 with
  | pow n1 =>
    cases m2 with
    | pow n2 => have h' : n2 = n1 := hf; subst h'; rfl
    | zero => exact False.elim hf
    | seq _ => exact False.elim hf
  | zero =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero => rfl
    | seq _ => exact False.elim hf
  | seq _ =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero => rfl
    | seq _ => rfl

private def forgetBigHom {Z1 Z2 : DayCat PosetP} (f : Z1 ⟶ Z2) :
    forgetBig Z1 ⟶ forgetBig Z2 where
  app m := ↾forgetBigHomApp f m.unop
  naturality _ _ h := forgetBigHom_nat f h

private def F_stab_equiv_app (E : PrLStabObj (ihom xP)) (n : ℕ)
    (m : PosetM) : forgetBigVal (E.obj n) m ≃
      ((ihom (F_PM.obj xP)).obj (forgetBig (E.obj (n + 1)))).obj (op m) :=
  match m with
  | .pow r =>
      ((Equiv.ofBijective ((E.equiv n).hom.app (op (.pow r)))
          (dayIso_app_bijective (E.equiv n) _)).trans
        (ihomP_ev (E.obj (n + 1)) (.pow r))).trans
        (ihomM_ev (forgetBig (E.obj (n + 1))) (.pow r)).symm
  | .zero =>
      ((Equiv.ofBijective ((E.equiv n).hom.app (op .zero))
          (dayIso_app_bijective (E.equiv n) _)).trans
        (ihomP_ev (E.obj (n + 1)) .zero)).trans
        (ihomM_ev (forgetBig (E.obj (n + 1))) .zero).symm
  | .seq k =>
      ((Equiv.ofBijective ((E.equiv n).hom.app (op .zero))
          (dayIso_app_bijective (E.equiv n) _)).trans
        (ihomP_ev (E.obj (n + 1)) .zero)).trans
        ((show (E.obj (n + 1)).obj (op .zero) =
            (forgetBig (E.obj (n + 1))).obj (op (.pow 1 * .seq k)) from by
            cases k <;> rfl) ▸
          (ihomM_ev (forgetBig (E.obj (n + 1))) (.seq k)).symm)

private lemma F_stab_equiv_nat (E : PrLStabObj (ihom xP)) (n : ℕ) {m1 m2 : PosetMᵒᵖ}
    (f : m1 ⟶ m2) :
    (forgetBig (E.obj n)).map f ≫ (Equiv.toIso (F_stab_equiv_app E n m2.unop)).hom =
      (Equiv.toIso (F_stab_equiv_app E n m1.unop)).hom ≫
        ((ihom (F_PM.obj xP)).obj (forgetBig (E.obj (n + 1)))).map f := by
  cases m1 with | op m1 =>
  cases m2 with | op m2 =>
  have hf := leOfHom f.unop
  cases m1 with
  | pow n1 =>
    cases m2 with
    | pow n2 =>
      have h' : n2 = n1 := hf
      subst h'
      ext u; apply (ihomM_ev (forgetBig (E.obj (n + 1))) (.pow n2)).injective; rfl
    | zero => exact False.elim hf
    | seq _ => exact False.elim hf
  | zero =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero =>
      ext u; apply (ihomM_ev (forgetBig (E.obj (n + 1))) .zero).injective; rfl
    | seq _ => exact False.elim hf
  | seq k =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero =>
      ext u; apply (ihomM_ev (forgetBig (E.obj (n + 1))) .zero).injective
      cases k <;> rfl
    | seq i =>
      ext u; apply (ihomM_ev (forgetBig (E.obj (n + 1))) (.seq i)).injective
      cases i with
      | zero => cases k <;> rfl
      | succ i =>
        cases k with
        | zero => exact False.elim (Nat.not_succ_le_zero i hf)
        | succ k => rfl

private def F_stab_obj (E : PrLStabObj (ihom xP)) : PrLStabObj (ihom (F_PM.obj xP)) where
  obj n := forgetBig (E.obj n)
  equiv n := NatIso.ofComponents (fun m => Equiv.toIso (F_stab_equiv_app E n m.unop))
    (fun f => F_stab_equiv_nat E n f)

private lemma F_stab_map_comm {E1 E2 : PrLStabObj (ihom xP)} (f : E1 ⟶ E2) (n : ℕ) :
    forgetBigHom (f.1 n) ≫ ((F_stab_obj E2).equiv n).hom =
      ((F_stab_obj E1).equiv n).hom ≫ (ihom (F_PM.obj xP)).map (forgetBigHom (f.1 (n + 1))) := by
  apply day_hom_ext; intro m u
  cases m with | op m =>
  apply (ihomM_ev (forgetBig (E2.obj (n + 1))) m).injective
  cases m with
  | pow r =>
    have hc := congrArg (ihomP_ev (E2.obj (n + 1)) (.pow r))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.2 n) (op (.pow r))) u)
    exact hc
  | zero =>
    have hc := congrArg (ihomP_ev (E2.obj (n + 1)) .zero)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.2 n) (op .zero)) u)
    exact hc
  | seq k =>
    have hc := congrArg (ihomP_ev (E2.obj (n + 1)) .zero)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (f.2 n) (op .zero)) u)
    cases k with
    | zero => exact hc
    | succ k => exact hc

private def F_stab_map {E1 E2 : PrLStabObj (ihom xP)} (f : E1 ⟶ E2) :
    F_stab_obj E1 ⟶ F_stab_obj E2 :=
  ⟨fun n => forgetBigHom (f.1 n), fun n => F_stab_map_comm f n⟩

private lemma F_stab_map_id (E : PrLStabObj (ihom xP)) :
    F_stab_map (𝟙 E) = 𝟙 (F_stab_obj E) := by
  apply Subtype.ext; funext n; apply day_hom_ext; intro m u; cases m with | op m => cases m <;> rfl

private lemma F_stab_map_comp {E1 E2 E3 : PrLStabObj (ihom xP)}
    (f : E1 ⟶ E2) (g : E2 ⟶ E3) :
    F_stab_map (f ≫ g) = F_stab_map f ≫ F_stab_map g := by
  apply Subtype.ext; funext n; apply day_hom_ext; intro m u; cases m with | op m => cases m <;> rfl

private def F_stab : PrLStabObj (ihom xP) ⥤ PrLStabObj (ihom (F_PM.obj xP)) where
  obj := F_stab_obj
  map := F_stab_map
  map_id := F_stab_map_id
  map_comp := F_stab_map_comp

/-! #### Proving `F_stab ⊣ prLStabMapRight G_PM γ_PM` -/

private def stabAdjTo_app {E : PrLStabObj (ihom xP)} {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (β : F_stab.obj E ⟶ E') (n : ℕ)
    (p : PosetP) : (E.obj n).obj (op p) → (G_PM.obj (E'.obj n)).obj (op p) :=
  match p with
  | .pow r => (β.1 n).app (op (.pow r))
  | .zero => (β.1 n).app (op .zero)
  | .big => fun u =>
      ⟨fun k => (β.1 n).app (op (.seq k))
          ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u),
       fun k => by
         have hnat := ConcreteCategory.congr_hom
           ((β.1 n).naturality
             (homOfLE (show PosetM.seq k ≤ PosetM.seq (k + 1) from Nat.le_succ k)).op)
           ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u)
         exact hnat.symm⟩

private lemma stabAdjTo_nat {E : PrLStabObj (ihom xP)} {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (β : F_stab.obj E ⟶ E') (n : ℕ) {p1 p2 : PosetPᵒᵖ} (f : p1 ⟶ p2) :
    (E.obj n).map f ≫ (↾stabAdjTo_app β n p2.unop) =
      (↾stabAdjTo_app β n p1.unop) ≫ (G_PM.obj (E'.obj n)).map f := by
  cases p1 with | op p1 =>
  cases p2 with | op p2 =>
  have hf := leOfHom f.unop
  cases p1 <;> cases p2 <;> simp_all [LE.le, posetPLe]
  · subst hf; rename_i r; ext u
    have hx : (E.obj n).map (𝟙 (op (PosetP.pow r))) u = u := by rw [(E.obj n).map_id]; rfl
    exact congrArg (fun (v : (E.obj n).obj (op (PosetP.pow r))) =>
      (β.1 n).app (op (PosetM.pow r)) v) hx
  · ext u
    have hx : (E.obj n).map (𝟙 (op PosetP.zero)) u = u := by rw [(E.obj n).map_id]; rfl
    exact congrArg (fun (v : (E.obj n).obj (op PosetP.zero)) =>
      (β.1 n).app (op PosetM.zero) v) hx
  · ext u
    exact ConcreteCategory.congr_hom
      ((β.1 n).naturality (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op)
      ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u)
  · ext u; apply Subtype.ext; funext k
    have hx : (E.obj n).map (𝟙 (op PosetP.big)) u = u := by rw [(E.obj n).map_id]; rfl
    exact congrArg (fun v => (β.1 n).app (op (PosetM.seq k))
      ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op v)) hx

private def stabAdjTo_level {E : PrLStabObj (ihom xP)} {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (β : F_stab.obj E ⟶ E') (n : ℕ) : E.obj n ⟶ G_PM.obj (E'.obj n) where
  app p := ↾stabAdjTo_app β n p.unop
  naturality _ _ f := stabAdjTo_nat β n f

private lemma stabAdjTo_comm {E : PrLStabObj (ihom xP)} {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (β : F_stab.obj E ⟶ E') (n : ℕ) :
    stabAdjTo_level β n ≫ (((prLStabMapRight G_PM γ_PM).obj E').equiv n).hom =
      (E.equiv n).hom ≫ (ihom xP).map (stabAdjTo_level β (n + 1)) := by
  apply day_hom_ext; intro p u
  apply (ihomP_ev _ _).injective
  cases p with | op p =>
  cases p with
  | pow r =>
    have h1 := γ_PM_ev_pow (E'.obj (n + 1)) r
      ((E'.equiv n).hom.app (op (.pow r)) ((β.1 n).app (op (.pow r)) u))
    have h2 := congrArg (ihomM_ev (E'.obj (n + 1)) (.pow r))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (β.2 n) (op (.pow r))) u)
    exact h1.trans h2
  | zero =>
    have h1 := γ_PM_ev_zero (E'.obj (n + 1))
      ((E'.equiv n).hom.app (op .zero) ((β.1 n).app (op .zero) u))
    have h2 := congrArg (ihomM_ev (E'.obj (n + 1)) .zero)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (β.2 n) (op .zero)) u)
    exact h1.trans h2
  | big =>
    apply Subtype.ext; funext k
    have h1 := γ_PM_ev_big (E'.obj (n + 1))
      (G_PM_map_app (E'.equiv n).hom .big (stabAdjTo_app β n .big u)) k
    have h2 := congrArg (ihomM_ev (E'.obj (n + 1)) (.seq (k + 1)))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (β.2 n) (op (.seq (k + 1))))
        ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u))
    have h3 := congrArg (ihomP_ev (E.obj (n + 1)) .zero)
      (ConcreteCategory.congr_hom
        ((E.equiv n).hom.naturality (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op) u)
    change ihomP_ev (E.obj (n + 1)) .zero
        ((E.equiv n).hom.app (op .zero)
          ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u)) =
      (E.obj (n + 1)).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op
        (ihomP_ev (E.obj (n + 1)) .big ((E.equiv n).hom.app (op .big) u)) at h3
    change (ihomP_ev (G_PM.obj (E'.obj (n + 1))) .big
      ((γ_PM.hom.app (E'.obj (n + 1))).app (op .big)
        (G_PM_map_app (E'.equiv n).hom .big (stabAdjTo_app β n .big u)))).1 k =
      (β.1 (n + 1)).app (op (.seq k))
        ((E.obj (n + 1)).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op
          (ihomP_ev (E.obj (n + 1)) .big ((E.equiv n).hom.app (op .big) u)))
    exact h1.trans (h2.trans (congrArg ((β.1 (n + 1)).app (op (.seq k))) h3))

private def stabAdjTo {E : PrLStabObj (ihom xP)} {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (β : F_stab.obj E ⟶ E') : E ⟶ (prLStabMapRight G_PM γ_PM).obj E' :=
  ⟨stabAdjTo_level β, stabAdjTo_comm β⟩

private noncomputable def stabAdjFrom_app {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (α : E ⟶ (prLStabMapRight G_PM γ_PM).obj E') (n : ℕ)
    (m : PosetM) : forgetBigVal (E.obj n) m → (E'.obj n).obj (op m) :=
  match m with
  | .pow r => (α.1 n).app (op (.pow r))
  | .zero => (α.1 n).app (op .zero)
  | .seq k => fun v => (prLStabM_seqZeroEquiv E' n k).symm ((α.1 n).app (op .zero) v)

private lemma stabAdjFrom_nat {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (α : E ⟶ (prLStabMapRight G_PM γ_PM).obj E') (n : ℕ) {m1 m2 : PosetMᵒᵖ} (f : m1 ⟶ m2) :
    (forgetBig (E.obj n)).map f ≫ (↾stabAdjFrom_app α n m2.unop) =
      (↾stabAdjFrom_app α n m1.unop) ≫ (E'.obj n).map f := by
  cases m1 with | op m1 =>
  cases m2 with | op m2 =>
  have hf := leOfHom f.unop
  cases m1 with
  | pow n1 =>
    cases m2 with
    | pow n2 =>
      have h' : n2 = n1 := hf
      subst h'; ext u
      change (α.1 n).app _ u = (E'.obj n).map (𝟙 _) ((α.1 n).app _ u)
      rw [(E'.obj n).map_id]; rfl
    | zero => exact False.elim hf
    | seq _ => exact False.elim hf
  | zero =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero =>
      ext u
      change (α.1 n).app _ u = (E'.obj n).map (𝟙 _) ((α.1 n).app _ u)
      rw [(E'.obj n).map_id]; rfl
    | seq _ => exact False.elim hf
  | seq j =>
    cases m2 with
    | pow _ => exact False.elim hf
    | zero =>
      ext v
      exact ((prLStabM_seqZeroEquiv E' n j).apply_symm_apply ((α.1 n).app (op .zero) v)).symm
    | seq i =>
      ext v
      apply (prLStabM_seqZeroEquiv E' n i).injective
      have hL : (prLStabM_seqZeroEquiv E' n i)
          ((prLStabM_seqZeroEquiv E' n i).symm ((α.1 n).app (op .zero) v)) =
          (α.1 n).app (op .zero) v :=
        (prLStabM_seqZeroEquiv E' n i).apply_symm_apply _
      have hR : ((E'.obj n).map (homOfLE (show PosetM.seq i ≤ PosetM.seq j from hf)).op ≫
          (E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq i from trivial)).op)
          ((prLStabM_seqZeroEquiv E' n j).symm ((α.1 n).app (op .zero) v)) =
          (α.1 n).app (op .zero) v := by
        rw [← (E'.obj n).map_comp]
        exact (prLStabM_seqZeroEquiv E' n j).apply_symm_apply _
      exact hL.trans hR.symm

private noncomputable def stabAdjFrom_level {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (α : E ⟶ (prLStabMapRight G_PM γ_PM).obj E') (n : ℕ) :
    forgetBig (E.obj n) ⟶ E'.obj n where
  app m := ↾stabAdjFrom_app α n m.unop
  naturality _ _ f := stabAdjFrom_nat α n f

private lemma stabAdjFrom_comm {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (α : E ⟶ (prLStabMapRight G_PM γ_PM).obj E') (n : ℕ) :
    stabAdjFrom_level α n ≫ (E'.equiv n).hom =
      ((F_stab_obj E).equiv n).hom ≫ (ihom (F_PM.obj xP)).map (stabAdjFrom_level α (n + 1)) := by
  apply day_hom_ext; intro m u
  cases m with | op m =>
  apply (ihomM_ev (E'.obj (n + 1)) m).injective
  cases m with
  | pow r =>
    have hc := congrArg (ihomP_ev (G_PM.obj (E'.obj (n + 1))) (.pow r))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (α.2 n) (op (.pow r))) u)
    have h1 := γ_PM_ev_pow (E'.obj (n + 1)) r
      ((E'.equiv n).hom.app (op (.pow r)) ((α.1 n).app (op (.pow r)) u))
    exact h1.symm.trans hc
  | zero =>
    have hc := congrArg (ihomP_ev (G_PM.obj (E'.obj (n + 1))) .zero)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (α.2 n) (op .zero)) u)
    have h1 := γ_PM_ev_zero (E'.obj (n + 1))
      ((E'.equiv n).hom.app (op .zero) ((α.1 n).app (op .zero) u))
    exact h1.symm.trans hc
  | seq k =>
    have hzc : ihomM_ev (E'.obj (n + 1)) .zero
        ((E'.equiv n).hom.app (op .zero) ((α.1 n).app (op .zero) u)) =
        (α.1 (n + 1)).app (op .zero)
          (ihomP_ev (E.obj (n + 1)) .zero ((E.equiv n).hom.app (op .zero) u)) := by
      have hc := congrArg (ihomP_ev (G_PM.obj (E'.obj (n + 1))) .zero)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (α.2 n) (op .zero)) u)
      have h1 := γ_PM_ev_zero (E'.obj (n + 1))
        ((E'.equiv n).hom.app (op .zero) ((α.1 n).app (op .zero) u))
      exact h1.symm.trans hc
    have hnat := ConcreteCategory.congr_hom
      ((E'.equiv n).hom.naturality (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op)
      ((prLStabM_seqZeroEquiv E' n k).symm ((α.1 n).app (op .zero) u))
    have hnat' := congrArg (ihomM_ev (E'.obj (n + 1)) .zero) hnat
    change ihomM_ev (E'.obj (n + 1)) .zero ((E'.equiv n).hom.app (op .zero)
        ((E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op
          ((prLStabM_seqZeroEquiv E' n k).symm ((α.1 n).app (op .zero) u)))) =
      (E'.obj (n + 1)).map (homOfLE (day_mul_le_mul_left
        (show PosetM.zero ≤ PosetM.seq k from trivial) (.pow 1))).op
        (ihomM_ev (E'.obj (n + 1)) (.seq k)
          ((E'.equiv n).hom.app (op (.seq k))
            ((prLStabM_seqZeroEquiv E' n k).symm ((α.1 n).app (op .zero) u)))) at hnat'
    have happ : (E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op
        ((prLStabM_seqZeroEquiv E' n k).symm ((α.1 n).app (op .zero) u)) =
        (α.1 n).app (op .zero) u :=
      (prLStabM_seqZeroEquiv E' n k).apply_symm_apply _
    rw [happ] at hnat'
    cases k with
    | zero =>
      change ihomM_ev (E'.obj (n + 1)) (.seq 0)
        ((E'.equiv n).hom.app (op (.seq 0))
          ((prLStabM_seqZeroEquiv E' n 0).symm ((α.1 n).app (op .zero) u))) = _
      have hid : (E'.obj (n + 1)).map (homOfLE (day_mul_le_mul_left
          (show PosetM.zero ≤ PosetM.seq 0 from trivial) (.pow 1))).op
          (ihomM_ev (E'.obj (n + 1)) (.seq 0)
            ((E'.equiv n).hom.app (op (.seq 0))
              ((prLStabM_seqZeroEquiv E' n 0).symm ((α.1 n).app (op .zero) u)))) =
          ihomM_ev (E'.obj (n + 1)) (.seq 0)
            ((E'.equiv n).hom.app (op (.seq 0))
              ((prLStabM_seqZeroEquiv E' n 0).symm ((α.1 n).app (op .zero) u))) := by
        change (E'.obj (n + 1)).map (𝟙 (op .zero)) _ = _
        rw [(E'.obj (n + 1)).map_id]; rfl
      rw [← hid, ← hnat', hzc]
      rfl
    | succ k =>
      apply (prLStabM_seqZeroEquiv E' (n + 1) k).injective
      change (E'.obj (n + 1)).map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op
        (ihomM_ev (E'.obj (n + 1)) (.seq (k + 1))
          ((E'.equiv n).hom.app (op (.seq (k + 1)))
            ((prLStabM_seqZeroEquiv E' n (k + 1)).symm ((α.1 n).app (op .zero) u)))) =
        (prLStabM_seqZeroEquiv E' (n + 1) k)
          ((prLStabM_seqZeroEquiv E' (n + 1) k).symm
            ((α.1 (n + 1)).app (op .zero)
              (ihomP_ev (E.obj (n + 1)) .zero ((E.equiv n).hom.app (op .zero) u))))
      exact hnat'.symm.trans (hzc.trans
        ((prLStabM_seqZeroEquiv E' (n + 1) k).apply_symm_apply _).symm)

private noncomputable def stabAdjFrom {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (α : E ⟶ (prLStabMapRight G_PM γ_PM).obj E') : F_stab.obj E ⟶ E' :=
  ⟨stabAdjFrom_level α, stabAdjFrom_comm α⟩

private lemma stabAdj_left_inv {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))} (β : F_stab.obj E ⟶ E') :
    stabAdjFrom (stabAdjTo β) = β := by
  apply Subtype.ext; funext n; apply day_hom_ext; intro m u
  cases m with | op m =>
  cases m with
  | pow r => rfl
  | zero => rfl
  | seq k =>
    apply (prLStabM_seqZeroEquiv E' n k).injective
    change (prLStabM_seqZeroEquiv E' n k)
        ((prLStabM_seqZeroEquiv E' n k).symm ((β.1 n).app (op .zero) u)) =
      (E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op
        ((β.1 n).app (op (.seq k)) u)
    rw [(prLStabM_seqZeroEquiv E' n k).apply_symm_apply]
    exact ConcreteCategory.congr_hom
      ((β.1 n).naturality (homOfLE (show PosetM.zero ≤ PosetM.seq k from trivial)).op) u

private lemma stabAdj_right_inv {E : PrLStabObj (ihom xP)}
    {E' : PrLStabObj (ihom (F_PM.obj xP))}
    (α : E ⟶ (prLStabMapRight G_PM γ_PM).obj E') :
    stabAdjTo (stabAdjFrom α) = α := by
  apply Subtype.ext; funext n; apply day_hom_ext; intro p u
  cases p with | op p =>
  cases p with
  | pow r => rfl
  | zero => rfl
  | big =>
    apply Subtype.ext; funext k
    apply (prLStabM_seqZeroEquiv E' n k).injective
    have hL : (prLStabM_seqZeroEquiv E' n k)
        ((prLStabM_seqZeroEquiv E' n k).symm
          ((α.1 n).app (op .zero)
            ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u))) =
        (α.1 n).app (op .zero)
          ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u) :=
      (prLStabM_seqZeroEquiv E' n k).apply_symm_apply _
    have hnat := ConcreteCategory.congr_hom
      ((α.1 n).naturality (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op) u
    change (α.1 n).app (op .zero)
        ((E.obj n).map (homOfLE (show PosetP.zero ≤ PosetP.big from trivial)).op u) =
      (E'.obj n).map (homOfLE (show PosetM.zero ≤ PosetM.seq 0 from trivial)).op
        (((α.1 n).app (op .big) u).1 0) at hnat
    exact hL.trans (hnat.trans (seqLim_zero_eq (E'.obj n) ((α.1 n).app (op .big) u) k).symm)

private noncomputable def adj_stab : F_stab ⊣ prLStabMapRight G_PM γ_PM :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun E E' => ⟨stabAdjTo, stabAdjFrom, stabAdj_left_inv, stabAdj_right_inv⟩
      homEquiv_naturality_left_symm := fun f g => by
        apply Subtype.ext; funext n; apply day_hom_ext; intro m u
        cases m with | op m =>
        cases m <;> rfl
      homEquiv_naturality_right := fun f g => by
        apply Subtype.ext; funext n; apply day_hom_ext; intro p u
        cases p with | op p =>
        cases p <;> rfl }

/-! ### Part 2.5: Witnessing `¬ F_stab.Full` and `¬ F_stab.Faithful` -/

private def constSpecVal (SB Sz : Type 0) (p : PosetP) : Type 0 :=
  match p with
  | .pow _ => PEmpty
  | .zero => Sz
  | .big => SB

private def constSpecMap {SB Sz : Type 0} (r : SB → Sz) {p1 p2 : PosetP} (h : p2 ≤ p1) :
    constSpecVal SB Sz p1 → constSpecVal SB Sz p2 :=
  match p1, p2, h with
  | .pow _, .pow _, _ => PEmpty.elim
  | .zero, .zero, _ => id
  | .big, .zero, _ => r
  | .big, .big, _ => id

private lemma constSpecMap_id {SB Sz : Type 0} (r : SB → Sz) (p : PosetPᵒᵖ) :
    (↾constSpecMap r (leOfHom (𝟙 p).unop)) = 𝟙 (constSpecVal SB Sz p.unop) := by
  cases p with | op p => cases p with
  | pow _ => ext x; exact PEmpty.elim x
  | zero => rfl
  | big => rfl

private lemma constSpecMap_comp {SB Sz : Type 0} (r : SB → Sz) {p1 p2 p3 : PosetPᵒᵖ}
    (f : p1 ⟶ p2) (g : p2 ⟶ p3) :
    (↾constSpecMap r (leOfHom (f ≫ g).unop)) =
      (↾constSpecMap r (leOfHom f.unop)) ≫ (↾constSpecMap r (leOfHom g.unop)) := by
  cases p1 with | op p1 =>
  cases p2 with | op p2 =>
  cases p3 with | op p3 =>
  have hf := leOfHom f.unop
  have hg := leOfHom g.unop
  cases p1 <;> cases p2 <;> cases p3 <;> simp_all [LE.le, posetPLe] <;>
    (try (ext x; exact PEmpty.elim x)) <;> rfl

private def constSpecObj {SB Sz : Type 0} (r : SB → Sz) : DayCat PosetP where
  obj p := constSpecVal SB Sz p.unop
  map f := ↾constSpecMap r (leOfHom f.unop)
  map_id := constSpecMap_id r
  map_comp := constSpecMap_comp r

private def constSpecEquivApp {SB Sz : Type 0} (r : SB → Sz)
    (p : PosetP) : constSpecVal SB Sz p ≃ ((ihom xP).obj (constSpecObj r)).obj (op p) :=
  match p with
  | .pow n => (Equiv.refl PEmpty).trans (ihomP_ev (constSpecObj r) (.pow n)).symm
  | .zero => (Equiv.refl Sz).trans (ihomP_ev (constSpecObj r) .zero).symm
  | .big => (Equiv.refl SB).trans (ihomP_ev (constSpecObj r) .big).symm

private lemma constSpecEquiv_nat {SB Sz : Type 0} (r : SB → Sz) {p1 p2 : PosetPᵒᵖ}
    (f : p1 ⟶ p2) :
    (constSpecObj r).map f ≫ (Equiv.toIso (constSpecEquivApp r p2.unop)).hom =
      (Equiv.toIso (constSpecEquivApp r p1.unop)).hom ≫
        ((ihom xP).obj (constSpecObj r)).map f := by
  cases p1 with | op p1 =>
  cases p2 with | op p2 =>
  have hf := leOfHom f.unop
  cases p1 <;> cases p2 <;> simp_all [LE.le, posetPLe]
  · ext u; exact PEmpty.elim u
  · ext u; apply (ihomP_ev _ _).injective; rfl
  · ext u; apply (ihomP_ev _ _).injective; rfl
  · ext u; apply (ihomP_ev _ _).injective; rfl

private def constSpec {SB Sz : Type 0} (r : SB → Sz) : PrLStabObj (ihom xP) where
  obj _ := constSpecObj r
  equiv _ := NatIso.ofComponents (fun p => Equiv.toIso (constSpecEquivApp r p.unop))
    (fun f => constSpecEquiv_nat r f)

private lemma F_stab_not_full : ¬ F_stab.Full := by
  intro hFull
  let E1 := constSpec (id : PUnit → PUnit)
  let E2 := constSpec (PEmpty.elim : PEmpty → PUnit)
  have hobj : F_stab.obj E1 = F_stab.obj E2 := by
    dsimp [F_stab, F_stab_obj, E1, E2, constSpec]
    congr 1
    funext n
    apply Iso.ext
    apply day_hom_ext; intro m u
    cases m with | op m =>
    apply (ihomM_ev _ m).injective
    cases m with
    | pow _ => exact PEmpty.elim u
    | zero => rfl
    | seq k => cases k <;> rfl
  let g : F_stab.obj E1 ⟶ F_stab.obj E2 := eqToHom hobj
  have hpre := hFull.map_surjective g
  obtain ⟨f, _⟩ := hpre
  exact PEmpty.elim ((f.1 0).app (op .big) PUnit.unit)

private def boolEndoObj (h : Bool → Bool) :
    constSpecObj (fun _ : Bool => PUnit.unit) ⟶ constSpecObj (fun _ : Bool => PUnit.unit) where
  app p :=
    match p with
    | op (.pow _) => ↾PEmpty.elim
    | op .zero => ↾id
    | op .big => ↾h
  naturality p1 p2 f := by
    cases p1 with | op p1 =>
    cases p2 with | op p2 =>
    have hf := leOfHom f.unop
    cases p1 <;> cases p2 <;> simp_all [LE.le, posetPLe] <;>
      (try (ext x; exact PEmpty.elim x)) <;> rfl

private lemma boolEndo_comm (h : Bool → Bool) (n : ℕ) :
    boolEndoObj h ≫ ((constSpec (fun _ : Bool => PUnit.unit)).equiv n).hom =
      ((constSpec (fun _ : Bool => PUnit.unit)).equiv n).hom ≫ (ihom xP).map (boolEndoObj h) := by
  apply day_hom_ext; intro p u
  apply (ihomP_ev _ _).injective
  cases p with | op p =>
  cases p with
  | pow _ => exact PEmpty.elim u
  | zero => rfl
  | big => rfl

private def boolEndo (h : Bool → Bool) :
    constSpec (fun _ : Bool => PUnit.unit) ⟶ constSpec (fun _ : Bool => PUnit.unit) :=
  ⟨fun _ => boolEndoObj h, boolEndo_comm h⟩

private lemma F_stab_not_faithful : ¬ F_stab.Faithful := by
  intro hFaith
  have hmap : F_stab.map (boolEndo id) = F_stab.map (boolEndo (fun _ => true)) := by
    apply Subtype.ext; funext n; apply day_hom_ext; intro m u
    cases m with | op m =>
    cases m with
    | pow _ => exact PEmpty.elim u
    | zero => rfl
    | seq _ => rfl
  have heq : boolEndo id = boolEndo (fun _ => true) := hFaith.map_injective hmap
  have hfalse : false = true :=
    congrFun (congrArg (fun (f : constSpec (fun _ : Bool => PUnit.unit) ⟶
        constSpec (fun _ : Bool => PUnit.unit)) =>
      fun (x : Bool) => (f.1 0).app (op .big) x) heq) false
  exact Bool.false_ne_true hfalse

private theorem part2_proof :
    ∃ (C : Type 1) (_ : Category.{0} C) (D : Type 1) (_ : Category.{0} D)
      (_ : IsLocallyFinitelyPresentable.{0} C) (_ : IsLocallyFinitelyPresentable.{0} D)
      (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : MonoidalClosed C)
      (_ : MonoidalCategory D) (_ : SymmetricCategory D) (_ : MonoidalClosed D)
      (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G)
      (_ : F.Braided) (_ : PreservesColimits F)
      (x : C) (_ : IsFinitelyPresentable.{0} x) (_ : IsFinitelyPresentable.{0} (F.obj x))
      (γ : ihom (F.obj x) ⋙ G ≅ G ⋙ ihom x)
      (F_stab : PrLStabObj (ihom x) ⥤ PrLStabObj (ihom (F.obj x))),
      F.Full ∧ F.Faithful ∧
      cyclicPerm x = 𝟙 ((x ⊗ x) ⊗ x) ∧
      IsCanonicalMate adj x γ ∧
      Nonempty (F_stab ⊣ prLStabMapRight G γ) ∧
      ¬ F_stab.Full ∧ ¬ F_stab.Faithful :=
by
  refine ⟨DayCat PosetP, instCategoryDayCat PosetP, DayCat PosetM, instCategoryDayCat PosetM,
    instLFPDayCat PosetP, instLFPDayCat PosetM,
    instMonoidalDayCat PosetP, instSymmetricDayCat PosetP, instMonoidalClosedDayCat PosetP,
    instMonoidalDayCat PosetM, instSymmetricDayCat PosetM, instMonoidalClosedDayCat PosetM,
    F_PM, G_PM, adj_PM,
    instBraidedFPM, adj_PM.leftAdjoint_preservesColimits,
    xP, isFP_xP, isFP_F_PM_xP,
    γ_PM, F_stab, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact F_PM_full_faithful.1
  · exact F_PM_full_faithful.2
  · exact @cyclicPerm_isolated PosetP instPartialOrderPosetP instCommMonoidPosetP
      instMulLeftMonoPosetP (PosetP.pow 1) posetP_pow1_isolated
  · exact isCanonicalMate_γ_PM
  · exact ⟨adj_stab⟩
  · exact F_stab_not_full
  · exact F_stab_not_faithful

end Part2Proof

end OMA.S_mo_268617

theorem OMA.solution : type_of% @OMA.S_mo_268617.main :=
  ⟨OMA.S_mo_268617.part1a_proof, OMA.S_mo_268617.part1b_proof, OMA.S_mo_268617.part2_proof⟩
