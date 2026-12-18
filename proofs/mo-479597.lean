import OMAStatements.S_mo_479597

/-
Crux. For every abelian category A, every double complex B in A, every
integer r at least one, every x in ℤ × ℤ, and every integer n, put
p_n = x.1 + n * r and t_n = x.1 + x.2 + n. For each s in {0,1}, let G_s
in degree n be the image of the map on degree t_n cochains in
[p_n+s,p_(n+1)+2) that are closed after restriction to [p_n+s,p_(n+1)+s).
The map records the cochain in columns [p_n,p_n+2) and its differential
in columns [p_(n+1),p_(n+1)+2), extending the cochain by zero as needed.
The differential on these pairs sends (a,b) to (b,0).

Let N be the kernel of the projection from G_0 to the r-th page strand,
defined via H^[t_n]([p_n,p_(n+1))) in degree n, and let i : G_1 ⟶ N be
the inclusion. For every object U of A and maps z : U ⟶ N.X n and
v : U ⟶ G_1.X (n+1) satisfying z ≫ N.d n (n+1) = v ≫ i.f (n+1), there
exist an object V, an epimorphism e : V ⟶ U, and maps a : V ⟶ G_1.X n
and b : V ⟶ N.X (n-1) such that
e ≫ z = a ≫ i.f n + b ≫ N.d (n-1) n.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Preadditive CategoryTheory.Category
open HomologicalComplex
open OMA.S_mo_479597

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{max u v} A]

private lemma lift_chain_map {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    lifts K L (fun n => homologyMap f n) :=
  ⟨DerivedCategory.Q.map f, DerivedCategory.homologyFunctorFactors_hom_naturality f⟩

private lemma lift_inverse {K L : CochainComplex A ℤ} (f : K ⟶ L) [QuasiIso f] :
    lifts L K (fun n => inv (homologyMap f n)) := by
  refine ⟨inv (DerivedCategory.Q.map f), fun n => ?_⟩
  rw [Functor.map_inv]
  apply (IsIso.inv_comp_eq _).2
  erw [DerivedCategory.homologyFunctorFactors_hom_naturality_assoc f n]
  erw [IsIso.hom_inv_id (homologyMap f n), comp_id]

private lemma lift_comp {K L M : CochainComplex A ℤ}
    {f : ∀ n : ℤ, K.homology n ⟶ L.homology n}
    {g : ∀ n : ℤ, L.homology n ⟶ M.homology n}
    (hf : lifts K L f) (hg : lifts L M g) :
    lifts K M (fun n => f n ≫ g n) := by
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨ψ, hψ⟩ := hg
  exact ⟨φ ≫ ψ, fun n => by
    rw [Functor.map_comp, Category.assoc, hψ n]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ g n) (hφ n)).trans (Category.assoc _ _ _))⟩

private lemma cone_homology {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    (n : ℤ) :
    homologyMap (CochainComplex.mappingCone.triangle S.f).mor₃ n =
      homologyMap (CochainComplex.mappingCone.descShortComplex S) n ≫ hS.δ n (n + 1) rfl ≫
        ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
          (1 : ℤ) n (n + 1) (add_comm 1 n)).inv.app S.X₁ := by
  have h := CochainComplex.homologySequenceδ_quotient_mapTriangle_obj
    (CochainComplex.mappingCone.triangle S.f) n (n + 1) rfl
  change (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) 0).homologySequenceδ
    (CochainComplex.mappingCone.triangleh S.f) n (n + 1) rfl = _ at h
  rw [CochainComplex.mappingCone.homologySequenceδ_triangleh hS] at h
  let cone := CochainComplex.mappingCone S.f
  let d := hS.δ n (n + 1) rfl
  let m := homologyMap (CochainComplex.mappingCone.descShortComplex S) n
  let k : (CochainComplex.mappingCone S.f).homology n ⟶ (S.X₁⟦(1 : ℤ)⟧).homology n :=
    homologyMap (CochainComplex.mappingCone.triangle S.f).mor₃ n
  let a : _ ⟶ cone.homology n :=
    (HomotopyCategory.homologyFunctorFactors A (.up ℤ) n).hom.app cone
  let b : S.X₁.homology (n + 1) ⟶ _ :=
    (HomotopyCategory.homologyFunctorFactors A (.up ℤ) (n + 1)).inv.app S.X₁
  let σ := (homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
    (1 : ℤ) n (n + 1) (add_comm 1 n)
  let sh : (S.X₁⟦(1 : ℤ)⟧).homology n ⟶ S.X₁.homology (n + 1) := σ.hom.app S.X₁
  let si : S.X₁.homology (n + 1) ⟶ (S.X₁⟦(1 : ℤ)⟧).homology n := σ.inv.app S.X₁
  have h₀ : a ≫ m ≫ d ≫ b = a ≫ (k ≫ sh) ≫ b := by
    dsimp only [Functor.shiftMap] at h
    exact h
  haveI : Epi a := inferInstanceAs (Epi ((HomotopyCategory.homologyFunctorFactors A (.up ℤ) n).hom.app cone))
  haveI : Mono b := inferInstanceAs (Mono ((HomotopyCategory.homologyFunctorFactors A (.up ℤ) (n + 1)).inv.app S.X₁))
  have h₁ : m ≫ d = k ≫ sh := by
    apply (cancel_mono b).1
    apply (cancel_epi a).1
    rw [Category.assoc m d b]
    exact h₀
  have h₂ : sh ≫ si = 𝟙 _ := σ.hom_inv_id_app S.X₁
  change k = m ≫ d ≫ si
  erw [← Category.assoc m d si, h₁, Category.assoc k sh si, h₂, Category.comp_id]

private lemma lift_connecting {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    {T L : CochainComplex A ℤ} (i : T ⟶ S.X₁) [QuasiIso i] (q : T ⟶ L)
    {f : ∀ n : ℤ, S.X₃.homology n ⟶ (L⟦(1 : ℤ)⟧).homology n}
    (hf : ∀ n, f n ≫ ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
      (1 : ℤ) n (n + 1) (add_comm 1 n)).hom.app L =
        hS.δ n (n + 1) rfl ≫ inv (homologyMap i (n + 1)) ≫ homologyMap q (n + 1)) :
    lifts S.X₃ (L⟦(1 : ℤ)⟧) f := by
  letI := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have h := lift_comp (lift_inverse (CochainComplex.mappingCone.descShortComplex S))
    (lift_comp (lift_chain_map (CochainComplex.mappingCone.triangle S.f).mor₃)
      (lift_comp (lift_inverse (i⟦(1 : ℤ)⟧')) (lift_chain_map (q⟦(1 : ℤ)⟧'))))
  convert h using 1
  funext n
  let σ := (homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
    (1 : ℤ) n (n + 1) (add_comm 1 n)
  let m := homologyMap (CochainComplex.mappingCone.descShortComplex S) n
  let k : (CochainComplex.mappingCone S.f).homology n ⟶ (S.X₁⟦(1 : ℤ)⟧).homology n :=
    homologyMap (CochainComplex.mappingCone.triangle S.f).mor₃ n
  let d := hS.δ n (n + 1) rfl
  let q₀ := homologyMap (q⟦(1 : ℤ)⟧') n
  let q₁ := homologyMap q (n + 1)
  let i₀ := homologyMap (i⟦(1 : ℤ)⟧') n
  let i₁ := homologyMap i (n + 1)
  letI : IsIso i₀ := (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 inferInstance n)
  letI : IsIso i₁ := (quasiIsoAt_iff_isIso_homologyMap _ (n + 1)).1 ((quasiIso_iff _).1 inferInstance _)
  letI : IsIso m := (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((quasiIso_iff _).1 inferInstance n)
  let shL : (L⟦(1 : ℤ)⟧).homology n ⟶ L.homology (n + 1) := σ.hom.app L
  let shT : (T⟦(1 : ℤ)⟧).homology n ⟶ T.homology (n + 1) := σ.hom.app T
  let shN : (S.X₁⟦(1 : ℤ)⟧).homology n ⟶ S.X₁.homology (n + 1) := σ.hom.app S.X₁
  let si : S.X₁.homology (n + 1) ⟶ (S.X₁⟦(1 : ℤ)⟧).homology n := σ.inv.app S.X₁
  haveI : Mono shL := inferInstanceAs (Mono (σ.hom.app L))
  have natq : q₀ ≫ shL = shT ≫ q₁ := σ.hom.naturality q
  have nati : i₀ ≫ shN = shT ≫ i₁ := σ.hom.naturality i
  let j₀ := inv i₀
  let j₁ := inv i₁
  let m' := inv m
  have hi : j₀ ≫ shT = shN ≫ j₁ := by
    dsimp only [j₀, j₁]
    apply (cancel_epi i₀).1
    simp only [IsIso.hom_inv_id_assoc, reassoc_of% nati, IsIso.hom_inv_id, Category.comp_id]
  have hk : k = m ≫ d ≫ si := cone_homology hS n
  have hh : si ≫ shN = 𝟙 _ := σ.inv_hom_id_app S.X₁
  have hf' : f n ≫ shL = d ≫ j₁ ≫ q₁ := hf n
  change f n = m' ≫ k ≫ j₀ ≫ q₀
  apply (cancel_mono shL).1
  rw [hf']
  have hm : m' ≫ m = 𝟙 _ := IsIso.inv_hom_id m
  calc
    d ≫ j₁ ≫ q₁ = m' ≫ (m ≫ d ≫ j₁ ≫ q₁) := by rw [reassoc_of% hm]
    _ = m' ≫ (m ≫ d ≫ si ≫ shN ≫ j₁ ≫ q₁) := by rw [reassoc_of% hh]
    _ = m' ≫ (m ≫ d ≫ si ≫ j₀ ≫ shT ≫ q₁) := by rw [reassoc_of% hi]
    _ = (m' ≫ k ≫ j₀ ≫ q₀) ≫ shL := by
      calc
        m' ≫ m ≫ d ≫ si ≫ j₀ ≫ shT ≫ q₁ =
            m' ≫ k ≫ j₀ ≫ shT ≫ q₁ := by erw [reassoc_of% hk]
        _ = (m' ≫ k ≫ j₀ ≫ q₀) ≫ shL := by
          erw [Category.assoc m' (k ≫ j₀ ≫ q₀) shL,
            Category.assoc k (j₀ ≫ q₀) shL, Category.assoc j₀ q₀ shL, natq]

section
variable (B : DoubleComplex A)

private lemma diag_id (a b n : ℤ) :
    stripDiag B a b a b n = 𝟙 _ :=
  congrFun (congrArg HomologicalComplex.Hom.f (stripMapId B a b)) n

private lemma diag_comp {a b c d e f : ℤ} (n : ℤ)
    (h : ∀ p : ℤ, a ≤ p → p < b → e ≤ p → p < f → c ≤ p ∧ p < d) :
    stripDiag B a b c d n ≫ stripDiag B c d e f n = stripDiag B a b e f n := by
  apply stripHomExt
  intro p q hpq hp
  simp only [← Category.assoc, stripInDiag, if_pos hp]
  by_cases hm : p ∈ Finset.Ico c d
  · simp [hm]
  · have hp' := Finset.mem_Ico.mp hp
    have he : p ∉ Finset.Ico e f := by
      intro he
      exact hm (Finset.mem_Ico.mpr (h p hp'.1 hp'.2 (Finset.mem_Ico.mp he).1
        (Finset.mem_Ico.mp he).2))
    simp [stripIn, hm, he]

private lemma diag_comp_assoc' {a b c d e f : ℤ} (n : ℤ)
    (h : ∀ p : ℤ, a ≤ p → p < b → e ≤ p → p < f → c ≤ p ∧ p < d)
    {X : A} (k : stripObj B e f n ⟶ X) :
    stripDiag B a b c d n ≫ stripDiag B c d e f n ≫ k = stripDiag B a b e f n ≫ k := by
  rw [← Category.assoc, diag_comp B n h]

private lemma diag_square {a b c d : ℤ} (ac : c ≤ a) (bd : d ≤ b) (i j : ℤ) :
    stripDiag B a b c d i ≫ stripD B c d i j =
      stripD B a b i j ≫ stripDiag B a b c d j :=
  (stripMap B ac bd).comm i j

private lemma diag_square_assoc' {a b c d : ℤ} (ac : c ≤ a) (bd : d ≤ b) (i j : ℤ)
    {X : A} (k : stripObj B c d j ⟶ X) :
    stripDiag B a b c d i ≫ stripD B c d i j ≫ k =
      stripD B a b i j ≫ stripDiag B a b c d j ≫ k := by
  rw [← Category.assoc, ← Category.assoc, diag_square B ac bd]

private lemma stripD_sq (a b i j k : ℤ) :
    stripD B a b i j ≫ stripD B a b j k = 0 :=
  (strip B a b).d_comp_d i j k

private lemma diag_split (a b c i : ℤ) (ab : a ≤ b) (bc : b ≤ c) :
    stripDiag B a c a b i ≫ stripDiag B a b a c i +
      stripDiag B a c b c i ≫ stripDiag B b c a c i = 𝟙 _ := by
  apply stripHomExt
  intro p q hpq hp
  simp only [comp_add, ← Category.assoc, stripInDiag, if_pos hp, comp_id]
  by_cases hs : p < b
  · have hl : p ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hp).1, hs⟩
    have hr : p ∉ Finset.Ico b c := fun h => not_le_of_gt hs (Finset.mem_Ico.mp h).1
    simp [hl, hr, stripIn, hp]
  · have hr : p ∈ Finset.Ico b c := Finset.mem_Ico.mpr ⟨le_of_not_gt hs, (Finset.mem_Ico.mp hp).2⟩
    have hl : p ∉ Finset.Ico a b := fun h => hs (Finset.mem_Ico.mp h).2
    simp [hl, hr, stripIn, hp]

private lemma takes_right {a b c i : ℤ} (ab : a ≤ b) (bc : b ≤ c)
    {X : A} (z : X ⟶ stripObj B a c i) (hz : z ≫ stripDiag B a c a b i = 0) :
    z ≫ stripDiag B a c b c i ≫ stripDiag B b c a c i = z := by
  simpa [comp_add, reassoc_of% hz] using congrArg (z ≫ ·) (diag_split B a b c i ab bc)

private lemma diag_epi {a b c : ℤ} (h : b ≤ c) (i : ℤ) :
    Epi (stripDiag B a c a b i) := by
  have he : stripDiag B a b a c i ≫ stripDiag B a c a b i = 𝟙 _ := by
    rw [diag_comp B i (by omega), diag_id]
  exact epi_of_epi_fac he

private lemma diag_mono {a b c : ℤ} (h : a ≤ b) (i : ℤ) :
    Mono (stripDiag B b c a c i) := by
  have hm : stripDiag B b c a c i ≫ stripDiag B a c b c i = 𝟙 _ := by
    rw [diag_comp B i (by omega), diag_id]
  exact mono_of_mono_fac hm

private structure ColumnStrand where
  col : ℤ → ℤ
  offset : ℤ
  grow : ∀ n, col n + 1 ≤ col (n + 1)

private def ColumnStrand.degree (w : ColumnStrand) (n : ℤ) : ℤ := n + w.offset

private noncomputable abbrev graphSlot (w : ColumnStrand) (n : ℤ) :=
  stripObj B (w.col n) (w.col n + 2) (w.degree n)

private noncomputable abbrev graphAmbient (w : ColumnStrand) : CochainComplex A ℤ :=
  CochainComplex.of (fun n => graphSlot B w n ⊞ graphSlot B w (n + 1))
    (fun _ => biprod.snd ≫ biprod.inl) (fun _ => by simp)

@[simp]
private lemma graphAmbient_d (w : ColumnStrand) (n : ℤ) :
    (graphAmbient B w).d n (n + 1) = biprod.snd ≫ biprod.inl :=
  CochainComplex.of_d (fun n => graphSlot B w n ⊞ graphSlot B w (n + 1))
    (fun _ => biprod.snd ≫ biprod.inl) n

private noncomputable abbrev windowD (w : ColumnStrand) (a b n : ℤ) :=
  stripD B a b (w.degree n) (w.degree (n + 1))

private noncomputable abbrev windowCut (w : ColumnStrand) (a b c d n : ℤ) :=
  stripDiag B a b c d (w.degree n)

private noncomputable abbrev rawConstraint (w : ColumnStrand) (s n : ℤ) :=
  windowCut B w (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) n ≫
    windowD B w (w.col n + s) (w.col (n + 1) + s) n

private noncomputable abbrev rawCycles (w : ColumnStrand) (s n : ℤ) :=
  kernel (rawConstraint B w s n)

private noncomputable abbrev graphMap (w : ColumnStrand) (s n : ℤ) :
    rawCycles B w s n ⟶ (graphAmbient B w).X n :=
  kernel.ι (rawConstraint B w s n) ≫ biprod.lift
    (windowCut B w (w.col n + s) (w.col (n + 1) + 2) (w.col n) (w.col n + 2) n)
    (windowD B w (w.col n + s) (w.col (n + 1) + 2) n ≫
      windowCut B w (w.col n + s) (w.col (n + 1) + 2) (w.col (n + 1)) (w.col (n + 1) + 2) (n + 1))

private noncomputable def rawDiffAt (w : ColumnStrand) (s n : ℤ) :=
  kernel.ι (rawConstraint B w s n) ≫
    windowCut B w (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1 + 1) + 2) n ≫
    windowD B w (w.col n + s) (w.col (n + 1 + 1) + 2) n

private lemma rawDiffAt_proj (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    rawDiffAt B w s n ≫ windowCut B w (w.col n + s) (w.col (n + 1 + 1) + 2)
      (w.col n + s) (w.col (n + 1) + s) (n + 1) = 0 := by
  have hg := w.grow (n + 1)
  simp only [rawDiffAt, Category.assoc, ← diag_square B le_rfl (show
    w.col (n + 1) + s ≤ w.col (n + 1 + 1) + 2 by omega)]
  rw [diag_comp_assoc' B _ (by omega)]
  exact kernel.condition (rawConstraint B w s n)

private noncomputable def rawDiffRight (w : ColumnStrand) (s n : ℤ) :=
  rawDiffAt B w s n ≫ windowCut B w (w.col n + s) (w.col (n + 1 + 1) + 2)
    (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2) (n + 1)

private lemma rawDiffRight_include (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    rawDiffRight B w s n ≫ windowCut B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2)
      (w.col n + s) (w.col (n + 1 + 1) + 2) (n + 1) = rawDiffAt B w s n := by
  have h₁ := w.grow n
  have h₂ := w.grow (n + 1)
  rw [rawDiffRight, Category.assoc]
  exact takes_right B (by omega) (by omega) _ (rawDiffAt_proj B w s hs n)

private lemma rawDiffRight_include_assoc' (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ)
    {X : A} (k : stripObj B (w.col n + s) (w.col (n + 1 + 1) + 2) (w.degree (n + 1)) ⟶ X) :
    rawDiffRight B w s n ≫ windowCut B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2)
      (w.col n + s) (w.col (n + 1 + 1) + 2) (n + 1) ≫ k = rawDiffAt B w s n ≫ k := by
  rw [← Category.assoc, rawDiffRight_include B w s hs]

private lemma rawDiffRight_cycle (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    rawDiffRight B w s n ≫ windowD B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2) (n + 1) = 0 := by
  have hg := w.grow n
  letI := diag_mono B (b := w.col (n + 1) + s) (a := w.col n + s)
    (c := w.col (n + 1 + 1) + 2) (by omega) (w.degree (n + 1 + 1))
  rw [← cancel_mono (windowCut B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2)
      (w.col n + s) (w.col (n + 1 + 1) + 2) (n + 1 + 1)), zero_comp, Category.assoc,
    ← diag_square B (show w.col n + s ≤ w.col (n + 1) + s by omega) le_rfl,
    rawDiffRight_include_assoc' B w s hs]
  simp only [rawDiffAt, Category.assoc, stripD_sq, comp_zero]

private lemma rawDiffRight_cycle_assoc' (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ)
    {X : A} (k : stripObj B (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2) (w.degree (n + 1 + 1)) ⟶ X) :
    rawDiffRight B w s n ≫ windowD B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2) (n + 1) ≫ k = 0 := by
  rw [← Category.assoc, rawDiffRight_cycle B w s hs, zero_comp]

private noncomputable def rawDiff (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    rawCycles B w s n ⟶ rawCycles B w s (n + 1) :=
  kernel.lift _ (rawDiffRight B w s n) (by
    simp only [rawConstraint, ← Category.assoc]
    rw [Category.assoc, diag_square B le_rfl (show w.col (n + 1 + 1) + s ≤ w.col (n + 1 + 1) + 2 by omega), rawDiffRight_cycle_assoc' B w s hs])

private lemma graph_square (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    rawDiff B w s hs n ≫ graphMap B w s (n + 1) =
      graphMap B w s n ≫ (graphAmbient B w).d n (n + 1) := by
  have h₁ := w.grow n
  have h₂ := w.grow (n + 1)
  rw [graphAmbient_d]
  apply biprod.hom_ext
  · simp only [graphMap, graphAmbient_d, Category.assoc, biprod.lift_fst,
      biprod.inl_fst, comp_id, biprod.lift_snd, rawDiff, kernel.lift_ι_assoc]
    change rawDiffRight B w s n ≫ windowCut B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2)
        (w.col (n + 1)) (w.col (n + 1) + 2) (n + 1) = _
    have hcut := diag_comp B (w.degree (n + 1))
      (a := w.col (n + 1) + s) (b := w.col (n + 1 + 1) + 2)
      (c := w.col n + s) (d := w.col (n + 1 + 1) + 2)
      (e := w.col (n + 1)) (f := w.col (n + 1) + 2) (by omega)
    unfold windowCut
    rw [← hcut, rawDiffRight_include_assoc' B w s hs]
    simp only [rawDiffAt, Category.assoc]
    have hcut' := diag_comp B (w.degree (n + 1))
      (a := w.col n + s) (b := w.col (n + 1 + 1) + 2)
      (c := w.col n + s) (d := w.col (n + 1) + 2)
      (e := w.col (n + 1)) (f := w.col (n + 1) + 2) (by omega)
    rw [← hcut', ← diag_square_assoc' B le_rfl (show
      w.col (n + 1) + 2 ≤ w.col (n + 1 + 1) + 2 by omega)]
    rw [diag_comp_assoc' B _ (by omega), diag_id, id_comp]
  · simp only [graphMap, graphAmbient_d, Category.assoc, biprod.lift_snd,
      biprod.inl_snd, comp_zero, rawDiff, kernel.lift_ι_assoc,
      rawDiffRight_cycle_assoc' B w s hs]

private noncomputable def graphSquare (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    Arrow.mk (graphMap B w s n) ⟶ Arrow.mk (graphMap B w s (n + 1)) :=
  Arrow.homMk (rawDiff B w s hs n) ((graphAmbient B w).d n (n + 1))
    (graph_square B w s hs n)

private noncomputable def graphDiff (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    Limits.image (graphMap B w s n) ⟶ Limits.image (graphMap B w s (n + 1)) :=
  Limits.image.map (graphSquare B w s hs n)

private lemma graphDiff_include (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    graphDiff B w s hs n ≫ Limits.image.ι (graphMap B w s (n + 1)) =
      Limits.image.ι (graphMap B w s n) ≫ (graphAmbient B w).d n (n + 1) :=
  Limits.image.map_ι (graphSquare B w s hs n)

private lemma graphDiff_include_assoc' (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ)
    {X : A} (k : (graphAmbient B w).X (n + 1) ⟶ X) :
    graphDiff B w s hs n ≫ Limits.image.ι (graphMap B w s (n + 1)) ≫ k =
      Limits.image.ι (graphMap B w s n) ≫ (graphAmbient B w).d n (n + 1) ≫ k := by
  rw [← Category.assoc, ← Category.assoc, graphDiff_include B w s hs]

private noncomputable abbrev graphComplex (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) :
    CochainComplex A ℤ :=
  CochainComplex.of (fun n => Limits.image (graphMap B w s n)) (graphDiff B w s hs) (by
    intro n
    rw [← cancel_mono (Limits.image.ι (graphMap B w s (n + 1 + 1))), zero_comp, Category.assoc,
      graphDiff_include, graphDiff_include_assoc', HomologicalComplex.d_comp_d, comp_zero])

@[simp]
private lemma graphComplex_d (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    (graphComplex B w s hs).d n (n + 1) = graphDiff B w s hs n :=
  CochainComplex.of_d (fun n => Limits.image (graphMap B w s n)) (graphDiff B w s hs) n

private noncomputable def graphIncl (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) :
    graphComplex B w s hs ⟶ graphAmbient B w :=
  CochainComplex.ofHom (fun _ => Limits.image.ι _) (by
    intro n
    rw [graphComplex_d]
    exact (graphDiff_include B w s hs n).symm)

private noncomputable def rawIncl (w : ColumnStrand) (s t : ℤ) (hst : s ≤ t)
    (ht : t ≤ 2) (n : ℤ) : rawCycles B w t n ⟶ rawCycles B w s n :=
  kernel.lift _ (kernel.ι (rawConstraint B w t n) ≫
    windowCut B w (w.col n + t) (w.col (n + 1) + 2)
      (w.col n + s) (w.col (n + 1) + 2) n) (by
    let a := w.col n + s
    let a' := w.col n + t
    let b := w.col (n + 1) + s
    let b' := w.col (n + 1) + t
    let c := w.col (n + 1) + 2
    have h₁ : a ≤ a' := by dsimp [a, a']; omega
    have h₂ : b ≤ b' := by dsimp [b, b']; omega
    have h₃ : b' ≤ c := by dsimp [b', c]; omega
    change (kernel.ι (rawConstraint B w t n) ≫ windowCut B w a' c a c n) ≫
      windowCut B w a c a b n ≫ windowD B w a b n = 0
    simp only [Category.assoc]
    rw [diag_comp_assoc' B _ (by omega)]
    have hcut := diag_comp B (w.degree n)
      (a := a') (b := c) (c := a') (d := b') (e := a) (f := b) (by omega)
    rw [← hcut, Category.assoc, diag_square B h₁ h₂]
    change kernel.ι (rawConstraint B w t n) ≫
      (windowCut B w a' c a' b' n ≫ windowD B w a' b' n ≫
        windowCut B w a' b' a b (n + 1)) = 0
    have hf := congrArg (fun k => k ≫ windowCut B w a' b' a b (n + 1))
      (kernel.condition (rawConstraint B w t n))
    change (kernel.ι (rawConstraint B w t n) ≫ (windowCut B w a' c a' b' n ≫
      windowD B w a' b' n)) ≫ _ = _ at hf
    simpa only [Category.assoc, zero_comp] using hf)

private lemma rawIncl_graph (w : ColumnStrand) (s t : ℤ) (hst : s ≤ t)
    (ht : t ≤ 2) (n : ℤ) :
    rawIncl B w s t hst ht n ≫ graphMap B w s n = graphMap B w t n := by
  have ha : w.col n + s ≤ w.col n + t := by omega
  apply biprod.hom_ext
  · simp only [graphMap, Category.assoc, biprod.lift_fst, rawIncl, kernel.lift_ι_assoc]
    rw [diag_comp B _ (by omega)]
  · simp only [graphMap, Category.assoc, biprod.lift_snd, rawIncl, kernel.lift_ι_assoc]
    rw [diag_square_assoc' B ha le_rfl, diag_comp B _ (by omega)]

private noncomputable def graphInclusionSquare (w : ColumnStrand) (s t : ℤ)
    (hst : s ≤ t) (ht : t ≤ 2) (n : ℤ) :
    Arrow.mk (graphMap B w t n) ⟶ Arrow.mk (graphMap B w s n) :=
  Arrow.homMk (rawIncl B w s t hst ht n) (𝟙 _)
    (by simpa using rawIncl_graph B w s t hst ht n)

private noncomputable def graphInclBetween (w : ColumnStrand) (s t : ℤ)
    (hst : s ≤ t) (ht : t ≤ 2) :
    graphComplex B w t ht ⟶ graphComplex B w s (hst.trans ht) := by
  let φ := graphInclusionSquare B w s t hst ht
  refine CochainComplex.ofHom (fun n => Limits.image.map (φ n)) (fun n => ?_)
  have h (k : ℤ) : Limits.image.map (φ k) ≫ Limits.image.ι (graphMap B w s k) =
      Limits.image.ι (graphMap B w t k) := by simpa [φ, graphInclusionSquare] using Limits.image.map_ι (φ k)
  rw [graphComplex_d, graphComplex_d]
  change Limits.image.map (φ n) ≫ graphDiff B w s (hst.trans ht) n =
    graphDiff B w t ht n ≫ Limits.image.map (φ (n + 1))
  rw [← cancel_mono (Limits.image.ι (graphMap B w s (n + 1))),
    Category.assoc, Category.assoc, graphDiff_include, reassoc_of% (h n),
    h (n + 1), graphDiff_include]

private lemma graphInclBetween_f (w : ColumnStrand) (s t : ℤ)
    (hst : s ≤ t) (ht : t ≤ 2) (n : ℤ) :
    (graphInclBetween B w s t hst ht).f n ≫ Limits.image.ι (graphMap B w s n) =
      Limits.image.ι (graphMap B w t n) := by
  change Limits.image.map (graphInclusionSquare B w s t hst ht n) ≫ _ = _
  simpa [graphInclusionSquare] using Limits.image.map_ι (graphInclusionSquare B w s t hst ht n)

private instance graphInclBetween_mono (w : ColumnStrand) (s t : ℤ)
    (hst : s ≤ t) (ht : t ≤ 2) : Mono (graphInclBetween B w s t hst ht) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  exact mono_of_mono_fac (graphInclBetween_f B w s t hst ht n)

private noncomputable abbrev cocycleClass
    {K : CochainComplex A ℤ} {i : ℤ} {X : A}
    (z : X ⟶ K.X i) (hz : z ≫ K.d i (i + 1) = 0) : X ⟶ K.homology i :=
  K.liftCycles z (i + 1) (ComplexShape.next_eq' _ rfl) hz ≫ K.homologyπ i

private lemma cocycleClass_comp {K : CochainComplex A ℤ} {i : ℤ} {X Y : A}
    (f : X ⟶ Y) (z : Y ⟶ K.X i) (hz : z ≫ K.d i (i + 1) = 0) :
    f ≫ cocycleClass z hz = cocycleClass (f ≫ z) (by simp [hz]) := by
  unfold cocycleClass
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles i)]
  simp

private lemma cocycleClass_add {K : CochainComplex A ℤ} {i : ℤ} {X : A}
    (z z' : X ⟶ K.X i) (hz : z ≫ K.d i (i + 1) = 0) (hz' : z' ≫ K.d i (i + 1) = 0) :
    cocycleClass (z + z') (by simp [add_comp, hz, hz']) = cocycleClass z hz + cocycleClass z' hz' := by
  unfold cocycleClass
  rw [← add_comp (g := K.homologyπ i)]
  congr 1
  rw [← cancel_mono (K.iCycles i)]
  simp [add_comp]

private lemma cocycleClass_map {K L : CochainComplex A ℤ} {i : ℤ} {X : A}
    (f : K ⟶ L) (z : X ⟶ K.X i) (hz : z ≫ K.d i (i + 1) = 0) :
    cocycleClass z hz ≫ homologyMap f i = cocycleClass (z ≫ f.f i)
      (by rw [Category.assoc, f.comm, reassoc_of% hz, zero_comp]) := by
  simp only [cocycleClass, Category.assoc, homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]

private noncomputable abbrev filtrationArrow {a b : ℤ} (hab : a ≤ b) :
    (OrderDual.toDual b : FiltrationIndex) ⟶ OrderDual.toDual a :=
  homOfLE hab

private structure PageWindow where
  inf : ℤ
  start : ℤ
  next : ℤ
  sup : ℤ
  inf_le : inf ≤ start
  start_le : start ≤ next
  next_le : next ≤ sup

private noncomputable abbrev PageWindow.left (w : PageWindow) := filtrationArrow w.inf_le
private noncomputable abbrev PageWindow.mid (w : PageWindow) := filtrationArrow w.start_le
private noncomputable abbrev PageWindow.right (w : PageWindow) := filtrationArrow w.next_le

private noncomputable abbrev windowPage (w : PageWindow) (i : ℤ) :=
  (columnSpectralObject B).E w.right w.mid w.left (i - 1) i (i + 1)

private noncomputable abbrev pagePresentation (w : PageWindow) (i : ℤ) :=
  (columnSpectralObject B).cokernelSequenceE w.right w.mid w.left
    (filtrationArrow (w.start_le.trans w.next_le)) (Subsingleton.elim _ _)
    (i - 1) i (i + 1)

private noncomputable abbrev pageProjection (w : PageWindow) (i : ℤ) :
    (strip B w.start w.sup).homology i ⟶ windowPage B w i :=
  (pagePresentation B w i).g

private instance pageProjection_epi (w : PageWindow) (i : ℤ) :
    Epi (pageProjection B w i) := by
  let f := (columnSpectralObject B).toCycles w.right w.mid
    (filtrationArrow (w.start_le.trans w.next_le)) (Subsingleton.elim _ _) i
  let g := (columnSpectralObject B).πE w.right w.mid w.left (i - 1) i (i + 1)
  haveI : Epi f := inferInstanceAs (Epi ((columnSpectralObject B).toCycles w.right w.mid
    (filtrationArrow (w.start_le.trans w.next_le)) (Subsingleton.elim _ _) i))
  haveI : Epi g := inferInstanceAs (Epi ((columnSpectralObject B).πE w.right w.mid w.left (i - 1) i (i + 1)))
  exact epi_comp f g

private lemma pagePresentation_exact (w : PageWindow) (i : ℤ) :
    (pagePresentation B w i).Exact :=
  (columnSpectralObject B).cokernelSequenceE_exact ..

private lemma pagePresentation_f (w : PageWindow) (i : ℤ) :
    (pagePresentation B w i).f = Limits.biprod.desc
      (homologyMap (stripMap B w.start_le (b := w.sup) le_rfl) i)
      ((stripSequenceExact B w.inf_le (w.start_le.trans w.next_le)).δ (i - 1) i (by change (i - 1) + 1 = i; omega)) := rfl

private def pageWindow (r : ℤ) (hr : 1 ≤ r) (p : ℤ) : PageWindow where
  inf := p - r + 1
  start := p
  next := p + 1
  sup := p + r
  inf_le := by omega
  start_le := by omega
  next_le := by omega

private noncomputable def pageWindowIso (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) (i : ℤ)
    (hi : i = x.1 + x.2) :
    ((columnSpectralSequence B).page r hr).X x ≅ windowPage B (pageWindow r hr x.1) i :=
  (columnSpectralObject B).spectralSequencePageXIso columnPageData r hr x _ _ _ _
    rfl rfl rfl rfl (i - 1) i (i + 1) hi



private noncomputable abbrev smallStrip (w : ColumnStrand) (s n : ℤ) :=
  strip B (w.col n + s) (w.col (n + 1) + s)

private noncomputable def rawToCycles (w : ColumnStrand) (s n : ℤ) :
    rawCycles B w s n ⟶ (smallStrip B w s n).cycles (w.degree n) :=
  (smallStrip B w s n).liftCycles
    (kernel.ι (rawConstraint B w s n) ≫ windowCut B w
      (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) n)
    (w.degree (n + 1)) (ComplexShape.next_eq' _ (by change w.degree n + 1 = w.degree (n + 1); simp [ColumnStrand.degree, add_right_comm]))
    (by
      change (kernel.ι (rawConstraint B w s n) ≫ windowCut B w
        (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) n) ≫
          windowD B w (w.col n + s) (w.col (n + 1) + s) n = 0
      rw [Category.assoc]
      exact kernel.condition _)

private lemma rawToCycles_i (w : ColumnStrand) (s n : ℤ) :
    rawToCycles B w s n ≫ (smallStrip B w s n).iCycles (w.degree n) =
      kernel.ι (rawConstraint B w s n) ≫ windowCut B w
        (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) n := by
  unfold rawToCycles
  apply liftCycles_i

private lemma rawToCycles_epi (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    Epi (rawToCycles B w s n) := by
  let a := w.col n + s
  let b := w.col (n + 1) + s
  let c := w.col (n + 1) + 2
  let K := smallStrip B w s n
  let t := w.degree n
  have hcut : stripDiag B a b a c t ≫ stripDiag B a c a b t = 𝟙 _ := by
    rw [diag_comp B t (by dsimp [b,c]; omega), diag_id]
  let k : K.cycles t ⟶ rawCycles B w s n :=
    kernel.lift _ (K.iCycles t ≫ stripDiag B a b a c t) (by
      change (K.iCycles t ≫ stripDiag B a b a c t) ≫
        stripDiag B a c a b t ≫ K.d t (w.degree (n + 1)) = 0
      erw [Category.assoc, ← Category.assoc (stripDiag B a b a c t), hcut, Category.id_comp]
      exact iCycles_d _ _ _)
  have hk : k ≫ rawToCycles B w s n = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles t), Category.id_comp, Category.assoc, rawToCycles_i]
    change k ≫ kernel.ι _ ≫ stripDiag B a c a b t = K.iCycles t
    dsimp only [k]
    erw [kernel.lift_ι_assoc, Category.assoc, hcut, Category.comp_id]
  exact epi_of_epi_fac hk

private noncomputable abbrev rawCohomology (w : ColumnStrand) (s n : ℤ) :
    rawCycles B w s n ⟶ (smallStrip B w s n).homology (w.degree n) :=
  rawToCycles B w s n ≫ (smallStrip B w s n).homologyπ (w.degree n)

private lemma rawCohomology_epi (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ) :
    Epi (rawCohomology B w s n) := by
  haveI := rawToCycles_epi B w s hs n
  exact epi_comp _ _

private def strandPageWindow (w : ColumnStrand) (s n : ℤ) : PageWindow where
  inf := w.col (n - 1) + s + 1
  start := w.col n + s
  next := w.col n + s + 1
  sup := w.col (n + 1) + s
  inf_le := by have h := w.grow (n - 1); rw [sub_add_cancel] at h; omega
  start_le := by omega
  next_le := by have h := w.grow n; omega

private noncomputable abbrev rawToPage (w : ColumnStrand) (s n : ℤ) :
    rawCycles B w s n ⟶ windowPage B (strandPageWindow w s n) (w.degree n) :=
  rawCohomology B w s n ≫ pageProjection B (strandPageWindow w s n) (w.degree n)

private lemma rawToPage_kills_graph_kernel (w : ColumnStrand) (s : ℤ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℤ) :
    kernel.ι (factorThruImage (graphMap B w s n)) ≫ rawToPage B w s n = 0 := by
  let P := strandPageWindow w s n
  let i := w.degree n
  let j := w.degree (n + 1)
  let a := P.start
  let b := P.sup
  let c := w.col (n + 1) + 2
  let θ : kernel (factorThruImage (graphMap B w s n)) ⟶ rawCycles B w s n :=
    kernel.ι (factorThruImage (graphMap B w s n))
  have hkill : θ ≫ graphMap B w s n = 0 := by
    calc
      θ ≫ graphMap B w s n = θ ≫ factorThruImage (graphMap B w s n) ≫
          Limits.image.ι (graphMap B w s n) := congrArg (θ ≫ ·) (Limits.image.fac _).symm
      _ = 0 := by rw [← Category.assoc, show θ ≫ factorThruImage (graphMap B w s n) = 0 from
        kernel.condition _, zero_comp]
  let z : kernel (factorThruImage (graphMap B w s n)) ⟶ stripObj B a b i := θ ≫ kernel.ι (rawConstraint B w s n) ≫ stripDiag B a c a b i
  have hz : z ≫ (strip B a b).d i j = 0 := by
    change (θ ≫ kernel.ι _ ≫ stripDiag B a c a b i) ≫ stripD B a b i j = 0
    erw [Category.assoc, Category.assoc]
    change θ ≫ (kernel.ι (rawConstraint B w s n) ≫ rawConstraint B w s n) = 0
    rw [kernel.condition, comp_zero]
  have hi : z ≫ stripDiag B a b a (a + 1) i = 0 := by
    have h := congrArg (fun k => k ≫ biprod.fst) hkill
    simp only [graphMap, Category.assoc, biprod.lift_fst, zero_comp] at h
    have ha : w.col n ≤ a := by dsimp [a,P,strandPageWindow]; omega
    have hb : a + 1 ≤ w.col n + 2 := by dsimp [a,P,strandPageWindow]; omega
    have hb' : a + 1 ≤ b := P.next_le
    have hc := congrArg (fun f => f ≫ stripDiag B (w.col n) (w.col n + 2) a (a + 1) i) h
    simp only [Category.assoc, zero_comp] at hc
    rw [diag_comp B _ (by omega)] at hc
    change (θ ≫ kernel.ι _ ≫ stripDiag B a c a b i) ≫ stripDiag B a b a (a + 1) i = 0
    erw [Category.assoc, Category.assoc,
      diag_comp B i (a := a) (b := c) (c := a) (d := b) (e := a) (f := a + 1) (by omega)]
    exact hc
  let z' : kernel (factorThruImage (graphMap B w s n)) ⟶ stripObj B (a + 1) b i := z ≫ stripDiag B a b (a + 1) b i
  have he : z' ≫ stripDiag B (a + 1) b a b i = z := by
    simpa only [z', Category.assoc] using
      takes_right B (show a ≤ a + 1 by omega) (show a + 1 ≤ b from P.next_le) z hi
  have hz' : z' ≫ (strip B (a + 1) b).d i j = 0 := by
    haveI := diag_mono B (a := a) (b := a + 1) (c := b) (by omega) j
    change z' ≫ stripD B (a + 1) b i j = 0
    rw [← cancel_mono (stripDiag B (a + 1) b a b j), zero_comp, Category.assoc]
    change z' ≫ stripD B (a + 1) b i j ≫ stripDiag B (a + 1) b a b j = 0
    rw [← diag_square B (show a ≤ a + 1 by omega) le_rfl, ← Category.assoc, he]
    exact hz
  have hnext : j = i + 1 := by dsimp [i, j, ColumnStrand.degree]; omega
  have hz₁ : z ≫ (strip B a b).d i (i + 1) = 0 := by rw [← hnext]; exact hz
  have hz'₁ : z' ≫ (strip B (a + 1) b).d i (i + 1) = 0 := by rw [← hnext]; exact hz'
  let f : strip B (a + 1) b ⟶ strip B a b := stripMap B (by omega) le_rfl
  have hf : z' ≫ f.f i = z := he
  have hclass : θ ≫ rawCohomology B w s n =
      cocycleClass z' hz'₁ ≫ homologyMap f i := by
    erw [cocycleClass_map f z' hz'₁]
    unfold cocycleClass
    simp only [rawCohomology, ← Category.assoc]
    congr 1
    erw [← cancel_mono ((strip B a b).iCycles i), Category.assoc]
    have hc : rawToCycles B w s n ≫ (strip B a b).iCycles i = _ := rawToCycles_i B w s n
    erw [hc, liftCycles_i, hf]
    rfl
  have hzero : homologyMap f i ≫ pageProjection B P i = 0 := by
    have h := (pagePresentation B P i).zero
    rw [pagePresentation_f] at h
    have hh := congrArg (biprod.inl ≫ ·) h
    erw [← Category.assoc, Limits.biprod.inl_desc, comp_zero] at hh
    exact hh
  change θ ≫ rawCohomology B w s n ≫ pageProjection B P i = 0
  erw [← Category.assoc, hclass, Category.assoc, hzero, comp_zero]

private noncomputable def graphToPage (w : ColumnStrand) (s : ℤ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℤ) :
    Limits.image (graphMap B w s n) ⟶ windowPage B (strandPageWindow w s n) (w.degree n) :=
  Abelian.epiDesc (factorThruImage (graphMap B w s n)) (rawToPage B w s n)
    (rawToPage_kills_graph_kernel B w s hs₀ hs₁ n)

private lemma graphToPage_fac (w : ColumnStrand) (s : ℤ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℤ) :
    factorThruImage (graphMap B w s n) ≫ graphToPage B w s hs₀ hs₁ n =
      rawToPage B w s n := by
  apply Abelian.comp_epiDesc

private lemma graphToPage_epi (w : ColumnStrand) (s : ℤ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℤ) :
    Epi (graphToPage B w s hs₀ hs₁ n) := by
  letI := rawCohomology_epi B w s (by omega) n
  letI := pageProjection_epi B (strandPageWindow w s n) (w.degree n)
  haveI : Epi (rawToPage B w s n) :=
    epi_comp' (rawCohomology_epi B w s (by omega) n)
      (pageProjection_epi B (strandPageWindow w s n) (w.degree n))
  exact epi_of_epi_fac (graphToPage_fac B w s hs₀ hs₁ n)

private noncomputable abbrev windowPageAt (w : PageWindow) (i₀ i i₂ : ℤ)
    (h₀ : i₀ + 1 = i) (h₂ : i + 1 = i₂) :=
  (columnSpectralObject B).E w.right w.mid w.left i₀ i i₂ h₀ h₂

private noncomputable abbrev pageProjectionAt (w : PageWindow) (i₀ i i₂ : ℤ)
    (h₀ : i₀ + 1 = i) (h₂ : i + 1 = i₂) :
    (strip B w.start w.sup).homology i ⟶ windowPageAt B w i₀ i i₂ h₀ h₂ :=
  (columnSpectralObject B).toCycles w.right w.mid
    (filtrationArrow (w.start_le.trans w.next_le)) (Subsingleton.elim _ _) i ≫
      (columnSpectralObject B).πE w.right w.mid w.left i₀ i i₂ h₀ h₂


open ComposableArrows in
set_option maxHeartbeats 1000000 in
private lemma pageProjection_upper {a b c d e : ℤ}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (i₀ i i₂ : ℤ) (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) :
    pageProjectionAt B ⟨a,b,c,e,ab,bc,cd.trans de⟩ i₀ i i₂ hi₀ hi₂ ≫
      (columnSpectralObject B).mapFourδ₁Toδ₀'
        (OrderDual.toDual e) (OrderDual.toDual d) (OrderDual.toDual c)
        (OrderDual.toDual b) (OrderDual.toDual a) de cd bc ab i₀ i i₂ hi₀ hi₂ =
    homologyMap (stripMap B (a := b) le_rfl de) i ≫
      pageProjectionAt B ⟨a,b,c,d,ab,bc,cd⟩ i₀ i i₂ hi₀ hi₂ := by
  let S := columnSpectralObject B
  let f := filtrationArrow (cd.trans de)
  let f' := filtrationArrow cd
  let g := filtrationArrow bc
  let h := filtrationArrow ab
  let fg := filtrationArrow (bc.trans (cd.trans de))
  let f'g := filtrationArrow (bc.trans cd)
  let α : mk₃ f g h ⟶ mk₃ f' g h :=
    fourδ₁Toδ₀ (filtrationArrow de) f' g h f (Subsingleton.elim _ _)
  let β : mk₂ f g ⟶ mk₂ f' g :=
    homMk₂ (α.app 0) (α.app 1) (α.app 2) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let γ : mk₁ fg ⟶ mk₁ f'g :=
    homMk₁ (α.app 0) (α.app 2) (Subsingleton.elim _ _)
  change (S.toCycles f g fg _ i ≫ S.πE f g h i₀ i i₂ hi₀ hi₂) ≫
      S.map f g h f' g h α i₀ i i₂ hi₀ hi₂ =
    (S.H i).map γ ≫ S.toCycles f' g f'g _ i ≫ S.πE f' g h i₀ i i₂ hi₀ hi₂
  rw [Category.assoc, S.πE_map f g h f' g h α β i₀ i i₂ rfl hi₀ hi₂,
    ← Category.assoc, S.toCycles_cyclesMap f g f' g fg _ f'g _ β γ i rfl rfl,
    Category.assoc]

open ComposableArrows in
set_option maxHeartbeats 1000000 in
private lemma pageProjection_lower {a b c d e : ℤ}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (de : d ≤ e)
    (i₀ i i₂ : ℤ) (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) :
    pageProjectionAt B ⟨b,c,d,e,bc,cd,de⟩ i₀ i i₂ hi₀ hi₂ ≫
      (columnSpectralObject B).mapFourδ₄Toδ₃'
        (OrderDual.toDual e) (OrderDual.toDual d) (OrderDual.toDual c)
        (OrderDual.toDual b) (OrderDual.toDual a) de cd bc ab i₀ i i₂ hi₀ hi₂ =
      pageProjectionAt B ⟨a,c,d,e,ab.trans bc,cd,de⟩ i₀ i i₂ hi₀ hi₂ := by
  let S := columnSpectralObject B
  let f := filtrationArrow de
  let g := filtrationArrow cd
  let h := filtrationArrow bc
  let h' := filtrationArrow (ab.trans bc)
  let fg := filtrationArrow (cd.trans de)
  let α : mk₃ f g h ⟶ mk₃ f g h' :=
    fourδ₄Toδ₃ f g h (filtrationArrow ab) h' (Subsingleton.elim _ _)
  let β : mk₂ f g ⟶ mk₂ f g :=
    homMk₂ (α.app 0) (α.app 1) (α.app 2) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let γ : mk₁ fg ⟶ mk₁ fg :=
    homMk₁ (α.app 0) (α.app 2) (Subsingleton.elim _ _)
  have hγ : γ = 𝟙 _ := by ext <;> rfl
  change (S.toCycles f g fg _ i ≫ S.πE f g h i₀ i i₂ hi₀ hi₂) ≫
      S.map f g h f g h' α i₀ i i₂ hi₀ hi₂ =
    S.toCycles f g fg _ i ≫ S.πE f g h' i₀ i i₂ hi₀ hi₂
  rw [Category.assoc, S.πE_map f g h f g h' α β i₀ i i₂ rfl hi₀ hi₂,
    ← Category.assoc, S.toCycles_cyclesMap f g f g fg _ fg _ β γ i rfl rfl,
    hγ, (S.H i).map_id, Category.id_comp]

private noncomputable def pageWindowIsoAt (r : ℤ) (hr : 1 ≤ r)
    (x : ℤ × ℤ) (w : PageWindow) (h₀ : w.sup = x.1 + r) (h₁ : w.next = x.1 + 1)
    (h₂ : w.start = x.1) (h₃ : w.inf = x.1 - r + 1)
    (i₀ i i₂ : ℤ) (hi : i = x.1 + x.2) (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) :
    ((columnSpectralSequence B).page r hr).X x ≅ windowPageAt B w i₀ i i₂ hi₀ hi₂ :=
  (columnSpectralObject B).spectralSequencePageXIso columnPageData r hr x _ _ _ _
    (congrArg OrderDual.toDual h₀) (congrArg OrderDual.toDual h₁)
    (congrArg OrderDual.toDual h₂) (congrArg OrderDual.toDual h₃)
    i₀ i i₂ hi hi₀ hi₂

private def differentialTarget (w : PageWindow) (u v : ℤ)
    (hw : w.sup ≤ u) (hu : u ≤ v) : PageWindow where
  inf := w.next
  start := w.sup
  next := u
  sup := v
  inf_le := w.next_le
  start_le := hw
  next_le := hu

set_option maxHeartbeats 1200000 in
private lemma pageProjectionAt_d (r : ℤ) (hr : 1 ≤ r) (x y : ℤ × ℤ)
    (hxy : (pageShape r).Rel x y) (w : PageWindow)
    (h₀ : w.sup = x.1 + r) (h₁ : w.next = x.1 + 1)
    (h₂ : w.start = x.1) (h₃ : w.inf = x.1 - r + 1)
    (u v : ℤ) (hw : w.sup ≤ u) (hu : u ≤ v)
    (k₀ : v = y.1 + r) (k₁ : u = y.1 + 1)
    (k₂ : w.sup = y.1) (k₃ : w.next = y.1 - r + 1)
    (i₀ i j j₂ : ℤ) (hi : i = x.1 + x.2) (hj : j = y.1 + y.2)
    (hi₀ : i₀ + 1 = i) (hij : i + 1 = j) (hj₂ : j + 1 = j₂) :
    pageProjectionAt B w i₀ i j hi₀ hij ≫ (pageWindowIsoAt B r hr x w h₀ h₁ h₂ h₃ i₀ i j hi hi₀ hij).inv ≫
      ((columnSpectralSequence B).page r hr).d x y =
    (stripSequenceExact B (w.start_le.trans w.next_le) (hw.trans hu)).δ i j hij ≫
      pageProjectionAt B (differentialTarget w u v hw hu) i j j₂ hij hj₂ ≫
      (pageWindowIsoAt B r hr y (differentialTarget w u v hw hu) k₀ k₁ k₂ k₃ i j j₂ hj hij hj₂).inv := by
  let f₁ := filtrationArrow hu
  let f₂ := filtrationArrow hw
  let hX := pageWindowIsoAt B r hr x w h₀ h₁ h₂ h₃ i₀ i j hi hi₀ hij
  let hY := pageWindowIsoAt B r hr y (differentialTarget w u v hw hu) k₀ k₁ k₂ k₃ i j j₂ hj hij hj₂
  let d := (columnSpectralObject B).d f₁ f₂ w.right w.mid w.left i₀ i j j₂ hi₀ hij hj₂
  have hd : ((columnSpectralSequence B).page r hr).d x y = hX.hom ≫ d ≫ hY.inv :=
    (columnSpectralObject B).spectralSequence_page_d_eq columnPageData r hr
      x y hxy f₁ f₂ w.right w.mid w.left
      (congrArg OrderDual.toDual k₀) (congrArg OrderDual.toDual k₁)
      (congrArg OrderDual.toDual h₀) (congrArg OrderDual.toDual h₁)
      (congrArg OrderDual.toDual h₂) (congrArg OrderDual.toDual h₃)
      i₀ i j j₂ hi hi₀ hij hj₂
  let δ := (stripSequenceExact B (w.start_le.trans w.next_le) (hw.trans hu)).δ i j hij
  let p := pageProjectionAt B w i₀ i j hi₀ hij
  let q := pageProjectionAt B (differentialTarget w u v hw hu) i j j₂ hij hj₂
  change p ≫ hX.inv ≫ ((columnSpectralSequence B).page r hr).d x y = δ ≫ q ≫ hY.inv
  rw [hd, Iso.inv_hom_id_assoc]
  have h' := (columnSpectralObject B).toCycles_πE_d f₁ f₂ w.right w.mid w.left
    (filtrationArrow (hw.trans hu)) (Subsingleton.elim _ _)
    (filtrationArrow (w.start_le.trans w.next_le)) (Subsingleton.elim _ _)
    i₀ i j j₂ hi₀ hij hj₂
  have h : p ≫ d = δ ≫ q := (Category.assoc _ _ _).trans h'
  exact (Category.assoc p d hY.inv).symm.trans
    ((congrArg (fun k => k ≫ hY.inv) h).trans (Category.assoc δ q hY.inv))

private noncomputable abbrev classAt {K : CochainComplex A ℤ} {i j : ℤ} {X : A}
    (h : i + 1 = j) (z : X ⟶ K.X i) (hz : z ≫ K.d i j = 0) :
    X ⟶ K.homology i :=
  K.liftCycles z j (ComplexShape.next_eq' _ h) hz ≫ K.homologyπ i

private lemma classAt_congr {K : CochainComplex A ℤ} {i j : ℤ} {X : A}
    (h : i + 1 = j) {z z' : X ⟶ K.X i} (e : z = z')
    (hz : z ≫ K.d i j = 0) (hz' : z' ≫ K.d i j = 0) :
    classAt h z hz = classAt h z' hz' := by subst z'; rfl

private lemma classAt_of_cycles {K : CochainComplex A ℤ} {i j : ℤ} {X : A}
    (h : i + 1 = j) (z : X ⟶ K.cycles i) :
    classAt h (z ≫ K.iCycles i) (by simp) = z ≫ K.homologyπ i := by
  unfold classAt
  congr 1
  rw [← cancel_mono (K.iCycles i), liftCycles_i]

private lemma classAt_comp {K : CochainComplex A ℤ} {i j : ℤ} {X Y : A}
    (h : i + 1 = j) (f : X ⟶ Y) (z : Y ⟶ K.X i) (hz : z ≫ K.d i j = 0) :
    f ≫ classAt h z hz = classAt h (f ≫ z) (by simp [hz]) := by
  subst j
  exact cocycleClass_comp f z hz

private lemma classAt_map {K L : CochainComplex A ℤ} {i j : ℤ} {X : A}
    (h : i + 1 = j) (f : K ⟶ L) (z : X ⟶ K.X i) (hz : z ≫ K.d i j = 0) :
    classAt h z hz ≫ homologyMap f i = classAt h (z ≫ f.f i)
      (by rw [Category.assoc, f.comm, reassoc_of% hz, zero_comp]) := by
  subst j
  exact cocycleClass_map f z hz

private lemma classAt_add {K : CochainComplex A ℤ} {i j : ℤ} {X : A}
    (h : i + 1 = j) (z z' : X ⟶ K.X i) (hz : z ≫ K.d i j = 0)
    (hz' : z' ≫ K.d i j = 0) :
    classAt h (z + z') (by simp [add_comp, hz, hz']) = classAt h z hz + classAt h z' hz' := by
  subst j
  exact cocycleClass_add z z' hz hz'

private lemma rawCohomology_class (w : ColumnStrand) (s n : ℤ)
    (h : w.degree n + 1 = w.degree (n + 1)) :
    rawCohomology B w s n = classAt h
      (kernel.ι (rawConstraint B w s n) ≫ windowCut B w
        (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) n)
      (by
        change (kernel.ι (rawConstraint B w s n) ≫ windowCut B w
          (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) n) ≫
          windowD B w (w.col n + s) (w.col (n + 1) + s) n = 0
        rw [Category.assoc]
        exact kernel.condition _) := rfl

private lemma rawCohomology_diff_class (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ)
    (h : w.degree (n + 1) + 1 = w.degree (n + 1 + 1)) :
    rawDiff B w s hs n ≫ rawCohomology B w s (n + 1) = classAt h
      (rawDiffRight B w s n ≫ windowCut B w
        (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2)
        (w.col (n + 1) + s) (w.col (n + 1 + 1) + s) (n + 1))
      (by
        change (rawDiffRight B w s n ≫ windowCut B w
          (w.col (n + 1) + s) (w.col (n + 1 + 1) + 2)
          (w.col (n + 1) + s) (w.col (n + 1 + 1) + s) (n + 1)) ≫
          windowD B w (w.col (n + 1) + s) (w.col (n + 1 + 1) + s) (n + 1) = 0
        rw [Category.assoc, diag_square B le_rfl (show
          w.col (n + 1 + 1) + s ≤ w.col (n + 1 + 1) + 2 by omega),
          rawDiffRight_cycle_assoc' B w s hs]) := by
  rw [rawCohomology_class B w s (n + 1) h]
  unfold classAt
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono ((smallStrip B w s (n + 1)).iCycles _), Category.assoc,
    liftCycles_i, liftCycles_i]
  exact kernel.lift_ι_assoc _ _ _ _

private lemma strip_δ_class {a b c i j k : ℤ} (ab : a ≤ b) (bc : b ≤ c)
    (ij : i + 1 = j) (jk : j + 1 = k) {X : A}
    (z : X ⟶ stripObj B a c i)
    (hz : (z ≫ stripDiag B a c a b i) ≫ stripD B a b i j = 0) :
    classAt ij (z ≫ stripDiag B a c a b i) hz ≫
        (stripSequenceExact B ab bc).δ i j ij =
      classAt jk (z ≫ stripD B a c i j ≫ stripDiag B a c b c j) (by
        have hleft : (z ≫ stripD B a c i j) ≫ stripDiag B a c a b j = 0 := by
          rw [Category.assoc, ← diag_square B le_rfl bc, ← Category.assoc]
          exact hz
        have hright := takes_right B ab bc (z ≫ stripD B a c i j) hleft
        letI := diag_mono B (a := a) (b := b) (c := c) ab k
        change (z ≫ stripD B a c i j ≫ stripDiag B a c b c j) ≫ stripD B b c j k = 0
        rw [← cancel_mono (stripDiag B b c a c k), zero_comp, Category.assoc,
          ← diag_square B ab le_rfl, ← Category.assoc]
        have hr' : (z ≫ stripD B a c i j ≫ stripDiag B a c b c j) ≫
            stripDiag B b c a c j = z ≫ stripD B a c i j := by
          simpa only [Category.assoc] using hright
        rw [hr', Category.assoc, stripD_sq, comp_zero]) := by
  have hleft : (z ≫ stripD B a c i j) ≫ stripDiag B a c a b j = 0 := by
    rw [Category.assoc, ← diag_square B le_rfl bc, ← Category.assoc]
    exact hz
  have hright : (z ≫ stripD B a c i j ≫ stripDiag B a c b c j) ≫
      stripDiag B b c a c j = z ≫ stripD B a c i j := by
    simpa only [Category.assoc] using takes_right B ab bc (z ≫ stripD B a c i j) hleft
  unfold classAt
  erw [Category.assoc]
  exact (stripSequenceExact B ab bc).δ_eq i j ij _ hz z rfl _ hright k (ComplexShape.next_eq' _ jk)

private lemma rawCohomology_δ (w : ColumnStrand) (s : ℤ) (hs : s ≤ 2) (n : ℤ)
    (ij : w.degree n + 1 = w.degree (n + 1))
    (jk : w.degree (n + 1) + 1 = w.degree (n + 1 + 1)) :
    rawCohomology B w s n ≫
      (stripSequenceExact B
        (show w.col n + s ≤ w.col (n + 1) + s from by have := w.grow n; omega)
        (show w.col (n + 1) + s ≤ w.col (n + 1 + 1) + s from by have := w.grow (n + 1); omega)).δ
        (w.degree n) (w.degree (n + 1)) ij =
    rawDiff B w s hs n ≫ rawCohomology B w s (n + 1) := by
  let a := w.col n + s
  let b := w.col (n + 1) + s
  let c := w.col (n + 1 + 1) + s
  let m := w.col (n + 1) + 2
  let l := w.col (n + 1 + 1) + 2
  let i := w.degree n
  let j := w.degree (n + 1)
  have ab : a ≤ b := by have := w.grow n; dsimp [a,b]; omega
  have bc : b ≤ c := by have := w.grow (n + 1); dsimp [b,c]; omega
  have cl : c ≤ l := by dsimp [c,l]; omega
  let z : rawCycles B w s n ⟶ stripObj B a c i := kernel.ι (rawConstraint B w s n) ≫ stripDiag B a m a c i
  have hz : z ≫ stripDiag B a c a b i = kernel.ι (rawConstraint B w s n) ≫ stripDiag B a m a b i := by
    dsimp only [z]
    rw [Category.assoc, diag_comp B _ (by omega)]
  have hcycle : (z ≫ stripDiag B a c a b i) ≫ stripD B a b i j = 0 := by
    rw [hz, Category.assoc]
    exact kernel.condition _
  have hd : z ≫ stripD B a c i j ≫ stripDiag B a c b c j =
      rawDiffRight B w s n ≫ stripDiag B b l b c j := by
    dsimp only [z, rawDiffRight, rawDiffAt]
    change (kernel.ι (rawConstraint B w s n) ≫ stripDiag B a m a c i) ≫
      stripD B a c i j ≫ stripDiag B a c b c j =
      ((kernel.ι (rawConstraint B w s n) ≫ stripDiag B a m a l i ≫ stripD B a l i j) ≫
        stripDiag B a l b l j) ≫ stripDiag B b l b c j
    simp only [Category.assoc]
    rw [diag_comp B j (by omega : ∀ p : ℤ, a ≤ p → p < l → b ≤ p → p < c → b ≤ p ∧ p < l)]
    have hcut : stripDiag B a l a c j ≫ stripDiag B a c b c j = stripDiag B a l b c j :=
      diag_comp B _ (by omega)
    have ml : m ≤ l := by have := w.grow (n + 1); dsimp [m,l]; omega
    rw [← hcut, ← diag_square_assoc' B le_rfl cl,
      diag_comp_assoc' B i (a := a) (b := m) (c := a) (d := l) (e := a) (f := c) (by omega)]
  rw [rawCohomology_diff_class B w s hs n jk]
  have hδ := strip_δ_class B ab bc ij jk z hcycle
  have hright : (rawDiffRight B w s n ≫ stripDiag B b l b c j) ≫
      stripD B b c j (w.degree (n + 1 + 1)) = 0 := by
    rw [Category.assoc, diag_square B le_rfl cl]
    exact rawDiffRight_cycle_assoc' B w s hs n _
  have hleft : (z ≫ stripD B a c i j ≫ stripDiag B a c b c j) ≫
      stripD B b c j (w.degree (n + 1 + 1)) = 0 := by rw [hd]; exact hright
  have hr := classAt_congr (K := strip B b c) jk hd hleft hright
  have hzc : (kernel.ι (rawConstraint B w s n) ≫ stripDiag B a m a b i) ≫
      stripD B a b i j = 0 := by rw [← hz]; exact hcycle
  have hl := classAt_congr (K := strip B a b) ij hz hcycle hzc
  rw [rawCohomology_class B w s n ij]
  exact (congrArg (fun q => q ≫ (stripSequenceExact B ab bc).δ i j ij) hl.symm).trans (hδ.trans hr)

private noncomputable abbrev pageWindowIsoAtDegree (r : ℤ) (hr : 1 ≤ r)
    (x : ℤ × ℤ) (w : PageWindow) (h₀ : w.sup = x.1 + r) (h₁ : w.next = x.1 + 1)
    (h₂ : w.start = x.1) (h₃ : w.inf = x.1 - r + 1) (i : ℤ) (hi : i = x.1 + x.2) :
    ((columnSpectralSequence B).page r hr).X x ≅ windowPage B w i :=
  pageWindowIsoAt B r hr x w h₀ h₁ h₂ h₃ (i - 1) i (i + 1) hi (by omega) rfl

private lemma pageProjectionAtDegree_eq (r : ℤ) (hr : 1 ≤ r)
    (x : ℤ × ℤ) (w : PageWindow) (h₀ : w.sup = x.1 + r) (h₁ : w.next = x.1 + 1)
    (h₂ : w.start = x.1) (h₃ : w.inf = x.1 - r + 1)
    (i₀ i i₂ : ℤ) (hi : i = x.1 + x.2) (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) :
    pageProjectionAt B w i₀ i i₂ hi₀ hi₂ ≫
        (pageWindowIsoAt B r hr x w h₀ h₁ h₂ h₃ i₀ i i₂ hi hi₀ hi₂).inv =
      pageProjection B w i ≫ (pageWindowIsoAtDegree B r hr x w h₀ h₁ h₂ h₃ i hi).inv := by
  obtain rfl : i₀ = i - 1 := by omega
  subst i₂
  rfl

private def linearStrand (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) : ColumnStrand where
  col n := x.1 + n * r
  offset := x.1 + x.2
  grow n := by rw [add_mul, one_mul]; omega

private lemma ColumnStrand.degree_succ (w : ColumnStrand) (n : ℤ) :
    w.degree n + 1 = w.degree (n + 1) := by simp [ColumnStrand.degree]; omega

private noncomputable def strandPageIso (w : ColumnStrand) (s r : ℤ) (hr : 1 ≤ r)
    (x : ℤ × ℤ) (hc : ∀ n, w.col n + s = (strandPoint r x n).1)
    (ht : ∀ n, w.degree n = (strandPoint r x n).1 + (strandPoint r x n).2) (n : ℤ) :
    (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).X n ≅
      windowPage B (strandPageWindow w s n) (w.degree n) :=
  pageWindowIsoAtDegree B r hr (strandPoint r x n) (strandPageWindow w s n)
    (by change w.col (n + 1) + s = _; rw [hc]; simp [strandPoint, add_mul]; ring)
    (by change w.col n + s + 1 = _; rw [hc])
    (hc n)
    (by change w.col (n - 1) + s + 1 = _; rw [hc]; simp [strandPoint, sub_mul]; ring)
    _ (ht n)

private lemma differentialTarget_strand (w : ColumnStrand) (s n : ℤ) :
    differentialTarget (strandPageWindow w s n) (w.col (n + 1) + s + 1)
      (w.col (n + 1 + 1) + s) (by simp [strandPageWindow])
      (by have := w.grow (n + 1); omega) = strandPageWindow w s (n + 1) := by
  simp [differentialTarget, strandPageWindow]

private lemma pageProjection_window_congr (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ)
    (P Q : PageWindow) (e : P = Q)
    (h₀ : P.sup = x.1 + r) (h₁ : P.next = x.1 + 1) (h₂ : P.start = x.1)
    (h₃ : P.inf = x.1 - r + 1)
    (k₀ : Q.sup = x.1 + r) (k₁ : Q.next = x.1 + 1) (k₂ : Q.start = x.1)
    (k₃ : Q.inf = x.1 - r + 1)
    (i : ℤ) (hi : i = x.1 + x.2) :
    HEq (pageProjection B P i ≫ (pageWindowIsoAtDegree B r hr x P h₀ h₁ h₂ h₃ i hi).inv)
      (pageProjection B Q i ≫ (pageWindowIsoAtDegree B r hr x Q k₀ k₁ k₂ k₃ i hi).inv) := by
  subst Q
  rfl

set_option maxHeartbeats 1200000 in
private lemma strandPageProjection_d (w : ColumnStrand) (s r : ℤ) (hr : 1 ≤ r)
    (x : ℤ × ℤ) (hc : ∀ n, w.col n + s = (strandPoint r x n).1)
    (ht : ∀ n, w.degree n = (strandPoint r x n).1 + (strandPoint r x n).2) (n : ℤ) :
    pageProjection B (strandPageWindow w s n) (w.degree n) ≫
      (strandPageIso B w s r hr x hc ht n).inv ≫
      (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).d n (n + 1) =
    (stripSequenceExact B
      (show w.col n + s ≤ w.col (n + 1) + s from by have := w.grow n; omega)
      (show w.col (n + 1) + s ≤ w.col (n + 1 + 1) + s from by have := w.grow (n + 1); omega)).δ
      (w.degree n) (w.degree (n + 1)) (w.degree_succ n) ≫
    pageProjection B (strandPageWindow w s (n + 1)) (w.degree (n + 1)) ≫
      (strandPageIso B w s r hr x hc ht (n + 1)).inv := by
  let P := strandPageWindow w s n
  let u := w.col (n + 1) + s + 1
  let v := w.col (n + 1 + 1) + s
  have hu : P.sup ≤ u := by dsimp [P,u,strandPageWindow]; omega
  have hv : u ≤ v := by have := w.grow (n + 1); dsimp [u,v]; omega
  let P' := differentialTarget P u v hu hv
  have hp : P' = strandPageWindow w s (n + 1) := differentialTarget_strand w s n
  let X := strandPoint r x n
  let Y := strandPoint r x (n + 1)
  have h₀ : P.sup = X.1 + r := by
    change w.col (n + 1) + s = _
    rw [hc]
    simp [X,strandPoint,add_mul]; ring
  have h₁ : P.next = X.1 + 1 := by change w.col n + s + 1 = _; rw [hc]
  have h₂ : P.start = X.1 := hc n
  have h₃ : P.inf = X.1 - r + 1 := by
    change w.col (n - 1) + s + 1 = _
    rw [hc]
    simp [X,strandPoint,sub_mul]; ring
  have k₀ : v = Y.1 + r := by
    change w.col (n + 1 + 1) + s = _
    rw [hc]
    simp [Y,strandPoint,add_mul]; ring
  have k₁ : u = Y.1 + 1 := by change w.col (n + 1) + s + 1 = _; rw [hc]
  have k₂ : P.sup = Y.1 := hc (n + 1)
  have k₃ : P.next = Y.1 - r + 1 := by rw [h₁]; omega
  let i := w.degree n
  let j := w.degree (n + 1)
  have h := pageProjectionAt_d B r hr X Y (strandStep r x n) P h₀ h₁ h₂ h₃
    u v hu hv k₀ k₁ k₂ k₃ (i - 1) i j (j + 1) (ht n) (ht (n + 1))
    (by omega) (w.degree_succ n) rfl
  have hl := pageProjectionAtDegree_eq B r hr X P h₀ h₁ h₂ h₃
    (i - 1) i j (ht n) (by omega) (w.degree_succ n)
  have ht' := pageProjectionAtDegree_eq B r hr Y P' k₀ k₁ k₂ k₃
    i j (j + 1) (ht (n + 1)) (w.degree_succ n) rfl
  erw [← Category.assoc, hl, Category.assoc, ht'] at h
  let Q := strandPageWindow w s (n + 1)
  have q₀ : Q.sup = Y.1 + r := k₀
  have q₁ : Q.next = Y.1 + 1 := k₁
  have q₂ : Q.start = Y.1 := k₂
  have q₃ : Q.inf = Y.1 - r + 1 := by
    change w.col (n + 1 - 1) + s + 1 = _
    rw [add_sub_cancel_right]
    exact k₃
  let f : (strip B Q.start Q.sup).homology j ⟶ ((columnSpectralSequence B).page r hr).X Y :=
    pageProjection B P' j ≫ (pageWindowIsoAtDegree B r hr Y P' k₀ k₁ k₂ k₃ j (ht (n + 1))).inv
  let g : (strip B Q.start Q.sup).homology j ⟶ ((columnSpectralSequence B).page r hr).X Y :=
    pageProjection B Q j ≫ (strandPageIso B w s r hr x hc ht (n + 1)).inv
  have he : f = g := eq_of_heq (pageProjection_window_congr B r hr Y P' Q hp
    k₀ k₁ k₂ k₃ q₀ q₁ q₂ q₃ j (ht (n + 1)))
  change _ = _ ≫ g
  rw [← he]
  exact h

set_option maxHeartbeats 1200000 in
private noncomputable def graphPageMap (w : ColumnStrand) (s : ℤ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ)
    (hc : ∀ n, w.col n + s = (strandPoint r x n).1)
    (ht : ∀ n, w.degree n = (strandPoint r x n).1 + (strandPoint r x n).2) :
    graphComplex B w s (by omega) ⟶
      (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)) := by
  let I := strandPageIso B w s r hr x hc ht
  refine CochainComplex.ofHom (fun n => graphToPage B w s hs₀ hs₁ n ≫ (I n).inv) (fun n => ?_)
  let P := strandPageWindow w s n
  let P' := strandPageWindow w s (n + 1)
  let δ := (stripSequenceExact B (P.start_le.trans P.next_le)
    (P'.start_le.trans P'.next_le)).δ (w.degree n) (w.degree (n + 1)) (w.degree_succ n)
  haveI : Epi (factorThruImage (graphMap B w s n)) := inferInstance
  have hf := Limits.image.factor_map (graphSquare B w s (by omega) n)
  have hfd : factorThruImage (graphMap B w s n) ≫ graphDiff B w s (by omega) n =
      rawDiff B w s (by omega) n ≫ factorThruImage (graphMap B w s (n + 1)) := hf
  rw [graphComplex_d]
  change (graphToPage B w s hs₀ hs₁ n ≫ (I n).inv) ≫ _ =
    graphDiff B w s (by omega) n ≫ graphToPage B w s hs₀ hs₁ (n + 1) ≫ (I (n + 1)).inv
  apply (cancel_epi (factorThruImage (graphMap B w s n))).1
  simp only [Category.assoc, reassoc_of% (graphToPage_fac B w s hs₀ hs₁ n),
    reassoc_of% hfd, reassoc_of% (graphToPage_fac B w s hs₀ hs₁ (n + 1)), rawToPage]
  let a := rawCohomology B w s n
  let b := rawCohomology B w s (n + 1)
  let p : (smallStrip B w s n).homology (w.degree n) ⟶ _ := pageProjection B P (w.degree n)
  let q : (smallStrip B w s (n + 1)).homology (w.degree (n + 1)) ⟶ _ :=
    pageProjection B P' (w.degree (n + 1))
  let d := rawDiff B w s (by omega) n
  let D := (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).d n (n + 1)
  let f := (I n).inv
  let g := (I (n + 1)).inv
  have h₁ : p ≫ f ≫ D = δ ≫ q ≫ g := strandPageProjection_d B w s r hr x hc ht n
  have h₂ : a ≫ δ = d ≫ b :=
    rawCohomology_δ B w s (by omega) n (w.degree_succ n) (w.degree_succ (n + 1))
  change (a ≫ p) ≫ f ≫ D = d ≫ (b ≫ q) ≫ g
  calc
    _ = a ≫ p ≫ f ≫ D := Category.assoc a p (f ≫ D)
    _ = a ≫ δ ≫ q ≫ g := congrArg (a ≫ ·) h₁
    _ = (a ≫ δ) ≫ q ≫ g := (Category.assoc a δ (q ≫ g)).symm
    _ = (d ≫ b) ≫ q ≫ g := congrArg (fun k => k ≫ q ≫ g) h₂
    _ = d ≫ (b ≫ q) ≫ g := (Category.assoc d b (q ≫ g)).trans
      (congrArg (d ≫ ·) (Category.assoc b q g).symm)

private lemma graphPageMap_epi (w : ColumnStrand) (s : ℤ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ)
    (hc : ∀ n, w.col n + s = (strandPoint r x n).1)
    (ht : ∀ n, w.degree n = (strandPoint r x n).1 + (strandPoint r x n).2) :
    Epi (graphPageMap B w s hs₀ hs₁ r hr x hc ht) := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  change Epi (graphToPage B w s hs₀ hs₁ n ≫ (strandPageIso B w s r hr x hc ht n).inv)
  letI := graphToPage_epi B w s hs₀ hs₁ n
  infer_instance

private lemma diag_disjoint {a b c d : ℤ} (i : ℤ)
    (h : ∀ p : ℤ, a ≤ p → p < b → c ≤ p → p < d → False) :
    stripDiag B a b c d i = 0 := by
  apply stripHomExt
  intro p q hpq hp
  have hp' := Finset.mem_Ico.mp hp
  have hz : p ∉ Finset.Ico c d := fun hm =>
    h p hp'.1 hp'.2 (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
  rw [stripInDiag, if_pos hp, comp_zero, stripIn, dif_neg hz]

private lemma comp_diag_eq_zero {a b c d e f : ℤ} (i : ℤ)
    (h : ∀ p : ℤ, a ≤ p → p < b → e ≤ p → p < f → False) :
    stripDiag B a b c d i ≫ stripDiag B c d e f i = 0 := by
  rw [diag_comp B i (fun p ha hb he hf => (h p ha hb he hf).elim), diag_disjoint B i h]

set_option maxHeartbeats 1200000 in
private lemma stripRepresentatives (P : PageWindow) (i : ℤ) {U : A}
    (z : U ⟶ stripObj B P.start P.sup i)
    (hz : z ≫ stripD B P.start P.sup i (i + 1) = 0)
    (hpage : cocycleClass (K := strip B P.start P.sup) z hz ≫ pageProjection B P i = 0) :
    ∃ (V : A) (e : V ⟶ U) (_ : Epi e) (l : V ⟶ stripObj B P.next P.sup i)
      (b : V ⟶ stripObj B P.inf P.sup (i - 1)),
      b ≫ stripDiag B P.inf P.sup P.inf P.start (i - 1) ≫
        stripD B P.inf P.start (i - 1) i = 0 ∧
      e ≫ z = l ≫ stripDiag B P.next P.sup P.start P.sup i +
        b ≫ stripD B P.inf P.sup (i - 1) i ≫ stripDiag B P.inf P.sup P.start P.sup i := by
  let K := strip B P.start P.sup
  let zK : U ⟶ K.X i := z
  have hzK : zK ≫ K.d i (i + 1) = 0 := hz
  let L := strip B P.next P.sup
  let M := strip B P.inf P.start
  let j := i - 1
  have hij : j + 1 = i := by dsimp [j]; omega
  let f : L ⟶ K := stripMap B P.start_le le_rfl
  let δ : M.homology j ⟶ K.homology i :=
    (stripSequenceExact B P.inf_le (P.start_le.trans P.next_le)).δ j i hij
  obtain ⟨U₁, e₁, he₁, yOrig, hyOrig⟩ :=
    (pagePresentation_exact B P i).exact_up_to_refinements (cocycleClass zK hzK) hpage
  let y : U₁ ⟶ L.homology i ⊞ M.homology j := yOrig
  have hy' : e₁ ≫ cocycleClass zK hzK =
      y ≫ biprod.fst ≫ homologyMap f i + y ≫ biprod.snd ≫ δ := by
    have hh : e₁ ≫ cocycleClass zK hzK = y ≫ biprod.desc (homologyMap f i) δ := by
      refine hyOrig.trans ?_
      erw [pagePresentation_f B P i]
      rfl
    rw [hh]
    simp only [biprod.desc_eq, comp_add, Category.assoc]
  let p := biprod.map (L.homologyπ i) (M.homologyπ j)
  obtain ⟨U₂, e₂, he₂, c, hc⟩ := surjective_up_to_refinements_of_epi p y
  let l₀ := c ≫ biprod.fst
  let b₀ := c ≫ biprod.snd
  have hl₀ : l₀ ≫ L.homologyπ i = e₂ ≫ y ≫ biprod.fst := by
    calc
      _ = c ≫ p ≫ biprod.fst := by simp [p, l₀, Category.assoc]
      _ = _ := by rw [← Category.assoc, ← hc, Category.assoc]
  have hb₀ : b₀ ≫ M.homologyπ j = e₂ ≫ y ≫ biprod.snd := by
    calc
      _ = c ≫ p ≫ biprod.snd := by simp [p, b₀, Category.assoc]
      _ = _ := by rw [← Category.assoc, ← hc, Category.assoc]
  let l : U₂ ⟶ L.X i := l₀ ≫ L.iCycles i
  let bC : U₂ ⟶ stripObj B P.inf P.start j := b₀ ≫ M.iCycles j
  let b : U₂ ⟶ stripObj B P.inf P.sup j := bC ≫ stripDiag B P.inf P.start P.inf P.sup j
  have hl : l ≫ L.d i (i + 1) = 0 := by simp [l, Category.assoc]
  have hcut : b ≫ stripDiag B P.inf P.sup P.inf P.start j = bC := by
    dsimp only [b]
    rw [Category.assoc, diag_comp B j (by have := P.start_le.trans P.next_le; omega), diag_id, comp_id]
  have hbc₀ : (b₀ ≫ M.iCycles j) ≫ M.d j i = 0 := by simp [Category.assoc]
  have hb : (b ≫ stripDiag B P.inf P.sup P.inf P.start j) ≫
      stripD B P.inf P.start j i = 0 := by
    rw [hcut]
    exact hbc₀
  let bD : U₂ ⟶ K.X i :=
    b ≫ stripD B P.inf P.sup j i ≫ stripDiag B P.inf P.sup P.start P.sup i
  have hbd : bD ≫ K.d i (i + 1) = 0 := by
    have hleft : (b ≫ stripD B P.inf P.sup j i) ≫ stripDiag B P.inf P.sup P.inf P.start i = 0 := by
      rw [Category.assoc, ← diag_square B le_rfl (P.start_le.trans P.next_le), ← Category.assoc]
      exact hb
    have hr := takes_right B P.inf_le (P.start_le.trans P.next_le) _ hleft
    letI := diag_mono B (c := P.sup) P.inf_le (i + 1)
    let bD' : U₂ ⟶ stripObj B P.start P.sup i := bD
    change bD' ≫ stripD B P.start P.sup i (i + 1) = 0
    rw [← cancel_mono (stripDiag B P.start P.sup P.inf P.sup (i + 1)), zero_comp,
      Category.assoc, ← diag_square B P.inf_le le_rfl, ← Category.assoc]
    have hr' : bD' ≫ stripDiag B P.start P.sup P.inf P.sup i = b ≫ stripD B P.inf P.sup j i := by
      change (b ≫ stripD B P.inf P.sup j i ≫ stripDiag B P.inf P.sup P.start P.sup i) ≫
        stripDiag B P.start P.sup P.inf P.sup i = _
      simpa only [Category.assoc] using hr
    rw [hr', Category.assoc, stripD_sq, comp_zero]
  have hclassB : b₀ ≫ M.homologyπ j ≫ δ = cocycleClass (K := K) bD hbd := by
    have hh := strip_δ_class B P.inf_le (P.start_le.trans P.next_le) hij (rfl : i + 1 = i + 1) b hb
    have hbc := classAt_congr (K := M) hij hcut hb hbc₀
    erw [hbc, classAt_of_cycles hij b₀] at hh
    exact (Category.assoc _ _ _).symm.trans hh
  let a : U₂ ⟶ K.X i := l ≫ f.f i
  have ha : a ≫ K.d i (i + 1) = 0 := by
    dsimp only [a]
    rw [Category.assoc, f.comm, reassoc_of% hl, zero_comp]
  have hclassA : l₀ ≫ L.homologyπ i ≫ homologyMap f i = cocycleClass a ha := by
    have h₁ := classAt_of_cycles (rfl : i + 1 = i + 1) l₀
    have h₂ := cocycleClass_map f l hl
    change cocycleClass l hl = l₀ ≫ L.homologyπ i at h₁
    erw [h₁] at h₂
    exact (Category.assoc _ _ _).symm.trans h₂
  let e₁₂ := e₂ ≫ e₁
  have hz' : (e₁₂ ≫ zK) ≫ K.d i (i + 1) = 0 := by simp [Category.assoc,hzK]
  have hab : (a + bD) ≫ K.d i (i + 1) = 0 := by rw [add_comp, ha, hbd, add_zero]
  have heq : cocycleClass (e₁₂ ≫ zK) hz' = cocycleClass (a + bD) hab := by
    rw [cocycleClass_add _ _ ha hbd, ← cocycleClass_comp e₁₂ zK hzK]
    dsimp only [e₁₂]
    rw [Category.assoc, hy', comp_add]
    congr 1
    · calc
        _ = ((e₂ ≫ y) ≫ (biprod.fst : L.homology i ⊞ M.homology j ⟶ L.homology i)) ≫ homologyMap f i :=
          (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
        _ = (l₀ ≫ L.homologyπ i) ≫ homologyMap f i :=
          congrArg (· ≫ homologyMap f i) ((Category.assoc _ _ _).trans hl₀.symm)
        _ = _ := (Category.assoc _ _ _).trans hclassA
    · calc
        _ = ((e₂ ≫ y) ≫ (biprod.snd : L.homology i ⊞ M.homology j ⟶ M.homology j)) ≫ δ :=
          (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
        _ = (b₀ ≫ M.homologyπ j) ≫ δ :=
          congrArg (· ≫ δ) ((Category.assoc _ _ _).trans hb₀.symm)
        _ = _ := (Category.assoc _ _ _).trans hclassB
  obtain ⟨V, e, he, v, hv⟩ :=
    (K.liftCycles_comp_homologyπ_eq_iff_up_to_refinements j i (i + 1)
      (ComplexShape.prev_eq' _ hij) (ComplexShape.next_eq' _ rfl) _ _ hz' hab).mp heq
  let v' : V ⟶ stripObj B P.start P.sup (i - 1) := v
  let b' : V ⟶ stripObj B P.inf P.sup (i - 1) :=
    e ≫ b + v' ≫ stripDiag B P.start P.sup P.inf P.sup (i - 1)
  refine ⟨V, e ≫ e₁₂, inferInstance, e ≫ l, b', ?_, ?_⟩
  · have hv' : stripDiag B P.start P.sup P.inf P.sup (i - 1) ≫
        stripDiag B P.inf P.sup P.inf P.start (i - 1) = 0 :=
      comp_diag_eq_zero B (i - 1) (by omega)
    dsimp only [b']
    simp only [add_comp, Category.assoc, reassoc_of% hv', zero_comp, comp_zero, add_zero]
    have hu := congrArg (e ≫ ·) hb
    simpa only [Category.assoc, comp_zero] using hu
  · rw [Category.assoc]
    change e ≫ e₁₂ ≫ z = (e ≫ l) ≫ stripDiag B P.next P.sup P.start P.sup i +
      (e ≫ b + v' ≫ stripDiag B P.start P.sup P.inf P.sup j) ≫
        stripD B P.inf P.sup j i ≫ stripDiag B P.inf P.sup P.start P.sup i
    change e ≫ e₁₂ ≫ z = e ≫ (l ≫ stripDiag B P.next P.sup P.start P.sup i +
      b ≫ stripD B P.inf P.sup j i ≫ stripDiag B P.inf P.sup P.start P.sup i) +
      v' ≫ stripD B P.start P.sup j i at hv
    rw [hv]
    simp only [add_comp, comp_add, Category.assoc, diag_square_assoc' B P.inf_le le_rfl]
    have ha := P.inf_le
    rw [diag_comp B _ (by omega), diag_id, comp_id, add_assoc]
    exact congrArg (· + _) (Category.assoc e l (stripDiag B P.next P.sup P.start P.sup i)).symm

private noncomputable abbrev looseExtension (w : ColumnStrand) (n : ℤ) :=
  windowCut B w (w.col n + 1) (w.col (n + 1) + 2)
    (w.col n + 0) (w.col (n + 1) + 2) n

private noncomputable abbrev looseConstraint (w : ColumnStrand) (n : ℤ) :=
  looseExtension B w n ≫ rawConstraint B w 0 n

private noncomputable abbrev looseCycles (w : ColumnStrand) (n : ℤ) :=
  kernel (looseConstraint B w n)

private noncomputable def looseToRaw (w : ColumnStrand) (n : ℤ) :
    looseCycles B w n ⟶ rawCycles B w 0 n :=
  kernel.lift _ (kernel.ι (looseConstraint B w n) ≫ looseExtension B w n)
    (by rw [Category.assoc]; exact kernel.condition (looseConstraint B w n))

private lemma looseToRaw_ι (w : ColumnStrand) (n : ℤ) :
    looseToRaw B w n ≫ kernel.ι (rawConstraint B w 0 n) =
      kernel.ι (looseConstraint B w n) ≫ looseExtension B w n := kernel.lift_ι _ _ _

private noncomputable abbrev looseToGraph (w : ColumnStrand) (n : ℤ) :
    looseCycles B w n ⟶ (graphComplex B w 0 (by omega)).X n :=
  looseToRaw B w n ≫ factorThruImage (graphMap B w 0 n)

set_option maxHeartbeats 900000 in
private lemma raw_factors_loose (w : ColumnStrand) (n : ℤ) {U : A}
    (z : U ⟶ rawCycles B w 0 n)
    (hz : z ≫ kernel.ι (rawConstraint B w 0 n) ≫
      windowCut B w (w.col n + 0) (w.col (n + 1) + 2) (w.col n + 0) (w.col n + 1) n = 0) :
    ∃ c : U ⟶ looseCycles B w n, z = c ≫ looseToRaw B w n := by
  let a := w.col n + 0
  let b := w.col n + 1
  let m := w.col (n + 1) + 2
  let i := w.degree n
  have ab : a ≤ b := by dsimp [a,b]; omega
  have bm : b ≤ m := by have := w.grow n; dsimp [b,m]; omega
  let z' : U ⟶ stripObj B a m i := z ≫ kernel.ι (rawConstraint B w 0 n)
  have he : (z' ≫ stripDiag B a m b m i) ≫ looseExtension B w n = z' := by
    have h : z' ≫ stripDiag B a m a b i = 0 := by dsimp only [z']; erw [Category.assoc]; exact hz
    simpa only [Category.assoc] using takes_right B ab bm z' h
  let c : U ⟶ looseCycles B w n := kernel.lift _ (z' ≫ stripDiag B a m b m i) (by
    change (z' ≫ stripDiag B a m b m i) ≫ looseExtension B w n ≫ rawConstraint B w 0 n = 0
    erw [← Category.assoc, he]
    exact (Category.assoc _ _ _).trans (by rw [kernel.condition, comp_zero]))
  refine ⟨c, ?_⟩
  rw [← cancel_mono (kernel.ι (rawConstraint B w 0 n)), Category.assoc, looseToRaw_ι]
  change z' = c ≫ kernel.ι _ ≫ looseExtension B w n
  erw [← Category.assoc, kernel.lift_ι, he]

set_option maxHeartbeats 1000000 in
private lemma loose_kills_page (w : ColumnStrand) (n : ℤ) :
    looseToRaw B w n ≫ rawToPage B w 0 n = 0 := by
  let P := strandPageWindow w 0 n
  let a := P.start
  let b := P.sup
  let c := w.col (n + 1) + 2
  let i := w.degree n
  let j := w.degree (n + 1)
  let K := strip B a b
  let L := strip B P.next b
  have hn : P.next = w.col n + 1 := by dsimp [P,strandPageWindow]; omega
  have ha : a ≤ P.next := P.start_le
  let f : L ⟶ K := stripMap B ha le_rfl
  let η := kernel.ι (looseConstraint B w n)
  let y : looseCycles B w n ⟶ L.X i :=
    η ≫ stripDiag B (w.col n + 1) c P.next b i
  have hy : y ≫ f.f i =
      (looseToRaw B w n ≫ kernel.ι (rawConstraint B w 0 n)) ≫ stripDiag B a c a b i := by
    have hi : f.f i = stripDiag B P.next b a b i := rfl
    erw [hi, looseToRaw_ι]
    change (η ≫ stripDiag B (w.col n + 1) c P.next b i) ≫ stripDiag B P.next b a b i =
      (η ≫ stripDiag B (w.col n + 1) c a c i) ≫ stripDiag B a c a b i
    simp only [Category.assoc]
    have hbc : b ≤ c := by dsimp [b,c,P,strandPageWindow]; omega
    rw [diag_comp B i (by omega), diag_comp B i (by omega)]
  have hz : (y ≫ f.f i) ≫ K.d i j = 0 := by
    erw [hy, Category.assoc, Category.assoc]
    change looseToRaw B w n ≫ kernel.ι (rawConstraint B w 0 n) ≫ rawConstraint B w 0 n = 0
    simp only [kernel.condition, comp_zero]
  have hl : y ≫ L.d i j = 0 := by
    haveI : Mono (f.f j) := diag_mono B ha j
    rw [← cancel_mono (f.f j), zero_comp, Category.assoc, ← f.comm, ← Category.assoc]
    exact hz
  have hq : homologyMap f i ≫ pageProjection B P i = 0 := by
    have h := (pagePresentation B P i).zero
    rw [pagePresentation_f] at h
    have hh := congrArg (biprod.inl ≫ ·) h
    erw [← Category.assoc, Limits.biprod.inl_desc, comp_zero] at hh
    exact hh
  have hc : looseToRaw B w n ≫ rawCohomology B w 0 n =
      classAt (w.degree_succ n) y hl ≫ homologyMap f i := by
    have h1 := rawCohomology_class B w 0 n (w.degree_succ n)
    have h2 := classAt_map (w.degree_succ n) f y hl
    unfold classAt at h1 h2
    erw [h1, h2, ← Category.assoc]
    congr 1
    erw [← cancel_mono (K.iCycles i), Category.assoc, liftCycles_i, liftCycles_i]
    erw [← Category.assoc]; exact hy.symm
  change looseToRaw B w n ≫ rawCohomology B w 0 n ≫ pageProjection B P i = 0
  erw [← Category.assoc, hc, Category.assoc, hq, comp_zero]

set_option maxHeartbeats 1000000 in
private lemma loose_improve_raw (w : ColumnStrand) (n : ℤ) {U : A}
    (z : U ⟶ looseCycles B w n)
    (hz : z ≫ looseToRaw B w n ≫ graphMap B w 0 n ≫ biprod.snd ≫
      windowCut B w (w.col (n + 1)) (w.col (n + 1) + 2) (w.col (n + 1) + 0)
        (w.col (n + 1) + 1) (n + 1) = 0) :
    ∃ v : U ⟶ rawCycles B w 1 n, z ≫ looseToRaw B w n =
      v ≫ rawIncl B w 0 1 (by omega) (by omega) n := by
  let a := w.col n + 0
  let a' := w.col n + 1
  let b := w.col (n + 1) + 0
  let b' := w.col (n + 1) + 1
  let c := w.col (n + 1) + 2
  let i := w.degree n
  let j := w.degree (n + 1)
  have ha : a ≤ a' := by dsimp [a,a']; omega
  have hb : b ≤ b' := by dsimp [b,b']; omega
  have hc : b' ≤ c := by dsimp [b',c]; omega
  let y := z ≫ kernel.ι (looseConstraint B w n)
  let d : U ⟶ stripObj B a c j :=
    y ≫ stripDiag B a' c a c i ≫ stripD B a c i j
  have hDb : d ≫ stripDiag B a c a b j = 0 := by
    dsimp only [d,y]
    simp only [Category.assoc]
    rw [← diag_square B le_rfl (hb.trans hc)]
    change z ≫ kernel.ι (looseConstraint B w n) ≫ looseConstraint B w n = 0
    simp only [kernel.condition, comp_zero]
  have hDbb' : d ≫ stripDiag B a c b b' j = 0 := by
    simp only [graphMap, Category.assoc, biprod.lift_snd_assoc, reassoc_of% (looseToRaw_ι B w n),
      looseExtension, windowD, windowCut] at hz
    rw [diag_comp B j (by omega)] at hz
    simpa only [d,y,Category.assoc] using hz
  have hDb' : d ≫ stripDiag B a c a b' j = 0 := by
    have h := diag_split B a b b' j (by have := w.grow n; dsimp [a,b]; omega) hb
    have he := congrArg (fun f => d ≫ stripDiag B a c a b' j ≫ f) h
    simp only [comp_add, Category.assoc, comp_id] at he
    rw [diag_comp_assoc' B j (by omega), diag_comp_assoc' B j (by omega),
      ← Category.assoc d, hDb, zero_comp, zero_add, ← Category.assoc d, hDbb', zero_comp] at he
    exact he.symm
  have hcycle : y ≫ rawConstraint B w 1 n = 0 := by
    change y ≫ (stripDiag B a' c a' b' i ≫ stripD B a' b' i j) = 0
    rw [diag_square B le_rfl hc]
    have he : stripDiag B a' c a c j ≫ stripDiag B a c a' b' j = stripDiag B a' c a' b' j :=
      diag_comp B j (by omega)
    rw [← he, ← diag_square_assoc' B ha le_rfl]
    have he' : stripDiag B a c a b' j ≫ stripDiag B a b' a' b' j = stripDiag B a c a' b' j :=
      diag_comp B j (by omega)
    rw [← he', ← Category.assoc, ← Category.assoc, ← Category.assoc]
    have he'' : d ≫ stripDiag B a c a b' j ≫ stripDiag B a b' a' b' j = 0 := by
      rw [← Category.assoc, hDb', zero_comp]
    simpa only [d, Category.assoc] using he'' 
  refine ⟨kernel.lift _ y hcycle, ?_⟩
  rw [← cancel_mono (kernel.ι (rawConstraint B w 0 n)), Category.assoc, Category.assoc,
    looseToRaw_ι]
  simp only [rawIncl, kernel.lift_ι, kernel.lift_ι_assoc]
  erw [← Category.assoc]

private lemma looseConstraint_eq (w : ColumnStrand) (n : ℤ) :
    looseConstraint B w n =
      windowCut B w (w.col n + 1) (w.col (n + 1) + 2) (w.col n + 1) (w.col (n + 1) + 0) n ≫
      windowD B w (w.col n + 1) (w.col (n + 1) + 0) n ≫
      windowCut B w (w.col n + 1) (w.col (n + 1) + 0) (w.col n + 0) (w.col (n + 1) + 0) (n + 1) := by
  have h : w.col n + 0 ≤ w.col n + 1 := by omega
  change stripDiag B (w.col n + 1) (w.col (n + 1) + 2) (w.col n + 0) (w.col (n + 1) + 2) _ ≫
    stripDiag B (w.col n + 0) (w.col (n + 1) + 2) (w.col n + 0) (w.col (n + 1) + 0) _ ≫ _ = _
  dsimp only [windowCut, windowD]
  rw [diag_comp_assoc' B _ (by omega)]
  have hcut : stripDiag B (w.col n + 1) (w.col (n + 1) + 2) (w.col n + 1) (w.col (n + 1) + 0) (w.degree n) ≫
      stripDiag B (w.col n + 1) (w.col (n + 1) + 0) (w.col n + 0) (w.col (n + 1) + 0) (w.degree n) =
      stripDiag B (w.col n + 1) (w.col (n + 1) + 2) (w.col n + 0) (w.col (n + 1) + 0) (w.degree n) :=
    diag_comp B _ (by omega)
  rw [← hcut, Category.assoc, diag_square B h le_rfl]

set_option maxHeartbeats 1300000 in
private lemma incoming_raw (w : ColumnStrand) (k : ℤ) {V : A} {v : ℤ}
    (hv : w.col (k + 1) + 0 ≤ v) (hvc : v ≤ w.col (k + 1 + 1) + 2)
    (x : V ⟶ stripObj B (w.col k + 1) v (w.degree k))
    (hx : x ≫ windowCut B w (w.col k + 1) v (w.col k + 1) (w.col (k + 1) + 0) k ≫
      windowD B w (w.col k + 1) (w.col (k + 1) + 0) k = 0) :
    ∃ (y : V ⟶ looseCycles B w k) (z : V ⟶ rawCycles B w 0 (k + 1)),
      z ≫ kernel.ι (rawConstraint B w 0 (k + 1)) =
        x ≫ windowCut B w (w.col k + 1) v (w.col k + 1) (w.col (k + 1 + 1) + 2) k ≫
        windowD B w (w.col k + 1) (w.col (k + 1 + 1) + 2) k ≫
        windowCut B w (w.col k + 1) (w.col (k + 1 + 1) + 2)
          (w.col (k + 1) + 0) (w.col (k + 1 + 1) + 2) (k + 1) ∧
      z ≫ graphMap B w 0 (k + 1) =
        y ≫ looseToRaw B w k ≫ graphMap B w 0 k ≫ (graphAmbient B w).d k (k + 1) := by
  let a := w.col k + 1
  let b := w.col (k + 1) + 0
  let m := w.col (k + 1) + 2
  let c := w.col (k + 1 + 1) + 2
  let i := w.degree k
  let j := w.degree (k + 1)
  let l := w.degree (k + 1 + 1)
  have ab : a ≤ b := by have := w.grow k; dsimp [a,b]; omega
  have bm : b ≤ m := by dsimp [b,m]; omega
  have mc : m ≤ c := by have := w.grow (k + 1); dsimp [m,c]; omega
  let Y : V ⟶ stripObj B a m i := x ≫ stripDiag B a v a m i
  let Z : V ⟶ stripObj B a c j := x ≫ stripDiag B a v a c i ≫ stripD B a c i j
  have hx' : x ≫ stripDiag B a v a b i ≫ stripD B a b i j = 0 := hx
  let Z' : V ⟶ stripObj B b c j := Z ≫ stripDiag B a c b c j
  have hY : Y ≫ looseConstraint B w k = 0 := by
    rw [looseConstraint_eq B w k]
    change (x ≫ stripDiag B a v a m i) ≫ stripDiag B a m a b i ≫
      stripD B a b i j ≫ stripDiag B a b (w.col k + 0) b j = 0
    simp only [Category.assoc, diag_comp_assoc' B _ (by omega :
      ∀ p : ℤ, a ≤ p → p < v → a ≤ p → p < b → a ≤ p ∧ p < m)]
    change x ≫ stripDiag B a v a b i ≫ stripD B a b i j ≫ _ = 0
    rw [reassoc_of% hx', zero_comp]
  have hleft : Z ≫ stripDiag B a c a b j = 0 := by
    dsimp only [Z]
    simp only [Category.assoc]
    rw [← diag_square B le_rfl (bm.trans mc) i j,
      diag_comp_assoc' B _ (by omega)]
    exact hx'
  have hright : Z' ≫ stripDiag B b c a c j = Z := by
    simpa only [Z', Category.assoc] using takes_right B ab (bm.trans mc) Z hleft
  have hZ' : Z' ≫ stripD B b c j l = 0 := by
    letI := diag_mono B (c := c) ab l
    rw [← cancel_mono (stripDiag B b c a c l), zero_comp, Category.assoc,
      ← diag_square B ab le_rfl, ← Category.assoc, hright]
    dsimp only [Z]
    simp only [Category.assoc, stripD_sq, comp_zero]
  have hZ : Z' ≫ rawConstraint B w 0 (k + 1) = 0 := by
    let t := w.col (k + 1 + 1) + 0
    have ht : t ≤ c := by dsimp [t,c]; omega
    change Z' ≫ stripDiag B b c b t j ≫ stripD B b t j l = 0
    rw [diag_square B le_rfl ht, ← Category.assoc, hZ', zero_comp]
  let y : V ⟶ looseCycles B w k := kernel.lift _ Y hY
  let z : V ⟶ rawCycles B w 0 (k + 1) := kernel.lift _ Z' hZ
  refine ⟨y, z, ?_, ?_⟩
  · change z ≫ kernel.ι (rawConstraint B w 0 (k + 1)) =
      x ≫ stripDiag B a v a c i ≫ stripD B a c i j ≫ stripDiag B a c b c j
    rw [show z ≫ kernel.ι (rawConstraint B w 0 (k + 1)) = Z' from kernel.lift_ι _ _ _]
    simp only [Z', Z, Category.assoc]
  rw [graphAmbient_d]
  apply biprod.hom_ext
  · simp only [graphMap, Category.assoc, biprod.lift_fst, biprod.inl_fst, comp_id,
      biprod.lift_snd_assoc, reassoc_of% (looseToRaw_ι B w k)]
    change z ≫ kernel.ι (rawConstraint B w 0 (k + 1)) ≫ stripDiag B b c (w.col (k + 1)) m j =
      y ≫ kernel.ι (looseConstraint B w k) ≫ stripDiag B a m (w.col k + 0) m i ≫
        stripD B (w.col k + 0) m i j ≫ stripDiag B (w.col k + 0) m (w.col (k + 1)) m j
    dsimp only [z,y]
    rw [kernel.lift_ι_assoc, kernel.lift_ι_assoc,
      diag_square_assoc' B (show w.col k + 0 ≤ a by dsimp [a]; omega) le_rfl]
    dsimp only [Z',Z,Y]
    simp only [Category.assoc]
    have hc' : stripDiag B a c b c j ≫ stripDiag B b c (w.col (k + 1)) m j =
        stripDiag B a c (w.col (k + 1)) m j := by
      rw [diag_comp B _ (by dsimp [b]; omega)]
    rw [hc']
    have hr : stripDiag B a m (w.col k + 0) m j ≫ stripDiag B (w.col k + 0) m (w.col (k + 1)) m j =
      stripDiag B a m (w.col (k + 1)) m j := diag_comp B j (by omega)
    rw [hr]
    have hd : stripDiag B a c a m j ≫ stripDiag B a m (w.col (k + 1)) m j =
        stripDiag B a c (w.col (k + 1)) m j := diag_comp B _ (by omega)
    rw [← hd, ← diag_square_assoc' B le_rfl mc,
      diag_comp_assoc' B i (a := a) (b := v) (c := a) (d := c) (e := a) (f := m) (by omega)]
  · simp only [graphMap, Category.assoc, biprod.lift_snd, biprod.inl_snd, comp_zero, z,
      kernel.lift_ι_assoc]
    change Z' ≫ stripD B b c j l ≫ _ = 0
    rw [← Category.assoc, hZ', zero_comp]

set_option maxHeartbeats 1300000 in
private lemma raw_representatives (w : ColumnStrand) (k : ℤ) {U : A}
    (z : U ⟶ rawCycles B w 0 (k + 1))
    (h : z ≫ rawToPage B w 0 (k + 1) = 0) :
    ∃ (V : A) (e : V ⟶ U) (_ : Epi e)
      (c : V ⟶ looseCycles B w (k + 1)) (b : V ⟶ looseCycles B w k),
      e ≫ z ≫ graphMap B w 0 (k + 1) =
        c ≫ looseToRaw B w (k + 1) ≫ graphMap B w 0 (k + 1) +
        b ≫ looseToRaw B w k ≫ graphMap B w 0 k ≫ (graphAmbient B w).d k (k + 1) := by
  let a := w.col k + 1
  let b := w.col (k + 1) + 0
  let b' := w.col (k + 1) + 1
  let v := w.col (k + 1 + 1) + 0
  let t := w.col (k + 1 + 1) + 2
  let i := w.degree k
  let j := w.degree (k + 1)
  let l := w.degree (k + 1 + 1)
  let P := strandPageWindow w 0 (k + 1)
  have hab : a ≤ b := by have := w.grow k; dsimp [a,b]; omega
  have hb' : b ≤ b' := by dsimp [b,b']; omega
  have hv : b' ≤ v := by have := w.grow (k + 1); dsimp [b',v]; omega
  have hvt : v ≤ t := by dsimp [v,t]; omega
  let η := kernel.ι (rawConstraint B w 0 (k + 1))
  let zz : U ⟶ stripObj B b v j := z ≫ η ≫ stripDiag B b t b v j
  have hzz : zz ≫ stripD B b v j (j + 1) = 0 := by
    have hh : zz ≫ stripD B b v j l = 0 := by
      change (z ≫ η ≫ stripDiag B b t b v j) ≫ stripD B b v j l = 0
      simp only [Category.assoc]
      change z ≫ η ≫ rawConstraint B w 0 (k + 1) = 0
      have hη : η ≫ rawConstraint B w 0 (k + 1) = 0 := kernel.condition _
      rw [hη, comp_zero]
    have eq : j + 1 = l := w.degree_succ (k + 1)
    rw [eq]
    exact hh
  have hzzPage : cocycleClass (K := strip B b v) zz hzz ≫ pageProjection B P j = 0 := by
    have he : cocycleClass (K := strip B b v) zz hzz = z ≫ rawCohomology B w 0 (k + 1) := by
      let C := strip B b v
      let q : U ⟶ C.cycles j :=
        C.liftCycles zz (j + 1) (ComplexShape.next_eq' _ rfl) hzz
      let p := rawToCycles B w 0 (k + 1)
      change q ≫ C.homologyπ j = z ≫ p ≫ C.homologyπ j
      rw [← Category.assoc]
      congr 1
      have hq : q ≫ C.iCycles j = zz := C.liftCycles_i _ _ _ _
      apply (cancel_mono (C.iCycles j)).mp
      erw [hq, Category.assoc, rawToCycles_i]
      rfl
    erw [he, Category.assoc]
    exact h
  have hPinf : P.inf = a := by simp [P, strandPageWindow, a]
  have hPnext : P.next = b' := by simp [P, strandPageWindow, b']
  have hij : i + 1 = j := w.degree_succ k
  have hj : j - 1 = i := by omega
  have reps := stripRepresentatives B P j zz hzz hzzPage
  change ∃ (V : A) (e : V ⟶ U) (_ : Epi e) (y : V ⟶ stripObj B P.next v j)
      (x : V ⟶ stripObj B P.inf v (j - 1)),
      x ≫ stripDiag B P.inf v P.inf b (j - 1) ≫ stripD B P.inf b (j - 1) j = 0 ∧
      e ≫ zz = y ≫ stripDiag B P.next v b v j +
        x ≫ stripD B P.inf v (j - 1) j ≫ stripDiag B P.inf v b v j at reps
  rw [hPinf, hPnext, hj] at reps
  obtain ⟨V,e,he,y,x,hx,hx'⟩ := reps
  obtain ⟨eIn,zIn,hIn,hGraph⟩ := incoming_raw B w k (hb'.trans hv) hvt x hx
  let C := stripDiag B b t b b' j
  have hIncoming : zIn ≫ η ≫ stripDiag B b t b v j =
      x ≫ stripD B a v i j ≫ stripDiag B a v b v j := by
    rw [← Category.assoc, hIn]
    change (x ≫ stripDiag B a v a t i ≫ stripD B a t i j ≫ stripDiag B a t b t j) ≫
      stripDiag B b t b v j = _
    simp only [Category.assoc]
    rw [diag_comp B j (by omega)]
    have hs : stripDiag B a t a v j ≫ stripDiag B a v b v j = stripDiag B a t b v j :=
      diag_comp B j (by omega)
    rw [← hs, ← diag_square_assoc' B le_rfl hvt, diag_comp_assoc' B _ (by omega), diag_id, id_comp]
  have hlead : (e ≫ z - zIn) ≫ η ≫ C = 0 := by
    have hcut : stripDiag B b t b v j ≫ stripDiag B b v b b' j = C :=
      diag_comp B j (by omega)
    rw [← hcut]
    have he : (e ≫ z - zIn) ≫ η ≫ stripDiag B b t b v j =
        e ≫ zz - zIn ≫ η ≫ stripDiag B b t b v j := by rw [sub_comp, Category.assoc]
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ η, he, hIncoming, hx',
      add_sub_cancel_right, Category.assoc, comp_diag_eq_zero B j (by omega), comp_zero]
  obtain ⟨c,hc⟩ := raw_factors_loose B w (k + 1) (e ≫ z - zIn) hlead
  refine ⟨V, e, he, c, eIn, ?_⟩
  have hh : e ≫ z = c ≫ looseToRaw B w (k + 1) + zIn := (sub_eq_iff_eq_add.mp hc)
  rw [← Category.assoc, hh, add_comp, Category.assoc, hGraph]

set_option maxHeartbeats 1500000 in
private lemma strong_raw (w : ColumnStrand) (n : ℤ) {U : A}
    (z : U ⟶ stripObj B (w.col n + 0) (w.col (n + 1) + 1) (w.degree n))
    (hz : z ≫ windowD B w (w.col n + 0) (w.col (n + 1) + 1) n = 0) :
    ∃ (y : U ⟶ rawCycles B w 0 n) (v : U ⟶ rawCycles B w 1 (n + 1)),
      y ≫ kernel.ι (rawConstraint B w 0 n) =
        z ≫ windowCut B w (w.col n + 0) (w.col (n + 1) + 1)
          (w.col n + 0) (w.col (n + 1) + 2) n ∧
      v ≫ kernel.ι (rawConstraint B w 1 (n + 1)) =
        z ≫ windowCut B w (w.col n + 0) (w.col (n + 1) + 1)
          (w.col n + 0) (w.col (n + 1 + 1) + 2) n ≫
        windowD B w (w.col n + 0) (w.col (n + 1 + 1) + 2) n ≫
        windowCut B w (w.col n + 0) (w.col (n + 1 + 1) + 2)
          (w.col (n + 1) + 1) (w.col (n + 1 + 1) + 2) (n + 1) ∧
      y ≫ factorThruImage (graphMap B w 0 n) ≫ (graphComplex B w 0 (by omega)).d n (n + 1) =
        v ≫ factorThruImage (graphMap B w 1 (n + 1)) ≫
          (graphInclBetween B w 0 1 (by omega) (by omega)).f (n + 1) ∧
      (v ≫ factorThruImage (graphMap B w 1 (n + 1))) ≫
        (graphComplex B w 1 (by omega)).d (n + 1) (n + 1 + 1) = 0 := by
  let a := w.col n + 0
  let b₀ := w.col (n + 1) + 0
  let b := w.col (n + 1) + 1
  let m := w.col (n + 1) + 2
  let c := w.col (n + 1 + 1) + 2
  let t := w.col (n + 1 + 1) + 1
  let i := w.degree n
  let j := w.degree (n + 1)
  let k := w.degree (n + 1 + 1)
  have hab : a ≤ b := by have := w.grow n; dsimp [a,b]; omega
  have hbm : b ≤ m := by dsimp [b,m]; omega
  have hmc : m ≤ c := by have := w.grow (n + 1); dsimp [m,c]; omega
  have htc : t ≤ c := by dsimp [t,c]; omega
  have hb₀ : b₀ ≤ b := by dsimp [b₀,b]; omega
  let Y := z ≫ stripDiag B a b a m i
  let Q := z ≫ stripDiag B a b a c i ≫ stripD B a c i j
  let V := Q ≫ stripDiag B a c b c j
  have hY : Y ≫ rawConstraint B w 0 n = 0 := by
    change (z ≫ stripDiag B a b a m i) ≫ stripDiag B a m a b₀ i ≫ stripD B a b₀ i j = 0
    rw [Category.assoc, diag_comp_assoc' B _ (by omega),
      ← diag_comp_assoc' B _ (by omega :
        ∀ p : ℤ, a ≤ p → p < b → a ≤ p → p < b₀ → a ≤ p ∧ p < b),
      diag_id, id_comp, diag_square B le_rfl hb₀, reassoc_of% hz, zero_comp]
  have hleft : Q ≫ stripDiag B a c a b j = 0 := by
    dsimp only [Q]
    simp only [Category.assoc]
    rw [← diag_square B le_rfl (hbm.trans hmc),
      diag_comp_assoc' B _ (by omega), diag_id, id_comp]
    exact hz
  have hright : V ≫ stripDiag B b c a c j = Q := by
    simpa only [V, Category.assoc] using takes_right B hab (hbm.trans hmc) Q hleft
  have hV' : V ≫ stripD B b c j k = 0 := by
    letI := diag_mono B (c := c) hab k
    rw [← cancel_mono (stripDiag B b c a c k), zero_comp, Category.assoc,
      ← diag_square B hab le_rfl, ← Category.assoc, hright]
    simp only [Q, Category.assoc, stripD_sq, comp_zero]
  have hV : V ≫ rawConstraint B w 1 (n + 1) = 0 := by
    change V ≫ stripDiag B b c b t j ≫ stripD B b t j k = 0
    rw [diag_square B le_rfl htc, reassoc_of% hV', zero_comp]
  let y : U ⟶ rawCycles B w 0 n := kernel.lift _ Y hY
  let v : U ⟶ rawCycles B w 1 (n + 1) := kernel.lift _ V hV
  have hy : y ≫ kernel.ι (rawConstraint B w 0 n) = Y := kernel.lift_ι _ _ _
  have hv : v ≫ kernel.ι (rawConstraint B w 1 (n + 1)) = V := kernel.lift_ι _ _ _
  refine ⟨y, v, hy, by simpa only [V, Q, Category.assoc] using hv, ?_, ?_⟩
  · rw [graphComplex_d B w 0 (by omega) n]
    apply (cancel_mono (Limits.image.ι (graphMap B w 0 (n + 1)))).mp
    simp only [Category.assoc]
    erw [graphDiff_include B w 0 (by omega) n, graphInclBetween_f B w 0 1 (by omega) (by omega) (n + 1),
      reassoc_of% (Limits.image.fac (graphMap B w 0 n)), Limits.image.fac, graphAmbient_d B w n]
    apply biprod.hom_ext
    · simp only [graphMap, Category.assoc, biprod.inl_fst, biprod.lift_snd_assoc,
        biprod.lift_fst_assoc, comp_id, reassoc_of% hy, reassoc_of% hv]
      erw [biprod.lift_fst]
      change Y ≫ stripD B a m i j ≫ stripDiag B a m (w.col (n + 1)) m j =
        V ≫ stripDiag B b c (w.col (n + 1)) m j
      have hcut : stripDiag B b c a c j ≫ stripDiag B a c (w.col (n + 1)) m j =
          stripDiag B b c (w.col (n + 1)) m j := diag_comp B _ (by omega)
      rw [← hcut, ← Category.assoc V, hright]
      simp only [Y,Q,Category.assoc]
      have he : stripDiag B a c a m j ≫ stripDiag B a m (w.col (n + 1)) m j =
          stripDiag B a c (w.col (n + 1)) m j := diag_comp B _ (by omega)
      rw [← he, ← diag_square_assoc' B le_rfl hmc, diag_comp_assoc' B _ (by omega)]
    · simp only [Category.assoc, biprod.inl_snd, comp_zero, graphMap, biprod.lift_snd_assoc,
        reassoc_of% hv, reassoc_of% hV', zero_comp]
      erw [biprod.lift_snd]
      change 0 = V ≫ stripD B b c j k ≫ _
      rw [reassoc_of% hV', zero_comp]
  · rw [graphComplex_d B w 1 (by omega) (n + 1)]
    apply (cancel_mono (Limits.image.ι (graphMap B w 1 (n + 1 + 1)))).mp
    simp only [Category.assoc, zero_comp]
    erw [graphDiff_include B w 1 (by omega) (n + 1),
      reassoc_of% (Limits.image.fac (graphMap B w 1 (n + 1))), graphAmbient_d B w (n + 1)]
    simp only [graphMap, Category.assoc, biprod.lift_snd_assoc, reassoc_of% hv, reassoc_of% hV',
      zero_comp]

    change V ≫ stripD B b c j k ≫ _ = 0
    rw [reassoc_of% hV', zero_comp]

end

private lemma quasiIso_of_correction {T N : CochainComplex A ℤ} (i : T ⟶ N)
    (hi : ∀ n, Mono (i.f n))
    (correct : ∀ (n : ℤ) (U : A) (z : U ⟶ N.X n),
      (∃ c : U ⟶ T.X (n + 1), z ≫ N.d n (n + 1) = c ≫ i.f (n + 1)) →
      ∃ (V : A) (e : V ⟶ U) (_ : Epi e) (a : V ⟶ T.X n) (b : V ⟶ N.X (n - 1)),
        e ≫ z = a ≫ i.f n + b ≫ N.d (n - 1) n) : QuasiIso i := by
  rw [quasiIso_iff]
  intro n
  have prev (m : ℤ) : (ComplexShape.up ℤ).prev m = m - 1 :=
    ComplexShape.prev_eq' _ (by change m - 1 + 1 = m; omega)
  have next (m : ℤ) : (ComplexShape.up ℤ).next m = m + 1 :=
    ComplexShape.next_eq' _ rfl
  haveI : Epi (homologyMap i n) := by
    rw [epi_homologyMap_iff_up_to_refinements i _ _ _ (prev n) (next n)]
    intro U z hz
    obtain ⟨V, e, he, a, b, hab⟩ := correct n U z ⟨0, by rw [hz, zero_comp]⟩
    refine ⟨V, e, he, a, ?_, b, hab⟩
    letI := hi (n + 1)
    rw [← cancel_mono (i.f (n + 1)), zero_comp, Category.assoc, ← i.comm]
    have h := congrArg (fun k => k ≫ N.d n (n + 1)) hab
    simp only [Category.assoc, hz, comp_zero, add_comp, d_comp_d, add_zero] at h
    exact h.symm
  haveI : Mono (homologyMap i n) := by
    rw [mono_homologyMap_iff_up_to_refinements i _ _ _ (prev n) (next n)]
    intro U x hx y hy
    have hc (j : ℤ) (h : n = j) : ∃ c, y ≫ N.d (n - 1) j = c ≫ i.f j := by
      subst j
      exact ⟨x, hy.symm⟩
    obtain ⟨V, e, he, a, b, hab⟩ := correct (n - 1) U y (hc _ (by omega))
    refine ⟨V, e, he, a, ?_⟩
    letI := hi n
    rw [← cancel_mono (i.f n), Category.assoc, hy, Category.assoc, ← i.comm]
    have h := congrArg (fun k => k ≫ N.d (n - 1) n) hab
    simpa only [Category.assoc, add_comp, d_comp_d, comp_zero, add_zero] using h
  exact (quasiIsoAt_iff_isIso_homologyMap i n).2 (isIso_of_mono_of_epi _)

private lemma quasiIso_of_decomposition {T N : CochainComplex A ℤ} (i : T ⟶ N)
    (hi : ∀ n, Mono (i.f n)) (C : ℤ → A) (a : ∀ n, C n ⟶ N.X n)
    (decomp : ∀ n, Epi (Limits.biprod.desc (a n) (a (n - 1) ≫ N.d (n - 1) n)))
    (improve : ∀ (n : ℤ) (U : A) (c : U ⟶ C n) (v : U ⟶ T.X (n + 1)),
      c ≫ a n ≫ N.d n (n + 1) = v ≫ i.f (n + 1) →
      ∃ b : U ⟶ T.X n, c ≫ a n = b ≫ i.f n) : QuasiIso i := by
  apply quasiIso_of_correction i hi
  rintro n U z ⟨c, hc⟩
  let p := Limits.biprod.desc (a n) (a (n - 1) ≫ N.d (n - 1) n)
  haveI : Epi p := decomp n
  obtain ⟨V, e, he, y, hy⟩ := surjective_up_to_refinements_of_epi p z
  let l : V ⟶ C n := y ≫ Limits.biprod.fst
  let r : V ⟶ C (n - 1) := y ≫ Limits.biprod.snd
  have hy' : e ≫ z = l ≫ a n + (r ≫ a (n - 1)) ≫ N.d (n - 1) n := by
    rw [hy]
    dsimp only [p, l, r]
    simp only [Limits.biprod.desc_eq, Preadditive.comp_add, Category.assoc]
  have hz : l ≫ a n ≫ N.d n (n + 1) = (e ≫ c) ≫ i.f (n + 1) := by
    have h := congrArg (fun k => k ≫ N.d n (n + 1)) hy'
    simp only [Category.assoc, add_comp, d_comp_d, comp_zero, add_zero, hc] at h
    simpa only [Category.assoc, hc] using h.symm
  obtain ⟨b, hb⟩ := improve n V l (e ≫ c) hz
  exact ⟨V, e, he, b, r ≫ a (n - 1), by rw [hy', hb]⟩

private structure ConnectingPresentation
    (G T K L : CochainComplex A ℤ)
    (f : ∀ n : ℤ, K.homology n ⟶ (L⟦(1 : ℤ)⟧).homology n) where
  N : CochainComplex A ℤ
  incl : N ⟶ G
  proj : G ⟶ K
  zero : incl ≫ proj = 0
  exact : (ShortComplex.mk incl proj zero).ShortExact
  i : T ⟶ N
  q : T ⟶ L
  qi : QuasiIso i
  eq (n : ℤ) :
    letI := qi
    f n ≫ ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
      (1 : ℤ) n (n + 1) (add_comm 1 n)).hom.app L =
      exact.δ n (n + 1) rfl ≫ inv (homologyMap i (n + 1)) ≫ homologyMap q (n + 1)

section

variable (B : DoubleComplex A)

private lemma rawIncl_factors_loose (w : ColumnStrand) (n : ℤ) :
    ∃ c : rawCycles B w 1 n ⟶ looseCycles B w n,
      rawIncl B w 0 1 (by omega) (by omega) n = c ≫ looseToRaw B w n := by
  apply raw_factors_loose B w n
  simp only [rawIncl, kernel.lift_ι_assoc]
  dsimp only [windowCut]
  rw [Category.assoc, comp_diag_eq_zero B _ (by omega), comp_zero]

variable (w : ColumnStrand) {K : CochainComplex A ℤ}
  (p : graphComplex B w 0 (by omega) ⟶ K)

private lemma kernelAt_condition (n : ℤ) : (kernel.ι p).f n ≫ p.f n = 0 := by
  have h := congrArg (fun f : kernel p ⟶ K => f.f n) (kernel.condition p)
  exact h

private lemma kernelAt_mono (n : ℤ) : Mono ((kernel.ι p).f n) :=
  mono_of_isLimit_fork (isLimitOfHasKernelOfPreservesLimit
    (HomologicalComplex.eval A (ComplexShape.up ℤ) n) p)

private noncomputable def kernelAt_lift (n : ℤ) {U : A}
    (z : U ⟶ (graphComplex B w 0 (by omega)).X n) (hz : z ≫ p.f n = 0) :
    { f : U ⟶ (kernel p).X n // f ≫ (kernel.ι p).f n = z } := by
  let F := HomologicalComplex.eval A (ComplexShape.up ℤ) n
  let h := isLimitOfHasKernelOfPreservesLimit F p
  exact KernelFork.IsLimit.lift' h z hz

variable (hp : ∀ n, ∀ (U : A) (z : U ⟶ rawCycles B w 0 n),
  z ≫ factorThruImage (graphMap B w 0 n) ≫ p.f n = 0 ↔ z ≫ rawToPage B w 0 n = 0)

include hp in
private lemma graphIncl_kills (n : ℤ) :
    (graphInclBetween B w 0 1 (by omega) (by omega)).f n ≫ p.f n = 0 := by
  let z := rawIncl B w 0 1 (by omega) (by omega) n
  have hfac : factorThruImage (graphMap B w 1 n) ≫
      (graphInclBetween B w 0 1 (by omega) (by omega)).f n =
      z ≫ factorThruImage (graphMap B w 0 n) :=
    Limits.image.factor_map (graphInclusionSquare B w 0 1 (by omega) (by omega) n)
  apply (cancel_epi (factorThruImage (graphMap B w 1 n))).1
  rw [comp_zero, ← Category.assoc, hfac, Category.assoc]
  apply (hp n _ z).2
  obtain ⟨c, hc⟩ := rawIncl_factors_loose B w n
  dsimp only [z]
  rw [hc, Category.assoc, loose_kills_page, comp_zero]

private noncomputable def graphKernelComparison :
    graphComplex B w 1 (by omega) ⟶ kernel p :=
  kernel.lift p (graphInclBetween B w 0 1 (by omega) (by omega)) (by
    apply HomologicalComplex.hom_ext
    intro n
    exact graphIncl_kills B w p hp n)

private lemma graphKernelComparison_f (n : ℤ) :
    (graphKernelComparison B w p hp).f n ≫ (kernel.ι p).f n =
      (graphInclBetween B w 0 1 (by omega) (by omega)).f n := by
  have h : graphKernelComparison B w p hp ≫ kernel.ι p =
      graphInclBetween B w 0 1 (by omega) (by omega) := kernel.lift_ι _ _ _
  exact congrArg (fun f => f.f n) h

include hp in
private lemma looseToGraph_kills (n : ℤ) : looseToGraph B w n ≫ p.f n = 0 :=
  (Category.assoc _ _ _).trans ((hp n _ (looseToRaw B w n)).2 (loose_kills_page B w n))

private noncomputable def looseToKernel (n : ℤ) : looseCycles B w n ⟶ (kernel p).X n :=
  (kernelAt_lift B w p n (looseToGraph B w n) (looseToGraph_kills B w p hp n)).1

private lemma looseToKernel_ι (n : ℤ) :
    looseToKernel B w p hp n ≫ (kernel.ι p).f n = looseToGraph B w n :=
  (kernelAt_lift B w p n (looseToGraph B w n) (looseToGraph_kills B w p hp n)).2

private lemma inclGraph_d (n : ℤ) :
    (graphComplex B w 0 (by omega)).d n (n + 1) ≫ Limits.image.ι (graphMap B w 0 (n + 1)) =
      Limits.image.ι (graphMap B w 0 n) ≫ (graphAmbient B w).d n (n + 1) := by
  rw [graphComplex_d, graphDiff_include]

private lemma looseToKernel_d (n : ℤ) :
    looseToKernel B w p hp n ≫ (kernel p).d n (n + 1) ≫ (kernel.ι p).f (n + 1) ≫
      Limits.image.ι (graphMap B w 0 (n + 1)) =
    looseToRaw B w n ≫ graphMap B w 0 n ≫ (graphAmbient B w).d n (n + 1) := by
  erw [← reassoc_of% ((kernel.ι p).comm n (n + 1)), inclGraph_d B w n,
    reassoc_of% (looseToKernel_ι B w p hp n)]
  change looseToRaw B w n ≫ factorThruImage (graphMap B w 0 n) ≫
    Limits.image.ι (graphMap B w 0 n) ≫ (graphAmbient B w).d n (n + 1) = _
  rw [reassoc_of% (Limits.image.fac (graphMap B w 0 n))]
  simp only [graphMap, Category.assoc]

set_option maxHeartbeats 1200000 in
private lemma graphKernel_decomp (n : ℤ) :
    Epi (biprod.desc (looseToKernel B w p hp n)
      (looseToKernel B w p hp (n - 1) ≫ (kernel p).d (n - 1) n)) := by
  have main (k : ℤ) :
      Epi (biprod.desc (looseToKernel B w p hp (k + 1))
        (looseToKernel B w p hp k ≫ (kernel p).d k (k + 1))) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro U z
    let j := k + 1
    let i := (kernel.ι p).f j
    let m := Limits.image.ι (graphMap B w 0 j)
    let f := factorThruImage (graphMap B w 0 j)
    obtain ⟨V, e₁, he₁, y, hy⟩ := surjective_up_to_refinements_of_epi f (z ≫ i)
    have hyP : y ≫ rawToPage B w 0 j = 0 := (hp j V y).1 (by
      rw [← Category.assoc, ← hy, Category.assoc, Category.assoc, kernelAt_condition B w p j,
        comp_zero, comp_zero])
    obtain ⟨W, e₂, he₂, c, b, hh⟩ := raw_representatives B w k y hyP
    refine ⟨W, e₂ ≫ e₁, inferInstance, biprod.lift c b, ?_⟩
    letI : Mono i := kernelAt_mono B w p j
    apply (cancel_mono (i ≫ m)).1
    have hy' : e₁ ≫ z ≫ i ≫ m = y ≫ graphMap B w 0 j := calc
      _ = (e₁ ≫ (z ≫ i)) ≫ m := by simp only [Category.assoc]
      _ = _ := by rw [hy, Category.assoc, show f ≫ m = graphMap B w 0 j from Limits.image.fac _]
    simp only [biprod.lift_desc, add_comp, Category.assoc, hy']
    dsimp only [i, m, j]
    erw [reassoc_of% (looseToKernel_ι B w p hp (k + 1)), looseToKernel_d B w p hp k]
    simpa only [looseToGraph, Category.assoc, Limits.image.fac] using hh
  have hh := main (n - 1)
  rwa [sub_add_cancel] at hh

set_option maxHeartbeats 1000000 in
private lemma graphKernel_improve (n : ℤ) (U : A) (c : U ⟶ looseCycles B w n)
    (v : U ⟶ (graphComplex B w 1 (by omega)).X (n + 1))
    (h : c ≫ looseToKernel B w p hp n ≫ (kernel p).d n (n + 1) =
      v ≫ (graphKernelComparison B w p hp).f (n + 1)) :
    ∃ b : U ⟶ (graphComplex B w 1 (by omega)).X n,
      c ≫ looseToKernel B w p hp n = b ≫ (graphKernelComparison B w p hp).f n := by
  let j := n + 1
  let i := (kernel.ι p).f j
  let m := Limits.image.ι (graphMap B w 0 j)
  let cut := windowCut B w (w.col j) (w.col j + 2) (w.col j + 0) (w.col j + 1) j
  have hh := congrArg (fun f => f ≫ i ≫ m ≫ biprod.fst ≫ cut) h
  simp only [Category.assoc, i, m, j, reassoc_of% (looseToKernel_d B w p hp n),
    reassoc_of% (graphKernelComparison_f B w p hp (n + 1)),
    reassoc_of% (graphInclBetween_f B w 0 1 (by omega) (by omega) (n + 1))] at hh
  let f := factorThruImage (graphMap B w 1 j)
  have hzero : Limits.image.ι (graphMap B w 1 j) ≫ biprod.fst ≫ cut = 0 := by
    apply (cancel_epi f).1
    have he : f ≫ Limits.image.ι (graphMap B w 1 j) = graphMap B w 1 j := Limits.image.fac _
    rw [reassoc_of% he, comp_zero]
    simp only [graphMap, Category.assoc, biprod.lift_fst_assoc, cut, windowCut]
    rw [comp_diag_eq_zero B _ (by omega), comp_zero]
  have hz : c ≫ looseToRaw B w n ≫ graphMap B w 0 n ≫ biprod.snd ≫ cut = 0 := by
    rw [hzero, comp_zero] at hh
    calc
      _ = c ≫ looseToRaw B w n ≫ graphMap B w 0 n ≫
          (graphAmbient B w).d n (n + 1) ≫ biprod.fst ≫ cut := by
        rw [graphAmbient_d B w n]
        simp only [Category.assoc, biprod.inl_fst_assoc, comp_id]
      _ = 0 := by simpa only [graphMap, graphAmbient, Category.assoc] using hh
  obtain ⟨b, hb⟩ := loose_improve_raw B w n c hz
  refine ⟨b ≫ factorThruImage (graphMap B w 1 n), ?_⟩
  letI : Mono ((kernel.ι p).f n) :=
    kernelAt_mono B w p n
  apply (cancel_mono ((kernel.ι p).f n ≫ Limits.image.ι (graphMap B w 0 n))).1
  have hb' : c ≫ looseToRaw B w n ≫ graphMap B w 0 n = b ≫ graphMap B w 1 n := by
    rw [← Category.assoc, hb, Category.assoc, rawIncl_graph]
  simp only [Category.assoc, reassoc_of% (looseToKernel_ι B w p hp n),
    reassoc_of% (graphKernelComparison_f B w p hp n), Limits.image.fac, hb']
  erw [graphInclBetween_f B w 0 1 (by omega) (by omega) n, Limits.image.fac]

private lemma graphKernelComparison_quasiIso :
    QuasiIso (graphKernelComparison B w p hp) := by
  apply quasiIso_of_decomposition _ _ (looseCycles B w) (looseToKernel B w p hp)
    (graphKernel_decomp B w p hp) (graphKernel_improve B w p hp)
  intro n
  apply mono_of_mono_fac (graphKernelComparison_f B w p hp n)

end


section

variable (B : DoubleComplex A)

set_option maxHeartbeats 1600000 in
private lemma strandClass_compare (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) (n : ℤ)
    (i₀ i i₂ : ℤ) (hi : i = (strandPoint r x n).1 + (strandPoint r x n).2)
    (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) {U : A}
    (a : U ⟶ (strip B (strandPoint r x n).1 ((strandPoint r x n).1 + (r + 1))).homology i)
    (z : U ⟶ (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).X n)
    (hz : z ≫ (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).d n (n + 1) = 0)
    (ha : z =
      a ≫ homologyMap (stripMap B le_rfl (by omega :
        (strandPoint r x n).1 + r ≤ (strandPoint r x n).1 + (r + 1))) i ≫
        pageProjectionAt B (pageWindow r hr (strandPoint r x n).1) i₀ i i₂ hi₀ hi₂ ≫
        (pageWindowIsoAt B r hr (strandPoint r x n) (pageWindow r hr (strandPoint r x n).1)
          rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂).inv) :
    classAt rfl z hz ≫ (strandComparison B hr x n).hom =
      a ≫ pageProjectionAt B (pageWindow (r + 1) (by omega) (strandPoint r x n).1) i₀ i i₂ hi₀ hi₂ ≫
        (pageWindowIsoAt B (r + 1) (by omega) (strandPoint r x n)
          (pageWindow (r + 1) (by omega) (strandPoint r x n).1)
          rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂).inv := by
  let S := columnSpectralObject B
  let F := (columnSpectralSequence B).page r hr
  let M := F.restriction (strandEmbedding r x)
  let X₀ := strandPoint r x (n - 1)
  let X := strandPoint r x n
  let X₂ := strandPoint r x (n + 1)
  let hp : (pageShape r).prev X = X₀ := ComplexShape.prev_eq' _ (by
    change (pageShape r).Rel (strandPoint r x (n - 1)) (strandPoint r x n)
    simpa only [sub_add_cancel] using strandStep r x (n - 1))
  let hn : (pageShape r).next X = X₂ := ComplexShape.next_eq' _ (strandStep r x n)
  let l' := X.1 - (r + 1) + 1
  let l := X.1 - r + 1
  let c := X.1
  let b := X.1 + 1
  let u := X.1 + r
  let u' := X.1 + (r + 1)
  have hl : l' ≤ l := by dsimp [l',l]; omega
  have hlc : l ≤ c := by dsimp [l,c]; omega
  have hcb : c ≤ b := by dsimp [c,b]; omega
  have hbu : b ≤ u := by dsimp [b,u]; omega
  have huu : u ≤ u' := by dsimp [u,u']; omega
  let C := F.sc' X₀ X X₂
  let P : PageWindow := ⟨l,c,b,u,hlc,hcb,hbu⟩
  let P' : PageWindow := ⟨l',c,b,u',hl.trans hlc,hcb,hbu.trans huu⟩
  let Pmid : PageWindow := ⟨l,c,b,u',hlc,hcb,hbu.trans huu⟩
  let D : C.HomologyData := S.spectralSequenceHomologyData columnPageData
    r (r + 1) rfl hr X₀ X X₂ hp hn
    (OrderDual.toDual u') (OrderDual.toDual u) (OrderDual.toDual b)
    (OrderDual.toDual c) (OrderDual.toDual l) (OrderDual.toDual l')
    rfl rfl rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂
  let I := pageWindowIsoAt B r hr X P rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂
  let J := pageWindowIsoAt B (r + 1) (by omega) X P' rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂
  let z₀ : U ⟶ F.X X := z
  let a₀ : U ⟶ (strip B c u').homology i := a
  let t : U ⟶ D.left.K := a₀ ≫ pageProjectionAt B Pmid i₀ i i₂ hi₀ hi₂
  have ht : t ≫ D.left.i = z := by
    have hDi := S.spectralSequenceHomologyData_left_i columnPageData
      r (r + 1) rfl hr X₀ X X₂ hp hn
      (OrderDual.toDual u') (OrderDual.toDual u) (OrderDual.toDual b)
      (OrderDual.toDual c) (OrderDual.toDual l) (OrderDual.toDual l')
      rfl rfl rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂
    let π := pageProjectionAt B Pmid i₀ i i₂ hi₀ hi₂
    let f : windowPageAt B Pmid i₀ i i₂ hi₀ hi₂ ⟶ windowPageAt B P i₀ i i₂ hi₀ hi₂ :=
      S.mapFourδ₁Toδ₀' (OrderDual.toDual u') (OrderDual.toDual u)
        (OrderDual.toDual b) (OrderDual.toDual c) (OrderDual.toDual l)
        huu hbu hcb hlc i₀ i i₂ hi₀ hi₂
    let g := I.inv
    let f' : (strip B c u').homology i ⟶ (strip B c u).homology i :=
      homologyMap (stripMap B le_rfl huu) i
    let g' := pageProjectionAt B P i₀ i i₂ hi₀ hi₂
    have hf : π ≫ f = f' ≫ g' := pageProjection_upper B hlc hcb hbu huu i₀ i i₂ hi₀ hi₂
    let di : D.left.K ⟶ F.X X := D.left.i
    change t ≫ di = z₀
    calc
      t ≫ di = (a₀ ≫ π) ≫ (f ≫ g) :=
        congrArg (fun k : windowPageAt B Pmid i₀ i i₂ hi₀ hi₂ ⟶ F.X X => (a₀ ≫ π) ≫ k) hDi
      _ = a₀ ≫ (π ≫ f) ≫ g := by simp only [Category.assoc]
      _ = a₀ ≫ (f' ≫ g') ≫ g := by rw [hf]
      _ = a₀ ≫ f' ≫ g' ≫ g := by simp only [Category.assoc]
      _ = z₀ := ha.symm
  have ht' : t ≫ D.left.π = a ≫ pageProjectionAt B P' i₀ i i₂ hi₀ hi₂ := by
    change (a ≫ pageProjectionAt B Pmid i₀ i i₂ hi₀ hi₂) ≫
      S.mapFourδ₄Toδ₃' (OrderDual.toDual u') (OrderDual.toDual b)
        (OrderDual.toDual c) (OrderDual.toDual l) (OrderDual.toDual l')
        (hbu.trans huu) hcb hlc hl i₀ i i₂ hi₀ hi₂ = _
    rw [Category.assoc, pageProjection_lower B hl hlc hcb (hbu.trans huu)]
  let mprev : (ComplexShape.up ℤ).prev n = n - 1 := ComplexShape.prev_eq' _ (by
    change n - 1 + 1 = n
    omega)
  let mnext : (ComplexShape.up ℤ).next n = n + 1 := ComplexShape.next_eq' _ rfl
  let Rh := F.restrictionHomologyIso (strandEmbedding r x) (n-1) n (n+1)
    mprev mnext rfl rfl rfl hp hn
  let Rc := F.restrictionCyclesIso (strandEmbedding r x) n (n+1) mnext rfl rfl hn
  let c' : U ⟶ M.cycles n := M.liftCycles z (n+1) mnext hz
  have he : (columnSpectralSequence B).iso r (r+1) X =
      F.homologyIsoSc' X₀ X X₂ hp hn ≪≫ D.left.homologyIso ≪≫ J.symm :=
    S.spectralSequence_iso columnPageData r (r+1) rfl hr X₀ X X₂ hp hn
      (OrderDual.toDual u') (OrderDual.toDual u) (OrderDual.toDual b)
      (OrderDual.toDual c) (OrderDual.toDual l) (OrderDual.toDual l')
      rfl rfl rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂
  let rc : M.cycles n ⟶ F.cycles X := Rc.hom
  let fc : F.cycles X ⟶ C.cycles := (F.cyclesIsoSc' X₀ X X₂ hp hn).hom
  let dc : C.cycles ⟶ D.left.K := D.left.cyclesIso.hom
  let di : D.left.K ⟶ F.X X := D.left.i
  let ci : C.cycles ⟶ F.X X := C.iCycles
  have hdc : dc ≫ di = ci := ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i D.left
  have hfc : fc ≫ ci = F.iCycles X :=
    F.cyclesIsoSc'_hom_iCycles X₀ X X₂ hp hn
  let ri : M.X n ⟶ F.X X := (F.restrictionXIso (strandEmbedding r x) rfl).hom
  have hri : ri = 𝟙 (F.X X) := rfl
  let mi : M.cycles n ⟶ F.X X := M.iCycles n
  have hrc' : rc ≫ F.iCycles X = mi ≫ ri :=
    F.restrictionCyclesIso_hom_iCycles (strandEmbedding r x) n (n+1) mnext rfl rfl hn
  have hrc : rc ≫ F.iCycles X = mi := hrc'.trans
    ((congrArg (fun k : F.X X ⟶ F.X X => mi ≫ k) hri).trans (Category.comp_id mi))
  have hmi : c' ≫ mi = z₀ := M.liftCycles_i _ _ _ _
  have hc : c' ≫ rc ≫ fc ≫ dc = t := by
    haveI : Mono di := inferInstanceAs (Mono D.left.i)
    apply (cancel_mono di).mp
    calc
      (c' ≫ rc ≫ fc ≫ dc) ≫ di = c' ≫ rc ≫ fc ≫ dc ≫ di := by simp only [Category.assoc]
      _ = c' ≫ rc ≫ (fc ≫ ci) := by rw [hdc]
      _ = c' ≫ (rc ≫ F.iCycles X) := by rw [hfc]
      _ = z₀ := (congrArg (fun k => c' ≫ k) hrc).trans hmi
      _ = t ≫ di := ht.symm
  let rh : M.homology n ⟶ F.homology X := Rh.hom
  let fh : F.homology X ⟶ C.homology := (F.homologyIsoSc' X₀ X X₂ hp hn).hom
  let dh : C.homology ⟶ D.left.H := D.left.homologyIso.hom
  let ji : D.left.H ⟶ ((columnSpectralSequence B).page (r + 1) (by omega)).X X := J.inv
  let rp : M.cycles n ⟶ M.homology n := M.homologyπ n
  let fp : F.cycles X ⟶ F.homology X := F.homologyπ X
  let cp : C.cycles ⟶ C.homology := C.homologyπ
  let dp : D.left.K ⟶ D.left.H := D.left.π
  have hrp : rp ≫ rh = rc ≫ fp :=
    F.homologyπ_restrictionHomologyIso_hom (strandEmbedding r x) (n-1) n (n+1)
      mprev mnext rfl rfl rfl hp hn
  have hfp : fp ≫ fh = fc ≫ cp := F.π_homologyIsoSc'_hom X₀ X X₂ hp hn
  have hcp : cp ≫ dh = dc ≫ dp := ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom C D.left
  have hh : (strandComparison B hr x n).hom = rh ≫ fh ≫ dh ≫ ji :=
    congrArg (fun k => rh ≫ k.hom) he
  change (c' ≫ rp) ≫ (strandComparison B hr x n).hom =
    a ≫ pageProjectionAt B P' i₀ i i₂ hi₀ hi₂ ≫ ji
  rw [hh]
  calc
    (c' ≫ rp) ≫ rh ≫ fh ≫ dh ≫ ji = c' ≫ (rp ≫ rh) ≫ fh ≫ dh ≫ ji := by simp only [Category.assoc]
    _ = c' ≫ rc ≫ (fp ≫ fh) ≫ dh ≫ ji := by rw [hrp]; simp only [Category.assoc]
    _ = c' ≫ rc ≫ fc ≫ (cp ≫ dh) ≫ ji := by rw [hfp]; simp only [Category.assoc]
    _ = (c' ≫ rc ≫ fc ≫ dc) ≫ dp ≫ ji := by rw [hcp]; simp only [Category.assoc]
    _ = (t ≫ dp) ≫ ji := by rw [hc]; simp only [Category.assoc]
    _ = _ := (congrArg (fun k => k ≫ ji) ht').trans (Category.assoc _ _ _)

end

private lemma connecting_class_eq {G T K L N : CochainComplex A ℤ}
    {p : G ⟶ K} {incl : N ⟶ G} {hzero : incl ≫ p = 0}
    (hS : (ShortComplex.mk incl p hzero).ShortExact)
    (i : T ⟶ N) [QuasiIso i] (q : T ⟶ L) (n : ℤ) {U : A}
    (y : U ⟶ G.X n) (v : U ⟶ T.X (n + 1))
    (hy : y ≫ G.d n (n + 1) = v ≫ i.f (n + 1) ≫ incl.f (n + 1))
    (hv : v ≫ T.d (n + 1) (n + 1 + 1) = 0)
    (hclosed : (y ≫ p.f n) ≫ K.d n (n + 1) = 0) :
    classAt rfl (y ≫ p.f n) hclosed ≫ hS.δ n (n + 1) rfl ≫
      inv (homologyMap i (n + 1)) ≫ homologyMap q (n + 1) =
    classAt rfl (v ≫ q.f (n + 1))
      (by rw [Category.assoc, q.comm, reassoc_of% hv, zero_comp]) := by
  have h := hS.δ_eq n (n + 1) rfl (y ≫ p.f n) hclosed y rfl
      (v ≫ i.f (n + 1)) (by simpa only [Category.assoc] using hy.symm)
      (n + 1 + 1) (ComplexShape.next_eq' _ rfl)
  have hd : classAt rfl (y ≫ p.f n) hclosed ≫ hS.δ n (n + 1) rfl =
      classAt rfl v hv ≫ homologyMap i (n + 1) := by
    rw [classAt_map rfl i v hv]
    unfold classAt
    simpa only [Category.assoc] using h
  let a := classAt rfl (y ≫ p.f n) hclosed
  let b := classAt rfl v hv
  let d := hS.δ n (n + 1) rfl
  let ii := homologyMap i (n + 1)
  let qq := homologyMap q (n + 1)
  haveI : IsIso ii := inferInstanceAs (IsIso (homologyMap i (n + 1)))
  change a ≫ d ≫ inv ii ≫ qq = _
  calc
    a ≫ d ≫ inv ii ≫ qq = (a ≫ d) ≫ inv ii ≫ qq := (Category.assoc _ _ _).symm
    _ = (b ≫ ii) ≫ inv ii ≫ qq := congrArg (fun k => k ≫ inv ii ≫ qq) hd
    _ = b ≫ qq := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    _ = _ := classAt_map rfl q v hv


section

variable (B : DoubleComplex A)

private lemma PageWindow.congr_fields (P Q : PageWindow) (h₀ : P.sup = Q.sup)
    (h₁ : P.next = Q.next) (h₂ : P.start = Q.start) (h₃ : P.inf = Q.inf) : P = Q := by
  cases P
  cases Q
  simp_all

private noncomputable abbrev toPageAt (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) (P : PageWindow)
    (h₀ : P.sup = x.1 + r) (h₁ : P.next = x.1 + 1) (h₂ : P.start = x.1)
    (h₃ : P.inf = x.1 - r + 1)
    (i₀ i i₂ : ℤ) (hi : i = x.1 + x.2) (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) :
    (strip B P.start P.sup).homology i ⟶ ((columnSpectralSequence B).page r hr).X x :=
  pageProjectionAt B P i₀ i i₂ hi₀ hi₂ ≫
    (pageWindowIsoAt B r hr x P h₀ h₁ h₂ h₃ i₀ i i₂ hi hi₀ hi₂).inv

private lemma pageProjectionAt_epi (P : PageWindow) (i₀ i i₂ : ℤ)
    (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) :
    Epi (pageProjectionAt B P i₀ i i₂ hi₀ hi₂) := by
  obtain rfl : i₀ = i - 1 := by omega
  subst i₂
  exact pageProjection_epi B P i

set_option maxHeartbeats 1200000 in
private lemma strandClass_compare_windows (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ) (n : ℤ)
    (P Q : PageWindow)
    (h₀ : P.sup = (strandPoint r x n).1 + r) (h₁ : P.next = (strandPoint r x n).1 + 1)
    (h₂ : P.start = (strandPoint r x n).1) (h₃ : P.inf = (strandPoint r x n).1 - r + 1)
    (k₀ : Q.sup = (strandPoint r x n).1 + (r + 1)) (k₁ : Q.next = (strandPoint r x n).1 + 1)
    (k₂ : Q.start = (strandPoint r x n).1) (k₃ : Q.inf = (strandPoint r x n).1 - (r + 1) + 1)
    (i₀ i i₂ : ℤ) (hi : i = (strandPoint r x n).1 + (strandPoint r x n).2)
    (hi₀ : i₀ + 1 = i) (hi₂ : i + 1 = i₂) {U : A}
    (a : U ⟶ (strip B Q.start Q.sup).homology i)
    (z : U ⟶ (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).X n)
    (hz : z ≫ (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x)).d n (n + 1) = 0)
    (ha : z =
      a ≫ homologyMap (stripMap B (show P.start ≤ Q.start by rw [h₂, k₂]) (show P.sup ≤ Q.sup by omega)) i ≫
        toPageAt B r hr (strandPoint r x n) P h₀ h₁ h₂ h₃ i₀ i i₂ hi hi₀ hi₂) :
    classAt rfl z hz ≫ (strandComparison B hr x n).hom =
      a ≫ toPageAt B (r + 1) (by omega) (strandPoint r x n) Q k₀ k₁ k₂ k₃ i₀ i i₂ hi hi₀ hi₂ := by
  have hp : P = pageWindow r hr (strandPoint r x n).1 :=
    P.congr_fields _ h₀ h₁ h₂ h₃
  have hq : Q = pageWindow (r + 1) (Int.le_add_one hr) (strandPoint r x n).1 :=
    Q.congr_fields _ k₀ k₁ k₂ k₃
  subst hq
  subst hp
  have ha' : z = a ≫ homologyMap (stripMap B le_rfl (by omega :
      (strandPoint r x n).1 + r ≤ (strandPoint r x n).1 + (r + 1))) i ≫
      toPageAt B r hr (strandPoint r x n) (pageWindow r hr (strandPoint r x n).1)
        rfl rfl rfl rfl i₀ i i₂ hi hi₀ hi₂ := ha
  have h := strandClass_compare B r hr x n i₀ i i₂ hi hi₀ hi₂ a z hz ha'
  exact h

set_option maxHeartbeats 1200000 in
private lemma graphPageMap_class (w : ColumnStrand) (s : ℤ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (r : ℤ) (hr : 1 ≤ r) (x : ℤ × ℤ)
    (hc : ∀ n, w.col n + s = (strandPoint r x n).1)
    (ht : ∀ n, w.degree n = (strandPoint r x n).1 + (strandPoint r x n).2)
    (n u : ℤ) (hu : w.col (n + 1) + s ≤ u)
    (i₀ i₂ : ℤ) (hi₀ : i₀ + 1 = w.degree n) (hi₂ : w.degree n + 1 = i₂)
    {U : A} (y : U ⟶ rawCycles B w s n)
    (z : U ⟶ (strip B (w.col n + s) u).X (w.degree n))
    (hz : z ≫ (strip B (w.col n + s) u).d (w.degree n) i₂ = 0)
    (hy : y ≫ kernel.ι (rawConstraint B w s n) ≫
        stripDiag B (w.col n + s) (w.col (n + 1) + 2) (w.col n + s) (w.col (n + 1) + s) (w.degree n) =
      z ≫ stripDiag B (w.col n + s) u (w.col n + s) (w.col (n + 1) + s) (w.degree n)) :
    (y ≫ factorThruImage (graphMap B w s n)) ≫ (graphPageMap B w s hs₀ hs₁ r hr x hc ht).f n =
      classAt hi₂ z hz ≫ homologyMap (stripMap B le_rfl hu) (w.degree n) ≫
        toPageAt B r hr (strandPoint r x n) (strandPageWindow w s n)
          (by change w.col (n + 1) + s = _; rw [hc]; simp [strandPoint, add_mul]; ring)
          (by change w.col n + s + 1 = _; rw [hc]) (hc n)
          (by change w.col (n - 1) + s + 1 = _; rw [hc]; simp [strandPoint, sub_mul]; ring)
          i₀ (w.degree n) i₂ (ht n) hi₀ hi₂ := by
  let P := strandPageWindow w s n
  let X := strandPoint r x n
  let d := w.degree n
  have h₀ : P.sup = X.1 + r := by
    change w.col (n + 1) + s = _
    rw [hc]
    simp [X, strandPoint, add_mul]
    ring
  have h₁ : P.next = X.1 + 1 := by change w.col n + s + 1 = _; rw [hc]
  have h₂ : P.start = X.1 := hc n
  have h₃ : P.inf = X.1 - r + 1 := by
    change w.col (n - 1) + s + 1 = _
    rw [hc]
    simp [X, strandPoint, sub_mul]
    ring
  let f := stripMap B (a := P.start) le_rfl hu
  let j := w.degree (n + 1)
  have hj : d + 1 = j := w.degree_succ n
  have he : i₂ = j := hi₂.symm.trans hj
  subst he
  have hraw : y ≫ rawCohomology B w s n = classAt hj z hz ≫ homologyMap f d := by
    erw [rawCohomology_class B w s n hj, classAt_comp, classAt_map]
    apply classAt_congr
    exact hy
  let g : (smallStrip B w s n).homology d ⟶ _ :=
    toPageAt B r hr X P h₀ h₁ h₂ h₃ i₀ d j (ht n) hi₀ hj
  let g' : (smallStrip B w s n).homology d ⟶ _ :=
    pageProjection B P d ≫ (strandPageIso B w s r hr x hc ht n).inv
  have hg : g = g' :=
    pageProjectionAtDegree_eq B r hr X P h₀ h₁ h₂ h₃ i₀ d j (ht n) hi₀ hj
  let m := graphToPage B w s hs₀ hs₁ n
  let e := factorThruImage (graphMap B w s n)
  let invI := (strandPageIso B w s r hr x hc ht n).inv
  let M := (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x))
  let jI : windowPage B P d ⟶ M.X n := invI
  let pp : (smallStrip B w s n).homology d ⟶ M.X n := g
  let pp' : (smallStrip B w s n).homology d ⟶ M.X n := g'
  have hpp : pp = pp' := hg
  have hm : e ≫ m = rawCohomology B w s n ≫ pageProjection B P d :=
    graphToPage_fac B w s hs₀ hs₁ n
  let raw := rawCohomology B w s n
  let π := pageProjection B P d
  have he : pp' = π ≫ jI := rfl
  have hm' : e ≫ m = raw ≫ π := hm
  have hr' : y ≫ raw = classAt hj z hz ≫ homologyMap f d := hraw
  change (y ≫ e) ≫ m ≫ jI = classAt hj z hz ≫ homologyMap f d ≫ pp
  calc
    (y ≫ e) ≫ m ≫ jI = y ≫ (e ≫ m) ≫ jI := by simp only [Category.assoc]
    _ = (y ≫ raw) ≫ (π ≫ jI) :=
      (congrArg (fun k => y ≫ k ≫ jI) hm').trans
        ((congrArg (fun k => y ≫ k) (Category.assoc raw π jI)).trans
          (Category.assoc y raw (π ≫ jI)).symm)
    _ = (y ≫ raw) ≫ pp' := congrArg (fun k => (y ≫ raw) ≫ k) he.symm
    _ = (y ≫ raw) ≫ pp := congrArg (fun k => (y ≫ raw) ≫ k) hpp.symm
    _ = classAt hj z hz ≫ homologyMap f d ≫ pp :=
      (congrArg (fun k => k ≫ pp) hr').trans (Category.assoc _ _ _)

end
set_option maxHeartbeats 2400000 in
theorem OMA.solution : type_of% @OMA.S_mo_479597.main := by
  intro A _ _ _ B
  constructor
  · intro p
    exact lift_chain_map (B.d p (p + 1))
  · intro r hr x
    let w := linearStrand r hr x
    suffices h : Nonempty (ConnectingPresentation
        (graphComplex B w 0 (by omega)) (graphComplex B w 1 (by omega))
        (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x))
        (targetStrand B hr x) (nextPageMaps B hr x)) by
      obtain ⟨P⟩ := h
      letI := P.qi
      exact lift_connecting P.exact P.i P.q P.eq
    have hc : ∀ n, w.col n + 0 = (strandPoint r x n).1 := by
      intro n
      simp [w, linearStrand, strandPoint]
    have hc' : ∀ n, w.col n + 1 = (strandPoint r (x + (1, -1)) n).1 := by
      intro n
      simp [w, linearStrand, strandPoint]
      ring
    have ht : ∀ n, w.degree n = (strandPoint r x n).1 + (strandPoint r x n).2 := by
      intro n
      simp [w, linearStrand, ColumnStrand.degree, strandPoint]
      ring
    have ht' : ∀ n, w.degree n =
        (strandPoint r (x + (1, -1)) n).1 + (strandPoint r (x + (1, -1)) n).2 := by
      intro n
      simp [w, linearStrand, ColumnStrand.degree, strandPoint]
      ring
    let p := graphPageMap B w 0 (by omega) (by omega) r hr x hc ht
    let q := graphPageMap B w 1 (by omega) (by omega) r hr (x + (1, -1)) hc' ht'
    letI : Epi p := graphPageMap_epi B w 0 (by omega) (by omega) r hr x hc ht
    have hp : ∀ n, ∀ (U : A) (z : U ⟶ rawCycles B w 0 n),
        z ≫ factorThruImage (graphMap B w 0 n) ≫ p.f n = 0 ↔ z ≫ rawToPage B w 0 n = 0 := by
      intro n U z
      let I := strandPageIso B w 0 r hr x hc ht n
      change z ≫ factorThruImage (graphMap B w 0 n) ≫ graphToPage B w 0 (by omega) (by omega) n ≫
        I.inv = 0 ↔ _
      rw [reassoc_of% (graphToPage_fac B w 0 (by omega) (by omega) n), ← Category.assoc]
      constructor
      · intro h
        apply (cancel_mono I.inv).mp
        rwa [zero_comp]
      · intro h
        rw [h, zero_comp]
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.ShortExact := by
      refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
      · exact ShortComplex.exact_of_f_is_kernel S (kernelIsKernel p)
      · change Mono (kernel.ι p)
        infer_instance
      · change Epi p
        infer_instance
    let i := graphKernelComparison B w p hp
    have hi : QuasiIso i := graphKernelComparison_quasiIso B w p hp
    refine ⟨⟨kernel p, kernel.ι p, p, kernel.condition p, hS, i, q, hi, ?_⟩⟩
    intro n
    letI : QuasiIso i := hi
    let X := strandPoint r x n
    let Y := strandPoint r (x + (1, -1)) (n + 1)
    let a := w.col n + 0
    let b := w.col (n + 1) + 1
    let c := w.col (n + 1 + 1) + 2
    let t := w.degree n
    let t' := w.degree (n + 1)
    let t'' := w.degree (n + 1 + 1)
    have htt : t + 1 = t' := w.degree_succ n
    have htt' : t' + 1 = t'' := w.degree_succ (n + 1)
    have ha : a = X.1 := hc n
    have hb : b = Y.1 := hc' (n + 1)
    have hb' : b = X.1 + (r + 1) := by
      dsimp [b, w, linearStrand, X, strandPoint]
      ring
    have hcY : c = Y.1 + (r + 1) := by
      dsimp [c, w, linearStrand, Y, strandPoint]
      ring
    have hxy : (pageShape (r + 1)).Rel X Y := by
      change X + (r + 1, 1 - (r + 1)) = Y
      ext <;> simp [X, Y, strandPoint] <;> ring
    have hab : a ≤ b := by omega
    have hu : b ≤ b + 1 := by omega
    have hv : b + 1 ≤ c := by omega
    let P : PageWindow := ⟨a - (r + 1) + 1, a, a + 1, b, by omega, by omega, by omega⟩
    let Q := differentialTarget P (b + 1) c hu hv
    let P₀ := strandPageWindow w 0 n
    let Q₀ := strandPageWindow w 1 (n + 1)
    have hp₀ : P₀.sup = X.1 + r := by
      change w.col (n + 1) + 0 = _
      rw [hc]
      simp [X, strandPoint, add_mul]
      ring
    have hp₁ : P₀.next = X.1 + 1 := by change a + 1 = _; rw [ha]
    have hp₂ : P₀.start = X.1 := ha
    have hp₃ : P₀.inf = X.1 - r + 1 := by
      change w.col (n - 1) + 0 + 1 = _
      rw [hc]
      simp [X, strandPoint, sub_mul]
      ring
    have hq₀ : Q₀.sup = Y.1 + r := by
      change w.col (n + 1 + 1) + 1 = _
      rw [hc']
      simp [Y, strandPoint, add_mul]
      ring
    have hq₁ : Q₀.next = Y.1 + 1 := by change b + 1 = _; rw [hb]
    have hq₂ : Q₀.start = Y.1 := hb
    have hq₃ : Q₀.inf = Y.1 - r + 1 := by
      change w.col (n + 1 - 1) + 1 + 1 = _
      rw [hc']
      simp [Y, strandPoint, sub_mul]
      ring
    have hP₀ : P.sup = X.1 + (r + 1) := hb'
    have hP₁ : P.next = X.1 + 1 := by change a + 1 = _; omega
    have hP₂ : P.start = X.1 := ha
    have hP₃ : P.inf = X.1 - (r + 1) + 1 := by change a - (r + 1) + 1 = _; omega
    have hQ₀ : Q.sup = Y.1 + (r + 1) := hcY
    have hQ₁ : Q.next = Y.1 + 1 := by change b + 1 = _; omega
    have hQ₂ : Q.start = Y.1 := hb
    have hQ₃ : Q.inf = Y.1 - (r + 1) + 1 := by change a + 1 = _; omega
    -- Use the two consecutive wide strips for the differential on the next page.
    let W := strip B a b
    let W' := strip B b c
    let U := W.cycles t
    let z : U ⟶ stripObj B a b t := W.iCycles t
    have hz : z ≫ W.d t t' = 0 := iCycles_d W t t'
    obtain ⟨yr, vr, hyr, hvr, hdiff, hvclosed⟩ := strong_raw B w n z hz
    let y := yr ≫ factorThruImage (graphMap B w 0 n)
    let v := vr ≫ factorThruImage (graphMap B w 1 (n + 1))
    have hy : y ≫ (graphComplex B w 0 (by omega)).d n (n + 1) =
      v ≫ i.f (n + 1) ≫ (kernel.ι p).f (n + 1) := by
      have hcomp : i.f (n + 1) ≫ (kernel.ι p).f (n + 1) =
          (graphInclBetween B w 0 1 (by omega) (by omega)).f (n + 1) :=
        graphKernelComparison_f B w p hp (n + 1)
      exact (Category.assoc yr (factorThruImage (graphMap B w 0 n)) _).trans
        (hdiff.trans ((Category.assoc vr (factorThruImage (graphMap B w 1 (n + 1))) _).symm.trans
          (congrArg (fun k => v ≫ k) hcomp.symm)))
    let K := (((columnSpectralSequence B).page r hr).restriction (strandEmbedding r x))
    let L := targetStrand B hr x
    let zp : U ⟶ K.X n := y ≫ p.f n
    let zq : U ⟶ L.X (n + 1) := v ≫ q.f (n + 1)
    have hzp : zp ≫ K.d n (n + 1) = 0 := by
      change (y ≫ p.f n) ≫ K.d n (n + 1) = 0
      rw [Category.assoc, p.comm, ← Category.assoc, hy]
      simp only [Category.assoc, kernelAt_condition B w p (n + 1), comp_zero]
    have hzq : zq ≫ L.d (n + 1) (n + 1 + 1) = 0 := by
      change (v ≫ q.f (n + 1)) ≫ L.d (n + 1) (n + 1 + 1) = 0
      rw [Category.assoc, q.comm, ← Category.assoc]
      exact (congrArg (fun k => k ≫ q.f (n + 1 + 1)) hvclosed).trans zero_comp
    let a₀ : U ⟶ W.homology t := classAt htt z hz
    let zext : U ⟶ stripObj B a c t := z ≫ stripDiag B a b a c t
    let zd : U ⟶ stripObj B b c t' := zext ≫ stripD B a c t t' ≫ stripDiag B a c b c t'
    have hzext : zext ≫ stripDiag B a c a b t = z := by
      change (z ≫ stripDiag B a b a c t) ≫ stripDiag B a c a b t = z
      have he := diag_comp B t (a := a) (b := b) (c := a) (d := c)
        (e := a) (f := b) (by omega)
      rw [Category.assoc, he, diag_id, comp_id]
    have hvr' : vr ≫ kernel.ι (rawConstraint B w 1 (n + 1)) = zd := by
      have h : vr ≫ kernel.ι (rawConstraint B w 1 (n + 1)) =
          z ≫ stripDiag B a b a c t ≫ stripD B a c t t' ≫ stripDiag B a c b c t' := hvr
      exact h.trans (Category.assoc z (stripDiag B a b a c t) _).symm
    have hzd : zd ≫ W'.d t' t'' = 0 := by
      letI := diag_mono B (c := c) hab t''
      have hleft : (zext ≫ stripD B a c t t') ≫ stripDiag B a c a b t' = 0 := by
        rw [Category.assoc, ← diag_square B le_rfl (hu.trans hv), ← Category.assoc, hzext]
        exact hz
      have hright : zd ≫ stripDiag B b c a c t' = zext ≫ stripD B a c t t' := by
        exact (congrArg (fun k => k ≫ stripDiag B b c a c t')
          (Category.assoc zext (stripD B a c t t') (stripDiag B a c b c t')).symm).trans
          ((Category.assoc (zext ≫ stripD B a c t t') (stripDiag B a c b c t') _).trans
            (takes_right B hab (hu.trans hv) (zext ≫ stripD B a c t t') hleft))
      change zd ≫ stripD B b c t' t'' = 0
      rw [← cancel_mono (stripDiag B b c a c t''), zero_comp, Category.assoc,
        ← diag_square B hab le_rfl, ← Category.assoc, hright, Category.assoc, stripD_sq, comp_zero]
    let a₁ : U ⟶ W'.homology t' := classAt htt' zd hzd
    let D : W.homology t ⟶ W'.homology t' :=
      (stripSequenceExact B hab (hu.trans hv)).δ t t' htt
    have hδ : a₀ ≫ D = a₁ := by
      have h := strip_δ_class B hab (hu.trans hv) htt htt' zext (by rw [hzext]; exact hz)
      have hclosed : (zext ≫ stripDiag B a c a b t) ≫ W.d t t' = 0 :=
        (congrArg (fun k : U ⟶ W.X t => k ≫ W.d t t') hzext).trans hz
      have hclass : classAt (K := W) htt (zext ≫ stripDiag B a c a b t) hclosed = a₀ :=
        classAt_congr htt hzext hclosed hz
      exact (congrArg (fun k => k ≫ D) hclass.symm).trans h
    have hcut₀ : yr ≫ kernel.ι (rawConstraint B w 0 n) ≫
        stripDiag B a (w.col (n + 1) + 2) a P₀.sup t =
        z ≫ stripDiag B a b a P₀.sup t := by
      have h : yr ≫ kernel.ι (rawConstraint B w 0 n) =
          z ≫ stripDiag B a b a (w.col (n + 1) + 2) t := hyr
      have hc₀ : b ≤ w.col (n + 1) + 2 := by dsimp [b]; omega
      have he := diag_comp B t (a := a) (b := b) (c := a) (d := w.col (n + 1) + 2)
        (e := a) (f := P₀.sup) (by omega)
      rw [← Category.assoc, h, Category.assoc, he]
    have hcut₁ : vr ≫ kernel.ι (rawConstraint B w 1 (n + 1)) ≫ stripDiag B b c b Q₀.sup t' =
        zd ≫ stripDiag B b c b Q₀.sup t' := by rw [← Category.assoc, hvr']
    have h₀ := graphPageMap_class B w 0 (by omega) (by omega) r hr x hc ht n b
      (show w.col (n + 1) + 0 ≤ b from by dsimp [b]; omega)
      (t - 1) t' (by omega) htt yr z hz hcut₀
    have h₁ := graphPageMap_class B w 1 (by omega) (by omega) r hr (x + (1, -1)) hc' ht'
      (n + 1) c (show w.col (n + 1 + 1) + 1 ≤ c from by dsimp [c]; omega)
      t t'' htt htt' vr zd hzd hcut₁
    have hclass₀ := strandClass_compare_windows B r hr x n P₀ P hp₀ hp₁ hp₂ hp₃
      hP₀ hP₁ hP₂ hP₃ (t - 1) t t' (ht n) (by omega) htt a₀ zp hzp h₀
    have hclass₁ := strandClass_compare_windows B r hr (x + (1, -1)) (n + 1) Q₀ Q
      hq₀ hq₁ hq₂ hq₃ hQ₀ hQ₁ hQ₂ hQ₃ t t' t'' (ht' (n + 1)) htt htt' a₁ zq hzq h₁
    let f := toPageAt B (r + 1) (by omega) X P hP₀ hP₁ hP₂ hP₃
      (t - 1) t t' (ht n) (by omega) htt
    let g := toPageAt B (r + 1) (by omega) Y Q hQ₀ hQ₁ hQ₂ hQ₃
      t t' t'' (ht' (n + 1)) htt htt'
    let d := ((columnSpectralSequence B).page (r + 1) (by omega)).d X Y
    have hfd : f ≫ d = D ≫ g := by
      exact (Category.assoc _ _ _).trans (pageProjectionAt_d B (r + 1) (by omega)
        X Y hxy P hP₀ hP₁ hP₂ hP₃ (b + 1) c hu hv hQ₀ hQ₁ hQ₂ hQ₃
        (t - 1) t t' t'' (ht n) (ht' (n + 1)) (by omega) htt htt')
    let I := strandComparison B hr x n
    let J := strandComparison B hr (x + (1, -1)) (n + 1)
    let k₀ : U ⟶ K.homology n := classAt rfl zp hzp
    let k₁ : U ⟶ L.homology (n + 1) := classAt rfl zq hzq
    have hk₀ : k₀ ≫ I.hom = a₀ ≫ f := hclass₀
    have hk₁ : k₁ ≫ J.hom = a₁ ≫ g := hclass₁
    have ha₀ : a₀ = W.homologyπ t := by
      have hzz : 𝟙 U ≫ W.iCycles t = z := Category.id_comp _
      exact (classAt_congr htt hzz _ hz).symm.trans
        ((classAt_of_cycles htt (𝟙 U)).trans (Category.id_comp _))
    haveI : Epi a₀ := by rw [ha₀]; infer_instance
    haveI : Epi f := by
      let π := pageProjectionAt B P (t - 1) t t' (by omega) htt
      have hπ : Epi π := pageProjectionAt_epi B P (t - 1) t t' (by omega) htt
      letI := hπ
      change Epi (π ≫ _)
      infer_instance
    haveI : Epi (k₀ ≫ I.hom) := by rw [hk₀]; infer_instance
    haveI : Epi k₀ := (epi_comp_iff_of_isIso k₀ I.hom).mp inferInstance
    let h := hS.δ n (n + 1) rfl ≫ inv (homologyMap i (n + 1)) ≫ homologyMap q (n + 1)
    have hk : k₀ ≫ h = k₁ := connecting_class_eq hS i q n y v hy hvclosed hzp
    let σ := (homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso
      (1 : ℤ) n (n + 1) (add_comm 1 n)
    let sh : (L⟦(1 : ℤ)⟧).homology n ⟶ L.homology (n + 1) := σ.hom.app L
    let si : L.homology (n + 1) ⟶ (L⟦(1 : ℤ)⟧).homology n := σ.inv.app L
    have hsh : si ≫ sh = 𝟙 _ := σ.inv_hom_id_app L
    change (I.hom ≫ d ≫ J.inv ≫ si) ≫ sh = h
    rw [Category.assoc, Category.assoc, Category.assoc, hsh, comp_id]
    apply (cancel_epi k₀).1
    apply (cancel_mono J.hom).1
    calc
      (k₀ ≫ I.hom ≫ d ≫ J.inv) ≫ J.hom = (k₀ ≫ I.hom) ≫ d := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = (a₀ ≫ f) ≫ d := congrArg (fun k => k ≫ d) hk₀
      _ = (a₀ ≫ D) ≫ g := (Category.assoc a₀ f d).trans
        ((congrArg (fun k => a₀ ≫ k) hfd).trans (Category.assoc a₀ D g).symm)
      _ = a₁ ≫ g := congrArg (fun k => k ≫ g) hδ
      _ = k₁ ≫ J.hom := hk₁.symm
      _ = (k₀ ≫ h) ≫ J.hom := congrArg (fun k => k ≫ J.hom) hk.symm
