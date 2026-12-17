import OMAStatements.S_mo_343904

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite

namespace OMA.Disp

def BZ : SSet.{0} where
  obj m := {c : Fin (m.unop.len+1) → Fin (m.unop.len+1) → ℤ // ∀ a b d, c a b + c b d = c a d}
  map f := TypeCat.ofHom fun c => ⟨fun a b => c.1 (f.unop.toOrderHom a) (f.unop.toOrderHom b),
    fun _ _ _ => c.2 _ _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma BZ_diag {m : SimplexCategoryᵒᵖ} (c : BZ.obj m) (a : Fin (m.unop.len+1)) : c.1 a a = 0 := by
  have := c.2 a a a; linarith

lemma BZ_anti {m : SimplexCategoryᵒᵖ} (c : BZ.obj m) (a b : Fin (m.unop.len+1)) :
    c.1 b a = - c.1 a b := by
  have := c.2 a b a; have := BZ_diag c a; linarith

section Fill
variable {n : ℕ} {i : Fin (n+2)} (σ₀ : (Λ[n + 1, i] : SSet.{0}) ⟶ BZ)

open Classical in
noncomputable def E (a b : Fin (n+2)) : ℤ :=
  if h : a ≤ b then
    (if h' : SSet.stdSimplex.edge (n+1) a b h ∈ (Λ[n+1,i]).obj (op ⦋1⦌) then
      (σ₀.app _ ⟨_, h'⟩).1 0 1 else 0) else 0

lemma val_eq (d : ℕ) (x : (Λ[n + 1, i] : SSet.{0}).obj (op ⦋d⦌)) (p q : Fin (d+1)) (hpq : p ≤ q) :
    (σ₀.app _ x).1 p q = E σ₀ (x.1 p) (x.1 q) := by
  have hm : x.1 p ≤ x.1 q := SSet.stdSimplex.monotone_apply x.1 hpq
  have key : (Λ[n+1,i] : SSet.{0}).map (SimplexCategory.mkOfLe p q hpq).op x =
      ⟨SSet.stdSimplex.edge (n+1) (x.1 p) (x.1 q) hm,
        by rw [← show ((Λ[n+1,i] : SSet.{0}).map (SimplexCategory.mkOfLe p q hpq).op x).1 =
          SSet.stdSimplex.edge (n+1) (x.1 p) (x.1 q) hm from
          SSet.stdSimplex.ext _ _ (fun k => by fin_cases k <;> rfl)]
           exact ((Λ[n+1,i] : SSet.{0}).map (SimplexCategory.mkOfLe p q hpq).op x).2⟩ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (fun k => by fin_cases k <;> rfl))
  have h1 : (σ₀.app _ x).1 p q = (BZ.map (SimplexCategory.mkOfLe p q hpq).op (σ₀.app _ x)).1 0 1 := rfl
  rw [h1, ← NatTrans.naturality_apply σ₀, key]
  unfold E
  rw [dif_pos hm, dif_pos]

lemma tri (u v w : Fin (n+2)) (h1 : u ≤ v) (h2 : v ≤ w) (j : Fin (n+2)) (hj : j ≠ i)
    (hu : j ≠ u) (hv : j ≠ v) (hw : j ≠ w) :
    E σ₀ u v + E σ₀ v w = E σ₀ u w := by
  have hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp u v w h1 h2) ∈
      (Λ[n+1,i] : (Δ[n+1] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨j, hj, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    · exact hu hk.symm
    · exact hv hk.symm
    · exact hw hk.symm
  have c := (σ₀.app _ ⟨_, hmem⟩).2 0 1 2
  have e1 : (σ₀.app _ ⟨_, hmem⟩).1 0 1 = E σ₀ u v := val_eq σ₀ 2 _ 0 1 (by decide)
  have e2 : (σ₀.app _ ⟨_, hmem⟩).1 1 2 = E σ₀ v w := val_eq σ₀ 2 _ 1 2 (by decide)
  have e3 : (σ₀.app _ ⟨_, hmem⟩).1 0 2 = E σ₀ u w := val_eq σ₀ 2 _ 0 2 (by decide)
  rw [← e1, ← e2, ← e3]
  exact c

noncomputable def gpot (a : Fin (n+2)) : ℤ := if i ≤ a then E σ₀ i a else - E σ₀ a i

noncomputable def fillMap : Δ[n+1] ⟶ BZ where
  app m := TypeCat.ofHom fun x => ⟨fun p q => gpot σ₀ (SSet.stdSimplex.asOrderHom x q) -
      gpot σ₀ (SSet.stdSimplex.asOrderHom x p), by intros; ring⟩
  naturality _ _ _ := rfl

lemma gpot_eq (a b : Fin (n+2)) (hab : a ≤ b) (j : Fin (n+2)) (hj : j ≠ i)
    (ha : j ≠ a) (hb : j ≠ b) : gpot σ₀ b - gpot σ₀ a = E σ₀ a b := by
  have h0 := tri σ₀ i i i le_rfl le_rfl j hj hj hj hj
  unfold gpot
  by_cases hia : i ≤ a
  · have := tri σ₀ i a b hia hab j hj hj ha hb
    rw [if_pos hia, if_pos (hia.trans hab)]; linarith
  · replace hia := not_le.1 hia
    by_cases hib : i ≤ b
    · have := tri σ₀ a i b hia.le hib j hj ha hj hb
      rw [if_neg (not_le.2 hia), if_pos hib]; linarith
    · replace hib := not_le.1 hib
      have := tri σ₀ a b i hab hib.le j hj ha hb hj
      rw [if_neg (not_le.2 hia), if_neg (not_le.2 hib)]; linarith

lemma fill_spec : Λ[n+1,i].ι ≫ fillMap σ₀ = σ₀ := by
  apply NatTrans.ext
  funext m
  induction m using Opposite.rec with
  | op m =>
  obtain ⟨d⟩ := m
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  funext p q
  obtain ⟨j, hj, hjr⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
  have key : ∀ p q : Fin (d+1), p ≤ q →
      gpot σ₀ (x.1 q) - gpot σ₀ (x.1 p) = (σ₀.app _ x).1 p q := by
    intro p q hpq
    rw [val_eq σ₀ d x p q hpq]
    exact gpot_eq σ₀ _ _ (SSet.stdSimplex.monotone_apply x.1 hpq) j hj
      (fun h => hjr ⟨p, h.symm⟩) (fun h => hjr ⟨q, h.symm⟩)
  change gpot σ₀ (x.1 q) - gpot σ₀ (x.1 p) = (σ₀.app _ x).1 p q
  rcases le_total p q with h | h
  · exact key p q h
  · rw [BZ_anti, ← key q p h]; ring

end Fill

open HomotopicalAlgebra SSet.modelCategoryQuillen in
lemma kan_of_fill (S : SSet.{0})
    (H : ∀ (n : ℕ) (i : Fin (n+2)) (σ₀ : (Λ[n + 1, i] : SSet) ⟶ S), ∃ σ : Δ[n + 1] ⟶ S, Λ[n + 1, i].ι ≫ σ = σ₀) :
    SSet.KanComplex S := by
  unfold SSet.KanComplex
  rw [HomotopicalAlgebra.isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, hn⟩ := hf
  cases hn with
  | mk i =>
    constructor
    intro u v sq
    obtain ⟨σ, hσ⟩ := H n i u
    exact ⟨⟨{ l := σ, fac_left := hσ, fac_right := Limits.terminal.hom_ext _ _ }⟩⟩

lemma BZ_kan : SSet.KanComplex BZ := kan_of_fill BZ (fun _ _ σ₀ => ⟨fillMap σ₀, fill_spec σ₀⟩)

def W {Y : SSet.{0}} (φ : Y ⟶ BZ) (y : Y _⦋1⦌) : ℤ := (φ.app _ y).1 0 1

lemma W_cocycle {Y : SSet.{0}} (φ : Y ⟶ BZ) (τ : Y _⦋2⦌) :
    W φ (Y.δ 2 τ) + W φ (Y.δ 0 τ) = W φ (Y.δ 1 τ) := by
  unfold W SimplicialObject.δ
  rw [NatTrans.naturality_apply φ, NatTrans.naturality_apply φ, NatTrans.naturality_apply φ]
  exact (φ.app _ τ).2 0 1 2

lemma Amap {A : SSet.{0}} (s : A _⦋1⦌) {k : SimplexCategory} (f : k ⟶ ⦋2⦌) (g : ⦋2⦌ ⟶ ⦋1⦌)
    (h : k ⟶ ⦋1⦌) (hfg : f ≫ g = h) : A.map f.op (A.map g.op s) = A.map h.op s := by
  rw [← Functor.map_comp_apply, ← op_comp, hfg]

lemma square (A : SSet.{0}) (φ : A ⊗ Δ[1] ⟶ BZ) (s : A _⦋1⦌) :
    W φ (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) -
      W φ (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) =
    W φ (A.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op s, SSet.stdSimplex.objEquiv.symm (𝟙 _)) -
      W φ (A.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op s, SSet.stdSimplex.objEquiv.symm (𝟙 _)) := by
  let τa : (A ⊗ Δ[1]) _⦋2⦌ := (A.map (SimplexCategory.σ 1).op s,
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
  let τb : (A ⊗ Δ[1]) _⦋2⦌ := (A.map (SimplexCategory.σ 0).op s,
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1))
  have ha := W_cocycle φ τa
  have hb := W_cocycle φ τb
  have a2 : (A ⊗ Δ[1]).δ 2 τa = (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
    apply Prod.ext
    · change A.map _ (A.map _ s) = s
      rw [Amap s _ _ (𝟙 _) (by ext x; fin_cases x <;> rfl)]; simp
    · exact SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have a0 : (A ⊗ Δ[1]).δ 0 τa = (A.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op s,
      SSet.stdSimplex.objEquiv.symm (𝟙 _)) := by
    apply Prod.ext
    · change A.map _ (A.map _ s) = _
      rw [Amap s _ _ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (by ext x; fin_cases x <;> rfl)]
    · exact SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have a1 : (A ⊗ Δ[1]).δ 1 τa = (s, SSet.stdSimplex.objEquiv.symm (𝟙 _)) := by
    apply Prod.ext
    · change A.map _ (A.map _ s) = s
      rw [Amap s _ _ (𝟙 _) (by ext x; fin_cases x <;> rfl)]; simp
    · exact SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have b2 : (A ⊗ Δ[1]).δ 2 τb = (A.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op s,
      SSet.stdSimplex.objEquiv.symm (𝟙 _)) := by
    apply Prod.ext
    · change A.map _ (A.map _ s) = _
      rw [Amap s _ _ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (by ext x; fin_cases x <;> rfl)]
    · exact SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have b0 : (A ⊗ Δ[1]).δ 0 τb = (s, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)) := by
    apply Prod.ext
    · change A.map _ (A.map _ s) = s
      rw [Amap s _ _ (𝟙 _) (by ext x; fin_cases x <;> rfl)]; simp
    · exact SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have b1 : (A ⊗ Δ[1]).δ 1 τb = (s, SSet.stdSimplex.objEquiv.symm (𝟙 _)) := by
    apply Prod.ext
    · change A.map _ (A.map _ s) = s
      rw [Amap s _ _ (𝟙 _) (by ext x; fin_cases x <;> rfl)]; simp
    · exact SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  rw [a2, a0, a1] at ha
  rw [b2, b0, b1] at hb
  linarith

abbrev JJ := WalkingParallelPair
open WalkingParallelPair WalkingParallelPairHom

noncomputable def XX : JJ ⥤ SSet.{0} := (Functor.const JJ).obj BZ

def Lmor : ((Over.map left).obj (Over.mk (𝟙 zero)) : Over one) ⟶ Over.mk (𝟙 one) :=
  Over.homMk left (by simp)
def Rmor : ((Over.map right).obj (Over.mk (𝟙 zero)) : Over one) ⟶ Over.mk (𝟙 one) :=
  Over.homMk right (by simp)

def Ls : (nerve (Over one)) _⦋1⦌ := ComposableArrows.mk₁ Lmor
def Rs : (nerve (Over one)) _⦋1⦌ := ComposableArrows.mk₁ Rmor
def Ps : (nerve (Over zero)) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 (Over.mk (𝟙 zero)))

lemma hom_ss1 (f g : (one : JJ) ⟶ one) : f = g := by
  change WalkingParallelPairHom one one at f g
  cases f; cases g; rfl

lemma hom_ss0 (f g : (zero : JJ) ⟶ zero) : f = g := by
  change WalkingParallelPairHom zero zero at f g
  cases f; cases g; rfl

lemma tgt_eq : (nerve (Over one)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op Ls =
    (nerve (Over one)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1).op Rs := by
  fapply CategoryTheory.Functor.ext
  · intro k; rfl
  · intro a b f
    apply Over.OverMorphism.ext
    exact hom_ss1 _ _

lemma srcL_eq : (nerve (Over one)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op Ls =
    (nerveMap (Over.map left)).app _ Ps := by
  fapply CategoryTheory.Functor.ext
  · intro k; fin_cases k <;> rfl
  · intro a b f
    apply Over.OverMorphism.ext
    exact hom_ss0 _ _

lemma srcR_eq : (nerve (Over one)).map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).op Rs =
    (nerveMap (Over.map right)).app _ Ps := by
  fapply CategoryTheory.Functor.ext
  · intro k; fin_cases k <;> rfl
  · intro a b f
    apply Over.OverMorphism.ext
    exact hom_ss0 _ _

def t0 : Δ[0] _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
def i1 : Δ[1] _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

noncomputable def inv (α : OMA.S_mo_343904.holimWeight JJ ⦋0⦌ ⟶ XX) : ℤ :=
  W (Y := nerve (Over one) ⊗ Δ[0]) (α.app one) (Ls, t0) -
    W (Y := nerve (Over one) ⊗ Δ[0]) (α.app one) (Rs, t0)

lemma vert_eq (e : OMA.S_mo_343904.holimWeight JJ ⦋1⦌ ⟶ XX) (s : (nerve (Over zero)) _⦋1⦌)
    (g : zero ⟶ one) :
    W (Y := nerve (Over one) ⊗ Δ[1]) (e.app one) ((nerveMap (Over.map g)).app _ s, i1) =
    W (Y := nerve (Over zero) ⊗ Δ[1]) (e.app zero) (s, i1) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (e.naturality g) (op ⦋1⦌))
    (show ((OMA.S_mo_343904.holimWeight JJ ⦋1⦌).obj zero) _⦋1⦌ from (s, i1))
  unfold W
  exact congrArg (fun c : BZ _⦋1⦌ => c.1 0 1) this

lemma inv_edge (e : OMA.S_mo_343904.holimWeight JJ ⦋1⦌ ⟶ XX) :
    inv (OMA.S_mo_343904.holimWeightMap (SimplexCategory.δ 1) ≫ e) =
      inv (OMA.S_mo_343904.holimWeightMap (SimplexCategory.δ 0) ≫ e) := by
  have hc0 : (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 1)).app (op ⦋1⦌) t0 =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) :=
    SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have hc1 : (SSet.stdSimplex.map (SimplexCategory.δ (n := 0) 0)).app (op ⦋1⦌) t0 =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :=
    SSet.stdSimplex.objEquiv.injective (by ext x; fin_cases x <;> rfl)
  have k : ∀ (f : ⦋0⦌ ⟶ ⦋1⦌) (s : (nerve (Over one)) _⦋1⦌),
      W (Y := nerve (Over one) ⊗ Δ[0])
        ((OMA.S_mo_343904.holimWeightMap f ≫ e).app one) (s, t0) =
      W (Y := nerve (Over one) ⊗ Δ[1]) (e.app one) (s, (SSet.stdSimplex.map f).app _ t0) :=
    fun _ _ => rfl
  unfold inv
  rw [k, k, k, k, hc0, hc1]
  have sqL := square (nerve (Over one)) (e.app one) Ls
  have sqR := square (nerve (Over one)) (e.app one) Rs
  rw [tgt_eq] at sqL
  rw [srcL_eq] at sqL
  rw [srcR_eq] at sqR
  have vL := vert_eq e Ps left
  have vR := vert_eq e Ps right
  unfold i1 at vL vR
  rw [vL] at sqL
  rw [vR] at sqR
  linarith

lemma inv_edge' {α₀ α₁ : (OMA.S_mo_343904.holim XX) _⦋0⦌}
    (e : (OMA.S_mo_343904.holim XX).Edge α₀ α₁) : inv α₀ = inv α₁ := by
  have h1 := congrArg (fun a : (OMA.S_mo_343904.holim XX) _⦋0⦌ => inv a) e.src_eq
  have h2 := congrArg (fun a : (OMA.S_mo_343904.holim XX) _⦋0⦌ => inv a) e.tgt_eq
  exact h1.symm.trans ((inv_edge e.edge).trans h2)

noncomputable def invπ : SSet.π₀ (OMA.S_mo_343904.holim XX) → ℤ :=
  SSet.π₀.lift (fun α => inv α) (fun _ _ e => inv_edge' e)

def hR {a b : JJ} (f : WalkingParallelPairHom a b) : ℤ :=
  match f with
  | WalkingParallelPairHom.right => 1
  | WalkingParallelPairHom.left => 0
  | WalkingParallelPairHom.id _ => 0

lemma hR_diff {j j' : JJ} (g : j ⟶ j') {a b : JJ} (u : a ⟶ j) (v : b ⟶ j) :
    hR (v ≫ g) - hR (u ≫ g) = hR v - hR u := by
  change WalkingParallelPairHom j j' at g
  change WalkingParallelPairHom a j at u
  change WalkingParallelPairHom b j at v
  cases g <;> cases u <;> cases v <;> rfl

noncomputable def potMap (c : ℤ) (j : JJ) : nerve (Over j) ⊗ Δ[0] ⟶ BZ where
  app m := TypeCat.ofHom fun st => ⟨fun p q => c * hR (st.1.obj q).hom - c * hR (st.1.obj p).hom,
    by intros; ring⟩
  naturality _ _ _ := rfl

noncomputable def vtx (c : ℤ) : OMA.S_mo_343904.holimWeight JJ ⦋0⦌ ⟶ XX where
  app j := potMap c j
  naturality j j' g := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨s, t⟩
    apply Subtype.ext
    funext p q
    change c * hR ((s.obj q).hom ≫ g) - c * hR ((s.obj p).hom ≫ g) =
      c * hR (s.obj q).hom - c * hR (s.obj p).hom
    have := hR_diff g (s.obj p).hom (s.obj q).hom
    rw [← mul_sub, ← mul_sub, this]

lemma inv_vtx (c : ℤ) : inv (vtx c) = c := by
  change (c * hR (𝟙 one) - c * hR (𝟙 zero ≫ left)) - (c * hR (𝟙 one) - c * hR (𝟙 zero ≫ right)) = c
  change (c * 0 - c * 0) - (c * 0 - c * 1) = c
  ring

instance : Subsingleton (SSet.π₀ BZ) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective x
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective y
  congr 1
  apply Subtype.ext
  funext p q
  fin_cases p; fin_cases q
  rw [BZ_diag, BZ_diag]

end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343904.main) := by
  intro h
  have hinj := (h OMA.Disp.JJ OMA.Disp.XX (fun _ => OMA.Disp.BZ_kan)).1
  have heq : SSet.π₀.mk (X := OMA.S_mo_343904.holim OMA.Disp.XX) (OMA.Disp.vtx 0) =
      SSet.π₀.mk (OMA.Disp.vtx 1) := by
    apply hinj
    apply Limits.Types.limit_ext
    intro j
    exact Subsingleton.elim (α := SSet.π₀ OMA.Disp.BZ) _ _
  have := congrArg OMA.Disp.invπ heq
  change OMA.Disp.inv (OMA.Disp.vtx 0) = OMA.Disp.inv (OMA.Disp.vtx 1) at this
  rw [OMA.Disp.inv_vtx, OMA.Disp.inv_vtx] at this
  exact absurd this (by decide)
