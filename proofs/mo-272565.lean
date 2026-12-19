import OMAStatements.S_mo_272565
open OMA.S_mo_272565
open CategoryTheory
open scoped Matrix
universe u
namespace OMA.P_mo_272565
abbrev K := ULift.{u} (ZMod 2)
abbrev A := Matrix (Fin 2) (Fin 2) K.{u}
abbrev V := Fin 2 → K.{u}
def piece {I : Type} {X : Type u} [AddCommGroup X] [Module K.{u} X]
    (e : X ≃ₗ[K.{u}] (I → K.{u})) (w : I → ℤ) (p : ℤ) : Submodule K.{u} X where
  carrier := {x | ∀ i, w i ≠ p → e x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]
lemma grading {I : Type} {X : Type u} [Fintype I] [AddCommGroup X] [Module K.{u} X]
    (e : X ≃ₗ[K.{u}] (I → K.{u})) (w : I → ℤ) : DirectSum.IsInternal (piece e w) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro p
    rw [Submodule.disjoint_def]
    intro x hx hy
    apply e.injective
    funext i
    rw [map_zero, Pi.zero_apply]
    by_cases hi : w i = p
    · have hle : (⨆ (j) (_ : j ≠ p), piece e w j) ≤
          LinearMap.ker ((LinearMap.proj i).comp e.toLinearMap) := by
        refine iSup_le fun j => iSup_le fun hj y hy' => ?_
        exact hy' i (hi.trans_ne hj.symm)
      exact hle hy
    · exact hx i hi
  · apply top_unique
    intro x _
    have h : x = ∑ i, e.symm (Pi.single i (e x i)) := by
      apply e.injective
      ext j
      simp [Pi.single_apply, Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun i _ => (le_iSup (piece e w) (w i)) (by
      intro j hj
      simp [Pi.single_apply, show i ≠ j from fun h => hj (h ▸ rfl)])
def me : A.{u} ≃ₗ[K.{u}] ((Σ _ : Fin 2, Fin 2) → K.{u}) :=
  (LinearEquiv.piCurry K.{u} (fun (_ : Fin 2) (_ : Fin 2) => K.{u})).symm
def mw (i : Σ _ : Fin 2, Fin 2) : ℤ := (i.1.val : ℤ) - i.2.val
def vw (i : Fin 2) : ℤ := -(i.val : ℤ)
abbrev ap := piece me mw
abbrev vp := piece (LinearEquiv.refl K.{u} V.{u}) vw
def E : A.{u} := fun i j => if i = 1 ∧ j = 0 then 1 else 0
def H : A.{u} := fun i j => if i = 0 ∧ j = 1 then 1 else 0
def P : A.{u} := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def v : V.{u} := fun i => if i = 0 then 1 else 0
lemma eg : E.{u} ∈ ap 1 := by
  rintro ⟨i,j⟩ h
  change (if i = 1 ∧ j = 0 then (1 : K.{u}) else 0) = 0
  split <;> simp_all [mw]
lemma hg : H.{u} ∈ ap (-1) := by
  rintro ⟨i,j⟩ h
  change (if i = 0 ∧ j = 1 then (1 : K.{u}) else 0) = 0
  split <;> simp_all [mw]
lemma mulg {p q : ℤ} {a b : A.{u}} (ha : a ∈ ap p) (hb : b ∈ ap q) :
    a * b ∈ ap (p + q) := by
  rintro ⟨i,j⟩ h
  change (a*b) i j = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : mw ⟨i,k⟩ = p
  · rw [show b k j = 0 from hb ⟨k,j⟩ (by intro hh; simp [mw] at hk hh h; omega), mul_zero]
  · rw [show a i k = 0 from ha ⟨i,k⟩ hk, zero_mul]
lemma actg {p q : ℤ} {x : V.{u}} {a : A.{u}} (hx : x ∈ vp p) (ha : a ∈ ap q) :
    x ᵥ* a ∈ vp (p + q) := by
  intro j h
  change (x ᵥ* a) j = 0
  rw [Matrix.vecMul, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : vw i = p
  · rw [show a i j = 0 from ha ⟨i,j⟩ (by intro hh; simp [mw,vw] at hi hh h; omega), mul_zero]
  · rw [show x i = 0 from hx i hi, zero_mul]
lemma sg {X : Type u} [AddCommGroup X] [Module K.{u} X] (p : ℤ) (x : X) : sign p • x = x := by
  rw [← Int.cast_smul_eq_zsmul K.{u}]
  rcases Int.even_or_odd p with h | h
  · simp [sign, Int.negOnePow_even _ h]
  · simp [sign, Int.negOnePow_odd _ h, show (-1 : K.{u}) = 1 by decide]
def ad : A.{u} →ₗ[K.{u}] A.{u} := LinearMap.mulLeft K.{u} E + LinearMap.mulRight K.{u} E
def vd : V.{u} →ₗ[K.{u}] V.{u} := (Matrix.vecMulBilin K.{u} K.{u}).flip E
set_option maxHeartbeats 4000000 in
lemma adsq : ∀ a : A.{u}, ad (ad a) = 0 := by decide
lemma vdsq : ∀ x : V.{u}, vd (vd x) = 0 := by decide
set_option maxHeartbeats 4000000 in
lemma adLeib : ∀ a b : A.{u}, ad (a*b) = ad a * b + a * ad b := by decide
set_option maxHeartbeats 4000000 in
lemma vdLeib : ∀ (x : V.{u}) (a : A.{u}), vd (x ᵥ* a) = vd x ᵥ* a + x ᵥ* ad a := by decide
set_option maxHeartbeats 4000000 in
lemma contract : ∀ a : A.{u}, ad (H*a) + H*ad a = a := by decide
abbrev AC : GradedComplex K.{u} where
  V := ModuleCat.of K.{u} A.{u}
  piece := ap
  grading := grading me mw
  d := ad
  d_grade {p x} hx := by
    change E*x + x*E ∈ ap (p+1)
    exact Submodule.add_mem _ (by simpa [add_comm] using mulg eg hx) (mulg hx eg)
  d_squared := adsq
abbrev VC : GradedComplex K.{u} where
  V := ModuleCat.of K.{u} V.{u}
  piece := vp
  grading := grading _ vw
  d := vd
  d_grade hx := actg hx eg
  d_squared := vdsq
abbrev ZC : GradedComplex K.{u} where
  V := ModuleCat.of K.{u} (Fin 0 → K.{u})
  piece := piece (LinearEquiv.refl K.{u} _) (fun i => Fin.elim0 i)
  grading := grading _ _
  d := 0
  d_grade := by intro p x hx i; exact Fin.elim0 i
  d_squared := by simp
lemma zeroV (x : ZC.V) : x = 0 := by funext i; exact Fin.elim0 i
instance : Subsingleton ZC.V := ⟨fun x y => (zeroV x).trans (zeroV y).symm⟩
abbrev C : DgCat K.{u} where
  Obj := ULift.{u} Unit
  hom _ _ := AC
  id _ := (1 : A.{u})
  comp := LinearMap.mul K.{u} A.{u}
  id_grade := by
    rintro a ⟨i,j⟩ h
    change (1 : A.{u}) i j = 0
    apply Matrix.one_apply_ne
    intro h'; subst j; exact h (by simp [mw])
  d_id := by intro a; change ad 1 = 0; decide
  comp_grade := mulg
  comp_id := by intro a b f; exact mul_one (f : A.{u})
  id_comp := by intro a b f; exact one_mul (f : A.{u})
  assoc := by intro a b c e f g h; exact mul_assoc (f : A.{u}) (g : A.{u}) (h : A.{u})
  leibniz := by intro a b c p f g hf; rw [sg]; exact adLeib f g
abbrev D : DgCat K.{u} where
  Obj := ULift.{u} Unit
  hom _ _ := ZC
  id _ := 0
  comp := 0
  id_grade := fun _ => Submodule.zero_mem _
  d_id := by simp
  comp_grade := by intros; exact Submodule.zero_mem _
  comp_id := by intros; exact Subsingleton.elim (α := ZC.V) _ _
  id_comp := by intros; exact Subsingleton.elim (α := ZC.V) _ _
  assoc := by intros; exact Subsingleton.elim (α := ZC.V) _ _
  leibniz := by intros; exact Subsingleton.elim (α := ZC.V) _ _
abbrev F : DgFunctor C D where
  obj := id
  hom _ _ := ⟨0, by intros; exact Submodule.zero_mem _, by simp⟩
  map_id := by intros; exact Subsingleton.elim (α := ZC.V) _ _
  map_comp := by intros; exact Subsingleton.elim (α := ZC.V) _ _
abbrev M : DgModule C where
  val _ := VC
  act := Matrix.vecMulBilin K.{u} K.{u}
  act_grade := actg
  act_id := by intro a x; exact Matrix.vecMul_one (x : V.{u})
  act_assoc := by intro a b c x f g; exact Matrix.vecMul_vecMul (x : V.{u}) (f : A.{u}) (g : A.{u})
  leibniz := by intro a b p x f hx; rw [sg]; exact vdLeib x f
abbrev N : DgModule D where
  val _ := ZC
  act := 0
  act_grade := by intros; exact Submodule.zero_mem _
  act_id := by intros; exact Subsingleton.elim (α := ZC.V) _ _
  act_assoc := by intros; exact Subsingleton.elim (α := ZC.V) _ _
  leibniz := by intros; exact Subsingleton.elim (α := ZC.V) _ _
abbrev eta : UnitMap F M N where
  lin _ := 0
  grade := by intros; exact Submodule.zero_mem _
  act := by intros; exact Subsingleton.elim (α := ZC.V) _ _
lemma ind : IsInduction F M N eta := by
  constructor
  · intro a x; exact Subsingleton.elim (α := ZC.V) _ _
  · intro d W b
    refine ⟨⟨0, by intros; exact Submodule.zero_mem _⟩, ?_, ?_⟩
    · intro a x g
      rw [zeroV g]
      exact (map_zero _).symm
    · intro l hl
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      rw [zeroV x]
      exact l.val.map_zero
lemma ac_exact_succ (n : ℤ) : AC.{u}.cochain.ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' AC.cochain n (n+1) (n+1+1) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  change ∀ x : AC.{u}.piece (n+1), (AC.cochain.d (n+1) (n+1+1)) x = 0 →
    ∃ y : AC.{u}.piece n, (AC.cochain.d n (n+1)) y = x
  unfold GradedComplex.cochain
  simp only [CochainComplex.of_d]
  intro x hx
  have hx' : ad (x.val : A.{u}) = 0 := congrArg Subtype.val hx
  have hgrade : H * (x.val : A.{u}) ∈ ap n := by
    have hh := mulg hg x.property
    rwa [show -1 + (n+1) = n by omega] at hh
  refine ⟨⟨H * (x.val : A.{u}), hgrade⟩, ?_⟩
  apply Subtype.ext
  have h := contract (x.val : A.{u})
  simpa [hx'] using h
lemma ac_exact (n : ℤ) : AC.cochain.ExactAt n := by
  simpa using ac_exact_succ (n-1)
lemma zc_exact (n : ℤ) : ZC.cochain.ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' ZC.cochain (n-1) n (n+1) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  refine ⟨0, ?_⟩
  apply Subtype.ext
  exact Subsingleton.elim (α := ZC.V) _ _
abbrev ident : ModuleHom M M 0 where
  lin _ := LinearMap.id
  grade := by intros; simpa
  act := by intros; rfl
lemma vgrade : v ∈ vp 0 := by
  intro i hi
  fin_cases i <;> simp_all [vw,v]
lemma vd_v : vd v = 0 := by decide
lemma vP : v ᵥ* P = v := by decide
lemma kill (x : V.{u}) (hx : x ∈ vp (-1)) : x ᵥ* P = 0 := by
  have h : x 0 = 0 := hx 0 (by decide)
  exact (by decide : ∀ y : V.{u}, y 0 = 0 → y ᵥ* P = 0) x h
end OMA.P_mo_272565
open OMA.P_mo_272565
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272565.main) := by
  intro h
  have hi := h.1 _ C D F (fun _ _ _ => Subsingleton.elim _ _) (by
    intro a b
    constructor
    intro n
    exact (quasiIsoAt_iff_exactAt _ _ (ac_exact n)).2 (zc_exact n))
  have hh := (hi M M N eta ind 0).1 ident (by intro a x; change vd x - sign 0 • vd x = 0; rw [sg, sub_self]) (by
    refine ⟨⟨fun _ => 0, by intros; exact Submodule.zero_mem _, by intros; exact Subsingleton.elim (α := ZC.V) _ _⟩, ?_⟩
    intros; apply Subsingleton.elim)
  obtain ⟨g,hg'⟩ := hh
  have hx : g.lin ⟨()⟩ v ∈ vp (-1) := by
    have hh := g.grade (a := ⟨()⟩) vgrade
    convert hh using 1 <;> norm_num
  have ha := g.act (a := ⟨()⟩) (b := ⟨()⟩) v P
  change g.lin ⟨()⟩ (v ᵥ* P) = (g.lin ⟨()⟩ v) ᵥ* P at ha
  rw [vP, kill _ hx] at ha
  have hb := hg' ⟨()⟩ v
  change vd (g.lin ⟨()⟩ v) - sign (0-1) • g.lin ⟨()⟩ (vd v) = v at hb
  rw [ha, vd_v, map_zero, map_zero, smul_zero, sub_zero] at hb
  exact (by decide : (0 : V) ≠ v) hb
