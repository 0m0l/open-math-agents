import OMAStatements.S_mo_254524

open OMA.S_mo_254524
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.MonoidalCategory Opposite

namespace OMA.P_mo_254524

universe w v u t
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem cochain (R : Type t) [Ring R] [Linear R C] {X Y : C}
    (P : ProjectiveResolution X) : CochainCoend R P Y := by
  unfold CochainCoend
  dsimp only
  intro Z F
  let H := (linearYoneda R C).obj Y
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨{ f := fun i => F i _ (𝟙 _), comm' := ?_ }, ?_, ?_⟩
    · intro i j _
      change F i _ (𝟙 _) ≫ Z.d i j = H.map (P.complex.d j i).op ≫ F j _ (𝟙 _)
      rw [hd, hf]
      simp
    · intro i A f
      simpa using hf i _ A (𝟙 _) f
    · intro e he
      ext i : 1
      let ei : H.obj (op (P.complex.X i)) ⟶ Z.X i := e.f i
      have hi : H.map (𝟙 (op (P.complex.X i))) ≫ ei = F i _ (𝟙 _) := he i _ (𝟙 _)
      rw [H.map_id, Category.id_comp] at hi
      exact hi
  · rintro ⟨e, he, _⟩
    constructor
    · intro i A B f g
      rw [← he i A f, ← he i B (f ≫ g)]
      let ei : H.obj (op (P.complex.X i)) ⟶ Z.X i := e.f i
      exact (Category.assoc (H.map g.op) (H.map f.op) ei).symm.trans
        (congrArg (fun x => x ≫ ei) (H.map_comp g.op f.op).symm)
    · intro i j A f
      rw [← he i A f, ← he j A (P.complex.d j i ≫ f)]
      let d := (P.complex.d j i).op
      let ei : H.obj (op (P.complex.X i)) ⟶ Z.X i := e.f i
      let ej : H.obj (op (P.complex.X j)) ⟶ Z.X j := e.f j
      have hd : H.map d ≫ ej = ei ≫ Z.d i j := (e.comm i j).symm
      calc
        (H.map f.op ≫ ei) ≫ Z.d i j = H.map f.op ≫ (ei ≫ Z.d i j) := Category.assoc _ _ _
        _ = H.map f.op ≫ (H.map d ≫ ej) := congrArg (fun x => H.map f.op ≫ x) hd.symm
        _ = (H.map f.op ≫ H.map d) ≫ ej := (Category.assoc _ _ _).symm
        _ = H.map (f.op ≫ d) ≫ ej := congrArg (fun x => x ≫ ej) (H.map_comp f.op d).symm

theorem chain [MonoidalCategory C] [MonoidalPreadditive C] (X : C) {Y : C}
    (P : ProjectiveResolution Y) : ChainCoend X P := by
  unfold ChainCoend
  dsimp only
  intro Z F
  let T := (tensoringLeft C).obj X
  constructor
  · rintro ⟨hf, hd⟩
    refine ⟨{ f := fun i => F i _ (𝟙 _), comm' := ?_ }, ?_, ?_⟩
    · intro i j _
      change F i _ (𝟙 _) ≫ Z.d i j = T.map (P.complex.d i j) ≫ F j _ (𝟙 _)
      rw [hd, hf]
      simp
    · intro i A f
      simpa using hf i A _ f (𝟙 _)
    · intro e he
      ext i : 1
      let ei : T.obj (P.complex.X i) ⟶ Z.X i := e.f i
      have hi : T.map (𝟙 (P.complex.X i)) ≫ ei = F i _ (𝟙 _) := he i _ (𝟙 _)
      rw [T.map_id, Category.id_comp] at hi
      exact hi
  · rintro ⟨e, he, _⟩
    constructor
    · intro i A B g f
      rw [← he i B f, ← he i A (g ≫ f)]
      let ei : T.obj (P.complex.X i) ⟶ Z.X i := e.f i
      exact (Category.assoc (T.map g) (T.map f) ei).symm.trans
        (congrArg (fun x => x ≫ ei) (T.map_comp g f).symm)
    · intro i j A f
      rw [← he i A f, ← he j A (f ≫ P.complex.d i j)]
      let d := P.complex.d i j
      let ei : T.obj (P.complex.X i) ⟶ Z.X i := e.f i
      let ej : T.obj (P.complex.X j) ⟶ Z.X j := e.f j
      have hd : T.map d ≫ ej = ei ≫ Z.d i j := (e.comm i j).symm
      calc
        (T.map f ≫ ei) ≫ Z.d i j = T.map f ≫ (ei ≫ Z.d i j) := Category.assoc _ _ _
        _ = T.map f ≫ (T.map d ≫ ej) := congrArg (fun x => T.map f ≫ x) hd.symm
        _ = (T.map f ≫ T.map d) ≫ ej := (Category.assoc _ _ _).symm
        _ = T.map (f ≫ d) ≫ ej := congrArg (fun x => x ≫ ej) (T.map_comp f d).symm

variable [HasExt.{w} C] {X Y : C}

open HomologicalComplex DerivedCategory in
theorem cover {n : ℕ} (e : Ext X Y (n+1)) :
    ∃ (E : C) (f : E ⟶ X), Epi f ∧ (Ext.mk₀ f).comp e (zero_add _) = 0 := by
  letI := HasDerivedCategory.standard C
  let h := ((singleFunctors C).shiftIso (n+1) (-(n+1)) 0 (by omega)).hom.app Y
  obtain ⟨K, hK, s, hs, g, hg⟩ := right_fac_of_isStrictlyLE (e.hom ≫ h)
    (X := (CochainComplex.singleFunctor C 0).obj X)
    (Y := (CochainComplex.singleFunctor C (-(n+1))).obj Y) 0
  change K ⟶ (single C (ComplexShape.up ℤ) 0).obj X at s
  have hqs : QuasiIso s := (isIso_Q_map_iff_quasiIso C s).mp hs
  let d := K.iCyclesIso 0 1 (by simp)
    ((K.isZero_of_isStrictlyLE 0 1 (by simp)).eq_of_tgt _ _)
  let f := d.inv ≫ K.homologyπ 0 ≫ homologyMap s 0 ≫ (singleObjHomologySelfIso _ _ _).hom
  have hf : s.f 0 = f ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv := by
    rw [← cancel_epi d.hom]
    dsimp [f, d]
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      homologyπ_naturality_assoc]
    try dsimp [CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    rw [homologyπ_singleObjHomologySelfIso_hom_assoc,
      ← singleObjCyclesSelfIso_inv_iCycles, Iso.hom_inv_id_assoc]
    exact (cyclesMap_i s 0).symm
  haveI : IsIso (homologyMap s 0) := (quasiIsoAt_iff_isIso_homologyMap s 0).mp inferInstance
  have h₁ : Epi d.inv := inferInstance
  have h₂ : Epi (K.homologyπ 0) := inferInstance
  have h₃ : Epi (homologyMap s 0) := inferInstance
  have h₄ : Epi (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X).hom := inferInstance
  refine ⟨K.X 0, f, epi_comp' h₁ (epi_comp' h₂ (epi_comp' h₃ h₄)), ?_⟩
  let j := mkHomFromSingle (𝟙 (K.X 0)) (j := 0) (fun k hk =>
    (K.isZero_of_isStrictlyLE 0 k (by change 0 + 1 = k at hk; omega)).eq_of_tgt _ _)
  have hj : j ≫ s = (single C (ComplexShape.up ℤ) 0).map f := by
    apply from_single_hom_ext
    change _ = ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).map f).f 0
    rw [comp_f, single_map_f_self, show j.f 0 = _ from mkHomFromSingle_f _ _, hf]
    simp only [Category.comp_id, Category.id_comp, Category.assoc] <;> rfl
  have hz : j ≫ g = 0 := by
    apply from_single_hom_ext
    apply (((CochainComplex.singleFunctor C (-(n+1))).obj Y).isZero_of_isStrictlyLE
      (-(n+1)) 0 (by omega)).eq_of_tgt
  apply Ext.homEquiv.injective
  simp only [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.zero_hom]
  rw [← cancel_mono h, Limits.zero_comp, Category.assoc]
  refine (congrArg (fun g => (DerivedCategory.singleFunctor C 0).map f ≫ g) hg).trans ?_
  have hh : Q.map ((single C (ComplexShape.up ℤ) 0).map f) = Q.map j ≫ Q.map s :=
    (Q.congr_map hj.symm).trans (Q.map_comp j s)
  have hh0 : (Q.map j ≫ Q.map s) ≫ inv (Q.map s) ≫ Q.map g = 0 := by
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Q.map_comp, hz, Q.map_zero]
  exact (congrArg (fun l => l ≫ inv (Q.map s) ≫ Q.map g) hh).trans hh0

theorem push_pull {A B : C} {p q r : ℕ} (a : Ext X A p) (f : A ⟶ B)
    (b : Ext B Y q) (h : p+q=r) :
    (a.comp (Ext.mk₀ f) (add_zero _)).comp b h =
      a.comp ((Ext.mk₀ f).comp b (zero_add _)) h :=
  Ext.comp_assoc_of_second_deg_zero a _ b h

theorem pull_assoc {K A : C} {p q r : ℕ} (f : K ⟶ X) (a : Ext X A p)
    (b : Ext A Y q) (h : p+q=r) :
    ((Ext.mk₀ f).comp a (zero_add _)).comp b h =
      (Ext.mk₀ f).comp (a.comp b h) (zero_add _) :=
  Ext.comp_assoc _ a b (zero_add _) h (by omega)

set_option maxHeartbeats 1000000 in
theorem cover_family {J : Type} [Fintype J] {A : J → C} {n : ℕ}
    (a : ∀ i, Ext X (A i) (n+1)) :
    ∃ (E : C) (f : E ⟶ X), Epi f ∧
      ∀ i, (Ext.mk₀ f).comp (a i) (zero_add _) = 0 := by
  classical
  letI := Abelian.hasFiniteBiproducts (C := C)
  let eqv := Ext.addEquivBiproduct X (biproduct.isBilimit A) (n+1)
  let c := eqv.symm a
  have hc (i : J) : c.comp (Ext.mk₀ (biproduct.π A i)) (add_zero _) = a i :=
    congrFun (eqv.apply_symm_apply a) i
  obtain ⟨E, f, hf, h⟩ := cover c
  refine ⟨E, f, hf, fun i => ?_⟩
  rw [← hc i, ← pull_assoc, h, Ext.zero_comp]

set_option maxHeartbeats 2000000 in
theorem refinement (X Y : C) (p q : ℕ) : Refinement X Y p (q+1) := by
  induction p generalizing X with
  | zero =>
    intro s e A a b hab
    have hb (n m : ℕ) (h : 0+n=m) :
        Function.Bijective (fun b : Ext X Y n => (Ext.mk₀ (𝟙 X)).comp b h) := by
      obtain rfl : n=m := by omega
      constructor
      · intro x y hxy
        exact (Ext.mk₀_id_comp x).symm.trans (hxy.trans (Ext.mk₀_id_comp y))
      · intro x
        exact ⟨x, Ext.mk₀_id_comp x⟩
    have h := hb (q+1) (0+(q+1)) rfl
    obtain ⟨w, hw⟩ := h.2 e
    refine ⟨X, Ext.mk₀ (𝟙 X), w, hw, fun i => ⟨Ext.homEquiv₀ (a i), by simp, ?_⟩⟩
    apply h.1
    dsimp only
    rw [← push_pull, Ext.mk₀_id_comp, Ext.mk₀_homEquiv₀_apply, hab i]
    exact hw.symm
  | succ p ih =>
    intro s e A a b hab
    let r := p + (q+1)
    have he : ∃ (E : C) (f : E ⟶ X), Epi f ∧
        ((Ext.mk₀ f).comp e (zero_add _) = 0) ∧
        ∀ i, (Ext.mk₀ f).comp (a i) (zero_add _) = 0 := by
      obtain ⟨E, f, hf, ha⟩ := cover_family a
      let e₁ := (Ext.mk₀ f).comp e (zero_add _)
      obtain ⟨E', f', hf', he'⟩ := cover e₁
      refine ⟨E', f' ≫ f, inferInstance, ?_, ?_⟩
      · simpa [e₁] using he'
      · intro i
        rw [← Ext.mk₀_comp_mk₀_assoc, ha i, Ext.comp_zero]
    obtain ⟨E, f, hf, he, ha⟩ := he
    let S := ShortComplex.mk _ _ (kernel.condition f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel f }
    let δ := hS.extClass
    obtain ⟨e', he'⟩ := Ext.contravariant_sequence_exact₃ hS Y e he
      (n₀ := r) (by dsimp [r]; omega)
    choose a' ha' using fun i => Ext.contravariant_sequence_exact₃ hS (A i) (a i) (ha i)
      (n₀ := p) (by omega)
    have hr : 1+r = (p+1)+(q+1) := by dsimp [r]; omega
    have hd i : ∃ d : Ext S.X₂ Y r, (Ext.mk₀ S.f).comp d (zero_add _) =
        (a' i).comp (b i) rfl - e' := by
      apply Ext.contravariant_sequence_exact₁ hS Y _ (n₁ := (p+1)+(q+1)) (by dsimp [r]; omega)
      change δ.precomp Y hr (_ - _) = _
      rw [map_sub]
      change δ.comp ((a' i).comp (b i) rfl) hr - δ.comp e' hr = _
      rw [← Ext.comp_assoc δ (a' i) (b i) (show 1+p=p+1 by omega) rfl
        (show 1+p+(q+1)=(p+1)+(q+1) by omega), ha' i, hab i, he', sub_self]
    choose d hd using hd
    obtain ⟨E', f', hf', hk⟩ := cover_family (n := p+q) d
    let S' := ShortComplex.mk _ _ (kernel.condition (f' ≫ f))
    have hS' : S'.ShortExact := { exact := ShortComplex.exact_kernel (f' ≫ f) }
    let k := kernel.lift f (kernel.ι (f' ≫ f) ≫ f') (by simp [Category.assoc])
    let m : S' ⟶ S :=
      { τ₁ := k
        τ₂ := f'
        τ₃ := 𝟙 X
        comm₁₂ := kernel.lift_ι _ _ _
        comm₂₃ := by simp [S, S'] }
    let z i := (Ext.mk₀ k).comp (a' i) (zero_add _)
    let w := (Ext.mk₀ k).comp e' (zero_add _)
    have hz i : (z i).comp (b i) rfl = w := by
      have h := congrArg ((Ext.mk₀ k).precomp Y (zero_add r)) (hd i)
      rw [map_sub] at h
      have hzero : (Ext.mk₀ k).comp ((Ext.mk₀ S.f).comp (d i) (zero_add _)) (zero_add _) = 0 := by
        rw [Ext.mk₀_comp_mk₀_assoc, show k ≫ S.f = S'.f ≫ f' from m.comm₁₂,
          ← Ext.mk₀_comp_mk₀_assoc, hk i, Ext.comp_zero]
      rw [pull_assoc]
      exact sub_eq_zero.mp (h.symm.trans hzero)
    obtain ⟨D, z', w', hw', hD⟩ := ih S'.X₁ s w A z b hz
    have hn := hS'.extClass_naturality hS m
    change hS'.extClass.comp (Ext.mk₀ k) _ = (Ext.mk₀ (𝟙 X)).comp δ _ at hn
    rw [Ext.mk₀_id_comp] at hn
    have lift_eq {B : C} {n l : ℕ} (x : Ext S.X₁ B n) (h : 1+n=l) :
        hS'.extClass.comp ((Ext.mk₀ k).comp x (zero_add _)) h = δ.comp x h := by
      rw [← push_pull, hn]
    refine ⟨D, hS'.extClass.comp z' (by omega), w', ?_, fun i => ?_⟩
    · rw [Ext.comp_assoc hS'.extClass z' w' (show 1+p=p+1 by omega) rfl
        (show 1+p+(q+1)=(p+1)+(q+1) by omega), hw', lift_eq, he']
    · obtain ⟨g, hg, hg'⟩ := hD i
      refine ⟨g, ?_, hg'⟩
      rw [Ext.comp_assoc_of_third_deg_zero, hg, lift_eq, ha' i]

theorem product (X Y : C) (p q : ℕ) : ProductCoend.{w,v,u,t} X Y p q := by
  refine ⟨fun A B f a b => push_pull a f b rfl, ?_⟩
  intro Z F hF
  cases q with
  | zero =>
    refine ⟨fun e => F Y e (Ext.mk₀ (𝟙 Y)), ?_, ?_⟩
    · intro A a b
      simpa using hF A Y (Ext.homEquiv₀ b) a (Ext.mk₀ (𝟙 Y))
    · intro g hg
      funext e
      simpa using hg Y e (Ext.mk₀ (𝟙 Y))
  | succ q =>
    classical
    have r := refinement X Y p q
    choose D a b hab rest using fun e => r 0 e (Fin.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
    refine ⟨fun e => F (D e) (a e) (b e), ?_, ?_⟩
    · intro A a' b'
      let e := a'.comp b' rfl
      let B : Fin 2 → C := Fin.cases (D e) (fun _ => A)
      let x : ∀ i, Ext X (B i) p := Fin.cases (a e) (fun _ => a')
      let y : ∀ i, Ext (B i) Y (q+1) := Fin.cases (b e) (fun _ => b')
      have hxy : ∀ i, (x i).comp (y i) rfl = e := by
        intro i
        refine Fin.cases (hab e) (fun _ => rfl) i
      obtain ⟨K, z, w, _, h⟩ := r 2 e B x y hxy
      obtain ⟨f, hf, hf'⟩ := h 0
      obtain ⟨g, hg, hg'⟩ := h 1
      change F (D e) (a e) (b e) = F A a' b'
      have hleft := hF K (D e) f z (b e)
      have hright := hF K A g z b'
      change z.comp (Ext.mk₀ f) (add_zero _) = a e at hf
      change (Ext.mk₀ f).comp (b e) (zero_add _) = w at hf'
      change z.comp (Ext.mk₀ g) (add_zero _) = a' at hg
      change (Ext.mk₀ g).comp b' (zero_add _) = w at hg'
      calc
        F (D e) (a e) (b e) = _ := (congrArg (fun x => F (D e) x (b e)) hf).symm
        _ = _ := hleft
        _ = F K z w := congrArg (F K z) hf'
        _ = _ := (congrArg (F K z) hg').symm
        _ = _ := hright.symm
        _ = F A a' b' := congrArg (fun x => F A x b') hg
    · intro g hg
      funext e
      simpa only [hab e] using hg (D e) (a e) (b e)

end OMA.P_mo_254524

open OMA.P_mo_254524

theorem OMA.solution : type_of% @OMA.S_mo_254524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ X Y p q
    exact ⟨product X Y p q, refinement X Y p q⟩
  · intro C _ _ _ R _ _ X Y P
    exact ⟨cochain R P, fun n => ⟨P.isoExt n Y⟩⟩
  · intro C _ _ _ _ _ X Y P
    exact ⟨chain X P, fun n => ⟨P.isoLeftDerivedObj ((tensoringLeft C).obj X) n⟩⟩
