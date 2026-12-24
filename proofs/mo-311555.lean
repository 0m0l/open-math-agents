import OMAStatements.S_mo_311555

namespace OMA.S_mo_311555

/-! ## Helper Lemmas for Low-Dimensional Horns -/

private abbrev f0_2 : Fin 2 := ⟨0, by omega⟩
private abbrev f1_2 : Fin 2 := ⟨1, by omega⟩
private abbrev f0_3 : Fin 3 := ⟨0, by omega⟩
private abbrev f1_3 : Fin 3 := ⟨1, by omega⟩
private abbrev f2_3 : Fin 3 := ⟨2, by omega⟩
private abbrev f0_1 : Fin 1 := ⟨0, by omega⟩

private lemma horn1_lift_0 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 0 f0_2) (t : T.obj 1) (x0 : X.obj 0)
    (hx0 : p.map 0 x0 = T.face f1_2 t) :
    ∃ e : X.obj 1, p.map 1 e = t ∧ X.face f1_2 e = x0 := by
  let fs : ∀ i : Fin 2, i ≠ f0_2 → X.obj 0 := fun _ _ => x0
  rcases hp t fs trivial (fun i hi => by
    have hi1 : i = f1_2 := Fin.ext (by
      have := i.isLt; have hne : i.val ≠ 0 := fun h => hi (Fin.ext (by dsimp [f0_2]; exact h)); dsimp [f1_2]; omega)
    subst hi1; exact hx0) with ⟨e, hpe, hfe⟩
  exact ⟨e, hpe, hfe f1_2 (by decide)⟩

private lemma horn1_lift_1 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 0 f1_2) (t : T.obj 1) (x1 : X.obj 0)
    (hx1 : p.map 0 x1 = T.face f0_2 t) :
    ∃ e : X.obj 1, p.map 1 e = t ∧ X.face f0_2 e = x1 := by
  let fs : ∀ i : Fin 2, i ≠ f1_2 → X.obj 0 := fun _ _ => x1
  rcases hp t fs trivial (fun i hi => by
    have hi0 : i = f0_2 := Fin.ext (by
      have := i.isLt; have hne : i.val ≠ 1 := fun h => hi (Fin.ext (by dsimp [f1_2]; exact h)); dsimp [f0_2]; omega)
    subst hi0; exact hx1) with ⟨e, hpe, hfe⟩
  exact ⟨e, hpe, hfe f0_2 (by decide)⟩

private lemma horn2_lift_0 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 1 f0_3) (t : T.obj 2) (e1 e2 : X.obj 1)
    (hcompat : X.face f1_2 e2 = X.face f1_2 e1)
    (hp1 : p.map 1 e1 = T.face f1_3 t) (hp2 : p.map 1 e2 = T.face f2_3 t) :
    ∃ σ : X.obj 2, p.map 2 σ = t ∧ X.face f1_3 σ = e1 ∧ X.face f2_3 σ = e2 := by
  let fs : ∀ i : Fin 3, i ≠ f0_3 → X.obj 1 := fun i _ => if i.val = 1 then e1 else e2
  have hc : HornCompat X f0_3 fs := by
    intro i j hij hi hj
    rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩
    match iv, jv with
    | 0, 0 => exact False.elim (hi rfl)
    | 0, 1 => exact False.elim (hi rfl)
    | 1, 0 => exact False.elim (Nat.not_le_of_lt Nat.zero_lt_one hij)
    | 1, 1 => exact hcompat
  have hproj : ∀ (i : Fin 3) (hi : i ≠ f0_3), p.map 1 (fs i hi) = T.face i t := by
    intro i hi
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 => exact False.elim (hi rfl)
    | 1 => exact hp1
    | 2 => exact hp2
  rcases hp t fs hc hproj with ⟨σ, hpσ, hfσ⟩
  exact ⟨σ, hpσ, hfσ f1_3 (by decide), hfσ f2_3 (by decide)⟩

private lemma horn2_lift_1 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 1 f1_3) (t : T.obj 2) (e0 e2 : X.obj 1)
    (hcompat : X.face f0_2 e2 = X.face f1_2 e0)
    (hp0 : p.map 1 e0 = T.face f0_3 t) (hp2 : p.map 1 e2 = T.face f2_3 t) :
    ∃ σ : X.obj 2, p.map 2 σ = t ∧ X.face f0_3 σ = e0 ∧ X.face f2_3 σ = e2 := by
  let fs : ∀ i : Fin 3, i ≠ f1_3 → X.obj 1 := fun i _ => if i.val = 0 then e0 else e2
  have hc : HornCompat X f1_3 fs := by
    intro i j hij hi hj
    rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩
    match iv, jv with
    | 0, 0 => exact False.elim (hj rfl)
    | 0, 1 => exact hcompat
    | 1, 0 => exact False.elim (hi rfl)
    | 1, 1 => exact False.elim (hi rfl)
  have hproj : ∀ (i : Fin 3) (hi : i ≠ f1_3), p.map 1 (fs i hi) = T.face i t := by
    intro i hi
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 => exact hp0
    | 1 => exact False.elim (hi rfl)
    | 2 => exact hp2
  rcases hp t fs hc hproj with ⟨σ, hpσ, hfσ⟩
  exact ⟨σ, hpσ, hfσ f0_3 (by decide), hfσ f2_3 (by decide)⟩

private lemma horn2_lift_2 {X T : SimplicialSet} {p : SimplicialMap X T}
    (hp : HasHornLift p 1 f2_3) (t : T.obj 2) (e0 e1 : X.obj 1)
    (hcompat : X.face f0_2 e1 = X.face f0_2 e0)
    (hp0 : p.map 1 e0 = T.face f0_3 t) (hp1 : p.map 1 e1 = T.face f1_3 t) :
    ∃ σ : X.obj 2, p.map 2 σ = t ∧ X.face f0_3 σ = e0 ∧ X.face f1_3 σ = e1 := by
  let fs : ∀ i : Fin 3, i ≠ f2_3 → X.obj 1 := fun i _ => if i.val = 0 then e0 else e1
  have hc : HornCompat X f2_3 fs := by
    intro i j hij hi hj
    rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩
    match iv, jv with
    | 0, 0 => exact hcompat
    | 0, 1 => exact False.elim (hj rfl)
    | 1, 0 => exact False.elim (Nat.not_le_of_lt Nat.zero_lt_one hij)
    | 1, 1 => exact False.elim (hj rfl)
  have hproj : ∀ (i : Fin 3) (hi : i ≠ f2_3), p.map 1 (fs i hi) = T.face i t := by
    intro i hi
    rcases i with ⟨iv, ilt⟩
    match iv with
    | 0 => exact hp0
    | 1 => exact hp1
    | 2 => exact False.elim (hi rfl)
  rcases hp t fs hc hproj with ⟨σ, hpσ, hfσ⟩
  exact ⟨σ, hpσ, hfσ f0_3 (by decide), hfσ f1_3 (by decide)⟩

/-! ## Part 1: Structural Criteria -/

private lemma kan_iff_left_and_right {X T : SimplicialSet} (p : SimplicialMap X T) :
    IsKanFibration p ↔ IsLeftFibration p ∧ IsRightFibration p := by
  constructor
  · intro hp
    exact ⟨fun n k _ => hp n k, fun n k _ => hp n k⟩
  · rintro ⟨hL, hR⟩ n k
    by_cases hk : k.val = 0
    · exact hL n k (by omega)
    · exact hR n k (by omega)

private lemma kan_imp_categorical {X T : SimplicialSet} (p : SimplicialMap X T)
    (hp : IsKanFibration p) : IsCategoricalFibration p := by
  refine ⟨fun n k _ _ => hp n k, ?_⟩
  intro x e eL eR σ τ ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩ hsrc
  rcases horn1_lift_0 (hp 0 f0_2) e x hsrc.symm with ⟨e', hpe', hfe'⟩
  have hcompatσ : X.face f1_2 e' = X.face f1_2 (X.degen f0_1 x) :=
    hfe'.trans (X.face_degen_eq_right f0_1 x).symm
  have hpσ1 : p.map 1 (X.degen f0_1 x) = T.face f1_3 σ := by
    rw [p.map_degen, ← hsrc, ← hσ1]
  rcases horn2_lift_0 (hp 1 f0_3) σ (X.degen f0_1 x) e' hcompatσ hpσ1 (hpe'.trans hσ2.symm)
    with ⟨σ', hpσ', hfσ1', hfσ2'⟩
  let y : X.obj 0 := X.face f0_2 e'
  have hpy : p.map 0 y = T.face f0_2 e := by
    dsimp only [y]; rw [p.map_face, hpe']
  have hcompatτ : X.face f0_2 (X.degen f0_1 y) = X.face f0_2 e' :=
    X.face_degen_eq_left f0_1 y
  have hpτ1 : p.map 1 (X.degen f0_1 y) = T.face f1_3 τ := by
    rw [p.map_degen, hpy, ← hτ1]
  rcases horn2_lift_2 (hp 1 f2_3) τ e' (X.degen f0_1 y) hcompatτ (hpe'.trans hτ0.symm) hpτ1
    with ⟨τ', hpτ', hfτ0', hfτ1'⟩
  refine ⟨e', X.face f0_3 σ', X.face f2_3 τ', σ', τ', ?_, hpe', ?_, ?_, hpσ', hpτ', hfe'⟩
  · refine ⟨hfσ2', rfl, ?_, rfl, hfτ0', ?_⟩
    · rw [hfσ1', hfe']
    · rw [hfτ1']
  · rw [p.map_face, hpσ', hσ0]
  · rw [p.map_face, hpτ', hτ2]

/-! ## Part 2: Pullback Stability -/

private lemma pullback_hasHornLift {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (n : Nat) (k : Fin (n + 2))
    (hp : HasHornLift p n k) : HasHornLift (pullbackFst f p) n k := by
  intro s fs hcompat hproj
  let fsX : ∀ i : Fin (n + 2), i ≠ k → X.obj n := fun i hi => (fs i hi).val.2
  have hcompatX : HornCompat X k fsX := by
    cases n with
    | zero => trivial
    | succ m =>
      intro i j hij hi hj
      exact congrArg (fun z => z.val.2) (hcompat i j hij hi hj)
  have hprojX : ∀ (i : Fin (n + 2)) (hi : i ≠ k), p.map n (fsX i hi) = T.face i (f.map (n + 1) s) := by
    intro i hi
    have h1 := (fs i hi).property.symm
    have h2 : (fs i hi).val.1 = S.face i s := hproj i hi
    rw [h2, f.map_face] at h1
    exact h1
  rcases hp (f.map (n + 1) s) fsX hcompatX hprojX with ⟨x, hpx, hfx⟩
  refine ⟨⟨(s, x), hpx.symm⟩, rfl, fun i hi => ?_⟩
  apply Subtype.ext
  exact Prod.ext (hproj i hi).symm (hfx i hi)

private lemma pullback_categorical {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T)
    (hp : IsCategoricalFibration p) : IsCategoricalFibration (pullbackFst f p) := by
  refine ⟨fun n k hk0 hk1 => pullback_hasHornLift f p n k (hp.1 n k hk0 hk1), ?_⟩
  intro w e eL eR σ τ ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩ hsrc
  have hEquivT : IsEquivWitness T (f.map 1 e) (f.map 1 eL) (f.map 1 eR) (f.map 2 σ) (f.map 2 τ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← f.map_face, hσ2]
    · rw [← f.map_face, hσ0]
    · rw [← f.map_face, hσ1, f.map_degen, f.map_face]
    · rw [← f.map_face, hτ2]
    · rw [← f.map_face, hτ0]
    · rw [← f.map_face, hτ1, f.map_degen, f.map_face]
  have hsrcT : T.face f1_2 (f.map 1 e) = p.map 0 w.val.2 := by
    rw [← f.map_face, hsrc]
    exact w.property
  rcases hp.2 w.val.2 (f.map 1 e) (f.map 1 eL) (f.map 1 eR) (f.map 2 σ) (f.map 2 τ) hEquivT hsrcT
    with ⟨e', eL', eR', σ', τ', ⟨hσ2', hσ0', hσ1', hτ2', hτ0', hτ1'⟩,
          hpe', hpeL', hpeR', hpσ', hpτ', hfe'⟩
  refine ⟨⟨(e, e'), hpe'.symm⟩, ⟨(eL, eL'), hpeL'.symm⟩, ⟨(eR, eR'), hpeR'.symm⟩,
    ⟨(σ, σ'), hpσ'.symm⟩, ⟨(τ, τ'), hpτ'.symm⟩, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨Subtype.ext (Prod.ext hσ2 hσ2'), Subtype.ext (Prod.ext hσ0 hσ0'),
      Subtype.ext (Prod.ext hσ1 hσ1'), Subtype.ext (Prod.ext hτ2 hτ2'),
      Subtype.ext (Prod.ext hτ0 hτ0'), Subtype.ext (Prod.ext hτ1 hτ1')⟩
  · exact Subtype.ext (Prod.ext hsrc hfe')

/-! ## Part 3: Directed and Kan–Quillen Homotopy Pullback Criteria -/

private lemma rightFib_forward_wellDef {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsRightFibration p)
    {u v : ForwardHoObj f p} (hedge : ForwardHoEdge f p u v)
    {γu' γv' : X.obj 1}
    (hpu' : p.map 1 γu' = u.edge) (hfu' : X.face f0_2 γu' = u.x)
    (hpv' : p.map 1 γv' = v.edge) (hfv' : X.face f0_2 γv' = v.x) :
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(u.s, X.face f1_2 γu'), by rw [p.map_face, hpu', u.src]⟩ =
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(v.s, X.face f1_2 γv'), by rw [p.map_face, hpv', v.src]⟩ := by
  rcases hedge with ⟨eS, eX, σ0, σ1, heS1, heS0, heX1, heX0, hσ02, hσ00, hσ12, hσ10, hσmid⟩
  have hc0 : X.face f0_2 γu' = X.face f1_2 eX := hfu'.trans heX1.symm
  rcases horn2_lift_1 (hp 1 f1_3 (by dsimp; omega)) σ0 eX γu' hc0 hσ00.symm (hpu'.trans hσ02.symm)
    with ⟨σ0', hpσ0', hfσ00', hfσ02'⟩
  let d' : X.obj 1 := X.face f1_3 σ0'
  have hpd' : p.map 1 d' = T.face f1_3 σ1 := by
    dsimp only [d']; rw [p.map_face, hpσ0', hσmid]
  have hd0 : X.face f0_2 d' = v.x := by
    dsimp only [d']
    have hff := X.face_face (n := 0) f0_2 f0_2 (Nat.le_refl 0) σ0'
    exact hff.trans ((congrArg (X.face f0_2) hfσ00').trans heX0)
  have hd1 : X.face f1_2 d' = X.face f1_2 γu' := by
    dsimp only [d']
    have hff := X.face_face (n := 0) f1_2 f1_2 (Nat.le_refl 1) σ0'
    exact hff.symm.trans (congrArg (X.face f1_2) hfσ02')
  have hc1 : X.face f0_2 d' = X.face f0_2 γv' := hd0.trans hfv'.symm
  rcases horn2_lift_2 (hp 1 f2_3 (by dsimp; omega)) σ1 γv' d' hc1 (hpv'.trans hσ10.symm) hpd'
    with ⟨σ1', hpσ1', hfσ10', hfσ11'⟩
  let eX' : X.obj 1 := X.face f2_3 σ1'
  have hpeX' : f.map 1 eS = p.map 1 eX' := by
    dsimp only [eX']; rw [p.map_face, hpσ1', hσ12]
  have heX'1 : X.face f1_2 eX' = X.face f1_2 γu' := by
    dsimp only [eX']
    have hff := X.face_face (n := 0) f1_2 f1_2 (Nat.le_refl 1) σ1'
    exact hff.trans ((congrArg (X.face f1_2) hfσ11').trans hd1)
  have heX'0 : X.face f0_2 eX' = X.face f1_2 γv' := by
    dsimp only [eX']
    have hff := X.face_face (n := 0) f0_2 f1_2 (Nat.zero_le 1) σ1'
    exact hff.trans (congrArg (X.face f1_2) hfσ10')
  apply Quot.sound
  exact ⟨⟨(eS, eX'), hpeX'⟩, Subtype.ext (Prod.ext heS1 heX'1), Subtype.ext (Prod.ext heS0 heX'0)⟩

private lemma rightFib_forward_bij {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsRightFibration p) :
    ∃ inv : ForwardHoPi0 f p → Pi0 (PullbackSSet f p),
      (∀ a, inv (strictToForwardPi0 f p a) = a) ∧
      (∀ b, strictToForwardPi0 f p (inv b) = b) := by
  have hlift : ∀ u : ForwardHoObj f p, ∃ γ' : X.obj 1, p.map 1 γ' = u.edge ∧ X.face f0_2 γ' = u.x :=
    fun u => horn1_lift_1 (hp 0 f1_2 (by dsimp; omega)) u.edge u.x u.tgt.symm
  let liftOf : ForwardHoObj f p → X.obj 1 := fun u => Classical.choose (hlift u)
  have hlift_p : ∀ u, p.map 1 (liftOf u) = u.edge := fun u => (Classical.choose_spec (hlift u)).1
  have hlift_0 : ∀ u, X.face f0_2 (liftOf u) = u.x := fun u => (Classical.choose_spec (hlift u)).2
  let invObj : ForwardHoObj f p → Pi0 (PullbackSSet f p) := fun u =>
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(u.s, X.face f1_2 (liftOf u)), by rw [p.map_face, hlift_p u, u.src]⟩
  let inv : ForwardHoPi0 f p → Pi0 (PullbackSSet f p) :=
    Quot.lift invObj (fun u v h => rightFib_forward_wellDef f p hp h (hlift_p u) (hlift_0 u) (hlift_p v) (hlift_0 v))
  refine ⟨inv, ?_, ?_⟩
  · intro a
    refine Quot.inductionOn a fun w => ?_
    let u0 : ForwardHoObj f p :=
      ⟨w.val.1, w.val.2, T.degen f0_1 (f.map 0 w.val.1),
        T.face_degen_eq_right f0_1 _, (T.face_degen_eq_left f0_1 _).trans w.property⟩
    have hrefl : ForwardHoEdge f p u0 u0 := by
      refine ⟨S.degen f0_1 w.val.1, X.degen f0_1 w.val.2,
        T.degen f0_2 (T.degen f0_1 (p.map 0 w.val.2)),
        T.degen f1_2 (T.degen f0_1 (f.map 0 w.val.1)),
        S.face_degen_eq_right f0_1 _, S.face_degen_eq_left f0_1 _,
        X.face_degen_eq_right f0_1 _, X.face_degen_eq_left f0_1 _,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hgt := T.face_degen_gt (n := 0) f1_2 f0_1 (Nat.zero_lt_succ 0) (T.degen f0_1 (p.map 0 w.val.2))
        exact hgt.trans (congrArg (T.degen f0_1) ((T.face_degen_eq_right f0_1 _).trans w.property.symm))
      · exact (T.face_degen_eq_left f0_2 _).trans (p.map_degen f0_1 _).symm
      · exact (T.face_degen_eq_right f1_2 _).trans (f.map_degen f0_1 _).symm
      · have hlt := T.face_degen_lt (n := 0) f0_2 f0_1 (Nat.le_refl 0) (T.degen f0_1 (f.map 0 w.val.1))
        exact hlt.trans (congrArg (T.degen f0_1) (T.face_degen_eq_left f0_1 _))
      · exact (T.face_degen_eq_right f0_2 _).trans
          ((congrArg (T.degen f0_1) w.property.symm).trans (T.face_degen_eq_left f1_2 _).symm)
    have hdeg_p : p.map 1 (X.degen f0_1 w.val.2) = u0.edge := by
      rw [p.map_degen, ← w.property]
    have hdeg_0 : X.face f0_2 (X.degen f0_1 w.val.2) = u0.x := X.face_degen_eq_left f0_1 w.val.2
    have h := rightFib_forward_wellDef f p hp hrefl (hlift_p u0) (hlift_0 u0) hdeg_p hdeg_0
    have hw_eq : (⟨(u0.s, X.face f1_2 (X.degen f0_1 w.val.2)),
        by rw [p.map_face, hdeg_p, u0.src]⟩ : (PullbackSSet f p).obj 0) = w :=
      Subtype.ext (Prod.ext rfl (X.face_degen_eq_right f0_1 w.val.2))
    rw [hw_eq] at h
    exact h
  · intro b
    refine Quot.inductionOn b fun u => ?_
    apply Quot.sound
    refine ⟨S.degen f0_1 u.s, liftOf u,
      T.degen f0_2 u.edge, T.degen f0_2 u.edge,
      S.face_degen_eq_right f0_1 _, S.face_degen_eq_left f0_1 _,
      rfl, hlift_0 u, ?_, ?_, ?_, ?_, rfl⟩
    · have hgt := T.face_degen_gt (n := 0) f1_2 f0_1 (Nat.zero_lt_succ 0) u.edge
      rw [u.src] at hgt; exact hgt
    · exact (T.face_degen_eq_left f0_2 u.edge).trans (hlift_p u).symm
    · have hgt := T.face_degen_gt (n := 0) f1_2 f0_1 (Nat.zero_lt_succ 0) u.edge
      rw [u.src] at hgt
      exact hgt.trans (f.map_degen f0_1 u.s).symm
    · exact T.face_degen_eq_left f0_2 u.edge

private lemma leftFib_backward_wellDef {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsLeftFibration p)
    {u v : BackwardHoObj f p} (hedge : BackwardHoEdge f p u v)
    {γu' γv' : X.obj 1}
    (hpu' : p.map 1 γu' = u.edge) (hfu' : X.face f1_2 γu' = u.x)
    (hpv' : p.map 1 γv' = v.edge) (hfv' : X.face f1_2 γv' = v.x) :
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(u.s, X.face f0_2 γu'), by rw [p.map_face, hpu', u.tgt]⟩ =
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(v.s, X.face f0_2 γv'), by rw [p.map_face, hpv', v.tgt]⟩ := by
  rcases hedge with ⟨eS, eX, σ0, σ1, heS1, heS0, heX1, heX0, hσ02, hσ00, hσ12, hσ10, hσmid⟩
  have hc1 : X.face f0_2 eX = X.face f1_2 γv' := heX0.trans hfv'.symm
  rcases horn2_lift_1 (hp 1 f1_3 (by dsimp; omega)) σ1 γv' eX hc1 (hpv'.trans hσ10.symm) hσ12.symm
    with ⟨σ1', hpσ1', hfσ10', hfσ12'⟩
  let d' : X.obj 1 := X.face f1_3 σ1'
  have hpd' : p.map 1 d' = T.face f1_3 σ0 := by
    dsimp only [d']; rw [p.map_face, hpσ1', hσmid.symm]
  have hd1 : X.face f1_2 d' = u.x := by
    dsimp only [d']
    have hff := X.face_face (n := 0) f1_2 f1_2 (Nat.le_refl 1) σ1'
    exact hff.symm.trans ((congrArg (X.face f1_2) hfσ12').trans heX1)
  have hd0 : X.face f0_2 d' = X.face f0_2 γv' := by
    dsimp only [d']
    have hff := X.face_face (n := 0) f0_2 f0_2 (Nat.le_refl 0) σ1'
    exact hff.trans (congrArg (X.face f0_2) hfσ10')
  have hc0 : X.face f1_2 γu' = X.face f1_2 d' := hfu'.trans hd1.symm
  rcases horn2_lift_0 (hp 1 f0_3 (by dsimp; omega)) σ0 d' γu' hc0 hpd' (hpu'.trans hσ02.symm)
    with ⟨σ0', hpσ0', hfσ01', hfσ02'⟩
  let eX' : X.obj 1 := X.face f0_3 σ0'
  have hpeX' : f.map 1 eS = p.map 1 eX' := by
    dsimp only [eX']; rw [p.map_face, hpσ0', hσ00]
  have heX'1 : X.face f1_2 eX' = X.face f0_2 γu' := by
    dsimp only [eX']
    have hff := X.face_face (n := 0) f0_2 f1_2 (Nat.zero_le 1) σ0'
    exact hff.symm.trans (congrArg (X.face f0_2) hfσ02')
  have heX'0 : X.face f0_2 eX' = X.face f0_2 γv' := by
    dsimp only [eX']
    have hff := X.face_face (n := 0) f0_2 f0_2 (Nat.le_refl 0) σ0'
    exact hff.symm.trans ((congrArg (X.face f0_2) hfσ01').trans hd0)
  apply Quot.sound
  exact ⟨⟨(eS, eX'), hpeX'⟩, Subtype.ext (Prod.ext heS1 heX'1), Subtype.ext (Prod.ext heS0 heX'0)⟩

private lemma leftFib_backward_bij {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T) (hp : IsLeftFibration p) :
    ∃ inv : BackwardHoPi0 f p → Pi0 (PullbackSSet f p),
      (∀ a, inv (strictToBackwardPi0 f p a) = a) ∧
      (∀ b, strictToBackwardPi0 f p (inv b) = b) := by
  have hlift : ∀ u : BackwardHoObj f p, ∃ γ' : X.obj 1, p.map 1 γ' = u.edge ∧ X.face f1_2 γ' = u.x :=
    fun u => horn1_lift_0 (hp 0 f0_2 (by dsimp; omega)) u.edge u.x u.src.symm
  let liftOf : BackwardHoObj f p → X.obj 1 := fun u => Classical.choose (hlift u)
  have hlift_p : ∀ u, p.map 1 (liftOf u) = u.edge := fun u => (Classical.choose_spec (hlift u)).1
  have hlift_1 : ∀ u, X.face f1_2 (liftOf u) = u.x := fun u => (Classical.choose_spec (hlift u)).2
  let invObj : BackwardHoObj f p → Pi0 (PullbackSSet f p) := fun u =>
    Quot.mk (EdgeRel (PullbackSSet f p))
      ⟨(u.s, X.face f0_2 (liftOf u)), by rw [p.map_face, hlift_p u, u.tgt]⟩
  let inv : BackwardHoPi0 f p → Pi0 (PullbackSSet f p) :=
    Quot.lift invObj (fun u v h => leftFib_backward_wellDef f p hp h (hlift_p u) (hlift_1 u) (hlift_p v) (hlift_1 v))
  refine ⟨inv, ?_, ?_⟩
  · intro a
    refine Quot.inductionOn a fun w => ?_
    let u0 : BackwardHoObj f p :=
      ⟨w.val.1, w.val.2, T.degen f0_1 (p.map 0 w.val.2),
        T.face_degen_eq_right f0_1 _, (T.face_degen_eq_left f0_1 _).trans w.property.symm⟩
    have hrefl : BackwardHoEdge f p u0 u0 := by
      refine ⟨S.degen f0_1 w.val.1, X.degen f0_1 w.val.2,
        T.degen f0_2 (T.degen f0_1 (f.map 0 w.val.1)),
        T.degen f1_2 (T.degen f0_1 (p.map 0 w.val.2)),
        S.face_degen_eq_right f0_1 _, S.face_degen_eq_left f0_1 _,
        X.face_degen_eq_right f0_1 _, X.face_degen_eq_left f0_1 _,
        ?_, ?_, ?_, ?_, ?_⟩
      · have hgt := T.face_degen_gt (n := 0) f1_2 f0_1 (Nat.zero_lt_succ 0) (T.degen f0_1 (f.map 0 w.val.1))
        exact hgt.trans (congrArg (T.degen f0_1) ((T.face_degen_eq_right f0_1 _).trans w.property))
      · exact (T.face_degen_eq_left f0_2 _).trans (f.map_degen f0_1 _).symm
      · exact (T.face_degen_eq_right f1_2 _).trans (p.map_degen f0_1 _).symm
      · have hlt := T.face_degen_lt (n := 0) f0_2 f0_1 (Nat.le_refl 0) (T.degen f0_1 (p.map 0 w.val.2))
        exact hlt.trans (congrArg (T.degen f0_1) (T.face_degen_eq_left f0_1 _))
      · exact (T.face_degen_eq_right f0_2 _).trans
          ((congrArg (T.degen f0_1) w.property).trans (T.face_degen_eq_left f1_2 _).symm)
    have hdeg_p : p.map 1 (X.degen f0_1 w.val.2) = u0.edge := by rw [p.map_degen]
    have hdeg_1 : X.face f1_2 (X.degen f0_1 w.val.2) = u0.x := X.face_degen_eq_right f0_1 w.val.2
    have h := leftFib_backward_wellDef f p hp hrefl (hlift_p u0) (hlift_1 u0) hdeg_p hdeg_1
    have hw_eq : (⟨(u0.s, X.face f0_2 (X.degen f0_1 w.val.2)),
        by rw [p.map_face, hdeg_p, u0.tgt]⟩ : (PullbackSSet f p).obj 0) = w :=
      Subtype.ext (Prod.ext rfl (X.face_degen_eq_left f0_1 w.val.2))
    rw [hw_eq] at h
    exact h
  · intro b
    refine Quot.inductionOn b fun u => ?_
    symm
    apply Quot.sound
    refine ⟨S.degen f0_1 u.s, liftOf u,
      T.degen f1_2 u.edge, T.degen f1_2 u.edge,
      S.face_degen_eq_right f0_1 _, S.face_degen_eq_left f0_1 _,
      hlift_1 u, rfl, ?_, ?_, ?_, ?_, rfl⟩
    · exact T.face_degen_eq_right f1_2 u.edge
    · have hlt := T.face_degen_lt (n := 0) f0_2 f0_1 (Nat.le_refl 0) u.edge
      rw [u.tgt] at hlt
      exact hlt.trans (f.map_degen f0_1 u.s).symm
    · exact (T.face_degen_eq_right f1_2 u.edge).trans (hlift_p u).symm
    · have hlt := T.face_degen_lt (n := 0) f0_2 f0_1 (Nat.le_refl 0) u.edge
      have hp0 : p.map 0 (X.face f0_2 (liftOf u)) = f.map 0 u.s := by
        rw [p.map_face, hlift_p u, u.tgt]
      rw [u.tgt, ← hp0] at hlt; exact hlt

private inductive EqvCl {α : Type} (r : α → α → Prop) : α → α → Prop
  | rel : ∀ a b, r a b → EqvCl r a b
  | refl : ∀ a, EqvCl r a a
  | symm : ∀ a b, EqvCl r a b → EqvCl r b a
  | trans : ∀ a b c, EqvCl r a b → EqvCl r b c → EqvCl r a c

private lemma quot_eq_imp_eqvGen {α : Type} {r : α → α → Prop} {a b : α}
    (h : Quot.mk r a = Quot.mk r b) : EqvCl r a b := by
  let s : Setoid α := ⟨EqvCl r, ⟨EqvCl.refl, fun h => EqvCl.symm _ _ h, fun h1 h2 => EqvCl.trans _ _ _ h1 h2⟩⟩
  have hq : Quotient.mk s a = Quotient.mk s b := by
    let φ : Quot r → Quotient s := Quot.lift (Quotient.mk s) (fun _ _ hab => Quotient.sound (EqvCl.rel _ _ hab))
    exact congrArg φ h
  exact Quotient.exact hq

private lemma zigzag_lift {S X T : SimplicialSet}
    (f : SimplicialMap S T) (p : SimplicialMap X T)
    (h0 : HasHornLift p 0 f0_2) (h1 : HasHornLift p 0 f1_2)
    (s : S.obj 0) (x : X.obj 0)
    (heq : Quot.mk (EdgeRel T) (f.map 0 s) = Quot.mk (EdgeRel T) (p.map 0 x)) :
    ∃ x' : X.obj 0, Quot.mk (EdgeRel X) x' = Quot.mk (EdgeRel X) x ∧ f.map 0 s = p.map 0 x' := by
  have hgen : ∀ (t1 t2 : T.obj 0), EqvCl (EdgeRel T) t1 t2 →
      (∀ x2 : X.obj 0, p.map 0 x2 = t2 →
        ∃ x1 : X.obj 0, Quot.mk (EdgeRel X) x1 = Quot.mk (EdgeRel X) x2 ∧ p.map 0 x1 = t1) ∧
      (∀ x1 : X.obj 0, p.map 0 x1 = t1 →
        ∃ x2 : X.obj 0, Quot.mk (EdgeRel X) x2 = Quot.mk (EdgeRel X) x1 ∧ p.map 0 x2 = t2) := by
    intro t1 t2 hrel
    induction hrel with
    | rel a b hab =>
      rcases hab with ⟨e, he1, he0⟩
      constructor
      · intro x2 hx2
        rcases horn1_lift_1 h1 e x2 (hx2.trans he0.symm) with ⟨e', hpe', hfe0'⟩
        refine ⟨X.face f1_2 e', Quot.sound ⟨e', rfl, hfe0'⟩, ?_⟩
        rw [p.map_face, hpe', he1]
      · intro x1 hx1
        rcases horn1_lift_0 h0 e x1 (hx1.trans he1.symm) with ⟨e', hpe', hfe1'⟩
        refine ⟨X.face f0_2 e', (Quot.sound ⟨e', hfe1', rfl⟩).symm, ?_⟩
        rw [p.map_face, hpe', he0]
    | refl a =>
      exact ⟨fun x2 hx2 => ⟨x2, rfl, hx2⟩, fun x1 hx1 => ⟨x1, rfl, hx1⟩⟩
    | symm a b _ ih =>
      exact ⟨ih.2, ih.1⟩
    | trans a b c _ _ iha ihb =>
      constructor
      · intro x3 hx3
        rcases ihb.1 x3 hx3 with ⟨x2, h23, hp2⟩
        rcases iha.1 x2 hp2 with ⟨x1, h12, hp1⟩
        exact ⟨x1, h12.trans h23, hp1⟩
      · intro x1 hx1
        rcases iha.2 x1 hx1 with ⟨x2, h21, hp2⟩
        rcases ihb.2 x2 hp2 with ⟨x3, h32, hp3⟩
        exact ⟨x3, h32.trans h21, hp3⟩
  rcases (hgen _ _ (quot_eq_imp_eqvGen heq)).1 x rfl with ⟨x', hx', hpx'⟩
  exact ⟨x', hx', hpx'.symm⟩

/-! ## Part 4: Over a Kan Complex `T` -/

private lemma kanBase_leftFib_lift_1 {X T : SimplicialSet} (p : SimplicialMap X T)
    (hT : IsKanComplex T) (hp : IsLeftFibration p) : HasHornLift p 0 f1_2 := by
  intro e fs _ hproj
  let x1 : X.obj 0 := fs f0_2 (by decide)
  have hx1 : p.map 0 x1 = T.face f0_2 e := hproj f0_2 (by decide)
  let t1 : T.obj 0 := T.face f0_2 e
  -- Fill Λ^2_2 in T with d_0 = e, d_1 = s_0 t1
  let fsT : ∀ i : Fin 3, i ≠ f2_3 → T.obj 1 := fun i _ => if i.val = 0 then e else T.degen f0_1 t1
  have hcT : HornCompat T f2_3 fsT := by
    intro i j hij hi hj
    rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩
    match iv, jv with
    | 0, 0 => exact T.face_degen_eq_left f0_1 t1
    | 0, 1 => exact False.elim (hj rfl)
    | 1, 0 => exact False.elim (Nat.not_le_of_lt (Nat.zero_lt_one) hij)
    | 1, 1 => exact False.elim (hj rfl)
  rcases hT 1 f2_3 fsT hcT with ⟨τ, hτ⟩
  have hτ0 : T.face f0_3 τ = e := hτ f0_3 (by decide)
  have hτ1 : T.face f1_3 τ = T.degen f0_1 t1 := hτ f1_3 (by decide)
  let g : T.obj 1 := T.face f2_3 τ
  have hg1 : T.face f1_2 g = t1 := by
    dsimp only [g]
    have hff := T.face_face (n := 0) f1_2 f1_2 (Nat.le_refl 1) τ
    exact hff.trans ((congrArg (T.face f1_2) hτ1).trans (T.face_degen_eq_right f0_1 t1))
  rcases horn1_lift_0 (hp 0 f0_2 (by dsimp; omega)) g x1 (hx1.trans hg1.symm) with ⟨g', hpg', hfg'⟩
  have hcX : X.face f1_2 g' = X.face f1_2 (X.degen f0_1 x1) :=
    hfg'.trans (X.face_degen_eq_right f0_1 x1).symm
  have hp1 : p.map 1 (X.degen f0_1 x1) = T.face f1_3 τ := by
    rw [p.map_degen, hx1, ← hτ1]
  rcases horn2_lift_0 (hp 1 f0_3 (by dsimp; omega)) τ (X.degen f0_1 x1) g' hcX hp1 hpg'
    with ⟨τ', hpτ', hfτ1', hfτ2'⟩
  refine ⟨X.face f0_3 τ', by rw [p.map_face, hpτ', hτ0], fun i hi => ?_⟩
  have hi0 : i = f0_2 := Fin.ext (by
    have := i.isLt; have hne : i.val ≠ 1 := fun h => hi (Fin.ext (by dsimp [f1_2]; exact h)); dsimp [f0_2]; omega)
  subst hi0
  have hff := X.face_face (n := 0) f0_2 f0_2 (Nat.le_refl 0) τ'
  exact hff.symm.trans ((congrArg (X.face f0_2) hfτ1').trans (X.face_degen_eq_left f0_1 x1))

private lemma kanBase_rightFib_lift_0 {X T : SimplicialSet} (p : SimplicialMap X T)
    (hT : IsKanComplex T) (hp : IsRightFibration p) : HasHornLift p 0 f0_2 := by
  intro e fs _ hproj
  let x0 : X.obj 0 := fs f1_2 (by decide)
  have hx0 : p.map 0 x0 = T.face f1_2 e := hproj f1_2 (by decide)
  let t0 : T.obj 0 := T.face f1_2 e
  -- Fill Λ^2_0 in T with d_2 = e, d_1 = s_0 t0
  let fsT : ∀ i : Fin 3, i ≠ f0_3 → T.obj 1 := fun i _ => if i.val = 1 then T.degen f0_1 t0 else e
  have hcT : HornCompat T f0_3 fsT := by
    intro i j hij hi hj
    rcases i with ⟨iv, ilt⟩; rcases j with ⟨jv, jlt⟩
    match iv, jv with
    | 0, 0 => exact False.elim (hi rfl)
    | 0, 1 => exact False.elim (hi rfl)
    | 1, 0 => exact False.elim (Nat.not_le_of_lt (Nat.zero_lt_one) hij)
    | 1, 1 => exact (T.face_degen_eq_right f0_1 t0).symm
  rcases hT 1 f0_3 fsT hcT with ⟨σ, hσ⟩
  have hσ2 : T.face f2_3 σ = e := hσ f2_3 (by decide)
  have hσ1 : T.face f1_3 σ = T.degen f0_1 t0 := hσ f1_3 (by decide)
  let g : T.obj 1 := T.face f0_3 σ
  have hg0 : T.face f0_2 g = t0 := by
    dsimp only [g]
    have hff := T.face_face (n := 0) f0_2 f0_2 (Nat.le_refl 0) σ
    exact hff.symm.trans ((congrArg (T.face f0_2) hσ1).trans (T.face_degen_eq_left f0_1 t0))
  rcases horn1_lift_1 (hp 0 f1_2 (by dsimp; omega)) g x0 (hx0.trans hg0.symm) with ⟨g', hpg', hfg'⟩
  have hcX : X.face f0_2 (X.degen f0_1 x0) = X.face f0_2 g' :=
    (X.face_degen_eq_left f0_1 x0).trans hfg'.symm
  have hp1 : p.map 1 (X.degen f0_1 x0) = T.face f1_3 σ := by
    rw [p.map_degen, hx0, ← hσ1]
  rcases horn2_lift_2 (hp 1 f2_3 (by dsimp; omega)) σ g' (X.degen f0_1 x0) hcX hpg' hp1
    with ⟨σ', hpσ', hfσ0', hfσ1'⟩
  refine ⟨X.face f2_3 σ', by rw [p.map_face, hpσ', hσ2], fun i hi => ?_⟩
  have hi1 : i = f1_2 := Fin.ext (by
    have := i.isLt; have hne : i.val ≠ 0 := fun h => hi (Fin.ext (by dsimp [f0_2]; exact h)); dsimp [f1_2]; omega)
  subst hi1
  have hff := X.face_face (n := 0) f1_2 f1_2 (Nat.le_refl 1) σ'
  exact hff.trans ((congrArg (X.face f1_2) hfσ1').trans (X.face_degen_eq_right f0_1 x0))

/-! ## Part 5: Counterexample `Delta0`, `Delta1`, `d0Map`, `d1Map` -/

private lemma delta0_qc : IsQuasiCategory Delta0 :=
  fun _ _ _ _ _ _ => ⟨PUnit.unit, fun _ _ => rfl⟩

private lemma delta1_qc : IsQuasiCategory Delta1 := by
  intro n k hk0 hk1 fs hcompat
  cases n with
  | zero => omega
  | succ m =>
    let i0 : Fin (m + 3) := ⟨0, by omega⟩
    let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
    have h0ne : i0 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
    have hLne : iLast ≠ k := fun h => by have := congrArg Fin.val h; dsimp [iLast] at this; omega
    let g : Fin (m + 3) → Bool := fun a =>
      if ha : a.val = 0 then (fs iLast hLne).val ⟨0, by omega⟩
      else (fs i0 h0ne).val ⟨a.val - 1, by omega⟩
    have hg_mono : ∀ (a b : Fin (m + 3)), a.val ≤ b.val → g a = true → g b = true := by
      intro a b hab ha
      dsimp only [g] at ha ⊢
      by_cases ha0 : a.val = 0
      · rw [dif_pos ha0] at ha
        by_cases hb0 : b.val = 0
        · rw [dif_pos hb0]; exact ha
        · rw [dif_neg hb0]
          have hc := hcompat ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (by dsimp; omega) h0ne hLne
          have h01 : (fs iLast hLne).val ⟨1, by omega⟩ = (fs i0 h0ne).val ⟨0, by omega⟩ := by
            have hc0 := congrFun (congrArg Subtype.val hc) ⟨0, by omega⟩
            exact hc0
          have htrue1 : (fs iLast hLne).val ⟨1, by omega⟩ = true :=
            (fs iLast hLne).property ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp; omega) ha
          rw [h01] at htrue1
          exact (fs i0 h0ne).property ⟨0, by omega⟩ ⟨b.val - 1, by omega⟩ (by dsimp; omega) htrue1
      · rw [dif_neg ha0] at ha
        have hb0 : b.val ≠ 0 := by omega
        rw [dif_neg hb0]
        exact (fs i0 h0ne).property ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ (by dsimp; omega) ha
    refine ⟨⟨g, hg_mono⟩, fun i hi => ?_⟩
    apply Subtype.ext; funext a
    change g (coface i a) = (fs i hi).val a
    by_cases hi0 : i.val = 0
    · have hieq : i = i0 := Fin.ext hi0
      subst hieq
      have hcf : coface i0 a = ⟨a.val + 1, by omega⟩ := by
        apply Fin.ext; dsimp only [coface, i0]; rw [if_neg (by omega)]
      rw [hcf]
      dsimp only [g]
      have hne : a.val + 1 ≠ 0 := by omega
      rw [dif_neg hne]
      have ha_eq : (⟨a.val + 1 - 1, by omega⟩ : Fin (m + 2)) = a := Fin.ext (Nat.add_sub_cancel a.val 1)
      rw [ha_eq]
    · by_cases ha0 : a.val = 0
      · have hcf : (coface i a).val = 0 := by
          dsimp only [coface]; rw [if_pos (by omega)]; exact ha0
        dsimp only [g]; rw [dif_pos hcf]
        have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [haeq]
        by_cases hiL : i.val = m + 2
        · have hieq : i = iLast := Fin.ext hiL
          subst hieq; rfl
        · have hne_cast : (⟨i.val, by omega⟩ : Fin (m + 2)).castSucc ≠ k := by
            intro h; exact hi (Fin.ext (congrArg Fin.val h))
          have hc := hcompat ⟨i.val, by omega⟩ ⟨m + 1, by omega⟩ (by dsimp; omega) hne_cast hLne
          have hc0 := congrFun (congrArg Subtype.val hc) ⟨0, by omega⟩
          have h1 : coface (⟨i.val, by omega⟩ : Fin (m + 2)) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp only [coface]; rw [if_pos (by omega)]
          have h2 : coface (⟨m + 1, by omega⟩ : Fin (m + 2)) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp only [coface]; rw [if_pos (by omega)]
          have hc0' : (fs iLast hLne).val (coface ⟨i.val, by omega⟩ ⟨0, by omega⟩) =
              (fs i hi).val (coface ⟨m + 1, by omega⟩ ⟨0, by omega⟩) := hc0
          rw [h1, h2] at hc0'
          exact hc0'
      · have hcf_pos : (coface i a).val ≠ 0 := by
          dsimp only [coface]; split <;> dsimp only <;> omega
        dsimp only [g]; rw [dif_neg hcf_pos]
        have hi_succ : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).succ = i := Fin.ext (by dsimp; omega)
        have hne_succ : (⟨i.val - 1, by omega⟩ : Fin (m + 2)).succ ≠ k := by rw [hi_succ]; exact hi
        have hc := hcompat ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩ (by dsimp; omega) h0ne hne_succ
        have hc' := congrFun (congrArg Subtype.val hc) ⟨a.val - 1, by omega⟩
        have h1 : coface (⟨0, by omega⟩ : Fin (m + 2)) ⟨a.val - 1, by omega⟩ = a := by
          apply Fin.ext; dsimp only [coface]; rw [if_neg (by omega)]; dsimp; omega
        have h2 : coface (⟨i.val - 1, by omega⟩ : Fin (m + 2)) ⟨a.val - 1, by omega⟩ =
            ⟨(coface i a).val - 1, by omega⟩ := by
          apply Fin.ext; dsimp only [coface]; split <;> split <;> dsimp only at * <;> omega
        have hfeq : fs (⟨i.val - 1, by omega⟩ : Fin (m + 2)).succ hne_succ = fs i hi := by
          congr 1
        have hc'' : (fs i hi).val (coface ⟨0, by omega⟩ ⟨a.val - 1, by omega⟩) =
            (fs i0 h0ne).val (coface ⟨i.val - 1, by omega⟩ ⟨a.val - 1, by omega⟩) := by
          rw [← hfeq]; exact hc'
        rw [h1, h2] at hc''
        exact hc''.symm

private lemma d0Map_leftFib : IsLeftFibration d0Map := by
  intro n k hk t fs _ hproj
  let iLast : Fin (n + 2) := ⟨n + 1, by omega⟩
  have hLne : iLast ≠ k := fun h => by have := congrArg Fin.val h; dsimp [iLast] at this; omega
  have hface := hproj iLast hLne
  have ht0 : t.val ⟨0, by omega⟩ = true := by
    have h0 := congrFun (congrArg Subtype.val hface) ⟨0, by omega⟩
    have hcf : coface iLast ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Fin.ext; dsimp only [coface, iLast]; rw [if_pos (by omega)]
    change true = t.val (coface iLast ⟨0, by omega⟩) at h0
    rw [hcf] at h0
    exact h0.symm
  refine ⟨PUnit.unit, ?_, fun _ _ => rfl⟩
  apply Subtype.ext; funext a
  exact (t.property ⟨0, by omega⟩ a (Nat.zero_le _) ht0).symm

private lemma d1Map_rightFib : IsRightFibration d1Map := by
  intro n k hk t fs _ hproj
  let i0 : Fin (n + 2) := ⟨0, by omega⟩
  have h0ne : i0 ≠ k := fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega
  have hface := hproj i0 h0ne
  have htLast : t.val ⟨n + 1, by omega⟩ = false := by
    have hL := congrFun (congrArg Subtype.val hface) ⟨n, by omega⟩
    have hcf : coface i0 ⟨n, by omega⟩ = ⟨n + 1, by omega⟩ := by
      apply Fin.ext; dsimp only [coface, i0]; rw [if_neg (by omega)]
    change false = t.val (coface i0 ⟨n, by omega⟩) at hL
    rw [hcf] at hL
    exact hL.symm
  refine ⟨PUnit.unit, ?_, fun _ _ => rfl⟩
  apply Subtype.ext; funext a
  cases ha : t.val a with
  | false => rfl
  | true =>
    have htrue := t.property a ⟨n + 1, by omega⟩ (by dsimp; omega) ha
    rw [htLast] at htrue
    exact Bool.noConfusion htrue

private lemma delta1_equiv_const (e eL eR : Delta1.obj 1) (σ τ : Delta1.obj 2)
    (heq : IsEquivWitness Delta1 e eL eR σ τ) :
    e.val f0_2 = e.val f1_2 := by
  rcases heq with ⟨hσ2, hσ0, hσ1, _, _, _⟩
  have h0 : σ.val f0_3 = e.val f0_2 := by
    have h := congrFun (congrArg Subtype.val hσ2) f0_2; exact h
  have h1 : σ.val f1_3 = e.val f1_2 := by
    have h := congrFun (congrArg Subtype.val hσ2) f1_2; exact h
  have h2 : σ.val f2_3 = e.val f0_2 := by
    have h := congrFun (congrArg Subtype.val hσ1) f1_2; exact h
  cases he0 : e.val f0_2 with
  | true => exact (e.property f0_2 f1_2 (by dsimp; omega) he0).symm
  | false =>
    cases he1 : e.val f1_2 with
    | false => rfl
    | true =>
      have hs1 : σ.val f1_3 = true := h1.trans he1
      have hs2 : σ.val f2_3 = true := σ.property f1_3 f2_3 (by dsimp; omega) hs1
      rw [h2, he0] at hs2
      exact Bool.noConfusion hs2

private lemma d0Map_catFib : IsCategoricalFibration d0Map := by
  refine ⟨fun n k _ hk1 => d0Map_leftFib n k hk1, ?_⟩
  intro x e eL eR σ τ heq hsrc
  have he0 : e.val f0_2 = true := by
    have h := congrFun (congrArg Subtype.val hsrc) f0_1; exact h
  have he1 : e.val f1_2 = true := (delta1_equiv_const e eL eR σ τ heq).symm.trans he0
  have he_eq : e = d0Map.map 1 PUnit.unit := by
    apply Subtype.ext; funext a
    rcases a with ⟨av, alt⟩
    match av with | 0 => exact he0 | 1 => exact he1
  rcases heq with ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩
  have hσ_eq : σ = d0Map.map 2 PUnit.unit := by
    apply Subtype.ext; funext a
    have h0 : σ.val f0_3 = true := (congrFun (congrArg Subtype.val hσ2) f0_2).trans he0
    exact σ.property f0_3 a (Nat.zero_le _) h0
  have hτ_eq : τ = d0Map.map 2 PUnit.unit := by
    apply Subtype.ext; funext a
    have h0 : τ.val f0_3 = true := (congrFun (congrArg Subtype.val hτ1) f0_2).trans he1
    exact τ.property f0_3 a (Nat.zero_le _) h0
  have heL_eq : eL = d0Map.map 1 PUnit.unit := by rw [← hσ0, hσ_eq]; rfl
  have heR_eq : eR = d0Map.map 1 PUnit.unit := by rw [← hτ2, hτ_eq]; rfl
  exact ⟨PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, he_eq.symm, heL_eq.symm, heR_eq.symm, hσ_eq.symm, hτ_eq.symm, rfl⟩

private lemma d1Map_catFib : IsCategoricalFibration d1Map := by
  refine ⟨fun n k hk0 _ => d1Map_rightFib n k hk0, ?_⟩
  intro x e eL eR σ τ heq hsrc
  have he0 : e.val f0_2 = false := by
    have h := congrFun (congrArg Subtype.val hsrc) f0_1; exact h
  have he1 : e.val f1_2 = false := (delta1_equiv_const e eL eR σ τ heq).symm.trans he0
  have he_eq : e = d1Map.map 1 PUnit.unit := by
    apply Subtype.ext; funext a
    rcases a with ⟨av, alt⟩
    match av with | 0 => exact he0 | 1 => exact he1
  rcases heq with ⟨hσ2, hσ0, hσ1, hτ2, hτ0, hτ1⟩
  have hσ_eq : σ = d1Map.map 2 PUnit.unit := by
    apply Subtype.ext; funext a
    have h2 : σ.val f2_3 = false := (congrFun (congrArg Subtype.val hσ1) f1_2).trans he0
    cases ha : σ.val a with
    | false => rfl
    | true =>
      have := σ.property a f2_3 (by dsimp; omega) ha
      rw [h2] at this; exact Bool.noConfusion this
  have hτ_eq : τ = d1Map.map 2 PUnit.unit := by
    apply Subtype.ext; funext a
    have h2 : τ.val f2_3 = false := (congrFun (congrArg Subtype.val hτ1) f1_2).trans he1
    cases ha : τ.val a with
    | false => rfl
    | true =>
      have := τ.property a f2_3 (by dsimp; omega) ha
      rw [h2] at this; exact Bool.noConfusion this
  have heL_eq : eL = d1Map.map 1 PUnit.unit := by rw [← hσ0, hσ_eq]; rfl
  have heR_eq : eR = d1Map.map 1 PUnit.unit := by rw [← hτ2, hτ_eq]; rfl
  exact ⟨PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit, PUnit.unit,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, he_eq.symm, heL_eq.symm, heR_eq.symm, hσ_eq.symm, hτ_eq.symm, rfl⟩

private lemma pullback_d1_d0_empty (n : Nat) : (PullbackSSet d1Map d0Map).obj n → False := by
  intro w
  have h := congrFun (congrArg Subtype.val w.property) ⟨0, Nat.zero_lt_succ n⟩
  exact Bool.noConfusion h

private lemma forwardHoPi0_d1_d0_unique :
    ∃ u : ForwardHoPi0 d1Map d0Map, ∀ v : ForwardHoPi0 d1Map d0Map, v = u := by
  let e01 : Delta1.obj 1 := ⟨fun a => if a.val = 0 then false else true, fun a b hab ha => by
    dsimp only at ha ⊢
    split at ha
    · exact Bool.noConfusion ha
    · split <;> omega⟩
  let u0 : ForwardHoObj d1Map d0Map := ⟨PUnit.unit, PUnit.unit, e01,
    Subtype.ext (funext fun a => by rcases a with ⟨av, alt⟩; match av with | 0 => rfl),
    Subtype.ext (funext fun a => by rcases a with ⟨av, alt⟩; match av with | 0 => rfl)⟩
  refine ⟨Quot.mk (ForwardHoEdge d1Map d0Map) u0, fun v => ?_⟩
  refine Quot.inductionOn v fun w => ?_
  congr 1
  rcases w with ⟨ws, wx, we, hsrc, htgt⟩
  cases ws; cases wx
  have hwe : we = e01 := by
    apply Subtype.ext; funext a
    rcases a with ⟨av, alt⟩
    match av with
    | 0 => exact congrFun (congrArg Subtype.val hsrc) f0_1
    | 1 => exact congrFun (congrArg Subtype.val htgt) f0_1
  subst hwe
  rfl

end OMA.S_mo_311555

theorem OMA.solution : type_of% @OMA.S_mo_311555.main :=
  ⟨fun p => ⟨OMA.S_mo_311555.kan_iff_left_and_right p, OMA.S_mo_311555.kan_imp_categorical p⟩,
   fun f p =>
     ⟨fun hp n k hk0 hk1 => OMA.S_mo_311555.pullback_hasHornLift f p n k (hp n k hk0 hk1),
      fun hp n k hk1 => OMA.S_mo_311555.pullback_hasHornLift f p n k (hp n k hk1),
      fun hp n k hk0 => OMA.S_mo_311555.pullback_hasHornLift f p n k (hp n k hk0),
      OMA.S_mo_311555.pullback_categorical f p,
      fun hp n k => OMA.S_mo_311555.pullback_hasHornLift f p n k (hp n k)⟩,
   fun f p =>
     ⟨OMA.S_mo_311555.rightFib_forward_bij f p,
      OMA.S_mo_311555.leftFib_backward_bij f p,
      fun hp => OMA.S_mo_311555.zigzag_lift f p (hp 0 OMA.S_mo_311555.f0_2) (hp 0 OMA.S_mo_311555.f1_2)⟩,
   fun f p hT =>
     ⟨fun hL =>
        ⟨OMA.S_mo_311555.kanBase_leftFib_lift_1 p hT hL,
         OMA.S_mo_311555.zigzag_lift f p (hL 0 OMA.S_mo_311555.f0_2 (Nat.zero_lt_succ 0))
           (OMA.S_mo_311555.kanBase_leftFib_lift_1 p hT hL)⟩,
      fun hR =>
        ⟨OMA.S_mo_311555.kanBase_rightFib_lift_0 p hT hR,
         OMA.S_mo_311555.zigzag_lift f p (OMA.S_mo_311555.kanBase_rightFib_lift_0 p hT hR)
           (hR 0 OMA.S_mo_311555.f1_2 (Nat.zero_lt_succ 0))⟩⟩,
   ⟨OMA.S_mo_311555.delta0_qc, OMA.S_mo_311555.delta1_qc,
    OMA.S_mo_311555.d0Map_leftFib, OMA.S_mo_311555.d0Map_catFib,
    OMA.S_mo_311555.d1Map_rightFib, OMA.S_mo_311555.d1Map_catFib,
    OMA.S_mo_311555.pullback_d1_d0_empty, OMA.S_mo_311555.forwardHoPi0_d1_d0_unique⟩⟩
