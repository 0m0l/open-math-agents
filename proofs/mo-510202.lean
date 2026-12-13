import OMAStatements.S_mo_510202

namespace OMA.P_mo_510202

open OMA.S_mo_510202

lemma part1_core {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u : Ob)
    (hcat : IsCategory Hom cid ccomp)
    (hcomm : ∀ a b : Hom u u, ccomp a b = ccomp b a) :
    (∀ c : Ob, IsEndModule Hom cid ccomp u (homAct Hom ccomp u c)) ∧
    (∀ {c1 c2 : Ob} (f : Hom c1 c2),
      IsEndModHom (homAct Hom ccomp u c1) (homAct Hom ccomp u c2)
        (fun h => ccomp f h)) ∧
    (∀ {M : Type} (actM : Hom u u → M → M),
      IsEndModule Hom cid ccomp u actM →
      (∀ m : M, IsEndModHom (fun a b => ccomp a b) actM (fun a => actM a m)) ∧
      (∀ φ : Hom u u → M,
        IsEndModHom (fun a b => ccomp a b) actM φ →
        (∀ a : Hom u u, actM a (φ (cid u)) = φ a) ∧
        (∀ a : Hom u u, φ (rightMul Hom ccomp u a (cid u)) = actM a (φ (cid u))))) := by
  rcases hcat with ⟨hlid, hrid, hassoc⟩
  refine ⟨?_, ?_, ?_⟩
  · intro c
    refine ⟨?_, ?_⟩
    · intro h
      unfold homAct
      exact hrid h
    · intro a b h
      unfold homAct
      dsimp only
      exact Eq.trans (congrArg (fun f => ccomp h f) (hcomm a b)) (hassoc h b a).symm
  · intro c1 c2 f a h
    unfold homAct
    exact (hassoc f h a).symm
  · intro M actM ⟨_, hact_comp⟩
    refine ⟨?_, ?_⟩
    · intro m a b
      exact hact_comp a b m
    · intro φ hφ
      refine ⟨?_, ?_⟩
      · intro a
        exact Eq.trans (hφ a (cid u)).symm (congrArg φ (hrid a))
      · intro a
        unfold rightMul
        exact Eq.trans (congrArg φ (hlid a))
          (Eq.trans (congrArg φ (hrid a)).symm (hφ a (cid u)))

lemma part2_core {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u c : Ob) {Gc : Type} (actG : Hom u u → Gc → Gc)
    (toHom : { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } → Hom u c)
    (ofHom : Hom u c → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ })
    (hcat : IsCategory Hom cid ccomp)
    (hmod : IsEndModule Hom cid ccomp u actG)
    (hadj : IsRightAdjointAt Hom ccomp u c actG toHom ofHom) :
    ∃ (psi : Gc → Hom u c) (psiInv : Hom u c → Gc),
      (∀ g : Gc, psiInv (psi g) = g) ∧
      (∀ h : Hom u c, psi (psiInv h) = h) ∧
      IsEndModHom actG (homAct Hom ccomp u c) psi ∧
      IsEndModHom (homAct Hom ccomp u c) actG psiInv := by
  rcases hcat with ⟨_, hrid, hassoc⟩
  rcases hmod with ⟨hact_id, hact_comp⟩
  rcases hadj with ⟨hof_to, hto_of, hnat⟩
  let evalMap : Gc → { φ : Hom u u → Gc // IsEndModHom (fun a b => ccomp a b) actG φ } :=
    fun g => ⟨fun a => actG a g, fun a b => hact_comp a b g⟩
  let psi : Gc → Hom u c := fun g => toHom (evalMap g)
  let psiInv : Hom u c → Gc := fun h => (ofHom h).1 (cid u)
  have hleft : ∀ g : Gc, psiInv (psi g) = g := by
    intro g
    dsimp only [psi, psiInv]
    rw [hof_to (evalMap g)]
    exact hact_id g
  have hright : ∀ h : Hom u c, psi (psiInv h) = h := by
    intro h
    dsimp only [psi, psiInv]
    have heq : evalMap ((ofHom h).1 (cid u)) = ofHom h := by
      apply Subtype.ext
      funext a
      dsimp only [evalMap]
      exact Eq.trans ((ofHom h).2 a (cid u)).symm (congrArg (ofHom h).1 (hrid a))
    rw [heq, hto_of h]
  have hpsi_hom : IsEndModHom actG (homAct Hom ccomp u c) psi := by
    intro a g
    dsimp only [psi]
    have hφa : IsEndModHom (fun r x => ccomp r x) actG
        (fun x => (evalMap g).1 (rightMul Hom ccomp u a x)) := by
      intro r x
      dsimp only [evalMap, rightMul]
      exact Eq.trans (congrArg (fun f => actG f g) (hassoc r x a)) (hact_comp r (ccomp x a) g)
    have heq : evalMap (actG a g) = ⟨fun x => (evalMap g).1 (rightMul Hom ccomp u a x), hφa⟩ := by
      apply Subtype.ext
      funext x
      dsimp only [evalMap, rightMul]
      exact (hact_comp x a g).symm
    rw [heq]
    exact hnat (evalMap g) a hφa
  have hpsiInv_hom : IsEndModHom (homAct Hom ccomp u c) actG psiInv := by
    intro a h
    have h1 : psi (psiInv (homAct Hom ccomp u c a h)) = psi (actG a (psiInv h)) := by
      rw [hright, hpsi_hom, hright]
    have h2 := congrArg psiInv h1
    rw [hleft, hleft] at h2
    exact h2
  exact ⟨psi, psiInv, hleft, hright, hpsi_hom, hpsiInv_hom⟩

lemma part3a_core {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u c : Ob) {G1 G2 : Type}
    (act1 : Hom u u → G1 → G1) (act2 : Hom u u → G2 → G2)
    (to1 : { φ : Hom u u → G1 // IsEndModHom (fun a b => ccomp a b) act1 φ } → Hom u c)
    (of1 : Hom u c → { φ : Hom u u → G1 // IsEndModHom (fun a b => ccomp a b) act1 φ })
    (to2 : { φ : Hom u u → G2 // IsEndModHom (fun a b => ccomp a b) act2 φ } → Hom u c)
    (of2 : Hom u c → { φ : Hom u u → G2 // IsEndModHom (fun a b => ccomp a b) act2 φ })
    (hcat : IsCategory Hom cid ccomp)
    (hmod1 : IsEndModule Hom cid ccomp u act1)
    (hmod2 : IsEndModule Hom cid ccomp u act2)
    (hadj1 : IsRightAdjointAt Hom ccomp u c act1 to1 of1)
    (hadj2 : IsRightAdjointAt Hom ccomp u c act2 to2 of2) :
    ∃ (iso : G1 → G2) (isoInv : G2 → G1),
      (∀ g : G1, isoInv (iso g) = g) ∧
      (∀ g : G2, iso (isoInv g) = g) ∧
      IsEndModHom act1 act2 iso ∧
      IsEndModHom act2 act1 isoInv := by
  rcases part2_core Hom cid ccomp u c act1 to1 of1 hcat hmod1 hadj1 with
    ⟨p1, p1Inv, hp1_l, hp1_r, hp1_h, hp1Inv_h⟩
  rcases part2_core Hom cid ccomp u c act2 to2 of2 hcat hmod2 hadj2 with
    ⟨p2, p2Inv, hp2_l, hp2_r, hp2_h, hp2Inv_h⟩
  refine ⟨fun g => p2Inv (p1 g), fun g => p1Inv (p2 g), ?_, ?_, ?_, ?_⟩
  · intro g
    dsimp only
    rw [hp2_r, hp1_l]
  · intro g
    dsimp only
    rw [hp1_r, hp2_l]
  · intro a g
    dsimp only
    rw [hp1_h, hp2Inv_h]
  · intro a g
    dsimp only
    rw [hp2_h, hp1Inv_h]

lemma part3b_core {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (x1 x2 : Ob)
    (e : ∀ c : Ob, Hom x1 c → Hom x2 c)
    (eInv : ∀ c : Ob, Hom x2 c → Hom x1 c)
    (hcat : IsCategory Hom cid ccomp)
    (hl : ∀ (c : Ob) (h : Hom x1 c), eInv c (e c h) = h)
    (hr : ∀ (c : Ob) (h : Hom x2 c), e c (eInv c h) = h)
    (hnat : ∀ {c1 c2 : Ob} (f : Hom c1 c2) (h : Hom x1 c1), e c2 (ccomp f h) = ccomp f (e c1 h))
    (hnatInv : ∀ {c1 c2 : Ob} (f : Hom c1 c2) (h : Hom x2 c1), eInv c2 (ccomp f h) = ccomp f (eInv c1 h)) :
    ∃ (iso : Hom x1 x2) (isoInv : Hom x2 x1),
      ccomp isoInv iso = cid x1 ∧ ccomp iso isoInv = cid x2 := by
  rcases hcat with ⟨_, hrid, _⟩
  let iso : Hom x1 x2 := eInv x2 (cid x2)
  let isoInv : Hom x2 x1 := e x1 (cid x1)
  refine ⟨iso, isoInv, ?_, ?_⟩
  · calc
      ccomp isoInv iso = eInv x1 (ccomp isoInv (cid x2)) :=
        (hnatInv isoInv (cid x2)).symm
      _ = eInv x1 (e x1 (cid x1)) := congrArg (eInv x1) (hrid isoInv)
      _ = cid x1 := hl x1 (cid x1)
  · calc
      ccomp iso isoInv = e x2 (ccomp iso (cid x1)) :=
        (hnat iso (cid x1)).symm
      _ = e x2 (eInv x2 (cid x2)) := congrArg (e x2) (hrid iso)
      _ = cid x2 := hr x2 (cid x2)

lemma part4_core {Ob : Type} (Hom : Ob → Ob → Type)
    (cid : ∀ x : Ob, Hom x x)
    (ccomp : ∀ {x y z : Ob}, Hom y z → Hom x y → Hom x z)
    (u : Ob)
    (hcat : IsCategory Hom cid ccomp)
    (hcomm : ∀ a b : Hom u u, ccomp a b = ccomp b a) :
    (∀ (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x),
      IsPresheaf Hom cid ccomp P Pmap →
      IsEndModule Hom cid ccomp u (fun a s => Pmap a s)) ∧
    (∀ c0 : Ob,
      IsPresheaf Hom cid ccomp (fun x => Hom x c0) (fun f h => ccomp h f) ∧
      ∀ (P : Ob → Type) (Pmap : ∀ {x y : Ob}, Hom x y → P y → P x)
        (eta : ∀ x : Ob, Hom x c0 → P x),
        (∀ {x y : Ob} (f : Hom x y) (h : Hom y c0), eta x (ccomp h f) = Pmap f (eta y h)) →
        IsEndModHom (homAct Hom ccomp u c0) (fun a s => Pmap a s) (eta u)) := by
  rcases hcat with ⟨_, hrid, hassoc⟩
  refine ⟨?_, ?_⟩
  · intro P Pmap ⟨hidP, hcompP⟩
    refine ⟨?_, ?_⟩
    · intro s
      exact hidP u s
    · intro a b s
      dsimp only
      exact Eq.trans (congrArg (fun f => Pmap f s) (hcomm a b)) (hcompP b a s)
  · intro c0
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro x h
        exact hrid h
      · intro x y z g f h
        exact (hassoc h g f).symm
    · intro P Pmap eta heta a h
      unfold homAct
      exact heta a h

end OMA.P_mo_510202

theorem OMA.solution : type_of% @OMA.S_mo_510202.main :=
  ⟨OMA.P_mo_510202.part1_core,
   OMA.P_mo_510202.part2_core,
   OMA.P_mo_510202.part3a_core,
   OMA.P_mo_510202.part3b_core,
   OMA.P_mo_510202.part4_core⟩
