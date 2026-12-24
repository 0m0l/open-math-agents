import OMAStatements.S_mo_426757
namespace OMA.P_mo_426757
open OMA.S_mo_426757 List
section
lemma yb (D:LDC) {A B:D.Ob} {f g:D.Hom A B}
  (h:D.tensMap (D.id D.unitT) f=D.tensMap (D.id D.unitT) g):f=g:=by
 have h1:D.comp (D.leftUnitTInv A) (D.comp (D.tensMap (D.id D.unitT) f) (D.leftUnitT B)) =
   D.comp (D.leftUnitTInv A) (D.comp (D.tensMap (D.id D.unitT) g) (D.leftUnitT B)):=by
  rw[h]
 rw[D.leftUnitT_nat f,D.leftUnitT_nat g,←D.comp_assoc,←D.comp_assoc,
  D.leftUnitTInv_leftUnitT,D.id_comp,D.id_comp] at h1
 exact h1
lemma j4 (D:LDC) {A B:D.Ob} {f g:D.Hom A B}
  (h:D.tensMap f (D.id D.unitT)=D.tensMap g (D.id D.unitT)):f=g:=by
 have h1:D.comp (D.rightUnitTInv A) (D.comp (D.tensMap f (D.id D.unitT)) (D.rightUnitT B)) =
   D.comp (D.rightUnitTInv A) (D.comp (D.tensMap g (D.id D.unitT)) (D.rightUnitT B)):=by
  rw[h]
 rw[D.rightUnitT_nat f,D.rightUnitT_nat g,←D.comp_assoc,←D.comp_assoc,
  D.rightUnitTInv_rightUnitT,D.id_comp,D.id_comp] at h1
 exact h1
lemma zf (D:LDC) (B C:D.Ob) :
  D.comp (D.assocT D.unitT B C) (D.leftUnitT (D.tens B C)) =
   D.tensMap (D.leftUnitT B) (D.id C):=by
 have hp:=congrArg (fun k=>D.comp k (D.tensMap (D.id D.unitT) (D.leftUnitT (D.tens B C))))
  (D.pentagonT D.unitT D.unitT B C)
 rw[D.comp_assoc (D.assocT (D.tens D.unitT D.unitT) B C),D.triangleT D.unitT (D.tens B C)] at hp
 have hnat:=D.assocT_nat (D.rightUnitT D.unitT) (D.id B) (D.id C)
 rw[D.tens_id] at hnat
 rw[←hnat] at hp
 have hnat2:=D.assocT_nat (D.id D.unitT) (D.leftUnitT B) (D.id C)
 have hL:D.comp (D.tensMap (D.tensMap (D.rightUnitT D.unitT) (D.id B)) (D.id C))
   (D.assocT D.unitT B C) =
   D.comp (D.tensMap (D.assocT D.unitT D.unitT B) (D.id C))
    (D.comp (D.assocT D.unitT (D.tens D.unitT B) C)
     (D.tensMap (D.id D.unitT) (D.tensMap (D.leftUnitT B) (D.id C)))):=by
  have hsplit:D.tensMap (D.comp (D.assocT D.unitT D.unitT B) (D.tensMap (D.id D.unitT) (D.leftUnitT B))) (D.id C) =
    D.comp (D.tensMap (D.assocT D.unitT D.unitT B) (D.id C)) (D.tensMap (D.tensMap (D.id D.unitT) (D.leftUnitT B)) (D.id C)):=by
   rw[←D.tens_comp,D.id_comp]
  rw[←D.triangleT D.unitT B,hsplit,D.comp_assoc,←hnat2,←D.comp_assoc]
 rw[hL] at hp
 rw[D.comp_assoc (D.tensMap (D.assocT D.unitT D.unitT B) (D.id C)),
  D.comp_assoc (D.assocT D.unitT (D.tens D.unitT B) C),
  ←D.tens_comp,D.id_comp] at hp
 have hcancel1:∀{X Y Z:D.Ob} {f g:D.Hom Y Z} (k:D.Hom X Y) (kInv:D.Hom Y X),
   D.comp kInv k=D.id Y->D.comp k f=D.comp k g->f=g:=by
  intro X Y Z f g k kInv hk hfg
  have h2:=congrArg (D.comp kInv) hfg
  rw[←D.comp_assoc,←D.comp_assoc,hk,D.id_comp,D.id_comp] at h2
  exact h2
 have h1:=hcancel1 (D.tensMap (D.assocT D.unitT D.unitT B) (D.id C))
  (D.tensMap (D.assocTInv D.unitT D.unitT B) (D.id C))
  (by rw[←D.tens_comp,D.assocTInv_assocT,D.id_comp,D.tens_id]) hp
 have h2:=hcancel1 (D.assocT D.unitT (D.tens D.unitT B) C)
  (D.assocTInv D.unitT (D.tens D.unitT B) C) (D.assocTInv_assocT _ _ _) h1
 exact yb D h2
lemma h8 (D:LDC) :
  D.leftUnitT D.unitT=D.rightUnitT D.unitT:=by
 have hnat:=D.leftUnitT_nat (D.leftUnitT D.unitT)
 have h1:D.tensMap (D.id D.unitT) (D.leftUnitT D.unitT) =
   D.leftUnitT (D.tens D.unitT D.unitT):=by
  have h2:=congrArg (fun k=>D.comp k (D.leftUnitTInv D.unitT)) hnat
  rw[D.comp_assoc,D.comp_assoc,D.leftUnitT_inv,D.comp_id,D.comp_id] at h2
  exact h2
 have htri:=D.triangleT D.unitT D.unitT
 rw[h1,zf D D.unitT D.unitT] at htri
 exact j4 D htri
lemma c0 (D:LDC) (A B:D.Ob) :
  D.rightUnitT (D.tens A B) =
   D.comp (D.assocT A B D.unitT) (D.tensMap (D.id A) (D.rightUnitT B)):=by
 have hp:=congrArg (fun k=>D.comp k (D.tensMap (D.id A) (D.tensMap (D.id B) (D.leftUnitT D.unitT))))
  (D.pentagonT A B D.unitT D.unitT)
 have hnat:=D.assocT_nat (D.id A) (D.id B) (D.leftUnitT D.unitT)
 rw[D.tens_id] at hnat
 have hR:D.comp (D.comp (D.assocT (D.tens A B) D.unitT D.unitT) (D.assocT A B (D.tens D.unitT D.unitT)))
   (D.tensMap (D.id A) (D.tensMap (D.id B) (D.leftUnitT D.unitT))) =
   D.comp (D.tensMap (D.rightUnitT (D.tens A B)) (D.id D.unitT)) (D.assocT A B D.unitT):=by
  rw[D.comp_assoc,←hnat,←D.comp_assoc,D.triangleT (D.tens A B) D.unitT]
 rw[hR] at hp
 rw[D.comp_assoc (D.tensMap (D.assocT A B D.unitT) (D.id D.unitT)),
  D.comp_assoc (D.assocT A (D.tens B D.unitT) D.unitT),
  ←D.tens_comp,D.id_comp,D.triangleT B D.unitT] at hp
 have hnat2:=D.assocT_nat (D.id A) (D.rightUnitT B) (D.id D.unitT)
 rw[←hnat2,←D.comp_assoc,←D.tens_comp,D.id_comp] at hp
 have hcancelR:∀{X Y Z:D.Ob} {f g:D.Hom X Y} (k:D.Hom Y Z) (kInv:D.Hom Z Y),
   D.comp k kInv=D.id Y->D.comp f k=D.comp g k->f=g:=by
  intro X Y Z f g k kInv hk hfg
  have h2:=congrArg (fun m=>D.comp m kInv) hfg
  rw[D.comp_assoc,D.comp_assoc,hk,D.comp_id,D.comp_id] at h2
  exact h2
 have h1:=hcancelR (D.assocT A B D.unitT) (D.assocTInv A B D.unitT) (D.assocT_inv _ _ _) hp.symm
 exact j4 D h1
lemma xo (D:LDC) {A B:D.Ob} {f g:D.Hom A B}
  (h:D.parMap (D.id D.unitP) f=D.parMap (D.id D.unitP) g):f=g:=by
 have h1:D.comp (D.leftUnitPInv A) (D.comp (D.parMap (D.id D.unitP) f) (D.leftUnitP B)) =
   D.comp (D.leftUnitPInv A) (D.comp (D.parMap (D.id D.unitP) g) (D.leftUnitP B)):=by
  rw[h]
 rw[D.leftUnitP_nat f,D.leftUnitP_nat g,←D.comp_assoc,←D.comp_assoc,
  D.leftUnitPInv_leftUnitP,D.id_comp,D.id_comp] at h1
 exact h1
lemma i6 (D:LDC) {A B:D.Ob} {f g:D.Hom A B}
  (h:D.parMap f (D.id D.unitP)=D.parMap g (D.id D.unitP)):f=g:=by
 have h1:D.comp (D.rightUnitPInv A) (D.comp (D.parMap f (D.id D.unitP)) (D.rightUnitP B)) =
   D.comp (D.rightUnitPInv A) (D.comp (D.parMap g (D.id D.unitP)) (D.rightUnitP B)):=by
  rw[h]
 rw[D.rightUnitP_nat f,D.rightUnitP_nat g,←D.comp_assoc,←D.comp_assoc,
  D.rightUnitPInv_rightUnitP,D.id_comp,D.id_comp] at h1
 exact h1
lemma ze (D:LDC) (B C:D.Ob) :
  D.comp (D.assocP D.unitP B C) (D.leftUnitP (D.par B C)) =
   D.parMap (D.leftUnitP B) (D.id C):=by
 have hp:=congrArg (fun k=>D.comp k (D.parMap (D.id D.unitP) (D.leftUnitP (D.par B C))))
  (D.pentagonP D.unitP D.unitP B C)
 rw[D.comp_assoc (D.assocP (D.par D.unitP D.unitP) B C),D.triangleP D.unitP (D.par B C)] at hp
 have hnat:=D.assocP_nat (D.rightUnitP D.unitP) (D.id B) (D.id C)
 rw[D.par_id] at hnat
 rw[←hnat] at hp
 have hnat2:=D.assocP_nat (D.id D.unitP) (D.leftUnitP B) (D.id C)
 have hL:D.comp (D.parMap (D.parMap (D.rightUnitP D.unitP) (D.id B)) (D.id C))
   (D.assocP D.unitP B C) =
   D.comp (D.parMap (D.assocP D.unitP D.unitP B) (D.id C))
    (D.comp (D.assocP D.unitP (D.par D.unitP B) C)
     (D.parMap (D.id D.unitP) (D.parMap (D.leftUnitP B) (D.id C)))):=by
  have hsplit:D.parMap (D.comp (D.assocP D.unitP D.unitP B) (D.parMap (D.id D.unitP) (D.leftUnitP B))) (D.id C) =
    D.comp (D.parMap (D.assocP D.unitP D.unitP B) (D.id C)) (D.parMap (D.parMap (D.id D.unitP) (D.leftUnitP B)) (D.id C)):=by
   rw[←D.par_comp,D.id_comp]
  rw[←D.triangleP D.unitP B,hsplit,D.comp_assoc,←hnat2,←D.comp_assoc]
 rw[hL] at hp
 rw[D.comp_assoc (D.parMap (D.assocP D.unitP D.unitP B) (D.id C)),
  D.comp_assoc (D.assocP D.unitP (D.par D.unitP B) C),
  ←D.par_comp,D.id_comp] at hp
 have hcancel1:∀{X Y Z:D.Ob} {f g:D.Hom Y Z} (k:D.Hom X Y) (kInv:D.Hom Y X),
   D.comp kInv k=D.id Y->D.comp k f=D.comp k g->f=g:=by
  intro X Y Z f g k kInv hk hfg
  have h2:=congrArg (D.comp kInv) hfg
  rw[←D.comp_assoc,←D.comp_assoc,hk,D.id_comp,D.id_comp] at h2
  exact h2
 have h1:=hcancel1 (D.parMap (D.assocP D.unitP D.unitP B) (D.id C))
  (D.parMap (D.assocPInv D.unitP D.unitP B) (D.id C))
  (by rw[←D.par_comp,D.assocPInv_assocP,D.id_comp,D.par_id]) hp
 have h2:=hcancel1 (D.assocP D.unitP (D.par D.unitP B) C)
  (D.assocPInv D.unitP (D.par D.unitP B) C) (D.assocPInv_assocP _ _ _) h1
 exact xo D h2
lemma h9 (D:LDC) :
  D.leftUnitP D.unitP=D.rightUnitP D.unitP:=by
 have hnat:=D.leftUnitP_nat (D.leftUnitP D.unitP)
 have h1:D.parMap (D.id D.unitP) (D.leftUnitP D.unitP) =
   D.leftUnitP (D.par D.unitP D.unitP):=by
  have h2:=congrArg (fun k=>D.comp k (D.leftUnitPInv D.unitP)) hnat
  rw[D.comp_assoc,D.comp_assoc,D.leftUnitP_inv,D.comp_id,D.comp_id] at h2
  exact h2
 have htri:=D.triangleP D.unitP D.unitP
 rw[h1,ze D D.unitP D.unitP] at htri
 exact i6 D htri
lemma b1 (D:LDC) (A B:D.Ob) :
  D.rightUnitP (D.par A B) =
   D.comp (D.assocP A B D.unitP) (D.parMap (D.id A) (D.rightUnitP B)):=by
 have hp:=congrArg (fun k=>D.comp k (D.parMap (D.id A) (D.parMap (D.id B) (D.leftUnitP D.unitP))))
  (D.pentagonP A B D.unitP D.unitP)
 have hnat:=D.assocP_nat (D.id A) (D.id B) (D.leftUnitP D.unitP)
 rw[D.par_id] at hnat
 have hR:D.comp (D.comp (D.assocP (D.par A B) D.unitP D.unitP) (D.assocP A B (D.par D.unitP D.unitP)))
   (D.parMap (D.id A) (D.parMap (D.id B) (D.leftUnitP D.unitP))) =
   D.comp (D.parMap (D.rightUnitP (D.par A B)) (D.id D.unitP)) (D.assocP A B D.unitP):=by
  rw[D.comp_assoc,←hnat,←D.comp_assoc,D.triangleP (D.par A B) D.unitP]
 rw[hR] at hp
 rw[D.comp_assoc (D.parMap (D.assocP A B D.unitP) (D.id D.unitP)),
  D.comp_assoc (D.assocP A (D.par B D.unitP) D.unitP),
  ←D.par_comp,D.id_comp,D.triangleP B D.unitP] at hp
 have hnat2:=D.assocP_nat (D.id A) (D.rightUnitP B) (D.id D.unitP)
 rw[←hnat2,←D.comp_assoc,←D.par_comp,D.id_comp] at hp
 have hcancelR:∀{X Y Z:D.Ob} {f g:D.Hom X Y} (k:D.Hom Y Z) (kInv:D.Hom Z Y),
   D.comp k kInv=D.id Y->D.comp f k=D.comp g k->f=g:=by
  intro X Y Z f g k kInv hk hfg
  have h2:=congrArg (fun m=>D.comp m kInv) hfg
  rw[D.comp_assoc,D.comp_assoc,hk,D.comp_id,D.comp_id] at h2
  exact h2
 have h1:=hcancelR (D.assocP A B D.unitP) (D.assocPInv A B D.unitP) (D.assocP_inv _ _ _) hp.symm
 exact i6 D h1
lemma w9 (D:LDC) (Γ₁ Γ₂:List D.Ob) :
  D.comp (tensSplit D Γ₁ Γ₂) (tensJoin D Γ₁ Γ₂)=D.id (tensList D (Γ₁++Γ₂)):=by
 induction Γ₁ with
 | nil=>exact D.leftUnitTInv_leftUnitT (tensList D Γ₂)
 | cons A Γ₁ ih =>
  dsimp[tensSplit,tensJoin,tensList]
  rw[D.comp_assoc]
  have h1:D.comp (D.assocTInv A (tensList D Γ₁) (tensList D Γ₂))
    (D.comp (D.assocT A (tensList D Γ₁) (tensList D Γ₂))
     (D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂))) =
    D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂):=by
   rw[←D.comp_assoc,D.assocTInv_assocT,D.id_comp]
  rw[h1,←D.tens_comp,D.id_comp,ih,D.tens_id]
lemma w6 (D:LDC) (Γ₁ Γ₂:List D.Ob) :
  D.comp (tensJoin D Γ₁ Γ₂) (tensSplit D Γ₁ Γ₂) =
   D.id (D.tens (tensList D Γ₁) (tensList D Γ₂)):=by
 induction Γ₁ with
 | nil=>exact D.leftUnitT_inv (tensList D Γ₂)
 | cons A Γ₁ ih =>
  dsimp[tensSplit,tensJoin,tensList]
  rw[D.comp_assoc]
  have h1:D.comp (D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂))
    (D.comp (D.tensMap (D.id A) (tensSplit D Γ₁ Γ₂))
     (D.assocTInv A (tensList D Γ₁) (tensList D Γ₂))) =
    D.assocTInv A (tensList D Γ₁) (tensList D Γ₂):=by
   rw[←D.comp_assoc,←D.tens_comp,D.id_comp,ih,D.tens_id,D.id_comp]
  rw[h1,D.assocT_inv]
lemma v8 (D:LDC) (Δ₁ Δ₂:List D.Ob) :
  D.comp (parSplit D Δ₁ Δ₂) (parJoin D Δ₁ Δ₂)=D.id (parList D (Δ₁++Δ₂)):=by
 induction Δ₁ with
 | nil=>exact D.leftUnitPInv_leftUnitP (parList D Δ₂)
 | cons A Δ₁ ih =>
  dsimp[parSplit,parJoin,parList]
  rw[D.comp_assoc]
  have h1:D.comp (D.assocPInv A (parList D Δ₁) (parList D Δ₂))
    (D.comp (D.assocP A (parList D Δ₁) (parList D Δ₂))
     (D.parMap (D.id A) (parJoin D Δ₁ Δ₂))) =
    D.parMap (D.id A) (parJoin D Δ₁ Δ₂):=by
   rw[←D.comp_assoc,D.assocPInv_assocP,D.id_comp]
  rw[h1,←D.par_comp,D.id_comp,ih,D.par_id]
lemma v6 (D:LDC) (Δ₁ Δ₂:List D.Ob) :
  D.comp (parJoin D Δ₁ Δ₂) (parSplit D Δ₁ Δ₂) =
   D.id (D.par (parList D Δ₁) (parList D Δ₂)):=by
 induction Δ₁ with
 | nil=>exact D.leftUnitP_inv (parList D Δ₂)
 | cons A Δ₁ ih =>
  dsimp[parSplit,parJoin,parList]
  rw[D.comp_assoc]
  have h1:D.comp (D.parMap (D.id A) (parJoin D Δ₁ Δ₂))
    (D.comp (D.parMap (D.id A) (parSplit D Δ₁ Δ₂))
     (D.assocPInv A (parList D Δ₁) (parList D Δ₂))) =
    D.assocPInv A (parList D Δ₁) (parList D Δ₂):=by
   rw[←D.comp_assoc,←D.par_comp,D.id_comp,ih,D.par_id,D.id_comp]
  rw[h1,D.assocP_inv]
lemma p3 (D:LDC) (Γ:List D.Ob) :
  D.rightUnitT (tensList D Γ) =
   castHom D rfl (congrArg (tensList D) (append_nil Γ)) (tensJoin D Γ []):=by
 induction Γ with
 | nil =>
  dsimp[tensJoin,tensList,castHom]
  exact (h8 D).symm
 | cons A Γ ih =>
  dsimp[tensJoin,tensList]
  rw[c0 D A (tensList D Γ),ih]
  have haux:∀(L:List D.Ob) (h:Γ++[]=L)
    (k:D.Hom (D.tens (tensList D Γ) D.unitT) (tensList D (Γ++[]))),
    D.comp (D.assocT A (tensList D Γ) D.unitT) (D.tensMap (D.id A) (castHom D rfl (congrArg (tensList D) h) k)) =
     castHom D rfl (congrArg (tensList D) (congrArg (List.cons A) h))
      (D.comp (D.assocT A (tensList D Γ) D.unitT) (D.tensMap (D.id A) k)):=by
   intro L h k;subst h;rfl
  exact haux Γ (append_nil Γ) (tensJoin D Γ [])
lemma s5 (D:LDC) (Γ:List D.Ob) :
  D.rightUnitTInv (tensList D Γ) =
   castHom D (congrArg (tensList D) (append_nil Γ)) rfl (tensSplit D Γ []):=by
 have h1:=p3 D Γ
 have h2:=w6 D Γ []
 have haux:∀(L:List D.Ob) (h:Γ++[]=L)
   (j:D.Hom (D.tens (tensList D Γ) D.unitT) (tensList D (Γ++[])))
   (s:D.Hom (tensList D (Γ++[])) (D.tens (tensList D Γ) D.unitT)),
   D.comp j s=D.id (D.tens (tensList D Γ) D.unitT) ->
    D.comp (castHom D rfl (congrArg (tensList D) h) j) (castHom D (congrArg (tensList D) h) rfl s) =
     D.id (D.tens (tensList D Γ) D.unitT):=by
  intro L h j s hjs;subst h;exact hjs
 have h3:=haux Γ (append_nil Γ) (tensJoin D Γ []) (tensSplit D Γ []) h2
 change D.comp (castHom D rfl (congrArg (tensList D) (append_nil Γ)) (tensJoin D Γ []))
   (castHom D (congrArg (tensList D) (append_nil Γ)) rfl (tensSplit D Γ []))=_ at h3
 rw[←h1] at h3
 have h4:=congrArg (D.comp (D.rightUnitTInv (tensList D Γ))) h3
 have h5:D.comp (D.comp (D.rightUnitTInv (tensList D Γ)) (D.rightUnitT (tensList D Γ)))
   (castHom D (congrArg (tensList D) (append_nil Γ)) rfl (tensSplit D Γ [])) =
   D.comp (D.rightUnitTInv (tensList D Γ)) (D.id (D.tens (tensList D Γ) D.unitT)):=by
  rw[D.comp_assoc];exact h4
 rw[D.rightUnitTInv_rightUnitT,D.id_comp,D.comp_id] at h5
 exact h5.symm
lemma r4 (D:LDC) (Δ:List D.Ob) :
  D.rightUnitP (parList D Δ) =
   castHom D rfl (congrArg (parList D) (append_nil Δ)) (parJoin D Δ []):=by
 induction Δ with
 | nil =>
  dsimp[parJoin,parList,castHom]
  exact (h9 D).symm
 | cons A Δ ih =>
  dsimp[parJoin,parList]
  rw[b1 D A (parList D Δ),ih]
  have haux:∀(L:List D.Ob) (h:Δ++[]=L)
    (k:D.Hom (D.par (parList D Δ) D.unitP) (parList D (Δ++[]))),
    D.comp (D.assocP A (parList D Δ) D.unitP) (D.parMap (D.id A) (castHom D rfl (congrArg (parList D) h) k)) =
     castHom D rfl (congrArg (parList D) (congrArg (List.cons A) h))
      (D.comp (D.assocP A (parList D Δ) D.unitP) (D.parMap (D.id A) k)):=by
   intro L h k;subst h;rfl
  exact haux Δ (append_nil Δ) (parJoin D Δ [])
lemma n3 (D:LDC) (Δ:List D.Ob) :
  D.rightUnitPInv (parList D Δ) =
   castHom D (congrArg (parList D) (append_nil Δ)) rfl (parSplit D Δ []):=by
 have h1:=r4 D Δ
 have h2:=v6 D Δ []
 have haux:∀(L:List D.Ob) (h:Δ++[]=L)
   (j:D.Hom (D.par (parList D Δ) D.unitP) (parList D (Δ++[])))
   (s:D.Hom (parList D (Δ++[])) (D.par (parList D Δ) D.unitP)),
   D.comp j s=D.id (D.par (parList D Δ) D.unitP) ->
    D.comp (castHom D rfl (congrArg (parList D) h) j) (castHom D (congrArg (parList D) h) rfl s) =
     D.id (D.par (parList D Δ) D.unitP):=by
  intro L h j s hjs;subst h;exact hjs
 have h3:=haux Δ (append_nil Δ) (parJoin D Δ []) (parSplit D Δ []) h2
 change D.comp (castHom D rfl (congrArg (parList D) (append_nil Δ)) (parJoin D Δ []))
   (castHom D (congrArg (parList D) (append_nil Δ)) rfl (parSplit D Δ []))=_ at h3
 rw[←h1] at h3
 have h4:=congrArg (D.comp (D.rightUnitPInv (parList D Δ))) h3
 have h5:D.comp (D.comp (D.rightUnitPInv (parList D Δ)) (D.rightUnitP (parList D Δ)))
   (castHom D (congrArg (parList D) (append_nil Δ)) rfl (parSplit D Δ [])) =
   D.comp (D.rightUnitPInv (parList D Δ)) (D.id (D.par (parList D Δ) D.unitP)):=by
  rw[D.comp_assoc];exact h4
 rw[D.rightUnitPInv_rightUnitP,D.id_comp,D.comp_id] at h5
 exact h5.symm
lemma j5 (D:LDC) (Γ₁ Γ₂ Γ₃:List D.Ob) :
  D.comp (D.assocT (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃))
    (D.comp (D.tensMap (D.id (tensList D Γ₁)) (tensJoin D Γ₂ Γ₃)) (tensJoin D Γ₁ (Γ₂++Γ₃))) =
   D.comp (D.tensMap (tensJoin D Γ₁ Γ₂) (D.id (tensList D Γ₃)))
    (castHom D rfl (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) (tensJoin D (Γ₁++Γ₂) Γ₃)):=by
 induction Γ₁ with
 | nil =>
  dsimp[tensJoin,tensList,castHom]
  have h1:=D.leftUnitT_nat (tensJoin D Γ₂ Γ₃)
  rw[h1,←D.comp_assoc,zf D (tensList D Γ₂) (tensList D Γ₃)]
 | cons A Γ₁ ih =>
  dsimp[tensJoin,tensList]
  have hp:=D.pentagonT A (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃)
  have hnat1:=D.assocT_nat (D.id A) (tensJoin D Γ₁ Γ₂) (D.id (tensList D Γ₃))
  have hnat2:=D.assocT_nat (D.id A) (D.id (tensList D Γ₁)) (tensJoin D Γ₂ Γ₃)
  rw[D.tens_id] at hnat2
  have htcomp:∀{X Y Z:D.Ob} (f:D.Hom X Y) (g:D.Hom Y Z),
    D.tensMap (D.id A) (D.comp f g)=D.comp (D.tensMap (D.id A) f) (D.tensMap (D.id A) g):=by
   intro X Y Z f g;rw[←D.tens_comp,D.id_comp]
  have htcompR:∀{X Y Z:D.Ob} (f:D.Hom X Y) (g:D.Hom Y Z) (W:D.Ob),
    D.tensMap (D.comp f g) (D.id W)=D.comp (D.tensMap f (D.id W)) (D.tensMap g (D.id W)):=by
   intro X Y Z f g W;rw[←D.tens_comp,D.id_comp]
  have hih:=congrArg (D.tensMap (D.id A)) ih
  rw[htcomp,htcomp,htcomp] at hih
  have haux:∀(L:List D.Ob) (h:(Γ₁++Γ₂)++Γ₃=L)
    (f:D.Hom (D.tens (D.tens A (tensList D Γ₁)) (tensList D Γ₂)) (D.tens A (tensList D (Γ₁++Γ₂))))
    (k:D.Hom (D.tens (tensList D (Γ₁++Γ₂)) (tensList D Γ₃)) (tensList D ((Γ₁++Γ₂)++Γ₃))),
    D.comp (D.tensMap f (D.id (tensList D Γ₃)))
      (D.comp (D.assocT A (tensList D (Γ₁++Γ₂)) (tensList D Γ₃))
       (D.tensMap (D.id A) (castHom D rfl (congrArg (tensList D) h) k))) =
     D.comp (D.tensMap f (D.id (tensList D Γ₃)))
      (castHom D rfl (congrArg (tensList D) (congrArg (List.cons A) h))
       (D.comp (D.assocT A (tensList D (Γ₁++Γ₂)) (tensList D Γ₃)) (D.tensMap (D.id A) k))):=by
   intro L h f k;subst h;rfl
  have hc :=
   calc
    D.comp (D.assocT (D.tens A (tensList D Γ₁)) (tensList D Γ₂) (tensList D Γ₃))
     (D.comp (D.tensMap (D.id (D.tens A (tensList D Γ₁))) (tensJoin D Γ₂ Γ₃))
      (D.comp (D.assocT A (tensList D Γ₁) (tensList D (Γ₂++Γ₃))) (D.tensMap (D.id A) (tensJoin D Γ₁ (Γ₂++Γ₃)))))
    _=D.comp (D.assocT (D.tens A (tensList D Γ₁)) (tensList D Γ₂) (tensList D Γ₃))
     (D.comp (D.comp (D.tensMap (D.id (D.tens A (tensList D Γ₁))) (tensJoin D Γ₂ Γ₃))
      (D.assocT A (tensList D Γ₁) (tensList D (Γ₂++Γ₃))))
      (D.tensMap (D.id A) (tensJoin D Γ₁ (Γ₂++Γ₃)))):=by rw[D.comp_assoc (D.tensMap _ _)]
    _=D.comp (D.assocT (D.tens A (tensList D Γ₁)) (tensList D Γ₂) (tensList D Γ₃))
     (D.comp (D.assocT A (tensList D Γ₁) (D.tens (tensList D Γ₂) (tensList D Γ₃)))
      (D.comp (D.tensMap (D.id A) (D.tensMap (D.id (tensList D Γ₁)) (tensJoin D Γ₂ Γ₃)))
       (D.tensMap (D.id A) (tensJoin D Γ₁ (Γ₂++Γ₃))))):=by rw[hnat2,D.comp_assoc]
    _=D.comp (D.comp (D.assocT (D.tens A (tensList D Γ₁)) (tensList D Γ₂) (tensList D Γ₃))
      (D.assocT A (tensList D Γ₁) (D.tens (tensList D Γ₂) (tensList D Γ₃))))
      (D.comp (D.tensMap (D.id A) (D.tensMap (D.id (tensList D Γ₁)) (tensJoin D Γ₂ Γ₃)))
       (D.tensMap (D.id A) (tensJoin D Γ₁ (Γ₂++Γ₃)))):=by rw[D.comp_assoc]
    _=D.comp (D.tensMap (D.assocT A (tensList D Γ₁) (tensList D Γ₂)) (D.id (tensList D Γ₃)))
     (D.comp (D.assocT A (D.tens (tensList D Γ₁) (tensList D Γ₂)) (tensList D Γ₃))
      (D.comp (D.tensMap (D.id A) (D.assocT (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃)))
       (D.comp (D.tensMap (D.id A) (D.tensMap (D.id (tensList D Γ₁)) (tensJoin D Γ₂ Γ₃)))
        (D.tensMap (D.id A) (tensJoin D Γ₁ (Γ₂++Γ₃)))))):=by rw[←hp,D.comp_assoc,D.comp_assoc]
    _=D.comp (D.tensMap (D.assocT A (tensList D Γ₁) (tensList D Γ₂)) (D.id (tensList D Γ₃)))
     (D.comp (D.assocT A (D.tens (tensList D Γ₁) (tensList D Γ₂)) (tensList D Γ₃))
      (D.comp (D.tensMap (D.id A) (D.tensMap (tensJoin D Γ₁ Γ₂) (D.id (tensList D Γ₃))))
       (D.tensMap (D.id A) (castHom D rfl (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) (tensJoin D (Γ₁++Γ₂) Γ₃))))):=by rw[hih]
    _=D.comp (D.tensMap (D.assocT A (tensList D Γ₁) (tensList D Γ₂)) (D.id (tensList D Γ₃)))
     (D.comp (D.tensMap (D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂)) (D.id (tensList D Γ₃)))
      (D.comp (D.assocT A (tensList D (Γ₁++Γ₂)) (tensList D Γ₃))
       (D.tensMap (D.id A) (castHom D rfl (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) (tensJoin D (Γ₁++Γ₂) Γ₃))))):=by
     rw[←D.comp_assoc (D.assocT A (D.tens (tensList D Γ₁) (tensList D Γ₂)) (tensList D Γ₃)),←hnat1,D.comp_assoc]
    _=D.comp (D.tensMap (D.comp (D.assocT A (tensList D Γ₁) (tensList D Γ₂)) (D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂))) (D.id (tensList D Γ₃)))
     (D.comp (D.assocT A (tensList D (Γ₁++Γ₂)) (tensList D Γ₃))
      (D.tensMap (D.id A) (castHom D rfl (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) (tensJoin D (Γ₁++Γ₂) Γ₃)))):=by
     rw[←D.comp_assoc (D.tensMap (D.assocT _ _ _) _),←htcompR]
  exact hc.trans (haux (Γ₁++(Γ₂++Γ₃)) (append_assoc Γ₁ Γ₂ Γ₃)
   (D.comp (D.assocT A (tensList D Γ₁) (tensList D Γ₂)) (D.tensMap (D.id A) (tensJoin D Γ₁ Γ₂)))
   (tensJoin D (Γ₁++Γ₂) Γ₃))
lemma l3 (D:LDC) (Δ₁ Δ₂ Δ₃:List D.Ob) :
  D.comp (D.assocP (parList D Δ₁) (parList D Δ₂) (parList D Δ₃))
    (D.comp (D.parMap (D.id (parList D Δ₁)) (parJoin D Δ₂ Δ₃)) (parJoin D Δ₁ (Δ₂++Δ₃))) =
   D.comp (D.parMap (parJoin D Δ₁ Δ₂) (D.id (parList D Δ₃)))
    (castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) (parJoin D (Δ₁++Δ₂) Δ₃)):=by
 induction Δ₁ with
 | nil =>
  dsimp[parJoin,parList,castHom]
  have h1:=D.leftUnitP_nat (parJoin D Δ₂ Δ₃)
  rw[h1,←D.comp_assoc,ze D (parList D Δ₂) (parList D Δ₃)]
 | cons A Δ₁ ih =>
  dsimp[parJoin,parList]
  have hp:=D.pentagonP A (parList D Δ₁) (parList D Δ₂) (parList D Δ₃)
  have hnat1:=D.assocP_nat (D.id A) (parJoin D Δ₁ Δ₂) (D.id (parList D Δ₃))
  have hnat2:=D.assocP_nat (D.id A) (D.id (parList D Δ₁)) (parJoin D Δ₂ Δ₃)
  rw[D.par_id] at hnat2
  have hpcomp:∀{X Y Z:D.Ob} (f:D.Hom X Y) (g:D.Hom Y Z),
    D.parMap (D.id A) (D.comp f g)=D.comp (D.parMap (D.id A) f) (D.parMap (D.id A) g):=by
   intro X Y Z f g;rw[←D.par_comp,D.id_comp]
  have hpcompR:∀{X Y Z:D.Ob} (f:D.Hom X Y) (g:D.Hom Y Z) (W:D.Ob),
    D.parMap (D.comp f g) (D.id W)=D.comp (D.parMap f (D.id W)) (D.parMap g (D.id W)):=by
   intro X Y Z f g W;rw[←D.par_comp,D.id_comp]
  have hih:=congrArg (D.parMap (D.id A)) ih
  rw[hpcomp,hpcomp,hpcomp] at hih
  have haux:∀(L:List D.Ob) (h:(Δ₁++Δ₂)++Δ₃=L)
    (f:D.Hom (D.par (D.par A (parList D Δ₁)) (parList D Δ₂)) (D.par A (parList D (Δ₁++Δ₂))))
    (k:D.Hom (D.par (parList D (Δ₁++Δ₂)) (parList D Δ₃)) (parList D ((Δ₁++Δ₂)++Δ₃))),
    D.comp (D.parMap f (D.id (parList D Δ₃)))
      (D.comp (D.assocP A (parList D (Δ₁++Δ₂)) (parList D Δ₃))
       (D.parMap (D.id A) (castHom D rfl (congrArg (parList D) h) k))) =
     D.comp (D.parMap f (D.id (parList D Δ₃)))
      (castHom D rfl (congrArg (parList D) (congrArg (List.cons A) h))
       (D.comp (D.assocP A (parList D (Δ₁++Δ₂)) (parList D Δ₃)) (D.parMap (D.id A) k))):=by
   intro L h f k;subst h;rfl
  have hc :=
   calc
    D.comp (D.assocP (D.par A (parList D Δ₁)) (parList D Δ₂) (parList D Δ₃))
     (D.comp (D.parMap (D.id (D.par A (parList D Δ₁))) (parJoin D Δ₂ Δ₃))
      (D.comp (D.assocP A (parList D Δ₁) (parList D (Δ₂++Δ₃))) (D.parMap (D.id A) (parJoin D Δ₁ (Δ₂++Δ₃)))))
    _=D.comp (D.assocP (D.par A (parList D Δ₁)) (parList D Δ₂) (parList D Δ₃))
     (D.comp (D.comp (D.parMap (D.id (D.par A (parList D Δ₁))) (parJoin D Δ₂ Δ₃))
      (D.assocP A (parList D Δ₁) (parList D (Δ₂++Δ₃))))
      (D.parMap (D.id A) (parJoin D Δ₁ (Δ₂++Δ₃)))):=by rw[D.comp_assoc (D.parMap _ _)]
    _=D.comp (D.assocP (D.par A (parList D Δ₁)) (parList D Δ₂) (parList D Δ₃))
     (D.comp (D.assocP A (parList D Δ₁) (D.par (parList D Δ₂) (parList D Δ₃)))
      (D.comp (D.parMap (D.id A) (D.parMap (D.id (parList D Δ₁)) (parJoin D Δ₂ Δ₃)))
       (D.parMap (D.id A) (parJoin D Δ₁ (Δ₂++Δ₃))))):=by rw[hnat2,D.comp_assoc]
    _=D.comp (D.comp (D.assocP (D.par A (parList D Δ₁)) (parList D Δ₂) (parList D Δ₃))
      (D.assocP A (parList D Δ₁) (D.par (parList D Δ₂) (parList D Δ₃))))
      (D.comp (D.parMap (D.id A) (D.parMap (D.id (parList D Δ₁)) (parJoin D Δ₂ Δ₃)))
       (D.parMap (D.id A) (parJoin D Δ₁ (Δ₂++Δ₃)))):=by rw[D.comp_assoc]
    _=D.comp (D.parMap (D.assocP A (parList D Δ₁) (parList D Δ₂)) (D.id (parList D Δ₃)))
     (D.comp (D.assocP A (D.par (parList D Δ₁) (parList D Δ₂)) (parList D Δ₃))
      (D.comp (D.parMap (D.id A) (D.assocP (parList D Δ₁) (parList D Δ₂) (parList D Δ₃)))
       (D.comp (D.parMap (D.id A) (D.parMap (D.id (parList D Δ₁)) (parJoin D Δ₂ Δ₃)))
        (D.parMap (D.id A) (parJoin D Δ₁ (Δ₂++Δ₃)))))):=by rw[←hp,D.comp_assoc,D.comp_assoc]
    _=D.comp (D.parMap (D.assocP A (parList D Δ₁) (parList D Δ₂)) (D.id (parList D Δ₃)))
     (D.comp (D.assocP A (D.par (parList D Δ₁) (parList D Δ₂)) (parList D Δ₃))
      (D.comp (D.parMap (D.id A) (D.parMap (parJoin D Δ₁ Δ₂) (D.id (parList D Δ₃))))
       (D.parMap (D.id A) (castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) (parJoin D (Δ₁++Δ₂) Δ₃))))):=by rw[hih]
    _=D.comp (D.parMap (D.assocP A (parList D Δ₁) (parList D Δ₂)) (D.id (parList D Δ₃)))
     (D.comp (D.parMap (D.parMap (D.id A) (parJoin D Δ₁ Δ₂)) (D.id (parList D Δ₃)))
      (D.comp (D.assocP A (parList D (Δ₁++Δ₂)) (parList D Δ₃))
       (D.parMap (D.id A) (castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) (parJoin D (Δ₁++Δ₂) Δ₃))))):=by
     rw[←D.comp_assoc (D.assocP A (D.par (parList D Δ₁) (parList D Δ₂)) (parList D Δ₃)),←hnat1,D.comp_assoc]
    _=D.comp (D.parMap (D.comp (D.assocP A (parList D Δ₁) (parList D Δ₂)) (D.parMap (D.id A) (parJoin D Δ₁ Δ₂))) (D.id (parList D Δ₃)))
     (D.comp (D.assocP A (parList D (Δ₁++Δ₂)) (parList D Δ₃))
      (D.parMap (D.id A) (castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) (parJoin D (Δ₁++Δ₂) Δ₃)))):=by
     rw[←D.comp_assoc (D.parMap (D.assocP _ _ _) _),←hpcompR]
  exact hc.trans (haux (Δ₁++(Δ₂++Δ₃)) (append_assoc Δ₁ Δ₂ Δ₃)
   (D.comp (D.assocP A (parList D Δ₁) (parList D Δ₂)) (D.parMap (D.id A) (parJoin D Δ₁ Δ₂)))
   (parJoin D (Δ₁++Δ₂) Δ₃))
end
section
lemma m1 (D:LDC) (Γ₁ Γ₂ Γ₃:List D.Ob) :
  D.comp (castHom D (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) rfl (tensSplit D (Γ₁++Γ₂) Γ₃))
    (D.tensMap (tensSplit D Γ₁ Γ₂) (D.id (tensList D Γ₃))) =
   D.comp (tensSplit D Γ₁ (Γ₂++Γ₃))
    (D.comp (D.tensMap (D.id (tensList D Γ₁)) (tensSplit D Γ₂ Γ₃))
     (D.assocTInv (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃))):=by
 have hj:=j5 D Γ₁ Γ₂ Γ₃
 have h1:D.comp (tensSplit D Γ₁ (Γ₂++Γ₃))
   (D.comp (D.tensMap (D.id (tensList D Γ₁)) (tensSplit D Γ₂ Γ₃))
    (D.comp (D.assocTInv (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃))
     (D.comp (D.assocT (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃))
      (D.comp (D.tensMap (D.id (tensList D Γ₁)) (tensJoin D Γ₂ Γ₃)) (tensJoin D Γ₁ (Γ₂++Γ₃)))))) =
   D.id (tensList D (Γ₁++(Γ₂++Γ₃))):=by
  rw[←D.comp_assoc (D.assocTInv _ _ _),D.assocTInv_assocT,D.id_comp,
   ←D.comp_assoc (D.tensMap _ _),←D.tens_comp,D.id_comp,w9,D.tens_id,
   D.id_comp,w9]
 rw[hj] at h1
 have h2:D.comp (D.comp (tensSplit D Γ₁ (Γ₂++Γ₃))
   (D.comp (D.tensMap (D.id (tensList D Γ₁)) (tensSplit D Γ₂ Γ₃))
    (D.assocTInv (tensList D Γ₁) (tensList D Γ₂) (tensList D Γ₃))))
   (D.comp (D.tensMap (tensJoin D Γ₁ Γ₂) (D.id (tensList D Γ₃)))
    (castHom D rfl (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) (tensJoin D (Γ₁++Γ₂) Γ₃))) =
   D.id (tensList D (Γ₁++(Γ₂++Γ₃))):=by
  rw[D.comp_assoc (tensSplit _ _ _),D.comp_assoc (D.tensMap (D.id _) _)]
  exact h1
 have h3:=congrArg (fun k=>D.comp k (D.comp (castHom D (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) rfl (tensSplit D (Γ₁++Γ₂) Γ₃))
   (D.tensMap (tensSplit D Γ₁ Γ₂) (D.id (tensList D Γ₃))))) h2
 rw[D.id_comp] at h3
 have hinv:D.comp
   (D.comp (D.tensMap (tensJoin D Γ₁ Γ₂) (D.id (tensList D Γ₃)))
    (castHom D rfl (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) (tensJoin D (Γ₁++Γ₂) Γ₃)))
   (D.comp (castHom D (congrArg (tensList D) (append_assoc Γ₁ Γ₂ Γ₃)) rfl (tensSplit D (Γ₁++Γ₂) Γ₃))
    (D.tensMap (tensSplit D Γ₁ Γ₂) (D.id (tensList D Γ₃)))) =
   D.id (D.tens (D.tens (tensList D Γ₁) (tensList D Γ₂)) (tensList D Γ₃)):=by
  have hts:∀(L:List D.Ob) (h:(Γ₁++Γ₂)++Γ₃=L)
    (j:D.Hom (D.tens (tensList D (Γ₁++Γ₂)) (tensList D Γ₃)) (tensList D ((Γ₁++Γ₂)++Γ₃)))
    (s:D.Hom (tensList D ((Γ₁++Γ₂)++Γ₃)) (D.tens (tensList D (Γ₁++Γ₂)) (tensList D Γ₃))),
    D.comp j s=D.id _ ->
     D.comp (castHom D rfl (congrArg (tensList D) h) j) (castHom D (congrArg (tensList D) h) rfl s)=D.id _:=by
   intro L h j s hjs;subst h;exact hjs
  rw[D.comp_assoc (D.tensMap _ _),←D.comp_assoc (castHom D rfl _ _),
   hts _ (append_assoc Γ₁ Γ₂ Γ₃) (tensJoin D (Γ₁++Γ₂) Γ₃) (tensSplit D (Γ₁++Γ₂) Γ₃) (w6 D (Γ₁++Γ₂) Γ₃),
   D.id_comp,←D.tens_comp,w6,D.id_comp,D.tens_id]
 rw[D.comp_assoc _ _ (D.comp _ _),hinv,D.comp_id] at h3
 exact h3.symm
lemma f8 (D:LDC) (Δ₁ Δ₂ Δ₃:List D.Ob) :
  D.comp (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) rfl (parSplit D (Δ₁++Δ₂) Δ₃))
    (D.parMap (parSplit D Δ₁ Δ₂) (D.id (parList D Δ₃))) =
   D.comp (parSplit D Δ₁ (Δ₂++Δ₃))
    (D.comp (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₂ Δ₃))
     (D.assocPInv (parList D Δ₁) (parList D Δ₂) (parList D Δ₃))):=by
 have hj:=l3 D Δ₁ Δ₂ Δ₃
 have h1:D.comp (parSplit D Δ₁ (Δ₂++Δ₃))
   (D.comp (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₂ Δ₃))
    (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₂) (parList D Δ₃))
     (D.comp (D.assocP (parList D Δ₁) (parList D Δ₂) (parList D Δ₃))
      (D.comp (D.parMap (D.id (parList D Δ₁)) (parJoin D Δ₂ Δ₃)) (parJoin D Δ₁ (Δ₂++Δ₃)))))) =
   D.id (parList D (Δ₁++(Δ₂++Δ₃))):=by
  rw[←D.comp_assoc (D.assocPInv _ _ _),D.assocPInv_assocP,D.id_comp,
   ←D.comp_assoc (D.parMap _ _),←D.par_comp,D.id_comp,v8,D.par_id,
   D.id_comp,v8]
 rw[hj] at h1
 have h2:D.comp (D.comp (parSplit D Δ₁ (Δ₂++Δ₃))
   (D.comp (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₂ Δ₃))
    (D.assocPInv (parList D Δ₁) (parList D Δ₂) (parList D Δ₃))))
   (D.comp (D.parMap (parJoin D Δ₁ Δ₂) (D.id (parList D Δ₃)))
    (castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) (parJoin D (Δ₁++Δ₂) Δ₃))) =
   D.id (parList D (Δ₁++(Δ₂++Δ₃))):=by
  rw[D.comp_assoc (parSplit _ _ _),D.comp_assoc (D.parMap (D.id _) _)]
  exact h1
 have h3:=congrArg (fun k=>D.comp k (D.comp (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) rfl (parSplit D (Δ₁++Δ₂) Δ₃))
   (D.parMap (parSplit D Δ₁ Δ₂) (D.id (parList D Δ₃))))) h2
 rw[D.id_comp] at h3
 have hinv:D.comp
   (D.comp (D.parMap (parJoin D Δ₁ Δ₂) (D.id (parList D Δ₃)))
    (castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) (parJoin D (Δ₁++Δ₂) Δ₃)))
   (D.comp (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₂ Δ₃)) rfl (parSplit D (Δ₁++Δ₂) Δ₃))
    (D.parMap (parSplit D Δ₁ Δ₂) (D.id (parList D Δ₃)))) =
   D.id (D.par (D.par (parList D Δ₁) (parList D Δ₂)) (parList D Δ₃)):=by
  have hps:∀(L:List D.Ob) (h:(Δ₁++Δ₂)++Δ₃=L)
    (j:D.Hom (D.par (parList D (Δ₁++Δ₂)) (parList D Δ₃)) (parList D ((Δ₁++Δ₂)++Δ₃)))
    (s:D.Hom (parList D ((Δ₁++Δ₂)++Δ₃)) (D.par (parList D (Δ₁++Δ₂)) (parList D Δ₃))),
    D.comp j s=D.id _ ->
     D.comp (castHom D rfl (congrArg (parList D) h) j) (castHom D (congrArg (parList D) h) rfl s)=D.id _:=by
   intro L h j s hjs;subst h;exact hjs
  rw[D.comp_assoc (D.parMap _ _),←D.comp_assoc (castHom D rfl _ _),
   hps _ (append_assoc Δ₁ Δ₂ Δ₃) (parJoin D (Δ₁++Δ₂) Δ₃) (parSplit D (Δ₁++Δ₂) Δ₃) (v6 D (Δ₁++Δ₂) Δ₃),
   D.id_comp,←D.par_comp,v6,D.id_comp,D.par_id]
 rw[D.comp_assoc _ _ (D.comp _ _),hinv,D.comp_id] at h3
 exact h3.symm
def j1 (D:LDC) (A:D.Ob):D.Hom (tensList D [A]) (parList D [A]) :=
 D.comp (D.rightUnitT A) (D.rightUnitPInv A)
def s2 (D:LDC) {Γ Δ₂ S₁:List D.Ob} {X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (X :: Δ₂)))
  (g:D.Hom (tensList D (S₁++[X])) (parList D Psi)) :
  D.Hom (tensList D (S₁++Γ)) (parList D (Psi++Δ₂)) :=
 let step1:=D.tensMap (D.id (tensList D S₁)) f
 let step2:=D.distL (tensList D S₁) X (parList D Δ₂)
 let step3:=D.parMap (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X))
  (D.comp (tensJoin D S₁ [X]) g)) (D.id (parList D Δ₂))
 D.comp (tensSplit D S₁ Γ) (D.comp step1 (D.comp step2 (D.comp step3 (parJoin D Psi Δ₂))))
def s3 (D:LDC) {Γ Δ₁:List D.Ob} {X:D.Ob} {S₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X])))
  (g:D.Hom (tensList D (X :: S₂)) (parList D Psi)) :
  D.Hom (tensList D (Γ++S₂)) (parList D (Δ₁++Psi)) :=
 let step1:=D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D S₂))
 let step2:=D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D S₂))
 let step3:=D.distR (parList D Δ₁) X (tensList D S₂)
 let step4:=D.parMap (D.id (parList D Δ₁)) g
 D.comp (tensSplit D Γ S₂) (D.comp step1 (D.comp step2 (D.comp step3 (D.comp step4 (parJoin D Δ₁ Psi)))))
def z3 (D:LDC) {Γ S₁:List D.Ob} {X:D.Ob} {S₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X]))
  (g:D.Hom (tensList D (S₁++[X]++S₂)) (parList D Psi)) :
  D.Hom (tensList D (S₁++Γ++S₂)) (parList D Psi) :=
 let f':D.Hom (tensList D Γ) X:=D.comp f (D.rightUnitP X)
 let mid:D.Hom (tensList D (S₁++Γ++S₂)) (tensList D (S₁++[X]++S₂)) :=
  D.comp (tensSplit D (S₁++Γ) S₂)
   (D.comp (D.tensMap (D.comp (tensSplit D S₁ Γ) (D.tensMap (D.id _) f')) (D.id _))
    (D.comp (D.tensMap (D.tensMap (D.id _) (D.rightUnitTInv X)) (D.id _))
     (D.comp (D.tensMap (tensJoin D S₁ [X]) (D.id _))
      (tensJoin D (S₁++[X]) S₂))))
 D.comp mid g
def z9 (D:LDC) {Γ Δ₁:List D.Ob} {X:D.Ob} {Δ₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X]++Δ₂)))
  (g:D.Hom (tensList D [X]) (parList D Psi)) :
  D.Hom (tensList D Γ) (parList D (Δ₁++Psi++Δ₂)) :=
 let g':D.Hom X (parList D Psi):=D.comp (D.rightUnitTInv X) g
 let mid:D.Hom (parList D (Δ₁++[X]++Δ₂)) (parList D (Δ₁++Psi++Δ₂)) :=
  D.comp (parSplit D (Δ₁++[X]) Δ₂)
   (D.comp (D.parMap (parSplit D Δ₁ [X]) (D.id _))
    (D.comp (D.parMap (D.parMap (D.id _) (D.comp (D.rightUnitP X) g')) (D.id _))
     (D.comp (D.parMap (parJoin D Δ₁ Psi) (D.id _))
      (parJoin D (Δ₁++Psi) Δ₂))))
 D.comp f mid
def q5 (D:LDC) (A B:D.Ob):D.Hom (tensList D [A,B]) (parList D [D.tens A B]) :=
 D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitPInv (D.tens A B))
def q1 (D:LDC) {A B:D.Ob} {Γ₁ Γ₂ Δ:List D.Ob}
  (f:D.Hom (tensList D (Γ₁++[A,B]++Γ₂)) (parList D Δ)) :
  D.Hom (tensList D (Γ₁++[D.tens A B]++Γ₂)) (parList D Δ) :=
 let step:D.Hom (tensList D (Γ₁++[D.tens A B]++Γ₂)) (tensList D (Γ₁++[A,B]++Γ₂)) :=
  D.comp (tensSplit D (Γ₁++[D.tens A B]) Γ₂)
   (D.comp (D.tensMap (D.comp (tensSplit D Γ₁ [D.tens A B])
    (D.comp (D.tensMap (D.id _) (D.assocT A B D.unitT))
     (tensJoin D Γ₁ [A,B]))) (D.id _))
    (tensJoin D (Γ₁++[A,B]) Γ₂))
 D.comp step f
def b2 (D:LDC):D.Hom (tensList D []) (parList D [D.unitT]) :=
 D.rightUnitPInv D.unitT
def t6 (D:LDC) {Γ₁ Γ₂ Δ:List D.Ob}
  (f:D.Hom (tensList D (Γ₁++Γ₂)) (parList D Δ)) :
  D.Hom (tensList D (Γ₁++[D.unitT]++Γ₂)) (parList D Δ) :=
 let step:D.Hom (tensList D (Γ₁++[D.unitT]++Γ₂)) (tensList D (Γ₁++Γ₂)) :=
  D.comp (tensSplit D (Γ₁++[D.unitT]) Γ₂)
   (D.comp (D.tensMap (D.comp (tensSplit D Γ₁ [D.unitT])
    (D.comp (D.tensMap (D.id _) (D.rightUnitT D.unitT)) (D.rightUnitT (tensList D Γ₁)))) (D.id _))
    (tensJoin D Γ₁ Γ₂))
 D.comp step f
def q6 (D:LDC) (A B:D.Ob):D.Hom (tensList D [D.par A B]) (parList D [A,B]) :=
 D.comp (D.rightUnitT (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))
def q7 (D:LDC) {A B:D.Ob} {Γ Δ₁ Δ₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[A,B]++Δ₂))) :
  D.Hom (tensList D Γ) (parList D (Δ₁++[D.par A B]++Δ₂)) :=
 let step:D.Hom (parList D (Δ₁++[A,B]++Δ₂)) (parList D (Δ₁++[D.par A B]++Δ₂)) :=
  D.comp (parSplit D (Δ₁++[A,B]) Δ₂)
   (D.comp (D.parMap (D.comp (parSplit D Δ₁ [A,B])
    (D.comp (D.parMap (D.id _) (D.assocPInv A B D.unitP))
     (parJoin D Δ₁ [D.par A B]))) (D.id _))
    (parJoin D (Δ₁++[D.par A B]) Δ₂))
 D.comp f step
def b3 (D:LDC):D.Hom (tensList D [D.unitP]) (parList D []) :=
 D.rightUnitT D.unitP
def t7 (D:LDC) {Γ Δ₁ Δ₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++Δ₂))) :
  D.Hom (tensList D Γ) (parList D (Δ₁++[D.unitP]++Δ₂)) :=
 let step:D.Hom (parList D (Δ₁++Δ₂)) (parList D (Δ₁++[D.unitP]++Δ₂)) :=
  D.comp (parSplit D Δ₁ Δ₂)
   (D.comp (D.parMap (D.comp (D.rightUnitPInv (parList D Δ₁))
    (D.comp (D.parMap (D.id _) (D.rightUnitPInv D.unitP)) (parJoin D Δ₁ [D.unitP]))) (D.id _))
    (parJoin D (Δ₁++[D.unitP]) Δ₂))
 D.comp f step
lemma u6 (D:LDC) {A A' B B':D.Ob} (hA:A=A') (hB:B=B')
  (f:D.Hom A B) (g:D.Hom A' B') :
  g=castHom D hA hB f ↔ f=castHom D hA.symm hB.symm g:=by
 subst hA;subst hB;exact ⟨Eq.symm,Eq.symm⟩
lemma zj (D:LDC) {S₁:List D.Ob} {X:D.Ob} {S₂ Psi:List D.Ob}
  (g:D.Hom (tensList D (S₁++[X]++S₂)) (parList D Psi)) :
  z3 D (j1 D X) g=g:=by
 dsimp only[z3,j1]
 have hunit:D.comp (D.comp (D.rightUnitT X) (D.rightUnitPInv X)) (D.rightUnitP X)=D.rightUnitT X:=by
  rw[D.comp_assoc,D.rightUnitPInv_rightUnitP,D.comp_id]
 erw[hunit]
 have h1:D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitT X))
   (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) =
   D.id (D.tens (tensList D S₁) (D.tens X D.unitT)):=by
  rw[←D.tens_comp,D.id_comp,D.rightUnitT_inv,D.tens_id]
 have h2:D.comp (D.comp (tensSplit D S₁ [X]) (D.tensMap (D.id (tensList D S₁)) (D.rightUnitT X)))
   (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (tensJoin D S₁ [X])) =
   D.id (tensList D (S₁++[X])):=by
  erw[D.comp_assoc (tensSplit D S₁ [X]),←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.rightUnitT X)),
   h1,D.id_comp,w9]
 have h3:D.comp
   (D.tensMap (D.comp (tensSplit D S₁ [X]) (D.tensMap (D.id (tensList D S₁)) (D.rightUnitT X))) (D.id (tensList D S₂)))
   (D.comp (D.tensMap (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (D.id (tensList D S₂)))
    (D.comp (D.tensMap (tensJoin D S₁ [X]) (D.id (tensList D S₂))) (tensJoin D (S₁++[X]) S₂))) =
   tensJoin D (S₁++[X]) S₂:=by
  have h4:∀{A B C E:D.Ob} (a:D.Hom A B) (b:D.Hom B C) (c:D.Hom C A),
    D.comp a (D.comp b c)=D.id A ->
    D.comp (D.tensMap a (D.id E)) (D.comp (D.tensMap b (D.id E)) (D.tensMap c (D.id E))) =
     D.id (D.tens A E):=by
   intro A B C E a b c habc
   rw[←D.comp_assoc (D.tensMap a (D.id E)),←D.tens_comp,D.id_comp,
    ←D.tens_comp,D.id_comp,D.comp_assoc,habc,D.tens_id]
  rw[←D.comp_assoc (D.tensMap (D.tensMap _ _) _),←D.comp_assoc (D.tensMap (D.comp _ _) _)]
  erw[h4 (D.comp (tensSplit D S₁ [X]) (D.tensMap (D.id (tensList D S₁)) (D.rightUnitT X)))
   (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (tensJoin D S₁ [X]) h2,D.id_comp]
 erw[h3,w9,D.id_comp]
lemma zi (D:LDC) {Γ Δ₁:List D.Ob} {X:D.Ob} {Δ₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X]++Δ₂))) :
  z9 D f (j1 D X)=f:=by
 dsimp only[z9,j1]
 have hunit:D.comp (D.rightUnitP X)
   (D.comp (D.rightUnitTInv X) (D.comp (D.rightUnitT X) (D.rightUnitPInv X))) =
   D.id (D.par X D.unitP):=by
  rw[←D.comp_assoc (D.rightUnitTInv X),D.rightUnitTInv_rightUnitT,D.id_comp,D.rightUnitP_inv]
 erw[hunit,D.par_id,D.par_id,D.id_comp,
  ←D.comp_assoc (D.parMap (parSplit D Δ₁ [X]) _),←D.par_comp,D.id_comp,
  v8,D.par_id,D.id_comp,v8,D.comp_id]
lemma xa (D:LDC) {Γ Δ₂:List D.Ob} {X:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (X :: Δ₂))) :
  s2 D (S₁:=[]) f (j1 D X)=f:=by
 dsimp only[s2,j1,tensSplit,tensJoin,parJoin]
 revert f;simp only[tensList,parList,nil_append,cons_append];intro f
 rw[←D.comp_assoc (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)),D.leftUnitT_nat,
  D.comp_assoc (D.leftUnitT X),←D.comp_assoc (D.rightUnitTInv X),
  D.rightUnitTInv_rightUnitT,D.id_comp,
  ←D.id_comp (D.id (parList D Δ₂)),D.par_comp,
  ←D.comp_assoc (D.distL D.unitT X (parList D Δ₂)),
  ←D.comp_assoc (D.distL D.unitT X (parList D Δ₂)) (D.parMap (D.leftUnitT X) _),D.distL_unitT,
  ←D.comp_assoc (D.tensMap (D.id D.unitT) f),
  ←D.comp_assoc (D.tensMap (D.id D.unitT) f) (D.leftUnitT (D.par X (parList D Δ₂))),D.leftUnitT_nat,
  D.comp_assoc (D.leftUnitT (tensList D Γ)) f _,
  D.comp_assoc (D.leftUnitT (tensList D Γ)) (D.comp f _) _,
  ←D.comp_assoc (D.leftUnitTInv (tensList D Γ)) (D.leftUnitT (tensList D Γ)),D.leftUnitTInv_leftUnitT,D.id_comp,
  D.comp_assoc f,
  D.triangleP X (parList D Δ₂),←D.par_comp,D.id_comp,D.rightUnitPInv_rightUnitP,
  D.par_id,D.comp_id]
lemma vz (D:LDC) {X:D.Ob} {S₂ Psi:List D.Ob}
  (g:D.Hom (tensList D (X :: S₂)) (parList D Psi)) :
  s3 D (Δ₁:=[]) (j1 D X) g=g:=by
 dsimp only[s3,j1,tensSplit,parSplit,parJoin]
 revert g;simp only[tensList,parList,nil_append,cons_append];intro g
 rw[←D.comp_assoc (D.tensMap (D.comp (D.comp (D.rightUnitT X) (D.rightUnitPInv X)) (D.leftUnitPInv (D.par X D.unitP))) (D.id (tensList D S₂))),
  ←D.tens_comp,D.id_comp,
  D.comp_assoc (D.comp (D.rightUnitT X) (D.rightUnitPInv X)) (D.leftUnitPInv (D.par X D.unitP)) (D.parMap (D.id D.unitP) (D.rightUnitP X))]
 have hnat:D.comp (D.leftUnitPInv (D.par X D.unitP)) (D.parMap (D.id D.unitP) (D.rightUnitP X)) =
   D.comp (D.rightUnitP X) (D.leftUnitPInv X):=by
  rw[←D.comp_id (D.parMap (D.id D.unitP) (D.rightUnitP X)),←D.leftUnitP_inv X,
   ←D.comp_assoc (D.parMap (D.id D.unitP) (D.rightUnitP X)),D.leftUnitP_nat,
   D.comp_assoc (D.leftUnitP (D.par X D.unitP)) (D.rightUnitP X) (D.leftUnitPInv X),
   ←D.comp_assoc (D.leftUnitPInv (D.par X D.unitP)) (D.leftUnitP (D.par X D.unitP)),D.leftUnitPInv_leftUnitP,D.id_comp]
 rw[hnat,←D.comp_assoc (D.comp (D.rightUnitT X) (D.rightUnitPInv X)),
  D.comp_assoc (D.rightUnitT X),D.rightUnitPInv_rightUnitP,D.comp_id,
  ←D.id_comp (D.id (tensList D S₂)),D.tens_comp,
  D.comp_assoc (D.tensMap (D.rightUnitT X) (D.id (tensList D S₂))),
  D.leftUnitP_nat,
  ←D.comp_assoc (D.distR D.unitP X (tensList D S₂)),D.distR_unitP,
  ←D.comp_assoc (D.tensMap (D.leftUnitPInv X) (D.id (tensList D S₂))),
  ←D.tens_comp,D.id_comp,D.leftUnitPInv_leftUnitP,D.tens_id,D.id_comp,
  ←D.triangleT X (tensList D S₂),
  D.comp_assoc (D.tensMap (D.id X) (D.leftUnitTInv (tensList D S₂))),
  ←D.comp_assoc (D.assocTInv X D.unitT (tensList D S₂)),
  ←D.comp_assoc (D.assocTInv X D.unitT (tensList D S₂)) (D.assocT X D.unitT (tensList D S₂)),
  D.assocTInv_assocT,D.id_comp,←D.comp_assoc (D.tensMap (D.id X) (D.leftUnitTInv (tensList D S₂))),
  ←D.tens_comp,D.id_comp,D.leftUnitTInv_leftUnitT,D.tens_id,D.id_comp]
lemma zd (D:LDC) {L₁ L₂:List D.Ob} {B:D.Ob} (h:L₁=L₂)
  (hp:D.Hom (tensList D L₁) B=D.Hom (tensList D L₂) B) (f:D.Hom (tensList D L₂) B) :
  Eq.mpr hp f=castHom D (congrArg (tensList D) h.symm) rfl f:=by
 subst h;rfl
lemma zc (D:LDC) {A:D.Ob} {L₁ L₂:List D.Ob} (h:L₁=L₂)
  (hp:D.Hom A (parList D L₁)=D.Hom A (parList D L₂)) (f:D.Hom A (parList D L₂)) :
  Eq.mpr hp f=castHom D rfl (congrArg (parList D) h.symm) f:=by
 subst h;rfl
lemma a6 (D:LDC) {Γ:List D.Ob} {X:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X])) :
  z3 D (S₁:=[]) (S₂:=[]) f (j1 D X) =
   (by simp only[nil_append,append_nil];exact f):=by
 rw[zd D (append_nil Γ)]
 dsimp only[z3,j1,tensSplit,tensJoin]
 have hsplit:=(s5 D Γ).symm
 have haux:∀(L:List D.Ob) (h:L=Γ)
   (k:D.Hom (tensList D L) (D.tens (tensList D Γ) D.unitT)),
   castHom D (congrArg (tensList D) h) rfl k=D.rightUnitTInv (tensList D Γ) ->
   D.comp k
    (D.comp (D.tensMap (D.comp (D.leftUnitTInv (tensList D Γ)) (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
     (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.id D.unitT))
      (D.comp (D.tensMap (D.leftUnitT (D.tens X D.unitT)) (D.id D.unitT))
       (D.comp (D.comp (D.assocT X D.unitT D.unitT) (D.tensMap (D.id X) (D.leftUnitT D.unitT)))
        (D.comp (D.rightUnitT X) (D.rightUnitPInv X)))))) =
    castHom D (congrArg (tensList D) h.symm) rfl f:=by
  intro L h k hk
  subst h
  dsimp[castHom] at hk ⊢
  revert f;simp only[parList];intro f
  rw[hk,D.triangleT X D.unitT,
   ←D.comp_assoc (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.id D.unitT)),
   ←D.tens_comp,D.id_comp,D.leftUnitT_nat (D.rightUnitTInv X),
   ←D.comp_assoc (D.tensMap (D.comp (D.leftUnitTInv (tensList D L)) (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))) (D.id D.unitT)),
   ←D.tens_comp,D.id_comp,
   D.comp_assoc (D.leftUnitTInv (tensList D L)),
   ←D.comp_assoc (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X))),
   D.leftUnitT_nat (D.comp f (D.rightUnitP X)),
   D.comp_assoc (D.leftUnitT (tensList D L)),
   ←D.comp_assoc (D.leftUnitTInv (tensList D L)),D.leftUnitTInv_leftUnitT,D.id_comp,
   ←D.comp_assoc (D.tensMap (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X)) (D.id D.unitT)),
   ←D.tens_comp,D.id_comp,
   D.comp_assoc (D.comp f (D.rightUnitP X)),D.rightUnitTInv_rightUnitT,D.comp_id,
   ←D.comp_assoc (D.tensMap (D.comp f (D.rightUnitP X)) (D.id D.unitT)),
   D.rightUnitT_nat (D.comp f (D.rightUnitP X)),
   D.comp_assoc (D.rightUnitT (tensList D L)),
   ←D.comp_assoc (D.rightUnitTInv (tensList D L)) (D.rightUnitT (tensList D L)),D.rightUnitTInv_rightUnitT,D.id_comp,
   D.comp_assoc f,D.rightUnitP_inv,D.comp_id]
 simp only[D.comp_assoc]
 exact haux (Γ++[]) (append_nil Γ) (tensSplit D Γ []) hsplit
lemma zb (D:LDC) {X:D.Ob} {Psi:List D.Ob}
  (g:D.Hom (tensList D [X]) (parList D Psi)) :
  z9 D (Δ₁:=[]) (Δ₂:=[]) (j1 D X) g =
   (by simp only[nil_append,append_nil];exact g):=by
 rw[zc D (append_nil Psi)]
 dsimp only[z9,j1,parSplit,parJoin]
 have hjoin:=(r4 D Psi).symm
 have haux:∀(L:List D.Ob) (h:L=Psi)
   (k:D.Hom (D.par (parList D Psi) D.unitP) (parList D L)),
   castHom D rfl (congrArg (parList D) h) k=D.rightUnitP (parList D Psi) ->
   D.comp (D.comp (D.rightUnitT X) (D.rightUnitPInv X))
    (D.comp (D.comp (D.parMap (D.id X) (D.leftUnitPInv D.unitP)) (D.assocPInv X D.unitP D.unitP))
     (D.comp (D.parMap (D.leftUnitPInv (D.par X D.unitP)) (D.id D.unitP))
      (D.comp (D.parMap (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
       (D.comp (D.parMap (D.leftUnitP (parList D Psi)) (D.id D.unitP)) k)))) =
    castHom D rfl (congrArg (parList D) h.symm) g:=by
  intro L h k hk
  subst h
  dsimp[castHom] at hk ⊢
  revert g;simp only[tensList];intro g
  rw[hk]
  have htriInv:D.comp (D.parMap (D.id X) (D.leftUnitPInv D.unitP)) (D.assocPInv X D.unitP D.unitP) =
    D.parMap (D.rightUnitPInv X) (D.id D.unitP):=by
   have ht:=D.triangleP X D.unitP
   have h1:D.comp (D.parMap (D.rightUnitPInv X) (D.id D.unitP))
     (D.comp (D.assocP X D.unitP D.unitP) (D.parMap (D.id X) (D.leftUnitP D.unitP))) =
     D.id (D.par X D.unitP):=by
    rw[ht,←D.par_comp,D.id_comp,D.rightUnitPInv_rightUnitP,D.par_id]
   have h2:=congrArg (fun m=>D.comp m (D.comp (D.parMap (D.id X) (D.leftUnitPInv D.unitP)) (D.assocPInv X D.unitP D.unitP))) h1
   rw[D.id_comp,D.comp_assoc (D.parMap (D.rightUnitPInv X) (D.id D.unitP)),
    D.comp_assoc (D.assocP X D.unitP D.unitP),
    ←D.comp_assoc (D.parMap (D.id X) (D.leftUnitP D.unitP)),
    ←D.par_comp,D.id_comp,D.leftUnitP_inv,D.par_id,D.id_comp,
    D.assocP_inv,D.comp_id] at h2
   exact h2.symm
  rw[htriInv,
   ←D.comp_assoc (D.parMap (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP)),
   ←D.par_comp,D.id_comp,D.leftUnitP_nat (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g)),
   ←D.comp_assoc (D.parMap (D.leftUnitPInv (D.par X D.unitP)) (D.id D.unitP)),
   ←D.par_comp,D.id_comp,
   ←D.comp_assoc (D.leftUnitPInv (D.par X D.unitP)),D.leftUnitPInv_leftUnitP,D.id_comp,
   ←D.comp_assoc (D.parMap (D.rightUnitPInv X) (D.id D.unitP)),
   ←D.par_comp,D.id_comp,
   ←D.comp_assoc (D.rightUnitPInv X),D.rightUnitPInv_rightUnitP,D.id_comp,
   D.rightUnitP_nat (D.comp (D.rightUnitTInv X) g),
   D.comp_assoc (D.rightUnitT X),
   ←D.comp_assoc (D.rightUnitPInv X),D.rightUnitPInv_rightUnitP,D.id_comp,
   ←D.comp_assoc (D.rightUnitT X),D.rightUnitT_inv,D.id_comp]
 exact haux (Psi++[]) (append_nil Psi) (parJoin D Psi []) hjoin
lemma vy (D:LDC) {S₁:List D.Ob} {X:D.Ob} {Psi:List D.Ob}
  (g:D.Hom (tensList D (S₁++[X])) (parList D Psi)) :
  s2 D (Δ₂:=[]) (j1 D X) g =
   (by simp only[append_nil];exact g):=by
 rw[zc D (append_nil Psi)]
 dsimp only[s2,j1,parList]
 have hjoin:=(r4 D Psi).symm
 have haux:∀(L:List D.Ob) (h:L=Psi)
   (k:D.Hom (D.par (parList D Psi) D.unitP) (parList D L)),
   castHom D rfl (congrArg (parList D) h) k=D.rightUnitP (parList D Psi) ->
   D.comp (tensSplit D S₁ [X])
    (D.comp (D.tensMap (D.id (tensList D S₁)) (D.comp (D.rightUnitT X) (D.rightUnitPInv X)))
     (D.comp (D.distL (tensList D S₁) X D.unitP)
      (D.comp (D.parMap (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (D.comp (tensJoin D S₁ [X]) g)) (D.id D.unitP)) k))) =
    castHom D rfl (congrArg (parList D) h.symm) g:=by
  intro L h k hk
  subst h
  dsimp[castHom] at hk ⊢
  erw[hk,
   D.rightUnitP_nat (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (D.comp (tensJoin D S₁ [X]) g)),
   ←D.comp_assoc (D.distL (tensList D S₁) X D.unitP),D.distL_unitP (tensList D S₁) X,
   ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.comp (D.rightUnitT X) (D.rightUnitPInv X))),
   ←D.tens_comp,D.id_comp,D.comp_assoc (D.rightUnitT X),D.rightUnitPInv_rightUnitP,D.comp_id,
   ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.rightUnitT X)),
   ←D.tens_comp,D.id_comp,D.rightUnitT_inv,D.tens_id,D.id_comp,
   ←D.comp_assoc (tensSplit D S₁ [X]),w9,D.id_comp]
 exact haux (Psi++[]) (append_nil Psi) (parJoin D Psi []) hjoin
lemma wz (D:LDC) {Γ Δ₁:List D.Ob} {X:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X]))) :
  s3 D (S₂:=[]) f (j1 D X) =
   (by simp only[append_nil];exact f):=by
 rw[zd D (append_nil Γ)]
 dsimp only[s3,j1,tensList]
 have hsplit:=(s5 D Γ).symm
 have haux:∀(L:List D.Ob) (h:L=Γ)
   (k:D.Hom (tensList D L) (D.tens (tensList D Γ) D.unitT)),
   castHom D (congrArg (tensList D) h) rfl k=D.rightUnitTInv (tensList D Γ) ->
   D.comp k
    (D.comp (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id D.unitT))
     (D.comp (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id D.unitT))
      (D.comp (D.distR (parList D Δ₁) X D.unitT)
       (D.comp (D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitT X) (D.rightUnitPInv X)))
        (parJoin D Δ₁ [X]))))) =
    castHom D (congrArg (tensList D) h.symm) rfl f:=by
  intro L h k hk
  subst h
  dsimp[castHom] at hk ⊢
  rw[hk]
  have hsplitP:D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitT X) (D.rightUnitPInv X)) =
    D.comp (D.parMap (D.id (parList D Δ₁)) (D.rightUnitT X))
     (D.parMap (D.id (parList D Δ₁)) (D.rightUnitPInv X)):=by
   rw[←D.par_comp,D.id_comp]
  erw[hsplitP,←D.comp_assoc (D.distR (parList D Δ₁) X D.unitT),
   ←D.comp_assoc (D.distR (parList D Δ₁) X D.unitT) (D.parMap (D.id (parList D Δ₁)) (D.rightUnitT X)),
   D.distR_unitT (parList D Δ₁) X,
   ←D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id D.unitT)),
   ←D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id D.unitT)) (D.rightUnitT _),
   D.rightUnitT_nat (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)),
   D.comp_assoc (D.rightUnitT (D.par (parList D Δ₁) (D.par X D.unitP))),
   ←D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id D.unitT)),
   ←D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id D.unitT)) (D.rightUnitT _),
   D.rightUnitT_nat (D.comp f (parSplit D Δ₁ [X])),
   D.comp_assoc (D.rightUnitT (tensList D L)),
   D.comp_assoc (D.rightUnitT (tensList D L)),
   ←D.comp_assoc (D.rightUnitTInv (tensList D L)),D.rightUnitTInv_rightUnitT,D.id_comp,
   ←D.par_comp,D.id_comp,D.rightUnitP_inv,D.par_id,D.comp_id,
   D.comp_assoc f,v8,D.comp_id]
 exact haux (Γ++[]) (append_nil Γ) (tensSplit D Γ []) hsplit
lemma wy (D:LDC) {L₁ L₂ Γ₂:List D.Ob} {B:D.Ob} (h:L₁=L₂)
  (hp:D.Hom (tensList D (L₁++Γ₂)) B=D.Hom (tensList D (L₂++Γ₂)) B)
  (f:D.Hom (tensList D (L₂++Γ₂)) B) :
  Eq.mpr hp f=castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h.symm) rfl f:=by
 subst h;rfl
lemma vx (D:LDC) {L₁ L₂ Γ₂:List D.Ob} {B:D.Ob} (h:L₁=L₂)
  (hp:D.Hom (tensList D (L₁++Γ₂)) B=D.Hom (tensList D (L₂++Γ₂)) B)
  (f:D.Hom (tensList D (L₁++Γ₂)) B) :
  Eq.mp hp f=castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h) rfl f:=by
 subst h;rfl
lemma c4 (D:LDC) {L₁ L₂ Γ₂:List D.Ob} (h:L₁=L₂) :
  tensSplit D L₁ Γ₂ =
   castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h.symm)
    (congrArg (fun X=>D.tens (tensList D X) (tensList D Γ₂)) h.symm)
    (tensSplit D L₂ Γ₂):=by
 subst h;rfl
lemma wx (D:LDC) {A:D.Ob} {L₁ L₂ Δ₂:List D.Ob} (h:L₁=L₂)
  (hp:D.Hom A (parList D (L₁++Δ₂))=D.Hom A (parList D (L₂++Δ₂)))
  (f:D.Hom A (parList D (L₂++Δ₂))) :
  Eq.mpr hp f=castHom D rfl (congrArg (fun X=>parList D (X++Δ₂)) h.symm) f:=by
 subst h;rfl
lemma vw (D:LDC) {A:D.Ob} {L₁ L₂ Δ₂:List D.Ob} (h:L₁=L₂)
  (hp:D.Hom A (parList D (L₁++Δ₂))=D.Hom A (parList D (L₂++Δ₂)))
  (f:D.Hom A (parList D (L₁++Δ₂))) :
  Eq.mp hp f=castHom D rfl (congrArg (fun X=>parList D (X++Δ₂)) h) f:=by
 subst h;rfl
lemma zt (D:LDC) {L₁ L₂ Δ₂:List D.Ob} (h:L₁=L₂) :
  parJoin D L₁ Δ₂ =
   castHom D (congrArg (fun X=>D.par (parList D X) (parList D Δ₂)) h.symm)
    (congrArg (fun X=>parList D (X++Δ₂)) h.symm)
    (parJoin D L₂ Δ₂):=by
 subst h;rfl
lemma n2 (D:LDC) {A B C F G E H:D.Ob}
  (a:D.Hom A B) (b:D.Hom B C) (c:D.Hom C F) (d:D.Hom F G)
  (k:D.Hom (D.tens G E) H) :
  D.comp (D.tensMap a (D.id E))
   (D.comp (D.tensMap b (D.id E))
    (D.comp (D.tensMap c (D.id E))
     (D.comp (D.tensMap d (D.id E)) k))) =
  D.comp (D.tensMap (D.comp a (D.comp b (D.comp c d))) (D.id E)) k:=by
 rw[←D.comp_assoc (D.tensMap c (D.id E)),←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap b (D.id E)),←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap a (D.id E)),←D.tens_comp,D.id_comp]
lemma j2 (D:LDC) {A B C F G E H:D.Ob}
  (a:D.Hom A B) (b:D.Hom B C) (c:D.Hom C F) (d:D.Hom F G)
  (k:D.Hom (D.par G E) H) :
  D.comp (D.parMap a (D.id E))
   (D.comp (D.parMap b (D.id E))
    (D.comp (D.parMap c (D.id E))
     (D.comp (D.parMap d (D.id E)) k))) =
  D.comp (D.parMap (D.comp a (D.comp b (D.comp c d))) (D.id E)) k:=by
 rw[←D.comp_assoc (D.parMap c (D.id E)),←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap b (D.id E)),←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap a (D.id E)),←D.par_comp,D.id_comp]
lemma yi (D:LDC) {A B:D.Ob} {Γ₁ Γ₂ Δ:List D.Ob}
  (f:D.Hom (tensList D (Γ₁++[A,B]++Γ₂)) (parList D Δ)) :
  z3 D (q5 D A B) (q1 D f)=f:=by
 dsimp only[z3,q5,q1]
 have hm:D.comp (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitPInv (D.tens A B)))
   (D.rightUnitP (D.tens A B))=D.tensMap (D.id A) (D.rightUnitT B):=by
  rw[D.comp_assoc,D.rightUnitPInv_rightUnitP,D.comp_id]
 have hloc:D.comp (D.tensMap (D.id A) (D.rightUnitT B))
   (D.comp (D.rightUnitTInv (D.tens A B)) (D.assocT A B D.unitT)) =
   D.id (D.tens A (D.tens B D.unitT)):=by
  have hrt:=c0 D A B
  have h1:D.tensMap (D.id A) (D.rightUnitT B) =
    D.comp (D.assocTInv A B D.unitT) (D.rightUnitT (D.tens A B)):=by
   rw[hrt,←D.comp_assoc,D.assocTInv_assocT,D.id_comp]
  rw[h1,D.comp_assoc (D.assocTInv A B D.unitT),←D.comp_assoc (D.rightUnitT (D.tens A B)),
   D.rightUnitT_inv,D.id_comp,D.assocTInv_assocT]
 have hinner:D.comp (D.comp (tensSplit D Γ₁ [A,B]) (D.tensMap (D.id (tensList D Γ₁)) (D.tensMap (D.id A) (D.rightUnitT B))))
   (D.comp (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitTInv (D.tens A B)))
    (D.comp (tensJoin D Γ₁ [D.tens A B])
     (D.comp (tensSplit D Γ₁ [D.tens A B])
      (D.comp (D.tensMap (D.id (tensList D Γ₁)) (D.assocT A B D.unitT)) (tensJoin D Γ₁ [A,B]))))) =
   D.id (tensList D (Γ₁++[A,B])):=by
  erw[←D.comp_assoc (tensJoin D Γ₁ [D.tens A B]),w6,D.id_comp,
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitTInv (D.tens A B))),
   ←D.tens_comp,D.id_comp,D.comp_assoc (tensSplit D Γ₁ [A,B]),
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (D.tensMap (D.id A) (D.rightUnitT B))),
   ←D.tens_comp,D.id_comp,hloc,D.tens_id,D.id_comp,w9]
 erw[hm,D.comp_assoc,D.comp_assoc,D.comp_assoc,D.comp_assoc,D.comp_assoc,
  ←D.comp_assoc (tensJoin D (Γ₁++[D.tens A B]) Γ₂),w6,D.id_comp,
  D.comp_assoc (D.tensMap _ (D.id (tensList D Γ₂))),
  n2,hinner,D.tens_id,D.id_comp,
  ←D.comp_assoc (tensSplit D (Γ₁++[A,B]) Γ₂),w9,D.id_comp]
lemma yh (D:LDC) {A B:D.Ob} {Γ₁ Γ₂ Δ:List D.Ob}
  (g:D.Hom (tensList D (Γ₁++[D.tens A B]++Γ₂)) (parList D Δ)) :
  q1 D (z3 D (q5 D A B) g)=g:=by
 dsimp only[z3,q5,q1]
 have hm:D.comp (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitPInv (D.tens A B)))
   (D.rightUnitP (D.tens A B))=D.tensMap (D.id A) (D.rightUnitT B):=by
  rw[D.comp_assoc,D.rightUnitPInv_rightUnitP,D.comp_id]
 have hloc:D.comp (D.assocT A B D.unitT)
   (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitTInv (D.tens A B))) =
   D.id (D.tens (D.tens A B) D.unitT):=by
  rw[←D.comp_assoc,←c0 D A B,D.rightUnitT_inv]
 have hinner:D.comp (D.comp (tensSplit D Γ₁ [D.tens A B])
    (D.comp (D.tensMap (D.id (tensList D Γ₁)) (D.assocT A B D.unitT)) (tensJoin D Γ₁ [A,B])))
   (D.comp (D.comp (tensSplit D Γ₁ [A,B]) (D.tensMap (D.id (tensList D Γ₁)) (D.tensMap (D.id A) (D.rightUnitT B))))
    (D.comp (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitTInv (D.tens A B))) (tensJoin D Γ₁ [D.tens A B]))) =
   D.id (tensList D (Γ₁++[D.tens A B])):=by
  erw[D.comp_assoc (tensSplit D Γ₁ [D.tens A B]),
   D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (D.assocT A B D.unitT)),
   ←D.comp_assoc (tensJoin D Γ₁ [A,B]),←D.comp_assoc (tensJoin D Γ₁ [A,B]),
   w6,D.id_comp,
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (D.tensMap (D.id A) (D.rightUnitT B))),
   ←D.tens_comp,D.id_comp,
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (D.assocT A B D.unitT)),
   ←D.tens_comp,D.id_comp,hloc,D.tens_id,D.id_comp,w9]
 erw[hm,D.comp_assoc,D.comp_assoc,D.comp_assoc,
  ←D.comp_assoc (tensJoin D (Γ₁++[A,B]) Γ₂),w6,D.id_comp,
  D.comp_assoc,D.comp_assoc,D.comp_assoc,
  n2,hinner,D.tens_id,D.id_comp,
  ←D.comp_assoc (tensSplit D (Γ₁++[D.tens A B]) Γ₂),w9,D.id_comp]
lemma a7 (D:LDC) {Γ₁ Γ₂ Δ:List D.Ob}
  (f:D.Hom (tensList D (Γ₁++Γ₂)) (parList D Δ)) :
  z3 D (b2 D) (t6 D f) =
   (by simp only[append_nil];exact f):=by
 rw[wy D (append_nil Γ₁)]
 dsimp only[z3,b2,t6]
 have hu:D.comp (D.rightUnitPInv D.unitT) (D.rightUnitP D.unitT)=D.id D.unitT :=
  D.rightUnitPInv_rightUnitP D.unitT
 have hsplit:=(s5 D Γ₁).symm
 have hk:=c4 D (Γ₂:=Γ₂) (append_nil Γ₁)
 have haux:∀(L:List D.Ob) (h:L=Γ₁)
   (k:D.Hom (tensList D (L++Γ₂)) (D.tens (tensList D L) (tensList D Γ₂)))
   (k2:D.Hom (tensList D L) (D.tens (tensList D Γ₁) D.unitT)),
   k=castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h.symm)
      (congrArg (fun X=>D.tens (tensList D X) (tensList D Γ₂)) h.symm) (tensSplit D Γ₁ Γ₂) ->
   castHom D (congrArg (tensList D) h) rfl k2=D.rightUnitTInv (tensList D Γ₁) ->
   D.comp (D.comp k
    (D.comp (D.tensMap (D.comp k2 (D.tensMap (D.id (tensList D Γ₁)) (D.id D.unitT))) (D.id (tensList D Γ₂)))
     (D.comp (D.tensMap (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitTInv D.unitT)) (D.id (tensList D Γ₂)))
      (D.comp (D.tensMap (tensJoin D Γ₁ [D.unitT]) (D.id (tensList D Γ₂)))
       (tensJoin D (Γ₁++[D.unitT]) Γ₂)))))
    (D.comp (D.comp (tensSplit D (Γ₁++[D.unitT]) Γ₂)
     (D.comp (D.tensMap (D.comp (tensSplit D Γ₁ [D.unitT])
      (D.comp (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitT D.unitT)) (D.rightUnitT (tensList D Γ₁)))) (D.id (tensList D Γ₂)))
      (tensJoin D Γ₁ Γ₂))) f) =
    castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h.symm) rfl f:=by
  intro L h k k2 hk hk2
  subst h
  dsimp[castHom] at hk hk2 ⊢
  rw[hk,hk2,D.tens_id,D.comp_id]
  have hinner:D.comp (D.rightUnitTInv (tensList D L))
    (D.comp (D.tensMap (D.id (tensList D L)) (D.rightUnitTInv D.unitT))
     (D.comp (tensJoin D L [D.unitT])
      (D.comp (tensSplit D L [D.unitT])
       (D.comp (D.tensMap (D.id (tensList D L)) (D.rightUnitT D.unitT)) (D.rightUnitT (tensList D L)))))) =
    D.id (tensList D L):=by
   erw[←D.comp_assoc (tensJoin D L [D.unitT]),w6,D.id_comp,
    ←D.comp_assoc (D.tensMap (D.id (tensList D L)) (D.rightUnitTInv D.unitT)),
    ←D.tens_comp,D.id_comp,D.rightUnitTInv_rightUnitT,D.tens_id,D.id_comp,
    D.rightUnitTInv_rightUnitT]
  erw[D.comp_assoc,D.comp_assoc,D.comp_assoc,D.comp_assoc,D.comp_assoc,
   ←D.comp_assoc (tensJoin D (L++[D.unitT]) Γ₂),w6,D.id_comp,
   D.comp_assoc (D.tensMap _ (D.id (tensList D Γ₂))),
   n2,hinner,D.tens_id,D.id_comp,
   ←D.comp_assoc (tensSplit D L Γ₂),w9,D.id_comp]
 erw[hu]
 exact haux (Γ₁++[]) (append_nil Γ₁) (tensSplit D (Γ₁++[]) Γ₂) (tensSplit D Γ₁ []) hk hsplit
lemma a8 (D:LDC) {Γ₁ Γ₂ Δ:List D.Ob}
  (g:D.Hom (tensList D (Γ₁++[D.unitT]++Γ₂)) (parList D Δ)) :
  t6 D (by have _t:=z3 D (b2 D) g;simp only[append_nil] at _t ⊢;exact _t)=g:=by
 rw[vx D (append_nil Γ₁)]
 dsimp only[t6,z3,b2]
 have hu:D.comp (D.rightUnitPInv D.unitT) (D.rightUnitP D.unitT)=D.id D.unitT :=
  D.rightUnitPInv_rightUnitP D.unitT
 have hsplit:=(s5 D Γ₁).symm
 have hk:=c4 D (Γ₂:=Γ₂) (append_nil Γ₁)
 have haux:∀(L:List D.Ob) (h:L=Γ₁)
   (k:D.Hom (tensList D (L++Γ₂)) (D.tens (tensList D L) (tensList D Γ₂)))
   (k2:D.Hom (tensList D L) (D.tens (tensList D Γ₁) D.unitT)),
   k=castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h.symm)
      (congrArg (fun X=>D.tens (tensList D X) (tensList D Γ₂)) h.symm) (tensSplit D Γ₁ Γ₂) ->
   castHom D (congrArg (tensList D) h) rfl k2=D.rightUnitTInv (tensList D Γ₁) ->
   D.comp (D.comp (tensSplit D (Γ₁++[D.unitT]) Γ₂)
    (D.comp (D.tensMap (D.comp (tensSplit D Γ₁ [D.unitT])
     (D.comp (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitT D.unitT)) (D.rightUnitT (tensList D Γ₁)))) (D.id (tensList D Γ₂)))
     (tensJoin D Γ₁ Γ₂)))
    (castHom D (congrArg (fun X=>tensList D (X++Γ₂)) h) rfl
     (D.comp (D.comp k
      (D.comp (D.tensMap (D.comp k2 (D.tensMap (D.id (tensList D Γ₁)) (D.id D.unitT))) (D.id (tensList D Γ₂)))
       (D.comp (D.tensMap (D.tensMap (D.id (tensList D Γ₁)) (D.rightUnitTInv D.unitT)) (D.id (tensList D Γ₂)))
        (D.comp (D.tensMap (tensJoin D Γ₁ [D.unitT]) (D.id (tensList D Γ₂)))
         (tensJoin D (Γ₁++[D.unitT]) Γ₂))))) g))=g:=by
  intro L h k k2 hk hk2
  subst h
  dsimp[castHom] at hk hk2 ⊢
  rw[hk,hk2,D.tens_id,D.comp_id]
  have hinner:D.comp (D.comp (tensSplit D L [D.unitT])
     (D.comp (D.tensMap (D.id (tensList D L)) (D.rightUnitT D.unitT)) (D.rightUnitT (tensList D L))))
    (D.comp (D.rightUnitTInv (tensList D L))
     (D.comp (D.tensMap (D.id (tensList D L)) (D.rightUnitTInv D.unitT)) (tensJoin D L [D.unitT]))) =
    D.id (tensList D (L++[D.unitT])):=by
   erw[D.comp_assoc (tensSplit D L [D.unitT]),
    D.comp_assoc (D.tensMap (D.id (tensList D L)) (D.rightUnitT D.unitT)),
    ←D.comp_assoc (D.rightUnitT (tensList D L)),D.rightUnitT_inv,D.id_comp,
    ←D.comp_assoc (D.tensMap (D.id (tensList D L)) (D.rightUnitT D.unitT)),
    ←D.tens_comp,D.id_comp,D.rightUnitT_inv,D.tens_id,D.id_comp,w9]
  erw[D.comp_assoc,D.comp_assoc,D.comp_assoc,
   ←D.comp_assoc (tensJoin D L Γ₂),w6,D.id_comp,
   D.comp_assoc,D.comp_assoc,D.comp_assoc,
   n2,hinner,D.tens_id,D.id_comp,
   ←D.comp_assoc (tensSplit D (L++[D.unitT]) Γ₂),w9,D.id_comp]
 erw[hu]
 exact haux (Γ₁++[]) (append_nil Γ₁) (tensSplit D (Γ₁++[]) Γ₂) (tensSplit D Γ₁ []) hk hsplit
lemma ya (D:LDC) {A B:D.Ob} {Γ Δ₁ Δ₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[A,B]++Δ₂))) :
  z9 D (q7 D f) (q6 D A B)=f:=by
 dsimp only[z9,q6,q7]
 have hw:D.comp (D.rightUnitTInv (D.par A B))
   (D.comp (D.rightUnitT (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))) =
   D.parMap (D.id A) (D.rightUnitPInv B):=by
  rw[←D.comp_assoc,D.rightUnitTInv_rightUnitT,D.id_comp]
 have hloc:D.comp (D.assocPInv A B D.unitP)
   (D.comp (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))) =
   D.id (D.par A (D.par B D.unitP)):=by
  rw[b1 D A B,D.comp_assoc (D.assocP A B D.unitP),
   ←D.comp_assoc (D.assocPInv A B D.unitP) (D.assocP A B D.unitP),D.assocPInv_assocP,
   D.id_comp,←D.par_comp,D.id_comp,D.rightUnitP_inv,D.par_id]
 have hinner:D.comp (D.comp (parSplit D Δ₁ [A,B])
    (D.comp (D.parMap (D.id (parList D Δ₁)) (D.assocPInv A B D.unitP)) (parJoin D Δ₁ [D.par A B])))
   (D.comp (parSplit D Δ₁ [D.par A B])
    (D.comp (D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))))
     (parJoin D Δ₁ [A,B]))) =
   D.id (parList D (Δ₁++[A,B])):=by
  erw[D.comp_assoc (parSplit D Δ₁ [A,B]),
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.assocPInv A B D.unitP)),
   ←D.comp_assoc (parJoin D Δ₁ [D.par A B]),v6,D.id_comp,
   ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.assocPInv A B D.unitP)),
   ←D.par_comp,D.id_comp,hloc,D.par_id,D.id_comp,v8]
 erw[hw,D.comp_assoc f,D.comp_assoc (parSplit D (Δ₁++[A,B]) Δ₂),
  D.comp_assoc (D.parMap _ (D.id (parList D Δ₂))),
  ←D.comp_assoc (parJoin D (Δ₁++[D.par A B]) Δ₂),v6,D.id_comp,
  j2,hinner,D.par_id,D.id_comp,
  v8,D.comp_id]
lemma xz (D:LDC) {A B:D.Ob} {Γ Δ₁ Δ₂:List D.Ob}
  (g:D.Hom (tensList D Γ) (parList D (Δ₁++[D.par A B]++Δ₂))) :
  q7 D (z9 D g (q6 D A B))=g:=by
 dsimp only[z9,q6,q7]
 have hw:D.comp (D.rightUnitTInv (D.par A B))
   (D.comp (D.rightUnitT (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))) =
   D.parMap (D.id A) (D.rightUnitPInv B):=by
  rw[←D.comp_assoc,D.rightUnitTInv_rightUnitT,D.id_comp]
 have hloc:D.comp (D.comp (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B)))
   (D.assocPInv A B D.unitP)=D.id (D.par (D.par A B) D.unitP):=by
  rw[b1 D A B,D.comp_assoc (D.assocP A B D.unitP),
   ←D.par_comp,D.id_comp,D.rightUnitP_inv,D.par_id,D.comp_id,D.assocP_inv]
 erw[hw,D.comp_assoc g,D.comp_assoc (parSplit D (Δ₁++[D.par A B]) Δ₂),
  D.comp_assoc (D.parMap (parSplit D Δ₁ [D.par A B]) (D.id (parList D Δ₂))),
  D.comp_assoc (D.parMap (D.parMap _ _) (D.id (parList D Δ₂))),
  D.comp_assoc (D.parMap (parJoin D Δ₁ [A,B]) (D.id (parList D Δ₂))),
  ←D.comp_assoc (parJoin D (Δ₁++[A,B]) Δ₂),v6,D.id_comp,
  ←D.comp_assoc (D.parMap (parJoin D Δ₁ [A,B]) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (parJoin D Δ₁ [A,B]),v6,D.id_comp,
  ←D.comp_assoc (D.parMap (D.parMap _ _) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) _),
  ←D.par_comp,D.id_comp,hloc,D.par_id,D.id_comp,
  ←D.comp_assoc (D.parMap (parSplit D Δ₁ [D.par A B]) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp,v8,D.par_id,D.id_comp,
  v8,D.comp_id]
lemma a9 (D:LDC) {Γ Δ₁ Δ₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++Δ₂))) :
  z9 D (t7 D f) (b3 D) =
   (by simp only[append_nil];exact f):=by
 rw[wx D (append_nil Δ₁)]
 dsimp only[z9,b3,t7]
 have hu:D.comp (D.rightUnitTInv D.unitP) (D.rightUnitT D.unitP)=D.id D.unitP :=
  D.rightUnitTInv_rightUnitT D.unitP
 have hjoin:=(r4 D Δ₁).symm
 have hk:=zt D (Δ₂:=Δ₂) (append_nil Δ₁)
 have haux:∀(L:List D.Ob) (h:L=Δ₁)
   (k:D.Hom (D.par (parList D L) (parList D Δ₂)) (parList D (L++Δ₂)))
   (k2:D.Hom (D.par (parList D Δ₁) D.unitP) (parList D L)),
   k=castHom D (congrArg (fun X=>D.par (parList D X) (parList D Δ₂)) h.symm)
      (congrArg (fun X=>parList D (X++Δ₂)) h.symm) (parJoin D Δ₁ Δ₂) ->
   castHom D rfl (congrArg (parList D) h) k2=D.rightUnitP (parList D Δ₁) ->
   D.comp (D.comp f
    (D.comp (parSplit D Δ₁ Δ₂)
     (D.comp (D.parMap (D.comp (D.rightUnitPInv (parList D Δ₁))
      (D.comp (D.parMap (D.id (parList D Δ₁)) (D.rightUnitPInv D.unitP)) (parJoin D Δ₁ [D.unitP]))) (D.id (parList D Δ₂)))
      (parJoin D (Δ₁++[D.unitP]) Δ₂))))
    (D.comp (parSplit D (Δ₁++[D.unitP]) Δ₂)
     (D.comp (D.parMap (parSplit D Δ₁ [D.unitP]) (D.id (parList D Δ₂)))
      (D.comp (D.parMap (D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitP D.unitP) (D.id D.unitP))) (D.id (parList D Δ₂)))
       (D.comp (D.parMap k2 (D.id (parList D Δ₂))) k)))) =
    castHom D rfl (congrArg (fun X=>parList D (X++Δ₂)) h.symm) f:=by
  intro L h k k2 hk hk2
  subst h
  dsimp[castHom] at hk hk2 ⊢
  rw[hk,hk2]
  have hinner:D.comp (D.comp (D.rightUnitPInv (parList D L))
     (D.comp (D.parMap (D.id (parList D L)) (D.rightUnitPInv D.unitP)) (parJoin D L [D.unitP])))
    (D.comp (parSplit D L [D.unitP])
     (D.comp (D.parMap (D.id (parList D L)) (D.comp (D.rightUnitP D.unitP) (D.id D.unitP)))
      (D.rightUnitP (parList D L)))) =
    D.id (parList D L):=by
   erw[D.comp_id (D.rightUnitP D.unitP),D.comp_assoc (D.rightUnitPInv (parList D L)),
    D.comp_assoc (D.parMap (D.id (parList D L)) (D.rightUnitPInv D.unitP)),
    ←D.comp_assoc (parJoin D L [D.unitP]),v6,D.id_comp,
    ←D.comp_assoc (D.parMap (D.id (parList D L)) (D.rightUnitPInv D.unitP)),
    ←D.par_comp,D.id_comp,D.rightUnitPInv_rightUnitP,D.par_id,D.id_comp,
    D.rightUnitPInv_rightUnitP]
  erw[D.comp_assoc f,D.comp_assoc (parSplit D L Δ₂),
   D.comp_assoc (D.parMap _ (D.id (parList D Δ₂))),
   ←D.comp_assoc (parJoin D (L++[D.unitP]) Δ₂),v6,D.id_comp,
   j2,hinner,D.par_id,D.id_comp,
   v8,D.comp_id]
 erw[hu]
 exact haux (Δ₁++[]) (append_nil Δ₁) (parJoin D (Δ₁++[]) Δ₂) (parJoin D Δ₁ []) hk hjoin
lemma zz (D:LDC) {Γ Δ₁ Δ₂:List D.Ob}
  (g:D.Hom (tensList D Γ) (parList D (Δ₁++[D.unitP]++Δ₂))) :
  t7 D (by have _t:=z9 D g (b3 D);simp only[append_nil] at _t ⊢;exact _t)=g:=by
 rw[vw D (append_nil Δ₁)]
 dsimp only[t7,z9,b3]
 have hu:D.comp (D.rightUnitTInv D.unitP) (D.rightUnitT D.unitP)=D.id D.unitP :=
  D.rightUnitTInv_rightUnitT D.unitP
 have hjoin:=(r4 D Δ₁).symm
 have hk:=zt D (Δ₂:=Δ₂) (append_nil Δ₁)
 have haux:∀(L:List D.Ob) (h:L=Δ₁)
   (k:D.Hom (D.par (parList D L) (parList D Δ₂)) (parList D (L++Δ₂)))
   (k2:D.Hom (D.par (parList D Δ₁) D.unitP) (parList D L)),
   k=castHom D (congrArg (fun X=>D.par (parList D X) (parList D Δ₂)) h.symm)
      (congrArg (fun X=>parList D (X++Δ₂)) h.symm) (parJoin D Δ₁ Δ₂) ->
   castHom D rfl (congrArg (parList D) h) k2=D.rightUnitP (parList D Δ₁) ->
   D.comp (castHom D rfl (congrArg (fun X=>parList D (X++Δ₂)) h)
     (D.comp g
      (D.comp (parSplit D (Δ₁++[D.unitP]) Δ₂)
       (D.comp (D.parMap (parSplit D Δ₁ [D.unitP]) (D.id (parList D Δ₂)))
        (D.comp (D.parMap (D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitP D.unitP) (D.id D.unitP))) (D.id (parList D Δ₂)))
         (D.comp (D.parMap k2 (D.id (parList D Δ₂))) k))))))
    (D.comp (parSplit D Δ₁ Δ₂)
     (D.comp (D.parMap (D.comp (D.rightUnitPInv (parList D Δ₁))
      (D.comp (D.parMap (D.id (parList D Δ₁)) (D.rightUnitPInv D.unitP)) (parJoin D Δ₁ [D.unitP]))) (D.id (parList D Δ₂)))
      (parJoin D (Δ₁++[D.unitP]) Δ₂)))=g:=by
  intro L h k k2 hk hk2
  subst h
  dsimp[castHom] at hk hk2 ⊢
  rw[hk,hk2]
  have hinner:D.comp (parSplit D L [D.unitP])
    (D.comp (D.parMap (D.id (parList D L)) (D.comp (D.rightUnitP D.unitP) (D.id D.unitP)))
     (D.comp (D.rightUnitP (parList D L))
      (D.comp (D.rightUnitPInv (parList D L))
       (D.comp (D.parMap (D.id (parList D L)) (D.rightUnitPInv D.unitP)) (parJoin D L [D.unitP]))))) =
    D.id (parList D (L++[D.unitP])):=by
   erw[D.comp_id (D.rightUnitP D.unitP),
    ←D.comp_assoc (D.rightUnitP (parList D L)),D.rightUnitP_inv,D.id_comp,
    ←D.comp_assoc (D.parMap (D.id (parList D L)) (D.rightUnitP D.unitP)),
    ←D.par_comp,D.id_comp,D.rightUnitP_inv,D.par_id,D.id_comp,v8]
  erw[D.comp_assoc g,D.comp_assoc (parSplit D (L++[D.unitP]) Δ₂),
   D.comp_assoc (D.parMap (parSplit D L [D.unitP]) (D.id (parList D Δ₂))),
   D.comp_assoc (D.parMap (D.parMap _ _) (D.id (parList D Δ₂))),
   D.comp_assoc (D.parMap (D.rightUnitP (parList D L)) (D.id (parList D Δ₂))),
   ←D.comp_assoc (parJoin D L Δ₂),v6,D.id_comp,
   j2,hinner,D.par_id,D.id_comp,
   v8,D.comp_id]
 erw[hu]
 exact haux (Δ₁++[]) (append_nil Δ₁) (parJoin D (Δ₁++[]) Δ₂) (parJoin D Δ₁ []) hk hjoin
lemma n4 (D:LDC) {A₁ A₂ B₁ B₂:D.Ob} (hA:A₁=A₂) (hB:B₁=B₂)
  (hp:D.Hom A₁ B₁=D.Hom A₂ B₂) (f:D.Hom A₂ B₂) :
  Eq.mpr hp f=castHom D hA.symm hB.symm f:=by
 subst hA;subst hB;rfl
lemma m2 (D:LDC) {A₁ A₂ B₁ B₂:D.Ob} (hA:A₁=A₂) (hB:B₁=B₂)
  (hp:D.Hom A₁ B₁=D.Hom A₂ B₂) (f:D.Hom A₁ B₁) :
  Eq.mp hp f=castHom D hA hB f:=by
 subst hA;subst hB;rfl
lemma k0 (D:LDC) {A A' B B' C C':D.Ob}
  (hA:A=A') (hB:B=B') (hC:C=C')
  (f:D.Hom A B) (g:D.Hom B C) :
  D.comp (castHom D hA hB f) (castHom D hB hC g)=castHom D hA hC (D.comp f g):=by
 subst hA;subst hB;subst hC;rfl
lemma y6 (D:LDC) {A A' B C:D.Ob} (hA:A=A')
  (f:D.Hom A B) (g:D.Hom B C) :
  D.comp (castHom D hA rfl f) g=castHom D hA rfl (D.comp f g):=by
 subst hA;rfl
lemma z6 (D:LDC) {A B C C':D.Ob} (hC:C=C')
  (f:D.Hom A B) (g:D.Hom B C) :
  D.comp f (castHom D rfl hC g)=castHom D rfl hC (D.comp f g):=by
 subst hC;rfl
lemma y2 (D:LDC) {A₁ A₂ A₃ B₁ B₂ B₃:D.Ob}
  (hA1:A₁=A₂) (hA2:A₂=A₃) (hB1:B₁=B₂) (hB2:B₂=B₃) (f:D.Hom A₁ B₁) :
  castHom D hA2 hB2 (castHom D hA1 hB1 f)=castHom D (hA1.trans hA2) (hB1.trans hB2) f:=by
 subst hA1;subst hA2;subst hB1;subst hB2;rfl
def v0 (D:LDC) (S:List D.Ob) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  D.Hom (tensList D (S++Γ)) (tensList D (S++Δ)) :=
 D.comp (tensSplit D S Γ) (D.comp (D.tensMap (D.id (tensList D S)) φ) (tensJoin D S Δ))
def v5 (D:LDC) (S:List D.Ob) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  D.Hom (tensList D (Γ++S)) (tensList D (Δ++S)) :=
 D.comp (tensSplit D Γ S) (D.comp (D.tensMap φ (D.id (tensList D S))) (tensJoin D Δ S))
def t3 (D:LDC) (S:List D.Ob) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  D.Hom (parList D (S++Γ)) (parList D (S++Δ)) :=
 D.comp (parSplit D S Γ) (D.comp (D.parMap (D.id (parList D S)) ψ) (parJoin D S Δ))
def u9 (D:LDC) (S:List D.Ob) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  D.Hom (parList D (Γ++S)) (parList D (Δ++S)) :=
 D.comp (parSplit D Γ S) (D.comp (D.parMap ψ (D.id (parList D S))) (parJoin D Δ S))
lemma uz (D:LDC) (S:List D.Ob) {Γ Δ Θ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) (ψ:D.Hom (tensList D Δ) (tensList D Θ)) :
  D.comp (v0 D S φ) (v0 D S ψ)=v0 D S (D.comp φ ψ):=by
 dsimp only[v0]
 rw[D.comp_assoc (tensSplit D S Γ),D.comp_assoc (D.tensMap (D.id (tensList D S)) φ),
  ←D.comp_assoc (tensJoin D S Δ),w6,D.id_comp,
  ←D.comp_assoc (D.tensMap (D.id (tensList D S)) φ),←D.tens_comp,D.id_comp]
lemma uy (D:LDC) (S:List D.Ob) {Γ Δ Θ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) (ψ:D.Hom (tensList D Δ) (tensList D Θ)) :
  D.comp (v5 D S φ) (v5 D S ψ)=v5 D S (D.comp φ ψ):=by
 dsimp only[v5]
 rw[D.comp_assoc (tensSplit D Γ S),D.comp_assoc (D.tensMap φ (D.id (tensList D S))),
  ←D.comp_assoc (tensJoin D Δ S),w6,D.id_comp,
  ←D.comp_assoc (D.tensMap φ (D.id (tensList D S))),←D.tens_comp,D.id_comp]
lemma uk (D:LDC) (S:List D.Ob) {Γ Δ Θ:List D.Ob}
  (φ:D.Hom (parList D Γ) (parList D Δ)) (ψ:D.Hom (parList D Δ) (parList D Θ)) :
  D.comp (t3 D S φ) (t3 D S ψ)=t3 D S (D.comp φ ψ):=by
 dsimp only[t3]
 rw[D.comp_assoc (parSplit D S Γ),D.comp_assoc (D.parMap (D.id (parList D S)) φ),
  ←D.comp_assoc (parJoin D S Δ),v6,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D S)) φ),←D.par_comp,D.id_comp]
lemma uj (D:LDC) (S:List D.Ob) {Γ Δ Θ:List D.Ob}
  (φ:D.Hom (parList D Γ) (parList D Δ)) (ψ:D.Hom (parList D Δ) (parList D Θ)) :
  D.comp (u9 D S φ) (u9 D S ψ)=u9 D S (D.comp φ ψ):=by
 dsimp only[u9]
 rw[D.comp_assoc (parSplit D Γ S),D.comp_assoc (D.parMap φ (D.id (parList D S))),
  ←D.comp_assoc (parJoin D Δ S),v6,D.id_comp,
  ←D.comp_assoc (D.parMap φ (D.id (parList D S))),←D.par_comp,D.id_comp]
lemma xy (D:LDC) (S:List D.Ob) {Γ₁ Γ₂ Δ₁ Δ₂:List D.Ob}
  (hΓ:Γ₁=Γ₂) (hΔ:Δ₁=Δ₂) (φ:D.Hom (tensList D Γ₁) (tensList D Δ₁)) :
  v0 D S (castHom D (congrArg (tensList D) hΓ) (congrArg (tensList D) hΔ) φ) =
   castHom D (congrArg (fun X=>tensList D (S++X)) hΓ)
    (congrArg (fun X=>tensList D (S++X)) hΔ) (v0 D S φ):=by
 subst hΓ;subst hΔ;rfl
lemma xi (D:LDC) (S:List D.Ob) {Γ₁ Γ₂ Δ₁ Δ₂:List D.Ob}
  (hΓ:Γ₁=Γ₂) (hΔ:Δ₁=Δ₂) (ψ:D.Hom (parList D Γ₁) (parList D Δ₁)) :
  t3 D S (castHom D (congrArg (parList D) hΓ) (congrArg (parList D) hΔ) ψ) =
   castHom D (congrArg (fun X=>parList D (S++X)) hΓ)
    (congrArg (fun X=>parList D (S++X)) hΔ) (t3 D S ψ):=by
 subst hΓ;subst hΔ;rfl
lemma zh (D:LDC) {Γ₁ Γ₂ Δ₁ Δ₂:List D.Ob}
  (φ:D.Hom (tensList D Γ₁) (tensList D Δ₁))
  (ψ:D.Hom (tensList D Γ₂) (tensList D Δ₂)) :
  D.comp (v5 D Γ₂ φ) (v0 D Δ₁ ψ) =
   D.comp (v0 D Γ₁ ψ) (v5 D Δ₂ φ):=by
 dsimp only[v0,v5]
 rw[D.comp_assoc (tensSplit D Γ₁ Γ₂),D.comp_assoc (D.tensMap φ (D.id (tensList D Γ₂))),
  ←D.comp_assoc (tensJoin D Δ₁ Γ₂),w6,D.id_comp,
  ←D.comp_assoc (D.tensMap φ (D.id (tensList D Γ₂))),←D.tens_comp,D.comp_id,D.id_comp,
  D.comp_assoc (tensSplit D Γ₁ Γ₂),D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) ψ),
  ←D.comp_assoc (tensJoin D Γ₁ Δ₂),w6,D.id_comp,
  ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) ψ),←D.tens_comp,D.id_comp,D.comp_id]
lemma yr (D:LDC) {Γ₁ Γ₂ Δ₁ Δ₂:List D.Ob}
  (φ:D.Hom (parList D Γ₁) (parList D Δ₁))
  (ψ:D.Hom (parList D Γ₂) (parList D Δ₂)) :
  D.comp (u9 D Γ₂ φ) (t3 D Δ₁ ψ) =
   D.comp (t3 D Γ₁ ψ) (u9 D Δ₂ φ):=by
 dsimp only[t3,u9]
 rw[D.comp_assoc (parSplit D Γ₁ Γ₂),D.comp_assoc (D.parMap φ (D.id (parList D Γ₂))),
  ←D.comp_assoc (parJoin D Δ₁ Γ₂),v6,D.id_comp,
  ←D.comp_assoc (D.parMap φ (D.id (parList D Γ₂))),←D.par_comp,D.comp_id,D.id_comp,
  D.comp_assoc (parSplit D Γ₁ Γ₂),D.comp_assoc (D.parMap (D.id (parList D Γ₁)) ψ),
  ←D.comp_assoc (parJoin D Γ₁ Δ₂),v6,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Γ₁)) ψ),←D.par_comp,D.id_comp,D.comp_id]
lemma b4 (D:LDC) (A B C:List D.Ob) :
  D.comp (tensSplit D (A++B) C) (D.tensMap (tensSplit D A B) (D.id (tensList D C))) =
   castHom D (congrArg (tensList D) (append_assoc A B C).symm) rfl
    (D.comp (tensSplit D A (B++C))
     (D.comp (D.tensMap (D.id (tensList D A)) (tensSplit D B C))
      (D.assocTInv (tensList D A) (tensList D B) (tensList D C)))):=by
 have h:=m1 D A B C
 rw[y6] at h
 exact (u6 D (congrArg (tensList D) (append_assoc A B C)) rfl _ _).mp h.symm
lemma zs (D:LDC) (A B C:List D.Ob) :
  D.comp (D.tensMap (tensJoin D A B) (D.id (tensList D C))) (tensJoin D (A++B) C) =
   castHom D rfl (congrArg (tensList D) (append_assoc A B C).symm)
    (D.comp (D.assocT (tensList D A) (tensList D B) (tensList D C))
     (D.comp (D.tensMap (D.id (tensList D A)) (tensJoin D B C)) (tensJoin D A (B++C)))):=by
 have h:=j5 D A B C
 rw[z6] at h
 exact (u6 D rfl (congrArg (tensList D) (append_assoc A B C)) _ _).mp h
lemma zr (D:LDC) (A B C:List D.Ob) :
  D.comp (parSplit D (A++B) C) (D.parMap (parSplit D A B) (D.id (parList D C))) =
   castHom D (congrArg (parList D) (append_assoc A B C).symm) rfl
    (D.comp (parSplit D A (B++C))
     (D.comp (D.parMap (D.id (parList D A)) (parSplit D B C))
      (D.assocPInv (parList D A) (parList D B) (parList D C)))):=by
 have h:=f8 D A B C
 rw[y6] at h
 exact (u6 D (congrArg (parList D) (append_assoc A B C)) rfl _ _).mp h.symm
lemma za (D:LDC) (A B C:List D.Ob) :
  D.comp (D.parMap (parJoin D A B) (D.id (parList D C))) (parJoin D (A++B) C) =
   castHom D rfl (congrArg (parList D) (append_assoc A B C).symm)
    (D.comp (D.assocP (parList D A) (parList D B) (parList D C))
     (D.comp (D.parMap (D.id (parList D A)) (parJoin D B C)) (parJoin D A (B++C)))):=by
 have h:=l3 D A B C
 rw[z6] at h
 exact (u6 D rfl (congrArg (parList D) (append_assoc A B C)) _ _).mp h
lemma o9 (D:LDC) (S₁ S₂:List D.Ob) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v5 D S₂ (v0 D S₁ φ) =
   castHom D (congrArg (tensList D) (append_assoc S₁ Γ S₂).symm)
    (congrArg (tensList D) (append_assoc S₁ Δ S₂).symm)
    (v0 D S₁ (v5 D S₂ φ)):=by
 dsimp only[v5,v0]
 have hsplit:D.tensMap (D.comp (tensSplit D S₁ Γ) (D.comp (D.tensMap (D.id (tensList D S₁)) φ) (tensJoin D S₁ Δ))) (D.id (tensList D S₂)) =
   D.comp (D.tensMap (tensSplit D S₁ Γ) (D.id (tensList D S₂)))
    (D.comp (D.tensMap (D.tensMap (D.id (tensList D S₁)) φ) (D.id (tensList D S₂)))
     (D.tensMap (tensJoin D S₁ Δ) (D.id (tensList D S₂)))):=by
  rw[←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp]
 rw[hsplit,D.comp_assoc (D.tensMap (tensSplit D S₁ Γ) (D.id (tensList D S₂))),
  ←D.comp_assoc (tensSplit D (S₁++Γ) S₂),b4,
  D.comp_assoc (D.tensMap (D.tensMap (D.id (tensList D S₁)) φ) (D.id (tensList D S₂))),
  zs,z6,z6,y6,y2]
 congr 1
 have hnat:D.comp (D.assocTInv (tensList D S₁) (tensList D Γ) (tensList D S₂))
   (D.comp (D.tensMap (D.tensMap (D.id (tensList D S₁)) φ) (D.id (tensList D S₂)))
    (D.assocT (tensList D S₁) (tensList D Δ) (tensList D S₂))) =
   D.tensMap (D.id (tensList D S₁)) (D.tensMap φ (D.id (tensList D S₂))):=by
  rw[D.assocT_nat (D.id (tensList D S₁)) φ (D.id (tensList D S₂)),
   ←D.comp_assoc,D.assocTInv_assocT,D.id_comp]
 rw[D.comp_assoc,D.comp_assoc,
  ←D.comp_assoc (D.tensMap (D.tensMap (D.id (tensList D S₁)) φ) (D.id (tensList D S₂))),
  ←D.comp_assoc (D.assocTInv (tensList D S₁) (tensList D Γ) (tensList D S₂)),hnat]
 rw[←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (tensSplit D Γ S₂)),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.comp (tensSplit D Γ S₂) (D.tensMap φ (D.id (tensList D S₂))))),
  ←D.tens_comp,D.id_comp,D.comp_assoc (tensSplit D Γ S₂)]
lemma m4 (D:LDC) (Δ₁ Δ₂:List D.Ob) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  u9 D Δ₂ (t3 D Δ₁ ψ) =
   castHom D (congrArg (parList D) (append_assoc Δ₁ Γ Δ₂).symm)
    (congrArg (parList D) (append_assoc Δ₁ Δ Δ₂).symm)
    (t3 D Δ₁ (u9 D Δ₂ ψ)):=by
 dsimp only[u9,t3]
 have hsplit:D.parMap (D.comp (parSplit D Δ₁ Γ) (D.comp (D.parMap (D.id (parList D Δ₁)) ψ) (parJoin D Δ₁ Δ))) (D.id (parList D Δ₂)) =
   D.comp (D.parMap (parSplit D Δ₁ Γ) (D.id (parList D Δ₂)))
    (D.comp (D.parMap (D.parMap (D.id (parList D Δ₁)) ψ) (D.id (parList D Δ₂)))
     (D.parMap (parJoin D Δ₁ Δ) (D.id (parList D Δ₂)))):=by
  rw[←D.par_comp,D.id_comp,←D.par_comp,D.id_comp]
 rw[hsplit,D.comp_assoc (D.parMap (parSplit D Δ₁ Γ) (D.id (parList D Δ₂))),
  ←D.comp_assoc (parSplit D (Δ₁++Γ) Δ₂),zr,
  D.comp_assoc (D.parMap (D.parMap (D.id (parList D Δ₁)) ψ) (D.id (parList D Δ₂))),
  za,z6,z6,y6,y2]
 congr 1
 have hnat:D.comp (D.assocPInv (parList D Δ₁) (parList D Γ) (parList D Δ₂))
   (D.comp (D.parMap (D.parMap (D.id (parList D Δ₁)) ψ) (D.id (parList D Δ₂)))
    (D.assocP (parList D Δ₁) (parList D Δ) (parList D Δ₂))) =
   D.parMap (D.id (parList D Δ₁)) (D.parMap ψ (D.id (parList D Δ₂))):=by
  rw[D.assocP_nat (D.id (parList D Δ₁)) ψ (D.id (parList D Δ₂)),
   ←D.comp_assoc,D.assocPInv_assocP,D.id_comp]
 rw[D.comp_assoc,D.comp_assoc,
  ←D.comp_assoc (D.parMap (D.parMap (D.id (parList D Δ₁)) ψ) (D.id (parList D Δ₂))),
  ←D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Γ) (parList D Δ₂)),hnat]
 rw[←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (parSplit D Γ Δ₂)),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.comp (parSplit D Γ Δ₂) (D.parMap ψ (D.id (parList D Δ₂))))),
  ←D.par_comp,D.id_comp,D.comp_assoc (parSplit D Γ Δ₂)]
lemma c5 (D:LDC) (A B:List D.Ob) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v0 D A (v0 D B φ) =
   castHom D (congrArg (tensList D) (append_assoc A B Γ))
    (congrArg (tensList D) (append_assoc A B Δ))
    (v0 D (A++B) φ):=by
 dsimp only[v0]
 have hsplit:D.tensMap (D.id (tensList D A)) (D.comp (tensSplit D B Γ) (D.comp (D.tensMap (D.id (tensList D B)) φ) (tensJoin D B Δ))) =
   D.comp (D.tensMap (D.id (tensList D A)) (tensSplit D B Γ))
    (D.comp (D.tensMap (D.id (tensList D A)) (D.tensMap (D.id (tensList D B)) φ))
     (D.tensMap (D.id (tensList D A)) (tensJoin D B Δ))):=by
  rw[←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp]
 have hL:=m1 D A B Γ
 have hR:=j5 D A B Δ
 have hnat:D.tensMap (D.id (tensList D A)) (D.tensMap (D.id (tensList D B)) φ) =
   D.comp (D.assocTInv (tensList D A) (tensList D B) (tensList D Γ))
    (D.comp (D.tensMap (D.id (D.tens (tensList D A) (tensList D B))) φ)
     (D.assocT (tensList D A) (tensList D B) (tensList D Δ))):=by
  rw[←D.tens_id,D.assocT_nat (D.id (tensList D A)) (D.id (tensList D B)) φ,
   ←D.comp_assoc,D.assocTInv_assocT,D.id_comp]
 rw[hsplit,hnat]
 have hL':D.comp (tensSplit D A (B++Γ))
   (D.comp (D.tensMap (D.id (tensList D A)) (tensSplit D B Γ))
    (D.assocTInv (tensList D A) (tensList D B) (tensList D Γ))) =
   castHom D (congrArg (tensList D) (append_assoc A B Γ)) rfl
    (D.comp (tensSplit D (A++B) Γ) (D.tensMap (tensSplit D A B) (D.id (tensList D Γ)))):=by
  rw[←y6];exact hL.symm
 have hR':D.comp (D.assocT (tensList D A) (tensList D B) (tensList D Δ))
   (D.comp (D.tensMap (D.id (tensList D A)) (tensJoin D B Δ)) (tensJoin D A (B++Δ))) =
   castHom D rfl (congrArg (tensList D) (append_assoc A B Δ))
    (D.comp (D.tensMap (tensJoin D A B) (D.id (tensList D Δ))) (tensJoin D (A++B) Δ)):=by
  rw[←z6];exact hR
 rw[D.comp_assoc (D.tensMap (D.id (tensList D A)) (tensSplit D B Γ)),
  D.comp_assoc (D.assocTInv (tensList D A) (tensList D B) (tensList D Γ)),
  D.comp_assoc (D.tensMap (D.id (D.tens (tensList D A) (tensList D B))) φ),
  D.comp_assoc (D.assocTInv (tensList D A) (tensList D B) (tensList D Γ)),
  D.comp_assoc (D.tensMap (D.id (D.tens (tensList D A) (tensList D B))) φ),
  D.comp_assoc (D.assocT (tensList D A) (tensList D B) (tensList D Δ)),
  hR',
  ←D.comp_assoc (D.tensMap (D.id (tensList D A)) (tensSplit D B Γ)),
  ←D.comp_assoc (tensSplit D A (B++Γ)),
  hL',z6,z6,y6,y2]
 congr 1
 rw[D.comp_assoc (tensSplit D (A++B) Γ),
  ←D.comp_assoc (D.tensMap (tensSplit D A B) (D.id (tensList D Γ))),
  ←D.tens_comp,D.comp_id,D.id_comp,
  ←D.comp_assoc (D.tensMap (tensSplit D A B) φ),
  ←D.tens_comp,w9,D.comp_id]
lemma i8 (D:LDC) (A B:List D.Ob) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v5 D B (v5 D A φ) =
   castHom D (congrArg (tensList D) (append_assoc Γ A B).symm)
    (congrArg (tensList D) (append_assoc Δ A B).symm)
    (v5 D (A++B) φ):=by
 dsimp only[v5]
 have hsplit:D.tensMap (D.comp (tensSplit D Γ A) (D.comp (D.tensMap φ (D.id (tensList D A))) (tensJoin D Δ A))) (D.id (tensList D B)) =
   D.comp (D.tensMap (tensSplit D Γ A) (D.id (tensList D B)))
    (D.comp (D.tensMap (D.tensMap φ (D.id (tensList D A))) (D.id (tensList D B)))
     (D.tensMap (tensJoin D Δ A) (D.id (tensList D B)))):=by
  rw[←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp]
 rw[hsplit,D.comp_assoc (D.tensMap (tensSplit D Γ A) (D.id (tensList D B))),
  ←D.comp_assoc (tensSplit D (Γ++A) B),b4,
  D.comp_assoc (D.tensMap (D.tensMap φ (D.id (tensList D A))) (D.id (tensList D B))),
  zs,z6,z6,y6,y2]
 congr 1
 have hnat:D.comp (D.assocTInv (tensList D Γ) (tensList D A) (tensList D B))
   (D.comp (D.tensMap (D.tensMap φ (D.id (tensList D A))) (D.id (tensList D B)))
    (D.assocT (tensList D Δ) (tensList D A) (tensList D B))) =
   D.tensMap φ (D.id (D.tens (tensList D A) (tensList D B))):=by
  rw[←D.tens_id,D.assocT_nat φ (D.id (tensList D A)) (D.id (tensList D B)),
   ←D.comp_assoc,D.assocTInv_assocT,D.id_comp]
 rw[D.comp_assoc,D.comp_assoc,
  ←D.comp_assoc (D.tensMap (D.tensMap φ (D.id (tensList D A))) (D.id (tensList D B))),
  ←D.comp_assoc (D.assocTInv (tensList D Γ) (tensList D A) (tensList D B)),hnat,
  ←D.comp_assoc (D.tensMap (D.id (tensList D Γ)) (tensSplit D A B)),
  ←D.tens_comp,D.id_comp,D.comp_id,
  ←D.comp_assoc (D.tensMap φ (tensSplit D A B)),
  ←D.tens_comp,D.comp_id,w9]
lemma ww (D:LDC) (A B:List D.Ob) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  t3 D A (t3 D B ψ) =
   castHom D (congrArg (parList D) (append_assoc A B Γ))
    (congrArg (parList D) (append_assoc A B Δ))
    (t3 D (A++B) ψ):=by
 dsimp only[t3]
 have hsplit:D.parMap (D.id (parList D A)) (D.comp (parSplit D B Γ) (D.comp (D.parMap (D.id (parList D B)) ψ) (parJoin D B Δ))) =
   D.comp (D.parMap (D.id (parList D A)) (parSplit D B Γ))
    (D.comp (D.parMap (D.id (parList D A)) (D.parMap (D.id (parList D B)) ψ))
     (D.parMap (D.id (parList D A)) (parJoin D B Δ))):=by
  rw[←D.par_comp,D.id_comp,←D.par_comp,D.id_comp]
 have hL:=f8 D A B Γ
 have hR:=l3 D A B Δ
 have hnat:D.parMap (D.id (parList D A)) (D.parMap (D.id (parList D B)) ψ) =
   D.comp (D.assocPInv (parList D A) (parList D B) (parList D Γ))
    (D.comp (D.parMap (D.id (D.par (parList D A) (parList D B))) ψ)
     (D.assocP (parList D A) (parList D B) (parList D Δ))):=by
  rw[←D.par_id,D.assocP_nat (D.id (parList D A)) (D.id (parList D B)) ψ,
   ←D.comp_assoc,D.assocPInv_assocP,D.id_comp]
 rw[hsplit,hnat]
 have hL':D.comp (parSplit D A (B++Γ))
   (D.comp (D.parMap (D.id (parList D A)) (parSplit D B Γ))
    (D.assocPInv (parList D A) (parList D B) (parList D Γ))) =
   castHom D (congrArg (parList D) (append_assoc A B Γ)) rfl
    (D.comp (parSplit D (A++B) Γ) (D.parMap (parSplit D A B) (D.id (parList D Γ)))):=by
  rw[←y6];exact hL.symm
 have hR':D.comp (D.assocP (parList D A) (parList D B) (parList D Δ))
   (D.comp (D.parMap (D.id (parList D A)) (parJoin D B Δ)) (parJoin D A (B++Δ))) =
   castHom D rfl (congrArg (parList D) (append_assoc A B Δ))
    (D.comp (D.parMap (parJoin D A B) (D.id (parList D Δ))) (parJoin D (A++B) Δ)):=by
  rw[←z6];exact hR
 rw[D.comp_assoc (D.parMap (D.id (parList D A)) (parSplit D B Γ)),
  D.comp_assoc (D.assocPInv (parList D A) (parList D B) (parList D Γ)),
  D.comp_assoc (D.parMap (D.id (D.par (parList D A) (parList D B))) ψ),
  D.comp_assoc (D.assocPInv (parList D A) (parList D B) (parList D Γ)),
  D.comp_assoc (D.parMap (D.id (D.par (parList D A) (parList D B))) ψ),
  D.comp_assoc (D.assocP (parList D A) (parList D B) (parList D Δ)),
  hR',
  ←D.comp_assoc (D.parMap (D.id (parList D A)) (parSplit D B Γ)),
  ←D.comp_assoc (parSplit D A (B++Γ)),
  hL',z6,z6,y6,y2]
 congr 1
 rw[D.comp_assoc (parSplit D (A++B) Γ),
  ←D.comp_assoc (D.parMap (parSplit D A B) (D.id (parList D Γ))),
  ←D.par_comp,D.comp_id,D.id_comp,
  ←D.comp_assoc (D.parMap (parSplit D A B) ψ),
  ←D.par_comp,v8,D.comp_id]
lemma f9 (D:LDC) (A B:List D.Ob) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  u9 D B (u9 D A ψ) =
   castHom D (congrArg (parList D) (append_assoc Γ A B).symm)
    (congrArg (parList D) (append_assoc Δ A B).symm)
    (u9 D (A++B) ψ):=by
 dsimp only[u9]
 have hsplit:D.parMap (D.comp (parSplit D Γ A) (D.comp (D.parMap ψ (D.id (parList D A))) (parJoin D Δ A))) (D.id (parList D B)) =
   D.comp (D.parMap (parSplit D Γ A) (D.id (parList D B)))
    (D.comp (D.parMap (D.parMap ψ (D.id (parList D A))) (D.id (parList D B)))
     (D.parMap (parJoin D Δ A) (D.id (parList D B)))):=by
  rw[←D.par_comp,D.id_comp,←D.par_comp,D.id_comp]
 rw[hsplit,D.comp_assoc (D.parMap (parSplit D Γ A) (D.id (parList D B))),
  ←D.comp_assoc (parSplit D (Γ++A) B),zr,
  D.comp_assoc (D.parMap (D.parMap ψ (D.id (parList D A))) (D.id (parList D B))),
  za,z6,z6,y6,y2]
 congr 1
 have hnat:D.comp (D.assocPInv (parList D Γ) (parList D A) (parList D B))
   (D.comp (D.parMap (D.parMap ψ (D.id (parList D A))) (D.id (parList D B)))
    (D.assocP (parList D Δ) (parList D A) (parList D B))) =
   D.parMap ψ (D.id (D.par (parList D A) (parList D B))):=by
  rw[←D.par_id,D.assocP_nat ψ (D.id (parList D A)) (D.id (parList D B)),
   ←D.comp_assoc,D.assocPInv_assocP,D.id_comp]
 rw[D.comp_assoc,D.comp_assoc,
  ←D.comp_assoc (D.parMap (D.parMap ψ (D.id (parList D A))) (D.id (parList D B))),
  ←D.comp_assoc (D.assocPInv (parList D Γ) (parList D A) (parList D B)),hnat,
  ←D.comp_assoc (D.parMap (D.id (parList D Γ)) (parSplit D A B)),
  ←D.par_comp,D.id_comp,D.comp_id,
  ←D.comp_assoc (D.parMap ψ (parSplit D A B)),
  ←D.par_comp,D.comp_id,v8]
lemma w4 (D:LDC) {Γ S₁:List D.Ob} {X:D.Ob} {S₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X]))
  (g:D.Hom (tensList D (S₁++[X]++S₂)) (parList D Psi)) :
  z3 D f g =
   D.comp (v5 D S₂ (v0 D S₁ (Δ:=[X])
    (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X)))) g:=by
 dsimp only[z3,v5,v0]
 congr 1
 erw[←D.comp_assoc (D.tensMap (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (D.id (tensList D S₂))),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap (D.comp (tensSplit D S₁ Γ) (D.tensMap (D.id (tensList D S₁)) (D.comp f (D.rightUnitP X)))) (D.id (tensList D S₂))),
  ←D.tens_comp,D.id_comp,D.comp_assoc (tensSplit D S₁ Γ),
  ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.comp f (D.rightUnitP X))),
  ←D.tens_comp,D.id_comp]
 rfl
lemma u5 (D:LDC) {Γ Δ₁:List D.Ob} {X:D.Ob} {Δ₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X]++Δ₂)))
  (g:D.Hom (tensList D [X]) (parList D Psi)) :
  z9 D f g =
   D.comp f (u9 D Δ₂ (t3 D Δ₁ (Γ:=[X])
    (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g)))):=by
 dsimp only[z9,u9,t3]
 congr 1
 erw[←D.comp_assoc (D.parMap (D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (parSplit D Δ₁ [X]) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp]
 rfl
lemma c1 (D:LDC)
  {Γ S₁:List D.Ob} {X:D.Ob} {S₂ Δ₁:List D.Ob} {Y:D.Ob} {Δ₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X]))
  (g:D.Hom (tensList D (S₁++[X]++S₂)) (parList D (Δ₁++[Y]++Δ₂)))
  (h:D.Hom (tensList D [Y]) (parList D Psi)) :
  z9 D (z3 D f g) h =
   z3 D f (z9 D g h):=by
 dsimp only[z3,z9]
 exact D.comp_assoc _ g _
lemma i3 (D:LDC) {A B B' C:D.Ob} (hB:B=B')
  (f:D.Hom A B) (g:D.Hom B' C) :
  D.comp (castHom D rfl hB f) g=D.comp f (castHom D hB.symm rfl g):=by
 subst hB;rfl
lemma q0 (D:LDC) {A A' B B' C:D.Ob} (hA:A=A') (hB:B=B')
  (f:D.Hom A B) (g:D.Hom B' C) :
  D.comp (castHom D hA hB f) g=castHom D hA rfl (D.comp f (castHom D hB.symm rfl g)):=by
 subst hA;subst hB;rfl
lemma b5 (D:LDC) {A B:List D.Ob} (h:A=B) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v5 D A φ=castHom D (congrArg (fun X=>tensList D (Γ++X)) h.symm)
   (congrArg (fun X=>tensList D (Δ++X)) h.symm) (v5 D B φ):=by
 subst h;rfl
lemma zq (D:LDC) {A B:List D.Ob} (h:A=B) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  u9 D A ψ=castHom D (congrArg (fun X=>parList D (Γ++X)) h.symm)
   (congrArg (fun X=>parList D (Δ++X)) h.symm) (u9 D B ψ):=by
 subst h;rfl
lemma ui (D:LDC) (Θ₁ Θ₂ S₁ S₂:List D.Ob) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v5 D Θ₂ (v0 D Θ₁ (v5 D S₂ (v0 D S₁ φ))) =
   castHom D (congrArg (tensList D) (by simp only[append_assoc]))
    (congrArg (tensList D) (by simp only[append_assoc]))
    (v5 D (S₂++Θ₂) (v0 D (Θ₁++S₁) φ)):=by
 rw[o9 D Θ₁ Θ₂,
  i8 D S₂ Θ₂,xy,y2,
  o9 D S₁ (S₂++Θ₂),xy,y2,
  c5 D Θ₁ S₁,y2]
 ·
  have h:=o9 D (Θ₁++S₁) (S₂++Θ₂) φ
  rw[h,y2]
 all_goals simp only[append_assoc]
lemma ud (D:LDC) (Δ₁ Δ₂ Θ₁ Θ₂:List D.Ob) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  u9 D Δ₂ (t3 D Δ₁ (u9 D Θ₂ (t3 D Θ₁ ψ))) =
   castHom D (congrArg (parList D) (by simp only[append_assoc]))
    (congrArg (parList D) (by simp only[append_assoc]))
    (u9 D (Θ₂++Δ₂) (t3 D (Δ₁++Θ₁) ψ)):=by
 rw[m4 D Δ₁ Δ₂,
  f9 D Θ₂ Δ₂,xi,y2,
  m4 D Θ₁ (Θ₂++Δ₂),xi,y2,
  ww D Δ₁ Θ₁,y2]
 ·
  have h:=m4 D (Δ₁++Θ₁) (Θ₂++Δ₂) ψ
  rw[h,y2]
 all_goals simp only[append_assoc]
lemma wv (D:LDC) (S₁ S₂ S₃:List D.Ob) {Γ₁ Δ₁ Γ₂ Δ₂:List D.Ob}
  (φ:D.Hom (tensList D Γ₁) (tensList D Δ₁))
  (ψ:D.Hom (tensList D Γ₂) (tensList D Δ₂)) :
  D.comp (v5 D S₃ (v0 D (S₁++Γ₁++S₂) ψ))
   (castHom D
    (congrArg (tensList D) (show S₁++Γ₁++(S₂++Δ₂++S₃)=S₁++Γ₁++S₂++Δ₂++S₃ by simp only[append_assoc]))
    (congrArg (tensList D) (show S₁++Δ₁++(S₂++Δ₂++S₃)=S₁++Δ₁++S₂++Δ₂++S₃ by simp only[append_assoc]))
    (v5 D (S₂++Δ₂++S₃) (v0 D S₁ φ))) =
  castHom D
   (congrArg (tensList D) (show S₁++Γ₁++(S₂++Γ₂++S₃)=S₁++Γ₁++S₂++Γ₂++S₃ by simp only[append_assoc]))
   rfl
   (D.comp (v5 D (S₂++Γ₂++S₃) (v0 D S₁ φ))
    (castHom D
     (congrArg (tensList D) (show S₁++Δ₁++S₂++Γ₂++S₃=S₁++Δ₁++(S₂++Γ₂++S₃) by simp only[append_assoc]))
     rfl
     (v5 D S₃ (v0 D (S₁++Δ₁++S₂) ψ)))):=by
 have hL1:=o9 D (S₁++Γ₁++S₂) S₃ ψ
 have hR1:=o9 D (S₁++Δ₁++S₂) S₃ ψ
 have hL2:v5 D (S₂++Δ₂++S₃) (v0 D S₁ φ) =
   castHom D
    (congrArg (tensList D) (show S₁++Γ₁++S₂++(Δ₂++S₃)=S₁++Γ₁++(S₂++Δ₂++S₃) by simp only[append_assoc]))
    (congrArg (tensList D) (show S₁++Δ₁++S₂++(Δ₂++S₃)=S₁++Δ₁++(S₂++Δ₂++S₃) by simp only[append_assoc]))
    (v5 D (Δ₂++S₃) (v5 D S₂ (v0 D S₁ φ))):=by
  rw[b5 D (append_assoc S₂ Δ₂ S₃)]
  have h:=(u6 D (congrArg (tensList D) (append_assoc (S₁++Γ₁) S₂ (Δ₂++S₃)).symm)
   (congrArg (tensList D) (append_assoc (S₁++Δ₁) S₂ (Δ₂++S₃)).symm) _ _).mp
   (i8 D S₂ (Δ₂++S₃) (v0 D S₁ φ))
  rw[h,y2]
 have hR2:v5 D (S₂++Γ₂++S₃) (v0 D S₁ φ) =
   castHom D
    (congrArg (tensList D) (show S₁++Γ₁++S₂++(Γ₂++S₃)=S₁++Γ₁++(S₂++Γ₂++S₃) by simp only[append_assoc]))
    (congrArg (tensList D) (show S₁++Δ₁++S₂++(Γ₂++S₃)=S₁++Δ₁++(S₂++Γ₂++S₃) by simp only[append_assoc]))
    (v5 D (Γ₂++S₃) (v5 D S₂ (v0 D S₁ φ))):=by
  rw[b5 D (append_assoc S₂ Γ₂ S₃)]
  have h:=(u6 D (congrArg (tensList D) (append_assoc (S₁++Γ₁) S₂ (Γ₂++S₃)).symm)
   (congrArg (tensList D) (append_assoc (S₁++Δ₁) S₂ (Γ₂++S₃)).symm) _ _).mp
   (i8 D S₂ (Γ₂++S₃) (v0 D S₁ φ))
  rw[h,y2]
 rw[hL1,hL2,hR1,hR2,y2,y2,
  k0,k0,y2]
 congr 1
 exact (zh D (v5 D S₂ (v0 D S₁ φ)) (v5 D S₃ ψ)).symm
lemma vv (D:LDC) (Δ₁ Δ₂ Δ₃:List D.Ob) {Γ₁ Θ₁ Γ₂ Θ₂:List D.Ob}
  (φ:D.Hom (parList D Γ₁) (parList D Θ₁))
  (ψ:D.Hom (parList D Γ₂) (parList D Θ₂)) :
  D.comp (u9 D (Δ₂++Γ₂++Δ₃) (t3 D Δ₁ φ))
   (castHom D
    (congrArg (parList D) (show Δ₁++Θ₁++Δ₂++Γ₂++Δ₃=Δ₁++Θ₁++(Δ₂++Γ₂++Δ₃) by simp only[append_assoc]))
    rfl
    (u9 D Δ₃ (t3 D (Δ₁++Θ₁++Δ₂) ψ))) =
  castHom D
   (congrArg (parList D) (show Δ₁++Γ₁++Δ₂++Γ₂++Δ₃=Δ₁++Γ₁++(Δ₂++Γ₂++Δ₃) by simp only[append_assoc]))
   rfl
   (D.comp (u9 D Δ₃ (t3 D (Δ₁++Γ₁++Δ₂) ψ))
    (castHom D
     (congrArg (parList D) (show Δ₁++Γ₁++(Δ₂++Θ₂++Δ₃)=Δ₁++Γ₁++Δ₂++Θ₂++Δ₃ by simp only[append_assoc]))
     (congrArg (parList D) (show Δ₁++Θ₁++(Δ₂++Θ₂++Δ₃)=Δ₁++Θ₁++Δ₂++Θ₂++Δ₃ by simp only[append_assoc]))
     (u9 D (Δ₂++Θ₂++Δ₃) (t3 D Δ₁ φ)))):=by
 have hL1:=m4 D (Δ₁++Θ₁++Δ₂) Δ₃ ψ
 have hR1:=m4 D (Δ₁++Γ₁++Δ₂) Δ₃ ψ
 have hL2:u9 D (Δ₂++Γ₂++Δ₃) (t3 D Δ₁ φ) =
   castHom D
    (congrArg (parList D) (show Δ₁++Γ₁++Δ₂++(Γ₂++Δ₃)=Δ₁++Γ₁++(Δ₂++Γ₂++Δ₃) by simp only[append_assoc]))
    (congrArg (parList D) (show Δ₁++Θ₁++Δ₂++(Γ₂++Δ₃)=Δ₁++Θ₁++(Δ₂++Γ₂++Δ₃) by simp only[append_assoc]))
    (u9 D (Γ₂++Δ₃) (u9 D Δ₂ (t3 D Δ₁ φ))):=by
  rw[zq D (append_assoc Δ₂ Γ₂ Δ₃)]
  have h:=(u6 D (congrArg (parList D) (append_assoc (Δ₁++Γ₁) Δ₂ (Γ₂++Δ₃)).symm)
   (congrArg (parList D) (append_assoc (Δ₁++Θ₁) Δ₂ (Γ₂++Δ₃)).symm) _ _).mp
   (f9 D Δ₂ (Γ₂++Δ₃) (t3 D Δ₁ φ))
  rw[h,y2]
 have hR2:u9 D (Δ₂++Θ₂++Δ₃) (t3 D Δ₁ φ) =
   castHom D
    (congrArg (parList D) (show Δ₁++Γ₁++Δ₂++(Θ₂++Δ₃)=Δ₁++Γ₁++(Δ₂++Θ₂++Δ₃) by simp only[append_assoc]))
    (congrArg (parList D) (show Δ₁++Θ₁++Δ₂++(Θ₂++Δ₃)=Δ₁++Θ₁++(Δ₂++Θ₂++Δ₃) by simp only[append_assoc]))
    (u9 D (Θ₂++Δ₃) (u9 D Δ₂ (t3 D Δ₁ φ))):=by
  rw[zq D (append_assoc Δ₂ Θ₂ Δ₃)]
  have h:=(u6 D (congrArg (parList D) (append_assoc (Δ₁++Γ₁) Δ₂ (Θ₂++Δ₃)).symm)
   (congrArg (parList D) (append_assoc (Δ₁++Θ₁) Δ₂ (Θ₂++Δ₃)).symm) _ _).mp
   (f9 D Δ₂ (Θ₂++Δ₃) (t3 D Δ₁ φ))
  rw[h,y2]
 rw[hL1,hL2,hR1,hR2,y2,y2,
  k0,k0,y2]
 congr 1
 exact yr D (u9 D Δ₂ (t3 D Δ₁ φ)) (u9 D Δ₃ ψ)
lemma b6 (D:LDC)
  {Γ S₁:List D.Ob} {X:D.Ob} {S₂:List D.Ob} {Y:D.Ob} {Θ₁ Θ₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X]))
  (g:D.Hom (tensList D (S₁++[X]++S₂)) (parList D [Y]))
  (h:D.Hom (tensList D (Θ₁++[Y]++Θ₂)) (parList D Psi)) :
  z3 D (z3 D f g) h =
   (by
    have _t:=z3 D (S₁:=Θ₁++S₁) (S₂:=S₂++Θ₂) f
     (by have _u:=z3 D g h;simp only[append_assoc] at _u ⊢;exact _u)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 dsimp only
 rw[n4 D (congrArg (tensList D) (by simp only[append_assoc])) rfl]
 rw[m2 D (congrArg (tensList D) (by simp only[append_assoc])) rfl]
 rw[n4 D (congrArg (tensList D) (by simp only[append_assoc])) rfl]
 rw[m2 D (congrArg (tensList D) (by simp only[append_assoc])) rfl]
 rw[w4,w4,w4,w4]
 rw[y2,y2]
 erw[D.comp_assoc (v5 D S₂ (v0 D S₁ _)),
  D.comp_assoc (v5 D S₂ (v0 D S₁ _)),
  ←uz,←uy,D.comp_assoc,
  ui,q0]
lemma vl (D:LDC) {A B B' C C' E:D.Ob}
  (hB:B'=B) (hC:C=C')
  (f:D.Hom A B) (g:D.Hom B' C') (h:D.Hom C E) :
  D.comp f (castHom D hB rfl (D.comp g (castHom D hC rfl h))) =
  D.comp (D.comp f (castHom D hB hC.symm g)) h:=by
 subst hB;subst hC;exact (D.comp_assoc f g h).symm
lemma vk (D:LDC) {A A' B B' C E:D.Ob}
  (hA:A=A') (hB:B'=B)
  (f:D.Hom A B) (g:D.Hom B' C) (h:D.Hom C E) :
  castHom D hA rfl (D.comp f (castHom D hB rfl (D.comp g h))) =
  D.comp (castHom D hA rfl (D.comp f (castHom D hB rfl g))) h:=by
 subst hA;subst hB;exact (D.comp_assoc f g h).symm
lemma xh (D:LDC) {A B B' C C' E:D.Ob}
  (hB:B=B') (hC:C=C')
  (f:D.Hom A B) (g:D.Hom B' C) (h:D.Hom C' E) :
  D.comp (castHom D rfl hC (D.comp (castHom D rfl hB f) g)) h =
  D.comp f (castHom D hB.symm rfl (D.comp g (castHom D hC.symm rfl h))):=by
 subst hB;subst hC;exact D.comp_assoc f g h
lemma xg (D:LDC) {A B C C' E E':D.Ob}
  (hC:C=C') (hE:E=E')
  (f:D.Hom A B) (g:D.Hom B C) (h:D.Hom C' E) :
  castHom D rfl hE (D.comp (castHom D rfl hC (D.comp f g)) h) =
  D.comp f (castHom D rfl hE (D.comp g (castHom D hC.symm rfl h))):=by
 subst hC;subst hE;exact D.comp_assoc f g h
lemma b7 (D:LDC)
  {Γ₁ Γ₂ S₁:List D.Ob} {X:D.Ob} {S₂:List D.Ob} {Y:D.Ob} {S₃ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ₁) (parList D [X]))
  (g:D.Hom (tensList D Γ₂) (parList D [Y]))
  (h:D.Hom (tensList D (S₁++[X]++S₂++[Y]++S₃)) (parList D Psi)) :
  z3 D (S₁:=S₁++Γ₁++S₂) (S₂:=S₃) g
   (by
    have _t:=z3 D (S₁:=S₁) (S₂:=S₂++[Y]++S₃) f
     (by have _u:=h;simp only[append_assoc] at _u ⊢;exact _u)
    simp only[append_assoc] at _t ⊢;exact _t) =
   (by
    have _t:=z3 D (S₁:=S₁) (S₂:=S₂++Γ₂++S₃) f
     (by
      have _u:=z3 D (S₁:=S₁++[X]++S₂) (S₂:=S₃) g h
      simp only[append_assoc] at _u ⊢;exact _u)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 dsimp only
 repeat rw[n4 D (congrArg (tensList D) (by simp only[append_assoc])) rfl]
 repeat rw[m2 D (congrArg (tensList D) (by simp only[append_assoc])) rfl]
 rw[w4,w4,w4,w4]
 repeat rw[y2]
 have hd:=wv D S₁ S₂ S₃
  (Δ₁:=[X]) (Δ₂:=[Y])
  (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))
  (D.comp (D.comp g (D.rightUnitP Y)) (D.rightUnitTInv Y))
 rw[vl,vk,hd]
lemma zy (D:LDC)
  {Γ Δ₁:List D.Ob} {X:D.Ob} {Δ₂:List D.Ob} {Y:D.Ob} {Θ₁ Θ₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X]++Δ₂)))
  (g:D.Hom (tensList D [X]) (parList D (Θ₁++[Y]++Θ₂)))
  (h:D.Hom (tensList D [Y]) (parList D Psi)) :
  z9 D (Δ₁:=Δ₁++Θ₁) (Δ₂:=Θ₂++Δ₂)
   (by have _t:=z9 D f g;simp only[append_assoc] at _t ⊢;exact _t) h =
   (by
    have _t:=z9 D f (z9 D (Δ₁:=Θ₁) (Δ₂:=Θ₂) g h)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 dsimp only
 rw[n4 D rfl (congrArg (parList D) (by simp only[append_assoc]))]
 rw[m2 D rfl (congrArg (parList D) (by simp only[append_assoc]))]
 rw[n4 D rfl (congrArg (parList D) (by simp only[append_assoc]))]
 rw[m2 D rfl (congrArg (parList D) (by simp only[append_assoc]))]
 rw[u5,u5,u5,u5]
 rw[y2,y2]
 erw[←D.comp_assoc (D.rightUnitTInv X) g,←D.comp_assoc (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g),
  ←uk,←uj,ud]
 have haux:∀{A B C C' E E':D.Ob} (hC:C=C') (hE:E=E')
   (p:D.Hom A B) (q:D.Hom B C) (r:D.Hom C' E'),
   D.comp (castHom D rfl hC (D.comp p q)) r =
   castHom D rfl hE (D.comp p (D.comp q (castHom D hC.symm hE.symm r))):=by
  intro A B C C' E E' hC hE p q r;subst hC;subst hE;exact D.comp_assoc p q r
 exact haux _ _ _ _ _
lemma zx (D:LDC)
  {Γ Δ₁:List D.Ob} {X:D.Ob} {Δ₂:List D.Ob} {Y:D.Ob} {Δ₃ Psi₁ Psi₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X]++Δ₂++[Y]++Δ₃)))
  (g:D.Hom (tensList D [X]) (parList D Psi₁))
  (h:D.Hom (tensList D [Y]) (parList D Psi₂)) :
  z9 D (Δ₁:=Δ₁++Psi₁++Δ₂) (Δ₂:=Δ₃)
   (by
    have _t:=z9 D (Δ₁:=Δ₁) (Δ₂:=Δ₂++[Y]++Δ₃)
     (by have _u:=f;simp only[append_assoc] at _u ⊢;exact _u) g
    simp only[append_assoc] at _t ⊢;exact _t) h =
   (by
    have _t:=z9 D (Δ₁:=Δ₁) (Δ₂:=Δ₂++Psi₂++Δ₃)
     (by
      have _u:=z9 D (Δ₁:=Δ₁++[X]++Δ₂) (Δ₂:=Δ₃) f h
      simp only[append_assoc] at _u ⊢;exact _u) g
    simp only[append_assoc] at _t ⊢;exact _t):=by
 dsimp only
 repeat rw[n4 D rfl (congrArg (parList D) (by simp only[append_assoc]))]
 repeat rw[m2 D rfl (congrArg (parList D) (by simp only[append_assoc]))]
 rw[u5,u5,u5,u5]
 repeat rw[y2]
 have hd:=vv D Δ₁ Δ₂ Δ₃
  (Γ₁:=[X]) (Γ₂:=[Y])
  (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))
  (D.comp (D.rightUnitP Y) (D.comp (D.rightUnitTInv Y) h))
 rw[xh,xg,hd,y2,z6]
 have hpull:∀{A B C C' D':D.Ob} (h1:C=B) (h2:C'=D') (p:D.Hom A B) (q:D.Hom C C'),
   D.comp p (castHom D h1 h2 q)=castHom D rfl h2 (D.comp p (castHom D h1 rfl q)):=by
  intro A B C C' D' h1 h2 p q;subst h1;subst h2;rfl
 erw[hpull,hpull,z6,y2,y2]
lemma k1 (D:LDC) {A B:D.Ob} (hA:A=A) (hB:B=B) (f:D.Hom A B) :
  castHom D hA hB f=f:=rfl
lemma zg (D:LDC) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v0 D [] φ=φ:=by
 dsimp only[v0,tensSplit,tensJoin,tensList]
 erw[D.leftUnitT_nat φ,←D.comp_assoc,D.leftUnitTInv_leftUnitT,D.id_comp]
lemma g3 (D:LDC) {Γ Δ:List D.Ob}
  (φ:D.Hom (tensList D Γ) (tensList D Δ)) :
  v5 D [] φ =
   castHom D (congrArg (tensList D) (append_nil Γ).symm)
    (congrArg (tensList D) (append_nil Δ).symm) φ:=by
 dsimp only[v5]
 have h1:=s5 D Γ
 have h2:=p3 D Δ
 have h1':tensSplit D Γ [] =
   castHom D (congrArg (tensList D) (append_nil Γ).symm) rfl (D.rightUnitTInv (tensList D Γ)) :=
  (u6 D (congrArg (tensList D) (append_nil Γ)) rfl _ _).mp h1
 have h2':tensJoin D Δ [] =
   castHom D rfl (congrArg (tensList D) (append_nil Δ).symm) (D.rightUnitT (tensList D Δ)) :=
  (u6 D rfl (congrArg (tensList D) (append_nil Δ)) _ _).mp h2
 erw[h1',h2',z6,z6,y6,y2]
 congr 1
 erw[D.rightUnitT_nat φ,←D.comp_assoc,D.rightUnitTInv_rightUnitT,D.id_comp]
lemma uc (D:LDC) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  t3 D [] ψ=ψ:=by
 dsimp only[t3,parSplit,parJoin,parList]
 erw[D.leftUnitP_nat ψ,←D.comp_assoc,D.leftUnitPInv_leftUnitP,D.id_comp]
lemma ub (D:LDC) {Γ Δ:List D.Ob}
  (ψ:D.Hom (parList D Γ) (parList D Δ)) :
  u9 D [] ψ =
   castHom D (congrArg (parList D) (append_nil Γ).symm)
    (congrArg (parList D) (append_nil Δ).symm) ψ:=by
 dsimp only[u9]
 have h1:=n3 D Γ
 have h2:=r4 D Δ
 have h1':parSplit D Γ [] =
   castHom D (congrArg (parList D) (append_nil Γ).symm) rfl (D.rightUnitPInv (parList D Γ)) :=
  (u6 D (congrArg (parList D) (append_nil Γ)) rfl _ _).mp h1
 have h2':parJoin D Δ [] =
   castHom D rfl (congrArg (parList D) (append_nil Δ).symm) (D.rightUnitP (parList D Δ)) :=
  (u6 D rfl (congrArg (parList D) (append_nil Δ)) _ _).mp h2
 erw[h1',h2',z6,z6,y6,y2]
 congr 1
 erw[D.rightUnitP_nat ψ,←D.comp_assoc,D.rightUnitPInv_rightUnitP,D.id_comp]
lemma b8 (D:LDC)
  {Γ Δ₂ S₁:List D.Ob} {X:D.Ob} {S₁':List D.Ob} {Y:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X]))
  (g:D.Hom (tensList D (S₁++[X])) (parList D (Y :: Δ₂)))
  (h:D.Hom (tensList D (S₁'++[Y])) (parList D Psi)) :
  s2 D
   (by
    have _u:=z3 D (S₁:=S₁) (S₂:=[]) f (by simp only[append_nil];exact g)
    simp only[append_nil] at _u ⊢;exact _u) h =
   (by
    have _t:=z3 D (S₁:=S₁'++S₁) (S₂:=[]) f
     (by simp only[append_assoc,append_nil];exact s2 D g h)
    simp only[append_assoc,append_nil] at _t ⊢;exact _t):=by
 dsimp only
 repeat rw[n4 D (congrArg (tensList D) (by simp only[append_assoc,append_nil])) rfl]
 repeat rw[m2 D (congrArg (tensList D) (by simp only[append_assoc,append_nil])) rfl]
 rw[w4,w4,g3,g3]
 rw[q0,y2,y2,q0,y2,y2]
 rw[k1,k1]
 dsimp only[s2]
 have h1:D.comp (tensSplit D S₁' (S₁++Γ))
   (D.tensMap (D.id (tensList D S₁'))
    (D.comp (v0 D S₁ (Δ:=[X]) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))) g)) =
   D.comp (v0 D S₁' (v0 D S₁ (Δ:=[X]) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))))
    (D.comp (tensSplit D S₁' (S₁++[X])) (D.tensMap (D.id (tensList D S₁')) g)):=by
  dsimp only[v0]
  rw[D.comp_assoc (tensSplit D S₁' (S₁++Γ)),
   D.comp_assoc (D.tensMap (D.id (tensList D S₁')) _),
   ←D.comp_assoc (tensJoin D S₁' (S₁++[X])),w6,D.id_comp]
  congr 1
  rw[←D.tens_comp,D.id_comp]
 rw[←D.comp_assoc (tensSplit D S₁' (S₁++Γ)),h1,c5 D S₁' S₁,
  q0,y6,D.comp_assoc,y6,D.comp_assoc]
lemma b9 (D:LDC)
  {Γ Δ₂ S₁:List D.Ob} {X Y:D.Ob} {Psi₁:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (X :: Δ₂)))
  (g:D.Hom (tensList D (S₁++[X])) (parList D [Y]))
  (h:D.Hom (tensList D [Y]) (parList D Psi₁)) :
  s2 D f (by
    have _u:=z3 D (S₁:=[]) (S₂:=[]) g h
    simp only[nil_append,append_nil] at _u ⊢;exact _u) =
   (by
    have _t:=z9 D (Δ₁:=[]) (Δ₂:=Δ₂) (s2 D f g) h
    simp only[nil_append] at _t ⊢;exact _t):=by
 dsimp only
 rw[m2 D (congrArg (tensList D) (by simp only[nil_append,append_nil])) rfl]
 rw[w4,u5,
  zg,g3,uc,
  q0,y2,k1,k1]
 dsimp only[s2,u9]
 erw[D.comp_assoc (tensSplit D S₁ Γ),D.comp_assoc (D.tensMap (D.id (tensList D S₁)) f),
  D.comp_assoc (D.distL (tensList D S₁) X (parList D Δ₂)),
  D.comp_assoc (D.parMap _ (D.id (parList D Δ₂))),
  ←D.comp_assoc (parJoin D [Y] Δ₂),v6,D.id_comp,
  ←D.comp_assoc (D.parMap _ (D.id (parList D Δ₂))),←D.par_comp,D.id_comp,
  D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)),
  D.comp_assoc (tensJoin D S₁ [X]),D.comp_assoc g,D.comp_assoc g,D.comp_assoc (D.rightUnitP Y)]
 rfl
lemma a0 (D:LDC)
  {Γ Δ₁:List D.Ob} {X Y:D.Ob} {S₂' Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X]))
  (g:D.Hom (tensList D [X]) (parList D (Δ₁++[Y])))
  (h:D.Hom (tensList D (Y :: S₂')) (parList D Psi)) :
  s3 D (by
    have _u:=z3 D (S₁:=[]) (S₂:=[]) f g
    simp only[nil_append,append_nil] at _u ⊢;exact _u) h =
   (by
    have _t:=z3 D (S₁:=[]) (S₂:=S₂') f (s3 D g h)
    simp only[nil_append] at _t ⊢;exact _t):=by
 dsimp only
 rw[m2 D (congrArg (tensList D) (by simp only[nil_append,append_nil])) rfl]
 rw[w4,w4,
  zg,g3,
  q0,y2,k1,k1]
 dsimp only[s3,v5]
 erw[D.comp_assoc (tensSplit D Γ S₂'),D.comp_assoc (D.tensMap _ (D.id (tensList D S₂'))),
  ←D.comp_assoc (tensJoin D [X] S₂'),w6,D.id_comp,
  ←D.comp_assoc (D.tensMap _ (D.id (tensList D S₂'))),←D.tens_comp,D.id_comp,
  D.comp_assoc (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))]
 symm
 erw[←D.comp_assoc (D.tensMap (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X)) (D.id (tensList D S₂'))),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap (D.comp _ _) (D.id (tensList D S₂'))),
  ←D.tens_comp,D.id_comp]
 rfl
lemma a1 (D:LDC)
  {Γ Δ₁:List D.Ob} {X:D.Ob} {S₂:List D.Ob} {Y:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X])))
  (g:D.Hom (tensList D (X :: S₂)) (parList D [Y]))
  (h:D.Hom (tensList D [Y]) (parList D Psi)) :
  s3 D f (by
    have _u:=z3 D (S₁:=[]) (S₂:=[]) g h
    simp only[nil_append,append_nil] at _u ⊢;exact _u) =
   (by
    have _t:=z9 D (Δ₁:=Δ₁) (Δ₂:=[]) (by simp only[append_nil];exact s3 D (Psi:=[Y]) f g) h
    simp only[append_nil] at _t ⊢;exact _t):=by
 dsimp only
 rw[m2 D (congrArg (tensList D) (by simp only[nil_append,append_nil])) rfl]
 rw[m2 D rfl (congrArg (parList D) (by simp only[append_nil]))]
 rw[n4 D rfl (congrArg (parList D) (by simp only[append_nil]))]
 rw[w4,u5,
  zg,g3,ub,
  q0,y2,k1,k1,
  k0,y2,k1]
 dsimp only[s3,t3]
 erw[D.comp_assoc (tensSplit D Γ S₂),D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D S₂))),
  D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D S₂))),
  D.comp_assoc (D.distR (parList D Δ₁) X (tensList D S₂)),
  D.comp_assoc (D.parMap (D.id (parList D Δ₁)) g),
  ←D.comp_assoc (parJoin D Δ₁ [Y]),v6,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) g),←D.par_comp,D.id_comp,
  D.comp_assoc g (D.rightUnitP Y),D.comp_assoc g,D.comp_assoc (D.rightUnitP Y)]
 rfl
lemma f3 (D:LDC) {L₁ L₂:List D.Ob} {Y:D.Ob} (h:L₁=L₂)
  (f:D.Hom (tensList D L₂) Y) :
  (h▸f:D.Hom (tensList D L₁) Y)=castHom D (congrArg (tensList D) h.symm) rfl f:=by
 subst h;rfl
lemma e0 (D:LDC) {X:D.Ob} {L₁ L₂:List D.Ob} (h:L₁=L₂)
  (f:D.Hom X (parList D L₂)) :
  (h▸f:D.Hom X (parList D L₁))=castHom D rfl (congrArg (parList D) h.symm) f:=by
 subst h;rfl
lemma p8 (D:LDC) {A A' B B' C C':D.Ob}
  (f:D.Hom A A') (g:D.Hom B B') (h:D.Hom C C') :
  D.comp (D.tensMap f (D.tensMap g h)) (D.assocTInv A' B' C') =
   D.comp (D.assocTInv A B C) (D.tensMap (D.tensMap f g) h):=by
 have h0:=congrArg (fun k=>D.comp (D.assocTInv A B C) (D.comp k (D.assocTInv A' B' C'))) (D.assocT_nat f g h)
 rw[D.comp_assoc (D.assocT A B C),←D.comp_assoc (D.assocTInv A B C) (D.assocT A B C),
  D.assocTInv_assocT,D.id_comp,
  D.comp_assoc (D.tensMap (D.tensMap f g) h),
  D.assocT_inv,D.comp_id] at h0
 exact h0.symm
lemma o1 (D:LDC) {A A' B B' C C':D.Ob}
  (f:D.Hom A A') (g:D.Hom B B') (h:D.Hom C C') :
  D.comp (D.parMap f (D.parMap g h)) (D.assocPInv A' B' C') =
   D.comp (D.assocPInv A B C) (D.parMap (D.parMap f g) h):=by
 have h0:=congrArg (fun k=>D.comp (D.assocPInv A B C) (D.comp k (D.assocPInv A' B' C'))) (D.assocP_nat f g h)
 rw[D.comp_assoc (D.assocP A B C),←D.comp_assoc (D.assocPInv A B C) (D.assocP A B C),
  D.assocPInv_assocP,D.id_comp,
  D.comp_assoc (D.parMap (D.parMap f g) h),
  D.assocP_inv,D.comp_id] at h0
 exact h0.symm
lemma ux (D:LDC)
  {Γ Δ₂ S₁:List D.Ob} {X:D.Ob} {Δ₂':List D.Ob} {Y:D.Ob} {S₁' Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (X :: Δ₂)))
  (g:D.Hom (tensList D (S₁++[X])) (parList D (Y :: Δ₂')))
  (h:D.Hom (tensList D (S₁'++[Y])) (parList D Psi)) :
  s2 D (s2 D f g) h =
   (by
    have _t:=s2 D (S₁:=S₁'++S₁) f (append_assoc S₁' S₁ [X]▸s2 D g h)
    simp only[append_assoc] at _t;exact _t):=by
 dsimp only
 rw[m2 D (congrArg (tensList D) (append_assoc S₁' S₁ Γ))
  (congrArg (parList D) (append_assoc Psi Δ₂' Δ₂))]
 rw[f3 D (append_assoc S₁' S₁ [X])]
 dsimp only[s2]
 let g':D.Hom (D.tens (tensList D S₁) X) (D.par Y (parList D Δ₂')) :=
  D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (D.comp (tensJoin D S₁ [X]) g)
 let h':D.Hom (D.tens (tensList D S₁') Y) (parList D Psi) :=
  D.comp (D.tensMap (D.id (tensList D S₁')) (D.rightUnitTInv Y)) (D.comp (tensJoin D S₁' [Y]) h)
 have hTail:D.comp (D.tensMap (D.id (tensList D S₁')) (parJoin D (Y :: Δ₂') Δ₂))
   (D.comp (D.distL (tensList D S₁') Y (parList D (Δ₂'++Δ₂)))
    (D.comp (D.parMap h' (D.id (parList D (Δ₂'++Δ₂)))) (parJoin D Psi (Δ₂'++Δ₂)))) =
   castHom D rfl (congrArg (parList D) (append_assoc Psi Δ₂' Δ₂))
    (D.comp (D.distL (tensList D S₁') (D.par Y (parList D Δ₂')) (parList D Δ₂))
     (D.comp (D.parMap (D.comp (D.distL (tensList D S₁') Y (parList D Δ₂'))
      (D.comp (D.parMap h' (D.id (parList D Δ₂'))) (parJoin D Psi Δ₂'))) (D.id (parList D Δ₂)))
      (parJoin D (Psi++Δ₂') Δ₂))):=by
  dsimp only[parJoin,parList]
  have h1:D.tensMap (D.id (tensList D S₁')) (D.comp (D.assocP Y (parList D Δ₂') (parList D Δ₂))
    (D.parMap (D.id Y) (parJoin D Δ₂' Δ₂))) =
    D.comp (D.tensMap (D.id (tensList D S₁')) (D.assocP Y (parList D Δ₂') (parList D Δ₂)))
     (D.tensMap (D.id (tensList D S₁')) (D.parMap (D.id Y) (parJoin D Δ₂' Δ₂))):=by
   rw[←D.tens_comp,D.id_comp]
  erw[h1,D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.assocP Y (parList D Δ₂') (parList D Δ₂))),
   ←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.parMap (D.id Y) (parJoin D Δ₂' Δ₂))),
   D.distL_nat (D.id (tensList D S₁')) (D.id Y) (parJoin D Δ₂' Δ₂),
   D.tens_id,
   D.comp_assoc (D.distL (tensList D S₁') Y (D.par (parList D Δ₂') (parList D Δ₂))),
   ←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.assocP Y (parList D Δ₂') (parList D Δ₂)))]
  have hdp:D.comp (D.tensMap (D.id (tensList D S₁')) (D.assocP Y (parList D Δ₂') (parList D Δ₂)))
    (D.distL (tensList D S₁') Y (D.par (parList D Δ₂') (parList D Δ₂))) =
    D.comp (D.distL (tensList D S₁') (D.par Y (parList D Δ₂')) (parList D Δ₂))
     (D.comp (D.parMap (D.distL (tensList D S₁') Y (parList D Δ₂')) (D.id (parList D Δ₂)))
      (D.assocP (D.tens (tensList D S₁') Y) (parList D Δ₂') (parList D Δ₂))):=by
   have h0:=congrArg (fun k=>D.comp (D.tensMap (D.id (tensList D S₁')) (D.assocP Y (parList D Δ₂') (parList D Δ₂)))
    (D.comp k (D.assocP (D.tens (tensList D S₁') Y) (parList D Δ₂') (parList D Δ₂))))
    (D.distL_assocP (tensList D S₁') Y (parList D Δ₂') (parList D Δ₂))
   rw[←D.comp_assoc (D.tensMap _ _),←D.comp_assoc (D.tensMap _ _),
    ←D.tens_comp,D.id_comp,D.assocP_inv,D.tens_id,D.id_comp,
    D.comp_assoc (D.distL (tensList D S₁') Y (D.par (parList D Δ₂') (parList D Δ₂))),
    D.assocPInv_assocP,D.comp_id] at h0
   rw[D.comp_assoc (D.distL (tensList D S₁') (D.par Y (parList D Δ₂')) (parList D Δ₂))] at h0
   exact h0.symm
  rw[hdp]
  rw[D.comp_assoc (D.distL (tensList D S₁') (D.par Y (parList D Δ₂')) (parList D Δ₂)),
   D.comp_assoc (D.parMap (D.distL (tensList D S₁') Y (parList D Δ₂')) (D.id (parList D Δ₂))),
   ←D.comp_assoc (D.parMap (D.id (D.tens (tensList D S₁') Y)) (parJoin D Δ₂' Δ₂)),
   ←D.par_comp,D.id_comp,D.comp_id]
  have h2:D.parMap h' (parJoin D Δ₂' Δ₂) =
    D.comp (D.parMap h' (D.id (D.par (parList D Δ₂') (parList D Δ₂))))
     (D.parMap (D.id (parList D Psi)) (parJoin D Δ₂' Δ₂)):=by
   rw[←D.par_comp,D.comp_id,D.id_comp]
  rw[h2,←D.comp_assoc (D.assocP (D.tens (tensList D S₁') Y) (parList D Δ₂') (parList D Δ₂)),
   ←D.comp_assoc (D.assocP (D.tens (tensList D S₁') Y) (parList D Δ₂') (parList D Δ₂)),
   ←D.par_id (parList D Δ₂') (parList D Δ₂),
   ←D.assocP_nat h' (D.id (parList D Δ₂')) (D.id (parList D Δ₂))]
  rw[D.comp_assoc (D.parMap (D.parMap h' (D.id (parList D Δ₂'))) (D.id (parList D Δ₂))),
   D.comp_assoc (D.parMap (D.parMap h' (D.id (parList D Δ₂'))) (D.id (parList D Δ₂))),
   D.comp_assoc (D.assocP (parList D Psi) (parList D Δ₂') (parList D Δ₂)),
   l3 D Psi Δ₂' Δ₂,
   z6,z6,z6,z6]
  congr 1;congr 1
  rw[←D.comp_assoc (D.parMap (D.parMap h' (D.id (parList D Δ₂'))) (D.id (parList D Δ₂))),
   ←D.par_comp,D.id_comp,
   ←D.comp_assoc (D.parMap (D.distL (tensList D S₁') Y (parList D Δ₂')) (D.id (parList D Δ₂))),
   ←D.par_comp,D.id_comp]
 have hHead:D.comp (tensSplit D S₁' (S₁++Γ))
   (D.comp (D.tensMap (D.id (tensList D S₁')) (tensSplit D S₁ Γ))
    (D.comp (D.tensMap (D.id (tensList D S₁')) (D.tensMap (D.id (tensList D S₁)) f))
     (D.comp (D.tensMap (D.id (tensList D S₁')) (D.distL (tensList D S₁) X (parList D Δ₂)))
      (D.distL (tensList D S₁') (D.tens (tensList D S₁) X) (parList D Δ₂))))) =
   castHom D (congrArg (tensList D) (append_assoc S₁' S₁ Γ)) rfl
    (D.comp (tensSplit D (S₁'++S₁) Γ)
     (D.comp (D.tensMap (D.id (tensList D (S₁'++S₁))) f)
      (D.comp (D.distL (tensList D (S₁'++S₁)) X (parList D Δ₂))
       (D.parMap (D.comp (D.tensMap (tensSplit D S₁' S₁) (D.id X)) (D.assocT (tensList D S₁') (tensList D S₁) X))
        (D.id (parList D Δ₂)))))):=by
  have hL:D.comp (tensSplit D S₁' (S₁++Γ))
    (D.comp (D.tensMap (D.id (tensList D S₁')) (tensSplit D S₁ Γ))
     (D.assocTInv (tensList D S₁') (tensList D S₁) (tensList D Γ))) =
    castHom D (congrArg (tensList D) (append_assoc S₁' S₁ Γ)) rfl
     (D.comp (tensSplit D (S₁'++S₁) Γ) (D.tensMap (tensSplit D S₁' S₁) (D.id (tensList D Γ)))):=by
   rw[←y6];exact (m1 D S₁' S₁ Γ).symm
  have h1:D.tensMap (D.id (tensList D S₁')) (D.tensMap (D.id (tensList D S₁)) f) =
    D.comp (D.assocTInv (tensList D S₁') (tensList D S₁) (tensList D Γ))
     (D.comp (D.tensMap (D.id (D.tens (tensList D S₁') (tensList D S₁))) f)
      (D.assocT (tensList D S₁') (tensList D S₁) (parList D (X :: Δ₂)))):=by
   rw[←D.tens_id,D.assocT_nat (D.id (tensList D S₁')) (D.id (tensList D S₁)) f,
    ←D.comp_assoc,D.assocTInv_assocT,D.id_comp]
  rw[h1,
   D.comp_assoc (D.assocTInv (tensList D S₁') (tensList D S₁) (tensList D Γ)),
   ←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (tensSplit D S₁ Γ)),
   ←D.comp_assoc (tensSplit D S₁' (S₁++Γ)),hL,
   y6]
  congr 1
  erw[D.comp_assoc (tensSplit D (S₁'++S₁) Γ),
   D.comp_assoc (D.tensMap (D.id (D.tens (tensList D S₁') (tensList D S₁))) f),
   D.distL_assocT (tensList D S₁') (tensList D S₁) X (parList D Δ₂),
   ←D.comp_assoc (D.tensMap (tensSplit D S₁' S₁) (D.id (tensList D Γ))),
   ←D.tens_comp,D.comp_id,D.id_comp]
  have h2:D.tensMap (tensSplit D S₁' S₁) f =
    D.comp (D.tensMap (D.id (tensList D (S₁'++S₁))) f)
     (D.tensMap (tensSplit D S₁' S₁) (D.id (D.par X (parList D Δ₂)))):=by
   erw[←D.tens_comp,D.id_comp,D.comp_id];rfl
  erw[h2,D.comp_assoc (D.tensMap (D.id (tensList D (S₁'++S₁))) f),
   ←D.comp_assoc (D.tensMap (tensSplit D S₁' S₁) (D.id (D.par X (parList D Δ₂)))),
   ←D.par_id,
   D.distL_nat (tensSplit D S₁' S₁) (D.id X) (D.id (parList D Δ₂)),
   D.comp_assoc (D.distL (tensList D (S₁'++S₁)) X (parList D Δ₂)),
   ←D.par_comp,D.id_comp]
  rfl
 have hMid:D.comp (D.tensMap (tensSplit D S₁' S₁) (D.id X))
   (D.comp (D.assocT (tensList D S₁') (tensList D S₁) X)
    (D.tensMap (D.id (tensList D S₁'))
     (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (tensJoin D S₁ [X])))) =
   D.comp (D.tensMap (D.id (tensList D (S₁'++S₁))) (D.rightUnitTInv X))
    (D.comp (tensJoin D (S₁'++S₁) [X])
     (castHom D (congrArg (tensList D) (append_assoc S₁' S₁ [X]).symm) rfl (tensSplit D S₁' (S₁++[X])))):=by
  have h1:D.tensMap (D.id (tensList D S₁')) (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (tensJoin D S₁ [X])) =
    D.comp (D.tensMap (D.id (tensList D S₁')) (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)))
     (D.tensMap (D.id (tensList D S₁')) (tensJoin D S₁ [X])):=by
   erw[←D.tens_comp,D.id_comp]
  rw[h1,←D.comp_assoc (D.assocT (tensList D S₁') (tensList D S₁) X),
   ←D.assocT_nat (D.id (tensList D S₁')) (D.id (tensList D S₁)) (D.rightUnitTInv X),
   D.tens_id,
   D.comp_assoc (D.tensMap (D.id (D.tens (tensList D S₁') (tensList D S₁))) (D.rightUnitTInv X)),
   ←D.comp_assoc (D.tensMap (tensSplit D S₁' S₁) (D.id X)),
   ←D.tens_comp,D.comp_id,D.id_comp]
  have h2:D.tensMap (tensSplit D S₁' S₁) (D.rightUnitTInv X) =
    D.comp (D.tensMap (D.id (tensList D (S₁'++S₁))) (D.rightUnitTInv X))
     (D.tensMap (tensSplit D S₁' S₁) (D.id (tensList D [X]))):=by
   erw[←D.tens_comp,D.id_comp,D.comp_id];rfl
  erw[h2,D.comp_assoc (D.tensMap (D.id (tensList D (S₁'++S₁))) (D.rightUnitTInv X))]
  congr 1
  have hJ:=j5 D S₁' S₁ [X]
  have hJ2:=congrArg (fun k=>D.comp (D.tensMap (tensSplit D S₁' S₁) (D.id (tensList D [X])))
   (D.comp k (tensSplit D S₁' (S₁++[X])))) hJ
  rw[D.comp_assoc (D.tensMap (tensJoin D S₁' S₁) (D.id (tensList D [X]))),
   ←D.comp_assoc (D.tensMap (tensSplit D S₁' S₁) (D.id (tensList D [X]))) (D.tensMap (tensJoin D S₁' S₁) (D.id (tensList D [X]))),
   ←D.tens_comp,w9,D.id_comp,D.tens_id,D.id_comp,
   D.comp_assoc (D.assocT (tensList D S₁') (tensList D S₁) (tensList D [X])),
   D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (tensJoin D S₁ [X])),
   w6,D.comp_id] at hJ2
  rw[i3] at hJ2
  exact hJ2
 have hPush:D.tensMap (D.id (tensList D S₁'))
   (D.comp (tensSplit D S₁ Γ)
    (D.comp (D.tensMap (D.id (tensList D S₁)) f)
     (D.comp (D.distL (tensList D S₁) X (parList D Δ₂))
      (D.comp (D.parMap g' (D.id (parList D Δ₂))) (parJoin D (Y :: Δ₂') Δ₂))))) =
   D.comp (D.tensMap (D.id (tensList D S₁')) (tensSplit D S₁ Γ))
    (D.comp (D.tensMap (D.id (tensList D S₁')) (D.tensMap (D.id (tensList D S₁)) f))
     (D.comp (D.tensMap (D.id (tensList D S₁')) (D.distL (tensList D S₁) X (parList D Δ₂)))
      (D.comp (D.tensMap (D.id (tensList D S₁')) (D.parMap g' (D.id (parList D Δ₂))))
       (D.tensMap (D.id (tensList D S₁')) (parJoin D (Y :: Δ₂') Δ₂))))):=by
  erw[←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp]
 erw[hPush,
  D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (tensSplit D S₁ Γ)),
  D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.tensMap (D.id (tensList D S₁)) f)),
  D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.distL (tensList D S₁) X (parList D Δ₂))),
  D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.parMap g' (D.id (parList D Δ₂)))),
  hTail,z6,z6,z6,z6,z6]
 rw[←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.parMap g' (D.id (parList D Δ₂)))),
  D.distL_nat (D.id (tensList D S₁')) g' (D.id (parList D Δ₂)),
  D.comp_assoc (D.distL (tensList D S₁') (D.tens (tensList D S₁) X) (parList D Δ₂))]
 erw[←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.distL (tensList D S₁) X (parList D Δ₂))),
  ←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (D.tensMap (D.id (tensList D S₁)) f)),
  ←D.comp_assoc (D.tensMap (D.id (tensList D S₁')) (tensSplit D S₁ Γ)),
  ←D.comp_assoc (tensSplit D S₁' (S₁++Γ)),
  hHead,y6,y2]
 congr 1
 erw[D.comp_assoc (tensSplit D (S₁'++S₁) Γ),
  D.comp_assoc (D.tensMap (D.id (tensList D (S₁'++S₁))) f),
  D.comp_assoc (D.distL (tensList D (S₁'++S₁)) X (parList D Δ₂))]
 congr 1;congr 1;congr 1
 rw[←D.comp_assoc (D.parMap (D.comp (D.tensMap (tensSplit D S₁' S₁) (D.id X)) (D.assocT (tensList D S₁') (tensList D S₁) X)) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap _ (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp]
 congr 1;congr 1
 have hg':D.tensMap (D.id (tensList D S₁')) g' =
   D.comp (D.tensMap (D.id (tensList D S₁')) (D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (tensJoin D S₁ [X])))
    (D.tensMap (D.id (tensList D S₁')) g):=by
  dsimp only[g'];erw[←D.tens_comp,D.id_comp,←D.comp_assoc];rfl
 erw[hg',
  ←D.comp_assoc (D.comp (D.tensMap (tensSplit D S₁' S₁) (D.id X)) (D.assocT (tensList D S₁') (tensList D S₁) X)),
  D.comp_assoc (D.tensMap (tensSplit D S₁' S₁) (D.id X)),
  hMid,
  D.comp_assoc (D.tensMap (D.id (tensList D (S₁'++S₁))) (D.rightUnitTInv X)),
  D.comp_assoc (tensJoin D (S₁'++S₁) [X]),
  D.comp_assoc (D.tensMap (D.id (tensList D (S₁'++S₁))) (D.rightUnitTInv X)),
  D.comp_assoc (tensJoin D (S₁'++S₁) [X]),
  D.comp_assoc (castHom D _ _ (tensSplit D S₁' (S₁++[X]))),
  y6]
 rfl
lemma uw (D:LDC)
  {Γ Δ₁:List D.Ob} {X:D.Ob} {S₂ Δ₁':List D.Ob} {Y:D.Ob} {S₂' Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (Δ₁++[X])))
  (g:D.Hom (tensList D (X :: S₂)) (parList D (Δ₁'++[Y])))
  (h:D.Hom (tensList D (Y :: S₂')) (parList D Psi)) :
  s3 D (Δ₁:=Δ₁++Δ₁') (append_assoc Δ₁ Δ₁' [Y]▸s3 D f g) h =
   (by
    have _t:=s3 D f (s3 D g h)
    simp only[append_assoc];exact _t):=by
 dsimp only
 rw[n4 D (congrArg (tensList D) (append_assoc Γ S₂ S₂'))
  (congrArg (parList D) (append_assoc Δ₁ Δ₁' Psi))]
 rw[e0 D (append_assoc Δ₁ Δ₁' [Y])]
 dsimp only[s3]
 let f':D.Hom (tensList D Γ) (D.par (parList D Δ₁) X) :=
  D.comp (D.comp f (parSplit D Δ₁ [X])) (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X))
 let g':D.Hom (tensList D (X :: S₂)) (D.par (parList D Δ₁') Y) :=
  D.comp (D.comp g (parSplit D Δ₁' [Y])) (D.parMap (D.id (parList D Δ₁')) (D.rightUnitP Y))
 have hMid:D.comp (parJoin D Δ₁ (Δ₁'++[Y]))
   (D.comp (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₁' [Y])) rfl (parSplit D (Δ₁++Δ₁') [Y]))
    (D.parMap (D.id (parList D (Δ₁++Δ₁'))) (D.rightUnitP Y))) =
   D.comp (D.parMap (D.id (parList D Δ₁)) (D.comp (parSplit D Δ₁' [Y]) (D.parMap (D.id (parList D Δ₁')) (D.rightUnitP Y))))
    (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y)
     (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y))):=by
  have hS:=f8 D Δ₁ Δ₁' [Y]
  have hS2:=congrArg (fun k=>D.comp (parJoin D Δ₁ (Δ₁'++[Y]))
   (D.comp k (D.parMap (parJoin D Δ₁ Δ₁') (D.id (parList D [Y]))))) hS
  rw[D.comp_assoc (parSplit D Δ₁ (Δ₁'++[Y])),
   ←D.comp_assoc (parJoin D Δ₁ (Δ₁'++[Y])) (parSplit D Δ₁ (Δ₁'++[Y])),
   v6,D.id_comp,
   D.comp_assoc (castHom D _ _ _),
   ←D.par_comp,v8,D.id_comp,D.par_id,D.comp_id,
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₁' [Y]))] at hS2
  have hS3:D.comp (parJoin D Δ₁ (Δ₁'++[Y]))
    (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₁' [Y])) rfl (parSplit D (Δ₁++Δ₁') [Y])) =
    D.comp (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₁' [Y]))
     (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') (parList D [Y]))
      (D.parMap (parJoin D Δ₁ Δ₁') (D.id (parList D [Y])))):=hS2
  erw[←D.comp_assoc (parJoin D Δ₁ (Δ₁'++[Y])),hS3,
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₁' [Y])),
   D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Δ₁') (parList D [Y])),
   ←D.par_comp,D.comp_id,D.id_comp]
  have h2:D.parMap (parJoin D Δ₁ Δ₁') (D.rightUnitP Y) =
    D.comp (D.parMap (D.id (D.par (parList D Δ₁) (parList D Δ₁'))) (D.rightUnitP Y))
     (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y)):=by
   rw[←D.par_comp,D.id_comp,D.comp_id]
  erw[h2,←D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Δ₁') (parList D [Y])),
   ←D.par_id,
   ←o1 D (D.id (parList D Δ₁)) (D.id (parList D Δ₁')) (D.rightUnitP Y),
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.parMap (D.id (parList D Δ₁')) (D.rightUnitP Y))),
   ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (parSplit D Δ₁' [Y])),
   ←D.par_comp,D.id_comp]
  rfl
 have hTail:D.comp (D.tensMap (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y)
     (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y))) (D.id (tensList D S₂')))
   (D.comp (D.distR (parList D (Δ₁++Δ₁')) Y (tensList D S₂'))
    (D.comp (D.parMap (D.id (parList D (Δ₁++Δ₁'))) h) (parJoin D (Δ₁++Δ₁') Psi))) =
   castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₁' Psi).symm)
    (D.comp (D.distR (parList D Δ₁) (D.par (parList D Δ₁') Y) (tensList D S₂'))
     (D.comp (D.parMap (D.id (parList D Δ₁)) (D.comp (D.distR (parList D Δ₁') Y (tensList D S₂'))
      (D.comp (D.parMap (D.id (parList D Δ₁')) h) (parJoin D Δ₁' Psi))))
      (parJoin D Δ₁ (Δ₁'++Psi)))):=by
  have h1:D.tensMap (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y)
    (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y))) (D.id (tensList D S₂')) =
    D.comp (D.tensMap (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.id (tensList D S₂')))
     (D.tensMap (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y)) (D.id (tensList D S₂'))):=by
   rw[←D.tens_comp,D.id_comp]
  rw[h1,D.comp_assoc (D.tensMap (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.id (tensList D S₂'))),
   ←D.comp_assoc (D.tensMap (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y)) (D.id (tensList D S₂'))),
   D.distR_nat (parJoin D Δ₁ Δ₁') (D.id Y) (D.id (tensList D S₂')),
   D.tens_id]
  have hdp:D.comp (D.tensMap (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.id (tensList D S₂')))
    (D.distR (D.par (parList D Δ₁) (parList D Δ₁')) Y (tensList D S₂')) =
    D.comp (D.distR (parList D Δ₁) (D.par (parList D Δ₁') Y) (tensList D S₂'))
     (D.comp (D.parMap (D.id (parList D Δ₁)) (D.distR (parList D Δ₁') Y (tensList D S₂')))
      (D.assocPInv (parList D Δ₁) (parList D Δ₁') (D.tens Y (tensList D S₂')))):=by
   have h0:=D.distR_assocP (parList D Δ₁) (parList D Δ₁') Y (tensList D S₂')
   have h0':=congrArg (fun k=>D.comp (D.tensMap (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.id (tensList D S₂')))
    (D.comp k (D.assocPInv (parList D Δ₁) (parList D Δ₁') (D.tens Y (tensList D S₂'))))) h0
   rw[←D.comp_assoc (D.tensMap _ _),←D.comp_assoc (D.tensMap _ _),
    ←D.tens_comp,D.assocPInv_assocP,D.id_comp,D.tens_id,D.id_comp,
    D.comp_assoc (D.distR (D.par (parList D Δ₁) (parList D Δ₁')) Y (tensList D S₂')),
    D.assocP_inv,D.comp_id] at h0'
   rw[D.comp_assoc (D.distR (parList D Δ₁) (D.par (parList D Δ₁') Y) (tensList D S₂'))] at h0'
   exact h0'.symm
  erw[D.comp_assoc (D.distR (D.par (parList D Δ₁) (parList D Δ₁')) Y (tensList D S₂')),
   ←D.comp_assoc (D.tensMap (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.id (tensList D S₂'))),
   hdp,
   D.comp_assoc (D.distR (parList D Δ₁) (D.par (parList D Δ₁') Y) (tensList D S₂')),
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.distR (parList D Δ₁') Y (tensList D S₂'))),
   ←D.comp_assoc (D.parMap (parJoin D Δ₁ Δ₁') (D.id (D.tens Y (tensList D S₂')))),
   ←D.par_comp,D.comp_id,D.id_comp]
  have h2:D.parMap (parJoin D Δ₁ Δ₁') h =
    D.comp (D.parMap (D.id (D.par (parList D Δ₁) (parList D Δ₁'))) h)
     (D.parMap (parJoin D Δ₁ Δ₁') (D.id (parList D Psi))):=by
   erw[←D.par_comp,D.id_comp,D.comp_id]
  erw[h2,←D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Δ₁') (D.tens Y (tensList D S₂'))),
   ←D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Δ₁') (D.tens Y (tensList D S₂'))),
   ←D.par_id,
   ←o1 D (D.id (parList D Δ₁)) (D.id (parList D Δ₁')) h,
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.parMap (D.id (parList D Δ₁')) h)),
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.parMap (D.id (parList D Δ₁')) h)),
   D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Δ₁') (parList D Psi))]
  have hPJ:D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') (parList D Psi))
    (D.comp (D.parMap (parJoin D Δ₁ Δ₁') (D.id (parList D Psi))) (parJoin D (Δ₁++Δ₁') Psi)) =
    castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₁' Psi).symm)
     (D.comp (D.parMap (D.id (parList D Δ₁)) (parJoin D Δ₁' Psi)) (parJoin D Δ₁ (Δ₁'++Psi))):=by
   have hp:=l3 D Δ₁ Δ₁' Psi
   have hp2:=congrArg (fun k=>D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') (parList D Psi)) k) hp
   rw[←D.comp_assoc,D.assocPInv_assocP,D.id_comp,z6,z6] at hp2
   exact (u6 D rfl (congrArg (parList D) (append_assoc Δ₁ Δ₁' Psi)) _ _).mp hp2
  erw[hPJ,z6,z6,z6]
  congr 1;congr 1
  erw[←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.parMap (D.id (parList D Δ₁')) h)),
   ←D.par_comp,D.id_comp,
   ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.distR (parList D Δ₁') Y (tensList D S₂'))),
   ←D.par_comp,D.id_comp]
  rfl
 have hHead:D.comp (tensSplit D (Γ++S₂) S₂')
   (D.comp (D.tensMap (tensSplit D Γ S₂) (D.id (tensList D S₂')))
    (D.comp (D.tensMap (D.tensMap f' (D.id (tensList D S₂))) (D.id (tensList D S₂')))
     (D.comp (D.tensMap (D.distR (parList D Δ₁) X (tensList D S₂)) (D.id (tensList D S₂')))
      (D.distR (parList D Δ₁) (D.tens X (tensList D S₂)) (tensList D S₂'))))) =
   castHom D (congrArg (tensList D) (append_assoc Γ S₂ S₂').symm) rfl
    (D.comp (tensSplit D Γ (S₂++S₂'))
     (D.comp (D.tensMap f' (D.id (tensList D (S₂++S₂'))))
      (D.comp (D.distR (parList D Δ₁) X (tensList D (S₂++S₂')))
       (D.parMap (D.id (parList D Δ₁))
        (D.comp (D.tensMap (D.id X) (tensSplit D S₂ S₂'))
         (D.assocTInv X (tensList D S₂) (tensList D S₂'))))))):=by
  have hS:D.comp (tensSplit D (Γ++S₂) S₂') (D.tensMap (tensSplit D Γ S₂) (D.id (tensList D S₂'))) =
    castHom D (congrArg (tensList D) (append_assoc Γ S₂ S₂').symm) rfl
     (D.comp (tensSplit D Γ (S₂++S₂'))
      (D.comp (D.tensMap (D.id (tensList D Γ)) (tensSplit D S₂ S₂'))
       (D.assocTInv (tensList D Γ) (tensList D S₂) (tensList D S₂')))):=by
   have h0:=m1 D Γ S₂ S₂'
   rw[y6] at h0
   exact (u6 D (congrArg (tensList D) (append_assoc Γ S₂ S₂')) rfl _ _).mp h0.symm
  rw[←D.comp_assoc (tensSplit D (Γ++S₂) S₂'),hS,y6]
  congr 1
  rw[D.comp_assoc (tensSplit D Γ (S₂++S₂')),
   D.comp_assoc (D.tensMap (D.id (tensList D Γ)) (tensSplit D S₂ S₂')),
   ←D.comp_assoc (D.assocTInv (tensList D Γ) (tensList D S₂) (tensList D S₂')),
   ←p8 D f' (D.id (tensList D S₂)) (D.id (tensList D S₂')),
   D.comp_assoc (D.tensMap f' (D.tensMap (D.id (tensList D S₂)) (D.id (tensList D S₂')))),
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ)) (tensSplit D S₂ S₂')),
   ←D.tens_comp,D.id_comp,D.tens_id,D.comp_id]
  have h2:D.tensMap f' (tensSplit D S₂ S₂') =
    D.comp (D.tensMap f' (D.id (tensList D (S₂++S₂'))))
     (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S₂ S₂')):=by
   rw[←D.tens_comp,D.comp_id,D.id_comp]
  rw[h2,D.comp_assoc (D.tensMap f' (D.id (tensList D (S₂++S₂'))))]
  congr 1;congr 1
  have hdt:D.comp (D.assocTInv (D.par (parList D Δ₁) X) (tensList D S₂) (tensList D S₂'))
    (D.comp (D.tensMap (D.distR (parList D Δ₁) X (tensList D S₂)) (D.id (tensList D S₂')))
     (D.distR (parList D Δ₁) (D.tens X (tensList D S₂)) (tensList D S₂'))) =
    D.comp (D.distR (parList D Δ₁) X (D.tens (tensList D S₂) (tensList D S₂')))
     (D.parMap (D.id (parList D Δ₁)) (D.assocTInv X (tensList D S₂) (tensList D S₂'))):=by
   have h0:=D.distR_assocT (parList D Δ₁) X (tensList D S₂) (tensList D S₂')
   have h0':=congrArg (fun k=>D.comp k (D.parMap (D.id (parList D Δ₁)) (D.assocTInv X (tensList D S₂) (tensList D S₂')))) h0
   rw[D.comp_assoc,D.comp_assoc,D.comp_assoc,←D.par_comp,D.id_comp,D.assocT_inv,D.par_id,D.comp_id] at h0'
   exact h0'
  rw[hdt,←D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S₂ S₂')),
   ←D.par_id,
   D.distR_nat (D.id (parList D Δ₁)) (D.id X) (tensSplit D S₂ S₂'),
   D.comp_assoc (D.distR (parList D Δ₁) X (tensList D (S₂++S₂'))),
   ←D.par_comp,D.id_comp]
 have hPush:D.tensMap (D.comp (D.comp (tensSplit D Γ S₂)
   (D.comp (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D S₂)))
    (D.comp (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D S₂)))
     (D.comp (D.distR (parList D Δ₁) X (tensList D S₂))
      (D.comp (D.parMap (D.id (parList D Δ₁)) g) (parJoin D Δ₁ (Δ₁'++[Y])))))))
   (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₁' [Y])) rfl (parSplit D (Δ₁++Δ₁') [Y])))
   (D.id (tensList D S₂')) =
   D.comp (D.tensMap (tensSplit D Γ S₂) (D.id (tensList D S₂')))
    (D.comp (D.tensMap (D.tensMap f' (D.id (tensList D S₂))) (D.id (tensList D S₂')))
     (D.comp (D.tensMap (D.distR (parList D Δ₁) X (tensList D S₂)) (D.id (tensList D S₂')))
      (D.comp (D.tensMap (D.parMap (D.id (parList D Δ₁)) g) (D.id (tensList D S₂')))
       (D.tensMap (D.comp (parJoin D Δ₁ (Δ₁'++[Y]))
        (castHom D (congrArg (parList D) (append_assoc Δ₁ Δ₁' [Y])) rfl (parSplit D (Δ₁++Δ₁') [Y])))
        (D.id (tensList D S₂')))))):=by
  have hf':D.comp (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D S₂)))
    (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D S₂))) =
    D.tensMap f' (D.id (tensList D S₂)):=by
   dsimp only[f'];rw[←D.tens_comp,D.id_comp]
  erw[D.comp_assoc (tensSplit D Γ S₂),
   D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D S₂))),
   D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D S₂))),
   ←D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D S₂)))
    (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D S₂))),
   hf',
   D.comp_assoc (D.distR (parList D Δ₁) X (tensList D S₂)),
   D.comp_assoc (D.parMap (D.id (parList D Δ₁)) g),
   ←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp]
  rfl
 erw[i3]
 erw[hPush,
  D.comp_assoc (D.tensMap (tensSplit D Γ S₂) (D.id (tensList D S₂'))),
  D.comp_assoc (D.tensMap (D.tensMap f' (D.id (tensList D S₂))) (D.id (tensList D S₂'))),
  D.comp_assoc (D.tensMap (D.distR (parList D Δ₁) X (tensList D S₂)) (D.id (tensList D S₂'))),
  D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) g) (D.id (tensList D S₂'))),
  ←D.comp_assoc (D.tensMap (D.comp (parJoin D Δ₁ (Δ₁'++[Y])) _) (D.id (tensList D S₂'))),
  ←D.tens_comp,D.id_comp,D.comp_assoc (parJoin D Δ₁ (Δ₁'++[Y])),
  hMid]
 have hSplitT:D.tensMap (D.comp (D.parMap (D.id (parList D Δ₁))
   (D.comp (parSplit D Δ₁' [Y]) (D.parMap (D.id (parList D Δ₁')) (D.rightUnitP Y))))
   (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y))))
   (D.id (tensList D S₂')) =
   D.comp (D.tensMap (D.parMap (D.id (parList D Δ₁))
    (D.comp (parSplit D Δ₁' [Y]) (D.parMap (D.id (parList D Δ₁')) (D.rightUnitP Y)))) (D.id (tensList D S₂')))
    (D.tensMap (D.comp (D.assocPInv (parList D Δ₁) (parList D Δ₁') Y) (D.parMap (parJoin D Δ₁ Δ₁') (D.id Y))) (D.id (tensList D S₂'))):=by
  erw[←D.tens_comp,D.id_comp]
 erw[hSplitT,
  D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) _) (D.id (tensList D S₂'))),
  hTail,z6,z6,z6,z6,z6,z6]
 erw[←D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) g) (D.id (tensList D S₂'))),
  ←D.tens_comp,D.id_comp,←D.par_comp,D.id_comp]
 have hg'eq:D.comp g (D.comp (parSplit D Δ₁' [Y]) (D.parMap (D.id (parList D Δ₁')) (D.rightUnitP Y)))=g':=by
  dsimp only[g'];rw[D.comp_assoc]
 erw[hg'eq,
  ←D.comp_assoc (D.tensMap (D.parMap (D.id (parList D Δ₁)) g') (D.id (tensList D S₂'))),
  D.distR_nat (D.id (parList D Δ₁)) g' (D.id (tensList D S₂')),
  D.comp_assoc (D.distR (parList D Δ₁) (D.tens X (tensList D S₂)) (tensList D S₂')),
  ←D.comp_assoc (D.tensMap (D.distR (parList D Δ₁) X (tensList D S₂)) (D.id (tensList D S₂'))),
  ←D.comp_assoc (D.tensMap (D.tensMap f' (D.id (tensList D S₂))) (D.id (tensList D S₂'))),
  ←D.comp_assoc (D.tensMap (tensSplit D Γ S₂) (D.id (tensList D S₂'))),
  ←D.comp_assoc (tensSplit D (Γ++S₂) S₂'),
  hHead,y6,y2]
 congr 1
 rw[D.comp_assoc (tensSplit D Γ (S₂++S₂')),
  D.comp_assoc (D.tensMap f' (D.id (tensList D (S₂++S₂')))),
  D.comp_assoc (D.distR (parList D Δ₁) X (tensList D (S₂++S₂')))]
 have hf'R:D.comp (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D (S₂++S₂'))))
   (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D (S₂++S₂')))) =
   D.tensMap f' (D.id (tensList D (S₂++S₂'))):=by
  dsimp only[f'];rw[←D.tens_comp,D.id_comp]
 erw[←D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D (S₂++S₂'))))
   (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D (S₂++S₂')))),
  hf'R]
 congr 1;congr 1;congr 1
 erw[←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) _),←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) _),←D.par_comp,D.id_comp]
 congr 1;congr 1
 dsimp only[tensSplit]
 erw[D.comp_assoc (D.comp (D.tensMap (D.id X) (tensSplit D S₂ S₂')) (D.assocTInv X (tensList D S₂) (tensList D S₂')))]
 congr 1
 dsimp only[g']
 erw[←D.comp_assoc (D.tensMap (D.comp g (parSplit D Δ₁' [Y])) (D.id (tensList D S₂'))),
  ←D.tens_comp,D.id_comp]
 rfl
lemma wu (D:LDC) (A B C E F:D.Ob) :
  D.comp (D.distR A B (D.tens C (D.par E F)))
   (D.comp (D.parMap (D.id A) (D.comp (D.assocTInv B C (D.par E F)) (D.distL (D.tens B C) E F)))
    (D.assocPInv A (D.tens (D.tens B C) E) F)) =
   D.comp (D.assocTInv (D.par A B) C (D.par E F))
    (D.comp (D.distL (D.tens (D.par A B) C) E F)
     (D.parMap (D.comp (D.assocT (D.par A B) C E)
      (D.comp (D.distR A B (D.tens C E))
       (D.parMap (D.id A) (D.assocTInv B C E)))) (D.id F))):=by
 have h1:=D.distR_assocT A B C (D.par E F)
 have h2:=D.distR_assocT A B C E
 have h2':D.comp (D.tensMap (D.distR A B C) (D.id E)) (D.distR A (D.tens B C) E) =
   D.comp (D.assocT (D.par A B) C E)
    (D.comp (D.distR A B (D.tens C E)) (D.parMap (D.id A) (D.assocTInv B C E))):=by
  have ha:=congrArg (fun k=>D.comp (D.assocT (D.par A B) C E)
   (D.comp k (D.parMap (D.id A) (D.assocTInv B C E)))) h2
  rw[←D.comp_assoc (D.assocT _ _ _),←D.comp_assoc (D.assocT _ _ _),
   D.assocT_inv,D.id_comp,D.comp_assoc (D.tensMap _ _),D.comp_assoc (D.distR _ _ _),
   ←D.par_comp,D.id_comp,D.assocT_inv,D.par_id,D.comp_id] at ha
  exact ha
 rw[←h2',←h1]
 rw[D.comp_assoc (D.assocTInv (D.par A B) C (D.par E F)),
  D.comp_assoc (D.tensMap (D.distR A B C) (D.id (D.par E F))),
  D.comp_assoc (D.distR A (D.tens B C) (D.par E F)),
  ←D.comp_assoc (D.parMap (D.id A) (D.assocT B C (D.par E F))),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.assocT B C (D.par E F)),D.assocT_inv,D.id_comp,
  D.dist_pentagon A (D.tens B C) E F,
  ←D.comp_assoc (D.tensMap (D.distR A B C) (D.id (D.par E F))),
  ←D.par_id,D.distL_nat (D.distR A B C) (D.id E) (D.id F),
  D.comp_assoc (D.distL (D.tens (D.par A B) C) E F),
  ←D.par_comp,D.id_comp]
lemma uv (D:LDC) (A B C E F:D.Ob) :
  D.comp (D.assocTInv A (D.par B (D.par C E)) F)
   (D.comp (D.tensMap (D.comp (D.distL A B (D.par C E)) (D.assocPInv (D.tens A B) C E)) (D.id F))
    (D.comp (D.distR (D.par (D.tens A B) C) E F)
     (D.assocP (D.tens A B) C (D.tens E F)))) =
   D.comp (D.tensMap (D.id A) (D.comp (D.tensMap (D.assocPInv B C E) (D.id F))
    (D.comp (D.distR (D.par B C) E F) (D.assocP B C (D.tens E F)))))
    (D.distL A B (D.par C (D.tens E F))):=by
 have hR1:D.comp (D.tensMap (D.assocPInv B C E) (D.id F))
   (D.comp (D.distR (D.par B C) E F) (D.assocP B C (D.tens E F))) =
   D.comp (D.distR B (D.par C E) F) (D.parMap (D.id B) (D.distR C E F)):=by
  have h0:=D.distR_assocP B C E F
  have h0':=congrArg (fun k=>D.comp (D.tensMap (D.assocPInv B C E) (D.id F)) k) h0
  rw[←D.comp_assoc (D.tensMap _ _),←D.tens_comp,D.assocPInv_assocP,D.id_comp,D.tens_id,D.id_comp] at h0'
  exact h0'.symm
 have hR2:D.comp (D.tensMap (D.assocPInv (D.tens A B) C E) (D.id F))
   (D.comp (D.distR (D.par (D.tens A B) C) E F) (D.assocP (D.tens A B) C (D.tens E F))) =
   D.comp (D.distR (D.tens A B) (D.par C E) F) (D.parMap (D.id (D.tens A B)) (D.distR C E F)):=by
  have h0:=D.distR_assocP (D.tens A B) C E F
  have h0':=congrArg (fun k=>D.comp (D.tensMap (D.assocPInv (D.tens A B) C E) (D.id F)) k) h0
  rw[←D.comp_assoc (D.tensMap _ _),←D.tens_comp,D.assocPInv_assocP,D.id_comp,D.tens_id,D.id_comp] at h0'
  exact h0'.symm
 rw[hR1]
 have hT1:D.tensMap (D.id A) (D.comp (D.distR B (D.par C E) F) (D.parMap (D.id B) (D.distR C E F))) =
   D.comp (D.tensMap (D.id A) (D.distR B (D.par C E) F))
    (D.tensMap (D.id A) (D.parMap (D.id B) (D.distR C E F))):=by
  rw[←D.tens_comp,D.id_comp]
 have hT2:D.tensMap (D.comp (D.distL A B (D.par C E)) (D.assocPInv (D.tens A B) C E)) (D.id F) =
   D.comp (D.tensMap (D.distL A B (D.par C E)) (D.id F))
    (D.tensMap (D.assocPInv (D.tens A B) C E) (D.id F)):=by
  rw[←D.tens_comp,D.id_comp]
 rw[hT1,hT2,D.comp_assoc (D.tensMap (D.id A) (D.distR B (D.par C E) F)),
  D.distL_nat (D.id A) (D.id B) (D.distR C E F),D.tens_id,
  ←D.comp_assoc (D.tensMap (D.id A) (D.distR B (D.par C E) F)),
  ←D.dist_mixed A B (D.par C E) F,
  D.comp_assoc (D.tensMap (D.distL A B (D.par C E)) (D.id F)),
  hR2,
  D.comp_assoc (D.assocTInv A (D.par B (D.par C E)) F),
  D.comp_assoc (D.tensMap (D.distL A B (D.par C E)) (D.id F))]
lemma wt (D:LDC)
  {Γ₁ Δ₁:List D.Ob} {X:D.Ob} {Γ₂:List D.Ob} {Y:D.Ob} {Δ₂ S Psi:List D.Ob}
  (f:D.Hom (tensList D Γ₁) (parList D (Δ₁++[X])))
  (g:D.Hom (tensList D Γ₂) (parList D (Y :: Δ₂)))
  (h:D.Hom (tensList D (X :: S++[Y])) (parList D Psi)) :
  s2 D g ((append_assoc Γ₁ S [Y]).symm▸s3 D f h) =
   (by
    have _t:=s3 D f (s2 D g h)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 dsimp only
 rw[n4 D (congrArg (tensList D) (append_assoc Γ₁ S Γ₂))
  (congrArg (parList D) (append_assoc Δ₁ Psi Δ₂))]
 rw[f3 D (append_assoc Γ₁ S [Y])]
 dsimp only[s2,s3]
 let f':D.Hom (tensList D Γ₁) (D.par (parList D Δ₁) X) :=
  D.comp (D.comp f (parSplit D Δ₁ [X])) (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X))
 have hTJ:D.comp (D.tensMap (D.id (tensList D (Γ₁++S))) (D.rightUnitTInv Y))
   (D.comp (tensJoin D (Γ₁++S) [Y])
    (castHom D (congrArg (tensList D) (append_assoc Γ₁ S [Y]).symm) rfl (tensSplit D Γ₁ (S++[Y])))) =
   D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id Y))
    (D.comp (D.assocT (tensList D Γ₁) (tensList D S) Y)
     (D.tensMap (D.id (tensList D Γ₁))
      (D.comp (D.tensMap (D.id (tensList D S)) (D.rightUnitTInv Y)) (tensJoin D S [Y])))):=by
  have h0:=j5 D Γ₁ S [Y]
  have h0':=congrArg (fun k=>D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id (tensList D [Y])))
   (D.comp k (tensSplit D Γ₁ (S++[Y])))) h0
  rw[D.comp_assoc (D.assocT _ _ _),D.comp_assoc (D.tensMap (D.id _) (tensJoin D S [Y])),
   w6,D.comp_id,
   D.comp_assoc (D.tensMap (tensJoin D Γ₁ S) _),
   ←D.comp_assoc (D.tensMap (tensSplit D Γ₁ S) _) (D.tensMap (tensJoin D Γ₁ S) _),
   ←D.tens_comp,w9,D.id_comp,D.tens_id,D.id_comp,
   i3] at h0'
  have h1:D.comp (tensJoin D (Γ₁++S) [Y])
    (castHom D (congrArg (tensList D) (append_assoc Γ₁ S [Y]).symm) rfl (tensSplit D Γ₁ (S++[Y]))) =
    D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id (tensList D [Y])))
     (D.comp (D.assocT (tensList D Γ₁) (tensList D S) (tensList D [Y]))
      (D.tensMap (D.id (tensList D Γ₁)) (tensJoin D S [Y]))):=h0'.symm
  erw[h1,←D.comp_assoc (D.tensMap (D.id _) (D.rightUnitTInv Y)),
   ←D.tens_comp,D.id_comp,D.comp_id]
  have h2:D.tensMap (tensSplit D Γ₁ S) (D.rightUnitTInv Y) =
    D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id Y))
     (D.tensMap (D.id (D.tens (tensList D Γ₁) (tensList D S))) (D.rightUnitTInv Y)):=by
   rw[←D.tens_comp,D.comp_id,D.id_comp]
  erw[h2,D.comp_assoc (D.tensMap (tensSplit D Γ₁ S) (D.id Y)),
   ←D.comp_assoc (D.tensMap (D.id _) (D.rightUnitTInv Y)),
   ←D.tens_id,D.assocT_nat (D.id (tensList D Γ₁)) (D.id (tensList D S)) (D.rightUnitTInv Y),
   D.comp_assoc (D.assocT (tensList D Γ₁) (tensList D S) Y),
   ←D.tens_comp,D.id_comp]
 have hInner:D.comp (D.tensMap (D.id (tensList D (Γ₁++S))) (D.rightUnitTInv Y))
   (D.comp (tensJoin D (Γ₁++S) [Y])
    (castHom D (congrArg (tensList D) (append_assoc Γ₁ S [Y]).symm) rfl
     (D.comp (tensSplit D Γ₁ (S++[Y]))
      (D.comp (D.tensMap f' (D.id (tensList D (S++[Y]))))
       (D.comp (D.distR (parList D Δ₁) X (tensList D (S++[Y])))
        (D.comp (D.parMap (D.id (parList D Δ₁)) h) (parJoin D Δ₁ Psi))))))) =
   D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id Y))
    (D.comp (D.tensMap (D.tensMap f' (D.id (tensList D S))) (D.id Y))
     (D.comp (D.assocT (D.par (parList D Δ₁) X) (tensList D S) Y)
      (D.comp (D.distR (parList D Δ₁) X (D.tens (tensList D S) Y))
       (D.comp (D.parMap (D.id (parList D Δ₁))
        (D.comp (D.assocTInv X (tensList D S) Y)
         (D.comp (D.tensMap (D.id (D.tens X (tensList D S))) (D.rightUnitTInv Y))
          (D.comp (tensJoin D (X :: S) [Y]) h))))
        (parJoin D Δ₁ Psi))))):=by
  erw[←y6,←D.comp_assoc (tensJoin D (Γ₁++S) [Y]),
   ←D.comp_assoc (D.tensMap (D.id (tensList D (Γ₁++S))) (D.rightUnitTInv Y)),
   hTJ]
  let jS:D.Hom (D.tens (tensList D S) Y) (tensList D (S++[Y])) :=
   D.comp (D.tensMap (D.id (tensList D S)) (D.rightUnitTInv Y)) (tensJoin D S [Y])
  have hjS:D.comp (D.tensMap (D.id (tensList D Γ₁)) jS) (D.tensMap f' (D.id (tensList D (S++[Y])))) =
    D.comp (D.tensMap f' (D.id (D.tens (tensList D S) Y)))
     (D.tensMap (D.id (D.par (parList D Δ₁) X)) jS):=by
   rw[←D.tens_comp,←D.tens_comp,D.id_comp,D.comp_id,D.comp_id,D.id_comp]
  rw[D.comp_assoc (D.tensMap (tensSplit D Γ₁ S) (D.id Y)),
   D.comp_assoc (D.assocT (tensList D Γ₁) (tensList D S) Y),
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) jS),
   hjS,
   D.comp_assoc (D.tensMap f' (D.id (D.tens (tensList D S) Y))),
   ←D.comp_assoc (D.assocT (tensList D Γ₁) (tensList D S) Y),
   ←D.tens_id,←D.assocT_nat f' (D.id (tensList D S)) (D.id Y),
   D.comp_assoc (D.tensMap (D.tensMap f' (D.id (tensList D S))) (D.id Y)),
   ←D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) jS),
   ←D.par_id,D.distR_nat (D.id (parList D Δ₁)) (D.id X) jS,
   D.comp_assoc (D.distR (parList D Δ₁) X (D.tens (tensList D S) Y)),
   ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.tensMap (D.id X) jS))]
  erw[←D.par_comp,D.id_comp]
  congr 1;congr 1;congr 1;congr 1;congr 1;congr 1
  have hX:D.tensMap (D.id X) jS =
    D.comp (D.assocTInv X (tensList D S) Y)
     (D.comp (D.tensMap (D.id (D.tens X (tensList D S))) (D.rightUnitTInv Y))
      (tensJoin D (X :: S) [Y])):=by
   dsimp only[jS,tensJoin]
   erw[←D.comp_assoc (D.tensMap (D.id (D.tens X (tensList D S))) (D.rightUnitTInv Y)),
    ←D.tens_id,D.assocT_nat (D.id X) (D.id (tensList D S)) (D.rightUnitTInv Y),
    D.comp_assoc (D.assocT X (tensList D S) Y),
    ←D.comp_assoc (D.assocTInv X (tensList D S) Y),D.assocTInv_assocT,D.id_comp,
    ←D.tens_comp,D.id_comp]
  erw[hX,D.comp_assoc,D.comp_assoc];rfl
 have hf':D.comp (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D (S++[Y]))))
   (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D (S++[Y])))) =
   D.tensMap f' (D.id (tensList D (S++[Y]))):=by
  dsimp only[f'];rw[←D.tens_comp,D.id_comp]
 erw[←D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D (S++[Y])))),hf',hInner]
 have hPar1:∀{A B C:D.Ob} (u:D.Hom A B) (v:D.Hom B C),
   D.parMap (D.comp u v) (D.id (parList D Δ₂)) =
    D.comp (D.parMap u (D.id (parList D Δ₂))) (D.parMap v (D.id (parList D Δ₂))):=by
  intro A B C u v;rw[←D.par_comp,D.id_comp]
 rw[hPar1,hPar1,hPar1,hPar1,hPar1,
  D.comp_assoc (D.parMap (D.tensMap (tensSplit D Γ₁ S) (D.id Y)) _),
  D.comp_assoc (D.parMap (D.tensMap (D.tensMap f' (D.id (tensList D S))) (D.id Y)) _),
  D.comp_assoc (D.parMap (D.assocT (D.par (parList D Δ₁) X) (tensList D S) Y) _),
  D.comp_assoc (D.parMap (D.distR (parList D Δ₁) X (D.tens (tensList D S) Y)) _),
  D.comp_assoc (D.parMap (D.parMap (D.id (parList D Δ₁)) _) _)]
 erw[←D.comp_assoc (D.distL (tensList D (Γ₁++S)) Y (parList D Δ₂)),
  ←D.distL_nat (tensSplit D Γ₁ S) (D.id Y) (D.id (parList D Δ₂)),
  D.par_id,
  D.comp_assoc (D.tensMap (tensSplit D Γ₁ S) (D.id (D.par Y (parList D Δ₂)))),
  ←D.comp_assoc (D.distL (D.tens (tensList D Γ₁) (tensList D S)) Y (parList D Δ₂)),
  ←D.distL_nat (D.tensMap f' (D.id (tensList D S))) (D.id Y) (D.id (parList D Δ₂)),
  D.par_id,
  D.comp_assoc (D.tensMap (D.tensMap f' (D.id (tensList D S))) (D.id (D.par Y (parList D Δ₂))))]
 have hFront:D.comp (tensSplit D (Γ₁++S) Γ₂)
   (D.comp (D.tensMap (D.id (tensList D (Γ₁++S))) g)
    (D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id (D.par Y (parList D Δ₂))))
     (D.tensMap (D.tensMap f' (D.id (tensList D S))) (D.id (D.par Y (parList D Δ₂)))))) =
   castHom D (congrArg (tensList D) (append_assoc Γ₁ S Γ₂).symm) rfl
    (D.comp (tensSplit D Γ₁ (S++Γ₂))
     (D.comp (D.tensMap f' (D.id (tensList D (S++Γ₂))))
      (D.comp (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S Γ₂))
       (D.comp (D.tensMap (D.id (D.par (parList D Δ₁) X)) (D.tensMap (D.id (tensList D S)) g))
        (D.assocTInv (D.par (parList D Δ₁) X) (tensList D S) (D.par Y (parList D Δ₂))))))):=by
  erw[←D.comp_assoc (D.tensMap (D.id _) g),←D.tens_comp,D.id_comp,D.comp_id]
  have h1:D.tensMap (tensSplit D Γ₁ S) g =
    D.comp (D.tensMap (tensSplit D Γ₁ S) (D.id (tensList D Γ₂)))
     (D.tensMap (D.id (D.tens (tensList D Γ₁) (tensList D S))) g):=by
   rw[←D.tens_comp,D.comp_id,D.id_comp]
  have hTS:D.comp (tensSplit D (Γ₁++S) Γ₂) (D.tensMap (tensSplit D Γ₁ S) (D.id (tensList D Γ₂))) =
    castHom D (congrArg (tensList D) (append_assoc Γ₁ S Γ₂).symm) rfl
     (D.comp (tensSplit D Γ₁ (S++Γ₂))
      (D.comp (D.tensMap (D.id (tensList D Γ₁)) (tensSplit D S Γ₂))
       (D.assocTInv (tensList D Γ₁) (tensList D S) (tensList D Γ₂)))):=by
   have h0:=m1 D Γ₁ S Γ₂
   rw[y6] at h0
   exact (u6 D _ rfl _ _).mpr h0.symm
  erw[h1,←D.comp_assoc (tensSplit D (Γ₁++S) Γ₂),
   ←D.comp_assoc (tensSplit D (Γ₁++S) Γ₂),hTS,
   y6,y6]
  congr 1
  erw[D.comp_assoc,D.comp_assoc (tensSplit D Γ₁ (S++Γ₂)),D.comp_assoc (D.tensMap (D.id _) (tensSplit D S Γ₂)),
   ←D.tens_comp,D.comp_id,D.id_comp]
  have h2:D.tensMap (D.tensMap f' (D.id (tensList D S))) g =
    D.comp (D.tensMap (D.tensMap (D.id (tensList D Γ₁)) (D.id (tensList D S))) g)
     (D.tensMap (D.tensMap f' (D.id (tensList D S))) (D.id (D.par Y (parList D Δ₂)))):=by
   erw[←D.tens_comp,D.tens_id,D.id_comp,D.comp_id];rfl
  erw[h2,←D.comp_assoc (D.assocTInv _ _ _),
   ←p8 D (D.id (tensList D Γ₁)) (D.id (tensList D S)) g,
   D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (D.tensMap (D.id (tensList D S)) g)),
   ←p8 D f' (D.id (tensList D S)) (D.id (D.par Y (parList D Δ₂))),
   D.tens_id,
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) (tensSplit D S Γ₂)),
   ←D.tens_comp,D.id_comp,
   ←D.comp_assoc (D.tensMap (D.id (tensList D Γ₁)) _),
   ←D.tens_comp,D.id_comp,D.comp_id,
   ←D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S Γ₂)),
   ←D.tens_comp,D.id_comp,
   ←D.comp_assoc (D.tensMap f' (D.id (tensList D (S++Γ₂)))),
   ←D.tens_comp,D.comp_id,D.id_comp];rfl
 erw[←D.comp_assoc (D.tensMap (tensSplit D Γ₁ S) _),
  ←D.comp_assoc (D.tensMap (D.id (tensList D (Γ₁++S))) g),
  ←D.comp_assoc (tensSplit D (Γ₁++S) Γ₂),
  hFront,y6]
 have hBack:D.comp (D.parMap (parJoin D Δ₁ Psi) (D.id (parList D Δ₂))) (parJoin D (Δ₁++Psi) Δ₂) =
   castHom D rfl (congrArg (parList D) (append_assoc Δ₁ Psi Δ₂).symm)
    (D.comp (D.assocP (parList D Δ₁) (parList D Psi) (parList D Δ₂))
     (D.comp (D.parMap (D.id (parList D Δ₁)) (parJoin D Psi Δ₂)) (parJoin D Δ₁ (Psi++Δ₂)))):=by
  have h0:=l3 D Δ₁ Psi Δ₂
  rw[z6] at h0
  exact (u6 D rfl _ _ _).mpr h0
 erw[D.comp_assoc (tensSplit D Γ₁ (S++Γ₂)),
  D.comp_assoc (D.tensMap f' (D.id (tensList D (S++Γ₂)))),
  D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S Γ₂)),
  D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) (D.tensMap (D.id (tensList D S)) g)),
  ←D.comp_assoc (D.parMap (D.assocT (D.par (parList D Δ₁) X) (tensList D S) Y) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp]
 let hBlock:=D.comp (D.tensMap (D.id (D.tens X (tensList D S))) (D.rightUnitTInv Y))
  (D.comp (tensJoin D (X :: S) [Y]) h)
 have hSplit:D.parMap (D.parMap (D.id (parList D Δ₁)) (D.comp (D.assocTInv X (tensList D S) Y) hBlock)) (D.id (parList D Δ₂)) =
   D.comp (D.parMap (D.parMap (D.id (parList D Δ₁)) (D.assocTInv X (tensList D S) Y)) (D.id (parList D Δ₂)))
    (D.parMap (D.parMap (D.id (parList D Δ₁)) hBlock) (D.id (parList D Δ₂))):=by
  rw[←D.par_comp,←D.par_comp,D.id_comp,D.id_comp]
 erw[hSplit,
  D.comp_assoc (D.parMap (D.parMap (D.id (parList D Δ₁)) (D.assocTInv X (tensList D S) Y)) (D.id (parList D Δ₂))),
  ←D.comp_assoc (D.parMap (D.comp (D.assocT (D.par (parList D Δ₁) X) (tensList D S) Y)
   (D.distR (parList D Δ₁) X (D.tens (tensList D S) Y))) (D.id (parList D Δ₂))),
  ←D.par_comp,D.id_comp,
  D.comp_assoc (D.assocT (D.par (parList D Δ₁) X) (tensList D S) Y),
  ←D.comp_assoc (D.distL (D.tens (D.par (parList D Δ₁) X) (tensList D S)) Y (parList D Δ₂)),
  ←D.comp_assoc (D.assocTInv (D.par (parList D Δ₁) X) (tensList D S) (D.par Y (parList D Δ₂))),
  ←wu D (parList D Δ₁) X (tensList D S) Y (parList D Δ₂)]
 repeat rw[D.comp_assoc]
 rw[hBack]
 repeat erw[z6]
 rw[y2]
 congr 1
 rw[←D.comp_assoc (D.assocPInv (parList D Δ₁) (D.tens (D.tens X (tensList D S)) Y) (parList D Δ₂)),
  ←o1 D (D.id (parList D Δ₁)) hBlock (D.id (parList D Δ₂)),
  D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.parMap hBlock (D.id (parList D Δ₂)))),
  ←D.comp_assoc (D.assocPInv (parList D Δ₁) (parList D Psi) (parList D Δ₂)),
  D.assocPInv_assocP,D.id_comp]
 have hDR1:D.comp (D.tensMap (D.id (D.par (parList D Δ₁) X)) (D.tensMap (D.id (tensList D S)) g))
   (D.distR (parList D Δ₁) X (D.tens (tensList D S) (D.par Y (parList D Δ₂)))) =
   D.comp (D.distR (parList D Δ₁) X (D.tens (tensList D S) (tensList D Γ₂)))
    (D.parMap (D.id (parList D Δ₁)) (D.tensMap (D.id X) (D.tensMap (D.id (tensList D S)) g))):=by
  rw[←D.par_id];exact D.distR_nat (D.id (parList D Δ₁)) (D.id X) (D.tensMap (D.id (tensList D S)) g)
 have hDR2:D.comp (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S Γ₂))
   (D.distR (parList D Δ₁) X (D.tens (tensList D S) (tensList D Γ₂))) =
   D.comp (D.distR (parList D Δ₁) X (tensList D (S++Γ₂)))
    (D.parMap (D.id (parList D Δ₁)) (D.tensMap (D.id X) (tensSplit D S Γ₂))):=by
  rw[←D.par_id];exact D.distR_nat (D.id (parList D Δ₁)) (D.id X) (tensSplit D S Γ₂)
 erw[←D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) (D.tensMap (D.id (tensList D S)) g)),
  hDR1,
  D.comp_assoc (D.distR (parList D Δ₁) X (D.tens (tensList D S) (tensList D Γ₂))),
  ←D.comp_assoc (D.tensMap (D.id (D.par (parList D Δ₁) X)) (tensSplit D S Γ₂)),
  hDR2,
  D.comp_assoc (D.distR (parList D Δ₁) X (tensList D (S++Γ₂))),
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) (D.tensMap (D.id X) (tensSplit D S Γ₂))),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) _),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) _),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id (parList D Δ₁)) _),
  ←D.par_comp,D.id_comp]
 have hGoal:D.comp (D.tensMap (D.id X) (tensSplit D S Γ₂))
   (D.comp (D.tensMap (D.id X) (D.tensMap (D.id (tensList D S)) g))
    (D.comp (D.assocTInv X (tensList D S) (D.par Y (parList D Δ₂)))
     (D.comp (D.distL (D.tens X (tensList D S)) Y (parList D Δ₂))
      (D.comp (D.parMap hBlock (D.id (parList D Δ₂))) (parJoin D Psi Δ₂))))) =
   D.comp (tensSplit D (X :: S) Γ₂)
    (D.comp (D.tensMap (D.id (tensList D (X :: S))) g)
     (D.comp (D.distL (tensList D (X :: S)) Y (parList D Δ₂))
      (D.comp (D.parMap hBlock (D.id (parList D Δ₂))) (parJoin D Psi Δ₂)))):=by
  dsimp only[tensSplit,tensList]
  repeat erw[D.comp_assoc]
  have hNat:D.comp (D.assocTInv X (tensList D S) (tensList D Γ₂))
    (D.tensMap (D.id (D.tens X (tensList D S))) g) =
    D.comp (D.tensMap (D.id X) (D.tensMap (D.id (tensList D S)) g))
     (D.assocTInv X (tensList D S) (parList D (Y :: Δ₂))):=by
   rw[←D.tens_id];exact (p8 D (D.id X) (D.id (tensList D S)) g).symm
  erw[←D.comp_assoc (D.assocTInv X (tensList D S) (tensList D Γ₂)),hNat]
  repeat erw[D.comp_assoc]
  rfl
 repeat erw[D.comp_assoc]
 erw[hGoal]
 have hf2:D.comp (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D (S++Γ₂))))
   (D.tensMap (D.parMap (D.id (parList D Δ₁)) (D.rightUnitP X)) (D.id (tensList D (S++Γ₂)))) =
   D.tensMap f' (D.id (tensList D (S++Γ₂))):=by
  dsimp only[f'];rw[←D.tens_comp,D.id_comp]
 erw[←D.comp_assoc (D.tensMap (D.comp f (parSplit D Δ₁ [X])) (D.id (tensList D (S++Γ₂)))),hf2]
 dsimp only[tensSplit,hBlock,tensJoin]
 repeat erw[D.comp_assoc]
 rfl
lemma ws (D:LDC)
  {Γ:List D.Ob} {X:D.Ob} {Δ:List D.Ob} {Y:D.Ob} {S₁ Psi₁ S₂ Psi₂:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D (X :: Δ++[Y])))
  (g:D.Hom (tensList D (S₁++[X])) (parList D Psi₁))
  (h:D.Hom (tensList D (Y :: S₂)) (parList D Psi₂)) :
  s3 D ((append_assoc Psi₁ Δ [Y]).symm▸s2 D f g) h =
   (by
    have _t:=s2 D (s3 D f h) g
    simp only[append_assoc] at _t ⊢;exact _t):=by
 dsimp only
 rw[n4 D (congrArg (tensList D) (append_assoc S₁ Γ S₂))
  (congrArg (parList D) (append_assoc Psi₁ Δ Psi₂))]
 rw[e0 D (append_assoc Psi₁ Δ [Y])]
 dsimp only[s2,s3]
 let g':D.Hom (D.tens (tensList D S₁) X) (parList D Psi₁) :=
  D.comp (D.tensMap (D.id (tensList D S₁)) (D.rightUnitTInv X)) (D.comp (tensJoin D S₁ [X]) g)
 have hPS:D.comp (parJoin D Psi₁ (Δ++[Y]))
   (D.comp (castHom D (congrArg (parList D) (append_assoc Psi₁ Δ [Y])) rfl (parSplit D (Psi₁++Δ) [Y]))
    (D.parMap (D.id (parList D (Psi₁++Δ))) (D.rightUnitP Y))) =
   D.comp (D.parMap (D.id (parList D Psi₁)) (D.comp (parSplit D Δ [Y]) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))))
    (D.comp (D.assocPInv (parList D Psi₁) (parList D Δ) Y)
     (D.parMap (parJoin D Psi₁ Δ) (D.id Y))):=by
  have h0:=f8 D Psi₁ Δ [Y]
  have h0':=congrArg (fun k=>D.comp (parJoin D Psi₁ (Δ++[Y]))
   (D.comp k (D.parMap (parJoin D Psi₁ Δ) (D.id (parList D [Y]))))) h0
  rw[D.comp_assoc (parSplit D Psi₁ (Δ++[Y])),
   ←D.comp_assoc (parJoin D Psi₁ (Δ++[Y])) (parSplit D Psi₁ (Δ++[Y])),
   v6,D.id_comp,
   D.comp_assoc (castHom D _ _ _),
   ←D.par_comp,v8,D.id_comp,D.par_id,D.comp_id,
   D.comp_assoc (D.parMap (D.id (parList D Psi₁)) (parSplit D Δ [Y]))] at h0'
  erw[←D.comp_assoc (parJoin D Psi₁ (Δ++[Y])),h0',
   D.comp_assoc (D.parMap (D.id (parList D Psi₁)) (parSplit D Δ [Y])),
   D.comp_assoc (D.assocPInv (parList D Psi₁) (parList D Δ) (parList D [Y])),
   ←D.par_comp,D.comp_id,D.id_comp]
  have h2:D.parMap (parJoin D Psi₁ Δ) (D.rightUnitP Y) =
    D.comp (D.parMap (D.id (D.par (parList D Psi₁) (parList D Δ))) (D.rightUnitP Y))
     (D.parMap (parJoin D Psi₁ Δ) (D.id Y)):=by
   rw[←D.par_comp,D.id_comp,D.comp_id]
  erw[h2,←D.comp_assoc (D.assocPInv (parList D Psi₁) (parList D Δ) (parList D [Y])),
   ←D.par_id,←o1 D (D.id (parList D Psi₁)) (D.id (parList D Δ)) (D.rightUnitP Y),
   D.comp_assoc (D.parMap (D.id (parList D Psi₁)) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))),
   ←D.comp_assoc (D.parMap (D.id (parList D Psi₁)) (parSplit D Δ [Y])),
   ←D.par_comp,D.id_comp]
  rfl
 rw[i3 D (congrArg (parList D) (append_assoc Psi₁ Δ [Y]).symm) _ (parSplit D (Psi₁++Δ) [Y])]
 have hComb:∀{A B C E:D.Ob} (u:D.Hom A B) (v:D.Hom B C) (w:D.Hom (D.tens C (tensList D S₂)) E),
   D.comp (D.tensMap u (D.id (tensList D S₂))) (D.comp (D.tensMap v (D.id (tensList D S₂))) w) =
    D.comp (D.tensMap (D.comp u v) (D.id (tensList D S₂))) w:=by
  intro A B C E u v w;rw[←D.comp_assoc,←D.tens_comp,D.id_comp]
 erw[hComb,D.comp_assoc (D.comp (tensSplit D S₁ Γ) _),
  D.comp_assoc (tensSplit D S₁ Γ),D.comp_assoc (D.tensMap (D.id (tensList D S₁)) f),
  D.comp_assoc (D.distL (tensList D S₁) X (parList D (Δ++[Y]))),
  D.comp_assoc (D.parMap g' (D.id (parList D (Δ++[Y])))),
  hPS]
 let pS:D.Hom (parList D (Δ++[Y])) (D.par (parList D Δ) Y) :=
  D.comp (parSplit D Δ [Y]) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))
 rw[←D.comp_assoc (D.parMap g' (D.id (parList D (Δ++[Y])))),
  ←D.par_comp,D.comp_id,D.id_comp]
 have hgp:D.parMap g' pS=D.comp (D.parMap (D.id (D.tens (tensList D S₁) X)) pS) (D.parMap g' (D.id (D.par (parList D Δ) Y))):=by
  rw[←D.par_comp,D.id_comp,D.comp_id]
 rw[hgp,
  D.comp_assoc (D.parMap (D.id (D.tens (tensList D S₁) X)) pS),
  ←D.comp_assoc (D.parMap g' (D.id (D.par (parList D Δ) Y))),
  ←D.par_id,o1 D g' (D.id (parList D Δ)) (D.id Y),
  ←D.comp_assoc (D.distL (tensList D S₁) X (parList D (Δ++[Y]))),
  ←D.tens_id,←D.distL_nat (D.id (tensList D S₁)) (D.id X) pS,
  D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.parMap (D.id X) pS))]
 erw[←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) f),
  ←D.tens_comp,D.id_comp]
 have hTM:∀{A B C:D.Ob} (u:D.Hom A B) (v:D.Hom B C),
   D.tensMap (D.comp u v) (D.id (tensList D S₂)) =
    D.comp (D.tensMap u (D.id (tensList D S₂))) (D.tensMap v (D.id (tensList D S₂))):=by
  intro A B C u v;rw[←D.tens_comp,D.id_comp]
 rw[hTM,hTM,hTM,hTM,hTM]
 repeat rw[D.comp_assoc]
 rw[
  ←D.comp_assoc (D.tensMap (D.parMap (parJoin D Psi₁ Δ) (D.id Y)) (D.id (tensList D S₂))),
  D.distR_nat (parJoin D Psi₁ Δ) (D.id Y) (D.id (tensList D S₂)),D.tens_id,
  D.comp_assoc (D.distR (D.par (parList D Psi₁) (parList D Δ)) Y (tensList D S₂)),
  ←D.comp_assoc (D.tensMap (D.parMap (D.parMap g' (D.id (parList D Δ))) (D.id Y)) (D.id (tensList D S₂))),
  D.distR_nat (D.parMap g' (D.id (parList D Δ))) (D.id Y) (D.id (tensList D S₂)),D.tens_id]
 have hBack:D.comp (D.parMap (D.parMap g' (D.id (parList D Δ))) (D.id (D.tens Y (tensList D S₂))))
   (D.comp (D.parMap (parJoin D Psi₁ Δ) (D.id (D.tens Y (tensList D S₂))))
    (D.comp (D.parMap (D.id (parList D (Psi₁++Δ))) h) (parJoin D (Psi₁++Δ) Psi₂))) =
   castHom D rfl (congrArg (parList D) (append_assoc Psi₁ Δ Psi₂).symm)
    (D.comp (D.assocP (D.tens (tensList D S₁) X) (parList D Δ) (D.tens Y (tensList D S₂)))
     (D.comp (D.parMap g' (D.parMap (D.id (parList D Δ)) h))
      (D.comp (D.parMap (D.id (parList D Psi₁)) (parJoin D Δ Psi₂))
       (parJoin D Psi₁ (Δ++Psi₂))))):=by
  have h1:D.comp (D.parMap (parJoin D Psi₁ Δ) (D.id (D.tens Y (tensList D S₂))))
    (D.comp (D.parMap (D.id (parList D (Psi₁++Δ))) h) (parJoin D (Psi₁++Δ) Psi₂)) =
    castHom D rfl (congrArg (parList D) (append_assoc Psi₁ Δ Psi₂).symm)
     (D.comp (D.assocP (parList D Psi₁) (parList D Δ) (D.tens Y (tensList D S₂)))
      (D.comp (D.parMap (D.id (parList D Psi₁)) (D.parMap (D.id (parList D Δ)) h))
       (D.comp (D.parMap (D.id (parList D Psi₁)) (parJoin D Δ Psi₂))
        (parJoin D Psi₁ (Δ++Psi₂))))):=by
   erw[←D.comp_assoc (D.parMap (parJoin D Psi₁ Δ) _),←D.par_comp,D.comp_id,D.id_comp]
   have h2:D.parMap (parJoin D Psi₁ Δ) h =
     D.comp (D.parMap (D.id (D.par (parList D Psi₁) (parList D Δ))) h)
      (D.parMap (parJoin D Psi₁ Δ) (D.id (parList D Psi₂))):=by
    erw[←D.par_comp,D.id_comp,D.comp_id]
   erw[h2,D.comp_assoc (D.parMap (D.id _) h)]
   have hPJ:D.comp (D.parMap (parJoin D Psi₁ Δ) (D.id (parList D Psi₂))) (parJoin D (Psi₁++Δ) Psi₂) =
     castHom D rfl (congrArg (parList D) (append_assoc Psi₁ Δ Psi₂).symm)
      (D.comp (D.assocP (parList D Psi₁) (parList D Δ) (parList D Psi₂))
       (D.comp (D.parMap (D.id (parList D Psi₁)) (parJoin D Δ Psi₂)) (parJoin D Psi₁ (Δ++Psi₂)))):=by
    have h0:=l3 D Psi₁ Δ Psi₂
    rw[z6] at h0
    exact (u6 D rfl _ _ _).mpr h0
   rw[hPJ,z6]
   congr 1
   erw[←D.comp_assoc (D.parMap (D.id _) h),←D.par_id,
    D.assocP_nat (D.id (parList D Psi₁)) (D.id (parList D Δ)) h,
    D.comp_assoc (D.assocP (parList D Psi₁) (parList D Δ) (D.tens Y (tensList D S₂)))]
   rfl
  rw[h1,z6]
  congr 1
  rw[←D.comp_assoc (D.parMap (D.parMap g' (D.id (parList D Δ))) _),
   D.assocP_nat g' (D.id (parList D Δ)) (D.id (D.tens Y (tensList D S₂))),
   D.comp_assoc (D.assocP (D.tens (tensList D S₁) X) (parList D Δ) (D.tens Y (tensList D S₂))),
   ←D.comp_assoc (D.parMap g' (D.parMap (D.id (parList D Δ)) (D.id (D.tens Y (tensList D S₂))))),
   D.par_id,←D.par_comp,D.comp_id,D.id_comp]
 repeat rw[D.comp_assoc]
 erw[hBack,z6,z6,z6,z6,
  z6,z6]
 have hFront:D.comp (tensSplit D (S₁++Γ) S₂)
   (D.comp (D.tensMap (tensSplit D S₁ Γ) (D.id (tensList D S₂)))
    (D.tensMap (D.tensMap (D.id (tensList D S₁)) (D.comp f (D.parMap (D.id X) pS))) (D.id (tensList D S₂)))) =
   castHom D (congrArg (tensList D) (append_assoc S₁ Γ S₂).symm) rfl
    (D.comp (tensSplit D S₁ (Γ++S₂))
     (D.comp (D.tensMap (D.id (tensList D S₁))
      (D.comp (tensSplit D Γ S₂)
       (D.tensMap (D.comp f (D.parMap (D.id X) pS)) (D.id (tensList D S₂)))))
      (D.assocTInv (tensList D S₁) (D.par X (D.par (parList D Δ) Y)) (tensList D S₂)))):=by
  have hTS:D.comp (tensSplit D (S₁++Γ) S₂) (D.tensMap (tensSplit D S₁ Γ) (D.id (tensList D S₂))) =
    castHom D (congrArg (tensList D) (append_assoc S₁ Γ S₂).symm) rfl
     (D.comp (tensSplit D S₁ (Γ++S₂))
      (D.comp (D.tensMap (D.id (tensList D S₁)) (tensSplit D Γ S₂))
       (D.assocTInv (tensList D S₁) (tensList D Γ) (tensList D S₂)))):=by
   have h0:=m1 D S₁ Γ S₂
   rw[y6] at h0
   exact (u6 D _ rfl _ _).mpr h0.symm
  rw[←D.comp_assoc (tensSplit D (S₁++Γ) S₂),hTS,
   y6]
  congr 1
  rw[D.comp_assoc (tensSplit D S₁ (Γ++S₂)),
   D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (tensSplit D Γ S₂)),
   ←p8 D (D.id (tensList D S₁)) (D.comp f (D.parMap (D.id X) pS)) (D.id (tensList D S₂)),
   ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (tensSplit D Γ S₂)),
   ←D.tens_comp,D.id_comp]
 rw[←D.comp_assoc (D.tensMap (tensSplit D S₁ Γ) _),
  ←D.comp_assoc (tensSplit D (S₁++Γ) S₂),
  hFront,y6,y2]
 congr 1
 rw[D.comp_assoc (tensSplit D S₁ (Γ++S₂)),
  D.comp_assoc (D.tensMap (D.id (tensList D S₁)) _),
  ←D.comp_assoc (D.tensMap (D.distL (tensList D S₁) X (D.par (parList D Δ) Y)) (D.id (tensList D S₂))),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.distR (D.par (D.tens (tensList D S₁) X) (parList D Δ)) Y (tensList D S₂)),
  ←D.comp_assoc (D.tensMap (D.comp (D.distL (tensList D S₁) X (D.par (parList D Δ) Y))
   (D.assocPInv (D.tens (tensList D S₁) X) (parList D Δ) Y)) (D.id (tensList D S₂))),
  ←D.comp_assoc (D.assocTInv (tensList D S₁) (D.par X (D.par (parList D Δ) Y)) (tensList D S₂)),
  uv D (tensList D S₁) X (parList D Δ) Y (tensList D S₂)]
 rw[D.comp_assoc (D.tensMap (D.id (tensList D S₁)) _),
  ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) _),
  ←D.tens_comp,D.id_comp]
 have hgh:D.parMap g' (D.parMap (D.id (parList D Δ)) h) =
   D.comp (D.parMap (D.id (D.tens (tensList D S₁) X)) (D.parMap (D.id (parList D Δ)) h))
    (D.parMap g' (D.id (D.par (parList D Δ) (parList D Psi₂)))):=by
  rw[←D.par_comp,D.id_comp,D.comp_id]
 have hMove1:D.comp (D.distL (tensList D S₁) X (D.par (parList D Δ) (D.tens Y (tensList D S₂))))
   (D.parMap (D.id (D.tens (tensList D S₁) X)) (D.parMap (D.id (parList D Δ)) h)) =
   D.comp (D.tensMap (D.id (tensList D S₁)) (D.parMap (D.id X) (D.parMap (D.id (parList D Δ)) h)))
    (D.distL (tensList D S₁) X (D.par (parList D Δ) (parList D Psi₂))):=by
  rw[←D.tens_id (A:=tensList D S₁) (B:=X)]
  exact (D.distL_nat (D.id (tensList D S₁)) (D.id X) (D.parMap (D.id (parList D Δ)) h)).symm
 have hMove2:D.comp (D.distL (tensList D S₁) X (D.par (parList D Δ) (parList D Psi₂)))
   (D.parMap (D.id (D.tens (tensList D S₁) X)) (parJoin D Δ Psi₂)) =
   D.comp (D.tensMap (D.id (tensList D S₁)) (D.parMap (D.id X) (parJoin D Δ Psi₂)))
    (D.distL (tensList D S₁) X (parList D (Δ++Psi₂))):=by
  rw[←D.tens_id (A:=tensList D S₁) (B:=X)]
  exact (D.distL_nat (D.id (tensList D S₁)) (D.id X) (parJoin D Δ Psi₂)).symm
 erw[hgh,
  D.comp_assoc (D.parMap (D.id (D.tens (tensList D S₁) X)) (D.parMap (D.id (parList D Δ)) h)),
  ←D.comp_assoc (D.distL (tensList D S₁) X (D.par (parList D Δ) (D.tens Y (tensList D S₂)))),
  hMove1,
  D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.parMap (D.id X) (D.parMap (D.id (parList D Δ)) h))),
  ←D.comp_assoc (D.parMap g' (D.id (D.par (parList D Δ) (parList D Psi₂)))),
  ←D.par_comp,D.comp_id,D.id_comp]
 have hgp2:D.parMap g' (parJoin D Δ Psi₂) =
   D.comp (D.parMap (D.id (D.tens (tensList D S₁) X)) (parJoin D Δ Psi₂))
    (D.parMap g' (D.id (parList D (Δ++Psi₂)))):=by
  rw[←D.par_comp,D.id_comp,D.comp_id]
 rw[hgp2,
  D.comp_assoc (D.parMap (D.id (D.tens (tensList D S₁) X)) (parJoin D Δ Psi₂)),
  ←D.comp_assoc (D.distL (tensList D S₁) X (D.par (parList D Δ) (parList D Psi₂))),
  hMove2,
  D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.parMap (D.id X) (parJoin D Δ Psi₂)))]
 erw[←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) (D.parMap (D.id X) (D.parMap (D.id (parList D Δ)) h))),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap (D.id (tensList D S₁)) _),←D.tens_comp,D.id_comp]
 congr 1;congr 1;congr 1
 dsimp only[pS,parSplit,parJoin]
 have hPM:D.parMap (D.id X) (D.comp (parSplit D Δ [Y]) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))) =
   D.comp (D.parMap (D.id X) (parSplit D Δ [Y]))
    (D.parMap (D.id X) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))):=by
  rw[←D.par_comp,D.id_comp]
 have hT3:D.comp (D.tensMap (D.comp f (D.parMap (D.id X) (D.comp (parSplit D Δ [Y]) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))))) (D.id (tensList D S₂)))
   (D.tensMap (D.assocPInv X (parList D Δ) Y) (D.id (tensList D S₂))) =
   D.comp (D.tensMap (D.comp f (D.comp (D.parMap (D.id X) (parSplit D Δ [Y])) (D.assocPInv X (parList D Δ) (parList D [Y])))) (D.id (tensList D S₂)))
    (D.tensMap (D.parMap (D.id (D.par X (parList D Δ))) (D.rightUnitP Y)) (D.id (tensList D S₂))):=by
  rw[←D.tens_comp,←D.tens_comp,D.id_comp,hPM]
  congr 1
  repeat erw[D.comp_assoc]
  erw[o1 D (D.id X) (D.id (parList D Δ)) (D.rightUnitP Y),D.par_id]
  rfl
 repeat erw[D.comp_assoc]
 erw[←D.comp_assoc (D.tensMap (D.comp f (D.parMap (D.id X) (D.comp (parSplit D Δ [Y]) (D.parMap (D.id (parList D Δ)) (D.rightUnitP Y))))) (D.id (tensList D S₂))),
  hT3]
 repeat erw[D.comp_assoc]
 erw[←D.comp_assoc (D.assocP X (parList D Δ) (D.tens Y (tensList D S₂))),
  ←D.assocP_nat (D.id X) (D.id (parList D Δ)) h,D.par_id]
 repeat erw[D.comp_assoc]
 rfl
def z8 (D:LDC):TwoTensorPolyCat where
 Ob:=D.Ob
 Poly Γ Δ:=D.Hom (tensList D Γ) (parList D Δ)
 id:=j1 D
 cutL:=s2 D
 cutR:=s3 D
 cutSingleOut:=z3 D
 cutSingleIn:=z9 D
 cutSingleOut_id_left:=zj D
 cutSingleOut_id_right:=a6 D
 cutSingleIn_id_right:=zi D
 cutSingleIn_id_left:=zb D
 cutL_id_left:=vy D
 cutL_id_right:=xa D
 cutR_id_left:=vz D
 cutR_id_right:=wz D
 cutSingleOut_assoc_seq:=b6 D
 cutSingleOut_assoc_par:=b7 D
 cutSingleIn_assoc_seq:=zy D
 cutSingleIn_assoc_par:=zx D
 cutSingleOut_cutSingleIn:=c1 D
 tens:=D.tens
 unitT:=D.unitT
 par:=D.par
 unitP:=D.unitP
 m:=q5 D
 packTens:=q1 D
 uT:=b2 D
 insertUnitT:=t6 D
 w:=q6 D
 packPar:=q7 D
 uP:=b3 D
 insertUnitP:=t7 D
 m_packTens_cancel:=yi D
 packTens_m_cancel:=yh D
 uT_insertUnitT_cancel:=a7 D
 insertUnitT_uT_cancel:=a8 D
 w_packPar_cancel:=ya D
 packPar_w_cancel:=xz D
 uP_insertUnitP_cancel:=a9 D
 insertUnitP_uP_cancel:=zz D
 cutL_cutSingleOut_left:=b8 D
 cutL_cutSingleIn_right:=b9 D
 cutR_cutSingleOut_left:=a0 D
 cutR_cutSingleIn_right:=a1 D
 cutL_assoc:=ux D
 cutR_assoc:=uw D
 cutL_cutR_par:=wt D
 cutL_cutR_seq:=ws D
end
section
variable (P:TwoTensorPolyCat)
lemma w0 {A B:P.Ob} {Γ₁ Γ₂ Δ:List P.Ob}
  {f g:P.Poly (Γ₁++[P.tens A B]++Γ₂) Δ}
  (h:P.cutSingleOut (P.m A B) f=P.cutSingleOut (P.m A B) g):f=g:=by
 rw[←P.packTens_m_cancel f,←P.packTens_m_cancel g,h]
lemma n5 {Γ₁ Γ₂ Δ:List P.Ob}
  {f g:P.Poly (Γ₁++[P.unitT]++Γ₂) Δ}
  (h:P.cutSingleOut P.uT f=P.cutSingleOut P.uT g):f=g:=by
 rw[←P.insertUnitT_uT_cancel f,←P.insertUnitT_uT_cancel g]
 simp only[h]
lemma v2 {A B:P.Ob} {Γ Δ₁ Δ₂:List P.Ob}
  {f g:P.Poly Γ (Δ₁++[P.par A B]++Δ₂)}
  (h:P.cutSingleIn f (P.w A B)=P.cutSingleIn g (P.w A B)):f=g:=by
 rw[←P.packPar_w_cancel f,←P.packPar_w_cancel g,h]
lemma xx {Γ Δ₁ Δ₂:List P.Ob}
  {f g:P.Poly Γ (Δ₁++[P.unitP]++Δ₂)}
  (h:P.cutSingleIn f P.uP=P.cutSingleIn g P.uP):f=g:=by
 rw[←P.insertUnitP_uP_cancel f,←P.insertUnitP_uP_cancel g]
 simp only[h]
lemma z5 {A B C:P.Ob}
  (f:P.Poly [A] [B]) (g:P.Poly [B] [C]) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) f g=P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g:=by
 have h:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[]) f (P.id B) g
 have h1:=P.cutSingleOut_id_right f
 have h2:=P.cutSingleIn_id_left g
 dsimp only[nil_append,append_nil] at h h1 h2
 rw[h1,h2] at h
 exact h.symm
lemma s4 {Γ Δ₂:List P.Ob} {X:P.Ob} {Psi₁:List P.Ob}
  (f:P.Poly Γ (X :: Δ₂)) (h:P.Poly [X] Psi₁) :
  P.cutL (S₁:=[]) f h=P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂) f h:=by
 have h0:=P.cutL_cutSingleIn_right (S₁:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutL_id_right f
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at h0 hl hr ⊢
 rw[hl,hr] at h0
 exact h0
lemma t0 {Γ:List P.Ob} {X:P.Ob} {S₂ Psi:List P.Ob}
  (f:P.Poly Γ [X]) (h:P.Poly (X :: S₂) Psi) :
  P.cutR (Δ₁:=[]) f h=P.cutSingleOut (S₁:=[]) (S₂:=S₂) f h:=by
 have h0:=P.cutR_cutSingleOut_left (Δ₁:=[]) f (P.id X) h
 have hr:=P.cutSingleOut_id_right f
 have hl:=P.cutR_id_left h
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast] at h0 hr hl ⊢
 rw[hr,hl] at h0
 simp only[cast_cast,cast_eq] at h0 ⊢
 exact h0
def x1 {A B C:P.Ob} (f:P.Poly [A] [B]) (g:P.Poly [B] [C]):P.Poly [A] [C] :=
 P.cutSingleOut (S₁:=[]) (S₂:=[]) f g
def y9 {A B C E:P.Ob} (f:P.Poly [A] [B]) (g:P.Poly [C] [E]) :
  P.Poly [P.tens A C] [P.tens B E] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[])
  (P.cutSingleOut (S₁:=[]) (S₂:=[C]) f (P.cutSingleOut (S₁:=[B]) (S₂:=[]) g (P.m B E)))
def y5 {A B C E:P.Ob} (f:P.Poly [A] [B]) (g:P.Poly [C] [E]) :
  P.Poly [P.par A C] [P.par B E] :=
 P.packPar (Δ₁:=[]) (Δ₂:=[])
  (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[E]) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A C) g) f)
def u7 (A B C:P.Ob):P.Poly [P.tens (P.tens A B) C] [P.tens A (P.tens B C)] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[])
  (P.packTens (Γ₁:=[]) (Γ₂:=[C])
   (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (P.m B C) (P.m A (P.tens B C))))
def q2 (A B C:P.Ob):P.Poly [P.tens A (P.tens B C)] [P.tens (P.tens A B) C] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[])
  (P.packTens (Γ₁:=[A]) (Γ₂:=[])
   (P.cutSingleOut (S₁:=[]) (S₂:=[C]) (P.m A B) (P.m (P.tens A B) C)))
def s9 (A:P.Ob):P.Poly [P.tens P.unitT A] [A] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[]) (P.insertUnitT (Γ₁:=[]) (Γ₂:=[A]) (P.id A))
def k8 (A:P.Ob):P.Poly [A] [P.tens P.unitT A] :=
 P.cutSingleOut (S₁:=[]) (S₂:=[A]) P.uT (P.m P.unitT A)
def x4 (A:P.Ob):P.Poly [P.tens A P.unitT] [A] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[]) (P.insertUnitT (Γ₁:=[A]) (Γ₂:=[]) (P.id A))
def v3 (A:P.Ob):P.Poly [A] [P.tens A P.unitT] :=
 P.cutSingleOut (S₁:=[A]) (S₂:=[]) P.uT (P.m A P.unitT)
def x7 (A B C:P.Ob):P.Poly [P.par (P.par A B) C] [P.par A (P.par B C)] :=
 P.packPar (Δ₁:=[]) (Δ₂:=[])
  (P.packPar (Δ₁:=[A]) (Δ₂:=[])
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[C]) (P.w (P.par A B) C) (P.w A B)))
def q3 (A B C:P.Ob):P.Poly [P.par A (P.par B C)] [P.par (P.par A B) C] :=
 P.packPar (Δ₁:=[]) (Δ₂:=[])
  (P.packPar (Δ₁:=[]) (Δ₂:=[C])
   (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A (P.par B C)) (P.w B C)))
def p9 (A:P.Ob):P.Poly [P.par P.unitP A] [A] :=
 P.cutSingleIn (Δ₁:=[]) (Δ₂:=[A]) (P.w P.unitP A) P.uP
def g4 (A:P.Ob):P.Poly [A] [P.par P.unitP A] :=
 P.packPar (Δ₁:=[]) (Δ₂:=[]) (P.insertUnitP (Δ₁:=[]) (Δ₂:=[A]) (P.id A))
def w1 (A:P.Ob):P.Poly [P.par A P.unitP] [A] :=
 P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A P.unitP) P.uP
def x2 (A:P.Ob):P.Poly [A] [P.par A P.unitP] :=
 P.packPar (Δ₁:=[]) (Δ₂:=[]) (P.insertUnitP (Δ₁:=[A]) (Δ₂:=[]) (P.id A))
def x9 (A B C:P.Ob):P.Poly [P.tens A (P.par B C)] [P.par (P.tens A B) C] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[]) (P.packPar (Δ₁:=[]) (Δ₂:=[]) (P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w B C) (P.m A B)))
def w3 (A B C:P.Ob):P.Poly [P.tens (P.par A B) C] [P.par A (P.tens B C)] :=
 P.packTens (Γ₁:=[]) (Γ₂:=[]) (P.packPar (Δ₁:=[]) (Δ₂:=[]) (P.cutR (Δ₁:=[A]) (S₂:=[C]) (P.w A B) (P.m B C)))
lemma v7 {A B C E:P.Ob} (f:P.Poly [A] [B]) (g:P.Poly [C] [E]) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A C) (y9 P f g) =
   P.cutSingleOut (S₁:=[]) (S₂:=[C]) f (P.cutSingleOut (S₁:=[B]) (S₂:=[]) g (P.m B E)) :=
 P.m_packTens_cancel _
lemma u8 {A B C E:P.Ob} (f:P.Poly [A] [B]) (g:P.Poly [C] [E]) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (y5 P f g) (P.w B E) =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[E]) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A C) g) f :=
 P.w_packPar_cancel _
lemma e8 (A B C:P.Ob) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par B C)) (x9 P A B C))
   (P.w (P.tens A B) C)=P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w B C) (P.m A B):=by
 dsimp only[x9]
 rw[P.m_packTens_cancel,P.w_packPar_cancel]
lemma e9 (A B C:P.Ob) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par A B) C) (w3 P A B C))
   (P.w A (P.tens B C))=P.cutR (Δ₁:=[A]) (S₂:=[C]) (P.w A B) (P.m B C):=by
 dsimp only[w3]
 rw[P.m_packTens_cancel,P.w_packPar_cancel]
lemma wr {A B:P.Ob} (f:P.Poly [A] [B]):x1 P (P.id A) f=f :=
 P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) f
lemma tv {A B:P.Ob} (f:P.Poly [A] [B]):x1 P f (P.id B)=f:=by
 have h:=P.cutSingleOut_id_right f
 dsimp only[nil_append,append_nil] at h
 exact h
lemma j6 {A B C E:P.Ob}
  (f:P.Poly [A] [B]) (g:P.Poly [B] [C]) (h:P.Poly [C] [E]) :
  x1 P (x1 P f g) h=x1 P f (x1 P g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma s0 {U V X Y:P.Ob} {Psi:List P.Ob}
  (f:P.Poly [U,V] [X]) (g:P.Poly [X] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) f g) h =
   P.cutSingleOut (S₁:=[]) (S₂:=[]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma vn {Psi:List P.Ob} {X Y B:P.Ob}
  (f:P.Poly [] [X]) (g:P.Poly [X,B] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[B]) f g) h =
   P.cutSingleOut (S₁:=[]) (S₂:=[B]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[B]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma m5 {U:P.Ob} {Psi:List P.Ob} {X Y B:P.Ob}
  (f:P.Poly [U] [X]) (g:P.Poly [X,B] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[B]) f g) h =
   P.cutSingleOut (S₁:=[]) (S₂:=[B]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[B]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma m6 {U V:P.Ob} {Psi:List P.Ob} {X Y B:P.Ob}
  (f:P.Poly [U,V] [X]) (g:P.Poly [X,B] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[B]) f g) h =
   P.cutSingleOut (S₁:=[]) (S₂:=[B]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[B]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma xw {Psi:List P.Ob} {A X Y:P.Ob}
  (f:P.Poly [] [X]) (g:P.Poly [A,X] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f g) h =
   P.cutSingleOut (S₁:=[A]) (S₂:=[]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma l6 {U:P.Ob} {Psi:List P.Ob} {A X Y:P.Ob}
  (f:P.Poly [U] [X]) (g:P.Poly [A,X] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f g) h =
   P.cutSingleOut (S₁:=[A]) (S₂:=[]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma m7 {U V:P.Ob} {Psi:List P.Ob} {A X Y:P.Ob}
  (f:P.Poly [U,V] [X]) (g:P.Poly [A,X] [Y]) (h:P.Poly [Y] Psi) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f g) h =
   P.cutSingleOut (S₁:=[A]) (S₂:=[]) f (P.cutSingleOut (S₁:=[]) (S₂:=[]) g h):=by
 have h0:=P.cutSingleOut_assoc_seq (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma r2 {Γ:List P.Ob} {X Y U V:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [Y]) (h:P.Poly [Y] [U,V]) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma zp {Γ:List P.Ob} {X Y B:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [Y,B]) (h:P.Poly [Y] []) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[B]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[B]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[B]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma l7 {Γ:List P.Ob} {X Y B U:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [Y,B]) (h:P.Poly [Y] [U]) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[B]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[B]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[B]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma l8 {Γ:List P.Ob} {X Y B U V:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [Y,B]) (h:P.Poly [Y] [U,V]) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[B]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[B]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[B]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma zo {Γ:List P.Ob} {A X Y:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [A,Y]) (h:P.Poly [Y] []) :
  P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma m8 {Γ:List P.Ob} {A X Y U:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [A,Y]) (h:P.Poly [Y] [U]) :
  P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma l9 {Γ:List P.Ob} {A X Y U V:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [A,Y]) (h:P.Poly [Y] [U,V]) :
  P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma xv {Γ:List P.Ob} {A B X Y U V:P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly [X] [A,B,Y]) (h:P.Poly [Y] [U,V]) :
  P.cutSingleIn (Δ₁:=[A,B]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (P.cutSingleIn (Δ₁:=[A,B]) (Δ₂:=[]) g h):=by
 have h0:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A,B]) (Θ₂:=[]) f g h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0
 exact h0
lemma sv (A B:P.Ob):y9 P (P.id A) (P.id B)=P.id (P.tens A B):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 rw[v7,P.cutSingleOut_id_left (S₁:=[A]) (S₂:=[]),P.cutSingleOut_id_left (S₁:=[]) (S₂:=[B])]
 have hr:=P.cutSingleOut_id_right (P.m A B)
 dsimp only[nil_append,append_nil] at hr
 exact hr.symm
lemma th {A B C E F G:P.Ob}
  (f₁:P.Poly [A] [B]) (f₂:P.Poly [B] [C])
  (g₁:P.Poly [E] [F]) (g₂:P.Poly [F] [G]) :
  x1 P (y9 P f₁ g₁) (y9 P f₂ g₂)=y9 P (x1 P f₁ f₂) (x1 P g₁ g₂):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m A E) (y9 P f₁ g₁) (y9 P f₂ g₂),v7,
  m5 P f₁ _ _,l6 P g₁ _ _,v7]
 have hpar:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) f₂ g₁ (P.cutSingleOut (S₁:=[C]) (S₂:=[]) g₂ (P.m C G))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[hpar]
 have hseq1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) f₁ f₂ (P.cutSingleOut (S₁:=[C]) (S₂:=[]) g₁ (P.cutSingleOut (S₁:=[C]) (S₂:=[]) g₂ (P.m C G)))
 have hseq2:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[C]) (Θ₂:=[]) g₁ g₂ (P.m C G)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hseq1 hseq2
 rw[←hseq1,←hseq2]
 exact (v7 P _ _).symm
lemma su (A B:P.Ob):y5 P (P.id A) (P.id B)=P.id (P.par A B):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 rw[u8,P.cutSingleIn_id_right (Δ₁:=[A]) (Δ₂:=[]),P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[B])]
 have hl:=P.cutSingleIn_id_left (P.w A B)
 dsimp only[nil_append,append_nil] at hl
 exact hl.symm
lemma sw {A B C E F G:P.Ob}
  (f₁:P.Poly [A] [B]) (f₂:P.Poly [B] [C])
  (g₁:P.Poly [E] [F]) (g₂:P.Poly [F] [G]) :
  x1 P (y5 P f₁ g₁) (y5 P f₂ g₂)=y5 P (x1 P f₁ f₂) (x1 P g₁ g₂):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[z5 P (y5 P f₁ g₁) (y5 P f₂ g₂),
  z5 P f₁ f₂,z5 P g₁ g₂]
 rw[r2 P (y5 P f₁ g₁) (y5 P f₂ g₂) (P.w C G),u8,
  ←l7 P (y5 P f₁ g₁) _ f₂,←m8 P (y5 P f₁ g₁) _ g₂,u8]
 have hpar:=P.cutSingleIn_assoc_par (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[]) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A E) g₁) f₁ g₂
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[hpar]
 have hseq1:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.w A E) g₁ g₂
 have hseq2:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[G]) (Θ₁:=[]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A E) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g₁ g₂)) f₁ f₂
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hseq1 hseq2
 rw[hseq1,hseq2]
 exact (u8 P _ _).symm
lemma o6 (A B C:P.Ob) :
  P.cutSingleOut (S₁:=[]) (S₂:=[C]) (P.m A B) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A B) C) (u7 P A B C)) =
   P.cutSingleOut (S₁:=[A]) (S₂:=[]) (P.m B C) (P.m A (P.tens B C)):=by
 dsimp only[u7];rw[P.m_packTens_cancel,P.m_packTens_cancel]
lemma e1 (A B C:P.Ob) :
  P.cutSingleOut (S₁:=[A]) (S₂:=[]) (P.m B C) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.tens B C)) (q2 P A B C)) =
   P.cutSingleOut (S₁:=[]) (S₂:=[C]) (P.m A B) (P.m (P.tens A B) C):=by
 dsimp only[q2];rw[P.m_packTens_cancel,P.m_packTens_cancel]
lemma tu (A B C:P.Ob) :
  x1 P (u7 P A B C) (q2 P A B C)=P.id (P.tens (P.tens A B) C):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[]) (Γ₂:=[C])
 dsimp only[x1]
 rw[←s0 P (P.m (P.tens A B) C) _ _,←m6 P (P.m A B) _ _,o6,
  m7 P (P.m B C) _ _,e1]
 have hr:=P.cutSingleOut_id_right (P.m (P.tens A B) C)
 simp only[eq_mpr_eq_cast,cast_eq] at hr
 rw[hr]
lemma wq (A B C:P.Ob) :
  x1 P (q2 P A B C) (u7 P A B C)=P.id (P.tens A (P.tens B C)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[A]) (Γ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m A (P.tens B C)) _ _,←m7 P (P.m B C) _ _,e1,
  m6 P (P.m A B) _ _,o6]
 have hr:=P.cutSingleOut_id_right (P.m A (P.tens B C))
 simp only[eq_mpr_eq_cast,cast_eq] at hr
 rw[hr]
lemma tt {A A' B B' C C':P.Ob}
  (f:P.Poly [A] [A']) (g:P.Poly [B] [B']) (h:P.Poly [C] [C']) :
  x1 P (y9 P (y9 P f g) h) (u7 P A' B' C') =
   x1 P (u7 P A B C) (y9 P f (y9 P g h)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[]) (Γ₂:=[C])
 dsimp only[x1]
 rw[←s0 P (P.m (P.tens A B) C) _ _,
  v7,m5 P (y9 P f g) _ _,l6 P h _ _]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[C]) (P.m A B) (y9 P f g) (P.cutSingleOut (S₁:=[P.tens A' B']) (S₂:=[]) h (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A' B') C') (u7 P A' B' C')))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←h1,v7]
 have h2:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[B]) (Θ₁:=[]) (Θ₂:=[C]) f (P.cutSingleOut (S₁:=[A']) (S₂:=[]) g (P.m A' B')) (P.cutSingleOut (S₁:=[P.tens A' B']) (S₂:=[]) h (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A' B') C') (u7 P A' B' C')))
 have h3:=P.cutSingleOut_assoc_seq (S₁:=[A']) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[C]) g (P.m A' B') (P.cutSingleOut (S₁:=[P.tens A' B']) (S₂:=[]) h (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A' B') C') (u7 P A' B' C')))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h2 h3
 rw[h2,h3]
 have hpar1:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) (P.m A' B') h (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A' B') C') (u7 P A' B' C'))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar1
 rw[←hpar1,o6]
 rw[←s0 P (P.m (P.tens A B) C) _ _,←m6 P (P.m A B) _ _,o6,
  m7 P (P.m B C) _ _,v7]
 have hpar2:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) f (P.m B C) (P.cutSingleOut (S₁:=[A']) (S₂:=[]) (y9 P g h) (P.m A' (P.tens B' C')))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar2
 rw[hpar2]
 have h4:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[A']) (Θ₂:=[]) (P.m B C) (y9 P g h) (P.m A' (P.tens B' C'))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h4
 rw[←h4,v7]
 have h5:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[C]) (Θ₁:=[A']) (Θ₂:=[]) g (P.cutSingleOut (S₁:=[B']) (S₂:=[]) h (P.m B' C')) (P.m A' (P.tens B' C'))
 have h6:=P.cutSingleOut_assoc_seq (S₁:=[B']) (S₂:=[]) (Θ₁:=[A']) (Θ₂:=[]) h (P.m B' C') (P.m A' (P.tens B' C'))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h5 h6
 rw[h5,h6]
lemma uu (A:P.Ob) :
  x1 P (s9 P A) (k8 P A)=P.id (P.tens P.unitT A):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply n5 P (Γ₁:=[]) (Γ₂:=[A])
 dsimp only[x1,s9,k8]
 rw[←s0 P (P.m P.unitT A) _ _,P.m_packTens_cancel]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[A]) (Θ₁:=[]) (Θ₂:=[]) P.uT (P.insertUnitT (Γ₁:=[]) (Γ₂:=[A]) (P.id A)) (P.cutSingleOut (S₁:=[]) (S₂:=[A]) P.uT (P.m P.unitT A))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←h1]
 have hu:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[A]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 rw[hu,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[])]
 have hr:=P.cutSingleOut_id_right (P.m P.unitT A)
 simp only[eq_mpr_eq_cast,cast_eq] at hr
 rw[hr]
lemma f4 (A:P.Ob) :
  x1 P (k8 P A) (s9 P A)=P.id A:=by
 dsimp only[x1,k8,s9]
 rw[vn P P.uT _ _,P.m_packTens_cancel]
 have hu:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[A]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 exact hu
lemma ut {A B:P.Ob} (f:P.Poly [A] [B]) :
  x1 P (y9 P (P.id P.unitT) f) (s9 P B)=x1 P (s9 P A) f:=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply n5 P (Γ₁:=[]) (Γ₂:=[A])
 dsimp only[x1]
 rw[←s0 P (P.m P.unitT A) _ _,v7,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[A]),
  l6 P f _ _]
 have hpar:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) P.uT f (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m P.unitT B) (s9 P B))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[←hpar]
 dsimp only[s9]
 rw[P.m_packTens_cancel]
 have huB:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[B]) (P.id B)
 have huA:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[A]) (P.id A)
 have hrf:=P.cutSingleOut_id_right f
 simp only[eq_mpr_eq_cast,cast_eq] at huA huB hrf
 rw[huB,hrf,←s0 P (P.m P.unitT A) _ _,P.m_packTens_cancel]
 rw[←vn P P.uT _ _,huA,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[])]
lemma vj (A:P.Ob) :
  x1 P (x4 P A) (v3 P A)=P.id (P.tens A P.unitT):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply n5 P (Γ₁:=[A]) (Γ₂:=[])
 dsimp only[x1,x4,v3]
 rw[←s0 P (P.m A P.unitT) _ _,P.m_packTens_cancel,←xw P P.uT _ _]
 have hu:=P.uT_insertUnitT_cancel (Γ₁:=[A]) (Γ₂:=[]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 rw[hu,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[])]
 have hr:=P.cutSingleOut_id_right (P.m A P.unitT)
 simp only[eq_mpr_eq_cast,cast_eq] at hr
 rw[hr]
lemma r0 (A:P.Ob) :
  x1 P (v3 P A) (x4 P A)=P.id A:=by
 dsimp only[x1,v3,x4]
 rw[xw P P.uT _ _,P.m_packTens_cancel]
 have hu:=P.uT_insertUnitT_cancel (Γ₁:=[A]) (Γ₂:=[]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 exact hu
lemma vi {A B:P.Ob} (f:P.Poly [A] [B]) :
  x1 P (y9 P f (P.id P.unitT)) (x4 P B)=x1 P (x4 P A) f:=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply n5 P (Γ₁:=[A]) (Γ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m A P.unitT) _ _,v7,P.cutSingleOut_id_left (S₁:=[B]) (S₂:=[]),
  m5 P f _ _]
 have hpar:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) f P.uT (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m B P.unitT) (x4 P B))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[hpar]
 dsimp only[x4]
 rw[P.m_packTens_cancel]
 have huB:=P.uT_insertUnitT_cancel (Γ₁:=[B]) (Γ₂:=[]) (P.id B)
 have huA:=P.uT_insertUnitT_cancel (Γ₁:=[A]) (Γ₂:=[]) (P.id A)
 have hrf:=P.cutSingleOut_id_right f
 simp only[eq_mpr_eq_cast,cast_eq] at huA huB hrf
 rw[huB,hrf,←s0 P (P.m A P.unitT) _ _,P.m_packTens_cancel,
  ←xw P P.uT _ _,huA,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[])]
lemma tg (A B C E:P.Ob) :
  x1 P (y9 P (u7 P A B C) (P.id E))
   (x1 P (u7 P A (P.tens B C) E) (y9 P (P.id A) (u7 P B C E))) =
   x1 P (u7 P (P.tens A B) C E) (u7 P A B (P.tens C E)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[]) (Γ₂:=[E])
 apply w0 P (Γ₁:=[]) (Γ₂:=[C,E])
 dsimp only[x1]
 rw[←s0 P (P.m (P.tens (P.tens A B) C) E) _ _,
  v7,P.cutSingleOut_id_left (S₁:=[P.tens A (P.tens B C)]) (S₂:=[]),
  m5 P (u7 P A B C) _ _,←s0 P (P.m (P.tens A (P.tens B C)) E) _ _]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) (P.m (P.tens A B) C) (u7 P A B C) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A (P.tens B C)) E) (u7 P A (P.tens B C) E)) (y9 P (P.id A) (u7 P B C E)))
 have h2:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[C]) (Θ₁:=[]) (Θ₂:=[E]) (P.m A B) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A B) C) (u7 P A B C)) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A (P.tens B C)) E) (u7 P A (P.tens B C) E)) (y9 P (P.id A) (u7 P B C E)))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1 h2
 rw[←h1,←h2,o6]
 have h3:=P.cutSingleOut_assoc_seq (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) (P.m B C) (P.m A (P.tens B C)) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A (P.tens B C)) E) (u7 P A (P.tens B C) E)) (y9 P (P.id A) (u7 P B C E)))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h3
 rw[h3,←m6 P (P.m A (P.tens B C)) _ _,o6,
  m7 P (P.m (P.tens B C) E) _ _,v7,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.tens (P.tens B C) E])]
 have h4:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) (P.m (P.tens B C) E) (u7 P B C E) (P.m A (P.tens B (P.tens C E)))
 have h5:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[E]) (Θ₁:=[A]) (Θ₂:=[]) (P.m B C) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens B C) E) (u7 P B C E)) (P.m A (P.tens B (P.tens C E)))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h4 h5
 rw[←h4,←h5,o6]
 have h6:=P.cutSingleOut_assoc_seq (S₁:=[B]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) (P.m C E) (P.m B (P.tens C E)) (P.m A (P.tens B (P.tens C E)))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h6
 rw[h6]
 rw[←s0 P (P.m (P.tens (P.tens A B) C) E) _ _,
  ←m6 P (P.m (P.tens A B) C) _ _,
  o6,
  m7 P (P.m C E) _ _]
 have hpar:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) (P.m A B) (P.m C E) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens A B) (P.tens C E)) (u7 P A B (P.tens C E)))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[←hpar,o6]
lemma te (A B:P.Ob) :
  x1 P (u7 P A P.unitT B) (y9 P (P.id A) (s9 P B)) =
   y9 P (x4 P A) (P.id B):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[]) (Γ₂:=[B])
 apply n5 P (Γ₁:=[A]) (Γ₂:=[B])
 dsimp only[x1]
 rw[←s0 P (P.m (P.tens A P.unitT) B) _ _,←m6 P (P.m A P.unitT) _ _,
  o6,m7 P (P.m P.unitT B) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.tens P.unitT B])]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) (P.m P.unitT B) (s9 P B) (P.m A B)
 have h2:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[B]) (Θ₁:=[A]) (Θ₂:=[]) P.uT (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m P.unitT B) (s9 P B)) (P.m A B)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1 h2
 rw[←h1,←h2]
 dsimp only[s9]
 rw[P.m_packTens_cancel]
 have huB:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[B]) (P.id B)
 simp only[eq_mpr_eq_cast,cast_eq] at huB
 rw[huB,P.cutSingleOut_id_left (S₁:=[A]) (S₂:=[])]
 rw[v7,P.cutSingleOut_id_left (S₁:=[A]) (S₂:=[])]
 have h3:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[B]) (P.m A P.unitT) (x4 P A) (P.m A B)
 have h4:=P.cutSingleOut_assoc_seq (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[B]) P.uT (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A P.unitT) (x4 P A)) (P.m A B)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h3 h4
 rw[←h3,←h4]
 dsimp only[x4]
 rw[P.m_packTens_cancel]
 have huA:=P.uT_insertUnitT_cancel (Γ₁:=[A]) (Γ₂:=[]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at huA
 rw[huA,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[B])]
lemma o7 (A B C:P.Ob) :
  P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (P.w B C) =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=[C]) (P.w (P.par A B) C) (P.w A B):=by
 dsimp only[x7];rw[P.w_packPar_cancel,P.w_packPar_cancel]
lemma e2 (A B C:P.Ob) :
  P.cutSingleIn (Δ₁:=[]) (Δ₂:=[C]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (q3 P A B C) (P.w (P.par A B) C)) (P.w A B) =
   P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A (P.par B C)) (P.w B C):=by
 dsimp only[q3];rw[P.w_packPar_cancel,P.w_packPar_cancel]
lemma ts (A B C:P.Ob) :
  x1 P (x7 P A B C) (q3 P A B C)=P.id (P.par (P.par A B) C):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[C])
 dsimp only[x1]
 rw[z5 P (x7 P A B C) (q3 P A B C),
  r2 P (x7 P A B C) _ _,l8 P (x7 P A B C) _ _,e2,
  ←l9 P (x7 P A B C) _ _,o7]
 have hl:=P.cutSingleIn_id_left (P.w (P.par A B) C)
 simp only[eq_mpr_eq_cast,cast_eq] at hl
 rw[hl]
lemma wp (A B C:P.Ob) :
  x1 P (q3 P A B C) (x7 P A B C)=P.id (P.par A (P.par B C)):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[A]) (Δ₂:=[])
 dsimp only[x1]
 rw[z5 P (q3 P A B C) (x7 P A B C),
  r2 P (q3 P A B C) _ _,l9 P (q3 P A B C) _ _,o7,
  ←l8 P (q3 P A B C) _ _,e2]
 have hl:=P.cutSingleIn_id_left (P.w A (P.par B C))
 simp only[eq_mpr_eq_cast,cast_eq] at hl
 rw[hl]
lemma tr {A A' B B' C C':P.Ob}
  (f:P.Poly [A] [A']) (g:P.Poly [B] [B']) (h:P.Poly [C] [C']) :
  x1 P (y5 P (y5 P f g) h) (x7 P A' B' C') =
   x1 P (x7 P A B C) (y5 P f (y5 P g h)):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[A']) (Δ₂:=[])
 dsimp only[x1]
 rw[z5 P (y5 P (y5 P f g) h) _,
  z5 P (x7 P A B C) _]
 rw[r2 P (y5 P (y5 P f g) h) _ _,l9 P (y5 P (y5 P f g) h) _ _,
  o7,←l8 P (y5 P (y5 P f g) h) _ _,u8]
 have h1:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[C']) (Θ₁:=[]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[P.par A B]) (Δ₂:=[]) (P.w (P.par A B) C) h) (y5 P f g) (P.w A' B')
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[h1,u8]
 have h2:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[C']) (Θ₁:=[]) (Θ₂:=[B']) (P.cutSingleIn (Δ₁:=[P.par A B]) (Δ₂:=[]) (P.w (P.par A B) C) h) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A B) g) f
 have h3:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[C']) (Θ₁:=[A]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[P.par A B]) (Δ₂:=[]) (P.w (P.par A B) C) h) (P.w A B) g
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h2 h3
 rw[←h2,←h3]
 have hpar1:=P.cutSingleIn_assoc_par (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[]) (P.w (P.par A B) C) (P.w A B) h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar1
 rw[←hpar1]
 rw[r2 P (x7 P A B C) _ _,u8,
  ←l7 P (x7 P A B C) _ f,←m8 P (x7 P A B C) _ (y5 P g h)]
 have h4:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (y5 P g h) (P.w B' C')
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h4
 have hpar3:=P.cutSingleIn_assoc_par (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[]) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (y5 P g h)) f (P.w B' C')
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar3
 rw[hpar3,h4,u8]
 have h6:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[C']) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (P.cutSingleIn (Δ₁:=[B]) (Δ₂:=[]) (P.w B C) h) g
 have h7:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[B]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (P.w B C) h
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h6 h7
 rw[←h6,←h7,o7]
lemma us (A:P.Ob) :
  x1 P (p9 P A) (g4 P A)=P.id (P.par P.unitP A):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply xx P (Δ₁:=[]) (Δ₂:=[A])
 dsimp only[x1,p9,g4]
 rw[z5 P _ _,r2 P _ _ (P.w P.unitP A),P.w_packPar_cancel,
  zp P _ _ P.uP]
 have hu:=P.uP_insertUnitP_cancel (Δ₁:=[]) (Δ₂:=[A]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 rw[hu,P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[])]
 have hl:=P.cutSingleIn_id_left (P.w P.unitP A)
 simp only[eq_mpr_eq_cast,cast_eq] at hl
 rw[hl]
lemma yz (A:P.Ob) :
  x1 P (g4 P A) (p9 P A)=P.id A:=by
 dsimp only[x1,g4,p9]
 rw[z5 P _ _,←zp P _ _ P.uP,P.w_packPar_cancel]
 have hu:=P.uP_insertUnitP_cancel (Δ₁:=[]) (Δ₂:=[A]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 exact hu
lemma ur {A B:P.Ob} (f:P.Poly [A] [B]) :
  x1 P (y5 P (P.id P.unitP) f) (p9 P B)=x1 P (p9 P A) f:=by
 dsimp only[x1,p9]
 rw[z5 P (y5 P (P.id P.unitP) f) _,
  z5 P _ f,
  ←zp P (y5 P (P.id P.unitP) f) _ P.uP,u8,
  P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[B])]
 have hpar:=P.cutSingleIn_assoc_par (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[]) (P.w P.unitP A) P.uP f
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 exact hpar.symm
lemma vh (A:P.Ob) :
  x1 P (w1 P A) (x2 P A)=P.id (P.par A P.unitP):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply xx P (Δ₁:=[A]) (Δ₂:=[])
 dsimp only[x1,w1,x2]
 rw[z5 P _ _,r2 P _ _ (P.w A P.unitP),P.w_packPar_cancel,
  zo P _ _ P.uP]
 have hu:=P.uP_insertUnitP_cancel (Δ₁:=[A]) (Δ₂:=[]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 rw[hu,P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[])]
 have hl:=P.cutSingleIn_id_left (P.w A P.unitP)
 simp only[eq_mpr_eq_cast,cast_eq] at hl
 rw[hl]
lemma r6 (A:P.Ob) :
  x1 P (x2 P A) (w1 P A)=P.id A:=by
 dsimp only[x1,x2,w1]
 rw[z5 P _ _,←zo P _ _ P.uP,P.w_packPar_cancel]
 have hu:=P.uP_insertUnitP_cancel (Δ₁:=[A]) (Δ₂:=[]) (P.id A)
 simp only[eq_mpr_eq_cast,cast_eq] at hu
 exact hu
lemma vg {A B:P.Ob} (f:P.Poly [A] [B]) :
  x1 P (y5 P f (P.id P.unitP)) (w1 P B)=x1 P (w1 P A) f:=by
 dsimp only[x1,w1]
 rw[z5 P (y5 P f (P.id P.unitP)) _,
  z5 P _ f,
  ←zo P (y5 P f (P.id P.unitP)) _ P.uP,u8,
  P.cutSingleIn_id_right (Δ₁:=[A]) (Δ₂:=[])]
 have hpar:=P.cutSingleIn_assoc_par (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[]) (P.w A P.unitP) f P.uP
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 exact hpar
lemma td (A B C E:P.Ob) :
  x1 P (y5 P (x7 P A B C) (P.id E))
   (x1 P (x7 P A (P.par B C) E) (y5 P (P.id A) (x7 P B C E))) =
   x1 P (x7 P (P.par A B) C E) (x7 P A B (P.par C E)):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[A]) (Δ₂:=[])
 apply v2 P (Δ₁:=[A,B]) (Δ₂:=[])
 dsimp only[x1]
 rw[z5 P (y5 P (x7 P A B C) (P.id E)) _,
  z5 P (x7 P A (P.par B C) E) _,
  z5 P (x7 P (P.par A B) C E) _]
 rw[r2 P _ _ (P.w A (P.par B (P.par C E))),
  l9 P _ _ (P.w B (P.par C E)),xv P _ _ (P.w C E),
  r2 P (x7 P A (P.par B C) E) _ _,
  u8,P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[P.par B (P.par C E)])]
 have h1:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A (P.par B C) E) (P.w A (P.par (P.par B C) E))) (x7 P B C E) (P.w B (P.par C E))
 have h2:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[B]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A (P.par B C) E) (P.w A (P.par (P.par B C) E))) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P B C E) (P.w B (P.par C E))) (P.w C E)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1 h2
 rw[←m8 P (x7 P A (P.par B C) E) (P.w A (P.par (P.par B C) E)) (x7 P B C E),h1,h2,o7]
 have h3:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A (P.par B C) E) (P.w A (P.par (P.par B C) E))) (P.w (P.par B C) E) (P.w B C)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h3
 rw[←h3,o7]
 have h3b:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[E]) (y5 P (x7 P A B C) (P.id E)) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[E]) (P.w (P.par A (P.par B C)) E) (P.w A (P.par B C))) (P.w B C)
 have h3c:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) (y5 P (x7 P A B C) (P.id E)) (P.w (P.par A (P.par B C)) E) (P.w A (P.par B C))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h3b h3c
 rw[←h3b,←h3c,
  u8,P.cutSingleIn_id_right (Δ₁:=[P.par (P.par A B) C]) (Δ₂:=[])]
 have h4:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[E]) (Θ₁:=[]) (Θ₂:=[]) (P.w (P.par (P.par A B) C) E) (x7 P A B C) (P.w A (P.par B C))
 have h5:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[E]) (Θ₁:=[A]) (Θ₂:=[]) (P.w (P.par (P.par A B) C) E) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (P.w B C)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h4 h5
 rw[h4,h5,o7]
 have h6:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[E]) (Θ₁:=[]) (Θ₂:=[C]) (P.w (P.par (P.par A B) C) E) (P.w (P.par A B) C) (P.w A B)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h6
 rw[←h6]
 rw[r2 P (x7 P (P.par A B) C E) _ _,
  l9 P (x7 P (P.par A B) C E) _ _,
  xv P (x7 P (P.par A B) C E) _ _,
  o7,
  ←xv P (x7 P (P.par A B) C E) _ (P.w C E),
  ←l8 P (x7 P (P.par A B) C E) _ (P.w A B)]
 have hpar:=P.cutSingleIn_assoc_par (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P (P.par A B) C E) (P.w (P.par A B) (P.par C E))) (P.w A B) (P.w C E)
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[hpar,o7]
lemma tc (A B:P.Ob) :
  x1 P (x7 P A P.unitP B) (y5 P (P.id A) (p9 P B)) =
   y5 P (w1 P A) (P.id B):=by
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[z5 P (x7 P A P.unitP B) _,
  r2 P (x7 P A P.unitP B) _ _,u8,
  P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[B])]
 dsimp only[p9,w1]
 rw[←m8 P (x7 P A P.unitP B) (P.w A (P.par P.unitP B)) _]
 have h1:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[B]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A P.unitP B) (P.w A (P.par P.unitP B))) (P.w P.unitP B) P.uP
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←h1,o7]
 rw[u8,P.cutSingleIn_id_right (Δ₁:=[P.par A P.unitP]) (Δ₂:=[])]
 have h2:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[B]) (Θ₁:=[A]) (Θ₂:=[]) (P.w (P.par A P.unitP) B) (P.w A P.unitP) P.uP
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h2
 rw[h2]
lemma u0 {A B Z₁ Z₂:P.Ob}
  (f:P.Poly [A] [B]) (g:P.Poly [B] [Z₁,Z₂]) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) f g=P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g:=by
 have h1:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[]) f (P.id B) g
 have hr:=P.cutSingleOut_id_right f
 have hl:=P.cutSingleIn_id_left g
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at h1 hr hl
 rw[hr,hl] at h1
 exact h1.symm
lemma o3 (A B C:P.Ob) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par B C))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x9 P A B C) (P.w (P.tens A B) C)) =
   P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w B C) (P.m A B):=by
 rw[←P.cutSingleOut_cutSingleIn,e8]
lemma o4 (A B C:P.Ob) :
  P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par A B) C)
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (w3 P A B C) (P.w A (P.tens B C))) =
   P.cutR (Δ₁:=[A]) (S₂:=[C]) (P.w A B) (P.m B C):=by
 rw[←P.cutSingleOut_cutSingleIn,e9]
lemma e3 {A B X Z:P.Ob}
  (f:P.Poly [B] [X]) (h:P.Poly [A,X] [Z]) :
  P.cutL (S₁:=[A]) (Δ₂:=[]) f h=P.cutSingleOut (S₁:=[A]) (S₂:=[]) f h:=by
 have h0:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[]) (S₁':=[A]) f (P.id X) h
 have hr:=P.cutSingleOut_id_right f
 have hl:=P.cutL_id_left (S₁:=[A]) h
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hr hl
 rw[hr,hl] at h0
 exact h0
lemma wo {A X Z:P.Ob}
  (f:P.Poly [] [X]) (h:P.Poly [A,X] [Z]) :
  P.cutL (S₁:=[A]) (Δ₂:=[]) f h=P.cutSingleOut (S₁:=[A]) (S₂:=[]) f h:=by
 have h0:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[]) (S₁':=[A]) f (P.id X) h
 have hr:=P.cutSingleOut_id_right f
 have hl:=P.cutL_id_left (S₁:=[A]) h
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hr hl
 rw[hr,hl] at h0
 exact h0
lemma zn {A B C X Z:P.Ob}
  (f:P.Poly [B,C] [X]) (h:P.Poly [A,X] [Z]) :
  P.cutL (S₁:=[A]) (Δ₂:=[]) f h=P.cutSingleOut (S₁:=[A]) (S₂:=[]) f h:=by
 have h0:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[]) (S₁':=[A]) f (P.id X) h
 have hr:=P.cutSingleOut_id_right f
 have hl:=P.cutL_id_left (S₁:=[A]) h
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hr hl
 rw[hr,hl] at h0
 exact h0
lemma zm {U A X B:P.Ob}
  (f:P.Poly [U] [A,X]) (h:P.Poly [X] [B]) :
  P.cutR (Δ₁:=[A]) (S₂:=[]) f h=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h:=by
 have h0:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutR_id_right (Δ₁:=[A]) f
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hl hr
 rw[hl,hr] at h0
 exact h0
lemma wn {U V A X B:P.Ob}
  (f:P.Poly [U,V] [A,X]) (h:P.Poly [X] [B]) :
  P.cutR (Δ₁:=[A]) (S₂:=[]) f h=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h:=by
 have h0:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutR_id_right (Δ₁:=[A]) f
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hl hr
 rw[hl,hr] at h0
 exact h0
lemma wm {U A X:P.Ob}
  (f:P.Poly [U] [A,X]) (h:P.Poly [X] []) :
  P.cutR (Δ₁:=[A]) (S₂:=[]) f h=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h:=by
 have h0:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutR_id_right (Δ₁:=[A]) f
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hl hr
 rw[hl,hr] at h0
 exact h0
lemma wl {U V A X:P.Ob}
  (f:P.Poly [U,V] [A,X]) (h:P.Poly [X] []) :
  P.cutR (Δ₁:=[A]) (S₂:=[]) f h=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h:=by
 have h0:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutR_id_right (Δ₁:=[A]) f
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hl hr
 rw[hl,hr] at h0
 exact h0
lemma zl {U A X B C:P.Ob}
  (f:P.Poly [U] [A,X]) (h:P.Poly [X] [B,C]) :
  P.cutR (Δ₁:=[A]) (S₂:=[]) f h=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h:=by
 have h0:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutR_id_right (Δ₁:=[A]) f
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hl hr
 rw[hl,hr] at h0
 exact h0
lemma wk {U V A X B C:P.Ob}
  (f:P.Poly [U,V] [A,X]) (h:P.Poly [X] [B,C]) :
  P.cutR (Δ₁:=[A]) (S₂:=[]) f h=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h:=by
 have h0:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[]) f (P.id X) h
 have hl:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h
 have hr:=P.cutR_id_right (Δ₁:=[A]) f
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h0 hl hr
 rw[hl,hr] at h0
 exact h0
lemma vf {A A' B:P.Ob} {Γ₂ Δ₂ Psi:List P.Ob}
  (f:P.Poly [A] [A']) (g:P.Poly Γ₂ (B :: Δ₂)) (h:P.Poly [A',B] Psi) :
  P.cutL (S₁:=[A]) g (P.cutSingleOut (S₁:=[]) (S₂:=[B]) f h) =
   P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) f (P.cutL (S₁:=[A']) g h):=by
 have hpar:=P.cutL_cutR_par (Γ₁:=[A]) (Δ₁:=[]) (X:=A') (Γ₂:=Γ₂) (Y:=B) (Δ₂:=Δ₂) (S:=[]) f g h
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hpar
 rw[t0,t0] at hpar
 exact hpar
lemma ve {A' B:P.Ob} {Γ₂ Δ₂ Psi:List P.Ob}
  (f:P.Poly [] [A']) (g:P.Poly Γ₂ (B :: Δ₂)) (h:P.Poly [A',B] Psi) :
  P.cutL (S₁:=[]) g (P.cutSingleOut (S₁:=[]) (S₂:=[B]) f h) =
   P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) f (P.cutL (S₁:=[A']) g h):=by
 have hpar:=P.cutL_cutR_par (Γ₁:=[]) (Δ₁:=[]) (X:=A') (Γ₂:=Γ₂) (Y:=B) (Δ₂:=Δ₂) (S:=[]) f g h
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hpar
 rw[t0,t0] at hpar
 exact hpar
lemma vd {A B X Y:P.Ob} {Γ₂ Δ₂ Psi:List P.Ob}
  (f:P.Poly [A,B] [X]) (g:P.Poly Γ₂ (Y :: Δ₂)) (h:P.Poly [X,Y] Psi) :
  P.cutL (S₁:=[A,B]) g (P.cutSingleOut (S₁:=[]) (S₂:=[Y]) f h) =
   P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) f (P.cutL (S₁:=[X]) g h):=by
 have hpar:=P.cutL_cutR_par (Γ₁:=[A,B]) (Δ₁:=[]) (X:=X) (Γ₂:=Γ₂) (Y:=Y) (Δ₂:=Δ₂) (S:=[]) f g h
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hpar
 rw[t0,t0] at hpar
 exact hpar
lemma wj {U Δ₁X X Y C Z:P.Ob}
  (f:P.Poly [U] [Δ₁X,X]) (g:P.Poly [C] [Y]) (h:P.Poly [X,Y] [Z]) :
  P.cutSingleOut (S₁:=[U]) (S₂:=[]) g (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h) =
   P.cutR (Δ₁:=[Δ₁X]) (S₂:=[C]) f (P.cutSingleOut (S₁:=[X]) (S₂:=[]) g h):=by
 have hpar:=P.cutL_cutR_par (Γ₁:=[U]) (Δ₁:=[Δ₁X]) (X:=X) (Γ₂:=[C]) (Y:=Y) (Δ₂:=[]) (S:=[]) f g h
 have h1:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[]) (S₁':=[U]) g (P.id Y) (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h)
 have hrg:=P.cutSingleOut_id_right g
 have hlg1:=P.cutL_id_left (S₁:=[U]) (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar h1 hrg hlg1
 rw[hrg,hlg1] at h1
 rw[e3] at hpar
 rw[←h1,hpar]
lemma wi {U Δ₁X X Y Z:P.Ob}
  (f:P.Poly [U] [Δ₁X,X]) (g:P.Poly [] [Y]) (h:P.Poly [X,Y] [Z]) :
  P.cutSingleOut (S₁:=[U]) (S₂:=[]) g (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h) =
   P.cutR (Δ₁:=[Δ₁X]) (S₂:=[]) f (P.cutSingleOut (S₁:=[X]) (S₂:=[]) g h):=by
 have hpar:=P.cutL_cutR_par (Γ₁:=[U]) (Δ₁:=[Δ₁X]) (X:=X) (Γ₂:=[]) (Y:=Y) (Δ₂:=[]) (S:=[]) f g h
 have h1:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[]) (S₁':=[U]) g (P.id Y) (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h)
 have hrg:=P.cutSingleOut_id_right g
 have hlg1:=P.cutL_id_left (S₁:=[U]) (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar h1 hrg hlg1
 rw[hrg,hlg1] at h1
 rw[wo] at hpar
 rw[←h1,hpar]
lemma wh {U Δ₁X X Y C D Z:P.Ob}
  (f:P.Poly [U] [Δ₁X,X]) (g:P.Poly [C,D] [Y]) (h:P.Poly [X,Y] [Z]) :
  P.cutSingleOut (S₁:=[U]) (S₂:=[]) g (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h) =
   P.cutR (Δ₁:=[Δ₁X]) (S₂:=[C,D]) f (P.cutSingleOut (S₁:=[X]) (S₂:=[]) g h):=by
 have hpar:=P.cutL_cutR_par (Γ₁:=[U]) (Δ₁:=[Δ₁X]) (X:=X) (Γ₂:=[C,D]) (Y:=Y) (Δ₂:=[]) (S:=[]) f g h
 have h1:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[]) (S₁':=[U]) g (P.id Y) (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h)
 have hrg:=P.cutSingleOut_id_right g
 have hlg1:=P.cutL_id_left (S₁:=[U]) (P.cutR (Δ₁:=[Δ₁X]) (S₂:=[Y]) f h)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar h1 hrg hlg1
 rw[hrg,hlg1] at h1
 rw[zn] at hpar
 rw[←h1,hpar]
lemma vu {U A X Y Z W:P.Ob}
  (f:P.Poly [U] [X,Y]) (g:P.Poly [A,X] [Z]) (h:P.Poly [Y] [W]) :
  P.cutSingleIn (Δ₁:=[Z]) (Δ₂:=[]) (P.cutL (S₁:=[A]) (Δ₂:=[Y]) f g) h =
   P.cutL (S₁:=[A]) (Δ₂:=[W]) (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) f h) g:=by
 have hseq:=P.cutL_cutR_seq (Γ:=[U]) (X:=X) (Δ:=[]) (Y:=Y) (S₁:=[A]) (Psi₁:=[Z]) (S₂:=[]) (Psi₂:=[W]) f g h
 simp only[nil_append,eq_mpr_eq_cast] at hseq
 rw[wn,zm] at hseq
 exact hseq
lemma vt {U A X Y Z:P.Ob}
  (f:P.Poly [U] [X,Y]) (g:P.Poly [A,X] [Z]) (h:P.Poly [Y] []) :
  P.cutSingleIn (Δ₁:=[Z]) (Δ₂:=[]) (P.cutL (S₁:=[A]) (Δ₂:=[Y]) f g) h =
   P.cutL (S₁:=[A]) (Δ₂:=[]) (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) f h) g:=by
 have hseq:=P.cutL_cutR_seq (Γ:=[U]) (X:=X) (Δ:=[]) (Y:=Y) (S₁:=[A]) (Psi₁:=[Z]) (S₂:=[]) (Psi₂:=[]) f g h
 simp only[nil_append,eq_mpr_eq_cast] at hseq
 rw[wl,wm] at hseq
 exact hseq
lemma vs {U A X Y Z W₁ W₂:P.Ob}
  (f:P.Poly [U] [X,Y]) (g:P.Poly [A,X] [Z]) (h:P.Poly [Y] [W₁,W₂]) :
  P.cutSingleIn (Δ₁:=[Z]) (Δ₂:=[]) (P.cutL (S₁:=[A]) (Δ₂:=[Y]) f g) h =
   P.cutL (S₁:=[A]) (Δ₂:=[W₁,W₂]) (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) f h) g:=by
 have hseq:=P.cutL_cutR_seq (Γ:=[U]) (X:=X) (Δ:=[]) (Y:=Y) (S₁:=[A]) (Psi₁:=[Z]) (S₂:=[]) (Psi₂:=[W₁,W₂]) f g h
 simp only[nil_append,eq_mpr_eq_cast] at hseq
 rw[wk,zl] at hseq
 exact hseq
lemma vc {Γ S₂ Psi₂:List P.Ob} {X Y:P.Ob}
  (f:P.Poly Γ [X,Y]) (g:P.Poly [X] []) (h:P.Poly (Y :: S₂) Psi₂) :
  P.cutR (Δ₁:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[Y]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=Psi₂) (P.cutR (Δ₁:=[X]) f h) g:=by
 have hseq:=P.cutL_cutR_seq (Γ:=Γ) (X:=X) (Δ:=[]) (Y:=Y) (S₁:=[]) (Psi₁:=[]) (S₂:=S₂) (Psi₂:=Psi₂) f g h
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hseq
 rw[s4,s4] at hseq
 exact hseq
lemma vb {Γ S₂ Psi₂:List P.Ob} {X Y Z:P.Ob}
  (f:P.Poly Γ [X,Y]) (g:P.Poly [X] [Z]) (h:P.Poly (Y :: S₂) Psi₂) :
  P.cutR (Δ₁:=[Z]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[Y]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=Psi₂) (P.cutR (Δ₁:=[X]) f h) g:=by
 have hseq:=P.cutL_cutR_seq (Γ:=Γ) (X:=X) (Δ:=[]) (Y:=Y) (S₁:=[]) (Psi₁:=[Z]) (S₂:=S₂) (Psi₂:=Psi₂) f g h
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hseq
 rw[s4,s4] at hseq
 exact hseq
lemma va {Γ S₂ Psi₂:List P.Ob} {X Y Z₁ Z₂:P.Ob}
  (f:P.Poly Γ [X,Y]) (g:P.Poly [X] [Z₁,Z₂]) (h:P.Poly (Y :: S₂) Psi₂) :
  P.cutR (Δ₁:=[Z₁,Z₂]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[Y]) f g) h =
   P.cutSingleIn (Δ₁:=[]) (Δ₂:=Psi₂) (P.cutR (Δ₁:=[X]) f h) g:=by
 have hseq:=P.cutL_cutR_seq (Γ:=Γ) (X:=X) (Δ:=[]) (Y:=Y) (S₁:=[]) (Psi₁:=[Z₁,Z₂]) (S₂:=S₂) (Psi₂:=Psi₂) f g h
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hseq
 rw[s4,s4] at hseq
 exact hseq
lemma tb {A A' B B' C C':P.Ob}
  (f:P.Poly [A] [A']) (g:P.Poly [B] [B']) (h:P.Poly [C] [C']) :
  x1 P (y9 P f (y5 P g h)) (x9 P A' B' C') =
   x1 P (x9 P A B C) (y5 P (y9 P f g) h):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m A (P.par B C)) _ _,v7,
  m5 P f _ _,l6 P (y5 P g h) _ _,
  P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,e8]
 have hcl:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[C']) (S₁':=[A']) (y5 P g h) (P.w B' C') (P.m A' B')
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hcl
 rw[←hcl,u0 P (y5 P g h) (P.w B' C'),u8]
 rw[←vf P f _ (P.m A' B')]
 have hca:=P.cutL_assoc (S₁:=[]) (S₁':=[A]) (Δ₂:=[C']) (Δ₂':=[]) (P.cutSingleIn (Δ₁:=[B]) (Δ₂:=[]) (P.w B C) h) g (P.cutSingleOut (S₁:=[]) (S₂:=[B']) f (P.m A' B'))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hca
 rw[s4,e3] at hca
 rw[hca]
 rw[P.cutSingleOut_cutSingleIn,z5 P (x9 P A B C) _,
  r2 P (x9 P A B C) _ (P.w (P.tens A' B') C'),u8,
  ←l7 P (x9 P A B C) _ (y9 P f g),
  ←m8 P (x9 P A B C) _ h,
  ←P.cutSingleOut_cutSingleIn (P.m A (P.par B C)) _ (y9 P f g),
  ←P.cutSingleOut_cutSingleIn (P.m A (P.par B C)) _ h,
  o3]
 rw[vu P (P.w B C) (P.m A B) h]
 have hcr:=P.cutL_cutSingleIn_right (S₁:=[A]) (Δ₂:=[C']) (P.cutSingleIn (Δ₁:=[B]) (Δ₂:=[]) (P.w B C) h) (P.m A B) (y9 P f g)
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr,v7]
 have hpar:=P.cutSingleOut_assoc_par (S₁:=[]) (S₂:=[]) (S₃:=[]) f g (P.m A' B')
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hpar
 rw[hpar]
lemma ta {A A' B B' C C':P.Ob}
  (f:P.Poly [A] [A']) (g:P.Poly [B] [B']) (h:P.Poly [C] [C']) :
  x1 P (y9 P (y5 P f g) h) (w3 P A' B' C') =
   x1 P (w3 P A B C) (y5 P f (y9 P g h)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m (P.par A B) C) _ _,v7,
  m5 P (y5 P f g) _ _,l6 P h _ _,
  P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,e9]
 rw[wj P (P.w A' B') h (P.m B' C')]
 have hcr:=P.cutR_cutSingleOut_left (Δ₁:=[A']) (S₂':=[C]) (y5 P f g) (P.w A' B') (P.cutSingleOut (S₁:=[B']) (S₂:=[]) h (P.m B' C'))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr,u0 P (y5 P f g) (P.w A' B'),u8]
 rw[vb P (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A B) g) f _]
 have hra:=P.cutR_assoc (Δ₁:=[A]) (Δ₁':=[]) (S₂:=[]) (S₂':=[C]) (P.w A B) g (P.cutSingleOut (S₁:=[B']) (S₂:=[]) h (P.m B' C'))
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hra
 rw[zm,t0] at hra
 rw[hra]
 rw[P.cutSingleOut_cutSingleIn,z5 P (w3 P A B C) _,
  r2 P (w3 P A B C) _ (P.w A' (P.tens B' C')),u8,
  ←l7 P (w3 P A B C) _ f,
  ←m8 P (w3 P A B C) _ (y9 P g h),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A B) C) _ f,
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A B) C) _ (y9 P g h),
  o4]
 have hri:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[C]) (P.w A B) (P.m B C) (y9 P g h)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hri
 rw[←hri,v7]
lemma ua (B C:P.Ob) :
  x1 P (x9 P P.unitT B C) (y5 P (s9 P B) (P.id C)) =
   s9 P (P.par B C):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply n5 P (Γ₁:=[]) (Γ₂:=[P.par B C])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (x9 P P.unitT B C) _,
  r2 P (x9 P P.unitT B C) _ (P.w B C),u8,
  P.cutSingleIn_id_right (Δ₁:=[P.tens P.unitT B]) (Δ₂:=[]),
  ←l7 P (x9 P P.unitT B C) _ (s9 P B),
  ←P.cutSingleOut_cutSingleIn (P.m P.unitT (P.par B C)) _ (s9 P B),
  o3]
 have hcr:=P.cutL_cutSingleIn_right (S₁:=[P.unitT]) (Δ₂:=[C]) (P.w B C) (P.m P.unitT B) (s9 P B)
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr]
 dsimp only[s9]
 rw[P.m_packTens_cancel,P.m_packTens_cancel,←ve P P.uT (P.w B C) _]
 have huB:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[B]) (P.id B)
 have huBC:=P.uT_insertUnitT_cancel (Γ₁:=[]) (Γ₂:=[P.par B C]) (P.id (P.par B C))
 simp only[eq_mpr_eq_cast,cast_eq] at huB huBC
 rw[huB,P.cutL_id_right,huBC]
 have hl:=P.cutSingleIn_id_left (P.w B C)
 simp only[eq_mpr_eq_cast,cast_eq] at hl
 exact hl.symm
lemma tz (A B:P.Ob) :
  x1 P (w3 P A B P.unitT) (y5 P (P.id A) (x4 P B)) =
   x4 P (P.par A B):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply n5 P (Γ₁:=[P.par A B]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (w3 P A B P.unitT) _,
  r2 P (w3 P A B P.unitT) _ (P.w A B),u8,
  P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[B]),
  ←m8 P (w3 P A B P.unitT) _ (x4 P B),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A B) P.unitT) _ (x4 P B),
  o4]
 have hri:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[P.unitT]) (P.w A B) (P.m B P.unitT) (x4 P B)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hri
 rw[←hri]
 dsimp only[x4]
 rw[P.m_packTens_cancel,P.m_packTens_cancel,wi P (P.w A B) P.uT _]
 have huB:=P.uT_insertUnitT_cancel (Γ₁:=[B]) (Γ₂:=[]) (P.id B)
 have huAB:=P.uT_insertUnitT_cancel (Γ₁:=[P.par A B]) (Γ₂:=[]) (P.id (P.par A B))
 have hrr:=P.cutR_id_right (Δ₁:=[A]) (P.w A B)
 have hl:=P.cutSingleIn_id_left (P.w A B)
 simp only[eq_mpr_eq_cast,cast_eq] at huB huAB hrr hl
 rw[huB,hrr,huAB,hl]
lemma ty (A B:P.Ob) :
  x1 P (x9 P A B P.unitP) (w1 P (P.tens A B)) =
   y9 P (P.id A) (w1 P B):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 dsimp only[x1,w1]
 rw[z5 P (x9 P A B P.unitP) _,
  ←zo P (x9 P A B P.unitP) _ P.uP,
  ←P.cutSingleOut_cutSingleIn (P.m A (P.par B P.unitP)) _ P.uP,
  o3,vt P (P.w B P.unitP) (P.m A B) P.uP,
  e3,v7,P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.par B P.unitP])]
lemma tx (B C:P.Ob) :
  x1 P (w3 P P.unitP B C) (p9 P (P.tens B C)) =
   y9 P (p9 P B) (P.id C):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 dsimp only[x1,p9]
 rw[z5 P (w3 P P.unitP B C) _,
  ←zp P (w3 P P.unitP B C) _ P.uP,
  ←P.cutSingleOut_cutSingleIn (P.m (P.par P.unitP B) C) _ P.uP,
  o4,←vc P (P.w P.unitP B) P.uP (P.m B C),
  t0,v7,P.cutSingleOut_id_left (S₁:=[B]) (S₂:=[])]
lemma uh (A B C E:P.Ob) :
  x1 P (u7 P A B (P.par C E))
   (x1 P (y9 P (P.id A) (x9 P B C E)) (x9 P A (P.tens B C) E)) =
   x1 P (x9 P (P.tens A B) C E) (y5 P (u7 P A B C) (P.id E)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[]) (Γ₂:=[P.par C E])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m (P.tens A B) (P.par C E)) _ _,←m6 P (P.m A B) _ _,
  o6,m7 P (P.m B (P.par C E)) _ _,
  ←s0 P (P.m A (P.tens B (P.par C E))) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.tens B (P.par C E)]),
  l6 P (x9 P B C E) _ _]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) (P.m B (P.par C E)) (x9 P B C E) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par (P.tens B C) E)) (x9 P A (P.tens B C) E))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←h1,P.cutSingleOut_cutSingleIn,e8]
 have hcl:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[E]) (S₁':=[A]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m B (P.par C E)) (x9 P B C E)) (P.w (P.tens B C) E) (P.m A (P.tens B C))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hcl
 rw[←hcl]
 have hceq:P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m B (P.par C E)) (x9 P B C E)) (P.w (P.tens B C) E) =
   P.cutL (S₁:=[B]) (Δ₂:=[E]) (P.w C E) (P.m B C):=by
  have hs:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.m B (P.par C E)) (x9 P B C E) (P.w (P.tens B C) E)
  simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hs
  rw[hs,u0 P (x9 P B C E) (P.w (P.tens B C) E),o3]
 rw[hceq]
 have hca:=P.cutL_assoc (S₁:=[B]) (S₁':=[A]) (Δ₂:=[E]) (Δ₂':=[]) (P.w C E) (P.m B C) (P.m A (P.tens B C))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hca
 rw[zn] at hca
 rw[hca]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (x9 P (P.tens A B) C E) _,
  r2 P (x9 P (P.tens A B) C E) _ (P.w (P.tens A (P.tens B C)) E),u8,
  P.cutSingleIn_id_right (Δ₁:=[P.tens (P.tens A B) C]) (Δ₂:=[]),
  ←l7 P (x9 P (P.tens A B) C E) _ (u7 P A B C),
  ←P.cutSingleOut_cutSingleIn (P.m (P.tens A B) (P.par C E)) _ (u7 P A B C),
  o3]
 have hcr:=P.cutL_cutSingleIn_right (S₁:=[P.tens A B]) (Δ₂:=[E]) (P.w C E) (P.m (P.tens A B) C) (u7 P A B C)
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr,←vd P (P.m A B) (P.w C E) _,o6]
lemma ug (A B C E:P.Ob) :
  x1 P (q2 P (P.par A B) C E)
   (x1 P (y9 P (w3 P A B C) (P.id E))
    (x1 P (w3 P A (P.tens B C) E) (y5 P (P.id A) (u7 P B C E)))) =
   w3 P A B (P.tens C E):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[P.par A B]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m (P.par A B) (P.tens C E)) _ _,←m7 P (P.m C E) _ _,
  e1,m6 P (P.m (P.par A B) C) _ _,
  ←s0 P (P.m (P.tens (P.par A B) C) E) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[P.par A (P.tens B C)]) (S₂:=[]),
  m5 P (w3 P A B C) _ _]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) (P.m (P.par A B) C) (w3 P A B C) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par A (P.tens B C)) E) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (w3 P A (P.tens B C) E) (y5 P (P.id A) (u7 P B C E))))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←h1,P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (w3 P A (P.tens B C) E) _,
  r2 P (w3 P A (P.tens B C) E) _ (P.w A (P.tens B (P.tens C E))),u8,
  P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[P.tens B (P.tens C E)]),
  ←m8 P (w3 P A (P.tens B C) E) _ (u7 P B C E),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A (P.tens B C)) E) _ (u7 P B C E),
  o4]
 have hri:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[E]) (P.w A (P.tens B C)) (P.m (P.tens B C) E) (u7 P B C E)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hri
 rw[←hri]
 have hcr:=P.cutR_cutSingleOut_left (Δ₁:=[A]) (S₂':=[E]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par A B) C) (w3 P A B C)) (P.w A (P.tens B C)) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens B C) E) (u7 P B C E))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr]
 have hceq:P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par A B) C) (w3 P A B C)) (P.w A (P.tens B C)) =
   P.cutR (Δ₁:=[A]) (S₂:=[C]) (P.w A B) (P.m B C):=by
  have hs:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.m (P.par A B) C) (w3 P A B C) (P.w A (P.tens B C))
  simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hs
  rw[hs,u0 P (w3 P A B C) (P.w A (P.tens B C)),o4]
 rw[hceq]
 have hra:=P.cutR_assoc (Δ₁:=[A]) (Δ₁':=[]) (S₂:=[C]) (S₂':=[E]) (P.w A B) (P.m B C) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.tens B C) E) (u7 P B C E))
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hra
 rw[t0] at hra
 rw[hra,o6]
 rw[P.cutSingleOut_cutSingleIn,e9,wh P (P.w A B) (P.m C E) (P.m B (P.tens C E))]
lemma uf (A B C E:P.Ob) :
  x1 P (y9 P (P.id A) (q3 P B C E))
   (x1 P (x9 P A (P.par B C) E) (y5 P (x9 P A B C) (P.id E))) =
   x1 P (x9 P A B (P.par C E)) (q3 P (P.tens A B) C E):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[E])
 dsimp only[x1]
 rw[←s0 P (P.m A (P.par B (P.par C E))) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.par B (P.par C E)]),
  l6 P (q3 P B C E) _ _,
  P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (x9 P A (P.par B C) E) _,
  r2 P (x9 P A (P.par B C) E) _ (P.w (P.par (P.tens A B) C) E),u8,
  P.cutSingleIn_id_right (Δ₁:=[P.tens A (P.par B C)]) (Δ₂:=[]),
  ←l7 P (x9 P A (P.par B C) E) _ (x9 P A B C)]
 have h1:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[E]) (Θ₁:=[]) (Θ₂:=[]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x9 P A (P.par B C) E) (P.w (P.tens A (P.par B C)) E)) (x9 P A B C) (P.w (P.tens A B) C)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←P.cutSingleOut_cutSingleIn (P.m A (P.par (P.par B C) E)) _ (P.w (P.tens A B) C),
  ←P.cutSingleOut_cutSingleIn (P.m A (P.par (P.par B C) E)) _ (x9 P A B C),
  o3]
 have h1b:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[E]) (Θ₁:=[]) (Θ₂:=[]) (P.cutL (S₁:=[A]) (Δ₂:=[E]) (P.w (P.par B C) E) (P.m A (P.par B C))) (x9 P A B C) (P.w (P.tens A B) C)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1b
 rw[h1b]
 have hcr:=P.cutL_cutSingleIn_right (S₁:=[A]) (Δ₂:=[E]) (P.w (P.par B C) E) (P.m A (P.par B C)) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x9 P A B C) (P.w (P.tens A B) C))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr]
 have hceq:P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par B C)) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x9 P A B C) (P.w (P.tens A B) C)) =
   P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w B C) (P.m A B):=o3 P A B C
 rw[hceq]
 have hcl:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[E]) (S₁':=[A]) (q3 P B C E) (P.w (P.par B C) E) (P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w B C) (P.m A B))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hcl
 rw[←hcl,u0 P (q3 P B C E) (P.w (P.par B C) E)]
 have hca:=P.cutL_assoc (S₁:=[]) (S₁':=[A]) (Δ₂:=[E]) (Δ₂':=[C]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (q3 P B C E) (P.w (P.par B C) E)) (P.w B C) (P.m A B)
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hca
 rw[s4] at hca
 rw[←hca,e2]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (x9 P A B (P.par C E)) _,
  r2 P (x9 P A B (P.par C E)) _ (P.w (P.par (P.tens A B) C) E),
  l8 P (x9 P A B (P.par C E)) _ (P.w (P.tens A B) C),
  e2,
  ←l9 P (x9 P A B (P.par C E)) _ (P.w C E),
  ←P.cutSingleOut_cutSingleIn (P.m A (P.par B (P.par C E))) _ (P.w C E),
  o3,vs P (P.w B (P.par C E)) (P.m A B) (P.w C E)]
lemma ue (A B C E:P.Ob) :
  x1 P (y9 P (x7 P A B C) (P.id E))
   (x1 P (w3 P A (P.par B C) E) (y5 P (P.id A) (w3 P B C E))) =
   x1 P (w3 P (P.par A B) C E) (x7 P A B (P.tens C E)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[A]) (Δ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m (P.par (P.par A B) C) E) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[P.par A (P.par B C)]) (S₂:=[]),
  m5 P (x7 P A B C) _ _,
  P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (w3 P A (P.par B C) E) _,
  r2 P (w3 P A (P.par B C) E) _ (P.w A (P.par B (P.tens C E))),u8,
  P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[P.par B (P.tens C E)]),
  ←m8 P (w3 P A (P.par B C) E) _ (w3 P B C E),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A (P.par B C)) E) _ (P.w B (P.tens C E)),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A (P.par B C)) E) _ (w3 P B C E),
  o4]
 have h1:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.cutR (Δ₁:=[A]) (S₂:=[E]) (P.w A (P.par B C)) (P.m (P.par B C) E)) (w3 P B C E) (P.w B (P.tens C E))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[h1]
 have hri:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[E]) (P.w A (P.par B C)) (P.m (P.par B C) E) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (w3 P B C E) (P.w B (P.tens C E)))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hri
 rw[←hri,o4]
 have hcr:=P.cutR_cutSingleOut_left (Δ₁:=[A]) (S₂':=[E]) (x7 P A B C) (P.w A (P.par B C)) (P.cutR (Δ₁:=[B]) (S₂:=[E]) (P.w B C) (P.m C E))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr,u0 P (x7 P A B C) (P.w A (P.par B C))]
 have hra:=P.cutR_assoc (Δ₁:=[A]) (Δ₁':=[B]) (S₂:=[]) (S₂':=[E]) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x7 P A B C) (P.w A (P.par B C))) (P.w B C) (P.m C E)
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hra
 rw[zl] at hra
 rw[←hra,o7]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (w3 P (P.par A B) C E) _,
  r2 P (w3 P (P.par A B) C E) _ (P.w A (P.par B (P.tens C E))),
  l9 P (w3 P (P.par A B) C E) _ (P.w B (P.tens C E)),
  o7,
  ←l8 P (w3 P (P.par A B) C E) _ (P.w A B),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par (P.par A B) C) E) _ (P.w A B),
  o4,←va P (P.w (P.par A B) C) (P.w A B) (P.m C E)]
lemma uq (A B C E:P.Ob) :
  x1 P (w3 P A B (P.par C E))
   (x1 P (y5 P (P.id A) (x9 P B C E)) (q3 P A (P.tens B C) E)) =
   x1 P (x9 P (P.par A B) C E) (y5 P (w3 P A B C) (P.id E)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[E])
 dsimp only[x1]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (w3 P A B (P.par C E)) _,
  z5 P (y5 P (P.id A) (x9 P B C E)) _,
  r2 P (w3 P A B (P.par C E)) _ (P.w (P.par A (P.tens B C)) E),
  l8 P (w3 P A B (P.par C E)) _ (P.w A (P.tens B C)),
  r2 P (y5 P (P.id A) (x9 P B C E)) _ (P.w (P.par A (P.tens B C)) E),
  l8 P (y5 P (P.id A) (x9 P B C E)) _ (P.w A (P.tens B C)),
  e2,
  ←l9 P (y5 P (P.id A) (x9 P B C E)) _ (P.w (P.tens B C) E),
  u8,P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[P.par (P.tens B C) E])]
 have h1:=P.cutSingleIn_assoc_seq (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.w A (P.tens B (P.par C E))) (x9 P B C E) (P.w (P.tens B C) E)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[h1]
 have h2:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) (w3 P A B (P.par C E)) (P.w A (P.tens B (P.par C E))) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x9 P B C E) (P.w (P.tens B C) E))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h2
 rw[←h2,←P.cutSingleOut_cutSingleIn (P.m (P.par A B) (P.par C E)) _ _,o4]
 have hri:=P.cutR_cutSingleIn_right (Δ₁:=[A]) (S₂:=[P.par C E]) (P.w A B) (P.m B (P.par C E)) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x9 P B C E) (P.w (P.tens B C) E))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hri
 rw[←hri,o3]
 rw[P.cutSingleOut_cutSingleIn,P.cutSingleOut_cutSingleIn,
  z5 P (x9 P (P.par A B) C E) _,
  r2 P (x9 P (P.par A B) C E) _ (P.w (P.par A (P.tens B C)) E),u8,
  P.cutSingleIn_id_right (Δ₁:=[P.tens (P.par A B) C]) (Δ₂:=[]),
  ←l7 P (x9 P (P.par A B) C E) _ (w3 P A B C),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A B) (P.par C E)) _ (P.w A (P.tens B C)),
  ←P.cutSingleOut_cutSingleIn (P.m (P.par A B) (P.par C E)) _ (w3 P A B C),
  o3]
 have h3:=P.cutSingleIn_assoc_seq (Δ₁:=[]) (Δ₂:=[E]) (Θ₁:=[]) (Θ₂:=[]) (P.cutL (S₁:=[P.par A B]) (Δ₂:=[E]) (P.w C E) (P.m (P.par A B) C)) (w3 P A B C) (P.w A (P.tens B C))
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h3
 rw[h3]
 have hcr:=P.cutL_cutSingleIn_right (S₁:=[P.par A B]) (Δ₂:=[E]) (P.w C E) (P.m (P.par A B) C) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (w3 P A B C) (P.w A (P.tens B C)))
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr,o4]
 have hpar:=P.cutL_cutR_par (Γ₁:=[P.par A B]) (Δ₁:=[A]) (X:=B) (Γ₂:=[P.par C E]) (Y:=C) (Δ₂:=[E]) (S:=[]) (P.w A B) (P.w C E) (P.m B C)
 simp only[nil_append,eq_mpr_eq_cast,cast_eq] at hpar
 exact hpar.symm
lemma tq (A B C E:P.Ob) :
  x1 P (q2 P A (P.par B C) E)
   (x1 P (y9 P (x9 P A B C) (P.id E)) (w3 P (P.tens A B) C E)) =
   x1 P (y9 P (P.id A) (w3 P B C E)) (x9 P A B (P.tens C E)):=by
 apply w0 P (Γ₁:=[]) (Γ₂:=[])
 apply w0 P (Γ₁:=[A]) (Γ₂:=[])
 apply v2 P (Δ₁:=[]) (Δ₂:=[])
 dsimp only[x1]
 rw[←s0 P (P.m A (P.tens (P.par B C) E)) _ _,←m7 P (P.m (P.par B C) E) _ _,
  e1,m6 P (P.m A (P.par B C)) _ _,
  ←s0 P (P.m (P.tens A (P.par B C)) E) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[P.par (P.tens A B) C]) (S₂:=[]),
  m5 P (x9 P A B C) _ _]
 have h1:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[E]) (P.m A (P.par B C)) (x9 P A B C) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par (P.tens A B) C) E) (w3 P (P.tens A B) C E))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h1
 rw[←h1,P.cutSingleOut_cutSingleIn,e9]
 have hcr:=P.cutR_cutSingleOut_left (Δ₁:=[P.tens A B]) (S₂':=[E]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par B C)) (x9 P A B C)) (P.w (P.tens A B) C) (P.m C E)
 simp only[nil_append,eq_mp_eq_cast,cast_eq] at hcr
 rw[←hcr]
 have hceqL:P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par B C)) (x9 P A B C)) (P.w (P.tens A B) C) =
   P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w B C) (P.m A B):=by
  have hs:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.m A (P.par B C)) (x9 P A B C) (P.w (P.tens A B) C)
  simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hs
  rw[hs,u0 P (x9 P A B C) (P.w (P.tens A B) C),o3]
 rw[hceqL]
 rw[←s0 P (P.m A (P.tens (P.par B C) E)) _ _,v7,
  P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.tens (P.par B C) E]),
  l6 P (w3 P B C E) _ _]
 have h2:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) (P.m (P.par B C) E) (w3 P B C E) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par B (P.tens C E))) (x9 P A B (P.tens C E)))
 simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at h2
 rw[←h2,P.cutSingleOut_cutSingleIn,e8]
 have hcl:=P.cutL_cutSingleOut_left (S₁:=[]) (Δ₂:=[P.tens C E]) (S₁':=[A]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par B C) E) (w3 P B C E)) (P.w B (P.tens C E)) (P.m A B)
 simp only[nil_append,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hcl
 rw[←hcl]
 have hceqR:P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par B C) E) (w3 P B C E)) (P.w B (P.tens C E)) =
   P.cutR (Δ₁:=[B]) (S₂:=[E]) (P.w B C) (P.m C E):=by
  have hs:=P.cutSingleOut_assoc_seq (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (P.m (P.par B C) E) (w3 P B C E) (P.w B (P.tens C E))
  simp only[eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq] at hs
  rw[hs,u0 P (w3 P B C E) (P.w B (P.tens C E)),o4]
 rw[hceqR]
 have hseq:=P.cutL_cutR_seq (Γ:=[P.par B C]) (X:=B) (Δ:=[]) (Y:=C) (S₁:=[A]) (Psi₁:=[P.tens A B]) (S₂:=[E]) (Psi₂:=[P.tens C E]) (P.w B C) (P.m A B) (P.m C E)
 simp only[nil_append] at hseq
 exact hseq
def underlyingLDC (P:TwoTensorPolyCat):LDC where
 Ob:=P.Ob
 Hom A B:=P.Poly [A] [B]
 id:=P.id
 comp:=x1 P
 id_comp:=wr P
 comp_id:=tv P
 comp_assoc:=j6 P
 tens:=P.tens
 unitT:=P.unitT
 tensMap:=y9 P
 tens_id:=sv P
 tens_comp:=fun f₁ f₂ g₁ g₂=>(th P f₁ f₂ g₁ g₂).symm
 assocT:=u7 P
 assocTInv:=q2 P
 assocT_inv:=tu P
 assocTInv_assocT:=wq P
 assocT_nat:=tt P
 leftUnitT:=s9 P
 leftUnitTInv:=k8 P
 leftUnitT_inv:=uu P
 leftUnitTInv_leftUnitT:=f4 P
 leftUnitT_nat:=ut P
 rightUnitT:=x4 P
 rightUnitTInv:=v3 P
 rightUnitT_inv:=vj P
 rightUnitTInv_rightUnitT:=r0 P
 rightUnitT_nat:=vi P
 pentagonT:=tg P
 triangleT:=te P
 par:=P.par
 unitP:=P.unitP
 parMap:=y5 P
 par_id:=su P
 par_comp:=fun f₁ f₂ g₁ g₂=>(sw P f₁ f₂ g₁ g₂).symm
 assocP:=x7 P
 assocPInv:=q3 P
 assocP_inv:=ts P
 assocPInv_assocP:=wp P
 assocP_nat:=tr P
 leftUnitP:=p9 P
 leftUnitPInv:=g4 P
 leftUnitP_inv:=us P
 leftUnitPInv_leftUnitP:=yz P
 leftUnitP_nat:=ur P
 rightUnitP:=w1 P
 rightUnitPInv:=x2 P
 rightUnitP_inv:=vh P
 rightUnitPInv_rightUnitP:=r6 P
 rightUnitP_nat:=vg P
 pentagonP:=td P
 triangleP:=tc P
 distL:=x9 P
 distR:=w3 P
 distL_nat:=tb P
 distR_nat:=ta P
 distL_unitT:=ua P
 distR_unitT:=tz P
 distL_unitP:=ty P
 distR_unitP:=tx P
 distL_assocT:=uh P
 distR_assocT:=ug P
 distL_assocP:=uf P
 distR_assocP:=ue P
 dist_pentagon:=uq P
 dist_mixed:=tq P
end
section
variable (D:LDC)
lemma yy {A B:D.Ob} (f:D.Hom A B) :
  D.comp (D.leftUnitTInv A) (D.tensMap (D.id D.unitT) f)=D.comp f (D.leftUnitTInv B):=by
 have h1:=congrArg (fun k=>D.comp (D.leftUnitTInv A) k) (D.leftUnitT_nat f)
 have h2:=congrArg (fun k=>D.comp k (D.leftUnitTInv B)) h1
 rw[D.comp_assoc (D.leftUnitTInv A),D.comp_assoc (D.tensMap (D.id D.unitT) f),
  D.leftUnitT_inv,D.comp_id,←D.comp_assoc (D.leftUnitTInv A),
  D.leftUnitTInv_leftUnitT,D.id_comp] at h2
 exact h2
lemma vr {A B:D.Ob} (f:D.Hom A B) :
  D.comp (D.leftUnitPInv A) (D.parMap (D.id D.unitP) f)=D.comp f (D.leftUnitPInv B):=by
 have h1:=congrArg (fun k=>D.comp (D.leftUnitPInv A) k) (D.leftUnitP_nat f)
 have h2:=congrArg (fun k=>D.comp k (D.leftUnitPInv B)) h1
 rw[D.comp_assoc (D.leftUnitPInv A),D.comp_assoc (D.parMap (D.id D.unitP) f),
  D.leftUnitP_inv,D.comp_id,←D.comp_assoc (D.leftUnitPInv A),
  D.leftUnitPInv_leftUnitP,D.id_comp] at h2
 exact h2
def y3 {A B:D.Ob} (f:D.Hom (D.tens A D.unitT) (D.par B D.unitP)):D.Hom A B :=
 D.comp (D.rightUnitTInv A) (D.comp f (D.rightUnitP B))
def r7 {A B:D.Ob} (f:D.Hom A B):D.Hom (D.tens A D.unitT) (D.par B D.unitP) :=
 D.comp (D.rightUnitT A) (D.comp f (D.rightUnitPInv B))
lemma u2 {A B:D.Ob} (f:D.Hom A B) :
  y3 D (r7 D f)=f:=by
 dsimp only[y3,r7]
 rw[←D.comp_assoc (D.rightUnitTInv A),←D.comp_assoc (D.rightUnitTInv A),
  D.rightUnitTInv_rightUnitT,D.id_comp,D.comp_assoc f,D.rightUnitPInv_rightUnitP,D.comp_id]
lemma a2 {A B:D.Ob} (f:D.Hom (D.tens A D.unitT) (D.par B D.unitP)) :
  r7 D (y3 D f)=f:=by
 dsimp only[y3,r7]
 rw[←D.comp_assoc (D.rightUnitT A),←D.comp_assoc (D.rightUnitT A),
  D.rightUnitT_inv,D.id_comp,D.comp_assoc f,D.rightUnitP_inv,D.comp_id]
lemma s1 {A B:D.Ob}
  {f g:D.Hom (D.tens A D.unitT) (D.par B D.unitP)}
  (h:y3 D f=y3 D g):f=g:=by
 have h1:=congrArg (r7 D) h
 rwa [a2,a2] at h1
lemma k3 {A B C:D.Ob} {f g:D.Hom (D.tens A B) C}
  (h:D.comp (D.tensMap (D.id A) (D.rightUnitT B)) f=D.comp (D.tensMap (D.id A) (D.rightUnitT B)) g) :
  f=g:=by
 have h1:=congrArg (D.comp (D.tensMap (D.id A) (D.rightUnitTInv B))) h
 rw[←D.comp_assoc,←D.comp_assoc,←D.tens_comp,D.id_comp,D.rightUnitTInv_rightUnitT,
  D.tens_id,D.id_comp,D.id_comp] at h1
 exact h1
lemma n6 {A B C:D.Ob} {f g:D.Hom A (D.par B C)}
  (h:D.comp f (D.parMap (D.id B) (D.rightUnitPInv C))=D.comp g (D.parMap (D.id B) (D.rightUnitPInv C))) :
  f=g:=by
 have h1:=congrArg (fun k=>D.comp k (D.parMap (D.id B) (D.rightUnitP C))) h
 rw[D.comp_assoc,D.comp_assoc,←D.par_comp,D.id_comp,D.rightUnitPInv_rightUnitP,
  D.par_id,D.comp_id,D.comp_id] at h1
 exact h1
lemma g5 {U X V:D.Ob}
  (f:D.Hom U (D.par X D.unitP))
  (g:D.Hom (D.tens X D.unitT) V) :
  D.comp (D.comp (D.rightUnitTInv U)
   (D.comp (D.tensMap (D.comp (D.leftUnitTInv U) (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.leftUnitT (D.tens X D.unitT)) (D.id D.unitT))
      (D.rightUnitT (D.tens X D.unitT)))))) g =
   D.comp (D.comp f (D.rightUnitP X)) (D.comp (D.rightUnitTInv X) g):=by
 have hL:D.comp (D.leftUnitTInv U)
   (D.comp (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))
    (D.comp (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.leftUnitT (D.tens X D.unitT)))) =
   D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X):=by
  rw[←D.comp_assoc (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X))),←D.tens_comp,D.id_comp,
   D.leftUnitT_nat,←D.comp_assoc (D.leftUnitTInv U),D.leftUnitTInv_leftUnitT,D.id_comp]
 rw[←D.comp_assoc (D.tensMap _ (D.id D.unitT)) (D.tensMap _ (D.id D.unitT)),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap _ (D.id D.unitT)) (D.tensMap _ (D.id D.unitT)),
  ←D.tens_comp,D.id_comp,
  D.comp_assoc (D.leftUnitTInv U),D.comp_assoc (D.leftUnitTInv U),
  D.comp_assoc (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X))),
  hL,D.rightUnitT_nat,←D.comp_assoc (D.rightUnitTInv U),
  D.rightUnitTInv_rightUnitT,D.id_comp,D.comp_assoc]
lemma yg {A X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D [A]) (parList D [X]))
  (g:D.Hom (tensList D ([]++[X]++[])) (parList D Psi)) :
  z3 D (Γ:=[A]) (S₁:=[]) (S₂:=[]) (X:=X) (Psi:=Psi) f g =
   D.comp (D.comp f (D.rightUnitP X)) (D.comp (D.rightUnitTInv X) g):=by
 dsimp only[z3]
 have hs:tensSplit D [A] []=D.rightUnitTInv (D.tens A D.unitT):=(s5 D [A]).symm
 have hj:tensJoin D [X] []=D.rightUnitT (D.tens X D.unitT):=(p3 D [X]).symm
 change D.comp (D.comp (tensSplit D [A] [])
   (D.comp (D.tensMap (D.comp (D.leftUnitTInv (D.tens A D.unitT)) (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.leftUnitT (D.tens X D.unitT)) (D.id D.unitT)) (tensJoin D [X] []))))) g=_
 rw[hs,hj]
 exact g5 D f g
lemma n9 {A B X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D [A,B]) (parList D [X]))
  (g:D.Hom (tensList D ([]++[X]++[])) (parList D Psi)) :
  z3 D (Γ:=[A,B]) (S₁:=[]) (S₂:=[]) (X:=X) (Psi:=Psi) f g =
   D.comp (D.comp f (D.rightUnitP X)) (D.comp (D.rightUnitTInv X) g):=by
 dsimp only[z3]
 have hs:tensSplit D [A,B] []=D.rightUnitTInv (D.tens A (D.tens B D.unitT)):=(s5 D [A,B]).symm
 have hj:tensJoin D [X] []=D.rightUnitT (D.tens X D.unitT):=(p3 D [X]).symm
 change D.comp (D.comp (tensSplit D [A,B] [])
   (D.comp (D.tensMap (D.comp (D.leftUnitTInv (D.tens A (D.tens B D.unitT))) (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.leftUnitT (D.tens X D.unitT)) (D.id D.unitT)) (tensJoin D [X] []))))) g=_
 rw[hs,hj]
 exact g5 D f g
lemma l4 {A U X V:D.Ob}
  (f:D.Hom U (D.par X D.unitP))
  (g:D.Hom (D.tens A (D.tens X D.unitT)) V) :
  D.comp (D.comp (D.rightUnitTInv (D.tens A U))
   (D.comp (D.tensMap (D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv U)) (D.assocTInv A D.unitT U))
     (D.tensMap (D.id (D.tens A D.unitT)) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.comp (D.assocT A D.unitT (D.tens X D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens X D.unitT)))) (D.id D.unitT))
      (D.rightUnitT (D.tens A (D.tens X D.unitT))))))) g =
   D.comp (D.tensMap (D.id A) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))) g:=by
 congr 1
 have h1:D.comp (D.rightUnitTInv (D.tens A U))
   (D.comp (D.tensMap (D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv U)) (D.assocTInv A D.unitT U))
     (D.tensMap (D.id (D.tens A D.unitT)) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.comp (D.assocT A D.unitT (D.tens X D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens X D.unitT)))) (D.id D.unitT))
      (D.rightUnitT (D.tens A (D.tens X D.unitT)))))) =
   D.comp (D.tensMap (D.id A) (D.leftUnitTInv U))
    (D.comp (D.assocTInv A D.unitT U)
     (D.comp (D.tensMap (D.id (D.tens A D.unitT)) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X)))
      (D.comp (D.assocT A D.unitT (D.tens X D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens X D.unitT)))))):=by
  rw[←D.comp_assoc (D.tensMap _ (D.id D.unitT)) (D.tensMap _ (D.id D.unitT)),
   ←D.tens_comp,D.id_comp,
   ←D.comp_assoc (D.tensMap _ (D.id D.unitT)) (D.tensMap _ (D.id D.unitT)),
   ←D.tens_comp,D.id_comp,
   D.rightUnitT_nat,←D.comp_assoc (D.rightUnitTInv _),D.rightUnitTInv_rightUnitT,D.id_comp,
   D.comp_assoc (D.comp (D.tensMap (D.id A) (D.leftUnitTInv U)) (D.assocTInv A D.unitT U)),
   D.comp_assoc (D.tensMap (D.id A) (D.leftUnitTInv U)),
   D.comp_assoc (D.tensMap (D.id A) (D.leftUnitTInv U)),
   D.comp_assoc (D.assocTInv A D.unitT U),
   ←D.tens_comp,D.id_comp]
 rw[h1]
 have hA:∀{W Z:D.Ob} (k:D.Hom W Z),
   D.comp (D.tensMap (D.id A) (D.leftUnitTInv W))
    (D.comp (D.assocTInv A D.unitT W)
     (D.comp (D.tensMap (D.id (D.tens A D.unitT)) k)
      (D.comp (D.assocT A D.unitT Z) (D.tensMap (D.id A) (D.leftUnitT Z))))) =
   D.tensMap (D.id A) k:=by
  intro W Z k
  rw[←D.tens_id A D.unitT,←D.comp_assoc (D.assocTInv A D.unitT W),
   ←p8 D (D.id A) (D.id D.unitT) k,
   D.comp_assoc (D.tensMap (D.id A) (D.tensMap (D.id D.unitT) k)),
   ←D.comp_assoc (D.assocTInv A D.unitT Z),D.assocTInv_assocT,D.id_comp,
   ←D.comp_assoc (D.tensMap (D.id A) (D.leftUnitTInv W)),
   ←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp,
   D.comp_assoc (D.leftUnitTInv W),D.leftUnitT_nat,
   ←D.comp_assoc (D.leftUnitTInv W),D.leftUnitTInv_leftUnitT,D.id_comp]
 exact hA _
lemma yf {A X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D []) (parList D [X]))
  (g:D.Hom (tensList D ([A]++[X]++[])) (parList D Psi)) :
  z3 D (Γ:=[]) (S₁:=[A]) (S₂:=[]) (X:=X) (Psi:=Psi) f g =
   D.comp (D.tensMap (D.id A) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))) g:=by
 dsimp only[z3]
 have hs:tensSplit D [A] []=D.rightUnitTInv (D.tens A D.unitT):=(s5 D [A]).symm
 have hj:tensJoin D [A,X] []=D.rightUnitT (D.tens A (D.tens X D.unitT)):=(p3 D [A,X]).symm
 change D.comp (D.comp (tensSplit D [A] [])
   (D.comp (D.tensMap (D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv D.unitT)) (D.assocTInv A D.unitT D.unitT))
     (D.tensMap (D.id (D.tens A D.unitT)) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.comp (D.assocT A D.unitT (D.tens X D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens X D.unitT)))) (D.id D.unitT))
      (tensJoin D [A,X] []))))) g=_
 rw[hs,hj]
 exact l4 D f g
lemma ye {A B X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D [B]) (parList D [X]))
  (g:D.Hom (tensList D ([A]++[X]++[])) (parList D Psi)) :
  z3 D (Γ:=[B]) (S₁:=[A]) (S₂:=[]) (X:=X) (Psi:=Psi) f g =
   D.comp (D.tensMap (D.id A) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))) g:=by
 dsimp only[z3]
 have hs:tensSplit D [A,B] []=D.rightUnitTInv (D.tens A (D.tens B D.unitT)):=(s5 D [A,B]).symm
 have hj:tensJoin D [A,X] []=D.rightUnitT (D.tens A (D.tens X D.unitT)):=(p3 D [A,X]).symm
 change D.comp (D.comp (tensSplit D [A,B] [])
   (D.comp (D.tensMap (D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv (D.tens B D.unitT))) (D.assocTInv A D.unitT (D.tens B D.unitT)))
     (D.tensMap (D.id (D.tens A D.unitT)) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.comp (D.assocT A D.unitT (D.tens X D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens X D.unitT)))) (D.id D.unitT))
      (tensJoin D [A,X] []))))) g=_
 rw[hs,hj]
 exact l4 D f g
lemma yd {A B C X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D [B,C]) (parList D [X]))
  (g:D.Hom (tensList D ([A]++[X]++[])) (parList D Psi)) :
  z3 D (Γ:=[B,C]) (S₁:=[A]) (S₂:=[]) (X:=X) (Psi:=Psi) f g =
   D.comp (D.tensMap (D.id A) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X))) g:=by
 dsimp only[z3]
 have hs:tensSplit D [A,B,C] []=D.rightUnitTInv (D.tens A (D.tens B (D.tens C D.unitT))):=(s5 D [A,B,C]).symm
 have hj:tensJoin D [A,X] []=D.rightUnitT (D.tens A (D.tens X D.unitT)):=(p3 D [A,X]).symm
 change D.comp (D.comp (tensSplit D [A,B,C] [])
   (D.comp (D.tensMap (D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv (D.tens B (D.tens C D.unitT)))) (D.assocTInv A D.unitT (D.tens B (D.tens C D.unitT))))
     (D.tensMap (D.id (D.tens A D.unitT)) (D.comp f (D.rightUnitP X)))) (D.id D.unitT))
    (D.comp (D.tensMap (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv X)) (D.id D.unitT))
     (D.comp (D.tensMap (D.comp (D.assocT A D.unitT (D.tens X D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens X D.unitT)))) (D.id D.unitT))
      (tensJoin D [A,X] []))))) g=_
 rw[hs,hj]
 exact l4 D f g
lemma xn {A B X:D.Ob} {Psi:List D.Ob}
  (f:D.Hom (tensList D [A]) (parList D [X]))
  (g:D.Hom (tensList D ([]++[X]++[B])) (parList D Psi)) :
  z3 D (Γ:=[A]) (S₁:=[]) (S₂:=[B]) (X:=X) (Psi:=Psi) f g =
   D.comp (D.tensMap (y3 D f) (D.id (D.tens B D.unitT))) g:=by
 dsimp only[tensList,parList,nil_append,cons_append] at f g
 change D.comp (D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv (D.tens B D.unitT))) (D.assocTInv A D.unitT (D.tens B D.unitT)))
   (D.comp (D.tensMap (D.comp (D.leftUnitTInv (D.tens A D.unitT)) (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))) (D.id (D.tens B D.unitT)))
    (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.id (D.tens B D.unitT)))
     (D.comp (D.tensMap (D.leftUnitT (D.tens X D.unitT)) (D.id (D.tens B D.unitT)))
      (D.comp (D.assocT X D.unitT (D.tens B D.unitT)) (D.tensMap (D.id X) (D.leftUnitT (D.tens B D.unitT)))))))) g =
  D.comp (D.tensMap (D.comp (D.rightUnitTInv A) (D.comp f (D.rightUnitP X))) (D.id (D.tens B D.unitT))) g
 congr 1
 have hL:D.comp (D.leftUnitTInv (D.tens A D.unitT))
   (D.comp (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X)))
    (D.comp (D.tensMap (D.id D.unitT) (D.rightUnitTInv X)) (D.leftUnitT (D.tens X D.unitT)))) =
   D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X):=by
  rw[←D.comp_assoc (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X))),←D.tens_comp,D.id_comp,
   D.leftUnitT_nat,←D.comp_assoc (D.leftUnitTInv _),D.leftUnitTInv_leftUnitT,D.id_comp]
 rw[←D.comp_assoc (D.tensMap (D.comp (D.leftUnitTInv _) _) (D.id _)) (D.tensMap (D.tensMap _ _) (D.id _)),
  ←D.tens_comp,D.id_comp,
  ←D.comp_assoc (D.tensMap _ (D.id _)) (D.tensMap (D.leftUnitT _) (D.id _)),
  ←D.tens_comp,D.id_comp,
  D.comp_assoc (D.leftUnitTInv (D.tens A D.unitT)),D.comp_assoc (D.leftUnitTInv (D.tens A D.unitT)),
  D.comp_assoc (D.tensMap (D.id D.unitT) (D.comp f (D.rightUnitP X))),hL]
 have hfact2:D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X) =
   D.tensMap (D.comp (D.rightUnitTInv A) (D.comp f (D.rightUnitP X))) (D.id D.unitT):=by
  have hn:=D.rightUnitT_nat (D.comp (D.rightUnitTInv A) (D.comp f (D.rightUnitP X)))
  have h2:=congrArg (fun k=>D.comp k (D.rightUnitTInv X)) hn
  rw[D.comp_assoc,D.rightUnitT_inv,D.comp_id,←D.comp_assoc (D.rightUnitT A),
   D.rightUnitT_inv,D.id_comp] at h2
  exact h2.symm
 rw[hfact2,D.comp_assoc (D.tensMap (D.id A) (D.leftUnitTInv _)),
  ←D.comp_assoc (D.assocTInv A D.unitT _),
  ←p8 D (D.comp (D.rightUnitTInv A) (D.comp f (D.rightUnitP X))) (D.id D.unitT) (D.id _),
  D.comp_assoc (D.tensMap _ (D.tensMap (D.id D.unitT) (D.id _))),
  ←D.comp_assoc (D.assocTInv X D.unitT _),D.assocTInv_assocT,D.id_comp,
  D.tens_id,←D.comp_assoc (D.tensMap (D.id A) _),←D.tens_comp,D.id_comp,
  ←D.tens_comp,D.comp_id,D.comp_id,D.leftUnitTInv_leftUnitT]
lemma yx {U X V:D.Ob}
  (f:D.Hom U (D.par X D.unitP))
  (g:D.Hom (D.tens X D.unitT) V) :
  D.comp f
   (D.comp (D.rightUnitPInv (D.par X D.unitP))
    (D.comp (D.parMap (D.leftUnitPInv (D.par X D.unitP)) (D.id D.unitP))
     (D.comp (D.parMap (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
      (D.comp (D.parMap (D.leftUnitP V) (D.id D.unitP)) (D.rightUnitP V))))) =
   D.comp (D.comp f (D.rightUnitP X)) (D.comp (D.rightUnitTInv X) g):=by
 have hL:D.comp (D.leftUnitPInv (D.par X D.unitP))
   (D.comp (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g)))
    (D.leftUnitP V)) =
   D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g):=by
  rw[D.leftUnitP_nat,←D.comp_assoc (D.leftUnitPInv _),D.leftUnitPInv_leftUnitP,D.id_comp]
 rw[←D.comp_assoc (D.parMap (D.leftUnitPInv _) (D.id D.unitP)) (D.parMap (D.parMap _ _) (D.id D.unitP)),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap _ (D.id D.unitP)) (D.parMap (D.leftUnitP _) (D.id D.unitP)),
  ←D.par_comp,D.id_comp,
  D.comp_assoc (D.leftUnitPInv _),hL,
  D.rightUnitP_nat,←D.comp_assoc (D.rightUnitPInv _),
  D.rightUnitPInv_rightUnitP,D.id_comp,←D.comp_assoc f]
lemma m9 {Γ:List D.Ob} {X Z₁ Z₂:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D ([]++[X]++[])))
  (g:D.Hom (tensList D [X]) (parList D [Z₁,Z₂])) :
  z9 D (Γ:=Γ) (Δ₁:=[]) (Δ₂:=[]) (X:=X) (Psi:=[Z₁,Z₂]) f g =
   D.comp (D.comp f (D.rightUnitP X)) (D.comp (D.rightUnitTInv X) g):=by
 dsimp only[z9]
 have hs:parSplit D [X] []=D.rightUnitPInv (D.par X D.unitP):=(n3 D [X]).symm
 have hj:parJoin D [Z₁,Z₂] []=D.rightUnitP (D.par Z₁ (D.par Z₂ D.unitP)):=(r4 D [Z₁,Z₂]).symm
 change D.comp f (D.comp (parSplit D [X] [])
   (D.comp (D.parMap (D.leftUnitPInv (D.par X D.unitP)) (D.id D.unitP))
    (D.comp (D.parMap (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
     (D.comp (D.parMap (D.leftUnitP (D.par Z₁ (D.par Z₂ D.unitP))) (D.id D.unitP)) (parJoin D [Z₁,Z₂] [])))))=_
 rw[hs,hj]
 exact yx D f g
lemma l5 {U A X V:D.Ob}
  (f:D.Hom U (D.par A (D.par X D.unitP)))
  (g:D.Hom (D.tens X D.unitT) V) :
  D.comp f
   (D.comp (D.rightUnitPInv (D.par A (D.par X D.unitP)))
    (D.comp (D.parMap (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par X D.unitP))) (D.assocPInv A D.unitP (D.par X D.unitP))) (D.id D.unitP))
     (D.comp (D.parMap (D.parMap (D.id (D.par A D.unitP)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
      (D.comp (D.parMap (D.comp (D.assocP A D.unitP V) (D.parMap (D.id A) (D.leftUnitP V))) (D.id D.unitP)) (D.rightUnitP (D.par A V)))))) =
   D.comp f (D.parMap (D.id A) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))):=by
 congr 1
 have h1:D.comp (D.rightUnitPInv (D.par A (D.par X D.unitP)))
   (D.comp (D.parMap (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par X D.unitP))) (D.assocPInv A D.unitP (D.par X D.unitP))) (D.id D.unitP))
    (D.comp (D.parMap (D.parMap (D.id (D.par A D.unitP)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
     (D.comp (D.parMap (D.comp (D.assocP A D.unitP V) (D.parMap (D.id A) (D.leftUnitP V))) (D.id D.unitP)) (D.rightUnitP (D.par A V))))) =
   D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par X D.unitP)))
    (D.comp (D.assocPInv A D.unitP (D.par X D.unitP))
     (D.comp (D.parMap (D.id (D.par A D.unitP)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g)))
      (D.comp (D.assocP A D.unitP V) (D.parMap (D.id A) (D.leftUnitP V))))):=by
  rw[←D.comp_assoc (D.parMap (D.comp _ _) (D.id D.unitP)) (D.parMap (D.parMap _ _) (D.id D.unitP)),
   ←D.par_comp,D.id_comp,
   ←D.comp_assoc (D.parMap _ (D.id D.unitP)) (D.parMap (D.comp _ _) (D.id D.unitP)),
   ←D.par_comp,D.id_comp,
   D.rightUnitP_nat,←D.comp_assoc (D.rightUnitPInv _),D.rightUnitPInv_rightUnitP,D.id_comp]
  simp only[D.comp_assoc]
 rw[h1]
 have hA:∀{W Z:D.Ob} (k:D.Hom W Z),
   D.comp (D.parMap (D.id A) (D.leftUnitPInv W))
    (D.comp (D.assocPInv A D.unitP W)
     (D.comp (D.parMap (D.id (D.par A D.unitP)) k)
      (D.comp (D.assocP A D.unitP Z) (D.parMap (D.id A) (D.leftUnitP Z))))) =
   D.parMap (D.id A) k:=by
  intro W Z k
  rw[←D.par_id A D.unitP,←D.comp_assoc (D.assocPInv A D.unitP W),
   ←o1 D (D.id A) (D.id D.unitP) k,
   D.comp_assoc (D.parMap (D.id A) (D.parMap (D.id D.unitP) k)),
   ←D.comp_assoc (D.assocPInv A D.unitP Z),D.assocPInv_assocP,D.id_comp,
   ←D.comp_assoc (D.parMap (D.id A) (D.leftUnitPInv W)),
   ←D.par_comp,D.id_comp,←D.par_comp,D.id_comp,
   D.comp_assoc (D.leftUnitPInv W),D.leftUnitP_nat,
   ←D.comp_assoc (D.leftUnitPInv W),D.leftUnitPInv_leftUnitP,D.id_comp]
 exact hA _
lemma xu {Γ:List D.Ob} {A X:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D ([A]++[X]++[])))
  (g:D.Hom (tensList D [X]) (parList D [])) :
  z9 D (Γ:=Γ) (Δ₁:=[A]) (Δ₂:=[]) (X:=X) (Psi:=[]) f g =
   D.comp f (D.parMap (D.id A) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))):=by
 dsimp only[z9]
 have hs:parSplit D [A,X] []=D.rightUnitPInv (D.par A (D.par X D.unitP)):=(n3 D [A,X]).symm
 have hj:parJoin D [A] []=D.rightUnitP (D.par A D.unitP):=(r4 D [A]).symm
 change D.comp f (D.comp (parSplit D [A,X] [])
   (D.comp (D.parMap (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par X D.unitP))) (D.assocPInv A D.unitP (D.par X D.unitP))) (D.id D.unitP))
    (D.comp (D.parMap (D.parMap (D.id (D.par A D.unitP)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
     (D.comp (D.parMap (D.comp (D.assocP A D.unitP D.unitP) (D.parMap (D.id A) (D.leftUnitP D.unitP))) (D.id D.unitP)) (parJoin D [A] [])))))=_
 rw[hs,hj]
 exact l5 D f g
lemma xt {Γ:List D.Ob} {A X Z:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D ([A]++[X]++[])))
  (g:D.Hom (tensList D [X]) (parList D [Z])) :
  z9 D (Γ:=Γ) (Δ₁:=[A]) (Δ₂:=[]) (X:=X) (Psi:=[Z]) f g =
   D.comp f (D.parMap (D.id A) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))):=by
 dsimp only[z9]
 have hs:parSplit D [A,X] []=D.rightUnitPInv (D.par A (D.par X D.unitP)):=(n3 D [A,X]).symm
 have hj:parJoin D [A,Z] []=D.rightUnitP (D.par A (D.par Z D.unitP)):=(r4 D [A,Z]).symm
 change D.comp f (D.comp (parSplit D [A,X] [])
   (D.comp (D.parMap (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par X D.unitP))) (D.assocPInv A D.unitP (D.par X D.unitP))) (D.id D.unitP))
    (D.comp (D.parMap (D.parMap (D.id (D.par A D.unitP)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
     (D.comp (D.parMap (D.comp (D.assocP A D.unitP (D.par Z D.unitP)) (D.parMap (D.id A) (D.leftUnitP (D.par Z D.unitP)))) (D.id D.unitP)) (parJoin D [A,Z] [])))))=_
 rw[hs,hj]
 exact l5 D f g
lemma xs {Γ:List D.Ob} {A X Z₁ Z₂:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D ([A]++[X]++[])))
  (g:D.Hom (tensList D [X]) (parList D [Z₁,Z₂])) :
  z9 D (Γ:=Γ) (Δ₁:=[A]) (Δ₂:=[]) (X:=X) (Psi:=[Z₁,Z₂]) f g =
   D.comp f (D.parMap (D.id A) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))):=by
 dsimp only[z9]
 have hs:parSplit D [A,X] []=D.rightUnitPInv (D.par A (D.par X D.unitP)):=(n3 D [A,X]).symm
 have hj:parJoin D [A,Z₁,Z₂] []=D.rightUnitP (D.par A (D.par Z₁ (D.par Z₂ D.unitP))):=(r4 D [A,Z₁,Z₂]).symm
 change D.comp f (D.comp (parSplit D [A,X] [])
   (D.comp (D.parMap (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par X D.unitP))) (D.assocPInv A D.unitP (D.par X D.unitP))) (D.id D.unitP))
    (D.comp (D.parMap (D.parMap (D.id (D.par A D.unitP)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id D.unitP))
     (D.comp (D.parMap (D.comp (D.assocP A D.unitP (D.par Z₁ (D.par Z₂ D.unitP))) (D.parMap (D.id A) (D.leftUnitP (D.par Z₁ (D.par Z₂ D.unitP))))) (D.id D.unitP)) (parJoin D [A,Z₁,Z₂] [])))))=_
 rw[hs,hj]
 exact l5 D f g
lemma xf {Γ:List D.Ob} {X B Y:D.Ob}
  (f:D.Hom (tensList D Γ) (parList D ([]++[X]++[B])))
  (g:D.Hom (tensList D [X]) (parList D [Y])) :
  z9 D (Γ:=Γ) (Δ₁:=[]) (Δ₂:=[B]) (X:=X) (Psi:=[Y]) f g =
   D.comp f (D.parMap (y3 D g) (D.id (D.par B D.unitP))):=by
 dsimp only[tensList,parList,nil_append,cons_append] at f g
 change D.comp f
   (D.comp (D.comp (D.parMap (D.id X) (D.leftUnitPInv (D.par B D.unitP))) (D.assocPInv X D.unitP (D.par B D.unitP)))
    (D.comp (D.parMap (D.leftUnitPInv (D.par X D.unitP)) (D.id (D.par B D.unitP)))
     (D.comp (D.parMap (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g))) (D.id (D.par B D.unitP)))
      (D.comp (D.parMap (D.leftUnitP (D.par Y D.unitP)) (D.id (D.par B D.unitP)))
       (D.comp (D.assocP Y D.unitP (D.par B D.unitP)) (D.parMap (D.id Y) (D.leftUnitP (D.par B D.unitP)))))))) =
  D.comp f (D.parMap (D.comp (D.rightUnitTInv X) (D.comp g (D.rightUnitP Y))) (D.id (D.par B D.unitP)))
 congr 1
 have hL:D.comp (D.leftUnitPInv (D.par X D.unitP))
   (D.comp (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g)))
    (D.leftUnitP (D.par Y D.unitP))) =
   D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g):=by
  rw[D.leftUnitP_nat,←D.comp_assoc (D.leftUnitPInv _),D.leftUnitPInv_leftUnitP,D.id_comp]
 rw[←D.comp_assoc (D.parMap (D.leftUnitPInv _) (D.id _)) (D.parMap (D.parMap _ _) (D.id _)),
  ←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap _ (D.id _)) (D.parMap (D.leftUnitP _) (D.id _)),
  ←D.par_comp,D.id_comp,
  D.comp_assoc (D.leftUnitPInv (D.par X D.unitP)),hL]
 have hfact2:D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g) =
   D.parMap (D.comp (D.rightUnitTInv X) (D.comp g (D.rightUnitP Y))) (D.id D.unitP):=by
  have hn:=D.rightUnitP_nat (D.comp (D.rightUnitTInv X) (D.comp g (D.rightUnitP Y)))
  have h2:=congrArg (fun k=>D.comp k (D.rightUnitPInv Y)) hn
  rw[D.comp_assoc,D.rightUnitP_inv,D.comp_id,D.comp_assoc (D.rightUnitP X),
   D.comp_assoc (D.rightUnitTInv X),D.comp_assoc g,D.rightUnitP_inv,D.comp_id] at h2
  exact h2.symm
 rw[hfact2,D.comp_assoc (D.parMap (D.id X) (D.leftUnitPInv _)),
  ←D.comp_assoc (D.assocPInv X D.unitP _),
  ←o1 D (D.comp (D.rightUnitTInv X) (D.comp g (D.rightUnitP Y))) (D.id D.unitP) (D.id _),
  D.comp_assoc (D.parMap _ (D.parMap (D.id D.unitP) (D.id _))),
  ←D.comp_assoc (D.assocPInv Y D.unitP _),D.assocPInv_assocP,D.id_comp,
  D.par_id,←D.comp_assoc (D.parMap (D.id X) _),←D.par_comp,D.id_comp,
  ←D.par_comp,D.comp_id,D.comp_id,D.leftUnitPInv_leftUnitP]
lemma yo {A B C E:D.Ob} (f:D.Hom A B) (g:D.Hom B C) :
  D.tensMap (D.comp f g) (D.id E)=D.comp (D.tensMap f (D.id E)) (D.tensMap g (D.id E)):=by
 rw[←D.tens_comp,D.id_comp]
lemma c2 {A B C E:D.Ob} (f:D.Hom B C) (g:D.Hom C E) :
  D.tensMap (D.id A) (D.comp f g)=D.comp (D.tensMap (D.id A) f) (D.tensMap (D.id A) g):=by
 rw[←D.tens_comp,D.id_comp]
lemma xr {A B C E:D.Ob} (f:D.Hom A B) (g:D.Hom B C) :
  D.parMap (D.comp f g) (D.id E)=D.comp (D.parMap f (D.id E)) (D.parMap g (D.id E)):=by
 rw[←D.par_comp,D.id_comp]
lemma up {A B C E:D.Ob} (f:D.Hom B C) (g:D.Hom C E) :
  D.parMap (D.id A) (D.comp f g)=D.comp (D.parMap (D.id A) f) (D.parMap (D.id A) g):=by
 rw[←D.par_comp,D.id_comp]
lemma i4 (A:D.Ob) :
  y3 D ((underlyingLDC (z8 D)).id A)=D.id A:=by
 change D.comp (D.rightUnitTInv A) (D.comp (D.comp (D.rightUnitT A) (D.rightUnitPInv A)) (D.rightUnitP A))=D.id A
 rw[←D.comp_assoc (D.rightUnitTInv A),←D.comp_assoc (D.rightUnitTInv A),
  D.rightUnitTInv_rightUnitT,D.id_comp,D.rightUnitPInv_rightUnitP]
lemma k4 {A B C:D.Ob}
  (f:D.Hom (tensList D [A]) (parList D [B]))
  (g:D.Hom (tensList D [B]) (parList D [C])) :
  y3 D (x1 (z8 D) f g) =
   D.comp (y3 D f) (y3 D g):=by
 have h0:x1 (z8 D) f g =
   D.comp (D.comp f (D.rightUnitP B)) (D.comp (D.rightUnitTInv B) g) :=
  yg D f g
 change D.comp (D.rightUnitTInv A) (D.comp (x1 (z8 D) f g) (D.rightUnitP C)) =
  D.comp (D.comp (D.rightUnitTInv A) (D.comp f (D.rightUnitP B)))
   (D.comp (D.rightUnitTInv B) (D.comp g (D.rightUnitP C)))
 dsimp only[tensList,parList] at f g h0
 rw[h0,D.comp_assoc (D.rightUnitTInv A)]
 congr 1
 exact (D.comp_assoc (D.comp f (D.rightUnitP B)) (D.comp (D.rightUnitTInv B) g) (D.rightUnitP C)).trans
  (congrArg (D.comp (D.comp f (D.rightUnitP B))) (D.comp_assoc (D.rightUnitTInv B) g (D.rightUnitP C)))
lemma e6 {A B C E:D.Ob}
  (f:D.Hom (tensList D [A]) (parList D [B]))
  (g:D.Hom (tensList D [C]) (parList D [E])) :
  y3 D (y9 (z8 D) f g) =
   D.tensMap (y3 D f) (y3 D g):=by
 let t:D.Hom (tensList D [D.tens A C]) (parList D [D.tens B E]):=y9 (z8 D) f g
 have hm:z3 D (Γ:=[A,C]) (S₁:=[]) (S₂:=[]) (Psi:=[D.tens B E]) (q5 D A C) t =
   z3 D (Γ:=[A]) (S₁:=[]) (S₂:=[C]) (Psi:=[D.tens B E]) f
    (z3 D (Γ:=[C]) (S₁:=[B]) (S₂:=[]) (Psi:=[D.tens B E]) g (q5 D B E)) :=
  v7 (z8 D) f g
 have h1:=n9 D (q5 D A C) t
 have h2:=ye D g (q5 D B E)
 have h3:=xn D f (z3 D (Γ:=[C]) (S₁:=[B]) (S₂:=[]) (Psi:=[D.tens B E]) g (q5 D B E))
 have hm1:D.comp (D.comp (q5 D A C) (D.rightUnitP (D.tens A C))) (D.comp (D.rightUnitTInv (D.tens A C)) t) =
   D.comp (D.tensMap (y3 D f) (D.id (D.tens C D.unitT)))
    (D.comp (D.tensMap (D.id B) (D.comp (D.comp g (D.rightUnitP E)) (D.rightUnitTInv E))) (q5 D B E)):=by
  rw[←h1,hm,h3,h2];rfl
 clear hm h1 h2 h3
 dsimp only[q5,tensList,parList] at f g t hm1
 rw[D.comp_assoc (D.tensMap (D.id A) (D.rightUnitT C)),D.rightUnitPInv_rightUnitP,D.comp_id] at hm1
 have hm2:=congrArg (fun k=>D.comp k (D.rightUnitP (D.tens B E))) hm1
 simp only[D.comp_assoc,D.rightUnitPInv_rightUnitP,D.comp_id] at hm2
 rw[←D.comp_assoc (D.tensMap (y3 D f) _),←D.tens_comp,D.comp_id,D.id_comp,
  ←D.tens_comp,D.comp_id,
  D.comp_assoc g,D.comp_assoc (D.rightUnitP E),D.rightUnitTInv_rightUnitT,D.comp_id] at hm2
 have hRHS:D.tensMap (y3 D f) (D.comp g (D.rightUnitP E)) =
   D.comp (D.tensMap (D.id A) (D.rightUnitT C)) (D.tensMap (y3 D f) (y3 D g)):=by
  rw[←D.tens_comp,D.id_comp]
  dsimp only[y3]
  rw[←D.comp_assoc (D.rightUnitT C),D.rightUnitT_inv,D.id_comp]
 rw[hRHS] at hm2
 exact k3 D hm2
lemma d3 {A B C E:D.Ob}
  (f:D.Hom (tensList D [A]) (parList D [B]))
  (g:D.Hom (tensList D [C]) (parList D [E])) :
  y3 D (y5 (z8 D) f g) =
   D.parMap (y3 D f) (y3 D g):=by
 let t:D.Hom (tensList D [D.par A C]) (parList D [D.par B E]):=y5 (z8 D) f g
 have hw:z9 D (Γ:=[D.par A C]) (Δ₁:=[]) (Δ₂:=[]) (Psi:=[B,E]) t (q6 D B E) =
   z9 D (Γ:=[D.par A C]) (Δ₁:=[]) (Δ₂:=[E]) (Psi:=[B])
    (z9 D (Γ:=[D.par A C]) (Δ₁:=[A]) (Δ₂:=[]) (Psi:=[E]) (q6 D A C) g) f :=
  u8 (z8 D) f g
 have h1:=m9 D t (q6 D B E)
 have h2:=xt D (q6 D A C) g
 have h3:=xf D (z9 D (Γ:=[D.par A C]) (Δ₁:=[A]) (Δ₂:=[]) (Psi:=[E]) (q6 D A C) g) f
 have hw1:D.comp (D.comp t (D.rightUnitP (D.par B E))) (D.comp (D.rightUnitTInv (D.par B E)) (q6 D B E)) =
   D.comp (D.comp (q6 D A C) (D.parMap (D.id A) (D.comp (D.rightUnitP C) (D.comp (D.rightUnitTInv C) g))))
    (D.parMap (y3 D f) (D.id (D.par E D.unitP))):=by
  rw[←h1,hw,h3,h2];rfl
 clear hw h1 h2 h3
 dsimp only[q6,tensList,parList] at f g t hw1
 rw[←D.comp_assoc (D.rightUnitTInv (D.par B E)),D.rightUnitTInv_rightUnitT,D.id_comp] at hw1
 have hw2:=congrArg (D.comp (D.rightUnitTInv (D.par A C))) hw1
 simp only[←D.comp_assoc,D.rightUnitTInv_rightUnitT,D.id_comp] at hw2
 rw[D.comp_assoc _ (D.parMap (D.id A) _),←D.par_comp,D.id_comp,
  ←D.par_comp,D.id_comp,D.comp_id,
  ←D.comp_assoc (D.rightUnitPInv C),←D.comp_assoc (D.rightUnitPInv C),
  D.rightUnitPInv_rightUnitP,D.id_comp] at hw2
 have hRHS:D.parMap (y3 D f) (D.comp (D.rightUnitTInv C) g) =
   D.comp (D.parMap (y3 D f) (y3 D g)) (D.parMap (D.id B) (D.rightUnitPInv E)):=by
  rw[←D.par_comp,D.comp_id]
  dsimp only[y3]
  rw[D.comp_assoc (D.rightUnitTInv C),D.comp_assoc g,D.rightUnitP_inv,D.comp_id]
 rw[hRHS] at hw2
 rw[D.comp_assoc (D.rightUnitTInv (D.par A C))] at hw2
 exact n6 D hw2
lemma d4 (A B C:D.Ob) :
  y3 D (u7 (z8 D) A B C)=D.assocT A B C:=by
 let t:D.Hom (tensList D [D.tens (D.tens A B) C]) (parList D [D.tens A (D.tens B C)]) :=
  u7 (z8 D) A B C
 have hm:z3 D (Γ:=[A,B]) (S₁:=[]) (S₂:=[C]) (Psi:=[D.tens A (D.tens B C)]) (q5 D A B)
   (z3 D (Γ:=[D.tens A B,C]) (S₁:=[]) (S₂:=[]) (Psi:=[D.tens A (D.tens B C)]) (q5 D (D.tens A B) C) t) =
   z3 D (Γ:=[B,C]) (S₁:=[A]) (S₂:=[]) (Psi:=[D.tens A (D.tens B C)]) (q5 D B C) (q5 D A (D.tens B C)) :=
  o6 (z8 D) A B C
 have h1:=n9 D (q5 D (D.tens A B) C) t
 have h2:=yd D (q5 D B C) (q5 D A (D.tens B C))
 have hLHS:z3 D (Γ:=[A,B]) (S₁:=[]) (S₂:=[C]) (Psi:=[D.tens A (D.tens B C)]) (q5 D A B)
   (D.comp (D.comp (q5 D (D.tens A B) C) (D.rightUnitP (D.tens (D.tens A B) C)))
    (D.comp (D.rightUnitTInv (D.tens (D.tens A B) C)) t)) =
   D.comp (D.tensMap (D.id A) (D.tensMap (D.id B) (D.rightUnitT C)))
    (D.comp (D.assocTInv A B C)
     (D.comp (D.rightUnitTInv (D.tens (D.tens A B) C)) t)):=by
  clear hm h1 h2
  dsimp only[tensList,parList] at t
  change D.comp (D.comp (D.comp (D.tensMap (D.id A) (D.comp (D.tensMap (D.id B) (D.leftUnitTInv (D.tens C D.unitT))) (D.assocTInv B D.unitT (D.tens C D.unitT)))) (D.assocTInv A (D.tens B D.unitT) (D.tens C D.unitT)))
    (D.comp (D.tensMap (D.comp (D.leftUnitTInv (D.tens A (D.tens B D.unitT)))
      (D.tensMap (D.id D.unitT) (D.comp (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitPInv (D.tens A B))) (D.rightUnitP (D.tens A B))))) (D.id (D.tens C D.unitT)))
     (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv (D.tens A B))) (D.id (D.tens C D.unitT)))
      (D.comp (D.tensMap (D.leftUnitT (D.tens (D.tens A B) D.unitT)) (D.id (D.tens C D.unitT)))
       (D.comp (D.assocT (D.tens A B) D.unitT (D.tens C D.unitT)) (D.tensMap (D.id (D.tens A B)) (D.leftUnitT (D.tens C D.unitT))))))))
    (D.comp (D.comp (D.comp (D.tensMap (D.id (D.tens A B)) (D.rightUnitT C)) (D.rightUnitPInv (D.tens (D.tens A B) C))) (D.rightUnitP (D.tens (D.tens A B) C)))
     (D.comp (D.rightUnitTInv (D.tens (D.tens A B) C)) t))=_
  rw[D.comp_assoc (D.tensMap (D.id A) (D.rightUnitT B)),D.rightUnitPInv_rightUnitP,D.comp_id,
   D.comp_assoc (D.tensMap (D.id (D.tens A B)) (D.rightUnitT C)),D.rightUnitPInv_rightUnitP,D.comp_id]
  have hL:D.comp (D.leftUnitTInv (D.tens A (D.tens B D.unitT)))
    (D.comp (D.tensMap (D.id D.unitT) (D.tensMap (D.id A) (D.rightUnitT B)))
     (D.comp (D.tensMap (D.id D.unitT) (D.rightUnitTInv (D.tens A B))) (D.leftUnitT (D.tens (D.tens A B) D.unitT)))) =
    D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitTInv (D.tens A B)):=by
   rw[←D.comp_assoc (D.tensMap (D.id D.unitT) (D.tensMap (D.id A) (D.rightUnitT B))),←D.tens_comp,D.id_comp,
    D.leftUnitT_nat,←D.comp_assoc (D.leftUnitTInv _),D.leftUnitTInv_leftUnitT,D.id_comp]
  rw[←D.comp_assoc (D.tensMap (D.comp (D.leftUnitTInv _) _) (D.id _)) (D.tensMap (D.tensMap _ _) (D.id _)),
   ←D.tens_comp,D.id_comp,
   ←D.comp_assoc (D.tensMap _ (D.id _)) (D.tensMap (D.leftUnitT _) (D.id _)),
   ←D.tens_comp,D.id_comp,
   D.comp_assoc (D.leftUnitTInv _),D.comp_assoc (D.leftUnitTInv _),
   D.comp_assoc (D.tensMap (D.id D.unitT) _),hL]
  have hmid:D.comp (D.comp (D.tensMap (D.id A) (D.comp (D.tensMap (D.id B) (D.leftUnitTInv (D.tens C D.unitT))) (D.assocTInv B D.unitT (D.tens C D.unitT)))) (D.assocTInv A (D.tens B D.unitT) (D.tens C D.unitT)))
    (D.comp (D.tensMap (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitTInv (D.tens A B))) (D.id (D.tens C D.unitT)))
     (D.comp (D.assocT (D.tens A B) D.unitT (D.tens C D.unitT)) (D.tensMap (D.id (D.tens A B)) (D.leftUnitT (D.tens C D.unitT))))) =
    D.assocTInv A B (D.tens C D.unitT):=by
   have htri:D.comp (D.tensMap (D.rightUnitTInv (D.tens A B)) (D.id (D.tens C D.unitT)))
     (D.comp (D.assocT (D.tens A B) D.unitT (D.tens C D.unitT))
      (D.tensMap (D.id (D.tens A B)) (D.leftUnitT (D.tens C D.unitT)))) =
     D.id (D.tens (D.tens A B) (D.tens C D.unitT)):=by
    rw[D.triangleT,←D.tens_comp,D.rightUnitTInv_rightUnitT,D.id_comp,D.tens_id]
   rw[yo D (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitTInv (D.tens A B)),
    D.comp_assoc (D.tensMap (D.tensMap (D.id A) (D.rightUnitT B)) (D.id _)),
    htri,D.comp_id,
    D.comp_assoc (D.tensMap (D.id A) _),
    ←p8 D (D.id A) (D.rightUnitT B) (D.id (D.tens C D.unitT)),
    ←D.comp_assoc (D.tensMap (D.id A) _),←D.tens_comp,D.id_comp,
    D.comp_assoc (D.tensMap (D.id B) (D.leftUnitTInv _))]
   have htri2:D.comp (D.tensMap (D.id B) (D.leftUnitTInv (D.tens C D.unitT)))
     (D.comp (D.assocTInv B D.unitT (D.tens C D.unitT)) (D.tensMap (D.rightUnitT B) (D.id (D.tens C D.unitT)))) =
     D.id (D.tens B (D.tens C D.unitT)):=by
    rw[←D.triangleT,←D.comp_assoc (D.assocTInv B D.unitT _),D.assocTInv_assocT,D.id_comp,
     ←D.tens_comp,D.id_comp,D.leftUnitTInv_leftUnitT,D.tens_id]
   rw[htri2,D.tens_id,D.id_comp]
  rw[hmid,←D.comp_assoc (D.assocTInv A B (D.tens C D.unitT)),
   ←D.tens_id A B,←p8 D (D.id A) (D.id B) (D.rightUnitT C),D.comp_assoc]
  rfl
 have hm1:D.comp (D.tensMap (D.id A) (D.tensMap (D.id B) (D.rightUnitT C)))
   (D.comp (D.assocTInv A B C) (D.comp (D.rightUnitTInv (D.tens (D.tens A B) C)) t)) =
   D.comp (D.tensMap (D.id A) (D.comp (D.comp (q5 D B C) (D.rightUnitP (D.tens B C))) (D.rightUnitTInv (D.tens B C))))
    (q5 D A (D.tens B C)):=by
  rw[←hLHS,←h1,hm,h2]
 clear hm h1 h2 hLHS
 dsimp only[q5,tensList,parList] at t hm1
 rw[D.comp_assoc (D.tensMap (D.id B) (D.rightUnitT C)),D.rightUnitPInv_rightUnitP,D.comp_id] at hm1
 have hm2:=congrArg (fun k=>D.comp k (D.rightUnitP (D.tens A (D.tens B C)))) hm1
 simp only[D.comp_assoc,D.rightUnitPInv_rightUnitP,D.comp_id] at hm2
 have hRHS:D.comp (D.tensMap (D.id A) (D.comp (D.tensMap (D.id B) (D.rightUnitT C)) (D.rightUnitTInv (D.tens B C))))
   (D.tensMap (D.id A) (D.rightUnitT (D.tens B C))) =
   D.tensMap (D.id A) (D.tensMap (D.id B) (D.rightUnitT C)):=by
  rw[←D.tens_comp,D.id_comp,D.comp_assoc,D.rightUnitTInv_rightUnitT,D.comp_id]
 rw[hRHS] at hm2
 have hm4:=congrArg (D.comp (D.tensMap (D.id A) (D.tensMap (D.id B) (D.rightUnitTInv C)))) hm2
 rw[←D.comp_assoc,←D.tens_comp,D.id_comp,←D.tens_comp,D.id_comp,D.rightUnitTInv_rightUnitT,
  D.tens_id,D.tens_id,D.id_comp] at hm4
 have hm5:=congrArg (D.comp (D.assocT A B C)) hm4
 rw[←D.comp_assoc,D.assocT_inv,D.id_comp,D.comp_id] at hm5
 exact hm5
lemma f5 (A:D.Ob) :
  y3 D (s9 (z8 D) A)=D.leftUnitT A:=by
 let ti:D.Hom (tensList D [A]) (parList D [D.tens D.unitT A]):=k8 (z8 D) A
 let tf:D.Hom (tensList D [D.tens D.unitT A]) (parList D [A]):=s9 (z8 D) A
 have hinv:y3 D ti=D.leftUnitTInv A:=by
  change D.comp (D.rightUnitTInv A)
    (D.comp (D.comp (D.comp (D.leftUnitTInv (D.tens A D.unitT))
      (D.comp (D.tensMap (D.comp (D.leftUnitTInv D.unitT) (D.tensMap (D.id D.unitT) (D.comp (D.rightUnitPInv D.unitT) (D.rightUnitP D.unitT)))) (D.id (D.tens A D.unitT)))
       (D.comp (D.tensMap (D.tensMap (D.id D.unitT) (D.rightUnitTInv D.unitT)) (D.id (D.tens A D.unitT)))
        (D.comp (D.tensMap (D.leftUnitT (D.tens D.unitT D.unitT)) (D.id (D.tens A D.unitT)))
         (D.comp (D.assocT D.unitT D.unitT (D.tens A D.unitT)) (D.tensMap (D.id D.unitT) (D.leftUnitT (D.tens A D.unitT))))))))
     (D.comp (D.tensMap (D.id D.unitT) (D.rightUnitT A)) (D.rightUnitPInv (D.tens D.unitT A)))) (D.rightUnitP (D.tens D.unitT A))) =
   D.leftUnitTInv A
  rw[D.rightUnitPInv_rightUnitP,D.tens_id,D.comp_id,
   D.comp_assoc (D.comp (D.leftUnitTInv (D.tens A D.unitT)) _),
   D.comp_assoc (D.tensMap (D.id D.unitT) (D.rightUnitT A)),D.rightUnitPInv_rightUnitP,D.comp_id,
   ←D.comp_assoc (D.tensMap (D.leftUnitTInv D.unitT) (D.id _)),←D.tens_comp,D.id_comp,
   ←D.comp_assoc (D.tensMap _ (D.id _)) (D.tensMap (D.leftUnitT _) (D.id _)),←D.tens_comp,D.id_comp,
   D.comp_assoc (D.leftUnitTInv D.unitT),D.leftUnitT_nat,
   ←D.comp_assoc (D.leftUnitTInv D.unitT),D.leftUnitTInv_leftUnitT,D.id_comp]
  have htri:D.comp (D.tensMap (D.rightUnitTInv D.unitT) (D.id (D.tens A D.unitT)))
    (D.comp (D.assocT D.unitT D.unitT (D.tens A D.unitT))
     (D.tensMap (D.id D.unitT) (D.leftUnitT (D.tens A D.unitT)))) =
    D.id (D.tens D.unitT (D.tens A D.unitT)):=by
   rw[D.triangleT,←D.tens_comp,D.rightUnitTInv_rightUnitT,D.id_comp,D.tens_id]
  rw[htri,D.comp_id,
   yy D (D.rightUnitT A),
   ←D.comp_assoc (D.rightUnitTInv A),D.rightUnitTInv_rightUnitT,D.id_comp]
 have h1:D.comp (y3 D ti) (y3 D tf)=D.id A:=by
  rw[←k4 D ti tf,←i4 D A]
  exact congrArg (y3 D) (f4 (z8 D) A)
 rw[hinv] at h1
 have h2:=congrArg (D.comp (D.leftUnitT A)) h1
 rw[←D.comp_assoc,D.leftUnitT_inv,D.id_comp,D.comp_id] at h2
 exact h2
lemma g6 (A:D.Ob) :
  y3 D (x4 (z8 D) A)=D.rightUnitT A:=by
 let ti:D.Hom (tensList D [A]) (parList D [D.tens A D.unitT]):=v3 (z8 D) A
 let tf:D.Hom (tensList D [D.tens A D.unitT]) (parList D [A]):=x4 (z8 D) A
 have hinv:y3 D ti=D.rightUnitTInv A:=by
  have h0:ti=D.comp (D.tensMap (D.id A) (D.comp (D.comp (b2 D) (D.rightUnitP D.unitT)) (D.rightUnitTInv D.unitT))) (q5 D A D.unitT) :=
   yf D (b2 D) (q5 D A D.unitT)
  change D.comp (D.rightUnitTInv A) (D.comp ti (D.rightUnitP (D.tens A D.unitT)))=D.rightUnitTInv A
  rw[h0]
  clear h0 ti tf
  change D.comp (D.rightUnitTInv A)
   (D.comp (D.comp (D.tensMap (D.id A) (D.comp (D.comp (D.rightUnitPInv D.unitT) (D.rightUnitP D.unitT)) (D.rightUnitTInv D.unitT)))
    (D.comp (D.tensMap (D.id A) (D.rightUnitT D.unitT)) (D.rightUnitPInv (D.tens A D.unitT)))) (D.rightUnitP (D.tens A D.unitT))) =
   D.rightUnitTInv A
  rw[D.rightUnitPInv_rightUnitP,D.id_comp,←D.comp_assoc (D.tensMap (D.id A) _),
   ←D.tens_comp,D.id_comp,D.rightUnitTInv_rightUnitT,D.tens_id,D.id_comp,
   D.rightUnitPInv_rightUnitP,D.comp_id]
 have h1:D.comp (y3 D ti) (y3 D tf)=D.id A:=by
  rw[←k4 D ti tf,←i4 D A]
  exact congrArg (y3 D) (r0 (z8 D) A)
 rw[hinv] at h1
 have h2:=congrArg (D.comp (D.rightUnitT A)) h1
 rw[←D.comp_assoc,D.rightUnitT_inv,D.id_comp,D.comp_id] at h2
 exact h2
lemma d5 (A B C:D.Ob) :
  y3 D (x7 (z8 D) A B C)=D.assocP A B C:=by
 let t:D.Hom (tensList D [D.par (D.par A B) C]) (parList D [D.par A (D.par B C)]) :=
  x7 (z8 D) A B C
 have hw:z9 D (Γ:=[D.par (D.par A B) C]) (Δ₁:=[A]) (Δ₂:=[]) (Psi:=[B,C])
   (z9 D (Γ:=[D.par (D.par A B) C]) (Δ₁:=[]) (Δ₂:=[]) (Psi:=[A,D.par B C]) t (q6 D A (D.par B C))) (q6 D B C) =
   z9 D (Γ:=[D.par (D.par A B) C]) (Δ₁:=[]) (Δ₂:=[C]) (Psi:=[A,B]) (q6 D (D.par A B) C) (q6 D A B) :=
  o7 (z8 D) A B C
 have h1:=m9 D t (q6 D A (D.par B C))
 have h2:=xs D (z9 D (Γ:=[D.par (D.par A B) C]) (Δ₁:=[]) (Δ₂:=[]) (Psi:=[A,D.par B C]) t (q6 D A (D.par B C))) (q6 D B C)
 have hRHS:z9 D (Γ:=[D.par (D.par A B) C]) (Δ₁:=[]) (Δ₂:=[C]) (Psi:=[A,B]) (q6 D (D.par A B) C) (q6 D A B) =
   D.comp (D.rightUnitT (D.par (D.par A B) C))
    (D.comp (D.assocP A B C) (D.parMap (D.id A) (D.parMap (D.id B) (D.rightUnitPInv C)))):=by
  clear hw h1 h2
  change D.comp (D.comp (D.rightUnitT (D.par (D.par A B) C)) (D.parMap (D.id (D.par A B)) (D.rightUnitPInv C)))
    (D.comp (D.comp (D.parMap (D.id (D.par A B)) (D.leftUnitPInv (D.par C D.unitP))) (D.assocPInv (D.par A B) D.unitP (D.par C D.unitP)))
     (D.comp (D.parMap (D.leftUnitPInv (D.par (D.par A B) D.unitP)) (D.id (D.par C D.unitP)))
      (D.comp (D.parMap (D.parMap (D.id D.unitP)
        (D.comp (D.rightUnitP (D.par A B)) (D.comp (D.rightUnitTInv (D.par A B))
         (D.comp (D.rightUnitT (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B)))))) (D.id (D.par C D.unitP)))
       (D.comp (D.parMap (D.leftUnitP (D.par A (D.par B D.unitP))) (D.id (D.par C D.unitP)))
        (D.comp (D.assocP A (D.par B D.unitP) (D.par C D.unitP)) (D.parMap (D.id A) (D.comp (D.assocP B D.unitP (D.par C D.unitP)) (D.parMap (D.id B) (D.leftUnitP (D.par C D.unitP))))))))))=_
  rw[←D.comp_assoc (D.rightUnitTInv (D.par A B)),D.rightUnitTInv_rightUnitT,D.id_comp]
  have hL:D.comp (D.leftUnitPInv (D.par (D.par A B) D.unitP))
    (D.comp (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))))
     (D.leftUnitP (D.par A (D.par B D.unitP)))) =
    D.comp (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B)):=by
   rw[D.leftUnitP_nat,←D.comp_assoc (D.leftUnitPInv _),D.leftUnitPInv_leftUnitP,D.id_comp]
  rw[←D.comp_assoc (D.parMap (D.leftUnitPInv _) (D.id _)) (D.parMap (D.parMap _ _) (D.id _)),
   ←D.par_comp,D.id_comp,
   ←D.comp_assoc (D.parMap _ (D.id _)) (D.parMap (D.leftUnitP _) (D.id _)),
   ←D.par_comp,D.id_comp,
   D.comp_assoc (D.leftUnitPInv _),hL]
  have hmid:D.comp (D.comp (D.parMap (D.id (D.par A B)) (D.leftUnitPInv (D.par C D.unitP))) (D.assocPInv (D.par A B) D.unitP (D.par C D.unitP)))
    (D.comp (D.parMap (D.comp (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))) (D.id (D.par C D.unitP)))
     (D.comp (D.assocP A (D.par B D.unitP) (D.par C D.unitP)) (D.parMap (D.id A) (D.comp (D.assocP B D.unitP (D.par C D.unitP)) (D.parMap (D.id B) (D.leftUnitP (D.par C D.unitP))))))) =
    D.assocP A B (D.par C D.unitP):=by
   have htri:D.comp (D.parMap (D.id (D.par A B)) (D.leftUnitPInv (D.par C D.unitP)))
     (D.comp (D.assocPInv (D.par A B) D.unitP (D.par C D.unitP))
      (D.parMap (D.rightUnitP (D.par A B)) (D.id (D.par C D.unitP)))) =
     D.id (D.par (D.par A B) (D.par C D.unitP)):=by
    rw[←D.triangleP,←D.comp_assoc (D.assocPInv (D.par A B) D.unitP _),D.assocPInv_assocP,D.id_comp,
     ←D.par_comp,D.id_comp,D.leftUnitPInv_leftUnitP,D.par_id]
   rw[xr D (D.rightUnitP (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B)),
    D.comp_assoc (D.parMap (D.rightUnitP (D.par A B)) (D.id _)),
    D.comp_assoc (D.parMap (D.id (D.par A B)) (D.leftUnitPInv _)),
    ←D.comp_assoc (D.assocPInv (D.par A B) D.unitP _),
    ←D.comp_assoc (D.parMap (D.id (D.par A B)) (D.leftUnitPInv _)),
    htri,D.id_comp,
    ←D.comp_assoc (D.parMap (D.parMap (D.id A) (D.rightUnitPInv B)) (D.id _)),
    D.assocP_nat (D.id A) (D.rightUnitPInv B) (D.id (D.par C D.unitP)),
    D.comp_assoc (D.assocP A B (D.par C D.unitP)),
    ←D.par_comp,D.id_comp]
   have htri2:D.comp (D.parMap (D.rightUnitPInv B) (D.id (D.par C D.unitP)))
     (D.comp (D.assocP B D.unitP (D.par C D.unitP)) (D.parMap (D.id B) (D.leftUnitP (D.par C D.unitP)))) =
     D.id (D.par B (D.par C D.unitP)):=by
    rw[D.triangleP,←D.par_comp,D.rightUnitPInv_rightUnitP,D.id_comp,D.par_id]
   rw[htri2,D.par_id,D.comp_id]
  rw[D.comp_assoc (D.rightUnitT (D.par (D.par A B) C)),hmid,
   ←D.par_id A B,←D.assocP_nat (D.id A) (D.id B) (D.rightUnitPInv C)]
 have hw1:D.comp (D.comp (D.comp t (D.rightUnitP (D.par A (D.par B C))))
    (D.comp (D.rightUnitTInv (D.par A (D.par B C))) (q6 D A (D.par B C))))
   (D.parMap (D.id A) (D.comp (D.rightUnitP (D.par B C)) (D.comp (D.rightUnitTInv (D.par B C)) (q6 D B C)))) =
   D.comp (D.rightUnitT (D.par (D.par A B) C))
    (D.comp (D.assocP A B C) (D.parMap (D.id A) (D.parMap (D.id B) (D.rightUnitPInv C)))):=by
  rw[←h1,←h2,hw,hRHS]
 clear hw h1 h2 hRHS
 dsimp only[q6,tensList,parList] at t hw1
 rw[←D.comp_assoc (D.rightUnitTInv (D.par A (D.par B C))),D.rightUnitTInv_rightUnitT,D.id_comp,
  ←D.comp_assoc (D.rightUnitTInv (D.par B C)),D.rightUnitTInv_rightUnitT,D.id_comp] at hw1
 have hw2:=congrArg (D.comp (D.rightUnitTInv (D.par (D.par A B) C))) hw1
 simp only[←D.comp_assoc,D.rightUnitTInv_rightUnitT,D.id_comp] at hw2
 have hLHS:D.comp (D.parMap (D.id A) (D.rightUnitPInv (D.par B C)))
   (D.parMap (D.id A) (D.comp (D.rightUnitP (D.par B C)) (D.parMap (D.id B) (D.rightUnitPInv C)))) =
   D.parMap (D.id A) (D.parMap (D.id B) (D.rightUnitPInv C)):=by
  rw[←D.par_comp,D.id_comp,←D.comp_assoc (D.rightUnitPInv _),D.rightUnitPInv_rightUnitP,D.id_comp]
 rw[D.comp_assoc _ (D.parMap (D.id A) (D.rightUnitPInv (D.par B C))),hLHS] at hw2
 have hw3:=congrArg (fun k=>D.comp k (D.parMap (D.id A) (D.parMap (D.id B) (D.rightUnitP C)))) hw2
 rw[D.comp_assoc,D.comp_assoc,←D.par_comp,D.id_comp,←D.par_comp,D.id_comp,
  D.rightUnitPInv_rightUnitP,D.par_id,D.par_id,D.comp_id,
  D.comp_assoc (D.assocP A B C),←D.par_comp,D.id_comp,←D.par_comp,D.id_comp,
  D.rightUnitPInv_rightUnitP,D.par_id,D.par_id,D.comp_id] at hw3
 rw[D.comp_assoc] at hw3
 exact hw3
lemma f6 (A:D.Ob) :
  y3 D (p9 (z8 D) A)=D.leftUnitP A:=by
 change D.comp (D.rightUnitTInv (D.par D.unitP A))
   (D.comp (D.comp (D.comp (D.rightUnitT (D.par D.unitP A)) (D.parMap (D.id D.unitP) (D.rightUnitPInv A)))
    (D.comp (D.comp (D.parMap (D.id D.unitP) (D.leftUnitPInv (D.par A D.unitP))) (D.assocPInv D.unitP D.unitP (D.par A D.unitP)))
     (D.comp (D.parMap (D.leftUnitPInv (D.par D.unitP D.unitP)) (D.id (D.par A D.unitP)))
      (D.comp (D.parMap (D.parMap (D.id D.unitP) (D.comp (D.rightUnitP D.unitP) (D.comp (D.rightUnitTInv D.unitP) (D.rightUnitT D.unitP)))) (D.id (D.par A D.unitP)))
       (D.comp (D.parMap (D.leftUnitP D.unitP) (D.id (D.par A D.unitP))) (D.leftUnitP (D.par A D.unitP))))))) (D.rightUnitP A)) =
  D.leftUnitP A
 rw[D.rightUnitTInv_rightUnitT,D.comp_id,
  ←D.comp_assoc (D.rightUnitTInv (D.par D.unitP A)),←D.comp_assoc (D.rightUnitTInv (D.par D.unitP A)),
  ←D.comp_assoc (D.rightUnitTInv (D.par D.unitP A)),D.rightUnitTInv_rightUnitT,D.id_comp,
  D.comp_assoc (D.parMap (D.id D.unitP) (D.rightUnitPInv A)),
  ←D.comp_assoc (D.parMap (D.leftUnitPInv _) (D.id _)),←D.par_comp,D.id_comp,
  ←D.comp_assoc (D.parMap _ (D.id _)) (D.parMap (D.leftUnitP _) (D.id _)),←D.par_comp,D.id_comp,
  D.comp_assoc (D.leftUnitPInv (D.par D.unitP D.unitP)),D.leftUnitP_nat,
  ←D.comp_assoc (D.leftUnitPInv _),D.leftUnitPInv_leftUnitP,D.id_comp]
 have htri:D.comp (D.parMap (D.id D.unitP) (D.leftUnitPInv (D.par A D.unitP)))
   (D.comp (D.assocPInv D.unitP D.unitP (D.par A D.unitP))
    (D.parMap (D.rightUnitP D.unitP) (D.id (D.par A D.unitP)))) =
   D.id (D.par D.unitP (D.par A D.unitP)):=by
  rw[←D.triangleP,←D.comp_assoc (D.assocPInv D.unitP D.unitP _),D.assocPInv_assocP,D.id_comp,
   ←D.par_comp,D.id_comp,D.leftUnitPInv_leftUnitP,D.par_id]
 rw[D.comp_assoc (D.parMap (D.id D.unitP) (D.leftUnitPInv _)),
  ←D.comp_assoc (D.assocPInv D.unitP D.unitP _),
  ←D.comp_assoc (D.parMap (D.id D.unitP) (D.leftUnitPInv _)),htri,D.id_comp,
  ←D.comp_assoc (D.parMap (D.id D.unitP) (D.rightUnitPInv A)),
  D.leftUnitP_nat,D.comp_assoc (D.leftUnitP A),D.rightUnitPInv_rightUnitP,D.comp_id]
lemma g7 (A:D.Ob) :
  y3 D (w1 (z8 D) A)=D.rightUnitP A:=by
 have h0:w1 (z8 D) A =
   D.comp (q6 D A D.unitP) (D.parMap (D.id A) (D.comp (D.rightUnitP D.unitP) (D.comp (D.rightUnitTInv D.unitP) (b3 D)))) :=
  xu D (q6 D A D.unitP) (b3 D)
 change D.comp (D.rightUnitTInv (D.par A D.unitP)) (D.comp (w1 (z8 D) A) (D.rightUnitP A))=D.rightUnitP A
 rw[h0]
 clear h0
 change D.comp (D.rightUnitTInv (D.par A D.unitP))
   (D.comp (D.comp (D.comp (D.rightUnitT (D.par A D.unitP)) (D.parMap (D.id A) (D.rightUnitPInv D.unitP)))
    (D.parMap (D.id A) (D.comp (D.rightUnitP D.unitP) (D.comp (D.rightUnitTInv D.unitP) (D.rightUnitT D.unitP))))) (D.rightUnitP A)) =
  D.rightUnitP A
 rw[D.rightUnitTInv_rightUnitT,D.comp_id,
  ←D.comp_assoc (D.rightUnitTInv (D.par A D.unitP)),←D.comp_assoc (D.rightUnitTInv (D.par A D.unitP)),
  ←D.comp_assoc (D.rightUnitTInv (D.par A D.unitP)),D.rightUnitTInv_rightUnitT,D.id_comp,
  ←D.par_comp,D.id_comp,D.rightUnitPInv_rightUnitP,D.par_id,D.id_comp]
lemma c6 (A B C:D.Ob) :
  y3 D (x9 (z8 D) A B C)=D.distL A B C:=by
 let t:D.Hom (tensList D [D.tens A (D.par B C)]) (parList D [D.par (D.tens A B) C]) :=
  x9 (z8 D) A B C
 have hm:z9 D (Γ:=[A,D.par B C]) (Δ₁:=[]) (Δ₂:=[]) (Psi:=[D.tens A B,C])
   (z3 D (Γ:=[A,D.par B C]) (S₁:=[]) (S₂:=[]) (Psi:=[D.par (D.tens A B) C]) (q5 D A (D.par B C)) t)
   (q6 D (D.tens A B) C) =
   s2 D (S₁:=[A]) (Δ₂:=[C]) (q6 D B C) (q5 D A B) :=
  e8 (z8 D) A B C
 have h1:=n9 D (q5 D A (D.par B C)) t
 have h2:=m9 D (z3 D (Γ:=[A,D.par B C]) (S₁:=[]) (S₂:=[]) (Psi:=[D.par (D.tens A B) C]) (q5 D A (D.par B C)) t) (q6 D (D.tens A B) C)
 have hm1:D.comp (D.comp (D.comp (D.comp (q5 D A (D.par B C)) (D.rightUnitP (D.tens A (D.par B C))))
    (D.comp (D.rightUnitTInv (D.tens A (D.par B C))) t)) (D.rightUnitP (D.par (D.tens A B) C)))
   (D.comp (D.rightUnitTInv (D.par (D.tens A B) C)) (q6 D (D.tens A B) C)) =
   s2 D (S₁:=[A]) (Δ₂:=[C]) (q6 D B C) (q5 D A B):=by
  rw[←h1,←h2,hm]
 clear hm h1 h2
 have hRHS:s2 D (S₁:=[A]) (Δ₂:=[C]) (q6 D B C) (q5 D A B) =
   D.comp (D.tensMap (D.id A) (D.rightUnitT (D.par B C)))
    (D.comp (D.distL A B C) (D.parMap (D.id (D.tens A B)) (D.rightUnitPInv C))):=by
  change D.comp
    (D.comp (D.tensMap (D.id A) (D.leftUnitTInv (D.tens (D.par B C) D.unitT)))
     (D.assocTInv A D.unitT (D.tens (D.par B C) D.unitT)))
    (D.comp
     (D.tensMap (D.id (D.tens A D.unitT))
      (D.comp (D.rightUnitT (D.par B C)) (D.parMap (D.id B) (D.rightUnitPInv C))))
     (D.comp (D.distL (D.tens A D.unitT) B (D.par C D.unitP))
      (D.comp
       (D.parMap
        (D.comp (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv B))
         (D.comp
          (D.comp (D.assocT A D.unitT (D.tens B D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens B D.unitT))))
          (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitPInv (D.tens A B)))))
        (D.id (D.par C D.unitP)))
       (D.comp (D.assocP (D.tens A B) D.unitP (D.par C D.unitP))
        (D.parMap (D.id (D.tens A B)) (D.leftUnitP (D.par C D.unitP)))))))=_
  have hstep3:D.comp (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv B))
    (D.comp (D.comp (D.assocT A D.unitT (D.tens B D.unitT)) (D.tensMap (D.id A) (D.leftUnitT (D.tens B D.unitT))))
     (D.comp (D.tensMap (D.id A) (D.rightUnitT B)) (D.rightUnitPInv (D.tens A B)))) =
    D.comp (D.tensMap (D.rightUnitT A) (D.id B)) (D.rightUnitPInv (D.tens A B)):=by
   rw[D.comp_assoc (D.assocT A D.unitT _),
    ←D.comp_assoc (D.tensMap (D.id A) (D.leftUnitT _)) (D.tensMap (D.id A) (D.rightUnitT B)),
    ←D.tens_comp,D.id_comp,←D.leftUnitT_nat (D.rightUnitT B),
    c2 D (D.tensMap (D.id D.unitT) (D.rightUnitT B)) (D.leftUnitT B),
    ←D.comp_assoc (D.assocT A D.unitT _),
    ←D.comp_assoc (D.assocT A D.unitT _),
    ←D.assocT_nat (D.id A) (D.id D.unitT) (D.rightUnitT B),
    D.comp_assoc (D.tensMap (D.tensMap (D.id A) (D.id D.unitT)) (D.rightUnitT B)),
    D.comp_assoc (D.tensMap (D.tensMap (D.id A) (D.id D.unitT)) (D.rightUnitT B)),
    ←D.comp_assoc (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitTInv B)),
    ←D.tens_comp,D.tens_id,D.id_comp,D.rightUnitTInv_rightUnitT,D.tens_id,D.id_comp,
    D.triangleT]
  rw[hstep3]
  have hpar:D.comp (D.parMap (D.comp (D.tensMap (D.rightUnitT A) (D.id B)) (D.rightUnitPInv (D.tens A B))) (D.id (D.par C D.unitP)))
    (D.comp (D.assocP (D.tens A B) D.unitP (D.par C D.unitP)) (D.parMap (D.id (D.tens A B)) (D.leftUnitP (D.par C D.unitP)))) =
    D.parMap (D.tensMap (D.rightUnitT A) (D.id B)) (D.id (D.par C D.unitP)):=by
   rw[xr D (D.tensMap (D.rightUnitT A) (D.id B)) (D.rightUnitPInv (D.tens A B)),
    D.comp_assoc (D.parMap (D.tensMap _ _) _)]
   have htri:D.comp (D.parMap (D.rightUnitPInv (D.tens A B)) (D.id (D.par C D.unitP)))
     (D.comp (D.assocP (D.tens A B) D.unitP (D.par C D.unitP))
      (D.parMap (D.id (D.tens A B)) (D.leftUnitP (D.par C D.unitP)))) =
     D.id (D.par (D.tens A B) (D.par C D.unitP)):=by
    rw[D.triangleP,←D.par_comp,D.rightUnitPInv_rightUnitP,D.id_comp,D.par_id]
   rw[htri,D.comp_id]
  rw[hpar]
  rw[c2 D (D.rightUnitT (D.par B C)) (D.parMap (D.id B) (D.rightUnitPInv C)),
   D.comp_assoc (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitT (D.par B C))),
   ←D.comp_assoc (D.tensMap (D.id _) (D.parMap (D.id B) (D.rightUnitPInv C))) (D.distL _ B (D.par C D.unitP)),
   D.distL_nat (D.id (D.tens A D.unitT)) (D.id B) (D.rightUnitPInv C),
   D.tens_id,D.comp_assoc (D.distL (D.tens A D.unitT) B C),
   ←D.par_comp,D.id_comp,D.comp_id]
  have hpar2:D.parMap (D.tensMap (D.rightUnitT A) (D.id B)) (D.rightUnitPInv C) =
    D.comp (D.parMap (D.tensMap (D.rightUnitT A) (D.id B)) (D.id C)) (D.parMap (D.id (D.tens A B)) (D.rightUnitPInv C)):=by
   rw[←D.par_comp,D.comp_id,D.id_comp]
  rw[hpar2,←D.comp_assoc (D.distL (D.tens A D.unitT) B C),
   ←D.distL_nat (D.rightUnitT A) (D.id B) (D.id C),D.par_id,
   ←D.comp_assoc (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitT (D.par B C))),
   ←D.comp_assoc (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitT (D.par B C))),
   ←D.tens_comp,D.id_comp,D.comp_id,
   ]
  have htriT:D.comp (D.tensMap (D.id A) (D.leftUnitTInv (D.par B C)))
    (D.comp (D.assocTInv A D.unitT (D.par B C)) (D.tensMap (D.rightUnitT A) (D.id (D.par B C)))) =
    D.id (D.tens A (D.par B C)):=by
   rw[←D.triangleT,←D.comp_assoc (D.assocTInv A D.unitT _),D.assocTInv_assocT,D.id_comp,
    ←D.tens_comp,D.id_comp,D.leftUnitTInv_leftUnitT,D.tens_id]
  have hfront:D.comp (D.comp (D.tensMap (D.id A) (D.leftUnitTInv (D.tens (D.par B C) D.unitT)))
     (D.assocTInv A D.unitT (D.tens (D.par B C) D.unitT)))
     (D.tensMap (D.rightUnitT A) (D.rightUnitT (D.par B C))) =
    D.tensMap (D.id A) (D.rightUnitT (D.par B C)):=by
   have hsp:D.tensMap (D.rightUnitT A) (D.rightUnitT (D.par B C)) =
     D.comp (D.tensMap (D.id (D.tens A D.unitT)) (D.rightUnitT (D.par B C)))
      (D.tensMap (D.rightUnitT A) (D.id (D.par B C))):=by
    rw[←D.tens_comp,D.id_comp,D.comp_id]
   rw[hsp,D.comp_assoc (D.tensMap (D.id A) (D.leftUnitTInv _)),
    ←D.comp_assoc (D.assocTInv A D.unitT _),
    ←D.tens_id A D.unitT,
    ←p8 D (D.id A) (D.id D.unitT) (D.rightUnitT (D.par B C)),
    D.comp_assoc (D.tensMap (D.id A) (D.tensMap (D.id D.unitT) _)),
    ←D.comp_assoc (D.tensMap (D.id A) (D.leftUnitTInv _)),
    ←D.tens_comp,D.id_comp,
    yy D (D.rightUnitT (D.par B C)),
    c2 D (D.rightUnitT (D.par B C)) (D.leftUnitTInv (D.par B C)),
    D.comp_assoc (D.tensMap (D.id A) (D.rightUnitT (D.par B C))),htriT,D.comp_id]
  rw[D.comp_assoc (D.tensMap (D.rightUnitT A) (D.rightUnitT (D.par B C))),
   ←D.comp_assoc (D.comp (D.tensMap (D.id A) (D.leftUnitTInv _)) _),hfront]
 rw[hRHS] at hm1
 dsimp only[q5,q6,tensList,parList] at t hm1
 rw[D.comp_assoc (D.tensMap (D.id A) (D.rightUnitT (D.par B C))),D.rightUnitPInv_rightUnitP,D.comp_id,
  ←D.comp_assoc (D.rightUnitTInv (D.par (D.tens A B) C)),D.rightUnitTInv_rightUnitT,D.id_comp] at hm1
 rw[D.comp_assoc (D.tensMap (D.id A) (D.rightUnitT (D.par B C))),
  D.comp_assoc (D.tensMap (D.id A) (D.rightUnitT (D.par B C))),
  D.comp_assoc (D.rightUnitTInv (D.tens A (D.par B C)))] at hm1
 exact n6 D (k3 D hm1)
lemma c7 (A B C:D.Ob) :
  y3 D (w3 (z8 D) A B C)=D.distR A B C:=by
 let t:D.Hom (tensList D [D.tens (D.par A B) C]) (parList D [D.par A (D.tens B C)]) :=
  w3 (z8 D) A B C
 have hm:z9 D (Γ:=[D.par A B,C]) (Δ₁:=[]) (Δ₂:=[]) (Psi:=[A,D.tens B C])
   (z3 D (Γ:=[D.par A B,C]) (S₁:=[]) (S₂:=[]) (Psi:=[D.par A (D.tens B C)]) (q5 D (D.par A B) C) t)
   (q6 D A (D.tens B C)) =
   s3 D (Δ₁:=[A]) (S₂:=[C]) (q6 D A B) (q5 D B C) :=
  e9 (z8 D) A B C
 have h1:=n9 D (q5 D (D.par A B) C) t
 have h2:=m9 D (z3 D (Γ:=[D.par A B,C]) (S₁:=[]) (S₂:=[]) (Psi:=[D.par A (D.tens B C)]) (q5 D (D.par A B) C) t) (q6 D A (D.tens B C))
 have hm1:D.comp (D.comp (D.comp (D.comp (q5 D (D.par A B) C) (D.rightUnitP (D.tens (D.par A B) C)))
    (D.comp (D.rightUnitTInv (D.tens (D.par A B) C)) t)) (D.rightUnitP (D.par A (D.tens B C))))
   (D.comp (D.rightUnitTInv (D.par A (D.tens B C))) (q6 D A (D.tens B C))) =
   s3 D (Δ₁:=[A]) (S₂:=[C]) (q6 D A B) (q5 D B C):=by
  rw[←h1,←h2,hm]
 clear hm h1 h2
 have hRHS:s3 D (Δ₁:=[A]) (S₂:=[C]) (q6 D A B) (q5 D B C) =
   D.comp (D.tensMap (D.id (D.par A B)) (D.rightUnitT C))
    (D.comp (D.distR A B C) (D.parMap (D.id A) (D.rightUnitPInv (D.tens B C)))):=by
  change D.comp
    (D.comp (D.tensMap (D.id (D.par A B)) (D.leftUnitTInv (D.tens C D.unitT)))
     (D.assocTInv (D.par A B) D.unitT (D.tens C D.unitT)))
    (D.comp
     (D.tensMap
      (D.comp (D.comp (D.rightUnitT (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B)))
       (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par B D.unitP)))
        (D.assocPInv A D.unitP (D.par B D.unitP))))
      (D.id (D.tens C D.unitT)))
     (D.comp
      (D.tensMap (D.parMap (D.id (D.par A D.unitP)) (D.rightUnitP B)) (D.id (D.tens C D.unitT)))
      (D.comp (D.distR (D.par A D.unitP) B (D.tens C D.unitT))
       (D.comp
        (D.parMap (D.id (D.par A D.unitP))
         (D.comp (D.tensMap (D.id B) (D.rightUnitT C)) (D.rightUnitPInv (D.tens B C))))
        (D.comp (D.assocP A D.unitP (D.par (D.tens B C) D.unitP))
         (D.parMap (D.id A) (D.leftUnitP (D.par (D.tens B C) D.unitP))))))))=_
  have hstep12:D.comp (D.parMap (D.id A) (D.rightUnitPInv B))
    (D.comp (D.comp (D.parMap (D.id A) (D.leftUnitPInv (D.par B D.unitP))) (D.assocPInv A D.unitP (D.par B D.unitP)))
     (D.parMap (D.id (D.par A D.unitP)) (D.rightUnitP B))) =
    D.parMap (D.rightUnitPInv A) (D.id B):=by
   rw[D.comp_assoc (D.parMap (D.id A) (D.leftUnitPInv _)),
    ←D.par_id A D.unitP,
    ←o1 D (D.id A) (D.id D.unitP) (D.rightUnitP B),
    ←D.comp_assoc (D.parMap (D.id A) (D.leftUnitPInv _)),
    ←D.par_comp,D.id_comp,vr D (D.rightUnitP B),
    ←D.comp_assoc (D.parMap (D.id A) (D.rightUnitPInv B)),
    ←D.par_comp,D.id_comp,←D.comp_assoc (D.rightUnitPInv B),
    D.rightUnitPInv_rightUnitP,D.id_comp]
   have htri:D.comp (D.parMap (D.id A) (D.leftUnitPInv B)) (D.assocPInv A D.unitP B) =
     D.parMap (D.rightUnitPInv A) (D.id B):=by
    have h1:=congrArg (fun k=>D.comp (D.parMap (D.rightUnitPInv A) (D.id B)) k) (D.triangleP A B).symm
    rw[←D.par_comp,D.rightUnitPInv_rightUnitP,D.id_comp,D.par_id] at h1
    have h2:=congrArg (fun k=>D.comp k (D.comp (D.parMap (D.id A) (D.leftUnitPInv B)) (D.assocPInv A D.unitP B))) h1.symm
    rw[D.id_comp,D.comp_assoc (D.parMap (D.rightUnitPInv A) (D.id B)),
     D.comp_assoc (D.assocP A D.unitP B),
     ←D.comp_assoc (D.parMap (D.id A) (D.leftUnitP B)),
     ←D.par_comp,D.id_comp,D.leftUnitP_inv,D.par_id,D.id_comp,
     D.assocP_inv,D.comp_id] at h2
    exact h2.symm
   exact htri
  rw[←D.comp_assoc (D.tensMap _ (D.id _)) (D.tensMap _ (D.id _)),←D.tens_comp,D.id_comp,
   D.comp_assoc (D.comp (D.rightUnitT (D.par A B)) (D.parMap (D.id A) (D.rightUnitPInv B))),
   D.comp_assoc (D.rightUnitT (D.par A B)),hstep12,
   up D (D.tensMap (D.id B) (D.rightUnitT C)) (D.rightUnitPInv (D.tens B C))]
  have htriT:D.comp (D.tensMap (D.id (D.par A B)) (D.leftUnitTInv (D.tens C D.unitT)))
    (D.comp (D.assocTInv (D.par A B) D.unitT (D.tens C D.unitT))
     (D.tensMap (D.rightUnitT (D.par A B)) (D.id (D.tens C D.unitT)))) =
    D.id (D.tens (D.par A B) (D.tens C D.unitT)):=by
   rw[←D.triangleT,←D.comp_assoc (D.assocTInv (D.par A B) D.unitT _),D.assocTInv_assocT,D.id_comp,
    ←D.tens_comp,D.id_comp,D.leftUnitTInv_leftUnitT,D.tens_id]
  have hswap:D.tensMap (D.parMap (D.rightUnitPInv A) (D.id B)) (D.rightUnitT C) =
    D.comp (D.tensMap (D.id (D.par A B)) (D.rightUnitT C))
     (D.tensMap (D.parMap (D.rightUnitPInv A) (D.id B)) (D.id C)):=by
   rw[←D.tens_comp,D.id_comp,D.comp_id]
  rw[yo D (D.rightUnitT (D.par A B)) (D.parMap (D.rightUnitPInv A) (D.id B)),
   D.comp_assoc (D.tensMap (D.rightUnitT (D.par A B)) (D.id _)),
   D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.leftUnitTInv _)),
   ←D.comp_assoc (D.assocTInv (D.par A B) D.unitT _) (D.tensMap (D.rightUnitT (D.par A B)) _),
   ←D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.leftUnitTInv _)),htriT,D.id_comp,
   ←D.comp_assoc (D.distR (D.par A D.unitP) B (D.tens C D.unitT)),
   ←D.comp_assoc (D.distR (D.par A D.unitP) B (D.tens C D.unitT)),
   ←D.distR_nat (D.id (D.par A D.unitP)) (D.id B) (D.rightUnitT C),D.par_id,
   D.comp_assoc (D.tensMap (D.id (D.par (D.par A D.unitP) B)) (D.rightUnitT C)),
   ←D.comp_assoc (D.tensMap (D.parMap (D.rightUnitPInv A) (D.id B)) (D.id _)),
   ←D.comp_assoc (D.tensMap (D.parMap (D.rightUnitPInv A) (D.id B)) (D.id _)),
   ←D.tens_comp,D.comp_id,D.id_comp,
   hswap,
   D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.rightUnitT C)),
   ←D.comp_assoc (D.tensMap (D.parMap (D.rightUnitPInv A) (D.id B)) (D.id C)),
   D.distR_nat (D.rightUnitPInv A) (D.id B) (D.id C),D.tens_id,
   D.comp_assoc (D.distR A B C),
   ←D.par_comp,D.comp_id,D.id_comp]
  have hp:D.parMap (D.rightUnitPInv A) (D.rightUnitPInv (D.tens B C)) =
    D.comp (D.parMap (D.id A) (D.rightUnitPInv (D.tens B C)))
     (D.parMap (D.rightUnitPInv A) (D.id (D.par (D.tens B C) D.unitP))):=by
   rw[←D.par_comp,D.id_comp,D.comp_id]
  have htriP:D.comp (D.parMap (D.rightUnitPInv A) (D.id (D.par (D.tens B C) D.unitP)))
    (D.comp (D.assocP A D.unitP (D.par (D.tens B C) D.unitP))
     (D.parMap (D.id A) (D.leftUnitP (D.par (D.tens B C) D.unitP)))) =
    D.id (D.par A (D.par (D.tens B C) D.unitP)):=by
   rw[D.triangleP,←D.par_comp,D.rightUnitPInv_rightUnitP,D.id_comp,D.par_id]
  rw[hp,D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.rightUnitT C)),
   D.comp_assoc (D.distR A B C),D.comp_assoc (D.parMap (D.id A) _),htriP,D.comp_id]
 rw[hRHS] at hm1
 dsimp only[q5,q6,tensList,parList] at t hm1
 rw[D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.rightUnitT C)),D.rightUnitPInv_rightUnitP,D.comp_id,
  ←D.comp_assoc (D.rightUnitTInv (D.par A (D.tens B C))),D.rightUnitTInv_rightUnitT,D.id_comp] at hm1
 rw[D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.rightUnitT C)),
  D.comp_assoc (D.tensMap (D.id (D.par A B)) (D.rightUnitT C)),
  D.comp_assoc (D.rightUnitTInv (D.tens (D.par A B) C))] at hm1
 exact n6 D (k3 D hm1)
def d0:LDCFunctor (underlyingLDC (z8 D)) D where
 onOb:=id
 onOb_tens _ _:=rfl
 onOb_unitT:=rfl
 onOb_par _ _:=rfl
 onOb_unitP:=rfl
 onHom:=y3 D
 map_id:=i4 D
 map_comp:=k4 D
 map_tensMap:=e6 D
 map_parMap:=d3 D
 map_assocT:=d4 D
 map_leftUnitT:=f5 D
 map_rightUnitT:=g6 D
 map_assocP:=d5 D
 map_leftUnitP:=f6 D
 map_rightUnitP:=g7 D
 map_distL:=c6 D
 map_distR:=c7 D
def a3:LDCFunctor D (underlyingLDC (z8 D)) where
 onOb:=id
 onOb_tens _ _:=rfl
 onOb_unitT:=rfl
 onOb_par _ _:=rfl
 onOb_unitP:=rfl
 onHom:=r7 D
 map_id A:=s1 D ((u2 D (D.id A)).trans (i4 D A).symm)
 map_comp f g:=s1 D
  ((u2 D (D.comp f g)).trans
   ((congrArg₂ D.comp (u2 D f).symm (u2 D g).symm).trans
    (k4 D (r7 D f) (r7 D g)).symm))
 map_tensMap f g:=s1 D
  ((u2 D (D.tensMap f g)).trans
   ((congrArg₂ D.tensMap (u2 D f).symm (u2 D g).symm).trans
    (e6 D (r7 D f) (r7 D g)).symm))
 map_parMap f g:=s1 D
  ((u2 D (D.parMap f g)).trans
   ((congrArg₂ D.parMap (u2 D f).symm (u2 D g).symm).trans
    (d3 D (r7 D f) (r7 D g)).symm))
 map_assocT A B C:=s1 D ((u2 D (D.assocT A B C)).trans (d4 D A B C).symm)
 map_leftUnitT A:=s1 D ((u2 D (D.leftUnitT A)).trans (f5 D A).symm)
 map_rightUnitT A:=s1 D ((u2 D (D.rightUnitT A)).trans (g6 D A).symm)
 map_assocP A B C:=s1 D ((u2 D (D.assocP A B C)).trans (d5 D A B C).symm)
 map_leftUnitP A:=s1 D ((u2 D (D.leftUnitP A)).trans (f6 D A).symm)
 map_rightUnitP A:=s1 D ((u2 D (D.rightUnitP A)).trans (g7 D A).symm)
 map_distL A B C:=s1 D ((u2 D (D.distL A B C)).trans (c6 D A B C).symm)
 map_distR A B C:=s1 D ((u2 D (D.distR A B C)).trans (c7 D A B C).symm)
def tp:LDCIso (underlyingLDC (z8 D)) D where
 toFun:=d0 D
 invFun:=a3 D
 left_inv:=by
  dsimp only[compLDCFunctor,idLDCFunctor,d0,a3]
  congr 1
  funext A B f
  exact a2 D f
 right_inv:=by
  dsimp only[compLDCFunctor,idLDCFunctor,d0,a3]
  congr 1
  funext A B f
  exact u2 D f
end
section
variable (C:Polygraph)
variable (E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop)
def xp {α β γ:Type _} {r:α->α->Prop} {s:β->β->Prop}
  (f:α->β->γ)
  (hf₁:∀ a b₁ b₂,s b₁ b₂->f a b₁=f a b₂)
  (hf₂:∀ a₁ a₂ b,r a₁ a₂->f a₁ b=f a₂ b) :
  Quot r->Quot s->γ :=
 Quot.lift (fun a=>Quot.lift (f a) (hf₁ a))
  (fun _ _ ha=>funext fun q=>Quot.inductionOn q fun b=>hf₂ _ _ b ha)
lemma u4 {α β:Sort _} (h:α=β) (x:α):HEq (h.mp x) x:=by
 subst h;rfl
lemma x8 {α β:Sort _} (h:α=β) (x:β):HEq (h.mpr x) x:=by
 subst h;rfl
lemma z4 {α β γ:Sort _} (h₁:α=β) (h₂:γ=β) (x:α) :
  HEq (h₂.mpr (h₁.mp x)) x:=by
 subst h₁;subst h₂;rfl
lemma w5 {α:Sort _} {a b:α} {P:∀ x,a=x->Sort _}
  (h:a=b) (x:P a rfl) :
  HEq (@Eq.rec α a P x b h) x:=by
 subst h;rfl
lemma u3 {D:LDC} {A₁ A₂ B:D.Ob} (h:A₁=A₂) (f:D.Hom A₁ B) :
  HEq (h▸f:D.Hom A₂ B) f:=by
 subst h;rfl
lemma t9 {D:LDC} {A B₁ B₂:D.Ob} (h:B₁=B₂) (f:D.Hom A B₁) :
  HEq (h▸f:D.Hom A B₂) f:=by
 subst h;rfl
lemma wg {D:LDC} {Γ₁ Γ₂ Δ:List (z8 D).Ob} (h:Γ₁=Γ₂) (f:(z8 D).Poly Γ₁ Δ) :
  HEq (h▸f:(z8 D).Poly Γ₂ Δ) f:=by
 subst h;rfl
lemma wf {D:LDC} {Γ Δ₁ Δ₂:List (z8 D).Ob} (h:Δ₁=Δ₂) (f:(z8 D).Poly Γ Δ₁) :
  HEq (h▸f:(z8 D).Poly Γ Δ₂) f:=by
 subst h;rfl
def tn {Γ Δ₂ S₁:List (PNetOb C)} {X:PNetOb C} {Psi:List (PNetOb C)} :
  PNetHom C E Γ (X :: Δ₂)->PNetHom C E (S₁++[X]) Psi->PNetHom C E (S₁++Γ) (Psi++Δ₂) :=
 xp (fun f g=>Quot.mk _ (.cutL f g))
  (fun f _ _ hg=>Quot.sound (PNetEq.cong_cutL (PNetEq.refl f) hg))
  (fun _ _ g hf=>Quot.sound (PNetEq.cong_cutL hf (PNetEq.refl g)))
def tm {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)} :
  PNetHom C E Γ (Δ₁++[X])->PNetHom C E (X :: S₂) Psi->PNetHom C E (Γ++S₂) (Δ₁++Psi) :=
 xp (fun f g=>Quot.mk _ (.cutR f g))
  (fun f _ _ hg=>Quot.sound (PNetEq.cong_cutR (PNetEq.refl f) hg))
  (fun _ _ g hf=>Quot.sound (PNetEq.cong_cutR hf (PNetEq.refl g)))
def yw {Γ S₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)} :
  PNetHom C E Γ [X]->PNetHom C E (S₁++[X]++S₂) Psi->PNetHom C E (S₁++Γ++S₂) Psi :=
 xp (fun f g=>Quot.mk _ (.cutSingleOut f g))
  (fun f _ _ hg=>Quot.sound (PNetEq.cong_cutSingleOut (PNetEq.refl f) hg))
  (fun _ _ g hf=>Quot.sound (PNetEq.cong_cutSingleOut hf (PNetEq.refl g)))
def yn {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {Δ₂ Psi:List (PNetOb C)} :
  PNetHom C E Γ (Δ₁++[X]++Δ₂)->PNetHom C E [X] Psi->PNetHom C E Γ (Δ₁++Psi++Δ₂) :=
 xp (fun f g=>Quot.mk _ (.cutSingleIn f g))
  (fun f _ _ hg=>Quot.sound (PNetEq.cong_cutSingleIn (PNetEq.refl f) hg))
  (fun _ _ g hf=>Quot.sound (PNetEq.cong_cutSingleIn hf (PNetEq.refl g)))
def tw {A B:PNetOb C} {Γ₁ Γ₂ Δ:List (PNetOb C)} :
  PNetHom C E (Γ₁++[A,B]++Γ₂) Δ->PNetHom C E (Γ₁++[.tens A B]++Γ₂) Δ :=
 Quot.lift (fun f=>Quot.mk _ (.packTens f)) (fun _ _ hf=>Quot.sound (PNetEq.cong_packTens hf))
def ym {Γ₁ Γ₂ Δ:List (PNetOb C)} :
  PNetHom C E (Γ₁++Γ₂) Δ->PNetHom C E (Γ₁++[.unitT]++Γ₂) Δ :=
 Quot.lift (fun f=>Quot.mk _ (.insertUnitT f)) (fun _ _ hf=>Quot.sound (PNetEq.cong_insertUnitT hf))
def tl {A B:PNetOb C} {Γ Δ₁ Δ₂:List (PNetOb C)} :
  PNetHom C E Γ (Δ₁++[A,B]++Δ₂)->PNetHom C E Γ (Δ₁++[.par A B]++Δ₂) :=
 Quot.lift (fun f=>Quot.mk _ (.packPar f)) (fun _ _ hf=>Quot.sound (PNetEq.cong_packPar hf))
def yl {Γ Δ₁ Δ₂:List (PNetOb C)} :
  PNetHom C E Γ (Δ₁++Δ₂)->PNetHom C E Γ (Δ₁++[.unitP]++Δ₂) :=
 Quot.lift (fun f=>Quot.mk _ (.insertUnitP f)) (fun _ _ hf=>Quot.sound (PNetEq.cong_insertUnitP hf))
lemma p5 {Γ S₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)}
  {f:PNetHom C E Γ [X]} {g:PNetHom C E (S₁++[X]++S₂) Psi}
  {f':PNetTerm C Γ [X]} {g':PNetTerm C (S₁++[X]++S₂) Psi}
  (hf:f=Quot.mk _ f') (hg:g=Quot.mk _ g') :
  yw C E f g=Quot.mk _ (.cutSingleOut f' g'):=by
 subst hf;subst hg;rfl
lemma n0 {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {Δ₂ Psi:List (PNetOb C)}
  {f:PNetHom C E Γ (Δ₁++[X]++Δ₂)} {g:PNetHom C E [X] Psi}
  {f':PNetTerm C Γ (Δ₁++[X]++Δ₂)} {g':PNetTerm C [X] Psi}
  (hf:f=Quot.mk _ f') (hg:g=Quot.mk _ g') :
  yn C E f g=Quot.mk _ (.cutSingleIn f' g'):=by
 subst hf;subst hg;rfl
lemma c9 {Γ Δ₂ S₁:List (PNetOb C)} {X:PNetOb C} {Psi:List (PNetOb C)}
  {f:PNetHom C E Γ (X :: Δ₂)} {g:PNetHom C E (S₁++[X]) Psi}
  {f':PNetTerm C Γ (X :: Δ₂)} {g':PNetTerm C (S₁++[X]) Psi}
  (hf:f=Quot.mk _ f') (hg:g=Quot.mk _ g') :
  tn C E f g=Quot.mk _ (.cutL f' g'):=by
 subst hf;subst hg;rfl
lemma b0 {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)}
  {f:PNetHom C E Γ (Δ₁++[X])} {g:PNetHom C E (X :: S₂) Psi}
  {f':PNetTerm C Γ (Δ₁++[X])} {g':PNetTerm C (X :: S₂) Psi}
  (hf:f=Quot.mk _ f') (hg:g=Quot.mk _ g') :
  tm C E f g=Quot.mk _ (.cutR f' g'):=by
 subst hf;subst hg;rfl
lemma xm {Γ₁ Γ₂ Δ:List (PNetOb C)}
  {f:PNetHom C E (Γ₁++Γ₂) Δ} {f':PNetTerm C (Γ₁++Γ₂) Δ} (hf:f=Quot.mk _ f') :
  ym C E f=Quot.mk _ (.insertUnitT f'):=by
 subst hf;rfl
lemma xl {Γ Δ₁ Δ₂:List (PNetOb C)}
  {f:PNetHom C E Γ (Δ₁++Δ₂)} {f':PNetTerm C Γ (Δ₁++Δ₂)} (hf:f=Quot.mk _ f') :
  yl C E f=Quot.mk _ (.insertUnitP f'):=by
 subst hf;rfl
lemma o0 {Γ₁ Γ₂ Δ₁ Δ₂:List (PNetOb C)}
  (p:PNetHom C E Γ₂ Δ₂=PNetHom C E Γ₁ Δ₁)
  (q:PNetTerm C Γ₂ Δ₂=PNetTerm C Γ₁ Δ₁)
  (t:PNetTerm C Γ₁ Δ₁)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl))
  (hΔ:Δ₁=Δ₂:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl)) :
  p.mpr (@Quot.mk _ (@PNetEq C E _ _) t)=@Quot.mk _ (@PNetEq C E _ _) (q.mpr t):=by
 subst hΓ;subst hΔ;rfl
lemma k5 {Γ₁ Γ₂ Δ₁ Δ₂:List (PNetOb C)}
  (p:PNetHom C E Γ₁ Δ₁=PNetHom C E Γ₂ Δ₂)
  (q:PNetTerm C Γ₁ Δ₁=PNetTerm C Γ₂ Δ₂)
  (t:PNetTerm C Γ₁ Δ₁)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl))
  (hΔ:Δ₁=Δ₂:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl)) :
  p.mp (@Quot.mk _ (@PNetEq C E _ _) t)=@Quot.mk _ (@PNetEq C E _ _) (q.mp t):=by
 subst hΓ;subst hΔ;rfl
lemma n7 {Γ₁ Γ₃ Δ₁ Δ₃:List (PNetOb C)} {β γ:Type}
  (p₁:PNetHom C E Γ₁ Δ₁=β) (p₂:PNetHom C E Γ₃ Δ₃=β)
  (q₁:PNetTerm C Γ₁ Δ₁=γ) (q₂:PNetTerm C Γ₃ Δ₃=γ)
  (t:PNetTerm C Γ₁ Δ₁)
  (hΓ:Γ₁=Γ₃:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl))
  (hΔ:Δ₁=Δ₃:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl)) :
  p₂.mpr (p₁.mp (@Quot.mk _ (@PNetEq C E _ _) t))=@Quot.mk _ (@PNetEq C E _ _) (q₂.mpr (q₁.mp t)):=by
 subst hΓ;subst hΔ;subst p₁;subst q₁;rfl
lemma l0 {Γ₁ Γ₃ Δ₁ Δ₃:List (PNetOb C)} {β γ:Type}
  {q:PNetHom C E Γ₁ Δ₁} {t:PNetTerm C Γ₁ Δ₁} (hq:q=Quot.mk _ t)
  (p₁:PNetHom C E Γ₁ Δ₁=β) (p₂:PNetHom C E Γ₃ Δ₃=β)
  (q₁:PNetTerm C Γ₁ Δ₁=γ) (q₂:PNetTerm C Γ₃ Δ₃=γ)
  (hΓ:Γ₁=Γ₃:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl))
  (hΔ:Δ₁=Δ₃:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl)) :
  p₂.mpr (p₁.mp q)=@Quot.mk _ (@PNetEq C E _ _) (q₂.mpr (q₁.mp t)):=by
 subst hq;subst hΓ;subst hΔ;subst p₁;subst q₁;rfl
lemma yv {Γ₁ Γ₂ Δ:List (PNetOb C)} (h:Γ₁=Γ₂) (t:PNetTerm C Γ₁ Δ) :
  h▸(@Quot.mk _ (@PNetEq C E _ _) t)=@Quot.mk _ (@PNetEq C E _ _) (h▸t):=by
 subst h;rfl
lemma zk {Γ Δ₁ Δ₂:List (PNetOb C)} (h:Δ₁=Δ₂) (t:PNetTerm C Γ Δ₁) :
  h▸(@Quot.mk _ (@PNetEq C E _ _) t)=@Quot.mk _ (@PNetEq C E _ _) (h▸t):=by
 subst h;rfl
def v9:TwoTensorPolyCat where
 Ob:=PNetOb C
 Poly:=PNetHom C E
 id A:=Quot.mk _ (.id A)
 cutL:=tn C E
 cutR:=tm C E
 cutSingleOut:=yw C E
 cutSingleIn:=yn C E
 cutSingleOut_id_left g:=Quot.inductionOn g fun g=>Quot.sound (PNetEq.cutSingleOut_id_left g)
 cutSingleOut_id_right f:=Quot.inductionOn f fun f =>
  (Quot.sound (PNetEq.cutSingleOut_id_right f)).trans (o0 C E _ _ f).symm
 cutSingleIn_id_right f:=Quot.inductionOn f fun f=>Quot.sound (PNetEq.cutSingleIn_id_right f)
 cutSingleIn_id_left g:=Quot.inductionOn g fun g =>
  (Quot.sound (PNetEq.cutSingleIn_id_left g)).trans (o0 C E _ _ g).symm
 cutL_id_left g:=Quot.inductionOn g fun g =>
  (Quot.sound (PNetEq.cutL_id_left g)).trans (o0 C E _ _ g).symm
 cutL_id_right f:=Quot.inductionOn f fun f=>Quot.sound (PNetEq.cutL_id_right f)
 cutR_id_left g:=Quot.inductionOn g fun g=>Quot.sound (PNetEq.cutR_id_left g)
 cutR_id_right f:=Quot.inductionOn f fun f =>
  (Quot.sound (PNetEq.cutR_id_right f)).trans (o0 C E _ _ f).symm
 cutSingleOut_assoc_seq {Γ S₁ X S₂ Y Θ₁ Θ₂ Psi} f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (Quot.sound (PNetEq.cutSingleOut_assoc_seq (E:=E) f g h)).trans
    (Eq.symm (l0 C E
     (p5 C E (S₁:=Θ₁++S₁) (X:=X) (S₂:=S₂++Θ₂) rfl
      (n7 C E _ _ _ _ (PNetTerm.cutSingleOut g h) (by simp only[append_assoc]) rfl))
     _ _ _ _ (by simp only[append_assoc]) rfl))
 cutSingleOut_assoc_par {Γ₁ Γ₂ S₁ X S₂ Y S₃ Psi} f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h=>by
   refine (p5 C E rfl ?_).trans ((Quot.sound (PNetEq.cutSingleOut_assoc_par (E:=E) f g h)).trans ?_)
   ·
    exact l0 C E
     (p5 C E (S₁:=S₁) (X:=X) (S₂:=S₂++[Y]++S₃) rfl
      (n7 C E _ _ _ _ h (by simp only[append_assoc]) rfl))
     _ _ _ _ (by simp only[append_assoc]) rfl
   ·
    exact Eq.symm (l0 C E
     (p5 C E (S₁:=S₁) (X:=X) (S₂:=S₂++Γ₂++S₃) rfl
      (n7 C E _ _ _ _ (PNetTerm.cutSingleOut (S₁:=S₁++[X]++S₂) (S₂:=S₃) g h)
       (by simp only[append_assoc]) rfl))
     _ _ _ _ (by simp only[append_assoc]) rfl)
 cutSingleIn_assoc_seq f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (n0 C E (n7 C E _ _ _ _ _) rfl).trans
    ((Quot.sound (PNetEq.cutSingleIn_assoc_seq (E:=E) f g h)).trans (n7 C E _ _ _ _ _).symm)
 cutSingleIn_assoc_par {Γ Δ₁ X Δ₂ Y Δ₃ Psi₁ Psi₂} f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h=>by
   refine (n0 C E ?_ rfl).trans ((Quot.sound (PNetEq.cutSingleIn_assoc_par (E:=E) f g h)).trans ?_)
   ·
    exact l0 C E
     (n0 C E (Δ₁:=Δ₁) (X:=X) (Δ₂:=Δ₂++[Y]++Δ₃)
      (n7 C E _ _ _ _ f rfl (by simp only[append_assoc])) rfl)
     _ _ _ _ rfl (by simp only[append_assoc])
   ·
    exact Eq.symm (l0 C E
     (n0 C E (Δ₁:=Δ₁) (X:=X) (Δ₂:=Δ₂++Psi₂++Δ₃)
      (n7 C E _ _ _ _ (PNetTerm.cutSingleIn (Δ₁:=Δ₁++[X]++Δ₂) (Δ₂:=Δ₃) f h)
       rfl (by simp only[append_assoc])) rfl)
     _ _ _ _ rfl (by simp only[append_assoc]))
 cutSingleOut_cutSingleIn f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   Quot.sound (PNetEq.cutSingleOut_cutSingleIn f g h)
 tens:=.tens
 unitT:=.unitT
 par:=.par
 unitP:=.unitP
 m A B:=Quot.mk _ (.m A B)
 packTens:=tw C E
 uT:=Quot.mk _ .uT
 insertUnitT:=ym C E
 w A B:=Quot.mk _ (.w A B)
 packPar:=tl C E
 uP:=Quot.mk _ .uP
 insertUnitP:=yl C E
 m_packTens_cancel f:=Quot.inductionOn f fun f=>Quot.sound (PNetEq.m_packTens_cancel f)
 packTens_m_cancel g:=Quot.inductionOn g fun g=>Quot.sound (PNetEq.packTens_m_cancel g)
 uT_insertUnitT_cancel f:=Quot.inductionOn f fun f =>
  (Quot.sound (PNetEq.uT_insertUnitT_cancel f)).trans (o0 C E _ _ f).symm
 insertUnitT_uT_cancel g:=Quot.inductionOn g fun g =>
  (xm C E (k5 C E _ _ _)).trans (Quot.sound (PNetEq.insertUnitT_uT_cancel g))
 w_packPar_cancel f:=Quot.inductionOn f fun f=>Quot.sound (PNetEq.w_packPar_cancel f)
 packPar_w_cancel g:=Quot.inductionOn g fun g=>Quot.sound (PNetEq.packPar_w_cancel g)
 uP_insertUnitP_cancel f:=Quot.inductionOn f fun f =>
  (Quot.sound (PNetEq.uP_insertUnitP_cancel f)).trans (o0 C E _ _ f).symm
 insertUnitP_uP_cancel g:=Quot.inductionOn g fun g =>
  (xl C E (k5 C E _ _ _)).trans (Quot.sound (PNetEq.insertUnitP_uP_cancel g))
 cutL_cutSingleOut_left f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (c9 C E ((congrArg _ (p5 C E (S₂:=[]) rfl (o0 C E _ _ g))).trans (k5 C E _ _ _)) rfl).trans
    ((Quot.sound (PNetEq.cutL_cutSingleOut_left (E:=E) f g h)).trans
     ((congrArg _ (p5 C E (S₂:=[]) rfl (o0 C E _ _ _))).trans (k5 C E _ _ _)).symm)
 cutL_cutSingleIn_right f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (c9 C E rfl (k5 C E _ _ _)).trans (Quot.sound (PNetEq.cutL_cutSingleIn_right (E:=E) f g h))
 cutR_cutSingleOut_left f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (b0 C E (k5 C E _ _ _) rfl).trans (Quot.sound (PNetEq.cutR_cutSingleOut_left (E:=E) f g h))
 cutR_cutSingleIn_right f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (b0 C E rfl (k5 C E _ _ _)).trans
    ((Quot.sound (PNetEq.cutR_cutSingleIn_right (E:=E) f g h)).trans
     ((congrArg _ (n0 C E (o0 C E _ _ _) rfl)).trans (k5 C E _ _ _)).symm)
 cutL_assoc f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (Quot.sound (PNetEq.cutL_assoc (E:=E) f g h)).trans
    ((congrArg _ (c9 C E rfl (yv C E _ _))).trans (k5 C E _ _ _)).symm
 cutR_assoc f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (b0 C E (zk C E _ _) rfl).trans
    ((Quot.sound (PNetEq.cutR_assoc (E:=E) f g h)).trans (o0 C E _ _ _).symm)
 cutL_cutR_par f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (c9 C E rfl (yv C E _ _)).trans
    ((Quot.sound (PNetEq.cutL_cutR_par (E:=E) f g h)).trans (o0 C E _ _ _).symm)
 cutL_cutR_seq f g h :=
  Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>Quot.inductionOn h fun h =>
   (b0 C E (zk C E _ _) rfl).trans
    ((Quot.sound (PNetEq.cutL_cutR_seq (E:=E) f g h)).trans (o0 C E _ _ _).symm)
def PNetLDC:LDC:=underlyingLDC (v9 C E)
section
variable (D:LDC) {C:Polygraph}
variable {E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop}
variable (F₀:C.Ob->D.Ob) (F₁:∀{a b},C.Edge a b->D.Hom (F₀ a) (F₀ b))
lemma q9 {Γ₁ Γ₂ Δ₂₁ Δ₂₂ S₁₁ S₁₂:List D.Ob} {X:D.Ob} {Psi₁ Psi₂:List D.Ob}
  {f₁:D.Hom (tensList D Γ₁) (parList D (X :: Δ₂₁))}
  {f₂:D.Hom (tensList D Γ₂) (parList D (X :: Δ₂₂))}
  {g₁:D.Hom (tensList D (S₁₁++[X])) (parList D Psi₁)}
  {g₂:D.Hom (tensList D (S₁₂++[X])) (parList D Psi₂)}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hΔ:Δ₂₁=Δ₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hS:S₁₁=S₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hP:Psi₁=Psi₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (s2 D f₁ g₁) (s2 D f₂ g₂):=by
 subst hΓ;subst hΔ;subst hS;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma p0 {Γ₁ Γ₂ Δ₁₁ Δ₁₂:List D.Ob} {X:D.Ob} {S₂₁ S₂₂ Psi₁ Psi₂:List D.Ob}
  {f₁:D.Hom (tensList D Γ₁) (parList D (Δ₁₁++[X]))}
  {f₂:D.Hom (tensList D Γ₂) (parList D (Δ₁₂++[X]))}
  {g₁:D.Hom (tensList D (X :: S₂₁)) (parList D Psi₁)}
  {g₂:D.Hom (tensList D (X :: S₂₂)) (parList D Psi₂)}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hΔ:Δ₁₁=Δ₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hS:S₂₁=S₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hP:Psi₁=Psi₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (s3 D f₁ g₁) (s3 D f₂ g₂):=by
 subst hΓ;subst hΔ;subst hS;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma w2 {Γ₁ Γ₂ S₁₁ S₁₂:List D.Ob} {X:D.Ob} {S₂₁ S₂₂ Psi₁ Psi₂:List D.Ob}
  {f₁:D.Hom (tensList D Γ₁) (parList D [X])}
  {f₂:D.Hom (tensList D Γ₂) (parList D [X])}
  {g₁:D.Hom (tensList D (S₁₁++[X]++S₂₁)) (parList D Psi₁)}
  {g₂:D.Hom (tensList D (S₁₂++[X]++S₂₂)) (parList D Psi₂)}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hS₁:S₁₁=S₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hS₂:S₂₁=S₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hP:Psi₁=Psi₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (z3 D f₁ g₁) (z3 D f₂ g₂):=by
 subst hΓ;subst hS₁;subst hS₂;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma w7 {Γ₁ Γ₂ Δ₁₁ Δ₁₂:List D.Ob} {X:D.Ob} {Δ₂₁ Δ₂₂ Psi₁ Psi₂:List D.Ob}
  {f₁:D.Hom (tensList D Γ₁) (parList D (Δ₁₁++[X]++Δ₂₁))}
  {f₂:D.Hom (tensList D Γ₂) (parList D (Δ₁₂++[X]++Δ₂₂))}
  {g₁:D.Hom (tensList D [X]) (parList D Psi₁)}
  {g₂:D.Hom (tensList D [X]) (parList D Psi₂)}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hΔ₁:Δ₁₁=Δ₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hΔ₂:Δ₂₁=Δ₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hP:Psi₁=Psi₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (z9 D f₁ g₁) (z9 D f₂ g₂):=by
 subst hΓ;subst hΔ₁;subst hΔ₂;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma p6 {A B:D.Ob} {Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ Δ₁ Δ₂:List D.Ob}
  {f₁:D.Hom (tensList D (Γ₁₁++[A,B]++Γ₂₁)) (parList D Δ₁)}
  {f₂:D.Hom (tensList D (Γ₁₂++[A,B]++Γ₂₂)) (parList D Δ₂)}
  (hf:HEq f₁ f₂)
  (h1:Γ₁₁=Γ₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (h2:Γ₂₁=Γ₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hΔ:Δ₁=Δ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (q1 D f₁) (q1 D f₂):=by
 subst h1;subst h2;subst hΔ;cases eq_of_heq hf;rfl
lemma xk {Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ Δ₁ Δ₂:List D.Ob}
  {f₁:D.Hom (tensList D (Γ₁₁++Γ₂₁)) (parList D Δ₁)}
  {f₂:D.Hom (tensList D (Γ₁₂++Γ₂₂)) (parList D Δ₂)}
  (hf:HEq f₁ f₂)
  (h1:Γ₁₁=Γ₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (h2:Γ₂₁=Γ₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (hΔ:Δ₁=Δ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (t6 D f₁) (t6 D f₂):=by
 subst h1;subst h2;subst hΔ;cases eq_of_heq hf;rfl
lemma m3 {A B:D.Ob} {Γ₁ Γ₂ Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂:List D.Ob}
  {f₁:D.Hom (tensList D Γ₁) (parList D (Δ₁₁++[A,B]++Δ₂₁))}
  {f₂:D.Hom (tensList D Γ₂) (parList D (Δ₁₂++[A,B]++Δ₂₂))}
  (hf:HEq f₁ f₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (h1:Δ₁₁=Δ₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (h2:Δ₂₁=Δ₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (q7 D f₁) (q7 D f₂):=by
 subst hΓ;subst h1;subst h2;cases eq_of_heq hf;rfl
lemma xj {Γ₁ Γ₂ Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂:List D.Ob}
  {f₁:D.Hom (tensList D Γ₁) (parList D (Δ₁₁++Δ₂₁))}
  {f₂:D.Hom (tensList D Γ₂) (parList D (Δ₁₂++Δ₂₂))}
  (hf:HEq f₁ f₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (h1:Δ₁₁=Δ₁₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm)))
  (h2:Δ₂₁=Δ₂₂:=by first | rfl | (simp only[map_append,map_cons,map_nil,append_assoc,nil_append,append_nil];try (first | rfl | exact append_assoc _ _ _ | exact (append_assoc _ _ _).symm))) :
  HEq (t7 D f₁) (t7 D f₂):=by
 subst hΓ;subst h1;subst h2;cases eq_of_heq hf;rfl
lemma x0 {Γ₁ Γ₂ Δ₁ Δ₂:List (PNetOb C)}
  {t₁:PNetTerm C Γ₁ Δ₁} {t₂:PNetTerm C Γ₂ Δ₂} (ht:HEq t₁ t₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl))
  (hΔ:Δ₁=Δ₂:=by first | rfl | (simp only[nil_append,append_nil,append_assoc];try rfl)) :
  HEq (evalPNetTerm D F₀ F₁ t₁) (evalPNetTerm D F₀ F₁ t₂):=by
 subst hΓ;subst hΔ;cases eq_of_heq ht;rfl
lemma s6 {Γ Δ₂ S₁:List (PNetOb C)} {X:PNetOb C} {Psi:List (PNetOb C)}
  (f:PNetTerm C Γ (X :: Δ₂)) (g:PNetTerm C (S₁++[X]) Psi) :
  HEq (evalPNetTerm D F₀ F₁ (.cutL f g))
   (s2 D (evalPNetTerm D F₀ F₁ f)
        ((by simp only[map_append];rfl:tensList D ((S₁++[X]).map (evalPNetOb D F₀)) =
          tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]))▸evalPNetTerm D F₀ F₁ g)):=by
 dsimp only[evalPNetTerm]
 exact (w5 _ _).trans (w5 _ _)
lemma s7 {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)}
  (f:PNetTerm C Γ (Δ₁++[X])) (g:PNetTerm C (X :: S₂) Psi) :
  HEq (evalPNetTerm D F₀ F₁ (.cutR f g))
   (s3 D
        ((by simp only[map_append];rfl:parList D ((Δ₁++[X]).map (evalPNetOb D F₀)) =
          parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]))▸evalPNetTerm D F₀ F₁ f)
    (evalPNetTerm D F₀ F₁ g)):=by
 dsimp only[evalPNetTerm]
 exact (w5 _ _).trans (w5 _ _)
lemma y4 {Γ S₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)}
  (f:PNetTerm C Γ [X]) (g:PNetTerm C (S₁++[X]++S₂) Psi) :
  HEq (evalPNetTerm D F₀ F₁ (.cutSingleOut f g))
   (z3 D (evalPNetTerm D F₀ F₁ f)
        ((by simp only[map_append];rfl:tensList D ((S₁++[X]++S₂).map (evalPNetOb D F₀)) =
          tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀)))▸evalPNetTerm D F₀ F₁ g)):=by
 dsimp only[evalPNetTerm]
 exact w5 _ _
lemma x6 {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {Δ₂ Psi:List (PNetOb C)}
  (f:PNetTerm C Γ (Δ₁++[X]++Δ₂)) (g:PNetTerm C [X] Psi) :
  HEq (evalPNetTerm D F₀ F₁ (.cutSingleIn f g))
   (z9 D
        ((by simp only[map_append];rfl:parList D ((Δ₁++[X]++Δ₂).map (evalPNetOb D F₀)) =
          parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++Δ₂.map (evalPNetOb D F₀)))▸evalPNetTerm D F₀ F₁ f)
    (evalPNetTerm D F₀ F₁ g)):=by
 dsimp only[evalPNetTerm]
 exact w5 _ _
lemma j3 {A B:PNetOb C} {Γ₁ Γ₂ Δ:List (PNetOb C)}
  (f:PNetTerm C (Γ₁++[A,B]++Γ₂) Δ) :
  HEq (evalPNetTerm D F₀ F₁ (.packTens f))
   (q1 D
        ((by simp only[map_append];rfl:tensList D ((Γ₁++[A,B]++Γ₂).map (evalPNetOb D F₀)) =
          tensList D (Γ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ A,evalPNetOb D F₀ B]++Γ₂.map (evalPNetOb D F₀)))▸evalPNetTerm D F₀ F₁ f)):=by
 dsimp only[evalPNetTerm]
 exact w5 _ _
lemma l1 {Γ₁ Γ₂ Δ:List (PNetOb C)}
  (f:PNetTerm C (Γ₁++Γ₂) Δ) :
  HEq (evalPNetTerm D F₀ F₁ (.insertUnitT f))
   (t6 D
        ((by simp only[map_append]:tensList D ((Γ₁++Γ₂).map (evalPNetOb D F₀)) =
          tensList D (Γ₁.map (evalPNetOb D F₀)++Γ₂.map (evalPNetOb D F₀)))▸evalPNetTerm D F₀ F₁ f)):=by
 dsimp only[evalPNetTerm]
 exact w5 _ _
lemma i5 {A B:PNetOb C} {Γ Δ₁ Δ₂:List (PNetOb C)}
  (f:PNetTerm C Γ (Δ₁++[A,B]++Δ₂)) :
  HEq (evalPNetTerm D F₀ F₁ (.packPar f))
   (q7 D
        ((by simp only[map_append];rfl:parList D ((Δ₁++[A,B]++Δ₂).map (evalPNetOb D F₀)) =
          parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ A,evalPNetOb D F₀ B]++Δ₂.map (evalPNetOb D F₀)))▸evalPNetTerm D F₀ F₁ f)):=by
 dsimp only[evalPNetTerm]
 exact w5 _ _
lemma j7 {Γ Δ₁ Δ₂:List (PNetOb C)}
  (f:PNetTerm C Γ (Δ₁++Δ₂)) :
  HEq (evalPNetTerm D F₀ F₁ (.insertUnitP f))
   (t7 D
        ((by simp only[map_append]:parList D ((Δ₁++Δ₂).map (evalPNetOb D F₀)) =
          parList D (Δ₁.map (evalPNetOb D F₀)++Δ₂.map (evalPNetOb D F₀)))▸evalPNetTerm D F₀ F₁ f)):=by
 dsimp only[evalPNetTerm]
 exact w5 _ _
lemma xe {Γ S₁:List (PNetOb C)} {X:PNetOb C} {S₂:List (PNetOb C)}
  {Y:PNetOb C} {Θ₁ Θ₂ Psi:List (PNetOb C)}
  (f:PNetTerm C Γ [X]) (g:PNetTerm C (S₁++[X]++S₂) [Y]) (h:PNetTerm C (Θ₁++[Y]++Θ₂) Psi) :
  evalPNetTerm D F₀ F₁ (.cutSingleOut (.cutSingleOut f g) h) =
   evalPNetTerm D F₀ F₁ (by
    have _t:=PNetTerm.cutSingleOut (S₁:=Θ₁++S₁) (S₂:=S₂++Θ₂) f
     (by have _u:=PNetTerm.cutSingleOut g h;simp only[append_assoc] at _u ⊢;exact _u)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 apply eq_of_heq
 have hg:tensList D ((S₁++[X]++S₂).map (evalPNetOb D F₀)) =
   tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀)):=by
  simp only[map_append];rfl
 have hh:tensList D ((Θ₁++[Y]++Θ₂).map (evalPNetOb D F₀)) =
   tensList D (Θ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]++Θ₂.map (evalPNetOb D F₀)):=by
  simp only[map_append];rfl
 have hAx:=(z8 D).cutSingleOut_assoc_seq (evalPNetTerm D F₀ F₁ f)
  (hg▸evalPNetTerm D F₀ F₁ g) (hh▸evalPNetTerm D F₀ F₁ h)
 refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
 ·
  exact (y4 D F₀ F₁ _ h).trans
   (w2 D
    ((y4 D F₀ F₁ f g).trans (w2 D HEq.rfl ((u3 _ _).trans (u3 hg (evalPNetTerm D F₀ F₁ g)).symm)))
    ((u3 _ _).trans (u3 hh (evalPNetTerm D F₀ F₁ h)).symm))
 ·
  refine (z4 _ _ _).trans ?_
  refine (w2 D HEq.rfl ?_).trans
   ((y4 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (z4 _ _ _)).symm)
  exact (z4 _ _ _).trans
   ((w2 D (u3 hg (evalPNetTerm D F₀ F₁ g))
    ((u3 hh (evalPNetTerm D F₀ F₁ h)).trans (u3 _ _).symm)).trans
    ((y4 D F₀ F₁ g h).symm.trans
     ((x0 D F₀ F₁ (z4 _ _ _)).symm.trans (u3 _ _).symm)))
lemma xd {Γ₁ Γ₂ S₁:List (PNetOb C)} {X:PNetOb C} {S₂:List (PNetOb C)}
  {Y:PNetOb C} {S₃ Psi:List (PNetOb C)}
  (f:PNetTerm C Γ₁ [X]) (g:PNetTerm C Γ₂ [Y]) (h:PNetTerm C (S₁++[X]++S₂++[Y]++S₃) Psi) :
  evalPNetTerm D F₀ F₁ (.cutSingleOut (S₁:=S₁++Γ₁++S₂) (S₂:=S₃) g
        (by have _t:=PNetTerm.cutSingleOut (S₁:=S₁) (S₂:=S₂++[Y]++S₃) f
              (by have _u:=h;simp only[append_assoc] at _u ⊢;exact _u)
            simp only[append_assoc] at _t ⊢;exact _t)) =
   evalPNetTerm D F₀ F₁ (by
    have _t:=PNetTerm.cutSingleOut (S₁:=S₁) (S₂:=S₂++Γ₂++S₃) f
          (by have _u:=PNetTerm.cutSingleOut (S₁:=S₁++[X]++S₂) (S₂:=S₃) g h
              simp only[append_assoc] at _u ⊢;exact _u)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 apply eq_of_heq
 have h0:tensList D ((S₁++[X]++S₂++[Y]++S₃).map (evalPNetOb D F₀)) =
   tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]++S₃.map (evalPNetOb D F₀)):=by
  simp only[map_append];rfl
 have hAx:=(z8 D).cutSingleOut_assoc_par (evalPNetTerm D F₀ F₁ f) (evalPNetTerm D F₀ F₁ g)
  (h0▸evalPNetTerm D F₀ F₁ h)
 refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
 ·
  refine (y4 D F₀ F₁ g _).trans (w2 D HEq.rfl ?_)
  refine (u3 _ _).trans ((x0 D F₀ F₁ (z4 _ _ _)).trans ((y4 D F₀ F₁ f _).trans ?_))
  refine (w2 D HEq.rfl ?_).trans (z4 _ _ _).symm
  exact (u3 _ _).trans ((x0 D F₀ F₁ (z4 _ _ _)).trans
   ((u3 h0 (evalPNetTerm D F₀ F₁ h)).symm.trans (z4 _ _ _).symm))
 ·
  refine (z4 _ _ _).trans ?_
  refine (w2 D HEq.rfl ?_).trans
   ((y4 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (z4 _ _ _)).symm)
  exact (z4 _ _ _).trans
   ((w2 D HEq.rfl ((u3 h0 (evalPNetTerm D F₀ F₁ h)).trans (u3 _ _).symm)).trans
    ((y4 D F₀ F₁ g h).symm.trans
     ((x0 D F₀ F₁ (z4 _ _ _)).symm.trans (u3 _ _).symm)))
lemma we {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {Δ₂:List (PNetOb C)}
  {Y:PNetOb C} {Θ₁ Θ₂ Psi:List (PNetOb C)}
  (f:PNetTerm C Γ (Δ₁++[X]++Δ₂)) (g:PNetTerm C [X] (Θ₁++[Y]++Θ₂)) (h:PNetTerm C [Y] Psi) :
  evalPNetTerm D F₀ F₁ (.cutSingleIn (Δ₁:=Δ₁++Θ₁) (Δ₂:=Θ₂++Δ₂)
    (by have _t:=PNetTerm.cutSingleIn f g;simp only[append_assoc] at _t ⊢;exact _t) h) =
   evalPNetTerm D F₀ F₁ (by
    have _t:=PNetTerm.cutSingleIn f (.cutSingleIn (Δ₁:=Θ₁) (Δ₂:=Θ₂) g h)
    simp only[append_assoc] at _t ⊢;exact _t):=by
 apply eq_of_heq
 have hf:parList D ((Δ₁++[X]++Δ₂).map (evalPNetOb D F₀)) =
   parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++Δ₂.map (evalPNetOb D F₀)):=by
  simp only[map_append];rfl
 have hg:parList D ((Θ₁++[Y]++Θ₂).map (evalPNetOb D F₀)) =
   parList D (Θ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]++Θ₂.map (evalPNetOb D F₀)):=by
  simp only[map_append];rfl
 have hAx:=(z8 D).cutSingleIn_assoc_seq (hf▸evalPNetTerm D F₀ F₁ f)
  (hg▸evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
 refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
 ·
  refine (x6 D F₀ F₁ _ h).trans (w7 D ?_ HEq.rfl)
  exact (t9 _ _).trans ((x0 D F₀ F₁ (z4 _ _ _)).trans
   ((x6 D F₀ F₁ f g).trans
    ((w7 D ((t9 _ _).trans (t9 hf (evalPNetTerm D F₀ F₁ f)).symm)
     (t9 hg (evalPNetTerm D F₀ F₁ g)).symm).trans (z4 _ _ _).symm)))
 ·
  refine (z4 _ _ _).trans ?_
  refine HEq.trans ?_ ((x6 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (z4 _ _ _)).symm)
  exact w7 D
   ((t9 hf (evalPNetTerm D F₀ F₁ f)).trans (t9 _ (evalPNetTerm D F₀ F₁ f)).symm)
   ((w7 D ((t9 hg (evalPNetTerm D F₀ F₁ g)).trans (t9 _ (evalPNetTerm D F₀ F₁ g)).symm) HEq.rfl).trans
    (x6 D F₀ F₁ g h).symm)
lemma wd {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {Δ₂:List (PNetOb C)}
  {Y:PNetOb C} {Δ₃ Psi₁ Psi₂:List (PNetOb C)}
  (f:PNetTerm C Γ (Δ₁++[X]++Δ₂++[Y]++Δ₃)) (g:PNetTerm C [X] Psi₁) (h:PNetTerm C [Y] Psi₂) :
  evalPNetTerm D F₀ F₁ (.cutSingleIn (Δ₁:=Δ₁++Psi₁++Δ₂) (Δ₂:=Δ₃)
        (by have _t:=PNetTerm.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂++[Y]++Δ₃)
              (by have _u:=f;simp only[append_assoc] at _u ⊢;exact _u) g
            simp only[append_assoc] at _t ⊢;exact _t) h) =
   evalPNetTerm D F₀ F₁ (by
    have _t:=PNetTerm.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂++Psi₂++Δ₃)
          (by have _u:=PNetTerm.cutSingleIn (Δ₁:=Δ₁++[X]++Δ₂) (Δ₂:=Δ₃) f h
              simp only[append_assoc] at _u ⊢;exact _u) g
    simp only[append_assoc] at _t ⊢;exact _t):=by
 apply eq_of_heq
 have h0:parList D ((Δ₁++[X]++Δ₂++[Y]++Δ₃).map (evalPNetOb D F₀)) =
   parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++Δ₂.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]++Δ₃.map (evalPNetOb D F₀)):=by
  simp only[map_append];rfl
 have hAx:=(z8 D).cutSingleIn_assoc_par (h0▸evalPNetTerm D F₀ F₁ f)
  (evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
 refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
 ·
  refine (x6 D F₀ F₁ _ h).trans (w7 D ?_ HEq.rfl)
  refine (t9 _ _).trans ((x0 D F₀ F₁ (z4 _ _ _)).trans ((x6 D F₀ F₁ _ g).trans ?_))
  refine (w7 D ?_ HEq.rfl).trans (z4 _ _ _).symm
  exact (t9 _ _).trans ((x0 D F₀ F₁ (z4 _ _ _)).trans
   ((t9 h0 (evalPNetTerm D F₀ F₁ f)).symm.trans (z4 _ _ _).symm))
 ·
  refine (z4 _ _ _).trans ?_
  refine (w7 D ?_ HEq.rfl).trans
   ((x6 D F₀ F₁ _ g).symm.trans (x0 D F₀ F₁ (z4 _ _ _)).symm)
  exact (z4 _ _ _).trans
   ((w7 D ((t9 h0 (evalPNetTerm D F₀ F₁ f)).trans (t9 _ _).symm) HEq.rfl).trans
    ((x6 D F₀ F₁ f h).symm.trans
     ((x0 D F₀ F₁ (z4 _ _ _)).symm.trans (t9 _ _).symm)))
lemma c3
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂ ->
   evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ Δ:List (PNetOb C)} {t₁ t₂:PNetTerm C Γ Δ} (h:PNetEq C E t₁ t₂) :
  evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂:=by
 induction h with
 | user he=>exact hE he
 | refl _=>rfl
 | symm _ ih=>exact ih.symm
 | trans _ _ ih₁ ih₂=>exact ih₁.trans ih₂
 | cong_cutL _ _ ihf ihg=>dsimp only[evalPNetTerm];rw[ihf,ihg]
 | cong_cutR _ _ ihf ihg=>dsimp only[evalPNetTerm];rw[ihf,ihg]
 | cong_cutSingleOut _ _ ihf ihg=>dsimp only[evalPNetTerm];rw[ihf,ihg]
 | cong_cutSingleIn _ _ ihf ihg=>dsimp only[evalPNetTerm];rw[ihf,ihg]
 | cong_packTens _ ih=>dsimp only[evalPNetTerm];rw[ih]
 | cong_packPar _ ih=>dsimp only[evalPNetTerm];rw[ih]
 | cong_insertUnitT _ ih=>dsimp only[evalPNetTerm];rw[ih]
 | cong_insertUnitP _ ih=>dsimp only[evalPNetTerm];rw[ih]
 | cutSingleOut_id_left g =>
  apply eq_of_heq
  exact (y4 D F₀ F₁ _ g).trans
   ((heq_of_eq ((z8 D).cutSingleOut_id_left _)).trans (w5 _ _))
 | cutSingleOut_id_right f =>
  apply eq_of_heq
  exact (y4 D F₀ F₁ f _).trans
   ((heq_of_eq ((z8 D).cutSingleOut_id_right (evalPNetTerm D F₀ F₁ f))).trans
    ((x8 _ _).trans (x0 D F₀ F₁ (x8 _ _)).symm))
 | cutSingleIn_id_right f =>
  apply eq_of_heq
  exact (x6 D F₀ F₁ f _).trans
   ((heq_of_eq ((z8 D).cutSingleIn_id_right _)).trans (w5 _ _))
 | cutSingleIn_id_left g =>
  apply eq_of_heq
  exact (x6 D F₀ F₁ _ g).trans
   ((heq_of_eq ((z8 D).cutSingleIn_id_left (evalPNetTerm D F₀ F₁ g))).trans
    ((x8 _ _).trans (x0 D F₀ F₁ (x8 _ _)).symm))
 | cutL_id_left g =>
  apply eq_of_heq
  exact (s6 D F₀ F₁ _ g).trans
   ((heq_of_eq ((z8 D).cutL_id_left _)).trans
    ((x8 _ _).trans ((w5 _ _).trans (x0 D F₀ F₁ (x8 _ _)).symm)))
 | cutL_id_right f =>
  apply eq_of_heq
  exact (s6 D F₀ F₁ f _).trans (heq_of_eq ((z8 D).cutL_id_right (evalPNetTerm D F₀ F₁ f)))
 | cutR_id_left g =>
  apply eq_of_heq
  exact (s7 D F₀ F₁ _ g).trans (heq_of_eq ((z8 D).cutR_id_left (evalPNetTerm D F₀ F₁ g)))
 | cutR_id_right f =>
  apply eq_of_heq
  exact (s7 D F₀ F₁ f _).trans
   ((heq_of_eq ((z8 D).cutR_id_right _)).trans
    ((x8 _ _).trans ((w5 _ _).trans (x0 D F₀ F₁ (x8 _ _)).symm)))
 | m_packTens_cancel f =>
  apply eq_of_heq
  exact (y4 D F₀ F₁ _ _).trans
   ((w2 D HEq.rfl ((w5 _ _).trans (j3 D F₀ F₁ f))).trans
    ((heq_of_eq ((z8 D).m_packTens_cancel _)).trans (w5 _ _)))
 | packTens_m_cancel g =>
  apply eq_of_heq
  exact (j3 D F₀ F₁ _).trans
   ((p6 D ((w5 _ _).trans (y4 D F₀ F₁ _ g))).trans
    ((heq_of_eq ((z8 D).packTens_m_cancel _)).trans (w5 _ _)))
 | uT_insertUnitT_cancel f =>
  apply eq_of_heq
  exact (y4 D F₀ F₁ _ _).trans
   ((w2 D HEq.rfl ((w5 _ _).trans (l1 D F₀ F₁ f))).trans
    ((heq_of_eq ((z8 D).uT_insertUnitT_cancel _)).trans
     ((x8 _ _).trans ((w5 _ _).trans (x0 D F₀ F₁ (x8 _ _)).symm))))
 | @insertUnitT_uT_cancel Γ₁ Γ₂ Δ g =>
  apply eq_of_heq
  have hg:tensList D ((Γ₁++[PNetOb.unitT]++Γ₂).map (evalPNetOb D F₀)) =
    tensList D (Γ₁.map (evalPNetOb D F₀)++[D.unitT]++Γ₂.map (evalPNetOb D F₀)):=by
   simp only[map_append];rfl
  have hAx:=(z8 D).insertUnitT_uT_cancel (hg▸evalPNetTerm D F₀ F₁ g)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) (u3 hg (evalPNetTerm D F₀ F₁ g)))
  refine (l1 D F₀ F₁ _).trans (xk D ?_)
  exact (u3 _ _).trans ((x0 D F₀ F₁ (u4 _ _)).trans
   ((y4 D F₀ F₁ .uT g).trans
    ((w2 D HEq.rfl ((u3 _ _).trans (u3 hg (evalPNetTerm D F₀ F₁ g)).symm)).trans
     (u4 _ _).symm)))
 | w_packPar_cancel f =>
  apply eq_of_heq
  exact (x6 D F₀ F₁ _ _).trans
   ((w7 D ((w5 _ _).trans (i5 D F₀ F₁ f)) HEq.rfl).trans
    ((heq_of_eq ((z8 D).w_packPar_cancel _)).trans (w5 _ _)))
 | packPar_w_cancel g =>
  apply eq_of_heq
  exact (i5 D F₀ F₁ _).trans
   ((m3 D ((w5 _ _).trans (x6 D F₀ F₁ g _))).trans
    ((heq_of_eq ((z8 D).packPar_w_cancel _)).trans (w5 _ _)))
 | uP_insertUnitP_cancel f =>
  apply eq_of_heq
  exact (x6 D F₀ F₁ _ _).trans
   ((w7 D ((w5 _ _).trans (j7 D F₀ F₁ f)) HEq.rfl).trans
    ((heq_of_eq ((z8 D).uP_insertUnitP_cancel _)).trans
     ((x8 _ _).trans ((w5 _ _).trans (x0 D F₀ F₁ (x8 _ _)).symm))))
 | @insertUnitP_uP_cancel Γ Δ₁ Δ₂ g =>
  apply eq_of_heq
  have hg:parList D ((Δ₁++[PNetOb.unitP]++Δ₂).map (evalPNetOb D F₀)) =
    parList D (Δ₁.map (evalPNetOb D F₀)++[D.unitP]++Δ₂.map (evalPNetOb D F₀)):=by
   simp only[map_append];rfl
  have hAx:=(z8 D).insertUnitP_uP_cancel (hg▸evalPNetTerm D F₀ F₁ g)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) (t9 hg (evalPNetTerm D F₀ F₁ g)))
  refine (j7 D F₀ F₁ _).trans (xj D ?_)
  exact (t9 _ _).trans ((x0 D F₀ F₁ (u4 _ _)).trans
   ((x6 D F₀ F₁ g .uP).trans
    ((w7 D ((t9 _ _).trans (t9 hg (evalPNetTerm D F₀ F₁ g)).symm) HEq.rfl).trans
     (u4 _ _).symm)))
 | @cutSingleOut_cutSingleIn Γ S₁ X S₂ Δ₁ Y Δ₂ Psi f g h =>
  apply eq_of_heq
  have hg1:tensList D ((S₁++[X]++S₂).map (evalPNetOb D F₀)) =
    tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀)):=by simp only[map_append];rfl
  have hg2:parList D ((Δ₁++[Y]++Δ₂).map (evalPNetOb D F₀)) =
    parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]++Δ₂.map (evalPNetOb D F₀)):=by simp only[map_append];rfl
  let g1:D.Hom (tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀)))
    (parList D ((Δ₁++[Y]++Δ₂).map (evalPNetOb D F₀))):=hg1▸evalPNetTerm D F₀ F₁ g
  let g2:D.Hom (tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀)))
    (parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]++Δ₂.map (evalPNetOb D F₀))):=hg2▸g1
  have hcast:HEq (evalPNetTerm D F₀ F₁ g) g2 :=
   (u3 hg1 (evalPNetTerm D F₀ F₁ g)).symm.trans (t9 hg2 g1).symm
  have hAx:=(z8 D).cutSingleOut_cutSingleIn (evalPNetTerm D F₀ F₁ f) g2 (evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   exact (x6 D F₀ F₁ _ h).trans
    (w7 D
     ((t9 _ _).trans ((y4 D F₀ F₁ f g).trans
      (w2 D HEq.rfl ((u3 _ _).trans hcast)))) HEq.rfl)
  ·
   exact (w2 D HEq.rfl
    ((w7 D (hcast.symm.trans (t9 _ _).symm) HEq.rfl).trans
     ((x6 D F₀ F₁ g h).symm.trans (u3 _ _).symm))).trans
    (y4 D F₀ F₁ f _).symm
 | cutSingleOut_assoc_seq f g h=>exact xe D F₀ F₁ f g h
 | cutSingleOut_assoc_par f g h=>exact xd D F₀ F₁ f g h
 | cutSingleIn_assoc_seq f g h=>exact we D F₀ F₁ f g h
 | cutSingleIn_assoc_par f g h=>exact wd D F₀ F₁ f g h
 | @cutL_cutSingleOut_left Γ Δ₂ S₁ X S₁' Y Psi f g h =>
  apply eq_of_heq
  have hg:tensList D ((S₁++[X]).map (evalPNetOb D F₀)) =
    tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hh:tensList D ((S₁'++[Y]).map (evalPNetOb D F₀)) =
    tensList D (S₁'.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutL_cutSingleOut_left (evalPNetTerm D F₀ F₁ f)
   (hg▸evalPNetTerm D F₀ F₁ g) (hh▸evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s6 D F₀ F₁ _ h).trans (q9 D ?_ ((u3 _ _).trans (u3 hh (evalPNetTerm D F₀ F₁ h)).symm))
   refine (x0 D F₀ F₁ (u4 _ _)).trans ((y4 D F₀ F₁ f _).trans ?_)
   exact (w2 D HEq.rfl ((u3 _ _).trans ((x0 D F₀ F₁ (x8 _ _)).trans
    ((u3 hg (evalPNetTerm D F₀ F₁ g)).symm.trans (x8 _ _).symm)))).trans (u4 _ _).symm
  ·
   refine (u4 _ _).trans ?_
   refine (w2 D HEq.rfl ?_).trans
    ((y4 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (u4 _ _)).symm)
   exact (x8 _ _).trans ((q9 D (u3 hg (evalPNetTerm D F₀ F₁ g))
    ((u3 hh (evalPNetTerm D F₀ F₁ h)).trans (u3 _ _).symm)).trans
    ((s6 D F₀ F₁ g h).symm.trans ((x0 D F₀ F₁ (x8 _ _)).symm.trans (u3 _ _).symm)))
 | @cutL_cutSingleIn_right Γ Δ₂ S₁ X Y Psi₁ f g h =>
  apply eq_of_heq
  have hg:tensList D ((S₁++[X]).map (evalPNetOb D F₀)) =
    tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutL_cutSingleIn_right (evalPNetTerm D F₀ F₁ f)
   (hg▸evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s6 D F₀ F₁ f _).trans (q9 D HEq.rfl ?_)
   refine (u3 _ _).trans ((x0 D F₀ F₁ (u4 _ _)).trans ((y4 D F₀ F₁ (S₁:=[]) (S₂:=[]) g h).trans ?_))
   exact (w2 D (u3 hg (evalPNetTerm D F₀ F₁ g)).symm HEq.rfl).trans (u4 _ _).symm
  ·
   refine HEq.trans (w7 D ?_ HEq.rfl) (x6 D F₀ F₁ (Δ₁:=[]) (Δ₂:=Δ₂) (.cutL f g) h).symm
   exact (q9 D HEq.rfl ((u3 hg (evalPNetTerm D F₀ F₁ g)).trans (u3 _ (evalPNetTerm D F₀ F₁ g)).symm)).trans
    ((s6 D F₀ F₁ f g).symm.trans
     (t9 (B₂:=parList D (List.map (evalPNetOb D F₀) []++[evalPNetOb D F₀ Y]++List.map (evalPNetOb D F₀) Δ₂)) (by simp only[map_append];rfl) (evalPNetTerm D F₀ F₁ (f.cutL g))).symm)
 | @cutR_cutSingleOut_left Γ Δ₁ X Y S₂' Psi f g h =>
  apply eq_of_heq
  have hg:parList D ((Δ₁++[Y]).map (evalPNetOb D F₀)) =
    parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutR_cutSingleOut_left (evalPNetTerm D F₀ F₁ f)
   (hg▸evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s7 D F₀ F₁ _ h).trans (p0 D ?_ HEq.rfl)
   refine (t9 _ _).trans ((x0 D F₀ F₁ (u4 _ _)).trans ((y4 D F₀ F₁ (S₁:=[]) (S₂:=[]) f g).trans ?_))
   exact (w2 D HEq.rfl ((u3 rfl (evalPNetTerm D F₀ F₁ g)).trans (t9 hg (evalPNetTerm D F₀ F₁ g)).symm)).trans (u4 _ _).symm
  ·
   refine HEq.trans (w2 D HEq.rfl ?_) (y4 D F₀ F₁ (S₁:=[]) (S₂:=S₂') f (.cutR g h)).symm
   exact (p0 D ((t9 hg (evalPNetTerm D F₀ F₁ g)).trans (t9 _ (evalPNetTerm D F₀ F₁ g)).symm) HEq.rfl).trans
    ((s7 D F₀ F₁ g h).symm.trans
     (u3 (A₂:=tensList D (List.map (evalPNetOb D F₀) []++[evalPNetOb D F₀ X]++List.map (evalPNetOb D F₀) S₂')) (by simp only[map_append];rfl) (evalPNetTerm D F₀ F₁ (g.cutR h))).symm)
 | @cutR_cutSingleIn_right Γ Δ₁ X S₂ Y Psi f g h =>
  apply eq_of_heq
  have hf:parList D ((Δ₁++[X]).map (evalPNetOb D F₀)) =
    parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutR_cutSingleIn_right (hf▸evalPNetTerm D F₀ F₁ f)
   (evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s7 D F₀ F₁ f _).trans (p0 D ((t9 _ _).trans (t9 hf (evalPNetTerm D F₀ F₁ f)).symm) ?_)
   exact (x0 D F₀ F₁ (u4 _ _)).trans ((y4 D F₀ F₁ (S₁:=[]) (S₂:=[]) g h).trans (u4 _ _).symm)
  ·
   refine (u4 _ _).trans ?_
   refine (w7 D ?_ HEq.rfl).trans
    ((x6 D F₀ F₁ _ h).symm.trans (x0 D F₀ F₁ (u4 _ _)).symm)
   exact (x8 _ _).trans ((p0 D ((t9 hf (evalPNetTerm D F₀ F₁ f)).trans (t9 _ _).symm) HEq.rfl).trans
    ((s7 D F₀ F₁ f g).symm.trans ((x0 D F₀ F₁ (x8 _ _)).symm.trans (t9 _ _).symm)))
 | @cutL_assoc Γ Δ₂ S₁ X Δ₂' Y S₁' Psi f g h =>
  apply eq_of_heq
  have hg:tensList D ((S₁++[X]).map (evalPNetOb D F₀)) =
    tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hh:tensList D ((S₁'++[Y]).map (evalPNetOb D F₀)) =
    tensList D (S₁'.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutL_assoc (evalPNetTerm D F₀ F₁ f)
   (hg▸evalPNetTerm D F₀ F₁ g) (hh▸evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   exact (s6 D F₀ F₁ _ h).trans
    (q9 D
     ((s6 D F₀ F₁ f g).trans (q9 D HEq.rfl ((u3 _ _).trans (u3 hg (evalPNetTerm D F₀ F₁ g)).symm)))
     ((u3 _ _).trans (u3 hh (evalPNetTerm D F₀ F₁ h)).symm)
     (hΔ:=map_append))
  ·
   refine (u4 _ _).trans ?_
   refine (q9 D HEq.rfl ?_).trans
    ((s6 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (u4 _ _)).symm)
   exact (wg _ _).trans ((q9 D (u3 hg (evalPNetTerm D F₀ F₁ g))
    ((u3 hh (evalPNetTerm D F₀ F₁ h)).trans (u3 _ _).symm)).trans
    ((s6 D F₀ F₁ g h).symm.trans ((x0 D F₀ F₁ (w5 _ _)).symm.trans (u3 _ _).symm)))
 | @cutR_assoc Γ Δ₁ X S₂ Δ₁' Y S₂' Psi f g h =>
  apply eq_of_heq
  have hf:parList D ((Δ₁++[X]).map (evalPNetOb D F₀)) =
    parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hg:parList D ((Δ₁'++[Y]).map (evalPNetOb D F₀)) =
    parList D (Δ₁'.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutR_assoc (hf▸evalPNetTerm D F₀ F₁ f)
   (hg▸evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s7 D F₀ F₁ _ h).trans (p0 D ?_ HEq.rfl)
   exact (t9 _ _).trans ((x0 D F₀ F₁ (w5 _ _)).trans
    ((s7 D F₀ F₁ f g).trans
     ((p0 D ((t9 _ _).trans (t9 hf (evalPNetTerm D F₀ F₁ f)).symm)
      (t9 hg (evalPNetTerm D F₀ F₁ g)).symm).trans (wf _ _).symm)))
  ·
   refine (x8 _ _).trans ?_
   refine (p0 D HEq.rfl
    ((p0 D HEq.rfl HEq.rfl).trans (s7 D F₀ F₁ g h).symm)
    (hS:=map_append.symm)).trans ?_
   exact (s7 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (x8 _ _)).symm
 | @cutL_cutR_par Γ₁ Δ₁ X Γ₂ Y Δ₂ S Psi f g h =>
  apply eq_of_heq
  have hf:parList D ((Δ₁++[X]).map (evalPNetOb D F₀)) =
    parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hh:tensList D ((X :: S++[Y]).map (evalPNetOb D F₀)) =
    tensList D (evalPNetOb D F₀ X :: S.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutL_cutR_par (hf▸evalPNetTerm D F₀ F₁ f)
   (evalPNetTerm D F₀ F₁ g) (hh▸evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s6 D F₀ F₁ g _).trans (q9 D HEq.rfl ?_)
   exact (u3 _ _).trans ((x0 D F₀ F₁ (w5 _ _)).trans
    ((s7 D F₀ F₁ f h).trans
     ((p0 D ((t9 _ _).trans (t9 hf (evalPNetTerm D F₀ F₁ f)).symm)
      (u3 hh (evalPNetTerm D F₀ F₁ h)).symm (hS:=map_append)).trans (wg _ _).symm)))
  ·
   refine (x8 _ _).trans ?_
   refine (p0 D HEq.rfl
    ((q9 D HEq.rfl HEq.rfl (hS:=rfl)).trans
     (s6 D F₀ F₁ g h).symm)
    (hS:=map_append.symm)).trans ?_
   exact (s7 D F₀ F₁ f _).symm.trans (x0 D F₀ F₁ (x8 _ _)).symm
 | @cutL_cutR_seq Γ X Δ Y S₁ Psi₁ S₂ Psi₂ f g h =>
  apply eq_of_heq
  have hf:parList D ((X :: Δ++[Y]).map (evalPNetOb D F₀)) =
    parList D (evalPNetOb D F₀ X :: Δ.map (evalPNetOb D F₀)++[evalPNetOb D F₀ Y]):=by simp only[map_append];rfl
  have hg:tensList D ((S₁++[X]).map (evalPNetOb D F₀)) =
    tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]):=by simp only[map_append];rfl
  have hAx:=(z8 D).cutL_cutR_seq (hf▸evalPNetTerm D F₀ F₁ f)
   (hg▸evalPNetTerm D F₀ F₁ g) (evalPNetTerm D F₀ F₁ h)
  refine HEq.trans ?_ (HEq.trans (heq_of_eq hAx) ?_)
  ·
   refine (s7 D F₀ F₁ _ h).trans (p0 D ?_ HEq.rfl)
   exact (t9 _ _).trans ((x0 D F₀ F₁ (w5 _ _)).trans
    ((s6 D F₀ F₁ f g).trans
     ((q9 D (t9 hf (evalPNetTerm D F₀ F₁ f)).symm
      ((u3 _ _).trans (u3 hg (evalPNetTerm D F₀ F₁ g)).symm) (hΔ:=map_append)).trans (wf _ _).symm)))
  ·
   refine (x8 _ _).trans ?_
   refine (q9 D
    ((p0 D HEq.rfl HEq.rfl (hΔ:=rfl)).trans
     (s7 D F₀ F₁ f h).symm)
    HEq.rfl
    (hΔ:=map_append.symm)).trans ?_
   exact (s6 D F₀ F₁ _ g).symm.trans (x0 D F₀ F₁ (x8 _ _)).symm
def r1
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂ ->
   evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ Δ:List (PNetOb C)} :
  PNetHom C E Γ Δ->D.Hom (tensList D (Γ.map (evalPNetOb D F₀))) (parList D (Δ.map (evalPNetOb D F₀))) :=
 Quot.lift (evalPNetTerm D F₀ F₁) (fun _ _ h=>c3 D F₀ F₁ hE h)
lemma vq
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ Δ₂ S₁:List (PNetOb C)} {X:PNetOb C} {Psi:List (PNetOb C)}
  (f:PNetHom C E Γ (X :: Δ₂)) (g:PNetHom C E (S₁++[X]) Psi) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).cutL f g))
   ((z8 D).cutL (r1 D F₀ F₁ hE f)
        ((by simp only[map_append];rfl :
          tensList D ((S₁++[X]).map (evalPNetOb D F₀))=tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X])) ▸
     r1 D F₀ F₁ hE g)) :=
 Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>s6 D F₀ F₁ f g
lemma vp
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)}
  (f:PNetHom C E Γ (Δ₁++[X])) (g:PNetHom C E (X :: S₂) Psi) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).cutR f g))
   ((z8 D).cutR
        ((by simp only[map_append];rfl :
          parList D ((Δ₁++[X]).map (evalPNetOb D F₀))=parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X])) ▸
     r1 D F₀ F₁ hE f)
    (r1 D F₀ F₁ hE g)) :=
 Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>s7 D F₀ F₁ f g
lemma o2
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ S₁:List (PNetOb C)} {X:PNetOb C} {S₂ Psi:List (PNetOb C)}
  (f:PNetHom C E Γ [X]) (g:PNetHom C E (S₁++[X]++S₂) Psi) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).cutSingleOut f g))
   ((z8 D).cutSingleOut (r1 D F₀ F₁ hE f)
        ((by simp only[map_append];rfl :
          tensList D ((S₁++[X]++S₂).map (evalPNetOb D F₀)) =
          tensList D (S₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++S₂.map (evalPNetOb D F₀))) ▸
     r1 D F₀ F₁ hE g)) :=
 Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>y4 D F₀ F₁ f g
lemma p7
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ Δ₁:List (PNetOb C)} {X:PNetOb C} {Δ₂ Psi:List (PNetOb C)}
  (f:PNetHom C E Γ (Δ₁++[X]++Δ₂)) (g:PNetHom C E [X] Psi) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).cutSingleIn f g))
   ((z8 D).cutSingleIn
        ((by simp only[map_append];rfl :
          parList D ((Δ₁++[X]++Δ₂).map (evalPNetOb D F₀)) =
          parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ X]++Δ₂.map (evalPNetOb D F₀))) ▸
     r1 D F₀ F₁ hE f)
    (r1 D F₀ F₁ hE g)) :=
 Quot.inductionOn f fun f=>Quot.inductionOn g fun g=>x6 D F₀ F₁ f g
lemma q4
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {A B:PNetOb C} {Γ₁ Γ₂ Δ:List (PNetOb C)} (f:PNetHom C E (Γ₁++[A,B]++Γ₂) Δ) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).packTens f))
   ((z8 D).packTens
        ((by simp only[map_append];rfl :
          tensList D ((Γ₁++[A,B]++Γ₂).map (evalPNetOb D F₀)) =
          tensList D (Γ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ A,evalPNetOb D F₀ B]++Γ₂.map (evalPNetOb D F₀))) ▸
     r1 D F₀ F₁ hE f)) :=
 Quot.inductionOn f fun f=>j3 D F₀ F₁ f
lemma f7
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {Γ₁ Γ₂ Δ:List (PNetOb C)} (f:PNetHom C E (Γ₁++Γ₂) Δ) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).insertUnitT f))
   ((z8 D).insertUnitT
        ((by simp only[map_append] :
          tensList D ((Γ₁++Γ₂).map (evalPNetOb D F₀)) =
          tensList D (Γ₁.map (evalPNetOb D F₀)++Γ₂.map (evalPNetOb D F₀))) ▸
     r1 D F₀ F₁ hE f)) :=
 Quot.inductionOn f fun f=>l1 D F₀ F₁ f
lemma n1
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂->evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {A B:PNetOb C} {Γ Δ₁ Δ₂:List (PNetOb C)} (f:PNetHom C E Γ (Δ₁++[A,B]++Δ₂)) :
  HEq (r1 D F₀ F₁ hE ((v9 C E).packPar f))
   ((z8 D).packPar
        ((by simp only[map_append];rfl :
          parList D ((Δ₁++[A,B]++Δ₂).map (evalPNetOb D F₀)) =
          parList D (Δ₁.map (evalPNetOb D F₀)++[evalPNetOb D F₀ A,evalPNetOb D F₀ B]++Δ₂.map (evalPNetOb D F₀))) ▸
     r1 D F₀ F₁ hE f)) :=
 Quot.inductionOn f fun f=>i5 D F₀ F₁ f
def uo
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂ ->
   evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂) :
  LDCFunctor (PNetLDC C E) (underlyingLDC (z8 D)) where
 onOb:=evalPNetOb D F₀
 onOb_tens _ _:=rfl
 onOb_unitT:=rfl
 onOb_par _ _:=rfl
 onOb_unitP:=rfl
 onHom f:=r1 D F₀ F₁ hE f
 map_id _:=rfl
 map_comp f g:=eq_of_heq (o2 D F₀ F₁ hE (S₁:=[]) (S₂:=[]) f g)
 map_tensMap {A₁ B₁ A₂ B₂} f g:=by
  dsimp only[castHom,PNetLDC,underlyingLDC,y9]
  apply eq_of_heq
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[]) _).trans (p6 D ?_)
  refine (o2 D F₀ F₁ hE (S₁:=[]) (S₂:=[A₂]) f _).trans (w2 D HEq.rfl ?_)
  exact o2 D F₀ F₁ hE (S₁:=[B₁]) (S₂:=[]) g ((v9 C E).m B₁ B₂)
 map_parMap {A₁ B₁ A₂ B₂} f g:=by
  dsimp only[castHom,PNetLDC,underlyingLDC,y5]
  apply eq_of_heq
  refine (n1 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[]) _).trans (m3 D (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) ?_)
  refine (p7 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[B₂]) _ f).trans (w7 D (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[evalPNetOb D F₀ B₂]) (Δ₂₂:=[evalPNetOb D F₀ B₂]) ?_ HEq.rfl)
  exact p7 D F₀ F₁ hE (Δ₁:=[A₁]) (Δ₂:=[]) ((v9 C E).w A₁ A₂) g
 map_assocT A B C':=by
  dsimp only[castHom,PNetLDC,underlyingLDC,u7]
  apply eq_of_heq
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[]) _).trans (p6 D ?_)
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[C']) _).trans (p6 D ?_)
  exact o2 D F₀ F₁ hE (S₁:=[A]) (S₂:=[])
   ((v9 C E).m B C') ((v9 C E).m A (.tens B C'))
 map_leftUnitT A:=by
  dsimp only[castHom,PNetLDC,underlyingLDC,s9]
  apply eq_of_heq
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[]) _).trans (p6 D ?_)
  exact f7 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[A]) ((v9 C E).id A)
 map_rightUnitT A:=by
  dsimp only[castHom,PNetLDC,underlyingLDC,x4]
  apply eq_of_heq
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[]) _).trans (p6 D ?_)
  exact f7 D F₀ F₁ hE (Γ₁:=[A]) (Γ₂:=[]) ((v9 C E).id A)
 map_assocP A B C':=by
  dsimp only[castHom,PNetLDC,underlyingLDC,x7]
  apply eq_of_heq
  refine (n1 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[]) _).trans (m3 D (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) ?_)
  refine (n1 D F₀ F₁ hE (Δ₁:=[A]) (Δ₂:=[]) _).trans (m3 D (Δ₁₁:=[evalPNetOb D F₀ A]) (Δ₁₂:=[evalPNetOb D F₀ A]) (Δ₂₁:=[]) (Δ₂₂:=[]) ?_)
  exact p7 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[C'])
   ((v9 C E).w (.par A B) C') ((v9 C E).w A B)
 map_leftUnitP A:=eq_of_heq
  (p7 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[A]) ((v9 C E).w .unitP A) (v9 C E).uP)
 map_rightUnitP A:=eq_of_heq
  (p7 D F₀ F₁ hE (Δ₁:=[A]) (Δ₂:=[]) ((v9 C E).w A .unitP) (v9 C E).uP)
 map_distL A B C':=by
  dsimp only[castHom,PNetLDC,underlyingLDC,x9]
  apply eq_of_heq
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[]) _).trans (p6 D ?_)
  refine (n1 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[]) _).trans (m3 D (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) ?_)
  exact vq D F₀ F₁ hE (Δ₂:=[C']) (S₁:=[A])
   ((v9 C E).w B C') ((v9 C E).m A B)
 map_distR A B C':=by
  dsimp only[castHom,PNetLDC,underlyingLDC,w3]
  apply eq_of_heq
  refine (q4 D F₀ F₁ hE (Γ₁:=[]) (Γ₂:=[]) _).trans (p6 D ?_)
  refine (n1 D F₀ F₁ hE (Δ₁:=[]) (Δ₂:=[]) _).trans (m3 D (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) ?_)
  exact vp D F₀ F₁ hE (Δ₁:=[A]) (S₂:=[C'])
   ((v9 C E).w A B) ((v9 C E).m B C')
def a4
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂ ->
   evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂) :
  LDCFunctor (PNetLDC C E) D :=
 compLDCFunctor (uo D F₀ F₁ hE) (d0 D)
lemma e7
  (hE:∀{A B} {t₁ t₂:PNetTerm C [A] [B]},E t₁ t₂ ->
   evalPNetTerm D F₀ F₁ t₁=evalPNetTerm D F₀ F₁ t₂)
  {a b:C.Ob} (e:C.Edge a b) :
  (a4 D F₀ F₁ hE).onHom (@Quot.mk _ (@PNetEq C E _ _) (.edge e))=F₁ e:=by
 change D.comp (D.rightUnitTInv (F₀ a))
  (D.comp (D.comp (D.rightUnitT (F₀ a)) (D.comp (F₁ e) (D.rightUnitPInv (F₀ b)))) (D.rightUnitP (F₀ b)))=F₁ e
 rw[←D.comp_assoc (D.rightUnitTInv (F₀ a)),←D.comp_assoc (D.rightUnitTInv (F₀ a)),
  D.rightUnitTInv_rightUnitT,D.id_comp,D.comp_assoc (F₁ e),D.rightUnitPInv_rightUnitP,D.comp_id]
end
end
section
section
variable {C:Polygraph} {E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop}
private abbrev k7 {A B:PNetOb C} (f:(PNetLDC C E).Hom A B):Prop :=
 IsTransformational C E (PNetLDC C E) rfl (fun _ _=>rfl) f
lemma r8 (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).id A) :=
 IsTransformational.ofId A
lemma x3 {A B D:PNetOb C}
  {f:(PNetLDC C E).Hom A B} {g:(PNetLDC C E).Hom B D}
  (hf:k7 f) (hg:k7 g):k7 ((PNetLDC C E).comp f g) :=
 IsTransformational.ofComp hf hg
lemma r3 {A B D F:PNetOb C}
  {f:(PNetLDC C E).Hom A B} {g:(PNetLDC C E).Hom D F}
  (hf:k7 f) (hg:k7 g):k7 ((PNetLDC C E).tensMap f g) :=
 IsTransformational.ofTensMap rfl rfl hf hg
lemma q8 {A B D F:PNetOb C}
  {f:(PNetLDC C E).Hom A B} {g:(PNetLDC C E).Hom D F}
  (hf:k7 f) (hg:k7 g):k7 ((PNetLDC C E).parMap f g) :=
 IsTransformational.ofParMap rfl rfl hf hg
lemma vm (A B D:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).assocT A B D) :=
 IsTransformational.ofAssocT A B D rfl rfl
lemma un (A B D:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).assocTInv A B D) :=
 IsTransformational.ofAssocTInv A B D rfl rfl
lemma um (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).leftUnitT A) :=
 IsTransformational.ofLeftUnitT A rfl
lemma wc (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).leftUnitTInv A) :=
 IsTransformational.ofLeftUnitTInv A rfl
lemma o8 (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).rightUnitT A) :=
 IsTransformational.ofRightUnitT A rfl
lemma k6 (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).rightUnitTInv A) :=
 IsTransformational.ofRightUnitTInv A rfl
lemma tk (A B D:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).assocP A B D) :=
 IsTransformational.ofAssocP A B D rfl rfl
lemma xq (A B D:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).assocPInv A B D) :=
 IsTransformational.ofAssocPInv A B D rfl rfl
lemma ul (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).leftUnitP A) :=
 IsTransformational.ofLeftUnitP A rfl
lemma wb (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).leftUnitPInv A) :=
 IsTransformational.ofLeftUnitPInv A rfl
lemma g8 (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).rightUnitP A) :=
 IsTransformational.ofRightUnitP A rfl
lemma p4 (A:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).rightUnitPInv A) :=
 IsTransformational.ofRightUnitPInv A rfl
lemma sz (A B D:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).distL A B D) :=
 IsTransformational.ofDistL A B D rfl rfl
lemma sy (A B D:PNetOb C):k7 (C:=C) (E:=E) ((PNetLDC C E).distR A B D) :=
 IsTransformational.ofDistR A B D rfl rfl
lemma p1 {A A' B:PNetOb C} (h:A=A')
  {f:(PNetLDC C E).Hom A B} (hf:k7 f) :
  k7 (h▸f:(PNetLDC C E).Hom A' B):=by
 cases h;exact hf
lemma p2 {A B B':PNetOb C} (h:B=B')
  {f:(PNetLDC C E).Hom A B} (hf:k7 f) :
  k7 (h▸f:(PNetLDC C E).Hom A B'):=by
 cases h;exact hf
lemma o5 (Γ₁ Γ₂:List (PNetOb C)) :
  k7 (C:=C) (E:=E) (tensSplit (PNetLDC C E) Γ₁ Γ₂):=by
 induction Γ₁ with
 | nil=>exact wc _
 | cons A Γ₁ ih=>exact x3 (r3 (r8 A) ih) (un A _ _)
lemma k9 (Γ₁ Γ₂:List (PNetOb C)) :
  k7 (C:=C) (E:=E) (tensJoin (PNetLDC C E) Γ₁ Γ₂):=by
 induction Γ₁ with
 | nil=>exact um _
 | cons A Γ₁ ih=>exact x3 (vm A _ _) (r3 (r8 A) ih)
lemma j0 (Δ₁ Δ₂:List (PNetOb C)) :
  k7 (C:=C) (E:=E) (parSplit (PNetLDC C E) Δ₁ Δ₂):=by
 induction Δ₁ with
 | nil=>exact wb _
 | cons A Δ₁ ih=>exact x3 (q8 (r8 A) ih) (xq A _ _)
lemma l2 (Δ₁ Δ₂:List (PNetOb C)) :
  k7 (C:=C) (E:=E) (parJoin (PNetLDC C E) Δ₁ Δ₂):=by
 induction Δ₁ with
 | nil=>exact ul _
 | cons A Δ₁ ih=>exact x3 (tk A _ _) (q8 (r8 A) ih)
lemma wa {Γ Δ:List (PNetOb C)} (t:PNetTerm C Γ Δ) :
  k7 (C:=C) (E:=E)
   (evalPNetTerm (PNetLDC C E) PNetOb.atom (fun e=>@Quot.mk _ (@PNetEq C E _ _) (.edge e)) t):=by
 induction t with
 | edge e=>exact x3 (o8 _) (x3 (IsTransformational.ofEdge e) (p4 _))
 | id A=>exact x3 (o8 _) (p4 _)
 | cutL f g ihf ihg =>
  dsimp only[evalPNetTerm]
  apply p1;apply p2
  exact x3 (o5 _ _)
   (x3 (r3 (r8 _) ihf)
    (x3 (sz _ _ _)
     (x3 (q8 (x3 (r3 (r8 _) (k6 _))
      (x3 (k9 _ _) (p1 _ ihg))) (r8 _))
      (l2 _ _))))
 | cutR f g ihf ihg =>
  dsimp only[evalPNetTerm]
  apply p1;apply p2
  exact x3 (o5 _ _)
   (x3 (r3 (x3 (p2 _ ihf) (j0 _ _)) (r8 _))
    (x3 (r3 (q8 (r8 _) (g8 _)) (r8 _))
     (x3 (sy _ _ _)
      (x3 (q8 (r8 _) ihg) (l2 _ _)))))
 | cutSingleOut f g ihf ihg =>
  dsimp only[evalPNetTerm]
  apply p1
  exact x3
   (x3 (o5 _ _)
    (x3 (r3 (x3 (o5 _ _)
      (r3 (r8 _) (x3 ihf (g8 _)))) (r8 _))
     (x3 (r3 (r3 (r8 _) (k6 _)) (r8 _))
      (x3 (r3 (k9 _ _) (r8 _)) (k9 _ _)))))
   (p1 _ ihg)
 | cutSingleIn f g ihf ihg =>
  dsimp only[evalPNetTerm]
  apply p2
  exact x3 (p2 _ ihf)
   (x3 (j0 _ _)
    (x3 (q8 (j0 _ _) (r8 _))
     (x3 (q8 (q8 (r8 _)
      (x3 (g8 _) (x3 (k6 _) ihg))) (r8 _))
      (x3 (q8 (l2 _ _) (r8 _)) (l2 _ _)))))
 | m A B=>exact x3 (r3 (r8 _) (o8 _)) (p4 _)
 | packTens f ihf =>
  dsimp only[evalPNetTerm]
  apply p1
  exact x3
   (x3 (o5 _ _)
    (x3 (r3 (x3 (o5 _ _)
     (x3 (r3 (r8 _) (vm _ _ _)) (k9 _ _))) (r8 _))
     (k9 _ _)))
   (p1 _ ihf)
 | uT=>exact p4 _
 | insertUnitT f ihf =>
  dsimp only[evalPNetTerm]
  apply p1
  exact x3
   (x3 (o5 _ _)
    (x3 (r3 (x3 (o5 _ _)
     (x3 (r3 (r8 _) (o8 _)) (o8 _))) (r8 _))
     (k9 _ _)))
   (p1 _ ihf)
 | w A B=>exact x3 (o8 _) (q8 (r8 _) (p4 _))
 | packPar f ihf =>
  dsimp only[evalPNetTerm]
  apply p2
  exact x3 (p2 _ ihf)
   (x3 (j0 _ _)
    (x3 (q8 (x3 (j0 _ _)
     (x3 (q8 (r8 _) (xq _ _ _)) (l2 _ _))) (r8 _))
     (l2 _ _)))
 | uP=>exact o8 _
 | insertUnitP f ihf =>
  dsimp only[evalPNetTerm]
  apply p2
  exact x3 (p2 _ ihf)
   (x3 (j0 _ _)
    (x3 (q8 (x3 (p4 _)
     (x3 (q8 (r8 _) (p4 _)) (l2 _ _))) (r8 _))
     (l2 _ _)))
end
section
variable (P:TwoTensorPolyCat)
lemma z7 {Γ₁ Γ₂ S₁₁ S₁₂ S₂₁ S₂₂ Psi₁ Psi₂:List P.Ob} {X:P.Ob}
  {f₁:P.Poly Γ₁ [X]} {f₂:P.Poly Γ₂ [X]}
  {g₁:P.Poly (S₁₁++[X]++S₂₁) Psi₁} {g₂:P.Poly (S₁₂++[X]++S₂₂) Psi₂}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hS₁:S₁₁=S₁₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hS₂:S₂₁=S₂₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hP:Psi₁=Psi₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc]) :
  HEq (P.cutSingleOut f₁ g₁) (P.cutSingleOut f₂ g₂):=by
 subst hΓ;subst hS₁;subst hS₂;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma y1 {Γ₁ Γ₂ Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂ Psi₁ Psi₂:List P.Ob} {X:P.Ob}
  {f₁:P.Poly Γ₁ (Δ₁₁++[X]++Δ₂₁)} {f₂:P.Poly Γ₂ (Δ₁₂++[X]++Δ₂₂)}
  {g₁:P.Poly [X] Psi₁} {g₂:P.Poly [X] Psi₂}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hD₁:Δ₁₁=Δ₁₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hD₂:Δ₂₁=Δ₂₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hP:Psi₁=Psi₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc]) :
  HEq (P.cutSingleIn f₁ g₁) (P.cutSingleIn f₂ g₂):=by
 subst hΓ;subst hD₁;subst hD₂;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma g9 {Γ₁ Γ₂ Δ₂₁ Δ₂₂ S₁₁ S₁₂ Psi₁ Psi₂:List P.Ob} {X:P.Ob}
  {f₁:P.Poly Γ₁ (X :: Δ₂₁)} {f₂:P.Poly Γ₂ (X :: Δ₂₂)}
  {g₁:P.Poly (S₁₁++[X]) Psi₁} {g₂:P.Poly (S₁₂++[X]) Psi₂}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hD:Δ₂₁=Δ₂₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hS:S₁₁=S₁₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hP:Psi₁=Psi₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc]) :
  HEq (P.cutL f₁ g₁) (P.cutL f₂ g₂):=by
 subst hΓ;subst hD;subst hS;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma j8 {Γ₁ Γ₂ Δ₁₁ Δ₁₂ S₂₁ S₂₂ Psi₁ Psi₂:List P.Ob} {X:P.Ob}
  {f₁:P.Poly Γ₁ (Δ₁₁++[X])} {f₂:P.Poly Γ₂ (Δ₁₂++[X])}
  {g₁:P.Poly (X :: S₂₁) Psi₁} {g₂:P.Poly (X :: S₂₂) Psi₂}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂)
  (hΓ:Γ₁=Γ₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hD:Δ₁₁=Δ₁₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hS:S₂₁=S₂₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc])
  (hP:Psi₁=Psi₂:=by first | rfl | simp only[nil_append,append_nil,append_assoc]) :
  HEq (P.cutR f₁ g₁) (P.cutR f₂ g₂):=by
 subst hΓ;subst hD;subst hS;subst hP;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma y7 {Γ S₁:List P.Ob} {X:P.Ob} {S₂:List P.Ob} {Y:P.Ob}
  {Θ₁ Θ₂ Psi:List P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly (S₁++[X]++S₂) [Y]) (h:P.Poly (Θ₁++[Y]++Θ₂) Psi) :
  HEq (P.cutSingleOut (S₁:=Θ₁) (S₂:=Θ₂) (P.cutSingleOut (S₁:=S₁) (S₂:=S₂) f g) h)
    (P.cutSingleOut (S₁:=Θ₁++S₁) (S₂:=S₂++Θ₂) f
          (by have _t:=P.cutSingleOut (S₁:=Θ₁) (S₂:=Θ₂) g h
              simp only[append_assoc] at _t ⊢;exact _t)) :=
 (heq_of_eq (P.cutSingleOut_assoc_seq f g h)).trans (z4 _ _ _)
lemma d1 {Γ₁ Γ₂ S₁:List P.Ob} {X:P.Ob} {S₂:List P.Ob} {Y:P.Ob}
  {S₃ Psi:List P.Ob}
  (f:P.Poly Γ₁ [X]) (g:P.Poly Γ₂ [Y]) (h:P.Poly (S₁++[X]++S₂++[Y]++S₃) Psi) :
  HEq (P.cutSingleOut (S₁:=S₁++Γ₁++S₂) (S₂:=S₃) g
          (by have _t:=P.cutSingleOut (S₁:=S₁) (S₂:=S₂++[Y]++S₃) f
                (by have _u:=h;simp only[append_assoc] at _u ⊢;exact _u)
              simp only[append_assoc] at _t ⊢;exact _t))
    (P.cutSingleOut (S₁:=S₁) (S₂:=S₂++Γ₂++S₃) f
          (by have _t:=P.cutSingleOut (S₁:=S₁++[X]++S₂) (S₂:=S₃) g h
              simp only[append_assoc] at _t ⊢;exact _t)) :=
 (heq_of_eq (P.cutSingleOut_assoc_par f g h)).trans (z4 _ _ _)
lemma x5 {Γ Δ₁:List P.Ob} {X:P.Ob} {Δ₂:List P.Ob} {Y:P.Ob}
  {Θ₁ Θ₂ Psi:List P.Ob}
  (f:P.Poly Γ (Δ₁++[X]++Δ₂)) (g:P.Poly [X] (Θ₁++[Y]++Θ₂)) (h:P.Poly [Y] Psi) :
  HEq (P.cutSingleIn (Δ₁:=Δ₁++Θ₁) (Δ₂:=Θ₂++Δ₂)
          (by have _t:=P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂) f g
              simp only[append_assoc] at _t ⊢;exact _t) h)
    (P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂) f (P.cutSingleIn (Δ₁:=Θ₁) (Δ₂:=Θ₂) g h)) :=
 (heq_of_eq (P.cutSingleIn_assoc_seq f g h)).trans (z4 _ _ _)
lemma d2 {Γ Δ₁:List P.Ob} {X:P.Ob} {Δ₂:List P.Ob} {Y:P.Ob}
  {Δ₃ Psi₁ Psi₂:List P.Ob}
  (f:P.Poly Γ (Δ₁++[X]++Δ₂++[Y]++Δ₃)) (g:P.Poly [X] Psi₁) (h:P.Poly [Y] Psi₂) :
  HEq (P.cutSingleIn (Δ₁:=Δ₁++Psi₁++Δ₂) (Δ₂:=Δ₃)
          (by have _t:=P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂++[Y]++Δ₃)
                (by have _u:=f;simp only[append_assoc] at _u ⊢;exact _u) g
              simp only[append_assoc] at _t ⊢;exact _t) h)
    (P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂++Psi₂++Δ₃)
          (by have _t:=P.cutSingleIn (Δ₁:=Δ₁++[X]++Δ₂) (Δ₂:=Δ₃) f h
              simp only[append_assoc] at _t ⊢;exact _t) g) :=
 (heq_of_eq (P.cutSingleIn_assoc_par f g h)).trans (z4 _ _ _)
lemma t4 {Γ Δ₁:List P.Ob} {X:P.Ob} {Psi:List P.Ob}
  (f:P.Poly Γ (Δ₁++[X])) (h:P.Poly [X] Psi) :
  HEq (P.cutR (S₂:=[]) f h)
   (P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=[]) (by simp only[append_nil];exact f) h):=by
 have h1:=P.cutR_cutSingleIn_right (S₂:=[]) f (P.id X) h
 have hL:HEq (P.cutR (S₂:=[]) f (by have _u:=P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.id X) h;simp only[nil_append,append_nil] at _u ⊢;exact _u)) (P.cutR (S₂:=[]) f h) :=
  j8 P HEq.rfl ((u4 _ _).trans (heq_of_eq (P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) h)))
 have hR:HEq (P.cutR (S₂:=[]) f (P.id X)) f :=
  (heq_of_eq (P.cutR_id_right f)).trans (x8 _ _)
 exact hL.symm.trans ((heq_of_eq h1).trans ((u4 _ _).trans
  (y1 P ((x8 _ _).trans (hR.trans (x8 _ _).symm)) HEq.rfl)))
lemma t1 {Γ S₁':List P.Ob} {X:P.Ob} {Psi:List P.Ob}
  (f:P.Poly Γ [X]) (h:P.Poly (S₁'++[X]) Psi) :
  HEq (P.cutL (Δ₂:=[]) f h)
   (P.cutSingleOut (S₁:=S₁') (S₂:=[]) f (by simp only[append_nil];exact h)):=by
 have h1:=P.cutL_cutSingleOut_left (Δ₂:=[]) (S₁:=[]) (S₁':=S₁') f (P.id X) h
 have hL:HEq (P.cutL (Δ₂:=[])
      (by have _u:=P.cutSingleOut (S₁:=[]) (S₂:=[]) f (by simp only[append_nil];exact P.id X)
          simp only[append_nil] at _u ⊢;exact _u) h) (P.cutL (Δ₂:=[]) f h) :=
  g9 P ((u4 _ _).trans ((z7 P HEq.rfl (x8 _ _)).trans
   ((heq_of_eq (P.cutSingleOut_id_right f)).trans (x8 _ _)))) HEq.rfl
 exact hL.symm.trans ((heq_of_eq h1).trans ((u4 _ _).trans
  (z7 P HEq.rfl ((x8 _ _).trans ((heq_of_eq (P.cutL_id_left h)).trans ((x8 _ _).trans (x8 _ _).symm))))))
lemma t2 {Γ:List P.Ob} {A X:P.Ob} {Psi:List P.Ob}
  (f:P.Poly Γ [X]) (h:P.Poly [A,X] Psi) :
  HEq (P.cutL (Δ₂:=[]) (S₁:=[A]) f h) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f h) :=
 (t1 P f h).trans (z7 P HEq.rfl (x8 _ _) (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]))
lemma u1 {Γ:List P.Ob} {A X:P.Ob} {Psi:List P.Ob}
  (f:P.Poly Γ [A,X]) (h:P.Poly [X] Psi) :
  HEq (P.cutR (S₂:=[]) (Δ₁:=[A]) f h) (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) f h) :=
 (t4 P f h).trans (y1 P (x8 _ _) HEq.rfl (Δ₁₁:=[A]) (Δ₁₂:=[A]) (Δ₂₁:=[]) (Δ₂₂:=[]))
def z0:∀ Γ:List P.Ob,P.Poly Γ [tensList (underlyingLDC P) Γ]
 | []=>P.uT
 | A :: Γ=>P.cutL (Δ₂:=[]) (S₁:=[A]) (z0 Γ) (P.m A (tensList (underlyingLDC P) Γ))
def z1:∀ Δ:List P.Ob,P.Poly [parList (underlyingLDC P) Δ] Δ
 | []=>P.uP
 | A :: Δ=>P.cutR (S₂:=[]) (Δ₁:=[A]) (P.w A (parList (underlyingLDC P) Δ)) (z1 Δ)
def z2 {Γ Δ:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ Δ):P.Poly Γ Δ :=
 append_nil Γ▸P.cutR (S₂:=[]) (Δ₁:=[])
  (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ) f)
  (z1 P Δ)
lemma t5 {A B:P.Ob} {Psi:List P.Ob} (f:P.Poly [A] [B]) (g:P.Poly [B] Psi) :
  HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) f g) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f g):=by
 have h:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[]) f (P.id B) g
 have hR:P.cutSingleOut (S₁:=[]) (S₂:=[]) f (P.id B)=f :=
  eq_of_heq ((heq_of_eq (P.cutSingleOut_id_right f)).trans (x8 _ _))
 rw[hR,P.cutSingleIn_id_left] at h
 exact (z7 P HEq.rfl (x8 _ _).symm).trans (heq_of_eq h).symm
lemma c8 (Γ₁ Γ₂:List P.Ob) :
  HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ₁++Γ₂))
     (tensSplit (underlyingLDC P) Γ₁ Γ₂))
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (z0 P Γ₁)
     (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
      (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))):=by
 induction Γ₁ with
 | nil =>
  have ht:tensSplit (underlyingLDC P) [] Γ₂ =
    P.cutSingleOut (S₁:=[]) (S₂:=[tensList (underlyingLDC P) Γ₂]) P.uT
     (P.m P.unitT (tensList (underlyingLDC P) Γ₂)):=rfl
  have hpar:=d1 P (S₁:=[]) (S₂:=[]) (S₃:=[])
   P.uT (z0 P Γ₂) (P.m P.unitT (tensList (underlyingLDC P) Γ₂))
  dsimp only[nil_append,z0,tensList]
  exact (z7 P HEq.rfl ((heq_of_eq ht).trans (z4 _ _ _).symm)).trans (hpar.trans
   (z7 P HEq.rfl ((z4 _ _ _).trans
    (t2 P (z0 P Γ₂) (P.m P.unitT (tensList (underlyingLDC P) Γ₂))).symm)))
 | cons A Γ₁ ih =>
  have hstep:P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.m A (tensList (underlyingLDC P) (Γ₁++Γ₂)))
    (tensSplit (underlyingLDC P) (A :: Γ₁) Γ₂) =
    P.cutSingleOut (S₁:=[A]) (S₂:=[]) (tensSplit (underlyingLDC P) Γ₁ Γ₂)
     (P.cutSingleOut (S₁:=[]) (S₂:=[])
      (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
      (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))):=by
   have ha:=(s0 P (P.m A (tensList (underlyingLDC P) (Γ₁++Γ₂)))
    (y9 P (P.id A) (tensSplit (underlyingLDC P) Γ₁ Γ₂))
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))).symm
   have hb:=congrArg (fun x=>P.cutSingleOut (S₁:=[]) (S₂:=[]) x
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (v7 P (P.id A) (tensSplit (underlyingLDC P) Γ₁ Γ₂))
   have hc:=congrArg (fun x=>P.cutSingleOut (S₁:=[]) (S₂:=[]) x
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (P.cutSingleOut_id_left (S₁:=[]) (S₂:=[tensList (underlyingLDC P) (Γ₁++Γ₂)])
     (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (tensSplit (underlyingLDC P) Γ₁ Γ₂)
      (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))))
   exact ha.trans (hb.trans (hc.trans (eq_of_heq (y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (tensSplit (underlyingLDC P) Γ₁ Γ₂) _ _))))
  have hcl:=t2 P (z0 P (Γ₁++Γ₂))
   (P.m A (tensList (underlyingLDC P) (Γ₁++Γ₂)))
  have h1:=z7 P hcl HEq.rfl
   (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])
   (g₁:=tensSplit (underlyingLDC P) (A :: Γ₁) Γ₂)
   (g₂:=tensSplit (underlyingLDC P) (A :: Γ₁) Γ₂)
  have h2:=y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (z0 P (Γ₁++Γ₂)) (P.m A (tensList (underlyingLDC P) (Γ₁++Γ₂)))
   (tensSplit (underlyingLDC P) (A :: Γ₁) Γ₂)
  have h3:HEq (P.cutSingleOut (S₁:=[]++[A]) (S₂:=[]++[]) (z0 P (Γ₁++Γ₂))
          (by have _t:=P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (tensList (underlyingLDC P) (Γ₁++Γ₂)))
                (tensSplit (underlyingLDC P) (A :: Γ₁) Γ₂)
              simp only[append_assoc] at _t ⊢;exact _t))
    (P.cutSingleOut (S₁:=[A]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ₁++Γ₂)) (tensSplit (underlyingLDC P) Γ₁ Γ₂))
     (P.cutSingleOut (S₁:=[]) (S₂:=[])
      (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
      (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))) :=
   (z7 P HEq.rfl ((z4 _ _ _).trans (heq_of_eq hstep))).trans
    (y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[]) _ _ _).symm
  have h4a:HEq (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (z0 P Γ₁)
     (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
      (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))))
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (z0 P Γ₁)
          (by have _t:=P.cutSingleOut (S₁:=[tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (z0 P Γ₂)
                (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
              simp only[append_nil] at _t ⊢;exact _t)) :=
   z7 P HEq.rfl ((t2 P _ _).trans (u4 _ _).symm)
  have h4:=z7 P (ih.trans h4a) HEq.rfl (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[])
   (g₁:=P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
   (g₂:=P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
  have h5:=y7 P (S₁:=[]) (S₂:=Γ₂) (Θ₁:=[A]) (Θ₂:=[])
   (z0 P Γ₁)
      (by have _t:=P.cutSingleOut (S₁:=[tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (z0 P Γ₂)
            (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
          simp only[append_nil] at _t ⊢;exact _t)
   (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
  have h6:=y7 P (S₁:=[tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[])
   (z0 P Γ₂)
   (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
   (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
  have h7:HEq (P.cutSingleOut (S₁:=[A]++[]) (S₂:=Γ₂++[]) (z0 P Γ₁)
        (by have _t:=P.cutSingleOut (S₁:=[A]) (S₂:=[])
              (by have _u:=P.cutSingleOut (S₁:=[tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (z0 P Γ₂)
                    (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
                  simp only[append_nil] at _u ⊢;exact _u)
              (P.cutSingleOut (S₁:=[]) (S₂:=[])
                (P.m A (P.tens (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
                (q2 P A (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
            simp only[append_assoc] at _t ⊢;exact _t))
    (P.cutSingleOut (S₁:=[A]) (S₂:=Γ₂++[]) (z0 P Γ₁)
     (P.cutSingleOut (S₁:=[A,tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (z0 P Γ₂)
      (P.cutSingleOut (S₁:=[]) (S₂:=[tensList (underlyingLDC P) Γ₂])
       (P.m A (tensList (underlyingLDC P) Γ₁))
       (P.m (P.tens A (tensList (underlyingLDC P) Γ₁)) (tensList (underlyingLDC P) Γ₂))))) :=
   z7 P HEq.rfl ((z4 _ _ _).trans ((z7 P (u4 _ _) HEq.rfl).trans (h6.trans
    (z7 P HEq.rfl ((z4 _ _ _).trans (heq_of_eq (e1 P A _ _)))))))
  have hR1:=z7 P (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=Γ₂) (S₂₂:=Γ₂)
   (t2 P (z0 P Γ₁) (P.m A (tensList (underlyingLDC P) Γ₁)))
   ((t2 P (z0 P Γ₂)
    (P.m (P.tens A (tensList (underlyingLDC P) Γ₁)) (tensList (underlyingLDC P) Γ₂))).trans
    (u4 (congrArg (fun l=>P.Poly l _) (append_nil _)) _).symm)
  have hR2:=y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=Γ₂)
   (z0 P Γ₁) (P.m A (tensList (underlyingLDC P) Γ₁))
      (by have _t:=P.cutSingleOut (S₁:=[P.tens A (tensList (underlyingLDC P) Γ₁)]) (S₂:=[]) (z0 P Γ₂)
            (P.m (P.tens A (tensList (underlyingLDC P) Γ₁)) (tensList (underlyingLDC P) Γ₂))
          simp only[append_nil] at _t ⊢;exact _t)
  have hR3:=d1 P (S₁:=[]) (S₂:=[]) (S₃:=[])
   (P.m A (tensList (underlyingLDC P) Γ₁)) (z0 P Γ₂)
   (P.m (P.tens A (tensList (underlyingLDC P) Γ₁)) (tensList (underlyingLDC P) Γ₂))
  have hR4:HEq (P.cutSingleOut (S₁:=[]++[A]) (S₂:=[]++Γ₂) (z0 P Γ₁)
        (by have _t:=P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (P.m A (tensList (underlyingLDC P) Γ₁))
              (by have _u:=P.cutSingleOut (S₁:=[P.tens A (tensList (underlyingLDC P) Γ₁)]) (S₂:=[]) (z0 P Γ₂)
                    (P.m (P.tens A (tensList (underlyingLDC P) Γ₁)) (tensList (underlyingLDC P) Γ₂))
                  simp only[append_nil] at _u ⊢;exact _u)
            simp only[append_assoc] at _t ⊢;exact _t))
    (P.cutSingleOut (S₁:=[A]) (S₂:=Γ₂++[]) (z0 P Γ₁)
     (P.cutSingleOut (S₁:=[A,tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (z0 P Γ₂)
      (P.cutSingleOut (S₁:=[]) (S₂:=[tensList (underlyingLDC P) Γ₂])
       (P.m A (tensList (underlyingLDC P) Γ₁))
       (P.m (P.tens A (tensList (underlyingLDC P) Γ₁)) (tensList (underlyingLDC P) Γ₂))))) :=
   z7 P HEq.rfl ((z4 _ _ _).trans ((z7 P HEq.rfl ((u4 _ _).trans (z4 _ _ _).symm)).trans
    (hR3.symm.trans (z7 P HEq.rfl (z4 _ _ _)))))
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h7.trans (hR4.symm.trans (hR2.symm.trans hR1.symm)))))))
lemma e4 (Γ₁ Γ₂:List P.Ob) :
  HEq (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (z0 P Γ₁)
     (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
      (P.cutSingleOut (S₁:=[]) (S₂:=[])
       (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
       (tensJoin (underlyingLDC P) Γ₁ Γ₂))))
    (z0 P (Γ₁++Γ₂)):=by
 have h1:=y7 P (S₁:=[]) (S₂:=Γ₂) (Θ₁:=[]) (Θ₂:=[])
  (z0 P Γ₁)
  (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
   (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
  (tensJoin (underlyingLDC P) Γ₁ Γ₂)
 have h2:=y7 P (S₁:=[tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (z0 P Γ₂)
  (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
  (tensJoin (underlyingLDC P) Γ₁ Γ₂)
 have hL:HEq (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (z0 P Γ₁)
    (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
     (P.cutSingleOut (S₁:=[]) (S₂:=[])
      (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))
      (tensJoin (underlyingLDC P) Γ₁ Γ₂))))
   (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) (z0 P Γ₁)
     (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
      (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))))
    (tensJoin (underlyingLDC P) Γ₁ Γ₂)) :=
  (z7 P HEq.rfl ((t1 P _ _).trans
   ((z7 P HEq.rfl ((x8 _ _).trans (z4 _ _ _).symm)).trans
    (h2.symm.trans ((z7 P (t1 P _ _).symm HEq.rfl).trans (z4 _ _ _).symm))))).trans h1.symm
 have h3:=z7 P (c8 P Γ₁ Γ₂).symm HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])
  (g₁:=tensJoin (underlyingLDC P) Γ₁ Γ₂) (g₂:=tensJoin (underlyingLDC P) Γ₁ Γ₂)
 have h4:=y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (z0 P (Γ₁++Γ₂)) (tensSplit (underlyingLDC P) Γ₁ Γ₂) (tensJoin (underlyingLDC P) Γ₁ Γ₂)
 have h5:P.cutSingleOut (S₁:=[]) (S₂:=[])
   (tensSplit (underlyingLDC P) Γ₁ Γ₂) (tensJoin (underlyingLDC P) Γ₁ Γ₂) =
   P.id (tensList (underlyingLDC P) (Γ₁++Γ₂)):=w9 (underlyingLDC P) Γ₁ Γ₂
 exact hL.trans (h3.trans (h4.trans ((z7 P HEq.rfl ((z4 _ _ _).trans (heq_of_eq h5))).trans
  ((heq_of_eq (P.cutSingleOut_id_right (z0 P (Γ₁++Γ₂)))).trans (x8 _ _)))))
lemma d6 (Δ₁ Δ₂:List P.Ob) :
  HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     (parJoin (underlyingLDC P) Δ₁ Δ₂) (z1 P (Δ₁++Δ₂)))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
     (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
      (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
      (z1 P Δ₂))
     (z1 P Δ₁)):=by
 induction Δ₁ with
 | nil =>
  have hp:parJoin (underlyingLDC P) [] Δ₂ =
    P.cutSingleIn (Δ₁:=[]) (Δ₂:=[parList (underlyingLDC P) Δ₂])
     (P.w P.unitP (parList (underlyingLDC P) Δ₂)) P.uP:=rfl
  have hpar:=d2 P (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[])
   (P.w P.unitP (parList (underlyingLDC P) Δ₂)) P.uP (z1 P Δ₂)
  dsimp only[nil_append,z1,parList]
  exact (y1 P ((heq_of_eq hp).trans (z4 _ _ _).symm) HEq.rfl).trans (hpar.trans
   (y1 P ((z4 _ _ _).trans
    (u1 P (P.w P.unitP (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)).symm) HEq.rfl))
 | cons A Δ₁ ih =>
  have hstep:P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (parJoin (underlyingLDC P) (A :: Δ₁) Δ₂)
    (P.w A (parList (underlyingLDC P) (Δ₁++Δ₂))) =
    P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
      (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
      (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
     (parJoin (underlyingLDC P) Δ₁ Δ₂):=by
   have h0:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (y5 P (P.id A) (parJoin (underlyingLDC P) Δ₁ Δ₂))
    (P.w A (parList (underlyingLDC P) (Δ₁++Δ₂)))
   have hb:=congrArg (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
    (u8 P (P.id A) (parJoin (underlyingLDC P) Δ₁ Δ₂))
   have hc:=congrArg (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
    (P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[parList (underlyingLDC P) (Δ₁++Δ₂)])
     (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[])
      (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
      (parJoin (underlyingLDC P) Δ₁ Δ₂)))
   have hd:=eq_of_heq (t5 P
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[])
     (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
     (parJoin (underlyingLDC P) Δ₁ Δ₂)))
   exact h0.trans (hb.trans (hc.trans (hd.trans (eq_of_heq (x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
    (parJoin (underlyingLDC P) Δ₁ Δ₂)).symm))))
  have hcr:=u1 P
   (P.w A (parList (underlyingLDC P) (Δ₁++Δ₂))) (z1 P (Δ₁++Δ₂))
  have h1:=y1 P HEq.rfl hcr
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])
   (f₁:=parJoin (underlyingLDC P) (A :: Δ₁) Δ₂)
   (f₂:=parJoin (underlyingLDC P) (A :: Δ₁) Δ₂)
  have h2:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[])
   (parJoin (underlyingLDC P) (A :: Δ₁) Δ₂)
   (P.w A (parList (underlyingLDC P) (Δ₁++Δ₂))) (z1 P (Δ₁++Δ₂))).symm
  have h3:HEq (P.cutSingleIn (Δ₁:=[]++[A]) (Δ₂:=[]++[])
          (by have _t:=P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
                (parJoin (underlyingLDC P) (A :: Δ₁) Δ₂) (P.w A (parList (underlyingLDC P) (Δ₁++Δ₂)))
              simp only[append_assoc] at _t ⊢;exact _t)
     (z1 P (Δ₁++Δ₂)))
    (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
      (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
      (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parJoin (underlyingLDC P) Δ₁ Δ₂) (z1 P (Δ₁++Δ₂)))) :=
   (y1 P ((z4 _ _ _).trans (heq_of_eq hstep)) HEq.rfl).trans
    (x5 P (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[]) _ _ _)
  have h4a:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
     (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
      (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂))
     (z1 P Δ₁))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
          (by have _t:=P.cutSingleIn (Δ₁:=[parList (underlyingLDC P) Δ₁]) (Δ₂:=[])
                (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)
              simp only[append_nil] at _t ⊢;exact _t)
     (z1 P Δ₁)) :=
   y1 P ((u1 P _ _).trans (u4 _ _).symm) HEq.rfl
  have h4:=y1 P HEq.rfl (ih.trans h4a) (Δ₁₁:=[A]) (Δ₁₂:=[A]) (Δ₂₁:=[]) (Δ₂₂:=[])
   (f₁:=P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
   (f₂:=P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
  have h5:=(x5 P (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=Δ₂)
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
      (by have _t:=P.cutSingleIn (Δ₁:=[parList (underlyingLDC P) Δ₁]) (Δ₂:=[])
            (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)
          simp only[append_nil] at _t ⊢;exact _t)
   (z1 P Δ₁)).symm
  have h6:=(x5 P (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[parList (underlyingLDC P) Δ₁]) (Θ₂:=[])
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
    (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
   (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
   (z1 P Δ₂)).symm
  have h7:HEq (P.cutSingleIn (Δ₁:=[A]++[]) (Δ₂:=Δ₂++[])
          (by have _t:=P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[])
                (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
                  (x7 P A (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
                  (P.w A (P.par (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))))
                (by have _u:=P.cutSingleIn (Δ₁:=[parList (underlyingLDC P) Δ₁]) (Δ₂:=[])
                      (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)
                    simp only[append_nil] at _u ⊢;exact _u)
              simp only[append_assoc] at _t ⊢;exact _t)
     (z1 P Δ₁))
    (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=Δ₂++[])
     (P.cutSingleIn (Δ₁:=[A,parList (underlyingLDC P) Δ₁]) (Δ₂:=[])
      (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[parList (underlyingLDC P) Δ₂])
       (P.w (P.par A (parList (underlyingLDC P) Δ₁)) (parList (underlyingLDC P) Δ₂))
       (P.w A (parList (underlyingLDC P) Δ₁)))
      (z1 P Δ₂))
     (z1 P Δ₁)) :=
   y1 P ((z4 _ _ _).trans ((y1 P HEq.rfl (u4 _ _)).trans (h6.trans
    (y1 P ((z4 _ _ _).trans (heq_of_eq (o7 P A _ _))) HEq.rfl)))) HEq.rfl
  have hR1:=y1 P (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂) (Δ₂₂:=Δ₂)
   ((u1 P
    (P.w (P.par A (parList (underlyingLDC P) Δ₁)) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)).trans
    (u4 (congrArg (P.Poly _) (append_nil _)) _).symm)
   (u1 P (P.w A (parList (underlyingLDC P) Δ₁)) (z1 P Δ₁))
  have hR2:=(x5 P (Δ₁:=[]) (Δ₂:=Δ₂) (Θ₁:=[A]) (Θ₂:=[])
      (by have _t:=P.cutSingleIn (Δ₁:=[P.par A (parList (underlyingLDC P) Δ₁)]) (Δ₂:=[])
            (P.w (P.par A (parList (underlyingLDC P) Δ₁)) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)
          simp only[append_nil] at _t ⊢;exact _t)
   (P.w A (parList (underlyingLDC P) Δ₁)) (z1 P Δ₁)).symm
  have hR3:=d2 P (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[])
   (P.w (P.par A (parList (underlyingLDC P) Δ₁)) (parList (underlyingLDC P) Δ₂))
   (P.w A (parList (underlyingLDC P) Δ₁)) (z1 P Δ₂)
  have hR4:HEq (P.cutSingleIn (Δ₁:=[]++[A]) (Δ₂:=[]++Δ₂)
          (by have _t:=P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
                (by have _u:=P.cutSingleIn (Δ₁:=[P.par A (parList (underlyingLDC P) Δ₁)]) (Δ₂:=[])
                      (P.w (P.par A (parList (underlyingLDC P) Δ₁)) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)
                    simp only[append_nil] at _u ⊢;exact _u)
                (P.w A (parList (underlyingLDC P) Δ₁))
              simp only[append_assoc] at _t ⊢;exact _t)
     (z1 P Δ₁))
    (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=Δ₂++[])
     (P.cutSingleIn (Δ₁:=[A,parList (underlyingLDC P) Δ₁]) (Δ₂:=[])
      (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[parList (underlyingLDC P) Δ₂])
       (P.w (P.par A (parList (underlyingLDC P) Δ₁)) (parList (underlyingLDC P) Δ₂))
       (P.w A (parList (underlyingLDC P) Δ₁)))
      (z1 P Δ₂))
     (z1 P Δ₁)) :=
   y1 P ((z4 _ _ _).trans ((y1 P ((u4 _ _).trans (z4 _ _ _).symm) HEq.rfl).trans
    (hR3.symm.trans (y1 P (z4 _ _ _) HEq.rfl)))) HEq.rfl
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h7.trans (hR4.symm.trans (hR2.symm.trans hR1.symm)))))))
lemma i9 (Δ₁ Δ₂:List P.Ob) :
  HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
     (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
      (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
       (parSplit (underlyingLDC P) Δ₁ Δ₂)
       (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
      (z1 P Δ₂))
     (z1 P Δ₁))
    (z1 P (Δ₁++Δ₂)):=by
 have h1:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=Δ₂)
  (parSplit (underlyingLDC P) Δ₁ Δ₂)
  (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
   (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂))
  (z1 P Δ₁)
 have h2:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[parList (underlyingLDC P) Δ₁]) (Θ₂:=[])
  (parSplit (underlyingLDC P) Δ₁ Δ₂)
  (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂)
 have hL:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
    (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
      (parSplit (underlyingLDC P) Δ₁ Δ₂)
      (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)))
     (z1 P Δ₂))
    (z1 P Δ₁))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (parSplit (underlyingLDC P) Δ₁ Δ₂)
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
     (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
      (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
      (z1 P Δ₂))
     (z1 P Δ₁))) :=
  (y1 P ((t4 P _ _).trans
   ((y1 P ((x8 _ _).trans (z4 _ _ _).symm) HEq.rfl).trans
    (h2.trans ((y1 P HEq.rfl (t4 P _ _).symm).trans (z4 _ _ _).symm)))) HEq.rfl).trans h1
 have h3:=y1 P HEq.rfl (d6 P Δ₁ Δ₂).symm
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])
  (f₁:=parSplit (underlyingLDC P) Δ₁ Δ₂) (f₂:=parSplit (underlyingLDC P) Δ₁ Δ₂)
 have h4:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (parSplit (underlyingLDC P) Δ₁ Δ₂) (parJoin (underlyingLDC P) Δ₁ Δ₂) (z1 P (Δ₁++Δ₂))).symm
 have h5:P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
   (parSplit (underlyingLDC P) Δ₁ Δ₂) (parJoin (underlyingLDC P) Δ₁ Δ₂) =
   P.id (parList (underlyingLDC P) (Δ₁++Δ₂)):=by
  exact (eq_of_heq (t5 P (parSplit (underlyingLDC P) Δ₁ Δ₂) (parJoin (underlyingLDC P) Δ₁ Δ₂))).symm.trans (v8 (underlyingLDC P) Δ₁ Δ₂)
 exact hL.trans (h3.trans (h4.trans ((y1 P ((z4 _ _ _).trans (heq_of_eq h5)) HEq.rfl).trans
  ((heq_of_eq (P.cutSingleIn_id_left (z1 P (Δ₁++Δ₂)))).trans (x8 _ _)))))
end
end
section
variable (P:TwoTensorPolyCat)
lemma v1 {Γ Δ:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ Δ) :
  HEq (z2 P f)
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f)
    (z1 P Δ)):=by
 dsimp only[z2]
 exact (w5 _ _).trans ((t4 P _ _).trans
  (y1 P ((x8 _ _).trans (t1 P _ _)) HEq.rfl))
lemma r9 (A:P.Ob) :
  HEq (z0 P [A]) (v3 P A) :=
 t2 P P.uT (P.m A P.unitT)
lemma r5 (B:P.Ob) :
  HEq (z1 P [B]) (w1 P B) :=
 u1 P (P.w B P.unitP) P.uP
lemma j9 (Γ₁ Γ₂:List P.Ob) {X Y:P.Ob}
  (f:P.Poly [tensList (underlyingLDC P) Γ₁] [X])
  (g:P.Poly [tensList (underlyingLDC P) Γ₂] [Y]) :
  HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ₁++Γ₂))
     ((underlyingLDC P).comp (tensSplit (underlyingLDC P) Γ₁ Γ₂) (y9 P f g)))
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂)
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ₁) f)
     (P.cutL (Δ₂:=[]) (S₁:=[X])
      (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g)
      (P.m X Y))):=by
 have h1:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (z0 P (Γ₁++Γ₂)) (tensSplit (underlyingLDC P) Γ₁ Γ₂) (y9 P f g)).symm
 have h2:=z7 P (c8 P Γ₁ Γ₂) HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])
  (g₁:=y9 P f g) (g₂:=y9 P f g)
 have h3:=y7 P (S₁:=[]) (S₂:=Γ₂) (Θ₁:=[]) (Θ₂:=[])
  (z0 P Γ₁)
  (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
   (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
  (y9 P f g)
 have h4:=y7 P (S₁:=[tensList (underlyingLDC P) Γ₁]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (z0 P Γ₂) (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)) (y9 P f g)
 have hm:=v7 P f g
 have hmid:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) Γ₁]) (z0 P Γ₂)
     (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂)))
    (y9 P f g))
   (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂) f
    (P.cutL (Δ₂:=[]) (S₁:=[X])
     (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g) (P.m X Y))):=by
  have ha:=z7 P (t2 P (z0 P Γ₂) (P.m (tensList (underlyingLDC P) Γ₁) (tensList (underlyingLDC P) Γ₂))) HEq.rfl
   (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]) (g₁:=y9 P f g) (g₂:=y9 P f g)
  have hc:=d1 P (S₁:=[]) (S₂:=[]) (S₃:=[])
   f (z0 P Γ₂) (P.cutSingleOut (S₁:=[X]) (S₂:=[]) g (P.m X Y))
  have hd:=y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[X]) (Θ₂:=[])
   (z0 P Γ₂) g (P.m X Y)
  refine ha.trans (h4.trans ?_)
  refine (z7 P HEq.rfl ((z4 _ _ _).trans ((heq_of_eq hm).trans (z4 _ _ _).symm))).trans (hc.trans ?_)
  refine z7 P HEq.rfl ((z4 _ _ _).trans ?_) (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]++Γ₂++[]) (S₂₂:=Γ₂) (hS₁:=rfl) (hS₂:=by simp)
  exact (z7 P HEq.rfl (z4 _ _ _).symm (hS₁:=rfl) (hS₂:=rfl)).trans
   (hd.symm.trans ((z7 P ((t1 P (S₁':=[]) (z0 P Γ₂) g).trans
    (z7 P HEq.rfl (x8 _ _) (hS₁:=rfl) (hS₂:=rfl))).symm HEq.rfl (hS₁:=rfl) (hS₂:=rfl) (hΓ:=by simp)).trans
    (t2 P (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g) (P.m X Y)).symm))
 have h5:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=Γ₂)
  (z0 P Γ₁) f
  (P.cutL (Δ₂:=[]) (S₁:=[X])
   (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g) (P.m X Y))).symm
 exact (z7 P HEq.rfl (z4 _ _ _).symm (hS₁:=rfl) (hS₂:=rfl)).trans
  (h1.trans (h2.trans (h3.trans ((z7 P HEq.rfl ((z4 _ _ _).trans hmid)).trans h5))))
lemma i0 (Δ₁ Δ₂:List P.Ob) {X Y:P.Ob}
  (f:P.Poly [X] [parList (underlyingLDC P) Δ₁])
  (g:P.Poly [Y] [parList (underlyingLDC P) Δ₂]) :
  HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     ((underlyingLDC P).comp (y5 P f g) (parJoin (underlyingLDC P) Δ₁ Δ₂))
     (z1 P (Δ₁++Δ₂)))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
     (P.cutR (S₂:=[]) (Δ₁:=[X])
      (P.w X Y)
      (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂)))
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (z1 P Δ₁))):=by
 have h1:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (y5 P f g) (parJoin (underlyingLDC P) Δ₁ Δ₂) (z1 P (Δ₁++Δ₂))
 have h2:=y1 P HEq.rfl (d6 P Δ₁ Δ₂)
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])
  (f₁:=y5 P f g) (f₂:=y5 P f g)
 have h3:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=Δ₂)
  (y5 P f g)
  (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
   (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
   (z1 P Δ₂))
  (z1 P Δ₁)).symm
 have h4:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[parList (underlyingLDC P) Δ₁]) (Θ₂:=[])
  (y5 P f g)
  (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
  (z1 P Δ₂)).symm
 have hw:=u8 P f g
 have hmid:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (y5 P f g)
    (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
     (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂))
     (z1 P Δ₂)))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
    (P.cutR (S₂:=[]) (Δ₁:=[X]) (P.w X Y)
     (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂)))
    f):=by
  have ha:=y1 P HEq.rfl
   (u1 P (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) Δ₂)) (z1 P Δ₂))
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) (f₁:=y5 P f g) (f₂:=y5 P f g)
  have hc:=d2 P (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[])
   (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) (P.w X Y) g) f (z1 P Δ₂)
  have hd:=x5 P (Δ₁:=[X]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (P.w X Y) g (z1 P Δ₂)
  refine ha.trans (h4.trans ?_)
  refine (y1 P ((z4 _ _ _).trans ((heq_of_eq hw).trans (z4 _ _ _).symm)) HEq.rfl).trans (hc.trans ?_)
  refine y1 P ((z4 _ _ _).trans ?_) HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]++Δ₂++[]) (Δ₂₂:=Δ₂) (hD₁:=rfl) (hD₂:=by simp)
  exact (y1 P (z4 _ _ _).symm HEq.rfl (hD₁:=rfl) (hD₂:=rfl)).trans
   (hd.trans ((y1 P HEq.rfl ((t4 P (Δ₁:=[]) g (z1 P Δ₂)).trans
    (y1 P (x8 _ _) HEq.rfl (hD₁:=rfl) (hD₂:=rfl))).symm (hD₁:=rfl) (hD₂:=rfl) (hP:=by simp)).trans
    (u1 P (P.w X Y) (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂))).symm))
 have h5:=x5 P (Δ₁:=[]) (Δ₂:=Δ₂) (Θ₁:=[]) (Θ₂:=[])
  (P.cutR (S₂:=[]) (Δ₁:=[X]) (P.w X Y)
   (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂)))
  f (z1 P Δ₁)
 exact (y1 P ((t5 P (y5 P f g) (parJoin (underlyingLDC P) Δ₁ Δ₂)).trans (z4 _ _ _).symm) HEq.rfl).trans (h1.trans (h2.trans (h3.trans ((y1 P ((z4 _ _ _).trans hmid) HEq.rfl).trans h5))))
lemma vo (A:P.Ob) :
  z2 P (j1 (underlyingLDC P) A)=P.id A:=by
 apply eq_of_heq
 refine (v1 P _).trans ?_
 refine (y1 P (z7 P (r9 P A) HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])) (r5 P A)
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
 have h2:P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (v3 P A)
    (x1 P (x4 P A) (x2 P A)))
   (w1 P A)=P.id A:=by
  have hc:=eq_of_heq (t5 P
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (v3 P A)
    (x1 P (x4 P A) (x2 P A)))
   (w1 P A))
  rw[←hc]
  change x1 P (x1 P (v3 P A) (x1 P (x4 P A) (x2 P A))) (w1 P A)=P.id A
  rw[←j6 P (v3 P A),r0 P,wr P,r6 P]
 exact heq_of_eq h2
lemma yu :
  z2 P (b2 (underlyingLDC P))=P.uT:=by
 apply eq_of_heq
 refine (v1 P _).trans ?_
 refine (y1 P HEq.rfl (r5 P P.unitT)
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
 have h2:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
  P.uT (x2 P P.unitT) (w1 P P.unitT)
 have h3:P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x2 P P.unitT) (w1 P P.unitT)=P.id P.unitT :=
  (eq_of_heq (t5 P (x2 P P.unitT) (w1 P P.unitT))).symm.trans
   (r6 P P.unitT)
 exact (heq_of_eq h2).trans ((z7 P HEq.rfl (heq_of_eq h3)).trans
  ((heq_of_eq (P.cutSingleOut_id_right P.uT)).trans (x8 _ _)))
lemma yt :
  z2 P (b3 (underlyingLDC P))=P.uP:=by
 apply eq_of_heq
 refine (v1 P _).trans ?_
 refine (y1 P (z7 P (r9 P P.unitP) HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])) HEq.rfl
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
 have h1:P.cutSingleOut (S₁:=[]) (S₂:=[]) (v3 P P.unitP) (x4 P P.unitP)=P.id P.unitP :=
  r0 P P.unitP
 exact (y1 P (heq_of_eq h1) HEq.rfl).trans ((heq_of_eq (P.cutSingleIn_id_left P.uP)).trans (x8 _ _))
lemma yk (A B:P.Ob) :
  z2 P (q5 (underlyingLDC P) A B)=P.m A B:=by
 apply eq_of_heq
 refine (v1 P _).trans ?_
 refine (y1 P (z7 P
  ((t2 P (z0 P [B]) (P.m A (P.tens B P.unitT))).trans
   (z7 P (r9 P B) HEq.rfl (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[])))
  HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]))
  (r5 P (P.tens A B))
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
 have h2:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
   (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (v3 P B) (P.m A (P.tens B P.unitT)))
   (x1 P (y9 P (P.id A) (x4 P B)) (x2 P (P.tens A B))))
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A B) (x2 P (P.tens A B))):=by
  have ha:=y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (v3 P B) (P.m A (P.tens B P.unitT))
   (x1 P (y9 P (P.id A) (x4 P B)) (x2 P (P.tens A B)))
  have hb:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.tens B P.unitT))
    (x1 P (y9 P (P.id A) (x4 P B)) (x2 P (P.tens A B))))
    (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (x4 P B)
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A B) (x2 P (P.tens A B)))):=by
   have hb1:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (P.m A (P.tens B P.unitT)) (y9 P (P.id A) (x4 P B)) (x2 P (P.tens A B))).symm
   have hb2:=v7 P (P.id A) (x4 P B)
   have hb3:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[P.tens B P.unitT])
    (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (x4 P B) (P.m A B))
   have hb4:=y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (x4 P B) (P.m A B) (x2 P (P.tens A B))
   exact (z7 P HEq.rfl (z4 _ _ _).symm (hS₁:=rfl) (hS₂:=rfl)).trans
    (hb1.trans ((z7 P ((heq_of_eq hb2).trans (heq_of_eq hb3)) HEq.rfl).trans
     (hb4.trans (z7 P HEq.rfl (z4 _ _ _)))))
  have hc:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[A]) (Θ₂:=[])
   (v3 P B) (x4 P B)
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A B) (x2 P (P.tens A B)))).symm
  refine ha.trans ((z7 P HEq.rfl ((z4 _ _ _).trans hb)).trans (hc.trans ?_))
  exact (z7 P (heq_of_eq (r0 P B)) HEq.rfl).trans
   (heq_of_eq (P.cutSingleOut_id_left (S₁:=[A]) (S₂:=[]) _))
 have h3:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
  (P.m A B) (x2 P (P.tens A B)) (w1 P (P.tens A B))
 have h4:P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x2 P (P.tens A B)) (w1 P (P.tens A B))=P.id (P.tens A B) :=
  (eq_of_heq (t5 P (x2 P (P.tens A B)) (w1 P (P.tens A B)))).symm.trans
   (r6 P (P.tens A B))
 exact (y1 P h2 HEq.rfl).trans ((heq_of_eq h3).trans
  ((z7 P HEq.rfl (heq_of_eq h4)).trans ((heq_of_eq (P.cutSingleOut_id_right (P.m A B))).trans (x8 _ _))))
lemma yj (A B:P.Ob) :
  z2 P (q6 (underlyingLDC P) A B)=P.w A B:=by
 apply eq_of_heq
 refine (v1 P _).trans ?_
 refine (y1 P (z7 P (r9 P (P.par A B)) HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]))
  ((u1 P (P.w A (P.par B P.unitP)) (z1 P [B])).trans
   (y1 P HEq.rfl (r5 P B) (Δ₁₁:=[A]) (Δ₁₂:=[A]) (Δ₂₁:=[]) (Δ₂₂:=[])))
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
 have h2:P.cutSingleOut (S₁:=[]) (S₂:=[]) (v3 P (P.par A B))
   (x1 P (x4 P (P.par A B)) (y5 P (P.id A) (x2 P B))) =
   y5 P (P.id A) (x2 P B):=by
  change x1 P (v3 P (P.par A B)) (x1 P (x4 P (P.par A B)) (y5 P (P.id A) (x2 P B)))=_
  rw[←j6 P,r0 P,wr P]
 have h3:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (y5 P (P.id A) (x2 P B))
   (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A (P.par B P.unitP)) (w1 P B))) (P.w A B):=by
  have ha:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[A]) (Θ₂:=[])
   (y5 P (P.id A) (x2 P B)) (P.w A (P.par B P.unitP)) (w1 P B)).symm
  have hid:=P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[P.par B P.unitP])
   (P.cutSingleIn (Δ₁:=[A]) (Δ₂:=[]) (P.w A B) (x2 P B))
  have hb:=x5 P (Δ₁:=[A]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (P.w A B) (x2 P B) (w1 P B)
  have hc:P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (x2 P B) (w1 P B)=P.id B :=
   (eq_of_heq (t5 P (x2 P B) (w1 P B))).symm.trans
    (r6 P B)
  refine ha.trans ((y1 P ((z4 _ _ _).trans ((heq_of_eq (u8 P _ _)).trans (heq_of_eq hid))) HEq.rfl).trans ?_)
  refine hb.trans ((y1 P HEq.rfl (heq_of_eq hc)).trans ?_)
  exact heq_of_eq (P.cutSingleIn_id_right (Δ₁:=[A]) (Δ₂:=[]) (P.w A B))
 exact (y1 P (heq_of_eq h2) HEq.rfl).trans h3
end
section
variable (P:TwoTensorPolyCat)
lemma ys (D:LDC) {Γ S₁:List D.Ob} {X:D.Ob} {S₂ Psi:List D.Ob}
  (f:D.Hom (tensList D Γ) (parList D [X])) (g:D.Hom (tensList D (S₁++[X]++S₂)) (parList D Psi)) :
  z3 D f g =
   D.comp (D.comp (tensSplit D (S₁++Γ) S₂)
    (D.comp (D.tensMap
     (D.comp (tensSplit D S₁ Γ)
      (D.comp (D.tensMap (D.id (tensList D S₁)) (D.comp (D.comp f (D.rightUnitP X)) (D.rightUnitTInv X)))
       (tensJoin D S₁ [X])))
     (D.id (tensList D S₂)))
     (tensJoin D (S₁++[X]) S₂))) g:=by
 have htm:∀{A₁ A₂ A₃ A₄ B C:D.Ob} (u₁:D.Hom A₁ A₂) (u₂:D.Hom A₂ A₃) (u₃:D.Hom A₃ A₄) (v:D.Hom (D.tens A₄ B) C),
   D.comp (D.tensMap u₁ (D.id B)) (D.comp (D.tensMap u₂ (D.id B)) (D.comp (D.tensMap u₃ (D.id B)) v)) =
   D.comp (D.tensMap (D.comp u₁ (D.comp u₂ u₃)) (D.id B)) v:=by
  intro _ _ _ _ _ _ u₁ u₂ u₃ v
  rw[←D.comp_assoc (D.tensMap u₁ _),←D.tens_comp,D.id_comp]
  rw[←D.comp_assoc (D.tensMap _ _),←D.tens_comp,D.id_comp,D.comp_assoc]
 dsimp only[z3]
 refine congrArg (fun x=>D.comp (D.comp (tensSplit D (S₁++Γ) S₂) x) g) ?_
 refine (htm _ _ _ _).trans ?_
 refine congrArg (fun x=>D.comp (D.tensMap x (D.id (tensList D S₂))) (tensJoin D (S₁++[X]) S₂)) ?_
 refine (D.comp_assoc (tensSplit D S₁ Γ) _ _).trans (congrArg (D.comp (tensSplit D S₁ Γ)) ?_)
 exact (D.comp_assoc _ _ _).symm.trans (congrArg (fun z=>D.comp z (tensJoin D S₁ [X]))
  ((D.tens_comp _ _ _ _).symm.trans (congrArg (fun w=>D.tensMap w _) (D.id_comp _))))
lemma yq (D:LDC) {Γ Δ₁:List D.Ob} {X:D.Ob} {Δ₂ Psi:List D.Ob}
  (f:(z8 D).Poly Γ (Δ₁++[X]++Δ₂)) (g:(z8 D).Poly [X] Psi) :
  z9 D f g =
   D.comp f (D.comp (parSplit D (Δ₁++[X]) Δ₂)
    (D.comp (D.parMap
     (D.comp (parSplit D Δ₁ [X])
      (D.comp (D.parMap (D.id (parList D Δ₁)) (D.comp (D.rightUnitP X) (D.comp (D.rightUnitTInv X) g)))
       (parJoin D Δ₁ Psi)))
     (D.id (parList D Δ₂)))
     (parJoin D (Δ₁++Psi) Δ₂))):=by
 have hpm:∀{A₁ A₂ A₃ A₄ B C:D.Ob} (u₁:D.Hom A₁ A₂) (u₂:D.Hom A₂ A₃) (u₃:D.Hom A₃ A₄) (v:D.Hom (D.par A₄ B) C),
   D.comp (D.parMap u₁ (D.id B)) (D.comp (D.parMap u₂ (D.id B)) (D.comp (D.parMap u₃ (D.id B)) v)) =
   D.comp (D.parMap (D.comp u₁ (D.comp u₂ u₃)) (D.id B)) v:=by
  intro _ _ _ _ _ _ u₁ u₂ u₃ v
  rw[←D.comp_assoc (D.parMap u₁ _),←D.par_comp,D.id_comp]
  rw[←D.comp_assoc (D.parMap _ _),←D.par_comp,D.id_comp,D.comp_assoc]
 dsimp only[z9]
 rw[hpm]
lemma i7 (Γ₁ Γ₂ A B:List P.Ob)
  (f:P.Poly [tensList (underlyingLDC P) Γ₁] [tensList (underlyingLDC P) A])
  (g:P.Poly [tensList (underlyingLDC P) Γ₂] [tensList (underlyingLDC P) B]) :
  HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ₁++Γ₂))
     ((underlyingLDC P).comp (tensSplit (underlyingLDC P) Γ₁ Γ₂)
      ((underlyingLDC P).comp (y9 P f g) (tensJoin (underlyingLDC P) A B))))
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ₂)
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ₁) f)
     (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) A])
      (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g)
      (P.cutSingleOut (S₁:=[]) (S₂:=[])
       (P.m (tensList (underlyingLDC P) A) (tensList (underlyingLDC P) B))
       (tensJoin (underlyingLDC P) A B)))):=by
 have h1:(underlyingLDC P).comp (tensSplit (underlyingLDC P) Γ₁ Γ₂)
   ((underlyingLDC P).comp (y9 P f g) (tensJoin (underlyingLDC P) A B)) =
   (underlyingLDC P).comp
    ((underlyingLDC P).comp (tensSplit (underlyingLDC P) Γ₁ Γ₂) (y9 P f g))
    (tensJoin (underlyingLDC P) A B):=(j6 P _ _ _).symm
 have h2:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (z0 P (Γ₁++Γ₂))
  ((underlyingLDC P).comp (tensSplit (underlyingLDC P) Γ₁ Γ₂) (y9 P f g))
  (tensJoin (underlyingLDC P) A B)).symm
 have h3:=z7 P (j9 P Γ₁ Γ₂ f g) HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])
  (g₁:=tensJoin (underlyingLDC P) A B) (g₂:=tensJoin (underlyingLDC P) A B)
 have h4:=y7 P (S₁:=[]) (S₂:=Γ₂) (Θ₁:=[]) (Θ₂:=[])
  (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ₁) f)
  (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) A])
   (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g)
   (P.m (tensList (underlyingLDC P) A) (tensList (underlyingLDC P) B)))
  (tensJoin (underlyingLDC P) A B)
 have h5:=y7 P (S₁:=[tensList (underlyingLDC P) A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ₂) g)
  (P.m (tensList (underlyingLDC P) A) (tensList (underlyingLDC P) B))
  (tensJoin (underlyingLDC P) A B)
 refine (z7 P HEq.rfl ((heq_of_eq h1).trans (z4 _ _ _).symm)).trans
  (h2.trans (h3.trans (h4.trans (z7 P HEq.rfl ((z4 _ _ _).trans ?_)))))
 refine (z7 P (t2 P _ _) HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans (h5.trans ?_)
 exact (z7 P HEq.rfl (z4 _ _ _)).trans (t2 P _ _).symm
lemma n8 {Γ S₁:List P.Ob} {X:P.Ob} {S₂ Psi:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ [X])
  (g:(z8 (underlyingLDC P)).Poly (S₁++[X]++S₂) Psi) :
  z2 P (z3 (underlyingLDC P) f g) =
   P.cutSingleOut (S₁:=S₁) (S₂:=S₂) (z2 P f) (z2 P g):=by
 let D:=underlyingLDC P
 let f':P.Poly [tensList D Γ] [X]:=D.comp f (D.rightUnitP X)
 let f'':P.Poly [tensList D Γ] [tensList D [X]]:=D.comp f' (D.rightUnitTInv X)
 let hL:P.Poly [tensList D (S₁++Γ)] [tensList D (S₁++[X])] :=
  D.comp (tensSplit D S₁ Γ) (D.comp (y9 P (P.id (tensList D S₁)) f'') (tensJoin D S₁ [X]))
 let mid':P.Poly [tensList D (S₁++Γ++S₂)] [tensList D (S₁++[X]++S₂)] :=
  D.comp (tensSplit D (S₁++Γ) S₂) (D.comp (y9 P hL (P.id (tensList D S₂))) (tensJoin D (S₁++[X]) S₂))
 have hmid_eq:z3 D f g=D.comp mid' g:=ys D f g
 have hf'':HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f'')
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z2 P f) (z0 P [X])):=by
  have h1:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (z0 P Γ) f' (D.rightUnitTInv X)).symm
  have h2:HEq (z2 P f) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f'):=by
   have ha:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
    (z0 P Γ) f (w1 P X)
   have hb:=t5 P f (w1 P X)
   exact (v1 P f).trans ((y1 P HEq.rfl (r5 P X)).trans
    ((heq_of_eq ha).trans (z7 P HEq.rfl hb.symm (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]))))
  refine (z7 P HEq.rfl (z4 _ _ _).symm).trans (h1.trans ?_)
  exact z7 P h2.symm (r9 P X).symm (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])
 have hhL:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL)
   (P.cutSingleOut (S₁:=S₁) (S₂:=[]) (z2 P f)
    (Eq.mpr (congrArg (fun L=>P.Poly L [tensList D (S₁++[X])]) (append_nil (S₁++[X])))
     (z0 P (S₁++[X])))):=by
  have ht:=i7 P S₁ Γ S₁ [X] (P.id (tensList D S₁)) f''
  have hid:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P S₁) (P.id (tensList D S₁))) (z0 P S₁) :=
   (heq_of_eq (P.cutSingleOut_id_right (z0 P S₁))).trans (x8 _ _)
  have hcut:=(t1 P (S₁':=[]) (z0 P Γ) f'').trans
   ((z7 P HEq.rfl (x8 _ _) (hS₁:=rfl) (hS₂:=rfl)).trans hf'')
  have hpull:HEq (P.cutL (Δ₂:=[]) (S₁:=[tensList (underlyingLDC P) S₁])
     (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ) f'')
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList (underlyingLDC P) S₁) (tensList (underlyingLDC P) [X])) (tensJoin (underlyingLDC P) S₁ [X])))
    (P.cutSingleOut (S₁:=[tensList D S₁]) (S₂:=[]) (z2 P f)
     (P.cutL (Δ₂:=[]) (S₁:=[tensList D S₁]) (z0 P [X])
      (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D S₁) (tensList D [X])) (tensJoin D S₁ [X])))):=by
   have ha:=t2 P (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ) f'')
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D S₁) (tensList D [X])) (tensJoin D S₁ [X]))
   have hb:=y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[tensList D S₁]) (Θ₂:=[])
    (z2 P f) (z0 P [X])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D S₁) (tensList D [X])) (tensJoin D S₁ [X]))
   refine ha.trans ((z7 P hcut HEq.rfl (hS₁:=rfl) (hS₂:=rfl) (hΓ:=by simp)).trans (hb.trans ?_))
   exact z7 P HEq.rfl ((z4 _ _ _).trans (t2 P _ _).symm)
    (S₁₁:=[tensList D S₁]) (S₁₂:=[tensList D S₁]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)
  have hpar:=d1 P (S₁:=[]) (S₂:=[]) (S₃:=[])
   (z0 P S₁) (z2 P f)
   (P.cutL (Δ₂:=[]) (S₁:=[tensList D S₁]) (z0 P [X])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D S₁) (tensList D [X])) (tensJoin D S₁ [X])))
  refine ht.trans ((z7 P hid hpull (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=Γ) (S₂₂:=Γ++[]) (hS₁:=rfl) (hS₂:=by simp) (hΓ:=by simp)).trans ?_)
  refine (z7 P HEq.rfl (z4 _ _ _).symm (hS₁:=rfl) (hS₂:=rfl)).trans (hpar.symm.trans ?_)
  exact z7 P HEq.rfl (((z4 _ _ _).trans (e4 P S₁ [X])).trans (x8 _ _).symm)
   (S₁₁:=[]++S₁++[]) (S₁₂:=S₁) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=by simp) (hS₂:=rfl)
 have hmid:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ++S₂)) mid')
   (P.cutSingleOut (S₁:=S₁) (S₂:=S₂) (z2 P f) (z0 P (S₁++[X]++S₂))):=by
  have ht:=i7 P (S₁++Γ) S₂ (S₁++[X]) S₂ hL (P.id (tensList D S₂))
  have hid:HEq (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P S₂) (P.id (tensList D S₂))) (z0 P S₂) :=
   (t1 P (S₁':=[]) (z0 P S₂) (P.id (tensList D S₂))).trans
    ((z7 P HEq.rfl (x8 _ _) (hS₁:=rfl) (hS₂:=rfl)).trans
     ((heq_of_eq (P.cutSingleOut_id_right (z0 P S₂))).trans (x8 _ _)))
  have hcutR:HEq (P.cutL (Δ₂:=[]) (S₁:=[tensList D (S₁++[X])])
     (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P S₂) (P.id (tensList D S₂)))
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D (S₁++[X])) (tensList D S₂)) (tensJoin D (S₁++[X]) S₂)))
    (P.cutL (Δ₂:=[]) (S₁:=[tensList D (S₁++[X])]) (z0 P S₂)
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D (S₁++[X])) (tensList D S₂)) (tensJoin D (S₁++[X]) S₂))) :=
   (t2 P _ _).trans ((z7 P hid HEq.rfl (hS₁:=rfl) (hS₂:=rfl) (hΓ:=by simp)).trans
    (t2 P _ _).symm)
  have hseq:=y7 P (S₁:=S₁) (S₂:=[]) (Θ₁:=[]) (Θ₂:=S₂)
   (z2 P f)
   (Eq.mpr (congrArg (fun L=>P.Poly L [tensList D (S₁++[X])]) (append_nil (S₁++[X])))
    (z0 P (S₁++[X])))
   (P.cutL (Δ₂:=[]) (S₁:=[tensList D (S₁++[X])]) (z0 P S₂)
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (tensList D (S₁++[X])) (tensList D S₂)) (tensJoin D (S₁++[X]) S₂)))
  refine ht.trans ((z7 P hhL hcutR (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂) (S₂₂:=S₂) (hS₁:=rfl) (hS₂:=rfl)).trans ?_)
  refine hseq.trans (z7 P HEq.rfl ((z4 _ _ _).trans ?_)
   (S₁₁:=[]++S₁) (S₁₂:=S₁) (S₂₁:=[]++S₂) (S₂₂:=S₂) (hS₁:=by simp) (hS₂:=by simp))
  exact (z7 P (x8 _ _) HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂) (S₂₂:=S₂) (hS₁:=rfl) (hS₂:=rfl) (hΓ:=by simp)).trans
   (e4 P (S₁++[X]) S₂)
 apply eq_of_heq
 rw[hmid_eq]
 refine (v1 P (D.comp mid' g)).trans ?_
 have h1:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (z0 P (S₁++Γ++S₂)) mid' g).symm
 have h2:=y7 P (S₁:=S₁) (S₂:=S₂) (Θ₁:=[]) (Θ₂:=[])
  (z2 P f) (z0 P (S₁++[X]++S₂)) g
 let gcast:P.Poly (S₁++[X]++S₂) [parList D Psi] :=
  Eq.mp (congrArg (fun L=>P.Poly L [parList D Psi]) (by simp))
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++[X]++S₂)) g)
 have h3:=P.cutSingleOut_cutSingleIn (S₁:=S₁) (S₂:=S₂) (Δ₁:=[]) (Δ₂:=[])
  (z2 P f) gcast (z1 P Psi)
 have hgcast:HEq gcast (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++[X]++S₂)) g):=u4 _ _
 exact (y1 P ((z7 P HEq.rfl (z4 _ _ _).symm).trans
  (h1.trans ((z7 P hmid HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
   (h2.trans (z7 P HEq.rfl ((z4 _ _ _).trans hgcast.symm)
    (S₁₁:=[]++S₁) (S₁₂:=S₁) (S₂₁:=S₂++[]) (S₂₂:=S₂) (hS₁:=by simp) (hS₂:=by simp))))))
  HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans
  ((heq_of_eq h3).trans (z7 P HEq.rfl
   ((y1 P hgcast HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hΓ:=by simp)).trans
    (v1 P g).symm)
   (S₁₁:=S₁) (S₁₂:=S₁) (S₂₁:=S₂) (S₂₂:=S₂) (hS₁:=rfl) (hS₂:=rfl)))
lemma i1 (Δ₁ Δ₂ A B:List P.Ob)
  (f:P.Poly [parList (underlyingLDC P) A] [parList (underlyingLDC P) Δ₁])
  (g:P.Poly [parList (underlyingLDC P) B] [parList (underlyingLDC P) Δ₂]) :
  HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     ((underlyingLDC P).comp (parSplit (underlyingLDC P) A B)
      ((underlyingLDC P).comp (y5 P f g) (parJoin (underlyingLDC P) Δ₁ Δ₂)))
     (z1 P (Δ₁++Δ₂)))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂)
     (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) A])
      (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
       (parSplit (underlyingLDC P) A B)
       (P.w (parList (underlyingLDC P) A) (parList (underlyingLDC P) B)))
      (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂)))
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (z1 P Δ₁))):=by
 have h1:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (parSplit (underlyingLDC P) A B)
  ((underlyingLDC P).comp (y5 P f g) (parJoin (underlyingLDC P) Δ₁ Δ₂))
  (z1 P (Δ₁++Δ₂))
 have h2:=y1 P HEq.rfl (i0 P Δ₁ Δ₂ f g)
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])
  (f₁:=parSplit (underlyingLDC P) A B) (f₂:=parSplit (underlyingLDC P) A B)
 have h3:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=Δ₂)
  (parSplit (underlyingLDC P) A B)
  (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) A])
   (P.w (parList (underlyingLDC P) A) (parList (underlyingLDC P) B))
   (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂)))
  (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (z1 P Δ₁))).symm
 have h4:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[parList (underlyingLDC P) A]) (Θ₂:=[])
  (parSplit (underlyingLDC P) A B)
  (P.w (parList (underlyingLDC P) A) (parList (underlyingLDC P) B))
  (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Δ₂))).symm
 refine (y1 P ((t5 P _ _).trans (z4 _ _ _).symm) HEq.rfl).trans
  (h1.trans (h2.trans (h3.trans (y1 P ((z4 _ _ _).trans ?_) HEq.rfl))))
 refine (y1 P HEq.rfl (u1 P _ _) (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans (h4.trans ?_)
 exact (y1 P (z4 _ _ _) HEq.rfl).trans (u1 P _ _).symm
lemma m0 {Γ Δ₁:List P.Ob} {X:P.Ob} {Δ₂ Psi:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ (Δ₁++[X]++Δ₂))
  (g:(z8 (underlyingLDC P)).Poly [X] Psi) :
  z2 P (z9 (underlyingLDC P) f g) =
   P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂) (z2 P f) (z2 P g):=by
 let D:=underlyingLDC P
 let g':P.Poly [X] [parList D Psi]:=D.comp (D.rightUnitTInv X) g
 let g'':P.Poly [parList D [X]] [parList D Psi]:=D.comp (D.rightUnitP X) g'
 let hL:P.Poly [parList D (Δ₁++[X])] [parList D (Δ₁++Psi)] :=
  D.comp (parSplit D Δ₁ [X]) (D.comp (y5 P (P.id (parList D Δ₁)) g'') (parJoin D Δ₁ Psi))
 let mid':P.Poly [parList D (Δ₁++[X]++Δ₂)] [parList D (Δ₁++Psi++Δ₂)] :=
  D.comp (parSplit D (Δ₁++[X]) Δ₂) (D.comp (y5 P hL (P.id (parList D Δ₂))) (parJoin D (Δ₁++Psi) Δ₂))
 have hmid_eq:z9 D f g=D.comp f mid':=yq D f g
 have hg'':HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g'' (z1 P Psi))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (z1 P [X]) (z2 P g)):=by
  have h1:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (D.rightUnitP X) g' (z1 P Psi)
  have h2:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g' (z1 P Psi)) (z2 P g) :=
   (y1 P (z7 P (r9 P X).symm HEq.rfl
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])) HEq.rfl
    (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans (v1 P g).symm
  exact (y1 P ((t5 P _ _).trans (z4 _ _ _).symm) HEq.rfl).trans
   (h1.trans (y1 P (r5 P X).symm h2
    (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])))
 have hhL:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hL (z1 P (Δ₁++Psi)))
   (P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=[])
    (Eq.mpr (congrArg (fun L=>P.Poly [parList D (Δ₁++[X])] L) (append_nil (Δ₁++[X])))
     (z1 P (Δ₁++[X])))
    (z2 P g)):=by
  have ht:=i1 P Δ₁ Psi Δ₁ [X] (P.id (parList D Δ₁)) g''
  have hid:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.id (parList D Δ₁)) (z1 P Δ₁)) (z1 P Δ₁) :=
   (heq_of_eq (P.cutSingleIn_id_left (z1 P Δ₁))).trans (x8 _ _)
  have hcut:=(t4 P (Δ₁:=[]) g'' (z1 P Psi)).trans
   ((y1 P (x8 _ _) HEq.rfl (hD₁:=rfl) (hD₂:=rfl)).trans hg'')
  have hpull:HEq (P.cutR (S₂:=[]) (Δ₁:=[parList (underlyingLDC P) Δ₁])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit (underlyingLDC P) Δ₁ [X]) (P.w (parList (underlyingLDC P) Δ₁) (parList (underlyingLDC P) [X])))
     (P.cutR (S₂:=[]) (Δ₁:=[]) g'' (z1 P Psi)))
    (P.cutSingleIn (Δ₁:=[parList D Δ₁]) (Δ₂:=[])
     (P.cutR (S₂:=[]) (Δ₁:=[parList D Δ₁])
      (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w (parList D Δ₁) (parList D [X])))
      (z1 P [X]))
     (z2 P g)):=by
   have ha:=u1 P
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w (parList D Δ₁) (parList D [X])))
    (P.cutR (S₂:=[]) (Δ₁:=[]) g'' (z1 P Psi))
   have hb:=(x5 P (Δ₁:=[parList D Δ₁]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w (parList D Δ₁) (parList D [X])))
    (z1 P [X]) (z2 P g)).symm
   refine ha.trans ((y1 P HEq.rfl hcut (hD₁:=rfl) (hD₂:=rfl) (hP:=by simp)).trans (hb.trans ?_))
   exact y1 P ((z4 _ _ _).trans (u1 P _ _).symm) HEq.rfl
    (Δ₁₁:=[parList D Δ₁]) (Δ₁₂:=[parList D Δ₁]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)
  have hpar:=d2 P (Δ₁:=[]) (Δ₂:=[]) (Δ₃:=[])
   (P.cutR (S₂:=[]) (Δ₁:=[parList D Δ₁])
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w (parList D Δ₁) (parList D [X])))
    (z1 P [X]))
   (z1 P Δ₁) (z2 P g)
  refine ht.trans ((y1 P hpull hid (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Psi) (Δ₂₂:=Psi++[]) (hD₁:=rfl) (hD₂:=by simp) (hP:=by simp)).trans ?_)
  refine (y1 P (z4 _ _ _).symm HEq.rfl (hD₁:=rfl) (hD₂:=rfl)).trans (hpar.symm.trans ?_)
  exact y1 P (((z4 _ _ _).trans (i9 P Δ₁ [X])).trans (x8 _ _).symm) HEq.rfl
   (Δ₁₁:=[]++Δ₁++[]) (Δ₁₂:=Δ₁) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=by simp) (hD₂:=rfl)
 have hmid:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) mid' (z1 P (Δ₁++Psi++Δ₂)))
   (P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂) (z1 P (Δ₁++[X]++Δ₂)) (z2 P g)):=by
  have ht:=i1 P (Δ₁++Psi) Δ₂ (Δ₁++[X]) Δ₂ hL (P.id (parList D Δ₂))
  have hid:HEq (P.cutR (S₂:=[]) (Δ₁:=[]) (P.id (parList D Δ₂)) (z1 P Δ₂)) (z1 P Δ₂) :=
   (t4 P (Δ₁:=[]) (P.id (parList D Δ₂)) (z1 P Δ₂)).trans
    ((y1 P (x8 _ _) HEq.rfl (hD₁:=rfl) (hD₂:=rfl)).trans
     ((heq_of_eq (P.cutSingleIn_id_left (z1 P Δ₂))).trans (x8 _ _)))
  have hcutR:HEq (P.cutR (S₂:=[]) (Δ₁:=[parList D (Δ₁++[X])])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D (Δ₁++[X]) Δ₂) (P.w (parList D (Δ₁++[X])) (parList D Δ₂)))
     (P.cutR (S₂:=[]) (Δ₁:=[]) (P.id (parList D Δ₂)) (z1 P Δ₂)))
    (P.cutR (S₂:=[]) (Δ₁:=[parList D (Δ₁++[X])])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D (Δ₁++[X]) Δ₂) (P.w (parList D (Δ₁++[X])) (parList D Δ₂)))
     (z1 P Δ₂)) :=
   (u1 P _ _).trans ((y1 P HEq.rfl hid (hD₁:=rfl) (hD₂:=rfl) (hP:=by simp)).trans
    (u1 P _ _).symm)
  have hseq:=(x5 P (Δ₁:=[]) (Δ₂:=Δ₂) (Θ₁:=Δ₁) (Θ₂:=[])
   (P.cutR (S₂:=[]) (Δ₁:=[parList D (Δ₁++[X])])
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D (Δ₁++[X]) Δ₂) (P.w (parList D (Δ₁++[X])) (parList D Δ₂)))
    (z1 P Δ₂))
   (Eq.mpr (congrArg (fun L=>P.Poly [parList D (Δ₁++[X])] L) (append_nil (Δ₁++[X])))
    (z1 P (Δ₁++[X])))
   (z2 P g)).symm
  refine ht.trans ((y1 P hcutR hhL (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂) (Δ₂₂:=Δ₂) (hD₁:=rfl) (hD₂:=rfl)).trans ?_)
  refine hseq.trans (y1 P ((z4 _ _ _).trans ?_) HEq.rfl
   (Δ₁₁:=[]++Δ₁) (Δ₁₂:=Δ₁) (Δ₂₁:=[]++Δ₂) (Δ₂₂:=Δ₂) (hD₁:=by simp) (hD₂:=by simp))
  exact (y1 P HEq.rfl (x8 _ _) (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂) (Δ₂₂:=Δ₂) (hD₁:=rfl) (hD₂:=rfl) (hP:=by simp)).trans
   (i9 P (Δ₁++[X]) Δ₂)
 apply eq_of_heq
 rw[hmid_eq]
 refine (v1 P (D.comp f mid')).trans ?_
 have h1:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
  (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f) mid' (z1 P (Δ₁++Psi++Δ₂))
 have h2:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=Δ₁) (Θ₂:=Δ₂)
  (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f)
  (z1 P (Δ₁++[X]++Δ₂)) (z2 P g)).symm
 have h0:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) (D.comp f mid'))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f) mid') :=
  (z7 P HEq.rfl (t5 P f mid') (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
   (heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
    (z0 P Γ) f mid')).symm
 refine (y1 P (h0.trans (z4 _ _ _).symm) HEq.rfl).trans
  (h1.trans ((y1 P HEq.rfl hmid (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_))
 exact h2.trans (y1 P ((z4 _ _ _).trans (v1 P f).symm) HEq.rfl
  (Δ₁₁:=[]++Δ₁) (Δ₁₂:=Δ₁) (Δ₂₁:=Δ₂++[]) (Δ₂₂:=Δ₂) (hD₁:=by simp) (hD₂:=by simp))
lemma yp {A B:P.Ob} {Γ₁ Γ₂ Δ:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly (Γ₁++[A,B]++Γ₂) Δ) :
  z2 P (q1 (underlyingLDC P) f)=P.packTens (z2 P f):=by
 have h1:=(P.packTens_m_cancel (z2 P (q1 (underlyingLDC P) f))).symm
 have h2:P.cutSingleOut (S₁:=Γ₁) (S₂:=Γ₂) (P.m A B)
   (z2 P (q1 (underlyingLDC P) f))=z2 P f:=by
  have ha:=congrArg (fun x=>P.cutSingleOut (S₁:=Γ₁) (S₂:=Γ₂) x
   (z2 P (q1 (underlyingLDC P) f))) (yk P A B).symm
  have hb:=(n8 P (q5 (underlyingLDC P) A B) (q1 (underlyingLDC P) f)).symm
  have hc:z3 (underlyingLDC P) (q5 (underlyingLDC P) A B) (q1 (underlyingLDC P) f)=f :=
   (z8 (underlyingLDC P)).m_packTens_cancel f
  exact ha.trans (hb.trans (congrArg (z2 P) hc))
 exact h1.trans (congrArg P.packTens h2)
lemma zw {Γ₁ Γ₂ Δ:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly (Γ₁++Γ₂) Δ) :
  z2 P (t6 (underlyingLDC P) f)=P.insertUnitT (z2 P f):=by
 have h1:=(P.insertUnitT_uT_cancel (z2 P (t6 (underlyingLDC P) f))).symm
 refine h1.trans (congrArg P.insertUnitT (eq_of_heq ((u4 _ _).trans ?_)))
 have ha:P.cutSingleOut (S₁:=Γ₁) (S₂:=Γ₂) P.uT
   (z2 P (t6 (underlyingLDC P) f)) =
   z2 P (z3 (underlyingLDC P) (b2 (underlyingLDC P)) (t6 (underlyingLDC P) f)) :=
  (congrArg (fun x=>P.cutSingleOut (S₁:=Γ₁) (S₂:=Γ₂) x
   (z2 P (t6 (underlyingLDC P) f))) (yu P).symm).trans
   (n8 P (b2 (underlyingLDC P)) (t6 (underlyingLDC P) f)).symm
 have hb:HEq (z3 (underlyingLDC P) (b2 (underlyingLDC P)) (t6 (underlyingLDC P) f)) f :=
  (heq_of_eq ((z8 (underlyingLDC P)).uT_insertUnitT_cancel f)).trans (x8 _ _)
 have hc:∀{Γ':List P.Ob} (hΓ:Γ'=Γ₁++Γ₂) (x:(z8 (underlyingLDC P)).Poly Γ' Δ),
   HEq x f->HEq (z2 P x) (z2 P f):=by
  intro _ hΓ x hx;subst hΓ;rw[eq_of_heq hx]
 exact (heq_of_eq ha).trans (hc (congrArg (·++_) (append_nil _)) _ hb)
lemma yc {A B:P.Ob} {Γ Δ₁ Δ₂:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ (Δ₁++[A,B]++Δ₂)) :
  z2 P (q7 (underlyingLDC P) f)=P.packPar (z2 P f):=by
 have h1:=(P.packPar_w_cancel (z2 P (q7 (underlyingLDC P) f))).symm
 have h2:P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂)
   (z2 P (q7 (underlyingLDC P) f)) (P.w A B)=z2 P f:=by
  have ha:=congrArg (fun x=>P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂)
   (z2 P (q7 (underlyingLDC P) f)) x) (yj P A B).symm
  have hb:=(m0 P (q7 (underlyingLDC P) f) (q6 (underlyingLDC P) A B)).symm
  have hc:z9 (underlyingLDC P) (q7 (underlyingLDC P) f) (q6 (underlyingLDC P) A B)=f :=
   (z8 (underlyingLDC P)).w_packPar_cancel f
  exact ha.trans (hb.trans (congrArg (z2 P) hc))
 exact h1.trans (congrArg P.packPar h2)
lemma zv {Γ Δ₁ Δ₂:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ (Δ₁++Δ₂)) :
  z2 P (t7 (underlyingLDC P) f)=P.insertUnitP (z2 P f):=by
 have h1:=(P.insertUnitP_uP_cancel (z2 P (t7 (underlyingLDC P) f))).symm
 refine h1.trans (congrArg P.insertUnitP (eq_of_heq ((u4 _ _).trans ?_)))
 have ha:P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂)
   (z2 P (t7 (underlyingLDC P) f)) P.uP =
   z2 P (z9 (underlyingLDC P) (t7 (underlyingLDC P) f) (b3 (underlyingLDC P))) :=
  (congrArg (fun x=>P.cutSingleIn (Δ₁:=Δ₁) (Δ₂:=Δ₂)
   (z2 P (t7 (underlyingLDC P) f)) x) (yt P).symm).trans
   (m0 P (t7 (underlyingLDC P) f) (b3 (underlyingLDC P))).symm
 have hb:HEq (z9 (underlyingLDC P) (t7 (underlyingLDC P) f) (b3 (underlyingLDC P))) f :=
  (heq_of_eq ((z8 (underlyingLDC P)).uP_insertUnitP_cancel f)).trans (x8 _ _)
 have hc:∀{Δ':List P.Ob} (hΔ:Δ'=Δ₁++Δ₂) (x:(z8 (underlyingLDC P)).Poly Γ Δ'),
   HEq x f->HEq (z2 P x) (z2 P f):=by
  intro _ hΔ x hx;subst hΔ;rw[eq_of_heq hx]
 exact (heq_of_eq ha).trans (hc (congrArg (·++_) (append_nil _)) _ hb)
end
section
variable (P:TwoTensorPolyCat)
lemma d7 {Γ:List P.Ob} {X:P.Ob} {S₂ Psi:List P.Ob}
  (f:P.Poly Γ [X]) (g:P.Poly (X :: S₂) Psi) :
  HEq (P.cutR (Δ₁:=[]) f g)
   (P.cutSingleOut (S₁:=[]) (S₂:=S₂) f g):=by
 have h1:=P.cutR_cutSingleOut_left (Δ₁:=[]) (X:=X) (Y:=X) (S₂':=S₂) f (P.id X) g
 have h2:P.cutR (Δ₁:=[]) (P.id X) g=g:=P.cutR_id_left g
 have h3:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) f (P.id X)) f :=
  (heq_of_eq (P.cutSingleOut_id_right f)).trans (x8 _ _)
 have h4:HEq (P.cutR (Δ₁:=[]) (by have _u:=P.cutSingleOut (S₁:=[]) (S₂:=[]) f (P.id X);simp only[nil_append,append_nil] at _u ⊢;exact _u) g)
   (P.cutR (Δ₁:=[]) f g) :=
  j8 P ((u4 _ _).trans h3) HEq.rfl (hD:=rfl) (hS:=rfl) (hΓ:=by simp)
 exact h4.symm.trans ((heq_of_eq h1).trans
  (z7 P HEq.rfl (heq_of_eq h2) (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂) (S₂₂:=S₂) (hS₁:=rfl) (hS₂:=rfl)))
lemma d8 {Γ:List P.Ob} {X:P.Ob} {Δ₂ Psi:List P.Ob}
  (f:P.Poly Γ (X :: Δ₂)) (g:P.Poly [X] Psi) :
  HEq (P.cutL (S₁:=[]) f g)
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂) f g):=by
 have h1:=P.cutL_cutSingleIn_right (S₁:=[]) (Δ₂:=Δ₂) (X:=X) (Y:=X) f (P.id X) g
 have h2:HEq (P.cutL (S₁:=[]) f (P.id X)) f:=heq_of_eq (P.cutL_id_right f)
 have h3:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.id X) g) g :=
  heq_of_eq (P.cutSingleOut_id_left (S₁:=[]) (S₂:=[]) g)
 have h4:HEq (P.cutL (S₁:=[]) f (by have _u:=P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.id X) g;simp only[nil_append,append_nil] at _u ⊢;exact _u))
   (P.cutL (S₁:=[]) f g) :=
  g9 P HEq.rfl ((u4 _ _).trans h3) (hS:=rfl) (hD:=rfl) (hP:=by simp)
 exact h4.symm.trans ((heq_of_eq h1).trans
  (y1 P h2 HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂) (Δ₂₂:=Δ₂) (hD₁:=rfl) (hD₂:=rfl)))
lemma xc {Γ Δ₂ S₁:List P.Ob} {X:P.Ob} {Psi:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ (X :: Δ₂))
  (g:(z8 (underlyingLDC P)).Poly (S₁++[X]) Psi) :
  z2 P (s2 (underlyingLDC P) f g) =
   P.cutL (z2 P f) (z2 P g):=by
 let D:=underlyingLDC P
 let A:=tensList D S₁
 let C:=parList D Δ₂
 let g':P.Poly [P.tens A X] [parList D Psi] :=
  D.comp (D.tensMap (D.id A) (D.rightUnitTInv X)) (D.comp (tensJoin D S₁ [X]) g)
 let hL:P.Poly [tensList D (S₁++Γ)] [P.tens A (P.par X C)] :=
  D.comp (tensSplit D S₁ Γ) (y9 P (P.id A) f)
 let hR:P.Poly [P.par (P.tens A X) C] [parList D (Psi++Δ₂)] :=
  D.comp (y5 P g' (P.id C)) (parJoin D Psi Δ₂)
 have hdef:s2 D f g=D.comp hL (D.comp (x9 P A X C) hR):=by
  dsimp only[s2,hL,hR,g',A,C]
  exact (D.comp_assoc (tensSplit D S₁ Γ) _ _).symm
 have hleft:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL)
   (P.cutSingleOut (S₁:=[]) (S₂:=([]++Γ++[])++[]) (z0 P S₁)
    (P.cutSingleOut (S₁:=[A]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f)
     (P.m A (P.par X C)))):=by
  have ht:=j9 P S₁ Γ (P.id A) f
  have hid:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P S₁) (P.id A)) (z0 P S₁) :=
   (heq_of_eq (P.cutSingleOut_id_right (z0 P S₁))).trans (x8 _ _)
  have hinner:HEq (P.cutL (Δ₂:=[]) (S₁:=[A]) (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P Γ) f) (P.m A (P.par X C)))
    (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f) (P.m A (P.par X C))) :=
   (t2 P _ _).trans (z7 P ((t1 P (S₁':=[]) (z0 P Γ) f).trans
    (z7 P HEq.rfl (x8 _ _) (hS₁:=rfl) (hS₂:=rfl))) HEq.rfl
    (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl) (hΓ:=by simp))
  exact ht.trans (z7 P hid hinner (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=Γ) (S₂₂:=([]++Γ++[])++[])
   (hS₁:=rfl) (hS₂:=by simp) (hΓ:=by simp))
 have hright:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hR (z1 P (Psi++Δ₂)))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂++[])
    (P.cutSingleIn (Δ₁:=[P.tens A X]) (Δ₂:=[]) (P.w (P.tens A X) C) (z1 P Δ₂))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g' (z1 P Psi))):=by
  have ht:=i0 P Psi Δ₂ g' (P.id C)
  have hid:HEq (P.cutR (S₂:=[]) (Δ₁:=[]) (P.id C) (z1 P Δ₂)) (z1 P Δ₂) :=
   (t4 P (Δ₁:=[]) (P.id C) (z1 P Δ₂)).trans
    ((y1 P (x8 _ _) HEq.rfl (hD₁:=rfl) (hD₂:=rfl)).trans
     ((heq_of_eq (P.cutSingleIn_id_left (z1 P Δ₂))).trans (x8 _ _)))
  have hinner:HEq (P.cutR (S₂:=[]) (Δ₁:=[P.tens A X]) (P.w (P.tens A X) C) (P.cutR (S₂:=[]) (Δ₁:=[]) (P.id C) (z1 P Δ₂)))
    (P.cutSingleIn (Δ₁:=[P.tens A X]) (Δ₂:=[]) (P.w (P.tens A X) C) (z1 P Δ₂)) :=
   (u1 P _ _).trans (y1 P HEq.rfl hid
    (Δ₁₁:=[P.tens A X]) (Δ₁₂:=[P.tens A X]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl) (hP:=by simp))
  exact ht.trans (y1 P hinner HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂) (Δ₂₂:=Δ₂++[])
   (hD₁:=rfl) (hD₂:=by simp) (hP:=by simp))
 let f0:P.Poly Γ [P.par X C] :=
  Eq.mp (congrArg (fun L=>P.Poly L [P.par X C]) (by simp))
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f)
 have hf0:HEq f0 (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f):=u4 _ _
 have hf_eq:HEq (P.cutR (S₂:=[]) (Δ₁:=[X])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w X C))
    (z1 P Δ₂))
   (z2 P f):=by
  have ha:=(u1 P (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w X C)) (z1 P Δ₂))
  have hd:HEq (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w X C)) (z1 P Δ₂))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) (P.w X C) (z1 P Δ₂))) :=
   heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[X]) (Δ₂:=[]) f0 (P.w X C) (z1 P Δ₂))
  have he:HEq (P.cutSingleIn (Δ₁:=[X]) (Δ₂:=[]) (P.w X C) (z1 P Δ₂)) (z1 P (X :: Δ₂)) :=
   (u1 P (P.w X C) (z1 P Δ₂)).symm
  have hfin:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (z1 P (X :: Δ₂)))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f) (z1 P (X :: Δ₂))) :=
   (z7 P hf0 HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
    ((y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (z0 P Γ) f (z1 P (X :: Δ₂))).trans
     ((z7 P HEq.rfl ((z4 _ _ _).trans (t5 P f (z1 P (X :: Δ₂))))
      (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
      (heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
       (z0 P Γ) f (z1 P (X :: Δ₂)))).symm))
  exact ha.trans (hd.trans ((z7 P HEq.rfl he (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl) (hP:=by simp)).trans
   (hfin.trans (v1 P f).symm)))
 let g1:P.Poly [P.tens A X] Psi :=
  Eq.mp (congrArg (fun L=>P.Poly [P.tens A X] L) (by simp))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g' (z1 P Psi))
 have hg1:HEq g1 (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g' (z1 P Psi)):=u4 _ _
 have hg_eq:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[X]) (z0 P S₁)
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g1))
   (z2 P g):=by
  have hm1:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X)
     (D.comp (D.tensMap (D.id A) (D.rightUnitTInv X)) (tensJoin D S₁ [X])))
    (P.cutL (Δ₂:=[]) (S₁:=[A]) (z0 P [X])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (tensList D [X])) (tensJoin D S₁ [X]))):=by
   have ha:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (P.m A X) (y9 P (P.id A) (D.rightUnitTInv X)) (tensJoin D S₁ [X])).symm
   have hb:=v7 P (P.id A) (D.rightUnitTInv X)
   have hc:=P.cutSingleOut_id_left (S₁:=[]) (S₂:=[X])
    (P.cutSingleOut (S₁:=[A]) (S₂:=[]) (D.rightUnitTInv X) (P.m A (tensList D [X])))
   have hd:=y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (D.rightUnitTInv X) (P.m A (tensList D [X])) (tensJoin D S₁ [X])
   exact (z7 P HEq.rfl (z4 _ _ _).symm).trans
    (ha.trans ((z7 P ((heq_of_eq hb).trans (heq_of_eq hc)) HEq.rfl).trans
     (hd.trans ((z7 P (r9 P X).symm (z4 _ _ _)
      (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)).trans
      (t2 P _ _).symm))))
  have hg'_assoc:g'=D.comp (D.comp (D.tensMap (D.id A) (D.rightUnitTInv X)) (tensJoin D S₁ [X])) g :=
   (D.comp_assoc _ _ _).symm
  have hstep1:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g1)
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g') (z1 P Psi)) :=
   (z7 P HEq.rfl hg1 (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
    (heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
     (P.m A X) g' (z1 P Psi))).symm
  have hstep2:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[X]) (z0 P S₁)
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g'))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++[X])) g):=by
   have ha:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (P.m A X) (D.comp (D.tensMap (D.id A) (D.rightUnitTInv X)) (tensJoin D S₁ [X])) g).symm
   have hb:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g')
     (P.cutSingleOut (S₁:=[]) (S₂:=[])
      (P.cutL (Δ₂:=[]) (S₁:=[A]) (z0 P [X])
       (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (tensList D [X])) (tensJoin D S₁ [X]))) g) :=
    (z7 P HEq.rfl ((heq_of_eq hg'_assoc).trans (z4 _ _ _).symm)).trans
     (ha.trans (z7 P hm1 HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)))
   have hc:=(y7 P (S₁:=[]) (S₂:=[X]) (Θ₁:=[]) (Θ₂:=[])
    (z0 P S₁)
    (P.cutL (Δ₂:=[]) (S₁:=[A]) (z0 P [X])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (tensList D [X])) (tensJoin D S₁ [X]))) g).symm
   exact (z7 P HEq.rfl (hb.trans (z4 _ _ _).symm)
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[X]) (S₂₂:=[X]) (hS₁:=rfl) (hS₂:=rfl)).trans
    (hc.trans (z7 P (e4 P S₁ [X]) HEq.rfl
     (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)))
  have hstep3:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[X]) (Δ₁:=[]) (Δ₂:=[])
   (z0 P S₁)
   (Eq.mp (congrArg (fun L=>P.Poly L [parList D Psi]) (append_nil [A,X]))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g'))
   (z1 P Psi)
  have hmp:HEq (Eq.mp (congrArg (fun L=>P.Poly L [parList D Psi]) (append_nil [A,X]))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g'))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A X) g'):=u4 _ _
  refine (z7 P HEq.rfl (hstep1.trans (y1 P hmp.symm HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])))
   (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[X]) (S₂₂:=[X]) (hS₁:=rfl) (hS₂:=rfl)).trans ?_
  exact (heq_of_eq hstep3).symm.trans ((y1 P
   ((z7 P HEq.rfl hmp (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[X]) (S₂₂:=[X]) (hS₁:=rfl) (hS₂:=rfl)).trans hstep2)
   HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans (v1 P g).symm)
 apply eq_of_heq
 rw[hdef]
 refine (v1 P (D.comp hL (D.comp (x9 P A X C) hR))).trans ?_
 have hs1:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) (D.comp hL (D.comp (x9 P A X C) hR)))
    (z1 P (Psi++Δ₂)))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL)
     (x9 P A X C))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hR (z1 P (Psi++Δ₂)))):=by
  have ha:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (z0 P (S₁++Γ)) hL (D.comp (x9 P A X C) hR)).symm
  have hb:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL)
     (D.comp (x9 P A X C) hR))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[])
      (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL)
      (x9 P A X C)) hR) :=
   (z7 P HEq.rfl (t5 P (x9 P A X C) hR)
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
    (heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL) (x9 P A X C) hR)).symm
  have hc:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL) (x9 P A X C))
   hR (z1 P (Psi++Δ₂))
  exact (y1 P (((z7 P HEq.rfl (z4 _ _ _).symm).trans (ha.trans hb)).trans (z4 _ _ _).symm) HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans hc
 let K:P.Poly [A,P.par X C] [P.tens A X,C] :=
  P.cutL (S₁:=[A]) (Δ₂:=[C]) (P.w X C) (P.m A X)
 have hK:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par X C)) (x9 P A X C))
    (P.w (P.tens A X) C)) K:=heq_of_eq (e8 P A X C)
 have hs2:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL)
     (x9 P A X C))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hR (z1 P (Psi++Δ₂))))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂++[])
    (P.cutSingleIn (Δ₁:=[P.tens A X]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=Γ++[]) (z0 P S₁)
      (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0 K))
     (z1 P Δ₂))
    g1):=by
  have ha:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (S₁++Γ)) hL) (x9 P A X C))
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ++[]) (z0 P S₁)
     (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0
      (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par X C)) (x9 P A X C)))):=by
   have ha1:=y7 P (S₁:=[]) (S₂:=Γ++[]) (Θ₁:=[]) (Θ₂:=[])
    (z0 P S₁) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0 (P.m A (P.par X C))) (x9 P A X C)
   have ha2:=y7 P (S₁:=[A]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    f0 (P.m A (P.par X C)) (x9 P A X C)
   refine (z7 P (hleft.trans (z7 P HEq.rfl
    (z7 P hf0.symm HEq.rfl (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl))
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=([]++Γ++[])++[]) (S₂₂:=Γ++[]) (hS₁:=rfl) (hS₂:=by simp))) HEq.rfl
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans ?_
   exact ha1.trans (z7 P HEq.rfl ((z4 _ _ _).trans (ha2.trans
    (z7 P HEq.rfl (z4 _ _ _) (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl))))
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=(Γ++[])++[]) (S₂₂:=Γ++[]) (hS₁:=rfl) (hS₂:=by simp))
  let Lmid:=P.cutSingleOut (S₁:=[]) (S₂:=Γ++[]) (z0 P S₁)
   (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par X C)) (x9 P A X C)))
  have hb1:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=Δ₂++[])
   Lmid (P.cutSingleIn (Δ₁:=[P.tens A X]) (Δ₂:=[]) (P.w (P.tens A X) C) (z1 P Δ₂)) g1).symm
  have hb2:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[P.tens A X]) (Θ₂:=[])
   Lmid (P.w (P.tens A X) C) (z1 P Δ₂)).symm
  let M1:P.Poly (([A]:List P.Ob)++Γ++[]) [P.par (P.tens A X) C] :=
   P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par X C)) (x9 P A X C))
  have hc1:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=Γ++[]) (Δ₁:=[]) (Δ₂:=[])
   (z0 P S₁) M1 (P.w (P.tens A X) C)
  have hc2:=P.cutSingleOut_cutSingleIn (S₁:=[A]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
   f0
   (Eq.mp (congrArg (fun L=>P.Poly L [P.par (P.tens A X) C]) (append_nil [A,P.par X C]))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m A (P.par X C)) (x9 P A X C)))
   (P.w (P.tens A X) C)
  have hLw:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) Lmid (P.w (P.tens A X) C))
    (P.cutSingleOut (S₁:=[]) (S₂:=Γ++[]) (z0 P S₁) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0 K)):=by
   refine (heq_of_eq hc1).trans (z7 P HEq.rfl ?_ (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=Γ++[]) (S₂₂:=Γ++[]) (hS₁:=rfl) (hS₂:=rfl))
   exact (y1 P (z7 P HEq.rfl (u4 (congrArg (fun L=>P.Poly L [P.par (P.tens A X) C]) (append_nil [A,P.par X C])) _).symm
    (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)) HEq.rfl).trans
    ((heq_of_eq hc2).trans (z7 P HEq.rfl
     ((y1 P (u4 _ _) HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hΓ:=(append_nil [A,P.par X C]).symm)).trans hK)
     (S₁₁:=[A]) (S₁₂:=[A]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)))
  refine (y1 P ha (hright.trans (y1 P HEq.rfl hg1.symm
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂++[]) (Δ₂₂:=Δ₂++[]) (hD₁:=rfl) (hD₂:=rfl)))
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
  refine hb1.trans (y1 P ((z4 _ _ _).trans (hb2.trans ?_)) HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=(Δ₂++[])++[]) (Δ₂₂:=Δ₂++[]) (hD₁:=rfl) (hD₂:=by simp))
  exact y1 P ((z4 _ _ _).trans hLw) HEq.rfl
   (Δ₁₁:=[P.tens A X]) (Δ₁₂:=[P.tens A X]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)
 have hs3:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂++[])
    (P.cutSingleIn (Δ₁:=[P.tens A X]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=Γ++[]) (z0 P S₁)
      (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0 K))
     (z1 P Δ₂))
    g1)
   (P.cutL (z2 P f) (z2 P g)):=by
  have ha:=(P.cutL_cutSingleOut_left (Γ:=Γ) (Δ₂:=[C]) (S₁:=[]) (X:=P.par X C) (S₁':=[A]) (Y:=X) (Psi:=[P.tens A X])
   f0 (P.w X C) (P.m A X)).symm
  have hK1:HEq (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0 K)
    (P.cutL (S₁:=[A]) (Δ₂:=[C])
     (Eq.mp (congrArg (fun L=>P.Poly L [X,C]) (append_nil Γ)) (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w X C)))
     (P.m A X)) :=
   (u4 _ _).symm.trans ((heq_of_eq ha).trans (g9 P ((u4 _ _).trans
    ((z7 P HEq.rfl (x8 _ _) (hS₁:=rfl) (hS₂:=rfl)).trans (u4 _ _).symm)) HEq.rfl
    (hS:=rfl) (hD:=rfl)))
  let f1:P.Poly Γ [X,C] :=
   Eq.mp (congrArg (fun L=>P.Poly L [X,C]) (append_nil Γ)) (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w X C))
  have hpar1:HEq (P.cutSingleOut (S₁:=[]) (S₂:=Γ) (z0 P S₁) (P.cutL (S₁:=[A]) (Δ₂:=[C]) f1 (P.m A X)))
    (P.cutL (S₁:=S₁) (Δ₂:=[C]) f1 (P.cutR (Δ₁:=[]) (S₂:=[X]) (z0 P S₁) (P.m A X))):=by
   have hp:=P.cutL_cutR_par (Γ₁:=S₁) (Δ₁:=[]) (X:=A) (Γ₂:=Γ) (Y:=X) (Δ₂:=[C]) (S:=[]) (Psi:=[P.tens A X])
    (z0 P S₁) f1 (P.m A X)
   exact (d7 P (z0 P S₁) (P.cutL (S₁:=[A]) (Δ₂:=[C]) f1 (P.m A X))).symm.trans
    (((u4 _ _).symm.trans (heq_of_eq hp).symm).trans
     (g9 P HEq.rfl (w5 _ _) (hS:=by simp) (hD:=rfl)))
  let M2:P.Poly (S₁++[X]) [P.tens A X] :=
   P.cutR (Δ₁:=[]) (S₂:=[X]) (z0 P S₁) (P.m A X)
  have hseq1:HEq (P.cutSingleIn (Δ₁:=[P.tens A X]) (Δ₂:=[]) (P.cutL (S₁:=S₁) (Δ₂:=[C]) f1 M2) (z1 P Δ₂))
    (P.cutL (S₁:=S₁) (Δ₂:=Δ₂) (P.cutR (S₂:=[]) (Δ₁:=[X]) f1 (z1 P Δ₂)) M2):=by
   have hs:=P.cutL_cutR_seq (Γ:=Γ) (X:=X) (Δ:=[]) (Y:=C) (S₁:=S₁) (Psi₁:=[P.tens A X]) (S₂:=[]) (Psi₂:=Δ₂)
    f1 M2 (z1 P Δ₂)
   have hrec:∀{L₁ L₂:List P.Ob} (h:L₁=L₂) (x:P.Poly (S₁++Γ) L₁),HEq x (h▸x):=fun h x=>by subst h;rfl
   exact (u1 P (P.cutL (S₁:=S₁) (Δ₂:=[C]) f1 M2) (z1 P Δ₂)).symm.trans
    ((j8 P (hrec (append_assoc [P.tens A X] [] [C]).symm (P.cutL (S₁:=S₁) (Δ₂:=[C]) f1 M2)) HEq.rfl (hD:=by simp) (hS:=rfl)).trans
     ((heq_of_eq hs).trans (u4 _ _)))
  let f2:P.Poly Γ (X :: Δ₂) :=
   Eq.mp (congrArg (fun L=>P.Poly L (X :: Δ₂)) (by simp))
    (P.cutR (S₂:=[]) (Δ₁:=[X]) f1 (z1 P Δ₂))
  have hf2:HEq f2 (z2 P f) :=
   (u4 _ _).trans ((j8 P (u4 _ _) HEq.rfl (hD:=rfl) (hS:=rfl) (hΓ:=by simp)).trans hf_eq)
  have hc_right:=(P.cutL_cutSingleIn_right (Γ:=Γ) (Δ₂:=Δ₂) (S₁:=S₁) (X:=X) (Y:=P.tens A X) (Psi₁:=Psi)
   f2 M2 g1).symm
  have hM2g1:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) M2 g1) (z2 P g):=by
   have ha:=y7 P (S₁:=[]) (S₂:=[X]) (Θ₁:=[]) (Θ₂:=[])
    (z0 P S₁) (P.m A X) g1
   exact (z7 P (d7 P (z0 P S₁) (P.m A X)) HEq.rfl
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
    (ha.trans ((z7 P HEq.rfl (z4 _ _ _)
     (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[X]) (S₂₂:=[X]) (hS₁:=rfl) (hS₂:=rfl)).trans hg_eq))
  have hstep_d:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Δ₂) (P.cutL (S₁:=S₁) (Δ₂:=Δ₂) f2 M2) g1)
    (P.cutL (z2 P f) (z2 P g)) :=
   (heq_of_eq hc_right).trans
    (g9 P hf2 ((u4 _ _).trans hM2g1) (hS:=rfl) (hD:=rfl))
  have hab:HEq (P.cutSingleOut (S₁:=[]) (S₂:=Γ++[]) (z0 P S₁) (P.cutSingleOut (S₁:=[A]) (S₂:=[]) f0 K))
    (P.cutL (S₁:=S₁) (Δ₂:=[C]) f1 M2) :=
   (z7 P HEq.rfl hK1 (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=Γ++[]) (S₂₂:=Γ) (hS₁:=rfl) (hS₂:=by simp)).trans hpar1
  refine (y1 P ((y1 P hab HEq.rfl
   (Δ₁₁:=[P.tens A X]) (Δ₁₂:=[P.tens A X]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)).trans
   (hseq1.trans (g9 P (u4 _ _).symm HEq.rfl (hS:=rfl) (hD:=rfl) (hΓ:=by simp)))) HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Δ₂++[]) (Δ₂₂:=Δ₂) (hD₁:=rfl) (hD₂:=by simp)).trans hstep_d
 exact hs1.trans (hs2.trans hs3)
end
section
variable (P:TwoTensorPolyCat)
lemma xb {Γ Δ₁:List P.Ob} {X:P.Ob} {S₂ Psi:List P.Ob}
  (f:(z8 (underlyingLDC P)).Poly Γ (Δ₁++[X]))
  (g:(z8 (underlyingLDC P)).Poly (X :: S₂) Psi) :
  z2 P (s3 (underlyingLDC P) f g) =
   P.cutR (z2 P f) (z2 P g):=by
 let D:=underlyingLDC P
 let D1:=parList D Δ₁
 let B:=tensList D S₂
 let f':P.Poly [tensList D Γ] [P.par D1 X] :=
  D.comp (D.comp f (parSplit D Δ₁ [X])) (D.parMap (D.id D1) (D.rightUnitP X))
 let hL:P.Poly [tensList D (Γ++S₂)] [P.tens (P.par D1 X) B] :=
  D.comp (tensSplit D Γ S₂) (y9 P f' (P.id B))
 let hR:P.Poly [P.par D1 (P.tens X B)] [parList D (Δ₁++Psi)] :=
  D.comp (y5 P (P.id D1) g) (parJoin D Δ₁ Psi)
 have hdef:s3 D f g=D.comp hL (D.comp (w3 P D1 X B) hR):=by
  dsimp only[s3,hL,hR,f',D1,B]
  have h1:∀{U₁ U₂ U₃ U₄ U₅:D.Ob} (a:D.Hom U₁ U₂) (b:D.Hom U₂ U₃) (c:D.Hom (D.tens U₃ B) U₄) (d:D.Hom U₄ U₅),
    D.comp (D.tensMap a (D.id B)) (D.comp (D.tensMap b (D.id B)) (D.comp c d)) =
    D.comp (D.tensMap (D.comp a b) (D.id B)) (D.comp c d):=by
   intro _ _ _ _ _ a b c d
   rw[←D.comp_assoc (D.tensMap a _),←D.tens_comp,D.id_comp]
  refine (congrArg (D.comp (tensSplit D Γ S₂)) (h1 _ _ _ _)).trans ?_
  exact (D.comp_assoc (tensSplit D Γ S₂) _ _).symm
 have hleft:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL)
   (P.cutSingleOut (S₁:=[]) (S₂:=S₂++[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f')
    (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) (P.m (P.par D1 X) B))):=by
  have ht:=j9 P Γ S₂ f' (P.id B)
  have hid:HEq (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P S₂) (P.id B)) (z0 P S₂) :=
   (t1 P (S₁':=[]) (z0 P S₂) (P.id B)).trans
    ((z7 P HEq.rfl (x8 _ _) (hS₁:=rfl) (hS₂:=rfl)).trans
     ((heq_of_eq (P.cutSingleOut_id_right (z0 P S₂))).trans (x8 _ _)))
  have hinner:HEq (P.cutL (Δ₂:=[]) (S₁:=[P.par D1 X]) (P.cutL (Δ₂:=[]) (S₁:=[]) (z0 P S₂) (P.id B)) (P.m (P.par D1 X) B))
    (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) (P.m (P.par D1 X) B)) :=
   (t2 P _ _).trans (z7 P hid HEq.rfl
    (S₁₁:=[P.par D1 X]) (S₁₂:=[P.par D1 X]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl) (hΓ:=by simp))
  exact ht.trans (z7 P HEq.rfl hinner (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂) (S₂₂:=S₂++[])
   (hS₁:=rfl) (hS₂:=by simp) (hΓ:=by simp))
 have hright:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hR (z1 P (Δ₁++Psi)))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=([]++Psi++[])++[])
    (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[]) (P.w D1 (P.tens X B))
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g (z1 P Psi)))
    (z1 P Δ₁)):=by
  have ht:=i0 P Δ₁ Psi (P.id D1) g
  have hid:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (P.id D1) (z1 P Δ₁)) (z1 P Δ₁) :=
   (heq_of_eq (P.cutSingleIn_id_left (z1 P Δ₁))).trans (x8 _ _)
  have hinner:HEq (P.cutR (S₂:=[]) (Δ₁:=[D1]) (P.w D1 (P.tens X B)) (P.cutR (S₂:=[]) (Δ₁:=[]) g (z1 P Psi)))
    (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[]) (P.w D1 (P.tens X B)) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g (z1 P Psi))) :=
   (u1 P _ _).trans (y1 P HEq.rfl ((t4 P (Δ₁:=[]) g (z1 P Psi)).trans
    (y1 P (x8 _ _) HEq.rfl (hD₁:=rfl) (hD₂:=rfl)))
    (Δ₁₁:=[D1]) (Δ₁₂:=[D1]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl) (hP:=by simp))
  exact ht.trans (y1 P hinner hid (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Psi) (Δ₂₂:=([]++Psi++[])++[])
   (hD₁:=rfl) (hD₂:=by simp) (hP:=by simp))
 let f0:P.Poly Γ [P.par D1 X] :=
  Eq.mp (congrArg (fun L=>P.Poly L [P.par D1 X]) (by simp))
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f')
 have hf0:HEq f0 (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ) f'):=u4 _ _
 have hf_eq:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[X])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w D1 X))
    (z1 P Δ₁))
   (z2 P f):=by
  have hw1:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     (D.comp (parSplit D Δ₁ [X]) (D.parMap (D.id D1) (D.rightUnitP X))) (P.w D1 X))
    (P.cutR (S₂:=[]) (Δ₁:=[D1])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w D1 (parList D [X])))
     (z1 P [X])):=by
   have ha:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (parSplit D Δ₁ [X]) (y5 P (P.id D1) (D.rightUnitP X)) (P.w D1 X)
   have hb:=u8 P (P.id D1) (D.rightUnitP X)
   have hc:=P.cutSingleIn_id_right (Δ₁:=[]) (Δ₂:=[X])
    (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[]) (P.w D1 (parList D [X])) (D.rightUnitP X))
   have hd:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[D1]) (Θ₂:=[])
    (parSplit D Δ₁ [X]) (P.w D1 (parList D [X])) (D.rightUnitP X)).symm
   exact (y1 P ((t5 P _ _).trans (z4 _ _ _).symm) HEq.rfl).trans
    (ha.trans ((y1 P HEq.rfl ((heq_of_eq hb).trans (heq_of_eq hc))).trans
     (hd.trans ((y1 P (z4 _ _ _) (r5 P X).symm
      (Δ₁₁:=[D1]) (Δ₁₂:=[D1]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)).trans
      (u1 P _ _).symm))))
  have hf'_assoc:f'=D.comp f (D.comp (parSplit D Δ₁ [X]) (D.parMap (D.id D1) (D.rightUnitP X))) :=
   D.comp_assoc _ _ _
  have hstep1:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w D1 X))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P Γ)
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f' (P.w D1 X))) :=
   (z7 P hf0 HEq.rfl (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
    ((y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[]) (z0 P Γ) f' (P.w D1 X)).trans
     (z7 P HEq.rfl ((z4 _ _ _).trans (t5 P f' (P.w D1 X)))
      (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])))
  have hstep2:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[X])
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f' (P.w D1 X)) (z1 P Δ₁))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f (z1 P (Δ₁++[X]))):=by
   have ha:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    f (D.comp (parSplit D Δ₁ [X]) (D.parMap (D.id D1) (D.rightUnitP X))) (P.w D1 X)
   have hb:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f' (P.w D1 X))
     (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f
      (P.cutR (S₂:=[]) (Δ₁:=[D1])
       (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w D1 (parList D [X])))
       (z1 P [X]))) :=
    (y1 P ((heq_of_eq hf'_assoc).trans ((t5 P _ _).trans (z4 _ _ _).symm)) HEq.rfl).trans
     (ha.trans (y1 P HEq.rfl hw1 (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)))
   have hc:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[X])
    f (P.cutR (S₂:=[]) (Δ₁:=[D1])
      (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) (parSplit D Δ₁ [X]) (P.w D1 (parList D [X])))
      (z1 P [X]))
     (z1 P Δ₁)
   exact (y1 P (hb.trans (z4 _ _ _).symm) HEq.rfl
    (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[X]) (Δ₂₂:=[X]) (hD₁:=rfl) (hD₂:=rfl)).trans
    (hc.trans (y1 P HEq.rfl (i9 P Δ₁ [X])
     (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)))
  have hstep3:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[X])
   (z0 P Γ) (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) f' (P.w D1 X)) (z1 P Δ₁)
  refine (y1 P hstep1 HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[X]) (Δ₂₂:=[X]) (hD₁:=rfl) (hD₂:=rfl)).trans ?_
  refine (heq_of_eq hstep3).trans ((z7 P HEq.rfl hstep2
   (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)).trans ?_)
  exact (heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
   (z0 P Γ) f (z1 P (Δ₁++[X])))).symm.trans (v1 P f).symm
 let g1:P.Poly [P.tens X B] Psi :=
  Eq.mp (congrArg (fun L=>P.Poly [P.tens X B] L) (by simp))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g (z1 P Psi))
 have hg1:HEq g1 (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) g (z1 P Psi)):=u4 _ _
 have hg_eq:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
    (P.cutL (Δ₂:=[]) (S₁:=[X]) (z0 P S₂) (P.m X B)) g1)
   (z2 P g) :=
  (z7 P HEq.rfl hg1 (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)).trans
   ((heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
    (z0 P (X :: S₂)) g (z1 P Psi))).symm.trans (v1 P g).symm)
 apply eq_of_heq
 rw[hdef]
 refine (v1 P (D.comp hL (D.comp (w3 P D1 X B) hR))).trans ?_
 have hs1:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) (D.comp hL (D.comp (w3 P D1 X B) hR)))
    (z1 P (Δ₁++Psi)))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL)
     (w3 P D1 X B))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hR (z1 P (Δ₁++Psi)))):=by
  have ha:=(y7 P (S₁:=[]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (z0 P (Γ++S₂)) hL (D.comp (w3 P D1 X B) hR)).symm
  have hb:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL)
     (D.comp (w3 P D1 X B) hR))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[])
      (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL)
      (w3 P D1 X B)) hR) :=
   (z7 P HEq.rfl (t5 P (w3 P D1 X B) hR)
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans
    (heq_of_eq (P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL) (w3 P D1 X B) hR)).symm
  have hc:=x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=[])
   (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL) (w3 P D1 X B))
   hR (z1 P (Δ₁++Psi))
  exact (y1 P (((z7 P HEq.rfl (z4 _ _ _).symm).trans (ha.trans hb)).trans (z4 _ _ _).symm) HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans hc
 let K:P.Poly [P.par D1 X,B] [D1,P.tens X B] :=
  P.cutR (Δ₁:=[D1]) (S₂:=[B]) (P.w D1 X) (P.m X B)
 have hK:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par D1 X) B) (w3 P D1 X B))
    (P.w D1 (P.tens X B))) K:=heq_of_eq (e9 P D1 X B)
 have hs2:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[])
    (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL)
     (w3 P D1 X B))
    (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) hR (z1 P (Δ₁++Psi))))
   (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Psi++[])
    (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=S₂++[]) f0
      (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) K))
     g1)
    (z1 P Δ₁)):=by
  have ha:HEq (P.cutSingleOut (S₁:=[]) (S₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=[]) (z0 P (Γ++S₂)) hL) (w3 P D1 X B))
    (P.cutSingleOut (S₁:=[]) (S₂:=S₂++[]) f0
     (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂)
      (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par D1 X) B) (w3 P D1 X B)))):=by
   have ha1:=y7 P (S₁:=[]) (S₂:=S₂++[]) (Θ₁:=[]) (Θ₂:=[])
    f0 (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) (P.m (P.par D1 X) B)) (w3 P D1 X B)
   have ha2:=y7 P (S₁:=[P.par D1 X]) (S₂:=[]) (Θ₁:=[]) (Θ₂:=[])
    (z0 P S₂) (P.m (P.par D1 X) B) (w3 P D1 X B)
   refine (z7 P (hleft.trans (z7 P hf0.symm HEq.rfl
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂++[]) (S₂₂:=S₂++[]) (hS₁:=rfl) (hS₂:=rfl))) HEq.rfl
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])).trans ?_
   exact ha1.trans (z7 P HEq.rfl ((z4 _ _ _).trans (ha2.trans
    (z7 P HEq.rfl (z4 _ _ _)
     (S₁₁:=[P.par D1 X]) (S₁₂:=[P.par D1 X]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl))))
    (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=(S₂++[])++[]) (S₂₂:=S₂++[]) (hS₁:=rfl) (hS₂:=by simp))
  let Lmid:=P.cutSingleOut (S₁:=[]) (S₂:=S₂++[]) f0
   (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂)
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par D1 X) B) (w3 P D1 X B)))
  have hb1:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[]) (Θ₂:=Psi++[])
   Lmid (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[]) (P.w D1 (P.tens X B)) g1) (z1 P Δ₁)).symm
  have hb2:=(x5 P (Δ₁:=[]) (Δ₂:=[]) (Θ₁:=[D1]) (Θ₂:=[])
   Lmid (P.w D1 (P.tens X B)) g1).symm
  let M1:P.Poly (([P.par D1 X]:List P.Ob)++S₂++[]) [P.par D1 (P.tens X B)] :=
   P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂)
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par D1 X) B) (w3 P D1 X B))
  have hc1:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=S₂++[]) (Δ₁:=[]) (Δ₂:=[])
   f0 M1 (P.w D1 (P.tens X B))
  have hc2:=P.cutSingleOut_cutSingleIn (S₁:=[P.par D1 X]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
   (z0 P S₂)
   (Eq.mp (congrArg (fun L=>P.Poly L [P.par D1 (P.tens X B)]) (append_nil [P.par D1 X,B]))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) (P.m (P.par D1 X) B) (w3 P D1 X B)))
   (P.w D1 (P.tens X B))
  have hLw:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=[]) Lmid (P.w D1 (P.tens X B)))
    (P.cutSingleOut (S₁:=[]) (S₂:=S₂++[]) f0
     (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) K)):=by
   refine (heq_of_eq hc1).trans (z7 P HEq.rfl ?_ (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂++[]) (S₂₂:=S₂++[]) (hS₁:=rfl) (hS₂:=rfl))
   exact (y1 P (z7 P HEq.rfl (u4 (congrArg (fun L=>P.Poly L [P.par D1 (P.tens X B)]) (append_nil [P.par D1 X,B])) _).symm
    (S₁₁:=[P.par D1 X]) (S₁₂:=[P.par D1 X]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)) HEq.rfl).trans
    ((heq_of_eq hc2).trans (z7 P HEq.rfl
     ((y1 P (u4 _ _) HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hΓ:=(append_nil [P.par D1 X,B]).symm)).trans hK)
     (S₁₁:=[P.par D1 X]) (S₁₂:=[P.par D1 X]) (S₂₁:=[]) (S₂₂:=[]) (hS₁:=rfl) (hS₂:=rfl)))
  refine (y1 P ha (hright.trans (y1 P
   (y1 P HEq.rfl hg1.symm (Δ₁₁:=[D1]) (Δ₁₂:=[D1]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl))
   HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=([]++Psi++[])++[]) (Δ₂₂:=Psi++[]) (hD₁:=rfl) (hD₂:=by simp)))
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
  refine hb1.trans (y1 P ((z4 _ _ _).trans (hb2.trans ?_)) HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=(Psi++[])++[]) (Δ₂₂:=Psi++[]) (hD₁:=rfl) (hD₂:=by simp))
  exact y1 P ((z4 _ _ _).trans hLw) HEq.rfl
   (Δ₁₁:=[D1]) (Δ₁₂:=[D1]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)
 have hs3:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Psi++[])
    (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[])
     (P.cutSingleOut (S₁:=[]) (S₂:=S₂++[]) f0
      (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) K))
     g1)
    (z1 P Δ₁))
   (P.cutR (z2 P f) (z2 P g)):=by
  let g0:P.Poly (X :: S₂) [P.tens X B] :=
   P.cutL (Δ₂:=[]) (S₁:=[X]) (z0 P S₂) (P.m X B)
  have hK1:HEq (P.cutSingleOut (S₁:=[P.par D1 X]) (S₂:=[]) (z0 P S₂) K)
    (P.cutR (Δ₁:=[D1]) (S₂:=S₂) (P.w D1 X) g0):=by
   have hp:=P.cutL_cutR_par (Γ₁:=[P.par D1 X]) (Δ₁:=[D1]) (X:=X) (Γ₂:=S₂) (Y:=B) (Δ₂:=[]) (S:=[]) (Psi:=[P.tens X B])
    (P.w D1 X) (z0 P S₂) (P.m X B)
   have hrec:∀{L₁ L₂:List P.Ob} (h:L₁=L₂) (x:P.Poly L₁ [D1,P.tens X B]),HEq x (h▸x):=fun h x=>by subst h;rfl
   refine (t2 P (z0 P S₂) K).symm.trans ?_
   refine (g9 P HEq.rfl (hrec (append_assoc [P.par D1 X] [] [B]).symm K) (hS:=by simp) (hD:=rfl)).trans ?_
   exact (heq_of_eq hp).trans ((x8 _ _).trans (j8 P HEq.rfl HEq.rfl (hD:=rfl) (hS:=rfl)))
  let f1:P.Poly Γ [D1,X] :=
   Eq.mp (congrArg (fun L=>P.Poly L [D1,X]) (append_nil Γ))
    (P.cutSingleOut (S₁:=[]) (S₂:=[]) f0 (P.w D1 X))
  have hK2:HEq (P.cutSingleOut (S₁:=[]) (S₂:=S₂) f0 (P.cutR (Δ₁:=[D1]) (S₂:=S₂) (P.w D1 X) g0))
    (P.cutR (Δ₁:=[D1]) (S₂:=S₂) f1 g0):=by
   have hr:=(P.cutR_cutSingleOut_left (Γ:=Γ) (Δ₁:=[D1]) (X:=P.par D1 X) (Y:=X) (S₂':=S₂)
    f0 (P.w D1 X) g0).symm
   exact (heq_of_eq hr).trans (j8 P HEq.rfl HEq.rfl (hD:=rfl) (hS:=rfl))
  have hK3:HEq (P.cutSingleIn (Δ₁:=[D1]) (Δ₂:=[]) (P.cutR (Δ₁:=[D1]) (S₂:=S₂) f1 g0) g1)
    (P.cutR (Δ₁:=[D1]) (S₂:=S₂) f1 (z2 P g)):=by
   have hr:=(P.cutR_cutSingleIn_right (Γ:=Γ) (Δ₁:=[D1]) (X:=X) (S₂:=S₂) (Y:=P.tens X B) (Psi:=Psi)
    f1 g0 g1).symm
   exact (y1 P (x8 _ _).symm HEq.rfl (Δ₁₁:=[D1]) (Δ₁₂:=[D1]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)).trans
    ((u4 _ _).symm.trans ((heq_of_eq hr).trans
     (j8 P HEq.rfl ((u4 _ _).trans hg_eq) (hD:=rfl) (hS:=rfl))))
  have hK4:HEq (P.cutSingleIn (Δ₁:=[]) (Δ₂:=Psi)
     (P.cutR (Δ₁:=[D1]) (S₂:=S₂) f1 (z2 P g)) (z1 P Δ₁))
    (P.cutR (z2 P f) (z2 P g)):=by
   have hs:=P.cutL_cutR_seq (Γ:=Γ) (X:=D1) (Δ:=[]) (Y:=X) (S₁:=[]) (Psi₁:=Δ₁) (S₂:=S₂) (Psi₂:=Psi)
    f1 (z1 P Δ₁) (z2 P g)
   have hrec:∀{L₁ L₂:List P.Ob} (h:L₁=L₂) (x:P.Poly Γ L₁),HEq x (h▸x):=fun h x=>by subst h;rfl
   have hL1:HEq (P.cutL (S₁:=[]) f1 (z1 P Δ₁)) (z2 P f) :=
    (d8 P f1 (z1 P Δ₁)).trans
     ((y1 P (u4 _ _) HEq.rfl (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[X]) (Δ₂₂:=[X]) (hD₁:=rfl) (hD₂:=rfl) (hΓ:=by simp)).trans hf_eq)
   refine (d8 P (P.cutR (Δ₁:=[D1]) (S₂:=S₂) f1 (z2 P g)) (z1 P Δ₁)).symm.trans ?_
   exact (u4 _ _).symm.trans ((heq_of_eq hs).symm.trans
    (j8 P ((hrec (append_assoc Δ₁ [] [X]).symm _).symm.trans hL1) HEq.rfl (hD:=by simp) (hS:=rfl)))
  exact (y1 P ((y1 P ((z7 P HEq.rfl hK1
   (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=S₂++[]) (S₂₂:=S₂) (hS₁:=rfl) (hS₂:=by simp)).trans hK2) HEq.rfl
   (Δ₁₁:=[D1]) (Δ₁₂:=[D1]) (Δ₂₁:=[]) (Δ₂₂:=[]) (hD₁:=rfl) (hD₂:=rfl)).trans hK3) HEq.rfl
   (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=Psi++[]) (Δ₂₂:=Psi) (hD₁:=rfl) (hD₂:=by simp)).trans hK4
 exact hs1.trans (hs2.trans hs3)
lemma d9 {A B:P.Ob} (u:(z8 (underlyingLDC P)).Poly [A] [B]) :
  z2 P u =
   x1 P (v3 P A) (x1 P u (w1 P B)):=by
 apply eq_of_heq
 refine (v1 P u).trans ?_
 refine (y1 P (z7 P (r9 P A) HEq.rfl
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[])) (r5 P B)
  (Δ₁₁:=[]) (Δ₁₂:=[]) (Δ₂₁:=[]) (Δ₂₂:=[])).trans ?_
 have h1:=P.cutSingleOut_cutSingleIn (S₁:=[]) (S₂:=[]) (Δ₁:=[]) (Δ₂:=[])
  (v3 P A) u (w1 P B)
 exact (heq_of_eq h1).trans (z7 P HEq.rfl (t5 P u (w1 P B)).symm
  (S₁₁:=[]) (S₁₂:=[]) (S₂₁:=[]) (S₂₂:=[]))
lemma s8 (C:Polygraph)
  (E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop) :
  ∀ A:PNetOb C,evalPNetOb (PNetLDC C E) PNetOb.atom A=A:=by
 intro A
 induction A with
 | atom a=>rfl
 | tens A B ihA ihB=>exact congrArg₂ PNetOb.tens ihA ihB
 | unitT=>rfl
 | par A B ihA ihB=>exact congrArg₂ PNetOb.par ihA ihB
 | unitP=>rfl
lemma y8 (C:Polygraph)
  (E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop)
  (Γ:List (PNetOb C)) :
  Γ.map (evalPNetOb (PNetLDC C E) PNetOb.atom)=Γ:=by
 induction Γ with
 | nil=>rfl
 | cons a t ih=>exact congrArg₂ List.cons (s8 C E a) ih
lemma w8 (P:TwoTensorPolyCat) {Γ₁ Γ₂ Δ₁ Δ₂:List P.Ob}
  (hΓ:Γ₁=Γ₂) (hΔ:Δ₁=Δ₂)
  {f₁:(z8 (underlyingLDC P)).Poly Γ₁ Δ₁}
  {f₂:(z8 (underlyingLDC P)).Poly Γ₂ Δ₂}
  (hf:HEq f₁ f₂) :
  HEq (z2 P f₁) (z2 P f₂):=by
 subst hΓ;subst hΔ;rw[eq_of_heq hf]
lemma a5 (C:Polygraph)
  (E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop)
  {Γ Δ:List (PNetOb C)} (t:PNetTerm C Γ Δ) :
  HEq (z2 (v9 C E)
     (evalPNetTerm (PNetLDC C E) PNetOb.atom (fun e=>@Quot.mk _ (@PNetEq C E _ _) (.edge e)) t))
    (@Quot.mk _ (@PNetEq C E _ _) t):=by
 let Q:=v9 C E
 let D:=PNetLDC C E
 let F₁:∀{a b},C.Edge a b->D.Hom (.atom a) (.atom b):=fun e=>@Quot.mk _ (@PNetEq C E _ _) (.edge e)
 have hcastL:∀{Γ₁ Γ₂ Δ₂₁ Δ₂₂ S₁₁ S₁₂ Psi₁ Psi₂:List (PNetOb C)} {X₁ X₂:PNetOb C}
   (hΓ:Γ₁=Γ₂) (hD:Δ₂₁=Δ₂₂) (hS:S₁₁=S₁₂) (hP:Psi₁=Psi₂) (hX:X₁=X₂)
   {f₁:Q.Poly Γ₁ (X₁ :: Δ₂₁)} {f₂:Q.Poly Γ₂ (X₂ :: Δ₂₂)}
   {g₁:Q.Poly (S₁₁++[X₁]) Psi₁} {g₂:Q.Poly (S₁₂++[X₂]) Psi₂},
   HEq f₁ f₂->HEq g₁ g₂->HEq (Q.cutL f₁ g₁) (Q.cutL f₂ g₂):=by
  intro _ _ _ _ _ _ _ _ _ _ hΓ hD hS hP hX _ _ _ _ hf hg
  subst hΓ;subst hD;subst hS;subst hP;subst hX;rw[eq_of_heq hf,eq_of_heq hg]
 have hcastR:∀{Γ₁ Γ₂ Δ₁₁ Δ₁₂ S₂₁ S₂₂ Psi₁ Psi₂:List (PNetOb C)} {X₁ X₂:PNetOb C}
   (hΓ:Γ₁=Γ₂) (hD:Δ₁₁=Δ₁₂) (hS:S₂₁=S₂₂) (hP:Psi₁=Psi₂) (hX:X₁=X₂)
   {f₁:Q.Poly Γ₁ (Δ₁₁++[X₁])} {f₂:Q.Poly Γ₂ (Δ₁₂++[X₂])}
   {g₁:Q.Poly (X₁ :: S₂₁) Psi₁} {g₂:Q.Poly (X₂ :: S₂₂) Psi₂},
   HEq f₁ f₂->HEq g₁ g₂->HEq (Q.cutR f₁ g₁) (Q.cutR f₂ g₂):=by
  intro _ _ _ _ _ _ _ _ _ _ hΓ hD hS hP hX _ _ _ _ hf hg
  subst hΓ;subst hD;subst hS;subst hP;subst hX;rw[eq_of_heq hf,eq_of_heq hg]
 have hcastSO:∀{Γ₁ Γ₂ S₁₁ S₁₂ S₂₁ S₂₂ Psi₁ Psi₂:List (PNetOb C)} {X₁ X₂:PNetOb C}
   (hΓ:Γ₁=Γ₂) (hS₁:S₁₁=S₁₂) (hS₂:S₂₁=S₂₂) (hP:Psi₁=Psi₂) (hX:X₁=X₂)
   {f₁:Q.Poly Γ₁ [X₁]} {f₂:Q.Poly Γ₂ [X₂]}
   {g₁:Q.Poly (S₁₁++[X₁]++S₂₁) Psi₁} {g₂:Q.Poly (S₁₂++[X₂]++S₂₂) Psi₂},
   HEq f₁ f₂->HEq g₁ g₂->HEq (Q.cutSingleOut f₁ g₁) (Q.cutSingleOut f₂ g₂):=by
  intro _ _ _ _ _ _ _ _ _ _ hΓ hS₁ hS₂ hP hX _ _ _ _ hf hg
  subst hΓ;subst hS₁;subst hS₂;subst hP;subst hX;rw[eq_of_heq hf,eq_of_heq hg]
 have hcastSI:∀{Γ₁ Γ₂ Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂ Psi₁ Psi₂:List (PNetOb C)} {X₁ X₂:PNetOb C}
   (hΓ:Γ₁=Γ₂) (hD₁:Δ₁₁=Δ₁₂) (hD₂:Δ₂₁=Δ₂₂) (hP:Psi₁=Psi₂) (hX:X₁=X₂)
   {f₁:Q.Poly Γ₁ (Δ₁₁++[X₁]++Δ₂₁)} {f₂:Q.Poly Γ₂ (Δ₁₂++[X₂]++Δ₂₂)}
   {g₁:Q.Poly [X₁] Psi₁} {g₂:Q.Poly [X₂] Psi₂},
   HEq f₁ f₂->HEq g₁ g₂->HEq (Q.cutSingleIn f₁ g₁) (Q.cutSingleIn f₂ g₂):=by
  intro _ _ _ _ _ _ _ _ _ _ hΓ hD₁ hD₂ hP hX _ _ _ _ hf hg
  subst hΓ;subst hD₁;subst hD₂;subst hP;subst hX;rw[eq_of_heq hf,eq_of_heq hg]
 induction t with
 | edge e =>
  dsimp only[evalPNetTerm]
  have h1:=d9 Q (D.comp (D.rightUnitT (.atom _)) (D.comp (F₁ e) (D.rightUnitPInv (.atom _))))
  have h2:x1 Q (v3 Q (.atom _))
    (x1 Q (x1 Q (x4 Q (.atom _)) (x1 Q (F₁ e) (x2 Q (.atom _)))) (w1 Q (.atom _)))=F₁ e:=by
   have ha:x1 Q (x1 Q (x4 Q (.atom _)) (x1 Q (F₁ e) (x2 Q (.atom _)))) (w1 Q (.atom _)) =
     x1 Q (x4 Q (.atom _)) (F₁ e):=by
    refine (j6 Q (x4 Q _) _ _).trans (congrArg (x1 Q (x4 Q _)) ?_)
    exact (j6 Q (F₁ e) _ _).trans ((congrArg (x1 Q (F₁ e)) (r6 Q _)).trans (tv Q _))
   exact (congrArg (x1 Q (v3 Q _)) ha).trans
    ((j6 Q _ _ _).symm.trans ((congrArg (fun z=>x1 Q z (F₁ e)) (r0 Q _)).trans (wr Q _)))
  exact heq_of_eq (h1.trans h2)
 | id A =>
  dsimp only[evalPNetTerm]
  have hA:=s8 C E A
  refine (heq_of_eq (vo Q _)).trans ?_
  change HEq (@Quot.mk _ (@PNetEq C E _ _) (.id (evalPNetOb D PNetOb.atom A))) (@Quot.mk _ (@PNetEq C E _ _) (.id A))
  rw[hA]
 | cutL f g ihf ihg =>
  have he:=s6 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f g
  refine (w8 Q (map_append) (map_append) he).trans ?_
  refine (heq_of_eq (xc Q _ _)).trans ?_
  exact hcastL (y8 C E _) (y8 C E _) (y8 C E _) (y8 C E _) (s8 C E _)
   ihf ((w8 Q (map_append).symm rfl (w5 _ _)).trans ihg)
 | cutR f g ihf ihg =>
  have he:=s7 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f g
  refine (w8 Q (map_append) (map_append) he).trans ?_
  refine (heq_of_eq (xb Q _ _)).trans ?_
  exact hcastR (y8 C E _) (y8 C E _) (y8 C E _) (y8 C E _) (s8 C E _)
   ((w8 Q rfl (map_append).symm (w5 _ _)).trans ihf) ihg
 | cutSingleOut f g ihf ihg =>
  have he:=y4 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f g
  refine (w8 Q (by simp;rfl) rfl he).trans ?_
  refine (heq_of_eq (n8 Q _ _)).trans ?_
  exact hcastSO (y8 C E _) (y8 C E _) (y8 C E _) (y8 C E _) (s8 C E _)
   ihf ((w8 Q (by simp only[map_append,map_cons,map_nil];rfl) rfl (w5 _ _)).trans ihg)
 | cutSingleIn f g ihf ihg =>
  have he:=x6 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f g
  refine (w8 Q rfl (by simp;rfl) he).trans ?_
  refine (heq_of_eq (m0 Q _ _)).trans ?_
  exact hcastSI (y8 C E _) (y8 C E _) (y8 C E _) (y8 C E _) (s8 C E _)
   ((w8 Q rfl (by simp only[map_append,map_cons,map_nil];rfl) (w5 _ _)).trans ihf) ihg
 | m A B =>
  dsimp only[evalPNetTerm]
  have hA:=s8 C E A;have hB:=s8 C E B
  refine (heq_of_eq (yk Q _ _)).trans ?_
  change HEq (@Quot.mk _ (@PNetEq C E _ _) (.m (evalPNetOb D PNetOb.atom A) (evalPNetOb D PNetOb.atom B)))
   (@Quot.mk _ (@PNetEq C E _ _) (.m A B))
  rw[hA,hB]
 | packTens f ihf =>
  have he:=j3 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f
  refine (w8 Q (by simp;rfl) rfl he).trans ?_
  refine (heq_of_eq (yp Q _)).trans ?_
  have h1:∀{A₁ A₂ B₁ B₂:PNetOb C} {Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ Δ₁ Δ₂:List (PNetOb C)}
    (hA:A₁=A₂) (hB:B₁=B₂) (h1:Γ₁₁=Γ₁₂) (h2:Γ₂₁=Γ₂₂) (hΔ:Δ₁=Δ₂)
    {x:Q.Poly (Γ₁₁++[A₁,B₁]++Γ₂₁) Δ₁} {y:Q.Poly (Γ₁₂++[A₂,B₂]++Γ₂₂) Δ₂},
    HEq x y->HEq (Q.packTens x) (Q.packTens y):=by
   intro _ _ _ _ _ _ _ _ _ _ hA hB h1 h2 hΔ _ _ hxy;subst hA;subst hB;subst h1;subst h2;subst hΔ;rw[eq_of_heq hxy]
  exact h1 (s8 C E _) (s8 C E _) (y8 C E _) (y8 C E _) (y8 C E _)
   ((w8 Q (by simp only[map_append,map_cons,map_nil];rfl) rfl (w5 _ _)).trans ihf)
 | uT =>
  exact heq_of_eq (yu Q)
 | insertUnitT f ihf =>
  have he:=l1 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f
  refine (w8 Q (by simp;rfl) rfl he).trans ?_
  refine (heq_of_eq (zw Q _)).trans ?_
  have h1:∀{Γ₁₁ Γ₁₂ Γ₂₁ Γ₂₂ Δ₁ Δ₂:List (PNetOb C)}
    (h1:Γ₁₁=Γ₁₂) (h2:Γ₂₁=Γ₂₂) (hΔ:Δ₁=Δ₂)
    {x:Q.Poly (Γ₁₁++Γ₂₁) Δ₁} {y:Q.Poly (Γ₁₂++Γ₂₂) Δ₂},
    HEq x y->HEq (Q.insertUnitT x) (Q.insertUnitT y):=by
   intro _ _ _ _ _ _ h1 h2 hΔ _ _ hxy;subst h1;subst h2;subst hΔ;rw[eq_of_heq hxy]
  exact h1 (y8 C E _) (y8 C E _) (y8 C E _)
   ((w8 Q (map_append).symm rfl (w5 _ _)).trans ihf)
 | w A B =>
  dsimp only[evalPNetTerm]
  have hA:=s8 C E A;have hB:=s8 C E B
  refine (heq_of_eq (yj Q _ _)).trans ?_
  change HEq (@Quot.mk _ (@PNetEq C E _ _) (.w (evalPNetOb D PNetOb.atom A) (evalPNetOb D PNetOb.atom B)))
   (@Quot.mk _ (@PNetEq C E _ _) (.w A B))
  rw[hA,hB]
 | packPar f ihf =>
  have he:=i5 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f
  refine (w8 Q rfl (by simp;rfl) he).trans ?_
  refine (heq_of_eq (yc Q _)).trans ?_
  have h1:∀{A₁ A₂ B₁ B₂:PNetOb C} {Γ₁ Γ₂ Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂:List (PNetOb C)}
    (hA:A₁=A₂) (hB:B₁=B₂) (hΓ:Γ₁=Γ₂) (h1:Δ₁₁=Δ₁₂) (h2:Δ₂₁=Δ₂₂)
    {x:Q.Poly Γ₁ (Δ₁₁++[A₁,B₁]++Δ₂₁)} {y:Q.Poly Γ₂ (Δ₁₂++[A₂,B₂]++Δ₂₂)},
    HEq x y->HEq (Q.packPar x) (Q.packPar y):=by
   intro _ _ _ _ _ _ _ _ _ _ hA hB hΓ h1 h2 _ _ hxy;subst hA;subst hB;subst hΓ;subst h1;subst h2;rw[eq_of_heq hxy]
  exact h1 (s8 C E _) (s8 C E _) (y8 C E _) (y8 C E _) (y8 C E _)
   ((w8 Q rfl (by simp only[map_append,map_cons,map_nil];rfl) (w5 _ _)).trans ihf)
 | uP =>
  exact heq_of_eq (yt Q)
 | insertUnitP f ihf =>
  have he:=j7 (D:=D) (F₀:=PNetOb.atom) (F₁:=F₁) f
  refine (w8 Q rfl (by simp;rfl) he).trans ?_
  refine (heq_of_eq (zv Q _)).trans ?_
  have h1:∀{Γ₁ Γ₂ Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂:List (PNetOb C)}
    (hΓ:Γ₁=Γ₂) (h1:Δ₁₁=Δ₁₂) (h2:Δ₂₁=Δ₂₂)
    {x:Q.Poly Γ₁ (Δ₁₁++Δ₂₁)} {y:Q.Poly Γ₂ (Δ₁₂++Δ₂₂)},
    HEq x y->HEq (Q.insertUnitP x) (Q.insertUnitP y):=by
   intro _ _ _ _ _ _ hΓ h1 h2 _ _ hxy;subst hΓ;subst h1;subst h2;rw[eq_of_heq hxy]
  exact h1 (y8 C E _) (y8 C E _) (y8 C E _)
   ((w8 Q rfl (map_append).symm (w5 _ _)).trans ihf)
lemma i2 (C:Polygraph)
  (E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop)
  {A B:PNetOb C} (f:PNetHom C E [A] [B]) :
  IsTransformational C E (PNetLDC C E) rfl (fun _ _=>rfl) f:=by
 refine Quot.inductionOn f ?_
 intro t
 let Q:=v9 C E
 let D:=PNetLDC C E
 let u:=evalPNetTerm D PNetOb.atom (fun e=>@Quot.mk _ (@PNetEq C E _ _) (.edge e)) t
 have hu:k7 (C:=C) (E:=E) u:=wa t
 have htr:k7 (C:=C) (E:=E) (z2 Q u):=by
  have h1:=d9 Q u
  have h2:k7 (C:=C) (E:=E) (x1 Q (v3 Q _) (x1 Q u (w1 Q _))) :=
   x3 (k6 _) (x3 hu (g8 _))
  exact h1▸h2
 have heq:HEq (z2 Q u) (@Quot.mk _ (@PNetEq C E _ _) t) :=
  a5 C E t
 have htr_cast:∀{X₁ X₂ Y₁ Y₂:PNetOb C} (hX:X₁=X₂) (hY:Y₁=Y₂)
   {x:PNetHom C E [X₁] [Y₁]} {y:PNetHom C E [X₂] [Y₂]},
   HEq x y->k7 (C:=C) (E:=E) x->k7 (C:=C) (E:=E) y:=by
  intro _ _ _ _ hX hY _ _ hxy hx;subst hX;subst hY;rw[←eq_of_heq hxy];exact hx
 exact htr_cast (s8 C E A) (s8 C E B) heq htr
end
section
variable {C:Polygraph} {E:∀{A B:PNetOb C},PNetTerm C [A] [B]->PNetTerm C [A] [B]->Prop}
variable {D:LDC}
lemma t8 {D₁ D₂:LDC} (F:LDCFunctor D₁ D₂)
  {A B:D₁.Ob} {A' B':D₂.Ob} (hA:F.onOb A=A') (hB:F.onOb B=B')
  (f:D₁.Hom A B) (g:D₁.Hom B A) (f':D₂.Hom A' B') (g':D₂.Hom B' A')
  (hfg:D₁.comp f g=D₁.id A) (hgf':D₂.comp g' f'=D₂.id B')
  (hf:castHom D₂ hA hB (F.onHom f)=f') :
  castHom D₂ hB hA (F.onHom g)=g':=by
 have h1:D₂.comp f' (castHom D₂ hB hA (F.onHom g))=D₂.id A':=by
  rw[←hf,k0 D₂ hA hB hA,←F.map_comp,hfg,F.map_id]
  cases hA;rfl
 have h2:=congrArg (D₂.comp g') h1
 rw[←D₂.comp_assoc,hgf',D₂.id_comp,D₂.comp_id] at h2
 exact h2
lemma v4
  (Φ₁ Φ₂:LDCFunctor (PNetLDC C E) D)
  (hAtom:∀ a:C.Ob,Φ₁.onOb (.atom a)=Φ₂.onOb (.atom a)) :
  ∀ A:PNetOb C,Φ₁.onOb A=Φ₂.onOb A
 | .atom a=>hAtom a
 | .unitT=>Φ₁.onOb_unitT.trans Φ₂.onOb_unitT.symm
 | .unitP=>Φ₁.onOb_unitP.trans Φ₂.onOb_unitP.symm
 | .tens A B=>by
   have ihA:=v4 Φ₁ Φ₂ hAtom A
   have ihB:=v4 Φ₁ Φ₂ hAtom B
   exact (Φ₁.onOb_tens A B).trans (by rw[ihA,ihB];exact (Φ₂.onOb_tens A B).symm)
 | .par A B=>by
   have ihA:=v4 Φ₁ Φ₂ hAtom A
   have ihB:=v4 Φ₁ Φ₂ hAtom B
   exact (Φ₁.onOb_par A B).trans (by rw[ihA,ihB];exact (Φ₂.onOb_par A B).symm)
lemma y0 {A₁ A₂ B₁ B₂:D.Ob} (hA:A₁=A₂) (hB:B₁=B₂) (f:D.Hom A₁ B₁) :
  HEq (castHom D hA hB f) f:=by
 cases hA;cases hB;rfl
lemma tj {A₁ A₂ B₁ B₂ C₁ C₂ E₁ E₂:D.Ob}
  (hA:A₁=A₂) (hB:B₁=B₂) (hC:C₁=C₂) (hE:E₁=E₂)
  {f₁:D.Hom A₁ B₁} {f₂:D.Hom A₂ B₂} {g₁:D.Hom C₁ E₁} {g₂:D.Hom C₂ E₂}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂) :
  HEq (D.tensMap f₁ g₁) (D.tensMap f₂ g₂):=by
 subst hA;subst hB;subst hC;subst hE;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma sx {A₁ A₂ B₁ B₂ C₁ C₂ E₁ E₂:D.Ob}
  (hA:A₁=A₂) (hB:B₁=B₂) (hC:C₁=C₂) (hE:E₁=E₂)
  {f₁:D.Hom A₁ B₁} {f₂:D.Hom A₂ B₂} {g₁:D.Hom C₁ E₁} {g₂:D.Hom C₂ E₂}
  (hf:HEq f₁ f₂) (hg:HEq g₁ g₂) :
  HEq (D.parMap f₁ g₁) (D.parMap f₂ g₂):=by
 subst hA;subst hB;subst hC;subst hE;cases eq_of_heq hf;cases eq_of_heq hg;rfl
lemma e5
  (Φ₁ Φ₂:LDCFunctor (PNetLDC C E) D)
  (hAtom:∀ a:C.Ob,Φ₁.onOb (.atom a)=Φ₂.onOb (.atom a))
  (hEdge:∀{a b:C.Ob} (e:C.Edge a b),
   castHom D (hAtom a) (hAtom b) (Φ₁.onHom (@Quot.mk _ (@PNetEq C E _ _) (.edge e))) =
    Φ₂.onHom (@Quot.mk _ (@PNetEq C E _ _) (.edge e)))
  {A B:PNetOb C} {f:PNetHom C E [A] [B]}
  (hf:IsTransformational C E (PNetLDC C E) rfl (fun _ _=>rfl) f) :
  castHom D (v4 Φ₁ Φ₂ hAtom A) (v4 Φ₁ Φ₂ hAtom B)
   (Φ₁.onHom f)=Φ₂.onHom f:=by
 have hOb:=v4 Φ₁ Φ₂ hAtom
 induction hf with
 | ofEdge e=>exact hEdge e
 | ofId A =>
  have h:=hOb A
  have h1:=Φ₁.map_id A
  have h2:=Φ₂.map_id A
  exact (congrArg (castHom D h h) h1).trans
   ((by generalize Φ₁.onOb A=x at h;cases h;rfl:castHom D h h (D.id (Φ₁.onOb A))=D.id (Φ₂.onOb A)).trans h2.symm)
 | @ofComp A B C' f g _ _ ihf ihg =>
  have h1:=Φ₁.map_comp f g
  have h2:=Φ₂.map_comp f g
  exact (congrArg (castHom D (hOb A) (hOb C')) h1).trans
   ((k0 D (hOb A) (hOb B) (hOb C') (Φ₁.onHom f) (Φ₁.onHom g)).symm.trans
    ((congrArg₂ D.comp ihf ihg).trans h2.symm))
 | @ofTensMap A₁ B₁ A₂ B₂ f g _ _ _ _ ihf ihg =>
  apply eq_of_heq
  exact (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_tensMap f g)).trans
    ((tj (hOb A₁) (hOb B₁) (hOb A₂) (hOb B₂)
     ((y0 (D:=D) (hOb A₁) (hOb B₁) _).symm.trans (heq_of_eq ihf))
     ((y0 (D:=D) (hOb A₂) (hOb B₂) _).symm.trans (heq_of_eq ihg))).trans
     ((heq_of_eq (Φ₂.map_tensMap f g)).symm.trans (y0 (D:=D) _ _ _)))))
 | @ofParMap A₁ B₁ A₂ B₂ f g _ _ _ _ ihf ihg =>
  apply eq_of_heq
  exact (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_parMap f g)).trans
    ((sx (hOb A₁) (hOb B₁) (hOb A₂) (hOb B₂)
     ((y0 (D:=D) (hOb A₁) (hOb B₁) _).symm.trans (heq_of_eq ihf))
     ((y0 (D:=D) (hOb A₂) (hOb B₂) _).symm.trans (heq_of_eq ihg))).trans
     ((heq_of_eq (Φ₂.map_parMap f g)).symm.trans (y0 (D:=D) _ _ _)))))
 | ofAssocT A B C' _ _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_assocT A B C')).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_assocT A B C')).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;have hb:=hOb B;have hc:=hOb C'
  generalize Φ₁.onOb A=x at ha;generalize Φ₁.onOb B=y at hb;generalize Φ₁.onOb C'=z at hc
  subst ha;subst hb;subst hc;rfl
 | ofAssocTInv A B C' _ _ =>
  have h1:=t8 Φ₁ _ _ ((PNetLDC C E).assocT A B C') ((PNetLDC C E).assocTInv A B C')
   (D.assocT (Φ₁.onOb A) (Φ₁.onOb B) (Φ₁.onOb C')) (D.assocTInv (Φ₁.onOb A) (Φ₁.onOb B) (Φ₁.onOb C'))
   ((PNetLDC C E).assocT_inv A B C') (D.assocTInv_assocT _ _ _) (Φ₁.map_assocT A B C')
  have h2:=t8 Φ₂ _ _ ((PNetLDC C E).assocT A B C') ((PNetLDC C E).assocTInv A B C')
   (D.assocT (Φ₂.onOb A) (Φ₂.onOb B) (Φ₂.onOb C')) (D.assocTInv (Φ₂.onOb A) (Φ₂.onOb B) (Φ₂.onOb C'))
   ((PNetLDC C E).assocT_inv A B C') (D.assocTInv_assocT _ _ _) (Φ₂.map_assocT A B C')
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq h1).trans (HEq.trans ?_ ((heq_of_eq h2).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;have hb:=hOb B;have hc:=hOb C'
  generalize Φ₁.onOb A=x at ha;generalize Φ₁.onOb B=y at hb;generalize Φ₁.onOb C'=z at hc
  subst ha;subst hb;subst hc;rfl
 | ofLeftUnitT A _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_leftUnitT A)).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_leftUnitT A)).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofLeftUnitTInv A _ =>
  have h1:=t8 Φ₁ _ _ ((PNetLDC C E).leftUnitT A) ((PNetLDC C E).leftUnitTInv A)
   (D.leftUnitT (Φ₁.onOb A)) (D.leftUnitTInv (Φ₁.onOb A))
   ((PNetLDC C E).leftUnitT_inv A) (D.leftUnitTInv_leftUnitT _) (Φ₁.map_leftUnitT A)
  have h2:=t8 Φ₂ _ _ ((PNetLDC C E).leftUnitT A) ((PNetLDC C E).leftUnitTInv A)
   (D.leftUnitT (Φ₂.onOb A)) (D.leftUnitTInv (Φ₂.onOb A))
   ((PNetLDC C E).leftUnitT_inv A) (D.leftUnitTInv_leftUnitT _) (Φ₂.map_leftUnitT A)
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq h1).trans (HEq.trans ?_ ((heq_of_eq h2).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofRightUnitT A _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_rightUnitT A)).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_rightUnitT A)).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofRightUnitTInv A _ =>
  have h1:=t8 Φ₁ _ _ ((PNetLDC C E).rightUnitT A) ((PNetLDC C E).rightUnitTInv A)
   (D.rightUnitT (Φ₁.onOb A)) (D.rightUnitTInv (Φ₁.onOb A))
   ((PNetLDC C E).rightUnitT_inv A) (D.rightUnitTInv_rightUnitT _) (Φ₁.map_rightUnitT A)
  have h2:=t8 Φ₂ _ _ ((PNetLDC C E).rightUnitT A) ((PNetLDC C E).rightUnitTInv A)
   (D.rightUnitT (Φ₂.onOb A)) (D.rightUnitTInv (Φ₂.onOb A))
   ((PNetLDC C E).rightUnitT_inv A) (D.rightUnitTInv_rightUnitT _) (Φ₂.map_rightUnitT A)
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq h1).trans (HEq.trans ?_ ((heq_of_eq h2).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofAssocP A B C' _ _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_assocP A B C')).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_assocP A B C')).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;have hb:=hOb B;have hc:=hOb C'
  generalize Φ₁.onOb A=x at ha;generalize Φ₁.onOb B=y at hb;generalize Φ₁.onOb C'=z at hc
  subst ha;subst hb;subst hc;rfl
 | ofAssocPInv A B C' _ _ =>
  have h1:=t8 Φ₁ _ _ ((PNetLDC C E).assocP A B C') ((PNetLDC C E).assocPInv A B C')
   (D.assocP (Φ₁.onOb A) (Φ₁.onOb B) (Φ₁.onOb C')) (D.assocPInv (Φ₁.onOb A) (Φ₁.onOb B) (Φ₁.onOb C'))
   ((PNetLDC C E).assocP_inv A B C') (D.assocPInv_assocP _ _ _) (Φ₁.map_assocP A B C')
  have h2:=t8 Φ₂ _ _ ((PNetLDC C E).assocP A B C') ((PNetLDC C E).assocPInv A B C')
   (D.assocP (Φ₂.onOb A) (Φ₂.onOb B) (Φ₂.onOb C')) (D.assocPInv (Φ₂.onOb A) (Φ₂.onOb B) (Φ₂.onOb C'))
   ((PNetLDC C E).assocP_inv A B C') (D.assocPInv_assocP _ _ _) (Φ₂.map_assocP A B C')
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq h1).trans (HEq.trans ?_ ((heq_of_eq h2).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;have hb:=hOb B;have hc:=hOb C'
  generalize Φ₁.onOb A=x at ha;generalize Φ₁.onOb B=y at hb;generalize Φ₁.onOb C'=z at hc
  subst ha;subst hb;subst hc;rfl
 | ofLeftUnitP A _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_leftUnitP A)).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_leftUnitP A)).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofLeftUnitPInv A _ =>
  have h1:=t8 Φ₁ _ _ ((PNetLDC C E).leftUnitP A) ((PNetLDC C E).leftUnitPInv A)
   (D.leftUnitP (Φ₁.onOb A)) (D.leftUnitPInv (Φ₁.onOb A))
   ((PNetLDC C E).leftUnitP_inv A) (D.leftUnitPInv_leftUnitP _) (Φ₁.map_leftUnitP A)
  have h2:=t8 Φ₂ _ _ ((PNetLDC C E).leftUnitP A) ((PNetLDC C E).leftUnitPInv A)
   (D.leftUnitP (Φ₂.onOb A)) (D.leftUnitPInv (Φ₂.onOb A))
   ((PNetLDC C E).leftUnitP_inv A) (D.leftUnitPInv_leftUnitP _) (Φ₂.map_leftUnitP A)
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq h1).trans (HEq.trans ?_ ((heq_of_eq h2).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofRightUnitP A _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_rightUnitP A)).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_rightUnitP A)).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofRightUnitPInv A _ =>
  have h1:=t8 Φ₁ _ _ ((PNetLDC C E).rightUnitP A) ((PNetLDC C E).rightUnitPInv A)
   (D.rightUnitP (Φ₁.onOb A)) (D.rightUnitPInv (Φ₁.onOb A))
   ((PNetLDC C E).rightUnitP_inv A) (D.rightUnitPInv_rightUnitP _) (Φ₁.map_rightUnitP A)
  have h2:=t8 Φ₂ _ _ ((PNetLDC C E).rightUnitP A) ((PNetLDC C E).rightUnitPInv A)
   (D.rightUnitP (Φ₂.onOb A)) (D.rightUnitPInv (Φ₂.onOb A))
   ((PNetLDC C E).rightUnitP_inv A) (D.rightUnitPInv_rightUnitP _) (Φ₂.map_rightUnitP A)
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq h1).trans (HEq.trans ?_ ((heq_of_eq h2).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;generalize Φ₁.onOb A=x at ha;subst ha;rfl
 | ofDistL A B C' _ _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_distL A B C')).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_distL A B C')).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;have hb:=hOb B;have hc:=hOb C'
  generalize Φ₁.onOb A=x at ha;generalize Φ₁.onOb B=y at hb;generalize Φ₁.onOb C'=z at hc
  subst ha;subst hb;subst hc;rfl
 | ofDistR A B C' _ _ =>
  apply eq_of_heq
  refine (y0 (D:=D) _ _ _).trans ((y0 (D:=D) _ _ _).symm.trans
   ((heq_of_eq (Φ₁.map_distR A B C')).trans (HEq.trans ?_ ((heq_of_eq (Φ₂.map_distR A B C')).symm.trans (y0 (D:=D) _ _ _)))))
  have ha:=hOb A;have hb:=hOb B;have hc:=hOb C'
  generalize Φ₁.onOb A=x at ha;generalize Φ₁.onOb B=y at hb;generalize Φ₁.onOb C'=z at hc
  subst ha;subst hb;subst hc;rfl
lemma zu
  (Φ₁ Φ₂:LDCFunctor (PNetLDC C E) D)
  (hAll:∀{A B:PNetOb C} (f:PNetHom C E [A] [B]),
   IsTransformational C E (PNetLDC C E) rfl (fun _ _=>rfl) f)
  (hAtom:∀ a:C.Ob,Φ₁.onOb (.atom a)=Φ₂.onOb (.atom a))
  (hEdge:∀{a b:C.Ob} (e:C.Edge a b),
   castHom D (hAtom a) (hAtom b) (Φ₁.onHom (@Quot.mk _ (@PNetEq C E _ _) (.edge e))) =
    Φ₂.onHom (@Quot.mk _ (@PNetEq C E _ _) (.edge e))) :
  Φ₁=Φ₂:=by
 have hOb:Φ₁.onOb=Φ₂.onOb:=funext (v4 Φ₁ Φ₂ hAtom)
 have hHom:∀{A B:PNetOb C} (f:(PNetLDC C E).Hom A B),
   HEq (Φ₁.onHom f) (Φ₂.onHom f):=fun f =>
  (y0 (D:=D) (v4 Φ₁ Φ₂ hAtom _)
   (v4 Φ₁ Φ₂ hAtom _) (Φ₁.onHom f)).symm.trans
   (heq_of_eq (e5 Φ₁ Φ₂ hAtom hEdge (hAll f)))
 cases Φ₁;cases Φ₂
 dsimp only at hOb hHom
 subst hOb
 congr
 funext A B f
 exact eq_of_heq (hHom f)
end
lemma main_proof:type_of% @OMA.S_mo_426757.main:=by
 refine ⟨?_,?_⟩
 ·
  intro D
  exact ⟨z8 D,underlyingLDC (z8 D),rfl,⟨tp D⟩,fun _ _=>rfl⟩
 ·
  intro C E
  refine ⟨PNetLDC C E,rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,fun _ _=>rfl,rfl,?_,fun f=>i2 C E f⟩
  intro D F₀ F₁ hE
  refine ⟨a4 (C:=C) (E:=E) D F₀ F₁ hE,⟨fun _=>rfl,fun e ha hb=>?_⟩,?_⟩
  ·
   exact e7 (C:=C) (E:=E) D F₀ F₁ hE e
  ·
   intro Ψ ⟨hOb,hEdge⟩
   refine zu Ψ (a4 (C:=C) (E:=E) D F₀ F₁ hE)
    (fun f=>i2 C E f) hOb (fun e=>?_)
   exact (hEdge e (hOb _) (hOb _)).trans (e7 (C:=C) (E:=E) D F₀ F₁ hE e).symm
end OMA.P_mo_426757
theorem OMA.solution : type_of% @OMA.S_mo_426757.main := OMA.P_mo_426757.main_proof
