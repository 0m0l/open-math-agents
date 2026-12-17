import OMAStatements.S_mo_461425
import Mathlib
-- Credit: @pankajarm
namespace OMA.X221w5H
open OMA.S_mo_461425

universe u

section
variable {T : AVTheory.{u}}

theorem pair_ext {W X Y : T.Obj} {f g : T.Hom W (T.prod X Y)}
    (h1 : T.comp T.fst f = T.comp T.fst g) (h2 : T.comp T.snd f = T.comp T.snd g) : f = g := by
  rw [← T.pair_eta f, ← T.pair_eta g, h1, h2]

theorem fst_pair' {V W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) (h : T.Hom V W) :
    T.comp T.fst (T.comp (T.pair f g) h) = T.comp f h := by
  rw [← T.comp_assoc, T.fst_pair]

theorem snd_pair' {V W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) (h : T.Hom V W) :
    T.comp T.snd (T.comp (T.pair f g) h) = T.comp g h := by
  rw [← T.comp_assoc, T.snd_pair]

theorem comp_pair {V W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) (h : T.Hom V W) :
    T.comp (T.pair f g) h = T.pair (T.comp f h) (T.comp g h) :=
  pair_ext (by rw [fst_pair', T.fst_pair]) (by rw [snd_pair', T.snd_pair])

theorem pair_fst_snd {X Y : T.Obj} : T.pair (@AVTheory.fst T X Y) T.snd = T.id (T.prod X Y) :=
  pair_ext (by rw [T.fst_pair, T.comp_id]) (by rw [T.snd_pair, T.comp_id])

theorem cancel' {X Y Z : T.Obj} {a : T.Hom Y X} {b : T.Hom X Y} (hab : T.comp a b = T.id X)
    (h : T.Hom Z X) : T.comp a (T.comp b h) = h := by
  rw [← T.comp_assoc, hab, T.id_comp]

theorem conjProd_fst' {X Y Z : T.Obj} (h : T.Hom Z (T.conjObj (T.prod X Y))) :
    T.comp T.fst (T.comp (T.conjProdHom X Y) h) = T.comp (T.conjMap T.fst) h := by
  rw [← T.comp_assoc, T.conjProd_fst]

theorem conjProd_snd' {X Y Z : T.Obj} (h : T.Hom Z (T.conjObj (T.prod X Y))) :
    T.comp T.snd (T.comp (T.conjProdHom X Y) h) = T.comp (T.conjMap T.snd) h := by
  rw [← T.comp_assoc, T.conjProd_snd]

theorem conj_comp' {W X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y)
    (h : T.Hom W (T.conjObj X)) :
    T.comp (T.conjMap g) (T.comp (T.conjMap f) h) = T.comp (T.conjMap (T.comp g f)) h := by
  rw [← T.comp_assoc, T.conj_comp]

theorem dual_comp' {W X Y Z : T.Obj} (g : T.Hom Y Z) (f : T.Hom X Y)
    (h : T.Hom W (T.dualObj Z)) :
    T.comp (T.dualMap f) (T.comp (T.dualMap g) h) = T.comp (T.dualMap (T.comp g f)) h := by
  rw [← T.comp_assoc, T.dual_comp]

theorem conj_pair {W X Y : T.Obj} (f : T.Hom W X) (g : T.Hom W Y) :
    T.comp (T.conjProdHom X Y) (T.conjMap (T.pair f g)) = T.pair (T.conjMap f) (T.conjMap g) :=
  pair_ext (by rw [conjProd_fst', T.fst_pair, ← T.conj_comp, T.fst_pair])
    (by rw [conjProd_snd', T.snd_pair, ← T.conj_comp, T.snd_pair])

theorem iso_cancel {X Y : T.Obj} (i : Iso T X Y) {Z : T.Obj} (h : T.Hom Z Y) :
    T.comp i.hom (T.comp i.inv h) = h := cancel' i.hom_inv h

theorem iso_cancel' {X Y : T.Obj} (i : Iso T X Y) {Z : T.Obj} (h : T.Hom Z X) :
    T.comp i.inv (T.comp i.hom h) = h := cancel' i.inv_hom h

/-- descent of A0 -/
def d0h (E : T.Obj) : T.Hom (T.conjObj (T.prod E (T.conjObj E))) (T.prod E (T.conjObj E)) :=
  T.comp (T.pair (T.comp (T.conjInvHom E) T.snd) T.fst) (T.conjProdHom E (T.conjObj E))

def d0i (E : T.Obj) : T.Hom (T.prod E (T.conjObj E)) (T.conjObj (T.prod E (T.conjObj E))) :=
  T.comp (T.conjProdInv E (T.conjObj E)) (T.pair T.snd (T.comp (T.conjInvInv E) T.fst))

theorem cPH_cPI' {X Y Z : T.Obj} (h : T.Hom Z (T.prod (T.conjObj X) (T.conjObj Y))) :
    T.comp (T.conjProdHom X Y) (T.comp (T.conjProdInv X Y) h) = h := cancel' (T.conjProd_hom_inv _ _) h

theorem cPI_cPH' {X Y Z : T.Obj} (h : T.Hom Z (T.conjObj (T.prod X Y))) :
    T.comp (T.conjProdInv X Y) (T.comp (T.conjProdHom X Y) h) = h := cancel' (T.conjProd_inv_hom _ _) h

theorem cIH_cII' {X Z : T.Obj} (h : T.Hom Z X) :
    T.comp (T.conjInvHom X) (T.comp (T.conjInvInv X) h) = h := cancel' (T.conjInv_hom_inv _) h

theorem cII_cIH' {X Z : T.Obj} (h : T.Hom Z (T.conjObj (T.conjObj X))) :
    T.comp (T.conjInvInv X) (T.comp (T.conjInvHom X) h) = h := cancel' (T.conjInv_inv_hom _) h

theorem d0_hom_inv (E : T.Obj) : T.comp (d0h E) (d0i E) = T.id _ := by
  unfold d0h d0i
  apply pair_ext <;>
    simp only [T.comp_assoc, cPH_cPI', fst_pair', snd_pair', T.fst_pair, T.snd_pair, cIH_cII',
      T.comp_id]

theorem d0_inv_hom (E : T.Obj) : T.comp (d0i E) (d0h E) = T.id _ := by
  unfold d0h d0i
  have : T.comp (T.pair T.snd (T.comp (T.conjInvInv E) T.fst))
      (T.pair (T.comp (T.conjInvHom E) T.snd) T.fst) =
        T.id (T.prod (T.conjObj E) (T.conjObj (T.conjObj E))) := by
    apply pair_ext <;>
      simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, cII_cIH',
        T.comp_id]
  rw [T.comp_assoc, ← T.comp_assoc (T.pair _ _), this, T.id_comp, T.conjProd_inv_hom]

theorem d0_cocycle (E : T.Obj) :
    T.comp (d0h E) (T.conjMap (d0h E)) = T.conjInvHom (T.prod E (T.conjObj E)) := by
  apply pair_ext
  · rw [T.conjInv_nat]
    unfold d0h
    simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, conjProd_fst',
      conjProd_snd', T.conjProd_fst, T.conjProd_snd, conj_comp', ← T.conj_comp]
  · rw [T.conjInv_nat]
    unfold d0h
    simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, conjProd_fst',
      conjProd_snd', T.conjProd_fst, T.conjProd_snd, conj_comp', ← T.conj_comp]
    rw [T.conj_comp, T.conjInv_coh]

def A0 (E : T.Obj) : QAbelianVar T where
  base := T.prod E (T.conjObj E)
  descent := ⟨d0h E, d0i E, d0_hom_inv E, d0_inv_hom E⟩
  cocycle := d0_cocycle E

theorem cIH_dinv (B : QAbelianVar T) :
    T.comp (T.conjInvHom B.base) (T.conjMap B.descent.inv) = B.descent.hom := by
  rw [← B.cocycle, T.comp_assoc, ← T.conj_comp, B.descent.hom_inv, T.conj_id, T.comp_id]

theorem dinv_comm {B C : QAbelianVar T} (h : QAbelianVarHom T B C) :
    T.comp (T.conjMap h.hom) B.descent.inv = T.comp C.descent.inv h.hom := by
  have := h.comm
  calc T.comp (T.conjMap h.hom) B.descent.inv
      = T.comp C.descent.inv (T.comp (T.comp C.descent.hom (T.conjMap h.hom)) B.descent.inv) := by
        rw [T.comp_assoc, iso_cancel']
    _ = T.comp C.descent.inv h.hom := by
        rw [← this, T.comp_assoc, B.descent.hom_inv, T.comp_id]

def fromK0 (E : T.Obj) {B : QAbelianVar T} (f : T.Hom B.base E) : QAbelianVarHom T B (A0 E) :=
  ⟨T.pair f (T.comp (T.conjMap f) B.descent.inv), by
    apply pair_ext
    · show T.comp T.fst (T.comp (T.pair f _) B.descent.hom) =
        T.comp T.fst (T.comp (d0h E) (T.conjMap (T.pair f _)))
      unfold d0h
      simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, conjProd_fst',
        conjProd_snd', conj_comp', ← T.conj_comp]
      rw [T.conj_comp, ← T.comp_assoc, ← T.conjInv_nat, T.comp_assoc, cIH_dinv]
    · show T.comp T.snd (T.comp (T.pair f _) B.descent.hom) =
        T.comp T.snd (T.comp (d0h E) (T.conjMap (T.pair f _)))
      unfold d0h
      simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, conjProd_fst',
        conjProd_snd', conj_comp', ← T.conj_comp, B.descent.inv_hom, T.comp_id]⟩

def WR0 (E : T.Obj) : IsWeilRestriction T E (A0 E) where
  toK g := T.comp T.fst g.hom
  fromK f := fromK0 E f
  toK_fromK f := T.fst_pair _ _
  fromK_toK {B} g := by
    show T.pair (T.comp T.fst g.hom) (T.comp (T.conjMap (T.comp T.fst g.hom)) B.descent.inv) = g.hom
    apply pair_ext
    · rw [T.fst_pair]
    · rw [T.snd_pair]
      erw [T.conj_comp]
      erw [T.comp_assoc, dinv_comm g, ← T.comp_assoc]
      show T.comp (T.comp (T.conjMap T.fst) (d0i E)) g.hom = T.comp T.snd g.hom
      congr 1
      unfold d0i
      rw [← T.conjProd_fst, T.comp_assoc, cPH_cPI', T.fst_pair]
  toK_nat g h := (T.comp_assoc _ _ _).symm

def idQ (A : QAbelianVar T) : QAbelianVarHom T A A :=
  ⟨T.id _, by rw [T.id_comp, T.conj_id, T.comp_id]⟩

def compQ {A B C : QAbelianVar T} (g : QAbelianVarHom T B C) (h : QAbelianVarHom T A B) :
    QAbelianVarHom T A C :=
  ⟨T.comp g.hom h.hom, by
    rw [T.comp_assoc, h.comm, ← T.comp_assoc, g.comm, T.comp_assoc, ← T.conj_comp]⟩

theorem toK_congr {E : T.Obj} {A : QAbelianVar T} (U : IsWeilRestriction T E A)
    {B : QAbelianVar T} (g1 g2 : QAbelianVarHom T B A) (h : g1.hom = g2.hom) :
    U.toK g1 = U.toK g2 := by
  cases g1; cases g2; cases h; rfl

theorem toK_inj {E : T.Obj} {A : QAbelianVar T} (U : IsWeilRestriction T E A)
    {B : QAbelianVar T} (g1 g2 : QAbelianVarHom T B A) (h : U.toK g1 = U.toK g2) :
    g1.hom = g2.hom := by
  rw [← U.fromK_toK g1, ← U.fromK_toK g2, h]

theorem toK_comp {E : T.Obj} {A : QAbelianVar T} (U : IsWeilRestriction T E A)
    {B₁ B₂ : QAbelianVar T} (g : QAbelianVarHom T B₂ A) (h : QAbelianVarHom T B₁ B₂) :
    U.toK (compQ g h) = T.comp (U.toK g) h.hom := U.toK_nat g h

theorem yoneda_half {E : T.Obj} {A A' : QAbelianVar T} (U : IsWeilRestriction T E A)
    (U' : IsWeilRestriction T E A') :
    (compQ (U'.fromK (U.toK (idQ A))) (U.fromK (U'.toK (idQ A')))).hom = T.id A'.base := by
  apply toK_inj U' _ (idQ A')
  rw [toK_comp, U'.toK_fromK, ← toK_comp U]
  rw [toK_congr U (compQ (idQ A) _) (U.fromK (U'.toK (idQ A'))) (T.id_comp _), U.toK_fromK]

def dualQ (A : QAbelianVar T) : QAbelianVar T where
  base := T.dualObj A.base
  descent := ⟨T.comp (T.dualMap A.descent.inv) (T.dualConjHom A.base),
    T.comp (T.dualConjInv A.base) (T.dualMap A.descent.hom),
    by rw [T.comp_assoc, cancel' (T.dualConj_hom_inv _), ← T.dual_comp, A.descent.hom_inv,
      T.dual_id],
    by rw [T.comp_assoc, ← T.comp_assoc (T.dualMap _), ← T.dual_comp, A.descent.inv_hom,
      T.dual_id, T.id_comp, T.dualConj_inv_hom]⟩
  cocycle := by
    show T.comp (T.comp (T.dualMap A.descent.inv) (T.dualConjHom A.base))
      (T.conjMap (T.comp (T.dualMap A.descent.inv) (T.dualConjHom A.base))) = _
    rw [← T.dualConj_inv_coh, T.conj_comp, T.comp_assoc, ← T.comp_assoc (T.dualConjHom A.base),
      T.dualConj_nat, T.comp_assoc, ← T.comp_assoc (T.dualMap _), ← T.dual_comp]
    congr 2
    -- σ d⁻¹ ∘ d⁻¹ = cII
    have h1 : T.comp (T.conjInvHom A.base)
        (T.comp (T.conjMap A.descent.inv) A.descent.inv) = T.id A.base := by
      rw [← T.comp_assoc, cIH_dinv, A.descent.hom_inv]
    calc T.comp (T.conjMap A.descent.inv) A.descent.inv
        = T.comp (T.conjInvInv A.base) (T.comp (T.conjInvHom A.base)
            (T.comp (T.conjMap A.descent.inv) A.descent.inv)) := by rw [cII_cIH']
      _ = T.conjInvInv A.base := by rw [h1, T.comp_id]

def dualQ_is (A : QAbelianVar T) : IsDualQAbelianVar T A (dualQ A) where
  baseIso := ⟨T.id _, T.id _, T.id_comp _, T.id_comp _⟩
  descent_compat := by
    show T.comp (T.id _) (T.comp (T.dualMap A.descent.inv) (T.dualConjHom A.base)) =
      T.comp (T.dualMap A.descent.inv) (T.comp (T.dualConjHom A.base) (T.conjMap (T.id _)))
    rw [T.id_comp, T.conj_id, T.comp_id]

theorem inv_comm {B C : QAbelianVar T} (f : T.Hom B.base C.base) (g : T.Hom C.base B.base)
    (hfg : T.comp f g = T.id _) (hgf : T.comp g f = T.id _)
    (hf : T.comp f B.descent.hom = T.comp C.descent.hom (T.conjMap f)) :
    T.comp g C.descent.hom = T.comp B.descent.hom (T.conjMap g) := by
  calc T.comp g C.descent.hom
      = T.comp g (T.comp C.descent.hom (T.comp (T.conjMap f) (T.conjMap g))) := by
        rw [← T.conj_comp, hfg, T.conj_id, T.comp_id]
    _ = T.comp B.descent.hom (T.conjMap g) := by
        rw [← T.comp_assoc C.descent.hom, ← hf, T.comp_assoc, ← T.comp_assoc g, hgf, T.id_comp]

/-- compatibility of a polarization with descent -/
def PolCompat (A : QAbelianVar T) (μ : T.Hom A.base (T.dualObj A.base)) : Prop :=
  T.comp μ A.descent.hom =
    T.comp (T.dualMap A.descent.inv) (T.comp (T.dualConjHom A.base) (T.conjMap μ))

def isoOfPol (A A_dual : QAbelianVar T) (β : IsDualQAbelianVar T A A_dual)
    (μ : Iso T A.base (T.dualObj A.base)) (hμ : PolCompat A μ.hom) :
    QAbelianVarIso T A A_dual := by
  have hD : T.comp A_dual.descent.hom (T.conjMap β.baseIso.inv) =
      T.comp β.baseIso.inv (T.comp (T.dualMap A.descent.inv) (T.dualConjHom A.base)) := by
    calc T.comp A_dual.descent.hom (T.conjMap β.baseIso.inv)
        = T.comp β.baseIso.inv (T.comp (T.comp β.baseIso.hom A_dual.descent.hom)
            (T.conjMap β.baseIso.inv)) := by rw [T.comp_assoc, iso_cancel']
      _ = _ := by
        rw [β.descent_compat, T.comp_assoc, T.comp_assoc, ← T.conj_comp, β.baseIso.hom_inv,
          T.conj_id, T.comp_id]
  have hc : T.comp (T.comp β.baseIso.inv μ.hom) A.descent.hom =
      T.comp A_dual.descent.hom (T.conjMap (T.comp β.baseIso.inv μ.hom)) := by
    rw [T.conj_comp, ← T.comp_assoc, hD]
    simp only [T.comp_assoc]
    rw [hμ]
  have h1 : T.comp (T.comp β.baseIso.inv μ.hom) (T.comp μ.inv β.baseIso.hom) = T.id _ := by
    rw [T.comp_assoc, iso_cancel μ, β.baseIso.inv_hom]
  have h2 : T.comp (T.comp μ.inv β.baseIso.hom) (T.comp β.baseIso.inv μ.hom) = T.id _ := by
    rw [T.comp_assoc, iso_cancel β.baseIso, μ.inv_hom]
  exact ⟨⟨_, hc⟩, ⟨_, inv_comm _ _ h1 h2 hc⟩, h1, h2⟩

theorem polTransport {A A' : QAbelianVar T} (φ : QAbelianVarHom T A A')
    (ψ : QAbelianVarHom T A' A) (hφψ : T.comp φ.hom ψ.hom = T.id _)
    (hψφ : T.comp ψ.hom φ.hom = T.id _)
    (μ : Iso T A'.base (T.dualObj A'.base)) (hμ : PolCompat A' μ.hom) :
    ∃ ν : Iso T A.base (T.dualObj A.base), PolCompat A ν.hom := by
  refine ⟨⟨T.comp (T.dualMap φ.hom) (T.comp μ.hom φ.hom),
    T.comp ψ.hom (T.comp μ.inv (T.dualMap ψ.hom)), ?_, ?_⟩, ?_⟩
  · simp only [T.comp_assoc]
    rw [cancel' hφψ, iso_cancel μ, ← T.dual_comp, hψφ, T.dual_id]
  · simp only [T.comp_assoc]
    rw [dual_comp', hφψ, T.dual_id, T.id_comp, iso_cancel' μ, hψφ]
  · unfold PolCompat at hμ ⊢
    have hφi : T.comp A'.descent.inv φ.hom = T.comp (T.conjMap φ.hom) A.descent.inv :=
      (dinv_comm φ).symm
    rw [T.comp_assoc, T.comp_assoc, φ.comm, ← T.comp_assoc μ.hom, hμ, T.conj_comp, T.conj_comp]
    rw [← T.comp_assoc (T.dualConjHom A.base), T.dualConj_nat]
    simp only [T.comp_assoc]
    rw [dual_comp', dual_comp', hφi]

/-- the polarization on A0 -/
def nuE (E : T.Obj) (lE : Iso T E (T.dualObj E)) : Iso T (T.conjObj E) (T.dualObj (T.conjObj E)) :=
  ⟨T.comp (T.dualConjHom E) (T.conjMap lE.hom), T.comp (T.conjMap lE.inv) (T.dualConjInv E),
    by rw [T.comp_assoc, conj_comp', lE.hom_inv, T.conj_id, T.id_comp, T.dualConj_hom_inv],
    by rw [T.comp_assoc, cancel' (T.dualConj_inv_hom E), ← T.conj_comp, lE.inv_hom, T.conj_id]⟩

def i1 (X Y : T.Obj) : T.Hom X (T.prod X Y) := T.pair (T.id X) (T.zero X Y)
def i2 (X Y : T.Obj) : T.Hom Y (T.prod X Y) := T.pair (T.zero Y X) (T.id Y)

def mu0 (E : T.Obj) (lE : Iso T E (T.dualObj E)) :
    Iso T (T.prod E (T.conjObj E)) (T.dualObj (T.prod E (T.conjObj E))) :=
  ⟨T.comp (T.dualProdInv E (T.conjObj E))
      (T.pair (T.comp lE.hom T.fst) (T.comp (nuE E lE).hom T.snd)),
    T.comp (T.pair (T.comp lE.inv T.fst) (T.comp (nuE E lE).inv T.snd))
      (T.dualProdHom E (T.conjObj E)),
    by
      rw [T.comp_assoc, ← T.comp_assoc (T.pair _ _), comp_pair]
      have : T.pair (T.comp (T.comp lE.hom T.fst) (T.pair (T.comp lE.inv T.fst)
          (T.comp (nuE E lE).inv T.snd)))
          (T.comp (T.comp (nuE E lE).hom T.snd) (T.pair (T.comp lE.inv T.fst)
          (T.comp (nuE E lE).inv T.snd))) = T.id _ := by
        apply pair_ext <;>
          simp only [T.comp_assoc, T.fst_pair, T.snd_pair, fst_pair', snd_pair', cancel' lE.hom_inv,
            cancel' (nuE E lE).hom_inv, T.comp_id]
      rw [this, T.id_comp, T.dualProd_inv_hom],
    by
      rw [T.comp_assoc, cancel' (T.dualProd_hom_inv _ _)]
      apply pair_ext <;>
        simp only [T.comp_assoc, T.fst_pair, T.snd_pair, fst_pair', snd_pair', comp_pair,
          cancel' lE.inv_hom, cancel' (nuE E lE).inv_hom, T.comp_id]⟩

theorem dPH_ext {X Y Z : T.Obj} {f g : T.Hom Z (T.dualObj (T.prod X Y))}
    (h1 : T.comp (T.dualMap (i1 X Y)) f = T.comp (T.dualMap (i1 X Y)) g)
    (h2 : T.comp (T.dualMap (i2 X Y)) f = T.comp (T.dualMap (i2 X Y)) g) : f = g := by
  have : T.comp (T.dualProdHom X Y) f = T.comp (T.dualProdHom X Y) g := by
    apply pair_ext
    · rw [← T.comp_assoc, ← T.comp_assoc, T.dualProd_fst]; exact h1
    · rw [← T.comp_assoc, ← T.comp_assoc, T.dualProd_snd]; exact h2
  rw [← cancel' (T.dualProd_inv_hom X Y) f, ← cancel' (T.dualProd_inv_hom X Y) g, this]

theorem cPH_ext {X Y Z : T.Obj} {f g : T.Hom Z (T.conjObj (T.prod X Y))}
    (h : T.comp (T.conjProdHom X Y) f = T.comp (T.conjProdHom X Y) g) : f = g := by
  rw [← cPI_cPH' f, ← cPI_cPH' g, h]

theorem dM_i1_dPI (X Y : T.Obj) :
    T.comp (T.dualMap (i1 X Y)) (T.dualProdInv X Y) = T.fst := by
  rw [i1, ← T.dualProd_fst, T.comp_assoc, T.dualProd_hom_inv, T.comp_id]

theorem dM_i2_dPI (X Y : T.Obj) :
    T.comp (T.dualMap (i2 X Y)) (T.dualProdInv X Y) = T.snd := by
  rw [i2, ← T.dualProd_snd, T.comp_assoc, T.dualProd_hom_inv, T.comp_id]

theorem cPH_d0i (E : T.Obj) : T.comp (T.conjProdHom E (T.conjObj E)) (d0i E) =
    T.pair T.snd (T.comp (T.conjInvInv E) T.fst) := by
  unfold d0i
  rw [cPH_cPI']

theorem L1 (E : T.Obj) : T.comp (d0i E) (i1 E (T.conjObj E)) =
    T.comp (T.conjMap (i2 E (T.conjObj E))) (T.conjInvInv E) := by
  apply cPH_ext
  rw [← T.comp_assoc, cPH_d0i, ← T.comp_assoc, i2, conj_pair, i1]
  apply pair_ext
  · simp only [T.comp_assoc, fst_pair', T.fst_pair, T.snd_pair, T.conj_zero, T.zero_comp,
      T.comp_zero]
  · simp only [T.comp_assoc, snd_pair', T.snd_pair, T.fst_pair, T.conj_id, T.id_comp, T.comp_id]

theorem L2 (E : T.Obj) : T.comp (d0i E) (i2 E (T.conjObj E)) =
    T.conjMap (i1 E (T.conjObj E)) := by
  apply cPH_ext
  rw [← T.comp_assoc, cPH_d0i, i2, i1, conj_pair]
  apply pair_ext
  · simp only [T.comp_assoc, fst_pair', T.fst_pair, T.snd_pair, T.conj_id]
  · simp only [T.comp_assoc, snd_pair', T.snd_pair, T.fst_pair, T.conj_zero, T.comp_zero]

theorem mu_i1 (E : T.Obj) (lE : Iso T E (T.dualObj E)) :
    T.comp (T.dualMap (i1 E (T.conjObj E))) (mu0 E lE).hom = T.comp lE.hom T.fst := by
  show T.comp (T.dualMap (i1 E (T.conjObj E))) (T.comp (T.dualProdInv E (T.conjObj E))
      (T.pair (T.comp lE.hom T.fst) (T.comp (nuE E lE).hom T.snd))) = _
  rw [← T.comp_assoc, dM_i1_dPI, T.fst_pair]

theorem mu_i2 (E : T.Obj) (lE : Iso T E (T.dualObj E)) :
    T.comp (T.dualMap (i2 E (T.conjObj E))) (mu0 E lE).hom = T.comp (nuE E lE).hom T.snd := by
  show T.comp (T.dualMap (i2 E (T.conjObj E))) (T.comp (T.dualProdInv E (T.conjObj E))
      (T.pair (T.comp lE.hom T.fst) (T.comp (nuE E lE).hom T.snd))) = _
  rw [← T.comp_assoc, dM_i2_dPI, T.snd_pair]

theorem nuE_hom (E : T.Obj) (lE : Iso T E (T.dualObj E)) :
    (nuE E lE).hom = T.comp (T.dualConjHom E) (T.conjMap lE.hom) := rfl

theorem mu0_compat (E : T.Obj) (lE : Iso T E (T.dualObj E)) :
    PolCompat (A0 E) (mu0 E lE).hom := by
  unfold PolCompat
  apply dPH_ext
  · show T.comp (T.dualMap (i1 E (T.conjObj E))) (T.comp (mu0 E lE).hom (d0h E)) =
      T.comp (T.dualMap (i1 E (T.conjObj E))) (T.comp (T.dualMap (d0i E))
        (T.comp (T.dualConjHom (T.prod E (T.conjObj E))) (T.conjMap (mu0 E lE).hom)))
    calc _ = T.comp (T.comp (T.dualMap (i1 E (T.conjObj E))) (mu0 E lE).hom) (d0h E) :=
          (T.comp_assoc _ _ _).symm
      _ = T.comp (T.comp lE.hom T.fst) (d0h E) := by rw [mu_i1]
      _ = T.comp lE.hom (T.comp (T.conjInvHom E) (T.conjMap T.snd)) := by
          unfold d0h; simp only [T.comp_assoc, fst_pair', conjProd_snd', T.conjProd_snd]
      _ = T.comp (T.conjInvHom (T.dualObj E)) (T.comp (T.conjMap (T.conjMap lE.hom))
            (T.conjMap T.snd)) := by
          rw [← T.comp_assoc, T.conjInv_nat, T.comp_assoc]
      _ = T.comp (T.dualMap (T.conjInvInv E)) (T.comp (T.dualConjHom (T.conjObj E))
            (T.comp (T.conjMap (T.dualConjHom E)) (T.comp (T.conjMap (T.conjMap lE.hom))
            (T.conjMap T.snd)))) := by
          rw [← T.dualConj_inv_coh]; simp only [T.comp_assoc]
      _ = T.comp (T.dualMap (T.conjInvInv E)) (T.comp (T.dualConjHom (T.conjObj E))
            (T.conjMap (T.comp (T.dualMap (i2 E (T.conjObj E))) (mu0 E lE).hom))) := by
          rw [mu_i2, nuE_hom]; simp only [T.conj_comp, T.comp_assoc]
      _ = T.comp (T.dualMap (T.conjInvInv E)) (T.comp (T.dualMap (T.conjMap (i2 E (T.conjObj E))))
            (T.comp (T.dualConjHom (T.prod E (T.conjObj E))) (T.conjMap (mu0 E lE).hom))) := by
          rw [T.conj_comp, ← T.comp_assoc (T.dualConjHom (T.conjObj E)), T.dualConj_nat,
            T.comp_assoc]
      _ = _ := by
          rw [← T.comp_assoc, ← T.dual_comp, ← L1, T.dual_comp, T.comp_assoc]
  · show T.comp (T.dualMap (i2 E (T.conjObj E))) (T.comp (mu0 E lE).hom (d0h E)) =
      T.comp (T.dualMap (i2 E (T.conjObj E))) (T.comp (T.dualMap (d0i E))
        (T.comp (T.dualConjHom (T.prod E (T.conjObj E))) (T.conjMap (mu0 E lE).hom)))
    calc _ = T.comp (T.comp (T.dualMap (i2 E (T.conjObj E))) (mu0 E lE).hom) (d0h E) :=
          (T.comp_assoc _ _ _).symm
      _ = T.comp (T.dualConjHom E) (T.comp (T.conjMap lE.hom) (T.conjMap T.fst)) := by
          rw [mu_i2, nuE_hom]; unfold d0h
          simp only [T.comp_assoc, snd_pair', conjProd_fst', T.conjProd_fst]
      _ = T.comp (T.dualConjHom E) (T.conjMap (T.comp (T.dualMap (i1 E (T.conjObj E)))
            (mu0 E lE).hom)) := by rw [mu_i1, T.conj_comp]
      _ = T.comp (T.dualMap (T.conjMap (i1 E (T.conjObj E))))
            (T.comp (T.dualConjHom (T.prod E (T.conjObj E))) (T.conjMap (mu0 E lE).hom)) := by
          rw [T.conj_comp, ← T.comp_assoc, T.dualConj_nat, T.comp_assoc]
      _ = _ := by rw [← L2, T.dual_comp, T.comp_assoc]

def WRtransQ {X : T.Obj} {A A' : QAbelianVar T} (U : IsWeilRestriction T X A')
    (φ : QAbelianVarHom T A A') (ψ : QAbelianVarHom T A' A)
    (hφψ : T.comp φ.hom ψ.hom = T.id _) (hψφ : T.comp ψ.hom φ.hom = T.id _) :
    IsWeilRestriction T X A where
  toK g := U.toK (compQ φ g)
  fromK f := compQ ψ (U.fromK f)
  toK_fromK f := by
    rw [toK_congr U (compQ φ (compQ ψ (U.fromK f))) (U.fromK f)
      (by show T.comp φ.hom (T.comp ψ.hom _) = _; rw [cancel' hφψ])]
    exact U.toK_fromK f
  fromK_toK g := by
    show T.comp ψ.hom (U.fromK (U.toK (compQ φ g))).hom = g.hom
    rw [U.fromK_toK]
    show T.comp ψ.hom (T.comp φ.hom g.hom) = g.hom
    rw [cancel' hψφ]
  toK_nat g h :=
    (toK_congr U _ (compQ (compQ φ g) h) (T.comp_assoc _ _ _).symm).trans (toK_comp U _ h)

def WRtransK {X X' : T.Obj} {A : QAbelianVar T} (U : IsWeilRestriction T X A)
    (κ : Iso T X X') : IsWeilRestriction T X' A where
  toK g := T.comp κ.hom (U.toK g)
  fromK f := U.fromK (T.comp κ.inv f)
  toK_fromK f := by rw [U.toK_fromK, iso_cancel κ]
  fromK_toK g := by rw [iso_cancel' κ, U.fromK_toK]
  toK_nat g h := by rw [U.toK_nat, T.comp_assoc]

theorem snd_d0i (E : T.Obj) :
    T.comp (T.conjMap T.snd) (d0i E) = T.comp (T.conjInvInv E) T.fst := by
  unfold d0i
  rw [← T.conjProd_snd, T.comp_assoc, cPH_cPI', T.snd_pair]

theorem hk_aux (E : T.Obj) {B : QAbelianVar T} (h : T.Hom B.base (T.prod E (T.conjObj E)))
    (hc : T.comp (T.conjMap h) B.descent.inv = T.comp (d0i E) h) :
    T.comp (T.conjInvHom E) (T.comp (T.conjMap (T.comp T.snd h)) B.descent.inv) =
      T.comp T.fst h := by
  rw [T.conj_comp, T.comp_assoc, hc, ← T.comp_assoc (T.conjMap T.snd), snd_d0i, T.comp_assoc,
    cIH_cII']

def WR0c (E : T.Obj) : IsWeilRestriction T (T.conjObj E) (A0 E) where
  toK g := T.comp T.snd g.hom
  fromK {B} f := fromK0 E (T.comp (T.conjInvHom E) (T.comp (T.conjMap f) B.descent.inv))
  toK_fromK {B} f := by
    show T.comp T.snd (T.pair _ (T.comp (T.conjMap (T.comp (T.conjInvHom E)
      (T.comp (T.conjMap f) B.descent.inv))) B.descent.inv)) = f
    rw [T.snd_pair, T.conj_comp, T.conj_comp, T.conjInv_coh]
    simp only [T.comp_assoc]
    rw [← T.comp_assoc (T.conjInvHom _), ← T.conjInv_nat, T.comp_assoc,
      ← T.comp_assoc (T.conjInvHom B.base), cIH_dinv, B.descent.hom_inv, T.comp_id]
  fromK_toK {B} g := by
    have hk := hk_aux E g.hom (dinv_comm g)
    calc _ = (fromK0 E (T.comp T.fst g.hom)).hom := by rw [← hk]
      _ = g.hom := (WR0 E).fromK_toK g
  toK_nat g h := (T.comp_assoc _ _ _).symm

def isoRefl (X : T.Obj) : Iso T X X := ⟨T.id X, T.id X, T.id_comp _, T.id_comp _⟩

def isoTrans {X Y Z : T.Obj} (i : Iso T X Y) (j : Iso T Y Z) : Iso T X Z :=
  ⟨T.comp j.hom i.hom, T.comp i.inv j.inv,
    by rw [T.comp_assoc, iso_cancel i, j.hom_inv],
    by rw [T.comp_assoc, iso_cancel' j, i.inv_hom]⟩

def isoProd {X X' Y Y' : T.Obj} (i : Iso T X X') (j : Iso T Y Y') :
    Iso T (T.prod X Y) (T.prod X' Y') :=
  ⟨T.pair (T.comp i.hom T.fst) (T.comp j.hom T.snd),
    T.pair (T.comp i.inv T.fst) (T.comp j.inv T.snd),
    by
      apply pair_ext <;>
        simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, iso_cancel,
          T.comp_id],
    by
      apply pair_ext <;>
        simp only [T.comp_assoc, fst_pair', snd_pair', T.fst_pair, T.snd_pair, iso_cancel',
          T.comp_id]⟩

theorem ellIso (c c' : QSqrtNeg3) (h : c = c') (hc : c ≠ QSqrtNeg3.zero)
    (hc' : c' ≠ QSqrtNeg3.zero) :
    Nonempty (Iso T (T.ellipticCurve c hc) (T.ellipticCurve c' hc')) := by
  subst h
  exact ⟨isoRefl _⟩

def lEll (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero) :
    Iso T (T.ellipticCurve c hc) (T.dualObj (T.ellipticCurve c hc)) :=
  ⟨T.ellipticSelfDualHom c hc, T.ellipticSelfDualInv c hc, T.ellipticSelfDual_hom_inv c hc,
    T.ellipticSelfDual_inv_hom c hc⟩

def conjEll (c : QSqrtNeg3) (hc : c ≠ QSqrtNeg3.zero) (hc' : c.conj ≠ QSqrtNeg3.zero) :
    Iso T (T.conjObj (T.ellipticCurve c hc)) (T.ellipticCurve c.conj hc') :=
  ⟨T.conjEllipticHom c hc hc', T.conjEllipticInv c hc hc', T.conjElliptic_hom_inv c hc hc',
    T.conjElliptic_inv_hom c hc hc'⟩

end

theorem param_ne (z : EisensteinInt) (hz : 2 ≤ z.norm) :
    (z.toK.mul z.toK).div4 ≠ QSqrtNeg3.zero := by
  intro h
  unfold QSqrtNeg3.div4 QSqrtNeg3.mul EisensteinInt.toK QSqrtNeg3.zero at h
  simp only [QSqrtNeg3.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  unfold EisensteinInt.norm at hz
  have hz' : (2 : ℚ) ≤ (z.a : ℚ) * z.a + z.a * z.b + z.b * z.b := by exact_mod_cast hz
  set x : ℚ := (z.a : ℚ) + (z.b : ℚ) / 2
  set y : ℚ := (z.b : ℚ) / 2
  have hn : (z.a : ℚ) * z.a + z.a * z.b + z.b * z.b = x * x + 3 * y * y := by
    simp only [x, y]; ring
  have e1 : x * x - 3 * y * y = 0 := by linarith
  have e2 : x * y = 0 := by linarith
  have key : (x * x + 3 * y * y) ^ 2 = (x * x - 3 * y * y) ^ 2 + 12 * (x * y) ^ 2 := by ring
  rw [e1, e2] at key
  have : x * x + 3 * y * y = 0 := by
    have : (x * x + 3 * y * y) ^ 2 = 0 := by rw [key]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

theorem conj_norm (z : EisensteinInt) : z.conj.norm = z.norm := by
  unfold EisensteinInt.conj EisensteinInt.norm
  ring

theorem conj_param (d : SplitPrimeData) : d.curveParam.conj = d.conjCurveParam := by
  unfold SplitPrimeData.curveParam SplitPrimeData.conjCurveParam QSqrtNeg3.conj QSqrtNeg3.div4
    QSqrtNeg3.mul EisensteinInt.toK EisensteinInt.conj
  simp only [QSqrtNeg3.mk.injEq]
  push_cast
  constructor <;> ring

theorem norm_ge (d : SplitPrimeData) : 2 ≤ d.ω.norm := by
  rw [d.hω_norm]
  exact_mod_cast d.hp_prime.1

theorem solve (T : AVTheory.{u}) (d : SplitPrimeData) :
    ∃ (hc : d.curveParam ≠ QSqrtNeg3.zero) (hc_bar : d.conjCurveParam ≠ QSqrtNeg3.zero),
      (∃ A : QAbelianVar T,
         Nonempty (IsWeilRestriction T (T.ellipticCurve d.curveParam hc) A) ∧
         ∃ A_dual : QAbelianVar T, Nonempty (IsDualQAbelianVar T A A_dual)) ∧
      (∀ (A : QAbelianVar T),
         IsWeilRestriction T (T.ellipticCurve d.curveParam hc) A →
         ∀ (A_dual : QAbelianVar T),
           IsDualQAbelianVar T A A_dual →
           Nonempty (QAbelianVarIso T A A_dual) ∧
           Nonempty (Iso T A.base
             (T.prod (T.ellipticCurve d.curveParam hc)
                     (T.ellipticCurve d.conjCurveParam hc_bar))) ∧
           Nonempty (IsWeilRestriction T (T.ellipticCurve d.conjCurveParam hc_bar) A)) := by
  have hc : d.curveParam ≠ QSqrtNeg3.zero := param_ne d.ω (norm_ge d)
  have hc_bar : d.conjCurveParam ≠ QSqrtNeg3.zero := by
    have := param_ne d.ω.conj (by rw [conj_norm]; exact norm_ge d)
    exact this
  have hcc : d.curveParam.conj ≠ QSqrtNeg3.zero := by rw [conj_param]; exact hc_bar
  refine ⟨hc, hc_bar, ⟨A0 _, ⟨WR0 _⟩, dualQ _, ⟨dualQ_is _⟩⟩, ?_⟩
  intro A U A_dual β
  set E := T.ellipticCurve d.curveParam hc
  let U0 := WR0 E
  let φ := U0.fromK (U.toK (idQ A))
  let ψ := U.fromK (U0.toK (idQ (A0 E)))
  have hφψ : T.comp φ.hom ψ.hom = T.id _ := yoneda_half U U0
  have hψφ : T.comp ψ.hom φ.hom = T.id _ := yoneda_half U0 U
  obtain ⟨ν, hν⟩ := polTransport φ ψ hφψ hψφ (mu0 E (lEll _ hc)) (mu0_compat E (lEll _ hc))
  obtain ⟨κ0⟩ := ellIso _ _ (conj_param d) hcc hc_bar
  let κ : Iso T (T.conjObj E) (T.ellipticCurve d.conjCurveParam hc_bar) :=
    isoTrans (conjEll _ hc hcc) κ0
  refine ⟨⟨isoOfPol A A_dual β ν hν⟩, ⟨isoTrans ⟨φ.hom, ψ.hom, hφψ, hψφ⟩
    (isoProd (isoRefl E) κ)⟩, ⟨WRtransQ (WRtransK (WR0c E) κ) φ ψ hφψ hψφ⟩⟩

end OMA.X221w5H

theorem OMA.solution : type_of% @OMA.S_mo_461425.main := by
  intro T d
  exact OMA.X221w5H.solve T d
