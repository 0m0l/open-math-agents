import OMAStatements.S_mo_118659
import Mathlib
-- Credit: @pankajarm
-- Kock's strength/enrichment correspondence (A. Kock, Strong functors and monoidal monads, 1972), written out directly.

namespace OMA.X155B

open OMA.S_mo_118659

variable (C : ClosedMonoidalCat)

lemma reas {X Y Z W : C.Obj} {a : C.Hom Y Z} {b : C.Hom X Y} {c : C.Hom Y' Z} {d : C.Hom X Y'}
    (h : C.comp a b = C.comp c d) (x : C.Hom W X) :
    C.comp a (C.comp b x) = C.comp c (C.comp d x) := by
  rw [← C.comp_assoc, h, C.comp_assoc]

lemma unc_inj {X A B : C.Obj} {g1 g2 : C.Hom X (C.ihom A B)}
    (h : C.uncurry g1 = C.uncurry g2) : g1 = g2 := by
  rw [← C.curry_uncurry g1, h, C.curry_uncurry]

lemma unc_nat {X Y A B : C.Obj} (g : C.Hom Y (C.ihom A B)) (h : C.Hom X Y) :
    C.uncurry (C.comp g h) = C.comp (C.uncurry g) (C.tensorHom h (C.id A)) := by
  have := C.curry_nat_left (C.uncurry g) h
  rw [C.curry_uncurry] at this
  rw [← this, C.uncurry_curry]

lemma unc_eq {X A B : C.Obj} (g : C.Hom X (C.ihom A B)) :
    C.uncurry g = C.comp (C.ev A B) (C.tensorHom g (C.id A)) := by
  have := unc_nat C (C.id _) g
  rw [C.id_comp] at this
  exact this

lemma ev_curry {X A B : C.Obj} (f : C.Hom (C.tensor X A) B) :
    C.comp (C.ev A B) (C.tensorHom (C.curry f) (C.id A)) = f := by
  rw [← unc_eq, C.uncurry_curry]

lemma tens_swap {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g : C.Hom B1 B2) :
    C.comp (C.tensorHom (C.id A2) g) (C.tensorHom f (C.id B1)) =
    C.comp (C.tensorHom f (C.id B2)) (C.tensorHom (C.id A1) g) := by
  rw [← C.tensor_comp, ← C.tensor_comp, C.id_comp, C.comp_id, C.id_comp, C.comp_id]

lemma tens_split {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g : C.Hom B1 B2) :
    C.tensorHom f g = C.comp (C.tensorHom f (C.id B2)) (C.tensorHom (C.id A1) g) := by
  rw [← C.tensor_comp, C.id_comp, C.comp_id]

lemma tens_split' {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (g : C.Hom B1 B2) :
    C.tensorHom f g = C.comp (C.tensorHom (C.id A2) g) (C.tensorHom f (C.id B1)) := by
  rw [← C.tensor_comp, C.id_comp, C.comp_id]

lemma unc_ihomMap {X A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (k : C.Hom B1 B2)
    (g : C.Hom X (C.ihom A2 B1)) :
    C.uncurry (C.comp (C.ihomMap f k) g) =
      C.comp k (C.comp (C.uncurry g) (C.tensorHom (C.id X) f)) := by
  rw [unc_nat, unc_eq C (C.ihomMap f k), ClosedMonoidalCat.ihomMap, ev_curry]
  simp only [C.comp_assoc]
  rw [tens_swap, unc_eq C g, C.comp_assoc]

lemma unc_ihomMap_id {X A B1 B2 : C.Obj} (k : C.Hom B1 B2) (g : C.Hom X (C.ihom A B1)) :
    C.uncurry (C.comp (C.ihomMap (C.id A) k) g) = C.comp k (C.uncurry g) := by
  rw [unc_ihomMap, C.tensor_id, C.comp_id]

lemma unc_curry_comp {X Y A B : C.Obj} (f : C.Hom (C.tensor Y A) B) (h : C.Hom X Y) :
    C.uncurry (C.comp (C.curry f) h) = C.comp f (C.tensorHom h (C.id A)) := by
  rw [unc_nat, C.uncurry_curry]

lemma unc_coev {X A : C.Obj} : C.uncurry (C.coev X A) = C.id _ := by
  rw [ClosedMonoidalCat.coev, C.uncurry_curry]

lemma unc_icompose {X Y A B D : C.Obj} (h1 : C.Hom X (C.ihom B D)) (h2 : C.Hom Y (C.ihom A B)) :
    C.uncurry (C.comp (C.icompose A B D) (C.tensorHom h1 h2)) =
    C.comp (C.uncurry h1) (C.comp (C.tensorHom (C.id X) (C.uncurry h2)) (C.assocHom X Y A)) := by
  rw [unc_nat, ClosedMonoidalCat.icompose, C.uncurry_curry, C.comp_assoc, C.comp_assoc,
    C.assoc_nat, ← C.comp_assoc (C.tensorHom (C.id _) (C.ev A B)), ← C.tensor_comp, C.id_comp,
    tens_split C h1, ← unc_eq, C.comp_assoc, ← C.comp_assoc (C.ev B D), ← unc_eq, unc_eq C h2]

lemma unc_unc_curryIhom {X A B D : C.Obj} (h : C.Hom X (C.ihom (C.tensor A B) D)) :
    C.uncurry (C.uncurry (C.comp (C.curryIhomHom A B D) h)) =
      C.comp (C.uncurry h) (C.assocHom X A B) := by
  rw [unc_nat, ClosedMonoidalCat.curryIhomHom, C.uncurry_curry, ← C.curry_nat_left,
    C.uncurry_curry, C.comp_assoc, C.assoc_nat, C.tensor_id, ← C.comp_assoc, ← unc_eq]

lemma unc_unc_inj {X A B D : C.Obj} {g1 g2 : C.Hom X (C.ihom A (C.ihom B D))}
    (h : C.uncurry (C.uncurry g1) = C.uncurry (C.uncurry g2)) : g1 = g2 :=
  unc_inj C (unc_inj C h)

end OMA.X155B

namespace OMA.X155B

open OMA.S_mo_118659

section P1

variable {C : ClosedMonoidalCat} {T : MonadOn C}

lemma unc_ihomMap0 {A1 A2 B1 B2 : C.Obj} (f : C.Hom A1 A2) (k : C.Hom B1 B2) :
    C.uncurry (C.ihomMap f k) =
      C.comp k (C.comp (C.ev A2 B1) (C.tensorHom (C.id (C.ihom A2 B1)) f)) := by
  rw [ClosedMonoidalCat.ihomMap, C.uncurry_curry]

lemma tens_id_comp {A B1 B2 B3 : C.Obj} (g : C.Hom B2 B3) (f : C.Hom B1 B2) :
    C.tensorHom (C.id A) (C.comp g f) = C.comp (C.tensorHom (C.id A) g) (C.tensorHom (C.id A) f) := by
  rw [← C.tensor_comp, C.id_comp]

lemma comp_tens_id {A B1 B2 B3 : C.Obj} (g : C.Hom B2 B3) (f : C.Hom B1 B2) :
    C.tensorHom (C.comp g f) (C.id A) = C.comp (C.tensorHom g (C.id A)) (C.tensorHom f (C.id A)) := by
  rw [← C.tensor_comp, C.id_comp]

lemma Tunc {W X A B : C.Obj} (h : C.Hom X (C.ihom A B)) (x : C.Hom W (T.onObj (C.tensor X A))) :
    C.comp (T.onHom (C.ev A B)) (C.comp (T.onHom (C.tensorHom h (C.id A))) x) =
      C.comp (T.onHom (C.uncurry h)) x := by
  rw [unc_eq C h, T.map_comp, C.comp_assoc]

lemma sNatL (S : TensorialStrength T) {A1 A2 : C.Obj} (B : C.Obj) (f : C.Hom A1 A2) :
    C.comp (S.σ A2 B) (C.tensorHom f (C.id (T.onObj B))) =
      C.comp (T.onHom (C.tensorHom f (C.id B))) (S.σ A1 B) := by
  rw [S.σ_nat, T.map_id]

lemma sNatR (S : TensorialStrength T) (A : C.Obj) {B1 B2 : C.Obj} (g : C.Hom B1 B2) :
    C.comp (S.σ A B2) (C.tensorHom (C.id A) (T.onHom g)) =
      C.comp (T.onHom (C.tensorHom (C.id A) g)) (S.σ A B1) := by
  rw [S.σ_nat]

lemma unc_tau (S : TensorialStrength T) (A B : C.Obj) :
    C.uncurry (strengthToTau S A B) = C.comp (T.onHom (C.ev A B)) (S.σ (C.ihom A B) A) := by
  rw [strengthToTau, C.uncurry_curry]

def kockOf (S : TensorialStrength T) : KockEnrichment T where
  τ := strengthToTau S
  τ_nat := by
    intro A₁ A₂ B₁ B₂ f g
    apply unc_inj
    rw [unc_ihomMap, unc_nat, unc_tau, unc_tau]
    simp only [C.comp_assoc]
    rw [sNatR, sNatL, Tunc, unc_ihomMap0]
    simp only [T.map_comp, C.comp_assoc]
  τ_id := by
    intro A
    apply unc_inj
    rw [unc_nat, unc_tau, ClosedMonoidalCat.iid, ClosedMonoidalCat.iid, C.uncurry_curry]
    simp only [C.comp_assoc]
    rw [sNatL, Tunc, C.uncurry_curry, S.σ_leftUnit]
  τ_comp := by
    intro A B D
    apply unc_inj
    rw [unc_nat, unc_tau, unc_icompose, unc_tau, unc_tau]
    simp only [C.comp_assoc]
    rw [sNatL, Tunc, ClosedMonoidalCat.icompose, C.uncurry_curry, tens_id_comp]
    simp only [C.comp_assoc]
    rw [reas C (sNatR S _ _), ← S.σ_assoc]
    simp only [T.map_comp, C.comp_assoc]
  τ_eta := by
    intro A B
    apply unc_inj
    rw [unc_ihomMap, unc_tau, unc_ihomMap0, C.tensor_id, C.comp_id]
    simp only [C.id_comp, C.comp_assoc]
    rw [S.σ_eta, T.eta_nat]
  τ_mu := by
    intro A B
    apply unc_inj
    rw [unc_ihomMap, unc_ihomMap_id, unc_nat, unc_tau, unc_tau]
    simp only [C.id_comp, C.comp_assoc]
    rw [S.σ_mu, ← C.comp_assoc (T.onHom _) (T.mu _), T.mu_nat, sNatL, Tunc, unc_tau]
    simp only [T.map_comp, C.comp_assoc]

/-- extension of `h : X → [D,E]` along an enrichment -/
def ext (K : KockEnrichment T) {X D E : C.Obj} (h : C.Hom X (C.ihom D E)) :
    C.Hom (C.tensor X (T.onObj D)) (T.onObj E) :=
  C.uncurry (C.comp (K.τ D E) h)

lemma E1 (K : KockEnrichment T) {W X D E : C.Obj} (h : C.Hom X (C.ihom D E)) (k : C.Hom W X) :
    ext K (C.comp h k) = C.comp (ext K h) (C.tensorHom k (C.id _)) := by
  rw [ext, ext, ← C.comp_assoc, unc_nat]

lemma E2 (K : KockEnrichment T) {X D E E' : C.Obj} (h : C.Hom X (C.ihom D E)) (g : C.Hom E E') :
    C.comp (T.onHom g) (ext K h) = ext K (C.comp (C.ihomMap (C.id D) g) h) := by
  rw [ext, ext, ← C.comp_assoc, ← K.τ_nat, T.map_id, C.comp_assoc, unc_ihomMap_id]

lemma E3 (K : KockEnrichment T) {X D D' E : C.Obj} (h : C.Hom X (C.ihom D E)) (f : C.Hom D' D) :
    C.comp (ext K h) (C.tensorHom (C.id X) (T.onHom f)) = ext K (C.comp (C.ihomMap f (C.id E)) h) := by
  rw [ext, ext, ← C.comp_assoc, ← K.τ_nat, T.map_id, C.comp_assoc, unc_ihomMap, C.id_comp]

lemma E4 (K : KockEnrichment T) {X Y A B D : C.Obj} (h1 : C.Hom X (C.ihom B D))
    (h2 : C.Hom Y (C.ihom A B)) :
    ext K (C.comp (C.icompose A B D) (C.tensorHom h1 h2)) =
      C.comp (ext K h1) (C.comp (C.tensorHom (C.id X) (ext K h2)) (C.assocHom X Y _)) := by
  rw [ext, ← C.comp_assoc, K.τ_comp, C.comp_assoc, ← C.tensor_comp, unc_icompose]
  rfl

lemma E5 (K : KockEnrichment T) (A : C.Obj) : ext K (C.iid A) = C.leftUnitHom (T.onObj A) := by
  rw [ext, K.τ_id, ClosedMonoidalCat.iid, C.uncurry_curry]

lemma E6 (K : KockEnrichment T) {X D E : C.Obj} (h : C.Hom X (C.ihom D E)) :
    C.comp (ext K h) (C.tensorHom (C.id X) (T.eta D)) = C.comp (T.eta E) (C.uncurry h) := by
  have := unc_ihomMap C (T.eta D) (C.id (T.onObj E)) (C.comp (K.τ D E) h)
  rw [C.id_comp, ← C.comp_assoc, K.τ_eta, unc_ihomMap_id] at this
  rw [ext, ← this]

lemma E7 (K : KockEnrichment T) {X D E : C.Obj} (h : C.Hom X (C.ihom D E)) :
    C.comp (ext K h) (C.tensorHom (C.id X) (T.mu D)) =
      C.comp (T.mu E) (ext K (C.comp (K.τ D E) h)) := by
  have := unc_ihomMap C (T.mu D) (C.id (T.onObj E)) (C.comp (K.τ D E) h)
  rw [C.id_comp, ← C.comp_assoc, K.τ_mu, C.comp_assoc, unc_ihomMap_id] at this
  rw [ext, ← this, ext, C.comp_assoc]

def strOf (K : KockEnrichment T) : TensorialStrength T where
  σ A B := ext K (C.coev A B)
  σ_nat := by
    intro A₁ A₂ B₁ B₂ f g
    rw [E2, tens_split C f (T.onHom g), ← C.comp_assoc, ← E1, E3]
    congr 1
    apply unc_inj
    rw [unc_ihomMap_id, unc_coev, C.comp_id, unc_ihomMap, C.id_comp, unc_nat, unc_coev, C.id_comp,
      ← C.tensor_comp, C.id_comp, C.comp_id]
  σ_leftUnit := by
    intro B
    rw [E2]
    have : C.comp (C.ihomMap (C.id B) (C.leftUnitHom B)) (C.coev C.unitObj B) = C.iid B := by
      apply unc_inj
      rw [unc_ihomMap_id, unc_coev, C.comp_id, ClosedMonoidalCat.iid, C.uncurry_curry]
    rw [this, E5]
  σ_assoc := by
    intro A B D
    rw [E2, ← E4]
    congr 1
    apply unc_inj
    rw [unc_ihomMap_id, unc_coev, C.comp_id, unc_icompose, unc_coev, unc_coev, C.tensor_id,
      C.id_comp, C.id_comp]
  σ_eta := by
    intro A B
    rw [E6, unc_coev, C.comp_id]
  σ_mu := by
    intro A B
    rw [E7, E2]
    congr 2
    apply unc_inj
    rw [unc_ihomMap_id, unc_coev, C.comp_id]
    rfl

lemma str_ext {S1 S2 : TensorialStrength T} (h : ∀ A B, S1.σ A B = S2.σ A B) : S1 = S2 := by
  cases S1; cases S2
  congr
  funext A B
  exact h A B

lemma kock_ext {K1 K2 : KockEnrichment T} (h : ∀ A B, K1.τ A B = K2.τ A B) : K1 = K2 := by
  cases K1; cases K2
  congr
  funext A B
  exact h A B

def equiv1 (T : MonadOn C) : TensorialStrength T ≃ KockEnrichment T where
  toFun := kockOf
  invFun := strOf
  left_inv := by
    intro S
    apply str_ext
    intro A B
    show C.uncurry (C.comp (strengthToTau S _ _) (C.coev A B)) = S.σ A B
    rw [unc_nat, unc_tau, C.comp_assoc, sNatL, Tunc, unc_coev, T.map_id, C.id_comp]
  right_inv := by
    intro K
    apply kock_ext
    intro A B
    show strengthToTau (strOf K) A B = K.τ A B
    apply unc_inj
    rw [unc_tau]
    show C.comp (T.onHom (C.ev A B)) (ext K (C.coev (C.ihom A B) A)) = _
    rw [E2]
    have : C.comp (C.ihomMap (C.id A) (C.ev A B)) (C.coev (C.ihom A B) A) = C.id _ := by
      apply unc_inj
      rw [unc_ihomMap_id, unc_coev, C.comp_id, ClosedMonoidalCat.ev]
    rw [this, ext, C.comp_id]

end P1

end OMA.X155B

namespace OMA.X155B

open OMA.S_mo_118659

section P2

variable {C : ClosedMonoidalCat} {T : MonadOn C}

lemma s'NatL (S' : CotensorialStrength T) {A1 A2 : C.Obj} (B : C.Obj) (f : C.Hom A1 A2) :
    C.comp (S'.σ' A2 B) (C.tensorHom (T.onHom f) (C.id B)) =
      C.comp (T.onHom (C.tensorHom f (C.id B))) (S'.σ' A1 B) := by
  rw [S'.σ'_nat]

lemma s'NatR (S' : CotensorialStrength T) (A : C.Obj) {B1 B2 : C.Obj} (g : C.Hom B1 B2) :
    C.comp (S'.σ' A B2) (C.tensorHom (C.id (T.onObj A)) g) =
      C.comp (T.onHom (C.tensorHom (C.id A) g)) (S'.σ' A B1) := by
  rw [S'.σ'_nat, T.map_id]

lemma unc_tau' (S' : CotensorialStrength T) (A B : C.Obj) :
    C.uncurry (costrengthToTau' S' A B) = C.comp (T.onHom (C.ev A B)) (S'.σ' (C.ihom A B) A) := by
  rw [costrengthToTau', C.uncurry_curry]

lemma uu_curryIhom (A B D : C.Obj) :
    C.uncurry (C.uncurry (C.curryIhomHom A B D)) =
      C.comp (C.ev (C.tensor A B) D) (C.assocHom (C.ihom (C.tensor A B) D) A B) := by
  have := unc_unc_curryIhom C (C.id (C.ihom (C.tensor A B) D))
  rw [C.comp_id] at this
  rw [this]
  rfl

def mateOf (S' : CotensorialStrength T) : CotensorialMate T where
  τ' := costrengthToTau' S'
  τ'_nat := by
    intro A₁ A₂ B₁ B₂ f g
    apply unc_inj
    rw [unc_ihomMap, unc_nat, unc_tau', unc_tau']
    simp only [C.comp_assoc]
    rw [s'NatR, s'NatL, Tunc, unc_ihomMap0]
    simp only [T.map_comp, C.comp_assoc]
  τ'_unit := by
    intro B
    apply unc_inj
    rw [unc_nat, unc_tau', ClosedMonoidalCat.unitIhomHom, ClosedMonoidalCat.unitIhomHom,
      C.uncurry_curry]
    simp only [C.comp_assoc]
    rw [s'NatL, Tunc, C.uncurry_curry, S'.σ'_rightUnit]
  τ'_curry := by
    intro A B D
    apply unc_unc_inj
    rw [unc_unc_curryIhom, unc_tau', unc_ihomMap_id, unc_nat C (costrengthToTau' S' A _), unc_tau']
    simp only [C.comp_assoc]
    rw [s'NatL, Tunc, ← C.comp_assoc (costrengthToTau' S' B D), unc_nat, unc_nat, unc_tau']
    simp only [C.comp_assoc]
    rw [reas C (s'NatL S' _ _), Tunc, uu_curryIhom, T.map_comp, C.comp_assoc, S'.σ'_assoc]
  τ'_eta := by
    intro A B
    apply unc_inj
    rw [unc_nat, unc_tau', unc_ihomMap0, C.tensor_id, C.comp_id]
    simp only [C.comp_assoc]
    rw [S'.σ'_eta, T.eta_nat]
  τ'_mu := by
    intro A B
    apply unc_inj
    rw [unc_nat, unc_tau', unc_ihomMap_id, unc_nat, unc_tau']
    simp only [C.comp_assoc]
    rw [S'.σ'_mu, ← C.comp_assoc (T.onHom _) (T.mu _), T.mu_nat, s'NatL, Tunc, unc_tau']
    simp only [T.map_comp, C.comp_assoc]

def ext' (M : CotensorialMate T) {X D E : C.Obj} (h : C.Hom X (C.ihom D E)) :
    C.Hom (C.tensor (T.onObj X) D) (T.onObj E) :=
  C.uncurry (C.comp (M.τ' D E) (T.onHom h))

lemma F1 (M : CotensorialMate T) {W X D E : C.Obj} (h : C.Hom X (C.ihom D E)) (k : C.Hom W X) :
    ext' M (C.comp h k) = C.comp (ext' M h) (C.tensorHom (T.onHom k) (C.id _)) := by
  rw [ext', ext', T.map_comp, ← C.comp_assoc, unc_nat]

lemma F2 (M : CotensorialMate T) {X D E E' : C.Obj} (h : C.Hom X (C.ihom D E)) (g : C.Hom E E') :
    C.comp (T.onHom g) (ext' M h) = ext' M (C.comp (C.ihomMap (C.id D) g) h) := by
  rw [ext', ext', T.map_comp, ← C.comp_assoc, ← M.τ'_nat, C.comp_assoc, unc_ihomMap_id]

lemma F3 (M : CotensorialMate T) {X D D' E : C.Obj} (h : C.Hom X (C.ihom D E)) (f : C.Hom D' D) :
    C.comp (ext' M h) (C.tensorHom (C.id _) f) = ext' M (C.comp (C.ihomMap f (C.id E)) h) := by
  rw [ext', ext', T.map_comp, ← C.comp_assoc, ← M.τ'_nat, T.map_id, C.comp_assoc, unc_ihomMap,
    C.id_comp]

lemma F4 (M : CotensorialMate T) {X A B E : C.Obj} (h : C.Hom X (C.ihom (C.tensor A B) E)) :
    C.comp (ext' M h) (C.assocHom (T.onObj X) A B) =
      C.uncurry (C.comp (M.τ' B E) (ext' M (C.comp (C.curryIhomHom A B E) h))) := by
  rw [ext', ← unc_unc_curryIhom, ← C.comp_assoc, M.τ'_curry, C.comp_assoc, unc_ihomMap_id, ext',
    T.map_comp, C.comp_assoc]

lemma F6 (M : CotensorialMate T) {X D E : C.Obj} (h : C.Hom X (C.ihom D E)) :
    C.comp (ext' M h) (C.tensorHom (T.eta X) (C.id D)) = C.comp (T.eta E) (C.uncurry h) := by
  rw [ext', ← unc_nat, C.comp_assoc, T.eta_nat, ← C.comp_assoc, M.τ'_eta, unc_ihomMap_id]

lemma F7 (M : CotensorialMate T) {X D E : C.Obj} (h : C.Hom X (C.ihom D E)) :
    C.comp (ext' M h) (C.tensorHom (T.mu X) (C.id D)) =
      C.comp (T.mu E) (ext' M (C.comp (M.τ' D E) (T.onHom h))) := by
  rw [ext', ← unc_nat, C.comp_assoc, T.mu_nat, ← C.comp_assoc, M.τ'_mu, C.comp_assoc,
    C.comp_assoc, unc_ihomMap_id, ext', T.map_comp]

def strOf' (M : CotensorialMate T) : CotensorialStrength T where
  σ' A B := ext' M (C.coev A B)
  σ'_nat := by
    intro A₁ A₂ B₁ B₂ f g
    rw [F2, tens_split' C (T.onHom f) g, ← C.comp_assoc, F3, ← F1, C.comp_assoc]
    congr 1
    apply unc_inj
    rw [unc_ihomMap_id, unc_coev, C.comp_id, unc_ihomMap, C.id_comp, unc_nat, unc_coev, C.id_comp,
      ← C.tensor_comp, C.id_comp, C.comp_id]
  σ'_rightUnit := by
    intro A
    rw [F2]
    have : C.comp (C.ihomMap (C.id C.unitObj) (C.rightUnitHom A)) (C.coev A C.unitObj) =
        C.unitIhomHom A := by
      apply unc_inj
      rw [unc_ihomMap_id, unc_coev, C.comp_id, ClosedMonoidalCat.unitIhomHom, C.uncurry_curry]
    rw [this, ext', M.τ'_unit, ClosedMonoidalCat.unitIhomHom, C.uncurry_curry]
  σ'_assoc := by
    intro A B D
    show _ = C.comp (ext' M (C.coev A (C.tensor B D))) _
    rw [F4]
    have e1 : C.comp (C.curryIhomHom B D (C.tensor A (C.tensor B D))) (C.coev A (C.tensor B D)) =
        C.comp (C.ihomMap (C.id B) (C.curry (C.assocHom A B D))) (C.coev A B) := by
      apply unc_unc_inj
      rw [unc_unc_curryIhom, unc_coev, C.id_comp, unc_ihomMap_id, unc_coev, C.comp_id,
        C.uncurry_curry]
    have e2 : C.curry (C.assocHom A B D) =
        C.comp (C.ihomMap (C.id D) (C.assocHom A B D)) (C.coev (C.tensor A B) D) := by
      apply unc_inj
      rw [unc_ihomMap_id, unc_coev, C.comp_id, C.uncurry_curry]
    rw [e1, ← F2, ← C.comp_assoc (M.τ' _ _), unc_nat]
    show _ = C.comp (ext' M (C.curry (C.assocHom A B D))) _
    rw [e2, ← F2]
    simp only [C.comp_assoc]
  σ'_eta := by
    intro A B
    rw [F6, unc_coev, C.comp_id]
  σ'_mu := by
    intro A B
    rw [F7, F2]
    congr 2
    apply unc_inj
    rw [unc_ihomMap_id, unc_coev, C.comp_id]
    rfl

lemma str'_ext {S1 S2 : CotensorialStrength T} (h : ∀ A B, S1.σ' A B = S2.σ' A B) : S1 = S2 := by
  cases S1; cases S2
  congr
  funext A B
  exact h A B

lemma mate_ext {K1 K2 : CotensorialMate T} (h : ∀ A B, K1.τ' A B = K2.τ' A B) : K1 = K2 := by
  cases K1; cases K2
  congr
  funext A B
  exact h A B

def equiv2 (T : MonadOn C) : CotensorialStrength T ≃ CotensorialMate T where
  toFun := mateOf
  invFun := strOf'
  left_inv := by
    intro S
    apply str'_ext
    intro A B
    show C.uncurry (C.comp (costrengthToTau' S _ _) (T.onHom (C.coev A B))) = S.σ' A B
    rw [unc_nat, unc_tau', C.comp_assoc, s'NatL, Tunc, unc_coev, T.map_id, C.id_comp]
  right_inv := by
    intro K
    apply mate_ext
    intro A B
    show costrengthToTau' (strOf' K) A B = K.τ' A B
    apply unc_inj
    rw [unc_tau']
    show C.comp (T.onHom (C.ev A B)) (ext' K (C.coev (C.ihom A B) A)) = _
    rw [F2]
    have : C.comp (C.ihomMap (C.id A) (C.ev A B)) (C.coev (C.ihom A B) A) = C.id _ := by
      apply unc_inj
      rw [unc_ihomMap_id, unc_coev, C.comp_id, ClosedMonoidalCat.ev]
    rw [this, ext', T.map_id, C.comp_id]

end P2

end OMA.X155B

namespace OMA.X155B

open OMA.S_mo_118659

section P3

variable {C : ClosedMonoidalCat} {T : MonadOn C}

def DL (S : TensorialStrength T) (S' : CotensorialStrength T) (A B : C.Obj) :
    C.Hom (C.tensor (T.onObj A) (T.onObj B)) (T.onObj (C.tensor A B)) :=
  C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (S'.σ' A B)) (S.σ (T.onObj A) B))

def DR (S : TensorialStrength T) (S' : CotensorialStrength T) (A B : C.Obj) :
    C.Hom (C.tensor (T.onObj A) (T.onObj B)) (T.onObj (C.tensor A B)) :=
  C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (S.σ A B)) (S'.σ' A (T.onObj B)))

lemma muN {A B W : C.Obj} (f : C.Hom A B) (x : C.Hom W (T.onObj (T.onObj A))) :
    C.comp (T.onHom f) (C.comp (T.mu A) x) = C.comp (T.mu B) (C.comp (T.onHom (T.onHom f)) x) := by
  rw [← C.comp_assoc, T.mu_nat, C.comp_assoc]

lemma DL_nat (S : TensorialStrength T) (S' : CotensorialStrength T) {A A' : C.Obj} (B : C.Obj)
    (f : C.Hom A A') :
    C.comp (T.onHom (C.tensorHom f (C.id B))) (DL S S' A B) =
      C.comp (DL S S' A' B) (C.tensorHom (T.onHom f) (C.id _)) := by
  unfold DL
  rw [muN, ← C.comp_assoc (T.onHom (T.onHom _)), ← T.map_comp, ← s'NatL, T.map_comp, C.comp_assoc,
    ← sNatL]
  simp only [C.comp_assoc]

lemma DR_nat (S : TensorialStrength T) (S' : CotensorialStrength T) {A A' : C.Obj} (B : C.Obj)
    (f : C.Hom A A') :
    C.comp (T.onHom (C.tensorHom f (C.id B))) (DR S S' A B) =
      C.comp (DR S S' A' B) (C.tensorHom (T.onHom f) (C.id _)) := by
  unfold DR
  rw [muN, ← C.comp_assoc (T.onHom (T.onHom _)), ← T.map_comp, ← sNatL, T.map_comp, C.comp_assoc,
    ← s'NatL]
  simp only [C.comp_assoc]

lemma recov_gen {A B : C.Obj}
    (G : ∀ X : C.Obj, C.Hom (C.tensor (T.onObj X) (T.onObj B)) (T.onObj (C.tensor X B)))
    (hG : ∀ {X X' : C.Obj} (f : C.Hom X X'),
      C.comp (T.onHom (C.tensorHom f (C.id B))) (G X) = C.comp (G X') (C.tensorHom (T.onHom f) (C.id _))) :
    G A = C.comp (T.onHom (C.ev B (C.tensor A B)))
      (C.comp (G (C.ihom B (C.tensor A B))) (C.tensorHom (T.onHom (C.coev A B)) (C.id _))) := by
  rw [← hG, Tunc, unc_coev, T.map_id, C.id_comp]

lemma unc_mateL (S : TensorialStrength T) (S' : CotensorialStrength T) (A B : C.Obj) :
    C.uncurry (C.comp (C.ihomMap (C.id (T.onObj A)) (T.mu B))
      (C.comp (costrengthToTau' S' (T.onObj A) (T.onObj B)) (T.onHom (strengthToTau S A B)))) =
    C.comp (T.onHom (C.ev A B)) (DR S S' (C.ihom A B) A) := by
  rw [unc_ihomMap_id, unc_nat, unc_tau', C.comp_assoc, s'NatL, Tunc, unc_tau, DR]
  simp only [T.map_comp, C.comp_assoc]
  rw [← muN]

lemma unc_mateR (S : TensorialStrength T) (S' : CotensorialStrength T) (A B : C.Obj) :
    C.uncurry (C.comp (C.ihomMap (C.id (T.onObj A)) (T.mu B))
      (C.comp (strengthToTau S A (T.onObj B)) (costrengthToTau' S' A B))) =
    C.comp (T.onHom (C.ev A B)) (DL S S' (C.ihom A B) A) := by
  rw [unc_ihomMap_id, unc_nat, unc_tau, C.comp_assoc, sNatL, Tunc, unc_tau', DL]
  simp only [T.map_comp, C.comp_assoc]
  rw [← muN]

lemma diamond_iff (S : TensorialStrength T) (S' : CotensorialStrength T) :
    CompatDiamond S S' ↔ MateDiamond (strengthToTau S) (costrengthToTau' S') := by
  constructor
  · intro h A B
    apply unc_inj
    rw [unc_mateL, unc_mateR]
    have := h (C.ihom A B) A
    change DL S S' _ _ = DR S S' _ _ at this
    rw [this]
  · intro h A B
    change DL S S' A B = DR S S' A B
    have h1 := congrArg C.uncurry (h B (C.tensor A B))
    rw [unc_mateL, unc_mateR] at h1
    rw [recov_gen (A := A) (B := B) (fun X => DL S S' X B) (fun f => DL_nat S S' B f),
      recov_gen (A := A) (B := B) (fun X => DR S S' X B) (fun f => DR_nat S S' B f),
      ← C.comp_assoc, ← C.comp_assoc, h1]

end P3

end OMA.X155B

namespace OMA.X155B

open OMA.S_mo_118659

section P4

variable {C : ClosedMonoidalCat} {T : MonadOn C}

def HL (S : TensorialStrength T) (S' : CotensorialStrength T) (A B D : C.Obj) :
    C.Hom (C.tensor (C.tensor A (T.onObj B)) D) (T.onObj (C.tensor A (C.tensor B D))) :=
  C.comp (T.onHom (C.assocHom A B D))
    (C.comp (S'.σ' (C.tensor A B) D) (C.tensorHom (S.σ A B) (C.id D)))

def HR (S : TensorialStrength T) (S' : CotensorialStrength T) (A B D : C.Obj) :
    C.Hom (C.tensor (C.tensor A (T.onObj B)) D) (T.onObj (C.tensor A (C.tensor B D))) :=
  C.comp (S.σ A (C.tensor B D))
    (C.comp (C.tensorHom (C.id A) (S'.σ' B D)) (C.assocHom A (T.onObj B) D))

lemma assoc_natL {A A' B D : C.Obj} (f : C.Hom A A') :
    C.comp (C.assocHom A' B D) (C.tensorHom (C.tensorHom f (C.id B)) (C.id D)) =
      C.comp (C.tensorHom f (C.id (C.tensor B D))) (C.assocHom A B D) := by
  rw [C.assoc_nat, C.tensor_id]

lemma HL_nat (S : TensorialStrength T) (S' : CotensorialStrength T) {A A' : C.Obj} (B D : C.Obj)
    (f : C.Hom A A') :
    C.comp (T.onHom (C.tensorHom f (C.id (C.tensor B D)))) (HL S S' A B D) =
      C.comp (HL S S' A' B D) (C.tensorHom (C.tensorHom f (C.id _)) (C.id D)) := by
  unfold HL
  rw [← C.comp_assoc, ← T.map_comp, ← assoc_natL, T.map_comp, C.comp_assoc,
    ← C.comp_assoc (T.onHom (C.tensorHom (C.tensorHom f (C.id B)) (C.id D))), ← s'NatL,
    C.comp_assoc, ← comp_tens_id, ← sNatL, comp_tens_id]
  simp only [C.comp_assoc]

lemma HR_nat (S : TensorialStrength T) (S' : CotensorialStrength T) {A A' : C.Obj} (B D : C.Obj)
    (f : C.Hom A A') :
    C.comp (T.onHom (C.tensorHom f (C.id (C.tensor B D)))) (HR S S' A B D) =
      C.comp (HR S S' A' B D) (C.tensorHom (C.tensorHom f (C.id _)) (C.id D)) := by
  unfold HR
  rw [← C.comp_assoc, ← sNatL, C.comp_assoc, ← C.comp_assoc (C.tensorHom f _), ← tens_swap,
    C.comp_assoc, ← assoc_natL]
  simp only [C.comp_assoc]

lemma unc_heartL (S : TensorialStrength T) (S' : CotensorialStrength T) (B D E : C.Obj) :
    C.uncurry (C.uncurry (C.comp (C.curryIhomHom (T.onObj B) D (T.onObj E))
      (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj E))) (strengthToTau S (C.tensor B D) E)))) =
    C.comp (T.onHom (C.ev (C.tensor B D) E)) (HR S S' (C.ihom (C.tensor B D) E) B D) := by
  rw [unc_unc_curryIhom, unc_ihomMap, C.id_comp, unc_tau, HR]
  simp only [C.comp_assoc]

lemma unc_heartR (S : TensorialStrength T) (S' : CotensorialStrength T) (B D E : C.Obj) :
    C.uncurry (C.uncurry (C.comp (C.ihomMap (C.id (T.onObj B)) (costrengthToTau' S' D E))
      (C.comp (strengthToTau S B (C.ihom D E)) (C.curryIhomHom B D E)))) =
    C.comp (T.onHom (C.ev (C.tensor B D) E)) (HL S S' (C.ihom (C.tensor B D) E) B D) := by
  rw [unc_ihomMap_id, unc_nat C (strengthToTau S B _), unc_tau, C.comp_assoc, sNatL, Tunc,
    ← C.comp_assoc (costrengthToTau' S' D E), unc_nat, unc_nat, unc_tau']
  simp only [C.comp_assoc]
  rw [reas C (s'NatL S' _ _), Tunc, uu_curryIhom, HL, T.map_comp, C.comp_assoc]

lemma recov_heart {A B D : C.Obj}
    (G : ∀ X : C.Obj, C.Hom (C.tensor (C.tensor X (T.onObj B)) D) (T.onObj (C.tensor X (C.tensor B D))))
    (hG : ∀ {X X' : C.Obj} (f : C.Hom X X'),
      C.comp (T.onHom (C.tensorHom f (C.id (C.tensor B D)))) (G X) =
        C.comp (G X') (C.tensorHom (C.tensorHom f (C.id _)) (C.id D))) :
    G A = C.comp (T.onHom (C.ev (C.tensor B D) (C.tensor A (C.tensor B D))))
      (C.comp (G (C.ihom (C.tensor B D) (C.tensor A (C.tensor B D))))
        (C.tensorHom (C.tensorHom (C.coev A (C.tensor B D)) (C.id _)) (C.id D))) := by
  rw [← hG, Tunc, unc_coev, T.map_id, C.id_comp]

lemma heart_iff (S : TensorialStrength T) (S' : CotensorialStrength T) :
    CompatHeart S S' ↔ MateHeart (strengthToTau S) (costrengthToTau' S') S' := by
  constructor
  · intro h B D E
    apply unc_unc_inj
    rw [unc_heartL, unc_heartR]
    have := h (C.ihom (C.tensor B D) E) B D
    change HL S S' _ _ _ = HR S S' _ _ _ at this
    rw [this]
  · intro h A B D
    change HL S S' A B D = HR S S' A B D
    have h1 := congrArg (fun g => C.uncurry (C.uncurry g)) (h B D (C.tensor A (C.tensor B D)))
    rw [unc_heartL, unc_heartR] at h1
    rw [recov_heart (A := A) (B := B) (D := D) (fun X => HL S S' X B D) (fun f => HL_nat S S' B D f),
      recov_heart (A := A) (B := B) (D := D) (fun X => HR S S' X B D) (fun f => HR_nat S S' B D f),
      ← C.comp_assoc, ← C.comp_assoc, h1]

end P4

end OMA.X155B

namespace OMA.X155B

open OMA.S_mo_118659

lemma z2_diamond : CompatDiamond (writerStrength z2Monoid) (writerCostrength z2Monoid) := by
  intro A B
  funext p
  obtain ⟨⟨m, a⟩, ⟨n, b⟩⟩ := p
  cases m <;> cases n <;> rfl

lemma z2_heart : CompatHeart (writerStrength z2Monoid) (writerCostrength z2Monoid) := by
  intro A B D
  rfl

lemma lz_heart : CompatHeart (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid) := by
  intro A B D
  rfl

lemma lz_not_diamond : ¬ CompatDiamond (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid) := by
  intro h
  have h1 := congrFun (h PUnit PUnit) ((some true, PUnit.unit), (some false, PUnit.unit))
  have h2 : (some false : Option Bool) = some true := congrArg Prod.fst h1
  cases h2

lemma graded_not_heart : ¬ CompatHeart gradedPhiStrength gradedPsiCostrength := by
  intro h
  have h1 := congrFun (congrFun (h (fun _ => PUnit) (fun _ => PUnit) (fun _ => PUnit)) false)
    ⟨true, true, ⟨rfl⟩, ⟨true, false, ⟨rfl⟩, PUnit.unit, ((true, false, false), PUnit.unit)⟩,
      PUnit.unit⟩
  have h2 := congrArg Prod.fst h1
  exact absurd h2 (by decide)

end OMA.X155B

theorem OMA.solution : type_of% @OMA.S_mo_118659.main :=
  ⟨fun _ T => ⟨OMA.X155B.equiv1 T⟩, fun _ T => ⟨OMA.X155B.equiv2 T⟩,
    fun _ _ S S' => ⟨OMA.X155B.diamond_iff S S', OMA.X155B.heart_iff S S'⟩,
    ⟨OMA.X155B.z2_diamond, OMA.X155B.z2_heart⟩, ⟨OMA.X155B.lz_heart, OMA.X155B.lz_not_diamond⟩,
    OMA.X155B.graded_not_heart⟩
