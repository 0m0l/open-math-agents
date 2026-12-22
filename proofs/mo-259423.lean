import OMAStatements.S_mo_259423

open OMA.S_mo_259423

namespace OMA.P_mo_259423

/-! ### Layer 0: CommRingData and RingHom helpers -/

lemma ring_add_right_neg {R : Type} (A : CommRingData R) (a : R) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma ring_add_zero {R : Type} (A : CommRingData R) (a : R) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma RingHom_map_neg {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) (x : R) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  calc
    f.toFun (A.neg x)
      = B.add (f.toFun (A.neg x)) B.zero := (ring_add_zero B _).symm
    _ = B.add (f.toFun (A.neg x)) (B.add (f.toFun x) (B.neg (f.toFun x))) := by
      rw [ring_add_right_neg B]
    _ = B.add (B.add (f.toFun (A.neg x)) (f.toFun x)) (B.neg (f.toFun x)) := by
      rw [B.add_assoc]
    _ = B.add B.zero (B.neg (f.toFun x)) := by rw [h1]
    _ = B.neg (f.toFun x) := B.zero_add _

lemma RingHom_map_ringOfNat {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : (n : Nat) → f.toFun (ringOfNat A n) = ringOfNat B n
  | 0 => f.map_zero
  | n + 1 => by
    simp only [ringOfNat, f.map_add, f.map_one, RingHom_map_ringOfNat f n]

lemma RingHom_map_ringFinSum {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : {n : Nat} → (g : Fin n → R) →
    f.toFun (ringFinSum A g) = ringFinSum B (fun i => f.toFun (g i))
  | 0, _ => f.map_zero
  | _ + 1, g => by
    simp only [ringFinSum, f.map_add, RingHom_map_ringFinSum f]

lemma RingHom_map_matMul {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) {d1 d2 d3 : Nat}
    (M : Fin d3 → Fin d2 → R) (N : Fin d2 → Fin d1 → R) (r : Fin d3) (a : Fin d1) :
    f.toFun (matMul A M N r a) =
    matMul B (fun x y => f.toFun (M x y)) (fun x y => f.toFun (N x y)) r a := by
  simp only [matMul, RingHom_map_ringFinSum, f.map_mul]

lemma RingHom_map_matId {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) (d : Nat) (r a : Fin d) :
    f.toFun (matId A d r a) = matId B d r a := by
  simp only [matId]
  split
  · exact f.map_one
  · exact f.map_zero

def mapFiniteFreeAlg {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) {d : Nat} (X : FiniteFreeAlg A d) : FiniteFreeAlg B d where
  mult a b c := f.toFun (X.mult a b c)
  unit c := f.toFun (X.unit c)
  comm a b c := congrArg f.toFun (X.comm a b c)
  assoc a b c e := by
    have h := congrArg f.toFun (X.assoc a b c e)
    simp only [RingHom_map_ringFinSum, f.map_mul] at h
    exact h
  unit_left a e := by
    have h := congrArg f.toFun (X.unit_left a e)
    simp only [RingHom_map_ringFinSum, f.map_mul] at h
    rw [h]
    split
    · exact f.map_one
    · exact f.map_zero

lemma mapFiniteFreeAlg_comp {R S T : Type} {A : CommRingData R} {B : CommRingData S}
    {C : CommRingData T} (f : RingHom A B) (g : RingHom B C) (h : RingHom A C)
    (hcomp : ∀ x, g.toFun (f.toFun x) = h.toFun x) {d : Nat} (X : FiniteFreeAlg A d) :
    mapFiniteFreeAlg g (mapFiniteFreeAlg f X) = mapFiniteFreeAlg h X := by
  cases X
  simp only [mapFiniteFreeAlg]
  congr 1
  · funext a b c; exact hcomp _
  · funext c; exact hcomp _

lemma map_IsAlgHomMat {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) {d1 d2 : Nat} {X : FiniteFreeAlg A d1} {Y : FiniteFreeAlg A d2}
    {M : Fin d2 → Fin d1 → R} (hM : IsAlgHomMat X Y M) :
    IsAlgHomMat (mapFiniteFreeAlg f X) (mapFiniteFreeAlg f Y) (fun r a => f.toFun (M r a)) := by
  constructor
  · intro r
    have h := congrArg f.toFun (hM.1 r)
    simp only [mapFiniteFreeAlg, RingHom_map_ringFinSum, f.map_mul] at h
    exact h
  · intro a b r
    have h := congrArg f.toFun (hM.2 a b r)
    simp only [mapFiniteFreeAlg, RingHom_map_ringFinSum, f.map_mul] at h
    exact h

lemma map_IsAlgIsoMat {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) {d1 d2 : Nat} {X : FiniteFreeAlg A d1} {Y : FiniteFreeAlg A d2}
    {M : Fin d2 → Fin d1 → R} {N : Fin d1 → Fin d2 → R} (hIso : IsAlgIsoMat X Y M N) :
    IsAlgIsoMat (mapFiniteFreeAlg f X) (mapFiniteFreeAlg f Y)
      (fun r a => f.toFun (M r a)) (fun r a => f.toFun (N r a)) := by
  refine ⟨map_IsAlgHomMat f hIso.1, map_IsAlgHomMat f hIso.2.1, ?_, ?_⟩
  · intro r a
    rw [← RingHom_map_matMul, hIso.2.2.1 r a, RingHom_map_matId]
  · intro r a
    rw [← RingHom_map_matMul, hIso.2.2.2 r a, RingHom_map_matId]

lemma map_IsGroupAlgAction {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) {d g : Nat} {G : FiniteGroupData g}
    {X : FiniteFreeAlg A d} {act : Fin g → Fin d → Fin d → R}
    (hAct : IsGroupAlgAction G X act) :
    IsGroupAlgAction G (mapFiniteFreeAlg f X) (fun x r a => f.toFun (act x r a)) := by
  refine ⟨fun x => map_IsAlgHomMat f (hAct.1 x), ?_, ?_⟩
  · intro r a
    dsimp only
    rw [hAct.2.1 r a, RingHom_map_matId]
  · intro x y r a
    rw [← RingHom_map_matMul, hAct.2.2 x y r a]

lemma map_IsEquivMat {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) {d1 d2 g : Nat}
    {actX : Fin g → Fin d1 → Fin d1 → R} {actY : Fin g → Fin d2 → Fin d2 → R}
    {M : Fin d2 → Fin d1 → R} (hEq : IsEquivMat A actX actY M) :
    IsEquivMat B (fun x r a => f.toFun (actX x r a))
      (fun x r a => f.toFun (actY x r a)) (fun r a => f.toFun (M r a)) := by
  intro x r a
  rw [← RingHom_map_matMul, hEq x r a, RingHom_map_matMul]

/-! ### Layer 1: Polynomial homomorphism helpers -/

lemma polyCoeff_eq_zero_of_length_le {R : Type} (A : CommRingData R) :
    (p : List R) → {n : Nat} → p.length ≤ n → polyCoeff A p n = A.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: cs, n + 1, h => polyCoeff_eq_zero_of_length_le A cs (Nat.le_of_succ_le_succ h)

lemma polyCoeff_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : (p : List R) → (n : Nat) →
    polyCoeff B (p.map f.toFun) n = f.toFun (polyCoeff A p n)
  | [], _ => f.map_zero.symm
  | _ :: _, 0 => rfl
  | _ :: cs, n + 1 => polyCoeff_map f cs n

lemma polyAdd_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : (p q : List R) →
    polyAdd B (p.map f.toFun) (q.map f.toFun) = (polyAdd A p q).map f.toFun
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    simp only [List.map, polyAdd, f.map_add, polyAdd_map f p q]

lemma polyScale_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) (c : R) : (p : List R) →
    polyScale B (f.toFun c) (p.map f.toFun) = (polyScale A c p).map f.toFun
  | [] => rfl
  | a :: p => by
    simp only [List.map, polyScale, f.map_mul, polyScale_map f c p]

lemma polyMul_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : (p q : List R) →
    polyMul B (p.map f.toFun) (q.map f.toFun) = (polyMul A p q).map f.toFun
  | [], _ => rfl
  | a :: p, q => by
    simp only [List.map, polyMul]
    rw [polyScale_map f a q, ← f.map_zero, polyMul_map f p q]
    change polyAdd B ((polyScale A a q).map f.toFun) ((A.zero :: polyMul A p q).map f.toFun) =
      (polyAdd A (polyScale A a q) (A.zero :: polyMul A p q)).map f.toFun
    exact polyAdd_map f _ _

lemma polyPow_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) (p : List R) : (r : Nat) →
    polyPow B (p.map f.toFun) r = (polyPow A p r).map f.toFun
  | 0 => by simp only [polyPow, List.map, f.map_one]
  | r + 1 => by simp only [polyPow, polyPow_map f p r, polyMul_map f p]

lemma polyDerivAux_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : (k : Nat) → (p : List R) →
    polyDerivAux B k (p.map f.toFun) = (polyDerivAux A k p).map f.toFun
  | _, [] => rfl
  | k, a :: p => by
    simp only [List.map, polyDerivAux, RingHom_map_ringOfNat, f.map_mul,
      polyDerivAux_map f (k + 1) p]

lemma polyDeriv_map {R S : Type} {A : CommRingData R} {B : CommRingData S}
    (f : RingHom A B) : (p : List R) →
    polyDeriv B (p.map f.toFun) = (polyDeriv A p).map f.toFun
  | [] => rfl
  | _ :: p => polyDerivAux_map f 1 p

/-! ### Layer 2: ColimEqv equivalence relation and congruences -/

lemma colimEqv_refl (D : DirSystem) (a : ColimElem D) : ColimEqv D a a :=
  ⟨a.idx, D.le_refl a.idx, D.le_refl a.idx, rfl⟩

lemma colimEqv_symm {D : DirSystem} {a b : ColimElem D} (h : ColimEqv D a b) :
    ColimEqv D b a :=
  let ⟨k, hak, hbk, heq⟩ := h
  ⟨k, hbk, hak, heq.symm⟩

lemma colimEqv_trans {D : DirSystem} {a b c : ColimElem D}
    (hab : ColimEqv D a b) (hbc : ColimEqv D b c) : ColimEqv D a c := by
  let ⟨k1, hak1, hbk1, heq1⟩ := hab
  let ⟨k2, hbk2, hck2, heq2⟩ := hbc
  let k := D.join k1 k2
  have hk1 : D.le k1 k := D.le_join_left k1 k2
  have hk2 : D.le k2 k := D.le_join_right k1 k2
  refine ⟨k, D.le_trans hak1 hk1, D.le_trans hck2 hk2, ?_⟩
  calc
    (D.trans (D.le_trans hak1 hk1)).toFun a.val
      = (D.trans hk1).toFun ((D.trans hak1).toFun a.val) := (D.trans_comp hak1 hk1 _).symm
    _ = (D.trans hk1).toFun ((D.trans hbk1).toFun b.val) := congrArg _ heq1
    _ = (D.trans (D.le_trans hbk1 hk1)).toFun b.val := D.trans_comp hbk1 hk1 _
    _ = (D.trans (D.le_trans hbk2 hk2)).toFun b.val := rfl
    _ = (D.trans hk2).toFun ((D.trans hbk2).toFun b.val) := (D.trans_comp hbk2 hk2 _).symm
    _ = (D.trans hk2).toFun ((D.trans hck2).toFun c.val) := congrArg _ heq2
    _ = (D.trans (D.le_trans hck2 hk2)).toFun c.val := D.trans_comp hck2 hk2 _

lemma colimEqv_trans_in (D : DirSystem) {i j : D.Idx} (hij : D.le i j) (x : D.Carrier i) :
    ColimEqv D (colimIn D i x) (colimIn D j ((D.trans hij).toFun x)) :=
  ⟨j, hij, D.le_refl j, (D.trans_refl j _).symm⟩

lemma colimEqv_map_in {D : DirSystem} {i j : D.Idx} (hij : D.le i j)
    {x : D.Carrier i} {e : ColimElem D} (h : ColimEqv D (colimIn D i x) e) :
    ColimEqv D (colimIn D j ((D.trans hij).toFun x)) e :=
  colimEqv_trans (colimEqv_symm (colimEqv_trans_in D hij x)) h

lemma colimAdd_congr {D : DirSystem} {a1 a2 b1 b2 : ColimElem D}
    (ha : ColimEqv D a1 a2) (hb : ColimEqv D b1 b2) :
    ColimEqv D (colimAdd D a1 b1) (colimAdd D a2 b2) := by
  let ⟨k1, ha1, ha2, hea⟩ := ha
  let ⟨k2, hb1, hb2, heb⟩ := hb
  let j1 := D.join a1.idx b1.idx
  let j2 := D.join a2.idx b2.idx
  let k := D.join (D.join k1 k2) (D.join j1 j2)
  have hk1 : D.le k1 k := D.le_trans (D.le_join_left k1 k2) (D.le_join_left _ _)
  have hk2 : D.le k2 k := D.le_trans (D.le_join_right k1 k2) (D.le_join_left _ _)
  have hj1 : D.le j1 k := D.le_trans (D.le_join_left j1 j2) (D.le_join_right _ _)
  have hj2 : D.le j2 k := D.le_trans (D.le_join_right j1 j2) (D.le_join_right _ _)
  refine ⟨k, hj1, hj2, ?_⟩
  simp only [colimAdd]
  rw [(D.trans hj1).map_add, (D.trans hj2).map_add]
  have ea : (D.trans (D.le_trans (D.le_join_left a1.idx b1.idx) hj1)).toFun a1.val =
      (D.trans (D.le_trans (D.le_join_left a2.idx b2.idx) hj2)).toFun a2.val := by
    calc
      (D.trans (D.le_trans (D.le_join_left a1.idx b1.idx) hj1)).toFun a1.val
        = (D.trans (D.le_trans ha1 hk1)).toFun a1.val := rfl
      _ = (D.trans hk1).toFun ((D.trans ha1).toFun a1.val) := (D.trans_comp ha1 hk1 _).symm
      _ = (D.trans hk1).toFun ((D.trans ha2).toFun a2.val) := congrArg _ hea
      _ = (D.trans (D.le_trans ha2 hk1)).toFun a2.val := D.trans_comp ha2 hk1 _
      _ = (D.trans (D.le_trans (D.le_join_left a2.idx b2.idx) hj2)).toFun a2.val := rfl
  have eb : (D.trans (D.le_trans (D.le_join_right a1.idx b1.idx) hj1)).toFun b1.val =
      (D.trans (D.le_trans (D.le_join_right a2.idx b2.idx) hj2)).toFun b2.val := by
    calc
      (D.trans (D.le_trans (D.le_join_right a1.idx b1.idx) hj1)).toFun b1.val
        = (D.trans (D.le_trans hb1 hk2)).toFun b1.val := rfl
      _ = (D.trans hk2).toFun ((D.trans hb1).toFun b1.val) := (D.trans_comp hb1 hk2 _).symm
      _ = (D.trans hk2).toFun ((D.trans hb2).toFun b2.val) := congrArg _ heb
      _ = (D.trans (D.le_trans hb2 hk2)).toFun b2.val := D.trans_comp hb2 hk2 _
      _ = (D.trans (D.le_trans (D.le_join_right a2.idx b2.idx) hj2)).toFun b2.val := rfl
  rw [D.trans_comp, D.trans_comp, D.trans_comp, D.trans_comp, ea, eb]

lemma colimMul_congr {D : DirSystem} {a1 a2 b1 b2 : ColimElem D}
    (ha : ColimEqv D a1 a2) (hb : ColimEqv D b1 b2) :
    ColimEqv D (colimMul D a1 b1) (colimMul D a2 b2) := by
  let ⟨k1, ha1, ha2, hea⟩ := ha
  let ⟨k2, hb1, hb2, heb⟩ := hb
  let j1 := D.join a1.idx b1.idx
  let j2 := D.join a2.idx b2.idx
  let k := D.join (D.join k1 k2) (D.join j1 j2)
  have hk1 : D.le k1 k := D.le_trans (D.le_join_left k1 k2) (D.le_join_left _ _)
  have hk2 : D.le k2 k := D.le_trans (D.le_join_right k1 k2) (D.le_join_left _ _)
  have hj1 : D.le j1 k := D.le_trans (D.le_join_left j1 j2) (D.le_join_right _ _)
  have hj2 : D.le j2 k := D.le_trans (D.le_join_right j1 j2) (D.le_join_right _ _)
  refine ⟨k, hj1, hj2, ?_⟩
  simp only [colimMul]
  rw [(D.trans hj1).map_mul, (D.trans hj2).map_mul]
  have ea : (D.trans (D.le_trans (D.le_join_left a1.idx b1.idx) hj1)).toFun a1.val =
      (D.trans (D.le_trans (D.le_join_left a2.idx b2.idx) hj2)).toFun a2.val := by
    calc
      (D.trans (D.le_trans (D.le_join_left a1.idx b1.idx) hj1)).toFun a1.val
        = (D.trans (D.le_trans ha1 hk1)).toFun a1.val := rfl
      _ = (D.trans hk1).toFun ((D.trans ha1).toFun a1.val) := (D.trans_comp ha1 hk1 _).symm
      _ = (D.trans hk1).toFun ((D.trans ha2).toFun a2.val) := congrArg _ hea
      _ = (D.trans (D.le_trans ha2 hk1)).toFun a2.val := D.trans_comp ha2 hk1 _
      _ = (D.trans (D.le_trans (D.le_join_left a2.idx b2.idx) hj2)).toFun a2.val := rfl
  have eb : (D.trans (D.le_trans (D.le_join_right a1.idx b1.idx) hj1)).toFun b1.val =
      (D.trans (D.le_trans (D.le_join_right a2.idx b2.idx) hj2)).toFun b2.val := by
    calc
      (D.trans (D.le_trans (D.le_join_right a1.idx b1.idx) hj1)).toFun b1.val
        = (D.trans (D.le_trans hb1 hk2)).toFun b1.val := rfl
      _ = (D.trans hk2).toFun ((D.trans hb1).toFun b1.val) := (D.trans_comp hb1 hk2 _).symm
      _ = (D.trans hk2).toFun ((D.trans hb2).toFun b2.val) := congrArg _ heb
      _ = (D.trans (D.le_trans hb2 hk2)).toFun b2.val := D.trans_comp hb2 hk2 _
      _ = (D.trans (D.le_trans (D.le_join_right a2.idx b2.idx) hj2)).toFun b2.val := rfl
  rw [D.trans_comp, D.trans_comp, D.trans_comp, D.trans_comp, ea, eb]

lemma colimNeg_congr {D : DirSystem} {a1 a2 : ColimElem D} (ha : ColimEqv D a1 a2) :
    ColimEqv D (colimNeg D a1) (colimNeg D a2) := by
  let ⟨k, ha1, ha2, heq⟩ := ha
  refine ⟨k, ha1, ha2, ?_⟩
  simp only [colimNeg, RingHom_map_neg, heq]

lemma colimFinSum_congr (D : DirSystem) : {n : Nat} → {f g : Fin n → ColimElem D} →
    (∀ r, ColimEqv D (f r) (g r)) → ColimEqv D (colimFinSum D f) (colimFinSum D g)
  | 0, _, _, _ => colimEqv_refl D _
  | _ + 1, f, g, h =>
    colimAdd_congr (h ⟨0, Nat.zero_lt_succ _⟩)
      (colimFinSum_congr D (fun i => h i.succ))

/-! ### Layer 3: colimIn compatibility with ring operations -/

lemma colimIn_zero (D : DirSystem) (k : D.Idx) :
    ColimEqv D (colimIn D k (D.ring k).zero) (colimZero D) := by
  let m := D.join k D.i0
  refine ⟨m, D.le_join_left k D.i0, D.le_join_right k D.i0, ?_⟩
  simp only [colimIn, colimZero, (D.trans _).map_zero]

lemma colimIn_one (D : DirSystem) (k : D.Idx) :
    ColimEqv D (colimIn D k (D.ring k).one) (colimOne D) := by
  let m := D.join k D.i0
  refine ⟨m, D.le_join_left k D.i0, D.le_join_right k D.i0, ?_⟩
  simp only [colimIn, colimOne, (D.trans _).map_one]

lemma colimIn_add (D : DirSystem) (k : D.Idx) (x y : D.Carrier k) :
    ColimEqv D (colimIn D k ((D.ring k).add x y))
      (colimAdd D (colimIn D k x) (colimIn D k y)) := by
  let m := D.join k k
  refine ⟨m, D.le_join_left k k, D.le_refl m, ?_⟩
  simp only [colimIn, colimAdd, D.trans_refl, (D.trans (D.le_join_left k k)).map_add]

lemma colimIn_mul (D : DirSystem) (k : D.Idx) (x y : D.Carrier k) :
    ColimEqv D (colimIn D k ((D.ring k).mul x y))
      (colimMul D (colimIn D k x) (colimIn D k y)) := by
  let m := D.join k k
  refine ⟨m, D.le_join_left k k, D.le_refl m, ?_⟩
  simp only [colimIn, colimMul, D.trans_refl, (D.trans (D.le_join_left k k)).map_mul]

lemma colimIn_ofNat (D : DirSystem) (k : D.Idx) : (n : Nat) →
    ColimEqv D (colimIn D k (ringOfNat (D.ring k) n)) (colimOfNat D n)
  | 0 => colimIn_zero D k
  | n + 1 =>
    colimEqv_trans (colimIn_add D k _ _)
      (colimAdd_congr (colimIn_ofNat D k n) (colimIn_one D k))

lemma colimIn_finSum (D : DirSystem) (k : D.Idx) : {n : Nat} → (f : Fin n → D.Carrier k) →
    ColimEqv D (colimIn D k (ringFinSum (D.ring k) f))
      (colimFinSum D (fun i => colimIn D k (f i)))
  | 0, _ => colimIn_zero D k
  | _ + 1, f =>
    colimEqv_trans (colimIn_add D k _ _)
      (colimAdd_congr (colimEqv_refl D _) (colimIn_finSum D k (fun i => f i.succ)))

lemma colimIn_finSum_eqv (D : DirSystem) (k : D.Idx) {n : Nat}
    {f : Fin n → D.Carrier k} {g : Fin n → ColimElem D}
    (h : ∀ i, ColimEqv D (colimIn D k (f i)) (g i)) :
    ColimEqv D (colimIn D k (ringFinSum (D.ring k) f)) (colimFinSum D g) :=
  colimEqv_trans (colimIn_finSum D k f) (colimFinSum_congr D h)

lemma colimIn_matMul (D : DirSystem) (k : D.Idx) {d1 d2 d3 : Nat}
    {Mk : Fin d3 → Fin d2 → D.Carrier k} {Nk : Fin d2 → Fin d1 → D.Carrier k}
    {M : Fin d3 → Fin d2 → ColimElem D} {N : Fin d2 → Fin d1 → ColimElem D}
    (hM : ∀ r x, ColimEqv D (colimIn D k (Mk r x)) (M r x))
    (hN : ∀ x a, ColimEqv D (colimIn D k (Nk x a)) (N x a))
    (r : Fin d3) (a : Fin d1) :
    ColimEqv D (colimIn D k (matMul (D.ring k) Mk Nk r a)) (colimMatMul D M N r a) :=
  colimIn_finSum_eqv D k fun x =>
    colimEqv_trans (colimIn_mul D k _ _) (colimMul_congr (hM r x) (hN x a))

lemma colimIn_matId (D : DirSystem) (k : D.Idx) (d : Nat) (r a : Fin d) :
    ColimEqv D (colimIn D k (matId (D.ring k) d r a))
      (if r = a then colimOne D else colimZero D) := by
  simp only [matId]
  split
  · exact colimIn_one D k
  · exact colimIn_zero D k

/-! ### Layer 4: Finite tuple lifting, equation spreading, and Part 1 -/

lemma lift_fin1 (D : DirSystem) : (n : Nat) → (f : Fin n → ColimElem D) →
    ∃ (k : D.Idx) (g : Fin n → D.Carrier k), ∀ r : Fin n, ColimEqv D (colimIn D k (g r)) (f r)
  | 0, _ => ⟨D.i0, fun r => False.elim (Nat.not_lt_zero _ r.isLt),
      fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n + 1, f => by
    let ⟨k1, g1, hg1⟩ := lift_fin1 D n (fun i => f i.succ)
    let f0 := f ⟨0, Nat.zero_lt_succ n⟩
    let k := D.join f0.idx k1
    have h0 : D.le f0.idx k := D.le_join_left f0.idx k1
    have h1 : D.le k1 k := D.le_join_right f0.idx k1
    let g : Fin (n + 1) → D.Carrier k
      | ⟨0, _⟩ => (D.trans h0).toFun f0.val
      | ⟨i + 1, hi⟩ => (D.trans h1).toFun (g1 ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
    refine ⟨k, g, ?_⟩
    intro r
    match r with
    | ⟨0, _⟩ => exact colimEqv_symm (colimEqv_trans_in D h0 f0.val)
    | ⟨i + 1, hi⟩ => exact colimEqv_map_in h1 (hg1 ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

lemma eq_fin1 (D : DirSystem) : (n : Nat) → (i : D.Idx) → (f g : Fin n → D.Carrier i) →
    (∀ r : Fin n, ColimEqv D (colimIn D i (f r)) (colimIn D i (g r))) →
    ∃ (k : D.Idx) (hik : D.le i k), ∀ r : Fin n, (D.trans hik).toFun (f r) = (D.trans hik).toFun (g r)
  | 0, i, _, _, _ => ⟨i, D.le_refl i, fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n + 1, i, f, g, h => by
    let ⟨k1, hik1, hk1⟩ := eq_fin1 D n i (fun j => f j.succ) (fun j => g j.succ)
      (fun j => h j.succ)
    let ⟨k2, hf2, hg2, heq2⟩ := h ⟨0, Nat.zero_lt_succ n⟩
    let k := D.join k1 k2
    have h1k : D.le k1 k := D.le_join_left k1 k2
    have h2k : D.le k2 k := D.le_join_right k1 k2
    refine ⟨k, D.le_trans hik1 h1k, ?_⟩
    intro r
    match r with
    | ⟨0, _⟩ =>
      calc
        (D.trans (D.le_trans hik1 h1k)).toFun (f ⟨0, Nat.zero_lt_succ n⟩)
          = (D.trans (D.le_trans hf2 h2k)).toFun (f ⟨0, Nat.zero_lt_succ n⟩) := rfl
        _ = (D.trans h2k).toFun ((D.trans hf2).toFun (f ⟨0, Nat.zero_lt_succ n⟩)) :=
          (D.trans_comp hf2 h2k _).symm
        _ = (D.trans h2k).toFun ((D.trans hg2).toFun (g ⟨0, Nat.zero_lt_succ n⟩)) :=
          congrArg _ heq2
        _ = (D.trans (D.le_trans hg2 h2k)).toFun (g ⟨0, Nat.zero_lt_succ n⟩) :=
          D.trans_comp hg2 h2k _
        _ = (D.trans (D.le_trans hik1 h1k)).toFun (g ⟨0, Nat.zero_lt_succ n⟩) := rfl
    | ⟨j + 1, hj⟩ =>
      have hj' : j < n := Nat.lt_of_succ_lt_succ hj
      calc
        (D.trans (D.le_trans hik1 h1k)).toFun (f ⟨j + 1, hj⟩)
          = (D.trans h1k).toFun ((D.trans hik1).toFun (f (Fin.succ ⟨j, hj'⟩))) :=
            (D.trans_comp hik1 h1k _).symm
        _ = (D.trans h1k).toFun ((D.trans hik1).toFun (g (Fin.succ ⟨j, hj'⟩))) :=
            congrArg _ (hk1 ⟨j, hj'⟩)
        _ = (D.trans (D.le_trans hik1 h1k)).toFun (g ⟨j + 1, hj⟩) :=
            D.trans_comp hik1 h1k _

lemma unit_descent (D : DirSystem) (u : ColimElem D)
    (hu : ∃ v : ColimElem D, ColimEqv D (colimMul D u v) (colimOne D)) :
    ∃ (k : D.Idx) (huk : D.le u.idx k) (vk : D.Carrier k),
      (D.ring k).mul ((D.trans huk).toFun u.val) vk = (D.ring k).one := by
  let ⟨v, k, huvk, h1k, heq⟩ := hu
  have huk : D.le u.idx k := D.le_trans (D.le_join_left u.idx v.idx) huvk
  have hvk : D.le v.idx k := D.le_trans (D.le_join_right u.idx v.idx) huvk
  refine ⟨k, huk, (D.trans hvk).toFun v.val, ?_⟩
  have hmul : (D.trans huvk).toFun ((colimMul D u v).val) =
      (D.ring k).mul ((D.trans huk).toFun u.val) ((D.trans hvk).toFun v.val) := by
    have huvk' : D.le (D.join u.idx v.idx) k := huvk
    change (D.trans huvk').toFun ((D.ring (D.join u.idx v.idx)).mul _ _) = _
    rw [(D.trans huvk').map_mul, D.trans_comp, D.trans_comp]
  have hone : (D.trans h1k).toFun (colimOne D).val = (D.ring k).one :=
    (D.trans h1k).map_one
  rw [← hmul, heq, hone]

lemma part1_proved : Part1ColimitRingAndUnits := by
  intro D
  refine ⟨colimEqv_refl D, @colimEqv_symm D, @colimEqv_trans D, ?_,
    lift_fin1 D, eq_fin1 D, unit_descent D⟩
  intro a1 a2 b1 b2 ha hb
  exact ⟨colimAdd_congr ha hb, colimMul_congr ha hb, colimNeg_congr ha⟩

/-! ### Layer 5: Multi-dimensional lifting and equation spreading -/

lemma lift_fin2 (D : DirSystem) : (n1 n2 : Nat) → (f : Fin n1 → Fin n2 → ColimElem D) →
    ∃ (k : D.Idx) (g : Fin n1 → Fin n2 → D.Carrier k),
      ∀ r s, ColimEqv D (colimIn D k (g r s)) (f r s)
  | 0, _, _ => ⟨D.i0, fun r => False.elim (Nat.not_lt_zero _ r.isLt),
      fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n1 + 1, n2, f => by
    let ⟨k1, g1, hg1⟩ := lift_fin1 D n2 (f ⟨0, Nat.zero_lt_succ n1⟩)
    let ⟨k2, g2, hg2⟩ := lift_fin2 D n1 n2 (fun i => f i.succ)
    let k := D.join k1 k2
    have h1 : D.le k1 k := D.le_join_left k1 k2
    have h2 : D.le k2 k := D.le_join_right k1 k2
    let g : Fin (n1 + 1) → Fin n2 → D.Carrier k
      | ⟨0, _⟩, s => (D.trans h1).toFun (g1 s)
      | ⟨i + 1, hi⟩, s => (D.trans h2).toFun (g2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ s)
    refine ⟨k, g, ?_⟩
    intro r s
    match r with
    | ⟨0, _⟩ => exact colimEqv_map_in h1 (hg1 s)
    | ⟨i + 1, hi⟩ => exact colimEqv_map_in h2 (hg2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ s)

lemma lift_fin3 (D : DirSystem) : (n1 n2 n3 : Nat) → (f : Fin n1 → Fin n2 → Fin n3 → ColimElem D) →
    ∃ (k : D.Idx) (g : Fin n1 → Fin n2 → Fin n3 → D.Carrier k),
      ∀ r s t, ColimEqv D (colimIn D k (g r s t)) (f r s t)
  | 0, _, _, _ => ⟨D.i0, fun r => False.elim (Nat.not_lt_zero _ r.isLt),
      fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n1 + 1, n2, n3, f => by
    let ⟨k1, g1, hg1⟩ := lift_fin2 D n2 n3 (f ⟨0, Nat.zero_lt_succ n1⟩)
    let ⟨k2, g2, hg2⟩ := lift_fin3 D n1 n2 n3 (fun i => f i.succ)
    let k := D.join k1 k2
    have h1 : D.le k1 k := D.le_join_left k1 k2
    have h2 : D.le k2 k := D.le_join_right k1 k2
    let g : Fin (n1 + 1) → Fin n2 → Fin n3 → D.Carrier k
      | ⟨0, _⟩, s, t => (D.trans h1).toFun (g1 s t)
      | ⟨i + 1, hi⟩, s, t => (D.trans h2).toFun (g2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ s t)
    refine ⟨k, g, ?_⟩
    intro r s t
    match r with
    | ⟨0, _⟩ => exact colimEqv_map_in h1 (hg1 s t)
    | ⟨i + 1, hi⟩ => exact colimEqv_map_in h2 (hg2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩ s t)

lemma eq_join_step {D : DirSystem} {i k1 k2 : D.Idx} (hik1 : D.le i k1) (hik2 : D.le i k2)
    {x y : D.Carrier i} (h : (D.trans hik2).toFun x = (D.trans hik2).toFun y) :
    (D.trans (D.le_trans hik1 (D.le_join_left k1 k2))).toFun x =
    (D.trans (D.le_trans hik1 (D.le_join_left k1 k2))).toFun y := by
  let h2k := D.le_join_right k1 k2
  calc
    (D.trans (D.le_trans hik1 (D.le_join_left k1 k2))).toFun x
      = (D.trans (D.le_trans hik2 h2k)).toFun x := rfl
    _ = (D.trans h2k).toFun ((D.trans hik2).toFun x) := (D.trans_comp hik2 h2k _).symm
    _ = (D.trans h2k).toFun ((D.trans hik2).toFun y) := congrArg _ h
    _ = (D.trans (D.le_trans hik2 h2k)).toFun y := D.trans_comp hik2 h2k _
    _ = (D.trans (D.le_trans hik1 (D.le_join_left k1 k2))).toFun y := rfl

lemma eq_fin2 (D : DirSystem) : (n1 n2 : Nat) → (i : D.Idx) →
    (f g : Fin n1 → Fin n2 → D.Carrier i) →
    (∀ r s, ColimEqv D (colimIn D i (f r s)) (colimIn D i (g r s))) →
    ∃ (k : D.Idx) (hik : D.le i k), ∀ r s, (D.trans hik).toFun (f r s) = (D.trans hik).toFun (g r s)
  | 0, _, i, _, _, _ => ⟨i, D.le_refl i, fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n1 + 1, n2, i, f, g, h => by
    let ⟨k1, hik1, hk1⟩ := eq_fin1 D n2 i (f ⟨0, Nat.zero_lt_succ n1⟩) (g ⟨0, Nat.zero_lt_succ n1⟩)
      (h ⟨0, Nat.zero_lt_succ n1⟩)
    let ⟨k2, hik2, hk2⟩ := eq_fin2 D n1 n2 i (fun j => f j.succ) (fun j => g j.succ)
      (fun j => h j.succ)
    let k := D.join k1 k2
    have h1k : D.le k1 k := D.le_join_left k1 k2
    refine ⟨k, D.le_trans hik1 h1k, ?_⟩
    intro r s
    match r with
    | ⟨0, _⟩ =>
      rw [← D.trans_comp hik1 h1k, hk1 s, D.trans_comp]
    | ⟨j + 1, hj⟩ =>
      exact eq_join_step hik1 hik2 (hk2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩ s)

lemma eq_fin3 (D : DirSystem) : (n1 n2 n3 : Nat) → (i : D.Idx) →
    (f g : Fin n1 → Fin n2 → Fin n3 → D.Carrier i) →
    (∀ r s t, ColimEqv D (colimIn D i (f r s t)) (colimIn D i (g r s t))) →
    ∃ (k : D.Idx) (hik : D.le i k),
      ∀ r s t, (D.trans hik).toFun (f r s t) = (D.trans hik).toFun (g r s t)
  | 0, _, _, i, _, _, _ => ⟨i, D.le_refl i, fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n1 + 1, n2, n3, i, f, g, h => by
    let ⟨k1, hik1, hk1⟩ := eq_fin2 D n2 n3 i (f ⟨0, Nat.zero_lt_succ n1⟩)
      (g ⟨0, Nat.zero_lt_succ n1⟩) (h ⟨0, Nat.zero_lt_succ n1⟩)
    let ⟨k2, hik2, hk2⟩ := eq_fin3 D n1 n2 n3 i (fun j => f j.succ) (fun j => g j.succ)
      (fun j => h j.succ)
    let k := D.join k1 k2
    have h1k : D.le k1 k := D.le_join_left k1 k2
    refine ⟨k, D.le_trans hik1 h1k, ?_⟩
    intro r s t
    match r with
    | ⟨0, _⟩ =>
      rw [← D.trans_comp hik1 h1k, hk1 s t, D.trans_comp]
    | ⟨j + 1, hj⟩ =>
      exact eq_join_step hik1 hik2 (hk2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩ s t)

lemma eq_fin4 (D : DirSystem) : (n1 n2 n3 n4 : Nat) → (i : D.Idx) →
    (f g : Fin n1 → Fin n2 → Fin n3 → Fin n4 → D.Carrier i) →
    (∀ r s t u, ColimEqv D (colimIn D i (f r s t u)) (colimIn D i (g r s t u))) →
    ∃ (k : D.Idx) (hik : D.le i k),
      ∀ r s t u, (D.trans hik).toFun (f r s t u) = (D.trans hik).toFun (g r s t u)
  | 0, _, _, _, i, _, _, _ => ⟨i, D.le_refl i, fun r => False.elim (Nat.not_lt_zero _ r.isLt)⟩
  | n1 + 1, n2, n3, n4, i, f, g, h => by
    let ⟨k1, hik1, hk1⟩ := eq_fin3 D n2 n3 n4 i (f ⟨0, Nat.zero_lt_succ n1⟩)
      (g ⟨0, Nat.zero_lt_succ n1⟩) (h ⟨0, Nat.zero_lt_succ n1⟩)
    let ⟨k2, hik2, hk2⟩ := eq_fin4 D n1 n2 n3 n4 i (fun j => f j.succ) (fun j => g j.succ)
      (fun j => h j.succ)
    let k := D.join k1 k2
    have h1k : D.le k1 k := D.le_join_left k1 k2
    refine ⟨k, D.le_trans hik1 h1k, ?_⟩
    intro r s t u
    match r with
    | ⟨0, _⟩ =>
      rw [← D.trans_comp hik1 h1k, hk1 s t u, D.trans_comp]
    | ⟨j + 1, hj⟩ =>
      exact eq_join_step hik1 hik2 (hk2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩ s t u)

/-! ### Layer 6: Part 2 - Finite free algebras, morphisms, and isomorphisms -/

lemma lift_FiniteFreeAlg (D : DirSystem) {d : Nat} (X : ColimFreeAlg D d) :
    ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d),
      (∀ a b c, ColimEqv D (colimIn D k (Xk.mult a b c)) (X.mult a b c)) ∧
      (∀ c, ColimEqv D (colimIn D k (Xk.unit c)) (X.unit c)) := by
  let ⟨km, m0, hm0⟩ := lift_fin3 D d d d X.mult
  let ⟨ku, u0, hu0⟩ := lift_fin1 D d X.unit
  let k0 := D.join km ku
  have hmk0 : D.le km k0 := D.le_join_left km ku
  have huk0 : D.le ku k0 := D.le_join_right km ku
  let mk0 : Fin d → Fin d → Fin d → D.Carrier k0 := fun a b c => (D.trans hmk0).toFun (m0 a b c)
  let uk0 : Fin d → D.Carrier k0 := fun c => (D.trans huk0).toFun (u0 c)
  have hmk0_eqv : ∀ a b c, ColimEqv D (colimIn D k0 (mk0 a b c)) (X.mult a b c) :=
    fun a b c => colimEqv_map_in hmk0 (hm0 a b c)
  have huk0_eqv : ∀ c, ColimEqv D (colimIn D k0 (uk0 c)) (X.unit c) :=
    fun c => colimEqv_map_in huk0 (hu0 c)
  have hcomm_eqv : ∀ a b c,
      ColimEqv D (colimIn D k0 (mk0 a b c)) (colimIn D k0 (mk0 b a c)) := fun a b c =>
    colimEqv_trans (hmk0_eqv a b c) (colimEqv_trans (X.comm a b c) (colimEqv_symm (hmk0_eqv b a c)))
  let ⟨k1, hk01, hcomm⟩ := eq_fin3 D d d d k0 mk0 (fun a b c => mk0 b a c) hcomm_eqv
  have hassoc_eqv : ∀ a b c e,
      ColimEqv D
        (colimIn D k0 (ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (mk0 a b x) (mk0 x c e))))
        (colimIn D k0 (ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (mk0 a x e) (mk0 b c x)))) :=
    fun a b c e => by
      have hl : ColimEqv D
          (colimIn D k0 (ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (mk0 a b x) (mk0 x c e))))
          (colimFinSum D (fun x => colimMul D (X.mult a b x) (X.mult x c e))) :=
        colimIn_finSum_eqv D k0 fun x =>
          colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hmk0_eqv a b x) (hmk0_eqv x c e))
      have hr : ColimEqv D
          (colimIn D k0 (ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (mk0 a x e) (mk0 b c x))))
          (colimFinSum D (fun x => colimMul D (X.mult a x e) (X.mult b c x))) :=
        colimIn_finSum_eqv D k0 fun x =>
          colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hmk0_eqv a x e) (hmk0_eqv b c x))
      exact colimEqv_trans hl (colimEqv_trans (X.assoc a b c e) (colimEqv_symm hr))
  let ⟨k2, hk02, hassoc⟩ := eq_fin4 D d d d d k0
    (fun a b c e => ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (mk0 a b x) (mk0 x c e)))
    (fun a b c e => ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (mk0 a x e) (mk0 b c x)))
    hassoc_eqv
  have hunit_eqv : ∀ a e,
      ColimEqv D
        (colimIn D k0 (ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (uk0 x) (mk0 x a e))))
        (colimIn D k0 (if a = e then (D.ring k0).one else (D.ring k0).zero)) :=
    fun a e => by
      have hl : ColimEqv D
          (colimIn D k0 (ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (uk0 x) (mk0 x a e))))
          (colimFinSum D (fun x => colimMul D (X.unit x) (X.mult x a e))) :=
        colimIn_finSum_eqv D k0 fun x =>
          colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (huk0_eqv x) (hmk0_eqv x a e))
      have hr : ColimEqv D
          (colimIn D k0 (if a = e then (D.ring k0).one else (D.ring k0).zero))
          (if a = e then colimOne D else colimZero D) := by
        split
        · exact colimIn_one D k0
        · exact colimIn_zero D k0
      exact colimEqv_trans hl (colimEqv_trans (X.unit_left a e) (colimEqv_symm hr))
  let ⟨k3, hk03, hunit⟩ := eq_fin2 D d d k0
    (fun a e => ringFinSum (D.ring k0) (fun x => (D.ring k0).mul (uk0 x) (mk0 x a e)))
    (fun a e => if a = e then (D.ring k0).one else (D.ring k0).zero)
    hunit_eqv
  let k := D.join k1 (D.join k2 k3)
  have h1k : D.le k1 k := D.le_join_left k1 (D.join k2 k3)
  have h2k : D.le k2 k := D.le_trans (D.le_join_left k2 k3) (D.le_join_right k1 (D.join k2 k3))
  have h3k : D.le k3 k := D.le_trans (D.le_join_right k2 k3) (D.le_join_right k1 (D.join k2 k3))
  have hk0k : D.le k0 k := D.le_trans hk01 h1k
  let Xk : FiniteFreeAlg (D.ring k) d :=
    { mult := fun a b c => (D.trans hk0k).toFun (mk0 a b c)
      unit := fun c => (D.trans hk0k).toFun (uk0 c)
      comm := fun a b c => by
        rw [← D.trans_comp hk01 h1k, hcomm a b c, D.trans_comp]
      assoc := fun a b c e => by
        have h := congrArg (D.trans h2k).toFun (hassoc a b c e)
        rw [D.trans_comp, D.trans_comp, RingHom_map_ringFinSum, RingHom_map_ringFinSum] at h
        simp only [RingHom.map_mul] at h
        exact h
      unit_left := fun a e => by
        have h := congrArg (D.trans h3k).toFun (hunit a e)
        rw [D.trans_comp, D.trans_comp, RingHom_map_ringFinSum] at h
        simp only [RingHom.map_mul] at h
        rw [h]
        split
        · exact (D.trans _).map_one
        · exact (D.trans _).map_zero }
  refine ⟨k, Xk, ?_, ?_⟩
  · intro a b c; exact colimEqv_map_in hk0k (hmk0_eqv a b c)
  · intro c; exact colimEqv_map_in hk0k (huk0_eqv c)

lemma spread_IsAlgHomMat (D : DirSystem) {d1 d2 : Nat} {k0 : D.Idx}
    (X0 : FiniteFreeAlg (D.ring k0) d1) (Y0 : FiniteFreeAlg (D.ring k0) d2)
    (M0 : Fin d2 → Fin d1 → D.Carrier k0)
    {X : ColimFreeAlg D d1} {Y : ColimFreeAlg D d2} {M : Fin d2 → Fin d1 → ColimElem D}
    (hXm : ∀ a b c, ColimEqv D (colimIn D k0 (X0.mult a b c)) (X.mult a b c))
    (hXu : ∀ c, ColimEqv D (colimIn D k0 (X0.unit c)) (X.unit c))
    (hYm : ∀ a b c, ColimEqv D (colimIn D k0 (Y0.mult a b c)) (Y.mult a b c))
    (hYu : ∀ c, ColimEqv D (colimIn D k0 (Y0.unit c)) (Y.unit c))
    (hM : ∀ r a, ColimEqv D (colimIn D k0 (M0 r a)) (M r a))
    (hHom : IsColimAlgHomMat X Y M) :
    ∃ (k : D.Idx) (hik : D.le k0 k),
      IsAlgHomMat (mapFiniteFreeAlg (D.trans hik) X0)
        (mapFiniteFreeAlg (D.trans hik) Y0) (fun r a => (D.trans hik).toFun (M0 r a)) := by
  have heq1 : ∀ r,
      ColimEqv D
        (colimIn D k0 (ringFinSum (D.ring k0) (fun a => (D.ring k0).mul (M0 r a) (X0.unit a))))
        (colimIn D k0 (Y0.unit r)) := fun r => by
    have hl := colimIn_finSum_eqv D k0 fun a =>
      colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hM r a) (hXu a))
    exact colimEqv_trans hl (colimEqv_trans (hHom.1 r) (colimEqv_symm (hYu r)))
  let ⟨k1, hk01, h1⟩ := eq_fin1 D d2 k0
    (fun r => ringFinSum (D.ring k0) (fun a => (D.ring k0).mul (M0 r a) (X0.unit a)))
    Y0.unit heq1
  have heq2 : ∀ a b r,
      ColimEqv D
        (colimIn D k0 (ringFinSum (D.ring k0) (fun c => (D.ring k0).mul (M0 r c) (X0.mult a b c))))
        (colimIn D k0 (ringFinSum (D.ring k0) (fun u => ringFinSum (D.ring k0) (fun v =>
          (D.ring k0).mul (Y0.mult u v r) ((D.ring k0).mul (M0 u a) (M0 v b)))))) := fun a b r => by
    have hl := colimIn_finSum_eqv D k0 fun c =>
      colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hM r c) (hXm a b c))
    have hr := colimIn_finSum_eqv D k0 fun u =>
      colimIn_finSum_eqv D k0 fun v =>
        colimEqv_trans (colimIn_mul D k0 _ _)
          (colimMul_congr (hYm u v r)
            (colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hM u a) (hM v b))))
    exact colimEqv_trans hl (colimEqv_trans (hHom.2 a b r) (colimEqv_symm hr))
  let ⟨k2, hk02, h2⟩ := eq_fin3 D d1 d1 d2 k0
    (fun a b r => ringFinSum (D.ring k0) (fun c => (D.ring k0).mul (M0 r c) (X0.mult a b c)))
    (fun a b r => ringFinSum (D.ring k0) (fun u => ringFinSum (D.ring k0) (fun v =>
      (D.ring k0).mul (Y0.mult u v r) ((D.ring k0).mul (M0 u a) (M0 v b)))))
    heq2
  let k := D.join k1 k2
  have h1k : D.le k1 k := D.le_join_left k1 k2
  have h2k : D.le k2 k := D.le_join_right k1 k2
  refine ⟨k, D.le_trans hk01 h1k, ?_⟩
  constructor
  · intro r
    have h := congrArg (D.trans h1k).toFun (h1 r)
    rw [D.trans_comp, D.trans_comp, RingHom_map_ringFinSum] at h
    simp only [mapFiniteFreeAlg, RingHom.map_mul] at h
    exact h
  · intro a b r
    have h := congrArg (D.trans h2k).toFun (h2 a b r)
    rw [D.trans_comp, D.trans_comp, RingHom_map_ringFinSum, RingHom_map_ringFinSum] at h
    simp only [mapFiniteFreeAlg, RingHom_map_ringFinSum, RingHom.map_mul] at h
    exact h

lemma spread_matMul_id (D : DirSystem) {d1 d2 : Nat} {k0 : D.Idx}
    (M0 : Fin d2 → Fin d1 → D.Carrier k0) (N0 : Fin d1 → Fin d2 → D.Carrier k0)
    {M : Fin d2 → Fin d1 → ColimElem D} {N : Fin d1 → Fin d2 → ColimElem D}
    (hM : ∀ r a, ColimEqv D (colimIn D k0 (M0 r a)) (M r a))
    (hN : ∀ r a, ColimEqv D (colimIn D k0 (N0 r a)) (N r a))
    (hId : ∀ r a, ColimEqv D (colimMatMul D M N r a) (if r = a then colimOne D else colimZero D)) :
    ∃ (k : D.Idx) (hik : D.le k0 k),
      ∀ r a, matMul (D.ring k) (fun x y => (D.trans hik).toFun (M0 x y))
        (fun x y => (D.trans hik).toFun (N0 x y)) r a = matId (D.ring k) d2 r a := by
  have heq : ∀ r a,
      ColimEqv D (colimIn D k0 (matMul (D.ring k0) M0 N0 r a))
        (colimIn D k0 (matId (D.ring k0) d2 r a)) := fun r a =>
    colimEqv_trans (colimIn_matMul D k0 hM hN r a)
      (colimEqv_trans (hId r a) (colimEqv_symm (colimIn_matId D k0 d2 r a)))
  let ⟨k, hik, hk⟩ := eq_fin2 D d2 d2 k0 (matMul (D.ring k0) M0 N0) (matId (D.ring k0) d2) heq
  refine ⟨k, hik, ?_⟩
  intro r a
  rw [← RingHom_map_matMul, hk r a, RingHom_map_matId]

lemma part2_proved : Part2FPAlgebrasAndIsos := by
  intro D
  refine ⟨fun d X => lift_FiniteFreeAlg D X, ?_, ?_, ?_⟩
  · intro d1 d2 X Y M hHom
    let ⟨kX, X0, hXm0, hXu0⟩ := lift_FiniteFreeAlg D X
    let ⟨kY, Y0, hYm0, hYu0⟩ := lift_FiniteFreeAlg D Y
    let ⟨kM, M0, hM0⟩ := lift_fin2 D d2 d1 M
    let k0 := D.join kX (D.join kY kM)
    have hXk0 : D.le kX k0 := D.le_join_left _ _
    have hYk0 : D.le kY k0 := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
    have hMk0 : D.le kM k0 := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
    let X1 := mapFiniteFreeAlg (D.trans hXk0) X0
    let Y1 := mapFiniteFreeAlg (D.trans hYk0) Y0
    let M1 : Fin d2 → Fin d1 → D.Carrier k0 := fun r a => (D.trans hMk0).toFun (M0 r a)
    have hXm1 : ∀ a b c, ColimEqv D (colimIn D k0 (X1.mult a b c)) (X.mult a b c) :=
      fun a b c => colimEqv_map_in hXk0 (hXm0 a b c)
    have hXu1 : ∀ c, ColimEqv D (colimIn D k0 (X1.unit c)) (X.unit c) :=
      fun c => colimEqv_map_in hXk0 (hXu0 c)
    have hYm1 : ∀ a b c, ColimEqv D (colimIn D k0 (Y1.mult a b c)) (Y.mult a b c) :=
      fun a b c => colimEqv_map_in hYk0 (hYm0 a b c)
    have hYu1 : ∀ c, ColimEqv D (colimIn D k0 (Y1.unit c)) (Y.unit c) :=
      fun c => colimEqv_map_in hYk0 (hYu0 c)
    have hM1 : ∀ r a, ColimEqv D (colimIn D k0 (M1 r a)) (M r a) :=
      fun r a => colimEqv_map_in hMk0 (hM0 r a)
    let ⟨k, hik, hHomk⟩ := spread_IsAlgHomMat D X1 Y1 M1 hXm1 hXu1 hYm1 hYu1 hM1 hHom
    refine ⟨k, mapFiniteFreeAlg (D.trans hik) X1, mapFiniteFreeAlg (D.trans hik) Y1,
      fun r a => (D.trans hik).toFun (M1 r a), hHomk, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c; exact colimEqv_map_in hik (hXm1 a b c)
    · intro c; exact colimEqv_map_in hik (hXu1 c)
    · intro a b c; exact colimEqv_map_in hik (hYm1 a b c)
    · intro c; exact colimEqv_map_in hik (hYu1 c)
    · intro r a; exact colimEqv_map_in hik (hM1 r a)
  · intro d1 d2 i M1 M2 h
    exact eq_fin2 D d2 d1 i M1 M2 h
  · intro d1 d2 X Y M N hIso
    let ⟨kX, X0, hXm0, hXu0⟩ := lift_FiniteFreeAlg D X
    let ⟨kY, Y0, hYm0, hYu0⟩ := lift_FiniteFreeAlg D Y
    let ⟨kM, M0, hM0⟩ := lift_fin2 D d2 d1 M
    let ⟨kN, N0, hN0⟩ := lift_fin2 D d1 d2 N
    let k0 := D.join (D.join kX kY) (D.join kM kN)
    have hXk0 : D.le kX k0 := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
    have hYk0 : D.le kY k0 := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
    have hMk0 : D.le kM k0 := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
    have hNk0 : D.le kN k0 := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
    let X1 := mapFiniteFreeAlg (D.trans hXk0) X0
    let Y1 := mapFiniteFreeAlg (D.trans hYk0) Y0
    let M1 : Fin d2 → Fin d1 → D.Carrier k0 := fun r a => (D.trans hMk0).toFun (M0 r a)
    let N1 : Fin d1 → Fin d2 → D.Carrier k0 := fun r a => (D.trans hNk0).toFun (N0 r a)
    have hXm1 : ∀ a b c, ColimEqv D (colimIn D k0 (X1.mult a b c)) (X.mult a b c) :=
      fun a b c => colimEqv_map_in hXk0 (hXm0 a b c)
    have hXu1 : ∀ c, ColimEqv D (colimIn D k0 (X1.unit c)) (X.unit c) :=
      fun c => colimEqv_map_in hXk0 (hXu0 c)
    have hYm1 : ∀ a b c, ColimEqv D (colimIn D k0 (Y1.mult a b c)) (Y.mult a b c) :=
      fun a b c => colimEqv_map_in hYk0 (hYm0 a b c)
    have hYu1 : ∀ c, ColimEqv D (colimIn D k0 (Y1.unit c)) (Y.unit c) :=
      fun c => colimEqv_map_in hYk0 (hYu0 c)
    have hM1 : ∀ r a, ColimEqv D (colimIn D k0 (M1 r a)) (M r a) :=
      fun r a => colimEqv_map_in hMk0 (hM0 r a)
    have hN1 : ∀ r a, ColimEqv D (colimIn D k0 (N1 r a)) (N r a) :=
      fun r a => colimEqv_map_in hNk0 (hN0 r a)
    let ⟨k1, hk01, hHomM⟩ := spread_IsAlgHomMat D X1 Y1 M1 hXm1 hXu1 hYm1 hYu1 hM1 hIso.1
    let ⟨k2, hk02, hHomN⟩ := spread_IsAlgHomMat D Y1 X1 N1 hYm1 hYu1 hXm1 hXu1 hN1 hIso.2.1
    let ⟨k3, hk03, hNM⟩ := spread_matMul_id D N1 M1 hN1 hM1 hIso.2.2.1
    let ⟨k4, hk04, hMN⟩ := spread_matMul_id D M1 N1 hM1 hN1 hIso.2.2.2
    let k := D.join (D.join k1 k2) (D.join k3 k4)
    have h1k : D.le k1 k := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
    have h2k : D.le k2 k := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
    have h3k : D.le k3 k := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
    have h4k : D.le k4 k := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
    have hk0k : D.le k0 k := D.le_trans hk01 h1k
    let Xk := mapFiniteFreeAlg (D.trans hk0k) X1
    let Yk := mapFiniteFreeAlg (D.trans hk0k) Y1
    let Mk : Fin d2 → Fin d1 → D.Carrier k := fun r a => (D.trans hk0k).toFun (M1 r a)
    let Nk : Fin d1 → Fin d2 → D.Carrier k := fun r a => (D.trans hk0k).toFun (N1 r a)
    have hHomMk : IsAlgHomMat Xk Yk Mk := by
      have h := map_IsAlgHomMat (D.trans h1k) hHomM
      rw [mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk01 h1k) X1,
          mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk01 h1k) Y1] at h
      simp only [D.trans_comp] at h
      exact h
    have hHomNk : IsAlgHomMat Yk Xk Nk := by
      have h := map_IsAlgHomMat (D.trans h2k) hHomN
      rw [mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk02 h2k) Y1,
          mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk02 h2k) X1] at h
      simp only [D.trans_comp] at h
      exact h
    have hNMk : ∀ r a, matMul (D.ring k) Nk Mk r a = matId (D.ring k) d1 r a := by
      intro r a
      have h := congrArg (D.trans h3k).toFun (hNM r a)
      rw [RingHom_map_matMul, RingHom_map_matId] at h
      simp only [D.trans_comp] at h
      exact h
    have hMNk : ∀ r a, matMul (D.ring k) Mk Nk r a = matId (D.ring k) d2 r a := by
      intro r a
      have h := congrArg (D.trans h4k).toFun (hMN r a)
      rw [RingHom_map_matMul, RingHom_map_matId] at h
      simp only [D.trans_comp] at h
      exact h
    refine ⟨k, Xk, Yk, Mk, Nk, ⟨hHomMk, hHomNk, hNMk, hMNk⟩, ?_, ?_⟩
    · intro r a; exact colimEqv_map_in hk0k (hM1 r a)
    · intro r a; exact colimEqv_map_in hk0k (hN1 r a)

/-! ### Layer 7: Part 3 - Finite group actions and G-equivariant isomorphisms -/

lemma spread_IsGroupAlgAction (D : DirSystem) {d g : Nat} (G : FiniteGroupData g) {k0 : D.Idx}
    (X0 : FiniteFreeAlg (D.ring k0) d) (act0 : Fin g → Fin d → Fin d → D.Carrier k0)
    {X : ColimFreeAlg D d} {act : Fin g → Fin d → Fin d → ColimElem D}
    (hXm : ∀ a b c, ColimEqv D (colimIn D k0 (X0.mult a b c)) (X.mult a b c))
    (hXu : ∀ c, ColimEqv D (colimIn D k0 (X0.unit c)) (X.unit c))
    (hAct0 : ∀ x r a, ColimEqv D (colimIn D k0 (act0 x r a)) (act x r a))
    (hAct : IsColimGroupAlgAction G X act) :
    ∃ (k : D.Idx) (hik : D.le k0 k),
      IsGroupAlgAction G (mapFiniteFreeAlg (D.trans hik) X0)
        (fun x r a => (D.trans hik).toFun (act0 x r a)) := by
  have heq1 : ∀ x r,
      ColimEqv D
        (colimIn D k0 (ringFinSum (D.ring k0) (fun a => (D.ring k0).mul (act0 x r a) (X0.unit a))))
        (colimIn D k0 (X0.unit r)) := fun x r => by
    have hl := colimIn_finSum_eqv D k0 fun a =>
      colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hAct0 x r a) (hXu a))
    exact colimEqv_trans hl (colimEqv_trans ((hAct.1 x).1 r) (colimEqv_symm (hXu r)))
  let ⟨k1, hk01, h1⟩ := eq_fin2 D g d k0
    (fun x r => ringFinSum (D.ring k0) (fun a => (D.ring k0).mul (act0 x r a) (X0.unit a)))
    (fun _ r => X0.unit r) heq1
  have heq2 : ∀ x a b r,
      ColimEqv D
        (colimIn D k0 (ringFinSum (D.ring k0) (fun c => (D.ring k0).mul (act0 x r c) (X0.mult a b c))))
        (colimIn D k0 (ringFinSum (D.ring k0) (fun u => ringFinSum (D.ring k0) (fun v =>
          (D.ring k0).mul (X0.mult u v r) ((D.ring k0).mul (act0 x u a) (act0 x v b)))))) :=
    fun x a b r => by
      have hl := colimIn_finSum_eqv D k0 fun c =>
        colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hAct0 x r c) (hXm a b c))
      have hr := colimIn_finSum_eqv D k0 fun u =>
        colimIn_finSum_eqv D k0 fun v =>
          colimEqv_trans (colimIn_mul D k0 _ _)
            (colimMul_congr (hXm u v r)
              (colimEqv_trans (colimIn_mul D k0 _ _) (colimMul_congr (hAct0 x u a) (hAct0 x v b))))
      exact colimEqv_trans hl (colimEqv_trans ((hAct.1 x).2 a b r) (colimEqv_symm hr))
  let ⟨k2, hk02, h2⟩ := eq_fin4 D g d d d k0
    (fun x a b r => ringFinSum (D.ring k0) (fun c => (D.ring k0).mul (act0 x r c) (X0.mult a b c)))
    (fun x a b r => ringFinSum (D.ring k0) (fun u => ringFinSum (D.ring k0) (fun v =>
      (D.ring k0).mul (X0.mult u v r) ((D.ring k0).mul (act0 x u a) (act0 x v b)))))
    heq2
  have heq3 : ∀ r a,
      ColimEqv D (colimIn D k0 (act0 G.e r a)) (colimIn D k0 (matId (D.ring k0) d r a)) :=
    fun r a =>
      colimEqv_trans (hAct0 G.e r a)
        (colimEqv_trans (hAct.2.1 r a) (colimEqv_symm (colimIn_matId D k0 d r a)))
  let ⟨k3, hk03, h3⟩ := eq_fin2 D d d k0 (act0 G.e) (matId (D.ring k0) d) heq3
  have heq4 : ∀ x y r a,
      ColimEqv D
        (colimIn D k0 (matMul (D.ring k0) (act0 x) (act0 y) r a))
        (colimIn D k0 (act0 (G.mul x y) r a)) := fun x y r a =>
    colimEqv_trans (colimIn_matMul D k0 (hAct0 x) (hAct0 y) r a)
      (colimEqv_trans (hAct.2.2 x y r a) (colimEqv_symm (hAct0 (G.mul x y) r a)))
  let ⟨k4, hk04, h4⟩ := eq_fin4 D g g d d k0
    (fun x y r a => matMul (D.ring k0) (act0 x) (act0 y) r a)
    (fun x y r a => act0 (G.mul x y) r a)
    heq4
  let k := D.join (D.join k1 k2) (D.join k3 k4)
  have h1k : D.le k1 k := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
  have h2k : D.le k2 k := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
  have h3k : D.le k3 k := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
  have h4k : D.le k4 k := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
  refine ⟨k, D.le_trans hk01 h1k, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · intro r
      have h := congrArg (D.trans h1k).toFun (h1 x r)
      rw [D.trans_comp, D.trans_comp, RingHom_map_ringFinSum] at h
      simp only [mapFiniteFreeAlg, RingHom.map_mul] at h
      exact h
    · intro a b r
      have h := congrArg (D.trans h2k).toFun (h2 x a b r)
      rw [D.trans_comp, D.trans_comp, RingHom_map_ringFinSum, RingHom_map_ringFinSum] at h
      simp only [mapFiniteFreeAlg, RingHom_map_ringFinSum, RingHom.map_mul] at h
      exact h
  · intro r a
    have h := congrArg (D.trans h3k).toFun (h3 r a)
    rw [D.trans_comp, D.trans_comp, RingHom_map_matId] at h
    exact h
  · intro x y r a
    have h := congrArg (D.trans h4k).toFun (h4 x y r a)
    rw [D.trans_comp, D.trans_comp, RingHom_map_matMul] at h
    exact h

lemma spread_IsEquivMat (D : DirSystem) {d1 d2 g : Nat} {k0 : D.Idx}
    (actX0 : Fin g → Fin d1 → Fin d1 → D.Carrier k0)
    (actY0 : Fin g → Fin d2 → Fin d2 → D.Carrier k0)
    (M0 : Fin d2 → Fin d1 → D.Carrier k0)
    {actX : Fin g → Fin d1 → Fin d1 → ColimElem D}
    {actY : Fin g → Fin d2 → Fin d2 → ColimElem D}
    {M : Fin d2 → Fin d1 → ColimElem D}
    (hActX : ∀ x r a, ColimEqv D (colimIn D k0 (actX0 x r a)) (actX x r a))
    (hActY : ∀ x r a, ColimEqv D (colimIn D k0 (actY0 x r a)) (actY x r a))
    (hM : ∀ r a, ColimEqv D (colimIn D k0 (M0 r a)) (M r a))
    (hEq : IsColimEquivMat D actX actY M) :
    ∃ (k : D.Idx) (hik : D.le k0 k),
      IsEquivMat (D.ring k)
        (fun x r a => (D.trans hik).toFun (actX0 x r a))
        (fun x r a => (D.trans hik).toFun (actY0 x r a))
        (fun r a => (D.trans hik).toFun (M0 r a)) := by
  have heq : ∀ x r a,
      ColimEqv D
        (colimIn D k0 (matMul (D.ring k0) M0 (actX0 x) r a))
        (colimIn D k0 (matMul (D.ring k0) (actY0 x) M0 r a)) := fun x r a =>
    colimEqv_trans (colimIn_matMul D k0 hM (hActX x) r a)
      (colimEqv_trans (hEq x r a) (colimEqv_symm (colimIn_matMul D k0 (hActY x) hM r a)))
  let ⟨k, hik, hk⟩ := eq_fin3 D g d2 d1 k0
    (fun x r a => matMul (D.ring k0) M0 (actX0 x) r a)
    (fun x r a => matMul (D.ring k0) (actY0 x) M0 r a)
    heq
  refine ⟨k, hik, ?_⟩
  intro x r a
  rw [← RingHom_map_matMul, hk x r a, RingHom_map_matMul]

lemma part3_proved : Part3GroupActionDescent := by
  intro D g G
  constructor
  · intro d X act hAct
    let ⟨kX, X0, hXm0, hXu0⟩ := lift_FiniteFreeAlg D X
    let ⟨kA, act0, hAct0⟩ := lift_fin3 D g d d act
    let k0 := D.join kX kA
    have hXk0 : D.le kX k0 := D.le_join_left kX kA
    have hAk0 : D.le kA k0 := D.le_join_right kX kA
    let X1 := mapFiniteFreeAlg (D.trans hXk0) X0
    let act1 : Fin g → Fin d → Fin d → D.Carrier k0 := fun x r a => (D.trans hAk0).toFun (act0 x r a)
    have hXm1 : ∀ a b c, ColimEqv D (colimIn D k0 (X1.mult a b c)) (X.mult a b c) :=
      fun a b c => colimEqv_map_in hXk0 (hXm0 a b c)
    have hXu1 : ∀ c, ColimEqv D (colimIn D k0 (X1.unit c)) (X.unit c) :=
      fun c => colimEqv_map_in hXk0 (hXu0 c)
    have hAct1 : ∀ x r a, ColimEqv D (colimIn D k0 (act1 x r a)) (act x r a) :=
      fun x r a => colimEqv_map_in hAk0 (hAct0 x r a)
    let ⟨k, hik, hActk⟩ := spread_IsGroupAlgAction D G X1 act1 hXm1 hXu1 hAct1 hAct
    refine ⟨k, mapFiniteFreeAlg (D.trans hik) X1,
      fun x r a => (D.trans hik).toFun (act1 x r a), hActk, ?_, ?_, ?_⟩
    · intro a b c; exact colimEqv_map_in hik (hXm1 a b c)
    · intro c; exact colimEqv_map_in hik (hXu1 c)
    · intro x r a; exact colimEqv_map_in hik (hAct1 x r a)
  · intro d1 d2 X Y actX actY M N hActX hActY hIso hEq
    let ⟨kX, X0, hXm0, hXu0⟩ := lift_FiniteFreeAlg D X
    let ⟨kY, Y0, hYm0, hYu0⟩ := lift_FiniteFreeAlg D Y
    let ⟨kAX, actX0, hAX0⟩ := lift_fin3 D g d1 d1 actX
    let ⟨kAY, actY0, hAY0⟩ := lift_fin3 D g d2 d2 actY
    let ⟨kM, M0, hM0⟩ := lift_fin2 D d2 d1 M
    let ⟨kN, N0, hN0⟩ := lift_fin2 D d1 d2 N
    let k0 := D.join (D.join kX kY) (D.join (D.join kAX kAY) (D.join kM kN))
    have hXk0 : D.le kX k0 := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
    have hYk0 : D.le kY k0 := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
    have hAXk0 : D.le kAX k0 :=
      D.le_trans (D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)) (D.le_join_right _ _)
    have hAYk0 : D.le kAY k0 :=
      D.le_trans (D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)) (D.le_join_right _ _)
    have hMk0 : D.le kM k0 :=
      D.le_trans (D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)) (D.le_join_right _ _)
    have hNk0 : D.le kN k0 :=
      D.le_trans (D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)) (D.le_join_right _ _)
    let X1 := mapFiniteFreeAlg (D.trans hXk0) X0
    let Y1 := mapFiniteFreeAlg (D.trans hYk0) Y0
    let actX1 : Fin g → Fin d1 → Fin d1 → D.Carrier k0 := fun x r a => (D.trans hAXk0).toFun (actX0 x r a)
    let actY1 : Fin g → Fin d2 → Fin d2 → D.Carrier k0 := fun x r a => (D.trans hAYk0).toFun (actY0 x r a)
    let M1 : Fin d2 → Fin d1 → D.Carrier k0 := fun r a => (D.trans hMk0).toFun (M0 r a)
    let N1 : Fin d1 → Fin d2 → D.Carrier k0 := fun r a => (D.trans hNk0).toFun (N0 r a)
    have hXm1 : ∀ a b c, ColimEqv D (colimIn D k0 (X1.mult a b c)) (X.mult a b c) :=
      fun a b c => colimEqv_map_in hXk0 (hXm0 a b c)
    have hXu1 : ∀ c, ColimEqv D (colimIn D k0 (X1.unit c)) (X.unit c) :=
      fun c => colimEqv_map_in hXk0 (hXu0 c)
    have hYm1 : ∀ a b c, ColimEqv D (colimIn D k0 (Y1.mult a b c)) (Y.mult a b c) :=
      fun a b c => colimEqv_map_in hYk0 (hYm0 a b c)
    have hYu1 : ∀ c, ColimEqv D (colimIn D k0 (Y1.unit c)) (Y.unit c) :=
      fun c => colimEqv_map_in hYk0 (hYu0 c)
    have hAX1 : ∀ x r a, ColimEqv D (colimIn D k0 (actX1 x r a)) (actX x r a) :=
      fun x r a => colimEqv_map_in hAXk0 (hAX0 x r a)
    have hAY1 : ∀ x r a, ColimEqv D (colimIn D k0 (actY1 x r a)) (actY x r a) :=
      fun x r a => colimEqv_map_in hAYk0 (hAY0 x r a)
    have hM1 : ∀ r a, ColimEqv D (colimIn D k0 (M1 r a)) (M r a) :=
      fun r a => colimEqv_map_in hMk0 (hM0 r a)
    have hN1 : ∀ r a, ColimEqv D (colimIn D k0 (N1 r a)) (N r a) :=
      fun r a => colimEqv_map_in hNk0 (hN0 r a)
    let ⟨k1, hk01, hActXk⟩ := spread_IsGroupAlgAction D G X1 actX1 hXm1 hXu1 hAX1 hActX
    let ⟨k2, hk02, hActYk⟩ := spread_IsGroupAlgAction D G Y1 actY1 hYm1 hYu1 hAY1 hActY
    let ⟨k3, hk03, hHomM⟩ := spread_IsAlgHomMat D X1 Y1 M1 hXm1 hXu1 hYm1 hYu1 hM1 hIso.1
    let ⟨k4, hk04, hHomN⟩ := spread_IsAlgHomMat D Y1 X1 N1 hYm1 hYu1 hXm1 hXu1 hN1 hIso.2.1
    let ⟨k5, hk05, hNM⟩ := spread_matMul_id D N1 M1 hN1 hM1 hIso.2.2.1
    let ⟨k6, hk06, hMN⟩ := spread_matMul_id D M1 N1 hM1 hN1 hIso.2.2.2
    let ⟨k7, hk07, hEqk⟩ := spread_IsEquivMat D actX1 actY1 M1 hAX1 hAY1 hM1 hEq
    let k := D.join (D.join (D.join k1 k2) (D.join k3 k4)) (D.join (D.join k5 k6) k7)
    have h1k : D.le k1 k :=
      D.le_trans (D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)) (D.le_join_left _ _)
    have h2k : D.le k2 k :=
      D.le_trans (D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)) (D.le_join_left _ _)
    have h3k : D.le k3 k :=
      D.le_trans (D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)) (D.le_join_left _ _)
    have h4k : D.le k4 k :=
      D.le_trans (D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)) (D.le_join_left _ _)
    have h5k : D.le k5 k :=
      D.le_trans (D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)) (D.le_join_right _ _)
    have h6k : D.le k6 k :=
      D.le_trans (D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)) (D.le_join_right _ _)
    have h7k : D.le k7 k :=
      D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
    have hk0k : D.le k0 k := D.le_trans hk01 h1k
    let Xk := mapFiniteFreeAlg (D.trans hk0k) X1
    let Yk := mapFiniteFreeAlg (D.trans hk0k) Y1
    let actXk : Fin g → Fin d1 → Fin d1 → D.Carrier k := fun x r a => (D.trans hk0k).toFun (actX1 x r a)
    let actYk : Fin g → Fin d2 → Fin d2 → D.Carrier k := fun x r a => (D.trans hk0k).toFun (actY1 x r a)
    let Mk : Fin d2 → Fin d1 → D.Carrier k := fun r a => (D.trans hk0k).toFun (M1 r a)
    let Nk : Fin d1 → Fin d2 → D.Carrier k := fun r a => (D.trans hk0k).toFun (N1 r a)
    refine ⟨k, Xk, Yk, actXk, actYk, Mk, Nk, ?_, ?_, ?_, ?_, ?_⟩
    · have h := map_IsGroupAlgAction (D.trans h1k) hActXk
      rw [mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk01 h1k) X1] at h
      simp only [D.trans_comp] at h
      exact h
    · have h := map_IsGroupAlgAction (D.trans h2k) hActYk
      rw [mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk02 h2k) Y1] at h
      simp only [D.trans_comp] at h
      exact h
    · refine ⟨?_, ?_, ?_, ?_⟩
      · have h := map_IsAlgHomMat (D.trans h3k) hHomM
        rw [mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk03 h3k) X1,
            mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk03 h3k) Y1] at h
        simp only [D.trans_comp] at h
        exact h
      · have h := map_IsAlgHomMat (D.trans h4k) hHomN
        rw [mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk04 h4k) Y1,
            mapFiniteFreeAlg_comp _ _ _ (D.trans_comp hk04 h4k) X1] at h
        simp only [D.trans_comp] at h
        exact h
      · intro r a
        have h := congrArg (D.trans h5k).toFun (hNM r a)
        rw [RingHom_map_matMul, RingHom_map_matId] at h
        simp only [D.trans_comp] at h
        exact h
      · intro r a
        have h := congrArg (D.trans h6k).toFun (hMN r a)
        rw [RingHom_map_matMul, RingHom_map_matId] at h
        simp only [D.trans_comp] at h
        exact h
    · have h := map_IsEquivMat (D.trans h7k) hEqk
      simp only [D.trans_comp] at h
      exact h
    · intro r a; exact colimEqv_map_in hk0k (hM1 r a)

/-! ### Layer 8: Part 4 - Standard Etale presentation descent -/

def ListEqv (D : DirSystem) (k : D.Idx) : List (D.Carrier k) → List (ColimElem D) → Prop
  | [], [] => True
  | x :: xs, y :: ys => ColimEqv D (colimIn D k x) y ∧ ListEqv D k xs ys
  | _, _ => False

lemma ListEqv_map (D : DirSystem) {k1 k2 : D.Idx} (h : D.le k1 k2) :
    {xs : List (D.Carrier k1)} → {ys : List (ColimElem D)} →
    ListEqv D k1 xs ys → ListEqv D k2 (xs.map (D.trans h).toFun) ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hx, hxs⟩ => ⟨colimEqv_map_in h hx, ListEqv_map D h hxs⟩

lemma lift_list (D : DirSystem) : (l : List (ColimElem D)) →
    ∃ (k : D.Idx) (lk : List (D.Carrier k)), ListEqv D k lk l
  | [] => ⟨D.i0, [], trivial⟩
  | a :: l => by
    let ⟨k1, lk1, hl1⟩ := lift_list D l
    let k := D.join a.idx k1
    have ha : D.le a.idx k := D.le_join_left a.idx k1
    have hk1 : D.le k1 k := D.le_join_right a.idx k1
    exact ⟨k, (D.trans ha).toFun a.val :: lk1.map (D.trans hk1).toFun,
      ⟨colimEqv_symm (colimEqv_trans_in D ha a.val), ListEqv_map D hk1 hl1⟩⟩

lemma ListEqv_polyAdd (D : DirSystem) (k : D.Idx) :
    {p1 q1 : List (D.Carrier k)} → {p2 q2 : List (ColimElem D)} →
    ListEqv D k p1 p2 → ListEqv D k q1 q2 →
    ListEqv D k (polyAdd (D.ring k) p1 q1) (colimPolyAdd D p2 q2)
  | [], _, [], _, _, hq => hq
  | _ :: _, [], _ :: _, [], hp, _ => hp
  | a1 :: _p1, b1 :: _q1, _a2 :: _p2, _b2 :: _q2, ⟨ha, hp⟩, ⟨hb, hq⟩ =>
    ⟨colimEqv_trans (colimIn_add D k a1 b1) (colimAdd_congr ha hb),
      ListEqv_polyAdd D k hp hq⟩

lemma ListEqv_polyScale (D : DirSystem) (k : D.Idx) {c1 : D.Carrier k} {c2 : ColimElem D}
    (hc : ColimEqv D (colimIn D k c1) c2) :
    {p1 : List (D.Carrier k)} → {p2 : List (ColimElem D)} →
    ListEqv D k p1 p2 → ListEqv D k (polyScale (D.ring k) c1 p1) (colimPolyScale D c2 p2)
  | [], [], _ => trivial
  | a1 :: _p1, _a2 :: _p2, ⟨ha, hp⟩ =>
    ⟨colimEqv_trans (colimIn_mul D k c1 a1) (colimMul_congr hc ha),
      ListEqv_polyScale D k hc hp⟩

lemma ListEqv_polyMul (D : DirSystem) (k : D.Idx) :
    {p1 q1 : List (D.Carrier k)} → {p2 q2 : List (ColimElem D)} →
    ListEqv D k p1 p2 → ListEqv D k q1 q2 →
    ListEqv D k (polyMul (D.ring k) p1 q1) (colimPolyMul D p2 q2)
  | [], _, [], _, _, _ => trivial
  | a1 :: _p1, _q1, _a2 :: _p2, _q2, ⟨ha, hp⟩, hq =>
    ListEqv_polyAdd D k (ListEqv_polyScale D k ha hq)
      ⟨colimIn_zero D k, ListEqv_polyMul D k hp hq⟩

lemma ListEqv_polyPow (D : DirSystem) (k : D.Idx) {p1 : List (D.Carrier k)} {p2 : List (ColimElem D)}
    (hp : ListEqv D k p1 p2) : (r : Nat) →
    ListEqv D k (polyPow (D.ring k) p1 r) (colimPolyPow D p2 r)
  | 0 => ⟨colimIn_one D k, trivial⟩
  | r + 1 => ListEqv_polyMul D k hp (ListEqv_polyPow D k hp r)

lemma ListEqv_polyDerivAux (D : DirSystem) (k : D.Idx) :
    (m : Nat) → {p1 : List (D.Carrier k)} → {p2 : List (ColimElem D)} →
    ListEqv D k p1 p2 →
    ListEqv D k (polyDerivAux (D.ring k) m p1) (colimPolyDerivAux D m p2)
  | _, [], [], _ => trivial
  | m, a1 :: _p1, _a2 :: _p2, ⟨ha, hp⟩ =>
    ⟨colimEqv_trans (colimIn_mul D k (ringOfNat (D.ring k) m) a1)
      (colimMul_congr (colimIn_ofNat D k m) ha),
      ListEqv_polyDerivAux D k (m + 1) hp⟩

lemma ListEqv_polyDeriv (D : DirSystem) (k : D.Idx) :
    {p1 : List (D.Carrier k)} → {p2 : List (ColimElem D)} →
    ListEqv D k p1 p2 →
    ListEqv D k (polyDeriv (D.ring k) p1) (colimPolyDeriv D p2)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨_, hp⟩ => ListEqv_polyDerivAux D k 1 hp

lemma ListEqv_polyCoeff (D : DirSystem) (k : D.Idx) :
    {p1 : List (D.Carrier k)} → {p2 : List (ColimElem D)} →
    ListEqv D k p1 p2 → (n : Nat) →
    ColimEqv D (colimIn D k (polyCoeff (D.ring k) p1 n)) (colimPolyCoeff D p2 n)
  | [], [], _, _ => colimIn_zero D k
  | _ :: _, _ :: _, ⟨ha, _⟩, 0 => ha
  | _ :: _, _ :: _, ⟨_, hp⟩, n + 1 => ListEqv_polyCoeff D k hp n

lemma colimInPoly_coeff (D : DirSystem) (k : D.Idx) :
    (p : List (D.Carrier k)) → (n : Nat) →
    ColimEqv D (colimPolyCoeff D (colimInPoly D k p) n)
      (colimIn D k (polyCoeff (D.ring k) p n))
  | [], _ => colimEqv_symm (colimIn_zero D k)
  | c :: _, 0 => colimEqv_refl D (colimIn D k c)
  | _ :: cs, n + 1 => colimInPoly_coeff D k cs n

lemma ListEqv_to_ColimPolyEqv (D : DirSystem) (k : D.Idx)
    {p1 : List (D.Carrier k)} {p2 : List (ColimElem D)} (h : ListEqv D k p1 p2) :
    ColimPolyEqv D (colimInPoly D k p1) p2 := fun n =>
  colimEqv_trans (colimInPoly_coeff D k p1 n) (ListEqv_polyCoeff D k h n)

lemma part4_proved : Part4StandardEtaleDescent := by
  intro D f g h q r hEt
  let ⟨kf, fk0, hf0⟩ := lift_list D f
  let ⟨kg, gk0, hg0⟩ := lift_list D g
  let ⟨kh, hk0, hh0⟩ := lift_list D h
  let ⟨kq, qk0, hq0⟩ := lift_list D q
  let k0 := D.join (D.join kf kg) (D.join kh kq)
  have hfk0 : D.le kf k0 := D.le_trans (D.le_join_left _ _) (D.le_join_left _ _)
  have hgk0 : D.le kg k0 := D.le_trans (D.le_join_right _ _) (D.le_join_left _ _)
  have hhk0 : D.le kh k0 := D.le_trans (D.le_join_left _ _) (D.le_join_right _ _)
  have hqk0 : D.le kq k0 := D.le_trans (D.le_join_right _ _) (D.le_join_right _ _)
  let fk1 := fk0.map (D.trans hfk0).toFun
  let gk1 := gk0.map (D.trans hgk0).toFun
  let hk1 := hk0.map (D.trans hhk0).toFun
  let qk1 := qk0.map (D.trans hqk0).toFun
  have hf1 : ListEqv D k0 fk1 f := ListEqv_map D hfk0 hf0
  have hg1 : ListEqv D k0 gk1 g := ListEqv_map D hgk0 hg0
  have hh1 : ListEqv D k0 hk1 h := ListEqv_map D hhk0 hh0
  have hq1 : ListEqv D k0 qk1 q := ListEqv_map D hqk0 hq0
  let lhs1 := polyAdd (D.ring k0) (polyMul (D.ring k0) (polyDeriv (D.ring k0) fk1) hk1)
    (polyMul (D.ring k0) fk1 qk1)
  let rhs1 := polyPow (D.ring k0) gk1 r
  have hlhs : ListEqv D k0 lhs1
      (colimPolyAdd D (colimPolyMul D (colimPolyDeriv D f) h) (colimPolyMul D f q)) :=
    ListEqv_polyAdd D k0
      (ListEqv_polyMul D k0 (ListEqv_polyDeriv D k0 hf1) hh1)
      (ListEqv_polyMul D k0 hf1 hq1)
  have hrhs : ListEqv D k0 rhs1 (colimPolyPow D g r) :=
    ListEqv_polyPow D k0 hg1 r
  let N := Nat.max lhs1.length rhs1.length
  have heq : ∀ n : Fin N,
      ColimEqv D (colimIn D k0 (polyCoeff (D.ring k0) lhs1 n.val))
        (colimIn D k0 (polyCoeff (D.ring k0) rhs1 n.val)) := fun n =>
    colimEqv_trans (ListEqv_polyCoeff D k0 hlhs n.val)
      (colimEqv_trans (hEt n.val) (colimEqv_symm (ListEqv_polyCoeff D k0 hrhs n.val)))
  let ⟨k, hik, hcoeff⟩ := eq_fin1 D N k0
    (fun n => polyCoeff (D.ring k0) lhs1 n.val)
    (fun n => polyCoeff (D.ring k0) rhs1 n.val)
    heq
  let phi := D.trans hik
  let fk := fk1.map phi.toFun
  let gk := gk1.map phi.toFun
  let hk := hk1.map phi.toFun
  let qk := qk1.map phi.toFun
  have hEt_k : IsStandardEtale (D.ring k) fk gk hk qk r := by
    intro n
    have hL : polyAdd (D.ring k) (polyMul (D.ring k) (polyDeriv (D.ring k) fk) hk)
        (polyMul (D.ring k) fk qk) = lhs1.map phi.toFun := by
      simp only [fk, hk, qk, lhs1, polyDeriv_map, polyMul_map, polyAdd_map]
    have hR : polyPow (D.ring k) gk r = rhs1.map phi.toFun := by
      simp only [gk, rhs1, polyPow_map]
    rw [hL, hR, polyCoeff_map, polyCoeff_map]
    by_cases hn : n < N
    · exact hcoeff ⟨n, hn⟩
    · have hge : N ≤ n := Nat.le_of_not_lt hn
      have h1 : lhs1.length ≤ n := Nat.le_trans (Nat.le_max_left _ _) hge
      have h2 : rhs1.length ≤ n := Nat.le_trans (Nat.le_max_right _ _) hge
      rw [polyCoeff_eq_zero_of_length_le (D.ring k0) lhs1 h1,
          polyCoeff_eq_zero_of_length_le (D.ring k0) rhs1 h2]
  refine ⟨k, fk, gk, hk, qk, hEt_k, ?_, ?_, ?_, ?_⟩
  · exact ListEqv_to_ColimPolyEqv D k (ListEqv_map D hik hf1)
  · exact ListEqv_to_ColimPolyEqv D k (ListEqv_map D hik hg1)
  · exact ListEqv_to_ColimPolyEqv D k (ListEqv_map D hik hh1)
  · exact ListEqv_to_ColimPolyEqv D k (ListEqv_map D hik hq1)

end OMA.P_mo_259423

theorem OMA.solution : type_of% @OMA.S_mo_259423.main :=
  ⟨OMA.P_mo_259423.part1_proved, OMA.P_mo_259423.part2_proved,
   OMA.P_mo_259423.part3_proved, OMA.P_mo_259423.part4_proved⟩
