import OMAStatements.S_mo_326029

open OMA.S_mo_326029

namespace OMA.P_mo_326029

/-! ### Basic simplicial and pi0 helpers -/

lemma ssetHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f with | mk tf nf =>
    cases g with | mk tg ng =>
      have hfn : tf = tg := by
        funext n x
        exact h n x
      subst hfn
      rfl

lemma monoMap_ext {m n : Nat} {f g : MonoMap m n}
    (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f with | mk tf mf =>
    cases g with | mk tg mg =>
      have hfn : tf = tg := by
        funext i
        exact Fin.ext (h i)
      subst hfn
      rfl

lemma nerveSimplex_ext {P : Poset} {n : Nat} {a b : NerveSimplex P n}
    (h : ∀ i, a.vertex i = b.vertex i) : a = b := by
  cases a with | mk va ma =>
    cases b with | mk vb mb =>
      have hfn : va = vb := by
        funext i
        exact h i
      subst hfn
      rfl

lemma limSimplex_ext {F : InvTower} {k : Nat} {a b : LimSimplex F k}
    (h : ∀ n, a.val n = b.val n) : a = b := by
  cases a with | mk va ca =>
    cases b with | mk vb cb =>
      have hfn : va = vb := by
        funext n
        exact h n
      subst hfn
      rfl

def ssetIsoRefl (X : SSet) : SSetIso X X where
  toHom := ssetId X
  invHom := ssetId X
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

lemma pi0Map_id (X : SSet) (c : Pi0 X) : pi0Map (ssetId X) c = c := by
  induction c using Quot.ind with
  | _ x => rfl

lemma pi0Map_comp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) (c : Pi0 X) :
    pi0Map (ssetComp g f) c = pi0Map g (pi0Map f c) := by
  induction c using Quot.ind with
  | _ x => rfl

lemma pi0Bijection_of_inv {X Y : SSet} (f : SSetHom X Y) (g : Pi0 Y → Pi0 X)
    (hl : ∀ a : Pi0 X, g (pi0Map f a) = a)
    (hr : ∀ b : Pi0 Y, pi0Map f (g b) = b) : IsPi0Bijection f := by
  constructor
  · intro a b hab
    rw [← hl a, ← hl b, hab]
  · intro y
    exact ⟨g y, hr y⟩

lemma pi0Bijection_of_iso {X Y : SSet} (e : SSetIso X Y) : IsPi0Bijection e.toHom := by
  refine pi0Bijection_of_inv e.toHom (pi0Map e.invHom) ?_ ?_
  · intro a
    induction a using Quot.ind with
    | _ x =>
      change Quot.mk (EdgeRel X) (e.invHom.toFun 0 (e.toHom.toFun 0 x)) = Quot.mk (EdgeRel X) x
      rw [e.left_inv 0 x]
  · intro b
    induction b using Quot.ind with
    | _ y =>
      change Quot.mk (EdgeRel Y) (e.toHom.toFun 0 (e.invHom.toFun 0 y)) = Quot.mk (EdgeRel Y) y
      rw [e.right_inv 0 y]

lemma pi0Bijection_cancel_left {X Y Z : SSet} {f : SSetHom X Y} {g : SSetHom Y Z}
    (hg : IsPi0Bijection g) (hgf : IsPi0Bijection (ssetComp g f)) : IsPi0Bijection f := by
  constructor
  · intro a b hab
    apply hgf.1 a b
    rw [pi0Map_comp, pi0Map_comp, hab]
  · intro y
    rcases hgf.2 (pi0Map g y) with ⟨x, hx⟩
    rw [pi0Map_comp] at hx
    exact ⟨x, hg.1 _ _ hx⟩

/-! ### Part 2: pi0-invariance of Ex^inf -/

def sd0Pt : NonemptySubset 0 where
  mem := fun _ => true
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

lemma nonemptySubset0_eq (s : NonemptySubset 0) : s = sd0Pt := by
  cases s with | mk sm sne =>
    have hmem : sm = fun _ => true := by
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      rcases sne with ⟨j, hj⟩
      have hji : j = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hji
      exact hj
    subst hmem
    rfl

def sd0Simplex (k : Nat) : (Sd 0).obj k where
  vertex := fun _ => sd0Pt
  mono := fun _ _ h => h

lemma sd0_simplex_eq {k : Nat} (s : (Sd 0).obj k) : s = sd0Simplex k := by
  apply nerveSimplex_ext
  intro i
  exact nonemptySubset0_eq (s.vertex i)

def exProj0 (X : SSet) : (Ex X).obj 0 → X.obj 0 :=
  fun φ => φ.toFun 0 (sd0Simplex 0)

lemma monoMap_id0 (f : MonoMap 0 0) : f = monoId 0 :=
  monoMap_ext fun i => by dsimp [monoId]; omega

lemma monoMap_toZero (k : Nat) (f : MonoMap k 0) : f = toZeroMono k :=
  monoMap_ext fun i => by dsimp [toZeroMono]; omega

lemma exProj0_exUnit (X : SSet) (x : X.obj 0) :
    exProj0 X ((exUnit X).toFun 0 x) = x :=
  (congrArg (fun f => X.map f x) (monoMap_id0 _)).trans (X.map_id 0 x)

lemma exUnit_exProj0 (X : SSet) (φ : (Ex X).obj 0) :
    (exUnit X).toFun 0 (exProj0 X φ) = φ := by
  apply ssetHom_ext
  intro k s
  dsimp [exUnit, exProj0]
  have hs : s = (Sd 0).map (toZeroMono k) (sd0Simplex 0) := by
    apply nerveSimplex_ext
    intro i
    exact nonemptySubset0_eq (s.vertex i)
  refine (congrArg (fun f => X.map f (φ.toFun 0 (sd0Simplex 0))) (monoMap_toZero k _)).trans ?_
  exact (φ.naturality (toZeroMono k) (sd0Simplex 0)).symm.trans (congrArg (φ.toFun k) hs.symm)

def sub0 : NonemptySubset 1 where
  mem := fun i => decide (i.val = 0)
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

def sub1 : NonemptySubset 1 where
  mem := fun i => decide (i.val = 1)
  nonempty := ⟨⟨1, by decide⟩, rfl⟩

def sub01 : NonemptySubset 1 where
  mem := fun _ => true
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

def sd1Edge0 : (Sd 1).obj 1 where
  vertex := fun i => if i.val = 0 then sub0 else sub01
  mono := by
    intro a b hab i hi
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
      simp only [ha, hb, ↓reduceIte] at hi ⊢
    · exact hi
    · rfl
    · exfalso; omega
    · exact hi

def sd1Edge1 : (Sd 1).obj 1 where
  vertex := fun i => if i.val = 0 then sub1 else sub01
  mono := by
    intro a b hab i hi
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
      simp only [ha, hb, ↓reduceIte] at hi ⊢
    · exact hi
    · rfl
    · exfalso; omega
    · exact hi

lemma sdMap_face1_sd0 :
    (SdMap (faceMono ⟨1, by decide⟩)).toFun 0 (sd0Simplex 0) =
      ({ vertex := fun _ => sub0, mono := fun _ _ h => h } : (Sd 1).obj 0) := by
  apply nerveSimplex_ext
  intro i
  apply (SdPoset 1).le_antisymm
  · intro j hj
    dsimp [SdMap, nerveMap, sdPosetMap, sd0Simplex, sd0Pt] at hj
    rcases (finAny _).property.mp hj with ⟨a, ha⟩
    rw [Bool.true_and] at ha
    have hfa := of_decide_eq_true ha
    dsimp [faceMono] at hfa
    have ha_fin : a = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst ha_fin
    dsimp [sub0]
    have hj0 : j.val = 0 := by
      have : (⟨0, by decide⟩ : Fin 2) = j := by simpa using hfa
      exact congrArg Fin.val this.symm
    simp [hj0]
  · intro j hj
    dsimp [sub0] at hj
    have hj0 : j.val = 0 := of_decide_eq_true hj
    have hjfin : j = ⟨0, by decide⟩ := Fin.ext hj0
    subst hjfin
    dsimp [SdMap, nerveMap, sdPosetMap, sd0Simplex, sd0Pt]
    exact (finAny _).property.mpr ⟨⟨0, by decide⟩, rfl⟩

lemma sdMap_face0_sd0 :
    (SdMap (faceMono ⟨0, by decide⟩)).toFun 0 (sd0Simplex 0) =
      ({ vertex := fun _ => sub1, mono := fun _ _ h => h } : (Sd 1).obj 0) := by
  apply nerveSimplex_ext
  intro i
  apply (SdPoset 1).le_antisymm
  · intro j hj
    dsimp [SdMap, nerveMap, sdPosetMap, sd0Simplex, sd0Pt] at hj
    rcases (finAny _).property.mp hj with ⟨a, ha⟩
    rw [Bool.true_and] at ha
    have hfa := of_decide_eq_true ha
    dsimp [faceMono] at hfa
    have ha_fin : a = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst ha_fin
    dsimp [sub1]
    have hj1 : j.val = 1 := by
      have : (⟨1, by decide⟩ : Fin 2) = j := by simpa using hfa
      exact congrArg Fin.val this.symm
    simp [hj1]
  · intro j hj
    dsimp [sub1] at hj
    have hj1 : j.val = 1 := of_decide_eq_true hj
    have hjfin : j = ⟨1, by decide⟩ := Fin.ext hj1
    subst hjfin
    dsimp [SdMap, nerveMap, sdPosetMap, sd0Simplex, sd0Pt]
    exact (finAny _).property.mpr ⟨⟨0, by decide⟩, rfl⟩

def pi0ExInv (X : SSet) : Pi0 (Ex X) → Pi0 X :=
  Quot.lift (fun φ => Quot.mk (EdgeRel X) (exProj0 X φ)) (by
    intro u v ⟨e, hu, hv⟩
    let w : X.obj 0 := e.toFun 0 { vertex := fun _ => sub01, mono := fun _ _ h => h }
    have h1 : EdgeRel X (exProj0 X u) w := by
      refine ⟨e.toFun 1 sd1Edge0, ?_, ?_⟩
      · rw [← e.naturality (faceMono ⟨1, by decide⟩) sd1Edge0]
        have hs : (Sd 1).map (faceMono ⟨1, by decide⟩) sd1Edge0 =
            (SdMap (faceMono ⟨1, by decide⟩)).toFun 0 (sd0Simplex 0) := by
          rw [sdMap_face1_sd0]
          apply nerveSimplex_ext
          intro i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst hi
          rfl
        rw [hs]
        rw [← hu]
        rfl
      · rw [← e.naturality (faceMono ⟨0, by decide⟩) sd1Edge0]
        have hs : (Sd 1).map (faceMono ⟨0, by decide⟩) sd1Edge0 =
            { vertex := fun _ => sub01, mono := fun _ _ h => h } := rfl
        rw [hs]
    have h2 : EdgeRel X (exProj0 X v) w := by
      refine ⟨e.toFun 1 sd1Edge1, ?_, ?_⟩
      · rw [← e.naturality (faceMono ⟨1, by decide⟩) sd1Edge1]
        have hs : (Sd 1).map (faceMono ⟨1, by decide⟩) sd1Edge1 =
            (SdMap (faceMono ⟨0, by decide⟩)).toFun 0 (sd0Simplex 0) := by
          rw [sdMap_face0_sd0]
          apply nerveSimplex_ext
          intro i
          have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
          subst hi
          rfl
        rw [hs]
        rw [← hv]
        rfl
      · rw [← e.naturality (faceMono ⟨0, by decide⟩) sd1Edge1]
        have hs : (Sd 1).map (faceMono ⟨0, by decide⟩) sd1Edge1 =
            { vertex := fun _ => sub01, mono := fun _ _ h => h } := rfl
        rw [hs]
    exact Eq.trans (Quot.sound h1) (Quot.sound h2).symm)

lemma pi0ExInv_exUnit (X : SSet) (c : Pi0 X) :
    pi0ExInv X (pi0Map (exUnit X) c) = c := by
  induction c using Quot.ind with
  | _ x =>
    change Quot.mk (EdgeRel X) (exProj0 X ((exUnit X).toFun 0 x)) = Quot.mk (EdgeRel X) x
    rw [exProj0_exUnit]

lemma exUnit_pi0ExInv (X : SSet) (c : Pi0 (Ex X)) :
    pi0Map (exUnit X) (pi0ExInv X c) = c := by
  induction c using Quot.ind with
  | _ φ =>
    change Quot.mk (EdgeRel (Ex X)) ((exUnit X).toFun 0 (exProj0 X φ)) = Quot.mk (EdgeRel (Ex X)) φ
    rw [exUnit_exProj0]

def exIterProj0 : (m : Nat) → {X : SSet} → (ExIter m X).obj 0 → X.obj 0
  | 0, _, x => x
  | m + 1, _, φ => exIterProj0 m (exProj0 (ExIter m _) φ)

def exInfProj0 (X : SSet) : (ExInf X).obj 0 → X.obj 0 :=
  Quot.lift (fun p => exIterProj0 p.1 p.2) (by
    intro a b hab
    cases hab with
    | step k x =>
      dsimp [exIterProj0]
      rw [exProj0_exUnit])

lemma exInfProj0_exInfUnit (X : SSet) (x : X.obj 0) :
    exInfProj0 X ((exInfUnit X).toFun 0 x) = x := rfl

lemma exInfUnit_exInfProj0 (X : SSet) (q : (ExInf X).obj 0) :
    (exInfUnit X).toFun 0 (exInfProj0 X q) = q := by
  induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨m, y⟩
    dsimp [exInfUnit, exInfProj0]
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp [exIterProj0]
      rw [ih (exProj0 (ExIter m X) y)]
      have hstep := Quot.sound (ExInfRel.step m (exProj0 (ExIter m X) y))
      have huy : (exUnit (ExIter m X)).toFun 0 (exProj0 (ExIter m X) y) = y :=
        exUnit_exProj0 (ExIter m X) y
      rw [huy] at hstep
      exact hstep

lemma exInfProj0_natural {X Y : SSet} (f : SSetHom X Y) (q : (ExInf X).obj 0) :
    exInfProj0 Y ((ExInfMap f).toFun 0 q) = f.toFun 0 (exInfProj0 X q) := by
  induction q using Quot.ind with
  | _ p =>
    rcases p with ⟨m, y⟩
    dsimp [ExInfMap, exInfProj0]
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp [exIterProj0, exProj0, ExIterMap, ExMap, ssetComp]
      exact ih (y.toFun 0 (sd0Simplex 0))

def pi0IterInv : (m : Nat) → {X : SSet} → Pi0 (ExIter m X) → Pi0 X
  | 0, _, c => c
  | m + 1, _, c => pi0IterInv m (pi0ExInv (ExIter m _) c)

def exInfObj0ToPi0 (X : SSet) : (ExInf X).obj 0 → Pi0 X :=
  Quot.lift (fun p => pi0IterInv p.1 (Quot.mk (EdgeRel (ExIter p.1 X)) p.2)) (by
    intro a b hab
    cases hab with
    | step k x =>
      exact (congrArg (pi0IterInv k) (pi0ExInv_exUnit (ExIter k X) (Quot.mk (EdgeRel (ExIter k X)) x))).symm)

def pi0InfInv (X : SSet) : Pi0 (ExInf X) → Pi0 X :=
  Quot.lift (exInfObj0ToPi0 X) (by
    intro q1 q2 ⟨e, h1, h2⟩
    induction e using Quot.ind with
    | _ p =>
      rcases p with ⟨m, em⟩
      have hd1 : q1 = Quot.mk (ExInfRel X 0) ⟨m, (ExIter m X).map (faceMono ⟨1, by decide⟩) em⟩ := by
        rw [← h1]; rfl
      have hd2 : q2 = Quot.mk (ExInfRel X 0) ⟨m, (ExIter m X).map (faceMono ⟨0, by decide⟩) em⟩ := by
        rw [← h2]; rfl
      rw [hd1, hd2]
      dsimp [exInfObj0ToPi0]
      have hedge : EdgeRel (ExIter m X)
          ((ExIter m X).map (faceMono ⟨1, by decide⟩) em)
          ((ExIter m X).map (faceMono ⟨0, by decide⟩) em) := ⟨em, rfl, rfl⟩
      exact congrArg (pi0IterInv m) (Quot.sound hedge))

lemma exInfUnit_isPi0Bijection (X : SSet) : IsPi0Bijection (exInfUnit X) := by
  refine pi0Bijection_of_inv (exInfUnit X) (pi0InfInv X) ?_ ?_
  · intro a
    induction a using Quot.ind with
    | _ x => rfl
  · intro b
    induction b using Quot.ind with
    | _ q =>
      change pi0Map (exInfUnit X) (exInfObj0ToPi0 X q) = Quot.mk (EdgeRel (ExInf X)) q
      induction q using Quot.ind with
      | _ p =>
        rcases p with ⟨m, y⟩
        dsimp [exInfObj0ToPi0]
        induction m with
        | zero => rfl
        | succ m ih =>
          dsimp [pi0IterInv, pi0ExInv]
          rw [ih (exProj0 (ExIter m X) y)]
          have hstep := Quot.sound (ExInfRel.step m (exProj0 (ExIter m X) y))
          have huy : (exUnit (ExIter m X)).toFun 0 (exProj0 (ExIter m X) y) = y :=
            exUnit_exProj0 (ExIter m X) y
          rw [huy] at hstep
          exact congrArg (Quot.mk (EdgeRel (ExInf X))) hstep

/-! ### Part 3: Nerves of posets and constant towers -/

lemma nerve_isQuasiCategory (P : Poset) : IsQuasiCategory (nerve P) := by
  intro m i h
  have hi0 : (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) ≠ i := by
    intro heq
    have : 0 = i.val := congrArg Fin.val heq
    have := h.inner_low
    omega
  have hiLast : (⟨m + 2, Nat.lt_succ_self (m + 2)⟩ : Fin (m + 3)) ≠ i := by
    intro heq
    have : m + 2 = i.val := congrArg Fin.val heq
    have := h.inner_high
    omega
  let σv : Fin (m + 3) → P.carrier := fun k =>
    if hk : k.val < m + 2 then
      (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hiLast).vertex ⟨k.val, hk⟩
    else
      (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ hi0).vertex ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
  have hcompat0Last : ∀ r : Fin (m + 1),
      (h.faces ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hiLast).vertex ⟨r.val + 1, by omega⟩ =
        (h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ hi0).vertex ⟨r.val, by omega⟩ := by
    intro r
    have hc := h.compat ⟨0, Nat.zero_lt_succ (m + 2)⟩ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
      (by simp) hi0 hiLast
    have hc_at := congrArg (fun (s : NerveSimplex P m) => s.vertex r) hc
    dsimp [nerve, faceMono] at hc_at
    have hlt : r.val < m + 1 := r.isLt
    rw [if_pos hlt] at hc_at
    exact hc_at
  have hmono : ∀ {a b : Fin (m + 3)}, a.val ≤ b.val → P.le (σv a) (σv b) := by
    intro a b hab
    dsimp only [σv]
    by_cases ha : a.val < m + 2 <;> by_cases hb : b.val < m + 2
    · rw [dif_pos ha, dif_pos hb]
      exact (h.faces ⟨m + 2, _⟩ hiLast).mono hab
    · rw [dif_pos ha, dif_neg hb]
      by_cases ha0 : a.val = 0
      · have h1lt : 1 < m + 2 := by omega
        have hp1 : P.le ((h.faces ⟨m + 2, _⟩ hiLast).vertex ⟨a.val, ha⟩)
            ((h.faces ⟨m + 2, _⟩ hiLast).vertex ⟨1, h1lt⟩) :=
          (h.faces ⟨m + 2, _⟩ hiLast).mono (by dsimp; omega)
        have heq1 := hcompat0Last ⟨0, Nat.zero_lt_succ m⟩
        have hp2 : P.le ((h.faces ⟨0, _⟩ hi0).vertex ⟨0, Nat.zero_lt_succ (m + 1)⟩)
            ((h.faces ⟨0, _⟩ hi0).vertex ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) :=
          (h.faces ⟨0, _⟩ hi0).mono (by dsimp; omega)
        rw [← heq1] at hp2
        exact P.le_trans hp1 hp2
      · have hr : a.val - 1 < m + 1 := by omega
        have heqa := hcompat0Last ⟨a.val - 1, hr⟩
        have heqa' : (h.faces ⟨m + 2, _⟩ hiLast).vertex ⟨a.val, ha⟩ =
            (h.faces ⟨0, _⟩ hi0).vertex ⟨a.val - 1, by omega⟩ := by
          have hfin : (⟨(⟨a.val - 1, hr⟩ : Fin (m + 1)).val + 1, by omega⟩ : Fin (m + 2)) = ⟨a.val, ha⟩ := by
            apply Fin.ext; dsimp; omega
          rw [← hfin]
          exact heqa
        rw [heqa']
        exact (h.faces ⟨0, _⟩ hi0).mono (by dsimp; omega)
    · exfalso; omega
    · rw [dif_neg ha, dif_neg hb]
      exact P.le_refl _
  refine ⟨⟨σv, hmono⟩, ?_⟩
  intro j hj
  apply nerveSimplex_ext
  intro r
  dsimp [nerve]
  let k := (faceMono j).toFun r
  change σv k = (h.faces j hj).vertex r
  dsimp only [σv]
  by_cases hk : k.val < m + 2
  · rw [dif_pos hk]
    by_cases hjLast : j = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩
    · subst hjLast
      dsimp [k, faceMono]
      have hrl : r.val < m + 2 := r.isLt
      congr 1
      apply Fin.ext
      dsimp only
      rw [if_pos hrl]
    · have hjlt : j.val < m + 2 := by
        have := j.isLt
        have : j.val ≠ m + 2 := fun heq => hjLast (Fin.ext heq)
        omega
      have hrlt : r.val < m + 1 := by
        dsimp [k, faceMono] at hk
        by_cases hlt : r.val < j.val
        · omega
        · rw [if_neg hlt] at hk; dsimp at hk; omega
      have hc := h.compat j ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hjlt hj hiLast
      have hc_at := congrArg (fun (s : NerveSimplex P m) => s.vertex ⟨r.val, hrlt⟩) hc
      dsimp [nerve] at hc_at
      have hL : ((faceMono ⟨j.val, by omega⟩).toFun ⟨r.val, hrlt⟩).val = k.val := by
        dsimp [k, faceMono]
        by_cases hlt : r.val < j.val
        · rw [if_pos hlt, if_pos hlt]
        · rw [if_neg hlt, if_neg hlt]
      have hR : (faceMono ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).toFun ⟨r.val, hrlt⟩ = r := by
        apply Fin.ext
        dsimp [faceMono]
        have : r.val < m + 1 := hrlt
        rw [if_pos this]
      have hL' : (faceMono ⟨j.val, by omega⟩).toFun ⟨r.val, hrlt⟩ = ⟨k.val, hk⟩ := Fin.ext hL
      rw [hL', hR] at hc_at
      exact hc_at
  · rw [dif_neg hk]
    have hjlt : j.val < m + 2 := by
      have := j.isLt
      exact Classical.byContradiction fun hge => by
        have hje : j.val = m + 2 := by omega
        dsimp [k, faceMono] at hk
        have hrl : r.val < m + 2 := r.isLt
        rw [hje, if_pos hrl] at hk
        exact hk r.isLt
    have hrval : r.val = m + 1 := by
      dsimp [k, faceMono] at hk
      have := r.isLt
      by_cases hlt : r.val < j.val
      · rw [if_pos hlt] at hk; exfalso; exact hk (by omega)
      · rw [if_neg hlt] at hk; dsimp at hk; omega
    have hrfin : r = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hrval
    subst hrfin
    by_cases hj0 : j = ⟨0, Nat.zero_lt_succ (m + 2)⟩
    · subst hj0; rfl
    · have hjpos : 0 < j.val := by
        have : j.val ≠ 0 := fun heq => hj0 (Fin.ext heq)
        omega
      have hc := h.compat ⟨0, Nat.zero_lt_succ (m + 2)⟩ j hjpos hi0 hj
      have hc_at := congrArg (fun (s : NerveSimplex P m) => s.vertex ⟨m, Nat.lt_succ_self m⟩) hc
      dsimp [nerve] at hc_at
      have hL : (faceMono 0).toFun ⟨m, Nat.lt_succ_self m⟩ =
          ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      have hR : (faceMono ⟨j.val - 1, by omega⟩).toFun ⟨m, Nat.lt_succ_self m⟩ =
          ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
        apply Fin.ext
        dsimp [faceMono]
        have hnot : ¬ m < j.val - 1 := by omega
        rw [if_neg hnot]
      rw [hL, hR] at hc_at
      exact hc_at.symm

lemma nerveMap_isJoyalFibration {P Q : Poset} (φ : PosetHom P Q) :
    IsJoyalFibration (nerveMap φ) := by
  constructor
  · intro m i h τ hcompat
    rcases nerve_isQuasiCategory P m i h with ⟨σ, hσ⟩
    refine ⟨σ, ?_, hσ⟩
    apply nerveSimplex_ext
    intro k
    by_cases hk : k.val < m + 2
    · have hiLast : (⟨m + 2, Nat.lt_succ_self (m + 2)⟩ : Fin (m + 3)) ≠ i := by
        intro heq
        have := h.inner_high
        have : m + 2 = i.val := congrArg Fin.val heq
        omega
      have hface := congrArg (fun (s : NerveSimplex Q (m + 1)) => s.vertex ⟨k.val, hk⟩)
        (hcompat ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hiLast)
      have hσface := congrArg (fun (s : NerveSimplex P (m + 1)) => φ.toFun (s.vertex ⟨k.val, hk⟩))
        (hσ ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ hiLast)
      dsimp [nerve, nerveMap, faceMono] at hface hσface
      rw [if_pos hk] at hface hσface
      exact hσface.trans hface.symm
    · have hkval : k.val = m + 2 := by have := k.isLt; omega
      have hkfin : k = ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ := Fin.ext hkval
      subst hkfin
      have hi0 : (⟨0, Nat.zero_lt_succ (m + 2)⟩ : Fin (m + 3)) ≠ i := by
        intro heq
        have := h.inner_low
        have : 0 = i.val := congrArg Fin.val heq
        omega
      have hface := congrArg (fun (s : NerveSimplex Q (m + 1)) => s.vertex ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
        (hcompat ⟨0, Nat.zero_lt_succ (m + 2)⟩ hi0)
      have hσface := congrArg (fun (s : NerveSimplex P (m + 1)) => φ.toFun (s.vertex ⟨m + 1, Nat.lt_succ_self (m + 1)⟩))
        (hσ ⟨0, Nat.zero_lt_succ (m + 2)⟩ hi0)
      dsimp [nerve, nerveMap, faceMono] at hface hσface
      change τ.vertex ⟨m + 2, Nat.lt_succ_self (m + 2)⟩ =
        φ.toFun ((h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ hi0).vertex ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) at hface
      change φ.toFun (σ.vertex ⟨m + 2, Nat.lt_succ_self (m + 2)⟩) =
        φ.toFun ((h.faces ⟨0, Nat.zero_lt_succ (m + 2)⟩ hi0).vertex ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) at hσface
      exact hσface.trans hface.symm
  · intro x e he h1
    rcases he with ⟨e', α, β, hα2, _, hα1, _, _, _⟩
    have h01 : Q.le (e.vertex ⟨0, by decide⟩) (e.vertex ⟨1, by decide⟩) := e.mono (by decide)
    have h10 : Q.le (e.vertex ⟨1, by decide⟩) (e.vertex ⟨0, by decide⟩) := by
      have ha1 := congrArg (fun (s : NerveSimplex Q 1) => s.vertex ⟨1, by decide⟩) hα2
      have ha2 := congrArg (fun (s : NerveSimplex Q 1) => s.vertex ⟨1, by decide⟩) hα1
      dsimp [nerve, faceMono, toZeroMono] at ha1 ha2
      have hmono : Q.le (α.vertex ⟨1, by decide⟩) (α.vertex ⟨2, by decide⟩) := α.mono (by decide)
      change Q.le (α.vertex 1) (α.vertex 2) at hmono
      rw [ha1, ha2] at hmono
      exact hmono
    have heeq : e.vertex ⟨0, by decide⟩ = e.vertex ⟨1, by decide⟩ := Q.le_antisymm h01 h10
    have h0x : e.vertex ⟨0, by decide⟩ = φ.toFun (x.vertex ⟨0, by decide⟩) := by
      have hh := congrArg (fun (s : NerveSimplex Q 0) => s.vertex ⟨0, by decide⟩) h1
      dsimp [nerve, nerveMap, faceMono] at hh
      exact hh
    let eLift : (nerve P).obj 1 :=
      { vertex := fun _ => x.vertex ⟨0, by decide⟩, mono := fun _ => P.le_refl _ }
    refine ⟨eLift, ?_, ?_, ?_⟩
    · let c2 : (nerve P).obj 2 :=
        { vertex := fun _ => x.vertex ⟨0, by decide⟩, mono := fun _ => P.le_refl _ }
      refine ⟨eLift, c2, c2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply nerveSimplex_ext; intro i; rfl)
    · apply nerveSimplex_ext
      intro i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst hi
      rfl
    · apply nerveSimplex_ext
      intro i
      dsimp [nerveMap, eLift]
      match i with
      | ⟨0, _⟩ => exact h0x.symm
      | ⟨1, _⟩ => rw [← heeq]; exact h0x.symm

lemma constTower_isInjectivelyFibrant (P : Poset) :
    IsInjectivelyFibrantTower (constTower (nerve P)) := by
  constructor
  · intro _; exact nerve_isQuasiCategory P
  · intro _
    constructor
    · intro m i h τ hcompat
      exact ⟨τ, rfl, hcompat⟩
    · intro x e he h1
      exact ⟨e, he, h1, rfl⟩

lemma exIterMap_id (m : Nat) (X : SSet) :
    ExIterMap m (ssetId X) = ssetId (ExIter m X) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply ssetHom_ext
    intro k φ
    apply ssetHom_ext
    intro n x
    change (ExIterMap m (ssetId X)).toFun n (φ.toFun n x) = φ.toFun n x
    rw [ih]
    rfl

lemma exInfMap_id (X : SSet) : ExInfMap (ssetId X) = ssetId (ExInf X) := by
  apply ssetHom_ext
  intro k q
  induction q using Quot.ind with
  | _ p =>
    change Quot.mk (ExInfRel X k) ⟨p.1, (ExIterMap p.1 (ssetId X)).toFun k p.2⟩ =
      Quot.mk (ExInfRel X k) p
    rw [exIterMap_id]
    rfl

def constTowerIso (X : SSet) : SSetIso (towerLim (constTower X)) X where
  toHom := towerLimProj (constTower X) 0
  invHom :=
    { toFun := fun _ x => { val := fun _ => x, compat := fun _ => rfl }
      naturality := fun _ _ => rfl }
  left_inv := fun k s => by
    apply limSimplex_ext
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (s.compat n).symm
  right_inv := fun _ _ => rfl

def exInfConstTowerIso (X : SSet) : SSetIso (towerLim (exInfTower (constTower X))) (ExInf X) where
  toHom := towerLimProj (exInfTower (constTower X)) 0
  invHom :=
    { toFun := fun k q =>
        { val := fun _ => q
          compat := fun _ => by dsimp [exInfTower, constTower]; rw [exInfMap_id]; rfl }
      naturality := fun _ _ => rfl }
  left_inv := fun k s => by
    apply limSimplex_ext
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hc : (ExInfMap (ssetId X)).toFun k (s.val (n + 1)) = s.val n := s.compat n
      rw [exInfMap_id] at hc
      exact ih.trans hc.symm
  right_inv := fun _ _ => rfl

lemma constTower_exInfLimMap_isPi0Bijection (X : SSet) :
    IsPi0Bijection (exInfLimMap (constTower X)) := by
  have heq : ssetComp (exInfConstTowerIso X).toHom (exInfLimMap (constTower X)) =
      ExInfMap (constTowerIso X).toHom := by
    apply ssetHom_ext
    intro k q
    rfl
  have hR : IsPi0Bijection (exInfConstTowerIso X).toHom :=
    pi0Bijection_of_iso (exInfConstTowerIso X)
  let exInfIso : SSetIso (ExInf (towerLim (constTower X))) (ExInf X) :=
    { toHom := ExInfMap (constTowerIso X).toHom
      invHom := ExInfMap (constTowerIso X).invHom
      left_inv := fun k q => by
        induction q using Quot.ind with
        | _ p =>
          dsimp [ExInfMap]
          have hiter : ∀ (m r : Nat) (y : (ExIter m (towerLim (constTower X))).obj r),
              (ExIterMap m (constTowerIso X).invHom).toFun r
                ((ExIterMap m (constTowerIso X).toHom).toFun r y) = y := by
            intro m
            induction m with
            | zero => intro r y; exact (constTowerIso X).left_inv r y
            | succ m ih =>
              intro r φ
              apply ssetHom_ext
              intro a s
              exact ih a (φ.toFun a s)
          rw [hiter]
      right_inv := fun k q => by
        induction q using Quot.ind with
        | _ p =>
          dsimp [ExInfMap]
          have hiter : ∀ (m r : Nat) (y : (ExIter m X).obj r),
              (ExIterMap m (constTowerIso X).toHom).toFun r
                ((ExIterMap m (constTowerIso X).invHom).toFun r y) = y := by
            intro m
            induction m with
            | zero => intro r y; exact (constTowerIso X).right_inv r y
            | succ m ih =>
              intro r φ
              apply ssetHom_ext
              intro a s
              exact ih a (φ.toFun a s)
          rw [hiter] }
  have hL : IsPi0Bijection (ExInfMap (constTowerIso X).toHom) :=
    pi0Bijection_of_iso exInfIso
  rw [← heq] at hL
  exact pi0Bijection_cancel_left hR hL

/-! ### Part 1: Counterexample tower -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

lemma pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => decide
  | succ n ih => dsimp [pow2]; omega

lemma pow2_le_pow2 {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have heq : a + (k + 1) = (a + k) + 1 := Nat.add_assoc a k 1
    rw [heq]; dsimp [pow2]; omega

def zzLe (n : Nat) (a b : Fin (pow2 n + 1)) : Prop :=
  a.val = b.val ∨ (a.val % 2 = 0 ∧ (b.val = a.val + 1 ∨ a.val = b.val + 1))

def ZZPoset (n : Nat) : Poset where
  carrier := Fin (pow2 n + 1)
  le := zzLe n
  le_refl := fun _ => Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with hxy | ⟨hx, hxy⟩
    · have : x = y := Fin.ext hxy
      subst this; exact hyz
    · rcases hyz with hyz | ⟨hy, hyz⟩
      · have : y = z := Fin.ext hyz
        subst this; exact Or.inr ⟨hx, hxy⟩
      · exfalso; omega
  le_antisymm := by
    intro x y hxy hyx
    apply Fin.ext
    rcases hxy with hxy | ⟨hx, hxy⟩
    · exact hxy
    · rcases hyx with hyx | ⟨hy, hyx⟩
      · exact hyx.symm
      · exfalso; omega

def ZZFinPoset (n : Nat) : FinPoset where
  toPoset := ZZPoset n
  card := pow2 n + 1
  toFin := id
  fromFin := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def zzProj (n : Nat) : PosetHom (ZZPoset (n + 1)) (ZZPoset n) where
  toFun := fun x => ⟨min x.val (pow2 n), by omega⟩
  mono := by
    intro x y hxy
    dsimp [ZZPoset, zzLe] at hxy ⊢
    rcases hxy with hxy | ⟨hx, hxy⟩
    · left; omega
    · by_cases hxb : x.val < pow2 n
      · by_cases hyb : y.val ≤ pow2 n
        · right; refine ⟨?_, ?_⟩ <;> omega
        · exfalso; omega
      · by_cases hyb : y.val < pow2 n
        · have hpn : n = 0 ∨ 1 ≤ n := by omega
          rcases hpn with rfl | hn
          · dsimp [pow2] at hx hxb hxy hyb ⊢
            exfalso; omega
          · have heven : pow2 n % 2 = 0 := by
              obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
              dsimp [pow2]
              omega
            right; refine ⟨?_, ?_⟩ <;> omega
        · left; omega

def zzIncl (n : Nat) : PosetHom (ZZPoset n) (ZZPoset (n + 1)) where
  toFun := fun x => ⟨x.val, by have := x.isLt; dsimp [pow2]; omega⟩
  mono := fun h => h

def zzRefl (n : Nat) : PosetHom (ZZPoset n) (ZZPoset (n + 1)) where
  toFun := fun x => ⟨pow2 (n + 1) - x.val, by have := x.isLt; dsimp [pow2]; omega⟩
  mono := by
    intro x y hxy
    have hxl := x.isLt
    have hyl := y.isLt
    dsimp [ZZPoset, zzLe, pow2] at hxy ⊢
    rcases hxy with hxy | ⟨hx, hxy⟩
    · left; omega
    · right; refine ⟨?_, ?_⟩ <;> omega

def zzTower : InvTower where
  obj := fun n => nerve (ZZPoset n)
  proj := fun n => nerveMap (zzProj n)

def sd1UseLeft {k : Nat} (s : (Sd 1).obj k) : Bool :=
  (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩

def sd1AlphaL {k : Nat} (s : (Sd 1).obj k) : MonoMap k 1 where
  toFun := fun i =>
    if (s.vertex i).mem ⟨1, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
  mono := by
    intro a b hab
    cases ha : (s.vertex a).mem ⟨1, by decide⟩ <;> cases hb : (s.vertex b).mem ⟨1, by decide⟩
    · decide
    · decide
    · exfalso
      have := s.mono hab ⟨1, by decide⟩ ha
      rw [this] at hb
      exact Bool.noConfusion hb
    · decide

def sd1AlphaR {k : Nat} (s : (Sd 1).obj k) : MonoMap k 1 where
  toFun := fun i =>
    if (s.vertex i).mem ⟨0, by decide⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩
  mono := by
    intro a b hab
    cases ha : (s.vertex a).mem ⟨0, by decide⟩ <;> cases hb : (s.vertex b).mem ⟨0, by decide⟩
    · decide
    · decide
    · exfalso
      have := s.mono hab ⟨0, by decide⟩ ha
      rw [this] at hb
      exact Bool.noConfusion hb
    · decide

lemma sd1_mem1_of_not_mem0 (u : NonemptySubset 1) (h0 : u.mem ⟨0, by decide⟩ = false) :
    u.mem ⟨1, by decide⟩ = true := by
  rcases u.nonempty with ⟨i, hi⟩
  match i with
  | ⟨0, _⟩ => rw [h0] at hi; exact Bool.noConfusion hi
  | ⟨1, _⟩ => exact hi

def sd1Hom (Y : SSet) (eL eR : Y.obj 1)
    (he : Y.map (faceMono ⟨0, by decide⟩) eL = Y.map (faceMono ⟨0, by decide⟩) eR) :
    SSetHom (Sd 1) Y where
  toFun := fun k s =>
    if sd1UseLeft s then Y.map (sd1AlphaL s) eL else Y.map (sd1AlphaR s) eR
  naturality := by
    intro m k f s
    let s' := (Sd 1).map f s
    change (if sd1UseLeft s' then Y.map (sd1AlphaL s') eL else Y.map (sd1AlphaR s') eR) =
      Y.map f (if sd1UseLeft s then Y.map (sd1AlphaL s) eL else Y.map (sd1AlphaR s) eR)
    cases hL : sd1UseLeft s <;> cases hL' : sd1UseLeft s'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Y.map_comp]
      congr 1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hs0 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = false := hL
      have hs'0 : (s'.vertex ⟨0, Nat.zero_lt_succ m⟩).mem ⟨0, by decide⟩ = true := hL'
      have hall0 : ∀ j : Fin (m + 1), (s'.vertex j).mem ⟨0, by decide⟩ = true := fun j =>
        s'.mono (Nat.zero_le j.val) ⟨0, by decide⟩ hs'0
      have hs1 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = true :=
        sd1_mem1_of_not_mem0 _ hs0
      have hall1 : ∀ j : Fin (m + 1), (s'.vertex j).mem ⟨1, by decide⟩ = true := fun j =>
        s.mono (Nat.zero_le (f.toFun j).val) ⟨1, by decide⟩ hs1
      have hαL : sd1AlphaL s' = monoComp (faceMono ⟨0, by decide⟩) (toZeroMono m) := by
        apply monoMap_ext
        intro j
        dsimp [sd1AlphaL, monoComp, faceMono, toZeroMono]
        have hj1 : (s'.vertex j).mem 1 = true := hall1 j
        rw [if_pos hj1]
        rfl
      have hαR : monoComp (sd1AlphaR s) f = monoComp (faceMono ⟨0, by decide⟩) (toZeroMono m) := by
        apply monoMap_ext
        intro j
        dsimp [sd1AlphaR, monoComp, faceMono, toZeroMono]
        have hj : (s.vertex (f.toFun j)).mem 0 = true := hall0 j
        rw [if_pos hj]
        rfl
      rw [hαL, ← Y.map_comp, hαR, Y.map_comp, Y.map_comp, he]
    · exfalso
      have hs0 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = true := hL
      have hs'0 : (s'.vertex ⟨0, Nat.zero_lt_succ m⟩).mem ⟨0, by decide⟩ = false := hL'
      have hcontr := s.mono (Nat.zero_le (f.toFun ⟨0, Nat.zero_lt_succ m⟩).val) ⟨0, by decide⟩ hs0
      change (s'.vertex ⟨0, Nat.zero_lt_succ m⟩).mem ⟨0, by decide⟩ = true at hcontr
      rw [hcontr] at hs'0
      exact Bool.noConfusion hs'0
    · simp only [↓reduceIte]
      rw [← Y.map_comp]
      congr 1

lemma exMap_sd1Hom {Y Z : SSet} (g : SSetHom Y Z) (eL eR : Y.obj 1)
    (he : Y.map (faceMono ⟨0, by decide⟩) eL = Y.map (faceMono ⟨0, by decide⟩) eR) :
    (ExMap g).toFun 1 (sd1Hom Y eL eR he) =
      sd1Hom Z (g.toFun 1 eL) (g.toFun 1 eR) (by rw [← g.naturality, ← g.naturality, he]) := by
  apply ssetHom_ext
  intro k s
  dsimp [ExMap, ssetComp, sd1Hom]
  cases hL : sd1UseLeft s <;> exact g.naturality _ _

lemma exUnit_eq_sd1Hom (Y : SSet) (e : Y.obj 1) :
    (exUnit Y).toFun 1 e =
      sd1Hom Y e (Y.map (toZeroMono 1) (Y.map (faceMono ⟨0, by decide⟩) e)) (by
        rw [← Y.map_comp, ← Y.map_comp]
        congr 1
        apply monoMap_ext
        intro i
        dsimp [monoComp, faceMono, toZeroMono]
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
        subst hi
        rfl) := by
  apply ssetHom_ext
  intro k s
  dsimp [exUnit, sd1Hom]
  cases hL : sd1UseLeft s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Y.map_comp, ← Y.map_comp]
    congr 1
    apply monoMap_ext
    intro i
    dsimp [monoComp, faceMono, toZeroMono]
    have hs0 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨0, by decide⟩ = false := hL
    have hs1 : (s.vertex ⟨0, Nat.zero_lt_succ k⟩).mem ⟨1, by decide⟩ = true :=
      sd1_mem1_of_not_mem0 _ hs0
    have hi1 : (s.vertex i).mem ⟨1, by decide⟩ = true :=
      s.mono (Nat.zero_le i.val) ⟨1, by decide⟩ hs1
    have hle := (lastVertex (s.vertex i)).property.2 ⟨1, by decide⟩ hi1
    have hlt := (lastVertex (s.vertex i)).val.isLt
    dsimp only at hle
    omega
  · simp only [↓reduceIte]
    congr 1
    apply monoMap_ext
    intro i
    dsimp [sd1AlphaL]
    have hi0 : (s.vertex i).mem ⟨0, by decide⟩ = true :=
      s.mono (Nat.zero_le i.val) ⟨0, by decide⟩ hL
    by_cases hi1 : (s.vertex i).mem 1 = true
    · rw [if_pos hi1]
      have hle := (lastVertex (s.vertex i)).property.2 ⟨1, by decide⟩ hi1
      have hlt := (lastVertex (s.vertex i)).val.isLt
      dsimp only at hle
      omega
    · rw [if_neg hi1]
      have hmem := (lastVertex (s.vertex i)).property.1
      match hv : (lastVertex (s.vertex i)).val with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ =>
        exfalso
        apply hi1
        rw [hv] at hmem
        exact hmem

lemma sd1Hom_d1 {Y : SSet} (eL eR : Y.obj 1)
    (he : Y.map (faceMono ⟨0, by decide⟩) eL = Y.map (faceMono ⟨0, by decide⟩) eR) :
    (Ex Y).map (faceMono ⟨1, by decide⟩) (sd1Hom Y eL eR he) =
      (exUnit Y).toFun 0 (Y.map (faceMono ⟨1, by decide⟩) eL) := by
  rw [← exUnit_exProj0 Y ((Ex Y).map (faceMono ⟨1, by decide⟩) (sd1Hom Y eL eR he))]
  congr 1
  change (sd1Hom Y eL eR he).toFun 0 ((SdMap (faceMono ⟨1, by decide⟩)).toFun 0 (sd0Simplex 0)) =
    Y.map (faceMono ⟨1, by decide⟩) eL
  rw [sdMap_face1_sd0]
  simp [sd1Hom, sd1UseLeft, sub0]
  congr 1
  apply monoMap_ext
  intro i
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hi
  rfl

lemma sd1Hom_d0 {Y : SSet} (eL eR : Y.obj 1)
    (he : Y.map (faceMono ⟨0, by decide⟩) eL = Y.map (faceMono ⟨0, by decide⟩) eR) :
    (Ex Y).map (faceMono ⟨0, by decide⟩) (sd1Hom Y eL eR he) =
      (exUnit Y).toFun 0 (Y.map (faceMono ⟨1, by decide⟩) eR) := by
  rw [← exUnit_exProj0 Y ((Ex Y).map (faceMono ⟨0, by decide⟩) (sd1Hom Y eL eR he))]
  congr 1
  change (sd1Hom Y eL eR he).toFun 0 ((SdMap (faceMono ⟨0, by decide⟩)).toFun 0 (sd0Simplex 0)) =
    Y.map (faceMono ⟨1, by decide⟩) eR
  rw [sdMap_face0_sd0]
  simp [sd1Hom, sd1UseLeft, sub1]
  congr 1
  apply monoMap_ext
  intro i
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
  subst hi
  rfl

def exIterConst0 : (m : Nat) → {X : SSet} → X.obj 0 → (ExIter m X).obj 0
  | 0, _, x => x
  | m + 1, _, x => (exUnit (ExIter m _)).toFun 0 (exIterConst0 m x)

lemma exIterMap_const0 (m : Nat) {X Y : SSet} (f : SSetHom X Y) (x : X.obj 0) :
    (ExIterMap m f).toFun 0 (exIterConst0 m x) = exIterConst0 m (f.toFun 0 x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [ExIterMap, exIterConst0]
    rw [← ih]
    rw [← exUnit_exProj0 (ExIter m Y) ((ExMap (ExIterMap m f)).toFun 0 ((exUnit (ExIter m X)).toFun 0 (exIterConst0 m x)))]
    congr 1
    exact congrArg ((ExIterMap m f).toFun 0) (exProj0_exUnit (ExIter m X) (exIterConst0 m x))

lemma exIterMap_comp (m : Nat) {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) :
    ExIterMap m (ssetComp g f) = ssetComp (ExIterMap m g) (ExIterMap m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply ssetHom_ext
    intro k φ
    apply ssetHom_ext
    intro n x
    change (ExIterMap m (ssetComp g f)).toFun n (φ.toFun n x) =
      (ExIterMap m g).toFun n ((ExIterMap m f).toFun n (φ.toFun n x))
    rw [ih]
    rfl

lemma exIterMap_const_map (m : Nat) {X Y : SSet} (f : SSetHom X Y) (y0 : Y.obj 0)
    (hf : ∀ k x, f.toFun k x = Y.map (toZeroMono k) y0)
    (k : Nat) (z : (ExIter m X).obj k) :
    (ExIterMap m f).toFun k z = (ExIter m Y).map (toZeroMono k) (exIterConst0 m y0) := by
  induction m generalizing k with
  | zero => exact hf k z
  | succ m ih =>
    apply ssetHom_ext
    intro r s
    dsimp [ExIterMap, ExMap, ssetComp]
    rw [ih r (z.toFun r s)]
    dsimp [exIterConst0, ExIter, Ex, ssetComp, exUnit]
    congr 1
    apply monoMap_ext
    intro i
    dsimp [toZeroMono]
    omega

def zzPt (n k : Nat) (hk : k ≤ pow2 n) : (zzTower.obj n).obj 0 where
  vertex := fun _ => ⟨k, by omega⟩
  mono := fun _ => (ZZPoset n).le_refl _

lemma zzIncl_zzPt (n k : Nat) (hk : k ≤ pow2 n) :
    (nerveMap (zzIncl n)).toFun 0 (zzPt n k hk) =
      zzPt (n + 1) k (by dsimp [pow2]; omega) := rfl

lemma zzRefl_zzPt (n k : Nat) (hk : k ≤ pow2 n) :
    (nerveMap (zzRefl n)).toFun 0 (zzPt n k hk) =
      zzPt (n + 1) (pow2 (n + 1) - k) (by dsimp [pow2]; omega) := rfl

lemma zzProj_zzIncl (n : Nat) :
    ssetComp (nerveMap (zzProj n)) (nerveMap (zzIncl n)) = ssetId (zzTower.obj n) := by
  apply ssetHom_ext
  intro k s
  apply nerveSimplex_ext
  intro i
  apply Fin.ext
  dsimp [ssetComp, nerveMap, zzProj, zzIncl, ssetId, zzTower, nerve]
  have := (s.vertex i).isLt
  omega

lemma zzProj_zzRefl (n : Nat) (k : Nat) (s : (zzTower.obj n).obj k) :
    (ssetComp (nerveMap (zzProj n)) (nerveMap (zzRefl n))).toFun k s =
      (zzTower.obj n).map (toZeroMono k) (zzPt n (pow2 n) (Nat.le_refl _)) := by
  apply nerveSimplex_ext
  intro i
  apply Fin.ext
  dsimp [ssetComp, nerveMap, zzProj, zzRefl, zzTower, nerve, zzPt, pow2]
  have := (s.vertex i).isLt
  omega

def zzEdgeData : (n : Nat) →
    { e : (ExIter n (zzTower.obj n)).obj 1 //
      (ExIter n (zzTower.obj n)).map (faceMono ⟨1, by decide⟩) e =
        exIterConst0 n (zzPt n 0 (Nat.zero_le _)) ∧
      (ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) e =
        exIterConst0 n (zzPt n (pow2 n) (Nat.le_refl _)) }
  | 0 =>
    ⟨{ vertex := fun i => ⟨i.val, by dsimp [pow2]; omega⟩
       mono := by
         intro ⟨a, ha⟩ ⟨b, hb⟩ hab
         dsimp [ZZFinPoset, ZZPoset, zzLe, pow2] at hab ⊢
         by_cases ha0 : a = 0
         · by_cases hb0 : b = 0
           · left; omega
           · right; exact ⟨by omega, Or.inl (by omega)⟩
         · left; omega },
     by
       constructor
       · apply nerveSimplex_ext; intro i; apply Fin.ext
         have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
         subst hi; rfl
       · apply nerveSimplex_ext; intro i; apply Fin.ext
         have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
         subst hi; rfl⟩
  | n + 1 =>
    let prev := zzEdgeData n
    let eL : (ExIter n (zzTower.obj (n + 1))).obj 1 :=
      (ExIterMap n (nerveMap (zzIncl n))).toFun 1 prev.val
    let eR : (ExIter n (zzTower.obj (n + 1))).obj 1 :=
      (ExIterMap n (nerveMap (zzRefl n))).toFun 1 prev.val
    have he : (ExIter n (zzTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) eL =
        (ExIter n (zzTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) eR := by
      have hnatL : (ExIter n (zzTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) eL =
          (ExIterMap n (nerveMap (zzIncl n))).toFun 0
            ((ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) prev.val) :=
        ((ExIterMap n (nerveMap (zzIncl n))).naturality (faceMono ⟨0, by decide⟩) prev.val).symm
      have hnatR : (ExIter n (zzTower.obj (n + 1))).map (faceMono ⟨0, by decide⟩) eR =
          (ExIterMap n (nerveMap (zzRefl n))).toFun 0
            ((ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) prev.val) :=
        ((ExIterMap n (nerveMap (zzRefl n))).naturality (faceMono ⟨0, by decide⟩) prev.val).symm
      rw [hnatL, hnatR, prev.property.2]
      refine (exIterMap_const0 n (nerveMap (zzIncl n)) (zzPt n (pow2 n) (Nat.le_refl _))).trans ?_
      refine Eq.trans ?_ (exIterMap_const0 n (nerveMap (zzRefl n)) (zzPt n (pow2 n) (Nat.le_refl _))).symm
      rw [zzIncl_zzPt, zzRefl_zzPt]
      have hpt : zzPt (n + 1) (pow2 n) (by dsimp [pow2]; omega) =
          zzPt (n + 1) (pow2 (n + 1) - pow2 n) (by dsimp [pow2]; omega) := by
        apply nerveSimplex_ext
        intro i
        apply Fin.ext
        dsimp [zzPt, pow2]
        omega
      exact congrArg (exIterConst0 n) hpt
    ⟨sd1Hom (ExIter n (zzTower.obj (n + 1))) eL eR he, by
      dsimp only [ExIter]
      rw [sd1Hom_d1]
      have hnat1 : (ExIter n (zzTower.obj (n + 1))).map (faceMono ⟨1, by decide⟩) eL =
          (ExIterMap n (nerveMap (zzIncl n))).toFun 0
            ((ExIter n (zzTower.obj n)).map (faceMono ⟨1, by decide⟩) prev.val) :=
        ((ExIterMap n (nerveMap (zzIncl n))).naturality (faceMono ⟨1, by decide⟩) prev.val).symm
      rw [hnat1, prev.property.1]
      exact congrArg ((exUnit (ExIter n (zzTower.obj (n + 1)))).toFun 0)
        (exIterMap_const0 n (nerveMap (zzIncl n)) (zzPt n 0 (Nat.zero_le _))), by
      dsimp only [ExIter]
      rw [sd1Hom_d0]
      have hnat2 : (ExIter n (zzTower.obj (n + 1))).map (faceMono ⟨1, by decide⟩) eR =
          (ExIterMap n (nerveMap (zzRefl n))).toFun 0
            ((ExIter n (zzTower.obj n)).map (faceMono ⟨1, by decide⟩) prev.val) :=
        ((ExIterMap n (nerveMap (zzRefl n))).naturality (faceMono ⟨1, by decide⟩) prev.val).symm
      rw [hnat2, prev.property.1]
      exact congrArg ((exUnit (ExIter n (zzTower.obj (n + 1)))).toFun 0)
        (exIterMap_const0 n (nerveMap (zzRefl n)) (zzPt n 0 (Nat.zero_le _)))⟩

lemma sd1Hom_congr {Y : SSet} {eL1 eL2 eR1 eR2 : Y.obj 1}
    (hL : eL1 = eL2) (hR : eR1 = eR2)
    (he1 : Y.map (faceMono ⟨0, by decide⟩) eL1 = Y.map (faceMono ⟨0, by decide⟩) eR1)
    (he2 : Y.map (faceMono ⟨0, by decide⟩) eL2 = Y.map (faceMono ⟨0, by decide⟩) eR2) :
    sd1Hom Y eL1 eR1 he1 = sd1Hom Y eL2 eR2 he2 := by
  subst hL; subst hR; rfl

lemma exIterMap_succ_sd1Hom {Y Z : SSet} (n : Nat) (g : SSetHom Y Z)
    (eL eR : (ExIter n Y).obj 1)
    (he : (ExIter n Y).map (faceMono ⟨0, by decide⟩) eL = (ExIter n Y).map (faceMono ⟨0, by decide⟩) eR) :
    (ExIterMap (n + 1) g).toFun 1 (sd1Hom (ExIter n Y) eL eR he) =
      sd1Hom (ExIter n Z) ((ExIterMap n g).toFun 1 eL) ((ExIterMap n g).toFun 1 eR)
        (by rw [← (ExIterMap n g).naturality, ← (ExIterMap n g).naturality, he]) :=
  exMap_sd1Hom (ExIterMap n g) eL eR he

lemma zzEdge_compat (n : Nat) :
    (ExInfMap (zzTower.proj n)).toFun 1 (Quot.mk (ExInfRel (zzTower.obj (n + 1)) 1) ⟨n + 1, (zzEdgeData (n + 1)).val⟩) =
      Quot.mk (ExInfRel (zzTower.obj n) 1) ⟨n, (zzEdgeData n).val⟩ := by
  dsimp [ExInfMap, zzEdgeData]
  refine Eq.trans (congrArg (fun z => Quot.mk (ExInfRel (zzTower.obj n) 1) ⟨n + 1, z⟩)
    (exIterMap_succ_sd1Hom n (zzTower.proj n)
      ((ExIterMap n (nerveMap (zzIncl n))).toFun 1 (zzEdgeData n).val)
      ((ExIterMap n (nerveMap (zzRefl n))).toFun 1 (zzEdgeData n).val) _)) ?_
  have hL : (ExIterMap n (zzTower.proj n)).toFun 1
      ((ExIterMap n (nerveMap (zzIncl n))).toFun 1 (zzEdgeData n).val) = (zzEdgeData n).val := by
    have hcomp : (ExIterMap n (ssetComp (nerveMap (zzProj n)) (nerveMap (zzIncl n)))).toFun 1 (zzEdgeData n).val =
        (ExIterMap n (nerveMap (zzProj n))).toFun 1 ((ExIterMap n (nerveMap (zzIncl n))).toFun 1 (zzEdgeData n).val) :=
      congrArg (fun f => f.toFun 1 (zzEdgeData n).val)
        (exIterMap_comp n (nerveMap (zzProj n)) (nerveMap (zzIncl n)))
    exact hcomp.symm.trans
      (congrArg (fun f => f.toFun 1 (zzEdgeData n).val)
        ((congrArg (ExIterMap n) (zzProj_zzIncl n)).trans (exIterMap_id n (zzTower.obj n))))
  have hR : (ExIterMap n (zzTower.proj n)).toFun 1
      ((ExIterMap n (nerveMap (zzRefl n))).toFun 1 (zzEdgeData n).val) =
      (ExIter n (zzTower.obj n)).map (toZeroMono 1)
        ((ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) (zzEdgeData n).val) := by
    have hcomp : (ExIterMap n (ssetComp (nerveMap (zzProj n)) (nerveMap (zzRefl n)))).toFun 1 (zzEdgeData n).val =
        (ExIterMap n (nerveMap (zzProj n))).toFun 1 ((ExIterMap n (nerveMap (zzRefl n))).toFun 1 (zzEdgeData n).val) :=
      congrArg (fun f => f.toFun 1 (zzEdgeData n).val)
        (exIterMap_comp n (nerveMap (zzProj n)) (nerveMap (zzRefl n)))
    change (ExIterMap n (nerveMap (zzProj n))).toFun 1
      ((ExIterMap n (nerveMap (zzRefl n))).toFun 1 (zzEdgeData n).val) =
      (ExIter n (zzTower.obj n)).map (toZeroMono 1)
        ((ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) (zzEdgeData n).val)
    rw [← hcomp]
    exact (exIterMap_const_map n (ssetComp (nerveMap (zzProj n)) (nerveMap (zzRefl n)))
      (zzPt n (pow2 n) (Nat.le_refl _)) (zzProj_zzRefl n) 1 (zzEdgeData n).val).trans
      (congrArg ((ExIter n (zzTower.obj n)).map (toZeroMono 1)) (zzEdgeData n).property.2.symm)
  have he2 : (ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) (zzEdgeData n).val =
      (ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩)
        ((ExIter n (zzTower.obj n)).map (toZeroMono 1)
          ((ExIter n (zzTower.obj n)).map (faceMono ⟨0, by decide⟩) (zzEdgeData n).val)) := by
    rw [← (ExIter n (zzTower.obj n)).map_comp, ← (ExIter n (zzTower.obj n)).map_comp]
    congr 1
    apply monoMap_ext
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    rfl
  rw [sd1Hom_congr hL hR _ he2, ← exUnit_eq_sd1Hom]
  exact (Quot.sound (ExInfRel.step n (zzEdgeData n).val)).symm

def zzLimEdge : (towerLim (exInfTower zzTower)).obj 1 where
  val := fun n => Quot.mk (ExInfRel (zzTower.obj n) 1) ⟨n, (zzEdgeData n).val⟩
  compat := zzEdge_compat

def zzBot : (towerLim zzTower).obj 0 where
  val := fun n => zzPt n 0 (Nat.zero_le _)
  compat := fun n => by
    apply nerveSimplex_ext
    intro i
    apply Fin.ext
    rfl

def zzTop : (towerLim zzTower).obj 0 where
  val := fun n => zzPt n (pow2 n) (Nat.le_refl _)
  compat := fun n => by
    apply nerveSimplex_ext
    intro i
    apply Fin.ext
    dsimp [zzTower, nerveMap, zzProj, zzPt, pow2]
    omega

def zzConst (M : Nat) : (towerLim zzTower).obj 0 where
  val := fun n => zzPt n (min M (pow2 n)) (Nat.min_le_right _ _)
  compat := fun n => by
    apply nerveSimplex_ext
    intro i
    apply Fin.ext
    dsimp [zzTower, nerveMap, zzProj, zzPt, pow2]
    omega

lemma zzConst_zero : zzConst 0 = zzBot := by
  apply limSimplex_ext
  intro n
  apply nerveSimplex_ext
  intro i
  apply Fin.ext
  rfl

lemma zzLe_min (n a b : Nat) (h : a % 2 = 0 ∧ (b = a + 1 ∨ a = b + 1)) :
    zzLe n ⟨min a (pow2 n), by omega⟩ ⟨min b (pow2 n), by omega⟩ := by
  dsimp [zzLe]
  by_cases ha : a ≤ pow2 n <;> by_cases hb : b ≤ pow2 n
  · rw [Nat.min_eq_left ha, Nat.min_eq_left hb]
    right; exact h
  · rw [Nat.min_eq_left ha, Nat.min_eq_right (by omega)]
    left; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_left hb]
    left; omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    left; rfl

def zzConstEdge (a b : Nat) (h : a % 2 = 0 ∧ (b = a + 1 ∨ a = b + 1)) :
    (towerLim zzTower).obj 1 where
  val := fun n =>
    { vertex := fun i =>
        if i.val = 0 then ⟨min a (pow2 n), by omega⟩ else ⟨min b (pow2 n), by omega⟩
      mono := by
        intro u v huv
        dsimp [ZZFinPoset, ZZPoset]
        by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
        · rw [if_pos hu, if_pos hv]; exact Or.inl rfl
        · rw [if_pos hu, if_neg hv]; exact zzLe_min n a b h
        · exfalso; omega
        · rw [if_neg hu, if_neg hv]; exact Or.inl rfl }
  compat := fun n => by
    apply nerveSimplex_ext
    intro i
    apply Fin.ext
    dsimp [zzTower, nerveMap, zzProj, ZZFinPoset, ZZPoset]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]; dsimp [pow2]; omega
    · simp only [hi, ↓reduceIte]; dsimp [pow2]; omega

lemma zzConstEdge_endpoints (a b : Nat) (h : a % 2 = 0 ∧ (b = a + 1 ∨ a = b + 1)) :
    EdgeRel (towerLim zzTower) (zzConst a) (zzConst b) := by
  refine ⟨zzConstEdge a b h, ?_, ?_⟩ <;>
  · apply limSimplex_ext; intro n; apply nerveSimplex_ext; intro i; apply Fin.ext
    have hi : i.val = 0 := by omega
    simp [towerLim, zzTower, nerve, faceMono, zzConstEdge, zzConst, zzPt]

lemma zzConst_connected (M : Nat) :
    Quot.mk (EdgeRel (towerLim zzTower)) (zzConst M) =
      Quot.mk (EdgeRel (towerLim zzTower)) zzBot := by
  induction M with
  | zero => rw [zzConst_zero]
  | succ M ih =>
    rw [← ih]
    by_cases hpar : M % 2 = 0
    · exact (Quot.sound (zzConstEdge_endpoints M (M + 1) ⟨hpar, Or.inl rfl⟩)).symm
    · exact Quot.sound (zzConstEdge_endpoints (M + 1) M ⟨by omega, Or.inr rfl⟩)

lemma zz_compat_val (x : (towerLim zzTower).obj 0) (m : Nat) :
    min ((x.val (m + 1)).vertex ⟨0, by decide⟩).val (pow2 m) =
      ((x.val m).vertex ⟨0, by decide⟩).val :=
  congrArg (fun (s : (zzTower.obj m).obj 0) => (s.vertex ⟨0, by decide⟩).val) (x.compat m)

lemma zz_const_tail (x : (towerLim zzTower).obj 0) (n : Nat)
    (hlt : ((x.val n).vertex ⟨0, by decide⟩).val < pow2 n) (k : Nat) :
    ((x.val (n + k)).vertex ⟨0, by decide⟩).val = ((x.val n).vertex ⟨0, by decide⟩).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc := zz_compat_val x (n + k)
    rw [ih] at hc
    have hpow := pow2_le_pow2 (Nat.le_add_right n k)
    have heq : n + (k + 1) = n + k + 1 := Nat.add_assoc n k 1
    rw [heq]
    omega

lemma zzLim_dichotomy (x : (towerLim zzTower).obj 0) :
    x = zzTop ∨ ∃ M : Nat, x = zzConst M := by
  by_cases htop : ∀ n : Nat, ((x.val n).vertex ⟨0, by decide⟩).val = pow2 n
  · left
    apply limSimplex_ext
    intro n
    apply nerveSimplex_ext
    intro i
    apply Fin.ext
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact htop n
  · right
    have hex : ∃ n : Nat, ((x.val n).vertex ⟨0, by decide⟩).val < pow2 n :=
      Classical.byContradiction fun hnone => htop fun n => by
        have hle : ((x.val n).vertex ⟨0, by decide⟩).val ≤ pow2 n := by
          have := ((x.val n).vertex ⟨0, by decide⟩).isLt
          omega
        have hge : ¬ ((x.val n).vertex ⟨0, by decide⟩).val < pow2 n := fun hlt => hnone ⟨n, hlt⟩
        omega
    rcases hex with ⟨N, hN⟩
    let M := ((x.val N).vertex ⟨0, by decide⟩).val
    refine ⟨M, ?_⟩
    apply limSimplex_ext
    intro n
    apply nerveSimplex_ext
    intro i
    apply Fin.ext
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    dsimp [zzConst, zzPt]
    by_cases hn : N ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
      have hpow : pow2 N ≤ pow2 (N + k) := pow2_le_pow2 (Nat.le_add_right N k)
      change ((x.val (N + k)).vertex ⟨0, by decide⟩).val = min M (pow2 (N + k))
      rw [zz_const_tail x N hN k]
      omega
    · have hlt : n < N := by omega
      obtain ⟨k, hk⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
      have hdown : ∀ (d : Nat) (m : Nat),
          ((x.val m).vertex ⟨0, by decide⟩).val =
            min ((x.val (m + d)).vertex ⟨0, by decide⟩).val (pow2 m) := by
        intro d
        induction d with
        | zero =>
          intro m
          have := ((x.val m).vertex ⟨0, by decide⟩).isLt
          simp only [Nat.add_zero]
          omega
        | succ d ihd =>
          intro m
          have hc := zz_compat_val x (m + d)
          have ih_m := ihd m
          rw [← hc] at ih_m
          have hpow : pow2 m ≤ pow2 (m + d) := pow2_le_pow2 (Nat.le_add_right m d)
          have heq : m + (d + 1) = m + d + 1 := by omega
          rw [heq]
          omega
      have hmn := hdown k n
      rw [← hk] at hmn
      exact hmn

lemma zzTower_exInfLim_pi0_singleton :
    ∃ c0 : Pi0 (towerLim (exInfTower zzTower)),
      ∀ c : Pi0 (towerLim (exInfTower zzTower)), c = c0 := by
  let c0 : Pi0 (towerLim (exInfTower zzTower)) :=
    pi0Map (exInfLimMap zzTower) (pi0Map (exInfUnit (towerLim zzTower))
      (Quot.mk (EdgeRel (towerLim zzTower)) zzBot))
  refine ⟨c0, ?_⟩
  intro c
  induction c using Quot.ind with
  | _ x =>
    let x0 : (towerLim zzTower).obj 0 :=
      { val := fun n => exInfProj0 (zzTower.obj n) (x.val n)
        compat := fun n => by
          rw [← exInfProj0_natural (zzTower.proj n) (x.val (n + 1))]
          exact congrArg (exInfProj0 (zzTower.obj n)) (x.compat n) }
    have hx : x = (exInfLimMap zzTower).toFun 0 (Quot.mk (ExInfRel (towerLim zzTower) 0) ⟨0, x0⟩) := by
      apply limSimplex_ext
      intro n
      dsimp [exInfLimMap, ExInfMap, x0]
      exact (exInfUnit_exInfProj0 (zzTower.obj n) (x.val n)).symm
    change Quot.mk (EdgeRel (towerLim (exInfTower zzTower))) x = c0
    rw [hx]
    rcases zzLim_dichotomy x0 with htop | ⟨M, hM⟩
    · rw [htop]
      have hedge : EdgeRel (towerLim (exInfTower zzTower))
          ((exInfLimMap zzTower).toFun 0 (Quot.mk (ExInfRel (towerLim zzTower) 0) ⟨0, zzBot⟩))
          ((exInfLimMap zzTower).toFun 0 (Quot.mk (ExInfRel (towerLim zzTower) 0) ⟨0, zzTop⟩)) := by
        refine ⟨zzLimEdge, ?_, ?_⟩
        · apply limSimplex_ext
          intro n
          have hconst : ∀ (m : Nat) (y : (zzTower.obj n).obj 0),
              Quot.mk (ExInfRel (zzTower.obj n) 0) ⟨m, exIterConst0 m y⟩ =
                Quot.mk (ExInfRel (zzTower.obj n) 0) ⟨0, y⟩ := by
            intro m y
            induction m with
            | zero => rfl
            | succ m ihm =>
              dsimp [exIterConst0]
              exact (Quot.sound (ExInfRel.step m (exIterConst0 m y))).symm.trans ihm
          exact (congrArg (fun z => Quot.mk (ExInfRel (zzTower.obj n) 0) ⟨n, z⟩)
            (zzEdgeData n).property.1).trans (hconst n (zzBot.val n))
        · apply limSimplex_ext
          intro n
          have hconst : ∀ (m : Nat) (y : (zzTower.obj n).obj 0),
              Quot.mk (ExInfRel (zzTower.obj n) 0) ⟨m, exIterConst0 m y⟩ =
                Quot.mk (ExInfRel (zzTower.obj n) 0) ⟨0, y⟩ := by
            intro m y
            induction m with
            | zero => rfl
            | succ m ihm =>
              dsimp [exIterConst0]
              exact (Quot.sound (ExInfRel.step m (exIterConst0 m y))).symm.trans ihm
          exact (congrArg (fun z => Quot.mk (ExInfRel (zzTower.obj n) 0) ⟨n, z⟩)
            (zzEdgeData n).property.2).trans (hconst n (zzTop.val n))
      exact (Quot.sound hedge).symm
    · rw [hM]
      have hconn := zzConst_connected M
      have hmap := congrArg (pi0Map (ssetComp (exInfLimMap zzTower) (exInfUnit (towerLim zzTower)))) hconn
      exact (pi0Map_comp (exInfLimMap zzTower) (exInfUnit (towerLim zzTower))
        (Quot.mk (EdgeRel (towerLim zzTower)) (zzConst M))).symm.trans
        (hmap.trans (pi0Map_comp (exInfLimMap zzTower) (exInfUnit (towerLim zzTower))
          (Quot.mk (EdgeRel (towerLim zzTower)) zzBot)))

def zzIsTop (x : (towerLim zzTower).obj 0) : Prop :=
  ∀ n : Nat, ((x.val n).vertex ⟨0, by decide⟩).val = pow2 n

lemma zzIsTop_edge {x y : (towerLim zzTower).obj 0}
    (h : EdgeRel (towerLim zzTower) x y) : zzIsTop x = zzIsTop y := by
  rcases h with ⟨e, hx, hy⟩
  apply propext
  have hadj : ∀ n : Nat,
      ((x.val n).vertex ⟨0, by decide⟩).val ≤ ((y.val n).vertex ⟨0, by decide⟩).val + 1 ∧
      ((y.val n).vertex ⟨0, by decide⟩).val ≤ ((x.val n).vertex ⟨0, by decide⟩).val + 1 := by
    intro n
    have hx' := congrArg (fun (s : NerveSimplex (ZZPoset n) 0) => (s.vertex ⟨0, by decide⟩).val)
      (congrArg (fun (s : LimSimplex zzTower 0) => s.val n) hx)
    have hy' := congrArg (fun (s : NerveSimplex (ZZPoset n) 0) => (s.vertex ⟨0, by decide⟩).val)
      (congrArg (fun (s : LimSimplex zzTower 0) => s.val n) hy)
    dsimp [towerLim, zzTower, nerve, faceMono] at hx' hy'
    change ((e.val n).vertex 0).val = ((x.val n).vertex ⟨0, by decide⟩).val at hx'
    change ((e.val n).vertex 1).val = ((y.val n).vertex ⟨0, by decide⟩).val at hy'
    have hle := (e.val n).mono (by decide : (0 : Fin 2).val ≤ (1 : Fin 2).val)
    dsimp [ZZFinPoset, ZZPoset, zzLe] at hle
    rw [hx', hy'] at hle
    rcases hle with hEq | ⟨_, hStep⟩ <;> omega
  constructor
  · intro hxt n
    exact Classical.byContradiction fun hne => by
      have hlt : ((y.val n).vertex ⟨0, by decide⟩).val < pow2 n := by
        have := ((y.val n).vertex ⟨0, by decide⟩).isLt
        omega
      have hadj2 := (hadj (n + 2)).1
      have hxt2 := hxt (n + 2)
      have hge2 := zz_const_tail y n hlt 2
      have hpos : 0 < pow2 n := pow2_pos n
      have hpow2 : pow2 (n + 2) = 4 * pow2 n := by dsimp [pow2]; omega
      omega
  · intro hyt n
    exact Classical.byContradiction fun hne => by
      have hlt : ((x.val n).vertex ⟨0, by decide⟩).val < pow2 n := by
        have := ((x.val n).vertex ⟨0, by decide⟩).isLt
        omega
      have hadj2 := (hadj (n + 2)).2
      have hyt2 := hyt (n + 2)
      have hge2 := zz_const_tail x n hlt 2
      have hpos : 0 < pow2 n := pow2_pos n
      have hpow2 : pow2 (n + 2) = 4 * pow2 n := by dsimp [pow2]; omega
      omega

lemma zzBot_ne_zzTop_pi0 :
    Quot.mk (EdgeRel (towerLim zzTower)) zzBot ≠
      Quot.mk (EdgeRel (towerLim zzTower)) zzTop := by
  intro heq
  let f : Pi0 (towerLim zzTower) → Prop := Quot.lift zzIsTop (fun _ _ h => zzIsTop_edge h)
  have hf := congrArg f heq
  change zzIsTop zzBot = zzIsTop zzTop at hf
  have htop : zzIsTop zzTop := fun _ => rfl
  rw [← hf] at htop
  have h0 := htop 0
  dsimp [zzBot, zzPt, pow2] at h0
  omega

end OMA.P_mo_326029

theorem OMA.solution : type_of% @OMA.S_mo_326029.main := by
  refine ⟨⟨OMA.P_mo_326029.zzTower, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro n; exact OMA.P_mo_326029.nerve_isQuasiCategory (OMA.P_mo_326029.ZZPoset n)
    · intro n; exact OMA.P_mo_326029.nerveMap_isJoyalFibration (OMA.P_mo_326029.zzProj n)
  · intro n
    exact ⟨OMA.P_mo_326029.ZZFinPoset n, ⟨OMA.P_mo_326029.ssetIsoRefl _⟩⟩
  · exact OMA.P_mo_326029.zzTower_exInfLim_pi0_singleton
  · let u : Pi0 (ExInf (towerLim OMA.P_mo_326029.zzTower)) :=
      pi0Map (exInfUnit (towerLim OMA.P_mo_326029.zzTower))
        (Quot.mk (EdgeRel (towerLim OMA.P_mo_326029.zzTower)) OMA.P_mo_326029.zzBot)
    let v : Pi0 (ExInf (towerLim OMA.P_mo_326029.zzTower)) :=
      pi0Map (exInfUnit (towerLim OMA.P_mo_326029.zzTower))
        (Quot.mk (EdgeRel (towerLim OMA.P_mo_326029.zzTower)) OMA.P_mo_326029.zzTop)
    refine ⟨u, v, ?_, ?_⟩
    · intro huv
      apply OMA.P_mo_326029.zzBot_ne_zzTop_pi0
      exact (OMA.P_mo_326029.exInfUnit_isPi0Bijection (towerLim OMA.P_mo_326029.zzTower)).1 _ _ huv
    · rcases OMA.P_mo_326029.zzTower_exInfLim_pi0_singleton with ⟨c0, hc0⟩
      rw [hc0 (pi0Map (exInfLimMap OMA.P_mo_326029.zzTower) u),
          hc0 (pi0Map (exInfLimMap OMA.P_mo_326029.zzTower) v)]
  · intro hbij
    rcases OMA.P_mo_326029.zzTower_exInfLim_pi0_singleton with ⟨c0, hc0⟩
    let u : Pi0 (ExInf (towerLim OMA.P_mo_326029.zzTower)) :=
      pi0Map (exInfUnit (towerLim OMA.P_mo_326029.zzTower))
        (Quot.mk (EdgeRel (towerLim OMA.P_mo_326029.zzTower)) OMA.P_mo_326029.zzBot)
    let v : Pi0 (ExInf (towerLim OMA.P_mo_326029.zzTower)) :=
      pi0Map (exInfUnit (towerLim OMA.P_mo_326029.zzTower))
        (Quot.mk (EdgeRel (towerLim OMA.P_mo_326029.zzTower)) OMA.P_mo_326029.zzTop)
    have huv : u = v := hbij.1 u v (by rw [hc0 (pi0Map _ u), hc0 (pi0Map _ v)])
    apply OMA.P_mo_326029.zzBot_ne_zzTop_pi0
    exact (OMA.P_mo_326029.exInfUnit_isPi0Bijection (towerLim OMA.P_mo_326029.zzTower)).1 _ _ huv
  · exact OMA.P_mo_326029.exInfUnit_isPi0Bijection
  · intro P
    exact ⟨OMA.P_mo_326029.constTower_isInjectivelyFibrant P,
      OMA.P_mo_326029.constTower_exInfLimMap_isPi0Bijection (nerve P)⟩
