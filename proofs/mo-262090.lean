import OMAStatements.S_mo_262090
import Mathlib

-- Problem: mo-262090
-- Upstream: https://mathoverflow.net/questions/262090
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_262090
open OMA.S_mo_262090
variable {K : CommQRing} {A B : CommKAlg K} {W : WeilAlg K}

lemma mapSum {α β : Type} {z : α} {a : α → α → α} {w : β} {b : β → β → β}
    (f : α → β) (hz : f z = w) (ha : ∀ x y, f (a x y) = b (f x) (f y))
    {n : Nat} (u : Fin n → α) :
    f (finSum z a u) = finSum w b (fun i => f (u i)) := by
  induction n with
  | zero => exact hz
  | succ n ih => simp only [finSum, ha, ih]

lemma delta {α : Type} (z : α) (a : α → α → α)
    (hl : ∀ x, a z x = x) (hr : ∀ x, a x z = x)
    {n : Nat} (m : Nat) (x : α) (f : Fin n → α)
    (h : ∀ i, f i = if i.val = m then x else z) :
    finSum z a f = if m < n then x else z := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih _ (fun i => h _), h]
    dsimp
    split_ifs <;> first | omega | apply hl | apply hr

lemma pick {n : Nat} (j : Fin n) (x : A.carrier) (f : Fin n → A.carrier)
    (h : ∀ i, f i = if i.val = j.val then x else A.zero) :
    finSum A.zero A.add f = x := by
  rw [delta _ _ A.zero_add (fun y => by rw [A.add_comm, A.zero_add]) _ _ _ h, if_pos j.isLt]

lemma mz (A : CommKAlg K) (x : A.carrier) : A.mul A.zero x = A.zero := by
  simpa only [A.smul_zero] using A.smul_mul_left K.zero A.one x

lemma zm (A : CommKAlg K) (x : A.carrier) : A.mul x A.zero = A.zero := by
  rw [A.mul_comm, mz]

lemma sz (A : CommKAlg K) (r : K.carrier) : A.smul r A.zero = A.zero := by
  simpa only [zm] using (A.smul_mul_left r A.one A.zero).symm

lemma mulBase (u : TensorElem A W) (x : A.carrier) :
    tensorMul u (tensorOfBase x) = fun l => A.mul (u l) x := by
  funext l
  apply pick l
  intro i
  apply pick (0 : Fin (W.dim + 1))
  intro j
  by_cases hj : j.val = 0
  · have e : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj
    subst j
    rw [W.comm, W.unit_left]
    simp only [tensorOfBase, Fin.val_zero, ↓reduceIte]
    split
    · rename_i h
      rw [Fin.ext h, A.smul_one]
    · exact A.smul_zero _
  · simp [tensorOfBase, hj, zm, sz]

lemma rightOne (u : TensorElem A W) : tensorMul u (tensorOfBase A.one) = u := by
  rw [mulBase]
  funext i
  rw [A.mul_comm, A.one_mul]

lemma leftZero (u : TensorElem A W) : tensorMul tensorZero u = tensorZero := by
  funext l
  unfold tensorMul tensorZero
  simp only [mz, sz]
  have z (n : Nat) : finSum A.zero A.add (fun _ : Fin n => A.zero) = A.zero := by
    induction n with
    | zero => rfl
    | succ n ih => rw [finSum, ih, A.zero_add]
  rw [z, z]

lemma kmz (K : CommQRing) (x : K.carrier) : K.mul K.zero x = K.zero := by
  have h : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
    rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
  have e := congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h
  rw [K.add_assoc, K.add_neg, K.add_comm _ K.zero, K.zero_add] at e
  exact e

def unitMap (W : WeilAlg K) : WeilHom (trivialWeil K) W where
  mat _ j := if j.val = 0 then K.one else K.zero
  map_one _ := rfl
  map_mul i j l := by
    change K.add K.zero (K.mul K.one _) = _
    rw [K.zero_add, K.one_mul]
    symm
    have hr (y) : K.add y K.zero = y := by rw [K.add_comm, K.zero_add]
    rw [delta _ _ K.zero_add hr 0 (if l.val = 0 then K.one else K.zero) _ ?_, if_pos (Nat.zero_lt_succ _)]
    intro p
    rw [delta _ _ K.zero_add hr 0 _ _ ?_, if_pos (Nat.zero_lt_succ _)]
    intro q
    by_cases hp : p.val = 0
    · have e : p = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hp
      subst p
      rw [W.unit_left]
      by_cases hq : q.val = 0
      · simp [hq, K.one_mul, eq_comm]
      · simp [hq, K.one_mul, kmz]
    · simp [hp, kmz]

def zd (A : CommKAlg K) : KDeriv A where
  deriv _ := A.zero
  deriv_zero := rfl
  deriv_add _ _ := (A.zero_add _).symm
  deriv_smul r _ := (sz A r).symm
  deriv_mul _ _ := by simp [mz, zm, A.zero_add]

lemma simpleTaylor (f : A.carrier → B.carrier) (hf : f A.zero = B.zero)
    (u : TensorElem B W) (x : A.carrier) :
    taylorExpand f (zd A) u x = tensorOfBase (f x) := by
  have hl (v : TensorElem B W) : tensorAdd tensorZero v = v := by
    funext l
    exact B.zero_add _
  have hr (v : TensorElem B W) : tensorAdd v tensorZero = v := by
    funext l
    exact (B.add_comm _ _).trans (B.zero_add _)
  unfold taylorExpand
  rw [delta _ _ hl hr 0 (tensorOfBase (f x)) _ ?_, if_pos (Nat.zero_lt_succ _)]
  rintro ⟨_ | n, h⟩
  · have e : K.invFact 0 = K.one := by
      have t := K.mul_invPos 1 Nat.zero_lt_one
      change K.mul (K.add K.zero K.one) (K.invFact 0) = K.one at t
      rwa [K.zero_add, K.one_mul] at t
    simp only [KDeriv.iter, tensorPow, rightOne, e, ↓reduceIte]
    funext l
    exact B.smul_one _
  · have e : tensorOfBase (W := W) B.zero = tensorZero := by
      funext l
      simp [tensorOfBase, tensorZero]
    simp only [KDeriv.iter, zd, hf, e, leftZero, Nat.succ_ne_zero, ↓reduceIte]
    funext l
    exact sz B _

lemma simpleAct (f : A.carrier → B.carrier) (hf : f A.zero = B.zero)
    (u : TensorElem B W) (v : TensorElem A (trivialWeil K)) :
    finSum tensorZero tensorAdd (fun i : Fin ((trivialWeil K).dim + 1) =>
      tensorMul (taylorExpand f (zd A) u (v i))
        (fun l => B.smul ((unitMap W).mat i l) B.one)) =
      tensorOfBase (f (v 0)) := by
  have e (i) : (fun l => B.smul ((unitMap W).mat i l) B.one) =
      tensorOfBase (W := W) B.one := by
    funext l
    unfold unitMap tensorOfBase
    dsimp
    split <;> simp [B.smul_one, B.smul_zero]
  simp only [simpleTaylor f hf, e, rightOne]
  funext l
  exact B.zero_add _

variable {S : SmoothIntSystem K} {N P : S.Man}

def plain (g : S.Hom P N) (W : WeilAlg K) :
    CahiersMor S ⟨P,W⟩ ⟨N,trivialWeil K⟩ where
  baseMap := g
  vecField := ⟨zd _, zd _, fun _ => (S.intM_zero _).symm⟩
  shift := tensorZero
  shift_nilp := rfl
  weilMap := unitMap W

lemma restrictComp (ψ : SmoothToposHom S) (g : S.Hom P N) (W : WeilAlg K)
    (F : TensorElem (S.CInf (S.prodM N)) (trivialWeil K)) :
    tensorOfBase (W := W) (S.pullback g (ψ.comp ⟨N,trivialWeil K⟩ F 0)) =
    ψ.comp ⟨P,W⟩ (tensorOfBase (S.pullback (S.mapProdM g) (F 0))) := by
  refine (simpleAct (W := W) _ (S.pullback_zero g) tensorZero (ψ.comp ⟨N,trivialWeil K⟩ F)).symm.trans ?_
  exact (ψ.natural (plain g W) F).trans
    (congrArg (ψ.comp ⟨P,W⟩) (simpleAct _ (S.pullback_zero (S.mapProdM g))
      (mapBaseTensor (S.pullback (S.projN P)) tensorZero) F))

lemma manifold (p q : SmoothToposHom S)
    (h : ∀ F, p.comp ⟨S.pt,trivialWeil K⟩ F = q.comp ⟨S.pt,trivialWeil K⟩ F)
    (N : S.Man) (F : TensorElem (S.CInf (S.prodM N)) (trivialWeil K)) :
    p.comp ⟨N,trivialWeil K⟩ F = q.comp ⟨N,trivialWeil K⟩ F := by
  funext l
  have e : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst l
  apply S.pt_ext
  intro x
  apply congrArg S.evalPt
  have t := restrictComp p (S.ptMap x) (trivialWeil K) F
  rw [h, ← restrictComp q] at t
  exact congrFun t 0

def basisVec (A : CommKAlg K) (j : Fin (W.dim + 1)) : TensorElem A W :=
  fun i => if i.val = j.val then A.one else A.zero

lemma decomp (N : S.Man) (F : TensorElem (S.CInf (S.prodM N)) W) :
    finSum tensorZero tensorAdd (fun j =>
      tensorMul (mapBaseTensor (S.pullback (S.projN N)) (basisVec (W := W) (S.CInf N) j))
        (tensorOfBase (F j))) = F := by
  funext i
  rw [mapSum (fun u : TensorElem (S.CInf (S.prodM N)) W => u i)
    (w := (S.CInf (S.prodM N)).zero) (b := (S.CInf (S.prodM N)).add)
    (z := tensorZero) (a := tensorAdd) rfl (fun _ _ => rfl)]
  apply pick i
  intro j
  rw [mulBase]
  simp only [mapBaseTensor, basisVec]
  by_cases e : j.val = i.val
  · rw [Fin.ext e]
    simp [S.pullback_one, CommKAlg.one_mul]
  · simp [e, Ne.symm e, S.pullback_zero, mz]

lemma compZero (p : SmoothToposHom S) (hp : IsInternalRLinear p) (X : CahiersObj S) :
    p.comp X tensorZero = tensorZero := by
  have e := hp.2 X tensorZero tensorZero
  have z : mapBaseTensor (W := X.weil) (S.pullback (S.projN X.base)) tensorZero = tensorZero :=
    funext fun _ => S.pullback_zero _
  rwa [z, leftZero, leftZero] at e

lemma uniqueAll (p q : SmoothToposHom S) (hp : IsInternalRLinear p) (hq : IsInternalRLinear q)
    (h : ∀ F, p.comp ⟨S.pt,trivialWeil K⟩ F = q.comp ⟨S.pt,trivialWeil K⟩ F)
    (X : CahiersObj S) (F : TensorElem (S.CInf (S.prodM X.base)) X.weil) :
    p.comp X F = q.comp X F := by
  obtain ⟨N,W⟩ := X
  rw [← decomp N F, mapSum _ (compZero p hp _) (hp.1 _), mapSum _ (compZero q hq _) (hq.1 _)]
  congr 1
  funext j
  rw [hp.2, hq.2]
  have agree (r : SmoothToposHom S) :
      r.comp ⟨N,W⟩ (tensorOfBase (F j)) =
      tensorOfBase (r.comp ⟨N,trivialWeil K⟩ (fun _ => F j) 0) := by
    have t := restrictComp r (S.id N) W (fun _ => F j)
    rw [S.mapProdM_id, S.pullback_id, S.pullback_id] at t
    exact t.symm
  rw [agree p, agree q]
  exact congrArg (fun y : TensorElem (S.CInf N) (trivialWeil K) =>
    tensorMul (basisVec (W := W) (S.CInf N) j) (tensorOfBase (y 0)))
    (manifold p q h N (fun _ => F j))

def integ (N : S.Man) (u : TensorElem (S.CInf (S.prodM N)) W) : TensorElem (S.CInf N) W :=
  mapBaseTensor (S.intM N) u

lemma intAdd (N : S.Man) (u v : TensorElem (S.CInf (S.prodM N)) W) :
    integ N (tensorAdd u v) = tensorAdd (integ N u) (integ N v) :=
  funext fun _ => S.intM_add _ _ _

lemma intZero (N : S.Man) : integ (W := W) N tensorZero = tensorZero :=
  funext fun _ => S.intM_zero _

lemma intMul (N : S.Man) (a : TensorElem (S.CInf N) W)
    (u : TensorElem (S.CInf (S.prodM N)) W) :
    integ N (tensorMul (mapBaseTensor (S.pullback (S.projN N)) a) u) =
    tensorMul a (integ N u) := by
  funext l
  simp only [integ, mapBaseTensor, tensorMul, mapSum _ (S.intM_zero N) (S.intM_add N),
    S.intM_smul, S.intM_mul_base]

lemma intRight (N : S.Man) (a : TensorElem (S.CInf N) W)
    (u : TensorElem (S.CInf (S.prodM N)) W) :
    integ N (tensorMul u (mapBaseTensor (S.pullback (S.projN N)) a)) =
    tensorMul (integ N u) a := by
  have e (x y) : S.intM N ((S.CInf (S.prodM N)).mul x (S.pullback (S.projN N) y)) =
      (S.CInf N).mul (S.intM N x) y := by
    rw [CommKAlg.mul_comm, S.intM_mul_base, CommKAlg.mul_comm]
  funext l
  simp only [integ, mapBaseTensor, tensorMul, mapSum _ (S.intM_zero N) (S.intM_add N),
    S.intM_smul, e]

lemma pullPow (g : S.Hom P N) (u : TensorElem (S.CInf N) W) (k : Nat) :
    tensorPow (mapBaseTensor (S.pullback g) u) k =
    mapBaseTensor (S.pullback g) (tensorPow u k) := by
  induction k with
  | zero =>
    funext l
    simp only [tensorPow, tensorOfBase, mapBaseTensor]
    split <;> simp [S.pullback_one, S.pullback_zero]
  | succ k ih =>
    rw [tensorPow, ih, tensorPow]
    funext l
    simp only [mapBaseTensor, tensorMul, mapSum _ (S.pullback_zero g) (S.pullback_add g),
      S.pullback_smul, S.pullback_mul]

lemma intTaylor (g : S.Hom P N) (v : HorizDeriv S N) (u : TensorElem (S.CInf P) W)
    (x : (S.CInf (S.prodM N)).carrier) :
    integ P (taylorExpand (S.pullback (S.mapProdM g)) v.liftM
      (mapBaseTensor (S.pullback (S.projN P)) u) x) =
    taylorExpand (S.pullback g) v.base u (S.intM N x) := by
  have it (k : Nat) : v.base.iter k (S.intM N x) = S.intM N (v.liftM.iter k x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [KDeriv.iter, ih, v.leibniz, KDeriv.iter]
  have sm (r) (y : TensorElem (S.CInf (S.prodM P)) W) :
      integ P (tensorSmulK r y) = tensorSmulK r (integ P y) :=
    funext fun _ => S.intM_smul _ _ _
  have base (y : (S.CInf (S.prodM P)).carrier) :
      integ (W := W) P (tensorOfBase y) = tensorOfBase (S.intM P y) := by
    funext l
    simp only [integ, mapBaseTensor, tensorOfBase]
    split <;> simp [S.intM_zero]
  simp only [taylorExpand, mapSum _ (intZero P) (intAdd P), sm, pullPow, intRight,
    base, it, S.intM_pullback]

def integral (S : SmoothIntSystem K) : SmoothToposHom S where
  comp X := integ X.base
  natural {Y X} g F := by
    symm
    unfold actR actRM
    rw [mapSum _ (intZero Y.base) (intAdd Y.base)]
    congr 1
    funext i
    let a : TensorElem (S.CInf Y.base) Y.weil :=
      fun l => (S.CInf Y.base).smul (g.weilMap.mat i l) (S.CInf Y.base).one
    have e : (fun l => (S.CInf (S.prodM Y.base)).smul (g.weilMap.mat i l)
        (S.CInf (S.prodM Y.base)).one) = mapBaseTensor (S.pullback (S.projN Y.base)) a := by
      funext l
      simp [mapBaseTensor, a, S.pullback_smul, S.pullback_one]
    rw [e, intRight, intTaylor]
    rfl

lemma linearInt (S : SmoothIntSystem K) : IsInternalRLinear (integral S) :=
  ⟨fun X => intAdd X.base, fun X => intMul X.base⟩

abbrev ratK : CommQRing where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  invPos n _ := (n : ℚ)⁻¹
  mul_invPos n hn := by
    have e (k : Nat) : Nat.rec (0 : ℚ) (fun _ x => x + 1) k = (k : ℚ) := by
      induction k with
      | zero => simp
      | succ k ih => simp [ih]
    rw [e]
    exact mul_inv_cancel₀ (by positivity)

abbrev ratA : CommKAlg ratK where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  smul := fun r x => (r : ℚ) * x
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  smul_one := one_mul
  smul_zero := zero_mul
  smul_add_left := fun r s x => add_mul (r : ℚ) s x
  smul_add_right := fun r x y => mul_add (r : ℚ) x y
  smul_mul_assoc := fun r s x => mul_assoc (r : ℚ) s x
  smul_mul_left := fun r x y => mul_assoc (r : ℚ) x y

def pointSys : SmoothIntSystem ratK where
  Man := Unit
  pt := ()
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  toPt _ := ()
  ptOf _ := Unit
  ptMap _ := ()
  CInf _ := ratA
  pullback _ x := x
  pullback_id _ := rfl
  pullback_comp _ _ _ := rfl
  pullback_zero _ := rfl
  pullback_one _ := rfl
  pullback_add _ _ _ := rfl
  pullback_mul _ _ _ := rfl
  pullback_smul _ _ _ := rfl
  evalPt x := x
  pt_ext _ _ h := h ()
  prodM x := x
  projN _ := ()
  mapProdM _ := ()
  projN_nat _ := rfl
  mapProdM_id _ := rfl
  intM _ x := x
  intM_zero _ := rfl
  intM_add _ _ _ := rfl
  intM_smul _ _ _ := rfl
  intM_pullback _ _ := rfl
  intM_mul_base _ _ _ := rfl

end OMA.Aux_mo_262090

open OMA.S_mo_262090 OMA.Aux_mo_262090

theorem OMA.solution : type_of% @OMA.S_mo_262090.main := by
  refine ⟨?_, fun _ _ => manifold, fun _ _ => uniqueAll, ?_⟩
  · intro K S
    refine ⟨integral S, linearInt S, fun _ => rfl, ?_⟩
    intro N W U F g h
    funext l
    apply U.jointly_monic
    intro i
    exact (congrFun (h i) l).trans (S.intM_pullback (U.incl i) (F l)).symm
  · refine ⟨ratK, pointSys, pointSys.pt, fun _ => ratA.one, one_ne_zero (α := ℚ), ?_⟩
    intro p hp h
    have e (G) : p.comp ⟨pointSys.pt,trivialWeil ratK⟩ G =
        (integral pointSys).comp ⟨pointSys.pt,trivialWeil ratK⟩ G := by
      funext i
      have hi : i = ⟨0,Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact h G
    intro hz
    have he := uniqueAll p (integral pointSys) hp (linearInt _) e ⟨pointSys.pt, dualWeil ratK⟩ (fun _ => ratA.one)
    exact one_ne_zero (α := ℚ) ((congrFun he ⟨1, Nat.lt_succ_self 1⟩).symm.trans hz)
