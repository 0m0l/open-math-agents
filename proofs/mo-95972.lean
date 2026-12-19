import OMAStatements.S_mo_95972

namespace MO95972

abbrev K := ZMod 2

open LinearMap

private theorem double_zero {E : Type*} [AddCommGroup E] [Module K E] (x : E) :
    x + x = 0 := by
  rw [← two_smul K]
  have h : (2 : K) = 0 := by decide
  rw [h, zero_smul]

private theorem rank_comp_bound {E F G H : Type*}
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup G] [Module K G] [AddCommGroup H] [Module K H]
    [FiniteDimensional K F] [FiniteDimensional K G] [FiniteDimensional K H]
    (l : G →ₗ[K] H) (m : F →ₗ[K] G) (r : E →ₗ[K] F) :
    Module.finrank K (l.comp (m.comp r)).range ≤ Module.finrank K m.range := by
  rw [LinearMap.range_comp]
  calc
    Module.finrank K ((m.comp r).range.map l)
        ≤ Module.finrank K (m.range.map l) :=
      Submodule.finrank_mono (Submodule.map_mono (LinearMap.range_comp_le_range _ _))
    _ ≤ _ := Submodule.finrank_map_le _ _

private theorem rank_double {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (f : V →ₗ[K] W) :
    Module.finrank K (f.prodMap f).range =
      Module.finrank K f.range + Module.finrank K f.range := by
  rw [range_prodMap]
  let e : ↥(f.range.prod f.range) ≃ₗ[K] f.range × f.range :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.trans Module.finrank_prod

theorem relation_rank {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K E] [FiniteDimensional K F] (a b c d : E →ₗ[K] F)
    (m : E × E × E →ₗ[K] F × F) (n : E × E →ₗ[K] F)
    (hm : ∀ x y z, m (x,y,z) = (a x + c y + (b+c) z, b x + d y))
    (hn : ∀ x y, n (x,y) = (b+c) x + (a+b+d) y) :
    Module.finrank K n.range ≤ Module.finrank K m.range := by
  let x := (fst K E E).comp (fst K (E × E) (E × E))
  let y := (snd K E E).comp (fst K (E × E) (E × E))
  let x' := (fst K E E).comp (snd K (E × E) (E × E))
  let y' := (snd K E E).comp (snd K (E × E) (E × E))
  let r := (y.prod ((y+y').prod (x+y+y'))).prod (y'.prod (y.prod (x'+y)))
  let u := (fst K F F).comp (fst K (F × F) (F × F))
  let v := (snd K F F).comp (fst K (F × F) (F × F))
  let u' := (fst K F F).comp (snd K (F × F) (F × F))
  let v' := (snd K F F).comp (snd K (F × F) (F × F))
  let l := (u+v').prod (u'+v+v')
  have hf : n.prodMap n = l.comp ((m.prodMap m).comp r) := by
    apply LinearMap.ext
    rintro ⟨⟨p,q⟩,⟨p',q'⟩⟩
    change (n (p,q), n (p',q')) =
      ((m (q,q+q',p+q+q')).1 + (m (q',q,p'+q)).2,
       (m (q',q,p'+q)).1 + (m (q,q+q',p+q+q')).2 + (m (q',q,p'+q)).2)
    simp only [hm, hn, Prod.mk.injEq, LinearMap.add_apply, map_add]
    constructor <;> abel_nf <;> simp only [two_zsmul, double_zero, add_zero, zero_add]
  have h := rank_comp_bound l (m.prodMap m) r
  rw [← hf, rank_double, rank_double] at h
  omega

end MO95972

namespace MO95972

abbrev J := Fin 4 → K
abbrev R := TrivSqZeroExt K J

open LinearMap
open scoped RightActions

abbrev Obj (t s : ℕ) := (Fin t → K) × (Fin s → K)

abbrev radicalIncl (j : J) : R := TrivSqZeroExt.inr j
instance finiteR : FiniteDimensional K R := by
  let e : (K × J) ≃ₗ[K] R :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective e.toLinearMap e.surjective


def radicalAction {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K)
    (j : J) : Module.End K (Obj t s) :=
  (0 : Obj t s →ₗ[K] (Fin t → K)).prod ((a j).mulVecLin.comp (fst K _ _))

def action {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K) :
    R →+* Module.End K (Obj t s) where
  toFun r := r.fst • LinearMap.id + radicalAction a r.snd
  map_zero' := by
    ext x <;> simp [radicalAction]
  map_one' := by
    ext x <;> simp [radicalAction]
  map_add' r q := by
    ext x <;> simp [radicalAction, add_smul, Matrix.add_mulVec] <;> abel
  map_mul' r q := by
    ext x <;>
      simp [radicalAction, mul_smul, smul_add, TrivSqZeroExt.snd_mul, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.mulVec_smul] <;> abel

def moduleOf {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K) : Module R (Obj t s) :=
  Module.compHom _ (action a)

theorem towerOf {t s : ℕ} (a : J →ₗ[K] Matrix (Fin s) (Fin t) K) :
    letI := moduleOf a
    IsScalarTower K R (Obj t s) := by
  letI := moduleOf a
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change (action a (algebraMap K R r)) x = r • x
  simp [action, radicalAction, TrivSqZeroExt.algebraMap_eq_inl]

def sourceMatrix : J →ₗ[K] Matrix (Fin 2) (Fin 3) K where
  toFun j := !![j 0,j 2,j 1 + j 2; j 1,j 3,0]
  map_add' x y := by ext i k; fin_cases i <;> fin_cases k <;> simp <;> abel
  map_smul' r x := by ext i k; fin_cases i <;> fin_cases k <;> simp [mul_add]

def targetMatrix : J →ₗ[K] Matrix (Fin 3) (Fin 2) K where
  toFun j := !![j 1 + j 2,j 0 + j 1 + j 3; 0,0; 0,0]
  map_add' x y := by ext i k; fin_cases i <;> fin_cases k <;> simp <;> abel
  map_smul' r x := by ext i k; fin_cases i <;> fin_cases k <;> simp [mul_add]

end MO95972

namespace MO95972

open LinearMap
open scoped BigOperators

variable {X Y : Type} [AddCommGroup X] [Module R X] [Module K X]
  [IsScalarTower K R X] [AddCommGroup Y] [Module R Y] [Module K Y] [IsScalarTower K R Y]

def radical (X : Type) [AddCommGroup X] [Module R X] [Module K X] : Submodule K X :=
  Submodule.span K {x | ∃ (j : J) (y : X), radicalIncl j • y = x}

lemma radical_mem (j : J) (y : X) : radicalIncl j • y ∈ radical X :=
  Submodule.subset_span ⟨j,y,rfl⟩

lemma radical_killed (j : J) (x : X) (hx : x ∈ radical X) :
    radicalIncl j • x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j',y,rfl⟩ := hx
    rw [← mul_smul, TrivSqZeroExt.inr_mul_inr, zero_smul]
  | zero => simp
  | add x y _ _ hx hy => simp [smul_add, hx, hy]
  | smul a x _ hx =>
    rw [smul_comm, hx, smul_zero]

lemma smul_mkQ (r : R) (x : X) :
    (radical X).mkQ (r • x) = r.fst • (radical X).mkQ x := by
  conv_lhs => rw [← r.inl_fst_add_inr_snd_eq, add_smul, map_add]
  have h : (radical X).mkQ (radicalIncl r.snd • x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (radical_mem _ _)
  rw [h, add_zero, ← TrivSqZeroExt.algebraMap_eq_inl, algebraMap_smul, map_smul]

def freeMap {n : ℕ} (x : Fin n → X) : (Fin n → R) →ₗ[R] X where
  toFun v := ∑ i, v i • x i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp [Finset.smul_sum, smul_smul]

lemma freeMap_single {n : ℕ} (x : Fin n → X) (i : Fin n) :
    freeMap x (Pi.single i 1) = x i := by
  classical
  simp [freeMap, Pi.single_apply, ite_smul]

lemma topPresentation (X : Type) [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower K R X] [FiniteDimensional K X] :
    ∃ (n : ℕ) (x : Fin n → X), Function.Surjective (freeMap x) ∧
      ∀ v ∈ LinearMap.ker (freeMap x), ∀ i, (v i).fst = 0 := by
  classical
  let b := Module.finBasis K (X ⧸ radical X)
  choose x hx using fun i : Fin (Module.finrank K (X ⧸ radical X)) => (Submodule.mkQ_surjective (radical X)) (b i)
  let f := freeMap x
  let W := LinearMap.range f
  have liftTop (y : X) : ∃ w ∈ W, y - w ∈ radical X := by
    let r : Fin (Module.finrank K (X ⧸ radical X)) → R :=
      fun i => algebraMap K R (b.repr ((radical X).mkQ y) i)
    refine ⟨f r, ⟨r,rfl⟩, ?_⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    show (radical X).mkQ (y - f r) = 0
    rw [map_sub]
    change (radical X).mkQ y - (radical X).mkQ (∑ i, r i • x i) = 0
    simp only [map_sum, smul_mkQ, hx]
    change (radical X).mkQ y - (∑ i, (b.repr ((radical X).mkQ y) i) • b i) = 0
    rw [b.sum_repr, sub_self]
  have hrad : radical X ≤ W.restrictScalars K := by
    apply Submodule.span_le.mpr
    rintro z ⟨j,y,rfl⟩
    obtain ⟨w, hw, hr⟩ := liftTop y
    have hz := radical_killed j (y-w) hr
    rw [smul_sub, sub_eq_zero] at hz
    exact hz ▸ W.smul_mem (radicalIncl j) hw
  refine ⟨_,x, ?_, ?_⟩
  · intro y
    obtain ⟨w,hw,hr⟩ := liftTop y
    have hmem : y - w + w ∈ W := W.add_mem (hrad hr) hw
    change y ∈ W
    simpa using hmem
  · intro v hv i
    have hz : (radical X).mkQ (freeMap x v) = 0 := by rw [LinearMap.mem_ker.mp hv, map_zero]
    change (radical X).mkQ (∑ j, v j • x j) = 0 at hz
    simp only [map_sum, smul_mkQ, hx] at hz
    have hi := congrArg (fun z => b.repr z i) hz
    simpa [Finsupp.single_apply] using hi

end MO95972

namespace MO95972

open LinearMap
open scoped BigOperators

variable {X Y : Type} [AddCommGroup X] [Module R X] [Module K X]
  [IsScalarTower K R X] [AddCommGroup Y] [Module R Y] [Module K Y] [IsScalarTower K R Y]

def relationMap {n m : ℕ} (rels : Fin m → Fin n → R) :
    (Fin n → Y) →ₗ[K] (Fin m → Y) where
  toFun w i := freeMap w (rels i)
  map_add' v w := by ext i; simp [freeMap, smul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    ext i
    change (∑ j, rels i j • (c • w j)) = c • ∑ j, rels i j • w j
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

noncomputable def homRelations {n m : ℕ} (x : Fin n → X) (rels : Fin m → Fin n → R)
    (hs : Function.Surjective (freeMap x))
    (hr : Submodule.span R (Set.range rels) = LinearMap.ker (freeMap x)) :
    (X →ₗ[R] Y) ≃ₗ[K] LinearMap.ker (relationMap (Y := Y) rels) := by
  let f := freeMap x
  let ev : (X →ₗ[R] Y) →ₗ[K] LinearMap.ker (relationMap (Y := Y) rels) :=
    { toFun := fun g => ⟨fun i => g (x i), by
        apply LinearMap.mem_ker.mpr
        ext i
        have h : f (rels i) = 0 := LinearMap.mem_ker.mp (hr ▸ Submodule.subset_span ⟨i,rfl⟩)
        change (∑ j, rels i j • g (x j)) = 0
        rw [← map_zero g, ← h]
        simp [f, freeMap]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective ev
  constructor
  · intro g g' hg
    have hg' := congrArg Subtype.val hg
    ext y
    obtain ⟨v,rfl⟩ := hs y
    change g (∑ i, v i • x i) = g' (∑ i, v i • x i)
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (v i • ·) (congrFun hg' i)
  · intro w
    have hw : LinearMap.ker f ≤ LinearMap.ker (freeMap w.val) := by
      rw [← hr, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp w.property) i)
    let g := ((LinearMap.ker f).liftQ (freeMap w.val) hw).comp
      (f.quotKerEquivOfSurjective hs).symm.toLinearMap
    refine ⟨g, Subtype.ext (funext fun i => ?_)⟩
    change g (x i) = w.val i
    rw [← freeMap_single x i]
    change ((LinearMap.ker f).liftQ (freeMap w.val) hw)
      ((f.quotKerEquivOfSurjective hs).symm (f (Pi.single i 1))) = w.val i
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply, freeMap_single]

end MO95972

namespace MO95972

open LinearMap
open scoped BigOperators

local instance : Module R (Obj 3 2) := moduleOf sourceMatrix
local instance : Module R (Obj 2 3) := moduleOf targetMatrix
local instance : IsScalarTower K R (Obj 3 2) := towerOf sourceMatrix
local instance : IsScalarTower K R (Obj 2 3) := towerOf targetMatrix

lemma radical_source (r : R) (hr : r.fst = 0) (v : Obj 3 2) :
    r • v = (0, ![r.snd 0 * v.1 0 + r.snd 2 * v.1 1 + (r.snd 1 + r.snd 2) * v.1 2,
        r.snd 1 * v.1 0 + r.snd 3 * v.1 1]) := by
  change action sourceMatrix r v = _
  ext i
  · simp [action, hr, radicalAction]
  · fin_cases i <;>
      simp [action, hr, radicalAction, sourceMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]

lemma radical_target (r : R) (hr : r.fst = 0) (v : Obj 2 3) :
    r • v = (0, ![(r.snd 1 + r.snd 2) * v.1 0 + (r.snd 0 + r.snd 1 + r.snd 3) * v.1 1,
        0, 0]) := by
  change action targetMatrix r v = _
  ext i
  · simp [action, hr, radicalAction]
  · fin_cases i <;>
      simp [action, hr, radicalAction, targetMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_assoc]

abbrev Vec (n : ℕ) := Fin n → K

def coeff {n m : ℕ} (rels : Fin m → Fin n → R) (k : Fin 4) :
    Vec n →ₗ[K] Vec m :=
  (Matrix.of fun i j => (rels i j).snd k).mulVecLin

def getTop {t s n : ℕ} (k : Fin t) : (Fin n → Obj t s) →ₗ[K] Vec n where
  toFun w j := (w j).1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def getSocle {t s n : ℕ} (k : Fin s) : (Fin n → Obj t s) →ₗ[K] Vec n where
  toFun w j := (w j).2 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sourceInput (n : ℕ) : Vec n × Vec n × Vec n →ₗ[K] (Fin n → Obj 3 2) :=
  LinearMap.pi fun i =>
    (LinearMap.pi ![(LinearMap.proj i).comp (LinearMap.fst K _ _),
      (LinearMap.proj i).comp ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)),
      (LinearMap.proj i).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))]).prod 0

def targetOutput (m : ℕ) : Vec m →ₗ[K] (Fin m → Obj 2 3) :=
  LinearMap.pi fun i =>
    (0 : Vec m →ₗ[K] Vec 2).prod (LinearMap.pi ![LinearMap.proj i, 0, 0])

theorem module_relation_rank {n m : ℕ} (rels : Fin m → Fin n → R)
    (hr : ∀ i j, (rels i j).fst = 0) :
    Module.finrank K (relationMap (Y := Obj 2 3) rels).range ≤
      Module.finrank K (relationMap (Y := Obj 3 2) rels).range := by
  let a := coeff rels 0
  let b := coeff rels 1
  let c := coeff rels 2
  let d := coeff rels 3
  let M := (getSocle 0).prod (getSocle 1) |>.comp
    ((relationMap (Y := Obj 3 2) rels).comp (sourceInput n))
  let N := ((b+c).comp (LinearMap.fst K _ _)) + ((a+b+d).comp (LinearMap.snd K _ _))
  have hm (x y z : Vec n) : M (x,y,z) = (a x + c y + (b+c) z, b x + d y) := by
    apply Prod.ext <;> funext i <;>
      simp [M, a, b, c, d, getSocle, sourceInput, relationMap, freeMap, coeff, radical_source, hr,
        Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_assoc, Prod.snd_sum, Finset.sum_apply]
  have hn (x y : Vec n) : N (x,y) = (b+c) x + (a+b+d) y := rfl
  have hN : relationMap (Y := Obj 2 3) rels =
      (targetOutput m).comp (N.comp ((getTop 0).prod (getTop 1))) := by
    apply LinearMap.ext
    intro w
    funext i
    apply Prod.ext
    · simp [relationMap, freeMap, radical_target, hr, targetOutput, Prod.fst_sum]
    · funext j
      fin_cases j <;> simp [N, a,b,c,d, getTop, targetOutput, relationMap, freeMap, coeff,
        radical_target, hr, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_assoc, Prod.snd_sum, Finset.sum_apply]
  calc
    _ ≤ Module.finrank K N.range := by rw [hN]; exact rank_comp_bound _ _ _
    _ ≤ Module.finrank K M.range := relation_rank a b c d M N hm hn
    _ ≤ _ := rank_comp_bound _ _ _

end MO95972

namespace MO95972

open LinearMap
open scoped BigOperators

local instance : Module R (Obj 3 2) := moduleOf sourceMatrix
local instance : Module R (Obj 2 3) := moduleOf targetMatrix
local instance : IsScalarTower K R (Obj 3 2) := towerOf sourceMatrix
local instance : IsScalarTower K R (Obj 2 3) := towerOf targetMatrix

theorem hom_compare (X : Type) [AddCommGroup X] [Module R X] [Module K X]
    [IsScalarTower K R X] [FiniteDimensional K X] :
    Module.finrank K (X →ₗ[R] Obj 3 2) ≤ Module.finrank K (X →ₗ[R] Obj 2 3) := by
  classical
  obtain ⟨n, x, hs, hk⟩ := topPresentation X
  let S := (LinearMap.ker (freeMap x)).restrictScalars K
  letI : FiniteDimensional K S := inferInstanceAs (FiniteDimensional K ↥((LinearMap.ker (freeMap x)).restrictScalars K))
  let b := Module.finBasis K S
  let rels : Fin (Module.finrank K S) → Fin n → R := fun i => (b i).val
  have hr : Submodule.span R (Set.range rels) = LinearMap.ker (freeMap x) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact (b i).property
    · intro v hv
      let z : S := ⟨v,hv⟩
      have hz := congrArg (fun a : S => (a : Fin n → R)) (b.sum_repr z)
      have hz' : (∑ i, (b.repr z i) • rels i) = v := by
        simpa only [rels, Submodule.coe_sum, Submodule.coe_smul] using hz
      rw [← hz']
      apply Submodule.sum_mem
      intro i _
      rw [← algebraMap_smul R]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hc := module_relation_rank rels (fun i j => hk _ (b i).property j)
  rw [(homRelations (Y := Obj 3 2) x rels hs hr).finrank_eq,
    (homRelations (Y := Obj 2 3) x rels hs hr).finrank_eq]
  have hM := (relationMap (Y := Obj 3 2) rels).finrank_range_add_finrank_ker
  have hN := (relationMap (Y := Obj 2 3) rels).finrank_range_add_finrank_ker
  have hdimM : Module.finrank K (Fin n → Obj 3 2) = n * 5 := by
    simp [Obj, Module.finrank_pi_fintype, Module.finrank_pi, Module.finrank_prod]
  have hdimN : Module.finrank K (Fin n → Obj 2 3) = n * 5 := by
    simp [Obj, Module.finrank_pi_fintype, Module.finrank_pi, Module.finrank_prod]
  rw [hdimM] at hM
  rw [hdimN] at hN
  omega

end MO95972

namespace MO95972

open LinearMap
open scoped BigOperators

local instance : Module R (Obj 3 2) := moduleOf sourceMatrix
local instance : Module R (Obj 2 3) := moduleOf targetMatrix
local instance : IsScalarTower K R (Obj 3 2) := towerOf sourceMatrix
local instance : IsScalarTower K R (Obj 2 3) := towerOf targetMatrix

def sourceCoatom : Submodule R (Obj 3 2) where
  carrier := {x | x.1 2 = 0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x.1 2 + y.1 2 = 0; simp [show x.1 2 = 0 from hx, show y.1 2 = 0 from hy]
  smul_mem' r x hx := by
    change (action sourceMatrix r x).1 2 = 0
    simp [action, radicalAction, show x.1 2 = 0 from hx]

lemma sourceCoatom_mem (x : Obj 3 2) : x ∈ sourceCoatom ↔ x.1 2 = 0 := Iff.rfl

lemma sourceCoatom_maximal : IsCoatom sourceCoatom := by
  refine ⟨?_, ?_⟩
  · intro h
    have hmem : ((![0,0,1] : Vec 3), (0 : Vec 2)) ∈ sourceCoatom := by rw [h]; trivial
    exact (by decide : (1 : K) ≠ 0) ((sourceCoatom_mem _).mp hmem)
  · intro T hT
    obtain ⟨v, hv, hva⟩ := SetLike.exists_of_lt hT
    have hv1 : v.1 2 = 1 := by
      have hh := fun h => hva ((sourceCoatom_mem _).2 h)
      have hd : ∀ a : K, a ≠ 0 → a = 1 := by decide
      exact hd _ hh
    apply top_unique
    intro w _
    by_cases hw : w.1 2 = 0
    · exact hT.le ((sourceCoatom_mem _).2 hw)
    · have h1 : w.1 2 = 1 := by
        exact (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hw
      have hm : w - v ∈ sourceCoatom := (sourceCoatom_mem _).2 (by
        change w.1 2 - v.1 2 = 0
        rw [h1,hv1,sub_self])
      simpa using T.add_mem (hT.le hm) hv

lemma sourceCoatom_dim : Module.finrank K sourceCoatom = 4 := by
  let e : ↥sourceCoatom ≃ₗ[K] Obj 2 2 :=
    { toFun := fun x => (![x.val.1 0,x.val.1 1], x.val.2)
      invFun := fun x => ⟨(![x.1 0,x.1 1,0],x.2), (sourceCoatom_mem _).2 rfl⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · funext i; fin_cases i
          · rfl
          · rfl
          · exact ((sourceCoatom_mem _).mp x.property).symm
        · rfl
      right_inv := by
        intro x
        apply Prod.ext
        · funext i; fin_cases i <;> rfl
        · rfl
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i; fin_cases i <;> rfl
        · rfl
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext i; fin_cases i <;> rfl
        · rfl }
  rw [e.finrank_eq]
  simp [Obj, Module.finrank_pi, Module.finrank_prod]

lemma source_inr (j : J) (v : Obj 3 2) :
    radicalIncl j • v = (0, ![j 0 * v.1 0 + j 2 * v.1 1 + (j 1 + j 2) * v.1 2,
      j 1 * v.1 0 + j 3 * v.1 1]) :=
  radical_source _ rfl v

lemma target_inr (j : J) (v : Obj 2 3) :
    radicalIncl j • v = (0, ![(j 1 + j 2) * v.1 0 + (j 0 + j 1 + j 3) * v.1 1, 0, 0]) :=
  radical_target _ rfl v

def witRels : Fin 2 → Fin 2 → R :=
  ![![radicalIncl ![1,0,0,0], radicalIncl ![0,0,1,0]],
    ![radicalIncl ![0,1,0,0], radicalIncl ![0,0,0,1]]]

abbrev witSubmodule : Submodule R (Fin 2 → R) := Submodule.span R (Set.range witRels)
abbrev Wit := (Fin 2 → R) ⧸ witSubmodule

lemma source_wit_rank : Module.finrank K (relationMap (Y := sourceCoatom) witRels).range ≤ 1 := by
  let q : sourceCoatom := ⟨(0, ![1,0]), (sourceCoatom_mem _).2 rfl⟩
  let u : Fin 2 → sourceCoatom := ![q,⟨(0, ![0,1]),(sourceCoatom_mem _).2 rfl⟩]
  let g : K →ₗ[K] (Fin 2 → sourceCoatom) := (LinearMap.id : K →ₗ[K] K).smulRight u
  have hle : (relationMap (Y := sourceCoatom) witRels).range ≤ g.range := by
    rintro z ⟨w,rfl⟩
    refine ⟨(w 0).val.1 0 + (w 1).val.1 1, ?_⟩
    funext i
    apply Subtype.ext
    have hw0 := (sourceCoatom_mem _).mp (w 0).property
    have hw1 := (sourceCoatom_mem _).mp (w 1).property
    fin_cases i <;>
      simp [g, q, u, relationMap, freeMap, witRels, Fin.sum_univ_two, source_inr, hw0, hw1,
        Prod.smul_mk]
  exact (Submodule.finrank_mono hle).trans (by simpa using g.finrank_range_le)

lemma witness_injective (x : Vec 2) (hx : x ≠ 0) :
    Function.Injective (fun w : Vec 2 =>
      ![(x 1) * w 0 + (x 0) * w 1, (x 0 + x 1) * w 0 + x 1 * w 1]) := by
  have h : ∀ z : Vec 2, z ≠ 0 → Function.Injective (fun w : Vec 2 =>
        ![z 1 * w 0 + z 0 * w 1, (z 0 + z 1) * w 0 + z 1 * w 1]) := by decide
  exact h x hx

lemma target_wit_rank (T : Submodule R (Obj 2 3)) (hdim : Module.finrank K T = 4) :
    2 ≤ Module.finrank K (relationMap (Y := T) witRels).range := by
  have hv : ∃ v : T, v.val.1 ≠ 0 := by
    by_contra! h
    let g : T →ₗ[K] Vec 3 :=
      (LinearMap.snd K _ _).comp ((T.restrictScalars K).subtype)
    have hi : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      exact Prod.ext ((h x).trans (h y).symm) hxy
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [hdim, Vec, Module.finrank_pi] at hh
  obtain ⟨v,hv⟩ := hv
  let i : Vec 2 →ₗ[K] (Fin 2 → T) :=
    LinearMap.pi fun j => (LinearMap.proj j).smulRight v
  let f := (relationMap (Y := T) witRels).comp i
  have hf : Function.Injective f := by
    intro x y h
    apply witness_injective v.val.1 hv
    funext j
    have hj := congrArg (fun z : Fin 2 → T => (z j).val.2 0) h
    fin_cases j <;>
      simpa [f, i, relationMap, freeMap, witRels, Fin.sum_univ_two, target_inr,
        Prod.smul_mk, smul_eq_mul, add_mul, mul_add, mul_comm, mul_left_comm] using hj
  calc
    2 = Module.finrank K f.range := by
      rw [LinearMap.finrank_range_of_inj hf]
      simp [Vec, Module.finrank_pi]
    _ ≤ _ := Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

end MO95972

namespace MO95972

open OMA.S_mo_95972
open LinearMap

local instance : Module R (Obj 3 2) := moduleOf sourceMatrix
local instance : Module R (Obj 2 3) := moduleOf targetMatrix
local instance : IsScalarTower K R (Obj 3 2) := towerOf sourceMatrix
local instance : IsScalarTower K R (Obj 2 3) := towerOf targetMatrix

theorem hom_counter (T : Submodule R (Obj 2 3)) :
    ¬ HomLE K R sourceCoatom T := by
  intro h
  have hd : Module.finrank K T = 4 := h.1.symm.trans sourceCoatom_dim
  let x : Fin 2 → Wit := fun i => witSubmodule.mkQ (Pi.single i 1)
  have heq : freeMap x = witSubmodule.mkQ := by
    apply LinearMap.ext
    intro v
    change ∑ i, v i • witSubmodule.mkQ (Pi.single i 1) = witSubmodule.mkQ v
    simp only [← map_smul, ← map_sum]
    have hv : (∑ i, v i • Pi.single i (1 : R)) = v := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_apply, hj, Ne.symm hj]
      · simp
    rw [hv]
  have hr : Submodule.span R (Set.range witRels) = LinearMap.ker (freeMap x) := by
    rw [heq, Submodule.ker_mkQ]
  have hsurj : Function.Surjective (freeMap x) := by rw [heq]; exact witSubmodule.mkQ_surjective
  have hle := h.2 Wit inferInstance
  rw [(homRelations (Y := sourceCoatom) x witRels hsurj hr).finrank_eq,
    (homRelations (Y := T) x witRels hsurj hr).finrank_eq] at hle
  have hs := source_wit_rank
  have ht := target_wit_rank T hd
  have hnS := (relationMap (Y := sourceCoatom) witRels).finrank_range_add_finrank_ker
  have hnT := (relationMap (Y := T) witRels).finrank_range_add_finrank_ker
  simp only [Module.finrank_pi_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, sourceCoatom_dim, hd] at hnS hnT
  omega

end MO95972

open MO95972 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95972.main) := by
  intro h
  letI : Module R (Obj 3 2) := moduleOf sourceMatrix
  letI : Module R (Obj 2 3) := moduleOf targetMatrix
  letI : IsScalarTower K R (Obj 3 2) := towerOf sourceMatrix
  letI : IsScalarTower K R (Obj 2 3) := towerOf targetMatrix
  have hle : OMA.S_mo_95972.HomLE K R (Obj 3 2) (Obj 2 3) :=
    ⟨by simp [Obj, Module.finrank_prod, Module.finrank_pi], fun X _ _ _ _ _ => hom_compare X⟩
  obtain ⟨T, _, ht⟩ := h K R (Obj 3 2) (Obj 2 3) hle sourceCoatom sourceCoatom_maximal
  exact hom_counter T ht
